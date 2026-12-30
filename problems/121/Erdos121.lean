import Mathlib

set_option linter.flexible false
set_option linter.style.emptyLine false
set_option linter.style.longLine false
set_option linter.style.setOption false
set_option linter.style.cases false
set_option linter.style.cdot false
set_option linter.style.whitespace false

namespace Erdos121

/-
# Problem Description

Erdős Problem 121: let `F_k(N)` be the largest size of `A ⊆ {1, ..., N}` such that no `k`
elements of `A` have product a perfect square. Is `F_5(N) ∼ N`? `erdos_121` proves it is
not: for every fixed `k ≥ 4` there is a positive density gap.

Answered by Tao. The bound `F_k(N) ≤ (1 - c) N` for a fixed `c > 0` and all large `N`
rules out `F_k(N) ∼ N` for every `k ≥ 4`, and so in particular for `k = 5` and for every
odd `2k + 1 ≥ 5`.

`HasSquareProduct S` is `IsSquare (S.prod id)`, `IsAdmissible k N A` says
`A ⊆ Finset.Icc 1 N` and no `k`-element subset of `A` has square product, and
`extremalSize k N` is `Nat.findGreatest (Attainable k N) N`, the largest attainable
cardinality — that is exactly `F_k(N)`.

Declarations that `erdos_121` does not depend on have been removed.
-/

attribute [local fun_prop] Real.continuous_fourierChar
universe u v w

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos121/Weighted.lean` -/

section
/-!
# Finite nonnegative weights for Erdős Problem 121

Tao's probabilistic proof only uses finite sample spaces.  This file records
the required probability bookkeeping as unnormalised nonnegative finite sums.
-/

set_option autoImplicit false

/-- A finite sample space carrying a nonnegative real weight.  Normalisation
is deliberately not part of the structure: all extraction arguments are
homogeneous in the weights. -/
structure FiniteWeight (Ω : Type*) where
  support : Finset Ω
  weight : Ω → ℝ
  weight_nonneg : ∀ ω ∈ support, 0 ≤ weight ω

namespace FiniteWeight

variable {Ω : Type*}

/-- The weight of an event. -/
noncomputable def mass (W : FiniteWeight Ω) (P : Ω → Prop) : ℝ := by
  classical
  exact (W.support.filter P).sum W.weight

theorem mass_nonneg (W : FiniteWeight Ω) (P : Ω → Prop) :
    0 ≤ W.mass P := by
  classical
  unfold mass
  exact Finset.sum_nonneg fun ω hω => W.weight_nonneg ω (Finset.mem_filter.mp hω).1

theorem mass_false (W : FiniteWeight Ω) :
    W.mass (fun _ => False) = 0 := by
  classical
  simp [mass]

theorem mass_true (W : FiniteWeight Ω) :
    W.mass (fun _ => True) = W.support.sum W.weight := by
  classical
  simp [mass]

theorem mass_mono {W : FiniteWeight Ω} {P Q : Ω → Prop}
    (hPQ : ∀ ω ∈ W.support, P ω → Q ω) :
    W.mass P ≤ W.mass Q := by
  classical
  unfold mass
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro ω hω
    have hmem := Finset.mem_filter.mp hω
    exact Finset.mem_filter.mpr ⟨hmem.1, hPQ ω hmem.1 hmem.2⟩
  · intro ω hωQ _hωP
    exact W.weight_nonneg ω (Finset.mem_filter.mp hωQ).1

theorem mass_congr {W : FiniteWeight Ω} {P Q : Ω → Prop}
    (hPQ : ∀ ω ∈ W.support, (P ω ↔ Q ω)) :
    W.mass P = W.mass Q := by
  apply le_antisymm
  · exact mass_mono fun ω hω hP => (hPQ ω hω).mp hP
  · exact mass_mono fun ω hω hQ => (hPQ ω hω).mpr hQ

theorem mass_or_le (W : FiniteWeight Ω) (P Q : Ω → Prop) :
    W.mass (fun ω => P ω ∨ Q ω) ≤ W.mass P + W.mass Q := by
  classical
  unfold mass
  simp_rw [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro ω hω
  by_cases hP : P ω <;> by_cases hQ : Q ω <;>
    simp [hP, hQ, W.weight_nonneg ω hω]

theorem mass_biUnion_le {ι : Type*} (W : FiniteWeight Ω)
    (s : Finset ι) (P : ι → Ω → Prop) :
    W.mass (fun ω => ∃ i ∈ s, P i ω) ≤ s.sum (fun i => W.mass (P i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mass]
  | @insert a s ha ih =>
      calc
        W.mass (fun ω => ∃ i ∈ insert a s, P i ω)
            = W.mass (fun ω => P a ω ∨ ∃ i ∈ s, P i ω) := by
                apply mass_congr
                intro ω _
                simp
        _ ≤ W.mass (P a) + W.mass (fun ω => ∃ i ∈ s, P i ω) :=
          mass_or_le W _ _
        _ ≤ W.mass (P a) + s.sum (fun i => W.mass (P i)) := by gcongr
        _ = (insert a s).sum (fun i => W.mass (P i)) := by simp [ha]

theorem exists_of_mass_pos {W : FiniteWeight Ω} {P : Ω → Prop}
    (hpos : 0 < W.mass P) : ∃ ω ∈ W.support, P ω := by
  classical
  by_contra hnone
  have hzero : W.mass P = 0 := by
    unfold mass
    apply Finset.sum_eq_zero
    intro ω hω
    have hP : P ω := (Finset.mem_filter.mp hω).2
    exact False.elim (hnone ⟨ω, (Finset.mem_filter.mp hω).1, hP⟩)
  linarith

/-- If the good event has more mass than a covering failure event, some good
outcome avoids the failure event. -/
theorem exists_good_not_failure {W : FiniteWeight Ω} {Good Failure : Ω → Prop}
    (hmore : W.mass Failure < W.mass Good) :
    ∃ ω ∈ W.support, Good ω ∧ ¬ Failure ω := by
  classical
  by_contra hnone
  have hsub : ∀ ω ∈ W.support, Good ω → Failure ω := by
    intro ω hω hGood
    by_contra hFailure
    exact hnone ⟨ω, hω, hGood, hFailure⟩
  exact (not_lt_of_ge (mass_mono hsub)) hmore

end FiniteWeight

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/Foundations.lean` -/

section
/-!
# Erdős Problem 888: foundational definitions

This file contains the statement layer for Erdős Problem 888 and the
elementary finite-maximum facts needed to use its extremal function.

The definitions `RequiredCondition` and `p` agree with the statement in the
Formal Conjectures repository.  We name the `Nat.findGreatest` expression
`extremalSize` so that later files can work with its specification rather
than unfolding a bounded search.
-/

open _root_.Filter

namespace Erdos888

/-- A set admissible for Erdős Problem 888 at parameter `n`.

Thus `A ⊆ {1, …, n}`, and every ordered quadruple from `A` whose product is
a square satisfies the required multiplicative equality. -/
def RequiredCondition (A : Finset ℕ) (n : ℕ) : Prop :=
  A ⊆ Finset.Ioc 0 n ∧ ∀ᵉ (a ∈ A) (b ∈ A) (c ∈ A) (d ∈ A),
    a ≤ b → b ≤ c → c ≤ d → IsSquare (a * b * c * d) → a * d = b * c

/-- The empty set is admissible for every parameter. -/
theorem requiredCondition_empty (n : ℕ) :
    RequiredCondition (∅ : Finset ℕ) n := by
  simp [RequiredCondition]

/-- Every admissible set has at most `n` elements. -/
theorem requiredCondition_card_le {A : Finset ℕ} {n : ℕ}
    (hA : RequiredCondition A n) : A.card ≤ n := by
  have hcard := Finset.card_le_card hA.1
  simpa using hcard

/-- The scale appearing in the resolved asymptotic form of Erdős Problem
888. -/
noncomputable def scale (n : ℕ) : ℝ :=
  (n : ℝ) * Real.log (Real.log n) / Real.log n

/-- Eventually the Erdős 888 comparison scale is strictly positive. -/
theorem eventually_scale_pos : ∀ᶠ n : ℕ in atTop, 0 < scale n := by
  filter_upwards
    [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_gt_atTop (0 : ℝ)),
      (Real.tendsto_log_atTop.comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
        (eventually_gt_atTop (0 : ℝ))]
    with n hn hlog hloglog
  exact div_pos (mul_pos hn hloglog) hlog

end Erdos888

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/LargestPrimes.lean` -/

/-!
# Erdős Problem 888: the two largest prime factors

This file isolates the elementary factorization used to assign a squarefree
integer with at least two prime factors to a block.  Such an integer has a
unique expression

`a = c * p * q`

in which `p < q` are prime and every prime factor of `c` is smaller than
`p`.  The existence proof explicitly removes the largest and second-largest
members of `a.primeFactors`; the uniqueness theorem is stated independently
of that construction so downstream files can use it directly.
-/

namespace Erdos888

/-- `a = c * p * q`, with `p` and `q` the two largest prime factors of `a`.

The condition on `c.primeFactors` is phrased without a redundant primality
hypothesis: membership in `Nat.primeFactors` already implies primality. -/
def TwoLargestPrimeDecomposition (a c p q : ℕ) : Prop :=
  a = c * p * q ∧
    p.Prime ∧ q.Prime ∧ p < q ∧ Squarefree c ∧
      ∀ r ∈ c.primeFactors, r < p

/-- A squarefree positive integer with at least two distinct prime factors
has a two-largest-prime decomposition. -/
theorem exists_twoLargestPrimeDecomposition {a : ℕ}
    (_ha : 0 < a) (hsq : Squarefree a) (hcard : 2 ≤ a.primeFactors.card) :
    ∃ c p q, TwoLargestPrimeDecomposition a c p q := by
  classical
  let s := a.primeFactors
  have hs_nonempty : s.Nonempty := by
    rw [← Finset.card_pos]
    dsimp [s]
    omega
  let q := s.max' hs_nonempty
  have hq_mem : q ∈ s := by
    dsimp [q]
    exact s.max'_mem hs_nonempty
  have hs_erase_q_nonempty : (s.erase q).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hq_mem]
    change 0 < a.primeFactors.card - 1
    omega
  let p := (s.erase q).max' hs_erase_q_nonempty
  have hp_mem : p ∈ s.erase q := by
    dsimp [p]
    exact (s.erase q).max'_mem hs_erase_q_nonempty
  let t := (s.erase q).erase p
  let c := ∏ r ∈ t, r
  have hq_prime : q.Prime := by
    exact Nat.prime_of_mem_primeFactors (by simpa [s] using hq_mem)
  have hp_prime : p.Prime := by
    exact Nat.prime_of_mem_primeFactors (by
      simpa [s] using Finset.mem_of_mem_erase hp_mem)
  have hp_lt_q : p < q := by
    simpa [q] using s.lt_max'_of_mem_erase_max' hs_nonempty hp_mem
  have ht_subset : t ⊆ s := by
    intro r hr
    exact Finset.mem_of_mem_erase
      (Finset.mem_of_mem_erase (by simpa [t] using hr))
  have ht_prime : ∀ r ∈ t, r.Prime := by
    intro r hr
    exact Nat.prime_of_mem_primeFactors (by simpa [s] using ht_subset hr)
  have hprod_q : (∏ r ∈ s.erase q, r) * q = ∏ r ∈ s, r := by
    simpa using Finset.prod_erase_mul (s := s) (f := fun r : ℕ => r) hq_mem
  have hprod_p : (∏ r ∈ t, r) * p = ∏ r ∈ s.erase q, r := by
    simpa [t] using
      Finset.prod_erase_mul (s := s.erase q) (f := fun r : ℕ => r) hp_mem
  have ha_decomp : a = c * p * q := by
    calc
      a = ∏ r ∈ s, r := by
        simpa [s] using (Nat.prod_primeFactors_of_squarefree hsq).symm
      _ = (∏ r ∈ s.erase q, r) * q := hprod_q.symm
      _ = ((∏ r ∈ t, r) * p) * q := by rw [hprod_p]
      _ = c * p * q := by rfl
  have hc_dvd_a : c ∣ a := by
    refine ⟨p * q, ?_⟩
    simpa [mul_assoc] using ha_decomp
  have hc_squarefree : Squarefree c := hsq.squarefree_of_dvd hc_dvd_a
  have hc_primeFactors : c.primeFactors = t := by
    simpa [c] using Nat.primeFactors_prod ht_prime
  have hc_small : ∀ r ∈ c.primeFactors, r < p := by
    intro r hr
    have hr_t : r ∈ t := by simpa [hc_primeFactors] using hr
    have hr_erase_p : r ∈ (s.erase q).erase p := by simpa [t] using hr_t
    simpa [p] using
      (s.erase q).lt_max'_of_mem_erase_max' hs_erase_q_nonempty hr_erase_p
  exact ⟨c, p, q, ha_decomp, hp_prime, hq_prime, hp_lt_q,
    hc_squarefree, hc_small⟩

end Erdos888

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/BlockEncoding.lean` -/

/-!
# Dyadic blocks and the core-coloured graph for Erdős problem 888

This file contains the finite, combinatorial part of the two-largest-prime
encoding.  The dyadic intervals use the convention `(2^i, 2^(i+1)]`; this is
the convention that makes adjacent blocks literally disjoint.  A generic
finite maximum-cut lemma supplies the bipartition needed when the two prime
scales agree.

The main arithmetic result is `coreGraph_no_double_rectangle`.  Its proof is
worth isolating: the four alternating edges of two alleged rectangles have a
square product.  Sorting them and applying `RequiredCondition` produces one
of the three possible pair-product equalities.  Cancellation then forces the
two cores, the two left endpoints, or the two right endpoints to coincide.
-/

namespace Erdos888

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## Dyadic prime blocks -/

/-- The primes in the half-open dyadic interval `(2^i, 2^(i+1)]`. -/
def dyadicPrimeBlock (i : ℕ) : Finset ℕ :=
  (Finset.Ioc (2 ^ i) (2 ^ (i + 1))).filter Nat.Prime

@[simp] theorem mem_dyadicPrimeBlock {i p : ℕ} :
    p ∈ dyadicPrimeBlock i ↔ Nat.Prime p ∧ 2 ^ i < p ∧ p ≤ 2 ^ (i + 1) := by
  simp only [dyadicPrimeBlock, Finset.mem_filter, Finset.mem_Ioc]
  tauto

theorem prime_of_mem_dyadicPrimeBlock {i p : ℕ}
    (hp : p ∈ dyadicPrimeBlock i) : Nat.Prime p :=
  (mem_dyadicPrimeBlock.1 hp).1

theorem lower_lt_of_mem_dyadicPrimeBlock {i p : ℕ}
    (hp : p ∈ dyadicPrimeBlock i) : 2 ^ i < p :=
  (mem_dyadicPrimeBlock.1 hp).2.1

theorem le_upper_of_mem_dyadicPrimeBlock {i p : ℕ}
    (hp : p ∈ dyadicPrimeBlock i) : p ≤ 2 ^ (i + 1) :=
  (mem_dyadicPrimeBlock.1 hp).2.2

/-- With the `(2^i,2^(i+1)]` convention, the correct block index is the
floor binary logarithm of `p - 1`. -/
def dyadicIndex (p : ℕ) : ℕ := Nat.log 2 (p - 1)

theorem prime_mem_dyadicPrimeBlock {p : ℕ} (hp : Nat.Prime p) :
    p ∈ dyadicPrimeBlock (dyadicIndex p) := by
  rw [mem_dyadicPrimeBlock]
  have hp2 : 2 ≤ p := hp.two_le
  have hpred : p - 1 ≠ 0 := by omega
  have hlo : 2 ^ Nat.log 2 (p - 1) ≤ p - 1 :=
    Nat.pow_log_le_self 2 hpred
  have hhi : p - 1 < 2 ^ (Nat.log 2 (p - 1) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) (p - 1)
  change Nat.Prime p ∧ 2 ^ Nat.log 2 (p - 1) < p ∧
    p ≤ 2 ^ (Nat.log 2 (p - 1) + 1)
  exact ⟨hp, by omega, by omega⟩

theorem dyadicPrimeBlock_disjoint {i j : ℕ} (hij : i ≠ j) :
    Disjoint (dyadicPrimeBlock i) (dyadicPrimeBlock j) := by
  rw [Finset.disjoint_left]
  intro p hpi hpj
  have hi := (mem_dyadicPrimeBlock.1 hpi).2
  have hj := (mem_dyadicPrimeBlock.1 hpj).2
  rcases lt_or_gt_of_ne hij with hij | hji
  · have hpows : 2 ^ (i + 1) ≤ 2 ^ j :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · have hpows : 2 ^ (j + 1) ≤ 2 ^ i :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-! ## A finite maximum-cut lemma

The edge objects below may carry arbitrary extra data (in the application,
their core/colour).  Only the two endpoint maps are used by the cut.  Thus
parallel endpoint-pairs with different colours are counted separately.
-/

variable {V : Type u} {E : Type v}

/-! ## Core-coloured graphs -/

/-- A prime lies strictly above every prime divisor of a core. -/
def PrimeAboveCore (c p : ℕ) : Prop :=
  Nat.Prime p ∧ ∀ q, Nat.Prime q → q ∣ c → q < p

theorem PrimeAboveCore.prime {c p : ℕ} (h : PrimeAboveCore c p) : Nat.Prime p :=
  h.1

/-- The edge of colour/core `c` between endpoint primes `u` and `v`.
The `PrimeAboveCore` clauses say precisely that the endpoints occur after
every prime already present in the core. -/
structure CoreGraph (A : Finset ℕ) (c u v : ℕ) : Prop where
  core_pos : 0 < c
  left_above : PrimeAboveCore c u
  right_above : PrimeAboveCore c v
  endpoint_ne : u ≠ v
  mem : c * u * v ∈ A

theorem CoreGraph.left_prime {A : Finset ℕ} {c u v : ℕ}
    (h : CoreGraph A c u v) : Nat.Prime u :=
  h.left_above.prime

theorem CoreGraph.right_prime {A : Finset ℕ} {c u v : ℕ}
    (h : CoreGraph A c u v) : Nat.Prime v :=
  h.right_above.prime

/-- A (labelled) complete `2 × 2` rectangle in a bipartite relation. -/
structure CompleteRectangle (G : ℕ → ℕ → Prop) (p q r s : ℕ) : Prop where
  left_ne : p ≠ q
  right_ne : r ≠ s
  nw : G p r
  ne : G p s
  sw : G q r
  se : G q s

/-- Two ordered pairs represent the same unordered pair. -/
private def SamePair {α : Type*} (a b c d : α) : Prop :=
  (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- The first two and last two entries give the same partition into two
unordered pairs as the four entries on the right. -/
private def SamePartition {α : Type*} (a b c d w x y z : α) : Prop :=
  (SamePair a b w x ∧ SamePair c d y z) ∨
  (SamePair a b y z ∧ SamePair c d w x)

private theorem finFour_pairing (a b c d : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    SamePartition a b c d 0 1 2 3 ∨
    SamePartition a b c d 0 2 1 3 ∨
    SamePartition a b c d 0 3 1 2 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp_all [SamePartition, SamePair]

private theorem pairing_of_perm (f : Fin 4 → ℕ) (σ : Equiv.Perm (Fin 4))
    (h : f (σ 0) * f (σ 3) = f (σ 1) * f (σ 2)) :
    f 0 * f 1 = f 2 * f 3 ∨
    f 0 * f 2 = f 1 * f 3 ∨
    f 0 * f 3 = f 1 * f 2 := by
  have hne {i j : Fin 4} (hij : i ≠ j) : σ i ≠ σ j :=
    fun hs ↦ hij (σ.injective hs)
  rcases finFour_pairing (σ 0) (σ 3) (σ 1) (σ 2)
      (hne (by decide)) (hne (by decide)) (hne (by decide))
      (hne (by decide)) (hne (by decide)) (hne (by decide)) with hp | hp | hp
  · left
    simp [SamePartition, SamePair] at hp
    rcases hp with hp | hp <;> rcases hp with ⟨hp, hq⟩ <;>
      rcases hp with hp | hp <;> rcases hq with hq | hq <;>
      rcases hp with ⟨hp₁, hp₂⟩ <;> rcases hq with ⟨hq₁, hq₂⟩ <;>
      simp_all [Nat.mul_comm]
  · right; left
    simp [SamePartition, SamePair] at hp
    rcases hp with hp | hp <;> rcases hp with ⟨hp, hq⟩ <;>
      rcases hp with hp | hp <;> rcases hq with hq | hq <;>
      rcases hp with ⟨hp₁, hp₂⟩ <;> rcases hq with ⟨hq₁, hq₂⟩ <;>
      simp_all [Nat.mul_comm]
  · right; right
    simp [SamePartition, SamePair] at hp
    rcases hp with hp | hp <;> rcases hp with ⟨hp, hq⟩ <;>
      rcases hp with hp | hp <;> rcases hq with hq | hq <;>
      rcases hp with ⟨hp₁, hp₂⟩ <;> rcases hq with ⟨hq₁, hq₂⟩ <;>
      simp_all [Nat.mul_comm]

/-- The sorted consequence of `RequiredCondition`, in a form independent of
which of the four inputs is smallest. -/
theorem requiredCondition_pairing {A : Finset ℕ} {n a b c d : ℕ}
    (hA : RequiredCondition A n)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hsq : IsSquare (a * b * c * d)) :
    a * b = c * d ∨ a * c = b * d ∨ a * d = b * c := by
  let f : Fin 4 → ℕ := ![a, b, c, d]
  let σ : Equiv.Perm (Fin 4) := Tuple.sort f
  have hmem (i : Fin 4) : f i ∈ A := by
    fin_cases i <;> simp [f, ha, hb, hc, hd]
  have hmono : Monotone (f ∘ σ) := Tuple.monotone_sort f
  have h01 : f (σ 0) ≤ f (σ 1) := hmono (by decide)
  have h12 : f (σ 1) ≤ f (σ 2) := hmono (by decide)
  have h23 : f (σ 2) ≤ f (σ 3) := hmono (by decide)
  have hprod : f (σ 0) * f (σ 1) * f (σ 2) * f (σ 3) = a * b * c * d := by
    have hp := Equiv.prod_comp σ f
    calc
      f (σ 0) * f (σ 1) * f (σ 2) * f (σ 3) = ∏ i, f (σ i) := by
        norm_num [Fin.prod_univ_succ]
        rw [show Fin.succ (2 : Fin 3) = (3 : Fin 4) by rfl]
        ring
      _ = ∏ i, f i := hp
      _ = a * b * c * d := by
        norm_num [f, Fin.prod_univ_succ]
        ring
  have hsq' : IsSquare (f (σ 0) * f (σ 1) * f (σ 2) * f (σ 3)) := by
    rw [hprod]
    exact hsq
  have heq := hA.2 (f (σ 0)) (hmem _) (f (σ 1)) (hmem _)
    (f (σ 2)) (hmem _) (f (σ 3)) (hmem _) h01 h12 h23 hsq'
  simpa [f] using pairing_of_perm f σ heq

/-- A rectangle cannot occur in two distinct core colours. -/
theorem coreGraph_no_double_rectangle {A : Finset ℕ} {n c d p q r s : ℕ}
    (hA : RequiredCondition A n)
    (hc : CompleteRectangle (CoreGraph A c) p q r s)
    (hd : CompleteRectangle (CoreGraph A d) p q r s) :
    c = d := by
  let x₁ := c * p * r
  let x₂ := c * q * s
  let x₃ := d * p * s
  let x₄ := d * q * r
  have hx₁ : x₁ ∈ A := hc.nw.mem
  have hx₂ : x₂ ∈ A := hc.se.mem
  have hx₃ : x₃ ∈ A := hd.ne.mem
  have hx₄ : x₄ ∈ A := hd.sw.mem
  have hsq : IsSquare (x₁ * x₂ * x₃ * x₄) := by
    refine ⟨c * d * p * q * r * s, ?_⟩
    dsimp [x₁, x₂, x₃, x₄]
    ring
  rcases requiredCondition_pairing hA hx₁ hx₂ hx₃ hx₄ hsq with h | h | h
  · have hnorm : c ^ 2 * (p * q * r * s) = d ^ 2 * (p * q * r * s) := by
      dsimp [x₁, x₂, x₃, x₄] at h
      calc
        c ^ 2 * (p * q * r * s) = (c * p * r) * (c * q * s) := by ring
        _ = (d * p * s) * (d * q * r) := h
        _ = d ^ 2 * (p * q * r * s) := by ring
    have hcommon : 0 < p * q * r * s := by
      exact mul_pos (mul_pos (mul_pos hc.nw.left_prime.pos hc.se.left_prime.pos)
        hc.nw.right_prime.pos) hc.se.right_prime.pos
    exact Nat.pow_left_injective (by decide) (Nat.mul_right_cancel hcommon hnorm)
  · have hnorm : p ^ 2 * (c * d * r * s) = q ^ 2 * (c * d * r * s) := by
      dsimp [x₁, x₂, x₃, x₄] at h
      calc
        p ^ 2 * (c * d * r * s) = (c * p * r) * (d * p * s) := by ring
        _ = (c * q * s) * (d * q * r) := h
        _ = q ^ 2 * (c * d * r * s) := by ring
    have hcommon : 0 < c * d * r * s := by
      exact mul_pos (mul_pos (mul_pos hc.nw.core_pos hd.nw.core_pos)
        hc.nw.right_prime.pos) hc.ne.right_prime.pos
    exact (hc.left_ne (Nat.pow_left_injective (by decide)
      (Nat.mul_right_cancel hcommon hnorm))).elim
  · have hnorm : r ^ 2 * (c * d * p * q) = s ^ 2 * (c * d * p * q) := by
      dsimp [x₁, x₂, x₃, x₄] at h
      calc
        r ^ 2 * (c * d * p * q) = (c * p * r) * (d * q * r) := by ring
        _ = (c * q * s) * (d * p * s) := h
        _ = s ^ 2 * (c * d * p * q) := by ring
    have hcommon : 0 < c * d * p * q := by
      exact mul_pos (mul_pos (mul_pos hc.nw.core_pos hd.nw.core_pos)
        hc.nw.left_prime.pos) hc.sw.left_prime.pos
    exact (hc.right_ne (Nat.pow_left_injective (by decide)
      (Nat.mul_right_cancel hcommon hnorm))).elim

/-! ## Canonical finite covering by dyadic core edges

The analytic argument needs a genuinely finite partition, not merely the
existence of a decomposition for each integer.  We choose the unique
two-largest-prime coordinates, store their dyadic indices in an edge object,
and partition those objects by the finite key `(i,j,c)`.
-/

end

end Erdos888

/-! ### Upstream module `/tmp/plby-fresh/src/latest/Util/Density.lean` -/

/-!
# Density Utilities

Original license: Apache 2.0. This file has been modified.

Definitions and elementary facts for upper, lower, and natural density relative to
locally finite ordered intervals.
-/

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos469.lean` -/

namespace Erdos469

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

/-- The classical linear Mertens product is nonnegative. -/
theorem linearMertensProduct_nonneg (x : Nat) :
    0 <= (primesThrough x).prod mertensLinearFactor := by
  apply Finset.prod_nonneg
  intro p hp
  have hpR : (1 : Real) <= p := by
    exact_mod_cast (mem_primesThrough.mp hp).1.one_le
  simp only [mertensLinearFactor, zpow_neg, zpow_ofNat, sub_nonneg]
  simpa using inv_le_one_of_one_le₀ hpR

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

noncomputable section

/-- A prime `p` is a largest prime factor of `n`. -/
def IsLargestPrimeFactor (n p : Nat) : Prop :=
  p.Prime /\ p ∣ n /\ forall r, r.Prime -> r ∣ n -> r <= p

/-- A total canonical choice of largest prime factor. The default branch is
used only for `0` and `1`. -/
noncomputable def largestPrimeFactor (n : Nat) : Nat :=
  if h : n.primeFactors.Nonempty then n.primeFactors.max' h else 1

theorem primeFactors_nonempty_of_one_lt {n : Nat} (hn : 1 < n) :
    n.primeFactors.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hempty
  have hzeroOrOne := Nat.primeFactors_eq_empty.mp hempty
  omega

/-- The canonical choice is a largest prime factor for every `n > 1`. -/
theorem largestPrimeFactor_spec {n : Nat} (hn : 1 < n) :
    IsLargestPrimeFactor n (largestPrimeFactor n) := by
  classical
  have hnonempty := primeFactors_nonempty_of_one_lt hn
  have hmem : largestPrimeFactor n ∈ n.primeFactors := by
    simpa [largestPrimeFactor, hnonempty] using
      Finset.max'_mem n.primeFactors hnonempty
  refine ⟨Nat.prime_of_mem_primeFactors hmem,
    Nat.dvd_of_mem_primeFactors hmem, ?_⟩
  intro r hr hrdvd
  have hrmem : r ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hr, hrdvd, (by omega : n ≠ 0)⟩
  simpa [largestPrimeFactor, hnonempty] using
    Finset.le_max' n.primeFactors r hrmem

theorem IsLargestPrimeFactor.prime {n p : Nat} (h : IsLargestPrimeFactor n p) :
    p.Prime := h.1

theorem IsLargestPrimeFactor.dvd {n p : Nat} (h : IsLargestPrimeFactor n p) :
    p ∣ n := h.2.1

end

/-!
## Natural density of pseudoperfect numbers

The convergence theorem above implies that the pseudoperfect numbers have a
natural density. The following argument also proves that this density lies
strictly between zero and one.
-/

end Erdos469

/-! ### Upstream module `/tmp/plby-fresh/src/latest/PrimeNumberTheoremAnd/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean` -/

section

open _root_.Filter _root_.Real

open _root_.Real in
/-- log^b x / x^a goes to zero at infinity if a is positive. -/
private theorem _root_.Real.tendsto_pow_log_div_pow_atTop (a : ℝ) (b : ℝ) (ha : 0 < a) :
    Filter.Tendsto (fun x ↦ log x ^ b / x^a) Filter.atTop (nhds 0) := by
  apply Asymptotics.isLittleO_iff_tendsto' _|>.mp <| isLittleO_log_rpow_rpow_atTop _ ha
  filter_upwards [eventually_gt_atTop 0] with x hx
  intro h
  rw [rpow_eq_zero hx.le ha.ne.symm] at h
  exfalso
  linarith

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/PrimeNumberTheoremAnd/Sobolev.lean` -/

section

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

/-! ### Upstream module `/tmp/plby-fresh/src/latest/PrimeNumberTheoremAnd/Fourier.lean` -/

section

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

/-! ### Upstream module `/tmp/plby-fresh/src/latest/PrimeNumberTheoremAnd/Defs.lean` -/

section

open scoped ArithmeticFunction.Omega _root_.Chebyshev

noncomputable abbrev Psi (x : ℝ) : ℝ := ψ x

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/PrimeNumberTheoremAnd/Mathlib/Analysis/Asymptotics/Asymptotics.lean` -/

section

open _root_.Filter _root_.Topology

section
variable {α : Type*} {β : Type*} {E : Type*} {F : Type*} {G : Type*} {E' : Type*}
  {F' : Type*} {G' : Type*} {E'' : Type*} {F'' : Type*} {G'' : Type*} {R : Type*}
  {R' : Type*} {𝕜 : Type*} {𝕜' : Type*}

variable [Norm E] [Norm F] [Norm G]

open _root_.Asymptotics in
private theorem _root_.Asymptotics.IsBigO.natCast {f g : ℝ → E} (h : f =O[atTop] g) :
    (fun n : ℕ => f n) =O[atTop] fun n : ℕ => g n :=
  h.comp_tendsto tendsto_natCast_atTop_atTop

end

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/PrimeNumberTheoremAnd/Mathlib/Algebra/Notation/Support.lean` -/

/-! ### Upstream module `/tmp/plby-fresh/src/latest/PrimeNumberTheoremAnd/SmoothExistence.lean` -/

section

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

/-! ### Upstream module `/tmp/plby-fresh/src/latest/PrimeNumberTheoremAnd/Wiener.lean` -/

section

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
private lemma _root_.Finset.sum_shift_front {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = u 0 + cumsum (shift u) n := by
  simp_rw [add_comm n, cumsum, Finset.sum_range_add, Finset.sum_range_one, add_comm 1] ; rfl

open _root_.Finset in
private lemma _root_.Finset.sum_shift_back {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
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
private lemma _root_.Filter.EventuallyEq.summable {u v : ℕ → ℝ} (h : u =ᶠ[atTop] v) (hu : Summable v) :
    Summable u :=
  summable_of_isBigO_nat hu h.isBigO

lemma summable_congr_ae {u v : ℕ → ℝ} (huv : u =ᶠ[atTop] v) : Summable u ↔ Summable v := by
  constructor <;> intro h <;> simp [huv.summable, huv.symm.summable, h]

private lemma _root_.BoundedAtFilter.add_const {u : ℕ → ℝ} {c : ℝ} :
    BoundedAtFilter atTop (fun n => u n + c) ↔ BoundedAtFilter atTop u := by
  have : u = fun n => (u n + c) + (-c) := by ext n ; ring
  simp only [BoundedAtFilter]
  constructor <;> intro h
  on_goal 1 => rw [this]
  all_goals { exact h.add (const_boundedAtFilter _ _) }

private lemma _root_.BoundedAtFilter.comp_add {u : ℕ → ℝ} {N : ℕ} :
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
    tendsto_atTop.mp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) 1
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
  have l2 : ∀ᶠ x : ℝ in atTop, 0 ≤ log x := tendsto_atTop.mp tendsto_log_atTop 0
  have l3 : ∀ᶠ x : ℝ in atTop, 0 ≤ log (a * x + b) :=
    tendsto_atTop.mp (tendsto_log_atTop.comp (tendsto_mul_add_atTop ha b)) 0
  have l5 : ∀ᶠ x : ℝ in atTop, 1 ≤ a * x + b := tendsto_atTop.mp (tendsto_mul_add_atTop ha b) 1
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
private lemma _root_.Asymptotics.IsBigO.add_isLittleO_right {f g : ℝ → ℝ} (h : g =o[atTop] f) :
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
private lemma _root_.Asymptotics.IsBigO.sq {α : Type*} [Preorder α] {f g : α → ℝ} (h : f =O[atTop] g) :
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
private lemma _root_.Real.log_eventually_gt_atTop (a : ℝ) :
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

/-! ### Upstream module `/tmp/plby-fresh/src/latest/PrimeNumberTheoremAnd/Consequences.lean` -/

section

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
private theorem _root_.Asymptotics.IsEquivalent.add_isLittleO'' {α : Type*} {β : Type*} [NormedAddCommGroup β]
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

noncomputable def R (x : ℝ) : ℝ := Psi x - x

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/PrimeEstimates.lean` -/

section
/-!
# Coarse prime estimates for Erdős Problem 888

This file packages the elementary analytic number theory used by the dyadic
argument.  The estimates deliberately use the regularized logarithm
`lambda x = log (e * x)`: on positive inputs this is `1 + log x`, so it stays
positive down to `x = 1` while remaining equivalent to `log x` at infinity.
-/

open _root_.Filter _root_.Finset _root_.Real _root_.Set _root_.MeasureTheory _root_.Asymptotics
namespace Erdos888

noncomputable section

/-- The regularized logarithm used throughout the dyadic estimates. -/
def lambda (x : ℝ) : ℝ :=
  Real.log (Real.exp 1 * x)

lemma lambda_eq_one_add_log {x : ℝ} (hx : x ≠ 0) :
    lambda x = 1 + Real.log x := by
  rw [lambda, Real.log_mul (Real.exp_ne_zero 1) hx, Real.log_exp]

lemma lambda_pos {x : ℝ} (hx : 1 ≤ x) : 0 < lambda x := by
  rw [lambda_eq_one_add_log (by linarith)]
  have := Real.log_nonneg hx
  linarith

lemma lambda_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    lambda x ≤ lambda y := by
  rw [lambda_eq_one_add_log hx.ne']
  rw [lambda_eq_one_add_log (hx.trans_le hxy).ne']
  simpa [add_comm] using add_le_add_left (Real.log_le_log hx hxy) 1

/-- The finite set of primes at most `n`. -/
def primesUpTo (n : ℕ) : Finset ℕ :=
  Nat.primesLE n

@[simp] lemma mem_primesUpTo {p n : ℕ} :
    p ∈ primesUpTo n ↔ p.Prime ∧ p ≤ n := by
  rw [primesUpTo, Nat.mem_primesLE]
  tauto

@[simp] lemma card_primesUpTo (n : ℕ) :
    (primesUpTo n).card = Nat.primeCounting n := by
  exact Nat.primesLE_card_eq_primeCounting n

/-- Primes in the dyadic interval `(X, 2X]`. -/
def dyadicPrimes (X : ℕ) : Finset ℕ :=
  (primesUpTo (2 * X)).filter fun p ↦ X < p

@[simp] lemma mem_dyadicPrimes {p X : ℕ} :
    p ∈ dyadicPrimes X ↔ p.Prime ∧ X < p ∧ p ≤ 2 * X := by
  simp only [dyadicPrimes, mem_filter, mem_primesUpTo]
  tauto

/-- On natural inputs, replacing `log` by `lambda` changes the standard
prime-counting CS.scale by at most an absolute constant. -/
lemma nat_div_log_isBigO_nat_div_lambda :
    (fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) / lambda (n : ℝ)) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by positivity
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlogOne : 1 ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hnpos]
    exact Real.exp_one_lt_three.le.trans hnR
  have hlambda : 0 < lambda (n : ℝ) := lambda_pos (by linarith)
  have hlambda_le : lambda (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    rw [lambda_eq_one_add_log hnpos.ne']
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity) hlog.le),
    abs_of_nonneg (div_nonneg (by positivity) hlambda.le)]
  have hinv : (1 : ℝ) / Real.log (n : ℝ) ≤ 2 / lambda (n : ℝ) := by
    rw [div_le_div_iff₀ hlog hlambda]
    simpa using hlambda_le
  calc
    (n : ℝ) / Real.log (n : ℝ) = (n : ℝ) * (1 / Real.log (n : ℝ)) := by
      ring
    _ ≤ (n : ℝ) * (2 / lambda (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = 2 * ((n : ℝ) / lambda (n : ℝ)) := by ring

/-- The prime-counting function has the uniform coarse CS.scale needed in all
dyadic blocks. -/
theorem primeCounting_isBigO_scale :
    (fun n : ℕ ↦ (Nat.primeCounting n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) / lambda (n : ℝ)) := by
  have hpi := pi_alt'.isBigO.comp_tendsto tendsto_natCast_atTop_atTop
  have hpiNat :
      (fun n : ℕ ↦ (Nat.primeCounting n : ℝ)) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ)) := by
    simpa only [Function.comp_def, Nat.floor_natCast] using hpi
  exact hpiNat.trans nat_div_log_isBigO_nat_div_lambda

private lemma primeCounting_le_self_aux (n : ℕ) : Nat.primeCounting n ≤ n := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  calc
    n.primesLE.card ≤ (Finset.Icc 1 n).card := by
      apply Finset.card_le_card
      intro p hp
      have hp' := Nat.mem_primesLE.mp hp
      exact Finset.mem_Icc.mpr ⟨hp'.2.one_le, hp'.1⟩
    _ = n := by simp

/-- A single positive constant controls the prime-counting estimate at every
natural input, including the finite prefix hidden by `IsBigO`. -/
theorem exists_forall_primeCounting_le_scale :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (Nat.primeCounting n : ℝ) ≤ C * ((n : ℝ) / lambda (n : ℝ)) := by
  obtain ⟨C, hC⟩ := primeCounting_isBigO_scale.bound
  obtain ⟨N, hN⟩ := eventually_atTop.1 hC
  let N₀ : ℕ := max N 1
  let C₀ : ℝ := max 1 (max |C| (lambda (N₀ : ℝ)))
  refine ⟨C₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n ↦ ?_⟩
  obtain rfl | hnpos := n.eq_zero_or_pos
  · simp [lambda]
  have hnOne : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
  have hlamn : 0 < lambda (n : ℝ) := lambda_pos hnOne
  have hscale : 0 ≤ (n : ℝ) / lambda (n : ℝ) := by positivity
  by_cases hnN : N₀ ≤ n
  · have hb := hN n ((le_max_left N 1).trans hnN)
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (Nat.primeCounting n : ℝ)),
      Real.norm_of_nonneg hscale] at hb
    calc
      (Nat.primeCounting n : ℝ) ≤ C * ((n : ℝ) / lambda (n : ℝ)) := hb
      _ ≤ |C| * ((n : ℝ) / lambda (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) hscale
      _ ≤ C₀ * ((n : ℝ) / lambda (n : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ hscale
        exact (le_max_left |C| (lambda (N₀ : ℝ))).trans (le_max_right 1 _)
  · have hnN₀ : n ≤ N₀ := by omega
    have hN₀One : (1 : ℝ) ≤ N₀ := by
      exact_mod_cast (show 1 ≤ N₀ by simp [N₀])
    have hlamN₀ : lambda (n : ℝ) ≤ lambda (N₀ : ℝ) := by
      apply lambda_mono (by positivity)
      exact_mod_cast hnN₀
    have hpi : (Nat.primeCounting n : ℝ) ≤ n := by
      exact_mod_cast primeCounting_le_self_aux n
    calc
      (Nat.primeCounting n : ℝ) ≤ n := hpi
      _ = lambda (n : ℝ) * ((n : ℝ) / lambda (n : ℝ)) := by
        field_simp
      _ ≤ lambda (N₀ : ℝ) * ((n : ℝ) / lambda (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hlamN₀ hscale
      _ ≤ C₀ * ((n : ℝ) / lambda (n : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ hscale
        exact (le_max_right |C| (lambda (N₀ : ℝ))).trans (le_max_right 1 _)

/-- The dyadic prime-count estimate with one constant valid at every natural
CS.scale (rather than only eventually). -/
theorem exists_forall_dyadicPrimeCount_le_scale :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ,
      ((dyadicPrimes X).card : ℝ) ≤ C * ((X : ℝ) / lambda (X : ℝ)) := by
  obtain ⟨C, hCpos, hC⟩ := exists_forall_primeCounting_le_scale
  refine ⟨2 * C, mul_pos (by norm_num) hCpos, fun X ↦ ?_⟩
  obtain rfl | hXpos := X.eq_zero_or_pos
  · simp [dyadicPrimes, primesUpTo, lambda]
  have hXOne : (1 : ℝ) ≤ X := by exact_mod_cast hXpos
  have hlamX : 0 < lambda (X : ℝ) := lambda_pos hXOne
  have hlam2X : 0 < lambda ((2 * X : ℕ) : ℝ) :=
    lambda_pos (by exact_mod_cast (show 1 ≤ 2 * X by omega))
  have hlamMono : lambda (X : ℝ) ≤ lambda ((2 * X : ℕ) : ℝ) := by
    apply lambda_mono (by positivity)
    exact_mod_cast (show X ≤ 2 * X by omega)
  have hcard : ((dyadicPrimes X).card : ℝ) ≤ Nat.primeCounting (2 * X) := by
    have hcardNat : (dyadicPrimes X).card ≤ (primesUpTo (2 * X)).card := by
      exact Finset.card_filter_le _ _
    rw [card_primesUpTo] at hcardNat
    exact_mod_cast hcardNat
  calc
    ((dyadicPrimes X).card : ℝ) ≤ Nat.primeCounting (2 * X) := hcard
    _ ≤ C * (((2 * X : ℕ) : ℝ) / lambda ((2 * X : ℕ) : ℝ)) := hC _
    _ ≤ C * (((2 * X : ℕ) : ℝ) / lambda (X : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hCpos.le
      exact div_le_div_of_nonneg_left (by positivity) hlamX hlamMono
    _ = (2 * C) * ((X : ℝ) / lambda (X : ℝ)) := by
      norm_num
      ring

/-- The real primorial through `n`. -/
def primePrimorial (n : ℕ) : ℝ :=
  ∏ p ∈ primesUpTo n, (p : ℝ)

lemma primePrimorial_eq_exp_theta (n : ℕ) :
    primePrimorial n = Real.exp (Chebyshev.theta (n : ℝ)) := by
  rw [primePrimorial, Chebyshev.theta_eq_sum_primesLE_log, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Real.exp_log]
  exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos

/-- The Euler product `∏_{p≤n}(1+1/p)`. -/
def primeEulerProduct (n : ℕ) : ℝ :=
  ∏ p ∈ primesUpTo n, (1 + (p : ℝ)⁻¹)

lemma primesUpTo_eq_primesThrough (n : ℕ) :
    primesUpTo n = Erdos469.primesThrough n := by
  ext p
  simp only [mem_primesUpTo, Erdos469.mem_primesThrough]

/-- The coarse Mertens upper estimate required by the divisor expansion. -/
theorem primeEulerProduct_le {n : ℕ} (hn : 2 ≤ n) :
    primeEulerProduct n ≤
      Real.exp Erdos469.reciprocalPrimeMertensConstant * Real.log (n : ℝ) := by
  have hmertens := Erdos469.abs_primeReciprocalSum_sub_logLog_le hn
  have hsum :
      (∑ p ∈ primesUpTo n, (p : ℝ)⁻¹) ≤
        Real.log (Real.log (n : ℝ)) + Erdos469.reciprocalPrimeMertensConstant := by
    rw [primesUpTo_eq_primesThrough]
    rw [← Erdos469.primeReciprocalSum]
    linarith [le_abs_self
      (Erdos469.primeReciprocalSum n - Real.log (Real.log (n : ℝ)))]
  have hlog : 0 < Real.log (n : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
  calc
    primeEulerProduct n ≤
        Real.exp (∑ p ∈ primesUpTo n, (p : ℝ)⁻¹) := by
      exact Real.prod_one_add_le_exp_sum _ fun p ↦ inv_nonneg.mpr (by positivity)
    _ ≤ Real.exp (Real.log (Real.log (n : ℝ)) +
        Erdos469.reciprocalPrimeMertensConstant) := Real.exp_le_exp.mpr hsum
    _ = Real.exp Erdos469.reciprocalPrimeMertensConstant * Real.log (n : ℝ) := by
      rw [Real.exp_add, Real.exp_log hlog]
      ring

/-- The weighted prime sum appearing in the Rankin bound. -/
def primeThreeQuarterSum (n : ℕ) : ℝ :=
  ∑ p ∈ primesUpTo n, (p : ℝ) ^ (-(3 / 4 : ℝ))

private noncomputable def primeLogThreeQuarterSum (n : ℕ) : ℝ :=
  ∑ p ∈ primesUpTo n,
    Real.log (p : ℝ) * (p : ℝ) ^ (-(3 / 4 : ℝ))

private lemma sum_range_succ_rpow_neg_le (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (N : ℕ) (hN : 1 ≤ N) :
    (∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ) ^ (-a)) ≤
      1 + ((N : ℝ) ^ (1 - a) - 1) / (1 - a) := by
  let f : ℝ → ℝ := fun x ↦ x ^ (-a)
  have hf : AntitoneOn f (Icc ((1 : ℕ) : ℝ) (N : ℝ)) := by
    exact (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (neg_nonpos.mpr ha0)).mono
      (by
        intro x hx
        norm_num at hx ⊢
        exact zero_lt_one.trans_le hx.1)
  have htail := AntitoneOn.sum_le_integral_Ico (f := f) hN hf
  have hsum :
      (∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ) ^ (-a)) =
        1 + ∑ j ∈ Finset.Ico 1 N, ((j + 1 : ℕ) : ℝ) ^ (-a) := by
    obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    rw [Finset.sum_range_succ', Finset.sum_Ico_eq_sum_range]
    rw [add_comm]
    norm_num
    congr 1
    funext j
    congr 1
    ring
  rw [hsum]
  gcongr
  calc
    (∑ j ∈ Finset.Ico 1 N, ((j + 1 : ℕ) : ℝ) ^ (-a))
        ≤ ∫ x in (1 : ℝ)..(N : ℝ), x ^ (-a) := by simpa [f] using htail
    _ = ((N : ℝ) ^ (1 - a) - 1) / (1 - a) := by
      rw [integral_rpow]
      · norm_num
        ring_nf
      · left
        linarith

private lemma sum_Icc_rpow_neg_three_quarters_le (N : ℕ) (hN : 1 ≤ N) :
    (∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ (-(3 / 4 : ℝ))) ≤
      4 * (N : ℝ) ^ (1 / 4 : ℝ) := by
  calc
    (∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ (-(3 / 4 : ℝ))) =
        ∑ j ∈ Finset.range N,
          ((j + 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) := by
      rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j hj
      congr 2
      ring
    _ ≤ 1 + ((N : ℝ) ^ (1 - (3 / 4 : ℝ)) - 1) /
          (1 - (3 / 4 : ℝ)) :=
      sum_range_succ_rpow_neg_le (3 / 4 : ℝ) (by norm_num)
        (by norm_num) N hN
    _ ≤ 4 * (N : ℝ) ^ (1 / 4 : ℝ) := by
      have hp : 0 ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_nonneg (by positivity) _
      norm_num at hp ⊢
      linarith

private noncomputable def primeLogIndicator (m : ℕ) : ℝ :=
  if m.Prime then Real.log (m : ℝ) else 0

private lemma sum_primeLogIndicator_eq_theta (x : ℝ) :
    (∑ m ∈ Finset.Icc 0 ⌊x⌋₊, primeLogIndicator m) = Chebyshev.theta x := by
  rw [Chebyshev.theta_eq_sum_Icc]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m _
  simp [primeLogIndicator]

private lemma primeLogThreeQuarterSum_eq (n : ℕ) :
    primeLogThreeQuarterSum n =
      (n : ℝ) ^ (-(3 / 4 : ℝ)) * Chebyshev.theta n +
        (3 / 4 : ℝ) *
          ∫ t in Set.Ioc 2 (n : ℝ),
            t ^ (-(7 / 4 : ℝ)) * Chebyshev.theta t := by
  let f : ℝ → ℝ := fun x ↦ x ^ (-(3 / 4 : ℝ))
  have hf_diff : ∀ t ∈ Set.Icc (2 : ℝ) n, DifferentiableAt ℝ f t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact (Real.hasDerivAt_rpow_const (Or.inl ht0)).differentiableAt
  have hderiv : ∀ t ∈ Set.Icc (2 : ℝ) n,
      deriv f t = -(3 / 4 : ℝ) * t ^ (-(7 / 4 : ℝ)) := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    rw [(Real.hasDerivAt_rpow_const (x := t) (p := -(3 / 4 : ℝ))
      (Or.inl ht0)).deriv]
    norm_num [f]
  have hcont : ContinuousOn (fun t : ℝ ↦
      -(3 / 4 : ℝ) * t ^ (-(7 / 4 : ℝ))) (Set.Icc 2 n) := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact continuousWithinAt_const.mul
      (Real.continuousAt_rpow_const t (-(7 / 4 : ℝ))
        (Or.inl ht0)).continuousWithinAt
  have hf_int : IntegrableOn (deriv f) (Set.Icc (2 : ℝ) n) := by
    refine (hcont.integrableOn_Icc).congr_fun ?_ measurableSet_Icc
    intro t ht
    exact (hderiv t ht).symm
  have hab := sum_mul_eq_sub_integral_mul₁ primeLogIndicator (by simp [primeLogIndicator])
    (by simp [primeLogIndicator]) (n : ℝ) hf_diff hf_int
  rw [Nat.floor_natCast] at hab
  have hprimeSet : primesUpTo n = (Finset.Icc 0 n).filter Nat.Prime := by
    ext p
    simp only [mem_primesUpTo, Finset.mem_filter, Finset.mem_Icc,
      Nat.zero_le, true_and]
    tauto
  rw [show primeLogThreeQuarterSum n =
      ∑ k ∈ Finset.Icc 0 n, f k * primeLogIndicator k by
    unfold primeLogThreeQuarterSum
    rw [hprimeSet, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hp : k.Prime <;> simp [primeLogIndicator, f, hp, mul_comm]]
  rw [hab]
  have hsum_n : (∑ k ∈ Finset.Icc 0 n, primeLogIndicator k) =
      Chebyshev.theta n := by
    simpa using sum_primeLogIndicator_eq_theta (n : ℝ)
  rw [hsum_n]
  have hint :
      (∫ t in Set.Ioc 2 (n : ℝ),
          deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, primeLogIndicator k) =
        ∫ t in Set.Ioc 2 (n : ℝ),
          (-(3 / 4 : ℝ) * t ^ (-(7 / 4 : ℝ))) * Chebyshev.theta t := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    change deriv f t * (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, primeLogIndicator k) =
      (-(3 / 4 : ℝ) * t ^ (-(7 / 4 : ℝ))) * Chebyshev.theta t
    rw [sum_primeLogIndicator_eq_theta, hderiv t]
    exact ⟨ht.1.le, ht.2⟩
  rw [hint]
  have hfun : (fun t : ℝ ↦
      (-(3 / 4 : ℝ) * t ^ (-(7 / 4 : ℝ))) * Chebyshev.theta t) =
      fun t ↦ -(3 / 4 : ℝ) *
        (t ^ (-(7 / 4 : ℝ)) * Chebyshev.theta t) := by
    funext t
    ring
  rw [hfun, MeasureTheory.integral_const_mul]
  dsimp [f]
  ring

private lemma primeLogThreeQuarterSum_le (n : ℕ) (hn : 2 ≤ n) :
    primeLogThreeQuarterSum n ≤
      4 * Real.log 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by positivity
  have hpow : (n : ℝ) ^ (-(3 / 4 : ℝ)) * (n : ℝ) =
      (n : ℝ) ^ (1 / 4 : ℝ) := by
    calc
      (n : ℝ) ^ (-(3 / 4 : ℝ)) * (n : ℝ) =
          (n : ℝ) ^ (-(3 / 4 : ℝ)) * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ (-(3 / 4 : ℝ) + 1) :=
        (Real.rpow_add hnpos _ _).symm
      _ = (n : ℝ) ^ (1 / 4 : ℝ) := by norm_num
  have hfirst :
      (n : ℝ) ^ (-(3 / 4 : ℝ)) * Chebyshev.theta n ≤
        Real.log 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    calc
      (n : ℝ) ^ (-(3 / 4 : ℝ)) * Chebyshev.theta n ≤
          (n : ℝ) ^ (-(3 / 4 : ℝ)) * (Real.log 4 * (n : ℝ)) := by
        exact mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x hnpos.le)
          (Real.rpow_nonneg hnpos.le _)
      _ = Real.log 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by rw [← hpow]; ring
  have hg_int : IntegrableOn (fun t : ℝ ↦ t ^ (-(7 / 4 : ℝ)))
      (Set.Icc 2 (n : ℝ)) := by
    apply ContinuousOn.integrableOn_Icc
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact (Real.continuousAt_rpow_const t (-(7 / 4 : ℝ))
      (Or.inl ht0)).continuousWithinAt
  have hleft_int : IntegrableOn (fun t : ℝ ↦
      t ^ (-(7 / 4 : ℝ)) * Chebyshev.theta t) (Set.Ioc 2 (n : ℝ)) := by
    have hraw := integrableOn_mul_sum_Icc (m := 0) primeLogIndicator zero_le_two hg_int
    have hcongr : IntegrableOn (fun t : ℝ ↦
        t ^ (-(7 / 4 : ℝ)) * Chebyshev.theta t) (Set.Icc 2 (n : ℝ)) := by
      refine hraw.congr_fun ?_ measurableSet_Icc
      intro t ht
      change t ^ (-(7 / 4 : ℝ)) *
        (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, primeLogIndicator k) =
          t ^ (-(7 / 4 : ℝ)) * Chebyshev.theta t
      rw [sum_primeLogIndicator_eq_theta]
    exact hcongr.mono_set Set.Ioc_subset_Icc_self
  have hright_int : IntegrableOn (fun t : ℝ ↦
      Real.log 4 * t ^ (-(3 / 4 : ℝ))) (Set.Ioc 2 (n : ℝ)) := by
    have hc : ContinuousOn (fun t : ℝ ↦
        Real.log 4 * t ^ (-(3 / 4 : ℝ))) (Set.Icc 2 (n : ℝ)) := by
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      exact continuousWithinAt_const.mul
        (Real.continuousAt_rpow_const t (-(3 / 4 : ℝ))
          (Or.inl ht0)).continuousWithinAt
    exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hintegral :
      (∫ t in Set.Ioc 2 (n : ℝ),
          t ^ (-(7 / 4 : ℝ)) * Chebyshev.theta t) ≤
        ∫ t in Set.Ioc 2 (n : ℝ),
          Real.log 4 * t ^ (-(3 / 4 : ℝ)) := by
    apply MeasureTheory.setIntegral_mono_on hleft_int hright_int measurableSet_Ioc
    intro t ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    calc
      t ^ (-(7 / 4 : ℝ)) * Chebyshev.theta t ≤
          t ^ (-(7 / 4 : ℝ)) * (Real.log 4 * t) := by
        exact mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x ht0)
          (Real.rpow_nonneg ht0 _)
      _ = Real.log 4 * t ^ (-(3 / 4 : ℝ)) := by
        have htpos : 0 < t := by linarith [ht.1]
        have hp : t ^ (-(7 / 4 : ℝ)) * t = t ^ (-(3 / 4 : ℝ)) := by
          calc
            t ^ (-(7 / 4 : ℝ)) * t = t ^ (-(7 / 4 : ℝ)) * t ^ (1 : ℝ) := by
              rw [Real.rpow_one]
            _ = t ^ (-(7 / 4 : ℝ) + 1) := (Real.rpow_add htpos _ _).symm
            _ = t ^ (-(3 / 4 : ℝ)) := by norm_num
        rw [← hp]
        ring
  have hrhs :
      (∫ t in Set.Ioc 2 (n : ℝ),
          Real.log 4 * t ^ (-(3 / 4 : ℝ))) =
        Real.log 4 *
          (((n : ℝ) ^ (1 / 4 : ℝ) - (2 : ℝ) ^ (1 / 4 : ℝ)) /
            (1 / 4 : ℝ)) := by
    rw [← intervalIntegral.integral_of_le hnR,
      intervalIntegral.integral_const_mul, integral_rpow]
    · norm_num
    · exact Or.inl (by norm_num)
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have htwo : 0 ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by norm_num) _
  rw [primeLogThreeQuarterSum_eq]
  calc
    (n : ℝ) ^ (-(3 / 4 : ℝ)) * Chebyshev.theta ↑n +
          3 / 4 * ∫ t in Set.Ioc 2 ↑n, t ^ (-(7 / 4 : ℝ)) * Chebyshev.theta t ≤
        Real.log 4 * (n : ℝ) ^ (1 / 4 : ℝ) +
          3 / 4 * ∫ t in Set.Ioc 2 ↑n,
            Real.log 4 * t ^ (-(3 / 4 : ℝ)) := by
      gcongr
    _ = Real.log 4 * (n : ℝ) ^ (1 / 4 : ℝ) +
          3 / 4 * (Real.log 4 *
            (((n : ℝ) ^ (1 / 4 : ℝ) - (2 : ℝ) ^ (1 / 4 : ℝ)) /
              (1 / 4 : ℝ))) := by rw [hrhs]
    _ ≤ 4 * Real.log 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      nlinarith [mul_nonneg hlog4 htwo]

private lemma primeThreeQuarterSum_le_aux (n : ℕ) (hn : 4 ≤ n) :
    primeThreeQuarterSum n ≤
      4 * (n : ℝ) ^ (1 / 8 : ℝ) +
        8 * Real.log 4 * (n : ℝ) ^ (1 / 4 : ℝ) / Real.log n := by
  let s := primesUpTo n
  let w : ℕ → ℝ := fun p ↦ (p : ℝ) ^ (-(3 / 4 : ℝ))
  let low : Finset ℕ := s.filter (fun p : ℕ ↦ (p : ℝ) ≤ Real.sqrt n)
  let high : Finset ℕ := s.filter (fun p : ℕ ↦ ¬(p : ℝ) ≤ Real.sqrt n)
  have hnpos : (0 : ℝ) < n := by positivity
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 4) hn))
  have hsqrt : (1 : ℝ) ≤ Real.sqrt n :=
    (Real.one_le_sqrt).2 (by exact_mod_cast (show 1 ≤ n by omega))
  have hfloor : 1 ≤ ⌊Real.sqrt n⌋₊ := Nat.le_floor (by simpa using hsqrt)
  have hlow : (∑ p ∈ low, w p) ≤ 4 * (n : ℝ) ^ (1 / 8 : ℝ) := by
    have hsub : low ⊆ Finset.Icc 1 ⌊Real.sqrt n⌋₊ := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hpr : p.Prime := Nat.prime_of_mem_primesLE hp'.1
      exact Finset.mem_Icc.mpr ⟨hpr.one_le, Nat.le_floor hp'.2⟩
    calc
      (∑ p ∈ low, w p) ≤
          ∑ p ∈ Finset.Icc 1 ⌊Real.sqrt n⌋₊,
            (p : ℝ) ^ (-(3 / 4 : ℝ)) := by
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun p _ _ ↦ Real.rpow_nonneg (by positivity) _)
      _ ≤ 4 * (⌊Real.sqrt n⌋₊ : ℝ) ^ (1 / 4 : ℝ) :=
        sum_Icc_rpow_neg_three_quarters_le _ hfloor
      _ ≤ 4 * (Real.sqrt n) ^ (1 / 4 : ℝ) := by
        gcongr
        exact Nat.floor_le (Real.sqrt_nonneg n)
      _ = 4 * (n : ℝ) ^ (1 / 8 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hnpos)]
        norm_num
  have hhigh_point (p : ℕ) (hp : p ∈ high) :
      w p ≤ (2 / Real.log n) * (Real.log p * w p) := by
    have hp' := Finset.mem_filter.mp hp
    have hpr : p.Prime := Nat.prime_of_mem_primesLE hp'.1
    have hpsqrt : Real.sqrt n < (p : ℝ) := lt_of_not_ge hp'.2
    have hsqrtpos : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
    have hlogp : Real.log (Real.sqrt n) ≤ Real.log p :=
      Real.log_le_log hsqrtpos hpsqrt.le
    have hhalf : Real.log (n : ℝ) / 2 ≤ Real.log p := by
      simpa [Real.log_sqrt hnpos.le] using hlogp
    have hw : 0 ≤ w p := Real.rpow_nonneg (by positivity) _
    have hfac : 1 ≤ (2 / Real.log n) * Real.log p := by
      rw [show (2 / Real.log n) * Real.log p =
        (2 * Real.log p) / Real.log n by ring, le_div_iff₀ hlogn]
      linarith
    calc
      w p = 1 * w p := by ring
      _ ≤ ((2 / Real.log n) * Real.log p) * w p :=
        mul_le_mul_of_nonneg_right hfac hw
      _ = (2 / Real.log n) * (Real.log p * w p) := by ring
  have hhigh : (∑ p ∈ high, w p) ≤
      8 * Real.log 4 * (n : ℝ) ^ (1 / 4 : ℝ) / Real.log n := by
    calc
      (∑ p ∈ high, w p) ≤
          ∑ p ∈ high, (2 / Real.log n) * (Real.log p * w p) := by
        exact Finset.sum_le_sum fun p hp ↦ hhigh_point p hp
      _ = (2 / Real.log n) *
          ∑ p ∈ high, (Real.log p * w p) := by rw [Finset.mul_sum]
      _ ≤ (2 / Real.log n) * primeLogThreeQuarterSum n := by
        apply mul_le_mul_of_nonneg_left
        · apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact Finset.filter_subset _ _
          · intro p hp _
            exact mul_nonneg (Real.log_natCast_nonneg p)
              (Real.rpow_nonneg (by positivity) _)
        · exact div_nonneg (by norm_num) hlogn.le
      _ ≤ (2 / Real.log n) *
          (4 * Real.log 4 * (n : ℝ) ^ (1 / 4 : ℝ)) := by
        gcongr
        exact primeLogThreeQuarterSum_le n (by omega)
      _ = 8 * Real.log 4 * (n : ℝ) ^ (1 / 4 : ℝ) / Real.log n := by
        field_simp
        ring
  have hsplit : primeThreeQuarterSum n =
      (∑ p ∈ low, w p) + ∑ p ∈ high, w p := by
    unfold primeThreeQuarterSum low high s
    exact (Finset.sum_filter_add_sum_filter_not (primesUpTo n)
      (fun p ↦ (p : ℝ) ≤ Real.sqrt n)
      (fun p ↦ (p : ℝ) ^ (-(3 / 4 : ℝ)))).symm
  rw [hsplit]
  exact add_le_add hlow hhigh

private lemma primeThreeQuarterSum_nonneg (n : ℕ) :
    0 ≤ primeThreeQuarterSum n := by
  unfold primeThreeQuarterSum
  exact Finset.sum_nonneg fun p _ ↦ Real.rpow_nonneg (by positivity) _

theorem primeThreeQuarterSum_isBigO_scale :
    primeThreeQuarterSum =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (1 / 4 : ℝ) / lambda n) := by
  let C : ℝ := 36 + 16 * Real.log 4
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hnpos : (0 : ℝ) < n := by positivity
  have hnone : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by
    exact_mod_cast (show 1 < n by omega))
  have hlogone : 1 ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hnpos]
    have hfour : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hexp : Real.exp 1 < 3 := Real.exp_one_lt_three
    linarith
  have hlam : lambda (n : ℝ) = 1 + Real.log (n : ℝ) := by
    unfold lambda
    rw [Real.log_mul (Real.exp_ne_zero 1) hnpos.ne', Real.log_exp]
  have hlampos : 0 < lambda (n : ℝ) := by rw [hlam]; linarith
  have hp8pos : 0 < (n : ℝ) ^ (1 / 8 : ℝ) :=
    Real.rpow_pos_of_pos hnpos _
  have hp4pos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_pos_of_pos hnpos _
  have hp8one : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
    have := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hnone
      (by norm_num : (0 : ℝ) ≤ 1 / 8)
    simpa using this
  have hlogpow : Real.log (n : ℝ) ≤
      8 * (n : ℝ) ^ (1 / 8 : ℝ) := by
    have h := Real.log_natCast_le_rpow_div n
      (by norm_num : (0 : ℝ) < 1 / 8)
    norm_num at h ⊢
    linarith
  have hlampow : lambda (n : ℝ) ≤
      9 * (n : ℝ) ^ (1 / 8 : ℝ) := by
    rw [hlam]
    linarith
  have hlamlog : lambda (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    rw [hlam]
    linarith
  have hp88 : (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) =
      (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hnpos]
    norm_num
  have hlow : 4 * (n : ℝ) ^ (1 / 8 : ℝ) ≤
      36 * ((n : ℝ) ^ (1 / 4 : ℝ) / lambda n) := by
    rw [show 36 * ((n : ℝ) ^ (1 / 4 : ℝ) / lambda n) =
      (36 * (n : ℝ) ^ (1 / 4 : ℝ)) / lambda n by ring]
    rw [le_div_iff₀ hlampos]
    calc
      4 * (n : ℝ) ^ (1 / 8 : ℝ) * lambda n ≤
          4 * (n : ℝ) ^ (1 / 8 : ℝ) *
            (9 * (n : ℝ) ^ (1 / 8 : ℝ)) := by
        gcongr
      _ = 36 * (n : ℝ) ^ (1 / 4 : ℝ) := by rw [← hp88]; ring
  have hinv : (1 : ℝ) / Real.log n ≤ 2 / lambda n := by
    rw [div_le_div_iff₀ hlogn hlampos]
    simpa using hlamlog
  have hhigh : 8 * Real.log 4 * (n : ℝ) ^ (1 / 4 : ℝ) / Real.log n ≤
      (16 * Real.log 4) * ((n : ℝ) ^ (1 / 4 : ℝ) / lambda n) := by
    have hcoef : 0 ≤ 8 * Real.log 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
    calc
      8 * Real.log 4 * (n : ℝ) ^ (1 / 4 : ℝ) / Real.log n =
          (8 * Real.log 4 * (n : ℝ) ^ (1 / 4 : ℝ)) *
            (1 / Real.log n) := by ring
      _ ≤ (8 * Real.log 4 * (n : ℝ) ^ (1 / 4 : ℝ)) *
            (2 / lambda n) := mul_le_mul_of_nonneg_left hinv hcoef
      _ = (16 * Real.log 4) *
            ((n : ℝ) ^ (1 / 4 : ℝ) / lambda n) := by ring
  have hscale : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ) / lambda n :=
    (div_pos hp4pos hlampos).le
  rw [Real.norm_of_nonneg (primeThreeQuarterSum_nonneg n),
    Real.norm_of_nonneg hscale]
  calc
    primeThreeQuarterSum n ≤
        4 * (n : ℝ) ^ (1 / 8 : ℝ) +
          8 * Real.log 4 * (n : ℝ) ^ (1 / 4 : ℝ) / Real.log n :=
      primeThreeQuarterSum_le_aux n hn
    _ ≤ 36 * ((n : ℝ) ^ (1 / 4 : ℝ) / lambda n) +
        (16 * Real.log 4) * ((n : ℝ) ^ (1 / 4 : ℝ) / lambda n) :=
      add_le_add hlow hhigh
    _ = C * ((n : ℝ) ^ (1 / 4 : ℝ) / lambda n) := by
      unfold C
      ring

end

end Erdos888

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/BlockMajorant.lean` -/

/-!
# Set-independent dyadic block majorants for Erdős problem 888

This module contains the finite arithmetic functions shared by the block
encoding and the three analytic bridge modules.  Keeping them below the
assembly module avoids import cycles.
-/

namespace Erdos888

/-- The set of all arithmetically possible cores at an ordered pair of
endpoint scales. -/
noncomputable def blockCoreCandidates (n i j : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun c ↦
    i ≤ j ∧ Squarefree c ∧ c * 2 ^ i * 2 ^ j ≤ n ∧
      ∀ r ∈ c.primeFactors, r < 2 ^ (i + 1)

@[simp] theorem mem_blockCoreCandidates {n i j c : ℕ} :
    c ∈ blockCoreCandidates n i j ↔
      1 ≤ c ∧ c ≤ n ∧ i ≤ j ∧ Squarefree c ∧
        c * 2 ^ i * 2 ^ j ≤ n ∧
          ∀ r ∈ c.primeFactors, r < 2 ^ (i + 1) := by
  simp [blockCoreCandidates, and_assoc]

theorem blockCoreCandidates_mono {n m i j : ℕ} (hnm : n ≤ m) :
    blockCoreCandidates n i j ⊆ blockCoreCandidates m i j := by
  intro c hc
  obtain ⟨hc1, hcn, hij, hsf, hsize, hsmooth⟩ :=
    mem_blockCoreCandidates.mp hc
  exact mem_blockCoreCandidates.mpr
    ⟨hc1, hcn.trans hnm, hij, hsf, hsize.trans hnm, hsmooth⟩

/-- The radical form of `x^(3/4)` used in the coloured KST estimate. -/
noncomputable def threeQuarterRoot (x : ℝ) : ℝ :=
  Real.sqrt (x * Real.sqrt x)

theorem threeQuarterRoot_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    threeQuarterRoot x ≤ threeQuarterRoot y := by
  unfold threeQuarterRoot
  apply Real.sqrt_le_sqrt
  exact mul_le_mul hxy (Real.sqrt_le_sqrt hxy) (Real.sqrt_nonneg _)
    (hx.trans hxy)

/-- Set-independent KST majorant for one ordered block. -/
noncomputable def universalBlockKSTBound (n i j : ℕ) : ℝ :=
  let T := ((blockCoreCandidates n i j).card : ℝ)
  let M := ((dyadicPrimeBlock i).card : ℝ)
  let N := ((dyadicPrimeBlock j).card : ℝ)
  2 * T * N + 2 * T * M * Real.sqrt N + 2 * threeQuarterRoot T * M * N

/-- The logarithmically bounded triangle containing every canonical block. -/
def triangularBlockIndices (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (Nat.log 2 n + 1)).product
    (Finset.range (Nat.log 2 n + 1))).filter fun ij ↦ ij.1 ≤ ij.2

@[simp] theorem mem_triangularBlockIndices {n i j : ℕ} :
    (i, j) ∈ triangularBlockIndices n ↔
      i < Nat.log 2 n + 1 ∧ j < Nat.log 2 n + 1 ∧ i ≤ j := by
  simp [triangularBlockIndices, and_assoc]

theorem triangularBlockIndices_mono {n m : ℕ} (hnm : n ≤ m) :
    triangularBlockIndices n ⊆ triangularBlockIndices m := by
  intro ij hij
  have h := mem_triangularBlockIndices.mp hij
  have hlog : Nat.log 2 n ≤ Nat.log 2 m := Nat.log_mono_right hnm
  exact mem_triangularBlockIndices.mpr ⟨by omega, by omega, h.2.2⟩

/-- The linear-in-`T` contribution `2 T N`. -/
noncomputable def universalCoreTerm (n : ℕ) : ℝ :=
  ∑ ij ∈ triangularBlockIndices n,
    2 * ((blockCoreCandidates n ij.1 ij.2).card : ℝ) *
      (dyadicPrimeBlock ij.2).card

/-- The mixed contribution `2 T M sqrt N`. -/
noncomputable def universalSmoothCoreTerm (n : ℕ) : ℝ :=
  ∑ ij ∈ triangularBlockIndices n,
    2 * ((blockCoreCandidates n ij.1 ij.2).card : ℝ) *
      (dyadicPrimeBlock ij.1).card *
        Real.sqrt ((dyadicPrimeBlock ij.2).card : ℝ)

/-- The three-quarter-root contribution `2 T^(3/4) M N`. -/
noncomputable def universalRectangleTerm (n : ℕ) : ℝ :=
  ∑ ij ∈ triangularBlockIndices n,
    2 * threeQuarterRoot ((blockCoreCandidates n ij.1 ij.2).card : ℝ) *
      (dyadicPrimeBlock ij.1).card * (dyadicPrimeBlock ij.2).card

noncomputable def universalNonexceptionalTerm (n : ℕ) : ℝ :=
  universalCoreTerm n + universalSmoothCoreTerm n + universalRectangleTerm n

theorem sum_universalBlockKSTBound_eq (n : ℕ) :
    (∑ ij ∈ triangularBlockIndices n,
      universalBlockKSTBound n ij.1 ij.2) = universalNonexceptionalTerm n := by
  simp only [universalBlockKSTBound, universalNonexceptionalTerm,
    universalCoreTerm, universalSmoothCoreTerm, universalRectangleTerm]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

theorem universalBlockKSTBound_nonneg (n i j : ℕ) :
    0 ≤ universalBlockKSTBound n i j := by
  unfold universalBlockKSTBound
  dsimp
  have hroot : 0 ≤ threeQuarterRoot
      ((blockCoreCandidates n i j).card : ℝ) := Real.sqrt_nonneg _
  positivity

theorem universalCoreTerm_nonneg (n : ℕ) : 0 ≤ universalCoreTerm n := by
  exact Finset.sum_nonneg fun ij hij ↦
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem universalSmoothCoreTerm_nonneg (n : ℕ) :
    0 ≤ universalSmoothCoreTerm n := by
  exact Finset.sum_nonneg fun ij hij ↦
    mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _))
      (Real.sqrt_nonneg _)

theorem universalRectangleTerm_nonneg (n : ℕ) :
    0 ≤ universalRectangleTerm n := by
  exact Finset.sum_nonneg fun ij hij ↦
    mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)

theorem monotone_universalRectangleTerm : Monotone universalRectangleTerm := by
  intro n m hnm
  unfold universalRectangleTerm
  calc
    (∑ ij ∈ triangularBlockIndices n,
        2 * threeQuarterRoot
            ((blockCoreCandidates n ij.1 ij.2).card : ℝ) *
          (dyadicPrimeBlock ij.1).card * (dyadicPrimeBlock ij.2).card) ≤
        ∑ ij ∈ triangularBlockIndices n,
          2 * threeQuarterRoot
              ((blockCoreCandidates m ij.1 ij.2).card : ℝ) *
            (dyadicPrimeBlock ij.1).card * (dyadicPrimeBlock ij.2).card := by
      apply Finset.sum_le_sum
      intro ij hij
      have hcard := Finset.card_le_card
        (blockCoreCandidates_mono (i := ij.1) (j := ij.2) hnm)
      have hcardR : ((blockCoreCandidates n ij.1 ij.2).card : ℝ) ≤
          (blockCoreCandidates m ij.1 ij.2).card := by exact_mod_cast hcard
      have hroot := threeQuarterRoot_mono (Nat.cast_nonneg _) hcardR
      gcongr
    _ ≤ ∑ ij ∈ triangularBlockIndices m,
          2 * threeQuarterRoot
              ((blockCoreCandidates m ij.1 ij.2).card : ℝ) *
            (dyadicPrimeBlock ij.1).card * (dyadicPrimeBlock ij.2).card := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (triangularBlockIndices_mono hnm)
      intro ij hij hnot
      exact mul_nonneg
        (mul_nonneg
          (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
          (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)

end Erdos888

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/ColoredGraph.lean` -/

/-!
# Coloured finite bipartite graphs

This file supplies the finite graph estimate used in the proof of Erdős
problem 888.  A graph is represented by a relation between two finite types.
All counting functions take values in `ℝ`; their summands are zero-one
indicators, so they are definitionally the usual edge, two-path, and ordered
rectangle counts (the ordered rectangle count is four times the unlabelled
one).
-/

namespace Erdos888
namespace ColoredGraph

noncomputable section

attribute [local instance] Classical.propDecidable

/-- A finite bipartite graph, presented as its adjacency relation. -/
abbrev BipartiteGraph (L : Type u) (R : Type v) := L → R → Prop

variable {L : Type u} {R : Type v} [Fintype L] [Fintype R]

/-- The zero-one real indicator of an edge. -/
def edgeIndicator (G : BipartiteGraph L R) (x : L) (y : R) : ℝ :=
  if G x y then 1 else 0

/-- Number of edges, viewed as a real number. -/
def edgeCount (G : BipartiteGraph L R) : ℝ :=
  ∑ y : R, ∑ x : L, edgeIndicator G x y

/-- Degree of a right vertex. -/
def rightDegree (G : BipartiteGraph L R) (y : R) : ℝ :=
  ∑ x : L, edgeIndicator G x y

/-- Common right degree of two left vertices. -/
def codegree (G : BipartiteGraph L R) (x x' : L) : ℝ :=
  ∑ y : R, edgeIndicator G x y * edgeIndicator G x' y

/-- Ordered length-two paths with distinct left endpoints. -/
def twoPathCount (G : BipartiteGraph L R) : ℝ :=
  ∑ x : L, ∑ x' : L, if x = x' then 0 else codegree G x x'

/-- Ordered `2 × 2` rectangles.  Each unlabelled rectangle is counted four times. -/
def rectangleCount (G : BipartiteGraph L R) : ℝ :=
  ∑ x : L, ∑ x' : L, if x = x' then 0 else
    ∑ y : R, ∑ y' : R, if y = y' then 0 else
      edgeIndicator G x y * edgeIndicator G x' y *
        edgeIndicator G x y' * edgeIndicator G x' y'

@[simp] lemma edgeIndicator_nonneg (G : BipartiteGraph L R) (x : L) (y : R) :
    0 ≤ edgeIndicator G x y := by
  by_cases h : G x y <;> simp [edgeIndicator, h]

@[simp] lemma edgeIndicator_sq (G : BipartiteGraph L R) (x : L) (y : R) :
    edgeIndicator G x y * edgeIndicator G x y = edgeIndicator G x y := by
  simp [edgeIndicator]

lemma rightDegree_nonneg (G : BipartiteGraph L R) (y : R) :
    0 ≤ rightDegree G y := by
  exact Finset.sum_nonneg fun _ _ ↦ edgeIndicator_nonneg G _ _

lemma codegree_nonneg (G : BipartiteGraph L R) (x x' : L) :
    0 ≤ codegree G x x' := by
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (edgeIndicator_nonneg G _ _)
    (edgeIndicator_nonneg G _ _)

lemma edgeCount_nonneg (G : BipartiteGraph L R) : 0 ≤ edgeCount G := by
  exact Finset.sum_nonneg fun _ _ ↦ rightDegree_nonneg G _

lemma twoPathCount_nonneg (G : BipartiteGraph L R) : 0 ≤ twoPathCount G := by
  apply Finset.sum_nonneg
  intro x hx
  apply Finset.sum_nonneg
  intro x' hx'
  split_ifs
  · exact le_rfl
  · exact codegree_nonneg G x x'

lemma rectangleCount_nonneg (G : BipartiteGraph L R) : 0 ≤ rectangleCount G := by
  apply Finset.sum_nonneg
  intro x hx
  apply Finset.sum_nonneg
  intro x' hx'
  split_ifs
  · exact le_rfl
  · apply Finset.sum_nonneg
    intro y hy
    apply Finset.sum_nonneg
    intro y' hy'
    split_ifs
    · exact le_rfl
    · exact mul_nonneg
        (mul_nonneg
          (mul_nonneg (edgeIndicator_nonneg G _ _) (edgeIndicator_nonneg G _ _))
          (edgeIndicator_nonneg G _ _))
        (edgeIndicator_nonneg G _ _)

lemma edgeCount_eq_sum_rightDegree (G : BipartiteGraph L R) :
    edgeCount G = ∑ y : R, rightDegree G y := by
  rfl

/-! The next two identities are the exact double-counting core of KST. -/

private lemma rightDegree_sq (G : BipartiteGraph L R) (y : R) :
    (rightDegree G y) ^ 2 = rightDegree G y +
      ∑ x : L, ∑ x' : L, if x = x' then 0 else
        edgeIndicator G x y * edgeIndicator G x' y := by
  classical
  simp only [rightDegree, pow_two]
  rw [Finset.sum_mul_sum]
  calc
    (∑ x : L, ∑ x' : L, edgeIndicator G x y * edgeIndicator G x' y) =
        ∑ x : L, ∑ x' : L,
          ((if x = x' then edgeIndicator G x y else 0) +
            (if x = x' then 0 else edgeIndicator G x y * edgeIndicator G x' y)) := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro x' hx'
      by_cases h : x = x'
      · subst x'
        simp [edgeIndicator_sq]
      · simp [h]
    _ = ∑ x : L, (edgeIndicator G x y +
          ∑ x' : L, if x = x' then 0 else
            edgeIndicator G x y * edgeIndicator G x' y) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_add_distrib]
      simp
    _ = _ := by rw [Finset.sum_add_distrib]

lemma sum_rightDegree_sq (G : BipartiteGraph L R) :
    (∑ y : R, (rightDegree G y) ^ 2) = edgeCount G + twoPathCount G := by
  classical
  simp_rw [rightDegree_sq]
  rw [Finset.sum_add_distrib]
  congr 1
  simp only [twoPathCount, codegree]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x' hx'
  by_cases h : x = x' <;> simp [h]

private lemma codegree_sq (G : BipartiteGraph L R) (x x' : L) :
    (codegree G x x') ^ 2 = codegree G x x' +
      ∑ y : R, ∑ y' : R, if y = y' then 0 else
        edgeIndicator G x y * edgeIndicator G x' y *
          edgeIndicator G x y' * edgeIndicator G x' y' := by
  classical
  simp only [codegree, pow_two]
  rw [Finset.sum_mul_sum]
  calc
    (∑ y : R, ∑ y' : R,
        (edgeIndicator G x y * edgeIndicator G x' y) *
          (edgeIndicator G x y' * edgeIndicator G x' y')) =
      ∑ y : R, ∑ y' : R,
        ((if y = y' then edgeIndicator G x y * edgeIndicator G x' y else 0) +
         (if y = y' then 0 else edgeIndicator G x y * edgeIndicator G x' y *
          edgeIndicator G x y' * edgeIndicator G x' y')) := by
      apply Finset.sum_congr rfl
      intro y hy
      apply Finset.sum_congr rfl
      intro y' hy'
      by_cases h : y = y'
      · subst y'
        by_cases hxy : G x y <;> by_cases hx'y : G x' y <;>
          simp [edgeIndicator, hxy, hx'y]
      · simp [h]
        ring
    _ = ∑ y : R, (edgeIndicator G x y * edgeIndicator G x' y +
        ∑ y' : R, if y = y' then 0 else edgeIndicator G x y * edgeIndicator G x' y *
          edgeIndicator G x y' * edgeIndicator G x' y') := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.sum_add_distrib]
      simp
    _ = _ := by rw [Finset.sum_add_distrib]

lemma sum_codegree_sq_offDiagonal (G : BipartiteGraph L R) :
    (∑ x : L, ∑ x' : L, if x = x' then 0 else (codegree G x x') ^ 2) =
      twoPathCount G + rectangleCount G := by
  classical
  simp only [twoPathCount, rectangleCount]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x' hx'
  by_cases hxx : x = x'
  · simp [hxx]
  · simp only [hxx, ↓reduceIte, codegree_sq]

/-- First Cauchy--Schwarz step: edges are controlled by right degrees and
ordered two-paths. -/
lemma edgeCount_sq_le (G : BipartiteGraph L R) :
    (edgeCount G) ^ 2 ≤ (Fintype.card R : ℝ) *
      (edgeCount G + twoPathCount G) := by
  rw [edgeCount_eq_sum_rightDegree]
  calc
    (∑ y : R, rightDegree G y) ^ 2 ≤ (Fintype.card R : ℝ) *
        ∑ y : R, (rightDegree G y) ^ 2 := by
      simpa using
        (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset R))
          (f := rightDegree G))
    _ = _ := by rw [sum_rightDegree_sq, edgeCount_eq_sum_rightDegree]

/-- Second Cauchy--Schwarz step: two-paths are controlled by rectangles. -/
lemma twoPathCount_sq_le (G : BipartiteGraph L R) :
    (twoPathCount G) ^ 2 ≤ (Fintype.card L : ℝ) ^ 2 *
      (twoPathCount G + rectangleCount G) := by
  let f : L × L → ℝ := fun z ↦
    if z.1 = z.2 then 0 else codegree G z.1 z.2
  have hcs := sq_sum_le_card_mul_sum_sq
    (s := (Finset.univ : Finset (L × L))) (f := f)
  have hsum : (∑ z : L × L, f z) = twoPathCount G := by
    simp only [f, twoPathCount, Fintype.sum_prod_type]
  have hsumsq : (∑ z : L × L, (f z) ^ 2) =
      twoPathCount G + rectangleCount G := by
    simp only [f, Fintype.sum_prod_type]
    simpa only [ite_pow, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
      sum_codegree_sq_offDiagonal G
  rw [hsum, hsumsq] at hcs
  simpa [Fintype.card_prod, Nat.cast_mul, pow_two] using hcs

/-! ### The analytic extraction of fourth roots -/

/-- A convenient explicit extraction of the two quadratic estimates in the
Kővári--Sós--Turán argument.  Keeping it separate from the counting makes
the constants and all degenerate terms completely transparent. -/
lemma kst_numeric {E S Q M N : ℝ}
    (hE : 0 ≤ E) (hS : 0 ≤ S) (hQ : 0 ≤ Q) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hES : E ^ 2 ≤ N * (E + S))
    (hSQ : S ^ 2 ≤ M ^ 2 * (S + Q)) :
    E ≤ 2 * N + 2 * M * Real.sqrt N +
      2 * Real.sqrt (M * N) * Real.sqrt (Real.sqrt Q) := by
  have hsN : 0 ≤ Real.sqrt N := Real.sqrt_nonneg N
  have hsMN : 0 ≤ Real.sqrt (M * N) := Real.sqrt_nonneg (M * N)
  have hsQ : 0 ≤ Real.sqrt Q := Real.sqrt_nonneg Q
  have hssQ : 0 ≤ Real.sqrt (Real.sqrt Q) := Real.sqrt_nonneg (Real.sqrt Q)
  have hsN_sq : (Real.sqrt N) ^ 2 = N := Real.sq_sqrt hN
  have hsMN_sq : (Real.sqrt (M * N)) ^ 2 = M * N :=
    Real.sq_sqrt (mul_nonneg hM hN)
  have hsQ_sq : (Real.sqrt Q) ^ 2 = Q := Real.sq_sqrt hQ
  have hssQ_sq : (Real.sqrt (Real.sqrt Q)) ^ 2 = Real.sqrt Q :=
    Real.sq_sqrt hsQ
  by_cases hsmallE : E ≤ 2 * N
  · nlinarith
  have hE_two : 2 * N < E := lt_of_not_ge hsmallE
  have hES' : E ^ 2 ≤ 2 * N * S := by
    nlinarith [mul_nonneg hN hE]
  by_cases hsmallS : S ≤ 2 * M ^ 2
  · have hEroot : E ≤ 2 * M * Real.sqrt N := by
      have hNS := mul_le_mul_of_nonneg_left hsmallS hN
      have hsq : E ^ 2 ≤ (2 * M * Real.sqrt N) ^ 2 := by
        nlinarith [hES', hNS]
      exact (sq_le_sq₀ hE (mul_nonneg (mul_nonneg (by positivity) hM) hsN)).mp hsq
    nlinarith [mul_nonneg hsMN hssQ]
  · have hS_two : 2 * M ^ 2 < S := lt_of_not_ge hsmallS
    have hSQ' : S ^ 2 ≤ 2 * M ^ 2 * Q := by
      nlinarith [mul_nonneg (sq_nonneg M) hS]
    have hSroot : S ≤ 2 * M * Real.sqrt Q := by
      have hsq : S ^ 2 ≤ (2 * M * Real.sqrt Q) ^ 2 := by
        nlinarith [mul_nonneg (sq_nonneg M) hQ]
      exact (sq_le_sq₀ hS (mul_nonneg (mul_nonneg (by positivity) hM) hsQ)).mp hsq
    have hEroot : E ≤ 2 * Real.sqrt (M * N) * Real.sqrt (Real.sqrt Q) := by
      have hNS := mul_le_mul_of_nonneg_left hSroot hN
      have hsq : E ^ 2 ≤
          (2 * Real.sqrt (M * N) * Real.sqrt (Real.sqrt Q)) ^ 2 := by
        nlinarith [hES', hNS]
      exact (sq_le_sq₀ hE
        (mul_nonneg (mul_nonneg (by positivity) hsMN) hssQ)).mp hsq
    nlinarith [mul_nonneg hM hsN]

/-- Rectangle supersaturation / KST with explicit constant `2`, for the
ordered rectangle convention of this file. -/
theorem edgeCount_le (G : BipartiteGraph L R) :
    edgeCount G ≤ 2 * (Fintype.card R : ℝ) +
      2 * (Fintype.card L : ℝ) * Real.sqrt (Fintype.card R : ℝ) +
      2 * Real.sqrt ((Fintype.card L : ℝ) * Fintype.card R) *
        Real.sqrt (Real.sqrt (rectangleCount G)) := by
  apply kst_numeric (hE := edgeCount_nonneg G) (hS := twoPathCount_nonneg G)
    (hQ := rectangleCount_nonneg G) (hM := Nat.cast_nonneg _) (hN := Nat.cast_nonneg _)
    (edgeCount_sq_le G)
  exact twoPathCount_sq_le G

/-! ### Coloured rectangles -/

/-- A specified ordered quadruple is a genuine rectangle in `G`. -/
def ContainsRectangle (G : BipartiteGraph L R) (x x' : L) (y y' : R) : Prop :=
  x ≠ x' ∧ y ≠ y' ∧ G x y ∧ G x' y ∧ G x y' ∧ G x' y'

/-- Indicator of a specified ordered rectangle. -/
def rectangleIndicator (G : BipartiteGraph L R) (x x' : L) (y y' : R) : ℝ :=
  if ContainsRectangle G x x' y y' then 1 else 0

lemma rectangleCount_eq_sum_indicator (G : BipartiteGraph L R) :
    rectangleCount G =
      ∑ x : L, ∑ x' : L, ∑ y : R, ∑ y' : R,
        rectangleIndicator G x x' y y' := by
  classical
  simp only [rectangleCount]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro x' hx'
  by_cases hxx : x = x'
  · simp [hxx, rectangleIndicator, ContainsRectangle]
  simp only [hxx, ↓reduceIte]
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro y' hy'
  simp only [rectangleIndicator, ContainsRectangle]
  by_cases hyy : y = y'
  · simp [hyy]
  by_cases h1 : G x y <;> by_cases h2 : G x' y <;>
    by_cases h3 : G x y' <;> by_cases h4 : G x' y' <;>
    simp [hxx, hyy, h1, h2, h3, h4, edgeIndicator]

/-- Distinct colors never contain the same ordered rectangle. -/
def NoRepeatedRectangle {Γ : Type w} [Fintype Γ]
    (G : Γ → BipartiteGraph L R) : Prop :=
  ∀ γ δ, γ ≠ δ → ∀ x x' y y',
    ContainsRectangle (G γ) x x' y y' → ¬ ContainsRectangle (G δ) x x' y y'

variable {Γ : Type w} [Fintype Γ]

private lemma sum_rectangleIndicator_le_one (G : Γ → BipartiteGraph L R)
    (hG : NoRepeatedRectangle G) (x x' : L) (y y' : R) :
    (∑ γ : Γ, rectangleIndicator (G γ) x x' y y') ≤ 1 := by
  classical
  let s : Finset Γ := Finset.univ.filter fun γ ↦ ContainsRectangle (G γ) x x' y y'
  have hs : s.card ≤ 1 := Finset.card_le_one.mpr (by
    intro γ hγ δ hδ
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hγ hδ
    by_contra hne
    exact (hG γ δ hne x x' y y' hγ) hδ)
  have hsum : (∑ γ : Γ, rectangleIndicator (G γ) x x' y y') = (s.card : ℝ) := by
    simp [rectangleIndicator, s]
  rw [hsum]
  exact_mod_cast hs

/-- Under the no-repetition hypothesis, the total ordered rectangle count is
at most the number of ordered quadruples. -/
theorem sum_rectangleCount_le (G : Γ → BipartiteGraph L R)
    (hG : NoRepeatedRectangle G) :
    (∑ γ : Γ, rectangleCount (G γ)) ≤
      (Fintype.card L : ℝ) ^ 2 * (Fintype.card R : ℝ) ^ 2 := by
  simp_rw [rectangleCount_eq_sum_indicator]
  calc
    (∑ γ : Γ, ∑ x : L, ∑ x' : L, ∑ y : R, ∑ y' : R,
        rectangleIndicator (G γ) x x' y y') =
      ∑ x : L, ∑ x' : L, ∑ y : R, ∑ y' : R, ∑ γ : Γ,
        rectangleIndicator (G γ) x x' y y' := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x' hx'
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.sum_comm]
    _ ≤ ∑ _x : L, ∑ _x' : L, ∑ _y : R, ∑ _y' : R, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro x hx
      apply Finset.sum_le_sum
      intro x' hx'
      apply Finset.sum_le_sum
      intro y hy
      apply Finset.sum_le_sum
      intro y' hy'
      exact sum_rectangleIndicator_le_one G hG x x' y y'
    _ = _ := by
      simp [pow_two]
      ring

/-- Finite Hölder at exponent four, in the nested-square-root form used by
the colored KST estimate. -/
lemma sum_sqrt_sqrt_le (f : Γ → ℝ) (hf : ∀ γ, 0 ≤ f γ) :
    (∑ γ : Γ, Real.sqrt (Real.sqrt (f γ))) ≤
      Real.sqrt ((Fintype.card Γ : ℝ) *
        Real.sqrt ((Fintype.card Γ : ℝ) * ∑ γ : Γ, f γ)) := by
  let a : Γ → ℝ := fun γ ↦ Real.sqrt (Real.sqrt (f γ))
  let A : ℝ := ∑ γ : Γ, a γ
  let T : ℝ := Fintype.card Γ
  let Q : ℝ := ∑ γ : Γ, f γ
  let B : ℝ := Real.sqrt (T * Real.sqrt (T * Q))
  have ha : ∀ γ, 0 ≤ a γ := fun γ ↦ Real.sqrt_nonneg _
  have hA : 0 ≤ A := Finset.sum_nonneg fun γ _ ↦ ha γ
  have hT : 0 ≤ T := by simp [T]
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun γ _ ↦ hf γ
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have ha4 : ∀ γ, (a γ) ^ 4 = f γ := by
    intro γ
    have h1 : (Real.sqrt (f γ)) ^ 2 = f γ := Real.sq_sqrt (hf γ)
    have h2 : (Real.sqrt (Real.sqrt (f γ))) ^ 2 = Real.sqrt (f γ) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    simp only [a]
    calc
      (Real.sqrt (Real.sqrt (f γ))) ^ 4 =
          ((Real.sqrt (Real.sqrt (f γ))) ^ 2) ^ 2 := by ring
      _ = _ := by rw [h2, h1]
  have hp := pow_sum_le_card_mul_sum_pow
    (s := (Finset.univ : Finset Γ)) (f := a) (fun γ _ ↦ ha γ) 3
  have hp' : A ^ 4 ≤ T ^ 3 * Q := by
    simpa only [A, T, Q, Nat.reduceAdd, Finset.card_univ, ha4] using hp
  have hTQ : 0 ≤ T * Q := mul_nonneg hT hQ
  have hTsqrt : 0 ≤ T * Real.sqrt (T * Q) :=
    mul_nonneg hT (Real.sqrt_nonneg _)
  have hinner : (Real.sqrt (T * Q)) ^ 2 = T * Q := Real.sq_sqrt hTQ
  have houter : B ^ 2 = T * Real.sqrt (T * Q) := by
    simp only [B]
    exact Real.sq_sqrt hTsqrt
  have hB4 : B ^ 4 = T ^ 3 * Q := by
    calc
      B ^ 4 = (B ^ 2) ^ 2 := by ring
      _ = (T * Real.sqrt (T * Q)) ^ 2 := by rw [houter]
      _ = T ^ 3 * Q := by rw [mul_pow, hinner]; ring
  have hfour : A ^ 4 ≤ B ^ 4 := by rwa [hB4]
  have hsq : A ^ 2 ≤ B ^ 2 := by
    apply (sq_le_sq₀ (sq_nonneg A) (sq_nonneg B)).mp
    calc
      (A ^ 2) ^ 2 = A ^ 4 := by ring
      _ ≤ B ^ 4 := hfour
      _ = (B ^ 2) ^ 2 := by ring
  have hAB : A ≤ B := (sq_le_sq₀ hA hB).mp hsq
  simpa only [A, B, T, Q, a] using hAB

/-- Colored KST / rectangle supersaturation.  The first two terms are the
degenerate contribution.  The final nested square root is exactly
`T^(3/4) M N`, written without real powers; thus this is the explicit-constant
version of Lemma 6.2 in the mathematical write-up. -/
theorem sum_edgeCount_le (G : Γ → BipartiteGraph L R)
    (hG : NoRepeatedRectangle G) :
    (∑ γ : Γ, edgeCount (G γ)) ≤
      2 * (Fintype.card Γ : ℝ) * Fintype.card R +
      2 * (Fintype.card Γ : ℝ) * Fintype.card L *
        Real.sqrt (Fintype.card R : ℝ) +
      2 * Real.sqrt ((Fintype.card L : ℝ) * Fintype.card R) *
        Real.sqrt ((Fintype.card Γ : ℝ) *
          Real.sqrt ((Fintype.card Γ : ℝ) *
            (Fintype.card L : ℝ) ^ 2 * (Fintype.card R : ℝ) ^ 2)) := by
  let T : ℝ := Fintype.card Γ
  let M : ℝ := Fintype.card L
  let N : ℝ := Fintype.card R
  let C : ℝ := 2 * Real.sqrt (M * N)
  let D : ℝ := 2 * N + 2 * M * Real.sqrt N
  let Q : Γ → ℝ := fun γ ↦ rectangleCount (G γ)
  have hT : 0 ≤ T := by simp [T]
  have hC : 0 ≤ C := by positivity
  have hsum : (∑ γ : Γ, edgeCount (G γ)) ≤
      T * D + C * ∑ γ : Γ, Real.sqrt (Real.sqrt (Q γ)) := by
    calc
      (∑ γ : Γ, edgeCount (G γ)) ≤
          ∑ γ : Γ, (D + C * Real.sqrt (Real.sqrt (Q γ))) := by
        apply Finset.sum_le_sum
        intro γ hγ
        simpa only [D, C, M, N, Q, add_assoc] using edgeCount_le (G γ)
      _ = T * D + C * ∑ γ : Γ, Real.sqrt (Real.sqrt (Q γ)) := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum, Finset.card_univ]
        simp only [T]
  have hholder : (∑ γ : Γ, Real.sqrt (Real.sqrt (Q γ))) ≤
      Real.sqrt (T * Real.sqrt (T * ∑ γ : Γ, Q γ)) := by
    simpa only [T, Q] using
      sum_sqrt_sqrt_le Q (fun γ ↦ rectangleCount_nonneg (G γ))
  have hrect : (∑ γ : Γ, Q γ) ≤ M ^ 2 * N ^ 2 := by
    simpa only [Q, M, N] using sum_rectangleCount_le G hG
  have hinner : T * (∑ γ : Γ, Q γ) ≤ T * (M ^ 2 * N ^ 2) :=
    mul_le_mul_of_nonneg_left hrect hT
  have hsqrtInner : Real.sqrt (T * ∑ γ : Γ, Q γ) ≤
      Real.sqrt (T * (M ^ 2 * N ^ 2)) := Real.sqrt_le_sqrt hinner
  have houter : T * Real.sqrt (T * ∑ γ : Γ, Q γ) ≤
      T * Real.sqrt (T * (M ^ 2 * N ^ 2)) :=
    mul_le_mul_of_nonneg_left hsqrtInner hT
  have hnested : Real.sqrt (T * Real.sqrt (T * ∑ γ : Γ, Q γ)) ≤
      Real.sqrt (T * Real.sqrt (T * (M ^ 2 * N ^ 2))) := Real.sqrt_le_sqrt houter
  calc
    (∑ γ : Γ, edgeCount (G γ)) ≤
        T * D + C * ∑ γ : Γ, Real.sqrt (Real.sqrt (Q γ)) := hsum
    _ ≤ T * D + C * Real.sqrt (T * Real.sqrt (T * ∑ γ : Γ, Q γ)) := by
      gcongr
    _ ≤ T * D + C * Real.sqrt (T * Real.sqrt (T * (M ^ 2 * N ^ 2))) := by
      gcongr
    _ = _ := by
      simp only [T, M, N, C, D]
      ring

end
end ColoredGraph
end Erdos888

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/Asymptotic.lean` -/

section
/-!
# Asymptotic bookkeeping for Erdős Problem 888

This file contains the elementary analytic interface used to assemble the
upper and lower estimates.  In particular, it turns eventual inequalities
between nonnegative real-valued functions into Mathlib's `IsBigO` and
`IsTheta` relations, proves that the comparison scale tends to infinity,
and records that taking a natural floor does not change this scale up to a
constant factor.
-/

open _root_.Filter
open scoped _root_.Topology

namespace Erdos888

/-! ## Assembling Landau estimates from inequalities -/

/-- An eventual pointwise upper bound between nonnegative real-valued
functions gives the corresponding big-O estimate. -/
theorem isBigO_of_eventually_nonneg_le {α : Type*} {l : Filter α}
    {f g : α → ℝ} {C : ℝ} (_hC : 0 < C)
    (hf : ∀ᶠ x in l, 0 ≤ f x) (hg : ∀ᶠ x in l, 0 ≤ g x)
    (hfg : ∀ᶠ x in l, f x ≤ C * g x) :
    f =O[l] g := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [hf, hg, hfg] with x hfx hgx hfgx
  rw [Real.norm_of_nonneg hfx, Real.norm_of_nonneg hgx]
  exact hfgx

/-! ## Growth and elementary comparisons for `scale` -/

/-- The quotient `n / log n` tends to infinity along the natural numbers. -/
private theorem natCast_div_log_tendsto_atTop :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log n) atTop atTop := by
  have hzero :
      Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < Real.log (n : ℝ) / (n : ℝ) := by
    filter_upwards
      [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_gt_atTop (0 : ℝ)),
       tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (0 : ℝ))]
      with n hlog hn
    exact div_pos hlog hn
  have hwithin :
      Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hzero, hpos⟩
  have hinv := hwithin.inv_tendsto_nhdsGT_zero
  change Tendsto
    (fun n : ℕ ↦ (Real.log (n : ℝ) / (n : ℝ))⁻¹) atTop atTop at hinv
  simpa only [inv_div] using hinv

/-- The comparison scale `n log log n / log n` tends to infinity. -/
theorem scale_tendsto_atTop : Tendsto scale atTop atTop := by
  have hloglog : Tendsto (fun n : ℕ ↦ Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hprod := natCast_div_log_tendsto_atTop.atTop_mul_atTop₀ hloglog
  change Tendsto
    (fun n : ℕ ↦ (n : ℝ) * Real.log (Real.log n) / Real.log n) atTop atTop
  convert hprod using 1
  funext n
  ring

/-! ## Harmonic sums and logarithmic growth -/

end Erdos888

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/SmoothCore.lean` -/

/-!
# Smooth squarefree cores for Erdős Problem 888

This module isolates the Rankin-trick estimate used for the `S₃` term.  The
set `smoothCoreSet n X` consists of the squarefree positive integers `c`
which satisfy `c X² ≤ n` and whose prime factors are all below `2X`.

The main algebraic result is `T0_rankin`: with exponent `3/4`, the cardinality
of this set is bounded by the Rankin CS.scale times the finite Euler product over
primes below `2X`.  Everything in this file is finite; in particular no
convergence or infinite Euler-product statement is hidden in the definition.
-/

namespace Erdos888

/-- The smooth squarefree cores occurring after the `Y`-sum in the `S₃`
estimate.  Writing the size condition as `c * X ^ 2 ≤ n` avoids all floor
rounding. -/
def smoothCoreSet (n X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun c ↦
    Squarefree c ∧ c * X ^ 2 ≤ n ∧ ∀ p ∈ c.primeFactors, p < 2 * X

/-- The counting function denoted `T₀(X)` in the paper (with the ambient
parameter `n` made explicit). -/
def T0 (n X : ℕ) : ℕ :=
  (smoothCoreSet n X).card

theorem mem_smoothCoreSet {n X c : ℕ} :
    c ∈ smoothCoreSet n X ↔
      1 ≤ c ∧ c ≤ n ∧ Squarefree c ∧ c * X ^ 2 ≤ n ∧
        ∀ p ∈ c.primeFactors, p < 2 * X := by
  simp [smoothCoreSet, and_assoc]

theorem smoothCoreSet_pos {n X c : ℕ} (hc : c ∈ smoothCoreSet n X) :
    0 < c := by
  exact (mem_smoothCoreSet.mp hc).1

theorem smoothCoreSet_squarefree {n X c : ℕ}
    (hc : c ∈ smoothCoreSet n X) : Squarefree c :=
  (mem_smoothCoreSet.mp hc).2.2.1

theorem smoothCoreSet_size {n X c : ℕ} (hc : c ∈ smoothCoreSet n X) :
    c * X ^ 2 ≤ n :=
  (mem_smoothCoreSet.mp hc).2.2.2.1

theorem smoothCoreSet_primeFactor_lt {n X c p : ℕ}
    (hc : c ∈ smoothCoreSet n X) (hp : p ∈ c.primeFactors) :
    p < 2 * X :=
  (mem_smoothCoreSet.mp hc).2.2.2.2 p hp

/-- The finite Euler product which occurs in Rankin's trick. -/
noncomputable def rankinMoment (X : ℕ) : ℝ :=
  ∏ p ∈ (2 * X).primesBelow, (1 + (p : ℝ) ^ (-(3 / 4 : ℝ)))

/-- The Rankin CS.scale `(n / X²)^(3/4)`. -/
noncomputable def rankinScale (n X : ℕ) : ℝ :=
  ((n : ℝ) / (X : ℝ) ^ 2) ^ (3 / 4 : ℝ)

/-- Logarithm of the Rankin Euler-product majorant. -/
noncomputable def rankinPrimeSum (X : ℕ) : ℝ :=
  ∑ p ∈ (2 * X).primesBelow, (p : ℝ) ^ (-(3 / 4 : ℝ))

/-- The finite Euler product is bounded by the exponential of its linear
prime sum, using `1 + u ≤ exp u` term by term. -/
theorem rankinMoment_le_exp_primeSum (X : ℕ) :
    rankinMoment X ≤ Real.exp (rankinPrimeSum X) := by
  classical
  rw [rankinMoment, rankinPrimeSum, Real.exp_sum]
  apply Finset.prod_le_prod
  · intro p hp
    positivity
  · intro p hp
    simpa [add_comm] using
      Real.add_one_le_exp ((p : ℝ) ^ (-(3 / 4 : ℝ)))

/-- Comparison with the inclusive prime sum from `PrimeEstimates`. -/
theorem rankinPrimeSum_le_primeThreeQuarterSum (X : ℕ) :
    rankinPrimeSum X ≤ primeThreeQuarterSum (2 * X) := by
  classical
  unfold rankinPrimeSum primeThreeQuarterSum
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    rw [Nat.mem_primesBelow] at hp
    rw [mem_primesUpTo]
    exact ⟨hp.2, hp.1.le⟩
  · intro p hp hnot
    positivity

theorem primeThreeQuarterSum_mono {m n : ℕ} (hmn : m ≤ n) :
    primeThreeQuarterSum m ≤ primeThreeQuarterSum n := by
  classical
  unfold primeThreeQuarterSum
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    rw [mem_primesUpTo] at hp ⊢
    exact ⟨hp.1, hp.2.trans hmn⟩
  · intro p hp hnot
    positivity

/-- Natural cutoff corresponding to `(log n)^4`. -/
noncomputable def logFourthThreshold (n : ℕ) : ℕ :=
  ⌊(Real.log (n : ℝ)) ^ 4⌋₊

theorem logFourthThreshold_tendsto_atTop :
    Filter.Tendsto logFourthThreshold Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  have hlog := (Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (max 1 (B : ℝ))
  filter_upwards [hlog] with n hn
  apply Nat.le_floor
  have hB : (B : ℝ) ≤ Real.log (n : ℝ) :=
    (le_max_right (1 : ℝ) B).trans hn
  have hlogOne : 1 ≤ Real.log (n : ℝ) :=
    (le_max_left (1 : ℝ) B).trans hn
  calc
    (B : ℝ) ≤ Real.log (n : ℝ) := hB
    _ ≤ (Real.log (n : ℝ)) ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ Real.log (n : ℝ) by linarith)
        (sub_nonneg.mpr hlogOne)]
    _ ≤ (Real.log (n : ℝ)) ^ 4 := by
      have hsqOne : 1 ≤ (Real.log (n : ℝ)) ^ 2 := one_le_pow₀ hlogOne
      nlinarith [mul_nonneg (sq_nonneg (Real.log (n : ℝ)))
        (sub_nonneg.mpr hsqOne)]

theorem lambda_logFourthThreshold_tendsto_atTop :
    Filter.Tendsto (fun n : ℕ ↦ lambda (logFourthThreshold n : ℝ))
      Filter.atTop Filter.atTop := by
  have hcast : Filter.Tendsto (fun n : ℕ ↦ (logFourthThreshold n : ℝ))
      Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp logFourthThreshold_tendsto_atTop
  have hmul : Filter.Tendsto
      (fun n : ℕ ↦ Real.exp 1 * (logFourthThreshold n : ℝ))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (Real.exp_pos 1) hcast
  exact Real.tendsto_log_atTop.comp hmul

/-- Uniform `n^(1/16)` bound for the Rankin Euler product throughout the
small range `X ≤ (log n)^4`. -/
theorem eventually_rankinMoment_le_sixteenth :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ X : ℕ,
      0 < X → X ≤ logFourthThreshold n →
        rankinMoment X ≤ (n : ℝ) ^ (1 / 16 : ℝ) := by
  obtain ⟨C, hC⟩ := primeThreeQuarterSum_isBigO_scale.bound
  let D : ℝ := max 1 C
  have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left 1 C)
  have hdouble : Filter.Tendsto (fun n : ℕ ↦ 2 * logFourthThreshold n)
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.2 fun B ↦ ?_
    filter_upwards [logFourthThreshold_tendsto_atTop.eventually_ge_atTop B]
      with n hn
    omega
  have hbound := hdouble.eventually hC
  have hlamLarge := lambda_logFourthThreshold_tendsto_atTop.eventually_ge_atTop (32 * D)
  have hthresholdPos := logFourthThreshold_tendsto_atTop.eventually_gt_atTop 0
  have hlogPos := (Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_gt_atTop 0
  filter_upwards [hbound, hlamLarge, hthresholdPos, hlogPos,
    Filter.eventually_ge_atTop 1] with n hbound hlamLarge hLpos hlogPos hn X hX hXL
  let L := logFourthThreshold n
  have hXL' : X ≤ L := by simpa [L] using hXL
  have hL : 0 < L := hLpos
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have h2L : 0 < 2 * L := by positivity
  have hlamL : 0 < lambda (L : ℝ) := lambda_pos (by exact_mod_cast hL)
  have hlam2L : 0 < lambda ((2 * L : ℕ) : ℝ) :=
    lambda_pos (by exact_mod_cast h2L)
  have hsumNonneg : 0 ≤ primeThreeQuarterSum (2 * L) := by
    unfold primeThreeQuarterSum
    positivity
  have hscaleNonneg :
      0 ≤ ((2 * L : ℕ) : ℝ) ^ (1 / 4 : ℝ) /
        lambda ((2 * L : ℕ) : ℝ) := by positivity
  have hQbound :
      primeThreeQuarterSum (2 * L) ≤
        D * (((2 * L : ℕ) : ℝ) ^ (1 / 4 : ℝ) /
          lambda ((2 * L : ℕ) : ℝ)) := by
    have hb : ‖primeThreeQuarterSum (2 * L)‖ ≤
        C * ‖((2 * L : ℕ) : ℝ) ^ (1 / 4 : ℝ) /
          lambda ((2 * L : ℕ) : ℝ)‖ := by
      simpa [L] using hbound
    rw [Real.norm_of_nonneg hsumNonneg, Real.norm_of_nonneg hscaleNonneg] at hb
    exact hb.trans <| mul_le_mul_of_nonneg_right (le_max_right 1 C) hscaleNonneg
  have hlamMono : lambda (L : ℝ) ≤ lambda ((2 * L : ℕ) : ℝ) := by
    apply lambda_mono hLr
    exact_mod_cast (show L ≤ 2 * L by omega)
  have hroot : ((2 * L : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤
      2 * Real.log (n : ℝ) := by
    have hfloor : (L : ℝ) ≤ (Real.log (n : ℝ)) ^ 4 := by
      exact Nat.floor_le (pow_nonneg hlogPos.le 4)
    have hbase : ((2 * L : ℕ) : ℝ) ≤
        (2 * Real.log (n : ℝ)) ^ 4 := by
      norm_num at ⊢
      nlinarith [sq_nonneg (Real.log (n : ℝ)),
        mul_nonneg (sq_nonneg (Real.log (n : ℝ)))
          (sq_nonneg (Real.log (n : ℝ)))]
    calc
      ((2 * L : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤
          ((2 * Real.log (n : ℝ)) ^ 4) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hbase (by norm_num)
      _ = 2 * Real.log (n : ℝ) := by
        have hnonneg : 0 ≤ 2 * Real.log (n : ℝ) := by positivity
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
        norm_num
  have hscale :
      ((2 * L : ℕ) : ℝ) ^ (1 / 4 : ℝ) /
          lambda ((2 * L : ℕ) : ℝ) ≤
        (2 * Real.log (n : ℝ)) / lambda (L : ℝ) := by
    exact div_le_div₀ (by positivity) hroot hlamL hlamMono
  have hcoef : 2 * D / lambda (L : ℝ) ≤ 1 / 16 := by
    rw [div_le_iff₀ hlamL]
    linarith
  have hQlog : primeThreeQuarterSum (2 * L) ≤
      Real.log (n : ℝ) / 16 := by
    calc
      primeThreeQuarterSum (2 * L) ≤
          D * (((2 * L : ℕ) : ℝ) ^ (1 / 4 : ℝ) /
            lambda ((2 * L : ℕ) : ℝ)) := hQbound
      _ ≤ D * ((2 * Real.log (n : ℝ)) / lambda (L : ℝ)) :=
        mul_le_mul_of_nonneg_left hscale hDpos.le
      _ = (2 * D / lambda (L : ℝ)) * Real.log (n : ℝ) := by ring
      _ ≤ (1 / 16 : ℝ) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right hcoef hlogPos.le
      _ = Real.log (n : ℝ) / 16 := by ring
  have hSlog : rankinPrimeSum X ≤ Real.log (n : ℝ) / 16 :=
    (rankinPrimeSum_le_primeThreeQuarterSum X).trans <|
      (primeThreeQuarterSum_mono (Nat.mul_le_mul_left 2 hXL')).trans hQlog
  calc
    rankinMoment X ≤ Real.exp (rankinPrimeSum X) := rankinMoment_le_exp_primeSum X
    _ ≤ Real.exp (Real.log (n : ℝ) / 16) := Real.exp_monotone hSlog
    _ = (n : ℝ) ^ (1 / 16 : ℝ) := by
      rw [Real.rpow_def_of_pos (by exact_mod_cast (show 0 < n by omega))]
      congr 1 <;> ring

private theorem cast_prod_rpow (s : Finset ℕ) (a : ℝ) :
    ((∏ p ∈ s, p : ℕ) : ℝ) ^ a = ∏ p ∈ s, (p : ℝ) ^ a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
      calc
        ((∏ q ∈ insert p s, q : ℕ) : ℝ) ^ a =
            ((p : ℝ) * ((∏ q ∈ s, q : ℕ) : ℝ)) ^ a := by
              rw [Finset.prod_insert hp, Nat.cast_mul]
        _ = (p : ℝ) ^ a * ((∏ q ∈ s, q : ℕ) : ℝ) ^ a :=
          Real.mul_rpow (by positivity) (by positivity)
        _ = (p : ℝ) ^ a * ∏ q ∈ s, (q : ℝ) ^ a := by rw [ih]
        _ = ∏ q ∈ insert p s, (q : ℝ) ^ a := by
          rw [Finset.prod_insert hp]

private theorem primeFactors_injective_on_smoothCoreSet (n X : ℕ) :
    Set.InjOn Nat.primeFactors (smoothCoreSet n X : Set ℕ) := by
  intro c hc d hd hcd
  rw [← Nat.prod_primeFactors_of_squarefree (smoothCoreSet_squarefree hc),
    ← Nat.prod_primeFactors_of_squarefree (smoothCoreSet_squarefree hd), hcd]

/-- The weighted sum over smooth squarefree cores is at most the complete
Euler product over the allowed primes. -/
theorem weighted_smoothCoreSum_le_rankinMoment (n X : ℕ) :
    (∑ c ∈ smoothCoreSet n X, (c : ℝ) ^ (-(3 / 4 : ℝ))) ≤
      rankinMoment X := by
  classical
  let P : Finset ℕ := (2 * X).primesBelow
  have hinj : Set.InjOn Nat.primeFactors (smoothCoreSet n X : Set ℕ) :=
    primeFactors_injective_on_smoothCoreSet n X
  have hsub : (smoothCoreSet n X).image Nat.primeFactors ⊆ P.powerset := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨c, hc, rfl⟩
    rw [Finset.mem_powerset]
    intro p hp
    rw [Nat.mem_primesBelow]
    exact ⟨smoothCoreSet_primeFactor_lt hc hp,
      Nat.prime_of_mem_primeFactors hp⟩
  calc
    (∑ c ∈ smoothCoreSet n X, (c : ℝ) ^ (-(3 / 4 : ℝ))) =
        ∑ c ∈ smoothCoreSet n X,
          ∏ p ∈ c.primeFactors, (p : ℝ) ^ (-(3 / 4 : ℝ)) := by
            apply Finset.sum_congr rfl
            intro c hc
            rw [← cast_prod_rpow]
            congr 1
            exact_mod_cast (Nat.prod_primeFactors_of_squarefree
              (smoothCoreSet_squarefree hc)).symm
    _ = ∑ s ∈ (smoothCoreSet n X).image Nat.primeFactors,
          ∏ p ∈ s, (p : ℝ) ^ (-(3 / 4 : ℝ)) := by
            symm
            exact Finset.sum_image hinj
    _ ≤ ∑ s ∈ P.powerset,
          ∏ p ∈ s, (p : ℝ) ^ (-(3 / 4 : ℝ)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsub
            intro s hs hnot
            positivity
    _ = rankinMoment X := by
      rw [← Finset.prod_one_add]
      rfl

private theorem one_le_rankin_term {n X c : ℕ} (hX : 0 < X)
    (hc : c ∈ smoothCoreSet n X) :
    1 ≤ rankinScale n X * (c : ℝ) ^ (-(3 / 4 : ℝ)) := by
  have hcpos : (0 : ℝ) < c := by exact_mod_cast smoothCoreSet_pos hc
  have hXpos : (0 : ℝ) < X := by exact_mod_cast hX
  have hsize : (c : ℝ) * (X : ℝ) ^ 2 ≤ n := by
    exact_mod_cast smoothCoreSet_size hc
  have hbase : 1 ≤ (n : ℝ) / ((X : ℝ) ^ 2 * c) := by
    rw [one_le_div₀]
    · nlinarith
    · positivity
  have hrpow :
      1 ≤ ((n : ℝ) / ((X : ℝ) ^ 2 * c)) ^ (3 / 4 : ℝ) :=
    Real.one_le_rpow hbase (by norm_num)
  calc
    1 ≤ ((n : ℝ) / ((X : ℝ) ^ 2 * c)) ^ (3 / 4 : ℝ) := hrpow
    _ = rankinScale n X * (c : ℝ) ^ (-(3 / 4 : ℝ)) := by
      rw [rankinScale, Real.div_rpow (by positivity) (by positivity),
        Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow (show 0 ≤ (X : ℝ) ^ 2 by positivity)
          (show 0 ≤ (c : ℝ) by positivity),
        Real.rpow_neg (le_of_lt hcpos)]
      ring

/-- Rankin's trick with exponent `3/4`, in the exact finite form used in the
smooth-core estimate. -/
theorem T0_rankin {n X : ℕ} (hX : 0 < X) :
    (T0 n X : ℝ) ≤ rankinScale n X * rankinMoment X := by
  classical
  calc
    (T0 n X : ℝ) = ∑ c ∈ smoothCoreSet n X, (1 : ℝ) := by
      simp [T0]
    _ ≤ ∑ c ∈ smoothCoreSet n X,
        rankinScale n X * (c : ℝ) ^ (-(3 / 4 : ℝ)) := by
      exact Finset.sum_le_sum fun c hc ↦ one_le_rankin_term hX hc
    _ = rankinScale n X *
        ∑ c ∈ smoothCoreSet n X, (c : ℝ) ^ (-(3 / 4 : ℝ)) := by
      rw [Finset.mul_sum]
    _ ≤ rankinScale n X * rankinMoment X := by
      have hscale : 0 ≤ rankinScale n X := by
        apply Real.rpow_nonneg
        positivity
      exact mul_le_mul_of_nonneg_left
        (weighted_smoothCoreSum_le_rankinMoment n X)
        hscale

/-- The concrete `13/16` consequence used in the small-CS.scale range: a
`n^(1/16)` bound for the Euler product combines with Rankin's exponent
`3/4` to give `n^(13/16) X^(-3/2)`. -/
theorem T0_le_thirteenSixteenths {n X : ℕ} (hX : 0 < X)
    (hmoment : rankinMoment X ≤ (n : ℝ) ^ (1 / 16 : ℝ)) :
    (T0 n X : ℝ) ≤
      (n : ℝ) ^ (13 / 16 : ℝ) * (X : ℝ) ^ (-(3 / 2 : ℝ)) := by
  by_cases hn0 : n = 0
  · subst n
    have hempty : smoothCoreSet 0 X = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro c hc
      have hcpos := smoothCoreSet_pos hc
      have hsize := smoothCoreSet_size hc
      nlinarith [pow_pos hX 2]
    simp [T0, hempty]
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  have hnonneg : 0 ≤ rankinScale n X := by
    apply Real.rpow_nonneg
    positivity
  refine (T0_rankin hX).trans <| (mul_le_mul_of_nonneg_left hmoment hnonneg).trans ?_
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  rw [rankinScale, Real.div_rpow (by positivity) (by positivity),
    show (13 / 16 : ℝ) = 3 / 4 + 1 / 16 by norm_num,
    Real.rpow_add (show (0 : ℝ) < n by exact_mod_cast hn) (3 / 4) (1 / 16)]
  have hpow : ((X : ℝ) ^ 2) ^ (3 / 4 : ℝ) =
      (X : ℝ) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hXr)]
    norm_num
  rw [hpow, Real.rpow_neg (le_of_lt hXr)]
  simp only [div_eq_mul_inv]
  ring_nf
  exact le_rfl

/-- The trivial counting bound, useful in the large-`X` range. -/
theorem T0_le_div (n X : ℕ) (hX : 0 < X) : T0 n X ≤ n / X ^ 2 := by
  classical
  rw [T0]
  calc
    (smoothCoreSet n X).card ≤ (Finset.Icc 1 (n / X ^ 2)).card := by
      apply Finset.card_le_card
      intro c hc
      rw [Finset.mem_Icc]
      refine ⟨(mem_smoothCoreSet.mp hc).1, ?_⟩
      exact Nat.le_div_iff_mul_le (pow_pos hX 2) |>.2 <| by
        simpa [mul_comm] using smoothCoreSet_size hc
    _ ≤ n / X ^ 2 := by simp

/-! ## Bounds for the reduced `S₃` summand -/

/-- The contribution remaining after summing the `Y` variable, before the
outer sum over dyadic `X`. -/
noncomputable def smoothCoreTerm (n X : ℕ) : ℝ :=
  Real.sqrt (n : ℝ) *
    (Real.sqrt ((X : ℝ) * (T0 n X : ℝ)) / lambda (X : ℝ))

/-- Trivial large-CS.scale estimate for one dyadic summand. -/
theorem smoothCoreTerm_le_large {n X : ℕ} (hX : 0 < X) :
    smoothCoreTerm n X ≤ (n : ℝ) / Real.sqrt (X : ℝ) := by
  have hTnat := T0_le_div n X hX
  have hTcast : (T0 n X : ℝ) ≤ (n : ℝ) / (X : ℝ) ^ 2 := by
    calc
      (T0 n X : ℝ) ≤ ((n / X ^ 2 : ℕ) : ℝ) := by exact_mod_cast hTnat
      _ ≤ (n : ℝ) / ((X ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
      _ = (n : ℝ) / (X : ℝ) ^ 2 := by norm_num
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have hlam : 1 ≤ lambda (X : ℝ) := by
    rw [lambda_eq_one_add_log hXr.ne']
    have : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
    linarith
  have hsqrt :
      Real.sqrt ((X : ℝ) * (T0 n X : ℝ)) ≤
        Real.sqrt ((n : ℝ) / (X : ℝ)) := by
    apply Real.sqrt_le_sqrt
    calc
      (X : ℝ) * (T0 n X : ℝ) ≤
          (X : ℝ) * ((n : ℝ) / (X : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hTcast hXr.le
      _ = (n : ℝ) / (X : ℝ) := by field_simp
  unfold smoothCoreTerm
  calc
    Real.sqrt (n : ℝ) *
        (Real.sqrt ((X : ℝ) * (T0 n X : ℝ)) / lambda (X : ℝ)) ≤
      Real.sqrt (n : ℝ) * Real.sqrt ((X : ℝ) * (T0 n X : ℝ)) := by
        gcongr
        exact (div_le_iff₀ (lambda_pos (by exact_mod_cast hX))).2 <| by
          nlinarith [Real.sqrt_nonneg ((X : ℝ) * (T0 n X : ℝ))]
    _ ≤ Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) / (X : ℝ)) := by
      gcongr
    _ = (n : ℝ) / Real.sqrt (X : ℝ) := by
      rw [Real.sqrt_div (by positivity)]
      calc
        Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) / Real.sqrt (X : ℝ)) =
            (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) /
              Real.sqrt (X : ℝ) := by ring
        _ = (n : ℝ) / Real.sqrt (X : ℝ) := by
          rw [Real.mul_self_sqrt (by positivity)]

/-- Small-CS.scale estimate for one dyadic summand, conditional only on the
uniform Euler-product bound supplied by the Rankin argument. -/
theorem smoothCoreTerm_le_small {n X : ℕ} (hn : 0 < n) (hX : 0 < X)
    (hmoment : rankinMoment X ≤ (n : ℝ) ^ (1 / 16 : ℝ)) :
    smoothCoreTerm n X ≤ (n : ℝ) ^ (29 / 32 : ℝ) := by
  have hT := T0_le_thirteenSixteenths hX hmoment
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have hlam : 1 ≤ lambda (X : ℝ) := by
    rw [lambda_eq_one_add_log hXr.ne']
    have : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
    linarith
  have hinside :
      (X : ℝ) * (T0 n X : ℝ) ≤
        (n : ℝ) ^ (13 / 16 : ℝ) * (X : ℝ) ^ (-(1 / 2 : ℝ)) := by
    calc
      (X : ℝ) * (T0 n X : ℝ) ≤
          (X : ℝ) * ((n : ℝ) ^ (13 / 16 : ℝ) *
            (X : ℝ) ^ (-(3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hT hXr.le
      _ = (n : ℝ) ^ (13 / 16 : ℝ) * (X : ℝ) ^ (-(1 / 2 : ℝ)) := by
        calc
          (X : ℝ) * ((n : ℝ) ^ (13 / 16 : ℝ) *
              (X : ℝ) ^ (-(3 / 2 : ℝ))) =
              (n : ℝ) ^ (13 / 16 : ℝ) *
                ((X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (-(3 / 2 : ℝ))) := by
            norm_num [Real.rpow_one]
            ring
          _ = (n : ℝ) ^ (13 / 16 : ℝ) *
              (X : ℝ) ^ (1 + (-(3 / 2 : ℝ))) := by
            rw [Real.rpow_add hXr]
          _ = _ := by norm_num
  unfold smoothCoreTerm
  calc
    Real.sqrt (n : ℝ) *
        (Real.sqrt ((X : ℝ) * (T0 n X : ℝ)) / lambda (X : ℝ)) ≤
      Real.sqrt (n : ℝ) * Real.sqrt ((X : ℝ) * (T0 n X : ℝ)) := by
        gcongr
        exact (div_le_iff₀ (lambda_pos (by exact_mod_cast hX))).2 <| by
          nlinarith [Real.sqrt_nonneg ((X : ℝ) * (T0 n X : ℝ))]
    _ ≤ Real.sqrt (n : ℝ) *
        Real.sqrt ((n : ℝ) ^ (13 / 16 : ℝ) *
          (X : ℝ) ^ (-(1 / 2 : ℝ))) := by
      gcongr
    _ = (n : ℝ) ^ (29 / 32 : ℝ) * (X : ℝ) ^ (-(1 / 4 : ℝ)) := by
      simp only [Real.sqrt_eq_rpow]
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (le_of_lt hXr),
        ← Real.rpow_mul (le_of_lt hnr)]
      norm_num
      calc
        (n : ℝ) ^ (1 / 2 : ℝ) *
            ((n : ℝ) ^ (13 / 32 : ℝ) * (X : ℝ) ^ (-(1 / 4 : ℝ))) =
            ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (13 / 32 : ℝ)) *
              (X : ℝ) ^ (-(1 / 4 : ℝ)) := by ring
        _ = (n : ℝ) ^ ((1 / 2 : ℝ) + 13 / 32) *
              (X : ℝ) ^ (-(1 / 4 : ℝ)) := by rw [Real.rpow_add hnr]
        _ = _ := by norm_num
    _ ≤ (n : ℝ) ^ (29 / 32 : ℝ) := by
      have hXinvrpow : (X : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 := by
        simpa only [Real.rpow_zero] using
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) (by norm_num : (-(1 / 4 : ℝ)) ≤ 0)
      exact mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _) hXinvrpow

theorem smoothCoreTerm_nonneg (n X : ℕ) : 0 ≤ smoothCoreTerm n X := by
  by_cases hX : X = 0
  · subst X
    simp [smoothCoreTerm, lambda]
  · unfold smoothCoreTerm
    exact mul_nonneg (Real.sqrt_nonneg _) <|
      div_nonneg (Real.sqrt_nonneg _) (lambda_pos (by exact_mod_cast (Nat.pos_of_ne_zero hX))).le

private theorem index_le_two_pow (i : ℕ) : i ≤ 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
      cases i with
      | zero => norm_num
      | succ i =>
          rw [pow_succ]
          omega

private theorem sqrt_two_pow (i : ℕ) :
    Real.sqrt ((2 : ℝ) ^ i) = (Real.sqrt 2) ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
      rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

/-- A finite tail of inverse square roots of dyadic powers is controlled by
its first term.  The deliberately round constant `4` avoids carrying the
exact factor `(1 - 2⁻¹ᐟ²)⁻¹`. -/
private theorem invSqrtDyadicTail_le (k m : ℕ) :
    (∑ j ∈ Finset.range m,
      1 / Real.sqrt ((2 : ℝ) ^ (k + j))) ≤
      4 / Real.sqrt ((2 : ℝ) ^ k) := by
  let q : ℝ := (Real.sqrt 2)⁻¹
  have hsqrtPos : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hsqrtOne : 1 < Real.sqrt (2 : ℝ) := by
    have hsquare := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have hq0 : 0 ≤ q := inv_nonneg.mpr hsqrtPos.le
  have hq1 : q < 1 := by
    dsimp [q]
    exact inv_lt_one_of_one_lt₀ hsqrtOne
  have hgeom : (∑ j ∈ Finset.range m, q ^ j) ≤ 4 := by
    have hlt := geom_sum_Ico_le_of_lt_one (m := 0) (n := m) hq0 hq1
    have hdenom : (1 - q)⁻¹ ≤ 4 := by
      rw [inv_le_iff_one_le_mul₀' (sub_pos.mpr hq1)]
      dsimp [q]
      have hsqrtLower : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
        have hsquare := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
        nlinarith [Real.sqrt_nonneg (2 : ℝ)]
      have hinv : (Real.sqrt 2)⁻¹ ≤ 3 / 4 := by
        rw [inv_le_iff_one_le_mul₀' hsqrtPos]
        nlinarith
      linarith
    have hdenom' : q ^ 0 / (1 - q) ≤ 4 := by
      simpa [div_eq_mul_inv] using hdenom
    simpa using hlt.trans hdenom'
  calc
    (∑ j ∈ Finset.range m,
        1 / Real.sqrt ((2 : ℝ) ^ (k + j))) =
        q ^ k * ∑ j ∈ Finset.range m, q ^ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [sqrt_two_pow, pow_add]
      dsimp [q]
      rw [inv_pow, inv_pow]
      field_simp
    _ ≤ q ^ k * 4 :=
      mul_le_mul_of_nonneg_left hgeom (pow_nonneg hq0 k)
    _ = 4 / Real.sqrt ((2 : ℝ) ^ k) := by
      rw [sqrt_two_pow]
      dsimp [q]
      rw [inv_pow]
      field_simp

/-- The reduced `S₃` contribution at the canonical base-two scales. -/
noncomputable def smoothCoreS3 (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (Nat.log 2 n + 1), smoothCoreTerm n (2 ^ i)

private theorem smoothCoreS3_small_le {n L : ℕ} (hn : 0 < n)
    (hmoment : ∀ X : ℕ, 0 < X → X ≤ L →
      rankinMoment X ≤ (n : ℝ) ^ (1 / 16 : ℝ)) :
    (∑ i ∈ (Finset.range (Nat.log 2 n + 1)).filter (fun i ↦ 2 ^ i ≤ L),
        smoothCoreTerm n (2 ^ i)) ≤
      (L + 1 : ℕ) * (n : ℝ) ^ (29 / 32 : ℝ) := by
  classical
  let s := (Finset.range (Nat.log 2 n + 1)).filter (fun i ↦ 2 ^ i ≤ L)
  have hsCard : s.card ≤ L + 1 := by
    have hsub : s ⊆ Finset.range (L + 1) := by
      intro i hi
      rw [Finset.mem_range]
      have hiL : 2 ^ i ≤ L := (Finset.mem_filter.mp hi).2
      exact (index_le_two_pow i).trans hiL |>.trans_lt (Nat.lt_succ_self L)
    simpa using Finset.card_le_card hsub
  have hterm : ∀ i ∈ s,
      smoothCoreTerm n (2 ^ i) ≤ (n : ℝ) ^ (29 / 32 : ℝ) := by
    intro i hi
    apply smoothCoreTerm_le_small hn (pow_pos (by norm_num) i)
    apply hmoment (2 ^ i) (pow_pos (by norm_num) i)
    exact (Finset.mem_filter.mp hi).2
  have hsum := Finset.sum_le_card_nsmul s
    (fun i ↦ smoothCoreTerm n (2 ^ i))
    ((n : ℝ) ^ (29 / 32 : ℝ)) hterm
  change (∑ i ∈ s, smoothCoreTerm n (2 ^ i)) ≤ _
  calc
    (∑ i ∈ s, smoothCoreTerm n (2 ^ i)) ≤
        (s.card : ℝ) * (n : ℝ) ^ (29 / 32 : ℝ) := by
      simpa [nsmul_eq_mul] using hsum
    _ ≤ (L + 1 : ℕ) * (n : ℝ) ^ (29 / 32 : ℝ) := by
      gcongr

private theorem smoothCoreS3_large_le {n L : ℕ} (hL : 0 < L) :
    (∑ i ∈ (Finset.range (Nat.log 2 n + 1)).filter (fun i ↦ ¬ 2 ^ i ≤ L),
        smoothCoreTerm n (2 ^ i)) ≤
      4 * (n : ℝ) / Real.sqrt (L : ℝ) := by
  classical
  let R := Nat.log 2 n + 1
  let k := Nat.log 2 L + 1
  let s := (Finset.range R).filter (fun i ↦ ¬ 2 ^ i ≤ L)
  have hsIco : s ⊆ Finset.Ico k R := by
    intro i hi
    have hiR : i < R := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hLi : L < 2 ^ i := Nat.lt_of_not_ge (Finset.mem_filter.mp hi).2
    have hi0 : i ≠ 0 := by
      intro hiZero
      subst i
      norm_num at hLi
      omega
    have hlogi : Nat.log 2 L < i := Nat.log_lt_of_lt_pow' hi0 hLi
    exact Finset.mem_Ico.mpr ⟨by simpa [k] using hlogi, hiR⟩
  have hlargeTerm : ∀ i ∈ s,
      smoothCoreTerm n (2 ^ i) ≤
        (n : ℝ) / Real.sqrt ((2 : ℕ) ^ i : ℝ) := by
    intro i hi
    simpa using smoothCoreTerm_le_large (n := n)
      (X := 2 ^ i) (pow_pos (by norm_num) i)
  have hnonneg : ∀ i ∈ Finset.Ico k R,
      i ∉ s → 0 ≤ (n : ℝ) / Real.sqrt ((2 : ℕ) ^ i : ℝ) := by
    intro i hi hnot
    positivity
  calc
    (∑ i ∈ (Finset.range (Nat.log 2 n + 1)).filter
        (fun i ↦ ¬ 2 ^ i ≤ L), smoothCoreTerm n (2 ^ i)) =
        ∑ i ∈ s, smoothCoreTerm n (2 ^ i) := by rfl
    _ ≤ ∑ i ∈ s, (n : ℝ) / Real.sqrt ((2 : ℕ) ^ i : ℝ) := by
      exact Finset.sum_le_sum hlargeTerm
    _ ≤ ∑ i ∈ Finset.Ico k R,
        (n : ℝ) / Real.sqrt ((2 : ℕ) ^ i : ℝ) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsIco hnonneg
    _ = (n : ℝ) * ∑ j ∈ Finset.range (R - k),
        1 / Real.sqrt ((2 : ℝ) ^ (k + j)) := by
      rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      norm_num [div_eq_mul_inv]
    _ ≤ (n : ℝ) * (4 / Real.sqrt ((2 : ℝ) ^ k)) := by
      exact mul_le_mul_of_nonneg_left (invSqrtDyadicTail_le k (R - k)) (by positivity)
    _ ≤ 4 * (n : ℝ) / Real.sqrt (L : ℝ) := by
      have hLpow : L < 2 ^ k := by
        simpa [k] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) L
      have hsqrt : Real.sqrt (L : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ k) := by
        apply Real.sqrt_le_sqrt
        exact_mod_cast hLpow.le
      have hsqrtL : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hL)
      have hsqrtPow : 0 < Real.sqrt ((2 : ℝ) ^ k) := by positivity
      have hinv : 1 / Real.sqrt ((2 : ℝ) ^ k) ≤
          1 / Real.sqrt (L : ℝ) := by
        exact one_div_le_one_div_of_le hsqrtL hsqrt
      calc
        (n : ℝ) * (4 / Real.sqrt ((2 : ℝ) ^ k)) =
            (4 * (n : ℝ)) * (1 / Real.sqrt ((2 : ℝ) ^ k)) := by ring
        _ ≤ (4 * (n : ℝ)) * (1 / Real.sqrt (L : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = 4 * (n : ℝ) / Real.sqrt (L : ℝ) := by ring

theorem smoothCoreS3_nonneg (n : ℕ) : 0 ≤ smoothCoreS3 n := by
  unfold smoothCoreS3
  exact Finset.sum_nonneg fun i hi ↦ smoothCoreTerm_nonneg n (2 ^ i)

/-- The exact finite cutoff estimate behind the asymptotic `S₃` bound. -/
theorem smoothCoreS3_le_cutoff {n L : ℕ} (hn : 0 < n) (hL : 0 < L)
    (hmoment : ∀ X : ℕ, 0 < X → X ≤ L →
      rankinMoment X ≤ (n : ℝ) ^ (1 / 16 : ℝ)) :
    smoothCoreS3 n ≤
      (L + 1 : ℕ) * (n : ℝ) ^ (29 / 32 : ℝ) +
        4 * (n : ℝ) / Real.sqrt (L : ℝ) := by
  classical
  rw [smoothCoreS3, ← Finset.sum_filter_add_sum_filter_not
    (Finset.range (Nat.log 2 n + 1)) (fun i ↦ 2 ^ i ≤ L)
    (fun i ↦ smoothCoreTerm n (2 ^ i))]
  exact add_le_add (smoothCoreS3_small_le hn hmoment)
    (smoothCoreS3_large_le hL)

private theorem eventually_log_fifth_le_threeThirtySeconds :
    ∀ᶠ n : ℕ in Filter.atTop,
      (Real.log (n : ℝ)) ^ (5 : ℝ) ≤
        (n : ℝ) ^ (3 / 32 : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (5 : ℝ)
    (by norm_num : (0 : ℝ) < 3 / 32)).comp_tendsto
      (tendsto_natCast_atTop_atTop :
        Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)) Filter.atTop Filter.atTop)
  filter_upwards [h.eventuallyLE, Filter.eventually_ge_atTop 1] with n hn hn1
  have hlog : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hn1)
  change ‖Real.log (n : ℝ) ^ (5 : ℝ)‖ ≤
    ‖(n : ℝ) ^ (3 / 32 : ℝ)‖ at hn
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hn
  exact hn

/-- Explicit eventual form of the reduced smooth-core estimate. -/
theorem eventually_smoothCoreS3_le :
    ∀ᶠ n : ℕ in Filter.atTop,
      smoothCoreS3 n ≤ 6 * ((n : ℝ) / Real.log (n : ℝ)) := by
  have hlogLarge := (Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  have hLpos := logFourthThreshold_tendsto_atTop.eventually_gt_atTop 0
  filter_upwards [eventually_rankinMoment_le_sixteenth,
    eventually_log_fifth_le_threeThirtySeconds, hlogLarge, hLpos,
    Filter.eventually_ge_atTop 1] with n hmoment hlogFifth hlogLarge hLpos hn1
  let t : ℝ := Real.log (n : ℝ)
  let L : ℕ := logFourthThreshold n
  have hn : 0 < n := by omega
  have ht : 0 < t := lt_of_lt_of_le (by norm_num) hlogLarge
  have htTwo : 2 ≤ t := by simpa [t] using hlogLarge
  have hL : 0 < L := by simpa [L] using hLpos
  have hLupper : (L : ℝ) ≤ t ^ 4 := by
    simpa [L, t, logFourthThreshold] using
      (Nat.floor_le (show 0 ≤ (Real.log (n : ℝ)) ^ 4 by positivity))
  have hLplus : (L + 1 : ℕ) ≤ (2 : ℝ) * t ^ 4 := by
    norm_num at ⊢
    have ht4one : 1 ≤ t ^ 4 := one_le_pow₀ (by linarith [htTwo])
    linarith
  have hfloorLow : t ^ 4 - 1 < (L : ℝ) := by
    simpa [L, t, logFourthThreshold] using
      (Nat.sub_one_lt_floor ((Real.log (n : ℝ)) ^ 4))
  have ht2Lower : t ^ 2 ≤ (L : ℝ) := by
    have hgap : 1 ≤ t ^ 4 - t ^ 2 := by
      nlinarith [sq_nonneg (t ^ 2 - 1), sq_nonneg (t - 2)]
    linarith
  have hsqrtLower : t ≤ Real.sqrt (L : ℝ) := by
    calc
      t = Real.sqrt (t ^ 2) := by
        rw [Real.sqrt_sq_eq_abs, abs_of_pos ht]
      _ ≤ Real.sqrt (L : ℝ) := Real.sqrt_le_sqrt ht2Lower
  have hlogPow : t ^ (5 : ℕ) ≤ (n : ℝ) ^ (3 / 32 : ℝ) := by
    simpa [t, Real.rpow_natCast] using hlogFifth
  have hsmall :
      (L + 1 : ℕ) * (n : ℝ) ^ (29 / 32 : ℝ) ≤
        2 * ((n : ℝ) / t) := by
    rw [show 2 * ((n : ℝ) / t) = (2 * (n : ℝ)) / t by ring,
      le_div_iff₀ ht]
    calc
      ((L + 1 : ℕ) : ℝ) * (n : ℝ) ^ (29 / 32 : ℝ) * t ≤
          (2 * t ^ 4) * (n : ℝ) ^ (29 / 32 : ℝ) * t := by
        gcongr
      _ = 2 * t ^ 5 * (n : ℝ) ^ (29 / 32 : ℝ) := by ring
      _ ≤ 2 * (n : ℝ) ^ (3 / 32 : ℝ) *
          (n : ℝ) ^ (29 / 32 : ℝ) := by
        gcongr
      _ = 2 * (n : ℝ) := by
        calc
          2 * (n : ℝ) ^ (3 / 32 : ℝ) * (n : ℝ) ^ (29 / 32 : ℝ) =
              2 * ((n : ℝ) ^ (3 / 32 : ℝ) *
                (n : ℝ) ^ (29 / 32 : ℝ)) := by ring
          _ = 2 * (n : ℝ) ^ ((3 / 32 : ℝ) + 29 / 32) := by
            rw [Real.rpow_add (by exact_mod_cast hn)]
          _ = 2 * (n : ℝ) := by norm_num [Real.rpow_one]
  have hlarge : 4 * (n : ℝ) / Real.sqrt (L : ℝ) ≤
      4 * ((n : ℝ) / t) := by
    have hinv : 1 / Real.sqrt (L : ℝ) ≤ 1 / t :=
      one_div_le_one_div_of_le ht hsqrtLower
    calc
      4 * (n : ℝ) / Real.sqrt (L : ℝ) =
          (4 * (n : ℝ)) * (1 / Real.sqrt (L : ℝ)) := by ring
      _ ≤ (4 * (n : ℝ)) * (1 / t) := by
        exact mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 4 * ((n : ℝ) / t) := by ring
  calc
    smoothCoreS3 n ≤
        (L + 1 : ℕ) * (n : ℝ) ^ (29 / 32 : ℝ) +
          4 * (n : ℝ) / Real.sqrt (L : ℝ) :=
      smoothCoreS3_le_cutoff hn hL (by
        intro X hX hXL
        exact hmoment X hX (by simpa [L] using hXL))
    _ ≤ 2 * ((n : ℝ) / t) + 4 * ((n : ℝ) / t) := add_le_add hsmall hlarge
    _ = 6 * ((n : ℝ) / Real.log (n : ℝ)) := by simp [t]; ring

/-- The complete reduced `S₃` estimate in the asymptotic form consumed by
the upper-bound assembly. -/
theorem smoothCoreS3_isBigO :
    smoothCoreS3 =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound 6
  have hlogPos := (Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_gt_atTop 0
  filter_upwards [eventually_smoothCoreS3_le, hlogPos] with n hn hlog
  rw [Real.norm_of_nonneg (smoothCoreS3_nonneg n)]
  have hscale : 0 ≤ (n : ℝ) / Real.log (n : ℝ) :=
    div_nonneg (by positivity) (by simpa using hlog.le)
  rw [Real.norm_of_nonneg hscale]
  exact hn

end Erdos888

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/SquarefreeBlocks.lean` -/

/-!
# The squarefree dyadic-block cover for Erdős problem 888

This file turns the arithmetic two-largest-prime decomposition into the
finite coloured graphs to which `ColoredGraph.sum_edgeCount_le` applies.
All choices below are canonical only in the harmless `Classical.choose`
sense; `TwoLargestPrimeDecomposition.unique` proves that the coordinates do
not depend on the witness chosen.
-/

namespace Erdos888

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The hypotheses under which an integer has two distinguished largest
prime factors. -/
def HasTwoPrimeFactors (a : ℕ) : Prop :=
  0 < a ∧ Squarefree a ∧ 2 ≤ a.primeFactors.card

/-- The core and the two endpoint primes attached to a nonexceptional
squarefree integer. -/
@[ext] structure BlockCoordinates where
  core : ℕ
  left : ℕ
  right : ℕ
deriving DecidableEq

private theorem exists_blockCoordinates {a : ℕ} (ha : HasTwoPrimeFactors a) :
    ∃ z : BlockCoordinates,
      TwoLargestPrimeDecomposition a z.core z.left z.right := by
  obtain ⟨c, p, q, h⟩ :=
    exists_twoLargestPrimeDecomposition ha.1 ha.2.1 ha.2.2
  exact ⟨⟨c, p, q⟩, h⟩

/-- Chosen two-largest-prime coordinates.  The default branch is never used
for a member of the rich part of a squarefree admissible set. -/
noncomputable def blockCoordinates (a : ℕ) : BlockCoordinates :=
  if ha : HasTwoPrimeFactors a then Classical.choose (exists_blockCoordinates ha)
  else ⟨1, 2, 3⟩

theorem blockCoordinates_spec {a : ℕ} (ha : HasTwoPrimeFactors a) :
    TwoLargestPrimeDecomposition a (blockCoordinates a).core
      (blockCoordinates a).left (blockCoordinates a).right := by
  rw [blockCoordinates, dif_pos ha]
  exact Classical.choose_spec (exists_blockCoordinates ha)

theorem blockCoordinates_value {a : ℕ} (ha : HasTwoPrimeFactors a) :
    a = (blockCoordinates a).core * (blockCoordinates a).left *
      (blockCoordinates a).right :=
  (blockCoordinates_spec ha).1

theorem blockCoordinates_injective {a b : ℕ}
    (ha : HasTwoPrimeFactors a) (hb : HasTwoPrimeFactors b)
    (h : blockCoordinates a = blockCoordinates b) : a = b := by
  rw [blockCoordinates_value ha, blockCoordinates_value hb, h]

/-- Elements with at most one prime factor (within a positive squarefree
set these are exactly `1` and the primes). -/
def exceptionalPart (A : Finset ℕ) : Finset ℕ :=
  A.filter fun a ↦ a.primeFactors.card < 2

/-- The part represented by a core and two largest primes. -/
def richPart (A : Finset ℕ) : Finset ℕ :=
  A.filter HasTwoPrimeFactors

@[simp] theorem mem_exceptionalPart {A : Finset ℕ} {a : ℕ} :
    a ∈ exceptionalPart A ↔ a ∈ A ∧ a.primeFactors.card < 2 := by
  simp [exceptionalPart]

@[simp] theorem mem_richPart {A : Finset ℕ} {a : ℕ} :
    a ∈ richPart A ↔ a ∈ A ∧ HasTwoPrimeFactors a := by
  simp [richPart]

/-- In a positive squarefree set the exceptional and rich parts partition
the set exactly. -/
theorem card_exceptionalPart_add_card_richPart {A : Finset ℕ}
    (hpos : ∀ a ∈ A, 0 < a) (hsf : ∀ a ∈ A, Squarefree a) :
    (exceptionalPart A).card + (richPart A).card = A.card := by
  classical
  let E := exceptionalPart A
  let R := richPart A
  have hdisj : Disjoint E R := by
    rw [Finset.disjoint_left]
    intro a haE haR
    have he := (mem_exceptionalPart.1 (by simpa [E] using haE)).2
    have hr := (mem_richPart.1 (by simpa [R] using haR)).2.2.2
    omega
  have hunion : E ∪ R = A := by
    ext a
    constructor
    · intro ha
      rcases Finset.mem_union.1 ha with haE | haR
      · exact (mem_exceptionalPart.1 (by simpa [E] using haE)).1
      · exact (mem_richPart.1 (by simpa [R] using haR)).1
    · intro ha
      by_cases hc : a.primeFactors.card < 2
      · exact Finset.mem_union_left R
          (by simpa [E] using (mem_exceptionalPart.2 ⟨ha, hc⟩))
      · have hc' : 2 ≤ a.primeFactors.card := by omega
        exact Finset.mem_union_right E (by
          simpa [R] using (mem_richPart.2
            ⟨ha, hpos a ha, hsf a ha, hc'⟩))
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- The two dyadic indices of a represented element. -/
def blockIndex (a : ℕ) : ℕ × ℕ :=
  (dyadicIndex (blockCoordinates a).left,
    dyadicIndex (blockCoordinates a).right)

/-- The nonexceptional elements in one dyadic block. -/
def squarefreeBlock (A : Finset ℕ) (i j : ℕ) : Finset ℕ :=
  (richPart A).filter fun a ↦ blockIndex a = (i, j)

/-- The finite set of cores actually occurring in a block. -/
def squarefreeBlockCoreSet (A : Finset ℕ) (i j : ℕ) : Finset ℕ :=
  (squarefreeBlock A i j).image fun a ↦ (blockCoordinates a).core

@[simp] theorem mem_squarefreeBlock {A : Finset ℕ} {i j a : ℕ} :
    a ∈ squarefreeBlock A i j ↔
      a ∈ A ∧ HasTwoPrimeFactors a ∧ blockIndex a = (i, j) := by
  simp [squarefreeBlock, and_assoc]

theorem blockCoordinates_left_mem {a : ℕ} (ha : HasTwoPrimeFactors a) :
    (blockCoordinates a).left ∈
      dyadicPrimeBlock (dyadicIndex (blockCoordinates a).left) :=
  prime_mem_dyadicPrimeBlock (blockCoordinates_spec ha).2.1

theorem blockCoordinates_right_mem {a : ℕ} (ha : HasTwoPrimeFactors a) :
    (blockCoordinates a).right ∈
      dyadicPrimeBlock (dyadicIndex (blockCoordinates a).right) :=
  prime_mem_dyadicPrimeBlock (blockCoordinates_spec ha).2.2.1

/-- The left block index never exceeds the right block index. -/
theorem blockIndex_fst_le_snd {a : ℕ} (ha : HasTwoPrimeFactors a) :
    (blockIndex a).1 ≤ (blockIndex a).2 := by
  have hp := blockCoordinates_left_mem ha
  have hq := blockCoordinates_right_mem ha
  by_contra h
  have hpow : 2 ^ ((blockIndex a).2 + 1) ≤ 2 ^ (blockIndex a).1 :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpq := (blockCoordinates_spec ha).2.2.2.1
  have hp_low := lower_lt_of_mem_dyadicPrimeBlock hp
  have hq_up := le_upper_of_mem_dyadicPrimeBlock hq
  simp only [blockIndex] at hpow hp_low hq_up
  omega

/-- The chosen coordinates really form an arithmetic core edge. -/
theorem blockCoordinates_coreGraph {A : Finset ℕ} {a : ℕ}
    (haA : a ∈ A) (ha : HasTwoPrimeFactors a) :
    CoreGraph A (blockCoordinates a).core (blockCoordinates a).left
      (blockCoordinates a).right := by
  let z := blockCoordinates a
  have hz := blockCoordinates_spec ha
  have hcore_ne : z.core ≠ 0 := by
    intro hc
    change (blockCoordinates a).core = 0 at hc
    have haz : a = 0 := by simpa [hc] using hz.1
    exact (Nat.ne_of_gt ha.1) haz
  have hleft : PrimeAboveCore z.core z.left := by
    refine ⟨hz.2.1, ?_⟩
    intro r hrp hrd
    apply hz.2.2.2.2.2 r
    exact Nat.mem_primeFactors.mpr ⟨hrp, hrd, hcore_ne⟩
  have hright : PrimeAboveCore z.core z.right := by
    refine ⟨hz.2.2.1, ?_⟩
    intro r hrp hrd
    exact (hleft.2 r hrp hrd).trans hz.2.2.2.1
  exact {
    core_pos := Nat.pos_of_ne_zero hcore_ne
    left_above := hleft
    right_above := hright
    endpoint_ne := ne_of_lt hz.2.2.2.1
    mem := by rw [← hz.1]; exact haA }

/-- The graph on two dyadic prime blocks, with the core as colour. -/
noncomputable def blockCoreGraph (A : Finset ℕ) (i j : ℕ) :
    squarefreeBlockCoreSet A i j → dyadicPrimeBlock i → dyadicPrimeBlock j → Prop :=
  fun c p q ↦ CoreGraph A c.1 p.1 q.1

/-- Admissibility prevents a rectangle from appearing in two distinct
core colours. -/
theorem blockCoreGraph_noRepeatedRectangle {A : Finset ℕ} {n i j : ℕ}
    (hA : RequiredCondition A n) :
    ColoredGraph.NoRepeatedRectangle (blockCoreGraph A i j) := by
  intro c d hcd p q r s hc hd
  apply hcd
  apply Subtype.ext
  apply coreGraph_no_double_rectangle hA
  · exact {
      left_ne := fun hpq ↦ hc.1 (Subtype.ext hpq)
      right_ne := fun hrs ↦ hc.2.1 (Subtype.ext hrs)
      nw := hc.2.2.1
      ne := hc.2.2.2.2.1
      sw := hc.2.2.2.1
      se := hc.2.2.2.2.2 }
  · exact {
      left_ne := fun hpq ↦ hd.1 (Subtype.ext hpq)
      right_ne := fun hrs ↦ hd.2.1 (Subtype.ext hrs)
      nw := hd.2.2.1
      ne := hd.2.2.2.2.1
      sw := hd.2.2.2.1
      se := hd.2.2.2.2.2 }

/-- Edges of a finite bipartite graph, with the right coordinate placed
first to match the summation order in `ColoredGraph.edgeCount`. -/
def FiniteGraphEdge {L R : Type*} (G : L → R → Prop) :=
  {e : R × L // G e.2 e.1}

noncomputable instance {L R : Type*} [Fintype L] [Fintype R]
    (G : L → R → Prop) : Fintype (FiniteGraphEdge G) := by
  classical
  exact Subtype.fintype _

theorem edgeCount_eq_card_finiteGraphEdge {L R : Type*}
    [Fintype L] [Fintype R] (G : L → R → Prop) :
    ColoredGraph.edgeCount G = (Fintype.card (FiniteGraphEdge G) : ℝ) := by
  classical
  let s : Finset (R × L) :=
    ((Finset.univ : Finset R).product Finset.univ).filter
      (fun e ↦ G e.2 e.1)
  let e : FiniteGraphEdge G ≃ s := {
    toFun := fun z ↦ ⟨z.1, by simp [s, z.2]⟩
    invFun := fun z ↦ ⟨z.1, by simpa [s] using z.2⟩
    left_inv := fun z ↦ by cases z; rfl
    right_inv := fun z ↦ by cases z; rfl }
  have hcard : Fintype.card (FiniteGraphEdge G) = s.card := by
    simpa using Fintype.card_congr e
  rw [hcard]
  calc
    ColoredGraph.edgeCount G =
        ∑ z ∈ (Finset.univ : Finset R).product (Finset.univ : Finset L),
          if G z.2 z.1 then (1 : ℝ) else 0 := by
      simpa [ColoredGraph.edgeCount, ColoredGraph.edgeIndicator] using
        (Finset.sum_product (Finset.univ : Finset R) (Finset.univ : Finset L)
          (fun z : R × L ↦ if G z.2 z.1 then (1 : ℝ) else 0)).symm
    _ = (s.card : ℝ) := by simpa [s] using
      (Finset.sum_boole (R := ℝ) (fun z : R × L ↦ G z.2 z.1)
        ((Finset.univ : Finset R).product (Finset.univ : Finset L)))

/-- The finite type of all edges in the core-coloured graph of a block. -/
def BlockGraphEdge (A : Finset ℕ) (i j : ℕ) :=
  {e : squarefreeBlockCoreSet A i j ×
      (dyadicPrimeBlock i × dyadicPrimeBlock j) //
    blockCoreGraph A i j e.1 e.2.1 e.2.2}

noncomputable instance (A : Finset ℕ) (i j : ℕ) :
    Fintype (BlockGraphEdge A i j) := by
  classical
  exact Subtype.fintype _

/-- Splitting a coloured edge into its colour and its underlying graph
edge. -/
noncomputable def blockGraphEdgeEquivSigma (A : Finset ℕ) (i j : ℕ) :
    BlockGraphEdge A i j ≃
      Σ c : squarefreeBlockCoreSet A i j, FiniteGraphEdge (blockCoreGraph A i j c) where
  toFun e := ⟨e.1.1, ⟨(e.1.2.2, e.1.2.1), e.2⟩⟩
  invFun e := ⟨(e.1, (e.2.1.2, e.2.1.1)), e.2.2⟩
  left_inv e := by cases e with | mk e he => cases e; rfl
  right_inv e := by cases e with | mk c e => cases e with | mk e he => cases e; rfl

/-- A member of a block, sent to its core-coloured graph edge. -/
noncomputable def blockToGraphEdge (A : Finset ℕ) (i j : ℕ)
    (a : squarefreeBlock A i j) : BlockGraphEdge A i j := by
  have ha := (mem_squarefreeBlock.1 a.property).2.1
  have hidx := (mem_squarefreeBlock.1 a.property).2.2
  let z := blockCoordinates a.1
  have hc : z.core ∈ squarefreeBlockCoreSet A i j := by
    refine Finset.mem_image.2 ⟨a.1, a.property, ?_⟩
    rfl
  have hpidx : dyadicIndex z.left = i := by
    simpa [blockIndex, z] using congrArg Prod.fst hidx
  have hqidx : dyadicIndex z.right = j := by
    simpa [blockIndex, z] using congrArg Prod.snd hidx
  have hp : z.left ∈ dyadicPrimeBlock i := by
    rw [← hpidx]
    exact blockCoordinates_left_mem ha
  have hq : z.right ∈ dyadicPrimeBlock j := by
    rw [← hqidx]
    exact blockCoordinates_right_mem ha
  exact ⟨⟨⟨z.core, hc⟩, ⟨⟨z.left, hp⟩, ⟨z.right, hq⟩⟩⟩,
    blockCoordinates_coreGraph (mem_squarefreeBlock.1 a.property).1 ha⟩

/-- The block-to-edge map is injective; uniqueness of the two-largest-prime
decomposition is the key point. -/
theorem blockToGraphEdge_injective (A : Finset ℕ) (i j : ℕ) :
    Function.Injective (blockToGraphEdge A i j) := by
  intro a b hab
  apply Subtype.ext
  have ha := (mem_squarefreeBlock.1 a.property).2.1
  have hb := (mem_squarefreeBlock.1 b.property).2.1
  apply blockCoordinates_injective ha hb
  apply BlockCoordinates.ext
  · exact congrArg (fun e : BlockGraphEdge A i j ↦ e.1.1.1) hab
  · exact congrArg (fun e : BlockGraphEdge A i j ↦ e.1.2.1.1) hab
  · exact congrArg (fun e : BlockGraphEdge A i j ↦ e.1.2.2.1) hab

/-- The cardinality of the edge subtype is the analytic `edgeCount`, summed
over all cores. -/
theorem card_blockGraphEdge_eq_sum_edgeCount (A : Finset ℕ) (i j : ℕ) :
    (Fintype.card (BlockGraphEdge A i j) : ℝ) =
      ∑ c : squarefreeBlockCoreSet A i j,
        ColoredGraph.edgeCount (blockCoreGraph A i j c) := by
  classical
  rw [Fintype.card_congr (blockGraphEdgeEquivSigma A i j),
    Fintype.card_sigma]
  push_cast
  apply Finset.sum_congr rfl
  intro c hc
  rw [edgeCount_eq_card_finiteGraphEdge]

/-- Every represented element supplies a distinct edge.  We deliberately
allow the graph to contain additional arithmetic edges; monotonicity is all
that the upper bound needs. -/
theorem card_squarefreeBlock_le_sum_edgeCount (A : Finset ℕ) (i j : ℕ) :
    ((squarefreeBlock A i j).card : ℝ) ≤
      ∑ c : squarefreeBlockCoreSet A i j,
        ColoredGraph.edgeCount (blockCoreGraph A i j c) := by
  rw [← card_blockGraphEdge_eq_sum_edgeCount]
  have h := Fintype.card_le_of_injective
    (f := blockToGraphEdge A i j) (blockToGraphEdge_injective A i j)
  have h' : (squarefreeBlock A i j).card ≤
      Fintype.card (BlockGraphEdge A i j) := by simpa using h
  exact_mod_cast h'

/-- The radical form of `T^(3/4)`, kept separate from the upper-bound
assembly to avoid real powers in finite estimates. -/
noncomputable def blockThreeQuarterRoot (x : ℝ) : ℝ :=
  Real.sqrt (x * Real.sqrt x)

private theorem coloredKST_block_radical_eq {T M N : ℝ}
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    Real.sqrt (M * N) * Real.sqrt (T * Real.sqrt (T * M ^ 2 * N ^ 2)) =
      blockThreeQuarterRoot T * (M * N) := by
  have hMN : 0 ≤ M * N := mul_nonneg hM hN
  have hinner : Real.sqrt (T * M ^ 2 * N ^ 2) =
      Real.sqrt T * (M * N) := by
    rw [show T * M ^ 2 * N ^ 2 = T * (M * N) ^ 2 by ring]
    rw [Real.sqrt_mul hT, Real.sqrt_sq hMN]
  have hleft : 0 ≤ Real.sqrt (M * N) *
      Real.sqrt (T * Real.sqrt (T * M ^ 2 * N ^ 2)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hright : 0 ≤ blockThreeQuarterRoot T * (M * N) :=
    mul_nonneg (Real.sqrt_nonneg _) hMN
  apply (sq_eq_sq₀ hleft hright).mp
  rw [mul_pow, Real.sq_sqrt hMN]
  rw [Real.sq_sqrt (mul_nonneg hT (Real.sqrt_nonneg _))]
  rw [blockThreeQuarterRoot, mul_pow,
    Real.sq_sqrt (mul_nonneg hT (Real.sqrt_nonneg T)), hinner]
  ring

/-- The explicit three terms furnished by coloured KST for one block. -/
noncomputable def squarefreeBlockBound (A : Finset ℕ) (i j : ℕ) : ℝ :=
  let T := (squarefreeBlockCoreSet A i j).card
  let M := (dyadicPrimeBlock i).card
  let N := (dyadicPrimeBlock j).card
  2 * (T : ℝ) * N +
    2 * (T : ℝ) * M * Real.sqrt (N : ℝ) +
    2 * blockThreeQuarterRoot (T : ℝ) * M * N

/-- Coloured KST, specialized to a single arithmetic block and written as
`T N + T M sqrt N + T^(3/4) M N` with explicit constant two. -/
theorem sum_blockCoreGraph_edgeCount_le {A : Finset ℕ} {n i j : ℕ}
    (hA : RequiredCondition A n) :
    (∑ c : squarefreeBlockCoreSet A i j,
        ColoredGraph.edgeCount (blockCoreGraph A i j c)) ≤
      squarefreeBlockBound A i j := by
  calc
    (∑ c : squarefreeBlockCoreSet A i j,
        ColoredGraph.edgeCount (blockCoreGraph A i j c)) ≤
        2 * ((squarefreeBlockCoreSet A i j).card : ℝ) * (dyadicPrimeBlock j).card +
          2 * ((squarefreeBlockCoreSet A i j).card : ℝ) *
            (dyadicPrimeBlock i).card *
              Real.sqrt ((dyadicPrimeBlock j).card : ℝ) +
          2 * Real.sqrt (((dyadicPrimeBlock i).card : ℝ) *
              (dyadicPrimeBlock j).card) *
            Real.sqrt (((squarefreeBlockCoreSet A i j).card : ℝ) *
              Real.sqrt (((squarefreeBlockCoreSet A i j).card : ℝ) *
                ((dyadicPrimeBlock i).card : ℝ) ^ 2 *
                ((dyadicPrimeBlock j).card : ℝ) ^ 2)) :=
      by simpa only [Fintype.card_coe] using
        (ColoredGraph.sum_edgeCount_le (blockCoreGraph A i j)
          (blockCoreGraph_noRepeatedRectangle hA))
    _ = squarefreeBlockBound A i j := by
      have hrad := coloredKST_block_radical_eq
        (Nat.cast_nonneg (squarefreeBlockCoreSet A i j).card)
        (Nat.cast_nonneg (dyadicPrimeBlock i).card)
        (Nat.cast_nonneg (dyadicPrimeBlock j).card)
      rw [show 2 * Real.sqrt (((dyadicPrimeBlock i).card : ℝ) *
              (dyadicPrimeBlock j).card) *
            Real.sqrt (((squarefreeBlockCoreSet A i j).card : ℝ) *
              Real.sqrt (((squarefreeBlockCoreSet A i j).card : ℝ) *
                ((dyadicPrimeBlock i).card : ℝ) ^ 2 *
                ((dyadicPrimeBlock j).card : ℝ) ^ 2)) =
          2 * (Real.sqrt (((dyadicPrimeBlock i).card : ℝ) *
              (dyadicPrimeBlock j).card) *
            Real.sqrt (((squarefreeBlockCoreSet A i j).card : ℝ) *
              Real.sqrt (((squarefreeBlockCoreSet A i j).card : ℝ) *
                ((dyadicPrimeBlock i).card : ℝ) ^ 2 *
                ((dyadicPrimeBlock j).card : ℝ) ^ 2))) by ring,
        hrad]
      simp only [squarefreeBlockBound]
      ring

/-- The resulting blockwise cardinality estimate. -/
theorem card_squarefreeBlock_le_bound {A : Finset ℕ} {n i j : ℕ}
    (hA : RequiredCondition A n) :
    ((squarefreeBlock A i j).card : ℝ) ≤ squarefreeBlockBound A i j :=
  (card_squarefreeBlock_le_sum_edgeCount A i j).trans
    (sum_blockCoreGraph_edgeCount_le hA)

/-- The finite set of dyadic index pairs actually occupied by represented
elements. -/
def occupiedBlockIndices (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  (richPart A).image blockIndex

@[simp] theorem mem_occupiedBlockIndices {A : Finset ℕ} {ij : ℕ × ℕ} :
    ij ∈ occupiedBlockIndices A ↔ ∃ a ∈ richPart A, blockIndex a = ij := by
  simp [occupiedBlockIndices]

/-- Exact partition of the rich part into its occupied dyadic blocks. -/
theorem sum_card_squarefreeBlock (A : Finset ℕ) :
    ∑ ij ∈ occupiedBlockIndices A,
      (squarefreeBlock A ij.1 ij.2).card = (richPart A).card := by
  classical
  have hmap : ∀ a ∈ richPart A, blockIndex a ∈ occupiedBlockIndices A := by
    intro a ha
    exact Finset.mem_image.2 ⟨a, ha, rfl⟩
  simpa [squarefreeBlock] using
    (Finset.sum_fiberwise_of_maps_to hmap (fun _a ↦ (1 : ℕ)))

/-- Every occupied block has ordered indices. -/
theorem occupiedBlockIndices_fst_le_snd {A : Finset ℕ} {ij : ℕ × ℕ}
    (hij : ij ∈ occupiedBlockIndices A) : ij.1 ≤ ij.2 := by
  obtain ⟨a, ha, rfl⟩ := mem_occupiedBlockIndices.1 hij
  exact blockIndex_fst_le_snd (mem_richPart.1 ha).2

theorem mem_squarefreeBlockCoreSet {A : Finset ℕ} {i j c : ℕ} :
    c ∈ squarefreeBlockCoreSet A i j ↔
      ∃ a ∈ squarefreeBlock A i j, (blockCoordinates a).core = c := by
  simp [squarefreeBlockCoreSet]

/-- Arithmetic data carried by every core which occurs in a block. -/
theorem squarefreeBlockCoreSet_spec {A : Finset ℕ} {n i j c : ℕ}
    (hA : RequiredCondition A n) (hc : c ∈ squarefreeBlockCoreSet A i j) :
    0 < c ∧ Squarefree c ∧ c * 2 ^ i * 2 ^ j ≤ n ∧
      ∀ r ∈ c.primeFactors, r < 2 ^ (i + 1) := by
  obtain ⟨a, haBlock, hca⟩ := mem_squarefreeBlockCoreSet.1 hc
  have haData := (mem_squarefreeBlock.1 haBlock).2.1
  have hidx := (mem_squarefreeBlock.1 haBlock).2.2
  have hz := blockCoordinates_spec haData
  have hgraph := blockCoordinates_coreGraph
    (mem_squarefreeBlock.1 haBlock).1 haData
  have hpidx : dyadicIndex (blockCoordinates a).left = i := by
    simpa [blockIndex] using congrArg Prod.fst hidx
  have hqidx : dyadicIndex (blockCoordinates a).right = j := by
    simpa [blockIndex] using congrArg Prod.snd hidx
  have hp := blockCoordinates_left_mem haData
  have hq := blockCoordinates_right_mem haData
  rw [hpidx] at hp
  rw [hqidx] at hq
  have ha_le : a ≤ n := (Finset.mem_Ioc.1
    (hA.1 (mem_squarefreeBlock.1 haBlock).1)).2
  subst c
  refine ⟨hgraph.core_pos, hz.2.2.2.2.1, ?_, ?_⟩
  · calc
      (blockCoordinates a).core * 2 ^ i * 2 ^ j ≤
          (blockCoordinates a).core * (blockCoordinates a).left *
            (blockCoordinates a).right := by
        gcongr
        · exact (lower_lt_of_mem_dyadicPrimeBlock hp).le
        · exact (lower_lt_of_mem_dyadicPrimeBlock hq).le
      _ = a := hz.1.symm
      _ ≤ n := ha_le
  · intro r hr
    exact (hz.2.2.2.2.2 r hr).trans_le
      (le_upper_of_mem_dyadicPrimeBlock hp)

/-- The unconditional finite squarefree cover over the actually occupied
dyadic blocks.  Its summand is exactly the three-term coloured-KST bound. -/
theorem card_le_exceptional_add_sum_squarefreeBlockBound
    {A : Finset ℕ} {n : ℕ} (hA : RequiredCondition A n)
    (hsf : ∀ a ∈ A, Squarefree a) :
    (A.card : ℝ) ≤ (exceptionalPart A).card +
      ∑ ij ∈ occupiedBlockIndices A,
        squarefreeBlockBound A ij.1 ij.2 := by
  have hpos : ∀ a ∈ A, 0 < a := by
    intro a ha
    exact (Finset.mem_Ioc.1 (hA.1 ha)).1
  have hpart := card_exceptionalPart_add_card_richPart hpos hsf
  have hfiber := sum_card_squarefreeBlock A
  calc
    (A.card : ℝ) =
        (exceptionalPart A).card + (richPart A).card := by
      exact_mod_cast hpart.symm
    _ = (exceptionalPart A).card +
        ∑ ij ∈ occupiedBlockIndices A,
          ((squarefreeBlock A ij.1 ij.2).card : ℝ) := by
      rw [← Nat.cast_sum, hfiber]
    _ ≤ (exceptionalPart A).card +
        ∑ ij ∈ occupiedBlockIndices A,
          squarefreeBlockBound A ij.1 ij.2 := by
      gcongr with ij hij
      exact card_squarefreeBlock_le_bound hA

/-- A positive squarefree integer with fewer than two prime factors is
either `1` or prime. -/
theorem eq_one_or_prime_of_squarefree_card_primeFactors_lt_two {a : ℕ}
    (ha : 0 < a) (hsf : Squarefree a) (hcard : a.primeFactors.card < 2) :
    a = 1 ∨ a.Prime := by
  have hc : a.primeFactors.card = 0 ∨ a.primeFactors.card = 1 := by omega
  rcases hc with hc | hc
  · left
    have hempty : a.primeFactors = ∅ := Finset.card_eq_zero.mp hc
    have hp := Nat.prod_primeFactors_of_squarefree hsf
    simpa [hempty] using hp.symm
  · right
    exact Nat.squarefree_and_prime_pow_iff_prime.mp
      ⟨hsf, isPrimePow_iff_card_primeFactors_eq_one.mpr hc⟩

/-- The exceptional set consists of `1` and primes, and hence costs at most
`1+π(n)`. -/
theorem exceptionalPart_card_le_one_add_primeCounting
    {A : Finset ℕ} {n : ℕ} (hA : RequiredCondition A n)
    (hsf : ∀ a ∈ A, Squarefree a) :
    (exceptionalPart A).card ≤ 1 + Nat.primeCounting n := by
  have hsub : exceptionalPart A ⊆ insert 1 n.primesLE := by
    intro a ha
    have hm := mem_exceptionalPart.1 ha
    have hIoc := Finset.mem_Ioc.1 (hA.1 hm.1)
    rcases eq_one_or_prime_of_squarefree_card_primeFactors_lt_two
        hIoc.1 (hsf a hm.1) hm.2 with rfl | hp
    · simp
    · simp [Nat.mem_primesLE, hp, hIoc.2]
  calc
    (exceptionalPart A).card ≤ (insert 1 n.primesLE).card :=
      Finset.card_le_card hsub
    _ ≤ 1 + n.primesLE.card := by
      simpa [Nat.add_comm] using Finset.card_insert_le 1 n.primesLE
    _ = 1 + Nat.primeCounting n := by rw [Nat.primesLE_card_eq_primeCounting]

/-- The right endpoint of every occupied block is at most `n`, hence its
dyadic index is at most `log₂ n`. -/
theorem occupiedBlockIndices_snd_le_log {A : Finset ℕ} {n : ℕ}
    (hA : RequiredCondition A n) {ij : ℕ × ℕ}
    (hij : ij ∈ occupiedBlockIndices A) : ij.2 ≤ Nat.log 2 n := by
  obtain ⟨a, haRich, hindex⟩ := mem_occupiedBlockIndices.1 hij
  have haA := (mem_richPart.1 haRich).1
  have haData := (mem_richPart.1 haRich).2
  let q := (blockCoordinates a).right
  have hqmem := blockCoordinates_right_mem haData
  have hqidx : dyadicIndex q = ij.2 := by
    simpa [blockIndex, q] using congrArg Prod.snd hindex
  rw [hqidx] at hqmem
  have hq_dvd : q ∣ a := by
    refine ⟨(blockCoordinates a).core * (blockCoordinates a).left, ?_⟩
    calc
      a = (blockCoordinates a).core * (blockCoordinates a).left * q :=
        blockCoordinates_value haData
      _ = q * ((blockCoordinates a).core * (blockCoordinates a).left) := by
        ring
  have hq_le_a : q ≤ a := Nat.le_of_dvd haData.1 hq_dvd
  have ha_le_n : a ≤ n := (Finset.mem_Ioc.1 (hA.1 haA)).2
  have hn : n ≠ 0 := by
    have hqpos := (prime_of_mem_dyadicPrimeBlock hqmem).pos
    omega
  apply (Nat.le_log_iff_pow_le (by norm_num) hn).2
  exact (lower_lt_of_mem_dyadicPrimeBlock hqmem).le.trans
    (hq_le_a.trans ha_le_n)

/-- Both indices of an occupied pair lie in the explicit logarithmic range. -/
theorem occupiedBlockIndices_lt_log_add_one {A : Finset ℕ} {n : ℕ}
    (hA : RequiredCondition A n) {ij : ℕ × ℕ}
    (hij : ij ∈ occupiedBlockIndices A) :
    ij.1 < Nat.log 2 n + 1 ∧ ij.2 < Nat.log 2 n + 1 := by
  have hord := occupiedBlockIndices_fst_le_snd hij
  have hj := occupiedBlockIndices_snd_le_log hA hij
  omega

end

end Erdos888

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/CoreEstimate.lean` -/

section
/-!
# Erdős Problem 888: the one-dimensional and squarefree-core sums

This file isolates the analytic assembly in Lemmas 7.1 and 7.2 of the
mathematical proof.  The one-dimensional dyadic estimate is completely
explicit.  For the core estimate we define the exact `(largest prime, old
core)` double sum and prove the small/large-prime splitting lemma.  Its four
hypotheses are the interfaces supplied by the Euler-product and primorial
estimates: a small-prime fiber estimate, a large-prime fiber estimate, a
bounded initial series, and a reciprocal-square tail estimate.

Keeping those inputs as hypotheses makes this module independent of the
particular explicit constants chosen in `PrimeEstimates`.
-/

open _root_.Filter
namespace Erdos888
namespace CoreEstimate

noncomputable section

/-- The regularized logarithmic weight used in the dyadic proof. -/
abbrev logWeight (x : ℝ) : ℝ := lambda x

lemma logWeight_pos_of_one_le {x : ℝ} (hx : 1 ≤ x) : 0 < logWeight x := by
  exact lambda_pos hx

/-- The finite one-dimensional sum after writing a dyadic variable as
`X = 2^j · ρ`. -/
def dyadicXSum (A ρ : ℝ) (J : ℕ) : ℝ :=
  ∑ j ∈ Finset.range J,
    1 / (((2 : ℝ) ^ j * ρ) * logWeight (A / (2 : ℝ) ^ j))

/-- A general half-logarithm comparison.  If `q² ≤ A`, division by `q`
loses at most a factor two in the regularized logarithmic weight.  This is
also the denominator comparison used in both ranges of the core sum. -/
lemma logWeight_le_two_mul_div {A q : ℝ} (hq : 1 ≤ q) (hqA : q ^ 2 ≤ A) :
    logWeight A ≤ 2 * logWeight (A / q) := by
  have hqpos : 0 < q := zero_lt_one.trans_le hq
  have hApos : 0 < A := (sq_pos_of_pos hqpos).trans_le hqA
  have hratio : 1 ≤ A / q ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hqpos)]
    simpa using hqA
  have hlogratio : 0 ≤ Real.log (A / q ^ 2) := Real.log_nonneg hratio
  rw [Real.log_div hApos.ne' (sq_pos_of_pos hqpos).ne', Real.log_pow] at hlogratio
  norm_num at hlogratio
  change lambda A ≤ 2 * lambda (A / q)
  rw [lambda_eq_one_add_log hApos.ne',
    lambda_eq_one_add_log (div_pos hApos hqpos).ne',
    Real.log_div hApos.ne' hqpos.ne']
  linarith

/-- The large-prime denominator comparison in Lemma 7.2.  The size condition
`d r³ ≤ K n` gives `r/K ≤ n/(d r²)`, while `K² ≤ r` loses at most a
factor two in `lambda`. -/
lemma logWeight_nat_le_two_core_denominator
    {K r n d : ℕ} (hK : 1 ≤ K) (hr : K ^ 2 ≤ r) (hd : 1 ≤ d)
    (hsize : d * r ^ 3 ≤ K * n) :
    logWeight r ≤
      2 * logWeight ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2)) := by
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : 0 < K := by omega
  have hrposNat : 0 < r := (pow_pos hKpos 2).trans_le hr
  have hrR : (0 : ℝ) < r := by
    exact_mod_cast hrposNat
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hquot : (r : ℝ) / K ≤
      (n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < K)
      (mul_pos hdR (sq_pos_of_pos hrR))]
    have hsizeR : (d : ℝ) * (r : ℝ) ^ 3 ≤ (K : ℝ) * n := by
      exact_mod_cast hsize
    nlinarith
  calc
    logWeight r ≤ 2 * logWeight ((r : ℝ) / K) := by
      apply logWeight_le_two_mul_div hKR
      exact_mod_cast hr
    _ ≤ 2 * logWeight ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2)) := by
      gcongr
      exact lambda_mono (div_pos hrR (by positivity)) hquot

/-- Nonemptiness of a block gives enough room to compare the logarithmic
weight at `A / 2^j` with the one at `A`.

The hypothesis is the normalized form of `X ≤ n/(cX)`, namely
`(2^j)^2 ρ ≤ A`, where `A = n/(cρ)`. -/
lemma logWeight_le_two_mul_dyadic
    {A ρ : ℝ} {j : ℕ} (hρ : 1 ≤ ρ)
    (hroom : ((2 : ℝ) ^ j) ^ 2 * ρ ≤ A) :
    logWeight A ≤ 2 * logWeight (A / (2 : ℝ) ^ j) := by
  have hq1 : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  apply logWeight_le_two_mul_div hq1
  exact (le_mul_of_one_le_right (sq_nonneg _) hρ).trans hroom

/-- **Lemma 7.1 (one-dimensional `X`-sum), explicit form.**

The constant `4` is absolute.  The finite range can be any initial range of
dyadic exponents; `hroom` is precisely the normalized nonempty-block
condition. -/
theorem dyadicXSum_le
    {A ρ : ℝ} {J : ℕ} (hA : 1 ≤ A) (hρ : 1 ≤ ρ)
    (hroom : ∀ j < J, ((2 : ℝ) ^ j) ^ 2 * ρ ≤ A) :
    dyadicXSum A ρ J ≤ 4 / (ρ * logWeight A) := by
  have hρpos : 0 < ρ := zero_lt_one.trans_le hρ
  have hLApos : 0 < logWeight A := logWeight_pos_of_one_le hA
  unfold dyadicXSum
  calc
    (∑ j ∈ Finset.range J,
        1 / (((2 : ℝ) ^ j * ρ) * logWeight (A / (2 : ℝ) ^ j)))
        ≤ ∑ j ∈ Finset.range J,
          (2 / (ρ * logWeight A)) * (1 / 2 : ℝ) ^ j := by
      apply Finset.sum_le_sum
      intro j hj
      have hjJ : j < J := Finset.mem_range.mp hj
      have hq : 0 < (2 : ℝ) ^ j := pow_pos (by norm_num) _
      have hlogCompare := logWeight_le_two_mul_dyadic hρ (hroom j hjJ)
      have hAq1 : 1 ≤ A / (2 : ℝ) ^ j := by
        have hroomj := hroom j hjJ
        rw [le_div_iff₀ hq]
        have hq1 : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        simpa using (show (2 : ℝ) ^ j ≤ A from calc
          (2 : ℝ) ^ j ≤ ((2 : ℝ) ^ j) ^ 2 * ρ := by
            calc
              (2 : ℝ) ^ j ≤ ((2 : ℝ) ^ j) ^ 2 := by
                simpa [pow_two] using
                  (le_mul_of_one_le_right (le_of_lt hq) hq1)
              _ ≤ ((2 : ℝ) ^ j) ^ 2 * ρ := by
                exact le_mul_of_one_le_right (sq_nonneg _) hρ
          _ ≤ A := hroomj)
      have hLAqpos : 0 < logWeight (A / (2 : ℝ) ^ j) :=
        logWeight_pos_of_one_le hAq1
      have hinvLog : 1 / logWeight (A / (2 : ℝ) ^ j) ≤
          2 / logWeight A := by
        rw [div_le_div_iff₀ hLAqpos hLApos]
        simpa using hlogCompare
      have hinvLog' : (logWeight (A / (2 : ℝ) ^ j))⁻¹ ≤
          2 * (logWeight A)⁻¹ := by
        simpa only [one_div, div_eq_mul_inv, one_mul] using hinvLog
      have hpowInv : (((2 : ℝ) ^ j) * ρ)⁻¹ =
          ρ⁻¹ * (1 / 2 : ℝ) ^ j := by
        rw [mul_inv_rev, one_div, inv_pow]
      calc
        1 / (((2 : ℝ) ^ j * ρ) * logWeight (A / (2 : ℝ) ^ j)) =
            (ρ⁻¹ * (1 / 2 : ℝ) ^ j) *
              (logWeight (A / (2 : ℝ) ^ j))⁻¹ := by
              rw [one_div, mul_inv_rev, hpowInv]
              ring
        _
            ≤ ρ⁻¹ * (1 / 2 : ℝ) ^ j *
                (2 * (logWeight A)⁻¹) := by
              simpa [one_div] using
                (mul_le_mul_of_nonneg_left hinvLog' (by positivity :
                  0 ≤ ρ⁻¹ * (1 / 2 : ℝ) ^ j))
        _ = (2 * (ρ * logWeight A)⁻¹) * (1 / 2 : ℝ) ^ j := by
              rw [mul_inv_rev]
              ring
    _ ≤ (2 / (ρ * logWeight A)) * 2 := by
      rw [← Finset.mul_sum]
      gcongr
      have hg := geom_sum_Ico_le_of_lt_one (K := ℝ) (m := 0) (n := J)
        (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      norm_num at hg ⊢
      simpa [one_div, inv_pow] using hg
    _ = 4 / (ρ * logWeight A) := by ring

/-! ## The squarefree-core pair sum -/

/-- The reciprocal mass of squarefree `r`-smooth old cores in the exact
range arising after extracting the largest prime `r`.

The upper endpoint `K*n/r^3` is the integer form of `d r^3 ≤ K n`.
The denominator is the one in equation (7.7) of the mathematical proof. -/
def smoothCoreFiber (K n r : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 (K * n / r ^ 3),
    if Squarefree d ∧ ∀ p ∈ d.primeFactors, p < r then
      1 / ((d : ℝ) * logWeight ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2)))
    else 0

/-- The nontrivial (`c > 1`) part of the squarefree-core majorant, reindexed
as `c = d*r`, where `r` is the largest prime factor. -/
def squarefreeCorePairSum (K n : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 2 (K * n),
    if r.Prime then (1 / (r : ℝ) ^ 2) * smoothCoreFiber K n r else 0

/-- A convenient abbreviation for the positive series occurring in the
small-prime range. -/
def coreSeriesTerm (r : ℕ) : ℝ :=
  logWeight r / (r : ℝ) ^ 2

lemma coreSeriesTerm_nonneg (r : ℕ) : 0 ≤ coreSeriesTerm r := by
  by_cases hr : r = 0
  · simp [hr, coreSeriesTerm, lambda]
  · exact div_nonneg (lambda_pos (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr)).le
      (sq_nonneg _)

/-- The logarithmically weighted reciprocal-square series converges.  This
is the series budget used in the small-largest-prime range of Lemma 7.2. -/
theorem summable_coreSeriesTerm : Summable coreSeriesTerm := by
  have hcomp : ∀ r : ℕ, ‖coreSeriesTerm r‖ ≤
      1 / (r : ℝ) ^ 2 + 2 * (r : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro r
    by_cases hr0 : r = 0
    · subst r
      norm_num [coreSeriesTerm, lambda]
    · have hr : 0 < r := Nat.pos_of_ne_zero hr0
      have hrR : (0 : ℝ) < r := by exact_mod_cast hr
      have hlog := Real.log_natCast_le_rpow_div r
        (show (0 : ℝ) < 1 / 2 by norm_num)
      have hlam : logWeight r ≤ 1 + 2 * (r : ℝ) ^ (1 / 2 : ℝ) := by
        change lambda (r : ℝ) ≤ _
        rw [lambda_eq_one_add_log (by positivity)]
        norm_num at hlog ⊢
        linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (coreSeriesTerm_nonneg r)]
      calc
        coreSeriesTerm r ≤
            (1 + 2 * (r : ℝ) ^ (1 / 2 : ℝ)) / (r : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hlam (sq_nonneg _)
        _ = 1 / (r : ℝ) ^ 2 + 2 * (r : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [add_div, mul_div_assoc]
          congr 1
          rw [← Real.rpow_natCast]
          rw [← Real.rpow_sub hrR]
          norm_num
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun r ↦ norm_nonneg _) hcomp ?_
  exact (Real.summable_one_div_nat_pow.2 (by norm_num)).add
    ((Real.summable_nat_rpow.2 (by norm_num)).mul_left 2)

/-- A fixed uniform budget for every finite initial segment of the series in
the small-prime range. -/
theorem exists_uniform_coreSeries_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℕ,
      (∑ r ∈ Finset.Ico 2 R, coreSeriesTerm r) ≤ B := by
  refine ⟨∑' r : ℕ, coreSeriesTerm r,
    tsum_nonneg fun r ↦ coreSeriesTerm_nonneg r, ?_⟩
  intro R
  exact summable_coreSeriesTerm.sum_le_tsum (Finset.Ico 2 R)
    (fun r hr ↦ coreSeriesTerm_nonneg r)

/-- A single reciprocal square is bounded by the telescoping majorant
`1/(r-1) - 1/r`. -/
lemma reciprocalSquare_le_telescope {r : ℕ} (hr : 2 ≤ r) :
    1 / (r : ℝ) ^ 2 ≤ 1 / ((r - 1 : ℕ) : ℝ) - 1 / (r : ℝ) := by
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hrm : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  rw [hrm]
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have hrm0 : (r : ℝ) - 1 ≠ 0 := by linarith
  have heq : 1 / ((r : ℝ) - 1) - 1 / (r : ℝ) =
      1 / (((r : ℝ) - 1) * r) := by
    field_simp [hr0, hrm0]
    ring
  rw [heq]
  apply one_div_le_one_div_of_le
    (mul_pos (by linarith : (0 : ℝ) < r - 1) (by positivity : (0 : ℝ) < r))
  nlinarith

/-- The finite reciprocal-square tail has the explicit `2/R` bound. -/
theorem reciprocalSquare_Icc_le (R N : ℕ) (hR : 2 ≤ R) :
    (∑ r ∈ Finset.Icc R N, 1 / (r : ℝ) ^ 2) ≤ 2 / (R : ℝ) := by
  by_cases hRN : R ≤ N
  · have htel : (∑ r ∈ Finset.Icc R N,
        (1 / ((r - 1 : ℕ) : ℝ) - 1 / (r : ℝ))) =
        1 / ((R - 1 : ℕ) : ℝ) - 1 / (N : ℝ) := by
      induction N, hRN using Nat.le_induction with
      | base => simp
      | succ N hRN ih =>
          rw [Finset.sum_Icc_succ_top (by omega), ih]
          simp only [Nat.add_sub_cancel]
          ring
    calc
      (∑ r ∈ Finset.Icc R N, 1 / (r : ℝ) ^ 2) ≤
          ∑ r ∈ Finset.Icc R N,
            (1 / ((r - 1 : ℕ) : ℝ) - 1 / (r : ℝ)) := by
              apply Finset.sum_le_sum
              intro r hr
              exact reciprocalSquare_le_telescope
                (hR.trans (Finset.mem_Icc.mp hr).1)
      _ = 1 / ((R - 1 : ℕ) : ℝ) - 1 / (N : ℝ) := htel
      _ ≤ 1 / ((R - 1 : ℕ) : ℝ) := by
        have : 0 ≤ 1 / (N : ℝ) := by positivity
        linarith
      _ ≤ 2 / (R : ℝ) := by
        have hRR : (2 : ℝ) ≤ R := by exact_mod_cast hR
        have hRm : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ R), Nat.cast_one]
        rw [hRm]
        rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < R - 1)
          (by positivity : (0 : ℝ) < R)]
        nlinarith
  · have hempty : Finset.Icc R N = ∅ := Finset.Icc_eq_empty (by omega)
    simp [hempty, div_nonneg]

/-- **Lemma 7.2 (core sum), explicit split form.**

`R` is the cutoff (eventually a small constant times `log n`).  The two fiber
bounds are exactly what the primorial/Euler-product argument supplies.  The
last two hypotheses record, in finite explicit form, convergence of
`∑ logWeight(r)/r²` and the `O(1/R)` reciprocal-square tail. -/
theorem squarefreeCorePairSum_le
    {K n R : ℕ} {a b B D E : ℝ}
    (hR : 2 ≤ R)
    (hRN : R ≤ K * n)
    (hlog : logWeight n ≤ E * R)
    (hlogpos : 0 < logWeight n)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsmall : ∀ r ∈ Finset.Ico 2 R, r.Prime →
      (1 / (r : ℝ) ^ 2) * smoothCoreFiber K n r ≤
        a * coreSeriesTerm r / logWeight n)
    (hlarge : ∀ r ∈ Finset.Icc R (K * n), r.Prime →
      (1 / (r : ℝ) ^ 2) * smoothCoreFiber K n r ≤
        b / (r : ℝ) ^ 2)
    (hseries : (∑ r ∈ Finset.Ico 2 R, coreSeriesTerm r) ≤ B)
    (htail : (∑ r ∈ Finset.Icc R (K * n), 1 / (r : ℝ) ^ 2) ≤ D / R) :
    squarefreeCorePairSum K n ≤ (a * B + b * D * E) / logWeight n := by
  classical
  have hsplit : Finset.Icc 2 (K * n) =
      Finset.Ico 2 R ∪ Finset.Icc R (K * n) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
    omega
  rw [squarefreeCorePairSum, hsplit, Finset.sum_union]
  · calc
      (∑ r ∈ Finset.Ico 2 R,
          if r.Prime then (1 / (r : ℝ) ^ 2) * smoothCoreFiber K n r else 0) +
          (∑ r ∈ Finset.Icc R (K * n),
            if r.Prime then (1 / (r : ℝ) ^ 2) * smoothCoreFiber K n r else 0)
          ≤ (∑ r ∈ Finset.Ico 2 R,
              a * coreSeriesTerm r / logWeight n) +
            (∑ r ∈ Finset.Icc R (K * n), b / (r : ℝ) ^ 2) := by
        apply add_le_add
        · apply Finset.sum_le_sum
          intro r hr
          split_ifs with hp
          · exact hsmall r hr hp
          · have hr1 : (1 : ℝ) ≤ r := by
              exact_mod_cast (by
                have := (Finset.mem_Ico.mp hr).1
                omega : 1 ≤ r)
            have hlr : 0 < logWeight r := logWeight_pos_of_one_le hr1
            exact div_nonneg (mul_nonneg ha (by
              rw [coreSeriesTerm]
              exact div_nonneg hlr.le (sq_nonneg _))) hlogpos.le
        · apply Finset.sum_le_sum
          intro r hr
          split_ifs with hp
          · exact hlarge r hr hp
          · positivity
      _ = a * (∑ r ∈ Finset.Ico 2 R, coreSeriesTerm r) / logWeight n +
            b * (∑ r ∈ Finset.Icc R (K * n), 1 / (r : ℝ) ^ 2) := by
          simp only [div_eq_mul_inv]
          rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
          simp only [one_mul]
      _ ≤ a * B / logWeight n + b * (D / R) := by
          gcongr
      _ ≤ (a * B + b * D * E) / logWeight n := by
          have hRpos : (0 : ℝ) < R := by positivity
          have htailNonneg : 0 ≤ D / (R : ℝ) := by
            refine (Finset.sum_nonneg (fun r hr ↦ ?_)).trans htail
            positivity
          have hD : 0 ≤ D := by
            rcases div_nonneg_iff.mp htailNonneg with h | h
            · exact h.1
            · exfalso
              linarith [h.2]
          have hcut : D / (R : ℝ) ≤ D * E / logWeight n := by
            rw [div_le_div_iff₀ hRpos hlogpos]
            simpa [mul_assoc] using mul_le_mul_of_nonneg_left hlog hD
          rw [add_div]
          apply add_le_add le_rfl
          calc
            b * (D / (R : ℝ)) ≤ b * (D * E / logWeight n) :=
              mul_le_mul_of_nonneg_left hcut hb
            _ = b * D * E / logWeight n := by ring
  · exact Finset.disjoint_left.mpr fun r hrSmall hrLarge ↦ by
      have := (Finset.mem_Ico.mp hrSmall).2
      have := (Finset.mem_Icc.mp hrLarge).1
      omega

/-- Eventual wrapper for `squarefreeCorePairSum_le`.  This is the form used
when a fixed collection of constants has been obtained from prime estimates
and the cutoff `R n` has been chosen proportional to `log n`. -/
theorem eventually_squarefreeCorePairSum_le
    {K : ℕ} {R : ℕ → ℕ} {a b B D E : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hR : ∀ᶠ n : ℕ in atTop, 2 ≤ R n)
    (hRN : ∀ᶠ n : ℕ in atTop, R n ≤ K * n)
    (hlogpos : ∀ᶠ n : ℕ in atTop, 0 < logWeight n)
    (hlog : ∀ᶠ n : ℕ in atTop, logWeight n ≤ E * R n)
    (hsmall : ∀ᶠ n : ℕ in atTop, ∀ r ∈ Finset.Ico 2 (R n), r.Prime →
      (1 / (r : ℝ) ^ 2) * smoothCoreFiber K n r ≤
        a * coreSeriesTerm r / logWeight n)
    (hlarge : ∀ᶠ n : ℕ in atTop, ∀ r ∈ Finset.Icc (R n) (K * n), r.Prime →
      (1 / (r : ℝ) ^ 2) * smoothCoreFiber K n r ≤ b / (r : ℝ) ^ 2)
    (hseries : ∀ᶠ n : ℕ in atTop,
      (∑ r ∈ Finset.Ico 2 (R n), coreSeriesTerm r) ≤ B)
    (htail : ∀ᶠ n : ℕ in atTop,
      (∑ r ∈ Finset.Icc (R n) (K * n), 1 / (r : ℝ) ^ 2) ≤ D / R n) :
    ∀ᶠ n : ℕ in atTop,
      squarefreeCorePairSum K n ≤ (a * B + b * D * E) / logWeight n := by
  filter_upwards [hR, hRN, hlogpos, hlog, hsmall, hlarge, hseries, htail]
    with n hnR hnRN hnlogpos hnlog hnsmall hnlarge hnseries hntail
  exact squarefreeCorePairSum_le hnR hnRN hnlog hnlogpos ha hb
    hnsmall hnlarge hnseries hntail

end
end CoreEstimate
end Erdos888

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/CoreFibers.lean` -/

section
/-!
# Arithmetic estimates for the squarefree-core fibers

This file supplies the two genuinely arithmetic hypotheses of
`CoreEstimate.eventually_squarefreeCorePairSum_le`.  The cutoff is a small
constant multiple of `log n`.  Below it, the product of the eligible primes
forces every squarefree smooth core to be at most `n^(1/2)` on the logarithmic
CS.scale.  Above it, the constraint `d * r^3 ≤ K * n` gives the required
denominator comparison.  In both ranges, a finite Euler-product expansion
bounds the reciprocal mass of the old cores.
-/

open _root_.Filter _root_.Finset _root_.Real
namespace Erdos888
namespace CoreFibers

noncomputable section

/-- The positive rate which absorbs both the primorial and the factor `r²`. -/
def cutoffRate : ℝ := Real.log 4 + 2

lemma cutoffRate_pos : 0 < cutoffRate := by
  unfold cutoffRate
  have : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  linarith

/-- A sufficiently small constant multiple of `log n`. -/
def coreCutoff (n : ℕ) : ℕ :=
  ⌊Real.log (n : ℝ) / (2 * cutoffRate)⌋₊

/-- The set of old cores occurring in `smoothCoreFiber`. -/
def eligibleCores (K n r : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (K * n / r ^ 3)).filter fun d ↦
    Squarefree d ∧ ∀ p ∈ d.primeFactors, p < r

lemma smoothCoreFiber_eq_sum_eligible (K n r : ℕ) :
    CoreEstimate.smoothCoreFiber K n r =
      ∑ d ∈ eligibleCores K n r,
        1 / ((d : ℝ) * CoreEstimate.logWeight
          ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2))) := by
  classical
  rw [CoreEstimate.smoothCoreFiber, eligibleCores]
  simp only [Finset.sum_filter]

lemma eligibleCores_pos {K n r d : ℕ} (hd : d ∈ eligibleCores K n r) : 0 < d := by
  exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1

lemma eligibleCores_squarefree {K n r d : ℕ} (hd : d ∈ eligibleCores K n r) :
    Squarefree d :=
  (Finset.mem_filter.mp hd).2.1

lemma eligibleCores_primeFactors_lt {K n r d p : ℕ}
    (hd : d ∈ eligibleCores K n r) (hp : p ∈ d.primeFactors) : p < r :=
  (Finset.mem_filter.mp hd).2.2 p hp

lemma eligibleCores_primeFactors_subset {K n r d : ℕ}
    (hd : d ∈ eligibleCores K n r) :
    d.primeFactors ⊆ primesUpTo r := by
  intro p hp
  rw [mem_primesUpTo]
  exact ⟨Nat.prime_of_mem_primeFactors hp,
    (eligibleCores_primeFactors_lt hd hp).le⟩

private lemma primeFactors_injective_on_eligible (K n r : ℕ) :
    Set.InjOn Nat.primeFactors (eligibleCores K n r : Set ℕ) := by
  intro d hd e he hde
  have hdsf := eligibleCores_squarefree hd
  have hesf := eligibleCores_squarefree he
  calc
    d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hdsf).symm
    _ = ∏ p ∈ e.primeFactors, p := by rw [hde]
    _ = e := Nat.prod_primeFactors_of_squarefree hesf

private lemma reciprocal_eq_primeFactors_product {d : ℕ} (hd : Squarefree d) :
    (1 / (d : ℝ)) = ∏ p ∈ d.primeFactors, (1 / (p : ℝ)) := by
  have hcast : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast (Nat.prod_primeFactors_of_squarefree hd).symm
  rw [hcast]
  rw [one_div, ← Finset.prod_inv_distrib]
  simp only [one_div]

/-- The reciprocal mass of any finite collection of positive squarefree
`r`-smooth integers is bounded by the corresponding Euler product. -/
theorem sum_reciprocal_eligible_le_euler (K n r : ℕ) :
    (∑ d ∈ eligibleCores K n r, 1 / (d : ℝ)) ≤ primeEulerProduct r := by
  classical
  let F : Finset (Finset ℕ) :=
    (eligibleCores K n r).image Nat.primeFactors
  have hF : F ⊆ (primesUpTo r).powerset := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨d, hd, rfl⟩
    exact Finset.mem_powerset.mpr (eligibleCores_primeFactors_subset hd)
  calc
    (∑ d ∈ eligibleCores K n r, 1 / (d : ℝ)) =
        ∑ s ∈ F, ∏ p ∈ s, (1 / (p : ℝ)) := by
      rw [Finset.sum_image (primeFactors_injective_on_eligible K n r)]
      apply Finset.sum_congr rfl
      intro d hd
      exact reciprocal_eq_primeFactors_product (eligibleCores_squarefree hd)
    _ ≤ ∑ s ∈ (primesUpTo r).powerset,
        ∏ p ∈ s, (1 / (p : ℝ)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hF
      intro s hs hsn
      positivity
    _ = primeEulerProduct r := by
      rw [← Finset.prod_one_add]
      unfold primeEulerProduct
      simp only [one_div]

/-- The real primorial has a global Chebyshev bound. -/
lemma primePrimorial_le_exp_log4_mul (r : ℕ) :
    primePrimorial r ≤ Real.exp (Real.log 4 * r) := by
  rw [primePrimorial_eq_exp_theta]
  exact Real.exp_le_exp.mpr (Chebyshev.theta_le_log4_mul_x (by positivity))

/-- Every eligible core divides the primorial and is consequently bounded by
it. -/
lemma eligibleCore_le_primePrimorial {K n r d : ℕ}
    (hd : d ∈ eligibleCores K n r) :
    (d : ℝ) ≤ primePrimorial r := by
  have hsf := eligibleCores_squarefree hd
  have hsubset := eligibleCores_primeFactors_subset hd
  have hnat : d ≤ ∏ p ∈ primesUpTo r, p := by
    rw [← Nat.prod_primeFactors_of_squarefree hsf]
    exact Finset.prod_le_prod_of_subset_of_one_le' hsubset (fun p hp hpn ↦
      (Nat.prime_of_mem_primesLE hp).one_le)
  unfold primePrimorial
  rw [← Nat.cast_prod]
  exact_mod_cast hnat

lemma log_le_self_nat {r : ℕ} (hr : 1 ≤ r) : Real.log (r : ℝ) ≤ r := by
  have hrpos : (0 : ℝ) < r := by positivity
  exact (Real.log_le_sub_one_of_pos hrpos).trans (by linarith)

/-- Uniform Euler-product bound with the regularized logarithmic weight. -/
lemma primeEulerProduct_le_logWeight {r : ℕ} (hr : 2 ≤ r) :
    primeEulerProduct r ≤
      Real.exp Erdos469.reciprocalPrimeMertensConstant *
        CoreEstimate.logWeight r := by
  have h := primeEulerProduct_le hr
  have hlog : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ r by omega))
  have hconst : 0 ≤ Real.exp Erdos469.reciprocalPrimeMertensConstant := by positivity
  calc
    primeEulerProduct r ≤
        Real.exp Erdos469.reciprocalPrimeMertensConstant * Real.log (r : ℝ) := h
    _ ≤ Real.exp Erdos469.reciprocalPrimeMertensConstant *
        CoreEstimate.logWeight r := by
      apply mul_le_mul_of_nonneg_left _ hconst
      change Real.log (r : ℝ) ≤ lambda (r : ℝ)
      rw [lambda_eq_one_add_log (by positivity)]
      linarith

lemma coreCutoff_tendsto_atTop : Tendsto coreCutoff atTop atTop := by
  unfold coreCutoff
  apply tendsto_nat_floor_atTop.comp
  apply Filter.Tendsto.atTop_div_const
  · exact mul_pos (by norm_num) cutoffRate_pos
  · exact Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem eventually_two_le_coreCutoff :
    ∀ᶠ n : ℕ in atTop, 2 ≤ coreCutoff n :=
  coreCutoff_tendsto_atTop.eventually (eventually_ge_atTop 2)

theorem eventually_sq_K_le_coreCutoff (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, K ^ 2 ≤ coreCutoff n :=
  coreCutoff_tendsto_atTop.eventually (eventually_ge_atTop (K ^ 2))

theorem eventually_coreCutoff_le_K_mul (K : ℕ) (hK : 1 ≤ K) :
    ∀ᶠ n : ℕ in atTop, coreCutoff n ≤ K * n := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
  have hfloor : (coreCutoff n : ℝ) ≤
      Real.log (n : ℝ) / (2 * cutoffRate) := by
    exact Nat.floor_le (div_nonneg hlog0 (mul_nonneg (by norm_num) cutoffRate_pos.le))
  have hden : 1 ≤ 2 * cutoffRate := by
    unfold cutoffRate
    have hlog4 : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
    linarith
  have hquot : Real.log (n : ℝ) / (2 * cutoffRate) ≤ Real.log (n : ℝ) := by
    exact div_le_self hlog0 hden
  have hlogn : Real.log (n : ℝ) ≤ n := log_le_self_nat hn
  have hcast : (coreCutoff n : ℝ) ≤ (K * n : ℕ) := by
    calc
      (coreCutoff n : ℝ) ≤ Real.log (n : ℝ) / (2 * cutoffRate) := hfloor
      _ ≤ Real.log (n : ℝ) := hquot
      _ ≤ (n : ℝ) := hlogn
      _ ≤ (K * n : ℕ) := by exact_mod_cast (Nat.le_mul_of_pos_left n (by omega : 0 < K))
  exact_mod_cast hcast

/-- The logarithmic weight of `n` is controlled by the cutoff itself. -/
theorem eventually_logWeight_le_cutoff :
    ∀ᶠ n : ℕ in atTop,
      CoreEstimate.logWeight n ≤ (4 * cutoffRate + 1) * coreCutoff n := by
  filter_upwards [eventually_two_le_coreCutoff, eventually_ge_atTop 1]
    with n hR hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
  have hfloor : Real.log (n : ℝ) / (2 * cutoffRate) <
      (coreCutoff n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hRone : (1 : ℝ) ≤ coreCutoff n := by exact_mod_cast (show 1 ≤ coreCutoff n by omega)
  have hlog : Real.log (n : ℝ) ≤ 4 * cutoffRate * coreCutoff n := by
    have htmp : Real.log (n : ℝ) <
        (2 * cutoffRate) * ((coreCutoff n : ℝ) + 1) := by
      calc
        Real.log (n : ℝ) = (2 * cutoffRate) *
            (Real.log (n : ℝ) / (2 * cutoffRate)) := by
              field_simp [cutoffRate_pos.ne']
        _ < (2 * cutoffRate) * ((coreCutoff n : ℝ) + 1) := by
              exact mul_lt_mul_of_pos_left hfloor
                (mul_pos (by norm_num) cutoffRate_pos)
    calc
      Real.log (n : ℝ) ≤ (2 * cutoffRate) * ((coreCutoff n : ℝ) + 1) := htmp.le
      _ ≤ 4 * cutoffRate * coreCutoff n := by
        have hrate := cutoffRate_pos.le
        nlinarith
  change lambda (n : ℝ) ≤ _
  rw [lambda_eq_one_add_log (by positivity)]
  calc
    1 + Real.log (n : ℝ) ≤ 1 + 4 * cutoffRate * coreCutoff n := by linarith
    _ ≤ (4 * cutoffRate + 1) * coreCutoff n := by
      nlinarith

/-- In the small-prime range, an eligible squarefree core times `r²` has
logarithm at most half the logarithm of `n`. -/
lemma eligibleCore_mul_sq_log_le_half {K n r d : ℕ}
    (hn : 1 ≤ n) (hr : r < coreCutoff n) (hd : d ∈ eligibleCores K n r) :
    Real.log ((d : ℝ) * (r : ℝ) ^ 2) ≤ Real.log (n : ℝ) / 2 := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
  have hcut : (coreCutoff n : ℝ) ≤
      Real.log (n : ℝ) / (2 * cutoffRate) := by
    exact Nat.floor_le (div_nonneg hlog0 (mul_nonneg (by norm_num) cutoffRate_pos.le))
  have hrr : (r : ℝ) ≤ Real.log (n : ℝ) / (2 * cutoffRate) := by
    exact (by exact_mod_cast (Nat.le_of_lt hr) : (r : ℝ) ≤ coreCutoff n) |>.trans hcut
  have hrate : cutoffRate * (r : ℝ) ≤ Real.log (n : ℝ) / 2 := by
    calc
      cutoffRate * (r : ℝ) ≤ cutoffRate *
          (Real.log (n : ℝ) / (2 * cutoffRate)) :=
        mul_le_mul_of_nonneg_left hrr cutoffRate_pos.le
      _ = Real.log (n : ℝ) / 2 := by field_simp [cutoffRate_pos.ne']
  have hdr : (d : ℝ) ≤ Real.exp (Real.log 4 * r) :=
    (eligibleCore_le_primePrimorial hd).trans (primePrimorial_le_exp_log4_mul r)
  have hr_nonneg : (0 : ℝ) ≤ r := by positivity
  have hr_exp : (r : ℝ) ≤ Real.exp (r : ℝ) := by
    calc
      (r : ℝ) ≤ (r : ℝ) + 1 := by linarith
      _ ≤ Real.exp (r : ℝ) := Real.add_one_le_exp _
  have hrsq : (r : ℝ) ^ 2 ≤ Real.exp (2 * r) := by
    calc
      (r : ℝ) ^ 2 ≤ (Real.exp (r : ℝ)) ^ 2 := by gcongr
      _ = Real.exp (2 * r) := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
  have hz : (d : ℝ) * (r : ℝ) ^ 2 ≤ Real.exp (Real.log (n : ℝ) / 2) := by
    calc
      (d : ℝ) * (r : ℝ) ^ 2 ≤
          Real.exp (Real.log 4 * r) * Real.exp (2 * r) :=
        mul_le_mul hdr hrsq (by positivity) (by positivity)
      _ = Real.exp (cutoffRate * r) := by
        rw [← Real.exp_add]
        congr 1
        unfold cutoffRate
        ring
      _ ≤ Real.exp (Real.log (n : ℝ) / 2) := Real.exp_le_exp.mpr hrate
  have hzpos : 0 < (d : ℝ) * (r : ℝ) ^ 2 := by
    have hdpos := eligibleCores_pos hd
    have hrpos : 0 < r := by
      by_contra h
      have : r = 0 := Nat.eq_zero_of_not_pos h
      subst r
      simp [eligibleCores] at hd
    positivity
  exact (Real.log_le_iff_le_exp hzpos).mpr hz

/-- A logarithmic half-bound on the extracted factor gives the denominator
comparison used in the small-prime range. -/
lemma logWeight_le_two_div_of_log_le_half {x z : ℝ}
    (hx : 1 ≤ x) (hz : 0 < z)
    (hlog : Real.log z ≤ Real.log x / 2) :
    lambda x ≤ 2 * lambda (x / z) := by
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hxzpos : 0 < x / z := div_pos hxpos hz
  rw [lambda_eq_one_add_log hxpos.ne', lambda_eq_one_add_log hxzpos.ne',
    Real.log_div hxpos.ne' hz.ne']
  linarith

private lemma eligible_term_le_small {K n r d : ℕ}
    (hn : 1 ≤ n) (hr : r < coreCutoff n)
    (hd : d ∈ eligibleCores K n r) :
    1 / ((d : ℝ) * CoreEstimate.logWeight
        ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2))) ≤
      (2 / CoreEstimate.logWeight n) * (1 / (d : ℝ)) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hzpos : 0 < (d : ℝ) * (r : ℝ) ^ 2 := by
    have hdpos := eligibleCores_pos hd
    have hrpos : 0 < r := by
      by_contra h
      have : r = 0 := Nat.eq_zero_of_not_pos h
      subst r
      simp [eligibleCores] at hd
    positivity
  have hcompare : CoreEstimate.logWeight n ≤
      2 * CoreEstimate.logWeight
        ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2)) := by
    change lambda (n : ℝ) ≤ _
    exact logWeight_le_two_div_of_log_le_half hnR hzpos
      (eligibleCore_mul_sq_log_le_half hn hr hd)
  have hLn : 0 < CoreEstimate.logWeight n :=
    CoreEstimate.logWeight_pos_of_one_le hnR
  have hLx : 0 < CoreEstimate.logWeight
      ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2)) := by
    linarith
  have hinv : 1 / CoreEstimate.logWeight
      ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2)) ≤
      2 / CoreEstimate.logWeight n := by
    rw [div_le_div_iff₀ hLx hLn]
    simpa using hcompare
  calc
    1 / ((d : ℝ) * CoreEstimate.logWeight
        ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2))) =
        (1 / (d : ℝ)) *
          (1 / CoreEstimate.logWeight
            ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2))) := by ring
    _ ≤ (1 / (d : ℝ)) * (2 / CoreEstimate.logWeight n) := by
      gcongr
    _ = (2 / CoreEstimate.logWeight n) * (1 / (d : ℝ)) := by ring

/-- The complete small-range fiber estimate in the exact form consumed by
`CoreEstimate.eventually_squarefreeCorePairSum_le`. -/
theorem smallCoreFiber_le {K n r : ℕ} (hn : 1 ≤ n)
    (hr2 : 2 ≤ r) (hr : r < coreCutoff n) :
    (1 / (r : ℝ) ^ 2) * CoreEstimate.smoothCoreFiber K n r ≤
      (2 * Real.exp Erdos469.reciprocalPrimeMertensConstant) *
        CoreEstimate.coreSeriesTerm r / CoreEstimate.logWeight n := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hLn : 0 < CoreEstimate.logWeight n :=
    CoreEstimate.logWeight_pos_of_one_le hnR
  have hsum : CoreEstimate.smoothCoreFiber K n r ≤
      (2 / CoreEstimate.logWeight n) * primeEulerProduct r := by
    rw [smoothCoreFiber_eq_sum_eligible]
    calc
      (∑ d ∈ eligibleCores K n r,
          1 / ((d : ℝ) * CoreEstimate.logWeight
            ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2)))) ≤
          ∑ d ∈ eligibleCores K n r,
            (2 / CoreEstimate.logWeight n) * (1 / (d : ℝ)) := by
        apply Finset.sum_le_sum
        intro d hd
        exact eligible_term_le_small hn hr hd
      _ = (2 / CoreEstimate.logWeight n) *
          (∑ d ∈ eligibleCores K n r, 1 / (d : ℝ)) := by
        rw [Finset.mul_sum]
      _ ≤ (2 / CoreEstimate.logWeight n) * primeEulerProduct r := by
        exact mul_le_mul_of_nonneg_left (sum_reciprocal_eligible_le_euler K n r)
          (by positivity)
  have heuler := primeEulerProduct_le_logWeight hr2
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hLr : 0 < CoreEstimate.logWeight r :=
    CoreEstimate.logWeight_pos_of_one_le hrR
  calc
    (1 / (r : ℝ) ^ 2) * CoreEstimate.smoothCoreFiber K n r ≤
        (1 / (r : ℝ) ^ 2) *
          ((2 / CoreEstimate.logWeight n) * primeEulerProduct r) := by
      gcongr
    _ ≤ (1 / (r : ℝ) ^ 2) *
        ((2 / CoreEstimate.logWeight n) *
          (Real.exp Erdos469.reciprocalPrimeMertensConstant *
            CoreEstimate.logWeight r)) := by
      gcongr
    _ = (2 * Real.exp Erdos469.reciprocalPrimeMertensConstant) *
        CoreEstimate.coreSeriesTerm r / CoreEstimate.logWeight n := by
      rw [CoreEstimate.coreSeriesTerm]
      field_simp [hLn.ne', hLr.ne']

theorem eventually_smallCoreFiber (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r ∈ Finset.Ico 2 (coreCutoff n), r.Prime →
      (1 / (r : ℝ) ^ 2) * CoreEstimate.smoothCoreFiber K n r ≤
        (2 * Real.exp Erdos469.reciprocalPrimeMertensConstant) *
          CoreEstimate.coreSeriesTerm r / CoreEstimate.logWeight n := by
  filter_upwards [eventually_ge_atTop 1] with n hn r hr hprime
  exact smallCoreFiber_le hn (Finset.mem_Ico.mp hr).1 (Finset.mem_Ico.mp hr).2

private lemma eligibleCore_size {K n r d : ℕ}
    (hr : 0 < r) (hd : d ∈ eligibleCores K n r) :
    d * r ^ 3 ≤ K * n := by
  have hdle : d ≤ K * n / r ^ 3 :=
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
  exact (Nat.le_div_iff_mul_le (pow_pos hr 3)).mp hdle

private lemma eligible_term_le_large {K n r d : ℕ}
    (hK : 1 ≤ K) (hrK : K ^ 2 ≤ r) (hr2 : 2 ≤ r)
    (hd : d ∈ eligibleCores K n r) :
    1 / ((d : ℝ) * CoreEstimate.logWeight
        ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2))) ≤
      (2 / CoreEstimate.logWeight r) * (1 / (d : ℝ)) := by
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hLr : 0 < CoreEstimate.logWeight r :=
    CoreEstimate.logWeight_pos_of_one_le hrR
  have hcompare : CoreEstimate.logWeight r ≤
      2 * CoreEstimate.logWeight
        ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2)) := by
    exact CoreEstimate.logWeight_nat_le_two_core_denominator hK hrK
      (eligibleCores_pos hd) (eligibleCore_size (by omega) hd)
  have hLx : 0 < CoreEstimate.logWeight
      ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2)) := by
    linarith
  have hinv : 1 / CoreEstimate.logWeight
      ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2)) ≤
      2 / CoreEstimate.logWeight r := by
    rw [div_le_div_iff₀ hLx hLr]
    simpa using hcompare
  calc
    1 / ((d : ℝ) * CoreEstimate.logWeight
        ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2))) =
        (1 / (d : ℝ)) *
          (1 / CoreEstimate.logWeight
            ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2))) := by ring
    _ ≤ (1 / (d : ℝ)) * (2 / CoreEstimate.logWeight r) := by
      gcongr
    _ = (2 / CoreEstimate.logWeight r) * (1 / (d : ℝ)) := by ring

/-- The complete large-range fiber estimate. -/
theorem largeCoreFiber_le {K n r : ℕ} (hK : 1 ≤ K)
    (hrK : K ^ 2 ≤ r) (hr2 : 2 ≤ r) :
    (1 / (r : ℝ) ^ 2) * CoreEstimate.smoothCoreFiber K n r ≤
      (2 * Real.exp Erdos469.reciprocalPrimeMertensConstant) /
        (r : ℝ) ^ 2 := by
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hLr : 0 < CoreEstimate.logWeight r :=
    CoreEstimate.logWeight_pos_of_one_le hrR
  have hsum : CoreEstimate.smoothCoreFiber K n r ≤
      2 * Real.exp Erdos469.reciprocalPrimeMertensConstant := by
    rw [smoothCoreFiber_eq_sum_eligible]
    calc
      (∑ d ∈ eligibleCores K n r,
          1 / ((d : ℝ) * CoreEstimate.logWeight
            ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2)))) ≤
          ∑ d ∈ eligibleCores K n r,
            (2 / CoreEstimate.logWeight r) * (1 / (d : ℝ)) := by
        apply Finset.sum_le_sum
        intro d hd
        exact eligible_term_le_large hK hrK hr2 hd
      _ = (2 / CoreEstimate.logWeight r) *
          (∑ d ∈ eligibleCores K n r, 1 / (d : ℝ)) := by
        rw [Finset.mul_sum]
      _ ≤ (2 / CoreEstimate.logWeight r) * primeEulerProduct r := by
        exact mul_le_mul_of_nonneg_left (sum_reciprocal_eligible_le_euler K n r)
          (by positivity)
      _ ≤ (2 / CoreEstimate.logWeight r) *
          (Real.exp Erdos469.reciprocalPrimeMertensConstant *
            CoreEstimate.logWeight r) := by
        gcongr
        exact primeEulerProduct_le_logWeight hr2
      _ = 2 * Real.exp Erdos469.reciprocalPrimeMertensConstant := by
        field_simp [hLr.ne']
  calc
    (1 / (r : ℝ) ^ 2) * CoreEstimate.smoothCoreFiber K n r ≤
        (1 / (r : ℝ) ^ 2) *
          (2 * Real.exp Erdos469.reciprocalPrimeMertensConstant) := by
      gcongr
    _ = (2 * Real.exp Erdos469.reciprocalPrimeMertensConstant) /
        (r : ℝ) ^ 2 := by ring

lemma smoothCoreFiber_nonneg_small {K n r : ℕ} (hn : 1 ≤ n)
    (hr : r < coreCutoff n) :
    0 ≤ CoreEstimate.smoothCoreFiber K n r := by
  rw [smoothCoreFiber_eq_sum_eligible]
  apply Finset.sum_nonneg
  intro d hd
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hLn : 0 < CoreEstimate.logWeight n :=
    CoreEstimate.logWeight_pos_of_one_le hnR
  have hzpos : 0 < (d : ℝ) * (r : ℝ) ^ 2 := by
    have hdpos := eligibleCores_pos hd
    have hrpos : 0 < r := by
      by_contra h
      have : r = 0 := Nat.eq_zero_of_not_pos h
      subst r
      simp [eligibleCores] at hd
    positivity
  have hcompare : CoreEstimate.logWeight n ≤
      2 * CoreEstimate.logWeight
        ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2)) := by
    change lambda (n : ℝ) ≤ _
    exact logWeight_le_two_div_of_log_le_half hnR hzpos
      (eligibleCore_mul_sq_log_le_half hn hr hd)
  have hLx : 0 < CoreEstimate.logWeight
      ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2)) := by linarith
  positivity

lemma smoothCoreFiber_nonneg_large {K n r : ℕ} (hK : 1 ≤ K)
    (hrK : K ^ 2 ≤ r) (hr2 : 2 ≤ r) :
    0 ≤ CoreEstimate.smoothCoreFiber K n r := by
  rw [smoothCoreFiber_eq_sum_eligible]
  apply Finset.sum_nonneg
  intro d hd
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hLr : 0 < CoreEstimate.logWeight r :=
    CoreEstimate.logWeight_pos_of_one_le hrR
  have hcompare : CoreEstimate.logWeight r ≤
      2 * CoreEstimate.logWeight
        ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2)) :=
    CoreEstimate.logWeight_nat_le_two_core_denominator hK hrK
      (eligibleCores_pos hd) (eligibleCore_size (by omega) hd)
  have hLx : 0 < CoreEstimate.logWeight
      ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2)) := by linarith
  positivity

theorem eventually_largeCoreFiber (K : ℕ) (hK : 1 ≤ K) :
    ∀ᶠ n : ℕ in atTop,
      ∀ r ∈ Finset.Icc (coreCutoff n) (K * n), r.Prime →
        (1 / (r : ℝ) ^ 2) * CoreEstimate.smoothCoreFiber K n r ≤
          (2 * Real.exp Erdos469.reciprocalPrimeMertensConstant) /
            (r : ℝ) ^ 2 := by
  filter_upwards [eventually_sq_K_le_coreCutoff K, eventually_two_le_coreCutoff]
    with n hKcut h2cut r hr hprime
  have hcutr := (Finset.mem_Icc.mp hr).1
  exact largeCoreFiber_le hK (hKcut.trans hcutr) (h2cut.trans hcutr)

/-- Unconditional `O_K(1 / log n)` form of the complete pair sum.  The
constant is existential because the convergent initial series is packaged
that way in `CoreEstimate`. -/
theorem exists_eventually_squarefreeCorePairSum_le (K : ℕ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      CoreEstimate.squarefreeCorePairSum K n ≤
        C / CoreEstimate.logWeight n := by
  obtain ⟨B, hB0, hB⟩ := CoreEstimate.exists_uniform_coreSeries_bound
  let a : ℝ := 2 * Real.exp Erdos469.reciprocalPrimeMertensConstant
  let E : ℝ := 4 * cutoffRate + 1
  let C : ℝ := a * B + a * 2 * E + 1
  have ha : 0 ≤ a := by
    dsimp [a]
    positivity
  have hE : 0 ≤ E := by
    dsimp [E]
    have := cutoffRate_pos.le
    linarith
  have hraw : 0 ≤ a * B + a * 2 * E := by positivity
  have hC : 0 < C := by
    dsimp [C]
    linarith
  refine ⟨C, hC, ?_⟩
  have hlogpos : ∀ᶠ n : ℕ in atTop,
      0 < CoreEstimate.logWeight n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact CoreEstimate.logWeight_pos_of_one_le (by exact_mod_cast hn)
  have hseries : ∀ᶠ n : ℕ in atTop,
      (∑ r ∈ Finset.Ico 2 (coreCutoff n),
        CoreEstimate.coreSeriesTerm r) ≤ B :=
    Filter.Eventually.of_forall fun n ↦ hB (coreCutoff n)
  have htail : ∀ᶠ n : ℕ in atTop,
      (∑ r ∈ Finset.Icc (coreCutoff n) (K * n),
        1 / (r : ℝ) ^ 2) ≤ (2 : ℝ) / coreCutoff n := by
    filter_upwards [eventually_two_le_coreCutoff] with n hn
    exact CoreEstimate.reciprocalSquare_Icc_le (coreCutoff n) (K * n) hn
  have hmain : ∀ᶠ n : ℕ in atTop,
      CoreEstimate.squarefreeCorePairSum K n ≤
        (a * B + a * 2 * E) / CoreEstimate.logWeight n := by
    apply CoreEstimate.eventually_squarefreeCorePairSum_le
        (K := K) (R := coreCutoff) (a := a) (b := a)
        (B := B) (D := 2) (E := E)
    · exact ha
    · exact ha
    · exact eventually_two_le_coreCutoff
    · exact eventually_coreCutoff_le_K_mul K hK
    · exact hlogpos
    · simpa [E] using eventually_logWeight_le_cutoff
    · simpa [a] using eventually_smallCoreFiber K
    · simpa [a] using eventually_largeCoreFiber K hK
    · exact hseries
    · exact htail
  filter_upwards [hmain, hlogpos] with n hn hnlog
  calc
    CoreEstimate.squarefreeCorePairSum K n ≤
        (a * B + a * 2 * E) / CoreEstimate.logWeight n := hn
    _ ≤ C / CoreEstimate.logWeight n := by
      apply div_le_div_of_nonneg_right _ hnlog.le
      dsimp [C]
      linarith

theorem eventually_squarefreeCorePairSum_nonneg (K : ℕ) (hK : 1 ≤ K) :
    ∀ᶠ n : ℕ in atTop,
      0 ≤ CoreEstimate.squarefreeCorePairSum K n := by
  filter_upwards [eventually_ge_atTop 1, eventually_two_le_coreCutoff,
    eventually_sq_K_le_coreCutoff K] with n hn hcut2 hcutK
  unfold CoreEstimate.squarefreeCorePairSum
  apply Finset.sum_nonneg
  intro r hr
  split_ifs with hprime
  · have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
    have houter : 0 ≤ 1 / (r : ℝ) ^ 2 := by positivity
    apply mul_nonneg houter
    by_cases hsmall : r < coreCutoff n
    · exact smoothCoreFiber_nonneg_small hn hsmall
    · exact smoothCoreFiber_nonneg_large hK
        (hcutK.trans (le_of_not_gt hsmall)) hr2
  · exact le_rfl

/-- Big-O packaging of the unconditional core-pair estimate. -/
theorem squarefreeCorePairSum_isBigO (K : ℕ) (hK : 1 ≤ K) :
    (fun n : ℕ ↦ CoreEstimate.squarefreeCorePairSum K n) =O[atTop]
      (fun n : ℕ ↦ 1 / CoreEstimate.logWeight n) := by
  obtain ⟨C, hC, hbound⟩ := exists_eventually_squarefreeCorePairSum_le K hK
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hbound, eventually_squarefreeCorePairSum_nonneg K hK,
    eventually_ge_atTop 1] with n hn hnonneg hn1
  have hlog : 0 < CoreEstimate.logWeight n :=
    CoreEstimate.logWeight_pos_of_one_le (by exact_mod_cast hn1)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnonneg,
    abs_of_nonneg (by positivity : 0 ≤ 1 / CoreEstimate.logWeight n)]
  simpa [div_eq_mul_inv] using hn

end
end CoreFibers
end Erdos888

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/DyadicSums.lean` -/

/-!
# Finite dyadic summations for Erdős Problem 888

This file isolates the three elementary summations used when the upper-bound
argument is organized into exponent-indexed blocks.

* `geometric_sum_le_terminal` says that a finite geometric sum of ratio at
  least two is controlled by the first omitted term.
* `dyadicMinSqrtSum_le` is the square-root crossover estimate
  `sum min(Q, B / Z) * sqrt Z \ll sqrt (B * Q)`.  We use powers of four for
  `B`, `Q`, and `Z`, so every square root is the integral power `2 ^ z`.
  Powers of four are still dyadic blocks, and this formulation avoids all
  rounding issues at the crossover.
* `harmonicConvolution_eq` evaluates the finite convolution which gives the
  `log log / log` loss.  `harmonicConvolution_le_log` then invokes Mathlib's
  standard upper bound for harmonic numbers.

All sums here are finite.  In particular, none of these statements uses an
asymptotic or convergence placeholder.
-/

namespace Erdos888
namespace DyadicSums

/-- The finite harmonic convolution associated with a pair of complementary
dyadic exponents. -/
noncomputable def harmonicConvolution (J : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (J + 1),
    ((j + 1 : ℕ) : ℝ)⁻¹ * ((J - j + 1 : ℕ) : ℝ)⁻¹

private theorem harmonic_forward_sum (J : ℕ) :
    (∑ j ∈ Finset.range (J + 1), ((j + 1 : ℕ) : ℝ)⁻¹) =
      (harmonic (J + 1) : ℝ) := by
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

private theorem harmonic_reverse_sum (J : ℕ) :
    (∑ j ∈ Finset.range (J + 1), ((J - j + 1 : ℕ) : ℝ)⁻¹) =
      (harmonic (J + 1) : ℝ) := by
  have h := Finset.sum_range_reflect
    (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ)⁻¹) (J + 1)
  rw [← harmonic_forward_sum J]
  simpa using h

/-- Exact evaluation of the complementary-index harmonic convolution. -/
theorem harmonicConvolution_eq (J : ℕ) :
    harmonicConvolution J =
      2 * (harmonic (J + 1) : ℝ) / (J + 2 : ℕ) := by
  have hterm (j : ℕ) (hj : j < J + 1) :
      ((j + 1 : ℕ) : ℝ)⁻¹ * ((J - j + 1 : ℕ) : ℝ)⁻¹ =
        (((j + 1 : ℕ) : ℝ)⁻¹ + ((J - j + 1 : ℕ) : ℝ)⁻¹) /
          (J + 2 : ℕ) := by
    have hjJ : j ≤ J := by omega
    have hjpos : (0 : ℝ) < (j + 1 : ℕ) := by positivity
    have hrevpos : (0 : ℝ) < (J - j + 1 : ℕ) := by positivity
    have htotpos : (0 : ℝ) < (J + 2 : ℕ) := by positivity
    field_simp
    norm_cast
    omega
  unfold harmonicConvolution
  calc
    (∑ j ∈ Finset.range (J + 1),
        ((j + 1 : ℕ) : ℝ)⁻¹ * ((J - j + 1 : ℕ) : ℝ)⁻¹) =
        ∑ j ∈ Finset.range (J + 1),
          (((j + 1 : ℕ) : ℝ)⁻¹ + ((J - j + 1 : ℕ) : ℝ)⁻¹) /
            (J + 2 : ℕ) := by
              apply Finset.sum_congr rfl
              intro j hj
              exact hterm j (Finset.mem_range.mp hj)
    _ = ((∑ j ∈ Finset.range (J + 1), ((j + 1 : ℕ) : ℝ)⁻¹) +
          ∑ j ∈ Finset.range (J + 1), ((J - j + 1 : ℕ) : ℝ)⁻¹) /
          (J + 2 : ℕ) := by
            rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ = 2 * (harmonic (J + 1) : ℝ) / (J + 2 : ℕ) := by
          rw [harmonic_forward_sum, harmonic_reverse_sum]
          ring

/-- Explicit logarithmic upper bound for the harmonic convolution.  With
`J` proportional to `log n`, this is the finite `log log n / log n` factor. -/
theorem harmonicConvolution_le_log (J : ℕ) :
    harmonicConvolution J ≤
      2 * (1 + Real.log (J + 1 : ℕ)) / (J + 2 : ℕ) := by
  rw [harmonicConvolution_eq]
  have hh : (harmonic (J + 1) : ℝ) ≤
      1 + Real.log (J + 1 : ℕ) := harmonic_le_one_add_log (J + 1)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (by norm_num)) (by positivity)

end DyadicSums
end Erdos888

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/CoreBridgeBlocks.lean` -/

/-!
# Regrouping the linear core term

This file performs the finite, purely combinatorial rearrangement of the
linear term `2 T(i,j) N(j)` in the coloured KST estimate.  The source sum is
over the blocks actually occupied by the admissible set.  The target sum is
independent of that set: it is grouped by the left dyadic index, then by a
squarefree smooth core, and finally by every compatible right dyadic index.
-/

namespace Erdos888
namespace CoreBridgeBlocks

noncomputable section

/-- Dyadic indices which can occur below `n`. -/
def coreScaleIndexSet (n : ℕ) : Finset ℕ :=
  Finset.range (Nat.log 2 n + 1)

/-- Possible cores at a fixed left dyadic scale.  The condition
`c * 2^(2i) ≤ n` follows from the ordering `i ≤ j`. -/
def coreScaleCoreSet (n i : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun c ↦
    Squarefree c ∧ c * 2 ^ (2 * i) ≤ n ∧
      ∀ r ∈ c.primeFactors, r < 2 ^ (i + 1)

/-- Right dyadic indices compatible with a fixed left scale and core. -/
def rightIndexSet (n i c : ℕ) : Finset ℕ :=
  (coreScaleIndexSet n).filter fun j ↦
    i ≤ j ∧ c * 2 ^ i * 2 ^ j ≤ n

@[simp] theorem mem_coreScaleIndexSet {n i : ℕ} :
    i ∈ coreScaleIndexSet n ↔ i < Nat.log 2 n + 1 := by
  simp [coreScaleIndexSet]

@[simp] theorem mem_coreScaleCoreSet {n i c : ℕ} :
    c ∈ coreScaleCoreSet n i ↔
      1 ≤ c ∧ c ≤ n ∧ Squarefree c ∧ c * 2 ^ (2 * i) ≤ n ∧
        ∀ r ∈ c.primeFactors, r < 2 ^ (i + 1) := by
  simp [coreScaleCoreSet, and_assoc]

@[simp] theorem mem_rightIndexSet {n i c j : ℕ} :
    j ∈ rightIndexSet n i c ↔
      j < Nat.log 2 n + 1 ∧ i ≤ j ∧ c * 2 ^ i * 2 ^ j ≤ n := by
  simp [rightIndexSet]

/-- Before commuting the last two finite sums, the set-independent
majorant is naturally ordered by `(i,j,c)`. -/
def scalePairCoreSum (n : ℕ) : ℝ :=
  ∑ ij ∈ (coreScaleIndexSet n).product (coreScaleIndexSet n),
    ∑ _c ∈ (coreScaleCoreSet n ij.1).filter
        (fun c ↦ ij.2 ∈ rightIndexSet n ij.1 c),
      2 * ((dyadicPrimeBlock ij.2).card : ℝ)

/-- The regrouped, set-independent form of the linear core majorant. -/
def regroupedCoreSum (n : ℕ) : ℝ :=
  ∑ i ∈ coreScaleIndexSet n,
    ∑ c ∈ coreScaleCoreSet n i,
      2 * ∑ j ∈ rightIndexSet n i c,
        ((dyadicPrimeBlock j).card : ℝ)

theorem scalePairCoreSum_eq_regroupedCoreSum (n : ℕ) :
    scalePairCoreSum n = regroupedCoreSum n := by
  classical
  unfold scalePairCoreSum regroupedCoreSum
  rw [show
      (∑ ij ∈ (coreScaleIndexSet n).product (coreScaleIndexSet n),
        ∑ _c ∈ (coreScaleCoreSet n ij.1).filter
            (fun c ↦ ij.2 ∈ rightIndexSet n ij.1 c),
          2 * ((dyadicPrimeBlock ij.2).card : ℝ)) =
        ∑ i ∈ coreScaleIndexSet n, ∑ j ∈ coreScaleIndexSet n,
          ∑ _c ∈ (coreScaleCoreSet n i).filter
              (fun c ↦ j ∈ rightIndexSet n i c),
            2 * ((dyadicPrimeBlock j).card : ℝ) by
      convert
        (Finset.sum_product (coreScaleIndexSet n) (coreScaleIndexSet n)
          (fun ij : ℕ × ℕ ↦
            ∑ _c ∈ (coreScaleCoreSet n ij.1).filter
                (fun c ↦ ij.2 ∈ rightIndexSet n ij.1 c),
              2 * ((dyadicPrimeBlock ij.2).card : ℝ))) using 1 <;> simp]
  apply Finset.sum_congr rfl
  intro i hi
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c hc
  have hfilter : (coreScaleIndexSet n).filter
      (fun j ↦ j ∈ rightIndexSet n i c) = rightIndexSet n i c := by
    ext j
    simp [rightIndexSet]
  rw [← Finset.sum_filter, hfilter, Finset.mul_sum]

end
end CoreBridgeBlocks
end Erdos888

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/CoreBridgePrime.lean` -/

namespace Erdos888
namespace CoreBridgePrime

noncomputable section

/-- Distinct exponent-indexed dyadic prime blocks are pairwise disjoint. -/
theorem pairwiseDisjoint_dyadicPrimeBlock (S : Finset ℕ) :
    (↑S : Set ℕ).PairwiseDisjoint dyadicPrimeBlock := by
  intro i hi j hj hij
  exact dyadicPrimeBlock_disjoint hij

/-- If every exponent in `S` satisfies the room condition
`c X 2^j ≤ n`, all primes in all those blocks lie below `2n/(cX)`.

The proof deliberately goes through the disjoint union of the blocks.  Thus
the left side counts every prime exactly once, rather than losing a factor
`S.card` by bounding the blocks one at a time. -/
theorem sum_card_dyadicPrimeBlock_le_primeCounting
    {S : Finset ℕ} {c X n : ℕ} (hc : 0 < c) (hX : 0 < X)
    (hroom : ∀ j ∈ S, c * X * 2 ^ j ≤ n) :
    ∑ j ∈ S, (dyadicPrimeBlock j).card ≤
      Nat.primeCounting (2 * n / (c * X)) := by
  let U : Finset ℕ := S.biUnion dyadicPrimeBlock
  have hUsub : U ⊆ primesUpTo (2 * n / (c * X)) := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨j, hjS, hpj⟩
    have hpPrime : p.Prime := prime_of_mem_dyadicPrimeBlock hpj
    have hpUpper : p ≤ 2 * 2 ^ j := by
      simpa [pow_succ, Nat.mul_comm] using le_upper_of_mem_dyadicPrimeBlock hpj
    have hprod : p * (c * X) ≤ 2 * n := by
      calc
        p * (c * X) ≤ (2 * 2 ^ j) * (c * X) :=
          Nat.mul_le_mul_right (c * X) hpUpper
        _ = 2 * (c * X * 2 ^ j) := by ring
        _ ≤ 2 * n := Nat.mul_le_mul_left 2 (hroom j hjS)
    have hpBound : p ≤ 2 * n / (c * X) :=
      (Nat.le_div_iff_mul_le (Nat.mul_pos hc hX)).2 hprod
    exact mem_primesUpTo.mpr ⟨hpPrime, hpBound⟩
  calc
    ∑ j ∈ S, (dyadicPrimeBlock j).card = U.card := by
      symm
      exact Finset.card_biUnion (pairwiseDisjoint_dyadicPrimeBlock S)
    _ ≤ (primesUpTo (2 * n / (c * X))).card := Finset.card_le_card hUsub
    _ = Nat.primeCounting (2 * n / (c * X)) := card_primesUpTo _

/-- A single absolute constant controls the prime-counting term produced by
the disjoint-union lemma, expressed at the natural quotient `m = n / d`.

The harmless factor `4` absorbs the possible remainder in natural-number
division: if `m ≥ 1`, then `(2n)/d ≤ 4m`. -/
theorem exists_forall_primeCounting_two_mul_div_le_scale :
    ∃ C : ℝ, 0 < C ∧ ∀ n d : ℕ, 0 < d → 1 ≤ n / d →
      (Nat.primeCounting (2 * n / d) : ℝ) ≤
        C * (((n / d : ℕ) : ℝ) / lambda ((n / d : ℕ) : ℝ)) := by
  obtain ⟨C, hCpos, hC⟩ := exists_forall_primeCounting_le_scale
  refine ⟨4 * C, mul_pos (by norm_num) hCpos, ?_⟩
  intro n d hd hm
  let m : ℕ := n / d
  let B : ℕ := 2 * n / d
  have hmOne : 1 ≤ m := by simpa [m] using hm
  have hmposR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hBm : m ≤ B := by
    dsimp [m, B]
    exact Nat.div_le_div_right (by omega : n ≤ 2 * n)
  have hBfour : B ≤ 4 * m := by
    have hmod : n % d < d := Nat.mod_lt n hd
    have hdecomp : n % d + d * m = n := by
      simpa only [m] using Nat.mod_add_div n d
    have hdle : d ≤ d * m := by
      simpa only [mul_one] using Nat.mul_le_mul_left d hmOne
    apply (Nat.div_le_iff_le_mul hd).2
    have hmain : 2 * n ≤ 4 * m * d := by nlinarith
    omega
  have hlamM : 0 < lambda (m : ℝ) := lambda_pos (by exact_mod_cast hmOne)
  have hlamMono : lambda (m : ℝ) ≤ lambda (B : ℝ) := by
    apply lambda_mono hmposR
    exact_mod_cast hBm
  have hscale : (B : ℝ) / lambda (B : ℝ) ≤
      4 * ((m : ℝ) / lambda (m : ℝ)) := by
    calc
      (B : ℝ) / lambda (B : ℝ) ≤ (B : ℝ) / lambda (m : ℝ) := by
        exact div_le_div_of_nonneg_left (by positivity) hlamM hlamMono
      _ ≤ ((4 * m : ℕ) : ℝ) / lambda (m : ℝ) := by
        exact div_le_div_of_nonneg_right (by exact_mod_cast hBfour) hlamM.le
      _ = 4 * ((m : ℝ) / lambda (m : ℝ)) := by
        norm_num
        ring
  calc
    (Nat.primeCounting (2 * n / d) : ℝ) =
        (Nat.primeCounting B : ℝ) := by rfl
    _ ≤ C * ((B : ℝ) / lambda (B : ℝ)) := hC B
    _ ≤ C * (4 * ((m : ℝ) / lambda (m : ℝ))) :=
      mul_le_mul_of_nonneg_left hscale hCpos.le
    _ = (4 * C) * (((n / d : ℕ) : ℝ) / lambda ((n / d : ℕ) : ℝ)) := by
      simp only [m]
      ring

/-- Uniform analytic form of `sum_card_dyadicPrimeBlock_le_primeCounting`.
It is valid for every finite exponent set and every positive pair `c,X`, as
soon as the natural quotient `n/(cX)` is nonzero. -/
theorem exists_forall_sum_card_dyadicPrimeBlock_le_scale :
    ∃ C : ℝ, 0 < C ∧
      ∀ (S : Finset ℕ) (c X n : ℕ), 0 < c → 0 < X → 1 ≤ n / (c * X) →
        (∀ j ∈ S, c * X * 2 ^ j ≤ n) →
        (∑ j ∈ S, ((dyadicPrimeBlock j).card : ℝ)) ≤
          C * (((n / (c * X) : ℕ) : ℝ) /
            lambda ((n / (c * X) : ℕ) : ℝ)) := by
  obtain ⟨C, hCpos, hC⟩ := exists_forall_primeCounting_two_mul_div_le_scale
  refine ⟨C, hCpos, ?_⟩
  intro S c X n hc hX hquot hroom
  have hfinite := sum_card_dyadicPrimeBlock_le_primeCounting hc hX hroom
  have hfiniteR :
      (∑ j ∈ S, ((dyadicPrimeBlock j).card : ℝ)) ≤
        (Nat.primeCounting (2 * n / (c * X)) : ℝ) := by
    exact_mod_cast hfinite
  exact hfiniteR.trans (hC n (c * X) (Nat.mul_pos hc hX) hquot)

/-- Passing from the natural quotient `m = n/d` to the exact real quotient
costs at most a factor two on the regularized prime-counting scale.

The proof uses only `m ≤ n/d < m+1 ≤ 2m` and
`lambda (2m) ≤ 2 lambda m`; the latter follows from `log 2 ≤ 1` and
`log m ≥ 0`. -/
theorem natQuotient_div_lambda_le_two_realQuotient_div_lambda
    {n d : ℕ} (hd : 0 < d) (hm : 1 ≤ n / d) :
    (((n / d : ℕ) : ℝ) / lambda ((n / d : ℕ) : ℝ)) ≤
      2 * (((n : ℝ) / (d : ℝ)) / lambda ((n : ℝ) / (d : ℝ))) := by
  let m : ℕ := n / d
  let x : ℝ := (n : ℝ) / (d : ℝ)
  have hmOneNat : 1 ≤ m := by simpa [m] using hm
  have hmOne : (1 : ℝ) ≤ m := by exact_mod_cast hmOneNat
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hmx : (m : ℝ) ≤ x := by
    dsimp [m, x]
    exact Nat.cast_div_le
  have hxpos : 0 < x := lt_of_lt_of_le (by positivity : (0 : ℝ) < m) hmx
  have hnlt : n < (m + 1) * d := by
    apply (Nat.div_lt_iff_lt_mul hd).1
    simp [m]
  have hxlt : x < (m : ℝ) + 1 := by
    apply (div_lt_iff₀ hdR).2
    exact_mod_cast (by simpa [Nat.add_mul] using hnlt)
  have hmSuccLe : (m : ℝ) + 1 ≤ 2 * m := by
    exact_mod_cast (show m + 1 ≤ 2 * m by omega)
  have hxTwoM : x ≤ 2 * (m : ℝ) := hxlt.le.trans hmSuccLe
  have hlamM : 0 < lambda (m : ℝ) := lambda_pos hmOne
  have hxOne : (1 : ℝ) ≤ x := hmOne.trans hmx
  have hlamX : 0 < lambda x := lambda_pos hxOne
  have hlamXTwoM : lambda x ≤ lambda (2 * (m : ℝ)) := by
    exact lambda_mono hxpos hxTwoM
  have hlamTwoM : lambda (2 * (m : ℝ)) ≤ 2 * lambda (m : ℝ) := by
    rw [lambda_eq_one_add_log (by positivity),
      lambda_eq_one_add_log (by positivity), Real.log_mul (by norm_num) (by positivity)]
    have hlogTwo : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos zero_lt_two
      norm_num at h
      exact h
    have hlogM : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hmOne
    linarith
  have hlamCompare : lambda x ≤ 2 * lambda (m : ℝ) :=
    hlamXTwoM.trans hlamTwoM
  change (m : ℝ) / lambda (m : ℝ) ≤ 2 * (x / lambda x)
  calc
    (m : ℝ) / lambda (m : ℝ) ≤ x / lambda (m : ℝ) :=
      div_le_div_of_nonneg_right hmx hlamM.le
    _ ≤ 2 * (x / lambda x) := by
      rw [show 2 * (x / lambda x) = (2 * x) / lambda x by ring]
      apply (div_le_div_iff₀ hlamM hlamX).2
      have hmul := mul_le_mul_of_nonneg_left hlamCompare hxpos.le
      nlinarith

/-- Exact-real-quotient version of the uniform block-sum estimate.  This is
the form used after a core `c` and a dyadic scale `X` have been fixed in the
upper-bound argument. -/
theorem exists_forall_sum_card_dyadicPrimeBlock_le_real_scale :
    ∃ C : ℝ, 0 < C ∧
      ∀ (S : Finset ℕ) (c X n : ℕ), 0 < c → 0 < X → 1 ≤ n / (c * X) →
        (∀ j ∈ S, c * X * 2 ^ j ≤ n) →
        (∑ j ∈ S, ((dyadicPrimeBlock j).card : ℝ)) ≤
          C * (((n : ℝ) / ((c : ℝ) * (X : ℝ))) /
            lambda ((n : ℝ) / ((c : ℝ) * (X : ℝ)))) := by
  obtain ⟨C, hCpos, hC⟩ :=
    exists_forall_sum_card_dyadicPrimeBlock_le_scale
  refine ⟨2 * C, mul_pos (by norm_num) hCpos, ?_⟩
  intro S c X n hc hX hquot hroom
  have hnat := hC S c X n hc hX hquot hroom
  have hcompare := natQuotient_div_lambda_le_two_realQuotient_div_lambda
    (Nat.mul_pos hc hX) hquot
  calc
    (∑ j ∈ S, ((dyadicPrimeBlock j).card : ℝ)) ≤
        C * (((n / (c * X) : ℕ) : ℝ) /
          lambda ((n / (c * X) : ℕ) : ℝ)) := hnat
    _ ≤ C * (2 * (((n : ℝ) / ((c * X : ℕ) : ℝ)) /
          lambda ((n : ℝ) / ((c * X : ℕ) : ℝ)))) :=
      mul_le_mul_of_nonneg_left hcompare hCpos.le
    _ = (2 * C) * (((n : ℝ) / ((c : ℝ) * (X : ℝ))) /
          lambda ((n : ℝ) / ((c : ℝ) * (X : ℝ)))) := by
      norm_num
      ring

end
end CoreBridgePrime
end Erdos888

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/CoreBridgeDyadic.lean` -/

/-!
# Filtered dyadic `X`-sums for Erdős problem 888

This file connects an ambient finite range of dyadic exponents with the
initial-range estimate in `CoreEstimate`.  The admissibility condition is
downward closed, so the nonzero terms form an initial segment even when the
ambient range is larger than the range allowed by the size condition.
-/

namespace Erdos888
namespace CoreBridgeDyadic

noncomputable section

/-- The dyadic `X`-sum over an ambient range, with terms outside the size
condition discarded. -/
def admissibleDyadicXSum (A ρ : ℝ) (L : ℕ) : ℝ :=
  ∑ j ∈ Finset.range L,
    if ((2 : ℝ) ^ j) ^ 2 * ρ ≤ A then
      1 / (((2 : ℝ) ^ j * ρ) * lambda (A / (2 : ℝ) ^ j))
    else 0

/-- The filtered ambient sum is bounded by the same absolute constant as an
admissible initial dyadic range. -/
theorem admissibleDyadicXSum_le
    {A ρ : ℝ} {L : ℕ} (hA : 1 ≤ A) (hρ : 1 ≤ ρ) :
    admissibleDyadicXSum A ρ L ≤ 4 / (ρ * lambda A) := by
  classical
  let p : ℕ → Prop := fun j ↦ ((2 : ℝ) ^ j) ^ 2 * ρ ≤ A
  have hex : ∃ j : ℕ, j = L ∨ ¬ p j := ⟨L, Or.inl rfl⟩
  let J : ℕ := Nat.find hex
  have hJstop : J = L ∨ ¬ p J := by
    simpa [J] using Nat.find_spec hex
  have hJL : J ≤ L := by
    simpa [J] using Nat.find_min' hex (Or.inl rfl)
  have hp_anti : ∀ {j k : ℕ}, j ≤ k → p k → p j := by
    intro j k hjk hk
    have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num) hjk
    have hsq : ((2 : ℝ) ^ j) ^ 2 ≤ ((2 : ℝ) ^ k) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hpow 2
    exact (mul_le_mul_of_nonneg_right hsq (by linarith)).trans hk
  have hcut (j : ℕ) (hjL : j < L) : p j ↔ j < J := by
    constructor
    · intro hpj
      by_contra hjJ
      have hJj : J ≤ j := Nat.le_of_not_gt hjJ
      have hpJ : p J := hp_anti hJj hpj
      rcases hJstop with hJeq | hnpJ
      · omega
      · exact hnpJ hpJ
    · intro hjJ
      by_contra hnpj
      exact (Nat.find_min hex (by simpa [J] using hjJ)) (Or.inr hnpj)
  have hsum :
      admissibleDyadicXSum A ρ L = CoreEstimate.dyadicXSum A ρ J := by
    unfold admissibleDyadicXSum CoreEstimate.dyadicXSum
    have hrewrite :
        (∑ j ∈ Finset.range L,
            if p j then
              1 / (((2 : ℝ) ^ j * ρ) * lambda (A / (2 : ℝ) ^ j))
            else 0) =
          ∑ j ∈ Finset.range L,
            if j < J then
              1 / (((2 : ℝ) ^ j * ρ) * lambda (A / (2 : ℝ) ^ j))
            else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [hcut j (Finset.mem_range.mp hj)]
    change
      (∑ j ∈ Finset.range L,
          if p j then
            1 / (((2 : ℝ) ^ j * ρ) * lambda (A / (2 : ℝ) ^ j))
          else 0) = _
    rw [hrewrite, ← Finset.sum_filter]
    have hfilter :
        (Finset.range L).filter (fun j ↦ j < J) = Finset.range J := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilter]
  rw [hsum]
  exact CoreEstimate.dyadicXSum_le hA hρ fun j hj ↦ by
    exact (hcut j (hj.trans_le hJL)).mpr hj

end

end CoreBridgeDyadic
end Erdos888

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/CoreBridgeDecomp.lean` -/

/-!
# Extracting the largest prime from a squarefree core

This file is the arithmetic bridge between the dyadic core expression and
`CoreEstimate.squarefreeCorePairSum`.  A nontrivial squarefree core is written
canonically as `c = d * r`, where `r` is its largest prime factor.  The
dyadic representative `rho` of `r` then differs from `r` by a factor at most
two.  The last lemma records the corresponding comparison of the exact real
weights used by the two sums.
-/

namespace Erdos888
namespace CoreBridgeDecomp

noncomputable section

/-- The largest prime factor of a nontrivial core. -/
abbrev largestPrime (c : ℕ) : ℕ := Erdos469.largestPrimeFactor c

/-- The old core remaining after its largest prime factor is removed. -/
def oldCore (c : ℕ) : ℕ := c / largestPrime c

/-- The lower endpoint of the canonical dyadic block containing the largest
prime factor of `c`. -/
def dyadicRepresentative (c : ℕ) : ℕ :=
  2 ^ dyadicIndex (largestPrime c)

lemma largestPrime_spec {c : ℕ} (hc : 1 < c) :
    Erdos469.IsLargestPrimeFactor c (largestPrime c) :=
  Erdos469.largestPrimeFactor_spec hc

lemma largestPrime_prime {c : ℕ} (hc : 1 < c) :
    Nat.Prime (largestPrime c) :=
  (largestPrime_spec hc).prime

lemma largestPrime_dvd {c : ℕ} (hc : 1 < c) : largestPrime c ∣ c :=
  (largestPrime_spec hc).dvd

lemma oldCore_mul_largestPrime {c : ℕ} (hc : 1 < c) :
    oldCore c * largestPrime c = c := by
  exact Nat.div_mul_cancel (largestPrime_dvd hc)

lemma oldCore_pos {c : ℕ} (hc : 1 < c) : 0 < oldCore c := by
  unfold oldCore
  exact Nat.div_pos (Nat.le_of_dvd (by omega) (largestPrime_dvd hc))
    (largestPrime_prime hc).pos

lemma one_le_oldCore {c : ℕ} (hc : 1 < c) : 1 ≤ oldCore c :=
  oldCore_pos hc

lemma oldCore_dvd {c : ℕ} (hc : 1 < c) : oldCore c ∣ c := by
  exact ⟨largestPrime c, oldCore_mul_largestPrime hc |>.symm⟩

lemma oldCore_squarefree {c : ℕ} (hc : 1 < c) (hsf : Squarefree c) :
    Squarefree (oldCore c) :=
  hsf.squarefree_of_dvd (oldCore_dvd hc)

lemma largestPrime_not_dvd_oldCore {c : ℕ} (hc : 1 < c)
    (hsf : Squarefree c) : ¬ largestPrime c ∣ oldCore c := by
  intro hdiv
  have hsquare : largestPrime c ^ 2 ∣ c := by
    obtain ⟨k, hk⟩ := hdiv
    refine ⟨k, ?_⟩
    calc
      c = oldCore c * largestPrime c := (oldCore_mul_largestPrime hc).symm
      _ = (largestPrime c * k) * largestPrime c := by rw [hk]
      _ = largestPrime c ^ 2 * k := by ring
  exact (Nat.squarefree_iff_prime_squarefree.mp hsf _
    (largestPrime_prime hc)) (by simpa [pow_two] using hsquare)

/-- Every prime in the old core is strictly smaller than the extracted
largest prime. -/
lemma primeFactor_oldCore_lt_largestPrime {c p : ℕ} (hc : 1 < c)
    (hsf : Squarefree c) (hp : p ∈ (oldCore c).primeFactors) :
    p < largestPrime c := by
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpd : p ∣ c :=
    (Nat.dvd_of_mem_primeFactors hp).trans (oldCore_dvd hc)
  have hple : p ≤ largestPrime c := (largestPrime_spec hc).2.2 p hpprime hpd
  exact lt_of_le_of_ne hple fun hpr ↦ by
    subst p
    exact largestPrime_not_dvd_oldCore hc hsf
      (Nat.dvd_of_mem_primeFactors hp)

lemma dyadicRepresentative_lt_largestPrime {c : ℕ} (hc : 1 < c) :
    dyadicRepresentative c < largestPrime c := by
  have hm := prime_mem_dyadicPrimeBlock (largestPrime_prime hc)
  exact lower_lt_of_mem_dyadicPrimeBlock hm

lemma dyadicRepresentative_le_largestPrime {c : ℕ} (hc : 1 < c) :
    dyadicRepresentative c ≤ largestPrime c :=
  (dyadicRepresentative_lt_largestPrime hc).le

lemma largestPrime_le_two_mul_dyadicRepresentative {c : ℕ} (hc : 1 < c) :
    largestPrime c ≤ 2 * dyadicRepresentative c := by
  have hm := prime_mem_dyadicPrimeBlock (largestPrime_prime hc)
  have hu := le_upper_of_mem_dyadicPrimeBlock hm
  simpa [dyadicRepresentative, pow_succ, Nat.mul_comm] using hu

/-- Replacing the dyadic representative by the actual largest prime costs
at most the factor four in the cubic size condition. -/
lemma oldCore_mul_largestPrime_pow_three_le_four_mul {c n : ℕ}
    (hc : 1 < c)
    (hsize : c * dyadicRepresentative c ^ 2 ≤ n) :
    oldCore c * largestPrime c ^ 3 ≤ 4 * n := by
  have hrho := largestPrime_le_two_mul_dyadicRepresentative hc
  have hrsq : largestPrime c ^ 2 ≤ 4 * dyadicRepresentative c ^ 2 := by
    nlinarith
  calc
    oldCore c * largestPrime c ^ 3 =
        c * largestPrime c ^ 2 := by
      rw [show largestPrime c ^ 3 = largestPrime c * largestPrime c ^ 2 by ring,
        ← Nat.mul_assoc, oldCore_mul_largestPrime hc]
    _ ≤ c * (4 * dyadicRepresentative c ^ 2) :=
      Nat.mul_le_mul_left c hrsq
    _ = 4 * (c * dyadicRepresentative c ^ 2) := by ring
    _ ≤ 4 * n := Nat.mul_le_mul_left 4 hsize

end

end CoreBridgeDecomp
end Erdos888

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/CoreBridgeReindex.lean` -/

/-!
# Reindexing the dyadic core weight by its largest prime

This file turns the one-variable squarefree-core sum into the pair sum from
`CoreEstimate`.  For a nontrivial squarefree integer `c`, put
`r = largestPrime c` and `d = oldCore c`.  Then `c = d*r`, all prime factors
of `d` are smaller than `r`, and the dyadic size condition implies
`d*r^3 ≤ 4*n`.
-/

namespace Erdos888
namespace CoreBridgeReindex

noncomputable section

open CoreBridgeDecomp

/-- We regularize the first dyadic scale to `2`.  This is harmless in the
block argument (the core is already smooth below the next endpoint), and it
removes the exceptional identity `largestPrime 2 = 2 > 1^2`. -/
def coreRepresentative (c : ℕ) : ℕ :=
  max 2 (dyadicRepresentative c)

/-- Cores which occur in the one-variable dyadic majorant. -/
def reindexableCores (n : ℕ) : Finset ℕ :=
  (Finset.Icc 2 n).filter fun c ↦
    Squarefree c ∧ c * coreRepresentative c ^ 2 ≤ n

/-- The dyadic weight attached to a squarefree core. -/
def dyadicCoreWeight (n c : ℕ) : ℝ :=
  1 / ((c : ℝ) * coreRepresentative c *
    lambda ((n : ℝ) / ((c : ℝ) * coreRepresentative c)))

/-- The complete finite one-variable core sum. -/
def dyadicCoreSum (n : ℕ) : ℝ :=
  ∑ c ∈ reindexableCores n, dyadicCoreWeight n c

/-- The weight of a pair `(r,d)`, with the largest prime written first. -/
def corePairWeight (n : ℕ) (z : ℕ × ℕ) : ℝ :=
  (1 / (z.1 : ℝ) ^ 2) *
    (1 / ((z.2 : ℝ) *
      lambda ((n : ℝ) / ((z.2 : ℝ) * (z.1 : ℝ) ^ 2))))

/-- The canonical equivalence from a constant sigma type to a product. -/
def sigmaNatToProd : (Σ _ : ℕ, ℕ) ↪ ℕ × ℕ where
  toFun z := (z.1, z.2)
  inj' := by
    intro z w h
    cases z
    cases w
    simp only at h
    simp_all

@[simp] lemma sigmaNatToProd_apply (r d : ℕ) :
    sigmaNatToProd ⟨r, d⟩ = (r, d) := rfl

/-- All prime/core pairs occurring in `squarefreeCorePairSum 4 n`. -/
def eligibleCorePairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (((Finset.Icc 2 (4 * n)).filter Nat.Prime).sigma fun r ↦
    CoreFibers.eligibleCores 4 n r).map sigmaNatToProd

lemma oldCore_mul_largestPrime_all (c : ℕ) :
    oldCore c * largestPrime c = c := by
  by_cases hc : 1 < c
  · exact oldCore_mul_largestPrime hc
  · interval_cases c <;>
      simp [oldCore, largestPrime, Erdos469.largestPrimeFactor]

/-- Pair key used after extracting the largest prime factor. -/
def corePairEmbedding : ℕ ↪ ℕ × ℕ where
  toFun c := (largestPrime c, oldCore c)
  inj' := by
    intro c e h
    have hp := congrArg (fun z : ℕ × ℕ ↦ z.2 * z.1) h
    simpa [oldCore_mul_largestPrime_all] using hp

@[simp] lemma corePairEmbedding_apply (c : ℕ) :
    corePairEmbedding c = (largestPrime c, oldCore c) := rfl

@[simp] lemma mem_reindexableCores {n c : ℕ} :
    c ∈ reindexableCores n ↔
      2 ≤ c ∧ c ≤ n ∧ Squarefree c ∧
        c * coreRepresentative c ^ 2 ≤ n := by
  simp [reindexableCores, and_assoc]

@[simp] lemma mem_eligibleCorePairs {n r d : ℕ} :
    (r, d) ∈ eligibleCorePairs n ↔
      2 ≤ r ∧ r ≤ 4 * n ∧ r.Prime ∧ 1 ≤ d ∧
        d ≤ 4 * n / r ^ 3 ∧ Squarefree d ∧
          ∀ p ∈ d.primeFactors, p < r := by
  simp [eligibleCorePairs, CoreFibers.eligibleCores, and_assoc]

/-- The sigma-form pair sum is definitionally the analytic core pair sum. -/
theorem sum_eligibleCorePairs_eq (n : ℕ) :
    (∑ z ∈ eligibleCorePairs n, corePairWeight n z) =
      CoreEstimate.squarefreeCorePairSum 4 n := by
  classical
  rw [eligibleCorePairs, Finset.sum_map, Finset.sum_sigma]
  unfold CoreEstimate.squarefreeCorePairSum
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases hp : r.Prime
  · simp only [hp, if_true]
    rw [CoreFibers.smoothCoreFiber_eq_sum_eligible, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    simp only [sigmaNatToProd_apply]
    unfold corePairWeight CoreEstimate.logWeight
    ring
  · simp [hp]

/-- Extracting the largest prime sends every source core into the `K=4`
pair range. -/
lemma map_reindexableCores_subset (n : ℕ) :
    (reindexableCores n).map corePairEmbedding ⊆ eligibleCorePairs n := by
  intro z hz
  rcases Finset.mem_map.mp hz with ⟨c, hc, rfl⟩
  change (largestPrime c, oldCore c) ∈ eligibleCorePairs n
  have hcm := mem_reindexableCores.mp hc
  have hc1 : 1 < c := by omega
  have hrp := largestPrime_prime hc1
  have hrdvd := largestPrime_dvd hc1
  rw [mem_eligibleCorePairs]
  refine ⟨hrp.two_le, ?_, hrp, one_le_oldCore hc1, ?_,
    oldCore_squarefree hc1 hcm.2.2.1, ?_⟩
  · have hrc : largestPrime c ≤ c := Nat.le_of_dvd (by omega) hrdvd
    omega
  · apply (Nat.le_div_iff_mul_le (pow_pos hrp.pos 3)).2
    apply oldCore_mul_largestPrime_pow_three_le_four_mul hc1
    calc
      c * dyadicRepresentative c ^ 2 ≤ c * coreRepresentative c ^ 2 := by
        apply Nat.mul_le_mul_left
        exact Nat.pow_le_pow_left (Nat.le_max_right 2 (dyadicRepresentative c)) 2
      _ ≤ n := hcm.2.2.2
  · intro p hp
    exact primeFactor_oldCore_lt_largestPrime hc1 hcm.2.2.1 hp

lemma coreRepresentative_two_le (c : ℕ) : 2 ≤ coreRepresentative c := by
  exact Nat.le_max_left _ _

lemma coreRepresentative_pos (c : ℕ) : 0 < coreRepresentative c := by
  exact zero_lt_two.trans_le (coreRepresentative_two_le c)

lemma coreRepresentative_le_largestPrime {c : ℕ} (hc : 1 < c) :
    coreRepresentative c ≤ largestPrime c := by
  rw [coreRepresentative, max_le_iff]
  exact ⟨(largestPrime_prime hc).two_le,
    dyadicRepresentative_le_largestPrime hc⟩

lemma largestPrime_le_two_mul_coreRepresentative {c : ℕ} (hc : 1 < c) :
    largestPrime c ≤ 2 * coreRepresentative c := by
  exact (largestPrime_le_two_mul_dyadicRepresentative hc).trans
    (Nat.mul_le_mul_left 2 (Nat.le_max_right 2 (dyadicRepresentative c)))

lemma largestPrime_le_coreRepresentative_sq {c : ℕ} (hc : 1 < c) :
    largestPrime c ≤ coreRepresentative c ^ 2 := by
  have htwo := coreRepresentative_two_le c
  have h := largestPrime_le_two_mul_coreRepresentative hc
  nlinarith

lemma oldCore_mul_largestPrime_sq_le {c n : ℕ} (hc : 1 < c)
    (hsize : c * coreRepresentative c ^ 2 ≤ n) :
    oldCore c * largestPrime c ^ 2 ≤ n := by
  calc
    oldCore c * largestPrime c ^ 2 = c * largestPrime c := by
      rw [pow_two, ← Nat.mul_assoc, oldCore_mul_largestPrime hc]
    _ ≤ c * coreRepresentative c ^ 2 :=
      Nat.mul_le_mul_left c (largestPrime_le_coreRepresentative_sq hc)
    _ ≤ n := hsize

/-- Pointwise comparison between the regularized dyadic weight and the
largest-prime/old-core weight. -/
theorem dyadicCoreWeight_le_pairWeight {c n : ℕ} (hc : 1 < c)
    (hsize : c * coreRepresentative c ^ 2 ≤ n) :
    dyadicCoreWeight n c ≤
      2 * corePairWeight n (largestPrime c, oldCore c) := by
  have hdposNat := oldCore_pos hc
  have hrposNat := (largestPrime_prime hc).pos
  have hρposNat := coreRepresentative_pos c
  have hdpos : (0 : ℝ) < oldCore c := by exact_mod_cast hdposNat
  have hrpos : (0 : ℝ) < largestPrime c := by exact_mod_cast hrposNat
  have hρpos : (0 : ℝ) < coreRepresentative c := by exact_mod_cast hρposNat
  have htargetNat := oldCore_mul_largestPrime_sq_le hc hsize
  have hleftNat : c * coreRepresentative c ≤ n := by
    calc
      c * coreRepresentative c ≤ c * coreRepresentative c ^ 2 := by
        apply Nat.mul_le_mul_left
        have := coreRepresentative_two_le c
        nlinarith
      _ ≤ n := hsize
  have hleftArg : (1 : ℝ) ≤ (n : ℝ) /
      ((c : ℝ) * coreRepresentative c) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) <
      (c : ℝ) * coreRepresentative c)]
    norm_num
    exact_mod_cast hleftNat
  have hrightArg : (1 : ℝ) ≤ (n : ℝ) /
      ((oldCore c : ℝ) * (largestPrime c : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) <
      (oldCore c : ℝ) * (largestPrime c : ℝ) ^ 2)]
    norm_num
    exact_mod_cast htargetNat
  have hLleft : 0 < lambda ((n : ℝ) /
      ((c : ℝ) * coreRepresentative c)) := lambda_pos hleftArg
  have hLright : 0 < lambda ((n : ℝ) /
      ((oldCore c : ℝ) * (largestPrime c : ℝ) ^ 2)) := lambda_pos hrightArg
  have hdenomNat : c * coreRepresentative c ≤
      oldCore c * largestPrime c ^ 2 := by
    calc
      c * coreRepresentative c =
          oldCore c * largestPrime c * coreRepresentative c := by
        rw [oldCore_mul_largestPrime hc]
      _ ≤ oldCore c * largestPrime c * largestPrime c :=
        Nat.mul_le_mul_left (oldCore c * largestPrime c)
          (coreRepresentative_le_largestPrime hc)
      _ = oldCore c * largestPrime c ^ 2 := by ring
  have hargmono :
      (n : ℝ) / ((oldCore c : ℝ) * (largestPrime c : ℝ) ^ 2) ≤
        (n : ℝ) / ((c : ℝ) * coreRepresentative c) := by
    apply div_le_div_of_nonneg_left (by positivity)
    · positivity
    · exact_mod_cast hdenomNat
  have hLmono : lambda ((n : ℝ) /
      ((oldCore c : ℝ) * (largestPrime c : ℝ) ^ 2)) ≤
      lambda ((n : ℝ) / ((c : ℝ) * coreRepresentative c)) :=
    lambda_mono (by positivity) hargmono
  have hrhoR : (largestPrime c : ℝ) ≤
      2 * coreRepresentative c := by
    exact_mod_cast largestPrime_le_two_mul_coreRepresentative hc
  have hcR : (c : ℝ) = (oldCore c : ℝ) * largestPrime c := by
    exact_mod_cast (oldCore_mul_largestPrime hc).symm
  rw [hcR] at hLleft hLmono
  rw [dyadicCoreWeight, corePairWeight, hcR]
  let L₁ : ℝ := lambda ((n : ℝ) /
    (((oldCore c : ℝ) * largestPrime c) * coreRepresentative c))
  let L₂ : ℝ := lambda ((n : ℝ) /
    ((oldCore c : ℝ) * (largestPrime c : ℝ) ^ 2))
  have hL₁ : 0 < L₁ := by simpa [L₁, mul_assoc] using hLleft
  have hL₂ : 0 < L₂ := by simpa [L₂] using hLright
  have hL₂L₁ : L₂ ≤ L₁ := by simpa [L₁, L₂, hcR] using hLmono
  have hdenomCompare :
      (oldCore c : ℝ) * (largestPrime c : ℝ) ^ 2 * L₂ ≤
        2 * ((oldCore c : ℝ) * largestPrime c *
          coreRepresentative c * L₁) := by
    calc
      (oldCore c : ℝ) * (largestPrime c : ℝ) ^ 2 * L₂ ≤
          (oldCore c : ℝ) * (largestPrime c : ℝ) ^ 2 * L₁ :=
        mul_le_mul_of_nonneg_left hL₂L₁ (by positivity)
      _ = ((oldCore c : ℝ) * largestPrime c * L₁) * largestPrime c := by ring
      _ ≤ ((oldCore c : ℝ) * largestPrime c * L₁) *
          (2 * coreRepresentative c) :=
        mul_le_mul_of_nonneg_left hrhoR (by positivity)
      _ = 2 * ((oldCore c : ℝ) * largestPrime c *
          coreRepresentative c * L₁) := by ring
  have hleftDen : 0 < (oldCore c : ℝ) * largestPrime c *
      coreRepresentative c * L₁ := by positivity
  have hrightDen : 0 < (oldCore c : ℝ) *
      (largestPrime c : ℝ) ^ 2 * L₂ := by positivity
  have hfrac :
      1 / ((oldCore c : ℝ) * largestPrime c *
        coreRepresentative c * L₁) ≤
      2 / ((oldCore c : ℝ) * (largestPrime c : ℝ) ^ 2 * L₂) := by
    rw [div_le_div_iff₀ hleftDen hrightDen]
    simpa using hdenomCompare
  calc
    1 / ((oldCore c : ℝ) * largestPrime c *
        coreRepresentative c * L₁) ≤
      2 / ((oldCore c : ℝ) * (largestPrime c : ℝ) ^ 2 * L₂) := hfrac
    _ = 2 * ((1 / (largestPrime c : ℝ) ^ 2) *
        (1 / ((oldCore c : ℝ) * L₂))) := by
      field_simp

lemma lambda_pos_of_half_le {x : ℝ} (hx : (1 / 2 : ℝ) ≤ x) :
    0 < lambda x := by
  unfold lambda
  apply Real.log_pos
  have he : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  have hmul := mul_le_mul_of_nonneg_left hx hexp.le
  norm_num at hmul ⊢
  nlinarith

lemma corePairWeight_nonneg_of_mem {n : ℕ} {z : ℕ × ℕ}
    (hz : z ∈ eligibleCorePairs n) : 0 ≤ corePairWeight n z := by
  rcases z with ⟨r, d⟩
  rw [mem_eligibleCorePairs] at hz
  have hrpos : 0 < r := by omega
  have hdpos : 0 < d := by omega
  have hsize : d * r ^ 3 ≤ 4 * n :=
    (Nat.le_div_iff_mul_le (pow_pos hrpos 3)).mp hz.2.2.2.2.1
  have htwice : 2 * (d * r ^ 2) ≤ 4 * n := by
    calc
      2 * (d * r ^ 2) = (d * r ^ 2) * 2 := by ring
      _ ≤ (d * r ^ 2) * r := Nat.mul_le_mul_left _ hz.1
      _ = d * r ^ 3 := by ring
      _ ≤ 4 * n := hsize
  have hhalfNat : d * r ^ 2 ≤ 2 * n := by omega
  have hhalf : (1 / 2 : ℝ) ≤ (n : ℝ) /
      ((d : ℝ) * (r : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) * (r : ℝ) ^ 2)]
    have hhalfR : (d : ℝ) * (r : ℝ) ^ 2 ≤ 2 * n := by
      exact_mod_cast hhalfNat
    nlinarith
  have hlog : 0 < lambda ((n : ℝ) /
      ((d : ℝ) * (r : ℝ) ^ 2)) := lambda_pos_of_half_le hhalf
  unfold corePairWeight
  positivity

/-- The one-variable dyadic core sum is absorbed, with the precise
factor-two loss, by the unconditional squarefree core-pair sum. -/
theorem dyadicCoreSum_le (n : ℕ) :
    dyadicCoreSum n ≤ 2 * CoreEstimate.squarefreeCorePairSum 4 n := by
  classical
  calc
    dyadicCoreSum n = ∑ c ∈ reindexableCores n, dyadicCoreWeight n c := rfl
    _ ≤ ∑ c ∈ reindexableCores n,
        2 * corePairWeight n (corePairEmbedding c) := by
      apply Finset.sum_le_sum
      intro c hc
      have hcm := mem_reindexableCores.mp hc
      simpa only [corePairEmbedding_apply] using
        dyadicCoreWeight_le_pairWeight (by omega : 1 < c) hcm.2.2.2
    _ = ∑ z ∈ (reindexableCores n).map corePairEmbedding,
        2 * corePairWeight n z := by
      rw [Finset.sum_map]
    _ ≤ ∑ z ∈ eligibleCorePairs n, 2 * corePairWeight n z := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (map_reindexableCores_subset n)
      intro z hz hnot
      exact mul_nonneg (by norm_num) (corePairWeight_nonneg_of_mem hz)
    _ = 2 * CoreEstimate.squarefreeCorePairSum 4 n := by
      rw [← sum_eligibleCorePairs_eq, Finset.mul_sum]

end
end CoreBridgeReindex
end Erdos888

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/CoreBridgeScale.lean` -/

/-!
# Summing the core weights over the left dyadic scale

The block majorant leaves a finite sum over a squarefree core `c` and a
dyadic exponent `i`.  For `c > 1`, smoothness forces `i` to start at the
dyadic block of the largest prime factor.  The only endpoint exception is
the prime `2`: with the convention `(2^i,2^(i+1)]`, it is not strictly below
the upper endpoint at `i = 0`.  We therefore use the safe starting exponent
`max 1 (dyadicIndex (largestPrime c))`.

After shifting by this exponent, the remaining sum is exactly of the shape
bounded in `CoreBridgeDyadic`.  The resulting safe representative agrees
with `CoreBridgeReindex.coreRepresentative`, so the answer is expressed in
terms of the one-variable sum consumed by the largest-prime reindexing.
-/

namespace Erdos888
namespace CoreBridgeScale

noncomputable section

open CoreBridgeDecomp

/-- The first dyadic exponent at which every prime in a nontrivial core can
be strictly below the upper endpoint.  The `max 1` handles the endpoint
prime `2`. -/
def safeBaseExponent (c : ℕ) : ℕ :=
  max 1 (dyadicIndex (largestPrime c))

/-- The dyadic representative associated to `safeBaseExponent`. -/
def safeRho (c : ℕ) : ℕ := 2 ^ safeBaseExponent c

/-- The weight at a fixed core and left dyadic scale. -/
def scaleWeight (n c i : ℕ) : ℝ :=
  if Squarefree c ∧ c * 2 ^ (2 * i) ≤ n ∧
      ∀ p ∈ c.primeFactors, p < 2 ^ (i + 1) then
    (n : ℝ) /
      ((c : ℝ) * 2 ^ i * lambda ((n : ℝ) / ((c : ℝ) * 2 ^ i)))
  else 0

/-- The finite universal sum of scale weights coming from the block
majorant. -/
def scaleWeightSum (n : ℕ) : ℝ :=
  ∑ c ∈ Finset.Icc 1 n,
    ∑ i ∈ Finset.range (Nat.log 2 n + 1), scaleWeight n c i

lemma safeRho_pos (c : ℕ) : 0 < safeRho c := by
  simp [safeRho]

lemma one_le_safeRho (c : ℕ) : 1 ≤ safeRho c :=
  safeRho_pos c

/-- The safe representative is exactly the regularized representative used
by the largest-prime reindexing. -/
lemma safeRho_eq_coreRepresentative (c : ℕ) :
    safeRho c = CoreBridgeReindex.coreRepresentative c := by
  by_cases hk : dyadicIndex (largestPrime c) = 0
  · simp [safeRho, safeBaseExponent, CoreBridgeReindex.coreRepresentative,
      dyadicRepresentative, hk]
  · have hk1 : 1 ≤ dyadicIndex (largestPrime c) :=
      Nat.one_le_iff_ne_zero.mpr hk
    have hpow : 2 ≤ 2 ^ dyadicIndex (largestPrime c) := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < 2) hk1
    simp [safeRho, safeBaseExponent, CoreBridgeReindex.coreRepresentative,
      dyadicRepresentative, max_eq_right hk1, max_eq_right hpow]

/-- Strict smoothness at scale `i` forces the safe base exponent to be at
most `i`.  In particular, the scale `i = 0` cannot contain the prime `2`,
which is the endpoint issue responsible for `max 1`. -/
lemma safeBaseExponent_le_of_primeFactors_lt {c i : ℕ} (hc : 1 < c)
    (hsmooth : ∀ p ∈ c.primeFactors, p < 2 ^ (i + 1)) :
    safeBaseExponent c ≤ i := by
  have hrmem : largestPrime c ∈ c.primeFactors := by
    exact Nat.mem_primeFactors.mpr
      ⟨largestPrime_prime hc, largestPrime_dvd hc, by omega⟩
  have hrlt := hsmooth (largestPrime c) hrmem
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    subst i
    norm_num at hrlt
    have hrtwo := (largestPrime_prime hc).two_le
    omega
  have hki : dyadicIndex (largestPrime c) ≤ i := by
    by_contra hki
    have hpow : 2 ^ (i + 1) ≤ 2 ^ dyadicIndex (largestPrime c) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hlower := dyadicRepresentative_lt_largestPrime hc
    unfold dyadicRepresentative at hlower
    omega
  exact max_le hi1 hki

lemma scaleWeight_nonneg {n c i : ℕ} : 0 ≤ scaleWeight n c i := by
  unfold scaleWeight
  split_ifs with h
  · have hcpos : 0 < c := by
      by_contra hc
      have : c = 0 := Nat.eq_zero_of_not_pos hc
      subst c
      simp at h
    have hpowpos : 0 < 2 ^ i := by positivity
    have hdenNat : c * 2 ^ i ≤ n := by
      calc
        c * 2 ^ i ≤ c * 2 ^ (2 * i) := by
          apply Nat.mul_le_mul_left
          exact Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ n := h.2.1
    have harg : (1 : ℝ) ≤ (n : ℝ) / ((c : ℝ) * 2 ^ i) := by
      rw [le_div_iff₀]
      · norm_num
        exact_mod_cast hdenNat
      · positivity
    have hlam : 0 < lambda ((n : ℝ) / ((c : ℝ) * 2 ^ i)) :=
      lambda_pos harg
    positivity
  · exact le_rfl

/-- The contribution of the trivial core is precisely the dyadic `X`-sum
with `rho = 1`. -/
lemma scaleWeight_one_eq (n : ℕ) :
    (∑ i ∈ Finset.range (Nat.log 2 n + 1), scaleWeight n 1 i) =
      (n : ℝ) * CoreBridgeDyadic.admissibleDyadicXSum
        (n : ℝ) 1 (Nat.log 2 n + 1) := by
  unfold CoreBridgeDyadic.admissibleDyadicXSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_range] at hi
  have hpow : (2 : ℝ) ^ (2 * i) = ((2 : ℝ) ^ i) ^ 2 := by ring
  by_cases hsize : 2 ^ (2 * i) ≤ n
  · have hsizeR : ((2 : ℝ) ^ i) ^ 2 * 1 ≤ (n : ℝ) := by
      norm_num [← hpow]
      exact_mod_cast hsize
    rw [scaleWeight, if_pos (by simpa using hsize), if_pos hsizeR]
    norm_num
    ring
  · have hsizeR : ¬((2 : ℝ) ^ i) ^ 2 * 1 ≤ (n : ℝ) := by
      norm_num [← hpow]
      have hlt : n < 2 ^ (2 * i) := by omega
      exact_mod_cast hlt
    rw [scaleWeight, if_neg (by simpa using hsize), if_neg hsizeR]
    ring

/-- The trivial-core contribution has the expected `4 n / lambda n`
bound. -/
lemma scaleWeight_one_le {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ Finset.range (Nat.log 2 n + 1), scaleWeight n 1 i) ≤
      4 * (n : ℝ) / lambda (n : ℝ) := by
  rw [scaleWeight_one_eq]
  calc
    (n : ℝ) * CoreBridgeDyadic.admissibleDyadicXSum
        (n : ℝ) 1 (Nat.log 2 n + 1) ≤
        (n : ℝ) * (4 / (1 * lambda (n : ℝ))) := by
      exact mul_le_mul_of_nonneg_left
        (CoreBridgeDyadic.admissibleDyadicXSum_le
          (by exact_mod_cast hn) (by norm_num)) (by positivity)
    _ = 4 * (n : ℝ) / lambda (n : ℝ) := by ring

/-- A scale admitted for a nontrivial core forces that core into the safe
finite set used by `dyadicCoreSum`. -/
lemma mem_reindexableCores_of_scaleWeight_ne_zero {n c i : ℕ}
    (hc2 : 2 ≤ c) (hcn : c ≤ n) (hi : scaleWeight n c i ≠ 0) :
    c ∈ CoreBridgeReindex.reindexableCores n := by
  unfold scaleWeight at hi
  split_ifs at hi with h
  · rw [CoreBridgeReindex.mem_reindexableCores]
    refine ⟨hc2, hcn, h.1, ?_⟩
    have hb := safeBaseExponent_le_of_primeFactors_lt (by omega) h.2.2
    have hpow : safeRho c ≤ 2 ^ i := by
      unfold safeRho
      exact Nat.pow_le_pow_right (by omega) hb
    rw [← safeRho_eq_coreRepresentative]
    calc
      c * safeRho c ^ 2 ≤ c * (2 ^ i) ^ 2 := by gcongr
      _ = c * 2 ^ (2 * i) := by
        rw [show 2 * i = i * 2 by omega, pow_mul]
      _ ≤ n := h.2.1
  · exact (hi rfl).elim

/-- For a fixed nontrivial core, shifting by `safeBaseExponent` turns the
remaining finite sum into a filtered dyadic `X`-sum. -/
lemma scaleWeight_core_le_admissible {n c : ℕ}
    (hc : c ∈ CoreBridgeReindex.reindexableCores n) :
    (∑ i ∈ Finset.range (Nat.log 2 n + 1), scaleWeight n c i) ≤
      ((n : ℝ) / c) *
        CoreBridgeDyadic.admissibleDyadicXSum
          ((n : ℝ) / ((c : ℝ) * safeRho c)) (safeRho c : ℝ)
          (Nat.log 2 n + 1 - safeBaseExponent c) := by
  classical
  let L := Nat.log 2 n + 1
  let b := safeBaseExponent c
  let ρ := safeRho c
  have hcm := CoreBridgeReindex.mem_reindexableCores.mp hc
  have hc1 : 1 < c := by omega
  have hρpos : 0 < ρ := by simpa [ρ] using safeRho_pos c
  have hρRpos : (0 : ℝ) < ρ := by exact_mod_cast hρpos
  have hcRpos : (0 : ℝ) < c := by positivity
  have hremove :
      (∑ i ∈ Finset.range L, scaleWeight n c i) =
        ∑ i ∈ Finset.Ico b L, scaleWeight n c i := by
    symm
    apply Finset.sum_subset
    · intro i hi
      simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢
      exact hi.2
    · intro i hiRange hiNot
      simp only [Finset.mem_range] at hiRange
      have hib : i < b := by
        simp only [Finset.mem_Ico, not_and] at hiNot
        by_contra h
        have hbi : b ≤ i := Nat.le_of_not_gt h
        exact hiNot hbi hiRange
      unfold scaleWeight
      split_ifs with h
      · exact (not_le_of_gt hib
          (safeBaseExponent_le_of_primeFactors_lt hc1 h.2.2)).elim
      · rfl
  rw [hremove, Finset.sum_Ico_eq_sum_range]
  unfold CoreBridgeDyadic.admissibleDyadicXSum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  simp only [Finset.mem_range] at hj
  have hρeq : ρ = 2 ^ b := by simp [ρ, b, safeRho]
  have hpowNat : 2 ^ (b + j) = ρ * 2 ^ j := by
    rw [hρeq, pow_add]
  have hpowR : (2 : ℝ) ^ (b + j) = (ρ : ℝ) * (2 : ℝ) ^ j := by
    exact_mod_cast hpowNat
  by_cases hmain : Squarefree c ∧ c * 2 ^ (2 * (b + j)) ≤ n ∧
      ∀ p ∈ c.primeFactors, p < 2 ^ (b + j + 1)
  · have hfilter : ((2 : ℝ) ^ j) ^ 2 * (ρ : ℝ) ≤
        (n : ℝ) / ((c : ℝ) * ρ) := by
      rw [le_div_iff₀ (mul_pos hcRpos hρRpos)]
      have hcast :
          ((c * 2 ^ (2 * (b + j)) : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hmain.2.1
      norm_num at hcast ⊢
      rw [show (2 : ℝ) ^ (2 * (b + j)) =
          (((2 : ℝ) ^ b) * (2 : ℝ) ^ j) ^ 2 by
        rw [show 2 * (b + j) = (b + j) * 2 by omega, pow_mul, pow_add]] at hcast
      have hρcast : (ρ : ℝ) = (2 : ℝ) ^ b := by exact_mod_cast hρeq
      rw [← hρcast] at hcast
      nlinarith
    rw [scaleWeight, if_pos hmain, if_pos hfilter]
    have harg :
        (n : ℝ) / ((c : ℝ) * (2 : ℝ) ^ (b + j)) =
          ((n : ℝ) / ((c : ℝ) * ρ)) / (2 : ℝ) ^ j := by
      rw [hpowR]
      field_simp
    rw [harg, hpowR]
    dsimp [ρ]
    have hAone : (1 : ℝ) ≤
        ((n : ℝ) / ((c : ℝ) * safeRho c)) / (2 : ℝ) ^ j := by
      rw [le_div_iff₀ (by positivity)]
      calc
        (1 : ℝ) * (2 : ℝ) ^ j = (2 : ℝ) ^ j * 1 := by ring
        _ ≤ ((2 : ℝ) ^ j) ^ 2 * (safeRho c : ℝ) := by
          have hjone : (1 : ℝ) ≤ (2 : ℝ) ^ j :=
            one_le_pow₀ (by norm_num)
          have hρone : (1 : ℝ) ≤ safeRho c := by
            exact_mod_cast one_le_safeRho c
          nlinarith
        _ ≤ (n : ℝ) / ((c : ℝ) * safeRho c) := by
          simpa [ρ] using hfilter
    have hlam : lambda (((n : ℝ) / ((c : ℝ) * safeRho c)) /
        (2 : ℝ) ^ j) ≠ 0 := (lambda_pos hAone).ne'
    field_simp [hlam]
    apply le_refl
  · rw [scaleWeight, if_neg hmain]
    split_ifs with hfilter
    · have hAone : (1 : ℝ) ≤
          ((n : ℝ) / ((c : ℝ) * ρ)) / (2 : ℝ) ^ j := by
        rw [le_div_iff₀ (by positivity)]
        calc
          (1 : ℝ) * (2 : ℝ) ^ j = (2 : ℝ) ^ j * 1 := by ring
          _ ≤ ((2 : ℝ) ^ j) ^ 2 * (ρ : ℝ) := by
            have hjone : (1 : ℝ) ≤ (2 : ℝ) ^ j :=
              one_le_pow₀ (by norm_num)
            have hρone : (1 : ℝ) ≤ ρ := by exact_mod_cast one_le_safeRho c
            nlinarith
          _ ≤ (n : ℝ) / ((c : ℝ) * ρ) := hfilter
      have hlam := lambda_pos hAone
      dsimp [ρ] at hfilter hAone hlam ⊢
      positivity
    · simp

/-- The contribution of a fixed nontrivial core is bounded by four times
its term in `dyadicCoreSum`. -/
lemma scaleWeight_core_le {n c : ℕ}
    (hc : c ∈ CoreBridgeReindex.reindexableCores n) :
    (∑ i ∈ Finset.range (Nat.log 2 n + 1), scaleWeight n c i) ≤
      4 * (n : ℝ) * CoreBridgeReindex.dyadicCoreWeight n c := by
  have hcm := CoreBridgeReindex.mem_reindexableCores.mp hc
  have hρpos : (0 : ℝ) < safeRho c := by
    exact_mod_cast safeRho_pos c
  have hcpos : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hsize : c * safeRho c ^ 2 ≤ n := by
    rw [safeRho_eq_coreRepresentative]
    exact hcm.2.2.2
  have hcρ : c * safeRho c ≤ n := by
    calc
      c * safeRho c ≤ c * safeRho c ^ 2 := by
        gcongr
        rw [pow_two]
        exact Nat.le_mul_of_pos_left _ (safeRho_pos c)
      _ ≤ n := hsize
  have hA : (1 : ℝ) ≤ (n : ℝ) / ((c : ℝ) * safeRho c) := by
    rw [le_div_iff₀ (mul_pos hcpos hρpos)]
    norm_num
    exact_mod_cast hcρ
  calc
    (∑ i ∈ Finset.range (Nat.log 2 n + 1), scaleWeight n c i) ≤
        ((n : ℝ) / c) *
          CoreBridgeDyadic.admissibleDyadicXSum
            ((n : ℝ) / ((c : ℝ) * safeRho c)) (safeRho c : ℝ)
            (Nat.log 2 n + 1 - safeBaseExponent c) :=
      scaleWeight_core_le_admissible hc
    _ ≤ ((n : ℝ) / c) *
        (4 / ((safeRho c : ℝ) *
          lambda ((n : ℝ) / ((c : ℝ) * safeRho c)))) := by
      exact mul_le_mul_of_nonneg_left
        (CoreBridgeDyadic.admissibleDyadicXSum_le hA
          (by exact_mod_cast one_le_safeRho c)) (by positivity)
    _ = 4 * (n : ℝ) * CoreBridgeReindex.dyadicCoreWeight n c := by
      unfold CoreBridgeReindex.dyadicCoreWeight
      rw [← safeRho_eq_coreRepresentative]
      ring

/-- Strong finite scale-sum estimate.  The constant `4` in front of the
nontrivial-core sum is stronger than the factor `8` needed downstream. -/
theorem scaleWeightSum_le {n : ℕ} (hn : 1 ≤ n) :
    scaleWeightSum n ≤
      4 * (n : ℝ) / lambda (n : ℝ) +
        4 * (n : ℝ) * CoreBridgeReindex.dyadicCoreSum n := by
  classical
  have hIcc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext c
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  unfold scaleWeightSum
  rw [hIcc, Finset.sum_insert (by simp)]
  calc
    (∑ i ∈ Finset.range (Nat.log 2 n + 1), scaleWeight n 1 i) +
        ∑ c ∈ Finset.Icc 2 n,
          ∑ i ∈ Finset.range (Nat.log 2 n + 1), scaleWeight n c i ≤
        4 * (n : ℝ) / lambda (n : ℝ) +
          ∑ c ∈ Finset.Icc 2 n,
            if c ∈ CoreBridgeReindex.reindexableCores n then
              4 * (n : ℝ) * CoreBridgeReindex.dyadicCoreWeight n c
            else 0 := by
      apply add_le_add (scaleWeight_one_le hn)
      apply Finset.sum_le_sum
      intro c hc
      by_cases hm : c ∈ CoreBridgeReindex.reindexableCores n
      · simp only [hm, if_true]
        exact scaleWeight_core_le hm
      · simp only [hm, if_false]
        apply Finset.sum_nonpos
        intro i hi
        have hz : scaleWeight n c i = 0 := by
          by_contra hne
          exact hm (mem_reindexableCores_of_scaleWeight_ne_zero
            (Finset.mem_Icc.mp hc).1 (Finset.mem_Icc.mp hc).2 hne)
        rw [hz]
    _ = 4 * (n : ℝ) / lambda (n : ℝ) +
        4 * (n : ℝ) * CoreBridgeReindex.dyadicCoreSum n := by
      congr 1
      rw [CoreBridgeReindex.dyadicCoreSum, Finset.mul_sum]
      rw [← Finset.sum_filter]
      apply Finset.sum_congr
      · ext c
        simp [CoreBridgeReindex.reindexableCores]
      · intro c hc
        rfl

end

end CoreBridgeScale
end Erdos888

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/CoreBridge.lean` -/

section
/-!
# The linear core term in the squarefree block estimate

This file bridges the exact, set-dependent dyadic block cover to the
unconditional squarefree-core sum.  The summand is the linear term
`2 T(i,j) N(j)` in the coloured Kővári--Sós--Turán estimate.  Only the
canonical occupied blocks are summed; in particular every index pair
satisfies `i ≤ j`.
-/

open _root_.Filter _root_.Asymptotics
namespace Erdos888
namespace CoreBridge

noncomputable section

/-- The disjoint-union prime estimate collapses the right-block sum.  The
constant is uniform in the ambient parameter, the core, and both dyadic
indices. -/
theorem exists_forall_regroupedCoreSum_le_scaleWeightSum :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      CoreBridgeBlocks.regroupedCoreSum n ≤
        C * CoreBridgeScale.scaleWeightSum n := by
  obtain ⟨C, hCpos, hC⟩ :=
    CoreBridgePrime.exists_forall_sum_card_dyadicPrimeBlock_le_real_scale
  refine ⟨2 * C, mul_pos (by norm_num) hCpos, fun n ↦ ?_⟩
  unfold CoreBridgeBlocks.regroupedCoreSum
  calc
    (∑ i ∈ CoreBridgeBlocks.coreScaleIndexSet n,
        ∑ c ∈ CoreBridgeBlocks.coreScaleCoreSet n i,
          2 * ∑ j ∈ CoreBridgeBlocks.rightIndexSet n i c,
            ((dyadicPrimeBlock j).card : ℝ)) ≤
        ∑ i ∈ CoreBridgeBlocks.coreScaleIndexSet n,
          ∑ c ∈ CoreBridgeBlocks.coreScaleCoreSet n i,
            (2 * C) * CoreBridgeScale.scaleWeight n c i := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro c hc
      have hcData := CoreBridgeBlocks.mem_coreScaleCoreSet.mp hc
      have hcpos : 0 < c := by omega
      have hXpos : 0 < 2 ^ i := by positivity
      have hden : c * 2 ^ i ≤ n := by
        calc
          c * 2 ^ i ≤ c * 2 ^ (2 * i) := by
            apply Nat.mul_le_mul_left
            exact Nat.pow_le_pow_right (by omega) (by omega)
          _ ≤ n := hcData.2.2.2.1
      have hquot : 1 ≤ n / (c * 2 ^ i) := by
        exact (Nat.le_div_iff_mul_le (Nat.mul_pos hcpos hXpos)).2
          (by simpa using hden)
      have hroom : ∀ j ∈ CoreBridgeBlocks.rightIndexSet n i c,
          c * 2 ^ i * 2 ^ j ≤ n := by
        intro j hj
        exact (CoreBridgeBlocks.mem_rightIndexSet.mp hj).2.2
      have hp := hC (CoreBridgeBlocks.rightIndexSet n i c) c (2 ^ i) n
        hcpos hXpos hquot hroom
      calc
        2 * ∑ j ∈ CoreBridgeBlocks.rightIndexSet n i c,
            ((dyadicPrimeBlock j).card : ℝ) ≤
            2 * (C * (((n : ℝ) / ((c : ℝ) * (2 ^ i : ℕ))) /
              lambda ((n : ℝ) / ((c : ℝ) * (2 ^ i : ℕ))))) := by
          gcongr
        _ = (2 * C) * CoreBridgeScale.scaleWeight n c i := by
          rw [CoreBridgeScale.scaleWeight, if_pos]
          · norm_num
            ring
          · exact ⟨hcData.2.2.1, hcData.2.2.2.1, hcData.2.2.2.2⟩
    _ = (2 * C) * CoreBridgeScale.scaleWeightSum n := by
      simp_rw [← Finset.mul_sum]
      congr 1
      rw [CoreBridgeScale.scaleWeightSum, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      unfold CoreBridgeBlocks.coreScaleCoreSet
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro c hc
      unfold CoreBridgeScale.scaleWeight
      split_ifs <;> rfl

/-- The set-independent triangular `2 T N` sum used by the final assembly is
exactly the same finite triple sum as `regroupedCoreSum`. -/
theorem universalCoreTerm_eq_regroupedCoreSum (n : ℕ) :
    universalCoreTerm n = CoreBridgeBlocks.regroupedCoreSum n := by
  rw [← CoreBridgeBlocks.scalePairCoreSum_eq_regroupedCoreSum]
  unfold universalCoreTerm triangularBlockIndices
  rw [Finset.sum_filter]
  unfold CoreBridgeBlocks.scalePairCoreSum
  apply Finset.sum_congr rfl
  intro ij hij
  have hi := (Finset.mem_product.mp hij).1
  have hj := (Finset.mem_product.mp hij).2
  change (if ij.1 ≤ ij.2 then
      2 * ((blockCoreCandidates n ij.1 ij.2).card : ℝ) *
        ((dyadicPrimeBlock ij.2).card : ℝ)
    else 0) =
      ∑ _c ∈ (CoreBridgeBlocks.coreScaleCoreSet n ij.1).filter
          (fun c ↦ ij.2 ∈ CoreBridgeBlocks.rightIndexSet n ij.1 c),
        2 * ((dyadicPrimeBlock ij.2).card : ℝ)
  by_cases hord : ij.1 ≤ ij.2
  · rw [if_pos hord]
    have hsets : blockCoreCandidates n ij.1 ij.2 =
        (CoreBridgeBlocks.coreScaleCoreSet n ij.1).filter
          (fun c ↦ ij.2 ∈ CoreBridgeBlocks.rightIndexSet n ij.1 c) := by
      ext c
      rw [mem_blockCoreCandidates, Finset.mem_filter,
        CoreBridgeBlocks.mem_coreScaleCoreSet,
        CoreBridgeBlocks.mem_rightIndexSet]
      have hi' : ij.1 < Nat.log 2 n + 1 := by
        simpa [CoreBridgeBlocks.coreScaleIndexSet] using hi
      have hj' : ij.2 < Nat.log 2 n + 1 := by
        simpa [CoreBridgeBlocks.coreScaleIndexSet] using hj
      constructor
      · rintro ⟨hc1, hcn, _hord, hsf, hsize, hsmooth⟩
        refine ⟨⟨hc1, hcn, hsf, ?_, hsmooth⟩, hj', hord, hsize⟩
        have hpow : 2 ^ ij.1 ≤ 2 ^ ij.2 :=
          Nat.pow_le_pow_right (by norm_num) hord
        calc
          c * 2 ^ (2 * ij.1) = c * 2 ^ ij.1 * 2 ^ ij.1 := by
            rw [show 2 * ij.1 = ij.1 + ij.1 by omega, pow_add, mul_assoc]
          _ ≤ c * 2 ^ ij.1 * 2 ^ ij.2 :=
            Nat.mul_le_mul_left (c * 2 ^ ij.1) hpow
          _ ≤ n := hsize
      · rintro ⟨⟨hc1, hcn, hsf, _hsquare, hsmooth⟩,
          _hj, _hord, hsize⟩
        exact ⟨hc1, hcn, hord, hsf, hsize, hsmooth⟩
    rw [← hsets]
    simp
    ring
  · rw [if_neg hord]
    have hempty : (CoreBridgeBlocks.coreScaleCoreSet n ij.1).filter
        (fun c ↦ ij.2 ∈ CoreBridgeBlocks.rightIndexSet n ij.1 c) = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨c, hc⟩
      exact hord (CoreBridgeBlocks.mem_rightIndexSet.mp
        (Finset.mem_filter.mp hc).2).2.1
    rw [hempty]
    simp

/-- The scale of the unconditional core-pair estimate, before the harmless
extra `log log n` factor in the final comparison function. -/
def coreScale (n : ℕ) : ℝ := (n : ℝ) / lambda (n : ℝ)

/-- `n / lambda(n)` is smaller than the target comparison scale once
`log log n ≥ 1`. -/
theorem coreScale_isBigO_scale : coreScale =O[atTop] scale := by
  refine IsBigO.of_bound 2 ?_
  have hlog := (Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hloglog := (Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop 1
  filter_upwards [hlog, hloglog, eventually_ge_atTop 1] with n hnlog hnloglog hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlam : 0 < lambda (n : ℝ) := lambda_pos (by exact_mod_cast hn)
  have hrealLog : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hnlog
  have hlam_ge : Real.log (n : ℝ) ≤ lambda (n : ℝ) := by
    rw [lambda_eq_one_add_log hnpos.ne']
    linarith
  have hcore : 0 ≤ coreScale n := div_nonneg hnpos.le hlam.le
  have hscale : 0 ≤ scale n := by
    rw [scale]
    positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hcore,
    abs_of_nonneg hscale]
  calc
    coreScale n = (n : ℝ) / lambda (n : ℝ) := rfl
    _ ≤ (n : ℝ) / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_left hnpos.le hrealLog hlam_ge
    _ ≤ scale n := by
      rw [scale]
      have hnloglog0 : 0 ≤ Real.log (Real.log (n : ℝ)) :=
        zero_le_one.trans hnloglog
      calc
        (n : ℝ) / Real.log (n : ℝ) =
            ((n : ℝ) / Real.log (n : ℝ)) * 1 := by ring
        _ ≤ ((n : ℝ) / Real.log (n : ℝ)) *
            Real.log (Real.log (n : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hnloglog
            (div_nonneg hnpos.le hrealLog.le)
        _ = (n : ℝ) * Real.log (Real.log (n : ℝ)) /
            Real.log (n : ℝ) := by ring
    _ ≤ 2 * scale n := by linarith

/-- The analytic majorant after separating the core `c = 1` and writing
every nontrivial squarefree core as `c = d r`, with `r` its largest prime
factor.  The fixed constant `4` accommodates the factor-two dyadic endpoint
loss in `r < 2X`. -/
def corePairMajorant (n : ℕ) : ℝ :=
  coreScale n + (n : ℝ) * CoreEstimate.squarefreeCorePairSum 4 n

theorem corePairMajorant_isBigO_coreScale :
    corePairMajorant =O[atTop] coreScale := by
  have hpair := CoreFibers.squarefreeCorePairSum_isBigO 4 (by omega)
  have hmul' :
      (fun n : ℕ ↦ (n : ℝ) * CoreEstimate.squarefreeCorePairSum 4 n)
        =O[atTop] coreScale := by
    obtain ⟨C, hC⟩ := hpair.bound
    refine IsBigO.of_bound C ?_
    filter_upwards [hC] with n hn
    calc
      ‖(n : ℝ) * CoreEstimate.squarefreeCorePairSum 4 n‖ =
          ‖(n : ℝ)‖ * ‖CoreEstimate.squarefreeCorePairSum 4 n‖ :=
        norm_mul _ _
      _ ≤ ‖(n : ℝ)‖ *
          (C * ‖1 / CoreEstimate.logWeight (n : ℝ)‖) :=
        mul_le_mul_of_nonneg_left hn (norm_nonneg _)
      _ = C * ‖coreScale n‖ := by
        simp only [coreScale, CoreEstimate.logWeight,
          div_eq_mul_inv, norm_mul, one_mul]
        ring
  exact (isBigO_refl coreScale atTop).add hmul'

theorem corePairMajorant_isBigO_scale :
    corePairMajorant =O[atTop] scale :=
  corePairMajorant_isBigO_coreScale.trans coreScale_isBigO_scale

theorem squarefreeCorePairSum_four_nonneg (n : ℕ) :
    0 ≤ CoreEstimate.squarefreeCorePairSum 4 n := by
  rw [← CoreBridgeReindex.sum_eligibleCorePairs_eq]
  exact Finset.sum_nonneg fun z hz ↦
    CoreBridgeReindex.corePairWeight_nonneg_of_mem hz

theorem coreScale_nonneg (n : ℕ) : 0 ≤ coreScale n := by
  obtain rfl | hn := n.eq_zero_or_pos
  · simp [coreScale, lambda]
  · exact div_nonneg (by positivity)
      (lambda_pos (by exact_mod_cast hn)).le

theorem corePairMajorant_nonneg (n : ℕ) : 0 ≤ corePairMajorant n := by
  exact add_nonneg (coreScale_nonneg n)
    (mul_nonneg (by positivity) (squarefreeCorePairSum_four_nonneg n))

theorem scaleWeightSum_nonneg (n : ℕ) :
    0 ≤ CoreBridgeScale.scaleWeightSum n := by
  unfold CoreBridgeScale.scaleWeightSum
  exact Finset.sum_nonneg fun c hc ↦
    Finset.sum_nonneg fun i hi ↦ CoreBridgeScale.scaleWeight_nonneg

/-- The right-prime disjoint-union estimate, packaged as a Big-O relation. -/
theorem regroupedCoreSum_isBigO_scaleWeightSum :
    CoreBridgeBlocks.regroupedCoreSum =O[atTop]
      CoreBridgeScale.scaleWeightSum := by
  obtain ⟨C, hCpos, hC⟩ :=
    exists_forall_regroupedCoreSum_le_scaleWeightSum
  refine IsBigO.of_bound C (Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_of_nonneg (by
      unfold CoreBridgeBlocks.regroupedCoreSum
      positivity),
    Real.norm_of_nonneg (scaleWeightSum_nonneg n)]
  exact hC n

/-- The dyadic `X`-sum and largest-prime reindexing absorb the complete
scale-weight sum into the unconditional core-pair majorant. -/
theorem scaleWeightSum_isBigO_corePairMajorant :
    CoreBridgeScale.scaleWeightSum =O[atTop] corePairMajorant := by
  refine IsBigO.of_bound 8 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hscale := CoreBridgeScale.scaleWeightSum_le hn
  have hreindex := CoreBridgeReindex.dyadicCoreSum_le n
  have hmul :
      4 * (n : ℝ) * CoreBridgeReindex.dyadicCoreSum n ≤
        8 * (n : ℝ) * CoreEstimate.squarefreeCorePairSum 4 n := by
    calc
      4 * (n : ℝ) * CoreBridgeReindex.dyadicCoreSum n ≤
          4 * (n : ℝ) *
            (2 * CoreEstimate.squarefreeCorePairSum 4 n) :=
        mul_le_mul_of_nonneg_left hreindex (by positivity)
      _ = 8 * (n : ℝ) * CoreEstimate.squarefreeCorePairSum 4 n := by ring
  have hpoint : CoreBridgeScale.scaleWeightSum n ≤
      8 * corePairMajorant n := by
    calc
      CoreBridgeScale.scaleWeightSum n ≤
          4 * coreScale n +
            4 * (n : ℝ) * CoreBridgeReindex.dyadicCoreSum n := by
        rw [coreScale]
        convert hscale using 1
        ring
      _ ≤ 4 * coreScale n +
          8 * (n : ℝ) * CoreEstimate.squarefreeCorePairSum 4 n :=
        add_le_add le_rfl hmul
      _ ≤ 8 * corePairMajorant n := by
        unfold corePairMajorant
        have hc := coreScale_nonneg n
        have hp : 0 ≤ (n : ℝ) * CoreEstimate.squarefreeCorePairSum 4 n :=
          mul_nonneg (Nat.cast_nonneg _)
          (squarefreeCorePairSum_four_nonneg n)
        nlinarith
  rw [Real.norm_of_nonneg (scaleWeightSum_nonneg n),
    Real.norm_of_nonneg (corePairMajorant_nonneg n)]
  exact hpoint

theorem regroupedCoreSum_isBigO_scale :
    CoreBridgeBlocks.regroupedCoreSum =O[atTop] scale :=
  regroupedCoreSum_isBigO_scaleWeightSum.trans
    (scaleWeightSum_isBigO_corePairMajorant.trans
      corePairMajorant_isBigO_scale)

/-- Unconditional analytic estimate for the exact universal `S₂` term
consumed by the upper-bound assembly. -/
theorem universalCoreTerm_isBigO_scale :
    universalCoreTerm =O[atTop] scale := by
  rw [show universalCoreTerm = CoreBridgeBlocks.regroupedCoreSum from
    funext universalCoreTerm_eq_regroupedCoreSum]
  exact regroupedCoreSum_isBigO_scale

end
end CoreBridge
end Erdos888

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/RectangleTerm.lean` -/

section
/-!
# Erdős Problem 888: the dyadic rectangle term

The rectangle term in the coloured-graph estimate is first bounded blockwise
using `T(X,Y) ≤ n/(XY)`.  After summing the inner dyadic variable by a
geometric-series estimate, what remains at the scale `n = 2 ^ J` is

`2 ^ J * ∑ i ≤ J, 1 / ((i+1) * (J-i+1))`.

This file packages that exponent-indexed finite sum as `rectangleTerm`.  The
exact convolution identity from `DyadicSums` proves an explicit
`2 ^ J * log J / J` bound.  We then compare this expression, with all
constants and small-value issues accounted for, to the original Erdős 888
scale evaluated at `2 ^ J`.  Thus `rectangleTerm_isBigO_dyadicScale` is the
finite-sum form of the estimate `S₁ ≪ n log log n / log n`.
-/

open _root_.Filter
namespace Erdos888
namespace RectangleTerm

/-- The finite exponent-indexed majorant for the rectangle contribution at
the ambient dyadic scale `2 ^ J`. -/
noncomputable def rectangleTerm (J : ℕ) : ℝ :=
  (2 : ℝ) ^ J * DyadicSums.harmonicConvolution J

/-- The elementary dyadic `n log log n / log n` benchmark.  Under
`n = 2 ^ J`, this is, up to fixed constants, precisely
`n * log (log n) / log n`. -/
noncomputable def dyadicRectangleBenchmark (J : ℕ) : ℝ :=
  (2 : ℝ) ^ J * (1 + Real.log (J + 1)) / (J + 2)

/-- The exponent-indexed rectangle contribution is at most twice the
standard dyadic benchmark. -/
theorem rectangleTerm_le_benchmark (J : ℕ) :
    rectangleTerm J ≤ 2 * dyadicRectangleBenchmark J := by
  unfold rectangleTerm dyadicRectangleBenchmark
  have hpow : 0 ≤ (2 : ℝ) ^ J := by positivity
  calc
    (2 : ℝ) ^ J * DyadicSums.harmonicConvolution J ≤
        (2 : ℝ) ^ J *
          (2 * (1 + Real.log (J + 1 : ℕ)) / (J + 2 : ℕ)) :=
      mul_le_mul_of_nonneg_left (DyadicSums.harmonicConvolution_le_log J) hpow
    _ = 2 * ((2 : ℝ) ^ J * (1 + Real.log (J + 1 : ℕ)) /
          (J + 2 : ℕ)) := by
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      ring
    _ = 2 * dyadicRectangleBenchmark J := by
      simp only [dyadicRectangleBenchmark, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]

/-- On dyadic arguments, the elementary benchmark is eventually bounded by
four times the exact comparison scale in the statement of Problem 888. -/
theorem eventually_dyadicRectangleBenchmark_le_scale :
    ∀ᶠ J : ℕ in atTop,
      dyadicRectangleBenchmark J ≤ 4 * scale (2 ^ J) := by
  have hlog2pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog2le : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  have hlogJ : Tendsto (fun J : ℕ ↦ Real.log (J : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards
      [hlogJ.eventually (eventually_ge_atTop
        (max 2 (-2 * Real.log (Real.log (2 : ℝ)))))]
      with J hJ
  have hJlog2 : 2 ≤ Real.log (J : ℝ) := le_trans (le_max_left _ _) hJ
  have hJlogc : -2 * Real.log (Real.log (2 : ℝ)) ≤
      Real.log (J : ℝ) := le_trans (le_max_right _ _) hJ
  have hJnat : 1 ≤ J := by
    by_contra h
    have hJ0 : J = 0 := by omega
    subst J
    norm_num at hJlog2
  have hJone : (1 : ℝ) ≤ J := by exact_mod_cast hJnat
  have hJpos : (0 : ℝ) < J := lt_of_lt_of_le zero_lt_one hJone
  have hJ1pos : (0 : ℝ) < J + 1 := by positivity
  have htwoJpos : (0 : ℝ) < 2 * J := mul_pos (by norm_num) hJpos
  have hJ1le : (J : ℝ) + 1 ≤ 2 * J := by linarith
  have hlogJ1 : Real.log ((J : ℝ) + 1) ≤ Real.log (2 * J) :=
    Real.strictMonoOn_log.monotoneOn hJ1pos htwoJpos hJ1le
  have hlogJ1' : 1 + Real.log ((J : ℝ) + 1) ≤
      2 * Real.log (J : ℝ) := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hJpos.ne'] at hlogJ1
    linarith
  have hden : (J : ℝ) * Real.log 2 ≤ J := by nlinarith
  have hdenpos : 0 < (J : ℝ) * Real.log 2 := mul_pos hJpos hlog2pos
  have hnumpos : 0 ≤ (1 / 2 : ℝ) * Real.log (J : ℝ) := by
    positivity
  have hbench :
      dyadicRectangleBenchmark J ≤
        (2 : ℝ) ^ J * (2 * Real.log (J : ℝ)) / J := by
    unfold dyadicRectangleBenchmark
    apply div_le_div₀
    · positivity
    · exact mul_le_mul_of_nonneg_left hlogJ1' (by positivity)
    · positivity
    · norm_num
  have hscale :
      (2 : ℝ) ^ J * ((1 / 2 : ℝ) * Real.log (J : ℝ)) / J ≤
        scale (2 ^ J) := by
    unfold scale
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hpow : 0 ≤ (2 : ℝ) ^ J := by positivity
    have hnum :
        (1 / 2 : ℝ) * Real.log (J : ℝ) ≤
          Real.log ((J : ℝ) * Real.log 2) := by
      rw [Real.log_mul hJpos.ne' hlog2pos.ne']
      linarith
    have hfrac1 :
        ((1 / 2 : ℝ) * Real.log (J : ℝ)) / J ≤
          ((1 / 2 : ℝ) * Real.log (J : ℝ)) /
            ((J : ℝ) * Real.log 2) := by
      exact div_le_div_of_nonneg_left hnumpos hdenpos hden
    have hfrac2 :
        ((1 / 2 : ℝ) * Real.log (J : ℝ)) /
            ((J : ℝ) * Real.log 2) ≤
          Real.log ((J : ℝ) * Real.log 2) /
            ((J : ℝ) * Real.log 2) := by
      exact div_le_div_of_nonneg_right hnum hdenpos.le
    calc
      (2 : ℝ) ^ J * ((1 / 2 : ℝ) * Real.log (J : ℝ)) / J =
          (2 : ℝ) ^ J *
            (((1 / 2 : ℝ) * Real.log (J : ℝ)) / J) := by ring
      _ ≤ (2 : ℝ) ^ J *
            (Real.log ((J : ℝ) * Real.log 2) /
              ((J : ℝ) * Real.log 2)) :=
        mul_le_mul_of_nonneg_left (hfrac1.trans hfrac2) hpow
      _ = (2 : ℝ) ^ J * Real.log ((J : ℝ) * Real.log 2) /
              ((J : ℝ) * Real.log 2) := by ring
  calc
    dyadicRectangleBenchmark J ≤
        (2 : ℝ) ^ J * (2 * Real.log (J : ℝ)) / J := hbench
    _ = 4 * ((2 : ℝ) ^ J *
        ((1 / 2 : ℝ) * Real.log (J : ℝ)) / J) := by ring
    _ ≤ 4 * scale (2 ^ J) := by gcongr

/-- Explicit eventual `S₁` estimate at dyadic arguments. -/
theorem eventually_rectangleTerm_le_scale :
    ∀ᶠ J : ℕ in atTop, rectangleTerm J ≤ 8 * scale (2 ^ J) := by
  filter_upwards [eventually_dyadicRectangleBenchmark_le_scale] with J hJ
  calc
    rectangleTerm J ≤ 2 * dyadicRectangleBenchmark J :=
      rectangleTerm_le_benchmark J
    _ ≤ 2 * (4 * scale (2 ^ J)) := by gcongr
    _ = 8 * scale (2 ^ J) := by ring

end RectangleTerm
end Erdos888

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/DyadicTransport.lean` -/

section
/-!
# Dyadic transport for Erdős Problem 888

This file packages the elementary rounding step which lets later estimates be
proved only when the ambient parameter is a power of two.  We deliberately
round *up*: `dyadicCeil n` is `2 ^ (Nat.log 2 n + 1)`.  At powers of two this
is the following power rather than the same power, but in exchange its two
basic inequalities have particularly short proofs and it always lies in
`[n, 2n]` when `n` is positive.
-/

open _root_.Filter
namespace Erdos888

/-- An exponent whose corresponding power of two is strictly above `n`. -/
def dyadicCeilExponent (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- A power of two in `(n, 2n]` for positive `n`. -/
def dyadicCeil (n : ℕ) : ℕ := 2 ^ dyadicCeilExponent n

/-- Our chosen dyadic ceiling lies (strictly) above its input. -/
theorem lt_dyadicCeil (n : ℕ) : n < dyadicCeil n := by
  simpa [dyadicCeil, dyadicCeilExponent, Nat.succ_eq_add_one] using
    (Nat.lt_pow_succ_log_self (by norm_num : 1 < (2 : ℕ)) n)

/-- Weak form of `lt_dyadicCeil`, convenient for monotonicity arguments. -/
theorem le_dyadicCeil (n : ℕ) : n ≤ dyadicCeil n :=
  (lt_dyadicCeil n).le

/-- For positive input the chosen power of two is at most twice the input. -/
theorem dyadicCeil_le_two_mul {n : ℕ} (hn : n ≠ 0) :
    dyadicCeil n ≤ 2 * n := by
  calc
    dyadicCeil n = 2 ^ Nat.log 2 n * 2 := by
      simp [dyadicCeil, dyadicCeilExponent, pow_succ]
    _ ≤ n * 2 := Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 hn)
    _ = 2 * n := Nat.mul_comm _ _

/-- The dyadic ceiling exponent tends to infinity. -/
theorem dyadicCeilExponent_tendsto_atTop :
    Tendsto dyadicCeilExponent atTop atTop := by
  refine tendsto_atTop.2 fun j ↦ ?_
  filter_upwards [eventually_ge_atTop (2 ^ j)] with n hn
  exact (Nat.le_log_of_pow_le (by norm_num : 1 < (2 : ℕ)) hn).trans
    (Nat.le_add_right _ _)

/-! ## Stability of the comparison scale on a factor-two interval -/

/-- A pointwise analytic comparison used in the eventual dyadic estimate.

The last hypothesis is automatic for all sufficiently large `n`; keeping it
explicit makes the algebraic content of the lemma reusable. -/
theorem scale_le_four_mul_scale_of_mem_doubling_interval {n m : ℕ}
    (hn : 2 ≤ n) (hnm : n ≤ m) (hmn : m ≤ 2 * n)
    (hloglog : Real.log 2 ≤ Real.log (Real.log n)) :
    scale m ≤ 4 * scale n := by
  have hnRpos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hn)
  have hmRpos : (0 : ℝ) < m := hnRpos.trans_le (by exact_mod_cast hnm)
  have hnlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hnloglog : 0 < Real.log (Real.log n) := hlog2.trans_le hloglog
  have hlogn_le_logm : Real.log (n : ℝ) ≤ Real.log (m : ℝ) :=
    Real.log_le_log hnRpos (by exact_mod_cast hnm)
  have hlogm_pos : 0 < Real.log (m : ℝ) := hnlog.trans_le hlogn_le_logm
  have hm_le_n_sq : m ≤ n ^ 2 := by
    calc
      m ≤ 2 * n := hmn
      _ = n * 2 := Nat.mul_comm _ _
      _ ≤ n * n := Nat.mul_le_mul_left n hn
      _ = n ^ 2 := by ring
  have hlogm_le_two_log_n : Real.log (m : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    calc
      Real.log (m : ℝ) ≤ Real.log ((n : ℝ) ^ 2) :=
        Real.log_le_log hmRpos (by exact_mod_cast hm_le_n_sq)
      _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
  have hloglogm_le_two_loglogn :
      Real.log (Real.log m) ≤ 2 * Real.log (Real.log n) := by
    calc
      Real.log (Real.log m) ≤ Real.log (2 * Real.log n) :=
        Real.log_le_log hlogm_pos hlogm_le_two_log_n
      _ = Real.log 2 + Real.log (Real.log n) := by
        rw [Real.log_mul (by norm_num) hnlog.ne']
      _ ≤ 2 * Real.log (Real.log n) := by linarith
  have hloglogm_nonneg : 0 ≤ Real.log (Real.log m) := by
    have hllmono : Real.log (Real.log n) ≤ Real.log (Real.log m) :=
      Real.log_le_log hnlog hlogn_le_logm
    exact hnloglog.le.trans hllmono
  have hnum_nonneg : 0 ≤ (m : ℝ) * Real.log (Real.log m) :=
    mul_nonneg (Nat.cast_nonneg _) hloglogm_nonneg
  have hfirst :
      (m : ℝ) * Real.log (Real.log m) / Real.log m ≤
        (m : ℝ) * Real.log (Real.log m) / Real.log n :=
    div_le_div_of_nonneg_left hnum_nonneg hnlog hlogn_le_logm
  have hcast_m : (m : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hmn
  have hnum_le :
      (m : ℝ) * Real.log (Real.log m) ≤
        (2 * (n : ℝ)) * (2 * Real.log (Real.log n)) :=
    mul_le_mul hcast_m hloglogm_le_two_loglogn hloglogm_nonneg
      (by positivity)
  calc
    scale m ≤ (m : ℝ) * Real.log (Real.log m) / Real.log n := hfirst
    _ ≤ (2 * (n : ℝ)) * (2 * Real.log (Real.log n)) / Real.log n :=
      div_le_div_of_nonneg_right hnum_le hnlog.le
    _ = 4 * scale n := by
      unfold scale
      ring

/-- Uniformly for `n ≤ m ≤ 2n`, the scale at `m` is eventually at most
four times the scale at `n`. -/
theorem eventually_scale_le_four_mul_scale_on_doubling_interval :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → m ≤ 2 * n →
      scale m ≤ 4 * scale n := by
  have hloglog : ∀ᶠ n : ℕ in atTop,
      Real.log (2 : ℝ) ≤ Real.log (Real.log n) :=
    (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop (2 : ℕ), hloglog] with n hn hll
  intro m hnm hmn
  exact scale_le_four_mul_scale_of_mem_doubling_interval hn hnm hmn hll

/-- The scale evaluated at the next dyadic point is eventually within a
factor four of the original scale. -/
theorem eventually_scale_dyadicCeil_le :
    ∀ᶠ n : ℕ in atTop, scale (dyadicCeil n) ≤ 4 * scale n := by
  filter_upwards [eventually_scale_le_four_mul_scale_on_doubling_interval,
    eventually_ge_atTop (1 : ℕ)] with n hscale hn
  exact hscale _ (le_dyadicCeil n) (dyadicCeil_le_two_mul (by omega))

/-! ## Transporting bounds from powers of two -/

/-- A monotone real-valued counting function which satisfies an eventual
dyadic upper bound satisfies the corresponding bound at every sufficiently
large integer. -/
theorem eventually_le_of_monotone_dyadic_bound {f : ℕ → ℝ} {C : ℝ}
    (hf : Monotone f) (hC : 0 ≤ C)
    (hdyadic : ∀ᶠ j : ℕ in atTop, f (2 ^ j) ≤ C * scale (2 ^ j)) :
    ∀ᶠ n : ℕ in atTop, f n ≤ (4 * C) * scale n := by
  have hpulled : ∀ᶠ n : ℕ in atTop,
      f (2 ^ dyadicCeilExponent n) ≤
        C * scale (2 ^ dyadicCeilExponent n) :=
    dyadicCeilExponent_tendsto_atTop.eventually hdyadic
  filter_upwards [hpulled, eventually_scale_dyadicCeil_le] with n hbound hscale
  calc
    f n ≤ f (dyadicCeil n) := hf (le_dyadicCeil n)
    _ ≤ C * scale (dyadicCeil n) := by simpa [dyadicCeil] using hbound
    _ ≤ C * (4 * scale n) := mul_le_mul_of_nonneg_left hscale hC
    _ = (4 * C) * scale n := by ring

/-- Big-O form of `eventually_le_of_monotone_dyadic_bound`. -/
theorem isBigO_of_monotone_dyadic_bound {f : ℕ → ℝ} {C : ℝ}
    (hf : Monotone f) (hC : 0 < C)
    (hf_nonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ f n)
    (hdyadic : ∀ᶠ j : ℕ in atTop, f (2 ^ j) ≤ C * scale (2 ^ j)) :
    f =O[atTop] scale := by
  apply isBigO_of_eventually_nonneg_le (C := 4 * C) (mul_pos (by norm_num) hC)
    hf_nonneg (eventually_scale_pos.mono fun _ h ↦ h.le)
  exact eventually_le_of_monotone_dyadic_bound hf hC.le hdyadic

end Erdos888

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/RectangleBridge.lean` -/

section
/-!
# The dyadic rectangle-sum bridge for Erdős problem 888

This file connects the `T^(3/4) M N` term supplied by coloured Kővári--
Sós--Turán to the harmonic convolution estimated in `RectangleTerm`.

At ambient scale `n = 2^J`, write `i ≤ j` for the endpoint-prime scales
and put `k = J - i - j`.  The trivial core bound and the two prime-counting
bounds leave the weight

`2^J q^k / ((i+1)(j+1))`,  where `q = 2^(-1/4)`.

The definition `dyadicRectangleMajorant` below uses `(i,k)` as its finite
coordinates; its associated right index is `j = J-i-k`.  Thus the range
`k < J-2i+1` says exactly `i ≤ j` and `i+j ≤ J`.  This slack-coordinate
form makes the final summation transparent: the elementary inequality

`(J-i+1)/(J-i-k+1) ≤ k+1`

reduces the inner sum to a fixed convergent weighted geometric series.
-/

open _root_.Filter _root_.Asymptotics
namespace Erdos888
namespace RectangleBridge

noncomputable section

/-- The geometric loss for one unit of unused dyadic exponent.  Algebraically
this is `2^(-1/4)`, expressed through the radical already used by the KST
bound. -/
def quarterDecay : ℝ := threeQuarterRoot 2 / 2

lemma threeQuarterRoot_nonneg (x : ℝ) : 0 ≤ threeQuarterRoot x := by
  exact Real.sqrt_nonneg _

lemma threeQuarterRoot_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    threeQuarterRoot x ≤ threeQuarterRoot y := by
  unfold threeQuarterRoot
  apply Real.sqrt_le_sqrt
  exact mul_le_mul hxy (Real.sqrt_le_sqrt hxy) (Real.sqrt_nonneg x)
    (hx.trans hxy)

lemma threeQuarterRoot_mul {x y : ℝ} (hx : 0 ≤ x) (_hy : 0 ≤ y) :
    threeQuarterRoot (x * y) = threeQuarterRoot x * threeQuarterRoot y := by
  unfold threeQuarterRoot
  rw [Real.sqrt_mul hx, show x * y * (Real.sqrt x * Real.sqrt y) =
      (x * Real.sqrt x) * (y * Real.sqrt y) by ring]
  rw [Real.sqrt_mul (mul_nonneg hx (Real.sqrt_nonneg x))]

lemma threeQuarterRoot_pow (x : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    threeQuarterRoot (x ^ m) = threeQuarterRoot x ^ m := by
  induction m with
  | zero => simp [threeQuarterRoot]
  | succ m ih =>
      rw [pow_succ, pow_succ, threeQuarterRoot_mul (pow_nonneg hx m) hx, ih]

lemma quarterDecay_nonneg : 0 ≤ quarterDecay := by
  exact div_nonneg (threeQuarterRoot_nonneg 2) (by norm_num)

/-- A deliberately rational numerical upper bound on `2^(-1/4)`. -/
lemma quarterDecay_le_six_sevenths : quarterDecay ≤ (6 / 7 : ℝ) := by
  unfold quarterDecay threeQuarterRoot
  have hs2 : Real.sqrt (2 : ℝ) ≤ 10 / 7 := by
    apply (Real.sqrt_le_iff).2
    constructor <;> norm_num
  have hprod : (2 : ℝ) * Real.sqrt 2 ≤ 20 / 7 := by linarith
  have hs6 : Real.sqrt ((2 : ℝ) * Real.sqrt 2) ≤ 12 / 7 := by
    apply (Real.sqrt_le_iff).2
    constructor
    · norm_num
    · nlinarith
  linarith

/-- A finite weighted geometric sum, with a constant independent of the
truncation point. -/
lemma sum_range_succ_mul_quarterDecay_le (m : ℕ) :
    (∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) * quarterDecay ^ k) ≤ 49 := by
  let q : ℝ := (6 / 7 : ℝ)
  have hq0 : 0 ≤ q := by norm_num [q]
  have hq1 : ‖q‖ < 1 := by norm_num [q, abs_of_nonneg hq0]
  calc
    (∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) * quarterDecay ^ k) ≤
        ∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) * q ^ k := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ quarterDecay_nonneg quarterDecay_le_six_sevenths k)
        (by positivity)
    _ ≤ ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * q ^ k := by
      apply Summable.sum_le_tsum (s := Finset.range m)
      · intro k hk
        positivity
      · simpa only [Nat.cast_add, Nat.cast_one, Nat.choose_one_right] using
          (summable_choose_mul_geometric_of_norm_lt_one (R := ℝ) 1 hq1)
    _ = 49 := by
      rw [show (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * q ^ k) =
          (fun k : ℕ ↦ (((k + 1).choose 1 : ℕ) : ℝ) * q ^ k) by
        funext k
        simp]
      rw [tsum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 hq1]
      norm_num [q]

/-- The right-hand dyadic index represented by a slack coordinate. -/
def rightIndex (J i k : ℕ) : ℕ := J - i - k

lemma rightIndex_constraints {J i k : ℕ} (hk : k < J + 1 - 2 * i) :
    i ≤ rightIndex J i k ∧ i + rightIndex J i k ≤ J := by
  unfold rightIndex
  constructor <;> omega

/-- The explicit finite `S₁` majorant at ambient size `2^J`.

The inner coordinate `k` is the slack `J-i-j`; consequently its range is
equivalent to `i ≤ j` and `i+j ≤ J`. -/
def dyadicRectangleMajorant (J : ℕ) : ℝ :=
  (2 : ℝ) ^ J *
    ∑ i ∈ Finset.range (J + 1),
      ∑ k ∈ Finset.range (J + 1 - 2 * i),
        quarterDecay ^ k * ((i + 1 : ℕ) : ℝ)⁻¹ *
          ((rightIndex J i k + 1 : ℕ) : ℝ)⁻¹

private lemma slack_denominator_le {J i k : ℕ}
    (hk : k < J + 1 - 2 * i) :
    (((rightIndex J i k + 1 : ℕ) : ℝ)⁻¹) ≤
      ((k + 1 : ℕ) : ℝ) * (((J - i + 1 : ℕ) : ℝ)⁻¹) := by
  have hjpos : (0 : ℝ) < (rightIndex J i k + 1 : ℕ) := by positivity
  have hKpos : (0 : ℝ) < (J - i + 1 : ℕ) := by positivity
  rw [← one_div, ← div_eq_mul_inv]
  apply (le_div_iff₀ hKpos).2
  rw [one_div]
  rw [inv_mul_eq_div]
  apply (div_le_iff₀ hjpos).2
  unfold rightIndex
  have heq : J - i + 1 = (J - i - k + 1) + k := by omega
  rw [heq]
  push_cast
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hr1 : (1 : ℝ) ≤ ((J - i - k + 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.succ_le_succ (Nat.zero_le (J - i - k)))
  nlinarith

/-- Pointwise comparison of the complete finite dyadic rectangle sum with
the harmonic convolution.  The constant `49` is the value of
`∑ (k+1)(6/7)^k`. -/
theorem dyadicRectangleMajorant_le_rectangleTerm (J : ℕ) :
    dyadicRectangleMajorant J ≤
      49 * RectangleTerm.rectangleTerm J := by
  unfold dyadicRectangleMajorant RectangleTerm.rectangleTerm
  have hpow : 0 ≤ (2 : ℝ) ^ J := by positivity
  have hsum :
      (∑ i ∈ Finset.range (J + 1),
          ∑ k ∈ Finset.range (J + 1 - 2 * i),
            quarterDecay ^ k * ((i + 1 : ℕ) : ℝ)⁻¹ *
              ((rightIndex J i k + 1 : ℕ) : ℝ)⁻¹) ≤
        49 * DyadicSums.harmonicConvolution J := by
    calc
      (∑ i ∈ Finset.range (J + 1),
          ∑ k ∈ Finset.range (J + 1 - 2 * i),
            quarterDecay ^ k * ((i + 1 : ℕ) : ℝ)⁻¹ *
              ((rightIndex J i k + 1 : ℕ) : ℝ)⁻¹) ≤
        ∑ i ∈ Finset.range (J + 1),
          49 * (((i + 1 : ℕ) : ℝ)⁻¹ *
            ((J - i + 1 : ℕ) : ℝ)⁻¹) := by
        apply Finset.sum_le_sum
        intro i hi
        calc
          (∑ k ∈ Finset.range (J + 1 - 2 * i),
              quarterDecay ^ k * ((i + 1 : ℕ) : ℝ)⁻¹ *
                ((rightIndex J i k + 1 : ℕ) : ℝ)⁻¹) ≤
              ∑ k ∈ Finset.range (J + 1 - 2 * i),
                (((k + 1 : ℕ) : ℝ) * quarterDecay ^ k) *
                  (((i + 1 : ℕ) : ℝ)⁻¹ *
                    ((J - i + 1 : ℕ) : ℝ)⁻¹) := by
            apply Finset.sum_le_sum
            intro k hk
            have hden := slack_denominator_le
              (J := J) (i := i) (k := k) (Finset.mem_range.1 hk)
            have hq : 0 ≤ quarterDecay ^ k := pow_nonneg quarterDecay_nonneg k
            have hi0 : 0 ≤ (((i + 1 : ℕ) : ℝ)⁻¹) := by positivity
            calc
              quarterDecay ^ k * ((i + 1 : ℕ) : ℝ)⁻¹ *
                    ((rightIndex J i k + 1 : ℕ) : ℝ)⁻¹ ≤
                  quarterDecay ^ k * ((i + 1 : ℕ) : ℝ)⁻¹ *
                    (((k + 1 : ℕ) : ℝ) *
                      ((J - i + 1 : ℕ) : ℝ)⁻¹) :=
                mul_le_mul_of_nonneg_left hden (mul_nonneg hq hi0)
              _ = (((k + 1 : ℕ) : ℝ) * quarterDecay ^ k) *
                    (((i + 1 : ℕ) : ℝ)⁻¹ *
                      ((J - i + 1 : ℕ) : ℝ)⁻¹) := by ring
          _ = (∑ k ∈ Finset.range (J + 1 - 2 * i),
                ((k + 1 : ℕ) : ℝ) * quarterDecay ^ k) *
                (((i + 1 : ℕ) : ℝ)⁻¹ *
                  ((J - i + 1 : ℕ) : ℝ)⁻¹) := by rw [Finset.sum_mul]
          _ ≤ 49 * (((i + 1 : ℕ) : ℝ)⁻¹ *
                ((J - i + 1 : ℕ) : ℝ)⁻¹) := by
            apply mul_le_mul_of_nonneg_right
              (sum_range_succ_mul_quarterDecay_le _) (by positivity)
      _ = 49 * DyadicSums.harmonicConvolution J := by
        unfold DyadicSums.harmonicConvolution
        rw [Finset.mul_sum]
  calc
    (2 : ℝ) ^ J *
        (∑ i ∈ Finset.range (J + 1),
          ∑ k ∈ Finset.range (J + 1 - 2 * i),
            quarterDecay ^ k * ((i + 1 : ℕ) : ℝ)⁻¹ *
              ((rightIndex J i k + 1 : ℕ) : ℝ)⁻¹) ≤
        (2 : ℝ) ^ J * (49 * DyadicSums.harmonicConvolution J) :=
      mul_le_mul_of_nonneg_left hsum hpow
    _ = 49 * ((2 : ℝ) ^ J * DyadicSums.harmonicConvolution J) := by ring

/-! ## Arithmetic input for the finite majorant -/

lemma dyadicPrimeBlock_eq_dyadicPrimes (i : ℕ) :
    dyadicPrimeBlock i = dyadicPrimes (2 ^ i) := by
  ext p
  simp only [mem_dyadicPrimeBlock, mem_dyadicPrimes]
  rw [pow_succ]
  simp only [Nat.mul_comm]

/-- The regularized logarithm on `2^i` is bounded below by a fixed multiple
of `i+1`, uniformly down to `i=0`. -/
lemma half_nat_succ_le_lambda_two_pow (i : ℕ) :
    (((i + 1 : ℕ) : ℝ) / 2) ≤ lambda ((2 ^ i : ℕ) : ℝ) := by
  rw [lambda_eq_one_add_log (by positivity : (((2 ^ i : ℕ) : ℝ) ≠ 0)),
    Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    nlinarith [Real.log_two_gt_d9]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg i)]

/-- A single positive constant controls every exponent-indexed prime block
in the form used by the dyadic summation. -/
theorem exists_forall_dyadicPrimeBlock_card_le :
    ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ,
      ((dyadicPrimeBlock i).card : ℝ) ≤
        2 * C * (2 : ℝ) ^ i * (((i + 1 : ℕ) : ℝ)⁻¹) := by
  obtain ⟨C, hC, hprime⟩ := exists_forall_dyadicPrimeCount_le_scale
  refine ⟨C, hC, fun i ↦ ?_⟩
  have hlam : 0 < lambda (((2 : ℕ) ^ i : ℕ) : ℝ) :=
    lambda_pos (by
      exact_mod_cast (one_le_pow₀ (by norm_num : 1 ≤ (2 : ℕ))))
  have hhalf := half_nat_succ_le_lambda_two_pow i
  have hraw : ((dyadicPrimeBlock i).card : ℝ) ≤
      C * ((((2 : ℕ) ^ i : ℕ) : ℝ) /
        lambda (((2 : ℕ) ^ i : ℕ) : ℝ)) := by
    rw [dyadicPrimeBlock_eq_dyadicPrimes]
    exact hprime (2 ^ i)
  calc
    ((dyadicPrimeBlock i).card : ℝ) ≤
        C * ((((2 : ℕ) ^ i : ℕ) : ℝ) /
          lambda (((2 : ℕ) ^ i : ℕ) : ℝ)) := hraw
    _ ≤ C * ((((2 : ℕ) ^ i : ℕ) : ℝ) /
          (((i + 1 : ℕ) : ℝ) / 2)) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hhalf
    _ = 2 * C * (2 : ℝ) ^ i * (((i + 1 : ℕ) : ℝ)⁻¹) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      field_simp

/-- The trivial core-count estimate `T ≤ n/(2^i 2^j)`, including the
integer rounding in the definition of `blockCoreCandidates`. -/
theorem blockCoreCandidates_card_le_div (n i j : ℕ) :
    (blockCoreCandidates n i j).card ≤ n / (2 ^ i * 2 ^ j) := by
  have hsubset : blockCoreCandidates n i j ⊆
      Finset.Icc 1 (n / (2 ^ i * 2 ^ j)) := by
    intro c hc
    have hc' := mem_blockCoreCandidates.mp hc
    apply Finset.mem_Icc.mpr
    refine ⟨hc'.1, (Nat.le_div_iff_mul_le (by positivity)).2 ?_⟩
    simpa [Nat.mul_assoc] using hc'.2.2.2.2.1
  calc
    (blockCoreCandidates n i j).card ≤
        (Finset.Icc 1 (n / (2 ^ i * 2 ^ j))).card :=
      Finset.card_le_card hsubset
    _ ≤ n / (2 ^ i * 2 ^ j) := by simp

private lemma cast_two_pow_div_eq (J i j : ℕ) (hij : i + j ≤ J) :
    (((2 : ℕ) ^ J : ℕ) : ℝ) /
        ((((2 : ℕ) ^ i : ℕ) : ℝ) * (((2 : ℕ) ^ j : ℕ) : ℝ)) =
      (2 : ℝ) ^ (J - i - j) := by
  push_cast
  have he : J = i + j + (J - i - j) := by omega
  have hpow : (2 : ℝ) ^ J =
      ((2 : ℝ) ^ i * (2 : ℝ) ^ j) * (2 : ℝ) ^ (J - i - j) := by
    calc
      (2 : ℝ) ^ J = (2 : ℝ) ^ (i + j + (J - i - j)) :=
        congrArg (fun m : ℕ ↦ (2 : ℝ) ^ m) he
      _ = ((2 : ℝ) ^ i * (2 : ℝ) ^ j) *
          (2 : ℝ) ^ (J - i - j) := by rw [pow_add, pow_add]
  field_simp
  exact hpow

private lemma threeQuarterRoot_two_pow_mul (J i j : ℕ)
    (hij : i + j ≤ J) :
    threeQuarterRoot ((2 : ℝ) ^ (J - i - j)) * (2 : ℝ) ^ i * (2 : ℝ) ^ j =
      (2 : ℝ) ^ J * quarterDecay ^ (J - i - j) := by
  let s := J - i - j
  have hs : i + j + s = J := by dsimp [s]; omega
  have hq : quarterDecay * 2 = threeQuarterRoot 2 := by
    unfold quarterDecay
    ring
  calc
    threeQuarterRoot ((2 : ℝ) ^ s) * (2 : ℝ) ^ i * (2 : ℝ) ^ j =
        threeQuarterRoot 2 ^ s * (2 : ℝ) ^ i * (2 : ℝ) ^ j := by
      rw [threeQuarterRoot_pow 2 (by norm_num) s]
    _ = (quarterDecay ^ s * (2 : ℝ) ^ s) *
          (2 : ℝ) ^ i * (2 : ℝ) ^ j := by rw [← mul_pow, hq]
    _ = (2 : ℝ) ^ (i + j + s) * quarterDecay ^ s := by
      rw [pow_add, pow_add]
      ring
    _ = (2 : ℝ) ^ J * quarterDecay ^ (J - i - j) := by rw [hs]

/-- One coloured-KST rectangle block is controlled by the corresponding
summand of the explicit dyadic majorant. -/
theorem rectangleBlock_le_majorant {C T M N : ℝ} {J i j : ℕ}
    (hC : 0 ≤ C) (hij : i + j ≤ J)
    (hT : T ≤ (((2 : ℕ) ^ J : ℕ) : ℝ) /
      ((((2 : ℕ) ^ i : ℕ) : ℝ) * (((2 : ℕ) ^ j : ℕ) : ℝ)))
    (hT0 : 0 ≤ T)
    (hM : M ≤ 2 * C * (2 : ℝ) ^ i * (((i + 1 : ℕ) : ℝ)⁻¹))
    (hM0 : 0 ≤ M)
    (hN : N ≤ 2 * C * (2 : ℝ) ^ j * (((j + 1 : ℕ) : ℝ)⁻¹))
    (hN0 : 0 ≤ N) :
    2 * threeQuarterRoot T * M * N ≤
      8 * C ^ 2 * (2 : ℝ) ^ J * quarterDecay ^ (J - i - j) *
        (((i + 1 : ℕ) : ℝ)⁻¹) * (((j + 1 : ℕ) : ℝ)⁻¹) := by
  have hratio0 : 0 ≤ (((2 : ℕ) ^ J : ℕ) : ℝ) /
      ((((2 : ℕ) ^ i : ℕ) : ℝ) * (((2 : ℕ) ^ j : ℕ) : ℝ)) := by positivity
  have htq : threeQuarterRoot T ≤
      threeQuarterRoot ((2 : ℝ) ^ (J - i - j)) := by
    rw [← cast_two_pow_div_eq J i j hij]
    exact threeQuarterRoot_mono hT0 hT
  have hMi0 : 0 ≤ 2 * C * (2 : ℝ) ^ i * (((i + 1 : ℕ) : ℝ)⁻¹) := by
    positivity
  have hNj0 : 0 ≤ 2 * C * (2 : ℝ) ^ j * (((j + 1 : ℕ) : ℝ)⁻¹) := by
    positivity
  calc
    2 * threeQuarterRoot T * M * N ≤
        2 * threeQuarterRoot ((2 : ℝ) ^ (J - i - j)) * M * N := by
      apply mul_le_mul_of_nonneg_right _ hN0
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left htq (by norm_num)) hM0
    _ ≤ 2 * threeQuarterRoot ((2 : ℝ) ^ (J - i - j)) *
          (2 * C * (2 : ℝ) ^ i * (((i + 1 : ℕ) : ℝ)⁻¹)) * N := by
      apply mul_le_mul_of_nonneg_right _ hN0
      apply mul_le_mul_of_nonneg_left hM
      exact mul_nonneg (by norm_num) (threeQuarterRoot_nonneg _)
    _ ≤
        2 * threeQuarterRoot ((2 : ℝ) ^ (J - i - j)) *
          (2 * C * (2 : ℝ) ^ i * (((i + 1 : ℕ) : ℝ)⁻¹)) *
          (2 * C * (2 : ℝ) ^ j * (((j + 1 : ℕ) : ℝ)⁻¹)) := by
      apply mul_le_mul_of_nonneg_left hN
      exact mul_nonneg
        (mul_nonneg (by norm_num) (threeQuarterRoot_nonneg _)) hMi0
    _ = 8 * C ^ 2 *
          (threeQuarterRoot ((2 : ℝ) ^ (J - i - j)) *
            (2 : ℝ) ^ i * (2 : ℝ) ^ j) *
          (((i + 1 : ℕ) : ℝ)⁻¹) * (((j + 1 : ℕ) : ℝ)⁻¹) := by ring
    _ = 8 * C ^ 2 * (2 : ℝ) ^ J * quarterDecay ^ (J - i - j) *
          (((i + 1 : ℕ) : ℝ)⁻¹) * (((j + 1 : ℕ) : ℝ)⁻¹) := by
      rw [threeQuarterRoot_two_pow_mul J i j hij]
      ring

/-- The actual candidate-core rectangle contribution, written in the same
slack coordinates as `dyadicRectangleMajorant`. -/
def dyadicCandidateRectangleSum (J : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (J + 1),
    ∑ k ∈ Finset.range (J + 1 - 2 * i),
      2 * threeQuarterRoot
          ((blockCoreCandidates (2 ^ J) i (rightIndex J i k)).card : ℝ) *
        ((dyadicPrimeBlock i).card : ℝ) *
          ((dyadicPrimeBlock (rightIndex J i k)).card : ℝ)

/-- Unconditional pointwise estimate for the actual arithmetic block sum.
All analytic constants have been discharged using the global prime-block
bound; the result has no local estimation hypotheses. -/
theorem exists_forall_dyadicCandidateRectangleSum_le_rectangleTerm :
    ∃ K : ℝ, 0 < K ∧ ∀ J : ℕ,
      dyadicCandidateRectangleSum J ≤ K * RectangleTerm.rectangleTerm J := by
  obtain ⟨C, hC, hprime⟩ := exists_forall_dyadicPrimeBlock_card_le
  refine ⟨8 * C ^ 2 * 49, by positivity, fun J ↦ ?_⟩
  have hsum : dyadicCandidateRectangleSum J ≤
      8 * C ^ 2 * dyadicRectangleMajorant J := by
    unfold dyadicCandidateRectangleSum dyadicRectangleMajorant
    have hpoint :
        (∑ i ∈ Finset.range (J + 1),
          ∑ k ∈ Finset.range (J + 1 - 2 * i),
            2 * threeQuarterRoot
                ((blockCoreCandidates (2 ^ J) i (rightIndex J i k)).card : ℝ) *
              ((dyadicPrimeBlock i).card : ℝ) *
                ((dyadicPrimeBlock (rightIndex J i k)).card : ℝ)) ≤
          ∑ i ∈ Finset.range (J + 1),
            ∑ k ∈ Finset.range (J + 1 - 2 * i),
              8 * C ^ 2 * (2 : ℝ) ^ J * quarterDecay ^ k *
                (((i + 1 : ℕ) : ℝ)⁻¹) *
                  (((rightIndex J i k + 1 : ℕ) : ℝ)⁻¹) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have hidx := rightIndex_constraints (J := J) (i := i) (k := k) hk'
      have hcardNat := blockCoreCandidates_card_le_div
        (2 ^ J) i (rightIndex J i k)
      have hT : ((blockCoreCandidates (2 ^ J) i
          (rightIndex J i k)).card : ℝ) ≤
          (((2 : ℕ) ^ J : ℕ) : ℝ) /
            ((((2 : ℕ) ^ i : ℕ) : ℝ) *
              (((2 : ℕ) ^ (rightIndex J i k) : ℕ) : ℝ)) := by
        calc
          ((blockCoreCandidates (2 ^ J) i
              (rightIndex J i k)).card : ℝ) ≤
              ((2 ^ J / (2 ^ i * 2 ^ rightIndex J i k) : ℕ) : ℝ) := by
            exact_mod_cast hcardNat
          _ ≤ (((2 : ℕ) ^ J : ℕ) : ℝ) /
              ((2 ^ i * 2 ^ rightIndex J i k : ℕ) : ℝ) := Nat.cast_div_le
          _ = (((2 : ℕ) ^ J : ℕ) : ℝ) /
              ((((2 : ℕ) ^ i : ℕ) : ℝ) *
                (((2 : ℕ) ^ (rightIndex J i k) : ℕ) : ℝ)) := by push_cast; rfl
      have hb := rectangleBlock_le_majorant (C := C)
        (T := ((blockCoreCandidates (2 ^ J) i
          (rightIndex J i k)).card : ℝ))
        (M := ((dyadicPrimeBlock i).card : ℝ))
        (N := ((dyadicPrimeBlock (rightIndex J i k)).card : ℝ))
        hC.le hidx.2 hT (Nat.cast_nonneg _) (hprime i) (Nat.cast_nonneg _)
        (hprime (rightIndex J i k)) (Nat.cast_nonneg _)
      have hslack : J - i - rightIndex J i k = k := by
        unfold rightIndex
        omega
      simpa [hslack] using hb
    calc
      (∑ i ∈ Finset.range (J + 1),
          ∑ k ∈ Finset.range (J + 1 - 2 * i),
            2 * threeQuarterRoot
                ((blockCoreCandidates (2 ^ J) i (rightIndex J i k)).card : ℝ) *
              ((dyadicPrimeBlock i).card : ℝ) *
                ((dyadicPrimeBlock (rightIndex J i k)).card : ℝ)) ≤
          ∑ i ∈ Finset.range (J + 1),
            ∑ k ∈ Finset.range (J + 1 - 2 * i),
              8 * C ^ 2 * (2 : ℝ) ^ J * quarterDecay ^ k *
                (((i + 1 : ℕ) : ℝ)⁻¹) *
                  (((rightIndex J i k + 1 : ℕ) : ℝ)⁻¹) := hpoint
      _ = 8 * C ^ 2 * ((2 : ℝ) ^ J *
          ∑ i ∈ Finset.range (J + 1),
            ∑ k ∈ Finset.range (J + 1 - 2 * i),
              quarterDecay ^ k * (((i + 1 : ℕ) : ℝ)⁻¹) *
                (((rightIndex J i k + 1 : ℕ) : ℝ)⁻¹)) := by
        calc
          (∑ i ∈ Finset.range (J + 1),
              ∑ k ∈ Finset.range (J + 1 - 2 * i),
                8 * C ^ 2 * (2 : ℝ) ^ J * quarterDecay ^ k *
                  (((i + 1 : ℕ) : ℝ)⁻¹) *
                    (((rightIndex J i k + 1 : ℕ) : ℝ)⁻¹)) =
              ∑ i ∈ Finset.range (J + 1),
                ∑ k ∈ Finset.range (J + 1 - 2 * i),
                  (8 * C ^ 2 * (2 : ℝ) ^ J) *
                    (quarterDecay ^ k * (((i + 1 : ℕ) : ℝ)⁻¹) *
                      (((rightIndex J i k + 1 : ℕ) : ℝ)⁻¹)) := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro k hk
            ring
          _ = (8 * C ^ 2 * (2 : ℝ) ^ J) *
              (∑ i ∈ Finset.range (J + 1),
                ∑ k ∈ Finset.range (J + 1 - 2 * i),
                  quarterDecay ^ k * (((i + 1 : ℕ) : ℝ)⁻¹) *
                    (((rightIndex J i k + 1 : ℕ) : ℝ)⁻¹)) := by
            simp_rw [Finset.mul_sum]
          _ = _ := by ring
  calc
    dyadicCandidateRectangleSum J ≤
        8 * C ^ 2 * dyadicRectangleMajorant J := hsum
    _ ≤ 8 * C ^ 2 * (49 * RectangleTerm.rectangleTerm J) := by
      exact mul_le_mul_of_nonneg_left
        (dyadicRectangleMajorant_le_rectangleTerm J) (by positivity)
    _ = (8 * C ^ 2 * 49) * RectangleTerm.rectangleTerm J := by ring

/-! ## Identification with the universal block term -/

/-- Canonical triangular pairs whose product scale does not exceed `2^J`. -/
def activeTriangularIndices (J : ℕ) : Finset (ℕ × ℕ) :=
  (triangularBlockIndices (2 ^ J)).filter fun ij ↦ ij.1 + ij.2 ≤ J

/-- The same finite index set in `(left index, slack)` coordinates. -/
def rectangleSlackIndices (J : ℕ) : Finset (Σ _i : ℕ, ℕ) :=
  (Finset.range (J + 1)).sigma fun i ↦ Finset.range (J + 1 - 2 * i)

private lemma candidate_indices_sum_le {J i j : ℕ}
    (hne : (blockCoreCandidates (2 ^ J) i j).Nonempty) : i + j ≤ J := by
  obtain ⟨c, hc⟩ := hne
  have hs := mem_blockCoreCandidates.mp hc
  have hpow : 2 ^ (i + j) ≤ 2 ^ J := by
    rw [pow_add]
    calc
      2 ^ i * 2 ^ j = 1 * (2 ^ i * 2 ^ j) := by simp
      _ ≤ c * (2 ^ i * 2 ^ j) := Nat.mul_le_mul_right _ hs.1
      _ = c * 2 ^ i * 2 ^ j := by ring
      _ ≤ 2 ^ J := hs.2.2.2.2.1
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < (2 : ℕ))).mp hpow

private lemma candidate_eq_empty_of_sum_gt {J i j : ℕ} (hij : J < i + j) :
    blockCoreCandidates (2 ^ J) i j = ∅ := by
  apply Finset.not_nonempty_iff_eq_empty.mp
  intro hne
  exact (not_le_of_gt hij) (candidate_indices_sum_le hne)

private lemma sum_triangle_eq_sum_active (J : ℕ) :
    (∑ ij ∈ triangularBlockIndices (2 ^ J),
      2 * threeQuarterRoot
          ((blockCoreCandidates (2 ^ J) ij.1 ij.2).card : ℝ) *
        ((dyadicPrimeBlock ij.1).card : ℝ) *
          ((dyadicPrimeBlock ij.2).card : ℝ)) =
      ∑ ij ∈ activeTriangularIndices J,
        2 * threeQuarterRoot
            ((blockCoreCandidates (2 ^ J) ij.1 ij.2).card : ℝ) *
          ((dyadicPrimeBlock ij.1).card : ℝ) *
            ((dyadicPrimeBlock ij.2).card : ℝ) := by
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro ij hij hnot
  have hsum : J < ij.1 + ij.2 := by
    by_contra h
    apply hnot
    exact Finset.mem_filter.mpr ⟨hij, by omega⟩
  rw [candidate_eq_empty_of_sum_gt hsum]
  simp [threeQuarterRoot]

/-- The finite reindexing `(i,j) ↔ (i,J-i-j)` between the active triangle
and the slack-coordinate sum. -/
private lemma sum_active_eq_sum_slack (J : ℕ) :
    (∑ ij ∈ activeTriangularIndices J,
      2 * threeQuarterRoot
          ((blockCoreCandidates (2 ^ J) ij.1 ij.2).card : ℝ) *
        ((dyadicPrimeBlock ij.1).card : ℝ) *
          ((dyadicPrimeBlock ij.2).card : ℝ)) =
      ∑ z ∈ rectangleSlackIndices J,
        2 * threeQuarterRoot
            ((blockCoreCandidates (2 ^ J) z.1
              (rightIndex J z.1 z.2)).card : ℝ) *
          ((dyadicPrimeBlock z.1).card : ℝ) *
            ((dyadicPrimeBlock (rightIndex J z.1 z.2)).card : ℝ) := by
  classical
  apply Finset.sum_bij'
      (fun ij _ ↦ (⟨ij.1, J - ij.1 - ij.2⟩ : Σ _i : ℕ, ℕ))
      (fun z _ ↦ (z.1, rightIndex J z.1 z.2))
  · intro ij hij
    have ha := Finset.mem_filter.mp hij
    have ht := mem_triangularBlockIndices.mp ha.1
    simp only [rectangleSlackIndices, Finset.mem_sigma, Finset.mem_range]
    exact ⟨by simpa [Nat.log_pow (by norm_num : 1 < (2 : ℕ))] using ht.1,
      by omega⟩
  · intro z hz
    have hz' := Finset.mem_sigma.mp hz
    have hk := Finset.mem_range.mp hz'.2
    have hc := rightIndex_constraints (J := J) (i := z.1) (k := z.2) hk
    apply Finset.mem_filter.mpr
    constructor
    · apply mem_triangularBlockIndices.mpr
      rw [Nat.log_pow (by norm_num : 1 < (2 : ℕ))]
      exact ⟨Finset.mem_range.mp hz'.1, by omega, hc.1⟩
    · exact hc.2
  · intro ij hij
    have ha := Finset.mem_filter.mp hij
    have hsum := ha.2
    apply Prod.ext
    · rfl
    · simp [rightIndex]
      omega
  · intro z hz
    have hz' := Finset.mem_sigma.mp hz
    have hk := Finset.mem_range.mp hz'.2
    rcases z with ⟨i, k⟩
    change k < J + 1 - 2 * i at hk
    apply Sigma.ext (by rfl)
    have hkJi : k ≤ J - i := by omega
    apply heq_of_eq
    unfold rightIndex
    exact tsub_tsub_cancel_of_le hkJi
  · intro ij hij
    have ha := Finset.mem_filter.mp hij
    have hrecover : rightIndex J ij.1 (J - ij.1 - ij.2) = ij.2 := by
      unfold rightIndex
      omega
    simp only [hrecover]

/-- At powers of two, the universal rectangle term is exactly the explicit
candidate-core sum estimated above. -/
theorem universalRectangleTerm_two_pow_eq (J : ℕ) :
    universalRectangleTerm (2 ^ J) = dyadicCandidateRectangleSum J := by
  rw [universalRectangleTerm, sum_triangle_eq_sum_active,
    sum_active_eq_sum_slack]
  unfold dyadicCandidateRectangleSum rectangleSlackIndices
  rw [Finset.sum_sigma]

/-- An unconditional pointwise dyadic bound in the exact form consumed by
the upper-bound assembly. -/
theorem exists_forall_universalRectangleTerm_two_pow_le_rectangleTerm :
    ∃ K : ℝ, 0 < K ∧ ∀ J : ℕ,
      universalRectangleTerm (2 ^ J) ≤
        K * RectangleTerm.rectangleTerm J := by
  obtain ⟨K, hK, h⟩ :=
    exists_forall_dyadicCandidateRectangleSum_le_rectangleTerm
  exact ⟨K, hK, fun J ↦ by rw [universalRectangleTerm_two_pow_eq]; exact h J⟩

/-- The actual universal `S₁` contribution has the required order at all
natural arguments. -/
theorem universalRectangleTerm_isBigO_scale :
    universalRectangleTerm =O[atTop] scale := by
  obtain ⟨K, hK, hdyadicPoint⟩ :=
    exists_forall_universalRectangleTerm_two_pow_le_rectangleTerm
  apply isBigO_of_monotone_dyadic_bound (C := 8 * K)
    monotone_universalRectangleTerm (mul_pos (by norm_num) hK)
    (Eventually.of_forall universalRectangleTerm_nonneg)
  filter_upwards [RectangleTerm.eventually_rectangleTerm_le_scale] with J hrect
  calc
    universalRectangleTerm (2 ^ J) ≤
        K * RectangleTerm.rectangleTerm J := hdyadicPoint J
    _ ≤ K * (8 * scale (2 ^ J)) :=
      mul_le_mul_of_nonneg_left hrect hK.le
    _ = (8 * K) * scale (2 ^ J) := by ring

end

end RectangleBridge
end Erdos888

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/SmoothCoreBridge.lean` -/

/-!
# The dyadic bridge for the smooth-core term

This module connects the mixed coloured-KST contribution
`2 T M sqrt N` to the one-dimensional Rankin sum `smoothCoreS3`.
-/

namespace Erdos888

noncomputable section

private theorem sqrt_two_pow_bridge (i : ℕ) :
    Real.sqrt ((2 : ℝ) ^ i) = (Real.sqrt 2) ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
      rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

private theorem sqrtDyadicHead_le (Q : ℕ) (hQ : 0 < Q) :
    (∑ j ∈ Finset.range (Nat.log 2 Q + 1),
      Real.sqrt ((2 : ℝ) ^ (j + 1))) ≤ 8 * Real.sqrt (Q : ℝ) := by
  let r : ℝ := Real.sqrt 2
  have hrpos : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hrone : 1 < r := by
    have hsquare := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    dsimp [r]
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have hrlower : (4 / 3 : ℝ) ≤ r := by
    have hsquare := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    dsimp [r]
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  let m := Nat.log 2 Q + 1
  have hgeom : (∑ j ∈ Finset.range m, r ^ j) ≤ 4 * r ^ m := by
    rw [geom_sum_eq (ne_of_gt hrone)]
    apply (div_le_iff₀ (sub_pos.mpr hrone)).2
    have hrpow : 1 ≤ r ^ m := one_le_pow₀ hrone.le
    nlinarith [mul_nonneg (show 0 ≤ r ^ m by positivity)
      (show 0 ≤ 4 * (r - 1) - 1 by nlinarith)]
  have hpowlog : (2 : ℝ) ^ Nat.log 2 Q ≤ (Q : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hQ)
  have hsqrtlog : r ^ Nat.log 2 Q ≤ Real.sqrt (Q : ℝ) := by
    rw [← sqrt_two_pow_bridge]
    exact Real.sqrt_le_sqrt hpowlog
  calc
    (∑ j ∈ Finset.range (Nat.log 2 Q + 1),
        Real.sqrt ((2 : ℝ) ^ (j + 1))) =
        r * ∑ j ∈ Finset.range m, r ^ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [sqrt_two_pow_bridge, pow_succ]
      dsimp [r]
      ring
    _ ≤ r * (4 * r ^ m) := mul_le_mul_of_nonneg_left hgeom hrpos.le
    _ = 8 * r ^ Nat.log 2 Q := by
      dsimp [m, r]
      have hsquare := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      ring_nf at ⊢
      rw [hsquare]
      ring
    _ ≤ 8 * Real.sqrt (Q : ℝ) := mul_le_mul_of_nonneg_left hsqrtlog (by norm_num)

private theorem invSqrtDyadicTail_bridge_le (k m : ℕ) :
    (∑ j ∈ Finset.range m,
      1 / Real.sqrt ((2 : ℝ) ^ (k + j))) ≤
      4 / Real.sqrt ((2 : ℝ) ^ k) := by
  let q : ℝ := (Real.sqrt 2)⁻¹
  have hsqrtPos : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hsqrtOne : 1 < Real.sqrt (2 : ℝ) := by
    have hsquare := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have hq0 : 0 ≤ q := inv_nonneg.mpr hsqrtPos.le
  have hq1 : q < 1 := by
    dsimp [q]
    exact inv_lt_one_of_one_lt₀ hsqrtOne
  have hgeom : (∑ j ∈ Finset.range m, q ^ j) ≤ 4 := by
    have hlt := geom_sum_Ico_le_of_lt_one (m := 0) (n := m) hq0 hq1
    have hdenom : (1 - q)⁻¹ ≤ 4 := by
      rw [inv_le_iff_one_le_mul₀' (sub_pos.mpr hq1)]
      dsimp [q]
      have hsqrtLower : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
        have hsquare := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
        nlinarith [Real.sqrt_nonneg (2 : ℝ)]
      have hinv : (Real.sqrt 2)⁻¹ ≤ 3 / 4 := by
        rw [inv_le_iff_one_le_mul₀' hsqrtPos]
        nlinarith
      linarith
    have hdenom' : q ^ 0 / (1 - q) ≤ 4 := by
      simpa [div_eq_mul_inv] using hdenom
    simpa using hlt.trans hdenom'
  calc
    (∑ j ∈ Finset.range m,
        1 / Real.sqrt ((2 : ℝ) ^ (k + j))) =
        q ^ k * ∑ j ∈ Finset.range m, q ^ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [sqrt_two_pow_bridge, pow_add]
      dsimp [q]
      rw [inv_pow, inv_pow]
      field_simp
    _ ≤ q ^ k * 4 := mul_le_mul_of_nonneg_left hgeom (pow_nonneg hq0 k)
    _ = 4 / Real.sqrt ((2 : ℝ) ^ k) := by
      rw [sqrt_two_pow_bridge]
      dsimp [q]
      rw [inv_pow]
      field_simp

/-- A purely finite dyadic crossover.  The hypotheses say that `Q` is
within a factor two of the real crossover `B/T`. -/
theorem dyadicMinSqrtCrossover_le {T B : ℝ} {Q i R : ℕ}
    (hT : 0 < T) (hB : 0 ≤ B) (hQ : 0 < Q)
    (hlow : T * Q ≤ B) (hhigh : B ≤ 2 * T * Q) :
    (∑ j ∈ Finset.Ico i R,
      min T (B / (2 : ℝ) ^ j) *
        Real.sqrt ((2 : ℝ) ^ (j + 1))) ≤
      80 * Real.sqrt (B * T) := by
  classical
  let k := Nat.log 2 Q + 1
  let s := Finset.Ico i R
  let slo := s.filter fun j ↦ 2 ^ j ≤ Q
  let shi := s.filter fun j ↦ ¬ 2 ^ j ≤ Q
  have hloSub : slo ⊆ Finset.range k := by
    intro j hj
    have hjQ := (Finset.mem_filter.mp hj).2
    rw [Finset.mem_range]
    exact (Nat.le_log_of_pow_le (by norm_num) hjQ).trans_lt (Nat.lt_succ_self _)
  have hhiSub : shi ⊆ Finset.Ico k R := by
    intro j hj
    have hjs := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
    have hQj : Q < 2 ^ j := Nat.lt_of_not_ge (Finset.mem_filter.mp hj).2
    have hj0 : j ≠ 0 := by
      intro hjz
      subst j
      norm_num at hQj
      omega
    have hlogj := Nat.log_lt_of_lt_pow' hj0 hQj
    exact Finset.mem_Ico.mpr ⟨by simpa [k] using hlogj, hjs.2⟩
  have hsqrtBT : 0 ≤ Real.sqrt (B * T) := Real.sqrt_nonneg _
  have hlowRoot : T * Real.sqrt (Q : ℝ) ≤ Real.sqrt (B * T) := by
    have hQreal : (0 : ℝ) ≤ Q := by positivity
    have hBT : 0 ≤ B * T := mul_nonneg hB hT.le
    have hsquareQ := Real.sq_sqrt hQreal
    have hsquareBT := Real.sq_sqrt hBT
    have hlow' : T * (Q : ℝ) ≤ B := by exact_mod_cast hlow
    have hnonneg : 0 ≤ T * Real.sqrt (Q : ℝ) := mul_nonneg hT.le (Real.sqrt_nonneg _)
    apply (sq_le_sq₀ hnonneg hsqrtBT).mp
    rw [mul_pow, hsquareQ, hsquareBT]
    nlinarith
  have hhighRoot : B / Real.sqrt (Q : ℝ) ≤
      2 * Real.sqrt (B * T) := by
    have hsqrtQ : 0 < Real.sqrt (Q : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hQ)
    have hhigh' : B ≤ 2 * T * (Q : ℝ) := by exact_mod_cast hhigh
    rw [div_le_iff₀ hsqrtQ]
    have hsquareQ := Real.sq_sqrt (show (0 : ℝ) ≤ Q by positivity)
    have hsquareBT := Real.sq_sqrt (mul_nonneg hB hT.le)
    have hright : 0 ≤ 2 * Real.sqrt (B * T) * Real.sqrt (Q : ℝ) := by positivity
    by_cases hB0 : B = 0
    · simp [hB0]
    have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    apply (sq_le_sq₀ hB hright).mp
    rw [mul_pow, mul_pow, hsquareBT, hsquareQ]
    nlinarith
  have hlo : (∑ j ∈ slo,
      min T (B / (2 : ℝ) ^ j) * Real.sqrt ((2 : ℝ) ^ (j + 1))) ≤
      8 * Real.sqrt (B * T) := by
    calc
      _ ≤ T * ∑ j ∈ slo, Real.sqrt ((2 : ℝ) ^ (j + 1)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)
      _ ≤ T * ∑ j ∈ Finset.range k, Real.sqrt ((2 : ℝ) ^ (j + 1)) := by
        gcongr
      _ ≤ T * (8 * Real.sqrt (Q : ℝ)) := by
        gcongr
        simpa [k] using sqrtDyadicHead_le Q hQ
      _ ≤ 8 * Real.sqrt (B * T) := by nlinarith
  have hhi : (∑ j ∈ shi,
      min T (B / (2 : ℝ) ^ j) * Real.sqrt ((2 : ℝ) ^ (j + 1))) ≤
      72 * Real.sqrt (B * T) := by
    have hsqrt2 : Real.sqrt (2 : ℝ) ≤ 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
        Real.sqrt_nonneg (2 : ℝ)]
    calc
      _ ≤ ∑ j ∈ shi,
          B / (2 : ℝ) ^ j * Real.sqrt ((2 : ℝ) ^ (j + 1)) := by
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)
      _ ≤ ∑ j ∈ Finset.Ico k R,
          B / (2 : ℝ) ^ j * Real.sqrt ((2 : ℝ) ^ (j + 1)) := by
        exact Finset.sum_le_sum_of_subset_of_nonneg hhiSub
          (fun _ _ _ ↦ by positivity)
      _ = B * Real.sqrt 2 * ∑ z ∈ Finset.range (R - k),
          1 / Real.sqrt ((2 : ℝ) ^ (k + z)) := by
        rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z hz
        have hpowpos : 0 < (2 : ℝ) ^ (k + z) := by positivity
        rw [pow_succ, Real.sqrt_mul (by positivity)]
        field_simp
        rw [Real.sq_sqrt hpowpos.le]
      _ ≤ B * Real.sqrt 2 *
          (4 / Real.sqrt ((2 : ℝ) ^ k)) := by
        gcongr
        exact invSqrtDyadicTail_bridge_le k (R - k)
      _ ≤ 8 * (B / Real.sqrt (Q : ℝ)) := by
        have hQpow : Q < 2 ^ k := by
          simpa [k] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) Q
        have hsqrtQpow : Real.sqrt (Q : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ k) := by
          apply Real.sqrt_le_sqrt
          exact_mod_cast hQpow.le
        have hinv : 1 / Real.sqrt ((2 : ℝ) ^ k) ≤
            1 / Real.sqrt (Q : ℝ) :=
          one_div_le_one_div_of_le (Real.sqrt_pos.2 (by exact_mod_cast hQ)) hsqrtQpow
        calc
          B * Real.sqrt 2 * (4 / Real.sqrt ((2 : ℝ) ^ k)) =
              (4 * B * Real.sqrt 2) *
                (1 / Real.sqrt ((2 : ℝ) ^ k)) := by ring
          _ ≤ (4 * B * Real.sqrt 2) * (1 / Real.sqrt (Q : ℝ)) := by
            gcongr
          _ ≤ (8 * B) * (1 / Real.sqrt (Q : ℝ)) := by
            have hc : 4 * B * Real.sqrt 2 ≤ 8 * B := by
              calc
                4 * B * Real.sqrt 2 ≤ 4 * B * 2 := by
                  exact mul_le_mul_of_nonneg_left hsqrt2 (by positivity)
                _ = 8 * B := by ring
            exact mul_le_mul_of_nonneg_right hc (by positivity)
          _ = 8 * (B / Real.sqrt (Q : ℝ)) := by ring
      _ ≤ 16 * Real.sqrt (B * T) := by nlinarith
      _ ≤ 72 * Real.sqrt (B * T) := by nlinarith [hsqrtBT]
  rw [← Finset.sum_filter_add_sum_filter_not s (fun j ↦ 2 ^ j ≤ Q)]
  change (∑ j ∈ slo,
      min T (B / (2 : ℝ) ^ j) * Real.sqrt ((2 : ℝ) ^ (j + 1))) +
    (∑ j ∈ shi,
      min T (B / (2 : ℝ) ^ j) * Real.sqrt ((2 : ℝ) ^ (j + 1))) ≤
      80 * Real.sqrt (B * T)
  calc
    _ ≤ 8 * Real.sqrt (B * T) + 72 * Real.sqrt (B * T) := add_le_add hlo hhi
    _ = 80 * Real.sqrt (B * T) := by ring

end

end Erdos888

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/SmoothMajorant.lean` -/

section
/-!
# The global smooth-core majorant

This file applies the finite min/square-root crossover to the mixed
`2 T M sqrt N` term in the canonical triangular block sum.
-/

open _root_.Filter _root_.Asymptotics
namespace Erdos888

noncomputable section

private lemma dyadicPrimeBlock_eq_dyadicPrimes_majorant (i : ℕ) :
    dyadicPrimeBlock i = dyadicPrimes (2 ^ i) := by
  ext p
  simp only [mem_dyadicPrimeBlock, mem_dyadicPrimes]
  rw [pow_succ]
  simp only [Nat.mul_comm]

private theorem dyadicPrimeBlock_card_le_pow (j : ℕ) :
    (dyadicPrimeBlock j).card ≤ 2 ^ j := by
  calc
    (dyadicPrimeBlock j).card ≤ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).card :=
      Finset.card_filter_le _ _
    _ = 2 ^ j := by simp [pow_succ]; omega

theorem blockCoreCandidates_subset_smoothCoreSet
    {n i j : ℕ} (hij : i ≤ j) :
    blockCoreCandidates n i j ⊆ smoothCoreSet n (2 ^ i) := by
  intro c hc
  have h := mem_blockCoreCandidates.mp hc
  rw [mem_smoothCoreSet]
  refine ⟨h.1, h.2.1, h.2.2.2.1, ?_, ?_⟩
  · calc
      c * (2 ^ i) ^ 2 = c * 2 ^ i * 2 ^ i := by ring
      _ ≤ c * 2 ^ i * 2 ^ j := by
        exact Nat.mul_le_mul_left (c * 2 ^ i) (Nat.pow_le_pow_right (by norm_num) hij)
      _ ≤ n := h.2.2.2.2.1
  · intro p hp
    have hprime := h.2.2.2.2.2 p hp
    simpa [pow_succ, Nat.mul_comm] using hprime

theorem blockCoreCandidates_card_le_T0 {n i j : ℕ} (hij : i ≤ j) :
    (blockCoreCandidates n i j).card ≤ T0 n (2 ^ i) := by
  exact Finset.card_le_card (blockCoreCandidates_subset_smoothCoreSet hij)

theorem blockCoreCandidates_card_le_div_majorant (n i j : ℕ) :
    (blockCoreCandidates n i j).card ≤ n / (2 ^ i * 2 ^ j) := by
  have hsubset : blockCoreCandidates n i j ⊆
      Finset.Icc 1 (n / (2 ^ i * 2 ^ j)) := by
    intro c hc
    have h := mem_blockCoreCandidates.mp hc
    exact Finset.mem_Icc.mpr ⟨h.1,
      (Nat.le_div_iff_mul_le (by positivity)).2 (by
        simpa [Nat.mul_assoc] using h.2.2.2.2.1)⟩
  calc
    (blockCoreCandidates n i j).card ≤
        (Finset.Icc 1 (n / (2 ^ i * 2 ^ j))).card :=
      Finset.card_le_card hsubset
    _ ≤ n / (2 ^ i * 2 ^ j) := by simp

private theorem triangular_sum_eq_iterated (n : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ ij ∈ triangularBlockIndices n, f ij.1 ij.2) =
      ∑ i ∈ Finset.range (Nat.log 2 n + 1),
        ∑ j ∈ Finset.Ico i (Nat.log 2 n + 1), f i j := by
  unfold triangularBlockIndices
  rw [Finset.sum_filter]
  change (∑ a ∈ (Finset.range (Nat.log 2 n + 1)) ×ˢ
      (Finset.range (Nat.log 2 n + 1)),
      (fun x : ℕ × ℕ ↦ if x.1 ≤ x.2 then f x.1 x.2 else 0) a) = _
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    tauto
  · intro j hj
    rfl

private theorem smoothCore_scale_identity {n X : ℕ} (hX : 0 < X) :
    ((X : ℝ) / lambda (X : ℝ)) *
        Real.sqrt (((n : ℝ) / (X : ℝ)) * (T0 n X : ℝ)) =
      smoothCoreTerm n X := by
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have hlam : 0 < lambda (X : ℝ) := lambda_pos (by exact_mod_cast hX)
  unfold smoothCoreTerm
  rw [Real.sqrt_mul (div_nonneg (by positivity) hXr.le),
    Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
  have hsqrtX : Real.sqrt (X : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hXr)
  field_simp
  rw [Real.sq_sqrt hXr.le]
  ring

private theorem inner_smoothCore_le {C : ℝ} (hC : 0 < C)
    (hprime : ∀ i : ℕ, ((dyadicPrimeBlock i).card : ℝ) ≤
      C * (((2 ^ i : ℕ) : ℝ) / lambda ((2 ^ i : ℕ) : ℝ)))
    {n i : ℕ} (hn : 0 < n) :
    (∑ j ∈ Finset.Ico i (Nat.log 2 n + 1),
      2 * ((blockCoreCandidates n i j).card : ℝ) *
        ((dyadicPrimeBlock i).card : ℝ) *
          Real.sqrt ((dyadicPrimeBlock j).card : ℝ)) ≤
      (160 * C) * smoothCoreTerm n (2 ^ i) := by
  let X : ℕ := 2 ^ i
  let T : ℕ := T0 n X
  have hX : 0 < X := by simp [X]
  by_cases hTzero : T = 0
  · have hczero : ∀ j ∈ Finset.Ico i (Nat.log 2 n + 1),
        (blockCoreCandidates n i j).card = 0 := by
      intro j hj
      have hcard := blockCoreCandidates_card_le_T0
        (n := n) (i := i) (j := j) (Finset.mem_Ico.mp hj).1
      simpa [T, X, hTzero] using hcard
    have hsumzero : (∑ j ∈ Finset.Ico i (Nat.log 2 n + 1),
        2 * ((blockCoreCandidates n i j).card : ℝ) *
          ((dyadicPrimeBlock i).card : ℝ) *
            Real.sqrt ((dyadicPrimeBlock j).card : ℝ)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [hczero j hj]
      simp
    rw [hsumzero]
    exact mul_nonneg (by positivity) (smoothCoreTerm_nonneg n (2 ^ i))
  have hT : 0 < T := Nat.pos_of_ne_zero hTzero
  let Q : ℕ := n / (X * T)
  let B : ℝ := (n : ℝ) / (X : ℝ)
  have hTdiv : T ≤ n / X ^ 2 := by
    simpa [T] using T0_le_div n X hX
  have hXsqT : X ^ 2 * T ≤ n := by
    simpa [mul_comm] using (Nat.le_div_iff_mul_le (pow_pos hX 2)).1 hTdiv
  have hXT : X * T ≤ n := by
    calc
      X * T ≤ X ^ 2 * T := Nat.mul_le_mul_right T (Nat.le_pow (by norm_num : 0 < 2))
      _ ≤ n := hXsqT
  have hQ : 0 < Q := by
    dsimp [Q]
    exact Nat.div_pos hXT (Nat.mul_pos hX hT)
  have hlow : (T : ℝ) * (Q : ℝ) ≤ B := by
    have hnat : X * (T * Q) ≤ n := by
      simpa [Q, Nat.mul_assoc] using Nat.mul_div_le n (X * T)
    dsimp [B]
    rw [le_div_iff₀ (by exact_mod_cast hX)]
    exact_mod_cast (show T * Q * X ≤ n by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hnat)
  have hhigh : B ≤ 2 * (T : ℝ) * (Q : ℝ) := by
    have hden : 0 < X * T := Nat.mul_pos hX hT
    have hnlt : n < (Q + 1) * (X * T) := by
      apply Nat.lt_mul_of_div_lt (c := X * T)
      · simp [Q]
      · exact hden
    have hQone : 1 ≤ Q := hQ
    have hfactor : ((Q + 1 : ℕ) : ℝ) * (T : ℝ) ≤
        2 * (T : ℝ) * (Q : ℝ) := by
      exact_mod_cast (show (Q + 1) * T ≤ 2 * T * Q by
        calc
          (Q + 1) * T ≤ (2 * Q) * T :=
            Nat.mul_le_mul_right T (by omega)
          _ = 2 * T * Q := by ring)
    dsimp [B]
    rw [div_le_iff₀ (by exact_mod_cast hX)]
    calc
      (n : ℝ) ≤ ((Q + 1 : ℕ) : ℝ) * (X : ℝ) * (T : ℝ) := by
        exact_mod_cast (show n ≤ (Q + 1) * X * T by
          simpa [Nat.mul_assoc] using hnlt.le)
      _ = (X : ℝ) * (((Q + 1 : ℕ) : ℝ) * (T : ℝ)) := by ring
      _ ≤ (X : ℝ) * (2 * (T : ℝ) * (Q : ℝ)) := by gcongr
      _ = 2 * (T : ℝ) * (Q : ℝ) * (X : ℝ) := by ring
  have hcross := dyadicMinSqrtCrossover_le
    (T := (T : ℝ)) (B := B) (Q := Q) (i := i)
    (R := Nat.log 2 n + 1) (by exact_mod_cast hT) (by positivity) hQ hlow hhigh
  have hterm : ∀ j ∈ Finset.Ico i (Nat.log 2 n + 1),
      2 * ((blockCoreCandidates n i j).card : ℝ) *
          ((dyadicPrimeBlock i).card : ℝ) *
            Real.sqrt ((dyadicPrimeBlock j).card : ℝ) ≤
        (2 * ((dyadicPrimeBlock i).card : ℝ)) *
          (min (T : ℝ) (B / (2 : ℝ) ^ j) *
            Real.sqrt ((2 : ℝ) ^ (j + 1))) := by
    intro j hj
    have hij := (Finset.mem_Ico.mp hj).1
    have hcoreT : ((blockCoreCandidates n i j).card : ℝ) ≤ T := by
      exact_mod_cast blockCoreCandidates_card_le_T0 hij
    have hcoreDivNat := blockCoreCandidates_card_le_div_majorant n i j
    have hcoreDiv : ((blockCoreCandidates n i j).card : ℝ) ≤
        B / (2 : ℝ) ^ j := by
      calc
        ((blockCoreCandidates n i j).card : ℝ) ≤
            ((n / (2 ^ i * 2 ^ j) : ℕ) : ℝ) := by exact_mod_cast hcoreDivNat
        _ ≤ (n : ℝ) / ((2 ^ i * 2 ^ j : ℕ) : ℝ) := Nat.cast_div_le
        _ = B / (2 : ℝ) ^ j := by
          simp [B, X]
          ring
    have hcore : ((blockCoreCandidates n i j).card : ℝ) ≤
        min (T : ℝ) (B / (2 : ℝ) ^ j) := le_min hcoreT hcoreDiv
    have hblock : ((dyadicPrimeBlock j).card : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
      calc
        ((dyadicPrimeBlock j).card : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by
          exact_mod_cast dyadicPrimeBlock_card_le_pow j
        _ ≤ (2 : ℝ) ^ (j + 1) := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ))
            (Nat.le_succ j)
    have hsqrt := Real.sqrt_le_sqrt hblock
    have hmin : 0 ≤ min (T : ℝ) (B / (2 : ℝ) ^ j) := by
      exact le_min (by positivity) (by positivity)
    calc
      2 * ((blockCoreCandidates n i j).card : ℝ) *
          ((dyadicPrimeBlock i).card : ℝ) *
            Real.sqrt ((dyadicPrimeBlock j).card : ℝ) ≤
          2 * min (T : ℝ) (B / (2 : ℝ) ^ j) *
            ((dyadicPrimeBlock i).card : ℝ) *
              Real.sqrt ((dyadicPrimeBlock j).card : ℝ) := by gcongr
      _ ≤ 2 * min (T : ℝ) (B / (2 : ℝ) ^ j) *
            ((dyadicPrimeBlock i).card : ℝ) *
              Real.sqrt ((2 : ℝ) ^ (j + 1)) := by gcongr
      _ = (2 * ((dyadicPrimeBlock i).card : ℝ)) *
          (min (T : ℝ) (B / (2 : ℝ) ^ j) *
            Real.sqrt ((2 : ℝ) ^ (j + 1))) := by ring
  calc
    (∑ j ∈ Finset.Ico i (Nat.log 2 n + 1),
      2 * ((blockCoreCandidates n i j).card : ℝ) *
        ((dyadicPrimeBlock i).card : ℝ) *
          Real.sqrt ((dyadicPrimeBlock j).card : ℝ)) ≤
        ∑ j ∈ Finset.Ico i (Nat.log 2 n + 1),
          (2 * ((dyadicPrimeBlock i).card : ℝ)) *
            (min (T : ℝ) (B / (2 : ℝ) ^ j) *
              Real.sqrt ((2 : ℝ) ^ (j + 1))) := Finset.sum_le_sum hterm
    _ = (2 * ((dyadicPrimeBlock i).card : ℝ)) *
        ∑ j ∈ Finset.Ico i (Nat.log 2 n + 1),
          min (T : ℝ) (B / (2 : ℝ) ^ j) *
            Real.sqrt ((2 : ℝ) ^ (j + 1)) := by rw [Finset.mul_sum]
    _ ≤ (2 * ((dyadicPrimeBlock i).card : ℝ)) *
        (80 * Real.sqrt (B * T)) := by gcongr
    _ ≤ (2 * (C * ((X : ℝ) / lambda (X : ℝ)))) *
        (80 * Real.sqrt (B * T)) := by
      gcongr
      simpa [X] using hprime i
    _ = (160 * C) * smoothCoreTerm n X := by
      rw [← smoothCore_scale_identity hX]
      ring
    _ = (160 * C) * smoothCoreTerm n (2 ^ i) := by rfl

theorem universalSmoothCoreTerm_le_smoothCoreS3 :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      universalSmoothCoreTerm n ≤ C * smoothCoreS3 n := by
  obtain ⟨C, hC, hprime⟩ := exists_forall_dyadicPrimeCount_le_scale
  refine ⟨160 * C, mul_pos (by norm_num) hC, fun n hn ↦ ?_⟩
  have hblock : ∀ i : ℕ, ((dyadicPrimeBlock i).card : ℝ) ≤
      C * (((2 ^ i : ℕ) : ℝ) / lambda ((2 ^ i : ℕ) : ℝ)) := by
    intro i
    rw [dyadicPrimeBlock_eq_dyadicPrimes_majorant]
    exact hprime (2 ^ i)
  rw [universalSmoothCoreTerm,
    triangular_sum_eq_iterated n (fun i j ↦
      2 * ((blockCoreCandidates n i j).card : ℝ) *
        ((dyadicPrimeBlock i).card : ℝ) *
          Real.sqrt ((dyadicPrimeBlock j).card : ℝ))]
  calc
    (∑ i ∈ Finset.range (Nat.log 2 n + 1),
      ∑ j ∈ Finset.Ico i (Nat.log 2 n + 1),
        2 * ((blockCoreCandidates n i j).card : ℝ) *
          ((dyadicPrimeBlock i).card : ℝ) *
            Real.sqrt ((dyadicPrimeBlock j).card : ℝ)) ≤
        ∑ i ∈ Finset.range (Nat.log 2 n + 1),
          (160 * C) * smoothCoreTerm n (2 ^ i) := by
      apply Finset.sum_le_sum
      intro i hi
      exact inner_smoothCore_le hC hblock hn
    _ = (160 * C) * smoothCoreS3 n := by
      rw [smoothCoreS3, Finset.mul_sum]

private theorem nat_div_log_isBigO_scale_majorant :
    (fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ)) =O[atTop] scale := by
  apply Asymptotics.IsBigO.of_bound 1
  have hloglog : ∀ᶠ n : ℕ in atTop,
      1 ≤ Real.log (Real.log (n : ℝ)) :=
    (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop 1
  have hlogpos := (Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_gt_atTop 0
  filter_upwards [hloglog, hlogpos] with n hll hlog
  have hleft : 0 ≤ (n : ℝ) / Real.log (n : ℝ) := by positivity
  have hscale : 0 ≤ scale n := by
    unfold scale
    positivity
  rw [Real.norm_of_nonneg hleft, Real.norm_of_nonneg hscale, one_mul]
  unfold scale
  calc
    (n : ℝ) / Real.log (n : ℝ) ≤
        (n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) := by
      apply div_le_div_of_nonneg_right _ hlog.le
      simpa using mul_le_mul_of_nonneg_left hll (Nat.cast_nonneg n)
    _ = _ := rfl

theorem universalSmoothCoreTerm_isBigO_scale :
    universalSmoothCoreTerm =O[atTop] scale := by
  obtain ⟨C, hC, hpoint⟩ := universalSmoothCoreTerm_le_smoothCoreS3
  have hbridge : universalSmoothCoreTerm =O[atTop] smoothCoreS3 := by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with n hn
    rw [Real.norm_of_nonneg (universalSmoothCoreTerm_nonneg n),
      Real.norm_of_nonneg (smoothCoreS3_nonneg n)]
    exact hpoint n hn
  exact hbridge.trans <| smoothCoreS3_isBigO.trans nat_div_log_isBigO_scale_majorant

end

end Erdos888

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/SquarePart.lean` -/

/-!
# Erdős Problem 888: canonical squarefree parts

Every natural number is a square times a squarefree number.  This module
chooses such a decomposition and proves that, for a positive integer, both
factors are forced.  Thus the apparently choice-based definitions below are
canonical on the positive naturals.

The final section records finite-fiber facts in a form convenient for the
counting arguments used in the proof of Erdős Problem 888.
-/

namespace Erdos888

/-! ## Uniqueness -/

/-! ## Elementary bounds -/

/-! ## Finite fibers -/

end Erdos888

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/SquarefreeReduction.lean` -/

/-!
# Erdős Problem 888: reduction to squarefree integers

This file partitions an admissible set according to the root of the exact
square dividing each of its elements.  On a fixed fiber, division by that
square is injective and produces an admissible set of squarefree integers.
Consequently the unrestricted extremal function is bounded by a sum of the
squarefree extremal function at the rescaled parameters.
-/

namespace Erdos888

/-- All members of a finite set are squarefree. -/
def IsSquarefreeSet (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, Squarefree a

/-- There is a squarefree admissible set of cardinality `k`. -/
def squarefreeP (n k : ℕ) : Prop :=
  ∃ A : Finset ℕ, RequiredCondition A n ∧ IsSquarefreeSet A ∧ A.card = k

/-- The largest cardinality of a squarefree admissible subset of
`{1, ..., n}`. -/
noncomputable def squarefreeExtremalSize (n : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (squarefreeP n) n

theorem squarefreeP_zero (n : ℕ) : squarefreeP n 0 := by
  exact ⟨∅, requiredCondition_empty n, by simp [IsSquarefreeSet]⟩

theorem squarefreeP_squarefreeExtremalSize (n : ℕ) :
    squarefreeP n (squarefreeExtremalSize n) := by
  classical
  unfold squarefreeExtremalSize
  exact Nat.findGreatest_spec (P := squarefreeP n) (m := 0)
    (Nat.zero_le n) (squarefreeP_zero n)

theorem card_le_squarefreeExtremalSize {A : Finset ℕ} {n : ℕ}
    (hA : RequiredCondition A n) (hsf : IsSquarefreeSet A) :
    A.card ≤ squarefreeExtremalSize n := by
  classical
  unfold squarefreeExtremalSize
  exact Nat.le_findGreatest (P := squarefreeP n)
    (requiredCondition_card_le hA) ⟨A, hA, hsf, rfl⟩

/-! ## The analytic cost of the square-part decomposition -/

end Erdos888

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/UpperBound.lean` -/

section
/-!
# Erdős Problem 888: upper-bound assembly

This file is the interface between the block estimates and the extremal
functions.  The four terms in `SquarefreeBlockEstimate` correspond to the
exceptional (one or fewer prime factors), rectangle (`S₁`), core (`S₂`),
and smooth-core (`S₃`) contributions in the mathematical proof.

There are no number-theoretic assumptions hidden in this interface: a block
estimate has to bound every squarefree admissible set, and each of its four
explicit terms has to satisfy the asserted asymptotic estimate.  The theorem
below merely performs the finite-maximum and Big-O assembly.  The separate
square-part reduction then turns the squarefree estimate into the unrestricted
one.
-/

open _root_.Filter _root_.Asymptotics

namespace Erdos888

/-! ## The arithmetic core graphs satisfy the generic coloured-KST API -/

/-- Canonical cores occurring in an occupied block lie in the corresponding
set-independent arithmetic candidate set. -/
theorem squarefreeBlockCoreSet_subset_blockCoreCandidates
    {A : Finset ℕ} {n i j : ℕ} (hA : RequiredCondition A n)
    (hij : i ≤ j) :
    squarefreeBlockCoreSet A i j ⊆ blockCoreCandidates n i j := by
  intro c hc
  have hs := squarefreeBlockCoreSet_spec hA hc
  have hcn : c ≤ n := by
    calc
      c = c * 1 * 1 := by simp
      _ ≤ c * 2 ^ i * 2 ^ j :=
        Nat.mul_le_mul (Nat.mul_le_mul_left c Nat.one_le_two_pow)
          Nat.one_le_two_pow
      _ ≤ n := hs.2.2.1
  exact mem_blockCoreCandidates.mpr
    ⟨hs.1, hcn, hij, hs.2.1, hs.2.2.1, hs.2.2.2⟩

/-- The actual KST bound of a canonical occupied block is bounded by the
set-independent candidate-core expression. -/
theorem squarefreeBlockBound_le_universalBlockKSTBound
    {A : Finset ℕ} {n i j : ℕ} (hA : RequiredCondition A n)
    (hij : i ≤ j) :
    squarefreeBlockBound A i j ≤ universalBlockKSTBound n i j := by
  have hcard := Finset.card_le_card
    (squarefreeBlockCoreSet_subset_blockCoreCandidates hA hij)
  have hT : ((squarefreeBlockCoreSet A i j).card : ℝ) ≤
      (blockCoreCandidates n i j).card := by exact_mod_cast hcard
  have htq := threeQuarterRoot_mono (Nat.cast_nonneg _) hT
  unfold squarefreeBlockBound universalBlockKSTBound
  dsimp
  simpa [blockThreeQuarterRoot, threeQuarterRoot] using (show
    2 * ((squarefreeBlockCoreSet A i j).card : ℝ) *
          ((dyadicPrimeBlock j).card : ℝ) +
        2 * ((squarefreeBlockCoreSet A i j).card : ℝ) *
          ((dyadicPrimeBlock i).card : ℝ) *
            Real.sqrt ((dyadicPrimeBlock j).card : ℝ) +
        2 * threeQuarterRoot
          ((squarefreeBlockCoreSet A i j).card : ℝ) *
            ((dyadicPrimeBlock i).card : ℝ) *
              ((dyadicPrimeBlock j).card : ℝ) ≤
      2 * ((blockCoreCandidates n i j).card : ℝ) *
          ((dyadicPrimeBlock j).card : ℝ) +
        2 * ((blockCoreCandidates n i j).card : ℝ) *
          ((dyadicPrimeBlock i).card : ℝ) *
            Real.sqrt ((dyadicPrimeBlock j).card : ℝ) +
        2 * threeQuarterRoot ((blockCoreCandidates n i j).card : ℝ) *
          ((dyadicPrimeBlock i).card : ℝ) *
            ((dyadicPrimeBlock j).card : ℝ) by gcongr)

theorem occupiedBlockIndices_subset_triangularBlockIndices
    {A : Finset ℕ} {n : ℕ} (hA : RequiredCondition A n) :
    occupiedBlockIndices A ⊆ triangularBlockIndices n := by
  intro ij hij
  have hlog := occupiedBlockIndices_lt_log_add_one hA hij
  have hord := occupiedBlockIndices_fst_le_snd hij
  exact mem_triangularBlockIndices.mpr ⟨hlog.1, hlog.2, hord⟩

/-- The sum of the actual canonical block bounds is controlled by the
universal triangular majorant. -/
theorem sum_squarefreeBlockBound_le_universalNonexceptionalTerm
    {A : Finset ℕ} {n : ℕ} (hA : RequiredCondition A n) :
    (∑ ij ∈ occupiedBlockIndices A,
      squarefreeBlockBound A ij.1 ij.2) ≤ universalNonexceptionalTerm n := by
  rw [← sum_universalBlockKSTBound_eq n]
  calc
    (∑ ij ∈ occupiedBlockIndices A,
        squarefreeBlockBound A ij.1 ij.2) ≤
        ∑ ij ∈ occupiedBlockIndices A,
          universalBlockKSTBound n ij.1 ij.2 := by
      apply Finset.sum_le_sum
      intro ij hij
      exact squarefreeBlockBound_le_universalBlockKSTBound hA
        (occupiedBlockIndices_fst_le_snd hij)
    _ ≤ ∑ ij ∈ triangularBlockIndices n,
        universalBlockKSTBound n ij.1 ij.2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (occupiedBlockIndices_subset_triangularBlockIndices hA)
      intro ij hij hnot
      exact universalBlockKSTBound_nonneg n ij.1 ij.2

/-! ## Exceptional elements and the unconditional finite block estimate -/

/-- Set-independent finite majorant for the whole squarefree admissible set. -/
noncomputable def universalExceptionalTerm (n : ℕ) : ℝ :=
  1 + Nat.primeCounting n

noncomputable def universalSquarefreeBlockBound (n : ℕ) : ℝ :=
  universalExceptionalTerm n + universalNonexceptionalTerm n

theorem card_cast_le_universalSquarefreeBlockBound
    {A : Finset ℕ} {n : ℕ} (hA : RequiredCondition A n)
    (hsf : IsSquarefreeSet A) :
    (A.card : ℝ) ≤ universalSquarefreeBlockBound n := by
  calc
    (A.card : ℝ) ≤ (exceptionalPart A).card +
        ∑ ij ∈ occupiedBlockIndices A,
          squarefreeBlockBound A ij.1 ij.2 :=
      card_le_exceptional_add_sum_squarefreeBlockBound hA hsf
    _ ≤ (1 + Nat.primeCounting n : ℕ) +
        universalNonexceptionalTerm n := by
      gcongr
      · exact_mod_cast exceptionalPart_card_le_one_add_primeCounting hA hsf
      · exact sum_squarefreeBlockBound_le_universalNonexceptionalTerm hA
    _ = universalSquarefreeBlockBound n := by
      simp [universalSquarefreeBlockBound, universalExceptionalTerm]

theorem natDivLambda_isBigO_scale :
    (fun n : ℕ ↦ (n : ℝ) / lambda (n : ℝ)) =O[atTop] scale := by
  refine IsBigO.of_bound 2 ?_
  have hlog := (Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hloglog := (Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop 1
  filter_upwards [hlog, hloglog, eventually_ge_atTop 1] with n hnlog hnloglog hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlam : 0 < lambda (n : ℝ) := lambda_pos (by exact_mod_cast hn)
  have hrealLog : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hnlog
  have hlam_ge : Real.log (n : ℝ) ≤ lambda (n : ℝ) := by
    rw [lambda_eq_one_add_log hnpos.ne']
    linarith
  have hleft : 0 ≤ (n : ℝ) / lambda (n : ℝ) :=
    div_nonneg hnpos.le hlam.le
  have hright : 0 ≤ scale n := by
    rw [scale]
    positivity
  rw [Real.norm_of_nonneg hleft, Real.norm_of_nonneg hright]
  calc
    (n : ℝ) / lambda (n : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_left hnpos.le hrealLog hlam_ge
    _ ≤ scale n := by
      rw [scale]
      calc
        (n : ℝ) / Real.log (n : ℝ) =
            ((n : ℝ) / Real.log (n : ℝ)) * 1 := by ring
        _ ≤ ((n : ℝ) / Real.log (n : ℝ)) *
            Real.log (Real.log (n : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hnloglog
            (div_nonneg hnpos.le hrealLog.le)
        _ = (n : ℝ) * Real.log (Real.log (n : ℝ)) /
            Real.log (n : ℝ) := by ring
    _ ≤ 2 * scale n := by linarith

theorem universalExceptionalTerm_isBigO_scale :
    universalExceptionalTerm =O[atTop] scale := by
  have hone : (fun _n : ℕ ↦ (1 : ℝ)) =O[atTop] scale := by
    apply IsBigO.of_bound 1
    filter_upwards [scale_tendsto_atTop.eventually_ge_atTop 1] with n hn
    rw [norm_one, Real.norm_of_nonneg (zero_le_one.trans hn)]
    simpa using hn
  have hpi : (fun n : ℕ ↦ (Nat.primeCounting n : ℝ)) =O[atTop] scale :=
    primeCounting_isBigO_scale.trans natDivLambda_isBigO_scale
  change (fun n : ℕ ↦ (1 : ℝ) + (Nat.primeCounting n : ℝ)) =O[atTop] scale
  exact hone.add hpi

theorem universalSquarefreeBlockBound_nonneg (n : ℕ) :
    0 ≤ universalSquarefreeBlockBound n := by
  unfold universalSquarefreeBlockBound universalNonexceptionalTerm
  have hc := universalCoreTerm_nonneg n
  have hs := universalSmoothCoreTerm_nonneg n
  have hr := universalRectangleTerm_nonneg n
  have he : 0 ≤ universalExceptionalTerm n := by
    unfold universalExceptionalTerm
    positivity
  positivity

/-- Final assembly once the two remaining analytic bridge theorems are
available.  The rectangle bridge is already unconditional. -/
theorem universalSquarefreeBlockBound_isBigO_scale_of_core_smooth
    (hcore : universalCoreTerm =O[atTop] scale)
    (hsmooth : universalSmoothCoreTerm =O[atTop] scale) :
    universalSquarefreeBlockBound =O[atTop] scale := by
  have hnonexceptional : universalNonexceptionalTerm =O[atTop] scale := by
    change (fun n ↦ universalCoreTerm n + universalSmoothCoreTerm n +
      universalRectangleTerm n) =O[atTop] scale
    exact (hcore.add hsmooth).add
      RectangleBridge.universalRectangleTerm_isBigO_scale
  change (fun n ↦ universalExceptionalTerm n + universalNonexceptionalTerm n)
    =O[atTop] scale
  exact universalExceptionalTerm_isBigO_scale.add hnonexceptional

theorem squarefreeExtremalSize_isBigO_scale_of_core_smooth
    (hcore : universalCoreTerm =O[atTop] scale)
    (hsmooth : universalSmoothCoreTerm =O[atTop] scale) :
    (fun n : ℕ ↦ (squarefreeExtremalSize n : ℝ)) =O[atTop] scale := by
  have hdom : (fun n : ℕ ↦ (squarefreeExtremalSize n : ℝ))
      =O[atTop] universalSquarefreeBlockBound := by
    apply IsBigO.of_bound 1
    filter_upwards with n
    obtain ⟨A, hA, hsf, hcard⟩ := squarefreeP_squarefreeExtremalSize n
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (universalSquarefreeBlockBound_nonneg n), one_mul]
    simpa [hcard] using card_cast_le_universalSquarefreeBlockBound hA hsf
  exact hdom.trans
    (universalSquarefreeBlockBound_isBigO_scale_of_core_smooth hcore hsmooth)

/-- Unconditional squarefree upper bound. -/
theorem squarefreeExtremalSize_isBigO_scale :
    (fun n : ℕ ↦ (squarefreeExtremalSize n : ℝ)) =O[atTop] scale :=
  squarefreeExtremalSize_isBigO_scale_of_core_smooth
    CoreBridge.universalCoreTerm_isBigO_scale
    universalSmoothCoreTerm_isBigO_scale

end Erdos888

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos1102.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
This is a Lean formalization of a solution to Erdős Problem 1102.
https://www.erdosproblems.com/forum/thread/1102

Informal authors:
- Wouter van Doorn
- Terence Tao

Formal authors:
- Aristotle
- Wouter van Doorn

URLs:
- https://www.erdosproblems.com/forum/thread/1102#post-4415
- https://github.com/Woett/Lean-files/blob/main/ErdosProblem1102PropertyP.lean
- https://github.com/Woett/Lean-files/blob/main/ErdosProblem1102PropertyQDensity.lean
- https://github.com/Woett/Lean-files/blob/main/ErdosProblem1102PropertyOverP.lean
- https://github.com/Woett/Lean-files/blob/main/ErdosProblem1102PropertyQFastGrowing.lean
- https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1102.lean
-/
/-
We say that a sequence of positive integers $A$ has:

- property $P$ if, for all positive integers $n$, there are only finitely many
  $a \in A$ such that $n+a$ is squarefree.
- property $Q$ if there exist infinitely many positive integers $n$ such that
  $n+a$ is squarefree for all $a \in A$ with $a < n$.
- property $\overline{P}$ if there exist infinitely many positive integers $n$
  such that $n+a$ is squarefree for all $a \in A$.
- property $\overline{P}_\infty$ if there exist infinitely many positive
  integers $n$ such that $n+a$ is squarefree for all but finitely many $a \in
  A$.

Solving Erdős Problem #1102 (https://www.erdosproblems.com/1102), Terence Tao
and I managed to prove tight bounds on the possible densities of sequences with
one of the above properties.

W. van Doorn and T. Tao, Growth rates of sequences governed by the squarefree
properties of their translates. arXiv:2512.01087 (2025).

Thanks to Aristotle from Harmonic (aristotle-harmonic@harmonic.fun), the proof
of the following theorem is formalized in the Lean file below:

Any sequence with property $P$ has density $0$. On the other hand, the decay
rate of this density can be arbitrarily slow.

At the very end you can find the (relevant parts of the) statement of Erdős
Problem #1102 taken from the Formal Conjectures project by Google DeepMind,
which we also prove.

https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1102.lean

-/

-- The concatenated generated proof sections need these focused linter
-- suppressions and resource budgets while avoiding broad linter disables.

set_option maxHeartbeats 50000000

namespace Erdos1102

attribute [local instance] Classical.propDecidable

-- The generated density-P construction needs extended heartbeat, recursion,

end Erdos1102

/- ---------------------------------------------------------------------------- -/
/- Concatenated from ErdosProblem1102PropertyQDensity.lean -/
namespace Erdos1102b

/-
We say that a sequence of positive integers $A$ has:

- property $P$ if, for all positive integers $n$, there are only finitely many
  $a \in A$ such that $n+a$ is squarefree.
- property $Q$ if there exist infinitely many positive integers $n$ such that
  $n+a$ is squarefree for all $a \in A$ with $a < n$.
- property $\overline{P}$ if there exist infinitely many positive integers $n$
  such that $n+a$ is squarefree for all $a \in A$.
- property $\overline{P}_\infty$ if there exist infinitely many positive
  integers $n$ such that $n+a$ is squarefree for all but finitely many $a \in
  A$.

Solving Erdős Problem #1102 (https://www.erdosproblems.com/1102), Terence Tao
and I managed to prove tight bounds on the possible densities of sequences with
one of the above properties.

W. van Doorn and T. Tao, Growth rates of sequences governed by the squarefree
properties of their translates. arXiv:2512.01087 (2025).

Thanks to Aristotle from Harmonic (aristotle-harmonic@harmonic.fun), the proof
of the following theorem is formalized in the Lean file below:

Any sequence with property $Q$ has upper density at most $6/\pi^2$. On the other
hand, sequences with property $Q$ exist which have natural density equal to
$6/\pi^2$.

At the very end you can find the (relevant parts of the) statement of Erdős
Problem #1102 taken from the Formal Conjectures project by Google DeepMind,
which we also prove.

https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1102.lean

-/

open Squarefree _root_.Set Order _root_.Filter _root_.Topology

attribute [local instance] Classical.propDecidable

noncomputable section

/-
SF is the set of squarefree numbers.
-/
def SF : Set ℕ := {n | Squarefree n}

/-
A set A has property Q if for infinitely many n, n+a is squarefree for all a in A with a < n.
-/

/-
A set A is admissible if for every prime p, there is a residue class mod p^2 that A avoids.
-/
lemma sum_moebius_sq_dvd_eq_indicator (n : ℕ) (hn : n > 0) :
    ∑ d ∈ (Finset.Icc 1 n).filter (fun d => d^2 ∣ n), ArithmeticFunction.moebius d = if Squarefree n then 1 else 0 := by
      -- Let $k$ be the product of the primes dividing $n$.
      set k := ∏ p ∈ Nat.primeFactors n, p ^ (Nat.factorization n p / 2) with hk_def
      -- If $n$ is not squarefree, then $k > 1$.
      by_cases h_squarefree : Squarefree n
      · -- If $n$ is squarefree, then the only divisor $d$ such that $d^2 \mid n$ is $d = 1$.
        have h_divisors : ∀ d ∈ Finset.Icc 1 n, d^2 ∣ n → d = 1 := by
          exact fun d hd hdn => by
            have := h_squarefree.squarefree_of_dvd hdn
            rw [ sq, Nat.squarefree_mul_iff ] at this
            aesop
        rw [ Finset.sum_eq_single 1 ]
        all_goals
          norm_num [ h_squarefree ]
        · exact fun b hb₁ hb₂ hb₃ hb₄ => False.elim <| hb₄ <| h_divisors b ( Finset.mem_Icc.mpr ⟨ hb₁, hb₂ ⟩ ) hb₃
        · linarith
      · -- If $n$ is not squarefree, then $k > 1$ and the sum becomes $\sum_{d \mid k} \mu(d)$.
        have h_sum_divisors : (∑ d ∈ Finset.filter (fun d => d^2 ∣ n) (Finset.Icc 1 n), (ArithmeticFunction.moebius d)) = (∑ d ∈ Nat.divisors k, (ArithmeticFunction.moebius d)) := by
          have h_sum_divisors : Finset.filter (fun d => d^2 ∣ n) (Finset.Icc 1 n) = Nat.divisors k := by
            ext d
            constructor
            all_goals
              intro hd
            all_goals
              simp_all +decide
            · -- Since $d^2 \mid n$, for each prime $p$ dividing $d$, we have $2 \cdot \text{exponent}(p \text  {  in } d) \leq \text{exponent}(p \text{ in } n)$.
              have h_exp : ∀ p ∈ Nat.primeFactors d, 2 * (Nat.factorization d p) ≤ Nat.factorization n p := by
                intro p hp
                have := Nat.factorization_le_iff_dvd ( by aesop ) ( by aesop ) |>.2 hd.2
                aesop
              -- Since $d^2 \mid n$, for each prime $p$ dividing $d$, we have $d.factorization p \leq (Nat.factorization n p) / 2$.
              have h_exp_le : ∀ p ∈ Nat.primeFactors d, d.factorization p ≤ (Nat.factorization n p) / 2 := by
                exact fun p hp => by
                  rw [ Nat.le_div_iff_mul_le zero_lt_two ]
                  linarith [ h_exp p hp ]
              refine ⟨ ?_, Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero (n.factorization p / 2) <| Nat.ne_of_gt <| Nat.pos_of_mem_primeFactors hp ⟩
              conv_lhs => rw [ ← Nat.prod_factorization_pow_eq_self ( by linarith : d ≠ 0 ) ]
              rw [ ← Finset.prod_sdiff <| show d.primeFactors ⊆ n.primeFactors from Nat.primeFactors_mono ( dvd_of_mul_left_dvd hd.2 ) <| by aesop ]
              exact dvd_mul_of_dvd_right ( Finset.prod_dvd_prod_of_dvd _ _ fun p hp => pow_dvd_pow p ( h_exp_le p hp ) ) _
            · refine ⟨ ⟨ Nat.pos_of_dvd_of_pos hd.1 ( Finset.prod_pos fun p hp => pow_pos ( Nat.pos_of_mem_primeFactors hp ) (n.factorization p / 2) ), Nat.le_trans ( Nat.le_of_dvd ( Finset.prod_pos fun p hp => pow_pos ( Nat.pos_of_mem_primeFactors hp ) (n.factorization p / 2) ) hd.1 ) ?_ ⟩, ?_ ⟩
              · conv_rhs => rw [ ← Nat.prod_factorization_pow_eq_self hn.ne' ]
                exact Finset.prod_le_prod' fun p hp => pow_le_pow_right₀ ( Nat.pos_of_mem_primeFactors hp ) ( Nat.div_le_self _ _ )
              · refine dvd_trans ( pow_dvd_pow_of_dvd hd.1 2 ) ?_
                conv_rhs => rw [ ← Nat.prod_factorization_pow_eq_self hn.ne' ]
                rw [ ← Finset.prod_pow ]
                exact Finset.prod_dvd_prod_of_dvd _ _ fun p hp => by
                  rw [ ← pow_mul ]
                  exact pow_dvd_pow _ ( Nat.div_mul_le_self _ _ )
          congr
        -- Since $k > 1$, we can apply the property of the Möbius function that $\sum_{d \mid k} \mu(d ( )  = 0$.
        have h_moebius_sum : ∀ {m : ℕ}, 1 < m → (∑ d ∈ Nat.divisors m, (ArithmeticFunction.moebius d)) = 0 := by
          intros m hm_gt_one
          have h_moebius_sum : (∑ d ∈ Nat.divisors m, (ArithmeticFunction.moebius d)) = (ArithmeticFunction.moebius * ArithmeticFunction.zeta) m := by
            exact Eq.symm ArithmeticFunction.coe_mul_zeta_apply
          simp_all +decide [ ArithmeticFunction.moebius_mul_coe_zeta ]
          exact if_neg hm_gt_one.ne'
        rw [ if_neg h_squarefree, h_sum_divisors, h_moebius_sum ]
        contrapose! h_squarefree
        -- If $k \leq 1$, then for all primes $p$ dividing $n$, we have $p^{Nat.factorization n p / 2} \leq 1$, which implies $Nat.factorization n p / 2 = 0$, hence $Nat.factorization n p < 2$.
        have h_factorization : ∀ p ∈ Nat.primeFactors n, Nat.factorization n p < 2 := by
          exact fun p hp => Nat.lt_succ_of_le ( Nat.le_of_not_lt fun h => h_squarefree.not_gt <| lt_of_lt_of_le ( by exact one_lt_pow₀ ( Nat.Prime.one_lt <| Nat.prime_of_mem_primeFactors hp ) <| Nat.ne_of_gt <| Nat.div_pos ( by linarith ) zero_lt_two ) <| Nat.le_of_dvd ( Finset.prod_pos fun q hq => pow_pos ( Nat.Prime.pos <| Nat.prime_of_mem_primeFactors hq ) _ ) <| Finset.dvd_prod_of_mem _ hp )
        rw [ Nat.squarefree_iff_prime_squarefree ]
        intro p pp dp
        specialize h_factorization p
        simp_all +decide [← sq]
        exact absurd ( h_factorization ( dvd_of_mul_left_dvd dp ) hn.ne' ) ( by have := Nat.factorization_le_iff_dvd ( by aesop ) ( by aesop ) |>.2 dp; aesop )

/-
The number of squarefree integers up to N is equal to the sum of mu(d) * floor(N/d^2) for d up to sqrt(N).
-/
lemma sum_squarefree_indicator_eq_sum_moebius_floor (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (if Squarefree n then 1 else 0 : ℤ) = ∑ d ∈ Finset.Icc 1 (Nat.sqrt N), (ArithmeticFunction.moebius d) * (N / d ^ 2 : ℤ) := by
      -- We'll use the fact that if the condition holds for all $n \leq N$, then the sums are equal.
      have h_sum_eq : ∀ n ∈ Finset.Icc 1 N, (if Squarefree n then 1 else 0) = ∑ d ∈ Finset.Icc 1 (Nat.sqrt N), (ArithmeticFunction.moebius d) * (if d^2 ∣ n then 1 else 0) := by
        intro n hn
        have h_sum : ∑ d ∈ Finset.filter (fun d => d^2 ∣ n) (Finset.Icc 1 (Nat.sqrt N)), (ArithmeticFunction.moebius d) = (if Squarefree n then 1 else 0) := by
          have h_sum : ∑ d ∈ Finset.filter (fun d => d^2 ∣ n) (Finset.Icc 1 n), (ArithmeticFunction.moebius d) = (if Squarefree n then 1 else 0) := by
            convert sum_moebius_sq_dvd_eq_indicator n ( Finset.mem_Icc.mp hn |>.1 ) using 1
          rw [ ← h_sum, Finset.sum_subset ]
          · simp +contextual [ Finset.subset_iff ]
            exact fun x hx₁ hx₂ hx₃ => Nat.le_of_dvd ( Finset.mem_Icc.mp hn |>.1 ) ( dvd_of_mul_left_dvd hx₃ )
          · simp +zetaDelta at *
            exact fun x hx₁ hx₂ hx₃ hx₄ => False.elim <| hx₄ hx₁ ( Nat.le_sqrt.mpr <| by nlinarith [ Nat.le_of_dvd ( by linarith ) hx₃ ] ) hx₃
        simp_all +decide [ Finset.sum_ite ]
      -- By interchanging the order of summation, we can rewrite the right-hand side of the equation.
      have h_interchange : (∑ n ∈ Finset.Icc 1 N, (∑ d ∈ Finset.Icc 1 (Nat.sqrt N), (ArithmeticFunction.moebius d) * (if d^2 ∣ n then 1 else 0))) = (∑ d ∈ Finset.Icc 1 (Nat.sqrt N), (ArithmeticFunction.moebius d) * (∑ n ∈ Finset.Icc 1 N, (if d^2 ∣ n then 1 else 0))) := by
        rw [ Finset.sum_comm, Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _ ]
      convert h_interchange using 1
      · exact Finset.sum_congr rfl h_sum_eq
      · refine Finset.sum_congr rfl fun x hx => ?_
        simp +zetaDelta at *
        rw [
          show Finset.filter ( fun y => x ^ 2 ∣ y ) ( Finset.Icc 1 N ) = Finset.image ( fun y => x ^ 2 * y ) ( Finset.Icc 1 ( N / x ^ 2 ) ) from ?_,
          Finset.card_image_of_injective _ fun y z h => mul_left_cancel₀ ( pow_ne_zero 2 ( by linarith : x ≠ 0 ) ) h
        ]
        focus
          norm_num
        -- To prove equality of finite sets, we show each set is a subset of the other.
        apply Finset.ext
        intro y
        simp
        exact ⟨ fun h => ⟨ y / x ^ 2, ⟨ Nat.div_pos ( Nat.le_of_dvd h.1.1 h.2 ) ( pow_pos ( by linarith ) 2 ), Nat.div_le_div_right h.1.2 ⟩, Nat.mul_div_cancel' h.2 ⟩, by rintro ⟨ a, ⟨ ha₁, ha₂ ⟩, rfl ⟩ ; exact ⟨ ⟨ by nlinarith [ pow_pos ( by linarith : 0 < x ) 2 ], by nlinarith [ Nat.div_mul_le_self N ( x ^ 2 ) ] ⟩, by norm_num ⟩ ⟩

/-
The partial sums of mu(d)/d^2 converge to 6/pi^2.
-/
lemma sum_moebius_div_sq_tendsto : Filter.Tendsto (fun k => ∑ d ∈ Finset.Icc 1 k, (ArithmeticFunction.moebius d : ℝ) / d ^ 2) Filter.atTop (nhds (6 / Real.pi ^ 2)) := by
  -- We know that $\sum_{d=1}^{\infty} \frac{\mu(d)}{d^2} = \frac{1}{\zeta(2)}$.
  have h_sum : ∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) / (d ^ 2 : ℝ) = 1 / (Real.pi ^ 2 / 6) := by
    -- By definition of $L(2, \mu)$, we know that $L(2, \mu) = \sum_{d=1}^{\infty} \frac{\mu(d)}{d^2}$.
    have h_L2_mu : (∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) / (d ^ 2 : ℝ)) = (riemannZeta 2)⁻¹ := by
      have h_L2_mu : (∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) / (d ^ 2 : ℝ)) = (LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) 2) := by
        norm_num [ LSeries ]
        convert Complex.ofReal_tsum _
        norm_num [ LSeries.term ]
        aesop
      have h_L2_mu : (LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) 2) * (riemannZeta 2) = 1 := by
        convert ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius _ using 1
        focus
          rw [ mul_comm ]
        focus
          rw [ ArithmeticFunction.LSeries_zeta_eq_riemannZeta ]
        · norm_num
        · norm_num
      exact eq_inv_of_mul_eq_one_left <| by aesop
    -- We know that $\zeta(2) = \frac{\pi^2}{6}$.
    have h_zeta2 : riemannZeta 2 = Real.pi ^ 2 / 6 := by
      exact riemannZeta_two
    simp_all +decide [ Complex.ext_iff, sq ]
    norm_cast
  convert h_sum ▸ Summable.hasSum _ |> HasSum.tendsto_sum_nat |> Filter.Tendsto.comp <| Filter.tendsto_add_atTop_nat 1 using 2 <;> norm_num [ Finset.sum_Ico_eq_sub ]
  · erw [ Finset.sum_Ico_eq_sub _ _ ]
    all_goals
      norm_num
  · exact ( by contrapose! h_sum; erw [ tsum_eq_zero_of_not_summable h_sum ] ; positivity )

/-
The upper density of a set A of natural numbers.
-/

/-
The number of integers in an interval of length L that are congruent to a modulo m is L/m + O(1).
-/
lemma sum_inv_sq_tail_bound (n : ℕ) (hn : n > 0) :
  ∑' k : ℕ, (if k > n then 1 / (k : ℝ)^2 else 0) ≤ 1 / (n : ℝ) := by
    -- We compare the sum to an integral and use the fact that the integral of $1/x^2$ is $1/x$.
    have h_integral_comparison : ∀ n : ℕ, (n > 0) → (∑' k : ℕ, if k > n then (1 : ℝ) / k^2 else 0) ≤ ∑' k : ℕ, (1 : ℝ) / ((k + n) * (k + n + 1)) := by
      -- By shifting the index of summation, we can rewrite the sum as starting from $k = 1$ to infinity.
      have h_shift : ∀ (n : ℕ) (hn : n > 0), (∑' k : ℕ, if k > n then (1 : ℝ) / k^2 else 0) = (∑' k : ℕ, (1 : ℝ) / (k + n + 1)^2) := by
        intro n hn
        rw [ ← Summable.sum_add_tsum_nat_add n.succ ]
        focus
          norm_num [ add_assoc, add_left_comm, add_comm ]
        · exact Finset.sum_eq_zero fun x hx => if_neg <| by linarith [ Finset.mem_range.mp hx ]
        · exact Summable.of_nonneg_of_le ( fun k => by positivity ) ( fun k => by aesop ) ( Real.summable_one_div_nat_pow.2 one_lt_two )
      intro n hn
      rw [ h_shift n hn ]
      refine Summable.tsum_le_tsum ?_ ?_ ?_
      · exact fun k => by
          gcongr
          nlinarith
      · exact_mod_cast summable_nat_add_iff ( n + 1 ) |>.2 <| Real.summable_one_div_nat_pow.2 one_lt_two
      · exact Summable.of_nonneg_of_le ( fun k => by positivity ) ( fun k => by rw [ div_le_div_iff₀ ] <;> norm_cast <;> ring_nf <;> nlinarith ) ( summable_nat_add_iff n |>.2 <| Real.summable_one_div_nat_pow.2 one_lt_two )
    -- The series $\sum_{k=n+1}^\infty \frac{1}{k(k-1)}$ is a telescoping series.
    have h_telescoping : ∀ (N : ℕ), (∑ k ∈ Finset.range N, (1 : ℝ) / ((k + n) * (k + n + 1))) = (1 : ℝ) / n - (1 : ℝ) / (N + n) := by
      intro N
      induction N
      all_goals
        simp_all +decide [ Finset.sum_range_succ ]
      -- Combine and simplify the terms on the left-hand side.
      field_simp
      ring
    -- By the properties of the telescoping series, we can conclude that the sum of the series is bounded above by $1/n$.
    have h_sum_bound : Filter.Tendsto (fun N : ℕ => (∑ k ∈ Finset.range N, (1 : ℝ) / ((k + n) * (k + n + 1)))) Filter.atTop (nhds ((1 : ℝ) / n)) := by
      simpa only [ h_telescoping ] using by simpa using tendsto_const_nhds.sub ( (show Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹) Filter.atTop (nhds 0) from tendsto_inv_atTop_nhds_zero_nat).comp ( Filter.tendsto_add_atTop_nat n ) )
    exact le_trans ( h_integral_comparison n hn ) ( le_of_tendsto_of_tendsto' ( by exact ( Summable.hasSum ( by exact by { by_contra h; exact not_tendsto_atTop_of_tendsto_nhds ( h_sum_bound ) <| by exact not_summable_iff_tendsto_nat_atTop_of_nonneg ( fun _ => by positivity ) |>.1 h } ) |> HasSum.tendsto_sum_nat ) ) h_sum_bound fun N => by aesop )

/-
The number of multiples of k in the interval (a, b] is at most (b-a)/k + 1.
-/
lemma sum_moebius_div_sq_tail_bound (k : ℕ) (hk : k > 0) :
  abs (∑' d : ℕ, (if d > k then (ArithmeticFunction.moebius d : ℝ) / d ^ 2 else 0)) ≤ 1 / (k : ℝ) := by
    -- By Lemma `sum_inv_sq_tail_bound`, we know that $\sum_{d > k} \frac{1}{d^2} \le \frac{1}{k}$.
    have h_sum_inv_sq_tail_bound : (∑' (d : ℕ), if k < d then (1 : ℝ) / d ^ 2 else 0) ≤ 1 / (k : ℝ) := by
      exact sum_inv_sq_tail_bound k hk
    refine le_trans
      (b := ‖∑' d : ℕ, (if d > k then (ArithmeticFunction.moebius d : ℝ) / d ^ 2 else 0)‖)
      ( le_of_eq <| ?_ ) ?_
    · rw [ ← Real.norm_eq_abs ]
    refine le_trans
      (b := ∑' d : ℕ, ‖if d > k then (ArithmeticFunction.moebius d : ℝ) / d ^ 2 else 0‖)
      ( norm_tsum_le_tsum_norm ?_ ) ?_
    · refine Summable.of_nonneg_of_le ( fun i => norm_nonneg (if i > k then (ArithmeticFunction.moebius i : ℝ) / i ^ 2 else 0) ) ( fun i => ?_ ) ( Real.summable_one_div_nat_pow.2 one_lt_two )
      split_ifs
      all_goals
        norm_num [ ArithmeticFunction.moebius ]
      split_ifs
      all_goals
        norm_num
    · refine (Summable.tsum_le_tsum ?_ ?_ ?_).trans h_sum_inv_sq_tail_bound
      · intro i
        split_ifs
        all_goals
          norm_num [ ArithmeticFunction.moebius ]
        split_ifs
        all_goals
          norm_num
      · refine Summable.of_nonneg_of_le ( fun i => ?_ ) ( fun i => ?_ ) ( Real.summable_one_div_nat_pow.2 one_lt_two )
        · positivity
        · split_ifs
          all_goals
            norm_num [ ArithmeticFunction.moebius ]
          split_ifs
          all_goals
            norm_num
      · exact Summable.of_nonneg_of_le ( fun d => by positivity ) ( fun d => by aesop ) ( Real.summable_one_div_nat_pow.2 one_lt_two )

/-
The difference between the sum of mu(d) * floor(n/d^2) and n * sum(mu(d)/d^2) is at most sqrt(n).
-/
lemma sum_moebius_floor_approx (n : ℕ) :
  abs ((∑ d ∈ Finset.Icc 1 (Nat.sqrt n), (ArithmeticFunction.moebius d : ℝ) * (n / d^2 : ℕ)) -
       n * ∑ d ∈ Finset.Icc 1 (Nat.sqrt n), (ArithmeticFunction.moebius d : ℝ) / d^2) ≤ Nat.sqrt n := by
         -- The absolute value of each term in the sum is bounded by 1.
         have h_abs_term : ∀ d ∈ Finset.Icc 1 (Nat.sqrt n), |(ArithmeticFunction.moebius d : ℝ) * (n / d^2 : ℕ) - n * (ArithmeticFunction.moebius d : ℝ) / d^2| ≤ 1 := by
           intro d hd
           rw [ mul_div_right_comm ]
           simp +decide [ abs_le ]
           norm_num [ ArithmeticFunction.moebius ]
           split_ifs
           all_goals
             norm_num
           constructor
           all_goals
             by_cases h : Even ( ArithmeticFunction.cardFactors d )
           all_goals
             simp_all +decide
           · rw [ div_le_iff₀ ]
             all_goals
               norm_cast
             all_goals
               nlinarith [ Nat.div_add_mod n ( d ^ 2 ), Nat.mod_lt n ( pow_pos ( by linarith : 0 < d ) 2 ) ]
           · exact le_add_of_nonneg_of_le zero_le_one ( by rw [ le_div_iff₀ ( by norm_cast; nlinarith ) ] ; norm_cast; nlinarith [ Nat.div_mul_le_self n ( d ^ 2 ) ] )
           · rw [ add_div', le_div_iff₀ ]
             all_goals
               norm_cast
             all_goals
               nlinarith [ Nat.div_mul_le_self n ( d ^ 2 ), Nat.pos_of_ne_zero ( show d ^ 2 ≠ 0 by nlinarith ) ]
           · rw [ div_le_iff₀ ]
             all_goals
               norm_cast
             all_goals
               nlinarith [ Nat.div_add_mod n ( d ^ 2 ), Nat.mod_lt n ( pow_pos ( by linarith : 0 < d ) 2 ) ]
         simpa [ Finset.mul_sum _ _ _, mul_div_assoc ] using le_trans ( Finset.abs_sum_le_sum_abs _ _ ) ( Finset.sum_le_sum h_abs_term ) |> le_trans <| by norm_num

/-
The infinite sum of mu(d)/d^2 is equal to 6/pi^2.
-/
lemma sum_moebius_div_sq_tsum_eq :
  ∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) / d^2 = 6 / Real.pi^2 := by
    -- The series is absolutely convergent, so the infinite sum is the same as the limit of the partial sums.
    have h_abs_conv : Summable (fun d : ℕ => |(ArithmeticFunction.moebius d : ℝ) / d^2|) := by
      norm_num [ abs_div, ArithmeticFunction.moebius ]
      exact Summable.of_nonneg_of_le ( fun _ => by positivity ) ( fun n => by split_ifs <;> norm_num ) ( Real.summable_one_div_nat_pow.2 one_lt_two )
    refine tendsto_nhds_unique ?_ ( sum_moebius_div_sq_tendsto )
    convert h_abs_conv.of_abs.hasSum.tendsto_sum_nat.comp ( Filter.tendsto_add_atTop_nat 1 ) using 1
    exact funext fun n => by erw [ Function.comp_apply, Finset.sum_Ico_eq_sub _ ] <;> norm_num

/-
The difference between the partial sum of mu(d)/d^2 and 6/pi^2 is at most 1/k.
-/
lemma partial_sum_diff_bound (k : ℕ) (hk : k > 0) :
  abs ((∑ d ∈ Finset.Icc 1 k, (ArithmeticFunction.moebius d : ℝ) / d^2) - 6 / Real.pi^2) ≤ 1 / (k : ℝ) := by
    convert sum_moebius_div_sq_tail_bound k hk using 1
    have h_tsum_eq : ∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) / d^2 = 6 / Real.pi^2 := by
      exact sum_moebius_div_sq_tsum_eq
    have h_sum_split : ∑' d : ℕ, (if d > k then (ArithmeticFunction.moebius d : ℝ) / d^2 else 0) = ∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) / d^2 - ∑' d : ℕ, (if d ≤ k then (ArithmeticFunction.moebius d : ℝ) / d^2 else 0) := by
      rw [ ← Summable.tsum_sub ]
      · congr
        ext d
        split_ifs <;> linarith
      · exact ( by contrapose! h_tsum_eq; erw [ tsum_eq_zero_of_not_summable h_tsum_eq ] ; positivity )
      · rw [ ← summable_nat_add_iff ( k + 1 ) ]
        exact ⟨ _, hasSum_single 0 fun n hn => if_neg <| by linarith ⟩
    rw [ h_sum_split, h_tsum_eq, ← Summable.sum_add_tsum_nat_add k.succ ]
    · rw [ ← abs_neg ]
      rw [ ← h_tsum_eq ] ; erw [ Finset.sum_Ico_eq_sub _ _ ] <;> norm_num [ Finset.sum_range_succ' ]
      rw [ Finset.sum_congr rfl fun i hi => if_pos <| by linarith [ Finset.mem_range.mp hi ] ]
      rw [ tsum_congr fun i => if_neg ( by linarith ) ] ; norm_num
    · refine summable_of_ne_finset_zero (s := Finset.range ( k + 1 )) ?_
      exact fun b hb => if_neg fun h => hb <| Finset.mem_range_succ_iff.mpr h

/-
The difference between n times the partial sum of mu(d)/d^2 and n times 6/pi^2 is at most 3 * sqrt(n).
-/
lemma bound_diff_partial_sum_limit (n : ℕ) (hn : n > 0) :
  abs ((n : ℝ) * (∑ d ∈ Finset.Icc 1 (Nat.sqrt n), (ArithmeticFunction.moebius d : ℝ) / d^2) - (n : ℝ) * (6 / Real.pi^2)) ≤ 3 * (Nat.sqrt n : ℝ) := by
    have := partial_sum_diff_bound ( Nat.sqrt n ) ?_ <;> norm_num at *
    · rw [ ← mul_sub, abs_mul, abs_of_nonneg ( by positivity ) ]
      refine le_trans ( mul_le_mul_of_nonneg_left this <| Nat.cast_nonneg _ ) ?_
      rw [ ← div_eq_mul_inv, div_le_iff₀ ]
      all_goals
        norm_cast
      all_goals
        nlinarith [ Nat.lt_succ_sqrt n ]
    · positivity

/-
The number of squarefree integers up to n is 6/pi^2 * n + O(sqrt(n)).
-/
lemma SF_count_bound :
  ∃ C : ℝ, C > 0 ∧ ∀ n : ℕ, n > 0 →
  abs (((Finset.Icc 1 n).filter (fun x => x ∈ SF)).card - (6 / Real.pi^2) * n) ≤ C * Nat.sqrt n := by
    use 4
    use by norm_num
    -- Apply the bounds from the previous lemmas to conclude the proof.
    intros n hn
    have h_sum_floor : abs ((∑ d ∈ Finset.Icc 1 (Nat.sqrt n), (ArithmeticFunction.moebius d : ℝ) * (n / d^2 : ℕ)) - (n : ℝ) * (6 / Real.pi^2)) ≤ 4 * (Nat.sqrt n : ℝ) := by
      convert le_trans ( abs_sub_le _ _ _ ) _ using 1
      · exact Real.instIsOrderedAddMonoid
      · exact ( n : ℝ ) * ∑ d ∈ Finset.Icc 1 ( Nat.sqrt n ), ( ArithmeticFunction.moebius d : ℝ ) / d ^ 2
      refine le_trans
        (b := (n.sqrt : ℝ) + 3 * (n.sqrt : ℝ))
        ( add_le_add
          ((sum_moebius_floor_approx n).trans (le_rfl : (n.sqrt : ℝ) ≤ n.sqrt))
          ((bound_diff_partial_sum_limit n hn).trans (le_rfl : (3 * (n.sqrt : ℝ)) ≤ 3 * n.sqrt)) )
        ?_
      linarith
    convert h_sum_floor using 2
    convert congr_arg ( fun x : ℤ => ( x : ℝ ) - 6 / Real.pi ^ 2 * n ) ( sum_squarefree_indicator_eq_sum_moebius_floor n ) using 1
    · norm_num [ SF ]
      apply congrArg Finset.card
      apply Finset.filter_congr_decidable
    · norm_num [ mul_comm ]
      exact rfl

/-
Definitions for the geometric progression and the good candidate property.
-/
lemma SF_density_lower_bound :
  ∀ ε : ℝ, 0 < ε →
  ∃ N₀ : ℕ, ∀ R ≥ N₀,
  ((Finset.Icc 1 R).filter (fun x => x ∈ SF)).card / (R : ℝ) ≥ 6 / Real.pi^2 - ε := by
    intro ε hε_pos
    have h_density : ∃ C : ℝ, C > 0 ∧ ∀ R : ℕ, R > 0 → abs (((Finset.Icc 1 R).filter (fun x => x ∈ SF)).card - (6 / Real.pi^2) * R) ≤ C * Real.sqrt R := by
      have := SF_count_bound
      exact ⟨ this.choose, this.choose_spec.1, fun R hR => le_trans ( this.choose_spec.2 R hR ) ( mul_le_mul_of_nonneg_left ( Real.le_sqrt_of_sq_le ( by exact_mod_cast Nat.sqrt_le' _ ) ) this.choose_spec.1.le ) ⟩
    obtain ⟨ C, hC₀, hC ⟩ := h_density
    use ⌈ ( C / ε ) ^ 2⌉₊ + 1; intro R hR; rw [ ge_iff_le ] ; rw [ le_div_iff₀ ] <;> norm_num at * <;> try nlinarith
    have := hC R ( by linarith )
    rw [ abs_le ] at this
    nlinarith [ show ( R : ℝ ) ≥ ⌈ ( C / ε ) ^ 2⌉₊ + 1 by exact_mod_cast hR, Nat.le_ceil ( ( C / ε ) ^ 2 ), Real.sqrt_nonneg R, Real.sq_sqrt <| Nat.cast_nonneg R, mul_div_cancel₀ C hε_pos.ne.symm, pow_two_nonneg ( Real.sqrt R - C / ε ), Real.mul_self_sqrt <| Nat.cast_nonneg R ]

/-
If n' is a GeometricGood candidate, then the density of good elements at each point in the geometric progression is close to 6/pi^2.
-/
end
end Erdos1102b

/- ---------------------------------------------------------------------------- -/
/- Concatenated from ErdosProblem1102PropertyOverP.lean -/
namespace Erdos1102c

/-
We say that a sequence of positive integers $A$ has:

- property $P$ if, for all positive integers $n$, there are only finitely many $a \in A$ such that $n+a$ is squarefree.
- property $Q$ if there exist infinitely many positive integers $n$ such that $n+a$ is squarefree for all $a \in A$ with $a < n$.
- property $\overline{P}$ if there exist infinitely many positive integers $n$ such that $n+a$ is squarefree for all $a \in A$.
- property $\overline{P}_infty$ if there exist infinitely many positive integers $n$ such that $n+a$ is squarefree for all but finitely many $a \in A$.

Solving Erdős Problem #1102 (https://www.erdosproblems.com/1102), Terence Tao and I managed to prove tight bounds on the possible densities of sequences with one of the above properties.

W. van Doorn and T. Tao, Growth rates of sequences governed by the squarefree properties of their translates. arXiv:2512.01087 (2025).

Thanks to Aristotle from Harmonic (aristotle-harmonic@harmonic.fun), the proof of the following theorem is formalized in the Lean file below:

Any sequence with property $\overline{P}$ or $\overline{P}_infty$ has density strictly smaller than $6/\pi^2$. On the other hand, for every $\epsilon > 0$ there exists a sequence with property $\overline{P}$ (which therefore has property $\overline{P}_infty$ as well) with lower density larger than $6/\pi^2 - \epsilon$.

-/

attribute [local instance] Classical.propDecidable

noncomputable section

/-
SF is the set of squarefree numbers.
-/
/-! ## Chebyshev Prime Bounds -/

/-
The sum of p/(log log p)² for p ≤ √(2x) is o(x).
-/

/-
For n ≥ 3, 1/(n·(log n)²) ≤ 1/log(n-1) - 1/log(n).
-/

/-
The series ∑_{n≥3} 1/(n·(log n)²) is summable (bounded by 1/log 2).
-/
end
end Erdos1102c

/- ---------------------------------------------------------------------------- -/
/- Concatenated from ErdosProblem1102PropertyQFastGrowing.lean -/
namespace Erdos1102d

/-
We say that a sequence of positive integers $A$ has:

- property $P$ if, for all positive integers $n$, there are only finitely many $a \in A$ such that $n+a$ is squarefree.
- property $Q$ if there exist infinitely many positive integers $n$ such that $n+a$ is squarefree for all $a \in A$ with $a < n$.
- property $\overline{P}$ if there exist infinitely many positive integers $n$ such that $n+a$ is squarefree for all $a \in A$.
- property $\overline{P}_\infty$ if there exist infinitely many positive integers $n$ such that $n+a$ is squarefree for all but finitely many $a \in A$.

Solving Erdős Problem #1102 (https://www.erdosproblems.com/1102), Terence Tao and I managed to prove tight bounds on the possible densities of sequences with one of the above properties.

W. van Doorn and T. Tao, Growth rates of sequences governed by the squarefree properties of their translates. arXiv:2512.01087 (2025).

Define a sequence to be admissible if if avoids at least one residue class modulo $p^2$ for every prime $p$. Thanks to Aristotle from Harmonic (aristotle-harmonic@harmonic.fun), the proof of the following theorem is formalized in the Lean file below:

There exists an absolute constant $C$ such that any admissible sequence $A = \{a_1 < a_2 < \cdots \}$ for which $a_j \ge \exp(C j/\log j)$ holds for infinitely many $j$, has property $Q$. In particular, the specific sequences $2^n \pm 1$ and $n! \pm 1$ all have property $Q$.

-/

attribute [local instance] Classical.propDecidable

end Erdos1102d

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos121/Four.lean` -/

section
/-!
# The four-element case of Erdős Problem 121

The existing formalization of Erdős Problem 888 bounds squarefree sets
satisfying a multiplicative four-point rigidity condition.  This file records
the elementary bridge from a square-product-free set to that condition.
-/

open _root_.Filter
set_option autoImplicit false

lemma isSquare_of_mul_self_mul_isSquare {x y : ℕ} (hx : 0 < x)
    (h : IsSquare (x * x * y)) : IsSquare y := by
  obtain ⟨t, ht⟩ := h
  have hdiv : x ^ 2 ∣ t ^ 2 := by
    refine ⟨y, ?_⟩
    simpa [pow_two, mul_assoc] using ht.symm
  have hxt : x ∣ t :=
    (Nat.pow_dvd_pow_iff (by norm_num : (2 : ℕ) ≠ 0)).mp hdiv
  obtain ⟨u, rfl⟩ := hxt
  refine ⟨u, ?_⟩
  have hcancel : x ^ 2 * y = x ^ 2 * (u * u) := by
    simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using ht
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hx 2) hcancel

lemma eq_of_squarefree_mul_isSquare {a b : ℕ}
    (ha : Squarefree a) (hb : Squarefree b) (hab : IsSquare (a * b)) :
    a = b := by
  obtain ⟨t, ht⟩ := hab
  have htSq : t * t ∣ a * b := by rw [ht]
  have haT : a ∣ t := by
    rw [← ha.dvd_pow_iff_dvd (by norm_num : (2 : ℕ) ≠ 0)]
    rw [pow_two, ← ht]
    exact dvd_mul_right a b
  have htB : t ∣ b :=
    Squarefree.dvd_of_squarefree_of_mul_dvd_mul_right ha htSq
  have haB : a ∣ b := haT.trans htB
  have hbT : b ∣ t := by
    rw [← hb.dvd_pow_iff_dvd (by norm_num : (2 : ℕ) ≠ 0)]
    rw [pow_two, ← ht]
    exact dvd_mul_left b a
  have htA : t ∣ a :=
    Squarefree.dvd_of_squarefree_of_mul_dvd_mul_right hb (by simpa [Nat.mul_comm] using htSq)
  exact Nat.dvd_antisymm haB (hbT.trans htA)

/-- A squarefree set with no four distinct elements of square product
satisfies the four-point rigidity condition used in Erdős Problem 888. -/
theorem requiredCondition_of_squarefree_of_no_four {A : Finset ℕ} {N : ℕ}
    (hA : A ⊆ Finset.Ioc 0 N)
    (hsf : ∀ a ∈ A, Squarefree a)
    (hno : ∀ S : Finset ℕ, S ⊆ A → S.card = 4 →
      ¬ IsSquare (S.prod id)) :
    Erdos888.RequiredCondition A N := by
  refine ⟨hA, ?_⟩
  intro a ha b hb c hc d hd hab hbc hcd hsquare
  have haPos : 0 < a := (Finset.mem_Ioc.mp (hA ha)).1
  have hbPos : 0 < b := (Finset.mem_Ioc.mp (hA hb)).1
  have hcPos : 0 < c := (Finset.mem_Ioc.mp (hA hc)).1
  by_cases heqab : a = b
  · subst b
    have hcdSquare : IsSquare (c * d) := by
      apply isSquare_of_mul_self_mul_isSquare haPos
      simpa [mul_assoc] using hsquare
    have heqcd : c = d :=
      eq_of_squarefree_mul_isSquare (hsf c hc) (hsf d hd) hcdSquare
    subst d
    rfl
  by_cases heqbc : b = c
  · subst c
    have hadSquare : IsSquare (a * d) := by
      apply isSquare_of_mul_self_mul_isSquare hbPos
      simpa [mul_assoc, mul_left_comm, mul_comm] using hsquare
    have heqad : a = d :=
      eq_of_squarefree_mul_isSquare (hsf a ha) (hsf d hd) hadSquare
    have heqab' : a = b := Nat.le_antisymm hab (heqad ▸ hcd)
    exact (heqab heqab').elim
  by_cases heqcd : c = d
  · subst d
    have habSquare : IsSquare (a * b) := by
      apply isSquare_of_mul_self_mul_isSquare hcPos
      simpa [mul_assoc, mul_left_comm, mul_comm] using hsquare
    have heqab' : a = b :=
      eq_of_squarefree_mul_isSquare (hsf a ha) (hsf b hb) habSquare
    exact (heqab heqab').elim
  have hablt : a < b := lt_of_le_of_ne hab heqab
  have hbclt : b < c := lt_of_le_of_ne hbc heqbc
  have hcdlt : c < d := lt_of_le_of_ne hcd heqcd
  have hac : a ≠ c := ne_of_lt (hablt.trans hbclt)
  have had : a ≠ d := ne_of_lt (hablt.trans (hbclt.trans hcdlt))
  have hbd : b ≠ d := ne_of_lt (hbclt.trans hcdlt)
  let S : Finset ℕ := {a, b, c, d}
  have hSA : S ⊆ A := by
    simpa only [S, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      using And.intro ha (And.intro hb (And.intro hc hd))
  have hScard : S.card = 4 := by
    simp [S, heqab, hac, had, heqbc, hbd, heqcd]
  apply False.elim
  apply hno S hSA hScard
  simpa [S, heqab, hac, had, heqbc, hbd, heqcd, mul_assoc] using hsquare

/-- A deliberately coarse positive-density consequence of the squarefree
counting theorem already formalized for Erdős Problem 1102. -/
theorem eventually_squarefree_count_ge :
    ∀ᶠ N : ℕ in atTop,
      (1 / 5 : ℝ) * N ≤ ((Finset.Icc 1 N).filter Squarefree).card := by
  classical
  obtain ⟨N₀, hN₀⟩ := Erdos1102b.SF_density_lower_bound (1 / 8 : ℝ) (by norm_num)
  have hpiSq : Real.pi ^ 2 < 16 := by
    nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hfrac : (3 / 8 : ℝ) < 6 / Real.pi ^ 2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos Real.pi_pos)]
    nlinarith
  filter_upwards [eventually_ge_atTop N₀, eventually_gt_atTop 0] with N hN hNpos
  have hdensity :
      6 / Real.pi ^ 2 - 1 / 8 ≤
        (((Finset.Icc 1 N).filter Squarefree).card : ℝ) / N := by
    have heq :
        (Finset.Icc 1 N).filter Squarefree =
          (Finset.Icc 1 N).filter (fun x => x ∈ Erdos1102b.SF) := by
      ext x
      rw [Finset.mem_filter, Finset.mem_filter]
      rfl
    rw [heq]
    exact hN₀ N hN
  have hdensity' :
      (1 / 5 : ℝ) ≤
        (((Finset.Icc 1 N).filter Squarefree).card : ℝ) / N := by
    exact le_trans (by nlinarith [hfrac]) hdensity
  rwa [le_div_iff₀ (by positivity)] at hdensity'

/-- The comparison scale from Erdős Problem 888 is sublinear. -/
theorem erdos888_scale_isLittleO_natCast :
    Erdos888.scale =o[atTop] (fun N : ℕ => (N : ℝ)) := by
  have hratioReal :
      Tendsto (fun x : ℝ => Real.log (Real.log x) / Real.log x)
        atTop (nhds 0) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop).tendsto_div_nhds_zero
  have hratio :
      Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ))
        atTop (nhds 0) :=
    hratioReal.comp tendsto_natCast_atTop_atTop
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).2 ?_
  · filter_upwards [eventually_gt_atTop 0] with N hN
    intro hzero
    exact False.elim ((by positivity : (0 : ℝ) < N).ne' hzero)
  · apply hratio.congr'
    filter_upwards [eventually_gt_atTop 0] with N hN
    simp only [Erdos888.scale]
    field_simp

/-- The squarefree extremal function occurring in the Erdős 888
formalization is eventually at most one tenth of the ambient interval. -/
theorem eventually_squarefreeExtremalSize_le_tenth :
    ∀ᶠ N : ℕ in atTop,
      (Erdos888.squarefreeExtremalSize N : ℝ) ≤ (1 / 10 : ℝ) * N := by
  have hsmall :
      (fun N : ℕ => (Erdos888.squarefreeExtremalSize N : ℝ))
        =o[atTop] (fun N : ℕ => (N : ℝ)) :=
    Erdos888.squarefreeExtremalSize_isBigO_scale.trans_isLittleO
      erdos888_scale_isLittleO_natCast
  have hbound := hsmall.bound (by norm_num : (0 : ℝ) < 1 / 10)
  filter_upwards [hbound] with N hN
  rw [Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (Erdos888.squarefreeExtremalSize N : ℝ)),
    Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (N : ℝ))] at hN
  exact hN

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos121/Core.lean` -/

section
/-!
# Erdős Problem 121: core definitions and finite extraction

For `k N : ℕ`, let `extremalSize k N` be the largest cardinality of a
subset of `{1, ..., N}` containing no `k` distinct elements whose product is
a square.  Tao proved that, for every fixed `k ≥ 4`, this extremal size is at
most `(1 - cₖ)N` for some `cₖ > 0` and all sufficiently large `N`.

The detailed mathematical proof and the correspondence with the declarations
in this development are recorded in `tex/121.tex`.
-/

open _root_.Filter
set_option autoImplicit false

/-- A finite set has square product. -/
def HasSquareProduct (S : Finset ℕ) : Prop :=
  IsSquare (S.prod id)

/-- `A` is admissible for Erdős Problem 121 at parameters `k, N`: it lies in
`{1, ..., N}` and no `k`-element subset of it has square product. -/
def IsAdmissible (k N : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 N ∧
    ∀ S : Finset ℕ, S ⊆ A → S.card = k → ¬ HasSquareProduct S

/-- Cardinality `m` is attained by an admissible set at parameters `k, N`. -/
def Attainable (k N m : ℕ) : Prop :=
  ∃ A : Finset ℕ, IsAdmissible k N A ∧ A.card = m

/-- The exact extremal function `F_k(N)` from Erdős Problem 121. -/
noncomputable def extremalSize (k N : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (Attainable k N) N

theorem admissible_empty {k : ℕ} (hk : 0 < k) (N : ℕ) :
    IsAdmissible k N (∅ : Finset ℕ) := by
  refine ⟨by simp, ?_⟩
  intro S hS hcard
  have hEmpty : S = ∅ := Finset.subset_empty.mp hS
  subst S
  simp at hcard
  omega

theorem attainable_zero {k : ℕ} (hk : 0 < k) (N : ℕ) : Attainable k N 0 :=
  ⟨∅, admissible_empty hk N, by simp⟩

theorem attainable_extremalSize {k : ℕ} (hk : 0 < k) (N : ℕ) :
    Attainable k N (extremalSize k N) := by
  classical
  unfold extremalSize
  exact Nat.findGreatest_spec (P := Attainable k N) (m := 0)
    (Nat.zero_le N) (attainable_zero hk N)

theorem exists_extremizer {k : ℕ} (hk : 0 < k) (N : ℕ) :
    ∃ A : Finset ℕ, IsAdmissible k N A ∧ A.card = extremalSize k N :=
  attainable_extremalSize hk N

/-- The finite dense-set conclusion used to state Tao's construction without
mentioning the extremal maximum. -/
def DenseSquareTupleBound (k : ℕ) (c : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N →
      (1 - c) * (N : ℝ) < (A.card : ℝ) →
        ∃ S : Finset ℕ,
          S ⊆ A ∧ S.card = k ∧ HasSquareProduct S

/-- A dense-set theorem bounds the exact maximum `F_k(N)`.  This is the
deterministic final step of Tao's argument. -/
theorem extremal_bound_of_denseSquareTupleBound {k : ℕ} (hk : 0 < k)
    {c : ℝ} (h : DenseSquareTupleBound k c) :
    ∀ᶠ N : ℕ in atTop,
      (extremalSize k N : ℝ) ≤ (1 - c) * (N : ℝ) := by
  filter_upwards [h] with N hN
  obtain ⟨A, hA, hcard⟩ := exists_extremizer hk N
  rw [← hcard]
  apply le_of_not_gt
  intro hlarge
  obtain ⟨S, hSA, hSk, hSq⟩ := hN A hA.1 hlarge
  exact hA.2 S hSA hSk hSq

/-- The four-element case, obtained from the squarefree upper bound already
formalized for Erdős Problem 888. -/
theorem denseSquareTupleBound_four : DenseSquareTupleBound 4 (1 / 100) := by
  classical
  filter_upwards [eventually_squarefree_count_ge,
    eventually_squarefreeExtremalSize_le_tenth, eventually_gt_atTop 0]
      with N hSquarefreeCount hExtremal hNpos
  intro A hA hlarge
  let U : Finset ℕ := Finset.Icc 1 N
  let Q : Finset ℕ := U.filter Squarefree
  let B : Finset ℕ := A.filter Squarefree
  by_contra hnone
  have hNoFour : ∀ S : Finset ℕ, S ⊆ B → S.card = 4 →
      ¬ IsSquare (S.prod id) := by
    intro S hSB hcard hSquare
    apply hnone
    refine ⟨S, ?_, hcard, hSquare⟩
    exact hSB.trans (Finset.filter_subset _ _)
  have hA_Ioc : A ⊆ Finset.Ioc 0 N := by
    intro a ha
    have ha' := Finset.mem_Icc.mp (hA ha)
    exact Finset.mem_Ioc.mpr ⟨by omega, ha'.2⟩
  have hB_Ioc : B ⊆ Finset.Ioc 0 N :=
    (Finset.filter_subset _ _).trans hA_Ioc
  have hBsf : ∀ b ∈ B, Squarefree b := by
    intro b hb
    exact (Finset.mem_filter.mp hb).2
  have hRequired : Erdos888.RequiredCondition B N :=
    requiredCondition_of_squarefree_of_no_four hB_Ioc hBsf hNoFour
  have hBupperNat : B.card ≤ Erdos888.squarefreeExtremalSize N :=
    Erdos888.card_le_squarefreeExtremalSize hRequired hBsf
  have hBupper : (B.card : ℝ) ≤ (1 / 10 : ℝ) * N :=
    (Nat.cast_le.mpr hBupperNat).trans hExtremal
  have hQcover : Q ⊆ B ∪ (U \ A) := by
    intro x hx
    have hxQ := Finset.mem_filter.mp hx
    by_cases hxA : x ∈ A
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxA, hxQ.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxQ.1, hxA⟩)
  have hQcardNat : Q.card ≤ B.card + (U \ A).card := by
    exact (Finset.card_le_card hQcover).trans (Finset.card_union_le _ _)
  have hQcard : (Q.card : ℝ) ≤ B.card + (U \ A).card := by
    exact_mod_cast hQcardNat
  have hUcard : U.card = N := by simp [U]
  have hcomp : ((U \ A).card : ℝ) = (N : ℝ) - A.card := by
    rw [Finset.cast_card_sdiff hA, hUcard]
  have hcompSmall : ((U \ A).card : ℝ) < (1 / 100 : ℝ) * N := by
    rw [hcomp]
    linarith
  have hQlower : (1 / 5 : ℝ) * N ≤ (Q.card : ℝ) := by
    simpa [Q, U] using hSquarefreeCount
  have hBlower : (19 / 100 : ℝ) * N < (B.card : ℝ) := by
    linarith
  have hNposReal : (0 : ℝ) < N := by exact_mod_cast hNpos
  nlinarith

/-- Finite weighted extraction of a square-product set.  This is the exact
union-bound step used after Tao's construction estimates. -/
theorem exists_squareProduct_of_weightedTuple
    {Ω : Type*} {k : ℕ} (W : FiniteWeight Ω)
    (x : Ω → Fin k → ℕ) (Good : Ω → Prop)
    (hSquare : ∀ ω ∈ W.support, Good ω → IsSquare (∏ i, x ω i))
    (A : Finset ℕ)
    (hmore :
      W.mass (fun ω => ¬ Function.Injective (x ω)) +
          ∑ i, W.mass (fun ω => Good ω ∧ x ω i ∉ A) <
        W.mass Good) :
    ∃ S : Finset ℕ, S ⊆ A ∧ S.card = k ∧ HasSquareProduct S := by
  classical
  let Collision : Ω → Prop := fun ω => ¬ Function.Injective (x ω)
  let Outside : Ω → Prop := fun ω => ∃ i : Fin k, Good ω ∧ x ω i ∉ A
  let Failure : Ω → Prop := fun ω => Collision ω ∨ Outside ω
  have hOutside : W.mass Outside ≤ ∑ i, W.mass (fun ω => Good ω ∧ x ω i ∉ A) := by
    simpa [Outside] using
      (FiniteWeight.mass_biUnion_le W (Finset.univ : Finset (Fin k))
        (fun i ω => Good ω ∧ x ω i ∉ A))
  have hFailure : W.mass Failure < W.mass Good := by
    have hUnion : W.mass Failure ≤ W.mass Collision + W.mass Outside := by
      exact FiniteWeight.mass_or_le W Collision Outside
    have hbound :
        W.mass Failure ≤ W.mass Collision +
          ∑ i, W.mass (fun ω => Good ω ∧ x ω i ∉ A) :=
      hUnion.trans (add_le_add (le_refl _) hOutside)
    exact hbound.trans_lt (by simpa [Collision] using hmore)
  obtain ⟨ω, hω, hGood, hnotFailure⟩ :=
    FiniteWeight.exists_good_not_failure hFailure
  have hinj : Function.Injective (x ω) := by
    simpa [Failure, Collision] using fun h => hnotFailure (Or.inl h)
  have hmem : ∀ i, x ω i ∈ A := by
    intro i
    by_contra hi
    exact hnotFailure (Or.inr ⟨i, hGood, hi⟩)
  let S : Finset ℕ := Finset.univ.image (x ω)
  refine ⟨S, ?_, ?_, ?_⟩
  · intro n hn
    rcases Finset.mem_image.mp hn with ⟨i, _hi, rfl⟩
    exact hmem i
  · simp [S, Finset.card_image_of_injective, hinj]
  · have hprod : S.prod id = ∏ i, x ω i := by
      unfold S
      rw [Finset.prod_image hinj.injOn]
      simp
    unfold HasSquareProduct
    rw [hprod]
    exact hSquare ω hω hGood

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos121/K5.lean` -/

section
/-!
# The complete graph on five vertices

The ten coordinates below enumerate the edges
`01, 02, 03, 04, 12, 13, 14, 23, 24, 34`.  Writing the five incident-edge
products explicitly keeps the later analytic construction independent of a
large graph library while retaining the exact `K₅` identity used by Tao.
-/

set_option autoImplicit false

/-- The five products of the edge labels incident to each vertex of `K₅`. -/
def k5Tuple (f : Fin 10 → ℕ) : Fin 5 → ℕ :=
  ![f 0 * f 1 * f 2 * f 3,
    f 0 * f 4 * f 5 * f 6,
    f 1 * f 4 * f 7 * f 8,
    f 2 * f 5 * f 7 * f 9,
    f 3 * f 6 * f 8 * f 9]

/-- Every edge label occurs at its two endpoints, so the product of the five
vertex labels is the square of the product of all ten edge labels. -/
theorem prod_k5Tuple (f : Fin 10 → ℕ) :
    (∏ i, k5Tuple f i) = (∏ e, f e) ^ 2 := by
  simp [k5Tuple, Fin.prod_univ_succ]
  ring

theorem isSquare_prod_k5Tuple (f : Fin 10 → ℕ) :
    IsSquare (∏ i, k5Tuple f i) := by
  rw [prod_k5Tuple]
  exact IsSquare.sq _

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos121/BinLattice.lean` -/

section
/-! # Integer bin lattices for the `K₅` construction -/

set_option autoImplicit false

def k5BinRow (b : Fin 10 → ℕ) : Fin 5 → ℕ :=
  ![b 0 + b 1 + b 2 + b 3,
    b 0 + b 4 + b 5 + b 6,
    b 1 + b 4 + b 7 + b 8,
    b 2 + b 5 + b 7 + b 9,
    b 3 + b 6 + b 8 + b 9]

def k5BinRowInt (b : Fin 10 → ℤ) : Fin 5 → ℤ :=
  ![b 0 + b 1 + b 2 + b 3,
    b 0 + b 4 + b 5 + b 6,
    b 1 + b 4 + b 7 + b 8,
    b 2 + b 5 + b 7 + b 9,
    b 3 + b 6 + b 8 + b 9]

def k5FreeBins (U : ℕ) (t : Fin 5 → ℕ) : Fin 5 → ℤ :=
  let Q := U / 1000
  ![(180 * Q + 2 * t 0 : ℕ),
    (220 * Q + 2 * t 1 : ℕ),
    (260 * Q + 2 * t 2 : ℕ),
    (300 * Q + 2 * t 3 : ℕ),
    (140 * Q + 2 * t 4 : ℕ)]

def k5SolvedBinsInt (s : Fin 5 → ℕ) (x : Fin 5 → ℤ) : Fin 10 → ℤ :=
  let f := x 0
  let g := x 1
  let h := x 2
  let i := x 3
  let j := x 4
  let c := (s 3 : ℤ) - f - h - j
  let d := (s 4 : ℤ) - g - i - j
  let T := (s 0 : ℤ) - c - d
  let S1 := (s 1 : ℤ) - f - g
  let S2 := (s 2 : ℤ) - h - i
  let a := (T + S1 - S2) / 2
  let b := (T - S1 + S2) / 2
  let e := (-T + S1 + S2) / 2
  ![a, b, c, d, e, f, g, h, i, j]

def k5SolvedBins (U : ℕ) (s : Fin 5 → ℕ) (t : Fin 5 → ℕ) : Fin 10 → ℕ :=
  fun e => (k5SolvedBinsInt s (k5FreeBins U t) e).toNat

def k5ParameterBox (U : ℕ) : Finset (Fin 5 → ℕ) :=
  Fintype.piFinset fun _ : Fin 5 => Finset.range (U / 100000000 + 1)

def k5BaseCoefficient : Fin 10 → ℕ :=
  ![200, 40, 420, 340, 400, 180, 220, 260, 300, 140]

lemma k5BaseCoefficient_ge (e : Fin 10) : 40 ≤ k5BaseCoefficient e := by
  fin_cases e <;> decide

lemma k5BaseCoefficient_separated {e f : Fin 10} (hef : e ≠ f) :
    k5BaseCoefficient e + 20 ≤ k5BaseCoefficient f ∨
      k5BaseCoefficient f + 20 ≤ k5BaseCoefficient e := by
  fin_cases e <;> fin_cases f <;> simp_all [k5BaseCoefficient]

lemma mem_k5ParameterBox {U : ℕ} {t : Fin 5 → ℕ} :
    t ∈ k5ParameterBox U ↔ ∀ i, t i ≤ U / 100000000 := by
  rw [k5ParameterBox, Fintype.mem_piFinset]
  constructor
  · intro h i
    exact Nat.le_of_lt_succ (Finset.mem_range.mp (h i))
  · intro h i
    exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (h i))

lemma k5SolvedBinsInt_bounds {U : ℕ} (hU : 1000000000 ≤ U)
    {s : Fin 5 → ℕ} (hsLower : ∀ i, 998 * U / 1000 ≤ s i)
    (hsUpper : ∀ i, s i ≤ U) {t : Fin 5 → ℕ}
    (ht : t ∈ k5ParameterBox U) (e : Fin 10) :
    (U : ℤ) / 100 ≤ k5SolvedBinsInt s (k5FreeBins U t) e ∧
      k5SolvedBinsInt s (k5FreeBins U t) e ≤ (U : ℤ) / 2 := by
  have ht' := mem_k5ParameterBox.mp ht
  have hs0l := hsLower 0
  have hs1l := hsLower 1
  have hs2l := hsLower 2
  have hs3l := hsLower 3
  have hs4l := hsLower 4
  have hs0u := hsUpper 0
  have hs1u := hsUpper 1
  have hs2u := hsUpper 2
  have hs3u := hsUpper 3
  have hs4u := hsUpper 4
  have ht0 := ht' 0
  have ht1 := ht' 1
  have ht2 := ht' 2
  have ht3 := ht' 3
  have ht4 := ht' 4
  fin_cases e <;>
    simp [k5SolvedBinsInt, k5FreeBins] <;>
    omega

lemma k5SolvedBinsInt_close_base {U : ℕ} (hU : 1000000000 ≤ U)
    {s : Fin 5 → ℕ} (hsLower : ∀ i, 998 * U / 1000 ≤ s i)
    (hsUpper : ∀ i, s i ≤ U) {t : Fin 5 → ℕ}
    (ht : t ∈ k5ParameterBox U) (e : Fin 10) :
    (k5BaseCoefficient e * (U / 1000) : ℕ) - U / 200 ≤
        k5SolvedBinsInt s (k5FreeBins U t) e ∧
      k5SolvedBinsInt s (k5FreeBins U t) e ≤
        (k5BaseCoefficient e * (U / 1000) : ℕ) + U / 200 := by
  have ht' := mem_k5ParameterBox.mp ht
  have hs0l := hsLower 0
  have hs1l := hsLower 1
  have hs2l := hsLower 2
  have hs3l := hsLower 3
  have hs4l := hsLower 4
  have hs0u := hsUpper 0
  have hs1u := hsUpper 1
  have hs2u := hsUpper 2
  have hs3u := hsUpper 3
  have hs4u := hsUpper 4
  have ht0 := ht' 0
  have ht1 := ht' 1
  have ht2 := ht' 2
  have ht3 := ht' 3
  have ht4 := ht' 4
  fin_cases e <;>
    simp [k5BaseCoefficient, k5SolvedBinsInt, k5FreeBins] <;>
    omega

lemma k5SolvedBinsInt_nonneg {U : ℕ} (hU : 1000000000 ≤ U)
    {s : Fin 5 → ℕ} (hsLower : ∀ i, 998 * U / 1000 ≤ s i)
    (hsUpper : ∀ i, s i ≤ U) {t : Fin 5 → ℕ}
    (ht : t ∈ k5ParameterBox U) (e : Fin 10) :
    0 ≤ k5SolvedBinsInt s (k5FreeBins U t) e := by
  have h := (k5SolvedBinsInt_bounds hU hsLower hsUpper ht e).1
  omega

lemma k5SolvedBinsInt_row_bounds (s : Fin 5 → ℕ) (x : Fin 5 → ℤ)
    (v : Fin 5) :
    (s v : ℤ) - 2 ≤ k5BinRowInt (k5SolvedBinsInt s x) v ∧
      k5BinRowInt (k5SolvedBinsInt s x) v ≤ (s v : ℤ) := by
  fin_cases v <;>
    simp [k5BinRowInt, k5SolvedBinsInt] <;>
    omega

lemma k5SolvedBins_row_bounds {U : ℕ} (hU : 1000000000 ≤ U)
    {s : Fin 5 → ℕ} (hsLower : ∀ i, 998 * U / 1000 ≤ s i)
    (hsUpper : ∀ i, s i ≤ U) {t : Fin 5 → ℕ}
    (ht : t ∈ k5ParameterBox U) (v : Fin 5) :
    s v - 2 ≤ k5BinRow (k5SolvedBins U s t) v ∧
      k5BinRow (k5SolvedBins U s t) v ≤ s v := by
  have hn : ∀ e : Fin 10,
      0 ≤ k5SolvedBinsInt s (k5FreeBins U t) e :=
    k5SolvedBinsInt_nonneg hU hsLower hsUpper ht
  have hcast : (k5BinRow (k5SolvedBins U s t) v : ℤ) =
      k5BinRowInt (k5SolvedBinsInt s (k5FreeBins U t)) v := by
    fin_cases v <;>
      simp [k5BinRow, k5BinRowInt, k5SolvedBins, Int.toNat_of_nonneg, hn]
  have hi := k5SolvedBinsInt_row_bounds s (k5FreeBins U t) v
  have hs2 : 2 ≤ s v := by
    have hl := hsLower v
    omega
  constructor
  · have hlow : ((s v - 2 : ℕ) : ℤ) ≤
        (k5BinRow (k5SolvedBins U s t) v : ℕ) := by
      rw [hcast, Int.ofNat_sub hs2]
      exact hi.1
    exact_mod_cast hlow
  · have hupp : (k5BinRow (k5SolvedBins U s t) v : ℤ) ≤ (s v : ℤ) := by
      rw [hcast]
      exact hi.2
    exact_mod_cast hupp

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos121/SmallEuler.lean` -/

section
/-!
# The small-prime Euler ratio for Erdős Problem 121

In the specialized `K₅` construction a small prime is either unused or is
assigned to one of the ten edges, with assigned weight `1/(4p)`.  After one
output vertex is fixed, only the six nonincident edges remain free.  The
ratio of the corresponding Euler products is `O(1 / log Y)`.  This is the
single logarithmic gain in Tao's marginal estimate.
-/

set_option autoImplicit false

noncomputable section

/-- Euler normalization when a small prime has `a` possible assigned labels,
each carrying weight `1/(4p)`. -/
def smallEuler (a Y : ℕ) : ℝ :=
  (Erdos469.primesThrough Y).prod fun p => 1 + (a : ℝ) / (4 * p)

lemma smallEuler_pos (a Y : ℕ) : 0 < smallEuler a Y := by
  apply Finset.prod_pos
  intro p hp
  have hpPos : (0 : ℝ) < p := by
    exact_mod_cast (Erdos469.mem_primesThrough.mp hp).1.pos
  positivity

private lemma local_six_ten_ratio {p : ℕ} (hp : p.Prime) :
    1 + (6 : ℝ) / (4 * p) ≤
      (1 + 5 / (p : ℝ) ^ 2) * Erdos469.mertensLinearFactor p *
        (1 + (10 : ℝ) / (4 * p)) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) ≠ 0 := ne_of_gt (by positivity)
  rw [Erdos469.mertensLinearFactor]
  simp only [zpow_neg, zpow_ofNat]
  field_simp
  ring_nf
  have hp2R : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hnonneg : 0 ≤ ((p : ℝ) - 2) * ((p : ℝ) + 2) :=
    mul_nonneg (sub_nonneg.mpr hp2R) (by positivity)
  nlinarith

lemma smallEuler_six_le_correction_mul_linear_mul_ten (Y : ℕ) :
    smallEuler 6 Y ≤
      ((Erdos469.primesThrough Y).prod fun p => 1 + 5 / (p : ℝ) ^ 2) *
        ((Erdos469.primesThrough Y).prod Erdos469.mertensLinearFactor) *
          smallEuler 10 Y := by
  rw [smallEuler, smallEuler]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro p hp
    positivity
  · intro p hp
    simpa [mul_assoc] using
      local_six_ten_ratio (Erdos469.mem_primesThrough.mp hp).1

lemma smallEuler_correction_le (Y : ℕ) :
    (Erdos469.primesThrough Y).prod (fun p => 1 + 5 / (p : ℝ) ^ 2) ≤
      Real.exp (5 * Erdos469.naturalSquareSeries) := by
  calc
    (Erdos469.primesThrough Y).prod (fun p => 1 + 5 / (p : ℝ) ^ 2) ≤
        (Erdos469.primesThrough Y).prod
          (fun p => Real.exp (5 / (p : ℝ) ^ 2)) := by
      apply Finset.prod_le_prod
      · intro p hp
        positivity
      · intro p hp
        simpa [add_comm] using Real.add_one_le_exp (5 / (p : ℝ) ^ 2)
    _ = Real.exp ((Erdos469.primesThrough Y).sum
        (fun p => 5 / (p : ℝ) ^ 2)) := by
      rw [← Real.exp_sum]
    _ ≤ Real.exp (5 * Erdos469.naturalSquareSeries) := by
      apply Real.exp_le_exp.mpr
      simp only [div_eq_mul_inv]
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [Erdos469.naturalSquareSeries]
      simpa [one_div] using
        (Erdos469.summable_naturalSquareSeries.sum_le_tsum
          (Erdos469.primesThrough Y) (fun _ _ => by positivity))

/-- The six-label normalization is smaller than the ten-label normalization
by one full logarithm. -/
theorem smallEuler_six_le_ten_div_log {Y : ℕ} (hY : 2 ≤ Y) :
    smallEuler 6 Y ≤
      (Real.exp (5 * Erdos469.naturalSquareSeries) *
          Erdos469.naturalLinearMertensUpper / Real.log (Y : ℝ)) *
        smallEuler 10 Y := by
  have hcorr := smallEuler_correction_le Y
  have hlinear := (Erdos469.natural_linearMertensProduct_bounds hY).2
  have hten : 0 ≤ smallEuler 10 Y := (smallEuler_pos 10 Y).le
  have hlinNonneg : 0 ≤
      (Erdos469.primesThrough Y).prod Erdos469.mertensLinearFactor :=
    Erdos469.linearMertensProduct_nonneg Y
  calc
    smallEuler 6 Y ≤
        ((Erdos469.primesThrough Y).prod fun p => 1 + 5 / (p : ℝ) ^ 2) *
          ((Erdos469.primesThrough Y).prod Erdos469.mertensLinearFactor) *
            smallEuler 10 Y :=
      smallEuler_six_le_correction_mul_linear_mul_ten Y
    _ ≤ Real.exp (5 * Erdos469.naturalSquareSeries) *
          ((Erdos469.primesThrough Y).prod Erdos469.mertensLinearFactor) *
            smallEuler 10 Y := by
      gcongr
    _ ≤ Real.exp (5 * Erdos469.naturalSquareSeries) *
          (Erdos469.naturalLinearMertensUpper / Real.log (Y : ℝ)) *
            smallEuler 10 Y := by
      gcongr
    _ = (Real.exp (5 * Erdos469.naturalSquareSeries) *
          Erdos469.naturalLinearMertensUpper / Real.log (Y : ℝ)) *
        smallEuler 10 Y := by ring

end

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos121/SmallFactors.lean` -/

section
/-!
# Finite small-prime assignments

Each prime through `Y` is either unused (label `0`) or assigned to one of the
ten edges of `K₅` (labels `1,...,10`).  An assigned label has weight `1/(4p)`.
The definitions below make global squarefreeness automatic and expose the
Euler product as a literal finite product of eleven-term sums.
-/

set_option autoImplicit false

noncomputable section

/-- A small prime together with its proof of membership in the cutoff set. -/
abbrev SmallPrime (Y : ℕ) := ↥(Erdos469.primesThrough Y)

/-- A global assignment: zero means unused and `e+1` means edge `e`. -/
abbrev SmallAssignment (Y : ℕ) := SmallPrime Y → Fin 11

def smallLocalWeight {Y : ℕ} (q : SmallPrime Y) (a : Fin 11) : ℝ :=
  if a = 0 then 1 else 1 / (4 * (q : ℕ))

def smallAssignmentWeight {Y : ℕ} (σ : SmallAssignment Y) : ℝ :=
  ∏ q, smallLocalWeight q (σ q)

def smallAssignedProduct {Y : ℕ} (σ : SmallAssignment Y) : ℕ :=
  ∏ q, if σ q = 0 then 1 else (q : ℕ)

/-- Logarithm of the assigned product, written additively from the outset. -/
def smallAssignedLog {Y : ℕ} (σ : SmallAssignment Y) : ℝ :=
  ∑ q, if σ q = 0 then 0 else Real.log (q : ℕ)

/-- Product of the small primes assigned to edge `e`. -/
def smallEdgeFactor {Y : ℕ} (σ : SmallAssignment Y) (e : Fin 10) : ℕ :=
  ∏ q, if σ q = e.succ then (q : ℕ) else 1

lemma smallLocalWeight_nonneg {Y : ℕ} (q : SmallPrime Y) (a : Fin 11) :
    0 ≤ smallLocalWeight q a := by
  unfold smallLocalWeight
  split <;> positivity

lemma smallAssignmentWeight_nonneg {Y : ℕ} (σ : SmallAssignment Y) :
    0 ≤ smallAssignmentWeight σ := by
  exact Finset.prod_nonneg fun q _ => smallLocalWeight_nonneg q (σ q)

lemma sum_smallLocalWeight {Y : ℕ} (q : SmallPrime Y) :
    (∑ a : Fin 11, smallLocalWeight q a) =
      1 + (10 : ℝ) / (4 * (q : ℕ)) := by
  rw [Fin.sum_univ_succ]
  simp [smallLocalWeight, div_eq_mul_inv]

/-- Exact Euler normalization of all global small-prime assignments. -/
theorem sum_smallAssignmentWeight (Y : ℕ) :
    (∑ σ : SmallAssignment Y, smallAssignmentWeight σ) = smallEuler 10 Y := by
  change (∑ σ : SmallAssignment Y, ∏ q, smallLocalWeight q (σ q)) = _
  rw [← Fintype.prod_sum]
  simp_rw [sum_smallLocalWeight]
  rw [smallEuler]
  exact Finset.prod_attach (Erdos469.primesThrough Y)
    (fun p : ℕ => (1 + (10 : ℝ) / (4 * p)))

private def cylinderLocalWeight {Y : ℕ} (q r : SmallPrime Y) (a : Fin 11) : ℝ :=
  if r = q then if a = 0 then 0 else smallLocalWeight r a
  else smallLocalWeight r a

private lemma sum_cylinderLocalWeight_same {Y : ℕ} (q : SmallPrime Y) :
    (∑ a : Fin 11, cylinderLocalWeight q q a) =
      (10 : ℝ) / (4 * (q : ℕ)) := by
  rw [Fin.sum_univ_succ]
  simp [cylinderLocalWeight, smallLocalWeight, div_eq_mul_inv]

private lemma sum_cylinderLocalWeight_ne {Y : ℕ} {q r : SmallPrime Y}
    (h : r ≠ q) :
    (∑ a : Fin 11, cylinderLocalWeight q r a) =
      1 + (10 : ℝ) / (4 * (r : ℕ)) := by
  simp only [cylinderLocalWeight, h, if_false]
  exact sum_smallLocalWeight r

private lemma cylinder_summand_eq {Y : ℕ} (q : SmallPrime Y)
    (σ : SmallAssignment Y) :
    (if σ q = 0 then 0 else smallAssignmentWeight σ) =
      ∏ r, cylinderLocalWeight q r (σ r) := by
  classical
  by_cases hq : σ q = 0
  · rw [if_pos hq]
    have hzero : cylinderLocalWeight q q (σ q) = 0 := by
      simp [cylinderLocalWeight, hq]
    exact (Finset.prod_eq_zero (Finset.mem_univ q) hzero).symm
  · rw [if_neg hq]
    change (∏ r, smallLocalWeight r (σ r)) = _
    apply Finset.prod_congr rfl
    intro r hr
    by_cases hrq : r = q
    · subst r
      simp [cylinderLocalWeight, hq]
    · simp [cylinderLocalWeight, hrq]

/-- Total weight of assignments in which one fixed small prime is used. -/
theorem sum_smallAssignmentWeight_assigned_le {Y : ℕ} (q : SmallPrime Y) :
    (∑ σ : SmallAssignment Y,
        if σ q = 0 then 0 else smallAssignmentWeight σ) ≤
      ((5 : ℝ) / (2 * (q : ℕ))) * smallEuler 10 Y := by
  classical
  calc
    (∑ σ : SmallAssignment Y,
        if σ q = 0 then 0 else smallAssignmentWeight σ) =
        ∑ σ : SmallAssignment Y, ∏ r, cylinderLocalWeight q r (σ r) := by
      apply Finset.sum_congr rfl
      intro σ hσ
      exact cylinder_summand_eq q σ
    _ = ∏ r : SmallPrime Y, ∑ a : Fin 11, cylinderLocalWeight q r a := by
      exact (Fintype.prod_sum (cylinderLocalWeight q)).symm
    _ ≤ ∏ r : SmallPrime Y,
        if r = q then ((5 : ℝ) / (2 * (q : ℕ))) *
          (1 + (10 : ℝ) / (4 * (r : ℕ)))
        else 1 + (10 : ℝ) / (4 * (r : ℕ)) := by
      apply Finset.prod_le_prod
      · intro r hr
        by_cases hrq : r = q
        · subst r
          rw [sum_cylinderLocalWeight_same]
          positivity
        · rw [sum_cylinderLocalWeight_ne hrq]
          positivity
      · intro r hr
        by_cases hrq : r = q
        · subst r
          rw [sum_cylinderLocalWeight_same]
          simp only [if_true]
          have hqPos : (0 : ℝ) < (q : ℕ) := by
            exact_mod_cast (Erdos469.mem_primesThrough.mp q.property).1.pos
          field_simp
          nlinarith
        · rw [sum_cylinderLocalWeight_ne hrq, if_neg hrq]
    _ = ((5 : ℝ) / (2 * (q : ℕ))) * smallEuler 10 Y := by
      rw [smallEuler]
      norm_num only [Nat.cast_ofNat]
      let z : SmallPrime Y → ℝ := fun t =>
        1 + (10 : ℝ) / (4 * (t : ℕ))
      have hattach :
          (∏ p ∈ Erdos469.primesThrough Y,
            (1 + (10 : ℝ) / (4 * (p : ℝ)))) = ∏ r : SmallPrime Y, z r := by
        exact (Finset.prod_attach (Erdos469.primesThrough Y)
          (fun p : ℕ => (1 + (10 : ℝ) / (4 * (p : ℝ))))).symm
      rw [hattach]
      change (∏ r : SmallPrime Y,
          if r = q then ((5 : ℝ) / (2 * (q : ℕ))) * z r else z r) =
        ((5 : ℝ) / (2 * (q : ℕ))) * (∏ r : SmallPrime Y, z r)
      rw [show (∏ r : SmallPrime Y,
          if r = q then ((5 : ℝ) / (2 * (q : ℕ))) * z r else z r) =
          (∏ r : SmallPrime Y,
            (if r = q then ((5 : ℝ) / (2 * (q : ℕ))) else 1)) *
            (∏ r : SmallPrime Y, z r) by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro r hr
        by_cases hrq : r = q <;> simp [hrq]]
      rw [Fintype.prod_ite_eq' q]

/-- First logarithmic moment of the assigned product. -/
theorem sum_weight_mul_smallAssignedLog_le (Y : ℕ) :
    (∑ σ : SmallAssignment Y,
        smallAssignmentWeight σ * smallAssignedLog σ) ≤
      smallEuler 10 Y * (5 / 2 : ℝ) *
        (Erdos469.primesThrough Y).sum Erdos469.classicalPrimeLogTerm := by
  classical
  rw [show (∑ σ : SmallAssignment Y,
      smallAssignmentWeight σ * smallAssignedLog σ) =
      ∑ q : SmallPrime Y, Real.log (q : ℕ) *
        (∑ σ : SmallAssignment Y,
          if σ q = 0 then 0 else smallAssignmentWeight σ) by
    simp only [smallAssignedLog, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q hq
    apply Finset.sum_congr rfl
    intro σ hσ
    by_cases hz : σ q = 0 <;> simp [hz]
    ring]
  calc
    (∑ q : SmallPrime Y, Real.log (q : ℕ) *
        (∑ σ : SmallAssignment Y,
          if σ q = 0 then 0 else smallAssignmentWeight σ)) ≤
        ∑ q : SmallPrime Y, Real.log (q : ℕ) *
          (((5 : ℝ) / (2 * (q : ℕ))) * smallEuler 10 Y) := by
      apply Finset.sum_le_sum
      intro q hq
      apply mul_le_mul_of_nonneg_left (sum_smallAssignmentWeight_assigned_le q)
      exact Real.log_nonneg (by
        exact_mod_cast (Erdos469.mem_primesThrough.mp q.property).1.one_le)
    _ = smallEuler 10 Y * (5 / 2 : ℝ) *
        (Erdos469.primesThrough Y).sum Erdos469.classicalPrimeLogTerm := by
      rw [← Finset.sum_attach (Erdos469.primesThrough Y)
        (fun p : ℕ => Erdos469.classicalPrimeLogTerm p)]
      rw [Finset.mul_sum]
      change (∑ q : SmallPrime Y, Real.log (q : ℕ) *
          (((5 : ℝ) / (2 * (q : ℕ))) * smallEuler 10 Y)) =
        ∑ q : SmallPrime Y,
          (smallEuler 10 Y * (5 / 2 : ℝ)) *
            Erdos469.classicalPrimeLogTerm (q : ℕ)
      apply Finset.sum_congr rfl
      intro q hq
      rw [Erdos469.classicalPrimeLogTerm]
      field_simp

lemma smallAssignedLog_nonneg {Y : ℕ} (σ : SmallAssignment Y) :
    0 ≤ smallAssignedLog σ := by
  apply Finset.sum_nonneg
  intro q hq
  split
  · norm_num
  · exact Real.log_nonneg (by
      exact_mod_cast (Erdos469.mem_primesThrough.mp q.property).1.one_le)

/-- Weight of assignments whose total assigned logarithm is at most `T`. -/
def smallControlledMass (Y : ℕ) (T : ℝ) : ℝ :=
  ∑ σ : SmallAssignment Y with smallAssignedLog σ ≤ T,
    smallAssignmentWeight σ

lemma small_tail_mul_threshold_le_moment {Y : ℕ} {T : ℝ} (hT : 0 ≤ T) :
    T * (∑ σ : SmallAssignment Y with T < smallAssignedLog σ,
      smallAssignmentWeight σ) ≤
      ∑ σ : SmallAssignment Y,
        smallAssignmentWeight σ * smallAssignedLog σ := by
  rw [Finset.mul_sum]
  calc
    (∑ σ : SmallAssignment Y with T < smallAssignedLog σ,
        T * smallAssignmentWeight σ) ≤
        ∑ σ : SmallAssignment Y with T < smallAssignedLog σ,
          smallAssignmentWeight σ * smallAssignedLog σ := by
      apply Finset.sum_le_sum
      intro σ hσ
      have hlt := (Finset.mem_filter.mp hσ).2
      nlinarith [smallAssignmentWeight_nonneg σ]
    _ ≤ ∑ σ : SmallAssignment Y,
        smallAssignmentWeight σ * smallAssignedLog σ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro σ hσ hnot
      exact mul_nonneg (smallAssignmentWeight_nonneg σ)
        (smallAssignedLog_nonneg σ)

lemma smallControlledMass_add_tail (Y : ℕ) (T : ℝ) :
    smallControlledMass Y T +
        (∑ σ : SmallAssignment Y with T < smallAssignedLog σ,
          smallAssignmentWeight σ) = smallEuler 10 Y := by
  rw [smallControlledMass, ← sum_smallAssignmentWeight Y]
  rw [← Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (SmallAssignment Y)))
    (p := fun σ => smallAssignedLog σ ≤ T)]
  apply congrArg₂ (· + ·) rfl
  apply Finset.sum_congr
  · ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    push Not
    exact Iff.rfl
  · intro σ hσ
    rfl

lemma classicalPrimeLogSum_le (Y : ℕ) (hY : 0 < Y) :
    (Erdos469.primesThrough Y).sum Erdos469.classicalPrimeLogTerm ≤
      Real.log (Y : ℝ) +
        (Erdos469.vonMangoldtHarmonicErrorConstant +
          Erdos469.nonPrimeVonMangoldtBound) := by
  have h := Erdos469.abs_log_sub_classicalPrimeLogSum_le hY
  rw [abs_le] at h
  linarith

/-- Concrete small-prime cutoff used by the `K₅` construction. -/
def smallCutoff (U : ℕ) : ℕ := 2 ^ (U / 1000000)

/-- The allowed total logarithm of all assigned small primes. -/
def smallLogBudget (U : ℕ) : ℝ :=
  (U : ℝ) * Real.log 2 / 1000

/-- At least half of the small-assignment Euler mass obeys the deterministic
size budget. -/
theorem eventually_smallControlledMass_ge_half :
    ∀ᶠ U : ℕ in Filter.atTop,
      smallEuler 10 (smallCutoff U) / 2 ≤
        smallControlledMass (smallCutoff U) (smallLogBudget U) := by
  let E : ℝ := Erdos469.vonMangoldtHarmonicErrorConstant +
    Erdos469.nonPrimeVonMangoldtBound
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [Filter.eventually_ge_atTop 2000000,
    Filter.eventually_ge_atTop
      (Nat.ceil (10000 * max E 0 / Real.log 2))] with U hU hUE
  let Y := smallCutoff U
  let T := smallLogBudget U
  have hUpos : (0 : ℝ) < U := by positivity
  have hTpos : 0 < T := by
    dsimp [T, smallLogBudget]
    positivity
  have hYpos : 0 < Y := by simp [Y, smallCutoff]
  have hlogY : Real.log (Y : ℝ) =
      ((U / 1000000 : ℕ) : ℝ) * Real.log 2 := by
    dsimp [Y, smallCutoff]
    convert Real.log_pow (2 : ℝ) (U / 1000000) using 1 <;> norm_num
  have hE : E ≤ (U : ℝ) * Real.log 2 / 10000 := by
    have hceil : 10000 * max E 0 / Real.log 2 ≤
        (Nat.ceil (10000 * max E 0 / Real.log 2) : ℝ) := Nat.le_ceil _
    have hcast : (Nat.ceil (10000 * max E 0 / Real.log 2) : ℝ) ≤ U := by
      exact_mod_cast hUE
    have hmax : E ≤ max E 0 := le_max_left _ _
    have hlogNonzero : Real.log 2 ≠ 0 := hlog2.ne'
    calc
      E ≤ max E 0 := hmax
      _ ≤ (U : ℝ) * Real.log 2 / 10000 := by
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 10000)).2
        apply (div_le_iff₀ hlog2).mp at hceil
        nlinarith
  have hfloor : ((U / 1000000 : ℕ) : ℝ) ≤ (U : ℝ) / 1000000 := by
    exact Nat.cast_div_le
  have hprimeLog :
      (Erdos469.primesThrough Y).sum Erdos469.classicalPrimeLogTerm ≤
        (U : ℝ) * Real.log 2 / 1000000 + E := by
    calc
      _ ≤ Real.log (Y : ℝ) + E := classicalPrimeLogSum_le Y hYpos
      _ ≤ (U : ℝ) * Real.log 2 / 1000000 + E := by
        rw [hlogY]
        have hmul := mul_le_mul_of_nonneg_right hfloor hlog2.le
        calc
          ((U / 1000000 : ℕ) : ℝ) * Real.log 2 + E ≤
              ((U : ℝ) / 1000000) * Real.log 2 + E :=
            by simpa [add_comm] using add_le_add_right hmul E
          _ = (U : ℝ) * Real.log 2 / 1000000 + E := by ring
  have hmoment :
      (∑ σ : SmallAssignment Y,
        smallAssignmentWeight σ * smallAssignedLog σ) ≤
        (T / 2) * smallEuler 10 Y := by
    calc
      _ ≤ smallEuler 10 Y * (5 / 2 : ℝ) *
          (Erdos469.primesThrough Y).sum Erdos469.classicalPrimeLogTerm :=
        sum_weight_mul_smallAssignedLog_le Y
      _ ≤ (T / 2) * smallEuler 10 Y := by
        have hEuler : 0 ≤ smallEuler 10 Y := (smallEuler_pos 10 Y).le
        have hcoeff : (5 / 2 : ℝ) *
            (Erdos469.primesThrough Y).sum Erdos469.classicalPrimeLogTerm ≤
              (U : ℝ) * Real.log 2 / 2000 := by
          nlinarith
        calc
          smallEuler 10 Y * (5 / 2 : ℝ) *
              (Erdos469.primesThrough Y).sum Erdos469.classicalPrimeLogTerm =
              ((5 / 2 : ℝ) *
                (Erdos469.primesThrough Y).sum Erdos469.classicalPrimeLogTerm) *
                smallEuler 10 Y := by ring
          _ ≤ ((U : ℝ) * Real.log 2 / 2000) * smallEuler 10 Y :=
            mul_le_mul_of_nonneg_right hcoeff hEuler
          _ = (T / 2) * smallEuler 10 Y := by
            dsimp [T, smallLogBudget]
            ring
  let tail : ℝ := ∑ σ : SmallAssignment Y with T < smallAssignedLog σ,
    smallAssignmentWeight σ
  have htailNonneg : 0 ≤ tail := by
    exact Finset.sum_nonneg fun σ hσ => smallAssignmentWeight_nonneg σ
  have hmarkov : T * tail ≤ (T / 2) * smallEuler 10 Y :=
    (small_tail_mul_threshold_le_moment hTpos.le).trans hmoment
  have htail : tail ≤ smallEuler 10 Y / 2 := by
    nlinarith
  have hpartition := smallControlledMass_add_tail Y T
  dsimp [tail] at htail
  nlinarith

lemma smallAssignedProduct_pos {Y : ℕ} (σ : SmallAssignment Y) :
    0 < smallAssignedProduct σ := by
  apply Finset.prod_pos
  intro q hq
  split
  · norm_num
  · exact (Erdos469.mem_primesThrough.mp q.property).1.pos

lemma smallEdgeFactor_pos {Y : ℕ} (σ : SmallAssignment Y) (e : Fin 10) :
    0 < smallEdgeFactor σ e := by
  apply Finset.prod_pos
  intro q hq
  split
  · exact (Erdos469.mem_primesThrough.mp q.property).1.pos
  · norm_num

/-- The ten edge factors multiply to the product of all assigned primes. -/
theorem prod_smallEdgeFactor {Y : ℕ} (σ : SmallAssignment Y) :
    (∏ e : Fin 10, smallEdgeFactor σ e) = smallAssignedProduct σ := by
  classical
  change (∏ e : Fin 10, ∏ q, if σ q = e.succ then (q : ℕ) else 1) =
    ∏ q, if σ q = 0 then 1 else (q : ℕ)
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro q hq
  by_cases hzero : σ q = 0
  · have hne : ∀ e : Fin 10, σ q ≠ e.succ := by
      intro e
      rw [hzero]
      exact (Fin.succ_ne_zero e).symm
    have hall : ∀ e : Fin 10,
        (if σ q = e.succ then (q : ℕ) else 1) = 1 := by
      intro e
      rw [if_neg (hne e)]
    rw [show (∏ e : Fin 10, if σ q = e.succ then (q : ℕ) else 1) =
        ∏ _e : Fin 10, 1 by
      apply Finset.prod_congr rfl
      intro e he
      exact hall e]
    simp [hzero]
  · let e : Fin 10 := ⟨(σ q).val - 1, by omega⟩
    have he : e.succ = σ q := by
      apply Fin.ext
      simp [e]
      omega
    rw [← he]
    simp only [Fin.succ_inj]
    simp

end

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos121/SmallSize.lean` -/

section
/-!
# Size bounds for the small-prime factors

The global small-prime assignment is restricted by a logarithmic budget.
This file converts that real logarithmic restriction into the natural-number
base-two logarithm bound needed when the dyadic large-prime bins are chosen.
-/

set_option autoImplicit false

noncomputable section

lemma log_smallAssignedProduct {Y : ℕ} (σ : SmallAssignment Y) :
    Real.log (smallAssignedProduct σ : ℝ) = smallAssignedLog σ := by
  rw [smallAssignedProduct, smallAssignedLog, Nat.cast_prod, Real.log_prod]
  · apply Finset.sum_congr rfl
    intro q hq
    by_cases hzero : σ q = 0 <;> simp [hzero]
  · intro q hq
    split
    · norm_num
    · exact_mod_cast (Erdos469.mem_primesThrough.mp q.property).1.ne_zero

lemma k5Tuple_smallEdgeFactor_dvd_assigned {Y : ℕ}
    (σ : SmallAssignment Y) (v : Fin 5) :
    k5Tuple (smallEdgeFactor σ) v ∣ smallAssignedProduct σ := by
  rw [← prod_smallEdgeFactor]
  fin_cases v
  · simp [k5Tuple, Fin.prod_univ_succ]
    refine ⟨smallEdgeFactor σ 4 * smallEdgeFactor σ 5 * smallEdgeFactor σ 6 *
      smallEdgeFactor σ 7 * smallEdgeFactor σ 8 * smallEdgeFactor σ 9, ?_⟩
    ring
  · simp [k5Tuple, Fin.prod_univ_succ]
    refine ⟨smallEdgeFactor σ 1 * smallEdgeFactor σ 2 * smallEdgeFactor σ 3 *
      smallEdgeFactor σ 7 * smallEdgeFactor σ 8 * smallEdgeFactor σ 9, ?_⟩
    ring
  · simp [k5Tuple, Fin.prod_univ_succ]
    refine ⟨smallEdgeFactor σ 0 * smallEdgeFactor σ 2 * smallEdgeFactor σ 3 *
      smallEdgeFactor σ 5 * smallEdgeFactor σ 6 * smallEdgeFactor σ 9, ?_⟩
    ring
  · simp [k5Tuple, Fin.prod_univ_succ]
    refine ⟨smallEdgeFactor σ 0 * smallEdgeFactor σ 1 * smallEdgeFactor σ 3 *
      smallEdgeFactor σ 4 * smallEdgeFactor σ 6 * smallEdgeFactor σ 8, ?_⟩
    ring
  · simp [k5Tuple, Fin.prod_univ_succ]
    refine ⟨smallEdgeFactor σ 0 * smallEdgeFactor σ 1 * smallEdgeFactor σ 2 *
      smallEdgeFactor σ 4 * smallEdgeFactor σ 5 * smallEdgeFactor σ 7, ?_⟩
    ring

lemma k5Tuple_smallEdgeFactor_le_assigned {Y : ℕ}
    (σ : SmallAssignment Y) (v : Fin 5) :
    k5Tuple (smallEdgeFactor σ) v ≤ smallAssignedProduct σ := by
  exact Nat.le_of_dvd (smallAssignedProduct_pos σ)
    (k5Tuple_smallEdgeFactor_dvd_assigned σ v)

lemma log_k5Tuple_smallEdgeFactor_le {Y : ℕ}
    (σ : SmallAssignment Y) (v : Fin 5) :
    Real.log (k5Tuple (smallEdgeFactor σ) v : ℝ) ≤ smallAssignedLog σ := by
  rw [← log_smallAssignedProduct]
  apply Real.log_le_log
  · exact_mod_cast (by
      fin_cases v <;> simp [k5Tuple, smallEdgeFactor_pos σ] :
        0 < k5Tuple (smallEdgeFactor σ) v)
  · exact_mod_cast k5Tuple_smallEdgeFactor_le_assigned σ v

lemma natLog_two_mul_log_two_le_log (n : ℕ) (hn : 0 < n) :
    (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
  have hpow := Nat.pow_log_le_self 2 hn.ne'
  have hpowPos : (0 : ℝ) < ((2 ^ Nat.log 2 n : ℕ) : ℝ) := by positivity
  have hpowCast : (((2 ^ Nat.log 2 n : ℕ) : ℕ) : ℝ) ≤ (n : ℝ) :=
    Nat.cast_le.mpr hpow
  have hlog := Real.log_le_log hpowPos hpowCast
  rw [show (((2 ^ Nat.log 2 n : ℕ) : ℝ)) = (2 : ℝ) ^ Nat.log 2 n by
    norm_num, Real.log_pow] at hlog
  simpa using hlog

/-- Every vertex small factor consumes at most one thousandth of the dyadic
logarithmic scale. -/
lemma controlled_smallFactor_log_le {U : ℕ}
    {σ : SmallAssignment (smallCutoff U)}
    (hσ : smallAssignedLog σ ≤ smallLogBudget U) (v : Fin 5) :
    Nat.log 2 (k5Tuple (smallEdgeFactor σ) v) ≤ U / 1000 := by
  let d := k5Tuple (smallEdgeFactor σ) v
  have hdPos : 0 < d := by
    dsimp [d]
    fin_cases v <;> simp [k5Tuple, smallEdgeFactor_pos σ]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hchain : (Nat.log 2 d : ℝ) * Real.log 2 ≤
      (U : ℝ) * Real.log 2 / 1000 :=
    (natLog_two_mul_log_two_le_log d hdPos).trans
      ((log_k5Tuple_smallEdgeFactor_le σ v).trans hσ)
  have hreal : (Nat.log 2 d : ℝ) ≤ (U : ℝ) / 1000 := by
    nlinarith
  have hcast : (1000 * Nat.log 2 d : ℝ) ≤ (U : ℝ) := by
    nlinarith
  have hnat : 1000 * Nat.log 2 d ≤ U := by exact_mod_cast hcast
  exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 1000)).2 (by
    simpa [Nat.mul_comm] using hnat)

/-- A fixed dyadic offset that places the five output coordinates in pairwise
disjoint magnitude windows. -/
def k5VertexOffset (v : Fin 5) : ℕ := 100 * v.val + 6

/-- Target row sum for the four large-prime bins incident to a vertex.  The
vertex-dependent offset is mathematically inessential, but makes injectivity
of every resulting tuple immediate from its size bounds. -/
def k5Target (U : ℕ) {σ : SmallAssignment (smallCutoff U)} (v : Fin 5) : ℕ :=
  U - Nat.log 2 (k5Tuple (smallEdgeFactor σ) v) - k5VertexOffset v

lemma k5Target_bounds {U : ℕ} (hU : 1000000000 ≤ U)
    {σ : SmallAssignment (smallCutoff U)}
    (hσ : smallAssignedLog σ ≤ smallLogBudget U) (v : Fin 5) :
    998 * U / 1000 ≤ k5Target (σ := σ) U v ∧
      k5Target (σ := σ) U v ≤ U := by
  have hlog := controlled_smallFactor_log_le hσ v
  have hv : v.val ≤ 4 := by omega
  unfold k5Target
  simp only [k5VertexOffset]
  omega

end

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos121/Fiber.lean` -/

section
/-!
# Fibres of the `K₅` bin lattice

Fixing the four bins incident to one vertex leaves at most two free
parameters.  This is the rank-three statement for the four incident columns,
spelled out for the explicit lattice used in this development.
-/

set_option autoImplicit false

def k5EdgeEnds : Fin 10 → Fin 5 × Fin 5 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (1, 2),
    (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

def k5Incident (v : Fin 5) (e : Fin 10) : Prop :=
  v = (k5EdgeEnds e).1 ∨ v = (k5EdgeEnds e).2

instance (v : Fin 5) (e : Fin 10) : Decidable (k5Incident v e) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- Two coordinates which encode a fibre after the four bins at `v` have
been fixed. -/
def k5FiberCode (v : Fin 5) (t : Fin 5 → ℕ) : Fin 2 → ℕ :=
  ![![t 0, t 1], ![t 2, t 3], ![t 0, t 1], ![t 1, t 3], ![t 0, t 2]] v

/-- The only rounding ambiguity in the solved coordinates is removed by one
parity bit. -/
def k5FiberParity (v : Fin 5) (t : Fin 5 → ℕ) : Fin 2 :=
  if v.val ≤ 2 then ⟨t 4 % 2, Nat.mod_lt _ (by norm_num)⟩ else 0

lemma k5SolvedBinsInt_cross_separated {U : ℕ} (hU : 1000000000 ≤ U)
    {s s' : Fin 5 → ℕ}
    (hsLower : ∀ i, 998 * U / 1000 ≤ s i)
    (hsUpper : ∀ i, s i ≤ U)
    (hsLower' : ∀ i, 998 * U / 1000 ≤ s' i)
    (hsUpper' : ∀ i, s' i ≤ U)
    {t t' : Fin 5 → ℕ} (ht : t ∈ k5ParameterBox U)
    (ht' : t' ∈ k5ParameterBox U) {e f : Fin 10} (hef : e ≠ f) :
    k5SolvedBins U s t e + 1 < k5SolvedBins U s' t' f ∨
      k5SolvedBins U s' t' f + 1 < k5SolvedBins U s t e := by
  have he := k5SolvedBinsInt_close_base hU hsLower hsUpper ht e
  have hf := k5SolvedBinsInt_close_base hU hsLower' hsUpper' ht' f
  have hne := k5SolvedBinsInt_nonneg hU hsLower hsUpper ht e
  have hnf := k5SolvedBinsInt_nonneg hU hsLower' hsUpper' ht' f
  have heq : (k5SolvedBins U s t e : ℤ) =
      k5SolvedBinsInt s (k5FreeBins U t) e := by
    simp [k5SolvedBins, Int.toNat_of_nonneg hne]
  have hfq : (k5SolvedBins U s' t' f : ℤ) =
      k5SolvedBinsInt s' (k5FreeBins U t') f := by
    simp [k5SolvedBins, Int.toNat_of_nonneg hnf]
  rw [← heq] at he
  rw [← hfq] at hf
  have hgap : 2 * (U / 200) + 1 < 20 * (U / 1000) := by omega
  have hcoefE : 20 ≤ k5BaseCoefficient e :=
    (by norm_num : 20 ≤ 40).trans (k5BaseCoefficient_ge e)
  have hcoefF : 20 ≤ k5BaseCoefficient f :=
    (by norm_num : 20 ≤ 40).trans (k5BaseCoefficient_ge f)
  have hcoefMulE := Nat.mul_le_mul_right (U / 1000) hcoefE
  have hcoefMulF := Nat.mul_le_mul_right (U / 1000) hcoefF
  rcases k5BaseCoefficient_separated hef with hsep | hsep
  · left
    have hmul := Nat.mul_le_mul_right (U / 1000) hsep
    rw [Nat.add_mul] at hmul
    omega
  · right
    have hmul := Nat.mul_le_mul_right (U / 1000) hsep
    rw [Nat.add_mul] at hmul
    omega

/-- On a fixed row-target lattice, the incident bins and the two-coordinate
code determine all five free parameters. -/
lemma k5Parameter_eq_of_incident_bins_eq {U : ℕ} (hU : 1000000000 ≤ U)
    {s : Fin 5 → ℕ} (hsLower : ∀ i, 998 * U / 1000 ≤ s i)
    (hsUpper : ∀ i, s i ≤ U) {t t' : Fin 5 → ℕ}
    (ht : t ∈ k5ParameterBox U) (ht' : t' ∈ k5ParameterBox U)
    (v : Fin 5)
    (hinc : ∀ e, k5Incident v e →
      k5SolvedBins U s t e = k5SolvedBins U s t' e)
    (hcode : k5FiberCode v t = k5FiberCode v t')
    (hparity : k5FiberParity v t = k5FiberParity v t') : t = t' := by
  have hn : ∀ e : Fin 10,
      0 ≤ k5SolvedBinsInt s (k5FreeBins U t) e :=
    k5SolvedBinsInt_nonneg hU hsLower hsUpper ht
  have hn' : ∀ e : Fin 10,
      0 ≤ k5SolvedBinsInt s (k5FreeBins U t') e :=
    k5SolvedBinsInt_nonneg hU hsLower hsUpper ht'
  have hbin : ∀ e, k5Incident v e →
      k5SolvedBinsInt s (k5FreeBins U t) e =
        k5SolvedBinsInt s (k5FreeBins U t') e := by
    intro e he
    have h := hinc e he
    simpa [k5SolvedBins, Int.toNat_of_nonneg (hn e),
      Int.toNat_of_nonneg (hn' e)] using congrArg Int.ofNat h
  fin_cases v
  · have h0 := hbin 0 (by simp [k5Incident, k5EdgeEnds])
    have h2 := hbin 2 (by simp [k5Incident, k5EdgeEnds])
    have h3 := hbin 3 (by simp [k5Incident, k5EdgeEnds])
    have hc0 := congrFun hcode 0
    have hc1 := congrFun hcode 1
    have hp := congrArg Fin.val hparity
    simp [k5SolvedBinsInt, k5FreeBins, k5FiberCode, k5FiberParity] at h0 h2 h3 hc0 hc1 hp
    have ht0 : t 0 = t' 0 := hc0
    have ht1 : t 1 = t' 1 := hc1
    have ht2 : t 2 = t' 2 := by omega
    have ht3 : t 3 = t' 3 := by omega
    have ht4 : t 4 = t' 4 := by omega
    funext i
    fin_cases i <;> assumption
  · have h4 := hbin 4 (by simp [k5Incident, k5EdgeEnds])
    have h5 := hbin 5 (by simp [k5Incident, k5EdgeEnds])
    have h6 := hbin 6 (by simp [k5Incident, k5EdgeEnds])
    have hc0 := congrFun hcode 0
    have hc1 := congrFun hcode 1
    have hp := congrArg Fin.val hparity
    simp [k5SolvedBinsInt, k5FreeBins, k5FiberCode, k5FiberParity] at h4 h5 h6 hc0 hc1 hp
    have ht0 : t 0 = t' 0 := by omega
    have ht1 : t 1 = t' 1 := by omega
    have ht2 : t 2 = t' 2 := hc0
    have ht3 : t 3 = t' 3 := hc1
    have ht4 : t 4 = t' 4 := by omega
    funext i
    fin_cases i <;> assumption
  · have h4 := hbin 4 (by simp [k5Incident, k5EdgeEnds])
    have h7 := hbin 7 (by simp [k5Incident, k5EdgeEnds])
    have h8 := hbin 8 (by simp [k5Incident, k5EdgeEnds])
    have hc0 := congrFun hcode 0
    have hc1 := congrFun hcode 1
    have hp := congrArg Fin.val hparity
    simp [k5SolvedBinsInt, k5FreeBins, k5FiberCode, k5FiberParity] at h4 h7 h8 hc0 hc1 hp
    have ht0 : t 0 = t' 0 := hc0
    have ht1 : t 1 = t' 1 := hc1
    have ht2 : t 2 = t' 2 := by omega
    have ht3 : t 3 = t' 3 := by omega
    have ht4 : t 4 = t' 4 := by omega
    funext i
    fin_cases i <;> assumption
  · have h5 := hbin 5 (by simp [k5Incident, k5EdgeEnds])
    have h7 := hbin 7 (by simp [k5Incident, k5EdgeEnds])
    have h9 := hbin 9 (by simp [k5Incident, k5EdgeEnds])
    have hc0 := congrFun hcode 0
    have hc1 := congrFun hcode 1
    simp [k5SolvedBinsInt, k5FreeBins, k5FiberCode] at h5 h7 h9 hc0 hc1
    have ht0 : t 0 = t' 0 := by omega
    have ht1 : t 1 = t' 1 := hc0
    have ht2 : t 2 = t' 2 := by omega
    have ht3 : t 3 = t' 3 := hc1
    have ht4 : t 4 = t' 4 := by omega
    funext i
    fin_cases i <;> assumption
  · have h6 := hbin 6 (by simp [k5Incident, k5EdgeEnds])
    have h8 := hbin 8 (by simp [k5Incident, k5EdgeEnds])
    have h9 := hbin 9 (by simp [k5Incident, k5EdgeEnds])
    have hc0 := congrFun hcode 0
    have hc1 := congrFun hcode 1
    simp [k5SolvedBinsInt, k5FreeBins, k5FiberCode] at h6 h8 h9 hc0 hc1
    have ht0 : t 0 = t' 0 := hc0
    have ht1 : t 1 = t' 1 := by omega
    have ht2 : t 2 = t' 2 := hc1
    have ht3 : t 3 = t' 3 := by omega
    have ht4 : t 4 = t' 4 := by omega
    funext i
    fin_cases i <;> assumption

/-- Parameters in the finite box. -/
abbrev K5Parameter (U : ℕ) := ↥(k5ParameterBox U)

/-- A bounded version of `k5FiberCode`. -/
def k5BoundedFiberCode (U : ℕ) (v : Fin 5) (t : K5Parameter U) :
    Fin 2 → Fin (U / 100000000 + 1) := fun j =>
  ⟨k5FiberCode v t.1 j, by
    have ht := mem_k5ParameterBox.mp t.2
    fin_cases v <;> fin_cases j <;>
      simp only [k5FiberCode, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue] <;>
      exact Nat.lt_succ_of_le (ht _)⟩

/-- The fibre over the four incident bins of a reference parameter. -/
abbrev K5IncidentFiber (U : ℕ) (s : Fin 5 → ℕ) (v : Fin 5)
    (t₀ : K5Parameter U) :=
  {t : K5Parameter U // ∀ e, k5Incident v e →
    k5SolvedBins U s t.1 e = k5SolvedBins U s t₀.1 e}

def k5FiberEmbeddingData {U : ℕ} {s : Fin 5 → ℕ} {v : Fin 5}
    {t₀ : K5Parameter U} (t : K5IncidentFiber U s v t₀) :
    (Fin 2 → Fin (U / 100000000 + 1)) × Fin 2 :=
  (k5BoundedFiberCode U v t.1, k5FiberParity v t.1.1)

lemma k5FiberEmbeddingData_injective {U : ℕ} (hU : 1000000000 ≤ U)
    {s : Fin 5 → ℕ} (hsLower : ∀ i, 998 * U / 1000 ≤ s i)
    (hsUpper : ∀ i, s i ≤ U) {v : Fin 5} {t₀ : K5Parameter U} :
    Function.Injective
      (k5FiberEmbeddingData (U := U) (s := s) (v := v) (t₀ := t₀)) := by
  intro t t' heq
  apply Subtype.ext
  apply Subtype.ext
  apply k5Parameter_eq_of_incident_bins_eq hU hsLower hsUpper
      t.1.2 t'.1.2 v
  · intro e he
    exact (t.2 e he).trans (t'.2 e he).symm
  · funext j
    have h := congrFun (congrArg Prod.fst heq) j
    exact congrArg Fin.val h
  · exact congrArg Prod.snd heq

/-- Quantitative rank-three bound: at most two box coordinates and one
parity bit remain after the incident bins have been fixed. -/
theorem card_k5IncidentFiber_le {U : ℕ} (hU : 1000000000 ≤ U)
    {s : Fin 5 → ℕ} (hsLower : ∀ i, 998 * U / 1000 ≤ s i)
    (hsUpper : ∀ i, s i ≤ U) (v : Fin 5) (t₀ : K5Parameter U) :
    Fintype.card (K5IncidentFiber U s v t₀) ≤
      2 * (U / 100000000 + 1) ^ 2 := by
  have hcard := Fintype.card_le_of_injective
    (k5FiberEmbeddingData (U := U) (s := s) (v := v) (t₀ := t₀))
    (k5FiberEmbeddingData_injective hU hsLower hsUpper
      (v := v) (t₀ := t₀))
  simpa [Fintype.card_prod, Fintype.card_pi, Nat.mul_comm] using hcard

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/UnitFractions/Definitions.lean` -/

namespace UnitFractions

noncomputable section
attribute [local instance] Classical.propDecidable

end

end UnitFractions

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos285/SmoothReservoir.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Erdős 285: a reservoir of products of five nearby primes

Martin's proof uses a positive-density theorem for smooth numbers only to obtain
enough unused denominators for a cardinality adjustment.  A smaller reservoir
suffices for that use.  This file constructs one from products of five distinct
primes in the interval `(9y/10,y]`.

There are asymptotically a positive constant times `y / log y` primes in this
interval.  Products of five-element subsets are distinct by unique
factorization, so the reservoir has order `(y / log y)^5`.  Every product lies
in `(y^5/2,y^5]` and every prime-power divisor is at most `y`.
-/

open _root_.Filter _root_.Finset _root_.Real _root_.Asymptotics
namespace Erdos285

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Primes in the fixed narrow interval `(9y/10,y]`. -/
def reservoirPrimes (y : ℝ) : Finset ℕ :=
  Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊(9 / 10 : ℝ) * y⌋₊

lemma mem_reservoirPrimes {y : ℝ} {p : ℕ} (hp : p ∈ reservoirPrimes y) :
    p.Prime ∧ (9 / 10 : ℝ) * y < p ∧ (p : ℝ) ≤ y := by
  rw [reservoirPrimes, Finset.mem_sdiff] at hp
  have hpUpper := Nat.mem_primesLE.mp hp.1
  have hpLower : ⌊(9 / 10 : ℝ) * y⌋₊ < p := by
    simpa [Nat.mem_primesLE, hpUpper.2] using hp.2
  have hy : 0 ≤ y := by
    have hfloorPos : 0 < ⌊y⌋₊ := lt_of_lt_of_le hpUpper.2.pos hpUpper.1
    exact zero_le_one.trans (Nat.floor_pos.mp hfloorPos)
  refine ⟨hpUpper.2, Nat.lt_of_floor_lt hpLower, ?_⟩
  exact (Nat.cast_le.mpr hpUpper.1).trans (Nat.floor_le hy)

lemma reservoirPrime_pos {y : ℝ} {p : ℕ} (hp : p ∈ reservoirPrimes y) : 0 < p :=
  (mem_reservoirPrimes hp).1.pos

/-! ## Prime-number-theorem input -/

lemma reservoirPrimes_card_eq (y : ℝ) (hy : 0 ≤ y) :
    ((reservoirPrimes y).card : ℝ) =
      Nat.primeCounting ⌊y⌋₊ - Nat.primeCounting ⌊(9 / 10 : ℝ) * y⌋₊ := by
  have hfloor : ⌊(9 / 10 : ℝ) * y⌋₊ ≤ ⌊y⌋₊ := by
    exact Nat.floor_mono (by nlinarith)
  have hsub : Nat.primesLE ⌊(9 / 10 : ℝ) * y⌋₊ ⊆ Nat.primesLE ⌊y⌋₊ :=
    Nat.primesLE_mono hfloor
  rw [reservoirPrimes, Finset.card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting]
  rw [Nat.cast_sub (Nat.monotone_primeCounting hfloor)]

/-- A quantitative eventual lower bound for the number of primes in `(9y/10,y]`.
The deliberately loose constant makes the statement convenient downstream. -/
theorem eventually_reservoirPrimes_card_lower :
    ∀ᶠ y : ℝ in atTop,
      y / (100 * Real.log y) ≤ ((reservoirPrimes y).card : ℝ) := by
  obtain ⟨e, he, hpi⟩ := pi_alt
  have heBound := he.bound (show (0 : ℝ) < 1 / 100 by norm_num)
  have hscale : Tendsto (fun y : ℝ ↦ (9 / 10 : ℝ) * y) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have heBoundScaled := hscale.eventually heBound
  filter_upwards [heBound, heBoundScaled, eventually_gt_atTop 2,
    Real.tendsto_log_atTop.eventually_ge_atTop (-100 * Real.log (9 / 10 : ℝ))]
      with y hey hecy hy hlogLarge
  have hy0 : 0 ≤ y := by linarith
  have hyPos : 0 < y := by linarith
  have hcy0 : 0 < (9 / 10 : ℝ) * y := mul_pos (by norm_num) hyPos
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hlogcy : 0 < Real.log ((9 / 10 : ℝ) * y) := by
    apply Real.log_pos
    nlinarith
  have hlogCompare : (99 / 100 : ℝ) * Real.log y ≤
      Real.log ((9 / 10 : ℝ) * y) := by
    rw [Real.log_mul (by norm_num : (9 / 10 : ℝ) ≠ 0) (ne_of_gt hyPos)]
    nlinarith
  have heLower : (99 / 100 : ℝ) ≤ 1 + e y := by
    have := (abs_le.mp (show |e y| ≤ (1 / 100 : ℝ) by simpa using hey)).1
    linarith
  have heUpper : 1 + e ((9 / 10 : ℝ) * y) ≤ (101 / 100 : ℝ) := by
    have := (abs_le.mp (show |e ((9 / 10 : ℝ) * y)| ≤ (1 / 100 : ℝ) by
      simpa using hecy)).2
    linarith
  have hpiLower : (99 / 100 : ℝ) * (y / Real.log y) ≤
      Nat.primeCounting ⌊y⌋₊ := by
    rw [hpi y]
    simpa [mul_div_assoc] using
      mul_le_mul_of_nonneg_right heLower (div_nonneg hy0 hlogy.le)
  have hpiUpper : (Nat.primeCounting ⌊(9 / 10 : ℝ) * y⌋₊ : ℝ) ≤
      (19 / 20 : ℝ) * (y / Real.log y) := by
    rw [hpi ((9 / 10 : ℝ) * y)]
    apply (div_le_iff₀ hlogcy).2
    calc
      (1 + e ((9 / 10 : ℝ) * y)) * ((9 / 10 : ℝ) * y)
          ≤ (101 / 100 : ℝ) * ((9 / 10 : ℝ) * y) := by
            exact mul_le_mul_of_nonneg_right heUpper hcy0.le
      _ ≤ (19 / 20 : ℝ) * (y / Real.log y) *
          ((99 / 100 : ℝ) * Real.log y) := by
            field_simp
            nlinarith
      _ ≤ (19 / 20 : ℝ) * (y / Real.log y) *
          Real.log ((9 / 10 : ℝ) * y) := by
            gcongr
  rw [reservoirPrimes_card_eq y hy0]
  calc
    y / (100 * Real.log y) ≤
        (99 / 100 : ℝ) * (y / Real.log y) -
          (19 / 20 : ℝ) * (y / Real.log y) := by
      field_simp
      nlinarith
    _ ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) -
        Nat.primeCounting ⌊(9 / 10 : ℝ) * y⌋₊ := sub_le_sub hpiLower hpiUpper

end

end Erdos285

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos121/PrimeBins.lean` -/

section
/-!
# Reciprocal mass in dyadic prime bins

The `K₅` construction for Erdős Problem 121 uses primes in the bin
`(2^b, 2^(b+1)]`, with weight `1/p`.  This file packages the only analytic
estimate needed for those bins: their reciprocal mass is comparable to
`1 / b`, uniformly for all sufficiently large natural `b`.
-/

open _root_.Filter
set_option autoImplicit false

noncomputable section

/-- Reciprocal-prime mass of the dyadic bin `(2^b,2^(b+1)]`. -/
def dyadicPrimeMass (b : ℕ) : ℝ :=
  (Erdos888.dyadicPrimes (2 ^ b)).sum fun p => (p : ℝ)⁻¹

lemma dyadicPrimeMass_nonneg (b : ℕ) : 0 ≤ dyadicPrimeMass b := by
  exact Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (by positivity)

lemma dyadicPrimeMass_upper_of_count {C : ℝ} (hC : 0 ≤ C) (b : ℕ)
    (hcount : ((Erdos888.dyadicPrimes (2 ^ b)).card : ℝ) ≤
      C * (((2 ^ b : ℕ) : ℝ) / Erdos888.lambda ((2 ^ b : ℕ) : ℝ))) :
    dyadicPrimeMass b ≤ C / Erdos888.lambda ((2 ^ b : ℕ) : ℝ) := by
  have hpow : (0 : ℝ) < ((2 ^ b : ℕ) : ℝ) := by positivity
  have hterm : ∀ p ∈ Erdos888.dyadicPrimes (2 ^ b),
      (p : ℝ)⁻¹ ≤ (((2 ^ b : ℕ) : ℝ))⁻¹ := by
    intro p hp
    have hpgt : (2 ^ b : ℕ) < p := (Erdos888.mem_dyadicPrimes.mp hp).2.1
    have hpPos : (0 : ℝ) < p := by
      exact_mod_cast (Erdos888.mem_dyadicPrimes.mp hp).1.pos
    exact (inv_le_inv₀ hpPos hpow).2
      (by exact_mod_cast hpgt.le)
  calc
    dyadicPrimeMass b ≤
        ((Erdos888.dyadicPrimes (2 ^ b)).card : ℝ) *
          (((2 ^ b : ℕ) : ℝ))⁻¹ := by
      rw [dyadicPrimeMass]
      simpa [nsmul_eq_mul] using
        (Finset.sum_le_card_nsmul (Erdos888.dyadicPrimes (2 ^ b))
          (fun p => (p : ℝ)⁻¹) ((((2 ^ b : ℕ) : ℝ))⁻¹) hterm)
    _ ≤ (C * (((2 ^ b : ℕ) : ℝ) /
          Erdos888.lambda ((2 ^ b : ℕ) : ℝ))) *
          (((2 ^ b : ℕ) : ℝ))⁻¹ := by
      gcongr
    _ = C / Erdos888.lambda ((2 ^ b : ℕ) : ℝ) := by
      field_simp

lemma reservoirPrimes_subset_dyadic (b : ℕ) :
    Erdos285.reservoirPrimes (((2 ^ (b + 1) : ℕ) : ℝ)) ⊆
      Erdos888.dyadicPrimes (2 ^ b) := by
  intro p hp
  have hp' := Erdos285.mem_reservoirPrimes hp
  apply Erdos888.mem_dyadicPrimes.mpr
  refine ⟨hp'.1, ?_, ?_⟩
  · have hpow : (0 : ℝ) < ((2 ^ b : ℕ) : ℝ) := by positivity
    have hcast : (((2 ^ (b + 1) : ℕ) : ℝ)) =
        2 * (((2 ^ b : ℕ) : ℝ)) := by
      norm_num [pow_succ, mul_comm]
    rw [hcast] at hp'
    have : (((2 ^ b : ℕ) : ℝ)) < p := by nlinarith
    exact_mod_cast this
  · have hcast : (((2 ^ (b + 1) : ℕ) : ℝ)) =
        ((2 * 2 ^ b : ℕ) : ℝ) := by
      norm_num [pow_succ, mul_comm]
    exact_mod_cast (hp'.2.2.trans_eq hcast)

lemma reservoir_card_div_le_dyadicPrimeMass (b : ℕ) :
    ((Erdos285.reservoirPrimes (((2 ^ (b + 1) : ℕ) : ℝ))).card : ℝ) /
        (((2 ^ (b + 1) : ℕ) : ℝ)) ≤ dyadicPrimeMass b := by
  let R := Erdos285.reservoirPrimes (((2 ^ (b + 1) : ℕ) : ℝ))
  have hsub : R ⊆ Erdos888.dyadicPrimes (2 ^ b) :=
    reservoirPrimes_subset_dyadic b
  calc
    (R.card : ℝ) / (((2 ^ (b + 1) : ℕ) : ℝ)) =
        R.sum (fun _ => ((((2 ^ (b + 1) : ℕ) : ℝ))⁻¹)) := by
      simp [div_eq_mul_inv]
    _ ≤ R.sum (fun p => (p : ℝ)⁻¹) := by
      apply Finset.sum_le_sum
      intro p hp
      have hpUpper := (Erdos285.mem_reservoirPrimes hp).2.2
      have hpPos : (0 : ℝ) < p := by
        exact_mod_cast Erdos285.reservoirPrime_pos hp
      have hyPos : (0 : ℝ) < (((2 ^ (b + 1) : ℕ) : ℝ)) := by positivity
      exact (inv_le_inv₀ hyPos hpPos).2 hpUpper
    _ ≤ (Erdos888.dyadicPrimes (2 ^ b)).sum (fun p => (p : ℝ)⁻¹) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
        inv_nonneg.mpr (by positivity)
    _ = dyadicPrimeMass b := rfl

/-- Uniform two-sided reciprocal-mass estimate for dyadic prime bins. -/
theorem eventually_dyadicPrimeMass_bounds :
    ∀ᶠ b : ℕ in atTop,
      (1 : ℝ) / (200 * b) ≤ dyadicPrimeMass b ∧
        dyadicPrimeMass b ≤ (4 * Classical.choose
          Erdos888.exists_forall_dyadicPrimeCount_le_scale) / b := by
  let C : ℝ := Classical.choose Erdos888.exists_forall_dyadicPrimeCount_le_scale
  have hCspec := Classical.choose_spec
    Erdos888.exists_forall_dyadicPrimeCount_le_scale
  have hCpos : 0 < C := hCspec.1
  have hcount : ∀ X : ℕ,
      ((Erdos888.dyadicPrimes X).card : ℝ) ≤
        C * ((X : ℝ) / Erdos888.lambda (X : ℝ)) := hCspec.2
  have htendsto : Tendsto (fun b : ℕ => (((2 ^ (b + 1) : ℕ) : ℝ)))
      atTop atTop := by
    have hpowNat : Tendsto (fun b : ℕ => (2 : ℕ) ^ b) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    exact tendsto_natCast_atTop_atTop.comp
      (hpowNat.comp (tendsto_add_atTop_nat 1))
  have hreservoir := htendsto.eventually
    Erdos285.eventually_reservoirPrimes_card_lower
  filter_upwards [hreservoir, eventually_ge_atTop 2] with b hres hb
  have hbR : (0 : ℝ) < b := by positivity
  have hy : (0 : ℝ) < (((2 ^ (b + 1) : ℕ) : ℝ)) := by positivity
  have hlogpow : Real.log (((2 ^ (b + 1) : ℕ) : ℝ)) =
      (b + 1 : ℝ) * Real.log 2 := by
    convert Real.log_pow (2 : ℝ) (b + 1) using 1 <;> norm_num
  have hlogUpper : Real.log (((2 ^ (b + 1) : ℕ) : ℝ)) ≤ 2 * b := by
    rw [hlogpow]
    have hlog2 : Real.log 2 ≤ 1 :=
      Real.log_two_lt_d9.le.trans (by norm_num)
    have hlog2nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hb1 : ((b + 1 : ℕ) : ℝ) ≤ 2 * (b : ℝ) := by
      exact_mod_cast (show b + 1 ≤ 2 * b by omega)
    calc
      ((b : ℝ) + 1) * Real.log 2 ≤ ((b : ℝ) + 1) * 1 := by
        gcongr
      _ ≤ 2 * (b : ℝ) := by norm_num at hb1 ⊢; exact hb1
  have hlogPos : 0 < Real.log (((2 ^ (b + 1) : ℕ) : ℝ)) := by
    apply Real.log_pos
    exact_mod_cast Nat.one_lt_two_pow (by omega : b + 1 ≠ 0)
  have hlowerRaw :
      (1 : ℝ) / (100 * Real.log (((2 ^ (b + 1) : ℕ) : ℝ))) ≤
        ((Erdos285.reservoirPrimes (((2 ^ (b + 1) : ℕ) : ℝ))).card : ℝ) /
          (((2 ^ (b + 1) : ℕ) : ℝ)) := by
    apply (le_div_iff₀ hy).2
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hres
  have hlower : (1 : ℝ) / (200 * b) ≤ dyadicPrimeMass b := by
    calc
      (1 : ℝ) / (200 * b) ≤
          1 / (100 * Real.log (((2 ^ (b + 1) : ℕ) : ℝ))) := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      _ ≤ ((Erdos285.reservoirPrimes
          (((2 ^ (b + 1) : ℕ) : ℝ))).card : ℝ) /
            (((2 ^ (b + 1) : ℕ) : ℝ)) := hlowerRaw
      _ ≤ dyadicPrimeMass b := reservoir_card_div_le_dyadicPrimeMass b
  have hlambda : (b : ℝ) / 2 ≤
      Erdos888.lambda (((2 ^ b : ℕ) : ℝ)) := by
    rw [Erdos888.lambda_eq_one_add_log (by positivity : (((2 ^ b : ℕ) : ℝ)) ≠ 0)]
    rw [show (((2 ^ b : ℕ) : ℝ)) = (2 : ℝ) ^ b by norm_num, Real.log_pow]
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      nlinarith [Real.log_two_gt_d9]
    have hbnonneg : (0 : ℝ) ≤ b := by positivity
    nlinarith
  have hupperRaw := dyadicPrimeMass_upper_of_count hCpos.le b (hcount (2 ^ b))
  have hupper : dyadicPrimeMass b ≤ (4 * C) / b := by
    calc
      dyadicPrimeMass b ≤ C / Erdos888.lambda (((2 ^ b : ℕ) : ℝ)) := hupperRaw
      _ ≤ (4 * C) / b := by
        have hpowOne : (1 : ℝ) ≤ (((2 ^ b : ℕ) : ℝ)) := by
          exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num)))
        rw [div_le_div_iff₀ (Erdos888.lambda_pos hpowOne) hbR]
        nlinarith
  exact ⟨hlower, by simpa [C] using hupper⟩

/-- The dyadic estimates, made uniform for every bin on the scale
`[U/100,U]`.  This is the form used in the finite `K₅` sample space. -/
theorem eventually_dyadicPrimeMass_bounds_on_scale :
    ∀ᶠ U : ℕ in atTop, ∀ b : ℕ, U / 100 ≤ b → b ≤ U →
      (1 : ℝ) / (200 * U) ≤ dyadicPrimeMass b ∧
        dyadicPrimeMass b ≤
          (800 * Classical.choose
            Erdos888.exists_forall_dyadicPrimeCount_le_scale) / U := by
  have hEvent := eventually_dyadicPrimeMass_bounds
  rw [Filter.eventually_atTop] at hEvent ⊢
  obtain ⟨B, hB⟩ := hEvent
  refine ⟨max 100 (100 * B), ?_⟩
  intro U hU b hbLower hbUpper
  have hU100 : 100 ≤ U := (le_max_left _ _).trans hU
  have hUB : 100 * B ≤ U := (le_max_right _ _).trans hU
  have hB' : B ≤ U / 100 := (Nat.le_div_iff_mul_le (by norm_num)).2 (by
    simpa [Nat.mul_comm] using hUB)
  have hbB : B ≤ b := hB'.trans hbLower
  obtain ⟨hlower, hupper⟩ := hB b hbB
  have hUpos : (0 : ℝ) < U := by positivity
  have hbPosNat : 0 < b := by omega
  have hbPos : (0 : ℝ) < b := by exact_mod_cast hbPosNat
  constructor
  · calc
      (1 : ℝ) / (200 * U) ≤ 1 / (200 * b) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.mul_le_mul_left 200 hbUpper
      _ ≤ dyadicPrimeMass b := hlower
  · calc
      dyadicPrimeMass b ≤
          (4 * Classical.choose
            Erdos888.exists_forall_dyadicPrimeCount_le_scale) / b := hupper
      _ ≤ (800 * Classical.choose
            Erdos888.exists_forall_dyadicPrimeCount_le_scale) / U := by
        have hCpos : 0 < Classical.choose
            Erdos888.exists_forall_dyadicPrimeCount_le_scale :=
          (Classical.choose_spec
            Erdos888.exists_forall_dyadicPrimeCount_le_scale).1
        rw [div_le_div_iff₀ hbPos hUpos]
        have hUb : U ≤ 200 * b := by
          have hdiv : U < 100 * (U / 100 + 1) := by omega
          omega
        have hUbCast : (U : ℝ) ≤ 200 * (b : ℝ) := by exact_mod_cast hUb
        nlinarith

end

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos121/Construction.lean` -/

section
/-!
# The finite weighted `K₅` construction

An outcome consists of a controlled global assignment of small primes, a
point in the explicit five-dimensional bin lattice, and one prime in each of
the ten resulting dyadic bins.
-/

set_option autoImplicit false

noncomputable section

abbrev K5ControlledAssignment (U : ℕ) :=
  {σ : SmallAssignment (smallCutoff U) //
    smallAssignedLog σ ≤ smallLogBudget U}

def k5OutcomeTarget (U : ℕ) (σ : K5ControlledAssignment U) : Fin 5 → ℕ :=
  fun v => k5Target (σ := σ.1) U v

def k5OutcomeBins (U : ℕ) (σ : K5ControlledAssignment U)
    (t : K5Parameter U) : Fin 10 → ℕ :=
  k5SolvedBins U (k5OutcomeTarget U σ) t.1

abbrev K5LargePrime (U : ℕ) (σ : K5ControlledAssignment U)
    (t : K5Parameter U) (e : Fin 10) :=
  ↥(Erdos888.dyadicPrimes (2 ^ k5OutcomeBins U σ t e))

abbrev K5LargeChoice (U : ℕ) (σ : K5ControlledAssignment U)
    (t : K5Parameter U) := ∀ e : Fin 10, K5LargePrime U σ t e

abbrev K5Outcome (U : ℕ) :=
  Σ σ : K5ControlledAssignment U,
    Σ t : K5Parameter U, K5LargeChoice U σ t

def k5OutcomeWeight {U : ℕ} (ω : K5Outcome U) : ℝ :=
  smallAssignmentWeight ω.1.1 * ∏ e, ((ω.2.2 e : ℕ) : ℝ)⁻¹

def k5OutcomeEdge {U : ℕ} (ω : K5Outcome U) (e : Fin 10) : ℕ :=
  smallEdgeFactor ω.1.1 e * (ω.2.2 e : ℕ)

def k5OutcomeTuple {U : ℕ} (ω : K5Outcome U) : Fin 5 → ℕ :=
  k5Tuple (k5OutcomeEdge ω)

def k5Weight (U : ℕ) : FiniteWeight (K5Outcome U) := by
  classical
  exact
    { support := Finset.univ
      weight := k5OutcomeWeight
      weight_nonneg := by
        intro ω hω
        exact mul_nonneg (smallAssignmentWeight_nonneg ω.1.1)
          (Finset.prod_nonneg fun e he => inv_nonneg.mpr (by positivity)) }

lemma k5Outcome_square {U : ℕ} (ω : K5Outcome U) :
    IsSquare (∏ v, k5OutcomeTuple ω v) :=
  isSquare_prod_k5Tuple (k5OutcomeEdge ω)

lemma k5Outcome_target_bounds {U : ℕ} (hU : 1000000000 ≤ U)
    (σ : K5ControlledAssignment U) (v : Fin 5) :
    998 * U / 1000 ≤ k5OutcomeTarget U σ v ∧
      k5OutcomeTarget U σ v ≤ U :=
  k5Target_bounds hU σ.2 v

lemma k5Outcome_bin_bounds {U : ℕ} (hU : 1000000000 ≤ U)
    (σ : K5ControlledAssignment U) (t : K5Parameter U) (e : Fin 10) :
    U / 100 ≤ k5OutcomeBins U σ t e ∧
      k5OutcomeBins U σ t e ≤ U / 2 := by
  have hs := k5Outcome_target_bounds hU σ
  have hi :=
    k5SolvedBinsInt_bounds hU (fun i => (hs i).1) (fun i => (hs i).2) t.2 e
  have hn :=
    k5SolvedBinsInt_nonneg hU (fun i => (hs i).1) (fun i => (hs i).2) t.2 e
  have heq : (k5OutcomeBins U σ t e : ℤ) =
      k5SolvedBinsInt (k5OutcomeTarget U σ) (k5FreeBins U t.1) e := by
    simp [k5OutcomeBins, k5SolvedBins, Int.toNat_of_nonneg hn]
  rw [← heq] at hi
  exact_mod_cast hi

lemma k5Outcome_row_bounds {U : ℕ} (hU : 1000000000 ≤ U)
    (σ : K5ControlledAssignment U) (t : K5Parameter U) (v : Fin 5) :
    k5OutcomeTarget U σ v - 2 ≤ k5BinRow (k5OutcomeBins U σ t) v ∧
      k5BinRow (k5OutcomeBins U σ t) v ≤ k5OutcomeTarget U σ v := by
  have hs := k5Outcome_target_bounds hU σ
  simpa [k5OutcomeBins] using
    k5SolvedBins_row_bounds hU (fun i => (hs i).1) (fun i => (hs i).2) t.2 v

lemma k5Outcome_bins_cross_separated {U : ℕ} (hU : 1000000000 ≤ U)
    (σ σ' : K5ControlledAssignment U) (t t' : K5Parameter U)
    {e f : Fin 10} (hef : e ≠ f) :
    k5OutcomeBins U σ t e + 1 < k5OutcomeBins U σ' t' f ∨
      k5OutcomeBins U σ' t' f + 1 < k5OutcomeBins U σ t e := by
  have hs := k5Outcome_target_bounds hU σ
  have hs' := k5Outcome_target_bounds hU σ'
  exact k5SolvedBinsInt_cross_separated hU
    (fun i => (hs i).1) (fun i => (hs i).2)
    (fun i => (hs' i).1) (fun i => (hs' i).2) t.2 t'.2 hef

lemma sum_inv_k5LargePrime (U : ℕ) (σ : K5ControlledAssignment U)
    (t : K5Parameter U) (e : Fin 10) :
    (∑ p : K5LargePrime U σ t e, ((p : ℕ) : ℝ)⁻¹) =
      dyadicPrimeMass (k5OutcomeBins U σ t e) := by
  change (∑ p : ↥(Erdos888.dyadicPrimes (2 ^ k5OutcomeBins U σ t e)),
      ((p.1 : ℕ) : ℝ)⁻¹) = _
  simpa [dyadicPrimeMass] using
    (Finset.sum_attach (Erdos888.dyadicPrimes (2 ^ k5OutcomeBins U σ t e))
      (fun p : ℕ => (p : ℝ)⁻¹))

lemma sum_k5LargeChoice_weight (U : ℕ) (σ : K5ControlledAssignment U)
    (t : K5Parameter U) :
    (∑ p : K5LargeChoice U σ t, ∏ e, ((p e : ℕ) : ℝ)⁻¹) =
      ∏ e, dyadicPrimeMass (k5OutcomeBins U σ t e) := by
  calc
    (∑ p : K5LargeChoice U σ t, ∏ e, ((p e : ℕ) : ℝ)⁻¹) =
        ∏ e, ∑ p : K5LargePrime U σ t e, ((p : ℕ) : ℝ)⁻¹ := by
      exact (Fintype.prod_sum (fun e (p : K5LargePrime U σ t e) =>
        ((p : ℕ) : ℝ)⁻¹)).symm
    _ = ∏ e, dyadicPrimeMass (k5OutcomeBins U σ t e) := by
      apply Finset.prod_congr rfl
      intro e he
      exact sum_inv_k5LargePrime U σ t e

def k5LargeVertexProduct {U : ℕ} (ω : K5Outcome U) (v : Fin 5) : ℕ :=
  k5Tuple (fun e => (ω.2.2 e : ℕ)) v

lemma k5OutcomeTuple_factor {U : ℕ} (ω : K5Outcome U) (v : Fin 5) :
    k5OutcomeTuple ω v =
      k5Tuple (smallEdgeFactor ω.1.1) v * k5LargeVertexProduct ω v := by
  fin_cases v <;> simp [k5OutcomeTuple, k5OutcomeEdge,
    k5LargeVertexProduct, k5Tuple] <;> ring

lemma pow_k5BinRow (b : Fin 10 → ℕ) (v : Fin 5) :
    2 ^ k5BinRow b v = k5Tuple (fun e => 2 ^ b e) v := by
  fin_cases v <;> simp [k5BinRow, k5Tuple, pow_add]

lemma pow_k5BinRow_add_four (b : Fin 10 → ℕ) (v : Fin 5) :
    2 ^ (k5BinRow b v + 4) = k5Tuple (fun e => 2 ^ (b e + 1)) v := by
  fin_cases v <;> simp [k5BinRow, k5Tuple, pow_add] <;> ring

private lemma mul_four_lt {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℕ}
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (h₀ : a₀ < b₀) (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) (h₃ : a₃ < b₃) :
    a₀ * a₁ * a₂ * a₃ < b₀ * b₁ * b₂ * b₃ := by
  have hb₀ : 0 < b₀ := ha₀.trans h₀
  have hb₁ : 0 < b₁ := ha₁.trans h₁
  have hb₂ : 0 < b₂ := ha₂.trans h₂
  calc
    a₀ * a₁ * a₂ * a₃ < b₀ * a₁ * a₂ * a₃ := by gcongr
    _ < b₀ * b₁ * a₂ * a₃ := by gcongr
    _ < b₀ * b₁ * b₂ * a₃ := by gcongr
    _ < b₀ * b₁ * b₂ * b₃ := by gcongr

private lemma mul_four_le {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℕ}
    (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃) :
    a₀ * a₁ * a₂ * a₃ ≤ b₀ * b₁ * b₂ * b₃ := by
  gcongr

lemma k5LargeVertexProduct_lower {U : ℕ} (ω : K5Outcome U) (v : Fin 5) :
    2 ^ k5BinRow (k5OutcomeBins U ω.1 ω.2.1) v <
      k5LargeVertexProduct ω v := by
  rw [pow_k5BinRow]
  fin_cases v <;>
    simp only [k5Tuple, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.tail_cons, Fin.isValue, k5LargeVertexProduct] <;>
    apply mul_four_lt <;>
    first | positivity |
      exact (Erdos888.mem_dyadicPrimes.mp (ω.2.2 _).property).2.1

lemma k5LargeVertexProduct_upper {U : ℕ} (ω : K5Outcome U) (v : Fin 5) :
    k5LargeVertexProduct ω v ≤
      2 ^ (k5BinRow (k5OutcomeBins U ω.1 ω.2.1) v + 4) := by
  rw [pow_k5BinRow_add_four]
  fin_cases v <;>
    simp only [k5Tuple, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.tail_cons, Fin.isValue, k5LargeVertexProduct] <;>
    apply mul_four_le <;>
    simpa [pow_succ, Nat.mul_comm] using
      (Erdos888.mem_dyadicPrimes.mp (ω.2.2 _).property).2.2

/-- Every coordinate lies in its prescribed vertex-dependent dyadic window. -/
theorem k5OutcomeTuple_window {U : ℕ} (hU : 1000000000 ≤ U)
    (ω : K5Outcome U) (v : Fin 5) :
    2 ^ (U - (100 * v.val + 8)) < k5OutcomeTuple ω v ∧
      k5OutcomeTuple ω v < 2 ^ (U - (100 * v.val + 1)) := by
  let d := k5Tuple (smallEdgeFactor ω.1.1) v
  let l := Nat.log 2 d
  let s := k5OutcomeTarget U ω.1 v
  let r := k5BinRow (k5OutcomeBins U ω.1 ω.2.1) v
  let P := k5LargeVertexProduct ω v
  have hdPos : 0 < d := by
    dsimp [d]
    fin_cases v <;> simp [k5Tuple, smallEdgeFactor_pos]
  have hlog := controlled_smallFactor_log_le ω.1.2 v
  have hv : v.val ≤ 4 := by omega
  have hoff : 100 * v.val + 6 ≤ U := by omega
  have hls : l + s + (100 * v.val + 6) = U := by
    dsimp [l, d, s, k5OutcomeTarget, k5Target, k5VertexOffset]
    omega
  have hsBounds := k5Outcome_target_bounds hU ω.1 v
  have hsTwo : 2 ≤ s := by dsimp [s]; omega
  have hrBounds := k5Outcome_row_bounds hU ω.1 ω.2.1 v
  have hdLower : 2 ^ l ≤ d := by
    exact Nat.pow_log_le_self 2 hdPos.ne'
  have hdUpper : d < 2 ^ (l + 1) := by
    simpa [Nat.succ_eq_add_one] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) d
  have hPLower : 2 ^ r < P := by
    exact k5LargeVertexProduct_lower ω v
  have hPUpper : P ≤ 2 ^ (r + 4) := by
    exact k5LargeVertexProduct_upper ω v
  have hpowMonoLower : 2 ^ (s - 2) ≤ 2 ^ r := by
    exact Nat.pow_le_pow_right (by norm_num) hrBounds.1
  have hpowMonoUpper : 2 ^ (r + 4) ≤ 2 ^ (s + 4) := by
    exact Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_right hrBounds.2 4)
  have hexpLower : l + (s - 2) = U - (100 * v.val + 8) := by omega
  have hexpUpper : (l + 1) + (s + 4) = U - (100 * v.val + 1) := by omega
  rw [k5OutcomeTuple_factor]
  change 2 ^ (U - (100 * v.val + 8)) < d * P ∧
    d * P < 2 ^ (U - (100 * v.val + 1))
  constructor
  · rw [← hexpLower, pow_add]
    exact lt_of_le_of_lt
      (Nat.mul_le_mul hdLower hpowMonoLower)
      (Nat.mul_lt_mul_of_pos_left hPLower hdPos)
  · rw [← hexpUpper, pow_add]
    exact lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right hdUpper
        ((pow_pos (by norm_num : 0 < 2) r).trans hPLower))
      (Nat.mul_le_mul_left _ (hPUpper.trans hpowMonoUpper))

theorem k5OutcomeTuple_le_pow {U : ℕ} (hU : 1000000000 ≤ U)
    (ω : K5Outcome U) (v : Fin 5) : k5OutcomeTuple ω v ≤ 2 ^ U := by
  have h := (k5OutcomeTuple_window hU ω v).2
  exact h.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem k5OutcomeTuple_ge_window {U : ℕ} (hU : 1000000000 ≤ U)
    (ω : K5Outcome U) (v : Fin 5) :
    2 ^ (U - 408) < k5OutcomeTuple ω v := by
  have h := (k5OutcomeTuple_window hU ω v).1
  exact lt_of_le_of_lt
    (Nat.pow_le_pow_right (by norm_num) (by omega)) h

/-- The five magnitude windows are disjoint, so every outcome is injective. -/
theorem k5OutcomeTuple_injective {U : ℕ} (hU : 1000000000 ≤ U)
    (ω : K5Outcome U) : Function.Injective (k5OutcomeTuple ω) := by
  intro v w heq
  apply Fin.ext
  by_contra hvw
  have hvltw : v.val < w.val ∨ w.val < v.val := lt_or_gt_of_ne hvw
  rcases hvltw with hvltw | hwltv
  · have hvLower := (k5OutcomeTuple_window hU ω v).1
    have hwUpper := (k5OutcomeTuple_window hU ω w).2
    have hExp : U - (100 * w.val + 1) ≤ U - (100 * v.val + 8) := by omega
    have hPow := Nat.pow_le_pow_right (by norm_num : 0 < 2) hExp
    omega
  · have hwLower := (k5OutcomeTuple_window hU ω w).1
    have hvUpper := (k5OutcomeTuple_window hU ω v).2
    have hExp : U - (100 * v.val + 1) ≤ U - (100 * w.val + 8) := by omega
    have hPow := Nat.pow_le_pow_right (by norm_num : 0 < 2) hExp
    omega

end

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos121/MassBounds.lean` -/

section
/-! # Total-mass estimates for the `K₅` construction -/

open _root_.Filter
set_option autoImplicit false

noncomputable section

lemma card_k5Parameter (U : ℕ) :
    Fintype.card (K5Parameter U) = (U / 100000000 + 1) ^ 5 := by
  rw [Fintype.card_coe]
  simp [K5Parameter, k5ParameterBox, Fintype.card_piFinset,
    Finset.prod_const]

lemma sum_k5ControlledAssignment_weight (U : ℕ) :
    (∑ σ : K5ControlledAssignment U, smallAssignmentWeight σ.1) =
      smallControlledMass (smallCutoff U) (smallLogBudget U) := by
  rw [smallControlledMass]
  simpa using
    (Finset.sum_subtype_eq_sum_filter
      (s := (Finset.univ : Finset (SmallAssignment (smallCutoff U))))
      (fun σ => smallAssignmentWeight σ)
      (p := fun σ => smallAssignedLog σ ≤ smallLogBudget U))

lemma k5TotalMassFormula (U : ℕ) :
    (k5Weight U).mass (fun _ => True) =
      ∑ σ : K5ControlledAssignment U,
        smallAssignmentWeight σ.1 *
          ∑ t : K5Parameter U,
            ∏ e, dyadicPrimeMass (k5OutcomeBins U σ t e) := by
  classical
  rw [FiniteWeight.mass_true]
  change (∑ ω : K5Outcome U, k5OutcomeWeight ω) = _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro σ hσ
  rw [Fintype.sum_sigma]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  change (∑ p : K5LargeChoice U σ t,
      smallAssignmentWeight σ.1 * ∏ e, ((p e : ℕ) : ℝ)⁻¹) = _
  rw [← Finset.mul_sum]
  rw [sum_k5LargeChoice_weight]

lemma k5LargeMassProduct_lower {U : ℕ} (hU : 1000000000 ≤ U)
    (hprime : ∀ b : ℕ, U / 100 ≤ b → b ≤ U →
      (1 : ℝ) / (200 * U) ≤ dyadicPrimeMass b)
    (σ : K5ControlledAssignment U) (t : K5Parameter U) :
    ((1 : ℝ) / (200 * U)) ^ 10 ≤
      ∏ e, dyadicPrimeMass (k5OutcomeBins U σ t e) := by
  rw [show ((1 : ℝ) / (200 * U)) ^ 10 =
      ∏ _e : Fin 10, ((1 : ℝ) / (200 * U)) by simp]
  apply Finset.prod_le_prod
  · intro e he
    positivity
  · intro e he
    have hb := k5Outcome_bin_bounds hU σ t e
    exact hprime _ hb.1 (hb.2.trans (Nat.div_le_self U 2))

/-- A fully explicit lower bound for the good mass. -/
theorem eventually_k5TotalMass_lower :
    ∀ᶠ U : ℕ in atTop,
      (smallEuler 10 (smallCutoff U) / 2) *
          ((U / 100000000 + 1 : ℕ) : ℝ) ^ 5 *
          ((1 : ℝ) / (200 * U)) ^ 10 ≤
        (k5Weight U).mass (fun _ => True) := by
  filter_upwards [eventually_smallControlledMass_ge_half,
    eventually_dyadicPrimeMass_bounds_on_scale,
    eventually_ge_atTop 1000000000] with U hsmall hprime hU
  rw [k5TotalMassFormula]
  let q : ℝ := ((1 : ℝ) / (200 * U)) ^ 10
  have hq : 0 ≤ q := by positivity
  calc
    (smallEuler 10 (smallCutoff U) / 2) *
          ((U / 100000000 + 1 : ℕ) : ℝ) ^ 5 * q ≤
        smallControlledMass (smallCutoff U) (smallLogBudget U) *
          ((U / 100000000 + 1 : ℕ) : ℝ) ^ 5 * q := by
      gcongr
    _ = (∑ σ : K5ControlledAssignment U, smallAssignmentWeight σ.1) *
          (Fintype.card (K5Parameter U) : ℝ) * q := by
      rw [sum_k5ControlledAssignment_weight, card_k5Parameter]
      norm_cast
    _ ≤ ∑ σ : K5ControlledAssignment U,
        smallAssignmentWeight σ.1 *
          ∑ t : K5Parameter U,
            ∏ e, dyadicPrimeMass (k5OutcomeBins U σ t e) := by
      rw [mul_assoc]
      rw [show (Fintype.card (K5Parameter U) : ℝ) * q =
          ∑ _t : K5Parameter U, q by simp]
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro σ hσ
      rw [Finset.mul_sum]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro t ht
      exact mul_le_mul_of_nonneg_left
        (k5LargeMassProduct_lower hU (fun b hb hbu => (hprime b hb hbu).1) σ t)
        (smallAssignmentWeight_nonneg σ.1)

end

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos121/MarginalSmall.lean` -/

section
/-!
# The small-prime cancellation in a marginal

After one output coordinate is fixed, a small prime dividing that output has
to be assigned to one of the four incident edges.  Multiplication by the
small vertex factor cancels its `1/q` weight.  Every other small prime has
only the six nonincident edge labels available.  The resulting Euler product
is bounded by `smallEuler 6`.
-/

set_option autoImplicit false

noncomputable section

def smallLabelIncident (v : Fin 5) (a : Fin 11) : Prop :=
  (![a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4,
      a = 1 ∨ a = 5 ∨ a = 6 ∨ a = 7,
      a = 2 ∨ a = 5 ∨ a = 8 ∨ a = 9,
      a = 3 ∨ a = 6 ∨ a = 8 ∨ a = 10,
      a = 4 ∨ a = 7 ∨ a = 9 ∨ a = 10] : Fin 5 → Prop) v

instance (v : Fin 5) (a : Fin 11) : Decidable (smallLabelIncident v a) :=
  Classical.propDecidable _

lemma prime_dvd_smallEdgeFactor_iff {Y : ℕ} (σ : SmallAssignment Y)
    (q : SmallPrime Y) (e : Fin 10) :
    (q : ℕ) ∣ smallEdgeFactor σ e ↔ σ q = e.succ := by
  have hqPrime := (Erdos469.mem_primesThrough.mp q.property).1
  rw [smallEdgeFactor, hqPrime.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨r, hr, hdiv⟩
    split at hdiv
    · rename_i ha
      have hrPrime := (Erdos469.mem_primesThrough.mp r.property).1
      rcases (Nat.dvd_prime hrPrime).mp hdiv with hqOne | hqr
      · exact (hqPrime.ne_one hqOne).elim
      · have hsub : q = r := Subtype.ext hqr
        simpa [hsub] using ha
    · have hqOne : (q : ℕ) = 1 := Nat.dvd_one.mp (by simpa using hdiv)
      exact (hqPrime.ne_one hqOne).elim
  · intro hlabel
    refine ⟨q, Finset.mem_univ _, ?_⟩
    simp [hlabel]

lemma prime_dvd_smallVertexFactor_iff {Y : ℕ} (σ : SmallAssignment Y)
    (q : SmallPrime Y) (v : Fin 5) :
    (q : ℕ) ∣ k5Tuple (smallEdgeFactor σ) v ↔
      smallLabelIncident v (σ q) := by
  have hqPrime := (Erdos469.mem_primesThrough.mp q.property).1
  fin_cases v <;>
    simp [k5Tuple, smallLabelIncident,
      hqPrime.dvd_mul, prime_dvd_smallEdgeFactor_iff] <;> tauto

lemma smallVertexFactor_eq_prod {Y : ℕ} (σ : SmallAssignment Y)
    (v : Fin 5) :
    k5Tuple (smallEdgeFactor σ) v =
      ∏ q : SmallPrime Y,
        if smallLabelIncident v (σ q) then (q : ℕ) else 1 := by
  fin_cases v <;>
    simp [k5Tuple, smallEdgeFactor] <;>
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib] <;>
    apply Finset.prod_congr rfl
  all_goals
    intro q hq
    generalize ha : σ q = a
    fin_cases a <;> simp [smallLabelIncident, ha]

def smallMarginalLocalWeight {Y : ℕ} (v : Fin 5) (q : SmallPrime Y)
    (a : Fin 11) : ℝ :=
  smallLocalWeight q a *
    (if smallLabelIncident v a then (q : ℕ) else 1)

lemma smallAssignment_mul_vertexFactor {Y : ℕ} (σ : SmallAssignment Y)
    (v : Fin 5) :
    smallAssignmentWeight σ * (k5Tuple (smallEdgeFactor σ) v : ℝ) =
      ∏ q, smallMarginalLocalWeight v q (σ q) := by
  rw [smallAssignmentWeight, smallVertexFactor_eq_prod, Nat.cast_prod,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  simp [smallMarginalLocalWeight]

lemma sum_smallMarginalLocalWeight_restricted_le {Y : ℕ} (v : Fin 5)
    (q : SmallPrime Y) (n : ℕ) :
    (∑ a : Fin 11,
      if (smallLabelIncident v a ↔ (q : ℕ) ∣ n) then
        smallMarginalLocalWeight v q a else 0) ≤
      1 + (6 : ℝ) / (4 * (q : ℕ)) := by
  have hq0 : ((q : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Erdos469.mem_primesThrough.mp q.property).1.ne_zero
  have hqpos : (0 : ℝ) < (q : ℕ) := by
    exact_mod_cast (Erdos469.mem_primesThrough.mp q.property).1.pos
  by_cases hqn : (q : ℕ) ∣ n
  · fin_cases v <;>
      simp [hqn, smallMarginalLocalWeight, smallLocalWeight,
        smallLabelIncident, Fin.sum_univ_succ, hq0] <;>
      ring_nf
    all_goals
      rw [mul_inv_cancel₀ hq0]
      exact le_add_of_nonneg_right
        (mul_nonneg (inv_nonneg.mpr hqpos.le) (by norm_num))
  · fin_cases v <;>
      simp [hqn, smallMarginalLocalWeight, smallLocalWeight,
        smallLabelIncident, Fin.sum_univ_succ, hq0] <;>
      ring_nf <;> rfl

def SmallIncidentCondition {Y : ℕ} (v : Fin 5) (n : ℕ)
    (σ : SmallAssignment Y) : Prop :=
  ∀ q : SmallPrime Y,
    smallLabelIncident v (σ q) ↔ (q : ℕ) ∣ n

instance {Y : ℕ} (v : Fin 5) (n : ℕ) (σ : SmallAssignment Y) :
    Decidable (SmallIncidentCondition v n σ) := Classical.propDecidable _

/-- Exact finite Euler-product cancellation for the small part of one fixed
marginal. -/
theorem sum_small_marginal_le (Y n : ℕ) (v : Fin 5) :
    (∑ σ : SmallAssignment Y,
      if SmallIncidentCondition v n σ then
        smallAssignmentWeight σ * (k5Tuple (smallEdgeFactor σ) v : ℝ)
      else 0) ≤ smallEuler 6 Y := by
  calc
    _ = ∑ σ : SmallAssignment Y,
        ∏ q, if (smallLabelIncident v (σ q) ↔ (q : ℕ) ∣ n) then
          smallMarginalLocalWeight v q (σ q) else 0 := by
      apply Finset.sum_congr rfl
      intro σ hσ
      by_cases hcond : SmallIncidentCondition v n σ
      · rw [if_pos hcond]
        rw [smallAssignment_mul_vertexFactor]
        apply Finset.prod_congr rfl
        intro q hq
        rw [if_pos (hcond q)]
      · rw [if_neg hcond]
        obtain ⟨q, hq⟩ := Classical.not_forall.mp hcond
        have hzero :
            (if (smallLabelIncident v (σ q) ↔ (q : ℕ) ∣ n) then
              smallMarginalLocalWeight v q (σ q) else 0) = 0 :=
          if_neg hq
        exact (Finset.prod_eq_zero (Finset.mem_univ q) hzero).symm
    _ = ∏ q : SmallPrime Y,
        ∑ a : Fin 11,
          if (smallLabelIncident v a ↔ (q : ℕ) ∣ n) then
            smallMarginalLocalWeight v q a else 0 := by
      exact (Fintype.prod_sum fun (q : SmallPrime Y) (a : Fin 11) =>
        if (smallLabelIncident v a ↔ (q : ℕ) ∣ n) then
          smallMarginalLocalWeight v q a else 0).symm
    _ ≤ ∏ q : SmallPrime Y, (1 + (6 : ℝ) / (4 * (q : ℕ))) := by
      apply Finset.prod_le_prod
      · intro q hq
        apply Finset.sum_nonneg
        intro a ha
        split
        · exact mul_nonneg (smallLocalWeight_nonneg q a) (by positivity)
        · norm_num
      · intro q hq
        exact sum_smallMarginalLocalWeight_restricted_le v q n
    _ = smallEuler 6 Y := by
      rw [smallEuler]
      exact Finset.prod_attach (Erdos469.primesThrough Y)
        (fun p : ℕ => 1 + (6 : ℝ) / (4 * p))

end

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos121/MarginalLarge.lean` -/

section
/-!
# The large-prime part of a marginal

The dyadic bins attached to different edges are disjoint.  Consequently the
four primes incident to a fixed vertex are determined by their product.  The
other six prime choices retain their full reciprocal mass.
-/

set_option autoImplicit false

noncomputable section

def k5IncidentLargeProduct {U : ℕ} {σ : K5ControlledAssignment U}
    {t : K5Parameter U} (v : Fin 5) (p : K5LargeChoice U σ t) : ℕ :=
  ∏ e, if k5Incident v e then (p e : ℕ) else 1

lemma k5IncidentLargeProduct_eq {U : ℕ} {σ : K5ControlledAssignment U}
    {t : K5Parameter U} (v : Fin 5) (p : K5LargeChoice U σ t) :
    k5IncidentLargeProduct v p = k5Tuple (fun e => (p e : ℕ)) v := by
  fin_cases v <;>
    simp [k5IncidentLargeProduct, k5Incident, k5EdgeEnds, k5Tuple,
      Fin.prod_univ_succ] <;> ring

lemma k5LargePrime_prime {U : ℕ} {σ : K5ControlledAssignment U}
    {t : K5Parameter U} {e : Fin 10} (p : K5LargePrime U σ t e) :
    Nat.Prime (p : ℕ) :=
  (Erdos888.mem_dyadicPrimes.mp p.property).1

lemma k5LargePrime_edge_eq {U : ℕ} (hU : 1000000000 ≤ U)
    {σ σ' : K5ControlledAssignment U} {t t' : K5Parameter U}
    {e f : Fin 10} (p : K5LargePrime U σ t e)
    (q : K5LargePrime U σ' t' f) (hpq : (p : ℕ) = (q : ℕ)) : e = f := by
  by_contra hef
  rcases k5Outcome_bins_cross_separated hU σ σ' t t' hef with h | h
  · have hpUpper := (Erdos888.mem_dyadicPrimes.mp p.property).2.2
    have hqLower := (Erdos888.mem_dyadicPrimes.mp q.property).2.1
    have hpow := Nat.pow_lt_pow_right (by norm_num : 1 < 2) h
    omega
  · have hqUpper := (Erdos888.mem_dyadicPrimes.mp q.property).2.2
    have hpLower := (Erdos888.mem_dyadicPrimes.mp p.property).2.1
    have hpow := Nat.pow_lt_pow_right (by norm_num : 1 < 2) h
    omega

/-- Prime factorization in the separated bins assigns every incident prime to
its unique edge. -/
lemma k5IncidentChoice_eq {U : ℕ} (hU : 1000000000 ≤ U)
    {σ : K5ControlledAssignment U} {t t' : K5Parameter U}
    (v : Fin 5) (p : K5LargeChoice U σ t) (p' : K5LargeChoice U σ t')
    (hprod : k5IncidentLargeProduct v p =
      k5IncidentLargeProduct v p') :
    ∀ e, k5Incident v e → (p e : ℕ) = (p' e : ℕ) := by
  intro e he
  have hprime := k5LargePrime_prime (p e)
  have hdvdLeft : (p e : ℕ) ∣ k5IncidentLargeProduct v p := by
    rw [k5IncidentLargeProduct]
    simpa [he] using
      (Finset.dvd_prod_of_mem (f := fun f : Fin 10 =>
        if k5Incident v f then (p f : ℕ) else 1) (Finset.mem_univ e))
  have hdvdRight : (p e : ℕ) ∣ k5IncidentLargeProduct v p' := by
    rwa [← hprod]
  rw [k5IncidentLargeProduct, hprime.prime.dvd_finsetProd_iff] at hdvdRight
  obtain ⟨f, _hf, hdiv⟩ := hdvdRight
  by_cases hfinc : k5Incident v f
  · simp [hfinc] at hdiv
    have hpfPrime := k5LargePrime_prime (p' f)
    have heq : (p e : ℕ) = (p' f : ℕ) := by
      rcases (Nat.dvd_prime hpfPrime).mp hdiv with hone | heq
      · exact (hprime.ne_one hone).elim
      · exact heq
    have hef : e = f := k5LargePrime_edge_eq hU (p e) (p' f) heq
    subst f
    exact heq
  · simp [hfinc] at hdiv
    exact (hprime.ne_one hdiv).elim

lemma k5IncidentBins_eq {U : ℕ} (hU : 1000000000 ≤ U)
    {σ : K5ControlledAssignment U} {t t' : K5Parameter U}
    (v : Fin 5) (p : K5LargeChoice U σ t) (p' : K5LargeChoice U σ t')
    (hprod : k5IncidentLargeProduct v p =
      k5IncidentLargeProduct v p') :
    ∀ e, k5Incident v e →
      k5OutcomeBins U σ t e = k5OutcomeBins U σ t' e := by
  intro e he
  have hpEq := k5IncidentChoice_eq hU v p p' hprod e he
  let q : ℕ := (p e : ℕ)
  have hp := (Erdos888.mem_dyadicPrimes.mp (p e).property).2
  have hp' := (Erdos888.mem_dyadicPrimes.mp (p' e).property).2
  by_contra hb
  rcases lt_or_gt_of_ne hb with hb | hb
  · have hsucc : k5OutcomeBins U σ t e + 1 ≤
        k5OutcomeBins U σ t' e := by omega
    have hpow := Nat.pow_le_pow_right (by norm_num : 0 < 2) hsucc
    omega
  · have hsucc : k5OutcomeBins U σ t' e + 1 ≤
        k5OutcomeBins U σ t e := by omega
    have hpow := Nat.pow_le_pow_right (by norm_num : 0 < 2) hsucc
    omega

lemma smallPrime_lt_k5LargePrime {U : ℕ} (hU : 1000000000 ≤ U)
    {σ : K5ControlledAssignment U} {t : K5Parameter U} {e : Fin 10}
    (q : SmallPrime (smallCutoff U)) (p : K5LargePrime U σ t e) :
    (q : ℕ) < (p : ℕ) := by
  have hq := (Erdos469.mem_primesThrough.mp q.property).2
  have hb := (k5Outcome_bin_bounds hU σ t e).1
  have hexp : U / 1000000 ≤ k5OutcomeBins U σ t e := by omega
  have hpow := Nat.pow_le_pow_right (by norm_num : 0 < 2) hexp
  have hp := (Erdos888.mem_dyadicPrimes.mp p.property).2.1
  exact hq.trans_lt (by simpa [smallCutoff] using hpow.trans_lt hp)

lemma smallPrime_not_dvd_k5LargePrime {U : ℕ}
    (hU : 1000000000 ≤ U) {σ : K5ControlledAssignment U}
    {t : K5Parameter U} {e : Fin 10} (q : SmallPrime (smallCutoff U))
    (p : K5LargePrime U σ t e) : ¬ (q : ℕ) ∣ (p : ℕ) := by
  intro hdiv
  rcases (Nat.dvd_prime (k5LargePrime_prime p)).mp hdiv with hone | heq
  · exact (Erdos469.mem_primesThrough.mp q.property).1.ne_one hone
  · exact (Nat.ne_of_lt (smallPrime_lt_k5LargePrime hU q p)) heq

lemma smallPrime_not_dvd_k5LargeVertexProduct {U : ℕ}
    (hU : 1000000000 ≤ U) {σ : K5ControlledAssignment U}
    {t : K5Parameter U} (q : SmallPrime (smallCutoff U))
    (p : K5LargeChoice U σ t) (v : Fin 5) :
    ¬ (q : ℕ) ∣ k5Tuple (fun e => (p e : ℕ)) v := by
  have hprime := (Erdos469.mem_primesThrough.mp q.property).1
  have hall : ∀ e, ¬ (q : ℕ) ∣ (p e : ℕ) := fun e =>
    smallPrime_not_dvd_k5LargePrime hU q (p e)
  fin_cases v <;> simp [k5Tuple, hprime.dvd_mul, hall]

/-- Equality of one output forces exactly the local divisibility condition
used in the small Euler-product cancellation. -/
lemma smallIncidentCondition_of_output_eq {U n : ℕ}
    (hU : 1000000000 ≤ U) (ω : K5Outcome U) (v : Fin 5)
    (hout : k5OutcomeTuple ω v = n) :
    SmallIncidentCondition v n ω.1.1 := by
  intro q
  rw [← prime_dvd_smallVertexFactor_iff]
  have hprime := (Erdos469.mem_primesThrough.mp q.property).1
  constructor
  · intro hd
    rw [← hout, k5OutcomeTuple_factor]
    exact dvd_mul_of_dvd_left hd _
  · intro hn
    rw [← hout, k5OutcomeTuple_factor] at hn
    rcases hprime.dvd_mul.mp hn with hd | hlarge
    · exact hd
    · exact (smallPrime_not_dvd_k5LargeVertexProduct hU q ω.2.2 v hlarge).elim

abbrev K5OutputParameterFiber (U n : ℕ) (σ : K5ControlledAssignment U)
    (v : Fin 5) :=
  {t : K5Parameter U // ∃ p : K5LargeChoice U σ t,
    k5Tuple (smallEdgeFactor σ.1) v *
      k5Tuple (fun e => (p e : ℕ)) v = n}

/-- Once one output is fixed, the possible lattice parameters form a
rank-three fibre and hence have only two free box coordinates (and one parity
bit). -/
lemma card_k5OutputParameterFiber_le {U n : ℕ}
    (hU : 1000000000 ≤ U) (σ : K5ControlledAssignment U) (v : Fin 5)
    (t₀ : K5Parameter U) (p₀ : K5LargeChoice U σ t₀)
    (hout₀ : k5Tuple (smallEdgeFactor σ.1) v *
      k5Tuple (fun e => (p₀ e : ℕ)) v = n) :
    Fintype.card (K5OutputParameterFiber U n σ v) ≤
      2 * (U / 100000000 + 1) ^ 2 := by
  let f : K5OutputParameterFiber U n σ v →
      K5IncidentFiber U (k5OutcomeTarget U σ) v t₀ := fun t =>
    ⟨t.1, by
      obtain ⟨p, hp⟩ := t.2
      intro e he
      apply k5IncidentBins_eq hU v p p₀
      · rw [k5IncidentLargeProduct_eq, k5IncidentLargeProduct_eq]
        have hdpos : 0 < k5Tuple (smallEdgeFactor σ.1) v := by
          fin_cases v <;> simp [k5Tuple, smallEdgeFactor_pos]
        exact Nat.eq_of_mul_eq_mul_left hdpos (hp.trans hout₀.symm)
      · exact he⟩
  have hinj : Function.Injective f := by
    intro t t' heq
    apply Subtype.ext
    simpa [f] using congrArg
      (fun z : K5IncidentFiber U (k5OutcomeTarget U σ) v t₀ => z.1) heq
  have hcard := Fintype.card_le_of_injective f hinj
  exact hcard.trans (card_k5IncidentFiber_le hU
    (fun i => (k5Outcome_target_bounds hU σ i).1)
    (fun i => (k5Outcome_target_bounds hU σ i).2) v t₀)

abbrev K5IncidentPrimeChoice (U : ℕ) (σ : K5ControlledAssignment U)
    (t : K5Parameter U) (v : Fin 5) :=
  ∀ e : {e : Fin 10 // k5Incident v e}, K5LargePrime U σ t e.1

abbrev K5NonincidentPrimeChoice (U : ℕ) (σ : K5ControlledAssignment U)
    (t : K5Parameter U) (v : Fin 5) :=
  ∀ e : {e : Fin 10 // ¬ k5Incident v e}, K5LargePrime U σ t e.1

def k5IncidentChoiceProduct {U : ℕ} {σ : K5ControlledAssignment U}
    {t : K5Parameter U} {v : Fin 5}
    (a : K5IncidentPrimeChoice U σ t v) : ℕ := ∏ e, (a e : ℕ)

def k5IncidentChoiceWeight {U : ℕ} {σ : K5ControlledAssignment U}
    {t : K5Parameter U} {v : Fin 5}
    (a : K5IncidentPrimeChoice U σ t v) : ℝ :=
  ∏ e, ((a e : ℕ) : ℝ)⁻¹

def k5NonincidentChoiceWeight {U : ℕ} {σ : K5ControlledAssignment U}
    {t : K5Parameter U} {v : Fin 5}
    (b : K5NonincidentPrimeChoice U σ t v) : ℝ :=
  ∏ e, ((b e : ℕ) : ℝ)⁻¹

lemma k5NonincidentChoiceWeight_nonneg {U : ℕ}
    {σ : K5ControlledAssignment U} {t : K5Parameter U} {v : Fin 5}
    (b : K5NonincidentPrimeChoice U σ t v) :
    0 ≤ k5NonincidentChoiceWeight b := by
  apply Finset.prod_nonneg
  intro e he
  positivity

lemma k5IncidentChoiceProduct_injective {U : ℕ}
    (hU : 1000000000 ≤ U) {σ : K5ControlledAssignment U}
    {t : K5Parameter U} (v : Fin 5) :
    Function.Injective
      (k5IncidentChoiceProduct : K5IncidentPrimeChoice U σ t v → ℕ) := by
  intro a b hab
  funext e
  apply Subtype.ext
  have hprime := k5LargePrime_prime (a e)
  have hdvd : (a e : ℕ) ∣ k5IncidentChoiceProduct b := by
    rw [← hab, k5IncidentChoiceProduct]
    exact Finset.dvd_prod_of_mem (fun f => (a f : ℕ)) (Finset.mem_univ e)
  rw [k5IncidentChoiceProduct, hprime.prime.dvd_finsetProd_iff] at hdvd
  obtain ⟨f, _hf, hdiv⟩ := hdvd
  have hbfPrime := k5LargePrime_prime (b f)
  rcases (Nat.dvd_prime hbfPrime).mp hdiv with hone | heq
  · exact (hprime.ne_one hone).elim
  · have hef : e.1 = f.1 := k5LargePrime_edge_eq hU (a e) (b f) heq
    have hef' : e = f := Subtype.ext hef
    subst f
    exact heq

lemma k5IncidentChoiceWeight_eq_inv {U : ℕ}
    {σ : K5ControlledAssignment U} {t : K5Parameter U} {v : Fin 5}
    (a : K5IncidentPrimeChoice U σ t v) :
    k5IncidentChoiceWeight a = ((k5IncidentChoiceProduct a : ℕ) : ℝ)⁻¹ := by
  rw [k5IncidentChoiceWeight, k5IncidentChoiceProduct, Nat.cast_prod]
  exact Finset.prod_inv_distrib (fun e => ((a e : ℕ) : ℝ))

lemma card_k5Nonincident (v : Fin 5) :
    Fintype.card {e : Fin 10 // ¬ k5Incident v e} = 6 := by
  fin_cases v <;> decide

lemma k5IncidentProduct_of_split {U : ℕ} {σ : K5ControlledAssignment U}
    {t : K5Parameter U} (v : Fin 5) (p : K5LargeChoice U σ t) :
    k5IncidentChoiceProduct
        ((Equiv.piEquivPiSubtypeProd (k5Incident v)
          (fun e => K5LargePrime U σ t e)) p).1 =
      k5IncidentLargeProduct v p := by
  rw [k5IncidentChoiceProduct, k5IncidentLargeProduct]
  simpa only [Equiv.piEquivPiSubtypeProd_apply, Finset.subtype_univ,
      Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.mem_univ, true_and] using
    (Finset.prod_subtype_eq_prod_filter
      (s := (Finset.univ : Finset (Fin 10)))
      (f := fun e => (p e : ℕ)) (p := k5Incident v))

lemma k5LargeChoiceWeight_split {U : ℕ} {σ : K5ControlledAssignment U}
    {t : K5Parameter U} (v : Fin 5) (p : K5LargeChoice U σ t) :
    (∏ e, ((p e : ℕ) : ℝ)⁻¹) =
      k5IncidentChoiceWeight
          ((Equiv.piEquivPiSubtypeProd (k5Incident v)
            (fun e => K5LargePrime U σ t e)) p).1 *
        k5NonincidentChoiceWeight
          ((Equiv.piEquivPiSubtypeProd (k5Incident v)
            (fun e => K5LargePrime U σ t e)) p).2 := by
  symm
  exact Fintype.prod_subtype_mul_prod_subtype (k5Incident v)
    (fun e => (((p e : ℕ) : ℝ)⁻¹))

lemma sum_k5NonincidentChoiceWeight (U : ℕ) (σ : K5ControlledAssignment U)
    (t : K5Parameter U) (v : Fin 5) :
    (∑ b : K5NonincidentPrimeChoice U σ t v,
      k5NonincidentChoiceWeight b) =
      ∏ e : {e : Fin 10 // ¬ k5Incident v e},
        dyadicPrimeMass (k5OutcomeBins U σ t e.1) := by
  simp only [k5NonincidentChoiceWeight]
  calc
    (∑ b : K5NonincidentPrimeChoice U σ t v,
      ∏ e, ((b e : ℕ) : ℝ)⁻¹) =
        ∏ e : {e : Fin 10 // ¬ k5Incident v e},
          ∑ p : K5LargePrime U σ t e.1, ((p : ℕ) : ℝ)⁻¹ := by
      symm
      let s : ∀ e : {e : Fin 10 // ¬ k5Incident v e},
          Finset (K5LargePrime U σ t e.1) := fun _ => Finset.univ
      have hs : Fintype.piFinset s =
          (Finset.univ : Finset (K5NonincidentPrimeChoice U σ t v)) := by
        ext b
        simp [s, Fintype.mem_piFinset]
      have h := Finset.prod_univ_sum s (fun e
        (p : K5LargePrime U σ t e.1) => ((p : ℕ) : ℝ)⁻¹)
      rw [hs] at h
      simpa [s] using h
    _ = _ := by
      apply Finset.prod_congr rfl
      intro e he
      exact sum_inv_k5LargePrime U σ t e.1

lemma sum_k5NonincidentChoiceWeight_le {U : ℕ}
    (hU : 1000000000 ≤ U)
    (hprime : ∀ b : ℕ, U / 100 ≤ b → b ≤ U →
      dyadicPrimeMass b ≤
        (800 * Classical.choose
          Erdos888.exists_forall_dyadicPrimeCount_le_scale) / U)
    (σ : K5ControlledAssignment U) (t : K5Parameter U) (v : Fin 5) :
    (∑ b : K5NonincidentPrimeChoice U σ t v,
      k5NonincidentChoiceWeight b) ≤
      ((800 * Classical.choose
        Erdos888.exists_forall_dyadicPrimeCount_le_scale) / U) ^ 6 := by
  rw [sum_k5NonincidentChoiceWeight]
  let M : ℝ := (800 * Classical.choose
    Erdos888.exists_forall_dyadicPrimeCount_le_scale) / U
  calc
    (∏ e : {e : Fin 10 // ¬ k5Incident v e},
        dyadicPrimeMass (k5OutcomeBins U σ t e.1)) ≤
        ∏ _e : {e : Fin 10 // ¬ k5Incident v e}, M := by
      apply Finset.prod_le_prod
      · intro e he
        exact dyadicPrimeMass_nonneg _
      · intro e he
        have hb := k5Outcome_bin_bounds hU σ t e.1
        exact hprime _ hb.1 (hb.2.trans (Nat.div_le_self U 2))
    _ = M ^ 6 := by
      rw [Finset.prod_const, Finset.card_univ, card_k5Nonincident]

lemma k5IncidentChoiceWeight_of_output {U n : ℕ}
    {σ : K5ControlledAssignment U} {t : K5Parameter U} {v : Fin 5}
    (a : K5IncidentPrimeChoice U σ t v)
    (hout : k5Tuple (smallEdgeFactor σ.1) v *
      k5IncidentChoiceProduct a = n) :
    k5IncidentChoiceWeight a =
      (k5Tuple (smallEdgeFactor σ.1) v : ℝ) / n := by
  have hdpos : 0 < k5Tuple (smallEdgeFactor σ.1) v := by
    fin_cases v <;> simp [k5Tuple, smallEdgeFactor_pos]
  have hppos : 0 < k5IncidentChoiceProduct a := by
    apply Finset.prod_pos
    intro e he
    exact (k5LargePrime_prime (a e)).pos
  have hnpos : 0 < n := by
    rw [← hout]
    exact Nat.mul_pos hdpos hppos
  rw [k5IncidentChoiceWeight_eq_inv]
  have houtR : (k5Tuple (smallEdgeFactor σ.1) v : ℝ) *
      (k5IncidentChoiceProduct a : ℝ) = n := by exact_mod_cast hout
  apply (eq_div_iff (by positivity : (n : ℝ) ≠ 0)).2
  rw [← houtR]
  field_simp

/-- For one lattice point, fixing one output spends the four incident prime
choices; only the six nonincident reciprocal-prime masses remain. -/
lemma sum_k5LargeChoice_output_eq_le {U n : ℕ}
    (hU : 1000000000 ≤ U)
    (hprime : ∀ b : ℕ, U / 100 ≤ b → b ≤ U →
      dyadicPrimeMass b ≤
        (800 * Classical.choose
          Erdos888.exists_forall_dyadicPrimeCount_le_scale) / U)
    (σ : K5ControlledAssignment U) (t : K5Parameter U) (v : Fin 5) :
    (∑ p : K5LargeChoice U σ t,
      if k5Tuple (smallEdgeFactor σ.1) v *
          k5Tuple (fun e => (p e : ℕ)) v = n then
        ∏ e, ((p e : ℕ) : ℝ)⁻¹ else 0) ≤
      (k5Tuple (smallEdgeFactor σ.1) v : ℝ) / n *
        ((800 * Classical.choose
          Erdos888.exists_forall_dyadicPrimeCount_le_scale) / U) ^ 6 := by
  let E := Equiv.piEquivPiSubtypeProd (k5Incident v)
    (fun e => K5LargePrime U σ t e)
  let d := k5Tuple (smallEdgeFactor σ.1) v
  let M : ℝ := (800 * Classical.choose
    Erdos888.exists_forall_dyadicPrimeCount_le_scale) / U
  let I : Type := K5IncidentPrimeChoice U σ t v
  let J : Type := K5NonincidentPrimeChoice U σ t v
  have hrewrite :
      (∑ p : K5LargeChoice U σ t,
        if d * k5Tuple (fun e => (p e : ℕ)) v = n then
          ∏ e, ((p e : ℕ) : ℝ)⁻¹ else 0) =
        ∑ z : I × J,
          if d * k5IncidentChoiceProduct z.1 = n then
            k5IncidentChoiceWeight z.1 *
              k5NonincidentChoiceWeight z.2 else 0 := by
    apply Fintype.sum_equiv E
    intro p
    have hprod : k5IncidentChoiceProduct (E p).1 =
        k5Tuple (fun e => (p e : ℕ)) v := by
      exact (k5IncidentProduct_of_split v p).trans
        (k5IncidentLargeProduct_eq v p)
    rw [← hprod, k5LargeChoiceWeight_split v p]
  rw [show k5Tuple (smallEdgeFactor σ.1) v = d from rfl]
  rw [hrewrite]
  have hfactor :
      (∑ z : I × J,
        if d * k5IncidentChoiceProduct z.1 = n then
          k5IncidentChoiceWeight z.1 *
            k5NonincidentChoiceWeight z.2 else 0) =
      (∑ a : I, if d * k5IncidentChoiceProduct a = n then
          k5IncidentChoiceWeight a else 0) *
        ∑ b : J, k5NonincidentChoiceWeight b := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    by_cases h : d * k5IncidentChoiceProduct a = n
    · simp [h, Finset.mul_sum]
    · simp [h]
  rw [hfactor]
  have hdpos : 0 < d := by
    dsimp [d]
    fin_cases v <;> simp [k5Tuple, smallEdgeFactor_pos]
  have hinj : Function.Injective
      (fun a : I => d * k5IncidentChoiceProduct a) := by
    intro a b hab
    apply k5IncidentChoiceProduct_injective hU v
    exact Nat.eq_of_mul_eq_mul_left hdpos hab
  have hincident :
      (∑ a : I, if d * k5IncidentChoiceProduct a = n then
          k5IncidentChoiceWeight a else 0) ≤ (d : ℝ) / n := by
    by_cases hex : ∃ a : I, d * k5IncidentChoiceProduct a = n
    · obtain ⟨a₀, ha₀⟩ := hex
      have hiff : ∀ a : I,
          d * k5IncidentChoiceProduct a = n ↔ a = a₀ := by
        intro a
        constructor
        · intro ha
          exact hinj (ha.trans ha₀.symm)
        · rintro rfl
          exact ha₀
      simp_rw [hiff]
      simpa [k5IncidentChoiceWeight_of_output a₀ ha₀, d]
    · have hnone : ∀ a : I, d * k5IncidentChoiceProduct a ≠ n := by
        simpa only [not_exists] using hex
      simp [hnone]
      positivity
  have hnon := sum_k5NonincidentChoiceWeight_le hU hprime σ t v
  exact mul_le_mul hincident hnon
    (Finset.sum_nonneg fun b hb => k5NonincidentChoiceWeight_nonneg b)
    (div_nonneg (by positivity) (by positivity))

/-- Summing over the lattice parameters costs only the rank-three fibre
cardinality, rather than all five free parameters. -/
lemma sum_k5ParameterLargeChoice_output_eq_le {U n : ℕ}
    (hU : 1000000000 ≤ U)
    (hprime : ∀ b : ℕ, U / 100 ≤ b → b ≤ U →
      dyadicPrimeMass b ≤
        (800 * Classical.choose
          Erdos888.exists_forall_dyadicPrimeCount_le_scale) / U)
    (σ : K5ControlledAssignment U) (v : Fin 5) :
    (∑ t : K5Parameter U, ∑ p : K5LargeChoice U σ t,
      if k5Tuple (smallEdgeFactor σ.1) v *
          k5Tuple (fun e => (p e : ℕ)) v = n then
        ∏ e, ((p e : ℕ) : ℝ)⁻¹ else 0) ≤
      (2 * (U / 100000000 + 1) ^ 2 : ℕ) *
        ((k5Tuple (smallEdgeFactor σ.1) v : ℝ) / n *
          ((800 * Classical.choose
            Erdos888.exists_forall_dyadicPrimeCount_le_scale) / U) ^ 6) := by
  let P : K5Parameter U → Prop := fun t =>
    ∃ p : K5LargeChoice U σ t,
      k5Tuple (smallEdgeFactor σ.1) v *
        k5Tuple (fun e => (p e : ℕ)) v = n
  let B : ℝ := (k5Tuple (smallEdgeFactor σ.1) v : ℝ) / n *
    ((800 * Classical.choose
      Erdos888.exists_forall_dyadicPrimeCount_le_scale) / U) ^ 6
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  by_cases hex : ∃ t, P t
  · obtain ⟨t₀, p₀, hp₀⟩ := hex
    have hpoint : ∀ t : K5Parameter U,
        (∑ p : K5LargeChoice U σ t,
          if k5Tuple (smallEdgeFactor σ.1) v *
              k5Tuple (fun e => (p e : ℕ)) v = n then
            ∏ e, ((p e : ℕ) : ℝ)⁻¹ else 0) ≤
          if P t then B else 0 := by
      intro t
      by_cases ht : P t
      · rw [if_pos ht]
        exact sum_k5LargeChoice_output_eq_le hU hprime σ t v
      · rw [if_neg ht]
        have hnone : ∀ p : K5LargeChoice U σ t,
            k5Tuple (smallEdgeFactor σ.1) v *
              k5Tuple (fun e => (p e : ℕ)) v ≠ n := by
          simpa only [P, not_exists] using ht
        simp [hnone]
    calc
      (∑ t : K5Parameter U, ∑ p : K5LargeChoice U σ t,
          if k5Tuple (smallEdgeFactor σ.1) v *
              k5Tuple (fun e => (p e : ℕ)) v = n then
            ∏ e, ((p e : ℕ) : ℝ)⁻¹ else 0) ≤
          ∑ t : K5Parameter U, if P t then B else 0 := by
        exact Finset.sum_le_sum fun t ht => hpoint t
      _ = (Fintype.card (K5OutputParameterFiber U n σ v) : ℝ) * B := by
        rw [← Finset.sum_filter]
        simp [P, K5OutputParameterFiber, nsmul_eq_mul,
          Fintype.card_subtype]
      _ ≤ (2 * (U / 100000000 + 1) ^ 2 : ℕ) * B := by
        apply mul_le_mul_of_nonneg_right _ hB
        exact_mod_cast card_k5OutputParameterFiber_le hU σ v t₀ p₀ hp₀
  · have hnone : ∀ t : K5Parameter U, ∀ p : K5LargeChoice U σ t,
        k5Tuple (smallEdgeFactor σ.1) v *
          k5Tuple (fun e => (p e : ℕ)) v ≠ n := by
      simpa only [P, not_exists] using hex
    simp only [hnone, if_false, Finset.sum_const_zero]
    exact mul_nonneg (by positivity) hB

lemma k5MarginalFormula (U n : ℕ) (v : Fin 5) :
    (k5Weight U).mass (fun ω => k5OutcomeTuple ω v = n) =
      ∑ σ : K5ControlledAssignment U,
        smallAssignmentWeight σ.1 *
          ∑ t : K5Parameter U, ∑ p : K5LargeChoice U σ t,
            if k5Tuple (smallEdgeFactor σ.1) v *
                k5Tuple (fun e => (p e : ℕ)) v = n then
              ∏ e, ((p e : ℕ) : ℝ)⁻¹ else 0 := by
  classical
  rw [FiniteWeight.mass]
  simp only [k5Weight]
  rw [Finset.sum_filter]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro σ hσ
  rw [Fintype.sum_sigma, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [k5OutcomeTuple_factor]
  simp only [k5OutcomeWeight, k5LargeVertexProduct]
  by_cases h : k5Tuple (smallEdgeFactor σ.1) v *
      k5Tuple (fun e => (p e : ℕ)) v = n <;> simp [h]

/-- Complete one-coordinate marginal estimate before the elementary
asymptotic simplification. -/
theorem k5Marginal_le {U n : ℕ} (hn : 0 < n)
    (hU : 1000000000 ≤ U)
    (hprime : ∀ b : ℕ, U / 100 ≤ b → b ≤ U →
      dyadicPrimeMass b ≤
        (800 * Classical.choose
          Erdos888.exists_forall_dyadicPrimeCount_le_scale) / U)
    (v : Fin 5) :
    (k5Weight U).mass (fun ω => k5OutcomeTuple ω v = n) ≤
      ((2 * (U / 100000000 + 1) ^ 2 : ℕ) : ℝ) *
        ((800 * Classical.choose
          Erdos888.exists_forall_dyadicPrimeCount_le_scale) / U) ^ 6 /
        n * smallEuler 6 (smallCutoff U) := by
  rw [k5MarginalFormula]
  let C : ℝ := ((2 * (U / 100000000 + 1) ^ 2 : ℕ) : ℝ) *
    ((800 * Classical.choose
      Erdos888.exists_forall_dyadicPrimeCount_le_scale) / U) ^ 6 / n
  have hC : 0 ≤ C := by dsimp [C]; positivity
  calc
    (∑ σ : K5ControlledAssignment U,
        smallAssignmentWeight σ.1 *
          ∑ t : K5Parameter U, ∑ p : K5LargeChoice U σ t,
            if k5Tuple (smallEdgeFactor σ.1) v *
                k5Tuple (fun e => (p e : ℕ)) v = n then
              ∏ e, ((p e : ℕ) : ℝ)⁻¹ else 0) ≤
        ∑ σ : K5ControlledAssignment U,
          if SmallIncidentCondition v n σ.1 then
            C * (smallAssignmentWeight σ.1 *
              (k5Tuple (smallEdgeFactor σ.1) v : ℝ)) else 0 := by
      apply Finset.sum_le_sum
      intro σ hσ
      by_cases hcond : SmallIncidentCondition v n σ.1
      · rw [if_pos hcond]
        have hbound := sum_k5ParameterLargeChoice_output_eq_le
          (n := n) hU hprime σ v
        apply (mul_le_mul_of_nonneg_left hbound
          (smallAssignmentWeight_nonneg σ.1)).trans_eq
        dsimp [C]
        field_simp
      · rw [if_neg hcond]
        have hnone : ∀ t : K5Parameter U,
            ∀ p : K5LargeChoice U σ t,
            k5Tuple (smallEdgeFactor σ.1) v *
              k5Tuple (fun e => (p e : ℕ)) v ≠ n := by
          intro t p hout
          apply hcond
          let ω : K5Outcome U := ⟨σ, t, p⟩
          apply smallIncidentCondition_of_output_eq hU ω v
          rw [k5OutcomeTuple_factor]
          change k5Tuple (smallEdgeFactor σ.1) v *
            k5Tuple (fun e => (p e : ℕ)) v = n
          exact hout
        simp [hnone, smallAssignmentWeight_nonneg]
    _ = C * ∑ σ : K5ControlledAssignment U,
          if SmallIncidentCondition v n σ.1 then
            smallAssignmentWeight σ.1 *
              (k5Tuple (smallEdgeFactor σ.1) v : ℝ) else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ hσ
      by_cases hcond : SmallIncidentCondition v n σ.1 <;> simp [hcond]
    _ ≤ C * smallEuler 6 (smallCutoff U) := by
      apply mul_le_mul_of_nonneg_left _ hC
      have hsmall := sum_small_marginal_le (smallCutoff U) n v
      let f : SmallAssignment (smallCutoff U) → ℝ := fun σ =>
        if SmallIncidentCondition v n σ then
          smallAssignmentWeight σ *
            (k5Tuple (smallEdgeFactor σ) v : ℝ) else 0
      calc
        (∑ σ : K5ControlledAssignment U,
            if SmallIncidentCondition v n σ.1 then
              smallAssignmentWeight σ.1 *
                (k5Tuple (smallEdgeFactor σ.1) v : ℝ) else 0) =
            ∑ σ : SmallAssignment (smallCutoff U) with
              smallAssignedLog σ ≤ smallLogBudget U, f σ := by
          simpa [f, K5ControlledAssignment] using
            (Finset.sum_subtype_eq_sum_filter
              (s := (Finset.univ : Finset
                (SmallAssignment (smallCutoff U))))
              f (p := fun σ =>
                smallAssignedLog σ ≤ smallLogBudget U))
        _ ≤ ∑ σ : SmallAssignment (smallCutoff U), f σ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _)
          intro σ hσ hnot
          dsimp [f]
          split
          · exact mul_nonneg (smallAssignmentWeight_nonneg σ) (by positivity)
          · norm_num
        _ ≤ smallEuler 6 (smallCutoff U) := by
          simpa [f] using hsmall
    _ = _ := rfl

end

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos121/Asymptotic.lean` -/

section
/-! # Elementary comparison of the total and marginal masses -/

open _root_.Filter
set_option autoImplicit false

noncomputable section

def k5PrimeConstant : ℝ :=
  Classical.choose Erdos888.exists_forall_dyadicPrimeCount_le_scale

def k5EulerRatioConstant : ℝ :=
  Real.exp (5 * Erdos469.naturalSquareSeries) *
    Erdos469.naturalLinearMertensUpper

def k5MarginalConstant : ℝ :=
  4 * k5EulerRatioConstant * (800 * k5PrimeConstant) ^ 6 *
    200 ^ 10 * 4000000 * 100000000 ^ 3

lemma k5PrimeConstant_pos : 0 < k5PrimeConstant :=
  (Classical.choose_spec
    Erdos888.exists_forall_dyadicPrimeCount_le_scale).1

lemma k5EulerRatioConstant_pos : 0 < k5EulerRatioConstant := by
  apply mul_pos (Real.exp_pos _)
  exact Erdos469.naturalLinearMertensUpper_pos

lemma k5MarginalConstant_pos : 0 < k5MarginalConstant := by
  dsimp [k5MarginalConstant]
  have hE := k5EulerRatioConstant_pos
  have hA := k5PrimeConstant_pos
  positivity

lemma log_smallCutoff (U : ℕ) :
    Real.log (smallCutoff U : ℝ) =
      ((U / 1000000 : ℕ) : ℝ) * Real.log 2 := by
  rw [smallCutoff]
  convert Real.log_pow (2 : ℝ) (U / 1000000) using 1 <;> norm_num

lemma log_smallCutoff_lower {U : ℕ} (hU : 4000000 ≤ U) :
    (U : ℝ) ≤ 4000000 * Real.log (smallCutoff U : ℝ) := by
  have hq : 2 ≤ U / 1000000 := by omega
  have hUq : U ≤ 2000000 * (U / 1000000) := by omega
  have hUqR : (U : ℝ) ≤
      2000000 * ((U / 1000000 : ℕ) : ℝ) := by
    exact_mod_cast hUq
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    nlinarith [Real.log_two_gt_d9]
  rw [log_smallCutoff]
  have hqR : (0 : ℝ) ≤ (U / 1000000 : ℕ) := by positivity
  nlinarith

lemma scale_le_parameter (U : ℕ) :
    U ≤ 100000000 * (U / 100000000 + 1) := by omega

private lemma real_coefficient_comparison
    {u r L n E A : ℝ}
    (hu : 0 < u) (hr : 0 < r) (hL : 0 < L) (hn : 0 < n)
    (hE : 0 ≤ E) (hA : 0 ≤ A)
    (hur : u ≤ 100000000 * r) (huL : u ≤ 4000000 * L) :
    2 * r ^ 2 * (800 * A / u) ^ 6 / n * (E / L) ≤
      (4 * E * (800 * A) ^ 6 * 200 ^ 10 * 4000000 *
          100000000 ^ 3) / n *
        ((1 / 2 : ℝ) * r ^ 5 * (1 / (200 * u)) ^ 10) := by
  have hu3 : u ^ 3 ≤ (100000000 * r) ^ 3 := by
    gcongr
  have hu4 : u ^ 4 ≤
      (4000000 * 100000000 ^ 3) * (L * r ^ 3) := by
    calc
      u ^ 4 = u * u ^ 3 := by ring
      _ ≤ (4000000 * L) * (100000000 * r) ^ 3 := by
        exact mul_le_mul huL hu3 (by positivity) (by positivity)
      _ = (4000000 * 100000000 ^ 3) * (L * r ^ 3) := by ring
  have hratio : u ^ 4 / (L * r ^ 3) ≤
      4000000 * 100000000 ^ 3 := by
    apply (div_le_iff₀ (mul_pos hL (pow_pos hr 3))).2
    nlinarith
  have hid :
      2 * r ^ 2 * (800 * A / u) ^ 6 / n * (E / L) =
        (4 * E * (800 * A) ^ 6 * 200 ^ 10 / n) *
          (u ^ 4 / (L * r ^ 3)) *
          ((1 / 2 : ℝ) * r ^ 5 * (1 / (200 * u)) ^ 10) := by
    field_simp
    ring
  rw [hid]
  have hfac : 0 ≤ 4 * E * (800 * A) ^ 6 * 200 ^ 10 / n := by
    positivity
  have hbase : 0 ≤ (1 / 2 : ℝ) * r ^ 5 * (1 / (200 * u)) ^ 10 := by
    positivity
  calc
    (4 * E * (800 * A) ^ 6 * 200 ^ 10 / n) *
          (u ^ 4 / (L * r ^ 3)) *
          ((1 / 2 : ℝ) * r ^ 5 * (1 / (200 * u)) ^ 10) ≤
        (4 * E * (800 * A) ^ 6 * 200 ^ 10 / n) *
          (4000000 * 100000000 ^ 3) *
          ((1 / 2 : ℝ) * r ^ 5 * (1 / (200 * u)) ^ 10) := by
      gcongr
    _ = _ := by ring

/-- Each point mass is bounded by a fixed multiple of `1/n` times the total
mass.  This is the quantitative form used by the union bound. -/
theorem eventually_k5Marginal_le_total :
    ∀ᶠ U : ℕ in atTop, ∀ n : ℕ, 0 < n → ∀ v : Fin 5,
      (k5Weight U).mass (fun ω => k5OutcomeTuple ω v = n) ≤
        k5MarginalConstant / n * (k5Weight U).mass (fun _ => True) := by
  filter_upwards [eventually_dyadicPrimeMass_bounds_on_scale,
    eventually_k5TotalMass_lower, eventually_ge_atTop 1000000000]
      with U hprime htotal hU
  intro n hn v
  have hU4 : 4000000 ≤ U := by omega
  have hY : 2 ≤ smallCutoff U := by
    rw [smallCutoff]
    exact Nat.one_lt_two_pow (by omega)
  have hlogPos : 0 < Real.log (smallCutoff U : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < smallCutoff U by omega)
  have hmarg := k5Marginal_le hn hU (fun b hb hbU => (hprime b hb hbU).2) v
  have heuler := smallEuler_six_le_ten_div_log hY
  have hpre :
      (k5Weight U).mass (fun ω => k5OutcomeTuple ω v = n) ≤
        ((2 * (U / 100000000 + 1) ^ 2 : ℕ) : ℝ) *
          ((800 * k5PrimeConstant) / U) ^ 6 / n *
          ((k5EulerRatioConstant / Real.log (smallCutoff U : ℝ)) *
            smallEuler 10 (smallCutoff U)) := by
    apply hmarg.trans
    apply mul_le_mul_of_nonneg_left heuler
    positivity
  have hcoeff := real_coefficient_comparison
    (u := (U : ℝ))
    (r := ((U / 100000000 + 1 : ℕ) : ℝ))
    (L := Real.log (smallCutoff U : ℝ)) (n := (n : ℝ))
    (E := k5EulerRatioConstant) (A := k5PrimeConstant)
    (by positivity) (by positivity) hlogPos (by positivity)
    k5EulerRatioConstant_pos.le k5PrimeConstant_pos.le
    (by exact_mod_cast scale_le_parameter U)
    (log_smallCutoff_lower hU4)
  have hcoeff' :
      ((2 * (U / 100000000 + 1) ^ 2 : ℕ) : ℝ) *
          ((800 * k5PrimeConstant) / U) ^ 6 / n *
          (k5EulerRatioConstant / Real.log (smallCutoff U : ℝ)) ≤
        k5MarginalConstant / n *
          ((1 / 2 : ℝ) *
            ((U / 100000000 + 1 : ℕ) : ℝ) ^ 5 *
            ((1 : ℝ) / (200 * U)) ^ 10) := by
    simpa [k5MarginalConstant, mul_assoc] using hcoeff
  calc
    (k5Weight U).mass (fun ω => k5OutcomeTuple ω v = n) ≤
        (((2 * (U / 100000000 + 1) ^ 2 : ℕ) : ℝ) *
          ((800 * k5PrimeConstant) / U) ^ 6 / n *
          (k5EulerRatioConstant / Real.log (smallCutoff U : ℝ))) *
            smallEuler 10 (smallCutoff U) := by
      simpa [mul_assoc] using hpre
    _ ≤ (k5MarginalConstant / n *
          ((1 / 2 : ℝ) *
            ((U / 100000000 + 1 : ℕ) : ℝ) ^ 5 *
            ((1 : ℝ) / (200 * U)) ^ 10)) *
          smallEuler 10 (smallCutoff U) := by
      exact mul_le_mul_of_nonneg_right hcoeff'
        (smallEuler_pos 10 (smallCutoff U)).le
    _ = k5MarginalConstant / n *
          ((smallEuler 10 (smallCutoff U) / 2) *
            ((U / 100000000 + 1 : ℕ) : ℝ) ^ 5 *
            ((1 : ℝ) / (200 * U)) ^ 10) := by ring
    _ ≤ k5MarginalConstant / n *
        (k5Weight U).mass (fun _ => True) := by
      exact mul_le_mul_of_nonneg_left htotal
        (div_nonneg k5MarginalConstant_pos.le (by positivity))

end

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos121/DenseFive.lean` -/

section
/-! # The fixed density gap for five elements -/

open _root_.Filter
set_option autoImplicit false

noncomputable section

def k5DensityConstant : ℝ :=
  1 / (10 * (k5MarginalConstant * (2 ^ 409 : ℝ)))

lemma k5DensityConstant_pos : 0 < k5DensityConstant := by
  dsimp [k5DensityConstant]
  positivity [k5MarginalConstant_pos]

lemma tendsto_natLog_two : Tendsto (Nat.log 2) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  refine ⟨2 ^ B, ?_⟩
  intro N hN
  have hN0 : N ≠ 0 := by
    have hp : 0 < 2 ^ B := pow_pos (by norm_num) _
    omega
  exact (Nat.le_log_iff_pow_le (by norm_num) hN0).2 hN

lemma mass_not_mem_le_sum_eq {Ω : Type*} (W : FiniteWeight Ω)
    (x : Ω → ℕ) (A V : Finset ℕ)
    (hrange : ∀ ω ∈ W.support, x ω ∈ V) :
    W.mass (fun ω => x ω ∉ A) ≤
      ∑ n ∈ V \ A, W.mass (fun ω => x ω = n) := by
  calc
    W.mass (fun ω => x ω ∉ A) ≤
        W.mass (fun ω => ∃ n ∈ V \ A, x ω = n) := by
      apply FiniteWeight.mass_mono
      intro ω hω hout
      exact ⟨x ω, Finset.mem_sdiff.mpr ⟨hrange ω hω, hout⟩, rfl⟩
    _ ≤ ∑ n ∈ V \ A, W.mass (fun ω => x ω = n) := by
      exact FiniteWeight.mass_biUnion_le W (V \ A)
        (fun n ω => x ω = n)

lemma k5_window_relative_to_N {N : ℕ} (hN : 0 < N)
    (hlog : 1000000000 ≤ Nat.log 2 N) (ω : K5Outcome (Nat.log 2 N))
    (v : Fin 5) :
    k5OutcomeTuple ω v ∈ Finset.Icc 1 N ∧
      N < 2 ^ 409 * k5OutcomeTuple ω v := by
  let U := Nat.log 2 N
  have hupper := k5OutcomeTuple_le_pow hlog ω v
  have hpowN := Nat.pow_log_le_self 2 hN.ne'
  have hlower := k5OutcomeTuple_ge_window hlog ω v
  have hNnext := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
  have hpowEq : 2 ^ (U + 1) = 2 ^ 409 * 2 ^ (U - 408) := by
    have hexp : U + 1 = 409 + (U - 408) := by
      dsimp [U]
      omega
    rw [hexp, pow_add]
  have hrelative : N < 2 ^ 409 * k5OutcomeTuple ω v := by
    rw [show (Nat.log 2 N).succ = U + 1 by simp [U]] at hNnext
    rw [hpowEq] at hNnext
    exact hNnext.trans
      ((Nat.mul_lt_mul_left (pow_pos (by norm_num : 0 < 2) 409)).2 hlower)
  exact ⟨Finset.mem_Icc.mpr ⟨by omega, hupper.trans hpowN⟩,
    hrelative⟩

/-- Tao's weighted construction gives a fixed positive density gap in the
five-element case. -/
theorem denseSquareTupleBound_five :
    DenseSquareTupleBound 5 k5DensityConstant := by
  have hmargN := tendsto_natLog_two.eventually
    eventually_k5Marginal_le_total
  have hlogN := tendsto_natLog_two.eventually (eventually_ge_atTop 1000000000)
  have htotalN := tendsto_natLog_two.eventually eventually_k5TotalMass_lower
  filter_upwards [hmargN, hlogN, htotalN, eventually_gt_atTop 0]
      with N hmarg hlog htotal hN
  intro A hA hlarge
  let U := Nat.log 2 N
  let W := k5Weight U
  let V := Finset.Icc 1 N
  let D : ℝ := k5MarginalConstant * (2 ^ 409 : ℝ)
  have hD : 0 < D := by
    dsimp [D]
    positivity [k5MarginalConstant_pos]
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have htotalPos : 0 < W.mass (fun _ => True) := by
    apply lt_of_lt_of_le _ htotal
    apply mul_pos
    · apply mul_pos
      · exact div_pos (smallEuler_pos 10 (smallCutoff U)) (by norm_num)
      · positivity
    · positivity
  have hcomp : ((V \ A).card : ℝ) < k5DensityConstant * N := by
    have hVcard : V.card = N := by simp [V]
    have hdiff : ((V \ A).card : ℝ) = (N : ℝ) - A.card := by
      rw [Finset.cast_card_sdiff hA, hVcard]
    rw [hdiff]
    linarith
  have hratio : ((V \ A).card : ℝ) * D / N < 1 / 10 := by
    apply (div_lt_iff₀ hNreal).2
    have hm := mul_lt_mul_of_pos_right hcomp hD
    dsimp [k5DensityConstant] at hm
    calc
      ((V \ A).card : ℝ) * D <
          (1 / (10 * D) * N) * D := hm
      _ = (1 / 10 : ℝ) * N := by field_simp
  have houtside : ∀ v : Fin 5,
      W.mass (fun ω => k5OutcomeTuple ω v ∉ A) ≤
        ((V \ A).card : ℝ) * (D / N * W.mass (fun _ => True)) := by
    intro v
    calc
      W.mass (fun ω => k5OutcomeTuple ω v ∉ A) ≤
          ∑ n ∈ V \ A,
            W.mass (fun ω => k5OutcomeTuple ω v = n) := by
        apply mass_not_mem_le_sum_eq
        intro ω hω
        exact (k5_window_relative_to_N hN hlog ω v).1
      _ ≤ ∑ _n ∈ V \ A, D / N * W.mass (fun _ => True) := by
        apply Finset.sum_le_sum
        intro n hnmem
        have hnV := (Finset.mem_sdiff.mp hnmem).1
        have hnpos : 0 < n := by
          have := (Finset.mem_Icc.mp hnV).1
          omega
        by_cases hmass : W.mass (fun ω => k5OutcomeTuple ω v = n) = 0
        · rw [hmass]
          positivity
        · have hmassPos : 0 < W.mass
              (fun ω => k5OutcomeTuple ω v = n) :=
            lt_of_le_of_ne (FiniteWeight.mass_nonneg W _) (Ne.symm hmass)
          obtain ⟨ω, hω, heq⟩ :=
            FiniteWeight.exists_of_mass_pos hmassPos
          have hnrelNat : N < 2 ^ 409 * n := by
            simpa [U, heq] using
              (k5_window_relative_to_N hN hlog ω v).2
          have hnrel : (N : ℝ) ≤ (2 ^ 409 : ℝ) * n := by
            exact_mod_cast hnrelNat.le
          calc
            W.mass (fun ω => k5OutcomeTuple ω v = n) ≤
                k5MarginalConstant / n * W.mass (fun _ => True) :=
              hmarg n hnpos v
            _ ≤ D / N * W.mass (fun _ => True) := by
              apply mul_le_mul_of_nonneg_right _ htotalPos.le
              apply (div_le_div_iff₀ (by positivity : (n : ℝ) > 0) hNreal).2
              dsimp [D]
              calc
                k5MarginalConstant * (N : ℝ) ≤
                    k5MarginalConstant * ((2 ^ 409 : ℝ) * n) :=
                  mul_le_mul_of_nonneg_left hnrel k5MarginalConstant_pos.le
                _ = k5MarginalConstant * (2 ^ 409 : ℝ) * n := by ring
      _ = ((V \ A).card : ℝ) *
          (D / N * W.mass (fun _ => True)) := by
        simp [nsmul_eq_mul]
  have hfailure :
      W.mass (fun ω => ¬ Function.Injective (k5OutcomeTuple ω)) +
          ∑ v : Fin 5,
            W.mass (fun ω => True ∧ k5OutcomeTuple ω v ∉ A) <
        W.mass (fun _ => True) := by
    have hcollision : W.mass
        (fun ω => ¬ Function.Injective (k5OutcomeTuple ω)) = 0 := by
      rw [← FiniteWeight.mass_false W]
      apply FiniteWeight.mass_congr
      intro ω hω
      simp [k5OutcomeTuple_injective hlog ω]
    rw [hcollision, zero_add]
    have hsum : (∑ v : Fin 5,
        W.mass (fun ω => True ∧ k5OutcomeTuple ω v ∉ A)) ≤
        ∑ _v : Fin 5,
          ((V \ A).card : ℝ) *
            (D / N * W.mass (fun _ => True)) := by
      apply Finset.sum_le_sum
      intro v hv
      simpa using houtside v
    have hsum' : (∑ v : Fin 5,
        W.mass (fun ω => True ∧ k5OutcomeTuple ω v ∉ A)) ≤
        5 * (((V \ A).card : ℝ) * D / N *
          W.mass (fun _ => True)) := by
      apply hsum.trans_eq
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Nat.cast_ofNat, nsmul_eq_mul]
      ring
    have hm := mul_lt_mul_of_pos_right hratio htotalPos
    have hstrict : 5 * (((V \ A).card : ℝ) * D / N *
        W.mass (fun _ => True)) < W.mass (fun _ => True) := by
      nlinarith
    exact hsum'.trans_lt hstrict
  exact exists_squareProduct_of_weightedTuple W k5OutcomeTuple
    (fun _ => True) (fun ω hω hgood => k5Outcome_square ω) A hfailure

end

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos121/Padding.lean` -/

section
/-! # Padding a square-product tuple by the pair `m, 4m` -/

open _root_.Filter
set_option autoImplicit false

noncomputable section

abbrev PairCandidate (N : ℕ) := ↥(Finset.Icc 1 (N / 4))

lemma card_pairCandidate (N : ℕ) :
    Fintype.card (PairCandidate N) = N / 4 := by
  rw [Fintype.card_coe]
  simp

lemma exists_mul_four_pair_of_small_complement {N : ℕ} (hN : 64 ≤ N)
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N)
    (hcomp : (((Finset.Icc 1 N \ A).card : ℕ) : ℝ) <
      (1 / 64 : ℝ) * N) :
    ∃ m : ℕ, m ∈ A ∧ 4 * m ∈ A ∧ m ≠ 4 * m := by
  classical
  let V := Finset.Icc 1 N
  let C := V \ A
  by_contra hnone
  have hfail : ∀ m : PairCandidate N,
      m.1 ∉ A ∨ 4 * m.1 ∉ A := by
    intro m
    by_contra h
    push Not at h
    exact hnone ⟨m.1, h.1, h.2, by
      have hm := (Finset.mem_Icc.mp m.2).1
      omega⟩
  let f : PairCandidate N → (↥C × Bool) := fun m =>
    if hm : m.1 ∈ A then
      (⟨4 * m.1, Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by
          have hm1 := (Finset.mem_Icc.mp m.2).1
          omega, by
          have hm4 := (Finset.mem_Icc.mp m.2).2
          omega⟩, (hfail m).resolve_left (by simpa using hm)⟩⟩, true)
    else
      (⟨m.1, Finset.mem_sdiff.mpr ⟨by
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp m.2).1,
            (Finset.mem_Icc.mp m.2).2.trans (Nat.div_le_self N 4)⟩,
          hm⟩⟩, false)
  have hinj : Function.Injective f := by
    intro m m' heq
    by_cases hm : m.1 ∈ A <;> by_cases hm' : m'.1 ∈ A
    · have hv := congrArg (fun z => z.1.1) heq
      simp only [f, dif_pos hm, dif_pos hm'] at hv
      apply Subtype.ext
      change 4 * m.1 = 4 * m'.1 at hv
      omega
    · have hb := congrArg Prod.snd heq
      simp [f, hm, hm'] at hb
    · have hb := congrArg Prod.snd heq
      simp [f, hm, hm'] at hb
    · have hv := congrArg (fun z => z.1.1) heq
      simp only [f, dif_neg hm, dif_neg hm'] at hv
      apply Subtype.ext
      exact hv
  have hcard := Fintype.card_le_of_injective f hinj
  have hcardBound : N / 4 ≤ 2 * C.card := by
    simpa [card_pairCandidate, Fintype.card_prod, C, Nat.mul_comm] using hcard
  have hcompNat : 64 * C.card < N := by
    have hcomp' : (C.card : ℝ) < (1 / 64 : ℝ) * N := by
      simpa [C, V] using hcomp
    exact_mod_cast (show (64 : ℝ) * C.card < N by nlinarith)
  omega

/-- Any fixed positive density gap for `k` propagates to `k+2`. -/
theorem denseSquareTupleBound_add_two {k : ℕ} {c : ℝ} (hc : 0 < c)
    (h : DenseSquareTupleBound k c) :
    ∃ c' : ℝ, 0 < c' ∧ DenseSquareTupleBound (k + 2) c' := by
  let c' : ℝ := min (c / 2) (1 / 64)
  have hc' : 0 < c' := lt_min (div_pos hc (by norm_num)) (by norm_num)
  obtain ⟨M : ℕ, hM⟩ := exists_nat_gt (4 / c)
  refine ⟨c', hc', ?_⟩
  filter_upwards [h, eventually_ge_atTop (max 64 M)] with N hbase hN
  intro A hA hlarge
  let V := Finset.Icc 1 N
  have hVcard : V.card = N := by simp [V]
  have hcomp : (((V \ A).card : ℕ) : ℝ) < (1 / 64 : ℝ) * N := by
    have hdiff : ((V \ A).card : ℝ) = (N : ℝ) - A.card := by
      rw [Finset.cast_card_sdiff hA, hVcard]
    have hc'le : c' ≤ (1 / 64 : ℝ) := min_le_right _ _
    rw [hdiff]
    nlinarith
  obtain ⟨m, hmA, h4mA, hmne⟩ :=
    exists_mul_four_pair_of_small_complement
      ((le_max_left 64 M).trans hN) hA (by simpa [V] using hcomp)
  let P : Finset ℕ := {m, 4 * m}
  let A' := A \ P
  have hPcard : P.card = 2 := by simp [P, hmne]
  have hPsub : P ⊆ A := by
    intro x hx
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hmA
    · exact h4mA
  have hA'card : ((A'.card : ℕ) : ℝ) = A.card - 2 := by
    rw [show A' = A \ P from rfl, Finset.cast_card_sdiff hPsub, hPcard]
    norm_num
  have hc'le : c' ≤ c / 2 := min_le_left _ _
  have hNc : (4 : ℝ) < c * N := by
    have hMN : M ≤ N := (le_max_right 64 M).trans hN
    have hMreal : 4 / c < (M : ℝ) := hM
    have hMNreal : (M : ℝ) ≤ N := by exact_mod_cast hMN
    have hcne : c ≠ 0 := ne_of_gt hc
    apply (div_lt_iff₀ hc).mp at hMreal
    nlinarith
  have hlarge' : (1 - c) * (N : ℝ) < A'.card := by
    rw [hA'card]
    nlinarith
  have hA'sub : A' ⊆ Finset.Icc 1 N :=
    (Finset.sdiff_subset).trans hA
  obtain ⟨S, hSA', hScard, hSsq⟩ := hbase A' hA'sub hlarge'
  let T := S ∪ P
  refine ⟨T, ?_, ?_, ?_⟩
  · exact Finset.union_subset (hSA'.trans Finset.sdiff_subset) hPsub
  · have hdisj : Disjoint S P := by
      exact Finset.disjoint_left.mpr fun x hxS hxP =>
        (Finset.mem_sdiff.mp (hSA' hxS)).2 hxP
    rw [show T = S ∪ P from rfl,
      Finset.card_union_of_disjoint hdisj, hScard, hPcard]
  · have hdisj : Disjoint S P := by
      exact Finset.disjoint_left.mpr fun x hxS hxP =>
        (Finset.mem_sdiff.mp (hSA' hxS)).2 hxP
    have hPprod : P.prod id = (2 * m) ^ 2 := by
      simp [P, hmne]
      ring
    rw [HasSquareProduct, show T = S ∪ P from rfl,
      Finset.prod_union hdisj, hPprod]
    exact hSsq.mul ⟨2 * m, by simp [pow_two]⟩

end

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos121.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
This is a Lean formalization of a solution to Erdős Problem 121.
https://www.erdosproblems.com/forum/thread/121

Informal authors:
- Terence Tao

Formal authors:
- Codex
- GPT-5.6 Sol

URLs:
- https://github.com/plby/lean-proofs/blob/main/ErdosProblems/Erdos121.md
-/

/-!
# Erdős Problem 121

The exact extremal function is defined in `ErdosProblems.Erdos121.Core`.
This file records the final resolution: for every fixed `k ≥ 4`, and in
particular for `k = 5`, the extremal size has a fixed positive density gap
below `N`.
-/

open _root_.Filter

set_option autoImplicit false

noncomputable section

theorem exists_denseSquareTupleBound_of_four_step :
    ∀ j : ℕ, ∃ c : ℝ, 0 < c ∧ DenseSquareTupleBound (4 + 2 * j) c := by
  intro j
  induction j with
  | zero =>
      exact ⟨1 / 100, by norm_num, by simpa using denseSquareTupleBound_four⟩
  | succ j ih =>
      obtain ⟨c, hc, hbound⟩ := ih
      obtain ⟨c', hc', hbound'⟩ := denseSquareTupleBound_add_two hc hbound
      refine ⟨c', hc', ?_⟩
      convert hbound' using 1 <;> omega

theorem exists_denseSquareTupleBound_of_five_step :
    ∀ j : ℕ, ∃ c : ℝ, 0 < c ∧ DenseSquareTupleBound (5 + 2 * j) c := by
  intro j
  induction j with
  | zero =>
      exact ⟨k5DensityConstant, k5DensityConstant_pos,
        by simpa using denseSquareTupleBound_five⟩
  | succ j ih =>
      obtain ⟨c, hc, hbound⟩ := ih
      obtain ⟨c', hc', hbound'⟩ := denseSquareTupleBound_add_two hc hbound
      refine ⟨c', hc', ?_⟩
      convert hbound' using 1 <;> omega

theorem exists_denseSquareTupleBound (k : ℕ) (hk : 4 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ DenseSquareTupleBound k c := by
  by_cases heven : Even k
  · obtain ⟨j, rfl⟩ := heven
    have hj2 : 2 ≤ j := by omega
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj2
    simpa [two_mul, add_assoc, add_left_comm, add_comm] using
      exists_denseSquareTupleBound_of_four_step r
  · have hodd : Odd k := Nat.not_even_iff_odd.mp heven
    obtain ⟨j, rfl⟩ := hodd
    have hj2 : 2 ≤ j := by omega
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj2
    simpa [two_mul, add_assoc, add_left_comm, add_comm] using
      exists_denseSquareTupleBound_of_five_step r

/-- Tao's complete resolution: every fixed `k ≥ 4` has a positive density
gap.  Thus neither `F₅(N)` nor any `F₂ₖ₊₁(N)` with `2k+1 ≥ 5` is
asymptotic to `N`. -/
theorem erdos_121 :
    ∀ k : ℕ, 4 ≤ k → ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      (extremalSize k N : ℝ) ≤ (1 - c) * N := by
  intro k hk
  obtain ⟨c, hc, hbound⟩ := exists_denseSquareTupleBound k hk
  exact ⟨c, hc, extremal_bound_of_denseSquareTupleBound (by omega) hbound⟩

end

end

#print axioms erdos_121
-- 'Erdos121.erdos_121' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos121
