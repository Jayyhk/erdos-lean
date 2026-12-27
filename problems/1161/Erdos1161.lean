import Mathlib

namespace Erdos1161

/-
# Erdős Problem 1161

Let $f_k(n)$ count the number of elements of $S_n$ of order $k$. For which values of $k$ will
$f_k(n)$ be maximal?

Beker proved that $\max_k f_k(n) \sim (n-1)!$ and, for all large $n$, that $f_k(n)$ is maximal
exactly when $k$ is the least positive integer with $[1,\ldots,n-k] \mid k$. `erdos_1161` proves
both, and that for large $n$ any $k$ with $f_k(n) \geq (n-1)!$ satisfies $k \leq n$ and
$[1,\ldots,n-k] \mid k$.

Formalised in `plby/lean-proofs` (`src/latest/ErdosProblems/Erdos1161.lean`), with Codex and GPT-5.6
Sol as formal authors; the 24 modules forming its import closure are flattened here in dependency
order, with the upstream trust-base print lines and trailing `alias` removed. No mathematical
content is changed.

Declarations that `erdos_1161` does not depend on have been removed.
-/
/-! ### Upstream module `ErdosProblems/Erdos1161/Basic.lean` -/

/-!
# Erdős Problem 1161: finite counting and the Beker candidates

This file fixes the exact finite model used in the formalization.  We count
permutations of `Fin n` by their group-theoretic order, package the finite
maximum of those fiber cardinalities, and prove the elementary equivalence
between Beker's two parametrizations of the eventual maximizing order.
-/

/-- The number of permutations of `Fin n` having order exactly `m`. -/
noncomputable def orderCount (n m : ℕ) : ℕ :=
  Fintype.card {σ : Equiv.Perm (Fin n) // orderOf σ = m}

/-- The finite set of orders which actually occur in `Equiv.Perm (Fin n)`. -/
noncomputable def possibleOrders (n : ℕ) : Finset ℕ :=
  Finset.univ.image (fun σ : Equiv.Perm (Fin n) ↦ orderOf σ)

/-- The largest order-fiber cardinality. -/
noncomputable def maxOrderCount (n : ℕ) : ℕ :=
  (possibleOrders n).sup (orderCount n)

/-- An order is a mode when its fiber is at least as large as every other
order fiber.  Quantifying over all naturals is harmless: impossible orders
have empty fibers. -/
def IsMode (n m : ℕ) : Prop :=
  ∀ j : ℕ, orderCount n j ≤ orderCount n m

/-- The probability of a given order under the uniform distribution, written
as a real normalization of the finite count. -/
noncomputable def orderProbability (n m : ℕ) : ℝ :=
  (orderCount n m : ℝ) / (n.factorial : ℝ)

/-- The normalized largest fiber cardinality. -/
noncomputable def maxOrderProbability (n : ℕ) : ℝ :=
  (maxOrderCount n : ℝ) / (n.factorial : ℝ)

theorem orderCount_eq_card_filter (n m : ℕ) :
    orderCount n m =
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun σ ↦ orderOf σ = m)).card := by
  rw [orderCount, Fintype.card_subtype]

@[simp]
theorem mem_possibleOrders_iff {n m : ℕ} :
    m ∈ possibleOrders n ↔
      ∃ σ : Equiv.Perm (Fin n), orderOf σ = m := by
  simp [possibleOrders]

theorem possibleOrders_nonempty (n : ℕ) : (possibleOrders n).Nonempty := by
  refine ⟨orderOf (1 : Equiv.Perm (Fin n)), ?_⟩
  simp [possibleOrders]

theorem possibleOrder_pos {n m : ℕ} (hm : m ∈ possibleOrders n) : 0 < m := by
  obtain ⟨σ, rfl⟩ := mem_possibleOrders_iff.mp hm
  exact orderOf_pos σ

@[simp]
theorem orderCount_pos_iff_mem_possibleOrders {n m : ℕ} :
    0 < orderCount n m ↔ m ∈ possibleOrders n := by
  rw [orderCount, Fintype.card_pos_iff]
  constructor
  · rintro ⟨⟨σ, hσ⟩⟩
    exact mem_possibleOrders_iff.mpr ⟨σ, hσ⟩
  · rw [mem_possibleOrders_iff]
    rintro ⟨σ, hσ⟩
    exact ⟨⟨σ, hσ⟩⟩

@[simp]
theorem orderCount_eq_zero_iff_not_mem_possibleOrders {n m : ℕ} :
    orderCount n m = 0 ↔ m ∉ possibleOrders n := by
  constructor
  · intro hzero hmem
    have hpos := orderCount_pos_iff_mem_possibleOrders.mpr hmem
    omega
  · intro hnot
    exact Nat.eq_zero_of_not_pos fun hpos ↦
      hnot (orderCount_pos_iff_mem_possibleOrders.mp hpos)

theorem orderCount_le_maxOrderCount (n m : ℕ) :
    orderCount n m ≤ maxOrderCount n := by
  by_cases hm : m ∈ possibleOrders n
  · exact Finset.le_sup hm
  · rw [(orderCount_eq_zero_iff_not_mem_possibleOrders.mpr hm)]
    exact Nat.zero_le _

theorem exists_orderCount_eq_maxOrderCount (n : ℕ) :
    ∃ m ∈ possibleOrders n, orderCount n m = maxOrderCount n := by
  have h := Finset.sup_mem_of_nonempty (possibleOrders_nonempty n)
    (f := orderCount n)
  rcases h with ⟨m, hm, hvalue⟩
  exact ⟨m, hm, hvalue⟩

theorem isMode_iff_orderCount_eq_maxOrderCount {n m : ℕ} :
    IsMode n m ↔ orderCount n m = maxOrderCount n := by
  constructor
  · intro hmode
    apply Nat.le_antisymm (orderCount_le_maxOrderCount n m)
    apply Finset.sup_le
    intro j hj
    exact hmode j
  · intro hmax j
    rw [hmax]
    exact orderCount_le_maxOrderCount n j

theorem exists_isMode (n : ℕ) : ∃ m, IsMode n m := by
  obtain ⟨m, _, hm⟩ := exists_orderCount_eq_maxOrderCount n
  exact ⟨m, isMode_iff_orderCount_eq_maxOrderCount.mpr hm⟩

theorem maxOrderProbability_eq_orderProbability_of_isMode {n m : ℕ}
    (hm : IsMode n m) :
    maxOrderProbability n = orderProbability n m := by
  rw [maxOrderProbability, orderProbability,
    ← isMode_iff_orderCount_eq_maxOrderCount.mp hm]

theorem factorial_eq_mul_pred_factorial {n : ℕ} (hn : 0 < n) :
    n.factorial = n * (n - 1).factorial := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simp [Nat.factorial_succ]

/-! ## Beker's candidate and remainder parametrizations -/

/-- A positive integer satisfying Beker's least-common-multiple condition. -/
def BekerCandidate (n m : ℕ) : Prop :=
  0 < m ∧ Nat.lcmUpto (n - m) ∣ m

instance (n m : ℕ) : Decidable (BekerCandidate n m) := by
  unfold BekerCandidate
  infer_instance

/-- The admissible remainders `r < n` for which `lcm(1,…,r) ∣ n-r`. -/
def admissibleRemainders (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun r ↦ Nat.lcmUpto r ∣ n - r)

/-- The largest admissible remainder.  `Finset.sup` gives the harmless value
zero at `n = 0`; all substantive uses assume `0 < n`. -/
def largestAdmissibleRemainder (n : ℕ) : ℕ :=
  (admissibleRemainders n).sup id

theorem exists_bekerCandidate (n : ℕ) : ∃ m, BekerCandidate n m := by
  refine ⟨n + 1, ?_⟩
  simp [BekerCandidate, Nat.lcmUpto]

/-- The least positive integer satisfying Beker's condition. -/
def leastBekerCandidate (n : ℕ) : ℕ :=
  Nat.find (exists_bekerCandidate n)

theorem leastBekerCandidate_spec (n : ℕ) :
    BekerCandidate n (leastBekerCandidate n) := by
  exact Nat.find_spec (exists_bekerCandidate n)

theorem leastBekerCandidate_minimal {n m : ℕ} (hm : BekerCandidate n m) :
    leastBekerCandidate n ≤ m := by
  exact Nat.find_min' (exists_bekerCandidate n) hm

theorem isLeast_leastBekerCandidate (n : ℕ) :
    IsLeast {m : ℕ | BekerCandidate n m} (leastBekerCandidate n) := by
  exact ⟨leastBekerCandidate_spec n, fun _ hm ↦ leastBekerCandidate_minimal hm⟩

@[simp]
theorem mem_admissibleRemainders_iff {n r : ℕ} :
    r ∈ admissibleRemainders n ↔
      r < n ∧ Nat.lcmUpto r ∣ n - r := by
  simp [admissibleRemainders]

theorem zero_mem_admissibleRemainders {n : ℕ} (hn : 0 < n) :
    0 ∈ admissibleRemainders n := by
  simp [mem_admissibleRemainders_iff, hn, Nat.lcmUpto]

theorem admissibleRemainders_nonempty {n : ℕ} (hn : 0 < n) :
    (admissibleRemainders n).Nonempty :=
  ⟨0, zero_mem_admissibleRemainders hn⟩

theorem bekerCandidate_iff_sub_mem_admissibleRemainders {n m : ℕ}
    (hmn : m ≤ n) :
    BekerCandidate n m ↔ n - m ∈ admissibleRemainders n := by
  constructor
  · rintro ⟨hmpos, hdvd⟩
    rw [mem_admissibleRemainders_iff]
    refine ⟨by omega, ?_⟩
    simpa [Nat.sub_sub_self hmn] using hdvd
  · rw [mem_admissibleRemainders_iff]
    rintro ⟨hlt, hdvd⟩
    refine ⟨by omega, ?_⟩
    simpa [Nat.sub_sub_self hmn] using hdvd

theorem bekerCandidate_compl_iff_mem_admissibleRemainders {n r : ℕ}
    (hrn : r < n) :
    BekerCandidate n (n - r) ↔ r ∈ admissibleRemainders n := by
  rw [bekerCandidate_iff_sub_mem_admissibleRemainders (Nat.sub_le n r)]
  simp [Nat.sub_sub_self (Nat.le_of_lt hrn), hrn]

/-- Complementation in `n` reverses the order, carrying the least Beker
candidate to the greatest admissible remainder. -/
theorem isLeast_bekerCandidate_compl_iff_isGreatest_admissibleRemainder
    {n r : ℕ} (_hn : 0 < n) :
    IsLeast {m : ℕ | BekerCandidate n m} (n - r) ↔
      IsGreatest (↑(admissibleRemainders n) : Set ℕ) r := by
  constructor
  · intro hleast
    have hrn : r < n := by
      have hpos : 0 < n - r := hleast.1.1
      omega
    have hrmem : r ∈ admissibleRemainders n :=
      (bekerCandidate_compl_iff_mem_admissibleRemainders hrn).mp hleast.1
    refine ⟨hrmem, ?_⟩
    intro s hs
    have hsn : s < n := (mem_admissibleRemainders_iff.mp hs).1
    have hcandidate : BekerCandidate n (n - s) :=
      (bekerCandidate_compl_iff_mem_admissibleRemainders hsn).mpr hs
    have hle := hleast.2 hcandidate
    omega
  · intro hgreat
    have hrmem : r ∈ admissibleRemainders n := hgreat.1
    have hrn : r < n := (mem_admissibleRemainders_iff.mp hrmem).1
    have hcandidate : BekerCandidate n (n - r) :=
      (bekerCandidate_compl_iff_mem_admissibleRemainders hrn).mpr hrmem
    refine ⟨hcandidate, ?_⟩
    intro m hm
    by_cases hmn : m ≤ n
    · have hrem : n - m ∈ admissibleRemainders n :=
        (bekerCandidate_iff_sub_mem_admissibleRemainders hmn).mp hm
      have hle := hgreat.2 hrem
      omega
    · omega

theorem largestAdmissibleRemainder_mem {n : ℕ} (hn : 0 < n) :
    largestAdmissibleRemainder n ∈ admissibleRemainders n := by
  have h := Finset.sup_mem_of_nonempty (admissibleRemainders_nonempty hn)
    (f := id)
  rcases h with ⟨r, hr, hvalue⟩
  unfold largestAdmissibleRemainder
  rw [← hvalue]
  exact hr

theorem admissibleRemainder_le_largest {n r : ℕ}
    (hr : r ∈ admissibleRemainders n) :
    r ≤ largestAdmissibleRemainder n := by
  exact Finset.le_sup (f := id) hr

theorem largestAdmissibleRemainder_isGreatest {n : ℕ} (hn : 0 < n) :
    IsGreatest (↑(admissibleRemainders n) : Set ℕ)
      (largestAdmissibleRemainder n) := by
  exact ⟨largestAdmissibleRemainder_mem hn,
    fun _ hr ↦ admissibleRemainder_le_largest hr⟩

theorem largestAdmissibleRemainder_lt {n : ℕ} (hn : 0 < n) :
    largestAdmissibleRemainder n < n :=
  (mem_admissibleRemainders_iff.mp
    (largestAdmissibleRemainder_mem hn)).1

theorem leastBekerCandidate_eq_sub_largestAdmissibleRemainder
    {n : ℕ} (hn : 0 < n) :
    leastBekerCandidate n = n - largestAdmissibleRemainder n := by
  have hleast : IsLeast {m : ℕ | BekerCandidate n m}
      (n - largestAdmissibleRemainder n) :=
    (isLeast_bekerCandidate_compl_iff_isGreatest_admissibleRemainder hn).mpr
      (largestAdmissibleRemainder_isGreatest hn)
  exact (isLeast_leastBekerCandidate n).unique hleast

theorem isLeast_bekerCandidate_iff_eq_leastBekerCandidate {n m : ℕ} :
    IsLeast {k : ℕ | BekerCandidate n k} m ↔
      m = leastBekerCandidate n := by
  constructor
  · intro hm
    exact hm.unique (isLeast_leastBekerCandidate n)
  · rintro rfl
    exact isLeast_leastBekerCandidate n

theorem isLeast_bekerCandidate_iff_eq_sub_largestAdmissibleRemainder
    {n m : ℕ} (hn : 0 < n) :
    IsLeast {k : ℕ | BekerCandidate n k} m ↔
      m = n - largestAdmissibleRemainder n := by
  rw [isLeast_bekerCandidate_iff_eq_leastBekerCandidate,
    leastBekerCandidate_eq_sub_largestAdmissibleRemainder hn]

/-! ### Upstream module `ErdosProblems/Erdos1161/LcmBounds.lean` -/

section
open _root_.Asymptotics

/-!
# Least-common-multiple bounds for Erdős Problem 1161

This file contains the elementary arithmetic estimate which makes Beker's
admissible remainders negligible compared with the degree.  The definitions
specific to Problem 1161 are imported from `Basic` below once that file is
available; the first group of lemmas is stated in the `Nat` namespace because
it is useful independently of permutations.
-/

open _root_.Nat in
/-- Every positive integer at most `n` divides `lcmUpto n`. -/
theorem _root_.Nat.dvd_lcmUpto {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) : d ∣ lcmUpto n := by
  exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hd, hdn⟩)

open _root_.Nat in
/-- `lcmUpto` is monotone for divisibility. -/
theorem _root_.Nat.lcmUpto_mono_dvd {a b : ℕ} (hab : a ≤ b) : lcmUpto a ∣ lcmUpto b := by
  rw [lcmUpto, Finset.lcm_dvd_iff]
  intro d hd
  exact Finset.dvd_lcm (Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp hd).1, (Finset.mem_Icc.mp hd).2.trans hab⟩)

open _root_.Nat in
/-- Every fixed quadratic multiple is eventually smaller than `2 ^ r`.
This is the only exponential-versus-polynomial fact needed below. -/
theorem _root_.Nat.eventually_const_mul_mul_succ_lt_two_pow (C : ℕ) :
    ∀ᶠ r : ℕ in Filter.atTop, C * r * (r + 1) < 2 ^ r := by
  by_cases hC : C = 0
  · simp [hC]
  have hexp : (fun r : ℕ ↦ (r : ℝ) ^ 2) =o[Filter.atTop]
      (fun r : ℕ ↦ (2 : ℝ) ^ r) :=
    isLittleO_pow_const_const_pow_of_one_lt 2 (by norm_num)
  have hbound := (isLittleO_iff_nat_mul_le.mp hexp) (4 * C)
  filter_upwards [hbound, Filter.eventually_gt_atTop 0] with r hr hrpos
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (r : ℝ)),
    Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ r)] at hr
  norm_num only [Nat.cast_mul] at hr
  have hr_nat : 4 * C * r ^ 2 ≤ 2 ^ r := by
    exact_mod_cast hr
  have hCrpos : 0 < C * r := Nat.mul_pos (Nat.pos_of_ne_zero hC) hrpos
  calc
    C * r * (r + 1) ≤ 2 * C * r ^ 2 := by nlinarith
    _ < 4 * C * r ^ 2 := by nlinarith
    _ ≤ 2 ^ r := hr_nat

open _root_.Nat in
/-- The basic LCM estimate.  It is deliberately stated without reference to
the problem-specific finset, so it can also be used when admissibility has
been unpacked into its two defining hypotheses. -/
theorem _root_.Nat.two_pow_le_mul_sub_of_lcmUpto_dvd {n r : ℕ} (hrn : r < n)
    (hdvd : lcmUpto r ∣ n - r) :
    2 ^ r ≤ (r + 1) * (n - r) := by
  calc
    2 ^ r ≤ (r + 1) * lcmUpto r := Chebyshev.two_pow_le_mul_lcmUpto r
    _ ≤ (r + 1) * (n - r) := by
      gcongr
      exact le_of_dvd (Nat.sub_pos_of_lt hrn) hdvd

open _root_.Nat in
/-- Once a fixed quadratic multiple lies below `2 ^ r`, admissibility forces
the stronger linear inequality `C * r < n`. -/
theorem _root_.Nat.const_mul_lt_of_lcmUpto_dvd {C n r : ℕ} (hrn : r < n)
    (hdvd : lcmUpto r ∣ n - r)
    (hpoly : C * r * (r + 1) < 2 ^ r) :
    C * r < n := by
  by_contra hnot
  have hnle : n ≤ C * r := Nat.le_of_not_gt hnot
  have hpow := two_pow_le_mul_sub_of_lcmUpto_dvd hrn hdvd
  have hle : (r + 1) * (n - r) ≤ C * r * (r + 1) := by
    calc
      (r + 1) * (n - r) ≤ (r + 1) * n :=
        Nat.mul_le_mul_left _ (Nat.sub_le n r)
      _ ≤ (r + 1) * (C * r) := Nat.mul_le_mul_left _ hnle
      _ = C * r * (r + 1) := by ac_rfl
  exact (not_lt_of_ge (hpow.trans hle)) hpoly

open _root_.Nat in
/-- Uniform quantified form of `r = o(n)` for all pairs satisfying the
admissible-remainder conditions. -/
theorem _root_.Nat.eventually_const_mul_lt_of_lcmUpto_dvd (C : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ r : ℕ, r < n → lcmUpto r ∣ n - r → C * r < n := by
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp
    (eventually_const_mul_mul_succ_lt_two_pow C)
  refine Filter.eventually_atTop.mpr ⟨C * R + 1, ?_⟩
  intro n hn r hrn hdvd
  by_cases hRr : R ≤ r
  · exact const_mul_lt_of_lcmUpto_dvd hrn hdvd (hR r hRr)
  · have hmul : C * r ≤ C * R := Nat.mul_le_mul_left C (Nat.le_of_lt (lt_of_not_ge hRr))
    omega

open _root_.Nat in
/-- Eventual-hypothesis version of
`admissible_remainder_sequence_isLittleO`.  This is the convenient form for
sequences indexed by all naturals, since there is no remainder below degree
zero. -/
theorem _root_.Nat.admissible_remainder_sequence_isLittleO_eventually (r : ℕ → ℕ)
    (hr : ∀ᶠ n : ℕ in Filter.atTop,
      r n < n ∧ lcmUpto (r n) ∣ n - r n) :
    (fun n : ℕ ↦ (r n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  rw [isLittleO_iff_nat_mul_le]
  intro C
  filter_upwards [eventually_const_mul_lt_of_lcmUpto_dvd C, hr] with n hn hnr
  have hnat : C * r n ≤ n := (hn (r n) hnr.1 hnr.2).le
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (r n : ℝ)),
    Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)),
    ← Nat.cast_mul, Nat.cast_le]
  exact hnat

open _root_.Nat in
/-- Eventual-hypothesis version of the complementary-order equivalence. -/
theorem _root_.Nat.sub_admissible_remainder_sequence_isEquivalent_eventually (r : ℕ → ℕ)
    (hr : ∀ᶠ n : ℕ in Filter.atTop,
      r n < n ∧ lcmUpto (r n) ∣ n - r n) :
    (fun n : ℕ ↦ ((n - r n : ℕ) : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  have hsmall := admissible_remainder_sequence_isLittleO_eventually r hr
  have hreal : (fun n : ℕ ↦ (n : ℝ) - (r n : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)) :=
    (IsEquivalent.refl : (fun n : ℕ ↦ (n : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ))).sub_isLittleO hsmall
  apply hreal.congr_left
  filter_upwards [hr] with n hnr
  exact (Nat.cast_sub hnr.1.le :
    ((n - r n : ℕ) : ℝ) = (n : ℝ) - (r n : ℝ)).symm

/-! ## The bounds in the `K_n` parametrization -/

/-- Accordingly, `n-r(n) ~ n` for every selected admissible sequence. -/
theorem sub_admissibleRemainder_sequence_isEquivalent (r : ℕ → ℕ)
    (hr : ∀ᶠ n : ℕ in Filter.atTop, r n ∈ admissibleRemainders n) :
    (fun n : ℕ ↦ ((n - r n : ℕ) : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  apply Nat.sub_admissible_remainder_sequence_isEquivalent_eventually r
  filter_upwards [hr] with n hnr
  exact mem_admissibleRemainders_iff.mp hnr

/-- Hence the least Beker order, written as `n - max K_n`, is asymptotic
to `n`. -/
theorem sub_largestAdmissibleRemainder_isEquivalent :
    (fun n : ℕ ↦ ((n - largestAdmissibleRemainder n : ℕ) : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  apply sub_admissibleRemainder_sequence_isEquivalent largestAdmissibleRemainder
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  exact largestAdmissibleRemainder_mem hn

end

/-! ### Upstream module `ErdosProblems/Erdos1161/CycleIndex.lean` -/

section
/-!
# Exact cycle-index identities for Erdős Problem 1161

Mathlib's `Equiv.Perm.cycleType` records the lengths of the nontrivial cycles
of a permutation; fixed points are deliberately omitted.  Thus a multiset
`mu` represents a cycle-count vector on `Fin n` precisely when `mu.sum ≤ n`
and all its members are at least two.  The missing `n - mu.sum` letters are
the fixed points.

This file packages the exact finite identities needed in the proof of
Problem 1161.  In particular, `cycleDenominator n mu` is

`(number of fixed points)! * ∏_j j^(a_j) * ∏_j a_j!`,

with repeated members of `mu` supplying the powers in the middle product.
The theorem `cycleTypeProbability_eq_cycleWeight` is the normalized
cycle-index formula, while
`orderCountRationalProbability_eq_sum_cycleWeight` is its specialization to
permutations of prescribed order.
-/

open scoped BigOperators _root_.Finset

section

open _root_.Equiv

/-! ## Finite cycle types and their exact cardinalities -/

/-- The finite set of cycle types which actually occur on `Fin n`.

Fixed points do not occur in `Equiv.Perm.cycleType`; they are recovered as
`n - mu.sum` below. -/
def cycleTypes (n : ℕ) : Finset (Multiset ℕ) :=
  Finset.univ.image fun σ : Perm (Fin n) ↦ σ.cycleType

@[simp]
theorem mem_cycleTypes {n : ℕ} {mu : Multiset ℕ} :
    mu ∈ cycleTypes n ↔ mu.sum ≤ n ∧ ∀ a ∈ mu, 2 ≤ a := by
  classical
  simp only [cycleTypes, Finset.mem_image, Finset.mem_univ, true_and]
  simpa using (Equiv.Perm.exists_with_cycleType_iff (α := Fin n) (m := mu))

/-- The permutations on `Fin n` having exactly the given (nontrivial)
cycle type. -/
def permutationsOfCycleType (n : ℕ) (mu : Multiset ℕ) : Finset (Perm (Fin n)) :=
  Finset.univ.filter fun σ ↦ σ.cycleType = mu

/-- The denominator of the cycle-index weight associated to `mu` on
`Fin n`.  The first factorial accounts for the omitted fixed points. -/
def cycleDenominator (n : ℕ) (mu : Multiset ℕ) : ℕ :=
  (n - mu.sum).factorial * mu.prod *
    ∏ j ∈ mu.toFinset, (mu.count j).factorial

/-- The rational cycle-index weight associated to a nontrivial cycle type.
It is intended for valid types `mu ∈ cycleTypes n`. -/
def cycleWeight (n : ℕ) (mu : Multiset ℕ) : ℚ :=
  1 / (cycleDenominator n mu : ℚ)

/-- The same exact weight, embedded in the real numbers for analytic
estimates. -/
noncomputable def cycleWeightReal (n : ℕ) (mu : Multiset ℕ) : ℝ :=
  1 / (cycleDenominator n mu : ℝ)

theorem cycleDenominator_pos {n : ℕ} {mu : Multiset ℕ}
    (hmu : mu ∈ cycleTypes n) : 0 < cycleDenominator n mu := by
  rw [mem_cycleTypes] at hmu
  unfold cycleDenominator
  have hprod : 0 < mu.prod :=
    Multiset.prod_pos fun a ha ↦ (Nat.zero_lt_two.trans_le (hmu.2 a ha))
  positivity

/-- The integral, division-free form of the cycle-index cardinality formula. -/
theorem card_permutationsOfCycleType_mul_cycleDenominator (n : ℕ)
    (mu : Multiset ℕ) :
    #(permutationsOfCycleType n mu) * cycleDenominator n mu =
      if mu.sum ≤ n ∧ ∀ a ∈ mu, 2 ≤ a then n.factorial else 0 := by
  simpa [permutationsOfCycleType, cycleDenominator] using
    (Equiv.Perm.card_of_cycleType_mul_eq (Fin n) mu)

theorem card_permutationsOfCycleType_mul_cycleDenominator_of_mem
    {n : ℕ} {mu : Multiset ℕ} (hmu : mu ∈ cycleTypes n) :
    #(permutationsOfCycleType n mu) * cycleDenominator n mu = n.factorial := by
  rw [card_permutationsOfCycleType_mul_cycleDenominator, if_pos]
  simpa using (mem_cycleTypes.mp hmu)

/-- The normalized form of the cycle-index cardinality formula. -/
theorem cycleTypeProbability_eq_cycleWeight {n : ℕ} {mu : Multiset ℕ}
    (hmu : mu ∈ cycleTypes n) :
    (#(permutationsOfCycleType n mu) : ℚ) / (n.factorial : ℚ) = cycleWeight n mu := by
  have hcard := card_permutationsOfCycleType_mul_cycleDenominator_of_mem hmu
  have hden : (cycleDenominator n mu : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (cycleDenominator_pos hmu))
  have hfac : (n.factorial : ℚ) ≠ 0 := by positivity
  rw [cycleWeight, div_eq_iff hfac]
  rw [one_div]
  calc
    (#(permutationsOfCycleType n mu) : ℚ) =
        ((#(permutationsOfCycleType n mu) : ℕ) : ℚ) := rfl
    _ = ((#(permutationsOfCycleType n mu) : ℕ) : ℚ) *
          (cycleDenominator n mu : ℚ) * (cycleDenominator n mu : ℚ)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hden, mul_one]
    _ = (cycleDenominator n mu : ℚ)⁻¹ * (n.factorial : ℚ) := by
        rw [← Nat.cast_mul, hcard]
        ring

/-- Real-valued normalized cycle-index cardinality formula. -/
theorem cycleTypeRealProbability_eq_cycleWeightReal {n : ℕ} {mu : Multiset ℕ}
    (hmu : mu ∈ cycleTypes n) :
    (#(permutationsOfCycleType n mu) : ℝ) / (n.factorial : ℝ) =
      cycleWeightReal n mu := by
  have hcard := card_permutationsOfCycleType_mul_cycleDenominator_of_mem hmu
  have hden : (cycleDenominator n mu : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (cycleDenominator_pos hmu))
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [cycleWeightReal, div_eq_iff hfac, one_div]
  calc
    (#(permutationsOfCycleType n mu) : ℝ) =
        ((#(permutationsOfCycleType n mu) : ℕ) : ℝ) := rfl
    _ = ((#(permutationsOfCycleType n mu) : ℕ) : ℝ) *
          (cycleDenominator n mu : ℝ) * (cycleDenominator n mu : ℝ)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hden, mul_one]
    _ = (cycleDenominator n mu : ℝ)⁻¹ * (n.factorial : ℝ) := by
        rw [← Nat.cast_mul, hcard]
        ring

/-- Summing the cardinalities of all cycle-type fibers gives all `n!`
permutations. -/
theorem sum_card_permutationsOfCycleType (n : ℕ) :
    ∑ mu ∈ cycleTypes n, #(permutationsOfCycleType n mu) = n.factorial := by
  classical
  have h := Finset.card_eq_sum_card_image
    (fun σ : Perm (Fin n) ↦ σ.cycleType) Finset.univ
  simpa [cycleTypes, permutationsOfCycleType, Fintype.card_perm] using h.symm

/-- The weights of all cycle types on `Fin n` sum to one. -/
theorem sum_cycleWeight (n : ℕ) :
    ∑ mu ∈ cycleTypes n, cycleWeight n mu = 1 := by
  classical
  calc
    ∑ mu ∈ cycleTypes n, cycleWeight n mu =
        ∑ mu ∈ cycleTypes n,
          (#(permutationsOfCycleType n mu) : ℚ) / (n.factorial : ℚ) := by
      apply Finset.sum_congr rfl
      intro mu hmu
      exact (cycleTypeProbability_eq_cycleWeight hmu).symm
    _ = 1 := by
      rw [← Finset.sum_div, ← Nat.cast_sum, sum_card_permutationsOfCycleType]
      exact div_self (by exact_mod_cast Nat.factorial_ne_zero n)

/-! ## The cycle-index formula for an arbitrary event -/

/-- The number of permutations whose nontrivial cycle type satisfies `A`. -/
def cycleTypeEventCount (n : ℕ) (A : Multiset ℕ → Prop) [DecidablePred A] : ℕ :=
  #(Finset.univ.filter fun σ : Perm (Fin n) ↦ A σ.cycleType)

/-- The occurring cycle types satisfying `A`. -/
def cycleTypeEventTypes (n : ℕ) (A : Multiset ℕ → Prop) [DecidablePred A] :
    Finset (Multiset ℕ) :=
  (cycleTypes n).filter A

@[simp]
theorem mem_cycleTypeEventTypes {n : ℕ} {A : Multiset ℕ → Prop} [DecidablePred A]
    {mu : Multiset ℕ} :
    mu ∈ cycleTypeEventTypes n A ↔ mu ∈ cycleTypes n ∧ A mu := by
  simp [cycleTypeEventTypes]

/-- Unnormalized cycle-index formula for an arbitrary predicate on cycle
types. -/
theorem cycleTypeEventCount_eq_sum (n : ℕ) (A : Multiset ℕ → Prop)
    [DecidablePred A] :
    cycleTypeEventCount n A =
      ∑ mu ∈ cycleTypeEventTypes n A, #(permutationsOfCycleType n mu) := by
  classical
  have h := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Perm (Fin n))) (cycleTypeEventTypes n A)
      (fun σ ↦ σ.cycleType)
  simpa [cycleTypeEventCount, cycleTypeEventTypes, cycleTypes,
    permutationsOfCycleType] using h.symm

/-- Normalized cycle-index formula for an arbitrary predicate on cycle
types.  This is the exact finite form of equation (2.2) in the mathematical
writeup. -/
theorem cycleTypeEventProbability_eq_sum_cycleWeight
    (n : ℕ) (A : Multiset ℕ → Prop) [DecidablePred A] :
    (cycleTypeEventCount n A : ℚ) / (n.factorial : ℚ) =
      ∑ mu ∈ cycleTypeEventTypes n A, cycleWeight n mu := by
  classical
  rw [cycleTypeEventCount_eq_sum, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro mu hmu
  exact cycleTypeProbability_eq_cycleWeight (mem_cycleTypeEventTypes.mp hmu).1

/-- Real-valued form of the arbitrary-event cycle-index formula. -/
theorem cycleTypeEventRealProbability_eq_sum_cycleWeightReal
    (n : ℕ) (A : Multiset ℕ → Prop) [DecidablePred A] :
    (cycleTypeEventCount n A : ℝ) / (n.factorial : ℝ) =
      ∑ mu ∈ cycleTypeEventTypes n A, cycleWeightReal n mu := by
  classical
  rw [cycleTypeEventCount_eq_sum, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro mu hmu
  exact cycleTypeRealProbability_eq_cycleWeightReal
    (mem_cycleTypeEventTypes.mp hmu).1

/-! ## Prescribed order -/

/-- The occurring cycle types whose least common multiple is `k`. -/
def orderCycleTypes (n k : ℕ) : Finset (Multiset ℕ) :=
  (cycleTypes n).filter fun mu ↦ mu.lcm = k

@[simp]
theorem mem_orderCycleTypes {n k : ℕ} {mu : Multiset ℕ} :
    mu ∈ orderCycleTypes n k ↔ mu ∈ cycleTypes n ∧ mu.lcm = k := by
  simp [orderCycleTypes]

/-- Exact decomposition of the `orderCount` from `Erdos1161.Basic` into its
cycle-type fibers. -/
theorem orderCount_eq_sum_cycleTypes (n k : ℕ) :
    orderCount n k =
      ∑ mu ∈ orderCycleTypes n k, #(permutationsOfCycleType n mu) := by
  classical
  have h := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Perm (Fin n))) (orderCycleTypes n k)
      (fun σ ↦ σ.cycleType)
  simpa [orderCount_eq_card_filter, orderCycleTypes, cycleTypes,
    permutationsOfCycleType, Equiv.Perm.lcm_cycleType] using h.symm

/-- The exact rational cycle-index identity for the order-`k` event. -/
theorem orderCountRationalProbability_eq_sum_cycleWeight (n k : ℕ) :
    (orderCount n k : ℚ) / (n.factorial : ℚ) =
      ∑ mu ∈ orderCycleTypes n k, cycleWeight n mu := by
  classical
  rw [orderCount_eq_sum_cycleTypes, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro mu hmu
  exact cycleTypeProbability_eq_cycleWeight (mem_orderCycleTypes.mp hmu).1

/-! ## Residual fixed points and the full cycle-count vector -/

/-- The number of fixed points of a permutation. -/
def fixedPointCount {n : ℕ} (σ : Perm (Fin n)) : ℕ :=
  Fintype.card (Function.fixedPoints σ)

@[simp]
theorem fixedPointCount_eq {n : ℕ} (σ : Perm (Fin n)) :
    fixedPointCount σ = n - σ.cycleType.sum := by
  simpa [fixedPointCount] using Equiv.Perm.card_fixedPoints σ

theorem cycleType_sum_add_fixedPointCount {n : ℕ} (σ : Perm (Fin n)) :
    σ.cycleType.sum + fixedPointCount σ = n := by
  rw [fixedPointCount_eq, Nat.add_sub_of_le]
  simpa using σ.sum_cycleType_le

/-- The complete multiset of cycle lengths, including one copy of `1` for
each fixed point. -/
def fullCycleType {n : ℕ} (σ : Perm (Fin n)) : Multiset ℕ :=
  σ.cycleType + Multiset.replicate (fixedPointCount σ) 1

@[simp]
theorem sum_fullCycleType {n : ℕ} (σ : Perm (Fin n)) :
    (fullCycleType σ).sum = n := by
  simpa only [fullCycleType, Multiset.sum_add, Multiset.sum_replicate,
    nsmul_eq_mul, Nat.cast_id, mul_one] using
      cycleType_sum_add_fixedPointCount σ

@[simp]
theorem lcm_fullCycleType {n : ℕ} (σ : Perm (Fin n)) :
    (fullCycleType σ).lcm = orderOf σ := by
  have hone : (Multiset.replicate (fixedPointCount σ) 1).lcm = 1 := by
    induction fixedPointCount σ with
    | zero => simp
    | succ c ih => simp [Multiset.replicate_succ, ih]
  rw [fullCycleType, Multiset.lcm_add, hone, Equiv.Perm.lcm_cycleType]
  simp

theorem one_le_of_mem_fullCycleType {n a : ℕ} {σ : Perm (Fin n)}
    (ha : a ∈ fullCycleType σ) : 1 ≤ a := by
  rw [fullCycleType, Multiset.mem_add] at ha
  rcases ha with ha | ha
  · exact (Equiv.Perm.two_le_of_mem_cycleType ha).trans' (by omega)
  · rw [Multiset.mem_replicate] at ha
    omega

theorem orderOf_dvd_iff_forall_mem_fullCycleType_dvd
    {n k : ℕ} (σ : Perm (Fin n)) :
    orderOf σ ∣ k ↔ ∀ j ∈ fullCycleType σ, j ∣ k := by
  rw [← lcm_fullCycleType]
  exact Multiset.lcm_dvd

end

end

/-! ### Upstream module `ErdosProblems/Erdos1161/LocalEstimate.lean` -/

/-!
# The local comparison in Erdős Problem 1161

This file isolates the elementary, but delicate, last step in the proof of
Beker's mode theorem.  If `r` is admissible and `m = n - r`, the local
cycle-index calculation has main term `1 / m` and one possible contribution
from two `m / 2`-cycles.  `halfCycleCorrection` is that contribution.

The analytic cycle-index estimate is recorded below by the predicate
`HasUniformLocalExpansion`.  The numerical lemmas in this file prove that an
`o(n⁻²)` error is enough to distinguish the largest admissible remainder
from every other admissible remainder.  The exact cycle-index argument later
in this file supplies the expansion predicate.
-/

section

open _root_.Filter

/-! ## Exact long-cycle contribution -/

/-- The order-`m` cycle types which contain an `m`-cycle. -/
def longOrderCycleTypes (n m : ℕ) : Finset (Multiset ℕ) :=
  (orderCycleTypes n m).filter fun mu ↦ m ∈ mu

@[simp] theorem mem_longOrderCycleTypes {n m : ℕ} {mu : Multiset ℕ} :
    mu ∈ longOrderCycleTypes n m ↔
      mu ∈ cycleTypes n ∧ mu.lcm = m ∧ m ∈ mu := by
  simp [longOrderCycleTypes, and_assoc]

/-- A cycle type on fewer than `m` letters cannot contain `m`. -/
theorem not_mem_cycleType_of_sum_lt {r m : ℕ} {mu : Multiset ℕ}
    (hmu : mu ∈ cycleTypes r) (hrm : r < m) : m ∉ mu := by
  intro hm
  have hmle : m ≤ mu.sum := by
    have hsum := congrArg Multiset.sum (Multiset.cons_erase hm)
    calc
      m ≤ m + (mu.erase m).sum := Nat.le_add_right _ _
      _ = mu.sum := by simpa only [Multiset.sum_cons] using hsum
  exact (not_le_of_gt hrm) (hmle.trans (mem_cycleTypes.mp hmu).1)

/-- Inserting one `m`-cycle multiplies the cycle-index denominator by `m`,
provided the residual cycle type lives on fewer than `m` letters. -/
theorem cycleDenominator_cons_long {r m : ℕ} {mu : Multiset ℕ}
    (hmu : mu ∈ cycleTypes r) (hrm : r < m) :
    cycleDenominator (m + r) (m ::ₘ mu) = m * cycleDenominator r mu := by
  have hmnot : m ∉ mu := not_mem_cycleType_of_sum_lt hmu hrm
  have hsum : mu.sum ≤ r := (mem_cycleTypes.mp hmu).1
  have hcountm : mu.count m = 0 := Multiset.count_eq_zero.mpr hmnot
  simp only [cycleDenominator, Multiset.sum_cons, Multiset.prod_cons,
    Multiset.toFinset_cons]
  have hfixed : m + r - (m + mu.sum) = r - mu.sum := by omega
  rw [hfixed]
  have hcounts :
      ∏ j ∈ mu.toFinset, (Multiset.count j (m ::ₘ mu)).factorial =
        ∏ j ∈ mu.toFinset, (mu.count j).factorial := by
    apply Finset.prod_congr rfl
    intro j hj
    have hjne : j ≠ m := by
      intro hjm
      subst j
      exact hmnot (Multiset.mem_toFinset.mp hj)
    simp [hjne]
  rw [Finset.prod_insert (by simpa using hmnot)]
  rw [Multiset.count_cons_self, hcountm]
  norm_num only [Nat.factorial_zero, Nat.factorial_one, one_mul]
  rw [hcounts]
  ac_rfl

/-- Weight factorization for a distinguished long cycle. -/
theorem cycleWeight_cons_long {r m : ℕ} {mu : Multiset ℕ}
    (hmu : mu ∈ cycleTypes r) (hrm : r < m) :
    cycleWeight (m + r) (m ::ₘ mu) = (1 / (m : ℚ)) * cycleWeight r mu := by
  rw [cycleWeight, cycleWeight, cycleDenominator_cons_long hmu hrm,
    Nat.cast_mul]
  field_simp

/-- Adding a fixed element to a multiset, as a finite-set embedding. -/
def consMultisetEmbedding (m : ℕ) : Multiset ℕ ↪ Multiset ℕ where
  toFun mu := m ::ₘ mu
  inj' := fun _ _ h ↦ (Multiset.cons_inj_right m).mp h

/-- For an admissible complement `m` with `r < m`, the order-`m` types
containing an `m`-cycle are exactly the types obtained by adjoining `m` to
an arbitrary residual type on `r` letters. -/
theorem longOrderCycleTypes_eq_map_cons {r m : ℕ} (hm : 2 ≤ m)
    (hrm : r < m) (hadm : Nat.lcmUpto r ∣ m) :
    longOrderCycleTypes (m + r) m =
      (cycleTypes r).map (consMultisetEmbedding m) := by
  classical
  ext nu
  constructor
  · intro hnu
    rw [mem_longOrderCycleTypes] at hnu
    let mu := nu.erase m
    have hcons : m ::ₘ mu = nu := Multiset.cons_erase hnu.2.2
    have hmu : mu ∈ cycleTypes r := by
      rw [mem_cycleTypes]
      constructor
      · have hsum := (mem_cycleTypes.mp hnu.1).1
        rw [← hcons, Multiset.sum_cons] at hsum
        omega
      · intro a ha
        exact (mem_cycleTypes.mp hnu.1).2 a (Multiset.mem_of_mem_erase ha)
    rw [Finset.mem_map]
    exact ⟨mu, hmu, hcons⟩
  · rw [Finset.mem_map]
    rintro ⟨mu, hmu, rfl⟩
    change m ::ₘ mu ∈ longOrderCycleTypes (m + r) m
    rw [mem_longOrderCycleTypes]
    have hmuData := mem_cycleTypes.mp hmu
    have hlcmdvd : mu.lcm ∣ m := by
      rw [Multiset.lcm_dvd]
      intro a ha
      have haleSum : a ≤ mu.sum := by
        have hsum := congrArg Multiset.sum (Multiset.cons_erase ha)
        calc
          a ≤ a + (mu.erase a).sum := Nat.le_add_right _ _
          _ = mu.sum := by simpa only [Multiset.sum_cons] using hsum
      have hale : a ≤ r := haleSum.trans hmuData.1
      exact (Nat.dvd_lcmUpto (by have := hmuData.2 a ha; omega) hale).trans hadm
    refine ⟨mem_cycleTypes.mpr ?_, ?_, Multiset.mem_cons_self m mu⟩
    · constructor
      · simpa only [Multiset.sum_cons] using Nat.add_le_add_left hmuData.1 m
      · intro a ha
        rcases Multiset.mem_cons.mp ha with rfl | ha
        · exact hm
        · exact hmuData.2 a ha
    · simpa only [Multiset.lcm_cons] using
        (lcm_eq_left_iff m mu.lcm (by simp)).2 hlcmdvd

/-- The distinguished-long-cycle part of the exact cycle-index sum is
exactly `1/m`.  This is the formal version of the first term in Beker's
Proposition 4.1. -/
theorem sum_longOrderCycleTypes_cycleWeight {r m : ℕ} (hm : 2 ≤ m)
    (hrm : r < m) (hadm : Nat.lcmUpto r ∣ m) :
    ∑ mu ∈ longOrderCycleTypes (m + r) m, cycleWeight (m + r) mu =
      1 / (m : ℚ) := by
  classical
  rw [longOrderCycleTypes_eq_map_cons hm hrm hadm, Finset.sum_map]
  change (cycleTypes r).sum
      (fun mu ↦ cycleWeight (m + r) (m ::ₘ mu)) = 1 / (m : ℚ)
  calc
    _ = ∑ mu ∈ cycleTypes r, (1 / (m : ℚ)) * cycleWeight r mu := by
      apply Finset.sum_congr rfl
      intro mu hmu
      exact cycleWeight_cons_long hmu hrm
    _ = 1 / (m : ℚ) := by
      rw [← Finset.mul_sum, sum_cycleWeight]
      simp

/-- The complementary order-`m` types, containing no `m`-cycle. -/
def nonLongOrderCycleTypes (n m : ℕ) : Finset (Multiset ℕ) :=
  (orderCycleTypes n m).filter fun mu ↦ m ∉ mu

/-- The exact rational contribution of order-`m` permutations without an
`m`-cycle.  It is a finite cycle-index sum, not an asymptotic abbreviation. -/
noncomputable def nonLongCycleContribution (n m : ℕ) : ℚ :=
  ∑ mu ∈ nonLongOrderCycleTypes n m, cycleWeight n mu

/-- Exact finite decomposition into the long-cycle main term and all other
cycle types. -/
theorem orderCountRationalProbability_eq_one_div_add_nonLong
    {r m : ℕ} (hm : 2 ≤ m) (hrm : r < m)
    (hadm : Nat.lcmUpto r ∣ m) :
    (orderCount (m + r) m : ℚ) / ((m + r).factorial : ℚ) =
      1 / (m : ℚ) + nonLongCycleContribution (m + r) m := by
  rw [orderCountRationalProbability_eq_sum_cycleWeight,
    ← sum_longOrderCycleTypes_cycleWeight hm hrm hadm]
  unfold nonLongCycleContribution longOrderCycleTypes nonLongOrderCycleTypes
  simpa only [not_not] using
    (Finset.sum_filter_add_sum_filter_not (orderCycleTypes (m + r) m)
      (fun mu ↦ m ∈ mu) (cycleWeight (m + r))).symm

/-- Every term of the exact non-long-cycle remainder is nonnegative. -/
theorem nonLongCycleContribution_nonneg (n m : ℕ) :
    0 ≤ nonLongCycleContribution n m := by
  unfold nonLongCycleContribution
  apply Finset.sum_nonneg
  intro mu hmu
  unfold cycleWeight
  positivity

/-- Real-valued form of the exact long/non-long decomposition, matching the
`orderProbability` convention in `Basic.lean`. -/
theorem orderProbability_eq_one_div_add_nonLong
    {r m : ℕ} (hm : 2 ≤ m) (hrm : r < m)
    (hadm : Nat.lcmUpto r ∣ m) :
    orderProbability (m + r) m =
      1 / (m : ℝ) + (nonLongCycleContribution (m + r) m : ℝ) := by
  have h := orderCountRationalProbability_eq_one_div_add_nonLong hm hrm hadm
  have hreal := congrArg (fun x : ℚ ↦ (x : ℝ)) h
  simpa [orderProbability] using hreal

/-- Beker's exceptional contribution from two cycles of length `(n-r)/2`.

The alternative form `2 / (2 ^ log₂ r * (n-r)²)` avoids integer subtraction
in the exponent `1 - log₂ r`.  The two forms are equal over the reals.
-/
noncomputable def halfCycleCorrection (n r : ℕ) : ℝ :=
  if r ≤ 1 ∨ 2 ^ (Nat.log 2 r + 1) ∣ n - r then 0
  else 2 / (((2 ^ Nat.log 2 r : ℕ) : ℝ) * ((n - r : ℕ) : ℝ) ^ 2)

/-- The local main term together with the possible two-half-cycle term. -/
noncomputable def localMainTerm (n r : ℕ) : ℝ :=
  1 / ((n - r : ℕ) : ℝ) + halfCycleCorrection n r

theorem halfCycleCorrection_of_le_one {n r : ℕ} (hr : r ≤ 1) :
    halfCycleCorrection n r = 0 := by
  simp [halfCycleCorrection, hr]

theorem halfCycleCorrection_nonneg (n r : ℕ) :
    0 ≤ halfCycleCorrection n r := by
  rw [halfCycleCorrection]
  split_ifs
  · exact le_rfl
  · positivity

theorem halfCycleCorrection_le_inv_sq {n r : ℕ} (hr : 2 ≤ r) :
    halfCycleCorrection n r ≤ 1 / ((n - r : ℕ) : ℝ) ^ 2 := by
  rw [halfCycleCorrection]
  split_ifs with h
  · positivity
  · have hlog : 1 ≤ Nat.log 2 r :=
      Nat.le_log_of_pow_le (by omega) (by simpa using hr)
    have hpowNat : 2 ≤ 2 ^ Nat.log 2 r := by
      simpa using (Nat.pow_le_pow_right (by omega : 0 < 2) hlog)
    have hpow : (2 : ℝ) ≤ ((2 ^ Nat.log 2 r : ℕ) : ℝ) := by
      exact_mod_cast hpowNat
    have hden : 0 ≤ ((n - r : ℕ) : ℝ) ^ 2 := sq_nonneg _
    have hmul : 2 * ((n - r : ℕ) : ℝ) ^ 2 ≤
        ((2 ^ Nat.log 2 r : ℕ) : ℝ) * ((n - r : ℕ) : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hpow hden
    by_cases hm : n - r = 0
    · simp [hm]
    · have hm' : (0 : ℝ) < ((n - r : ℕ) : ℝ) := by
        exact_mod_cast (Nat.pos_of_ne_zero hm)
      apply (div_le_iff₀ (mul_pos (by positivity)
        (sq_pos_of_pos hm'))).2
      field_simp
      nlinarith

/-- Admissibility at a larger remainder implies that the smaller
least-common multiple also divides its complementary length. -/
theorem lcmUpto_dvd_complement_of_le {n r s : ℕ} (hrs : r ≤ s)
    (hs : Nat.lcmUpto s ∣ n - s) :
    Nat.lcmUpto r ∣ n - s :=
  (Nat.lcmUpto_mono_dvd hrs).trans hs

/-- Two admissible remainders differ by a multiple of the smaller
`lcmUpto`. -/
theorem lcmUpto_dvd_remainder_sub {n r s : ℕ} (hrs : r ≤ s)
    (hsn : s ≤ n) (hr : Nat.lcmUpto r ∣ n - r)
    (hs : Nat.lcmUpto s ∣ n - s) :
    Nat.lcmUpto r ∣ s - r := by
  have hs' : Nat.lcmUpto r ∣ n - s :=
    lcmUpto_dvd_complement_of_le hrs hs
  have hadd : (n - s) + (s - r) = n - r := by omega
  apply (Nat.dvd_add_iff_right hs').mpr
  rw [hadd]
  exact hr

/-- For `r ≥ 2`, distinct admissible remainders differ by at least two.
This is the arithmetic input that beats the half-cycle correction. -/
theorem two_le_remainder_sub_of_admissible {n r s : ℕ} (hrtwo : 2 ≤ r)
    (hrs : r < s) (hsn : s < n) (hr : Nat.lcmUpto r ∣ n - r)
    (hs : Nat.lcmUpto s ∣ n - s) :
    2 ≤ s - r := by
  have hr_dvd_lcm : r ∣ Nat.lcmUpto r :=
    Nat.dvd_lcmUpto (by omega) le_rfl
  have hr_dvd : r ∣ s - r := hr_dvd_lcm.trans <|
    lcmUpto_dvd_remainder_sub hrs.le hsn.le hr hs
  exact hrtwo.trans (Nat.le_of_dvd (Nat.sub_pos_of_lt hrs) hr_dvd)

/-- Quantitative separation of two local model masses.  The lower bound
`1/(n-r)²` is uniform in the two admissible remainders and is what absorbs
the `o(n⁻²)` cycle-index error. -/
theorem one_div_sq_lt_localMainTerm_sub_of_admissible {n r s : ℕ} (hrs : r < s)
    (hsn : s < n) (hr : Nat.lcmUpto r ∣ n - r)
    (hs : Nat.lcmUpto s ∣ n - s) :
    1 / ((n - r : ℕ) : ℝ) ^ 2 < localMainTerm n s - localMainTerm n r := by
  have hmr : (0 : ℝ) < ((n - r : ℕ) : ℝ) := by
    exact_mod_cast (Nat.sub_pos_of_lt (hrs.trans hsn))
  have hms : (0 : ℝ) < ((n - s : ℕ) : ℝ) := by
    exact_mod_cast (Nat.sub_pos_of_lt hsn)
  have hms_lt_hmr : ((n - s : ℕ) : ℝ) < ((n - r : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n - s < n - r)
  rcases lt_or_ge r 2 with hrsmall | hrlarge
  · have heta : halfCycleCorrection n r = 0 :=
      halfCycleCorrection_of_le_one (by omega)
    have hetas := halfCycleCorrection_nonneg n s
    have hdiff : 1 ≤ s - r := Nat.one_le_iff_ne_zero.mpr (by omega)
    have hdiffReal : (1 : ℝ) ≤ ((s - r : ℕ) : ℝ) := by exact_mod_cast hdiff
    have hid :
        1 / ((n - s : ℕ) : ℝ) - 1 / ((n - r : ℕ) : ℝ) =
          ((s - r : ℕ) : ℝ) /
            (((n - s : ℕ) : ℝ) * ((n - r : ℕ) : ℝ)) := by
      field_simp
      norm_num [Nat.cast_sub hrs.le, Nat.cast_sub hsn.le,
        Nat.cast_sub (hrs.trans hsn).le]
    have hmain :
        1 / (((n - s : ℕ) : ℝ) * ((n - r : ℕ) : ℝ)) ≤
          1 / ((n - s : ℕ) : ℝ) - 1 / ((n - r : ℕ) : ℝ) := by
      rw [hid]
      exact div_le_div_of_nonneg_right hdiffReal (mul_nonneg hms.le hmr.le)
    have hbeat :
        1 / ((n - r : ℕ) : ℝ) ^ 2 <
          1 / (((n - s : ℕ) : ℝ) * ((n - r : ℕ) : ℝ)) := by
      apply (div_lt_div_iff₀ (sq_pos_of_pos hmr) (mul_pos hms hmr)).2
      nlinarith
    rw [localMainTerm, localMainTerm, heta]
    linarith
  · have hdiff : 2 ≤ s - r :=
      two_le_remainder_sub_of_admissible hrlarge hrs hsn hr hs
    have heta_r := halfCycleCorrection_le_inv_sq (n := n) hrlarge
    have heta_s := halfCycleCorrection_nonneg n s
    have hmain :
        2 / (((n - s : ℕ) : ℝ) * ((n - r : ℕ) : ℝ)) ≤
          1 / ((n - s : ℕ) : ℝ) - 1 / ((n - r : ℕ) : ℝ) := by
      have hdiffReal : (2 : ℝ) ≤ ((s - r : ℕ) : ℝ) := by exact_mod_cast hdiff
      have hid :
          1 / ((n - s : ℕ) : ℝ) - 1 / ((n - r : ℕ) : ℝ) =
            ((s - r : ℕ) : ℝ) /
              (((n - s : ℕ) : ℝ) * ((n - r : ℕ) : ℝ)) := by
        field_simp
        norm_num [Nat.cast_sub hrs.le, Nat.cast_sub hsn.le,
          Nat.cast_sub (hrs.trans hsn).le]
      rw [hid]
      exact div_le_div_of_nonneg_right hdiffReal (mul_nonneg hms.le hmr.le)
    have hbeat :
        2 / ((n - r : ℕ) : ℝ) ^ 2 <
          2 / (((n - s : ℕ) : ℝ) * ((n - r : ℕ) : ℝ)) := by
      apply (div_lt_div_iff₀ (sq_pos_of_pos hmr) (mul_pos hms hmr)).2
      nlinarith
    have hmain2 :
        2 / ((n - r : ℕ) : ℝ) ^ 2 <
          1 / ((n - s : ℕ) : ℝ) - 1 / ((n - r : ℕ) : ℝ) :=
      hbeat.trans_le hmain
    have htwo :
        2 / ((n - r : ℕ) : ℝ) ^ 2 =
          2 * (1 / ((n - r : ℕ) : ℝ) ^ 2) := by ring
    rw [htwo] at hmain2
    rw [localMainTerm, localMainTerm]
    calc
      1 / ((n - r : ℕ) : ℝ) ^ 2 <
          (1 / ((n - s : ℕ) : ℝ) - 1 / ((n - r : ℕ) : ℝ)) -
            halfCycleCorrection n r := by linarith
      _ ≤ 1 / ((n - s : ℕ) : ℝ) + halfCycleCorrection n s -
          (1 / ((n - r : ℕ) : ℝ) + halfCycleCorrection n r) := by linarith

/-- A quantified, Lean-friendly formulation of the uniform local expansion.
The cutoff `N` and error numerator `e n` are integers-free; an eventual bound
`n² e n → 0` is precisely what the final comparison needs. -/
def HasUniformLocalExpansion (p : ℕ → ℕ → ℝ) : Prop :=
  ∃ e : ℕ → ℝ,
    (∀ n, 0 ≤ e n) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * e n) atTop (nhds 0) ∧
      ∀ᶠ n in atTop, ∀ r, r < n → Nat.lcmUpto r ∣ n - r →
        |p n (n - r) - localMainTerm n r| ≤ e n

/-- Any family with Beker's uniform local expansion is eventually strictly
increasing along the admissible remainders.  This theorem is entirely
quantitative: it is the bridge from the cycle-index error estimate to the
unique-mode comparison. -/
theorem eventually_strictOn_admissible_of_hasUniformLocalExpansion
    {p : ℕ → ℕ → ℝ} (hp : HasUniformLocalExpansion p) :
    ∀ᶠ n : ℕ in atTop, ∀ r s : ℕ,
      r < s → s < n →
      Nat.lcmUpto r ∣ n - r → Nat.lcmUpto s ∣ n - s →
      p n (n - r) < p n (n - s) := by
  rcases hp with ⟨e, he_nonneg, he_zero, he_bound⟩
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp he_zero) (1 / 4) (by norm_num)
  filter_upwards [he_bound, Filter.eventually_ge_atTop N,
    Filter.eventually_gt_atTop 0] with n hn hNn hnpos
  intro r s hrs hsn hr hs
  have herror_r := hn r (hrs.trans hsn) hr
  have herror_s := hn s hsn hs
  have hscaled : (n : ℝ) ^ 2 * e n < 1 / 4 := by
    have hd := hN n hNn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg (sq_nonneg _) (he_nonneg n))] at hd
    exact hd
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hnpos
  have htwice : 2 * e n < 1 / (n : ℝ) ^ 2 := by
    apply (lt_div_iff₀ (sq_pos_of_pos hnreal)).2
    nlinarith
  have hrempos : (0 : ℝ) < (n - r : ℕ) := by
    exact_mod_cast (Nat.sub_pos_of_lt (hrs.trans hsn))
  have hremle : ((n - r : ℕ) : ℝ) ≤ n := by
    exact_mod_cast Nat.sub_le n r
  have hinvle : 1 / (n : ℝ) ^ 2 ≤ 1 / ((n - r : ℕ) : ℝ) ^ 2 := by
    have hsq : ((n - r : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
      gcongr
    exact one_div_le_one_div_of_le (sq_pos_of_pos hrempos)
      hsq
  have hgap := one_div_sq_lt_localMainTerm_sub_of_admissible hrs hsn hr hs
  have hrside := (abs_le.mp herror_r).2
  have hsside := (abs_le.mp herror_s).1
  linarith

end

/-! ### Upstream module `ErdosProblems/Erdos1161/ExceptionalHalf.lean` -/

def logTwoCycleTypes (r : ℕ) : Finset (Multiset ℕ) :=
  (cycleTypes r).filter fun mu ↦ 2 ^ Nat.log 2 r ∈ mu

@[simp] theorem mem_logTwoCycleTypes {r : ℕ} {mu : Multiset ℕ} :
    mu ∈ logTwoCycleTypes r ↔
      mu ∈ cycleTypes r ∧ 2 ^ Nat.log 2 r ∈ mu := by
  simp [logTwoCycleTypes]

theorem logTwoCycleTypes_eq_map_cons {r : ℕ} (hr : 2 ≤ r) :
    logTwoCycleTypes r =
      (cycleTypes (r - 2 ^ Nat.log 2 r)).map
        (consMultisetEmbedding (2 ^ Nat.log 2 r)) := by
  classical
  let q := 2 ^ Nat.log 2 r
  have hqpos : 0 < q := by simp [q]
  have hqle : q ≤ r := Nat.pow_log_le_self 2 (by omega)
  have hrlt : r < 2 * q := by
    simpa [q, pow_succ, Nat.mul_comm] using Nat.lt_pow_succ_log_self (by omega : 1 < 2) r
  have hrsub : r - q < q := by omega
  ext nu
  constructor
  · intro hnu
    rw [mem_logTwoCycleTypes] at hnu
    let mu := nu.erase q
    have hcons : q ::ₘ mu = nu := Multiset.cons_erase hnu.2
    have hmu : mu ∈ cycleTypes (r - q) := by
      rw [mem_cycleTypes]
      constructor
      · have hsum := (mem_cycleTypes.mp hnu.1).1
        rw [← hcons, Multiset.sum_cons] at hsum
        omega
      · intro a ha
        exact (mem_cycleTypes.mp hnu.1).2 a (Multiset.mem_of_mem_erase ha)
    rw [Finset.mem_map]
    refine ⟨mu, by simpa [q] using hmu, ?_⟩
    change q ::ₘ mu = nu
    exact hcons
  · rw [Finset.mem_map]
    rintro ⟨mu, hmu, rfl⟩
    rw [mem_logTwoCycleTypes]
    have hmuData := mem_cycleTypes.mp hmu
    constructor
    · rw [mem_cycleTypes]
      constructor
      · change (q ::ₘ mu).sum ≤ r
        simp only [Multiset.sum_cons]
        omega
      · intro a ha
        rcases Multiset.mem_cons.mp ha with rfl | ha
        · exact (by have : 2 ≤ q := by
                      dsimp [q]
                      have hlog : 1 ≤ Nat.log 2 r :=
                        Nat.le_log_of_pow_le (by omega) (by simpa using hr)
                      simpa using Nat.pow_le_pow_right (by omega : 0 < 2) hlog
                    exact this)
        · exact hmuData.2 a ha
    · exact Multiset.mem_cons_self _ _

theorem sum_logTwoCycleTypes_cycleWeight {r : ℕ} (hr : 2 ≤ r) :
    ∑ mu ∈ logTwoCycleTypes r, cycleWeight r mu =
      1 / ((2 ^ Nat.log 2 r : ℕ) : ℚ) := by
  classical
  let q := 2 ^ Nat.log 2 r
  have hqle : q ≤ r := Nat.pow_log_le_self 2 (by omega)
  have hrsub : r - q < q := by
    have hrlt : r < 2 * q := by
      simpa [q, pow_succ, Nat.mul_comm] using Nat.lt_pow_succ_log_self (by omega : 1 < 2) r
    omega
  rw [logTwoCycleTypes_eq_map_cons hr, Finset.sum_map]
  change (cycleTypes (r - q)).sum
      (fun mu ↦ cycleWeight r (q ::ₘ mu)) = 1 / (q : ℚ)
  have hrdecomp : q + (r - q) = r := Nat.add_sub_of_le hqle
  calc
    _ = ∑ mu ∈ cycleTypes (r - q), (1 / (q : ℚ)) * cycleWeight (r - q) mu := by
      apply Finset.sum_congr rfl
      intro mu hmu
      have h := cycleWeight_cons_long hmu hrsub
      rw [hrdecomp] at h
      exact h
    _ = 1 / (q : ℚ) := by
      rw [← Finset.mul_sum, sum_cycleWeight]
      simp

theorem sum_logTwoCycleTypes_cycleWeightReal {r : ℕ} (hr : 2 ≤ r) :
    ∑ mu ∈ logTwoCycleTypes r, cycleWeightReal r mu =
      1 / ((2 ^ Nat.log 2 r : ℕ) : ℝ) := by
  have h := congrArg (fun x : ℚ ↦ (x : ℝ))
    (sum_logTwoCycleTypes_cycleWeight hr)
  simpa [cycleWeight, cycleWeightReal] using h

theorem pow_log_two_dvd_of_dvd_not_dvd_half {r m j : ℕ}
    (hr : 2 ≤ r) (hjm : j ∣ m)
    (hpowm : 2 ^ Nat.log 2 r ∣ m)
    (hnext : ¬ 2 ^ (Nat.log 2 r + 1) ∣ m)
    (hjhalf : ¬ j ∣ m / 2) :
    2 ^ Nat.log 2 r ∣ j := by
  let a := Nat.log 2 r
  have hm0 : m ≠ 0 := by
    intro hm
    subst m
    simp at hjhalf
  have hj0 : j ≠ 0 := by
    intro hj
    subst j
    simp [hm0] at hjm
  have hfa_le : a ≤ m.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hm0).mp hpowm
  have hfa_succ_not : ¬ a + 1 ≤ m.factorization 2 := by
    intro h
    exact hnext ((Nat.prime_two.pow_dvd_iff_le_factorization hm0).mpr h)
  have hfam : m.factorization 2 = a := by omega
  have h2m : 2 ∣ m := by
    have hq2 : 2 ∣ 2 ^ a := by
      have ha : 1 ≤ a := Nat.le_log_of_pow_le (by omega) (by simpa using hr)
      exact dvd_pow_self 2 (by omega)
    exact hq2.trans hpowm
  have hmhalf0 : m / 2 ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h2m) (by omega)).ne'
  apply (Nat.prime_two.pow_dvd_iff_le_factorization hj0).mpr
  by_contra hnot
  have hfjlt : j.factorization 2 < a := by omega
  apply hjhalf
  rw [← Nat.factorization_prime_le_iff_dvd hj0 hmhalf0]
  intro p hp
  have hfacjm : j.factorization p ≤ m.factorization p := by
    exact (Nat.factorization_prime_le_iff_dvd hj0 hm0).mpr hjm p hp
  have hfacdiv := congrArg (fun f : ℕ →₀ ℕ ↦ f p) (Nat.factorization_div h2m)
  by_cases hp2 : p = 2
  · subst p
    rw [hfacdiv]
    change j.factorization 2 ≤ m.factorization 2 - (2 : ℕ).factorization 2
    rw [Nat.prime_two.factorization_self, hfam]
    omega
  · have hfac2p : (2 : ℕ).factorization p = 0 := by
      rw [Nat.prime_two.factorization]
      simp [hp2]
    rw [hfacdiv]
    change j.factorization p ≤ m.factorization p - (2 : ℕ).factorization p
    rw [hfac2p]
    simpa using hfacjm

theorem lcm_half_eq_iff_not_dvd {m x : ℕ} (hm : 0 < m)
    (heven : 2 ∣ m) (hxm : x ∣ m) :
    Nat.lcm (m / 2) x = m ↔ ¬ x ∣ m / 2 := by
  have hhpos : 0 < m / 2 :=
    Nat.div_pos (Nat.le_of_dvd hm heven) (by omega)
  have htwice : (m / 2) * 2 = m := Nat.div_mul_cancel heven
  constructor
  · intro hlcm hxh
    have : Nat.lcm (m / 2) x = m / 2 :=
      (Nat.lcm_eq_left_iff_dvd).mpr hxh
    omega
  · intro hxnot
    let L := Nat.lcm (m / 2) x
    have hhL : m / 2 ∣ L := Nat.dvd_lcm_left _ _
    have hLm : L ∣ m := Nat.lcm_dvd
      (by exact ⟨2, htwice.symm⟩) hxm
    obtain ⟨c, hc⟩ := hhL
    have hc2 : c ∣ 2 := by
      apply (Nat.mul_dvd_mul_iff_left hhpos).mp
      show (m / 2) * c ∣ (m / 2) * 2
      rw [← hc, htwice]
      exact hLm
    rcases (Nat.dvd_prime Nat.prime_two).mp hc2 with rfl | rfl
    · exfalso
      apply hxnot
      apply (Nat.lcm_eq_left_iff_dvd).mp
      simpa [L] using hc
    · simpa [L, htwice] using hc

theorem exceptionalCycleType_lcm_dvd_lcmUpto {r : ℕ} {mu : Multiset ℕ}
    (hmu : mu ∈ cycleTypes r) : mu.lcm ∣ Nat.lcmUpto r := by
  rw [Multiset.lcm_dvd]
  intro j hj
  have hjle : j ≤ r := by
    have hjsum : j ≤ mu.sum := by
      have hs := congrArg Multiset.sum (Multiset.cons_erase hj)
      calc
        j ≤ j + (mu.erase j).sum := by omega
        _ = mu.sum := by simpa only [Multiset.sum_cons] using hs
    exact hjsum.trans (mem_cycleTypes.mp hmu).1
  exact Nat.dvd_lcmUpto (by have := (mem_cycleTypes.mp hmu).2 j hj; omega) hjle

theorem lcmUpto_dvd_half_of_next_two_pow_dvd {r m : ℕ}
    (hm : 0 < m) (hadm : Nat.lcmUpto r ∣ m)
    (hnext : 2 ^ (Nat.log 2 r + 1) ∣ m) :
    Nat.lcmUpto r ∣ m / 2 := by
  have h2m : 2 ∣ m := by
    have : 2 ∣ 2 ^ (Nat.log 2 r + 1) := dvd_pow_self 2 (by omega)
    exact this.trans hnext
  have hmhalf : m / 2 ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd hm h2m) (by omega)).ne'
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero r) hmhalf]
  intro p hp
  have hfacLm : (Nat.lcmUpto r).factorization p ≤ m.factorization p :=
    (Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero r) hm.ne').mpr hadm p hp
  have hfacdiv := congrArg (fun f : ℕ →₀ ℕ ↦ f p) (Nat.factorization_div h2m)
  by_cases hp2 : p = 2
  · subst p
    have hnextfac : Nat.log 2 r + 1 ≤ m.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hm.ne').mp hnext
    rw [Nat.factorization_lcmUpto r Nat.prime_two]
    rw [hfacdiv]
    change Nat.log 2 r ≤ m.factorization 2 - (2 : ℕ).factorization 2
    rw [Nat.prime_two.factorization_self]
    omega
  · have hfac2p : (2 : ℕ).factorization p = 0 := by
      rw [Nat.prime_two.factorization]
      simp [hp2]
    rw [hfacdiv]
    change (Nat.lcmUpto r).factorization p ≤
      m.factorization p - (2 : ℕ).factorization p
    rw [hfac2p]
    simpa using hfacLm

theorem cycleType_lcm_not_dvd_half_iff_logTwo_mem {r m : ℕ}
    (hr : 2 ≤ r) (_hm : 0 < m) (hadm : Nat.lcmUpto r ∣ m)
    (hnext : ¬ 2 ^ (Nat.log 2 r + 1) ∣ m)
    {mu : Multiset ℕ} (hmu : mu ∈ cycleTypes r) :
    ¬ mu.lcm ∣ m / 2 ↔ 2 ^ Nat.log 2 r ∈ mu := by
  let q := 2 ^ Nat.log 2 r
  have hqpos : 0 < q := by positivity
  have hqle : q ≤ r := Nat.pow_log_le_self 2 (by omega)
  have hrlt : r < 2 * q := by
    simpa [q, pow_succ, Nat.mul_comm] using
      Nat.lt_pow_succ_log_self (by omega : 1 < 2) r
  have hqL : q ∣ Nat.lcmUpto r := Nat.dvd_lcmUpto hqpos hqle
  have hqm : q ∣ m := hqL.trans hadm
  have h2q : 2 ∣ q := by
    have ha : 1 ≤ Nat.log 2 r :=
      Nat.le_log_of_pow_le (by omega) (by simpa using hr)
    exact dvd_pow_self 2 (by omega)
  have h2m : 2 ∣ m := h2q.trans hqm
  constructor
  · intro hlcm
    by_contra hqnot
    apply hlcm
    rw [Multiset.lcm_dvd]
    intro j hj
    by_contra hjhalf
    have hjle : j ≤ r := by
      have hjsum : j ≤ mu.sum := by
        have hs := congrArg Multiset.sum (Multiset.cons_erase hj)
        calc
          j ≤ j + (mu.erase j).sum := by omega
          _ = mu.sum := by simpa only [Multiset.sum_cons] using hs
      exact hjsum.trans (mem_cycleTypes.mp hmu).1
    have hjm : j ∣ m := by
      exact (Nat.dvd_lcmUpto
        (by have := (mem_cycleTypes.mp hmu).2 j hj; omega) hjle).trans hadm
    have hqj : q ∣ j :=
      pow_log_two_dvd_of_dvd_not_dvd_half hr hjm hqm hnext hjhalf
    obtain ⟨c, hc⟩ := hqj
    have hcpos : 0 < c := by
      by_contra hc0
      have hczero : c = 0 := by omega
      have : j = 0 := by
        calc
          j = q * c := hc
          _ = 0 := by simp [hczero]
      have := (mem_cycleTypes.mp hmu).2 j hj
      omega
    have hc_lt : c < 2 := by
      have hjlt : j < 2 * q := hjle.trans_lt hrlt
      rw [hc] at hjlt
      nlinarith
    have hc_one : c = 1 := by omega
    apply hqnot
    have hjeq : j = q := by
      calc
        j = q * c := hc
        _ = q := by simp [hc_one]
    simpa [q, hjeq] using hj
  · intro hqmem hlcm
    have hq_lcm : q ∣ mu.lcm := Multiset.dvd_lcm hqmem
    have hq_half : q ∣ m / 2 := hq_lcm.trans hlcm
    apply hnext
    have htwoq : 2 * q ∣ m := (Nat.dvd_div_iff_mul_dvd h2m).mp hq_half
    simpa [q, pow_succ, Nat.mul_comm] using htwoq

/-- Residual types whose adjoining two `(m/2)`-cycles has order `m`. -/
def exceptionalHalfResidualTypes (r m : ℕ) : Finset (Multiset ℕ) :=
  (cycleTypes r).filter fun mu ↦ Nat.lcm (m / 2) mu.lcm = m

@[simp] theorem mem_exceptionalHalfResidualTypes {r m : ℕ} {mu : Multiset ℕ} :
    mu ∈ exceptionalHalfResidualTypes r m ↔
      mu ∈ cycleTypes r ∧ Nat.lcm (m / 2) mu.lcm = m := by
  simp [exceptionalHalfResidualTypes]

theorem exceptionalHalfResidualTypes_eq {r m : ℕ} (hrhalf : r < m / 2)
    (hadm : Nat.lcmUpto r ∣ m) :
    exceptionalHalfResidualTypes r m =
      if r ≤ 1 ∨ 2 ^ (Nat.log 2 r + 1) ∣ m then ∅
      else logTwoCycleTypes r := by
  classical
  have hmhalf : 0 < m / 2 := hrhalf.trans_le' (Nat.zero_le r)
  have hm : 0 < m := (Nat.div_le_self m 2).trans_lt' hmhalf
  by_cases hrsmall : r ≤ 1
  · rw [if_pos (Or.inl hrsmall)]
    ext mu
    constructor
    · intro hmu
      exfalso
      rw [mem_exceptionalHalfResidualTypes] at hmu
      have hmuzero : mu = 0 := by
        apply Multiset.eq_zero_of_forall_notMem
        intro j hj
        have hjtwo := (mem_cycleTypes.mp hmu.1).2 j hj
        have hjle : j ≤ mu.sum := by
          have hs := congrArg Multiset.sum (Multiset.cons_erase hj)
          calc
            j ≤ j + (mu.erase j).sum := by omega
            _ = mu.sum := by simpa only [Multiset.sum_cons] using hs
        have hsum := (mem_cycleTypes.mp hmu.1).1
        omega
      subst mu
      simp at hmu
      omega
    · intro h
      simp at h
  · have hr : 2 ≤ r := by omega
    by_cases hnext : 2 ^ (Nat.log 2 r + 1) ∣ m
    · rw [if_pos (Or.inr hnext)]
      ext mu
      constructor
      · intro hmu
        exfalso
        rw [mem_exceptionalHalfResidualTypes] at hmu
        have h2m : 2 ∣ m :=
          (dvd_pow_self 2 (by omega)).trans hnext
        have hmulhalf : mu.lcm ∣ m / 2 :=
          (exceptionalCycleType_lcm_dvd_lcmUpto hmu.1).trans
            (lcmUpto_dvd_half_of_next_two_pow_dvd hm hadm hnext)
        have := (lcm_half_eq_iff_not_dvd hm h2m
          ((exceptionalCycleType_lcm_dvd_lcmUpto hmu.1).trans hadm)).mp hmu.2
        exact this hmulhalf
      · intro h
        simp at h
    · rw [if_neg (by simp [hrsmall, hnext])]
      ext mu
      rw [mem_exceptionalHalfResidualTypes, mem_logTwoCycleTypes]
      constructor
      · rintro ⟨hmu, horder⟩
        refine ⟨hmu, ?_⟩
        have hqle : 2 ^ Nat.log 2 r ≤ r := Nat.pow_log_le_self 2 (by omega)
        have hqpos : 0 < 2 ^ Nat.log 2 r := by positivity
        have hqm : 2 ^ Nat.log 2 r ∣ m :=
          (Nat.dvd_lcmUpto (by omega) hqle).trans hadm
        have h2m : 2 ∣ m := by
          have ha : 1 ≤ Nat.log 2 r :=
            Nat.le_log_of_pow_le (by omega) (by simpa using hr)
          exact (dvd_pow_self 2 (by omega)).trans hqm
        have hnot : ¬ mu.lcm ∣ m / 2 :=
          (lcm_half_eq_iff_not_dvd hm h2m
            ((exceptionalCycleType_lcm_dvd_lcmUpto hmu).trans hadm)).mp horder
        exact (cycleType_lcm_not_dvd_half_iff_logTwo_mem hr hm hadm hnext hmu).mp hnot
      · rintro ⟨hmu, hqmem⟩
        refine ⟨hmu, ?_⟩
        have hqle : 2 ^ Nat.log 2 r ≤ r := Nat.pow_log_le_self 2 (by omega)
        have hqpos : 0 < 2 ^ Nat.log 2 r := by positivity
        have hqm : 2 ^ Nat.log 2 r ∣ m :=
          (Nat.dvd_lcmUpto (by omega) hqle).trans hadm
        have h2m : 2 ∣ m := by
          have ha : 1 ≤ Nat.log 2 r :=
            Nat.le_log_of_pow_le (by omega) (by simpa using hr)
          exact (dvd_pow_self 2 (by omega)).trans hqm
        apply (lcm_half_eq_iff_not_dvd hm h2m
          ((exceptionalCycleType_lcm_dvd_lcmUpto hmu).trans hadm)).mpr
        exact (cycleType_lcm_not_dvd_half_iff_logTwo_mem hr hm hadm hnext hmu).mpr hqmem

theorem cycleDenominator_cons_two_equal_long {r h : ℕ} {mu : Multiset ℕ}
    (hmu : mu ∈ cycleTypes r) (hrh : r < h) :
    cycleDenominator (2 * h + r) (h ::ₘ h ::ₘ mu) =
      2 * h ^ 2 * cycleDenominator r mu := by
  classical
  have hhnot : h ∉ mu := not_mem_cycleType_of_sum_lt hmu hrh
  have hcount : mu.count h = 0 := Multiset.count_eq_zero.mpr hhnot
  have hsum : mu.sum ≤ r := (mem_cycleTypes.mp hmu).1
  simp only [cycleDenominator, Multiset.sum_cons, Multiset.prod_cons,
    Multiset.toFinset_cons]
  have hfixed : 2 * h + r - (h + (h + mu.sum)) = r - mu.sum := by omega
  rw [hfixed]
  have hcounts :
      ∏ j ∈ mu.toFinset, (Multiset.count j (h ::ₘ h ::ₘ mu)).factorial =
        ∏ j ∈ mu.toFinset, (mu.count j).factorial := by
    apply Finset.prod_congr rfl
    intro j hj
    have hjne : j ≠ h := by
      intro hjh
      subst j
      exact hhnot (Multiset.mem_toFinset.mp hj)
    simp [hjne]
  rw [Finset.insert_idem]
  rw [Finset.prod_insert (by simpa using hhnot)]
  simp only [Multiset.count_cons_self, hcount, zero_add]
  rw [hcounts]
  simp
  ring

theorem cycleWeightReal_cons_two_equal_long {r h : ℕ} {mu : Multiset ℕ}
    (hmu : mu ∈ cycleTypes r) (hrh : r < h) :
    cycleWeightReal (2 * h + r) (h ::ₘ h ::ₘ mu) =
      (1 / (2 * (h : ℝ) ^ 2)) * cycleWeightReal r mu := by
  rw [cycleWeightReal, cycleWeightReal,
    cycleDenominator_cons_two_equal_long hmu hrh]
  push_cast
  field_simp

/-- Exact cycle-index mass of the order-`m` types consisting of two
`m/2`-cycles and a residual type on `r` letters. -/
noncomputable def exceptionalHalfContribution (r m : ℕ) : ℝ :=
  ∑ mu ∈ exceptionalHalfResidualTypes r m,
    cycleWeightReal (m + r) (m / 2 ::ₘ m / 2 ::ₘ mu)

theorem exceptionalHalfContribution_eq_halfCycleCorrection {r m : ℕ}
    (hrhalf : r < m / 2) (hadm : Nat.lcmUpto r ∣ m) :
    exceptionalHalfContribution r m = halfCycleCorrection (m + r) r := by
  classical
  have hmhalf : 0 < m / 2 := hrhalf.trans_le' (Nat.zero_le r)
  have hm : 0 < m := (Nat.div_le_self m 2).trans_lt' hmhalf
  have hsub : m + r - r = m := Nat.add_sub_cancel_right m r
  by_cases hzero : r ≤ 1 ∨ 2 ^ (Nat.log 2 r + 1) ∣ m
  · rw [exceptionalHalfContribution, exceptionalHalfResidualTypes_eq hrhalf hadm,
      if_pos hzero]
    simp [halfCycleCorrection, hzero, hsub]
  · have hr : 2 ≤ r := by omega
    have hnext : ¬ 2 ^ (Nat.log 2 r + 1) ∣ m := by tauto
    have hqle : 2 ^ Nat.log 2 r ≤ r := Nat.pow_log_le_self 2 (by omega)
    have hqpos : 0 < 2 ^ Nat.log 2 r := by positivity
    have hqm : 2 ^ Nat.log 2 r ∣ m :=
      (Nat.dvd_lcmUpto (by omega) hqle).trans hadm
    have h2m : 2 ∣ m := by
      have ha : 1 ≤ Nat.log 2 r :=
        Nat.le_log_of_pow_le (by omega) (by simpa using hr)
      exact (dvd_pow_self 2 (by omega)).trans hqm
    have htwice : 2 * (m / 2) = m := by
      simpa [Nat.mul_comm] using Nat.div_mul_cancel h2m
    rw [exceptionalHalfContribution, exceptionalHalfResidualTypes_eq hrhalf hadm,
      if_neg hzero]
    calc
      ∑ mu ∈ logTwoCycleTypes r,
          cycleWeightReal (m + r) (m / 2 ::ₘ m / 2 ::ₘ mu) =
          ∑ mu ∈ logTwoCycleTypes r,
            (1 / (2 * ((m / 2 : ℕ) : ℝ) ^ 2)) * cycleWeightReal r mu := by
        apply Finset.sum_congr rfl
        intro mu hmu
        have hw := cycleWeightReal_cons_two_equal_long
          (mem_logTwoCycleTypes.mp hmu).1 hrhalf
        rw [htwice] at hw
        exact hw
      _ = (1 / (2 * ((m / 2 : ℕ) : ℝ) ^ 2)) *
          (1 / ((2 ^ Nat.log 2 r : ℕ) : ℝ)) := by
        rw [← Finset.mul_sum, sum_logTwoCycleTypes_cycleWeightReal hr]
      _ = 2 / (((2 ^ Nat.log 2 r : ℕ) : ℝ) * (m : ℝ) ^ 2) := by
        have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
        have hhalfreal : (0 : ℝ) < (m / 2 : ℕ) := by exact_mod_cast hmhalf
        have hcast : (2 : ℝ) * (m / 2 : ℕ) = m := by exact_mod_cast htwice
        field_simp
        nlinarith
      _ = halfCycleCorrection (m + r) r := by
        rw [halfCycleCorrection]
        simp only [hsub]
        rw [if_neg hzero]

/-! ### Upstream module `ErdosProblems/Erdos1161/CycleRecursion.lean` -/

/-!
# Distinguished-cycle recursion for Erdős Problem 1161

This file records the finite counting form of the standard ``expose the
cycle through a distinguished letter'' argument.  The complete cycle type
includes the fixed points (parts of size one).  Marking one part of a
complete type and then deleting it is the exact finite version of exposing
that cycle.  No probability space is needed.
-/

/-- Add the omitted one-cycles to Mathlib's nontrivial `cycleType`. -/
def completeCycleType (n : ℕ) (mu : Multiset ℕ) : Multiset ℕ :=
  mu + Multiset.replicate (n - mu.sum) 1

/-- Denominator of the cycle-index weight when *all* cycles, including
fixed points, are recorded. -/
def completeCycleDenominator (mu : Multiset ℕ) : ℕ :=
  mu.prod * ∏ j ∈ mu.toFinset, (mu.count j).factorial

/-- The complete cycle-index weight. -/
def completeCycleWeight (mu : Multiset ℕ) : ℚ :=
  1 / (completeCycleDenominator mu : ℚ)

@[simp]
theorem sum_completeCycleType {n : ℕ} {mu : Multiset ℕ}
    (hmu : mu ∈ cycleTypes n) : (completeCycleType n mu).sum = n := by
  rw [mem_cycleTypes] at hmu
  simp [completeCycleType, Nat.add_sub_of_le hmu.1]

theorem completeCycleDenominator_cons (j : ℕ) (mu : Multiset ℕ) :
    completeCycleDenominator (j ::ₘ mu) =
      j * (mu.count j + 1) * completeCycleDenominator mu := by
  classical
  unfold completeCycleDenominator
  by_cases hj : j ∈ mu
  · have hjf : j ∈ mu.toFinset := by simpa
    rw [Multiset.toFinset_cons, Finset.insert_eq_of_mem hjf]
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hjf]
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hjf]
    simp only [Multiset.prod_cons, Multiset.count_cons_self]
    have hcounts : ∀ a ∈ mu.toFinset \ {j},
        (j ::ₘ mu).count a = mu.count a := by
      intro a ha
      exact Multiset.count_cons_of_ne (by
        simpa using (Finset.mem_sdiff.mp ha).2) mu
    rw [Finset.prod_congr rfl fun a ha ↦ congrArg Nat.factorial (hcounts a ha)]
    rw [Nat.factorial_succ]
    ring
  · have hjf : j ∉ mu.toFinset := by simpa
    rw [Multiset.toFinset_cons, Finset.prod_insert hjf]
    simp only [Multiset.prod_cons, Multiset.count_cons_self,
      Multiset.count_eq_zero.mpr hj, zero_add]
    have hcounts : ∀ a ∈ mu.toFinset, (j ::ₘ mu).count a = mu.count a := by
      intro a ha
      exact Multiset.count_cons_of_ne (by
        intro h
        subst a
        exact hjf ha) mu
    rw [Finset.prod_congr rfl fun a ha ↦ congrArg Nat.factorial (hcounts a ha)]
    norm_num
    ring

theorem completeCycleDenominator_add_ones (mu : Multiset ℕ) (k : ℕ)
    (hone : 1 ∉ mu) :
    completeCycleDenominator (mu + Multiset.replicate k 1) =
      k.factorial * completeCycleDenominator mu := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Multiset.replicate_succ, Multiset.add_cons]
      rw [completeCycleDenominator_cons, ih]
      have hcount : (mu + Multiset.replicate k 1).count 1 = k := by
        simp [Multiset.count_eq_zero.mpr hone]
      rw [hcount, Nat.factorial_succ]
      ring

theorem completeCycleDenominator_completeCycleType {n : ℕ}
    {mu : Multiset ℕ} (hmu : mu ∈ cycleTypes n) :
    completeCycleDenominator (completeCycleType n mu) =
      cycleDenominator n mu := by
  have hone : 1 ∉ mu := by
    intro h
    have := (mem_cycleTypes.mp hmu).2 1 h
    omega
  rw [completeCycleType, completeCycleDenominator_add_ones mu (n - mu.sum) hone]
  unfold cycleDenominator completeCycleDenominator
  ring

theorem completeCycleWeight_completeCycleType {n : ℕ}
    {mu : Multiset ℕ} (hmu : mu ∈ cycleTypes n) :
    completeCycleWeight (completeCycleType n mu) = cycleWeight n mu := by
  rw [completeCycleWeight, cycleWeight,
    completeCycleDenominator_completeCycleType hmu]

theorem completeCycleDenominator_eq_mul_erase {j : ℕ} {mu : Multiset ℕ}
    (hj : j ∈ mu) :
    completeCycleDenominator mu =
      j * mu.count j * completeCycleDenominator (mu.erase j) := by
  nth_rewrite 1 [← Multiset.cons_erase hj]
  rw [completeCycleDenominator_cons]
  have hc : 0 < mu.count j := Multiset.count_pos.mpr hj
  rw [Multiset.count_erase_self, Nat.sub_add_cancel hc]

theorem completeCycleWeight_erase {j : ℕ} {mu : Multiset ℕ}
    (hj : j ∈ mu) (hpos : ∀ a ∈ mu, 0 < a) :
    completeCycleWeight (mu.erase j) =
      (j * mu.count j : ℕ) * completeCycleWeight mu := by
  have hden := completeCycleDenominator_eq_mul_erase hj
  have herase_pos : 0 < completeCycleDenominator (mu.erase j) := by
    unfold completeCycleDenominator
    have hprod : 0 < (mu.erase j).prod := by
      apply Multiset.prod_pos
      intro a ha
      exact hpos a (Multiset.mem_of_mem_erase ha)
    positivity
  have hcount : 0 < mu.count j := Multiset.count_pos.mpr hj
  unfold completeCycleWeight
  rw [hden, Nat.cast_mul, Nat.cast_mul]
  have hjpos := hpos j hj
  have hjne : (j : ℚ) ≠ 0 := by exact_mod_cast hjpos.ne'
  have hcne : (mu.count j : ℚ) ≠ 0 := by exact_mod_cast hcount.ne'
  have hene : (completeCycleDenominator (mu.erase j) : ℚ) ≠ 0 := by
    exact_mod_cast herase_pos.ne'
  push_cast
  field_simp

/-- Marking a distinguished cycle: the sum of the weights obtained by
deleting one cycle of each occurring length is `n` times the original
weight.  Multiplicities are exactly absorbed by the factorial in the cycle
index denominator. -/
theorem sum_completeCycleWeight_erase (mu : Multiset ℕ)
    (hpos : ∀ a ∈ mu, 0 < a) :
    ∑ j ∈ mu.toFinset, completeCycleWeight (mu.erase j) =
      (mu.sum : ℚ) * completeCycleWeight mu := by
  calc
    ∑ j ∈ mu.toFinset, completeCycleWeight (mu.erase j) =
        ∑ j ∈ mu.toFinset,
          ((j * mu.count j : ℕ) : ℚ) * completeCycleWeight mu := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [completeCycleWeight_erase (by simpa using hj) hpos]
    _ = (∑ j ∈ mu.toFinset, ((j * mu.count j : ℕ) : ℚ)) *
          completeCycleWeight mu := by
            rw [Finset.sum_mul]
    _ = (mu.sum : ℚ) * completeCycleWeight mu := by
          have hsum : ∑ j ∈ mu.toFinset, j * mu.count j = mu.sum := by
            have h := (Finset.sum_multiset_map_count mu id).symm
            simp only [id_eq, nsmul_eq_mul, Nat.cast_id, mul_comm] at h
            simpa only [Multiset.map_id'] using h
          rw [show (∑ j ∈ mu.toFinset,
              ((j * mu.count j : ℕ) : ℚ)) = (mu.sum : ℚ) by
                exact_mod_cast hsum]

/-! ## The exact first-cycle recurrence on complete cycle types -/

/-- Total cycle-index mass of partitions of `n` satisfying `A`.

Every positive partition is a complete cycle type of a permutation.  Thus
this is the probability of the cycle-type event `A`; the bridge to the
actual permutation count is proved below. -/
def completeCycleTypeMass (n : ℕ) (A : Multiset ℕ → Prop)
    [DecidablePred A] : ℚ :=
  ∑ p : Nat.Partition n,
    if A p.parts then completeCycleWeight p.parts else 0

/-- Exact distinguished-cycle decomposition for an arbitrary predicate on
complete cycle types.  On the right, `j` is the length of the exposed
cycle and `q` is the complete type of the remaining `n-j` letters. -/
theorem completeCycleTypeMass_recursion (n : ℕ)
    (A : Multiset ℕ → Prop) [DecidablePred A] :
    (n : ℚ) * completeCycleTypeMass n A =
      ∑ j ∈ Finset.Icc 1 n, ∑ q : Nat.Partition (n - j),
        if A (j ::ₘ q.parts) then completeCycleWeight q.parts else 0 := by
  classical
  calc
    (n : ℚ) * completeCycleTypeMass n A =
        ∑ p : Nat.Partition n, (n : ℚ) *
          (if A p.parts then completeCycleWeight p.parts else 0) := by
            simp [completeCycleTypeMass, Finset.mul_sum]
    _ = ∑ p : Nat.Partition n, ∑ j ∈ Finset.Icc 1 n,
          if j ∈ p.parts then
            (if A p.parts then completeCycleWeight (p.parts.erase j) else 0)
          else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      by_cases hA : A p.parts
      · simp only [hA, if_true]
        rw [← Finset.sum_filter]
        have hfilter :
            (Finset.Icc 1 n).filter (fun j ↦ j ∈ p.parts) = p.parts.toFinset := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_Icc, Multiset.mem_toFinset]
          constructor
          · exact fun h ↦ h.2
          · intro hj
            exact ⟨⟨p.parts_pos hj,
              (Multiset.le_sum_of_mem hj).trans_eq p.parts_sum⟩, hj⟩
        rw [hfilter]
        rw [show (n : ℚ) = (p.parts.sum : ℚ) by
          exact_mod_cast p.parts_sum.symm]
        exact (sum_completeCycleWeight_erase p.parts
          (fun a ha ↦ p.parts_pos ha)).symm
      · simp [hA]
    _ = ∑ j ∈ Finset.Icc 1 n, ∑ p : Nat.Partition n,
          if j ∈ p.parts then
            (if A p.parts then completeCycleWeight (p.parts.erase j) else 0)
          else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ j ∈ Finset.Icc 1 n,
          ∑ p : {p : Nat.Partition n // j ∈ p.parts},
            if A p.1.parts then completeCycleWeight (p.1.parts.erase j) else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [← Finset.sum_filter]
      rw [← Finset.sum_subtype_eq_sum_filter]
      simp
    _ = ∑ j ∈ Finset.Icc 1 n, ∑ q : Nat.Partition (n - j),
          if A (j ::ₘ q.parts) then completeCycleWeight q.parts else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_Icc.mp hj
      apply Fintype.sum_equiv
        (Nat.Partition.partitionWithPartEquiv hj'.1 hj'.2)
      intro p
      rw [Nat.Partition.partitionWithPartEquiv_apply_parts]
      rw [Multiset.cons_erase p.2]

/-! ## Identifying complete types with integer partitions -/

/-- Delete the parts of size one from an integer partition. -/
def nontrivialParts {n : ℕ} (p : Nat.Partition n) : Multiset ℕ :=
  p.parts.filter (2 ≤ ·)

theorem nontrivialParts_mem_cycleTypes {n : ℕ} (p : Nat.Partition n) :
    nontrivialParts p ∈ cycleTypes n := by
  rw [mem_cycleTypes]
  constructor
  · have hsplit := Multiset.filter_add_not (2 ≤ ·) p.parts
    have hs := congrArg Multiset.sum hsplit
    simp only [Multiset.sum_add] at hs
    rw [p.parts_sum] at hs
    dsimp [nontrivialParts]
    omega
  · intro a ha
    exact (Multiset.mem_filter.mp ha).2

theorem filter_not_two_le_eq_replicate_one {n : ℕ} (p : Nat.Partition n) :
    p.parts.filter (fun a ↦ ¬ 2 ≤ a) =
      Multiset.replicate (p.parts.count 1) 1 := by
  ext a
  by_cases ha1 : a = 1
  · subst a
    simp
  · by_cases ha0 : a = 0
    · subst a
      have hzero : 0 ∉ p.parts := by
        intro h
        exact (Nat.not_lt_zero 0) (p.parts_pos h)
      simp [Multiset.count_eq_zero.mpr hzero, Multiset.count_replicate]
    · have htwo : 2 ≤ a := by omega
      simp only [Multiset.count_filter, Multiset.count_replicate]
      rw [if_neg (not_not.mpr htwo), if_neg (fun h ↦ ha1 h.symm)]

theorem sum_nontrivialParts_add_count_one {n : ℕ} (p : Nat.Partition n) :
    (nontrivialParts p).sum + p.parts.count 1 = n := by
  have hsplit := Multiset.filter_add_not (2 ≤ ·) p.parts
  have hs := congrArg Multiset.sum hsplit
  rw [filter_not_two_le_eq_replicate_one] at hs
  simpa [nontrivialParts, p.parts_sum] using hs

theorem completeCycleType_nontrivialParts {n : ℕ} (p : Nat.Partition n) :
    completeCycleType n (nontrivialParts p) = p.parts := by
  unfold completeCycleType
  have hcount : n - (nontrivialParts p).sum = p.parts.count 1 := by
    have hs := sum_nontrivialParts_add_count_one p
    omega
  rw [hcount, ← filter_not_two_le_eq_replicate_one p]
  exact Multiset.filter_add_not (2 ≤ ·) p.parts

/-- Valid nontrivial cycle types on `n` letters are equivalent to the
integer partitions of `n`, by adding/removing the omitted one-cycles. -/
def cycleTypesEquivPartitions (n : ℕ) :
    {mu : Multiset ℕ // mu ∈ cycleTypes n} ≃ Nat.Partition n where
  toFun mu :=
    ⟨completeCycleType n mu.1,
      by
        intro a ha
        rw [completeCycleType, Multiset.mem_add] at ha
        rcases ha with ha | ha
        · exact (mem_cycleTypes.mp mu.2).2 a ha |>.trans' (by omega)
        · rw [Multiset.mem_replicate] at ha
          omega,
      sum_completeCycleType mu.2⟩
  invFun p := ⟨nontrivialParts p, nontrivialParts_mem_cycleTypes p⟩
  left_inv mu := by
    apply Subtype.ext
    dsimp [nontrivialParts]
    rw [completeCycleType, Multiset.filter_add]
    have hself : mu.1.filter (2 ≤ ·) = mu.1 :=
      Multiset.filter_eq_self.mpr (mem_cycleTypes.mp mu.2).2
    rw [hself]
    have hones : (Multiset.replicate (n - mu.1.sum) 1).filter (2 ≤ ·) = 0 := by
      apply Multiset.filter_eq_nil.mpr
      intro a ha
      rw [Multiset.mem_replicate] at ha
      omega
    rw [hones, add_zero]
  right_inv p := by
    apply Nat.Partition.ext
    exact completeCycleType_nontrivialParts p

theorem completeCycleTypeMass_eq_sum_cycleTypes (n : ℕ)
    (A : Multiset ℕ → Prop) [DecidablePred A] :
    completeCycleTypeMass n A =
      ∑ mu ∈ cycleTypes n,
        if A (completeCycleType n mu) then cycleWeight n mu else 0 := by
  classical
  have heq :
      (∑ mu : {mu : Multiset ℕ // mu ∈ cycleTypes n},
        if A (completeCycleType n mu.1) then cycleWeight n mu.1 else 0) =
      completeCycleTypeMass n A := by
    apply Fintype.sum_equiv (cycleTypesEquivPartitions n)
    intro mu
    simp only [cycleTypesEquivPartitions]
    by_cases hA : A (completeCycleType n mu.1)
    · simp [hA, completeCycleWeight_completeCycleType mu.2]
    · simp [hA]
  rw [← heq]
  have hatt :
      (Finset.univ : Finset {mu : Multiset ℕ // mu ∈ cycleTypes n}) =
        (cycleTypes n).attach := by
    ext mu
    simp
  rw [hatt]
  exact Finset.sum_attach (cycleTypes n)
    (fun mu ↦ if A (completeCycleType n mu) then cycleWeight n mu else 0)

theorem completeCycleTypeMass_eq_cycleTypeEventProbability (n : ℕ)
    (A : Multiset ℕ → Prop) [DecidablePred A] :
    completeCycleTypeMass n A =
      (cycleTypeEventCount n (fun mu ↦ A (completeCycleType n mu)) : ℚ) /
        (n.factorial : ℚ) := by
  rw [cycleTypeEventProbability_eq_sum_cycleWeight]
  rw [completeCycleTypeMass_eq_sum_cycleTypes]
  rw [← Finset.sum_filter]
  simp [cycleTypeEventTypes]

/-! ### Upstream module `ErdosProblems/Erdos285/Dispersion.lean` -/

/-!
# Martin's modular-inverse dispersion lemma

This file formalizes the modular inverse dispersion estimate used in Greg
Martin's proof of Erdős Problem 285.  The formulation follows Lemma 10 of the
published version of *Denser Egyptian fractions* (Lemma 11 in the arXiv
version).  The distance to the nearest integer is represented by the absolute
value of `ZMod.valMinAbs`.
-/

namespace Erdos285.Dispersion

open _root_.Filter _root_.Finset _root_.Real
noncomputable section

lemma factorial_card_le_prod_of_one_le (s : Finset ℕ)
    (hs : ∀ x ∈ s, 1 ≤ x) :
    Nat.factorial s.card ≤ ∏ x ∈ s, x := by
  let f : Fin s.card ↪o ℕ := s.orderEmbOfFin rfl
  have hidx : ∀ i : ℕ, ∀ hi : i < s.card, i + 1 ≤ f ⟨i, hi⟩ := by
    intro i hi
    induction i with
    | zero =>
        have hmem : f ⟨0, hi⟩ ∈ s := by simp [f]
        simpa [f] using hs (f ⟨0, hi⟩) hmem
    | succ i ih =>
        have hi' : i < s.card := Nat.lt_of_succ_lt hi
        have hprev : i + 1 ≤ f ⟨i, hi'⟩ := ih hi'
        have hlt : f ⟨i, hi'⟩ < f ⟨i + 1, hi⟩ :=
          f.strictMono (Nat.lt_succ_self i)
        exact le_trans (Nat.succ_le_succ hprev) (Nat.succ_le_of_lt hlt)
  have hprod : (∏ i : Fin s.card, (i.1 + 1)) ≤ ∏ i : Fin s.card, f i := by
    exact Finset.prod_le_prod' fun i _ ↦ hidx i.1 i.2
  have hleft : (∏ i : Fin s.card, (i.1 + 1)) = Nat.factorial s.card := by
    calc
      (∏ i : Fin s.card, (i.1 + 1)) = ∏ i ∈ Finset.range s.card, (i + 1) := by
        simpa using (Fin.prod_univ_eq_prod_range (fun i : ℕ ↦ i + 1) s.card)
      _ = Nat.factorial s.card := Finset.prod_range_add_one_eq_factorial s.card
  have hright : (∏ i : Fin s.card, f i) = ∏ x ∈ s, x := by
    calc
      (∏ i : Fin s.card, f i) =
          ∏ x ∈ Finset.map (s.orderEmbOfFin rfl).toEmbedding Finset.univ, x := by
        symm
        simpa [f] using
          (Finset.prod_map (s := Finset.univ)
            (e := (s.orderEmbOfFin rfl).toEmbedding) (f := fun x : ℕ ↦ x))
      _ = ∏ x ∈ s, x := by rw [Finset.map_orderEmbOfFin_univ (s := s) (h := rfl)]
  exact hleft ▸ hright ▸ hprod

lemma factorial_card_primeFactors_le (m : ℕ) (hm : m ≠ 0) :
    Nat.factorial m.primeFactors.card ≤ m := by
  refine (factorial_card_le_prod_of_one_le m.primeFactors ?_).trans ?_
  · intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).one_le
  · exact Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)

/-- The elementary maximal-order estimate for the number of distinct prime
factors, in precisely the uniform form used by Martin. -/
lemma eventually_primeFactors_card_lt_four_log_div_loglog :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → m < n ^ 2 →
      (m.primeFactors.card : ℝ) <
        4 * Real.log n / Real.log (Real.log n) := by
  have hloglog : Tendsto (fun n : ℕ ↦ Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hloglog.eventually (eventually_gt_atTop (16 : ℝ))] with n hn
  intro m hm hm_lt
  let r := m.primeFactors.card
  have hn2 : 2 ≤ n := by
    by_contra h
    have hnle : n ≤ 1 := by omega
    interval_cases n <;> norm_num at hn
  have hnR : (1 : ℝ) < n := by exact_mod_cast hn2
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hnR
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := lt_trans (by norm_num) hn
  by_contra hbound
  have hr_lower : 4 * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤ (r : ℝ) :=
    le_of_not_gt hbound
  have hr_pos : 0 < (r : ℝ) := lt_of_lt_of_le (by positivity) hr_lower
  have hlogll_le_half :
      Real.log (Real.log (Real.log (n : ℝ))) ≤
        Real.log (Real.log (n : ℝ)) / 2 := by
    let u := Real.log (Real.log (n : ℝ))
    have hu : 16 ≤ u := hn.le
    have hlogu : Real.log u ≤ u ^ ((1 : ℝ) / 2) / ((1 : ℝ) / 2) :=
      Real.log_le_rpow_div (by positivity) (by norm_num)
    have hsqrt : u ^ ((1 : ℝ) / 2) = Real.sqrt u := by
      rw [Real.sqrt_eq_rpow]
    have hsqrt_le : Real.sqrt u ≤ u / 4 := by
      rw [Real.sqrt_le_iff]
      constructor
      · positivity
      · have hu0 : 0 ≤ u := le_trans (by norm_num) hu
        nlinarith [sq_sqrt hu0]
    dsimp [u] at hlogu hsqrt hsqrt_le ⊢
    rw [hsqrt] at hlogu
    nlinarith
  have hlogr_lower :
      Real.log (Real.log (n : ℝ)) / 2 + 1 < Real.log (r : ℝ) := by
    have hfour_pos : (0 : ℝ) < 4 := by norm_num
    have hquot_pos : 0 < Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) :=
      div_pos hlogn_pos hll_pos
    have hlog_mono :
        Real.log (4 * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))) ≤
          Real.log (r : ℝ) :=
      Real.log_le_log (mul_pos hfour_pos hquot_pos) (by
        simpa [mul_div_assoc] using hr_lower)
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (ne_of_gt hquot_pos),
      Real.log_div (ne_of_gt hlogn_pos) (ne_of_gt hll_pos)] at hlog_mono
    have hlogfour : (1 : ℝ) < Real.log 4 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      exact (Real.exp_one_lt_d9).trans_le (by norm_num)
    linarith
  have hstirling :
      (r : ℝ) * Real.log r - r ≤ Real.log (Nat.factorial r : ℝ) := by
    have hr_nat : 0 < r := by exact_mod_cast hr_pos
    have h := Stirling.le_log_factorial_stirling hr_nat.ne'
    have hlogr_nonneg : 0 ≤ Real.log (r : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hr_nat)
    have hlogtwopi_nonneg : 0 ≤ Real.log (2 * Real.pi) :=
      Real.log_nonneg (by nlinarith [Real.pi_gt_three])
    nlinarith
  have hfact_le : Nat.factorial r ≤ m := factorial_card_primeFactors_le m hm.ne'
  have hlogfact_lt : Real.log (Nat.factorial r : ℝ) < 2 * Real.log n := by
    have hcast_fact : (Nat.factorial r : ℝ) ≤ m := by exact_mod_cast hfact_le
    have hcast_m : (m : ℝ) < (n : ℝ) ^ 2 := by exact_mod_cast hm_lt
    have hposfact : (0 : ℝ) < Nat.factorial r := by positivity
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hnpowR : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    calc
      Real.log (Nat.factorial r : ℝ) ≤ Real.log (m : ℝ) :=
        Real.log_le_log hposfact hcast_fact
      _ < Real.log ((n : ℝ) ^ 2) := Real.strictMonoOn_log hmR hnpowR hcast_m
      _ = 2 * Real.log n := by rw [Real.log_pow]; norm_num
  have hmain : 2 * Real.log (n : ℝ) < (r : ℝ) * Real.log r - r := by
    have hdiff : Real.log (Real.log (n : ℝ)) / 2 < Real.log (r : ℝ) - 1 := by
      linarith
    have := mul_lt_mul_of_pos_left hdiff hr_pos
    have hcancel :
        (r : ℝ) * (Real.log (Real.log (n : ℝ)) / 2) ≥
          2 * Real.log (n : ℝ) := by
      have := mul_le_mul_of_nonneg_right hr_lower (le_of_lt (half_pos hll_pos))
      field_simp [hll_pos.ne'] at this ⊢
      nlinarith
    nlinarith
  linarith

end

end Erdos285.Dispersion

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

open _root_.Real in
lemma _root_.Real.le_rpow_self_of_one_le {x r : ℝ} (hx : 1 ≤ x) (hr : 1 ≤ r) :
    x ≤ x ^ r :=
  self_le_rpow_of_one_le hx hr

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

theorem tendsto_log_log_coe_at_top : Tendsto (fun x : ℕ => log (log (x : ℝ))) atTop atTop :=
  tendsto_log_atTop.comp tendsto_log_coe_at_top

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

theorem prime_counting_eq_card_primes {x : ℕ} :
    π x = ((Finset.Icc 1 x).filter Nat.Prime).card := by
  rw [Nat.primeCounting, ← Nat.primesBelow_card_eq_primeCounting' (x + 1)]
  congr 1
  ext p
  simp only [Nat.primesBelow, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc,
    Nat.lt_succ_iff, and_assoc]
  constructor
  · rintro ⟨hp1, hp2⟩
    exact ⟨hp2.one_le, hp1, hp2⟩
  · rintro ⟨hp1, hp2, hp3⟩
    exact ⟨hp2, hp3⟩

def partial_euler_product (n : ℕ) : ℝ :=
  ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (1 - (p : ℝ)⁻¹)⁻¹

theorem partial_euler_trivial_lower_bound {n : ℕ} : 1 ≤ partial_euler_product n := by
  refine Finset.one_le_prod ?_
  intro p hp
  simp only [mem_filter] at hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.2.one_lt
  have hpos : 0 < 1 - (p : ℝ)⁻¹ := sub_pos_of_lt (inv_lt_one_of_one_lt₀ hp1)
  exact (one_le_inv₀ hpos).2 (by nlinarith [inv_nonneg.2 (show 0 ≤ (p : ℝ) by positivity)])

theorem trivial_divisor_bound {n : ℕ} : (ArithmeticFunction.sigma 0 n : ℝ) ≤ n := by
  exact_mod_cast (show ArithmeticFunction.sigma 0 n ≤ n by
    rw [ArithmeticFunction.sigma_zero_apply]
    exact Nat.card_divisors_le_self n)

theorem my_mul_thing : ∀ {n : ℕ}, (0 : ℝ) ≤ (n - 1) * n
  | 0 => by norm_num
  | n + 1 => by
      simpa using (show (0 : ℝ) ≤ (n : ℝ) * (n + 1) by positivity)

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

lemma exp_sub_mul {x c : ℝ} {hc : 0 ≤ c} : c - c * log c ≤ exp x - c * x := by
  rcases eq_or_lt_of_le hc with rfl | hc
  · simp [(Real.exp_pos _).le]
  suffices hmain : Real.exp (Real.log c) - c * Real.log c ≤ Real.exp x - c * x by
    rwa [Real.exp_log hc] at hmain
  have h₁ : Differentiable ℝ (fun x ↦ Real.exp x - c * x) :=
    Real.differentiable_exp.sub (differentiable_id.const_mul _)
  have h₂ : ∀ t, deriv (fun y ↦ Real.exp y - c * y) t = Real.exp t - c := by
    intro t
    change deriv (Real.exp - fun y : ℝ ↦ c * y) t = Real.exp t - c
    simpa using ((Real.hasDerivAt_exp t).sub ((hasDerivAt_id t).const_mul c)).deriv
  cases le_total (Real.log c) x with
  | inl hx =>
      have hmono : MonotoneOn (fun y ↦ Real.exp y - c * y) (Icc (Real.log c) x) :=
        monotoneOn_of_deriv_nonneg (convex_Icc (Real.log c) x) h₁.continuous.continuousOn
          h₁.differentiableOn fun y hy => by
            rw [interior_Icc] at hy
            rw [h₂, sub_nonneg, ← Real.log_le_iff_le_exp hc]
            exact hy.1.le
      exact hmono (left_mem_Icc.2 hx) (right_mem_Icc.2 hx) hx
  | inr hx =>
      have hanti : AntitoneOn (fun y ↦ Real.exp y - c * y) (Icc x (Real.log c)) :=
        antitoneOn_of_deriv_nonpos (convex_Icc x (Real.log c)) h₁.continuous.continuousOn
          h₁.differentiableOn fun y hy => by
            rw [interior_Icc] at hy
            rw [h₂, sub_nonpos, ← Real.le_log_iff_exp_le hc]
            exact hy.2.le
      exact hanti (left_mem_Icc.2 hx) (right_mem_Icc.2 hx) hx

lemma div_bound_aux1 (n : ℝ) (r : ℕ) (K : ℝ) (h1 : 2 ^ K ≤ n) (h2 : 0 < K) :
  (r : ℝ) + 1 ≤ n ^ ((r : ℝ) / K) := by
  transitivity (2 : ℝ) ^ (r : ℝ)
  · have hpow : (1 + (1 : ℝ)) ^ r = (2 : ℝ) ^ (r : ℝ) := by
      norm_num
    rw [← hpow, add_comm]
    simpa using (one_add_mul_le_pow (a := (1 : ℝ)) (by norm_num : -2 ≤ (1 : ℝ)) r)
  · have hnonneg : 0 ≤ (2 : ℝ) ^ K := by
      positivity
    refine le_trans ?_ (Real.rpow_le_rpow hnonneg h1 ?_)
    · rw [← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)), mul_div_cancel₀ _ h2.ne']
    · exact div_nonneg (Nat.cast_nonneg _) h2.le

lemma bernoulli_aux (x : ℝ) : x + 1 / 2 ≤ 2 ^ x := by
  have h : (0 : ℝ) < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  have h₁ :
      1 / Real.log 2 - 1 / Real.log 2 * Real.log (1 / Real.log 2) ≤
        Real.exp (Real.log 2 * x) - 1 / Real.log 2 * (Real.log 2 * x) := by
    apply exp_sub_mul
    simp only [one_div, inv_nonneg]
    exact h.le
  rw [Real.rpow_def_of_pos zero_lt_two, ← le_sub_iff_add_le']
  rw [← mul_assoc, div_mul_cancel₀ _ h.ne', one_mul] at h₁
  apply le_trans ?_ h₁
  rw [one_div (Real.log 2), Real.log_inv]
  simp only [one_div, mul_neg, sub_neg_eq_add]
  suffices h2 : Real.log 2 / 2 - 1 ≤ Real.log (Real.log 2) by
    field_simp [h]
    linarith
  transitivity (-1 / 2 : ℝ)
  · linarith [Real.log_two_lt_d9]
  · have hlog : (-1 : ℝ) ≤ 2 * Real.log (Real.log 2) := by
      simpa [Real.log_rpow h] using
        (Real.le_log_iff_exp_le (Real.rpow_pos_of_pos h _)).2 (by
          apply Real.exp_neg_one_lt_d9.le.trans
          apply le_trans _ (Real.rpow_le_rpow (by positivity) Real.log_two_gt_d9.le zero_le_two)
          · rw [Real.rpow_two]
            norm_num)
    nlinarith

lemma div_bound_aux2 (n : ℝ) (r : ℕ) (K : ℝ) (h1 : 2 ≤ n) (h2 : 2 ≤ K) :
  (r : ℝ) + 1 ≤ n ^ ((r : ℝ) / K) * K := by
  have h4 : ((r : ℝ) + 1) / K ≤ 2 ^ ((r : ℝ) / K) := by
    transitivity (r : ℝ) / K + 1 / 2
    · rw [add_div]
      simp only [one_div, add_le_add_iff_left]
      exact (inv_le_inv₀ (by positivity) (by positivity)).2 h2
    · exact bernoulli_aux _
  have hK0 : 0 < K := by
    positivity
  transitivity (2 : ℝ) ^ ((r : ℝ) / K) * K
  · rwa [← div_le_iff₀ hK0]
  · apply mul_le_mul_of_nonneg_right _ hK0.le
    exact Real.rpow_le_rpow (by positivity) h1 (div_nonneg (Nat.cast_nonneg _) hK0.le)

lemma divisor_function_exact {n : ℕ} :
  n ≠ 0 → ArithmeticFunction.sigma 0 n = n.factorization.prod (fun _ k ↦ k + 1) := by
  intro hn
  change ArithmeticFunction.sigma 0 n = n.primeFactors.prod (fun p ↦ n.factorization p + 1)
  simpa [ArithmeticFunction.sigma_zero_apply] using (Nat.card_divisors hn)

lemma divisor_function_div_pow_eq {n : ℕ} (K : ℝ) (hn : n ≠ 0) :
  (ArithmeticFunction.sigma 0 n : ℝ) / (n : ℝ) ^ K⁻¹ =
    n.factorization.prod (fun p k ↦ (k + 1) / ((p : ℝ) ^ ((k : ℝ) / K))) := by
  change
      (ArithmeticFunction.sigma 0 n : ℝ) / (n : ℝ) ^ K⁻¹ =
        n.primeFactors.prod
          (fun p ↦ (n.factorization p + 1) / ((p : ℝ) ^ ((n.factorization p : ℝ) / K)))
  rw [div_eq_mul_inv]
  have hsigma : (ArithmeticFunction.sigma 0 n : ℝ) =
      n.primeFactors.prod (fun p ↦ (n.factorization p + 1 : ℝ)) := by
    exact_mod_cast (divisor_function_exact (n := n) hn)
  rw [hsigma]
  have hpow : (n : ℝ) ^ K⁻¹ =
      n.primeFactors.prod (fun p ↦ (p : ℝ) ^ ((n.factorization p : ℝ) / K)) := by
    calc
      (n : ℝ) ^ K⁻¹ = (((n.factorization.prod fun p k => p ^ k : ℕ) : ℕ) : ℝ) ^ K⁻¹ := by
        rw [Nat.prod_factorization_pow_eq_self hn]
      _ = (n.primeFactors.prod fun p ↦ ((p : ℕ) : ℝ) ^ (n.factorization p)) ^ K⁻¹ := by
        simp [Finsupp.prod]
      _ = n.primeFactors.prod (fun p ↦ (((p : ℕ) : ℝ) ^ (n.factorization p)) ^ K⁻¹) := by
        symm
        exact Real.finsetProd_rpow _ (fun p => ((p : ℕ) : ℝ) ^ (n.factorization p))
          (by intro p hp; positivity) _
      _ = n.primeFactors.prod (fun p ↦ (p : ℝ) ^ ((n.factorization p : ℝ) / K)) := by
        congr with p
        rw [← Real.rpow_natCast, ← Real.rpow_mul, div_eq_mul_inv]
        positivity
  rw [hpow]
  simpa [div_eq_mul_inv] using (show
    n.primeFactors.prod (fun p ↦ (n.factorization p + 1 : ℝ)) *
        n.primeFactors.prod (fun p ↦ ((p : ℝ) ^ ((n.factorization p : ℝ) / K))⁻¹) =
      n.primeFactors.prod
        (fun p ↦ (n.factorization p + 1 : ℝ) * ((p : ℝ) ^ ((n.factorization p : ℝ) / K))⁻¹) by
      rw [← Finset.prod_mul_distrib])

lemma anyk_divisor_bound (n : ℕ) {K : ℝ} (hK : 2 ≤ K) :
  (ArithmeticFunction.sigma 0 n : ℝ) ≤ (n : ℝ) ^ (1 / K) * K ^ ((2 : ℝ) ^ K) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp only [ArithmeticFunction.sigma_apply, Nat.divisors_zero, Nat.cast_zero, pow_zero]
    rw [zero_rpow]
    · simp
    · simpa [one_div] using inv_ne_zero (ne_of_gt (lt_of_lt_of_le zero_lt_two hK))
  rw [show (n : ℝ) ^ (1 / K) = (n : ℝ) ^ K⁻¹ by rw [one_div], mul_comm]
  rw [← div_le_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)]
  rw [divisor_function_div_pow_eq _ hn.ne']
  let s : Finset ℕ := n.primeFactors.filter (fun p : ℕ => (p : ℝ) < (2 : ℝ) ^ K)
  have hsubset : s ⊆ n.primeFactors := Finset.filter_subset _ _
  refine (Finset.prod_le_prod_of_subset_of_le_one hsubset ?_ ?_).trans ?_
  · intro i hi
    exact div_nonneg (Nat.cast_add_one_pos _).le (by positivity)
  · intro p hp hp'
    have hpprime := Nat.prime_of_mem_primeFactors hp
    have hpbound : (2 : ℝ) ^ K ≤ p := by
      apply le_of_not_gt
      intro hlt
      exact hp' (by simp [s, hp, hlt])
    rw [div_le_iff₀]
    · simpa using div_bound_aux1 (p : ℝ) (n.factorization p) K hpbound (by linarith)
    · exact Real.rpow_pos_of_pos (by exact_mod_cast hpprime.pos) _
  refine (Finset.prod_le_prod ?_ ?_).trans ((Finset.prod_const K).trans_le ?_)
  · intro i hi
    exact div_nonneg (Nat.cast_add_one_pos _).le (by positivity)
  · intro p hp
    have hpprime := Nat.prime_of_mem_primeFactors (hsubset hp)
    rw [div_le_iff₀]
    · simpa [mul_comm] using
        div_bound_aux2 (p : ℝ) (n.factorization p) K
          (by exact_mod_cast hpprime.two_le) hK
    · exact Real.rpow_pos_of_pos (by exact_mod_cast hpprime.pos) _
  · rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    have hsIcc : s ⊆ Finset.Icc 1 ⌊((2 : ℝ) ^ K)⌋₊ := by
      intro p hp
      have hp' : p ∈ n.primeFactors ∧ (p : ℝ) < (2 : ℝ) ^ K := by
        simpa [s] using hp
      rw [Finset.mem_Icc]
      refine ⟨Nat.pos_of_mem_primeFactors hp'.1, ?_⟩
      rw [Nat.le_floor_iff (by positivity)]
      exact hp'.2.le
    have hsle : s.card ≤ ⌊((2 : ℝ) ^ K)⌋₊ := by
      calc
        s.card ≤ (Finset.Icc 1 ⌊((2 : ℝ) ^ K)⌋₊).card := Finset.card_le_card hsIcc
        _ = ⌊((2 : ℝ) ^ K)⌋₊ := by
          rw [Nat.card_Icc]
          omega
    exact le_trans (by exact_mod_cast hsle) (Nat.floor_le (by positivity))

lemma log_log_mul_log_div_rpow {ε : ℝ} (hε : 0 < ε) :
  Tendsto (fun x : ℝ ↦ log (log x) * log x / x ^ ε) atTop (𝓝 0) := by
  refine IsLittleO.tendsto_div_nhds_zero ?_
  refine ((isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop).mul_isBigO
    (isBigO_refl _ _)).trans ?_
  refine ((isLittleO_log_rpow_atTop (half_pos hε)).pow two_pos).congr' ?_ ?_
  · filter_upwards with x using by simp [sq]
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [← Real.rpow_two, ← Real.rpow_mul hx, div_mul_cancel₀ ε two_ne_zero]

lemma divisor_bound₁ {ε : ℝ} (hε1 : 0 < ε) (hε2 : ε ≤ 1) :
  ∀ᶠ (n : ℕ) in atTop,
      (ArithmeticFunction.sigma 0 n : ℝ) ≤
        n ^ (Real.log 2 / log (log (n : ℝ)) * (1 + ε)) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop := tendsto_log_coe_at_top
  have hx :
      Tendsto
        (fun n : ℕ =>
          2 * (log (log (log (n : ℝ))) * log (log (n : ℝ)) / log (n : ℝ) ^ (ε / 3)))
        atTop (𝓝 0) := by
    simpa using
      ((log_log_mul_log_div_rpow (div_pos hε1 zero_lt_three)).comp hl).const_mul 2
  have hε : 0 < Real.log 2 * ε / 2 := by
    exact half_pos (mul_pos (Real.log_pos one_lt_two) hε1)
  filter_upwards
    [tendsto_log_log_coe_at_top (eventually_ge_atTop ((Real.log 2 * (1 + ε / 2))⁻¹)),
      tendsto_log_log_coe_at_top (eventually_gt_atTop (0 : ℝ)),
      hl (eventually_gt_atTop (0 : ℝ)),
      tendsto_log_log_coe_at_top (eventually_ge_atTop (2 * Real.log 2 * (1 + ε / 2))),
      h (eventually_gt_atTop (0 : ℝ)),
      hx (Metric.closedBall_mem_nhds 0 hε)] with
    n hlln' hlln hln hlln'' hn hx'
  dsimp at hlln hlln' hln hlln'' hn
  set K : ℝ := log (log (n : ℝ)) / (Real.log 2 * (1 + ε / 2)) with hK
  have hpowK_pos : 0 < (2 : ℝ) ^ K := Real.rpow_pos_of_pos zero_lt_two _
  have hε' : 0 < Real.log 2 * (1 + ε / 2) := by
    exact mul_pos (Real.log_pos one_lt_two) (by linarith)
  have hpowK : (2 : ℝ) ^ K ≤ Real.log n ^ (1 - ε / 3) := by
    refine (Real.log_le_log_iff hpowK_pos (Real.rpow_pos_of_pos hln _)).mp ?_
    rw [Real.log_rpow zero_lt_two,
      Real.log_rpow hln, hK, mul_comm (Real.log 2), ← div_div,
      div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne', div_le_iff₀]
    · have hfactor : 1 ≤ (1 - ε / 3) * (1 + ε / 2) := by
        nlinarith [hε1, hε2]
      have hmain :
          log (log (n : ℝ)) ≤
            ((1 - ε / 3) * (1 + ε / 2)) * log (log (n : ℝ)) :=
        le_mul_of_one_le_left hlln.le hfactor
      nlinarith [hmain]
    · linarith
  have hlogK : log K ≤ 2 * log (log (Real.log n)) := by
    have haux : log ((Real.log 2 * (1 + ε / 2))⁻¹) ≤ log (log (Real.log n)) := by
      exact log_le_log_of_le (inv_pos.2 hε') hlln'
    rw [hK, div_eq_mul_inv, Real.log_mul hlln.ne' (inv_ne_zero (ne_of_gt hε')), two_mul]
    linarith
  have hK₂ : 2 ≤ K := by
    rwa [le_div_iff₀ hε', ← mul_assoc]
  have hK₀ : 0 < K := zero_lt_two.trans_le hK₂
  have hK' : 0 < K ^ ((2 : ℝ) ^ K) := Real.rpow_pos_of_pos hK₀ _
  refine (anyk_divisor_bound n hK₂).trans ?_
  refine (Real.log_le_log_iff (mul_pos (Real.rpow_pos_of_pos hn _) hK')
    (Real.rpow_pos_of_pos hn _)).mp ?_
  rw [
    Real.log_mul (Real.rpow_pos_of_pos hn _).ne' hK'.ne', Real.log_rpow hn, Real.log_rpow hK₀,
    Real.log_rpow hn]
  have hmul :
      (2 : ℝ) ^ K * log K ≤
        Real.log n ^ (1 - ε / 3) * (2 * log (log (log (n : ℝ)))) :=
    mul_le_mul hpowK hlogK (Real.log_nonneg (one_le_two.trans hK₂)) (Real.rpow_nonneg hln.le _)
  have hsum :
      1 / K * log (n : ℝ) + (2 : ℝ) ^ K * log K ≤
        1 / K * log (n : ℝ) +
          Real.log n ^ (1 - ε / 3) * (2 * log (log (log (n : ℝ)))) := by
    simpa [add_comm, add_left_comm, add_assoc] using
      add_le_add_left hmul (1 / K * log (n : ℝ))
  refine hsum.trans ?_
  rw [hK, one_div_div, ← div_mul_eq_mul_div]
  suffices hs :
      Real.log n ^ (1 - ε / 3) * (2 * log (log (log (n : ℝ)))) ≤
        Real.log 2 / log (log (n : ℝ)) * (ε / 2) * log (n : ℝ) by
    linarith
  suffices hs' :
      2 * (log (log (log (n : ℝ))) * log (log (n : ℝ)) / (log (n : ℝ) ^ (ε / 3))) ≤
        Real.log 2 * ε / 2 by
    rw [Real.rpow_sub hln, div_eq_mul_one_div, Real.rpow_one, div_mul_eq_mul_div,
      mul_comm _ (log (n : ℝ)), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hln.le
    rw [le_div_iff₀ hlln]
    field_simp at hs' ⊢
    simpa [mul_assoc] using hs'
  have hx'' :
      |2 * (log (log (log (n : ℝ))) * log (log (n : ℝ)) / log (n : ℝ) ^ (ε / 3))| ≤
        Real.log 2 * ε / 2 := by
    simpa [mem_closedBall_zero_iff, norm_eq_abs, abs_mul, abs_div,
      abs_of_nonneg (show (0 : ℝ) ≤ 2 by positivity),
      abs_of_pos (Real.rpow_pos_of_pos hln _)] using hx'
  exact le_of_abs_le hx''

lemma divisor_bound {ε : ℝ} (hε1 : 0 < ε) :
  ∀ᶠ (n : ℕ) in atTop,
      (ArithmeticFunction.sigma 0 n : ℝ) ≤
        n ^ (Real.log 2 / log (log (n : ℝ)) * (1 + ε)) := by
  rcases le_total ε 1 with hε2 | hε2
  · exact divisor_bound₁ hε1 hε2
  · filter_upwards
      [divisor_bound₁ zero_lt_one le_rfl,
        tendsto_log_log_coe_at_top (eventually_ge_atTop (0 : ℝ)),
        eventually_ge_atTop (1 : ℕ)] with n hn hn' hn''
    refine hn.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn'') ?_)
    exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (Real.log_nonneg one_le_two) hn')

lemma weak_divisor_bound (ε : ℝ) (hε : 0 < ε) :
  ∀ᶠ (n : ℕ) in atTop, (ArithmeticFunction.sigma 0 n : ℝ) ≤ (n : ℝ)^ε := by
  rcases le_total (1 : ℝ) ε with hε1 | hε1
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    refine trivial_divisor_bound.trans ?_
    exact Real.le_rpow_self_of_one_le (by exact_mod_cast hn) hε1
  · have hx : Tendsto (fun n : ℕ => Real.log 2 * 2 * (log (log (n : ℝ)))⁻¹) atTop (𝓝 0) := by
      simpa [mul_assoc] using
        (tendsto_log_log_coe_at_top.inv_tendsto_atTop).const_mul (Real.log 2 * 2)
    filter_upwards
      [divisor_bound zero_lt_one,
        eventually_ge_atTop (1 : ℕ),
        hx (Metric.closedBall_mem_nhds 0 hε)] with n hn hn' hx'
    have hx'' : |Real.log 2 * 2 * (log (log (n : ℝ)))⁻¹| ≤ ε := by
      simpa [mem_closedBall_zero_iff, norm_eq_abs] using hx'
    refine hn.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn') ?_)
    rw [div_mul_eq_mul_div, div_eq_mul_inv]
    simpa [one_add_one_eq_two, mul_assoc, mul_left_comm, mul_comm] using le_of_abs_le hx''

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

lemma prime_counting_le_self (x : ℕ) : π x ≤ x := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have :
      (Finset.range (x + 1)).filter Nat.Prime ⊆ Finset.Ioc 0 x := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    exact Finset.mem_Ioc.mpr ⟨hn.2.pos, Nat.lt_succ_iff.mp hn.1⟩
  exact (Finset.card_le_card this).trans (by simp)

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

lemma mul_add_one_inv (x : ℝ) (hx₀ : x ≠ 0) (hx₁ : x + 1 ≠ 0) :
  (x * (x + 1))⁻¹ = x⁻¹ - (x + 1)⁻¹ := by
  field_simp [hx₀, hx₁]
  ring

lemma sum_thing_has_sum (k : ℕ) :
    HasSum (fun n : ℕ ↦ ((n + k + 1) * (n + k + 2) : ℝ)⁻¹) ((k + 1 : ℝ)⁻¹) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => inv_nonneg.2 (by positivity))]
  have htel :
      ∀ i : ℕ,
        ((i + k + 1 : ℝ) * (i + k + 2))⁻¹ =
          (↑(i + (k + 1)) : ℝ)⁻¹ - (↑(i + 1 + (k + 1)) : ℝ)⁻¹ := by
    intro i
    simp only [Nat.cast_add_one, Nat.cast_add, add_right_comm (i : ℝ) 1, ← add_assoc]
    convert mul_add_one_inv (i + k + 1) ?_ ?_ using 2
    · norm_num [add_assoc]
    · exact_mod_cast Nat.succ_ne_zero (i + k)
    · exact_mod_cast Nat.succ_ne_zero (i + k + 1)
  simp only [htel, Finset.sum_range_sub', zero_add, Nat.cast_add_one]
  simpa using
    (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat (k + 1))).const_sub
      ((k + 1 : ℝ)⁻¹)

lemma sum_thing'_has_sum : HasSum (fun n : ℕ ↦ ((n - 1) * n : ℝ)⁻¹) 1 := by
  refine (hasSum_nat_add_iff' 2).1 ?_
  have hzero :
      (∑ i ∈ Finset.range 2, (((i : ℝ) - 1) * (i : ℝ))⁻¹) = 0 := by
    norm_num [Finset.sum_range_succ]
  rw [hzero]
  norm_num
  have hbase :
      HasSum (fun n : ℕ ↦ ((↑n + ↑0 + 1) * (↑n + ↑0 + 2) : ℝ)⁻¹) 1 := by
    simpa using sum_thing_has_sum 0
  refine HasSum.congr_fun hbase ?_
  intro n
  have hn2 : (↑n + 2 : ℝ) ≠ 0 := by positivity
  have hn1 : (↑n + 2 - 1 : ℝ) ≠ 0 := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  field_simp [hn1, hn2, Nat.cast_add]
  ring

lemma sum_thing'''_has_sum {k : ℕ} (hk : 1 ≤ k) :
  HasSum (fun n : ℕ ↦ ((n + k) * (n + k + 1) : ℝ)⁻¹) ((k : ℝ)⁻¹) := by
  convert sum_thing_has_sum (k - 1) using 1
  · ext n
    rw [add_assoc, add_assoc, Nat.cast_sub hk, Nat.cast_one, sub_add_cancel, add_sub, sub_add]
    norm_num [add_assoc]
  · simp [hk]

lemma my_mul_thing' : ∀ {n : ℕ}, (0 : ℝ) ≤ (((n - 1) * n : ℝ)⁻¹) := by
  intro n
  exact inv_nonneg.2 my_mul_thing

lemma is_O_partial_of_bound {f : ℕ → ℝ} (hf : ∀ n, f n ≤ (((n - 1) * n : ℝ)⁻¹))
    (hf' : ∀ n, 0 ≤ f n) :
  ∃ c, Asymptotics.IsBigO atTop (fun x : ℝ ↦ ∑ i ∈ range (⌊x⌋₊ + 1), f i - c)
    (fun x ↦ x⁻¹) := by
  have hf'' : Summable f := (sum_thing'_has_sum.summable).of_nonneg_of_le hf' hf
  refine ⟨tsum f, (Asymptotics.IsBigO.of_bound 2 ?_).symm⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx' : 1 ≤ ⌊x⌋₊ := by
    rwa [Nat.le_floor_iff' one_ne_zero, Nat.cast_one]
  have hx'' : (1 : ℝ) ≤ ⌊x⌋₊ := by simpa
  rw [← Summable.sum_add_tsum_nat_add _ hf'', add_tsub_cancel_left, norm_inv,
    norm_of_nonneg (tsum_nonneg fun i ↦ hf' (i + _)), norm_of_nonneg (zero_le_one.trans hx)]
  transitivity (⌊x⌋₊ : ℝ)⁻¹
  · refine hasSum_le (fun n ↦ ?_) ((summable_nat_add_iff _).2 hf'').hasSum
      (sum_thing'''_has_sum hx')
    have hsub : (↑n : ℝ) + (↑⌊x⌋₊ + 1) - 1 = ↑n + ↑⌊x⌋₊ := by ring
    simpa [Nat.cast_add, Nat.cast_add_one, add_assoc, add_left_comm, add_comm, mul_comm,
      mul_left_comm, mul_assoc, hsub] using hf (n + (⌊x⌋₊ + 1))
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hfloorpos : 0 < (⌊x⌋₊ : ℝ) := zero_lt_one.trans_le hx''
  field_simp [hxpos.ne', hfloorpos.ne']
  nlinarith [Nat.lt_floor_add_one x]

lemma is_O_partial_of_bound' {f : ℕ → ℝ} (hf : ∀ n, f n ≤ (((n - 1) * n : ℝ)⁻¹))
    (hf' : ∀ n, 0 ≤ f n) :
  ∃ c, Asymptotics.IsBigO atTop (fun x : ℝ ↦ ∑ i ∈ Icc 1 ⌊x⌋₊, f i - c)
    (fun x ↦ x⁻¹) := by
  obtain ⟨c, hc⟩ := is_O_partial_of_bound hf hf'
  refine ⟨c, hc.congr_left ?_⟩
  intro x
  have hIco : Finset.Ico 0 (⌊x⌋₊ + 1) = Finset.Icc 0 ⌊x⌋₊ := by
    simpa using (Finset.Ico_succ_right_eq_Icc 0 ⌊x⌋₊)
  rw [Finset.range_eq_Ico, hIco, Finset.Icc_eq_insert_Icc_succ (Nat.zero_le _), Finset.sum_insert]
  · have h0 : f 0 = 0 := ((hf' 0).antisymm (by simpa using hf 0)).symm
    simp [h0]
  · simp

lemma log_one_sub_recip {p : ℕ} (hp : 1 < p) :
  |(p : ℝ)⁻¹ + log (1 - (p : ℝ)⁻¹)| ≤ (((p - 1) * p : ℝ)⁻¹) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp1
  have hpInv : |(p : ℝ)⁻¹| < 1 := by
    simpa [abs_of_nonneg hp0.le] using (one_div_lt_one_div hp0 zero_lt_one).2 hp1
  have h := Real.abs_log_sub_add_sum_range_le hpInv 1
  have h' :
      |(p : ℝ)⁻¹ + log (1 - (p : ℝ)⁻¹)| ≤ |(p : ℝ)⁻¹| ^ (1 + 1) / (1 - |(p : ℝ)⁻¹|) := by
    simpa [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add, div_one, pow_one]
      using h
  have hrew : |(p : ℝ)⁻¹| ^ (1 + 1) / (1 - |(p : ℝ)⁻¹|) = (((p - 1) * p : ℝ)⁻¹) := by
    rw [abs_inv, abs_of_nonneg hp0.le, pow_two, div_eq_mul_inv]
    field_simp [hp0.ne']
  exact h'.trans_eq hrew

lemma my_func_neg {p : ℕ} (hp : 1 < p) : (p : ℝ)⁻¹ + log (1 - (p : ℝ)⁻¹) ≤ 0 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp1
  have hsub : 0 < 1 - (p : ℝ)⁻¹ := by
    exact sub_pos_of_lt <| by simpa [one_div] using (one_div_lt_one_div hp0 zero_lt_one).2 hp1
  linarith [log_le_sub_one_of_pos hsub]

lemma mertens_third_log_error :
  ∃ c, Asymptotics.IsBigO atTop
    (fun x ↦
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
        -((p : ℝ)⁻¹ + log (1 - (p : ℝ)⁻¹)) - c)
    (fun x : ℝ ↦ x⁻¹) := by
  simp only [Finset.sum_filter]
  refine is_O_partial_of_bound' (fun n ↦ ?_) (fun n ↦ ?_)
  · split_ifs with h
    · exact neg_le_of_neg_le (neg_le_of_abs_le (log_one_sub_recip h.one_lt))
    · exact my_mul_thing'
  · split_ifs with h
    · rw [neg_nonneg]
      exact my_func_neg h.one_lt
    · rfl

lemma mertens_third_log :
  ∃ c, Asymptotics.IsBigO atTop
    (fun x : ℝ ↦
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
        log (1 - (p : ℝ)⁻¹)⁻¹ - (log (log x) + c))
    (fun x : ℝ ↦ (log x)⁻¹) := by
  obtain ⟨c₂, hc₂⟩ := mertens_third_log_error
  have hc₂' : Asymptotics.IsBigO atTop
      (fun x : ℝ ↦
        ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
          -((p : ℝ)⁻¹ + log (1 - (p : ℝ)⁻¹)) - c₂)
      (fun x ↦ (log x)⁻¹) := by
    refine hc₂.trans (isLittleO_log_id_atTop.isBigO.inv_rev ?_)
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx i using ((Real.log_pos hx).ne' i).elim
  refine ⟨c₂ + meissel_mertens, (prime_reciprocal.add hc₂').congr_left ?_⟩
  intro x
  simp only [Real.log_inv, Finset.sum_neg_distrib, Finset.sum_add_distrib, neg_add,
    prime_summatory]
  ring

lemma partial_euler_trivial_upper_bound {n : ℕ} : partial_euler_product n ≤ 2 ^ π n := by
  rw [partial_euler_product, prime_counting_eq_card_primes, ← Finset.prod_const]
  have hpos : ∀ i : ℕ, i.Prime → 0 < (1 - (i : ℝ)⁻¹) := fun i hi =>
    sub_pos_of_lt <| by
      have hi0 : (0 : ℝ) < i := by exact_mod_cast hi.pos
      simpa using (one_div_lt_one_div hi0 zero_lt_one).2 (by exact_mod_cast hi.one_lt)
  refine Finset.prod_le_prod (fun i hi => (inv_pos.2 (hpos i (Finset.mem_filter.mp hi).2)).le)
    (fun i hi => ?_)
  rcases Finset.mem_filter.mp hi with ⟨_, hip⟩
  have hip0 : (0 : ℝ) < i := by exact_mod_cast hip.pos
  have hhalf : (1 / 2 : ℝ) ≤ 1 - (i : ℝ)⁻¹ := by
    field_simp [hip0.ne']
    nlinarith [show (2 : ℝ) ≤ i by exact_mod_cast hip.two_le]
  have hinv : (1 - (i : ℝ)⁻¹)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := by
    rw [inv_le_inv₀ (hpos _ hip) (by positivity)]
    exact hhalf
  norm_num at hinv ⊢
  exact hinv

lemma mertens_third :
  ∃ c, 0 < c ∧
    Asymptotics.IsBigO atTop (fun x ↦ partial_euler_product ⌊x⌋₊ - c * Real.log x)
      (fun _ ↦ (1 : ℝ)) := by
  obtain ⟨c, hc⟩ := mertens_third_log
  obtain ⟨k, hk₀, hk⟩ := hc.exists_pos
  refine ⟨Real.exp c, Real.exp_pos _, Asymptotics.IsBigO.of_bound (2 * (k * Real.exp c)) ?_⟩
  filter_upwards [hk.bound, Real.tendsto_log_atTop.eventually (eventually_ge_atTop k)] with x hx hx'
  have hk' : k * (Real.log x)⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ (hk₀.trans_le hx')]
    simpa using hx'
  rw [norm_eq_abs, norm_inv, Real.norm_of_nonneg (hk₀.le.trans hx')] at hx
  have i := (Real.abs_exp_sub_one_le (hx.trans hk')).trans
    (mul_le_mul_of_nonneg_left hx zero_le_two)
  have hx'' : 0 < Real.log x := hk₀.trans_le hx'
  have hx''' : 0 < Real.exp c * Real.log x := mul_pos (Real.exp_pos _) hx''
  have hp : ∀ p, p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime → 0 < (1 - (p : ℝ)⁻¹)⁻¹ := by
    intro p hp
    simp only [Finset.mem_filter] at hp
    exact inv_pos.2 (sub_pos_of_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.2.one_lt)))
  rw [Real.exp_sub, Real.exp_add, Real.exp_log hx'', ← Real.log_prod (fun p h ↦ (hp p h).ne'),
    Real.exp_log (Finset.prod_pos hp), mul_comm, div_sub_one hx'''.ne', abs_div,
    abs_of_nonneg hx'''.le, div_le_iff₀ hx''', mul_assoc, mul_mul_mul_comm,
    inv_mul_cancel₀ hx''.ne', mul_one] at i
  simpa [partial_euler_product, norm_eq_abs, mul_comm, mul_left_comm, mul_assoc] using i

lemma weak_mertens_third_upper :
    Asymptotics.IsBigO atTop (fun x ↦ partial_euler_product ⌊x⌋₊) log := by
  let ⟨c, _, hc⟩ := mertens_third
  exact ((hc.trans (is_o_one_log 1).isBigO).add
    (Asymptotics.isBigO_const_mul_self c _ _)).congr_left (by simp)

lemma weak_mertens_third_upper_all :
  ∃ c : ℝ, 0 < c ∧
    ∀ x : ℝ, 2 ≤ x → ‖partial_euler_product (⌊x⌋₊)‖ ≤ c * ‖log x‖ := by
  obtain ⟨c, hc₀, hc⟩ := weak_mertens_third_upper.exists_pos
  rw [Asymptotics.isBigOWith_iff, eventually_atTop] at hc
  obtain ⟨c₁, hc₁⟩ := hc
  refine ⟨max c (2 ^ c₁ / Real.log 2), lt_max_of_lt_left hc₀, fun x hx ↦ ?_⟩
  rcases le_total c₁ x with h | h
  · exact (hc₁ _ h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  rw [norm_of_nonneg (zero_le_one.trans partial_euler_trivial_lower_bound),
    norm_of_nonneg (Real.log_nonneg (one_le_two.trans hx))]
  have hpow : (2 : ℝ) ^ π ⌊x⌋₊ ≤ 2 ^ c₁ := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le one_le_two
    have hpi : (π ⌊x⌋₊ : ℝ) ≤ (⌊x⌋₊ : ℕ) := by
      exact_mod_cast (prime_counting_le_self ⌊x⌋₊)
    exact le_trans hpi ((Nat.floor_le (zero_le_two.trans hx)).trans h)
  have hupper : 2 ^ c₁ ≤ max c (2 ^ c₁ / Real.log 2) * Real.log x := by
    calc
      2 ^ c₁ = (2 ^ c₁ / Real.log 2) * Real.log 2 := by
        field_simp [(Real.log_pos one_lt_two).ne']
      _ ≤ max c (2 ^ c₁ / Real.log 2) * Real.log x := by
        refine mul_le_mul (le_max_right _ _) (Real.log_le_log zero_lt_two hx)
          (Real.log_nonneg one_le_two) ?_
        exact le_trans (by positivity : 0 ≤ 2 ^ c₁ / Real.log 2) (le_max_right _ _)
  exact (partial_euler_trivial_upper_bound.trans hpow).trans hupper

end
/-! ### Upstream module `ErdosProblems/Erdos1161/DivisorBounds.lean` -/

/-!
# Divisor-function estimates for Erdős Problem 1161

This file packages the three elementary maximal-order estimates used in the
anticoncentration argument for permutation orders.  We use real-valued
inequalities so that the statements can be inserted directly into the
normalized cycle-index estimates.
-/

section

open _root_.Filter _root_.Finset _root_.Real
noncomputable section

/-- The number `τ(n)` of positive divisors of `n`. -/
def divisorCount (n : ℕ) : ℕ := n.divisors.card

/-- The sum `σ(n)` of the positive divisors of `n`. -/
def divisorSum (n : ℕ) : ℕ := ArithmeticFunction.sigma 1 n

/-- The number `ω(n)` of distinct prime divisors of `n`. -/
def distinctPrimeFactorCount (n : ℕ) : ℕ := n.primeFactors.card

@[simp] lemma divisorCount_eq_sigma_zero (n : ℕ) :
    divisorCount n = ArithmeticFunction.sigma 0 n := by
  simp [divisorCount, ArithmeticFunction.sigma_zero_apply]

/-- Quantified `τ(n) = n^{o(1)}`: every fixed positive power eventually
dominates the divisor count. -/
theorem eventually_divisorCount_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (divisorCount n : ℝ) ≤ (n : ℝ) ^ ε := by
  simpa [divisorCount, ArithmeticFunction.sigma_zero_apply] using
    weak_divisor_bound ε hε

/-- Threshold form of `eventually_divisorCount_le_rpow`. -/
theorem exists_divisorCount_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (divisorCount n : ℝ) ≤ (n : ℝ) ^ ε := by
  simpa only [eventually_atTop] using eventually_divisorCount_le_rpow ε hε

private theorem divisorCount_power_le_eighth_of_exponent
    (d n N : ℕ) (hd : 0 < d) (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hnN : n ≤ N ^ d) (e : ℝ)
    (he : e ≤ 1 / (8 * (d : ℝ) ^ 2))
    (hdiv : (divisorCount n : ℝ) ≤ (n : ℝ) ^ e) :
    (divisorCount n : ℝ) ^ d ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc
    (divisorCount n : ℝ) ^ d ≤ ((n : ℝ) ^ e) ^ d :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv d
    _ = (n : ℝ) ^ (e * d) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    _ ≤ (n : ℝ) ^ (1 / (8 * (d : ℝ))) := by
      refine Real.rpow_le_rpow_of_exponent_le hnR ?_
      calc
        e * (d : ℝ) ≤ (1 / (8 * (d : ℝ) ^ 2)) * d := by gcongr
        _ = 1 / (8 * d) := by
          have hdR : (0 : ℝ) < d := by exact_mod_cast hd
          field_simp
    _ ≤ ((N ^ d : ℕ) : ℝ) ^ (1 / (8 * (d : ℝ))) := by
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnN) (by positivity)
    _ = (((N : ℝ) ^ d) ^ (1 / (8 * (d : ℝ))) : ℝ) := by
      rw [Nat.cast_pow]
    _ = (N : ℝ) ^ ((d : ℝ) * (1 / (8 * (d : ℝ)))) := by
      rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
    _ = (N : ℝ) ^ (1 / 8 : ℝ) := by
      congr 1
      have hdR : (0 : ℝ) < d := by exact_mod_cast hd
      field_simp

/-- Uniform subpower estimate on a polynomial box.  This form handles small
values of the argument by absorbing their finite maximum into the threshold
for `N`. -/
theorem exists_uniform_divisorCount_power_le_eighth (d : ℕ) (hd : 0 < d) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ n : ℕ, 1 ≤ n → n ≤ N ^ d →
      (divisorCount n : ℝ) ^ d ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
  let e : ℝ := 1 / (8 * (d : ℝ) ^ 2)
  have he : 0 < e := by
    dsimp [e]
    positivity
  obtain ⟨M, hM⟩ := exists_divisorCount_le_rpow e he
  have htend : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 / 8 : ℝ)) atTop atTop := by
    exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
      tendsto_natCast_atTop_atTop
  obtain ⟨M₃, hM₃⟩ := eventually_atTop.1
    ((tendsto_atTop.1 htend) ((M : ℝ) ^ d))
  refine ⟨max 1 M₃, ?_⟩
  intro N hN n hn hnN
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  by_cases hnM : M ≤ n
  · apply divisorCount_power_le_eighth_of_exponent d n N hd hn hN1 hnN
      e le_rfl
    exact hM n hnM
  · have hnlt : n < M := Nat.lt_of_not_ge hnM
    have hcard : divisorCount n < M :=
      lt_of_le_of_lt (Nat.card_divisors_le_self n) hnlt
    have hpow : (divisorCount n : ℝ) ^ d ≤ (M : ℝ) ^ d := by
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hcard.le) d
    exact hpow.trans (hM₃ N (le_trans (le_max_right 1 M₃) hN))

/-- Uniform maximal-order estimate for the number of distinct prime factors
in the range needed for Beker's argument. -/
theorem eventually_distinctPrimeFactorCount_lt_four_log_div_loglog :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → m < n ^ 2 →
      (distinctPrimeFactorCount m : ℝ) <
        4 * Real.log n / Real.log (Real.log n) := by
  simpa [distinctPrimeFactorCount] using
    Erdos285.Dispersion.eventually_primeFactors_card_lt_four_log_div_loglog

/-- Direct eventual form of the standard maximal-order bound for `ω`. -/
theorem eventually_distinctPrimeFactorCount_lt_four_log_div_loglog_self :
    ∀ᶠ n : ℕ in atTop,
      (distinctPrimeFactorCount n : ℝ) <
        4 * Real.log n / Real.log (Real.log n) := by
  filter_upwards
    [eventually_distinctPrimeFactorCount_lt_four_log_div_loglog,
      eventually_ge_atTop (2 : ℕ)] with n hn hn2
  exact hn n (by omega) (by nlinarith)

private lemma primePower_divisorSum_ratio_le (p a : ℕ) (hp : p.Prime) :
    ((∑ i ∈ Finset.range (a + 1), (p : ℝ) ^ i) / (p : ℝ) ^ a) ≤
      (1 - 1 / (p : ℝ))⁻¹ := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpOne : (p : ℝ) ≠ 1 := by exact_mod_cast hp.ne_one
  have hpSub : 0 < (p : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  rw [geom_sum_eq hpOne]
  field_simp [hpR.ne', hpSub.ne']
  simp [pow_succ, mul_comm]

/-- The abundancy index is bounded by the finite Euler product over the
distinct prime divisors. -/
theorem divisorSum_ratio_le_eulerProduct (n : ℕ) (hn : n ≠ 0) :
    (divisorSum n : ℝ) / (n : ℝ) ≤
      ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ))⁻¹ := by
  have hnprod : (n : ℝ) =
      ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hn
  rw [divisorSum,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn,
    hnprod]
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_le_prod
  · intro p hp
    positivity
  · intro p hp
    simpa using primePower_divisorSum_ratio_le p (n.factorization p)
      (Nat.prime_of_mem_primeFactors hp)

private lemma eulerFactor_le_one_add (p : ℕ) (hp : p.Prime) :
    (1 - 1 / (p : ℝ))⁻¹ ≤ 1 + 2 / (p : ℝ) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpTwo : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpSub : 0 < (p : ℝ) - 1 := by linarith
  field_simp [hpR.ne', hpSub.ne']
  nlinarith

private lemma two_pow_primeFactors_card_le (n : ℕ) (hn : 0 < n) :
    2 ^ n.primeFactors.card ≤ n := by
  calc
    2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p := by
      apply Finset.pow_card_le_prod
      intro p hp
      exact (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

/-- Prime factors larger than `log n` contribute only an absolute constant
to the Euler product. -/
private lemma largePrimeEulerProduct_le_exp_four (n : ℕ) (hn : 0 < n)
    (hlogn : 0 < Real.log n) :
    (∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ Real.log n < (p : ℝ)),
      (1 - 1 / (p : ℝ))⁻¹) ≤ Real.exp 4 := by
  let H : Finset ℕ :=
    n.primeFactors.filter (fun p : ℕ ↦ Real.log n < (p : ℝ))
  have hcardlog : (H.card : ℝ) * Real.log 2 ≤ Real.log n := by
    have hpow := two_pow_primeFactors_card_le n hn
    have hcast : ((2 ^ n.primeFactors.card : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hpow
    have hlog := Real.log_le_log
      (show (0 : ℝ) < ((2 ^ n.primeFactors.card : ℕ) : ℝ) by positivity) hcast
    have hcastpow : ((2 ^ n.primeFactors.card : ℕ) : ℝ) =
        (2 : ℝ) ^ n.primeFactors.card := by norm_num
    rw [hcastpow, Real.log_pow] at hlog
    have hHcard : H.card ≤ n.primeFactors.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have hlogtwo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hHcard) hlogtwo).trans hlog
  have hsum : (∑ p ∈ H, 2 / (p : ℝ)) ≤ 4 := by
    calc
      (∑ p ∈ H, 2 / (p : ℝ)) ≤ H.card • (2 / Real.log n : ℝ) := by
        apply Finset.sum_le_card_nsmul
        intro p hp
        have hpgt : Real.log n < (p : ℝ) := (Finset.mem_filter.mp hp).2
        exact div_le_div_of_nonneg_left (by norm_num) hlogn hpgt.le
      _ = (H.card : ℝ) * (2 / Real.log n) := by simp [nsmul_eq_mul]
      _ ≤ 4 := by
        rw [show (H.card : ℝ) * (2 / Real.log n) =
          ((H.card : ℝ) * 2) / Real.log n by ring]
        rw [div_le_iff₀ hlogn]
        have hlogtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hscaled := mul_le_mul_of_nonneg_left hcardlog
          (show (0 : ℝ) ≤ 2 / Real.log 2 by positivity)
        field_simp [hlogtwo.ne'] at hscaled
        nlinarith [Real.log_two_gt_d9]
  change (∏ p ∈ H, (1 - 1 / (p : ℝ))⁻¹) ≤ Real.exp 4
  calc
    (∏ p ∈ H, (1 - 1 / (p : ℝ))⁻¹) ≤
        ∏ p ∈ H, (1 + 2 / (p : ℝ)) := by
      apply Finset.prod_le_prod
      · intro p hp
        have hpPrime := Nat.prime_of_mem_primeFactors (Finset.filter_subset _ _ hp)
        exact (inv_pos.mpr (sub_pos.mpr (by
          have hpR : (1 : ℝ) < p := by exact_mod_cast hpPrime.one_lt
          rw [div_lt_iff₀ (lt_trans zero_lt_one hpR)]
          simpa using hpR))).le
      · intro p hp
        exact eulerFactor_le_one_add p
          (Nat.prime_of_mem_primeFactors (Finset.filter_subset _ _ hp))
    _ ≤ Real.exp (∑ p ∈ H, 2 / (p : ℝ)) := by
      exact Real.prod_one_add_le_exp_sum H (fun p ↦ by positivity)
    _ ≤ Real.exp 4 := Real.exp_le_exp.mpr hsum

/-- The Euler factors at primes at most `log n` form a subproduct of the
usual partial Euler product. -/
private lemma smallPrimeEulerProduct_le_partial (n : ℕ) :
    (∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ Real.log n),
      (1 - 1 / (p : ℝ))⁻¹) ≤ partial_euler_product ⌊Real.log n⌋₊ := by
  let L : Finset ℕ :=
    n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ Real.log n)
  let P : Finset ℕ := (Finset.Icc 1 ⌊Real.log n⌋₊).filter Nat.Prime
  have hLP : L ⊆ P := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩,
      Nat.prime_of_mem_primeFactors hp'.1⟩
    · exact Nat.pos_of_mem_primeFactors hp'.1
    · exact Nat.le_floor hp'.2
  change (∏ p ∈ L, (1 - 1 / (p : ℝ))⁻¹) ≤ _
  rw [partial_euler_product]
  simp only [one_div]
  change (∏ p ∈ L, (1 - (p : ℝ)⁻¹)⁻¹) ≤
    ∏ p ∈ P, (1 - (p : ℝ)⁻¹)⁻¹
  apply Finset.prod_le_prod_of_subset_of_one_le hLP
  · intro p hp
    have hpPrime := Nat.prime_of_mem_primeFactors (Finset.filter_subset _ _ hp)
    have hpgt : (1 : ℝ) < p := by exact_mod_cast hpPrime.one_lt
    exact (inv_pos.mpr (sub_pos.mpr (by
      rw [inv_lt_one₀ (lt_trans zero_lt_one hpgt)]
      exact hpgt))).le
  · intro p hpP hpL
    have hpPrime : p.Prime := (Finset.mem_filter.mp hpP).2
    have hpgt : (1 : ℝ) < p := by exact_mod_cast hpPrime.one_lt
    have hdenpos : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr (by
      rw [inv_lt_one₀ (lt_trans zero_lt_one hpgt)]
      exact hpgt)
    exact (one_le_inv₀ hdenpos).mpr
      (sub_le_self 1 (inv_nonneg.mpr (by positivity)))

/-- Explicit pointwise abundancy bound.  The only hypothesis is that `n` is
large enough for `log n` to lie in the range of the partial Mertens bound. -/
theorem divisorSum_ratio_le_loglog_of_mertens (c : ℝ) (hc : 0 < c)
    (hM : ∀ x : ℝ, 2 ≤ x →
      ‖partial_euler_product ⌊x⌋₊‖ ≤ c * ‖Real.log x‖)
    (n : ℕ) (hnlog : 2 ≤ Real.log n) :
    (divisorSum n : ℝ) / (n : ℝ) ≤
      (c * Real.exp 4) * Real.log (Real.log n) := by
  have hn : 0 < n := by
    by_contra h
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h
    subst n
    norm_num at hnlog
  have hlogn : 0 < Real.log n := lt_of_lt_of_le (by norm_num) hnlog
  have hloglogn : 0 ≤ Real.log (Real.log n) :=
    Real.log_nonneg (le_trans (by norm_num) hnlog)
  let low : Finset ℕ :=
    n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ Real.log n)
  let high : Finset ℕ :=
    n.primeFactors.filter (fun p : ℕ ↦ Real.log n < (p : ℝ))
  have hlow : (∏ p ∈ low, (1 - 1 / (p : ℝ))⁻¹) ≤
      c * Real.log (Real.log n) := by
    have hsmall := smallPrimeEulerProduct_le_partial n
    change (∏ p ∈ low, (1 - 1 / (p : ℝ))⁻¹) ≤
      partial_euler_product ⌊Real.log n⌋₊ at hsmall
    have hm := hM (Real.log n) hnlog
    rw [norm_of_nonneg (le_trans zero_le_one partial_euler_trivial_lower_bound),
      norm_of_nonneg hloglogn] at hm
    exact hsmall.trans hm
  have hhigh : (∏ p ∈ high, (1 - 1 / (p : ℝ))⁻¹) ≤ Real.exp 4 := by
    exact largePrimeEulerProduct_le_exp_four n hn hlogn
  have hfilter :
      n.primeFactors.filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ Real.log n) = high := by
    ext p
    simp [high, not_le]
  have hsplit :
      (∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ))⁻¹) =
        (∏ p ∈ low, (1 - 1 / (p : ℝ))⁻¹) *
        ∏ p ∈ high, (1 - 1 / (p : ℝ))⁻¹ := by
    calc
      (∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ))⁻¹) =
          (∏ p ∈ n.primeFactors.filter
              (fun p : ℕ ↦ (p : ℝ) ≤ Real.log n),
              (1 - 1 / (p : ℝ))⁻¹) *
            ∏ p ∈ n.primeFactors.filter
              (fun p : ℕ ↦ ¬ (p : ℝ) ≤ Real.log n),
              (1 - 1 / (p : ℝ))⁻¹ := by
            exact (Finset.prod_filter_mul_prod_filter_not n.primeFactors
              (fun p : ℕ ↦ (p : ℝ) ≤ Real.log n)
              (fun p : ℕ ↦ (1 - 1 / (p : ℝ))⁻¹)).symm
      _ = (∏ p ∈ low, (1 - 1 / (p : ℝ))⁻¹) *
            ∏ p ∈ high, (1 - 1 / (p : ℝ))⁻¹ := by
          rw [hfilter]
  refine (divisorSum_ratio_le_eulerProduct n hn.ne').trans ?_
  rw [hsplit]
  calc
    (∏ p ∈ low, (1 - 1 / (p : ℝ))⁻¹) *
          ∏ p ∈ high, (1 - 1 / (p : ℝ))⁻¹ ≤
        (c * Real.log (Real.log n)) * Real.exp 4 := by
      apply mul_le_mul hlow hhigh
      · exact Finset.prod_nonneg fun p hp ↦ by
          have hpPrime := Nat.prime_of_mem_primeFactors (Finset.filter_subset _ _ hp)
          have hpgt : (1 : ℝ) < p := by exact_mod_cast hpPrime.one_lt
          exact (inv_pos.mpr (sub_pos.mpr (by
            rw [div_lt_iff₀ (lt_trans zero_lt_one hpgt)]
            simpa using hpgt))).le
      · exact mul_nonneg hc.le hloglogn
    _ = (c * Real.exp 4) * Real.log (Real.log n) := by ring

/-- The standard uniform bound `σ(n)/n ≪ log log n`, in a fully quantified
form suitable for eventual estimates. -/
theorem eventually_divisorSum_ratio_le_const_mul_loglog :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (divisorSum n : ℝ) / (n : ℝ) ≤ C * Real.log (Real.log n) := by
  obtain ⟨c, hc, hM⟩ := weak_mertens_third_upper_all
  refine ⟨c * Real.exp 4, mul_pos hc (Real.exp_pos 4), ?_⟩
  filter_upwards
    [tendsto_log_coe_at_top.eventually (eventually_ge_atTop (2 : ℝ))] with n hn
  exact divisorSum_ratio_le_loglog_of_mertens c hc hM n hn

end

end

/-! ### Upstream module `ErdosProblems/Erdos1161/LocalError.lean` -/

/-!
# The uniform local cycle-index error in Erdős Problem 1161

This file proves the analytic input in Beker's local estimate.  The first
lemmas separate the already-computed contribution of a complementary
`(n-r)`-cycle from the finite sum over the remaining cycle types.  Subsequent
lemmas isolate the exceptional pair of half-cycles and bound every other
cycle type uniformly over admissible remainders.
-/

section

open _root_.Filter
noncomputable section

/-! ## Marking a part of a full cycle partition -/

/-- Centralizer denominator of a full cycle partition, including its
one-parts. -/
def localCompleteCycleDenominator (mu : Multiset ℕ) : ℕ :=
  mu.prod * ∏ j ∈ mu.toFinset, (mu.count j).factorial

/-- Complete cycle-index weight of a full cycle partition. -/
def localCompleteCycleWeight (mu : Multiset ℕ) : ℚ :=
  1 / (localCompleteCycleDenominator mu : ℚ)

theorem localCompleteCycleDenominator_cons (j : ℕ) (mu : Multiset ℕ) :
    localCompleteCycleDenominator (j ::ₘ mu) =
      j * (mu.count j + 1) * localCompleteCycleDenominator mu := by
  classical
  unfold localCompleteCycleDenominator
  by_cases hj : j ∈ mu
  · have hjf : j ∈ mu.toFinset := by simpa
    rw [Multiset.toFinset_cons, Finset.insert_eq_of_mem hjf]
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hjf]
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hjf]
    simp only [Multiset.prod_cons, Multiset.count_cons_self]
    have hcounts : ∀ a ∈ mu.toFinset \ {j},
        (j ::ₘ mu).count a = mu.count a := by
      intro a ha
      exact Multiset.count_cons_of_ne (by
        simpa using (Finset.mem_sdiff.mp ha).2) mu
    rw [Finset.prod_congr rfl fun a ha ↦
      congrArg Nat.factorial (hcounts a ha)]
    rw [Nat.factorial_succ]
    ring
  · have hjf : j ∉ mu.toFinset := by simpa
    rw [Multiset.toFinset_cons, Finset.prod_insert hjf]
    simp only [Multiset.prod_cons, Multiset.count_cons_self,
      Multiset.count_eq_zero.mpr hj, zero_add]
    have hcounts : ∀ a ∈ mu.toFinset,
        (j ::ₘ mu).count a = mu.count a := by
      intro a ha
      exact Multiset.count_cons_of_ne (by
        intro h
        subst a
        exact hjf ha) mu
    rw [Finset.prod_congr rfl fun a ha ↦
      congrArg Nat.factorial (hcounts a ha)]
    norm_num
    ring

theorem localCompleteCycleDenominator_erase {j : ℕ} {mu : Multiset ℕ}
    (hj : j ∈ mu) :
    localCompleteCycleDenominator mu =
      j * mu.count j * localCompleteCycleDenominator (mu.erase j) := by
  nth_rewrite 1 [← Multiset.cons_erase hj]
  rw [localCompleteCycleDenominator_cons]
  have hc : 0 < mu.count j := Multiset.count_pos.mpr hj
  rw [Multiset.count_erase_self, Nat.sub_add_cancel hc]

theorem localCompleteCycleWeight_erase {j : ℕ} {mu : Multiset ℕ}
    (hj : j ∈ mu) (hpos : ∀ a ∈ mu, 0 < a) :
    localCompleteCycleWeight (mu.erase j) =
      (j * mu.count j : ℕ) * localCompleteCycleWeight mu := by
  have hden := localCompleteCycleDenominator_erase hj
  have herasePos : 0 < localCompleteCycleDenominator (mu.erase j) := by
    unfold localCompleteCycleDenominator
    have hprod : 0 < (mu.erase j).prod := by
      apply Multiset.prod_pos
      intro a ha
      exact hpos a (Multiset.mem_of_mem_erase ha)
    positivity
  have hcount : 0 < mu.count j := Multiset.count_pos.mpr hj
  unfold localCompleteCycleWeight
  rw [hden, Nat.cast_mul, Nat.cast_mul]
  have hjne : (j : ℚ) ≠ 0 := by exact_mod_cast (hpos j hj).ne'
  have hcne : (mu.count j : ℚ) ≠ 0 := by exact_mod_cast hcount.ne'
  have hene : (localCompleteCycleDenominator (mu.erase j) : ℚ) ≠ 0 := by
    exact_mod_cast herasePos.ne'
  push_cast
  field_simp

theorem sum_localCompleteCycleWeight_erase (mu : Multiset ℕ)
    (hpos : ∀ a ∈ mu, 0 < a) :
    ∑ j ∈ mu.toFinset, localCompleteCycleWeight (mu.erase j) =
      (mu.sum : ℚ) * localCompleteCycleWeight mu := by
  calc
    ∑ j ∈ mu.toFinset, localCompleteCycleWeight (mu.erase j) =
        ∑ j ∈ mu.toFinset,
          ((j * mu.count j : ℕ) : ℚ) * localCompleteCycleWeight mu := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [localCompleteCycleWeight_erase (by simpa using hj) hpos]
    _ = (∑ j ∈ mu.toFinset, ((j * mu.count j : ℕ) : ℚ)) *
        localCompleteCycleWeight mu := by
      rw [Finset.sum_mul]
    _ = (mu.sum : ℚ) * localCompleteCycleWeight mu := by
      have hsum : ∑ j ∈ mu.toFinset, j * mu.count j = mu.sum := by
        have h := (Finset.sum_multiset_map_count mu id).symm
        simp only [id_eq, nsmul_eq_mul, Nat.cast_id, mul_comm] at h
        simpa only [Multiset.map_id'] using h
      rw [show (∑ j ∈ mu.toFinset,
          ((j * mu.count j : ℕ) : ℚ)) = (mu.sum : ℚ) by
        exact_mod_cast hsum]

/-- Total complete-cycle-index mass of partitions of `n` satisfying `A`. -/
def localPartitionMass (n : ℕ) (A : Multiset ℕ → Prop)
    [DecidablePred A] : ℚ :=
  ∑ p : Nat.Partition n, if A p.parts then localCompleteCycleWeight p.parts else 0

theorem localPartitionMass_eq_completeCycleTypeMass
    (n : ℕ) (A : Multiset ℕ → Prop) [DecidablePred A] :
    localPartitionMass n A = completeCycleTypeMass n A := by
  rfl

/-- Exact distinguished-part recurrence for `localPartitionMass`. -/
theorem localPartitionMass_recursion (n : ℕ) (A : Multiset ℕ → Prop)
    [DecidablePred A] :
    (n : ℚ) * localPartitionMass n A =
      ∑ j ∈ Finset.Icc 1 n, ∑ q : Nat.Partition (n - j),
        if A (j ::ₘ q.parts) then localCompleteCycleWeight q.parts else 0 := by
  classical
  calc
    (n : ℚ) * localPartitionMass n A =
        ∑ p : Nat.Partition n, (n : ℚ) *
          (if A p.parts then localCompleteCycleWeight p.parts else 0) := by
      simp [localPartitionMass, Finset.mul_sum]
    _ = ∑ p : Nat.Partition n, ∑ j ∈ Finset.Icc 1 n,
          if j ∈ p.parts then
            (if A p.parts then localCompleteCycleWeight (p.parts.erase j) else 0)
          else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases hA : A p.parts
      · simp only [hA, if_true]
        rw [← Finset.sum_filter]
        have hfilter :
            (Finset.Icc 1 n).filter (fun j ↦ j ∈ p.parts) =
              p.parts.toFinset := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_Icc,
            Multiset.mem_toFinset]
          constructor
          · exact fun h ↦ h.2
          · intro hj
            exact ⟨⟨p.parts_pos hj,
              (Multiset.le_sum_of_mem hj).trans_eq p.parts_sum⟩, hj⟩
        rw [hfilter]
        rw [show (n : ℚ) = (p.parts.sum : ℚ) by
          exact_mod_cast p.parts_sum.symm]
        exact (sum_localCompleteCycleWeight_erase p.parts
          (fun a ha ↦ p.parts_pos ha)).symm
      · simp [hA]
    _ = ∑ j ∈ Finset.Icc 1 n, ∑ p : Nat.Partition n,
          if j ∈ p.parts then
            (if A p.parts then localCompleteCycleWeight (p.parts.erase j) else 0)
          else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ j ∈ Finset.Icc 1 n,
          ∑ p : {p : Nat.Partition n // j ∈ p.parts},
            if A p.1.parts then localCompleteCycleWeight (p.1.parts.erase j) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_filter]
      rw [← Finset.sum_subtype_eq_sum_filter]
      simp
    _ = ∑ j ∈ Finset.Icc 1 n, ∑ q : Nat.Partition (n - j),
          if A (j ::ₘ q.parts) then localCompleteCycleWeight q.parts else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_Icc.mp hj
      apply Fintype.sum_equiv
        (Nat.Partition.partitionWithPartEquiv hj'.1 hj'.2)
      intro p
      rw [Nat.Partition.partitionWithPartEquiv_apply_parts]
      rw [Multiset.cons_erase p.2]

/-- Every part of `mu` belongs to the finite set `D`. -/
def AllPartsIn (D : Finset ℕ) (mu : Multiset ℕ) : Prop :=
  ∀ d ∈ mu, d ∈ D

instance (D : Finset ℕ) : DecidablePred (AllPartsIn D) :=
  fun mu ↦ by
    unfold AllPartsIn
    infer_instance

/-- Cycle-index mass of full cycle partitions all of whose parts lie in
`D`.  Fixed points are parts of length one here. -/
noncomputable def restrictedPartitionMass (D : Finset ℕ) (n : ℕ) : ℚ := by
  classical
  exact localPartitionMass n (AllPartsIn D)

/-- Exact distinguished-cycle recursion for a restricted full-cycle mass. -/
theorem restrictedPartitionMass_recursion (D : Finset ℕ) {n : ℕ}
    (hn : 0 < n) :
    restrictedPartitionMass D n =
      (1 / (n : ℚ)) * ∑ j ∈ Finset.Icc 1 n,
        if j ∈ D then restrictedPartitionMass D (n - j) else 0 := by
  classical
  have hrec := localPartitionMass_recursion n (AllPartsIn D)
  have hrhs :
      (∑ j ∈ Finset.Icc 1 n, ∑ q : Nat.Partition (n - j),
        if AllPartsIn D (j ::ₘ q.parts) then localCompleteCycleWeight q.parts else 0) =
      ∑ j ∈ Finset.Icc 1 n,
        if j ∈ D then restrictedPartitionMass D (n - j) else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ D
    · simp only [hj, if_true]
      unfold restrictedPartitionMass localPartitionMass AllPartsIn
      apply Finset.sum_congr rfl
      intro q _
      simp only [Multiset.mem_cons, forall_eq_or_imp]
      simp [hj]
    · simp only [hj, if_false]
      apply Finset.sum_eq_zero
      intro q _
      simp [AllPartsIn, hj]
  rw [hrhs] at hrec
  rw [restrictedPartitionMass]
  rw [one_div_mul_eq_div]
  exact (eq_div_iff (by exact_mod_cast hn.ne')).2 (by
    simpa [mul_comm] using hrec)

/-- A restricted cycle-index mass is a subprobability.  This proof uses only
the distinguished-cycle recurrence, so no measure-theoretic probability
space is needed. -/
theorem restrictedPartitionMass_le_one (D : Finset ℕ) (n : ℕ) :
    restrictedPartitionMass D n ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hn : n = 0
      · subst n
        simp only [restrictedPartitionMass, localPartitionMass,
          localCompleteCycleWeight, localCompleteCycleDenominator,
          Fintype.sum_unique]
        split_ifs <;> norm_num
      · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        rw [restrictedPartitionMass_recursion D hnpos]
        have hterm : ∀ j ∈ Finset.Icc 1 n,
            (if j ∈ D then restrictedPartitionMass D (n - j) else 0) ≤ 1 := by
          intro j hj
          split_ifs
          · apply ih
            exact Nat.sub_lt hnpos (Finset.mem_Icc.mp hj).1
          · norm_num
        have hsum :
            (∑ j ∈ Finset.Icc 1 n,
              if j ∈ D then restrictedPartitionMass D (n - j) else 0) ≤
              (n : ℚ) := by
          calc
            _ ≤ ∑ _j ∈ Finset.Icc 1 n, (1 : ℚ) := by
              exact Finset.sum_le_sum fun j hj ↦ hterm j hj
            _ = (n : ℚ) := by simp
        have hinv : 0 ≤ (1 / (n : ℚ)) := by positivity
        calc
          (1 / (n : ℚ)) *
              (∑ j ∈ Finset.Icc 1 n,
                if j ∈ D then restrictedPartitionMass D (n - j) else 0) ≤
              (1 / (n : ℚ)) * n :=
            mul_le_mul_of_nonneg_left hsum hinv
          _ = 1 := by field_simp

/-- One exposure of a distinguished cycle bounds restricted mass by the
number of allowed lengths divided by the degree. -/
theorem restrictedPartitionMass_le_card_div (D : Finset ℕ) {n : ℕ}
    (hn : 0 < n) :
    restrictedPartitionMass D n ≤ (D.card : ℚ) / n := by
  rw [restrictedPartitionMass_recursion D hn]
  have hsum :
      (∑ j ∈ Finset.Icc 1 n,
        if j ∈ D then restrictedPartitionMass D (n - j) else 0) ≤
        (D.card : ℚ) := by
    rw [← Finset.sum_filter]
    calc
      ∑ j ∈ (Finset.Icc 1 n).filter (fun j ↦ j ∈ D),
          restrictedPartitionMass D (n - j) ≤
          ∑ _j ∈ (Finset.Icc 1 n).filter (fun j ↦ j ∈ D),
            (1 : ℚ) := by
        exact Finset.sum_le_sum fun j _ ↦ restrictedPartitionMass_le_one D (n - j)
      _ = (((Finset.Icc 1 n).filter (fun j ↦ j ∈ D)).card : ℚ) := by simp
      _ ≤ (D.card : ℚ) := by
        exact_mod_cast Finset.card_le_card (fun j hj ↦ (Finset.mem_filter.mp hj).2)
  calc
    (1 / (n : ℚ)) *
        (∑ j ∈ Finset.Icc 1 n,
          if j ∈ D then restrictedPartitionMass D (n - j) else 0) ≤
        (1 / (n : ℚ)) * D.card :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (D.card : ℚ) / n := by field_simp

private theorem sum_Icc_if_mem_le_card_mul
    (D : Finset ℕ) (n : ℕ) (f : ℕ → ℚ) {B : ℚ}
    (hB : 0 ≤ B)
    (hf : ∀ j ∈ Finset.Icc 1 n, j ∈ D → f j ≤ B) :
    (∑ j ∈ Finset.Icc 1 n, if j ∈ D then f j else 0) ≤
      (D.card : ℚ) * B := by
  rw [← Finset.sum_filter]
  calc
    ∑ j ∈ (Finset.Icc 1 n).filter (fun j ↦ j ∈ D), f j ≤
        ∑ _j ∈ (Finset.Icc 1 n).filter (fun j ↦ j ∈ D), B := by
      apply Finset.sum_le_sum
      intro j hj
      exact hf j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2
    _ = (((Finset.Icc 1 n).filter (fun j ↦ j ∈ D)).card : ℚ) * B := by
      simp
    _ ≤ (D.card : ℚ) * B := by
      apply mul_le_mul_of_nonneg_right _ hB
      exact_mod_cast Finset.card_le_card
        (fun j hj ↦ (Finset.mem_filter.mp hj).2)

/-- Two iterations of the distinguished-cycle recurrence with a uniform
lower bound on the residual degree. -/
theorem restrictedPartitionMass_le_card_sq_div
    (D : Finset ℕ) {n L : ℕ} (hn : 0 < n) (hL : 0 < L)
    (hres : ∀ d ∈ Finset.Icc 1 n, d ∈ D → L ≤ n - d) :
    restrictedPartitionMass D n ≤
      (D.card : ℚ) ^ 2 / ((n : ℚ) * L) := by
  rw [restrictedPartitionMass_recursion D hn]
  have hcard : (0 : ℚ) ≤ D.card := by positivity
  have hB : (0 : ℚ) ≤ (D.card : ℚ) / L := by positivity
  have hterm : ∀ d ∈ Finset.Icc 1 n, d ∈ D →
      restrictedPartitionMass D (n - d) ≤ (D.card : ℚ) / L := by
    intro d hd hdD
    have hresNat := hres d hd hdD
    have hnd : 0 < n - d := hL.trans_le hresNat
    refine (restrictedPartitionMass_le_card_div D hnd).trans ?_
    have hresQ : (L : ℚ) ≤ ((n - d : ℕ) : ℚ) := by exact_mod_cast hresNat
    exact div_le_div_of_nonneg_left hcard (by positivity) hresQ
  have hsum := sum_Icc_if_mem_le_card_mul D n
    (fun d ↦ restrictedPartitionMass D (n - d)) hB hterm
  calc
    (1 / (n : ℚ)) *
        (∑ d ∈ Finset.Icc 1 n,
          if d ∈ D then restrictedPartitionMass D (n - d) else 0) ≤
        (1 / (n : ℚ)) * ((D.card : ℚ) * (D.card / L)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (D.card : ℚ) ^ 2 / ((n : ℚ) * L) := by field_simp

/-- Three recurrence iterations, with uniform lower bounds after the first
and second exposed cycle. -/
theorem restrictedPartitionMass_le_card_cube_div
    (D : Finset ℕ) {n L₁ L₂ : ℕ}
    (hn : 0 < n) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hres₁ : ∀ d ∈ Finset.Icc 1 n, d ∈ D → L₁ ≤ n - d)
    (hres₂ : ∀ d ∈ Finset.Icc 1 n, d ∈ D →
      ∀ e ∈ Finset.Icc 1 (n - d), e ∈ D → L₂ ≤ n - d - e) :
    restrictedPartitionMass D n ≤
      (D.card : ℚ) ^ 3 / ((n : ℚ) * L₁ * L₂) := by
  rw [restrictedPartitionMass_recursion D hn]
  have hcardSq : (0 : ℚ) ≤ (D.card : ℚ) ^ 2 := sq_nonneg _
  have hB : (0 : ℚ) ≤ (D.card : ℚ) ^ 2 / (L₁ * L₂) := by positivity
  have hterm : ∀ d ∈ Finset.Icc 1 n, d ∈ D →
      restrictedPartitionMass D (n - d) ≤
        (D.card : ℚ) ^ 2 / (L₁ * L₂) := by
    intro d hd hdD
    have hres₁Nat := hres₁ d hd hdD
    have hnd : 0 < n - d := hL₁.trans_le hres₁Nat
    have htwo := restrictedPartitionMass_le_card_sq_div D hnd hL₂
      (hres₂ d hd hdD)
    refine htwo.trans ?_
    have hres₁Q : (L₁ : ℚ) ≤ ((n - d : ℕ) : ℚ) := by exact_mod_cast hres₁Nat
    apply div_le_div_of_nonneg_left hcardSq (by positivity)
    exact mul_le_mul_of_nonneg_right hres₁Q (by positivity)
  have hsum := sum_Icc_if_mem_le_card_mul D n
    (fun d ↦ restrictedPartitionMass D (n - d)) hB hterm
  calc
    (1 / (n : ℚ)) *
        (∑ d ∈ Finset.Icc 1 n,
          if d ∈ D then restrictedPartitionMass D (n - d) else 0) ≤
        (1 / (n : ℚ)) *
          ((D.card : ℚ) * ((D.card : ℚ) ^ 2 / (L₁ * L₂))) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (D.card : ℚ) ^ 3 / ((n : ℚ) * L₁ * L₂) := by
      field_simp

/-! ## Divisors other than the long and half-long lengths -/

/-- Positive divisors of `m`, with `m` and the possible half-divisor `m/2`
removed. -/
def reducedDivisors (m : ℕ) : Finset ℕ :=
  m.divisors.filter fun d ↦ d < m ∧ 2 * d ≠ m

@[simp] theorem mem_reducedDivisors {m d : ℕ} :
    d ∈ reducedDivisors m ↔ d ∣ m ∧ d < m ∧ 2 * d ≠ m := by
  by_cases hm : m = 0
  · subst m
    simp [reducedDivisors]
  · simp [reducedDivisors, hm]

theorem reducedDivisors_card_le_divisors_card (m : ℕ) :
    (reducedDivisors m).card ≤ m.divisors.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

/-- A proper divisor other than `m/2` is at most `m/3`. -/
theorem three_mul_le_of_mem_reducedDivisors {m d : ℕ}
    (hm : 0 < m) (hd : d ∈ reducedDivisors m) :
    3 * d ≤ m := by
  rcases (mem_reducedDivisors.mp hd) with ⟨hdvd, hdlt, hdhalf⟩
  obtain ⟨k, rfl⟩ := hdvd
  have hdpos : 0 < d := by
    by_contra hdz
    simp only [Nat.not_lt, Nat.le_zero] at hdz
    subst d
    simp at hm
  have hk : 1 < k := by
    have : d * 1 < d * k := by simpa using hdlt
    exact (Nat.mul_lt_mul_left hdpos).mp this
  have hkne : k ≠ 2 := by
    intro hk2
    subst k
    apply hdhalf
    omega
  have hkthree : 3 ≤ k := by omega
  simpa [mul_comm, mul_left_comm] using Nat.mul_le_mul_left d hkthree

/-- Three recurrence exposures, with the integer-rounding losses absorbed
into the sharp constant `9/2`. -/
theorem restrictedPartitionMass_small_parts_full_bound
    (D : Finset ℕ) {m r : ℕ} (hm : 0 < m)
    (hsmall : ∀ d ∈ D, 3 * d ≤ m) :
    restrictedPartitionMass D (m + r) ≤
      9 * (D.card : ℚ) ^ 3 / (2 * (m : ℚ) ^ 3) := by
  let L₁ := m - m / 3
  let L₂ := m - 2 * (m / 3)
  have hmulDiv : 3 * (m / 3) ≤ m := Nat.mul_div_le m 3
  have hL₁pos : 0 < L₁ := by
    dsimp [L₁]
    omega
  have hL₂pos : 0 < L₂ := by
    dsimp [L₂]
    omega
  have hbase := restrictedPartitionMass_le_card_cube_div D
    (n := m + r) (L₁ := L₁) (L₂ := L₂)
    (by omega) hL₁pos hL₂pos
    (by
      intro d hd hdD
      have hdsmall := hsmall d hdD
      dsimp [L₁]
      omega)
    (by
      intro d hd hdD e he heD
      have hdsmall := hsmall d hdD
      have hesmall := hsmall e heD
      dsimp [L₂]
      omega)
  refine hbase.trans ?_
  have hL₁Nat : 2 * m ≤ 3 * L₁ := by
    dsimp [L₁]
    omega
  have hL₂Nat : m ≤ 3 * L₂ := by
    dsimp [L₂]
    omega
  have hnNat : m ≤ m + r := Nat.le_add_right m r
  have hL₁Q : (2 : ℚ) * m ≤ 3 * L₁ := by exact_mod_cast hL₁Nat
  have hL₂Q : (m : ℚ) ≤ 3 * L₂ := by exact_mod_cast hL₂Nat
  have hnQ : (m : ℚ) ≤ m + r := by exact_mod_cast hnNat
  have hab : (2 : ℚ) * m * m ≤ (3 * L₁) * (3 * L₂) :=
    mul_le_mul hL₁Q hL₂Q (by positivity) (by positivity)
  have hden : (2 : ℚ) * m ^ 3 ≤
      9 * (((m + r : ℕ) : ℚ) * L₁ * L₂) := by
    have h := mul_le_mul hnQ hab (by positivity) (by positivity)
    calc
      (2 : ℚ) * m ^ 3 = (m : ℚ) * (2 * m * m) := by ring
      _ ≤ ((m : ℚ) + r) * ((3 : ℚ) * L₁ * (3 * L₂)) := h
      _ = 9 * (((m + r : ℕ) : ℚ) * L₁ * L₂) := by
        push_cast
        ring
  have hden' : (2 / 9 : ℚ) * m ^ 3 ≤
      (((m + r : ℕ) : ℚ) * L₁ * L₂) := by
    nlinarith
  calc
    (D.card : ℚ) ^ 3 /
          (((m + r : ℕ) : ℚ) * L₁ * L₂) ≤
        (D.card : ℚ) ^ 3 / ((2 / 9 : ℚ) * m ^ 3) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden'
    _ = 9 * (D.card : ℚ) ^ 3 / (2 * (m : ℚ) ^ 3) := by
      field_simp

/-- Two recurrence exposures after removing one half-cycle. -/
theorem restrictedPartitionMass_small_parts_half_bound
    (D : Finset ℕ) {m h r : ℕ} (hm : 0 < m) (hmh : m = 2 * h)
    (_hr : 2 * r < m) (hsmall : ∀ d ∈ D, 3 * d ≤ m) :
    restrictedPartitionMass D (h + r) ≤
      12 * (D.card : ℚ) ^ 2 / (m : ℚ) ^ 2 := by
  let L := h - m / 3
  have hmulDiv : 3 * (m / 3) ≤ m := Nat.mul_div_le m 3
  have hLpos : 0 < L := by
    dsimp [L]
    omega
  have hbase := restrictedPartitionMass_le_card_sq_div D
    (n := h + r) (L := L) (by omega) hLpos
    (by
      intro d hd hdD
      have hdsmall := hsmall d hdD
      dsimp [L]
      omega)
  refine hbase.trans ?_
  have hnNat : m ≤ 2 * (h + r) := by omega
  have hLNat : m ≤ 6 * L := by
    dsimp [L]
    omega
  have hnQ : (m : ℚ) ≤ 2 * (h + r : ℕ) := by exact_mod_cast hnNat
  have hLQ : (m : ℚ) ≤ 6 * L := by exact_mod_cast hLNat
  have hden : (m : ℚ) ^ 2 ≤
      12 * (((h + r : ℕ) : ℚ) * L) := by
    have hmul := mul_le_mul hnQ hLQ (by positivity) (by positivity)
    nlinarith
  have hden' : (1 / 12 : ℚ) * m ^ 2 ≤
      (((h + r : ℕ) : ℚ) * L) := by
    nlinarith
  calc
    (D.card : ℚ) ^ 2 / (((h + r : ℕ) : ℚ) * L) ≤
        (D.card : ℚ) ^ 2 / ((1 / 12 : ℚ) * m ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden'
    _ = 12 * (D.card : ℚ) ^ 2 / (m : ℚ) ^ 2 := by
      field_simp

theorem reducedDivisorMass_full_sharp {m r : ℕ} (hm : 0 < m) :
    restrictedPartitionMass (reducedDivisors m) (m + r) ≤
      9 * ((reducedDivisors m).card : ℚ) ^ 3 /
        (2 * (m : ℚ) ^ 3) :=
  restrictedPartitionMass_small_parts_full_bound (reducedDivisors m) hm
    (fun _d hd ↦ three_mul_le_of_mem_reducedDivisors hm hd)

theorem reducedDivisorMass_half_sharp {m h r : ℕ} (hm : 0 < m)
    (hmh : m = 2 * h) (hr : 2 * r < m) :
    restrictedPartitionMass (reducedDivisors m) (h + r) ≤
      12 * ((reducedDivisors m).card : ℚ) ^ 2 / (m : ℚ) ^ 2 :=
  restrictedPartitionMass_small_parts_half_bound (reducedDivisors m)
    hm hmh hr (fun _d hd ↦ three_mul_le_of_mem_reducedDivisors hm hd)

/-! ## Rewriting the non-long contribution with full cycle partitions -/

def NonLongFullCycleEvent (m : ℕ) (mu : Multiset ℕ) : Prop :=
  mu.lcm = m ∧ m ∉ mu

instance (m : ℕ) : DecidablePred (NonLongFullCycleEvent m) :=
  fun mu ↦ by
    unfold NonLongFullCycleEvent
    infer_instance

private theorem lcm_replicate_one (k : ℕ) :
    (Multiset.replicate k 1).lcm = 1 := by
  induction k with
  | zero => simp
  | succ k ih => simp [Multiset.replicate_succ, ih]

theorem lcm_completeCycleType {n : ℕ} {mu : Multiset ℕ}
    (_hmu : mu ∈ cycleTypes n) :
    (completeCycleType n mu).lcm = mu.lcm := by
  rw [completeCycleType, Multiset.lcm_add, lcm_replicate_one]
  simp

theorem mem_completeCycleType_iff_of_two_le {n m : ℕ}
    {mu : Multiset ℕ} (hm : 2 ≤ m) :
    m ∈ completeCycleType n mu ↔ m ∈ mu := by
  rw [completeCycleType, Multiset.mem_add]
  constructor
  · rintro (h | h)
    · exact h
    · rw [Multiset.mem_replicate] at h
      omega
  · exact Or.inl

/-- The rational non-long contribution is exactly the mass of full cycle
partitions of lcm `m` that contain no part `m`. -/
theorem nonLongCycleContribution_eq_localPartitionMass
    {n m : ℕ} (hm : 2 ≤ m) :
    nonLongCycleContribution n m =
      localPartitionMass n (NonLongFullCycleEvent m) := by
  rw [localPartitionMass_eq_completeCycleTypeMass,
    completeCycleTypeMass_eq_sum_cycleTypes]
  unfold nonLongCycleContribution nonLongOrderCycleTypes
  rw [← Finset.sum_filter]
  congr 1
  ext mu
  simp only [Finset.mem_filter, mem_orderCycleTypes]
  constructor
  · rintro ⟨⟨hvalid, hlcm⟩, hnot⟩
    exact ⟨hvalid, by
      simp [NonLongFullCycleEvent, lcm_completeCycleType hvalid,
        mem_completeCycleType_iff_of_two_le hm, hlcm, hnot]⟩
  · rintro ⟨hvalid, hevent⟩
    rw [NonLongFullCycleEvent, lcm_completeCycleType hvalid,
      mem_completeCycleType_iff_of_two_le hm] at hevent
    exact ⟨⟨hvalid, hevent.1⟩, hevent.2⟩

theorem localCompleteCycleWeight_cons_of_not_mem {h : ℕ}
    {mu : Multiset ℕ} (hh : 0 < h) (hnot : h ∉ mu)
    (hpos : ∀ a ∈ mu, 0 < a) :
    localCompleteCycleWeight (h ::ₘ mu) =
      (1 / (h : ℚ)) * localCompleteCycleWeight mu := by
  rw [localCompleteCycleWeight, localCompleteCycleWeight,
    localCompleteCycleDenominator_cons]
  have hden : 0 < localCompleteCycleDenominator mu := by
    unfold localCompleteCycleDenominator
    have : 0 < mu.prod := Multiset.prod_pos hpos
    positivity
  rw [Multiset.count_eq_zero.mpr hnot]
  norm_num
  field_simp

/-- Mass of full partitions with exactly one distinguished `h`-part and all
remaining parts reduced. -/
def oneHalfReducedMass (D : Finset ℕ) (n h : ℕ) : ℚ :=
  ∑ p : Nat.Partition n,
    if h ∈ p.parts then
      if p.parts.count h = 1 ∧ AllPartsIn D (p.parts.erase h) then
        localCompleteCycleWeight p.parts else 0
    else 0

/-- Removing the unique `h`-part factors its cycle-index weight by `1/h`. -/
theorem oneHalfReducedMass_eq {D : Finset ℕ} {n h : ℕ}
    (hh : 0 < h) (hhn : h ≤ n) :
    oneHalfReducedMass D n h =
      (1 / (h : ℚ)) * ∑ q : Nat.Partition (n - h),
        if h ∉ q.parts ∧ AllPartsIn D q.parts then
          localCompleteCycleWeight q.parts else 0 := by
  classical
  unfold oneHalfReducedMass
  rw [← Finset.sum_filter]
  rw [← Finset.sum_subtype_eq_sum_filter]
  rw [Finset.subtype_univ]
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv
    (Nat.Partition.partitionWithPartEquiv hh hhn)
  intro p
  rw [Nat.Partition.partitionWithPartEquiv_apply_parts]
  have hpcons : h ::ₘ p.1.parts.erase h = p.1.parts :=
    Multiset.cons_erase p.2
  have hpos : ∀ a ∈ p.1.parts.erase h, 0 < a := by
    intro a ha
    exact p.1.parts_pos (Multiset.mem_of_mem_erase ha)
  by_cases hone : p.1.parts.count h = 1
  · have hnot : h ∉ p.1.parts.erase h := by
      intro hmem
      have hcpos := Multiset.count_pos.mpr hmem
      rw [Multiset.count_erase_self] at hcpos
      omega
    simp only [hone, true_and]
    simp only [hnot, not_false_eq_true, true_and]
    rw [← hpcons, localCompleteCycleWeight_cons_of_not_mem hh hnot hpos]
    simp
  · have hmemErase : h ∈ p.1.parts.erase h := by
      rw [← Multiset.count_pos, Multiset.count_erase_self]
      have hcpos : 0 < p.1.parts.count h := Multiset.count_pos.mpr p.2
      omega
    simp [hone, hmemErase]

theorem oneHalfReducedMass_le {D : Finset ℕ} {n h : ℕ}
    (hh : 0 < h) (hhn : h ≤ n) :
    oneHalfReducedMass D n h ≤
      (1 / (h : ℚ)) * restrictedPartitionMass D (n - h) := by
  rw [oneHalfReducedMass_eq hh hhn]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold restrictedPartitionMass localPartitionMass
  apply Finset.sum_le_sum
  intro q _
  split_ifs <;>
    simp_all only [Finset.mem_univ, and_true, Std.le_refl, and_false,
      Decidable.not_not, not_false_eq_true]
  unfold localCompleteCycleWeight
  positivity

/-- Exact mass of the order event with exactly two half-length parts. -/
def twoHalfOrderMass (n m h : ℕ) : ℚ :=
  ∑ p : Nat.Partition n,
    if h ∈ p.parts then
      if NonLongFullCycleEvent m p.parts ∧ p.parts.count h = 2 then
        localCompleteCycleWeight p.parts else 0
    else 0

private theorem mem_reducedDivisors_of_nonLongEvent_of_ne_half
    {m h d : ℕ} (hm : 0 < m) (hmh : m = 2 * h)
    {mu : Multiset ℕ} (hevent : NonLongFullCycleEvent m mu)
    (hd : d ∈ mu) (hdh : d ≠ h) : d ∈ reducedDivisors m := by
  rw [mem_reducedDivisors]
  have hdvd : d ∣ m := by
    rw [← hevent.1]
    exact Multiset.dvd_lcm hd
  have hdle : d ≤ m := Nat.le_of_dvd hm hdvd
  have hdne : d ≠ m := fun hdm ↦ hevent.2 (hdm ▸ hd)
  refine ⟨hdvd, lt_of_le_of_ne hdle hdne, ?_⟩
  omega

private theorem allPartsIn_reduced_of_count_half_zero
    {m h : ℕ} (hm : 0 < m) (hmh : m = 2 * h)
    {mu : Multiset ℕ} (hevent : NonLongFullCycleEvent m mu)
    (hcount : mu.count h = 0) : AllPartsIn (reducedDivisors m) mu := by
  intro d hd
  apply mem_reducedDivisors_of_nonLongEvent_of_ne_half hm hmh hevent hd
  intro hdh
  subst d
  exact (Multiset.count_pos.mpr hd).ne' hcount

private theorem allPartsIn_erase_reduced_of_count_half_one
    {m h : ℕ} (hm : 0 < m) (hmh : m = 2 * h)
    {mu : Multiset ℕ} (hevent : NonLongFullCycleEvent m mu)
    (hcount : mu.count h = 1) :
    AllPartsIn (reducedDivisors m) (mu.erase h) := by
  intro d hd
  have hdmu := Multiset.mem_of_mem_erase hd
  apply mem_reducedDivisors_of_nonLongEvent_of_ne_half hm hmh hevent hdmu
  intro hdh
  subst d
  have hcpos : 0 < (mu.erase h).count h := Multiset.count_pos.mpr hd
  rw [Multiset.count_erase_self, hcount] at hcpos
  omega

/-- Split every non-long type into zero, one, or two half-cycles. -/
theorem nonLongPartitionMass_le_reduced_add_one_add_two
    {m h r : ℕ} (hm : 0 < m) (hmh : m = 2 * h)
    (hr : 2 * r < m) :
    localPartitionMass (m + r) (NonLongFullCycleEvent m) ≤
      restrictedPartitionMass (reducedDivisors m) (m + r) +
        oneHalfReducedMass (reducedDivisors m) (m + r) h +
          twoHalfOrderMass (m + r) m h := by
  unfold restrictedPartitionMass oneHalfReducedMass twoHalfOrderMass
  unfold localPartitionMass
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p _
  by_cases hevent : NonLongFullCycleEvent m p.parts
  · have hhpos : 0 < h := by omega
    have hcountle : p.parts.count h ≤ 2 := by
      have hsumle : p.parts.count h * h ≤ p.parts.sum := by
        by_cases hhmem : h ∈ p.parts
        · have hhmem' : h ∈ p.parts.toFinset := by simpa
          calc
            p.parts.count h * h = h * p.parts.count h := Nat.mul_comm _ _
            _ ≤ ∑ j ∈ p.parts.toFinset, j * p.parts.count j := by
              exact Finset.single_le_sum
                (fun j _ ↦ Nat.zero_le (j * p.parts.count j)) hhmem'
            _ = p.parts.sum := by
              have hsum := (Finset.sum_multiset_map_count p.parts id).symm
              simp only [id_eq, nsmul_eq_mul, Nat.cast_id, mul_comm] at hsum
              simpa only [Multiset.map_id'] using hsum
        · rw [Multiset.count_eq_zero.mpr hhmem]
          simp
      rw [p.parts_sum] at hsumle
      by_contra hnot
      have hthree : 3 ≤ p.parts.count h := by omega
      have hthreeMul : 3 * h ≤ p.parts.count h * h := by
        exact Nat.mul_le_mul_right h hthree
      omega
    rcases Nat.eq_zero_or_pos (p.parts.count h) with hzero | hpos
    · have hall := allPartsIn_reduced_of_count_half_zero hm hmh hevent hzero
      simp [hevent, hzero, hall]
    · rcases Nat.eq_or_lt_of_le hcountle with htwo | hlt
      · have hhmem : h ∈ p.parts := Multiset.count_pos.mp (by omega)
        simp [hevent, htwo, hhmem]
        split_ifs <;> simp [localCompleteCycleWeight]
      · have hone : p.parts.count h = 1 := by omega
        have hhmem : h ∈ p.parts := Multiset.count_pos.mp (by omega)
        have hall := allPartsIn_erase_reduced_of_count_half_one hm hmh hevent hone
        simp [hevent, hone, hhmem, hall]
        split_ifs <;> simp [localCompleteCycleWeight]
  · simp [hevent]
    split_ifs <;> simp [localCompleteCycleWeight]

def TwoHalfCycleEvent (m h : ℕ) (mu : Multiset ℕ) : Prop :=
  NonLongFullCycleEvent m mu ∧ mu.count h = 2

instance (m h : ℕ) : DecidablePred (TwoHalfCycleEvent m h) := fun _ ↦ by
  unfold TwoHalfCycleEvent
  infer_instance

def twoHalfCycleTypes (n m h : ℕ) : Finset (Multiset ℕ) :=
  (cycleTypes n).filter (TwoHalfCycleEvent m h)

def consTwoMultisetEmbedding (h : ℕ) : Multiset ℕ ↪ Multiset ℕ where
  toFun mu := h ::ₘ h ::ₘ mu
  inj' := by
    intro mu nu heq
    exact (Multiset.cons_inj_right h).mp ((Multiset.cons_inj_right h).mp heq)

theorem twoHalfOrderMass_eq_sum_twoHalfCycleTypes {n m h : ℕ}
    (hm : 2 ≤ m) (hh : 2 ≤ h) :
    twoHalfOrderMass n m h =
      ∑ mu ∈ twoHalfCycleTypes n m h, cycleWeight n mu := by
  have hmass : twoHalfOrderMass n m h =
      localPartitionMass n (TwoHalfCycleEvent m h) := by
    unfold twoHalfOrderMass localPartitionMass TwoHalfCycleEvent
    apply Finset.sum_congr rfl
    intro p _
    by_cases hc : p.parts.count h = 2
    · have hhmem : h ∈ p.parts := Multiset.count_pos.mp (by omega)
      simp [hc, hhmem]
    · simp [hc]
  rw [hmass, localPartitionMass_eq_completeCycleTypeMass,
    completeCycleTypeMass_eq_sum_cycleTypes]
  unfold twoHalfCycleTypes
  rw [← Finset.sum_filter]
  congr 1
  ext mu
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hmu, hevent⟩
    refine ⟨hmu, ?_⟩
    have hlcm := lcm_completeCycleType hmu
    have hhmem := mem_completeCycleType_iff_of_two_le (n := n) (mu := mu) hh
    have hmmem := mem_completeCycleType_iff_of_two_le (n := n) (mu := mu) hm
    have hcount : (completeCycleType n mu).count h = mu.count h := by
      have hnot : h ∉ Multiset.replicate (n - mu.sum) 1 := by
        simp only [Multiset.mem_replicate, not_and_or]
        right
        omega
      unfold completeCycleType
      rw [Multiset.count_add]
      rw [Multiset.count_eq_zero.mpr hnot]
      simp
    simpa only [TwoHalfCycleEvent, NonLongFullCycleEvent, hlcm, hmmem,
      hcount] using hevent
  · rintro ⟨hmu, hevent⟩
    refine ⟨hmu, ?_⟩
    have hlcm := lcm_completeCycleType hmu
    have hhmem := mem_completeCycleType_iff_of_two_le (n := n) (mu := mu) hh
    have hmmem := mem_completeCycleType_iff_of_two_le (n := n) (mu := mu) hm
    have hcount : (completeCycleType n mu).count h = mu.count h := by
      have hnot : h ∉ Multiset.replicate (n - mu.sum) 1 := by
        simp only [Multiset.mem_replicate, not_and_or]
        right
        omega
      unfold completeCycleType
      rw [Multiset.count_add]
      rw [Multiset.count_eq_zero.mpr hnot]
      simp
    simpa only [TwoHalfCycleEvent, NonLongFullCycleEvent, hlcm, hmmem,
      hcount] using hevent

theorem twoHalfCycleTypes_eq_map_exceptional {m h r : ℕ}
    (hmh : m = 2 * h) (hh : 2 ≤ h) (hr : r < h) :
    twoHalfCycleTypes (m + r) m h =
      (exceptionalHalfResidualTypes r m).map (consTwoMultisetEmbedding h) := by
  classical
  have hmpos : 0 < m := by omega
  ext nu
  constructor
  · intro hnu
    rw [Finset.mem_map]
    rw [show nu ∈ twoHalfCycleTypes (m + r) m h ↔
        nu ∈ cycleTypes (m + r) ∧ TwoHalfCycleEvent m h nu by
      simp [twoHalfCycleTypes]] at hnu
    let mu := (nu.erase h).erase h
    have hhmem : h ∈ nu := Multiset.count_pos.mp (by
      rw [hnu.2.2]
      norm_num)
    have hherase : h ∈ nu.erase h := Multiset.count_pos.mp (by
      rw [Multiset.count_erase_self, hnu.2.2]
      norm_num)
    have hcons1 : h ::ₘ nu.erase h = nu := Multiset.cons_erase hhmem
    have hcons2 : h ::ₘ mu = nu.erase h := Multiset.cons_erase hherase
    have hdecomp : h ::ₘ h ::ₘ mu = nu := by rw [hcons2, hcons1]
    have hmucycle : mu ∈ cycleTypes r := by
      rw [mem_cycleTypes]
      constructor
      · have hnusum := (mem_cycleTypes.mp hnu.1).1
        have hsum := congrArg Multiset.sum hdecomp
        simp only [Multiset.sum_cons] at hsum
        omega
      · intro a ha
        exact (mem_cycleTypes.mp hnu.1).2 a
          (by rw [← hdecomp]; simp [ha])
    refine ⟨mu, ?_, hdecomp⟩
    rw [mem_exceptionalHalfResidualTypes]
    refine ⟨hmucycle, ?_⟩
    have hlcm := hnu.2.1.1
    rw [← hdecomp] at hlcm
    simp only [Multiset.lcm_cons] at hlcm
    have hhalf : m / 2 = h := by omega
    rw [hhalf]
    calc
      Nat.lcm h mu.lcm = Nat.lcm (Nat.lcm h h) mu.lcm := by rw [Nat.lcm_self]
      _ = Nat.lcm h (Nat.lcm h mu.lcm) := Nat.lcm_assoc h h mu.lcm
      _ = m := hlcm
  · rw [Finset.mem_map]
    rintro ⟨mu, hmu, rfl⟩
    change h ::ₘ h ::ₘ mu ∈ twoHalfCycleTypes (m + r) m h
    rw [show h ::ₘ h ::ₘ mu ∈ twoHalfCycleTypes (m + r) m h ↔
        h ::ₘ h ::ₘ mu ∈ cycleTypes (m + r) ∧
      TwoHalfCycleEvent m h (h ::ₘ h ::ₘ mu) by
      simp [twoHalfCycleTypes]]
    have hmudata := mem_exceptionalHalfResidualTypes.mp hmu
    have hmucycle := mem_cycleTypes.mp hmudata.1
    have hhnot : h ∉ mu := by
      intro hhmu
      have hle : h ≤ mu.sum := Multiset.le_sum_of_mem hhmu
      omega
    have hmnot : m ∉ mu := by
      intro hmmu
      have hmle : m ≤ mu.sum := Multiset.le_sum_of_mem hmmu
      omega
    constructor
    · rw [mem_cycleTypes]
      constructor
      · simp only [Multiset.sum_cons]
        omega
      · intro a ha
        rcases Multiset.mem_cons.mp ha with rfl | ha
        · exact hh
        · rcases Multiset.mem_cons.mp ha with rfl | ha
          · exact hh
          · exact hmucycle.2 a ha
    · unfold TwoHalfCycleEvent NonLongFullCycleEvent
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp only [Multiset.lcm_cons]
        calc
          Nat.lcm h (Nat.lcm h mu.lcm) = Nat.lcm (Nat.lcm h h) mu.lcm :=
            (Nat.lcm_assoc h h mu.lcm).symm
          _ = Nat.lcm h mu.lcm := by rw [Nat.lcm_self]
          _ = m := by simpa [show m / 2 = h by omega] using hmudata.2
      · intro hmmem
        rcases Multiset.mem_cons.mp hmmem with hmh' | hmmem
        · omega
        · rcases Multiset.mem_cons.mp hmmem with hmh' | hmmem
          · omega
          · exact hmnot hmmem
      · simp [hhnot]

theorem twoHalfOrderMass_cast_eq_exceptionalHalfContribution {m h r : ℕ}
    (hmh : m = 2 * h) (hh : 2 ≤ h) (hr : r < h) :
    (twoHalfOrderMass (m + r) m h : ℝ) = exceptionalHalfContribution r m := by
  rw [twoHalfOrderMass_eq_sum_twoHalfCycleTypes (by omega) hh]
  rw [twoHalfCycleTypes_eq_map_exceptional hmh hh hr, Finset.sum_map]
  unfold exceptionalHalfContribution
  push_cast
  apply Finset.sum_congr rfl
  intro mu hmu
  change ((cycleWeight (m + r) (h ::ₘ h ::ₘ mu) : ℚ) : ℝ) = _
  rw [show m / 2 = h by omega]
  simp [cycleWeight, cycleWeightReal]

/-! ## Exact form of the error after removing the long cycle -/

/-- After the distinguished `(n-r)`-cycle has been removed, the local error
is exactly the non-long cycle-index contribution minus Beker's half-cycle
correction.  This identity contains no asymptotics. -/
theorem localError_eq_nonLong_sub_halfCycleCorrection
    {n r : ℕ} (hm : 2 ≤ n - r) (hrm : r < n - r)
    (hadm : Nat.lcmUpto r ∣ n - r) :
    orderProbability n (n - r) - localMainTerm n r =
      (nonLongCycleContribution n (n - r) : ℝ) -
        halfCycleCorrection n r := by
  have hsum : (n - r) + r = n :=
    Nat.sub_add_cancel (hrm.trans_le (Nat.sub_le n r)).le
  have hlong := orderProbability_eq_one_div_add_nonLong
    (r := r) (m := n - r) hm hrm hadm
  rw [hsum] at hlong
  rw [hlong, localMainTerm]
  ring

theorem twoHalfOrderMass_le_nonLongPartitionMass (n m h : ℕ) :
    twoHalfOrderMass n m h ≤
      localPartitionMass n (NonLongFullCycleEvent m) := by
  unfold twoHalfOrderMass localPartitionMass
  apply Finset.sum_le_sum
  intro p _
  by_cases hh : h ∈ p.parts <;>
    by_cases he : NonLongFullCycleEvent m p.parts <;>
      by_cases hc : p.parts.count h = 2 <;>
        simp [hh, he, hc, localCompleteCycleWeight]

theorem even_nonLong_sub_halfCycleCorrection_bound
    {m h r : ℕ} (hm : 4 ≤ m) (hmh : m = 2 * h)
    (hr : 2 * r < m) (hadm : Nat.lcmUpto r ∣ m) :
    0 ≤ (nonLongCycleContribution (m + r) m : ℝ) -
          halfCycleCorrection (m + r) r ∧
      (nonLongCycleContribution (m + r) m : ℝ) -
          halfCycleCorrection (m + r) r ≤
        29 * (divisorCount m : ℝ) ^ 3 / (m : ℝ) ^ 3 := by
  have hmpos : 0 < m := by omega
  have hm2 : 2 ≤ m := by omega
  have hh : 2 ≤ h := by omega
  have hrh : r < h := by omega
  have hhalf : m / 2 = h := by omega
  have hlocal := nonLongCycleContribution_eq_localPartitionMass
    (n := m + r) hm2
  have hsplit := nonLongPartitionMass_le_reduced_add_one_add_two
    hmpos hmh hr
  have hone := oneHalfReducedMass_le
    (D := reducedDivisors m) (n := m + r) (h := h) (by omega) (by omega)
  rw [show m + r - h = h + r by omega] at hone
  have hfull := reducedDivisorMass_full_sharp (m := m) (r := r) hmpos
  have hhalfmass := reducedDivisorMass_half_sharp hmpos hmh hr
  have htwoCorr :
      (twoHalfOrderMass (m + r) m h : ℝ) =
        halfCycleCorrection (m + r) r := by
    rw [twoHalfOrderMass_cast_eq_exceptionalHalfContribution hmh hh hrh]
    exact exceptionalHalfContribution_eq_halfCycleCorrection
      (by simpa [hhalf] using hrh) hadm
  have htwoLe := twoHalfOrderMass_le_nonLongPartitionMass (m + r) m h
  have hlower : 0 ≤ (nonLongCycleContribution (m + r) m : ℝ) -
      halfCycleCorrection (m + r) r := by
    rw [hlocal]
    exact sub_nonneg.mpr (by
      rw [← htwoCorr]
      exact_mod_cast htwoLe)
  have hupperRaw :
      (nonLongCycleContribution (m + r) m : ℝ) -
          halfCycleCorrection (m + r) r ≤
        (restrictedPartitionMass (reducedDivisors m) (m + r) : ℝ) +
          (oneHalfReducedMass (reducedDivisors m) (m + r) h : ℝ) := by
    rw [hlocal]
    have hsplitR :
        (localPartitionMass (m + r) (NonLongFullCycleEvent m) : ℝ) ≤
          (restrictedPartitionMass (reducedDivisors m) (m + r) : ℝ) +
            (oneHalfReducedMass (reducedDivisors m) (m + r) h : ℝ) +
              (twoHalfOrderMass (m + r) m h : ℝ) := by
      exact_mod_cast hsplit
    rw [htwoCorr] at hsplitR
    linarith
  have hupperMass :
      (restrictedPartitionMass (reducedDivisors m) (m + r) : ℝ) +
          (oneHalfReducedMass (reducedDivisors m) (m + r) h : ℝ) ≤
        9 * ((reducedDivisors m).card : ℝ) ^ 3 /
            (2 * (m : ℝ) ^ 3) +
          (1 / (h : ℝ)) *
            (12 * ((reducedDivisors m).card : ℝ) ^ 2 / (m : ℝ) ^ 2) := by
    have hfullR :
        (restrictedPartitionMass (reducedDivisors m) (m + r) : ℝ) ≤
          9 * ((reducedDivisors m).card : ℝ) ^ 3 /
            (2 * (m : ℝ) ^ 3) := by
      have hc :
          ((restrictedPartitionMass (reducedDivisors m) (m + r) : ℚ) : ℝ) ≤
            ((9 * ((reducedDivisors m).card : ℚ) ^ 3 /
              (2 * (m : ℚ) ^ 3) : ℚ) : ℝ) := Rat.cast_le.mpr hfull
      push_cast at hc
      simpa using hc
    have honeR :
        (oneHalfReducedMass (reducedDivisors m) (m + r) h : ℝ) ≤
          (1 / (h : ℝ)) *
            (restrictedPartitionMass (reducedDivisors m) (h + r) : ℝ) := by
      have hc :
          ((oneHalfReducedMass (reducedDivisors m) (m + r) h : ℚ) : ℝ) ≤
            (((1 / (h : ℚ)) *
              restrictedPartitionMass (reducedDivisors m) (h + r) : ℚ) : ℝ) :=
        Rat.cast_le.mpr hone
      push_cast at hc
      simpa using hc
    have hhalfmassR :
        (restrictedPartitionMass (reducedDivisors m) (h + r) : ℝ) ≤
          12 * ((reducedDivisors m).card : ℝ) ^ 2 / (m : ℝ) ^ 2 := by
      have hc :
          ((restrictedPartitionMass (reducedDivisors m) (h + r) : ℚ) : ℝ) ≤
            ((12 * ((reducedDivisors m).card : ℚ) ^ 2 /
              (m : ℚ) ^ 2 : ℚ) : ℝ) := Rat.cast_le.mpr hhalfmass
      push_cast at hc
      simpa using hc
    exact add_le_add hfullR
      (honeR.trans (mul_le_mul_of_nonneg_left hhalfmassR (by positivity)))
  have honeMem : 1 ∈ reducedDivisors m := by
    rw [mem_reducedDivisors]
    simp
    omega
  have hTOneNat : 1 ≤ (reducedDivisors m).card :=
    Finset.one_le_card.mpr ⟨1, honeMem⟩
  have hTOne : (1 : ℝ) ≤ ((reducedDivisors m).card : ℝ) := by
    exact_mod_cast hTOneNat
  have hTtauNat : (reducedDivisors m).card ≤ divisorCount m := by
    exact reducedDivisors_card_le_divisors_card m
  have hTtau : ((reducedDivisors m).card : ℝ) ≤ (divisorCount m : ℝ) := by
    exact_mod_cast hTtauNat
  have hT3 : ((reducedDivisors m).card : ℝ) ^ 3 ≤
      (divisorCount m : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hTtau 3
  have hT2T3 : ((reducedDivisors m).card : ℝ) ^ 2 ≤
      ((reducedDivisors m).card : ℝ) ^ 3 := by
    nlinarith [sq_nonneg (((reducedDivisors m).card : ℝ) - 1)]
  have henvelope :
      9 * ((reducedDivisors m).card : ℝ) ^ 3 /
            (2 * (m : ℝ) ^ 3) +
          (1 / (h : ℝ)) *
            (12 * ((reducedDivisors m).card : ℝ) ^ 2 / (m : ℝ) ^ 2) ≤
        29 * (divisorCount m : ℝ) ^ 3 / (m : ℝ) ^ 3 := by
    have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
    have hhR : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
    have hmhR : (m : ℝ) = 2 * h := by exact_mod_cast hmh
    field_simp [hhR.ne', hmR.ne']
    nlinarith
  exact ⟨hlower, hupperRaw.trans (hupperMass.trans henvelope)⟩

private theorem odd_nonLongPartitionMass_le_reduced {m r : ℕ}
    (hm : 0 < m) (hodd : ¬ 2 ∣ m) :
    localPartitionMass (m + r) (NonLongFullCycleEvent m) ≤
      restrictedPartitionMass (reducedDivisors m) (m + r) := by
  unfold restrictedPartitionMass localPartitionMass
  apply Finset.sum_le_sum
  intro p _
  by_cases hevent : NonLongFullCycleEvent m p.parts
  · have hall : AllPartsIn (reducedDivisors m) p.parts := by
      intro d hd
      rw [mem_reducedDivisors]
      have hdvd : d ∣ m := by
        rw [← hevent.1]
        exact Multiset.dvd_lcm hd
      have hdle := Nat.le_of_dvd hm hdvd
      have hdne : d ≠ m := fun hdm ↦ hevent.2 (hdm ▸ hd)
      refine ⟨hdvd, lt_of_le_of_ne hdle hdne, ?_⟩
      intro hdm
      apply hodd
      exact ⟨d, by omega⟩
    simp [hevent, hall]
  · simp [hevent]
    split_ifs <;> simp [localCompleteCycleWeight]

private theorem halfCycleCorrection_eq_zero_of_odd {m r : ℕ}
    (hodd : ¬ 2 ∣ m) (hadm : Nat.lcmUpto r ∣ m) :
    halfCycleCorrection (m + r) r = 0 := by
  have hrsmall : r ≤ 1 := by
    by_contra hr
    have htwo : 2 ∣ Nat.lcmUpto r :=
      Nat.dvd_lcmUpto (by omega) (by omega)
    exact hodd (htwo.trans hadm)
  simp [halfCycleCorrection, hrsmall]

theorem odd_nonLong_sub_halfCycleCorrection_bound
    {m r : ℕ} (hm : 4 ≤ m) (hodd : ¬ 2 ∣ m)
    (hadm : Nat.lcmUpto r ∣ m) :
    0 ≤ (nonLongCycleContribution (m + r) m : ℝ) -
          halfCycleCorrection (m + r) r ∧
      (nonLongCycleContribution (m + r) m : ℝ) -
          halfCycleCorrection (m + r) r ≤
        29 * (divisorCount m : ℝ) ^ 3 / (m : ℝ) ^ 3 := by
  have hmpos : 0 < m := by omega
  have hm2 : 2 ≤ m := by omega
  have hcorr := halfCycleCorrection_eq_zero_of_odd hodd hadm
  have hlocal := nonLongCycleContribution_eq_localPartitionMass
    (n := m + r) hm2
  have hsubset := odd_nonLongPartitionMass_le_reduced (r := r) hmpos hodd
  have hfull := reducedDivisorMass_full_sharp (m := m) (r := r) hmpos
  have hnonnegQ := nonLongCycleContribution_nonneg (m + r) m
  have hnonneg : 0 ≤ (nonLongCycleContribution (m + r) m : ℝ) := by
    exact_mod_cast hnonnegQ
  have hmass : (nonLongCycleContribution (m + r) m : ℝ) ≤
      9 * ((reducedDivisors m).card : ℝ) ^ 3 /
        (2 * (m : ℝ) ^ 3) := by
    rw [hlocal]
    have hsubsetR :
        (localPartitionMass (m + r) (NonLongFullCycleEvent m) : ℝ) ≤
          (restrictedPartitionMass (reducedDivisors m) (m + r) : ℝ) := by
      exact_mod_cast hsubset
    have hfullR :
        (restrictedPartitionMass (reducedDivisors m) (m + r) : ℝ) ≤
          9 * ((reducedDivisors m).card : ℝ) ^ 3 /
            (2 * (m : ℝ) ^ 3) := by
      have hc :
          ((restrictedPartitionMass (reducedDivisors m) (m + r) : ℚ) : ℝ) ≤
            ((9 * ((reducedDivisors m).card : ℚ) ^ 3 /
              (2 * (m : ℚ) ^ 3) : ℚ) : ℝ) := Rat.cast_le.mpr hfull
      push_cast at hc
      simpa using hc
    exact hsubsetR.trans hfullR
  have hTtau : ((reducedDivisors m).card : ℝ) ≤ (divisorCount m : ℝ) := by
    exact_mod_cast reducedDivisors_card_le_divisors_card m
  have hT3 : ((reducedDivisors m).card : ℝ) ^ 3 ≤
      (divisorCount m : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hTtau 3
  have henvelope :
      9 * ((reducedDivisors m).card : ℝ) ^ 3 /
          (2 * (m : ℝ) ^ 3) ≤
        29 * (divisorCount m : ℝ) ^ 3 / (m : ℝ) ^ 3 := by
    have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
    field_simp [hmR.ne']
    nlinarith [show 0 ≤ (divisorCount m : ℝ) ^ 3 by positivity]
  rw [hcorr]
  simp only [sub_zero]
  exact ⟨hnonneg, hmass.trans henvelope⟩

theorem nonLong_sub_halfCycleCorrection_bound
    {m r : ℕ} (hm : 4 ≤ m) (hr : 2 * r < m)
    (hadm : Nat.lcmUpto r ∣ m) :
    0 ≤ (nonLongCycleContribution (m + r) m : ℝ) -
          halfCycleCorrection (m + r) r ∧
      (nonLongCycleContribution (m + r) m : ℝ) -
          halfCycleCorrection (m + r) r ≤
        29 * (divisorCount m : ℝ) ^ 3 / (m : ℝ) ^ 3 := by
  by_cases heven : 2 ∣ m
  · let h := m / 2
    have hmh : m = 2 * h := by
      dsimp [h]
      simpa [Nat.mul_comm] using (Nat.div_mul_cancel heven).symm
    exact even_nonLong_sub_halfCycleCorrection_bound hm hmh hr hadm
  · exact odd_nonLong_sub_halfCycleCorrection_bound hm heven hadm

theorem abs_localError_le_divisor_envelope
    {n r : ℕ} (hm : 4 ≤ n - r) (hr : 2 * r < n - r)
    (hadm : Nat.lcmUpto r ∣ n - r) :
    |orderProbability n (n - r) - localMainTerm n r| ≤
      29 * (divisorCount (n - r) : ℝ) ^ 3 / ((n - r : ℕ) : ℝ) ^ 3 := by
  have hrn : r < n := by omega
  have hrm : r < n - r := by omega
  have hsum : (n - r) + r = n := Nat.sub_add_cancel hrn.le
  rw [localError_eq_nonLong_sub_halfCycleCorrection (by omega) hrm hadm]
  have hb := nonLong_sub_halfCycleCorrection_bound hm hr hadm
  rw [hsum] at hb
  rw [abs_of_nonneg hb.1]
  exact hb.2

/-- A uniform majorant for all admissible local errors in degree `n`. -/
noncomputable def localUniformError (n : ℕ) : ℝ :=
  232 * (n : ℝ) ^ (1 / 8 : ℝ) / (n : ℝ) ^ 3

theorem localUniformError_nonneg (n : ℕ) : 0 ≤ localUniformError n := by
  unfold localUniformError
  positivity

theorem tendsto_sq_mul_localUniformError :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * localUniformError n)
      atTop (nhds 0) := by
  have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (7 / 8 : ℝ))
      atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 8)).comp
      tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ ↦
      (232 : ℝ) / (n : ℝ) ^ (7 / 8 : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hpow
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  unfold localUniformError
  have hsumpow :
      (n : ℝ) ^ (7 / 8 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) = n := by
    rw [← Real.rpow_add hnR]
    norm_num
  field_simp [hnR.ne']
  simpa [mul_comm] using hsumpow.symm

theorem eventually_abs_localError_le_localUniformError :
    ∀ᶠ n : ℕ in atTop, ∀ r, r < n → Nat.lcmUpto r ∣ n - r →
      |orderProbability n (n - r) - localMainTerm n r| ≤
        localUniformError n := by
  obtain ⟨N₀, hN₀⟩ := exists_uniform_divisorCount_power_le_eighth 3 (by norm_num)
  filter_upwards [Nat.eventually_const_mul_lt_of_lcmUpto_dvd 3,
    eventually_ge_atTop (max N₀ 8)] with n hn hlarge
  intro r hrn hadm
  have h3r := hn r hrn hadm
  have hN₀n : N₀ ≤ n := (le_max_left N₀ 8).trans hlarge
  have hn8 : 8 ≤ n := (le_max_right N₀ 8).trans hlarge
  have hmpos : 1 ≤ n - r := by omega
  have hm4 : 4 ≤ n - r := by omega
  have htwor : 2 * r < n - r := by omega
  have hmn3 : n - r ≤ n ^ 3 := by
    have hn1 : 1 ≤ n := by omega
    calc
      n - r ≤ n := Nat.sub_le n r
      _ ≤ n ^ 3 := Nat.le_pow (by norm_num)
  have htau := hN₀ n hN₀n (n - r) hmpos hmn3
  have hfinite := abs_localError_le_divisor_envelope hm4 htwor hadm
  refine hfinite.trans ?_
  unfold localUniformError
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hmR : (0 : ℝ) < ((n - r : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (by omega)
  have hnmNat : n ≤ 2 * (n - r) := by omega
  have hnm : (n : ℝ) ≤ 2 * ((n - r : ℕ) : ℝ) := by exact_mod_cast hnmNat
  have hcube : (n : ℝ) ^ 3 ≤ 8 * ((n - r : ℕ) : ℝ) ^ 3 := by
    have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ n) hnm 3
    nlinarith
  have hinv : 1 / ((n - r : ℕ) : ℝ) ^ 3 ≤
      8 / (n : ℝ) ^ 3 := by
    rw [div_le_div_iff₀ (pow_pos hmR 3) (pow_pos hnR 3)]
    simpa [mul_comm] using hcube
  calc
    29 * (divisorCount (n - r) : ℝ) ^ 3 /
          ((n - r : ℕ) : ℝ) ^ 3 ≤
        29 * (n : ℝ) ^ (1 / 8 : ℝ) /
          ((n - r : ℕ) : ℝ) ^ 3 := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left htau (by norm_num)) (by positivity)
    _ = (29 * (n : ℝ) ^ (1 / 8 : ℝ)) *
          (1 / ((n - r : ℕ) : ℝ) ^ 3) := by ring
    _ ≤ (29 * (n : ℝ) ^ (1 / 8 : ℝ)) *
          (8 / (n : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = 232 * (n : ℝ) ^ (1 / 8 : ℝ) / (n : ℝ) ^ 3 := by ring

theorem orderProbability_hasUniformLocalExpansion :
    HasUniformLocalExpansion orderProbability := by
  refine ⟨localUniformError, localUniformError_nonneg,
    tendsto_sq_mul_localUniformError, ?_⟩
  exact eventually_abs_localError_le_localUniformError

/-! ## Uniform finite envelope -/

end

end

/-! ### Upstream module `ErdosProblems/Erdos1161/FirstCycle.lean` -/

section
/-!
# Exact distinguished-cycle recurrence for Erdős Problem 1161

`CycleRecursion` proves the pointed-partition identity.  This file identifies
that identity with the actual uniform order distribution on permutations and
packages the residual event used by the analytic estimates.
-/

open scoped BigOperators _root_.Finset

section

open _root_.Equiv

theorem lcm_completeCycleType_v1 {n : ℕ} {mu : Multiset ℕ}
    (_hmu : mu ∈ cycleTypes n) :
    (completeCycleType n mu).lcm = mu.lcm := by
  rw [completeCycleType, Multiset.lcm_add]
  have hones : (Multiset.replicate (n - mu.sum) 1).lcm = 1 := by
    induction n - mu.sum with
    | zero => simp
    | succ k ih => simp [Multiset.replicate_succ, ih]
  rw [hones]
  simp

/-- Number of residual permutations whose order, combined with an exposed
cycle of length `j`, is exactly `m`. -/
def residualOrderCount (r j m : ℕ) : ℕ :=
  cycleTypeEventCount r (fun mu ↦ Nat.lcm mu.lcm j = m)

/-- Exact rational probability of the residual success event. -/
def residualOrderProbability (r j m : ℕ) : ℚ :=
  (residualOrderCount r j m : ℚ) / (r.factorial : ℚ)

theorem residualOrderProbability_eq_completeCycleTypeMass
    (r j m : ℕ) :
    residualOrderProbability r j m =
      completeCycleTypeMass r (fun mu ↦ (j ::ₘ mu).lcm = m) := by
  rw [completeCycleTypeMass_eq_cycleTypeEventProbability]
  unfold residualOrderProbability residualOrderCount
  congr 2
  unfold cycleTypeEventCount
  apply congrArg Finset.card
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    Multiset.lcm_cons]
  rw [lcm_completeCycleType_v1 (show σ.cycleType ∈ cycleTypes r by
    rw [mem_cycleTypes]
    exact ⟨by simpa using σ.sum_cycleType_le,
      fun a ha ↦ Equiv.Perm.two_le_of_mem_cycleType ha⟩)]
  rw [Equiv.Perm.lcm_cycleType, Nat.lcm_comm]
  change Nat.lcm j (orderOf σ) = m ↔ Nat.lcm j (orderOf σ) = m
  rfl

theorem orderRationalProbability_eq_completeCycleTypeMass (n m : ℕ) :
    (orderCount n m : ℚ) / (n.factorial : ℚ) =
      completeCycleTypeMass n (fun mu ↦ mu.lcm = m) := by
  rw [completeCycleTypeMass_eq_sum_cycleTypes,
    orderCountRationalProbability_eq_sum_cycleWeight]
  have hsets :
      (cycleTypes n).filter
          (fun mu ↦ (completeCycleType n mu).lcm = m) =
        orderCycleTypes n m := by
    ext mu
    rw [mem_orderCycleTypes]
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hmu, hm⟩
      exact ⟨hmu, by rwa [lcm_completeCycleType_v1 hmu] at hm⟩
    · rintro ⟨hmu, hm⟩
      exact ⟨hmu, by rwa [lcm_completeCycleType_v1 hmu]⟩
  rw [← Finset.sum_filter]
  rw [hsets]

/-- Exact rational distinguished-cycle recurrence.  The summand indexed by
`r` is the residual event after exposing a cycle of length `n-r`. -/
theorem orderRationalProbability_recursion {n m : ℕ} (hn : 0 < n) :
    (orderCount n m : ℚ) / (n.factorial : ℚ) =
      (1 / n : ℚ) * ∑ r ∈ Finset.range n,
        residualOrderProbability r (n - r) m := by
  rw [orderRationalProbability_eq_completeCycleTypeMass]
  have hrec := completeCycleTypeMass_recursion n (fun mu ↦ mu.lcm = m)
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [one_div, inv_mul_eq_div, eq_div_iff hnq]
  rw [mul_comm, hrec]
  apply Finset.sum_bij (fun j _ ↦ n - j)
  · intro j hj
    rw [Finset.mem_range]
    exact Nat.sub_lt (by omega) (Finset.mem_Icc.mp hj).1
  · intro j₁ hj₁ j₂ hj₂ heq
    have h₁ := Finset.mem_Icc.mp hj₁
    have h₂ := Finset.mem_Icc.mp hj₂
    omega
  · intro r hr
    have hrn := Finset.mem_range.mp hr
    refine ⟨n - r, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      omega
    · omega
  · intro j hj
    rw [residualOrderProbability_eq_completeCycleTypeMass]
    have hjle := (Finset.mem_Icc.mp hj).2
    simp only [Nat.sub_sub_self hjle]
    rfl

theorem residualOrderProbability_eq_zero_of_not_dvd
    {r j m : ℕ} (hjd : ¬j ∣ m) :
    residualOrderProbability r j m = 0 := by
  have hcount : residualOrderCount r j m = 0 := by
    unfold residualOrderCount cycleTypeEventCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ _ hσ
    apply hjd
    rw [← hσ]
    exact Nat.dvd_lcm_right _ _
  rw [residualOrderProbability, hcount]
  simp

/-- The same recurrence with the automatic condition `n-r ∣ m` made
explicit. -/
theorem orderRationalProbability_recursion_filtered {n m : ℕ} (hn : 0 < n) :
    (orderCount n m : ℚ) / (n.factorial : ℚ) =
      (1 / n : ℚ) * ∑ r ∈ (Finset.range n).filter (fun r ↦ n - r ∣ m),
        residualOrderProbability r (n - r) m := by
  rw [orderRationalProbability_recursion hn]
  congr 1
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro r hrange hrnot
  apply residualOrderProbability_eq_zero_of_not_dvd
  intro hdvd
  apply hrnot
  simp [hrange, hdvd]

/-! ## The residual divisibility bound -/

/-- Number of permutations on `r` letters whose order divides `m`. -/
def orderDvdCount (r m : ℕ) : ℕ :=
  cycleTypeEventCount r (fun mu ↦ mu.lcm ∣ m)

/-- Rational probability that the order of a uniform permutation on `r`
letters divides `m`. -/
def orderDvdProbability (r m : ℕ) : ℚ :=
  (orderDvdCount r m : ℚ) / (r.factorial : ℚ)

theorem orderDvdProbability_eq_completeCycleTypeMass (r m : ℕ) :
    orderDvdProbability r m =
      completeCycleTypeMass r (fun mu ↦ mu.lcm ∣ m) := by
  rw [completeCycleTypeMass_eq_cycleTypeEventProbability]
  unfold orderDvdProbability orderDvdCount
  congr 2
  unfold cycleTypeEventCount
  apply congrArg Finset.card
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [lcm_completeCycleType_v1 (show σ.cycleType ∈ cycleTypes r by
    rw [mem_cycleTypes]
    exact ⟨by simpa using σ.sum_cycleType_le,
      fun a ha ↦ Equiv.Perm.two_le_of_mem_cycleType ha⟩)]

theorem orderDvdProbability_le_one (r m : ℕ) :
    orderDvdProbability r m ≤ 1 := by
  unfold orderDvdProbability orderDvdCount cycleTypeEventCount
  rw [div_le_one (by positivity : (0 : ℚ) < r.factorial)]
  exact_mod_cast (by
    simpa [Fintype.card_perm] using
      Finset.card_filter_le
        (Finset.univ : Finset (Perm (Fin r)))
        (fun σ : Perm (Fin r) ↦ orderOf σ ∣ m))

theorem residualOrderProbability_le_orderDvdProbability
    (r j m : ℕ) :
    residualOrderProbability r j m ≤ orderDvdProbability r m := by
  unfold residualOrderProbability orderDvdProbability
  apply div_le_div_of_nonneg_right
  · exact_mod_cast (show residualOrderCount r j m ≤ orderDvdCount r m by
      unfold residualOrderCount orderDvdCount cycleTypeEventCount
      apply Finset.card_le_card
      intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [← hσ]
      exact Nat.dvd_lcm_left _ _)
  · positivity

theorem orderDvdProbability_mul_eq_sum {r m : ℕ} :
    (r : ℚ) * orderDvdProbability r m =
      ∑ j ∈ Finset.Icc 1 r,
        if j ∣ m then orderDvdProbability (r - j) m else 0 := by
  rw [orderDvdProbability_eq_completeCycleTypeMass]
  rw [completeCycleTypeMass_recursion]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hjm : j ∣ m
  · simp only [hjm, if_true]
    rw [orderDvdProbability_eq_completeCycleTypeMass]
    unfold completeCycleTypeMass
    apply Finset.sum_congr rfl
    intro q _
    rw [Multiset.lcm_cons]
    rw [lcm_eq_nat_lcm]
    by_cases hq : q.parts.lcm ∣ m
    · have hlcm : j.lcm q.parts.lcm ∣ m :=
        Nat.lcm_dvd_iff.mpr ⟨hjm, hq⟩
      simp only [hlcm, hq, if_true]
    · have hlcm : ¬j.lcm q.parts.lcm ∣ m := by
        intro h
        exact hq (Nat.lcm_dvd_iff.mp h).2
      simp only [hlcm, hq, if_false]
  · simp only [hjm, if_false]
    apply Finset.sum_eq_zero
    intro q _
    rw [Multiset.lcm_cons]
    rw [lcm_eq_nat_lcm]
    have hlcm : ¬j.lcm q.parts.lcm ∣ m := by
      intro h
      exact hjm (Nat.lcm_dvd_iff.mp h).1
    simp only [hlcm, if_false]

private theorem card_Icc_divisors_le_divisors {r m : ℕ} (hm : 0 < m) :
    #((Finset.Icc 1 r).filter fun j ↦ j ∣ m) ≤ #m.divisors := by
  apply Finset.card_le_card
  intro j hj
  rw [Finset.mem_filter] at hj
  rw [Nat.mem_divisors]
  exact ⟨hj.2, hm.ne'⟩

/-- The standard bound obtained from the first-cycle recurrence:
`P(order(τ) ∣ m) ≤ τ(m)/r`. -/
theorem orderDvdProbability_le_divisors_card_div
    {r m : ℕ} (hr : 0 < r) (hm : 0 < m) :
    orderDvdProbability r m ≤ (#m.divisors : ℚ) / r := by
  rw [le_div_iff₀ (by exact_mod_cast hr : (0 : ℚ) < r)]
  have hrec := orderDvdProbability_mul_eq_sum (r := r) (m := m)
  calc
    orderDvdProbability r m * (r : ℚ) =
        (r : ℚ) * orderDvdProbability r m := by ring
    _ =
        ∑ j ∈ Finset.Icc 1 r,
          if j ∣ m then orderDvdProbability (r - j) m else 0 := hrec
    _ ≤ ∑ j ∈ Finset.Icc 1 r, if j ∣ m then (1 : ℚ) else 0 := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hjm : j ∣ m
      · simp [hjm, orderDvdProbability_le_one]
      · simp [hjm]
    _ = (#((Finset.Icc 1 r).filter fun j ↦ j ∣ m) : ℕ) := by
      rw [← Finset.sum_filter]
      simp
    _ ≤ (#m.divisors : ℕ) := by
      exact_mod_cast card_Icc_divisors_le_divisors (r := r) (m := m) hm

/-- Consumer-shaped residual bound. -/
theorem residualOrderProbability_le_divisors_card_div
    {r j m : ℕ} (hr : 0 < r) (hm : 0 < m) :
    residualOrderProbability r j m ≤ (#m.divisors : ℚ) / r :=
  (residualOrderProbability_le_orderDvdProbability r j m).trans
    (orderDvdProbability_le_divisors_card_div hr hm)

end

end

/-! ### Upstream module `ErdosProblems/Erdos1161/NearDivisor.lean` -/

/-!
# Concentration on a divisor close to the degree

This file isolates the short-interval arithmetic in the structural part of
Beker's argument.  The analytic large-order estimate supplies the integral
bound `m ^ 3 ≤ n ^ 4`.  Under that bound, two divisors of `m` cannot both
belong to the final `sqrt n` integers below `n`.

The second half of the file combines this uniqueness with the exact
distinguished-cycle recursion.  It is kept separate from the later
prime-power argument: its conclusion is the quantified statement that the
unique long first-cycle length has residual success probability close to one.
-/

/-! ## The short divisor interval -/

/-- Two divisors of `m` in `(w,n]` coincide if `m` times an upper bound for
the interval width is smaller than `(w+1)^2`. -/
theorem eq_of_dvd_of_mem_short_interval
    {m n w s a b : ℕ}
    (hm_pos : 0 < m) (ha : a ∣ m) (hb : b ∣ m)
    (hwa : w < a) (hwb : w < b)
    (han : a ≤ n) (hbn : b ≤ n)
    (hwidth : n - w ≤ s)
    (hsmall : m * s < (w + 1) ^ 2) :
    a = b := by
  by_contra hab
  have hlcm_le : Nat.lcm a b ≤ m :=
    Nat.le_of_dvd hm_pos (Nat.lcm_dvd ha hb)
  have hgcd_le : Nat.gcd a b ≤ s := by
    rcases lt_or_gt_of_ne hab with hab_lt | hba_lt
    · have hdiff_pos : 0 < b - a := by omega
      have hgcd_diff : Nat.gcd a b ∣ b - a :=
        Nat.dvd_sub (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_left a b)
      have hgcd_diff_le : Nat.gcd a b ≤ b - a :=
        Nat.le_of_dvd hdiff_pos hgcd_diff
      have hdiff_width : b - a ≤ n - w := by omega
      exact hgcd_diff_le.trans (hdiff_width.trans hwidth)
    · have hdiff_pos : 0 < a - b := by omega
      have hgcd_diff : Nat.gcd a b ∣ a - b :=
        Nat.dvd_sub (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
      have hgcd_diff_le : Nat.gcd a b ≤ a - b :=
        Nat.le_of_dvd hdiff_pos hgcd_diff
      have hdiff_width : a - b ≤ n - w := by omega
      exact hgcd_diff_le.trans (hdiff_width.trans hwidth)
  have hab_le : a * b ≤ m * s := by
    rw [← Nat.lcm_mul_gcd]
    exact Nat.mul_le_mul hlcm_le hgcd_le
  have hw1a : w + 1 ≤ a := by omega
  have hw1b : w + 1 ≤ b := by omega
  have hsq_le : (w + 1) ^ 2 ≤ a * b := by
    rw [pow_two]
    exact Nat.mul_le_mul hw1a hw1b
  omega

/-- The preceding interval lemma specialized to `(n - sqrt n,n]`. -/
theorem eq_of_dvd_of_mem_top_sqrt_interval
    {m n a b : ℕ}
    (hm_pos : 0 < m) (ha : a ∣ m) (hb : b ∣ m)
    (ha_lower : n - n.sqrt < a) (hb_lower : n - n.sqrt < b)
    (ha_upper : a ≤ n) (hb_upper : b ≤ n)
    (hsmall : m * n.sqrt < (n - n.sqrt + 1) ^ 2) :
    a = b := by
  exact eq_of_dvd_of_mem_short_interval (s := n.sqrt) hm_pos ha hb
    ha_lower hb_lower ha_upper hb_upper (by
      have hsqrt := Nat.sqrt_le_self n
      omega) hsmall

/-- The integral form of `m ≤ n^(4/3)` implies the separation inequality
once `64 * sqrt n < n`. -/
theorem mul_sqrt_lt_sq_sub_sqrt_add_one_of_cube_le_fourth
    {m n : ℕ} (hm_cube : m ^ 3 ≤ n ^ 4)
    (hn_large : 64 * n.sqrt < n) :
    m * n.sqrt < (n - n.sqrt + 1) ^ 2 := by
  set s := n.sqrt
  set t := n - s + 1
  have hs_sq : s ^ 2 ≤ n := by
    simpa [s] using Nat.sqrt_le' n
  have hs_cube : s ^ 3 ≤ n * s := by
    calc
      s ^ 3 = s ^ 2 * s := by ring
      _ ≤ n * s := Nat.mul_le_mul_right s hs_sq
  have htwo : 2 * s ≤ n := by
    simpa [s] using (show 2 * n.sqrt ≤ n by omega)
  have hnt : n ≤ 2 * t := by
    dsimp [t]
    omega
  by_contra hnot
  have hcontra : t ^ 2 ≤ m * s := Nat.le_of_not_gt hnot
  have ht_bound : t ^ 6 ≤ n ^ 5 * s := by
    calc
      t ^ 6 = (t ^ 2) ^ 3 := by ring
      _ ≤ (m * s) ^ 3 := Nat.pow_le_pow_left hcontra 3
      _ = m ^ 3 * s ^ 3 := by ring
      _ ≤ n ^ 4 * (n * s) := Nat.mul_le_mul hm_cube hs_cube
      _ = n ^ 5 * s := by ring
  have hn_lower : n ^ 6 ≤ 64 * t ^ 6 := by
    calc
      n ^ 6 ≤ (2 * t) ^ 6 := Nat.pow_le_pow_left hnt 6
      _ = 64 * t ^ 6 := by ring
  have hn_upper : 64 * t ^ 6 < n ^ 6 := by
    calc
      64 * t ^ 6 ≤ 64 * (n ^ 5 * s) := Nat.mul_le_mul_left 64 ht_bound
      _ = n ^ 5 * (64 * s) := by ring
      _ < n ^ 5 * n := by
        apply (Nat.mul_lt_mul_left (show 0 < n ^ 5 by
          have : 0 < n := by omega
          positivity)).2
        simpa [s] using hn_large
      _ = n ^ 6 := by ring
  omega

/-- The explicit cutoff `4096 < n` guarantees `64 * sqrt n < n`. -/
theorem sixtyFour_mul_sqrt_lt_of_4096_lt {n : ℕ} (hn : 4096 < n) :
    64 * n.sqrt < n := by
  have hs_lower : 64 ≤ n.sqrt := by
    rw [Nat.le_sqrt']
    norm_num
    omega
  rcases hs_lower.eq_or_lt with hs | hs
  · omega
  · have hs_sq : n.sqrt ^ 2 ≤ n := Nat.sqrt_le' n
    nlinarith

/-- Under the cubed integral form of `m ≤ n^(4/3)`, the divisors of `m`
in `(n - sqrt n,n]` form a subsingleton. -/
theorem nearDivisors_subsingleton_of_cube_le_fourth
    {m n : ℕ} (hm_pos : 0 < m) (hm_cube : m ^ 3 ≤ n ^ 4)
    (hn_large : 4096 < n) :
    Set.Subsingleton {d : ℕ | d ∣ m ∧ n - n.sqrt < d ∧ d ≤ n} := by
  intro a ha b hb
  exact eq_of_dvd_of_mem_top_sqrt_interval hm_pos ha.1 hb.1
    ha.2.1 hb.2.1 ha.2.2 hb.2.2
    (mul_sqrt_lt_sq_sub_sqrt_add_one_of_cube_le_fourth hm_cube
      (sixtyFour_mul_sqrt_lt_of_4096_lt hn_large))

/-! ## An exact finite concentration lemma -/

/-- The positive divisors of `m` which can occur as first-cycle lengths in
degree `n`. -/
def boundedDivisors (n m : ℕ) : Finset ℕ :=
  m.divisors.filter fun d ↦ d ≤ n

/-- The first-cycle lengths in the final `sqrt n` integers. -/
def nearDivisors (n m : ℕ) : Finset ℕ :=
  (boundedDivisors n m).filter fun d ↦ n - n.sqrt < d

/-- The complementary first-cycle lengths, whose residual degree is at
least `sqrt n`. -/
def farDivisors (n m : ℕ) : Finset ℕ :=
  (boundedDivisors n m).filter fun d ↦ d ≤ n - n.sqrt

@[simp]
theorem mem_boundedDivisors {n m d : ℕ} (hm : 0 < m) :
    d ∈ boundedDivisors n m ↔ d ∣ m ∧ d ≤ n := by
  simp [boundedDivisors, Nat.mem_divisors, hm.ne']

@[simp]
theorem mem_nearDivisors {n m d : ℕ} (hm : 0 < m) :
    d ∈ nearDivisors n m ↔ d ∣ m ∧ n - n.sqrt < d ∧ d ≤ n := by
  simp only [nearDivisors, Finset.mem_filter, mem_boundedDivisors hm]
  aesop

@[simp]
theorem mem_farDivisors {n m d : ℕ} (hm : 0 < m) :
    d ∈ farDivisors n m ↔ d ∣ m ∧ d ≤ n ∧ d ≤ n - n.sqrt := by
  simp only [farDivisors, Finset.mem_filter, mem_boundedDivisors hm]
  aesop

theorem sum_farDivisors_add_sum_nearDivisors
    (n m : ℕ) (f : ℕ → ℚ) :
    ∑ d ∈ farDivisors n m, f d
      + ∑ d ∈ nearDivisors n m, f d
      = ∑ d ∈ boundedDivisors n m, f d := by
  simpa only [farDivisors, nearDivisors, not_le] using
    (Finset.sum_filter_add_sum_filter_not (boundedDivisors n m)
      (fun d ↦ d ≤ n - n.sqrt) f)

/-- Reindex the filtered distinguished-cycle recursion by the exposed cycle
length `d`, rather than by the residual degree `r=n-d`. -/
theorem sum_boundedDivisors_residualOrderProbability_eq
    {n m : ℕ} (hm : 0 < m) :
    ∑ d ∈ boundedDivisors n m, residualOrderProbability (n - d) d m =
      ∑ r ∈ (Finset.range n).filter (fun r ↦ n - r ∣ m),
        residualOrderProbability r (n - r) m := by
  classical
  apply Finset.sum_bij (fun d _ ↦ n - d)
  · intro d hd
    have hdata := (mem_boundedDivisors hm).mp hd
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdata.1 hm
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · omega
    · simpa [Nat.sub_sub_self hdata.2] using hdata.1
  · intro d₁ hd₁ d₂ hd₂ heq
    have h₁ := (mem_boundedDivisors hm).mp hd₁ |>.2
    have h₂ := (mem_boundedDivisors hm).mp hd₂ |>.2
    omega
  · intro r hr
    have hr' := Finset.mem_filter.mp hr
    have hrn := Finset.mem_range.mp hr'.1
    refine ⟨n - r, (mem_boundedDivisors hm).mpr ⟨hr'.2, Nat.sub_le n r⟩, ?_⟩
    omega
  · intro d hd
    have hdle := (mem_boundedDivisors hm).mp hd |>.2
    simp only [Nat.sub_sub_self hdle]

/-- The factorial threshold, after the exact first-cycle recursion, says
that the total residual success mass indexed by bounded divisors is at least
one. -/
theorem one_le_sum_boundedDivisors_residualOrderProbability
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hthreshold :
      (1 / n : ℚ) ≤ (orderCount n m : ℚ) / (n.factorial : ℚ)) :
    1 ≤ ∑ d ∈ boundedDivisors n m,
      residualOrderProbability (n - d) d m := by
  rw [orderRationalProbability_recursion_filtered hn,
    ← sum_boundedDivisors_residualOrderProbability_eq hm] at hthreshold
  have hpos : (0 : ℚ) < 1 / n := by positivity
  nlinarith

/-- The precise tail estimate used after the first-cycle recursion.  There
are at most `τ(m)` possible first-cycle lengths, and for a far length `d`
the residual degree `n-d` is at least `sqrt n`. -/
theorem sum_farDivisors_le_divisorCount_sq_div_sqrt
    {n m : ℕ} {f : ℕ → ℚ}
    (hn : 0 < n) (hm : 0 < m)
    (hf : ∀ d ∈ farDivisors n m,
      f d ≤ (divisorCount m : ℚ) / (n - d : ℕ)) :
    ∑ d ∈ farDivisors n m, f d ≤
      (divisorCount m : ℚ) ^ 2 / (n.sqrt : ℕ) := by
  have hsqrt_nat : 0 < n.sqrt := Nat.sqrt_pos.2 hn
  have hsqrt_rat : (0 : ℚ) < n.sqrt := by exact_mod_cast hsqrt_nat
  have hpoint : ∀ d ∈ farDivisors n m,
      f d ≤ (divisorCount m : ℚ) / (n.sqrt : ℕ) := by
    intro d hd
    have hd_le : d ≤ n - n.sqrt := (mem_farDivisors hm).mp hd |>.2.2
    have hsqrt_le_n : n.sqrt ≤ n := Nat.sqrt_le_self n
    have hsqrt_le : n.sqrt ≤ n - d := by omega
    calc
      f d ≤ (divisorCount m : ℚ) / (n - d : ℕ) := hf d hd
      _ ≤ (divisorCount m : ℚ) / (n.sqrt : ℕ) := by
        have hres_rat : (0 : ℚ) < (n - d : ℕ) := by
          exact_mod_cast (hsqrt_nat.trans_le hsqrt_le)
        rw [div_le_div_iff₀ hres_rat hsqrt_rat]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hsqrt_le)
          (by positivity)
  have hcard_nat : (farDivisors n m).card ≤ m.divisors.card := by
    apply Finset.card_le_card
    intro d hd
    exact Nat.mem_divisors.mpr ⟨(mem_farDivisors hm).mp hd |>.1, hm.ne'⟩
  calc
    ∑ d ∈ farDivisors n m, f d ≤
          (farDivisors n m).card •
          ((divisorCount m : ℚ) / (n.sqrt : ℕ)) :=
      Finset.sum_le_card_nsmul _ _ _ hpoint
    _ = ((farDivisors n m).card : ℚ) *
          ((divisorCount m : ℚ) / (n.sqrt : ℕ)) := by
      simp [nsmul_eq_mul]
    _ ≤ (divisorCount m : ℚ) *
          ((divisorCount m : ℚ) / (n.sqrt : ℕ)) := by
      apply mul_le_mul_of_nonneg_right (by
        simpa [divisorCount] using (show
          ((farDivisors n m).card : ℚ) ≤ (m.divisors.card : ℚ) by
            exact_mod_cast hcard_nat))
      positivity
    _ = (divisorCount m : ℚ) ^ 2 / (n.sqrt : ℕ) := by ring

/-- The standard residual divisibility bound, specialized to one of the far
first-cycle lengths. -/
theorem residualOrderProbability_le_divisorCount_div_of_mem_far
    {n m d : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hd : d ∈ farDivisors n m) :
    residualOrderProbability (n - d) d m ≤
      (divisorCount m : ℚ) / (n - d : ℕ) := by
  have hdle : d ≤ n - n.sqrt := (mem_farDivisors hm).mp hd |>.2.2
  have hsqrt_pos : 0 < n.sqrt := Nat.sqrt_pos.2 hn
  have hsqrt_le_n : n.sqrt ≤ n := Nat.sqrt_le_self n
  have hres : 0 < n - d := by omega
  simpa [divisorCount] using
    (residualOrderProbability_le_divisors_card_div hres hm :
      residualOrderProbability (n - d) d m ≤
        ((m.divisors.card : ℕ) : ℚ) / (n - d : ℕ))

/-- Pure finite-mass form of the near-divisor step.  If the full normalized
first-cycle sum is at least one, its far part is at most `error < 1`, and
`m ^ 3 ≤ n ^ 4`, then there is a unique admissible first-cycle length in
`(n - sqrt n,n]`; its individual residual success is at least
`1 - error`.

The distinguished-cycle recursion supplies `htotal`, and the divisor bound
supplies `hfar`, in the application below. -/
theorem exists_unique_nearDivisor_of_sum_ge_one
    {n m : ℕ} {f : ℕ → ℚ} {error : ℚ}
    (hm : 0 < m) (hm_cube : m ^ 3 ≤ n ^ 4) (hn_large : 4096 < n)
    (htotal : 1 ≤ ∑ d ∈ boundedDivisors n m, f d)
    (hfar : ∑ d ∈ farDivisors n m, f d ≤ error)
    (herror : error < 1) :
    ∃ d : ℕ,
      d ∈ nearDivisors n m ∧
      (∀ e ∈ nearDivisors n m, e = d) ∧
      1 - error ≤ f d := by
  classical
  have hsplit := sum_farDivisors_add_sum_nearDivisors n m f
  have hnear_unique : ∀ a ∈ nearDivisors n m,
      ∀ b ∈ nearDivisors n m, a = b := by
    intro a ha b hb
    apply nearDivisors_subsingleton_of_cube_le_fourth hm hm_cube hn_large
    · change a ∣ m ∧ n - n.sqrt < a ∧ a ≤ n
      exact (mem_nearDivisors hm).mp ha
    · change b ∣ m ∧ n - n.sqrt < b ∧ b ≤ n
      exact (mem_nearDivisors hm).mp hb
  have hnear_nonempty : (nearDivisors n m).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty.mp hne] at hsplit
    simp only [Finset.sum_empty, add_zero] at hsplit
    rw [← hsplit] at htotal
    exact (not_le_of_gt herror) (htotal.trans hfar)
  obtain ⟨d, hd⟩ := hnear_nonempty
  have hnear_eq : nearDivisors n m = {d} := by
    ext e
    simp only [Finset.mem_singleton]
    constructor
    · intro he
      exact hnear_unique e he d hd
    · intro he
      simpa [he] using hd
  refine ⟨d, hd, ?_, ?_⟩
  · intro e he
    exact hnear_unique e he d hd
  · rw [hnear_eq] at hsplit
    simp only [Finset.sum_singleton] at hsplit
    linarith

/-- A pointwise residual bound together with the exact first-cycle mass
identity gives the quantified near-divisor conclusion directly. -/
theorem exists_unique_nearDivisor_of_pointwise_far_bound
    {n m : ℕ} {f : ℕ → ℚ}
    (hn : 0 < n) (hm : 0 < m)
    (hm_cube : m ^ 3 ≤ n ^ 4) (hn_large : 4096 < n)
    (htotal : 1 ≤ ∑ d ∈ boundedDivisors n m, f d)
    (hf : ∀ d ∈ farDivisors n m,
      f d ≤ (divisorCount m : ℚ) / (n - d : ℕ))
    (herror : (divisorCount m : ℚ) ^ 2 / (n.sqrt : ℕ) < 1) :
    ∃ d : ℕ,
      d ∈ nearDivisors n m ∧
      (∀ e ∈ nearDivisors n m, e = d) ∧
      1 - (divisorCount m : ℚ) ^ 2 / (n.sqrt : ℕ) ≤ f d := by
  exact exists_unique_nearDivisor_of_sum_ge_one hm hm_cube hn_large htotal
    (sum_farDivisors_le_divisorCount_sq_div_sqrt hn hm hf) herror

/-- Concrete near-divisor output of the exact distinguished-cycle
recursion.  The only remaining input is the standard pointwise estimate for
the residual divisibility event, which is proved from the same recursion in
`FirstCycle`.

In particular, the last conjunct is the quantified high-success statement
used by the prime-power witness argument. -/
theorem exists_unique_nearDivisor_of_rational_order_threshold
    {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m)
    (hm_cube : m ^ 3 ≤ n ^ 4) (hn_large : 4096 < n)
    (hthreshold :
      (1 / n : ℚ) ≤ (orderCount n m : ℚ) / (n.factorial : ℚ))
    (hresidual : ∀ d ∈ farDivisors n m,
      residualOrderProbability (n - d) d m ≤
        (divisorCount m : ℚ) / (n - d : ℕ))
    (herror : (divisorCount m : ℚ) ^ 2 / (n.sqrt : ℕ) < 1) :
    ∃ d : ℕ,
      d ∈ nearDivisors n m ∧
      (∀ e ∈ nearDivisors n m, e = d) ∧
      1 - (divisorCount m : ℚ) ^ 2 / (n.sqrt : ℕ) ≤
        residualOrderProbability (n - d) d m := by
  apply exists_unique_nearDivisor_of_pointwise_far_bound hn hm hm_cube hn_large
  · exact one_le_sum_boundedDivisors_residualOrderProbability hn hm hthreshold
  · exact hresidual
  · exact herror

/-! ### Upstream module `ErdosProblems/Erdos1161/PrimePowerAvoidance.lean` -/

/-!
# Prime-power avoidance for Erdős Problem 1161

This file isolates the exact finite cycle-index identity used in the
prime-power step of Beker's structural argument.  It also proves the
elementary arithmetic lemma which extracts a maximal prime power from a
failure of `Nat.lcmUpto s ∣ d`.

All probabilities are represented by rational quotients of finite
cardinalities.  In particular, no probability-space infrastructure or
limiting assertion is hidden in the definitions below.
-/

section

open _root_.Equiv

/-! ## Exact finite avoidance identities -/

/-- The number of permutations on `Fin s` whose order is not divisible by
`q`. -/
noncomputable def orderAvoidanceCount (s q : ℕ) : ℕ :=
  ((Finset.univ : Finset (Perm (Fin s))).filter
    fun σ ↦ ¬q ∣ orderOf σ).card

/-- The cycle types on `Fin s` whose least common multiple is not divisible
by `q`. -/
def orderAvoidanceCycleTypes (s q : ℕ) : Finset (Multiset ℕ) :=
  (cycleTypes s).filter fun mu ↦ ¬q ∣ mu.lcm

@[simp]
theorem mem_orderAvoidanceCycleTypes {s q : ℕ} {mu : Multiset ℕ} :
    mu ∈ orderAvoidanceCycleTypes s q ↔
      mu ∈ cycleTypes s ∧ ¬q ∣ mu.lcm := by
  simp [orderAvoidanceCycleTypes]

/-- Exact unnormalized cycle-index decomposition of the prime-power
avoidance event. -/
theorem orderAvoidanceCount_eq_sum_cycleTypes (s q : ℕ) :
    orderAvoidanceCount s q =
      ∑ mu ∈ orderAvoidanceCycleTypes s q,
        (permutationsOfCycleType s mu).card := by
  classical
  have h := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Perm (Fin s))) (orderAvoidanceCycleTypes s q)
      (fun σ ↦ σ.cycleType)
  simpa [orderAvoidanceCount, orderAvoidanceCycleTypes, cycleTypes,
    permutationsOfCycleType, Equiv.Perm.lcm_cycleType] using h.symm

/-- Exact rational cycle-index identity for the probability that a uniform
permutation on `s` letters has order not divisible by `q`. -/
theorem orderAvoidanceProbability_eq_sum_cycleWeight (s q : ℕ) :
    (orderAvoidanceCount s q : ℚ) / (s.factorial : ℚ) =
      ∑ mu ∈ orderAvoidanceCycleTypes s q, cycleWeight s mu := by
  classical
  rw [orderAvoidanceCount_eq_sum_cycleTypes, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro mu hmu
  exact cycleTypeProbability_eq_cycleWeight
    (mem_orderAvoidanceCycleTypes.mp hmu).1

/-- The identity permutation always avoids every nontrivial divisor.  This
strict positivity is the only lower bound needed after `s` and `q` have
been confined to a fixed finite set. -/
theorem orderAvoidanceCount_pos {s q : ℕ} (hq : 1 < q) :
    0 < orderAvoidanceCount s q := by
  rw [orderAvoidanceCount, Finset.card_pos]
  refine ⟨1, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, orderOf_one]
  simpa [Nat.dvd_one] using (ne_of_gt hq)

/-! ## A prime power divides an LCM exactly when it divides a member -/

/-- A positive power of a prime divides the least common multiple of a
positive multiset exactly when it divides one of its members. -/
theorem prime_pow_dvd_multiset_lcm_iff {p a : ℕ} (hp : p.Prime)
    (ha : 0 < a) (mu : Multiset ℕ) (hmu : ∀ x ∈ mu, 0 < x) :
    p ^ a ∣ mu.lcm ↔ ∃ x ∈ mu, p ^ a ∣ x := by
  induction mu using Multiset.induction_on with
  | empty =>
      constructor
      · intro h
        have hone : p ^ a = 1 := Nat.dvd_one.mp (by simpa using h)
        exact ((Nat.one_lt_pow ha.ne' hp.one_lt).ne' hone).elim
      · simp
  | @cons x mu ih =>
      have hx : x ≠ 0 := (hmu x (by simp)).ne'
      have hrest : ∀ y ∈ mu, 0 < y := by
        intro y hy
        exact hmu y (by simp [hy])
      have hlcm : mu.lcm ≠ 0 := by
        rw [Ne, Multiset.lcm_eq_zero_iff]
        intro hz
        exact (hrest 0 hz).ne' rfl
      rw [Multiset.lcm_cons]
      constructor
      · intro hdiv
        have hval := (hp.pow_dvd_iff_le_factorization
          (Nat.lcm_ne_zero hx hlcm)).mp hdiv
        rw [Nat.factorization_lcm hx hlcm] at hval
        change a ≤ max (x.factorization p) (mu.lcm.factorization p) at hval
        rw [le_max_iff] at hval
        rcases hval with hxval | hmval
        · exact ⟨x, by simp,
            (hp.pow_dvd_iff_le_factorization hx).mpr hxval⟩
        · obtain ⟨y, hy, hydiv⟩ := (ih hrest).mp
            ((hp.pow_dvd_iff_le_factorization hlcm).mpr hmval)
          exact ⟨y, by simp [hy], hydiv⟩
      · rintro ⟨y, hy, hydiv⟩
        have hval :
            a ≤ max (x.factorization p) (mu.lcm.factorization p) := by
          rw [le_max_iff]
          rcases (by simpa using hy : y = x ∨ y ∈ mu) with rfl | hy
          · exact Or.inl ((hp.pow_dvd_iff_le_factorization hx).mp hydiv)
          · exact Or.inr ((hp.pow_dvd_iff_le_factorization hlcm).mp
              ((ih hrest).mpr ⟨y, hy, hydiv⟩))
        apply (hp.pow_dvd_iff_le_factorization
          (Nat.lcm_ne_zero hx hlcm)).mpr
        rw [Nat.factorization_lcm hx hlcm]
        exact hval

/-! ## Marked cycles and first moments -/

/-- Cycle types which contain at least one cycle of length `q`. -/
def cycleTypesContaining (s q : ℕ) : Finset (Multiset ℕ) :=
  (cycleTypes s).filter fun mu ↦ q ∈ mu

@[simp]
theorem mem_cycleTypesContaining {s q : ℕ} {mu : Multiset ℕ} :
    mu ∈ cycleTypesContaining s q ↔ mu ∈ cycleTypes s ∧ q ∈ mu := by
  simp [cycleTypesContaining]

theorem cycleDenominator_eq_fixed_mul_complete (s : ℕ) (mu : Multiset ℕ) :
    cycleDenominator s mu =
      (s - mu.sum).factorial * completeCycleDenominator mu := by
  simp only [cycleDenominator, completeCycleDenominator]
  ring

/-- Adding a distinguished `q`-cycle changes the cycle-index denominator by
the expected factor `q (a_q+1)`. -/
theorem cycleDenominator_cons {s q : ℕ} {nu : Multiset ℕ}
    (_hqs : q ≤ s) (hnu : nu ∈ cycleTypes (s - q)) :
    cycleDenominator s (q ::ₘ nu) =
      q * (nu.count q + 1) * cycleDenominator (s - q) nu := by
  rw [cycleDenominator_eq_fixed_mul_complete,
    cycleDenominator_eq_fixed_mul_complete,
    completeCycleDenominator_cons]
  have hsum : nu.sum ≤ s - q := (mem_cycleTypes.mp hnu).1
  have hfixed : s - (q + nu.sum) = s - q - nu.sum := by omega
  simp only [Multiset.sum_cons, hfixed]
  ring

/-- The corresponding exact identity between cycle-index weights. -/
theorem cycleWeight_cons {s q : ℕ} {nu : Multiset ℕ}
    (hq : 2 ≤ q) (hqs : q ≤ s) (hnu : nu ∈ cycleTypes (s - q)) :
    cycleWeight (s - q) nu =
      (q * (nu.count q + 1) : ℕ) * cycleWeight s (q ::ₘ nu) := by
  have hden := cycleDenominator_cons hqs hnu
  have hnu_pos : 0 < cycleDenominator (s - q) nu :=
    cycleDenominator_pos hnu
  have hcons_mem : q ::ₘ nu ∈ cycleTypes s := by
    rw [mem_cycleTypes]
    have hnu' := mem_cycleTypes.mp hnu
    refine ⟨by simp only [Multiset.sum_cons]; omega, ?_⟩
    intro x hx
    rcases (by simpa using hx : x = q ∨ x ∈ nu) with rfl | hx
    · exact hq
    · exact hnu'.2 x hx
  have hcons_pos : 0 < cycleDenominator s (q ::ₘ nu) :=
    cycleDenominator_pos hcons_mem
  unfold cycleWeight
  rw [hden, Nat.cast_mul, Nat.cast_mul]
  push_cast
  field_simp

/-- The cycle-index first moment of the number of `q`-cycles. -/
def qCycleFirstMoment (s q : ℕ) : ℚ :=
  ∑ mu ∈ cycleTypes s, (mu.count q : ℚ) * cycleWeight s mu

theorem qCycleFirstMoment_eq_sum_containing (s q : ℕ) :
    qCycleFirstMoment s q =
      ∑ mu ∈ cycleTypesContaining s q,
        (mu.count q : ℚ) * cycleWeight s mu := by
  classical
  unfold qCycleFirstMoment cycleTypesContaining
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro mu hmu
  by_cases hqmu : q ∈ mu
  · simp [hqmu]
  · simp [hqmu]

/-- Exact first-moment identity: a uniform permutation on `s` letters has
expectedly `1/q` cycles of length `q`. -/
theorem qCycleFirstMoment_eq_one_div {s q : ℕ}
    (hq : 2 ≤ q) (hqs : q ≤ s) :
    qCycleFirstMoment s q = 1 / (q : ℚ) := by
  classical
  rw [qCycleFirstMoment_eq_sum_containing]
  calc
    ∑ mu ∈ cycleTypesContaining s q,
        (mu.count q : ℚ) * cycleWeight s mu =
        ∑ nu ∈ cycleTypes (s - q),
          ((q : ℚ)⁻¹ * cycleWeight (s - q) nu) := by
      apply Finset.sum_bij'
          (fun mu _ ↦ mu.erase q) (fun nu _ ↦ q ::ₘ nu)
      · intro mu hmu
        have hmu' := (mem_cycleTypesContaining.mp hmu).1
        have hqmu := (mem_cycleTypesContaining.mp hmu).2
        rw [mem_cycleTypes] at hmu' ⊢
        refine ⟨?_, ?_⟩
        · have herase := Multiset.sum_erase hqmu
          omega
        · intro x hx
          exact hmu'.2 x (Multiset.mem_of_mem_erase hx)
      · intro nu hnu
        rw [mem_cycleTypesContaining]
        refine ⟨?_, by simp⟩
        rw [mem_cycleTypes] at hnu ⊢
        refine ⟨by simp only [Multiset.sum_cons]; omega, ?_⟩
        intro x hx
        rcases (by simpa using hx : x = q ∨ x ∈ nu) with rfl | hx
        · exact hq
        · exact hnu.2 x hx
      · intro mu hmu
        exact Multiset.cons_erase (mem_cycleTypesContaining.mp hmu).2
      · intro nu hnu
        exact Multiset.erase_cons_head q nu
      · intro mu hmu
        let nu := mu.erase q
        have hnu : nu ∈ cycleTypes (s - q) := by
          rw [mem_cycleTypes]
          have hmu' := mem_cycleTypes.mp (mem_cycleTypesContaining.mp hmu).1
          have hqmu := (mem_cycleTypesContaining.mp hmu).2
          refine ⟨?_, ?_⟩
          · have herase := Multiset.sum_erase hqmu
            dsimp [nu]
            omega
          · intro x hx
            exact hmu'.2 x (Multiset.mem_of_mem_erase hx)
        have hw := cycleWeight_cons hq hqs hnu
        dsimp [nu] at hw
        have hqmu := (mem_cycleTypesContaining.mp hmu).2
        conv_lhs => rw [← Multiset.cons_erase hqmu]
        simp only [Multiset.count_cons_self]
        have hqQ : (q : ℚ) ≠ 0 := by
          exact_mod_cast (show q ≠ 0 by omega)
        rw [hw]
        push_cast
        field_simp
    _ = (q : ℚ)⁻¹ *
        (∑ nu ∈ cycleTypes (s - q), cycleWeight (s - q) nu) := by
      rw [Finset.mul_sum]
    _ = 1 / (q : ℚ) := by rw [sum_cycleWeight]; simp [one_div]

/-- The exact cycle-index mass of the event that at least one `q`-cycle is
present. -/
def qCycleEventWeight (s q : ℕ) : ℚ :=
  ∑ mu ∈ cycleTypesContaining s q, cycleWeight s mu

theorem cycleWeight_nonneg {s : ℕ} {mu : Multiset ℕ}
    (_hmu : mu ∈ cycleTypes s) : 0 ≤ cycleWeight s mu := by
  rw [cycleWeight]
  positivity

/-- A valid type on `s` letters contains at most `s / q` cycles of length
`q`. -/
theorem count_le_div_of_mem_cycleTypes {s q : ℕ} {mu : Multiset ℕ}
    (hq : 0 < q) (hmu : mu ∈ cycleTypes s) :
    mu.count q ≤ s / q := by
  rw [Nat.le_div_iff_mul_le hq]
  have hrep : Multiset.replicate (mu.count q) q ≤ mu :=
    Multiset.le_count_iff_replicate_le.mp le_rfl
  obtain ⟨rest, hrest⟩ := Multiset.le_iff_exists_add.mp hrep
  have hsum : mu.count q * q ≤ mu.sum := by
    calc
      mu.count q * q = (Multiset.replicate (mu.count q) q).sum := by
        simp
      _ ≤ (Multiset.replicate (mu.count q) q + rest).sum := by
        simp [Multiset.sum_add]
      _ = mu.sum := (congrArg Multiset.sum hrest).symm
  exact hsum.trans (mem_cycleTypes.mp hmu).1

theorem qCycleFirstMoment_le_event_mul_div {s q : ℕ} (hq : 0 < q) :
    qCycleFirstMoment s q ≤
      ((s / q : ℕ) : ℚ) * qCycleEventWeight s q := by
  classical
  rw [qCycleFirstMoment_eq_sum_containing]
  unfold qCycleEventWeight
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro mu hmu
  have hc := count_le_div_of_mem_cycleTypes hq
    (mem_cycleTypesContaining.mp hmu).1
  have hw := cycleWeight_nonneg (mem_cycleTypesContaining.mp hmu).1
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hw

/-- A deliberately elementary lower bound for the chance of seeing a
`q`-cycle.  It is weaker than the sharp product estimate but is sufficient
for the structural theorem once `s` is bounded by the divisor function. -/
theorem one_div_s_le_qCycleEventWeight {s q : ℕ}
    (hq : 2 ≤ q) (hqs : q ≤ s) :
    (1 : ℚ) / s ≤ qCycleEventWeight s q := by
  have hs : 0 < s := lt_of_lt_of_le (by omega : 0 < q) hqs
  have hr : 0 < s / q := Nat.div_pos hqs (by omega)
  have hmom := qCycleFirstMoment_le_event_mul_div (s := s)
    (q := q) (by omega)
  rw [qCycleFirstMoment_eq_one_div hq hqs] at hmom
  have hunit : (1 : ℚ) ≤
      qCycleEventWeight s q * ((s / q : ℕ) * q : ℕ) := by
    have hqQ : (0 : ℚ) < q := by positivity
    have := (div_le_iff₀ hqQ).mp hmom
    push_cast
    nlinarith
  have hqr : (0 : ℚ) < ((s / q : ℕ) * q : ℕ) := by positivity
  have hmiddle : (1 : ℚ) / ((s / q : ℕ) * q : ℕ) ≤
      qCycleEventWeight s q := by
    rw [div_le_iff₀ hqr]
    simpa [mul_comm] using hunit
  have hmul : (s / q) * q ≤ s := Nat.div_mul_le_self s q
  calc
    (1 : ℚ) / s ≤ 1 / (((s / q) * q : ℕ) : ℚ) := by
      gcongr
    _ ≤ qCycleEventWeight s q := hmiddle

/-! ## Divisibility of the order: a finite union bound -/

/-- The exact cycle-index mass of the event `q ∣ orderOf σ`. -/
def orderDivisibilityWeight (s q : ℕ) : ℚ :=
  ∑ mu ∈ (cycleTypes s).filter (fun mu ↦ q ∣ mu.lcm), cycleWeight s mu

theorem orderDivisibilityWeight_add_avoidance (s q : ℕ) :
    orderDivisibilityWeight s q +
      (orderAvoidanceCount s q : ℚ) / (s.factorial : ℚ) = 1 := by
  classical
  rw [orderAvoidanceProbability_eq_sum_cycleWeight]
  unfold orderDivisibilityWeight orderAvoidanceCycleTypes
  rw [Finset.sum_filter_add_sum_filter_not]
  exact sum_cycleWeight s

/-- Union bound over the possible cycle lengths `q,2q,...`.  The
prime-power hypothesis is exactly what turns divisibility of an LCM into
divisibility of one member. -/
theorem primePower_orderDivisibilityWeight_le_sum {s p a : ℕ}
    (hp : p.Prime) (ha : 0 < a) (_hqs : p ^ a ≤ s) :
    orderDivisibilityWeight s (p ^ a) ≤
      ∑ k ∈ Finset.Icc 1 (s / (p ^ a)),
        (1 : ℚ) / ((k * p ^ a : ℕ) : ℚ) := by
  classical
  let q := p ^ a
  have hq2 : 2 ≤ q := by
    have := Nat.one_lt_pow ha.ne' hp.one_lt
    omega
  unfold orderDivisibilityWeight
  calc
    ∑ mu ∈ (cycleTypes s).filter (fun mu ↦ q ∣ mu.lcm),
        cycleWeight s mu ≤
        ∑ mu ∈ cycleTypes s,
          ∑ k ∈ Finset.Icc 1 (s / q),
            (mu.count (k * q) : ℚ) * cycleWeight s mu := by
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro mu hmu
      split_ifs with hdiv
      · rw [prime_pow_dvd_multiset_lcm_iff hp ha mu] at hdiv
        · obtain ⟨j, hjmu, hjdiv⟩ := hdiv
          obtain ⟨k, rfl⟩ := hjdiv
          have hk : 1 ≤ k := by
            have hj2 := (mem_cycleTypes.mp hmu).2 _ hjmu
            by_contra hk0
            have : k = 0 := by omega
            subst k
            simp at hj2
          have hks : k ≤ s / q := by
            rw [Nat.le_div_iff_mul_le (by positivity : 0 < q)]
            simpa [Nat.mul_comm] using
              (Multiset.le_sum_of_mem hjmu).trans (mem_cycleTypes.mp hmu).1
          have hmem : k ∈ Finset.Icc 1 (s / q) :=
            Finset.mem_Icc.mpr ⟨hk, hks⟩
          calc
            cycleWeight s mu ≤
                (mu.count (k * q) : ℚ) * cycleWeight s mu := by
              have hc : (1 : ℚ) ≤ mu.count (k * q) := by
                exact_mod_cast Multiset.one_le_count_iff_mem.mpr
                  (by simpa [Nat.mul_comm] using hjmu)
              have hw := cycleWeight_nonneg hmu
              nlinarith
            _ ≤ ∑ l ∈ Finset.Icc 1 (s / q),
                (mu.count (l * q) : ℚ) * cycleWeight s mu := by
              exact Finset.single_le_sum
                (fun l _ ↦ mul_nonneg (by positivity) (cycleWeight_nonneg hmu)) hmem
        · intro j hj
          exact Nat.zero_lt_two.trans_le ((mem_cycleTypes.mp hmu).2 j hj)
      · exact Finset.sum_nonneg fun k _ ↦
          mul_nonneg (by positivity) (cycleWeight_nonneg hmu)
    _ = ∑ k ∈ Finset.Icc 1 (s / q),
          qCycleFirstMoment s (k * q) := by
      simp only [qCycleFirstMoment]
      rw [Finset.sum_comm]
    _ = ∑ k ∈ Finset.Icc 1 (s / q),
          (1 : ℚ) / ((k * q : ℕ) : ℚ) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [qCycleFirstMoment_eq_one_div]
      · have hk1 := (Finset.mem_Icc.mp hk).1
        calc
          2 ≤ q := hq2
          _ = 1 * q := by simp
          _ ≤ k * q := Nat.mul_le_mul_right q hk1
      · have hkle := (Finset.mem_Icc.mp hk).2
        exact (Nat.le_div_iff_mul_le (by positivity : 0 < q)).mp hkle

/-- A coarse explicit form of the harmonic bound.  The constants are chosen
for a short exact rational proof; `9/16` is already more than sufficient
for the structural dichotomy. -/
theorem sum_reciprocal_multiples_le_nine_sixteenths {s q : ℕ}
    (hq : 16 ≤ q) (hqs : q ≤ s) (hsq : s < q ^ 2) :
    (∑ k ∈ Finset.Icc 1 (s / q),
      (1 : ℚ) / ((k * q : ℕ) : ℚ)) ≤ 9 / 16 := by
  classical
  let t := s / q
  have hqpos : 0 < q := by omega
  have htpos : 0 < t := Nat.div_pos hqs hqpos
  have htq : t < q := by
    rw [Nat.div_lt_iff_lt_mul hqpos]
    simpa [pow_two, Nat.mul_comm] using hsq
  have hdecomp : Finset.Icc 1 t = insert 1 (Finset.Icc 2 t) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [show s / q = t by rfl, hdecomp, Finset.sum_insert (by simp)]
  have htail :
      (∑ k ∈ Finset.Icc 2 t, (1 : ℚ) / ((k * q : ℕ) : ℚ)) ≤
        ((Finset.Icc 2 t).card : ℚ) * (1 / (2 * q : ℚ)) := by
    simpa [nsmul_eq_mul] using
      (Finset.sum_le_card_nsmul (Finset.Icc 2 t)
        (fun k ↦ (1 : ℚ) / ((k * q : ℕ) : ℚ))
        (1 / (2 * q : ℚ)) (by
          intro k hk
          have hk2 := (Finset.mem_Icc.mp hk).1
          apply one_div_le_one_div_of_le
            (by positivity : (0 : ℚ) < 2 * q)
          exact_mod_cast Nat.mul_le_mul_right q hk2))
  have hcard : (Finset.Icc 2 t).card ≤ q := by
    calc
      (Finset.Icc 2 t).card ≤ t := by simp
      _ ≤ q := htq.le
  have htail' :
      (∑ k ∈ Finset.Icc 2 t, (1 : ℚ) / ((k * q : ℕ) : ℚ)) ≤ 1 / 2 := by
    calc
      _ ≤ ((Finset.Icc 2 t).card : ℚ) * (1 / (2 * q : ℚ)) := htail
      _ ≤ (q : ℚ) * (1 / (2 * q : ℚ)) := by
        gcongr
      _ = 1 / 2 := by
        have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast hqpos.ne'
        field_simp
  have hfirst : (1 : ℚ) / q ≤ 1 / 16 := by
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 16)
    exact_mod_cast hq
  norm_num only [one_mul]
  linarith

theorem primePower_orderDivisibilityWeight_le_nine_sixteenths
    {s p a : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hq : 16 ≤ p ^ a) (hqs : p ^ a ≤ s) (hsq : s < (p ^ a) ^ 2) :
    orderDivisibilityWeight s (p ^ a) ≤ 9 / 16 :=
  (primePower_orderDivisibilityWeight_le_sum hp ha hqs).trans
    (sum_reciprocal_multiples_le_nine_sixteenths hq hqs hsq)

/-! ## Extracting the missing maximal prime power -/

/-- If `lcmUpto s` does not divide `d`, then one of its prime-power
components fails to divide `d`.  The exponent is maximal for that prime,
so its square is larger than `s`.

This is the division-free arithmetic content of the prime-power witness in
Beker's structural proof. -/
theorem exists_maximal_prime_power_not_dvd {s d : ℕ}
    (hs : 0 < s) (hnot : ¬Nat.lcmUpto s ∣ d) :
    ∃ p a : ℕ, p.Prime ∧ 0 < a ∧
      a = p.log s ∧ p ^ a ≤ s ∧ ¬p ^ a ∣ d ∧ s < (p ^ a) ^ 2 := by
  have hd : d ≠ 0 := by
    intro hd
    subst d
    exact hnot (dvd_zero _)
  have hL : Nat.lcmUpto s ≠ 0 := Nat.lcmUpto_ne_zero s
  have hnle : ¬(Nat.lcmUpto s).factorization ≤ d.factorization := by
    simpa [Nat.factorization_le_iff_dvd hL hd] using hnot
  rw [Finsupp.le_def] at hnle
  push Not at hnle
  obtain ⟨p, hpbad⟩ := hnle
  have hp : p.Prime := by
    by_contra hprime
    rw [Nat.factorization_eq_zero_of_not_prime (Nat.lcmUpto s) hprime,
      Nat.factorization_eq_zero_of_not_prime d hprime] at hpbad
    omega
  let a := p.log s
  have haeq : (Nat.lcmUpto s).factorization p = a := by
    exact Nat.factorization_lcmUpto s hp
  have ha : 0 < a := by
    rw [← haeq]
    omega
  have hqle : p ^ a ≤ s := Nat.pow_log_le_self p hs.ne'
  have hqd : ¬p ^ a ∣ d := by
    rw [hp.pow_dvd_iff_le_factorization hd]
    rw [← haeq]
    omega
  have hslt : s < (p ^ a) ^ 2 := by
    have hmax : s < p ^ (a + 1) := by
      simpa [a] using Nat.lt_pow_succ_log_self hp.one_lt s
    have hp_le_q : p ≤ p ^ a := by
      simpa using (Nat.pow_le_pow_right hp.pos (show 1 ≤ a by omega))
    calc
      s < p ^ (a + 1) := hmax
      _ = p ^ a * p := by rw [pow_succ]
      _ ≤ p ^ a * p ^ a := Nat.mul_le_mul_left _ hp_le_q
      _ = (p ^ a) ^ 2 := by ring
  exact ⟨p, a, hp, ha, rfl, hqle, hqd, hslt⟩

/-! ## The valuation dichotomy and the finite small-failure endgame -/

/-- The cycle-index mass of the complementary residual event. -/
def residualFailureWeight (s d m : ℕ) : ℚ :=
  ∑ mu ∈ (cycleTypes s).filter
    (fun mu ↦ Nat.lcm mu.lcm d ≠ m), cycleWeight s mu

/-- The cycle-index mass of the residual success event. -/
def residualSuccessWeight (s d m : ℕ) : ℚ :=
  ∑ mu ∈ (cycleTypes s).filter
    (fun mu ↦ Nat.lcm mu.lcm d = m), cycleWeight s mu

theorem residualSuccessWeight_add_failureWeight (s d m : ℕ) :
    residualSuccessWeight s d m + residualFailureWeight s d m = 1 := by
  classical
  unfold residualSuccessWeight residualFailureWeight
  rw [Finset.sum_filter_add_sum_filter_not]
  exact sum_cycleWeight s

theorem cycleType_lcm_dvd_lcmUpto {s : ℕ} {mu : Multiset ℕ}
    (hmu : mu ∈ cycleTypes s) : mu.lcm ∣ Nat.lcmUpto s := by
  rw [Multiset.lcm_dvd]
  intro j hj
  rw [Nat.lcmUpto]
  apply Finset.dvd_lcm
  rw [Finset.mem_Icc]
  exact ⟨(by
      have := (mem_cycleTypes.mp hmu).2 j hj
      omega), (Multiset.le_sum_of_mem hj).trans
    (mem_cycleTypes.mp hmu).1⟩

theorem cycleType_lcm_ne_zero {s : ℕ} {mu : Multiset ℕ}
    (hmu : mu ∈ cycleTypes s) : mu.lcm ≠ 0 := by
  rw [Ne, Multiset.lcm_eq_zero_iff]
  intro hz
  have := (mem_cycleTypes.mp hmu).2 0 hz
  omega

/-- For the maximal missing prime power, either every order-divisible type
or every order-avoiding type lies in the residual failure event. -/
theorem primePower_residual_failure_dichotomy
    {s d m p a : ℕ} (hp : p.Prime) (_ha : 0 < a)
    (hamax : a = p.log s) (hd : d ≠ 0) (hqnot : ¬p ^ a ∣ d) :
    (∀ mu ∈ cycleTypes s, p ^ a ∣ mu.lcm →
      Nat.lcm mu.lcm d ≠ m) ∨
    (∀ mu ∈ cycleTypes s, ¬p ^ a ∣ mu.lcm →
      Nat.lcm mu.lcm d ≠ m) := by
  have hdval : d.factorization p < a := by
    rw [← not_le]
    exact fun h ↦ hqnot ((hp.pow_dvd_iff_le_factorization hd).mpr h)
  by_cases hmval : m.factorization p = a
  · right
    intro mu hmu havoid hsuccess
    have hmu0 := cycleType_lcm_ne_zero hmu
    have hmule : mu.lcm.factorization p ≤ a := by
      have hfac := (Nat.factorization_le_iff_dvd hmu0
        (Nat.lcmUpto_ne_zero s)).mpr (cycleType_lcm_dvd_lcmUpto hmu)
      have := hfac p
      rwa [Nat.factorization_lcmUpto s hp, ← hamax] at this
    have hmuval : mu.lcm.factorization p < a := by
      rw [← not_le]
      exact fun h ↦ havoid ((hp.pow_dvd_iff_le_factorization hmu0).mpr h)
    have heq := congrArg (fun x : ℕ ↦ x.factorization p) hsuccess
    rw [Nat.factorization_lcm hmu0 hd] at heq
    change max (mu.lcm.factorization p) (d.factorization p) =
      m.factorization p at heq
    rw [hmval] at heq
    omega
  · left
    intro mu hmu hdiv hsuccess
    have hmu0 := cycleType_lcm_ne_zero hmu
    have hmule : mu.lcm.factorization p ≤ a := by
      have hfac := (Nat.factorization_le_iff_dvd hmu0
        (Nat.lcmUpto_ne_zero s)).mpr (cycleType_lcm_dvd_lcmUpto hmu)
      have := hfac p
      rwa [Nat.factorization_lcmUpto s hp, ← hamax] at this
    have hmueq : mu.lcm.factorization p = a := by
      apply Nat.le_antisymm hmule
      exact (hp.pow_dvd_iff_le_factorization hmu0).mp hdiv
    have heq := congrArg (fun x : ℕ ↦ x.factorization p) hsuccess
    rw [Nat.factorization_lcm hmu0 hd] at heq
    change max (mu.lcm.factorization p) (d.factorization p) =
      m.factorization p at heq
    rw [hmueq, max_eq_left hdval.le] at heq
    exact hmval heq.symm

theorem primePower_event_or_avoidance_le_failure
    {s d m p a : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hamax : a = p.log s) (hd : d ≠ 0) (hqnot : ¬p ^ a ∣ d) :
    orderDivisibilityWeight s (p ^ a) ≤ residualFailureWeight s d m ∨
      (orderAvoidanceCount s (p ^ a) : ℚ) / (s.factorial : ℚ) ≤
        residualFailureWeight s d m := by
  classical
  rcases primePower_residual_failure_dichotomy hp ha hamax hd hqnot with hE | hA
  · left
    unfold orderDivisibilityWeight residualFailureWeight
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro mu hmu
      simp only [Finset.mem_filter] at hmu ⊢
      exact ⟨hmu.1, hE mu hmu.1 hmu.2⟩
    · intro mu hmu _
      exact cycleWeight_nonneg (Finset.mem_filter.mp hmu).1
  · right
    rw [orderAvoidanceProbability_eq_sum_cycleWeight]
    unfold orderAvoidanceCycleTypes residualFailureWeight
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro mu hmu
      simp only [Finset.mem_filter] at hmu ⊢
      exact ⟨hmu.1, hA mu hmu.1 hmu.2⟩
    · intro mu hmu _
      exact cycleWeight_nonneg (Finset.mem_filter.mp hmu).1

theorem qCycleEventWeight_le_orderDivisibilityWeight {s q : ℕ} :
    qCycleEventWeight s q ≤ orderDivisibilityWeight s q := by
  classical
  unfold qCycleEventWeight cycleTypesContaining orderDivisibilityWeight
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro mu hmu
    simp only [Finset.mem_filter] at hmu ⊢
    exact ⟨hmu.1, Multiset.dvd_lcm hmu.2⟩
  · intro mu hmu _
    exact cycleWeight_nonneg (Finset.mem_filter.mp hmu).1

/-- Fully finite form of the prime-power endgame.  Any external analytic
argument only has to bound the residual failure mass by a rational `delta`
which satisfies the three displayed smallness inequalities. -/
theorem lcmUpto_dvd_of_residualFailureWeight_le
    {s d m : ℕ} (hs : 0 < s) (hd : d ≠ 0) (delta : ℚ)
    (hfailure : residualFailureWeight s d m ≤ delta)
    (hsmallS : delta < 1 / (s : ℚ))
    (_hsmallConst : delta < 7 / 16)
    (hsmallFinite : delta < 1 / ((Nat.factorial 225) : ℚ)) :
    Nat.lcmUpto s ∣ d := by
  by_contra hnot
  obtain ⟨p, a, hp, ha, hamax, hqs, hqnot, hsquare⟩ :=
    exists_maximal_prime_power_not_dvd hs hnot
  let q := p ^ a
  have hq2 : 2 ≤ q := by
    have := Nat.one_lt_pow ha.ne' hp.one_lt
    omega
  rcases primePower_event_or_avoidance_le_failure hp ha hamax hd hqnot with hE | hA
  · have hlower := one_div_s_le_qCycleEventWeight hq2 hqs
    have hsub := qCycleEventWeight_le_orderDivisibilityWeight (s := s) (q := q)
    have : (1 : ℚ) / s ≤ delta := hlower.trans (hsub.trans (hE.trans hfailure))
    exact (not_lt_of_ge this) hsmallS
  · have hAvoidDelta :
        (orderAvoidanceCount s q : ℚ) / (s.factorial : ℚ) ≤ delta :=
      hA.trans hfailure
    have hlarge : 9 / 16 < orderDivisibilityWeight s q := by
      have hpart := orderDivisibilityWeight_add_avoidance s q
      linarith
    have hqsmall : q < 16 := by
      by_contra hq16
      have hupp := primePower_orderDivisibilityWeight_le_nine_sixteenths
        hp ha (by omega) hqs hsquare
      exact (not_lt_of_ge hupp) hlarge
    have hs225 : s ≤ 225 := by
      have hq15 : q ≤ 15 := by omega
      have hqSq : q ^ 2 ≤ 15 ^ 2 := Nat.pow_le_pow_left hq15 2
      have hsquare' : s < q ^ 2 := by simpa [q] using hsquare
      have : s < 225 := hsquare'.trans_le (by norm_num at hqSq ⊢; exact hqSq)
      omega
    have hcount : 1 ≤ orderAvoidanceCount s q :=
      orderAvoidanceCount_pos (lt_of_lt_of_le (by omega) hq2)
    have hfacpos : (0 : ℚ) < (s.factorial : ℚ) := by positivity
    have hprobLower : (1 : ℚ) / (s.factorial : ℚ) ≤
        (orderAvoidanceCount s q : ℚ) / (s.factorial : ℚ) := by
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcount) hfacpos.le
    have hfac : s.factorial ≤ Nat.factorial 225 := Nat.factorial_le hs225
    have hfiniteLower : (1 : ℚ) / ((Nat.factorial 225) : ℚ) ≤
        1 / (s.factorial : ℚ) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast hfac
    have : (1 : ℚ) / ((Nat.factorial 225) : ℚ) ≤ delta :=
      hfiniteLower.trans (hprobLower.trans hAvoidDelta)
    exact (not_lt_of_ge this) hsmallFinite

end

/-! ### Upstream module `ErdosProblems/Erdos1161/CycleBounds.lean` -/

/-!
# Finite cycle-count bounds for Erdős Problem 1161

This file packages the cycle-count estimates used in the large-order
anticoncentration argument.  All quantities are finite cardinalities or exact
rational normalizations; no probability space is introduced.
-/

noncomputable section

/-! ## Total cycle count and its finite fibers -/

/-- The number of cycles, including fixed points, of a permutation. -/
def totalCycleCount {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (fullCycleType σ).card

/-- The number of permutations of `Fin n` having exactly `ell` cycles. -/
def exactCycleCount (n ell : ℕ) : ℕ :=
  ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
    (fun σ ↦ totalCycleCount σ = ell)).card

/-- Permutations with `ell` cycles, all of whose cycle lengths lie in `I`. -/
def restrictedCycleCount (n ell : ℕ) (I : Finset ℕ) : ℕ :=
  ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
    (fun σ ↦ (fullCycleType σ).card = ell ∧
      ∀ j ∈ fullCycleType σ, j ∈ I)).card

/-- Permutations of order exactly `m` with exactly `ell` cycles. -/
def cycleOrderCount (n m ell : ℕ) : ℕ :=
  ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
    (fun σ ↦ orderOf σ = m ∧ totalCycleCount σ = ell)).card

/-- Permutations whose order is divisible by `m` and which have exactly
`ell` cycles. -/
def cycleOrderMultipleCount (n m ell : ℕ) : ℕ :=
  ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
    (fun σ ↦ m ∣ orderOf σ ∧ totalCycleCount σ = ell)).card

/-- Permutations whose order divides `m` and which have exactly `ell`
cycles. -/
def cycleOrderDividesCount (n m ell : ℕ) : ℕ :=
  ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
    (fun σ ↦ orderOf σ ∣ m ∧ totalCycleCount σ = ell)).card

theorem cycleOrderCount_le_cycleOrderDividesCount (n m ell : ℕ) :
    cycleOrderCount n m ell ≤ cycleOrderDividesCount n m ell := by
  apply Finset.card_le_card
  intro σ hσ
  rw [Finset.mem_filter] at hσ ⊢
  exact ⟨Finset.mem_univ _, hσ.2.1 ▸ dvd_rfl, hσ.2.2⟩

theorem cycleOrderCount_le_cycleOrderMultipleCount (n m ell : ℕ) :
    cycleOrderCount n m ell ≤ cycleOrderMultipleCount n m ell := by
  apply Finset.card_le_card
  intro σ hσ
  rw [Finset.mem_filter] at hσ ⊢
  exact ⟨Finset.mem_univ _, hσ.2.1 ▸ dvd_rfl, hσ.2.2⟩

/-- For positive `m`, restricting all cycle lengths to the divisors of `m`
is exactly the event that the permutation order divides `m`. -/
theorem restrictedCycleCount_divisors_eq_cycleOrderDividesCount
    {n m ell : ℕ} (hm : m ≠ 0) :
    restrictedCycleCount n ell m.divisors = cycleOrderDividesCount n m ell := by
  apply congrArg Finset.card
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [orderOf_dvd_iff_forall_mem_fullCycleType_dvd]
  simp only [Nat.mem_divisors]
  constructor
  · rintro ⟨hcard, hdiv⟩
    exact ⟨fun j hj ↦ (hdiv j hj).1, hcard⟩
  · rintro ⟨hdiv, hcard⟩
    exact ⟨hcard, fun j hj ↦ ⟨hdiv j hj, hm⟩⟩

/-- The finite harmonic sum over the positive divisors of `m`. -/
def divisorReciprocalSum (m : ℕ) : ℝ :=
  ∑ d ∈ m.divisors, (d : ℝ)⁻¹

theorem divisorReciprocalSum_eq_divisorSum_div (m : ℕ) (hm : m ≠ 0) :
    divisorReciprocalSum m =
      (ArithmeticFunction.sigma 1 m : ℝ) / (m : ℝ) := by
  rw [divisorReciprocalSum, ArithmeticFunction.sigma_eq_sum_div, Nat.cast_sum,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  simp only [pow_one]
  have hdvd : d ∣ m := Nat.dvd_of_mem_divisors hd
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  rw [Nat.cast_div hdvd (by exact_mod_cast hdpos.ne')]
  field_simp

/-! ## A deterministic few-cycle bound -/

/-- Each cycle length is at most the degree. -/
theorem mem_fullCycleType_le_degree {n j : ℕ} {σ : Equiv.Perm (Fin n)}
    (hj : j ∈ fullCycleType σ) : j ≤ n := by
  rw [← sum_fullCycleType σ]
  exact Multiset.le_sum_of_mem hj

/-- The order of a permutation is at most the product of its cycle lengths,
and hence at most `n` raised to the number of cycles. -/
theorem orderOf_le_pow_totalCycleCount {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    orderOf σ ≤ n ^ totalCycleCount σ := by
  have hprod : (fullCycleType σ).prod ≤ n ^ (fullCycleType σ).card :=
    Multiset.prod_le_pow_card _ n fun j hj ↦ mem_fullCycleType_le_degree hj
  have hdvd : orderOf σ ∣ (fullCycleType σ).prod := by
    rw [← lcm_fullCycleType]
    exact (Multiset.lcm_dvd).2 fun _ hj ↦ Multiset.dvd_prod hj
  exact (Nat.le_of_dvd (Multiset.prod_pos fun j hj ↦
    Nat.zero_lt_one.trans_le (one_le_of_mem_fullCycleType hj)) hdvd).trans hprod

/-- In particular, an order larger than `n^ell` cannot occur on `ell`
cycles.  This is the emptiness observation used for the middle cycle-count
regime in the large-order proof. -/
theorem cycleOrderCount_eq_zero_of_pow_lt {n m ell : ℕ}
    (hlarge : n ^ ell < m) : cycleOrderCount n m ell = 0 := by
  rw [cycleOrderCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _
  rintro ⟨horder, hcycles⟩
  have hbound := orderOf_le_pow_totalCycleCount σ
  rw [horder, hcycles] at hbound
  omega

/-- The unsigned first-kind Stirling generating polynomial, evaluated in an
arbitrary commutative semiring. -/
def stirlingCycleGeneratingSum {R : Type*} [CommSemiring R] (n : ℕ) (z : R) : R :=
  ∑ ell ∈ Finset.range (n + 1), (Nat.stirlingFirst n ell : R) * z ^ ell

theorem stirlingCycleGeneratingSum_succ {R : Type*} [CommSemiring R]
    (n : ℕ) (z : R) :
    stirlingCycleGeneratingSum (n + 1) z =
      (z + n) * stirlingCycleGeneratingSum n z := by
  cases n with
  | zero => norm_num [stirlingCycleGeneratingSum, Nat.stirlingFirst,
      Finset.sum_range_succ]
  | succ n =>
      have hshift :
          (∑ k ∈ Finset.range (n + 2),
              (Nat.stirlingFirst (n + 1) (k + 1) : R) * z ^ (k + 1)) =
            ∑ k ∈ Finset.range (n + 2),
              (Nat.stirlingFirst (n + 1) k : R) * z ^ k := by
        conv_lhs => rw [Finset.sum_range_succ]
        conv_rhs => rw [Finset.sum_range_succ']
        have hend : Nat.stirlingFirst (n + 1) (n + 2) = 0 :=
          Nat.stirlingFirst_eq_zero_of_lt (by omega)
        simp [hend]
      rw [stirlingCycleGeneratingSum, stirlingCycleGeneratingSum,
        Finset.sum_range_succ']
      simp only [Nat.stirlingFirst_succ_zero, Nat.cast_zero, zero_mul]
      have hrec (k : ℕ) :
          Nat.stirlingFirst (n + 2) (k + 1) =
            (n + 1) * Nat.stirlingFirst (n + 1) (k + 1) +
              Nat.stirlingFirst (n + 1) k := by
        exact Nat.stirlingFirst_succ_succ (n + 1) k
      simp_rw [hrec, Nat.cast_add, Nat.cast_mul, add_mul]
      rw [Finset.sum_add_distrib]
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, hshift]
      have hz :
          (∑ k ∈ Finset.range (n + 2),
              (Nat.stirlingFirst (n + 1) k : R) * z ^ (k + 1)) =
            z * ∑ k ∈ Finset.range (n + 2),
              (Nat.stirlingFirst (n + 1) k : R) * z ^ k := by
        rw [mul_comm z, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        rw [pow_succ]
        ring
      rw [hz]
      push_cast
      ring

/-- The exact cycle-count generating identity
`sum_ell s(n,ell) z^ell = z(z+1)...(z+n-1)`. -/
theorem stirlingCycleGeneratingSum_eq_prod {R : Type*} [CommSemiring R]
    (n : ℕ) (z : R) :
    stirlingCycleGeneratingSum n z =
      ∏ j ∈ Finset.range n, (z + j) := by
  induction n with
  | zero => simp [stirlingCycleGeneratingSum]
  | succ n ih =>
      rw [stirlingCycleGeneratingSum_succ, ih, Finset.prod_range_succ]
      ring

theorem prod_two_add_range (n : ℕ) :
    (∏ j ∈ Finset.range n, (2 + j)) = (n + 1).factorial := by
  rw [← Nat.ascFactorial_eq_prod_range]
  simpa [Nat.add_comm] using Nat.factorial_mul_ascFactorial 1 n

/-- At `z=2`, the generating function is exactly `(n+1)!`. -/
theorem stirlingCycleGeneratingSum_two (n : ℕ) :
    stirlingCycleGeneratingSum n (2 : ℕ) = (n + 1).factorial := by
  rw [stirlingCycleGeneratingSum_eq_prod]
  simpa only [Nat.cast_id] using prod_two_add_range n

/-- The number of cycle-count coefficients above the threshold `t`. -/
def stirlingCycleTail (n t : ℕ) : ℕ :=
  ∑ ell ∈ (Finset.range (n + 1)).filter (fun ell ↦ t < ell),
    Nat.stirlingFirst n ell

/-- Finite Markov inequality at `z=2`.  After dividing by `n!`, this is
`P(c(π_n)>t) ≤ (n+1)/2^t`. -/
theorem two_pow_mul_stirlingCycleTail_le (n t : ℕ) :
    2 ^ t * stirlingCycleTail n t ≤ (n + 1).factorial := by
  rw [stirlingCycleTail, Finset.mul_sum]
  calc
    (∑ ell ∈ (Finset.range (n + 1)).filter (fun ell ↦ t < ell),
        2 ^ t * Nat.stirlingFirst n ell) ≤
        ∑ ell ∈ (Finset.range (n + 1)).filter (fun ell ↦ t < ell),
          Nat.stirlingFirst n ell * 2 ^ ell := by
      apply Finset.sum_le_sum
      intro ell hell
      rw [Finset.mem_filter] at hell
      have hp : 2 ^ t ≤ 2 ^ ell :=
        pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (Nat.le_of_lt hell.2)
      simpa [mul_comm] using Nat.mul_le_mul_right (Nat.stirlingFirst n ell) hp
    _ ≤ ∑ ell ∈ Finset.range (n + 1), Nat.stirlingFirst n ell * 2 ^ ell := by
      exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = (n + 1).factorial := stirlingCycleGeneratingSum_two n

end

/-! ### Upstream module `ErdosProblems/Erdos1161/CycleTail.lean` -/

section
open _root_.Equiv

noncomputable def liftFinPerm {n : ℕ} (e : Perm (Fin n)) : Perm (Fin (n + 1)) :=
  e.extendDomain (Equiv.ofInjective
    (⟨Fin.succ, Fin.succ_injective n⟩ : Fin n ↪ Fin (n + 1)).1
    (⟨Fin.succ, Fin.succ_injective n⟩ : Fin n ↪ Fin (n + 1)).2)

@[simp] theorem liftFinPerm_zero {n : ℕ} (e : Perm (Fin n)) :
  liftFinPerm e 0 = 0 := by
  rw [liftFinPerm, Perm.extendDomain_apply_not_subtype]
  simp

@[simp] theorem liftFinPerm_succ {n : ℕ} (e : Perm (Fin n)) (x : Fin n) :
    liftFinPerm e x.succ = (e x).succ := by
  exact Perm.extendDomain_apply_image e _ x

theorem cycleType_liftFinPerm {n : ℕ} (e : Perm (Fin n)) :
    (liftFinPerm e).cycleType = e.cycleType := by
  unfold liftFinPerm
  rw [Perm.cycleType_extendDomain]

theorem decomposeFin_symm_eq {n : ℕ} (p : Fin (n + 1)) (e : Perm (Fin n)) :
    Perm.decomposeFin.symm (p, e) = swap 0 p * liftFinPerm e := by
  ext x
  refine Fin.cases ?_ (fun x => ?_) x
  · simp
  · simp

theorem isCycle_swap_mul_of_mem_support_of_not_mem_support
    {α : Type*} [Fintype α] [DecidableEq α] {c : Perm α} (hc : c.IsCycle)
    {x q : α} (hq : q ∈ c.support) (hx : x ∉ c.support) :
    (swap x q * c).IsCycle := by
  let l := c.toList q
  have hl2 : 2 ≤ l.length := by
    simpa [l] using
      (Perm.two_le_length_toList_iff_mem_support (p := c) (x := q)).mpr hq
  have hlnodup : l.Nodup := by
    simpa [l] using Perm.nodup_toList c q
  have hxl : x ∉ l := by
    intro hmem
    have hsc : c.SameCycle q x := (Perm.mem_toList_iff.mp hmem).1
    have hfixed : c q = q ↔ c x = x := hsc.apply_eq_self_iff
    exact (Perm.mem_support.mp hq) (hfixed.mpr (Perm.notMem_support.mp hx))
  have hform : l.formPerm = c := by
    change (c.toList q).formPerm = c
    rw [Perm.formPerm_toList, hc.cycleOf_eq (Perm.mem_support.mp hq)]
  have hlne : l ≠ [] := by
    intro h
    simp [h] at hl2
  obtain ⟨a, t, hlt⟩ := List.exists_cons_of_ne_nil hlne
  have haq : a = q := by
    have hfirst := Perm.toList_getElem_zero c q hq
    change l[0]'_ = q at hfirst
    simp only [hlt, List.getElem_cons_zero] at hfirst
    exact hfirst
  subst a
  rw [← hform, hlt, ← List.formPerm_cons_cons]
  exact List.isCycle_formPerm (by simpa [hlt] using hlnodup.cons hxl)
    (by simp)

theorem card_support_swap_mul_of_mem_support_of_not_mem_support
    {α : Type*} [Fintype α] [DecidableEq α] {c : Perm α} (hc : c.IsCycle)
    {x q : α} (hq : q ∈ c.support) (hx : x ∉ c.support) :
    (swap x q * c).support.card = c.support.card + 1 := by
  let l := c.toList q
  have hlnodup : l.Nodup := by simpa [l] using Perm.nodup_toList c q
  have hxl : x ∉ l := by
    intro hmem
    have hsc : c.SameCycle q x := (Perm.mem_toList_iff.mp hmem).1
    have hfixed : c q = q ↔ c x = x := hsc.apply_eq_self_iff
    exact (Perm.mem_support.mp hq) (hfixed.mpr (Perm.notMem_support.mp hx))
  have hl2 : 2 ≤ l.length := by
    simpa [l] using
      (Perm.two_le_length_toList_iff_mem_support (p := c) (x := q)).mpr hq
  have hlne : l ≠ [] := by
    intro h
    simp [h] at hl2
  have hform : l.formPerm = c := by
    change (c.toList q).formPerm = c
    rw [Perm.formPerm_toList, hc.cycleOf_eq (Perm.mem_support.mp hq)]
  obtain ⟨a, t, hlt⟩ := List.exists_cons_of_ne_nil hlne
  have haq : a = q := by
    have hfirst := Perm.toList_getElem_zero c q hq
    change l[0]'_ = q at hfirst
    simpa only [hlt, List.getElem_cons_zero] using hfirst
  subst a
  have heq : swap x q * c = (x :: l).formPerm := by
    rw [hlt, List.formPerm_cons_cons]
    rw [← hlt, hform]
  rw [heq, List.support_formPerm_of_nodup (x :: l) (hlnodup.cons hxl)]
  · rw [List.card_toFinset, List.dedup_eq_self.mpr (hlnodup.cons hxl)]
    simp [l, Perm.length_toList, hc.cycleOf_eq (Perm.mem_support.mp hq)]
  · intro y hy
    have hlen := congrArg List.length hy
    have hzero : l.length = 0 := by simpa using hlen
    omega

@[simp] theorem totalCycleCount_eq {n : ℕ} (e : Perm (Fin n)) :
    Erdos1161.totalCycleCount e = e.cycleType.card + (n - e.cycleType.sum) := by
  simp [Erdos1161.totalCycleCount, Erdos1161.fullCycleType,
    Erdos1161.fixedPointCount_eq]

theorem totalCycleCount_eq_card_sub_support {n : ℕ} (e : Perm (Fin n)) :
    Erdos1161.totalCycleCount e = e.cycleType.card + (n - e.support.card) := by
  rw [totalCycleCount_eq, e.sum_cycleType]

theorem totalCycleCount_liftFinPerm {n : ℕ} (e : Perm (Fin n)) :
    Erdos1161.totalCycleCount (liftFinPerm e) = Erdos1161.totalCycleCount e + 1 := by
  rw [totalCycleCount_eq, totalCycleCount_eq, cycleType_liftFinPerm]
  have hsum : e.cycleType.sum ≤ n := by simpa using e.sum_cycleType_le
  omega

theorem totalCycleCount_decomposeFin_symm {n : ℕ} (p : Fin (n + 1))
    (e : Perm (Fin n)) :
    Erdos1161.totalCycleCount (Perm.decomposeFin.symm (p, e)) =
      if p = 0 then Erdos1161.totalCycleCount e + 1
      else Erdos1161.totalCycleCount e := by
  rw [decomposeFin_symm_eq]
  by_cases hp0 : p = 0
  · subst p
    rw [if_pos rfl]
    rw [show swap (0 : Fin (n + 1)) 0 = 1 by
      ext x
      simp [Perm.one_def], one_mul]
    simpa using totalCycleCount_liftFinPerm e
  · rw [if_neg hp0]
    obtain ⟨a, rfl⟩ := Fin.eq_succ_of_ne_zero hp0
    let f := liftFinPerm e
    let p : Fin (n + 1) := a.succ
    have hp0' : p ≠ 0 := Fin.succ_ne_zero a
    have hf0 : f 0 = 0 := liftFinPerm_zero e
    by_cases ha : e a = a
    · have hfp : f p = p := by simp [f, p, ha]
      have hd : Perm.Disjoint (swap 0 p) f := by
        intro y
        by_cases hy0 : y = 0
        · exact Or.inr (by simpa [hy0] using hf0)
        by_cases hyp : y = p
        · exact Or.inr (by simpa [hyp] using hfp)
        exact Or.inl (swap_apply_of_ne_of_ne hy0 hyp)
      have hswapcycle : (swap 0 p).IsCycle := Perm.isCycle_swap hp0'.symm
      have hswapcard : (swap 0 p).support.card = 2 :=
        Perm.card_support_swap hp0'.symm
      rw [totalCycleCount_eq_card_sub_support,
        totalCycleCount_eq_card_sub_support, hd.cycleType_mul, hd.card_support_mul,
        hswapcycle.cycleType, hswapcard]
      rw [cycleType_liftFinPerm]
      have hesupp : e.support.card < n := by
        calc
          e.support.card < (Finset.univ : Finset (Fin n)).card := by
            apply Finset.card_lt_card
            apply Finset.ssubset_iff_subset_ne.mpr
            refine ⟨Finset.subset_univ _, ?_⟩
            intro heq
            have hamem : a ∈ e.support := by rw [heq]; simp
            exact (Perm.notMem_support.mpr ha) hamem
          _ = n := by simp
      have hfsupp : f.support.card = e.support.card := by
        rw [← f.sum_cycleType, ← e.sum_cycleType, cycleType_liftFinPerm]
      simp only [Multiset.card_add, Multiset.card_singleton]
      omega
    · have hpmem : p ∈ f.support := by
        rw [Perm.mem_support]
        simpa [f, p] using ha
      let c := f.cycleOf p
      let r := f * c⁻¹
      have hc : c.IsCycle := Perm.isCycle_cycleOf f (Perm.mem_support.mp hpmem)
      have hcmem : c ∈ f.cycleFactorsFinset := by
        exact Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hpmem
      have hdrc : Perm.Disjoint r c := by
        exact Perm.disjoint_mul_inv_of_mem_cycleFactorsFinset hcmem
      have hrc : r * c = f := by simp [r]
      have hcr : c * r = f := (hdrc.commute.eq.symm).trans hrc
      have h0notc : 0 ∉ c.support := by
        intro hmem
        exact (Perm.notMem_support.mpr hf0)
          (Perm.mem_cycleFactorsFinset_support_le hcmem hmem)
      have hpc : p ∈ c.support := by
        rw [Perm.mem_support]
        change f.cycleOf p p ≠ p
        rw [Perm.cycleOf_apply_self]
        exact Perm.mem_support.mp hpmem
      let h := swap 0 p * c
      have hhcycle : h.IsCycle := by
        exact isCycle_swap_mul_of_mem_support_of_not_mem_support hc hpc h0notc
      have hhcard : h.support.card = c.support.card + 1 := by
        exact card_support_swap_mul_of_mem_support_of_not_mem_support hc hpc h0notc
      have hdrh : Perm.Disjoint r h := by
        intro y
        by_cases hry : r y = y
        · exact Or.inl hry
        right
        have hyr : y ∈ r.support := Perm.mem_support.mpr hry
        have hyc : y ∉ c.support := by
          intro hyc
          exact (Finset.disjoint_left.mp hdrc.disjoint_support) hyr hyc
        have hcy : c y = y := Perm.notMem_support.mp hyc
        have hy0 : y ≠ 0 := by
          intro hy
          subst y
          have : 0 ∈ f.support := by
            rw [← hrc, hdrc.support_mul]
            exact Finset.mem_union_left _ hyr
          exact (Perm.notMem_support.mpr hf0) this
        have hyp : y ≠ p := by
          intro hy
          subst y
          exact hyc hpc
        simp [h, hcy, swap_apply_of_ne_of_ne hy0 hyp]
      have hdecomp : swap 0 p * f = h * r := by
        rw [← hcr]
        simp [h, mul_assoc]
      have hfsupp : f.support.card = e.support.card := by
        rw [← f.sum_cycleType, ← e.sum_cycleType, cycleType_liftFinPerm]
      have hftype : f.cycleType.card = e.cycleType.card := by
        rw [cycleType_liftFinPerm]
      have hrcType : f.cycleType.card = r.cycleType.card + c.cycleType.card := by
        rw [← hrc, hdrc.cycleType_mul, Multiset.card_add]
      have hrcSupport : f.support.card = r.support.card + c.support.card := by
        rw [← hrc, hdrc.card_support_mul]
      have hhType : h.cycleType.card = 1 := by rw [hhcycle.cycleType]; simp
      have hcType : c.cycleType.card = 1 := by rw [hc.cycleType]; simp
      rw [hdecomp, totalCycleCount_eq_card_sub_support,
        totalCycleCount_eq_card_sub_support, hdrh.symm.cycleType_mul,
        hdrh.symm.card_support_mul, Multiset.card_add]
      omega

theorem exactCycleCount_zero (ell : ℕ) :
    Erdos1161.exactCycleCount 0 ell = if ell = 0 then 1 else 0 := by
  classical
  rw [Erdos1161.exactCycleCount]
  rw [show (Finset.univ : Finset (Perm (Fin 0))) = {1} by
    ext σ
    simp [Subsingleton.elim σ 1]]
  have htc : ∀ σ : Perm (Fin 0), Erdos1161.totalCycleCount σ = 0 := by
    intro σ
    rw [totalCycleCount_eq]
    have hσ : σ = 1 := Subsingleton.elim σ 1
    subst σ
    simp
  by_cases h : ell = 0
  · subst ell
    have hall :
        ({1} : Finset (Perm (Fin 0))).filter
          (fun σ ↦ Erdos1161.totalCycleCount σ = 0) = {1} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · exact And.left
      · intro _
        exact ⟨Subsingleton.elim σ 1, htc σ⟩
    rw [hall]
    simp
  · have hempty :
        ({1} : Finset (Perm (Fin 0))).filter
          (fun σ ↦ Erdos1161.totalCycleCount σ = ell) = ∅ := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and]
      intro _ hcard
      exact h (by rw [← hcard, htc σ])
    rw [hempty]
    simp [h]

theorem exactCycleCount_succ_succ (n ell : ℕ) :
    Erdos1161.exactCycleCount (n + 1) (ell + 1) =
      n * Erdos1161.exactCycleCount n (ell + 1) +
        Erdos1161.exactCycleCount n ell := by
  classical
  rw [Erdos1161.exactCycleCount, Finset.univ_perm_fin_succ]
  simp only [Finset.filter_map, Finset.card_map, Function.Embedding.coeFn_mk,
    Function.comp_apply]
  let A : Finset (Fin (n + 1) × Perm (Fin n)) :=
    ({0} : Finset (Fin (n + 1))) ×ˢ
      (Finset.univ.filter fun e : Perm (Fin n) ↦
        Erdos1161.totalCycleCount e = ell)
  let B : Finset (Fin (n + 1) × Perm (Fin n)) :=
    ((Finset.univ : Finset (Fin (n + 1))).erase 0) ×ˢ
      (Finset.univ.filter fun e : Perm (Fin n) ↦
        Erdos1161.totalCycleCount e = ell + 1)
  have hfilter :
      (Finset.univ.filter fun pe : Fin (n + 1) × Perm (Fin n) ↦
        Erdos1161.totalCycleCount (Perm.decomposeFin.symm pe) = ell + 1) =
        A ∪ B := by
    ext pe
    rcases pe with ⟨p, e⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      A, B, Finset.mem_product, Finset.mem_singleton, Finset.mem_erase]
    rw [totalCycleCount_decomposeFin_symm]
    by_cases hp : p = 0
    · subst p
      simp
    · simp [hp]
  rw [hfilter, Finset.card_union_of_disjoint]
  · simp [A, B, Erdos1161.exactCycleCount, Nat.add_comm]
  · rw [Finset.disjoint_left]
    intro pe hA hB
    rcases pe with ⟨p, e⟩
    simp only [Finset.singleton_product, totalCycleCount_eq, Finset.mem_map,
      Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk,
      Prod.mk.injEq, exists_eq_right_right, Finset.mem_product, Finset.mem_erase,
      ne_eq, and_true, A, B] at hA hB
    exact hB.1 hA.2.symm

theorem totalCycleCount_pos {n : ℕ} (hn : 0 < n) (e : Perm (Fin n)) :
    0 < Erdos1161.totalCycleCount e := by
  rw [Erdos1161.totalCycleCount, Multiset.card_pos]
  intro hzero
  have hsum := Erdos1161.sum_fullCycleType e
  rw [hzero] at hsum
  simp at hsum
  omega

theorem totalCycleCount_le {n : ℕ} (e : Perm (Fin n)) :
    Erdos1161.totalCycleCount e ≤ n := by
  let mu := Erdos1161.fullCycleType e
  have card_le_sum_of_one_le (nu : Multiset ℕ)
      (hpos : ∀ a ∈ nu, 1 ≤ a) : nu.card ≤ nu.sum := by
    induction nu using Multiset.induction_on with
    | empty => simp
    | @cons a nu ih =>
        rw [Multiset.card_cons, Multiset.sum_cons]
        have ha : 1 ≤ a := hpos a (by simp)
        have htail : ∀ b ∈ nu, 1 ≤ b := by
          intro b hb
          exact hpos b (by simp [hb])
        have := ih htail
        omega
  have hcard : mu.card ≤ mu.sum := card_le_sum_of_one_le mu fun a ha ↦
    Erdos1161.one_le_of_mem_fullCycleType (σ := e) ha
  calc
    Erdos1161.totalCycleCount e = mu.card := rfl
    _ ≤ mu.sum := hcard
    _ = n := Erdos1161.sum_fullCycleType e

theorem exactCycleCount_succ_zero (n : ℕ) :
    Erdos1161.exactCycleCount (n + 1) 0 = 0 := by
  rw [Erdos1161.exactCycleCount, Finset.card_eq_zero]
  rw [Finset.filter_eq_empty_iff]
  intro e _
  exact (totalCycleCount_pos (Nat.zero_lt_succ n) e).ne'

theorem exactCycleCount_eq_stirlingFirst : ∀ n ell : ℕ,
    Erdos1161.exactCycleCount n ell = Nat.stirlingFirst n ell
  | 0, ell => by
      rw [exactCycleCount_zero]
      cases ell <;> simp [Nat.stirlingFirst]
  | n + 1, ell => by
      cases ell with
      | zero => rw [exactCycleCount_succ_zero, Nat.stirlingFirst_succ_zero]
      | succ ell =>
          rw [exactCycleCount_succ_succ, exactCycleCount_eq_stirlingFirst,
            exactCycleCount_eq_stirlingFirst, Nat.stirlingFirst_succ_succ]

/-- The number of permutations having more than `t` cycles, fixed points included. -/
def cycleCountTail (n t : ℕ) : ℕ :=
  ((Finset.univ : Finset (Perm (Fin n))).filter fun e ↦
    t < Erdos1161.totalCycleCount e).card

theorem cycleCountTail_eq_stirlingCycleTail (n t : ℕ) :
    cycleCountTail n t = Erdos1161.stirlingCycleTail n t := by
  classical
  let S := (Finset.range (n + 1)).filter fun ell ↦ t < ell
  have hevent :
      ((Finset.univ : Finset (Perm (Fin n))).filter fun e ↦
        t < Erdos1161.totalCycleCount e) =
      Finset.univ.filter (fun e : Perm (Fin n) ↦
        Erdos1161.totalCycleCount e ∈ S) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S,
      Finset.mem_range, Nat.lt_succ_iff]
    constructor
    · intro ht
      exact ⟨totalCycleCount_le e, ht⟩
    · exact And.right
  have h := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Perm (Fin n))) S Erdos1161.totalCycleCount
  calc
    cycleCountTail n t =
        ∑ ell ∈ S, Erdos1161.exactCycleCount n ell := by
      rw [cycleCountTail, hevent]
      simpa [Erdos1161.exactCycleCount] using h.symm
    _ = ∑ ell ∈ S, Nat.stirlingFirst n ell := by
      apply Finset.sum_congr rfl
      intro ell _
      exact exactCycleCount_eq_stirlingFirst n ell
    _ = Erdos1161.stirlingCycleTail n t := by
      rfl

theorem two_pow_mul_cycleCountTail_le (n t : ℕ) :
    2 ^ t * cycleCountTail n t ≤ (n + 1).factorial := by
  rw [cycleCountTail_eq_stirlingCycleTail]
  exact Erdos1161.two_pow_mul_stirlingCycleTail_le n t

end

/-! ### Upstream module `ErdosProblems/Erdos1161/PrimePowerAssignment.lean` -/

/-!
# Assigning prime powers to exposed cycles

This file formalizes the finite ``decrement chain'' estimate used as
Lemma 2.5 in Beker's proof.  A list in `positiveCompositions n ell` is a
possible sequence of cycle lengths obtained by repeatedly exposing the
cycle containing a distinguished remaining letter.  Its weight is the
product of the reciprocal sizes of the successive remaining sets.
-/

noncomputable section

/-- Positive compositions of `n` into exactly `ell` parts. -/
def positiveCompositions : (n ell : ℕ) → Finset (List ℕ)
  | n, 0 => if n = 0 then {[]} else ∅
  | n, ell + 1 =>
      (Finset.Icc 1 n).biUnion fun j ↦
        (positiveCompositions (n - j) ell).image (List.cons j)

@[simp] theorem mem_positiveCompositions_zero {n : ℕ} :
    [] ∈ positiveCompositions n 0 ↔ n = 0 := by
  unfold positiveCompositions
  by_cases hn : n = 0 <;> simp [hn]

@[simp] theorem mem_positiveCompositions_succ {n ell : ℕ} {xs : List ℕ} :
    xs ∈ positiveCompositions n (ell + 1) ↔
      ∃ j ∈ Finset.Icc 1 n, ∃ ys ∈ positiveCompositions (n - j) ell,
        j :: ys = xs := by
  simp [positiveCompositions]

theorem mem_positiveCompositions_iff {n ell : ℕ} {xs : List ℕ} :
    xs ∈ positiveCompositions n ell ↔
      xs.length = ell ∧ xs.sum = n ∧ ∀ j ∈ xs, 0 < j := by
  induction ell generalizing n xs with
  | zero =>
      cases xs with
      | nil => simp [eq_comm]
      | cons j js =>
          by_cases hn : n = 0 <;> simp [positiveCompositions, hn]
  | succ ell ih =>
      constructor
      · intro h
        rw [mem_positiveCompositions_succ] at h
        obtain ⟨j, hj, ys, hys, rfl⟩ := h
        have hdata := ih.mp hys
        rw [Finset.mem_Icc] at hj
        simp only [List.length_cons, List.sum_cons, List.mem_cons]
        refine ⟨congrArg Nat.succ hdata.1, ?_, ?_⟩
        · omega
        · rintro a (rfl | ha)
          · omega
          · exact hdata.2.2 a ha
      · rintro ⟨hlen, hsum, hpos⟩
        cases xs with
        | nil => simp at hlen
        | cons j ys =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          simp only [List.sum_cons] at hsum
          have hjpos : 0 < j := hpos j (by simp)
          have hjle : j ≤ n := by omega
          rw [mem_positiveCompositions_succ]
          refine ⟨j, Finset.mem_Icc.mpr ⟨hjpos, hjle⟩, ys, ih.mpr ?_, rfl⟩
          refine ⟨hlen, ?_, ?_⟩
          · omega
          · intro a ha
            exact hpos a (by simp [ha])

/-- The probability weight of an exposed sequence of cycle lengths. -/
def decrementWeight : (n : ℕ) → List ℕ → ℚ
  | _, [] => 1
  | n, j :: js => (1 / (n : ℚ)) * decrementWeight (n - j) js

theorem decrementWeight_nonneg (n : ℕ) (xs : List ℕ) :
    0 ≤ decrementWeight n xs := by
  induction xs generalizing n with
  | nil => simp [decrementWeight]
  | cons j js ih =>
      simp only [decrementWeight]
      exact mul_nonneg (by positivity) (ih _)

/-- Total decrement-chain mass subject to one divisibility requirement per
successive exposed cycle. -/
def constrainedDecrementMass : (n : ℕ) → List ℕ → ℚ
  | n, [] => if n = 0 then 1 else 0
  | n, q :: qs =>
      ∑ j ∈ (Finset.Icc 1 n).filter (q ∣ ·),
        (1 / (n : ℚ)) * constrainedDecrementMass (n - j) qs

theorem constrainedDecrementMass_eq_sum (n : ℕ) (qs : List ℕ) :
    constrainedDecrementMass n qs =
      ∑ xs ∈ positiveCompositions n qs.length,
        if List.Forall₂ (· ∣ ·) qs xs then decrementWeight n xs else 0 := by
  induction qs generalizing n with
  | nil =>
      simp only [constrainedDecrementMass, List.length_nil]
      by_cases hn : n = 0
      · subst n
        simp [positiveCompositions, decrementWeight]
      · simp [positiveCompositions, hn]
  | cons q qs ih =>
      rw [constrainedDecrementMass, Finset.sum_filter]
      simp only [List.length_cons, positiveCompositions]
      have hdisj : Set.Pairwise (Finset.Icc 1 n : Set ℕ) fun a b ↦
          Disjoint
            ((positiveCompositions (n - a) qs.length).image (List.cons a))
            ((positiveCompositions (n - b) qs.length).image (List.cons b)) := by
        intro a _ b _ hab
        rw [Finset.disjoint_left]
        rintro xs hxa hxb
        rw [Finset.mem_image] at hxa hxb
        obtain ⟨ys, _, rfl⟩ := hxa
        obtain ⟨zs, _, hzs⟩ := hxb
        exact hab (by simpa using (congrArg List.head? hzs).symm)
      rw [Finset.sum_biUnion hdisj]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_image]
      · simp only [List.forall₂_cons, decrementWeight]
        by_cases hq : q ∣ j
        · simp only [hq, true_and, if_true]
          rw [ih, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro xs hxs
          by_cases htail : List.Forall₂ (· ∣ ·) qs xs <;> simp [htail]
        · simp [hq]
      · intro a _ b _ hab
        exact (List.cons.inj hab).2

theorem card_positive_multiples (n q : ℕ) :
    ((Finset.Icc 1 n).filter (q ∣ ·)).card = n / q := by
  have hfin : (Finset.Icc 1 n).filter (q ∣ ·) =
      (Finset.range (n + 1)).filter fun k ↦ k ≠ 0 ∧ q ∣ k := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    omega
  rw [hfin]
  exact Nat.card_multiples' n q

/-- A fixed assignment of positive divisors to exposed cycles has mass at
most the reciprocal of their product. -/
theorem constrainedDecrementMass_le_inv_prod {n : ℕ} {qs : List ℕ}
    (hqs : ∀ q ∈ qs, 0 < q) :
    constrainedDecrementMass n qs ≤ 1 / (qs.prod : ℚ) := by
  induction qs generalizing n with
  | nil =>
      simp only [constrainedDecrementMass, List.prod_nil, Nat.cast_one, div_one]
      split <;> norm_num
  | cons q qs ih =>
      have hq : 0 < q := hqs q (by simp)
      have htail : ∀ r ∈ qs, 0 < r := by
        intro r hr
        exact hqs r (by simp [hr])
      have hprod : 0 < qs.prod := List.prod_pos htail
      rw [constrainedDecrementMass]
      calc
        (∑ j ∈ (Finset.Icc 1 n).filter (q ∣ ·),
            (1 / (n : ℚ)) * constrainedDecrementMass (n - j) qs) ≤
            ∑ _j ∈ (Finset.Icc 1 n).filter (q ∣ ·),
              (1 / (n : ℚ)) * (1 / (qs.prod : ℚ)) := by
          apply Finset.sum_le_sum
          intro j hj
          exact mul_le_mul_of_nonneg_left (ih htail) (by positivity)
        _ = (((Finset.Icc 1 n).filter (q ∣ ·)).card : ℚ) *
              ((1 / (n : ℚ)) * (1 / (qs.prod : ℚ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (1 / (q : ℚ)) * (1 / (qs.prod : ℚ)) := by
          rw [card_positive_multiples]
          by_cases hn : n = 0
          · subst n
            simp only [Nat.zero_div, Nat.cast_zero, zero_mul]
            exact mul_nonneg
              (div_nonneg (by norm_num)
                (show (0 : ℚ) ≤ (q : ℚ) by exact_mod_cast hq.le))
              (div_nonneg (by norm_num)
                (show (0 : ℚ) ≤ (qs.prod : ℚ) by exact_mod_cast hprod.le))
          · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
            have hdiv : ((n / q : ℕ) : ℚ) ≤ (n : ℚ) / q := by
              apply (le_div_iff₀ (by exact_mod_cast hq)).2
              exact_mod_cast Nat.div_mul_le_self n q
            have hnR : (0 : ℚ) < n := by exact_mod_cast hnpos
            have hqR : (0 : ℚ) < q := by exact_mod_cast hq
            have hratio : ((n / q : ℕ) : ℚ) * (1 / (n : ℚ)) ≤ 1 / (q : ℚ) := by
              calc
                ((n / q : ℕ) : ℚ) * (1 / (n : ℚ)) ≤
                    ((n : ℚ) / q) * (1 / (n : ℚ)) :=
                  mul_le_mul_of_nonneg_right hdiv (by positivity)
                _ = 1 / (q : ℚ) := by field_simp
            calc
              ((n / q : ℕ) : ℚ) * ((1 / (n : ℚ)) * (1 / (qs.prod : ℚ))) =
                  (((n / q : ℕ) : ℚ) * (1 / (n : ℚ))) * (1 / (qs.prod : ℚ)) := by ring
              _ ≤ (1 / (q : ℚ)) * (1 / (qs.prod : ℚ)) :=
                mul_le_mul_of_nonneg_right hratio (by positivity)
        _ = 1 / ((q :: qs).prod : ℚ) := by
          simp only [List.prod_cons, Nat.cast_mul]
          field_simp

/-! ## Exposed lists and complete cycle types -/

/-- The distinct list orderings of a multiset. -/
def multisetArrangements (mu : Multiset ℕ) : Finset (List ℕ) :=
  mu.toList.permutations.toFinset

@[simp] theorem mem_multisetArrangements {mu : Multiset ℕ} {xs : List ℕ} :
    xs ∈ multisetArrangements mu ↔ (xs : Multiset ℕ) = mu := by
  simp only [multisetArrangements, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    exact (Multiset.coe_eq_coe.mpr h).trans (Multiset.coe_toList mu)
  · intro h
    exact Multiset.coe_eq_coe.mp (h.trans (Multiset.coe_toList mu).symm)

theorem multisetArrangements_eq_biUnion_erase {mu : Multiset ℕ}
    (hmu : mu ≠ 0) :
    multisetArrangements mu =
      mu.toFinset.biUnion fun j ↦
        (multisetArrangements (mu.erase j)).image (List.cons j) := by
  ext xs
  cases xs with
  | nil =>
      simp only [mem_multisetArrangements, Finset.mem_biUnion,
        Finset.mem_image]
      have hz : (0 : Multiset ℕ) ≠ mu := Ne.symm hmu
      simp [hz]
  | cons a xs =>
      simp only [mem_multisetArrangements,
        Finset.mem_biUnion, Finset.mem_image]
      constructor
      · intro h
        have ha : a ∈ mu := by rw [← h]; simp
        refine ⟨a, by simpa using ha, xs, ?_, rfl⟩
        rw [← h]
        simp
      · rintro ⟨j, hj, ys, hys, hcons⟩
        have hje : j ∈ mu := by simpa using hj
        rw [← hcons]
        change j ::ₘ (ys : Multiset ℕ) = mu
        rw [hys, Multiset.cons_erase hje]

theorem images_cons_pairwise_disjoint (mu : Multiset ℕ) :
    Set.Pairwise (mu.toFinset : Set ℕ) fun a b ↦
      Disjoint
        ((multisetArrangements (mu.erase a)).image (List.cons a))
        ((multisetArrangements (mu.erase b)).image (List.cons b)) := by
  intro a _ b _ hab
  rw [Finset.disjoint_left]
  rintro xs hxa hxb
  rw [Finset.mem_image] at hxa hxb
  obtain ⟨ys, _, rfl⟩ := hxa
  obtain ⟨zs, _, hzs⟩ := hxb
  have : a = b := by simpa using (congrArg List.head? hzs).symm
  exact hab this

/-- Splitting a complete cycle type according to the first exposed cycle
turns its cycle-index weight into decrement-chain weights. -/
theorem sum_decrementWeight_multisetArrangements (mu : Multiset ℕ)
    (hpos : ∀ j ∈ mu, 0 < j) :
    ∑ xs ∈ multisetArrangements mu, decrementWeight mu.sum xs =
      completeCycleWeight mu := by
  induction hcard : mu.card using Nat.strong_induction_on generalizing mu with
  | h k ih =>
      by_cases hmu : mu = 0
      · subst mu
        simp [multisetArrangements, decrementWeight, completeCycleWeight,
          completeCycleDenominator]
      · have hsumpos : 0 < mu.sum := by
          obtain ⟨j, hj⟩ := Multiset.exists_mem_of_ne_zero hmu
          exact (hpos j hj).trans_le (Multiset.le_sum_of_mem hj)
        rw [multisetArrangements_eq_biUnion_erase hmu]
        rw [Finset.sum_biUnion (images_cons_pairwise_disjoint mu)]
        have himage (j : ℕ) :
            (∑ xs ∈ (multisetArrangements (mu.erase j)).image (List.cons j),
                decrementWeight mu.sum xs) =
              ∑ xs ∈ multisetArrangements (mu.erase j),
                decrementWeight mu.sum (j :: xs) := by
          rw [Finset.sum_image]
          intro a _ b _ hab
          exact (List.cons.inj hab).2
        simp_rw [himage]
        calc
            (∑ j ∈ mu.toFinset,
                ∑ xs ∈ multisetArrangements (mu.erase j),
                  decrementWeight mu.sum (j :: xs)) =
                ∑ j ∈ mu.toFinset,
                  (1 / (mu.sum : ℚ)) * completeCycleWeight (mu.erase j) := by
              apply Finset.sum_congr rfl
              intro j hj
              have hjmu : j ∈ mu := by simpa using hj
              have hsum : mu.sum - j = (mu.erase j).sum := by
                rw [← Multiset.cons_erase hjmu]
                simp
              simp_rw [decrementWeight, hsum, ← Finset.mul_sum]
              rw [ih (mu.erase j).card]
              · have hkpos : 0 < k := by
                  rw [← hcard, Multiset.card_pos]
                  exact hmu
                rw [Multiset.card_erase_of_mem hjmu, hcard]
                exact Nat.pred_lt hkpos.ne'
              · intro a ha
                exact hpos a (Multiset.mem_of_mem_erase ha)
              · rfl
            _ = (1 / (mu.sum : ℚ)) *
                  ∑ j ∈ mu.toFinset, completeCycleWeight (mu.erase j) := by
              rw [Finset.mul_sum]
            _ = completeCycleWeight mu := by
              rw [sum_completeCycleWeight_erase mu hpos]
              have hs : (mu.sum : ℚ) ≠ 0 := by exact_mod_cast hsumpos.ne'
              field_simp

/-- Exposed cycle-length lists with exactly `ell` parts and lcm divisible
by `m`. -/
def multipleOrderCompositions (n m ell : ℕ) : Finset (List ℕ) :=
  (positiveCompositions n ell).filter fun xs ↦ m ∣ (xs : Multiset ℕ).lcm

/-- The same lists, first presented as the disjoint union of the list
arrangements of integer partitions. -/
def partitionArrangementEvent (n m ell : ℕ) : Finset (List ℕ) :=
  (Finset.univ : Finset (Nat.Partition n)).biUnion fun p ↦
    if p.parts.card = ell ∧ m ∣ p.parts.lcm then
      multisetArrangements p.parts
    else ∅

theorem partitionArrangementEvent_pairwise (n m ell : ℕ) :
    ((↑(Finset.univ : Finset (Nat.Partition n))) : Set (Nat.Partition n)).PairwiseDisjoint fun p ↦
        (if p.parts.card = ell ∧ m ∣ p.parts.lcm then
          multisetArrangements p.parts else ∅) := by
  intro p _ q _ hpq
  change Disjoint
    (if p.parts.card = ell ∧ m ∣ p.parts.lcm then
      multisetArrangements p.parts else ∅)
    (if q.parts.card = ell ∧ m ∣ q.parts.lcm then
      multisetArrangements q.parts else ∅)
  by_cases hp : p.parts.card = ell ∧ m ∣ p.parts.lcm
  · by_cases hq : q.parts.card = ell ∧ m ∣ q.parts.lcm
    · rw [if_pos hp, if_pos hq]
      rw [Finset.disjoint_left]
      intro xs hxp hxq
      apply hpq
      apply Nat.Partition.ext
      exact (mem_multisetArrangements.mp hxp).symm.trans
        (mem_multisetArrangements.mp hxq)
    · rw [if_pos hp, if_neg hq]
      simp
  · rw [if_neg hp]
    simp

theorem partitionArrangementEvent_eq (n m ell : ℕ) :
    partitionArrangementEvent n m ell = multipleOrderCompositions n m ell := by
  ext xs
  rw [partitionArrangementEvent, Finset.mem_biUnion]
  rw [multipleOrderCompositions, Finset.mem_filter,
    mem_positiveCompositions_iff]
  constructor
  · rintro ⟨p, _, hxs⟩
    by_cases hp : p.parts.card = ell ∧ m ∣ p.parts.lcm
    · rw [if_pos hp] at hxs
      have heq := mem_multisetArrangements.mp hxs
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · exact (congrArg Multiset.card heq).trans hp.1
      · exact (congrArg Multiset.sum heq).trans p.parts_sum
      · intro j hj
        exact p.parts_pos (by rw [← heq]; simpa using hj)
      · rw [heq]
        exact hp.2
    · simp [hp] at hxs
  · rintro ⟨⟨hlen, hsum, hpos⟩, hlcm⟩
    let p : Nat.Partition n :=
      { parts := (xs : Multiset ℕ)
        parts_pos := fun hi ↦ hpos _ (by simpa using hi)
        parts_sum := by simpa using hsum }
    refine ⟨p, Finset.mem_univ _, ?_⟩
    have hp : p.parts.card = ell ∧ m ∣ p.parts.lcm := by
      exact ⟨by simpa [p] using hlen, by simpa [p] using hlcm⟩
    rw [if_pos hp, mem_multisetArrangements]

/-- Exact composition expansion of the probability of having `ell` cycles
and order divisible by `m`. -/
theorem completeCycleTypeMass_multiple_eq_compositions (n m ell : ℕ) :
    completeCycleTypeMass n
        (fun mu ↦ mu.card = ell ∧ m ∣ mu.lcm) =
      ∑ xs ∈ multipleOrderCompositions n m ell, decrementWeight n xs := by
  classical
  rw [completeCycleTypeMass]
  calc
    (∑ p : Nat.Partition n,
        if p.parts.card = ell ∧ m ∣ p.parts.lcm then
          completeCycleWeight p.parts else 0) =
        ∑ p : Nat.Partition n,
          ∑ xs ∈ (if p.parts.card = ell ∧ m ∣ p.parts.lcm then
              multisetArrangements p.parts else ∅), decrementWeight n xs := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : p.parts.card = ell ∧ m ∣ p.parts.lcm
      · rw [if_pos hp, if_pos hp]
        simpa only [p.parts_sum] using
          (sum_decrementWeight_multisetArrangements p.parts
            (fun j hj ↦ p.parts_pos hj)).symm
      · rw [if_neg hp, if_neg hp]
        simp
    _ = ∑ xs ∈ partitionArrangementEvent n m ell, decrementWeight n xs := by
      rw [partitionArrangementEvent,
        Finset.sum_biUnion (partitionArrangementEvent_pairwise n m ell)]
    _ = ∑ xs ∈ multipleOrderCompositions n m ell, decrementWeight n xs := by
      rw [partitionArrangementEvent_eq]

/-! ## Maximal prime-power factors -/

/-- The maximal prime-power divisors of `m`, in an arbitrary list order. -/
def maximalPrimePowerFactors (m : ℕ) : List ℕ :=
  m.primeFactors.toList.map fun p ↦ p ^ m.factorization p

@[simp] theorem length_maximalPrimePowerFactors (m : ℕ) :
    (maximalPrimePowerFactors m).length = m.primeFactors.card := by
  simp [maximalPrimePowerFactors]

theorem prod_maximalPrimePowerFactors {m : ℕ} (hm : 0 < m) :
    (maximalPrimePowerFactors m).prod = m := by
  simpa [maximalPrimePowerFactors] using
    (Nat.prod_primeFactors_pow_factorization hm.ne').symm

theorem maximalPrimePowerFactors_pairwise_coprime (m : ℕ) :
    (maximalPrimePowerFactors m).Pairwise Nat.Coprime := by
  rw [maximalPrimePowerFactors, List.pairwise_map]
  apply m.primeFactors.nodup_toList.pairwise_of_forall_ne
  intro p hp q hq hpq
  exact Nat.coprime_pow_primes _ _
    (Nat.prime_of_mem_primeFactors (by simpa using hp))
    (Nat.prime_of_mem_primeFactors (by simpa using hq)) hpq

theorem mem_maximalPrimePowerFactors_iff {m q : ℕ} :
    q ∈ maximalPrimePowerFactors m ↔
      ∃ p ∈ m.primeFactors, p ^ m.factorization p = q := by
  simp [maximalPrimePowerFactors]

theorem maximalPrimePowerFactors_pos {m q : ℕ}
    (hq : q ∈ maximalPrimePowerFactors m) : 0 < q := by
  obtain ⟨p, hp, rfl⟩ := mem_maximalPrimePowerFactors_iff.mp hq
  exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

theorem prime_pow_dvd_positive_multiset_lcm_iff {p a : ℕ} (hp : p.Prime)
    (ha : 0 < a) (mu : Multiset ℕ) (hmu : ∀ x ∈ mu, 0 < x) :
    p ^ a ∣ mu.lcm ↔ ∃ x ∈ mu, p ^ a ∣ x := by
  induction mu using Multiset.induction_on with
  | empty =>
      constructor
      · intro h
        have hone : p ^ a = 1 := Nat.dvd_one.mp (by simpa using h)
        exact ((Nat.one_lt_pow ha.ne' hp.one_lt).ne' hone).elim
      · simp
  | @cons x mu ih =>
      have hx : x ≠ 0 := (hmu x (by simp)).ne'
      have hrest : ∀ y ∈ mu, 0 < y := by
        intro y hy
        exact hmu y (by simp [hy])
      have hlcm : mu.lcm ≠ 0 := by
        rw [Ne, Multiset.lcm_eq_zero_iff]
        intro hz
        exact (hrest 0 hz).ne' rfl
      rw [Multiset.lcm_cons]
      constructor
      · intro hdiv
        have hval := (hp.pow_dvd_iff_le_factorization
          (Nat.lcm_ne_zero hx hlcm)).mp hdiv
        rw [Nat.factorization_lcm hx hlcm] at hval
        change a ≤ max (x.factorization p) (mu.lcm.factorization p) at hval
        rw [le_max_iff] at hval
        rcases hval with hxval | hmval
        · exact ⟨x, by simp,
            (hp.pow_dvd_iff_le_factorization hx).mpr hxval⟩
        · obtain ⟨y, hy, hydiv⟩ := (ih hrest).mp
            ((hp.pow_dvd_iff_le_factorization hlcm).mpr hmval)
          exact ⟨y, by simp [hy], hydiv⟩
      · rintro ⟨y, hy, hydiv⟩
        have hval :
            a ≤ max (x.factorization p) (mu.lcm.factorization p) := by
          rw [le_max_iff]
          rcases (by simpa using hy : y = x ∨ y ∈ mu) with rfl | hy
          · exact Or.inl ((hp.pow_dvd_iff_le_factorization hx).mp hydiv)
          · exact Or.inr ((hp.pow_dvd_iff_le_factorization hlcm).mp
              ((ih hrest).mpr ⟨y, hy, hydiv⟩))
        apply (hp.pow_dvd_iff_le_factorization
          (Nat.lcm_ne_zero hx hlcm)).mpr
        rw [Nat.factorization_lcm hx hlcm]
        exact hval

theorem maximalPrimePowerFactor_dvd {m p : ℕ} (hp : p ∈ m.primeFactors) :
    p ^ m.factorization p ∣ m := by
  apply (Nat.Prime.pow_dvd_iff_le_factorization (n := m)
    (Nat.prime_of_mem_primeFactors hp)
    (Nat.mem_primeFactors.mp hp).2.2).mpr
  exact le_rfl

theorem maximalPrimePowerFactors_dvd_some_of_dvd_lcm
    {m : ℕ} (hm : 0 < m) {mu : Multiset ℕ}
    (hmu : ∀ x ∈ mu, 0 < x) (hmlcm : m ∣ mu.lcm) :
    ∀ q ∈ maximalPrimePowerFactors m, ∃ x ∈ mu, q ∣ x := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := mem_maximalPrimePowerFactors_iff.mp hq
  apply (prime_pow_dvd_positive_multiset_lcm_iff
    (Nat.prime_of_mem_primeFactors hp)
    ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hm.ne'
      (Nat.dvd_of_mem_primeFactors hp)) mu hmu).mp
  exact (maximalPrimePowerFactor_dvd hp).trans hmlcm

/-! ## Assigning factors to exposed positions -/

/-- Group the entries of `factors` according to the exposed-cycle position
chosen by `assignment`.  Empty fibers contribute `1`. -/
def assignedDivisors (factors : List ℕ) (ell : ℕ)
    (assignment : Fin factors.length → Fin ell) : List ℕ :=
  List.ofFn fun i : Fin ell ↦
    ∏ a ∈ (Finset.univ : Finset (Fin factors.length)).filter
      (fun a ↦ assignment a = i), factors.get a

@[simp] theorem length_assignedDivisors (factors : List ℕ) (ell : ℕ)
    (assignment : Fin factors.length → Fin ell) :
    (assignedDivisors factors ell assignment).length = ell := by
  simp [assignedDivisors]

theorem prod_assignedDivisors (factors : List ℕ) (ell : ℕ)
    (assignment : Fin factors.length → Fin ell) :
    (assignedDivisors factors ell assignment).prod = factors.prod := by
  rw [assignedDivisors, List.prod_ofFn]
  rw [Finset.prod_fiberwise (Finset.univ : Finset (Fin factors.length))
    assignment factors.get]
  simp

theorem assignedDivisors_pos {factors : List ℕ} {ell : ℕ}
    {assignment : Fin factors.length → Fin ell}
    (hpos : ∀ q ∈ factors, 0 < q) :
    ∀ q ∈ assignedDivisors factors ell assignment, 0 < q := by
  rw [assignedDivisors, List.forall_mem_ofFn_iff]
  intro i
  exact Finset.prod_pos fun a ha ↦ hpos _ (List.get_mem factors a)

theorem pairwise_get_coprime {factors : List ℕ}
    (hpair : factors.Pairwise Nat.Coprime) {a b : Fin factors.length}
    (hab : a ≠ b) : Nat.Coprime (factors.get a) (factors.get b) := by
  rcases lt_or_gt_of_ne hab with hab | hba
  · exact List.pairwise_iff_get.mp hpair a b hab
  · exact Nat.coprime_comm.mp (List.pairwise_iff_get.mp hpair b a hba)

theorem finset_prod_get_dvd_of_pairwise {factors : List ℕ}
    (hpair : factors.Pairwise Nat.Coprime) {s : Finset (Fin factors.length)}
    {x : ℕ} (hdvd : ∀ a ∈ s, factors.get a ∣ x) :
    ∏ a ∈ s, factors.get a ∣ x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
      · apply Nat.Coprime.prod_right
        intro b hb
        exact pairwise_get_coprime hpair (by
          intro hab
          subst b
          exact ha hb)
      · exact hdvd a (Finset.mem_insert_self a s)
      · exact ih fun b hb ↦ hdvd b (Finset.mem_insert_of_mem hb)

theorem assignedDivisor_dvd_of_factors_dvd
    {factors xs : List ℕ} {ell : ℕ}
    (hpair : factors.Pairwise Nat.Coprime)
    (hlen : xs.length = ell)
    (assignment : Fin factors.length → Fin ell)
    (hdvd : ∀ a : Fin factors.length,
      factors.get a ∣ xs.get (Fin.cast hlen.symm (assignment a))) :
    List.Forall₂ (· ∣ ·) (assignedDivisors factors ell assignment) xs := by
  rw [assignedDivisors]
  rw [List.forall₂_iff_get]
  refine ⟨by simp [hlen], ?_⟩
  intro i hiAssigned hiXs
  rw [List.get_ofFn]
  apply finset_prod_get_dvd_of_pairwise hpair
  intro a ha
  rw [Finset.mem_filter] at ha
  have hassignment : assignment a = ⟨i, by simpa using hiAssigned⟩ := ha.2
  simpa [hassignment] using hdvd a

theorem exists_assignment_for_multiple_composition {n m ell : ℕ}
    (hm : 0 < m) {xs : List ℕ}
    (hxs : xs ∈ multipleOrderCompositions n m ell) :
    ∃ assignment : Fin (maximalPrimePowerFactors m).length → Fin ell,
      List.Forall₂ (· ∣ ·)
        (assignedDivisors (maximalPrimePowerFactors m) ell assignment) xs := by
  rw [multipleOrderCompositions, Finset.mem_filter,
    mem_positiveCompositions_iff] at hxs
  rcases hxs with ⟨⟨hlen, hsum, hpos⟩, hmlcm⟩
  have hloc (a : Fin (maximalPrimePowerFactors m).length) :
      ∃ i : Fin xs.length, (maximalPrimePowerFactors m).get a ∣ xs.get i := by
    obtain ⟨x, hx, hdiv⟩ := maximalPrimePowerFactors_dvd_some_of_dvd_lcm hm
      (mu := (xs : Multiset ℕ))
      (by intro y hy; exact hpos y (by simpa using hy)) hmlcm
      ((maximalPrimePowerFactors m).get a)
      (List.get_mem _ _)
    have hxlist : x ∈ xs := by simpa using hx
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hxlist
    exact ⟨i, hi.symm ▸ hdiv⟩
  choose position hposition using hloc
  let assignment : Fin (maximalPrimePowerFactors m).length → Fin ell :=
    fun a ↦ Fin.cast hlen (position a)
  refine ⟨assignment, assignedDivisor_dvd_of_factors_dvd
    (maximalPrimePowerFactors_pairwise_coprime m) hlen assignment ?_⟩
  intro a
  simpa [assignment] using hposition a

theorem assigned_composition_mass_le_inv {n m ell : ℕ} (hm : 0 < m)
    (assignment : Fin (maximalPrimePowerFactors m).length → Fin ell) :
    (∑ xs ∈ positiveCompositions n ell,
        if List.Forall₂ (· ∣ ·)
          (assignedDivisors (maximalPrimePowerFactors m) ell assignment) xs
        then decrementWeight n xs else 0) ≤ 1 / (m : ℚ) := by
  let qs := assignedDivisors (maximalPrimePowerFactors m) ell assignment
  have hlen : qs.length = ell := length_assignedDivisors _ _ _
  have hqpos : ∀ q ∈ qs, 0 < q :=
    assignedDivisors_pos fun q hq ↦ maximalPrimePowerFactors_pos hq
  calc
    (∑ xs ∈ positiveCompositions n ell,
        if List.Forall₂ (· ∣ ·) qs xs then decrementWeight n xs else 0) =
        constrainedDecrementMass n qs := by
      rw [constrainedDecrementMass_eq_sum, hlen]
    _ ≤ 1 / (qs.prod : ℚ) := constrainedDecrementMass_le_inv_prod hqpos
    _ = 1 / (m : ℚ) := by
      rw [prod_assignedDivisors, prod_maximalPrimePowerFactors hm]

/-- Beker's prime-power assignment estimate in exact rational form. -/
theorem multipleOrderCompositionMass_le {n m ell : ℕ} (hm : 0 < m) :
    (∑ xs ∈ multipleOrderCompositions n m ell, decrementWeight n xs) ≤
      (ell ^ (maximalPrimePowerFactors m).length : ℕ) / (m : ℚ) := by
  let factors := maximalPrimePowerFactors m
  let assignments := Fin factors.length → Fin ell
  let contribution (assignment : assignments) (xs : List ℕ) : ℚ :=
    if List.Forall₂ (· ∣ ·) (assignedDivisors factors ell assignment) xs then
      decrementWeight n xs else 0
  calc
    (∑ xs ∈ multipleOrderCompositions n m ell, decrementWeight n xs) ≤
        ∑ xs ∈ multipleOrderCompositions n m ell,
          ∑ assignment : assignments, contribution assignment xs := by
      apply Finset.sum_le_sum
      intro xs hxs
      obtain ⟨assignment, hassignment⟩ :=
        exists_assignment_for_multiple_composition hm hxs
      have hterm : contribution assignment xs = decrementWeight n xs := by
        simp [contribution, factors, hassignment]
      rw [← hterm]
      have hnonneg (a : assignments) : 0 ≤ contribution a xs := by
        dsimp [contribution]
        split <;> simp [decrementWeight_nonneg]
      exact Finset.single_le_sum
        (s := Finset.univ) (f := fun a : assignments ↦ contribution a xs)
        (fun a _ ↦ hnonneg a)
        (Finset.mem_univ assignment)
    _ ≤ ∑ xs ∈ positiveCompositions n ell,
          ∑ assignment : assignments, contribution assignment xs := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _)
      intro xs hxs hnot
      exact Finset.sum_nonneg fun assignment _ ↦ by
        unfold contribution
        split <;> simp [decrementWeight_nonneg]
    _ = ∑ assignment : assignments, ∑ xs ∈ positiveCompositions n ell,
          contribution assignment xs := by
      rw [Finset.sum_comm]
    _ ≤ ∑ _assignment : assignments, (1 / (m : ℚ)) := by
      apply Finset.sum_le_sum
      intro assignment _
      simpa [contribution, factors] using
        assigned_composition_mass_le_inv (n := n) (ell := ell) hm assignment
    _ = (ell ^ (maximalPrimePowerFactors m).length : ℕ) / (m : ℚ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      rw [Finset.card_univ]
      have hcard : Fintype.card assignments = ell ^ (maximalPrimePowerFactors m).length := by
        simp [assignments, factors]
      rw [hcard]
      push_cast
      ring

/-! ## The permutation-count form of Beker's lemma -/

theorem completeCycleTypeMass_multiple_eq_cycleOrderMultipleProbability
    (n m ell : ℕ) :
    completeCycleTypeMass n (fun mu ↦ mu.card = ell ∧ m ∣ mu.lcm) =
      (cycleOrderMultipleCount n m ell : ℚ) / (n.factorial : ℚ) := by
  rw [completeCycleTypeMass_eq_cycleTypeEventProbability]
  have hcount :
      cycleTypeEventCount n
          (fun mu ↦ (completeCycleType n mu).card = ell ∧
            m ∣ (completeCycleType n mu).lcm) =
        cycleOrderMultipleCount n m ell := by
    unfold cycleTypeEventCount cycleOrderMultipleCount
    apply congrArg Finset.card
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have htype : completeCycleType n σ.cycleType = fullCycleType σ := by
      simp [completeCycleType, fullCycleType, fixedPointCount_eq]
    rw [htype, lcm_fullCycleType]
    simp [totalCycleCount, and_comm]
  rw [hcount]

/-- Beker's Lemma 2.5: among permutations with exactly `ell` cycles, the
probability that the order is divisible by `m` is at most
`ell ^ ω(m) / m`. -/
theorem cycleOrderMultipleProbability_le {n m ell : ℕ} (hm : 0 < m) :
    (cycleOrderMultipleCount n m ell : ℚ) / (n.factorial : ℚ) ≤
      (ell : ℚ) ^ distinctPrimeFactorCount m / (m : ℚ) := by
  rw [← completeCycleTypeMass_multiple_eq_cycleOrderMultipleProbability]
  rw [completeCycleTypeMass_multiple_eq_compositions]
  simpa [distinctPrimeFactorCount, length_maximalPrimePowerFactors,
    Nat.cast_pow] using (multipleOrderCompositionMass_le (n := n) (ell := ell) hm)

/-- Exact order is a subevent of the divisible-order event. -/
theorem cycleOrderProbability_le {n m ell : ℕ} (hm : 0 < m) :
    (cycleOrderCount n m ell : ℚ) / (n.factorial : ℚ) ≤
      (ell : ℚ) ^ distinctPrimeFactorCount m / (m : ℚ) := by
  calc
    (cycleOrderCount n m ell : ℚ) / (n.factorial : ℚ) ≤
        (cycleOrderMultipleCount n m ell : ℚ) / (n.factorial : ℚ) := by
      apply div_le_div_of_nonneg_right
      · exact_mod_cast cycleOrderCount_le_cycleOrderMultipleCount n m ell
      · positivity
    _ ≤ (ell : ℚ) ^ distinctPrimeFactorCount m / (m : ℚ) :=
      cycleOrderMultipleProbability_le hm

end

/-! ### Upstream module `ErdosProblems/Erdos1161/RestrictedCycles.lean` -/

/-!
# Restricted-cycle estimates for Erdős Problem 1161

This file proves the exact finite estimate used in the Ford--Beker
anticoncentration argument.  If all cycle lengths belong to a finite set
`I` and a permutation of `Fin n` has exactly `ell` cycles, then its normalized
count is at most

`(sum i in I, 1 / i)^(ell - 1) / (n * (ell - 1)!)`.

The proof is the cycle-index proof: a complete cycle type is a multiset;
the multinomial theorem evaluates the unrestricted weight of all multisets
of a fixed cardinality, while deleting one marked cycle and using that the
sum of the cycle lengths is `n` gives the factor `1 / n`.
-/

noncomputable section

/-! ## Multiset cycle weights -/

/-- The product of the factorials of the multiplicities in a multiset. -/
def multiplicityFactorial (rho : Multiset ℕ) : ℕ :=
  ∏ i ∈ rho.toFinset, (rho.count i).factorial

/-- The normalized cycle-index weight of a complete cycle type.  This
multinomial presentation is particularly convenient for summing over all
multisets with a fixed number of cycles. -/
def multisetCycleWeight (rho : Multiset ℕ) : ℝ :=
  (rho.countPerms : ℝ) / (rho.card.factorial : ℝ) *
    (rho.map fun i : ℕ ↦ (i : ℝ)⁻¹).prod

theorem multiplicityFactorial_mul_countPerms (rho : Multiset ℕ) :
    multiplicityFactorial rho * rho.countPerms = rho.card.factorial := by
  classical
  have hsupp : rho.toFinsupp.support = rho.toFinset := by
    ext i
    simp
  rw [multiplicityFactorial, Multiset.countPerms,
    Finsupp.multinomial_eq, hsupp]
  change (∏ i ∈ rho.toFinset, (rho.count i).factorial) *
    Nat.multinomial rho.toFinset (fun i ↦ rho.count i) = rho.card.factorial
  simpa [Multiset.sum_count_eq_card] using
    (Nat.multinomial_spec rho.toFinset (fun i ↦ rho.count i))

theorem multiplicityFactorial_cons (i : ℕ) (rho : Multiset ℕ) :
    multiplicityFactorial (i ::ₘ rho) =
      (rho.count i + 1) * multiplicityFactorial rho := by
  classical
  unfold multiplicityFactorial
  rw [Multiset.toFinset_cons]
  by_cases hi : i ∈ rho
  · have his : i ∈ rho.toFinset := Multiset.mem_toFinset.mpr hi
    rw [Finset.insert_eq_of_mem his]
    calc
      (∏ j ∈ rho.toFinset, ((i ::ₘ rho).count j).factorial) =
          ((i ::ₘ rho).count i).factorial *
            ∏ j ∈ rho.toFinset.erase i,
              ((i ::ₘ rho).count j).factorial :=
        (Finset.mul_prod_erase rho.toFinset
          (fun j ↦ ((i ::ₘ rho).count j).factorial) his).symm
      _ = (rho.count i + 1) * (rho.count i).factorial *
            ∏ j ∈ rho.toFinset.erase i, (rho.count j).factorial := by
        have hprod :
            (∏ j ∈ rho.toFinset.erase i,
                ((i ::ₘ rho).count j).factorial) =
              ∏ j ∈ rho.toFinset.erase i, (rho.count j).factorial := by
          apply Finset.prod_congr rfl
          intro j hj
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [hji]
        rw [hprod]
        simp [Nat.factorial_succ]
      _ = (rho.count i + 1) *
            ((rho.count i).factorial *
              ∏ j ∈ rho.toFinset.erase i, (rho.count j).factorial) := by
        ring
      _ = (rho.count i + 1) *
            ∏ j ∈ rho.toFinset, (rho.count j).factorial := by
        rw [Finset.mul_prod_erase rho.toFinset
          (fun j ↦ (rho.count j).factorial) his]
  · have his : i ∉ rho.toFinset := by simpa
    rw [Finset.prod_insert his]
    have hprod :
        (∏ j ∈ rho.toFinset, ((i ::ₘ rho).count j).factorial) =
          ∏ j ∈ rho.toFinset, (rho.count j).factorial := by
      apply Finset.prod_congr rfl
      intro j hj
      have hji : j ≠ i := by
        intro h
        subst j
        exact his hj
      simp [hji]
    rw [hprod]
    simp [Multiset.count_eq_zero.mpr hi]

theorem multiplicityFactorial_pos (rho : Multiset ℕ) :
    0 < multiplicityFactorial rho := by
  unfold multiplicityFactorial
  positivity

theorem multisetCycleWeight_eq_inv_denominator
    (rho : Multiset ℕ) (hrho : ∀ i ∈ rho, 0 < i) :
    multisetCycleWeight rho =
      1 / ((multiplicityFactorial rho : ℝ) *
        (rho.map fun i : ℕ ↦ (i : ℝ)).prod) := by
  have hfac := multiplicityFactorial_mul_countPerms rho
  have hmf : (multiplicityFactorial rho : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (multiplicityFactorial_pos rho))
  have hcard : (rho.card.factorial : ℝ) ≠ 0 := by positivity
  have hprod : (rho.map fun i : ℕ ↦ (i : ℝ)).prod ≠ 0 := by
    apply Multiset.prod_ne_zero
    rintro hzero
    rw [Multiset.mem_map] at hzero
    obtain ⟨i, hi, hcast⟩ := hzero
    have hi0 : (i : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (hrho i hi))
    exact hi0 hcast
  have hinvprod :
      (rho.map fun i : ℕ ↦ (i : ℝ)⁻¹).prod =
        ((rho.map fun i : ℕ ↦ (i : ℝ)).prod)⁻¹ := by
    exact Multiset.prod_map_inv
  have hfacR :
      (multiplicityFactorial rho : ℝ) * (rho.countPerms : ℝ) =
        (rho.card.factorial : ℝ) := by
    exact_mod_cast hfac
  rw [multisetCycleWeight, hinvprod]
  field_simp
  nlinarith [hfacR]

theorem multisetCycleWeight_nonneg (rho : Multiset ℕ) :
    0 ≤ multisetCycleWeight rho := by
  unfold multisetCycleWeight
  apply mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  apply Multiset.prod_nonneg
  intro x hx
  rw [Multiset.mem_map] at hx
  obtain ⟨i, hi, hxi⟩ := hx
  subst x
  exact inv_nonneg.mpr (Nat.cast_nonneg i)

theorem multisetCycleWeight_erase {rho : Multiset ℕ} {i : ℕ}
    (hi : i ∈ rho) (hrho : ∀ j ∈ rho, 0 < j) :
    multisetCycleWeight (rho.erase i) =
      (i : ℝ) * (rho.count i : ℝ) * multisetCycleWeight rho := by
  have hsub : ∀ j ∈ rho.erase i, 0 < j := by
    intro j hj
    exact hrho j (Multiset.mem_of_le (Multiset.erase_le i rho) hj)
  rw [multisetCycleWeight_eq_inv_denominator _ hsub,
    multisetCycleWeight_eq_inv_denominator _ hrho]
  have hcons : i ::ₘ rho.erase i = rho := Multiset.cons_erase hi
  have hcount : (rho.erase i).count i + 1 = rho.count i := by
    rw [← hcons]
    simp
  have hmf : multiplicityFactorial rho =
      rho.count i * multiplicityFactorial (rho.erase i) := by
    calc
      multiplicityFactorial rho =
          multiplicityFactorial (i ::ₘ rho.erase i) := by rw [hcons]
      _ = ((rho.erase i).count i + 1) *
          multiplicityFactorial (rho.erase i) :=
        multiplicityFactorial_cons i (rho.erase i)
      _ = rho.count i * multiplicityFactorial (rho.erase i) := by rw [hcount]
  have hprod : (rho.map fun j : ℕ ↦ (j : ℝ)).prod =
      (i : ℝ) *
        ((rho.erase i).map fun j : ℕ ↦ (j : ℝ)).prod := by
    rw [← hcons]
    simp
  have hiR : (i : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (hrho i hi))
  have hcountR : (rho.count i : ℝ) ≠ 0 := by
    exact_mod_cast (Multiset.count_pos.mpr hi).ne'
  have hmfR : (multiplicityFactorial (rho.erase i) : ℝ) ≠ 0 := by
    exact_mod_cast (multiplicityFactorial_pos (rho.erase i)).ne'
  have hprodR :
      ((rho.erase i).map fun j : ℕ ↦ (j : ℝ)).prod ≠ 0 := by
    apply Multiset.prod_ne_zero
    rintro hzero
    rw [Multiset.mem_map] at hzero
    obtain ⟨j, hj, hcast⟩ := hzero
    have hjR : (j : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (hsub j hj))
    exact hjR hcast
  rw [hmf, hprod]
  push_cast
  field_simp

theorem sum_erase_multisetCycleWeight {rho : Multiset ℕ}
    (hrho : ∀ i ∈ rho, 0 < i) :
    ∑ i ∈ rho.toFinset, multisetCycleWeight (rho.erase i) =
      (rho.sum : ℝ) * multisetCycleWeight rho := by
  calc
    ∑ i ∈ rho.toFinset, multisetCycleWeight (rho.erase i) =
        ∑ i ∈ rho.toFinset,
          ((i : ℝ) * (rho.count i : ℝ)) *
            multisetCycleWeight rho := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [multisetCycleWeight_erase (Multiset.mem_toFinset.mp hi) hrho]
    _ = (∑ i ∈ rho.toFinset,
          (i : ℝ) * (rho.count i : ℝ)) *
            multisetCycleWeight rho := by
      rw [Finset.sum_mul]
    _ = (rho.sum : ℝ) * multisetCycleWeight rho := by
      congr 1
      norm_cast
      simpa [nsmul_eq_mul, mul_comm] using (Finset.sum_multiset_count rho).symm

/-! ## The unrestricted multinomial sum -/

theorem sum_multisetCycleWeight_sym (I : Finset ℕ) (k : ℕ) :
    ∑ rho ∈ I.sym k, multisetCycleWeight rho =
      (∑ i ∈ I, (i : ℝ)⁻¹) ^ k / (k.factorial : ℝ) := by
  have hpow := Finset.sum_pow (s := I) (fun i ↦ (i : ℝ)⁻¹) k
  calc
    ∑ rho ∈ I.sym k, multisetCycleWeight rho =
        ∑ rho ∈ I.sym k,
          ((rho.val.countPerms : ℝ) *
            (rho.val.map fun i : ℕ ↦ (i : ℝ)⁻¹).prod) /
              (k.factorial : ℝ) := by
      apply Finset.sum_congr rfl
      intro rho hrho
      change (rho.1.countPerms : ℝ) / (rho.1.card.factorial : ℝ) *
          (rho.1.map fun i : ℕ ↦ (i : ℝ)⁻¹).prod =
        ((rho.1.countPerms : ℝ) *
          (rho.1.map fun i : ℕ ↦ (i : ℝ)⁻¹).prod) /
            (k.factorial : ℝ)
      rw [rho.2]
      ring
    _ = (∑ rho ∈ I.sym k,
          (rho.val.countPerms : ℝ) *
            (rho.val.map fun i : ℕ ↦ (i : ℝ)⁻¹).prod) /
              (k.factorial : ℝ) := by
      rw [Finset.sum_div]
    _ = (∑ i ∈ I, (i : ℝ)⁻¹) ^ k / (k.factorial : ℝ) := by
      exact congrArg (fun x : ℝ ↦ x / (k.factorial : ℝ)) hpow.symm

/-! ## Fixing the total size -/

/-- Complete cycle types with `ell` cycles, all lengths in `I`, and total
size `n`. -/
def restrictedMultisetCycleTypes (I : Finset ℕ) (n ell : ℕ) :
    Finset (Sym ℕ ell) :=
  (I.sym ell).filter fun rho ↦ rho.val.sum = n

@[simp]
theorem mem_restrictedMultisetCycleTypes {I : Finset ℕ} {n ell : ℕ}
    {rho : Sym ℕ ell} :
    rho ∈ restrictedMultisetCycleTypes I n ell ↔
      (∀ i ∈ rho.val, i ∈ I) ∧ rho.val.sum = n := by
  rw [restrictedMultisetCycleTypes, Finset.mem_filter]
  constructor
  · rintro ⟨hmem, hsum⟩
    exact ⟨Finset.mem_sym_iff.mp hmem, hsum⟩
  · rintro ⟨hmem, hsum⟩
    exact ⟨Finset.mem_sym_iff.mpr hmem, hsum⟩

/-- A cycle type together with a cycle length occurring in it. -/
def markedRestrictedMultisetCycleTypes (I : Finset ℕ) (n ell : ℕ) :
    Finset (Σ _rho : Sym ℕ ell, ℕ) :=
  (restrictedMultisetCycleTypes I n ell).sigma fun rho ↦ rho.val.toFinset

@[simp]
theorem mem_markedRestrictedMultisetCycleTypes
    {I : Finset ℕ} {n ell : ℕ} {p : Σ _rho : Sym ℕ ell, ℕ} :
    p ∈ markedRestrictedMultisetCycleTypes I n ell ↔
      p.1 ∈ restrictedMultisetCycleTypes I n ell ∧ p.2 ∈ p.1.val := by
  simp [markedRestrictedMultisetCycleTypes]

/-- The fixed-total-size form of the multinomial cycle-index estimate. -/
theorem sum_restrictedMultisetCycleWeight_le
    (I : Finset ℕ) {n ell : ℕ} (hn : 0 < n) (_hell : 0 < ell)
    (hI : ∀ i ∈ I, 0 < i) :
    ∑ rho ∈ restrictedMultisetCycleTypes I n ell,
        multisetCycleWeight rho.val ≤
      (∑ i ∈ I, (i : ℝ)⁻¹) ^ (ell - 1) /
        ((n : ℝ) * ((ell - 1).factorial : ℝ)) := by
  let D := restrictedMultisetCycleTypes I n ell
  let S := markedRestrictedMultisetCycleTypes I n ell
  let eraseMarked : ↑S → Sym ℕ (ell - 1) := fun p ↦
    ⟨p.val.1.val.erase p.val.2, by
      have hp := mem_markedRestrictedMultisetCycleTypes.mp p.property
      rw [Multiset.card_erase_of_mem hp.2, p.val.1.property]
      simp [Nat.pred_eq_sub_one]⟩
  have herase_mem (p : ↑S) : eraseMarked p ∈ I.sym (ell - 1) := by
    apply Finset.mem_sym_iff.mpr
    intro a ha
    have hp := mem_markedRestrictedMultisetCycleTypes.mp p.property
    have hpD := mem_restrictedMultisetCycleTypes.mp hp.1
    apply hpD.1 a
    exact Multiset.mem_of_le (Multiset.erase_le p.val.2 p.val.1.val) ha
  have herase_inj : Function.Injective eraseMarked := by
    rintro ⟨⟨rho, i⟩, hri⟩ ⟨⟨tau, j⟩, htj⟩ heq
    have hri' := mem_markedRestrictedMultisetCycleTypes.mp hri
    have htj' := mem_markedRestrictedMultisetCycleTypes.mp htj
    have hrD := mem_restrictedMultisetCycleTypes.mp hri'.1
    have htD := mem_restrictedMultisetCycleTypes.mp htj'.1
    have herase : rho.val.erase i = tau.val.erase j := by
      simpa [eraseMarked] using congrArg Subtype.val heq
    have hsumr : i + (rho.1.erase i).sum = n := by
      calc
        i + (rho.1.erase i).sum = rho.1.sum := Multiset.sum_erase hri'.2
        _ = n := hrD.2
    have hsumt : j + (tau.1.erase j).sum = n := by
      calc
        j + (tau.1.erase j).sum = tau.1.sum := Multiset.sum_erase htj'.2
        _ = n := htD.2
    have heraseSum : (rho.1.erase i).sum = (tau.1.erase j).sum :=
      congrArg Multiset.sum herase
    have hij : i = j := by
      omega
    have hrhotau : rho.val = tau.val := by
      calc
        rho.1 = i ::ₘ rho.1.erase i := (Multiset.cons_erase hri'.2).symm
        _ = i ::ₘ tau.1.erase j := congrArg (fun u ↦ i ::ₘ u) herase
        _ = j ::ₘ tau.1.erase j := by rw [hij]
        _ = tau.1 := Multiset.cons_erase htj'.2
    have hrt : rho = tau := Subtype.ext hrhotau
    subst tau
    subst j
    rfl
  have hmarked_le :
      ∑ p ∈ S,
          multisetCycleWeight (p.1.val.erase p.2) ≤
        ∑ nu ∈ I.sym (ell - 1), multisetCycleWeight nu.val := by
    calc
      ∑ p ∈ S, multisetCycleWeight (p.1.val.erase p.2) =
          ∑ p ∈ S.attach, multisetCycleWeight (eraseMarked p).val := by
        simpa [eraseMarked] using
          (Finset.sum_attach S
            (fun p ↦ multisetCycleWeight (p.1.val.erase p.2))).symm
      _ = ∑ nu ∈ Finset.image eraseMarked S.attach,
          multisetCycleWeight nu.val := by
        symm
        apply Finset.sum_image
        intro p hp q hq hpq
        exact herase_inj hpq
      _ ≤ ∑ nu ∈ I.sym (ell - 1), multisetCycleWeight nu.val := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro nu hnu
          rw [Finset.mem_image] at hnu
          obtain ⟨p, hp, rfl⟩ := hnu
          exact herase_mem p
        · intro nu hnuI hnuImage
          exact multisetCycleWeight_nonneg nu.val
  have hmarked_eq :
      (n : ℝ) *
          (∑ rho ∈ D, multisetCycleWeight rho.val) =
        ∑ p ∈ S, multisetCycleWeight (p.1.val.erase p.2) := by
    rw [Finset.mul_sum]
    change (∑ rho ∈ D, (n : ℝ) * multisetCycleWeight rho.val) =
      ∑ p ∈ S, multisetCycleWeight (p.1.val.erase p.2)
    change (∑ rho ∈ D, (n : ℝ) * multisetCycleWeight rho.1) =
      ∑ p ∈ markedRestrictedMultisetCycleTypes I n ell,
        multisetCycleWeight (p.1.1.erase p.2)
    rw [markedRestrictedMultisetCycleTypes, Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro rho hrho
    have hrD : rho ∈ restrictedMultisetCycleTypes I n ell := by
      simpa [D] using hrho
    have hr := mem_restrictedMultisetCycleTypes.mp hrD
    have hrpos : ∀ i ∈ rho.val, 0 < i := by
      intro i hi
      exact hI i (hr.1 i hi)
    rw [sum_erase_multisetCycleWeight hrpos, hr.2]
  have hmul :
      (n : ℝ) *
          (∑ rho ∈ restrictedMultisetCycleTypes I n ell,
            multisetCycleWeight rho.val) ≤
        (∑ i ∈ I, (i : ℝ)⁻¹) ^ (ell - 1) /
          ((ell - 1).factorial : ℝ) := by
    calc
      (n : ℝ) *
          (∑ rho ∈ restrictedMultisetCycleTypes I n ell,
            multisetCycleWeight rho.val) =
          ∑ p ∈ S, multisetCycleWeight (p.1.val.erase p.2) := by
        simpa [D] using hmarked_eq
      _ ≤ ∑ nu ∈ I.sym (ell - 1), multisetCycleWeight nu.val := hmarked_le
      _ = (∑ i ∈ I, (i : ℝ)⁻¹) ^ (ell - 1) /
          ((ell - 1).factorial : ℝ) :=
        sum_multisetCycleWeight_sym I (ell - 1)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  calc
    ∑ rho ∈ restrictedMultisetCycleTypes I n ell,
        multisetCycleWeight rho.val ≤
        ((∑ i ∈ I, (i : ℝ)⁻¹) ^ (ell - 1) /
          ((ell - 1).factorial : ℝ)) / (n : ℝ) := by
      apply (le_div_iff₀ hnR).2
      nlinarith [hmul]
    _ = (∑ i ∈ I, (i : ℝ)⁻¹) ^ (ell - 1) /
        ((n : ℝ) * ((ell - 1).factorial : ℝ)) := by
      field_simp

/-! ## Comparison with Mathlib's nontrivial cycle types -/

theorem completeCycleType_cycleType {n : ℕ} (sigma : Equiv.Perm (Fin n)) :
    completeCycleType n sigma.cycleType = fullCycleType sigma := by
  rw [completeCycleType, fullCycleType, fixedPointCount_eq]

theorem sum_completeCycleType_of_mem {n : ℕ} {mu : Multiset ℕ}
    (hmu : mu ∈ cycleTypes n) : (completeCycleType n mu).sum = n := by
  rw [completeCycleType, Multiset.sum_add, Multiset.sum_replicate]
  simp only [nsmul_eq_mul, Nat.cast_id, mul_one]
  exact Nat.add_sub_of_le (mem_cycleTypes.mp hmu).1

theorem multiplicityFactorial_add_replicate_one
    (mu : Multiset ℕ) (hone : 1 ∉ mu) (f : ℕ) :
    multiplicityFactorial (mu + Multiset.replicate f 1) =
      f.factorial * multiplicityFactorial mu := by
  induction f with
  | zero => simp [multiplicityFactorial]
  | succ f ih =>
      rw [Multiset.replicate_succ, Multiset.add_comm mu,
        Multiset.cons_add]
      rw [multiplicityFactorial_cons]
      have hadd : Multiset.replicate f 1 + mu =
          mu + Multiset.replicate f 1 := Multiset.add_comm _ _
      rw [hadd, ih]
      have hcount : (mu + Multiset.replicate f 1).count 1 = f := by
        simp [Multiset.count_eq_zero.mpr hone]
      rw [hcount, Nat.factorial_succ]
      ring

theorem multisetCycleWeight_completeCycleType_eq_cycleWeightReal
    {n : ℕ} {mu : Multiset ℕ} (hmu : mu ∈ cycleTypes n) :
    multisetCycleWeight (completeCycleType n mu) = cycleWeightReal n mu := by
  have hvalid := mem_cycleTypes.mp hmu
  have hone : 1 ∉ mu := by
    intro hone
    have := hvalid.2 1 hone
    omega
  have hpos : ∀ i ∈ completeCycleType n mu, 0 < i := by
    intro i hi
    rw [completeCycleType, Multiset.mem_add] at hi
    rcases hi with hi | hi
    · exact Nat.zero_lt_two.trans_le (hvalid.2 i hi)
    · rw [Multiset.mem_replicate] at hi
      omega
  rw [multisetCycleWeight_eq_inv_denominator _ hpos,
    cycleWeightReal, cycleDenominator, completeCycleType]
  rw [multiplicityFactorial_add_replicate_one mu hone]
  have hprod :
      ((mu + Multiset.replicate (n - mu.sum) 1).map
        fun i : ℕ ↦ (i : ℝ)).prod = (mu.prod : ℝ) := by
    simp
  rw [hprod]
  rw [multiplicityFactorial]
  push_cast
  ring

theorem completeCycleType_injective_on_cycleTypes {n : ℕ}
    {mu nu : Multiset ℕ} (hmu : mu ∈ cycleTypes n)
    (hnu : nu ∈ cycleTypes n)
    (heq : completeCycleType n mu = completeCycleType n nu) : mu = nu := by
  have hmuValid := mem_cycleTypes.mp hmu
  have hnuValid := mem_cycleTypes.mp hnu
  ext a
  by_cases ha : a = 1
  · subst a
    have hmuOne : mu.count 1 = 0 := by
      apply Multiset.count_eq_zero.mpr
      intro hone
      have := hmuValid.2 1 hone
      omega
    have hnuOne : nu.count 1 = 0 := by
      apply Multiset.count_eq_zero.mpr
      intro hone
      have := hnuValid.2 1 hone
      omega
    rw [hmuOne, hnuOne]
  · have hcount := congrArg (Multiset.count a) heq
    simpa [completeCycleType, Multiset.count_replicate, ha, Ne.symm ha] using hcount

/-! ## The permutation event -/

/-- Predicate on Mathlib's nontrivial cycle type corresponding to exactly
`ell` total cycles, all lengths in `I`. -/
def IsRestrictedCycleType (n ell : ℕ) (I : Finset ℕ)
    (mu : Multiset ℕ) : Prop :=
  (completeCycleType n mu).card = ell ∧
    ∀ i ∈ completeCycleType n mu, i ∈ I

instance instDecidablePredIsRestrictedCycleType (n ell : ℕ) (I : Finset ℕ) :
    DecidablePred (IsRestrictedCycleType n ell I) := by
  intro mu
  unfold IsRestrictedCycleType
  infer_instance

theorem cycleTypeEventCount_isRestrictedCycleType_eq
    (n ell : ℕ) (I : Finset ℕ) :
    cycleTypeEventCount n (IsRestrictedCycleType n ell I) =
      restrictedCycleCount n ell I := by
  classical
  unfold cycleTypeEventCount restrictedCycleCount
  apply congrArg Finset.card
  ext sigma
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  unfold IsRestrictedCycleType
  rw [completeCycleType_cycleType]

/-! The factor `1 / n` requires `n > 0`; the excluded boundary cases are
recorded explicitly here. -/

/-- Exact Ford--Beker restricted-cycle estimate, normalized by `n!`. -/
theorem restrictedCycleCount_normalized_le
    (I : Finset ℕ) {n ell : ℕ} (hn : 0 < n) (hell : 0 < ell)
    (hI : ∀ i ∈ I, 0 < i) :
    (restrictedCycleCount n ell I : ℝ) / (n.factorial : ℝ) ≤
      (∑ i ∈ I, (i : ℝ)⁻¹) ^ (ell - 1) /
        ((n : ℝ) * ((ell - 1).factorial : ℝ)) := by
  classical
  let A := IsRestrictedCycleType n ell I
  let E := cycleTypeEventTypes n A
  let embedFull : ↑E → Sym ℕ ell := fun p ↦
    ⟨completeCycleType n p.val, by
      have hpE : p.val ∈ cycleTypeEventTypes n A := by
        simp [E]
      have hp := mem_cycleTypeEventTypes.mp hpE
      have hpA : IsRestrictedCycleType n ell I p.val := by
        simpa [A] using hp.2
      exact hpA.1⟩
  have hembed_mem (p : ↑E) :
      embedFull p ∈ restrictedMultisetCycleTypes I n ell := by
    rw [mem_restrictedMultisetCycleTypes]
    have hpE : p.val ∈ cycleTypeEventTypes n A := by
      simp [E]
    have hp := mem_cycleTypeEventTypes.mp hpE
    have hpA : IsRestrictedCycleType n ell I p.val := by
      simpa [A] using hp.2
    exact ⟨hpA.2, sum_completeCycleType_of_mem hp.1⟩
  have hembed_inj : Function.Injective embedFull := by
    intro p q heq
    apply Subtype.ext
    apply completeCycleType_injective_on_cycleTypes
    · have hpE : p.val ∈ cycleTypeEventTypes n A := by
        simp [E]
      exact (mem_cycleTypeEventTypes (A := A)).mp hpE |>.1
    · have hqE : q.val ∈ cycleTypeEventTypes n A := by
        simp [E]
      exact (mem_cycleTypeEventTypes (A := A)).mp hqE |>.1
    · simpa [embedFull] using congrArg Subtype.val heq
  have hprob :
      (restrictedCycleCount n ell I : ℝ) / (n.factorial : ℝ) =
        ∑ mu ∈ E, cycleWeightReal n mu := by
    rw [← cycleTypeEventCount_isRestrictedCycleType_eq n ell I]
    exact cycleTypeEventRealProbability_eq_sum_cycleWeightReal n A
  rw [hprob]
  calc
    ∑ mu ∈ E, cycleWeightReal n mu =
        ∑ p ∈ E.attach, cycleWeightReal n p.val := by
      exact (Finset.sum_attach E (fun mu ↦ cycleWeightReal n mu)).symm
    _ = ∑ p ∈ E.attach, multisetCycleWeight (embedFull p).1 := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [multisetCycleWeight_completeCycleType_eq_cycleWeightReal]
      have hpE : p.val ∈ cycleTypeEventTypes n A := by
        simp [E]
      exact (mem_cycleTypeEventTypes (A := A)).mp hpE |>.1
    _ = ∑ rho ∈ Finset.image embedFull E.attach,
        multisetCycleWeight rho.val := by
      symm
      apply Finset.sum_image
      intro p hp q hq hpq
      exact hembed_inj hpq
    _ ≤ ∑ rho ∈ restrictedMultisetCycleTypes I n ell,
        multisetCycleWeight rho.val := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro rho hrho
        rw [Finset.mem_image] at hrho
        obtain ⟨p, hp, rfl⟩ := hrho
        exact hembed_mem p
      · intro rho hrho hnot
        exact multisetCycleWeight_nonneg rho.val
    _ ≤ (∑ i ∈ I, (i : ℝ)⁻¹) ^ (ell - 1) /
        ((n : ℝ) * ((ell - 1).factorial : ℝ)) :=
      sum_restrictedMultisetCycleWeight_le I hn hell hI

/-! ## Orders dividing a fixed integer -/

/-- Specialization to permutations whose order divides `m`. -/
theorem cycleOrderDividesCount_normalized_le
    {n m ell : ℕ} (hn : 0 < n) (hm : m ≠ 0) (hell : 0 < ell) :
    (cycleOrderDividesCount n m ell : ℝ) / (n.factorial : ℝ) ≤
      divisorReciprocalSum m ^ (ell - 1) /
        ((n : ℝ) * ((ell - 1).factorial : ℝ)) := by
  rw [← restrictedCycleCount_divisors_eq_cycleOrderDividesCount hm]
  exact restrictedCycleCount_normalized_le m.divisors hn hell
    (fun i hi ↦ Nat.pos_of_mem_divisors hi)

/-- The same bound with the divisor harmonic sum written as `sigma(m)/m`. -/
theorem cycleOrderDividesCount_normalized_le_sigma
    {n m ell : ℕ} (hn : 0 < n) (hm : m ≠ 0) (hell : 0 < ell) :
    (cycleOrderDividesCount n m ell : ℝ) / (n.factorial : ℝ) ≤
      ((ArithmeticFunction.sigma 1 m : ℝ) / (m : ℝ)) ^ (ell - 1) /
        ((n : ℝ) * ((ell - 1).factorial : ℝ)) := by
  rw [← divisorReciprocalSum_eq_divisorSum_div m hm]
  exact cycleOrderDividesCount_normalized_le hn hm hell

end

/-! ### Upstream module `ErdosProblems/Erdos1161/SigmaBound.lean` -/

/-!
# A divisor-sum bound uniform on a logarithmic-power box

`DivisorBounds` proves the Euler-product estimate
`sigma₁(m) / m ≪ log log m`. Here we put it into the uniform form needed
for the large-order range in Erdős Problem 1161: the argument `m` may vary up
to `n ^ (C * log₂ n)`, where `C` is fixed.
-/

/-! ### Upstream module `ErdosProblems/Erdos1161/LargeOrders.lean` -/

section
/-!
# Large-order anticoncentration for Erdős Problem 1161

This file proves the uniform estimate which is the first step in Beker's
structural argument.  The proof partitions an order fiber into three ranges
according to the total number of cycles.  The cutoffs are
`(log log n)^2` and a fixed multiple of `log n`; the three ranges are
controlled respectively by the prime-power, restricted-cycle, and
unrestricted-cycle estimates from `CycleBounds`.
-/

open _root_.Filter _root_.Finset _root_.Real
noncomputable section

/-! ## Exact finite cycle-count decomposition -/

/-- The part of the order-`m` fiber consisting of permutations with exactly
`ell` cycles, fixed points included. -/
def orderExactCycleCount (n m ell : ℕ) : ℕ :=
  ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ ↦
    orderOf σ = m ∧ totalCycleCount σ = ell).card

/-- Its normalization by `n!`. -/
def orderExactCycleProbability (n m ell : ℕ) : ℝ :=
  (orderExactCycleCount n m ell : ℝ) / (n.factorial : ℝ)

@[simp] theorem orderExactCycleCount_zero_cycles_of_pos
    {n m : ℕ} (hn : 0 < n) : orderExactCycleCount n m 0 = 0 := by
  classical
  rw [orderExactCycleCount, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro σ _ hσ
  have hcard : 0 < (fullCycleType σ).card := by
    by_contra h
    have hempty : fullCycleType σ = 0 := Multiset.card_eq_zero.mp (by omega)
    have hsum := sum_fullCycleType σ
    rw [hempty] at hsum
    simp at hsum
    omega
  exact hcard.ne' hσ.2

theorem sum_orderExactCycleCount (n m : ℕ) :
    ∑ ell ∈ Finset.range (n + 1), orderExactCycleCount n m ell = orderCount n m := by
  classical
  rw [orderCount_eq_card_filter]
  let S : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun σ ↦ orderOf σ = m
  calc
    ∑ ell ∈ Finset.range (n + 1), orderExactCycleCount n m ell =
        ∑ ell ∈ Finset.range (n + 1),
          ((S.filter fun σ ↦ totalCycleCount σ = ell).card) := by
            apply Finset.sum_congr rfl
            intro ell _
            apply congrArg Finset.card
            ext σ
            simp [S]
    _ = S.card := by
      have h := Finset.sum_card_fiberwise_eq_card_filter S
        (Finset.range (n + 1)) totalCycleCount
      rw [h]
      congr 1
      ext σ
      simp only [Finset.mem_filter, Finset.mem_range, S]
      constructor
      · rintro ⟨hσ, -⟩
        exact hσ
      · intro hσ
        exact ⟨hσ, Nat.lt_succ_of_le (totalCycleCount_le σ)⟩
    _ = ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun σ ↦ orderOf σ = m)).card := rfl

theorem sum_orderExactCycleProbability (n m : ℕ) :
    ∑ ell ∈ Finset.range (n + 1), orderExactCycleProbability n m ell =
      orderProbability n m := by
  simp_rw [orderExactCycleProbability, orderProbability]
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_orderExactCycleCount]

theorem orderExactCycleCount_eq_zero_of_pow_lt
    {n m ell : ℕ} (h : n ^ ell < m) :
    orderExactCycleCount n m ell = 0 := by
  simpa [orderExactCycleCount, cycleOrderCount] using
    (cycleOrderCount_eq_zero_of_pow_lt h)

/-! ## The two cycle-count cutoffs -/

/-- The upper cutoff for the few-cycle regime.  A square is used so that it
dominates every fixed multiple of `log log n`, while its logarithm remains
`o(log log n)`. -/
def lowCycleCutoff (n : ℕ) : ℕ :=
  ⌈(Real.log (Real.log (n : ℝ))) ^ 2⌉₊

/-- The lower cutoff for the cycle-count tail. -/
def highCycleCutoff (n : ℕ) : ℕ :=
  ⌈16 * Real.log (n : ℝ)⌉₊

private theorem eventually_cycleCutoff_bounds :
    ∀ᶠ n : ℕ in atTop,
      let L := Real.log (Real.log (n : ℝ))
      10 < L ∧
      L ^ 2 ≤ (lowCycleCutoff n : ℝ) ∧
      (lowCycleCutoff n : ℝ) < L ^ 2 + 1 ∧
      Real.log (lowCycleCutoff n : ℝ) ≤ L / 48 ∧
      ((lowCycleCutoff n + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 18 : ℝ) ∧
      lowCycleCutoff n ≤ highCycleCutoff n ∧
      16 * Real.log (n : ℝ) ≤ (highCycleCutoff n : ℝ) ∧
      (highCycleCutoff n : ℝ) ≤ 17 * Real.log (n : ℝ) := by
  have hL : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    tendsto_log_log_coe_at_top
  have hN : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hpoly48 : ∀ᶠ x : ℝ in atTop,
      |x ^ 2| ≤ (1 / 2 : ℝ) * |Real.exp ((1 / 48 : ℝ) * x)| :=
    (isLittleO_pow_exp_pos_mul_atTop 2 (by norm_num : (0 : ℝ) < 1 / 48)).bound
      (by norm_num)
  have hpoly1 : ∀ᶠ x : ℝ in atTop,
      |x ^ 2| ≤ (1 / 4 : ℝ) * |Real.exp x| := by
    simpa only [one_mul, Real.norm_eq_abs] using
      (isLittleO_pow_exp_pos_mul_atTop 2 (by norm_num : (0 : ℝ) < 1)).bound
        (by norm_num : (0 : ℝ) < 1 / 4)
  have hlogpow : ∀ᶠ x : ℝ in atTop,
      |Real.log x| ≤ (1 : ℝ) * |x ^ (1 / 18 : ℝ)| :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 18)).bound
      zero_lt_one
  filter_upwards [hL (eventually_gt_atTop (10 : ℝ)), hL hpoly48,
      hL hpoly1, hN hlogpow, eventually_ge_atTop (3 : ℕ)] with
      n hL10 hp48 hp1 hlogpowN hn3
  let L := Real.log (Real.log (n : ℝ))
  change 10 < L at hL10
  change |L ^ 2| ≤ (1 / 2 : ℝ) * |Real.exp ((1 / 48 : ℝ) * L)| at hp48
  change |L ^ 2| ≤ (1 / 4 : ℝ) * |Real.exp L| at hp1
  change |Real.log (n : ℝ)| ≤
    (1 : ℝ) * |(n : ℝ) ^ (1 / 18 : ℝ)| at hlogpowN
  have hLpos : 0 < L := by linarith
  have hlognpos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlogn_eq : Real.exp L = Real.log (n : ℝ) :=
    Real.exp_log hlognpos
  have hp48' : L ^ 2 ≤ (1 / 2 : ℝ) * Real.exp ((1 / 48 : ℝ) * L) := by
    simpa [abs_of_nonneg (sq_nonneg L), abs_of_pos (Real.exp_pos _), L] using hp48
  have hp1' : L ^ 2 ≤ (1 / 4 : ℝ) * Real.exp L := by
    simpa [abs_of_nonneg (sq_nonneg L), abs_of_pos (Real.exp_pos _), L] using hp1
  have hceilLow : L ^ 2 ≤ (lowCycleCutoff n : ℝ) := by
    exact Nat.le_ceil (L ^ 2)
  have hceilHigh : (lowCycleCutoff n : ℝ) < L ^ 2 + 1 := by
    exact Nat.ceil_lt_add_one (sq_nonneg L)
  have hlowExp : (lowCycleCutoff n : ℝ) ≤ Real.exp (L / 48) := by
    have hsq : L ^ 2 + 1 ≤ 2 * L ^ 2 := by nlinarith [sq_nonneg L]
    have hexp : 2 * L ^ 2 ≤ Real.exp ((1 / 48 : ℝ) * L) := by
      nlinarith [hp48']
    have heq : (1 / 48 : ℝ) * L = L / 48 := by
      simpa [div_eq_mul_inv] using mul_comm (1 / 48 : ℝ) L
    rw [heq] at hexp
    exact hceilHigh.le.trans (hsq.trans hexp)
  have hlogLow : Real.log (lowCycleCutoff n : ℝ) ≤ L / 48 := by
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le (sq_pos_of_pos hLpos) hceilLow)]
    simpa [div_eq_mul_inv, mul_comm] using hlowExp
  have hlowPlus : ((lowCycleCutoff n + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
    have hcast : ((lowCycleCutoff n + 1 : ℕ) : ℝ) =
        (lowCycleCutoff n : ℝ) + 1 := by push_cast; rfl
    rw [hcast]
    have hsq : L ^ 2 + 2 ≤ 4 * L ^ 2 := by nlinarith [sq_nonneg L]
    have hexp : 4 * L ^ 2 ≤ Real.exp L := by nlinarith [hp1']
    calc
      (lowCycleCutoff n : ℝ) + 1 ≤ (L ^ 2 + 1) + 1 := by linarith
      _ = L ^ 2 + 2 := by ring
      _ ≤ 4 * L ^ 2 := hsq
      _ ≤ Real.exp L := hexp
      _ = Real.log (n : ℝ) := hlogn_eq
  have hlogpowN' : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 18 : ℝ) := by
    rw [abs_of_pos hlognpos, one_mul,
      abs_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hlogpowN
    exact hlogpowN
  have hhighLower : 16 * Real.log (n : ℝ) ≤ (highCycleCutoff n : ℝ) :=
    Nat.le_ceil _
  have hhighUpper : (highCycleCutoff n : ℝ) ≤ 17 * Real.log (n : ℝ) := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ 16 * Real.log (n : ℝ) by positivity)
    dsimp [highCycleCutoff] at hc ⊢
    nlinarith
  have hlowHigh : lowCycleCutoff n ≤ highCycleCutoff n := by
    have hcast : (lowCycleCutoff n : ℝ) ≤ (highCycleCutoff n : ℝ) := calc
      (lowCycleCutoff n : ℝ) ≤ ((lowCycleCutoff n + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_add_right (lowCycleCutoff n) 1
      _ ≤ Real.log (n : ℝ) := hlowPlus
      _ ≤ (highCycleCutoff n : ℝ) := by nlinarith [hhighLower]
    exact_mod_cast hcast
  exact ⟨hL10, hceilLow, hceilHigh, hlogLow,
    hlowPlus.trans hlogpowN', hlowHigh, hhighLower, hhighUpper⟩

private theorem le_of_fourth_le_cube {n m : ℕ} (hn : 0 < n)
    (h : n ^ 4 ≤ m ^ 3) : n ≤ m := by
  by_contra hnm
  have hlt : m < n := Nat.lt_of_not_ge hnm
  have hcubes : m ^ 3 < n ^ 3 := Nat.pow_lt_pow_left hlt (by norm_num)
  have hcubefour : n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by omega)
  omega

private theorem fewCyclePower_le_twelfth_rpow
    {n m ell : ℕ}
    (hnm : n ≤ m)
    (hL : 10 < Real.log (Real.log (n : ℝ)))
    (hcutlog : Real.log (lowCycleCutoff n : ℝ) ≤
      Real.log (Real.log (n : ℝ)) / 48)
    (hellpos : 0 < ell) (hell : ell ≤ lowCycleCutoff n)
    (homega : (distinctPrimeFactorCount m : ℝ) <
      4 * Real.log (m : ℝ) / Real.log (Real.log (m : ℝ))) :
    (ell : ℝ) ^ distinctPrimeFactorCount m ≤ (m : ℝ) ^ (1 / 12 : ℝ) := by
  have hnposNat : 0 < n := by
    by_contra hn
    have : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    norm_num at hL
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hnposNat
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le hnpos (by exact_mod_cast hnm)
  have hn2 : 2 ≤ n := by
    by_contra hn
    have : n = 1 := by omega
    subst n
    norm_num at hL
  have hnlogpos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlogmono : Real.log (n : ℝ) ≤ Real.log (m : ℝ) :=
    Real.log_le_log hnpos (by exact_mod_cast hnm)
  have hloglogmono : Real.log (Real.log (n : ℝ)) ≤
      Real.log (Real.log (m : ℝ)) :=
    Real.log_le_log hnlogpos hlogmono
  have hLLm : 0 < Real.log (Real.log (m : ℝ)) := by linarith
  have hellR : (1 : ℝ) ≤ ell := by exact_mod_cast hellpos
  have hcutpos : (0 : ℝ) < lowCycleCutoff n := by
    have hellposR : (0 : ℝ) < ell := by exact_mod_cast hellpos
    have hellR' : (ell : ℝ) ≤ lowCycleCutoff n := by exact_mod_cast hell
    exact hellposR.trans_le hellR'
  have hlogell : Real.log (ell : ℝ) ≤
      Real.log (Real.log (m : ℝ)) / 48 := by
    calc
      Real.log (ell : ℝ) ≤ Real.log (lowCycleCutoff n : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hell)
      _ ≤ Real.log (Real.log (n : ℝ)) / 48 := hcutlog
      _ ≤ Real.log (Real.log (m : ℝ)) / 48 := by linarith
  have hlogell_nonneg : 0 ≤ Real.log (ell : ℝ) := Real.log_nonneg hellR
  have hlogmpos : 0 < Real.log (m : ℝ) := lt_of_lt_of_le hnlogpos hlogmono
  have hprod : (distinctPrimeFactorCount m : ℝ) * Real.log (ell : ℝ) ≤
      (1 / 12 : ℝ) * Real.log (m : ℝ) := by
    calc
      (distinctPrimeFactorCount m : ℝ) * Real.log (ell : ℝ) ≤
          (4 * Real.log (m : ℝ) / Real.log (Real.log (m : ℝ))) *
            Real.log (ell : ℝ) :=
        mul_le_mul_of_nonneg_right homega.le hlogell_nonneg
      _ ≤ (4 * Real.log (m : ℝ) / Real.log (Real.log (m : ℝ))) *
            (Real.log (Real.log (m : ℝ)) / 48) := by
        gcongr
      _ = (1 / 12 : ℝ) * Real.log (m : ℝ) := by
        field_simp
        ring
  rw [← Real.rpow_natCast]
  rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos hmpos]
  exact Real.exp_le_exp.mpr (by simpa [mul_comm] using hprod)

/-! ## The three cycle ranges -/

/-- Contribution of permutations with at most the lower cutoff many cycles. -/
def lowCyclePart (n m : ℕ) : ℝ :=
  ∑ ell ∈ Finset.range (n + 1),
    if ell ≤ lowCycleCutoff n then orderExactCycleProbability n m ell else 0

/-- Contribution of permutations between the two cycle cutoffs. -/
def middleCyclePart (n m : ℕ) : ℝ :=
  ∑ ell ∈ Finset.range (n + 1),
    if lowCycleCutoff n < ell ∧ ell ≤ highCycleCutoff n then
      orderExactCycleProbability n m ell else 0

/-- Contribution of permutations above the upper cycle cutoff. -/
def highCyclePart (n m : ℕ) : ℝ :=
  ∑ ell ∈ Finset.range (n + 1),
    if highCycleCutoff n < ell then orderExactCycleProbability n m ell else 0

theorem orderProbability_eq_three_cycle_parts {n m : ℕ}
    (hcut : lowCycleCutoff n ≤ highCycleCutoff n) :
    orderProbability n m =
      lowCyclePart n m + middleCyclePart n m + highCyclePart n m := by
  classical
  rw [← sum_orderExactCycleProbability]
  simp only [lowCyclePart, middleCyclePart, highCyclePart,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ell _
  by_cases hlo : ell ≤ lowCycleCutoff n
  · have hmid : ¬ (lowCycleCutoff n < ell ∧ ell ≤ highCycleCutoff n) := by
      omega
    have hhi : ¬ highCycleCutoff n < ell := by omega
    simp [hlo, hmid, hhi]
  · have hlo' : lowCycleCutoff n < ell := by omega
    by_cases hhi : ell ≤ highCycleCutoff n
    · simp [hlo, hlo', hhi]
    · have hhi' : highCycleCutoff n < ell := by omega
      simp [hlo, hhi, hhi']

private theorem highCycleCountSum_le_tail (n m t : ℕ) :
    ∑ ell ∈ Finset.range (n + 1),
        (if t < ell then orderExactCycleCount n m ell else 0) ≤
      cycleCountTail n t := by
  have hpoint : ∀ ell : ℕ,
      orderExactCycleCount n m ell ≤ exactCycleCount n ell := by
    intro ell
    classical
    rw [orderExactCycleCount, exactCycleCount]
    exact Finset.card_le_card (by
      intro σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact And.right)
  calc
    ∑ ell ∈ Finset.range (n + 1),
        (if t < ell then orderExactCycleCount n m ell else 0) ≤
        ∑ ell ∈ Finset.range (n + 1),
          (if t < ell then exactCycleCount n ell else 0) := by
            apply Finset.sum_le_sum
            intro ell _
            split_ifs
            · exact hpoint ell
            · exact le_rfl
    _ = cycleCountTail n t := by
      rw [cycleCountTail_eq_stirlingCycleTail, stirlingCycleTail]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro ell _
      by_cases h : t < ell <;> simp [h, exactCycleCount_eq_stirlingFirst]

theorem highCyclePart_le (n m : ℕ) :
    highCyclePart n m ≤
      (n + 1 : ℝ) / (2 : ℝ) ^ highCycleCutoff n := by
  classical
  have hsum := highCycleCountSum_le_tail n m (highCycleCutoff n)
  have hfac : (0 : ℝ) < n.factorial := by positivity
  have hpow : (0 : ℝ) < (2 : ℝ) ^ highCycleCutoff n := by positivity
  have htail : (cycleCountTail n (highCycleCutoff n) : ℝ) /
        (n.factorial : ℝ) ≤
      (n + 1 : ℝ) / (2 : ℝ) ^ highCycleCutoff n := by
    rw [div_le_div_iff₀ hfac hpow]
    have h := two_pow_mul_cycleCountTail_le n (highCycleCutoff n)
    rw [Nat.factorial_succ] at h
    simpa [mul_comm] using (by exact_mod_cast h :
      ((2 ^ highCycleCutoff n * cycleCountTail n (highCycleCutoff n) : ℕ) : ℝ) ≤
        (((n + 1) * n.factorial : ℕ) : ℝ))
  calc
    highCyclePart n m = ∑ ell ∈ Finset.range (n + 1),
        (((if highCycleCutoff n < ell then orderExactCycleCount n m ell else 0 : ℕ) : ℝ) /
          (n.factorial : ℝ)) := by
            apply Finset.sum_congr rfl
            intro ell _
            by_cases h : highCycleCutoff n < ell <;>
              simp [orderExactCycleProbability, h]
    _ =
        ((∑ ell ∈ Finset.range (n + 1),
          if highCycleCutoff n < ell then orderExactCycleCount n m ell else 0 : ℕ) : ℝ) /
          (n.factorial : ℝ) := by
            rw [← Finset.sum_div]
            congr 1
            push_cast
            rfl
    _ ≤ (cycleCountTail n (highCycleCutoff n) : ℝ) /
          (n.factorial : ℝ) := by
            exact div_le_div_of_nonneg_right (by exact_mod_cast hsum) hfac.le
    _ ≤ _ := htail

private theorem eventually_highCyclePart_lt_quarter_inv :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      highCyclePart n m < 1 / (4 * (n : ℝ)) := by
  filter_upwards [eventually_cycleCutoff_bounds, eventually_ge_atTop (5 : ℕ)] with
      n hcut hn5
  intro m
  have hnpos : (0 : ℝ) < n := by positivity
  have hB := hcut.2.2.2.2.2.2.1
  have hlognpos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hexponent : (8 : ℝ) * Real.log (n : ℝ) ≤
      (highCycleCutoff n : ℝ) * Real.log 2 := by
    nlinarith [Real.log_two_gt_d9]
  have hnPow : (n : ℝ) ^ 8 =
      Real.exp ((8 : ℝ) * Real.log (n : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hnpos]
    congr 1
    ring
  have htwoPow : (2 : ℝ) ^ highCycleCutoff n =
      Real.exp ((highCycleCutoff n : ℝ) * Real.log 2) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have hpowLower : (n : ℝ) ^ 8 ≤ (2 : ℝ) ^ highCycleCutoff n := by
    rw [hnPow, htwoPow]
    exact Real.exp_le_exp.mpr hexponent
  have hpoly : 4 * (n : ℝ) * ((n : ℝ) + 1) < (n : ℝ) ^ 8 := by
    have hn5R : (5 : ℝ) ≤ n := by exact_mod_cast hn5
    have hsmall : 4 * ((n : ℝ) + 1) < (n : ℝ) ^ 2 := by
      nlinarith
    have hmul := mul_lt_mul_of_pos_left hsmall hnpos
    have hnat : n ^ 3 ≤ n ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
    have hcast : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 8 := by exact_mod_cast hnat
    nlinarith
  calc
    highCyclePart n m ≤
        (n + 1 : ℝ) / (2 : ℝ) ^ highCycleCutoff n := highCyclePart_le n m
    _ ≤ (n + 1 : ℝ) / (n : ℝ) ^ 8 := by
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpowLower
    _ < 1 / (4 * (n : ℝ)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith

private theorem power_div_factorial_le_two_pow_neg {x : ℝ} {q : ℕ}
    (hx : 0 ≤ x) (hq : 0 < q) (hsmall : 2 * Real.exp 1 * x ≤ q) :
    x ^ q / (q.factorial : ℝ) ≤ 1 / (2 : ℝ) ^ q := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hbasepos : (0 : ℝ) < (q : ℝ) / Real.exp 1 := by positivity
  have hbase : 0 ≤ (q : ℝ) / Real.exp 1 := hbasepos.le
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * (q : ℝ)) := by
    rw [Real.le_sqrt (by norm_num)]
    · have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
      nlinarith [Real.pi_gt_three]
    · positivity
  have hpow_nonneg : 0 ≤ ((q : ℝ) / Real.exp 1) ^ q := by positivity
  have hfactorial : ((q : ℝ) / Real.exp 1) ^ q ≤ (q.factorial : ℝ) :=
    (le_mul_of_one_le_left hpow_nonneg hsqrt).trans
      (Stirling.le_factorial_stirling q)
  have hratio : x / ((q : ℝ) / Real.exp 1) ≤ (1 / 2 : ℝ) := by
    rw [div_le_iff₀ hbasepos]
    have hexppos : 0 < Real.exp 1 := Real.exp_pos _
    rw [div_eq_mul_inv]
    field_simp
    nlinarith
  calc
    x ^ q / (q.factorial : ℝ) ≤
        x ^ q / (((q : ℝ) / Real.exp 1) ^ q) := by
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfactorial
    _ = (x / ((q : ℝ) / Real.exp 1)) ^ q := by
      exact (div_pow x ((q : ℝ) / Real.exp 1) q).symm
    _ ≤ (1 / 2 : ℝ) ^ q := pow_le_pow_left₀ (by positivity) hratio q
    _ = 1 / (2 : ℝ) ^ q := by simp

private theorem loglog_le_four_mul_loglog_of_le_cutoff_pow
    {n m : ℕ}
    (hnm : n ≤ m)
    (hL : 10 < Real.log (Real.log (n : ℝ)))
    (hhigh : (highCycleCutoff n : ℝ) ≤ 17 * Real.log (n : ℝ))
    (hm : m ≤ n ^ highCycleCutoff n) :
    Real.log (Real.log (m : ℝ)) ≤
      4 * Real.log (Real.log (n : ℝ)) := by
  have hnposNat : 0 < n := by
    by_contra hn
    have : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    norm_num at hL
  have hn2 : 2 ≤ n := by
    by_contra hn
    have : n = 1 := by omega
    subst n
    norm_num at hL
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hnposNat
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le hnpos (by exact_mod_cast hnm)
  have hlognpos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlogmono : Real.log (n : ℝ) ≤ Real.log (m : ℝ) :=
    Real.log_le_log hnpos (by exact_mod_cast hnm)
  have hlogmpos : 0 < Real.log (m : ℝ) := hlognpos.trans_le hlogmono
  have hmcast : (m : ℝ) ≤ ((n ^ highCycleCutoff n : ℕ) : ℝ) := by
    exact_mod_cast hm
  have hlogpow := Real.log_le_log hmpos hmcast
  rw [Nat.cast_pow, Real.log_pow] at hlogpow
  have hlogm_upper : Real.log (m : ℝ) ≤
      17 * (Real.log (n : ℝ)) ^ 2 := by
    calc
      Real.log (m : ℝ) ≤
          (highCycleCutoff n : ℝ) * Real.log (n : ℝ) := hlogpow
      _ ≤ (17 * Real.log (n : ℝ)) * Real.log (n : ℝ) := by gcongr
      _ = 17 * (Real.log (n : ℝ)) ^ 2 := by ring
  calc
    Real.log (Real.log (m : ℝ)) ≤
        Real.log (17 * (Real.log (n : ℝ)) ^ 2) :=
      Real.log_le_log hlogmpos hlogm_upper
    _ = Real.log 17 + 2 * Real.log (Real.log (n : ℝ)) := by
      rw [Real.log_mul (by norm_num : (17 : ℝ) ≠ 0)
        (pow_ne_zero 2 hlognpos.ne'), Real.log_pow]
      ring
    _ ≤ 4 * Real.log (Real.log (n : ℝ)) := by
      have h17 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 17)
      norm_num at h17
      nlinarith

private theorem middleCyclePart_le_geometric
    {n m : ℕ} {K L : ℝ}
    (hn : 0 < n) (hm : 0 < m)
    (hLpos : 0 < L)
    (hlow : L ^ 2 ≤ (lowCycleCutoff n : ℝ))
    (hsigma : (divisorSum m : ℝ) / (m : ℝ) ≤ 4 * K * L)
    (hK : 0 < K)
    (hsmall : 8 * Real.exp 1 * K * L ≤ L ^ 2) :
    middleCyclePart n m ≤
      (highCycleCutoff n + 1 : ℝ) /
        ((n : ℝ) * (2 : ℝ) ^ lowCycleCutoff n) := by
  classical
  let S := (Finset.range (n + 1)).filter fun ell ↦
    lowCycleCutoff n < ell ∧ ell ≤ highCycleCutoff n
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmne : m ≠ 0 := Nat.ne_of_gt hm
  have hS_card : (S.card : ℝ) ≤ highCycleCutoff n + 1 := by
    have hsub : S ⊆ Finset.range (highCycleCutoff n + 1) := by
      intro ell hell
      simp only [S, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hell ⊢
      exact hell.2.2
    have hc : S.card ≤ highCycleCutoff n + 1 := by
      simpa using Finset.card_le_card hsub
    exact_mod_cast hc
  have hxnonneg : 0 ≤ 4 * K * L := by positivity
  have hpoint : ∀ ell ∈ S,
      orderExactCycleProbability n m ell ≤
        1 / ((n : ℝ) * (2 : ℝ) ^ lowCycleCutoff n) := by
    intro ell hell
    have hellbounds := (Finset.mem_filter.mp hell).2
    have hlowpos : (0 : ℝ) < lowCycleCutoff n :=
      lt_of_lt_of_le (sq_pos_of_pos hLpos) hlow
    have hlowposNat : 0 < lowCycleCutoff n := by exact_mod_cast hlowpos
    have hellpos : 0 < ell := by
      omega
    let q := ell - 1
    have hq : q = ell - 1 := rfl
    have hqpos : 0 < q := by dsimp [q]; omega
    have hAqNat : lowCycleCutoff n ≤ q := by dsimp [q]; omega
    have hAq : (lowCycleCutoff n : ℝ) ≤ q := by exact_mod_cast hAqNat
    have hsmallq : 2 * Real.exp 1 * (4 * K * L) ≤ (q : ℝ) := by
      calc
        2 * Real.exp 1 * (4 * K * L) = 8 * Real.exp 1 * K * L := by ring
        _ ≤ L ^ 2 := hsmall
        _ ≤ (lowCycleCutoff n : ℝ) := hlow
        _ ≤ (q : ℝ) := hAq
    have hgeom := power_div_factorial_le_two_pow_neg hxnonneg hqpos hsmallq
    have hsigma_nonneg : 0 ≤ (divisorSum m : ℝ) / (m : ℝ) := by positivity
    have hpowSigma :
        ((divisorSum m : ℝ) / (m : ℝ)) ^ q ≤ (4 * K * L) ^ q :=
      pow_le_pow_left₀ hsigma_nonneg hsigma q
    have hdivides := cycleOrderDividesCount_normalized_le_sigma hn hmne hellpos
    have horder : orderExactCycleProbability n m ell ≤
        ((divisorSum m : ℝ) / (m : ℝ)) ^ q /
          ((n : ℝ) * (q.factorial : ℝ)) := by
      calc
        orderExactCycleProbability n m ell =
            (cycleOrderCount n m ell : ℝ) / (n.factorial : ℝ) := rfl
        _ ≤ (cycleOrderDividesCount n m ell : ℝ) /
              (n.factorial : ℝ) := by
            exact div_le_div_of_nonneg_right
              (by exact_mod_cast cycleOrderCount_le_cycleOrderDividesCount n m ell)
              (by positivity)
        _ ≤ ((divisorSum m : ℝ) / (m : ℝ)) ^ (ell - 1) /
              ((n : ℝ) * ((ell - 1).factorial : ℝ)) := hdivides
        _ = ((divisorSum m : ℝ) / (m : ℝ)) ^ q /
              ((n : ℝ) * (q.factorial : ℝ)) := rfl
    calc
      orderExactCycleProbability n m ell ≤
          ((divisorSum m : ℝ) / (m : ℝ)) ^ q /
            ((n : ℝ) * (q.factorial : ℝ)) := horder
      _ ≤ (4 * K * L) ^ q / ((n : ℝ) * (q.factorial : ℝ)) := by
        exact div_le_div_of_nonneg_right hpowSigma (by positivity)
      _ = ((4 * K * L) ^ q / (q.factorial : ℝ)) / (n : ℝ) := by
        field_simp
      _ ≤ (1 / (2 : ℝ) ^ q) / (n : ℝ) := by
        exact div_le_div_of_nonneg_right hgeom hnR.le
      _ ≤ (1 / (2 : ℝ) ^ lowCycleCutoff n) / (n : ℝ) := by
        have hp : (2 : ℝ) ^ lowCycleCutoff n ≤ (2 : ℝ) ^ q := by
          exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hAqNat
        gcongr
      _ = 1 / ((n : ℝ) * (2 : ℝ) ^ lowCycleCutoff n) := by
        field_simp
  calc
    middleCyclePart n m = ∑ ell ∈ S, orderExactCycleProbability n m ell := by
      rw [Finset.sum_filter]
      rfl
    _ ≤ ∑ _ell ∈ S,
        (1 / ((n : ℝ) * (2 : ℝ) ^ lowCycleCutoff n)) := by
      exact Finset.sum_le_sum hpoint
    _ = (S.card : ℝ) *
        (1 / ((n : ℝ) * (2 : ℝ) ^ lowCycleCutoff n)) := by simp
    _ ≤ (highCycleCutoff n + 1 : ℝ) *
        (1 / ((n : ℝ) * (2 : ℝ) ^ lowCycleCutoff n)) := by
      gcongr
    _ = (highCycleCutoff n + 1 : ℝ) /
        ((n : ℝ) * (2 : ℝ) ^ lowCycleCutoff n) := by simp [div_eq_mul_inv]

private theorem cutoff_geometric_decay
    {n : ℕ}
    (hL : 20 < Real.log (Real.log (n : ℝ)))
    (hlow : (Real.log (Real.log (n : ℝ))) ^ 2 ≤
      (lowCycleCutoff n : ℝ))
    (hhigh : (highCycleCutoff n : ℝ) ≤ 17 * Real.log (n : ℝ)) :
    4 * (highCycleCutoff n + 1 : ℝ) <
      (2 : ℝ) ^ lowCycleCutoff n := by
  let L := Real.log (Real.log (n : ℝ))
  have hnposNat : 0 < n := by
    by_contra hn
    have : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    norm_num at hL
  have hn2 : 2 ≤ n := by
    by_contra hn
    have : n = 1 := by omega
    subst n
    norm_num at hL
  have hlognpos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hLpos : 0 < L := by dsimp [L]; linarith
  have hexpL : Real.exp L = Real.log (n : ℝ) := by
    dsimp [L]
    rw [Real.exp_log hlognpos]
  have hBplus : (highCycleCutoff n + 1 : ℝ) ≤ 18 * Real.exp L := by
    have hexpLone : 1 ≤ Real.exp L := (Real.one_le_exp_iff.mpr hLpos.le)
    rw [hexpL]
    nlinarith
  have hexp5 : (72 : ℝ) < Real.exp 5 := by
    have hb : (2.7 : ℝ) < Real.exp 1 :=
      lt_trans (by norm_num) Real.exp_one_gt_d9
    have hp := pow_lt_pow_left₀ hb (by norm_num : (0 : ℝ) ≤ 2.7)
      (by norm_num : (5 : ℕ) ≠ 0)
    rw [← Real.exp_nat_mul] at hp
    norm_num at hp ⊢
    linarith
  have hgap : L + 5 < L ^ 2 / 2 := by
    dsimp [L] at hL ⊢
    nlinarith [sq_nonneg (Real.log (Real.log (n : ℝ)) - 20)]
  have h72 : 72 * Real.exp L < Real.exp (L ^ 2 / 2) := by
    calc
      72 * Real.exp L < Real.exp 5 * Real.exp L := by
        exact mul_lt_mul_of_pos_right hexp5 (Real.exp_pos _)
      _ = Real.exp (L + 5) := by rw [← Real.exp_add]; ring_nf
      _ < Real.exp (L ^ 2 / 2) := Real.exp_lt_exp.mpr hgap
  have htwo : Real.exp (L ^ 2 / 2) ≤
      (2 : ℝ) ^ lowCycleCutoff n := by
    have hexponent : L ^ 2 / 2 ≤
        (lowCycleCutoff n : ℝ) * Real.log 2 := by
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
        nlinarith [Real.log_two_gt_d9]
      have hsq : 0 ≤ L ^ 2 := sq_nonneg L
      calc
        L ^ 2 / 2 ≤ L ^ 2 * Real.log 2 := by nlinarith
        _ ≤ (lowCycleCutoff n : ℝ) * Real.log 2 := by
          gcongr
    have htwoPow : (2 : ℝ) ^ lowCycleCutoff n =
        Real.exp ((lowCycleCutoff n : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    rw [htwoPow]
    exact Real.exp_le_exp.mpr hexponent
  calc
    4 * (highCycleCutoff n + 1 : ℝ) ≤ 72 * Real.exp L := by nlinarith
    _ < Real.exp (L ^ 2 / 2) := h72
    _ ≤ (2 : ℝ) ^ lowCycleCutoff n := htwo

private theorem eventually_middleCyclePart_lt_quarter_inv :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m →
      middleCyclePart n m < 1 / (4 * (n : ℝ)) := by
  obtain ⟨K, hK, hsigmaEvent⟩ :=
    eventually_divisorSum_ratio_le_const_mul_loglog
  rw [eventually_atTop] at hsigmaEvent
  obtain ⟨M, hM⟩ := hsigmaEvent
  have hLL : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    tendsto_log_log_coe_at_top
  filter_upwards [eventually_cycleCutoff_bounds,
      hLL (eventually_gt_atTop (20 : ℝ)),
      hLL (eventually_ge_atTop (8 * Real.exp 1 * K)),
      eventually_ge_atTop M] with n hcut hL20 hLlarge hnM
  intro m hnm
  let L := Real.log (Real.log (n : ℝ))
  change 20 < L at hL20
  change 8 * Real.exp 1 * K ≤ L at hLlarge
  have hnpos : 0 < n := by
    by_contra hn
    have : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    dsimp [L] at hL20
    norm_num at hL20
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hrightpos : 0 < 1 / (4 * (n : ℝ)) := by positivity
  by_cases hmupper : m ≤ n ^ highCycleCutoff n
  · have hmpos : 0 < m := lt_of_lt_of_le hnpos hnm
    have hsigma0 := hM m (hnM.trans hnm)
    have hloglog := loglog_le_four_mul_loglog_of_le_cutoff_pow hnm
      hcut.1 hcut.2.2.2.2.2.2.2 hmupper
    have hsigma : (divisorSum m : ℝ) / (m : ℝ) ≤ 4 * K * L := by
      calc
        (divisorSum m : ℝ) / (m : ℝ) ≤
            K * Real.log (Real.log (m : ℝ)) := hsigma0
        _ ≤ K * (4 * L) := by
          exact mul_le_mul_of_nonneg_left hloglog hK.le
        _ = 4 * K * L := by ring
    have hLpos : 0 < L := by dsimp [L]; linarith
    have hsmall : 8 * Real.exp 1 * K * L ≤ L ^ 2 := by
      change 8 * Real.exp 1 * K ≤ L at hLlarge
      have := mul_le_mul_of_nonneg_right hLlarge hLpos.le
      nlinarith
    have hmiddle := middleCyclePart_le_geometric hnpos hmpos hLpos
      hcut.2.1 hsigma hK hsmall
    have hdecay := cutoff_geometric_decay hL20 hcut.2.1
      hcut.2.2.2.2.2.2.2
    calc
      middleCyclePart n m ≤
          (highCycleCutoff n + 1 : ℝ) /
            ((n : ℝ) * (2 : ℝ) ^ lowCycleCutoff n) := hmiddle
      _ < 1 / (4 * (n : ℝ)) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
  · have hmpow : n ^ highCycleCutoff n < m := Nat.lt_of_not_ge hmupper
    have hzero : middleCyclePart n m = 0 := by
      classical
      apply Finset.sum_eq_zero
      intro ell hell
      by_cases hellmid : lowCycleCutoff n < ell ∧ ell ≤ highCycleCutoff n
      · have hpown : n ^ ell ≤ n ^ highCycleCutoff n :=
          Nat.pow_le_pow_right hnpos hellmid.2
        have hz := orderExactCycleCount_eq_zero_of_pow_lt (hpown.trans_lt hmpow)
        simp [hellmid, orderExactCycleProbability, hz]
      · simp [hellmid]
    rw [hzero]
    exact hrightpos

private theorem lowCyclePart_le
    {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hnm : n ≤ m)
    (hL : 10 < Real.log (Real.log (n : ℝ)))
    (hcutlog : Real.log (lowCycleCutoff n : ℝ) ≤
      Real.log (Real.log (n : ℝ)) / 48)
    (homega : (distinctPrimeFactorCount m : ℝ) <
      4 * Real.log (m : ℝ) / Real.log (Real.log (m : ℝ))) :
    lowCyclePart n m ≤
      (lowCycleCutoff n + 1 : ℝ) *
        ((m : ℝ) ^ (1 / 12 : ℝ) / (m : ℝ)) := by
  classical
  let S := (Finset.range (n + 1)).filter fun ell ↦ ell ≤ lowCycleCutoff n
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hS_card : (S.card : ℝ) ≤ lowCycleCutoff n + 1 := by
    have hsub : S ⊆ Finset.range (lowCycleCutoff n + 1) := by
      intro ell hell
      simp only [S, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hell ⊢
      exact hell.2
    have hc : S.card ≤ lowCycleCutoff n + 1 := by
      simpa using Finset.card_le_card hsub
    exact_mod_cast hc
  have hpoint : ∀ ell ∈ S, orderExactCycleProbability n m ell ≤
      (m : ℝ) ^ (1 / 12 : ℝ) / (m : ℝ) := by
    intro ell hell
    have hellcut : ell ≤ lowCycleCutoff n := (Finset.mem_filter.mp hell).2
    by_cases hellzero : ell = 0
    · subst ell
      rw [orderExactCycleProbability,
        orderExactCycleCount_zero_cycles_of_pos hn]
      simp only [Nat.cast_zero, zero_div]
      exact div_nonneg (Real.rpow_nonneg (by positivity) _) hmR.le
    · have hellpos : 0 < ell := Nat.pos_of_ne_zero hellzero
      have hq := cycleOrderProbability_le (n := n) (m := m) (ell := ell) hm
      have hreal : (cycleOrderCount n m ell : ℝ) / (n.factorial : ℝ) ≤
          (ell : ℝ) ^ distinctPrimeFactorCount m / (m : ℝ) := by
        have hcast := (Rat.cast_le (K := ℝ)).mpr hq
        norm_num only [Rat.cast_natCast, Rat.cast_div, Rat.cast_pow] at hcast
        exact hcast
      have hpower := fewCyclePower_le_twelfth_rpow hnm hL hcutlog
        hellpos hellcut homega
      calc
        orderExactCycleProbability n m ell =
            (cycleOrderCount n m ell : ℝ) / (n.factorial : ℝ) := rfl
        _ ≤ (ell : ℝ) ^ distinctPrimeFactorCount m / (m : ℝ) := hreal
        _ ≤ (m : ℝ) ^ (1 / 12 : ℝ) / (m : ℝ) :=
          div_le_div_of_nonneg_right hpower hmR.le
  have htermnonneg : 0 ≤ (m : ℝ) ^ (1 / 12 : ℝ) / (m : ℝ) := by
    positivity
  calc
    lowCyclePart n m = ∑ ell ∈ S, orderExactCycleProbability n m ell := by
      rw [Finset.sum_filter]
      rfl
    _ ≤ ∑ _ell ∈ S,
        ((m : ℝ) ^ (1 / 12 : ℝ) / (m : ℝ)) :=
      Finset.sum_le_sum hpoint
    _ = (S.card : ℝ) *
        ((m : ℝ) ^ (1 / 12 : ℝ) / (m : ℝ)) := by simp
    _ ≤ (lowCycleCutoff n + 1 : ℝ) *
        ((m : ℝ) ^ (1 / 12 : ℝ) / (m : ℝ)) := by
      exact mul_le_mul_of_nonneg_right hS_card htermnonneg

private theorem low_rpow_product_lt_quarter_inv
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hlarge : 6 * Real.log 4 < Real.log (n : ℝ))
    (horder : n ^ 4 ≤ m ^ 3) :
    (n : ℝ) ^ (1 / 18 : ℝ) *
        ((m : ℝ) ^ (1 / 12 : ℝ) / (m : ℝ)) <
      1 / (4 * (n : ℝ)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hpowR : (n : ℝ) ^ 4 ≤ (m : ℝ) ^ 3 := by exact_mod_cast horder
  have hlogpow := Real.log_le_log (by positivity : (0 : ℝ) < (n : ℝ) ^ 4) hpowR
  rw [Real.log_pow, Real.log_pow] at hlogpow
  have hexponent : Real.log 4 + (19 / 18 : ℝ) * Real.log (n : ℝ) +
      (1 / 12 : ℝ) * Real.log (m : ℝ) < Real.log (m : ℝ) := by
    have hfour : Real.log 4 < (1 / 6 : ℝ) * Real.log (n : ℝ) := by
      nlinarith
    have hmLower : (4 / 3 : ℝ) * Real.log (n : ℝ) ≤
        Real.log (m : ℝ) := by
      norm_num only [Nat.cast_ofNat] at hlogpow
      nlinarith
    have hscaled := mul_le_mul_of_nonneg_left hmLower
      (by norm_num : (0 : ℝ) ≤ 11 / 12)
    norm_num [div_eq_mul_inv] at hscaled hfour ⊢
    linarith
  have h4exp : (4 : ℝ) = Real.exp (Real.log 4) := by
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 4)]
  have hnexp : (n : ℝ) = Real.exp (Real.log (n : ℝ)) := by
    rw [Real.exp_log hnR]
  have hmexp : (m : ℝ) = Real.exp (Real.log (m : ℝ)) := by
    rw [Real.exp_log hmR]
  have hnRpow : (n : ℝ) ^ (1 / 18 : ℝ) =
      Real.exp (Real.log (n : ℝ) * (1 / 18 : ℝ)) := by
    rw [Real.rpow_def_of_pos hnR]
  have hmRpow : (m : ℝ) ^ (1 / 12 : ℝ) =
      Real.exp (Real.log (m : ℝ) * (1 / 12 : ℝ)) := by
    rw [Real.rpow_def_of_pos hmR]
  have hproduct : 4 * (n : ℝ) * (n : ℝ) ^ (1 / 18 : ℝ) *
      (m : ℝ) ^ (1 / 12 : ℝ) < (m : ℝ) := by
    rw [h4exp, hnRpow, hmRpow, hnexp, hmexp]
    simp only [Real.log_exp]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_lt_exp.mpr
    convert hexponent using 1; ring
  calc
    (n : ℝ) ^ (1 / 18 : ℝ) *
          ((m : ℝ) ^ (1 / 12 : ℝ) / (m : ℝ)) =
        ((n : ℝ) ^ (1 / 18 : ℝ) * (m : ℝ) ^ (1 / 12 : ℝ)) /
          (m : ℝ) := by ring
    _ < 1 / (4 * (n : ℝ)) := by
      rw [div_lt_div_iff₀ hmR (by positivity)]
      nlinarith

private theorem eventually_lowCyclePart_lt_quarter_inv :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ^ 4 ≤ m ^ 3 →
      lowCyclePart n m < 1 / (4 * (n : ℝ)) := by
  have homegaEvent :=
    eventually_distinctPrimeFactorCount_lt_four_log_div_loglog_self
  rw [eventually_atTop] at homegaEvent
  obtain ⟨M, hM⟩ := homegaEvent
  have hLL : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    tendsto_log_log_coe_at_top
  filter_upwards [eventually_cycleCutoff_bounds,
      hLL (eventually_gt_atTop (20 : ℝ)), eventually_ge_atTop M] with
      n hcut hL20 hnM
  intro m horder
  have hnpos : 0 < n := by
    by_contra hn
    have : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    norm_num at hL20
  have hnm : n ≤ m := le_of_fourth_le_cube hnpos horder
  have hmpos : 0 < m := lt_of_lt_of_le hnpos hnm
  have homega := hM m (hnM.trans hnm)
  have hlow := lowCyclePart_le hnpos hmpos hnm hcut.1 hcut.2.2.2.1 homega
  have hcutplus : (lowCycleCutoff n : ℝ) + 1 ≤
      (n : ℝ) ^ (1 / 18 : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hcut.2.2.2.2.1
  have hL20' : 20 < Real.log (Real.log (n : ℝ)) := by exact hL20
  have hlognpos : 0 < Real.log (n : ℝ) := by
    have hn2 : 2 ≤ n := by
      by_contra hn2
      have : n = 1 := by omega
      subst n
      norm_num at hL20'
    exact Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hloglarge : 6 * Real.log 4 < Real.log (n : ℝ) := by
    have hexpLL : Real.exp (Real.log (Real.log (n : ℝ))) =
        Real.log (n : ℝ) := Real.exp_log hlognpos
    have hexplower := Real.add_one_le_exp (Real.log (Real.log (n : ℝ)))
    have hlog4 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    rw [hexpLL] at hexplower
    norm_num at hlog4
    nlinarith
  calc
    lowCyclePart n m ≤
        (lowCycleCutoff n + 1 : ℝ) *
          ((m : ℝ) ^ (1 / 12 : ℝ) / (m : ℝ)) := hlow
    _ ≤ (n : ℝ) ^ (1 / 18 : ℝ) *
          ((m : ℝ) ^ (1 / 12 : ℝ) / (m : ℝ)) := by
      exact mul_le_mul_of_nonneg_right hcutplus (by positivity)
    _ < 1 / (4 * (n : ℝ)) :=
      low_rpow_product_lt_quarter_inv hnpos hmpos hloglarge horder

/-! ## Uniform large-order anticoncentration -/

/-- Uniformly for `m ≥ n^(4/3)` (written without rounding as `n^4 ≤ m^3`),
an order fiber has probability strictly smaller than `1/n`, once `n` is
large enough. -/
theorem eventually_orderProbability_lt_inv_of_fourth_le_cube :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ^ 4 ≤ m ^ 3 →
      orderProbability n m < (1 : ℝ) / (n : ℝ) := by
  filter_upwards [eventually_cycleCutoff_bounds,
      eventually_lowCyclePart_lt_quarter_inv,
      eventually_middleCyclePart_lt_quarter_inv,
      eventually_highCyclePart_lt_quarter_inv] with
      n hcut hlow hmiddle hhigh
  intro m horder
  have hnpos : 0 < n := by
    by_contra hn
    have : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    norm_num at hcut
  have hnm : n ≤ m := le_of_fourth_le_cube hnpos horder
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hlow' := hlow m horder
  have hmiddle' := hmiddle m hnm
  have hhigh' := hhigh m
  have hthree : (3 : ℝ) / (4 * (n : ℝ)) < (1 : ℝ) / (n : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) hnR]
    nlinarith
  rw [orderProbability_eq_three_cycle_parts hcut.2.2.2.2.2.1]
  have hsum : lowCyclePart n m + middleCyclePart n m + highCyclePart n m <
      3 * (1 / (4 * (n : ℝ))) := by linarith
  calc
    lowCyclePart n m + middleCyclePart n m + highCyclePart n m <
        3 * (1 / (4 * (n : ℝ))) := hsum
    _ = (3 : ℝ) / (4 * (n : ℝ)) := by ring
    _ < (1 : ℝ) / (n : ℝ) := hthree

end

end

/-! ### Upstream module `ErdosProblems/Erdos1161/Structural.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# The structural part of Beker's theorem

This file contains the global part of the resolution of Erdős Problem 1161.
It first records the exact translations between normalized probabilities and
integer counts, and the elementary arithmetic separation lemma used in the
first-cycle argument.
-/

open _root_.Filter _root_.Asymptotics

/-- The polynomial box used throughout the structural argument: the
large-order cutoff `m³ ≤ n⁴` in particular places `m` below `n²`. -/
theorem le_sq_of_cube_le_fourth {n m : ℕ} (hn : 0 < n)
    (h : m ^ 3 ≤ n ^ 4) : m ≤ n ^ 2 := by
  by_contra hnot
  have hmn : n ^ 2 < m := Nat.lt_of_not_ge hnot
  have hn4le6 : n ^ 4 ≤ n ^ 6 := by
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hcube : n ^ 6 < m ^ 3 := by
    nlinarith [Nat.mul_self_le_mul_self (Nat.le_of_lt hmn)]
  omega

private theorem eventually_const_mul_eighth_rpow_lt_self (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ (1 / 8 : ℝ) < n := by
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (7 / 8 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 8)).comp
      tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_atTop.1 ht) (C + 1), eventually_gt_atTop 0]
      with n hnC hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpow : (n : ℝ) ^ (7 / 8 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) = n := by
    rw [← Real.rpow_add hnR]
    norm_num
  calc
    C * (n : ℝ) ^ (1 / 8 : ℝ)
        < (n : ℝ) ^ (7 / 8 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) := by
          apply mul_lt_mul_of_pos_right _ (Real.rpow_pos_of_pos hnR _)
          linarith
    _ = n := hpow

/-- Uniformly on the polynomial box `m³ ≤ n⁴`, every fixed multiple of
`τ(m)²` is eventually smaller than `√n`.  This single integer inequality
supplies all of the explicit error thresholds in the near-divisor and
prime-power steps. -/
theorem eventually_const_mul_divisorCount_sq_lt_sqrt (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → m ^ 3 ≤ n ^ 4 →
      C * divisorCount m ^ 2 < n.sqrt := by
  obtain ⟨N₀, hN₀⟩ :=
    exists_uniform_divisorCount_power_le_eighth 4 (by norm_num)
  filter_upwards [eventually_ge_atTop N₀,
      eventually_const_mul_eighth_rpow_lt_self (((C + 1) ^ 2 : ℕ) : ℝ),
      eventually_gt_atTop 0] with n hnN hgrowth hn
  intro m hm hmn
  have hmle2 : m ≤ n ^ 2 := le_sq_of_cube_le_fourth hn hmn
  have hmle4 : m ≤ n ^ 4 :=
    hmle2.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have htau := hN₀ n hnN m (by omega) hmle4
  have htau1 : 1 ≤ divisorCount m := by
    rw [divisorCount]
    apply Finset.card_pos.mpr
    exact ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, hm.ne'⟩⟩
  by_contra hnot
  have hsqrt : n.sqrt ≤ C * divisorCount m ^ 2 := Nat.le_of_not_gt hnot
  have hnlt : n < (n.sqrt + 1) ^ 2 := by simpa using Nat.lt_succ_sqrt' n
  have hstep : C * divisorCount m ^ 2 + 1 ≤
      (C + 1) * divisorCount m ^ 2 := by
    nlinarith [show 1 ≤ divisorCount m ^ 2 from
      Nat.one_le_pow 2 (divisorCount m) (by omega)]
  have hpow1 : (n.sqrt + 1) ^ 2 ≤
      (C * divisorCount m ^ 2 + 1) ^ 2 := by
    nlinarith [Nat.mul_self_le_mul_self
      (by omega : n.sqrt + 1 ≤ C * divisorCount m ^ 2 + 1)]
  have hpow2 : (C * divisorCount m ^ 2 + 1) ^ 2 ≤
      ((C + 1) * divisorCount m ^ 2) ^ 2 := by
    nlinarith [Nat.mul_self_le_mul_self hstep]
  have hnat : n < (C + 1) ^ 2 * divisorCount m ^ 4 := by
    calc
      n < (n.sqrt + 1) ^ 2 := hnlt
      _ ≤ (C * divisorCount m ^ 2 + 1) ^ 2 := hpow1
      _ ≤ ((C + 1) * divisorCount m ^ 2) ^ 2 := hpow2
      _ = (C + 1) ^ 2 * divisorCount m ^ 4 := by ring
  have hreal : (n : ℝ) <
      (((C + 1) ^ 2 : ℕ) : ℝ) * (divisorCount m : ℝ) ^ 4 := by
    exact_mod_cast hnat
  have hupper :
      (((C + 1) ^ 2 : ℕ) : ℝ) * (divisorCount m : ℝ) ^ 4 ≤
        (((C + 1) ^ 2 : ℕ) : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) := by
    exact mul_le_mul_of_nonneg_left htau (by positivity)
  linarith

/-- The corresponding uniform estimate for any fixed positive power of the
divisor function.  The cubic instance is used to compare the structural
error with the probability of seeing the missing prime power. -/
theorem eventually_const_mul_divisorCount_pow_lt_sqrt
    (C k : ℕ) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → m ^ 3 ≤ n ^ 4 →
      C * divisorCount m ^ k < n.sqrt := by
  obtain ⟨N₀, hN₀⟩ :=
    exists_uniform_divisorCount_power_le_eighth (2 * k) (by omega)
  filter_upwards [eventually_ge_atTop N₀,
      eventually_const_mul_eighth_rpow_lt_self (((C + 1) ^ 2 : ℕ) : ℝ),
      eventually_gt_atTop 0] with n hnN hgrowth hn
  intro m hm hmn
  have hmle2 : m ≤ n ^ 2 := le_sq_of_cube_le_fourth hn hmn
  have hmle : m ≤ n ^ (2 * k) :=
    hmle2.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have htau := hN₀ n hnN m (by omega) hmle
  have htau' : ((divisorCount m ^ k : ℕ) : ℝ) ^ 2 ≤
      (n : ℝ) ^ (1 / 8 : ℝ) := by
    simpa [Nat.cast_pow, ← pow_mul, Nat.mul_comm] using htau
  have htau1 : 1 ≤ divisorCount m := by
    rw [divisorCount]
    apply Finset.card_pos.mpr
    exact ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, hm.ne'⟩⟩
  let T := divisorCount m ^ k
  have hT1 : 1 ≤ T := by
    dsimp [T]
    exact Nat.one_le_pow k (divisorCount m) (by omega)
  by_contra hnot
  have hsqrt : n.sqrt ≤ C * T := by
    simpa [T] using Nat.le_of_not_gt hnot
  have hnlt : n < (n.sqrt + 1) ^ 2 := by simpa using Nat.lt_succ_sqrt' n
  have hstep : C * T + 1 ≤ (C + 1) * T := by nlinarith
  have hpow1 : (n.sqrt + 1) ^ 2 ≤ (C * T + 1) ^ 2 := by
    nlinarith [Nat.mul_self_le_mul_self
      (by omega : n.sqrt + 1 ≤ C * T + 1)]
  have hpow2 : (C * T + 1) ^ 2 ≤ ((C + 1) * T) ^ 2 := by
    nlinarith [Nat.mul_self_le_mul_self hstep]
  have hnat : n < (C + 1) ^ 2 * T ^ 2 := by
    calc
      n < (n.sqrt + 1) ^ 2 := hnlt
      _ ≤ (C * T + 1) ^ 2 := hpow1
      _ ≤ ((C + 1) * T) ^ 2 := hpow2
      _ = (C + 1) ^ 2 * T ^ 2 := by ring
  have hreal : (n : ℝ) < (((C + 1) ^ 2 : ℕ) : ℝ) * (T : ℝ) ^ 2 := by
    exact_mod_cast hnat
  have hupper : (((C + 1) ^ 2 : ℕ) : ℝ) * (T : ℝ) ^ 2 ≤
      (((C + 1) ^ 2 : ℕ) : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa [T] using htau'
  linarith

private theorem natCast_div_lt_inv_of_mul_lt
    {a b C : ℕ} (hb : 0 < b) (hC : 0 < C) (h : C * a < b) :
    (a : ℚ) / b < 1 / C := by
  rw [div_lt_div_iff₀ (by exact_mod_cast hb : (0 : ℚ) < b)
    (by exact_mod_cast hC : (0 : ℚ) < C)]
  exact_mod_cast (by simpa [Nat.mul_comm] using h)

/-! ## Exact normalization and the universal lower bound -/

/-- At positive degree, Beker's probability threshold `1 / n` is exactly
the count threshold `(n - 1)!`. -/
theorem one_div_le_orderProbability_iff {n m : ℕ} (hn : 0 < n) :
    (1 : ℝ) / n ≤ orderProbability n m ↔
      (n - 1).factorial ≤ orderCount n m := by
  rw [orderProbability, div_le_div_iff₀ (by positivity : (0 : ℝ) < n)
    (by positivity : (0 : ℝ) < (n.factorial : ℝ))]
  rw [one_mul, ← Nat.cast_mul, factorial_eq_mul_pred_factorial hn]
  norm_cast
  constructor
  · intro h
    have h' : (n - 1).factorial * n ≤ orderCount n m * n := by
      simpa only [Nat.mul_comm n (n - 1).factorial] using h
    exact Nat.le_of_mul_le_mul_right h' hn
  · intro h
    simpa [mul_comm] using Nat.mul_le_mul_left n h

/-- Rational normalization of the same threshold, in the form consumed by
the exact first-cycle recurrence. -/
theorem one_div_le_orderRationalProbability_of_orderProbability
    {n m : ℕ} (hn : 0 < n)
    (h : (1 : ℝ) / n ≤ orderProbability n m) :
    (1 / n : ℚ) ≤ (orderCount n m : ℚ) / (n.factorial : ℚ) := by
  have hc : (n - 1).factorial ≤ orderCount n m :=
    (one_div_le_orderProbability_iff hn).1 h
  rw [div_le_div_iff₀ (by positivity : (0 : ℚ) < n)
    (by positivity : (0 : ℚ) < n.factorial)]
  rw [one_mul, factorial_eq_mul_pred_factorial hn]
  push_cast
  exact_mod_cast (by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left n hc)

/-- A full `n`-cycle has order `n`; there are exactly `(n-1)!` of them.
Consequently the order-`n` fiber gives the lower bound in Theorem 1.1. -/
theorem pred_factorial_le_orderCount_self {n : ℕ} (hn : 0 < n) :
    (n - 1).factorial ≤ orderCount n n := by
  by_cases hn1 : n = 1
  · subst n
    norm_num [orderCount]
  · have hn2 : 2 ≤ n := by omega
    let cycles : Finset (Equiv.Perm (Fin n)) :=
      Finset.univ.filter (fun σ ↦ σ.cycleType = ({n} : Multiset ℕ))
    have hcycles : cycles.card = (n - 1).factorial := by
      simpa [cycles] using
        (Equiv.Perm.card_of_cycleType_singleton (n := n) hn2
          (by simp : n ≤ Fintype.card (Fin n)))
    rw [orderCount_eq_card_filter, ← hcycles]
    apply Finset.card_le_card
    intro σ hσ
    rw [Finset.mem_filter] at hσ ⊢
    refine ⟨hσ.1, ?_⟩
    rw [← Equiv.Perm.lcm_cycleType, hσ.2]
    simp

/-- Multiplying Beker's normalized asymptotic by `n!` gives the count
asymptotic with comparison function `(n-1)!`. -/
theorem maxOrderCount_isEquivalent_pred_factorial_of_probability
    (hprob : (fun n : ℕ ↦ maxOrderProbability n) ~[atTop]
      (fun n : ℕ ↦ (1 : ℝ) / n)) :
    (fun n : ℕ ↦ (maxOrderCount n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ ((n - 1).factorial : ℝ)) := by
  have hprobDen : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / n ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    positivity
  have hratio :=
    (Asymptotics.isEquivalent_iff_tendsto_one hprobDen).mp hprob
  have hcountDen : ∀ᶠ n : ℕ in atTop,
      ((n - 1).factorial : ℝ) ≠ 0 :=
    Filter.Eventually.of_forall fun n ↦ by positivity
  apply (Asymptotics.isEquivalent_iff_tendsto_one hcountDen).mpr
  apply hratio.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change maxOrderProbability n / ((1 : ℝ) / n) =
    (maxOrderCount n : ℝ) / ((n - 1).factorial : ℝ)
  rw [maxOrderProbability, factorial_eq_mul_pred_factorial hn]
  push_cast
  field_simp

/-! ## Orders of residual permutations -/

/-- The order of a permutation on `s` letters divides
`lcm(1,…,s)`.  This is the group-theoretic reason that Beker's lcm
condition makes the residual permutation irrelevant. -/
theorem orderOf_perm_dvd_lcmUpto {s : ℕ} (σ : Equiv.Perm (Fin s)) :
    orderOf σ ∣ Nat.lcmUpto s := by
  rw [← Equiv.Perm.lcm_cycleType, Multiset.lcm_dvd]
  intro d hd
  apply Finset.dvd_lcm
  refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
  · exact (Equiv.Perm.two_le_of_mem_cycleType hd).trans' (by omega)
  · exact (Equiv.Perm.le_card_support_of_mem_cycleType hd).trans
      (by simpa using Finset.card_le_univ σ.support)

theorem lcm_orderOf_eq_of_lcmUpto_dvd {s d : ℕ}
    (hd : Nat.lcmUpto s ∣ d) (σ : Equiv.Perm (Fin s)) :
    Nat.lcm (orderOf σ) d = d :=
  Nat.lcm_eq_right ((orderOf_perm_dvd_lcmUpto σ).trans hd)

/-- Once a near divisor `d` absorbs every residual cycle length, a single
successful residual permutation forces the target order to be exactly `d`.
This packages the final deterministic step of Beker's structural argument. -/
theorem eq_and_bekerCandidate_of_residual_witness
    {n m d : ℕ} (hd : 0 < d)
    (hlcm : Nat.lcmUpto (n - d) ∣ d)
    (σ : Equiv.Perm (Fin (n - d)))
    (hsuccess : Nat.lcm (orderOf σ) d = m) :
    m = d ∧ BekerCandidate n m := by
  have habsorb : Nat.lcm (orderOf σ) d = d :=
    lcm_orderOf_eq_of_lcmUpto_dvd hlcm σ
  have hmd : m = d := hsuccess.symm.trans habsorb
  refine ⟨hmd, ?_⟩
  rw [hmd]
  exact ⟨hd, hlcm⟩

/-! ## Identifying the two residual probability models -/

/-- `NearDivisor` expresses the residual event via the complete-cycle-type
recurrence, while `PrimePowerAvoidance` expresses it as a cycle-index sum.
They are exactly the same probability. -/
theorem residualSuccessWeight_eq_residualOrderProbability
    (s d m : ℕ) :
    residualSuccessWeight s d m = residualOrderProbability s d m := by
  rw [residualOrderProbability_eq_completeCycleTypeMass,
    completeCycleTypeMass_eq_sum_cycleTypes]
  unfold residualSuccessWeight
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext mu
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hmu, hsuccess⟩
      refine ⟨hmu, ?_⟩
      rw [Multiset.lcm_cons, lcm_eq_nat_lcm,
        lcm_completeCycleType_v1 hmu, Nat.lcm_comm]
      exact hsuccess
    · rintro ⟨hmu, hsuccess⟩
      refine ⟨hmu, ?_⟩
      rw [Multiset.lcm_cons, lcm_eq_nat_lcm,
        lcm_completeCycleType_v1 hmu, Nat.lcm_comm] at hsuccess
      exact hsuccess
  · intro mu hmu
    rfl

theorem exists_residual_witness_of_probability_pos
    {s d m : ℕ} (h : 0 < residualOrderProbability s d m) :
    ∃ σ : Equiv.Perm (Fin s), Nat.lcm (orderOf σ) d = m := by
  have hcount : 0 < residualOrderCount s d m := by
    by_contra hnot
    have hz : residualOrderCount s d m = 0 := Nat.eq_zero_of_not_pos hnot
    simp [residualOrderProbability, hz] at h
  unfold residualOrderCount cycleTypeEventCount at hcount
  obtain ⟨σ, hσ⟩ := Finset.card_pos.mp hcount
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
  refine ⟨σ, ?_⟩
  rw [← Equiv.Perm.lcm_cycleType]
  exact hσ

/-! ## The arithmetic separation used by the first-cycle recursion -/

/-! ## The finite structural endgame -/

/-- Beker's structural conclusion after the large-order cutoff and the
uniform divisor estimates have been instantiated.  All analytic inputs are
integer inequalities; the remaining argument is the exact first-cycle
recurrence and the finite prime-power contradiction. -/
theorem threshold_structure_of_cube_le_fourth
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hmCube : m ^ 3 ≤ n ^ 4) (hnLarge : 4096 < n)
    (hthreshold :
      (1 / n : ℚ) ≤ (orderCount n m : ℚ) / (n.factorial : ℚ))
    (hhalf : 2 * divisorCount m ^ 2 < n.sqrt)
    (hfinite : (225 : ℕ).factorial * divisorCount m ^ 2 < n.sqrt)
    (hcube : 2 * divisorCount m ^ 3 < n.sqrt) :
    m ≤ n ∧ BekerCandidate n m := by
  let T := divisorCount m
  let delta : ℚ := (T : ℚ) ^ 2 / (n.sqrt : ℕ)
  have hsqrt : 0 < n.sqrt := Nat.sqrt_pos.2 hn
  have hdeltaHalf : delta < 1 / 2 := by
    dsimp [delta, T]
    exact natCast_div_lt_inv_of_mul_lt hsqrt (by norm_num) hhalf
  have hdeltaFinite : delta < 1 / ((225 : ℕ).factorial : ℚ) := by
    dsimp [delta, T]
    exact natCast_div_lt_inv_of_mul_lt hsqrt (by positivity) hfinite
  have hdeltaOne : delta < 1 := hdeltaHalf.trans (by norm_num)
  obtain ⟨d, hdNear, _, hsuccessLower⟩ :=
    exists_unique_nearDivisor_of_rational_order_threshold hn hm hmCube
      hnLarge hthreshold
      (fun d hd ↦ residualOrderProbability_le_divisorCount_div_of_mem_far
        hn hm hd)
      (by simpa [delta, T] using hdeltaOne)
  have hdData : d ∣ m ∧ n - n.sqrt < d ∧ d ≤ n :=
    (mem_nearDivisors hm).mp hdNear
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdData.1 hm
  let s := n - d
  have hsuccessLower' :
      1 - delta ≤ residualOrderProbability s d m := by
    simpa [s, delta, T] using hsuccessLower
  have hsuccessHalf :
      1 / 2 < residualOrderProbability s d m := by
    linarith
  have hsuccessPos : 0 < residualOrderProbability s d m :=
    (by norm_num : (0 : ℚ) < 1 / 2).trans hsuccessHalf
  obtain ⟨σ, hσ⟩ :=
    exists_residual_witness_of_probability_pos hsuccessPos
  have hlcm : Nat.lcmUpto s ∣ d := by
    by_cases hs0 : s = 0
    · rw [hs0, Nat.lcmUpto]
      simp
    · have hs : 0 < s := Nat.pos_of_ne_zero hs0
      have hresidualBound :
          residualOrderProbability s d m ≤ (T : ℚ) / s := by
        dsimp only [T]
        simpa only [divisorCount] using
          (residualOrderProbability_le_divisors_card_div
            (j := d) hs hm)
      have hsRatio : (s : ℚ) / 2 < T := by
        have hcomb : (1 / 2 : ℚ) < (T : ℚ) / s :=
          hsuccessHalf.trans_le hresidualBound
        rw [lt_div_iff₀ (by exact_mod_cast hs : (0 : ℚ) < s)] at hcomb
        linarith
      have hslt : s < 2 * T := by exact_mod_cast (by linarith : (s : ℚ) < 2 * T)
      have hsle : s ≤ 2 * T := hslt.le
      have hnatS : s * T ^ 2 < n.sqrt := by
        calc
          s * T ^ 2 ≤ (2 * T) * T ^ 2 := Nat.mul_le_mul_right _ hsle
          _ = 2 * T ^ 3 := by ring
          _ < n.sqrt := by simpa [T] using hcube
      have hsmallS : delta < 1 / (s : ℚ) := by
        dsimp [delta]
        rw [div_lt_div_iff₀
          (by exact_mod_cast hsqrt : (0 : ℚ) < n.sqrt)
          (by exact_mod_cast hs : (0 : ℚ) < s)]
        exact_mod_cast (by simpa [Nat.mul_comm] using hnatS)
      have hsmallConst : delta < 7 / 16 :=
        hdeltaFinite.trans (by norm_num)
      have hfailure : residualFailureWeight s d m ≤ delta := by
        have htotal := residualSuccessWeight_add_failureWeight s d m
        rw [residualSuccessWeight_eq_residualOrderProbability] at htotal
        linarith
      exact lcmUpto_dvd_of_residualFailureWeight_le hs hdpos.ne' delta
        hfailure hsmallS hsmallConst hdeltaFinite
  change Nat.lcmUpto (n - d) ∣ d at hlcm
  change Equiv.Perm (Fin (n - d)) at σ
  change Nat.lcm (orderOf σ) d = m at hσ
  have hresult := eq_and_bekerCandidate_of_residual_witness hdpos hlcm σ hσ
  refine ⟨?_, hresult.2⟩
  rw [hresult.1]
  exact hdData.2.2

/-- The eventual structural theorem, factored through the only global
analytic input: anticoncentration for orders satisfying `n⁴ ≤ m³`. -/
theorem eventually_orderProbability_ge_one_div_imp_bekerCandidate_of_large_order_cutoff
    (hlarge : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      n ^ 4 ≤ m ^ 3 → orderProbability n m < (1 : ℝ) / n) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      (1 : ℝ) / n ≤ orderProbability n m →
        m ≤ n ∧ BekerCandidate n m := by
  filter_upwards [hlarge, eventually_gt_atTop 4096,
      eventually_const_mul_divisorCount_sq_lt_sqrt 2,
      eventually_const_mul_divisorCount_sq_lt_sqrt (225 : ℕ).factorial,
      eventually_const_mul_divisorCount_pow_lt_sqrt 2 3 (by norm_num)]
      with n hlargeN hnLarge hhalfN hfiniteN hcubeN
  intro m hthresholdReal
  have hn : 0 < n := by omega
  have hcount : (n - 1).factorial ≤ orderCount n m :=
    (one_div_le_orderProbability_iff hn).1 hthresholdReal
  have hcountPos : 0 < orderCount n m :=
    (Nat.factorial_pos (n - 1)).trans_le hcount
  have hm : 0 < m :=
    possibleOrder_pos (orderCount_pos_iff_mem_possibleOrders.mp hcountPos)
  have hmCube : m ^ 3 ≤ n ^ 4 := by
    by_contra hnot
    have hlargeOrder : n ^ 4 ≤ m ^ 3 := by omega
    exact (not_lt_of_ge hthresholdReal) (hlargeN m hlargeOrder)
  exact threshold_structure_of_cube_le_fourth hn hm hmCube hnLarge
    (one_div_le_orderRationalProbability_of_orderProbability hn hthresholdReal)
    (hhalfN m hm hmCube) (hfiniteN m hm hmCube) (hcubeN m hm hmCube)

/-! ## Beker's unconditional structural and asymptotic theorems -/

theorem eventually_orderProbability_ge_one_div_imp_bekerCandidate :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      (1 : ℝ) / n ≤ orderProbability n m →
        m ≤ n ∧ BekerCandidate n m :=
  eventually_orderProbability_ge_one_div_imp_bekerCandidate_of_large_order_cutoff
    eventually_orderProbability_lt_inv_of_fourth_le_cube

end

/-! ### Upstream module `ErdosProblems/Erdos1161/ResolutionGlue.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Final logical and asymptotic glue for Erdős Problem 1161

This file contains no analytic input.  Its hypotheses isolate the two deep
outputs of the preceding development: the eventual structural theorem and
the uniform local expansion.  The results below turn those outputs into the
unique-mode statement, the two asymptotic formulations, and the integer
threshold formulation used in the final theorem.
-/

open _root_.Filter _root_.Asymptotics

/-- The unconditional local input, under the stable name used by the public
resolution theorem. -/
theorem uniform_local_expansion :
    HasUniformLocalExpansion orderProbability :=
  orderProbability_hasUniformLocalExpansion

/-- The exact interface required from the global structural argument. -/
def HasEventualThresholdStructure : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
    (1 : ℝ) / n ≤ orderProbability n m →
      m ≤ n ∧ BekerCandidate n m

/-- The unconditional global input, under the stable name used by the public
resolution theorem. -/
theorem eventual_threshold_structure : HasEventualThresholdStructure :=
  eventually_orderProbability_ge_one_div_imp_bekerCandidate

/-- The global threshold theorem and the local expansion force the unique
mode to be the complement of the greatest admissible remainder. -/
theorem eventually_isMode_iff_eq_sub_largest_of_inputs
    (hstruct : HasEventualThresholdStructure)
    (hlocal : HasUniformLocalExpansion orderProbability) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      IsMode n m ↔ m = n - largestAdmissibleRemainder n := by
  have hstrict :=
    eventually_strictOn_admissible_of_hasUniformLocalExpansion hlocal
  filter_upwards [hstruct, hstrict, eventually_gt_atTop 0] with n hnstruct hnstrict hn
  let R := largestAdmissibleRemainder n
  let target := n - R
  have hRmem : R ∈ admissibleRemainders n := by
    simpa [R] using largestAdmissibleRemainder_mem hn
  have hRlt : R < n := (mem_admissibleRemainders_iff.mp hRmem).1
  have hRdvd : Nat.lcmUpto R ∣ n - R :=
    (mem_admissibleRemainders_iff.mp hRmem).2
  have mode_eq_target : ∀ q : ℕ, IsMode n q → q = target := by
    intro q hq
    have hthreshold : (1 : ℝ) / n ≤ orderProbability n q :=
      (one_div_le_orderProbability_iff hn).2 <|
        (pred_factorial_le_orderCount_self hn).trans (hq n)
    obtain ⟨hqn, hqcand⟩ := hnstruct q hthreshold
    let r := n - q
    have hrmem : r ∈ admissibleRemainders n := by
      simpa [r] using
        (bekerCandidate_iff_sub_mem_admissibleRemainders hqn).mp hqcand
    have hrlt : r < n := (mem_admissibleRemainders_iff.mp hrmem).1
    have hrdvd : Nat.lcmUpto r ∣ n - r :=
      (mem_admissibleRemainders_iff.mp hrmem).2
    have hrle : r ≤ R := by
      simpa [R] using admissibleRemainder_le_largest hrmem
    have hre : r = R := by
      apply le_antisymm hrle
      by_contra hnot
      have hrR : r < R := by omega
      have hprob_lt : orderProbability n q < orderProbability n target := by
        have h := hnstrict r R hrR hRlt hrdvd hRdvd
        simpa [r, R, target, Nat.sub_sub_self hqn] using h
      have hprob_ge : orderProbability n target ≤ orderProbability n q := by
        unfold orderProbability
        exact div_le_div_of_nonneg_right
          (by exact_mod_cast hq target) (Nat.cast_nonneg _)
      exact (not_lt_of_ge hprob_ge) hprob_lt
    calc
      q = n - r := (Nat.sub_sub_self hqn).symm
      _ = target := by simp [hre, target, R]
  have htarget : IsMode n target := by
    obtain ⟨q, hq⟩ := exists_isMode n
    simpa [mode_eq_target q hq] using hq
  intro m
  constructor
  · intro hm
    simpa [target] using mode_eq_target m hm
  · intro hm
    simpa [target, hm] using htarget

/-- Equivalent formulation of the unique mode as the least positive integer
satisfying Beker's least-common-multiple condition. -/
theorem eventually_isMode_iff_isLeast_bekerCandidate_of_inputs
    (hstruct : HasEventualThresholdStructure)
    (hlocal : HasUniformLocalExpansion orderProbability) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      IsMode n m ↔ IsLeast {k : ℕ | BekerCandidate n k} m := by
  filter_upwards [eventually_isMode_iff_eq_sub_largest_of_inputs hstruct hlocal,
    eventually_gt_atTop 0] with n hnmode hn m
  rw [hnmode m,
    isLeast_bekerCandidate_iff_eq_sub_largestAdmissibleRemainder hn]

/-- The real threshold theorem implies the exact factorial-count version. -/
theorem eventually_orderCount_ge_pred_factorial_imp_bekerCandidate_of_structure
    (hstruct : HasEventualThresholdStructure) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      (n - 1).factorial ≤ orderCount n m →
        m ≤ n ∧ BekerCandidate n m := by
  filter_upwards [hstruct, eventually_gt_atTop 0] with n hnstruct hn m hm
  exact hnstruct m ((one_div_le_orderProbability_iff hn).2 hm)

/-- The local expansion at the greatest admissible remainder has main term
`1 / (n - max K_n)`, and its error is little-o of that main term.  Together
with `n - max K_n ~ n`, this gives the probability asymptotic. -/
theorem selectedOrderProbability_isEquivalent_one_div
    (hlocal : HasUniformLocalExpansion orderProbability) :
    (fun n : ℕ ↦
      orderProbability n (n - largestAdmissibleRemainder n)) ~[atTop]
      (fun n : ℕ ↦ (1 : ℝ) / n) := by
  rcases hlocal with ⟨e, he_nonneg, he_scaled, he_bound⟩
  let m : ℕ → ℕ := fun n ↦ n - largestAdmissibleRemainder n
  let main : ℕ → ℝ := fun n ↦ (1 : ℝ) / (m n : ℝ)
  let err : ℕ → ℝ := fun n ↦
    orderProbability n (m n) - main n
  have hm_equiv : (fun n : ℕ ↦ (m n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
    simpa [m] using sub_largestAdmissibleRemainder_isEquivalent
  have hmain_equiv : main ~[atTop] (fun n : ℕ ↦ (1 : ℝ) / n) := by
    have hinv := hm_equiv.inv
    change (fun n : ℕ ↦ ((m n : ℝ))⁻¹) ~[atTop]
      (fun n : ℕ ↦ ((n : ℝ))⁻¹) at hinv
    simpa only [main, one_div] using hinv
  have hmain_zero : Tendsto main atTop (nhds 0) :=
    hmain_equiv.tendsto_nhds_iff.mpr
      tendsto_one_div_atTop_nhds_zero_nat
  have hm_pos : ∀ᶠ n : ℕ in atTop, 0 < m n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    simpa [m] using Nat.sub_pos_of_lt
      (largestAdmissibleRemainder_lt hn)
  have hRbound : ∀ᶠ n : ℕ in atTop,
      |orderProbability n (m n) -
        localMainTerm n (largestAdmissibleRemainder n)| ≤ e n := by
    filter_upwards [he_bound, eventually_gt_atTop 0] with n hnexp hn
    have hRmem := largestAdmissibleRemainder_mem hn
    have hRdata := mem_admissibleRemainders_iff.mp hRmem
    simpa [m] using hnexp (largestAdmissibleRemainder n)
      hRdata.1 hRdata.2
  have herr_norm_bound : ∀ᶠ n : ℕ in atTop,
      |err n * (m n : ℝ)| ≤
        (n : ℝ) ^ 2 * e n + main n := by
    filter_upwards [hRbound, hm_pos, eventually_gt_atTop 0] with n hnerr hmpos hn
    have hRlt := largestAdmissibleRemainder_lt hn
    have hmleNat : m n ≤ n := by simp [m]
    have hmle : (m n : ℝ) ≤ n := by exact_mod_cast hmleNat
    have hnleSq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have heta_nonneg :
        0 ≤ halfCycleCorrection n (largestAdmissibleRemainder n) :=
      halfCycleCorrection_nonneg _ _
    have heta_le :
        halfCycleCorrection n (largestAdmissibleRemainder n) ≤
          1 / (m n : ℝ) ^ 2 := by
      by_cases hsmall : largestAdmissibleRemainder n ≤ 1
      · rw [halfCycleCorrection_of_le_one hsmall]
        positivity
      · have htwo : 2 ≤ largestAdmissibleRemainder n := by omega
        simpa [m] using
          (halfCycleCorrection_le_inv_sq (n := n) htwo)
    have habs_err :
        |err n| ≤ e n +
          halfCycleCorrection n (largestAdmissibleRemainder n) := by
      have htriangle := abs_add_le
        (orderProbability n (m n) -
          localMainTerm n (largestAdmissibleRemainder n))
        (halfCycleCorrection n (largestAdmissibleRemainder n))
      have hid : err n =
          (orderProbability n (m n) -
            localMainTerm n (largestAdmissibleRemainder n)) +
          halfCycleCorrection n (largestAdmissibleRemainder n) := by
        simp only [err, main, localMainTerm, m]
        ring
      rw [hid]
      calc
        |(orderProbability n (m n) -
              localMainTerm n (largestAdmissibleRemainder n)) +
            halfCycleCorrection n (largestAdmissibleRemainder n)|
            ≤ |orderProbability n (m n) -
                localMainTerm n (largestAdmissibleRemainder n)| +
              |halfCycleCorrection n (largestAdmissibleRemainder n)| :=
              htriangle
        _ = |orderProbability n (m n) -
                localMainTerm n (largestAdmissibleRemainder n)| +
              halfCycleCorrection n (largestAdmissibleRemainder n) := by
              rw [abs_of_nonneg heta_nonneg]
        _ ≤ e n + halfCycleCorrection n
              (largestAdmissibleRemainder n) := add_le_add hnerr le_rfl
    have he_mul : e n * (m n : ℝ) ≤ (n : ℝ) ^ 2 * e n := by
      have hem : e n * (m n : ℝ) ≤ e n * n :=
        mul_le_mul_of_nonneg_left hmle (he_nonneg n)
      calc
        e n * (m n : ℝ) ≤ e n * n := hem
        _ ≤ e n * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hnleSq (he_nonneg n)
        _ = (n : ℝ) ^ 2 * e n := by ring
    have heta_mul :
        halfCycleCorrection n (largestAdmissibleRemainder n) * (m n : ℝ) ≤
          main n := by
      calc
        halfCycleCorrection n (largestAdmissibleRemainder n) * (m n : ℝ)
            ≤ (1 / (m n : ℝ) ^ 2) * (m n : ℝ) :=
              mul_le_mul_of_nonneg_right heta_le (by positivity)
        _ = main n := by
          simp only [main]
          field_simp
    rw [abs_mul,
      abs_of_pos (show (0 : ℝ) < (m n : ℝ) by exact_mod_cast hmpos)]
    calc
      |err n| * (m n : ℝ) ≤
          (e n + halfCycleCorrection n
            (largestAdmissibleRemainder n)) * (m n : ℝ) :=
        mul_le_mul_of_nonneg_right habs_err (by positivity)
      _ = e n * (m n : ℝ) +
          halfCycleCorrection n (largestAdmissibleRemainder n) * (m n : ℝ) :=
        by ring
      _ ≤ (n : ℝ) ^ 2 * e n + main n := add_le_add he_mul heta_mul
  have hupper_zero : Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ 2 * e n + main n) atTop (nhds 0) := by
    simpa using he_scaled.add hmain_zero
  have herr_mul_zero : Tendsto (fun n : ℕ ↦ err n * (m n : ℝ))
      atTop (nhds 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero'
      (Filter.Eventually.of_forall fun n ↦ abs_nonneg _)
      herr_norm_bound hupper_zero
  have herr_littleO : err =o[atTop] main := by
    have hmain_zero_imp : ∀ᶠ n : ℕ in atTop,
        main n = 0 → err n = 0 := by
      filter_upwards [hm_pos] with n hn hzero
      simp [main, hn.ne'] at hzero
    rw [isLittleO_iff_tendsto' hmain_zero_imp]
    apply herr_mul_zero.congr'
    filter_upwards [hm_pos] with n hn
    simp [main, div_eq_mul_inv]
  have hp_main : (fun n : ℕ ↦ orderProbability n (m n)) ~[atTop] main := by
    apply (IsEquivalent.refl : main ~[atTop] main).add_isLittleO herr_littleO
      |>.congr_left
    filter_upwards [] with n
    simp [err]
  simpa [m] using hp_main.trans hmain_equiv

/-- Once the structural theorem identifies the mode, the selected-order
asymptotic is exactly the asymptotic of the maximum probability. -/
theorem maxOrderProbability_isEquivalent_of_inputs
    (hstruct : HasEventualThresholdStructure)
    (hlocal : HasUniformLocalExpansion orderProbability) :
    (fun n : ℕ ↦ maxOrderProbability n) ~[atTop]
      (fun n : ℕ ↦ (1 : ℝ) / n) := by
  have hselected := selectedOrderProbability_isEquivalent_one_div hlocal
  apply hselected.congr_left
  filter_upwards [eventually_isMode_iff_eq_sub_largest_of_inputs hstruct hlocal]
    with n hnmode
  exact (maxOrderProbability_eq_orderProbability_of_isMode
    ((hnmode (n - largestAdmissibleRemainder n)).2 rfl)).symm

/-- Count form of the maximum asymptotic. -/
theorem maxOrderCount_isEquivalent_pred_factorial_of_inputs
    (hstruct : HasEventualThresholdStructure)
    (hlocal : HasUniformLocalExpansion orderProbability) :
    (fun n : ℕ ↦ (maxOrderCount n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ ((n - 1).factorial : ℝ)) :=
  maxOrderCount_isEquivalent_pred_factorial_of_probability
    (maxOrderProbability_isEquivalent_of_inputs hstruct hlocal)

/-- The three components consumed verbatim by the public resolution theorem.
Keeping this theorem parametrized makes the logical assembly independently
checkable while the two analytic inputs are proved in their dedicated files. -/
theorem resolution_components_of_inputs
    (hstruct : HasEventualThresholdStructure)
    (hlocal : HasUniformLocalExpansion orderProbability) :
    ((fun n : ℕ ↦ (maxOrderCount n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ ((n - 1).factorial : ℝ))) ∧
    (∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      (n - 1).factorial ≤ orderCount n m →
        m ≤ n ∧ BekerCandidate n m) ∧
    (∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      IsMode n m ↔ IsLeast {k : ℕ | BekerCandidate n k} m) := by
  exact ⟨maxOrderCount_isEquivalent_pred_factorial_of_inputs hstruct hlocal,
    eventually_orderCount_ge_pred_factorial_imp_bekerCandidate_of_structure
      hstruct,
    eventually_isMode_iff_isLeast_bekerCandidate_of_inputs hstruct hlocal⟩

end

/-! ### Upstream module `ErdosProblems/Erdos1161.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
This is a Lean formalization of a solution to Erdős Problem 1161.
https://www.erdosproblems.com/forum/thread/1161

Informal authors:
- Adrian Beker

Formal authors:
- Codex
- GPT-5.6 Sol

URLs:
- https://github.com/plby/lean-proofs/blob/main/ErdosProblems/Erdos1161.md
-/

/-!
# Erdős Problem 1161

For `n m : ℕ`, `orderCount n m` is the number of permutations in `Sₙ`
whose order is exactly `m`.  Beker proved that its largest fiber is
asymptotic to `(n - 1)!`, that every fiber at least this large eventually
satisfies the least-common-multiple condition, and that the eventual unique
mode is the least positive integer satisfying that condition.

The last clause corrects a transcription error on the local Erdős Problems
page: the source theorem characterizes equality with the *maximum fiber*, not
equality with `(n - 1)!`.  The detailed mathematical reconstruction and the
correspondence with the formal lemmas are in `tex/1161.tex`.
-/

open _root_.Filter _root_.Asymptotics

/-- Beker's resolution of Erdős Problem 1161.

The three clauses say, respectively:

* the maximum number of permutations of any one order is asymptotic to
  `(n - 1)!`;
* eventually, a fiber of size at least `(n - 1)!` has `m ≤ n` and satisfies
  `lcm(1, …, n - m) ∣ m`;
* eventually, `m` is a modal order exactly when it is the least positive
  integer satisfying that divisibility condition.
-/
theorem erdos_1161 :
    ((fun n : ℕ ↦ (maxOrderCount n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ ((n - 1).factorial : ℝ))) ∧
    (∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      (n - 1).factorial ≤ orderCount n m →
        m ≤ n ∧ BekerCandidate n m) ∧
    (∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      IsMode n m ↔ IsLeast {k : ℕ | BekerCandidate n k} m) := by
  exact resolution_components_of_inputs
    eventual_threshold_structure uniform_local_expansion

end

#print axioms erdos_1161
-- 'Erdos1161.erdos_1161' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos1161
