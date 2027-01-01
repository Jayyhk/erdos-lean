import Mathlib

namespace Erdos320

/-
# Erdős Problem 320

Let $S(N)$ count the number of distinct sums of the form $\sum_{n\in A}\frac{1}{n}$ for $A\subseteq
\{1,\ldots,N\}$. Estimate $S(N)$.

`erdos_320` proves that
\[\log S(N)\asymp \frac{N}{\log N}\prod_{j=3}^{k}\log_jN,\]
where $\log_j$ is the $j$-fold iterated logarithm and $k$ is the least with $\log_kN<e$.

Formalised by Tyler Wildberger in `TWildberger/erdos-320-egyptian-subsums` (`Solution.lean`); the 9
modules forming its import closure are flattened here in dependency order, with the `module` and
`public` keywords removed. The private definitions of the real operations, which the module system
hides upstream, are made irreducible at the top. One proof step was made more explicit for the same
reason. No mathematical content is changed.

Declarations that `erdos_320` does not depend on have been removed.
-/
-- Lean's module system hides Mathlib's private definitions of the operations on `ℝ` from upstream's
-- files. This file is not a module, so they are made irreducible instead.
open private Real.zero Real.one Real.add Real.neg Real.mul Real.inv'
  Real.lt Real.le Real.sup Real.inf from Mathlib.Basic.Real.Basic
attribute [local irreducible] Real.zero Real.one Real.add Real.neg Real.mul Real.inv'
  Real.lt Real.le Real.sup Real.inf

/-! ### Upstream module `Erdos320Proofs/Basic.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Basic Properties of `S`, `depth`, Iterated Logarithms, and the Doubling Set `U`

Provides:
- `Erdos320Proofs.S_def`, `depth_def`, `answer_def` (matching `Erdos320` in `Challenge.lean` /
  `Solution.lean` identically).
- Iterated logarithm & exponential tower (`expTower`) lemmas, including exact `depth` identities
  and `∑ j ∈ Icc 3 (depth N), (log^[j] N)⁻¹ ≤ 2`.
- BGMS25 [arXiv:2509.10030] Lemmas 0C, 1C, 2C, and the lower-inclusion half of Lemma 4C (`U(100)`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

section

open _root_.Filter _root_.Real
open _root_.Nat hiding log
open scoped _root_.Finset BigOperators

namespace Erdos320Proofs

/-! ## Core definitions (mirrored verbatim with `Erdos320`) -/

def S (N : ℕ) : ℕ :=
  #((Finset.Icc 1 N).powerset.image fun A : Finset ℕ ↦ ∑ n ∈ A, (1 : ℚ) / n)

noncomputable def depth (N : ℕ) : ℕ :=
  sInf {k : ℕ | log^[k] N < exp 1}

noncomputable def answer (N : ℕ) : ℝ :=
  N / log N * ∏ j ∈ Finset.Icc 3 (depth N), log^[j] N

/-! ## Exponential tower `e_k` and iterated logarithms -/

/-- `expTower 0 = 1` and `expTower (k + 1) = exp (expTower k)`. -/
noncomputable def expTower : ℕ → ℝ
  | 0 => 1
  | k + 1 => exp (expTower k)

@[simp] lemma expTower_zero : expTower 0 = 1 := rfl
@[simp] lemma expTower_succ (k : ℕ) : expTower (k + 1) = exp (expTower k) := rfl

lemma expTower_pos (k : ℕ) : 0 < expTower k := by
  induction k with
  | zero => exact zero_lt_one
  | succ k _ => exact Real.exp_pos _

lemma expTower_ge_one (k : ℕ) : 1 ≤ expTower k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact Real.one_le_exp (by linarith)

lemma two_mul_le_exp {t : ℝ} (ht : 1 ≤ t) : 2 * t ≤ exp t := by
  have h := Real.sum_le_exp_of_nonneg (x := t) (by linarith) 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  nlinarith

lemma two_pow_le_expTower (k : ℕ) : (2 : ℝ) ^ k ≤ expTower k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k by ring, expTower_succ]
    calc (2 : ℝ) * 2 ^ k ≤ 2 * expTower k := by linarith
      _ ≤ exp (expTower k) := two_mul_le_exp (expTower_ge_one k)

lemma expTower_strictMono : StrictMono expTower := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rw [expTower_succ]
  have := two_mul_le_exp (expTower_ge_one k)
  linarith [expTower_pos k]

lemma log_expTower_succ (k : ℕ) : log (expTower (k + 1)) = expTower k := by
  rw [expTower_succ, Real.log_exp]

lemma log_iter_succ (k : ℕ) (x : ℝ) : log^[k + 1] x = log^[k] (log x) :=
  Function.iterate_succ_apply log k x

lemma log_iter_succ' (k : ℕ) (x : ℝ) : log^[k + 1] x = log (log^[k] x) :=
  Function.iterate_succ_apply' log k x

lemma log_iter_expTower_eq {k j : ℕ} (hjk : j ≤ k) :
    log^[j] (expTower k) = expTower (k - j) := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [log_iter_succ, log_expTower_succ, ih (by omega)]
      simp

lemma log_iter_expTower_self (k : ℕ) : log^[k] (expTower k) = 1 := by
  simpa using log_iter_expTower_eq (le_refl k)

lemma log_iter_mono_of_ge {k : ℕ} {x y : ℝ} (hxy : x ≤ y)
    (hx : ∀ i < k, 0 < log^[i] x) : log^[k] x ≤ log^[k] y := by
  induction k generalizing x y with
  | zero => simpa using hxy
  | succ k ih =>
    have h0 : 0 < x := by simpa using hx 0 (Nat.zero_lt_succ k)
    have hlog : log x ≤ log y := Real.log_le_log h0 hxy
    rw [log_iter_succ, log_iter_succ]
    exact ih hlog (fun i hi => by simpa [log_iter_succ] using hx (i + 1) (by omega))

lemma expTower_le_iff_le_log_iter {k : ℕ} {x : ℝ} :
    expTower k ≤ x ↔ ∀ i ≤ k, 1 ≤ log^[i] x := by
  constructor
  · intro hx i hi
    have hpos : ∀ j < i, 0 < log^[j] (expTower k) := fun j hj => by
      rw [log_iter_expTower_eq (by omega)]; exact expTower_pos _
    have hle := log_iter_mono_of_ge hx hpos
    rw [log_iter_expTower_eq (by omega)] at hle
    exact (expTower_ge_one _).trans hle
  · intro h
    induction k generalizing x with
    | zero => simpa using h 0 (le_refl 0)
    | succ k ih =>
      have hlog : expTower k ≤ log x := ih (fun i hi => by
        simpa [log_iter_succ] using h (i + 1) (by omega))
      have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one (by simpa using h 0 (Nat.zero_le _))
      calc expTower (k + 1) = exp (expTower k) := rfl
        _ ≤ exp (log x) := Real.exp_le_exp.mpr hlog
        _ = x := Real.exp_log hx0

lemma depth_set_nonempty (x : ℝ) : {k : ℕ | log^[k] x < exp 1}.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hall : ∀ k : ℕ, exp 1 ≤ log^[k] x := fun k => by
    have hk : k ∉ {j : ℕ | log^[j] x < exp 1} := by simp [h]
    exact not_lt.mp hk
  have htower : ∀ k : ℕ, expTower k ≤ x := fun k =>
    expTower_le_iff_le_log_iter.mpr fun i _ =>
      (Real.one_le_exp (by norm_num)).trans (hall i)
  obtain ⟨k, hk⟩ := exists_nat_gt x
  have : (k : ℝ) < expTower k := by
    calc (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
      _ ≤ expTower k := two_pow_le_expTower k
  linarith [htower k]

/-- Real-valued depth matching `Erdos320.depth` on natural numbers. -/
noncomputable def rdepth (x : ℝ) : ℕ :=
  sInf {k : ℕ | log^[k] x < exp 1}

lemma depth_eq_rdepth (N : ℕ) : depth N = rdepth (N : ℝ) := rfl

lemma rdepth_spec (x : ℝ) : log^[rdepth x] x < exp 1 :=
  Nat.sInf_mem (depth_set_nonempty x)

lemma le_log_iter_of_lt_rdepth {x : ℝ} {j : ℕ} (hj : j < rdepth x) :
    exp 1 ≤ log^[j] x := by
  by_contra h
  push Not at h
  have : rdepth x ≤ j := Nat.sInf_le h
  omega

lemma rdepth_eq_iff {x : ℝ} {k : ℕ} :
    rdepth x = k ↔ log^[k] x < exp 1 ∧ ∀ j < k, exp 1 ≤ log^[j] x := by
  constructor
  · intro h
    subst h
    exact ⟨rdepth_spec x, fun j hj => le_log_iter_of_lt_rdepth hj⟩
  · rintro ⟨hlt, hge⟩
    refine le_antisymm (Nat.sInf_le hlt) ?_
    by_contra h
    push Not at h
    have := hge (rdepth x) h
    linarith [rdepth_spec x]

lemma one_le_log_iter_of_le_rdepth {x : ℝ} (hx : 1 ≤ x) {j : ℕ} (hj : j ≤ rdepth x) :
    1 ≤ log^[j] x := by
  cases j with
  | zero => simpa using hx
  | succ j =>
    rw [log_iter_succ']
    have hge := le_log_iter_of_lt_rdepth (Nat.lt_of_succ_le hj)
    calc (1 : ℝ) = log (exp 1) := (Real.log_exp 1).symm
      _ ≤ log (log^[j] x) := Real.log_le_log (Real.exp_pos 1) hge

lemma rdepth_log_add_one {x : ℝ} (hx : exp 1 ≤ x) :
    rdepth (log x) + 1 = rdepth x := by
  symm
  rw [rdepth_eq_iff]
  refine ⟨?_, ?_⟩
  · rw [log_iter_succ]; exact rdepth_spec (log x)
  · intro j hj
    cases j with
    | zero => simpa using hx
    | succ j =>
      rw [log_iter_succ]
      exact le_log_iter_of_lt_rdepth (by omega)

lemma rdepth_ge_of_expTower_le {x : ℝ} {k : ℕ} (hx : expTower (k + 1) ≤ x) :
    k + 1 ≤ rdepth x := by
  by_contra h
  push Not at h
  have h1 := rdepth_spec x
  have h2 := expTower_le_iff_le_log_iter.mp hx
  have h3 : log^[rdepth x] (expTower (k + 1)) ≤ log^[rdepth x] x :=
    log_iter_mono_of_ge hx (fun i hi => by
      rw [log_iter_expTower_eq (by omega)]; exact expTower_pos _)
  rw [log_iter_expTower_eq (by omega)] at h3
  have h4 : expTower 1 ≤ expTower (k + 1 - rdepth x) :=
    expTower_strictMono.monotone (by omega)
  simp only [expTower_succ, expTower_zero] at h4
  linarith

lemma sum_inv_log_iter_le_two {x : ℝ} (hx : 1 ≤ x) :
    ∑ j ∈ Finset.Icc 3 (rdepth x), (log^[j] x)⁻¹ ≤ 2 := by
  set d := rdepth x
  by_cases hd : d < 3
  · rw [Finset.Icc_eq_empty (by omega)]; norm_num
  have hpow : ∀ r : ℕ, r ≤ d - 3 → (2 : ℝ) ^ r ≤ log^[d - r] x := by
    intro r hr
    induction r with
    | zero =>
      simpa using one_le_log_iter_of_le_rdepth hx (by omega : d ≤ d)
    | succ r ih =>
      have hstep : log^[d - r] x = log (log^[d - (r + 1)] x) := by
        rw [show d - r = (d - (r + 1)) + 1 by omega, log_iter_succ']
      have hpos : 0 < log^[d - (r + 1)] x :=
        lt_of_lt_of_le zero_lt_one (one_le_log_iter_of_le_rdepth hx (by omega))
      have heq : log^[d - (r + 1)] x = exp (log^[d - r] x) := by
        rw [hstep, Real.exp_log hpos]
      rw [heq, _root_.pow_succ']
      have hih := ih (by omega)
      calc (2 : ℝ) * 2 ^ r ≤ 2 * log^[d - r] x := by linarith
        _ ≤ exp (log^[d - r] x) := two_mul_le_exp (one_le_log_iter_of_le_rdepth hx (by omega))
  calc ∑ j ∈ Finset.Icc 3 d, (log^[j] x)⁻¹
      ≤ ∑ j ∈ Finset.Icc 3 d, ((2 : ℝ)⁻¹) ^ (d - j) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' := Finset.mem_Icc.mp hj
        have h := hpow (d - j) (by omega)
        rw [show d - (d - j) = j by omega] at h
        rw [inv_pow]
        exact inv_anti₀ (by positivity) h
    _ = ∑ r ∈ Finset.range (d - 3 + 1), ((2 : ℝ)⁻¹) ^ r := by
        refine Finset.sum_bij (fun j _ => d - j) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega
        · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
        · intro r hr; simp only [Finset.mem_range] at hr
          exact ⟨d - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j _; rfl
    _ ≤ 2 := by
        have hgeom := geom_sum_eq (x := (2 : ℝ)⁻¹) (by norm_num) (d - 3 + 1)
        rw [hgeom]
        have : 0 ≤ ((2 : ℝ)⁻¹) ^ (d - 3 + 1) := by positivity
        have hval : ((2 : ℝ)⁻¹ ^ (d - 3 + 1) - 1) / ((2 : ℝ)⁻¹ - 1) =
            2 - 2 * (2 : ℝ)⁻¹ ^ (d - 3 + 1) := by ring
        linarith

lemma expTower_prod_ge_one {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ ∏ j ∈ Finset.Icc 3 (rdepth x), log^[j] x := by
  have h : ∀ s : Finset ℕ, (∀ j ∈ s, 1 ≤ log^[j] x) → 1 ≤ ∏ j ∈ s, log^[j] x := by
    intro s hs
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons]
      have ha1 := hs a (Finset.mem_cons_self _ _)
      have hs1 := ih fun j hj => hs j (Finset.mem_cons_of_mem hj)
      nlinarith
  exact h _ fun j hj => one_le_log_iter_of_le_rdepth hx (Finset.mem_Icc.mp hj).2

lemma log_iter_nonneg_of_ge_one {k : ℕ} {x : ℝ} (hx : expTower k ≤ x) {i : ℕ} (hi : i ≤ k) :
    1 ≤ log^[i] x :=
  (expTower_le_iff_le_log_iter.mp hx) i hi

/-! ## Basic properties of `S(N)` -/

/-- The finite set of Egyptian fraction subsums of `{1, ..., N}`. -/
def E (N : ℕ) : Finset ℚ :=
  (Finset.Icc 1 N).powerset.image fun A : Finset ℕ ↦ ∑ n ∈ A, (1 : ℚ) / n

lemma S_eq_card_E (N : ℕ) : S N = #(E N) := rfl

lemma S_zero : S 0 = 1 := by
  simp [S]

lemma zero_mem_E (N : ℕ) : (0 : ℚ) ∈ E N := by
  refine Finset.mem_image.mpr ⟨∅, by simp, by simp⟩

lemma S_pos (N : ℕ) : 0 < S N :=
  Finset.card_pos.mpr ⟨0, zero_mem_E N⟩

lemma E_mono : Monotone E := by
  intro m n hmn
  refine Finset.image_subset_image (Finset.powerset_mono.mpr ?_)
  exact Finset.Icc_subset_Icc_right hmn

lemma S_mono : Monotone S :=
  fun _ _ hmn => Finset.card_le_card (E_mono hmn)

lemma log_S_nonneg (N : ℕ) : 0 ≤ Real.log (S N) :=
  Real.log_nonneg (Nat.one_le_cast.mpr (S_pos N))

lemma log_S_mono : Monotone (fun N => Real.log (S N)) :=
  fun _ _ hmn => Real.log_le_log (Nat.cast_pos.mpr (S_pos _)) (Nat.cast_le.mpr (S_mono hmn))

lemma E_succ (N : ℕ) :
    E (N + 1) = E N ∪ (E N).image (· + (1 : ℚ) / (N + 1)) := by
  ext q
  simp only [E, Finset.mem_union, Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨A, hA, rfl⟩
    by_cases hmem : N + 1 ∈ A
    · right
      refine ⟨∑ n ∈ A.erase (N + 1), (1 : ℚ) / n, ⟨A.erase (N + 1), ?_, rfl⟩, ?_⟩
      · intro x hx
        have hx' := Finset.mem_erase.mp hx
        have hxA := Finset.mem_Icc.mp (hA hx'.2)
        exact Finset.mem_Icc.mpr ⟨hxA.1, by omega⟩
      · have := Finset.add_sum_erase A (fun n : ℕ => (1 : ℚ) / n) hmem
        push_cast at this ⊢
        linarith
    · left
      refine ⟨A, ?_, rfl⟩
      intro x hx
      have hxA := Finset.mem_Icc.mp (hA hx)
      exact Finset.mem_Icc.mpr ⟨hxA.1, by have : x ≠ N + 1 := fun h => hmem (h ▸ hx); omega⟩
  · rintro (⟨A, hA, rfl⟩ | ⟨_, ⟨A, hA, rfl⟩, rfl⟩)
    · exact ⟨A, hA.trans (Finset.Icc_subset_Icc_right (Nat.le_succ N)), rfl⟩
    · have hnot : N + 1 ∉ A := fun h => by have := (Finset.mem_Icc.mp (hA h)).2; omega
      refine ⟨insert (N + 1) A, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxA
        · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
        · exact Finset.Icc_subset_Icc_right (Nat.le_succ N) (hA hxA)
      · rw [Finset.sum_insert hnot]; push_cast; ring

/-! ## BGMS25 doubling set `U` and Lemmas 0C, 1C, 2C, and `U(100)` -/

/-- The doubling set `U` of BGMS25 (arXiv:2509.10030, Section 2): positive integers `N` such that
`1 / N` is not representable as `∑_{n=1}^{N-1} w n / n` with `w n ∈ {-1, 0, 1}`. -/
def inU (N : ℕ) : Prop :=
  1 ≤ N ∧ ∀ w : ℕ → ℤ, (∀ n ∈ Finset.Icc 1 (N - 1), w n = -1 ∨ w n = 0 ∨ w n = 1) →
    ∑ n ∈ Finset.Icc 1 (N - 1), (w n : ℚ) / n ≠ (1 : ℚ) / N

/-- `UFin x` is `U ∩ [1, ⌊x⌋₊]`. -/
noncomputable def UFin (x : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 ⌊x⌋₊).filter inU

/-- Real cardinality `|U(x)|`. -/
noncomputable def UCard (x : ℝ) : ℕ := #(UFin x)

lemma UCard_mono : Monotone UCard := by
  intro x y hxy
  classical
  refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
  exact Finset.Icc_subset_Icc_right (Nat.floor_mono hxy)

lemma UCard_eq_UCard_floor (x : ℝ) : UCard x = UCard ⌊x⌋₊ := by
  classical
  simp [UCard, UFin]

/-- BGMS25 Lemma 0C (forward direction): `N ∈ U → S N = 2 * S (N - 1)`. -/
lemma S_eq_two_mul_of_inU {N : ℕ} (hN : inU N) : S N = 2 * S (N - 1) := by
  obtain ⟨hpos, hw⟩ := hN
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hpos
  simp only [Nat.add_sub_cancel] at hw ⊢
  rw [S_eq_card_E, S_eq_card_E, E_succ, Finset.card_union_of_disjoint, Finset.card_image_of_injective]
  · ring
  · intro a b hab; linarith
  · rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [E, Finset.mem_image, Finset.mem_powerset] at hq1 hq2
    obtain ⟨A, hA, rfl⟩ := hq1
    obtain ⟨_, ⟨B, hB, rfl⟩, heq⟩ := hq2
    let w : ℕ → ℤ := fun n => (if n ∈ A then (1 : ℤ) else 0) - (if n ∈ B then 1 else 0)
    have hmem_w : ∀ n ∈ Finset.Icc 1 m, w n = -1 ∨ w n = 0 ∨ w n = 1 := fun n _ => by
      dsimp [w]; split_ifs <;> omega
    apply hw w hmem_w
    have hsum : ∑ n ∈ Finset.Icc 1 m, (w n : ℚ) / n =
        (∑ n ∈ A, (1 : ℚ) / n) - (∑ n ∈ B, (1 : ℚ) / n) := by
      have hA' : ∑ n ∈ Finset.Icc 1 m, (if n ∈ A then (1 : ℚ) else 0) / n =
          ∑ n ∈ A, (1 : ℚ) / n := by
        rw [← Finset.sum_subset hA (by intro x _ hx; simp [hx])]
        refine Finset.sum_congr rfl fun x hx => by simp [hx]
      have hB' : ∑ n ∈ Finset.Icc 1 m, (if n ∈ B then (1 : ℚ) else 0) / n =
          ∑ n ∈ B, (1 : ℚ) / n := by
        rw [← Finset.sum_subset hB (by intro x _ hx; simp [hx])]
        refine Finset.sum_congr rfl fun x hx => by simp [hx]
      rw [← hA', ← hB', ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp [w]; push_cast; ring
    rw [hsum]; push_cast at heq ⊢; linarith

/-- BGMS25 Lemma 1C: `2 ^ |U(N)| ≤ S N`. -/
lemma two_pow_UCard_le_S (N : ℕ) : 2 ^ UCard N ≤ S N := by
  classical
  induction N with
  | zero =>
    simp [UCard, UFin, S_zero]
  | succ n ih =>
    have hsub : UFin (n + 1 : ℕ) =
        if inU (n + 1) then insert (n + 1) (UFin n) else UFin n := by
      ext k
      by_cases h : inU (n + 1) <;> simp only [h, ↓reduceIte, UFin, Nat.floor_natCast,
        Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
      · constructor
        · rintro ⟨⟨h1, h2⟩, hk⟩
          by_cases heq : k = n + 1
          · exact Or.inl heq
          · exact Or.inr ⟨⟨h1, by omega⟩, hk⟩
        · rintro (rfl | ⟨⟨h1, h2⟩, hk⟩)
          · exact ⟨⟨by omega, le_rfl⟩, h⟩
          · exact ⟨⟨h1, by omega⟩, hk⟩
      · constructor
        · rintro ⟨⟨h1, h2⟩, hk⟩
          exact ⟨⟨h1, by have : k ≠ n + 1 := fun heq => h (heq ▸ hk); omega⟩, hk⟩
        · rintro ⟨⟨h1, h2⟩, hk⟩
          exact ⟨⟨h1, by omega⟩, hk⟩
    have hnot : n + 1 ∉ UFin n := by
      simp [UFin]
    by_cases h : inU (n + 1)
    · have hcard : UCard (n + 1 : ℕ) = UCard n + 1 := by
        have hsub' : UFin ((n + 1 : ℕ) : ℝ) = insert (n + 1) (UFin n) := by simpa [h] using hsub
        unfold UCard
        rw [hsub', Finset.card_insert_of_notMem hnot]
      rw [hcard, _root_.pow_succ', S_eq_two_mul_of_inU h]
      simp only [Nat.add_sub_cancel]
      exact Nat.mul_le_mul_left 2 ih
    · have hcard : UCard (n + 1 : ℕ) = UCard n := by
        have hsub' : UFin ((n + 1 : ℕ) : ℝ) = UFin n := by simpa [h] using hsub
        unfold UCard
        rw [hsub']
      rw [hcard]
      exact ih.trans (S_mono (Nat.le_succ n))

lemma UCard_mul_log_two_le_log_S (N : ℕ) : (UCard N : ℝ) * Real.log 2 ≤ Real.log (S N) := by
  have h : ((2 ^ UCard N : ℕ) : ℝ) ≤ (S N : ℝ) := by exact_mod_cast two_pow_UCard_le_S N
  have hlog := Real.log_le_log (by positivity) h
  simpa [Real.log_pow] using hlog

lemma one_mem_U : inU 1 := by
  refine ⟨le_rfl, fun w _ => ?_⟩
  simp

/-- BGMS25 `g_m = lcm{1, ..., m} * ∑_{j=1}^m 1 / j` as a natural number. -/
def gVal (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 m, Nat.lcmUpto m / j

lemma gVal_cast_eq (m : ℕ) :
    (gVal m : ℚ) = (Nat.lcmUpto m : ℚ) * ∑ j ∈ Finset.Icc 1 m, (1 : ℚ) / j := by
  unfold gVal
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hdvd : j ∣ Nat.lcmUpto m := Finset.dvd_lcm hj
  have hjpos : (j : ℚ) ≠ 0 := by
    have := (Finset.mem_Icc.mp hj).1; positivity
  have hdiv : ((Nat.lcmUpto m / j : ℕ) : ℚ) = (Nat.lcmUpto m : ℚ) / j :=
    Nat.cast_div hdvd hjpos
  rw [hdiv]; ring

lemma gVal_one : gVal 1 = 1 := by decide
lemma gVal_two : gVal 2 = 3 := by decide
lemma gVal_three : gVal 3 = 11 := by decide
lemma gVal_four : gVal 4 = 25 := by decide
lemma gVal_five : gVal 5 = 137 := by decide

/-- A prime `p` is compatible with `m` if `p` does not divide the numerator of
`1/m - ∑_{j=1}^{m-1} w j / j` for any `w j ∈ {-1, 0, 1}`. -/
def compatible (p m : ℕ) : Prop :=
  p.Prime ∧ ∀ w : ℕ → ℤ, (∀ j ∈ Finset.Icc 1 (m - 1), w j = -1 ∨ w j = 0 ∨ w j = 1) →
    ¬ (p : ℤ) ∣ ((1 : ℚ) / m - ∑ j ∈ Finset.Icc 1 (m - 1), (w j : ℚ) / j).num

lemma compatible_of_gt_gVal {p m : ℕ} (hp : p.Prime) (hm : inU m) (hgt : gVal m < p) :
    compatible p m := by
  refine ⟨hp, fun w hw hdvd => ?_⟩
  set q : ℚ := (1 : ℚ) / m - ∑ j ∈ Finset.Icc 1 (m - 1), (w j : ℚ) / j
  have hqne : q ≠ 0 := by
    intro h0
    have := sub_eq_zero.mp h0
    exact hm.2 w hw this.symm
  have hnum_ne : q.num ≠ 0 := Rat.num_ne_zero.mpr hqne
  have hle_p : (p : ℤ) ≤ |q.num| := Int.le_of_dvd (abs_pos.mpr hnum_ne) (by
    rcases le_or_gt 0 q.num with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_neg h]; exact dvd_neg.mpr hdvd)
  have hden_dvd : (q.den : ℕ) ∣ Nat.lcmUpto m := by
    have hmul : ∃ k : ℤ, q * (Nat.lcmUpto m : ℚ) = k := by
      refine ⟨(Nat.lcmUpto m / m : ℕ) - ∑ j ∈ Finset.Icc 1 (m - 1), w j * (Nat.lcmUpto m / j : ℕ), ?_⟩
      simp only [q, sub_mul, Finset.sum_mul, Int.cast_sub, Int.cast_natCast, Int.cast_sum,
        Int.cast_mul]
      have hdm : m ∣ Nat.lcmUpto m := Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hm.1, le_rfl⟩)
      congr 1
      · have hm0 : (m : ℚ) ≠ 0 := by have := hm.1; positivity
        rw [Nat.cast_div hdm hm0]; ring
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_Icc.mp hj
        have hdj : j ∣ Nat.lcmUpto m := Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩)
        have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Nat.cast_div hdj hj0]; ring
    obtain ⟨k, hk⟩ := hmul
    have hq_eq : (q.num : ℚ) * (Nat.lcmUpto m : ℚ) = (k : ℚ) * (q.den : ℚ) := by
      calc (q.num : ℚ) * (Nat.lcmUpto m : ℚ)
          = (q * q.den) * Nat.lcmUpto m := by rw [← Rat.mul_den_eq_num]
        _ = (q * Nat.lcmUpto m) * q.den := by ring
        _ = k * q.den := by rw [hk]
    have hq_int : q.num * (Nat.lcmUpto m : ℤ) = k * (q.den : ℤ) := by exact_mod_cast hq_eq
    have hdvd_int : (q.den : ℤ) ∣ q.num * (Nat.lcmUpto m : ℤ) := ⟨k, by linarith⟩
    have hcop : IsCoprime (q.den : ℤ) q.num :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa [Int.natAbs_natCast] using q.reduced.symm)
    have := hcop.dvd_of_dvd_mul_left hdvd_int
    exact_mod_cast this
  have hnum_le : ((|q.num| : ℤ) : ℚ) ≤ (gVal m : ℚ) := by
    have hq_abs : |q| ≤ ∑ j ∈ Finset.Icc 1 m, (1 : ℚ) / j := by
      calc |q|
          ≤ |(1 : ℚ) / m| + |∑ j ∈ Finset.Icc 1 (m - 1), (w j : ℚ) / j| := abs_sub _ _
        _ ≤ (1 : ℚ) / m + ∑ j ∈ Finset.Icc 1 (m - 1), |(w j : ℚ) / j| := by
            gcongr
            · rw [abs_of_nonneg (by positivity)]
            · exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ (1 : ℚ) / m + ∑ j ∈ Finset.Icc 1 (m - 1), (1 : ℚ) / j := by
            gcongr with j hj
            rw [abs_div, abs_of_nonneg (by positivity : (0 : ℚ) ≤ j)]
            gcongr
            have := hw j hj
            rcases this with h | h | h <;> simp [h]
        _ = ∑ j ∈ Finset.Icc 1 m, (1 : ℚ) / j := by
            have hsub : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; have := hm.1; omega
            have hnot : m ∉ Finset.Icc 1 (m - 1) := by simp only [Finset.mem_Icc]; have := hm.1; omega
            rw [hsub, Finset.sum_insert hnot]
    have hden_le : (q.den : ℚ) ≤ (Nat.lcmUpto m : ℚ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.lcmUpto_pos m) hden_dvd
    have hq_num : ((|q.num| : ℤ) : ℚ) = |q| * q.den := by
      have : |q| * (q.den : ℚ) = |q * q.den| := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ q.den)]
      rw [this, Rat.mul_den_eq_num, Int.cast_abs]
    rw [hq_num, gVal_cast_eq]
    calc |q| * (q.den : ℚ) ≤ (∑ j ∈ Finset.Icc 1 m, (1 : ℚ) / j) * Nat.lcmUpto m :=
          mul_le_mul hq_abs hden_le (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
      _ = (Nat.lcmUpto m : ℚ) * ∑ j ∈ Finset.Icc 1 m, (1 : ℚ) / j := mul_comm _ _
  have : (p : ℚ) ≤ (gVal m : ℚ) := (by exact_mod_cast hle_p : (p : ℚ) ≤ ((|q.num| : ℤ) : ℚ)).trans hnum_le
  have : p ≤ gVal m := by exact_mod_cast this
  omega

/-- BGMS25 Lemma 2C: If `m ∈ U`, `p` is compatible with `m`, and `r ≥ 1`, then `m * p ^ r ∈ U`. -/
lemma mul_prime_pow_mem_U {m p r : ℕ} (hm : inU m) (hc : compatible p m) (hr : 1 ≤ r) :
    inU (m * p ^ r) := by
  have hp : p.Prime := hc.1
  have hm_pos : 1 ≤ m := hm.1
  have hpr_pos : 1 ≤ p ^ r := Nat.one_le_pow r p hp.pos
  refine ⟨Nat.mul_pos hm_pos hpr_pos |> Nat.succ_le_of_lt, fun w hw heq => ?_⟩
  set N := m * p ^ r
  -- Split Icc 1 (N - 1) into multiples of p^r and non-multiples of p^r
  let S_mul := (Finset.Icc 1 (N - 1)).filter (fun n => p ^ r ∣ n)
  let S_non := (Finset.Icc 1 (N - 1)).filter (fun n => ¬ p ^ r ∣ n)
  have hsplit : ∑ n ∈ Finset.Icc 1 (N - 1), (w n : ℚ) / n =
      (∑ n ∈ S_mul, (w n : ℚ) / n) + (∑ n ∈ S_non, (w n : ℚ) / n) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  let w' : ℕ → ℤ := fun j => w (p ^ r * j)
  have hw'_mem : ∀ j ∈ Finset.Icc 1 (m - 1), w' j = -1 ∨ w' j = 0 ∨ w' j = 1 := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    apply hw
    refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hpr_pos hj'.1 |> Nat.succ_le_of_lt, ?_⟩
    have : p ^ r * j ≤ p ^ r * (m - 1) := Nat.mul_le_mul_left _ hj'.2
    have hlt : p ^ r * (m - 1) < p ^ r * m := Nat.mul_lt_mul_of_pos_left (by omega) hpr_pos
    have : p ^ r * m = N := mul_comm _ _
    omega
  have hSmul : ∑ n ∈ S_mul, (w n : ℚ) / n =
      (1 : ℚ) / (p ^ r : ℕ) * ∑ j ∈ Finset.Icc 1 (m - 1), (w' j : ℚ) / j := by
    rw [Finset.mul_sum]
    refine (Finset.sum_bij (fun j _ => p ^ r * j) ?_ ?_ ?_ ?_).symm
    · intro j hj
      have hj' := Finset.mem_Icc.mp hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right _ _⟩
      · exact Nat.mul_pos hpr_pos hj'.1 |> Nat.succ_le_of_lt
      · have hlt : p ^ r * j < p ^ r * m := Nat.mul_lt_mul_of_pos_left (by omega) hpr_pos
        rw [mul_comm (p ^ r) m] at hlt; omega
    · intro j₁ _ j₂ _ h; exact Nat.eq_of_mul_eq_mul_left hpr_pos h
    · intro n hn
      obtain ⟨hnI, k, rfl⟩ := Finset.mem_filter.mp hn
      have hnI' := Finset.mem_Icc.mp hnI
      refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · by_contra hk; push Not at hk; interval_cases k; simp at hnI'
      · have : p ^ r * k < p ^ r * m := by rw [mul_comm (p ^ r) m]; omega
        have : k < m := Nat.lt_of_mul_lt_mul_left this
        omega
    · intro j _; simp only [w', Nat.cast_mul]; ring
  set q : ℚ := (1 : ℚ) / m - ∑ j ∈ Finset.Icc 1 (m - 1), (w' j : ℚ) / j
  have hSnon_eq : (p ^ r : ℚ) * (q.den : ℚ) * ∑ n ∈ S_non, (w n : ℚ) / n = (q.num : ℚ) := by
    have hq_rel : (p ^ r : ℚ) * ∑ n ∈ S_non, (w n : ℚ) / n = q := by
      have : ∑ n ∈ S_non, (w n : ℚ) / n =
          (1 : ℚ) / (N : ℚ) - (1 : ℚ) / (p ^ r : ℚ) * ∑ j ∈ Finset.Icc 1 (m - 1), (w' j : ℚ) / j := by
        rw [hsplit, hSmul] at heq; push_cast at heq ⊢; linarith
      rw [this, mul_sub]
      have hpr0 : (p ^ r : ℚ) ≠ 0 := pow_ne_zero r (Nat.cast_ne_zero.mpr hp.ne_zero)
      congr 1
      · simp only [N, Nat.cast_mul, Nat.cast_pow]; field_simp
      · field_simp
    calc (p ^ r : ℚ) * (q.den : ℚ) * ∑ n ∈ S_non, (w n : ℚ) / n
        = (q.den : ℚ) * ((p ^ r : ℚ) * ∑ n ∈ S_non, (w n : ℚ) / n) := by ring
      _ = (q.den : ℚ) * q := by rw [hq_rel]
      _ = (q.num : ℚ) := by rw [mul_comm, Rat.mul_den_eq_num]
  -- Show p ∣ q.num by clearing denominators of S_non using L = lcm of S_non
  let L : ℕ := S_non.lcm id
  have hL_ne : L ≠ 0 := by
    intro h0
    have := (Finset.lcm_eq_zero_iff).mp h0
    obtain ⟨n, hn, hn0⟩ := this
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    simp only [id] at hn0; omega
  have hpadic_lt : ∀ n ∈ S_non, n.factorization p < r := by
    intro n hn
    obtain ⟨hnI, hndvd⟩ := Finset.mem_filter.mp hn
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hnI).1; omega
    by_contra hge
    push Not at hge
    apply hndvd
    exact (Nat.pow_dvd_pow p hge).trans (Nat.ordProj_dvd n p)
  have hL_fac : L.factorization p < r := by
    have hdvd_M : L ∣ (S_non.prod fun n => n / p ^ n.factorization p) * p ^ (r - 1) := by
      refine Finset.lcm_dvd fun n hn => ?_
      have hn_lt := hpadic_lt n hn
      have hn_eq : n = n / p ^ n.factorization p * p ^ n.factorization p :=
        (Nat.div_mul_cancel (Nat.ordProj_dvd n p)).symm
      conv_lhs => rw [hn_eq]
      exact Nat.mul_dvd_mul (Finset.dvd_prod_of_mem _ hn) (Nat.pow_dvd_pow p (by omega))
    have hcop_prod : ¬ p ∣ S_non.prod (fun n => n / p ^ n.factorization p) := by
      have hgen : ∀ s : Finset ℕ, (∀ n ∈ s, ¬ p ∣ n / p ^ n.factorization p) →
          ¬ p ∣ s.prod (fun n => n / p ^ n.factorization p) := by
        intro s hs
        induction s using Finset.cons_induction with
        | empty => simpa using hp.not_dvd_one
        | cons a s ha ih =>
          rw [Finset.prod_cons]
          intro hd
          rcases hp.dvd_mul.mp hd with h1 | h2
          · exact hs a (Finset.mem_cons_self _ _) h1
          · exact ih (fun n hn => hs n (Finset.mem_cons_of_mem hn)) h2
      refine hgen S_non fun n hn => ?_
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega
      exact Nat.not_dvd_ordCompl hp hn0
    have hndvd_M : ¬ p ^ r ∣ (S_non.prod fun n => n / p ^ n.factorization p) * p ^ (r - 1) := by
      intro hd
      have heq_pr : p ^ r = p * p ^ (r - 1) := by
        rw [← _root_.pow_succ', Nat.sub_add_cancel hr]
      rw [heq_pr] at hd
      have hpr1 : 0 < p ^ (r - 1) := pow_pos hp.pos _
      exact hcop_prod ((Nat.mul_dvd_mul_iff_right hpr1).mp hd)
    have hndvd_L : ¬ p ^ r ∣ L := fun h => hndvd_M (h.trans hdvd_M)
    by_contra hge
    push Not at hge
    exact hndvd_L ((hp.pow_dvd_iff_le_factorization hL_ne).mpr hge)
  let A : ℤ := ∑ n ∈ S_non, w n * (L / n : ℕ)
  have hL_sum : (L : ℚ) * ∑ n ∈ S_non, (w n : ℚ) / n = (A : ℚ) := by
    simp only [A, Finset.mul_sum, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hndvd : n ∣ L := Finset.dvd_lcm hn
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega)
    rw [Nat.cast_div hndvd hn0]; ring
  have hint_eq : (p ^ r : ℤ) * (q.den : ℤ) * A = q.num * (L : ℤ) := by
    have : ((p ^ r : ℚ) * (q.den : ℚ) * (A : ℚ)) = (q.num : ℚ) * (L : ℚ) := by
      calc (p ^ r : ℚ) * (q.den : ℚ) * (A : ℚ)
          = (L : ℚ) * ((p ^ r : ℚ) * (q.den : ℚ) * ∑ n ∈ S_non, (w n : ℚ) / n) := by
              rw [← hL_sum]; ring
        _ = (L : ℚ) * q.num := by rw [hSnon_eq]
        _ = q.num * L := mul_comm _ _
    exact_mod_cast this
  -- Factor out p^(L.factorization p) from both sides; since v_p(L) < r, p ∣ q.num!
  set e := L.factorization p
  have he_dvd : p ^ e ∣ L := Nat.ordProj_dvd L p
  obtain ⟨L', hL'⟩ := he_dvd
  have hp_ndvd_L' : ¬ p ∣ L' := by
    intro ⟨t, ht⟩
    have : p ^ (e + 1) ∣ L := ⟨t, by rw [hL', ht]; ring⟩
    have := (hp.pow_dvd_iff_le_factorization hL_ne).mp this
    omega
  have hr_eq : p ^ r = p ^ e * p ^ (r - e) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  have hpe_ne : (p ^ e : ℤ) ≠ 0 := pow_ne_zero e (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hcancel : (p ^ (r - e) : ℤ) * (q.den : ℤ) * A = q.num * (L' : ℤ) := by
    apply mul_left_cancel₀ hpe_ne
    calc (p ^ e : ℤ) * ((p ^ (r - e) : ℤ) * (q.den : ℤ) * A)
        = (p ^ r : ℤ) * (q.den : ℤ) * A := by
            have : (p ^ r : ℤ) = (p ^ e : ℤ) * (p ^ (r - e) : ℤ) := by exact_mod_cast hr_eq
            rw [this]; ring
      _ = q.num * (L : ℤ) := hint_eq
      _ = (p ^ e : ℤ) * (q.num * (L' : ℤ)) := by
            have : (L : ℤ) = (p ^ e : ℤ) * (L' : ℤ) := by exact_mod_cast hL'
            rw [this]; ring
  have hp_dvd_mul : (p : ℤ) ∣ q.num * (L' : ℤ) := by
    rw [← hcancel]
    have h1 : (p : ℤ) ∣ (p ^ (r - e) : ℤ) := by
      exact_mod_cast dvd_pow_self p (by omega : r - e ≠ 0)
    exact (h1.mul_right _).mul_right _
  have hp_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_dvd_num : (p : ℤ) ∣ q.num :=
    (hp_prime_int.dvd_or_dvd hp_dvd_mul).resolve_right (by exact_mod_cast hp_ndvd_L')
  exact hc.2 w' hw'_mem hp_dvd_num

lemma mul_prime_pow_mem_U_of_gt {m p r : ℕ} (hm : inU m) (hp : p.Prime)
    (hgt : gVal m < p) (hr : 1 ≤ r) : inU (m * p ^ r) :=
  mul_prime_pow_mem_U hm (compatible_of_gt_gVal hp hm hgt) hr

lemma prime_pow_mem_U {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) : inU (p ^ r) := by
  simpa using mul_prime_pow_mem_U_of_gt one_mem_U hp (by rw [gVal_one]; exact hp.one_lt) hr

lemma two_mem_U : inU 2 := by simpa using prime_pow_mem_U Nat.prime_two (r := 1) le_rfl
lemma three_mem_U : inU 3 := by simpa using prime_pow_mem_U Nat.prime_three (r := 1) le_rfl
lemma four_mem_U : inU 4 := by
  have := prime_pow_mem_U Nat.prime_two (r := 2) (by omega); norm_num at this; exact this
lemma two_mul_prime_pow_mem_U {p r : ℕ} (hp : p.Prime) (hgt : 3 < p) (hr : 1 ≤ r) :
    inU (2 * p ^ r) :=
  mul_prime_pow_mem_U_of_gt two_mem_U hp (by rw [gVal_two]; exact hgt) hr

lemma three_mul_prime_pow_mem_U {p r : ℕ} (hp : p.Prime) (hgt : 11 < p) (hr : 1 ≤ r) :
    inU (3 * p ^ r) :=
  mul_prime_pow_mem_U_of_gt three_mem_U hp (by rw [gVal_three]; exact hgt) hr

lemma compatible_23_4 : compatible 23 4 := by
  refine ⟨by norm_num, fun w hw hdvd => ?_⟩
  have h1 := hw 1 (by decide)
  have h2 := hw 2 (by decide)
  have h3 := hw 3 (by decide)
  have hsum : ∑ j ∈ Finset.Icc 1 3, (w j : ℚ) / j =
      (w 1 : ℚ) / 1 + (w 2 : ℚ) / 2 + (w 3 : ℚ) / 3 := by
    have : Finset.Icc 1 3 = {1, 2, 3} := by decide
    rw [this]; norm_num [Finset.sum_insert, add_assoc]
  rw [show (4 - 1 : ℕ) = 3 by rfl, hsum] at hdvd
  set q : ℚ := (1 : ℚ) / 4 - ((w 1 : ℚ) / 1 + (w 2 : ℚ) / 2 + (w 3 : ℚ) / 3)
  have h12 : (12 : ℚ) * q = (3 - 12 * w 1 - 6 * w 2 - 4 * w 3 : ℤ) := by
    dsimp [q]; push_cast; ring
  have hmul_num : (12 : ℤ) * q.num = (3 - 12 * w 1 - 6 * w 2 - 4 * w 3) * (q.den : ℤ) := by
    have : (12 : ℚ) * q.num = (3 - 12 * w 1 - 6 * w 2 - 4 * w 3 : ℤ) * (q.den : ℚ) := by
      calc (12 : ℚ) * q.num = 12 * (q * q.den) := by rw [Rat.mul_den_eq_num]
        _ = (12 * q) * q.den := by ring
        _ = (3 - 12 * w 1 - 6 * w 2 - 4 * w 3 : ℤ) * q.den := by rw [h12]
    exact_mod_cast this
  have h23_int : (23 : ℤ) ∣ (3 - 12 * w 1 - 6 * w 2 - 4 * w 3) * (q.den : ℤ) := by
    rw [← hmul_num]; exact hdvd.mul_left 12
  have hden_dvd12 : (q.den : ℕ) ∣ 12 := by
    have hcop : IsCoprime (q.den : ℤ) q.num :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa [Int.natAbs_natCast] using q.reduced.symm)
    have : (q.den : ℤ) ∣ (12 : ℤ) * q.num := ⟨3 - 12 * w 1 - 6 * w 2 - 4 * w 3, by linarith⟩
    exact_mod_cast hcop.dvd_of_dvd_mul_right this
  have h23_ndvd_den : ¬ (23 : ℤ) ∣ (q.den : ℤ) := by
    intro h
    have : 23 ∣ 12 := (by exact_mod_cast h : 23 ∣ q.den).trans hden_dvd12
    omega
  have hp23 : Prime (23 : ℤ) := Nat.prime_iff_prime_int.mp (by norm_num)
  have h23_dvd_expr : (23 : ℤ) ∣ 3 - 12 * w 1 - 6 * w 2 - 4 * w 3 :=
    (hp23.dvd_or_dvd h23_int).resolve_right h23_ndvd_den
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3 <;>
    simp [h1, h2, h3] at h23_dvd_expr

lemma n92_mem_U : inU 92 := by
  have := mul_prime_pow_mem_U four_mem_U compatible_23_4 (r := 1) le_rfl
  norm_num at this; exact this

/-- The exact 58-element set `U(100)` from BGMS25 Lemma 4C. -/
def U100List : List ℕ :=
  [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16, 17, 19, 22, 23, 25, 26, 27, 29,
   31, 32, 34, 37, 38, 39, 41, 43, 46, 47, 49, 50, 51, 53, 57, 58, 59, 61, 62,
   64, 67, 69, 71, 73, 74, 79, 81, 82, 83, 86, 87, 89, 92, 93, 94, 97, 98]

lemma U100List_nodup : U100List.Nodup := by decide
lemma U100List_subset_U : ∀ n ∈ U100List, inU n := by
  intro n hn
  have hmem : ∀ x ∈ U100List, x = 1 ∨ x = 92 ∨
      (∃ p r : ℕ, p.Prime ∧ 1 ≤ r ∧ x = p ^ r ∧ p ≤ 97 ∧ r ≤ 6) ∨
      (∃ p r : ℕ, p.Prime ∧ 3 < p ∧ 1 ≤ r ∧ x = 2 * p ^ r ∧ p ≤ 47 ∧ r ≤ 2) ∨
      (∃ p : ℕ, p.Prime ∧ 11 < p ∧ x = 3 * p ∧ p ≤ 31) := by
    intro x hx
    simp only [U100List, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl ⟨2, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨3, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨2, 2, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨5, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨7, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨2, 3, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨3, 2, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨5, 1, by norm_num⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨11, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨13, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨7, 1, by norm_num⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨2, 4, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨17, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨19, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨11, 1, by norm_num⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨23, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨5, 2, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨13, 1, by norm_num⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨3, 3, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨29, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨31, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨2, 5, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨17, 1, by norm_num⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨37, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨19, 1, by norm_num⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨13, by norm_num⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨41, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨43, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨23, 1, by norm_num⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨47, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨7, 2, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨5, 2, by norm_num⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨17, by norm_num⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨53, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨19, by norm_num⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨29, 1, by norm_num⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨59, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨61, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨31, 1, by norm_num⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨2, 6, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨67, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨23, by norm_num⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨71, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨73, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨37, 1, by norm_num⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨79, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨3, 4, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨41, 1, by norm_num⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨83, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨43, 1, by norm_num⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨29, by norm_num⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨89, 1, by norm_num⟩))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨31, by norm_num⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨47, 1, by norm_num⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨97, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨7, 2, by norm_num⟩)))
  rcases hmem n hn with rfl | rfl | ⟨p, r, hp, hr, rfl, _, _⟩ |
      ⟨p, r, hp, hgt, hr, rfl, _, _⟩ | ⟨p, hp, hgt, rfl, _⟩
  · exact one_mem_U
  · exact n92_mem_U
  · exact prime_pow_mem_U hp hr
  · exact two_mul_prime_pow_mem_U hp hgt hr
  · simpa using three_mul_prime_pow_mem_U hp hgt (r := 1) le_rfl

lemma U100_count_le_UCard (x : ℝ) :
    (U100List.filter (fun (m : ℕ) => decide ((m : ℝ) ≤ x))).length ≤ UCard x := by
  classical
  set L := U100List.filter (fun (m : ℕ) => decide ((m : ℝ) ≤ x))
  have h1 : L.toFinset ⊆ UFin x := by
    intro m hm
    rw [List.mem_toFinset, List.mem_filter] at hm
    have hle : (m : ℝ) ≤ x := of_decide_eq_true hm.2
    have hU := U100List_subset_U m hm.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hU.1, Nat.le_floor hle⟩, hU⟩
  have hnd : L.Nodup := U100List_nodup.filter _
  calc L.length
      = L.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ #(UFin x) := Finset.card_le_card h1

end Erdos320Proofs

end
end

/-! ### Upstream module `Erdos320Proofs/ChebyshevExplicit.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Explicit Chebyshev Bounds and Mertens' First Theorem

Provides completely self-contained, stock-Mathlib proofs of:
1. `mertens_first`: `∃ C₁ ≥ 0, ∀ x ≥ 1, |∑ p ∈ primesLE ⌊x⌋₊, log p / p - log x| ≤ C₁`
   (used in `UpperBound.lean` to get exact constant `1` in Bloom's induction without PNT).
2. `psi_ge_chebyshev` and `psi_le_chebyshev`: explicit bounds from Chebyshev's 30-identity
   `n! * (n/30)! / ((n/2)! * (n/3)! * (n/5)!)` giving:
   - `ψ n ≥ A₀ * n - 10 * log n - 15` (`A₀ = (30 log 30 - 15 log 15 - 10 log 10 - 6 log 6) / 30 > 0.92129`),
   - `ψ x ≤ (6 / 5) * A₀ * x + ... ≤ 1.11 * x` for large `x` (hence `lcmUpto m ≤ 3.04 ^ m`!).
3. `pi_ge_chebyshev_092`: explicit `0.92 * x / log x ≤ π ⌊x⌋₊` for `x ≥ 10 ^ 8` (and the
   Abel-integral `+ (1 - 10^6/x)/log x` boost for `x ≥ 10 ^ 7`).
4. `log_factorial_bounds`: elementary `n log n - n + 1 ≤ log (n !) ≤ n log n - n + log n + 1`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

section

open _root_.Real _root_.Filter
open _root_.Nat hiding log
namespace Erdos320Proofs

/-! ## Elementary log-factorial bounds -/

lemma log_succ_sub_one_le {x : ℝ} (hx : 0 < x) : log (x + 1) - log x ≤ 1 / x := by
  rw [← log_div (by linarith) hx.ne']
  have h := Real.log_le_sub_one_of_pos (x := (x + 1) / x) (by positivity)
  have heq : (x + 1) / x - 1 = 1 / x := by field_simp; ring
  linarith

lemma one_div_succ_le_log_succ_sub {x : ℝ} (hx : 0 < x) : 1 / (x + 1) ≤ log (x + 1) - log x := by
  have h := Real.log_le_sub_one_of_pos (x := x / (x + 1)) (by positivity)
  rw [log_div hx.ne' (by linarith)] at h
  have heq : x / (x + 1) - 1 = -(1 / (x + 1)) := by field_simp; ring
  linarith

/-- Elementary Stirling bounds: `n log n - n + 1 ≤ log (n !) ≤ n log n - n + log n + 1`
for all `n ≥ 1`. -/
lemma log_factorial_ge {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * log n - n + 1 ≤ log (n.factorial : ℝ) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      have hih := ih hm
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      push_cast at hih ⊢
      have hk : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hstep : log ((m : ℝ) + 1 + 1) - log ((m : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        log_succ_sub_one_le hk
      have hmul : ((m : ℝ) + 1) * (log ((m : ℝ) + 1 + 1) - log ((m : ℝ) + 1)) ≤ 1 := by
        calc ((m : ℝ) + 1) * (log ((m : ℝ) + 1 + 1) - log ((m : ℝ) + 1))
            ≤ ((m : ℝ) + 1) * (1 / ((m : ℝ) + 1)) := by gcongr
          _ = 1 := by field_simp
      linarith

lemma log_factorial_le {n : ℕ} (hn : 1 ≤ n) :
    log (n.factorial : ℝ) ≤ (n : ℝ) * log n - n + log n + 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      have hih := ih hm
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      push_cast at hih ⊢
      have hk : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hstep : 1 / ((m : ℝ) + 1 + 1) ≤ log ((m : ℝ) + 1 + 1) - log ((m : ℝ) + 1) :=
        one_div_succ_le_log_succ_sub hk
      have hmul : 1 ≤ ((m : ℝ) + 1 + 1) * (log ((m : ℝ) + 1 + 1) - log ((m : ℝ) + 1)) := by
        calc (1 : ℝ) = ((m : ℝ) + 1 + 1) * (1 / ((m : ℝ) + 1 + 1)) := by field_simp
          _ ≤ ((m : ℝ) + 1 + 1) * (log ((m : ℝ) + 1 + 1) - log ((m : ℝ) + 1)) := by gcongr
      linarith

lemma log_factorial_eq_sum_vonMangoldt (n : ℕ) :
    log (n.factorial : ℝ) = ∑ k ∈ Finset.Icc 1 n, (n / k : ℕ) * ArithmeticFunction.vonMangoldt k := by
  have hfac : log (n.factorial : ℝ) =
      ∑ p ∈ n.primesLE, (n.factorial.factorization p : ℝ) * log p := by
    have hprod_eq : (n.factorial : ℝ) = ∏ p ∈ n.primesLE, (p : ℝ) ^ (n.factorial.factorization p) := by
      have h1 := Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero n)
      have hsub : n.factorial.factorization.support = n.primesLE := by
        ext p
        simp only [Nat.support_factorization, Nat.mem_primeFactors, Nat.mem_primesLE,
          Nat.factorial_ne_zero, ne_eq, not_false_eq_true, and_true]
        exact ⟨fun ⟨hp, hd⟩ => ⟨(Nat.Prime.dvd_factorial hp).mp hd, hp⟩,
               fun ⟨hle, hp⟩ => ⟨hp, (Nat.Prime.dvd_factorial hp).mpr hle⟩⟩
      rw [Finsupp.prod, hsub] at h1
      exact_mod_cast h1.symm
    rw [hprod_eq, Real.log_prod (fun p hp =>
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.mem_primesLE.mp hp).2.ne_zero))]
    refine Finset.sum_congr rfl fun p _ => by rw [Real.log_pow]
  rw [hfac]
  rw [show Finset.Icc 1 n = Finset.Ioc 0 ⌊(n : ℝ)⌋₊ by
    rw [Nat.floor_natCast]; ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega]
  have hsum := Chebyshev.sum_PrimePow_eq_sum_sum
    (fun k => ((n / k : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt k) (x := (n : ℝ)) (Nat.cast_nonneg n)
  have hfilt : ∑ k ∈ Finset.Ioc 0 ⌊(n : ℝ)⌋₊, ((n / k : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt k =
      ∑ k ∈ (Finset.Ioc 0 ⌊(n : ℝ)⌋₊).filter IsPrimePow,
        ((n / k : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with h
    · rfl
    · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h, mul_zero]
  rw [hfilt, hsum]
  -- Swap sums over r and p
  let N := ⌊log (n : ℝ) / log 2⌋₊
  have hrhs :
      ∑ r ∈ Finset.Icc 1 N, ∑ p ∈ (Finset.Ioc 0 ⌊(n : ℝ) ^ ((1 : ℝ) / r)⌋₊).filter Nat.Prime,
        ((n / p ^ r : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt (p ^ r) =
      ∑ p ∈ n.primesLE, (∑ r ∈ Finset.Icc 1 (Nat.log p n), ((n / p ^ r : ℕ) : ℝ)) * log p := by
    have h1 : ∀ r ∈ Finset.Icc 1 N,
        ∑ p ∈ (Finset.Ioc 0 ⌊(n : ℝ) ^ ((1 : ℝ) / r)⌋₊).filter Nat.Prime,
          ((n / p ^ r : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt (p ^ r) =
        ∑ p ∈ n.primesLE, if r ≤ Nat.log p n then ((n / p ^ r : ℕ) : ℝ) * log p else 0 := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      rw [← Finset.sum_filter]
      have hset : (Finset.Ioc 0 ⌊(n : ℝ) ^ ((1 : ℝ) / r)⌋₊).filter Nat.Prime =
          n.primesLE.filter (fun p => r ≤ Nat.log p n) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_primesLE]
        constructor
        · rintro ⟨⟨hp0, hple⟩, hp⟩
          have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
          have hpow_r : (p : ℝ) ^ r ≤ n := by
            have := (Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg n) _)).mp hple
            calc (p : ℝ) ^ r = ((p : ℝ) ^ ((r : ℝ))) := (Real.rpow_natCast _ _).symm
              _ ≤ ((n : ℝ) ^ ((1 : ℝ) / r)) ^ (r : ℝ) :=
                  Real.rpow_le_rpow (Nat.cast_nonneg p) this hrpos.le
              _ = (n : ℝ) := by rw [← Real.rpow_mul (Nat.cast_nonneg n)]; field_simp; simp
          have hpow : p ^ r ≤ n := by exact_mod_cast hpow_r
          refine ⟨⟨(Nat.le_self_pow (by omega : r ≠ 0) p).trans hpow, hp⟩, ?_⟩
          exact Nat.le_log_of_pow_le hp.one_lt hpow
        · rintro ⟨⟨hle, hp⟩, hrlog⟩
          refine ⟨⟨hp.pos, Nat.le_floor ?_⟩, hp⟩
          have hn0 : n ≠ 0 := by have := hp.pos; omega
          have hpow : (p : ℝ) ^ r ≤ n := by exact_mod_cast Nat.pow_le_of_le_log hn0 hrlog
          have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
          calc (p : ℝ) = ((p : ℝ) ^ (r : ℝ)) ^ ((1 : ℝ) / r) := by
                  rw [← Real.rpow_mul (Nat.cast_nonneg p)]; field_simp; simp
            _ ≤ (n : ℝ) ^ ((1 : ℝ) / r) :=
                  Real.rpow_le_rpow (by positivity) (by simpa [Real.rpow_natCast] using hpow) (by positivity)
      rw [hset]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpp := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
          ArithmeticFunction.vonMangoldt_apply_prime hpp]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpp := (Nat.mem_primesLE.mp hp).2
    rw [← Finset.sum_filter, Finset.sum_mul]
    have hset : (Finset.Icc 1 N).filter (fun r => r ≤ Nat.log p n) = Finset.Icc 1 (Nat.log p n) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, ?_⟩, h2⟩
        have hn0 : n ≠ 0 := by have := (Nat.mem_primesLE.mp hp).1; have := hpp.pos; omega
        have h2pow : 2 ^ r ≤ n :=
          (Nat.pow_le_pow_left hpp.two_le r).trans (Nat.pow_le_of_le_log hn0 h2)
        refine Nat.le_floor ?_
        rw [le_div_iff₀ (Real.log_pos (by norm_num))]
        have hlog := Real.log_le_log (by positivity) (by exact_mod_cast h2pow : (2 : ℝ) ^ r ≤ n)
        simpa [Real.log_pow] using hlog
    rw [hset]
  rw [hrhs]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpp := (Nat.mem_primesLE.mp hp).2
  congr 1
  have : Fact p.Prime := ⟨hpp⟩
  have hpadic : n.factorial.factorization p = ∑ r ∈ Finset.Icc 1 (Nat.log p n), n / p ^ r := by
    rw [Nat.factorization_def n.factorial hpp]
    have hlt : Nat.log p n < Nat.log p n + 1 := Nat.lt_succ_self _
    rw [multiplicity_factorial hlt]
    rw [show Finset.Ico 1 (Nat.log p n + 1) = Finset.Icc 1 (Nat.log p n) by
      ext r; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]
  exact_mod_cast hpadic

/-! ## Mertens' First Theorem -/

lemma sum_log_prime_div_sq_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ∑ p ∈ n.primesLE, (∑ r ∈ Finset.Icc 2 (Nat.log p n), ((n / p ^ r : ℕ) : ℝ)) * log p ≤ C * n := by
  have hsum : Summable (fun k : ℕ => (4 : ℝ) / ((k : ℝ) ^ ((3 : ℝ) / 2))) := by
    have h1 : Summable (fun k : ℕ => ((k : ℝ) ^ ((3 : ℝ) / 2))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
    exact (h1.mul_left 4).congr fun k => by rw [← div_eq_mul_inv]
  refine ⟨∑' k : ℕ, (4 : ℝ) / ((k : ℝ) ^ ((3 : ℝ) / 2)),
    tsum_nonneg fun k => by positivity, fun n => ?_⟩
  have hterm : ∀ p ∈ n.primesLE,
      (∑ r ∈ Finset.Icc 2 (Nat.log p n), ((n / p ^ r : ℕ) : ℝ)) * log p ≤
        (n : ℝ) * (4 / (p : ℝ) ^ ((3 : ℝ) / 2)) := by
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hgeom : ∑ r ∈ Finset.Icc 2 (Nat.log p n), ((n / p ^ r : ℕ) : ℝ) ≤
        (n : ℝ) * (1 / ((p : ℝ) * (p - 1))) := by
      calc ∑ r ∈ Finset.Icc 2 (Nat.log p n), ((n / p ^ r : ℕ) : ℝ)
          ≤ ∑ r ∈ Finset.Icc 2 (Nat.log p n), (n : ℝ) / (p : ℝ) ^ r := by
            refine Finset.sum_le_sum fun r _ => by
              have := (Nat.cast_div_le (α := ℝ) (m := n) (n := p ^ r))
              rwa [Nat.cast_pow] at this
        _ = (n : ℝ) * ∑ r ∈ Finset.Icc 2 (Nat.log p n), ((p : ℝ)⁻¹) ^ r := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by rw [inv_pow, div_eq_mul_inv]
        _ ≤ (n : ℝ) * (1 / ((p : ℝ) * (p - 1))) := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
            by_cases hlt : Nat.log p n < 2
            · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
              exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
            · have hshift : ∑ r ∈ Finset.Icc 2 (Nat.log p n), ((p : ℝ)⁻¹) ^ r =
                  ((p : ℝ)⁻¹) ^ 2 * ∑ j ∈ Finset.range (Nat.log p n - 1), ((p : ℝ)⁻¹) ^ j := by
                rw [Finset.mul_sum]
                refine Finset.sum_bij (fun r _ => r - 2) ?_ ?_ ?_ ?_
                · intro r hr; simp only [Finset.mem_Icc] at hr; simp only [Finset.mem_range]; omega
                · intro r₁ hr₁ r₂ hr₂ heq; simp only [Finset.mem_Icc] at hr₁ hr₂; omega
                · intro j hj; simp only [Finset.mem_range] at hj
                  exact ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                · intro r hr; simp only [Finset.mem_Icc] at hr
                  rw [← pow_add, show 2 + (r - 2) = r by omega]
              rw [hshift, geom_sum_eq (by
                have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
                linarith)]
              have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
              have hpow_nn : 0 ≤ ((p : ℝ)⁻¹) ^ (Nat.log p n - 1) := by positivity
              have h1 : (((p : ℝ)⁻¹) ^ (Nat.log p n - 1) - 1) / ((p : ℝ)⁻¹ - 1) ≤
                  1 / (1 - (p : ℝ)⁻¹) := by
                have hne1 : (p : ℝ)⁻¹ - 1 ≠ 0 := by linarith
                have hne2 : 1 - (p : ℝ)⁻¹ ≠ 0 := by linarith
                have hpm : (p : ℝ) - 1 ≠ 0 := by linarith
                have hmp : 1 - (p : ℝ) ≠ 0 := by linarith
                have hp0 : (p : ℝ) ≠ 0 := by linarith
                rw [show (((p : ℝ)⁻¹) ^ (Nat.log p n - 1) - 1) / ((p : ℝ)⁻¹ - 1) =
                  (1 - ((p : ℝ)⁻¹) ^ (Nat.log p n - 1)) / (1 - (p : ℝ)⁻¹) by
                    field_simp; ring]
                refine div_le_div_of_nonneg_right (by linarith) (by linarith)
              calc ((p : ℝ)⁻¹) ^ 2 * ((((p : ℝ)⁻¹) ^ (Nat.log p n - 1) - 1) / ((p : ℝ)⁻¹ - 1))
                  ≤ ((p : ℝ)⁻¹) ^ 2 * (1 / (1 - (p : ℝ)⁻¹)) := by gcongr
                _ = 1 / ((p : ℝ) * (p - 1)) := by field_simp
    have hlog_le : log (p : ℝ) ≤ 2 * (p : ℝ) ^ ((1 : ℝ) / 2) := by
      have := Real.log_le_rpow_div (x := (p : ℝ)) (ε := 1 / 2) (by linarith) (by norm_num)
      linarith
    have hp_sub : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
    have hbound : log (p : ℝ) / ((p : ℝ) * (p - 1)) ≤ 4 / (p : ℝ) ^ ((3 : ℝ) / 2) := by
      have hden_ge : (p : ℝ) ^ 2 / 2 ≤ (p : ℝ) * (p - 1) := by nlinarith
      calc log (p : ℝ) / ((p : ℝ) * (p - 1))
          ≤ (2 * (p : ℝ) ^ ((1 : ℝ) / 2)) / ((p : ℝ) ^ 2 / 2) := by gcongr
        _ = 4 * ((p : ℝ) ^ ((1 : ℝ) / 2) / (p : ℝ) ^ (2 : ℝ)) := by rw [Real.rpow_two]; ring
        _ = 4 / (p : ℝ) ^ ((3 : ℝ) / 2) := by
            rw [← Real.rpow_sub (by linarith : (0 : ℝ) < p),
                show (1 : ℝ) / 2 - 2 = -((3 : ℝ) / 2) by norm_num,
                Real.rpow_neg (by linarith), ← div_eq_mul_inv]
    calc (∑ r ∈ Finset.Icc 2 (Nat.log p n), ((n / p ^ r : ℕ) : ℝ)) * log p
        ≤ ((n : ℝ) * (1 / ((p : ℝ) * (p - 1)))) * log p := by
            gcongr
      _ = (n : ℝ) * (log p / ((p : ℝ) * (p - 1))) := by ring
      _ ≤ (n : ℝ) * (4 / (p : ℝ) ^ ((3 : ℝ) / 2)) := by gcongr
  calc ∑ p ∈ n.primesLE, (∑ r ∈ Finset.Icc 2 (Nat.log p n), ((n / p ^ r : ℕ) : ℝ)) * log p
      ≤ ∑ p ∈ n.primesLE, (n : ℝ) * (4 / (p : ℝ) ^ ((3 : ℝ) / 2)) := Finset.sum_le_sum hterm
    _ = (n : ℝ) * ∑ p ∈ n.primesLE, (4 : ℝ) / (p : ℝ) ^ ((3 : ℝ) / 2) := by rw [← Finset.mul_sum]
    _ ≤ (n : ℝ) * ∑' k : ℕ, (4 : ℝ) / (k : ℝ) ^ ((3 : ℝ) / 2) := by
        gcongr
        exact hsum.sum_le_tsum n.primesLE fun k _ => by positivity
    _ = (∑' k : ℕ, (4 : ℝ) / (k : ℝ) ^ ((3 : ℝ) / 2)) * n := mul_comm _ _

/-- **Mertens' First Theorem**: `|∑_{p ≤ x} log p / p - log x| ≤ C₁` for all `x ≥ 1`. -/
theorem mertens_first :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ x : ℝ, 1 ≤ x →
      |∑ p ∈ (⌊x⌋₊).primesLE, log (p : ℝ) / (p : ℝ) - log x| ≤ C₁ := by
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := sum_log_prime_div_sq_bounded
  refine ⟨C₂ + log 4 + 3, by positivity, fun x hx => ?_⟩
  set n := ⌊x⌋₊
  have hn1 : 1 ≤ n := (Nat.one_le_floor_iff x).mpr hx
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_fac_eq : log (n.factorial : ℝ) =
      ∑ p ∈ n.primesLE, ((n / p : ℕ) : ℝ) * log p +
      ∑ p ∈ n.primesLE, (∑ r ∈ Finset.Icc 2 (Nat.log p n), ((n / p ^ r : ℕ) : ℝ)) * log p := by
    have hprod_eq : (n.factorial : ℝ) = ∏ p ∈ n.primesLE, (p : ℝ) ^ (n.factorial.factorization p) := by
      have h1 := Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero n)
      have hsub : n.factorial.factorization.support = n.primesLE := by
        ext p
        simp only [Nat.support_factorization, Nat.mem_primeFactors, Nat.mem_primesLE,
          Nat.factorial_ne_zero, ne_eq, not_false_eq_true, and_true]
        exact ⟨fun ⟨hp, hd⟩ => ⟨(Nat.Prime.dvd_factorial hp).mp hd, hp⟩,
               fun ⟨hle, hp⟩ => ⟨hp, (Nat.Prime.dvd_factorial hp).mpr hle⟩⟩
      rw [Finsupp.prod, hsub] at h1
      exact_mod_cast h1.symm
    rw [hprod_eq, Real.log_prod (fun p hp =>
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.mem_primesLE.mp hp).2.ne_zero)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hple : p ≤ n := (Nat.mem_primesLE.mp hp).1
    have hlog_ge : 1 ≤ Nat.log p n := Nat.le_log_of_pow_le hpp.one_lt (by simpa using hple)
    rw [Real.log_pow, ← add_mul]
    congr 1
    have : Fact p.Prime := ⟨hpp⟩
    have hlt : Nat.log p n < Nat.log p n + 1 := Nat.lt_succ_self _
    have hpadic : n.factorial.factorization p = ∑ r ∈ Finset.Icc 1 (Nat.log p n), n / p ^ r := by
      rw [Nat.factorization_def n.factorial hpp, multiplicity_factorial hlt]
      congr 1
    rw [hpadic, Nat.cast_sum]
    have hIcc : Finset.Icc 1 (Nat.log p n) = insert 1 (Finset.Icc 2 (Nat.log p n)) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    simp
  set M := ∑ p ∈ n.primesLE, log (p : ℝ) / (p : ℝ)
  set R := ∑ p ∈ n.primesLE, (∑ r ∈ Finset.Icc 2 (Nat.log p n), ((n / p ^ r : ℕ) : ℝ)) * log p
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun p hp =>
    mul_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le))
  have hR_le : R ≤ C₂ * n := hC₂ n
  have hdiff_le : (n : ℝ) * M - Chebyshev.theta n ≤ ∑ p ∈ n.primesLE, ((n / p : ℕ) : ℝ) * log p := by
    rw [Finset.mul_sum, Chebyshev.theta_eq_sum_primesLE_log, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hlog_nn : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hdiv : (n : ℝ) / p - 1 ≤ ((n / p : ℕ) : ℝ) := by
      have h1 : n < (n / p + 1) * p := by
        have := Nat.div_add_mod n p
        have := Nat.mod_lt n hpp.pos
        nlinarith
      have h2 : (n : ℝ) < ((n / p : ℕ) + 1) * (p : ℝ) := by exact_mod_cast h1
      have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hpp.pos
      have : (n : ℝ) / p < (n / p : ℕ) + 1 := (div_lt_iff₀ hp0).mpr h2
      linarith
    have := mul_le_mul_of_nonneg_right hdiv hlog_nn
    ring_nf at this ⊢; linarith
  have hdiff_ge : ∑ p ∈ n.primesLE, ((n / p : ℕ) : ℝ) * log p ≤ (n : ℝ) * M := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hlog_nn : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le)
    have hdiv : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / p := Nat.cast_div_le
    calc ((n / p : ℕ) : ℝ) * log p ≤ (n : ℝ) / p * log p := by gcongr
      _ = (n : ℝ) * (log p / p) := by ring
  have hfac_lo := log_factorial_ge hn1
  have hfac_hi := log_factorial_le hn1
  have hth_le : Chebyshev.theta n ≤ log 4 * n := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
  have hlog_n_le : log (n : ℝ) ≤ n := (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
  have hM_sub_n : |M - log n| ≤ C₂ + log 4 + 2 := by
    rw [abs_le]; constructor
    · have : (n : ℝ) * log n - n ≤ (n : ℝ) * M + C₂ * n := by linarith
      have : log n - 1 ≤ M + C₂ := by nlinarith
      have : 0 ≤ log 4 := Real.log_nonneg (by norm_num)
      linarith
    · have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have : (n : ℝ) * M - log 4 * n ≤ (n : ℝ) * log n + 1 := by linarith
      have h1 : (n : ℝ) * (M - log 4) ≤ (n : ℝ) * (log n + 1) := by linarith
      have : M - log 4 ≤ log n + 1 := le_of_mul_le_mul_left h1 hn_pos
      linarith
  have hlog_diff : |log x - log n| ≤ 1 := by
    have hxn : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hlt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hn_pos hxn))]
    calc log x - log n ≤ log ((n : ℝ) + 1) - log n := by gcongr
      _ ≤ 1 / n := log_succ_sub_one_le hn_pos
      _ ≤ 1 := by rw [div_le_one hn_pos]; exact_mod_cast hn1
  calc |M - log x| = |(M - log n) - (log x - log n)| := by ring_nf
    _ ≤ |M - log n| + |log x - log n| := abs_sub _ _
    _ ≤ (C₂ + log 4 + 2) + 1 := add_le_add hM_sub_n hlog_diff
    _ = C₂ + log 4 + 3 := by ring

/-! ## Chebyshev's 30-identity: `ψ(n) ≥ 0.92129 * n - O(log n)` and `ψ(x) ≤ 1.11 * x` -/

/-- The Chebyshev step function `g(k) = k + k/30 - k/2 - k/3 - k/5` (integer division). -/
def chebG (k : ℕ) : ℤ :=
  (k : ℤ) + (k / 30 : ℕ) - (k / 2 : ℕ) - (k / 3 : ℕ) - (k / 5 : ℕ)

lemma chebG_periodic (k : ℕ) : chebG (k + 30) = chebG k := by
  unfold chebG; omega

lemma chebG_eq_zero_or_one (k : ℕ) : chebG k = 0 ∨ chebG k = 1 := by
  have hmod : chebG k = chebG (k % 30) := by
    have := Nat.div_add_mod k 30
    generalize k / 30 = q, k % 30 = r at this ⊢
    induction q generalizing k with
    | zero => simp at this; subst this; rfl
    | succ q ih =>
      have hk : k = (30 * q + r) + 30 := by omega
      rw [hk, chebG_periodic]
      exact ih (30 * q + r) rfl
  rw [hmod]
  have hr : k % 30 < 30 := Nat.mod_lt k (by omega)
  interval_cases (k % 30) <;> decide

lemma chebG_le_one (k : ℕ) : chebG k ≤ 1 := by
  rcases chebG_eq_zero_or_one k with h | h <;> omega

lemma chebG_nonneg (k : ℕ) : 0 ≤ chebG k := by
  rcases chebG_eq_zero_or_one k with h | h <;> omega

lemma chebG_ge_one_sub (k : ℕ) : (if 1 ≤ k ∧ k ≤ 5 then (1 : ℤ) else 0) ≤ chebG k := by
  split_ifs with h
  · rcases h with ⟨h1, h2⟩; interval_cases k <;> decide
  · exact chebG_nonneg k

/-- The Chebyshev constant `A₀ = (30 log 30 - 15 log 15 - 10 log 10 - 6 log 6) / 30 ≈ 0.921292`. -/
noncomputable def chebA0 : ℝ :=
  (30 * log 30 - 15 * log 15 - 10 * log 10 - 6 * log 6) / 30

lemma chebA0_eq :
    chebA0 = log 2 / 2 + log 3 / 3 + log 5 / 5 - log 30 / 30 := by
  unfold chebA0
  have h30 : log (30 : ℝ) = log 2 + log 3 + log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num)]
  have h15 : log (15 : ℝ) = log 3 + log 5 := by
    rw [show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h10 : log (10 : ℝ) = log 2 + log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h6 : log (6 : ℝ) = log 2 + log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [h30, h15, h10, h6]; ring

lemma hasDerivAt_log_ratio {u : ℝ} (hu1 : -1 < u) (hu2 : u < 1) :
    HasDerivAt (fun x : ℝ => log ((1 + x) / (1 - x))) (2 / (1 - u ^ 2)) u := by
  have h1 : HasDerivAt (fun x : ℝ => log (1 + x)) (1 / (1 + u)) u := by
    have h := (hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)
    exact (h.log (by dsimp; linarith)).congr_deriv (by dsimp; ring)
  have h2 : HasDerivAt (fun x : ℝ => log (1 - x)) (-(1 / (1 - u))) u := by
    have h := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
    exact (h.log (by dsimp; linarith)).congr_deriv (by dsimp; ring)
  have heq : (fun x : ℝ => log ((1 + x) / (1 - x))) =ᶠ[nhds u]
      (fun x => log (1 + x) - log (1 - x)) := by
    filter_upwards [eventually_gt_nhds hu1, eventually_lt_nhds hu2] with x hx1 hx2
    exact Real.log_div (by linarith) (by linarith)
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hsub := h1.sub h2
  convert hsub using 1
  have h1u : 1 + u ≠ 0 := by linarith
  have h2u : 1 - u ≠ 0 := by linarith
  have hsq : 1 - u ^ 2 ≠ 0 := by nlinarith
  field_simp; ring

/-- Elementary `log((1+t)/(1-t))` lower/upper bounds for `0 < t < 1/2`. -/
lemma log_one_add_div_one_sub_bounds {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7) ≤ log ((1 + t) / (1 - t)) ∧
    log ((1 + t) / (1 - t)) ≤ 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / (9 * (1 - t ^ 2))) := by
  have hpoly_deriv (u : ℝ) :
      HasDerivAt (fun x : ℝ => 2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7))
        (2 * (1 + u ^ 2 + u ^ 4 + u ^ 6)) u := by
    have h := ((((hasDerivAt_id u).add ((hasDerivAt_pow 3 u).div_const 3)).add
      ((hasDerivAt_pow 5 u).div_const 5)).add
      ((hasDerivAt_pow 7 u).div_const 7)).const_mul 2
    exact (h.congr_of_eventuallyEq (.of_forall fun x => by dsimp)).congr_deriv (by ring)
  have hlo : 0 ≤ log ((1 + t) / (1 - t)) - 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7) := by
    let f : ℝ → ℝ := fun u =>
      log ((1 + u) / (1 - u)) - 2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7)
    have hf0 : f 0 = 0 := by simp [f]
    have hmono : MonotoneOn f (Set.Icc 0 (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
      · intro u hu
        have hcont_rat : ContinuousAt (fun x : ℝ => (1 + x) / (1 - x)) u :=
          (continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id) (by linarith [hu.2])
        have hlog : ContinuousAt (fun x : ℝ => log ((1 + x) / (1 - x))) u :=
          ContinuousAt.comp (g := log) (f := fun x : ℝ => (1 + x) / (1 - x))
            (Real.continuousAt_log (div_ne_zero (by linarith [hu.1]) (by linarith [hu.2]))) hcont_rat
        exact (hlog.sub (by fun_prop)).continuousWithinAt
      · intro u hu
        have hu' := interior_subset hu
        exact ((hasDerivAt_log_ratio (by linarith [hu'.1]) (by linarith [hu'.2])).sub
          (hpoly_deriv u)).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu' := interior_subset hu
        have hd : HasDerivAt f (2 / (1 - u ^ 2) - 2 * (1 + u ^ 2 + u ^ 4 + u ^ 6)) u :=
          (hasDerivAt_log_ratio (by linarith [hu'.1]) (by linarith [hu'.2])).sub (hpoly_deriv u)
        rw [hd.deriv]
        have hden : 0 < 1 - u ^ 2 := by nlinarith [hu'.1, hu'.2]
        rw [show 2 / (1 - u ^ 2) - 2 * (1 + u ^ 2 + u ^ 4 + u ^ 6) =
            2 * u ^ 8 / (1 - u ^ 2) by field_simp; ring]
        positivity
    have := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0.le, ht1⟩ ht0.le
    dsimp [f] at this hf0; linarith
  have hhi : log ((1 + t) / (1 - t)) - 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7) ≤
      2 * (t ^ 9 / (9 * (1 - t ^ 2))) := by
    let g : ℝ → ℝ := fun u =>
      2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / (9 * (1 - t ^ 2))) -
      log ((1 + u) / (1 - u))
    have hg0 : g 0 = 0 := by simp [g]
    have hg_deriv (u : ℝ) (hu1 : -1 < u) (hu2 : u < 1) :
        HasDerivAt g (2 * (1 + u ^ 2 + u ^ 4 + u ^ 6 + u ^ 8 / (1 - t ^ 2)) - 2 / (1 - u ^ 2)) u := by
      have h9 : HasDerivAt (fun x : ℝ => 2 * (x ^ 9 / (9 * (1 - t ^ 2))))
          (2 * (u ^ 8 / (1 - t ^ 2))) u := by
        have h := ((hasDerivAt_pow 9 u).div_const (9 * (1 - t ^ 2))).const_mul 2
        refine h.congr_deriv ?_
        have hden : 1 - t ^ 2 ≠ 0 := by nlinarith
        simp only [Nat.cast_ofNat]; field_simp
      have hp : HasDerivAt
          (fun x : ℝ => 2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 + x ^ 9 / (9 * (1 - t ^ 2))))
          (2 * (1 + u ^ 2 + u ^ 4 + u ^ 6 + u ^ 8 / (1 - t ^ 2))) u := by
        refine (((hpoly_deriv u).add h9).congr_of_eventuallyEq (.of_forall fun x => by dsimp; ring)).congr_deriv ?_
        ring
      exact hp.sub (hasDerivAt_log_ratio hu1 hu2)
    have hmono : MonotoneOn g (Set.Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
      · intro u hu
        have hcont_rat : ContinuousAt (fun x : ℝ => (1 + x) / (1 - x)) u :=
          (continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id) (by linarith [hu.2])
        have hlog : ContinuousAt (fun x : ℝ => log ((1 + x) / (1 - x))) u :=
          ContinuousAt.comp (g := log) (f := fun x : ℝ => (1 + x) / (1 - x))
            (Real.continuousAt_log (div_ne_zero (by linarith [hu.1]) (by linarith [hu.2]))) hcont_rat
        exact (ContinuousAt.sub (by fun_prop) hlog).continuousWithinAt
      · intro u hu
        have hu' := interior_subset hu
        exact (hg_deriv u (by linarith [hu'.1]) (by linarith [hu'.2])).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu' := interior_subset hu
        rw [(hg_deriv u (by linarith [hu'.1]) (by linarith [hu'.2])).deriv]
        have hden_u : 0 < 1 - u ^ 2 := by nlinarith [hu'.1, hu'.2]
        have hden_t : 0 < 1 - t ^ 2 := by nlinarith
        have hle_den : 1 - t ^ 2 ≤ 1 - u ^ 2 := by nlinarith [hu'.1, hu'.2]
        rw [show 2 * (1 + u ^ 2 + u ^ 4 + u ^ 6 + u ^ 8 / (1 - t ^ 2)) - 2 / (1 - u ^ 2) =
            2 * u ^ 8 * (1 / (1 - t ^ 2) - 1 / (1 - u ^ 2)) by field_simp; ring]
        exact mul_nonneg (by positivity) (sub_nonneg.mpr (one_div_le_one_div_of_le hden_t hle_den))
    have := hmono ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ ht0.le
    dsimp [g] at this hg0; linarith
  exact ⟨by linarith, by linarith⟩

lemma log2_bounds : (0.693147 : ℝ) < log 2 ∧ log 2 < 0.693148 := by
  exact ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

lemma log3_bounds : (1.098612 : ℝ) < log 3 ∧ log 3 < 1.098613 := by
  have hb := log_one_add_div_one_sub_bounds (t := (1 : ℝ) / 5) (by norm_num) (by norm_num)
  rw [show ((1 : ℝ) + 1 / 5) / (1 - 1 / 5) = 3 / 2 by norm_num,
      Real.log_div (by norm_num) (by norm_num)] at hb
  have h2lo : (0.6931471 : ℝ) < log 2 := by linarith [Real.log_two_gt_d9]
  have h2hi : log 2 < 0.6931472 := by linarith [Real.log_two_lt_d9]
  have hlo_n : (0.40546495 : ℝ) ≤ 2 * ((1 : ℝ) / 5 + ((1 : ℝ) / 5) ^ 3 / 3 + ((1 : ℝ) / 5) ^ 5 / 5 + ((1 : ℝ) / 5) ^ 7 / 7) := by
    norm_num
  have hhi_n : 2 * ((1 : ℝ) / 5 + ((1 : ℝ) / 5) ^ 3 / 3 + ((1 : ℝ) / 5) ^ 5 / 5 + ((1 : ℝ) / 5) ^ 7 / 7 +
      ((1 : ℝ) / 5) ^ 9 / (9 * (1 - ((1 : ℝ) / 5) ^ 2))) ≤ 0.4054652 := by norm_num
  have h1 : (0.40546495 : ℝ) ≤ log 3 - log 2 := hlo_n.trans hb.1
  have h3 : log 3 - log 2 ≤ 0.4054652 := hb.2.trans hhi_n
  exact ⟨by linarith, by linarith⟩

lemma log5_bounds : (1.609437 : ℝ) < log 5 ∧ log 5 < 1.609439 := by
  have hb := log_one_add_div_one_sub_bounds (t := (1 : ℝ) / 9) (by norm_num) (by norm_num)
  rw [show ((1 : ℝ) + 1 / 9) / (1 - 1 / 9) = 5 / 4 by norm_num,
      Real.log_div (by norm_num) (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hb
  have h2lo : (0.6931471 : ℝ) < log 2 := by linarith [Real.log_two_gt_d9]
  have h2hi : log 2 < 0.6931472 := by linarith [Real.log_two_lt_d9]
  push_cast at hb
  have hlo_n : (0.223143 : ℝ) ≤ 2 * ((1 : ℝ) / 9 + ((1 : ℝ) / 9) ^ 3 / 3 + ((1 : ℝ) / 9) ^ 5 / 5 + ((1 : ℝ) / 9) ^ 7 / 7) := by
    norm_num
  have hhi_n : 2 * ((1 : ℝ) / 9 + ((1 : ℝ) / 9) ^ 3 / 3 + ((1 : ℝ) / 9) ^ 5 / 5 + ((1 : ℝ) / 9) ^ 7 / 7 +
      ((1 : ℝ) / 9) ^ 9 / (9 * (1 - ((1 : ℝ) / 9) ^ 2))) ≤ 0.2231436 := by norm_num
  have h1 : (0.223143 : ℝ) ≤ log 5 - 2 * log 2 := hlo_n.trans hb.1
  have h3 : log 5 - 2 * log 2 ≤ 0.2231436 := hb.2.trans hhi_n
  exact ⟨by linarith, by linarith⟩

lemma chebA0_bounds : (0.92129 : ℝ) < chebA0 ∧ chebA0 < 0.92130 := by
  rw [chebA0_eq, show (30 : ℝ) = 2 * 3 * 5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  have h2 := log2_bounds
  have h3 := log3_bounds
  have h5 := log5_bounds
  constructor <;> linarith

/-- Helper: `|m log m - m - (x log x - x)| ≤ log x` when `0 ≤ x - m ≤ 1` and `1 ≤ m`. -/
lemma abs_xlogx_sub_le {x : ℝ} {m : ℕ} (hm : 1 ≤ m) (hlo : (m : ℝ) ≤ x) (hhi : x ≤ (m : ℝ) + 1) :
    (m : ℝ) * log m - m ≤ x * log x - x ∧
    x * log x - x ≤ (m : ℝ) * log m - m + log x := by
  have hd_xlogx (t : ℝ) (ht : 0 < t) : HasDerivAt (fun u : ℝ => u * log u - u) (log t) t := by
    have h := ((hasDerivAt_id t).mul (Real.hasDerivAt_log ht.ne')).sub (hasDerivAt_id t)
    refine (h.congr_of_eventuallyEq (.of_forall fun u => rfl)).congr_deriv ?_
    dsimp; field_simp; ring
  have hmono : MonotoneOn (fun t : ℝ => t * log t - t) (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · intro t ht
      have ht0 : 0 < t := by linarith [Set.mem_Ici.mp ht]
      exact (((continuousAt_id.mul (Real.continuousAt_log ht0.ne')).sub continuousAt_id)).continuousWithinAt
    · intro t ht
      have ht' : 1 < t := by simpa [interior_Ici] using ht
      exact (hd_xlogx t (by linarith)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : 1 < t := by simpa [interior_Ici] using ht
      rw [(hd_xlogx t (by linarith)).deriv]; exact Real.log_nonneg ht'.le
  have hanti : AntitoneOn (fun t : ℝ => (t * log t - t) - t * log x) (Set.Icc 1 x) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 1 x) ?_ ?_ ?_
    · intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      exact ((((continuousAt_id.mul (Real.continuousAt_log ht0.ne')).sub continuousAt_id).sub
        (continuousAt_id.mul continuousAt_const))).continuousWithinAt
    · intro t ht
      have ht' := interior_subset ht
      exact ((hd_xlogx t (by linarith [ht'.1])).sub
        ((hasDerivAt_id t).mul_const (log x))).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      have hsub : HasDerivAt (fun u : ℝ => (u * log u - u) - u * log x) (log t - 1 * log x) t :=
        (hd_xlogx t (by linarith [ht'.1])).sub ((hasDerivAt_id t).mul_const (log x))
      rw [hsub.deriv]; linarith [Real.log_le_log (by linarith [ht'.1]) ht'.2]
  constructor
  · exact hmono (Set.mem_Ici.mpr (Nat.one_le_cast.mpr hm)) (le_trans (Nat.one_le_cast.mpr hm) hlo) hlo
  · have hstep := hanti ⟨Nat.one_le_cast.mpr hm, hlo⟩ ⟨le_trans (Nat.one_le_cast.mpr hm) hlo, le_rfl⟩ hlo
    dsimp at hstep
    have hlog_nn : 0 ≤ log x := Real.log_nonneg (le_trans (Nat.one_le_cast.mpr hm) hlo)
    nlinarith

/-- Chebyshev's lower & upper factorial identity:
`S(n) := log(n!) + log((n/30)!) - log((n/2)!) - log((n/3)!) - log((n/5)!) = ∑_{k=1}^n chebG(n/k) Λ(k)`. -/
lemma chebS_eq_sum (n : ℕ) :
    log (n.factorial : ℝ) + log ((n / 30).factorial : ℝ) -
      log ((n / 2).factorial : ℝ) - log ((n / 3).factorial : ℝ) - log ((n / 5).factorial : ℝ) =
    ∑ k ∈ Finset.Icc 1 n, (chebG (n / k) : ℝ) * ArithmeticFunction.vonMangoldt k := by
  have hext (d : ℕ) (hd : 1 ≤ d) :
      log ((n / d).factorial : ℝ) =
        ∑ k ∈ Finset.Icc 1 n, ((n / d / k : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt k := by
    rw [log_factorial_eq_sum_vonMangoldt]
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.div_le_self n d)) fun k hk hnot => ?_
    simp only [Finset.mem_Icc] at hk hnot
    have : n / d < k := by omega
    rw [Nat.div_eq_of_lt this]; simp
  rw [log_factorial_eq_sum_vonMangoldt, hext 30 (by omega), hext 2 (by omega),
      hext 3 (by omega), hext 5 (by omega)]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [chebG, Nat.div_div_eq_div_mul, mul_comm _ k, Int.cast_sub, Int.cast_add, Int.cast_natCast]
  ring

lemma chebS_bounds {n : ℕ} (hn : 30 ≤ n) :
    chebA0 * n - 8 * log n - 10 ≤
      log (n.factorial : ℝ) + log ((n / 30).factorial : ℝ) -
        log ((n / 2).factorial : ℝ) - log ((n / 3).factorial : ℝ) - log ((n / 5).factorial : ℝ) ∧
    log (n.factorial : ℝ) + log ((n / 30).factorial : ℝ) -
      log ((n / 2).factorial : ℝ) - log ((n / 3).factorial : ℝ) - log ((n / 5).factorial : ℝ) ≤
      chebA0 * n + 8 * log n + 10 := by
  have hlog_n : 0 ≤ log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hb_div (d : ℕ) (hd : 1 ≤ d) (hdn : d ≤ n) :
      (n : ℝ) / d * log ((n : ℝ) / d) - (n : ℝ) / d - log n ≤ log ((n / d).factorial : ℝ) ∧
      log ((n / d).factorial : ℝ) ≤ (n : ℝ) / d * log ((n : ℝ) / d) - (n : ℝ) / d + log n + 1 := by
    have hm : 1 ≤ n / d := Nat.div_pos hdn (by omega)
    have hlo_d : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d := Nat.cast_div_le
    have hhi_d : (n : ℝ) / d ≤ ((n / d : ℕ) : ℝ) + 1 := by
      have h1 : n < (n / d + 1) * d := by
        have := Nat.div_add_mod n d; have := Nat.mod_lt n (by omega : 0 < d); nlinarith
      have h2 : (n : ℝ) < ((n / d : ℕ) + 1) * (d : ℝ) := by exact_mod_cast h1
      have : (n : ℝ) / d < (n / d : ℕ) + 1 := (div_lt_iff₀ (Nat.cast_pos.mpr (by omega))).mpr h2
      linarith
    have hx := abs_xlogx_sub_le hm hlo_d hhi_d
    have hlog_d_le : log ((n : ℝ) / d) ≤ log n :=
      Real.log_le_log (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
        (div_le_self (Nat.cast_nonneg n) (by exact_mod_cast hd))
    have hlog_m_le : log ((n / d : ℕ) : ℝ) ≤ log n :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.div_le_self n d)
    constructor
    · linarith [log_factorial_ge hm]
    · linarith [log_factorial_le hm]
  have h1 := hb_div 1 (by omega) (by omega)
  have h30 := hb_div 30 (by omega) (by omega)
  have h2 := hb_div 2 (by omega) (by omega)
  have h3 := hb_div 3 (by omega) (by omega)
  have h5 := hb_div 5 (by omega) (by omega)
  simp only [Nat.div_one, Nat.cast_one, div_one] at h1
  have hident :
      (n : ℝ) * log n - n + ((n : ℝ) / 30 * log ((n : ℝ) / 30) - (n : ℝ) / 30) -
        ((n : ℝ) / 2 * log ((n : ℝ) / 2) - (n : ℝ) / 2) -
        ((n : ℝ) / 3 * log ((n : ℝ) / 3) - (n : ℝ) / 3) -
        ((n : ℝ) / 5 * log ((n : ℝ) / 5) - (n : ℝ) / 5) = chebA0 * n := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Real.log_div hn0 (by norm_num), Real.log_div hn0 (by norm_num),
        Real.log_div hn0 (by norm_num), Real.log_div hn0 (by norm_num), chebA0_eq]
    ring
  constructor <;> linarith

/-- **Chebyshev's sharp lower bound**: `0.92129 * n - 8 * log n - 10 ≤ ψ n` for all `n ≥ 30`. -/
theorem psi_ge_chebyshev_nat {n : ℕ} (hn : 30 ≤ n) :
    0.92129 * (n : ℝ) - 8 * log n - 10 ≤ Chebyshev.psi n := by
  have h1 := (chebS_bounds hn).1
  rw [chebS_eq_sum] at h1
  have h2 : ∑ k ∈ Finset.Icc 1 n, (chebG (n / k) : ℝ) * ArithmeticFunction.vonMangoldt k ≤
      Chebyshev.psi n := by
    rw [Chebyshev.psi, show Finset.Ioc 0 ⌊(n : ℝ)⌋₊ = Finset.Icc 1 n by
      rw [Nat.floor_natCast]; ext k; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega]
    refine Finset.sum_le_sum fun k _ => ?_
    have hgl : (chebG (n / k) : ℝ) ≤ 1 := by exact_mod_cast chebG_le_one (n / k)
    have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt k := ArithmeticFunction.vonMangoldt_nonneg
    nlinarith
  have hA := chebA0_bounds.1
  nlinarith

theorem psi_ge_chebyshev {x : ℝ} (hx : 31 ≤ x) :
    0.92129 * x - 8 * log x - 12 ≤ Chebyshev.psi x := by
  have hn : 30 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have h := psi_ge_chebyshev_nat hn
  rw [← Chebyshev.psi_eq_psi_coe_floor] at h
  have hfl : x - 1 < (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
  have hfle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlog : log (⌊x⌋₊ : ℝ) ≤ log x := Real.log_le_log (by exact_mod_cast (by omega : 0 < ⌊x⌋₊)) hfle
  linarith

/-- **Chebyshev's sharp upper bound**: `ψ x - ψ (x / 6) ≤ chebA0 * x + 8 * log x + 10`
for `x ≥ 31`, yielding `ψ x ≤ 1.11 * x` for all sufficiently large `x`! -/
theorem psi_sub_psi_div_six_le {n : ℕ} (hn : 30 ≤ n) :
    Chebyshev.psi n - Chebyshev.psi (n / 6 : ℕ) ≤ chebA0 * n + 8 * log n + 10 := by
  have h1 := (chebS_bounds hn).2
  rw [chebS_eq_sum] at h1
  have h2 : Chebyshev.psi n - Chebyshev.psi (n / 6 : ℕ) ≤
      ∑ k ∈ Finset.Icc 1 n, (chebG (n / k) : ℝ) * ArithmeticFunction.vonMangoldt k := by
    rw [Chebyshev.psi, Chebyshev.psi,
        show Finset.Ioc 0 ⌊(n : ℝ)⌋₊ = Finset.Icc 1 n by
          rw [Nat.floor_natCast]; ext k; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega,
        show Finset.Ioc 0 ⌊((n / 6 : ℕ) : ℝ)⌋₊ = Finset.Icc 1 (n / 6) by
          rw [Nat.floor_natCast]; ext k; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega]
    rw [← Finset.sum_sdiff (Finset.Icc_subset_Icc_right (Nat.div_le_self n 6))]
    simp only [add_sub_cancel_right]
    calc ∑ k ∈ Finset.Icc 1 n \ Finset.Icc 1 (n / 6), ArithmeticFunction.vonMangoldt k
        = ∑ k ∈ Finset.Icc 1 n,
            (if 1 ≤ n / k ∧ n / k ≤ 5 then (1 : ℝ) else 0) * ArithmeticFunction.vonMangoldt k := by
          simp_rw [ite_mul, one_mul, zero_mul]
          rw [← Finset.sum_filter]
          have hset : Finset.Icc 1 n \ Finset.Icc 1 (n / 6) =
              (Finset.Icc 1 n).filter (fun k => 1 ≤ n / k ∧ n / k ≤ 5) := by
            ext k; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_filter]
            constructor
            · rintro ⟨⟨hk1, hkn⟩, hnot⟩
              have hkgt : n / 6 < k := by omega
              refine ⟨⟨hk1, hkn⟩, Nat.div_pos hkn (by omega), ?_⟩
              by_contra h6; push Not at h6
              have : 6 * k ≤ n := by
                have := Nat.div_mul_le_self n k; nlinarith
              have : k ≤ n / 6 := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
              omega
            · rintro ⟨⟨hk1, hkn⟩, _, hle5⟩
              refine ⟨⟨hk1, hkn⟩, fun ⟨_, hk6⟩ => ?_⟩
              have : 6 * k ≤ n := by
                have := (Nat.le_div_iff_mul_le (by omega)).mp hk6; linarith
              have : 6 ≤ n / k := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
              omega
          rw [hset]
      _ ≤ ∑ k ∈ Finset.Icc 1 n, (chebG (n / k) : ℝ) * ArithmeticFunction.vonMangoldt k := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hge : ((if 1 ≤ n / k ∧ n / k ≤ 5 then (1 : ℤ) else 0) : ℝ) ≤ (chebG (n / k) : ℝ) := by
            exact_mod_cast chebG_ge_one_sub (n / k)
          have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt k := ArithmeticFunction.vonMangoldt_nonneg
          calc (if 1 ≤ n / k ∧ n / k ≤ 5 then (1 : ℝ) else 0) * ArithmeticFunction.vonMangoldt k
              = ((if 1 ≤ n / k ∧ n / k ≤ 5 then (1 : ℤ) else 0) : ℝ) * ArithmeticFunction.vonMangoldt k := by
                  split_ifs <;> simp
            _ ≤ (chebG (n / k) : ℝ) * ArithmeticFunction.vonMangoldt k := by gcongr
  linarith

/-- Helper: `ψ y ≤ 2 * y` for all `y ≥ 1000`. -/
lemma psi_le_two_mul {y : ℝ} (hy : 1000 ≤ y) : Chebyshev.psi y ≤ 2 * y := by
  have h1 := Chebyshev.psi_le (by linarith : 1 ≤ y)
  have hlog4 : log (4 : ℝ) < 1.4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    linarith [log2_bounds.2]
  have hlog_y : log y ≤ 2 * y ^ ((1 : ℝ) / 4) * 2 := by
    have := Real.log_le_rpow_div (x := y) (ε := 1 / 4) (by linarith) (by norm_num)
    linarith
  -- Actually simpler: log y = 4 * log (y^(1/4)) <= 4 * (y^(1/4) - 1) <= 4 * y^(1/4)
  -- At y = 1000: y^(1/4) >= 5.62, 2*log y / sqrt y <= 8 / y^(1/4) <= 8/5.62 = 1.42;
  -- Use eps = 1/3 at y = 2000 or just log y <= 10 + (y/1000)^(1/2) -> check log y <= 0.3 * sqrt y:
  -- since d/dy (0.3 sqrt y - log y) = 0.15/sqrt y - 1/y = (0.15 sqrt y - 1)/y >= 0 for sqrt y >= 7 (y >= 49)!
  have hlog_sq : log y ≤ 0.3 * y.sqrt := by
    let f : ℝ → ℝ := fun t => 0.3 * t.sqrt - log t
    have hsqrt_deriv (t : ℝ) (ht : 0 < t) : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := by
      have h := (Real.hasDerivAt_rpow_const (x := t) (p := (1 : ℝ) / 2) (Or.inl ht.ne')).congr_of_eventuallyEq
        (.of_forall fun u => Real.sqrt_eq_rpow u)
      refine h.congr_deriv ?_
      rw [show (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg ht.le,
          ← Real.sqrt_eq_rpow]; ring
    have hmono : MonotoneOn f (Set.Ici 1000) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 1000) ?_ ?_ ?_
      · intro t ht
        have ht0 : 0 < t := by linarith [Set.mem_Ici.mp ht]
        exact ((continuousAt_const.mul (Real.continuous_sqrt.continuousAt)).sub
          (Real.continuousAt_log ht0.ne')).continuousWithinAt
      · intro t ht
        have ht' : 1000 < t := by simpa [interior_Ici] using ht
        exact (((hsqrt_deriv t (by linarith)).const_mul 0.3).sub
          (Real.hasDerivAt_log (by linarith))).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : 1000 < t := by simpa [interior_Ici] using ht
        have hd : HasDerivAt f (0.3 * (1 / (2 * Real.sqrt t)) - t⁻¹) t :=
          ((hsqrt_deriv t (by linarith)).const_mul 0.3).sub (Real.hasDerivAt_log (by linarith))
        rw [hd.deriv]
        have hst : (31 : ℝ) ≤ Real.sqrt t := Real.le_sqrt_of_sq_le (by linarith)
        have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt (by linarith)
        have heq : 0.3 * (1 / (2 * Real.sqrt t)) - t⁻¹ = (0.15 * Real.sqrt t - 1) / t := by
          field_simp; nlinarith
        rw [heq]; exact div_nonneg (by linarith) (by linarith)
    have hf1000 : 0 ≤ f 1000 := by
      dsimp [f]
      have hst : (31 : ℝ) ≤ Real.sqrt 1000 := Real.le_sqrt_of_sq_le (by norm_num)
      have hlog1000 : log (1000 : ℝ) < 7 := by
        rw [show (1000 : ℝ) = 2 ^ 3 * 5 ^ 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
            Real.log_pow, Real.log_pow]
        push_cast
        linarith [log2_bounds.2, log5_bounds.2]
      linarith
    have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
    dsimp [f] at this hf1000; linarith
  have hsq : y.sqrt ^ 2 = y := Real.sq_sqrt (by linarith)
  nlinarith [Real.sqrt_nonneg y]

/-- Explicit `θ x` lower bound: `0.920 * x ≤ θ x` for all `x ≥ 10 ^ 8` and
`0.918 * x ≤ θ x` for all `x ≥ 10 ^ 7`. -/
lemma psi_sub_theta_le_of_1e7 {x : ℝ} (hx : 10 ^ 7 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 6 * x.sqrt := by
  have hdiff := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  have hx0 : 0 ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have h2 : Chebyshev.psi (x ^ ((2 : ℝ)⁻¹)) ≤ 2 * x.sqrt := by
    rw [show (2 : ℝ)⁻¹ = (1 : ℝ) / 2 by norm_num, ← Real.sqrt_eq_rpow]
    exact psi_le_two_mul (Real.le_sqrt_of_sq_le (by linarith))
  have h3 : Chebyshev.psi (x ^ ((3 : ℝ)⁻¹)) ≤ 2 * x.sqrt := by
    have hle : x ^ ((3 : ℝ)⁻¹) ≤ x.sqrt := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    by_cases h1000 : 1000 ≤ x ^ ((3 : ℝ)⁻¹)
    · exact (psi_le_two_mul h1000).trans (by linarith)
    · push Not at h1000
      have h1 := Chebyshev.psi_le_const_mul_self (x := x ^ ((3 : ℝ)⁻¹)) (by positivity)
      have hlog4 : log (4 : ℝ) < 1.4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; linarith [log2_bounds.2]
      have hst : (3162 : ℝ) ≤ x.sqrt := Real.le_sqrt_of_sq_le (by linarith)
      nlinarith [Real.rpow_nonneg hx0 ((3 : ℝ)⁻¹)]
  have h5 : Chebyshev.psi (x ^ ((5 : ℝ)⁻¹)) ≤ 2 * x.sqrt := by
    have hle : x ^ ((5 : ℝ)⁻¹) ≤ x.sqrt := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    by_cases h1000 : 1000 ≤ x ^ ((5 : ℝ)⁻¹)
    · exact (psi_le_two_mul h1000).trans (by linarith)
    · push Not at h1000
      have h1 := Chebyshev.psi_le_const_mul_self (x := x ^ ((5 : ℝ)⁻¹)) (by positivity)
      have hlog4 : log (4 : ℝ) < 1.4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; linarith [log2_bounds.2]
      have hst : (3162 : ℝ) ≤ x.sqrt := Real.le_sqrt_of_sq_le (by linarith)
      nlinarith [Real.rpow_nonneg hx0 ((5 : ℝ)⁻¹)]
  linarith

theorem theta_ge_0919 {x : ℝ} (hx : 10 ^ 7 ≤ x) :
    0.919 * x ≤ Chebyshev.theta x := by
  have hpsi := psi_ge_chebyshev (by linarith)
  have hsub := psi_sub_theta_le_of_1e7 hx
  have hst : (3162 : ℝ) ≤ x.sqrt := Real.le_sqrt_of_sq_le (by linarith)
  have hsq : x.sqrt ^ 2 = x := Real.sq_sqrt (by linarith)
  have hlog : 8 * log x + 12 ≤ 0.0003 * x := by
    have h1 := Real.log_le_rpow_div (x := x) (ε := 1 / 2) (by linarith) (by norm_num)
    rw [← Real.sqrt_eq_rpow] at h1
    -- Actually log x <= 0.3 * sqrt x (from psi_le_two_mul proof idea? Use eps = 1/4: log x <= 4 * x^(1/4), 32*x^(1/4) <= 0.0003*x needs x^(3/4) >= 1.1e5, at 10^7 it is 1.77e5!)
    have hq : log x ≤ 4 * x ^ ((1 : ℝ) / 4) := by
      have := Real.log_le_rpow_div (x := x) (ε := 1 / 4) (by linarith) (by norm_num); linarith
    have hx14_ge : (56 : ℝ) ≤ x ^ ((1 : ℝ) / 4) := by
      have h56 : (56 : ℝ) ^ (4 : ℝ) ≤ x := by norm_num; linarith
      calc (56 : ℝ) = ((56 : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ x ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) h56 (by norm_num)
    have hpow : (x ^ ((1 : ℝ) / 4)) ^ 4 = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    nlinarith [sq_nonneg (x ^ ((1 : ℝ) / 4) - 56), Real.rpow_nonneg (by linarith : 0 ≤ x) ((1 : ℝ) / 4)]
  -- 6 / 3162 = 0.001898; 0.92129 - 0.00190 - 0.00030 = 0.91909 > 0.919!
  nlinarith

theorem theta_ge_0920 {x : ℝ} (hx : 10 ^ 8 ≤ x) :
    0.9205 * x ≤ Chebyshev.theta x := by
  have hpsi := psi_ge_chebyshev (by linarith)
  have hsub := psi_sub_theta_le_of_1e7 (show (10 : ℝ) ^ 7 ≤ x by linarith)
  have hst : (10000 : ℝ) ≤ x.sqrt := Real.le_sqrt_of_sq_le (by linarith)
  have hsq : x.sqrt ^ 2 = x := Real.sq_sqrt (by linarith)
  have hlog : 8 * log x + 12 ≤ 0.0001 * x := by
    have hq : log x ≤ 4 * x ^ ((1 : ℝ) / 4) := by
      have := Real.log_le_rpow_div (x := x) (ε := 1 / 4) (by linarith) (by norm_num); linarith
    have hx14_ge : (100 : ℝ) ≤ x ^ ((1 : ℝ) / 4) := by
      have h100 : (100 : ℝ) ^ (4 : ℝ) ≤ x := by norm_num; linarith
      calc (100 : ℝ) = ((100 : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ x ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) h100 (by norm_num)
    have hpow : (x ^ ((1 : ℝ) / 4)) ^ 4 = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    nlinarith [sq_nonneg (x ^ ((1 : ℝ) / 4) - 100), Real.rpow_nonneg (by linarith : 0 ≤ x) ((1 : ℝ) / 4)]
  -- 6 / 10000 = 0.00060; 0.92129 - 0.00060 - 0.00010 = 0.92059 > 0.9205!
  nlinarith

/-- Explicit Abel-boosted prime-counting lower bound:
`c * (1 + (1 - a / x) / log x) * x / log x ≤ π ⌊x⌋₊` whenever `θ t ≥ c * t` for all `t ≥ a`. -/
lemma pi_ge_of_theta_ge {c a x : ℝ} (hc : 0 < c) (ha : 2 ≤ a) (hax : a ≤ x)
    (hθ : ∀ t : ℝ, a ≤ t → c * t ≤ Chebyshev.theta t) :
    c * (1 + (1 - a / x) / log x) * x / log x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have hx2 : 2 ≤ x := ha.trans hax
  have hlogx : 0 < log x := Real.log_pos (by linarith)
  rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral hx2]
  have h1 : c * x / log x ≤ Chebyshev.theta x / log x := by
    gcongr; exact hθ x hax
  have hint_nonneg : 0 ≤ ∫ t in (2 : ℝ)..a, Chebyshev.theta t / (t * log t ^ 2) :=
    intervalIntegral.integral_nonneg ha fun t ht =>
      div_nonneg (Chebyshev.theta_nonneg t) (mul_nonneg (by linarith [ht.1]) (sq_nonneg _))
  have hint_split : ∫ t in (2 : ℝ)..x, Chebyshev.theta t / (t * log t ^ 2) =
      (∫ t in (2 : ℝ)..a, Chebyshev.theta t / (t * log t ^ 2)) +
      (∫ t in a..x, Chebyshev.theta t / (t * log t ^ 2)) := by
    symm
    refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le ha]
      exact Chebyshev.integrableOn_theta_div_id_mul_log_sq a
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hax]
      exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq x).mono_set
        (Set.Icc_subset_Icc_left ha)
  have hint_tail : c * (x - a) / log x ^ 2 ≤ ∫ t in a..x, Chebyshev.theta t / (t * log t ^ 2) := by
    calc c * (x - a) / log x ^ 2
        = ∫ _t in a..x, c / log x ^ 2 := by simp; ring
      _ ≤ ∫ t in a..x, Chebyshev.theta t / (t * log t ^ 2) := by
          refine intervalIntegral.integral_mono_on hax intervalIntegrable_const ?_ fun t ht => ?_
          · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hax]
            exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq x).mono_set
              (Set.Icc_subset_Icc_left ha)
          · have ht0 : 0 < t := by linarith [ht.1]
            have hlogt : 0 < log t := Real.log_pos (by linarith [ht.1])
            have hle_log : log t ≤ log x := Real.log_le_log ht0 ht.2
            calc c / log x ^ 2 ≤ c / log t ^ 2 := by gcongr
              _ = (c * t) / (t * log t ^ 2) := by field_simp
              _ ≤ Chebyshev.theta t / (t * log t ^ 2) := by gcongr; exact hθ t ht.1
  have heq : c * (1 + (1 - a / x) / log x) * x / log x =
      c * x / log x + c * (x - a) / log x ^ 2 := by
    have hx0 : x ≠ 0 := by linarith
    field_simp
  linarith

theorem pi_ge_chebyshev_09205 {x : ℝ} (hx : 10 ^ 8 ≤ x) :
    0.9205 * (1 + (1 - 10 ^ 8 / x) / log x) * x / log x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) :=
  pi_ge_of_theta_ge (by norm_num) (by norm_num) hx (fun _ ht => theta_ge_0920 ht)

theorem pi_ge_chebyshev_092 {x : ℝ} (hx : 10 ^ 8 ≤ x) :
    0.92 * x / log x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have h := pi_ge_chebyshev_09205 hx
  have hlog : 0 < log x := Real.log_pos (by linarith)
  have h1 : 0 ≤ (1 - 10 ^ 8 / x) / log x := by
    refine div_nonneg ?_ hlog.le
    have : 10 ^ 8 / x ≤ 1 := (div_le_one (by linarith)).mpr hx
    linarith
  have h2 : 0.92 * x / log x ≤ 0.9205 * (1 + (1 - 10 ^ 8 / x) / log x) * x / log x := by
    refine div_le_div_of_nonneg_right ?_ hlog.le
    nlinarith
  linarith

end Erdos320Proofs

end
end

/-! ### Upstream module `Erdos320Proofs/UpperBound.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Tight Upper Bound for Erdős Problem #320

Implements Thomas Bloom's simplification of Bleicher–Erdős (1976) [BlEr76b] (as outlined on
`erdosproblems.com/320`), using Mertens' First Theorem (`mertens_first`) to obtain exact leading
constant `1` in the recursive inequality

`s*(x) ≤ A + (log^[3] x + B) * s*(log x)`

for `x ≥ X₀`, where `s*(x) = sup_{3 ≤ n ≤ ⌊x⌋} (log n / n) * log (S n)`.
Iterating `rdepth x` times and bounding `∑_{j=3}^{rdepth x} 1 / log^[j] x ≤ 2` yields

`log (S N) ≤ C * erdos_320.answer N`

for all sufficiently large `N`, with zero dependence on the Prime Number Theorem.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

section

open _root_.Real _root_.Filter
open _root_.Nat hiding log
open scoped _root_.Finset BigOperators

namespace Erdos320Proofs

/-! ## Smooth-part factorization bound for `S N` -/

lemma harmonic_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n ≤ 1 + log N := by
  induction N with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      have hsub : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsub, Finset.sum_insert (by simp)]
      have hih := ih hm
      have hstep := one_div_succ_le_log_succ_sub (x := (m + 1 : ℝ)) (by positivity)
      have h1 : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
      rw [h1] at hstep
      have hih' : ∑ n ∈ Finset.Icc 1 (m + 1), (1 : ℝ) / n ≤ 1 + log ((m : ℝ) + 1) := by
        simpa using hih
      push_cast; rw [h1]; linarith

/-- Smooth-vs-large-prime splitting bound: if `1 ≤ y ≤ N` and `N < y ^ 2` (so no integer `≤ N`
has two distinct prime factors `> y`), then
`S N ≤ (1 + ⌊L * (1 + log N)⌋₊) * ∏ p ∈ primesLE N \ primesLE ⌊y⌋₊, S (N / p)`,
where `L = ∏ p ∈ primesLE ⌊y⌋₊, p ^ (Nat.log p N)`. -/
lemma S_le_smooth_mul_large_primes {N : ℕ} {y : ℝ} (hy1 : 1 ≤ y) (hN : (N : ℝ) < y ^ 2) :
    let L : ℕ := ∏ p ∈ (⌊y⌋₊).primesLE, p ^ Nat.log p N
    let P_large : Finset ℕ := N.primesLE \ (⌊y⌋₊).primesLE
    S N ≤ (1 + ⌊(L : ℝ) * (1 + log N)⌋₊) * ∏ p ∈ P_large, S (N / p) := by
  intro L P_large
  classical
  by_cases hN0 : N = 0
  · subst hN0
    have hS0 : S 0 = 1 := by simp [S]
    rw [hS0]
    have hprod1 : ∏ p ∈ P_large, S (0 / p) = 1 :=
      Finset.prod_eq_one fun p _ => by simp [S]
    rw [hprod1, mul_one]; omega
  have hN1 : 1 ≤ N := by omega
  have hL_pos : 0 < L :=
    Finset.prod_pos fun p hp => pow_pos (Nat.mem_primesLE.mp hp).2.pos _
  -- Every n ∈ Icc 1 N is either ⌊y⌋₊-smooth (divides L) or divisible by a unique p ∈ P_large
  let I_smooth : Finset ℕ := (Finset.Icc 1 N).filter (fun n => ∀ p ∈ P_large, ¬ p ∣ n)
  let I_p (p : ℕ) : Finset ℕ := (Finset.Icc 1 N).filter (fun n => p ∣ n)
  have hno_two : ∀ n ∈ Finset.Icc 1 N, ∀ p ∈ P_large, ∀ q ∈ P_large, p ∣ n → q ∣ n → p = q := by
    intro n hn p hp q hq hpn hqn
    by_contra hne
    have hpp := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
    have hqp := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hq).1).2
    have hpgt : y < p := by
      by_contra hle; push Not at hle
      exact (Finset.mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨Nat.le_floor hle, hpp⟩)
    have hqgt : y < q := by
      by_contra hle; push Not at hle
      exact (Finset.mem_sdiff.mp hq).2 (Nat.mem_primesLE.mpr ⟨Nat.le_floor hle, hqp⟩)
    have hcop : p.Coprime q := (Nat.coprime_primes hpp hqp).mpr hne
    have hmul_dvd : p * q ∣ n := hcop.mul_dvd_of_dvd_of_dvd hpn hqn
    have hle_n : p * q ≤ N := (Nat.le_of_dvd (Finset.mem_Icc.mp hn).1 hmul_dvd).trans (Finset.mem_Icc.mp hn).2
    have hle_r : (p : ℝ) * q ≤ N := by exact_mod_cast hle_n
    nlinarith
  have hdvd_L : ∀ n ∈ I_smooth, n ∣ L := by
    intro n hn
    obtain ⟨hnI, hnsm⟩ := Finset.mem_filter.mp hn
    have hn1 := (Finset.mem_Icc.mp hnI).1
    have hnN := (Finset.mem_Icc.mp hnI).2
    have hn0 : n ≠ 0 := by omega
    have hL0 : L ≠ 0 := hL_pos.ne'
    rw [← Nat.factorization_le_iff_dvd hn0 hL0]
    intro p
    by_cases hp : p.Prime
    · have hL_fac : L.factorization p = if p ∈ (⌊y⌋₊).primesLE then Nat.log p N else 0 := by
        dsimp [L]
        have hfac_prod : ∀ s : Finset ℕ, (∀ q ∈ s, q.Prime) →
            (∏ q ∈ s, q ^ Nat.log q N).factorization p =
              if p ∈ s then Nat.log p N else 0 := by
          intro s
          induction s using Finset.cons_induction with
          | empty => intro _; simp
          | cons a s ha ih =>
            intro hprimes
            have hap : a.Prime := hprimes a (Finset.mem_cons_self _ _)
            have hrest : ∀ q ∈ s, q.Prime := fun q hq => hprimes q (Finset.mem_cons_of_mem hq)
            rw [Finset.prod_cons, Nat.factorization_mul (pow_ne_zero _ hap.ne_zero)
                  (Finset.prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (hrest q hq).ne_zero),
                Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
                hap.factorization, Finsupp.single_apply, ih hrest]
            by_cases hpa : a = p
            · subst hpa; simp [ha]
            · simp [hpa, Ne.symm hpa]
        exact hfac_prod (⌊y⌋₊).primesLE fun q hq => (Nat.mem_primesLE.mp hq).2
      rw [hL_fac]
      by_cases hd : p ∣ n
      · have hple_N : p ≤ N := (Nat.le_of_dvd hn1 hd).trans hnN
        have hpmem : p ∈ (⌊y⌋₊).primesLE := by
          by_contra hnot
          exact hnsm p (Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hple_N, hp⟩, hnot⟩) hd
        simp [hpmem]
        exact Nat.le_log_of_pow_le hp.one_lt ((Nat.le_of_dvd hn1 (Nat.ordProj_dvd n p)).trans hnN)
      · rw [Nat.factorization_eq_zero_of_not_dvd hd]; exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime n hp]; exact Nat.zero_le _
  -- Bound the smooth image cardinality
  let E_sm : Finset ℚ := I_smooth.powerset.image fun (A : Finset ℕ) => ∑ n ∈ A, (1 : ℚ) / n
  have hEsm_card : #E_sm ≤ 1 + ⌊(L : ℝ) * (1 + log N)⌋₊ := by
    let f : ℚ → ℕ := fun q => (q * (L : ℚ)).num.toNat
    have hinj : Set.InjOn f E_sm := by
      intro q₁ hq₁ q₂ hq₂ hf
      have hden_one : ∀ q ∈ E_sm, ∃ k : ℕ, q * (L : ℚ) = k := by
        intro q hq
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hq
        refine ⟨∑ n ∈ A, L / n, ?_⟩
        rw [Finset.sum_mul, Nat.cast_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hnd := hdvd_L n (Finset.mem_powerset.mp hA hn)
        have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_powerset.mp hA hn)).1).1; omega)
        rw [Nat.cast_div hnd hn0]; ring
      obtain ⟨k₁, hk₁⟩ := hden_one q₁ hq₁
      obtain ⟨k₂, hk₂⟩ := hden_one q₂ hq₂
      have hf1 : f q₁ = k₁ := by simp [f, hk₁]
      have hf2 : f q₂ = k₂ := by simp [f, hk₂]
      rw [hf1, hf2] at hf
      have hL0 : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
      have : q₁ * L = q₂ * L := by rw [hk₁, hk₂, hf]
      exact mul_right_cancel₀ hL0 this
    have hmap : E_sm.image f ⊆ Finset.range (1 + ⌊(L : ℝ) * (1 + log N)⌋₊) := by
      intro m hm
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hq
      have hsubA : A ⊆ Finset.Icc 1 N := (Finset.mem_powerset.mp hA).trans (Finset.filter_subset _ _)
      let k : ℕ := ∑ n ∈ A, L / n
      have hk_eq : (∑ n ∈ A, (1 : ℚ) / n) * (L : ℚ) = (k : ℚ) := by
        simp only [k, Finset.sum_mul, Nat.cast_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hnd := hdvd_L n (Finset.mem_powerset.mp hA hn)
        have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by
          have := (Finset.mem_Icc.mp (hsubA hn)).1; omega)
        rw [Nat.cast_div hnd hn0]; ring
      have hfk : f (∑ n ∈ A, (1 : ℚ) / n) = k := by
        dsimp only [f]; rw [hk_eq, Rat.num_natCast, Int.toNat_natCast]
      rw [hfk, Finset.mem_range]
      have hk_le : (k : ℝ) ≤ (L : ℝ) * (1 + log N) := by
        calc (k : ℝ) = (L : ℝ) * ∑ n ∈ A, (1 : ℝ) / n := by
              simp only [k, Nat.cast_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun n hn => ?_
              have hnd := hdvd_L n (Finset.mem_powerset.mp hA hn)
              have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by
                have := (Finset.mem_Icc.mp (hsubA hn)).1; omega)
              rw [Nat.cast_div hnd hn0]; ring
          _ ≤ (L : ℝ) * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n := by
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg L)
              exact Finset.sum_le_sum_of_subset_of_nonneg hsubA fun _ _ _ => by positivity
          _ ≤ (L : ℝ) * (1 + log N) := by gcongr; exact harmonic_le_one_add_log hN1
      have : k ≤ ⌊(L : ℝ) * (1 + log N)⌋₊ := Nat.le_floor hk_le
      omega
    calc #E_sm = #(E_sm.image f) := (Finset.card_image_of_injOn hinj).symm
      _ ≤ #(Finset.range (1 + ⌊(L : ℝ) * (1 + log N)⌋₊)) := Finset.card_le_card hmap
      _ = 1 + ⌊(L : ℝ) * (1 + log N)⌋₊ := Finset.card_range _
  -- Map E_sm × Π_{p ∈ P_large} E (N / p) onto E N
  let T : Finset (ℚ × ((p : P_large) → ℚ)) := E_sm ×ˢ Fintype.piFinset (fun p : P_large => E (N / p.1))
  let Φ : (ℚ × ((p : P_large) → ℚ)) → ℚ := fun ⟨q₀, g⟩ =>
    q₀ + ∑ p : P_large, (1 : ℚ) / (p.1 : ℚ) * g p
  have hsub_img : E N ⊆ T.image Φ := by
    intro q hq
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hq
    have hA' : A ⊆ Finset.Icc 1 N := Finset.mem_powerset.mp hA
    let A₀ : Finset ℕ := A.filter (fun n => ∀ p ∈ P_large, ¬ p ∣ n)
    let B (p : ℕ) : Finset ℕ := (A.filter (fun n => p ∣ n)).image (fun n => n / p)
    have hq0 : ∑ n ∈ A₀, (1 : ℚ) / n ∈ E_sm :=
      Finset.mem_image.mpr ⟨A₀, Finset.mem_powerset.mpr fun n hn => by
        obtain ⟨hnA, hns⟩ := Finset.mem_filter.mp hn
        exact Finset.mem_filter.mpr ⟨hA' hnA, hns⟩, rfl⟩
    have hgp : ∀ p : P_large, ∑ k ∈ B p.1, (1 : ℚ) / k ∈ E (N / p.1) := fun p => by
      refine Finset.mem_image.mpr ⟨B p.1, Finset.mem_powerset.mpr fun k hk => ?_, rfl⟩
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hnA, hpd⟩ := Finset.mem_filter.mp hn
      have hnI := Finset.mem_Icc.mp (hA' hnA)
      have hpp := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp p.2).1).2
      refine Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hnI.1 hpd) hpp.pos,
        Nat.div_le_div_right hnI.2⟩
    refine Finset.mem_image.mpr ⟨⟨∑ n ∈ A₀, (1 : ℚ) / n, fun p => ∑ k ∈ B p.1, (1 : ℚ) / k⟩,
      Finset.mem_product.mpr ⟨hq0, Fintype.mem_piFinset.mpr hgp⟩, ?_⟩
    dsimp [Φ]
    -- Show A is the disjoint union of A₀ and {n ∈ A : p ∣ n} for p ∈ P_large
    have hsum_p : ∀ p : P_large,
        (1 : ℚ) / p.1 * ∑ k ∈ B p.1, (1 : ℚ) / k =
        ∑ n ∈ A.filter (fun n => p.1 ∣ n), (1 : ℚ) / n := fun p => by
      have hpp := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp p.2).1).2
      rw [Finset.mul_sum, Finset.sum_image]
      · refine Finset.sum_congr rfl fun n hn => ?_
        obtain ⟨_, m, rfl⟩ := Finset.mem_filter.mp hn
        have hp0 : (p.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpp.ne_zero
        rw [Nat.mul_div_cancel_left m hpp.pos, Nat.cast_mul]; field_simp
      · intro n₁ hn₁ n₂ hn₂ heq
        obtain ⟨_, m₁, rfl⟩ := Finset.mem_filter.mp hn₁
        obtain ⟨_, m₂, rfl⟩ := Finset.mem_filter.mp hn₂
        dsimp only at heq
        rw [Nat.mul_div_cancel_left m₁ hpp.pos, Nat.mul_div_cancel_left m₂ hpp.pos] at heq
        rw [heq]
    simp_rw [hsum_p]
    have hdisj_p : Pairwise fun p q : P_large =>
        Disjoint (A.filter (fun n => p.1 ∣ n)) (A.filter (fun n => q.1 ∣ n)) := by
      intro p q hne
      rw [Finset.disjoint_left]
      intro n hnp hnq
      obtain ⟨hnA, hpd⟩ := Finset.mem_filter.mp hnp
      obtain ⟨_, hqd⟩ := Finset.mem_filter.mp hnq
      exact hne (Subtype.ext (hno_two n (hA' hnA) p.1 p.2 q.1 q.2 hpd hqd))
    have hbiU_eq : ∑ p : P_large, ∑ n ∈ A.filter (fun n => p.1 ∣ n), (1 : ℚ) / n =
        ∑ n ∈ Finset.univ.biUnion (fun p : P_large => A.filter (fun n => p.1 ∣ n)), (1 : ℚ) / n := by
      symm
      exact Finset.sum_biUnion (fun p _ q _ hne => hdisj_p hne)
    rw [show (∑ x ∈ P_large.attach, ∑ n ∈ A.filter (fun n => x.1 ∣ n), (1 : ℚ) / n) =
        ∑ p : P_large, ∑ n ∈ A.filter (fun n => p.1 ∣ n), (1 : ℚ) / n from rfl, hbiU_eq]
    have hdisj0 : Disjoint A₀ (Finset.univ.biUnion (fun p : P_large => A.filter (fun n => p.1 ∣ n))) := by
      rw [Finset.disjoint_left]
      intro n hn0 hnb
      obtain ⟨_, hns⟩ := Finset.mem_filter.mp hn0
      obtain ⟨p, _, hnp⟩ := Finset.mem_biUnion.mp hnb
      exact hns p.1 p.2 (Finset.mem_filter.mp hnp).2
    rw [← Finset.sum_union hdisj0]
    congr 1
    ext n
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, A₀]
    constructor
    · rintro (⟨hnA, _⟩ | ⟨_, hnA, _⟩) <;> exact hnA
    · intro hnA
      by_cases h : ∀ p ∈ P_large, ¬ p ∣ n
      · exact Or.inl ⟨hnA, h⟩
      · push Not at h; obtain ⟨p, hp, hpd⟩ := h
        exact Or.inr ⟨⟨p, hp⟩, hnA, hpd⟩
  calc S N = #(E N) := rfl
    _ ≤ #(T.image Φ) := Finset.card_le_card hsub_img
    _ ≤ #T := Finset.card_image_le
    _ = #E_sm * ∏ p : P_large, #(E (N / p.1)) := by
        rw [Finset.card_product, Fintype.card_piFinset]
    _ = #E_sm * ∏ p ∈ P_large, S (N / p) := by
        congr 1; exact Finset.prod_coe_sort P_large (fun p => S (N / p))
    _ ≤ (1 + ⌊(L : ℝ) * (1 + log N)⌋₊) * ∏ p ∈ P_large, S (N / p) :=
        Nat.mul_le_mul_right _ hEsm_card

/-! ## Log-form recursion and Abel summation with Mertens' First Theorem -/

lemma log_S_le_smooth_plus_large_10 {N : ℕ} (hN : 10 ^ 5 ≤ N) :
    let y : ℝ := (N : ℝ) / log N
    let P_large : Finset ℕ := N.primesLE \ (⌊y⌋₊).primesLE
    log (S N) ≤ 14 * (N : ℝ) / log N + ∑ p ∈ P_large, log (S (N / p)) := by
  intro y P_large
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN100 : (10 ^ 5 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN_ge : 4 ≤ log (N : ℝ) := by
    have : Real.exp 4 ≤ (10 ^ 5 : ℝ) := by
      have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ (2.72 : ℝ) ^ 4 := by gcongr
        _ ≤ 10 ^ 5 := by norm_num
    exact (Real.le_log_iff_exp_le hN_pos).mpr (this.trans hN100)
  have hlogN_pos : 0 < log (N : ℝ) := by linarith
  have hlogN_lt_sqrt : log (N : ℝ) < Real.sqrt N := by
    have h := Real.log_le_rpow_div (x := (N : ℝ)) (ε := 1 / 4) (by linarith) (by norm_num)
    have h14 : (4 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 4) := by
      calc (4 : ℝ) = (256 : ℝ) ^ ((1 : ℝ) / 4) := by
              rw [show (256 : ℝ) = 4 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
        _ < (N : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_lt_rpow (by positivity) (by linarith) (by norm_num)
    have hsq : Real.sqrt N = ((N : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
    nlinarith
  have hy_gt_sqrt : Real.sqrt N < y := by
    dsimp [y]; rw [lt_div_iff₀ hlogN_pos]
    have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN_pos.le
    nlinarith [Real.sqrt_pos.mpr hN_pos]
  have hy1 : 1 < y := by
    have : (10 : ℝ) ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by linarith)
    linarith
  have hN_lt_y2 : (N : ℝ) < y ^ 2 := by
    have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN_pos.le
    nlinarith [Real.sqrt_nonneg N]
  have hcard := S_le_smooth_mul_large_primes hy1.le hN_lt_y2
  dsimp only at hcard
  set L : ℕ := ∏ p ∈ (⌊y⌋₊).primesLE, p ^ Nat.log p N
  have hL_pos : 0 < L :=
    Finset.prod_pos fun p hp => pow_pos (Nat.mem_primesLE.mp hp).2.pos _
  have hlog_card : log (S N) ≤
      log (1 + (L : ℝ) * (1 + log N)) + ∑ p ∈ P_large, log (S (N / p)) := by
    have h1 : (S N : ℝ) ≤
        ((1 + ⌊(L : ℝ) * (1 + log N)⌋₊ : ℕ) : ℝ) * ∏ p ∈ P_large, (S (N / p) : ℝ) := by
      exact_mod_cast hcard
    have h2 := Real.log_le_log (Nat.cast_pos.mpr (S_pos N)) h1
    rw [Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.mpr fun p _ =>
          Nat.cast_ne_zero.mpr (S_pos _).ne'),
        Real.log_prod (fun p _ => Nat.cast_ne_zero.mpr (S_pos _).ne')] at h2
    have h3 : ((1 + ⌊(L : ℝ) * (1 + log N)⌋₊ : ℕ) : ℝ) ≤ 1 + (L : ℝ) * (1 + log N) := by
      push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ (L : ℝ) * (1 + log N))]
    have h4 := Real.log_le_log (by positivity) h3
    linarith
  have hlogL : log (L : ℝ) ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) * log N := by
    dsimp [L]
    rw [Nat.cast_prod, Real.log_prod (fun p hp =>
          Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.mem_primesLE.mp hp).2.ne_zero))]
    calc ∑ p ∈ (⌊y⌋₊).primesLE, log ((p ^ Nat.log p N : ℕ) : ℝ)
        ≤ ∑ p ∈ (⌊y⌋₊).primesLE, log (N : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpp := (Nat.mem_primesLE.mp hp).2
          have hpow : (p ^ Nat.log p N : ℕ) ≤ N := Nat.pow_log_le_self p (by omega)
          exact Real.log_le_log (by exact_mod_cast pow_pos hpp.pos _) (by exact_mod_cast hpow)
      _ = (Nat.primeCounting ⌊y⌋₊ : ℝ) * log N := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.primesLE_card_eq_primeCounting]
  have hpi := Chebyshev.pi_le_log4_mul_div hy1
  have hlog_sqrty : log N / 4 ≤ log (Real.sqrt y) := by
    rw [Real.log_sqrt (by linarith)]
    have : log N / 2 ≤ log y := by
      rw [show log N / 2 = log (Real.sqrt N) by rw [Real.log_sqrt hN_pos.le]]
      exact Real.log_le_log (Real.sqrt_pos.mpr hN_pos) hy_gt_sqrt.le
    linarith
  have hlog4 : log (4 : ℝ) < 1.4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; linarith [log2_bounds.2]
  have hlogL_bound : log (L : ℝ) ≤ 10 * (N : ℝ) / log N := by
    have hpi' : (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ log 4 * y / log (Real.sqrt y) + Real.sqrt y := hpi
    calc log (L : ℝ) ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) * log N := hlogL
      _ ≤ (log 4 * y / log (Real.sqrt y) + Real.sqrt y) * log N := by
          exact mul_le_mul_of_nonneg_right hpi' hlogN_pos.le
      _ ≤ (1.4 * y / (log N / 4) + Real.sqrt y) * log N := by
          have h1 : log 4 * y / log (Real.sqrt y) ≤ 1.4 * y / (log N / 4) :=
            div_le_div₀ (by positivity) (by nlinarith) (by linarith) hlog_sqrty
          nlinarith
      _ = 5.6 * y + Real.sqrt y * log N := by field_simp; ring
      _ ≤ 5.6 * y + 4 * y := by
          have : Real.sqrt y * log N ≤ 4 * y := by
            have h1 : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt (by linarith)
            have h2 : log N ≤ 4 * Real.sqrt y := by
              have hq := Real.log_le_rpow_div (x := (N : ℝ)) (ε := 1 / 4) (by linarith) (by norm_num)
              have hsy : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ Real.sqrt y := by
                rw [Real.sqrt_eq_rpow]
                have h1 : (N : ℝ) ^ ((1 : ℝ) / 4) = (Real.sqrt N) ^ ((1 : ℝ) / 2) := by
                  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; norm_num
                rw [h1]
                exact Real.rpow_le_rpow (Real.sqrt_nonneg _) hy_gt_sqrt.le (by norm_num)
              linarith
            nlinarith [Real.sqrt_nonneg y]
          linarith
      _ ≤ 10 * (N : ℝ) / log N := by
          have hy_nn : 0 ≤ (N : ℝ) / log N := div_nonneg hN_pos.le hlogN_pos.le
          have : 10 * (N : ℝ) / log N = 10 * y := by dsimp [y]; ring
          linarith
  have h1_le_L : (1 : ℝ) ≤ (L : ℝ) * (1 + log N) := by
    have : (1 : ℝ) ≤ L := Nat.one_le_cast.mpr hL_pos
    nlinarith
  have hlog_add : log (1 + (L : ℝ) * (1 + log N)) ≤ log 2 + log L + log (1 + log N) := by
    calc log (1 + (L : ℝ) * (1 + log N))
        ≤ log (2 * (L : ℝ) * (1 + log N)) := Real.log_le_log (by linarith) (by linarith)
      _ = log 2 + log L + log (1 + log N) := by
            rw [Real.log_mul (by positivity) (by positivity),
                Real.log_mul (by norm_num) (by positivity)]
  have hsmall : log 2 + log (1 + log N) ≤ 4 * (N : ℝ) / log N := by
    have h1 : log (1 + log N) ≤ log N := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have h2 : log 2 ≤ 1 := by linarith [log2_bounds.2]
    have h3 : (1 + log N) * log N ≤ 4 * N := by
      have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN_pos.le
      have h1_lt : 1 ≤ Real.sqrt N := by linarith
      nlinarith [Real.sqrt_nonneg N]
    have h4 : log 2 + log (1 + log N) ≤ 1 + log N := by linarith
    have h5 : (1 + log N) * log N ≤ 4 * (N : ℝ) := h3
    rw [le_div_iff₀ hlogN_pos]; nlinarith
  have hcomb : log (S N) ≤ (log 2 + log L + log (1 + log N)) + ∑ p ∈ P_large, log (S (N / p)) := by
    linarith
  have hsum_eq : 10 * (N : ℝ) / log N + 4 * (N : ℝ) / log N = 14 * (N : ℝ) / log N := by ring
  linarith

/-! ## Abel summation bound for `∑_{p ∈ (N/log N, N/3]} (log p / p) / log (N / p)` -/

/-- For any finite decreasing list of real numbers `u_1 ≤ u_2 ≤ ... ≤ u_r` in `[3, M]` and a
nondecreasing function `F` with `F(u_i) ≤ log u_i + C` and `0 ≤ F(u_0)`:
`∑ (F(u_i) - F(u_{i-1})) / log u_i ≤ log (log M) + (1 + C / log 3 - log (log 3))`. -/
lemma abel_sum_inv_log {r : ℕ} (u : Fin (r + 1) → ℝ) (F : Fin (r + 1) → ℝ) (C M : ℝ)
    (hC : 0 ≤ C) (hu3 : ∀ i, 3 ≤ u i) (huM : ∀ i, u i ≤ M) (hmono_u : Monotone u)
    (hF_nn : 0 ≤ F 0) (hF_ub : ∀ i, F i ≤ log (u i) + C) :
    ∑ i : Fin r, (F i.succ - F i.castSucc) / log (u i.succ) ≤
      log (log M) + (1 + C / log 3 - log (log 3)) := by
  have hlog3_pos : 0 < log (3 : ℝ) := Real.log_pos (by norm_num)
  have hlogu_pos : ∀ i, 0 < log (u i) := fun i =>
    lt_of_lt_of_le hlog3_pos (Real.log_le_log (by norm_num) (hu3 i))
  have hlogM_ge : log (3 : ℝ) ≤ log M := Real.log_le_log (by norm_num) ((hu3 0).trans (huM 0))
  have hlogM_pos : 0 < log M := lt_of_lt_of_le hlog3_pos hlogM_ge
  cases r with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have h1 : 0 ≤ log (log M) - log (log 3) :=
      sub_nonneg.mpr (Real.log_le_log hlog3_pos hlogM_ge)
    have h2 : 0 ≤ C / log 3 := div_nonneg hC hlog3_pos.le
    linarith
  | succ m =>
    -- Prove by induction on r:
    -- ∑_{i < r} (F(i+1) - F(i)) / log(u(i+1))
    --   = F(r) / log(u(r)) - F(0) / log(u(1)) + ∑_{i=1}^{r-1} F(i) * (1/log(u(i)) - 1/log(u(i+1)))
    have habel : ∀ (k : ℕ) (a : Fin (k + 1) → ℝ) (g : Fin (k + 1) → ℝ),
        (∀ i : Fin k, 0 ≤ g i.castSucc - g i.succ) →
        ∑ i : Fin k, (a i.succ - a i.castSucc) * g i.succ =
          a (Fin.last k) * g (Fin.last k) - a 0 * g 0 +
          ∑ i : Fin k, a i.castSucc * (g i.castSucc - g i.succ) := by
      intro k
      induction k with
      | zero => intro a g _; simp
      | succ k ih =>
        intro a g hg
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        have hih := ih (fun i => a i.castSucc) (fun i => g i.castSucc) (fun i => by
          have : i.castSucc.succ = i.succ.castSucc := rfl
          rw [← this]; exact hg i.castSucc)
        have hsum_eq1 : ∑ i : Fin k, (a i.castSucc.succ - a i.castSucc.castSucc) * g i.castSucc.succ =
            ∑ i : Fin k, (a i.succ.castSucc - a i.castSucc.castSucc) * g i.succ.castSucc := rfl
        have hsum_eq2 : ∑ i : Fin k, a i.castSucc.castSucc * (g i.castSucc.castSucc - g i.castSucc.succ) =
            ∑ i : Fin k, a i.castSucc.castSucc * (g i.castSucc.castSucc - g i.succ.castSucc) := rfl
        have hlast_eq : (Fin.last k).succ = Fin.last (k + 1) := Fin.succ_last k
        rw [hsum_eq1, hsum_eq2, hih, Fin.castSucc_zero, hlast_eq]
        ring
    let g : Fin (m + 2) → ℝ := fun i => (log (u i))⁻¹
    have hg_anti : ∀ i : Fin (m + 1), 0 ≤ g i.castSucc - g i.succ := fun i => by
      dsimp [g]
      exact sub_nonneg.mpr (inv_anti₀ (hlogu_pos _) (Real.log_le_log (by linarith [hu3 i.castSucc]) (hmono_u i.castSucc_le_succ)))
    have hstep1 := habel (m + 1) F g hg_anti
    simp_rw [div_eq_mul_inv]
    change ∑ i : Fin (m + 1), (F i.succ - F i.castSucc) * g i.succ ≤ _
    rw [hstep1]
    have h1 : F (Fin.last (m + 1)) * g (Fin.last (m + 1)) ≤ (log (u (Fin.last (m + 1))) + C) * g (Fin.last (m + 1)) :=
      mul_le_mul_of_nonneg_right (hF_ub _) (inv_nonneg.mpr (hlogu_pos _).le)
    have h2 : 0 ≤ F 0 * g 0 := mul_nonneg hF_nn (inv_nonneg.mpr (hlogu_pos _).le)
    have h3 : ∑ i : Fin (m + 1), F i.castSucc * (g i.castSucc - g i.succ) ≤
        ∑ i : Fin (m + 1), (log (u i.castSucc) + C) * (g i.castSucc - g i.succ) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hF_ub _) (hg_anti i)
    have htele : ∀ (k : ℕ) (b : Fin (k + 1) → ℝ),
        ∑ i : Fin k, (b i.castSucc - b i.succ) = b 0 - b (Fin.last k) := by
      intro k
      induction k with
      | zero => intro b; simp
      | succ k ih =>
        intro b
        rw [Fin.sum_univ_castSucc]
        have hsum_eq : ∑ i : Fin k, (b i.castSucc.castSucc - b i.castSucc.succ) =
            ∑ i : Fin k, (b i.castSucc.castSucc - b i.succ.castSucc) := rfl
        rw [hsum_eq, ih (fun i => b i.castSucc), Fin.castSucc_zero, Fin.succ_last]
        ring
    have hC_part : C * g (Fin.last (m + 1)) + ∑ i : Fin (m + 1), C * (g i.castSucc - g i.succ) = C * g 0 := by
      rw [← Finset.mul_sum, htele]; ring
    have hC_ub : C * g 0 ≤ C / log 3 := by
      dsimp [g]; rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hlog3_pos (Real.log_le_log (by norm_num) (hu3 0))) hC
    have hlog_step : ∀ i : Fin (m + 1),
        log (u i.castSucc) * (g i.castSucc - g i.succ) ≤
          log (log (u i.succ)) - log (log (u i.castSucc)) := fun i => by
      dsimp [g]
      have ha : 0 < log (u i.castSucc) := hlogu_pos _
      have hb : 0 < log (u i.succ) := hlogu_pos _
      have hle : log (u i.castSucc) ≤ log (u i.succ) :=
        Real.log_le_log (by linarith [hu3 i.castSucc]) (hmono_u i.castSucc_le_succ)
      have h := Real.log_le_sub_one_of_pos (x := log (u i.castSucc) / log (u i.succ)) (by positivity)
      rw [Real.log_div ha.ne' hb.ne'] at h
      have heq : log (u i.castSucc) * ((log (u i.castSucc))⁻¹ - (log (u i.succ))⁻¹) =
          1 - log (u i.castSucc) / log (u i.succ) := by field_simp
      linarith
    have hlog_sum : ∑ i : Fin (m + 1), log (u i.castSucc) * (g i.castSucc - g i.succ) ≤
        log (log (u (Fin.last (m + 1)))) - log (log (u 0)) := by
      calc ∑ i : Fin (m + 1), log (u i.castSucc) * (g i.castSucc - g i.succ)
          ≤ ∑ i : Fin (m + 1), (log (log (u i.succ)) - log (log (u i.castSucc))) :=
            Finset.sum_le_sum fun i _ => hlog_step i
        _ = -(∑ i : Fin (m + 1), (log (log (u i.castSucc)) - log (log (u i.succ)))) := by
            rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = log (log (u (Fin.last (m + 1)))) - log (log (u 0)) := by
            rw [htele (m + 1) (fun i => log (log (u i)))]; ring
    have hmain_one : log (u (Fin.last (m + 1))) * g (Fin.last (m + 1)) = 1 := by
      dsimp [g]; exact mul_inv_cancel₀ (hlogu_pos _).ne'
    have hlog_end : log (log (u (Fin.last (m + 1)))) - log (log (u 0)) ≤
        log (log M) - log (log 3) := by
      have ha : log (log (u (Fin.last (m + 1)))) ≤ log (log M) :=
        Real.log_le_log (hlogu_pos _) (Real.log_le_log (by linarith [hu3 (Fin.last (m + 1))]) (huM _))
      have hb : log (log 3) ≤ log (log (u 0)) :=
        Real.log_le_log hlog3_pos (Real.log_le_log (by norm_num) (hu3 0))
      linarith
    have hsplit : ∑ i : Fin (m + 1), (log (u i.castSucc) + C) * (g i.castSucc - g i.succ) =
        ∑ i : Fin (m + 1), log (u i.castSucc) * (g i.castSucc - g i.succ) +
        ∑ i : Fin (m + 1), C * (g i.castSucc - g i.succ) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
    have hC_rhs : ∑ i : Fin (m + 1), C * (g i.castSucc - g i.succ) = C * g 0 - C * g (Fin.last (m + 1)) := by
      linarith [hC_part]
    rw [add_mul] at h1
    linarith [div_eq_mul_inv C (log 3)]

lemma sum_log_div_p_log_N_div_p_le :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ x : ℝ, expTower 3 ≤ x →
      ∑ p ∈ (⌊x / 3⌋₊).primesLE \ (⌊x / log x⌋₊).primesLE,
        log (p : ℝ) / ((p : ℝ) * log (x / p)) ≤ log^[3] x + C₂ := by
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := mertens_first
  refine ⟨1 + (2 * C₁ + 1) / log 3 - log (log 3), ?_, fun x hx => ?_⟩
  · have hlog3 : (1 : ℝ) < log 3 := by linarith [log3_bounds.1]
    have hloglog3 : log (log 3) < 1 := by
      have := Real.log_le_sub_one_of_pos (x := log 3) (by linarith)
      linarith [log3_bounds.2]
    have : 0 ≤ (2 * C₁ + 1) / log 3 := div_nonneg (by linarith) (by linarith)
    linarith
  have hx_pos : 0 < x := lt_of_lt_of_le (expTower_pos 3) hx
  have hlogx_ge : expTower 2 ≤ log x := by
    have h := log_iter_mono_of_ge (k := 1) hx (fun i hi => by
      have hi0 : i = 0 := by omega
      subst hi0; simp; exact expTower_pos 3)
    rw [log_iter_expTower_eq (by omega : 1 ≤ 3)] at h
    exact (by simpa [show 3 - 1 = 2 by omega] using h : expTower 2 ≤ log^[1] x)
  have hlogx_ge_3 : 3 ≤ log x := by
    have : (3 : ℝ) < expTower 2 := by
      simp only [expTower_succ, expTower_zero]
      have h1 : (2 : ℝ) < exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (3 : ℝ) < exp 2 := by
              have := Real.sum_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num) 3
              simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
        _ < exp (exp 1) := Real.exp_lt_exp.mpr h1
    linarith
  have hlogx_pos : 0 < log x := by linarith
  have hlog2x_ge_e : exp 1 ≤ log (log x) := by
    have h := log_iter_mono_of_ge (k := 2) hx (fun i hi => by
      rw [log_iter_expTower_eq (by omega)]; exact expTower_pos _)
    rw [log_iter_expTower_eq (by omega : 2 ≤ 3)] at h
    simpa [log_iter_succ', expTower_succ, expTower_zero] using h
  set P := (⌊x / 3⌋₊).primesLE \ (⌊x / log x⌋₊).primesLE
  -- Sort P in decreasing order: p_0 > p_1 > ... > p_{r-1}
  let L : List ℕ := P.sort (· ≥ ·)
  have hL_nodup : L.Nodup := Finset.sort_nodup _ _
  have hL_mem : ∀ p, p ∈ L ↔ p ∈ P := fun p => Finset.mem_sort _
  have hL_sorted : L.Pairwise (· ≥ ·) := Finset.pairwise_sort P (· ≥ ·)
  have hL_gt : ∀ p ∈ P, x / log x < (p : ℝ) ∧ (p : ℝ) ≤ x / 3 := by
    intro p hp
    have h1 := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).1
    have hpp := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
    have hle : (p : ℝ) ≤ x / 3 := (Nat.le_floor_iff (by positivity)).mp h1
    have hgt : x / log x < (p : ℝ) := by
      by_contra hc; push Not at hc
      exact (Finset.mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨Nat.le_floor hc, hpp⟩)
    exact ⟨hgt, hle⟩
  set r := L.length
  let u : Fin (r + 1) → ℝ := fun i =>
    if h : i.val = 0 then 3 else x / (L.get ⟨i.val - 1, by omega⟩ : ℝ)
  let F : Fin (r + 1) → ℝ := fun i =>
    ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < i.val),
      log (L.get j : ℝ) / (L.get j : ℝ)
  have hmono_u : Monotone u := by
    intro i₁ i₂ hle
    dsimp [u]
    split_ifs with h1 h2
    · exact le_rfl
    · have hmemL : L.get ⟨i₂.val - 1, by omega⟩ ∈ P := (hL_mem _).mp (List.get_mem L ⟨i₂.val - 1, by omega⟩)
      have hp := (hL_gt _ hmemL).2
      have hpp := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hmemL).1).2
      have hp0 : (0 : ℝ) < (L.get ⟨i₂.val - 1, by omega⟩ : ℝ) := Nat.cast_pos.mpr hpp.pos
      have hp' : (L[i₂.val - 1] : ℝ) ≤ x / 3 := by simpa [List.get_eq_getElem] using hp
      have hp0' : (0 : ℝ) < (L[i₂.val - 1] : ℝ) := by simpa [List.get_eq_getElem] using hp0
      rw [le_div_iff₀ hp0']; linarith
    · omega
    · have hidx : i₁.val - 1 ≤ i₂.val - 1 := by omega
      have hge_p : L.get ⟨i₂.val - 1, by omega⟩ ≤ L.get ⟨i₁.val - 1, by omega⟩ := by
        rcases hidx.eq_or_lt with heq | hlt
        · have : (⟨i₁.val - 1, by omega⟩ : Fin L.length) = ⟨i₂.val - 1, by omega⟩ := Fin.ext heq
          simp [this]
        · exact List.pairwise_iff_get.mp hL_sorted ⟨i₁.val - 1, by omega⟩ ⟨i₂.val - 1, by omega⟩ hlt
      have hmem2 : L.get ⟨i₂.val - 1, by omega⟩ ∈ P := (hL_mem _).mp (List.get_mem L ⟨i₂.val - 1, by omega⟩)
      have hp2 := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hmem2).1).2
      have hge' : (L[i₂.val - 1] : ℝ) ≤ (L[i₁.val - 1] : ℝ) := by
        exact_mod_cast (by simpa [List.get_eq_getElem] using hge_p : L[i₂.val - 1] ≤ L[i₁.val - 1])
      have hp2' : (0 : ℝ) < (L[i₂.val - 1] : ℝ) := by
        exact_mod_cast (by simpa [List.get_eq_getElem] using hp2.pos : 0 < L[i₂.val - 1])
      exact div_le_div_of_nonneg_left hx_pos.le hp2' hge'
  have hu3 : ∀ i : Fin (r + 1), 3 ≤ u i := fun i => (by simp [u] : u 0 = 3) ▸ hmono_u (Fin.zero_le i)
  have huM : ∀ i : Fin (r + 1), u i ≤ log x := fun i => by
    dsimp [u]
    split_ifs with h
    · exact hlogx_ge_3
    · have hmemL : L.get ⟨i.val - 1, by omega⟩ ∈ P := (hL_mem _).mp (List.get_mem L ⟨i.val - 1, by omega⟩)
      have hgt := (hL_gt _ hmemL).1
      have hpp := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hmemL).1).2
      have hp0' : (0 : ℝ) < (L[i.val - 1] : ℝ) := by
        exact_mod_cast (by simpa [List.get_eq_getElem] using hpp.pos : 0 < L[i.val - 1])
      have hgt' : x / log x < (L[i.val - 1] : ℝ) := by simpa [List.get_eq_getElem] using hgt
      rw [div_le_iff₀ hp0']
      have := (div_lt_iff₀ hlogx_pos).mp hgt'
      linarith
  have hF_nn : 0 ≤ F 0 := by simp [F]
  have hF_ub : ∀ i : Fin (r + 1), F i ≤ log (u i) + (2 * C₁ + 1) := fun i => by
    by_cases h0 : i.val = 0
    · have : F i = 0 := by simp [F, h0]
      rw [this]
      have : 0 ≤ log (u i) := Real.log_nonneg (by linarith [hu3 i])
      linarith
    · set p_last := L.get ⟨i.val - 1, by omega⟩
      have hp_last_mem : p_last ∈ P := (hL_mem _).mp (List.get_mem _ _)
      have hp_last_p := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp_last_mem).1).2
      have hp_last_pos : (0 : ℝ) < p_last := Nat.cast_pos.mpr hp_last_p.pos
      have hsub : (Finset.univ.filter (fun j : Fin r => j.val < i.val)).image L.get ⊆
          (⌊x⌋₊).primesLE \ (⌊(p_last : ℝ) - 1⌋₊).primesLE := by
        intro q hq
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
        have hjlt : j.val < i.val := (Finset.mem_filter.mp hj).2
        have hjmem : L.get j ∈ P := (hL_mem _).mp (List.get_mem _ _)
        have hqp := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hjmem).1).2
        have hqle : (L.get j : ℝ) ≤ x := by
          have := (hL_gt (L.get j) hjmem).2; linarith
        have hqge : p_last ≤ L.get j := by
          have hle_idx : j.val ≤ i.val - 1 := by omega
          rcases hle_idx.eq_or_lt with heq | hlt
          · have : j = ⟨i.val - 1, by omega⟩ := Fin.ext heq; simp [p_last, this]
          · exact List.pairwise_iff_get.mp hL_sorted j ⟨i.val - 1, by omega⟩ hlt
        refine Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hqle, hqp⟩, fun hmem => ?_⟩
        have := (Nat.mem_primesLE.mp hmem).1
        have hle_sub : (L.get j : ℝ) ≤ (p_last : ℝ) - 1 :=
          (Nat.le_floor_iff (by linarith [show (2 : ℝ) ≤ p_last by exact_mod_cast hp_last_p.two_le])).mp this
        have : (p_last : ℝ) ≤ L.get j := by exact_mod_cast hqge
        linarith
      have hsum_le : F i ≤ ∑ q ∈ (⌊x⌋₊).primesLE, log (q : ℝ) / q -
          ∑ q ∈ (⌊(p_last : ℝ) - 1⌋₊).primesLE, log (q : ℝ) / q := by
        have hss : (⌊(p_last : ℝ) - 1⌋₊).primesLE ⊆ (⌊x⌋₊).primesLE := by
          intro q hq; refine Nat.mem_primesLE.mpr ⟨?_, (Nat.mem_primesLE.mp hq).2⟩
          exact (Nat.mem_primesLE.mp hq).1.trans (Nat.floor_mono (by linarith [(hL_gt p_last hp_last_mem).2]))
        rw [← Finset.sum_sdiff hss, add_sub_cancel_right]
        calc F i = ∑ q ∈ (Finset.univ.filter (fun j : Fin r => j.val < i.val)).image L.get,
                    log (q : ℝ) / q := by
                symm; exact Finset.sum_image fun j₁ _ j₂ _ heq =>
                  (List.nodup_iff_injective_get.mp hL_nodup) heq
          _ ≤ ∑ q ∈ (⌊x⌋₊).primesLE \ (⌊(p_last : ℝ) - 1⌋₊).primesLE, log (q : ℝ) / q := by
                refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => ?_
                have hqp := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hq).1).2
                exact div_nonneg (Real.log_nonneg (by exact_mod_cast hqp.one_lt.le)) (Nat.cast_nonneg _)
      have hM1 := (abs_le.mp (hC₁ x (by linarith [expTower_ge_one 3]))).2
      have hpm1 : 1 ≤ (p_last : ℝ) - 1 := by
        have h2 : (2 : ℝ) ≤ p_last := by exact_mod_cast hp_last_p.two_le
        linarith
      have hM2 := (abs_le.mp (hC₁ ((p_last : ℝ) - 1) hpm1)).1
      have hlog_step : log (p_last : ℝ) - log ((p_last : ℝ) - 1) ≤ 1 := by
        have := log_succ_sub_one_le (x := (p_last : ℝ) - 1) (by linarith)
        rw [sub_add_cancel] at this
        exact this.trans (div_le_one_of_le₀ hpm1 (by linarith))
      have hne0 : i ≠ 0 := fun h => h0 (congrArg Fin.val h)
      have hui : u i = x / p_last := by dsimp [u, p_last]; simp [h0]
      rw [hui, Real.log_div hx_pos.ne' hp_last_pos.ne']
      linarith
  have habel := abel_sum_inv_log u F (2 * C₁ + 1) (log x) (by linarith) hu3 huM hmono_u hF_nn hF_ub
  have hsum_eq : ∑ p ∈ P, log (p : ℝ) / ((p : ℝ) * log (x / p)) =
      ∑ i : Fin r, (F i.succ - F i.castSucc) / log (u i.succ) := by
    have hdiff_F : ∀ i : Fin r, F i.succ - F i.castSucc = log (L.get i : ℝ) / (L.get i : ℝ) := by
      intro i
      dsimp [F]
      have hset : Finset.univ.filter (fun j : Fin r => j.val < i.val + 1) =
          insert i (Finset.univ.filter (fun j : Fin r => j.val < i.val)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnot : i ∉ Finset.univ.filter (fun j : Fin r => j.val < i.val) := by
        simp
      change ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < i.val + 1), log (L.get j : ℝ) / (L.get j : ℝ) -
        ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < i.val), log (L.get j : ℝ) / (L.get j : ℝ) =
        log (L.get i : ℝ) / (L.get i : ℝ)
      rw [hset, Finset.sum_insert hnot]; ring
    have hu_succ : ∀ i : Fin r, u i.succ = x / (L.get i : ℝ) := fun i => by
      simp [u, Fin.val_succ]
    simp_rw [hdiff_F, hu_succ, div_div]
    let g_fn : ℕ → ℝ := fun p => log (p : ℝ) / ((p : ℝ) * log (x / (p : ℝ)))
    calc ∑ p ∈ P, log (p : ℝ) / ((p : ℝ) * log (x / p))
        = (P.toList.map g_fn).sum := (Finset.sum_map_toList P g_fn).symm
      _ = (L.map g_fn).sum := (((Finset.sort_perm_toList P (· ≥ ·)).symm).map g_fn).sum_eq
      _ = ∑ i : Fin r, log (L.get i : ℝ) / ((L.get i : ℝ) * log (x / L.get i)) := by
            rw [← List.sum_ofFn]; congr 1
            refine List.ext_get (by simp [r]) fun i h1 h2 => ?_
            simp [g_fn, List.get_eq_getElem]
  rw [hsum_eq]
  have hlog3_eq : log (log (log x)) = log^[3] x := by
    simp [log_iter_succ']
  rw [hlog3_eq] at habel
  exact habel

/-! ## Main Upper Bound Theorem (Bloom's induction) -/

/-- The normalized running maximum `s*(x) = max_{3 ≤ n ≤ ⌊x⌋₊} (log n / n) * log (S n)`. -/
noncomputable def sStar (x : ℝ) : ℝ :=
  if h : (Finset.Icc 3 ⌊x⌋₊).Nonempty then
    (Finset.Icc 3 ⌊x⌋₊).sup' h (fun n => log n / n * log (S n))
  else 0

lemma sStar_mono : Monotone sStar := by
  intro x y hxy
  dsimp [sStar]
  split_ifs with hx hy hy
  · refine Finset.sup'_le hx _ fun n hn => ?_
    exact Finset.le_sup' (fun (m : ℕ) => log m / m * log (S m))
      (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy) hn)
  · exfalso; exact hy (hx.mono (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy)))
  · obtain ⟨n, hn⟩ := hy
    have hnn : 0 ≤ log n / n * log (S n) :=
      mul_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast (by have := (Finset.mem_Icc.mp hn).1; omega : 1 ≤ n)))
        (Nat.cast_nonneg n)) (log_S_nonneg n)
    exact hnn.trans (Finset.le_sup' (fun (m : ℕ) => log m / m * log (S m)) hn)
  · exact le_rfl

lemma norm_log_S_le_sStar {n : ℕ} {x : ℝ} (hn3 : 3 ≤ n) (hnx : (n : ℝ) ≤ x) :
    log n / n * log (S n) ≤ sStar x := by
  have hmem : n ∈ Finset.Icc 3 ⌊x⌋₊ := Finset.mem_Icc.mpr ⟨hn3, Nat.le_floor hnx⟩
  have hne : (Finset.Icc 3 ⌊x⌋₊).Nonempty := ⟨n, hmem⟩
  simp only [sStar, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun (m : ℕ) => log m / m * log (S m)) hmem

lemma sStar_ge_const {x : ℝ} (hx : 3 ≤ x) : log 3 / 3 * log 2 ≤ sStar x := by
  have h := norm_log_S_le_sStar (n := 3) (x := x) le_rfl hx
  have hS3 : 2 ≤ S 3 := by
    have := two_pow_UCard_le_S 3
    have hU : 1 ≤ UCard 3 := by
      have := U100_count_le_UCard 3
      have hlen : 1 ≤ (U100List.filter (fun (m : ℕ) => decide ((m : ℝ) ≤ 3))).length := by
        have hmem : 1 ∈ U100List.filter (fun (m : ℕ) => decide ((m : ℝ) ≤ 3)) := by
          rw [List.mem_filter]; exact ⟨by decide, decide_eq_true (by norm_num)⟩
        exact List.length_pos_of_mem hmem
      omega
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ UCard 3 := Nat.pow_le_pow_right (by omega) hU
      _ ≤ S 3 := this
  have hlog : log 2 ≤ log (S 3) := Real.log_le_log (by norm_num) (by exact_mod_cast hS3)
  have hpos : 0 ≤ log (3 : ℝ) / 3 := div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  calc log 3 / 3 * log 2 ≤ log 3 / 3 * log (S 3) := by gcongr
    _ ≤ sStar x := h

lemma sStar_nonneg (x : ℝ) : 0 ≤ sStar x := by
  dsimp [sStar]
  split_ifs with h
  · obtain ⟨n, hn⟩ := h
    have hnn : 0 ≤ log n / n * log (S n) :=
      mul_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast (by have := (Finset.mem_Icc.mp hn).1; omega : 1 ≤ n)))
        (Nat.cast_nonneg n)) (log_S_nonneg n)
    exact hnn.trans (Finset.le_sup' (fun (m : ℕ) => log m / m * log (S m)) hn)
  · exact le_rfl

/-- `u ↦ u / log u` is monotone on `[e, ∞)`. -/
lemma div_log_mono {a b : ℝ} (ha : exp 1 ≤ a) (hab : a ≤ b) :
    a / log a ≤ b / log b := by
  have hmono : MonotoneOn (fun u : ℝ => u / log u) (Set.Ici (exp 1)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (exp 1)) ?_ ?_ ?_
    · intro u hu
      have hu' := Set.mem_Ici.mp hu
      have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 1) hu'
      have hlu : 1 ≤ log u := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hu'
      exact (continuousAt_id.div (Real.continuousAt_log hu_pos.ne') (by linarith)).continuousWithinAt
    · intro u hu
      have hu' : exp 1 < u := by simpa [interior_Ici] using hu
      have hu_pos : 0 < u := lt_trans (Real.exp_pos 1) hu'
      have hlu : 1 < log u := by rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hu'
      exact ((hasDerivAt_id u).div (Real.hasDerivAt_log hu_pos.ne') (by linarith)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' : exp 1 < u := by simpa [interior_Ici] using hu
      have hu_pos : 0 < u := lt_trans (Real.exp_pos 1) hu'
      have hlu : 1 < log u := by rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hu'
      have hd : HasDerivAt (fun v : ℝ => v / log v) ((1 * log u - u * u⁻¹) / log u ^ 2) u :=
        (hasDerivAt_id u).div (Real.hasDerivAt_log hu_pos.ne') (by linarith)
      rw [hd.deriv]
      have heq : (1 * log u - u * u⁻¹) / log u ^ 2 = (log u - 1) / log u ^ 2 := by
        field_simp
      rw [heq]; exact div_nonneg (by linarith) (sq_nonneg _)
  exact hmono (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr (ha.trans hab)) hab

set_option maxHeartbeats 800000 in
/-- **Upper bound theorem (Bleicher–Erdős 1976 + Bloom induction + Mertens' First Theorem)**:
`∃ C > 0, ∀ᶠ N in atTop, log (S N) ≤ C * answer N`. -/
theorem erdos_320_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop, Real.log (S N) ≤ C * answer N := by
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := sum_log_div_p_log_N_div_p_le
  -- Choose X₀ large enough that:
  --   (1) X₀ ≥ expTower 3 (so log^[3] x ≥ 1 and log x ≥ e^e > 15)
  --   (2) for all x ≥ X₀, log x / (log x - log (log x)) * (log^[3] x + C₂) ≤ log^[3] x + (C₂ + 1)
  let B : ℝ := C₂ + 1
  have hB_pos : 0 < B := by linarith
  have hlog_ratio : ∀ᶠ x : ℝ in Filter.atTop,
      log x / (log x - log (log x)) * (log^[3] x + C₂) ≤ log^[3] x + B := by
    -- Suffices: log (log x) * (log^[3] x + C₂) ≤ log x - log (log x),
    -- i.e. (log (log x)) * (log (log (log x)) + C₂ + 1) ≤ log x!
    -- Since log u ≤ u^(1/4) * 4, LHS ≤ 4 * (log x)^(1/4) * (4 * (log x)^(1/4) + C₂ + 1) = o(log x)!
    filter_upwards [Filter.eventually_ge_atTop (expTower 3),
                    Real.tendsto_log_atTop.eventually_ge_atTop (max (1000 : ℝ) ((4 * (C₂ + 10)) ^ 4))]
      with x hx hlogx
    have hlog_pos : 0 < log x := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hlogx)
    set t := log x
    have ht14 : 4 * (C₂ + 10) ≤ t ^ ((1 : ℝ) / 4) := by
      have hge := (le_max_right (1000 : ℝ) _).trans hlogx
      calc 4 * (C₂ + 10) = ((4 * (C₂ + 10)) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
              rw [← Real.rpow_mul (by linarith)]; norm_num
        _ ≤ t ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hge) (by norm_num)
    have hlt_le : log t ≤ 4 * t ^ ((1 : ℝ) / 4) := by
      have := Real.log_le_rpow_div (x := t) (ε := 1 / 4) hlog_pos.le (by norm_num); linarith
    have hllt_le : log (log t) ≤ log t :=
      (Real.log_le_sub_one_of_pos (Real.log_pos (by linarith [le_trans (le_max_left _ _) hlogx]))).trans (by linarith)
    have ht_pow : (t ^ ((1 : ℝ) / 4)) ^ 4 = t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]; norm_num
    have hlt_lt_t : log t < t := by
      have hpos : 0 < t ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hlog_pos _
      nlinarith [sq_nonneg (t ^ ((1 : ℝ) / 4) - 2)]
    have hden_pos : 0 < t - log t := by linarith
    have hkey : log t * (log (log t) + C₂ + 1) ≤ t := by
      have hpos : 0 < t ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hlog_pos _
      have h1 : log (log t) + C₂ + 1 ≤ 4 * t ^ ((1 : ℝ) / 4) + (C₂ + 1) := by linarith
      have h2 : log t * (log (log t) + C₂ + 1) ≤
          (4 * t ^ ((1 : ℝ) / 4)) * (4 * t ^ ((1 : ℝ) / 4) + (C₂ + 1)) :=
        mul_le_mul hlt_le h1 (by
          have : 0 ≤ log (log t) := Real.log_nonneg (by
            have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
            have h2 : Real.exp (Real.exp 1) ≤ 1000 := by
              calc Real.exp (Real.exp 1) ≤ Real.exp 3 := Real.exp_le_exp.mpr (by linarith)
                _ = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
                _ ≤ (2.72 : ℝ) ^ 3 := by gcongr
                _ ≤ 1000 := by norm_num
            have hle_t : Real.exp (Real.exp 1) ≤ t := h2.trans (le_trans (le_max_left _ _) hlogx)
            have he_le : Real.exp 1 ≤ log t := by
              rw [← Real.log_exp (Real.exp 1)]; exact Real.log_le_log (Real.exp_pos _) hle_t
            linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)])
          linarith) (by positivity)
      have h3 : (4 * t ^ ((1 : ℝ) / 4)) * (4 * t ^ ((1 : ℝ) / 4) + (C₂ + 1)) ≤ t := by
        have ht14_ge : 40 ≤ t ^ ((1 : ℝ) / 4) := by linarith
        have hC_le : C₂ + 1 ≤ t ^ ((1 : ℝ) / 4) := by linarith
        have ht_ge : (4 * t ^ ((1 : ℝ) / 4)) * (4 * t ^ ((1 : ℝ) / 4) + (C₂ + 1)) ≤
            20 * (t ^ ((1 : ℝ) / 4)) ^ 2 := by nlinarith
        have hpow_le : 20 * (t ^ ((1 : ℝ) / 4)) ^ 2 ≤ (t ^ ((1 : ℝ) / 4)) ^ 4 := by
          have : 20 ≤ (t ^ ((1 : ℝ) / 4)) ^ 2 := by nlinarith
          nlinarith [sq_nonneg (t ^ ((1 : ℝ) / 4))]
        linarith
      linarith
    have hlog3 : log^[3] x = log (log t) := by simp [log_iter_succ', t]
    rw [hlog3]
    change t / (t - log t) * (log (log t) + C₂) ≤ log (log t) + B
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    dsimp [B]; linarith
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp hlog_ratio
  let X₀ : ℝ := max (max X₁ (expTower 3)) (10 ^ 5)
  have hX₀_ge1 : (10 ^ 5 : ℝ) ≤ X₀ := le_max_right _ _
  have hX₀_geX1 : X₁ ≤ X₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hX₀_geE3 : expTower 3 ≤ X₀ := (le_max_right _ _).trans (le_max_left _ _)
  -- Single-step recursion for all x ≥ X₀:
  -- sStar x ≤ A + (log^[3] x + B) * sStar (log x)
  let A : ℝ := max (sStar X₀) (14 + 8 * log 2)
  have hA_pos : 0 < A := lt_of_lt_of_le (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]) (le_max_right _ _)
  have hstep : ∀ x : ℝ, X₀ ≤ x → sStar x ≤ A + (log^[3] x + B) * sStar (log x) := by
    intro x hx
    have hne : (Finset.Icc 3 ⌊x⌋₊).Nonempty := ⟨3, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by norm_num; linarith)⟩⟩
    simp only [sStar, hne, ↓reduceDIte]
    refine Finset.sup'_le hne _ fun n hn => ?_
    have hn3 : 3 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnx : (n : ℝ) ≤ x := (by exact_mod_cast (Finset.mem_Icc.mp hn).2 : (n : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
    by_cases hsmall : (n : ℝ) ≤ X₀
    · calc log n / n * log (S n) ≤ sStar X₀ := norm_log_S_le_sStar hn3 hsmall
        _ ≤ A := le_max_left _ _
        _ ≤ A + (log^[3] x + B) * sStar (log x) := by
            have h3 : 1 ≤ log^[3] x := by
              have h := log_iter_mono_of_ge (k := 3) (hX₀_geE3.trans hx) (fun i hi => by
                rw [log_iter_expTower_eq (by omega)]; exact expTower_pos _)
              rw [log_iter_expTower_eq le_rfl] at h
              simpa [expTower_zero] using h
            have hs := sStar_nonneg (log x)
            nlinarith
    · push Not at hsmall
      have hn100 : 10 ^ 5 ≤ n := by
        have : (10 ^ 5 : ℝ) < n := hX₀_ge1.trans_lt hsmall
        exact_mod_cast this.le
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hlogn_pos : 0 < log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hsplit := log_S_le_smooth_plus_large_10 hn100
      dsimp only at hsplit
      set P_large := n.primesLE \ (⌊(n : ℝ) / log n⌋₊).primesLE
      -- Split P_large into p > n / 3 (where n / p ≤ 2, S(n/p) ≤ 4) and p ≤ n / 3 (where 3 ≤ n / p ≤ log n)
      let P_hi := P_large.filter (fun p => n / 3 < p)
      let P_lo := P_large.filter (fun p => p ≤ n / 3)
      have hP_split : ∑ p ∈ P_large, log (S (n / p)) =
          ∑ p ∈ P_hi, log (S (n / p)) + ∑ p ∈ P_lo, log (S (n / p)) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm.trans (by
          congr 2; ext p; simp only [Finset.mem_filter, not_lt, P_lo])
      have hhi_le : ∑ p ∈ P_hi, log (S (n / p)) ≤ 8 * log 2 * (n : ℝ) / log n := by
        have hS2 : S 2 ≤ 4 := by
          have : #(E 2) ≤ #((Finset.Icc 1 2).powerset) := Finset.card_image_le
          rw [Finset.card_powerset, show #(Finset.Icc 1 2) = 2 by decide] at this
          exact this
        have hterm : ∀ p ∈ P_hi, log (S (n / p)) ≤ 2 * log 2 := fun p hp => by
          have hgt : n / 3 < p := (Finset.mem_filter.mp hp).2
          have hdiv_le : n / p ≤ 2 := by
            by_contra h3; push Not at h3
            have : 3 * p ≤ n := (Nat.le_div_iff_mul_le (by
              exact (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1).2.pos)).mp h3
            have : p ≤ n / 3 := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
            omega
          calc log (S (n / p)) ≤ log (S 2) := log_S_mono hdiv_le
            _ ≤ log 4 := Real.log_le_log (Nat.cast_pos.mpr (S_pos 2)) (by exact_mod_cast hS2)
            _ = 2 * log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        have hcard_hi : (#P_hi : ℝ) ≤ (Nat.primeCounting n : ℝ) := by
          rw [← Nat.primesLE_card_eq_primeCounting]
          exact_mod_cast Finset.card_le_card ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
        have hpi := Chebyshev.pi_le_log4_mul_div (x := (n : ℝ)) (by exact_mod_cast (by omega : 1 < n))
        rw [Nat.floor_natCast, Real.log_sqrt hn_pos.le] at hpi
        have hlog4 : log (4 : ℝ) < 1.4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; linarith [log2_bounds.2]
        have hsqrt_le : Real.sqrt n ≤ (n : ℝ) / log n := by
          rw [le_div_iff₀ hlogn_pos]
          have h1 := Real.log_le_rpow_div (x := (n : ℝ)) (ε := 1 / 4) hn_pos.le (by norm_num)
          have hn1000 : (1000 : ℝ) ≤ n := by linarith [hX₀_ge1, hsmall]
          have h14 : (4 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
            calc (4 : ℝ) = (256 : ℝ) ^ ((1 : ℝ) / 4) := by
                    rw [show (256 : ℝ) = 4 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
              _ ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
          have hsq : Real.sqrt n = ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
          have hsq2 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn_pos.le
          have hlog_le_sqrt : log (n : ℝ) ≤ Real.sqrt n := by nlinarith
          nlinarith [Real.sqrt_nonneg n]
        have hpi_le : (Nat.primeCounting n : ℝ) ≤ 4 * (n : ℝ) / log n := by
          have h1 : log 4 * (n : ℝ) / (log n / 2) = 2 * log 4 * (n : ℝ) / log n := by field_simp
          have h2 : 2 * log 4 * (n : ℝ) / log n ≤ 2.8 * (n : ℝ) / log n := by
            refine div_le_div_of_nonneg_right ?_ hlogn_pos.le; nlinarith
          have h3 : 2.8 * (n : ℝ) / log n + (n : ℝ) / log n = 3.8 * (n : ℝ) / log n := by ring
          have h4 : 0 ≤ (n : ℝ) / log n := div_nonneg hn_pos.le hlogn_pos.le
          have h5 : 3.8 * (n : ℝ) / log n ≤ 4 * (n : ℝ) / log n := by
            refine div_le_div_of_nonneg_right ?_ hlogn_pos.le; linarith
          linarith
        calc ∑ p ∈ P_hi, log (S (n / p))
            ≤ ∑ _p ∈ P_hi, (2 * log 2) := Finset.sum_le_sum hterm
          _ = (#P_hi : ℝ) * (2 * log 2) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (4 * n / log n) * (2 * log 2) := by
              gcongr; exact hcard_hi.trans hpi_le
          _ = 8 * log 2 * n / log n := by ring
      have hlo_le : ∑ p ∈ P_lo, log (S (n / p)) ≤
          (n : ℝ) / log n * (log^[3] n + B) * sStar (log n) := by
        have hlogn_ge3 : 3 ≤ log (n : ℝ) := by
          have h := log_iter_mono_of_ge (k := 1) (hX₀_geE3.trans hsmall.le) (fun i hi => by
            rw [log_iter_expTower_eq (by omega)]; exact expTower_pos _)
          rw [log_iter_expTower_eq (by omega : 1 ≤ 3)] at h
          have h1 : expTower 2 ≤ log (n : ℝ) := by simpa [show 3 - 1 = 2 by omega] using h
          have h2 : (3 : ℝ) < expTower 2 := by
            simp only [expTower_succ, expTower_zero]
            have h1 : (2 : ℝ) < exp 1 := by linarith [Real.exp_one_gt_d9]
            calc (3 : ℝ) < exp 2 := by
                    have := Real.sum_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num) 3
                    simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
              _ < exp (exp 1) := Real.exp_lt_exp.mpr h1
          linarith
        have hterm : ∀ p ∈ P_lo, log (S (n / p)) ≤
            (n : ℝ) * sStar (log n) * (1 / ((p : ℝ) * log ((n : ℝ) / p))) := fun p hp => by
          have hpm := Finset.mem_filter.mp hp
          have hpp := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hpm.1).1).2
          have hple : p ≤ n / 3 := hpm.2
          have hm3 : 3 ≤ n / p := (Nat.le_div_iff_mul_le hpp.pos).mpr (by
            have := (Nat.le_div_iff_mul_le (by omega : 0 < 3)).mp hple; linarith)
          have hmn_le : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / p := Nat.cast_div_le
          have hpgt : (n : ℝ) / log n < p := by
            by_contra hc; push Not at hc
            exact (Finset.mem_sdiff.mp hpm.1).2 (Nat.mem_primesLE.mpr ⟨Nat.le_floor hc, hpp⟩)
          have hn_div_p_le : (n : ℝ) / p ≤ log n := by
            rw [div_le_iff₀ (Nat.cast_pos.mpr hpp.pos)]
            linarith [(div_lt_iff₀ hlogn_pos).mp hpgt]
          have hdiv_log : ((n / p : ℕ) : ℝ) / log ((n / p : ℕ) : ℝ) ≤
              ((n : ℝ) / p) / log ((n : ℝ) / p) :=
            div_log_mono (by linarith [Real.exp_one_lt_d9, (show (3 : ℝ) ≤ (n / p : ℕ) by exact_mod_cast hm3)]) hmn_le
          have hlm_pos : 0 < log ((n / p : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 3) hm3))
          have hm_pos : (0 : ℝ) < ((n / p : ℕ) : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num : 0 < 3) hm3)
          have hs_le := norm_log_S_le_sStar hm3 (hmn_le.trans hn_div_p_le)
          have hSn : log (S (n / p)) ≤ sStar (log n) * (((n / p : ℕ) : ℝ) / log ((n / p : ℕ) : ℝ)) := by
            set m : ℕ := n / p
            have hmul := mul_le_mul_of_nonneg_right hs_le (div_nonneg hm_pos.le hlm_pos.le)
            calc log (S m) = (log (m : ℝ) / (m : ℝ) * log (S m)) * ((m : ℝ) / log (m : ℝ)) := by
                    field_simp
              _ ≤ sStar (log n) * ((m : ℝ) / log (m : ℝ)) := hmul
          calc log (S (n / p)) ≤ sStar (log n) * (((n : ℝ) / p) / log ((n : ℝ) / p)) :=
                hSn.trans (mul_le_mul_of_nonneg_left hdiv_log (sStar_nonneg _))
            _ = (n : ℝ) * sStar (log n) * (1 / ((p : ℝ) * log ((n : ℝ) / p))) := by ring
        have hP_lo_sub : P_lo ⊆ (⌊(n : ℝ) / 3⌋₊).primesLE \ (⌊(n : ℝ) / log n⌋₊).primesLE := by
          intro p hp
          have hpm := Finset.mem_filter.mp hp
          have hpp := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hpm.1).1).2
          refine Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor ?_, hpp⟩,
            (Finset.mem_sdiff.mp hpm.1).2⟩
          have : (p : ℝ) ≤ ((n / 3 : ℕ) : ℝ) := by exact_mod_cast hpm.2
          exact this.trans Nat.cast_div_le
        have hlogp_ge : ∀ p ∈ P_lo, log n - log (log n) ≤ log p := fun p hp => by
          have hpm := Finset.mem_filter.mp hp
          have hpp := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hpm.1).1).2
          have hpgt : (n : ℝ) / log n < p := by
            by_contra hc; push Not at hc
            exact (Finset.mem_sdiff.mp hpm.1).2 (Nat.mem_primesLE.mpr ⟨Nat.le_floor hc, hpp⟩)
          calc log n - log (log n) = log ((n : ℝ) / log n) := (Real.log_div hn_pos.ne' hlogn_pos.ne').symm
            _ ≤ log p := Real.log_le_log (div_pos hn_pos hlogn_pos) hpgt.le
        have hden_pos : 0 < log n - log (log n) := by
          have := Real.log_le_sub_one_of_pos hlogn_pos; linarith
        have hsum_bd : ∑ p ∈ P_lo, 1 / ((p : ℝ) * log ((n : ℝ) / p)) ≤
            1 / (log n - log (log n)) * (log^[3] n + C₂) := by
          calc ∑ p ∈ P_lo, 1 / ((p : ℝ) * log ((n : ℝ) / p))
              ≤ ∑ p ∈ P_lo, 1 / (log n - log (log n)) * (log p / ((p : ℝ) * log ((n : ℝ) / p))) := by
                refine Finset.sum_le_sum fun p hp => ?_
                have hpm := Finset.mem_filter.mp hp
                have hpp := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hpm.1).1).2
                have hnp_ge3 : 3 ≤ (n : ℝ) / p := by
                  have h1 : (p : ℝ) ≤ (n : ℝ) / 3 :=
                    (by exact_mod_cast hpm.2 : (p : ℝ) ≤ (n / 3 : ℕ)).trans Nat.cast_div_le
                  rw [le_div_iff₀ (Nat.cast_pos.mpr hpp.pos)]; linarith
                have hlnp_pos : 0 < log ((n : ℝ) / p) := Real.log_pos (by linarith)
                have h1 : 1 ≤ log p / (log n - log (log n)) := (one_le_div hden_pos).mpr (hlogp_ge p hp)
                calc 1 / ((p : ℝ) * log ((n : ℝ) / p))
                    ≤ (log p / (log n - log (log n))) * (1 / ((p : ℝ) * log ((n : ℝ) / p))) := by
                        nlinarith [div_nonneg zero_le_one (mul_pos (Nat.cast_pos.mpr hpp.pos) hlnp_pos).le]
                  _ = 1 / (log n - log (log n)) * (log p / ((p : ℝ) * log ((n : ℝ) / p))) := by ring
            _ = 1 / (log n - log (log n)) * ∑ p ∈ P_lo, log p / ((p : ℝ) * log ((n : ℝ) / p)) := by
                rw [← Finset.mul_sum]
            _ ≤ 1 / (log n - log (log n)) *
                  ∑ p ∈ (⌊(n : ℝ) / 3⌋₊).primesLE \ (⌊(n : ℝ) / log n⌋₊).primesLE,
                    log p / ((p : ℝ) * log ((n : ℝ) / p)) := by
                refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one hden_pos.le)
                refine Finset.sum_le_sum_of_subset_of_nonneg hP_lo_sub fun p hp _ => ?_
                have hpp := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
                have hle : (p : ℝ) ≤ (n : ℝ) / 3 :=
                  (Nat.le_floor_iff (by positivity)).mp (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).1
                have hlnp : 0 ≤ log ((n : ℝ) / p) := Real.log_nonneg (by
                  rw [le_div_iff₀ (Nat.cast_pos.mpr hpp.pos)]; linarith)
                exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)) (mul_nonneg (Nat.cast_nonneg _) hlnp)
            _ ≤ 1 / (log n - log (log n)) * (log^[3] n + C₂) := by
                gcongr; exact hC₂ n (hX₀_geE3.trans hsmall.le)
        have hratio := hX₁ n (hX₀_geX1.trans hsmall.le)
        calc ∑ p ∈ P_lo, log (S (n / p))
            ≤ ∑ p ∈ P_lo, (n : ℝ) * sStar (log n) * (1 / ((p : ℝ) * log ((n : ℝ) / p))) :=
              Finset.sum_le_sum hterm
          _ = (n : ℝ) * sStar (log n) * ∑ p ∈ P_lo, 1 / ((p : ℝ) * log ((n : ℝ) / p)) := by
              rw [← Finset.mul_sum]
          _ ≤ (n : ℝ) * sStar (log n) * (1 / (log n - log (log n)) * (log^[3] n + C₂)) := by
              gcongr; exact mul_nonneg hn_pos.le (sStar_nonneg _)
          _ = (n : ℝ) / log n * (log n / (log n - log (log n)) * (log^[3] n + C₂)) * sStar (log n) := by
              field_simp
          _ ≤ (n : ℝ) / log n * (log^[3] n + B) * sStar (log n) := by
              gcongr; exact sStar_nonneg _
      have hprod_le : (log^[3] n + B) * sStar (log n) ≤ (log^[3] x + B) * sStar (log x) := by
        have h3_le : log^[3] n ≤ log^[3] x := log_iter_mono_of_ge hnx (fun i hi =>
          lt_of_lt_of_le zero_lt_one (log_iter_nonneg_of_ge_one (hX₀_geE3.trans hsmall.le) (by omega)))
        have hs_le : sStar (log n) ≤ sStar (log x) :=
          sStar_mono (Real.log_le_log hn_pos hnx)
        have hnn : 0 ≤ log^[3] n + B := by
          linarith [log_iter_nonneg_of_ge_one (hX₀_geE3.trans hsmall.le) (le_refl 3)]
        exact mul_le_mul (by linarith) hs_le (sStar_nonneg _) (by linarith)
      have hA_ge : 14 + 8 * log 2 ≤ A := le_max_right _ _
      have hcancel : log n / n * (14 * n / log n + 8 * log 2 * n / log n) = 14 + 8 * log 2 := by
        field_simp
      have hcancel2 : log n / n * (n / log n * ((log^[3] x + B) * sStar (log x))) =
          (log^[3] x + B) * sStar (log x) := by field_simp
      have hnn_f : 0 ≤ log n / n := div_nonneg hlogn_pos.le hn_pos.le
      calc log n / n * log (S n)
          ≤ log n / n * (14 * n / log n + 8 * log 2 * n / log n +
              n / log n * (log^[3] n + B) * sStar (log n)) := by gcongr; linarith
        _ ≤ log n / n * (14 * n / log n + 8 * log 2 * n / log n +
              n / log n * ((log^[3] x + B) * sStar (log x))) := by
            refine mul_le_mul_of_nonneg_left ?_ hnn_f
            have hmul : (n : ℝ) / log n * (log^[3] n + B) * sStar (log n) ≤
                (n : ℝ) / log n * ((log^[3] x + B) * sStar (log x)) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left hprod_le (div_nonneg hn_pos.le hlogn_pos.le)
            linarith
        _ = (14 + 8 * log 2) + (log^[3] x + B) * sStar (log x) := by
            rw [mul_add, hcancel, hcancel2]
        _ ≤ A + (log^[3] x + B) * sStar (log x) := by linarith
  -- Iterate hstep by strong induction on rdepth x!
  let c₀ : ℝ := log 3 / 3 * log 2
  have hc₀_pos : 0 < c₀ :=
    mul_pos (div_pos (Real.log_pos (by norm_num)) (by norm_num)) (Real.log_pos (by norm_num))
  let D : ℝ := B + A / c₀
  have hD_pos : 0 < D := by positivity
  let K : ℝ := max (sStar X₀) 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hind : ∀ d : ℕ, ∀ x : ℝ, 3 ≤ x → rdepth x = d →
      sStar x ≤ K * (∏ j ∈ Finset.Icc 3 d, log^[j] x) *
        exp (D * ∑ j ∈ Finset.Icc 3 d, (log^[j] x)⁻¹) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro x hx hd
      by_cases hsmall : x ≤ X₀
      · have hs : sStar x ≤ K := (sStar_mono hsmall).trans (le_max_left _ _)
        have hprod : 1 ≤ ∏ j ∈ Finset.Icc 3 d, log^[j] x := by
          rw [← hd]; exact expTower_prod_ge_one (by linarith)
        have hexp : 1 ≤ exp (D * ∑ j ∈ Finset.Icc 3 d, (log^[j] x)⁻¹) := by
          refine Real.one_le_exp (mul_nonneg hD_pos.le (Finset.sum_nonneg fun j hj => ?_))
          rw [← hd] at hj
          have hinv_nn : 0 ≤ (log^[j] x)⁻¹ :=
            inv_nonneg.mpr (by linarith [one_le_log_iter_of_le_rdepth (by linarith : 1 ≤ x) (Finset.mem_Icc.mp hj).2])
          exact hinv_nn
        have h1 : K ≤ K * (∏ j ∈ Finset.Icc 3 d, log^[j] x) := le_mul_of_one_le_right hK_pos.le hprod
        have h2 : K * (∏ j ∈ Finset.Icc 3 d, log^[j] x) ≤
            K * (∏ j ∈ Finset.Icc 3 d, log^[j] x) * exp (D * ∑ j ∈ Finset.Icc 3 d, (log^[j] x)⁻¹) :=
          le_mul_of_one_le_right (by positivity) hexp
        exact hs.trans (h1.trans h2)
      · push Not at hsmall
        have hx_e3 : expTower 3 ≤ x := hX₀_geE3.trans hsmall.le
        have hlogx_ge3 : 3 ≤ log x := by
          have h := log_iter_mono_of_ge (k := 1) hx_e3 (fun i hi => by
            rw [log_iter_expTower_eq (by omega)]; exact expTower_pos _)
          rw [log_iter_expTower_eq (by omega : 1 ≤ 3)] at h
          have h1 : expTower 2 ≤ log x := by simpa [show 3 - 1 = 2 by omega] using h
          have h2 : (3 : ℝ) < expTower 2 := by
            simp only [expTower_succ, expTower_zero]
            have h1 : (2 : ℝ) < exp 1 := by linarith [Real.exp_one_gt_d9]
            calc (3 : ℝ) < exp 2 := by
                    have := Real.sum_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num) 3
                    simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
              _ < exp (exp 1) := Real.exp_lt_exp.mpr h1
          linarith
        have hx_e : exp 1 ≤ x := (Real.exp_one_lt_d9.le).trans (by linarith)
        have hd_log : rdepth (log x) + 1 = d := by rw [← hd]; exact rdepth_log_add_one hx_e
        have hd_ge3 : 3 ≤ d := by
          rw [← hd]; exact rdepth_ge_of_expTower_le (by exact hx_e3)
        have hih := ih (rdepth (log x)) (by omega) (log x) hlogx_ge3 rfl
        have hA_le : A ≤ (A / c₀) * sStar (log x) := by
          have := sStar_ge_const hlogx_ge3
          calc A = (A / c₀) * c₀ := by field_simp
            _ ≤ (A / c₀) * sStar (log x) := by gcongr
        have hlog3_pos : 0 < log^[3] x :=
          lt_of_lt_of_le zero_lt_one (log_iter_nonneg_of_ge_one hx_e3 le_rfl)
        have hrec := hstep x hsmall.le
        have hfactor : log^[3] x + D ≤ log^[3] x * exp (D * (log^[3] x)⁻¹) := by
          have h1 : 1 + D * (log^[3] x)⁻¹ ≤ exp (D * (log^[3] x)⁻¹) := by
            linarith [Real.add_one_le_exp (D * (log^[3] x)⁻¹)]
          calc log^[3] x + D = log^[3] x * (1 + D * (log^[3] x)⁻¹) := by field_simp
            _ ≤ log^[3] x * exp (D * (log^[3] x)⁻¹) := by gcongr
        -- Shift index j ↦ j + 1 in the product and sum!
        have hprod_shift : log^[3] x * ∏ j ∈ Finset.Icc 3 (rdepth (log x)), log^[j] (log x) =
            ∏ j ∈ Finset.Icc 3 d, log^[j] x := by
          have hIcc : Finset.Icc 3 d = insert 3 (Finset.Icc 4 d) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.prod_insert (by simp)]
          congr 1
          refine Finset.prod_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
          · intro j₁ _ j₂ _ heq; omega
          · intro j hj; simp only [Finset.mem_Icc] at hj
            exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro j _; rw [← log_iter_succ]
        have hsum_shift : (log^[3] x)⁻¹ + ∑ j ∈ Finset.Icc 3 (rdepth (log x)), (log^[j] (log x))⁻¹ =
            ∑ j ∈ Finset.Icc 3 d, (log^[j] x)⁻¹ := by
          have hIcc : Finset.Icc 3 d = insert 3 (Finset.Icc 4 d) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          congr 1
          refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
          · intro j₁ _ j₂ _ heq; omega
          · intro j hj; simp only [Finset.mem_Icc] at hj
            exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro j _; rw [← log_iter_succ]
        calc sStar x ≤ (log^[3] x + D) * sStar (log x) := by
                have hstep1 : A + (log^[3] x + B) * sStar (log x) ≤
                    (A / c₀) * sStar (log x) + (log^[3] x + B) * sStar (log x) := by linarith
                calc sStar x ≤ A + (log^[3] x + B) * sStar (log x) := hrec
                  _ ≤ (A / c₀) * sStar (log x) + (log^[3] x + B) * sStar (log x) := hstep1
                  _ = (log^[3] x + D) * sStar (log x) := by dsimp [D]; ring
          _ ≤ (log^[3] x * exp (D * (log^[3] x)⁻¹)) *
                (K * (∏ j ∈ Finset.Icc 3 (rdepth (log x)), log^[j] (log x)) *
                  exp (D * ∑ j ∈ Finset.Icc 3 (rdepth (log x)), (log^[j] (log x))⁻¹)) :=
              mul_le_mul hfactor hih (sStar_nonneg _) (by positivity)
          _ = K * (log^[3] x * ∏ j ∈ Finset.Icc 3 (rdepth (log x)), log^[j] (log x)) *
                (exp (D * (log^[3] x)⁻¹) *
                  exp (D * ∑ j ∈ Finset.Icc 3 (rdepth (log x)), (log^[j] (log x))⁻¹)) := by ring
          _ = K * (∏ j ∈ Finset.Icc 3 d, log^[j] x) *
                exp (D * ∑ j ∈ Finset.Icc 3 d, (log^[j] x)⁻¹) := by
              rw [hprod_shift, ← Real.exp_add, ← mul_add, hsum_shift]
  refine ⟨K * exp (2 * D), by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 3] with N hN3
  have hN_r : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have h1 := norm_log_S_le_sStar hN3 le_rfl
  have h2 := hind (rdepth N) N hN_r rfl
  have hsum2 := sum_inv_log_iter_le_two (x := (N : ℝ)) (by linarith)
  have h3 : sStar N ≤ K * exp (2 * D) * ∏ j ∈ Finset.Icc 3 (depth N), log^[j] N := by
    have hdeq : depth N = rdepth (N : ℝ) := depth_eq_rdepth N
    rw [hdeq]
    have hprod_ge : (1 : ℝ) ≤ ∏ j ∈ Finset.Icc 3 (rdepth (N : ℝ)), log^[j] (N : ℝ) :=
      expTower_prod_ge_one (x := (N : ℝ)) (by linarith)
    have hKprod_nn : 0 ≤ K * ∏ j ∈ Finset.Icc 3 (rdepth (N : ℝ)), log^[j] (N : ℝ) :=
      mul_nonneg hK_pos.le (le_trans zero_le_one hprod_ge)
    have hexp_le : exp (D * ∑ j ∈ Finset.Icc 3 (rdepth (N : ℝ)), (log^[j] (N : ℝ))⁻¹) ≤ exp (D * 2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum2 hD_pos.le)
    have hmul : K * (∏ j ∈ Finset.Icc 3 (rdepth (N : ℝ)), log^[j] (N : ℝ)) *
        exp (D * ∑ j ∈ Finset.Icc 3 (rdepth (N : ℝ)), (log^[j] (N : ℝ))⁻¹) ≤
        K * (∏ j ∈ Finset.Icc 3 (rdepth (N : ℝ)), log^[j] (N : ℝ)) * exp (D * 2) :=
      mul_le_mul_of_nonneg_left hexp_le hKprod_nn
    have hring : K * (∏ j ∈ Finset.Icc 3 (rdepth (N : ℝ)), log^[j] (N : ℝ)) * exp (D * 2) =
        K * exp (2 * D) * ∏ j ∈ Finset.Icc 3 (rdepth (N : ℝ)), log^[j] (N : ℝ) := by
      rw [mul_comm D 2]; ring
    exact h2.trans (hmul.trans_eq hring)
  have hN_pos : (0 : ℝ) < N := by linarith
  have hlogN_pos : 0 < log (N : ℝ) := Real.log_pos (by linarith)
  have heq_lhs : log (S N) = N / log N * (log N / N * log (S N)) := by field_simp
  have hstep_mul := mul_le_mul_of_nonneg_left (h1.trans h3) (div_nonneg hN_pos.le hlogN_pos.le)
  have heq_rhs : (N : ℝ) / log N * (K * exp (2 * D) * ∏ j ∈ Finset.Icc 3 (depth N), log^[j] N) =
      K * exp (2 * D) * answer N := by
    rw [show answer N = N / log N * ∏ j ∈ Finset.Icc 3 (depth N), log^[j] N from rfl]; ring
  exact (heq_lhs.trans_le hstep_mul).trans_eq heq_rhs

end Erdos320Proofs

end
end

/-! ### Upstream module `Erdos320Proofs/ZetaBounds.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Explicit Zero-Free Region and Log-Derivative Bounds for `riemannZeta`

Proves, from stock Mathlib `v4.36.0` alone (with zero external packages and zero non-explicit
compactness constants):
1. Euler–Maclaurin continuation `riemannZeta s = s / (s - 1) - s * ∫_1^∞ {u} u^{-s-1} du`
   for `0 < s.re`, `s ≠ 1`.
2. Explicit bounds:
   - `‖riemannZeta₁ s‖ ≤ ‖s‖ + 2 * ‖s‖ * ‖s - 1‖` for `1/2 ≤ s.re`.
   - `‖riemannZeta₁ s - 1‖ ≤ 6 / 7` for `‖s - 1‖ ≤ 0.3`, hence `riemannZeta s ≠ 0` on
     `closedBall 1 0.3` and `‖logDeriv riemannZeta₁ s‖ ≤ 260` on `closedBall 1 0.25`.
   - `1 / 3 ≤ ‖riemannZeta (2 + t * I)‖` for all `t : ℝ`.
3. Blaschke-product + Borel–Carathéodory partial fraction bound for `logDeriv riemannZeta s`
   on `closedBall (2 + t * I) 1.02`, giving `|Z| ≤ 24 log(|t|+4)` and
   `‖logDeriv riemannZeta s + 1/(s-1) - ∑ m_ρ/(s-ρ)‖ ≤ 1200 log(|t|+4)`.
4. Classical `3 + 4 cos θ + cos (2 θ) = 2 (1 + cos θ)^2 ≥ 0` argument yielding explicit
   de la Vallée Poussin zero-free region (`c₀ = 1 / 120000`) and
   `‖logDeriv riemannZeta s‖ ≤ 2 * 10 ^ 7 * (log (|s.im| + 4)) ^ 2` for `1/4 ≤ |s.im|` and
   `1 - c₀ / (2 * log (|s.im| + 4)) ≤ s.re ≤ 2`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

section

open _root_.Complex _root_.Real _root_.Filter _root_.MeasureTheory Metric _root_.Set
open scoped BigOperators _root_.Topology

namespace Erdos320Proofs

/-! ## Euler–Maclaurin continuation of `riemannZeta` to `{0 < s.re}` -/

/-- The Euler–Maclaurin remainder integral `∫_1^∞ {u} u^{-s-1} du`. -/
noncomputable def emInt (s : ℂ) : ℂ :=
  ∫ u in Set.Ioi (1 : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)

lemma norm_ofReal_cpow_eq {u : ℝ} (hu : 0 < u) (w : ℂ) :
    ‖(u : ℂ) ^ w‖ = u ^ w.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos hu w

lemma integrableOn_emIntegrand {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun u : ℝ => ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)) (Set.Ioi 1) := by
  have hdom : IntegrableOn (fun u : ℝ => u ^ (-s.re - 1)) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  refine hdom.mono' ?_ ?_
  · have hm1 : AEStronglyMeasurable (fun u : ℝ => ((Int.fract u : ℝ) : ℂ)) (volume.restrict (Ioi 1)) :=
      (Complex.continuous_ofReal.measurable.comp measurable_fract).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun u : ℝ => (u : ℂ) ^ (-s - 1)) (volume.restrict (Ioi 1)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro u hu
      exact (ContinuousAt.cpow continuous_ofReal.continuousAt continuousAt_const
        (Or.inl (by simp; linarith [Set.mem_Ioi.mp hu]))).continuousWithinAt
    exact hm1.mul hm2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := by linarith [Set.mem_Ioi.mp hu]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg u),
        norm_ofReal_cpow_eq hu_pos]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hu_pos.le _) (Int.fract_lt_one u).le

lemma norm_emInt_le {s : ℂ} (hs : 0 < s.re) : ‖emInt s‖ ≤ 1 / s.re := by
  have hdom : IntegrableOn (fun u : ℝ => u ^ (-s.re - 1)) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  calc ‖emInt s‖
      ≤ ∫ u in Ioi (1 : ℝ), ‖((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u in Ioi (1 : ℝ), u ^ (-s.re - 1) := by
        refine setIntegral_mono_on (integrableOn_emIntegrand hs).norm hdom measurableSet_Ioi ?_
        intro u hu
        have hu_pos : 0 < u := by linarith [Set.mem_Ioi.mp hu]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg u),
            norm_ofReal_cpow_eq hu_pos, show (-s - 1).re = -s.re - 1 by simp]
        exact mul_le_of_le_one_left (Real.rpow_nonneg hu_pos.le _) (Int.fract_lt_one u).le
    _ = 1 / s.re := by
        rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow]
        have : -s.re - 1 + 1 = -s.re := by ring
        rw [this]; ring

lemma differentiableOn_emInt : DifferentiableOn ℂ emInt {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hσ₀ : 0 < s₀.re := hs₀
  set ε : ℝ := s₀.re / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hball_mem : ball s₀ ε ∈ 𝓝 s₀ := ball_mem_nhds s₀ hε
  let F : ℂ → ℝ → ℂ := fun s u => ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)
  let F' : ℂ → ℝ → ℂ := fun s u => -((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1) * (Real.log u : ℂ)
  let bound : ℝ → ℝ := fun u => u ^ (-ε - 1) * Real.log u
  have hbound_int : IntegrableOn bound (Ioi 1) := by
    have hpow : IntegrableOn (fun u : ℝ => (2 / ε) * u ^ (-(ε / 2) - 1)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
    refine hpow.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro u hu
      have hu_pos : 0 < u := by linarith [Set.mem_Ioi.mp hu]
      exact ((Real.continuousAt_rpow_const _ _ (Or.inl hu_pos.ne')).mul
        (Real.continuousAt_log hu_pos.ne')).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu1 : 1 < u := Set.mem_Ioi.mp hu
      have hu_pos : 0 < u := by linarith
      dsimp [bound]
      rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hu_pos.le _) (Real.log_nonneg hu1.le))]
      have hlog : Real.log u ≤ (2 / ε) * u ^ (ε / 2) := by
        have := Real.log_le_rpow_div (x := u) (ε := ε / 2) hu_pos.le (by linarith)
        have heq : u ^ (ε / 2) / (ε / 2) = (2 / ε) * u ^ (ε / 2) := by field_simp
        linarith
      calc u ^ (-ε - 1) * Real.log u
          ≤ u ^ (-ε - 1) * ((2 / ε) * u ^ (ε / 2)) :=
            mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hu_pos.le _)
        _ = (2 / ε) * (u ^ (-ε - 1) * u ^ (ε / 2)) := by ring
        _ = (2 / ε) * u ^ (-(ε / 2) - 1) := by
            rw [← Real.rpow_add hu_pos]; congr 2; ring
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 1))
    (F := F) (F' := F') (bound := bound) hball_mem ?_ ?_ ?_ ?_ hbound_int ?_
  · exact hderiv.2.differentiableAt.differentiableWithinAt
  · filter_upwards [hball_mem] with s _
    have hm1 : AEStronglyMeasurable (fun u : ℝ => ((Int.fract u : ℝ) : ℂ)) (volume.restrict (Ioi 1)) :=
      (Complex.continuous_ofReal.measurable.comp measurable_fract).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun u : ℝ => (u : ℂ) ^ (-s - 1)) (volume.restrict (Ioi 1)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro u hu
      exact (ContinuousAt.cpow continuous_ofReal.continuousAt continuousAt_const
        (Or.inl (by simp; linarith [Set.mem_Ioi.mp hu]))).continuousWithinAt
    exact hm1.mul hm2
  · exact integrableOn_emIntegrand hσ₀
  · have hm1 : AEStronglyMeasurable (fun u : ℝ => -((Int.fract u : ℝ) : ℂ)) (volume.restrict (Ioi 1)) :=
      (Complex.continuous_ofReal.measurable.comp measurable_fract).neg.aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun u : ℝ => (u : ℂ) ^ (-s₀ - 1) * (Real.log u : ℂ)) (volume.restrict (Ioi 1)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro u hu
      have hu_pos : 0 < u := by linarith [Set.mem_Ioi.mp hu]
      have h1 : ContinuousAt (fun x : ℝ => (x : ℂ) ^ (-s₀ - 1)) u :=
        ContinuousAt.cpow continuous_ofReal.continuousAt continuousAt_const
          (Or.inl (by simp; linarith))
      have h2 : ContinuousAt (fun x : ℝ => (Real.log x : ℂ)) u :=
        Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hu_pos.ne')
      exact (h1.mul h2).continuousWithinAt
    exact (hm1.mul hm2).congr (.of_forall fun u => by dsimp [F']; ring)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu s hs
    have hu1 : 1 < u := Set.mem_Ioi.mp hu
    have hu_pos : 0 < u := by linarith
    have hsre : ε ≤ s.re := by
      have hd : |s.re - s₀.re| ≤ ‖s - s₀‖ := abs_re_le_norm (s - s₀)
      have hb : ‖s - s₀‖ < ε := by simpa [dist_eq_norm] using mem_ball.mp hs
      dsimp [ε] at hb ⊢
      linarith [(abs_le.mp (hd.trans hb.le)).1]
    dsimp [F', bound]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg u),
        norm_ofReal_cpow_eq hu_pos, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hu1.le),
        show (-s - 1).re = -s.re - 1 by simp]
    have hpow : u ^ (-s.re - 1) ≤ u ^ (-ε - 1) :=
      Real.rpow_le_rpow_of_exponent_le hu1.le (by linarith)
    have hfr : Int.fract u ≤ 1 := (Int.fract_lt_one u).le
    have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg hu1.le
    calc Int.fract u * u ^ (-s.re - 1) * Real.log u
        ≤ 1 * u ^ (-ε - 1) * Real.log u := by gcongr
      _ = u ^ (-ε - 1) * Real.log u := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu s _
    have hu_pos : 0 < u := by linarith [Set.mem_Ioi.mp hu]
    have hne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
    have hd_lin : HasDerivAt (fun z : ℂ => -z - 1) (-1) s :=
      (hasDerivAt_id s).neg.sub_const 1
    have hd_pow : HasDerivAt (fun z : ℂ => (u : ℂ) ^ (-z - 1))
        ((u : ℂ) ^ (-s - 1) * Complex.log (u : ℂ) * (-1)) s :=
      HasDerivAt.const_cpow hd_lin (Or.inl hne)
    have hd := hd_pow.const_mul ((Int.fract u : ℝ) : ℂ)
    refine hd.congr_deriv ?_
    rw [← Complex.ofReal_log hu_pos.le]; ring

/-- Integral identity on each unit interval `[n, n+1]` for `s ≠ 0, 1`. -/
lemma emInt_unit_interval {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    s * ∫ u in (n : ℝ)..(n + 1 : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1) =
      -((n + 1 : ℂ) ^ (-s)) + ((n : ℂ) ^ (1 - s) - (n + 1 : ℂ) ^ (1 - s)) / (s - 1) := by
  have hcongr : ∫ u in (n : ℝ)..(n + 1 : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1) =
      ∫ u in (n : ℝ)..(n + 1 : ℝ), ((u : ℂ) - (n : ℂ)) * (u : ℂ) ^ (-s - 1) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ u : ℝ ∂volume, u ≠ (n + 1 : ℝ) := by
      rw [MeasureTheory.ae_iff]; simp [measure_singleton]
    filter_upwards [hne] with u hu hmem
    rw [Set.uIoc_of_le (by linarith : (n : ℝ) ≤ n + 1)] at hmem
    have hfloor : ⌊u⌋ = (n : ℤ) := Int.floor_eq_iff.mpr ⟨by exact_mod_cast hmem.1.le, by
      have hlt : u < (n : ℝ) + 1 := lt_of_le_of_ne hmem.2 hu
      exact_mod_cast hlt⟩
    simp [Int.fract, hfloor]
  rw [hcongr]
  -- Antiderivative G(u) = (u - n) * (-u^(-s)/s) - u^(1-s)/(s*(1-s))? Wait:
  -- d/du [-(u - n) * u^(-s) / s + u^(1-s) / (s * (1 - s))]
  --   = -u^(-s)/s + (u - n) * u^(-s-1) + u^(-s) / s = (u - n) * u^(-s-1)!
  let G : ℝ → ℂ := fun u =>
    -((u : ℂ) - (n : ℂ)) * (u : ℂ) ^ (-s) / s + (u : ℂ) ^ (1 - s) / (s * (1 - s))
  have hG_deriv : ∀ u ∈ Set.uIcc (n : ℝ) (n + 1 : ℝ),
      HasDerivAt G (((u : ℂ) - (n : ℂ)) * (u : ℂ) ^ (-s - 1)) u := by
    intro u hu
    rw [Set.uIcc_of_le (by linarith : (n : ℝ) ≤ n + 1)] at hu
    have hu_pos : 0 < u := by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn, hu.1]
    have harg : (u : ℂ) ∈ Complex.slitPlane := Or.inl (by simp; linarith)
    have hofR : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
    have hd1 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-s)) ((-s) * (u : ℂ) ^ (-s - 1)) u := by
      exact hasDerivAt_ofReal_cpow_const hu_pos.ne' (neg_ne_zero.mpr hs0)
    have hd2 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (1 - s)) ((1 - s) * (u : ℂ) ^ (-s)) u := by
      simpa [show (1 - s) - 1 = -s by ring] using
        hasDerivAt_ofReal_cpow_const hu_pos.ne' (sub_ne_zero.mpr hs1.symm)
    have hd_lin : HasDerivAt (fun x : ℝ => -((x : ℂ) - (n : ℂ))) (-1) u :=
      (hofR.sub_const (n : ℂ)).neg.congr_of_eventuallyEq (.of_forall fun _ => rfl)
    have hd_p1 : HasDerivAt (fun x : ℝ => -((x : ℂ) - (n : ℂ)) * (x : ℂ) ^ (-s) / s)
        (((-1) * (u : ℂ) ^ (-s) + -((u : ℂ) - (n : ℂ)) * ((-s) * (u : ℂ) ^ (-s - 1))) / s) u :=
      (hd_lin.mul hd1).div_const s
    have hd_p2 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (1 - s) / (s * (1 - s)))
        (((1 - s) * (u : ℂ) ^ (-s)) / (s * (1 - s))) u :=
      hd2.div_const (s * (1 - s))
    have hd := hd_p1.add hd_p2
    refine hd.congr_deriv ?_
    have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
    field_simp; ring
  have hcont : ContinuousOn (fun u : ℝ => ((u : ℂ) - (n : ℂ)) * (u : ℂ) ^ (-s - 1))
      (Set.uIcc (n : ℝ) (n + 1 : ℝ)) := by
    intro u hu
    rw [Set.uIcc_of_le (by linarith : (n : ℝ) ≤ n + 1)] at hu
    have hu_pos : 0 < u := by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn, hu.1]
    exact (((Complex.continuous_ofReal.continuousAt.sub continuousAt_const).mul
      (ContinuousAt.cpow continuous_ofReal.continuousAt continuousAt_const
        (Or.inl (by simp; linarith))))).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hcont.intervalIntegrable]
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  dsimp [G]
  push_cast
  field_simp
  ring

/-- **Euler–Maclaurin continuation formula**:
`riemannZeta s = s / (s - 1) - s * ∫_1^∞ {u} u^{-s-1} du` for all `s` with `0 < s.re` and `s ≠ 1`. -/
theorem riemannZeta_eq_em {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    riemannZeta s = s / (s - 1) - s * emInt s := by
  have hgt1 : ∀ w : ℂ, 1 < w.re → riemannZeta w = w / (w - 1) - w * emInt w := by
    intro w hw
    have hw0 : w ≠ 0 := fun h => by simp [h] at hw; linarith
    have hw1 : w ≠ 1 := fun h => by simp [h] at hw
    -- Partial sums of emInt from 1 to N+1
    have hpart : ∀ N : ℕ,
        w * ∫ u in (1 : ℝ)..((N + 1 : ℕ) : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-w - 1) =
          w / (w - 1) - (∑ k ∈ Finset.Icc 1 (N + 1), (k : ℂ) ^ (-w)) -
            ((N + 1 : ℂ) ^ (1 - w)) / (w - 1) := by
      intro N
      induction N with
      | zero =>
        simp only [Nat.zero_add, Nat.cast_one, intervalIntegral.integral_same, mul_zero,
          Finset.Icc_self, Finset.sum_singleton, Complex.one_cpow]
        have hne : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
        field_simp; simp [Complex.one_cpow]
      | succ m ih =>
        have hsplit : ∫ u in (1 : ℝ)..((m + 2 : ℕ) : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-w - 1) =
            (∫ u in (1 : ℝ)..((m + 1 : ℕ) : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-w - 1)) +
            (∫ u in ((m + 1 : ℕ) : ℝ)..((m + 2 : ℕ) : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-w - 1)) := by
          symm
          refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
          · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by exact_mod_cast (by omega : 1 ≤ m + 1))]
            exact (integrableOn_emIntegrand (by linarith)).mono_set fun u hu => Set.mem_Ioi.mpr hu.1
          · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by exact_mod_cast (by omega : m + 1 ≤ m + 2))]
            exact (integrableOn_emIntegrand (by linarith)).mono_set fun u hu =>
              Set.mem_Ioi.mpr (lt_of_le_of_lt (by exact_mod_cast (by omega : 1 ≤ m + 1)) hu.1)
        rw [hsplit, mul_add, ih]
        have hstep := emInt_unit_interval (n := m + 1) (by omega) hw0 hw1
        have hcast : ((m + 1 : ℕ) : ℝ) + 1 = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
        rw [hcast] at hstep
        rw [hstep]
        have hIcc : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        push_cast
        have hne : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
        field_simp; ring
    have ht_lhs : Tendsto (fun N : ℕ =>
        w * ∫ u in (1 : ℝ)..((N + 1 : ℕ) : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-w - 1))
        atTop (𝓝 (w * emInt w)) := by
      refine Tendsto.const_mul w ?_
      have h := intervalIntegral_tendsto_integral_Ioi (a := (1 : ℝ))
        (f := fun u : ℝ => ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-w - 1))
        (integrableOn_emIntegrand (by linarith))
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      exact h
    have ht_sum : Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 (N + 1), (k : ℂ) ^ (-w))
        atTop (𝓝 (riemannZeta w)) := by
      have hz' : HasSum (fun k : ℕ => if k = 0 then (0 : ℂ) else (k : ℂ) ^ (-w)) (riemannZeta w) := by
        rw [← LSeries_one_eq_riemannZeta hw]
        refine (LSeriesSummable_one_iff.mpr hw).LSeriesHasSum.congr_fun fun k => ?_
        by_cases hk : k = 0
        · simp [LSeries.term, hk]
        · simp [LSeries.term, hk, Complex.cpow_neg]
      have ht := hz'.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)
      refine ht.congr fun N => ?_
      change ∑ k ∈ Finset.range (N + 2), (if k = 0 then (0 : ℂ) else (k : ℂ) ^ (-w)) =
        ∑ k ∈ Finset.Icc 1 (N + 1), (k : ℂ) ^ (-w)
      have hset : (Finset.range (N + 2)).filter (fun k => k ≠ 0) = Finset.Icc 1 (N + 1) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
      calc ∑ k ∈ Finset.range (N + 2), (if k = 0 then (0 : ℂ) else (k : ℂ) ^ (-w))
          = ∑ k ∈ Finset.range (N + 2), (if k ≠ 0 then (k : ℂ) ^ (-w) else 0) :=
              Finset.sum_congr rfl fun k _ => by by_cases hk : k = 0 <;> simp [hk]
        _ = ∑ k ∈ (Finset.range (N + 2)).filter (fun k => k ≠ 0), (k : ℂ) ^ (-w) :=
              (Finset.sum_filter _ _).symm
        _ = ∑ k ∈ Finset.Icc 1 (N + 1), (k : ℂ) ^ (-w) := by rw [hset]
    have ht_tail : Tendsto (fun N : ℕ => ((N + 1 : ℂ) ^ (1 - w)) / (w - 1)) atTop (𝓝 0) := by
      have hnorm : Tendsto (fun N : ℕ => ((N + 1 : ℝ) ^ (1 - w.re)) / ‖w - 1‖) atTop (𝓝 0) := by
        have h1 : Tendsto (fun N : ℕ => (N + 1 : ℝ) ^ (1 - w.re)) atTop (𝓝 0) :=
          ((tendsto_rpow_neg_atTop (by linarith : 0 < w.re - 1)).comp
            ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))).congr
            fun N => by
              change (((N + 1 : ℕ) : ℝ)) ^ (-(w.re - 1)) = (N + 1 : ℝ) ^ (1 - w.re)
              push_cast; rw [show -(w.re - 1) = 1 - w.re by ring]
        simpa using h1.div_const ‖w - 1‖
      refine squeeze_zero_norm (fun N => ?_) hnorm
      rw [norm_div, show (N + 1 : ℂ) = (((N + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
          norm_ofReal_cpow_eq (by positivity), show (1 - w).re = 1 - w.re by simp]
      push_cast; exact le_rfl
    have ht_rhs := ((tendsto_const_nhds (x := w / (w - 1)).sub ht_sum).sub ht_tail)
    simp only [sub_zero] at ht_rhs
    have heq := tendsto_nhds_unique ht_lhs (ht_rhs.congr fun N => (hpart N).symm)
    rw [heq]; ring
  -- Analytic continuation to U = {z : ℂ | 0 < z.re ∧ z ≠ 1}
  let U : Set ℂ := {z : ℂ | 0 < z.re ∧ z ≠ 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton
  have hU_conn : IsPreconnected U := by
    let S₁ : Set ℂ := {z : ℂ | 0 < z.re ∧ 0 < z.im}
    let S₂ : Set ℂ := {z : ℂ | 0 < z.re ∧ z.im < 0}
    let S₃ : Set ℂ := {z : ℂ | 1 < z.re}
    let S₄ : Set ℂ := {z : ℂ | 0 < z.re ∧ z.re < 1}
    have hS₁ : IsPreconnected S₁ :=
      ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected
    have hS₂ : IsPreconnected S₂ :=
      ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)).isPreconnected
    have hS₃ : IsPreconnected S₃ := (convex_halfSpace_re_gt 1).isPreconnected
    have hS₄ : IsPreconnected S₄ :=
      ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected
    have h13 : IsPreconnected (S₁ ∪ S₃) :=
      IsPreconnected.union (2 + I) (by simp [S₁]) (by simp [S₃]) hS₁ hS₃
    have h132 : IsPreconnected (S₁ ∪ S₃ ∪ S₂) :=
      IsPreconnected.union (2 - I) (Or.inr (by simp [S₃])) (by simp [S₂]) h13 hS₂
    have h1324 : IsPreconnected (S₁ ∪ S₃ ∪ S₂ ∪ S₄) :=
      IsPreconnected.union ((1 / 2 : ℂ) + I) (Or.inl (Or.inl (by simp [S₁]))) (by simp [S₄]; norm_num) h132 hS₄
    have hUeq : U = S₁ ∪ S₃ ∪ S₂ ∪ S₄ := by
      ext z
      simp only [U, S₁, S₂, S₃, S₄, Set.mem_ofPred_eq, mem_union]
      constructor
      · rintro ⟨hre, hne⟩
        rcases lt_trichotomy z.re 1 with hlt | heq | hgt
        · exact Or.inr ⟨hre, hlt⟩
        · have him : z.im ≠ 0 := fun h0 => hne (Complex.ext heq h0)
          rcases lt_or_gt_of_ne him with hneg | hpos
          · exact Or.inl (Or.inr ⟨hre, hneg⟩)
          · exact Or.inl (Or.inl (Or.inl ⟨hre, hpos⟩))
        · exact Or.inl (Or.inl (Or.inr hgt))
      · rintro (((⟨hre, hpos⟩ | hgt) | ⟨hre, hneg⟩) | ⟨hre, hlt⟩)
        · exact ⟨hre, fun h => by simp [h] at hpos⟩
        · exact ⟨by linarith, fun h => by simp [h] at hgt⟩
        · exact ⟨hre, fun h => by simp [h] at hneg⟩
        · exact ⟨hre, fun h => by simp [h] at hlt⟩
    rw [hUeq]; exact h1324
  have hf_diff : DifferentiableOn ℂ riemannZeta U :=
    differentiableOn_riemannZeta.mono fun z hz => hz.2
  have hg_diff : DifferentiableOn ℂ (fun z => z / (z - 1) - z * emInt z) U := by
    refine (differentiableOn_id.div (differentiableOn_id.sub_const 1)
      (fun z (hz : z ∈ U) => sub_ne_zero.mpr hz.2)).sub
      (differentiableOn_id.mul (differentiableOn_emInt.mono fun z hz => hz.1))
  have hf_an : AnalyticOnNhd ℂ riemannZeta U := (analyticOnNhd_iff_differentiableOn hU_open).mpr hf_diff
  have hg_an : AnalyticOnNhd ℂ (fun z => z / (z - 1) - z * emInt z) U :=
    (analyticOnNhd_iff_differentiableOn hU_open).mpr hg_diff
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), riemannZeta z = z / (z - 1) - z * emInt z := by
    refine Filter.Eventually.frequently ?_
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (2 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))] with z hz
    have hre : 1 < z.re := by
      have hd : |z.re - 2| ≤ ‖z - 2‖ := by simpa using abs_re_le_norm (z - 2)
      have hb : ‖z - 2‖ < 1 / 2 := by simpa [dist_eq_norm] using mem_ball.mp hz
      linarith [(abs_le.mp (hd.trans hb.le)).1]
    exact hgt1 z hre
  exact hf_an.eqOn_of_preconnected_of_frequently_eq hg_an hU_conn (by simp [U]) hfreq ⟨hs, h1⟩

/-! ## Explicit bounds on `riemannZeta₁` and `riemannZeta (2 + t * I)` -/

theorem riemannZeta₁_eq_em {s : ℂ} (hs : 0 < s.re) :
    riemannZeta₁ s = s - s * (s - 1) * emInt s := by
  by_cases h1 : s = 1
  · subst h1; simp
  · rw [show riemannZeta₁ s = (s - 1) * riemannZeta s by
          rw [riemannZeta_eq_inv_sub_mul h1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr h1), one_mul],
        riemannZeta_eq_em hs h1]
    have hne : s - 1 ≠ 0 := sub_ne_zero.mpr h1
    field_simp

theorem norm_riemannZeta₁_le {s : ℂ} (hs : (1 : ℝ) / 2 ≤ s.re) :
    ‖riemannZeta₁ s‖ ≤ ‖s‖ + 2 * ‖s‖ * ‖s - 1‖ := by
  have hs0 : 0 < s.re := by linarith
  rw [riemannZeta₁_eq_em hs0]
  calc ‖s - s * (s - 1) * emInt s‖
      ≤ ‖s‖ + ‖s * (s - 1) * emInt s‖ := norm_sub_le _ _
    _ = ‖s‖ + ‖s‖ * ‖s - 1‖ * ‖emInt s‖ := by simp only [norm_mul]
    _ ≤ ‖s‖ + ‖s‖ * ‖s - 1‖ * (1 / s.re) := by gcongr; exact norm_emInt_le hs0
    _ ≤ ‖s‖ + ‖s‖ * ‖s - 1‖ * 2 := by
        gcongr
        rw [div_le_iff₀ hs0]; linarith
    _ = ‖s‖ + 2 * ‖s‖ * ‖s - 1‖ := by ring

theorem norm_riemannZeta₁_sub_one_le {s : ℂ} (hs : ‖s - 1‖ ≤ 0.3) :
    ‖riemannZeta₁ s - 1‖ ≤ 6 / 7 := by
  have hre_sub : |s.re - 1| ≤ 0.3 :=
    (show |s.re - 1| ≤ ‖s - 1‖ by simpa using abs_re_le_norm (s - 1)).trans hs
  have hsre : 0.7 ≤ s.re := by linarith [(abs_le.mp hre_sub).1]
  have hs_norm : ‖s‖ ≤ 1.3 := by
    calc ‖s‖ = ‖(s - 1) + 1‖ := by ring_nf
      _ ≤ ‖s - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 0.3 + 1 := by simpa using hs
      _ = 1.3 := by norm_num
  rw [riemannZeta₁_eq_em (by linarith)]
  calc ‖s - s * (s - 1) * emInt s - 1‖
      = ‖(s - 1) * (1 - s * emInt s)‖ := by ring_nf
    _ = ‖s - 1‖ * ‖1 - s * emInt s‖ := norm_mul _ _
    _ ≤ ‖s - 1‖ * (1 + ‖s‖ * ‖emInt s‖) := by
        gcongr
        calc ‖1 - s * emInt s‖ ≤ ‖(1 : ℂ)‖ + ‖s * emInt s‖ := norm_sub_le _ _
          _ = 1 + ‖s‖ * ‖emInt s‖ := by simp
    _ ≤ 0.3 * (1 + 1.3 * (1 / 0.7)) := by
        have hem : ‖emInt s‖ ≤ 1 / 0.7 := (norm_emInt_le (by linarith)).trans
          (one_div_le_one_div_of_le (by norm_num) hsre)
        gcongr
    _ = 6 / 7 := by norm_num

theorem riemannZeta₁_ne_zero_near_one {s : ℂ} (hs : ‖s - 1‖ ≤ 0.3) :
    riemannZeta₁ s ≠ 0 := by
  intro h0
  have hb := norm_riemannZeta₁_sub_one_le hs
  rw [h0, zero_sub, norm_neg, norm_one] at hb
  norm_num at hb

theorem riemannZeta_ne_zero_near_one {s : ℂ} (hs : ‖s - 1‖ ≤ 0.3) :
    riemannZeta s ≠ 0 := by
  by_cases h1 : s = 1
  · subst h1; exact riemannZeta_one_ne_zero
  · rw [riemannZeta_eq_inv_sub_mul h1]
    exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr h1)) (riemannZeta₁_ne_zero_near_one hs)

theorem norm_logDeriv_riemannZeta₁_le_near_one {s : ℂ} (hs : ‖s - 1‖ ≤ 0.25) :
    ‖logDeriv riemannZeta₁ s‖ ≤ 260 := by
  have hlow : (1 : ℝ) / 7 ≤ ‖riemannZeta₁ s‖ := by
    have hb := norm_riemannZeta₁_sub_one_le (by linarith : ‖s - 1‖ ≤ 0.3)
    have hle : ‖(1 : ℂ)‖ ≤ ‖riemannZeta₁ s‖ + ‖riemannZeta₁ s - 1‖ := by
      calc ‖(1 : ℂ)‖ = ‖riemannZeta₁ s - (riemannZeta₁ s - 1)‖ := by ring_nf
        _ ≤ ‖riemannZeta₁ s‖ + ‖riemannZeta₁ s - 1‖ := norm_sub_le _ _
    simp only [norm_one] at hle; linarith
  have hderiv : ‖deriv riemannZeta₁ s‖ ≤ (13 / 7) / 0.05 := by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 0.05)
      differentiable_riemannZeta₁.diffContOnCl fun w hw => ?_
    have hws : ‖w - s‖ = 0.05 := by simpa [mem_sphere_iff_norm] using hw
    have hw1 : ‖w - 1‖ ≤ 0.3 := by
      calc ‖w - 1‖ = ‖(w - s) + (s - 1)‖ := by ring_nf
        _ ≤ ‖w - s‖ + ‖s - 1‖ := norm_add_le _ _
        _ ≤ 0.05 + 0.25 := by linarith
        _ = 0.3 := by norm_num
    have hb := norm_riemannZeta₁_sub_one_le hw1
    calc ‖riemannZeta₁ w‖ = ‖(riemannZeta₁ w - 1) + 1‖ := by ring_nf
      _ ≤ ‖riemannZeta₁ w - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 6 / 7 + 1 := by simpa using hb
      _ = 13 / 7 := by norm_num
  rw [logDeriv_apply, norm_div]
  calc ‖deriv riemannZeta₁ s‖ / ‖riemannZeta₁ s‖
      ≤ ((13 / 7) / 0.05) / (1 / 7) := by
        exact div_le_div₀ (by norm_num) hderiv (by norm_num) hlow
    _ = 260 := by norm_num

lemma logDeriv_riemannZeta₁_eq {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    logDeriv riemannZeta₁ s = logDeriv riemannZeta s + 1 / (s - 1) := by
  have heq : riemannZeta₁ =ᶠ[𝓝 s] fun w => (w - 1) * riemannZeta w := by
    filter_upwards [compl_singleton_mem_nhds hs] with w hw
    rw [riemannZeta_eq_inv_sub_mul hw, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hw), one_mul]
  have hd : deriv riemannZeta₁ s = deriv (fun w => (w - 1) * riemannZeta w) s := heq.deriv_eq
  have hmul_ld := logDeriv_mul (f := fun w : ℂ => w - 1) (g := riemannZeta) s (sub_ne_zero.mpr hs) hz
    (differentiableAt_id.sub_const 1) (differentiableAt_riemannZeta hs)
  rw [logDeriv_apply, hd, heq.self_of_nhds, ← logDeriv_apply]
  change logDeriv ((fun w : ℂ => w - 1) * riemannZeta) s = _
  rw [hmul_ld]
  have h1 : logDeriv (fun w : ℂ => w - 1) s = 1 / (s - 1) := by
    rw [logDeriv_apply, deriv_sub_const, deriv_id'']
  rw [h1, add_comm]

theorem norm_riemannZeta_two_ge (t : ℝ) : (1 : ℝ) / 3 ≤ ‖riemannZeta (2 + t * I)‖ := by
  have hre : 1 < (2 + t * I).re := by simp
  have hhas : HasSum (fun n : ℕ => LSeries.term 1 (2 + t * I) n) (riemannZeta (2 + t * I)) := by
    rw [← LSeries_one_eq_riemannZeta hre]
    exact (LSeriesSummable_one_iff.mpr hre).LSeriesHasSum
  have hsum_norm : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (π ^ 2 / 6) := hasSum_zeta_two
  have htail_has : HasSum (fun n : ℕ => LSeries.term 1 (2 + t * I) (n + 2))
      (riemannZeta (2 + t * I) - 1) := by
    have h1 := (hasSum_nat_add_iff' 2).mpr hhas
    have hinit : ∑ i ∈ Finset.range 2, LSeries.term 1 (2 + t * I) i = 1 := by
      simp [Finset.sum_range_succ, LSeries.term]
    simpa [hinit] using h1
  have htail_real : HasSum (fun n : ℕ => (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2) (π ^ 2 / 6 - 1) := by
    have h1 := (hasSum_nat_add_iff' 2).mpr hsum_norm
    have hinit : ∑ i ∈ Finset.range 2, (1 : ℝ) / (i : ℝ) ^ 2 = 1 := by
      simp [Finset.sum_range_succ]
    convert h1 using 1
    rw [hinit]
  have hnorm_tail : ‖riemannZeta (2 + t * I) - 1‖ ≤ π ^ 2 / 6 - 1 := by
    have hbd : ∀ n : ℕ, ‖LSeries.term 1 (2 + t * I) (n + 2)‖ ≤ (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 := by
      intro n
      have hpos : (0 : ℝ) < (n + 2 : ℕ) := by positivity
      simp only [LSeries.term, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
        Pi.one_apply, one_div, norm_inv]
      rw [Complex.norm_natCast_cpow_of_pos (by omega), show (2 + t * I).re = 2 by simp, Real.rpow_two]
    calc ‖riemannZeta (2 + t * I) - 1‖
        ≤ ∑' n : ℕ, ‖LSeries.term 1 (2 + t * I) (n + 2)‖ := by
            rw [← htail_has.tsum_eq]
            exact norm_tsum_le_tsum_norm (htail_real.summable.of_norm_bounded fun n => by
              rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hbd n)
      _ ≤ ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 :=
            Summable.tsum_le_tsum hbd
              (htail_real.summable.of_norm_bounded fun n => by
                rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hbd n)
              htail_real.summable
      _ = π ^ 2 / 6 - 1 := htail_real.tsum_eq
  have hpi : π < 3.15 := Real.pi_lt_d2
  have htri : 1 - ‖riemannZeta (2 + t * I) - 1‖ ≤ ‖riemannZeta (2 + t * I)‖ := by
    have hle : ‖(1 : ℂ)‖ ≤ ‖riemannZeta (2 + t * I)‖ + ‖riemannZeta (2 + t * I) - 1‖ := by
      calc ‖(1 : ℂ)‖ = ‖riemannZeta (2 + t * I) - (riemannZeta (2 + t * I) - 1)‖ := by ring_nf
        _ ≤ ‖riemannZeta (2 + t * I)‖ + ‖riemannZeta (2 + t * I) - 1‖ := norm_sub_le _ _
    simp only [norm_one] at hle; linarith
  nlinarith [Real.pi_pos]

/-! ## Blaschke product and Borel–Carathéodory partial fraction -/

/-- Blaschke factor vanishing to a pole at `ρ`, with modulus `1` on `sphere s₀ R`. -/
noncomputable def blaschke (s₀ : ℂ) (R : ℝ) (ρ s : ℂ) : ℂ :=
  ((R : ℂ) ^ 2 - star (ρ - s₀) * (s - s₀)) / ((R : ℂ) * (s - ρ))

lemma norm_blaschke_on_sphere {s₀ ρ s : ℂ} {R : ℝ} (hR : 0 < R) (hρ : ‖ρ - s₀‖ < R)
    (hs : ‖s - s₀‖ = R) : ‖blaschke s₀ R ρ s‖ = 1 := by
  have hsρ : s - ρ ≠ 0 := by
    intro h0; have : s = ρ := sub_eq_zero.mp h0; subst this; linarith
  have hden_ne : (R : ℂ) * (s - ρ) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') hsρ
  dsimp [blaschke]
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden_ne)]
  set a : ℂ := ρ - s₀
  set w : ℂ := s - s₀
  have hsw : s - ρ = w - a := by dsimp [w, a]; ring
  rw [hsw]
  have hsq : ‖(R : ℂ) ^ 2 - star a * w‖ ^ 2 = ‖(R : ℂ) * (w - a)‖ ^ 2 := by
    have hw_sq : starRingEnd ℂ w * w = (R : ℂ) ^ 2 := by
      have : normSq w = R ^ 2 := by rw [← Complex.sq_norm, hs]
      rw [mul_comm, Complex.mul_conj, ← Complex.ofReal_pow, this]
    have hl : (((‖(R : ℂ) ^ 2 - star a * w‖ ^ 2 : ℝ) : ℂ)) =
        starRingEnd ℂ ((R : ℂ) ^ 2 - starRingEnd ℂ a * w) * ((R : ℂ) ^ 2 - starRingEnd ℂ a * w) := by
      rw [star_def]
      calc (((‖(R : ℂ) ^ 2 - starRingEnd ℂ a * w‖ ^ 2 : ℝ) : ℂ))
          = ((R : ℂ) ^ 2 - starRingEnd ℂ a * w) * starRingEnd ℂ ((R : ℂ) ^ 2 - starRingEnd ℂ a * w) := by
              rw [Complex.mul_conj, ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq]
        _ = starRingEnd ℂ ((R : ℂ) ^ 2 - starRingEnd ℂ a * w) * ((R : ℂ) ^ 2 - starRingEnd ℂ a * w) := mul_comm _ _
    have hr : (((‖(R : ℂ) * (w - a)‖ ^ 2 : ℝ) : ℂ)) =
        starRingEnd ℂ ((R : ℂ) * (w - a)) * ((R : ℂ) * (w - a)) := by
      calc (((‖(R : ℂ) * (w - a)‖ ^ 2 : ℝ) : ℂ))
          = ((R : ℂ) * (w - a)) * starRingEnd ℂ ((R : ℂ) * (w - a)) := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        _ = starRingEnd ℂ ((R : ℂ) * (w - a)) * ((R : ℂ) * (w - a)) := mul_comm _ _
    apply Complex.ofReal_injective
    rw [hl, hr]
    simp only [map_sub, map_mul, map_pow, starRingEnd_self_apply, Complex.conj_ofReal]
    calc ((R : ℂ) ^ 2 - a * starRingEnd ℂ w) * ((R : ℂ) ^ 2 - starRingEnd ℂ a * w)
        = (R : ℂ) ^ 2 * ((R : ℂ) ^ 2 - starRingEnd ℂ a * w - a * starRingEnd ℂ w) +
            (starRingEnd ℂ w * w) * (a * starRingEnd ℂ a) := by ring
      _ = (R : ℂ) ^ 2 * ((R : ℂ) ^ 2 - starRingEnd ℂ a * w - a * starRingEnd ℂ w +
            a * starRingEnd ℂ a) := by rw [hw_sq]; ring
      _ = (R : ℂ) ^ 2 * (starRingEnd ℂ w * w - starRingEnd ℂ a * w - a * starRingEnd ℂ w +
            a * starRingEnd ℂ a) := by rw [hw_sq]
      _ = (R : ℂ) * (starRingEnd ℂ w - starRingEnd ℂ a) * ((R : ℂ) * (w - a)) := by ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

lemma blaschke_num_ne_zero {s₀ ρ s : ℂ} {R : ℝ} (hR : 0 < R) (hρ : ‖ρ - s₀‖ < R)
    (hs : ‖s - s₀‖ ≤ R) : (R : ℂ) ^ 2 - star (ρ - s₀) * (s - s₀) ≠ 0 := by
  intro h0
  have heq : (R : ℂ) ^ 2 = star (ρ - s₀) * (s - s₀) := sub_eq_zero.mp h0
  have hnorm : R ^ 2 = ‖ρ - s₀‖ * ‖s - s₀‖ := by
    have := congrArg (‖·‖) heq
    rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, star_def, Complex.norm_conj] at this
    exact this
  nlinarith [norm_nonneg (ρ - s₀), norm_nonneg (s - s₀)]

lemma blaschke_center_norm_ge {s₀ ρ : ℂ} {R r : ℝ} (hR : 0 < R) (_hr : 0 < r)
    (hρ : ‖ρ - s₀‖ ≤ r) (hρ_ne : ρ ≠ s₀) :
    R / r ≤ ‖blaschke s₀ R ρ s₀‖ := by
  dsimp [blaschke]
  simp only [sub_self, mul_zero, sub_zero, norm_div, norm_pow, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  have hd : 0 < ‖ρ - s₀‖ := by rw [norm_sub_rev]; exact norm_pos_iff.mpr (sub_ne_zero.mpr hρ_ne.symm)
  rw [show R ^ 2 / (R * ‖s₀ - ρ‖) = R / ‖ρ - s₀‖ by rw [norm_sub_rev]; field_simp]
  exact div_le_div_of_nonneg_left hR.le hd hρ

/-- Factor out all zeros of an entire function `f` in `closedBall s₀ r_Z` using Blaschke factors. -/
lemma factor_zeros_blaschke (f : ℂ → ℂ) (hf : Differentiable ℂ f) (s₀ : ℂ) (R r_Z : ℝ)
    (hr : 0 < r_Z) (hrR : r_Z < R) (Z : Finset ℂ)
    (hZ_mem : ∀ ρ ∈ Z, ‖ρ - s₀‖ ≤ r_Z)
    (hZ_eq : ∀ s : ℂ, ‖s - s₀‖ ≤ r_Z → (f s = 0 ↔ s ∈ Z))
    (hZ_ord_fin : ∀ ρ ∈ Z, analyticOrderAt f ρ ≠ ⊤) :
    ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F (ball s₀ R) ∧
      ContinuousOn F (closedBall s₀ R) ∧
      (∀ s ∈ closedBall s₀ R, s ∉ Z →
        F s = f s * ∏ ρ ∈ Z, (blaschke s₀ R ρ s) ^ analyticOrderNatAt f ρ) ∧
      (∀ s ∈ closedBall s₀ r_Z, F s ≠ 0) := by
  have hR : 0 < R := by linarith
  -- Prove by induction on any subset T ⊆ Z that we can factor out T!
  have hind : ∀ T : Finset ℂ, T ⊆ Z →
      ∃ F : ℂ → ℂ,
        Differentiable ℂ F ∧
        (∀ s : ℂ, s ∉ T → F s = f s * ∏ ρ ∈ T, (s - ρ)⁻¹ ^ analyticOrderNatAt f ρ) ∧
        (∀ s ∈ T, F s ≠ 0) ∧
        (∀ s : ℂ, s ∉ T → (F s = 0 ↔ f s = 0)) := by
    intro T
    induction T using Finset.cons_induction with
    | empty =>
      intro _
      exact ⟨f, hf, fun s _ => by simp, fun s hs => by simp at hs, fun s _ => Iff.rfl⟩
    | cons a T ha ih =>
      intro hsub
      have haZ : a ∈ Z := hsub (Finset.mem_cons_self _ _)
      have hTsub : T ⊆ Z := fun x hx => hsub (Finset.mem_cons_of_mem hx)
      obtain ⟨G, hG_diff, hG_eq, hG_neT, hG_zero⟩ := ih hTsub
      have hG_an : AnalyticAt ℂ G a :=
        ((analyticOnNhd_iff_differentiableOn isOpen_univ).mpr hG_diff.differentiableOn) a trivial
      have hf_an : AnalyticAt ℂ f a :=
        ((analyticOnNhd_iff_differentiableOn isOpen_univ).mpr hf.differentiableOn) a trivial
      have ha_notT : a ∉ T := ha
      set m : ℕ := analyticOrderNatAt f a
      -- Near a, G(s) = f(s) * P(s) where P(a) ≠ 0, so analyticOrderAt G a = m
      let P : ℂ → ℂ := fun s => ∏ ρ ∈ T, (s - ρ)⁻¹ ^ analyticOrderNatAt f ρ
      have hP_ne : ∀ ρ ∈ T, a - ρ ≠ 0 := fun ρ hρ => sub_ne_zero.mpr fun h => ha (h ▸ hρ)
      have hP_an : AnalyticAt ℂ P a := by
        have hpa : ∀ S : Finset ℂ, (∀ ρ ∈ S, a - ρ ≠ 0) →
            AnalyticAt ℂ (fun s => ∏ ρ ∈ S, (s - ρ)⁻¹ ^ analyticOrderNatAt f ρ) a := by
          intro S
          induction S using Finset.cons_induction with
          | empty => intro _; simpa using analyticAt_const (𝕜 := ℂ) (v := (1 : ℂ))
          | cons b S hb ih =>
            intro hne
            have h1 : AnalyticAt ℂ (fun s : ℂ => (s - b)⁻¹ ^ analyticOrderNatAt f b) a :=
              ((analyticAt_id.sub analyticAt_const).inv (hne b (Finset.mem_cons_self _ _))).pow _
            have h2 := ih fun ρ hρ => hne ρ (Finset.mem_cons_of_mem hρ)
            exact (h1.mul h2).congr (.of_forall fun s => by
              rw [Pi.mul_apply]; dsimp only; rw [Finset.prod_cons])
        exact hpa T hP_ne
      have hP_a_ne : P a ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (inv_ne_zero (hP_ne ρ hρ))
      have hG_near : G =ᶠ[𝓝 a] f * P := by
        have hopen : IsOpen (↑T : Set ℂ)ᶜ := T.finite_toSet.isClosed.isOpen_compl
        filter_upwards [hopen.mem_nhds ha_notT] with s hs
        exact hG_eq s hs
      have hord_eq : analyticOrderAt G a = (m : ℕ∞) := by
        rw [analyticOrderAt_congr hG_near, analyticOrderAt_mul hf_an hP_an,
            hP_an.analyticOrderAt_eq_zero.mpr hP_a_ne, add_zero,
            ← Nat.cast_analyticOrderNatAt (hZ_ord_fin a haZ)]
      obtain ⟨H, hH_an, hH_ne, hG_fact⟩ := hG_an.analyticOrderAt_eq_natCast.mp hord_eq
      -- Extend H globally as F(s) = if s = a then H s else G s / (s - a)^m
      let F : ℂ → ℂ := fun s => if s = a then H s else G s * (s - a)⁻¹ ^ m
      have hF_near : F =ᶠ[𝓝 a] H := by
        filter_upwards [hG_fact] with s hs
        dsimp [F]
        split_ifs with h
        · subst h; rfl
        · dsimp only [smul_eq_mul] at hs
          have hne : (s - a) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr h)
          rw [hs, inv_pow]; field_simp
      have hF_diff : Differentiable ℂ F := by
        intro s
        by_cases hsa : s = a
        · subst hsa
          exact (hH_an.congr hF_near.symm).differentiableAt
        · have hne : s - a ≠ 0 := sub_ne_zero.mpr hsa
          have hloc : F =ᶠ[𝓝 s] fun w => G w * (w - a)⁻¹ ^ m := by
            filter_upwards [compl_singleton_mem_nhds hsa] with w hw
            have hwa : w ≠ a := hw
            simp [F, hwa]
          exact (((hG_diff s).mul (((differentiableAt_id.sub_const a).inv hne).pow m)).congr_of_eventuallyEq hloc)
      refine ⟨F, hF_diff, ?_, ?_, ?_⟩
      · intro s hs
        have hsa : s ≠ a := fun h => hs (by subst h; exact Finset.mem_cons_self _ _)
        have hsT : s ∉ T := fun h => hs (Finset.mem_cons_of_mem h)
        dsimp [F]; rw [ite_eq_right hsa, hG_eq s hsT, Finset.prod_cons]; ring
      · intro s hs
        rcases Finset.mem_cons.mp hs with rfl | hsT
        · simp [F, hH_ne]
        · have hsa : s ≠ a := fun h => ha (h ▸ hsT)
          dsimp [F]; rw [ite_eq_right hsa]
          exact mul_ne_zero (hG_neT s hsT) (pow_ne_zero _ (inv_ne_zero (sub_ne_zero.mpr hsa)))
      · intro s hs
        have hsa : s ≠ a := fun h => hs (by subst h; exact Finset.mem_cons_self _ _)
        have hsT : s ∉ T := fun h => hs (Finset.mem_cons_of_mem h)
        dsimp [F]; rw [ite_eq_right hsa, mul_eq_zero]
        have hne : (s - a)⁻¹ ^ m ≠ 0 := pow_ne_zero _ (inv_ne_zero (sub_ne_zero.mpr hsa))
        rw [hG_zero s hsT]
        exact ⟨fun h => h.resolve_right hne, Or.inl⟩
  obtain ⟨F₀, hF₀_diff, hF₀_eq, hF₀_neZ, hF₀_zero⟩ := hind Z (Finset.Subset.refl Z)
  let N : ℂ → ℂ := fun s =>
    ∏ ρ ∈ Z, (((R : ℂ) ^ 2 - star (ρ - s₀) * (s - s₀)) / (R : ℂ)) ^ analyticOrderNatAt f ρ
  let F : ℂ → ℂ := fun s => F₀ s * N s
  have hN_diff : Differentiable ℂ N := fun s => by
    have hprod_d : ∀ T : Finset ℂ, DifferentiableAt ℂ
        (fun w => ∏ ρ ∈ T, (((R : ℂ) ^ 2 - star (ρ - s₀) * (w - s₀)) / (R : ℂ)) ^ analyticOrderNatAt f ρ) s := by
      intro T
      induction T using Finset.cons_induction with
      | empty => simp [differentiableAt_const]
      | cons b T hb ih =>
        have hd_b : DifferentiableAt ℂ
            (fun w => (((R : ℂ) ^ 2 - star (b - s₀) * (w - s₀)) / (R : ℂ)) ^ analyticOrderNatAt f b) s :=
          (((differentiableAt_const _).sub ((differentiableAt_const _).mul (differentiableAt_id.sub_const _))).div_const _).pow _
        exact (hd_b.mul ih).congr_of_eventuallyEq (.of_forall fun w => by
          dsimp only
          rw [Finset.prod_cons, Pi.mul_apply])
    exact hprod_d Z
  have hF_diff : Differentiable ℂ F := hF₀_diff.mul hN_diff
  refine ⟨F, hF_diff.differentiableOn, hF_diff.continuous.continuousOn, ?_, ?_⟩
  · intro s _ hsZ
    dsimp [F, N]; rw [hF₀_eq s hsZ]
    have hprod_eq :
        (∏ ρ ∈ Z, (s - ρ)⁻¹ ^ analyticOrderNatAt f ρ) *
        (∏ ρ ∈ Z, (((R : ℂ) ^ 2 - star (ρ - s₀) * (s - s₀)) / (R : ℂ)) ^ analyticOrderNatAt f ρ) =
        ∏ ρ ∈ Z, (blaschke s₀ R ρ s) ^ analyticOrderNatAt f ρ := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ρ _ => ?_
      rw [← mul_pow]; congr 1
      dsimp [blaschke]; rw [div_mul_eq_div_div]; ring
    simp only [star_def] at hprod_eq
    rw [mul_assoc, hprod_eq]
  · intro s hs
    have hsr : ‖s - s₀‖ ≤ r_Z := by simpa [mem_closedBall, dist_eq_norm] using hs
    have hN_ne : N s ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (div_ne_zero ?_ (Complex.ofReal_ne_zero.mpr hR.ne'))
      exact blaschke_num_ne_zero hR (lt_of_le_of_lt (hZ_mem ρ hρ) hrR) (hsr.trans hrR.le)
    refine mul_ne_zero ?_ hN_ne
    by_cases hsZ : s ∈ Z
    · exact hF₀_neZ s hsZ
    · intro h0
      have hfz := (hF₀_zero s hsZ).mp h0
      exact hsZ ((hZ_eq s hsr).mp hfz)

/-- Finite set of zeros of `riemannZeta` in `closedBall (2 + t * I) 1.2`. -/
noncomputable def zetaZerosFin (t : ℝ) : Finset ℂ :=
  ((isCompact_closedBall ((2 : ℂ) + (t : ℂ) * I) 1.2).inter_riemannZetaZeros_finite).toFinset

lemma mem_zetaZerosFin {t : ℝ} {ρ : ℂ} :
    ρ ∈ zetaZerosFin t ↔ ‖ρ - (2 + (t : ℂ) * I)‖ ≤ 1.2 ∧ riemannZeta ρ = 0 := by
  unfold zetaZerosFin
  rw [Set.Finite.mem_toFinset, mem_inter_iff, mem_closedBall, dist_eq_norm, mem_riemannZetaZeros]

/-- **Blaschke + Borel–Carathéodory partial fraction bound** for `logDeriv riemannZeta`
on `closedBall (2 + t * I) 1.02` for ALL `t : ℝ`! -/
theorem partial_fraction_logDeriv_zeta (t : ℝ) :
    let s₀ : ℂ := 2 + t * I
    let Z : Finset ℂ := zetaZerosFin t
    (∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℝ)) ≤ 24 * Real.log (|t| + 4) ∧
    (∀ s : ℂ, ‖s - s₀‖ ≤ 1.02 → s ≠ 1 → riemannZeta s ≠ 0 →
      ‖logDeriv riemannZeta s + 1 / (s - 1) -
          ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) / (s - ρ)‖ ≤
        1200 * Real.log (|t| + 4)) := by
  intro s₀ Z
  have hL_ge : Real.log 4 ≤ Real.log (|t| + 4) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  have hL_pos : 0 < Real.log (|t| + 4) := lt_of_lt_of_le (Real.log_pos (by norm_num)) hL_ge
  have hZ_mem : ∀ ρ ∈ Z, ‖ρ - s₀‖ ≤ 1.2 := fun ρ hρ => (mem_zetaZerosFin.mp hρ).1
  have hZ_eq : ∀ s : ℂ, ‖s - s₀‖ ≤ 1.2 → (riemannZeta₁ s = 0 ↔ s ∈ Z) := fun s hs => by
    rw [mem_zetaZerosFin]
    constructor
    · intro h0
      refine ⟨hs, ?_⟩
      have hne1 : s ≠ 1 := fun h => by subst h; simp at h0
      rw [riemannZeta_eq_inv_sub_mul hne1, h0, mul_zero]
    · rintro ⟨_, hz⟩
      have hne1 : s ≠ 1 := fun h => by subst h; exact riemannZeta_one_ne_zero hz
      rw [riemannZeta_eq_inv_sub_mul hne1, mul_eq_zero] at hz
      exact hz.resolve_left (inv_ne_zero (sub_ne_zero.mpr hne1))
  have hZ_ord_fin : ∀ ρ ∈ Z, analyticOrderAt riemannZeta₁ ρ ≠ ⊤ := fun ρ _ htop => by
    have heq : riemannZeta₁ =ᶠ[𝓝 ρ] 0 := analyticOrderAt_eq_top.mp htop
    have hall : Set.EqOn riemannZeta₁ 0 univ :=
      ((analyticOnNhd_iff_differentiableOn isOpen_univ).mpr
        differentiable_riemannZeta₁.differentiableOn).eqOn_of_preconnected_of_eventuallyEq
        analyticOnNhd_const isPreconnected_univ trivial heq
    have := hall (Set.mem_univ (1 : ℂ)); simp at this
  obtain ⟨F, hF_diff, hF_cont, hF_eq, hF_ne⟩ :=
    factor_zeros_blaschke riemannZeta₁ differentiable_riemannZeta₁ s₀ 1.4 1.2
      (by norm_num) (by norm_num) Z hZ_mem hZ_eq hZ_ord_fin
  let M : ℝ := Real.log (9 * (|t| + 4) ^ 2)
  have hM_le : M ≤ 3.6 * Real.log (|t| + 4) := by
    dsimp [M]
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    have hlog9 : Real.log (9 : ℝ) ≤ 1.6 * Real.log 4 := by
      have h9 : (9 : ℝ) < 4 ^ (1.6 : ℝ) := by
        have : (9 : ℝ) ^ 5 < (4 ^ (8 : ℕ)) := by norm_num
        have h1 : (9 : ℝ) ^ (5 : ℝ) < (4 : ℝ) ^ (8 : ℝ) := by exact_mod_cast this
        calc (9 : ℝ) = ((9 : ℝ) ^ (5 : ℝ)) ^ ((1 : ℝ) / 5) := by
                rw [← Real.rpow_mul (by norm_num)]; norm_num
          _ < ((4 : ℝ) ^ (8 : ℝ)) ^ ((1 : ℝ) / 5) :=
                Real.rpow_lt_rpow (by positivity) h1 (by norm_num)
          _ = 4 ^ (1.6 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
      calc Real.log 9 ≤ Real.log (4 ^ (1.6 : ℝ)) := Real.log_le_log (by norm_num) h9.le
        _ = 1.6 * Real.log 4 := Real.log_rpow (by norm_num) _
    linarith
  have hM_pos : 0 < M := Real.log_pos (by nlinarith [abs_nonneg t])
  -- Upper bound on frontier sphere(s₀, 1.4), extended to closedBall(s₀, 1.4) by maximum modulus
  have hF_bd : ∀ s ∈ closedBall s₀ 1.4, ‖F s‖ ≤ 3 * (|t| + 4) ^ 2 := fun s hs => by
    have hcl : s ∈ closure (ball s₀ 1.4) := by rwa [closure_ball s₀ (by norm_num)]
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (DiffContOnCl.mk hF_diff (by rwa [closure_ball s₀ (by norm_num)])) ?_ hcl
    intro s hs
    have hsn : ‖s - s₀‖ = 1.4 := by
      rw [frontier_ball s₀ (by norm_num), mem_sphere_iff_norm] at hs; exact hs
    have hs_mem : s ∈ closedBall s₀ 1.4 := by simp [mem_closedBall, dist_eq_norm, hsn]
    have hs_notZ : s ∉ Z := fun h => by linarith [hZ_mem s h]
    rw [hF_eq s hs_mem hs_notZ, norm_mul, norm_prod]
    have hB1 : ∏ ρ ∈ Z, ‖blaschke s₀ 1.4 ρ s‖ ^ analyticOrderNatAt riemannZeta₁ ρ = 1 :=
      Finset.prod_eq_one fun ρ hρ => by
        rw [norm_blaschke_on_sphere (by norm_num) (lt_of_le_of_lt (hZ_mem ρ hρ) (by norm_num)) hsn, one_pow]
    simp_rw [norm_pow]
    rw [hB1, mul_one]
    have hsre : (1 : ℝ) / 2 ≤ s.re := by
      have hd : |s.re - 2| ≤ ‖s - s₀‖ := by simpa [s₀] using abs_re_le_norm (s - s₀)
      linarith [(abs_le.mp (hd.trans hsn.le)).1]
    have hs_norm : ‖s‖ ≤ |t| + 4 := by
      calc ‖s‖ = ‖(s - s₀) + s₀‖ := by ring_nf
        _ ≤ ‖s - s₀‖ + ‖2 + (t : ℂ) * I‖ := norm_add_le _ _
        _ ≤ 1.4 + (‖(2 : ℂ)‖ + ‖(t : ℂ) * I‖) := by linarith [norm_add_le (2 : ℂ) ((t : ℂ) * I)]
        _ = 1.4 + (2 + |t|) := by simp
        _ ≤ |t| + 4 := by linarith
    have hs1_norm : ‖s - 1‖ ≤ |t| + 4 := by
      calc ‖s - 1‖ = ‖(s - s₀) + (s₀ - 1)‖ := by ring_nf
        _ ≤ ‖s - s₀‖ + ‖1 + (t : ℂ) * I‖ := by
            simpa [s₀, show (2 : ℂ) + t * I - 1 = 1 + t * I by ring] using norm_add_le (s - s₀) (s₀ - 1)
        _ ≤ 1.4 + (‖(1 : ℂ)‖ + ‖(t : ℂ) * I‖) := by linarith [norm_add_le (1 : ℂ) ((t : ℂ) * I)]
        _ = 1.4 + (1 + |t|) := by simp
        _ ≤ |t| + 4 := by linarith
    have hzh := norm_riemannZeta₁_le hsre
    nlinarith [abs_nonneg t, norm_nonneg s, norm_nonneg (s - 1)]
  -- Lower bound on ‖F s₀‖
  have hs₀_notZ : s₀ ∉ Z := fun h => by
    have hz := (hZ_eq s₀ (by simp; norm_num)).mpr h
    have hne1 : s₀ ≠ 1 := fun heq => by
      have := congrArg Complex.re heq; simp [s₀] at this
    exact riemannZeta_ne_zero_of_one_le_re (by rw [show s₀.re = 2 by simp [s₀]]; norm_num)
      (by rw [riemannZeta_eq_inv_sub_mul hne1, hz, mul_zero])
  set N_Z : ℝ := ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℝ)
  have hFs₀_ge : (1 : ℝ) / 3 * (7 / 6 : ℝ) ^ N_Z ≤ ‖F s₀‖ := by
    rw [hF_eq s₀ (mem_closedBall_self (by norm_num)) hs₀_notZ, norm_mul, norm_prod]
    have hs₀1 : 1 ≤ ‖s₀ - 1‖ := by
      have := abs_re_le_norm (s₀ - 1); simp [s₀] at this; norm_num at this; exact this
    have hz1_ge : (1 : ℝ) / 3 ≤ ‖riemannZeta₁ s₀‖ := by
      have hne1 : s₀ ≠ 1 := fun h => by have := congrArg Complex.re h; simp [s₀] at this
      rw [show riemannZeta₁ s₀ = (s₀ - 1) * riemannZeta s₀ by
            rw [riemannZeta_eq_inv_sub_mul hne1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hne1), one_mul],
          norm_mul]
      calc (1 : ℝ) / 3 = 1 * (1 / 3) := by ring
        _ ≤ ‖s₀ - 1‖ * ‖riemannZeta s₀‖ :=
            mul_le_mul hs₀1 (norm_riemannZeta_two_ge t) (by norm_num) (norm_nonneg _)
    have hB_ge : (7 / 6 : ℝ) ^ N_Z ≤ ∏ ρ ∈ Z, ‖blaschke s₀ 1.4 ρ s₀ ^ analyticOrderNatAt riemannZeta₁ ρ‖ := by
      have hrpow_sum : (7 / 6 : ℝ) ^ (∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℝ)) =
          ∏ ρ ∈ Z, (7 / 6 : ℝ) ^ (analyticOrderNatAt riemannZeta₁ ρ : ℝ) := by
        induction Z using Finset.cons_induction with
        | empty => simp
        | cons b T hb ih => rw [Finset.sum_cons, Finset.prod_cons, Real.rpow_add (by norm_num), ih]
      have hB_elem : ∀ ρ ∈ Z, (7 / 6 : ℝ) ^ (analyticOrderNatAt riemannZeta₁ ρ : ℝ) ≤
          ‖blaschke s₀ 1.4 ρ s₀ ^ analyticOrderNatAt riemannZeta₁ ρ‖ := fun ρ hρ => by
        rw [Real.rpow_natCast, norm_pow]
        have hρ_ne : ρ ≠ s₀ := fun h => hs₀_notZ (h ▸ hρ)
        have h1 : (7 : ℝ) / 6 ≤ ‖blaschke s₀ 1.4 ρ s₀‖ := by
          have := blaschke_center_norm_ge (by norm_num : (0 : ℝ) < 1.4) (by norm_num : (0 : ℝ) < 1.2)
            (hZ_mem ρ hρ) hρ_ne
          norm_num at this
          rwa [show (1.4 : ℝ) = 7 / 5 by norm_num]
        exact pow_le_pow_left₀ (by norm_num) h1 _
      have hprod_mono : ∀ T : Finset ℂ, (∀ ρ ∈ T, ρ ∈ Z) →
          ∏ ρ ∈ T, (7 / 6 : ℝ) ^ (analyticOrderNatAt riemannZeta₁ ρ : ℝ) ≤
            ∏ ρ ∈ T, ‖blaschke s₀ 1.4 ρ s₀ ^ analyticOrderNatAt riemannZeta₁ ρ‖ := by
        intro T
        induction T using Finset.cons_induction with
        | empty => intro _; simp
        | cons b T hb ih =>
          intro hsub
          rw [Finset.prod_cons, Finset.prod_cons]
          exact mul_le_mul (hB_elem b (hsub b (Finset.mem_cons_self _ _)))
            (ih fun ρ hρ => hsub ρ (Finset.mem_cons_of_mem hρ))
            (Finset.prod_nonneg fun _ _ => by positivity) (norm_nonneg _)
      rw [show N_Z = ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℝ) from rfl, hrpow_sum]
      exact hprod_mono Z fun _ h => h
    exact mul_le_mul hz1_ge hB_ge (by positivity) (norm_nonneg _)
  have hFs₀_ge_third : (1 : ℝ) / 3 ≤ ‖F s₀‖ := by
    have hN_nn : 0 ≤ N_Z := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hpow : 1 ≤ (7 / 6 : ℝ) ^ N_Z := Real.one_le_rpow (by norm_num) hN_nn
    linarith
  have hNZ_bound : N_Z ≤ 24 * Real.log (|t| + 4) := by
    have h1 : (1 : ℝ) / 3 * (7 / 6 : ℝ) ^ N_Z ≤ 3 * (|t| + 4) ^ 2 :=
      hFs₀_ge.trans (hF_bd s₀ (mem_closedBall_self (by norm_num)))
    have h2 : (7 / 6 : ℝ) ^ N_Z ≤ 9 * (|t| + 4) ^ 2 := by linarith
    have hlog := Real.log_le_log (by positivity) h2
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 7 / 6)] at hlog
    have hlog76 : (0.15 : ℝ) < Real.log (7 / 6 : ℝ) := by
      have hb := log_one_add_div_one_sub_bounds (t := (1 : ℝ) / 13) (by norm_num) (by norm_num)
      rw [show ((1 : ℝ) + 1 / 13) / (1 - 1 / 13) = 7 / 6 by norm_num] at hb
      have hnum : (0.15 : ℝ) < 2 * ((1 : ℝ) / 13 + ((1 : ℝ) / 13) ^ 3 / 3 + ((1 : ℝ) / 13) ^ 5 / 5 + ((1 : ℝ) / 13) ^ 7 / 7) := by
        norm_num
      linarith [hb.1]
    have hlogM : N_Z * 0.15 ≤ M := by
      have hN_nn : 0 ≤ N_Z := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      nlinarith
    linarith [hM_le]
  refine ⟨hNZ_bound, fun s hs hne1 hzs => ?_⟩
  -- Construct holomorphic log g of F / F s₀ on ball s₀ 1.2 with g s₀ = 0
  have hF_ball_diff : DifferentiableOn ℂ F (ball s₀ 1.2) :=
    hF_diff.mono (ball_subset_ball (by norm_num))
  have hF_ball_ne : ∀ w ∈ ball s₀ 1.2, F w ≠ 0 :=
    fun w hw => hF_ne w (ball_subset_closedBall hw)
  have hld_diff : DifferentiableOn ℂ (logDeriv F) (ball s₀ 1.2) := by
    have hd1 : DifferentiableOn ℂ (deriv F) (ball s₀ 1.2) :=
      (hF_ball_diff.analyticOnNhd isOpen_ball).deriv.differentiableOn
    exact hd1.div hF_ball_diff hF_ball_ne
  obtain ⟨g, hg_zero, hg_deriv⟩ := hld_diff.isExactOn_ball.with_val_at s₀ 0
  have hg_exp : ∀ w ∈ ball s₀ 1.2, F w / F s₀ = Complex.exp (g w) := by
    let q : ℂ → ℂ := fun w => F w * Complex.exp (-g w)
    have hq_diff : DifferentiableOn ℂ q (ball s₀ 1.2) := by
      refine hF_ball_diff.mul ?_
      intro w hw
      exact ((hg_deriv w hw).neg.cexp).differentiableAt.differentiableWithinAt
    have hq_d0 : ∀ w ∈ ball s₀ 1.2, deriv q w = 0 := by
      intro w hw
      have hFw : HasDerivAt F (deriv F w) w := (hF_ball_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
      have hgw : HasDerivAt g (logDeriv F w) w := hg_deriv w hw
      have hd : HasDerivAt q (deriv F w * Complex.exp (-g w) + F w * (Complex.exp (-g w) * -logDeriv F w)) w :=
        hFw.mul hgw.neg.cexp
      rw [hd.deriv, logDeriv_apply]
      have hne := hF_ball_ne w hw
      field_simp; ring
    have hq_const : ∀ w ∈ ball s₀ 1.2, q w = q s₀ := by
      intro w hw
      exact (convex_ball s₀ 1.2).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) hq_diff
        (fun z hz => by
          have := hq_d0 z hz
          rw [fderivWithin_of_isOpen isOpen_ball hz]
          ext; simp [fderiv_eq_smul_deriv, this]) hw (mem_ball_self (by norm_num))
    intro w hw
    have h1 := hq_const w hw
    dsimp [q] at h1
    rw [hg_zero, neg_zero, Complex.exp_zero, mul_one] at h1
    have hFs₀_ne : F s₀ ≠ 0 := hF_ne s₀ (mem_closedBall_self (by norm_num))
    rw [div_eq_iff hFs₀_ne, ← h1]
    calc F w = F w * (Complex.exp (-g w) * Complex.exp (g w)) := by
            rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = Complex.exp (g w) * (F w * Complex.exp (-g w)) := by ring
  -- Apply Borel–Carathéodory on ball 0 1.19
  have hre_g : ∀ z ∈ ball (0 : ℂ) 1.19, (g (s₀ + z)).re ≤ M := by
    intro z hz
    have hw : s₀ + z ∈ ball s₀ 1.2 := by
      have : ‖z‖ < 1.19 := mem_ball_zero_iff.mp hz
      simp only [mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith
    have hw_cl : s₀ + z ∈ closedBall s₀ 1.4 := ball_subset_closedBall (ball_subset_ball (by norm_num) hw)
    have hnorm : ‖F (s₀ + z) / F s₀‖ ≤ 9 * (|t| + 4) ^ 2 := by
      rw [norm_div]
      exact (div_le_div₀ (by positivity) (hF_bd _ hw_cl) (by norm_num) hFs₀_ge_third).trans_eq (by ring)
    rw [hg_exp _ hw, Complex.norm_exp] at hnorm
    exact (Real.le_log_iff_exp_le (by positivity)).mpr hnorm
  have hg_shift_diff : DifferentiableOn ℂ (fun z => g (s₀ + z)) (ball 0 1.19) := by
    intro z hz
    have hw : s₀ + z ∈ ball s₀ 1.2 := by
      have : ‖z‖ < 1.19 := mem_ball_zero_iff.mp hz
      simp only [mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith
    have hgd := (hg_deriv (s₀ + z) hw).comp z ((hasDerivAt_id z).const_add s₀)
    exact hgd.differentiableAt.differentiableWithinAt
  have hg_bd : ∀ w : ℂ, ‖w - s₀‖ ≤ 1.10 → ‖g w‖ ≤ (220 / 9) * M := by
    intro w hw
    have hz : w - s₀ ∈ ball (0 : ℂ) 1.19 := by rw [mem_ball_zero_iff]; linarith
    have hbc := Complex.borelCaratheodory_zero hM_pos hg_shift_diff hre_g (by norm_num : (0 : ℝ) < 1.19) hz
      (by simp [hg_zero])
    rw [show s₀ + (w - s₀) = w by ring] at hbc
    refine hbc.trans ?_
    have hden : (0 : ℝ) < 1.19 - ‖w - s₀‖ := by linarith
    calc 2 * M * ‖w - s₀‖ / (1.19 - ‖w - s₀‖)
        ≤ 2 * M * 1.10 / (1.19 - 1.10) :=
          div_le_div₀ (by positivity) (by nlinarith) (by norm_num) (by linarith)
      _ = (220 / 9) * M := by ring
  -- Cauchy circle estimate for ‖logDeriv F s‖ = ‖deriv g s‖ on sphere s 0.08
  have hldF_bd : ‖logDeriv F s‖ ≤ 306 * M := by
    have hs_ball : s ∈ ball s₀ 1.2 := by rw [mem_ball, dist_eq_norm]; linarith
    have hdg : deriv g s = logDeriv F s := (hg_deriv s hs_ball).deriv
    rw [← hdg]
    have hg_cl : DiffContOnCl ℂ g (ball s 0.08) := by
      have hg_diff_all : DifferentiableOn ℂ g (ball s₀ 1.2) :=
        fun w hw => (hg_deriv w hw).differentiableAt.differentiableWithinAt
      have hsub_cl : closure (ball s 0.08) ⊆ ball s₀ 1.2 := fun w hw => by
        have hw' : ‖w - s‖ ≤ 0.08 := by
          rw [closure_ball s (by norm_num)] at hw
          simpa [mem_closedBall, dist_eq_norm] using hw
        have : ‖w - s₀‖ < 1.2 := by
          calc ‖w - s₀‖ = ‖(w - s) + (s - s₀)‖ := by ring_nf
            _ ≤ ‖w - s‖ + ‖s - s₀‖ := norm_add_le _ _
            _ ≤ 0.08 + 1.02 := by linarith
            _ < 1.2 := by norm_num
        exact mem_ball.mpr (by simpa [dist_eq_norm] using this)
      exact DiffContOnCl.mk (hg_diff_all.mono (subset_closure.trans hsub_cl))
        (hg_diff_all.mono hsub_cl).continuousOn
    have hcauchy : ‖deriv g s‖ ≤ ((220 / 9) * M) / 0.08 :=
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 0.08) hg_cl fun w hw => by
        have hw' : ‖w - s‖ = 0.08 := by simpa [mem_sphere_iff_norm] using hw
        refine hg_bd w ?_
        calc ‖w - s₀‖ = ‖(w - s) + (s - s₀)‖ := by ring_nf
          _ ≤ ‖w - s‖ + ‖s - s₀‖ := norm_add_le _ _
          _ ≤ 0.08 + 1.02 := by linarith
          _ = 1.10 := by norm_num
    calc ‖deriv g s‖ ≤ ((220 / 9) * M) / 0.08 := hcauchy
      _ = (2750 / 9) * M := by ring
      _ ≤ 306 * M := by linarith
  -- Compute logDeriv F s = logDeriv riemannZeta s + 1/(s-1) - ∑ m_ρ/(s-ρ) - ∑ m_ρ * star(ρ-s₀)/(1.4^2 - star(ρ-s₀)*(s-s₀))
  have hs_notZ : s ∉ Z := fun h => by
    have h0 := (hZ_eq s (by linarith)).mpr h
    exact hzs (by rw [riemannZeta_eq_inv_sub_mul hne1, h0, mul_zero])
  have hF_loc : F =ᶠ[𝓝 s] fun w => riemannZeta₁ w * ∏ ρ ∈ Z, (blaschke s₀ 1.4 ρ w) ^ analyticOrderNatAt riemannZeta₁ ρ := by
    have hopen : IsOpen ((ball s₀ 1.4) \ (Z : Set ℂ)) :=
      isOpen_ball.sdiff Z.finite_toSet.isClosed
    filter_upwards [hopen.mem_nhds ⟨by rw [mem_ball, dist_eq_norm]; linarith, hs_notZ⟩] with w hw
    exact hF_eq w (ball_subset_closedBall hw.1) hw.2
  have hB_ne : ∀ ρ ∈ Z, blaschke s₀ 1.4 ρ s ≠ 0 := fun ρ hρ => by
    unfold blaschke
    refine div_ne_zero (blaschke_num_ne_zero (R := (1.4 : ℝ)) (by norm_num)
      (lt_of_le_of_lt (hZ_mem ρ hρ) (by norm_num)) (by linarith)) ?_
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr fun h => hs_notZ (h ▸ hρ))
  have hB_diff : ∀ ρ ∈ Z, DifferentiableAt ℂ (blaschke s₀ 1.4 ρ) s := fun ρ hρ => by
    unfold blaschke
    refine DifferentiableAt.div ?_ ?_ (mul_ne_zero (by norm_num) (sub_ne_zero.mpr fun h => hs_notZ (h ▸ hρ)))
    · exact (differentiableAt_const _).sub ((differentiableAt_const _).mul (differentiableAt_id.sub_const _))
    · exact (differentiableAt_const _).mul (differentiableAt_id.sub_const _)
  have hld_blaschke : ∀ ρ ∈ Z,
      logDeriv (blaschke s₀ 1.4 ρ) s =
        -star (ρ - s₀) / ((1.4 : ℂ) ^ 2 - star (ρ - s₀) * (s - s₀)) - 1 / (s - ρ) := fun ρ hρ => by
    have hnum_ne := blaschke_num_ne_zero (s₀ := s₀) (ρ := ρ) (s := s) (R := (1.4 : ℝ))
      (by norm_num) (lt_of_le_of_lt (hZ_mem ρ hρ) (by norm_num)) (by linarith)
    have hden_ne : (1.4 : ℂ) * (s - ρ) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr fun h => hs_notZ (h ▸ hρ))
    have hdn : HasDerivAt (fun w : ℂ => (1.4 : ℂ) ^ 2 - star (ρ - s₀) * (w - s₀)) (-star (ρ - s₀)) s :=
      ((((hasDerivAt_id s).sub_const s₀).const_mul (star (ρ - s₀))).const_sub ((1.4 : ℂ) ^ 2)).congr_deriv (by ring)
    have hdd : HasDerivAt (fun w : ℂ => (1.4 : ℂ) * (w - ρ)) (1.4 : ℂ) s :=
      (((hasDerivAt_id s).sub_const ρ).const_mul (1.4 : ℂ)).congr_deriv (by ring)
    have hbeq : blaschke s₀ 1.4 ρ = (fun w : ℂ => (1.4 : ℂ) ^ 2 - star (ρ - s₀) * (w - s₀)) /
        (fun w : ℂ => (1.4 : ℂ) * (w - ρ)) := by
      ext w; unfold blaschke; push_cast; rfl
    rw [hbeq, logDeriv_div s hnum_ne hden_ne hdn.differentiableAt hdd.differentiableAt,
        logDeriv_apply, logDeriv_apply, hdn.deriv, hdd.deriv]
    have hsρ : s - ρ ≠ 0 := sub_ne_zero.mpr fun h => hs_notZ (h ▸ hρ)
    field_simp
  have hldF_eq : logDeriv F s = logDeriv riemannZeta s + 1 / (s - 1) -
      ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) / (s - ρ) -
      ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) *
        (star (ρ - s₀) / ((1.4 : ℂ) ^ 2 - star (ρ - s₀) * (s - s₀))) := by
    have hz1_ne : riemannZeta₁ s ≠ 0 := fun h0 => hs_notZ ((hZ_eq s (by linarith)).mp h0)
    have hld_eq : logDeriv F s =
        logDeriv (fun w => riemannZeta₁ w * ∏ ρ ∈ Z, (blaschke s₀ 1.4 ρ w) ^ analyticOrderNatAt riemannZeta₁ ρ) s := by
      rw [logDeriv_apply, logDeriv_apply, hF_loc.deriv_eq, hF_loc.self_of_nhds]
    have hprod_d : DifferentiableAt ℂ
        (fun w => ∏ ρ ∈ Z, (blaschke s₀ 1.4 ρ w) ^ analyticOrderNatAt riemannZeta₁ ρ) s := by
      have aux : ∀ T : Finset ℂ, (∀ ρ ∈ T, ρ ∈ Z) →
          DifferentiableAt ℂ (fun w => ∏ ρ ∈ T, (blaschke s₀ 1.4 ρ w) ^ analyticOrderNatAt riemannZeta₁ ρ) s := by
        intro T
        induction T using Finset.cons_induction with
        | empty => intro _; simp [differentiableAt_const]
        | cons b T hb ih =>
          intro hsub
          have h1 := (hB_diff b (hsub b (Finset.mem_cons_self _ _))).pow (analyticOrderNatAt riemannZeta₁ b)
          have h2 := ih fun ρ hρ => hsub ρ (Finset.mem_cons_of_mem hρ)
          exact (h1.mul h2).congr_of_eventuallyEq (.of_forall fun w => by
            dsimp only
            rw [Finset.prod_cons, Pi.mul_apply, Pi.pow_apply])
      exact aux Z fun _ h => h
    have hmul_ld := logDeriv_mul (f := riemannZeta₁)
      (g := fun w => ∏ ρ ∈ Z, (blaschke s₀ 1.4 ρ w) ^ analyticOrderNatAt riemannZeta₁ ρ) s hz1_ne
      (Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (hB_ne ρ hρ))
      (differentiable_riemannZeta₁ s) hprod_d
    rw [hld_eq]
    change logDeriv (riemannZeta₁ * fun w => ∏ ρ ∈ Z, (blaschke s₀ 1.4 ρ w) ^ analyticOrderNatAt riemannZeta₁ ρ) s = _
    have hprod_fun_eq : (fun w => ∏ ρ ∈ Z, (blaschke s₀ 1.4 ρ w) ^ analyticOrderNatAt riemannZeta₁ ρ) =
        ∏ ρ ∈ Z, fun w => (blaschke s₀ 1.4 ρ w) ^ analyticOrderNatAt riemannZeta₁ ρ := by
      ext w; simp [Finset.prod_apply]
    rw [hmul_ld, logDeriv_riemannZeta₁_eq hne1 hzs, hprod_fun_eq,
        logDeriv_prod (f := fun ρ w => (blaschke s₀ 1.4 ρ w) ^ analyticOrderNatAt riemannZeta₁ ρ)
          (fun ρ hρ => pow_ne_zero _ (hB_ne ρ hρ)) (fun ρ hρ => (hB_diff ρ hρ).pow _)]
    have hterms : ∑ ρ ∈ Z, logDeriv (fun w => (blaschke s₀ 1.4 ρ w) ^ analyticOrderNatAt riemannZeta₁ ρ) s =
        -(∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) / (s - ρ)) -
        (∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) *
          (star (ρ - s₀) / ((1.4 : ℂ) ^ 2 - star (ρ - s₀) * (s - s₀)))) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hld_pow : logDeriv (fun w => (blaschke s₀ 1.4 ρ w) ^ analyticOrderNatAt riemannZeta₁ ρ) s =
          (analyticOrderNatAt riemannZeta₁ ρ : ℂ) * logDeriv (blaschke s₀ 1.4 ρ) s := by
        have hdp : deriv (fun w => (blaschke s₀ 1.4 ρ w) ^ analyticOrderNatAt riemannZeta₁ ρ) s =
            (analyticOrderNatAt riemannZeta₁ ρ : ℂ) *
              (blaschke s₀ 1.4 ρ s) ^ (analyticOrderNatAt riemannZeta₁ ρ - 1) *
              deriv (blaschke s₀ 1.4 ρ) s :=
          ((hB_diff ρ hρ).hasDerivAt.pow (analyticOrderNatAt riemannZeta₁ ρ)).deriv
        have hb0 := hB_ne ρ hρ
        rw [logDeriv_apply, logDeriv_apply, hdp]
        cases hm : analyticOrderNatAt riemannZeta₁ ρ with
        | zero => simp
        | succ k => simp [pow_succ]; field_simp
      rw [hld_pow, hld_blaschke ρ hρ]; ring
    rw [hterms]; ring
  have hsum_B_bd : ‖∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) *
      (star (ρ - s₀) / ((1.4 : ℂ) ^ 2 - star (ρ - s₀) * (s - s₀)))‖ ≤ 2 * N_Z := by
    calc ‖∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) *
            (star (ρ - s₀) / ((1.4 : ℂ) ^ 2 - star (ρ - s₀) * (s - s₀)))‖
        ≤ ∑ ρ ∈ Z, ‖(analyticOrderNatAt riemannZeta₁ ρ : ℂ) *
            (star (ρ - s₀) / ((1.4 : ℂ) ^ 2 - star (ρ - s₀) * (s - s₀)))‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℝ) * 2 := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          rw [norm_mul, Complex.norm_natCast, norm_div, star_def, Complex.norm_conj]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hnum : ‖ρ - s₀‖ ≤ 1.2 := hZ_mem ρ hρ
          have hden : (0.7 : ℝ) ≤ ‖(1.4 : ℂ) ^ 2 - star (ρ - s₀) * (s - s₀)‖ := by
            have htri : ‖(1.4 : ℂ) ^ 2‖ - ‖star (ρ - s₀) * (s - s₀)‖ ≤
                ‖(1.4 : ℂ) ^ 2 - star (ρ - s₀) * (s - s₀)‖ := norm_sub_norm_le _ _
            have hprod : ‖star (ρ - s₀) * (s - s₀)‖ ≤ 1.2 * 1.02 := by
              rw [norm_mul, star_def, Complex.norm_conj]; nlinarith [norm_nonneg (ρ - s₀), norm_nonneg (s - s₀)]
            have h14 : ‖(1.4 : ℂ) ^ 2‖ = 1.96 := by norm_num
            linarith
          exact (div_le_div₀ (by norm_num) hnum (by norm_num) hden).trans (by norm_num)
      _ = 2 * N_Z := by rw [← Finset.sum_mul, mul_comm]
  have htarget : logDeriv riemannZeta s + 1 / (s - 1) -
      ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) / (s - ρ) =
      logDeriv F s + ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) *
        (star (ρ - s₀) / ((1.4 : ℂ) ^ 2 - star (ρ - s₀) * (s - s₀))) := by
    linear_combination -hldF_eq
  rw [htarget]
  calc ‖logDeriv F s + ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) *
            (star (ρ - s₀) / ((1.4 : ℂ) ^ 2 - star (ρ - s₀) * (s - s₀)))‖
      ≤ ‖logDeriv F s‖ + ‖∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) *
            (star (ρ - s₀) / ((1.4 : ℂ) ^ 2 - star (ρ - s₀) * (s - s₀)))‖ := norm_add_le _ _
    _ ≤ 306 * M + 2 * N_Z := add_le_add hldF_bd hsum_B_bd
    _ ≤ 306 * (3.6 * Real.log (|t| + 4)) + 2 * (24 * Real.log (|t| + 4)) := by linarith
    _ ≤ 1200 * Real.log (|t| + 4) := by linarith

/-! ## Classical `3 + 4 cos θ + cos (2θ) ≥ 0` zero-free region & log-derivative bound -/

/-- The explicit zero-free-region constant `c₀ = 1 / 120000`. -/
noncomputable def zetaC0 : ℝ := 1 / 120000

/-- Trigonometric `3-4-1` inequality on `-Re (logDeriv riemannZeta)`. -/
lemma three_four_one_logDeriv_zeta {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-logDeriv riemannZeta (σ : ℂ)).re +
        4 * (-logDeriv riemannZeta ((σ : ℂ) + t * I)).re +
        (-logDeriv riemannZeta ((σ : ℂ) + 2 * t * I)).re := by
  have hterm_eq : ∀ y : ℝ,
      (-logDeriv riemannZeta ((σ : ℂ) + y * I)).re =
        ∑' n : ℕ, if n = 0 then (0 : ℝ) else
          ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) * Real.cos (y * Real.log n) := by
    intro y
    have hre : 1 < ((σ : ℂ) + y * I).re := by simpa using hσ
    have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre
    have hsum : HasSum (fun n : ℕ => LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
        ((σ : ℂ) + y * I) n) (-logDeriv riemannZeta ((σ : ℂ) + y * I)) := by
      rw [logDeriv_apply, ← neg_div, ← hL]
      exact (ArithmeticFunction.LSeriesSummable_vonMangoldt hre).LSeriesHasSum
    have hre_has := (Complex.reCLM.hasSum hsum)
    rw [show (-logDeriv riemannZeta ((σ : ℂ) + y * I)).re = Complex.reCLM (-logDeriv riemannZeta ((σ : ℂ) + y * I)) from rfl,
        ← hre_has.tsum_eq]
    refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · simp [LSeries.term, hn]
    · have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp only [LSeries.term, hn, ↓reduceIte, Complex.reCLM_apply]
      have hcpow : ((n : ℂ) ^ ((σ : ℂ) + y * I))⁻¹ =
          ((n : ℝ) ^ (-σ) : ℝ) * ((Real.cos (y * Real.log n) : ℝ) -
            (Real.sin (y * Real.log n) : ℝ) * I) := by
        rw [← Complex.cpow_neg,
            show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl,
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
            ← Complex.ofReal_log hpos.le,
            show (Real.log n : ℂ) * -((σ : ℂ) + y * I) =
              ((-σ * Real.log n : ℝ) : ℂ) + ((-(y * Real.log n) : ℝ) : ℂ) * I by push_cast; ring,
            Complex.exp_add, Complex.exp_mul_I]
        have he1 : Complex.exp ((-σ * Real.log n : ℝ) : ℂ) = ((n : ℝ) ^ (-σ) : ℝ) := by
          rw [← Complex.ofReal_exp, mul_comm (-σ), ← Real.rpow_def_of_pos hpos]
        have he2 : Complex.cos ((-(y * Real.log n) : ℝ) : ℂ) = (Real.cos (y * Real.log n) : ℝ) := by
          rw [← Complex.ofReal_cos, Real.cos_neg]
        have he3 : Complex.sin ((-(y * Real.log n) : ℝ) : ℂ) = -(Real.sin (y * Real.log n) : ℝ) := by
          rw [← Complex.ofReal_sin, Real.sin_neg]; push_cast; rfl
        rw [he1, he2, he3]
        ring
      rw [div_eq_mul_inv, hcpow, ← mul_assoc, ← Complex.ofReal_mul]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
        Complex.sub_im, Complex.I_re, Complex.I_im]
      ring
  have hsumm : ∀ y : ℝ, Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else
      ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) * Real.cos (y * Real.log n)) := by
    intro y
    have hre : 1 < ((σ : ℂ) + y * I).re := by simpa using hσ
    have hs := (ArithmeticFunction.LSeriesSummable_vonMangoldt hre).norm
    refine hs.of_norm_bounded fun n => ?_
    by_cases hn : n = 0
    · simp [LSeries.term, hn]
    · have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp only [LSeries.term, hn, ↓reduceIte, Real.norm_eq_abs, Real.rpow_neg hpos.le,
        abs_mul, abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := n)),
        abs_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hpos.le σ))]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
          show ((σ : ℂ) + y * I).re = σ by simp, div_eq_mul_inv]
      exact mul_le_of_le_one_right
        (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hpos.le σ)))
        (Real.abs_cos_le_one _)
  have hsumm0 : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else
      ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)) :=
    (hsumm 0).congr fun n => by simp
  rw [show (σ : ℂ) = (σ : ℂ) + (0 : ℝ) * I by simp, hterm_eq 0,
      show (σ : ℂ) + (0 : ℝ) * I + t * I = (σ : ℂ) + t * I by simp, hterm_eq t,
      show (σ : ℂ) + (0 : ℝ) * I + 2 * t * I = (σ : ℂ) + (2 * t : ℝ) * I by push_cast; ring, hterm_eq (2 * t)]
  simp only [zero_mul, Real.cos_zero, mul_one]
  rw [← tsum_mul_left, ← tsum_mul_left,
      ← (hsumm0.mul_left 3).tsum_add (hsumm t |>.mul_left 4),
      ← ((hsumm0.mul_left 3).add (hsumm t |>.mul_left 4)).tsum_add (hsumm (2 * t))]
  refine tsum_nonneg fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    have htrig : 0 ≤ 3 + 4 * Real.cos (t * Real.log n) + Real.cos (2 * t * Real.log n) := by
      rw [show 2 * t * Real.log n = 2 * (t * Real.log n) by ring, Real.cos_two_mul]
      nlinarith [sq_nonneg (1 + Real.cos (t * Real.log n))]
    have hcoeff : 0 ≤ ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) :=
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    calc 0 ≤ (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)) *
            (3 + 4 * Real.cos (t * Real.log n) + Real.cos (2 * t * Real.log n)) :=
            mul_nonneg hcoeff htrig
      _ = 3 * (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)) +
            4 * (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) * Real.cos (t * Real.log n)) +
            ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) * Real.cos (2 * t * Real.log n) := by
            ring

/-- **Explicit de la Vallée Poussin zero-free region**:
`riemannZeta s ≠ 0` whenever `s ≠ 1` and `1 - zetaC0 / log (|s.im| + 4) ≤ s.re`. -/
theorem riemannZeta_ne_zero_zeroFree {s : ℂ} (hs1 : s ≠ 1)
    (hre : 1 - zetaC0 / Real.log (|s.im| + 4) ≤ s.re) : riemannZeta s ≠ 0 := by
  by_cases hge1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re hge1
  push Not at hge1
  set β := s.re
  set t := s.im
  set L := Real.log (|t| + 4)
  have hL_ge : Real.log 4 ≤ L := Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  have hlog4_gt : (1.38 : ℝ) < Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; linarith [Real.log_two_gt_d9]
  have hL_pos : 0 < L := by linarith
  have hc0_div_le : zetaC0 / L ≤ 0.001 := by
    dsimp [zetaC0]; rw [div_le_iff₀ hL_pos]; linarith
  -- Small |t| < 1/4: inside closedBall 1 0.3, where riemannZeta has no zeros!
  by_cases ht_small : |t| < 1 / 4
  · refine riemannZeta_ne_zero_near_one ?_
    have hre_sub : |β - 1| ≤ 0.001 := by rw [abs_le]; constructor <;> linarith
    have hsq : ‖s - 1‖ ^ 2 = (β - 1) ^ 2 + t ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [β, t]; ring
    nlinarith [sq_nonneg (β - 1), sq_nonneg t, abs_le.mp hre_sub, abs_lt.mp ht_small, norm_nonneg (s - 1)]
  push Not at ht_small
  -- |t| ≥ 1/4: apply 3-4-1 at σ = 1 + 1 / (14400 * L)
  intro hz
  set σ : ℝ := 1 + 1 / (14400 * L)
  have hσ_gt1 : 1 < σ := by dsimp [σ]; linarith [show (0 : ℝ) < 1 / (14400 * L) by positivity]
  have hσ_sub_le : σ - 1 ≤ 0.001 := by
    dsimp [σ]; rw [add_sub_cancel_left, div_le_iff₀ (by positivity)]; linarith
  have h341 := three_four_one_logDeriv_zeta hσ_gt1 t
  -- Bound 1: (-logDeriv riemannZeta σ).re ≤ 1 / (σ - 1) + 260
  have hb1 : (-logDeriv riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + 260 := by
    have hne : (σ : ℂ) ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this; linarith
    have hld := logDeriv_riemannZeta₁_eq hne (riemannZeta_ne_zero_of_one_le_re (by simpa using hσ_gt1.le))
    have hsub_eq : -logDeriv riemannZeta (σ : ℂ) = 1 / ((σ : ℂ) - 1) - logDeriv riemannZeta₁ (σ : ℂ) := by
      rw [hld]; ring
    rw [hsub_eq, sub_re, show (1 / ((σ : ℂ) - 1)).re = 1 / (σ - 1) by
      rw [show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_one,
          ← Complex.ofReal_div, Complex.ofReal_re]]
    have hnorm := norm_logDeriv_riemannZeta₁_le_near_one (s := (σ : ℂ)) (by
      rw [show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
      linarith)
    linarith [neg_le_abs (logDeriv riemannZeta₁ (σ : ℂ)).re, abs_re_le_norm (logDeriv riemannZeta₁ (σ : ℂ))]
  -- Helper: Re(1 / (σ + y*I - ρ)) ≥ 0 for any zeta zero ρ (since ρ.re < 1 < σ)
  have hre_inv_zero : ∀ y : ℝ, ∀ ρ : ℂ, riemannZeta ρ = 0 →
      0 ≤ (1 / ((σ : ℂ) + y * I - ρ)).re := fun y ρ hρ => by
    have hρ_lt1 : ρ.re < 1 := by
      by_contra hc; push Not at hc; exact riemannZeta_ne_zero_of_one_le_re hc hρ
    rw [one_div, Complex.inv_re]
    exact div_nonneg (by simp; linarith) (Complex.normSq_nonneg _)
  -- Helper: Re(1 / (σ + y*I - 1)) ≤ 1 whenever |y| ≥ 1/4 and σ - 1 ≤ 0.001
  have hre_pole : ∀ y : ℝ, (1 : ℝ) / 4 ≤ |y| → (1 / ((σ : ℂ) + y * I - 1)).re ≤ 1 := fun y hy => by
    rw [one_div, Complex.inv_re, Complex.normSq_apply]
    have hnum : ((σ : ℂ) + y * I - 1).re = σ - 1 := by simp
    have him : ((σ : ℂ) + y * I - 1).im = y := by simp
    rw [hnum, him]
    have hy2 : (1 : ℝ) / 16 ≤ y ^ 2 := by nlinarith [sq_abs y]
    rw [div_le_one (by nlinarith)]; nlinarith
  -- Bound 2: (-logDeriv riemannZeta (σ + t*I)).re ≤ 1 - 1 / (σ - β) + 1200 * L
  have hb2 : (-logDeriv riemannZeta ((σ : ℂ) + t * I)).re ≤ 1 - 1 / (σ - β) + 1200 * L := by
    have hpf := (partial_fraction_logDeriv_zeta t).2 ((σ : ℂ) + t * I)
      (by rw [show (σ : ℂ) + t * I - (2 + t * I) = ((σ - 2 : ℝ) : ℂ) by push_cast; ring,
              Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith)
      (fun h => by have := congrArg Complex.re h; simp at this; linarith)
      (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))
    set Zt : Finset ℂ := zetaZerosFin t
    have hs_mem : s ∈ Zt := mem_zetaZerosFin.mpr ⟨by
      rw [show s - (2 + t * I) = ((β - 2 : ℝ) : ℂ) by apply Complex.ext <;> simp [β, t],
          Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      linarith, hz⟩
    have hord_ge1 : (1 : ℝ) ≤ (analyticOrderNatAt riemannZeta₁ s : ℝ) := by
      have hz1 : riemannZeta₁ s = 0 := by
        rw [riemannZeta_eq_inv_sub_mul hs1, mul_eq_zero] at hz
        exact hz.resolve_left (inv_ne_zero (sub_ne_zero.mpr hs1))
      have hne_top : analyticOrderAt riemannZeta₁ s ≠ ⊤ := fun htop => by
        have hall : Set.EqOn riemannZeta₁ 0 univ :=
          ((analyticOnNhd_iff_differentiableOn isOpen_univ).mpr
            differentiable_riemannZeta₁.differentiableOn).eqOn_of_preconnected_of_eventuallyEq
            analyticOnNhd_const isPreconnected_univ trivial (analyticOrderAt_eq_top.mp htop)
        have := hall (Set.mem_univ (1 : ℂ)); simp at this
      have hne0 : analyticOrderNatAt riemannZeta₁ s ≠ 0 := by
        intro h0
        have := (((analyticOnNhd_iff_differentiableOn isOpen_univ).mpr
          differentiable_riemannZeta₁.differentiableOn) s trivial).analyticOrderAt_eq_zero.mp
          (by rw [← Nat.cast_analyticOrderNatAt hne_top, h0]; simp)
        exact this hz1
      exact_mod_cast Nat.pos_of_ne_zero hne0
    have hsum_ge : 1 / (σ - β) ≤ (∑ ρ ∈ Zt, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) / ((σ : ℂ) + t * I - ρ)).re := by
      rw [Complex.re_sum]
      have hterm_nn : ∀ ρ ∈ Zt, 0 ≤ ((analyticOrderNatAt riemannZeta₁ ρ : ℂ) / ((σ : ℂ) + t * I - ρ)).re := by
        intro ρ hρ
        have hρz : riemannZeta ρ = 0 := (mem_zetaZerosFin.mp hρ).2
        rw [div_eq_mul_inv, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
        exact mul_nonneg (Nat.cast_nonneg _) (by simpa [one_div] using hre_inv_zero t ρ hρz)
      calc 1 / (σ - β)
          ≤ (analyticOrderNatAt riemannZeta₁ s : ℝ) * (1 / (σ - β)) := by
            have hinv_nn : 0 ≤ 1 / (σ - β) := div_nonneg zero_le_one (by linarith)
            nlinarith
        _ = ((analyticOrderNatAt riemannZeta₁ s : ℂ) / ((σ : ℂ) + t * I - s)).re := by
            rw [show (σ : ℂ) + t * I - s = ((σ - β : ℝ) : ℂ) by apply Complex.ext <;> simp [β, t],
                ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]; ring
        _ ≤ ∑ ρ ∈ Zt, ((analyticOrderNatAt riemannZeta₁ ρ : ℂ) / ((σ : ℂ) + t * I - ρ)).re :=
            Finset.single_le_sum hterm_nn hs_mem
    have hre_err := (abs_le.mp ((abs_re_le_norm _).trans hpf)).1
    simp only [sub_re, add_re, neg_re] at hre_err ⊢
    linarith [hre_pole t ht_small]
  -- Bound 3: (-logDeriv riemannZeta (σ + 2*t*I)).re ≤ 1 + 1800 * L
  have hb3 : (-logDeriv riemannZeta ((σ : ℂ) + 2 * t * I)).re ≤ 1 + 1800 * L := by
    have hpf := (partial_fraction_logDeriv_zeta (2 * t)).2 ((σ : ℂ) + (2 * t : ℝ) * I)
      (by rw [show (σ : ℂ) + (2 * t : ℝ) * I - (2 + (2 * t : ℝ) * I) = ((σ - 2 : ℝ) : ℂ) by push_cast; ring,
              Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith)
      (fun h => by have := congrArg Complex.re h; simp at this; linarith)
      (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))
    set Z2 : Finset ℂ := zetaZerosFin (2 * t)
    have hsum_nn : 0 ≤ (∑ ρ ∈ Z2, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) / ((σ : ℂ) + (2 * t : ℝ) * I - ρ)).re := by
      rw [Complex.re_sum]
      refine Finset.sum_nonneg fun ρ hρ => ?_
      have hρz : riemannZeta ρ = 0 := (mem_zetaZerosFin.mp hρ).2
      rw [div_eq_mul_inv, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (by simpa [one_div] using hre_inv_zero (2 * t) ρ hρz)
    have hlog2t : Real.log (|2 * t| + 4) ≤ 1.5 * L := by
      have hle : |2 * t| + 4 ≤ 2 * (|t| + 4) := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      calc Real.log (|2 * t| + 4) ≤ Real.log (2 * (|t| + 4)) := Real.log_le_log (by positivity) hle
        _ = Real.log 2 + L := Real.log_mul (by norm_num) (by positivity)
        _ ≤ 1.5 * L := by
            have : Real.log 2 = Real.log 4 / 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
            linarith
    have hre_err := (abs_le.mp ((abs_re_le_norm _).trans hpf)).1
    have hpole2 := hre_pole (2 * t) (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
    simp only [sub_re, add_re, neg_re, Complex.ofReal_mul, Complex.ofReal_ofNat] at hre_err hsum_nn hpole2 ⊢
    linarith
  -- Combine: 0 ≤ 3/(σ-1) - 4/(σ-β) + 7200*L, contradiction!
  have hcomb : 4 / (σ - β) ≤ 3 / (σ - 1) + 7200 * L := by
    have hmul : 3 * (1 / (σ - 1)) = 3 / (σ - 1) := by ring
    have hmul' : 4 * (1 / (σ - β)) = 4 / (σ - β) := by ring
    linarith
  have hσ_sub : σ - 1 = 1 / (14400 * L) := by dsimp [σ]; ring
  have hσβ_pos : 0 < σ - β := by linarith
  have hσβ_le : σ - β ≤ (1 / 14400 + zetaC0) / L := by
    have : 1 - β ≤ zetaC0 / L := by linarith
    calc σ - β = (σ - 1) + (1 - β) := by ring
      _ ≤ 1 / (14400 * L) + zetaC0 / L := by rw [hσ_sub]; linarith
      _ = (1 / 14400 + zetaC0) / L := by ring
  have h4_ge : 4 * L / (1 / 14400 + zetaC0) ≤ 4 / (σ - β) := by
    rw [show 4 * L / (1 / 14400 + zetaC0) = 4 / ((1 / 14400 + zetaC0) / L) by field_simp]
    exact div_le_div_of_nonneg_left (by norm_num) hσβ_pos hσβ_le
  have hrhs_eq : 3 / (σ - 1) + 7200 * L = 50400 * L := by rw [hσ_sub]; field_simp; ring
  have hcontra : (50400 : ℝ) < 4 / (1 / 14400 + zetaC0) := by dsimp [zetaC0]; norm_num
  have hstep : 4 * L / (1 / 14400 + zetaC0) ≤ 50400 * L := by linarith
  have hmul_c := mul_lt_mul_of_pos_right hcontra hL_pos
  linarith [show 4 / (1 / 14400 + zetaC0) * L = 4 * L / (1 / 14400 + zetaC0) by ring]

/-- **Explicit log-derivative bound** in the halved zero-free region:
for `1/4 ≤ |s.im|` and `1 - zetaC0 / (2 * log (|s.im| + 4)) ≤ s.re ≤ 2`,
`‖logDeriv riemannZeta s‖ ≤ 2 * 10 ^ 7 * (log (|s.im| + 4)) ^ 2`. -/
theorem norm_logDeriv_riemannZeta_le {s : ℂ} (ht : (1 : ℝ) / 4 ≤ |s.im|)
    (hlo : 1 - zetaC0 / (2 * Real.log (|s.im| + 4)) ≤ s.re) (hhi : s.re ≤ 2) :
    ‖logDeriv riemannZeta s‖ ≤ 2 * 10 ^ 7 * (Real.log (|s.im| + 4)) ^ 2 := by
  set t := s.im
  set L := Real.log (|t| + 4)
  have hL_ge : (1.38 : ℝ) < L := by
    have h1 : Real.log 4 ≤ L := Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h1
    push_cast at h1; linarith [Real.log_two_gt_d9]
  have hL_pos : 0 < L := by linarith
  have hgap_le : zetaC0 / (2 * L) ≤ 0.01 := by
    dsimp [zetaC0]; rw [div_le_iff₀ (by positivity)]; linarith
  have hs_ball : ‖s - (2 + t * I)‖ ≤ 1.02 := by
    rw [show s - (2 + t * I) = ((s.re - 2 : ℝ) : ℂ) by apply Complex.ext <;> simp [t],
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hs1 : s ≠ 1 := fun h => by
    have : t = 0 := by simpa [t] using congrArg Complex.im h
    rw [this, abs_zero] at ht; norm_num at ht
  have hzs : riemannZeta s ≠ 0 := riemannZeta_ne_zero_zeroFree hs1 (by
    have : zetaC0 / (2 * L) ≤ zetaC0 / L := div_le_div_of_nonneg_left (by dsimp [zetaC0]; norm_num) hL_pos (by linarith)
    linarith)
  obtain ⟨hNZ, hpf⟩ := partial_fraction_logDeriv_zeta t
  have hpf' := hpf s hs_ball hs1 hzs
  set Z : Finset ℂ := zetaZerosFin t
  have hsum_bd : ‖∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) / (s - ρ)‖ ≤
      (144 / zetaC0) * L ^ 2 := by
    calc ‖∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) / (s - ρ)‖
        ≤ ∑ ρ ∈ Z, ‖(analyticOrderNatAt riemannZeta₁ ρ : ℂ) / (s - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℝ) * (6 * L / zetaC0) := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hρ_ball : ‖ρ - (2 + t * I)‖ ≤ 1.2 := (mem_zetaZerosFin.mp hρ).1
          have hρ_z : riemannZeta ρ = 0 := (mem_zetaZerosFin.mp hρ).2
          have hρ_ne1 : ρ ≠ 1 := fun h => riemannZeta_one_ne_zero (h ▸ hρ_z)
          have hρ_im : |ρ.im - t| ≤ 1.2 := by
            have := abs_im_le_norm (ρ - (2 + t * I)); simpa using this.trans hρ_ball
          have hlog_ρ : Real.log (|ρ.im| + 4) ≤ 1.5 * L := by
            have hle1 : |ρ.im| + 4 ≤ |t| + 5.2 := by
              have := abs_add_le (ρ.im - t) t; rw [sub_add_cancel] at this; linarith
            have hle2 : |t| + 5.2 ≤ 2 * (|t| + 4) := by linarith [abs_nonneg t]
            calc Real.log (|ρ.im| + 4) ≤ Real.log (2 * (|t| + 4)) := Real.log_le_log (by positivity) (hle1.trans hle2)
              _ = Real.log 2 + L := Real.log_mul (by norm_num) (by positivity)
              _ ≤ 1.5 * L := by
                  have h1 : Real.log 4 ≤ L := Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
                  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h1; push_cast at h1; linarith
          have hρ_re : ρ.re < 1 - zetaC0 / Real.log (|ρ.im| + 4) := by
            by_contra hc; push Not at hc
            exact riemannZeta_ne_zero_zeroFree hρ_ne1 hc hρ_z
          have hlog_ρ_pos : 0 < Real.log (|ρ.im| + 4) :=
            lt_of_lt_of_le (Real.log_pos (by norm_num : (1 : ℝ) < 4))
              (Real.log_le_log (by norm_num : (0 : ℝ) < 4) (by linarith [abs_nonneg ρ.im]))
          have hdiv_ge : zetaC0 / (1.5 * L) ≤ zetaC0 / Real.log (|ρ.im| + 4) :=
            div_le_div_of_nonneg_left (by dsimp [zetaC0]; norm_num) hlog_ρ_pos hlog_ρ
          have hre_gap : zetaC0 / (6 * L) ≤ s.re - ρ.re := by
            have heq : zetaC0 / (1.5 * L) - zetaC0 / (2 * L) = zetaC0 / (6 * L) := by ring
            linarith
          have hnorm_ge : zetaC0 / (6 * L) ≤ ‖s - ρ‖ :=
            hre_gap.trans ((le_abs_self _).trans (abs_re_le_norm (s - ρ)))
          exact (inv_anti₀ (by dsimp [zetaC0]; positivity) hnorm_ge).trans_eq (by rw [inv_div])
      _ = (∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℝ)) * (6 * L / zetaC0) := by
          rw [← Finset.sum_mul]
      _ ≤ (24 * L) * (6 * L / zetaC0) := by
          exact mul_le_mul_of_nonneg_right hNZ (by dsimp [zetaC0]; positivity)
      _ = (144 / zetaC0) * L ^ 2 := by ring
  have hpole : ‖1 / (s - 1)‖ ≤ 4 := by
    rw [norm_div, norm_one]
    have him : (1 : ℝ) / 4 ≤ ‖s - 1‖ := ht.trans (by simpa using abs_im_le_norm (s - 1))
    exact (div_le_div_of_nonneg_left zero_le_one (by norm_num) him).trans_eq (by norm_num)
  have htri : ‖logDeriv riemannZeta s‖ ≤
      ‖logDeriv riemannZeta s + 1 / (s - 1) - ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) / (s - ρ)‖ +
      ‖∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) / (s - ρ)‖ + ‖1 / (s - 1)‖ := by
    set a : ℂ := logDeriv riemannZeta s + 1 / (s - 1) - ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) / (s - ρ)
    set b : ℂ := ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) / (s - ρ)
    set c : ℂ := 1 / (s - 1)
    have heq : logDeriv riemannZeta s = (a + b) - c := by dsimp [a, b, c]; ring
    rw [heq]
    exact (norm_sub_le (a + b) c).trans (by linarith [norm_add_le a b])
  have hcoeff : 144 / zetaC0 = 17280000 := by dsimp [zetaC0]; norm_num
  nlinarith

end Erdos320Proofs

end
end

/-! ### Upstream module `Erdos320Proofs/EffectivePNT.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Explicit Effective Prime Number Theorem: `π ⌊x⌋₊ ≥ x / log x` for `x ≥ exp (10 ^ 16 + 1)`

Using the explicit de la Vallée Poussin zero-free region and `‖logDeriv riemannZeta s‖` bound
from `ZetaBounds.lean`, we prove completely unconditionally in stock Mathlib `v4.36.0`:
1. `integral_boundary_rect_inv_sub`: `∮_{∂([a, b] × [-T, T])} (s - r)⁻¹ ds = 2πi` for `a < r < b`.
2. `perron_kernel_bound`: smoothed Perron formula for `y > 0, c > 1, T > 0`.
3. `psi1_approx`: `|∑_{n ≤ x} Λ(n) (x - n) - x ^ 2 / 2| ≤ x ^ 2 / (log x) ^ 5` for `x ≥ exp (10 ^ 16)`.
4. `psi_approx`: `|ψ x - x| ≤ 3 * x / (log x) ^ 2` for `x ≥ exp (10 ^ 16 + 1)`.
5. `pi_ge_div_log_explicit`: `x / log x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ)` for `x ≥ exp (10 ^ 16 + 1)`.

This threshold implies `z_sw = 40` suffices for the BGMS25 lower bound bootstrap!
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

section

open _root_.Complex _root_.Real _root_.Filter _root_.MeasureTheory Metric _root_.Set
open scoped BigOperators _root_.Topology

namespace Erdos320Proofs

/-! ## Elementary rectangle contour integral of `(s - r)⁻¹` -/

/-- Exact evaluation of `∫_{-T}^T (a + t * I)⁻¹ * I dt = 2 * I * arctan (T / a)` for `a ≠ 0`. -/
lemma integral_vert_inv {a T : ℝ} (ha : a ≠ 0) :
    ∫ t in (-T)..T, ((a : ℂ) + (t : ℂ) * I)⁻¹ * I = (2 * Real.arctan (T / a) : ℝ) * I := by
  -- Antiderivative of I / (a + t*I) is (1/2) * log(a^2 + t^2) + I * arctan(t / a)
  let G : ℝ → ℂ := fun t =>
    ((Real.log (a ^ 2 + t ^ 2) / 2 : ℝ) : ℂ) + (Real.arctan (t / a) : ℝ) * I
  have hG_deriv : ∀ t ∈ Set.uIcc (-T) T, HasDerivAt G (((a : ℂ) + (t : ℂ) * I)⁻¹ * I) t := by
    intro t _
    have hpos : 0 < a ^ 2 + t ^ 2 := by positivity
    have hd1 : HasDerivAt (fun x : ℝ => Real.log (a ^ 2 + x ^ 2) / 2) (t / (a ^ 2 + t ^ 2)) t := by
      have h := (((hasDerivAt_const t (a ^ 2)).add (hasDerivAt_pow 2 t)).log hpos.ne').div_const 2
      refine h.congr_deriv ?_; dsimp only [Pi.add_apply]; push_cast; simp only [pow_one]; ring
    have hd2 : HasDerivAt (fun x : ℝ => Real.arctan (x / a)) (a / (a ^ 2 + t ^ 2)) t := by
      have h := (Real.hasDerivAt_arctan (t / a)).comp t ((hasDerivAt_id t).div_const a)
      refine h.congr_deriv ?_; field_simp
    have hd := (hd1.ofReal_comp).add ((hd2.ofReal_comp).mul_const I)
    refine hd.congr_deriv ?_
    have hne : (a : ℂ) + (t : ℂ) * I ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0; simp at this; exact ha this
    have hsq : ((a : ℂ) + (t : ℂ) * I) * ((a : ℂ) - (t : ℂ) * I) = ((a ^ 2 + t ^ 2 : ℝ) : ℂ) := by
      push_cast; ring_nf; rw [I_sq]; ring
    apply mul_left_cancel₀ hne
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    have hpos_c : ((a ^ 2 + t ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    calc ((a : ℂ) + (t : ℂ) * I) * (((t / (a ^ 2 + t ^ 2) : ℝ) : ℂ) + ((a / (a ^ 2 + t ^ 2) : ℝ) : ℂ) * I)
        = (((a : ℂ) + (t : ℂ) * I) * ((t : ℂ) + (a : ℂ) * I)) / ((a ^ 2 + t ^ 2 : ℝ) : ℂ) := by
            push_cast; ring
      _ = (((a ^ 2 + t ^ 2 : ℝ) : ℂ) * I) / ((a ^ 2 + t ^ 2 : ℝ) : ℂ) := by
            congr 1; push_cast; ring_nf; rw [I_sq]; ring
      _ = I := mul_div_cancel_left₀ I hpos_c
  have hcont : Continuous (fun t : ℝ => ((a : ℂ) + (t : ℂ) * I)⁻¹ * I) := by
    refine Continuous.mul (Continuous.inv₀ (by fun_prop) fun t => ?_) continuous_const
    intro h0; have := congrArg Complex.re h0; simp at this; exact ha this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hcont.intervalIntegrable _ _)]
  dsimp [G]
  rw [neg_sq, show (-T) / a = -(T / a) by ring, Real.arctan_neg]
  push_cast; ring

/-- Exact evaluation of `∫_a^b (x + T * I)⁻¹ dx` for `T ≠ 0`. -/
lemma integral_horiz_inv {a b T : ℝ} (hT : T ≠ 0) :
    ∫ x in a..b, ((x : ℂ) + (T : ℂ) * I)⁻¹ =
      (((Real.log (b ^ 2 + T ^ 2) - Real.log (a ^ 2 + T ^ 2)) / 2 : ℝ) : ℂ) +
      ((Real.arctan (a / T) - Real.arctan (b / T) : ℝ) : ℂ) * I := by
  let G : ℝ → ℂ := fun x =>
    ((Real.log (x ^ 2 + T ^ 2) / 2 : ℝ) : ℂ) - (Real.arctan (x / T) : ℝ) * I
  have hG_deriv : ∀ x ∈ Set.uIcc a b, HasDerivAt G (((x : ℂ) + (T : ℂ) * I)⁻¹) x := by
    intro x _
    have hpos : 0 < x ^ 2 + T ^ 2 := by positivity
    have hd1 : HasDerivAt (fun u : ℝ => Real.log (u ^ 2 + T ^ 2) / 2) (x / (x ^ 2 + T ^ 2)) x := by
      have h := (((hasDerivAt_pow 2 x).add_const (T ^ 2)).log hpos.ne').div_const 2
      refine h.congr_deriv ?_; push_cast; ring
    have hd2 : HasDerivAt (fun u : ℝ => Real.arctan (u / T)) (T / (x ^ 2 + T ^ 2)) x := by
      have h := (Real.hasDerivAt_arctan (x / T)).comp x ((hasDerivAt_id x).div_const T)
      refine h.congr_deriv ?_; field_simp; ring
    have hd := (hd1.ofReal_comp).sub ((hd2.ofReal_comp).mul_const I)
    refine hd.congr_deriv ?_
    have hne : (x : ℂ) + (T : ℂ) * I ≠ 0 := by
      intro h0; have := congrArg Complex.im h0; simp at this; exact hT this
    have hpos_c : ((x ^ 2 + T ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    apply mul_left_cancel₀ hne
    rw [mul_inv_cancel₀ hne]
    calc ((x : ℂ) + (T : ℂ) * I) * (((x / (x ^ 2 + T ^ 2) : ℝ) : ℂ) - ((T / (x ^ 2 + T ^ 2) : ℝ) : ℂ) * I)
        = (((x : ℂ) + (T : ℂ) * I) * ((x : ℂ) - (T : ℂ) * I)) / ((x ^ 2 + T ^ 2 : ℝ) : ℂ) := by
            push_cast; ring
      _ = ((x ^ 2 + T ^ 2 : ℝ) : ℂ) / ((x ^ 2 + T ^ 2 : ℝ) : ℂ) := by
            congr 1; push_cast; ring_nf; rw [I_sq]; ring
      _ = 1 := div_self hpos_c
  have hcont : Continuous (fun x : ℝ => ((x : ℂ) + (T : ℂ) * I)⁻¹) := by
    refine Continuous.inv₀ (by fun_prop) fun x => ?_
    intro h0; have := congrArg Complex.im h0; simp at this; exact hT this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hcont.intervalIntegrable _ _)]
  dsimp [G]; push_cast; ring

/-- Exact boundary integral of `(s - r)⁻¹` around the rectangle `[a, b] × [-T, T]` for `a < r < b`
and `0 < T`: equals `2 * π * I`! -/
lemma rect_integral_inv_sub {a b r T : ℝ} (har : a < r) (hrb : r < b) (hT : 0 < T) :
    (∫ x in a..b, ((x : ℂ) - (T : ℂ) * I - (r : ℂ))⁻¹) -
    (∫ x in a..b, ((x : ℂ) + (T : ℂ) * I - (r : ℂ))⁻¹) +
    (∫ t in (-T)..T, ((b : ℂ) + (t : ℂ) * I - (r : ℂ))⁻¹ * I) -
    (∫ t in (-T)..T, ((a : ℂ) + (t : ℂ) * I - (r : ℂ))⁻¹ * I) = 2 * π * I := by
  have hsh_h : ∀ y : ℝ, ∫ x in a..b, ((x : ℂ) + (y : ℂ) * I - (r : ℂ))⁻¹ =
      ∫ u in (a - r)..(b - r), ((u : ℂ) + (y : ℂ) * I)⁻¹ := fun y => by
    have := intervalIntegral.integral_comp_sub_right (fun u : ℝ => ((u : ℂ) + (y : ℂ) * I)⁻¹) r (a := a) (b := b)
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
  have hbot : ∫ x in a..b, ((x : ℂ) - (T : ℂ) * I - (r : ℂ))⁻¹ =
      ∫ u in (a - r)..(b - r), ((u : ℂ) + ((-T : ℝ) : ℂ) * I)⁻¹ := by
    simpa [sub_eq_add_neg] using hsh_h (-T)
  have htop := hsh_h T
  have hv1 : ∫ t in (-T)..T, ((b : ℂ) + (t : ℂ) * I - (r : ℂ))⁻¹ * I =
      ∫ t in (-T)..T, (((b - r : ℝ) : ℂ) + (t : ℂ) * I)⁻¹ * I := by
    refine intervalIntegral.integral_congr fun t _ => by push_cast; ring_nf
  have hv2 : ∫ t in (-T)..T, ((a : ℂ) + (t : ℂ) * I - (r : ℂ))⁻¹ * I =
      ∫ t in (-T)..T, (((a - r : ℝ) : ℂ) + (t : ℂ) * I)⁻¹ * I := by
    refine intervalIntegral.integral_congr fun t _ => by push_cast; ring_nf
  rw [hbot, htop, hv1, hv2,
      integral_horiz_inv (neg_ne_zero.mpr hT.ne'),
      integral_horiz_inv hT.ne',
      integral_vert_inv (sub_pos.mpr hrb).ne',
      integral_vert_inv (sub_neg.mpr har).ne]
  have hsum_b : Real.arctan ((b - r) / T) + Real.arctan (T / (b - r)) = π / 2 := by
    rw [show T / (b - r) = ((b - r) / T)⁻¹ by field_simp,
        Real.arctan_inv_of_pos (div_pos (sub_pos.mpr hrb) hT)]; ring
  have hsum_a : Real.arctan ((r - a) / T) + Real.arctan (T / (r - a)) = π / 2 := by
    rw [show T / (r - a) = ((r - a) / T)⁻¹ by field_simp,
        Real.arctan_inv_of_pos (div_pos (sub_pos.mpr har) hT)]; ring
  have ha1 : (a - r) / T = -((r - a) / T) := by ring
  have ha2 : T / (a - r) = -(T / (r - a)) := by
    rw [show a - r = -(r - a) by ring, div_neg]
  have hdiv_neg1 : (a - r) / (-T) = (r - a) / T := by field_simp; ring
  have hdiv_neg2 : (b - r) / (-T) = -((b - r) / T) := by ring
  have hsq_eq : (a - r) ^ 2 = (r - a) ^ 2 := by ring
  simp only [neg_sq, hsq_eq, hdiv_neg1, hdiv_neg2, ha1, ha2, Real.arctan_neg]
  have hcomb : 2 * Real.arctan ((b - r) / T) + 2 * Real.arctan (T / (b - r)) +
      2 * Real.arctan ((r - a) / T) + 2 * Real.arctan (T / (r - a)) = 2 * π := by linarith
  have hc : (((2 * Real.arctan ((b - r) / T) + 2 * Real.arctan (T / (b - r)) +
      2 * Real.arctan ((r - a) / T) + 2 * Real.arctan (T / (r - a)) : ℝ) : ℂ)) = 2 * ↑π := by
    exact_mod_cast hcomb
  push_cast at hc ⊢
  linear_combination hc * I

/-! ## Smoothed Perron Formula -/

lemma perron_integrand_holo {y : ℝ} (hy : 0 < y) :
    DifferentiableOn ℂ (fun s : ℂ => (y : ℂ) ^ (s + 1) / (s * (s + 1)))
      {s : ℂ | s ≠ 0 ∧ s ≠ -1} := by
  intro s hs
  have hnum : DifferentiableAt ℂ (fun z : ℂ => (y : ℂ) ^ (z + 1)) s :=
    (differentiableAt_id.add_const 1).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))
  have hden : DifferentiableAt ℂ (fun z : ℂ => z * (z + 1)) s :=
    differentiableAt_id.mul (differentiableAt_id.add_const 1)
  have hne : s * (s + 1) ≠ 0 := mul_ne_zero hs.1 (fun h => hs.2 (eq_neg_of_add_eq_zero_left h))
  exact (hnum.div hden hne).differentiableWithinAt

lemma norm_perron_integrand {y : ℝ} (hy : 0 < y) (s : ℂ) :
    ‖(y : ℂ) ^ (s + 1) / (s * (s + 1))‖ = y ^ (s.re + 1) / (‖s‖ * ‖s + 1‖) := by
  rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
  simp

/-- **Smoothed Perron formula (uniform for all `y > 0`)**:
for `1 < c ≤ 2` and `1 ≤ T`,
`‖(1 / (2πi)) ∫_{-T}^T y^{c+it+1}/((c+it)(c+it+1)) i dt - max (y - 1) 0‖ ≤ 3 * y^{c+1} / T`. -/
theorem perron_kernel_bound {y c T : ℝ} (hy : 0 < y) (hc1 : 1 < c) (hc2 : c ≤ 2) (hT : 1 ≤ T) :
    ‖(1 / (2 * π * I)) *
        (∫ t in (-T)..T, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
          (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)) * I) -
        ((max (y - 1) 0 : ℝ) : ℂ)‖ ≤ 3 * y ^ (c + 1) / T := by
  let f : ℂ → ℂ := fun s => (y : ℂ) ^ (s + 1) / (s * (s + 1))
  have hT_pos : 0 < T := by linarith
  have h2pi_pos : 0 < 2 * π := by positivity
  have hnorm_pref : ‖(1 : ℂ) / (2 * π * I)‖ = 1 / (2 * π) := by
    simp [abs_of_pos Real.pi_pos]
  by_cases hy1 : y ≤ 1
  · -- Case 0 < y ≤ 1: shift vertical line RIGHT to R → ∞
    have hmax : max (y - 1) 0 = 0 := max_eq_right (by linarith)
    rw [hmax, Complex.ofReal_zero, sub_zero, norm_mul, hnorm_pref]
    have hshift : ∀ R : ℝ, c < R →
        ∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I) * I =
          (∫ x in c..R, f ((x : ℂ) - (T : ℂ) * I)) -
          (∫ x in c..R, f ((x : ℂ) + (T : ℂ) * I)) +
          (∫ t in (-T)..T, f ((R : ℂ) + (t : ℂ) * I) * I) := by
      intro R hR
      have hcauchy :
          (∫ x in c..R, f ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
          (∫ x in c..R, f ((x : ℂ) + (T : ℂ) * I)) +
          I • (∫ t in (-T)..T, f ((R : ℂ) + (t : ℂ) * I)) -
          I • (∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I)) = 0 := by
        have hraw := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
          ((c : ℂ) + ((-T : ℝ) : ℂ) * I) ((R : ℂ) + (T : ℂ) * I) (by
            refine (perron_integrand_holo hy).mono fun s hs => ?_
            have hre : c ≤ s.re := by
              simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
                sub_self, add_zero, Set.uIcc_of_le hR.le] at hs
              exact hs.1.1
            exact ⟨fun h => by simp [h] at hre; linarith, fun h => by simp [h] at hre; linarith⟩)
        simpa using hraw
      have hsub1 : ∫ x in c..R, f ((x : ℂ) + ((-T : ℝ) : ℂ) * I) =
          ∫ x in c..R, f ((x : ℂ) - (T : ℂ) * I) := by
        refine intervalIntegral.integral_congr fun x _ => by push_cast; ring_nf
      have hI1 : I • (∫ t in (-T)..T, f ((R : ℂ) + (t : ℂ) * I)) =
          ∫ t in (-T)..T, f ((R : ℂ) + (t : ℂ) * I) * I := by
        simp [smul_eq_mul, ← intervalIntegral.integral_const_mul, mul_comm]
      have hI2 : I • (∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I)) =
          ∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I) * I := by
        simp [smul_eq_mul, ← intervalIntegral.integral_const_mul, mul_comm]
      rw [hsub1, hI1, hI2] at hcauchy
      linear_combination -hcauchy
    have hbd_R : ∀ R : ℝ, max c T < R →
        ‖∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I) * I‖ ≤
          4 * y ^ (c + 1) / T + 2 * T * y ^ (R + 1) / R ^ 2 := by
      intro R hR
      have hcR : c < R := lt_of_le_of_lt (le_max_left _ _) hR
      have hTR : T < R := lt_of_le_of_lt (le_max_right _ _) hR
      rw [hshift R hcR]
      have hhoriz : ∀ sgn : ℝ, |sgn| = 1 →
          ‖∫ x in c..R, f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤ 2 * y ^ (c + 1) / T := by
        intro sgn hsgn
        have h1 : ‖∫ x in c..R, f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤
            ∫ x in c..R, y ^ (c + 1) / (x ^ 2 + T ^ 2) := by
          calc ‖∫ x in c..R, f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖
              ≤ ∫ x in c..R, ‖f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ :=
                intervalIntegral.norm_integral_le_integral_norm hcR.le
            _ ≤ ∫ x in c..R, y ^ (c + 1) / (x ^ 2 + T ^ 2) := by
                refine intervalIntegral.integral_mono_on hcR.le ?_ ?_ fun x hx => ?_
                · refine ContinuousOn.intervalIntegrable ?_
                  intro x hx
                  rw [Set.uIcc_of_le hcR.le] at hx
                  have hne1 : (x : ℂ) + ((sgn * T : ℝ) : ℂ) * I ≠ 0 := fun h => by
                    have := congrArg Complex.re h; simp at this; linarith [hx.1]
                  have hne2 : (x : ℂ) + ((sgn * T : ℝ) : ℂ) * I + 1 ≠ 0 := fun h => by
                    have := congrArg Complex.re h; simp at this; linarith [hx.1]
                  have hc1_at : ContinuousAt (fun u : ℝ => (y : ℂ) ^ ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * I + 1)) x :=
                    ContinuousAt.cpow continuousAt_const
                      (((Complex.continuous_ofReal.continuousAt).add continuousAt_const).add continuousAt_const)
                      (Or.inl (by simp [hy]))
                  have hc2_at : ContinuousAt (fun u : ℝ => ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * I) *
                      ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * I + 1)) x :=
                    ((Complex.continuous_ofReal.continuousAt).add continuousAt_const).mul
                      (((Complex.continuous_ofReal.continuousAt).add continuousAt_const).add continuousAt_const)
                  exact ((hc1_at.div hc2_at (mul_ne_zero hne1 hne2)).norm).continuousWithinAt
                · refine (Continuous.intervalIntegrable (by
                    refine continuous_const.div (by fun_prop) fun x => by positivity)) _ _
                · rw [norm_perron_integrand hy]
                  have hre : ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I).re = x := by simp
                  rw [hre]
                  have hy_le : y ^ (x + 1) ≤ y ^ (c + 1) :=
                    Real.rpow_le_rpow_of_exponent_ge hy hy1 (by linarith [hx.1])
                  have hsgn2 : sgn ^ 2 = 1 := by rw [← sq_abs, hsgn, one_pow]
                  have hnorm1 : x ^ 2 + T ^ 2 ≤ ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * I‖ ^ 2 := by
                    rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith [hsgn2]
                  have hnorm2 : x ^ 2 + T ^ 2 ≤ ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * I + 1‖ ^ 2 := by
                    rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith [hsgn2, hx.1]
                  have hden : x ^ 2 + T ^ 2 ≤
                      ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * I‖ * ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * I + 1‖ := by
                    have hs1 : Real.sqrt (x ^ 2 + T ^ 2) ≤ ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * I‖ :=
                      Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hnorm1⟩
                    have hs2 : Real.sqrt (x ^ 2 + T ^ 2) ≤ ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * I + 1‖ :=
                      Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hnorm2⟩
                    have hmul := mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (norm_nonneg _)
                    rwa [Real.mul_self_sqrt (by positivity : 0 ≤ x ^ 2 + T ^ 2)] at hmul
                  exact div_le_div₀ (by positivity) hy_le (by positivity) hden
        have h2 : ∫ x in c..R, (1 : ℝ) / (x ^ 2 + T ^ 2) ≤ 2 / T := by
          have hsplit : ∫ x in c..R, (1 : ℝ) / (x ^ 2 + T ^ 2) =
              (∫ x in c..max c T, (1 : ℝ) / (x ^ 2 + T ^ 2)) +
              (∫ x in max c T..R, (1 : ℝ) / (x ^ 2 + T ^ 2)) := by
            symm; refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_ <;>
              exact (continuous_const.div (by fun_prop) fun x => by positivity).intervalIntegrable _ _
          rw [hsplit]
          have hp1 : ∫ x in c..max c T, (1 : ℝ) / (x ^ 2 + T ^ 2) ≤ 1 / T := by
            calc ∫ x in c..max c T, (1 : ℝ) / (x ^ 2 + T ^ 2)
                ≤ ∫ _x in c..max c T, (1 : ℝ) / T ^ 2 := by
                  refine intervalIntegral.integral_mono_on (le_max_left _ _)
                    ((continuous_const.div (by fun_prop) fun x => by positivity).intervalIntegrable _ _)
                    intervalIntegrable_const fun x _ =>
                      one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg x])
              _ = (max c T - c) / T ^ 2 := by simp; ring
              _ ≤ T / T ^ 2 := by
                  refine div_le_div_of_nonneg_right ?_ (by positivity)
                  by_cases hct : c ≤ T
                  · rw [max_eq_right hct]; linarith
                  · rw [max_eq_left (by linarith)]; linarith
              _ = 1 / T := by field_simp
          have hp2 : ∫ x in max c T..R, (1 : ℝ) / (x ^ 2 + T ^ 2) ≤ 1 / T := by
            calc ∫ x in max c T..R, (1 : ℝ) / (x ^ 2 + T ^ 2)
                ≤ ∫ x in max c T..R, x ^ (-2 : ℝ) := by
                  refine intervalIntegral.integral_mono_on hR.le
                    ((continuous_const.div (by fun_prop) fun x => by positivity).intervalIntegrable _ _)
                    (ContinuousOn.intervalIntegrable fun x hx => by
                      rw [Set.uIcc_of_le hR.le] at hx
                      exact (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith [hx.1, le_max_right c T]))).continuousWithinAt)
                    fun x hx => by
                      have hx_pos : 0 < x := by linarith [hx.1, le_max_right c T]
                      rw [Real.rpow_neg hx_pos.le, Real.rpow_two, ← one_div]
                      exact one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg T])
              _ = (max c T)⁻¹ - R⁻¹ := by
                  rw [integral_rpow (Or.inr ⟨by norm_num, fun h0 => by
                    rw [Set.uIcc_of_le hR.le] at h0; linarith [h0.1, le_max_right c T]⟩)]
                  have hne1 : (max c T) ≠ 0 := by linarith [le_max_right c T]
                  have hne2 : R ≠ 0 := by linarith
                  simp [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]; ring
              _ ≤ (max c T)⁻¹ := by linarith [inv_nonneg.mpr (by linarith : 0 ≤ R)]
              _ ≤ 1 / T := by rw [one_div]; exact inv_anti₀ hT_pos (le_max_right _ _)
          calc (∫ x in c..max c T, (1 : ℝ) / (x ^ 2 + T ^ 2)) +
                  (∫ x in max c T..R, (1 : ℝ) / (x ^ 2 + T ^ 2))
              ≤ 1 / T + 1 / T := add_le_add hp1 hp2
            _ = 2 / T := by ring
        calc ‖∫ x in c..R, f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖
            ≤ ∫ x in c..R, y ^ (c + 1) * (1 / (x ^ 2 + T ^ 2)) := by
              convert h1 using 1; refine intervalIntegral.integral_congr fun x _ => by ring
          _ = y ^ (c + 1) * ∫ x in c..R, (1 : ℝ) / (x ^ 2 + T ^ 2) := intervalIntegral.integral_const_mul _ _
          _ ≤ y ^ (c + 1) * (2 / T) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 2 * y ^ (c + 1) / T := by ring
      have hvert : ‖∫ t in (-T)..T, f ((R : ℂ) + (t : ℂ) * I) * I‖ ≤ 2 * T * y ^ (R + 1) / R ^ 2 := by
        calc ‖∫ t in (-T)..T, f ((R : ℂ) + (t : ℂ) * I) * I‖
            ≤ ∫ t in (-T)..T, ‖f ((R : ℂ) + (t : ℂ) * I) * I‖ :=
              intervalIntegral.norm_integral_le_integral_norm (by linarith)
          _ ≤ ∫ _t in (-T)..T, y ^ (R + 1) / R ^ 2 := by
              refine intervalIntegral.integral_mono_on (by linarith) ?_ intervalIntegrable_const fun t _ => ?_
              · refine Continuous.intervalIntegrable ?_ _ _
                refine Continuous.norm (Continuous.mul ?_ continuous_const)
                refine Continuous.div (Continuous.cpow continuous_const (by fun_prop) (fun _ => Or.inl (by simp; linarith)))
                  (by fun_prop) (fun t => mul_ne_zero (fun h => by have := congrArg Complex.re h; simp at this; linarith)
                    (fun h => by have := congrArg Complex.re h; simp at this; linarith))
              · rw [norm_mul, norm_I, mul_one, norm_perron_integrand hy]
                simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
                have h1 : R ≤ ‖(R : ℂ) + (t : ℂ) * I‖ := by
                  have := abs_re_le_norm ((R : ℂ) + (t : ℂ) * I)
                  simp at this; exact (le_abs_self R).trans this
                have h2 : R ≤ ‖(R : ℂ) + (t : ℂ) * I + 1‖ := by
                  have := abs_re_le_norm ((R : ℂ) + (t : ℂ) * I + 1)
                  simp at this; linarith [(le_abs_self (R + 1)).trans this]
                have hR_pos : 0 < R := by linarith
                exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
          _ = 2 * T * y ^ (R + 1) / R ^ 2 := by simp; ring
      have hb1 := hhoriz (-1) (by norm_num)
      have hb2 := hhoriz 1 (by norm_num)
      simp only [one_mul, Complex.ofReal_neg, neg_mul] at hb1 hb2
      have htri : ‖(∫ x in c..R, f ((x : ℂ) - (T : ℂ) * I)) - (∫ x in c..R, f ((x : ℂ) + (T : ℂ) * I)) +
          (∫ t in (-T)..T, f ((R : ℂ) + (t : ℂ) * I) * I)‖ ≤
          ‖∫ x in c..R, f ((x : ℂ) - (T : ℂ) * I)‖ +
          ‖∫ x in c..R, f ((x : ℂ) + (T : ℂ) * I)‖ +
          ‖∫ t in (-T)..T, f ((R : ℂ) + (t : ℂ) * I) * I‖ := by
        have h1 := norm_add_le
          ((∫ x in c..R, f ((x : ℂ) - (T : ℂ) * I)) - (∫ x in c..R, f ((x : ℂ) + (T : ℂ) * I)))
          (∫ t in (-T)..T, f ((R : ℂ) + (t : ℂ) * I) * I)
        have h2 := norm_sub_le
          (∫ x in c..R, f ((x : ℂ) - (T : ℂ) * I))
          (∫ x in c..R, f ((x : ℂ) + (T : ℂ) * I))
        linarith
      have hb1' : ‖∫ x in c..R, f ((x : ℂ) - (T : ℂ) * I)‖ ≤ 2 * y ^ (c + 1) / T := by
        simpa [sub_eq_add_neg] using hb1
      have h4eq : 2 * y ^ (c + 1) / T + 2 * y ^ (c + 1) / T = 4 * y ^ (c + 1) / T := by ring
      linarith
    -- Let R → ∞ (2 * T * y^(R+1) / R^2 ≤ 2 * T / R^2 → 0)
    have ht0 : Tendsto (fun R : ℝ => 4 * y ^ (c + 1) / T + 2 * T * y ^ (R + 1) / R ^ 2)
        atTop (𝓝 (4 * y ^ (c + 1) / T)) := by
      have h1 : Tendsto (fun R : ℝ => 2 * T * y ^ (R + 1) / R ^ 2) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (by
          simpa using (tendsto_const_nhds (x := 2 * T)).div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
        rw [Real.norm_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity)
          (Real.rpow_le_one hy.le hy1 (by linarith))) (by positivity)
      simpa using tendsto_const_nhds.add h1
    have hlim : ‖∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I) * I‖ ≤ 4 * y ^ (c + 1) / T :=
      ge_of_tendsto ht0 (by
        filter_upwards [Filter.eventually_gt_atTop (max c T)] with R hR
        exact hbd_R R hR)
    have hpi : (2 : ℝ) ≤ π := Real.two_le_pi
    have hstep : 1 / (2 * π) * (4 * y ^ (c + 1) / T) ≤ 3 * y ^ (c + 1) / T := by
      rw [show 1 / (2 * π) * (4 * y ^ (c + 1) / T) = (2 / π) * (y ^ (c + 1) / T) by ring,
          show 3 * y ^ (c + 1) / T = 3 * (y ^ (c + 1) / T) by ring]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ Real.pi_pos).mpr (by linarith)) (by positivity)
    exact (mul_le_mul_of_nonneg_left hlim (by positivity)).trans hstep
  · -- Case y > 1: subtract poles y/s - 1/(s+1), shift vertical line LEFT to -R → -∞
    push Not at hy1
    have hmax : max (y - 1) 0 = y - 1 := max_eq_left (by linarith)
    rw [hmax]
    -- Define entire completion g(s) = (y^(s+1) - y*(s+1) + s) / (s*(s+1))
    let g : ℂ → ℂ := fun s => f s - (y : ℂ) / s + 1 / (s + 1)
    have hg_eq : ∀ s : ℂ, s ≠ 0 → s ≠ -1 →
        g s = ((y : ℂ) ^ (s + 1) - (y : ℂ) * (s + 1) + s) / (s * (s + 1)) := by
      intro s hs0 hs1
      have h1 : s + 1 ≠ 0 := fun h => hs1 (eq_neg_of_add_eq_zero_left h)
      dsimp [g, f]; field_simp
    -- Define continuous completion g_ext of g(s) = f(s) - y/s + 1/(s+1) at 0 and -1
    let g_ext : ℂ → ℂ := fun s =>
      if s = 0 then (y : ℂ) * (Real.log y : ℂ) - (y : ℂ) + 1
      else if s = -1 then (y : ℂ) - 1 - (Real.log y : ℂ)
      else g s
    have hg_cont_0 : ContinuousAt g_ext 0 := by
      rw [continuousAt_iff_punctured_nhds]
      have hd0 : HasDerivAt (fun s : ℂ => (y : ℂ) ^ (s + 1)) ((y : ℂ) * (Real.log y : ℂ)) 0 := by
        have h := ((hasDerivAt_id (0 : ℂ)).add_const 1).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))
        refine h.congr_deriv ?_
        have hlog : Complex.log (y : ℂ) = (Real.log y : ℂ) := (Complex.ofReal_log hy.le).symm
        simp only [id_eq, zero_add, Complex.cpow_one, hlog, mul_one]
      have hslope : Tendsto (fun s : ℂ => ((y : ℂ) ^ (s + 1) - (y : ℂ)) / s) (𝓝[≠] 0)
          (𝓝 ((y : ℂ) * (Real.log y : ℂ))) := by
        have := hd0.tendsto_slope_zero
        refine this.congr fun s => ?_
        simp [Complex.cpow_one, div_eq_inv_mul]
      have hlim : Tendsto (fun s : ℂ => (((y : ℂ) ^ (s + 1) - (y : ℂ)) / s - ((y : ℂ) - 1)) / (s + 1))
          (𝓝[≠] 0) (𝓝 (((y : ℂ) * (Real.log y : ℂ) - ((y : ℂ) - 1)) / 1)) := by
        have hd_t : Tendsto (fun s : ℂ => s + 1) (𝓝[≠] 0) (𝓝 (1 : ℂ)) := by
          have hc : ContinuousAt (fun s : ℂ => s + 1) 0 := continuousAt_id.add continuousAt_const
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        exact (hslope.sub tendsto_const_nhds).div hd_t one_ne_zero
      have heq_target : (((y : ℂ) * (Real.log y : ℂ) - ((y : ℂ) - 1)) / 1) = g_ext 0 := by
        simp [g_ext]; ring
      rw [heq_target] at hlim
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (compl_singleton_mem_nhds (by norm_num : (0 : ℂ) ≠ -1))]
        with s hs0 hs1
      have hs0' : s ≠ 0 := hs0
      rw [show g_ext s = g s by simp [g_ext, hs0', show s ≠ -1 from hs1], hg_eq s hs0' hs1]
      have h1 : s + 1 ≠ 0 := fun h => hs1 (eq_neg_of_add_eq_zero_left h)
      field_simp; ring
    have hg_cont_m1 : ContinuousAt g_ext (-1) := by
      rw [continuousAt_iff_punctured_nhds]
      have hdm1 : HasDerivAt (fun s : ℂ => (y : ℂ) ^ (s + 1)) (Real.log y : ℂ) (-1) := by
        have h := ((hasDerivAt_id (-1 : ℂ)).add_const 1).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))
        refine h.congr_deriv ?_
        have hlog : Complex.log (y : ℂ) = (Real.log y : ℂ) := (Complex.ofReal_log hy.le).symm
        simp only [id_eq, neg_add_cancel, Complex.cpow_zero, one_mul, hlog, mul_one]
      have hslope : Tendsto (fun s : ℂ => ((y : ℂ) ^ (s + 1) - 1) / (s + 1)) (𝓝[≠] (-1))
          (𝓝 (Real.log y : ℂ)) := by
        have h := (hasDerivAt_iff_tendsto_slope.mp hdm1)
        refine h.congr fun s => ?_
        simp [slope_def_field, sub_neg_eq_add]
      have hlim : Tendsto (fun s : ℂ => (((y : ℂ) ^ (s + 1) - 1) / (s + 1) - ((y : ℂ) - 1)) / s)
          (𝓝[≠] (-1)) (𝓝 (((Real.log y : ℂ) - ((y : ℂ) - 1)) / (-1))) :=
        ((hslope.sub tendsto_const_nhds).div
          ((continuousAt_id (x := (-1 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds) (by norm_num))
      have heq_target : (((Real.log y : ℂ) - ((y : ℂ) - 1)) / (-1)) = g_ext (-1) := by
        simp [g_ext]; ring
      rw [heq_target] at hlim
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (compl_singleton_mem_nhds (by norm_num : (-1 : ℂ) ≠ 0))]
        with s hs1 hs0
      rw [show g_ext s = g s by simp [g_ext, show s ≠ 0 from hs0, show s ≠ -1 from hs1], hg_eq s hs0 hs1]
      have h1 : s + 1 ≠ 0 := fun h => hs1 (eq_neg_of_add_eq_zero_left h)
      field_simp; ring
    have hg_ext_diff : ∀ s : ℂ, s ≠ 0 → s ≠ -1 → DifferentiableAt ℂ g_ext s := by
      intro s hs0 hs1
      have hopen : IsOpen ({(0 : ℂ), -1}ᶜ : Set ℂ) := (Set.Finite.isClosed (by simp)).isOpen_compl
      have hloc : g_ext =ᶠ[𝓝 s] g := by
        filter_upwards [hopen.mem_nhds (by simp [hs0, hs1])] with w hw
        have hw0 : w ≠ 0 := fun h => hw (by simp [h])
        have hw1 : w ≠ -1 := fun h => hw (by simp [h])
        simp [g_ext, hw0, hw1]
      have hd_f := (perron_integrand_holo hy).differentiableAt
        ((isOpen_compl_singleton.inter isOpen_compl_singleton).mem_nhds ⟨hs0, hs1⟩)
      have hd_g : DifferentiableAt ℂ g s :=
        (hd_f.sub ((differentiableAt_const _).div differentiableAt_id hs0)).add
          ((differentiableAt_const _).div (differentiableAt_id.add_const 1)
            (fun h => hs1 (eq_neg_of_add_eq_zero_left h)))
      exact hd_g.congr_of_eventuallyEq hloc
    have hshift : ∀ R : ℝ, 2 < R →
        (∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I) * I) - 2 * π * I * ((y - 1 : ℝ) : ℂ) =
          (∫ x in (-R)..c, f ((x : ℂ) + (T : ℂ) * I)) -
          (∫ x in (-R)..c, f ((x : ℂ) - (T : ℂ) * I)) +
          (∫ t in (-T)..T, f ((-R : ℂ) + (t : ℂ) * I) * I) := by
      intro R hR
      have hcg :
          (∫ x in (-R)..c, g_ext ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
          (∫ x in (-R)..c, g_ext ((x : ℂ) + (T : ℂ) * I)) +
          I • (∫ t in (-T)..T, g_ext ((c : ℂ) + (t : ℂ) * I)) -
          I • (∫ t in (-T)..T, g_ext ((-R : ℂ) + (t : ℂ) * I)) = 0 := by
        have hraw := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable g_ext
          ((-R : ℂ) + ((-T : ℝ) : ℂ) * I) ((c : ℂ) + (T : ℂ) * I) {0, -1}
          (Set.to_countable _)
          (fun s _ => by
            by_cases hs0 : s = 0
            · subst hs0; exact hg_cont_0.continuousWithinAt
            · by_cases hs1 : s = -1
              · subst hs1; exact hg_cont_m1.continuousWithinAt
              · exact (hg_ext_diff s hs0 hs1).continuousAt.continuousWithinAt)
          (fun s hs => hg_ext_diff s (fun h => hs.2 (Or.inl h)) (fun h => hs.2 (Or.inr h)))
        simpa using hraw
      have hsplit_h : ∀ sgn : ℝ, |sgn| = 1 →
          ∫ x in (-R)..c, g_ext ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I) =
            (∫ x in (-R)..c, f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)) -
            (y : ℂ) * (∫ x in (-R)..c, ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I - 0)⁻¹) +
            (∫ x in (-R)..c, ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I - (-1 : ℂ))⁻¹) := by
        intro sgn hsgn
        have hne_im : sgn * T ≠ 0 := mul_ne_zero (fun h => by rw [h, abs_zero] at hsgn; norm_num at hsgn) hT_pos.ne'
        have hne0 : ∀ x : ℝ, (x : ℂ) + ((sgn * T : ℝ) : ℂ) * I ≠ 0 := fun x h =>
          hne_im (by simpa using congrArg Complex.im h)
        have hnem1 : ∀ x : ℝ, (x : ℂ) + ((sgn * T : ℝ) : ℂ) * I ≠ -1 := fun x h =>
          hne_im (by simpa using congrArg Complex.im h)
        have heq_fn : ∫ x in (-R)..c, g_ext ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I) =
            ∫ x in (-R)..c, (f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I) -
              (y : ℂ) * ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I - 0)⁻¹ +
              ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I - (-1 : ℂ))⁻¹) :=
          intervalIntegral.integral_congr fun x _ => by
            dsimp [g_ext, g]
            rw [ite_eq_right (hne0 x), ite_eq_right (hnem1 x)]
            simp [sub_neg_eq_add, div_eq_mul_inv]
        have hc_f : Continuous (fun x : ℝ => f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)) :=
          Continuous.div (Continuous.cpow continuous_const (by fun_prop) (fun _ => Or.inl (by simp; linarith)))
            (by fun_prop) (fun x => mul_ne_zero (hne0 x) (fun h => hnem1 x (eq_neg_of_add_eq_zero_left h)))
        have hc_0 : Continuous (fun x : ℝ => ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I - 0)⁻¹) :=
          Continuous.inv₀ (by fun_prop) fun x => by simpa using hne0 x
        have hc_1 : Continuous (fun x : ℝ => ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I - (-1 : ℂ))⁻¹) :=
          Continuous.inv₀ (by fun_prop) fun x h => hnem1 x (sub_eq_zero.mp h)
        have hi_f : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)) volume (-R) c :=
          hc_f.intervalIntegrable (-R) c
        have hi_0 : IntervalIntegrable (fun x : ℝ => (y : ℂ) * ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I - 0)⁻¹) volume (-R) c :=
          ((continuous_const (y := (y : ℂ))).mul hc_0).intervalIntegrable (-R) c
        have hi_1 : IntervalIntegrable (fun x : ℝ => ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I - (-1 : ℂ))⁻¹) volume (-R) c :=
          hc_1.intervalIntegrable (-R) c
        calc ∫ x in (-R)..c, g_ext ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)
            = ∫ x in (-R)..c, (f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I) -
                (y : ℂ) * ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I - 0)⁻¹) +
                ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I - (-1 : ℂ))⁻¹ := heq_fn
          _ = (∫ x in (-R)..c, f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I) -
                (y : ℂ) * ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I - 0)⁻¹) +
                ∫ x in (-R)..c, ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I - (-1 : ℂ))⁻¹ :=
                intervalIntegral.integral_add (hi_f.sub hi_0) hi_1
          _ = ((∫ x in (-R)..c, f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)) -
                (∫ x in (-R)..c, (y : ℂ) * ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I - 0)⁻¹)) +
                ∫ x in (-R)..c, ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I - (-1 : ℂ))⁻¹ := by
                rw [intervalIntegral.integral_sub hi_f hi_0]
          _ = _ := by rw [intervalIntegral.integral_const_mul]
      have hsplit_v : ∀ a : ℝ, a ≠ 0 → a ≠ -1 →
          I • (∫ t in (-T)..T, g_ext ((a : ℂ) + (t : ℂ) * I)) =
            (∫ t in (-T)..T, f ((a : ℂ) + (t : ℂ) * I) * I) -
            (y : ℂ) * (∫ t in (-T)..T, ((a : ℂ) + (t : ℂ) * I - 0)⁻¹ * I) +
            (∫ t in (-T)..T, ((a : ℂ) + (t : ℂ) * I - (-1 : ℂ))⁻¹ * I) := by
        intro a ha0 ham1
        have hne0 : ∀ t : ℝ, (a : ℂ) + (t : ℂ) * I ≠ 0 := fun t h => ha0 (by simpa using congrArg Complex.re h)
        have hnem1 : ∀ t : ℝ, (a : ℂ) + (t : ℂ) * I ≠ -1 := fun t h => ham1 (by simpa using congrArg Complex.re h)
        rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
        have heq_fn : ∫ t in (-T)..T, I * g_ext ((a : ℂ) + (t : ℂ) * I) =
            ∫ t in (-T)..T, (f ((a : ℂ) + (t : ℂ) * I) * I -
              (y : ℂ) * (((a : ℂ) + (t : ℂ) * I - 0)⁻¹ * I) +
              ((a : ℂ) + (t : ℂ) * I - (-1 : ℂ))⁻¹ * I) :=
          intervalIntegral.integral_congr fun t _ => by
            simp [g_ext, g, hne0 t, hnem1 t, sub_neg_eq_add, div_eq_mul_inv]; ring
        have hc_f : Continuous (fun t : ℝ => f ((a : ℂ) + (t : ℂ) * I) * I) :=
          Continuous.mul (Continuous.div (Continuous.cpow continuous_const (by fun_prop) (fun _ => Or.inl (by simp; linarith)))
            (by fun_prop) (fun t => mul_ne_zero (hne0 t) (fun h => hnem1 t (eq_neg_of_add_eq_zero_left h)))) continuous_const
        have hc_0 : Continuous (fun t : ℝ => ((a : ℂ) + (t : ℂ) * I - 0)⁻¹ * I) :=
          Continuous.mul (Continuous.inv₀ (by fun_prop) fun t => by simpa using hne0 t) continuous_const
        have hc_1 : Continuous (fun t : ℝ => ((a : ℂ) + (t : ℂ) * I - (-1 : ℂ))⁻¹ * I) :=
          Continuous.mul (Continuous.inv₀ (by fun_prop) fun t h => hnem1 t (sub_eq_zero.mp h)) continuous_const
        have hi_f : IntervalIntegrable (fun t : ℝ => f ((a : ℂ) + (t : ℂ) * I) * I) volume (-T) T :=
          hc_f.intervalIntegrable (-T) T
        have hi_0 : IntervalIntegrable (fun t : ℝ => (y : ℂ) * (((a : ℂ) + (t : ℂ) * I - 0)⁻¹ * I)) volume (-T) T :=
          ((continuous_const (y := (y : ℂ))).mul hc_0).intervalIntegrable (-T) T
        have hi_1 : IntervalIntegrable (fun t : ℝ => ((a : ℂ) + (t : ℂ) * I - (-1 : ℂ))⁻¹ * I) volume (-T) T :=
          hc_1.intervalIntegrable (-T) T
        calc ∫ t in (-T)..T, I * g_ext ((a : ℂ) + (t : ℂ) * I)
            = ∫ t in (-T)..T, (f ((a : ℂ) + (t : ℂ) * I) * I -
                (y : ℂ) * (((a : ℂ) + (t : ℂ) * I - 0)⁻¹ * I)) +
                ((a : ℂ) + (t : ℂ) * I - (-1 : ℂ))⁻¹ * I := heq_fn
          _ = (∫ t in (-T)..T, f ((a : ℂ) + (t : ℂ) * I) * I -
                (y : ℂ) * (((a : ℂ) + (t : ℂ) * I - 0)⁻¹ * I)) +
                ∫ t in (-T)..T, ((a : ℂ) + (t : ℂ) * I - (-1 : ℂ))⁻¹ * I :=
                intervalIntegral.integral_add (hi_f.sub hi_0) hi_1
          _ = ((∫ t in (-T)..T, f ((a : ℂ) + (t : ℂ) * I) * I) -
                (∫ t in (-T)..T, (y : ℂ) * (((a : ℂ) + (t : ℂ) * I - 0)⁻¹ * I))) +
                ∫ t in (-T)..T, ((a : ℂ) + (t : ℂ) * I - (-1 : ℂ))⁻¹ * I := by
                rw [intervalIntegral.integral_sub hi_f hi_0]
          _ = _ := by rw [intervalIntegral.integral_const_mul]
      have hhb := hsplit_h (-1) (by norm_num)
      have hht := hsplit_h 1 (by norm_num)
      simp only [one_mul, Complex.ofReal_neg, neg_mul] at hhb hht
      have hhb' : ∫ x in (-R)..c, g_ext ((x : ℂ) + ((-T : ℝ) : ℂ) * I) =
          (∫ x in (-R)..c, f ((x : ℂ) + -(T : ℂ) * I)) -
          (y : ℂ) * (∫ x in (-R)..c, ((x : ℂ) + -(T : ℂ) * I - 0)⁻¹) +
          (∫ x in (-R)..c, ((x : ℂ) + -(T : ℂ) * I - (-1 : ℂ))⁻¹) := by
        simpa only [Complex.ofReal_neg, neg_mul] using hhb
      have hcg' := hcg
      have hnegR := hsplit_v (-R) (by linarith) (by linarith)
      rw [Complex.ofReal_neg] at hnegR
      rw [hhb', hht, hsplit_v c (by linarith) (by linarith), hnegR] at hcg'
      have hp0 := rect_integral_inv_sub (a := -R) (b := c) (r := 0) (T := T) (by linarith) (by linarith) hT_pos
      have hp1 := rect_integral_inv_sub (a := -R) (b := c) (r := -1) (T := T) (by linarith) (by linarith) hT_pos
      simp only [Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_one] at hp0 hp1
      have hsub_f : (∫ x in (-R)..c, f ((x : ℂ) - (T : ℂ) * I)) =
          ∫ x in (-R)..c, f ((x : ℂ) + -(T : ℂ) * I) :=
        intervalIntegral.integral_congr fun x _ => by ring_nf
      have hsub_0 : (∫ x in (-R)..c, ((x : ℂ) + -(T : ℂ) * I - 0)⁻¹) =
          ∫ x in (-R)..c, ((x : ℂ) - (T : ℂ) * I - 0)⁻¹ :=
        intervalIntegral.integral_congr fun x _ => by ring_nf
      have hsub_1 : (∫ x in (-R)..c, ((x : ℂ) + -(T : ℂ) * I - (-1 : ℂ))⁻¹) =
          ∫ x in (-R)..c, ((x : ℂ) - (T : ℂ) * I - (-1 : ℂ))⁻¹ :=
        intervalIntegral.integral_congr fun x _ => by ring_nf
      rw [hsub_0, hsub_1] at hcg'
      rw [hsub_f]
      push_cast at hp0 hp1 hcg' ⊢
      linear_combination hcg' + (y : ℂ) * hp0 - hp1
    have hbd_R : ∀ R : ℝ, max 2 (T + 1) < R →
        ‖(∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I) * I) - 2 * π * I * ((y - 1 : ℝ) : ℂ)‖ ≤
          10 * y ^ (c + 1) / T + 2 * T / (R - 1) ^ 2 := by
      intro R hR
      have hR2 : 2 < R := lt_of_le_of_lt (le_max_left _ _) hR
      have hTR : T + 1 < R := lt_of_le_of_lt (le_max_right _ _) hR
      rw [hshift R hR2]
      have hhoriz : ∀ sgn : ℝ, |sgn| = 1 →
          ‖∫ x in (-R)..c, f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤ 5 * y ^ (c + 1) / T := by
        intro sgn hsgn
        have hne_im : sgn * T ≠ 0 := mul_ne_zero (fun h => by rw [h, abs_zero] at hsgn; norm_num at hsgn) hT_pos.ne'
        have hcont : Continuous (fun x : ℝ => ‖f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖) :=
          Continuous.norm (Continuous.div (Continuous.cpow continuous_const (by fun_prop) (fun _ => Or.inl (by simp; linarith)))
            (by fun_prop) (fun x => mul_ne_zero (fun h => hne_im (by simpa using congrArg Complex.im h))
              (fun h => hne_im (by simpa using congrArg Complex.im (eq_neg_of_add_eq_zero_left h)))))
        have hsplit : ∫ x in (-R)..c, ‖f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ =
            (∫ x in (-R)..(-1 : ℝ), ‖f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖) +
            (∫ x in (-1 : ℝ)..c, ‖f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖) := by
          symm; exact intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
        -- Tail [-R, -1]: y^(x+1) ≤ 1 and |s(s+1)| ≥ (x+1)^2 + T^2
        have htail : ∫ x in (-R)..(-1 : ℝ), ‖f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤ 2 / T := by
          calc ∫ x in (-R)..(-1 : ℝ), ‖f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖
              ≤ ∫ x in (-R)..(-1 : ℝ), (1 : ℝ) / ((x + 1) ^ 2 + T ^ 2) := by
                refine intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable _ _)
                  ((continuous_const.div (by fun_prop) fun x => by positivity).intervalIntegrable _ _) fun x hx => ?_
                rw [norm_perron_integrand hy, show ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I).re = x by simp]
                have hy_le : y ^ (x + 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy1.le (by linarith [hx.2])
                have hsgn2 : sgn ^ 2 = 1 := by rw [← sq_abs, hsgn, one_pow]
                have h1 : (x + 1) ^ 2 + T ^ 2 ≤ ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * I‖ ^ 2 := by
                  rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith [hsgn2, hx.2]
                have h2 : (x + 1) ^ 2 + T ^ 2 ≤ ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * I + 1‖ ^ 2 := by
                  rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith [hsgn2]
                have hden : (x + 1) ^ 2 + T ^ 2 ≤
                    ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * I‖ * ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * I + 1‖ := by
                  have hs1 : Real.sqrt ((x + 1) ^ 2 + T ^ 2) ≤ ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * I‖ :=
                    Real.sqrt_le_iff.mpr ⟨norm_nonneg _, h1⟩
                  have hs2 : Real.sqrt ((x + 1) ^ 2 + T ^ 2) ≤ ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * I + 1‖ :=
                    Real.sqrt_le_iff.mpr ⟨norm_nonneg _, h2⟩
                  have hmul := mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (norm_nonneg _)
                  rwa [Real.mul_self_sqrt (by positivity : 0 ≤ (x + 1) ^ 2 + T ^ 2)] at hmul
                exact div_le_div₀ (by positivity) hy_le (by positivity) hden
            _ = ∫ u in (0 : ℝ)..(R - 1), (1 : ℝ) / (u ^ 2 + T ^ 2) := by
                have := intervalIntegral.integral_comp_sub_right (fun u : ℝ => (1 : ℝ) / (u ^ 2 + T ^ 2)) (-1) (a := -R) (b := -1)
                have hneg := intervalIntegral.integral_comp_neg (fun u : ℝ => (1 : ℝ) / (u ^ 2 + T ^ 2)) (a := 0) (b := R - 1)
                simp only [neg_sq, neg_zero, sub_neg_eq_add] at this hneg
                calc ∫ x in (-R)..(-1 : ℝ), (1 : ℝ) / ((x + 1) ^ 2 + T ^ 2)
                    = ∫ u in (-(R - 1))..(0 : ℝ), (1 : ℝ) / (u ^ 2 + T ^ 2) := by
                        convert this using 2 <;> ring
                  _ = ∫ u in (0 : ℝ)..(R - 1), (1 : ℝ) / (u ^ 2 + T ^ 2) := by
                        simpa using hneg.symm
            _ ≤ 2 / T := by
                have hT_lt : T ≤ R - 1 := by linarith [hTR]
                have hsp : ∫ u in (0 : ℝ)..(R - 1), (1 : ℝ) / (u ^ 2 + T ^ 2) =
                    (∫ u in (0 : ℝ)..T, (1 : ℝ) / (u ^ 2 + T ^ 2)) +
                    (∫ u in T..(R - 1), (1 : ℝ) / (u ^ 2 + T ^ 2)) := by
                  symm; exact intervalIntegral.integral_add_adjacent_intervals
                    ((continuous_const.div (by fun_prop) fun u => by positivity).intervalIntegrable _ _)
                    ((continuous_const.div (by fun_prop) fun u => by positivity).intervalIntegrable _ _)
                rw [hsp]
                have hp1 : ∫ u in (0 : ℝ)..T, (1 : ℝ) / (u ^ 2 + T ^ 2) ≤ 1 / T := by
                  calc ∫ u in (0 : ℝ)..T, (1 : ℝ) / (u ^ 2 + T ^ 2)
                      ≤ ∫ _u in (0 : ℝ)..T, (1 : ℝ) / T ^ 2 :=
                        intervalIntegral.integral_mono_on hT_pos.le
                          ((continuous_const.div (by fun_prop) fun u => by positivity).intervalIntegrable _ _)
                          intervalIntegrable_const fun u _ =>
                            one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg u])
                    _ = 1 / T := by simp; field_simp
                have hp2 : ∫ u in T..(R - 1), (1 : ℝ) / (u ^ 2 + T ^ 2) ≤ 1 / T := by
                  calc ∫ u in T..(R - 1), (1 : ℝ) / (u ^ 2 + T ^ 2)
                      ≤ ∫ u in T..(R - 1), u ^ (-2 : ℝ) :=
                        intervalIntegral.integral_mono_on hT_lt
                          ((continuous_const.div (by fun_prop) fun u => by positivity).intervalIntegrable _ _)
                          (ContinuousOn.intervalIntegrable fun u hu => by
                            rw [Set.uIcc_of_le hT_lt] at hu
                            exact (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith [hu.1]))).continuousWithinAt)
                          fun u hu => by
                            have hu_pos : 0 < u := by linarith [hu.1]
                            rw [Real.rpow_neg hu_pos.le, Real.rpow_two, ← one_div]
                            exact one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg T])
                    _ = T⁻¹ - (R - 1)⁻¹ := by
                        rw [integral_rpow (Or.inr ⟨by norm_num, fun h0 => by
                          rw [Set.uIcc_of_le hT_lt] at h0; linarith [h0.1]⟩)]
                        simp [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]; ring
                    _ ≤ 1 / T := by rw [one_div]; linarith [inv_nonneg.mpr (by linarith : 0 ≤ R - 1)]
                calc (∫ u in (0 : ℝ)..T, (1 : ℝ) / (u ^ 2 + T ^ 2)) +
                        (∫ u in T..(R - 1), (1 : ℝ) / (u ^ 2 + T ^ 2))
                    ≤ 1 / T + 1 / T := add_le_add hp1 hp2
                  _ = 2 / T := by ring
        -- Middle [-1, c]: y^(x+1) ≤ y^(c+1), |s(s+1)| ≥ T^2, length c + 1 ≤ 3
        have hmid : ∫ x in (-1 : ℝ)..c, ‖f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤ 3 * y ^ (c + 1) / T := by
          calc ∫ x in (-1 : ℝ)..c, ‖f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖
              ≤ ∫ _x in (-1 : ℝ)..c, y ^ (c + 1) / T ^ 2 := by
                refine intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable _ _)
                  intervalIntegrable_const fun x hx => ?_
                rw [norm_perron_integrand hy, show ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I).re = x by simp]
                have hy_le : y ^ (x + 1) ≤ y ^ (c + 1) :=
                  Real.rpow_le_rpow_of_exponent_le hy1.le (by linarith [hx.2])
                have h1 : T ≤ ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * I‖ := by
                  have := abs_im_le_norm ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)
                  simpa [abs_mul, hsgn, abs_of_pos hT_pos] using this
                have h2 : T ≤ ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * I + 1‖ := by
                  have := abs_im_le_norm ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I + 1)
                  simpa [abs_mul, hsgn, abs_of_pos hT_pos] using this
                exact div_le_div₀ (by positivity) hy_le (by positivity) (by nlinarith)
            _ = (c + 1) * y ^ (c + 1) / T ^ 2 := by simp
            _ ≤ 3 * y ^ (c + 1) / T := by
                have hc3 : c + 1 ≤ 3 := by linarith
                have hTsq : T ≤ T ^ 2 := by nlinarith
                exact div_le_div₀ (by positivity) (by nlinarith [Real.rpow_nonneg hy.le (c + 1)]) hT_pos hTsq
        have h1_le_y : 1 ≤ y ^ (c + 1) := Real.one_le_rpow hy1.le (by linarith)
        have h2_le : 2 / T ≤ 2 * y ^ (c + 1) / T := by
          refine div_le_div_of_nonneg_right ?_ hT_pos.le; linarith
        exact (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans (by
          rw [hsplit]
          have : 2 * y ^ (c + 1) / T + 3 * y ^ (c + 1) / T = 5 * y ^ (c + 1) / T := by ring
          linarith)
      have hvert : ‖∫ t in (-T)..T, f ((-R : ℂ) + (t : ℂ) * I) * I‖ ≤ 2 * T / (R - 1) ^ 2 := by
        calc ‖∫ t in (-T)..T, f ((-R : ℂ) + (t : ℂ) * I) * I‖
            ≤ ∫ t in (-T)..T, ‖f ((-R : ℂ) + (t : ℂ) * I) * I‖ :=
              intervalIntegral.norm_integral_le_integral_norm (by linarith)
          _ ≤ ∫ _t in (-T)..T, (1 : ℝ) / (R - 1) ^ 2 := by
              refine intervalIntegral.integral_mono_on (by linarith) ?_ intervalIntegrable_const fun t _ => ?_
              · refine Continuous.intervalIntegrable ?_ _ _
                refine Continuous.norm (Continuous.mul ?_ continuous_const)
                exact Continuous.div (Continuous.cpow continuous_const (by fun_prop) (fun _ => Or.inl (by simp; linarith)))
                  (by fun_prop) (fun t => mul_ne_zero (fun h => by have := congrArg Complex.re h; simp at this; linarith)
                    (fun h => by have := congrArg Complex.re h; simp at this; linarith))
              · rw [norm_mul, norm_I, mul_one, norm_perron_integrand hy]
                simp only [add_re, neg_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
                have hy_le : y ^ (-R + 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy1.le (by linarith)
                have h1 : R - 1 ≤ ‖(-R : ℂ) + (t : ℂ) * I‖ := by
                  have := abs_re_le_norm ((-R : ℂ) + (t : ℂ) * I)
                  simp only [add_re, neg_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
                    abs_neg, abs_of_pos (by linarith : 0 < R)] at this; linarith
                have h2 : R - 1 ≤ ‖(-R : ℂ) + (t : ℂ) * I + 1‖ := by
                  have := abs_re_le_norm ((-R : ℂ) + (t : ℂ) * I + 1)
                  simp only [add_re, neg_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
                    one_re, abs_of_neg (by linarith : -R + 1 < 0)] at this; linarith
                have hR1 : 0 < R - 1 := by linarith
                exact div_le_div₀ (by positivity) hy_le (sq_pos_of_pos hR1) (by nlinarith)
          _ = 2 * T / (R - 1) ^ 2 := by simp; ring
      have hb1 := hhoriz (-1) (by norm_num)
      have hb2 := hhoriz 1 (by norm_num)
      simp only [one_mul, Complex.ofReal_neg, neg_mul] at hb1 hb2
      have hb1' : ‖∫ x in (-R)..c, f ((x : ℂ) - (T : ℂ) * I)‖ ≤ 5 * y ^ (c + 1) / T := by
        simpa [sub_eq_add_neg] using hb1
      have htri : ‖(∫ x in (-R)..c, f ((x : ℂ) + (T : ℂ) * I)) - (∫ x in (-R)..c, f ((x : ℂ) - (T : ℂ) * I)) +
          (∫ t in (-T)..T, f ((-R : ℂ) + (t : ℂ) * I) * I)‖ ≤
          ‖∫ x in (-R)..c, f ((x : ℂ) + (T : ℂ) * I)‖ +
          ‖∫ x in (-R)..c, f ((x : ℂ) - (T : ℂ) * I)‖ +
          ‖∫ t in (-T)..T, f ((-R : ℂ) + (t : ℂ) * I) * I‖ := by
        have h1 := norm_add_le
          ((∫ x in (-R)..c, f ((x : ℂ) + (T : ℂ) * I)) - (∫ x in (-R)..c, f ((x : ℂ) - (T : ℂ) * I)))
          (∫ t in (-T)..T, f ((-R : ℂ) + (t : ℂ) * I) * I)
        have h2 := norm_sub_le
          (∫ x in (-R)..c, f ((x : ℂ) + (T : ℂ) * I))
          (∫ x in (-R)..c, f ((x : ℂ) - (T : ℂ) * I))
        linarith
      have h10 : 5 * y ^ (c + 1) / T + 5 * y ^ (c + 1) / T = 10 * y ^ (c + 1) / T := by ring
      linarith
    have ht0 : Tendsto (fun R : ℝ => 10 * y ^ (c + 1) / T + 2 * T / (R - 1) ^ 2)
        atTop (𝓝 (10 * y ^ (c + 1) / T)) := by
      have h1 : Tendsto (fun R : ℝ => 2 * T / (R - 1) ^ 2) atTop (𝓝 0) :=
        (tendsto_const_nhds (x := 2 * T)).div_atTop
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_id.atTop_add tendsto_const_nhds))
      simpa using tendsto_const_nhds.add h1
    have hlim : ‖(∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I) * I) - 2 * π * I * ((y - 1 : ℝ) : ℂ)‖ ≤
        10 * y ^ (c + 1) / T :=
      ge_of_tendsto ht0 (by
        filter_upwards [Filter.eventually_gt_atTop (max 2 (T + 1))] with R hR
        exact hbd_R R hR)
    have h2pi_ne : (2 * π * I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hfactor : (1 / (2 * π * I)) * (∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I) * I) - ((y - 1 : ℝ) : ℂ) =
        (1 / (2 * π * I)) * ((∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I) * I) - 2 * π * I * ((y - 1 : ℝ) : ℂ)) := by
      rw [mul_sub, show (1 / (2 * π * I)) * (2 * π * I * ((y - 1 : ℝ) : ℂ)) = ((y - 1 : ℝ) : ℂ) by field_simp]
    rw [hfactor, norm_mul, hnorm_pref]
    have hpi : (2 : ℝ) ≤ π := Real.two_le_pi
    have hstep : 1 / (2 * π) * (10 * y ^ (c + 1) / T) ≤ 3 * y ^ (c + 1) / T := by
      rw [show 1 / (2 * π) * (10 * y ^ (c + 1) / T) = (5 / π) * (y ^ (c + 1) / T) by ring,
          show 3 * y ^ (c + 1) / T = 3 * (y ^ (c + 1) / T) by ring]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ Real.pi_pos).mpr (by linarith)) (by positivity)
    exact (mul_le_mul_of_nonneg_left hlim (by positivity)).trans hstep

/-! ## Explicit `ψ₁(x)`, `ψ(x)`, and `π ⌊x⌋₊ ≥ x / log x` for `x ≥ exp (10 ^ 16 + 1)` -/

/-- The first Chebyshev integral weight `ψ₁(x) = ∑_{1 ≤ n ≤ ⌊x⌋} Λ(n) * (x - n)`. -/
noncomputable def psi1 (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * (x - n)

lemma psi1_eq_tsum_max {x : ℝ} (hx : 0 ≤ x) :
    psi1 x = ∑' n : ℕ, if n = 0 then 0 else ArithmeticFunction.vonMangoldt n * (n : ℝ) * max (x / n - 1) 0 := by
  have hvanish : ∀ n : ℕ, n ∉ Finset.Icc 1 ⌊x⌋₊ →
      (if n = 0 then (0 : ℝ) else ArithmeticFunction.vonMangoldt n * (n : ℝ) * max (x / n - 1) 0) = 0 := by
    intro n hn
    by_cases hn0 : n = 0
    · simp [hn0]
    · simp only [hn0, ↓reduceIte]
      have hgt : ⌊x⌋₊ < n := by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hn
        omega
      have hlt : x < (n : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one x) (by exact_mod_cast hgt)
      have hle : x / n - 1 ≤ 0 := by
        have : x / n ≤ 1 := (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))).mpr hlt.le
        linarith
      rw [max_eq_right hle, mul_zero]
  rw [tsum_eq_sum hvanish]
  unfold psi1
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn0 : n ≠ 0 := by omega
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hle : (n : ℝ) ≤ x := (by exact_mod_cast (Finset.mem_Icc.mp hn).2 : (n : ℝ) ≤ ⌊x⌋₊).trans (Nat.floor_le hx)
  simp only [hn0, ↓reduceIte]
  rw [max_eq_left (by rw [sub_nonneg, one_le_div hnpos]; exact hle)]
  field_simp

/-- Explicit uniform bound on `‖-logDeriv riemannZeta s‖` for ALL `t : ℝ` and
`1 - zetaC0 / (2 * log (T + 4)) ≤ s.re ≤ 2`, `|s.im| ≤ T`, `T ≥ 1`. -/
lemma norm_logDeriv_zeta_uniform {T : ℝ} (_hT : 1 ≤ T) {s : ℂ}
    (hlo : 1 - zetaC0 / (2 * Real.log (T + 4)) ≤ s.re) (hhi : s.re ≤ 2) (him : |s.im| ≤ T)
    (hs1_ge : zetaC0 / (2 * Real.log (T + 4)) ≤ ‖s - 1‖) :
    ‖logDeriv riemannZeta s‖ ≤ 2 * 10 ^ 7 * (Real.log (T + 4)) ^ 2 := by
  set LT := Real.log (T + 4)
  set Ls := Real.log (|s.im| + 4)
  have hLs_le_LT : Ls ≤ LT := Real.log_le_log (by linarith [abs_nonneg s.im]) (by linarith)
  have hLs_ge : (1.38 : ℝ) < Ls := by
    have h1 : Real.log 4 ≤ Ls := Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h1
    push_cast at h1; linarith [Real.log_two_gt_d9]
  have hLs_pos : 0 < Ls := by linarith
  have hLT_pos : 0 < LT := by linarith
  by_cases ht : (1 : ℝ) / 4 ≤ |s.im|
  · have hlo' : 1 - zetaC0 / (2 * Ls) ≤ s.re := by
      have hdiv : zetaC0 / (2 * LT) ≤ zetaC0 / (2 * Ls) :=
        div_le_div_of_nonneg_left (by dsimp [zetaC0]; norm_num) (by positivity) (by linarith)
      linarith
    have hb := norm_logDeriv_riemannZeta_le ht hlo' hhi
    exact hb.trans (by nlinarith)
  · push Not at ht
    by_cases hs_near : ‖s - 1‖ ≤ 0.25
    · have h1 : s ≠ 1 := fun h => by
        subst h; simp only [sub_self, norm_zero] at hs1_ge
        have hpos : 0 < zetaC0 / (2 * LT) := by dsimp [zetaC0]; positivity
        linarith
      have hld := logDeriv_riemannZeta₁_eq h1 (riemannZeta_ne_zero_near_one (by linarith))
      have hsub : logDeriv riemannZeta s = logDeriv riemannZeta₁ s - 1 / (s - 1) := by
        rw [hld]; ring
      rw [hsub]
      have h1_bd := norm_logDeriv_riemannZeta₁_le_near_one hs_near
      have h2_bd : ‖1 / (s - 1)‖ ≤ 2 * LT / zetaC0 := by
        rw [norm_div, norm_one]
        exact (div_le_div_of_nonneg_left zero_le_one (by dsimp [zetaC0]; positivity) hs1_ge).trans_eq (by rw [one_div_div])
      have htri := norm_sub_le (logDeriv riemannZeta₁ s) (1 / (s - 1))
      have hcoeff : 2 / zetaC0 = 240000 := by dsimp [zetaC0]; norm_num
      have h2_bd' : ‖1 / (s - 1)‖ ≤ 240000 * LT := by
        have heq : 2 * LT / zetaC0 = (2 / zetaC0) * LT := by ring
        rw [heq, hcoeff] at h2_bd; exact h2_bd
      nlinarith
    · -- s is in {1 - zetaC0 / (2 * LT) ≤ s.re ≤ 2, |s.im| < 1/4, ‖s - 1‖ > 0.25}:
      -- apply the same partial fraction bound as norm_logDeriv_riemannZeta_le using ‖s - 1‖ > 0.25.
      set t := s.im
      have hs_ball : ‖s - (2 + (t : ℂ) * I)‖ ≤ 1.02 := by
        have hgap_le : zetaC0 / (2 * LT) ≤ 0.01 := by
          dsimp [zetaC0]; rw [div_le_iff₀ (by positivity)]; linarith
        rw [show s - (2 + (t : ℂ) * I) = ((s.re - 2 : ℝ) : ℂ) by apply Complex.ext <;> simp [t],
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
        linarith
      have hs1 : s ≠ 1 := fun h => by
        subst h; simp at hs_near; norm_num at hs_near
      have hzs : riemannZeta s ≠ 0 := riemannZeta_ne_zero_zeroFree hs1 (by
        have hdiv : zetaC0 / (2 * LT) ≤ zetaC0 / Ls :=
          div_le_div_of_nonneg_left (by dsimp [zetaC0]; norm_num) hLs_pos (by linarith)
        linarith)
      obtain ⟨hNZ, hpf⟩ := partial_fraction_logDeriv_zeta t
      have hpf' := hpf s hs_ball hs1 hzs
      set Z : Finset ℂ := zetaZerosFin t
      have hsum_bd : ‖∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) / (s - ρ)‖ ≤
          (144 / zetaC0) * Ls ^ 2 := by
        calc ‖∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) / (s - ρ)‖
            ≤ ∑ ρ ∈ Z, ‖(analyticOrderNatAt riemannZeta₁ ρ : ℂ) / (s - ρ)‖ := norm_sum_le _ _
          _ ≤ ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℝ) * (6 * Ls / zetaC0) := by
              refine Finset.sum_le_sum fun ρ hρ => ?_
              rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              have hρ_ball : ‖ρ - (2 + (t : ℂ) * I)‖ ≤ 1.2 := (mem_zetaZerosFin.mp hρ).1
              have hρ_z : riemannZeta ρ = 0 := (mem_zetaZerosFin.mp hρ).2
              have hρ_ne1 : ρ ≠ 1 := fun h => riemannZeta_one_ne_zero (h ▸ hρ_z)
              have hρ_im : |ρ.im - t| ≤ 1.2 := by
                have := abs_im_le_norm (ρ - (2 + (t : ℂ) * I)); simpa using this.trans hρ_ball
              have hlog_ρ : Real.log (|ρ.im| + 4) ≤ 1.5 * Ls := by
                have hle1 : |ρ.im| + 4 ≤ |t| + 5.2 := by
                  have := abs_add_le (ρ.im - t) t; rw [sub_add_cancel] at this; linarith
                have hle2 : |t| + 5.2 ≤ 2 * (|t| + 4) := by linarith [abs_nonneg t]
                calc Real.log (|ρ.im| + 4) ≤ Real.log (2 * (|t| + 4)) := Real.log_le_log (by positivity) (hle1.trans hle2)
                  _ = Real.log 2 + Ls := Real.log_mul (by norm_num) (by positivity)
                  _ ≤ 1.5 * Ls := by
                      have h1 : Real.log 4 ≤ Ls := Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
                      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h1; push_cast at h1; linarith
              have hρ_re : ρ.re < 1 - zetaC0 / Real.log (|ρ.im| + 4) := by
                by_contra hc; push Not at hc
                exact riemannZeta_ne_zero_zeroFree hρ_ne1 hc hρ_z
              have hlog_ρ_pos : 0 < Real.log (|ρ.im| + 4) :=
                lt_of_lt_of_le (Real.log_pos (by norm_num : (1 : ℝ) < 4))
                  (Real.log_le_log (by norm_num : (0 : ℝ) < 4) (by linarith [abs_nonneg ρ.im]))
              have hdiv_ge : zetaC0 / (1.5 * Ls) ≤ zetaC0 / Real.log (|ρ.im| + 4) :=
                div_le_div_of_nonneg_left (by dsimp [zetaC0]; norm_num) hlog_ρ_pos hlog_ρ
              have hlo' : 1 - zetaC0 / (2 * Ls) ≤ s.re := by
                have hdiv : zetaC0 / (2 * LT) ≤ zetaC0 / (2 * Ls) :=
                  div_le_div_of_nonneg_left (by dsimp [zetaC0]; norm_num) (by positivity) (by linarith)
                linarith
              have hre_gap : zetaC0 / (6 * Ls) ≤ s.re - ρ.re := by
                have heq : zetaC0 / (1.5 * Ls) - zetaC0 / (2 * Ls) = zetaC0 / (6 * Ls) := by ring
                linarith
              have hnorm_ge : zetaC0 / (6 * Ls) ≤ ‖s - ρ‖ :=
                hre_gap.trans ((le_abs_self _).trans (abs_re_le_norm (s - ρ)))
              exact (inv_anti₀ (by dsimp [zetaC0]; positivity) hnorm_ge).trans_eq (by rw [inv_div])
          _ = (∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℝ)) * (6 * Ls / zetaC0) := by
              rw [← Finset.sum_mul]
          _ ≤ (24 * Ls) * (6 * Ls / zetaC0) :=
              mul_le_mul_of_nonneg_right hNZ (by dsimp [zetaC0]; positivity)
          _ = (144 / zetaC0) * Ls ^ 2 := by ring
      have hpole : ‖1 / (s - 1)‖ ≤ 4 := by
        rw [norm_div, norm_one]
        have hs_gt : (1 : ℝ) / 4 ≤ ‖s - 1‖ := by linarith
        exact (div_le_div_of_nonneg_left zero_le_one (by norm_num) hs_gt).trans_eq (by norm_num)
      have htri : ‖logDeriv riemannZeta s‖ ≤
          ‖logDeriv riemannZeta s + 1 / (s - 1) - ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) / (s - ρ)‖ +
          ‖∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) / (s - ρ)‖ + ‖1 / (s - 1)‖ := by
        set a : ℂ := logDeriv riemannZeta s + 1 / (s - 1) - ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) / (s - ρ)
        set b : ℂ := ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) / (s - ρ)
        set c : ℂ := 1 / (s - 1)
        have heq : logDeriv riemannZeta s = (a + b) - c := by dsimp [a, b, c]; ring
        rw [heq]
        exact (norm_sub_le (a + b) c).trans (by linarith [norm_add_le a b])
      have hcoeff : 144 / zetaC0 = 17280000 := by dsimp [zetaC0]; norm_num
      have hbd_Ls : ‖logDeriv riemannZeta s‖ ≤ 2 * 10 ^ 7 * Ls ^ 2 := by nlinarith
      exact hbd_Ls.trans (by nlinarith)

/-- Key numerical threshold inequality: for `u ≥ 10 ^ 16`, `T = exp (√u)`,
`2 * 10 ^ 7 * (log (T + 4)) ^ 2 * exp (-zetaC0 * u / (2 * log (T + 4))) ≤ 1 / (2 * u ^ 5)`. -/
lemma pnt_exp_decay_vertical {u : ℝ} (hu : (10 : ℝ) ^ 16 ≤ u) :
    let T := Real.exp (Real.sqrt u)
    2 * 10 ^ 7 * (Real.log (T + 4)) ^ 2 *
      Real.exp (-zetaC0 * u / (2 * Real.log (T + 4))) ≤ 1 / (4 * u ^ 5) := by
  intro T
  have hsu : (10 : ℝ) ^ 8 ≤ Real.sqrt u := Real.le_sqrt_of_sq_le (by linarith)
  have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt (by linarith)
  have hT_ge : (10 : ℝ) ^ 8 ≤ T := by
    have := Real.add_one_le_exp (Real.sqrt u); linarith
  have hlogT : Real.log (T + 4) ≤ 1.1 * Real.sqrt u := by
    have h1 : T + 4 ≤ 2 * T := by linarith
    have h2 : Real.log (T + 4) ≤ Real.log 2 + Real.sqrt u := by
      calc Real.log (T + 4) ≤ Real.log (2 * T) := Real.log_le_log (by positivity) h1
        _ = Real.log 2 + Real.log T := Real.log_mul (by norm_num) (by positivity)
        _ = Real.log 2 + Real.sqrt u := by rw [Real.log_exp]
    linarith [Real.log_two_lt_d9]
  have hlogT_pos : 0 < Real.log (T + 4) := Real.log_pos (by linarith)
  have hexp_arg : -zetaC0 * u / (2 * Real.log (T + 4)) ≤ -(Real.sqrt u / 264000) := by
    have h1 : zetaC0 * u / (2 * Real.log (T + 4)) ≥ zetaC0 * u / (2.2 * Real.sqrt u) :=
      div_le_div_of_nonneg_left (by dsimp [zetaC0]; positivity) (by positivity) (by linarith)
    have h2 : zetaC0 * u / (2.2 * Real.sqrt u) = Real.sqrt u / 264000 := by
      dsimp [zetaC0]
      have hne : Real.sqrt u ≠ 0 := by linarith
      field_simp; nlinarith
    have h3 : -zetaC0 * u / (2 * Real.log (T + 4)) = -(zetaC0 * u / (2 * Real.log (T + 4))) := by ring
    linarith
  -- Need: 2e7 * (1.21 * u) * 4 * u^5 = 9.68e7 * u^6 ≤ exp(√u / 264000)
  -- Since exp(y) ≥ y^16 / 16!, for y = √u / 264000 ≥ 378, y^16 / 16! ≥ 378^16 / 2.1e13 ~ 1e28,
  -- while 9.68e7 * u^6 = 9.68e7 * (264000 * y)^12 = 9.68e7 * 264000^12 * y^12 -- use exponent 14:
  -- Wait: exp(y) ≥ (y/20)^20! At y = 378, (y/20)^20 ~ 19^20 ~ 10^25; compare with u = 264000^2 * y^2:
  -- At u = 1e16, y = 378.79, log(9.68e7 * u^6) = 18.39 + 6*36.84 = 239.4 < 378.79!
  -- To prove 9.68e7 * u^6 ≤ exp(√u / 264000) easily in Lean:
  -- Write u = s^2 (s = √u ≥ 10^8). Need 10^8 * s^12 ≤ exp(s / 264000).
  -- Take log: log(10^8) + 12 * log s ≤ s / 264000.
  -- Since log s ≤ s^(1/2) * 2 (actually log s = 8 * log(s^(1/8)) ≤ 8 * s^(1/8)),
  -- LHS ≤ 20 + 96 * s^(1/8). At s ≥ 10^8, s^(1/8) ≥ 10, so s^(7/8) ≥ 10^7,
  -- 96 / 10^7 = 9.6e-6 > 3.78e-6 = 1/264000! Almost! Use eps = 1/16:
  -- log s ≤ 16 * s^(1/16), at s = 10^8, s^(15/16) = 10^7.5 = 3.16e7, 192 / 3.16e7 = 6e-6?
  -- Wait: log(10^8) = 18.42! We can just prove log s ≤ 19 + log(s / 10^8) ≤ 19 + (s / 10^8)^(1/2) * 2!
  -- At s = 10^8: 19 + 12 * 19 + 24 * 1 = 271 < 378.79 = 10^8 / 264000!!
  -- And for s ≥ 10^8, derivative of (s / 264000 - 24 * √(s / 10^8)) is 1/264000 - 12e-4/√s ≥ 1/264000 - 1.2e-7 > 0!
  have hlog_lhs : Real.log (9.68 * 10 ^ 7 * u ^ 6) ≤ Real.sqrt u / 264000 := by
    have hlog10_hi : Real.log (10 : ℝ) < 2.31 := by
      rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith [log2_bounds.2, log5_bounds.2]
    have hlog_su : Real.log (Real.sqrt u) ≤ 8 * Real.log 10 + 2 * (Real.sqrt u / 10 ^ 8) ^ ((1 : ℝ) / 2) := by
      have hratio : 1 ≤ Real.sqrt u / 10 ^ 8 := (one_le_div (by positivity)).mpr hsu
      have h1 := Real.log_le_rpow_div (x := Real.sqrt u / 10 ^ 8) (ε := 1 / 2) (by linarith) (by norm_num)
      rw [Real.log_div (by linarith) (by positivity), show (10 : ℝ) ^ 8 = (10 : ℝ) ^ (8 : ℕ) by norm_num,
          Real.log_pow] at h1
      push_cast at h1; linarith
    have hlog_u : Real.log u = 2 * Real.log (Real.sqrt u) := by
      calc Real.log u = Real.log (Real.sqrt u * Real.sqrt u) := by rw [hsq]
        _ = Real.log (Real.sqrt u) + Real.log (Real.sqrt u) := Real.log_mul (by linarith) (by linarith)
        _ = 2 * Real.log (Real.sqrt u) := by ring
    have hlog_c : Real.log (9.68 * 10 ^ 7 : ℝ) ≤ 8 * Real.log 10 := by
      have : (9.68 * 10 ^ 7 : ℝ) ≤ 10 ^ 8 := by norm_num
      calc Real.log (9.68 * 10 ^ 7 : ℝ) ≤ Real.log (10 ^ 8 : ℝ) := Real.log_le_log (by norm_num) this
        _ = 8 * Real.log 10 := by rw [show (10 ^ 8 : ℝ) = (10 : ℝ) ^ (8 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hw_ge : 1 ≤ (Real.sqrt u / 10 ^ 8) ^ ((1 : ℝ) / 2) :=
      Real.one_le_rpow ((one_le_div (by positivity)).mpr hsu) (by norm_num)
    have hw_sq : ((Real.sqrt u / 10 ^ 8) ^ ((1 : ℝ) / 2)) ^ 2 = Real.sqrt u / 10 ^ 8 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    have hw_lin : (Real.sqrt u / 10 ^ 8) ^ ((1 : ℝ) / 2) ≤ Real.sqrt u / 10 ^ 8 := by nlinarith
    have h378 : (378 : ℝ) * (Real.sqrt u / 10 ^ 8) ≤ Real.sqrt u / 264000 := by
      have : (378 : ℝ) / 10 ^ 8 ≤ 1 / 264000 := by norm_num
      nlinarith
    nlinarith [sq_nonneg ((Real.sqrt u / 10 ^ 8) ^ ((1 : ℝ) / 2) - 1)]
  have hexp_ge : 9.68 * 10 ^ 7 * u ^ 6 ≤ Real.exp (Real.sqrt u / 264000) :=
    (Real.log_le_iff_le_exp (by positivity)).mp hlog_lhs
  have hlhs_le : 2 * 10 ^ 7 * (Real.log (T + 4)) ^ 2 ≤ 2.42 * 10 ^ 7 * u := by
    have : (Real.log (T + 4)) ^ 2 ≤ 1.21 * u := by nlinarith [sq_nonneg (1.1 * Real.sqrt u - Real.log (T + 4))]
    linarith
  calc 2 * 10 ^ 7 * (Real.log (T + 4)) ^ 2 * Real.exp (-zetaC0 * u / (2 * Real.log (T + 4)))
      ≤ (2.42 * 10 ^ 7 * u) * Real.exp (-(Real.sqrt u / 264000)) :=
        mul_le_mul hlhs_le (Real.exp_le_exp.mpr hexp_arg) (Real.exp_pos _).le (by positivity)
    _ = (2.42 * 10 ^ 7 * u) / Real.exp (Real.sqrt u / 264000) := by
        rw [Real.exp_neg, ← div_eq_mul_inv]
    _ ≤ (2.42 * 10 ^ 7 * u) / (9.68 * 10 ^ 7 * u ^ 6) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hexp_ge
    _ = 1 / (4 * u ^ 5) := by field_simp; ring

set_option maxHeartbeats 800000 in
/-- **Explicit `ψ₁(x)` approximation**: for all `x ≥ exp (10 ^ 16)`,
`|psi1 x - x ^ 2 / 2| ≤ x ^ 2 / (log x) ^ 5`. -/
theorem psi1_approx {x : ℝ} (hx : Real.exp (10 ^ 16) ≤ x) :
    |psi1 x - x ^ 2 / 2| ≤ x ^ 2 / (Real.log x) ^ 5 := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  set u := Real.log x
  have hu : (10 : ℝ) ^ 16 ≤ u := (Real.le_log_iff_exp_le hx_pos).mpr hx
  have hu_pos : 0 < u := by linarith
  set c : ℝ := 1 + 1 / u
  have hc1 : 1 < c := by dsimp [c]; linarith [div_pos zero_lt_one hu_pos]
  have hc2 : c ≤ 2 := by dsimp [c]; have : 1 / u ≤ 1 := (div_le_one hu_pos).mpr (by linarith); linarith
  set T : ℝ := Real.exp (Real.sqrt u)
  have hsu : (10 : ℝ) ^ 8 ≤ Real.sqrt u := Real.le_sqrt_of_sq_le (by linarith)
  have hT_ge : (10 : ℝ) ^ 8 ≤ T := by linarith [Real.add_one_le_exp (Real.sqrt u)]
  have hT_pos : 0 < T := by linarith
  -- Step 1: Smoothed Perron approximation of psi1 x by vertical line integral I_c
  let F : ℂ → ℂ := fun s => (-logDeriv riemannZeta s) * (x : ℂ) ^ (s + 1) / (s * (s + 1))
  let I_c : ℂ := (1 / (2 * π * I)) * ∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I) * I
  have hxc : x ^ (c + 1) = Real.exp 1 * x ^ 2 := by
    dsimp [c]
    rw [show 1 + 1 / u + 1 = 1 / u + 2 by ring, Real.rpow_add hx_pos, Real.rpow_two,
        Real.rpow_def_of_pos hx_pos, show Real.log x * (1 / u) = 1 by dsimp [u]; rw [mul_one_div, div_self hu_pos.ne']]
  have hperron : ‖I_c - (psi1 x : ℂ)‖ ≤ x ^ 2 / (4 * u ^ 5) := by
    -- Swap integral and tsum of Λ(n)/n^(c+it) by dominated convergence / Fubini
    have hL_abs : ∀ t : ℝ, (-logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I)) =
        ∑' n : ℕ, LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((c : ℂ) + (t : ℂ) * I) n := by
      intro t
      have hre : 1 < ((c : ℂ) + (t : ℂ) * I).re := by simpa using hc1
      rw [logDeriv_apply, ← neg_div, ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre]
      exact (ArithmeticFunction.LSeriesSummable_vonMangoldt hre).LSeriesHasSum.tsum_eq.symm
    have hterm_eq : ∀ (n : ℕ) (t : ℝ),
        LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((c : ℂ) + (t : ℂ) * I) n *
          (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) / (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)) * I =
        if n = 0 then 0 else
          ((ArithmeticFunction.vonMangoldt n * (n : ℝ) : ℝ) : ℂ) *
            ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
              (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)) * I := by
      intro n t
      by_cases hn : n = 0
      · simp [LSeries.term, hn]
      · have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        simp only [LSeries.term, hn, ↓reduceIte]
        set s : ℂ := (c : ℂ) + (t : ℂ) * I
        have hpow : (x : ℂ) ^ (s + 1) / (n : ℂ) ^ s = (n : ℂ) * ((x / n : ℝ) : ℂ) ^ (s + 1) := by
          have hdiv_cpow : ((x / n : ℝ) : ℂ) ^ (s + 1) = (x : ℂ) ^ (s + 1) / (n : ℂ) ^ (s + 1) := by
            rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hx_pos hnpos).ne'),
                Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne'),
                Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
                ← Complex.ofReal_log (div_pos hx_pos hnpos).le,
                ← Complex.ofReal_log hx_pos.le,
                show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl,
                ← Complex.ofReal_log hnpos.le,
                Real.log_div hx_pos.ne' hnpos.ne']
            push_cast; rw [← Complex.exp_sub]; congr 1; ring
          have hns1 : (n : ℂ) ^ (s + 1) = (n : ℂ) ^ s * (n : ℂ) := by
            rw [Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn), Complex.cpow_one]
          rw [hdiv_cpow, hns1]
          have hne : (n : ℂ) ^ s ≠ 0 := by
            rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn)]
            exact Complex.exp_ne_zero _
          have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
          field_simp
        simp only [Complex.ofReal_mul, Complex.ofReal_natCast]
        calc (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ s * (x : ℂ) ^ (s + 1) / (s * (s + 1)) * I
            = (ArithmeticFunction.vonMangoldt n : ℂ) * ((x : ℂ) ^ (s + 1) / (n : ℂ) ^ s) / (s * (s + 1)) * I := by ring
          _ = (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) * ((x / n : ℝ) : ℂ) ^ (s + 1) / (s * (s + 1)) * I := by
                rw [hpow]; ring
    have hbd_sum : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else
        ArithmeticFunction.vonMangoldt n * (n : ℝ) * (3 * (x / n : ℝ) ^ (c + 1) / T)) := by
      have hL := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (c : ℂ)) (by simpa using hc1)).norm
      refine (hL.mul_left (3 * x ^ (c + 1) / T)).congr fun n => ?_
      by_cases hn : n = 0
      · simp [LSeries.term, hn]
      · have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        simp only [LSeries.term, hn, ↓reduceIte, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := n)),
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.ofReal_re]
        rw [Real.div_rpow hx_pos.le hnpos.le, Real.rpow_add hnpos c 1, Real.rpow_one]
        have hnc0 : (n : ℝ) ^ c ≠ 0 := (Real.rpow_pos_of_pos hnpos c).ne'
        field_simp
    -- Bound the Perron sum error: ∑ Λ(n) * n * 3*(x/n)^(c+1)/T = 3 * x^(c+1)/T * (-ζ'/ζ(c)) ≤ 3*e*x^2*(u+260)/T
    have herr_sum : ∑' n : ℕ, (if n = 0 then (0 : ℝ) else
        ArithmeticFunction.vonMangoldt n * (n : ℝ) * (3 * (x / n : ℝ) ^ (c + 1) / T)) ≤
        x ^ 2 / (4 * u ^ 5) := by
      have hsum_eq : ∑' n : ℕ, (if n = 0 then (0 : ℝ) else
          ArithmeticFunction.vonMangoldt n * (n : ℝ) * (3 * (x / n : ℝ) ^ (c + 1) / T)) =
          3 * x ^ (c + 1) / T * (-logDeriv riemannZeta (c : ℂ)).re := by
        have hre : 1 < (c : ℂ).re := by simpa using hc1
        have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre
        have hhas := (Complex.reCLM.hasSum (ArithmeticFunction.LSeriesSummable_vonMangoldt hre).LSeriesHasSum)
        rw [logDeriv_apply, ← neg_div, ← hL,
            show (LSeries (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (c : ℂ)).re =
              Complex.reCLM (LSeries (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (c : ℂ)) from rfl,
            ← hhas.tsum_eq, ← tsum_mul_left]
        refine tsum_congr fun n => ?_
        by_cases hn : n = 0
        · simp [LSeries.term, hn]
        · have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          simp only [LSeries.term, hn, ↓reduceIte, Complex.reCLM_apply]
          rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl,
              ← Complex.ofReal_cpow hnpos.le c,
              ← Complex.ofReal_div, Complex.ofReal_re, Real.div_rpow hx_pos.le hnpos.le,
              Real.rpow_add hnpos, Real.rpow_one]
          have hnc0 : (n : ℝ) ^ c ≠ 0 := (Real.rpow_pos_of_pos hnpos c).ne'
          field_simp
      have hzeta_c : (-logDeriv riemannZeta (c : ℂ)).re ≤ u + 260 := by
        have hne : (c : ℂ) ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this; linarith
        have hld := logDeriv_riemannZeta₁_eq hne (riemannZeta_ne_zero_of_one_le_re (by simpa using hc1.le))
        have hsub : -logDeriv riemannZeta (c : ℂ) = 1 / ((c : ℂ) - 1) - logDeriv riemannZeta₁ (c : ℂ) := by
          rw [hld]; ring
        rw [hsub, sub_re, show (1 / ((c : ℂ) - 1)).re = 1 / (c - 1) by
          rw [show (c : ℂ) - 1 = ((c - 1 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_one,
              ← Complex.ofReal_div, Complex.ofReal_re],
          show 1 / (c - 1) = u by dsimp [c]; field_simp; ring]
        have h1 := norm_logDeriv_riemannZeta₁_le_near_one (s := (c : ℂ)) (by
          rw [show (c : ℂ) - 1 = ((c - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
              Real.norm_of_nonneg (by linarith)]
          dsimp [c]; rw [add_sub_cancel_left, div_le_iff₀ hu_pos]; linarith)
        linarith [neg_le_abs (logDeriv riemannZeta₁ (c : ℂ)).re, abs_re_le_norm (logDeriv riemannZeta₁ (c : ℂ))]
      rw [hsum_eq, hxc]
      have hT_big : 24 * (Real.exp 1) * u ^ 6 ≤ T := by
        have he_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        have hlog : Real.log (72 * u ^ 6) ≤ Real.sqrt u := by
          have hlog_su : Real.log (Real.sqrt u) ≤ 8 * Real.log 10 + 2 * (Real.sqrt u / 10 ^ 8) ^ ((1 : ℝ) / 2) := by
            have h1 := Real.log_le_rpow_div (x := Real.sqrt u / 10 ^ 8) (ε := 1 / 2) (by positivity) (by norm_num)
            rw [Real.log_div (by linarith) (by positivity), show (10 : ℝ) ^ 8 = (10 : ℝ) ^ (8 : ℕ) by norm_num,
                Real.log_pow] at h1
            push_cast at h1; linarith
          have hlog_u : Real.log u = 2 * Real.log (Real.sqrt u) := by
            have hsq := Real.mul_self_sqrt (by linarith : 0 ≤ u)
            calc Real.log u = Real.log (Real.sqrt u * Real.sqrt u) := by rw [hsq]
              _ = 2 * Real.log (Real.sqrt u) := by rw [Real.log_mul (by linarith) (by linarith)]; ring
          have hlog10 : Real.log (10 : ℝ) < 2.31 := by
            rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
            linarith [log2_bounds.2, log5_bounds.2]
          have hlog72 : Real.log (72 : ℝ) < 7 := by
            calc Real.log 72 ≤ Real.log (10 ^ 3 : ℝ) := Real.log_le_log (by norm_num) (by norm_num)
              _ = 3 * Real.log 10 := by rw [Real.log_pow]; norm_num
              _ < 7 := by linarith
          have hw_ge : 1 ≤ (Real.sqrt u / 10 ^ 8) ^ ((1 : ℝ) / 2) :=
            Real.one_le_rpow ((one_le_div (by positivity)).mpr hsu) (by norm_num)
          have hw_sq : ((Real.sqrt u / 10 ^ 8) ^ ((1 : ℝ) / 2)) ^ 2 = Real.sqrt u / 10 ^ 8 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          have hw_lin : (Real.sqrt u / 10 ^ 8) ^ ((1 : ℝ) / 2) ≤ Real.sqrt u / 10 ^ 8 := by nlinarith
          have h300 : (300 : ℝ) * (Real.sqrt u / 10 ^ 8) ≤ Real.sqrt u := by linarith
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
          push_cast; nlinarith [sq_nonneg ((Real.sqrt u / 10 ^ 8) ^ ((1 : ℝ) / 2) - 1)]
        have h72 := (Real.log_le_iff_le_exp (by positivity)).mp hlog
        have : 24 * Real.exp 1 * u ^ 6 ≤ 72 * u ^ 6 := by nlinarith [pow_nonneg hu_pos.le 6]
        linarith
      have hnum : 3 * (Real.exp 1 * x ^ 2) * (u + 260) ≤ 6 * Real.exp 1 * x ^ 2 * u := by
        have h1 : u + 260 ≤ 2 * u := by linarith
        calc 3 * (Real.exp 1 * x ^ 2) * (u + 260)
            ≤ 3 * (Real.exp 1 * x ^ 2) * (2 * u) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 6 * Real.exp 1 * x ^ 2 * u := by ring
      calc 3 * (Real.exp 1 * x ^ 2) / T * (-logDeriv riemannZeta (c : ℂ)).re
          ≤ 3 * (Real.exp 1 * x ^ 2) / T * (u + 260) :=
            mul_le_mul_of_nonneg_left hzeta_c (by positivity)
        _ = 3 * (Real.exp 1 * x ^ 2) * (u + 260) / T := by ring
        _ ≤ 6 * Real.exp 1 * x ^ 2 * u / T := div_le_div_of_nonneg_right hnum hT_pos.le
        _ ≤ 6 * Real.exp 1 * x ^ 2 * u / (24 * Real.exp 1 * u ^ 6) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hT_big
        _ = x ^ 2 / (4 * u ^ 5) := by field_simp; ring
    -- Swap integral and tsum via MeasureTheory.integral_tsum on Ioc (-T) T
    have hIc_eq : I_c = ∑' n : ℕ, if n = 0 then (0 : ℂ) else
        ((ArithmeticFunction.vonMangoldt n * (n : ℝ) : ℝ) : ℂ) *
          ((1 / (2 * π * I)) * ∫ t in (-T)..T,
            ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
              (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)) * I) := by
      let g_term : ℕ → ℝ → ℂ := fun n t =>
        if n = 0 then 0 else
          ((ArithmeticFunction.vonMangoldt n * (n : ℝ) : ℝ) : ℂ) *
            ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
              (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)) * I
      have hg_cont : ∀ n : ℕ, Continuous (g_term n) := fun n => by
        by_cases hn : n = 0
        · simp [g_term, hn]; exact continuous_const
        · have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          have hfn : g_term n = fun t : ℝ =>
              ((ArithmeticFunction.vonMangoldt n * (n : ℝ) : ℝ) : ℂ) *
                ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
                  (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)) * I := by
            funext t; simp [g_term, hn]
          rw [hfn]
          refine Continuous.mul (Continuous.div (Continuous.mul continuous_const
            (Continuous.cpow continuous_const (by fun_prop) (fun _ => Or.inl (by simp; positivity))))
            (by fun_prop) (fun t => mul_ne_zero (fun h => by have := congrArg Complex.re h; simp at this; linarith)
              (fun h => by have := congrArg Complex.re h; simp at this; linarith))) continuous_const
      have hg_bd : ∀ (n : ℕ) (t : ℝ), ‖g_term n t‖ ≤
          x ^ (c + 1) * ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (c : ℂ) n‖ := fun n t => by
        by_cases hn : n = 0
        · simp [g_term, LSeries.term, hn]
        · have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          simp only [g_term, hn, ↓reduceIte, LSeries.term, norm_mul, norm_I, mul_one, norm_div, Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg hnpos.le),
            Real.norm_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := n)),
            Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.ofReal_re,
            Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hx_pos hnpos)]
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, one_re]
          have h1 : 1 ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
            have := abs_re_le_norm ((c : ℂ) + (t : ℂ) * I); simp at this; linarith [(le_abs_self c).trans this]
          have h2 : 1 ≤ ‖(c : ℂ) + (t : ℂ) * I + 1‖ := by
            have := abs_re_le_norm ((c : ℂ) + (t : ℂ) * I + 1); simp at this; linarith [(le_abs_self (c + 1)).trans this]
          rw [Real.div_rpow hx_pos.le hnpos.le, Real.rpow_add hnpos, Real.rpow_one]
          have hle_d : ArithmeticFunction.vonMangoldt n * (n : ℝ) * (x ^ (c + 1) / ((n : ℝ) ^ c * n)) /
              (‖(c : ℂ) + (t : ℂ) * I‖ * ‖(c : ℂ) + (t : ℂ) * I + 1‖) ≤
              ArithmeticFunction.vonMangoldt n * (n : ℝ) * (x ^ (c + 1) / ((n : ℝ) ^ c * n)) :=
            div_le_self (by positivity) (by nlinarith)
          have hnc0 : (n : ℝ) ^ c ≠ 0 := (Real.rpow_pos_of_pos hnpos c).ne'
          have heq : ArithmeticFunction.vonMangoldt n * (n : ℝ) * (x ^ (c + 1) / ((n : ℝ) ^ c * n)) =
              x ^ (c + 1) * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c) := by field_simp
          linarith
      have hL_summ := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (c : ℂ)) (by simpa using hc1)).norm
      have hfin_tsum : (∑' n : ℕ, ∫⁻ t in Set.Ioc (-T) T, ‖g_term n t‖ₑ) ≠ ⊤ := by
        have hle : ∀ n : ℕ, ∫⁻ t in Set.Ioc (-T) T, ‖g_term n t‖ₑ ≤
            ENNReal.ofReal (2 * T * x ^ (c + 1) *
              ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (c : ℂ) n‖) := fun n => by
          calc ∫⁻ t in Set.Ioc (-T) T, ‖g_term n t‖ₑ
              ≤ ∫⁻ _t in Set.Ioc (-T) T, ENNReal.ofReal (x ^ (c + 1) *
                  ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (c : ℂ) n‖) := by
                refine lintegral_mono fun t => ?_
                rw [← ofReal_norm]
                exact ENNReal.ofReal_le_ofReal (hg_bd n t)
            _ = ENNReal.ofReal (x ^ (c + 1) *
                  ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (c : ℂ) n‖) *
                  volume (Set.Ioc (-T) T) := setLIntegral_const _ _
            _ = ENNReal.ofReal (2 * T * x ^ (c + 1) *
                  ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (c : ℂ) n‖) := by
                rw [Real.volume_Ioc, show T - -T = 2 * T by ring, ← ENNReal.ofReal_mul (by positivity)]
                congr 1; ring
        have hs := (hL_summ.mul_left (2 * T * x ^ (c + 1)))
        refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
        exact ENNReal.ofReal_ne_top
      dsimp [I_c, F]
      rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
      have hcongr : (∫ t in Set.Ioc (-T) T, (-logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I)) *
            (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
              (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)) * I) =
          ∫ t in Set.Ioc (-T) T, ∑' n : ℕ, g_term n t := by
        refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
        rw [hL_abs t, ← tsum_mul_right, ← tsum_div_const, ← tsum_mul_right]
        exact tsum_congr fun n => hterm_eq n t
      rw [hcongr, MeasureTheory.integral_tsum (fun n => (hg_cont n).aestronglyMeasurable) hfin_tsum,
          ← tsum_mul_left]
      refine tsum_congr fun n => ?_
      by_cases hn : n = 0
      · simp [g_term, hn]
      · simp only [g_term, hn, ↓reduceIte]
        rw [← intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
        rw [show (∫ t in (-T)..T, ((ArithmeticFunction.vonMangoldt n * (n : ℝ) : ℝ) : ℂ) *
              ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
                (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)) * I) =
            ((ArithmeticFunction.vonMangoldt n * (n : ℝ) : ℝ) : ℂ) *
              (∫ t in (-T)..T, ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
                (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)) * I) by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t _ => by ring]
        ring
    have hpsi_c : (psi1 x : ℂ) = ∑' n : ℕ, if n = 0 then (0 : ℂ) else
        ((ArithmeticFunction.vonMangoldt n * (n : ℝ) * max (x / n - 1) 0 : ℝ) : ℂ) := by
      rw [psi1_eq_tsum_max hx_pos.le, Complex.ofReal_tsum]
      refine tsum_congr fun n => by by_cases hn : n = 0 <;> simp [hn]
    rw [hIc_eq, hpsi_c]
    have hsub_summ : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else
        ArithmeticFunction.vonMangoldt n * (n : ℝ) * (3 * (x / n : ℝ) ^ (c + 1) / T)) := hbd_sum
    -- Subtract term by term and apply perron_kernel_bound
    have hdiff_eq :
        (∑' n : ℕ, if n = 0 then (0 : ℂ) else
          ((ArithmeticFunction.vonMangoldt n * (n : ℝ) : ℝ) : ℂ) *
            ((1 / (2 * π * I)) * ∫ t in (-T)..T,
              ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
                (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)) * I)) -
        (∑' n : ℕ, if n = 0 then (0 : ℂ) else
          ((ArithmeticFunction.vonMangoldt n * (n : ℝ) * max (x / n - 1) 0 : ℝ) : ℂ)) =
        ∑' n : ℕ, if n = 0 then (0 : ℂ) else
          ((ArithmeticFunction.vonMangoldt n * (n : ℝ) : ℝ) : ℂ) *
            ((1 / (2 * π * I)) * (∫ t in (-T)..T,
              ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
                (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)) * I) -
              ((max (x / n - 1) 0 : ℝ) : ℂ)) := by
      have hs1 : Summable (fun n : ℕ => if n = 0 then (0 : ℂ) else
          ((ArithmeticFunction.vonMangoldt n * (n : ℝ) : ℝ) : ℂ) *
            ((1 / (2 * π * I)) * ∫ t in (-T)..T,
              ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
                (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)) * I)) := by
        have hfin : Summable (fun n : ℕ => if n = 0 then (0 : ℂ) else
            ((ArithmeticFunction.vonMangoldt n * (n : ℝ) * max (x / n - 1) 0 : ℝ) : ℂ)) :=
          summable_of_ne_finset_zero (s := Finset.Icc 1 ⌊x⌋₊) fun n hn => by
            by_cases hn0 : n = 0
            · simp [hn0]
            · simp only [hn0, ↓reduceIte]
              have hgt : ⌊x⌋₊ < n := by simp only [Finset.mem_Icc, not_and_or, not_le] at hn; omega
              have hlt : x < (n : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one x) (by exact_mod_cast hgt)
              have hle : x / n - 1 ≤ 0 := by
                have := (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))).mpr hlt.le; linarith
              simp [max_eq_right hle]
        have hdiff_s : Summable (fun n : ℕ => if n = 0 then (0 : ℂ) else
            ((ArithmeticFunction.vonMangoldt n * (n : ℝ) : ℝ) : ℂ) *
              ((1 / (2 * π * I)) * (∫ t in (-T)..T,
                ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
                  (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)) * I) -
                ((max (x / n - 1) 0 : ℝ) : ℂ))) := by
          refine hsub_summ.of_norm_bounded fun n => ?_
          by_cases hn : n = 0
          · simp [hn]
          · simp only [hn, ↓reduceIte, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n))]
            exact mul_le_mul_of_nonneg_left
              (perron_kernel_bound (div_pos hx_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))) hc1 hc2 (by linarith))
              (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n))
        exact (hdiff_s.add hfin).congr fun n => by by_cases hn : n = 0 <;> simp [hn]; ring
      have hs2 : Summable (fun n : ℕ => if n = 0 then (0 : ℂ) else
          ((ArithmeticFunction.vonMangoldt n * (n : ℝ) * max (x / n - 1) 0 : ℝ) : ℂ)) :=
        summable_of_ne_finset_zero (s := Finset.Icc 1 ⌊x⌋₊) fun n hn => by
          by_cases hn0 : n = 0
          · simp [hn0]
          · simp only [hn0, ↓reduceIte]
            have hgt : ⌊x⌋₊ < n := by simp only [Finset.mem_Icc, not_and_or, not_le] at hn; omega
            have hlt : x < (n : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one x) (by exact_mod_cast hgt)
            have hle : x / n - 1 ≤ 0 := by
              have := (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))).mpr hlt.le; linarith
            simp [max_eq_right hle]
      rw [← hs1.tsum_sub hs2]
      exact tsum_congr fun n => by by_cases hn : n = 0 <;> simp [hn]; ring
    rw [hdiff_eq]
    calc ‖∑' n : ℕ, if n = 0 then (0 : ℂ) else
            ((ArithmeticFunction.vonMangoldt n * (n : ℝ) : ℝ) : ℂ) *
              ((1 / (2 * π * I)) * (∫ t in (-T)..T,
                ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
                  (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)) * I) -
                ((max (x / n - 1) 0 : ℝ) : ℂ))‖
        ≤ ∑' n : ℕ, if n = 0 then (0 : ℝ) else
            ArithmeticFunction.vonMangoldt n * (n : ℝ) * (3 * (x / n : ℝ) ^ (c + 1) / T) := by
          refine (norm_tsum_le_tsum_norm (hsub_summ.of_norm_bounded fun n => ?_)).trans
            (Summable.tsum_le_tsum (fun n => ?_) (hsub_summ.of_norm_bounded fun n => ?_) hsub_summ)
          all_goals
            by_cases hn : n = 0
            · simp [hn]
            · simp only [hn, ↓reduceIte, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n)),
                Real.norm_of_nonneg (norm_nonneg _)]
              exact mul_le_mul_of_nonneg_left
                (perron_kernel_bound (div_pos hx_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))) hc1 hc2 (by linarith))
                (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n))
      _ ≤ x ^ 2 / (4 * u ^ 5) := herr_sum
  -- Step 2: Shift contour left to σ_T = 1 - zetaC0 / (2 * log (T + 4)), picking up residue x^2 / 2 at s = 1
  set σ : ℝ := 1 - zetaC0 / (2 * Real.log (T + 4))
  have hlogT_ge : 10 ≤ Real.log (T + 4) := by
    have h1 : Real.exp 10 ≤ T := Real.exp_le_exp.mpr (by linarith)
    exact (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith)
  have hσ_gt : (1 : ℝ) / 2 < σ := by
    dsimp [σ, zetaC0]; have : 1 / 120000 / (2 * Real.log (T + 4)) < 1 / 2 := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    linarith
  have hσ_lt1 : σ < 1 := by
    dsimp [σ, zetaC0]
    have hpos : 0 < (1 : ℝ) / 120000 / (2 * Real.log (T + 4)) := by positivity
    linarith
  have hshift_bd : ‖I_c - ((x ^ 2 / 2 : ℝ) : ℂ)‖ ≤ x ^ 2 / (2 * u ^ 5) := by
    -- Subtract residue (x^2 / 2) / (s - 1); remainder G extends continuously to s = 1
    let G : ℂ → ℂ := fun s =>
      if s = 1 then -logDeriv riemannZeta₁ 1 * (x : ℂ) ^ (2 : ℂ) / 2 +
        ((x : ℂ) ^ (2 : ℂ) * (Real.log x : ℂ) / 2 - 3 * (x : ℂ) ^ (2 : ℂ) / 4)
      else F s - ((x ^ 2 / 2 : ℝ) : ℂ) * (s - 1)⁻¹
    have hF_holo : ∀ s : ℂ, s ≠ 1 → σ ≤ s.re → s.re ≤ c → |s.im| ≤ T →
        DifferentiableAt ℂ F s := by
      intro s hs1 hlo hhi him
      have hz_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_zeroFree hs1 (by
        have hLT : Real.log (|s.im| + 4) ≤ Real.log (T + 4) :=
          Real.log_le_log (by linarith [abs_nonneg s.im]) (by linarith)
        have hdiv : zetaC0 / (2 * Real.log (T + 4)) ≤ zetaC0 / Real.log (|s.im| + 4) := by
          refine div_le_div_of_nonneg_left (by dsimp [zetaC0]; norm_num) ?_ (by linarith)
          exact lt_of_lt_of_le (Real.log_pos (by norm_num : (1 : ℝ) < 4))
            (Real.log_le_log (by norm_num : (0 : ℝ) < 4) (by linarith [abs_nonneg s.im]))
        linarith)
      have hld_d : DifferentiableAt ℂ (fun w => -logDeriv riemannZeta w) s := by
        have hz_d : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs1
        have hdz_d : DifferentiableAt ℂ (deriv riemannZeta) s :=
          (((analyticOnNhd_iff_differentiableOn isOpen_compl_singleton).mpr
            differentiableOn_riemannZeta).deriv s hs1).differentiableAt
        exact (hdz_d.div hz_d hz_ne).neg
      have hpow_d : DifferentiableAt ℂ (fun w => (x : ℂ) ^ (w + 1)) s :=
        (differentiableAt_id.add_const 1).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx_pos.ne'))
      have hden_ne : s * (s + 1) ≠ 0 := mul_ne_zero
        (fun h => by have := congrArg Complex.re h; simp at this; linarith)
        (fun h => by have := congrArg Complex.re h; simp at this; linarith)
      exact ((hld_d.mul hpow_d).div (differentiableAt_id.mul (differentiableAt_id.add_const 1)) hden_ne)
    have hG_cont1 : ContinuousAt G 1 := by
      rw [continuousAt_iff_punctured_nhds]
      let φ : ℂ → ℂ := fun s => (x : ℂ) ^ (s + 1) / (s * (s + 1))
      have hφ1 : φ 1 = (x : ℂ) ^ (2 : ℂ) / 2 := by dsimp [φ]; norm_num
      have hφ_d : HasDerivAt φ ((x : ℂ) ^ (2 : ℂ) * (Real.log x : ℂ) / 2 - 3 * (x : ℂ) ^ (2 : ℂ) / 4) 1 := by
        have hnum : HasDerivAt (fun s : ℂ => (x : ℂ) ^ (s + 1)) ((x : ℂ) ^ (2 : ℂ) * (Real.log x : ℂ)) 1 := by
          have h := ((hasDerivAt_id (1 : ℂ)).add_const 1).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx_pos.ne'))
          refine h.congr_deriv ?_
          have hlog : Complex.log (x : ℂ) = (Real.log x : ℂ) := (Complex.ofReal_log hx_pos.le).symm
          simp only [id_eq, show (1 : ℂ) + 1 = 2 by norm_num, hlog, mul_one]
        have hden : HasDerivAt (fun s : ℂ => s * (s + 1)) 3 1 := by
          have h := (hasDerivAt_id (1 : ℂ)).mul ((hasDerivAt_id (1 : ℂ)).add_const 1)
          refine h.congr_deriv ?_; norm_num
        have h := hnum.div hden (by norm_num)
        refine h.congr_deriv ?_; norm_num; ring
      have hslope : Tendsto (fun s : ℂ => (φ s - φ 1) / (s - 1)) (𝓝[≠] 1)
          (𝓝 ((x : ℂ) ^ (2 : ℂ) * (Real.log x : ℂ) / 2 - 3 * (x : ℂ) ^ (2 : ℂ) / 4)) :=
        (hasDerivAt_iff_tendsto_slope.mp hφ_d).congr fun s => by simp [slope_def_field]
      have hld_c : ContinuousAt (fun s : ℂ => -logDeriv riemannZeta₁ s * φ s) 1 := by
        have hz1 : riemannZeta₁ 1 ≠ 0 := by simp
        have hdz1 : DifferentiableAt ℂ (deriv riemannZeta₁) 1 :=
          (((analyticOnNhd_iff_differentiableOn isOpen_univ).mpr
            differentiable_riemannZeta₁.differentiableOn).deriv 1 trivial).differentiableAt
        exact (((hdz1.div (differentiable_riemannZeta₁ 1) hz1).neg).continuousAt).mul hφ_d.continuousAt
      have hlim := (hld_c.tendsto.mono_left nhdsWithin_le_nhds).add hslope
      have heq_t : (-logDeriv riemannZeta₁ 1 * φ 1) +
          ((x : ℂ) ^ (2 : ℂ) * (Real.log x : ℂ) / 2 - 3 * (x : ℂ) ^ (2 : ℂ) / 4) = G 1 := by
        dsimp [G]; rw [ite_eq_left rfl, hφ1]; ring
      rw [heq_t] at hlim
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 0.3))]
        with s hs1 hball
      have hnorm : ‖s - 1‖ ≤ 0.3 := by simpa [mem_ball, dist_eq_norm] using (mem_ball.mp hball).le
      have hld := logDeriv_riemannZeta₁_eq hs1 (riemannZeta_ne_zero_near_one hnorm)
      have hφ_eq : ((x ^ 2 / 2 : ℝ) : ℂ) = φ 1 := by
        rw [hφ1]; push_cast; rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
      have hs1' : s ≠ 1 := hs1
      dsimp [G]; rw [ite_eq_right hs1']; dsimp [F]
      have heq_f : -logDeriv riemannZeta s * (x : ℂ) ^ (s + 1) / (s * (s + 1)) =
          (-logDeriv riemannZeta₁ s + (s - 1)⁻¹) * φ s := by
        dsimp [φ]
        have : -logDeriv riemannZeta s = -logDeriv riemannZeta₁ s + 1 / (s - 1) := by rw [hld]; ring
        rw [this, one_div]; ring
      rw [heq_f, hφ_eq]; ring
    have hrect :
        (∫ u' in σ..c, F ((u' : ℂ) - (T : ℂ) * I)) -
        (∫ u' in σ..c, F ((u' : ℂ) + (T : ℂ) * I)) +
        (∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I) * I) -
        (∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I) * I) = 2 * π * I * ((x ^ 2 / 2 : ℝ) : ℂ) := by
      have hcg :
          (∫ u' in σ..c, G ((u' : ℂ) + ((-T : ℝ) : ℂ) * I)) -
          (∫ u' in σ..c, G ((u' : ℂ) + (T : ℂ) * I)) +
          I • (∫ t in (-T)..T, G ((c : ℂ) + (t : ℂ) * I)) -
          I • (∫ t in (-T)..T, G ((σ : ℂ) + (t : ℂ) * I)) = 0 := by
        have hraw := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable G
          ((σ : ℂ) + ((-T : ℝ) : ℂ) * I) ((c : ℂ) + (T : ℂ) * I) {1}
          (Set.countable_singleton 1)
          (fun s hs => by
            by_cases hs1 : s = 1
            · subst hs1; exact hG_cont1.continuousWithinAt
            · have hre_mem : σ ≤ s.re ∧ s.re ≤ c := by
                have := hs.1
                simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
                  sub_self, add_zero, Set.uIcc_of_le (by linarith : σ ≤ c)] at this
                exact this
              have him_mem : |s.im| ≤ T := by
                have := hs.2
                simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
                  zero_add, add_zero, Set.uIcc_of_le (by linarith : -T ≤ T)] at this
                exact abs_le.mpr this
              have hloc : G =ᶠ[𝓝 s] fun w => F w - ((x ^ 2 / 2 : ℝ) : ℂ) * (w - 1)⁻¹ := by
                filter_upwards [compl_singleton_mem_nhds hs1] with w hw
                have hw1 : w ≠ 1 := hw
                simp [G, hw1]
              have hd_sub : DifferentiableAt ℂ (fun w : ℂ => F w - ((x ^ 2 / 2 : ℝ) : ℂ) * (w - 1)⁻¹) s :=
                (hF_holo s hs1 hre_mem.1 hre_mem.2 him_mem).sub
                  ((differentiableAt_const _).mul ((differentiableAt_id.sub_const 1).inv (sub_ne_zero.mpr hs1)))
              exact (hd_sub.congr_of_eventuallyEq hloc).continuousAt.continuousWithinAt)
          (fun s hs => by
            have hs1 : s ≠ 1 := hs.2
            have hre_mem : σ ≤ s.re ∧ s.re ≤ c := by
              have := hs.1.1
              simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
                sub_self, add_zero, Set.mem_preimage, Set.mem_Ioo,
                min_eq_left (by linarith : σ ≤ c), max_eq_right (by linarith : σ ≤ c)] at this
              exact ⟨this.1.le, this.2.le⟩
            have him_mem : |s.im| ≤ T := by
              have := hs.1.2
              simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
                zero_add, add_zero, Set.mem_preimage, Set.mem_Ioo,
                min_eq_left (by linarith : -T ≤ T), max_eq_right (by linarith : -T ≤ T)] at this
              exact abs_le.mpr ⟨this.1.le, this.2.le⟩
            have hloc : G =ᶠ[𝓝 s] fun w => F w - ((x ^ 2 / 2 : ℝ) : ℂ) * (w - 1)⁻¹ := by
              filter_upwards [compl_singleton_mem_nhds hs1] with w hw
              have hw1 : w ≠ 1 := hw
              simp [G, hw1]
            have hd_sub : DifferentiableAt ℂ (fun w : ℂ => F w - ((x ^ 2 / 2 : ℝ) : ℂ) * (w - 1)⁻¹) s :=
              (hF_holo s hs1 hre_mem.1 hre_mem.2 him_mem).sub
                ((differentiableAt_const _).mul ((differentiableAt_id.sub_const 1).inv (sub_ne_zero.mpr hs1)))
            exact hd_sub.congr_of_eventuallyEq hloc)
        simpa using hraw
      have hsp_h : ∀ sgn : ℝ, |sgn| = 1 →
          ∫ u' in σ..c, G ((u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I) =
            (∫ u' in σ..c, F ((u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I)) -
            ((x ^ 2 / 2 : ℝ) : ℂ) * (∫ u' in σ..c, ((u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I - 1)⁻¹) := by
        intro sgn hsgn
        have hne_im : sgn * T ≠ 0 := mul_ne_zero (fun h => by rw [h, abs_zero] at hsgn; norm_num at hsgn) hT_pos.ne'
        have hne1 : ∀ u' : ℝ, (u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I ≠ 1 := fun u' h =>
          hne_im (by simpa using congrArg Complex.im h)
        have hcf : ContinuousOn (fun u' : ℝ => F ((u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I)) (Set.uIcc σ c) := by
          intro u' hu'
          rw [Set.uIcc_of_le (by linarith : σ ≤ c)] at hu'
          have hd_F : DifferentiableAt ℂ F ((u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I) :=
            hF_holo _ (hne1 u') (by simpa using hu'.1) (by simpa using hu'.2)
              (by simp [abs_mul, hsgn, abs_of_pos hT_pos])
          have hc_lin : ContinuousAt (fun v : ℝ => (v : ℂ) + ((sgn * T : ℝ) : ℂ) * I) u' :=
            Complex.continuous_ofReal.continuousAt.add continuousAt_const
          exact (Filter.Tendsto.comp hd_F.continuousAt.tendsto hc_lin.tendsto).mono_left nhdsWithin_le_nhds
        have hcp : Continuous (fun u' : ℝ => ((x ^ 2 / 2 : ℝ) : ℂ) * ((u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I - 1)⁻¹) :=
          continuous_const.mul (Continuous.inv₀ (by fun_prop) fun u' h => hne1 u' (sub_eq_zero.mp h))
        calc ∫ u' in σ..c, G ((u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I)
            = ∫ u' in σ..c, F ((u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I) -
                ((x ^ 2 / 2 : ℝ) : ℂ) * ((u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I - 1)⁻¹ :=
              intervalIntegral.integral_congr fun u' _ => by dsimp [G]; rw [ite_eq_right (hne1 u')]
          _ = (∫ u' in σ..c, F ((u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I)) -
                ∫ u' in σ..c, ((x ^ 2 / 2 : ℝ) : ℂ) * ((u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I - 1)⁻¹ :=
              intervalIntegral.integral_sub hcf.intervalIntegrable (hcp.intervalIntegrable _ _)
          _ = _ := by rw [intervalIntegral.integral_const_mul]
      have hsp_v : ∀ a : ℝ, σ ≤ a → a ≤ c → a ≠ 1 →
          I • (∫ t in (-T)..T, G ((a : ℂ) + (t : ℂ) * I)) =
            (∫ t in (-T)..T, F ((a : ℂ) + (t : ℂ) * I) * I) -
            ((x ^ 2 / 2 : ℝ) : ℂ) * (∫ t in (-T)..T, ((a : ℂ) + (t : ℂ) * I - 1)⁻¹ * I) := by
        intro a hlo hhi ha1
        have hne1 : ∀ t : ℝ, (a : ℂ) + (t : ℂ) * I ≠ 1 := fun t h => ha1 (by simpa using congrArg Complex.re h)
        have hcf : ContinuousOn (fun t : ℝ => F ((a : ℂ) + (t : ℂ) * I) * I) (Set.uIcc (-T) T) := by
          intro t ht
          rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at ht
          have hd_F : DifferentiableAt ℂ F ((a : ℂ) + (t : ℂ) * I) :=
            hF_holo _ (hne1 t) (by simpa using hlo) (by simpa using hhi) (by simpa using abs_le.mpr ht)
          have hc_lin : ContinuousAt (fun v : ℝ => (a : ℂ) + (v : ℂ) * I) t :=
            continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
          have hc_F : ContinuousAt (fun v : ℝ => F ((a : ℂ) + (v : ℂ) * I)) t :=
            Filter.Tendsto.comp hd_F.continuousAt.tendsto hc_lin.tendsto
          exact (hc_F.mul continuousAt_const).continuousWithinAt
        have hcp : Continuous (fun t : ℝ => ((x ^ 2 / 2 : ℝ) : ℂ) * (((a : ℂ) + (t : ℂ) * I - 1)⁻¹ * I)) :=
          continuous_const.mul ((Continuous.inv₀ (by fun_prop) fun t h => hne1 t (sub_eq_zero.mp h)).mul continuous_const)
        rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
        calc ∫ t in (-T)..T, I * G ((a : ℂ) + (t : ℂ) * I)
            = ∫ t in (-T)..T, F ((a : ℂ) + (t : ℂ) * I) * I -
                ((x ^ 2 / 2 : ℝ) : ℂ) * (((a : ℂ) + (t : ℂ) * I - 1)⁻¹ * I) :=
              intervalIntegral.integral_congr fun t _ => by dsimp [G]; rw [ite_eq_right (hne1 t)]; ring
          _ = (∫ t in (-T)..T, F ((a : ℂ) + (t : ℂ) * I) * I) -
                ∫ t in (-T)..T, ((x ^ 2 / 2 : ℝ) : ℂ) * (((a : ℂ) + (t : ℂ) * I - 1)⁻¹ * I) :=
              intervalIntegral.integral_sub hcf.intervalIntegrable (hcp.intervalIntegrable _ _)
          _ = _ := by rw [intervalIntegral.integral_const_mul]
      have hhb := hsp_h (-1) (by norm_num)
      have hht := hsp_h 1 (by norm_num)
      simp only [one_mul, Complex.ofReal_neg, neg_mul] at hhb hht
      have hhb' : ∫ u' in σ..c, G ((u' : ℂ) + ((-T : ℝ) : ℂ) * I) =
          (∫ u' in σ..c, F ((u' : ℂ) + -(T : ℂ) * I)) -
          ((x ^ 2 / 2 : ℝ) : ℂ) * (∫ u' in σ..c, ((u' : ℂ) + -(T : ℂ) * I - 1)⁻¹) := by
        simpa only [Complex.ofReal_neg, neg_mul] using hhb
      have hcg' := hcg
      rw [hhb', hht, hsp_v c (by linarith) le_rfl (by linarith),
          hsp_v σ le_rfl (by linarith) (by linarith)] at hcg'
      have hp := rect_integral_inv_sub (a := σ) (b := c) (r := 1) (T := T) hσ_lt1 hc1 hT_pos
      have hsub_f : (∫ u' in σ..c, F ((u' : ℂ) - (T : ℂ) * I)) =
          ∫ u' in σ..c, F ((u' : ℂ) + -(T : ℂ) * I) :=
        intervalIntegral.integral_congr fun u' _ => by ring_nf
      have hsub_p : (∫ u' in σ..c, ((u' : ℂ) + -(T : ℂ) * I - 1)⁻¹) =
          ∫ u' in σ..c, ((u' : ℂ) - (T : ℂ) * I - 1)⁻¹ :=
        intervalIntegral.integral_congr fun u' _ => by ring_nf
      simp only [Complex.ofReal_one] at hp
      rw [hsub_p] at hcg'
      rw [hsub_f]
      linear_combination hcg' + ((x ^ 2 / 2 : ℝ) : ℂ) * hp
    have hIc_diff : I_c - ((x ^ 2 / 2 : ℝ) : ℂ) =
        (1 / (2 * π * I)) *
          ((∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I) * I) +
           (∫ u' in σ..c, F ((u' : ℂ) + (T : ℂ) * I)) -
           (∫ u' in σ..c, F ((u' : ℂ) - (T : ℂ) * I))) := by
      have h2pi_ne : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      dsimp [I_c]
      rw [show (1 / (2 * π * I)) * (∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I) * I) - ((x ^ 2 / 2 : ℝ) : ℂ) =
          (1 / (2 * π * I)) * ((∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I) * I) - 2 * π * I * ((x ^ 2 / 2 : ℝ) : ℂ)) by
            field_simp]
      congr 1; linear_combination hrect
    -- Bound left vertical integral (divided by 2π): ≤ x^2 / (4 * u^5)
    have hvert_bd : (1 / (2 * π)) * ‖∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I) * I‖ ≤ x ^ 2 / (4 * u ^ 5) := by
      set B_ld : ℝ := 2 * 10 ^ 7 * (Real.log (T + 4)) ^ 2
      have h1 : ‖∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I) * I‖ ≤
          B_ld * (x ^ (σ + 1)) * ∫ t in (-T)..T, (1 : ℝ) / ((1 : ℝ) / 4 + t ^ 2) := by
        calc ‖∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I) * I‖
            ≤ ∫ t in (-T)..T, ‖F ((σ : ℂ) + (t : ℂ) * I) * I‖ :=
              intervalIntegral.norm_integral_le_integral_norm (by linarith)
          _ ≤ ∫ t in (-T)..T, B_ld * x ^ (σ + 1) * ((1 : ℝ) / ((1 : ℝ) / 4 + t ^ 2)) := by
              refine intervalIntegral.integral_mono_on (by linarith) ?_
                ((continuous_const.mul (continuous_const.div (by fun_prop) fun t => by positivity)).intervalIntegrable _ _)
                fun t ht => ?_
              · refine ContinuousOn.intervalIntegrable ?_
                intro t ht
                rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at ht
                have hne1 : (σ : ℂ) + (t : ℂ) * I ≠ 1 := fun h => by
                  have := congrArg Complex.re h; simp at this; linarith
                have hd_F : DifferentiableAt ℂ F ((σ : ℂ) + (t : ℂ) * I) :=
                  hF_holo _ hne1 (by simp) (by simp; linarith) (by simpa using abs_le.mpr ht)
                have hc_lin : ContinuousAt (fun v : ℝ => (σ : ℂ) + (v : ℂ) * I) t :=
                  continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
                have hc_F : ContinuousAt (fun v : ℝ => F ((σ : ℂ) + (v : ℂ) * I)) t :=
                  Filter.Tendsto.comp hd_F.continuousAt.tendsto hc_lin.tendsto
                exact ((hc_F.mul continuousAt_const).norm).continuousWithinAt
              · dsimp [F]
                rw [norm_mul, norm_I, mul_one, norm_div, norm_mul, norm_mul, norm_neg,
                    Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
                simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, one_re]
                have hld_bd : ‖logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤ B_ld :=
                  norm_logDeriv_zeta_uniform (by linarith)
                    (by rw [show ((σ : ℂ) + (t : ℂ) * I).re = σ by simp])
                    (by simp; linarith)
                    (by simpa using abs_le.mpr ht)
                    (by have := abs_re_le_norm (((σ : ℂ) + (t : ℂ) * I) - 1)
                        simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
                          mul_one, sub_self, add_zero, one_re] at this
                        have heq : |σ - 1| = zetaC0 / (2 * Real.log (T + 4)) := by
                          dsimp [σ]; rw [show 1 - zetaC0 / (2 * Real.log (T + 4)) - 1 = -(zetaC0 / (2 * Real.log (T + 4))) by ring,
                            abs_neg, abs_of_pos (by dsimp [zetaC0]; positivity)]
                        linarith)
                have hden1 : (1 : ℝ) / 4 + t ^ 2 ≤ ‖(σ : ℂ) + (t : ℂ) * I‖ ^ 2 := by
                  rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
                have hden2 : (1 : ℝ) / 4 + t ^ 2 ≤ ‖(σ : ℂ) + (t : ℂ) * I + 1‖ ^ 2 := by
                  rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
                have hden : (1 : ℝ) / 4 + t ^ 2 ≤
                    ‖(σ : ℂ) + (t : ℂ) * I‖ * ‖(σ : ℂ) + (t : ℂ) * I + 1‖ := by
                  have hs1 : Real.sqrt ((1 : ℝ) / 4 + t ^ 2) ≤ ‖(σ : ℂ) + (t : ℂ) * I‖ :=
                    Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hden1⟩
                  have hs2 : Real.sqrt ((1 : ℝ) / 4 + t ^ 2) ≤ ‖(σ : ℂ) + (t : ℂ) * I + 1‖ :=
                    Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hden2⟩
                  have hmul := mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (norm_nonneg _)
                  rwa [Real.mul_self_sqrt (by positivity : 0 ≤ (1 : ℝ) / 4 + t ^ 2)] at hmul
                rw [mul_one_div]
                exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hld_bd (by positivity))
                  (by positivity) hden
          _ = B_ld * x ^ (σ + 1) * ∫ t in (-T)..T, (1 : ℝ) / ((1 : ℝ) / 4 + t ^ 2) :=
              intervalIntegral.integral_const_mul _ _
      have hint_2pi : ∫ t in (-T)..T, (1 : ℝ) / ((1 : ℝ) / 4 + t ^ 2) ≤ 2 * π := by
        have hG : ∀ t ∈ Set.uIcc (-T) T, HasDerivAt (fun w : ℝ => 2 * Real.arctan (2 * w))
            ((1 : ℝ) / ((1 : ℝ) / 4 + t ^ 2)) t := fun t _ => by
          have h := ((Real.hasDerivAt_arctan (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)).const_mul 2
          refine h.congr_deriv ?_; field_simp; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
              ((continuous_const.div (by fun_prop) fun t => by positivity).intervalIntegrable _ _)]
        have h1 := Real.arctan_lt_pi_div_two (2 * T)
        have h2 := Real.neg_pi_div_two_lt_arctan (2 * (-T))
        linarith
      have hpow_σ : x ^ (σ + 1) = x ^ 2 * Real.exp (-zetaC0 * u / (2 * Real.log (T + 4))) := by
        dsimp [σ]
        rw [show 1 - zetaC0 / (2 * Real.log (T + 4)) + 1 = 2 + (-zetaC0 / (2 * Real.log (T + 4))) by ring,
            Real.rpow_add hx_pos, Real.rpow_two, Real.rpow_def_of_pos hx_pos]
        congr 2; dsimp [u]; ring
      have hdecay := pnt_exp_decay_vertical hu
      calc (1 / (2 * π)) * ‖∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I) * I‖
          ≤ (1 / (2 * π)) * (B_ld * x ^ (σ + 1) * (2 * π)) := by
            refine mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hint_2pi (by positivity))) (by positivity)
        _ = x ^ 2 * (B_ld * Real.exp (-zetaC0 * u / (2 * Real.log (T + 4)))) := by
            rw [hpow_σ]; field_simp
        _ ≤ x ^ 2 * (1 / (4 * u ^ 5)) := mul_le_mul_of_nonneg_left hdecay (by positivity)
        _ = x ^ 2 / (4 * u ^ 5) := by ring
    -- Bound top & bottom horizontal integrals (divided by 2π): ≤ x^2 / (4 * u^5)
    have hhoriz_bd : ∀ sgn : ℝ, |sgn| = 1 →
        (1 / (2 * π)) * ‖∫ u' in σ..c, F ((u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤ x ^ 2 / (8 * u ^ 5) := by
      intro sgn hsgn
      set B_ld : ℝ := 2 * 10 ^ 7 * (Real.log (T + 4)) ^ 2
      have h1 : ‖∫ u' in σ..c, F ((u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤
          (c - σ) * (B_ld * (Real.exp 1 * x ^ 2) / T ^ 2) := by
        calc ‖∫ u' in σ..c, F ((u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖
            ≤ ∫ u' in σ..c, ‖F ((u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ :=
              intervalIntegral.norm_integral_le_integral_norm (by linarith)
          _ ≤ ∫ _u' in σ..c, B_ld * (Real.exp 1 * x ^ 2) / T ^ 2 := by
              refine intervalIntegral.integral_mono_on (by linarith) ?_ intervalIntegrable_const fun u' hu' => ?_
              · refine ContinuousOn.intervalIntegrable ?_
                intro u' hu'
                rw [Set.uIcc_of_le (by linarith : σ ≤ c)] at hu'
                have hne1 : (u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I ≠ 1 := fun h => by
                  have := congrArg Complex.im h
                  simp at this
                  rcases this with hs0 | hT0
                  · rw [hs0, abs_zero] at hsgn; norm_num at hsgn
                  · linarith
                have hd_F : DifferentiableAt ℂ F ((u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I) :=
                  hF_holo _ hne1 (by simpa using hu'.1) (by simpa using hu'.2)
                    (by simp [abs_mul, hsgn, abs_of_pos hT_pos])
                have hc_lin : ContinuousAt (fun v : ℝ => (v : ℂ) + ((sgn * T : ℝ) : ℂ) * I) u' :=
                  Complex.continuous_ofReal.continuousAt.add continuousAt_const
                have hc_F : ContinuousAt (fun v : ℝ => F ((v : ℂ) + ((sgn * T : ℝ) : ℂ) * I)) u' :=
                  Filter.Tendsto.comp hd_F.continuousAt.tendsto hc_lin.tendsto
                exact hc_F.norm.continuousWithinAt
              · dsimp [F]
                rw [norm_div, norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
                simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, one_re]
                have hld_bd : ‖logDeriv riemannZeta ((u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤ B_ld :=
                  norm_logDeriv_zeta_uniform (by linarith) (by simp; linarith [hu'.1]) (by simp; linarith [hu'.2])
                    (by simp [abs_mul, hsgn, abs_of_pos hT_pos])
                    (by have him_le := abs_im_le_norm (((u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I) - 1)
                        simp only [sub_im, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
                          mul_one, zero_add, add_zero, one_im, sub_zero, abs_mul, hsgn, one_mul,
                          abs_of_pos hT_pos] at him_le
                        have hsmall : zetaC0 / (2 * Real.log (T + 4)) ≤ 1 := by
                          dsimp [zetaC0]; rw [div_le_iff₀ (by positivity)]; linarith
                        linarith)
                have hpow_le : x ^ (u' + 1) ≤ Real.exp 1 * x ^ 2 := by
                  rw [← hxc]
                  exact Real.rpow_le_rpow_of_exponent_le (by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 10 ^ 16)])
                    (by linarith [hu'.2])
                have hd1 : T ≤ ‖(u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I‖ := by
                  have := abs_im_le_norm ((u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I)
                  simpa [abs_mul, hsgn, abs_of_pos hT_pos] using this
                have hd2 : T ≤ ‖(u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I + 1‖ := by
                  have := abs_im_le_norm ((u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I + 1)
                  simpa [abs_mul, hsgn, abs_of_pos hT_pos] using this
                rw [norm_mul]
                exact div_le_div₀ (by positivity) (mul_le_mul hld_bd hpow_le (by positivity) (by positivity))
                  (by positivity) (by nlinarith)
          _ = (c - σ) * (B_ld * (Real.exp 1 * x ^ 2) / T ^ 2) := by simp; ring
      have hcσ : c - σ ≤ 1 := by
        dsimp [c, σ, zetaC0]
        have h1 : 1 / u ≤ 0.5 := by rw [div_le_iff₀ hu_pos]; linarith
        have h2 : (1 : ℝ) / 120000 / (2 * Real.log (T + 4)) ≤ 0.5 := by rw [div_le_iff₀ (by positivity)]; linarith
        linarith
      have hT_dom : B_ld * Real.exp 1 / T ^ 2 ≤ 1 / (8 * u ^ 5) := by
        have hdec := pnt_exp_decay_vertical hu
        have he_le : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have hT2_ge : 6 * Real.exp (zetaC0 * u / (2 * Real.log (T + 4))) ≤ T ^ 2 := by
          rw [show T ^ 2 = Real.exp (2 * Real.sqrt u) by dsimp [T]; rw [← Real.exp_nat_mul]; norm_num]
          have hlog6 : Real.log 6 ≤ 2 := by
            rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
            linarith [log2_bounds.2, log3_bounds.2]
          have hexp_le : zetaC0 * u / (2 * Real.log (T + 4)) ≤ Real.sqrt u := by
            have h1 : zetaC0 * u ≤ 2 * Real.log (T + 4) * Real.sqrt u := by
              have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt (by linarith)
              have hlt : Real.sqrt u ≤ Real.log (T + 4) := by
                rw [← Real.log_exp (Real.sqrt u)]; exact Real.log_le_log (Real.exp_pos _) (by dsimp [T]; linarith)
              dsimp [zetaC0]; nlinarith
            exact (div_le_iff₀ (by positivity)).mpr (by linarith)
          have hadd : Real.log 6 + zetaC0 * u / (2 * Real.log (T + 4)) ≤ 2 * Real.sqrt u := by linarith
          calc 6 * Real.exp (zetaC0 * u / (2 * Real.log (T + 4)))
              = Real.exp (Real.log 6 + zetaC0 * u / (2 * Real.log (T + 4))) := by
                  rw [Real.exp_add, Real.exp_log (by norm_num)]
            _ ≤ Real.exp (2 * Real.sqrt u) := Real.exp_le_exp.mpr hadd
        calc B_ld * Real.exp 1 / T ^ 2
            ≤ B_ld * 3 / (6 * Real.exp (zetaC0 * u / (2 * Real.log (T + 4)))) :=
              div_le_div₀ (by positivity) (by nlinarith) (by positivity) hT2_ge
          _ = (1 / 2) * (B_ld * Real.exp (-zetaC0 * u / (2 * Real.log (T + 4)))) := by
              rw [show -zetaC0 * u / (2 * Real.log (T + 4)) = -(zetaC0 * u / (2 * Real.log (T + 4))) by ring,
                  Real.exp_neg]; field_simp; ring
          _ ≤ (1 / 2) * (1 / (4 * u ^ 5)) := mul_le_mul_of_nonneg_left hdec (by norm_num)
          _ = 1 / (8 * u ^ 5) := by ring
      have h2pi_ge1 : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
      calc (1 / (2 * π)) * ‖∫ u' in σ..c, F ((u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖
          ≤ 1 * (1 * (B_ld * (Real.exp 1 * x ^ 2) / T ^ 2)) := by
            refine mul_le_mul ((div_le_one (by positivity)).mpr h2pi_ge1)
              (h1.trans (mul_le_mul_of_nonneg_right hcσ (by positivity))) (norm_nonneg _) zero_le_one
        _ = x ^ 2 * (B_ld * Real.exp 1 / T ^ 2) := by ring
        _ ≤ x ^ 2 * (1 / (8 * u ^ 5)) := mul_le_mul_of_nonneg_left hT_dom (by positivity)
        _ = x ^ 2 / (8 * u ^ 5) := by ring
    have hnorm_p : ‖(1 : ℂ) / (2 * π * I)‖ = 1 / (2 * π) := by
      simp [abs_of_pos Real.pi_pos]
    rw [hIc_diff, norm_mul, hnorm_p]
    have hb1 := hhoriz_bd (-1) (by norm_num)
    have hb2 := hhoriz_bd 1 (by norm_num)
    simp only [one_mul, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at hb1 hb2
    have htri : ‖(∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I) * I) +
          (∫ u' in σ..c, F ((u' : ℂ) + (T : ℂ) * I)) -
          (∫ u' in σ..c, F ((u' : ℂ) - (T : ℂ) * I))‖ ≤
        ‖∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I) * I‖ +
        ‖∫ u' in σ..c, F ((u' : ℂ) + (T : ℂ) * I)‖ +
        ‖∫ u' in σ..c, F ((u' : ℂ) - (T : ℂ) * I)‖ := by
      have h1 := norm_sub_le
        ((∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I) * I) + (∫ u' in σ..c, F ((u' : ℂ) + (T : ℂ) * I)))
        (∫ u' in σ..c, F ((u' : ℂ) - (T : ℂ) * I))
      have h2 := norm_add_le
        (∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I) * I)
        (∫ u' in σ..c, F ((u' : ℂ) + (T : ℂ) * I))
      linarith
    have hstep := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ 1 / (2 * π))
    rw [mul_add, mul_add] at hstep
    have hsum : x ^ 2 / (4 * u ^ 5) + x ^ 2 / (8 * u ^ 5) + x ^ 2 / (8 * u ^ 5) = x ^ 2 / (2 * u ^ 5) := by ring
    linarith
  -- Step 3: Triangle inequality
  have htri : ‖(psi1 x : ℂ) - ((x ^ 2 / 2 : ℝ) : ℂ)‖ ≤
      ‖I_c - (psi1 x : ℂ)‖ + ‖I_c - ((x ^ 2 / 2 : ℝ) : ℂ)‖ := by
    calc ‖(psi1 x : ℂ) - ((x ^ 2 / 2 : ℝ) : ℂ)‖
        = ‖(I_c - ((x ^ 2 / 2 : ℝ) : ℂ)) - (I_c - (psi1 x : ℂ))‖ := by ring_nf
      _ ≤ ‖I_c - ((x ^ 2 / 2 : ℝ) : ℂ)‖ + ‖I_c - (psi1 x : ℂ)‖ := norm_sub_le _ _
      _ = _ := add_comm _ _
  have hreal : |psi1 x - x ^ 2 / 2| = ‖(psi1 x : ℂ) - ((x ^ 2 / 2 : ℝ) : ℂ)‖ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hsum : x ^ 2 / (4 * u ^ 5) + x ^ 2 / (2 * u ^ 5) ≤ x ^ 2 / u ^ 5 := by
    have hnn : 0 ≤ x ^ 2 / u ^ 5 := by positivity
    have heq : x ^ 2 / (4 * u ^ 5) + x ^ 2 / (2 * u ^ 5) = (3 / 4) * (x ^ 2 / u ^ 5) := by ring
    linarith
  rw [hreal]; linarith

lemma psi1_diff_bounds {x h : ℝ} (hx : 0 ≤ x) (hh : 0 < h) :
    h * Chebyshev.psi x ≤ psi1 (x + h) - psi1 x ∧
    psi1 (x + h) - psi1 x ≤ h * Chebyshev.psi (x + h) := by
  have hsplit : psi1 (x + h) - psi1 x =
      h * Chebyshev.psi x +
        ∑ n ∈ Finset.Icc (⌊x⌋₊ + 1) ⌊x + h⌋₊, ArithmeticFunction.vonMangoldt n * (x + h - n) := by
    unfold psi1 Chebyshev.psi
    have hsub : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.Icc 1 ⌊x + h⌋₊ :=
      Finset.Icc_subset_Icc_right (Nat.floor_mono (by linarith))
    have hsdiff : Finset.Icc 1 ⌊x + h⌋₊ \ Finset.Icc 1 ⌊x⌋₊ = Finset.Icc (⌊x⌋₊ + 1) ⌊x + h⌋₊ := by
      ext n; simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega
    rw [← Finset.sum_sdiff hsub, hsdiff,
        show Finset.Ioc 0 ⌊x⌋₊ = Finset.Icc 1 ⌊x⌋₊ by ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega,
        Finset.mul_sum]
    have hpart : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * (x + h - n) -
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * (x - n) =
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, h * ArithmeticFunction.vonMangoldt n := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun n _ => by ring
    linarith
  have htail_nn : 0 ≤ ∑ n ∈ Finset.Icc (⌊x⌋₊ + 1) ⌊x + h⌋₊,
      ArithmeticFunction.vonMangoldt n * (x + h - n) :=
    Finset.sum_nonneg fun n hn => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by
      have hle : (n : ℝ) ≤ x + h :=
        (by exact_mod_cast (Finset.mem_Icc.mp hn).2 : (n : ℝ) ≤ ⌊x + h⌋₊).trans (Nat.floor_le (by linarith))
      linarith)
  have htail_ub : ∑ n ∈ Finset.Icc (⌊x⌋₊ + 1) ⌊x + h⌋₊,
      ArithmeticFunction.vonMangoldt n * (x + h - n) ≤
      h * ∑ n ∈ Finset.Icc (⌊x⌋₊ + 1) ⌊x + h⌋₊, ArithmeticFunction.vonMangoldt n := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hgt : x < (n : ℝ) :=
      lt_of_lt_of_le (Nat.lt_floor_add_one x) (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
    have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    nlinarith
  have hpsi_split : Chebyshev.psi (x + h) =
      Chebyshev.psi x + ∑ n ∈ Finset.Icc (⌊x⌋₊ + 1) ⌊x + h⌋₊, ArithmeticFunction.vonMangoldt n := by
    unfold Chebyshev.psi
    have h1 : Finset.Ioc 0 ⌊x⌋₊ = Finset.Icc 1 ⌊x⌋₊ := by ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
    have h2 : Finset.Ioc 0 ⌊x + h⌋₊ = Finset.Icc 1 ⌊x + h⌋₊ := by ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
    rw [h1, h2]
    have hsub : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.Icc 1 ⌊x + h⌋₊ :=
      Finset.Icc_subset_Icc_right (Nat.floor_mono (by linarith))
    have hsdiff : Finset.Icc 1 ⌊x + h⌋₊ \ Finset.Icc 1 ⌊x⌋₊ = Finset.Icc (⌊x⌋₊ + 1) ⌊x + h⌋₊ := by
      ext n; simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega
    rw [← Finset.sum_sdiff hsub, hsdiff, add_comm]
  have hmul_psi := congrArg (h * ·) hpsi_split
  constructor <;> linarith

set_option maxHeartbeats 800000 in
/-- **Explicit Chebyshev `ψ(x)` error term**: for all `x ≥ exp (10 ^ 16 + 1)`,
`|ψ x - x| ≤ 10 * x / (log x) ^ 2`. -/
theorem psi_approx {x : ℝ} (hx : Real.exp (10 ^ 16 + 1) ≤ x) :
    |Chebyshev.psi x - x| ≤ 10 * x / (Real.log x) ^ 2 := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  set u := Real.log x
  have hu : (10 : ℝ) ^ 16 + 1 ≤ u := (Real.le_log_iff_exp_le hx_pos).mpr hx
  have hu_pos : 0 < u := by linarith
  set δ : ℝ := 1 / u ^ 3
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 / 4 := by
    dsimp [δ]; rw [div_lt_iff₀ (by positivity)]
    have : (4 : ℝ) < u ^ 3 := by nlinarith [sq_nonneg u, hu]
    linarith
  set h : ℝ := δ * x
  have hh_pos : 0 < h := mul_pos hδ_pos hx_pos
  have hx_e : Real.exp (10 ^ 16) ≤ x := (Real.exp_le_exp.mpr (by linarith)).trans hx
  have hxh_e : Real.exp (10 ^ 16) ≤ x + h := hx_e.trans (by linarith)
  have hxm_e : Real.exp (10 ^ 16) ≤ x - h := by
    have h1 : Real.exp (-1) ≤ 1 - δ := by
      have he : Real.exp (-1) < 0.5 := by
        rw [Real.exp_neg]; rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith [Real.exp_one_gt_d9]
      linarith
    calc Real.exp (10 ^ 16) = Real.exp (-1) * Real.exp (10 ^ 16 + 1) := by rw [← Real.exp_add]; ring_nf
      _ ≤ (1 - δ) * x := mul_le_mul h1 hx (Real.exp_pos _).le (by linarith)
      _ = x - h := by dsimp [h]; ring
  have hp0 := abs_le.mp (psi1_approx hx_e)
  have hpp := abs_le.mp (psi1_approx hxh_e)
  have hpm := abs_le.mp (psi1_approx hxm_e)
  have hlog_neg1 : -1 ≤ Real.log (1 - δ) := by
    rw [Real.le_log_iff_exp_le (by linarith), Real.exp_neg]
    have : (Real.exp 1)⁻¹ < 0.5 := by
      rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith [Real.exp_one_gt_d9]
    linarith
  have hlog_m99 : 0.99 * u ≤ Real.log (x - h) := by
    have hstep : Real.exp (0.99 * u) ≤ (1 - δ) * x := by
      have heq : (1 - δ) * x = Real.exp (Real.log (1 - δ) + u) := by
        rw [Real.exp_add, Real.exp_log (by linarith : 0 < 1 - δ), show Real.exp u = x from Real.exp_log hx_pos]
      rw [heq]; exact Real.exp_le_exp.mpr (by linarith)
    calc 0.99 * u = Real.log (Real.exp (0.99 * u)) := (Real.log_exp _).symm
      _ ≤ Real.log ((1 - δ) * x) := Real.log_le_log (Real.exp_pos _) hstep
      _ = Real.log (x - h) := by congr 1; dsimp [h]; ring
  have herr_p : (x + h) ^ 2 / (Real.log (x + h)) ^ 5 ≤ 2 * x ^ 2 / u ^ 5 := by
    have hlog_ge : u ≤ Real.log (x + h) := Real.log_le_log hx_pos (by linarith)
    have hsq_le : (x + h) ^ 2 ≤ 2 * x ^ 2 := by
      dsimp [h]
      have h1 : (1 + δ) ^ 2 ≤ 2 := by nlinarith
      nlinarith [sq_nonneg x, h1]
    exact div_le_div₀ (by positivity) hsq_le (by positivity) (pow_le_pow_left₀ hu_pos.le hlog_ge 5)
  have herr_m2 : (x - h) ^ 2 / (Real.log (x - h)) ^ 5 ≤ 2 * x ^ 2 / u ^ 5 := by
    have hsq_le : (x - h) ^ 2 ≤ x ^ 2 := by
      dsimp [h]
      have h1 : (1 - δ) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg x, h1]
    have hpow_ge : (0.99 * u) ^ 5 ≤ (Real.log (x - h)) ^ 5 := pow_le_pow_left₀ (by linarith) hlog_m99 5
    have h2 : x ^ 2 / (0.99 * u) ^ 5 ≤ 2 * x ^ 2 / u ^ 5 := by
      rw [show (0.99 * u) ^ 5 = (0.99 : ℝ) ^ 5 * u ^ 5 by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
      have h099 : (0.5 : ℝ) ≤ (0.99 : ℝ) ^ 5 := by norm_num
      have hx2u5 : 0 ≤ x ^ 2 * u ^ 5 := by positivity
      nlinarith
    exact (div_le_div₀ (by positivity) hsq_le (by positivity) hpow_ge).trans h2
  have hup : Chebyshev.psi x ≤ x + 10 * x / u ^ 2 := by
    have hd := (psi1_diff_bounds hx_pos.le hh_pos).1
    have h1 : h * Chebyshev.psi x ≤ h * x + h ^ 2 / 2 + 3 * x ^ 2 / u ^ 5 := by
      have hcomb : 2 * x ^ 2 / u ^ 5 + x ^ 2 / u ^ 5 = 3 * x ^ 2 / u ^ 5 := by ring
      linarith [hpp.2, hp0.1]
    have h2 : Chebyshev.psi x ≤ x + h / 2 + 3 * x ^ 2 / (h * u ^ 5) := by
      have heq : (x + h / 2 + 3 * x ^ 2 / (h * u ^ 5)) * h = h * x + h ^ 2 / 2 + 3 * x ^ 2 / u ^ 5 := by field_simp
      exact le_of_mul_le_mul_right (by linarith : Chebyshev.psi x * h ≤ (x + h / 2 + 3 * x ^ 2 / (h * u ^ 5)) * h) hh_pos
    have h3 : h / 2 = x / (2 * u ^ 3) := by dsimp [h, δ]; ring
    have h4 : 3 * x ^ 2 / (h * u ^ 5) = 3 * x / u ^ 2 := by dsimp [h, δ]; field_simp
    have h5 : x / (2 * u ^ 3) ≤ x / u ^ 2 := div_le_div_of_nonneg_left hx_pos.le (by positivity) (by nlinarith)
    have hsum : x / u ^ 2 + 3 * x / u ^ 2 = 4 * x / u ^ 2 := by ring
    have h4le : 4 * x / u ^ 2 ≤ 10 * x / u ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hlo : x - 10 * x / u ^ 2 ≤ Chebyshev.psi x := by
    have hd := (psi1_diff_bounds (x := x - h) (h := h) (by dsimp [h]; nlinarith) hh_pos).2
    rw [sub_add_cancel] at hd
    have h1' : h * x - h ^ 2 / 2 - 3 * x ^ 2 / u ^ 5 ≤ h * Chebyshev.psi x := by
      have hcomb : 2 * x ^ 2 / u ^ 5 + x ^ 2 / u ^ 5 = 3 * x ^ 2 / u ^ 5 := by ring
      linarith [hp0.1, hpm.2]
    have h2 : x - h / 2 - 3 * x ^ 2 / (h * u ^ 5) ≤ Chebyshev.psi x := by
      have heq : (x - h / 2 - 3 * x ^ 2 / (h * u ^ 5)) * h = h * x - h ^ 2 / 2 - 3 * x ^ 2 / u ^ 5 := by field_simp
      exact le_of_mul_le_mul_right (by linarith : (x - h / 2 - 3 * x ^ 2 / (h * u ^ 5)) * h ≤ Chebyshev.psi x * h) hh_pos
    have h3 : h / 2 = x / (2 * u ^ 3) := by dsimp [h, δ]; ring
    have h4 : 3 * x ^ 2 / (h * u ^ 5) = 3 * x / u ^ 2 := by dsimp [h, δ]; field_simp
    have h5 : x / (2 * u ^ 3) ≤ x / u ^ 2 := div_le_div_of_nonneg_left hx_pos.le (by positivity) (by nlinarith)
    have hsum : x / u ^ 2 + 3 * x / u ^ 2 = 4 * x / u ^ 2 := by ring
    have h4le : 4 * x / u ^ 2 ≤ 10 * x / u ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Explicit Effective Prime Number Theorem**: for all `x ≥ exp (10 ^ 16 + 2)`,
`x / log x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ)`. -/
theorem pi_ge_div_log_explicit {x : ℝ} (hx : Real.exp (10 ^ 16 + 2) ≤ x) :
    x / Real.log x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hx4 : 4 ≤ x := by linarith [Real.add_one_le_exp (10 ^ 16 + 2 : ℝ)]
  have hx2 : 2 ≤ x := by linarith
  have hlogx : 10 ^ 16 + 2 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx
  have hlogx_pos : 0 < Real.log x := by linarith
  have hx_e1 : Real.exp (10 ^ 16 + 1) ≤ x := (Real.exp_le_exp.mpr (by linarith)).trans hx
  have hxhalf_e1 : Real.exp (10 ^ 16 + 1) ≤ x / 2 := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    calc Real.exp (10 ^ 16 + 1) * 2 ≤ Real.exp (10 ^ 16 + 1) * Real.exp 1 := by gcongr
      _ = Real.exp (10 ^ 16 + 2) := by rw [← Real.exp_add]; ring_nf
      _ ≤ x := hx
  have hθ_x : x - 11 * x / (Real.log x) ^ 2 ≤ Chebyshev.theta x := by
    have hpsi := (abs_le.mp (psi_approx hx_e1)).1
    have hx1e7 : (10 : ℝ) ^ 7 ≤ x := by linarith [Real.add_one_le_exp (10 ^ 16 + 2 : ℝ)]
    have hdiff := psi_sub_theta_le_of_1e7 hx1e7
    have hsqrt_le : 6 * Real.sqrt x ≤ x / (Real.log x) ^ 2 := by
      have h1 := Real.log_le_rpow_div (x := x) (ε := 1 / 8) hx_pos.le (by norm_num)
      have h18_ge : (20 : ℝ) ≤ x ^ ((1 : ℝ) / 8) := by
        have h10 : (20 : ℝ) ^ (8 : ℝ) ≤ x := by
          have h16 : (20 : ℝ) ^ (8 : ℝ) ≤ (10 : ℝ) ^ 16 := by norm_num
          linarith [Real.add_one_le_exp (10 ^ 16 + 2 : ℝ)]
        calc (20 : ℝ) = ((20 : ℝ) ^ (8 : ℝ)) ^ ((1 : ℝ) / 8) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ x ^ ((1 : ℝ) / 8) := Real.rpow_le_rpow (by positivity) h10 (by norm_num)
      have hpow4 : (x ^ ((1 : ℝ) / 8)) ^ 4 = Real.sqrt x := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
      have hpow8 : (x ^ ((1 : ℝ) / 8)) ^ 8 = x := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
      have hlog_sq : (Real.log x) ^ 2 ≤ 64 * (x ^ ((1 : ℝ) / 8)) ^ 2 := by
        have := Real.log_nonneg (by linarith : 1 ≤ x); nlinarith
      rw [le_div_iff₀ (by positivity)]
      calc 6 * Real.sqrt x * (Real.log x) ^ 2
          ≤ 6 * (x ^ ((1 : ℝ) / 8)) ^ 4 * (64 * (x ^ ((1 : ℝ) / 8)) ^ 2) := by
              rw [hpow4]; exact mul_le_mul_of_nonneg_left hlog_sq (by positivity)
        _ = 384 * (x ^ ((1 : ℝ) / 8)) ^ 6 := by ring
        _ ≤ (x ^ ((1 : ℝ) / 8)) ^ 2 * (x ^ ((1 : ℝ) / 8)) ^ 6 := by
              exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ = (x ^ ((1 : ℝ) / 8)) ^ 8 := by ring
        _ = x := hpow8
    have hcomb : 10 * x / (Real.log x) ^ 2 + x / (Real.log x) ^ 2 = 11 * x / (Real.log x) ^ 2 := by ring
    linarith
  rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral hx2]
  have h1 : x / Real.log x - 11 * x / (Real.log x) ^ 3 ≤ Chebyshev.theta x / Real.log x := by
    have := div_le_div_of_nonneg_right hθ_x hlogx_pos.le
    calc x / Real.log x - 11 * x / (Real.log x) ^ 3
        = (x - 11 * x / (Real.log x) ^ 2) / Real.log x := by field_simp
      _ ≤ Chebyshev.theta x / Real.log x := this
  have hsplit : ∫ t in (2 : ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2) =
      (∫ t in (2 : ℝ)..(x / 2), Chebyshev.theta t / (t * Real.log t ^ 2)) +
      (∫ t in (x / 2)..x, Chebyshev.theta t / (t * Real.log t ^ 2)) := by
    symm
    refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
      exact Chebyshev.integrableOn_theta_div_id_mul_log_sq (x / 2)
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
      exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq x).mono_set
        (Set.Icc_subset_Icc_left (by linarith))
  have hint_nn : 0 ≤ ∫ t in (2 : ℝ)..(x / 2), Chebyshev.theta t / (t * Real.log t ^ 2) :=
    intervalIntegral.integral_nonneg (by linarith) fun t ht =>
      div_nonneg (Chebyshev.theta_nonneg t) (mul_nonneg (by linarith [ht.1]) (sq_nonneg _))
  have hint_tail : x / (4 * (Real.log x) ^ 2) ≤
      ∫ t in (x / 2)..x, Chebyshev.theta t / (t * Real.log t ^ 2) := by
    calc x / (4 * (Real.log x) ^ 2)
        = ∫ _t in (x / 2)..x, (1 : ℝ) / (2 * (Real.log x) ^ 2) := by simp; ring
      _ ≤ ∫ t in (x / 2)..x, Chebyshev.theta t / (t * Real.log t ^ 2) := by
          refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const ?_ fun t ht => ?_
          · rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
            exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq x).mono_set
              (Set.Icc_subset_Icc_left (by linarith))
          · have ht_pos : 0 < t := by linarith [ht.1]
            have ht_e : Real.exp (10 ^ 16 + 1) ≤ t := hxhalf_e1.trans ht.1
            have hθ_t : t / 2 ≤ Chebyshev.theta t := by
              have h1 := theta_ge_0919 (x := t) (by linarith [Real.add_one_le_exp (10 ^ 16 + 1 : ℝ)])
              linarith
            have hlt_log : Real.log t ≤ Real.log x := Real.log_le_log ht_pos ht.2
            have hlt_pos : 0 < Real.log t := by
              have := (Real.le_log_iff_exp_le ht_pos).mpr ht_e; linarith
            calc (1 : ℝ) / (2 * (Real.log x) ^ 2)
                ≤ (1 : ℝ) / (2 * (Real.log t) ^ 2) := by
                  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
              _ = (t / 2) / (t * (Real.log t) ^ 2) := by field_simp
              _ ≤ Chebyshev.theta t / (t * (Real.log t) ^ 2) := by gcongr
  have hwin : 11 * x / (Real.log x) ^ 3 ≤ x / (4 * (Real.log x) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hxu2 : 0 ≤ x * (Real.log x) ^ 2 := by positivity
    nlinarith
  linarith

end Erdos320Proofs

end
end

/-! ### Upstream module `Erdos320Proofs/PrimeCerts.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Kernel-Verified Prime-Counting Lower Bounds up to 12,467

Certifies `Nat.primeCounting n ≥ k` at all checkpoints required by the small-`z` bootstrap
in `LowerBound.lean` (`[100, 15000]`), using purely kernel-checked trial division by the
30 primes `≤ 113` (`0` `native_decide`, `0` `sorry`, `0` custom axioms).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Erdos320Proofs

def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]

private lemma prime_mem_smallPrimes {p : ℕ} (hp : p.Prime) (hlt : p < 114) : p ∈ smallPrimes := by
  have h2 : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨
      (p % 2 ≠ 0 ∧ p % 3 ≠ 0 ∧ p % 5 ≠ 0 ∧ p % 7 ≠ 0) := by
    by_cases h2 : p % 2 = 0
    · left; exact (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero h2) |>.symm
    by_cases h3 : p % 3 = 0
    · right; left; exact (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h3) |>.symm
    by_cases h5 : p % 5 = 0
    · right; right; left; exact (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero h5) |>.symm
    by_cases h7 : p % 7 = 0
    · right; right; right; left; exact (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero h7) |>.symm
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h3, h5, h7⟩)))
  rcases h2 with rfl | rfl | rfl | rfl | ⟨h2, h3, h5, h7⟩
  · decide
  · decide
  · decide
  · decide
  · have hchk : ∀ q ∈ List.range 114,
        (decide (2 ≤ q ∧ q % 2 ≠ 0 ∧ q % 3 ≠ 0 ∧ q % 5 ≠ 0 ∧ q % 7 ≠ 0) → decide (q ∈ smallPrimes)) := by
      have h : (List.range 114).all (fun q =>
          !(decide (2 ≤ q) && decide (q % 2 ≠ 0) && decide (q % 3 ≠ 0) && decide (q % 5 ≠ 0) && decide (q % 7 ≠ 0)) ||
          decide (q ∈ smallPrimes)) = true := by decide
      intro q hq hcond
      have hq' := List.all_eq_true.mp h q hq
      have h' := of_decide_eq_true hcond
      simp [h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2] at hq'
      exact decide_eq_true hq'
    exact of_decide_eq_true (hchk p (List.mem_range.mpr hlt) (decide_eq_true ⟨hp.two_le, h2, h3, h5, h7⟩))

def isPrimeTrial (n : ℕ) : Bool :=
  2 ≤ n && n < 12996 && smallPrimes.all (fun q => decide (n ≤ q) || decide (n < q * q) || decide (n % q ≠ 0))

lemma prime_of_isPrimeTrial {n : ℕ} (h : isPrimeTrial n = true) : n.Prime := by
  simp only [isPrimeTrial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨h2, hlt⟩, hall⟩ := h
  by_contra hnp
  have hsq : n.minFac * n.minFac ≤ n := by
    have := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    simpa [sq] using this
  have hmf_lt : n.minFac < 114 := by nlinarith
  have hmf_mem : n.minFac ∈ smallPrimes := prime_mem_smallPrimes (Nat.minFac_prime (by omega)) hmf_lt
  have hmf_le : n.minFac ≤ n := Nat.minFac_le (by omega)
  have hmf_ne : n.minFac ≠ n := fun heq => hnp (heq ▸ Nat.minFac_prime (by omega))
  have hdiv : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
  rcases hall n.minFac hmf_mem with (hle | hgt) | hnd
  · omega
  · omega
  · exact hnd hdiv

/-- Strict monotonicity boolean checker (`O(n)` kernel evaluation). -/
def isStrictInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictInc (b :: rest)

lemma pairwise_lt_of_isStrictInc : ∀ {l : List ℕ}, isStrictInc l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isStrictInc, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_lt_of_isStrictInc h.2
    refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ih⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.mp ih).1 x hx')

def checkPrimeChunk (l : List ℕ) : Bool :=
  isStrictInc l && l.all isPrimeTrial

lemma primeCounting_ge_of_list {l : List ℕ} {n k : ℕ}
    (hpw : l.Pairwise (· < ·)) (hpr : ∀ p ∈ l, p.Prime)
    (hbd : ∀ p ∈ l, p ≤ n) (hlen : k ≤ l.length) : k ≤ Nat.primeCounting n := by
  have hnd : l.Nodup := hpw.imp (fun h => h.ne)
  have hsub : l.toFinset ⊆ (Finset.range (n + 1)).filter Nat.Prime := by
    intro p hp
    rw [List.mem_toFinset] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hbd p hp; omega), hpr p hp⟩
  have hcard : l.length ≤ ((Finset.range (n + 1)).filter Nat.Prime).card := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_card hsub
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  exact hlen.trans hcard

lemma primeCounting_ge_of_take {l : List ℕ} {n k : ℕ}
    (hpw : l.Pairwise (· < ·)) (hpr : ∀ p ∈ l, p.Prime)
    (hlen : k ≤ l.length) (hnth : ∀ h : k - 1 < l.length, l[k - 1] ≤ n) (hk : 1 ≤ k) :
    k ≤ Nat.primeCounting n := by
  exact primeCounting_ge_of_list (l := l.take k) (n := n) (k := k)
    hpw.take
    (fun p hp => hpr p (List.mem_of_mem_take hp))
    (fun p hp => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      have hlen_t : (l.take k).length = k := List.length_take_of_le hlen
      have hil : i < l.length := by omega
      have hkl : k - 1 < l.length := by omega
      have hle : l[i] ≤ l[k - 1] := by
        by_cases heq : i = k - 1
        · subst heq; exact le_rfl
        · exact (List.pairwise_iff_getElem.mp hpw i (k - 1) hil hkl (by omega)).le
      have hge : l[i] ≤ n := hle.trans (hnth hkl)
      simpa [List.getElem_take] using hge)
    (by simp [List.length_take_of_le hlen])

private lemma pairwise_lt_append {l₁ l₂ : List ℕ}
    (h1 : l₁.Pairwise (· < ·)) (h2 : l₂.Pairwise (· < ·))
    (hcross : (match l₁.getLast?, l₂.head? with
      | some a, some b => decide (a < b)
      | _, _ => true) = true) :
    (l₁ ++ l₂).Pairwise (· < ·) := by
  rw [List.pairwise_append]
  refine ⟨h1, h2, fun x hx y hy => ?_⟩
  cases hlast : l₁.getLast? with
  | none =>
    have := List.getLast?_eq_none_iff.mp hlast; subst this; simp at hx
  | some a =>
    cases hhead : l₂.head? with
    | none =>
      have := List.head?_eq_none_iff.mp hhead; subst this; simp at hy
    | some b =>
      have hab : a < b := by simpa [hlast, hhead] using hcross
      have hxa : x ≤ a := by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        have hlen1 : 0 < l₁.length := by omega
        have hlast_eq : a = l₁[l₁.length - 1]'(by omega) := by
          rw [List.getLast?_eq_getElem?] at hlast
          simp [show l₁.length - 1 < l₁.length by omega] at hlast; exact hlast.symm
        rw [hlast_eq]
        by_cases heq : i = l₁.length - 1
        · subst heq; exact le_rfl
        · exact (List.pairwise_iff_getElem.mp h1 i (l₁.length - 1) hi (by omega) (by omega)).le
      have hby : b ≤ y := by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
        have hhead_eq : b = l₂[0]'(by omega) := by
          rw [List.head?_eq_getElem?] at hhead
          simp [show 0 < l₂.length by omega] at hhead; exact hhead.symm
        rw [hhead_eq]
        by_cases heq : j = 0
        · subst heq; exact le_rfl
        · exact (List.pairwise_iff_getElem.mp h2 0 j (by omega) hj (by omega)).le
      exact lt_of_le_of_lt hxa (lt_of_lt_of_le hab hby)

def pChunk0 : List ℕ :=
  [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
    53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
    127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
    199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
    283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379,
    383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463,
    467, 479, 487, 491, 499, 503, 509, 521, 523, 541]

lemma pChunk0_ok : checkPrimeChunk pChunk0 = true := by decide

def pChunk1 : List ℕ :=
  [
    547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631,
    641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733,
    739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829,
    839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941,
    947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039,
    1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151,
    1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223]

lemma pChunk1_ok : checkPrimeChunk pChunk1 = true := by decide

def pChunk2 : List ℕ :=
  [
    1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319,
    1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451,
    1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553,
    1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657,
    1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777,
    1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889,
    1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987]

lemma pChunk2_ok : checkPrimeChunk pChunk2 = true := by decide

def pChunk3 : List ℕ :=
  [
    1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087,
    2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213,
    2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333,
    2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423,
    2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557,
    2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687,
    2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741]

lemma pChunk3_ok : checkPrimeChunk pChunk3 = true := by decide

def pChunk4 : List ℕ :=
  [
    2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857,
    2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999,
    3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121,
    3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257,
    3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371,
    3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511,
    3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571]

lemma pChunk4_ok : checkPrimeChunk pChunk4 = true := by decide

def pChunk5 : List ℕ :=
  [
    3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691,
    3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821,
    3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929,
    3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057,
    4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201,
    4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297,
    4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409]

lemma pChunk5_ok : checkPrimeChunk pChunk5 = true := by decide

def pChunk6 : List ℕ :=
  [
    4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523,
    4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657,
    4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793,
    4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937,
    4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039,
    5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179,
    5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279]

lemma pChunk6_ok : checkPrimeChunk pChunk6 = true := by decide

def pChunk7 : List ℕ :=
  [
    5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417,
    5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521,
    5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657,
    5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791,
    5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881,
    5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053,
    6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133]

lemma pChunk7_ok : checkPrimeChunk pChunk7 = true := by decide

def pChunk8 : List ℕ :=
  [
    6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269,
    6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367,
    6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547,
    6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673,
    6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793,
    6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917,
    6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997]

lemma pChunk8_ok : checkPrimeChunk pChunk8 = true := by decide

def pChunk9 : List ℕ :=
  [
    7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151,
    7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297,
    7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459,
    7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561,
    7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687,
    7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829,
    7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919]

lemma pChunk9_ok : checkPrimeChunk pChunk9 = true := by decide

def pChunk10 : List ℕ :=
  [
    7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081,
    8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191, 8209, 8219,
    8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329,
    8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501,
    8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629,
    8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741,
    8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831]

lemma pChunk10_ok : checkPrimeChunk pChunk10 = true := by decide

def pChunk11 : List ℕ :=
  [
    8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969,
    8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109,
    9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239,
    9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377,
    9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479,
    9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631,
    9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733]

lemma pChunk11_ok : checkPrimeChunk pChunk11 = true := by decide

def pChunk12 : List ℕ :=
  [
    9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851,
    9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973, 10007,
    10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141,
    10151, 10159, 10163, 10169, 10177, 10181, 10193, 10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271,
    10273, 10289, 10301, 10303, 10313, 10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427,
    10429, 10433, 10453, 10457, 10459, 10463, 10477, 10487, 10499, 10501, 10513, 10529, 10531, 10559, 10567,
    10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10651, 10657]

lemma pChunk12_ok : checkPrimeChunk pChunk12 = true := by decide

def pChunk13 : List ℕ :=
  [
    10663, 10667, 10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781, 10789, 10799,
    10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10909, 10937, 10939, 10949,
    10957, 10973, 10979, 10987, 10993, 11003, 11027, 11047, 11057, 11059, 11069, 11071, 11083, 11087, 11093,
    11113, 11117, 11119, 11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213, 11239, 11243, 11251,
    11257, 11261, 11273, 11279, 11287, 11299, 11311, 11317, 11321, 11329, 11351, 11353, 11369, 11383, 11393,
    11399, 11411, 11423, 11437, 11443, 11447, 11467, 11471, 11483, 11489, 11491, 11497, 11503, 11519, 11527,
    11549, 11551, 11579, 11587, 11593, 11597, 11617, 11621, 11633, 11657]

lemma pChunk13_ok : checkPrimeChunk pChunk13 = true := by decide

def pChunk14 : List ℕ :=
  [
    11677, 11681, 11689, 11699, 11701, 11717, 11719, 11731, 11743, 11777, 11779, 11783, 11789, 11801, 11807,
    11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867, 11887, 11897, 11903, 11909, 11923, 11927, 11933,
    11939, 11941, 11953, 11959, 11969, 11971, 11981, 11987, 12007, 12011, 12037, 12041, 12043, 12049, 12071,
    12073, 12097, 12101, 12107, 12109, 12113, 12119, 12143, 12149, 12157, 12161, 12163, 12197, 12203, 12211,
    12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281, 12289, 12301, 12323, 12329, 12343, 12347,
    12373, 12377, 12379, 12391, 12401, 12409, 12413, 12421, 12433, 12437, 12451, 12457, 12473, 12479, 12487,
    12491, 12497]

lemma pChunk14_ok : checkPrimeChunk pChunk14 = true := by decide

def allPrimes15 : List ℕ :=
  pChunk0 ++ pChunk1 ++ pChunk2 ++ pChunk3 ++ pChunk4 ++
  pChunk5 ++ pChunk6 ++ pChunk7 ++ pChunk8 ++ pChunk9 ++
  pChunk10 ++ pChunk11 ++ pChunk12 ++ pChunk13 ++ pChunk14

private lemma pChunk_hl :    pChunk0.getLast? = some 541 ∧ pChunk1.head? = some 547 ∧
    pChunk1.getLast? = some 1223 ∧ pChunk2.head? = some 1229 ∧
    pChunk2.getLast? = some 1987 ∧ pChunk3.head? = some 1993 ∧
    pChunk3.getLast? = some 2741 ∧ pChunk4.head? = some 2749 ∧
    pChunk4.getLast? = some 3571 ∧ pChunk5.head? = some 3581 ∧
    pChunk5.getLast? = some 4409 ∧ pChunk6.head? = some 4421 ∧
    pChunk6.getLast? = some 5279 ∧ pChunk7.head? = some 5281 ∧
    pChunk7.getLast? = some 6133 ∧ pChunk8.head? = some 6143 ∧
    pChunk8.getLast? = some 6997 ∧ pChunk9.head? = some 7001 ∧
    pChunk9.getLast? = some 7919 ∧ pChunk10.head? = some 7927 ∧
    pChunk10.getLast? = some 8831 ∧ pChunk11.head? = some 8837 ∧
    pChunk11.getLast? = some 9733 ∧ pChunk12.head? = some 9739 ∧
    pChunk12.getLast? = some 10657 ∧ pChunk13.head? = some 10663 ∧
    pChunk13.getLast? = some 11657 ∧ pChunk14.head? = some 11677 := by decide

private lemma pChunk_ne :    pChunk0 ≠ [] ∧ pChunk1 ≠ [] ∧ pChunk2 ≠ [] ∧ pChunk3 ≠ [] ∧ pChunk4 ≠ [] ∧ pChunk5 ≠ [] ∧ pChunk6 ≠ [] ∧ pChunk7 ≠ [] ∧ pChunk8 ≠ [] ∧ pChunk9 ≠ [] ∧ pChunk10 ≠ [] ∧ pChunk11 ≠ [] ∧ pChunk12 ≠ [] ∧ pChunk13 ≠ [] ∧ pChunk14 ≠ [] := by decide

private lemma pChunk_len :    pChunk0.length = 100 ∧ pChunk1.length = 100 ∧ pChunk2.length = 100 ∧ pChunk3.length = 100 ∧ pChunk4.length = 100 ∧ pChunk5.length = 100 ∧ pChunk6.length = 100 ∧ pChunk7.length = 100 ∧ pChunk8.length = 100 ∧ pChunk9.length = 100 ∧ pChunk10.length = 100 ∧ pChunk11.length = 100 ∧ pChunk12.length = 100 ∧ pChunk13.length = 100 ∧ pChunk14.length = 92 := by decide

private lemma allPrimes15_pw : allPrimes15.Pairwise (· < ·) := by
  obtain ⟨hl0, hh1, hl1, hh2, hl2, hh3, hl3, hh4, hl4, hh5, hl5, hh6, hl6, hh7, hl7, hh8, hl8, hh9, hl9, hh10, hl10, hh11, hl11, hh12, hl12, hh13, hl13, hh14⟩ := pChunk_hl
  obtain ⟨hne0, hne1, hne2, hne3, hne4, hne5, hne6, hne7, hne8, hne9, hne10, hne11, hne12, hne13, hne14⟩ := pChunk_ne
  unfold allPrimes15
  refine pairwise_lt_append ?_ (pairwise_lt_of_isStrictInc (Bool.and_eq_true _ _ |>.mp pChunk14_ok).1) (by simp only [List.getLast?_append_of_ne_nil _ hne13, hl13, hh14]; decide)
  refine pairwise_lt_append ?_ (pairwise_lt_of_isStrictInc (Bool.and_eq_true _ _ |>.mp pChunk13_ok).1) (by simp only [List.getLast?_append_of_ne_nil _ hne12, hl12, hh13]; decide)
  refine pairwise_lt_append ?_ (pairwise_lt_of_isStrictInc (Bool.and_eq_true _ _ |>.mp pChunk12_ok).1) (by simp only [List.getLast?_append_of_ne_nil _ hne11, hl11, hh12]; decide)
  refine pairwise_lt_append ?_ (pairwise_lt_of_isStrictInc (Bool.and_eq_true _ _ |>.mp pChunk11_ok).1) (by simp only [List.getLast?_append_of_ne_nil _ hne10, hl10, hh11]; decide)
  refine pairwise_lt_append ?_ (pairwise_lt_of_isStrictInc (Bool.and_eq_true _ _ |>.mp pChunk10_ok).1) (by simp only [List.getLast?_append_of_ne_nil _ hne9, hl9, hh10]; decide)
  refine pairwise_lt_append ?_ (pairwise_lt_of_isStrictInc (Bool.and_eq_true _ _ |>.mp pChunk9_ok).1) (by simp only [List.getLast?_append_of_ne_nil _ hne8, hl8, hh9]; decide)
  refine pairwise_lt_append ?_ (pairwise_lt_of_isStrictInc (Bool.and_eq_true _ _ |>.mp pChunk8_ok).1) (by simp only [List.getLast?_append_of_ne_nil _ hne7, hl7, hh8]; decide)
  refine pairwise_lt_append ?_ (pairwise_lt_of_isStrictInc (Bool.and_eq_true _ _ |>.mp pChunk7_ok).1) (by simp only [List.getLast?_append_of_ne_nil _ hne6, hl6, hh7]; decide)
  refine pairwise_lt_append ?_ (pairwise_lt_of_isStrictInc (Bool.and_eq_true _ _ |>.mp pChunk6_ok).1) (by simp only [List.getLast?_append_of_ne_nil _ hne5, hl5, hh6]; decide)
  refine pairwise_lt_append ?_ (pairwise_lt_of_isStrictInc (Bool.and_eq_true _ _ |>.mp pChunk5_ok).1) (by simp only [List.getLast?_append_of_ne_nil _ hne4, hl4, hh5]; decide)
  refine pairwise_lt_append ?_ (pairwise_lt_of_isStrictInc (Bool.and_eq_true _ _ |>.mp pChunk4_ok).1) (by simp only [List.getLast?_append_of_ne_nil _ hne3, hl3, hh4]; decide)
  refine pairwise_lt_append ?_ (pairwise_lt_of_isStrictInc (Bool.and_eq_true _ _ |>.mp pChunk3_ok).1) (by simp only [List.getLast?_append_of_ne_nil _ hne2, hl2, hh3]; decide)
  refine pairwise_lt_append ?_ (pairwise_lt_of_isStrictInc (Bool.and_eq_true _ _ |>.mp pChunk2_ok).1) (by simp only [List.getLast?_append_of_ne_nil _ hne1, hl1, hh2]; decide)
  refine pairwise_lt_append ?_ (pairwise_lt_of_isStrictInc (Bool.and_eq_true _ _ |>.mp pChunk1_ok).1) (by simp only [hl0, hh1]; decide)
  exact pairwise_lt_of_isStrictInc (Bool.and_eq_true _ _ |>.mp pChunk0_ok).1

private lemma allPrimes15_prime : ∀ p ∈ allPrimes15, p.Prime := by
  intro p hp
  unfold allPrimes15 at hp
  simp only [List.mem_append] at hp
  have hchk : ∀ {l : List ℕ}, checkPrimeChunk l = true → ∀ q ∈ l, q.Prime := fun hc q hq =>
    prime_of_isPrimeTrial (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hc).2 q hq)
  rcases hp with (((((((((((((hp | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp
  · exact hchk pChunk0_ok p hp
  · exact hchk pChunk1_ok p hp
  · exact hchk pChunk2_ok p hp
  · exact hchk pChunk3_ok p hp
  · exact hchk pChunk4_ok p hp
  · exact hchk pChunk5_ok p hp
  · exact hchk pChunk6_ok p hp
  · exact hchk pChunk7_ok p hp
  · exact hchk pChunk8_ok p hp
  · exact hchk pChunk9_ok p hp
  · exact hchk pChunk10_ok p hp
  · exact hchk pChunk11_ok p hp
  · exact hchk pChunk12_ok p hp
  · exact hchk pChunk13_ok p hp
  · exact hchk pChunk14_ok p hp

lemma allPrimes15_length : allPrimes15.length = 1492 := by
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14⟩ := pChunk_len
  simp only [allPrimes15, List.length_append, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14]

/-- Prove `k ≤ Nat.primeCounting n` directly from `allPrimes15[k - 1] ≤ n`. -/
lemma pi_ge_of_cert (n k : ℕ) (hk : 1 ≤ k) (hle : k ≤ 1492)
    (hnth : allPrimes15[k - 1]'(by rw [allPrimes15_length]; omega) ≤ n) :
    k ≤ Nat.primeCounting n :=
  primeCounting_ge_of_take allPrimes15_pw allPrimes15_prime (by rw [allPrimes15_length]; omega)
    (fun _ => hnth) hk

end Erdos320Proofs

end

/-! ### Upstream module `Erdos320Proofs/LowerBound.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# BGMS25 Lower Bound for Erdős Problem #320

Unconditional, `sorry`-free, `native_decide`-free, custom-axiom-free formalization of the
Bettin–Grenié–Molteni–Sanna (2025, arXiv:2509.10030) lower bound on `log (S N)`:
```lean
theorem erdos_320_variants_lower (N k : ℕ) (hk : 4 ≤ k) (hkN : ∀ i ≤ k, 3 / 2 ≤ log^[i] N) :
    N / log N * (2 * log 2 * (1 - 3 / 2 / log^[k] N) * ∏ i ∈ Finset.Icc 3 k, log^[i] N) ≤
      log (S N)
```
using shift parameter `c = 1/2` (so `y = exp (z - 1/2)` and `h₁ = 1`, `h_{k+1} = exp h_k + 1/2`),
matching `pi_ge_div_log_explicit` for `z ≥ 40` and bootstrapping `[1, 40]` unconditionally via
`PrimeCerts.lean` (`u₅` on `[100, 10000]`), `ChebyshevExplicit.lean` (`ms₅`, `ms₉`, `ms₁₃`),
and the generalized integral recursion (BGMS25 Lemma 6C) with `c₀ = 0.92` on `[6, 40]`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

section

open _root_.Real _root_.MeasureTheory _root_.Filter _root_.Set
open scoped BigOperators _root_.Finset Classical

namespace Erdos320Proofs

/-! ## Section 1: Prime-Counting Upper Bounds, `gVal` Growth, and Lemma 6C -/

/-- Elementary Mathlib upper bound `π ⌊x⌋₊ ≤ 2 * log 4 * x / log x + √x` for `x ≥ 4`. -/
lemma primeCounting_le_mathlib {x : ℝ} (hx : 4 ≤ x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 2 * log 4 * x / log x + sqrt x := by
  have hx_pos : 0 < x := by linarith
  have hlogx : 0 < log x := Real.log_pos (by linarith)
  have hsqrt_pos : 0 < sqrt x := Real.sqrt_pos.mpr hx_pos
  have hsqrt_ge2 : 2 ≤ sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  set P := (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime
  set P₁ := P.filter (fun p : ℕ => (p : ℝ) ≤ sqrt x)
  set P₂ := P.filter (fun p : ℕ => sqrt x < (p : ℝ))
  have hcard : (Nat.primeCounting ⌊x⌋₊ : ℝ) = (P₁.card : ℝ) + (P₂.card : ℝ) := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    have hsplit : P.card = P₁.card + P₂.card := by
      have h := Finset.card_filter_add_card_filter_not (s := P) (p := fun p : ℕ => (p : ℝ) ≤ sqrt x)
      have hnot : P.filter (fun p : ℕ => ¬ (p : ℝ) ≤ sqrt x) = P₂ := by
        ext p; simp [P₂, not_le]
      rw [hnot] at h; exact h.symm
    exact_mod_cast hsplit
  have hP1 : (P₁.card : ℝ) ≤ sqrt x := by
    have hsub : P₁ ⊆ Finset.Icc 1 ⌊sqrt x⌋₊ := by
      intro p hp
      obtain ⟨hpP, hple⟩ := Finset.mem_filter.mp hp
      have hprime := (Finset.mem_filter.mp hpP).2
      exact Finset.mem_Icc.mpr ⟨hprime.pos, Nat.le_floor hple⟩
    have hc : P₁.card ≤ ⌊sqrt x⌋₊ := by
      calc P₁.card ≤ (Finset.Icc 1 ⌊sqrt x⌋₊).card := Finset.card_le_card hsub
        _ = ⌊sqrt x⌋₊ := by simp
    exact (by exact_mod_cast hc : (P₁.card : ℝ) ≤ ⌊sqrt x⌋₊).trans (Nat.floor_le hsqrt_pos.le)
  have hP2 : (P₂.card : ℝ) ≤ 2 * log 4 * x / log x := by
    have hsum : (P₂.card : ℝ) * (log x / 2) ≤ Chebyshev.theta x := by
      have hlow : ∀ p ∈ P₂, log x / 2 ≤ log (p : ℝ) := by
        intro p hp
        have hgt := (Finset.mem_filter.mp hp).2
        have hlog_sq : log (sqrt x) = log x / 2 := Real.log_sqrt hx_pos.le
        rw [← hlog_sq]; exact Real.log_le_log hsqrt_pos hgt.le
      calc (P₂.card : ℝ) * (log x / 2)
          = ∑ _p ∈ P₂, log x / 2 := by simp
        _ ≤ ∑ p ∈ P₂, log (p : ℝ) := Finset.sum_le_sum hlow
        _ ≤ ∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, log (p : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p hp _ => ?_)
            · obtain ⟨hpP, _⟩ := Finset.mem_filter.mp hp
              obtain ⟨hpr, hprime⟩ := Finset.mem_filter.mp hpP
              exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hprime.pos, Nat.lt_succ_iff.mp (Finset.mem_range.mp hpr)⟩, hprime⟩
            · exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.pos)
        _ = Chebyshev.theta x := by rfl
    have hθ := Chebyshev.theta_le_log4_mul_x hx_pos.le
    have hmul : (P₂.card : ℝ) * (log x / 2) ≤ log 4 * x := hsum.trans hθ
    rw [le_div_iff₀ hlogx]; linarith
  linarith

private def coprimes210 : Finset ℕ :=
  (Finset.range 210).filter (fun r => r % 2 ≠ 0 ∧ r % 3 ≠ 0 ∧ r % 5 ≠ 0 ∧ r % 7 ≠ 0)

private lemma coprimes210_card : coprimes210.card = 48 := by decide

/-- Sieve mod 210 upper bound: `π n ≤ 4 + 48 * ((n + 209) / 210)` for all `n : ℕ`. -/
lemma primeCounting_le_sieve210 (n : ℕ) :
    Nat.primeCounting n ≤ 4 + 48 * ((n + 209) / 210) := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  set P := (Finset.range (n + 1)).filter Nat.Prime
  set P_small := P.filter (fun p => p ≤ 7)
  set P_big := P.filter (fun p => ¬ p ≤ 7)
  have hsplit : P.card = P_small.card + P_big.card :=
    (Finset.card_filter_add_card_filter_not (s := P) (p := fun p => p ≤ 7)).symm
  have hsmall : P_small.card ≤ 4 := by
    have hsub : P_small ⊆ ({2, 3, 5, 7} : Finset ℕ) := by
      intro p hp
      obtain ⟨hpP, hle⟩ := Finset.mem_filter.mp hp
      have hpr := (Finset.mem_filter.mp hpP).2
      interval_cases p <;> first | decide | exact absurd hpr (by decide)
    exact (Finset.card_le_card hsub).trans (by decide)
  have hbig : P_big.card ≤ 48 * ((n + 209) / 210) := by
    set B := Finset.range ((n + 209) / 210) ×ˢ coprimes210
    have hcard_B : B.card = 48 * ((n + 209) / 210) := by
      rw [Finset.card_product, Finset.card_range, coprimes210_card, mul_comm]
    have hmap : P_big.card ≤ B.card := by
      refine Finset.card_le_card_of_injOn (fun p => (p / 210, p % 210)) ?_ ?_
      · intro p hp
        obtain ⟨hpP, hgt⟩ := Finset.mem_filter.mp hp
        obtain ⟨hr, hpr⟩ := Finset.mem_filter.mp hpP
        have hpn : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hnd2 : p % 2 ≠ 0 := fun h => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp (Nat.dvd_of_mod_eq_zero h); omega
        have hnd3 : p % 3 ≠ 0 := fun h => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).mp (Nat.dvd_of_mod_eq_zero h); omega
        have hnd5 : p % 5 ≠ 0 := fun h => by
          have := (Nat.prime_dvd_prime_iff_eq (by decide) hpr).mp (Nat.dvd_of_mod_eq_zero h); omega
        have hnd7 : p % 7 ≠ 0 := fun h => by
          have := (Nat.prime_dvd_prime_iff_eq (by decide) hpr).mp (Nat.dvd_of_mod_eq_zero h); omega
        have hr_mem : p % 210 ∈ coprimes210 := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt p (by omega)), ?_, ?_, ?_, ?_⟩ <;> omega
        have hq_lt : p / 210 < (n + 209) / 210 := by
          have hr_ne : p % 210 ≠ 0 := by omega
          omega
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hq_lt, hr_mem⟩
      · intro p₁ _ p₂ _ heq
        have h1 : p₁ / 210 = p₂ / 210 := congrArg Prod.fst heq
        have h2 : p₁ % 210 = p₂ % 210 := congrArg Prod.snd heq
        omega
    omega
  omega

/-- Exact identity `log (Nat.lcmUpto m) = Chebyshev.psi m`. -/
lemma log_lcmUpto_eq_psi (m : ℕ) : log (Nat.lcmUpto m : ℝ) = Chebyshev.psi (m : ℝ) :=
  (Chebyshev.psi_eq_log_lcmUpto m).symm

/-- `ψ n ≤ 1.30 * n + 88` for all `n : ℕ`, proved by strong induction from
`psi_sub_psi_div_six_le` and exact `lcmUpto 29`. -/
lemma psi_le_130_add_88 (n : ℕ) : Chebyshev.psi (n : ℝ) ≤ 1.30 * (n : ℝ) + 88 := by
  have hpsi29 : Chebyshev.psi (29 : ℝ) ≤ 29 := by
    have hlcm_le : Nat.lcmUpto 29 ≤ 2400000000000 := by decide
    have hl := log_lcmUpto_eq_psi 29
    push_cast at hl
    rw [← hl]
    have h1 : (Nat.lcmUpto 29 : ℝ) ≤ (2 : ℝ) ^ 41 * 1.1 := by
      have : (Nat.lcmUpto 29 : ℝ) ≤ 2400000000000 := by exact_mod_cast hlcm_le
      norm_num; linarith
    calc log (Nat.lcmUpto 29 : ℝ) ≤ log ((2 : ℝ) ^ 41 * 1.1) :=
          Real.log_le_log (by exact_mod_cast Nat.lcmUpto_pos 29) h1
      _ = 41 * log 2 + log (1.1 : ℝ) := by
          rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
      _ ≤ 41 * 0.693148 + 0.1 := by
          linarith [log2_bounds.2, Real.log_le_sub_one_of_pos (x := (1.1 : ℝ)) (by norm_num)]
      _ ≤ 29 := by norm_num
  have hlog_ub : ∀ x a : ℝ, 0 < x → 0 < a → log x ≤ log a + x / a - 1 := fun x a hx ha => by
    have h := Real.log_le_sub_one_of_pos (x := x / a) (div_pos hx ha)
    rw [Real.log_div hx.ne' ha.ne'] at h; linarith
  have hlog180 : log (180 : ℝ) ≤ 5.2 := by
    rw [show (180 : ℝ) = 2 ^ 2 * 3 ^ 2 * 5 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow]
    push_cast; linarith [log2_bounds.2, log3_bounds.2, log5_bounds.2]
  have hlog60 : log (60 : ℝ) ≤ 4.1 := by
    rw [show (60 : ℝ) = 2 ^ 2 * 3 * 5 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]
    push_cast; linarith [log2_bounds.2, log3_bounds.2, log5_bounds.2]
  have hlog360 : log (360 : ℝ) ≤ 5.9 := by
    rw [show (360 : ℝ) = 2 * 180 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [log2_bounds.2]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hlt : n < 30
    · have hmono : Chebyshev.psi (n : ℝ) ≤ Chebyshev.psi (29 : ℝ) :=
        Chebyshev.psi_mono (by exact_mod_cast (by omega : n ≤ 29))
      linarith [Nat.cast_nonneg (α := ℝ) n]
    push Not at hlt
    have hsub := psi_sub_psi_div_six_le hlt
    have hA := chebA0_bounds.2
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    by_cases h180 : n < 180
    · have hq : n / 6 ≤ 29 := by omega
      have hqm : Chebyshev.psi ((n / 6 : ℕ) : ℝ) ≤ Chebyshev.psi (29 : ℝ) :=
        Chebyshev.psi_mono (by exact_mod_cast hq)
      have hln : log (n : ℝ) ≤ 5.2 := (Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast h180.le)).trans hlog180
      nlinarith
    push Not at h180
    by_cases h360 : n < 360
    · have hq_ge : 30 ≤ n / 6 := by omega
      have hq_lt : n / 6 < 60 := by omega
      have hq_sub := psi_sub_psi_div_six_le hq_ge
      have hqq : (n / 6) / 6 ≤ 29 := by omega
      have hqqm : Chebyshev.psi (((n / 6) / 6 : ℕ) : ℝ) ≤ Chebyshev.psi (29 : ℝ) :=
        Chebyshev.psi_mono (by exact_mod_cast hqq)
      have hdiv : ((n / 6 : ℕ) : ℝ) ≤ (n : ℝ) / 6 := Nat.cast_div_le
      have hA_pos : 0 ≤ chebA0 := by linarith [chebA0_bounds.1]
      by_cases h200 : n < 200
      · have hlog200 : log (200 : ℝ) ≤ 5.30 := by
          rw [show (200 : ℝ) = 2 ^ 3 * 5 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
              Real.log_pow, Real.log_pow]; push_cast; linarith [log2_bounds.2, log5_bounds.2]
        have hlog33 : log (33 : ℝ) ≤ 3.51 := by
          have := hlog_ub 33 32 (by norm_num) (by norm_num)
          rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow] at this; push_cast at this; linarith [log2_bounds.2]
        have hln6 : log ((n / 6 : ℕ) : ℝ) ≤ 3.51 :=
          (Real.log_le_log (by exact_mod_cast (by omega : 0 < n / 6)) (by exact_mod_cast (by omega : n / 6 ≤ 33))).trans hlog33
        have hln : log (n : ℝ) ≤ 5.30 :=
          (Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast h200.le)).trans hlog200
        have hn180 : (180 : ℝ) ≤ n := by exact_mod_cast h180
        nlinarith [Chebyshev.psi_nonneg ((n / 6 : ℕ) : ℝ)]
      · push Not at h200
        have hln6 : log ((n / 6 : ℕ) : ℝ) ≤ 4.1 :=
          (Real.log_le_log (by exact_mod_cast (by omega : 0 < n / 6)) (by exact_mod_cast hq_lt.le)).trans hlog60
        have hln : log (n : ℝ) ≤ 5.9 :=
          (Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast h360.le)).trans hlog360
        have hn200 : (200 : ℝ) ≤ n := by exact_mod_cast h200
        nlinarith [Chebyshev.psi_nonneg ((n / 6 : ℕ) : ℝ)]
    push Not at h360
    have hih := ih (n / 6) (Nat.div_lt_self (by omega) (by omega))
    have hdiv : ((n / 6 : ℕ) : ℝ) ≤ (n : ℝ) / 6 := Nat.cast_div_le
    have hn360 : (360 : ℝ) ≤ n := by exact_mod_cast h360
    have hlog_bd : 8 * log (n : ℝ) + 10 ≤ 0.162 * (n : ℝ) := by
      have h1 := hlog_ub (n : ℝ) 360 (by linarith) (by norm_num)
      have hdiv : (n : ℝ) / 360 = (1 / 360 : ℝ) * (n : ℝ) := by ring
      linarith
    nlinarith [chebA0_bounds.1]

/-- Global `gVal m` upper bound: `(gVal m : ℝ) ≤ exp (1.38 * m + 90)` for all `m ≥ 1`. -/
lemma gVal_le_exp {m : ℕ} (hm : 1 ≤ m) :
    (gVal m : ℝ) ≤ exp (1.38 * (m : ℝ) + 90) := by
  have hcast : (gVal m : ℝ) = (Nat.lcmUpto m : ℝ) * ∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / j := by
    have hq : ((gVal m : ℚ) : ℝ) = ((Nat.lcmUpto m : ℚ) * ∑ j ∈ Finset.Icc 1 m, (1 : ℚ) / j : ℚ) :=
      congrArg ((↑) : ℚ → ℝ) (gVal_cast_eq m)
    simpa [Nat.cast_sum] using hq
  have hHm : ∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / j ≤ 1 + log (m : ℝ) := by
    have hrec : ∀ k : ℕ, 1 ≤ k → ∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / j ≤ 1 + log (k : ℝ) := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; simp
        · have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          have hstep := one_div_succ_le_log_succ_sub (x := (k : ℝ)) (by exact_mod_cast (by omega : 0 < k))
          have hih' := ih (by omega)
          push_cast; linarith
    exact hrec m hm
  have hHm_exp : 1 + log (m : ℝ) ≤ exp (0.08 * (m : ℝ) + 2) := by
    have h2 := Real.log_le_sub_one_of_pos (x := (m : ℝ) / 12.5) (by positivity)
    rw [Real.log_div (by positivity) (by norm_num)] at h2
    have hlog125 : log (12.5 : ℝ) < 2.6 := by
      rw [show (12.5 : ℝ) = 5 ^ 2 / 2 by norm_num, Real.log_div (by norm_num) (by norm_num),
          Real.log_pow]
      push_cast; linarith [log2_bounds.1, log5_bounds.2]
    have hdiv_eq : (m : ℝ) / 12.5 = 0.08 * (m : ℝ) := by ring
    rw [hdiv_eq] at h2
    linarith [Real.add_one_le_exp (0.08 * (m : ℝ) + 2)]
  have hlcm_exp : (Nat.lcmUpto m : ℝ) ≤ exp (1.30 * (m : ℝ) + 88) := by
    have hpos : (0 : ℝ) < (Nat.lcmUpto m : ℝ) := by exact_mod_cast Nat.lcmUpto_pos m
    rw [← Real.exp_log hpos, log_lcmUpto_eq_psi]
    exact Real.exp_le_exp.mpr (psi_le_130_add_88 m)
  rw [hcast]
  calc (Nat.lcmUpto m : ℝ) * ∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / j
      ≤ exp (1.30 * (m : ℝ) + 88) * exp (0.08 * (m : ℝ) + 2) :=
        mul_le_mul hlcm_exp (hHm.trans hHm_exp) (Finset.sum_nonneg fun _ _ => by positivity) (Real.exp_pos _).le
    _ = exp (1.38 * (m : ℝ) + 90) := by rw [← Real.exp_add]; congr 1; ring

/-- Global upper bound on `π(gVal m)` for Lemma 6C:
`(Nat.primeCounting (gVal m) : ℝ) ≤ exp (1.38 * m + 97) / m` for all `m ≥ 1`. -/
lemma pi_gVal_le_exp {m : ℕ} (hm : 1 ≤ m) :
    (Nat.primeCounting (gVal m) : ℝ) ≤ exp (1.38 * (m : ℝ) + 97) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hg_le := gVal_le_exp hm
  have htriv : (Nat.primeCounting (gVal m) : ℝ) ≤ (gVal m : ℝ) := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    have hsub : (Finset.range (gVal m + 1)).filter Nat.Prime ⊆ Finset.Icc 1 (gVal m) := by
      intro p hp
      obtain ⟨hr, hpr⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨hpr.pos, Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)⟩
    have hc := Finset.card_le_card hsub
    simp at hc; exact_mod_cast hc
  by_cases hsmall : m ≤ 1000
  · have hm_exp : (m : ℝ) ≤ exp 7 := by
      have hm_r : (m : ℝ) ≤ 1000 := by exact_mod_cast hsmall
      have h1000 : (1000 : ℝ) ≤ exp 7 := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.718) (by linarith [Real.exp_one_gt_d9] : (2.718 : ℝ) ≤ exp 1) 7
        rw [← Real.exp_nat_mul] at h; norm_num at h; linarith
      linarith
    rw [le_div_iff₀ hm_pos]
    calc (Nat.primeCounting (gVal m) : ℝ) * m
        ≤ exp (1.38 * m + 90) * exp 7 :=
          mul_le_mul (htriv.trans hg_le) hm_exp hm_pos.le (Real.exp_pos _).le
      _ = exp (1.38 * m + 97) := by rw [← Real.exp_add]; congr 1; ring
  · push Not at hsmall
    have hm_ge : (1000 : ℝ) ≤ m := by exact_mod_cast hsmall.le
    have hlog_g : 0.5 * (m : ℝ) ≤ log (gVal m : ℝ) := by
      have hlcm_le_g : Nat.lcmUpto m ≤ gVal m := by
        unfold gVal
        have hmem : 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨le_rfl, hm⟩
        calc Nat.lcmUpto m = Nat.lcmUpto m / 1 := (Nat.div_one _).symm
          _ ≤ ∑ j ∈ Finset.Icc 1 m, Nat.lcmUpto m / j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
      have hpsi_lo := psi_ge_chebyshev (x := (m : ℝ)) (by linarith)
      have hlog_m : 8 * log (m : ℝ) + 12 ≤ 0.42 * (m : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (x := (m : ℝ) / 200) (by positivity)
        rw [Real.log_div (by linarith) (by norm_num)] at h1
        have hlog200 : log (200 : ℝ) < 5.31 := by
          rw [show (200 : ℝ) = 2 ^ 3 * 5 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
              Real.log_pow, Real.log_pow]
          push_cast; linarith [log2_bounds.2, log5_bounds.2]
        linarith
      calc 0.5 * (m : ℝ) ≤ Chebyshev.psi (m : ℝ) := by linarith
        _ = log (Nat.lcmUpto m : ℝ) := (log_lcmUpto_eq_psi m).symm
        _ ≤ log (gVal m : ℝ) := Real.log_le_log (by exact_mod_cast Nat.lcmUpto_pos m) (by exact_mod_cast hlcm_le_g)
    have hg_pos : 0 < gVal m := by
      unfold gVal
      calc 0 < Nat.lcmUpto m / 1 := by simpa using Nat.lcmUpto_pos m
        _ ≤ ∑ j ∈ Finset.Icc 1 m, Nat.lcmUpto m / j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩)
    have hg_ge4 : (4 : ℝ) ≤ gVal m := by
      have : exp 500 ≤ (gVal m : ℝ) := by
        calc exp 500 ≤ exp (0.5 * m) := Real.exp_le_exp.mpr (by linarith)
          _ ≤ exp (log (gVal m : ℝ)) := Real.exp_le_exp.mpr hlog_g
          _ = gVal m := Real.exp_log (by exact_mod_cast hg_pos)
      linarith [Real.add_one_le_exp (500 : ℝ)]
    have hpi := primeCounting_le_mathlib hg_ge4
    rw [Nat.floor_natCast] at hpi
    have hlog4_lt : log (4 : ℝ) < 1.4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; linarith [log2_bounds.2]
    have hsqrt_le : sqrt (gVal m : ℝ) ≤ (gVal m : ℝ) / m := by
      have h1 : (m : ℝ) ^ 2 ≤ (gVal m : ℝ) := by
        have h2 : 2 * log (m : ℝ) ≤ 0.5 * (m : ℝ) := by
          have h := Real.log_le_sub_one_of_pos (x := (m : ℝ) / 8) (by positivity)
          rw [Real.log_div (by linarith) (by norm_num)] at h
          have hlog8 : log (8 : ℝ) < 2.09 := by
            rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; linarith [log2_bounds.2]
          linarith
        calc (m : ℝ) ^ 2 = exp (2 * log m) := by
              rw [show (2 : ℝ) * log m = (2 : ℕ) * log m by norm_num, Real.exp_nat_mul, Real.exp_log hm_pos]
          _ ≤ exp (log (gVal m : ℝ)) := Real.exp_le_exp.mpr (by linarith)
          _ = gVal m := Real.exp_log (by linarith)
      have hsq : sqrt (gVal m : ℝ) * sqrt (gVal m : ℝ) = gVal m := Real.mul_self_sqrt (by linarith)
      have hm_le_sq : (m : ℝ) ≤ sqrt (gVal m : ℝ) := Real.le_sqrt_of_sq_le h1
      rw [le_div_iff₀ hm_pos]; nlinarith
    have hmain : 2 * log 4 * (gVal m : ℝ) / log (gVal m : ℝ) ≤ 6 * (gVal m : ℝ) / m := by
      have h1 : 2 * log 4 * (gVal m : ℝ) / log (gVal m : ℝ) ≤ 2.8 * (gVal m : ℝ) / (0.5 * m) :=
        div_le_div₀ (by positivity) (by nlinarith) (by positivity) hlog_g
      have h2 : 2.8 * (gVal m : ℝ) / (0.5 * m) = 5.6 * (gVal m : ℝ) / m := by ring
      have h3 : 5.6 * (gVal m : ℝ) / m ≤ 6 * (gVal m : ℝ) / m :=
        div_le_div_of_nonneg_right (by linarith) hm_pos.le
      linarith
    have h7_exp : (7 : ℝ) ≤ exp 7 := by linarith [Real.add_one_le_exp (7 : ℝ)]
    calc (Nat.primeCounting (gVal m) : ℝ)
        ≤ 6 * (gVal m : ℝ) / m + (gVal m : ℝ) / m := by linarith
      _ = 7 * (gVal m : ℝ) / m := by ring
      _ ≤ (exp 7 * exp (1.38 * m + 90)) / m :=
          div_le_div_of_nonneg_right (mul_le_mul h7_exp hg_le (by linarith) (Real.exp_pos _).le) hm_pos.le
      _ = exp (1.38 * m + 97) / m := by rw [← Real.exp_add]; congr 2; ring

/-! ## Section 2: Step-Function Partial Summation and Generalized Lemma 6C -/

/-- Exact indicator representation of `UCard v` over `UFin y` for `v ∈ [1, y]`. -/
lemma UCard_eq_sum_ite {y v : ℝ} (hvy : v ≤ y) :
    (UCard v : ℝ) = ∑ m ∈ UFin y, if (m : ℝ) ≤ v then (1 : ℝ) else 0 := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
  unfold UCard
  have hset : (Finset.Icc 1 ⌊v⌋₊).filter inU = (UFin y).filter (fun m : ℕ => (m : ℝ) ≤ v) := by
    ext m
    simp only [UFin, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hm⟩
      have hm_le : (m : ℝ) ≤ v := (Nat.le_floor_iff (by
        by_contra hv; push Not at hv
        have : ⌊v⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
        omega)).mp h2
      exact ⟨⟨⟨h1, Nat.le_floor (hm_le.trans hvy)⟩, hm⟩, hm_le⟩
    · rintro ⟨⟨⟨h1, _⟩, hm⟩, hm_le⟩
      exact ⟨⟨h1, Nat.le_floor hm_le⟩, hm⟩
  exact_mod_cast congrArg Finset.card hset

lemma UCard_intervalIntegrable_mul {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc a b)) :
    IntervalIntegrable (fun v : ℝ => (UCard v : ℝ) * g v) volume a b := by
  have heq : Set.EqOn (fun v : ℝ => (UCard v : ℝ) * g v)
      (fun v : ℝ => ∑ m ∈ UFin b, (if (m : ℝ) ≤ v then (1 : ℝ) else 0) * g v) (Set.Icc a b) := by
    intro v hv; dsimp only
    rw [UCard_eq_sum_ite hv.2, Finset.sum_mul]
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  refine (IntegrableOn.congr_fun ?_ heq.symm measurableSet_Icc)
  have hsum_int : ∀ (s : Finset ℕ), (∀ m ∈ s, IntegrableOn (fun v : ℝ => (if (m : ℝ) ≤ v then (1 : ℝ) else 0) * g v) (Set.Icc a b) volume) →
      IntegrableOn (fun v : ℝ => ∑ m ∈ s, (if (m : ℝ) ≤ v then (1 : ℝ) else 0) * g v) (Set.Icc a b) volume := by
    intro s hs; induction s using Finset.cons_induction with
    | empty => simp
    | cons m s hm ih =>
      simp_rw [Finset.sum_cons]
      exact (hs m (Finset.mem_cons_self _ _)).add (ih fun k hk => hs k (Finset.mem_cons_of_mem hk))
  refine hsum_int (UFin b) fun m _ => ?_
  have h1 : IntegrableOn g (Set.Icc a b) volume := hg.integrableOn_compact isCompact_Icc
  have hmeas : AEStronglyMeasurable (fun v : ℝ => if (m : ℝ) ≤ v then (1 : ℝ) else 0) (volume.restrict (Set.Icc a b)) :=
    ((measurable_const (a := (1 : ℝ))).indicator (measurableSet_Ici (a := (m : ℝ)))).aestronglyMeasurable.congr
      (ae_of_all _ fun v => by simp [Set.indicator])
  refine Integrable.mono' h1.norm (hmeas.mul h1.aestronglyMeasurable) (ae_of_all _ fun v => ?_)
  by_cases h : (m : ℝ) ≤ v <;> simp [h]

/-- Elementary partial summation identity for `UFin y` (zero Stieltjes machinery!):
`∑_{m ∈ UFin y} f m = f y * UCard y - ∫ v in 1..y, UCard v * f' v`. -/
lemma sum_UFin_eq_partial_sum {y : ℝ} (hy : 1 ≤ y) {f f' : ℝ → ℝ}
    (hderiv : ∀ v ∈ Set.Icc (1 : ℝ) y, HasDerivAt f (f' v) v)
    (hf'_cont : ContinuousOn f' (Set.Icc (1 : ℝ) y)) :
    ∑ m ∈ UFin y, f (m : ℝ) = f y * (UCard y : ℝ) - ∫ v in (1 : ℝ)..y, (UCard v : ℝ) * f' v := by
  have hint_eq : ∫ v in (1 : ℝ)..y, (UCard v : ℝ) * f' v =
      ∑ m ∈ UFin y, (f y - f (m : ℝ)) := by
    have hcongr : ∫ v in (1 : ℝ)..y, (UCard v : ℝ) * f' v =
        ∫ v in (1 : ℝ)..y, ∑ m ∈ UFin y, (if (m : ℝ) ≤ v then f' v else 0) := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [Set.uIcc_of_le hy] at hv
      rw [UCard_eq_sum_ite hv.2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
    have hfin_int : ∀ (s : Finset ℕ) (g : ℕ → ℝ → ℝ),
        (∀ m ∈ s, IntervalIntegrable (g m) volume 1 y) →
        ∫ v in (1 : ℝ)..y, ∑ m ∈ s, g m v = ∑ m ∈ s, ∫ v in (1 : ℝ)..y, g m v := by
      intro s g hs
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        have hsum_int : IntervalIntegrable (fun v => ∑ m ∈ s, g m v) volume 1 y := by
          have hgen : ∀ t : Finset ℕ, (∀ m ∈ t, IntervalIntegrable (g m) volume 1 y) →
              IntervalIntegrable (fun v => ∑ m ∈ t, g m v) volume 1 y := fun t ht => by
            induction t using Finset.cons_induction with
            | empty => simp
            | cons b t' hb iht' =>
              simp_rw [Finset.sum_cons]
              exact (ht b (Finset.mem_cons_self _ _)).add (iht' fun k hk => ht k (Finset.mem_cons_of_mem hk))
          exact hgen s fun m hm => hs m (Finset.mem_cons_of_mem hm)
        simp_rw [Finset.sum_cons]
        rw [intervalIntegral.integral_add (hs a (Finset.mem_cons_self _ _)) hsum_int,
            ih (fun m hm => hs m (Finset.mem_cons_of_mem hm))]
    rw [hcongr, hfin_int]
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      have hm_le : (m : ℝ) ≤ y := (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2 : (m : ℝ) ≤ ⌊y⌋₊).trans (Nat.floor_le (by linarith))
      have hsp : ∫ v in (1 : ℝ)..y, (if (m : ℝ) ≤ v then f' v else 0) =
          ∫ v in (m : ℝ)..y, f' v := by
        have h1 : IntervalIntegrable (fun v : ℝ => if (m : ℝ) ≤ v then f' v else 0) volume 1 m := by
          refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
          rw [Filter.EventuallyEq, ae_restrict_iff' (by rw [Set.uIoc_of_le hm_ge]; exact measurableSet_Ioc)]
          have hne : ∀ᵐ v ∂volume, v ≠ (m : ℝ) := by rw [ae_iff]; simp
          filter_upwards [hne] with v hv hmem
          rw [Set.uIoc_of_le hm_ge] at hmem
          have hlt : v < (m : ℝ) := lt_of_le_of_ne hmem.2 hv
          simp [not_le.mpr hlt]
        have h2 : IntervalIntegrable (fun v : ℝ => if (m : ℝ) ≤ v then f' v else 0) volume m y := by
          have hf'_my : IntervalIntegrable f' volume m y :=
            (hf'_cont.mono (Set.Icc_subset_Icc_left hm_ge)).intervalIntegrable_of_Icc hm_le
          refine hf'_my.congr fun v hv => ?_
          rw [Set.uIoc_of_le hm_le] at hv; simp [hv.1.le]
        rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
        have hz : ∫ v in (1 : ℝ)..(m : ℝ), (if (m : ℝ) ≤ v then f' v else 0) = 0 := by
          calc ∫ v in (1 : ℝ)..(m : ℝ), (if (m : ℝ) ≤ v then f' v else 0)
              = ∫ _v in (1 : ℝ)..(m : ℝ), (0 : ℝ) := by
                  refine intervalIntegral.integral_congr_ae ?_
                  have hne : ∀ᵐ v ∂volume, v ≠ (m : ℝ) := by rw [ae_iff]; simp
                  filter_upwards [hne] with v hv hmem
                  rw [Set.uIoc_of_le hm_ge] at hmem
                  simp [not_le.mpr (lt_of_le_of_ne hmem.2 hv)]
            _ = 0 := by simp
        have hpos : ∫ v in (m : ℝ)..y, (if (m : ℝ) ≤ v then f' v else 0) = ∫ v in (m : ℝ)..y, f' v :=
          intervalIntegral.integral_congr fun v hv => by
            rw [Set.uIcc_of_le hm_le] at hv; simp [hv.1]
        rw [hz, zero_add, hpos]
      rw [hsp]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun v hv => hderiv v (by rw [Set.uIcc_of_le hm_le] at hv; exact ⟨hm_ge.trans hv.1, hv.2⟩))
        ((hf'_cont.mono (Set.Icc_subset_Icc_left hm_ge)).intervalIntegrable_of_Icc hm_le)
    · intro m _
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hy]
      have h1 : IntegrableOn f' (Set.Icc (1 : ℝ) y) volume := hf'_cont.integrableOn_compact isCompact_Icc
      have hmeas : AEStronglyMeasurable (fun v : ℝ => if (m : ℝ) ≤ v then (1 : ℝ) else 0) (volume.restrict (Set.Icc 1 y)) :=
        ((measurable_const (a := (1 : ℝ))).indicator (measurableSet_Ici (a := (m : ℝ)))).aestronglyMeasurable.congr
          (ae_of_all _ fun v => by simp [Set.indicator])
      refine (Integrable.mono' h1.norm (hmeas.mul h1.aestronglyMeasurable) (ae_of_all _ fun v => by
        by_cases h : (m : ℝ) ≤ v <;> simp [h])).congr (ae_of_all _ fun v => by dsimp only; by_cases h : (m : ℝ) ≤ v <;> simp [h])
  rw [hint_eq, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hcard : (UFin y).card = UCard y := rfl
  rw [hcard]; ring

/-- Integral lower bound from any finite list of distinct elements of `UFin y`! -/
lemma integral_UCard_div_sq_ge_sum {y : ℝ} (hy : 1 ≤ y) (L : List ℕ) (hnd : L.Nodup)
    (hmem : ∀ m ∈ L, m ∈ UFin y) :
    (L.map fun m : ℕ => (1 : ℝ) / m - 1 / y).sum ≤ ∫ v in (1 : ℝ)..y, (UCard v : ℝ) / v ^ 2 := by
  have hsub : L.toFinset ⊆ UFin y := fun m hm => hmem m (List.mem_toFinset.mp hm)
  have hsum_eq : (L.map fun m : ℕ => (1 : ℝ) / m - 1 / y).sum =
      ∑ m ∈ L.toFinset, ((1 : ℝ) / m - 1 / y) := by
    rw [List.sum_toFinset _ hnd]
  rw [hsum_eq]
  have hU_eq : ∑ m ∈ UFin y, (-(1 : ℝ) / m) = (-(1 : ℝ) / y) * (UCard y : ℝ) -
      ∫ v in (1 : ℝ)..y, (UCard v : ℝ) * ((1 : ℝ) / v ^ 2) := by
    refine sum_UFin_eq_partial_sum hy (f := fun v => -(1 : ℝ) / v) (f' := fun v => (1 : ℝ) / v ^ 2)
      (fun v hv => ?_) ?_
    · have hv0 : v ≠ 0 := by linarith [hv.1]
      have h := (hasDerivAt_inv hv0).neg
      exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by simp [neg_div, one_div])).congr_deriv (by simp [one_div])
    · exact continuousOn_const.div (continuousOn_pow 2) fun v hv => pow_ne_zero 2 (by linarith [hv.1])
  have hfull : ∑ m ∈ UFin y, ((1 : ℝ) / m - 1 / y) = ∫ v in (1 : ℝ)..y, (UCard v : ℝ) / v ^ 2 := by
    have h1 : ∫ v in (1 : ℝ)..y, (UCard v : ℝ) * ((1 : ℝ) / v ^ 2) =
        ∫ v in (1 : ℝ)..y, (UCard v : ℝ) / v ^ 2 :=
      intervalIntegral.integral_congr fun v _ => by ring
    rw [h1] at hU_eq
    have h2 : ∑ m ∈ UFin y, ((1 : ℝ) / m - 1 / y) =
        -(∑ m ∈ UFin y, (-(1 : ℝ) / m)) - (1 / y) * (UCard y : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_neg_distrib]
      have hc : (UFin y).card = UCard y := rfl
      rw [hc]
      congr 1
      · refine Finset.sum_congr rfl fun m _ => by ring
      · ring
    have hmul_eq : (-(1 : ℝ) / y) * (UCard y : ℝ) = -((1 / y) * (UCard y : ℝ)) := by ring
    linarith [hU_eq, h2, hmul_eq]
  rw [← hfull]
  refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => ?_
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
  have hm_le : (m : ℝ) ≤ y := (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2 : (m : ℝ) ≤ ⌊y⌋₊).trans (Nat.floor_le (by linarith))
  have := one_div_le_one_div_of_le hm_pos hm_le
  linarith

/-- Base integral from BGMS25 Lemma 4C: `∫ v in 1..exp(exp 1), UCard v / v^2 ≥ 2.20`. -/
lemma base_integral_ge_220 :
    (2.20 : ℝ) ≤ ∫ v in (1 : ℝ)..exp (exp 1), (UCard v : ℝ) / v ^ 2 := by
  let U15 : List ℕ := [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14]
  have hnd : U15.Nodup := by decide
  have hee : (15.15 : ℝ) ≤ exp (exp 1) := by
    have he : (2.7182818 : ℝ) < exp 1 := by linarith [Real.exp_one_gt_d9]
    have hlog15' : log (15.15 : ℝ) ≤ exp 1 := by
      have h1 : (15.15 : ℝ) = 16 * ((1 - (17 : ℝ) / 623) / (1 + 17 / 623)) := by norm_num
      have h2 := (log_one_add_div_one_sub_bounds (t := (17 : ℝ) / 623) (by norm_num) (by norm_num)).1
      have hneg : log ((1 - (17 : ℝ) / 623) / (1 + 17 / 623)) = -log ((1 + (17 : ℝ) / 623) / (1 - 17 / 623)) := by
        rw [← Real.log_inv, inv_div]
      calc log (15.15 : ℝ) = log (16 * ((1 - (17 : ℝ) / 623) / (1 + 17 / 623))) := by rw [h1]
        _ = 4 * log 2 - log ((1 + (17 : ℝ) / 623) / (1 - 17 / 623)) := by
            rw [Real.log_mul (by norm_num) (by norm_num), show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow, hneg]
            norm_num; ring
        _ ≤ 4 * 0.6931472 - 2 * (17 / 623 + (17 / 623) ^ 3 / 3) := by linarith [Real.log_two_lt_d9]
        _ ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
    exact (Real.log_le_iff_le_exp (by norm_num)).mp hlog15'
  have hmem : ∀ m ∈ U15, m ∈ UFin (exp (exp 1)) := by
    intro m hm
    have hU100 : m ∈ U100List := by
      simp only [U15, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hU := U100List_subset_U m hU100
    have hle14 : m ≤ 14 := by
      simp only [U15, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hU.1, Nat.le_floor (by
      have : (m : ℝ) ≤ 14 := by exact_mod_cast hle14
      linarith)⟩, hU⟩
  have hsum := integral_UCard_div_sq_ge_sum (by linarith : (1 : ℝ) ≤ exp (exp 1)) U15 hnd hmem
  have hnum : (2.20 : ℝ) ≤ (U15.map fun m : ℕ => (1 : ℝ) / m - 1 / exp (exp 1)).sum := by
    have hstep : (U15.map fun m : ℕ => (1 : ℝ) / m - 1 / 15.15).sum ≤
        (U15.map fun m : ℕ => (1 : ℝ) / m - 1 / exp (exp 1)).sum := by
      have hinv : 1 / exp (exp 1) ≤ 1 / (15.15 : ℝ) := one_div_le_one_div_of_le (by norm_num) hee
      simp only [U15, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      linarith
    have hval : (2.20 : ℝ) ≤ (U15.map fun m : ℕ => (1 : ℝ) / m - 1 / 15.15).sum := by
      simp only [U15, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      norm_num
    linarith
  exact hnum.trans hsum

/-- Generalized **BGMS25 Lemma 2C** injection: for any finite subset `M ⊆ UFin y` and `x ≥ 1`,
`∑_{m ∈ M} (π(x/m) - π(gVal m)) ≤ UCard x`. -/
lemma sum_pi_sub_pi_gVal_le_UCard {M : Finset ℕ} {x : ℝ} (hx : 1 ≤ x)
    (hM : ∀ m ∈ M, inU m) :
    ∑ m ∈ M, ((Nat.primeCounting ⌊x / m⌋₊ : ℝ) - (Nat.primeCounting (gVal m) : ℝ)) ≤ (UCard x : ℝ) := by
  have hdisj : Set.PairwiseDisjoint (M : Set ℕ) fun m =>
      ((Finset.Ioc (gVal m) ⌊x / m⌋₊).filter Nat.Prime).image (fun p => m * p) := by
    intro m₁ hm₁ m₂ hm₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hn₁
    obtain ⟨p₂, hp₂, heq⟩ := Finset.mem_image.mp hn₂
    have hpr₁ : p₁.Prime := (Finset.mem_filter.mp hp₁).2
    have hpr₂ : p₂.Prime := (Finset.mem_filter.mp hp₂).2
    have hgt₁ : gVal m₁ < p₁ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₁).1).1
    have hgt₂ : gVal m₂ < p₂ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₂).1).1
    have hm1_lt_p1 : m₁ < p₁ := lt_of_le_of_lt (by
      have hm1_pos := (hM m₁ hm₁).1
      unfold gVal
      exact (Nat.le_of_dvd (Nat.lcmUpto_pos m₁) (Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hm1_pos, le_rfl⟩))).trans
        (by simpa using Finset.single_le_sum (f := fun j => Nat.lcmUpto m₁ / j) (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨le_rfl, hm1_pos⟩))) hgt₁
    have hm2_lt_p2 : m₂ < p₂ := lt_of_le_of_lt (by
      have hm2_pos := (hM m₂ hm₂).1
      unfold gVal
      exact (Nat.le_of_dvd (Nat.lcmUpto_pos m₂) (Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hm2_pos, le_rfl⟩))).trans
        (by simpa using Finset.single_le_sum (f := fun j => Nat.lcmUpto m₂ / j) (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨le_rfl, hm2_pos⟩))) hgt₂
    have hp1_dvd : p₁ ∣ m₂ * p₂ := heq ▸ dvd_mul_left p₁ m₁
    rcases hpr₁.dvd_mul.mp hp1_dvd with hd | hd
    · have := Nat.le_of_dvd (hM m₂ hm₂).1 hd
      have hp2_dvd : p₂ ∣ m₁ * p₁ := heq.symm ▸ dvd_mul_left p₂ m₂
      rcases hpr₂.dvd_mul.mp hp2_dvd with hd2 | hd2
      · have := Nat.le_of_dvd (hM m₁ hm₁).1 hd2; omega
      · have := (Nat.prime_dvd_prime_iff_eq hpr₂ hpr₁).mp hd2; omega
    · have hpeq : p₁ = p₂ := (Nat.prime_dvd_prime_iff_eq hpr₁ hpr₂).mp hd
      subst hpeq
      exact hne (Nat.eq_of_mul_eq_mul_right hpr₁.pos heq.symm)
  have hsub : M.biUnion (fun m => ((Finset.Ioc (gVal m) ⌊x / m⌋₊).filter Nat.Prime).image (fun p => m * p)) ⊆ UFin x := by
    intro n hn
    obtain ⟨m, hm, hn_img⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn_img
    obtain ⟨hpI, hpr⟩ := Finset.mem_filter.mp hp
    obtain ⟨hgt, hple⟩ := Finset.mem_Ioc.mp hpI
    have hU := hM m hm
    have hmemU : inU (m * p) := by simpa using mul_prime_pow_mem_U_of_gt hU hpr hgt (r := 1) le_rfl
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hU.1
    have hle_x : ((m * p : ℕ) : ℝ) ≤ x := by
      have hp_r : (p : ℝ) ≤ x / m := (by exact_mod_cast hple : (p : ℝ) ≤ ⌊x / m⌋₊).trans (Nat.floor_le (by positivity))
      push_cast; exact (le_div_iff₀' hm_pos).mp hp_r
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmemU.1, Nat.le_floor hle_x⟩, hmemU⟩
  have hcard_le : ∑ m ∈ M, (((Finset.Ioc (gVal m) ⌊x / m⌋₊).filter Nat.Prime).card : ℝ) ≤ (UCard x : ℝ) := by
    have hnat : ∑ m ∈ M, (((Finset.Ioc (gVal m) ⌊x / m⌋₊).filter Nat.Prime).image (fun p => m * p)).card ≤ UCard x := by
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card hsub
    have heq_card : ∀ m ∈ M, (((Finset.Ioc (gVal m) ⌊x / m⌋₊).filter Nat.Prime).image (fun p => m * p)).card =
        ((Finset.Ioc (gVal m) ⌊x / m⌋₊).filter Nat.Prime).card := fun m hm =>
      Finset.card_image_of_injective _ (mul_right_injective₀ (by have := (hM m hm).1; omega))
    rw [Finset.sum_congr rfl heq_card] at hnat
    exact_mod_cast hnat
  calc ∑ m ∈ M, ((Nat.primeCounting ⌊x / m⌋₊ : ℝ) - (Nat.primeCounting (gVal m) : ℝ))
      ≤ ∑ m ∈ M, (((Finset.Ioc (gVal m) ⌊x / m⌋₊).filter Nat.Prime).card : ℝ) := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range,
            Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
        set S₁ := (Finset.range (gVal m + 1)).filter Nat.Prime
        set S₂ := (Finset.range (⌊x / m⌋₊ + 1)).filter Nat.Prime
        have hsd : S₂ \ S₁ = (Finset.Ioc (gVal m) ⌊x / m⌋₊).filter Nat.Prime := by
          ext p; simp only [S₁, S₂, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩; refine ⟨⟨?_, by omega⟩, h2⟩; by_contra hle; exact h3 ⟨by omega, h2⟩
          · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by omega, h3⟩, fun h => by omega⟩
        have hle_s : S₂.card ≤ S₁.card + (S₂ \ S₁).card := by
          calc S₂.card ≤ (S₁ ∪ (S₂ \ S₁)).card := Finset.card_le_card (fun p hp => by
                by_cases h : p ∈ S₁ <;> simp [h, hp])
            _ ≤ S₁.card + (S₂ \ S₁).card := Finset.card_union_le _ _
        rw [hsd] at hle_s
        have hle_r : (S₂.card : ℝ) ≤ (S₁.card : ℝ) + (((Finset.Ioc (gVal m) ⌊x / m⌋₊).filter Nat.Prime).card : ℝ) := by
          exact_mod_cast hle_s
        linarith
    _ ≤ (UCard x : ℝ) := hcard_le

/-- **Generalized BGMS25 Lemma 6C** using `B(v) = exp (1.38 * v + 97) / v` (derivative `> 0` for all `v ≥ 1`!):
whenever `y ≥ 1`, `c₀ > 0`, `exp (1.38 * y + 97) ≤ c₀ * x / log x`, and
`∀ m ∈ UFin y, c₀ * (x / m) / log x ≤ π ⌊x / m⌋₊`, we have
`c₀ * (x / log x) * ∫ v in 1..y, UCard v / v^2 ≤ UCard x`. -/
theorem lemma_6C_gen {c₀ x y : ℝ} (_hc₀ : 0 < c₀) (hy : 1 ≤ y) (hx : exp 1 < x)
    (hxy : exp (1.38 * y + 97) ≤ c₀ * x / log x)
    (hpi : ∀ m ∈ UFin y, c₀ * (x / m) / log x ≤ (Nat.primeCounting ⌊x / m⌋₊ : ℝ)) :
    c₀ * (x / log x) * (∫ v in (1 : ℝ)..y, (UCard v : ℝ) / v ^ 2) ≤ (UCard x : ℝ) := by
  have hx_pos : 0 < x := lt_trans (Real.exp_pos 1) hx
  have hlogx_pos : 0 < log x := by linarith [(Real.lt_log_iff_exp_lt hx_pos).mpr hx]
  let f : ℝ → ℝ := fun v => c₀ * x / (v * log x) - exp (1.38 * v + 97) / v
  let f' : ℝ → ℝ := fun v => -(c₀ * x / (v ^ 2 * log x)) - exp (1.38 * v + 97) * (1.38 * v - 1) / v ^ 2
  have hderiv : ∀ v ∈ Set.Icc (1 : ℝ) y, HasDerivAt f (f' v) v := by
    intro v hv
    have hv0 : v ≠ 0 := by linarith [hv.1]
    have hd1 : HasDerivAt (fun w : ℝ => c₀ * x / (w * log x)) (-(c₀ * x / (v ^ 2 * log x))) v := by
      have h := (hasDerivAt_inv hv0).const_mul (c₀ * x / log x)
      refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by ring)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun w : ℝ => exp (1.38 * w + 97) / w)
        (exp (1.38 * v + 97) * (1.38 * v - 1) / v ^ 2) v := by
      have he : HasDerivAt (fun w : ℝ => exp (1.38 * w + 97)) (exp (1.38 * v + 97) * 1.38) v :=
        ((((hasDerivAt_id v).const_mul 1.38).add_const 97).exp.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ => by simp only [id_eq])).congr_deriv (by simp only [id_eq]; ring)
      exact (he.div (hasDerivAt_id v) hv0).congr_deriv (by simp only [id_eq]; field_simp)
    exact hd1.sub hd2
  have hf'_cont : ContinuousOn f' (Set.Icc (1 : ℝ) y) := by
    refine ContinuousOn.sub ?_ ?_
    · exact (continuousOn_const.div ((continuousOn_pow 2).mul continuousOn_const) fun v hv => mul_ne_zero (pow_ne_zero 2 (by linarith [hv.1])) hlogx_pos.ne').neg
    · refine ((Continuous.continuousOn (by fun_prop)).mul (Continuous.continuousOn (by fun_prop))).div
        (continuousOn_pow 2) fun v hv => pow_ne_zero 2 (by linarith [hv.1])
  have hpart := sum_UFin_eq_partial_sum hy hderiv hf'_cont
  have hbd_nn : 0 ≤ f y * (UCard y : ℝ) := by
    refine mul_nonneg ?_ (Nat.cast_nonneg _)
    dsimp [f]
    have : c₀ * x / (y * log x) - exp (1.38 * y + 97) / y = (c₀ * x / log x - exp (1.38 * y + 97)) / y := by
      have hy0 : y ≠ 0 := by linarith
      field_simp
    rw [this]; exact div_nonneg (by linarith) (by linarith)
  have hint_split : -∫ v in (1 : ℝ)..y, (UCard v : ℝ) * f' v =
      c₀ * (x / log x) * (∫ v in (1 : ℝ)..y, (UCard v : ℝ) / v ^ 2) +
      ∫ v in (1 : ℝ)..y, (UCard v : ℝ) * (exp (1.38 * v + 97) * (1.38 * v - 1) / v ^ 2) := by
    have hi1 : IntervalIntegrable (fun v : ℝ => (UCard v : ℝ) * (c₀ * x / (v ^ 2 * log x))) volume 1 y :=
      UCard_intervalIntegrable_mul hy (continuousOn_const.div ((continuousOn_pow 2).mul continuousOn_const) fun v hv => by positivity [hv.1])
    have hi2 : IntervalIntegrable (fun v : ℝ => (UCard v : ℝ) * (exp (1.38 * v + 97) * (1.38 * v - 1) / v ^ 2)) volume 1 y :=
      UCard_intervalIntegrable_mul hy (((Continuous.continuousOn (by fun_prop)).mul (Continuous.continuousOn (by fun_prop))).div
        (continuousOn_pow 2) fun v hv => by positivity [hv.1])
    have heq : ∫ v in (1 : ℝ)..y, (UCard v : ℝ) * f' v =
        -(∫ v in (1 : ℝ)..y, (UCard v : ℝ) * (c₀ * x / (v ^ 2 * log x))) -
        ∫ v in (1 : ℝ)..y, (UCard v : ℝ) * (exp (1.38 * v + 97) * (1.38 * v - 1) / v ^ 2) := by
      have hcongr : ∫ v in (1 : ℝ)..y, (UCard v : ℝ) * f' v =
          ∫ v in (1 : ℝ)..y, (-(UCard v : ℝ) * (c₀ * x / (v ^ 2 * log x)) -
            (UCard v : ℝ) * (exp (1.38 * v + 97) * (1.38 * v - 1) / v ^ 2)) :=
        intervalIntegral.integral_congr fun v _ => by dsimp [f']; ring
      rw [hcongr, intervalIntegral.integral_sub ((hi1.const_mul (-1)).congr fun v _ => by ring) hi2,
          show (∫ v in (1 : ℝ)..y, -(UCard v : ℝ) * (c₀ * x / (v ^ 2 * log x))) =
            -(∫ v in (1 : ℝ)..y, (UCard v : ℝ) * (c₀ * x / (v ^ 2 * log x))) by
              rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun v _ => by ring]
    have hfac : ∫ v in (1 : ℝ)..y, (UCard v : ℝ) * (c₀ * x / (v ^ 2 * log x)) =
        c₀ * (x / log x) * ∫ v in (1 : ℝ)..y, (UCard v : ℝ) / v ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun v _ => by ring
    linarith
  have hB'_nn : 0 ≤ ∫ v in (1 : ℝ)..y, (UCard v : ℝ) * (exp (1.38 * v + 97) * (1.38 * v - 1) / v ^ 2) :=
    intervalIntegral.integral_nonneg hy fun v hv =>
      mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith [hv.1])) (sq_nonneg _))
  calc c₀ * (x / log x) * ∫ v in (1 : ℝ)..y, (UCard v : ℝ) / v ^ 2
      ≤ ∑ m ∈ UFin y, f (m : ℝ) := by linarith
    _ ≤ ∑ m ∈ UFin y, ((Nat.primeCounting ⌊x / m⌋₊ : ℝ) - (Nat.primeCounting (gVal m) : ℝ)) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hU := (Finset.mem_filter.mp hm).2
        have h1 := hpi m hm
        have h2 := pi_gVal_le_exp hU.1
        have heq_f : f (m : ℝ) = c₀ * (x / m) / log x - exp (1.38 * m + 97) / m := by
          dsimp [f]; ring
        rw [heq_f]; linarith
    _ ≤ (UCard x : ℝ) := sum_pi_sub_pi_gVal_le_UCard (by linarith [Real.add_one_le_exp (1 : ℝ)]) (fun m hm => (Finset.mem_filter.mp hm).2)

/-! ## Section 3: The Normalized Function `G(z)` and Small-`z` Bootstrap on `[1, 40]` -/

/-- Normalized Ulam count `G(z) = (exp z / exp (exp z)) * UCard (exp (exp z))`. -/
noncomputable def G (z : ℝ) : ℝ :=
  exp z / exp (exp z) * (UCard (exp (exp z)) : ℝ)

/-- Integral transform `IG(w) = 2.20 + ∫ t in 1..w, G t`. -/
noncomputable def IG (w : ℝ) : ℝ :=
  (2.20 : ℝ) + ∫ t in (1 : ℝ)..w, G t

lemma G_nonneg (z : ℝ) : 0 ≤ G z := by
  unfold G; positivity

lemma G_intervalIntegrable (a b : ℝ) : IntervalIntegrable G volume a b := by
  have hle : ∀ u v : ℝ, u ≤ v → IntervalIntegrable G volume u v := by
    intro u v huv
    have hmono : Monotone (fun t : ℝ => (UCard (exp (exp t)) : ℝ)) :=
      fun _ _ h => Nat.cast_le.mpr (UCard_mono (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr h)))
    have hcont : Continuous (fun t : ℝ => exp t / exp (exp t)) :=
      Real.continuous_exp.div (Real.continuous_exp.comp Real.continuous_exp) fun _ => (Real.exp_pos _).ne'
    have hmeas : AEStronglyMeasurable G (volume.restrict (Set.Icc u v)) :=
      (hcont.measurable.mul hmono.measurable).aestronglyMeasurable
    have hbound : IntegrableOn (fun t : ℝ => exp t / exp (exp t) * (UCard (exp (exp v)) : ℝ)) (Set.Icc u v) volume :=
      (hcont.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le huv]
    refine Integrable.mono' hbound hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_of_nonneg (G_nonneg t)]
    unfold G
    exact mul_le_mul_of_nonneg_left (hmono ht.2) (by positivity)
  rcases le_total a b with hab | hba
  · exact hle a b hab
  · exact (hle b a hba).symm

lemma IG_sub_IG {a b : ℝ} : IG b - IG a = ∫ t in a..b, G t := by
  unfold IG
  have h := intervalIntegral.integral_add_adjacent_intervals (G_intervalIntegrable 1 a) (G_intervalIntegrable a b)
  linarith

/-- Change of variables: `∫ w in 1..W, G w = ∫ v in exp(exp 1)..exp(exp W), UCard v / v^2`
via finite indicator-sum evaluation (no continuity requirement on `UCard`). -/
lemma integral_G_eq {W : ℝ} (hW : 1 ≤ W) :
    ∫ w in (1 : ℝ)..W, G w = ∫ v in exp (exp 1)..exp (exp W), (UCard v : ℝ) / v ^ 2 := by
  set y := exp (exp W)
  set a := exp (exp 1)
  have hay : a ≤ y := Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hW)
  have hfin_int : ∀ (u v : ℝ) (s : Finset ℕ) (f : ℕ → ℝ → ℝ),
      (∀ m ∈ s, IntervalIntegrable (f m) volume u v) →
      ∫ t in u..v, ∑ m ∈ s, f m t = ∑ m ∈ s, ∫ t in u..v, f m t := by
    intro u v s f hs
    induction s using Finset.cons_induction with
    | empty => simp
    | cons m s hm ih =>
      have hrest : IntervalIntegrable (fun t => ∑ k ∈ s, f k t) volume u v := by
        have hgen : ∀ t : Finset ℕ, (∀ k ∈ t, IntervalIntegrable (f k) volume u v) →
            IntervalIntegrable (fun r => ∑ k ∈ t, f k r) volume u v := fun t ht => by
          induction t using Finset.cons_induction with
          | empty => exact intervalIntegrable_const (c := (0 : ℝ))
          | cons b t' hb iht' =>
            simp_rw [Finset.sum_cons]
            exact (ht b (Finset.mem_cons_self _ _)).add (iht' fun k hk => ht k (Finset.mem_cons_of_mem hk))
        exact hgen s fun k hk => hs k (Finset.mem_cons_of_mem hk)
      simp_rw [Finset.sum_cons]
      rw [intervalIntegral.integral_add (hs m (Finset.mem_cons_self _ _)) hrest,
          ih fun k hk => hs k (Finset.mem_cons_of_mem hk)]
  have hG_sum : ∫ w in (1 : ℝ)..W, G w =
      ∑ m ∈ UFin y, ∫ w in (1 : ℝ)..W, (if (m : ℝ) ≤ exp (exp w) then exp w / exp (exp w) else 0) := by
    have hc : ∫ w in (1 : ℝ)..W, G w =
        ∫ w in (1 : ℝ)..W, ∑ m ∈ UFin y, (if (m : ℝ) ≤ exp (exp w) then exp w / exp (exp w) else 0) := by
      refine intervalIntegral.integral_congr fun w hw => ?_
      rw [Set.uIcc_of_le hW] at hw
      unfold G
      rw [UCard_eq_sum_ite (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hw.2)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
    rw [hc, hfin_int]
    intro m _
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hW]
    have hcont : ContinuousOn (fun w : ℝ => exp w / exp (exp w)) (Set.Icc 1 W) :=
      (Real.continuous_exp.div (Real.continuous_exp.comp Real.continuous_exp) fun _ => (Real.exp_pos _).ne').continuousOn
    have h1 : IntegrableOn (fun w : ℝ => exp w / exp (exp w)) (Set.Icc 1 W) volume :=
      hcont.integrableOn_compact isCompact_Icc
    have hm_set : MeasurableSet {w : ℝ | (m : ℝ) ≤ exp (exp w)} :=
      measurableSet_le measurable_const (Real.continuous_exp.comp Real.continuous_exp).measurable
    exact (h1.indicator hm_set).congr (ae_of_all _ fun w => by simp [Set.indicator])
  have hU_sum : ∫ v in a..y, (UCard v : ℝ) / v ^ 2 =
      ∑ m ∈ UFin y, ∫ v in a..y, (if (m : ℝ) ≤ v then (1 : ℝ) / v ^ 2 else 0) := by
    have hc : ∫ v in a..y, (UCard v : ℝ) / v ^ 2 =
        ∫ v in a..y, ∑ m ∈ UFin y, (if (m : ℝ) ≤ v then (1 : ℝ) / v ^ 2 else 0) := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [Set.uIcc_of_le hay] at hv
      rw [UCard_eq_sum_ite hv.2, Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
    rw [hc, hfin_int]
    intro m _
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hay]
    have hcont : ContinuousOn (fun v : ℝ => (1 : ℝ) / v ^ 2) (Set.Icc a y) :=
      continuousOn_const.div (continuousOn_pow 2) fun v hv => pow_ne_zero 2 (by linarith [Real.exp_pos (exp 1), hv.1])
    have h1 : IntegrableOn (fun v : ℝ => (1 : ℝ) / v ^ 2) (Set.Icc a y) volume :=
      hcont.integrableOn_compact isCompact_Icc
    exact (h1.indicator (measurableSet_Ici (a := (m : ℝ)))).congr (ae_of_all _ fun v => by simp [Set.indicator])
  rw [hG_sum, hU_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
  have hm_le_y : (m : ℝ) ≤ y :=
    (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2 : (m : ℝ) ≤ ⌊y⌋₊).trans (Nat.floor_le (Real.exp_pos _).le)
  have hterm_G : ∀ w₀ : ℝ, 1 ≤ w₀ → w₀ ≤ W →
      ∫ w in w₀..W, exp w / exp (exp w) = 1 / exp (exp w₀) - 1 / y := fun w₀ _ hw0 => by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := w₀) (b := W)
      (f := fun w => -(1 / exp (exp w))) (f' := fun w => exp w / exp (exp w))
      (fun w _ => by
        have he : HasDerivAt (fun t => exp (exp t)) (exp (exp w) * exp w) w :=
          (Real.hasDerivAt_exp (exp w)).comp w (Real.hasDerivAt_exp w)
        exact ((he.inv (Real.exp_pos _).ne').neg).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [one_div])
          |>.congr_deriv (by field_simp))
      ((Real.continuous_exp.div (Real.continuous_exp.comp Real.continuous_exp) fun _ => (Real.exp_pos _).ne').intervalIntegrable _ _)
    linarith
  have hterm_U : ∀ v₀ : ℝ, a ≤ v₀ → v₀ ≤ y →
      ∫ v in v₀..y, (1 : ℝ) / v ^ 2 = 1 / v₀ - 1 / y := fun v₀ hv0 hvy => by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := v₀) (b := y)
      (f := fun v => -(1 / v)) (f' := fun v => (1 : ℝ) / v ^ 2)
      (fun v hv => by
        rw [Set.uIcc_of_le hvy] at hv
        have hv_ne : v ≠ 0 := by linarith [Real.exp_pos (exp 1), hv.1]
        exact ((hasDerivAt_inv hv_ne).neg).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [one_div])
          |>.congr_deriv (by ring))
      ((continuousOn_const.div (continuousOn_pow 2) fun v hv => pow_ne_zero 2 (by linarith [Real.exp_pos (exp 1), hv.1])).intervalIntegrable_of_Icc hvy)
    linarith
  by_cases hma : (m : ℝ) ≤ a
  · have hL : ∫ w in (1 : ℝ)..W, (if (m : ℝ) ≤ exp (exp w) then exp w / exp (exp w) else 0) =
        1 / a - 1 / y := by
      have hL_eq : ∫ w in (1 : ℝ)..W, (if (m : ℝ) ≤ exp (exp w) then exp w / exp (exp w) else 0) =
          ∫ w in (1 : ℝ)..W, exp w / exp (exp w) :=
        intervalIntegral.integral_congr fun w hw => by
          rw [Set.uIcc_of_le hW] at hw
          exact ite_eq_left (hma.trans (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hw.1)))
      rw [hL_eq]; simpa [a] using hterm_G 1 le_rfl hW
    have hR : ∫ v in a..y, (if (m : ℝ) ≤ v then (1 : ℝ) / v ^ 2 else 0) = 1 / a - 1 / y := by
      have hR_eq : ∫ v in a..y, (if (m : ℝ) ≤ v then (1 : ℝ) / v ^ 2 else 0) =
          ∫ v in a..y, (1 : ℝ) / v ^ 2 :=
        intervalIntegral.integral_congr fun v hv => by
          rw [Set.uIcc_of_le hay] at hv; exact ite_eq_left (hma.trans hv.1)
      rw [hR_eq]; simpa using hterm_U a le_rfl hay
    rw [hL, hR]
  · push Not at hma
    set w₀ := log (log (m : ℝ))
    have hlogm_gt : exp 1 < log (m : ℝ) := (Real.lt_log_iff_exp_lt hm_pos).mpr hma
    have hw0_ge1 : 1 ≤ w₀ := ((Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos 1])).mpr hlogm_gt).le
    have hw0_leW : w₀ ≤ W := by
      dsimp [w₀]
      have h1 : log (m : ℝ) ≤ exp W := by
        rw [← Real.log_exp (exp W)]; exact Real.log_le_log hm_pos hm_le_y
      rw [← Real.log_exp W]; exact Real.log_le_log (by linarith [Real.exp_pos 1]) h1
    have hexpw0 : exp (exp w₀) = (m : ℝ) := by
      dsimp [w₀]; rw [Real.exp_log (by linarith [Real.exp_pos 1]), Real.exp_log hm_pos]
    have hL : ∫ w in (1 : ℝ)..W, (if (m : ℝ) ≤ exp (exp w) then exp w / exp (exp w) else 0) =
        1 / (m : ℝ) - 1 / y := by
      have hc1 : IntervalIntegrable (fun w : ℝ => if (m : ℝ) ≤ exp (exp w) then exp w / exp (exp w) else 0) volume 1 w₀ := by
        refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
        rw [Filter.EventuallyEq, ae_restrict_iff' (by rw [Set.uIoc_of_le hw0_ge1]; exact measurableSet_Ioc)]
        have hne : ∀ᵐ w ∂volume, w ≠ w₀ := by rw [ae_iff]; simp
        filter_upwards [hne] with w hw hmem
        rw [Set.uIoc_of_le hw0_ge1] at hmem
        have hlt : exp (exp w) < (m : ℝ) := by
          rw [← hexpw0]; exact Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr (lt_of_le_of_ne hmem.2 hw))
        exact (ite_eq_right (not_le.mpr hlt)).symm
      have hc2 : IntervalIntegrable (fun w : ℝ => if (m : ℝ) ≤ exp (exp w) then exp w / exp (exp w) else 0) volume w₀ W := by
        refine ((Real.continuous_exp.div (Real.continuous_exp.comp Real.continuous_exp) fun _ => (Real.exp_pos _).ne').intervalIntegrable w₀ W).congr fun w hw => ?_
        rw [Set.uIoc_of_le hw0_leW] at hw
        exact (ite_eq_left (by rw [← hexpw0]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hw.1.le))).symm
      rw [← intervalIntegral.integral_add_adjacent_intervals hc1 hc2]
      have hz : ∫ w in (1 : ℝ)..w₀, (if (m : ℝ) ≤ exp (exp w) then exp w / exp (exp w) else 0) = 0 := by
        calc ∫ w in (1 : ℝ)..w₀, (if (m : ℝ) ≤ exp (exp w) then exp w / exp (exp w) else 0)
            = ∫ _w in (1 : ℝ)..w₀, (0 : ℝ) := by
              refine intervalIntegral.integral_congr_ae ?_
              have hne : ∀ᵐ w ∂volume, w ≠ w₀ := by rw [ae_iff]; simp
              filter_upwards [hne] with w hw hmem
              rw [Set.uIoc_of_le hw0_ge1] at hmem
              exact ite_eq_right (not_le.mpr (by rw [← hexpw0]; exact Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr (lt_of_le_of_ne hmem.2 hw))))
          _ = 0 := by simp
      have hp : ∫ w in w₀..W, (if (m : ℝ) ≤ exp (exp w) then exp w / exp (exp w) else 0) = 1 / (m : ℝ) - 1 / y := by
        have hp_eq : ∫ w in w₀..W, (if (m : ℝ) ≤ exp (exp w) then exp w / exp (exp w) else 0) =
            ∫ w in w₀..W, exp w / exp (exp w) :=
          intervalIntegral.integral_congr fun w hw => by
            rw [Set.uIcc_of_le hw0_leW] at hw
            exact ite_eq_left (by rw [← hexpw0]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hw.1))
        rw [hp_eq, hterm_G w₀ hw0_ge1 hw0_leW, hexpw0]
      rw [hz, zero_add, hp]
    have hR : ∫ v in a..y, (if (m : ℝ) ≤ v then (1 : ℝ) / v ^ 2 else 0) = 1 / (m : ℝ) - 1 / y := by
      have hc1 : IntervalIntegrable (fun v : ℝ => if (m : ℝ) ≤ v then (1 : ℝ) / v ^ 2 else 0) volume a m := by
        refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
        rw [Filter.EventuallyEq, ae_restrict_iff' (by rw [Set.uIoc_of_le hma.le]; exact measurableSet_Ioc)]
        have hne : ∀ᵐ v ∂volume, v ≠ (m : ℝ) := by rw [ae_iff]; simp
        filter_upwards [hne] with v hv hmem
        rw [Set.uIoc_of_le hma.le] at hmem
        exact (ite_eq_right (not_le.mpr (lt_of_le_of_ne hmem.2 hv))).symm
      have hc2 : IntervalIntegrable (fun v : ℝ => if (m : ℝ) ≤ v then (1 : ℝ) / v ^ 2 else 0) volume m y := by
        have hci : IntervalIntegrable (fun v : ℝ => (1 : ℝ) / v ^ 2) volume m y :=
          (continuousOn_const.div (continuousOn_pow 2) fun v hv => pow_ne_zero 2 (by linarith [hv.1])).intervalIntegrable_of_Icc hm_le_y
        refine hci.congr fun v hv => ?_
        rw [Set.uIoc_of_le hm_le_y] at hv; exact (ite_eq_left hv.1.le).symm
      rw [← intervalIntegral.integral_add_adjacent_intervals hc1 hc2]
      have hz : ∫ v in a..(m : ℝ), (if (m : ℝ) ≤ v then (1 : ℝ) / v ^ 2 else 0) = 0 := by
        calc ∫ v in a..(m : ℝ), (if (m : ℝ) ≤ v then (1 : ℝ) / v ^ 2 else 0)
            = ∫ _v in a..(m : ℝ), (0 : ℝ) := by
              refine intervalIntegral.integral_congr_ae ?_
              have hne : ∀ᵐ v ∂volume, v ≠ (m : ℝ) := by rw [ae_iff]; simp
              filter_upwards [hne] with v hv hmem
              rw [Set.uIoc_of_le hma.le] at hmem
              exact ite_eq_right (not_le.mpr (lt_of_le_of_ne hmem.2 hv))
          _ = 0 := by simp
      have hp : ∫ v in (m : ℝ)..y, (if (m : ℝ) ≤ v then (1 : ℝ) / v ^ 2 else 0) = 1 / (m : ℝ) - 1 / y := by
        have hp_eq : ∫ v in (m : ℝ)..y, (if (m : ℝ) ≤ v then (1 : ℝ) / v ^ 2 else 0) =
            ∫ v in (m : ℝ)..y, (1 : ℝ) / v ^ 2 :=
          intervalIntegral.integral_congr fun v hv => by
            rw [Set.uIcc_of_le hm_le_y] at hv; exact ite_eq_left hv.1
        rw [hp_eq, hterm_U (m : ℝ) hma.le hm_le_y]
      rw [hz, zero_add, hp]
    rw [hL, hR]

/-- Master recursion for `G` (for `z ≥ exp 1 + 1/2`). -/
lemma G_ge_c0_IG {c₀ z : ℝ} (hc₀ : 0 < c₀) (hz : exp 1 + 1 / 2 ≤ z)
    (hxy : exp (1.38 * exp (z - 1 / 2) + 97) ≤ c₀ * exp (exp z) / exp z)
    (hpi : ∀ m ∈ UFin (exp (z - 1 / 2)),
      c₀ * (exp (exp z) / m) / exp z ≤ (Nat.primeCounting ⌊exp (exp z) / m⌋₊ : ℝ)) :
    c₀ * IG (log (z - 1 / 2)) ≤ G z := by
  set x := exp (exp z)
  set y := exp (z - 1 / 2)
  set W := log (z - 1 / 2)
  have hx_gt_e : exp 1 < x := Real.exp_lt_exp.mpr (by linarith [Real.add_one_le_exp z, Real.exp_one_gt_d9])
  have hlogx : log x = exp z := Real.log_exp _
  have hW_ge1 : 1 ≤ W := (Real.le_log_iff_exp_le (by linarith [Real.exp_pos 1])).mpr (by linarith)
  have hy_ge_ee : exp (exp 1) ≤ y := Real.exp_le_exp.mpr (by linarith)
  have hy_ge1 : 1 ≤ y := le_trans (Real.one_le_exp (Real.exp_pos 1).le) hy_ge_ee
  have hexpW : exp (exp W) = y := by
    dsimp [W, y]; rw [Real.exp_log (by linarith [Real.exp_pos 1])]
  have h6C := lemma_6C_gen hc₀ hy_ge1 hx_gt_e (by rwa [hlogx]) (by simpa [hlogx] using hpi)
  have hint_split : ∫ v in (1 : ℝ)..y, (UCard v : ℝ) / v ^ 2 =
      (∫ v in (1 : ℝ)..exp (exp 1), (UCard v : ℝ) / v ^ 2) +
      (∫ v in exp (exp 1)..y, (UCard v : ℝ) / v ^ 2) := by
    have hcont : ∀ a b : ℝ, 1 ≤ a → a ≤ b →
        IntervalIntegrable (fun v : ℝ => (UCard v : ℝ) / v ^ 2) volume a b := fun a b ha hab => by
      have h := UCard_intervalIntegrable_mul hab (g := fun v : ℝ => (1 : ℝ) / v ^ 2)
        (continuousOn_const.div (continuousOn_pow 2) fun v hv => pow_ne_zero 2 (by linarith [ha, hv.1]))
      exact h.congr fun v _ => by ring
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hcont 1 (exp (exp 1)) le_rfl (Real.one_le_exp (Real.exp_pos 1).le))
      (hcont (exp (exp 1)) y (Real.one_le_exp (Real.exp_pos 1).le) hy_ge_ee)).symm
  have hIG_le : IG W ≤ ∫ v in (1 : ℝ)..y, (UCard v : ℝ) / v ^ 2 := by
    unfold IG
    rw [hint_split, integral_G_eq hW_ge1, hexpW]
    linarith [base_integral_ge_220]
  rw [hlogx] at h6C
  have hfac_pos : 0 < exp z / x := by positivity
  calc c₀ * IG W ≤ c₀ * ∫ v in (1 : ℝ)..y, (UCard v : ℝ) / v ^ 2 :=
        mul_le_mul_of_nonneg_left hIG_le hc₀.le
    _ = (exp z / x) * (c₀ * (x / exp z) * ∫ v in (1 : ℝ)..y, (UCard v : ℝ) / v ^ 2) := by
        have hx0 : x ≠ 0 := (Real.exp_pos _).ne'
        have he0 : exp z ≠ 0 := (Real.exp_pos _).ne'
        field_simp
    _ ≤ (exp z / x) * (UCard x : ℝ) := mul_le_mul_of_nonneg_left h6C hfac_pos.le
    _ = G z := rfl

private lemma boundary_ineq_65 {z : ℝ} (hz : 6.5 ≤ z) :
    1.38 * exp (z - 1 / 2) + 97 + z + 0.1 ≤ exp z := by
  have he_gt : (2.71828 : ℝ) < exp 1 := by linarith [Real.exp_one_gt_d9]
  have hhalf : (1.648 : ℝ) ≤ exp (1 / 2 : ℝ) := by
    have hsq : exp (1 / 2 : ℝ) * exp (1 / 2 : ℝ) = exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hfac : 1.38 * exp (z - 1 / 2) ≤ 0.838 * exp z := by
    have hsplit : exp z = exp (z - 1 / 2) * exp (1 / 2 : ℝ) := by rw [← Real.exp_add]; congr 1; ring
    have hpos : 0 < exp (z - 1 / 2) := Real.exp_pos _
    have hmul : 1.38 ≤ 0.838 * exp (1 / 2 : ℝ) := by linarith
    rw [hsplit]; nlinarith
  have hexp65 : (664 : ℝ) ≤ exp 6.5 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.718) (by linarith : (2.718 : ℝ) ≤ exp 1) 6
    rw [← Real.exp_nat_mul] at h; norm_num at h
    have hmul : exp 6.5 = exp 6 * exp (1 / 2 : ℝ) := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hdiff : z + 97.1 ≤ 0.162 * exp z := by
    have h1 : 0.162 * exp 6.5 ≥ 6.5 + 97.1 := by linarith
    have h2 : z - 6.5 ≤ 0.162 * (exp z - exp 6.5) := by
      have h3 := Real.add_one_le_exp (z - 6.5)
      have h4 : exp z = exp 6.5 * exp (z - 6.5) := by rw [← Real.exp_add]; congr 1; ring
      nlinarith
    linarith
  linarith

private lemma log_092_ge : (-0.1 : ℝ) ≤ log (0.92 : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (x := (1 : ℝ) / 0.92) (by norm_num)
  rw [Real.log_div one_ne_zero (by norm_num), Real.log_one] at h
  linarith

/-- Chebyshev-based recursion on `[6.5, ∞)`: `0.92 * IG (log (z - 1/2)) ≤ G z`. -/
theorem G_ge_092_IG {z : ℝ} (hz : 6.5 ≤ z) :
    (0.92 : ℝ) * IG (log (z - 1 / 2)) ≤ G z := by
  have hz' : exp 1 + 1 / 2 ≤ z := by linarith [Real.exp_one_lt_d9]
  refine G_ge_c0_IG (by norm_num) hz' ?_ ?_
  · have hb := boundary_ineq_65 hz
    have hlog : exp (-0.1 : ℝ) ≤ 0.92 := (Real.le_log_iff_exp_le (by norm_num)).mp log_092_ge
    calc exp (1.38 * exp (z - 1 / 2) + 97)
        ≤ exp (exp z - z - 0.1) := Real.exp_le_exp.mpr (by linarith)
      _ = exp (-0.1 : ℝ) * exp (exp z) / exp z := by
          rw [show exp z - z - 0.1 = -0.1 + exp z - z by ring, Real.exp_sub, Real.exp_add]
      _ ≤ 0.92 * exp (exp z) / exp z := by gcongr
  · intro m hm
    have hU := (Finset.mem_filter.mp hm).2
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hU.1
    have hm_le : (m : ℝ) ≤ exp (z - 1 / 2) :=
      (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2 : (m : ℝ) ≤ ⌊exp (z - 1 / 2)⌋₊).trans
        (Nat.floor_le (Real.exp_pos _).le)
    have harg : (10 : ℝ) ^ 8 ≤ exp (exp z) / m := by
      have hexp6 : (402 : ℝ) ≤ exp 6 := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.718) (by linarith [Real.exp_one_gt_d9] : (2.718 : ℝ) ≤ exp 1) 6
        rw [← Real.exp_nat_mul] at h; norm_num at h; linarith
      have hexp20 : (10 : ℝ) ^ 8 ≤ exp 20 := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) (by linarith [Real.exp_one_gt_d9] : (2.7 : ℝ) ≤ exp 1) 20
        rw [← Real.exp_nat_mul] at h; norm_num at h; linarith
      have hsub20 : 20 ≤ exp z - z + 1 / 2 := by
        have h1 : z - 6 ≤ exp z - exp 6 := by
          have h2 := Real.add_one_le_exp (z - 6)
          have h3 : exp z = exp 6 * exp (z - 6) := by rw [← Real.exp_add]; congr 1; ring
          nlinarith
        linarith
      calc (10 : ℝ) ^ 8 ≤ exp 20 := hexp20
        _ ≤ exp (exp z - z + 1 / 2) := Real.exp_le_exp.mpr hsub20
        _ = exp (exp z) / exp (z - 1 / 2) := by rw [← Real.exp_sub]; congr 1; ring
        _ ≤ exp (exp z) / m := by gcongr
    have hpi := pi_ge_chebyshev_092 harg
    have hlog_le : log (exp (exp z) / m) ≤ exp z := by
      calc log (exp (exp z) / m) ≤ log (exp (exp z)) :=
            Real.log_le_log (by positivity) (div_le_self (Real.exp_pos _).le (Nat.one_le_cast.mpr hU.1))
        _ = exp z := Real.log_exp _
    have hlog_pos : 0 < log (exp (exp z) / m) := Real.log_pos (by linarith)
    calc (0.92 : ℝ) * (exp (exp z) / m) / exp z
        ≤ 0.92 * (exp (exp z) / m) / log (exp (exp z) / m) :=
          div_le_div_of_nonneg_left (by positivity) hlog_pos hlog_le
      _ ≤ (Nat.primeCounting ⌊exp (exp z) / m⌋₊ : ℝ) := hpi

/-- Effective-PNT recursion on `[40, ∞)`: `IG (log (z - 1/2)) ≤ G z`. -/
theorem G_ge_IG {z : ℝ} (hz : 40 ≤ z) :
    IG (log (z - 1 / 2)) ≤ G z := by
  have hz' : exp 1 + 1 / 2 ≤ z := by linarith [Real.exp_one_lt_d9]
  simpa using G_ge_c0_IG (c₀ := 1) (by norm_num) hz'
    (by
      have hb := boundary_ineq_65 (by linarith : 6.5 ≤ z)
      calc exp (1.38 * exp (z - 1 / 2) + 97)
          ≤ exp (exp z - z) := Real.exp_le_exp.mpr (by linarith)
        _ = 1 * exp (exp z) / exp z := by rw [Real.exp_sub, one_mul])
    (by
      intro m hm
      have hU := (Finset.mem_filter.mp hm).2
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hU.1
      have hm_le : (m : ℝ) ≤ exp (z - 1 / 2) :=
        (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2 : (m : ℝ) ≤ ⌊exp (z - 1 / 2)⌋₊).trans
          (Nat.floor_le (Real.exp_pos _).le)
      have harg : exp ((10 : ℝ) ^ 16 + 2) ≤ exp (exp z) / m := by
        have hexp40 : (2 : ℝ) * ((10 : ℝ) ^ 16 + 2) ≤ exp 40 := by
          have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) (by linarith [Real.exp_one_gt_d9] : (2.7 : ℝ) ≤ exp 1) 40
          rw [← Real.exp_nat_mul] at h; norm_num at h; linarith
        have hsub : (10 : ℝ) ^ 16 + 2 ≤ exp z - z + 1 / 2 := by
          have h1 : z ≤ 0.5 * exp z := by
            have h2 := Real.add_one_le_exp (z - 40)
            have h3 : exp z = exp 40 * exp (z - 40) := by rw [← Real.exp_add]; congr 1; ring
            nlinarith
          have h4 : exp 40 ≤ exp z := Real.exp_le_exp.mpr hz
          linarith
        calc exp ((10 : ℝ) ^ 16 + 2) ≤ exp (exp z - z + 1 / 2) := Real.exp_le_exp.mpr hsub
          _ = exp (exp z) / exp (z - 1 / 2) := by rw [← Real.exp_sub]; congr 1; ring
          _ ≤ exp (exp z) / m := by gcongr
      have hpi := pi_ge_div_log_explicit harg
      have hlog_le : log (exp (exp z) / m) ≤ exp z := by
        calc log (exp (exp z) / m) ≤ log (exp (exp z)) :=
              Real.log_le_log (by positivity) (div_le_self (Real.exp_pos _).le (Nat.one_le_cast.mpr hU.1))
          _ = exp z := Real.log_exp _
      have hlog_pos : 0 < log (exp (exp z) / m) :=
        Real.log_pos (lt_of_lt_of_le (by linarith [Real.add_one_le_exp ((10 : ℝ) ^ 16 + 2)]) harg)
      calc 1 * (exp (exp z) / m) / exp z
          ≤ (exp (exp z) / m) / log (exp (exp z) / m) := by
            rw [one_mul]; exact div_le_div_of_nonneg_left (by positivity) hlog_pos hlog_le
        _ ≤ (Nat.primeCounting ⌊exp (exp z) / m⌋₊ : ℝ) := hpi)

/-! ## Section 3b: Exact Small-`x` Certificates on `[15.15, 12497]` -/

private lemma log_nat_ge_of_pow2 {n k : ℕ} {t b : ℝ}
    (hk : (2 : ℝ) ^ k < (n : ℝ)) (ht0 : 0 < t) (ht1 : t ≤ 1 / 2)
    (ht_eq : t = ((n : ℝ) - (2 : ℝ) ^ k) / ((n : ℝ) + (2 : ℝ) ^ k))
    (hb : b ≤ (k : ℝ) * 0.69314718 + 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7)) :
    b ≤ log (n : ℝ) := by
  have hrat : (1 + t) / (1 - t) = (n : ℝ) / (2 : ℝ) ^ k := by
    rw [ht_eq]
    have hpos : (n : ℝ) + (2 : ℝ) ^ k ≠ 0 := (by linarith [pow_pos (by norm_num : (0 : ℝ) < 2) k] : 0 < (n : ℝ) + (2 : ℝ) ^ k).ne'
    have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp; ring
  have hlb := (log_one_add_div_one_sub_bounds ht0 ht1).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hk.le
  rw [hrat, Real.log_div hn_pos.ne' (by positivity), Real.log_pow] at hlb
  have hlog2 := Real.log_two_gt_d9
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

private lemma getD_append_left {A B : List ℕ} {i : ℕ} (hi : i < A.length) :
    (A ++ B).getD i 0 = A.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma getD_append_right {A B : List ℕ} {i : ℕ} (hi : A.length ≤ i) :
    (A ++ B).getD i 0 = B.getD (i - A.length) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private lemma pChunk_lengths :
    pChunk0.length = 100 ∧ pChunk1.length = 100 ∧ pChunk2.length = 100 ∧ pChunk3.length = 100 ∧
    pChunk4.length = 100 ∧ pChunk5.length = 100 ∧ pChunk6.length = 100 ∧ pChunk7.length = 100 ∧
    pChunk8.length = 100 ∧ pChunk9.length = 100 ∧ pChunk10.length = 100 ∧ pChunk11.length = 100 ∧
    pChunk12.length = 100 ∧ pChunk13.length = 100 ∧ pChunk14.length = 92 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide⟩

private lemma allPrimes15_getD_c0 (off : ℕ) (hoff : off < 100) :
    allPrimes15.getD (0 + off) 0 = pChunk0.getD off 0 := by
  have ⟨h0,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := pChunk_lengths
  rw [zero_add]
  unfold allPrimes15; simp only [List.append_assoc]
  exact getD_append_left (by omega)

private lemma allPrimes15_getD_c1 (off : ℕ) (hoff : off < 100) :
    allPrimes15.getD (100 + off) 0 = pChunk1.getD off 0 := by
  have ⟨h0, h1, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := pChunk_lengths
  have hl : (pChunk0).length = 100 := by simp only [h0]
  have hre : allPrimes15 = (pChunk0) ++ (pChunk1 ++ (pChunk2 ++ pChunk3 ++ pChunk4 ++ pChunk5 ++ pChunk6 ++ pChunk7 ++ pChunk8 ++ pChunk9 ++ pChunk10 ++ pChunk11 ++ pChunk12 ++ pChunk13 ++ pChunk14)) := by
    unfold allPrimes15; simp only [List.append_assoc]
  rw [hre, getD_append_right (by omega), hl, Nat.add_sub_cancel_left, getD_append_left (by omega)]

private lemma allPrimes15_getD_c2 (off : ℕ) (hoff : off < 100) :
    allPrimes15.getD (200 + off) 0 = pChunk2.getD off 0 := by
  have ⟨h0, h1, h2, _, _, _, _, _, _, _, _, _, _, _, _⟩ := pChunk_lengths
  have hl : (pChunk0 ++ pChunk1).length = 200 := by simp only [List.length_append, h0, h1]
  have hre : allPrimes15 = (pChunk0 ++ pChunk1) ++ (pChunk2 ++ (pChunk3 ++ pChunk4 ++ pChunk5 ++ pChunk6 ++ pChunk7 ++ pChunk8 ++ pChunk9 ++ pChunk10 ++ pChunk11 ++ pChunk12 ++ pChunk13 ++ pChunk14)) := by
    unfold allPrimes15; simp only [List.append_assoc]
  rw [hre, getD_append_right (by omega), hl, Nat.add_sub_cancel_left, getD_append_left (by omega)]

private lemma allPrimes15_getD_c3 (off : ℕ) (hoff : off < 100) :
    allPrimes15.getD (300 + off) 0 = pChunk3.getD off 0 := by
  have ⟨h0, h1, h2, h3, _, _, _, _, _, _, _, _, _, _, _⟩ := pChunk_lengths
  have hl : (pChunk0 ++ pChunk1 ++ pChunk2).length = 300 := by simp only [List.length_append, h0, h1, h2]
  have hre : allPrimes15 = (pChunk0 ++ pChunk1 ++ pChunk2) ++ (pChunk3 ++ (pChunk4 ++ pChunk5 ++ pChunk6 ++ pChunk7 ++ pChunk8 ++ pChunk9 ++ pChunk10 ++ pChunk11 ++ pChunk12 ++ pChunk13 ++ pChunk14)) := by
    unfold allPrimes15; simp only [List.append_assoc]
  rw [hre, getD_append_right (by omega), hl, Nat.add_sub_cancel_left, getD_append_left (by omega)]

private lemma allPrimes15_getD_c4 (off : ℕ) (hoff : off < 100) :
    allPrimes15.getD (400 + off) 0 = pChunk4.getD off 0 := by
  have ⟨h0, h1, h2, h3, h4, _, _, _, _, _, _, _, _, _, _⟩ := pChunk_lengths
  have hl : (pChunk0 ++ pChunk1 ++ pChunk2 ++ pChunk3).length = 400 := by simp only [List.length_append, h0, h1, h2, h3]
  have hre : allPrimes15 = (pChunk0 ++ pChunk1 ++ pChunk2 ++ pChunk3) ++ (pChunk4 ++ (pChunk5 ++ pChunk6 ++ pChunk7 ++ pChunk8 ++ pChunk9 ++ pChunk10 ++ pChunk11 ++ pChunk12 ++ pChunk13 ++ pChunk14)) := by
    unfold allPrimes15; simp only [List.append_assoc]
  rw [hre, getD_append_right (by omega), hl, Nat.add_sub_cancel_left, getD_append_left (by omega)]

private lemma allPrimes15_getD_c6 (off : ℕ) (hoff : off < 100) :
    allPrimes15.getD (600 + off) 0 = pChunk6.getD off 0 := by
  have ⟨h0, h1, h2, h3, h4, h5, h6, _, _, _, _, _, _, _, _⟩ := pChunk_lengths
  have hl : (pChunk0 ++ pChunk1 ++ pChunk2 ++ pChunk3 ++ pChunk4 ++ pChunk5).length = 600 := by simp only [List.length_append, h0, h1, h2, h3, h4, h5]
  have hre : allPrimes15 = (pChunk0 ++ pChunk1 ++ pChunk2 ++ pChunk3 ++ pChunk4 ++ pChunk5) ++ (pChunk6 ++ (pChunk7 ++ pChunk8 ++ pChunk9 ++ pChunk10 ++ pChunk11 ++ pChunk12 ++ pChunk13 ++ pChunk14)) := by
    unfold allPrimes15; simp only [List.append_assoc]
  rw [hre, getD_append_right (by omega), hl, Nat.add_sub_cancel_left, getD_append_left (by omega)]

private lemma allPrimes15_getD_c8 (off : ℕ) (hoff : off < 100) :
    allPrimes15.getD (800 + off) 0 = pChunk8.getD off 0 := by
  have ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _, _, _⟩ := pChunk_lengths
  have hl : (pChunk0 ++ pChunk1 ++ pChunk2 ++ pChunk3 ++ pChunk4 ++ pChunk5 ++ pChunk6 ++ pChunk7).length = 800 := by simp only [List.length_append, h0, h1, h2, h3, h4, h5, h6, h7]
  have hre : allPrimes15 = (pChunk0 ++ pChunk1 ++ pChunk2 ++ pChunk3 ++ pChunk4 ++ pChunk5 ++ pChunk6 ++ pChunk7) ++ (pChunk8 ++ (pChunk9 ++ pChunk10 ++ pChunk11 ++ pChunk12 ++ pChunk13 ++ pChunk14)) := by
    unfold allPrimes15; simp only [List.append_assoc]
  rw [hre, getD_append_right (by omega), hl, Nat.add_sub_cancel_left, getD_append_left (by omega)]

private lemma allPrimes15_getD_c11 (off : ℕ) (hoff : off < 100) :
    allPrimes15.getD (1100 + off) 0 = pChunk11.getD off 0 := by
  have ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _, _, _⟩ := pChunk_lengths
  have hl : (pChunk0 ++ pChunk1 ++ pChunk2 ++ pChunk3 ++ pChunk4 ++ pChunk5 ++ pChunk6 ++ pChunk7 ++ pChunk8 ++ pChunk9 ++ pChunk10).length = 1100 := by simp only [List.length_append, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  have hre : allPrimes15 = (pChunk0 ++ pChunk1 ++ pChunk2 ++ pChunk3 ++ pChunk4 ++ pChunk5 ++ pChunk6 ++ pChunk7 ++ pChunk8 ++ pChunk9 ++ pChunk10) ++ (pChunk11 ++ (pChunk12 ++ pChunk13 ++ pChunk14)) := by
    unfold allPrimes15; simp only [List.append_assoc]
  rw [hre, getD_append_right (by omega), hl, Nat.add_sub_cancel_left, getD_append_left (by omega)]

private lemma pi_ge_of_chunk0 (off n : ℕ) (hoff : off < 100) (hval : pChunk0.getD off 0 ≤ n) :
    0 + off + 1 ≤ Nat.primeCounting n := by
  refine pi_ge_of_cert n (0 + off + 1) (by omega) (by omega) ?_
  have hidx : allPrimes15[0 + off + 1 - 1]'(by rw [allPrimes15_length]; omega) = pChunk0.getD off 0 := by
    rw [List.getElem_eq_getD 0, show 0 + off + 1 - 1 = 0 + off by omega]
    exact allPrimes15_getD_c0 off hoff
  exact (le_of_eq hidx).trans hval

private lemma pi_ge_of_chunk1 (off n : ℕ) (hoff : off < 100) (hval : pChunk1.getD off 0 ≤ n) :
    100 + off + 1 ≤ Nat.primeCounting n := by
  refine pi_ge_of_cert n (100 + off + 1) (by omega) (by omega) ?_
  have hidx : allPrimes15[100 + off + 1 - 1]'(by rw [allPrimes15_length]; omega) = pChunk1.getD off 0 := by
    rw [List.getElem_eq_getD 0, show 100 + off + 1 - 1 = 100 + off by omega]
    exact allPrimes15_getD_c1 off hoff
  exact (le_of_eq hidx).trans hval

private lemma pi_ge_of_chunk2 (off n : ℕ) (hoff : off < 100) (hval : pChunk2.getD off 0 ≤ n) :
    200 + off + 1 ≤ Nat.primeCounting n := by
  refine pi_ge_of_cert n (200 + off + 1) (by omega) (by omega) ?_
  have hidx : allPrimes15[200 + off + 1 - 1]'(by rw [allPrimes15_length]; omega) = pChunk2.getD off 0 := by
    rw [List.getElem_eq_getD 0, show 200 + off + 1 - 1 = 200 + off by omega]
    exact allPrimes15_getD_c2 off hoff
  exact (le_of_eq hidx).trans hval

private lemma pi_ge_of_chunk3 (off n : ℕ) (hoff : off < 100) (hval : pChunk3.getD off 0 ≤ n) :
    300 + off + 1 ≤ Nat.primeCounting n := by
  refine pi_ge_of_cert n (300 + off + 1) (by omega) (by omega) ?_
  have hidx : allPrimes15[300 + off + 1 - 1]'(by rw [allPrimes15_length]; omega) = pChunk3.getD off 0 := by
    rw [List.getElem_eq_getD 0, show 300 + off + 1 - 1 = 300 + off by omega]
    exact allPrimes15_getD_c3 off hoff
  exact (le_of_eq hidx).trans hval

private lemma pi_ge_of_chunk4 (off n : ℕ) (hoff : off < 100) (hval : pChunk4.getD off 0 ≤ n) :
    400 + off + 1 ≤ Nat.primeCounting n := by
  refine pi_ge_of_cert n (400 + off + 1) (by omega) (by omega) ?_
  have hidx : allPrimes15[400 + off + 1 - 1]'(by rw [allPrimes15_length]; omega) = pChunk4.getD off 0 := by
    rw [List.getElem_eq_getD 0, show 400 + off + 1 - 1 = 400 + off by omega]
    exact allPrimes15_getD_c4 off hoff
  exact (le_of_eq hidx).trans hval

private lemma pi_ge_of_chunk6 (off n : ℕ) (hoff : off < 100) (hval : pChunk6.getD off 0 ≤ n) :
    600 + off + 1 ≤ Nat.primeCounting n := by
  refine pi_ge_of_cert n (600 + off + 1) (by omega) (by omega) ?_
  have hidx : allPrimes15[600 + off + 1 - 1]'(by rw [allPrimes15_length]; omega) = pChunk6.getD off 0 := by
    rw [List.getElem_eq_getD 0, show 600 + off + 1 - 1 = 600 + off by omega]
    exact allPrimes15_getD_c6 off hoff
  exact (le_of_eq hidx).trans hval

private lemma pi_ge_of_chunk8 (off n : ℕ) (hoff : off < 100) (hval : pChunk8.getD off 0 ≤ n) :
    800 + off + 1 ≤ Nat.primeCounting n := by
  refine pi_ge_of_cert n (800 + off + 1) (by omega) (by omega) ?_
  have hidx : allPrimes15[800 + off + 1 - 1]'(by rw [allPrimes15_length]; omega) = pChunk8.getD off 0 := by
    rw [List.getElem_eq_getD 0, show 800 + off + 1 - 1 = 800 + off by omega]
    exact allPrimes15_getD_c8 off hoff
  exact (le_of_eq hidx).trans hval

private lemma pi_ge_of_chunk11 (off n : ℕ) (hoff : off < 100) (hval : pChunk11.getD off 0 ≤ n) :
    1100 + off + 1 ≤ Nat.primeCounting n := by
  refine pi_ge_of_cert n (1100 + off + 1) (by omega) (by omega) ?_
  have hidx : allPrimes15[1100 + off + 1 - 1]'(by rw [allPrimes15_length]; omega) = pChunk11.getD off 0 := by
    rw [List.getElem_eq_getD 0, show 1100 + off + 1 - 1 = 1100 + off by omega]
    exact allPrimes15_getD_c11 off hoff
  exact (le_of_eq hidx).trans hval

private lemma G_eq_log_div_mul (z : ℝ) : G z = log (exp (exp z)) / exp (exp z) * (UCard (exp (exp z)) : ℝ) := by
  unfold G; rw [Real.log_exp]

private lemma G_ge_2_of_U100_seg {lo hi cnt : ℕ} {b z : ℝ}
    (hlo_pos : 1 ≤ lo) (hhi_pos : 1 ≤ hi)
    (hcnt : cnt ≤ (U100List.filter (fun m : ℕ => decide (m ≤ lo))).length)
    (hblog : b ≤ log (lo : ℝ))
    (hnum : 2 * (hi : ℝ) ≤ (cnt : ℝ) * b)
    (hlo : (lo : ℝ) ≤ exp (exp z)) (hhi : exp (exp z) ≤ (hi : ℝ)) :
    (2 : ℝ) ≤ G z := by
  rw [G_eq_log_div_mul]
  set x := exp (exp z)
  have hx_pos : 0 < x := by positivity
  have hU_ge : (cnt : ℝ) ≤ (UCard x : ℝ) := by
    have h1 : (U100List.filter (fun (m : ℕ) => decide (m ≤ lo))).length ≤
        (U100List.filter (fun (m : ℕ) => decide ((m : ℝ) ≤ x))).length := by
      have hsub : ∀ (l : List ℕ), (l.filter fun (m : ℕ) => decide (m ≤ lo)).length ≤
          (l.filter fun (m : ℕ) => decide ((m : ℝ) ≤ x)).length := by
        intro l; induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.filter_cons]
          by_cases ha : a ≤ lo
          · have ha' : (a : ℝ) ≤ x := (by exact_mod_cast ha : (a : ℝ) ≤ lo).trans hlo
            simp [ha, ha']
            exact ih
          · by_cases ha' : (a : ℝ) ≤ x
            · simp [ha, ha']; exact ih.trans (Nat.le_succ _)
            · simp [ha, ha']; exact ih
      exact hsub U100List
    exact_mod_cast (hcnt.trans (h1.trans (U100_count_le_UCard x)))
  have hhi_rpos : (0 : ℝ) < hi := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hhi_pos)
  have hlog_ge : b ≤ log x := hblog.trans (Real.log_le_log (by exact_mod_cast hlo_pos) hlo)
  have hcnt_pos : (0 : ℝ) < cnt := by
    by_contra h; push Not at h
    have hz : (cnt : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [hz, zero_mul] at hnum
    linarith [hhi_rpos]
  have hb_nn : 0 ≤ b := by nlinarith [hhi_rpos]
  rw [show log x / x * (UCard x : ℝ) = (log x * (UCard x : ℝ)) / x by ring, le_div_iff₀ hx_pos]
  have hprod : (cnt : ℝ) * b ≤ (UCard x : ℝ) * log x := mul_le_mul hU_ge hlog_ge hb_nn (Nat.cast_nonneg _)
  linarith

private lemma G_ge_2_of_u4 {lo hi u : ℕ} {b z : ℝ}
    (hlo_pos : 1 ≤ lo) (hhi_pos : 1 ≤ hi)
    (hu : u ≤ UCard (lo : ℝ))
    (hblog : b ≤ log (lo : ℝ))
    (hnum : 2 * (hi : ℝ) ≤ (u : ℝ) * b)
    (hlo : (lo : ℝ) ≤ exp (exp z)) (hhi : exp (exp z) ≤ (hi : ℝ)) :
    (2 : ℝ) ≤ G z := by
  rw [G_eq_log_div_mul]
  set x := exp (exp z)
  have hx_pos : 0 < x := by positivity
  have hU_ge : (u : ℝ) ≤ (UCard x : ℝ) := by
    exact_mod_cast hu.trans (UCard_mono hlo)
  have hhi_rpos : (0 : ℝ) < hi := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hhi_pos)
  have hlog_ge : b ≤ log x := hblog.trans (Real.log_le_log (by exact_mod_cast hlo_pos) hlo)
  have hu_pos : (0 : ℝ) < u := by
    by_contra h; push Not at h
    have hz : (u : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [hz, zero_mul] at hnum
    linarith [hhi_rpos]
  have hb_nn : 0 ≤ b := by nlinarith [hhi_rpos]
  rw [show log x / x * (UCard x : ℝ) = (log x * (UCard x : ℝ)) / x by ring, le_div_iff₀ hx_pos]
  have hprod : (u : ℝ) * b ≤ (UCard x : ℝ) * log x := mul_le_mul hU_ge hlog_ge hb_nn (Nat.cast_nonneg _)
  linarith

private def smallPrimes137 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137]

private lemma prime_le_137_mem (p : ℕ) (hp : p.Prime) (hle : p ≤ 137) : p ∈ smallPrimes137 := by
  have hcheck : (List.range 138).all (fun n =>
      decide (n < 2 ∨ n ∈ smallPrimes137 ∨ (n ≠ 2 ∧ n % 2 = 0) ∨ (n ≠ 3 ∧ n % 3 = 0) ∨
              (n ≠ 5 ∧ n % 5 = 0) ∨ (n ≠ 7 ∧ n % 7 = 0) ∨ (n ≠ 11 ∧ n % 11 = 0))) = true := by decide
  have hm := List.all_eq_true.mp hcheck p (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq] at hm
  rcases hm with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact absurd hp.two_le (by omega)
  · exact h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero h2)) (by omega)
  · exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h2)) (by omega)
  · exact absurd ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero h2)) (by omega)
  · exact absurd ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero h2)) (by omega)
  · exact absurd ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero h2)) (by omega)

private lemma pi_le_of_137 (n k : ℕ) (hn : n ≤ 137)
    (hk : (smallPrimes137.filter (· ≤ n)).length ≤ k) : Nat.primeCounting n ≤ k := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hsub : (Finset.range (n + 1)).filter Nat.Prime ⊆ (smallPrimes137.filter (· ≤ n)).toFinset := by
    intro p hp
    obtain ⟨hr, hpr⟩ := Finset.mem_filter.mp hp
    have hpn : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨prime_le_137_mem p hpr (hpn.trans hn), by simpa using hpn⟩)
  exact ((Finset.card_le_card hsub).trans (List.toFinset_card_le _)).trans hk

private lemma pi_gVal_1 : Nat.primeCounting (gVal 1) ≤ 0 := by rw [gVal_one]; exact pi_le_of_137 1 0 (by omega) (by decide)
private lemma pi_gVal_2 : Nat.primeCounting (gVal 2) ≤ 2 := by rw [gVal_two]; exact pi_le_of_137 3 2 (by omega) (by decide)
private lemma pi_gVal_3 : Nat.primeCounting (gVal 3) ≤ 5 := by rw [gVal_three]; exact pi_le_of_137 11 5 (by omega) (by decide)
private lemma pi_gVal_4 : Nat.primeCounting (gVal 4) ≤ 9 := by rw [gVal_four]; exact pi_le_of_137 25 9 (by omega) (by decide)
private lemma pi_gVal_5 : Nat.primeCounting (gVal 5) ≤ 33 := by rw [gVal_five]; exact pi_le_of_137 137 33 (by omega) (by decide)

private lemma mem_U_of_16 (m : ℕ) (hm : m ∈ ([1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16] : List ℕ)) : inU m :=
  U100List_subset_U m (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)

private lemma u4_le_UCard (lo c1 c2 c3 c4 u : ℕ) (hlo : 1 ≤ lo)
    (h1 : c1 ≤ Nat.primeCounting (lo / 1)) (h2 : c2 ≤ Nat.primeCounting (lo / 2))
    (h3 : c3 ≤ Nat.primeCounting (lo / 3)) (h4 : c4 ≤ Nat.primeCounting (lo / 4))
    (hu : u + 16 ≤ c1 + c2 + c3 + c4) : u ≤ UCard (lo : ℝ) := by
  have hS := sum_pi_sub_pi_gVal_le_UCard (M := ({1, 2, 3, 4} : Finset ℕ)) (x := (lo : ℝ))
    (by exact_mod_cast hlo) (fun m hm => mem_U_of_16 m (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl|rfl|rfl|rfl <;> decide))
  have hfl : ∀ m : ℕ, ⌊(lo : ℝ) / (m : ℝ)⌋₊ = lo / m := fun m => by
    by_cases hm0 : m = 0
    · subst hm0; simp
    refine (Nat.floor_eq_iff (by positivity)).mpr ⟨?_, ?_⟩
    · rw [le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hm0)]
      exact_mod_cast Nat.div_mul_le_self lo m
    · rw [div_lt_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hm0)]
      have : lo < (lo / m + 1) * m := by
        have := Nat.lt_div_mul_add (a := lo) (Nat.pos_of_ne_zero hm0); nlinarith
      exact_mod_cast this
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2,3,4} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3,4} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)),
    Finset.sum_singleton, hfl] at hS
  have hc1 : (c1 : ℝ) ≤ Nat.primeCounting (lo / 1) := by exact_mod_cast h1
  have hc2 : (c2 : ℝ) ≤ Nat.primeCounting (lo / 2) := by exact_mod_cast h2
  have hc3 : (c3 : ℝ) ≤ Nat.primeCounting (lo / 3) := by exact_mod_cast h3
  have hc4 : (c4 : ℝ) ≤ Nat.primeCounting (lo / 4) := by exact_mod_cast h4
  have hg1 : (Nat.primeCounting (gVal 1) : ℝ) ≤ 0 := by exact_mod_cast pi_gVal_1
  have hg2 : (Nat.primeCounting (gVal 2) : ℝ) ≤ 2 := by exact_mod_cast pi_gVal_2
  have hg3 : (Nat.primeCounting (gVal 3) : ℝ) ≤ 5 := by exact_mod_cast pi_gVal_3
  have hg4 : (Nat.primeCounting (gVal 4) : ℝ) ≤ 9 := by exact_mod_cast pi_gVal_4
  have hur : (u : ℝ) + 16 ≤ (c1 : ℝ) + c2 + c3 + c4 := by exact_mod_cast hu
  exact_mod_cast (by linarith : (u : ℝ) ≤ (UCard (lo : ℝ) : ℝ))

private lemma u5_le_UCard (lo c1 c2 c3 c4 c5 u : ℕ) (hlo : 1 ≤ lo)
    (h1 : c1 ≤ Nat.primeCounting (lo / 1)) (h2 : c2 ≤ Nat.primeCounting (lo / 2))
    (h3 : c3 ≤ Nat.primeCounting (lo / 3)) (h4 : c4 ≤ Nat.primeCounting (lo / 4))
    (h5 : c5 ≤ Nat.primeCounting (lo / 5))
    (hu : u + 49 ≤ c1 + c2 + c3 + c4 + c5) : u ≤ UCard (lo : ℝ) := by
  have hS := sum_pi_sub_pi_gVal_le_UCard (M := ({1, 2, 3, 4, 5} : Finset ℕ)) (x := (lo : ℝ))
    (by exact_mod_cast hlo) (fun m hm => mem_U_of_16 m (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl|rfl|rfl|rfl|rfl <;> decide))
  have hfl : ∀ m : ℕ, ⌊(lo : ℝ) / (m : ℝ)⌋₊ = lo / m := fun m => by
    by_cases hm0 : m = 0
    · subst hm0; simp
    refine (Nat.floor_eq_iff (by positivity)).mpr ⟨?_, ?_⟩
    · rw [le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hm0)]
      exact_mod_cast Nat.div_mul_le_self lo m
    · rw [div_lt_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hm0)]
      have : lo < (lo / m + 1) * m := by
        have := Nat.lt_div_mul_add (a := lo) (Nat.pos_of_ne_zero hm0); nlinarith
      exact_mod_cast this
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2,3,4,5} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3,4,5} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4,5} : Finset ℕ)),
    Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5} : Finset ℕ)),
    Finset.sum_singleton, hfl] at hS
  have hc1 : (c1 : ℝ) ≤ Nat.primeCounting (lo / 1) := by exact_mod_cast h1
  have hc2 : (c2 : ℝ) ≤ Nat.primeCounting (lo / 2) := by exact_mod_cast h2
  have hc3 : (c3 : ℝ) ≤ Nat.primeCounting (lo / 3) := by exact_mod_cast h3
  have hc4 : (c4 : ℝ) ≤ Nat.primeCounting (lo / 4) := by exact_mod_cast h4
  have hc5 : (c5 : ℝ) ≤ Nat.primeCounting (lo / 5) := by exact_mod_cast h5
  have hg1 : (Nat.primeCounting (gVal 1) : ℝ) ≤ 0 := by exact_mod_cast pi_gVal_1
  have hg2 : (Nat.primeCounting (gVal 2) : ℝ) ≤ 2 := by exact_mod_cast pi_gVal_2
  have hg3 : (Nat.primeCounting (gVal 3) : ℝ) ≤ 5 := by exact_mod_cast pi_gVal_3
  have hg4 : (Nat.primeCounting (gVal 4) : ℝ) ≤ 9 := by exact_mod_cast pi_gVal_4
  have hg5 : (Nat.primeCounting (gVal 5) : ℝ) ≤ 33 := by exact_mod_cast pi_gVal_5
  have hur : (u : ℝ) + 49 ≤ (c1 : ℝ) + c2 + c3 + c4 + c5 := by exact_mod_cast hu
  exact_mod_cast (by linarith : (u : ℝ) ≤ (UCard (lo : ℝ) : ℝ))

private lemma exp_exp_one_ge_1515 : (15.15 : ℝ) ≤ exp (exp 1) := by
  have h1 : (15.15 : ℝ) = 16 * ((1 - (17 : ℝ) / 623) / (1 + 17 / 623)) := by norm_num
  have h2 := (log_one_add_div_one_sub_bounds (t := (17 : ℝ) / 623) (by norm_num) (by norm_num)).1
  have hneg : log ((1 - (17 : ℝ) / 623) / (1 + 17 / 623)) = -log ((1 + (17 : ℝ) / 623) / (1 - 17 / 623)) := by
    rw [← Real.log_inv, inv_div]
  have hlog : log (15.15 : ℝ) ≤ exp 1 := by
    calc log (15.15 : ℝ) = log (16 * ((1 - (17 : ℝ) / 623) / (1 + 17 / 623))) := by rw [h1]
      _ = 4 * log 2 - log ((1 + (17 : ℝ) / 623) / (1 - 17 / 623)) := by
          rw [Real.log_mul (by norm_num) (by norm_num), show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow, hneg]
          norm_num; ring
      _ ≤ 4 * 0.6931472 - 2 * (17 / 623 + (17 / 623) ^ 3 / 3) := by linarith [Real.log_two_lt_d9]
      _ ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
  exact (Real.log_le_iff_le_exp (by norm_num)).mp hlog

private lemma G_ge_2_of_15_to_132 {z : ℝ} (hz1 : 1 ≤ z) (hx2 : exp (exp z) ≤ 132) : (2 : ℝ) ≤ G z := by
  set x := exp (exp z)
  have h15 : (15 : ℝ) ≤ x := le_trans (by norm_num) (exp_exp_one_ge_1515.trans (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hz1)))
  by_cases hm16 : x ≤ 16
  · exact G_ge_2_of_U100_seg (lo := 15) (hi := 16) (cnt := 12) (b := 2.6667) (by norm_num) (by norm_num) (by decide) (log_nat_ge_of_pow2 (n := 15) (k := 3) (t := (7 : ℝ) / 23) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h15 hm16
  have h16 : (16 : ℝ) ≤ x := le_of_not_ge hm16
  by_cases hm18 : x ≤ 18
  · exact G_ge_2_of_U100_seg (lo := 16) (hi := 18) (cnt := 13) (b := 2.7693) (by norm_num) (by norm_num) (by decide) (by rw [show ((16 : ℕ) : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_gt_d9]) (by norm_num) h16 hm18
  have h18 : (18 : ℝ) ≤ x := le_of_not_ge hm18
  by_cases hm20 : x ≤ 20
  · exact G_ge_2_of_U100_seg (lo := 18) (hi := 20) (cnt := 14) (b := 2.8572) (by norm_num) (by norm_num) (by decide) (log_nat_ge_of_pow2 (n := 18) (k := 4) (t := (2 : ℝ) / 34) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h18 hm20
  have h20 : (20 : ℝ) ≤ x := le_of_not_ge hm20
  by_cases hm22 : x ≤ 22
  · exact G_ge_2_of_U100_seg (lo := 20) (hi := 22) (cnt := 15) (b := 2.9334) (by norm_num) (by norm_num) (by decide) (log_nat_ge_of_pow2 (n := 20) (k := 4) (t := (4 : ℝ) / 36) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h20 hm22
  have h22 : (22 : ℝ) ≤ x := le_of_not_ge hm22
  by_cases hm24 : x ≤ 24
  · exact G_ge_2_of_U100_seg (lo := 22) (hi := 24) (cnt := 16) (b := 3.0000) (by norm_num) (by norm_num) (by decide) (log_nat_ge_of_pow2 (n := 22) (k := 4) (t := (6 : ℝ) / 38) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h22 hm24
  have h24 : (24 : ℝ) ≤ x := le_of_not_ge hm24
  by_cases hm27 : x ≤ 27
  · exact G_ge_2_of_U100_seg (lo := 24) (hi := 27) (cnt := 17) (b := 3.1765) (by norm_num) (by norm_num) (by decide) (log_nat_ge_of_pow2 (n := 24) (k := 4) (t := (8 : ℝ) / 40) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h24 hm27
  have h27 : (27 : ℝ) ≤ x := le_of_not_ge hm27
  by_cases hm32 : x ≤ 32
  · exact G_ge_2_of_U100_seg (lo := 27) (hi := 32) (cnt := 20) (b := 3.2000) (by norm_num) (by norm_num) (by decide) (log_nat_ge_of_pow2 (n := 27) (k := 4) (t := (11 : ℝ) / 43) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h27 hm32
  have h32 : (32 : ℝ) ≤ x := le_of_not_ge hm32
  by_cases hm39 : x ≤ 39
  · exact G_ge_2_of_U100_seg (lo := 32) (hi := 39) (cnt := 23) (b := 3.3914) (by norm_num) (by norm_num) (by decide) (by rw [show ((32 : ℕ) : ℝ) = (2 : ℝ) ^ 5 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_gt_d9]) (by norm_num) h32 hm39
  have h39 : (39 : ℝ) ≤ x := le_of_not_ge hm39
  by_cases hm49 : x ≤ 49
  · exact G_ge_2_of_U100_seg (lo := 39) (hi := 49) (cnt := 27) (b := 3.6297) (by norm_num) (by norm_num) (by decide) (log_nat_ge_of_pow2 (n := 39) (k := 5) (t := (7 : ℝ) / 71) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h39 hm49
  have h49 : (49 : ℝ) ≤ x := le_of_not_ge hm49
  by_cases hm62 : x ≤ 62
  · exact G_ge_2_of_U100_seg (lo := 49) (hi := 62) (cnt := 32) (b := 3.8750) (by norm_num) (by norm_num) (by decide) (log_nat_ge_of_pow2 (n := 49) (k := 5) (t := (17 : ℝ) / 81) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h49 hm62
  have h62 : (62 : ℝ) ≤ x := le_of_not_ge hm62
  by_cases hm82 : x ≤ 82
  · exact G_ge_2_of_U100_seg (lo := 62) (hi := 82) (cnt := 40) (b := 4.1000) (by norm_num) (by norm_num) (by decide) (log_nat_ge_of_pow2 (n := 62) (k := 5) (t := (30 : ℝ) / 94) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h62 hm82
  have h82 : (82 : ℝ) ≤ x := le_of_not_ge hm82
  by_cases hm98 : x ≤ 98
  · exact G_ge_2_of_U100_seg (lo := 82) (hi := 98) (cnt := 49) (b := 4.0000) (by norm_num) (by norm_num) (by decide) (log_nat_ge_of_pow2 (n := 82) (k := 6) (t := (18 : ℝ) / 146) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h82 hm98
  have h98 : (98 : ℝ) ≤ x := le_of_not_ge hm98
  exact G_ge_2_of_U100_seg (lo := 98) (hi := 132) (cnt := 58) (b := 4.5518) (by norm_num) (by norm_num) (by decide) (log_nat_ge_of_pow2 (n := 98) (k := 6) (t := (34 : ℝ) / 162) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h98 hx2

private lemma G_ge_2_of_132_to_12497 {z : ℝ} (h132 : (132 : ℝ) ≤ exp (exp z)) (hx2 : exp (exp z) ≤ 12497) :
    (2 : ℝ) ≤ G z := by
  set x := exp (exp z)
  by_cases hm144 : x ≤ 144
  · exact G_ge_2_of_u4 (lo := 132) (hi := 144) (u := 59) (b := 4.8814) (by norm_num) (by norm_num) (u4_le_UCard 132 32 18 14 11 59 (by norm_num) (show 32 ≤ Nat.primeCounting (132 / 1) by exact pi_ge_of_chunk0 31 (132 / 1) (by decide) (by decide)) (show 18 ≤ Nat.primeCounting (132 / 2) by exact pi_ge_of_chunk0 17 (132 / 2) (by decide) (by decide)) (show 14 ≤ Nat.primeCounting (132 / 3) by exact pi_ge_of_chunk0 13 (132 / 3) (by decide) (by decide)) (show 11 ≤ Nat.primeCounting (132 / 4) by exact pi_ge_of_chunk0 10 (132 / 4) (by decide) (by decide)) (by norm_num)) (log_nat_ge_of_pow2 (n := 132) (k := 7) (t := (4 : ℝ) / 260) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h132 hm144
  have h144 : (144 : ℝ) ≤ x := le_of_not_ge hm144
  by_cases hm159 : x ≤ 159
  · exact G_ge_2_of_u4 (lo := 144) (hi := 159) (u := 64) (b := 4.9688) (by norm_num) (by norm_num) (u4_le_UCard 144 34 20 15 11 64 (by norm_num) (show 34 ≤ Nat.primeCounting (144 / 1) by exact pi_ge_of_chunk0 33 (144 / 1) (by decide) (by decide)) (show 20 ≤ Nat.primeCounting (144 / 2) by exact pi_ge_of_chunk0 19 (144 / 2) (by decide) (by decide)) (show 15 ≤ Nat.primeCounting (144 / 3) by exact pi_ge_of_chunk0 14 (144 / 3) (by decide) (by decide)) (show 11 ≤ Nat.primeCounting (144 / 4) by exact pi_ge_of_chunk0 10 (144 / 4) (by decide) (by decide)) (by norm_num)) (log_nat_ge_of_pow2 (n := 144) (k := 7) (t := (16 : ℝ) / 272) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h144 hm159
  have h159 : (159 : ℝ) ≤ x := le_of_not_ge hm159
  by_cases hm179 : x ≤ 179
  · exact G_ge_2_of_u4 (lo := 159) (hi := 179) (u := 71) (b := 5.0423) (by norm_num) (by norm_num) (u4_le_UCard 159 37 22 16 12 71 (by norm_num) (show 37 ≤ Nat.primeCounting (159 / 1) by exact pi_ge_of_chunk0 36 (159 / 1) (by decide) (by decide)) (show 22 ≤ Nat.primeCounting (159 / 2) by exact pi_ge_of_chunk0 21 (159 / 2) (by decide) (by decide)) (show 16 ≤ Nat.primeCounting (159 / 3) by exact pi_ge_of_chunk0 15 (159 / 3) (by decide) (by decide)) (show 12 ≤ Nat.primeCounting (159 / 4) by exact pi_ge_of_chunk0 11 (159 / 4) (by decide) (by decide)) (by norm_num)) (log_nat_ge_of_pow2 (n := 159) (k := 7) (t := (31 : ℝ) / 287) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h159 hm179
  have h179 : (179 : ℝ) ≤ x := le_of_not_ge hm179
  by_cases hm207 : x ≤ 207
  · exact G_ge_2_of_u4 (lo := 179) (hi := 207) (u := 80) (b := 5.1750) (by norm_num) (by norm_num) (u4_le_UCard 179 41 24 17 14 80 (by norm_num) (show 41 ≤ Nat.primeCounting (179 / 1) by exact pi_ge_of_chunk0 40 (179 / 1) (by decide) (by decide)) (show 24 ≤ Nat.primeCounting (179 / 2) by exact pi_ge_of_chunk0 23 (179 / 2) (by decide) (by decide)) (show 17 ≤ Nat.primeCounting (179 / 3) by exact pi_ge_of_chunk0 16 (179 / 3) (by decide) (by decide)) (show 14 ≤ Nat.primeCounting (179 / 4) by exact pi_ge_of_chunk0 13 (179 / 4) (by decide) (by decide)) (by norm_num)) (log_nat_ge_of_pow2 (n := 179) (k := 7) (t := (51 : ℝ) / 307) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h179 hm207
  have h207 : (207 : ℝ) ≤ x := le_of_not_ge hm207
  by_cases hm242 : x ≤ 242
  · exact G_ge_2_of_u4 (lo := 207) (hi := 242) (u := 91) (b := 5.3187) (by norm_num) (by norm_num) (u4_le_UCard 207 46 27 19 15 91 (by norm_num) (show 46 ≤ Nat.primeCounting (207 / 1) by exact pi_ge_of_chunk0 45 (207 / 1) (by decide) (by decide)) (show 27 ≤ Nat.primeCounting (207 / 2) by exact pi_ge_of_chunk0 26 (207 / 2) (by decide) (by decide)) (show 19 ≤ Nat.primeCounting (207 / 3) by exact pi_ge_of_chunk0 18 (207 / 3) (by decide) (by decide)) (show 15 ≤ Nat.primeCounting (207 / 4) by exact pi_ge_of_chunk0 14 (207 / 4) (by decide) (by decide)) (by norm_num)) (log_nat_ge_of_pow2 (n := 207) (k := 7) (t := (79 : ℝ) / 335) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h207 hm242
  have h242 : (242 : ℝ) ≤ x := le_of_not_ge hm242
  by_cases hm290 : x ≤ 290
  · exact G_ge_2_of_u4 (lo := 242) (hi := 290) (u := 106) (b := 5.4717) (by norm_num) (by norm_num) (u4_le_UCard 242 53 30 22 17 106 (by norm_num) (show 53 ≤ Nat.primeCounting (242 / 1) by exact pi_ge_of_chunk0 52 (242 / 1) (by decide) (by decide)) (show 30 ≤ Nat.primeCounting (242 / 2) by exact pi_ge_of_chunk0 29 (242 / 2) (by decide) (by decide)) (show 22 ≤ Nat.primeCounting (242 / 3) by exact pi_ge_of_chunk0 21 (242 / 3) (by decide) (by decide)) (show 17 ≤ Nat.primeCounting (242 / 4) by exact pi_ge_of_chunk0 16 (242 / 4) (by decide) (by decide)) (by norm_num)) (log_nat_ge_of_pow2 (n := 242) (k := 7) (t := (114 : ℝ) / 370) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h242 hm290
  have h290 : (290 : ℝ) ≤ x := le_of_not_ge hm290
  by_cases hm348 : x ≤ 348
  · exact G_ge_2_of_u4 (lo := 290) (hi := 348) (u := 123) (b := 5.6586) (by norm_num) (by norm_num) (u4_le_UCard 290 61 34 24 20 123 (by norm_num) (show 61 ≤ Nat.primeCounting (290 / 1) by exact pi_ge_of_chunk0 60 (290 / 1) (by decide) (by decide)) (show 34 ≤ Nat.primeCounting (290 / 2) by exact pi_ge_of_chunk0 33 (290 / 2) (by decide) (by decide)) (show 24 ≤ Nat.primeCounting (290 / 3) by exact pi_ge_of_chunk0 23 (290 / 3) (by decide) (by decide)) (show 20 ≤ Nat.primeCounting (290 / 4) by exact pi_ge_of_chunk0 19 (290 / 4) (by decide) (by decide)) (by norm_num)) (log_nat_ge_of_pow2 (n := 290) (k := 8) (t := (34 : ℝ) / 546) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h290 hm348
  have h348 : (348 : ℝ) ≤ x := le_of_not_ge hm348
  by_cases hm427 : x ≤ 427
  · exact G_ge_2_of_u4 (lo := 348) (hi := 427) (u := 146) (b := 5.8494) (by norm_num) (by norm_num) (u4_le_UCard 348 69 40 30 23 146 (by norm_num) (show 69 ≤ Nat.primeCounting (348 / 1) by exact pi_ge_of_chunk0 68 (348 / 1) (by decide) (by decide)) (show 40 ≤ Nat.primeCounting (348 / 2) by exact pi_ge_of_chunk0 39 (348 / 2) (by decide) (by decide)) (show 30 ≤ Nat.primeCounting (348 / 3) by exact pi_ge_of_chunk0 29 (348 / 3) (by decide) (by decide)) (show 23 ≤ Nat.primeCounting (348 / 4) by exact pi_ge_of_chunk0 22 (348 / 4) (by decide) (by decide)) (by norm_num)) (log_nat_ge_of_pow2 (n := 348) (k := 8) (t := (92 : ℝ) / 604) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h348 hm427
  have h427 : (427 : ℝ) ≤ x := le_of_not_ge hm427
  by_cases hm526 : x ≤ 526
  · exact G_ge_2_of_u4 (lo := 427) (hi := 526) (u := 174) (b := 6.0460) (by norm_num) (by norm_num) (u4_le_UCard 427 82 47 34 27 174 (by norm_num) (show 82 ≤ Nat.primeCounting (427 / 1) by exact pi_ge_of_chunk0 81 (427 / 1) (by decide) (by decide)) (show 47 ≤ Nat.primeCounting (427 / 2) by exact pi_ge_of_chunk0 46 (427 / 2) (by decide) (by decide)) (show 34 ≤ Nat.primeCounting (427 / 3) by exact pi_ge_of_chunk0 33 (427 / 3) (by decide) (by decide)) (show 27 ≤ Nat.primeCounting (427 / 4) by exact pi_ge_of_chunk0 26 (427 / 4) (by decide) (by decide)) (by norm_num)) (log_nat_ge_of_pow2 (n := 427) (k := 8) (t := (171 : ℝ) / 683) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h427 hm526
  have h526 : (526 : ℝ) ≤ x := le_of_not_ge hm526
  by_cases hm660 : x ≤ 660
  · exact G_ge_2_of_u4 (lo := 526) (hi := 660) (u := 211) (b := 6.2560) (by norm_num) (by norm_num) (u4_le_UCard 526 99 56 40 32 211 (by norm_num) (show 99 ≤ Nat.primeCounting (526 / 1) by exact pi_ge_of_chunk0 98 (526 / 1) (by decide) (by decide)) (show 56 ≤ Nat.primeCounting (526 / 2) by exact pi_ge_of_chunk0 55 (526 / 2) (by decide) (by decide)) (show 40 ≤ Nat.primeCounting (526 / 3) by exact pi_ge_of_chunk0 39 (526 / 3) (by decide) (by decide)) (show 32 ≤ Nat.primeCounting (526 / 4) by exact pi_ge_of_chunk0 31 (526 / 4) (by decide) (by decide)) (by norm_num)) (log_nat_ge_of_pow2 (n := 526) (k := 9) (t := (14 : ℝ) / 1038) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h526 hm660
  have h660 : (660 : ℝ) ≤ x := le_of_not_ge hm660
  by_cases hm827 : x ≤ 827
  · exact G_ge_2_of_u4 (lo := 660) (hi := 827) (u := 255) (b := 6.4863) (by norm_num) (by norm_num) (u4_le_UCard 660 120 66 47 38 255 (by norm_num) (show 120 ≤ Nat.primeCounting (660 / 1) by exact pi_ge_of_chunk1 19 (660 / 1) (by decide) (by decide)) (show 66 ≤ Nat.primeCounting (660 / 2) by exact pi_ge_of_chunk0 65 (660 / 2) (by decide) (by decide)) (show 47 ≤ Nat.primeCounting (660 / 3) by exact pi_ge_of_chunk0 46 (660 / 3) (by decide) (by decide)) (show 38 ≤ Nat.primeCounting (660 / 4) by exact pi_ge_of_chunk0 37 (660 / 4) (by decide) (by decide)) (by norm_num)) (log_nat_ge_of_pow2 (n := 660) (k := 9) (t := (148 : ℝ) / 1172) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h660 hm827
  have h827 : (827 : ℝ) ≤ x := le_of_not_ge hm827
  by_cases hm1064 : x ≤ 1064
  · exact G_ge_2_of_u4 (lo := 827) (hi := 1064) (u := 317) (b := 6.7130) (by norm_num) (by norm_num) (u5_le_UCard 827 144 80 58 46 38 317 (by norm_num) (show 144 ≤ Nat.primeCounting (827 / 1) by exact pi_ge_of_chunk1 43 (827 / 1) (by decide) (by decide)) (show 80 ≤ Nat.primeCounting (827 / 2) by exact pi_ge_of_chunk0 79 (827 / 2) (by decide) (by decide)) (show 58 ≤ Nat.primeCounting (827 / 3) by exact pi_ge_of_chunk0 57 (827 / 3) (by decide) (by decide)) (show 46 ≤ Nat.primeCounting (827 / 4) by exact pi_ge_of_chunk0 45 (827 / 4) (by decide) (by decide)) (show 38 ≤ Nat.primeCounting (827 / 5) by exact pi_ge_of_chunk0 37 (827 / 5) (by decide) (by decide)) (by norm_num)) (log_nat_ge_of_pow2 (n := 827) (k := 9) (t := (315 : ℝ) / 1339) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h827 hm1064
  have h1064 : (1064 : ℝ) ≤ x := le_of_not_ge hm1064
  by_cases hm1404 : x ≤ 1404
  · exact G_ge_2_of_u4 (lo := 1064) (hi := 1404) (u := 403) (b := 6.9678) (by norm_num) (by norm_num) (u5_le_UCard 1064 179 99 71 56 47 403 (by norm_num) (show 179 ≤ Nat.primeCounting (1064 / 1) by exact pi_ge_of_chunk1 78 (1064 / 1) (by decide) (by decide)) (show 99 ≤ Nat.primeCounting (1064 / 2) by exact pi_ge_of_chunk0 98 (1064 / 2) (by decide) (by decide)) (show 71 ≤ Nat.primeCounting (1064 / 3) by exact pi_ge_of_chunk0 70 (1064 / 3) (by decide) (by decide)) (show 56 ≤ Nat.primeCounting (1064 / 4) by exact pi_ge_of_chunk0 55 (1064 / 4) (by decide) (by decide)) (show 47 ≤ Nat.primeCounting (1064 / 5) by exact pi_ge_of_chunk0 46 (1064 / 5) (by decide) (by decide)) (by norm_num)) (log_nat_ge_of_pow2 (n := 1064) (k := 10) (t := (40 : ℝ) / 2088) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h1064 hm1404
  have h1404 : (1404 : ℝ) ≤ x := le_of_not_ge hm1404
  by_cases hm1880 : x ≤ 1880
  · exact G_ge_2_of_u4 (lo := 1404) (hi := 1880) (u := 519) (b := 7.2448) (by norm_num) (by norm_num) (u5_le_UCard 1404 222 126 91 70 59 519 (by norm_num) (show 222 ≤ Nat.primeCounting (1404 / 1) by exact pi_ge_of_chunk2 21 (1404 / 1) (by decide) (by decide)) (show 126 ≤ Nat.primeCounting (1404 / 2) by exact pi_ge_of_chunk1 25 (1404 / 2) (by decide) (by decide)) (show 91 ≤ Nat.primeCounting (1404 / 3) by exact pi_ge_of_chunk0 90 (1404 / 3) (by decide) (by decide)) (show 70 ≤ Nat.primeCounting (1404 / 4) by exact pi_ge_of_chunk0 69 (1404 / 4) (by decide) (by decide)) (show 59 ≤ Nat.primeCounting (1404 / 5) by exact pi_ge_of_chunk0 58 (1404 / 5) (by decide) (by decide)) (by norm_num)) (log_nat_ge_of_pow2 (n := 1404) (k := 10) (t := (380 : ℝ) / 2428) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h1404 hm1880
  have h1880 : (1880 : ℝ) ≤ x := le_of_not_ge hm1880
  by_cases hm2555 : x ≤ 2555
  · exact G_ge_2_of_u4 (lo := 1880) (hi := 2555) (u := 678) (b := 7.5369) (by norm_num) (by norm_num) (u5_le_UCard 1880 289 159 114 91 74 678 (by norm_num) (show 289 ≤ Nat.primeCounting (1880 / 1) by exact pi_ge_of_chunk2 88 (1880 / 1) (by decide) (by decide)) (show 159 ≤ Nat.primeCounting (1880 / 2) by exact pi_ge_of_chunk1 58 (1880 / 2) (by decide) (by decide)) (show 114 ≤ Nat.primeCounting (1880 / 3) by exact pi_ge_of_chunk1 13 (1880 / 3) (by decide) (by decide)) (show 91 ≤ Nat.primeCounting (1880 / 4) by exact pi_ge_of_chunk0 90 (1880 / 4) (by decide) (by decide)) (show 74 ≤ Nat.primeCounting (1880 / 5) by exact pi_ge_of_chunk0 73 (1880 / 5) (by decide) (by decide)) (by norm_num)) (log_nat_ge_of_pow2 (n := 1880) (k := 10) (t := (856 : ℝ) / 2904) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h1880 hm2555
  have h2555 : (2555 : ℝ) ≤ x := le_of_not_ge hm2555
  by_cases hm3487 : x ≤ 3487
  · exact G_ge_2_of_u4 (lo := 2555) (hi := 3487) (u := 889) (b := 7.8448) (by norm_num) (by norm_num) (u5_le_UCard 2555 374 206 146 115 97 889 (by norm_num) (show 374 ≤ Nat.primeCounting (2555 / 1) by exact pi_ge_of_chunk3 73 (2555 / 1) (by decide) (by decide)) (show 206 ≤ Nat.primeCounting (2555 / 2) by exact pi_ge_of_chunk2 5 (2555 / 2) (by decide) (by decide)) (show 146 ≤ Nat.primeCounting (2555 / 3) by exact pi_ge_of_chunk1 45 (2555 / 3) (by decide) (by decide)) (show 115 ≤ Nat.primeCounting (2555 / 4) by exact pi_ge_of_chunk1 14 (2555 / 4) (by decide) (by decide)) (show 97 ≤ Nat.primeCounting (2555 / 5) by exact pi_ge_of_chunk0 96 (2555 / 5) (by decide) (by decide)) (by norm_num)) (log_nat_ge_of_pow2 (n := 2555) (k := 11) (t := (507 : ℝ) / 4603) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h2555 hm3487
  have h3487 : (3487 : ℝ) ≤ x := le_of_not_ge hm3487
  by_cases hm4790 : x ≤ 4790
  · exact G_ge_2_of_u4 (lo := 3487) (hi := 4790) (u := 1175) (b := 8.1532) (by norm_num) (by norm_num) (u5_le_UCard 3487 487 271 191 150 125 1175 (by norm_num) (show 487 ≤ Nat.primeCounting (3487 / 1) by exact pi_ge_of_chunk4 86 (3487 / 1) (by decide) (by decide)) (show 271 ≤ Nat.primeCounting (3487 / 2) by exact pi_ge_of_chunk2 70 (3487 / 2) (by decide) (by decide)) (show 191 ≤ Nat.primeCounting (3487 / 3) by exact pi_ge_of_chunk1 90 (3487 / 3) (by decide) (by decide)) (show 150 ≤ Nat.primeCounting (3487 / 4) by exact pi_ge_of_chunk1 49 (3487 / 4) (by decide) (by decide)) (show 125 ≤ Nat.primeCounting (3487 / 5) by exact pi_ge_of_chunk1 24 (3487 / 5) (by decide) (by decide)) (by norm_num)) (log_nat_ge_of_pow2 (n := 3487) (k := 11) (t := (1439 : ℝ) / 5535) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h3487 hm4790
  have h4790 : (4790 : ℝ) ≤ x := le_of_not_ge hm4790
  by_cases hm6605 : x ≤ 6605
  · exact G_ge_2_of_u4 (lo := 4790) (hi := 6605) (u := 1559) (b := 8.4734) (by norm_num) (by norm_num) (u5_le_UCard 4790 644 356 250 196 162 1559 (by norm_num) (show 644 ≤ Nat.primeCounting (4790 / 1) by exact pi_ge_of_chunk6 43 (4790 / 1) (by decide) (by decide)) (show 356 ≤ Nat.primeCounting (4790 / 2) by exact pi_ge_of_chunk3 55 (4790 / 2) (by decide) (by decide)) (show 250 ≤ Nat.primeCounting (4790 / 3) by exact pi_ge_of_chunk2 49 (4790 / 3) (by decide) (by decide)) (show 196 ≤ Nat.primeCounting (4790 / 4) by exact pi_ge_of_chunk1 95 (4790 / 4) (by decide) (by decide)) (show 162 ≤ Nat.primeCounting (4790 / 5) by exact pi_ge_of_chunk1 61 (4790 / 5) (by decide) (by decide)) (by norm_num)) (log_nat_ge_of_pow2 (n := 4790) (k := 12) (t := (694 : ℝ) / 8886) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h4790 hm6605
  have h6605 : (6605 : ℝ) ≤ x := le_of_not_ge hm6605
  by_cases hm9100 : x ≤ 9100
  · exact G_ge_2_of_u4 (lo := 6605) (hi := 9100) (u := 2070) (b := 8.7923) (by norm_num) (by norm_num) (u5_le_UCard 6605 853 464 327 259 216 2070 (by norm_num) (show 853 ≤ Nat.primeCounting (6605 / 1) by exact pi_ge_of_chunk8 52 (6605 / 1) (by decide) (by decide)) (show 464 ≤ Nat.primeCounting (6605 / 2) by exact pi_ge_of_chunk4 63 (6605 / 2) (by decide) (by decide)) (show 327 ≤ Nat.primeCounting (6605 / 3) by exact pi_ge_of_chunk3 26 (6605 / 3) (by decide) (by decide)) (show 259 ≤ Nat.primeCounting (6605 / 4) by exact pi_ge_of_chunk2 58 (6605 / 4) (by decide) (by decide)) (show 216 ≤ Nat.primeCounting (6605 / 5) by exact pi_ge_of_chunk2 15 (6605 / 5) (by decide) (by decide)) (by norm_num)) (log_nat_ge_of_pow2 (n := 6605) (k := 12) (t := (2509 : ℝ) / 10701) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h6605 hm9100
  have h9100 : (9100 : ℝ) ≤ x := le_of_not_ge hm9100
  exact G_ge_2_of_u4 (lo := 9100) (hi := 12497) (u := 2748) (b := 9.0954) (by norm_num) (by norm_num) (u5_le_UCard 9100 1128 617 434 338 280 2748 (by norm_num) (show 1128 ≤ Nat.primeCounting (9100 / 1) by exact pi_ge_of_chunk11 27 (9100 / 1) (by decide) (by decide)) (show 617 ≤ Nat.primeCounting (9100 / 2) by exact pi_ge_of_chunk6 16 (9100 / 2) (by decide) (by decide)) (show 434 ≤ Nat.primeCounting (9100 / 3) by exact pi_ge_of_chunk4 33 (9100 / 3) (by decide) (by decide)) (show 338 ≤ Nat.primeCounting (9100 / 4) by exact pi_ge_of_chunk3 37 (9100 / 4) (by decide) (by decide)) (show 280 ≤ Nat.primeCounting (9100 / 5) by exact pi_ge_of_chunk2 79 (9100 / 5) (by decide) (by decide)) (by norm_num)) (log_nat_ge_of_pow2 (n := 9100) (k := 13) (t := (908 : ℝ) / 17292) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h9100 hx2

/-! ## Section 3c: Chebyshev Piecewise Lower Bounds on `[12497, exp(exp 6)]` and `IG` on `[log 39.5, 40]` -/

private lemma log_div_sqrt_anti {u0 u : ℝ} (hu0 : 10 ≤ u0) (hu : u0 ≤ u) :
    log u / sqrt u ≤ log u0 / sqrt u0 := by
  have hu_pos : 0 < u := by linarith
  have hu0_pos : 0 < u0 := by linarith
  have hsu : 0 < sqrt u := Real.sqrt_pos.mpr hu_pos
  have hsu0 : 0 < sqrt u0 := Real.sqrt_pos.mpr hu0_pos
  have h2 := Real.log_le_sub_one_of_pos (div_pos hsu hsu0)
  rw [Real.log_div hsu.ne' hsu0.ne', Real.log_sqrt hu_pos.le, Real.log_sqrt hu0_pos.le] at h2
  have h1 : log u - log u0 ≤ 2 * (sqrt u / sqrt u0 - 1) := by linarith
  have hlu0 : 2 ≤ log u0 := by
    have hexp2 : exp 2 ≤ 10 := by
      have h := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9] : exp 1 ≤ 2.8) 2
      rw [← Real.exp_nat_mul] at h; norm_num at h; linarith
    exact (Real.le_log_iff_exp_le hu0_pos).mpr (hexp2.trans hu0)
  rw [div_le_div_iff₀ hsu hsu0]
  have hmul : sqrt u0 * log u ≤ sqrt u0 * log u0 + 2 * (sqrt u - sqrt u0) := by
    have hs : sqrt u0 ≠ 0 := hsu0.ne'
    calc sqrt u0 * log u ≤ sqrt u0 * (log u0 + 2 * (sqrt u / sqrt u0 - 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) hsu0.le
      _ = sqrt u0 * log u0 + 2 * (sqrt u - sqrt u0) := by field_simp
  have hsqrt_le : sqrt u0 ≤ sqrt u := Real.sqrt_le_sqrt hu
  have : 2 * (sqrt u - sqrt u0) ≤ log u0 * (sqrt u - sqrt u0) :=
    mul_le_mul_of_nonneg_right hlu0 (sub_nonneg.mpr hsqrt_le)
  linarith

/-- Exact `θ t ≥ c * t` helper from `psi_ge_chebyshev`, `psi_sub_theta_le_psi_add_psi_add_psi`,
and Mathlib's `Chebyshev.psi_le`. -/
private lemma theta_ge_of_lo {a c : ℝ} (ha : 1000 ≤ a)
    (hmargin : 8 * log a + 12 + (log 4 * sqrt a + 2 * sqrt (sqrt a) * log (sqrt a)) +
        2 * (log 4 * a ^ ((1 : ℝ) / 3) + 2 * sqrt (a ^ ((1 : ℝ) / 3)) * log (a ^ ((1 : ℝ) / 3))) ≤ (0.92129 - c) * a)
    {t : ℝ} (ht : a ≤ t) : c * t ≤ Chebyshev.theta t := by
  have ht_pos : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hpsi := psi_ge_chebyshev (by linarith : 31 ≤ t)
  have hdiff := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi t
  have h2_ge1 : 1 ≤ t ^ ((2 : ℝ)⁻¹) := Real.one_le_rpow ht1 (by norm_num)
  have h3_ge1 : 1 ≤ t ^ ((3 : ℝ)⁻¹) := Real.one_le_rpow ht1 (by norm_num)
  have h5_le3 : t ^ ((5 : ℝ)⁻¹) ≤ t ^ ((3 : ℝ)⁻¹) := Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
  have hp2 : Chebyshev.psi (t ^ ((2 : ℝ)⁻¹)) ≤ log 4 * sqrt t + 2 * sqrt (sqrt t) * log (sqrt t) := by
    rw [show (2 : ℝ)⁻¹ = (1 : ℝ) / 2 by norm_num, ← Real.sqrt_eq_rpow]
    exact Chebyshev.psi_le (Real.le_sqrt_of_sq_le (by linarith))
  have hp3 : Chebyshev.psi (t ^ ((3 : ℝ)⁻¹)) ≤
      log 4 * t ^ ((1 : ℝ) / 3) + 2 * sqrt (t ^ ((1 : ℝ) / 3)) * log (t ^ ((1 : ℝ) / 3)) := by
    rw [show (3 : ℝ)⁻¹ = (1 : ℝ) / 3 by norm_num]
    exact Chebyshev.psi_le (by simpa [one_div] using h3_ge1)
  have hp5 : Chebyshev.psi (t ^ ((5 : ℝ)⁻¹)) ≤
      log 4 * t ^ ((1 : ℝ) / 3) + 2 * sqrt (t ^ ((1 : ℝ) / 3)) * log (t ^ ((1 : ℝ) / 3)) :=
    (Chebyshev.psi_mono h5_le3).trans hp3
  -- Show each error term divided by t is decreasing for t ≥ a!
  have hlog_div : log t / t ≤ log a / a := by
    have h1 := Real.log_le_sub_one_of_pos (x := t / a) (by positivity)
    rw [Real.log_div ht_pos.ne' (by linarith)] at h1
    have ha1 : 1 ≤ log a := (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
    have hm : a * (log t - log a) ≤ t - a := by
      have := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ a)
      have ha0 : a ≠ 0 := by linarith
      field_simp at this ⊢; linarith
    rw [div_le_div_iff₀ ht_pos (by linarith)]; nlinarith
  have hconst_div : (12 : ℝ) / t ≤ 12 / a := by gcongr
  have hsqrt_div : sqrt t / t ≤ sqrt a / a := by
    rw [show sqrt t / t = 1 / sqrt t by rw [div_eq_div_iff ht_pos.ne' (Real.sqrt_pos.mpr ht_pos).ne', one_mul, Real.mul_self_sqrt ht_pos.le],
        show sqrt a / a = 1 / sqrt a by rw [div_eq_div_iff (by linarith) (Real.sqrt_pos.mpr (by linarith)).ne', one_mul, Real.mul_self_sqrt (by linarith)]]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt ht)
  have hp2_log : (sqrt (sqrt t) * log (sqrt t)) / t ≤ (sqrt (sqrt a) * log (sqrt a)) / a := by
    set u := sqrt t; set u0 := sqrt a
    have hu0 : 10 ≤ u0 := Real.le_sqrt_of_sq_le (by linarith)
    have hu : u0 ≤ u := Real.sqrt_le_sqrt ht
    have ht_eq : t = u ^ 2 := (Real.sq_sqrt ht_pos.le).symm
    have ha_eq : a = u0 ^ 2 := (Real.sq_sqrt (by linarith)).symm
    rw [ht_eq, ha_eq]
    have hlog_u : log u / sqrt u ≤ log u0 / sqrt u0 := log_div_sqrt_anti hu0 hu
    have hsq_eq : ∀ v : ℝ, 0 < v → sqrt v * log v / v ^ 2 = (log v / sqrt v) / v := fun v hv => by
      have hs : sqrt v * sqrt v = v := Real.mul_self_sqrt hv.le
      rw [div_div, div_eq_div_iff (pow_ne_zero 2 hv.ne') (mul_ne_zero (Real.sqrt_pos.mpr hv).ne' hv.ne')]
      calc sqrt v * log v * (sqrt v * v) = (sqrt v * sqrt v) * log v * v := by ring
        _ = v * log v * v := by rw [hs]
        _ = log v * v ^ 2 := by ring
    calc sqrt u * log u / u ^ 2 = (log u / sqrt u) / u := hsq_eq u (by linarith)
      _ ≤ (log u0 / sqrt u0) / u0 :=
          div_le_div₀ (div_nonneg (Real.log_nonneg (by linarith)) (Real.sqrt_pos.mpr (by linarith)).le) hlog_u (by linarith) hu
      _ = sqrt u0 * log u0 / u0 ^ 2 := (hsq_eq u0 (by linarith)).symm
  have hcb_div : t ^ ((1 : ℝ) / 3) / t ≤ a ^ ((1 : ℝ) / 3) / a := by
    rw [show t ^ ((1 : ℝ) / 3) / t = (t ^ ((2 : ℝ) / 3))⁻¹ by
          rw [← Real.rpow_sub_one ht_pos.ne', ← Real.rpow_neg ht_pos.le]; norm_num,
        show a ^ ((1 : ℝ) / 3) / a = (a ^ ((2 : ℝ) / 3))⁻¹ by
          rw [← Real.rpow_sub_one (by linarith : a ≠ 0), ← Real.rpow_neg (by linarith)]; norm_num]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_le_rpow (by linarith) ht (by norm_num))
  have hp3_log : (sqrt (t ^ ((1 : ℝ) / 3)) * log (t ^ ((1 : ℝ) / 3))) / t ≤
      (sqrt (a ^ ((1 : ℝ) / 3)) * log (a ^ ((1 : ℝ) / 3))) / a := by
    set u := t ^ ((1 : ℝ) / 3); set u0 := a ^ ((1 : ℝ) / 3)
    have hu0 : 10 ≤ u0 := by
      calc (10 : ℝ) = ((10 : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ a ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) (by norm_num; linarith) (by norm_num)
    have hu : u0 ≤ u := Real.rpow_le_rpow (by linarith) ht (by norm_num)
    have ht_eq : t = u ^ 3 := by dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; norm_num
    have ha_eq : a = u0 ^ 3 := by dsimp [u0]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    rw [ht_eq, ha_eq]
    have hlog_u : log u / sqrt u ≤ log u0 / sqrt u0 := log_div_sqrt_anti hu0 hu
    have hsq3 : ∀ v : ℝ, 0 < v → sqrt v * log v / v ^ 3 = (log v / sqrt v) / v ^ 2 := fun v hv => by
      have hs : sqrt v * sqrt v = v := Real.mul_self_sqrt hv.le
      rw [div_div, div_eq_div_iff (pow_ne_zero 3 hv.ne') (mul_ne_zero (Real.sqrt_pos.mpr hv).ne' (pow_ne_zero 2 hv.ne'))]
      calc sqrt v * log v * (sqrt v * v ^ 2) = (sqrt v * sqrt v) * log v * v ^ 2 := by ring
        _ = v * log v * v ^ 2 := by rw [hs]
        _ = log v * v ^ 3 := by ring
    calc sqrt u * log u / u ^ 3 = (log u / sqrt u) / u ^ 2 := hsq3 u (by linarith)
      _ ≤ (log u0 / sqrt u0) / u0 ^ 2 :=
          div_le_div₀ (div_nonneg (Real.log_nonneg (by linarith)) (Real.sqrt_pos.mpr (by linarith)).le) hlog_u (by positivity)
            (pow_le_pow_left₀ (by linarith) hu 2)
      _ = sqrt u0 * log u0 / u0 ^ 3 := (hsq3 u0 (by linarith)).symm
  have hlog4_pos : 0 ≤ log (4 : ℝ) := Real.log_nonneg (by norm_num)
  have htot_div :
      (8 * log t + 12 + (log 4 * sqrt t + 2 * sqrt (sqrt t) * log (sqrt t)) +
        2 * (log 4 * t ^ ((1 : ℝ) / 3) + 2 * sqrt (t ^ ((1 : ℝ) / 3)) * log (t ^ ((1 : ℝ) / 3)))) / t ≤
      (8 * log a + 12 + (log 4 * sqrt a + 2 * sqrt (sqrt a) * log (sqrt a)) +
        2 * (log 4 * a ^ ((1 : ℝ) / 3) + 2 * sqrt (a ^ ((1 : ℝ) / 3)) * log (a ^ ((1 : ℝ) / 3)))) / a := by
    have hsplit : ∀ (x : ℝ),
        (8 * log x + 12 + (log 4 * sqrt x + 2 * sqrt (sqrt x) * log (sqrt x)) +
          2 * (log 4 * x ^ ((1 : ℝ) / 3) + 2 * sqrt (x ^ ((1 : ℝ) / 3)) * log (x ^ ((1 : ℝ) / 3)))) / x =
        8 * (log x / x) + 12 / x + log 4 * (sqrt x / x) + 2 * ((sqrt (sqrt x) * log (sqrt x)) / x) +
        2 * log 4 * (x ^ ((1 : ℝ) / 3) / x) + 4 * ((sqrt (x ^ ((1 : ℝ) / 3)) * log (x ^ ((1 : ℝ) / 3))) / x) := fun x => by ring
    rw [hsplit t, hsplit a]
    linarith [mul_le_mul_of_nonneg_left hlog_div (by norm_num : (0 : ℝ) ≤ 8),
              mul_le_mul_of_nonneg_left hsqrt_div hlog4_pos,
              mul_le_mul_of_nonneg_left hp2_log (by norm_num : (0 : ℝ) ≤ 2),
              mul_le_mul_of_nonneg_left hcb_div (by linarith : (0 : ℝ) ≤ 2 * log 4),
              mul_le_mul_of_nonneg_left hp3_log (by norm_num : (0 : ℝ) ≤ 4)]
  have hbound_a : (8 * log a + 12 + (log 4 * sqrt a + 2 * sqrt (sqrt a) * log (sqrt a)) +
        2 * (log 4 * a ^ ((1 : ℝ) / 3) + 2 * sqrt (a ^ ((1 : ℝ) / 3)) * log (a ^ ((1 : ℝ) / 3)))) / a ≤ 0.92129 - c :=
    (div_le_iff₀ (by linarith)).mpr hmargin
  have hbound_t : 8 * log t + 12 + (log 4 * sqrt t + 2 * sqrt (sqrt t) * log (sqrt t)) +
        2 * (log 4 * t ^ ((1 : ℝ) / 3) + 2 * sqrt (t ^ ((1 : ℝ) / 3)) * log (t ^ ((1 : ℝ) / 3))) ≤ (0.92129 - c) * t :=
    (div_le_iff₀ ht_pos).mp (htot_div.trans hbound_a)
  linarith

private lemma theta_margin_check {a c sq cb lna lnsq lncb : ℝ}
    (ha : 1000 ≤ a) (hsq : sqrt a ≤ sq) (hcb : a ^ ((1 : ℝ) / 3) ≤ cb)
    (_hsq_pos : 0 < sq) (_hcb_pos : 0 < cb)
    (hlna : log a ≤ lna) (hlnsq : log (sqrt a) ≤ lnsq) (hlncb : log (a ^ ((1 : ℝ) / 3)) ≤ lncb)
    (_hlnsq_nn : 0 ≤ lnsq) (_hlncb_nn : 0 ≤ lncb)
    (hnum : 8 * lna + 12 + (1.3863 * sq + 2 * sqrt sq * lnsq) + 2 * (1.3863 * cb + 2 * sqrt cb * lncb) ≤ (0.92129 - c) * a) :
    8 * log a + 12 + (log 4 * sqrt a + 2 * sqrt (sqrt a) * log (sqrt a)) +
      2 * (log 4 * a ^ ((1 : ℝ) / 3) + 2 * sqrt (a ^ ((1 : ℝ) / 3)) * log (a ^ ((1 : ℝ) / 3))) ≤ (0.92129 - c) * a := by
  have hlog4 : log (4 : ℝ) ≤ 1.3863 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
  have hs1 : sqrt (sqrt a) ≤ sqrt sq := Real.sqrt_le_sqrt hsq
  have hc1 : sqrt (a ^ ((1 : ℝ) / 3)) ≤ sqrt cb := Real.sqrt_le_sqrt hcb
  have hlsa : 0 ≤ log (sqrt a) := Real.log_nonneg (Real.le_sqrt_of_sq_le (by linarith))
  have hlca : 0 ≤ log (a ^ ((1 : ℝ) / 3)) := Real.log_nonneg (Real.one_le_rpow (by linarith) (by norm_num))
  have hp1 : log 4 * sqrt a ≤ 1.3863 * sq := mul_le_mul hlog4 hsq (Real.sqrt_nonneg _) (by norm_num)
  have hp2 : sqrt (sqrt a) * log (sqrt a) ≤ sqrt sq * lnsq := mul_le_mul hs1 hlnsq hlsa (Real.sqrt_nonneg _)
  have hp3 : log 4 * a ^ ((1 : ℝ) / 3) ≤ 1.3863 * cb := mul_le_mul hlog4 hcb (Real.rpow_nonneg (by linarith) _) (by norm_num)
  have hp4 : sqrt (a ^ ((1 : ℝ) / 3)) * log (a ^ ((1 : ℝ) / 3)) ≤ sqrt cb * lncb := mul_le_mul hc1 hlncb hlca (Real.sqrt_nonneg _)
  linarith

private lemma log_ub_of_2pow {x r : ℝ} {k : ℕ} (hx : 0 < x) (h : x ≤ (2 : ℝ) ^ k * r) (hr : 1 ≤ r) :
    log x ≤ (k : ℝ) * 0.693148 + (r - 1) := by
  calc log x ≤ log ((2 : ℝ) ^ k * r) := Real.log_le_log hx h
    _ = (k : ℝ) * log 2 + log r := by rw [Real.log_mul (by positivity) (by linarith), Real.log_pow]
    _ ≤ (k : ℝ) * 0.693148 + (r - 1) := by nlinarith [log2_bounds.2, Real.log_le_sub_one_of_pos (x := r) (by linarith), Nat.cast_nonneg (α := ℝ) k]

private lemma cb_le_of_pow3 {a cb : ℝ} (ha : 0 ≤ a) (hcb : 0 ≤ cb) (h : a ≤ cb ^ 3) :
    a ^ ((1 : ℝ) / 3) ≤ cb := by
  calc a ^ ((1 : ℝ) / 3) ≤ (cb ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow ha (by exact_mod_cast h) (by norm_num)
    _ = cb := by rw [← Real.rpow_mul hcb]; norm_num

private lemma theta_ge_079 {t : ℝ} (ht : 2000 ≤ t) : 0.79 * t ≤ Chebyshev.theta t :=
  theta_ge_of_lo (a := 2000) (c := 0.79) (by norm_num)
    (by
      have hsq : sqrt (2000 : ℝ) ≤ 44.73 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hcb : (2000 : ℝ) ^ ((1 : ℝ) / 3) ≤ 12.6 := cb_le_of_pow3 (by norm_num) (by norm_num) (by norm_num)
      have hssq : sqrt (44.73 : ℝ) ≤ 6.7 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hscb : sqrt (12.6 : ℝ) ≤ 3.6 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hlna : log (2000 : ℝ) ≤ 7.61 := by
        have := (log_one_add_div_one_sub_bounds (t := (2000 - 1024 : ℝ) / (2000 + 1024)) (by norm_num) (by norm_num)).2
        rw [show (1 + (2000 - 1024 : ℝ) / (2000 + 1024)) / (1 - (2000 - 1024 : ℝ) / (2000 + 1024)) = 2000 / 1024 by norm_num,
            Real.log_div (by norm_num) (by norm_num), show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow] at this
        push_cast at this; linarith [log2_bounds.2]
      have hlnsq : log (sqrt 2000) ≤ 3.81 := by rw [Real.log_sqrt (by norm_num)]; linarith
      have hlncb : log ((2000 : ℝ) ^ ((1 : ℝ) / 3)) ≤ 2.54 := by rw [Real.log_rpow (by norm_num)]; linarith
      exact theta_margin_check (by norm_num) hsq hcb (by norm_num) (by norm_num) hlna hlnsq hlncb (by norm_num) (by norm_num) (by nlinarith)) ht

private lemma theta_ge_084 {t : ℝ} (ht : 4000 ≤ t) : 0.84 * t ≤ Chebyshev.theta t :=
  theta_ge_of_lo (a := 4000) (c := 0.84) (by norm_num)
    (by
      have hsq : sqrt (4000 : ℝ) ≤ 63.3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hcb : (4000 : ℝ) ^ ((1 : ℝ) / 3) ≤ 15.9 := cb_le_of_pow3 (by norm_num) (by norm_num) (by norm_num)
      have hssq : sqrt (63.3 : ℝ) ≤ 8.0 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hscb : sqrt (15.9 : ℝ) ≤ 4.0 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hlna : log (4000 : ℝ) ≤ 8.32 := (Real.log_le_log (by norm_num) (by norm_num : (4000 : ℝ) ≤ 2 ^ 12)).trans (by rw [Real.log_pow]; push_cast; linarith [log2_bounds.2])
      have hlnsq : log (sqrt 4000) ≤ 4.16 := by rw [Real.log_sqrt (by norm_num)]; linarith
      have hlncb : log ((4000 : ℝ) ^ ((1 : ℝ) / 3)) ≤ 2.78 := by rw [Real.log_rpow (by norm_num)]; linarith
      exact theta_margin_check (by norm_num) hsq hcb (by norm_num) (by norm_num) hlna hlnsq hlncb (by norm_num) (by norm_num) (by nlinarith)) ht

private lemma theta_ge_085 {t : ℝ} (ht : 5000 ≤ t) : 0.85 * t ≤ Chebyshev.theta t :=
  theta_ge_of_lo (a := 5000) (c := 0.85) (by norm_num)
    (by
      have hsq : sqrt (5000 : ℝ) ≤ 70.8 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hcb : (5000 : ℝ) ^ ((1 : ℝ) / 3) ≤ 17.1 := cb_le_of_pow3 (by norm_num) (by norm_num) (by norm_num)
      have hssq : sqrt (70.8 : ℝ) ≤ 8.5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hscb : sqrt (17.1 : ℝ) ≤ 4.2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hlna : log (5000 : ℝ) ≤ 8.53 := by
        have := (log_one_add_div_one_sub_bounds (t := (5000 - 4096 : ℝ) / (5000 + 4096)) (by norm_num) (by norm_num)).2
        rw [show (1 + (5000 - 4096 : ℝ) / (5000 + 4096)) / (1 - (5000 - 4096 : ℝ) / (5000 + 4096)) = 5000 / 4096 by norm_num,
            Real.log_div (by norm_num) (by norm_num), show (4096 : ℝ) = 2 ^ 12 by norm_num, Real.log_pow] at this
        push_cast at this; linarith [log2_bounds.2]
      have hlnsq : log (sqrt 5000) ≤ 4.27 := by rw [Real.log_sqrt (by norm_num)]; linarith
      have hlncb : log ((5000 : ℝ) ^ ((1 : ℝ) / 3)) ≤ 2.85 := by rw [Real.log_rpow (by norm_num)]; linarith
      exact theta_margin_check (by norm_num) hsq hcb (by norm_num) (by norm_num) hlna hlnsq hlncb (by norm_num) (by norm_num) (by nlinarith)) ht

private lemma theta_ge_086 {t : ℝ} (ht : 6000 ≤ t) : 0.86 * t ≤ Chebyshev.theta t :=
  theta_ge_of_lo (a := 6000) (c := 0.86) (by norm_num)
    (by
      have hsq : sqrt (6000 : ℝ) ≤ 77.5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hcb : (6000 : ℝ) ^ ((1 : ℝ) / 3) ≤ 18.2 := cb_le_of_pow3 (by norm_num) (by norm_num) (by norm_num)
      have hssq : sqrt (77.5 : ℝ) ≤ 8.81 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hscb : sqrt (18.2 : ℝ) ≤ 4.27 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hlna : log (6000 : ℝ) ≤ 8.71 := by
        have := (log_one_add_div_one_sub_bounds (t := (6000 - 4096 : ℝ) / (6000 + 4096)) (by norm_num) (by norm_num)).2
        rw [show (1 + (6000 - 4096 : ℝ) / (6000 + 4096)) / (1 - (6000 - 4096 : ℝ) / (6000 + 4096)) = 6000 / 4096 by norm_num,
            Real.log_div (by norm_num) (by norm_num), show (4096 : ℝ) = 2 ^ 12 by norm_num, Real.log_pow] at this
        push_cast at this; linarith [log2_bounds.2]
      have hlnsq : log (sqrt 6000) ≤ 4.36 := by rw [Real.log_sqrt (by norm_num)]; linarith
      have hlncb : log ((6000 : ℝ) ^ ((1 : ℝ) / 3)) ≤ 2.91 := by rw [Real.log_rpow (by norm_num)]; linarith
      exact theta_margin_check (by norm_num) hsq hcb (by norm_num) (by norm_num) hlna hlnsq hlncb (by norm_num) (by norm_num) (by nlinarith)) ht

private lemma theta_ge_0875 {t : ℝ} (ht : 10000 ≤ t) : 0.875 * t ≤ Chebyshev.theta t :=
  theta_ge_of_lo (a := 10000) (c := 0.875) (by norm_num)
    (by
      have hsq : sqrt (10000 : ℝ) ≤ 100 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hcb : (10000 : ℝ) ^ ((1 : ℝ) / 3) ≤ 21.6 := cb_le_of_pow3 (by norm_num) (by norm_num) (by norm_num)
      have hssq : sqrt (100 : ℝ) ≤ 10 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hscb : sqrt (21.6 : ℝ) ≤ 4.7 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hlna : log (10000 : ℝ) ≤ 9.24 := (log_ub_of_2pow (x := 10000) (r := 10000 / 8192) (k := 13) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
      have hlnsq : log (sqrt 10000) ≤ 4.62 := by rw [Real.log_sqrt (by norm_num)]; linarith
      have hlncb : log ((10000 : ℝ) ^ ((1 : ℝ) / 3)) ≤ 3.08 := by rw [Real.log_rpow (by norm_num)]; linarith
      exact theta_margin_check (by norm_num) hsq hcb (by norm_num) (by norm_num) hlna hlnsq hlncb (by norm_num) (by norm_num) (by nlinarith)) ht

private lemma theta_ge_089 {t : ℝ} (ht : 20000 ≤ t) : 0.89 * t ≤ Chebyshev.theta t :=
  theta_ge_of_lo (a := 20000) (c := 0.89) (by norm_num)
    (by
      have hsq : sqrt (20000 : ℝ) ≤ 141.5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hcb : (20000 : ℝ) ^ ((1 : ℝ) / 3) ≤ 27.2 := cb_le_of_pow3 (by norm_num) (by norm_num) (by norm_num)
      have hssq : sqrt (141.5 : ℝ) ≤ 11.9 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hscb : sqrt (27.2 : ℝ) ≤ 5.3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hlna : log (20000 : ℝ) ≤ 9.93 := (log_ub_of_2pow (x := 20000) (r := 20000 / 16384) (k := 14) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
      have hlnsq : log (sqrt 20000) ≤ 4.97 := by rw [Real.log_sqrt (by norm_num)]; linarith
      have hlncb : log ((20000 : ℝ) ^ ((1 : ℝ) / 3)) ≤ 3.31 := by rw [Real.log_rpow (by norm_num)]; linarith
      exact theta_margin_check (by norm_num) hsq hcb (by norm_num) (by norm_num) hlna hlnsq hlncb (by norm_num) (by norm_num) (by nlinarith)) ht

private lemma theta_ge_0905 {t : ℝ} (ht : 50000 ≤ t) : 0.905 * t ≤ Chebyshev.theta t :=
  theta_ge_of_lo (a := 50000) (c := 0.905) (by norm_num)
    (by
      have hsq : sqrt (50000 : ℝ) ≤ 223.7 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hcb : (50000 : ℝ) ^ ((1 : ℝ) / 3) ≤ 36.9 := cb_le_of_pow3 (by norm_num) (by norm_num) (by norm_num)
      have hssq : sqrt (223.7 : ℝ) ≤ 15.0 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hscb : sqrt (36.9 : ℝ) ≤ 6.1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hlna : log (50000 : ℝ) ≤ 10.94 := (log_ub_of_2pow (x := 50000) (r := 50000 / 32768) (k := 15) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
      have hlnsq : log (sqrt 50000) ≤ 5.47 := by rw [Real.log_sqrt (by norm_num)]; linarith
      have hlncb : log ((50000 : ℝ) ^ ((1 : ℝ) / 3)) ≤ 3.65 := by rw [Real.log_rpow (by norm_num)]; linarith
      exact theta_margin_check (by norm_num) hsq hcb (by norm_num) (by norm_num) hlna hlnsq hlncb (by norm_num) (by norm_num) (by nlinarith)) ht

private lemma theta_ge_0918 {t : ℝ} (ht : 1000000 ≤ t) : 0.918 * t ≤ Chebyshev.theta t :=
  theta_ge_of_lo (a := 1000000) (c := 0.918) (by norm_num)
    (by
      have hsq : sqrt (1000000 : ℝ) ≤ 1000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hcb : (1000000 : ℝ) ^ ((1 : ℝ) / 3) ≤ 100 := cb_le_of_pow3 (by norm_num) (by norm_num) (by norm_num)
      have hssq : sqrt (1000 : ℝ) ≤ 31.7 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hscb : sqrt (100 : ℝ) ≤ 10 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hlna : log (1000000 : ℝ) ≤ 13.87 := (Real.log_le_log (by norm_num) (by norm_num : (1000000 : ℝ) ≤ 2 ^ 20)).trans (by rw [Real.log_pow]; push_cast; linarith [log2_bounds.2])
      have hlnsq : log (sqrt 1000000) ≤ 6.94 := by rw [Real.log_sqrt (by norm_num)]; linarith
      have hlncb : log ((1000000 : ℝ) ^ ((1 : ℝ) / 3)) ≤ 4.63 := by rw [Real.log_rpow (by norm_num)]; linarith
      exact theta_margin_check (by norm_num) hsq hcb (by norm_num) (by norm_num) hlna hlnsq hlncb (by norm_num) (by norm_num) (by nlinarith)) ht

private lemma gVal_7 : gVal 7 = 1089 := by decide
private lemma gVal_8 : gVal 8 = 2283 := by decide
private lemma gVal_9 : gVal 9 = 7129 := by decide
private lemma gVal_10 : gVal 10 = 7381 := by decide

private lemma lcmUpto_16_eq : Nat.lcmUpto 16 = 720720 := by
  have h1 : ∀ n : ℕ, Nat.lcmUpto (n + 1) = Nat.lcm (Nat.lcmUpto n) (n + 1) := by
    intro n; unfold Nat.lcmUpto
    have hI : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.lcm_insert, Nat.lcm_comm]; rfl
  have h0 : Nat.lcmUpto 0 = 1 := by decide
  simp only [h1, h0]; norm_num

private lemma gVal_eq_sum_div (m : ℕ) (L : ℕ) (hL : Nat.lcmUpto m = L) :
    gVal m = ∑ j ∈ Finset.Icc 1 m, L / j := by unfold gVal; rw [hL]

private lemma gVal_11 : gVal 11 = 83711 := by
  rw [gVal_eq_sum_div 11 (Nat.lcmUpto 11) rfl]
  have hL : Nat.lcmUpto 11 = 27720 := by decide
  rw [hL]; norm_num [Finset.sum_Icc_succ_top]

private lemma gVal_13 : gVal 13 = 1145993 := by
  have hL : Nat.lcmUpto 13 = 360360 := by
    have : Nat.lcmUpto 11 = 27720 := by decide
    have h1 : ∀ n : ℕ, Nat.lcmUpto (n + 1) = Nat.lcm (Nat.lcmUpto n) (n + 1) := fun n => by
      unfold Nat.lcmUpto
      rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.lcm_insert, Nat.lcm_comm]; rfl
    rw [h1 12, h1 11, this]; norm_num
  rw [gVal_eq_sum_div 13 360360 hL]; norm_num [Finset.sum_Icc_succ_top]

private lemma gVal_14 : gVal 14 = 1171733 := by
  have hL : Nat.lcmUpto 14 = 360360 := by
    have h1 : Nat.lcmUpto 14 = Nat.lcm (Nat.lcmUpto 13) 14 := by
      unfold Nat.lcmUpto
      rw [show Finset.Icc 1 14 = insert 14 (Finset.Icc 1 13) by ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.lcm_insert, Nat.lcm_comm]; rfl
    have h13 : Nat.lcmUpto 13 = 360360 := by
      have h11 : Nat.lcmUpto 11 = 27720 := by decide
      have hstep : ∀ n : ℕ, Nat.lcmUpto (n + 1) = Nat.lcm (Nat.lcmUpto n) (n + 1) := fun n => by
        unfold Nat.lcmUpto
        rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.lcm_insert, Nat.lcm_comm]; rfl
      rw [hstep 12, hstep 11, h11]; norm_num
    rw [h1, h13]; norm_num
  rw [gVal_eq_sum_div 14 360360 hL]; norm_num [Finset.sum_Icc_succ_top]

private lemma gVal_16 : gVal 16 = 2436559 := by
  rw [gVal_eq_sum_div 16 720720 lcmUpto_16_eq]; norm_num [Finset.sum_Icc_succ_top]

private lemma pi_gVal_7 : Nat.primeCounting (gVal 7) ≤ 292 := by
  rw [gVal_7]; exact (primeCounting_le_sieve210 1089).trans (by norm_num)
private lemma pi_gVal_8 : Nat.primeCounting (gVal 8) ≤ 532 := by
  rw [gVal_8]; exact (primeCounting_le_sieve210 2283).trans (by norm_num)
private lemma pi_gVal_9 : Nat.primeCounting (gVal 9) ≤ 1636 := by
  rw [gVal_9]; exact (primeCounting_le_sieve210 7129).trans (by norm_num)
private lemma pi_gVal_10 : Nat.primeCounting (gVal 10) ≤ 1732 := by
  rw [gVal_10]; exact (primeCounting_le_sieve210 7381).trans (by norm_num)

private lemma pi_gVal_mathlib_ub (n B : ℕ) (ln sq : ℝ) (hn : 4 ≤ n) (hln : ln ≤ log (n : ℝ)) (hln_pos : 0 < ln)
    (hsq : sqrt (n : ℝ) ≤ sq) (hnum : 2 * 1.3863 * (n : ℝ) / ln + sq ≤ B) :
    (Nat.primeCounting n : ℝ) ≤ B := by
  have hpi := primeCounting_le_mathlib (x := (n : ℝ)) (by exact_mod_cast hn)
  rw [Nat.floor_natCast] at hpi
  have hlog4 : log (4 : ℝ) ≤ 1.3863 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
  have h1 : 2 * log 4 * (n : ℝ) / log (n : ℝ) ≤ 2 * 1.3863 * (n : ℝ) / ln :=
    div_le_div₀ (by positivity) (by nlinarith) hln_pos hln
  linarith

private lemma pi_gVal_11 : (Nat.primeCounting (gVal 11) : ℝ) ≤ 20767 := by
  rw [gVal_11]
  refine pi_gVal_mathlib_ub 83711 20767 11.335 290 (by omega) ?_ (by norm_num)
    (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (by norm_num)
  exact log_nat_ge_of_pow2 (n := 83711) (k := 16) (t := (83711 - 65536 : ℝ) / (83711 + 65536))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma pi_gVal_13 : (Nat.primeCounting (gVal 13) : ℝ) ≤ 228825 := by
  rw [gVal_13]
  refine pi_gVal_mathlib_ub 1145993 228825 13.951 1071 (by omega) ?_ (by norm_num)
    (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (by norm_num)
  exact log_nat_ge_of_pow2 (n := 1145993) (k := 20) (t := (1145993 - 1048576 : ℝ) / (1145993 + 1048576))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma pi_gVal_14 : (Nat.primeCounting (gVal 14) : ℝ) ≤ 233586 := by
  rw [gVal_14]
  refine pi_gVal_mathlib_ub 1171733 233586 13.973 1083 (by omega) ?_ (by norm_num)
    (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (by norm_num)
  exact log_nat_ge_of_pow2 (n := 1171733) (k := 20) (t := (1171733 - 1048576 : ℝ) / (1171733 + 1048576))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma pi_gVal_16 : (Nat.primeCounting (gVal 16) : ℝ) ≤ 460940 := by
  rw [gVal_16]
  refine pi_gVal_mathlib_ub 2436559 460940 14.706 1561 (by omega) ?_ (by norm_num)
    (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (by norm_num)
  exact log_nat_ge_of_pow2 (n := 2436559) (k := 21) (t := (2436559 - 2097152 : ℝ) / (2436559 + 2097152))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Single term lower bound for `ms` sums on `[lo, hi]`. -/
private lemma ms_term_lb {lo hi a c x : ℝ} {m : ℕ} (hm : 1 ≤ m) (ha : 2 ≤ a) (hc : 0 < c)
    (hlo : lo ≤ x) (hhi : x ≤ hi) (ham : a ≤ lo / (m : ℝ))
    (hθ : ∀ t : ℝ, a ≤ t → c * t ≤ Chebyshev.theta t) :
    (c / (m : ℝ)) * (1 + log (m : ℝ) / log (hi / (m : ℝ))) * (1 + (1 - (m : ℝ) * a / lo) / log (hi / (m : ℝ))) ≤
      (log x / x) * (Nat.primeCounting ⌊x / (m : ℝ)⌋₊ : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hlo_pos : 0 < lo := by have := (le_div_iff₀ hm_pos).mp ham; nlinarith
  have hx_pos : 0 < x := lt_of_lt_of_le hlo_pos hlo
  have hxm_ge_a : a ≤ x / m := ham.trans (div_le_div_of_nonneg_right hlo hm_pos.le)
  have hxm_ge2 : 2 ≤ x / m := ha.trans hxm_ge_a
  have hhim_ge : x / m ≤ hi / m := div_le_div_of_nonneg_right hhi hm_pos.le
  have hlog_xm : 0 < log (x / m) := Real.log_pos (by linarith)
  have hlog_him : 0 < log (hi / m) := Real.log_pos (by linarith)
  have hlog_le : log (x / m) ≤ log (hi / m) := Real.log_le_log (by linarith) hhim_ge
  have hpi := pi_ge_of_theta_ge hc ha hxm_ge_a hθ
  have hfac1 : 1 + log (m : ℝ) / log (hi / m) ≤ log x / log (x / m) := by
    rw [show log x / log (x / m) = 1 + log (m : ℝ) / log (x / m) by
      have hne : log x - log (m : ℝ) ≠ 0 := by rw [← Real.log_div hx_pos.ne' hm_pos.ne']; exact hlog_xm.ne'
      rw [Real.log_div hx_pos.ne' hm_pos.ne']; field_simp; ring]
    gcongr
  have hfac2 : 1 + (1 - (m : ℝ) * a / lo) / log (hi / m) ≤ 1 + (1 - a / (x / m)) / log (x / m) := by
    have h1 : (m : ℝ) * a / lo = a / (lo / m) := by field_simp
    have h2 : a / (x / m) ≤ a / (lo / m) := div_le_div_of_nonneg_left (by linarith) (by linarith) (div_le_div_of_nonneg_right hlo hm_pos.le)
    have h3 : 0 ≤ 1 - a / (lo / m) := by have := (div_le_one (by linarith : 0 < lo / m)).mpr ham; linarith
    rw [h1]
    have h4 : (1 - a / (lo / m)) / log (hi / m) ≤ (1 - a / (lo / m)) / log (x / m) :=
      div_le_div_of_nonneg_left h3 hlog_xm hlog_le
    have h5 : (1 - a / (lo / m)) / log (x / m) ≤ (1 - a / (x / m)) / log (x / m) :=
      div_le_div_of_nonneg_right (by linarith) hlog_xm.le
    linarith
  have hnn1 : 0 ≤ 1 + log (m : ℝ) / log (hi / m) := by
    have := Real.log_nonneg (by exact_mod_cast hm : (1 : ℝ) ≤ m); positivity
  have hnn2 : 0 ≤ 1 + (1 - (m : ℝ) * a / lo) / log (hi / m) := by
    have h1 : (m : ℝ) * a / lo ≤ 1 := by
      rw [div_le_one hlo_pos]; have := (le_div_iff₀ hm_pos).mp ham; linarith
    have : 0 ≤ 1 - (m : ℝ) * a / lo := by linarith
    positivity
  calc (c / m) * (1 + log (m : ℝ) / log (hi / m)) * (1 + (1 - (m : ℝ) * a / lo) / log (hi / m))
      ≤ (c / m) * (log x / log (x / m)) * (1 + (1 - a / (x / m)) / log (x / m)) := by
        have h1_nn : 0 ≤ log x / log (x / m) := by linarith [hfac1, hnn1]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hfac1 (by positivity)) hfac2 hnn2 (by positivity)
    _ = (log x / x) * (c * (1 + (1 - a / (x / m)) / log (x / m)) * (x / m) / log (x / m)) := by
        have hx0 : x ≠ 0 := hx_pos.ne'
        have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
        have hl0 : log (x / m) ≠ 0 := hlog_xm.ne'
        field_simp
    _ ≤ (log x / x) * (Nat.primeCounting ⌊x / m⌋₊ : ℝ) :=
        mul_le_mul_of_nonneg_left hpi (div_nonneg (lt_of_lt_of_le hlog_xm (Real.log_le_log (by linarith) (div_le_self hx_pos.le (by exact_mod_cast hm)))).le hx_pos.le)

private lemma ms_term_lb_inf {a c x : ℝ} {m : ℕ} (hm : 1 ≤ m) (ha : 2 ≤ a) (hc : 0 < c)
    (ham : a ≤ x / (m : ℝ)) (hθ : ∀ t : ℝ, a ≤ t → c * t ≤ Chebyshev.theta t) :
    c / (m : ℝ) ≤ (log x / x) * (Nat.primeCounting ⌊x / (m : ℝ)⌋₊ : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hx_pos : 0 < x := by have := (le_div_iff₀ hm_pos).mp ham; nlinarith
  have hxm_ge2 : 2 ≤ x / m := ha.trans ham
  have hlog_xm : 0 < log (x / m) := Real.log_pos (by linarith)
  have hlog_le : log (x / m) ≤ log x := Real.log_le_log (by linarith) (div_le_self hx_pos.le (by exact_mod_cast hm))
  have hpi := pi_ge_of_theta_ge hc ha ham hθ
  have hlogx_pos : 0 < log x := lt_of_lt_of_le hlog_xm hlog_le
  have hbon : 0 ≤ (1 - a / (x / m)) / log (x / m) :=
    div_nonneg (by have := (div_le_one (by linarith : 0 < x / m)).mpr ham; linarith) hlog_xm.le
  calc c / m = (log x / x) * (c * (x / m) / log x) := by
        have hx0 := hx_pos.ne'; have hm0 := hm_pos.ne'; have hl0 := hlogx_pos.ne'; field_simp
    _ ≤ (log x / x) * (c * (1 + (1 - a / (x / m)) / log (x / m)) * (x / m) / log (x / m)) := by
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hlogx_pos.le hx_pos.le)
        calc c * (x / m) / log x ≤ c * (x / m) / log (x / m) :=
              div_le_div_of_nonneg_left (by positivity) hlog_xm hlog_le
          _ ≤ c * (1 + (1 - a / (x / m)) / log (x / m)) * (x / m) / log (x / m) :=
              div_le_div_of_nonneg_right (by
                have hcxm : 0 ≤ c * (x / m) := by positivity
                nlinarith) hlog_xm.le
    _ ≤ (log x / x) * (Nat.primeCounting ⌊x / m⌋₊ : ℝ) := mul_le_mul_of_nonneg_left hpi (div_nonneg hlogx_pos.le hx_pos.le)

private lemma log_div_x_anti {a x : ℝ} (ha : exp 1 ≤ a) (hax : a ≤ x) :
    log x / x ≤ log a / a := by
  have ha0 : 0 < a := lt_of_lt_of_le (Real.exp_pos 1) ha
  have hx0 : 0 < x := lt_of_lt_of_le ha0 hax
  have h1 := Real.log_le_sub_one_of_pos (x := x / a) (by positivity)
  rw [Real.log_div hx0.ne' ha0.ne'] at h1
  have hla : 1 ≤ log a := (Real.le_log_iff_exp_le ha0).mpr ha
  have hm : a * (log x - log a) ≤ x - a := by
    have := mul_le_mul_of_nonneg_left h1 ha0.le
    have ha_ne := ha0.ne'; field_simp at this ⊢; linarith
  rw [div_le_div_iff₀ hx0 ha0]; nlinarith

private lemma G_ge_ms5 {lo hi a c val z : ℝ} (ha : 2 ≤ a) (hc : 0 < c)
    (hlo : lo ≤ exp (exp z)) (hhi : exp (exp z) ≤ hi) (ham : a ≤ lo / 5)
    (hθ : ∀ t : ℝ, a ≤ t → c * t ≤ Chebyshev.theta t)
    (hval : val ≤ (∑ m ∈ ({1, 2, 3, 4, 5} : Finset ℕ),
        (c / (m : ℝ)) * (1 + log (m : ℝ) / log (hi / (m : ℝ))) * (1 + (1 - (m : ℝ) * a / lo) / log (hi / (m : ℝ)))) -
      49 * (log lo / lo)) :
    val ≤ G z := by
  set x := exp (exp z)
  have hlo_ge10 : 10 ≤ lo := by linarith
  have hS := sum_pi_sub_pi_gVal_le_UCard (M := ({1, 2, 3, 4, 5} : Finset ℕ)) (x := x) (by linarith)
    (fun m hm => mem_U_of_16 m (by simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl <;> decide))
  have hx_pos : 0 < x := by positivity
  have hlog_pos : 0 < log x := Real.log_pos (by linarith)
  rw [G_eq_log_div_mul]
  have hpen_le : (∑ m ∈ ({1, 2, 3, 4, 5} : Finset ℕ), (Nat.primeCounting (gVal m) : ℝ)) ≤ 49 := by
    simp only [Finset.sum_insert (by decide : (1:ℕ) ∉ ({2,3,4,5}:Finset ℕ)),
      Finset.sum_insert (by decide : (2:ℕ) ∉ ({3,4,5}:Finset ℕ)),
      Finset.sum_insert (by decide : (3:ℕ) ∉ ({4,5}:Finset ℕ)),
      Finset.sum_insert (by decide : (4:ℕ) ∉ ({5}:Finset ℕ)), Finset.sum_singleton]
    have h1 : (Nat.primeCounting (gVal 1) : ℝ) ≤ 0 := by exact_mod_cast pi_gVal_1
    have h2 : (Nat.primeCounting (gVal 2) : ℝ) ≤ 2 := by exact_mod_cast pi_gVal_2
    have h3 : (Nat.primeCounting (gVal 3) : ℝ) ≤ 5 := by exact_mod_cast pi_gVal_3
    have h4 : (Nat.primeCounting (gVal 4) : ℝ) ≤ 9 := by exact_mod_cast pi_gVal_4
    have h5 : (Nat.primeCounting (gVal 5) : ℝ) ≤ 33 := by exact_mod_cast pi_gVal_5
    linarith
  have hsum_lb : ∑ m ∈ ({1, 2, 3, 4, 5} : Finset ℕ),
        (c / (m : ℝ)) * (1 + log (m : ℝ) / log (hi / (m : ℝ))) * (1 + (1 - (m : ℝ) * a / lo) / log (hi / (m : ℝ))) ≤
      ∑ m ∈ ({1, 2, 3, 4, 5} : Finset ℕ), (log x / x) * (Nat.primeCounting ⌊x / (m : ℝ)⌋₊ : ℝ) := by
    refine Finset.sum_le_sum fun m hm => ?_
    have hbounds : 1 ≤ m ∧ m ≤ 5 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl <;> omega
    exact ms_term_lb hbounds.1 ha hc hlo hhi (ham.trans (div_le_div_of_nonneg_left (by linarith) (by exact_mod_cast hbounds.1) (by exact_mod_cast hbounds.2))) hθ
  have hpen : (log x / x) * ∑ m ∈ ({1, 2, 3, 4, 5} : Finset ℕ), (Nat.primeCounting (gVal m) : ℝ) ≤ 49 * (log lo / lo) := by
    have h1 := log_div_x_anti (by linarith [Real.exp_one_lt_d9]) hlo
    nlinarith [div_nonneg hlog_pos.le hx_pos.le]
  have hcomb := mul_le_mul_of_nonneg_left hS (div_nonneg hlog_pos.le hx_pos.le)
  rw [Finset.sum_sub_distrib, mul_sub, Finset.mul_sum] at hcomb
  linarith

private lemma G_ge_ms9 {lo hi a c val z : ℝ} (ha : 2 ≤ a) (hc : 0 < c)
    (hlo : lo ≤ exp (exp z)) (hhi : exp (exp z) ≤ hi) (ham : a ≤ lo / 10)
    (hθ : ∀ t : ℝ, a ≤ t → c * t ≤ Chebyshev.theta t)
    (hval : val ≤ (∑ m ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 10} : Finset ℕ),
        (c / (m : ℝ)) * (1 + log (m : ℝ) / log (hi / (m : ℝ))) * (1 + (1 - (m : ℝ) * a / lo) / log (hi / (m : ℝ)))) -
      4241 * (log lo / lo)) :
    val ≤ G z := by
  set x := exp (exp z)
  have hlo_ge : 20 ≤ lo := by linarith
  have hS := sum_pi_sub_pi_gVal_le_UCard (M := ({1, 2, 3, 4, 5, 7, 8, 9, 10} : Finset ℕ)) (x := x) (by linarith)
    (fun m hm => mem_U_of_16 m (by simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))
  have hx_pos : 0 < x := by positivity
  have hlog_pos : 0 < log x := Real.log_pos (by linarith)
  rw [G_eq_log_div_mul]
  have hpen_le : (∑ m ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 10} : Finset ℕ), (Nat.primeCounting (gVal m) : ℝ)) ≤ 4241 := by
    simp only [Finset.sum_insert (by decide : (1:ℕ) ∉ ({2,3,4,5,7,8,9,10}:Finset ℕ)),
      Finset.sum_insert (by decide : (2:ℕ) ∉ ({3,4,5,7,8,9,10}:Finset ℕ)),
      Finset.sum_insert (by decide : (3:ℕ) ∉ ({4,5,7,8,9,10}:Finset ℕ)),
      Finset.sum_insert (by decide : (4:ℕ) ∉ ({5,7,8,9,10}:Finset ℕ)),
      Finset.sum_insert (by decide : (5:ℕ) ∉ ({7,8,9,10}:Finset ℕ)),
      Finset.sum_insert (by decide : (7:ℕ) ∉ ({8,9,10}:Finset ℕ)),
      Finset.sum_insert (by decide : (8:ℕ) ∉ ({9,10}:Finset ℕ)),
      Finset.sum_insert (by decide : (9:ℕ) ∉ ({10}:Finset ℕ)), Finset.sum_singleton]
    have h1 : (Nat.primeCounting (gVal 1) : ℝ) ≤ 0 := by exact_mod_cast pi_gVal_1
    have h2 : (Nat.primeCounting (gVal 2) : ℝ) ≤ 2 := by exact_mod_cast pi_gVal_2
    have h3 : (Nat.primeCounting (gVal 3) : ℝ) ≤ 5 := by exact_mod_cast pi_gVal_3
    have h4 : (Nat.primeCounting (gVal 4) : ℝ) ≤ 9 := by exact_mod_cast pi_gVal_4
    have h5 : (Nat.primeCounting (gVal 5) : ℝ) ≤ 33 := by exact_mod_cast pi_gVal_5
    have h7 : (Nat.primeCounting (gVal 7) : ℝ) ≤ 292 := by exact_mod_cast pi_gVal_7
    have h8 : (Nat.primeCounting (gVal 8) : ℝ) ≤ 532 := by exact_mod_cast pi_gVal_8
    have h9 : (Nat.primeCounting (gVal 9) : ℝ) ≤ 1636 := by exact_mod_cast pi_gVal_9
    have h10 : (Nat.primeCounting (gVal 10) : ℝ) ≤ 1732 := by exact_mod_cast pi_gVal_10
    linarith
  have hsum_lb : ∑ m ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 10} : Finset ℕ),
        (c / (m : ℝ)) * (1 + log (m : ℝ) / log (hi / (m : ℝ))) * (1 + (1 - (m : ℝ) * a / lo) / log (hi / (m : ℝ))) ≤
      ∑ m ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 10} : Finset ℕ), (log x / x) * (Nat.primeCounting ⌊x / (m : ℝ)⌋₊ : ℝ) := by
    refine Finset.sum_le_sum fun m hm => ?_
    have hbounds : 1 ≤ m ∧ m ≤ 10 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    exact ms_term_lb hbounds.1 ha hc hlo hhi (ham.trans (div_le_div_of_nonneg_left (by linarith) (by exact_mod_cast hbounds.1) (by exact_mod_cast hbounds.2))) hθ
  have hpen : (log x / x) * ∑ m ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 10} : Finset ℕ), (Nat.primeCounting (gVal m) : ℝ) ≤ 4241 * (log lo / lo) := by
    have h1 := log_div_x_anti (by linarith [Real.exp_one_lt_d9]) hlo
    nlinarith [div_nonneg hlog_pos.le hx_pos.le]
  have hcomb := mul_le_mul_of_nonneg_left hS (div_nonneg hlog_pos.le hx_pos.le)
  rw [Finset.sum_sub_distrib, mul_sub, Finset.mul_sum] at hcomb
  linarith

private lemma ms13_pen_le :
    (∑ m ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16} : Finset ℕ), (Nat.primeCounting (gVal m) : ℝ)) ≤ 948359 := by
  simp only [Finset.sum_insert (by decide : (1:ℕ) ∉ ({2,3,4,5,7,8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (2:ℕ) ∉ ({3,4,5,7,8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (3:ℕ) ∉ ({4,5,7,8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (4:ℕ) ∉ ({5,7,8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (5:ℕ) ∉ ({7,8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (7:ℕ) ∉ ({8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (8:ℕ) ∉ ({9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (9:ℕ) ∉ ({10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (10:ℕ) ∉ ({11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (11:ℕ) ∉ ({13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (13:ℕ) ∉ ({14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (14:ℕ) ∉ ({16}:Finset ℕ)), Finset.sum_singleton]
  have h1 : (Nat.primeCounting (gVal 1) : ℝ) ≤ 0 := by exact_mod_cast pi_gVal_1
  have h2 : (Nat.primeCounting (gVal 2) : ℝ) ≤ 2 := by exact_mod_cast pi_gVal_2
  have h3 : (Nat.primeCounting (gVal 3) : ℝ) ≤ 5 := by exact_mod_cast pi_gVal_3
  have h4 : (Nat.primeCounting (gVal 4) : ℝ) ≤ 9 := by exact_mod_cast pi_gVal_4
  have h5 : (Nat.primeCounting (gVal 5) : ℝ) ≤ 33 := by exact_mod_cast pi_gVal_5
  have h7 : (Nat.primeCounting (gVal 7) : ℝ) ≤ 292 := by exact_mod_cast pi_gVal_7
  have h8 : (Nat.primeCounting (gVal 8) : ℝ) ≤ 532 := by exact_mod_cast pi_gVal_8
  have h9 : (Nat.primeCounting (gVal 9) : ℝ) ≤ 1636 := by exact_mod_cast pi_gVal_9
  have h10 : (Nat.primeCounting (gVal 10) : ℝ) ≤ 1732 := by exact_mod_cast pi_gVal_10
  linarith [pi_gVal_11, pi_gVal_13, pi_gVal_14, pi_gVal_16]

private lemma G_ge_ms13 {lo hi a c val z : ℝ} (ha : 2 ≤ a) (hc : 0 < c)
    (hlo : lo ≤ exp (exp z)) (hhi : exp (exp z) ≤ hi) (ham : a ≤ lo / 16)
    (hθ : ∀ t : ℝ, a ≤ t → c * t ≤ Chebyshev.theta t)
    (hval : val ≤ (∑ m ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16} : Finset ℕ),
        (c / (m : ℝ)) * (1 + log (m : ℝ) / log (hi / (m : ℝ))) * (1 + (1 - (m : ℝ) * a / lo) / log (hi / (m : ℝ)))) -
      948359 * (log lo / lo)) :
    val ≤ G z := by
  set x := exp (exp z)
  have hlo_ge : 32 ≤ lo := by linarith
  have hS := sum_pi_sub_pi_gVal_le_UCard (M := ({1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16} : Finset ℕ)) (x := x) (by linarith)
    (fun m hm => mem_U_of_16 m (by simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))
  have hx_pos : 0 < x := by positivity
  have hlog_pos : 0 < log x := Real.log_pos (by linarith)
  rw [G_eq_log_div_mul]
  have hsum_lb : ∑ m ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16} : Finset ℕ),
        (c / (m : ℝ)) * (1 + log (m : ℝ) / log (hi / (m : ℝ))) * (1 + (1 - (m : ℝ) * a / lo) / log (hi / (m : ℝ))) ≤
      ∑ m ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16} : Finset ℕ), (log x / x) * (Nat.primeCounting ⌊x / (m : ℝ)⌋₊ : ℝ) := by
    refine Finset.sum_le_sum fun m hm => ?_
    have hbounds : 1 ≤ m ∧ m ≤ 16 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    exact ms_term_lb hbounds.1 ha hc hlo hhi (ham.trans (div_le_div_of_nonneg_left (by linarith) (by exact_mod_cast hbounds.1) (by exact_mod_cast hbounds.2))) hθ
  have hpen : (log x / x) * ∑ m ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16} : Finset ℕ), (Nat.primeCounting (gVal m) : ℝ) ≤ 948359 * (log lo / lo) := by
    have h1 := log_div_x_anti (by linarith [Real.exp_one_lt_d9]) hlo
    nlinarith [ms13_pen_le, div_nonneg hlog_pos.le hx_pos.le]
  have hcomb := mul_le_mul_of_nonneg_left hS (div_nonneg hlog_pos.le hx_pos.le)
  rw [Finset.sum_sub_distrib, mul_sub, Finset.mul_sum] at hcomb
  linarith

private lemma G_ge_ms13_inf {z : ℝ} (hlo : (2 : ℝ) * 10 ^ 9 ≤ exp (exp z)) : (2.81 : ℝ) ≤ G z := by
  set x := exp (exp z)
  have hS := sum_pi_sub_pi_gVal_le_UCard (M := ({1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16} : Finset ℕ)) (x := x) (by linarith)
    (fun m hm => mem_U_of_16 m (by simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))
  have hx_pos : 0 < x := by positivity
  have hlog_pos : 0 < log x := Real.log_pos (by linarith)
  rw [G_eq_log_div_mul]
  have hsum_lb : (0.9205 : ℝ) * (∑ m ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16} : Finset ℕ), (1 : ℝ) / (m : ℝ)) ≤
      ∑ m ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16} : Finset ℕ), (log x / x) * (Nat.primeCounting ⌊x / (m : ℝ)⌋₊ : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    have hbounds : 1 ≤ m ∧ m ≤ 16 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hbounds.1
    have h := ms_term_lb_inf hbounds.1 (a := 10 ^ 8) (c := 0.9205) (x := x) (by norm_num) (by norm_num)
      (by
        have hm_r : (m : ℝ) ≤ 16 := by exact_mod_cast hbounds.2
        rw [le_div_iff₀ hm_pos]; nlinarith)
      (fun _ ht => theta_ge_0920 ht)
    rwa [mul_one_div]
  have hsum_num : (2.8204 : ℝ) ≤ 0.9205 * ∑ m ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16} : Finset ℕ), (1 : ℝ) / (m : ℝ) := by
    have hs : ∑ m ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16} : Finset ℕ), (1 : ℝ) / (m : ℝ) =
        1 + 1 / 2 + 1 / 3 + 1 / 4 + 1 / 5 + 1 / 7 + 1 / 8 + 1 / 9 + 1 / 10 + 1 / 11 + 1 / 13 + 1 / 14 + 1 / 16 := by
      repeat (first | rw [Finset.sum_singleton] | rw [Finset.sum_insert (by decide)])
      push_cast; ring
    rw [hs]; norm_num
  have hlog2e9 : log ((2 : ℝ) * 10 ^ 9) ≤ 21.5 := by
    exact (Real.log_le_log (by norm_num) (by norm_num : (2 : ℝ) * 10 ^ 9 ≤ 2 ^ 31)).trans
      (by rw [Real.log_pow]; push_cast; linarith [log2_bounds.2])
  have hpen : (log x / x) * ∑ m ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16} : Finset ℕ), (Nat.primeCounting (gVal m) : ℝ) ≤ 0.0103 := by
    have h1 := log_div_x_anti (by linarith [Real.exp_one_lt_d9]) hlo
    have h2 : log ((2 : ℝ) * 10 ^ 9) / ((2 : ℝ) * 10 ^ 9) ≤ 21.5 / (2 * 10 ^ 9) := by gcongr
    nlinarith [ms13_pen_le, div_nonneg hlog_pos.le hx_pos.le]
  have hcomb := mul_le_mul_of_nonneg_left hS (div_nonneg hlog_pos.le hx_pos.le)
  rw [Finset.sum_sub_distrib, mul_sub, Finset.mul_sum] at hcomb
  linarith

private lemma IG_seg_step {a b c : ℝ} (hab : a ≤ b) (hc : ∀ z : ℝ, a ≤ z → z ≤ b → c ≤ G z) :
    IG a + c * (b - a) ≤ IG b := by
  have h := IG_sub_IG (a := a) (b := b)
  have hint : c * (b - a) ≤ ∫ t in a..b, G t := by
    calc c * (b - a) = ∫ _t in a..b, c := by simp [mul_comm]
      _ ≤ ∫ t in a..b, G t :=
          intervalIntegral.integral_mono_on hab intervalIntegrable_const (G_intervalIntegrable a b) fun t ht => hc t ht.1 ht.2
  linarith

private lemma log_ub_rat {x : ℝ} {k : ℕ} {hi : ℝ} (hx : 0 < x) (h1 : (2 : ℝ) ^ k < x) (h2 : x ≤ (2 : ℝ) ^ k * 2)
    (hhi : (k : ℝ) * 0.693148 + 2 * (((x - (2 : ℝ) ^ k) / (x + (2 : ℝ) ^ k)) + ((x - (2 : ℝ) ^ k) / (x + (2 : ℝ) ^ k)) ^ 3 / 3 + ((x - (2 : ℝ) ^ k) / (x + (2 : ℝ) ^ k)) ^ 5 / 5 + ((x - (2 : ℝ) ^ k) / (x + (2 : ℝ) ^ k)) ^ 7 / 7 + ((x - (2 : ℝ) ^ k) / (x + (2 : ℝ) ^ k)) ^ 9 / (9 * (1 - ((x - (2 : ℝ) ^ k) / (x + (2 : ℝ) ^ k)) ^ 2))) ≤ hi) :
    log x ≤ hi := by
  set t := (x - (2 : ℝ) ^ k) / (x + (2 : ℝ) ^ k)
  have ht0 : 0 < t := div_pos (by linarith) (by positivity)
  have ht1 : t ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hb := (log_one_add_div_one_sub_bounds ht0 ht1).2
  have hrat : (1 + t) / (1 - t) = x / (2 : ℝ) ^ k := by dsimp [t]; field_simp; ring
  rw [hrat, Real.log_div hx.ne' (by positivity), Real.log_pow] at hb
  nlinarith [log2_bounds.2, Nat.cast_nonneg (α := ℝ) k]

private def msLogLo : ℕ → ℝ
  | 1 => 0 | 2 => 0.693 | 3 => 1.098 | 4 => 1.386 | 5 => 1.609
  | 7 => 1.945 | 8 => 2.079 | 9 => 2.197 | 10 => 2.302 | 11 => 2.397
  | 13 => 2.564 | 14 => 2.639 | 16 => 2.772 | _ => 0

private lemma ms_term_sub {lo hi a c Lhi : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hlo_pos : 0 < lo) (hlohi : lo ≤ hi) (hLhi : log hi ≤ Lhi)
    (_hlm_nn : 0 ≤ msLogLo m) (hlm : msLogLo m ≤ log (m : ℝ))
    (hlog_pos : 0 < log (hi / (m : ℝ))) (hdn : 0 ≤ 1 - (m : ℝ) * a / lo) (hc : 0 < c) :
    (c / (m : ℝ)) * (1 + msLogLo m / (Lhi - msLogLo m)) * (1 + (1 - (m : ℝ) * a / lo) / (Lhi - msLogLo m)) ≤
    (c / (m : ℝ)) * (1 + log (m : ℝ) / log (hi / (m : ℝ))) * (1 + (1 - (m : ℝ) * a / lo) / log (hi / (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hhi_pos : 0 < hi := lt_of_lt_of_le hlo_pos hlohi
  have hlog_le : log (hi / (m : ℝ)) ≤ Lhi - msLogLo m := by
    rw [Real.log_div hhi_pos.ne' hm_pos.ne']; linarith
  have hL_sub_pos : 0 < Lhi - msLogLo m := lt_of_lt_of_le hlog_pos hlog_le
  have hf1 : 1 + msLogLo m / (Lhi - msLogLo m) ≤ 1 + log (m : ℝ) / log (hi / (m : ℝ)) := by
    have := div_le_div₀ (Real.log_nonneg (by exact_mod_cast hm)) hlm hlog_pos hlog_le
    linarith
  have hf2 : 1 + (1 - (m : ℝ) * a / lo) / (Lhi - msLogLo m) ≤ 1 + (1 - (m : ℝ) * a / lo) / log (hi / (m : ℝ)) := by
    have := div_le_div_of_nonneg_left hdn hlog_pos hlog_le
    linarith
  exact mul_le_mul (mul_le_mul_of_nonneg_left hf1 (by positivity)) hf2 (by positivity) (by positivity)

private lemma log_ms_bounds_lo :
    (0.693 : ℝ) ≤ log 2 ∧ (1.098 : ℝ) ≤ log 3 ∧ (1.386 : ℝ) ≤ log 4 ∧ (1.609 : ℝ) ≤ log 5 ∧
    (1.945 : ℝ) ≤ log 7 ∧ (2.079 : ℝ) ≤ log 8 ∧ (2.197 : ℝ) ≤ log 9 ∧ (2.302 : ℝ) ≤ log 10 ∧
    (2.397 : ℝ) ≤ log 11 ∧ (2.564 : ℝ) ≤ log 13 ∧ (2.639 : ℝ) ≤ log 14 ∧ (2.772 : ℝ) ≤ log 16 := by
  have h2 := log2_bounds.1; have h3 := log3_bounds.1; have h5 := log5_bounds.1
  have h4 : (1.386 : ℝ) ≤ log 4 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
  have h8 : (2.079 : ℝ) ≤ log 8 := by rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; linarith
  have h9 : (2.197 : ℝ) ≤ log 9 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
  have h10 : (2.302 : ℝ) ≤ log 10 := by rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; linarith
  have h16 : (2.772 : ℝ) ≤ log 16 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; linarith
  have h7 : (1.9459 : ℝ) ≤ log 7 := log_nat_ge_of_pow2 (n := 7) (k := 2) (t := 3 / 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 : (2.397 : ℝ) ≤ log 11 := log_nat_ge_of_pow2 (n := 11) (k := 3) (t := 3 / 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h13 : (2.564 : ℝ) ≤ log 13 := log_nat_ge_of_pow2 (n := 13) (k := 3) (t := 5 / 21) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h14 : (2.639 : ℝ) ≤ log 14 := by rw [show (14 : ℝ) = 2 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; linarith
  exact ⟨by linarith, by linarith, h4, by linarith, by linarith, h8, h9, h10, h11, h13, h14, h16⟩

private lemma msLogLo_le_log {m : ℕ} (hm : m ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16} : Finset ℕ)) :
    0 ≤ msLogLo m ∧ msLogLo m ≤ log (m : ℝ) := by
  obtain ⟨h2,h3,h4,h5,h7,h8,h9,h10,h11,h13,h14,h16⟩ := log_ms_bounds_lo
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [msLogLo] <;> norm_num at * <;> linarith

private lemma G_ge_ms5_step {lo hi a c Lhi Llo val z : ℝ} (ha : 2 ≤ a) (hc : 0 < c)
    (hlo : lo ≤ exp (exp z)) (hhi : exp (exp z) ≤ hi) (ham : a ≤ lo / 5)
    (hlo_pos : 0 < lo) (hLhi : log hi ≤ Lhi) (hLlo : log lo ≤ Llo)
    (hθ : ∀ t : ℝ, a ≤ t → c * t ≤ Chebyshev.theta t)
    (hval : val ≤ (∑ m ∈ ({1, 2, 3, 4, 5} : Finset ℕ),
        (c / (m : ℝ)) * (1 + msLogLo m / (Lhi - msLogLo m)) * (1 + (1 - (m : ℝ) * a / lo) / (Lhi - msLogLo m))) - 49 * (Llo / lo)) :
    val ≤ G z := by
  refine G_ge_ms5 ha hc hlo hhi ham hθ ?_
  have hs := Finset.sum_le_sum (s := ({1, 2, 3, 4, 5} : Finset ℕ)) fun m hm => by
    have hb : 1 ≤ m ∧ m ≤ 5 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl <;> omega
    have hm16 : m ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto
    have ⟨hnn, hle⟩ := msLogLo_le_log hm16
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hb.1
    have hlo_ge : 5 * a ≤ lo := by linarith [(le_div_iff₀ (by norm_num : (0 : ℝ) < 5)).mp ham]
    have hlog_pos : 0 < log (hi / (m : ℝ)) := Real.log_pos (by
      have hm5 : (m : ℝ) ≤ 5 := by exact_mod_cast hb.2
      rw [lt_div_iff₀ hm_pos]; linarith [hlo.trans hhi])
    have hdn : 0 ≤ 1 - (m : ℝ) * a / lo := by
      have hm5 : (m : ℝ) ≤ 5 := by exact_mod_cast hb.2
      rw [sub_nonneg, div_le_one hlo_pos]; nlinarith
    exact ms_term_sub hb.1 hlo_pos (hlo.trans hhi) hLhi hnn hle hlog_pos hdn hc
  have hpen : 49 * (log lo / lo) ≤ 49 * (Llo / lo) := by gcongr
  linarith

private lemma G_ge_ms9_step {lo hi a c Lhi Llo val z : ℝ} (ha : 2 ≤ a) (hc : 0 < c)
    (hlo : lo ≤ exp (exp z)) (hhi : exp (exp z) ≤ hi) (ham : a ≤ lo / 10)
    (hlo_pos : 0 < lo) (hLhi : log hi ≤ Lhi) (hLlo : log lo ≤ Llo)
    (hθ : ∀ t : ℝ, a ≤ t → c * t ≤ Chebyshev.theta t)
    (hval : val ≤ (∑ m ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 10} : Finset ℕ),
        (c / (m : ℝ)) * (1 + msLogLo m / (Lhi - msLogLo m)) * (1 + (1 - (m : ℝ) * a / lo) / (Lhi - msLogLo m))) - 4241 * (Llo / lo)) :
    val ≤ G z := by
  refine G_ge_ms9 ha hc hlo hhi ham hθ ?_
  have hs := Finset.sum_le_sum (s := ({1, 2, 3, 4, 5, 7, 8, 9, 10} : Finset ℕ)) fun m hm => by
    have hb : 1 ≤ m ∧ m ≤ 10 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    have hm16 : m ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto
    have ⟨hnn, hle⟩ := msLogLo_le_log hm16
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hb.1
    have hlo_ge : 10 * a ≤ lo := by linarith [(le_div_iff₀ (by norm_num : (0 : ℝ) < 10)).mp ham]
    have hlog_pos : 0 < log (hi / (m : ℝ)) := Real.log_pos (by
      have hm10 : (m : ℝ) ≤ 10 := by exact_mod_cast hb.2
      rw [lt_div_iff₀ hm_pos]; linarith [hlo.trans hhi])
    have hdn : 0 ≤ 1 - (m : ℝ) * a / lo := by
      have hm10 : (m : ℝ) ≤ 10 := by exact_mod_cast hb.2
      rw [sub_nonneg, div_le_one hlo_pos]; nlinarith
    exact ms_term_sub hb.1 hlo_pos (hlo.trans hhi) hLhi hnn hle hlog_pos hdn hc
  have hpen : 4241 * (log lo / lo) ≤ 4241 * (Llo / lo) := by gcongr
  linarith

private lemma G_ge_ms13_step {lo hi a c Lhi Llo val z : ℝ} (ha : 2 ≤ a) (hc : 0 < c)
    (hlo : lo ≤ exp (exp z)) (hhi : exp (exp z) ≤ hi) (ham : a ≤ lo / 16)
    (hlo_pos : 0 < lo) (hLhi : log hi ≤ Lhi) (hLlo : log lo ≤ Llo)
    (hθ : ∀ t : ℝ, a ≤ t → c * t ≤ Chebyshev.theta t)
    (hval : val ≤ (∑ m ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16} : Finset ℕ),
        (c / (m : ℝ)) * (1 + msLogLo m / (Lhi - msLogLo m)) * (1 + (1 - (m : ℝ) * a / lo) / (Lhi - msLogLo m))) - 948359 * (Llo / lo)) :
    val ≤ G z := by
  refine G_ge_ms13 ha hc hlo hhi ham hθ ?_
  have hs := Finset.sum_le_sum (s := ({1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16} : Finset ℕ)) fun m hm => by
    have hb : 1 ≤ m ∧ m ≤ 16 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    have ⟨hnn, hle⟩ := msLogLo_le_log hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hb.1
    have hlo_ge : 16 * a ≤ lo := by linarith [(le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).mp ham]
    have hlog_pos : 0 < log (hi / (m : ℝ)) := Real.log_pos (by
      have hm16 : (m : ℝ) ≤ 16 := by exact_mod_cast hb.2
      rw [lt_div_iff₀ hm_pos]; linarith [hlo.trans hhi])
    have hdn : 0 ≤ 1 - (m : ℝ) * a / lo := by
      have hm16 : (m : ℝ) ≤ 16 := by exact_mod_cast hb.2
      rw [sub_nonneg, div_le_one hlo_pos]; nlinarith
    exact ms_term_sub hb.1 hlo_pos (hlo.trans hhi) hLhi hnn hle hlog_pos hdn hc
  have hpen : 948359 * (log lo / lo) ≤ 948359 * (Llo / lo) := by gcongr
  linarith

private lemma G_ge_ms5_12497 {z : ℝ} (hlo : (12497 : ℝ) ≤ exp (exp z)) (hhi : exp (exp z) ≤ 25000) : (2.01 : ℝ) ≤ G z := by
  have hLhi : log (25000 : ℝ) ≤ 10.127 := log_ub_rat (x := 25000) (k := 14) (hi := 10.127) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hLlo : log (12497 : ℝ) ≤ 9.435 := log_ub_rat (x := 12497) (k := 13) (hi := 9.435) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine G_ge_ms5_step (a := 2000) (c := 0.79) (by norm_num) (by norm_num) hlo hhi (by norm_num) (by norm_num) hLhi hLlo (fun _ ht => theta_ge_079 ht) ?_
  simp only [Finset.sum_insert (by decide : (1:ℕ) ∉ ({2,3,4,5}:Finset ℕ)),
    Finset.sum_insert (by decide : (2:ℕ) ∉ ({3,4,5}:Finset ℕ)),
    Finset.sum_insert (by decide : (3:ℕ) ∉ ({4,5}:Finset ℕ)),
    Finset.sum_insert (by decide : (4:ℕ) ∉ ({5}:Finset ℕ)), Finset.sum_singleton, msLogLo]
  norm_num

private lemma G_ge_ms5_25000 {z : ℝ} (hlo : (25000 : ℝ) ≤ exp (exp z)) (hhi : exp (exp z) ≤ 40000) : (2.14 : ℝ) ≤ G z := by
  have hLhi : log (40000 : ℝ) ≤ 10.597 := log_ub_rat (x := 40000) (k := 15) (hi := 10.597) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hLlo : log (25000 : ℝ) ≤ 10.127 := log_ub_rat (x := 25000) (k := 14) (hi := 10.127) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine G_ge_ms5_step (a := 4000) (c := 0.84) (by norm_num) (by norm_num) hlo hhi (by norm_num) (by norm_num) hLhi hLlo (fun _ ht => theta_ge_084 ht) ?_
  simp only [Finset.sum_insert (by decide : (1:ℕ) ∉ ({2,3,4,5}:Finset ℕ)),
    Finset.sum_insert (by decide : (2:ℕ) ∉ ({3,4,5}:Finset ℕ)),
    Finset.sum_insert (by decide : (3:ℕ) ∉ ({4,5}:Finset ℕ)),
    Finset.sum_insert (by decide : (4:ℕ) ∉ ({5}:Finset ℕ)), Finset.sum_singleton, msLogLo]
  norm_num

private lemma G_ge_ms5_40000 {z : ℝ} (hlo : (40000 : ℝ) ≤ exp (exp z)) (hhi : exp (exp z) ≤ 100000) : (2.16 : ℝ) ≤ G z := by
  have hLhi : log (100000 : ℝ) ≤ 11.514 := log_ub_rat (x := 100000) (k := 16) (hi := 11.514) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hLlo : log (40000 : ℝ) ≤ 10.597 := log_ub_rat (x := 40000) (k := 15) (hi := 10.597) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine G_ge_ms5_step (a := 5000) (c := 0.85) (by norm_num) (by norm_num) hlo hhi (by norm_num) (by norm_num) hLhi hLlo (fun _ ht => theta_ge_085 ht) ?_
  simp only [Finset.sum_insert (by decide : (1:ℕ) ∉ ({2,3,4,5}:Finset ℕ)),
    Finset.sum_insert (by decide : (2:ℕ) ∉ ({3,4,5}:Finset ℕ)),
    Finset.sum_insert (by decide : (3:ℕ) ∉ ({4,5}:Finset ℕ)),
    Finset.sum_insert (by decide : (4:ℕ) ∉ ({5}:Finset ℕ)), Finset.sum_singleton, msLogLo]
  norm_num

private lemma G_ge_ms9_100000 {z : ℝ} (hlo : (100000 : ℝ) ≤ exp (exp z)) (hhi : exp (exp z) ≤ 160000) : (2.25 : ℝ) ≤ G z := by
  have hLhi : log (160000 : ℝ) ≤ 11.984 := log_ub_rat (x := 160000) (k := 17) (hi := 11.984) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hLlo : log (100000 : ℝ) ≤ 11.514 := log_ub_rat (x := 100000) (k := 16) (hi := 11.514) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine G_ge_ms9_step (a := 6000) (c := 0.86) (by norm_num) (by norm_num) hlo hhi (by norm_num) (by norm_num) hLhi hLlo (fun _ ht => theta_ge_086 ht) ?_
  simp only [Finset.sum_insert (by decide : (1:ℕ) ∉ ({2,3,4,5,7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (2:ℕ) ∉ ({3,4,5,7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (3:ℕ) ∉ ({4,5,7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (4:ℕ) ∉ ({5,7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (5:ℕ) ∉ ({7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (7:ℕ) ∉ ({8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (8:ℕ) ∉ ({9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (9:ℕ) ∉ ({10}:Finset ℕ)), Finset.sum_singleton, msLogLo]
  norm_num

private lemma G_ge_ms9_160000 {z : ℝ} (hlo : (160000 : ℝ) ≤ exp (exp z)) (hhi : exp (exp z) ≤ 300000) : (2.45 : ℝ) ≤ G z := by
  have hLhi : log (300000 : ℝ) ≤ 12.612 := log_ub_rat (x := 300000) (k := 18) (hi := 12.612) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hLlo : log (160000 : ℝ) ≤ 11.984 := log_ub_rat (x := 160000) (k := 17) (hi := 11.984) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine G_ge_ms9_step (a := 10000) (c := 0.875) (by norm_num) (by norm_num) hlo hhi (by norm_num) (by norm_num) hLhi hLlo (fun _ ht => theta_ge_0875 ht) ?_
  simp only [Finset.sum_insert (by decide : (1:ℕ) ∉ ({2,3,4,5,7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (2:ℕ) ∉ ({3,4,5,7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (3:ℕ) ∉ ({4,5,7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (4:ℕ) ∉ ({5,7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (5:ℕ) ∉ ({7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (7:ℕ) ∉ ({8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (8:ℕ) ∉ ({9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (9:ℕ) ∉ ({10}:Finset ℕ)), Finset.sum_singleton, msLogLo]
  norm_num

private lemma G_ge_ms9_300000 {z : ℝ} (hlo : (300000 : ℝ) ≤ exp (exp z)) (hhi : exp (exp z) ≤ 10 ^ 6) : (2.60 : ℝ) ≤ G z := by
  have hLhi : log ((10 : ℝ) ^ 6) ≤ 13.816 := log_ub_rat (x := 10 ^ 6) (k := 19) (hi := 13.816) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hLlo : log (300000 : ℝ) ≤ 12.612 := log_ub_rat (x := 300000) (k := 18) (hi := 12.612) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine G_ge_ms9_step (a := 20000) (c := 0.89) (by norm_num) (by norm_num) hlo hhi (by norm_num) (by norm_num) hLhi hLlo (fun _ ht => theta_ge_089 ht) ?_
  simp only [Finset.sum_insert (by decide : (1:ℕ) ∉ ({2,3,4,5,7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (2:ℕ) ∉ ({3,4,5,7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (3:ℕ) ∉ ({4,5,7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (4:ℕ) ∉ ({5,7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (5:ℕ) ∉ ({7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (7:ℕ) ∉ ({8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (8:ℕ) ∉ ({9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (9:ℕ) ∉ ({10}:Finset ℕ)), Finset.sum_singleton, msLogLo]
  norm_num

private lemma G_ge_ms9_1e6 {z : ℝ} (hlo : (10 : ℝ) ^ 6 ≤ exp (exp z)) (hhi : exp (exp z) ≤ 10 ^ 7) : (2.72 : ℝ) ≤ G z := by
  have hLhi : log ((10 : ℝ) ^ 7) ≤ 16.119 := log_ub_rat (x := 10 ^ 7) (k := 23) (hi := 16.119) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hLlo : log ((10 : ℝ) ^ 6) ≤ 13.816 := log_ub_rat (x := 10 ^ 6) (k := 19) (hi := 13.816) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine G_ge_ms9_step (a := 50000) (c := 0.905) (by norm_num) (by norm_num) hlo hhi (by norm_num) (by norm_num) hLhi hLlo (fun _ ht => theta_ge_0905 ht) ?_
  simp only [Finset.sum_insert (by decide : (1:ℕ) ∉ ({2,3,4,5,7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (2:ℕ) ∉ ({3,4,5,7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (3:ℕ) ∉ ({4,5,7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (4:ℕ) ∉ ({5,7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (5:ℕ) ∉ ({7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (7:ℕ) ∉ ({8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (8:ℕ) ∉ ({9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (9:ℕ) ∉ ({10}:Finset ℕ)), Finset.sum_singleton, msLogLo]
  norm_num

private lemma G_ge_ms9_1e7 {z : ℝ} (hlo : (10 : ℝ) ^ 7 ≤ exp (exp z)) (hhi : exp (exp z) ≤ 10 ^ 8) : (2.74 : ℝ) ≤ G z := by
  have hLhi : log ((10 : ℝ) ^ 8) ≤ 18.421 := log_ub_rat (x := 10 ^ 8) (k := 26) (hi := 18.421) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hLlo : log ((10 : ℝ) ^ 7) ≤ 16.119 := log_ub_rat (x := 10 ^ 7) (k := 23) (hi := 16.119) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine G_ge_ms9_step (a := 10 ^ 6) (c := 0.918) (by norm_num) (by norm_num) hlo hhi (by norm_num) (by norm_num) hLhi hLlo (fun _ ht => theta_ge_0918 (by linarith)) ?_
  simp only [Finset.sum_insert (by decide : (1:ℕ) ∉ ({2,3,4,5,7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (2:ℕ) ∉ ({3,4,5,7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (3:ℕ) ∉ ({4,5,7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (4:ℕ) ∉ ({5,7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (5:ℕ) ∉ ({7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (7:ℕ) ∉ ({8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (8:ℕ) ∉ ({9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (9:ℕ) ∉ ({10}:Finset ℕ)), Finset.sum_singleton, msLogLo]
  norm_num

private lemma G_ge_ms13_1e8 {z : ℝ} (hlo : (10 : ℝ) ^ 8 ≤ exp (exp z)) (hhi : exp (exp z) ≤ 3 * 10 ^ 8) : (2.91 : ℝ) ≤ G z := by
  have hLhi : log ((3 : ℝ) * 10 ^ 8) ≤ 19.520 := log_ub_rat (x := 3 * 10 ^ 8) (k := 28) (hi := 19.520) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hLlo : log ((10 : ℝ) ^ 8) ≤ 18.421 := log_ub_rat (x := 10 ^ 8) (k := 26) (hi := 18.421) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine G_ge_ms13_step (a := 10 ^ 6) (c := 0.918) (by norm_num) (by norm_num) hlo hhi (by norm_num) (by norm_num) hLhi hLlo (fun _ ht => theta_ge_0918 (by linarith)) ?_
  simp only [Finset.sum_insert (by decide : (1:ℕ) ∉ ({2,3,4,5,7,8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (2:ℕ) ∉ ({3,4,5,7,8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (3:ℕ) ∉ ({4,5,7,8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (4:ℕ) ∉ ({5,7,8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (5:ℕ) ∉ ({7,8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (7:ℕ) ∉ ({8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (8:ℕ) ∉ ({9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (9:ℕ) ∉ ({10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (10:ℕ) ∉ ({11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (11:ℕ) ∉ ({13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (13:ℕ) ∉ ({14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (14:ℕ) ∉ ({16}:Finset ℕ)), Finset.sum_singleton, msLogLo]
  norm_num

private lemma G_ge_ms13_3e8 {z : ℝ} (hlo : (3 : ℝ) * 10 ^ 8 ≤ exp (exp z)) (hhi : exp (exp z) ≤ 10 ^ 9) : (3.02 : ℝ) ≤ G z := by
  have hLhi : log ((10 : ℝ) ^ 9) ≤ 20.724 := log_ub_rat (x := 10 ^ 9) (k := 29) (hi := 20.724) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hLlo : log ((3 : ℝ) * 10 ^ 8) ≤ 19.520 := log_ub_rat (x := 3 * 10 ^ 8) (k := 28) (hi := 19.520) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine G_ge_ms13_step (a := 10 ^ 7) (c := 0.919) (by norm_num) (by norm_num) hlo hhi (by norm_num) (by norm_num) hLhi hLlo (fun _ ht => theta_ge_0919 ht) ?_
  simp only [Finset.sum_insert (by decide : (1:ℕ) ∉ ({2,3,4,5,7,8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (2:ℕ) ∉ ({3,4,5,7,8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (3:ℕ) ∉ ({4,5,7,8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (4:ℕ) ∉ ({5,7,8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (5:ℕ) ∉ ({7,8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (7:ℕ) ∉ ({8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (8:ℕ) ∉ ({9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (9:ℕ) ∉ ({10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (10:ℕ) ∉ ({11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (11:ℕ) ∉ ({13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (13:ℕ) ∉ ({14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (14:ℕ) ∉ ({16}:Finset ℕ)), Finset.sum_singleton, msLogLo]
  norm_num

private lemma G_ge_ms13_1e9 {z : ℝ} (hlo : (10 : ℝ) ^ 9 ≤ exp (exp z)) (hhi : exp (exp z) ≤ 2 * 10 ^ 9) : (3.04 : ℝ) ≤ G z := by
  have hLhi : log ((2 : ℝ) * 10 ^ 9) ≤ 21.417 := log_ub_rat (x := 2 * 10 ^ 9) (k := 30) (hi := 21.417) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hLlo : log ((10 : ℝ) ^ 9) ≤ 20.724 := log_ub_rat (x := 10 ^ 9) (k := 29) (hi := 20.724) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine G_ge_ms13_step (a := 10 ^ 7) (c := 0.919) (by norm_num) (by norm_num) hlo hhi (by norm_num) (by norm_num) hLhi hLlo (fun _ ht => theta_ge_0919 (by linarith)) ?_
  simp only [Finset.sum_insert (by decide : (1:ℕ) ∉ ({2,3,4,5,7,8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (2:ℕ) ∉ ({3,4,5,7,8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (3:ℕ) ∉ ({4,5,7,8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (4:ℕ) ∉ ({5,7,8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (5:ℕ) ∉ ({7,8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (7:ℕ) ∉ ({8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (8:ℕ) ∉ ({9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (9:ℕ) ∉ ({10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (10:ℕ) ∉ ({11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (11:ℕ) ∉ ({13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (13:ℕ) ∉ ({14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (14:ℕ) ∉ ({16}:Finset ℕ)), Finset.sum_singleton, msLogLo]
  norm_num

/-- Global lower bound `G z ≥ 2` for all `z ≥ 1`. -/
theorem G_ge_2_of_ge_one {z : ℝ} (hz : 1 ≤ z) : (2 : ℝ) ≤ G z := by
  have h16 : ∀ w : ℝ, 1 ≤ w → w ≤ 6.5 → (2 : ℝ) ≤ G w := by
    intro w hw1 _
    by_cases h1 : exp (exp w) ≤ 132
    · exact G_ge_2_of_15_to_132 hw1 h1
    by_cases h2 : exp (exp w) ≤ 12497
    · exact G_ge_2_of_132_to_12497 (le_of_not_ge h1) h2
    by_cases h3 : exp (exp w) ≤ 25000
    · linarith [G_ge_ms5_12497 (le_of_not_ge h2) h3]
    by_cases h4 : exp (exp w) ≤ 40000
    · linarith [G_ge_ms5_25000 (le_of_not_ge h3) h4]
    by_cases h5 : exp (exp w) ≤ 100000
    · linarith [G_ge_ms5_40000 (le_of_not_ge h4) h5]
    by_cases h6 : exp (exp w) ≤ 160000
    · linarith [G_ge_ms9_100000 (le_of_not_ge h5) h6]
    by_cases h7 : exp (exp w) ≤ 300000
    · linarith [G_ge_ms9_160000 (le_of_not_ge h6) h7]
    by_cases h8 : exp (exp w) ≤ 10 ^ 6
    · linarith [G_ge_ms9_300000 (le_of_not_ge h7) h8]
    by_cases h9 : exp (exp w) ≤ 10 ^ 7
    · linarith [G_ge_ms9_1e6 (le_of_not_ge h8) h9]
    by_cases h10 : exp (exp w) ≤ 10 ^ 8
    · linarith [G_ge_ms9_1e7 (le_of_not_ge h9) h10]
    by_cases h11 : exp (exp w) ≤ 3 * 10 ^ 8
    · linarith [G_ge_ms13_1e8 (le_of_not_ge h10) h11]
    by_cases h12 : exp (exp w) ≤ 10 ^ 9
    · linarith [G_ge_ms13_3e8 (le_of_not_ge h11) h12]
    by_cases h13 : exp (exp w) ≤ 2 * 10 ^ 9
    · linarith [G_ge_ms13_1e9 (le_of_not_ge h12) h13]
    linarith [G_ge_ms13_inf (le_of_not_ge h13)]
  -- Bootstrap [6, ∞) by contradiction using infimum of bad set!
  by_contra hbad
  set S : Set ℝ := {w : ℝ | 1 ≤ w ∧ G w < 2}
  have hne : S.Nonempty := ⟨z, hz, lt_of_not_ge hbad⟩
  have hbdd : BddBelow S := ⟨1, fun _ hw => hw.1⟩
  set w₀ := sInf S
  have hw₀_ge6 : 6.5 ≤ w₀ := by
    by_contra hlt; push Not at hlt
    obtain ⟨w, hwS, hww⟩ := exists_lt_of_csInf_lt hne hlt
    linarith [h16 w hwS.1 hww.le, hwS.2]
  obtain ⟨w, hwS, hww⟩ := exists_lt_of_csInf_lt hne (by linarith : w₀ < w₀ + 1 / 2)
  have hw_ge6 : 6.5 ≤ w := hw₀_ge6.trans (csInf_le hbdd hwS)
  have hlog_lt : log (w - 1 / 2) < w₀ := by
    have h1 : log (w - 1 / 2) ≤ w - 1 := by linarith [Real.log_le_sub_one_of_pos (x := w - 1 / 2) (by linarith)]
    linarith
  have hlog_ge1 : 1 ≤ log (w - 1 / 2) := (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  have hall : ∀ t ∈ Set.Icc (1 : ℝ) (log (w - 1 / 2)), (2 : ℝ) ≤ G t := by
    intro t ht; by_contra htbad; push Not at htbad
    have : w₀ ≤ t := csInf_le hbdd ⟨ht.1, htbad⟩
    linarith [ht.2]
  have hIG : 2.20 + 2 * (log (w - 1 / 2) - 1) ≤ IG (log (w - 1 / 2)) := by
    unfold IG
    have h := intervalIntegral.integral_mono_on hlog_ge1 intervalIntegrable_const (G_intervalIntegrable 1 (log (w - 1 / 2))) hall
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h; linarith
  have hlog55 : (1.7 : ℝ) ≤ log (w - 1 / 2) :=
    (by
      -- 5.5 / 4 = 1.375, t = 0.375 / 2.375 = 3 / 19
      have hb := (log_one_add_div_one_sub_bounds (t := (3 : ℝ) / 19) (by norm_num) (by norm_num)).1
      rw [show (1 + (3 : ℝ) / 19) / (1 - 3 / 19) = 5.5 / 4 by norm_num, Real.log_div (by norm_num) (by norm_num),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hb
      push_cast at hb; linarith [log2_bounds.1] : (1.7 : ℝ) ≤ log 5.5).trans (Real.log_le_log (by norm_num) (by linarith))
  have hGw := G_ge_092_IG hw_ge6
  linarith [hwS.2]

private lemma IG_ge_linear_global {w : ℝ} (hw : 1 ≤ w) : 2 * w + 0.20 ≤ IG w := by
  have h := IG_seg_step hw (c := 2) fun t ht _ => G_ge_2_of_ge_one ht
  have h1 : IG 1 = 2.20 := by unfold IG; simp
  linarith

private lemma G_ge_2_log_of_40 {z : ℝ} (hz : 40 ≤ z) : 2 * log z ≤ G z := by
  have h1 := G_ge_IG hz
  have h2 := IG_ge_linear_global (w := log (z - 1 / 2))
    ((Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9]))
  have hdiff : log z - log (z - 1 / 2) ≤ 0.1 := by
    rw [← Real.log_div (by linarith) (by linarith)]
    have h3 := Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith) : 0 < z / (z - 1 / 2))
    have hne : z - 1 / 2 ≠ 0 := by linarith
    have h4 : z / (z - 1 / 2) - 1 = 0.5 / (z - 1 / 2) := by
      have hne2 : z * 2 - 1 ≠ 0 := by linarith
      field_simp [hne, hne2]; ring
    rw [h4] at h3
    have h5 : (0.5 : ℝ) / (z - 1 / 2) ≤ 0.1 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  linarith

/-- Helper to evaluate `IG` lower bound across a rational checkpoint chain on `[1, 6]`. -/
private lemma log_rat_bounds {x : ℝ} {k : ℕ} {lo hi : ℝ} (hx : 0 < x)
    (h1 : (2 : ℝ) ^ k < x) (h2 : x ≤ (2 : ℝ) ^ k * 2)
    (hlo : lo ≤ (k : ℝ) * 0.693147 + 2 * (((x - (2 : ℝ) ^ k) / (x + (2 : ℝ) ^ k)) + ((x - (2 : ℝ) ^ k) / (x + (2 : ℝ) ^ k)) ^ 3 / 3 + ((x - (2 : ℝ) ^ k) / (x + (2 : ℝ) ^ k)) ^ 5 / 5))
    (hhi : (k : ℝ) * 0.693148 + 2 * (((x - (2 : ℝ) ^ k) / (x + (2 : ℝ) ^ k)) + ((x - (2 : ℝ) ^ k) / (x + (2 : ℝ) ^ k)) ^ 3 / 3 + ((x - (2 : ℝ) ^ k) / (x + (2 : ℝ) ^ k)) ^ 5 / 5 + ((x - (2 : ℝ) ^ k) / (x + (2 : ℝ) ^ k)) ^ 7 / 7 + ((x - (2 : ℝ) ^ k) / (x + (2 : ℝ) ^ k)) ^ 9 / (9 * (1 - ((x - (2 : ℝ) ^ k) / (x + (2 : ℝ) ^ k)) ^ 2))) ≤ hi) :
    lo ≤ log x ∧ log x ≤ hi := by
  set t := (x - (2 : ℝ) ^ k) / (x + (2 : ℝ) ^ k)
  have ht0 : 0 < t := div_pos (by linarith) (by positivity)
  have ht1 : t ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hb := log_one_add_div_one_sub_bounds ht0 ht1
  have hrat : (1 + t) / (1 - t) = x / (2 : ℝ) ^ k := by dsimp [t]; field_simp; ring
  rw [hrat, Real.log_div hx.ne' (by positivity), Real.log_pow] at hb
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk2_lo : (k : ℝ) * 0.693147 ≤ (k : ℝ) * log 2 := mul_le_mul_of_nonneg_left log2_bounds.1.le hk_nn
  have hk2_hi : (k : ℝ) * log 2 ≤ (k : ℝ) * 0.693148 := mul_le_mul_of_nonneg_left log2_bounds.2.le hk_nn
  have h7_nn : 0 ≤ t ^ 7 / 7 := div_nonneg (pow_nonneg ht0.le 7) (by norm_num)
  dsimp only [t] at hb h7_nn
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

private lemma log_log_rat_bounds {x lo1 hi1 z1 z2 : ℝ} {k1 k2 : ℕ}
    (hx : 0 < x) (h1a : (2 : ℝ) ^ k1 < x) (h1b : x ≤ (2 : ℝ) ^ k1 * 2)
    (h1lo : lo1 ≤ (k1 : ℝ) * 0.693147 + 2 * (((x - (2 : ℝ) ^ k1) / (x + (2 : ℝ) ^ k1)) + ((x - (2 : ℝ) ^ k1) / (x + (2 : ℝ) ^ k1)) ^ 3 / 3 + ((x - (2 : ℝ) ^ k1) / (x + (2 : ℝ) ^ k1)) ^ 5 / 5))
    (h1hi : (k1 : ℝ) * 0.693148 + 2 * (((x - (2 : ℝ) ^ k1) / (x + (2 : ℝ) ^ k1)) + ((x - (2 : ℝ) ^ k1) / (x + (2 : ℝ) ^ k1)) ^ 3 / 3 + ((x - (2 : ℝ) ^ k1) / (x + (2 : ℝ) ^ k1)) ^ 5 / 5 + ((x - (2 : ℝ) ^ k1) / (x + (2 : ℝ) ^ k1)) ^ 7 / 7 + ((x - (2 : ℝ) ^ k1) / (x + (2 : ℝ) ^ k1)) ^ 9 / (9 * (1 - ((x - (2 : ℝ) ^ k1) / (x + (2 : ℝ) ^ k1)) ^ 2))) ≤ hi1)
    (hl1_pos : 0 < lo1) (h2a : (2 : ℝ) ^ k2 < lo1) (h2b : hi1 ≤ (2 : ℝ) ^ k2 * 2)
    (hlo1_hi1 : lo1 ≤ hi1)
    (h2lo : z1 ≤ (k2 : ℝ) * 0.693147 + 2 * (((lo1 - (2 : ℝ) ^ k2) / (lo1 + (2 : ℝ) ^ k2)) + ((lo1 - (2 : ℝ) ^ k2) / (lo1 + (2 : ℝ) ^ k2)) ^ 3 / 3 + ((lo1 - (2 : ℝ) ^ k2) / (lo1 + (2 : ℝ) ^ k2)) ^ 5 / 5))
    (h2hi : (k2 : ℝ) * 0.693148 + 2 * (((hi1 - (2 : ℝ) ^ k2) / (hi1 + (2 : ℝ) ^ k2)) + ((hi1 - (2 : ℝ) ^ k2) / (hi1 + (2 : ℝ) ^ k2)) ^ 3 / 3 + ((hi1 - (2 : ℝ) ^ k2) / (hi1 + (2 : ℝ) ^ k2)) ^ 5 / 5 + ((hi1 - (2 : ℝ) ^ k2) / (hi1 + (2 : ℝ) ^ k2)) ^ 7 / 7 + ((hi1 - (2 : ℝ) ^ k2) / (hi1 + (2 : ℝ) ^ k2)) ^ 9 / (9 * (1 - ((hi1 - (2 : ℝ) ^ k2) / (hi1 + (2 : ℝ) ^ k2)) ^ 2))) ≤ z2) :
    z1 ≤ log (log x) ∧ log (log x) ≤ z2 := by
  have hl := log_rat_bounds hx h1a h1b h1lo h1hi
  have hz_lo : z1 ≤ log lo1 := by
    have ht0 : 0 < (lo1 - (2 : ℝ) ^ k2) / (lo1 + (2 : ℝ) ^ k2) := div_pos (by linarith) (by positivity)
    have ht1 : (lo1 - (2 : ℝ) ^ k2) / (lo1 + (2 : ℝ) ^ k2) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    have hb := (log_one_add_div_one_sub_bounds ht0 ht1).1
    have hrat : (1 + (lo1 - (2 : ℝ) ^ k2) / (lo1 + (2 : ℝ) ^ k2)) / (1 - (lo1 - (2 : ℝ) ^ k2) / (lo1 + (2 : ℝ) ^ k2)) = lo1 / (2 : ℝ) ^ k2 := by field_simp; ring
    rw [hrat, Real.log_div hl1_pos.ne' (by positivity), Real.log_pow] at hb
    have hk2 : (k2 : ℝ) * 0.693147 ≤ (k2 : ℝ) * log 2 := mul_le_mul_of_nonneg_left log2_bounds.1.le (Nat.cast_nonneg k2)
    have h7_nn : 0 ≤ ((lo1 - (2 : ℝ) ^ k2) / (lo1 + (2 : ℝ) ^ k2)) ^ 7 / 7 := div_nonneg (pow_nonneg ht0.le 7) (by norm_num)
    linarith
  have hz_hi : log hi1 ≤ z2 := by
    have hhi_pos : 0 < hi1 := lt_of_lt_of_le hl1_pos hlo1_hi1
    have ht0 : 0 < (hi1 - (2 : ℝ) ^ k2) / (hi1 + (2 : ℝ) ^ k2) := div_pos (by linarith) (by positivity)
    have ht1 : (hi1 - (2 : ℝ) ^ k2) / (hi1 + (2 : ℝ) ^ k2) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    have hb := (log_one_add_div_one_sub_bounds ht0 ht1).2
    have hrat : (1 + (hi1 - (2 : ℝ) ^ k2) / (hi1 + (2 : ℝ) ^ k2)) / (1 - (hi1 - (2 : ℝ) ^ k2) / (hi1 + (2 : ℝ) ^ k2)) = hi1 / (2 : ℝ) ^ k2 := by field_simp; ring
    rw [hrat, Real.log_div hhi_pos.ne' (by positivity), Real.log_pow] at hb
    have hk2 : (k2 : ℝ) * log 2 ≤ (k2 : ℝ) * 0.693148 := mul_le_mul_of_nonneg_left log2_bounds.2.le (Nat.cast_nonneg k2)
    linarith
  exact ⟨hz_lo.trans (Real.log_le_log hl1_pos hl.1), (Real.log_le_log (lt_of_lt_of_le hl1_pos hl.1) hl.2).trans hz_hi⟩

private lemma hz_brk_12497 : (2.2441 : ℝ) ≤ log (log 12497) ∧ log (log 12497) ≤ 2.2445 :=
  log_log_rat_bounds (x := 12497) (k1 := 13) (lo1 := 9.433) (hi1 := 9.435) (k2 := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hz_brk_25k : (2.3150 : ℝ) ≤ log (log 25000) ∧ log (log 25000) ≤ 2.3154 :=
  log_log_rat_bounds (x := 25000) (k1 := 14) (lo1 := 10.126) (hi1 := 10.127) (k2 := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hz_brk_40k : (2.3604 : ℝ) ≤ log (log 40000) ∧ log (log 40000) ≤ 2.3607 :=
  log_log_rat_bounds (x := 40000) (k1 := 15) (lo1 := 10.596) (hi1 := 10.597) (k2 := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hz_brk_100k : (2.4433 : ℝ) ≤ log (log 100000) ∧ log (log 100000) ≤ 2.4437 :=
  log_log_rat_bounds (x := 100000) (k1 := 16) (lo1 := 11.512) (hi1 := 11.514) (k2 := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hz_brk_160k : (2.4834 : ℝ) ≤ log (log 160000) ∧ log (log 160000) ≤ 2.4837 :=
  log_log_rat_bounds (x := 160000) (k1 := 17) (lo1 := 11.982) (hi1 := 11.984) (k2 := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hz_brk_300k : (2.5345 : ℝ) ≤ log (log 300000) ∧ log (log 300000) ≤ 2.5348 :=
  log_log_rat_bounds (x := 300000) (k1 := 18) (lo1 := 12.611) (hi1 := 12.612) (k2 := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hz_brk_1e6 : (2.6257 : ℝ) ≤ log (log (10 ^ 6)) ∧ log (log (10 ^ 6)) ≤ 2.6259 :=
  log_log_rat_bounds (x := 10 ^ 6) (k1 := 19) (lo1 := 13.815) (hi1 := 13.816) (k2 := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hz_brk_1e7 : (2.7798 : ℝ) ≤ log (log (10 ^ 7)) ∧ log (log (10 ^ 7)) ≤ 2.7801 :=
  log_log_rat_bounds (x := 10 ^ 7) (k1 := 23) (lo1 := 16.118) (hi1 := 16.119) (k2 := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hz_brk_1e8 : (2.9134 : ℝ) ≤ log (log (10 ^ 8)) ∧ log (log (10 ^ 8)) ≤ 2.9136 :=
  log_log_rat_bounds (x := 10 ^ 8) (k1 := 26) (lo1 := 18.420) (hi1 := 18.421) (k2 := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hz_brk_3e8 : (2.9713 : ℝ) ≤ log (log (3 * 10 ^ 8)) ∧ log (log (3 * 10 ^ 8)) ≤ 2.9716 :=
  log_log_rat_bounds (x := 3 * 10 ^ 8) (k1 := 28) (lo1 := 19.519) (hi1 := 19.520) (k2 := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hz_brk_1e9 : (3.0312 : ℝ) ≤ log (log (10 ^ 9)) ∧ log (log (10 ^ 9)) ≤ 3.0314 :=
  log_log_rat_bounds (x := 10 ^ 9) (k1 := 29) (lo1 := 20.723) (hi1 := 20.724) (k2 := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hz_brk_2e9 : (3.0641 : ℝ) ≤ log (log (2 * 10 ^ 9)) ∧ log (log (2 * 10 ^ 9)) ≤ 3.0643 :=
  log_log_rat_bounds (x := 2 * 10 ^ 9) (k1 := 30) (lo1 := 21.416) (hi1 := 21.417) (k2 := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma IG_piecewise_bounds :
    (∀ w : ℝ, 1.70 ≤ w → w ≤ log (log 100000) → 0.19 + 2.00 * w ≤ IG w) ∧
    (∀ w : ℝ, log (log 100000) ≤ w → w ≤ log (log (10 ^ 8)) → -1.23 + 2.58 * w ≤ IG w) ∧
    (∀ w : ℝ, log (log (10 ^ 8)) ≤ w → w ≤ 6.5 → -1.85 + 2.81 * w ≤ IG w) := by
  -- Use exact rational brackets for z_i = log (log x_i)!
  let z_ : ℝ → ℝ := fun x => log (log x)
  have hz_log : ∀ (x : ℝ), 1 < x → exp (exp (z_ x)) = x := fun x hx => by
    dsimp [z_]; rw [Real.exp_log (Real.log_pos hx), Real.exp_log (by linarith)]
  have hz_mono : ∀ {x y : ℝ}, 1 < x → x ≤ y → z_ x ≤ z_ y := fun hx hxy =>
    Real.log_le_log (Real.log_pos hx) (Real.log_le_log (by linarith) hxy)
  have hz_ge1 : ∀ {x : ℝ}, exp (exp 1) ≤ x → 1 ≤ z_ x := fun hx => by
    dsimp [z_]; exact (Real.le_log_iff_exp_le (Real.log_pos (lt_of_lt_of_le (by linarith [Real.add_one_le_exp (1 : ℝ), Real.add_one_le_exp (exp 1)]) hx))).mpr
      ((Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hx)).mpr hx)
  -- Helper for linear lower bound on a constant-G segment: IG(w) ≥ IG(a) + c*(w-a)
  have hseg : ∀ {a b c w : ℝ}, a ≤ w → w ≤ b → (∀ t, a ≤ t → t ≤ b → c ≤ G t) → IG a + c * (w - a) ≤ IG w :=
    fun haw _ hc => IG_seg_step haw (fun t h1 h2 => hc t h1 (h2.trans (by assumption)))
  have hG_seg : ∀ (x1 x2 c : ℝ), 1 < x1 → x1 ≤ x2 →
      (∀ t : ℝ, x1 ≤ exp (exp t) → exp (exp t) ≤ x2 → c ≤ G t) →
      ∀ t : ℝ, z_ x1 ≤ t → t ≤ z_ x2 → c ≤ G t := by
    intro x1 x2 c hx1 _ hG t h1 h2
    refine hG t ?_ ?_
    · rw [← hz_log x1 hx1]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr h1)
    · rw [← hz_log x2 (lt_of_lt_of_le hx1 ‹_›)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr h2)
  have hz_25k := hz_brk_25k
  have hz_40k := hz_brk_40k
  have hz_100k := hz_brk_100k
  have hz_160k := hz_brk_160k
  have hz_300k := hz_brk_300k
  have hz_1e6 := hz_brk_1e6
  have hz_1e7 := hz_brk_1e7
  have hz_1e8 := hz_brk_1e8
  have hz_3e8 := hz_brk_3e8
  have hz_1e9 := hz_brk_1e9
  have hz_2e9 := hz_brk_2e9
  have h_12497 := hz_brk_12497
  have hz_12497 : (2.2441 : ℝ) ≤ z_ 12497 ∧ z_ 12497 ≤ 2.2445 := h_12497
  have h1_le_12497 : (1 : ℝ) ≤ z_ 12497 := by linarith [hz_12497.1]
  -- Chain IG across breakpoints!
  have hIG_12497 : 2.20 + 2.00 * (z_ 12497 - 1) ≤ IG (z_ 12497) := by
    have h := IG_seg_step h1_le_12497 (c := 2) fun t ht1 _ => G_ge_2_of_ge_one ht1
    have h1 : IG 1 = 2.20 := by unfold IG; simp
    linarith
  have hIG_25k_s : ∀ w, z_ 12497 ≤ w → w ≤ z_ 25000 → IG (z_ 12497) + 2.01 * (w - z_ 12497) ≤ IG w :=
    fun w h1 h2 => IG_seg_step h1 fun t ht1 ht2 => G_ge_ms5_12497
      (by rw [← hz_log 12497 (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr ht1))
      (by rw [← hz_log 25000 (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (ht2.trans h2)))
  have hIG_25k : IG (z_ 12497) + 2.01 * (z_ 25000 - z_ 12497) ≤ IG (z_ 25000) := hIG_25k_s _ (hz_mono (by norm_num) (by norm_num)) le_rfl
  have hIG_40k_s : ∀ w, z_ 25000 ≤ w → w ≤ z_ 40000 → IG (z_ 25000) + 2.14 * (w - z_ 25000) ≤ IG w :=
    fun w h1 h2 => IG_seg_step h1 fun t ht1 ht2 => G_ge_ms5_25000
      (by rw [← hz_log 25000 (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr ht1))
      (by rw [← hz_log 40000 (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (ht2.trans h2)))
  have hIG_40k : IG (z_ 25000) + 2.14 * (z_ 40000 - z_ 25000) ≤ IG (z_ 40000) := hIG_40k_s _ (hz_mono (by norm_num) (by norm_num)) le_rfl
  have hIG_100k_s : ∀ w, z_ 40000 ≤ w → w ≤ z_ 100000 → IG (z_ 40000) + 2.16 * (w - z_ 40000) ≤ IG w :=
    fun w h1 h2 => IG_seg_step h1 fun t ht1 ht2 => G_ge_ms5_40000
      (by rw [← hz_log 40000 (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr ht1))
      (by rw [← hz_log 100000 (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (ht2.trans h2)))
  have hIG_100k : IG (z_ 40000) + 2.16 * (z_ 100000 - z_ 40000) ≤ IG (z_ 100000) := hIG_100k_s _ (hz_mono (by norm_num) (by norm_num)) le_rfl
  have hIG_160k_s : ∀ w, z_ 100000 ≤ w → w ≤ z_ 160000 → IG (z_ 100000) + 2.25 * (w - z_ 100000) ≤ IG w :=
    fun w h1 h2 => IG_seg_step h1 fun t ht1 ht2 => G_ge_ms9_100000
      (by rw [← hz_log 100000 (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr ht1))
      (by rw [← hz_log 160000 (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (ht2.trans h2)))
  have hIG_160k : IG (z_ 100000) + 2.25 * (z_ 160000 - z_ 100000) ≤ IG (z_ 160000) := hIG_160k_s _ (hz_mono (by norm_num) (by norm_num)) le_rfl
  have hIG_300k_s : ∀ w, z_ 160000 ≤ w → w ≤ z_ 300000 → IG (z_ 160000) + 2.45 * (w - z_ 160000) ≤ IG w :=
    fun w h1 h2 => IG_seg_step h1 fun t ht1 ht2 => G_ge_ms9_160000
      (by rw [← hz_log 160000 (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr ht1))
      (by rw [← hz_log 300000 (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (ht2.trans h2)))
  have hIG_300k : IG (z_ 160000) + 2.45 * (z_ 300000 - z_ 160000) ≤ IG (z_ 300000) := hIG_300k_s _ (hz_mono (by norm_num) (by norm_num)) le_rfl
  have hIG_1e6_s : ∀ w, z_ 300000 ≤ w → w ≤ z_ (10 ^ 6) → IG (z_ 300000) + 2.60 * (w - z_ 300000) ≤ IG w :=
    fun w h1 h2 => IG_seg_step h1 fun t ht1 ht2 => G_ge_ms9_300000
      (by rw [← hz_log 300000 (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr ht1))
      (by rw [← hz_log (10 ^ 6) (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (ht2.trans h2)))
  have hIG_1e6 : IG (z_ 300000) + 2.60 * (z_ (10 ^ 6) - z_ 300000) ≤ IG (z_ (10 ^ 6)) := hIG_1e6_s _ (hz_mono (by norm_num) (by norm_num)) le_rfl
  have hIG_1e7_s : ∀ w, z_ (10 ^ 6) ≤ w → w ≤ z_ (10 ^ 7) → IG (z_ (10 ^ 6)) + 2.72 * (w - z_ (10 ^ 6)) ≤ IG w :=
    fun w h1 h2 => IG_seg_step h1 fun t ht1 ht2 => G_ge_ms9_1e6
      (by rw [← hz_log (10 ^ 6) (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr ht1))
      (by rw [← hz_log (10 ^ 7) (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (ht2.trans h2)))
  have hIG_1e7 : IG (z_ (10 ^ 6)) + 2.72 * (z_ (10 ^ 7) - z_ (10 ^ 6)) ≤ IG (z_ (10 ^ 7)) := hIG_1e7_s _ (hz_mono (by norm_num) (by norm_num)) le_rfl
  have hIG_1e8_s : ∀ w, z_ (10 ^ 7) ≤ w → w ≤ z_ (10 ^ 8) → IG (z_ (10 ^ 7)) + 2.74 * (w - z_ (10 ^ 7)) ≤ IG w :=
    fun w h1 h2 => IG_seg_step h1 fun t ht1 ht2 => G_ge_ms9_1e7
      (by rw [← hz_log (10 ^ 7) (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr ht1))
      (by rw [← hz_log (10 ^ 8) (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (ht2.trans h2)))
  have hIG_1e8 : IG (z_ (10 ^ 7)) + 2.74 * (z_ (10 ^ 8) - z_ (10 ^ 7)) ≤ IG (z_ (10 ^ 8)) := hIG_1e8_s _ (hz_mono (by norm_num) (by norm_num)) le_rfl
  have hIG_3e8_s : ∀ w, z_ (10 ^ 8) ≤ w → w ≤ z_ (3 * 10 ^ 8) → IG (z_ (10 ^ 8)) + 2.91 * (w - z_ (10 ^ 8)) ≤ IG w :=
    fun w h1 h2 => IG_seg_step h1 fun t ht1 ht2 => G_ge_ms13_1e8
      (by rw [← hz_log (10 ^ 8) (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr ht1))
      (by rw [← hz_log (3 * 10 ^ 8) (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (ht2.trans h2)))
  have hIG_3e8 : IG (z_ (10 ^ 8)) + 2.91 * (z_ (3 * 10 ^ 8) - z_ (10 ^ 8)) ≤ IG (z_ (3 * 10 ^ 8)) := hIG_3e8_s _ (hz_mono (by norm_num) (by norm_num)) le_rfl
  have hIG_1e9_s : ∀ w, z_ (3 * 10 ^ 8) ≤ w → w ≤ z_ (10 ^ 9) → IG (z_ (3 * 10 ^ 8)) + 3.02 * (w - z_ (3 * 10 ^ 8)) ≤ IG w :=
    fun w h1 h2 => IG_seg_step h1 fun t ht1 ht2 => G_ge_ms13_3e8
      (by rw [← hz_log (3 * 10 ^ 8) (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr ht1))
      (by rw [← hz_log (10 ^ 9) (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (ht2.trans h2)))
  have hIG_1e9 : IG (z_ (3 * 10 ^ 8)) + 3.02 * (z_ (10 ^ 9) - z_ (3 * 10 ^ 8)) ≤ IG (z_ (10 ^ 9)) := hIG_1e9_s _ (hz_mono (by norm_num) (by norm_num)) le_rfl
  have hIG_2e9_s : ∀ w, z_ (10 ^ 9) ≤ w → w ≤ z_ (2 * 10 ^ 9) → IG (z_ (10 ^ 9)) + 3.04 * (w - z_ (10 ^ 9)) ≤ IG w :=
    fun w h1 h2 => IG_seg_step h1 fun t ht1 ht2 => G_ge_ms13_1e9
      (by rw [← hz_log (10 ^ 9) (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr ht1))
      (by rw [← hz_log (2 * 10 ^ 9) (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (ht2.trans h2)))
  have hIG_2e9 : IG (z_ (10 ^ 9)) + 3.04 * (z_ (2 * 10 ^ 9) - z_ (10 ^ 9)) ≤ IG (z_ (2 * 10 ^ 9)) := hIG_2e9_s _ (hz_mono (by norm_num) (by norm_num)) le_rfl
  have hIG_inf_s : ∀ w, z_ (2 * 10 ^ 9) ≤ w → IG (z_ (2 * 10 ^ 9)) + 2.81 * (w - z_ (2 * 10 ^ 9)) ≤ IG w :=
    fun w h1 => IG_seg_step h1 fun t ht1 _ => G_ge_ms13_inf
      (by rw [← hz_log (2 * 10 ^ 9) (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr ht1))
  -- Explicit chained running lower bounds (Python-verified)
  have hv_12497 : 4.6882 ≤ IG (z_ 12497) := by linarith [hIG_12497, hz_12497.1]
  have hv_25k : 4.8299 ≤ IG (z_ 25000) := by linarith [hIG_25k, hv_12497, hz_12497.2, hz_25k.1]
  have hv_40k : 4.9262 ≤ IG (z_ 40000) := by linarith [hIG_40k, hv_25k, hz_25k.2, hz_40k.1]
  have hv_100k : 5.1046 ≤ IG (z_ 100000) := by linarith [hIG_100k, hv_40k, hz_40k.2, hz_100k.1]
  have hv_160k : 5.1939 ≤ IG (z_ 160000) := by linarith [hIG_160k, hv_100k, hz_100k.2, hz_160k.1]
  have hv_300k : 5.3183 ≤ IG (z_ 300000) := by linarith [hIG_300k, hv_160k, hz_160k.2, hz_300k.1]
  have hv_1e6 : 5.5546 ≤ IG (z_ (10 ^ 6)) := by linarith [hIG_1e6, hv_300k, hz_300k.2, hz_1e6.1]
  have hv_1e7 : 5.9732 ≤ IG (z_ (10 ^ 7)) := by linarith [hIG_1e7, hv_1e6, hz_1e6.2, hz_1e7.1]
  have hv_1e8 : 6.3384 ≤ IG (z_ (10 ^ 8)) := by linarith [hIG_1e8, hv_1e7, hz_1e7.2, hz_1e8.1]
  have hv_3e8 : 6.5063 ≤ IG (z_ (3 * 10 ^ 8)) := by linarith [hIG_3e8, hv_1e8, hz_1e8.2, hz_3e8.1]
  have hv_1e9 : 6.6862 ≤ IG (z_ (10 ^ 9)) := by linarith [hIG_1e9, hv_3e8, hz_3e8.2, hz_1e9.1]
  have hv_2e9 : 6.7856 ≤ IG (z_ (2 * 10 ^ 9)) := by linarith [hIG_2e9, hv_1e9, hz_1e9.2, hz_2e9.1]
  -- Prove L1, L2, L3! (unfold `z_` explicitly so `linarith` sees exact `log (log ...)` terms)
  refine ⟨?_, ?_, ?_⟩
  · intro w hw1 hw2
    by_cases h1 : w ≤ z_ 12497
    · linarith [IG_ge_linear_global (w := w) (by linarith)]
    by_cases h2 : w ≤ z_ 25000
    · linarith [hIG_25k_s w (le_of_not_ge h1) h2, hv_12497, hz_12497.2]
    by_cases h3 : w ≤ z_ 40000
    · linarith [hIG_40k_s w (le_of_not_ge h2) h3, hv_25k, hz_25k.2]
    · linarith [hIG_100k_s w (le_of_not_ge h3) hw2, hv_40k, hz_40k.2]
  · intro w hw1 hw2
    by_cases h1 : w ≤ z_ 160000
    · linarith [hIG_160k_s w hw1 h1, hv_100k, hz_100k.2]
    by_cases h2 : w ≤ z_ 300000
    · linarith [hIG_300k_s w (le_of_not_ge h1) h2, hv_160k, hz_160k.2]
    by_cases h3 : w ≤ z_ (10 ^ 6)
    · linarith [hIG_1e6_s w (le_of_not_ge h2) h3, hv_300k, hz_300k.2]
    by_cases h4 : w ≤ z_ (10 ^ 7)
    · linarith [hIG_1e7_s w (le_of_not_ge h3) h4, hv_1e6, hz_1e6.2]
    · have hw' : z_ (10 ^ 7) ≤ w := le_of_not_ge h4
      have hseg := hIG_1e8_s w hw' hw2
      have hzu : z_ (10 ^ 7) ≤ 2.7801 := hz_1e7.2
      calc (-1.23 : ℝ) + 2.58 * w
          ≤ 5.9732 + 2.58 * (w - z_ (10 ^ 7)) := by linarith only [hzu]
        _ ≤ 5.9732 + 2.74 * (w - z_ (10 ^ 7)) := add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) (sub_nonneg.mpr hw'))
        _ ≤ IG (z_ (10 ^ 7)) + 2.74 * (w - z_ (10 ^ 7)) := by linarith only [hv_1e7]
        _ ≤ IG w := hseg
  · intro w hw1 hw2
    by_cases h1 : w ≤ z_ (3 * 10 ^ 8)
    · have hw' : z_ (10 ^ 8) ≤ w := hw1
      have hseg := hIG_3e8_s w hw' h1
      have hzu : z_ (10 ^ 8) ≤ 2.9136 := hz_1e8.2
      calc (-1.85 : ℝ) + 2.81 * w
          ≤ 6.3384 + 2.81 * (w - z_ (10 ^ 8)) := by linarith only [hzu]
        _ ≤ 6.3384 + 2.91 * (w - z_ (10 ^ 8)) := add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) (sub_nonneg.mpr hw'))
        _ ≤ IG (z_ (10 ^ 8)) + 2.91 * (w - z_ (10 ^ 8)) := by linarith only [hv_1e8]
        _ ≤ IG w := hseg
    by_cases h2 : w ≤ z_ (10 ^ 9)
    · have hw' : z_ (3 * 10 ^ 8) ≤ w := le_of_not_ge h1
      have hseg := hIG_1e9_s w hw' h2
      have hzu : z_ (3 * 10 ^ 8) ≤ 2.9716 := hz_3e8.2
      calc (-1.85 : ℝ) + 2.81 * w
          ≤ 6.5063 + 2.81 * (w - z_ (3 * 10 ^ 8)) := by linarith only [hzu]
        _ ≤ 6.5063 + 3.02 * (w - z_ (3 * 10 ^ 8)) := add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) (sub_nonneg.mpr hw'))
        _ ≤ IG (z_ (3 * 10 ^ 8)) + 3.02 * (w - z_ (3 * 10 ^ 8)) := by linarith only [hv_3e8]
        _ ≤ IG w := hseg
    by_cases h3 : w ≤ z_ (2 * 10 ^ 9)
    · have hw' : z_ (10 ^ 9) ≤ w := le_of_not_ge h2
      have hseg := hIG_2e9_s w hw' h3
      have hzu : z_ (10 ^ 9) ≤ 3.0314 := hz_1e9.2
      calc (-1.85 : ℝ) + 2.81 * w
          ≤ 6.6862 + 2.81 * (w - z_ (10 ^ 9)) := by linarith only [hzu]
        _ ≤ 6.6862 + 3.04 * (w - z_ (10 ^ 9)) := add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) (sub_nonneg.mpr hw'))
        _ ≤ IG (z_ (10 ^ 9)) + 3.04 * (w - z_ (10 ^ 9)) := by linarith only [hv_1e9]
        _ ≤ IG w := hseg
    · have hw' : log (log (2 * 10 ^ 9)) ≤ w := le_of_not_ge h3
      have hseg := hIG_inf_s w hw'
      dsimp only [z_] at hseg hv_2e9
      linarith only [hseg, hv_2e9, hz_2e9.1, hz_2e9.2, hw']

/-- Elementary antiderivative `F_lin a b z = a*(z - 1/2) + b*((z - 1/2)*log(z - 1/2) - (z - 1/2))`. -/
private noncomputable def FLin (a b z : ℝ) : ℝ :=
  a * (z - 1 / 2) + b * ((z - 1 / 2) * log (z - 1 / 2) - (z - 1 / 2))

private lemma IG_bootstrap_seg {za zb a b : ℝ} (hza : 6.5 ≤ za) (hzb : za ≤ zb)
    (hL : ∀ t, za ≤ t → t ≤ zb → a + b * log (t - 1 / 2) ≤ IG (log (t - 1 / 2))) :
    IG za + 0.92 * (FLin a b zb - FLin a b za) ≤ IG zb := by
  have hsub := IG_sub_IG (a := za) (b := zb)
  have hint_FLin : ∫ t in za..zb, (a + b * log (t - 1 / 2)) = FLin a b zb - FLin a b za := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => ?_) ?_
    · rw [Set.uIcc_of_le hzb] at ht
      have hu : t - 1 / 2 ≠ 0 := by linarith [ht.1]
      have hd_sub : HasDerivAt (fun w : ℝ => w - 1 / 2) 1 t := (hasDerivAt_id t).sub_const (1 / 2)
      have hd_log : HasDerivAt (fun w : ℝ => log (w - 1 / 2)) (1 / (t - 1 / 2)) t :=
        (hd_sub.log hu).congr_deriv (by ring)
      have hd_mul : HasDerivAt (fun w : ℝ => (w - 1 / 2) * log (w - 1 / 2))
          (1 * log (t - 1 / 2) + (t - 1 / 2) * (1 / (t - 1 / 2))) t := hd_sub.mul hd_log
      exact ((hd_sub.const_mul a).add ((hd_mul.sub hd_sub).const_mul b)).congr_deriv (by rw [mul_one_div_cancel hu]; ring)
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hzb]
      exact continuousOn_const.add (continuousOn_const.mul (ContinuousOn.log (continuousOn_id.sub continuousOn_const) fun t ht => by linarith [ht.1]))
  have hmono : 0.92 * (FLin a b zb - FLin a b za) ≤ ∫ t in za..zb, G t := by
    rw [← hint_FLin, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hzb ?_ (G_intervalIntegrable za zb) fun t ht => ?_
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hzb]
      exact continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul (ContinuousOn.log (continuousOn_id.sub continuousOn_const) fun s hs => by linarith [hs.1])))
    · linarith [hL t ht.1 ht.2, G_ge_092_IG (hza.trans ht.1)]
  linarith

private lemma hlog10_wlogw : (2.30258 : ℝ) ≤ log 10 ∧ log (10 : ℝ) ≤ 2.30259 := by
  have h2 := log2_bounds; have h5 := log5_bounds
  rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  exact ⟨by linarith, by linarith⟩

private lemma hlog_395_wlogw : (3.676 : ℝ) ≤ log 39.5 ∧ log (39.5 : ℝ) ≤ 3.677 :=
  log_rat_bounds (x := 39.5) (k := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hlog_55_wlogw : (1.704 : ℝ) ≤ log 5.5 ∧ log (5.5 : ℝ) ≤ 1.705 :=
  log_rat_bounds (x := 5.5) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hlog_6_wlogw : (1.791 : ℝ) ≤ log 6 ∧ log (6 : ℝ) ≤ 1.792 := by
  have h2 := log2_bounds; have h3 := log3_bounds
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  exact ⟨by linarith, by linarith⟩

private lemma hlog_1202_wlogw : (2.486 : ℝ) ≤ log 12.02 ∧ log (12.02 : ℝ) ≤ 2.487 :=
  log_rat_bounds (x := 12.02) (k := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hlog_18921_wlogw : (2.9402 : ℝ) ≤ log 18.921 ∧ log (18.921 : ℝ) ≤ 2.9403 :=
  log_rat_bounds (x := 18.921) (k := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hlog_21_wlogw : (3.044 : ℝ) ≤ log 21 ∧ log (21 : ℝ) ≤ 3.045 :=
  log_rat_bounds (x := 21) (k := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hlog_3677_wlogw : log (3.677 : ℝ) ≤ 1.31 :=
  (log_rat_bounds (x := 3.677) (k := 1) (lo := 1.30) (hi := 1.31) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2

private lemma hlog_65_wlogw : log (6.5 : ℝ) ≤ 1.88 :=
  (log_rat_bounds (x := 6.5) (k := 2) (lo := 1.87) (hi := 1.88) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2

private lemma hlog_215_wlogw : log (21.5 : ℝ) ≤ 3.069 :=
  (log_rat_bounds (x := 21.5) (k := 4) (lo := 3.067) (hi := 3.069) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2

private lemma hl100k_wlogw : (11.512 : ℝ) ≤ log 100000 ∧ log (100000 : ℝ) ≤ 11.514 :=
  log_rat_bounds (x := 100000) (k := 16) (lo := 11.512) (hi := 11.514) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hl1e8_wlogw : (18.420 : ℝ) ≤ log ((10 : ℝ) ^ 8) ∧ log ((10 : ℝ) ^ 8) ≤ 18.421 := by
  have hlog10 := hlog10_wlogw
  rw [Real.log_pow]; push_cast
  exact ⟨by linarith only [hlog10.1], by linarith only [hlog10.2]⟩

private noncomputable def s1Wlogw : ℝ := log 100000 + 1 / 2
private noncomputable def s2Wlogw : ℝ := log ((10 : ℝ) ^ 8) + 1 / 2

private lemma hs1_bounds_wlogw : (12.012 : ℝ) ≤ s1Wlogw ∧ s1Wlogw ≤ 12.014 := by
  have h := hl100k_wlogw; dsimp [s1Wlogw]; exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma hs2_bounds_wlogw : (18.920 : ℝ) ≤ s2Wlogw ∧ s2Wlogw ≤ 18.921 := by
  have h := hl1e8_wlogw; dsimp [s2Wlogw]; exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma hlogs1_hi_wlogw : log s1Wlogw ≤ 2.487 :=
  (Real.log_le_log (by linarith [hs1_bounds_wlogw.1]) (by linarith [hs1_bounds_wlogw.2] : s1Wlogw ≤ 12.02)).trans hlog_1202_wlogw.2

private lemma hlogs2_hi_wlogw : log s2Wlogw ≤ 2.9403 :=
  (Real.log_le_log (by linarith [hs2_bounds_wlogw.1]) (by linarith [hs2_bounds_wlogw.2] : s2Wlogw ≤ 18.921)).trans hlog_18921_wlogw.2

private lemma hIG_65_wlogw : (16.41 : ℝ) ≤ IG 6.5 := by
  linarith [IG_piecewise_bounds.2.2 6.5 (by linarith [hz_brk_1e8.2]) le_rfl]

private lemma IG_wlogw_p0 {w : ℝ} (hw : log 39.5 ≤ w) (hw6 : w ≤ 6.5) :
    2 * (w * log w - w + 1) ≤ IG w := by
  have hlog_395 := hlog_395_wlogw
  have hlog_6 := hlog_6_wlogw
  have hlog_z1e8 := hz_brk_1e8
  have hLw := IG_piecewise_bounds.2.2 w ((hlog_z1e8.2.trans (by linarith : (2.9136 : ℝ) ≤ 3.676)).trans (hlog_395.1.trans hw)) hw6
  let f : ℝ → ℝ := fun u => -1.85 + 2.81 * u - 2 * (u * log u - u + 1)
  have hf_deriv : ∀ u : ℝ, 0 < u → HasDerivAt f (2.81 - 2 * log u) u := fun u hu => by
    have hd1 : HasDerivAt (fun v : ℝ => -1.85 + 2.81 * v) 2.81 u :=
      (((hasDerivAt_id u).const_mul 2.81).const_add (-1.85)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun v : ℝ => v * log v - v + 1) (log u) u :=
      (((hasDerivAt_id u).mul (Real.hasDerivAt_log hu.ne')).sub (hasDerivAt_id u) |>.add_const 1).congr_deriv
        (by dsimp only [id]; rw [one_mul, mul_inv_cancel₀ hu.ne']; ring)
    exact (hd1.sub (hd2.const_mul 2)).congr_deriv (by ring)
  have hf_395 : 0 ≤ f (log 39.5) := by
    have : log (log 39.5) ≤ 1.31 := (Real.log_le_log (by linarith [hlog_395.1]) hlog_395.2).trans hlog_3677_wlogw
    dsimp [f]; nlinarith [hlog_395.1, hlog_395.2]
  have hf_6 : 0 ≤ f 6.5 := by
    have hlog65 := hlog_65_wlogw
    dsimp [f]; nlinarith
  set m0 := exp (2.81 / 2)
  have hm_lo : log 39.5 ≤ m0 := by
    have hlogm : log m0 = 2.81 / 2 := Real.log_exp _
    have h1 : log (log 39.5) ≤ 1.31 := (Real.log_le_log (by linarith [hlog_395.1]) hlog_395.2).trans hlog_3677_wlogw
    exact (Real.log_le_log_iff (by linarith [hlog_395.1]) (Real.exp_pos _)).mp (by rw [hlogm]; linarith)
  have hm_hi : m0 ≤ 6.5 := (Real.log_le_log_iff (Real.exp_pos _) (by norm_num)).mp
    (by rw [Real.log_exp]; linarith [hlog_6.1, Real.log_le_log (by norm_num : (0:ℝ) < 6) (by norm_num : (6:ℝ) ≤ 6.5)])
  have hfw : 0 ≤ f w := by
    by_cases hwm : w ≤ m0
    · have hmono : MonotoneOn f (Set.Icc (log 39.5) m0) :=
        monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun u hu => (hf_deriv u (by linarith [hu.1, hlog_395.1])).continuousAt.continuousWithinAt)
          (fun u hu => (hf_deriv u (by linarith [(interior_subset hu).1, hlog_395.1])).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            have hu1 := interior_subset hu
            rw [(hf_deriv u (by linarith [hu1.1, hlog_395.1])).deriv]
            have hlu : log u ≤ 2.81 / 2 := by
              rw [← Real.log_exp (2.81 / 2)]; exact Real.log_le_log (by linarith [hu1.1, hlog_395.1]) hu1.2
            linarith)
      exact hf_395.trans (hmono ⟨le_rfl, hm_lo⟩ ⟨hw, hwm⟩ hw)
    · push Not at hwm
      have hanti : AntitoneOn f (Set.Icc m0 6.5) :=
        antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          (fun u hu => (hf_deriv u (by linarith [hu.1, Real.exp_pos (2.81 / 2)])).continuousAt.continuousWithinAt)
          (fun u hu => (hf_deriv u (by linarith [(interior_subset hu).1, Real.exp_pos (2.81 / 2)])).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            have hu1 := interior_subset hu
            rw [(hf_deriv u (by linarith [hu1.1, Real.exp_pos (2.81 / 2)])).deriv]
            have hlu : 2.81 / 2 ≤ log u := by
              rw [← Real.log_exp (2.81 / 2)]; exact Real.log_le_log (Real.exp_pos _) hu1.1
            linarith)
      exact hf_6.trans (hanti ⟨hwm.le, hw6⟩ ⟨hm_hi, le_rfl⟩ hw6)
  dsimp [f] at hfw; linarith

private lemma IG_wlogw_S1 {t : ℝ} (h1 : 6.5 ≤ t) (h2 : t ≤ s1Wlogw) :
    IG 6.5 + 0.92 * (FLin 0.19 2.00 t - FLin 0.19 2.00 6.5) ≤ IG t :=
  IG_bootstrap_seg (by norm_num) h1 fun s hs1 hs2 =>
    IG_piecewise_bounds.1 (log (s - 1 / 2))
      (by linarith [hlog_55_wlogw.1, Real.log_le_log (by norm_num : (0 : ℝ) < 5.5) (by linarith : (5.5 : ℝ) ≤ s - 1 / 2)])
      (Real.log_le_log (by linarith) (by dsimp [s1Wlogw] at h2; linarith : s - 1 / 2 ≤ log 100000))

private noncomputable def d1Wlogw (u : ℝ) : ℝ :=
  IG 6.5 + 0.92 * (FLin 0.19 2.00 u - FLin 0.19 2.00 6.5) - 2 * (u * log u - u + 1)

private lemma IG_wlogw_p1_hderiv {u : ℝ} (hu : 6.5 ≤ u) :
    HasDerivAt d1Wlogw (0.92 * (0.19 + 2.00 * log (u - 1 / 2)) - 2 * log u) u := by
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity : (0 : ℝ) < 6.5) hu
  have hu_ne : u ≠ 0 := hu_pos.ne'
  have hu1_pos : 0 < u - 1 / 2 := sub_pos.mpr (lt_of_lt_of_le (by norm_num : (1 / 2 : ℝ) < 6.5) hu)
  have hu1_ne : u - 1 / 2 ≠ 0 := hu1_pos.ne'
  have hd1 : HasDerivAt (fun x : ℝ => FLin 0.19 2.00 x) (0.19 + 2.00 * log (u - 1 / 2)) u := by
    have hsub : HasDerivAt (fun x : ℝ => x - 1 / 2) 1 u := (hasDerivAt_id u).sub_const _
    have hlg : HasDerivAt (fun x : ℝ => log (x - 1 / 2)) (1 / (u - 1 / 2)) u :=
      hsub.log hu1_ne
    exact ((hsub.const_mul 0.19).add (((hsub.mul hlg).sub hsub).const_mul 2.00)).congr_deriv (by
      rw [mul_one_div_cancel hu1_ne, one_mul, mul_one, add_sub_cancel_right])
  have hd2 : HasDerivAt (fun x : ℝ => x * log x - x + 1) (log u) u :=
    (((hasDerivAt_id u).mul (Real.hasDerivAt_log hu_ne)).sub (hasDerivAt_id u) |>.add_const 1).congr_deriv
      (by dsimp only [id]; rw [one_mul, mul_inv_cancel₀ hu_ne, add_sub_cancel_right])
  exact (((hd1.sub_const _).const_mul 0.92).const_add (IG 6.5) |>.sub (hd2.const_mul 2))

private lemma IG_wlogw_p1_hneg {u : ℝ} (hu : 6.5 ≤ u) :
    0.92 * (0.19 + 2.00 * log (u - 1 / 2)) - 2 * log u ≤ 0 := by
  have h1 : log (u - 1 / 2) ≤ log u := Real.log_le_log (by linarith) (by linarith)
  have h6_pos : (0 : ℝ) < 6 := Nat.cast_pos.mpr (by decide : 0 < 6)
  have h2 : (1.791 : ℝ) ≤ log u := hlog_6_wlogw.1.trans (Real.log_le_log h6_pos (by linarith))
  linarith

private lemma IG_wlogw_p1_hd_end : 0 ≤ d1Wlogw s1Wlogw := by
  have hl100k := hl100k_wlogw
  have hs1 := hs1_bounds_wlogw
  have hs1_eq : s1Wlogw - 1 / 2 = log 100000 := by dsimp [s1Wlogw]; ring
  dsimp [d1Wlogw, FLin]; rw [hs1_eq]
  have hc1 : (0 : ℝ) ≤ 2.4433 - 1 := by linarith
  have hc2 : (0 : ℝ) ≤ 12.014 := by linarith
  have hFl_lo : (0.19 : ℝ) * 11.512 + 2.00 * (11.512 * (2.4433 - 1)) ≤
      0.19 * log 100000 + 2.00 * (log 100000 * (log (log 100000) - 1)) := by
    have hm := mul_le_mul hl100k.1 (by linarith only [hz_brk_100k.1] : (2.4433 - 1 : ℝ) ≤ log (log 100000) - 1) hc1 (by linarith only [hl100k.1])
    linarith only [hl100k.1, hm]
  have hFl_hi : (0.19 : ℝ) * (6.5 - 1 / 2) + 2.00 * ((6.5 - 1 / 2) * (log (6.5 - 1 / 2) - 1)) ≤
      0.19 * 6.0 + 2.00 * (6.0 * (1.792 - 1)) := by linarith only [hlog_6_wlogw.2]
  have hts1 : s1Wlogw * log s1Wlogw - s1Wlogw + 1 ≤ 12.014 * 2.487 - 12.012 + 1 := by
    have hm := mul_le_mul hs1.2 hlogs1_hi_wlogw (Real.log_nonneg (by linarith [hs1.1] : (1 : ℝ) ≤ s1Wlogw)) hc2
    linarith only [hs1.1, hm]
  linarith only [hIG_65_wlogw, hFl_lo, hFl_hi, hts1]

private lemma IG_wlogw_p1 {w : ℝ} (hw1 : 6.5 ≤ w) (hw2 : w ≤ s1Wlogw) :
    2 * (w * log w - w + 1) ≤ IG w := by
  have hanti : AntitoneOn d1Wlogw (Set.Icc 6.5 s1Wlogw) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun u hu => (IG_wlogw_p1_hderiv hu.1).continuousAt.continuousWithinAt)
      (fun u hu => (IG_wlogw_p1_hderiv (interior_subset hu).1).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [(IG_wlogw_p1_hderiv (interior_subset hu).1).deriv]; exact IG_wlogw_p1_hneg (interior_subset hu).1)
  exact (sub_nonneg.mp (IG_wlogw_p1_hd_end.trans (hanti ⟨hw1, hw2⟩ ⟨by linarith [hs1_bounds_wlogw.1], le_rfl⟩ hw2))).trans (IG_wlogw_S1 hw1 hw2)

private lemma hIG_s1_wlogw : (39.20 : ℝ) ≤ IG s1Wlogw := by
  have hs1 := hs1_bounds_wlogw
  have h := IG_wlogw_S1 (by linarith [hs1.1]) le_rfl
  have hs1_eq : s1Wlogw - 1 / 2 = log 100000 := by dsimp [s1Wlogw]; ring
  dsimp [FLin] at h; rw [hs1_eq] at h
  have hl100k := hl100k_wlogw
  have hFl_lo : (0.19 : ℝ) * 11.512 + 2.00 * (11.512 * (2.4433 - 1)) ≤
      0.19 * log 100000 + 2.00 * (log 100000 * (log (log 100000) - 1)) := by
    have hm := mul_le_mul hl100k.1 (by linarith only [hz_brk_100k.1] : (2.4433 - 1 : ℝ) ≤ log (log 100000) - 1) (by norm_num) (by linarith only [hl100k.1])
    linarith only [hl100k.1, hm]
  have hFl_hi : (0.19 : ℝ) * (6.5 - 1 / 2) + 2.00 * ((6.5 - 1 / 2) * (log (6.5 - 1 / 2) - 1)) ≤
      0.19 * 6.0 + 2.00 * (6.0 * (1.792 - 1)) := by linarith only [hlog_6_wlogw.2]
  linarith only [h, hIG_65_wlogw, hFl_lo, hFl_hi]

private lemma IG_wlogw_S2 {t : ℝ} (h1 : s1Wlogw ≤ t) (h2 : t ≤ s2Wlogw) :
    IG s1Wlogw + 0.92 * (FLin (-1.23) 2.58 t - FLin (-1.23) 2.58 s1Wlogw) ≤ IG t :=
  IG_bootstrap_seg (by linarith [hs1_bounds_wlogw.1]) h1 fun s hs1 hs2 =>
    IG_piecewise_bounds.2.1 (log (s - 1 / 2))
      (Real.log_le_log (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 11.512) hl100k_wlogw.1) (by dsimp [s1Wlogw] at hs1; linarith : log 100000 ≤ s - 1 / 2))
      (Real.log_le_log (by linarith [hs1_bounds_wlogw.1]) (by dsimp [s2Wlogw] at h2; linarith : s - 1 / 2 ≤ log ((10 : ℝ) ^ 8)))

private lemma IG_wlogw_p2 {w : ℝ} (hw1 : s1Wlogw ≤ w) (hw2 : w ≤ s2Wlogw) :
    2 * (w * log w - w + 1) ≤ IG w := by
  have hS2 := IG_wlogw_S2 hw1 hw2
  have hIG_s1 := hIG_s1_wlogw
  have hl100k := hl100k_wlogw
  have hl1e8 := hl1e8_wlogw
  have hlog_z100k := hz_brk_100k
  have hlog_z1e8 := hz_brk_1e8
  have hs1 := hs1_bounds_wlogw
  have hs2 := hs2_bounds_wlogw
  have hlogs2_hi := hlogs2_hi_wlogw
  let d : ℝ → ℝ := fun u => IG s1Wlogw + 0.92 * (FLin (-1.23) 2.58 u - FLin (-1.23) 2.58 s1Wlogw) - 2 * (u * log u - u + 1)
  have hderiv : ∀ u ∈ Set.Icc s1Wlogw s2Wlogw,
      HasDerivAt d (0.92 * (-1.23 + 2.58 * log (u - 1 / 2)) - 2 * log u) u := by
    intro u hu
    have hd1 : HasDerivAt (fun x : ℝ => FLin (-1.23) 2.58 x) (-1.23 + 2.58 * log (u - 1 / 2)) u := by
      have hsub : HasDerivAt (fun x : ℝ => x - 1 / 2) 1 u := (hasDerivAt_id u).sub_const _
      have hlg : HasDerivAt (fun x : ℝ => log (x - 1 / 2)) (1 / (u - 1 / 2)) u :=
        (hsub.log (by linarith [hu.1, hs1.1])).congr_deriv (by ring)
      exact ((hsub.const_mul (-1.23)).add (((hsub.mul hlg).sub hsub).const_mul 2.58)).congr_deriv (by rw [mul_one_div_cancel (by linarith [hu.1, hs1.1])]; ring)
    have hd2 : HasDerivAt (fun x : ℝ => x * log x - x + 1) (log u) u :=
      (((hasDerivAt_id u).mul (Real.hasDerivAt_log (by linarith [hu.1, hs1.1]))).sub (hasDerivAt_id u) |>.add_const 1).congr_deriv
        (by dsimp only [id]; rw [one_mul, mul_inv_cancel₀ (by linarith [hu.1, hs1.1])]; ring)
    exact (((hd1.sub_const _).const_mul 0.92).const_add (IG s1Wlogw) |>.sub (hd2.const_mul 2))
  have hneg : ∀ u ∈ Set.Icc s1Wlogw s2Wlogw, 0.92 * (-1.23 + 2.58 * log (u - 1 / 2)) - 2 * log u ≤ 0 := by
    intro u hu
    have h1 : log (u - 1 / 2) ≤ log u := Real.log_le_log (by linarith [hu.1, hs1.1]) (by linarith)
    have h2 : log u ≤ 2.9403 := (Real.log_le_log (by linarith [hu.1, hs1.1]) hu.2).trans hlogs2_hi
    linarith
  have hanti : AntitoneOn d (Set.Icc s1Wlogw s2Wlogw) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [(hderiv u (interior_subset hu)).deriv]; exact hneg u (interior_subset hu))
  have hd_end : 0 ≤ d s2Wlogw := by
    have hs1_eq : s1Wlogw - 1 / 2 = log 100000 := by dsimp [s1Wlogw]; ring
    have hs2_eq : s2Wlogw - 1 / 2 = log ((10 : ℝ) ^ 8) := by dsimp [s2Wlogw]; ring
    dsimp [d, FLin]; rw [hs1_eq, hs2_eq]
    have hFl_lo : (-1.23 : ℝ) * 18.420 + 2.58 * (18.420 * (2.9134 - 1)) ≤
        -1.23 * log ((10 : ℝ) ^ 8) + 2.58 * (log ((10 : ℝ) ^ 8) * (log (log ((10 : ℝ) ^ 8)) - 1)) := by
      have heq1 : (-1.23 : ℝ) * log ((10 : ℝ) ^ 8) + 2.58 * (log ((10 : ℝ) ^ 8) * (log (log ((10 : ℝ) ^ 8)) - 1)) =
          log ((10 : ℝ) ^ 8) * (2.58 * (log (log ((10 : ℝ) ^ 8)) - 1) - 1.23) := by ring
      rw [heq1]
      have hm := mul_le_mul hl1e8.1 (by linarith only [hlog_z1e8.1] : 2.58 * (2.9134 - 1) - 1.23 ≤ 2.58 * (log (log ((10 : ℝ) ^ 8)) - 1) - 1.23) (by norm_num) (le_trans (by norm_num : (0 : ℝ) ≤ 18.420) hl1e8.1)
      linarith only [hm]
    have hFl_hi : (-1.23 : ℝ) * log 100000 + 2.58 * (log 100000 * (log (log 100000) - 1)) ≤
        -1.23 * 11.514 + 2.58 * (11.514 * (2.4437 - 1)) := by
      have heq1 : (-1.23 : ℝ) * log 100000 + 2.58 * (log 100000 * (log (log 100000) - 1)) =
          log 100000 * (2.58 * (log (log 100000) - 1) - 1.23) := by ring
      rw [heq1]
      have hm := mul_le_mul hl100k.2 (by linarith only [hlog_z100k.2] : 2.58 * (log (log 100000) - 1) - 1.23 ≤ 2.58 * (2.4437 - 1) - 1.23) (by linarith only [hlog_z100k.1]) (by norm_num)
      linarith only [hm]
    have hts2 : s2Wlogw * log s2Wlogw - s2Wlogw + 1 ≤ 18.921 * 2.9403 - 18.920 + 1 := by
      have hm := mul_le_mul hs2.2 hlogs2_hi (Real.log_nonneg (by linarith [hs2.1] : (1 : ℝ) ≤ s2Wlogw)) (by norm_num)
      linarith only [hs2.1, hm]
    linarith only [hIG_s1, hFl_lo, hFl_hi, hts2]
  exact (sub_nonneg.mp (hd_end.trans (hanti ⟨hw1, hw2⟩ ⟨by linarith [hs1.2, hs2.1], le_rfl⟩ hw2))).trans hS2

private lemma hIG_s2_wlogw : (75.58 : ℝ) ≤ IG s2Wlogw := by
  have hs1 := hs1_bounds_wlogw
  have hs2 := hs2_bounds_wlogw
  have h := IG_wlogw_S2 (by linarith [hs1.2, hs2.1]) le_rfl
  have hs1_eq : s1Wlogw - 1 / 2 = log 100000 := by dsimp [s1Wlogw]; ring
  have hs2_eq : s2Wlogw - 1 / 2 = log ((10 : ℝ) ^ 8) := by dsimp [s2Wlogw]; ring
  dsimp [FLin] at h; rw [hs1_eq, hs2_eq] at h
  have hl100k := hl100k_wlogw
  have hl1e8 := hl1e8_wlogw
  have hFl_lo : (-1.23 : ℝ) * 18.420 + 2.58 * (18.420 * (2.9134 - 1)) ≤
      -1.23 * log ((10 : ℝ) ^ 8) + 2.58 * (log ((10 : ℝ) ^ 8) * (log (log ((10 : ℝ) ^ 8)) - 1)) := by
    have heq1 : (-1.23 : ℝ) * log ((10 : ℝ) ^ 8) + 2.58 * (log ((10 : ℝ) ^ 8) * (log (log ((10 : ℝ) ^ 8)) - 1)) =
        log ((10 : ℝ) ^ 8) * (2.58 * (log (log ((10 : ℝ) ^ 8)) - 1) - 1.23) := by ring
    rw [heq1]
    have hm := mul_le_mul hl1e8.1 (by linarith only [hz_brk_1e8.1] : 2.58 * (2.9134 - 1) - 1.23 ≤ 2.58 * (log (log ((10 : ℝ) ^ 8)) - 1) - 1.23) (by norm_num) (le_trans (by norm_num : (0 : ℝ) ≤ 18.420) hl1e8.1)
    linarith only [hm]
  have hFl_hi : (-1.23 : ℝ) * log 100000 + 2.58 * (log 100000 * (log (log 100000) - 1)) ≤
      -1.23 * 11.514 + 2.58 * (11.514 * (2.4437 - 1)) := by
    have heq1 : (-1.23 : ℝ) * log 100000 + 2.58 * (log 100000 * (log (log 100000) - 1)) =
        log 100000 * (2.58 * (log (log 100000) - 1) - 1.23) := by ring
    rw [heq1]
    have hm := mul_le_mul hl100k.2 (by linarith only [hz_brk_100k.2] : 2.58 * (log (log 100000) - 1) - 1.23 ≤ 2.58 * (2.4437 - 1) - 1.23) (by linarith only [hz_brk_100k.1]) (by norm_num)
    linarith only [hm]
  linarith only [h, hIG_s1_wlogw, hFl_lo, hFl_hi]

private lemma IG_wlogw_p3 {w : ℝ} (hw1 : s2Wlogw ≤ w) (hw2 : w ≤ 40) :
    2 * (w * log w - w + 1) ≤ IG w := by
  have hIG_s2 := hIG_s2_wlogw
  have hs2 := hs2_bounds_wlogw
  have hlogs2_hi := hlogs2_hi_wlogw
  have hS3 : IG s2Wlogw + 0.92 * (FLin (-1.85) 2.81 w - FLin (-1.85) 2.81 s2Wlogw) ≤ IG w :=
    IG_bootstrap_seg (by linarith [hs2.1]) hw1 fun s hs1 hs2' =>
      IG_piecewise_bounds.2.2 (log (s - 1 / 2))
        (Real.log_le_log (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 18.420) hl1e8_wlogw.1) (by dsimp [s2Wlogw] at hs1; linarith : log ((10 : ℝ) ^ 8) ≤ s - 1 / 2))
        ((Real.log_le_log (by linarith [hs2.1]) (by linarith : s - 1 / 2 ≤ 39.5)).trans (by linarith [hlog_395_wlogw.2]))
  let d : ℝ → ℝ := fun u => IG s2Wlogw + 0.92 * (FLin (-1.85) 2.81 u - FLin (-1.85) 2.81 s2Wlogw) - 2 * (u * log u - u + 1)
  let d' : ℝ → ℝ := fun u => 0.92 * (-1.85 + 2.81 * log (u - 1 / 2)) - 2 * log u
  have hderiv : ∀ u ∈ Set.Icc s2Wlogw 40, HasDerivAt d (d' u) u := by
    intro u hu
    have hd1 : HasDerivAt (fun x : ℝ => FLin (-1.85) 2.81 x) (-1.85 + 2.81 * log (u - 1 / 2)) u := by
      have hsub : HasDerivAt (fun x : ℝ => x - 1 / 2) 1 u := (hasDerivAt_id u).sub_const _
      have hlg : HasDerivAt (fun x : ℝ => log (x - 1 / 2)) (1 / (u - 1 / 2)) u :=
        (hsub.log (by linarith [hu.1, hs2.1])).congr_deriv (by ring)
      exact ((hsub.const_mul (-1.85)).add (((hsub.mul hlg).sub hsub).const_mul 2.81)).congr_deriv (by rw [mul_one_div_cancel (by linarith [hu.1, hs2.1])]; ring)
    have hd2 : HasDerivAt (fun x : ℝ => x * log x - x + 1) (log u) u :=
      (((hasDerivAt_id u).mul (Real.hasDerivAt_log (by linarith [hu.1, hs2.1]))).sub (hasDerivAt_id u) |>.add_const 1).congr_deriv
        (by dsimp only [id]; rw [one_mul, mul_inv_cancel₀ (by linarith [hu.1, hs2.1])]; ring)
    exact (((hd1.sub_const _).const_mul 0.92).const_add (IG s2Wlogw) |>.sub (hd2.const_mul 2))
  have hderiv2 : ∀ u ∈ Set.Icc s2Wlogw 40, HasDerivAt d' (0.92 * 2.81 / (u - 1 / 2) - 2 / u) u := by
    intro u hu
    have hsub : HasDerivAt (fun x : ℝ => x - 1 / 2) 1 u := (hasDerivAt_id u).sub_const _
    have hlg : HasDerivAt (fun x : ℝ => log (x - 1 / 2)) (1 / (u - 1 / 2)) u :=
      (hsub.log (by linarith [hu.1, hs2.1])).congr_deriv (by ring)
    exact (((hlg.const_mul 2.81).const_add (-1.85)).const_mul 0.92 |>.sub ((Real.hasDerivAt_log (by linarith [hu.1, hs2.1])).const_mul 2)).congr_deriv (by ring)
  have hmono' : MonotoneOn d' (Set.Icc s2Wlogw 40) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun u hu => (hderiv2 u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hderiv2 u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [(hderiv2 u (interior_subset hu)).deriv]
        have h1 := (interior_subset hu).1
        rw [sub_nonneg, div_le_div_iff₀ (by linarith [hs2.1]) (by linarith [hs2.1])]; linarith)
  have hd'_pos : 0 ≤ d' 21.5 := by
    have h210_lo : (3.044 : ℝ) ≤ log 21 := hlog_21_wlogw.1
    have h215u : log (21.5 : ℝ) ≤ 3.069 := hlog_215_wlogw
    have hsub_eq : (21.5 : ℝ) - 1 / 2 = 21 := by norm_num
    dsimp [d']; rw [hsub_eq]; linarith
  have hIG_s2_d : 0.14 ≤ d s2Wlogw := by
    dsimp [d, FLin]
    rw [sub_self, mul_zero, add_zero]
    have hts2 : s2Wlogw * log s2Wlogw - s2Wlogw + 1 ≤ 18.921 * 2.9403 - 18.920 + 1 := by
      have hm := mul_le_mul hs2.2 hlogs2_hi (Real.log_nonneg (by linarith [hs2.1] : (1 : ℝ) ≤ s2Wlogw)) (by norm_num)
      linarith only [hs2.1, hm]
    linarith only [hIG_s2, hts2]
  have hd'_s2 : -0.051 ≤ d' s2Wlogw := by
    have hs2_eq : s2Wlogw - 1 / 2 = log ((10 : ℝ) ^ 8) := by dsimp [s2Wlogw]; ring
    dsimp [d']; rw [hs2_eq]; linarith [hz_brk_1e8.1, hlogs2_hi]
  have hsub_t : ∀ u ∈ Set.Icc s2Wlogw 40, d s2Wlogw + d' s2Wlogw * (u - s2Wlogw) ≤ d u := by
    intro u hu
    let g : ℝ → ℝ := fun v => d v - d' s2Wlogw * (v - s2Wlogw)
    have hgd : ∀ v ∈ Set.Icc s2Wlogw 40, HasDerivAt g (d' v - d' s2Wlogw) v := fun v hv =>
      ((hderiv v hv).sub (((hasDerivAt_id v).sub_const s2Wlogw).const_mul (d' s2Wlogw))).congr_deriv (by ring)
    have hmg : MonotoneOn g (Set.Icc s2Wlogw 40) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun v hv => (hgd v hv).continuousAt.continuousWithinAt)
        (fun v hv => (hgd v (interior_subset hv)).differentiableAt.differentiableWithinAt)
        (fun v hv => by
          rw [(hgd v (interior_subset hv)).deriv]
          have := hmono' ⟨le_rfl, by linarith [hs2.2]⟩ (interior_subset hv) (interior_subset hv).1; linarith)
    have := hmg ⟨le_rfl, by linarith [hs2.2]⟩ hu hu.1
    dsimp [g] at this; linarith
  have hdw : 0 ≤ d w := by
    by_cases hw21 : w ≤ 21.5
    · have ht_ge := hsub_t w ⟨hw1, hw2⟩
      have hm1 : (-0.051 : ℝ) * (w - s2Wlogw) ≤ d' s2Wlogw * (w - s2Wlogw) := mul_le_mul_of_nonneg_right hd'_s2 (by linarith)
      linarith only [ht_ge, hm1, hIG_s2_d, hw21, hs2.1]
    · push Not at hw21
      have hd_215 : 0 ≤ d 21.5 := by
        have := hsub_t 21.5 ⟨by linarith [hs2.2], by norm_num⟩
        have hm1 : (-0.051 : ℝ) * (21.5 - s2Wlogw) ≤ d' s2Wlogw * (21.5 - s2Wlogw) := mul_le_mul_of_nonneg_right hd'_s2 (by linarith [hs2.2])
        linarith only [this, hm1, hIG_s2_d, hs2.1]
      have hmd : MonotoneOn d (Set.Icc 21.5 40) :=
        monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun v hv => (hderiv v ⟨by linarith [hv.1, hs2.2], hv.2⟩).continuousAt.continuousWithinAt)
          (fun v hv => (hderiv v ⟨by linarith [(interior_subset hv).1, hs2.2], (interior_subset hv).2⟩).differentiableAt.differentiableWithinAt)
          (fun v hv => by
            rw [(hderiv v ⟨by linarith [(interior_subset hv).1, hs2.2], (interior_subset hv).2⟩).deriv]
            have := hmono' ⟨by linarith [hs2.2], by norm_num⟩ ⟨by linarith [(interior_subset hv).1, hs2.2], (interior_subset hv).2⟩ (interior_subset hv).1
            linarith)
      exact hd_215.trans (hmd ⟨le_rfl, by norm_num⟩ ⟨hw21.le, hw2⟩ hw21.le)
  dsimp [d] at hdw; linarith

private lemma IG_wlogw_p4 {w : ℝ} (hw40 : 40 ≤ w) :
    2 * (w * log w - w + 1) ≤ IG w := by
  have h40 := IG_wlogw_p3 (by linarith [hs2_bounds_wlogw.2]) le_rfl
  have hsub := IG_sub_IG (a := 40) (b := w)
  have hint_log : ∫ t in (40 : ℝ)..w, 2 * log t = 2 * (w * log w - w + 1) - 2 * (40 * log 40 - 40 + 1) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => 2 * (t * log t - t + 1)) (fun t ht => ?_) ?_
    · rw [Set.uIcc_of_le hw40] at ht
      exact ((((hasDerivAt_id t).mul (Real.hasDerivAt_log (by linarith [ht.1]))).sub (hasDerivAt_id t) |>.add_const 1).const_mul 2).congr_deriv
        (by dsimp only [id]; rw [one_mul, mul_inv_cancel₀ (by linarith [ht.1])]; ring)
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hw40]
      exact continuousOn_const.mul (ContinuousOn.log (continuousOn_id' (Set.Icc 40 w)) fun t ht => by linarith [ht.1])
  have hmono : ∫ t in (40 : ℝ)..w, 2 * log t ≤ ∫ t in (40 : ℝ)..w, G t :=
    intervalIntegral.integral_mono_on hw40
      (by refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hw40]; exact continuousOn_const.mul (ContinuousOn.log (continuousOn_id' (Set.Icc 40 w)) fun t ht => by linarith [ht.1]))
      (G_intervalIntegrable 40 w)
      fun t ht => G_ge_2_log_of_40 ht.1
  linarith

/-- Unconditional 3-piece analytic proof: `2 * (w * log w - w + 1) ≤ IG w` for all `w ≥ log 39.5`. -/
theorem IG_ge_2_wlogw {w : ℝ} (hw : log 39.5 ≤ w) :
    2 * (w * log w - w + 1) ≤ IG w := by
  by_cases hw6 : w ≤ 6.5
  · exact IG_wlogw_p0 hw hw6
  by_cases hw1 : w ≤ s1Wlogw
  · exact IG_wlogw_p1 (le_of_not_ge hw6) hw1
  by_cases hw2 : w ≤ s2Wlogw
  · exact IG_wlogw_p2 (le_of_not_ge hw1) hw2
  by_cases hw40 : w ≤ 40
  · exact IG_wlogw_p3 (le_of_not_ge hw2) hw40
  exact IG_wlogw_p4 (le_of_not_ge hw40)

/-! ## Section 4: BGMS25 Iterated Lower Bounds `h_k`, `T_k`, Lemmas 7C, 8C, and 9C -/

/-- Shifted tower `h_1 = 1`, `h_{k+1} = exp (h_k) + 1/2` (BGMS25 with `c = 1/2`). -/
noncomputable def hSeq : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | k + 2 => exp (hSeq (k + 1)) + 1 / 2

lemma hSeq_one : hSeq 1 = 1 := rfl
lemma hSeq_two : hSeq 2 = exp 1 + 1 / 2 := rfl
lemma hSeq_succ {k : ℕ} (hk : 1 ≤ k) : hSeq (k + 1) = exp (hSeq k) + 1 / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

lemma hSeq_ge_expTower {k : ℕ} (hk : 1 ≤ k) : expTower (k - 1) ≤ hSeq k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp [hSeq, expTower_zero]
    · have h1 := ih (by omega)
      rw [show k + 1 - 1 = (k - 1) + 1 by omega, expTower_succ, hSeq_succ (by omega)]
      linarith [Real.exp_le_exp.mpr h1]

/-- Stronger inductive form: `hSeq k + 1 ≤ expTower k` for all `k ≥ 2`! -/
lemma hSeq_add_one_le_expTower {k : ℕ} (hk : 2 ≤ k) : hSeq k + 1 ≤ expTower k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk1 : k = 1
    · subst hk1
      rw [hSeq_two, expTower_succ, expTower_succ, expTower_zero]
      linarith [exp_exp_one_ge_1515, Real.exp_one_lt_d9]
    · have h1 := ih (by omega)
      rw [hSeq_succ (by omega), expTower_succ]
      have hmul : exp (hSeq k) + 2 ≤ exp (hSeq k + 1) := by
        have he : (2 : ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
        have hge2 : (2 : ℝ) ≤ exp (hSeq k) := le_trans he (Real.exp_le_exp.mpr (le_trans (expTower_ge_one _) (hSeq_ge_expTower (by omega))))
        rw [Real.exp_add]; nlinarith
      linarith [Real.exp_le_exp.mpr h1]

lemma hSeq_ge_one {k : ℕ} (hk : 1 ≤ k) : 1 ≤ hSeq k :=
  le_trans (expTower_ge_one _) (hSeq_ge_expTower hk)

/-- Iterated integral lower bound `T_k` (BGMS25, `c = 1/2`). -/
noncomputable def TSeq : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, z => if hSeq 1 < z then log z else 0
  | k + 2, z => if hSeq (k + 2) < z then ∫ w in hSeq (k + 1)..log (z - 1 / 2), TSeq (k + 1) w else 0

lemma TSeq_nonneg (k : ℕ) (z : ℝ) : 0 ≤ TSeq k z := by
  induction k generalizing z with
  | zero => simp [TSeq]
  | succ k ih =>
    cases k with
    | zero =>
      by_cases h : (1 : ℝ) < z
      · simp [TSeq, hSeq_one, h]; exact Real.log_nonneg h.le
      · simp [TSeq, hSeq_one, h]
    | succ m =>
      simp only [TSeq]; split_ifs with h
      · have hle : hSeq (m + 1) ≤ log (z - 1 / 2) := by
          have : exp (hSeq (m + 1)) < z - 1 / 2 := by rw [hSeq_succ (by omega)] at h; linarith
          exact ((Real.lt_log_iff_exp_lt (lt_of_lt_of_le (Real.exp_pos _) this.le)).mpr this).le
        exact intervalIntegral.integral_nonneg hle fun w _ => ih w
      · exact le_rfl

lemma TSeq_eq_zero_of_le {k : ℕ} {z : ℝ} (h : z ≤ hSeq k) : TSeq k z = 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => simp [TSeq, not_lt.mpr h]
    | succ m => simp [TSeq, not_lt.mpr h]

lemma TSeq_continuous {k : ℕ} (hk : 1 ≤ k) : Continuous (TSeq k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      change Continuous (fun z : ℝ => if (1 : ℝ) < z then log z else 0)
      refine continuous_iff_continuousAt.mpr fun z => ?_
      rcases lt_trichotomy z 1 with hlt | rfl | hgt
      · exact (continuousAt_const (y := (0 : ℝ))).congr (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun w (hw : w < 1) => by simp [not_lt.mpr hw.le])
      · rw [Metric.continuousAt_iff]
        intro ε hε
        refine ⟨min (1 / 2) (exp ε - 1), lt_min (by norm_num) (by linarith [Real.add_one_lt_exp hε.ne']), fun w hw => ?_⟩
        simp only [ite_eq_right (lt_irrefl _), Real.dist_eq, sub_zero] at hw ⊢
        split_ifs with h
        · rw [abs_of_nonneg (Real.log_nonneg h.le)]
          have : w < exp ε := by
            have := lt_of_lt_of_le hw (min_le_right _ _)
            rw [abs_of_pos (by linarith)] at this; linarith
          exact (Real.log_lt_iff_lt_exp (by linarith)).mpr this
        · simpa using hε
      · exact (Real.continuousAt_log (by linarith)).congr (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun w (hw : (1 : ℝ) < w) => by simp [hw])
    | succ m =>
      have hcont_prev : Continuous (TSeq (m + 1)) := ih (by omega)
      let F : ℝ → ℝ := fun u => ∫ w in hSeq (m + 1)..u, TSeq (m + 1) w
      have hF_cont : Continuous F := intervalIntegral.continuous_primitive (fun a b => hcont_prev.intervalIntegrable a b) _
      have hF_zero : F (hSeq (m + 1)) = 0 := by dsimp [F]; simp
      have hcomp_eq : ∀ z : ℝ, TSeq (m + 2) z = if hSeq (m + 2) < z then F (log (z - 1 / 2)) else 0 := fun _ => rfl
      refine continuous_iff_continuousAt.mpr fun z => ?_
      rw [show TSeq (m + 2) = fun w => if hSeq (m + 2) < w then F (log (w - 1 / 2)) else 0 from funext hcomp_eq]
      have hpos_h : 0 < hSeq (m + 2) - 1 / 2 := by rw [hSeq_succ (by omega)]; linarith [Real.exp_pos (hSeq (m + 1))]
      rcases lt_trichotomy z (hSeq (m + 2)) with hlt | rfl | hgt
      · exact (continuousAt_const (y := (0 : ℝ))).congr (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun w (hw : w < hSeq (m + 2)) => by simp [not_lt.mpr hw.le])
      · have hlim : Tendsto (fun w : ℝ => F (log (w - 1 / 2))) (nhds (hSeq (m + 2))) (nhds 0) := by
          have hl : log (hSeq (m + 2) - 1 / 2) = hSeq (m + 1) := by rw [hSeq_succ (by omega)]; ring_nf; exact Real.log_exp _
          rw [← hF_zero, ← hl]
          have hlog_c : ContinuousAt (fun w : ℝ => log (w - 1 / 2)) (hSeq (m + 2)) :=
            (continuousAt_id.sub continuousAt_const).log hpos_h.ne'
          exact hF_cont.continuousAt.comp hlog_c
        rw [Metric.continuousAt_iff]
        intro ε hε
        obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhds_nhds.mp hlim ε hε
        refine ⟨δ, hδ, fun w hw => ?_⟩
        simp only [ite_eq_right (lt_irrefl _), Real.dist_eq, sub_zero]
        split_ifs with hgt'
        · simpa [Real.dist_eq] using h hw
        · simpa using hε
      · have hlog_c : ContinuousAt (fun w : ℝ => log (w - 1 / 2)) z :=
          (continuousAt_id.sub continuousAt_const).log (show z - 1 / 2 ≠ 0 by linarith [hpos_h, hgt])
        exact (hF_cont.continuousAt.comp hlog_c).congr
          (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun w (hw : hSeq (m + 2) < w) => by simp [hw])

/-- Exact formula for `T_2`: `T_2 z = u * log u - u + 1` where `u = log (z - 1/2)` for `z > h_2`. -/
lemma TSeq_two_eq {z : ℝ} (hz : hSeq 2 < z) :
    TSeq 2 z = log (z - 1 / 2) * log (log (z - 1 / 2)) - log (z - 1 / 2) + 1 := by
  have hstep : TSeq 2 z = ∫ w in (1 : ℝ)..log (z - 1 / 2), if (1 : ℝ) < w then log w else 0 := by
    simp only [TSeq, ite_eq_left hz, hSeq_one]; rfl
  rw [hstep]
  have hu : 1 ≤ log (z - 1 / 2) := by
    have : exp 1 < z - 1 / 2 := by rw [hSeq_two] at hz; linarith
    exact ((Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos 1])).mpr this).le
  have hcongr : (∫ w in (1 : ℝ)..log (z - 1 / 2), if (1 : ℝ) < w then log w else 0) =
      ∫ w in (1 : ℝ)..log (z - 1 / 2), log w := by
    refine intervalIntegral.integral_congr fun w hw => ?_
    rw [Set.uIcc_of_le hu] at hw
    by_cases h1 : 1 < w
    · exact ite_eq_left h1
    · have : w = 1 := le_antisymm (le_of_not_gt h1) hw.1
      subst this; simp
  rw [hcongr]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 1) (b := log (z - 1 / 2))
    (f := fun w => w * log w - w) (f' := log)
    (fun w hw => by
      rw [Set.uIcc_of_le hu] at hw
      exact (((hasDerivAt_id w).mul (Real.hasDerivAt_log (by linarith [hw.1]))).sub (hasDerivAt_id w)).congr_deriv (by dsimp only [id]; field_simp [show w ≠ 0 by linarith [hw.1]]; ring))
    (ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le hu]; exact ContinuousOn.log continuousOn_id fun w hw => by linarith [hw.1]))
  simp

/-- **BGMS25 Lemma 7C** (`c = 1/2`): `2 * T_k z ≤ G z` for all `k ≥ 2` and `z : ℝ`. -/
theorem lemma_7C {k : ℕ} (hk : 2 ≤ k) (z : ℝ) : 2 * TSeq k z ≤ G z := by
  induction k generalizing z with
  | zero => omega
  | succ k ih =>
    by_cases hk1 : k = 1
    · subst hk1
      by_cases hz : z ≤ hSeq 2
      · rw [TSeq_eq_zero_of_le hz]; linarith [G_nonneg z]
      push Not at hz
      have hlog_ge1 : 1 ≤ log (z - 1 / 2) := by
        have : exp 1 < z - 1 / 2 := by rw [hSeq_two] at hz; linarith
        exact ((Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos 1])).mpr this).le
      have hT2 := TSeq_two_eq hz
      by_cases hz6 : z ≤ 6.5
      · have hG2 := G_ge_2_of_ge_one (le_trans (hSeq_ge_one (by omega)) hz.le)
        have hT2_le : TSeq 2 z ≤ 1 := by
          have hu : log (z - 1 / 2) ≤ 2 := (Real.log_le_log (by rw [hSeq_two] at hz; linarith [Real.exp_one_gt_d9]) (by linarith : z - 1 / 2 ≤ 6)).trans
            (by
              have : (6 : ℝ) ≤ exp 2 := by
                have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) (by linarith [Real.exp_one_gt_d9] : (2.7 : ℝ) ≤ exp 1) 2
                rw [← Real.exp_nat_mul] at h; norm_num at h; linarith
              exact (Real.log_le_iff_le_exp (by norm_num)).mpr this)
          rw [hT2]
          have hll : log (log (z - 1 / 2)) ≤ 1 := (Real.log_le_iff_le_exp (by linarith)).mpr (by linarith [Real.exp_one_gt_d9])
          have hll_nn : 0 ≤ log (log (z - 1 / 2)) := Real.log_nonneg hlog_ge1
          nlinarith
        linarith
      push Not at hz6
      by_cases hz40 : z ≤ 40
      · have hG := G_ge_092_IG hz6.le
        have hIG := IG_ge_linear_global hlog_ge1
        set u := log (z - 1 / 2)
        have hu_le : u ≤ 3.68 := (Real.log_le_log (by linarith) (by linarith : z - 1 / 2 ≤ 39.5)).trans
          ((log_rat_bounds (x := 39.5) (k := 5) (lo := 3.676) (hi := 3.68) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2)
        -- 2*(u*log u - u + 1) ≤ 0.92*(2*u + 0.20) = 1.84*u + 0.184 for u ∈ [1, 3.68]!
        have hlu : log u ≤ 1.31 := (Real.log_le_log (by linarith) hu_le).trans
          ((log_rat_bounds (x := 3.68) (k := 1) (lo := 1.30) (hi := 1.31) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2)
        rw [hT2]
        have hcomp : 2 * (u * log u - u + 1) ≤ 0.92 * (2 * u + 0.20) := by
          by_cases hu2 : u ≤ 2
          · have hlu2 : log u ≤ 1 := (Real.log_le_iff_le_exp (by linarith)).mpr (by linarith [Real.exp_one_gt_d9])
            have hll_nn : 0 ≤ log u := Real.log_nonneg hlog_ge1
            nlinarith
          · push Not at hu2; nlinarith
        linarith
      push Not at hz40
      have hG := G_ge_IG hz40.le
      have hIG := IG_ge_2_wlogw (Real.log_le_log (by norm_num) (by linarith : 39.5 ≤ z - 1 / 2))
      rw [hT2]; linarith
    · by_cases hz : z ≤ hSeq (k + 1)
      · rw [TSeq_eq_zero_of_le hz]; linarith [G_nonneg z]
      push Not at hz
      have hlog_ge : hSeq k ≤ log (z - 1 / 2) := by
        have : exp (hSeq k) < z - 1 / 2 := by rw [hSeq_succ (by omega)] at hz; linarith
        exact ((Real.lt_log_iff_exp_lt (lt_of_lt_of_le (Real.exp_pos _) this.le)).mpr this).le
      by_cases hk2 : k = 2
      · subst hk2
        by_cases hz40 : z ≤ 40
        · have hG2 := G_ge_2_of_ge_one (le_trans (hSeq_ge_one (by omega)) hz.le)
          have hT3 : TSeq 3 z ≤ 1 := by
            simp only [TSeq, ite_eq_left hz]
            have hu : log (z - 1 / 2) ≤ 3.68 := (Real.log_le_log (by rw [hSeq_succ (by omega : 1 ≤ 2)] at hz; linarith [Real.exp_pos (hSeq 2)]) (by linarith : z - 1 / 2 ≤ 39.5)).trans
              ((log_rat_bounds (x := 39.5) (k := 5) (lo := 3.676) (hi := 3.68) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2)
            have hh2 : (3.21 : ℝ) ≤ hSeq 2 := by rw [hSeq_two]; linarith [Real.exp_one_gt_d9]
            have hT2_bd : ∀ w ≤ 3.68, TSeq 2 w ≤ 1 := fun w hw => by
              by_cases hw2 : w ≤ hSeq 2
              · rw [TSeq_eq_zero_of_le hw2]; norm_num
              push Not at hw2
              rw [TSeq_two_eq hw2]
              have hv : log (w - 1 / 2) ≤ 1.2 := (Real.log_le_log (by rw [hSeq_two] at hw2; linarith [Real.exp_one_gt_d9]) (by linarith : w - 1 / 2 ≤ 3.18)).trans
                ((log_rat_bounds (x := 3.18) (k := 1) (lo := 1.15) (hi := 1.2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2)
              have hv_ge : 1 ≤ log (w - 1 / 2) := by
                have : exp 1 < w - 1 / 2 := by rw [hSeq_two] at hw2; linarith
                exact ((Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos 1])).mpr this).le
              have hlv : log (log (w - 1 / 2)) ≤ 0.2 := (Real.log_le_sub_one_of_pos (x := log (w - 1 / 2)) (by linarith)).trans (by linarith)
              nlinarith [Real.log_nonneg hv_ge]
            calc ∫ w in hSeq 2..log (z - 1 / 2), TSeq 2 w
                ≤ ∫ _w in hSeq 2..log (z - 1 / 2), (1 : ℝ) :=
                  intervalIntegral.integral_mono_on hlog_ge ((TSeq_continuous (by omega)).intervalIntegrable _ _) intervalIntegrable_const
                    (fun w hw => hT2_bd w (hw.2.trans hu))
              _ = log (z - 1 / 2) - hSeq 2 := by simp
              _ ≤ 1 := by linarith
          linarith
        push Not at hz40
        have hG := G_ge_IG hz40.le
        have hlow_nn : 0 ≤ ∫ w in (1 : ℝ)..hSeq 2, G w :=
          intervalIntegral.integral_nonneg (hSeq_ge_one (by omega)) fun w _ => G_nonneg w
        have hsp := intervalIntegral.integral_add_adjacent_intervals
          (G_intervalIntegrable 1 (hSeq 2)) (G_intervalIntegrable (hSeq 2) (log (z - 1 / 2)))
        have hmono : 2 * ∫ w in hSeq 2..log (z - 1 / 2), TSeq 2 w ≤ ∫ w in hSeq 2..log (z - 1 / 2), G w := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_mono_on hlog_ge
            (((TSeq_continuous (by omega)).intervalIntegrable _ _).const_mul 2)
            (G_intervalIntegrable _ _)
            fun w _ => ih (by omega) w
        have hT3 : TSeq 3 z = ∫ w in hSeq 2..log (z - 1 / 2), TSeq 2 w := by simp only [TSeq, ite_eq_left hz]
        unfold IG at hG; rw [hT3]; linarith
      · have hk3 : 3 ≤ k := by omega
        have hmono_h : ∀ m : ℕ, 4 ≤ m → hSeq 4 ≤ hSeq m := fun m hm => by
          induction m with
          | zero => omega
          | succ m ihm =>
            by_cases hm3 : m = 3
            · subst hm3; exact le_rfl
            · have h1 := ihm (by omega)
              have hm1 : 1 ≤ m := by omega
              rw [hSeq_succ hm1]
              exact h1.trans (by linarith [Real.add_one_le_exp (hSeq m)])
        have h4_ge40 : (40 : ℝ) ≤ hSeq 4 := by
          rw [hSeq_succ (by omega)]
          have h3a : (15.15 : ℝ) ≤ expTower 2 := by simpa [expTower_succ, expTower_zero] using exp_exp_one_ge_1515
          have h3 : (15.15 : ℝ) ≤ hSeq 3 := h3a.trans (hSeq_ge_expTower (k := 3) (by omega))
          have h15 : (40 : ℝ) ≤ exp 15.15 := by
            have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) (by linarith [Real.exp_one_gt_d9] : (2.7 : ℝ) ≤ exp 1) 4
            rw [← Real.exp_nat_mul] at hp; norm_num at hp
            exact (by linarith : (40 : ℝ) ≤ exp 4).trans (Real.exp_le_exp.mpr (by norm_num))
          linarith [Real.exp_le_exp.mpr h3]
        have hz40 : 40 ≤ z := by linarith [hmono_h (k + 1) (by omega), h4_ge40]
        have hG := G_ge_IG hz40
        have hlow_nn : 0 ≤ ∫ w in (1 : ℝ)..hSeq k, G w :=
          intervalIntegral.integral_nonneg (hSeq_ge_one (by omega)) fun w _ => G_nonneg w
        have hsp := intervalIntegral.integral_add_adjacent_intervals
          (G_intervalIntegrable 1 (hSeq k)) (G_intervalIntegrable (hSeq k) (log (z - 1 / 2)))
        have hmono : 2 * ∫ w in hSeq k..log (z - 1 / 2), TSeq k w ≤ ∫ w in hSeq k..log (z - 1 / 2), G w := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_mono_on hlog_ge
            (((TSeq_continuous (by omega)).intervalIntegrable _ _).const_mul 2)
            (G_intervalIntegrable _ _)
            fun w _ => ih (by omega) w
        have hTk : TSeq (k + 1) z = ∫ w in hSeq k..log (z - 1 / 2), TSeq k w := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ k)
          simp only [TSeq, ite_eq_left hz]
        unfold IG at hG; rw [hTk]; linarith

/-- Helper: `log t / t ≤ 1 / exp 1` for all `t > 0`. -/
private lemma log_div_self_le_inv_exp {t : ℝ} (ht : 0 < t) : log t / t ≤ 1 / exp 1 := by
  have h1 := Real.log_le_sub_one_of_pos (x := t / exp 1) (by positivity)
  rw [Real.log_div ht.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
  rw [div_le_div_iff₀ ht (Real.exp_pos 1)]
  have hmul : t / exp 1 * exp 1 = t := div_mul_cancel₀ t (Real.exp_pos 1).ne'
  nlinarith [Real.exp_pos 1]

/-- **BGMS25 Lemma 9C** for `k = 2` (`c = 1/2`, `a₂ = 1`): `log z * log_2 z - log z ≤ T_2 z` for `z ≥ e_2`. -/
theorem lemma_9C_two {z : ℝ} (hz : expTower 2 ≤ z) :
    log z * log (log z) - log z ≤ TSeq 2 z := by
  have hh2 : hSeq 2 < z := lt_of_lt_of_le (by linarith [hSeq_add_one_le_expTower (by omega : 2 ≤ 2)]) hz
  rw [TSeq_two_eq hh2]
  set v := log z
  set u := log (z - 1 / 2)
  have hz_ge15 : (15.15 : ℝ) ≤ z := exp_exp_one_ge_1515.trans (by simpa [expTower_succ, expTower_zero] using hz)
  have hv_ge_e : exp 1 ≤ v := by
    simpa [expTower_succ, expTower_zero, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hz
  have hu_ge1 : 1 ≤ u := by
    have : exp 1 ≤ z - 1 / 2 := by linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by linarith)).mpr this
  have huv : u ≤ v := Real.log_le_log (by linarith) (by linarith)
  have hdiff : v * log v - v - (u * log u - u) ≤ (v - u) * log v := by
    have h1 : ∫ t in u..v, log t = (v * log v - v) - (u * log u - u) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => by
        rw [Set.uIcc_of_le huv] at ht
        exact (((hasDerivAt_id t).mul (Real.hasDerivAt_log (by linarith [ht.1]))).sub (hasDerivAt_id t)).congr_deriv (by dsimp only [id]; field_simp [show t ≠ 0 by linarith [ht.1]]; ring))
        ((ContinuousOn.log (continuousOn_id' (Set.Icc u v)) fun t (ht : t ∈ Set.Icc u v) => by linarith [ht.1]).intervalIntegrable_of_Icc huv)
    rw [← h1]
    calc ∫ t in u..v, log t ≤ ∫ _t in u..v, log v :=
          intervalIntegral.integral_mono_on huv
            ((ContinuousOn.log (continuousOn_id' (Set.Icc u v)) fun t (ht : t ∈ Set.Icc u v) => by linarith [ht.1]).intervalIntegrable_of_Icc huv)
            intervalIntegrable_const fun t ht => Real.log_le_log (by linarith [ht.1]) ht.2
      _ = (v - u) * log v := by simp
  have hvmu : (v - u) * log v ≤ 1 := by
    have h1 : v - u ≤ 0.5 / (z - 1 / 2) := by
      dsimp [v, u]; rw [← Real.log_div (by linarith) (by linarith)]
      have h2 := Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith) : 0 < z / (z - 1 / 2))
      have : z / (z - 1 / 2) - 1 = 0.5 / (z - 1 / 2) := by
        have hne2 : z * 2 - 1 ≠ 0 := by linarith
        field_simp [show z - 1 / 2 ≠ 0 by linarith, hne2]; ring
      linarith
    have h2 : log v ≤ v := by linarith [Real.log_le_sub_one_of_pos (x := v) (by linarith [Real.exp_pos 1])]
    have h3 : log z ≤ 2 * sqrt z := by
      have := Real.log_le_rpow_div (x := z) (ε := 1 / 2) (by linarith) (by norm_num)
      rw [← Real.sqrt_eq_rpow] at this; linarith
    have h4 : (0.5 : ℝ) / (z - 1 / 2) * (2 * sqrt z) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one (by linarith)]
      have := Real.sq_sqrt (by linarith : 0 ≤ z)
      nlinarith [Real.sqrt_nonneg z]
    have hv_nn : 0 ≤ log v := Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ)])
    calc (v - u) * log v ≤ (0.5 / (z - 1 / 2)) * log v := mul_le_mul_of_nonneg_right h1 hv_nn
      _ ≤ (0.5 / (z - 1 / 2)) * (2 * sqrt z) := mul_le_mul_of_nonneg_left (h2.trans h3) (div_nonneg (by norm_num) (by linarith))
      _ ≤ 1 := h4
  linarith

/-- **BGMS25 Lemma 9C** for `k = 3` (`c = 1/2`, `a₃ = 1.37`):
`log z * log_2 z * log_3 z - 1.37 * log z * log_2 z ≤ T_3 z` for `z ≥ e_3`. -/
theorem lemma_9C_three {z : ℝ} (hz : expTower 3 ≤ z) :
    log z * log (log z) * log (log (log z)) - 1.37 * (log z * log (log z)) ≤ TSeq 3 z := by
  have hh3 : hSeq 3 < z := lt_of_lt_of_le (by linarith [hSeq_add_one_le_expTower (by omega : 2 ≤ 3)]) hz
  set v := log z
  set w := log (z - 1 / 2)
  have he2_ge : (15.15 : ℝ) ≤ expTower 2 := by simpa [expTower_succ, expTower_zero] using exp_exp_one_ge_1515
  have hz_ge : (3 * 10 ^ 6 : ℝ) ≤ z := by
    have h15 : (3 * 10 ^ 6 : ℝ) ≤ exp 15.15 := by
      have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.718) (by linarith [Real.exp_one_gt_d9] : (2.718 : ℝ) ≤ exp 1) 15
      rw [← Real.exp_nat_mul] at hp; norm_num at hp
      exact (by linarith : (3 * 10 ^ 6 : ℝ) ≤ exp 15).trans (Real.exp_le_exp.mpr (by norm_num))
    exact (h15.trans (Real.exp_le_exp.mpr he2_ge)).trans (by simpa [expTower_succ] using hz)
  have hv_ge : expTower 2 ≤ v := by simpa [expTower_succ, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hz
  have hv_ge15 : (15.15 : ℝ) ≤ v := he2_ge.trans hv_ge
  have hw_ge_h2 : hSeq 2 ≤ w := by
    have : exp (hSeq 2) ≤ z - 1 / 2 := by have h1 := hh3.le; rw [hSeq_succ (by omega)] at h1; linarith
    exact (Real.le_log_iff_exp_le (by linarith)).mpr this
  have hlogv_ge_e : exp 1 ≤ log v := by
    simpa [expTower_succ, expTower_zero, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hv_ge
  have hllv_ge1 : 1 ≤ log (log v) := (Real.le_log_iff_exp_le (by linarith [Real.exp_pos 1])).mpr hlogv_ge_e
  have hvw : w ≤ v := Real.log_le_log (by linarith) (by linarith)
  have hw_ge3 : (3.2 : ℝ) ≤ w := le_trans (by rw [hSeq_two]; linarith [Real.exp_one_gt_d9]) hw_ge_h2
  -- Step 1: TSeq 2 u ≥ log u * (log (log u) - 1) for all u ≥ hSeq 2!
  have hT2_all : ∀ u : ℝ, hSeq 2 ≤ u → log u * log (log u) - log u ≤ TSeq 2 u := by
    intro u hu
    by_cases h2 : expTower 2 ≤ u
    · exact lemma_9C_two h2
    · push Not at h2
      have hlu_pos : 0 < log u := Real.log_pos (by linarith [show (3.2 : ℝ) ≤ hSeq 2 by rw [hSeq_two]; linarith [Real.exp_one_gt_d9]])
      have hll_le : log (log u) ≤ 1 := (Real.log_le_iff_le_exp hlu_pos).mpr
        (by simpa [expTower_succ, expTower_zero, Real.log_exp] using Real.log_le_log (by linarith [hSeq_ge_one (by omega : 1 ≤ 2)]) h2.le)
      have hneg : log u * log (log u) - log u ≤ 0 := by nlinarith
      exact hneg.trans (TSeq_nonneg 2 u)
  -- Step 2: Antiderivative F3(u) = u * log u * log (log u) - u * log u - u * log (log u)
  let F3 : ℝ → ℝ := fun u => u * log u * log (log u) - u * log u - u * log (log u)
  have hF3_deriv : ∀ u ∈ Set.Icc (hSeq 2) w, HasDerivAt F3 (log u * log (log u) - log u - 1 / log u) u := by
    intro u hu
    have hu_ge : (3.2 : ℝ) ≤ u := le_trans (by rw [hSeq_two]; linarith [Real.exp_one_gt_d9]) hu.1
    have hu0 : u ≠ 0 := by linarith
    have hlu_pos : 0 < log u := Real.log_pos (by linarith)
    have hlu0 : log u ≠ 0 := hlu_pos.ne'
    have hll : HasDerivAt (fun t : ℝ => log (log t)) (1 / (u * log u)) u :=
      ((Real.hasDerivAt_log hu0).log hlu0).congr_deriv (by field_simp [hu0, hlu0])
    have hd1 : HasDerivAt (fun t : ℝ => t * log t) (log u + 1) u :=
      ((hasDerivAt_id u).mul (Real.hasDerivAt_log hu0)).congr_deriv (by dsimp only [id]; field_simp [hu0])
    have hd2 : HasDerivAt (fun t : ℝ => t * log t * log (log t)) ((log u + 1) * log (log u) + 1) u :=
      (hd1.mul hll).congr_deriv (by field_simp [hu0, hlu0])
    have hd3 : HasDerivAt (fun t : ℝ => t * log (log t)) (log (log u) + 1 / log u) u :=
      ((hasDerivAt_id u).mul hll).congr_deriv (by dsimp only [id]; field_simp [hu0, hlu0])
    exact ((hd2.sub hd1).sub hd3).congr_deriv (by ring)
  have hT3_ge_F3 : F3 w - F3 (hSeq 2) ≤ TSeq 3 z := by
    have hT3_eq : TSeq 3 z = ∫ u in hSeq 2..w, TSeq 2 u := by
      change (if hSeq 3 < z then ∫ u in hSeq 2..log (z - 1 / 2), TSeq 2 u else 0) = _
      exact ite_eq_left hh3
    rw [hT3_eq]
    have hcont_g : ContinuousOn (fun u : ℝ => log u * log (log u) - log u) (Set.Icc (hSeq 2) w) := by
      have hlu_ne : ∀ u ∈ Set.Icc (hSeq 2) w, log u ≠ 0 := fun u hu =>
        (Real.log_pos (by linarith [hu.1, show (3.2 : ℝ) ≤ hSeq 2 by rw [hSeq_two]; linarith [Real.exp_one_gt_d9]])).ne'
      have hu_ne : ∀ u ∈ Set.Icc (hSeq 2) w, u ≠ 0 := fun u hu => by linarith [hu.1, show (3.2 : ℝ) ≤ hSeq 2 by rw [hSeq_two]; linarith [Real.exp_one_gt_d9]]
      exact ((ContinuousOn.log continuousOn_id hu_ne).mul (ContinuousOn.log (ContinuousOn.log continuousOn_id hu_ne) hlu_ne)).sub (ContinuousOn.log continuousOn_id hu_ne)
    have hcont_F3' : ContinuousOn (fun u : ℝ => log u * log (log u) - log u - 1 / log u) (Set.Icc (hSeq 2) w) := by
      have hlu_ne : ∀ u ∈ Set.Icc (hSeq 2) w, log u ≠ 0 := fun u hu =>
        (Real.log_pos (by linarith [hu.1, show (3.2 : ℝ) ≤ hSeq 2 by rw [hSeq_two]; linarith [Real.exp_one_gt_d9]])).ne'
      exact hcont_g.sub (continuousOn_const.div (ContinuousOn.log continuousOn_id fun u hu => by linarith [hu.1, show (3.2 : ℝ) ≤ hSeq 2 by rw [hSeq_two]; linarith [Real.exp_one_gt_d9]]) hlu_ne)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => hF3_deriv u (by rwa [Set.uIcc_of_le hw_ge_h2] at hu))
      (hcont_F3'.intervalIntegrable_of_Icc hw_ge_h2)
    calc F3 w - F3 (hSeq 2) = ∫ u in hSeq 2..w, (log u * log (log u) - log u - 1 / log u) := hftc.symm
      _ ≤ ∫ u in hSeq 2..w, (log u * log (log u) - log u) :=
          intervalIntegral.integral_mono_on hw_ge_h2 (hcont_F3'.intervalIntegrable_of_Icc hw_ge_h2) (hcont_g.intervalIntegrable_of_Icc hw_ge_h2) fun u hu => by
            have : 0 ≤ 1 / log u := div_nonneg zero_le_one (Real.log_nonneg (by linarith [hu.1, show (3.2 : ℝ) ≤ hSeq 2 by rw [hSeq_two]; linarith [Real.exp_one_gt_d9]]))
            linarith
      _ ≤ ∫ u in hSeq 2..w, TSeq 2 u :=
          intervalIntegral.integral_mono_on hw_ge_h2 (hcont_g.intervalIntegrable_of_Icc hw_ge_h2) ((TSeq_continuous (by omega)).intervalIntegrable _ _) fun u hu => hT2_all u hu.1
  -- Step 3: F3 (hSeq 2) ≤ 0!
  have hF3_h2_neg : F3 (hSeq 2) ≤ 0 := by
    dsimp [F3]
    have hh2_pos : 0 < hSeq 2 := by rw [hSeq_two]; linarith [Real.exp_pos 1]
    have hh2_lt : hSeq 2 < 3.22 := by rw [hSeq_two]; linarith [Real.exp_one_lt_d9]
    have hh2_gt : 3.21 < hSeq 2 := by rw [hSeq_two]; linarith [Real.exp_one_gt_d9]
    have hlh2_gt : 1 < log (hSeq 2) := (Real.lt_log_iff_exp_lt hh2_pos).mpr (by linarith [Real.exp_one_lt_d9])
    have hlh2_lt : log (hSeq 2) < exp 1 := by
      have : hSeq 2 < exp (exp 1) := by linarith [exp_exp_one_ge_1515]
      exact (Real.log_lt_iff_lt_exp hh2_pos).mpr this
    have hllh2_pos : 0 ≤ log (log (hSeq 2)) := Real.log_nonneg hlh2_gt.le
    have hllh2_lt1 : log (log (hSeq 2)) ≤ 1 := (Real.log_le_iff_le_exp (by linarith)).mpr hlh2_lt.le
    have h1 : log (hSeq 2) * (log (log (hSeq 2)) - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have h2 : log (hSeq 2) * (log (log (hSeq 2)) - 1) - log (log (hSeq 2)) ≤ 0 := by linarith
    have h3 : hSeq 2 * (log (hSeq 2) * (log (log (hSeq 2)) - 1) - log (log (hSeq 2))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hh2_pos.le h2
    linarith
  -- Step 4: Compare F3 w against v * log v * log (log v) - 1.37 * (v * log v)
  have hlogw_ge1 : 1 ≤ log w := (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  have hlogw_le : log w ≤ log v := Real.log_le_log (by linarith) hvw
  have hllw_le : log (log w) ≤ log (log v) := Real.log_le_log (by linarith) hlogw_le
  have hterm1 : w * log w ≤ v * log v := mul_le_mul hvw hlogw_le (by linarith) (by linarith)
  have hterm2 : w * log (log w) ≤ 0.368 * (v * log v) := by
    have h1 : log (log v) / log v ≤ 1 / exp 1 := log_div_self_le_inv_exp (by linarith [Real.exp_pos 1])
    have h2 : (1 : ℝ) / exp 1 ≤ 0.368 := by rw [div_le_iff₀ (Real.exp_pos 1)]; linarith [Real.exp_one_gt_d9]
    have h3 : log (log v) ≤ 0.368 * log v := by
      have := h1.trans h2; exact (div_le_iff₀ (by linarith [Real.exp_pos 1])).mp this
    calc w * log (log w) ≤ v * log (log v) := mul_le_mul hvw hllw_le (Real.log_nonneg hlogw_ge1) (by linarith)
      _ ≤ v * (0.368 * log v) := mul_le_mul_of_nonneg_left h3 (by linarith)
      _ = 0.368 * (v * log v) := by ring
  have hterm3 : v * log v * log (log v) - w * log w * log (log w) ≤ 0.002 * (v * log v) := by
    let g : ℝ → ℝ := fun u => u * log u * log (log u)
    have hg_diff : g v - g w ≤ (v - w) * (3 * (v * log v)) := by
      have hdg : ∀ u ∈ Set.Icc w v, HasDerivAt g (log u * log (log u) + log (log u) + 1) u := by
        intro u hu
        have hu_ge : (3.2 : ℝ) ≤ u := hw_ge3.trans hu.1
        have hu0 : u ≠ 0 := by linarith
        have hlu0 : log u ≠ 0 := (Real.log_pos (by linarith)).ne'
        have hll : HasDerivAt (fun t : ℝ => log (log t)) (1 / (u * log u)) u :=
          ((Real.hasDerivAt_log hu0).log hlu0).congr_deriv (by field_simp [hu0, hlu0])
        have hd1 : HasDerivAt (fun t : ℝ => t * log t) (log u + 1) u :=
          ((hasDerivAt_id u).mul (Real.hasDerivAt_log hu0)).congr_deriv (by dsimp only [id]; field_simp [hu0])
        exact (hd1.mul hll).congr_deriv (by field_simp [hu0, hlu0])
      have hcg : ContinuousOn (fun u : ℝ => log u * log (log u) + log (log u) + 1) (Set.Icc w v) := by
        have hu_ne : ∀ u ∈ Set.Icc w v, u ≠ 0 := fun u hu => by linarith [hw_ge3, hu.1]
        have hlu_ne : ∀ u ∈ Set.Icc w v, log u ≠ 0 := fun u hu => (Real.log_pos (by linarith [hw_ge3, hu.1])).ne'
        exact (((ContinuousOn.log continuousOn_id hu_ne).mul (ContinuousOn.log (ContinuousOn.log continuousOn_id hu_ne) hlu_ne)).add
          (ContinuousOn.log (ContinuousOn.log continuousOn_id hu_ne) hlu_ne)).add continuousOn_const
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu => hdg u (by rwa [Set.uIcc_of_le hvw] at hu))
        (hcg.intervalIntegrable_of_Icc hvw)
      rw [← hftc]
      calc ∫ u in w..v, (log u * log (log u) + log (log u) + 1)
          ≤ ∫ _u in w..v, 3 * (v * log v) := by
            refine intervalIntegral.integral_mono_on hvw (hcg.intervalIntegrable_of_Icc hvw) intervalIntegrable_const fun u hu => ?_
            have hlu_le : log u ≤ log v := Real.log_le_log (by linarith [hu.1]) hu.2
            have hllu_le : log (log u) ≤ log (log v) := Real.log_le_log (by linarith [hlogw_ge1, Real.log_le_log (by linarith) hu.1]) hlu_le
            have hllu_nn : 0 ≤ log (log u) := Real.log_nonneg (hlogw_ge1.trans (Real.log_le_log (by linarith) hu.1))
            have h1 : log (log v) ≤ v := (Real.log_le_sub_one_of_pos (by linarith [Real.exp_pos 1])).trans (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < v)])
            have h2 : log (log v) ≤ v * log v := by nlinarith [hllv_ge1, hlogv_ge_e, Real.exp_one_gt_d9]
            have h3 : 1 ≤ v * log v := by nlinarith [hlogv_ge_e, Real.exp_one_gt_d9]
            have h4 : log u * log (log u) ≤ v * log v := by nlinarith [hlogw_ge1]
            linarith
        _ = (v - w) * (3 * (v * log v)) := by rw [intervalIntegral.integral_const, smul_eq_mul]
    have hvw_le : v - w ≤ 1 / z := by
      dsimp [v, w]; rw [← Real.log_div (by linarith) (by linarith)]
      have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith) : 0 < z / (z - 1 / 2))
      have h2 : z / (z - 1 / 2) - 1 = 0.5 / (z - 1 / 2) := by
        have hne2 : z * 2 - 1 ≠ 0 := by linarith
        field_simp [show z - 1 / 2 ≠ 0 by linarith, hne2]; ring
      have h3 : (0.5 : ℝ) / (z - 1 / 2) ≤ 1 / z := by rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      linarith
    have h3z : (1 / z) * 3 ≤ 0.002 := by
      have hz_pos : 0 < z := by linarith
      rw [one_div_mul_eq_div, div_le_iff₀ hz_pos]; linarith
    have hvlog_nn : 0 ≤ v * log v := mul_nonneg (by linarith) (by linarith [Real.exp_pos 1])
    calc g v - g w ≤ (v - w) * (3 * (v * log v)) := hg_diff
      _ ≤ (1 / z) * (3 * (v * log v)) := mul_le_mul_of_nonneg_right hvw_le (by linarith)
      _ = ((1 / z) * 3) * (v * log v) := by ring
      _ ≤ 0.002 * (v * log v) := mul_le_mul_of_nonneg_right h3z hvlog_nn
  linarith

/-! ## Section 4b: BGMS25 Lemma 8C and `erdos_320_variants_lower` -/

private lemma expTower_mono {a b : ℕ} (hab : a ≤ b) : expTower a ≤ expTower b := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (by rw [expTower_succ]; linarith [Real.add_one_le_exp (expTower m)])

private lemma prod_log_iter_deriv {m : ℕ} (hm : 1 ≤ m) {w : ℝ} (hw : expTower (m - 1) < w) :
    HasDerivAt (fun t : ℝ => t * ∏ j ∈ Finset.Icc 1 m, log^[j] t)
      ((∏ j ∈ Finset.Icc 1 m, log^[j] w) +
        ∑ i ∈ Finset.Icc 2 (m + 1), ∏ j ∈ Finset.Icc i m, log^[j] w) w := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      have hw0 : 0 < w := lt_of_lt_of_le (expTower_pos 0) hw.le
      simp only [Finset.Icc_self, Finset.prod_singleton, Function.iterate_one]
      rw [Finset.sum_singleton, show Finset.Icc 2 (0 + 1) = ∅ by decide, Finset.prod_empty]
      exact ((hasDerivAt_id w).mul (Real.hasDerivAt_log hw0.ne')).congr_deriv (by dsimp only [id]; field_simp [hw0.ne'])
    · have hm1 : 1 ≤ m := by omega
      have hwm : expTower (m - 1) < w := lt_of_le_of_lt (expTower_mono (by omega : m - 1 ≤ m)) (by simpa using hw)
      have hih := ih hm1 hwm
      have hlm_gt1 : 1 < log^[m] w := by
        have hexp : expTower m < w := by simpa using hw
        have hiter : ∀ r : ℕ, ∀ x : ℝ, expTower r < x → 1 < log^[r] x := fun r => by
          induction r with
          | zero => intro x hx; simpa [expTower_zero] using hx
          | succ r ihr =>
            intro x hx; rw [expTower_succ] at hx
            rw [log_iter_succ]
            exact ihr (log x) ((Real.lt_log_iff_exp_lt (lt_of_lt_of_le (Real.exp_pos _) hx.le)).mpr hx)
        exact hiter m w hexp
      have hpos_j : ∀ j : ℕ, 1 ≤ j → j ≤ m → 0 < log^[j] w := fun j hj1 hjm => by
        have hiter : ∀ r : ℕ, ∀ x : ℝ, expTower r ≤ x → 1 ≤ log^[r] x := fun r => by
          induction r with
          | zero => intro x hx; simpa [expTower_zero] using hx
          | succ r ihr =>
            intro x hx; rw [expTower_succ] at hx
            rw [log_iter_succ]
            exact ihr (log x) ((Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hx)).mpr hx)
        have hle : expTower j ≤ w := (expTower_mono hjm).trans (by simpa using hw.le)
        exact lt_of_lt_of_le zero_lt_one (hiter j w hle)
      have hderiv_iter : ∀ r : ℕ, 1 ≤ r → r ≤ m + 1 →
          HasDerivAt (fun t : ℝ => log^[r] t) (1 / (w * ∏ j ∈ Finset.Icc 1 (r - 1), log^[j] w)) w := by
        intro r hr1 hrm
        induction r with
        | zero => omega
        | succ r ihr =>
          by_cases hr0 : r = 0
          · subst hr0; simp only [
              show Finset.Icc 1 0 = ∅ by decide, Finset.prod_empty, mul_one]
            exact (Real.hasDerivAt_log (lt_of_lt_of_le (expTower_pos _) hw.le).ne').congr_deriv (by ring)
          · have hprev := ihr (by omega) (by omega)
            have hpos_r : 0 < log^[r] w := hpos_j r (by omega) (by omega)
            have hcomp : HasDerivAt (fun t : ℝ => log (log^[r] t))
                ((log^[r] w)⁻¹ * (1 / (w * ∏ j ∈ Finset.Icc 1 (r - 1), log^[j] w))) w :=
              (Real.hasDerivAt_log hpos_r.ne').comp w hprev
            have heq_fn : (fun t : ℝ => log^[r + 1] t) = fun t : ℝ => log (log^[r] t) :=
              funext fun t => log_iter_succ' r t
            rw [heq_fn]
            refine hcomp.congr_deriv ?_
            rw [show r + 1 - 1 = r by omega,
                show Finset.Icc 1 r = insert r (Finset.Icc 1 (r - 1)) by ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
                Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
            have h1 : w ≠ 0 := (lt_of_lt_of_le (expTower_pos _) hw.le).ne'
            have h2 : log^[r] w ≠ 0 := hpos_r.ne'
            have h3 : (∏ j ∈ Finset.Icc 1 (r - 1), log^[j] w) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr fun j hj => (hpos_j j (Finset.mem_Icc.mp hj).1 (by have := (Finset.mem_Icc.mp hj).2; omega)).ne'
            field_simp
      have hd_last := hderiv_iter (m + 1) (by omega) le_rfl
      rw [show m + 1 - 1 = m by omega] at hd_last
      have hsplit_prod : (fun t : ℝ => t * ∏ j ∈ Finset.Icc 1 (m + 1), log^[j] t) =
          fun t : ℝ => (t * ∏ j ∈ Finset.Icc 1 m, log^[j] t) * log^[m + 1] t := by
        ext t; rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.prod_insert (by simp)]; ring
      rw [hsplit_prod]
      refine (hih.mul hd_last).congr_deriv ?_
      have h1 : w ≠ 0 := (lt_of_lt_of_le (expTower_pos _) hw.le).ne'
      have h2 : (∏ j ∈ Finset.Icc 1 m, log^[j] w) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j hj => (hpos_j j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).ne'
      have hprod_add : (∏ j ∈ Finset.Icc 1 (m + 1), log^[j] w) = (∏ j ∈ Finset.Icc 1 m, log^[j] w) * log^[m + 1] w := by
        rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.prod_insert (by simp)]; ring
      have hsum_add : ∑ i ∈ Finset.Icc 2 (m + 2), ∏ j ∈ Finset.Icc i (m + 1), log^[j] w =
          (∑ i ∈ Finset.Icc 2 (m + 1), ∏ j ∈ Finset.Icc i m, log^[j] w) * log^[m + 1] w + 1 := by
        rw [show Finset.Icc 2 (m + 2) = insert (m + 2) (Finset.Icc 2 (m + 1)) by ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp), show Finset.Icc (m + 2) (m + 1) = ∅ by simp, Finset.prod_empty, add_comm, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_Icc.mp hi
        rw [show Finset.Icc i (m + 1) = insert (m + 1) (Finset.Icc i m) by ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.prod_insert (by simp)]; ring
      rw [hprod_add, hsum_add]; field_simp; ring

private lemma continuousOn_finset_prod_aux {α : Type*} [TopologicalSpace α] {s : Set α}
    {ι : Type*} (I : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ I, ContinuousOn (f i) s) :
    ContinuousOn (fun x => ∏ i ∈ I, f i x) s := by
  induction I using Finset.cons_induction with
  | empty => simp [continuousOn_const]
  | cons a I ha ih =>
    simp_rw [Finset.prod_cons]
    exact (hf a (Finset.mem_cons_self _ _)).mul (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

private lemma continuousOn_finset_sum_aux {α : Type*} [TopologicalSpace α] {s : Set α}
    {ι : Type*} (I : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ I, ContinuousOn (f i) s) :
    ContinuousOn (fun x => ∑ i ∈ I, f i x) s := by
  induction I using Finset.cons_induction with
  | empty => simp [continuousOn_const]
  | cons a I ha ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self _ _)).add (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

private lemma log_iter_ge_one_of_expTower_le {r : ℕ} {x : ℝ} (h : expTower r ≤ x) : 1 ≤ log^[r] x := by
  induction r generalizing x with
  | zero => simpa [expTower_zero] using h
  | succ r ih =>
    rw [expTower_succ] at h; rw [log_iter_succ]
    exact ih ((Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) h)).mpr h)

private lemma log_iter_ge_expTower_of_expTower_le {r k : ℕ} (hrk : r ≤ k) {x : ℝ} (h : expTower k ≤ x) :
    expTower (k - r) ≤ log^[r] x := by
  induction r generalizing k x with
  | zero => simpa using h
  | succ r ih =>
    cases k with
    | zero => omega
    | succ k' =>
      rw [expTower_succ] at h
      have h1 : expTower k' ≤ log x := (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) h)).mpr h
      rw [log_iter_succ]
      simpa [Nat.succ_sub_succ] using ih (by omega) h1

private lemma finset_prod_le_prod_aux {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    exact mul_le_mul (hfg a (Finset.mem_cons_self _ _))
      (ih (fun i hi => hf i (Finset.mem_cons_of_mem hi)) (fun i hi => hfg i (Finset.mem_cons_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_cons_of_mem hi))
      ((hf a (Finset.mem_cons_self _ _)).trans (hfg a (Finset.mem_cons_self _ _)))

/-- **BGMS25 Lemma 8C** (`c = 1/2`): induction step from `k - 1` to `k` for `k ≥ 3`. -/
theorem lemma_8C {k : ℕ} (hk : 3 ≤ k) {a : ℝ} (ha : 1 ≤ a)
    (hprev : ∀ z : ℝ, expTower (k - 1) ≤ z →
      (∏ j ∈ Finset.Icc 1 (k - 1), log^[j] z) - a * (∏ j ∈ Finset.Icc 1 (k - 2), log^[j] z) ≤ TSeq (k - 1) z)
    {z : ℝ} (hz : expTower k ≤ z) :
    (∏ j ∈ Finset.Icc 1 k, log^[j] z) -
      (a + 1 / expTower (k - 2) + ((k - 2 : ℕ) : ℝ) / (expTower (k - 2) * expTower (k - 3))) *
        (∏ j ∈ Finset.Icc 1 (k - 1), log^[j] z) ≤ TSeq k z := by
  -- Extend hprev to all w ≥ expTower (k - 2)
  have hprev_all : ∀ w : ℝ, expTower (k - 2) ≤ w →
      (∏ j ∈ Finset.Icc 1 (k - 1), log^[j] w) - a * (∏ j ∈ Finset.Icc 1 (k - 2), log^[j] w) ≤ TSeq (k - 1) w := by
    intro w hw
    by_cases h1 : expTower (k - 1) ≤ w
    · exact hprev w h1
    push Not at h1
    have hlast_le1 : log^[k - 1] w ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hall1 : ∀ i ≤ k - 1, 1 ≤ log^[i] w := fun i hi => by
        by_cases heq : i = k - 1
        · rw [heq]; exact hgt.le
        · exact log_iter_ge_one_of_expTower_le ((expTower_mono (by omega : i ≤ k - 2)).trans hw)
      have := expTower_le_iff_le_log_iter.mpr hall1
      linarith
    have hprod_nn : 0 ≤ ∏ j ∈ Finset.Icc 1 (k - 2), log^[j] w :=
      Finset.prod_nonneg fun j hj => by
        have hj' := Finset.mem_Icc.mp hj
        exact le_trans zero_le_one (log_iter_ge_one_of_expTower_le ((expTower_mono (by omega : j ≤ k - 2)).trans hw))
    have hfac : (∏ j ∈ Finset.Icc 1 (k - 1), log^[j] w) = (∏ j ∈ Finset.Icc 1 (k - 2), log^[j] w) * log^[k - 1] w := by
      rw [show Finset.Icc 1 (k - 1) = insert (k - 1) (Finset.Icc 1 (k - 2)) by ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]; ring
    rw [hfac]
    have hneg : (∏ j ∈ Finset.Icc 1 (k - 2), log^[j] w) * log^[k - 1] w - a * (∏ j ∈ Finset.Icc 1 (k - 2), log^[j] w) ≤ 0 := by nlinarith
    exact hneg.trans (TSeq_nonneg (k - 1) w)
  have hhk : hSeq k < z := lt_of_lt_of_le (by linarith [hSeq_add_one_le_expTower (by omega : 2 ≤ k)]) hz
  set w := log (z - 1 / 2)
  have hz_ge1 : (15 : ℝ) ≤ z := by
    have h3 := expTower_mono (by omega : 2 ≤ k)
    have h2 : (15.15 : ℝ) ≤ expTower 2 := by simpa [expTower_succ, expTower_zero] using exp_exp_one_ge_1515
    linarith
  have hw_ge_h : hSeq (k - 1) ≤ w := by
    have : exp (hSeq (k - 1)) ≤ z - 1 / 2 := by
      have h1 : hSeq k ≤ z := hhk.le
      rw [show k = (k - 1) + 1 by omega, hSeq_succ (by omega)] at h1; linarith
    exact (Real.le_log_iff_exp_le (by linarith)).mpr this
  have he_le_h : expTower (k - 2) ≤ hSeq (k - 1) := by
    have := hSeq_ge_expTower (k := k - 1) (by omega)
    simpa [show k - 1 - 1 = k - 2 by omega] using this
  have he_le_w : expTower (k - 2) ≤ w := he_le_h.trans hw_ge_h
  have hw_le_logz : w ≤ log z := Real.log_le_log (by linarith) (by linarith)
  have hTk_eq : TSeq k z = ∫ t in hSeq (k - 1)..w, TSeq (k - 1) t := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ k)
    change (if hSeq (m + 2) < z then ∫ t in hSeq (m + 1)..log (z - 1 / 2), TSeq (m + 1) t else 0) = _
    exact ite_eq_left hhk
  have hTk_ext : TSeq k z = ∫ t in expTower (k - 2)..w, TSeq (k - 1) t := by
    rw [hTk_eq]
    have hzero : ∫ t in expTower (k - 2)..hSeq (k - 1), TSeq (k - 1) t = 0 := by
      calc ∫ t in expTower (k - 2)..hSeq (k - 1), TSeq (k - 1) t
          = ∫ _t in expTower (k - 2)..hSeq (k - 1), (0 : ℝ) :=
            intervalIntegral.integral_congr fun t ht => by rw [Set.uIcc_of_le he_le_h] at ht; exact TSeq_eq_zero_of_le ht.2
        _ = 0 := by simp
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      ((TSeq_continuous (k := k - 1) (by omega)).intervalIntegrable (μ := volume) (expTower (k - 2)) (hSeq (k - 1)))
      ((TSeq_continuous (k := k - 1) (by omega)).intervalIntegrable (μ := volume) (hSeq (k - 1)) w)
    linarith
  have hcont_log_iter : ∀ r : ℕ, r ≤ k - 1 →
      ContinuousOn (fun t : ℝ => log^[r] t) (Set.Icc (expTower (k - 2)) (log z)) := fun r => by
    induction r with
    | zero => intro _; simpa [Function.iterate_zero] using continuousOn_id' (Set.Icc (expTower (k - 2)) (log z))
    | succ r ihr =>
      intro hr
      have hpos_r : ∀ t ∈ Set.Icc (expTower (k - 2)) (log z), log^[r] t ≠ 0 := fun t ht => by
        linarith [log_iter_ge_one_of_expTower_le ((expTower_mono (by omega : r ≤ k - 2)).trans ht.1)]
      have heq : (fun t : ℝ => log^[r + 1] t) = fun t : ℝ => log (log^[r] t) := funext fun t => log_iter_succ' r t
      rw [heq]; exact ContinuousOn.log (ihr (by omega)) hpos_r
  have hcont_p1 : ContinuousOn (fun t : ℝ => ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] t) (Set.Icc (expTower (k - 2)) (log z)) :=
    continuousOn_finset_prod_aux _ _ fun j hj => hcont_log_iter j (Finset.mem_Icc.mp hj).2
  have hcont_p2 : ContinuousOn (fun t : ℝ => ∏ j ∈ Finset.Icc 1 (k - 2), log^[j] t) (Set.Icc (expTower (k - 2)) (log z)) :=
    continuousOn_finset_prod_aux _ _ fun j hj => hcont_log_iter j (by have := (Finset.mem_Icc.mp hj).2; omega)
  have hcont_sum : ContinuousOn (fun t : ℝ => ∑ i ∈ Finset.Icc 2 k, ∏ j ∈ Finset.Icc i (k - 1), log^[j] t)
      (Set.Icc (expTower (k - 2)) (log z)) :=
    continuousOn_finset_sum_aux _ _ fun i _ =>
      continuousOn_finset_prod_aux _ _ fun j hj => hcont_log_iter j (Finset.mem_Icc.mp hj).2
  set A := ∫ t in expTower (k - 2)..w, ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] t
  set B := ∫ t in expTower (k - 2)..w, ∏ j ∈ Finset.Icc 1 (k - 2), log^[j] t
  have hTk_AB : A - a * B ≤ TSeq k z := by
    rw [hTk_ext]
    have hsub := intervalIntegral.integral_sub (μ := volume)
      ((hcont_p1.mono (Set.Icc_subset_Icc_right hw_le_logz)).intervalIntegrable_of_Icc (μ := volume) he_le_w)
      (((hcont_p2.mono (Set.Icc_subset_Icc_right hw_le_logz)).intervalIntegrable_of_Icc (μ := volume) he_le_w).const_mul a)
    rw [intervalIntegral.integral_const_mul] at hsub
    have : A - a * B = ∫ t in expTower (k - 2)..w, ((∏ j ∈ Finset.Icc 1 (k - 1), log^[j] t) - a * ∏ j ∈ Finset.Icc 1 (k - 2), log^[j] t) :=
      hsub.symm
    rw [this]
    exact intervalIntegral.integral_mono_on he_le_w
      (by
        have heq_p := (hcont_p1.mono (Set.Icc_subset_Icc_right hw_le_logz)).sub ((continuousOn_const (c := a)).mul (hcont_p2.mono (Set.Icc_subset_Icc_right hw_le_logz)))
        exact heq_p.intervalIntegrable_of_Icc he_le_w)
      ((TSeq_continuous (k := k - 1) (by omega)).intervalIntegrable (μ := volume) _ _)
      fun t ht => hprev_all t ht.1
  -- Rewrite A = A1 - A2
  set A1 := ∫ t in expTower (k - 2)..log z, ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] t
  set A2 := ∫ t in w..log z, ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] t
  have hA_eq : A = A1 - A2 := by
    have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hcont_p1.mono (Set.Icc_subset_Icc_right hw_le_logz)).intervalIntegrable_of_Icc (μ := volume) he_le_w)
      ((hcont_p1.mono (Set.Icc_subset_Icc_left he_le_w)).intervalIntegrable_of_Icc (μ := volume) hw_le_logz)
    linarith
  -- Shift helper: ∏ j ∈ Icc r (k-1), log^[j] (log z) = ∏ j ∈ Icc (r+1) k, log^[j] z
  have hprod_shift : ∀ (r : ℕ), ∏ j ∈ Finset.Icc r (k - 1), log^[j] (log z) = ∏ j ∈ Finset.Icc (r + 1) k, log^[j] z := fun r => by
    refine Finset.prod_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j₁ _ j₂ _ h; omega
    · intro i hi; simp only [Finset.mem_Icc] at hi
      exact ⟨i - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j _; rw [log_iter_succ]
  -- Bound A2 ≤ (∏ j ∈ Icc 3 k, log^[j] z)
  have hA2_le : A2 ≤ ∏ j ∈ Finset.Icc 3 k, log^[j] z := by
    have hmono_int : A2 ≤ (log z - w) * ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] (log z) := by
      calc A2 ≤ ∫ _t in w..log z, ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] (log z) :=
            intervalIntegral.integral_mono_on hw_le_logz
              ((hcont_p1.mono (Set.Icc_subset_Icc_left he_le_w)).intervalIntegrable_of_Icc hw_le_logz)
              intervalIntegrable_const fun t ht =>
                finset_prod_le_prod_aux _
                  (fun j hj => by
                    by_cases hjm : j = k - 1
                    · rw [hjm, show k - 1 = (k - 2) + 1 by omega, log_iter_succ']
                      exact Real.log_nonneg (log_iter_ge_one_of_expTower_le (r := k - 2) (he_le_w.trans ht.1))
                    · exact le_trans zero_le_one (log_iter_ge_one_of_expTower_le ((expTower_mono (by have := (Finset.mem_Icc.mp hj).2; omega : j ≤ k - 2)).trans (he_le_w.trans ht.1))))
                  (fun j hj => log_iter_mono_of_ge ht.2 fun r hr =>
                    lt_of_lt_of_le zero_lt_one (log_iter_ge_one_of_expTower_le ((expTower_mono (by have := (Finset.mem_Icc.mp hj).2; omega : r ≤ k - 2)).trans (he_le_w.trans ht.1))))
        _ = (log z - w) * ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] (log z) := by simp
    rw [hprod_shift 1] at hmono_int
    have hdiff_le : log z - w ≤ 1 / (log^[2] z) := by
      have h1 : log z - w ≤ 1 / (2 * z - 1) := by
        dsimp [w]; rw [← Real.log_div (by linarith) (by linarith)]
        have h2 := Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith) : 0 < z / (z - 1 / 2))
        have h3 : z / (z - 1 / 2) - 1 = 1 / (2 * z - 1) := by
          rw [div_sub_one (by linarith : z - 1 / 2 ≠ 0),
              div_eq_div_iff (by linarith : z - 1 / 2 ≠ 0) (by linarith : 2 * z - 1 ≠ 0)]
          ring
        linarith
      have h2 : log^[2] z ≤ 2 * z - 1 := by
        have hll : log (log z) ≤ log z := by linarith [Real.log_le_sub_one_of_pos (x := log z) (Real.log_pos (by linarith))]
        have hl : log z ≤ z - 1 := Real.log_le_sub_one_of_pos (by linarith)
        rw [show log^[2] z = log (log z) by rfl]; linarith
      exact h1.trans (one_div_le_one_div_of_le (lt_of_lt_of_le zero_lt_one (log_iter_ge_one_of_expTower_le ((expTower_mono (by omega : 2 ≤ k)).trans hz))) h2)
    have hprod2_split : ∏ j ∈ Finset.Icc 2 k, log^[j] z = log^[2] z * ∏ j ∈ Finset.Icc 3 k, log^[j] z := by
      rw [show Finset.Icc 2 k = insert 2 (Finset.Icc 3 k) by ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.prod_insert (by simp)]
    have hlog2_pos : 0 < log^[2] z := lt_of_lt_of_le zero_lt_one (log_iter_ge_one_of_expTower_le ((expTower_mono (by omega : 2 ≤ k)).trans hz))
    have hprod3_nn : 0 ≤ ∏ j ∈ Finset.Icc 3 k, log^[j] z := Finset.prod_nonneg fun j hj =>
      le_trans zero_le_one (log_iter_ge_one_of_expTower_le ((expTower_mono (Finset.mem_Icc.mp hj).2).trans hz))
    calc A2 ≤ (log z - w) * ∏ j ∈ Finset.Icc 2 k, log^[j] z := hmono_int
      _ ≤ (1 / log^[2] z) * (log^[2] z * ∏ j ∈ Finset.Icc 3 k, log^[j] z) := by
          rw [hprod2_split]; exact mul_le_mul_of_nonneg_right hdiff_le (mul_nonneg hlog2_pos.le hprod3_nn)
      _ = ∏ j ∈ Finset.Icc 3 k, log^[j] z := by field_simp
  -- Bound A1 via integration by parts (using prod_log_iter_deriv)
  have hA1_ge : (∏ j ∈ Finset.Icc 1 k, log^[j] z) -
      log z * (∑ i ∈ Finset.Icc 2 k, ∏ j ∈ Finset.Icc (i + 1) k, log^[j] z) +
      expTower (k - 2) * (∑ i ∈ Finset.Icc 2 k, ∏ j ∈ Finset.Icc (i + 1) k, log^[j] z) ≤ A1 := by
    have hftc : (log z * ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] (log z)) -
        (expTower (k - 2) * ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] (expTower (k - 2))) =
        A1 + ∫ t in expTower (k - 2)..log z, ∑ i ∈ Finset.Icc 2 k, ∏ j ∈ Finset.Icc i (k - 1), log^[j] t := by
      have hderiv_I : ∀ t ∈ Set.Ioo (expTower (k - 2)) (log z),
          HasDerivAt (fun s : ℝ => s * ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] s)
            ((∏ j ∈ Finset.Icc 1 (k - 1), log^[j] t) +
              ∑ i ∈ Finset.Icc 2 k, ∏ j ∈ Finset.Icc i (k - 1), log^[j] t) t := by
        intro t ht
        simpa [show (k - 1) - 1 = k - 2 by omega, show (k - 1) + 1 = k by omega] using
          prod_log_iter_deriv (m := k - 1) (by omega) ht.1
      have hcont_F : ContinuousOn (fun s : ℝ => s * ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] s)
          (Set.Icc (expTower (k - 2)) (log z)) := continuousOn_id.mul hcont_p1
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (he_le_w.trans hw_le_logz)
        hcont_F hderiv_I ((hcont_p1.add hcont_sum).intervalIntegrable_of_Icc (he_le_w.trans hw_le_logz))
      rw [intervalIntegral.integral_add (hcont_p1.intervalIntegrable_of_Icc (he_le_w.trans hw_le_logz))
            (hcont_sum.intervalIntegrable_of_Icc (he_le_w.trans hw_le_logz))] at h1
      exact h1.symm
    have hlow0 : ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] (expTower (k - 2)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) (by
        rw [show k - 1 = (k - 2) + 1 by omega, log_iter_succ', log_iter_expTower_self, Real.log_one])
    have htop : log z * ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] (log z) = ∏ j ∈ Finset.Icc 1 k, log^[j] z := by
      rw [hprod_shift 1, show Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) by ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.prod_insert (by simp), Function.iterate_one]
    have hsum_le : ∫ t in expTower (k - 2)..log z, ∑ i ∈ Finset.Icc 2 k, ∏ j ∈ Finset.Icc i (k - 1), log^[j] t ≤
        (log z - expTower (k - 2)) * ∑ i ∈ Finset.Icc 2 k, ∏ j ∈ Finset.Icc (i + 1) k, log^[j] z := by
      have hconst_eq : ∑ i ∈ Finset.Icc 2 k, ∏ j ∈ Finset.Icc i (k - 1), log^[j] (log z) =
          ∑ i ∈ Finset.Icc 2 k, ∏ j ∈ Finset.Icc (i + 1) k, log^[j] z :=
        Finset.sum_congr rfl fun i _ => hprod_shift i
      rw [← hconst_eq]
      calc ∫ t in expTower (k - 2)..log z, ∑ i ∈ Finset.Icc 2 k, ∏ j ∈ Finset.Icc i (k - 1), log^[j] t
          ≤ ∫ _t in expTower (k - 2)..log z, ∑ i ∈ Finset.Icc 2 k, ∏ j ∈ Finset.Icc i (k - 1), log^[j] (log z) := by
            refine intervalIntegral.integral_mono_on (he_le_w.trans hw_le_logz)
              (hcont_sum.intervalIntegrable_of_Icc (he_le_w.trans hw_le_logz)) intervalIntegrable_const fun t ht =>
                Finset.sum_le_sum fun i _ => finset_prod_le_prod_aux _
                  (fun j hj => by
                    by_cases hjm : j = k - 1
                    · subst hjm; rw [show k - 1 = (k - 2) + 1 by omega, log_iter_succ']
                      exact Real.log_nonneg (log_iter_ge_one_of_expTower_le ht.1)
                    · exact le_trans zero_le_one (log_iter_ge_one_of_expTower_le ((expTower_mono (by have := (Finset.mem_Icc.mp hj).2; omega : j ≤ k - 2)).trans ht.1)))
                  (fun j hj => log_iter_mono_of_ge ht.2 fun r hr =>
                    lt_of_lt_of_le zero_lt_one (log_iter_ge_one_of_expTower_le ((expTower_mono (by have := (Finset.mem_Icc.mp hj).2; omega : r ≤ k - 2)).trans ht.1)))
        _ = (log z - expTower (k - 2)) * ∑ i ∈ Finset.Icc 2 k, ∏ j ∈ Finset.Icc i (k - 1), log^[j] (log z) := by simp
    rw [hlow0, mul_zero, sub_zero, htop] at hftc
    linarith
  -- Bound B ≤ ∏ j ∈ Icc 1 (k - 1), log^[j] z
  have hB_le1 : B ≤ ∫ t in expTower (k - 2)..log z, ∏ j ∈ Finset.Icc 1 (k - 2), log^[j] t := by
    have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hcont_p2.mono (Set.Icc_subset_Icc_right hw_le_logz)).intervalIntegrable_of_Icc (μ := volume) he_le_w)
      ((hcont_p2.mono (Set.Icc_subset_Icc_left he_le_w)).intervalIntegrable_of_Icc (μ := volume) hw_le_logz)
    have hnn : 0 ≤ ∫ t in w..log z, ∏ j ∈ Finset.Icc 1 (k - 2), log^[j] t :=
      intervalIntegral.integral_nonneg hw_le_logz fun t ht => Finset.prod_nonneg fun j hj =>
        le_trans zero_le_one (log_iter_ge_one_of_expTower_le ((expTower_mono (by have := (Finset.mem_Icc.mp hj).2; omega : j ≤ k - 2)).trans (he_le_w.trans ht.1)))
    exact (le_add_of_nonneg_right hnn).trans_eq hsp
  have hB_le : B ≤ ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] z := by
    calc B ≤ ∫ t in expTower (k - 2)..log z, ∏ j ∈ Finset.Icc 1 (k - 2), log^[j] t := hB_le1
      _ ≤ ∫ _t in expTower (k - 2)..log z, ∏ j ∈ Finset.Icc 1 (k - 2), log^[j] (log z) :=
          intervalIntegral.integral_mono_on (he_le_w.trans hw_le_logz)
            (hcont_p2.intervalIntegrable_of_Icc (he_le_w.trans hw_le_logz)) intervalIntegrable_const fun t ht =>
              finset_prod_le_prod_aux _
                (fun j hj => le_trans zero_le_one (log_iter_ge_one_of_expTower_le ((expTower_mono (by have := (Finset.mem_Icc.mp hj).2; omega : j ≤ k - 2)).trans ht.1)))
                (fun j hj => log_iter_mono_of_ge ht.2 fun r hr =>
                    lt_of_lt_of_le zero_lt_one (log_iter_ge_one_of_expTower_le ((expTower_mono (by have := (Finset.mem_Icc.mp hj).2; omega : r ≤ k - 2)).trans ht.1)))
      _ = (log z - expTower (k - 2)) * ∏ j ∈ Finset.Icc 1 (k - 2), log^[j] (log z) := by simp
      _ ≤ log z * ∏ j ∈ Finset.Icc 1 (k - 2), log^[j] (log z) :=
          mul_le_mul_of_nonneg_right (by linarith [expTower_pos (k - 2)]) (Finset.prod_nonneg fun j hj =>
            le_trans zero_le_one (log_iter_ge_one_of_expTower_le ((expTower_mono (by have := (Finset.mem_Icc.mp hj).2; omega : j ≤ k - 2)).trans (he_le_w.trans hw_le_logz))))
      _ = ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] z := by
          have : ∏ j ∈ Finset.Icc 1 (k - 2), log^[j] (log z) = ∏ j ∈ Finset.Icc 2 (k - 1), log^[j] z := by
            refine Finset.prod_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
            · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
            · intro j₁ _ j₂ _ h; omega
            · intro i hi; simp only [Finset.mem_Icc] at hi; exact ⟨i - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro j _; rw [log_iter_succ]
          rw [this, show Finset.Icc 1 (k - 1) = insert 1 (Finset.Icc 2 (k - 1)) by ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
              Finset.prod_insert (by simp), Function.iterate_one]
  -- Cancel A2 against e_{k-2} * sum ≥ ∏_{j=3}^k log^[j] z
  have he_sum : ∏ j ∈ Finset.Icc 3 k, log^[j] z ≤
      expTower (k - 2) * ∑ i ∈ Finset.Icc 2 k, ∏ j ∈ Finset.Icc (i + 1) k, log^[j] z := by
    have hmem2 : 2 ∈ Finset.Icc 2 k := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have h1 := Finset.single_le_sum (f := fun i => ∏ j ∈ Finset.Icc (i + 1) k, log^[j] z)
      (fun i _ => Finset.prod_nonneg fun j hj => le_trans zero_le_one (log_iter_ge_one_of_expTower_le ((expTower_mono (Finset.mem_Icc.mp hj).2).trans hz))) hmem2
    calc ∏ j ∈ Finset.Icc 3 k, log^[j] z = 1 * ∏ j ∈ Finset.Icc 3 k, log^[j] z := (one_mul _).symm
      _ ≤ expTower (k - 2) * ∑ i ∈ Finset.Icc 2 k, ∏ j ∈ Finset.Icc (i + 1) k, log^[j] z :=
          mul_le_mul (expTower_ge_one _) h1
            (Finset.prod_nonneg fun j hj => le_trans zero_le_one (log_iter_ge_one_of_expTower_le ((expTower_mono (Finset.mem_Icc.mp hj).2).trans hz)))
            (expTower_pos _).le
  -- Bound log z * ∑_{i=2}^k ∏_{j=i+1}^k log^[j] z ≤ (1/e_{k-2} + (k-2)/(e_{k-2}*e_{k-3})) * ∏_{j=1}^{k-1} log^[j] z
  have hratio_sum : log z * (∑ i ∈ Finset.Icc 2 k, ∏ j ∈ Finset.Icc (i + 1) k, log^[j] z) ≤
      (1 / expTower (k - 2) + ((k - 2 : ℕ) : ℝ) / (expTower (k - 2) * expTower (k - 3))) *
        ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] z := by
    have hterm : ∀ i ∈ Finset.Icc 2 k,
        log z * ∏ j ∈ Finset.Icc (i + 1) k, log^[j] z ≤
        (if i = 2 then 1 / expTower (k - 2) else 1 / (expTower (k - 2) * expTower (k - 3))) *
          ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] z := by
      intro i hi
      have hi' := Finset.mem_Icc.mp hi
      have hpos_j : ∀ j : ℕ, 1 ≤ j → j ≤ k → 0 < log^[j] z := fun j _ hjk =>
        lt_of_lt_of_le zero_lt_one (log_iter_ge_one_of_expTower_le ((expTower_mono hjk).trans hz))
      have hsplit_lhs : log z * ∏ j ∈ Finset.Icc (i + 1) k, log^[j] z =
          (∏ j ∈ Finset.Icc 1 (k - 1), log^[j] z) * (log^[k] z / ∏ j ∈ Finset.Icc 2 i, log^[j] z) := by
        have hd_ne : (∏ j ∈ Finset.Icc 2 i, log^[j] z) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j hj => (hpos_j j (by have := (Finset.mem_Icc.mp hj).1; omega) (by have := (Finset.mem_Icc.mp hj).2; omega)).ne'
        by_cases hik : i = k
        · rw [hik]
          have hI1 : Finset.Icc 1 (k - 1) = insert 1 (Finset.Icc 2 (k - 1)) := by ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hI2 : Finset.Icc 2 k = insert k (Finset.Icc 2 (k - 1)) := by ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have he : Finset.Icc (k + 1) k = ∅ := Finset.Icc_eq_empty (by omega)
          rw [he, Finset.prod_empty, mul_one, hI1, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), Function.iterate_one,
              hI2, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
          have hk_ne : log^[k] z ≠ 0 := (hpos_j k (by omega) le_rfl).ne'
          have hmid_ne : (∏ j ∈ Finset.Icc 2 (k - 1), log^[j] z) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun j hj => (hpos_j j (by have := (Finset.mem_Icc.mp hj).1; omega) (by have := (Finset.mem_Icc.mp hj).2; omega)).ne'
          field_simp
        · have hi_le : i ≤ k - 1 := by omega
          have h1 : ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] z =
              log z * (∏ j ∈ Finset.Icc 2 i, log^[j] z) * (∏ j ∈ Finset.Icc (i + 1) (k - 1), log^[j] z) := by
            have hI1 : Finset.Icc 1 (k - 1) = insert 1 (Finset.Icc 2 (k - 1)) := by ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hI2 : Finset.Icc 2 (k - 1) = Finset.Icc 2 i ∪ Finset.Icc (i + 1) (k - 1) := by ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
            rw [hI1, Finset.prod_insert (by simp), Function.iterate_one, hI2,
                Finset.prod_union (Finset.disjoint_left.mpr fun j h1 h2 => by simp only [Finset.mem_Icc] at h1 h2; omega)]; ring
          have h2 : ∏ j ∈ Finset.Icc (i + 1) k, log^[j] z = (∏ j ∈ Finset.Icc (i + 1) (k - 1), log^[j] z) * log^[k] z := by
            rw [show Finset.Icc (i + 1) k = insert k (Finset.Icc (i + 1) (k - 1)) by ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
                Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]; ring
          rw [h1, h2]; field_simp
      rw [hsplit_lhs, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun j hj => (hpos_j j (Finset.mem_Icc.mp hj).1 (by have := (Finset.mem_Icc.mp hj).2; omega)).le)
      -- Bound log^[k] z / ∏_{j=2}^i log^[j] z
      have hratio_dec : ∀ r : ℕ, r < k → log^[r + 1] z / log^[r] z ≤ expTower (k - r - 1) / expTower (k - r) := by
        intro r hrk
        have hlr_ge : expTower (k - r) ≤ log^[r] z := log_iter_ge_expTower_of_expTower_le hrk.le hz
        have hlr_pos : 0 < log^[r] z := lt_of_lt_of_le (expTower_pos _) hlr_ge
        have he_ge_e : exp 1 ≤ expTower (k - r) := by
          simpa [expTower_succ, expTower_zero] using expTower_mono (by omega : 1 ≤ k - r)
        have h1 := Real.log_le_sub_one_of_pos (div_pos hlr_pos (expTower_pos (k - r)))
        rw [Real.log_div hlr_pos.ne' (expTower_pos _).ne'] at h1
        have hlog_e : log (expTower (k - r)) = expTower (k - r - 1) := by
          have heq : expTower (k - r) = exp (expTower (k - r - 1)) := by
            conv_lhs => rw [show k - r = (k - r - 1) + 1 by omega, expTower_succ]
          rw [heq, Real.log_exp]
        rw [hlog_e] at h1
        rw [log_iter_succ' r z, div_le_div_iff₀ hlr_pos (expTower_pos _)]
        have hle_e : expTower (k - r - 1) ≤ expTower (k - r) := expTower_mono (by omega)
        have hpos_e : 0 < expTower (k - r) := expTower_pos _
        -- Need: log (log^[r] z) * e ≤ e' * log^[r] z, wait: e' ≥ 1 so (e'/e)*t - log t ≥ 0 iff e'/e ≥ 1/e (true since e' ≥ 1!)
        have he'_ge1 : 1 ≤ expTower (k - r - 1) := expTower_ge_one _
        have hq_ge1 : 1 ≤ log^[r] z / expTower (k - r) := (one_le_div hpos_e).mpr hlr_ge
        have hmul_c : log^[r] z / expTower (k - r) * expTower (k - r) = log^[r] z := div_mul_cancel₀ _ hpos_e.ne'
        nlinarith
      have htelescope : ∀ i : ℕ, 2 ≤ i → i ≤ k → log^[k] z / log^[i] z ≤ 1 / expTower (k - i) := by
        intro i hi2 hik
        have hstep : ∀ d : ℕ, i + d ≤ k → log^[i + d] z / log^[i] z ≤ expTower (k - (i + d)) / expTower (k - i) := fun d => by
          induction d with
          | zero => intro _; simp [div_self (hpos_j i (by omega) hik).ne', div_self (expTower_pos _).ne']
          | succ d ihd =>
            intro hid
            have h1 := ihd (by omega)
            have h2 := hratio_dec (i + d) (by omega)
            have hpos1 : 0 < log^[i + d] z := hpos_j (i + d) (by omega) (by omega)
            calc log^[i + (d + 1)] z / log^[i] z
                = (log^[i + d + 1] z / log^[i + d] z) * (log^[i + d] z / log^[i] z) := by
                  rw [show i + (d + 1) = i + d + 1 by omega]; field_simp
              _ ≤ (expTower (k - (i + d) - 1) / expTower (k - (i + d))) * (expTower (k - (i + d)) / expTower (k - i)) :=
                  mul_le_mul h2 h1 (div_nonneg hpos1.le (hpos_j i (by omega) hik).le) (div_nonneg (expTower_pos _).le (expTower_pos _).le)
              _ = expTower (k - (i + (d + 1))) / expTower (k - i) := by
                  rw [show k - (i + d) - 1 = k - (i + (d + 1)) by omega]
                  field_simp [(expTower_pos (k - (i + d))).ne', (expTower_pos (k - i)).ne']
        have := hstep (k - i) (by omega)
        simpa [show i + (k - i) = k by omega, expTower_zero] using this
      by_cases hi2 : i = 2
      · subst hi2; simp only [Finset.Icc_self, Finset.prod_singleton]
        exact htelescope 2 le_rfl (by omega)
      · rw [ite_eq_right hi2]
        have hi3 : 3 ≤ i := by omega
        have hsub : ({2, 3} : Finset ℕ) ⊆ Finset.Icc 2 i := fun j hj => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj; simp only [Finset.mem_Icc]; rcases hj with rfl|rfl <;> omega
        have hprod_ge : log^[2] z * log^[3] z ≤ ∏ j ∈ Finset.Icc 2 i, log^[j] z := by
          calc log^[2] z * log^[3] z = ∏ j ∈ ({2, 3} : Finset ℕ), log^[j] z := by simp
            _ ≤ ∏ j ∈ Finset.Icc 2 i, log^[j] z := by
                have hone_prod : ∀ s : Finset ℕ, (∀ j ∈ s, 1 ≤ log^[j] z) → 1 ≤ ∏ j ∈ s, log^[j] z := fun s hs => by
                  induction s using Finset.cons_induction with
                  | empty => simp
                  | cons a s' ha ih =>
                    rw [Finset.prod_cons]
                    exact one_le_mul_of_one_le_of_one_le (hs a (Finset.mem_cons_self _ _)) (ih fun j hj => hs j (Finset.mem_cons_of_mem hj))
                have hdiff_ge : 1 ≤ ∏ j ∈ Finset.Icc 2 i \ ({2, 3} : Finset ℕ), log^[j] z :=
                  hone_prod _ fun j hj =>
                    log_iter_ge_one_of_expTower_le ((expTower_mono (by have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hj).1).2; omega : j ≤ k)).trans hz)
                have hsp := (Finset.prod_sdiff hsub (f := fun j => log^[j] z)).symm
                have h23_nn : 0 ≤ ∏ j ∈ ({2, 3} : Finset ℕ), log^[j] z := Finset.prod_nonneg fun j hj =>
                  le_trans zero_le_one (log_iter_ge_one_of_expTower_le ((expTower_mono (by simp only [Finset.mem_insert, Finset.mem_singleton] at hj; rcases hj with rfl|rfl <;> omega : j ≤ k)).trans hz))
                rw [hsp]; nlinarith
        have hfac2 : log^[2] z ≥ expTower (k - 2) := log_iter_ge_expTower_of_expTower_le (by omega) hz
        have hfac3 : log^[k] z / log^[3] z ≤ 1 / expTower (k - 3) := htelescope 3 (by omega) (by omega)
        calc log^[k] z / ∏ j ∈ Finset.Icc 2 i, log^[j] z
            ≤ log^[k] z / (log^[2] z * log^[3] z) :=
              div_le_div_of_nonneg_left (hpos_j k (by omega) le_rfl).le (mul_pos (hpos_j 2 (by omega) (by omega)) (hpos_j 3 (by omega) (by omega))) hprod_ge
          _ = (1 / log^[2] z) * (log^[k] z / log^[3] z) := by ring
          _ ≤ (1 / expTower (k - 2)) * (1 / expTower (k - 3)) :=
              mul_le_mul (one_div_le_one_div_of_le (expTower_pos _) hfac2) hfac3 (div_nonneg (hpos_j k (by omega) le_rfl).le (hpos_j 3 (by omega) (by omega)).le) (one_div_nonneg.mpr (expTower_pos _).le)
          _ = 1 / (expTower (k - 2) * expTower (k - 3)) := by ring
    rw [Finset.mul_sum]
    calc ∑ i ∈ Finset.Icc 2 k, log z * ∏ j ∈ Finset.Icc (i + 1) k, log^[j] z
        ≤ ∑ i ∈ Finset.Icc 2 k, (if i = 2 then 1 / expTower (k - 2) else 1 / (expTower (k - 2) * expTower (k - 3))) * ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] z :=
          Finset.sum_le_sum hterm
      _ = (∑ i ∈ Finset.Icc 2 k, if i = 2 then 1 / expTower (k - 2) else 1 / (expTower (k - 2) * expTower (k - 3))) * ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] z :=
          (Finset.sum_mul _ _ _).symm
      _ = (1 / expTower (k - 2) + ((k - 2 : ℕ) : ℝ) / (expTower (k - 2) * expTower (k - 3))) * ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] z := by
          congr 1
          rw [show Finset.Icc 2 k = insert 2 (Finset.Icc 3 k) by ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
              Finset.sum_insert (by simp), ite_eq_left rfl]
          have hsum_rest : ∑ i ∈ Finset.Icc 3 k, (if i = 2 then 1 / expTower (k - 2) else 1 / (expTower (k - 2) * expTower (k - 3))) =
              ((k - 2 : ℕ) : ℝ) / (expTower (k - 2) * expTower (k - 3)) := by
            have hc : ∀ i ∈ Finset.Icc 3 k, (if i = 2 then 1 / expTower (k - 2) else 1 / (expTower (k - 2) * expTower (k - 3))) =
                1 / (expTower (k - 2) * expTower (k - 3)) := fun i hi => ite_eq_right (by have := (Finset.mem_Icc.mp hi).1; omega)
            rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, show k + 1 - 3 = k - 2 by omega]; ring
          rw [hsum_rest]
  have haB : a * B ≤ a * ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] z :=
    mul_le_mul_of_nonneg_left hB_le (by linarith)
  linarith

private lemma expTower_three_ge : (3 * 10 ^ 6 : ℝ) ≤ expTower 3 := by
  have he2 : (15.15 : ℝ) ≤ expTower 2 := by simpa [expTower_succ, expTower_zero] using exp_exp_one_ge_1515
  have h15 : (3 * 10 ^ 6 : ℝ) ≤ exp 15 := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.718) (by linarith [Real.exp_one_gt_d9] : (2.718 : ℝ) ≤ exp 1) 15
    rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
  exact h15.trans (by rw [expTower_succ]; exact Real.exp_le_exp.mpr (by linarith))

private lemma expTower_ge_double (m : ℕ) : 2 * expTower m ≤ expTower (m + 1) := by
  rw [expTower_succ]
  have h1 : 1 ≤ expTower m := expTower_ge_one m
  have h2 := Real.add_one_le_exp (expTower m - 1)
  have h3 : exp (expTower m) = exp 1 * exp (expTower m - 1) := by rw [← Real.exp_add]; congr 1; ring
  nlinarith [Real.exp_one_gt_d9]

private lemma aSeq_le_15 (k : ℕ) (hk : 2 ≤ k) :
    ∃ a : ℝ, 1 ≤ a ∧ a ≤ 3 / 2 ∧
      ∀ z : ℝ, expTower k ≤ z →
        (∏ j ∈ Finset.Icc 1 k, log^[j] z) - a * (∏ j ∈ Finset.Icc 1 (k - 1), log^[j] z) ≤ TSeq k z := by
  have hmain : ∀ m : ℕ, 3 ≤ m →
      ∃ a : ℝ, 1 ≤ a ∧ a ≤ 1.49 - (1 / (2 ^ (m - 3) : ℝ)) * 0.005 ∧
        ∀ z : ℝ, expTower m ≤ z →
          (∏ j ∈ Finset.Icc 1 m, log^[j] z) - a * (∏ j ∈ Finset.Icc 1 (m - 1), log^[j] z) ≤ TSeq m z := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm2 : m = 2
      · subst hm2
        refine ⟨1.37, by norm_num, by norm_num, fun z hz => ?_⟩
        rw [show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide,
            show Finset.Icc 1 (3 - 1) = ({1, 2} : Finset ℕ) by decide]
        simp only [Finset.prod_insert (by decide : (1:ℕ) ∉ ({2,3}:Finset ℕ)),
                   Finset.prod_insert (by decide : (2:ℕ) ∉ ({3}:Finset ℕ)),
                   Finset.prod_insert (by decide : (1:ℕ) ∉ ({2}:Finset ℕ)),
                   Finset.prod_singleton, Function.iterate_one]
        simpa [show log^[2] z = log (log z) from rfl, show log^[3] z = log (log (log z)) from rfl, mul_assoc] using lemma_9C_three hz
      by_cases hm3 : m = 3
      · subst hm3
        have hstep4 : 1 / expTower 2 + (2 : ℝ) / (expTower 2 * expTower 1) ≤ 0.116 := by
          have he1 : (2.718 : ℝ) ≤ expTower 1 := by simpa [expTower_succ, expTower_zero] using (by linarith [Real.exp_one_gt_d9] : (2.718 : ℝ) ≤ exp 1)
          have he2 : (15.15 : ℝ) ≤ expTower 2 := by simpa [expTower_succ, expTower_zero] using exp_exp_one_ge_1515
          have h1 : 1 / expTower 2 ≤ 1 / 15.15 := one_div_le_one_div_of_le (by norm_num) he2
          have h2 : (2 : ℝ) / (expTower 2 * expTower 1) ≤ 2 / (15.15 * 2.718) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (mul_le_mul he2 he1 (by norm_num) (by linarith))
          linarith
        refine ⟨1.37 + (1 / expTower 2 + (2 : ℝ) / (expTower 2 * expTower 1)),
          by linarith [div_pos zero_lt_one (expTower_pos 2), div_pos (by norm_num : (0:ℝ) < 2) (mul_pos (expTower_pos 2) (expTower_pos 1))],
          by linarith, fun z hz => ?_⟩
        have h3 : ∀ w : ℝ, expTower 3 ≤ w →
            (∏ j ∈ Finset.Icc 1 3, log^[j] w) - 1.37 * (∏ j ∈ Finset.Icc 1 2, log^[j] w) ≤ TSeq 3 w := fun w hw => by
          rw [show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide,
              show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide]
          simp only [Finset.prod_insert (by decide : (1:ℕ) ∉ ({2,3}:Finset ℕ)),
                     Finset.prod_insert (by decide : (2:ℕ) ∉ ({3}:Finset ℕ)),
                     Finset.prod_insert (by decide : (1:ℕ) ∉ ({2}:Finset ℕ)),
                     Finset.prod_singleton, Function.iterate_one]
          simpa [show log^[2] w = log (log w) from rfl, show log^[3] w = log (log (log w)) from rfl, mul_assoc] using lemma_9C_three hw
        have h8 := lemma_8C (k := 4) (by omega) (a := 1.37) (by norm_num) h3 hz
        simpa [add_assoc] using h8
      · obtain ⟨a, ha1, ha2, hpa⟩ := ih (by omega)
        set δ := 1 / expTower (m - 1) + ((m - 1 : ℕ) : ℝ) / (expTower (m - 1) * expTower (m - 2))
        have hδ_le : δ ≤ (1 / (2 ^ (m - 3) : ℝ)) * 0.005 - (1 / (2 ^ (m + 1 - 3) : ℝ)) * 0.005 := by
          -- m ≥ 4 => e_{m-1} ≥ 3e6 * 2^(m-4), e_{m-2} ≥ 15.15, (m-1)/e_{m-2} ≤ 1 + (m-4) ≤ 2^(m-4)
          have hm4 : 4 ≤ m := by omega
          have he_grow : ∀ d : ℕ, (3 * 10 ^ 6 : ℝ) * 2 ^ d ≤ expTower (3 + d) := fun d => by
            induction d with
            | zero => simpa using expTower_three_ge
            | succ d ihd =>
              calc (3 * 10 ^ 6 : ℝ) * 2 ^ (d + 1) = 2 * ((3 * 10 ^ 6 : ℝ) * 2 ^ d) := by ring
                _ ≤ 2 * expTower (3 + d) := by linarith
                _ ≤ expTower (3 + d + 1) := expTower_ge_double (3 + d)
          have he_m1 : (3 * 10 ^ 6 : ℝ) * 2 ^ (m - 4) ≤ expTower (m - 1) := by
            simpa [show 3 + (m - 4) = m - 1 by omega] using he_grow (m - 4)
          have he_m2 : (15 : ℝ) ≤ expTower (m - 2) := by
            have he2 : (15 : ℝ) ≤ expTower 2 := by simpa [expTower_succ, expTower_zero] using (by linarith [exp_exp_one_ge_1515] : (15 : ℝ) ≤ exp (exp 1))
            exact he2.trans (expTower_mono (by omega))
          have hlin : ((m - 1 : ℕ) : ℝ) ≤ 4 * (2 : ℝ) ^ (m - 4) := by
            have hnat : ∀ d : ℕ, d + 3 ≤ 4 * 2 ^ d := fun d => by
              induction d with
              | zero => decide
              | succ d ihd => rw [pow_succ]; omega
            have h1 : m - 1 ≤ 4 * 2 ^ (m - 4) := by simpa [show m - 4 + 3 = m - 1 by omega] using hnat (m - 4)
            exact_mod_cast h1
          have hδ_bd : δ ≤ 1 / (10 ^ 5 * (2 : ℝ) ^ (m - 4)) := by
            dsimp [δ]
            have h1 : 1 / expTower (m - 1) ≤ 1 / ((3 * 10 ^ 6 : ℝ) * 2 ^ (m - 4)) :=
              one_div_le_one_div_of_le (by positivity) he_m1
            have h1_alt : ((m - 1 : ℕ) : ℝ) / (expTower (m - 1) * expTower (m - 2)) ≤ 4 / ((3 * 10 ^ 6 : ℝ) * 15 * 2 ^ (m - 4)) := by
              have hd_grow : ∀ d : ℕ, (3 * 10 ^ 6 : ℝ) * 2 ^ (2 * d) ≤ expTower (3 + d) := fun d => by
                induction d with
                | zero => simpa using expTower_three_ge
                | succ d ihd =>
                  have hge : 4 * expTower (3 + d) ≤ expTower (3 + d + 1) := by
                    rw [expTower_succ]
                    have ht : (3 * 10 ^ 6 : ℝ) ≤ expTower (3 + d) := by
                      exact expTower_three_ge.trans (expTower_mono (by omega))
                    have hstep := Real.add_one_le_exp (expTower (3 + d) - 2)
                    have he2 : (7 : ℝ) ≤ exp 2 := by
                      have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) (by linarith [Real.exp_one_gt_d9] : (2.7 : ℝ) ≤ exp 1) 2
                      rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
                    have hex : exp (expTower (3 + d)) = exp 2 * exp (expTower (3 + d) - 2) := by rw [← Real.exp_add]; congr 1; ring
                    nlinarith
                  calc (3 * 10 ^ 6 : ℝ) * 2 ^ (2 * (d + 1)) = 4 * ((3 * 10 ^ 6 : ℝ) * 2 ^ (2 * d)) := by ring
                    _ ≤ 4 * expTower (3 + d) := by linarith
                    _ ≤ expTower (3 + d + 1) := hge
              have he_m1_sq : (3 * 10 ^ 6 : ℝ) * 2 ^ (m - 4) * 2 ^ (m - 4) ≤ expTower (m - 1) := by
                have h := hd_grow (m - 4)
                rw [show 3 + (m - 4) = m - 1 by omega, show 2 * (m - 4) = (m - 4) + (m - 4) by omega, pow_add] at h
                linarith
              rw [div_le_div_iff₀ (mul_pos (expTower_pos _) (expTower_pos _)) (by positivity)]
              have hprod_lb : (3 * 10 ^ 6 : ℝ) * 2 ^ (m - 4) * 2 ^ (m - 4) * 15 ≤ expTower (m - 1) * expTower (m - 2) :=
                mul_le_mul he_m1_sq he_m2 (by norm_num) (expTower_pos _).le
              have hp := pow_pos (by norm_num : (0 : ℝ) < 2) (m - 4)
              nlinarith
            have h3 : (4 : ℝ) / ((3 * 10 ^ 6 : ℝ) * 15 * 2 ^ (m - 4)) ≤ 1 / (10 ^ 6 * 2 ^ (m - 4)) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              linarith [pow_pos (by norm_num : (0 : ℝ) < 2) (m - 4)]
            have hsum_bd : 1 / ((3 * 10 ^ 6 : ℝ) * 2 ^ (m - 4)) + 1 / (10 ^ 6 * 2 ^ (m - 4)) ≤ 1 / (10 ^ 5 * 2 ^ (m - 4)) := by
              have hpos : (0 : ℝ) < 2 ^ (m - 4) := pow_pos (by norm_num) _
              field_simp; linarith
            linarith
          have hpow : (1 / (2 ^ (m - 3) : ℝ)) * 0.005 - (1 / (2 ^ (m + 1 - 3) : ℝ)) * 0.005 = 0.0025 / (2 ^ (m - 3) : ℝ) := by
            rw [show m + 1 - 3 = (m - 3) + 1 by omega, pow_succ]; field_simp; ring
          rw [hpow]
          have hcmp : 1 / (10 ^ 5 * (2 : ℝ) ^ (m - 4)) ≤ 0.0025 / (2 ^ (m - 3) : ℝ) := by
            rw [show m - 3 = (m - 4) + 1 by omega, pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
            have hp : (0 : ℝ) < (2 : ℝ) ^ (m - 4) := pow_pos (by norm_num) _
            have hrw : (2 : ℝ) ^ (m - 4 + 1) = (2 : ℝ) ^ (m - 4) * 2 := pow_succ (2 : ℝ) (m - 4)
            rw [hrw]; linarith
          exact hδ_bd.trans hcmp
        refine ⟨a + δ, by linarith [show 0 ≤ δ by dsimp [δ]; positivity [expTower_pos (m - 1), expTower_pos (m - 2)]], by linarith, fun z hz => ?_⟩
        have h8 := lemma_8C (k := m + 1) (by omega) ha1 hpa hz
        dsimp only [δ] at *; simpa [add_assoc] using h8
  by_cases hk2 : k = 2
  · subst hk2
    refine ⟨1, le_rfl, by norm_num, fun z hz => ?_⟩
    rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
        show Finset.Icc 1 (2 - 1) = ({1} : Finset ℕ) by decide]
    simp only [Finset.prod_insert (by decide : (1:ℕ) ∉ ({2}:Finset ℕ)),
               Finset.prod_singleton, Function.iterate_one]
    simpa [show log^[2] z = log (log z) from rfl] using lemma_9C_two hz
  · obtain ⟨a, ha1, ha2, hpa⟩ := hmain k (by omega)
    exact ⟨a, ha1, by linarith [show 0 ≤ (1 / (2 ^ (k - 3) : ℝ)) * 0.005 by positivity], hpa⟩

/-- **BGMS25 Theorem (Lower Bound)** matching `Erdos320.erdos_320.variants.lower` verbatim. -/
theorem erdos_320_variants_lower (N k : ℕ) (hk : 4 ≤ k) (hkN : ∀ i ≤ k, (3 : ℝ) / 2 ≤ log^[i] N) :
    (N : ℝ) / log (N : ℝ) * (2 * log 2 * (1 - 3 / 2 / log^[k] N) * ∏ i ∈ Finset.Icc 3 k, log^[i] N) ≤
      log (S N : ℝ) := by
  set z : ℝ := log^[2] N
  set k' : ℕ := k - 2
  have hk' : 2 ≤ k' := by omega
  have hN_ge_32 : (3 : ℝ) / 2 ≤ (N : ℝ) := by simpa using hkN 0 (by omega)
  have hN_pos : (0 : ℝ) < N := by linarith
  have hlogN_ge : (3 : ℝ) / 2 ≤ log (N : ℝ) := by simpa [Function.iterate_one] using hkN 1 (by omega)
  have hz_ge : (3 : ℝ) / 2 ≤ z := hkN 2 (by omega)
  have hlog_iter_k' : log^[k'] z = log^[k] N := by
    show log^[k - 2] (log^[2] (N : ℝ)) = log^[k] (N : ℝ)
    rw [← Function.iterate_add_apply, show k - 2 + 2 = k by omega]
  have hz_tower : expTower k' ≤ z :=
    expTower_le_iff_le_log_iter.mpr fun i hi => by
      have := hkN (i + 2) (by omega)
      have hiter : log^[i] z = log^[i + 2] N := by
        show log^[i] (log^[2] (N : ℝ)) = log^[i + 2] (N : ℝ)
        rw [← Function.iterate_add_apply]
      rw [hiter]; linarith
  obtain ⟨a, _, ha_le, hT⟩ := aSeq_le_15 k' hk'
  have h7 := lemma_7C hk' z
  have hprod_eq : ∏ j ∈ Finset.Icc 1 k', log^[j] z = ∏ i ∈ Finset.Icc 3 k, log^[i] N := by
    refine Finset.prod_bij (fun j _ => j + 2) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j₁ _ j₂ _ h; omega
    · intro i hi; simp only [Finset.mem_Icc] at hi; exact ⟨i - 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j _
      show log^[j] (log^[2] (N : ℝ)) = log^[j + 2] (N : ℝ)
      rw [← Function.iterate_add_apply]
  have hprod_split : ∏ j ∈ Finset.Icc 1 k', log^[j] z = (∏ j ∈ Finset.Icc 1 (k' - 1), log^[j] z) * log^[k'] z := by
    rw [show Finset.Icc 1 k' = insert k' (Finset.Icc 1 (k' - 1)) by ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]; ring
  have hlogk_pos : 0 < log^[k] N := by linarith [hkN k le_rfl]
  have hprod_nn : 0 ≤ ∏ j ∈ Finset.Icc 1 (k' - 1), log^[j] z :=
    Finset.prod_nonneg fun j hj => by
      have hj' := Finset.mem_Icc.mp hj
      exact le_trans zero_le_one (log_iter_ge_one_of_expTower_le ((expTower_mono (by omega : j ≤ k')).trans hz_tower))
  have hG_lb : 2 * ((1 - 3 / 2 / log^[k] N) * ∏ i ∈ Finset.Icc 3 k, log^[i] N) ≤ G z := by
    have h1 := hT z hz_tower
    rw [hprod_split, hlog_iter_k'] at h1
    have h2 : (1 - 3 / 2 / log^[k] N) * ((∏ j ∈ Finset.Icc 1 (k' - 1), log^[j] z) * log^[k] N) ≤
        (∏ j ∈ Finset.Icc 1 (k' - 1), log^[j] z) * log^[k] N - a * ∏ j ∈ Finset.Icc 1 (k' - 1), log^[j] z := by
      have h3 : (1 - 3 / 2 / log^[k] N) * log^[k] N = log^[k] N - 3 / 2 := by field_simp
      nlinarith
    rw [← hprod_eq, hprod_split, hlog_iter_k']
    linarith
  have hG_eq_N : G z = log (N : ℝ) / (N : ℝ) * (UCard (N : ℝ) : ℝ) := by
    unfold G; dsimp [z]
    have h1 : exp (log (log (N : ℝ))) = log (N : ℝ) := Real.exp_log (by linarith)
    rw [h1, Real.exp_log hN_pos]
  rw [hG_eq_N] at hG_lb
  have hU_lb : (N : ℝ) / log (N : ℝ) * (2 * ((1 - 3 / 2 / log^[k] N) * ∏ i ∈ Finset.Icc 3 k, log^[i] N)) ≤ (UCard (N : ℝ) : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hG_lb (div_nonneg hN_pos.le (by linarith : 0 ≤ log (N : ℝ)))
    have hcancel : (N : ℝ) / log (N : ℝ) * (log (N : ℝ) / (N : ℝ) * (UCard (N : ℝ) : ℝ)) = (UCard (N : ℝ) : ℝ) := by
      field_simp
    rwa [hcancel] at h
  have hlog2 := UCard_mul_log_two_le_log_S N
  have hU_eq : UCard (N : ℝ) = UCard (N : ℝ) := rfl
  have hmul := mul_le_mul_of_nonneg_right hU_lb (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  calc (N : ℝ) / log (N : ℝ) * (2 * log 2 * (1 - 3 / 2 / log^[k] N) * ∏ i ∈ Finset.Icc 3 k, log^[i] N)
      = (N : ℝ) / log (N : ℝ) * (2 * ((1 - 3 / 2 / log^[k] N) * ∏ i ∈ Finset.Icc 3 k, log^[i] N)) * log 2 := by ring
    _ ≤ (UCard (N : ℝ) : ℝ) * log 2 := hmul
    _ ≤ log (S N : ℝ) := by
        simpa [UCard_eq_UCard_floor] using hlog2

end Erdos320Proofs

end
end

/-! ### Upstream module `Erdos320Proofs.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Top-Level Proof Module for Erdős Problem #320 (`Erdos320Proofs.lean`)

Combines the Bleicher–Erdős (1976) / Bloom upper bound (`UpperBound.lean`) and the
unconditional Bettin–Grenié–Molteni–Sanna (2025) lower bound (`LowerBound.lean`) to prove
`erdos_320_isTheta : (fun N : ℕ ↦ log (S N)) =Θ[atTop] answer`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

section

open _root_.Filter _root_.Real
namespace Erdos320Proofs

/-- Matching upper and lower bounds imply `log (S N) =Θ[atTop] answer N`. -/
theorem erdos_320_isTheta :
    (fun N : ℕ ↦ log (S N)) =Θ[atTop] answer := by
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC_pos, hC⟩ := erdos_320_upper
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [hC, Filter.eventually_ge_atTop (⌈expTower 4⌉₊)] with N hN hNge
    have hN_real : expTower 4 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hNge)
    have hS_pos : (1 : ℝ) ≤ (S N : ℝ) := by exact_mod_cast S_pos N
    have hlogS_nn : 0 ≤ log (S N : ℝ) := Real.log_nonneg hS_pos
    have hdepth_ge : 4 ≤ depth N := by
      rw [depth_eq_rdepth]; exact rdepth_ge_of_expTower_le hN_real
    have hlogN_ge : exp 1 ≤ log (N : ℝ) := by
      have := le_log_iter_of_lt_rdepth (x := (N : ℝ)) (j := 1) (by rw [← depth_eq_rdepth]; omega)
      simpa using this
    have hprod_nn : 0 ≤ ∏ j ∈ Finset.Icc 3 (depth N), log^[j] (N : ℝ) :=
      Finset.prod_nonneg fun j hj => by
        have hj' := Finset.mem_Icc.mp hj
        by_cases hlt : j < depth N
        · exact le_trans (Real.exp_pos 1).le
            (le_log_iter_of_lt_rdepth (by rw [← depth_eq_rdepth]; exact hlt))
        · have heq : j = depth N := by omega
          subst heq
          have hprev : exp 1 ≤ log^[depth N - 1] (N : ℝ) :=
            le_log_iter_of_lt_rdepth (by rw [← depth_eq_rdepth]; omega)
          rw [show depth N = (depth N - 1) + 1 by omega, log_iter_succ']
          exact Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have hans_nn : 0 ≤ answer N := by
      unfold answer
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg N) (by linarith [Real.exp_pos 1, hlogN_ge])) hprod_nn
    rw [Real.norm_of_nonneg hlogS_nn, Real.norm_of_nonneg hans_nn]
    exact hN
  · -- Lower half: apply `erdos_320_variants_lower` at `k = depth N - 1`
    set c_lo : ℝ := 2 * log 2 * (1 - 3 / (2 * exp 1)) / exp 1
    have hc_lo_pos : 0 < c_lo := by
      dsimp [c_lo]
      have h1 : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
      have h2 : 3 < 2 * exp 1 := by linarith [Real.exp_one_gt_d9]
      have h3 : 0 < 1 - 3 / (2 * exp 1) := by
        rw [sub_pos, div_lt_one (by linarith)]; exact h2
      positivity
    refine Asymptotics.IsBigO.of_bound c_lo⁻¹ ?_
    filter_upwards [Filter.eventually_ge_atTop (⌈expTower 6⌉₊)] with N hNge
    have hN_real : expTower 6 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hNge)
    have hd_ge6 : 6 ≤ depth N := by
      rw [depth_eq_rdepth]; exact rdepth_ge_of_expTower_le hN_real
    set k : ℕ := depth N - 1
    have hk4 : 4 ≤ k := by omega
    have hkN_e : ∀ i ≤ k, exp 1 ≤ log^[i] (N : ℝ) := fun i hi =>
      le_log_iter_of_lt_rdepth (by rw [← depth_eq_rdepth]; omega)
    have hkN : ∀ i ≤ k, (3 : ℝ) / 2 ≤ log^[i] (N : ℝ) := fun i hi =>
      (by linarith [Real.exp_one_gt_d9] : (3 : ℝ) / 2 ≤ exp 1).trans (hkN_e i hi)
    have hlow := erdos_320_variants_lower N k hk4 hkN
    have hlogk_ge : exp 1 ≤ log^[k] (N : ℝ) := hkN_e k le_rfl
    have hfac_ge : 1 - 3 / (2 * exp 1) ≤ 1 - 3 / 2 / log^[k] (N : ℝ) := by
      have h1 : 3 / 2 / log^[k] (N : ℝ) ≤ 3 / (2 * exp 1) := by
        rw [div_div]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      linarith
    have hprod_split : ∏ i ∈ Finset.Icc 3 (depth N), log^[i] (N : ℝ) =
        (∏ i ∈ Finset.Icc 3 k, log^[i] (N : ℝ)) * log^[depth N] (N : ℝ) := by
      rw [show Finset.Icc 3 (depth N) = insert (depth N) (Finset.Icc 3 k) by
            ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]; ring
    have hlogd_lt : log^[depth N] (N : ℝ) < exp 1 := by
      rw [depth_eq_rdepth]; exact rdepth_spec (N : ℝ)
    have hlogd_nn : 0 ≤ log^[depth N] (N : ℝ) := by
      rw [show depth N = k + 1 by omega, log_iter_succ']
      exact Real.log_nonneg (by linarith [Real.exp_one_gt_d9])
    have hprod_k_nn : 0 ≤ ∏ i ∈ Finset.Icc 3 k, log^[i] (N : ℝ) :=
      Finset.prod_nonneg fun i hi => by linarith [hkN i (Finset.mem_Icc.mp hi).2]
    have hN_logN_nn : 0 ≤ (N : ℝ) / log (N : ℝ) :=
      div_nonneg (Nat.cast_nonneg N) (by have h1 := hkN 1 (by omega); rw [Function.iterate_one] at h1; linarith)
    have hans_le : answer N ≤ exp 1 * ((N : ℝ) / log (N : ℝ) * ∏ i ∈ Finset.Icc 3 k, log^[i] (N : ℝ)) := by
      unfold answer; rw [hprod_split]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogd_lt.le hprod_k_nn) hN_logN_nn).trans_eq (by ring)
    have hc_mul : c_lo * answer N ≤ log (S N : ℝ) := by
      calc c_lo * answer N
          ≤ c_lo * (exp 1 * ((N : ℝ) / log (N : ℝ) * ∏ i ∈ Finset.Icc 3 k, log^[i] (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hans_le hc_lo_pos.le
        _ = (N : ℝ) / log (N : ℝ) * (2 * log 2 * (1 - 3 / (2 * exp 1)) * ∏ i ∈ Finset.Icc 3 k, log^[i] (N : ℝ)) := by
            dsimp [c_lo]; have : exp 1 ≠ 0 := (Real.exp_pos 1).ne'; field_simp
        _ ≤ (N : ℝ) / log (N : ℝ) * (2 * log 2 * (1 - 3 / 2 / log^[k] (N : ℝ)) * ∏ i ∈ Finset.Icc 3 k, log^[i] (N : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ hN_logN_nn
            have h2l2 : 0 ≤ 2 * log (2 : ℝ) := by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac_ge h2l2) hprod_k_nn
        _ ≤ log (S N : ℝ) := hlow
    have hans_nn : 0 ≤ answer N := by
      unfold answer; rw [hprod_split]
      exact mul_nonneg hN_logN_nn (mul_nonneg hprod_k_nn hlogd_nn)
    have hlogS_nn : 0 ≤ log (S N : ℝ) := Real.log_nonneg (by exact_mod_cast S_pos N)
    rw [Real.norm_of_nonneg hans_nn, Real.norm_of_nonneg hlogS_nn]
    calc answer N = c_lo⁻¹ * (c_lo * answer N) := by field_simp
      _ ≤ c_lo⁻¹ * log (S N : ℝ) := mul_le_mul_of_nonneg_left hc_mul (inv_nonneg.mpr hc_lo_pos.le)

end Erdos320Proofs

end
end

/-! ### Upstream module `Solution.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-
Copyright 2026 The Formal Conjectures Authors (original `Erdos320` specification);
2026 Tyler Wildberger (unconditional stock-Mathlib proof for Erdős Problem #320).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Erdős Problem #320: Distinct Egyptian Fraction Subsums (`Solution.lean`)

Unconditional, `sorry`-free, `native_decide`-free, custom-axiom-free stock-Mathlib Lean 4.36.0
proof of both theorems in `FormalConjectures/ErdosProblems/320.lean` (`Erdos320.erdos_320` and
`Erdos320.erdos_320.variants.lower`), matching `Challenge.lean` token-for-token on
`namespace Erdos320` and all definitions (`S`, `depth`, `erdos_320.answer`).
-/

section

open _root_.Filter _root_.Real

open scoped _root_.Finset

/--
$S(N)$ is the number of distinct sums of the form $\sum_{n\in A}\frac{1}{n}$ for
$A\subseteq\{1,\ldots,N\}$.
-/
def S (N : ℕ) : ℕ :=
  #((Finset.Icc 1 N).powerset.image fun A : Finset ℕ ↦ ∑ n ∈ A, (1 : ℚ) / n)

/--
`depth N` is the least $k$ with $\log_k N < e$, where $\log_k$ is the $k$-fold iterated logarithm.

For $N \geq 3$ every earlier iterate is at least $e$, so $1 \leq \log_k N < e$ for $k$ =
`depth N`, and $\log_j N \geq 1$ for all $j \leq$ `depth N`. This is a choice of $k$ with
$\log_k N = O(1)$.
-/
noncomputable def depth (N : ℕ) : ℕ :=
  sInf {k : ℕ | log^[k] N < exp 1}

/--
The order of magnitude of $\log S(N)$:
$$\frac{N}{\log N}\prod_{j=3}^{k}\log_j N,$$
where $k$ = `depth N` is such that $\log_k N = O(1)$.
-/
noncomputable def erdos_320.answer (N : ℕ) : ℝ :=
  N / log N * ∏ j ∈ Finset.Icc 3 (depth N), log^[j] N

/--
Let $S(N)$ count the number of distinct sums of the form $\sum_{n\in A}\frac{1}{n}$ for
$A\subseteq \{1,\ldots,N\}$. Estimate $S(N)$.

The order of magnitude of $\log S(N)$ is known:
$$\log S(N) \asymp \frac{N}{\log N}\prod_{j=3}^{k}\log_j N,$$
where $k$ is chosen such that $\log_k N = O(1)$. The lower bound is due to Bettin, Grenié,
Molteni, and Sanna [BGMS25]. The upper bound was proved by GPT 5.6 Sol (prompted by Young, Zhu,
and Luo), using the iterative upper bound of Bleicher and Erdős [BlEr76b] (as reported on
erdosproblems.com).
-/
theorem erdos_320 :
    (fun N : ℕ ↦ log (S N)) =Θ[atTop] erdos_320.answer :=
  Erdos320Proofs.erdos_320_isTheta

end
end

#print axioms erdos_320
-- 'Erdos320.erdos_320' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos320
