import Mathlib

namespace Erdos1097

/-
# Erdős Problem 1097

Let $A$ be a set of $n$ integers. How many distinct $d$ can occur as the common difference of a
three-term arithmetic progression in $A$? Are there always $O(n^{3/2})$ many such $d$?

The answer to the second question is **no**. `erdos_1097` proves it. The exact order of magnitude
asked for in the first question is open.

Formalised in `mo271/formal-conjectures`, a fork of `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/1097.lean` and `FormalConjectures/Counterexample.lean`). Upstream
uses Lean 4.27.0; the proof is compiled here with Lean 4.35.0. The two modules are joined, their
category attributes removed, and the final theorem `erdos_1097` states the negation directly, where
upstream has `answer(False) ↔`. No mathematical content is changed.

Declarations that `erdos_1097` does not depend on have been removed.
-/
/-! ### Upstream module `Counterexample.lean` -/

/-- The set of functions from `Fin M` to `{0, 2}`. -/
def X_funs (M : ℕ) : Finset (Fin M → ℤ) :=
  Fintype.piFinset (fun _ => ({0, 2} : Finset ℤ))

/-- The set of functions from `Fin M` to `{1, 2}`. -/
def Y_funs (M : ℕ) : Finset (Fin M → ℤ) :=
  Fintype.piFinset (fun _ => ({1, 2} : Finset ℤ))

/-- The set of functions from `Fin M` to `{-1, 0, 1}`. -/
def D_funs (M : ℕ) : Finset (Fin M → ℤ) :=
  Fintype.piFinset (fun _ => ({-1, 0, 1} : Finset ℤ))

/-- Evaluates a function in base 3. -/
def eval_fun (M : ℕ) (f : Fin M → ℤ) : ℤ :=
  ∑ i : Fin M, f i * (3 : ℤ) ^ (i : ℕ)

/-- The image of `X_funs` under `eval_fun`. -/
def X_M (M : ℕ) : Finset ℤ := (X_funs M).image (eval_fun M)

/-- The image of `Y_funs` under `eval_fun`. -/
def Y_M (M : ℕ) : Finset ℤ := (Y_funs M).image (eval_fun M)

/-- The union of `X_M` and `Y_M`. -/
def A_M (M : ℕ) : Finset ℤ := X_M M ∪ Y_M M

/-- The size of `A_M` is at most `2^(M+1)`. -/
lemma card_A_M (M : ℕ) : (Erdos1097.A_M M).card ≤ 2^(M+1) := by
  /-
  Proof outline:
  The set $A_M$ is the union of $X_M$ and $Y_M$.
  The size of $X_M$ is at most the number of functions in $X\_funs$, which is $2^M$.
  The size of $Y_M$ is at most the number of functions in $Y\_funs$, which is $2^M$.
  Therefore, the size of $A_M$ is at most $2^M + 2^M = 2^{M+1}$.
  -/
  unfold Erdos1097.A_M
  apply le_trans (Finset.card_union_le _ _)
  have hX : (Erdos1097.X_M M).card ≤ 2^M := by
    unfold Erdos1097.X_M
    apply le_trans Finset.card_image_le
    unfold Erdos1097.X_funs
    rw [Fintype.card_piFinset]
    have : ∏ i : Fin M, ({0, 2} : Finset ℤ).card = 2^M := by
      have : ({0, 2} : Finset ℤ).card = 2 := rfl
      simp [this]
    exact le_of_eq this
  have hY : (Erdos1097.Y_M M).card ≤ 2^M := by
    unfold Erdos1097.Y_M
    apply le_trans Finset.card_image_le
    unfold Erdos1097.Y_funs
    rw [Fintype.card_piFinset]
    have : ∏ i : Fin M, ({1, 2} : Finset ℤ).card = 2^M := by
      have : ({1, 2} : Finset ℤ).card = 2 := rfl
      simp [this]
    exact le_of_eq this
  have h2 : 2 ^ (M + 1) = 2 ^ M + 2 ^ M := by ring
  linarith

/-- Evaluates a function in base 3 for M+1, splitting off the first term. -/
lemma eval_fun_succ_left (M : ℕ) (f : Fin (M + 1) → ℤ) :
  eval_fun (M + 1) f = f 0 + 3 * eval_fun M (fun i => f i.succ) := by
  /-
  Proof outline:
  We expand the sum defining `eval_fun` for $M+1$ terms.
  We split the sum into the first term (index $0$) and the sum of the remaining $M$ terms.
  The first term is $f(0) \cdot 3^0 = f(0)$.
  For the remaining terms, we factor out a 3 from $3^{i+1} = 3 \cdot 3^i$, giving $3$ times `eval_fun M` applied to the shifted function.
  -/
  unfold eval_fun
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, mul_one]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have : (3 : ℤ) ^ (i.succ : ℕ) = 3 * 3 ^ (i : ℕ) := by
    have h_succ : (i.succ : ℕ) = (i : ℕ) + 1 := rfl
    rw [h_succ, pow_add, pow_one, mul_comm]
  rw [this]
  ring

/-- Injectivity of eval_fun when coefficients are in {-1, 0, 1}. -/
lemma eval_fun_inj_D {M : ℕ} (f g : Fin M → ℤ) (hf : ∀ i, f i ∈ ({-1, 0, 1} : Set ℤ)) (hg : ∀ i, g i ∈ ({-1, 0, 1} : Set ℤ)) (h : eval_fun M f = eval_fun M g) : f = g := by
  /-
  Proof outline:
  We proceed by induction on $M$. The base case $M=0$ is trivial.
  For the inductive step, we use `eval_fun_succ_left` to split off the first term of both $f$ and $g$.
  Taking both sides modulo 3, we see that $f(0) \equiv g(0) \pmod 3$.
  Since $f(0), g(0) \in \{-1, 0, 1\}$, this implies $f(0) = g(0)$.
  Subtracting this from both sides and dividing by 3, we get that `eval_fun M` of the shifted functions are equal.
  By the inductive hypothesis, the shifted functions are equal, so $f = g$.
  -/
  induction M with
  | zero =>
    ext i
    exact Fin.elim0 i
  | succ M ih =>
    have h1 := eval_fun_succ_left M f
    have h2 := eval_fun_succ_left M g
    rw [h1, h2] at h
    have h_mod : (f 0 + 3 * eval_fun M (fun i => f i.succ)) % 3 = (g 0 + 3 * eval_fun M (fun i => g i.succ)) % 3 := by rw [h]
    have h_mod_f : (f 0 + 3 * eval_fun M (fun i => f i.succ)) % 3 = f 0 % 3 := by omega
    have h_mod_g : (g 0 + 3 * eval_fun M (fun i => g i.succ)) % 3 = g 0 % 3 := by omega
    rw [h_mod_f, h_mod_g] at h_mod
    have hf0 := hf 0
    have hg0 := hg 0
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf0 hg0
    have h0 : f 0 = g 0 := by
      rcases hf0 with hf0 | hf0 | hf0 <;> rcases hg0 with hg0 | hg0 | hg0 <;> (rw [hf0, hg0] at h_mod ⊢; try rfl) <;> revert h_mod <;> decide
    have h_rest : 3 * eval_fun M (fun i => f i.succ) = 3 * eval_fun M (fun i => g i.succ) := by
      linarith
    have h_rest2 : eval_fun M (fun i => f i.succ) = eval_fun M (fun i => g i.succ) := by
      linarith
    have h_ih := ih (fun i => f i.succ) (fun i => g i.succ) (fun i => hf i.succ) (fun i => hg i.succ) h_rest2
    ext i
    cases i using Fin.cases with
    | zero => exact h0
    | succ i =>
      have h_ih_i := congr_fun h_ih i
      exact h_ih_i

/-! ### Upstream module `Problem1097.lean` -/

/-!
# Erdős Problem 1097

*Reference:* [erdosproblems.com/1097](https://www.erdosproblems.com/1097)
-/

/--
Given a finite set of integers `A` (modelled as a `Finset ℤ`), the set
`CommonDifferencesThreeTermAP A` consists of all integers `d` such that there
is a non-trivial three-term arithmetic progression `a, b, c ∈ A` with
`b - a = d` and `c - b = d`.
-/
def CommonDifferencesThreeTermAP (A : Finset ℤ) : Set ℤ :=
  {d : ℤ | d ≠ 0 ∧ ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, b - a = d ∧ c - b = d}

/--
For any function $d \in D\_funs$, there exist functions $a, c \in X\_funs$ and $b \in Y\_funs$
such that $b - a = d$ and $c - b = d$.
-/
lemma diffs_exist (M : ℕ) (d : Fin M → ℤ) (hd : d ∈ D_funs M) :
  ∃ a ∈ X_funs M, ∃ b ∈ Y_funs M, ∃ c ∈ X_funs M, b - a = d ∧ c - b = d := by
  /-
  Proof outline:
  We construct the functions $a, b, c$ pointwise.
  For each index $i$, $d(i) \in \{-1, 0, 1\}$.
  If $d(i) = 1$, we set $a(i) = 0, b(i) = 1, c(i) = 2$.
  If $d(i) = 0$, we set $a(i) = 2, b(i) = 2, c(i) = 2$.
  If $d(i) = -1$, we set $a(i) = 2, b(i) = 1, c(i) = 0$.
  By definition, $a, c \in X\_funs$ and $b \in Y\_funs$, and they satisfy $b - a = d$ and $c - b = d$.
  -/
  use fun i => if d i = 1 then 0 else 2
  have ha : (fun i => if d i = 1 then (0 : ℤ) else 2) ∈ X_funs M := by
    unfold X_funs
    rw [Fintype.mem_piFinset]
    intro i
    split_ifs <;> simp
  use ha
  use fun i => if d i = 0 then 2 else 1
  have hb : (fun i => if d i = 0 then (2 : ℤ) else 1) ∈ Y_funs M := by
    unfold Y_funs
    rw [Fintype.mem_piFinset]
    intro i
    split_ifs <;> simp
  use hb
  use fun i => if d i = -1 then 0 else 2
  have hc : (fun i => if d i = -1 then (0 : ℤ) else 2) ∈ X_funs M := by
    unfold X_funs
    rw [Fintype.mem_piFinset]
    intro i
    split_ifs <;> simp
  use hc
  constructor
  · ext i
    simp only [Pi.sub_apply]
    have hdi : d i ∈ ({-1, 0, 1} : Finset ℤ) := by
      unfold D_funs at hd
      exact Fintype.mem_piFinset.mp hd i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hdi
    rcases hdi with hdi | hdi | hdi <;> simp [hdi]
  · ext i
    simp only [Pi.sub_apply]
    have hdi : d i ∈ ({-1, 0, 1} : Finset ℤ) := by
      unfold D_funs at hd
      exact Fintype.mem_piFinset.mp hd i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hdi
    rcases hdi with hdi | hdi | hdi <;> simp [hdi]

/--
The number of common differences of three-term arithmetic progressions in $A_M$ is at least $3^M - 1$.
-/
lemma card_diffs_A_M (M : ℕ) : 3^M - 1 ≤ (CommonDifferencesThreeTermAP (A_M M)).ncard := by
  /-
  Proof outline:
  Let $D_M$ be the image of $D\_funs$ under `eval_fun`.
  By `diffs_exist`, every non-zero element of $D_M$ is a common difference of a 3-term AP in $A_M$.
  The size of $D\_funs$ is $3^M$.
  Since `eval_fun` is injective on $D\_funs$ (by `eval_fun_inj_D`), the size of $D_M$ is $3^M$.
  Excluding $0$, there are at least $3^M - 1$ distinct non-zero common differences.
  -/
  let D_M := (D_funs M).image (eval_fun M)
  have h_sub : ((D_M \ {0} : Finset ℤ) : Set ℤ) ⊆ CommonDifferencesThreeTermAP (A_M M) := by
    intro d hd
    rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_singleton] at hd
    rcases hd with ⟨hd_in, hd_neq⟩
    rw [Finset.mem_image] at hd_in
    rcases hd_in with ⟨d_fun, hd_fun, hd_eq⟩
    rw [CommonDifferencesThreeTermAP, Set.mem_setOf_eq]
    constructor
    · exact hd_neq
    · have h_exist := diffs_exist M d_fun hd_fun
      rcases h_exist with ⟨a_fun, ha, b_fun, hb, c_fun, hc, hba, hcb⟩
      use eval_fun M a_fun
      constructor
      · unfold A_M
        rw [Finset.mem_union]
        left
        unfold X_M
        rw [Finset.mem_image]
        exact ⟨a_fun, ha, rfl⟩
      · use eval_fun M b_fun
        constructor
        · unfold A_M
          rw [Finset.mem_union]
          right
          unfold Y_M
          rw [Finset.mem_image]
          exact ⟨b_fun, hb, rfl⟩
        · use eval_fun M c_fun
          constructor
          · unfold A_M
            rw [Finset.mem_union]
            left
            unfold X_M
            rw [Finset.mem_image]
            exact ⟨c_fun, hc, rfl⟩
          · constructor
            · rw [← hd_eq, ← hba]
              unfold eval_fun
              rw [← Finset.sum_sub_distrib]
              congr 1
              ext i
              simp only [Pi.sub_apply]
              ring
            · rw [← hd_eq, ← hcb]
              unfold eval_fun
              rw [← Finset.sum_sub_distrib]
              congr 1
              ext i
              simp only [Pi.sub_apply]
              ring
  have h_card_D_funs : (D_funs M).card = 3^M := by
    unfold D_funs
    rw [Fintype.card_piFinset]
    have : ∏ i : Fin M, ({-1, 0, 1} : Finset ℤ).card = 3^M := by
      have : ({-1, 0, 1} : Finset ℤ).card = 3 := rfl
      simp [this]
    exact this
  have h_inj : ∀ x ∈ D_funs M, ∀ y ∈ D_funs M, eval_fun M x = eval_fun M y → x = y := by
    intro x hx y hy h_eq
    apply eval_fun_inj_D x y _ _ h_eq
    · intro i
      have := Fintype.mem_piFinset.mp hx i
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h | h <;> simp [h]
    · intro i
      have := Fintype.mem_piFinset.mp hy i
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h | h <;> simp [h]
  have h_card_D_M : D_M.card = 3^M := by
    rw [← h_card_D_funs]
    apply Finset.card_image_of_injOn
    exact h_inj
  have h_card_diff : (D_M \ {0}).card ≥ 3^M - 1 := by
    have h1 : (D_M \ {0}).card + (D_M ∩ {0}).card = D_M.card := Finset.card_sdiff_add_card_inter D_M {0}
    have h2 : (D_M ∩ {0}).card ≤ 1 := by
      have : (D_M ∩ {0}) ⊆ {0} := Finset.inter_subset_right
      have h3 := Finset.card_le_card this
      have h4 : ({0} : Finset ℤ).card = 1 := Finset.card_singleton 0
      omega
    omega
  have h_ncard : ((D_M \ {0} : Finset ℤ) : Set ℤ).ncard = (D_M \ {0}).card := Set.ncard_coe_finset _
  have h_fin : (CommonDifferencesThreeTermAP (A_M M)).Finite := by
    have hsub : CommonDifferencesThreeTermAP (A_M M) ⊆ ((A_M M) ×ˢ (A_M M)).image (fun (a, b) => b - a) := by
      intro d hd
      rcases hd with ⟨_, a, ha, b, hb, _, _, hba, _⟩
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, hba⟩
    exact Set.Finite.subset (Finset.finite_toSet _) hsub
  have h_le : ((D_M \ {0} : Finset ℤ) : Set ℤ).ncard ≤ (CommonDifferencesThreeTermAP (A_M M)).ncard := by
    apply Set.ncard_le_ncard h_sub h_fin
  rw [h_ncard] at h_le
  omega

/--
The main conjecture: for any finite set of integers $A$ with $|A| = n$, the number of distinct
common differences in three-term arithmetic progressions is $O(n^{3/2})$.
-/
theorem erdos_1097 : ¬ ∃ C > (0 : ℝ), ∀ (A : Finset ℤ),
    (CommonDifferencesThreeTermAP A).ncard ≤ C * (A.card : ℝ) ^ (3 / 2 : ℝ) := by
  /-
  Proof outline:
  We prove that the conjecture is false by contradiction.
  Suppose there exists such a constant $C > 0$.
  By `card_A_M` and `card_diffs_A_M`, for any $M$, there is a set $A_M$ of size at most $2^{M+1}$
  with at least $3^M - 1$ common differences.
  This would imply $3^M - 1 \le C (2^{M+1})^{3/2}$.
  However, $3 > 2^{3/2} = 2 \sqrt{2}$, so $3^M$ grows strictly faster than $(2^{3/2})^M$.
  For sufficiently large $M$, this inequality must be violated, which is a contradiction.
  -/
  intro h
  rcases h with ⟨C, hC, h_bound⟩
  have h_eventual : ∀ᶠ M in Filter.atTop, 0 < ((3^M - 1 : ℕ) : ℝ) - C * (2^(M+1) : ℝ)^(3/2 : ℝ) := by
    have h_r : (2 : ℝ)^(3/2 : ℝ) / 3 < 1 := by
      rw [div_lt_iff₀ (by norm_num)]
      have h1 : (2 : ℝ)^(3/2 : ℝ) = ((2 : ℝ)^(3 : ℝ))^(1/2 : ℝ) := by
        have : (3/2 : ℝ) = (3 : ℝ) * (1/2 : ℝ) := by ring
        rw [this]
        rw [Real.rpow_mul (by norm_num)]
      rw [h1]
      have h2 : (2 : ℝ)^(3 : ℝ) = 8 := by norm_num
      rw [h2]
      rw [← Real.sqrt_eq_rpow]
      rw [Real.sqrt_lt (by norm_num) (by norm_num)]
      norm_num
    have h_tendsto1 : Filter.Tendsto (fun M : ℕ => ((2 : ℝ)^(3/2 : ℝ) / 3)^M) Filter.atTop (nhds 0) := by
      apply tendsto_pow_atTop_nhds_zero_of_lt_one
      · positivity
      · exact h_r
    have h_tendsto2 : Filter.Tendsto (fun M : ℕ => C * (2 : ℝ)^(3/2 : ℝ) * ((2 : ℝ)^(3/2 : ℝ) / 3)^M) Filter.atTop (nhds 0) := by
      have : (0 : ℝ) = C * (2 : ℝ)^(3/2 : ℝ) * 0 := by ring
      rw [this]
      exact Filter.Tendsto.const_mul _ h_tendsto1
    have h_tendsto3 : Filter.Tendsto (fun M : ℕ => (1 / 3 : ℝ)^M) Filter.atTop (nhds 0) := by
      apply tendsto_pow_atTop_nhds_zero_of_lt_one
      · positivity
      · norm_num
    have h_tendsto4 : Filter.Tendsto (fun M : ℕ => C * (2 : ℝ)^(3/2 : ℝ) * ((2 : ℝ)^(3/2 : ℝ) / 3)^M + (1 / 3 : ℝ)^M) Filter.atTop (nhds 0) := by
      have : (0 : ℝ) = 0 + 0 := by ring
      rw [this]
      exact Filter.Tendsto.add h_tendsto2 h_tendsto3
    have h_eventual : ∀ᶠ M in Filter.atTop, C * (2 : ℝ)^(3/2 : ℝ) * ((2 : ℝ)^(3/2 : ℝ) / 3)^M + (1 / 3 : ℝ)^M < 1 := by
      apply (tendsto_order.mp h_tendsto4).2 1
      norm_num
    filter_upwards [h_eventual, Filter.Ici_mem_atTop 1] with M hM hM1
    rw [Set.mem_Ici] at hM1
    have h_3M_pos : (0 : ℝ) < (3 : ℝ)^M := by positivity
    have h_mul := mul_lt_mul_of_pos_right hM h_3M_pos
    have h_distrib : (C * (2 : ℝ)^(3/2 : ℝ) * ((2 : ℝ)^(3/2 : ℝ) / 3)^M + (1 / 3 : ℝ)^M) * (3 : ℝ)^M = C * (2 : ℝ)^(3/2 : ℝ) * ((2 : ℝ)^(3/2 : ℝ))^M + 1 := by
      rw [add_mul]
      congr 1
      · rw [div_pow, mul_assoc, div_mul_cancel₀ _ (ne_of_gt h_3M_pos)]
      · rw [one_div, inv_pow, inv_mul_cancel₀ (ne_of_gt h_3M_pos)]
    rw [h_distrib] at h_mul
    have h_2M : C * (2 : ℝ)^(3/2 : ℝ) * ((2 : ℝ)^(3/2 : ℝ))^M = C * (2^(M+1) : ℝ)^(3/2 : ℝ) := by
      have h_pow1 : ((2 : ℝ)^(3/2 : ℝ))^M = (2 : ℝ)^((3/2 : ℝ) * M) := by
        rw [← Real.rpow_natCast]
        rw [← Real.rpow_mul (by norm_num)]
      rw [h_pow1]
      have h_pow2 : (2 : ℝ)^(3/2 : ℝ) * (2 : ℝ)^((3/2 : ℝ) * M) = (2 : ℝ)^((3/2 : ℝ) + (3/2 : ℝ) * M) := by
        rw [← Real.rpow_add (by norm_num)]
      have h_pow3 : (2^(M+1) : ℝ) = (2 : ℝ)^((M:ℝ)+1) := by
        norm_cast
      rw [h_pow3]
      have h_pow4 : ((2 : ℝ)^((M:ℝ)+1))^(3/2 : ℝ) = (2 : ℝ)^(((M:ℝ)+1) * (3/2 : ℝ)) := by
        rw [← Real.rpow_mul (by norm_num)]
      rw [h_pow4]
      rw [mul_assoc]
      congr 1
      rw [h_pow2]
      congr 1
      ring
    rw [h_2M] at h_mul
    have h_cast : ((3^M - 1 : ℕ) : ℝ) = (3 : ℝ)^M - 1 := by
      rw [Nat.cast_sub]
      · norm_cast
      · have : 1 ≤ 3^M := by
          calc 1 = 3^0 := by rfl
          _ ≤ 3^M := Nat.pow_le_pow_right (by omega) (by omega)
        exact this
    rw [h_cast]
    linarith
  rcases Filter.eventually_atTop.mp h_eventual with ⟨M, hM⟩
  have hM_pos := hM M (le_refl M)
  have h_A_M := h_bound (A_M M)
  have h1 : ((3^M - 1 : ℕ) : ℝ) ≤ (CommonDifferencesThreeTermAP (A_M M)).ncard := by
    exact_mod_cast card_diffs_A_M M
  have h2 : (A_M M).card ≤ 2^(M+1) := card_A_M M
  have h3 : ((A_M M).card : ℝ) ≤ (2^(M+1) : ℝ) := by exact_mod_cast h2
  have h4 : ((A_M M).card : ℝ)^(3/2 : ℝ) ≤ (2^(M+1) : ℝ)^(3/2 : ℝ) := by
    apply Real.rpow_le_rpow
    · exact Nat.cast_nonneg _
    · exact h3
    · norm_num
  have h5 : C * ((A_M M).card : ℝ)^(3/2 : ℝ) ≤ C * (2^(M+1) : ℝ)^(3/2 : ℝ) := by
    apply mul_le_mul_of_nonneg_left h4 (le_of_lt hC)
  linarith

--TODO(firsching): add Bourgain reformulation and question and known results around optimal exponents.

#print axioms erdos_1097
-- 'Erdos1097.erdos_1097' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos1097
