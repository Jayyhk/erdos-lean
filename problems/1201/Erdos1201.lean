import Mathlib

namespace Erdos1201

/-
# Erdős Problem 1201

Is it true that for every $\epsilon,\eta>0$ there exists a $k$ such that the density of $n$ for
which $P(n(n+1)\cdots(n+k))>n^{1-\epsilon}$ is at least $1-\eta$ (where $P(m)$ is the greatest prime
divisor of $m$)?

The answer is **yes**. `erdos_1201` proves it for the lower density.

Formalised by Mira Leung in `miraleung/formal-conjectures-proofs` (`erdos-1201/Solution.lean`); the
12 modules forming its import closure are flattened here in dependency order, with the `module` and
`public` keywords removed. One proof step was made more explicit so that it compiles with all of
Mathlib imported. No mathematical content is changed.

Declarations that `erdos_1201` does not depend on have been removed.
-/
/-! ### Upstream module `Erdos1201/Defs.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

section

open _root_.Nat _root_.Filter _root_.Finset

/--
The set of $n$ for which $P(n(n+1)\cdots(n+k)) > n^{1-\epsilon}$, where $P(m)$ is the greatest prime
divisor of $m$.
-/
noncomputable def Erdos1201Set (ε : ℝ) (k : ℕ) : Set ℕ :=
  { n : ℕ |
    ((sSup {p : ℕ | p.Prime ∧ p ∣ ∏ i ∈ range (k + 1), (n + i)} : ℕ) : ℝ) > (n : ℝ) ^ (1 - ε) }

end
end

/-! ### Upstream module `Erdos1201/Ws54Reduction.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-! # WS54 Dyadic-to-Lower-Density Reduction for Erdős Problem 1201 -/

section

open _root_.Finset

namespace Ws54

/-- Same set as `Erdos1201.Erdos1201Set`, defined here to avoid circular imports with `1201.lean`. -/
noncomputable def Ws54Set (ε : ℝ) (k : ℕ) : Set ℕ :=
  { n : ℕ |
    ((sSup {p : ℕ | p.Prime ∧ p ∣ ∏ i ∈ Finset.range (k + 1), (n + i)} : ℕ) : ℝ) > (n : ℝ) ^ (1 - ε) }

open scoped Classical in
/-- Dyadic bad set on `[X, 2X)`: numbers `n ∈ [X, 2X)` whose block `n, ..., n + k`
has no prime factor exceeding `(2 * X)^(1 - ε)`. -/
noncomputable def BadDyadic (X k : ℕ) (ε : ℝ) : Finset ℕ :=
  (Finset.Ico X (2 * X)).filter fun n ↦
    ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ (n + i) → (p : ℝ) ≤ ((2 * X : ℕ) : ℝ) ^ (1 - ε)

/-- `0` is never in `Ws54Set ε k`, since the product `∏ i ∈ range (k + 1), (0 + i)` vanishes
and its prime-divisor set is unbounded above, giving `sSup = 0`. -/
theorem zero_not_mem_Ws54Set (ε : ℝ) (k : ℕ) : 0 ∉ Ws54Set ε k := by
  intro h0
  simp only [Ws54Set, Set.mem_ofPred_eq, Nat.cast_zero, gt_iff_lt] at h0
  have hprod : (∏ i ∈ Finset.range (k + 1), (0 + i)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.zero_lt_succ k)) (by simp)
  rw [hprod] at h0
  have hnot_bdd : ¬ BddAbove {p : ℕ | p.Prime ∧ p ∣ 0} := by
    intro ⟨b, hb⟩
    obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (b + 1)
    have hle : p ≤ b := hb ⟨hp_prime, dvd_zero p⟩
    omega
  have hsSup : sSup {p : ℕ | p.Prime ∧ p ∣ 0} = 0 :=
    Nat.sSup_of_not_bddAbove hnot_bdd
  rw [hsSup, Nat.cast_zero] at h0
  exact not_lt_of_ge (Real.rpow_nonneg le_rfl (1 - ε)) h0

/-- For `n ≥ 1`, membership in `Ws54Set ε k` is equivalent to the existence of a prime
exceeding `n ^ (1 - ε)` dividing `n + i` for some `i ≤ k`. -/
theorem mem_Ws54Set_iff_of_pos {ε : ℝ} {k n : ℕ} (hn : 1 ≤ n) :
    n ∈ Ws54Set ε k ↔
      ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ p ∣ (n + i) ∧ (n : ℝ) ^ (1 - ε) < (p : ℝ) := by
  set M : ℕ := ∏ i ∈ Finset.range (k + 1), (n + i)
  set S : Set ℕ := {p : ℕ | p.Prime ∧ p ∣ M}
  have hM_pos : 0 < M := Finset.prod_pos fun i _ ↦ by omega
  have hS_bdd : BddAbove S := ⟨M, fun p hp ↦ Nat.le_of_dvd hM_pos hp.2⟩
  constructor
  · intro hmem
    simp only [Ws54Set, Set.mem_ofPred_eq, gt_iff_lt] at hmem
    change (n : ℝ) ^ (1 - ε) < ((sSup S : ℕ) : ℝ) at hmem
    have hsSup_pos : 0 < sSup S := by
      have h0 : (0 : ℝ) < ((sSup S : ℕ) : ℝ) :=
        lt_of_le_of_lt (Real.rpow_nonneg (Nat.cast_nonneg n) (1 - ε)) hmem
      exact_mod_cast h0
    have hS_ne : S.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, csSup_empty] at hsSup_pos
      exact lt_irrefl 0 hsSup_pos
    have hmem_sSup : sSup S ∈ S := Nat.sSup_mem hS_ne hS_bdd
    obtain ⟨hp_prime, hp_dvd⟩ := hmem_sSup
    have hp_irred : Prime (sSup S) := Nat.prime_iff.mp hp_prime
    obtain ⟨i, hi_range, hi_dvd⟩ := (hp_irred.dvd_finsetProd_iff (fun i ↦ n + i)).mp hp_dvd
    exact ⟨i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_range), sSup S, hp_prime, hi_dvd, hmem⟩
  · rintro ⟨i, hi_le, p, hp_prime, hp_dvd, hp_gt⟩
    simp only [Ws54Set, Set.mem_ofPred_eq, gt_iff_lt]
    change (n : ℝ) ^ (1 - ε) < ((sSup S : ℕ) : ℝ)
    have hp_mem : p ∈ S := by
      refine ⟨hp_prime, dvd_trans hp_dvd ?_⟩
      exact Finset.dvd_prod_of_mem (fun j ↦ n + j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi_le))
    have hp_le : (p : ℝ) ≤ ((sSup S : ℕ) : ℝ) := by exact_mod_cast le_csSup hS_bdd hp_mem
    exact lt_of_lt_of_le hp_gt hp_le

/-- `Ws54Set ε k` is monotone in `ε`. -/
theorem Ws54Set_mono {ε₁ ε₂ : ℝ} {k : ℕ} (hε : ε₁ ≤ ε₂) :
    Ws54Set ε₁ k ⊆ Ws54Set ε₂ k := by
  intro n hn
  have hn_ne : n ≠ 0 := fun h ↦ zero_not_mem_Ws54Set ε₁ k (h ▸ hn)
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn_ne
  simp only [Ws54Set, Set.mem_ofPred_eq, gt_iff_lt] at hn ⊢
  have hexp : 1 - ε₂ ≤ 1 - ε₁ := by linarith
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hn_one hexp) hn

open scoped Classical in
/-- Lower asymptotic density is monotone with respect to set inclusion. -/
theorem liminf_density_mono {A B : Set ℕ} (hAB : A ⊆ B) :
    Filter.atTop.liminf (fun x : ℕ ↦ (((Nat.count (· ∈ A) x : ℝ) / (x : ℝ)) : EReal)) ≤
      Filter.atTop.liminf (fun x : ℕ ↦ (((Nat.count (· ∈ B) x : ℝ) / (x : ℝ)) : EReal)) := by
  refine Filter.liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
  refine Filter.Eventually.of_forall fun x ↦ ?_
  rw [← EReal.coe_div, ← EReal.coe_div, EReal.coe_le_coe_iff]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg x)
  have hcnt : Nat.count (· ∈ A) x ≤ Nat.count (· ∈ B) x := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    refine Finset.card_le_card fun n hn ↦ ?_
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hAB hn.2⟩
  exact_mod_cast hcnt

private lemma sum_two_pow_le (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), 2 ^ j ≤ 2 * 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    omega

open scoped Classical in
private lemma not_mem_Ws54Set_imp_mem_BadDyadic {ε : ℝ} {X k n : ℕ}
    (hε : ε ≤ 1) (hX : 1 ≤ X) (hn_Ico : n ∈ Finset.Ico X (2 * X)) (hn_not : n ∉ Ws54Set ε k) :
    n ∈ BadDyadic X k ε := by
  rw [BadDyadic, Finset.mem_filter]
  refine ⟨hn_Ico, fun i hi p hp_prime hp_dvd ↦ ?_⟩
  have hn_pos : 1 ≤ n := le_trans hX (Finset.mem_Ico.mp hn_Ico).1
  have hn_lt : n < 2 * X := (Finset.mem_Ico.mp hn_Ico).2
  have hp_le_n : (p : ℝ) ≤ (n : ℝ) ^ (1 - ε) := by
    by_contra hlt
    exact hn_not ((mem_Ws54Set_iff_of_pos hn_pos).mpr ⟨i, hi, p, hp_prime, hp_dvd, lt_of_not_ge hlt⟩)
  have hrpow : (n : ℝ) ^ (1 - ε) ≤ ((2 * X : ℕ) : ℝ) ^ (1 - ε) :=
    Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast le_of_lt hn_lt) (by linarith)
  exact le_trans hp_le_n hrpow

private lemma one_sub_ereal_le {η : EReal} {δ : ℝ} (hη : 0 < η) (hδ : (δ : EReal) < η) :
    (1 - η : EReal) ≤ ((1 - δ : ℝ) : EReal) := by
  cases η with
  | bot => exact absurd hη (not_lt_bot)
  | top =>
    have htop : (1 : EReal) - ⊤ = ⊥ := by simp
    rw [htop]
    exact bot_le
  | coe r =>
    have hδr : δ < r := EReal.coe_lt_coe_iff.mp hδ
    have hsub : (1 : EReal) - (r : EReal) = ((1 - r : ℝ) : EReal) := by
      rw [← EReal.coe_one, ← EReal.coe_sub]
    rw [hsub, EReal.coe_le_coe_iff]
    linarith

open scoped Classical in
/-- Dyadic bad-set density bounds imply the full lower-density statement of Erdős Problem 1201. -/
theorem erdos_1201_of_dyadic_bound
    (h_dyadic : ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → ∀ η : ℝ, 0 < η →
      ∃ k : ℕ, ∃ X₀ : ℕ, ∀ X ≥ X₀, (#(BadDyadic X k ε) : ℝ) ≤ (η / 2) * (X : ℝ)) :
    ∀ (ε : ℝ), ε > 0 → ∀ (η : EReal), η > 0 → ∃ k : ℕ,
      Filter.atTop.liminf (fun x : ℕ ↦
        (((Nat.count (· ∈ Ws54Set ε k) x : ℝ) / (x : ℝ)) : EReal)) ≥ (1 - η : EReal) := by
  intro ε hε η hη
  set ε' : ℝ := min ε (1 / 8)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_lt : ε' < 1 / 4 := lt_of_le_of_lt (min_le_right ε (1 / 8)) (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left ε (1 / 8)
  obtain ⟨δ, hδ_pos_ereal, hδ_lt⟩ := EReal.exists_between_coe_real hη
  have hδ_pos : 0 < δ := by
    rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at hδ_pos_ereal
    exact hδ_pos_ereal
  obtain ⟨k, X₀, hX₀⟩ := h_dyadic ε' hε'_pos hε'_lt (δ / 2) (half_pos hδ_pos)
  refine ⟨k, ?_⟩
  have hmono :
      Filter.atTop.liminf (fun x : ℕ ↦ (((Nat.count (· ∈ Ws54Set ε' k) x : ℝ) / (x : ℝ)) : EReal)) ≤
        Filter.atTop.liminf (fun x : ℕ ↦ (((Nat.count (· ∈ Ws54Set ε k) x : ℝ) / (x : ℝ)) : EReal)) :=
    liminf_density_mono (Ws54Set_mono hε'_le)
  have h1sub : (1 - η : EReal) ≤ ((1 - δ : ℝ) : EReal) := one_sub_ereal_le hη hδ_lt
  refine le_trans h1sub (le_trans ?_ hmono)
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  set J₀ : ℕ := X₀
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 ^ J₀ : ℝ) / (δ / 2))
  set X₁ : ℕ := max (2 ^ J₀) N
  refine Filter.eventually_atTop.mpr ⟨X₁, fun x hx ↦ ?_⟩
  have hx_ge_pow : 2 ^ J₀ ≤ x := le_trans (le_max_left _ _) hx
  have hx_ge_N : N ≤ x := le_trans (le_max_right _ _) hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Nat.two_pow_pos J₀) hx_ge_pow
  have hx_pos_real : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx_pos
  set m : ℕ := Nat.log 2 x
  have hpow_le_x : 2 ^ m ≤ x := Nat.pow_log_le_self 2 (Nat.ne_of_gt hx_pos)
  set BadRange : Finset ℕ := (Finset.range x).filter (fun n ↦ n ∉ Ws54Set ε' k)
  have hsub : BadRange ⊆
      Finset.range (2 ^ J₀) ∪ (Finset.Icc J₀ m).biUnion (fun j ↦ BadDyadic (2 ^ j) k ε') := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨hn_lt, hn_not⟩ := hn
    rw [Finset.mem_union]
    by_cases hsmall : n < 2 ^ J₀
    · exact Or.inl (Finset.mem_range.mpr hsmall)
    · right
      have hn_ge : 2 ^ J₀ ≤ n := le_of_not_gt hsmall
      have hn_pos : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos J₀) hn_ge
      set j : ℕ := Nat.log 2 n
      rw [Finset.mem_biUnion]
      refine ⟨j, Finset.mem_Icc.mpr ⟨Nat.le_log_of_pow_le (by norm_num) hn_ge,
        Nat.log_mono_right (le_of_lt hn_lt)⟩, ?_⟩
      have hn_Ico : n ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j) := by
        rw [Finset.mem_Ico]
        refine ⟨Nat.pow_log_le_self 2 (Nat.ne_of_gt hn_pos), ?_⟩
        have hlt : n < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
        simpa [pow_succ'] using hlt
      exact not_mem_Ws54Set_imp_mem_BadDyadic (by linarith) Nat.one_le_two_pow hn_Ico hn_not
  have hcard_nat : #BadRange ≤ 2 ^ J₀ + ∑ j ∈ Finset.Icc J₀ m, #(BadDyadic (2 ^ j) k ε') := by
    calc #BadRange
        ≤ #(Finset.range (2 ^ J₀) ∪ (Finset.Icc J₀ m).biUnion (fun j ↦ BadDyadic (2 ^ j) k ε')) :=
          Finset.card_le_card hsub
      _ ≤ #(Finset.range (2 ^ J₀)) + #((Finset.Icc J₀ m).biUnion (fun j ↦ BadDyadic (2 ^ j) k ε')) :=
          Finset.card_union_le _ _
      _ ≤ 2 ^ J₀ + ∑ j ∈ Finset.Icc J₀ m, #(BadDyadic (2 ^ j) k ε') := by
          rw [Finset.card_range]
          exact Nat.add_le_add_left Finset.card_biUnion_le _
  have hsum_dyadic :
      ∑ j ∈ Finset.Icc J₀ m, (#(BadDyadic (2 ^ j) k ε') : ℝ) ≤ (δ / 2) * (x : ℝ) := by
    have hterm : ∀ j ∈ Finset.Icc J₀ m,
        (#(BadDyadic (2 ^ j) k ε') : ℝ) ≤ ((δ / 2) / 2) * ((2 ^ j : ℕ) : ℝ) := by
      intro j hj
      have hj_ge : J₀ ≤ j := (Finset.mem_Icc.mp hj).1
      have hX_ge : X₀ ≤ 2 ^ j :=
        le_trans (le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) hj_ge)
      exact hX₀ (2 ^ j) hX_ge
    have hsum_pow_nat : ∑ j ∈ Finset.Icc J₀ m, 2 ^ j ≤ 2 * 2 ^ m := by
      have hsub_Icc : Finset.Icc J₀ m ⊆ Finset.range (m + 1) := by
        intro j hj
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
      exact le_trans (Finset.sum_le_sum_of_subset hsub_Icc) (sum_two_pow_le m)
    have hsum_pow_real : ∑ j ∈ Finset.Icc J₀ m, ((2 ^ j : ℕ) : ℝ) ≤ 2 * (x : ℝ) := by
      calc ∑ j ∈ Finset.Icc J₀ m, ((2 ^ j : ℕ) : ℝ)
          = ((∑ j ∈ Finset.Icc J₀ m, 2 ^ j : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ ((2 * 2 ^ m : ℕ) : ℝ) := by exact_mod_cast hsum_pow_nat
        _ = 2 * ((2 ^ m : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ 2 * (x : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact_mod_cast hpow_le_x
    calc ∑ j ∈ Finset.Icc J₀ m, (#(BadDyadic (2 ^ j) k ε') : ℝ)
        ≤ ∑ j ∈ Finset.Icc J₀ m, ((δ / 2) / 2) * ((2 ^ j : ℕ) : ℝ) :=
          Finset.sum_le_sum hterm
      _ = ((δ / 2) / 2) * ∑ j ∈ Finset.Icc J₀ m, ((2 ^ j : ℕ) : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ ((δ / 2) / 2) * (2 * (x : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_pow_real (by positivity)
      _ = (δ / 2) * (x : ℝ) := by ring
  have hsmall_term : ((2 ^ J₀ : ℕ) : ℝ) ≤ (δ / 2) * (x : ℝ) := by
    have h1 : (2 ^ J₀ : ℝ) < (δ / 2) * (N : ℝ) := by
      rw [div_lt_iff₀ (half_pos hδ_pos)] at hN
      linarith
    have h2 : (N : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx_ge_N
    have h3 : (δ / 2) * (N : ℝ) ≤ (δ / 2) * (x : ℝ) :=
      mul_le_mul_of_nonneg_left h2 (le_of_lt (half_pos hδ_pos))
    have hcast : ((2 ^ J₀ : ℕ) : ℝ) = (2 ^ J₀ : ℝ) := by push_cast; rfl
    rw [hcast]
    exact le_trans (le_of_lt h1) h3
  have hbad_real : (#BadRange : ℝ) ≤ δ * (x : ℝ) := by
    calc (#BadRange : ℝ)
        ≤ ((2 ^ J₀ + ∑ j ∈ Finset.Icc J₀ m, #(BadDyadic (2 ^ j) k ε') : ℕ) : ℝ) := by
          exact_mod_cast hcard_nat
      _ = ((2 ^ J₀ : ℕ) : ℝ) + ∑ j ∈ Finset.Icc J₀ m, (#(BadDyadic (2 ^ j) k ε') : ℝ) := by
          push_cast; rfl
      _ ≤ (δ / 2) * (x : ℝ) + (δ / 2) * (x : ℝ) := add_le_add hsmall_term hsum_dyadic
      _ = δ * (x : ℝ) := by ring
  have hcount_add : Nat.count (· ∈ Ws54Set ε' k) x + #BadRange = x := by
    rw [Nat.count_eq_card_filter_range]
    have hdisj : Disjoint ((Finset.range x).filter (fun n ↦ n ∈ Ws54Set ε' k)) BadRange := by
      rw [Finset.disjoint_filter]
      intro n _ h1 h2
      exact h2 h1
    have hunion :
        ((Finset.range x).filter (fun n ↦ n ∈ Ws54Set ε' k)) ∪ BadRange = Finset.range x := by
      ext n
      simp only [BadRange, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  have hcount_real : (1 - δ) * (x : ℝ) ≤ (Nat.count (· ∈ Ws54Set ε' k) x : ℝ) := by
    have hadd_real : (Nat.count (· ∈ Ws54Set ε' k) x : ℝ) + (#BadRange : ℝ) = (x : ℝ) := by
      exact_mod_cast hcount_add
    linarith
  rw [← EReal.coe_div, EReal.coe_le_coe_iff, le_div_iff₀ hx_pos_real]
  exact hcount_real

end Ws54
end
end

/-! ### Upstream module `Erdos1201/Ws54MVT.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-!
# WS54 Mean Value Theorem & Gallagher Sobolev Lemma for Dirichlet Polynomials
-/

namespace Ws54

/-- Dirichlet polynomial $\sum_{n \in [1, N]} a(n) n^{-it}$. -/
noncomputable def dirPoly (a : ℕ → ℂ) (N : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, a n * Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))

/-- A finite set of real numbers is 1-well-spaced if distinct elements are at distance $\ge 1$. -/
def WellSpaced (W : Finset ℝ) : Prop :=
  ∀ t₁ ∈ W, ∀ t₂ ∈ W, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|

/- Section 1: Continuous Mean Value Theorem via Fejér Triangle Kernel -/

private lemma continuous_dirPoly (a : ℕ → ℂ) (N : ℕ) : Continuous (dirPoly a N) := by
  unfold dirPoly
  refine continuous_finsetSum _ fun n _ ↦ ?_
  refine continuous_const.mul (Complex.continuous_exp.comp ?_)
  exact ((Complex.continuous_ofReal.neg.mul continuous_const).mul continuous_const)

private lemma norm_dirPoly_sq (a : ℕ → ℂ) (N : ℕ) (t : ℝ) :
    ‖dirPoly a N t‖ ^ 2 =
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        ((a m * starRingEnd ℂ (a n)).re *
            Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t) -
          (a m * starRingEnd ℂ (a n)).im *
            Real.sin ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t)) := by
  have hsq : ‖dirPoly a N t‖ ^ 2 = (dirPoly a N t * starRingEnd ℂ (dirPoly a N t)).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hsq]
  unfold dirPoly
  rw [map_sum, Finset.sum_mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hexp :
      a m * Complex.exp (-(t : ℂ) * Complex.I * (Real.log (m : ℝ) : ℂ)) *
        starRingEnd ℂ (a n * Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))) =
      (a m * starRingEnd ℂ (a n)) *
        Complex.exp ((((Real.log (n : ℝ) - Real.log (m : ℝ)) * t : ℝ) : ℂ) * Complex.I) := by
    rw [map_mul, ← Complex.exp_conj]
    have hconj :
        starRingEnd ℂ (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)) =
          (t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ) := by
      simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hconj]
    have hmul :
        a m * Complex.exp (-(t : ℂ) * Complex.I * (Real.log (m : ℝ) : ℂ)) *
          (starRingEnd ℂ (a n) * Complex.exp ((t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))) =
        (a m * starRingEnd ℂ (a n)) *
          (Complex.exp (-(t : ℂ) * Complex.I * (Real.log (m : ℝ) : ℂ)) *
            Complex.exp ((t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))) := by ring
    rw [hmul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add, sub_zero]

private lemma integral_odd_symm {f : ℝ → ℝ} (L : ℝ) (hodd : ∀ t, f (-t) = -f t) :
    ∫ t in (-L)..L, f t = 0 := by
  have h1 : ∫ t in (-L)..L, f (-t) = ∫ t in (-L)..L, f t := by
    have h := intervalIntegral.integral_comp_neg (a := -L) (b := L) f
    simp only [neg_neg] at h
    exact h
  have h2 : ∫ t in (-L)..L, f (-t) = -(∫ t in (-L)..L, f t) := by
    simp_rw [hodd]
    exact intervalIntegral.integral_neg
  linarith

private lemma integral_even_symm {f : ℝ → ℝ} (L : ℝ)
    (heven : ∀ t, f (-t) = f t) (hcont : Continuous f) :
    ∫ t in (-L)..L, f t = 2 * ∫ t in (0 : ℝ)..L, f t := by
  have hsplit : (∫ t in (-L)..(0 : ℝ), f t) + (∫ t in (0 : ℝ)..L, f t) = ∫ t in (-L)..L, f t :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  have hneg : ∫ t in (-L)..(0 : ℝ), f t = ∫ t in (0 : ℝ)..L, f t := by
    have h := intervalIntegral.integral_comp_neg (a := -L) (b := (0 : ℝ)) f
    simp only [neg_zero, neg_neg, heven] at h
    exact h
  linarith

private lemma fejer_sin_integral_zero (L α : ℝ) :
    ∫ t in (-L)..L, (1 - |t| / L) * Real.sin (α * t) = 0 := by
  refine integral_odd_symm L fun t ↦ ?_
  simp [abs_neg, Real.sin_neg]

private lemma fejer_cos_integral_zero (L : ℝ) (hL : 0 < L) :
    ∫ t in (-L)..L, (1 - |t| / L) * Real.cos (0 * t) = L := by
  have hcont : Continuous (fun t : ℝ ↦ (1 - |t| / L) * Real.cos (0 * t)) :=
    (continuous_const.sub (continuous_abs.div_const L)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  rw [integral_even_symm L (fun t ↦ by simp [abs_neg]) hcont]
  have hcongr :
      ∫ t in (0 : ℝ)..L, (1 - |t| / L) * Real.cos (0 * t) =
        ∫ t in (0 : ℝ)..L, (1 - t / L) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hL.le] at ht
    simp [abs_of_nonneg ht.1]
  rw [hcongr]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / (2 * L)) (1 - t / L) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ x) 1 t := hasDerivAt_id t
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / (2 * L)) ((2 * t) / (2 * L)) t :=
      h2.div_const (2 * L)
    refine (h1.fun_sub h3).congr_deriv ?_
    field_simp [hL.ne']
  have hint : IntervalIntegrable (fun t : ℝ ↦ 1 - t / L) MeasureTheory.volume 0 L :=
    (continuous_const.sub (continuous_id.div_const L)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  field_simp [hL.ne']
  ring

private lemma fejer_cos_integral_ne (L α : ℝ) (hL : 0 < L) (hα : α ≠ 0) :
    ∫ t in (-L)..L, (1 - |t| / L) * Real.cos (α * t) =
      2 * (1 - Real.cos (α * L)) / (L * α ^ 2) := by
  have hcont : Continuous (fun t : ℝ ↦ (1 - |t| / L) * Real.cos (α * t)) :=
    (continuous_const.sub (continuous_abs.div_const L)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  rw [integral_even_symm L (fun t ↦ by simp [abs_neg, Real.cos_neg]) hcont]
  have hcongr :
      ∫ t in (0 : ℝ)..L, (1 - |t| / L) * Real.cos (α * t) =
        ∫ t in (0 : ℝ)..L, (1 - t / L) * Real.cos (α * t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hL.le] at ht
    simp [abs_of_nonneg ht.1]
  rw [hcongr]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt
        (fun x : ℝ ↦ (1 - x / L) * (Real.sin (α * x) / α) - Real.cos (α * x) / (L * α ^ 2))
        ((1 - t / L) * Real.cos (α * t)) t := by
    intro t _
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 - x / L) (-(1 / L)) t := by
      refine ((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).div_const L)).congr_deriv ?_
      ring
    have hαt : HasDerivAt (fun x : ℝ ↦ α * x) α t := by
      simpa using ((hasDerivAt_id t).const_mul α)
    have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin (α * x) / α) (Real.cos (α * t)) t := by
      refine ((hαt.sin).div_const α).congr_deriv ?_
      exact mul_div_cancel_right₀ (Real.cos (α * t)) hα
    have hcos : HasDerivAt (fun x : ℝ ↦ Real.cos (α * x) / (L * α ^ 2))
        (-Real.sin (α * t) * α / (L * α ^ 2)) t :=
      (hαt.cos).div_const (L * α ^ 2)
    refine ((hlin.fun_mul hsin).fun_sub hcos).congr_deriv ?_
    field_simp [hL.ne', hα]
    ring
  have hint :
      IntervalIntegrable (fun t : ℝ ↦ (1 - t / L) * Real.cos (α * t)) MeasureTheory.volume 0 L :=
    ((continuous_const.sub (continuous_id.div_const L)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_zero, Real.sin_zero, Real.cos_zero, zero_div, sub_zero, div_self hL.ne',
    sub_self, zero_mul]
  field_simp [hL.ne', hα]
  ring

private lemma abs_log_sub_ge {N m n : ℕ}
    (hm : m ∈ Finset.Icc 1 N) (hn : n ∈ Finset.Icc 1 N) :
    |(n : ℝ) - (m : ℝ)| / (N : ℝ) ≤ |Real.log (n : ℝ) - Real.log (m : ℝ)| := by
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
  have hmpos : (0 : ℝ) < m := by positivity
  have hnpos : (0 : ℝ) < n := by positivity
  have hNpos : (0 : ℝ) < N := by
    have : 1 ≤ N := le_trans hm1 hmN
    positivity
  have hlog_ge : ∀ {a b : ℝ}, 0 < a → a ≤ b → b ≤ (N : ℝ) →
      (b - a) / (N : ℝ) ≤ Real.log b - Real.log a := by
    intro a b ha hab hbN
    have hb : 0 < b := lt_of_lt_of_le ha hab
    have h1 : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
    have h2 : Real.log (a / b) = Real.log a - Real.log b := Real.log_div ha.ne' hb.ne'
    have h3 : (b - a) / b ≤ Real.log b - Real.log a := by
      have : 1 - a / b = (b - a) / b := by field_simp [hb.ne']
      linarith
    have h4 : (b - a) / (N : ℝ) ≤ (b - a) / b :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hab) hb hbN
    linarith
  rcases le_total (m : ℝ) (n : ℝ) with hmn | hnm
  · have hstep := hlog_ge hmpos hmn (by exact_mod_cast hnN)
    rw [abs_of_nonneg (sub_nonneg.mpr hmn),
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hmpos hmn))]
    exact hstep
  · have hstep := hlog_ge hnpos hnm (by exact_mod_cast hmN)
    rw [abs_sub_comm (n : ℝ) (m : ℝ), abs_sub_comm (Real.log (n : ℝ)) (Real.log (m : ℝ)),
      abs_of_nonneg (sub_nonneg.mpr hnm),
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hnpos hnm))]
    exact hstep

private lemma sum_inv_sq_Icc_le (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  · have haux : ∀ m : ℕ, 1 ≤ m →
        ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 - 1 / (m : ℝ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
        rw [hsplit, Finset.sum_insert hnotmem]
        have hmpos : (0 : ℝ) < m := by positivity
        have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hdiff : (1 : ℝ) / ((m : ℝ) + 1) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) := by
          have : 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) = 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
            field_simp [hmpos.ne', hm1pos.ne']
            ring
          rw [this]
          apply one_div_le_one_div_of_le (mul_pos hmpos hm1pos)
          nlinarith
        push_cast
        linarith
    have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM
    have hMpos : (0 : ℝ) < M := by positivity
    have hle := haux M hM1
    have : 0 ≤ (1 : ℝ) / (M : ℝ) := by positivity
    linarith

private lemma sum_inv_sub_sq_erase_le (N m : ℕ) :
    ∑ n ∈ (Finset.Icc 1 N).erase m, (1 : ℝ) / ((n : ℝ) - (m : ℝ)) ^ 2 ≤ 4 := by
  have hsplit :
      (Finset.Icc 1 N).erase m =
        ((Finset.Icc 1 N).filter (· < m)) ∪ ((Finset.Icc 1 N).filter (m < ·)) := by
    ext n
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_filter]
    omega
  have hdisj : Disjoint ((Finset.Icc 1 N).filter (· < m)) ((Finset.Icc 1 N).filter (m < ·)) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hleft :
      ∑ n ∈ (Finset.Icc 1 N).filter (· < m), (1 : ℝ) / ((n : ℝ) - (m : ℝ)) ^ 2 ≤ 2 := by
    have hinj : Set.InjOn (fun n : ℕ ↦ m - n) ((Finset.Icc 1 N).filter (· < m) : Set ℕ) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hx hy
      dsimp only at hxy
      omega
    have hmaps :
        Set.MapsTo (fun n : ℕ ↦ m - n)
          ((Finset.Icc 1 N).filter (· < m) : Set ℕ) (Finset.Icc 1 m : Set ℕ) := by
      intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
      omega
    have hle :
        ∑ n ∈ (Finset.Icc 1 N).filter (· < m), (1 : ℝ) / ((n : ℝ) - (m : ℝ)) ^ 2 ≤
          ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ^ 2 := by
      calc
        ∑ n ∈ (Finset.Icc 1 N).filter (· < m), (1 : ℝ) / ((n : ℝ) - (m : ℝ)) ^ 2
            = ∑ n ∈ (Finset.Icc 1 N).filter (· < m), (1 : ℝ) / ((m - n : ℕ) : ℝ) ^ 2 := by
              refine Finset.sum_congr rfl fun n hn ↦ ?_
              have hlt : n < m := (Finset.mem_filter.mp hn).2
              rw [Nat.cast_sub hlt.le]
              ring
        _ = ∑ k ∈ ((Finset.Icc 1 N).filter (· < m)).image (fun n ↦ m - n),
              (1 : ℝ) / (k : ℝ) ^ 2 := by
              rw [Finset.sum_image (fun x hx y hy hxy ↦ hinj hx hy hxy)]
        _ ≤ ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ^ 2 := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
              intro k hk
              rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
              exact hmaps hn
    exact le_trans hle (sum_inv_sq_Icc_le m)
  have hright :
      ∑ n ∈ (Finset.Icc 1 N).filter (m < ·), (1 : ℝ) / ((n : ℝ) - (m : ℝ)) ^ 2 ≤ 2 := by
    have hinj : Set.InjOn (fun n : ℕ ↦ n - m) ((Finset.Icc 1 N).filter (m < ·) : Set ℕ) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hx hy
      dsimp only at hxy
      omega
    have hmaps :
        Set.MapsTo (fun n : ℕ ↦ n - m)
          ((Finset.Icc 1 N).filter (m < ·) : Set ℕ) (Finset.Icc 1 N : Set ℕ) := by
      intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
      omega
    have hle :
        ∑ n ∈ (Finset.Icc 1 N).filter (m < ·), (1 : ℝ) / ((n : ℝ) - (m : ℝ)) ^ 2 ≤
          ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2 := by
      calc
        ∑ n ∈ (Finset.Icc 1 N).filter (m < ·), (1 : ℝ) / ((n : ℝ) - (m : ℝ)) ^ 2
            = ∑ n ∈ (Finset.Icc 1 N).filter (m < ·), (1 : ℝ) / ((n - m : ℕ) : ℝ) ^ 2 := by
              refine Finset.sum_congr rfl fun n hn ↦ ?_
              have hlt : m < n := (Finset.mem_filter.mp hn).2
              rw [Nat.cast_sub hlt.le]
        _ = ∑ k ∈ ((Finset.Icc 1 N).filter (m < ·)).image (fun n ↦ n - m),
              (1 : ℝ) / (k : ℝ) ^ 2 := by
              rw [Finset.sum_image (fun x hx y hy hxy ↦ hinj hx hy hxy)]
        _ ≤ ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2 := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
              intro k hk
              rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
              exact hmaps hn
    exact le_trans hle (sum_inv_sq_Icc_le N)
  linarith

/-- Continuous Mean Value Theorem for Dirichlet polynomials via the elementary Fejér
triangle kernel. -/
theorem dirichlet_mvt :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (N : ℕ) (a : ℕ → ℂ), 0 < T → 1 ≤ N →
      ∫ t in (-T)..T, ‖dirPoly a N t‖ ^ 2 ≤
        C * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  refine ⟨20, by norm_num, fun T N a hT hN ↦ ?_⟩
  set T' : ℝ := max T (N : ℝ)
  have hT_le_T' : T ≤ T' := le_max_left T (N : ℝ)
  have hN_le_T' : (N : ℝ) ≤ T' := le_max_right T (N : ℝ)
  have hT'_pos : 0 < T' := lt_of_lt_of_le hT hT_le_T'
  have hN_pos : (0 : ℝ) < N := by positivity
  have hT'_le_sum : T' ≤ T + (N : ℝ) := max_le (by linarith) (by linarith)
  set L : ℝ := 2 * T'
  have hL_pos : 0 < L := by positivity
  have hcontD : Continuous (fun t : ℝ ↦ ‖dirPoly a N t‖ ^ 2) :=
    ((continuous_dirPoly a N).norm).pow 2
  have hcontW : Continuous (fun t : ℝ ↦ (1 - |t| / L) * ‖dirPoly a N t‖ ^ 2) :=
    (continuous_const.sub (continuous_abs.div_const L)).mul hcontD
  -- Step 1: Compare ∫_{-T}^T ‖D‖^2 to 2 * ∫_{-L}^L (1 - |t|/L) ‖D‖^2
  have hstep1 :
      ∫ t in (-T)..T, ‖dirPoly a N t‖ ^ 2 ≤
        2 * ∫ t in (-L)..L, (1 - |t| / L) * ‖dirPoly a N t‖ ^ 2 := by
    have hmono1 :
        ∫ t in (-T)..T, ‖dirPoly a N t‖ ^ 2 ≤
          ∫ t in (-T)..T, 2 * ((1 - |t| / L) * ‖dirPoly a N t‖ ^ 2) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (hcontD.intervalIntegrable _ _) ((continuous_const.mul hcontW).intervalIntegrable _ _) ?_
      intro t ht
      have habs : |t| ≤ T := abs_le.mpr ⟨ht.1, ht.2⟩
      have hdiv : |t| / L ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hL_pos (by norm_num : (0 : ℝ) < 2)]
        dsimp only [L]
        linarith
      have hsq : 0 ≤ ‖dirPoly a N t‖ ^ 2 := sq_nonneg _
      nlinarith
    have hnonnegW : ∀ t ∈ Set.Icc (-L) L, 0 ≤ (1 - |t| / L) * ‖dirPoly a N t‖ ^ 2 := by
      intro t ht
      have habs : |t| ≤ L := abs_le.mpr ⟨ht.1, ht.2⟩
      have hw : 0 ≤ 1 - |t| / L := by
        have : |t| / L ≤ 1 := (div_le_one hL_pos).mpr habs
        linarith
      exact mul_nonneg hw (sq_nonneg _)
    have hsplit1 :
        (∫ t in (-L)..(-T), (1 - |t| / L) * ‖dirPoly a N t‖ ^ 2) +
          (∫ t in (-T)..T, (1 - |t| / L) * ‖dirPoly a N t‖ ^ 2) =
        ∫ t in (-L)..T, (1 - |t| / L) * ‖dirPoly a N t‖ ^ 2 :=
      intervalIntegral.integral_add_adjacent_intervals
        (hcontW.intervalIntegrable _ _) (hcontW.intervalIntegrable _ _)
    have hsplit2 :
        (∫ t in (-L)..T, (1 - |t| / L) * ‖dirPoly a N t‖ ^ 2) +
          (∫ t in T..L, (1 - |t| / L) * ‖dirPoly a N t‖ ^ 2) =
        ∫ t in (-L)..L, (1 - |t| / L) * ‖dirPoly a N t‖ ^ 2 :=
      intervalIntegral.integral_add_adjacent_intervals
        (hcontW.intervalIntegrable _ _) (hcontW.intervalIntegrable _ _)
    have hleft_nn : 0 ≤ ∫ t in (-L)..(-T), (1 - |t| / L) * ‖dirPoly a N t‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by dsimp only [L]; linarith) fun t ht ↦
        hnonnegW t ⟨ht.1, by dsimp only [L] at *; linarith [ht.2]⟩
    have hright_nn : 0 ≤ ∫ t in T..L, (1 - |t| / L) * ‖dirPoly a N t‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by dsimp only [L]; linarith) fun t ht ↦
        hnonnegW t ⟨by dsimp only [L] at *; linarith [ht.1], ht.2⟩
    have hmono2 :
        ∫ t in (-T)..T, (1 - |t| / L) * ‖dirPoly a N t‖ ^ 2 ≤
          ∫ t in (-L)..L, (1 - |t| / L) * ‖dirPoly a N t‖ ^ 2 := by
      linarith
    rw [intervalIntegral.integral_const_mul] at hmono1
    linarith
  -- Step 2: Expand weighted integral into double sum over m, n ∈ Icc 1 N
  have hexpand :
      ∫ t in (-L)..L, (1 - |t| / L) * ‖dirPoly a N t‖ ^ 2 =
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          (a m * starRingEnd ℂ (a n)).re *
            ∫ t in (-L)..L, (1 - |t| / L) *
              Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t) := by
    have hfn :
        (fun t : ℝ ↦ (1 - |t| / L) * ‖dirPoly a N t‖ ^ 2) =
          fun t : ℝ ↦ ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            ((a m * starRingEnd ℂ (a n)).re *
                ((1 - |t| / L) * Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t)) -
              (a m * starRingEnd ℂ (a n)).im *
                ((1 - |t| / L) * Real.sin ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t))) := by
      ext t
      rw [norm_dirPoly_sq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    rw [hfn]
    have hterm_cont : ∀ m n : ℕ,
        Continuous (fun t : ℝ ↦
          (a m * starRingEnd ℂ (a n)).re *
              ((1 - |t| / L) * Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t)) -
            (a m * starRingEnd ℂ (a n)).im *
              ((1 - |t| / L) * Real.sin ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t))) := by
      intro m n
      have hw : Continuous (fun t : ℝ ↦ 1 - |t| / L) :=
        continuous_const.sub (continuous_abs.div_const L)
      exact (continuous_const.mul (hw.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)))).sub
        (continuous_const.mul (hw.mul (Real.continuous_sin.comp
          (continuous_const.mul continuous_id))))
    rw [intervalIntegral.integral_finsetSum fun m _ ↦
      (continuous_finsetSum _ fun n _ ↦ hterm_cont m n).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun n _ ↦ (hterm_cont m n).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hw : Continuous (fun t : ℝ ↦ 1 - |t| / L) :=
      continuous_const.sub (continuous_abs.div_const L)
    have hcos_int :
        IntervalIntegrable
          (fun t : ℝ ↦ (a m * starRingEnd ℂ (a n)).re *
            ((1 - |t| / L) * Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t)))
          MeasureTheory.volume (-L) L :=
      (continuous_const.mul (hw.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    have hsin_int :
        IntervalIntegrable
          (fun t : ℝ ↦ (a m * starRingEnd ℂ (a n)).im *
            ((1 - |t| / L) * Real.sin ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t)))
          MeasureTheory.volume (-L) L :=
      (continuous_const.mul (hw.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hcos_int hsin_int,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      fejer_sin_integral_zero, mul_zero, sub_zero]
  -- Step 3: Split diagonal and off-diagonal terms and bound each
  have hdiag_off :
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        (a m * starRingEnd ℂ (a n)).re *
          ∫ t in (-L)..L, (1 - |t| / L) *
            Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t) ≤
        L * (∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2) +
          (8 * (N : ℝ) ^ 2 / T') * (∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2) := by
    have hsplit_diag :
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          (a m * starRingEnd ℂ (a n)).re *
            ∫ t in (-L)..L, (1 - |t| / L) *
              Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t) =
          L * (∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2) +
          ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).erase m,
            (a m * starRingEnd ℂ (a n)).re *
              ∫ t in (-L)..L, (1 - |t| / L) *
                Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [← Finset.add_sum_erase _ _ hm]
      congr 1
      rw [sub_self, fejer_cos_integral_zero L hL_pos, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq, mul_comm]
    rw [hsplit_diag]
    apply add_le_add le_rfl
    -- Bound each off-diagonal term
    have hoff_term : ∀ m ∈ Finset.Icc 1 N, ∀ n ∈ (Finset.Icc 1 N).erase m,
        (a m * starRingEnd ℂ (a n)).re *
            ∫ t in (-L)..L, (1 - |t| / L) *
              Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t) ≤
          ((N : ℝ) ^ 2 / T') *
            ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / ((n : ℝ) - (m : ℝ)) ^ 2) := by
      intro m hm n hn
      have hne : n ≠ m := (Finset.mem_erase.mp hn).1
      have hnIcc : n ∈ Finset.Icc 1 N := (Finset.mem_erase.mp hn).2
      have hsub_ne : (n : ℝ) - (m : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
      have hlog_ge : |(n : ℝ) - (m : ℝ)| / (N : ℝ) ≤ |Real.log (n : ℝ) - Real.log (m : ℝ)| :=
        abs_log_sub_ge hm hnIcc
      have hlog_pos : 0 < |Real.log (n : ℝ) - Real.log (m : ℝ)| :=
        lt_of_lt_of_le (div_pos (abs_pos.mpr hsub_ne) hN_pos) hlog_ge
      have hα_ne : Real.log (n : ℝ) - Real.log (m : ℝ) ≠ 0 := abs_pos.mp hlog_pos
      rw [fejer_cos_integral_ne L (Real.log (n : ℝ) - Real.log (m : ℝ)) hL_pos hα_ne]
      have hK_nn :
          0 ≤ 2 * (1 - Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * L)) /
            (L * (Real.log (n : ℝ) - Real.log (m : ℝ)) ^ 2) := by
        apply div_nonneg
        · have := Real.cos_le_one ((Real.log (n : ℝ) - Real.log (m : ℝ)) * L)
          linarith
        · positivity
      have hK_le :
          2 * (1 - Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * L)) /
            (L * (Real.log (n : ℝ) - Real.log (m : ℝ)) ^ 2) ≤
          2 * (N : ℝ) ^ 2 / (T' * ((n : ℝ) - (m : ℝ)) ^ 2) := by
        have hcos : 1 - Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * L) ≤ 2 := by
          have := Real.neg_one_le_cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * L)
          linarith
        have hsq_ge : ((n : ℝ) - (m : ℝ)) ^ 2 / (N : ℝ) ^ 2 ≤
            (Real.log (n : ℝ) - Real.log (m : ℝ)) ^ 2 := by
          have h := pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hN_pos.le) hlog_ge 2
          simpa [div_pow, sq_abs] using h
        calc
          2 * (1 - Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * L)) /
              (L * (Real.log (n : ℝ) - Real.log (m : ℝ)) ^ 2)
              ≤ 2 * 2 / (L * (Real.log (n : ℝ) - Real.log (m : ℝ)) ^ 2) := by
                apply div_le_div_of_nonneg_right (by linarith) (by positivity)
          _ ≤ 2 * 2 / (L * (((n : ℝ) - (m : ℝ)) ^ 2 / (N : ℝ) ^ 2)) := by
                apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
                exact mul_le_mul_of_nonneg_left hsq_ge hL_pos.le
          _ = 2 * (N : ℝ) ^ 2 / (T' * ((n : ℝ) - (m : ℝ)) ^ 2) := by
                dsimp only [L]
                field_simp [hT'_pos.ne', hsub_ne, hN_pos.ne']
      have hre_le : (a m * starRingEnd ℂ (a n)).re ≤ ‖a m‖ * ‖a n‖ := by
        calc
          (a m * starRingEnd ℂ (a n)).re ≤ ‖a m * starRingEnd ℂ (a n)‖ :=
            Complex.re_le_norm _
          _ = ‖a m‖ * ‖a n‖ := by simp
      have hamgm : 2 * (‖a m‖ * ‖a n‖) ≤ ‖a m‖ ^ 2 + ‖a n‖ ^ 2 := by
        nlinarith [sq_nonneg (‖a m‖ - ‖a n‖)]
      calc
        (a m * starRingEnd ℂ (a n)).re *
            (2 * (1 - Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * L)) /
              (L * (Real.log (n : ℝ) - Real.log (m : ℝ)) ^ 2))
            ≤ (‖a m‖ * ‖a n‖) *
              (2 * (1 - Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * L)) /
                (L * (Real.log (n : ℝ) - Real.log (m : ℝ)) ^ 2)) :=
              mul_le_mul_of_nonneg_right hre_le hK_nn
        _ ≤ (‖a m‖ * ‖a n‖) * (2 * (N : ℝ) ^ 2 / (T' * ((n : ℝ) - (m : ℝ)) ^ 2)) :=
              mul_le_mul_of_nonneg_left hK_le (by positivity)
        _ = ((N : ℝ) ^ 2 / T') * ((2 * (‖a m‖ * ‖a n‖)) / ((n : ℝ) - (m : ℝ)) ^ 2) := by
              field_simp [hT'_pos.ne', hsub_ne]
        _ ≤ ((N : ℝ) ^ 2 / T') * ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / ((n : ℝ) - (m : ℝ)) ^ 2) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact div_le_div_of_nonneg_right hamgm (sq_nonneg _)
    -- Sum off-diagonal bound over m and n ≠ m
    calc
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).erase m,
          (a m * starRingEnd ℂ (a n)).re *
            ∫ t in (-L)..L, (1 - |t| / L) *
              Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t)
          ≤ ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).erase m,
              ((N : ℝ) ^ 2 / T') *
                ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / ((n : ℝ) - (m : ℝ)) ^ 2) :=
            Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun n hn ↦ hoff_term m hm n hn
      _ = ((N : ℝ) ^ 2 / T') *
            (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).erase m,
              ‖a m‖ ^ 2 / ((n : ℝ) - (m : ℝ)) ^ 2 +
             ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).erase m,
              ‖a n‖ ^ 2 / ((n : ℝ) - (m : ℝ)) ^ 2) := by
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            ring
      _ = ((N : ℝ) ^ 2 / T') *
            (2 * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).erase m,
              ‖a m‖ ^ 2 / ((n : ℝ) - (m : ℝ)) ^ 2) := by
            congr 1
            have hswap :
                ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).erase m,
                  ‖a n‖ ^ 2 / ((n : ℝ) - (m : ℝ)) ^ 2 =
                ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).erase m,
                  ‖a m‖ ^ 2 / ((n : ℝ) - (m : ℝ)) ^ 2 := by
              have hfilter : ∀ f : ℕ → ℕ → ℝ,
                  ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).erase m, f m n =
                    ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, if n = m then 0 else f m n := by
                intro f
                refine Finset.sum_congr rfl fun m hm ↦ ?_
                rw [← Finset.add_sum_erase _ _ hm]
                simp only [↓reduceIte, zero_add]
                refine Finset.sum_congr rfl fun n hn ↦ ?_
                rw [ite_eq_right (Finset.mem_erase.mp hn).1]
              rw [hfilter, hfilter, Finset.sum_comm]
              refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
              by_cases hnm : n = m
              · simp [hnm]
              · have hmn : m ≠ n := Ne.symm hnm
                rw [ite_eq_right hnm, ite_eq_right hmn]
                congr 1
                ring
            rw [hswap, two_mul]
      _ ≤ ((N : ℝ) ^ 2 / T') * (2 * (4 * ∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun m _ ↦ ?_
            calc
              ∑ n ∈ (Finset.Icc 1 N).erase m, ‖a m‖ ^ 2 / ((n : ℝ) - (m : ℝ)) ^ 2
                  = ‖a m‖ ^ 2 *
                      ∑ n ∈ (Finset.Icc 1 N).erase m, (1 : ℝ) / ((n : ℝ) - (m : ℝ)) ^ 2 := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun n _ ↦ ?_
                    ring
              _ ≤ ‖a m‖ ^ 2 * 4 :=
                    mul_le_mul_of_nonneg_left (sum_inv_sub_sq_erase_le N m) (sq_nonneg _)
              _ = 4 * ‖a m‖ ^ 2 := mul_comm _ _
      _ = (8 * (N : ℝ) ^ 2 / T') * ∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2 := by ring
  -- Step 4: Combine all inequalities
  have hS_nn : 0 ≤ ∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hN2_div : (N : ℝ) ^ 2 / T' ≤ (N : ℝ) := by
    rw [div_le_iff₀ hT'_pos]
    nlinarith
  have hfinal_coeff : 2 * (L + 8 * (N : ℝ) ^ 2 / T') ≤ 20 * (T + (N : ℝ)) := by
    have h8 : 8 * (N : ℝ) ^ 2 / T' = 8 * ((N : ℝ) ^ 2 / T') := mul_div_assoc _ _ _
    dsimp only [L]
    linarith
  calc
    ∫ t in (-T)..T, ‖dirPoly a N t‖ ^ 2
        ≤ 2 * ∫ t in (-L)..L, (1 - |t| / L) * ‖dirPoly a N t‖ ^ 2 := hstep1
    _ ≤ 2 * (L * (∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2) +
          (8 * (N : ℝ) ^ 2 / T') * (∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2)) := by
          rw [hexpand]
          exact mul_le_mul_of_nonneg_left hdiag_off (by norm_num)
    _ = (2 * (L + 8 * (N : ℝ) ^ 2 / T')) * ∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2 := by ring
    _ ≤ (20 * (T + (N : ℝ))) * ∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hfinal_coeff hS_nn

/- Section 2: Convenience Wrapper on [0, T] -/

/-- Continuous Mean Value Theorem for Dirichlet polynomials on $[0, T]$. -/
theorem dirichlet_mvt_zero_T :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (N : ℕ) (a : ℕ → ℂ), 0 < T → 1 ≤ N →
      ∫ t in (0 : ℝ)..T, ‖dirPoly a N t‖ ^ 2 ≤
        C * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  obtain ⟨C, hC, hmvt⟩ := dirichlet_mvt
  refine ⟨C, hC, fun T N a hT hN ↦ ?_⟩
  have hcont : Continuous (fun t : ℝ ↦ ‖dirPoly a N t‖ ^ 2) :=
    ((continuous_dirPoly a N).norm).pow 2
  have hsplit :
      (∫ t in (-T)..(0 : ℝ), ‖dirPoly a N t‖ ^ 2) +
        (∫ t in (0 : ℝ)..T, ‖dirPoly a N t‖ ^ 2) =
      ∫ t in (-T)..T, ‖dirPoly a N t‖ ^ 2 :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  have hleft_nn : 0 ≤ ∫ t in (-T)..(0 : ℝ), ‖dirPoly a N t‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
  linarith [hmvt T N a hT hN]

/- Section 3: Gallagher 1D Sobolev Lemma on a Unit Interval -/

private lemma hasDerivAt_norm_sq_complex {F F' : ℝ → ℂ} {t : ℝ}
    (h : HasDerivAt F (F' t) t) :
    HasDerivAt (fun s : ℝ ↦ ‖F s‖ ^ 2) (2 * (F t * starRingEnd ℂ (F' t)).re) t := by
  have hre : HasDerivAt (fun s : ℝ ↦ (F s).re) (F' t).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  have him : HasDerivAt (fun s : ℝ ↦ (F s).im) (F' t).im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
  have hsum :
      HasDerivAt (fun s : ℝ ↦ (F s).re ^ 2 + (F s).im ^ 2)
        (2 * (F t).re * (F' t).re + 2 * (F t).im * (F' t).im) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (F s).re ^ 2) (2 * (F t).re ^ 1 * (F' t).re) t :=
      hre.pow 2
    have h2 : HasDerivAt (fun s : ℝ ↦ (F s).im ^ 2) (2 * (F t).im ^ 1 * (F' t).im) t :=
      him.pow 2
    refine (h1.fun_add h2).congr_deriv ?_
    ring
  have hfn : (fun s : ℝ ↦ ‖F s‖ ^ 2) = fun s : ℝ ↦ (F s).re ^ 2 + (F s).im ^ 2 := by
    ext s
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hfn]
  convert hsum using 1
  simp [Complex.mul_re]
  ring

/-- 1D Sobolev bound (Gallagher's lemma) on a unit interval $[a, a + 1]$. -/
theorem gallagher_sobolev {F F' : ℝ → ℂ} {a t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Icc a (a + 1))
    (hderiv : ∀ t ∈ Set.Icc a (a + 1), HasDerivAt F (F' t) t)
    (hcont : ContinuousOn F' (Set.Icc a (a + 1))) :
    ‖F t₀‖ ^ 2 ≤ 3 * (∫ t in a..(a + 1), ‖F t‖ ^ 2) + ∫ t in a..(a + 1), ‖F' t‖ ^ 2 := by
  have hF_cont : ContinuousOn F (Set.Icc a (a + 1)) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn (fun t : ℝ ↦ 2 * (F t * starRingEnd ℂ (F' t)).re)
      (Set.Icc a (a + 1)) := by
    refine continuousOn_const.mul (Complex.continuous_re.comp_continuousOn ?_)
    exact hF_cont.mul (Complex.continuous_conj.comp_continuousOn hcont)
  have hFsq_cont : ContinuousOn (fun t : ℝ ↦ ‖F t‖ ^ 2) (Set.Icc a (a + 1)) :=
    (continuous_norm.comp_continuousOn hF_cont).pow 2
  have hF'sq_cont : ContinuousOn (fun t : ℝ ↦ ‖F' t‖ ^ 2) (Set.Icc a (a + 1)) :=
    (continuous_norm.comp_continuousOn hcont).pow 2
  have hFsq_int : IntervalIntegrable (fun t : ℝ ↦ ‖F t‖ ^ 2) MeasureTheory.volume a (a + 1) :=
    hFsq_cont.intervalIntegrable_of_Icc (by linarith)
  have hF'sq_int : IntervalIntegrable (fun t : ℝ ↦ ‖F' t‖ ^ 2) MeasureTheory.volume a (a + 1) :=
    hF'sq_cont.intervalIntegrable_of_Icc (by linarith)
  -- Pointwise bound on |g'(u)| ≤ ‖F u‖^2 + ‖F' u‖^2
  have hg_bound : ∀ u : ℝ,
      |2 * (F u * starRingEnd ℂ (F' u)).re| ≤ ‖F u‖ ^ 2 + ‖F' u‖ ^ 2 := by
    intro u
    have hre : |(F u * starRingEnd ℂ (F' u)).re| ≤ ‖F u‖ * ‖F' u‖ := by
      calc
        |(F u * starRingEnd ℂ (F' u)).re| ≤ ‖F u * starRingEnd ℂ (F' u)‖ :=
          Complex.abs_re_le_norm _
        _ = ‖F u‖ * ‖F' u‖ := by simp
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [sq_nonneg (‖F u‖ - ‖F' u‖)]
  -- For every s ∈ [a, a + 1], ‖F t₀‖^2 ≤ ‖F s‖^2 + ∫_a^{a+1} (‖F u‖^2 + ‖F' u‖^2) du
  have hpt : ∀ s ∈ Set.Icc a (a + 1),
      ‖F t₀‖ ^ 2 ≤
        ‖F s‖ ^ 2 + ((∫ u in a..(a + 1), ‖F u‖ ^ 2) + ∫ u in a..(a + 1), ‖F' u‖ ^ 2) := by
    intro s hs
    have hsub_uIcc : Set.uIcc s t₀ ⊆ Set.Icc a (a + 1) :=
      Set.uIcc_subset_Icc hs ht₀
    have hg_int_st :
        IntervalIntegrable (fun u : ℝ ↦ 2 * (F u * starRingEnd ℂ (F' u)).re)
          MeasureTheory.volume s t₀ :=
      (hg_cont.mono hsub_uIcc).intervalIntegrable
    have hftc :
        ∫ u in s..t₀, 2 * (F u * starRingEnd ℂ (F' u)).re = ‖F t₀‖ ^ 2 - ‖F s‖ ^ 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu ↦ hasDerivAt_norm_sq_complex (hderiv u (hsub_uIcc hu))) hg_int_st
    -- Bound |∫_s^{t₀} g'| ≤ ∫_a^{a+1} (‖F‖^2 + ‖F'‖^2)
    have habs_int :
        |∫ u in s..t₀, 2 * (F u * starRingEnd ℂ (F' u)).re| ≤
          (∫ u in a..(a + 1), ‖F u‖ ^ 2) + ∫ u in a..(a + 1), ‖F' u‖ ^ 2 := by
      have hsub_le : ∀ {p q : ℝ}, a ≤ p → p ≤ q → q ≤ a + 1 →
          |∫ u in p..q, 2 * (F u * starRingEnd ℂ (F' u)).re| ≤
            ∫ u in a..(a + 1), (‖F u‖ ^ 2 + ‖F' u‖ ^ 2) := by
        intro p q hap hpq hqa
        have hpq_sub : Set.Icc p q ⊆ Set.Icc a (a + 1) :=
          fun u hu ↦ ⟨le_trans hap hu.1, le_trans hu.2 hqa⟩
        have hg_abs_int :
            IntervalIntegrable (fun u : ℝ ↦ |2 * (F u * starRingEnd ℂ (F' u)).re|)
              MeasureTheory.volume p q :=
          ((continuous_abs.comp_continuousOn (hg_cont.mono hpq_sub))).intervalIntegrable_of_Icc hpq
        have hsum_cont :
            ContinuousOn (fun u : ℝ ↦ ‖F u‖ ^ 2 + ‖F' u‖ ^ 2) (Set.Icc a (a + 1)) :=
          hFsq_cont.add hF'sq_cont
        have h1 :
            |∫ u in p..q, 2 * (F u * starRingEnd ℂ (F' u)).re| ≤
              ∫ u in p..q, |2 * (F u * starRingEnd ℂ (F' u)).re| :=
          intervalIntegral.abs_integral_le_integral_abs hpq
        have h2 :
            ∫ u in p..q, |2 * (F u * starRingEnd ℂ (F' u)).re| ≤
              ∫ u in p..q, (‖F u‖ ^ 2 + ‖F' u‖ ^ 2) :=
          intervalIntegral.integral_mono_on hpq hg_abs_int
            ((hsum_cont.mono hpq_sub).intervalIntegrable_of_Icc hpq) (fun u _ ↦ hg_bound u)
        have h3 :
            ∫ u in p..q, (‖F u‖ ^ 2 + ‖F' u‖ ^ 2) ≤
              ∫ u in a..(a + 1), (‖F u‖ ^ 2 + ‖F' u‖ ^ 2) := by
          have ha_p :
              (∫ u in a..p, (‖F u‖ ^ 2 + ‖F' u‖ ^ 2)) +
                (∫ u in p..q, (‖F u‖ ^ 2 + ‖F' u‖ ^ 2)) =
              ∫ u in a..q, (‖F u‖ ^ 2 + ‖F' u‖ ^ 2) :=
            intervalIntegral.integral_add_adjacent_intervals
              ((hsum_cont.mono (fun u hu ↦ ⟨hu.1, le_trans hu.2 (le_trans hpq hqa)⟩)).intervalIntegrable_of_Icc hap)
              ((hsum_cont.mono hpq_sub).intervalIntegrable_of_Icc hpq)
          have ha_q :
              (∫ u in a..q, (‖F u‖ ^ 2 + ‖F' u‖ ^ 2)) +
                (∫ u in q..(a + 1), (‖F u‖ ^ 2 + ‖F' u‖ ^ 2)) =
              ∫ u in a..(a + 1), (‖F u‖ ^ 2 + ‖F' u‖ ^ 2) :=
            intervalIntegral.integral_add_adjacent_intervals
              ((hsum_cont.mono (fun u hu ↦ ⟨hu.1, le_trans hu.2 hqa⟩)).intervalIntegrable_of_Icc
                (le_trans hap hpq))
              ((hsum_cont.mono (fun u hu ↦ ⟨le_trans (le_trans hap hpq) hu.1, hu.2⟩)).intervalIntegrable_of_Icc hqa)
          have hnn1 : 0 ≤ ∫ u in a..p, (‖F u‖ ^ 2 + ‖F' u‖ ^ 2) :=
            intervalIntegral.integral_nonneg hap fun _ _ ↦ by positivity
          have hnn2 : 0 ≤ ∫ u in q..(a + 1), (‖F u‖ ^ 2 + ‖F' u‖ ^ 2) :=
            intervalIntegral.integral_nonneg hqa fun _ _ ↦ by positivity
          linarith
        exact le_trans h1 (le_trans h2 h3)
      rw [← intervalIntegral.integral_add hFsq_int hF'sq_int]
      rcases le_total s t₀ with hst | hts
      · exact hsub_le hs.1 hst ht₀.2
      · rw [intervalIntegral.integral_symm, abs_neg]
        exact hsub_le ht₀.1 hts hs.2
    have hle_abs : ∫ u in s..t₀, 2 * (F u * starRingEnd ℂ (F' u)).re ≤
        |∫ u in s..t₀, 2 * (F u * starRingEnd ℂ (F' u)).re| := le_abs_self _
    linarith
  -- Integrate s over [a, a + 1]
  have hint_mono :=
    intervalIntegral.integral_mono_on (a := a) (b := a + 1) (by linarith)
      intervalIntegrable_const
      (hFsq_int.add intervalIntegrable_const)
      hpt
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add hFsq_int intervalIntegrable_const,
    intervalIntegral.integral_const] at hint_mono
  simp only [add_sub_cancel_left, smul_eq_mul, one_mul] at hint_mono
  have hFsq_nn : 0 ≤ ∫ t in a..(a + 1), ‖F t‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
  linarith

/- Section 4: Discrete Mean Value Theorem on 1-Well-Spaced Sets -/

private lemma hasDerivAt_dirPoly (a : ℕ → ℂ) (N : ℕ) (t : ℝ) :
    HasDerivAt (dirPoly a N)
      (dirPoly (fun n ↦ -Complex.I * (Real.log (n : ℝ) : ℂ) * a n) N t) t := by
  unfold dirPoly
  have hsum := HasDerivAt.fun_sum (u := Finset.Icc 1 N)
    (A := fun n (s : ℝ) ↦ a n * Complex.exp (-(s : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)))
    (A' := fun n ↦ (-Complex.I * (Real.log (n : ℝ) : ℂ) * a n) *
      Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)))
    fun n _ ↦ by
      have harg :
          HasDerivAt (fun s : ℝ ↦ -(s : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))
            (-(1 : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t :=
          Complex.ofRealCLM.hasDerivAt
        exact ((h1.neg).mul_const Complex.I).mul_const (Real.log (n : ℝ) : ℂ)
      have hexp := harg.cexp
      have hmul := hexp.const_mul (a n)
      exact hmul.congr_deriv (by ring)
  exact hsum

private lemma sum_integral_unit_intervals_le {f : ℝ → ℝ} {W : Finset ℝ} {T : ℝ}
    (hT : 0 ≤ T)
    (hf_cont : Continuous f) (hf_nonneg : ∀ t, 0 ≤ f t)
    (hW : WellSpaced W) (hbound : ∀ t ∈ W, |t| ≤ T) :
    ∑ t₀ ∈ W, ∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), f t ≤
      ∫ t in (-(T + 1))..(T + 1), f t := by
  have hcongr :
      ∑ t₀ ∈ W, ∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), f t =
        ∑ t₀ ∈ W, ∫ t in Set.Ioc (t₀ - 1 / 2) (t₀ + 1 / 2), f t := by
    refine Finset.sum_congr rfl fun t₀ _ ↦ ?_
    exact intervalIntegral.integral_of_le (by linarith)
  rw [hcongr, intervalIntegral.integral_of_le (by linarith)]
  have hdisj :
      (W : Set ℝ).PairwiseDisjoint (fun t₀ : ℝ ↦ Set.Ioc (t₀ - 1 / 2) (t₀ + 1 / 2)) := by
    intro t₁ ht₁ t₂ ht₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    have hsep : 1 ≤ |t₁ - t₂| := hW t₁ ht₁ t₂ ht₂ hne
    rcases le_or_gt t₁ t₂ with hle | hgt
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hsep
      linarith [hx₁.2, hx₂.1]
    · rw [abs_of_pos (sub_pos.mpr hgt)] at hsep
      linarith [hx₂.2, hx₁.1]
  have hmeas : ∀ t₀ ∈ W, MeasurableSet (Set.Ioc (t₀ - 1 / 2) (t₀ + 1 / 2)) :=
    fun _ _ ↦ measurableSet_Ioc
  have hint_each : ∀ t₀ ∈ W,
      MeasureTheory.IntegrableOn f (Set.Ioc (t₀ - 1 / 2) (t₀ + 1 / 2)) MeasureTheory.volume :=
    fun t₀ _ ↦ (hf_cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  rw [← MeasureTheory.integral_biUnion_finset W hmeas hdisj hint_each]
  have hsub :
      (⋃ t₀ ∈ W, Set.Ioc (t₀ - 1 / 2) (t₀ + 1 / 2)) ⊆ Set.Ioc (-(T + 1)) (T + 1) := by
    intro x hx
    simp only [Set.mem_iUnion, Set.mem_Ioc] at hx ⊢
    rcases hx with ⟨t₀, ht₀, hx₁, hx₂⟩
    have ht₀_abs : -T ≤ t₀ ∧ t₀ ≤ T := abs_le.mp (hbound t₀ ht₀)
    exact ⟨by linarith, by linarith⟩
  exact MeasureTheory.setIntegral_mono_set
    ((hf_cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
    (Filter.Eventually.of_forall hf_nonneg)
    (Filter.Eventually.of_forall fun x hx ↦ hsub hx)

/-- Discrete Mean Value Theorem for Dirichlet polynomials on any 1-well-spaced finite set
$W \subset [-T, T]$. -/
theorem dirichlet_discrete_mvt :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (N : ℕ) (a : ℕ → ℂ) (W : Finset ℝ),
      1 ≤ T → 1 ≤ N → WellSpaced W → (∀ t ∈ W, |t| ≤ T) →
      ∑ t ∈ W, ‖dirPoly a N t‖ ^ 2 ≤
        C * (T + (N : ℝ)) * (1 + (Real.log (N : ℝ)) ^ 2) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  obtain ⟨Cm, hCm, hmvt⟩ := dirichlet_mvt
  refine ⟨6 * Cm, by positivity, fun T N a W hT hN hW hbound ↦ ?_⟩
  set a' : ℕ → ℂ := fun n ↦ -Complex.I * (Real.log (n : ℝ) : ℂ) * a n
  -- Apply Gallagher Sobolev on [t₀ - 1/2, t₀ + 1/2] for each t₀ ∈ W
  have hpt : ∀ t₀ ∈ W,
      ‖dirPoly a N t₀‖ ^ 2 ≤
        3 * (∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), ‖dirPoly a N t‖ ^ 2) +
          ∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), ‖dirPoly a' N t‖ ^ 2 := by
    intro t₀ _
    have hunit : (t₀ - 1 / 2) + 1 = t₀ + 1 / 2 := by ring
    have hsob := gallagher_sobolev (F := dirPoly a N) (F' := dirPoly a' N)
      (a := t₀ - 1 / 2) (t₀ := t₀)
      (by rw [hunit]; exact ⟨by linarith, by linarith⟩)
      (fun t _ ↦ hasDerivAt_dirPoly a N t)
      (continuous_dirPoly a' N).continuousOn
    rwa [hunit] at hsob
  have hsum_sob :
      ∑ t₀ ∈ W, ‖dirPoly a N t₀‖ ^ 2 ≤
        3 * (∑ t₀ ∈ W, ∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), ‖dirPoly a N t‖ ^ 2) +
          ∑ t₀ ∈ W, ∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), ‖dirPoly a' N t‖ ^ 2 := by
    calc
      ∑ t₀ ∈ W, ‖dirPoly a N t₀‖ ^ 2
          ≤ ∑ t₀ ∈ W,
              (3 * (∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), ‖dirPoly a N t‖ ^ 2) +
                ∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), ‖dirPoly a' N t‖ ^ 2) :=
            Finset.sum_le_sum hpt
      _ = 3 * (∑ t₀ ∈ W, ∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), ‖dirPoly a N t‖ ^ 2) +
            ∑ t₀ ∈ W, ∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), ‖dirPoly a' N t‖ ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hint1 :
      ∑ t₀ ∈ W, ∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), ‖dirPoly a N t‖ ^ 2 ≤
        ∫ t in (-(T + 1))..(T + 1), ‖dirPoly a N t‖ ^ 2 :=
    sum_integral_unit_intervals_le (by linarith)
      (((continuous_dirPoly a N).norm).pow 2) (fun _ ↦ sq_nonneg _) hW hbound
  have hint2 :
      ∑ t₀ ∈ W, ∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), ‖dirPoly a' N t‖ ^ 2 ≤
        ∫ t in (-(T + 1))..(T + 1), ‖dirPoly a' N t‖ ^ 2 :=
    sum_integral_unit_intervals_le (by linarith)
      (((continuous_dirPoly a' N).norm).pow 2) (fun _ ↦ sq_nonneg _) hW hbound
  have hmvt1 := hmvt (T + 1) N a (by linarith) hN
  have hmvt2 := hmvt (T + 1) N a' (by linarith) hN
  -- Bound ∑ ‖a' n‖^2 ≤ (log N)^2 * ∑ ‖a n‖^2
  have ha'_sum :
      ∑ n ∈ Finset.Icc 1 N, ‖a' n‖ ^ 2 ≤
        (Real.log (N : ℝ)) ^ 2 * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
    have hlog_le : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by linarith) hnN
    have hlog_sq : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlog_nn hlog_le 2
    have hnorm : ‖a' n‖ ^ 2 = (Real.log (n : ℝ)) ^ 2 * ‖a n‖ ^ 2 := by
      dsimp only [a']
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hnorm]
    exact mul_le_mul_of_nonneg_right hlog_sq (sq_nonneg _)
  have hS_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hT1 : T + 1 + (N : ℝ) ≤ 2 * (T + (N : ℝ)) := by linarith
  have hCm_T1 : 0 ≤ Cm * (T + 1 + (N : ℝ)) := by positivity
  have hmvt2' :
      ∫ t in (-(T + 1))..(T + 1), ‖dirPoly a' N t‖ ^ 2 ≤
        Cm * (T + 1 + (N : ℝ)) * ((Real.log (N : ℝ)) ^ 2 * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) :=
    le_trans hmvt2 (mul_le_mul_of_nonneg_left ha'_sum hCm_T1)
  have hlogN_sq_nn : 0 ≤ (Real.log (N : ℝ)) ^ 2 := sq_nonneg _
  have hcomb :
      3 * (Cm * (T + 1 + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) +
        Cm * (T + 1 + (N : ℝ)) * ((Real.log (N : ℝ)) ^ 2 * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) ≤
      6 * Cm * (T + (N : ℝ)) * (1 + (Real.log (N : ℝ)) ^ 2) *
        ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
    have hcoeff :
        Cm * (T + 1 + (N : ℝ)) * (3 + (Real.log (N : ℝ)) ^ 2) ≤
          6 * Cm * (T + (N : ℝ)) * (1 + (Real.log (N : ℝ)) ^ 2) := by
      have h1 : Cm * (T + 1 + (N : ℝ)) ≤ 2 * Cm * (T + (N : ℝ)) := by
        nlinarith
      have h2 : 3 + (Real.log (N : ℝ)) ^ 2 ≤ 3 * (1 + (Real.log (N : ℝ)) ^ 2) := by
        linarith
      calc
        Cm * (T + 1 + (N : ℝ)) * (3 + (Real.log (N : ℝ)) ^ 2)
            ≤ (2 * Cm * (T + (N : ℝ))) * (3 * (1 + (Real.log (N : ℝ)) ^ 2)) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 6 * Cm * (T + (N : ℝ)) * (1 + (Real.log (N : ℝ)) ^ 2) := by ring
    have heq :
        3 * (Cm * (T + 1 + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) +
          Cm * (T + 1 + (N : ℝ)) * ((Real.log (N : ℝ)) ^ 2 * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) =
        (Cm * (T + 1 + (N : ℝ)) * (3 + (Real.log (N : ℝ)) ^ 2)) *
          ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hcoeff hS_nn
  linarith

end Ws54
end

/-! ### Upstream module `Erdos1201/Ws54Parseval.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-!
# WS54 Multiplicative Parseval / Short-Interval Variance Reduction

This module establishes the multiplicative short-interval variance reduction on `ℝ` via
Plancherel's theorem, reducing the `L²` short-interval discrepancy of a weighted sequence
`c : ℕ → ℝ` over `[X, 2X]` to a mean-square integral of the corresponding Dirichlet polynomial
`dirPolyReal c X t`, together with small-`t` and large-`t` tail bounds (conditional on a
mean-value theorem hypothesis) and a cardinality bridge lemma for bad dyadic integers.
-/

section

open _root_.MeasureTheory _root_.Filter _root_.Set _root_.Finset _root_.Real
open scoped _root_.Topology FourierTransform ComplexInnerProductSpace SchwartzMap _root_.ENNReal

namespace Ws54

/-! ### Public Definitions -/

/-- Multiplicative short-interval average of `c : ℕ → ℝ` over `n ∈ (x, x * exp δ] ∩ [X, 4X]`. -/
noncomputable def multAvg (c : ℕ → ℝ) (X : ℕ) (δ x : ℝ) : ℝ :=
  open scoped Classical in
  (1 / δ) * ∑ n ∈ (Finset.Icc X (4 * X)).filter
      (fun (n : ℕ) ↦ x < (n : ℝ) ∧ (n : ℝ) ≤ x * Real.exp δ),
    c n / (n : ℝ)

/-- Dirichlet polynomial `∑_{n ∈ Icc X (4X)} (c n / n) * n^{-it}`. -/
noncomputable def dirPolyReal (c : ℕ → ℝ) (X : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc X (4 * X), ((c n / (n : ℝ) : ℝ) : ℂ) *
    Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))

/-! ### Plancherel Identity for `L¹ ∩ L²` Functions -/

private lemma plancherel_L1_L2 {f : ℝ → ℂ} (hf1 : Integrable f volume)
    (hf2 : MemLp f 2 volume) (hFf2 : MemLp (𝓕 f) 2 volume) :
    ∫ u : ℝ, ‖f u‖ ^ 2 = ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let fL2 : Lp ℂ 2 volume := hf2.toLp f
  let F1 : Lp ℂ 2 volume := 𝓕 fL2
  let F2 : Lp ℂ 2 volume := hFf2.toLp (𝓕 f)
  have hF_eq : F1 = F2 := by
    have hker : F1 - F2 ∈ (Lp.toTemperedDistributionCLM ℂ volume 2).ker := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero]
      simp only [Lp.toTemperedDistributionCLM_apply]
      change ((𝓕 fL2 : Lp ℂ 2 volume) : 𝓢'(ℝ, ℂ)) = (F2 : 𝓢'(ℝ, ℂ))
      rw [← Lp.fourier_toTemperedDistribution_eq]
      ext g
      rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
        Lp.toTemperedDistribution_apply]
      have h1 : ∫ x : ℝ, (𝓕 g) x • fL2 x = ∫ x : ℝ, (𝓕 (g : ℝ → ℂ)) x • f x := by
        apply integral_congr_ae
        filter_upwards [hf2.coeFn_toLp] with x hx
        rw [hx, SchwartzMap.fourier_coe]
      have h2 : ∫ x : ℝ, g x • F2 x = ∫ x : ℝ, g x • (𝓕 f) x := by
        apply integral_congr_ae
        filter_upwards [hFf2.coeFn_toLp] with x hx
        rw [hx]
      rw [h1, h2]
      have hflip : (innerₗ ℝ).flip = innerₗ ℝ :=
        LinearMap.ext₂ fun x y ↦ by simp [mul_comm]
      have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip
        (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner (g.integrable (μ := volume)) hf1
      rw [hflip] at hswap
      exact hswap
    rw [Lp.ker_toTemperedDistributionCLM_eq_bot] at hker
    exact sub_eq_zero.mp hker
  have hinner : ⟪F2, F2⟫ = ⟪fL2, fL2⟫ := by
    rw [← hF_eq]
    exact Lp.inner_fourier_eq fL2 fL2
  have h_re : RCLike.re ⟪fL2, fL2⟫ = RCLike.re ⟪F2, F2⟫ := congrArg RCLike.re hinner.symm
  have hL : RCLike.re ⟪fL2, fL2⟫ = ∫ u : ℝ, ‖f u‖ ^ 2 := by
    rw [L2.inner_def]
    have heq : (fun u : ℝ ↦ ⟪fL2 u, fL2 u⟫) =ᵐ[volume]
        (fun u : ℝ ↦ Complex.ofRealLI (‖f u‖ ^ 2)) := by
      filter_upwards [hf2.coeFn_toLp] with u hu
      rw [hu, inner_self_eq_norm_sq_to_K]
      simp [Complex.ofRealLI_apply]
    rw [integral_congr_ae heq, Complex.ofRealLI.integral_comp_comm]
    simp [Complex.ofRealLI_apply]
  have hR : RCLike.re ⟪F2, F2⟫ = ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 := by
    rw [L2.inner_def]
    have heq : (fun ξ : ℝ ↦ ⟪F2 ξ, F2 ξ⟫) =ᵐ[volume]
        (fun ξ : ℝ ↦ Complex.ofRealLI (‖𝓕 f ξ‖ ^ 2)) := by
      filter_upwards [hFf2.coeFn_toLp] with ξ hξ
      rw [hξ, inner_self_eq_norm_sq_to_K]
      simp [Complex.ofRealLI_apply]
    rw [integral_congr_ae heq, Complex.ofRealLI.integral_comp_comm]
    simp [Complex.ofRealLI_apply]
  linarith

/-! ### Kernel Definition and Elementary Bounds -/

/-- The Fourier multiplier kernel `(e^{i t δ} - 1) / (i t δ)`. -/
private noncomputable def parsevalKernel (δ t : ℝ) : ℂ :=
  (Complex.exp ((t : ℂ) * Complex.I * (δ : ℂ)) - 1) / ((t : ℂ) * Complex.I * (δ : ℂ))

private lemma parsevalKernel_eq_integral {δ t : ℝ} (hδ : 0 < δ) (ht : t ≠ 0) :
    parsevalKernel δ t = ∫ s in (0 : ℝ)..1, Complex.exp ((t : ℂ) * Complex.I * (δ : ℂ) * (s : ℂ)) := by
  let z : ℂ := (t : ℂ) * Complex.I * (δ : ℂ)
  have hz : z ≠ 0 := by
    simp [z, ht, Complex.I_ne_zero, hδ.ne']
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ Complex.exp (z * (x : ℂ)) / z)
        (Complex.exp (z * (s : ℂ))) s := by
    intro s _
    have h1 : HasDerivAt (fun x : ℝ ↦ z * (x : ℂ)) z s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul z
    have h2 : HasDerivAt (fun x : ℝ ↦ Complex.exp (z * (x : ℂ)))
        (Complex.exp (z * (s : ℂ)) * z) s := h1.cexp
    simpa [mul_div_cancel_right₀ _ hz] using h2.div_const z
  have hint : IntervalIntegrable (fun x : ℝ ↦ Complex.exp (z * (x : ℂ))) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [parsevalKernel, z, Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, sub_div]

private lemma norm_exp_mul_I_sub_one_le (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ≤ |x| := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I))
        (Complex.exp ((u : ℂ) * Complex.I) * Complex.I) u := by
    intro u _
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) Complex.I u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const Complex.I
    exact h1.cexp
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I) * Complex.I) volume 0 x :=
    (Continuous.intervalIntegrable (by fun_prop) 0 x)
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at heq
  rw [← heq]
  have hbound : ∀ u ∈ Set.uIoc (0 : ℝ) x,
      ‖Complex.exp ((u : ℂ) * Complex.I) * Complex.I‖ ≤ (1 : ℝ) := by
    intro u _
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound

private lemma norm_parsevalKernel_le_one {δ t : ℝ} (hδ : 0 < δ) :
    ‖parsevalKernel δ t‖ ≤ 1 := by
  by_cases ht : t = 0
  · simp [parsevalKernel, ht]
  · rw [parsevalKernel_eq_integral hδ ht]
    have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
        ‖Complex.exp ((t : ℂ) * Complex.I * (δ : ℂ) * (s : ℂ))‖ ≤ (1 : ℝ) := by
      intro s _
      have harg : (t : ℂ) * Complex.I * (δ : ℂ) * (s : ℂ) = ((t * δ * s : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound

private lemma norm_parsevalKernel_sub_one_le {δ t : ℝ} (hδ : 0 < δ) (ht : t ≠ 0) :
    ‖parsevalKernel δ t - 1‖ ≤ |t| * δ / 2 := by
  rw [parsevalKernel_eq_integral hδ ht]
  have hone : (1 : ℂ) = ∫ _s in (0 : ℝ)..1, (1 : ℂ) := by simp
  rw [hone, ← intervalIntegral.integral_sub]
  · have hle : ‖∫ s in (0 : ℝ)..1, (Complex.exp ((t : ℂ) * Complex.I * (δ : ℂ) * (s : ℂ)) - 1)‖ ≤
        ∫ s in (0 : ℝ)..1, (|t| * δ * s) := by
      refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans ?_
      refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ ?_
      · exact (Continuous.intervalIntegrable (by fun_prop) 0 1)
      · exact (Continuous.intervalIntegrable (by fun_prop) 0 1)
      · intro s hs
        have harg : (t : ℂ) * Complex.I * (δ : ℂ) * (s : ℂ) =
            ((t * δ * s : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg]
        calc
          ‖Complex.exp (((t * δ * s : ℝ) : ℂ) * Complex.I) - 1‖
              ≤ |t * δ * s| := norm_exp_mul_I_sub_one_le (t * δ * s)
          _ = |t| * |δ| * |s| := by rw [abs_mul, abs_mul]
          _ = |t| * δ * s := by rw [abs_of_pos hδ, abs_of_nonneg hs.1]
    have hcalc : ∫ s in (0 : ℝ)..1, (|t| * δ * s) = |t| * δ / 2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring
    linarith
  · exact Continuous.intervalIntegrable (by fun_prop) 0 1
  · exact intervalIntegrable_const

private lemma norm_parsevalKernel_le_div {δ t : ℝ} (hδ : 0 < δ) (ht : t ≠ 0) :
    ‖parsevalKernel δ t‖ ≤ 2 / (|t| * δ) := by
  rw [parsevalKernel, norm_div]
  have hnum : ‖Complex.exp ((t : ℂ) * Complex.I * (δ : ℂ)) - 1‖ ≤ 2 := by
    have harg : (t : ℂ) * Complex.I * (δ : ℂ) = ((t * δ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    calc
      ‖Complex.exp ((t : ℂ) * Complex.I * (δ : ℂ)) - 1‖
          ≤ ‖Complex.exp ((t : ℂ) * Complex.I * (δ : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [harg, Complex.norm_exp_ofReal_mul_I, norm_one]
      _ = 2 := by norm_num
  have hden : ‖(t : ℂ) * Complex.I * (δ : ℂ)‖ = |t| * δ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hδ]
  rw [hden]
  exact div_le_div_of_nonneg_right hnum (by positivity)

private lemma norm_parsevalKernel_diff_small {δ₁ δ₂ t : ℝ} (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ ≤ δ₂) :
    ‖parsevalKernel δ₁ t - parsevalKernel δ₂ t‖ ≤ |t| * δ₂ := by
  by_cases ht : t = 0
  · simp [parsevalKernel, ht]
  · have hδ₂ : 0 < δ₂ := lt_of_lt_of_le hδ₁ hδ₁₂
    calc
      ‖parsevalKernel δ₁ t - parsevalKernel δ₂ t‖
          = ‖(parsevalKernel δ₁ t - 1) - (parsevalKernel δ₂ t - 1)‖ := by ring_nf
      _ ≤ ‖parsevalKernel δ₁ t - 1‖ + ‖parsevalKernel δ₂ t - 1‖ := norm_sub_le _ _
      _ ≤ |t| * δ₁ / 2 + |t| * δ₂ / 2 :=
        add_le_add (norm_parsevalKernel_sub_one_le hδ₁ ht) (norm_parsevalKernel_sub_one_le hδ₂ ht)
      _ ≤ |t| * δ₂ / 2 + |t| * δ₂ / 2 := by gcongr
      _ = |t| * δ₂ := by ring

private lemma norm_parsevalKernel_diff_medium {δ₁ δ₂ t : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    ‖parsevalKernel δ₁ t - parsevalKernel δ₂ t‖ ≤ 2 := by
  calc
    ‖parsevalKernel δ₁ t - parsevalKernel δ₂ t‖
        ≤ ‖parsevalKernel δ₁ t‖ + ‖parsevalKernel δ₂ t‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add (norm_parsevalKernel_le_one hδ₁) (norm_parsevalKernel_le_one hδ₂)
    _ = 2 := by norm_num

private lemma norm_parsevalKernel_diff_large {δ₁ δ₂ t : ℝ} (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ ≤ δ₂)
    (ht : t ≠ 0) :
    ‖parsevalKernel δ₁ t - parsevalKernel δ₂ t‖ ≤ 4 / (|t| * δ₁) := by
  have hδ₂ : 0 < δ₂ := lt_of_lt_of_le hδ₁ hδ₁₂
  calc
    ‖parsevalKernel δ₁ t - parsevalKernel δ₂ t‖
        ≤ ‖parsevalKernel δ₁ t‖ + ‖parsevalKernel δ₂ t‖ := norm_sub_le _ _
    _ ≤ 2 / (|t| * δ₁) + 2 / (|t| * δ₂) :=
      add_le_add (norm_parsevalKernel_le_div hδ₁ ht) (norm_parsevalKernel_le_div hδ₂ ht)
    _ ≤ 2 / (|t| * δ₁) + 2 / (|t| * δ₁) := by
      gcongr
    _ = 4 / (|t| * δ₁) := by ring

/-! ### Fourier Transform of `multAvg` -/

private lemma mem_Ico_log_iff {n : ℕ} (hn : 0 < n) (δ u : ℝ) :
    (Real.exp u < (n : ℝ) ∧ (n : ℝ) ≤ Real.exp u * Real.exp δ) ↔
      u ∈ Set.Ico (Real.log (n : ℝ) - δ) (Real.log (n : ℝ)) := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have h2' : (n : ℝ) ≤ Real.exp (u + δ) := by rwa [Real.exp_add]
      have hlog := Real.log_le_log hn' h2'
      rw [Real.log_exp] at hlog
      linarith
    · have hlog := Real.log_lt_log (Real.exp_pos u) h1
      rwa [Real.log_exp] at hlog
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have hexp := Real.exp_lt_exp.mpr h2
      rwa [Real.exp_log hn'] at hexp
    · have hexp := Real.exp_le_exp.mpr (show Real.log (n : ℝ) ≤ u + δ by linarith)
      rwa [Real.exp_log hn', Real.exp_add] at hexp

private lemma multAvg_exp_eq_sum_indicator (c : ℕ → ℝ) {X : ℕ} (hX : 1 ≤ X) (δ u : ℝ) :
    multAvg c X δ (Real.exp u) =
      ∑ n ∈ Finset.Icc X (4 * X),
        ((c n / (n : ℝ)) * (1 / δ)) *
          (Set.Ico (Real.log (n : ℝ) - δ) (Real.log (n : ℝ))).indicator (fun _ ↦ (1 : ℝ)) u := by
  open scoped Classical in
  unfold multAvg
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnpos : 0 < n := lt_of_lt_of_le (Nat.zero_lt_one) (le_trans hX (Finset.mem_Icc.mp hn).1)
  simp_rw [mem_Ico_log_iff hnpos δ u]
  by_cases hu : u ∈ Set.Ico (Real.log (n : ℝ) - δ) (Real.log (n : ℝ))
  · simp [hu, mul_comm]
  · simp [hu]

private lemma multAvg_exp_integrable (c : ℕ → ℝ) {X : ℕ} (hX : 1 ≤ X) (δ : ℝ) :
    Integrable (fun u : ℝ ↦ ((multAvg c X δ (Real.exp u) : ℝ) : ℂ)) volume := by
  have heq : (fun u : ℝ ↦ ((multAvg c X δ (Real.exp u) : ℝ) : ℂ)) =
      fun u : ℝ ↦ ∑ n ∈ Finset.Icc X (4 * X),
        ((((c n / (n : ℝ)) * (1 / δ) : ℝ) : ℂ)) *
          (Set.Ico (Real.log (n : ℝ) - δ) (Real.log (n : ℝ))).indicator (fun _ ↦ (1 : ℂ)) u := by
    ext u
    rw [multAvg_exp_eq_sum_indicator c hX δ u]
    push_cast
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hu : u ∈ Set.Ico (Real.log (n : ℝ) - δ) (Real.log (n : ℝ)) <;> simp [hu]
  rw [heq]
  refine integrable_finsetSum _ fun n _ ↦ ?_
  refine Integrable.const_mul ?_ _
  rw [integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const (by simp)

private lemma multAvg_exp_memLp_two (c : ℕ → ℝ) {X : ℕ} (hX : 1 ≤ X) (δ : ℝ) :
    MemLp (fun u : ℝ ↦ ((multAvg c X δ (Real.exp u) : ℝ) : ℂ)) 2 volume := by
  have heq : (fun u : ℝ ↦ ((multAvg c X δ (Real.exp u) : ℝ) : ℂ)) =
      fun u : ℝ ↦ ∑ n ∈ Finset.Icc X (4 * X),
        ((((c n / (n : ℝ)) * (1 / δ) : ℝ) : ℂ)) *
          (Set.Ico (Real.log (n : ℝ) - δ) (Real.log (n : ℝ))).indicator (fun _ ↦ (1 : ℂ)) u := by
    ext u
    rw [multAvg_exp_eq_sum_indicator c hX δ u]
    push_cast
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hu : u ∈ Set.Ico (Real.log (n : ℝ) - δ) (Real.log (n : ℝ)) <;> simp [hu]
  rw [heq]
  refine memLp_finsetSum _ fun n _ ↦ ?_
  refine MemLp.const_mul ?_ _
  exact (memLp_indicator_const 2 measurableSet_Ico (1 : ℂ) (Or.inr (by simp)))

private lemma fourier_indicator_Ico_div (a : ℝ) {δ : ℝ} (hδ : 0 < δ) (ξ : ℝ) :
    (1 / (δ : ℂ)) * 𝓕 ((Set.Ico (a - δ) a).indicator (fun _ : ℝ ↦ (1 : ℂ))) ξ =
      if ξ = 0 then (1 : ℂ)
      else parsevalKernel δ (2 * Real.pi * ξ) *
        Complex.exp (-((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * (a : ℂ)) := by
  rw [Real.fourier_eq']
  have h_ind : (fun v : ℝ ↦
      Complex.exp (((-2 * Real.pi * inner ℝ v ξ : ℝ) : ℂ) * Complex.I) •
        (Set.Ico (a - δ) a).indicator (fun _ : ℝ ↦ (1 : ℂ)) v) =
      (Set.Ico (a - δ) a).indicator
        (fun v : ℝ ↦ Complex.exp (((-2 * Real.pi * (v * ξ) : ℝ) : ℂ) * Complex.I)) := by
    ext v
    by_cases hv : v ∈ Set.Ico (a - δ) a
    · simp [hv, mul_comm]
    · simp [hv]
  rw [h_ind, integral_indicator measurableSet_Ico, MeasureTheory.integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : a - δ ≤ a)]
  by_cases hξ : ξ = 0
  · subst hξ
    simp [hδ.ne']
  · simp only [ite_eq_right hξ]
    let t : ℝ := 2 * Real.pi * ξ
    have ht : t ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hξ
    have hti : (t : ℂ) * Complex.I ≠ 0 := by
      simp [ht, Complex.I_ne_zero]
    have hderiv : ∀ v ∈ Set.uIcc (a - δ) a,
        HasDerivAt (fun x : ℝ ↦ Complex.exp (-(t : ℂ) * Complex.I * (x : ℂ)) / (-(t : ℂ) * Complex.I))
          (Complex.exp (-(t : ℂ) * Complex.I * (v : ℂ))) v := by
      intro v _
      have h1 : HasDerivAt (fun x : ℝ ↦ -(t : ℂ) * Complex.I * (x : ℂ))
          (-(t : ℂ) * Complex.I) v := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).const_mul (-(t : ℂ) * Complex.I)
      have h2 := h1.cexp
      simpa [mul_div_cancel_right₀ _ hti] using h2.div_const (-(t : ℂ) * Complex.I)
    have hint : IntervalIntegrable
        (fun x : ℝ ↦ Complex.exp (-(t : ℂ) * Complex.I * (x : ℂ))) volume (a - δ) a :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hfun : (fun v : ℝ ↦ Complex.exp (((-2 * Real.pi * (v * ξ) : ℝ) : ℂ) * Complex.I)) =
        fun v : ℝ ↦ Complex.exp (-(t : ℂ) * Complex.I * (v : ℂ)) := by
      ext v
      congr 1
      simp only [t]
      push_cast
      ring
    rw [hfun, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp_split : Complex.exp (-(t : ℂ) * Complex.I * ((a - δ : ℝ) : ℂ)) =
        Complex.exp (-(t : ℂ) * Complex.I * (a : ℂ)) * Complex.exp ((t : ℂ) * Complex.I * (δ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp_split]
    have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
    have htic : (t : ℂ) * Complex.I ≠ 0 := by simp [ht, Complex.I_ne_zero]
    simp only [parsevalKernel, t]
    field_simp [hδc, htic]
    ring

private lemma fourier_multAvg_exp (c : ℕ → ℝ) {X : ℕ} (hX : 1 ≤ X) {δ : ℝ} (hδ : 0 < δ) (ξ : ℝ) :
    𝓕 (fun u : ℝ ↦ ((multAvg c X δ (Real.exp u) : ℝ) : ℂ)) ξ =
      (if ξ = 0 then (1 : ℂ) else parsevalKernel δ (2 * Real.pi * ξ)) *
        dirPolyReal c X (2 * Real.pi * ξ) := by
  have heq : (fun u : ℝ ↦ ((multAvg c X δ (Real.exp u) : ℝ) : ℂ)) =
      fun u : ℝ ↦ ∑ n ∈ Finset.Icc X (4 * X),
        (((c n / (n : ℝ) : ℝ) : ℂ) * (1 / (δ : ℂ))) *
          (Set.Ico (Real.log (n : ℝ) - δ) (Real.log (n : ℝ))).indicator (fun _ ↦ (1 : ℂ)) u := by
    ext u
    rw [multAvg_exp_eq_sum_indicator c hX δ u]
    push_cast
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hu : u ∈ Set.Ico (Real.log (n : ℝ) - δ) (Real.log (n : ℝ)) <;> simp [hu]
  rw [heq, Real.fourier_eq]
  simp_rw [Finset.smul_sum]
  rw [integral_finsetSum]
  · simp only [dirPolyReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hterm : ∫ v : ℝ,
        𝐞 (-inner ℝ v ξ) •
          ((((c n / (n : ℝ) : ℝ) : ℂ) * (1 / (δ : ℂ))) *
            (Set.Ico (Real.log (n : ℝ) - δ) (Real.log (n : ℝ))).indicator (fun _ ↦ (1 : ℂ)) v) =
        ((c n / (n : ℝ) : ℝ) : ℂ) *
          ((1 / (δ : ℂ)) * 𝓕 ((Set.Ico (Real.log (n : ℝ) - δ) (Real.log (n : ℝ))).indicator
            (fun _ : ℝ ↦ (1 : ℂ))) ξ) := by
      rw [Real.fourier_eq, ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
      simp only [Circle.smul_def, smul_eq_mul]
      ring
    rw [hterm, fourier_indicator_Ico_div (Real.log (n : ℝ)) hδ ξ]
    by_cases hξ : ξ = 0
    · simp [hξ]
    · simp only [ite_eq_right hξ]
      ring
  · intro n _
    refine (Real.fourierIntegral_convergent_iff ξ).mpr ?_
    refine Integrable.const_mul ?_ _
    rw [integrable_indicator_iff measurableSet_Ico]
    exact integrableOn_const (by simp)

private lemma fourier_multAvg_diff (c : ℕ → ℝ) {X : ℕ} (hX : 1 ≤ X)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (ξ : ℝ) :
    𝓕 (fun u : ℝ ↦ ((multAvg c X δ₁ (Real.exp u) - multAvg c X δ₂ (Real.exp u) : ℝ) : ℂ)) ξ =
      (parsevalKernel δ₁ (2 * Real.pi * ξ) - parsevalKernel δ₂ (2 * Real.pi * ξ)) *
        dirPolyReal c X (2 * Real.pi * ξ) := by
  have hsub : (fun u : ℝ ↦ ((multAvg c X δ₁ (Real.exp u) - multAvg c X δ₂ (Real.exp u) : ℝ) : ℂ)) =
      (fun u : ℝ ↦ ((multAvg c X δ₁ (Real.exp u) : ℝ) : ℂ)) -
      (fun u : ℝ ↦ ((multAvg c X δ₂ (Real.exp u) : ℝ) : ℂ)) := by
    ext u; simp
  rw [hsub, Real.fourier_eq]
  simp_rw [Pi.sub_apply, smul_sub]
  rw [integral_sub]
  · change 𝓕 (fun u : ℝ ↦ ((multAvg c X δ₁ (Real.exp u) : ℝ) : ℂ)) ξ -
      𝓕 (fun u : ℝ ↦ ((multAvg c X δ₂ (Real.exp u) : ℝ) : ℂ)) ξ = _
    rw [fourier_multAvg_exp c hX hδ₁ ξ, fourier_multAvg_exp c hX hδ₂ ξ]
    by_cases hξ : ξ = 0
    · simp [hξ, parsevalKernel]
    · simp only [ite_eq_right hξ]
      ring
  · exact (Real.fourierIntegral_convergent_iff ξ).mpr (multAvg_exp_integrable c hX δ₁)
  · exact (Real.fourierIntegral_convergent_iff ξ).mpr (multAvg_exp_integrable c hX δ₂)

private lemma memLp_two_fourier_multAvg_diff (c : ℕ → ℝ) {X : ℕ} (hX : 1 ≤ X)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    MemLp (𝓕 (fun u : ℝ ↦ ((multAvg c X δ₁ (Real.exp u) - multAvg c X δ₂ (Real.exp u) : ℝ) : ℂ)))
      2 volume := by
  let f : ℝ → ℂ := fun u ↦ ((multAvg c X δ₁ (Real.exp u) - multAvg c X δ₂ (Real.exp u) : ℝ) : ℂ)
  have hf_eq : f = (fun u : ℝ ↦ ((multAvg c X δ₁ (Real.exp u) : ℝ) : ℂ)) -
      (fun u : ℝ ↦ ((multAvg c X δ₂ (Real.exp u) : ℝ) : ℂ)) := by
    ext u; simp [f]
  have hf1 : Integrable f volume := by
    rw [hf_eq]
    exact (multAvg_exp_integrable c hX δ₁).sub (multAvg_exp_integrable c hX δ₂)
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf1
  let M : ℝ := ∑ n ∈ Finset.Icc X (4 * X), |c n / (n : ℝ)|
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hD_le : ∀ t : ℝ, ‖dirPolyReal c X t‖ ≤ M := by
    intro t
    calc
      ‖dirPolyReal c X t‖
          ≤ ∑ n ∈ Finset.Icc X (4 * X),
              ‖((c n / (n : ℝ) : ℝ) : ℂ) *
                Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))‖ := norm_sum_le _ _
      _ = M := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have harg : -(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ) =
            ((-(t * Real.log (n : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs]
  let C : ℝ := max (2 * M) ((2 / (2 * Real.pi * δ₁) + 2 / (2 * Real.pi * δ₂)) * M)
  have hC_nonneg : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  -- Bound `‖𝓕 f ξ‖ ^ 2` by `C^2` on `|ξ| ≤ 1` and `C^2 / ξ^2` on `|ξ| > 1`
  have hbound : ∀ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 ≤
      (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ C ^ 2) ξ +
      (Set.Icc (-1 : ℝ) 1)ᶜ.indicator (fun x ↦ C ^ 2 * x ^ (-2 : ℝ)) ξ := by
    intro ξ
    have hFf := fourier_multAvg_diff c hX hδ₁ hδ₂ ξ
    by_cases hξ : ξ ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hξ, Set.indicator_of_notMem (by simp [hξ]), add_zero]
      have h1 : ‖𝓕 f ξ‖ ≤ C := by
        rw [hFf, norm_mul]
        calc
          ‖parsevalKernel δ₁ (2 * Real.pi * ξ) - parsevalKernel δ₂ (2 * Real.pi * ξ)‖ *
              ‖dirPolyReal c X (2 * Real.pi * ξ)‖
              ≤ 2 * M := mul_le_mul (norm_parsevalKernel_diff_medium hδ₁ hδ₂) (hD_le _)
                (norm_nonneg _) (by norm_num)
          _ ≤ C := le_max_left _ _
      nlinarith [norm_nonneg (𝓕 f ξ)]
    · rw [Set.indicator_of_notMem hξ, Set.indicator_of_mem hξ, zero_add]
      have hξ_ne : ξ ≠ 0 := by
        intro h0; subst h0; exact hξ ⟨by norm_num, by norm_num⟩
      have ht_ne : 2 * Real.pi * ξ ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hξ_ne
      have habs_t : |2 * Real.pi * ξ| = 2 * Real.pi * |ξ| := by
        rw [abs_mul, abs_of_pos (by positivity)]
      have h1 : ‖𝓕 f ξ‖ ≤ C / |ξ| := by
        rw [hFf, norm_mul]
        have hk : ‖parsevalKernel δ₁ (2 * Real.pi * ξ) - parsevalKernel δ₂ (2 * Real.pi * ξ)‖ ≤
            (2 / (2 * Real.pi * δ₁) + 2 / (2 * Real.pi * δ₂)) / |ξ| := by
          calc
            ‖parsevalKernel δ₁ (2 * Real.pi * ξ) - parsevalKernel δ₂ (2 * Real.pi * ξ)‖
                ≤ ‖parsevalKernel δ₁ (2 * Real.pi * ξ)‖ +
                  ‖parsevalKernel δ₂ (2 * Real.pi * ξ)‖ := norm_sub_le _ _
            _ ≤ 2 / (|2 * Real.pi * ξ| * δ₁) + 2 / (|2 * Real.pi * ξ| * δ₂) :=
              add_le_add (norm_parsevalKernel_le_div hδ₁ ht_ne)
                (norm_parsevalKernel_le_div hδ₂ ht_ne)
            _ = (2 / (2 * Real.pi * δ₁) + 2 / (2 * Real.pi * δ₂)) / |ξ| := by
              rw [habs_t]; ring
        calc
          ‖parsevalKernel δ₁ (2 * Real.pi * ξ) - parsevalKernel δ₂ (2 * Real.pi * ξ)‖ *
              ‖dirPolyReal c X (2 * Real.pi * ξ)‖
              ≤ ((2 / (2 * Real.pi * δ₁) + 2 / (2 * Real.pi * δ₂)) / |ξ|) * M :=
                mul_le_mul hk (hD_le _) (norm_nonneg _) (by positivity)
          _ = ((2 / (2 * Real.pi * δ₁) + 2 / (2 * Real.pi * δ₂)) * M) / |ξ| := by ring
          _ ≤ C / |ξ| := div_le_div_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
      have hsq : ‖𝓕 f ξ‖ ^ 2 ≤ (C / |ξ|) ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hpow : (C / |ξ|) ^ 2 = C ^ 2 * ξ ^ (-2 : ℝ) := by
        rw [div_pow, sq_abs]
        have : ξ ^ (-2 : ℝ) = (ξ ^ 2)⁻¹ := by
          rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg,
            zpow_two, sq]
        rw [this, div_eq_mul_inv]
      linarith
  have hint_dom : Integrable
      (fun ξ : ℝ ↦ (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ C ^ 2) ξ +
        (Set.Icc (-1 : ℝ) 1)ᶜ.indicator (fun x ↦ C ^ 2 * x ^ (-2 : ℝ)) ξ) volume := by
    refine Integrable.add ?_ ?_
    · rw [integrable_indicator_iff measurableSet_Icc]
      exact integrableOn_const (by simp)
    · rw [integrable_indicator_iff measurableSet_Icc.compl]
      have hcompl : (Set.Icc (-1 : ℝ) 1)ᶜ = Set.Iio (-1 : ℝ) ∪ Set.Ioi (1 : ℝ) := by
        ext x
        simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
          not_and_or, not_le]
      rw [hcompl]
      refine IntegrableOn.union ?_ ?_
      · have hpos : IntegrableOn (fun x : ℝ ↦ C ^ 2 * x ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) volume :=
          (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul (C ^ 2)
        have hneg := hpos.comp_neg
        rw [Set.neg_Ioi] at hneg
        refine hneg.congr_fun (fun x _ ↦ ?_) measurableSet_Iio
        have hx2 : (-x) ^ (-2 : ℝ) = x ^ (-2 : ℝ) := by
          rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, Real.rpow_intCast,
            zpow_neg, zpow_neg, zpow_two, zpow_two]
          ring
        dsimp only
        rw [hx2]
      · exact (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul (C ^ 2)
  have hint_sq : Integrable (fun ξ : ℝ ↦ ‖𝓕 f ξ‖ ^ 2) volume :=
    Integrable.mono' hint_dom (by fun_prop) (ae_of_all _ fun ξ ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hbound ξ)
  exact (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr hint_sq

/-! ### Theorem 1: Multiplicative Parseval Inequality -/

/-- Exact Plancherel/Parseval inequality on `ℝ` for `multAvg c X δ₁ - multAvg c X δ₂`. -/
theorem parseval_multAvg_diff (c : ℕ → ℝ) (X : ℕ) (δ₁ δ₂ : ℝ)
    (hX : 4 ≤ X) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    ∫ u in Real.log (X : ℝ)..Real.log (2 * (X : ℝ)),
      (multAvg c X δ₁ (Real.exp u) - multAvg c X δ₂ (Real.exp u)) ^ 2 ≤
    (1 / (2 * Real.pi)) *
      ∫ t : ℝ, ‖((Complex.exp ((t : ℂ) * Complex.I * (δ₁ : ℂ)) - 1) / ((t : ℂ) * Complex.I * (δ₁ : ℂ)) -
        (Complex.exp ((t : ℂ) * Complex.I * (δ₂ : ℂ)) - 1) / ((t : ℂ) * Complex.I * (δ₂ : ℂ))) *
        dirPolyReal c X t‖ ^ 2 := by
  have hX1 : 1 ≤ X := by omega
  let f : ℝ → ℂ := fun u ↦ ((multAvg c X δ₁ (Real.exp u) - multAvg c X δ₂ (Real.exp u) : ℝ) : ℂ)
  have hf_eq : f = (fun u : ℝ ↦ ((multAvg c X δ₁ (Real.exp u) : ℝ) : ℂ)) -
      (fun u : ℝ ↦ ((multAvg c X δ₂ (Real.exp u) : ℝ) : ℂ)) := by
    ext u; simp [f]
  have hf1 : Integrable f volume := by
    rw [hf_eq]
    exact (multAvg_exp_integrable c hX1 δ₁).sub (multAvg_exp_integrable c hX1 δ₂)
  have hf2 : MemLp f 2 volume := by
    rw [hf_eq]
    exact (multAvg_exp_memLp_two c hX1 δ₁).sub (multAvg_exp_memLp_two c hX1 δ₂)
  have hFf2 : MemLp (𝓕 f) 2 volume := memLp_two_fourier_multAvg_diff c hX1 hδ₁ hδ₂
  have hPlanch : ∫ u : ℝ, ‖f u‖ ^ 2 = ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 :=
    plancherel_L1_L2 hf1 hf2 hFf2
  have hlog_le : Real.log (X : ℝ) ≤ Real.log (2 * (X : ℝ)) := by
    apply Real.log_le_log (by positivity)
    linarith [show (0 : ℝ) < (X : ℝ) by positivity]
  have hf_norm_sq : ∀ u : ℝ, ‖f u‖ ^ 2 = (multAvg c X δ₁ (Real.exp u) - multAvg c X δ₂ (Real.exp u)) ^ 2 := by
    intro u
    simp only [f, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hint_f_sq : Integrable (fun u : ℝ ↦ ‖f u‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hf2.aestronglyMeasurable).mp hf2
  have hLHS : ∫ u in Real.log (X : ℝ)..Real.log (2 * (X : ℝ)),
      (multAvg c X δ₁ (Real.exp u) - multAvg c X δ₂ (Real.exp u)) ^ 2 ≤
      ∫ u : ℝ, ‖f u‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hlog_le]
    simp_rw [← hf_norm_sq]
    exact setIntegral_le_integral hint_f_sq (ae_of_all _ fun u ↦ sq_nonneg _)
  have hRHS : ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 =
      (1 / (2 * Real.pi)) *
        ∫ t : ℝ, ‖(parsevalKernel δ₁ t - parsevalKernel δ₂ t) * dirPolyReal c X t‖ ^ 2 := by
    have hfun : (fun ξ : ℝ ↦ ‖𝓕 f ξ‖ ^ 2) =
        fun ξ : ℝ ↦ ‖(parsevalKernel δ₁ (2 * Real.pi * ξ) - parsevalKernel δ₂ (2 * Real.pi * ξ)) *
          dirPolyReal c X (2 * Real.pi * ξ)‖ ^ 2 := by
      ext ξ
      rw [fourier_multAvg_diff c hX1 hδ₁ hδ₂ ξ]
    rw [hfun]
    have hcomp := Measure.integral_comp_mul_left
      (fun t : ℝ ↦ ‖(parsevalKernel δ₁ t - parsevalKernel δ₂ t) * dirPolyReal c X t‖ ^ 2)
      (2 * Real.pi)
    rw [hcomp, smul_eq_mul, abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹), one_div]
  calc
    ∫ u in Real.log (X : ℝ)..Real.log (2 * (X : ℝ)),
        (multAvg c X δ₁ (Real.exp u) - multAvg c X δ₂ (Real.exp u)) ^ 2
        ≤ ∫ u : ℝ, ‖f u‖ ^ 2 := hLHS
    _ = ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 := hPlanch
    _ = (1 / (2 * Real.pi)) *
          ∫ t : ℝ, ‖(parsevalKernel δ₁ t - parsevalKernel δ₂ t) * dirPolyReal c X t‖ ^ 2 := hRHS

/-! ### Symmetry, Coefficient Bounds, and Tail Decomposition -/

private lemma continuous_dirPolyReal (c : ℕ → ℝ) (X : ℕ) :
    Continuous (dirPolyReal c X) := by
  unfold dirPolyReal
  fun_prop

private lemma parsevalKernel_neg (δ t : ℝ) :
    parsevalKernel δ (-t) = starRingEnd ℂ (parsevalKernel δ t) := by
  simp only [parsevalKernel, map_div₀, map_sub, map_one, map_mul, Complex.conj_ofReal,
    Complex.conj_I, ← Complex.exp_conj]
  congr 1
  · congr 1
    congr 1
    push_cast
    ring
  · push_cast
    ring

private lemma dirPolyReal_neg (c : ℕ → ℝ) (X : ℕ) (t : ℝ) :
    dirPolyReal c X (-t) = starRingEnd ℂ (dirPolyReal c X t) := by
  simp only [dirPolyReal, map_sum, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
    map_neg, Complex.conj_I]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 2
  push_cast
  ring

private lemma parseval_integrand_even (c : ℕ → ℝ) (X : ℕ) (δ₁ δ₂ t : ℝ) :
    ‖(parsevalKernel δ₁ (-t) - parsevalKernel δ₂ (-t)) * dirPolyReal c X (-t)‖ ^ 2 =
      ‖(parsevalKernel δ₁ t - parsevalKernel δ₂ t) * dirPolyReal c X t‖ ^ 2 := by
  rw [parsevalKernel_neg, parsevalKernel_neg, dirPolyReal_neg, ← map_sub, ← map_mul,
    Complex.norm_conj]

private lemma integral_univ_eq_two_mul_Ioi_of_even {g : ℝ → ℝ}
    (heven : ∀ t : ℝ, g (-t) = g t) :
    ∫ t : ℝ, g t = 2 * ∫ t in Set.Ioi (0 : ℝ), g t := by
  have habs : (fun t : ℝ ↦ g t) = fun t : ℝ ↦ g |t| := by
    ext t
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg ht, heven]
  nth_rw 1 [habs]
  rw [_root_.integral_comp_abs]

private lemma norm_dirPolyReal_le (c : ℕ → ℝ) {X : ℕ} (hX : 4 ≤ X)
    (hc0 : ∀ n, 0 ≤ c n) (hc1 : ∀ n, c n ≤ 1) (t : ℝ) :
    ‖dirPolyReal c X t‖ ≤ 4 := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  calc
    ‖dirPolyReal c X t‖
        ≤ ∑ n ∈ Finset.Icc X (4 * X),
            ‖((c n / (n : ℝ) : ℝ) : ℂ) *
              Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc X (4 * X), (1 / (X : ℝ)) := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have harg : -(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ) =
          ((-(t * Real.log (n : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
      have hnX : (X : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1
      rw [abs_of_nonneg (div_nonneg (hc0 n) (by positivity))]
      exact div_le_div₀ zero_le_one (hc1 n) hXpos hnX
    _ = ((Finset.Icc X (4 * X)).card : ℝ) * (1 / (X : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * (X : ℝ)) * (1 / (X : ℝ)) := by
      have hcard : ((Finset.Icc X (4 * X)).card : ℝ) ≤ 4 * (X : ℝ) := by
        rw [Nat.card_Icc]
        have : 4 * X + 1 - X ≤ 4 * X := by omega
        exact_mod_cast this
      gcongr
    _ = 4 := by field_simp [hXpos.ne']

private lemma sum_sq_coeff_le (c : ℕ → ℝ) {X : ℕ} (hX : 4 ≤ X)
    (hc0 : ∀ n, 0 ≤ c n) (hc1 : ∀ n, c n ≤ 1) :
    ∑ n ∈ Finset.Icc X (4 * X), (c n / (n : ℝ)) ^ 2 ≤ 4 / (X : ℝ) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  calc
    ∑ n ∈ Finset.Icc X (4 * X), (c n / (n : ℝ)) ^ 2
        ≤ ∑ _n ∈ Finset.Icc X (4 * X), (1 / (X : ℝ)) ^ 2 := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hnX : (X : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1
      exact pow_le_pow_left₀ (div_nonneg (hc0 n) (by positivity))
        (div_le_div₀ zero_le_one (hc1 n) hXpos hnX) 2
    _ = ((Finset.Icc X (4 * X)).card : ℝ) * (1 / (X : ℝ)) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * (X : ℝ)) * (1 / (X : ℝ)) ^ 2 := by
      have hcard : ((Finset.Icc X (4 * X)).card : ℝ) ≤ 4 * (X : ℝ) := by
        rw [Nat.card_Icc]
        have : 4 * X + 1 - X ≤ 4 * X := by omega
        exact_mod_cast this
      gcongr
    _ = 4 / (X : ℝ) := by field_simp [hXpos.ne']

private lemma dirPolyReal_mvt_bound
    {C_mvt : ℝ} (hCmvt : 0 < C_mvt)
    (hMVT : ∀ (T : ℝ) (N : ℕ) (a : ℕ → ℂ), 0 < T → 1 ≤ N →
      ∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 N, a n *
        Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))‖ ^ 2 ≤
        C_mvt * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)
    (c : ℕ → ℝ) {X : ℕ} (hX : 4 ≤ X) (hc0 : ∀ n, 0 ≤ c n) (hc1 : ∀ n, c n ≤ 1)
    {T : ℝ} (hT : 0 < T) :
    ∫ t in (-T)..T, ‖dirPolyReal c X t‖ ^ 2 ≤ C_mvt * (T + 4 * (X : ℝ)) * (4 / (X : ℝ)) := by
  let a : ℕ → ℂ := fun n ↦ if X ≤ n then ((c n / (n : ℝ) : ℝ) : ℂ) else 0
  have hpoly : ∀ t : ℝ, dirPolyReal c X t =
      ∑ n ∈ Finset.Icc 1 (4 * X), a n *
        Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)) := by
    intro t
    unfold dirPolyReal
    have hsub : Finset.Icc X (4 * X) ⊆ Finset.Icc 1 (4 * X) :=
      Finset.Icc_subset_Icc (by omega) le_rfl
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      simp [a, (Finset.mem_Icc.mp hn).1]
    · intro n hn hnot
      have hlt : ¬ X ≤ n := by
        intro hle
        exact hnot (Finset.mem_Icc.mpr ⟨hle, (Finset.mem_Icc.mp hn).2⟩)
      simp [a, hlt]
  have hcoeff : ∑ n ∈ Finset.Icc 1 (4 * X), ‖a n‖ ^ 2 ≤ 4 / (X : ℝ) := by
    have hsub : Finset.Icc X (4 * X) ⊆ Finset.Icc 1 (4 * X) :=
      Finset.Icc_subset_Icc (by omega) le_rfl
    rw [← Finset.sum_subset hsub]
    · calc
        ∑ n ∈ Finset.Icc X (4 * X), ‖a n‖ ^ 2
            = ∑ n ∈ Finset.Icc X (4 * X), (c n / (n : ℝ)) ^ 2 := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          simp [a, (Finset.mem_Icc.mp hn).1, abs_of_nonneg (hc0 n)]
        _ ≤ 4 / (X : ℝ) := sum_sq_coeff_le c hX hc0 hc1
    · intro n hn hnot
      have hlt : ¬ X ≤ n := by
        intro hle
        exact hnot (Finset.mem_Icc.mpr ⟨hle, (Finset.mem_Icc.mp hn).2⟩)
      simp [a, hlt]
  have hN : 1 ≤ 4 * X := by omega
  have hmvt := hMVT T (4 * X) a hT hN
  simp_rw [← hpoly] at hmvt
  refine hmvt.trans ?_
  have hcast : ((4 * X : ℕ) : ℝ) = 4 * (X : ℝ) := by push_cast; ring
  rw [hcast]
  gcongr

private lemma Ioi_eq_iUnion_dyadic {Tmax : ℝ} (hT : 0 < Tmax) :
    Set.Ioi Tmax = ⋃ k : ℕ, Set.Ioc ((2 : ℝ) ^ k * Tmax) ((2 : ℝ) ^ (k + 1) * Tmax) := by
  ext t
  simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
  constructor
  · intro ht
    have hratio : 1 < t / Tmax := (one_lt_div hT).mpr ht
    obtain ⟨k, hk⟩ := exists_nat_gt (Real.log (t / Tmax) / Real.log 2)
    have h2k : t / Tmax < (2 : ℝ) ^ k := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h1 : Real.log (t / Tmax) < (k : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2).mp hk
      rw [← Real.log_pow] at h1
      exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp h1
    -- Take the least m such that t ≤ 2 ^ (m + 1) * Tmax
    open scoped Classical in
    have hex : ∃ m : ℕ, t ≤ (2 : ℝ) ^ (m + 1) * Tmax := by
      refine ⟨k, ?_⟩
      have : t < (2 : ℝ) ^ k * Tmax := (div_lt_iff₀ hT).mp h2k
      have : (2 : ℝ) ^ k * Tmax ≤ (2 : ℝ) ^ (k + 1) * Tmax := by
        rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
      linarith
    have hm_le : t ≤ (2 : ℝ) ^ (Nat.find hex + 1) * Tmax := Nat.find_spec hex
    generalize hm : Nat.find hex = m at hm_le ⊢
    refine ⟨m, ?_, hm_le⟩
    cases m with
    | zero => simpa using ht
    | succ m' =>
      have hlt : ¬ (t ≤ (2 : ℝ) ^ (m' + 1) * Tmax) :=
        Nat.find_min hex (hm.symm ▸ Nat.lt_succ_self m')
      exact lt_of_not_ge hlt
  · rintro ⟨k, h1, _⟩
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    nlinarith

private lemma pairwise_disjoint_dyadic {Tmax : ℝ} (hT : 0 < Tmax) :
    Pairwise (Function.onFun Disjoint fun k : ℕ ↦
      Set.Ioc ((2 : ℝ) ^ k * Tmax) ((2 : ℝ) ^ (k + 1) * Tmax)) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  rw [Function.onFun, Set.disjoint_left]
  intro t hti htj
  have hpow : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j :=
    pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
  have : (2 : ℝ) ^ (i + 1) * Tmax ≤ (2 : ℝ) ^ j * Tmax := by nlinarith
  linarith [hti.2, htj.1]

/-! ### Theorem 2: Short-Interval Parseval Bound -/

/-- Full multiplicative short-interval variance bound, splitting the frequency integral into
small (`|t| ≤ T₁`), medium (`T₁ ≤ |t| ≤ Tmax`), and large (`|t| > Tmax`) ranges using a
mean-value theorem hypothesis `hMVT`. -/
theorem short_interval_parseval_bound
    {C_mvt : ℝ} (hCmvt : 0 < C_mvt)
    (hMVT : ∀ (T : ℝ) (N : ℕ) (a : ℕ → ℂ), 0 < T → 1 ≤ N →
      ∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 N, a n *
        Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))‖ ^ 2 ≤
        C_mvt * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)
    (c : ℕ → ℝ) (X : ℕ) (δ₁ δ₂ T₁ Tmax : ℝ)
    (hX : 4 ≤ X) (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ ≤ δ₂) (_hδ₂ : δ₂ ≤ 1 / 2)
    (hT₁ : 0 < T₁) (hT : T₁ ≤ Tmax)
    (hc0 : ∀ n, 0 ≤ c n) (hc1 : ∀ n, c n ≤ 1) :
    ∫ u in Real.log (X : ℝ)..Real.log (2 * (X : ℝ)),
      (multAvg c X δ₁ (Real.exp u) - multAvg c X δ₂ (Real.exp u)) ^ 2 ≤
    4 * (T₁ ^ 3 * δ₂ ^ 2) +
    4 * (∫ t in T₁..Tmax, ‖dirPolyReal c X t‖ ^ 2) +
    256 * C_mvt * (1 / (Tmax * δ₁ ^ 2 * (X : ℝ)) + 1 / (Tmax * δ₁) ^ 2) := by
  have hX1 : 1 ≤ X := by omega
  have hδ₂_pos : 0 < δ₂ := lt_of_lt_of_le hδ₁ hδ₁₂
  have hTmax_pos : 0 < Tmax := lt_of_lt_of_le hT₁ hT
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  let g : ℝ → ℝ := fun t ↦ ‖(parsevalKernel δ₁ t - parsevalKernel δ₂ t) * dirPolyReal c X t‖ ^ 2
  have hg_nonneg : ∀ t : ℝ, 0 ≤ g t := fun _ ↦ sq_nonneg _
  have hg_int : Integrable g volume := by
    let f : ℝ → ℂ := fun u ↦ ((multAvg c X δ₁ (Real.exp u) - multAvg c X δ₂ (Real.exp u) : ℝ) : ℂ)
    have hf_eq : f = (fun u : ℝ ↦ ((multAvg c X δ₁ (Real.exp u) : ℝ) : ℂ)) -
        (fun u : ℝ ↦ ((multAvg c X δ₂ (Real.exp u) : ℝ) : ℂ)) := by
      ext u; simp [f]
    have hf1 : Integrable f volume := by
      rw [hf_eq]
      exact (multAvg_exp_integrable c hX1 δ₁).sub (multAvg_exp_integrable c hX1 δ₂)
    have hFf2 := memLp_two_fourier_multAvg_diff c hX1 hδ₁ hδ₂_pos
    have hcont : Continuous (𝓕 f) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf1
    have hsq : Integrable (fun ξ : ℝ ↦ ‖𝓕 f ξ‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mp hFf2
    have hfun : (fun ξ : ℝ ↦ ‖𝓕 f ξ‖ ^ 2) = fun ξ : ℝ ↦ g (2 * Real.pi * ξ) := by
      ext ξ
      simp only [g, f, fourier_multAvg_diff c hX1 hδ₁ hδ₂_pos ξ]
    rw [hfun] at hsq
    have hinv := hsq.comp_mul_left' (show (2 * Real.pi)⁻¹ ≠ 0 by positivity)
    refine hinv.congr (ae_of_all _ fun t ↦ ?_)
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    dsimp only
    rw [mul_inv_cancel_left₀ hpi]
  have hparseval : ∫ u in Real.log (X : ℝ)..Real.log (2 * (X : ℝ)),
      (multAvg c X δ₁ (Real.exp u) - multAvg c X δ₂ (Real.exp u)) ^ 2 ≤
      (1 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), g t := by
    have h1 := parseval_multAvg_diff c X δ₁ δ₂ hX hδ₁ hδ₂_pos
    have h2 : ∫ t : ℝ, g t = 2 * ∫ t in Set.Ioi (0 : ℝ), g t :=
      integral_univ_eq_two_mul_Ioi_of_even (parseval_integrand_even c X δ₁ δ₂)
    calc
      ∫ u in Real.log (X : ℝ)..Real.log (2 * (X : ℝ)),
          (multAvg c X δ₁ (Real.exp u) - multAvg c X δ₂ (Real.exp u)) ^ 2
          ≤ (1 / (2 * Real.pi)) * ∫ t : ℝ, g t := h1
      _ = (1 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), g t := by
        rw [h2]; field_simp [Real.pi_ne_zero]
  -- Split `Set.Ioi 0` into `Ioc 0 T₁`, `Ioc T₁ Tmax`, and `Ioi Tmax`
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), g t =
      (∫ t in Set.Ioc 0 T₁, g t) +
      (∫ t in Set.Ioc T₁ Tmax, g t) +
      (∫ t in Set.Ioi Tmax, g t) := by
    have hu1 : Set.Ioi (0 : ℝ) = Set.Ioc 0 T₁ ∪ Set.Ioi T₁ :=
      (Set.Ioc_union_Ioi_eq_Ioi hT₁.le).symm
    have hd1 : Disjoint (Set.Ioc (0 : ℝ) T₁) (Set.Ioi T₁) := Set.Ioc_disjoint_Ioi_same
    have hu2 : Set.Ioi T₁ = Set.Ioc T₁ Tmax ∪ Set.Ioi Tmax :=
      (Set.Ioc_union_Ioi_eq_Ioi hT).symm
    have hd2 : Disjoint (Set.Ioc T₁ Tmax) (Set.Ioi Tmax) := Set.Ioc_disjoint_Ioi_same
    rw [hu1, setIntegral_union hd1 measurableSet_Ioi hg_int.integrableOn hg_int.integrableOn,
      hu2, setIntegral_union hd2 measurableSet_Ioi hg_int.integrableOn hg_int.integrableOn,
      add_assoc]
  -- Bound 1: Small `t ∈ Ioc 0 T₁`
  have hsmall : ∫ t in Set.Ioc 0 T₁, g t ≤ 16 / 3 * (T₁ ^ 3 * δ₂ ^ 2) := by
    have hmono : ∫ t in Set.Ioc 0 T₁, g t ≤ ∫ t in Set.Ioc 0 T₁, (16 * δ₂ ^ 2 * t ^ 2) := by
      refine setIntegral_mono_on hg_int.integrableOn ?_ measurableSet_Ioc fun t ht ↦ ?_
      · exact (Continuous.integrableOn_Ioc (by fun_prop))
      · have hD : ‖dirPolyReal c X t‖ ≤ 4 := norm_dirPolyReal_le c hX hc0 hc1 t
        have hK : ‖parsevalKernel δ₁ t - parsevalKernel δ₂ t‖ ≤ t * δ₂ := by
          simpa [abs_of_pos ht.1] using norm_parsevalKernel_diff_small hδ₁ hδ₁₂ (t := t)
        have hprod : ‖(parsevalKernel δ₁ t - parsevalKernel δ₂ t) * dirPolyReal c X t‖ ≤
            (t * δ₂) * 4 := by
          rw [norm_mul]
          exact mul_le_mul hK hD (norm_nonneg _) (mul_nonneg ht.1.le hδ₂_pos.le)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hprod 2
        calc
          g t ≤ ((t * δ₂) * 4) ^ 2 := hsq
          _ = 16 * δ₂ ^ 2 * t ^ 2 := by ring
    have hcalc : ∫ t in Set.Ioc 0 T₁, (16 * δ₂ ^ 2 * t ^ 2) = 16 / 3 * (T₁ ^ 3 * δ₂ ^ 2) := by
      rw [← intervalIntegral.integral_of_le hT₁.le, intervalIntegral.integral_const_mul,
        integral_pow]
      ring
    linarith
  -- Bound 2: Medium `t ∈ Ioc T₁ Tmax`
  have hmed : ∫ t in Set.Ioc T₁ Tmax, g t ≤ 4 * ∫ t in T₁..Tmax, ‖dirPolyReal c X t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hT, ← integral_const_mul]
    refine setIntegral_mono_on hg_int.integrableOn ?_ measurableSet_Ioc fun t _ ↦ ?_
    · exact (Continuous.integrableOn_Ioc (continuous_const.mul ((continuous_dirPolyReal c X).norm.pow 2)))
    · have hK : ‖parsevalKernel δ₁ t - parsevalKernel δ₂ t‖ ≤ 2 :=
        norm_parsevalKernel_diff_medium hδ₁ hδ₂_pos
      have hsq : ‖parsevalKernel δ₁ t - parsevalKernel δ₂ t‖ ^ 2 ≤ 4 := by
        nlinarith [norm_nonneg (parsevalKernel δ₁ t - parsevalKernel δ₂ t)]
      simp only [g, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  -- Bound 3: Large `t ∈ Ioi Tmax` via dyadic decomposition + `hMVT`
  have hlarge : ∫ t in Set.Ioi Tmax, g t ≤
      C_mvt * (256 / (Tmax * δ₁ ^ 2 * (X : ℝ)) + 1024 / 3 / (Tmax * δ₁) ^ 2) := by
    let S : ℕ → Set ℝ := fun k ↦ Set.Ioc ((2 : ℝ) ^ k * Tmax) ((2 : ℝ) ^ (k + 1) * Tmax)
    have hS_meas : ∀ k, MeasurableSet (S k) := fun _ ↦ measurableSet_Ioc
    have hS_disj : Pairwise (Function.onFun Disjoint S) := pairwise_disjoint_dyadic hTmax_pos
    have hS_union : Set.Ioi Tmax = ⋃ k : ℕ, S k := Ioi_eq_iUnion_dyadic hTmax_pos
    have htsum_eq : ∫ t in Set.Ioi Tmax, g t = ∑' k : ℕ, ∫ t in S k, g t := by
      rw [hS_union]
      exact integral_iUnion hS_meas hS_disj (by rw [← hS_union]; exact hg_int.integrableOn)
    have hterm_le : ∀ k : ℕ, ∫ t in S k, g t ≤
        C_mvt * (128 / (Tmax * δ₁ ^ 2 * (X : ℝ))) * ((1 / 2 : ℝ) ^ k) +
        C_mvt * (256 / (Tmax * δ₁) ^ 2) * ((1 / 4 : ℝ) ^ k) := by
      intro k
      let Tk : ℝ := (2 : ℝ) ^ k * Tmax
      let Tk1 : ℝ := (2 : ℝ) ^ (k + 1) * Tmax
      have hTk_pos : 0 < Tk := by positivity
      have hTk1_pos : 0 < Tk1 := by positivity
      have hTk_le : Tk ≤ Tk1 := by
        simp only [Tk, Tk1, pow_succ]
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
      have hstep1 : ∫ t in S k, g t ≤
          (16 / (Tk * δ₁) ^ 2) * ∫ t in S k, ‖dirPolyReal c X t‖ ^ 2 := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on hg_int.integrableOn ?_ measurableSet_Ioc fun t ht ↦ ?_
        · exact (Continuous.integrableOn_Ioc (continuous_const.mul ((continuous_dirPolyReal c X).norm.pow 2)))
        · have ht_pos : 0 < t := lt_trans hTk_pos ht.1
          have hK : ‖parsevalKernel δ₁ t - parsevalKernel δ₂ t‖ ≤ 4 / (Tk * δ₁) := by
            calc
              ‖parsevalKernel δ₁ t - parsevalKernel δ₂ t‖
                  ≤ 4 / (|t| * δ₁) := norm_parsevalKernel_diff_large hδ₁ hδ₁₂ ht_pos.ne'
              _ = 4 / (t * δ₁) := by rw [abs_of_pos ht_pos]
              _ ≤ 4 / (Tk * δ₁) := by
                gcongr
                exact ht.1.le
          have hK2 : ‖parsevalKernel δ₁ t - parsevalKernel δ₂ t‖ ^ 2 ≤ 16 / (Tk * δ₁) ^ 2 := by
            have := pow_le_pow_left₀ (norm_nonneg _) hK 2
            linarith [show (4 / (Tk * δ₁)) ^ 2 = 16 / (Tk * δ₁) ^ 2 by ring]
          dsimp only [g]
          rw [norm_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right hK2 (sq_nonneg _)
      have hstep2 : ∫ t in S k, ‖dirPolyReal c X t‖ ^ 2 ≤
          ∫ t in (-Tk1)..Tk1, ‖dirPolyReal c X t‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le (by linarith : -Tk1 ≤ Tk1)]
        refine setIntegral_mono_set (Continuous.integrableOn_Ioc ((continuous_dirPolyReal c X).norm.pow 2))
          (ae_of_all _ fun _ ↦ sq_nonneg _) (Eventually.of_forall fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩)
      have hstep3 : ∫ t in (-Tk1)..Tk1, ‖dirPolyReal c X t‖ ^ 2 ≤
          C_mvt * (Tk1 + 4 * (X : ℝ)) * (4 / (X : ℝ)) :=
        dirPolyReal_mvt_bound hCmvt hMVT c hX hc0 hc1 hTk1_pos
      have hcomb : ∫ t in S k, g t ≤
          (16 / (Tk * δ₁) ^ 2) * (C_mvt * (Tk1 + 4 * (X : ℝ)) * (4 / (X : ℝ))) :=
        hstep1.trans (mul_le_mul_of_nonneg_left (hstep2.trans hstep3) (by positivity))
      have halg : (16 / (Tk * δ₁) ^ 2) * (C_mvt * (Tk1 + 4 * (X : ℝ)) * (4 / (X : ℝ))) =
          C_mvt * (128 / (Tmax * δ₁ ^ 2 * (X : ℝ))) * ((1 / 2 : ℝ) ^ k) +
          C_mvt * (256 / (Tmax * δ₁) ^ 2) * ((1 / 4 : ℝ) ^ k) := by
        have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
        have h4k : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
        simp only [Tk, Tk1, pow_succ, one_div, inv_pow, h4k]
        field_simp [h2k, hTmax_pos.ne', hδ₁.ne', hXpos.ne']
        ring
      linarith
    have hsum1 : Summable (fun k : ℕ ↦
        C_mvt * (128 / (Tmax * δ₁ ^ 2 * (X : ℝ))) * ((1 / 2 : ℝ) ^ k)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hsum2 : Summable (fun k : ℕ ↦
        C_mvt * (256 / (Tmax * δ₁) ^ 2) * ((1 / 4 : ℝ) ^ k)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hsum_lhs : Summable (fun k : ℕ ↦ ∫ t in S k, g t) :=
      Summable.of_nonneg_of_le
        (fun k ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ hg_nonneg _)
        hterm_le (hsum1.add hsum2)
    rw [htsum_eq]
    calc
      ∑' k : ℕ, ∫ t in S k, g t
          ≤ ∑' k : ℕ, (C_mvt * (128 / (Tmax * δ₁ ^ 2 * (X : ℝ))) * ((1 / 2 : ℝ) ^ k) +
              C_mvt * (256 / (Tmax * δ₁) ^ 2) * ((1 / 4 : ℝ) ^ k)) :=
        hsum_lhs.tsum_le_tsum hterm_le (hsum1.add hsum2)
      _ = (∑' k : ℕ, C_mvt * (128 / (Tmax * δ₁ ^ 2 * (X : ℝ))) * ((1 / 2 : ℝ) ^ k)) +
          (∑' k : ℕ, C_mvt * (256 / (Tmax * δ₁) ^ 2) * ((1 / 4 : ℝ) ^ k)) :=
        hsum1.tsum_add hsum2
      _ = C_mvt * (128 / (Tmax * δ₁ ^ 2 * (X : ℝ))) * (1 - 1 / 2)⁻¹ +
          C_mvt * (256 / (Tmax * δ₁) ^ 2) * (1 - 1 / 4)⁻¹ := by
        rw [tsum_mul_left, tsum_mul_left,
          tsum_geometric_of_lt_one (by norm_num) (by norm_num),
          tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ = C_mvt * (256 / (Tmax * δ₁ ^ 2 * (X : ℝ)) + 1024 / 3 / (Tmax * δ₁) ^ 2) := by
        ring
  -- Combine all three bounds and divide by `π > 3`
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hmed_nonneg : 0 ≤ ∫ t in T₁..Tmax, ‖dirPolyReal c X t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
  have hterm1 : (1 / Real.pi) * (16 / 3 * (T₁ ^ 3 * δ₂ ^ 2)) ≤ 4 * (T₁ ^ 3 * δ₂ ^ 2) := by
    have hcoeff : (1 / Real.pi) * (16 / 3) ≤ 4 := by
      rw [one_div, inv_mul_eq_div, div_le_iff₀ hpi_pos]
      linarith
    have hpos : 0 ≤ T₁ ^ 3 * δ₂ ^ 2 := by positivity
    nlinarith
  have hterm2 : (1 / Real.pi) * (4 * ∫ t in T₁..Tmax, ‖dirPolyReal c X t‖ ^ 2) ≤
      4 * ∫ t in T₁..Tmax, ‖dirPolyReal c X t‖ ^ 2 := by
    have hpi_ge1 : 1 / Real.pi ≤ 1 := by
      rw [div_le_one hpi_pos]; linarith
    nlinarith
  have hterm3 : (1 / Real.pi) *
      (C_mvt * (256 / (Tmax * δ₁ ^ 2 * (X : ℝ)) + 1024 / 3 / (Tmax * δ₁) ^ 2)) ≤
      256 * C_mvt * (1 / (Tmax * δ₁ ^ 2 * (X : ℝ)) + 1 / (Tmax * δ₁) ^ 2) := by
    have ha : (1 / Real.pi) * 256 ≤ 256 := by
      have : 1 / Real.pi ≤ 1 := by rw [div_le_one hpi_pos]; linarith
      nlinarith
    have hb : (1 / Real.pi) * (1024 / 3) ≤ 256 := by
      rw [one_div, inv_mul_eq_div, div_le_iff₀ hpi_pos]
      linarith
    have hA_nonneg : 0 ≤ C_mvt / (Tmax * δ₁ ^ 2 * (X : ℝ)) := by positivity
    have hB_nonneg : 0 ≤ C_mvt / (Tmax * δ₁) ^ 2 := by positivity
    have hL : (1 / Real.pi) *
        (C_mvt * (256 / (Tmax * δ₁ ^ 2 * (X : ℝ)) + 1024 / 3 / (Tmax * δ₁) ^ 2)) =
        ((1 / Real.pi) * 256) * (C_mvt / (Tmax * δ₁ ^ 2 * (X : ℝ))) +
        ((1 / Real.pi) * (1024 / 3)) * (C_mvt / (Tmax * δ₁) ^ 2) := by ring
    have hR : 256 * C_mvt * (1 / (Tmax * δ₁ ^ 2 * (X : ℝ)) + 1 / (Tmax * δ₁) ^ 2) =
        256 * (C_mvt / (Tmax * δ₁ ^ 2 * (X : ℝ))) +
        256 * (C_mvt / (Tmax * δ₁) ^ 2) := by ring
    rw [hL, hR]
    nlinarith
  calc
    ∫ u in Real.log (X : ℝ)..Real.log (2 * (X : ℝ)),
        (multAvg c X δ₁ (Real.exp u) - multAvg c X δ₂ (Real.exp u)) ^ 2
        ≤ (1 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), g t := hparseval
    _ = (1 / Real.pi) * (∫ t in Set.Ioc 0 T₁, g t) +
        (1 / Real.pi) * (∫ t in Set.Ioc T₁ Tmax, g t) +
        (1 / Real.pi) * (∫ t in Set.Ioi Tmax, g t) := by rw [hsplit]; ring
    _ ≤ (1 / Real.pi) * (16 / 3 * (T₁ ^ 3 * δ₂ ^ 2)) +
        (1 / Real.pi) * (4 * ∫ t in T₁..Tmax, ‖dirPolyReal c X t‖ ^ 2) +
        (1 / Real.pi) * (C_mvt * (256 / (Tmax * δ₁ ^ 2 * (X : ℝ)) +
          1024 / 3 / (Tmax * δ₁) ^ 2)) := by
      gcongr
    _ ≤ 4 * (T₁ ^ 3 * δ₂ ^ 2) +
        4 * (∫ t in T₁..Tmax, ‖dirPolyReal c X t‖ ^ 2) +
        256 * C_mvt * (1 / (Tmax * δ₁ ^ 2 * (X : ℝ)) + 1 / (Tmax * δ₁) ^ 2) := by
      linarith

/-! ### Theorem 3: Cardinality Bridge Lemma -/

/-- Bridge lemma converting an `L²` short-interval variance bound on `[log X, log(2X)]` into an
upper bound on the number of "bad" integers `n ∈ S ⊆ [X, 2X)` where `multAvg c X δ₁` vanishes and
`multAvg c X δ₂` is bounded below by `μ > 0` across `[log n, log(n+1))`. -/
theorem card_bad_of_multAvg_l2 (c : ℕ → ℝ) (X : ℕ) (δ₁ δ₂ V μ : ℝ)
    (S : Finset ℕ) (hX : 1 ≤ X) (hμ : 0 < μ)
    (hS : S ⊆ Finset.Ico X (2 * X))
    (hV : ∫ u in Real.log (X : ℝ)..Real.log (2 * (X : ℝ)),
      (multAvg c X δ₁ (Real.exp u) - multAvg c X δ₂ (Real.exp u)) ^ 2 ≤ V)
    (hbad : ∀ n ∈ S, ∀ u ∈ Set.Ico (Real.log (n : ℝ)) (Real.log ((n : ℝ) + 1)),
      multAvg c X δ₁ (Real.exp u) = 0 ∧ μ ≤ multAvg c X δ₂ (Real.exp u)) :
    (S.card : ℝ) ≤ (2 * (X : ℝ)) * V / μ ^ 2 := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  let f : ℝ → ℝ := fun u ↦ (multAvg c X δ₁ (Real.exp u) - multAvg c X δ₂ (Real.exp u)) ^ 2
  have hf_int : Integrable f volume := by
    let fc : ℝ → ℂ := fun u ↦ ((multAvg c X δ₁ (Real.exp u) - multAvg c X δ₂ (Real.exp u) : ℝ) : ℂ)
    have hfc_eq : fc = (fun u : ℝ ↦ ((multAvg c X δ₁ (Real.exp u) : ℝ) : ℂ)) -
        (fun u : ℝ ↦ ((multAvg c X δ₂ (Real.exp u) : ℝ) : ℂ)) := by
      ext u; simp [fc]
    have hfc2 : MemLp fc 2 volume := by
      rw [hfc_eq]
      exact (multAvg_exp_memLp_two c hX δ₁).sub (multAvg_exp_memLp_two c hX δ₂)
    have hsq := (memLp_two_iff_integrable_sq_norm hfc2.aestronglyMeasurable).mp hfc2
    refine hsq.congr (ae_of_all _ fun u ↦ ?_)
    simp only [f, fc, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hlog_le : Real.log (X : ℝ) ≤ Real.log (2 * (X : ℝ)) := by
    apply Real.log_le_log hXpos
    linarith
  let I : ℕ → Set ℝ := fun n ↦ Set.Ico (Real.log (n : ℝ)) (Real.log ((n : ℝ) + 1))
  have hdisj : (S : Set ℕ).PairwiseDisjoint I := by
    intro m hm n hn hmn
    wlog hlt : m < n generalizing m n
    · exact (this hn hm hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
    rw [Function.onFun, Set.disjoint_left]
    intro u hum hun
    have hm1 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hlog_mn : Real.log ((m : ℝ) + 1) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) hm1
    linarith [hum.2, hun.1]
  have hsub : (⋃ n ∈ S, I n) ⊆ Set.Ico (Real.log (X : ℝ)) (Real.log (2 * (X : ℝ))) := by
    intro u hu
    simp only [Set.mem_iUnion] at hu
    rcases hu with ⟨n, hnS, hu1, hu2⟩
    have hnIco := Finset.mem_Ico.mp (hS hnS)
    have hXn : Real.log (X : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hXpos (Nat.cast_le.mpr hnIco.1)
    have hn2X : (n : ℝ) + 1 ≤ 2 * (X : ℝ) := by
      have : n + 1 ≤ 2 * X := Nat.succ_le_of_lt hnIco.2
      exact_mod_cast this
    have hn2X_log : Real.log ((n : ℝ) + 1) ≤ Real.log (2 * (X : ℝ)) :=
      Real.log_le_log (by positivity) hn2X
    exact ⟨le_trans hXn hu1, lt_of_lt_of_le hu2 hn2X_log⟩
  have hterm : ∀ n ∈ S, μ ^ 2 / (2 * (X : ℝ)) ≤ ∫ u in I n, f u := by
    intro n hnS
    have hnIco := Finset.mem_Ico.mp (hS hnS)
    have hnpos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := le_trans hX hnIco.1
      positivity
    have hlog_diff : 1 / (2 * (X : ℝ)) ≤ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := by
      have h1 : 1 - (((n : ℝ) + 1) / (n : ℝ))⁻¹ ≤ Real.log (((n : ℝ) + 1) / (n : ℝ)) :=
        Real.one_sub_inv_le_log_of_pos (by positivity)
      rw [Real.log_div (by positivity) hnpos.ne'] at h1
      have h2 : 1 - (((n : ℝ) + 1) / (n : ℝ))⁻¹ = 1 / ((n : ℝ) + 1) := by
        field_simp [hnpos.ne', (show (n : ℝ) + 1 ≠ 0 by positivity)]
        ring
      have h3 : (n : ℝ) + 1 ≤ 2 * (X : ℝ) := by
        have : n + 1 ≤ 2 * X := Nat.succ_le_of_lt hnIco.2
        exact_mod_cast this
      have h4 : 1 / (2 * (X : ℝ)) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) h3
      linarith
    have hI_nonneg : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_le_log hnpos (by linarith)
    have hconst : ∫ _u in I n, (μ ^ 2) = μ ^ 2 * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) := by
      rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hI_nonneg,
        intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    have hmono : ∫ _u in I n, (μ ^ 2) ≤ ∫ u in I n, f u := by
      refine setIntegral_mono_on (integrableOn_const (by simp [I])) hf_int.integrableOn
        measurableSet_Ico fun u hu ↦ ?_
      rcases hbad n hnS u hu with ⟨h0, hge⟩
      simp only [f, h0, zero_sub, neg_sq]
      exact pow_le_pow_left₀ hμ.le hge 2
    have hmul : μ ^ 2 / (2 * (X : ℝ)) ≤ μ ^ 2 * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hlog_diff (sq_nonneg μ)
    linarith
  have hsum_le : (S.card : ℝ) * (μ ^ 2 / (2 * (X : ℝ))) ≤ V := by
    calc
      (S.card : ℝ) * (μ ^ 2 / (2 * (X : ℝ)))
          = ∑ _n ∈ S, (μ ^ 2 / (2 * (X : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ S, ∫ u in I n, f u := Finset.sum_le_sum hterm
      _ = ∫ u in (⋃ n ∈ S, I n), f u :=
        (integral_biUnion_finset S (fun _ _ ↦ measurableSet_Ico) hdisj
          (fun _ _ ↦ hf_int.integrableOn)).symm
      _ ≤ ∫ u in Set.Ico (Real.log (X : ℝ)) (Real.log (2 * (X : ℝ))), f u :=
        setIntegral_mono_set hf_int.integrableOn (ae_of_all _ fun _ ↦ sq_nonneg _)
          (Eventually.of_forall hsub)
      _ = ∫ u in Real.log (X : ℝ)..Real.log (2 * (X : ℝ)), f u := by
        rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlog_le]
      _ ≤ V := hV
  have hμ2 : 0 < μ ^ 2 := sq_pos_of_pos hμ
  rw [le_div_iff₀ hμ2]
  have h2X : 0 < 2 * (X : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hsum_le h2X.le
  have hlhs : (S.card : ℝ) * (μ ^ 2 / (2 * (X : ℝ))) * (2 * (X : ℝ)) = (S.card : ℝ) * μ ^ 2 := by
    field_simp [h2X.ne']
  linarith

end Ws54
end
end

/-! ### Upstream module `Erdos1201/Ws54Primes.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-! # WS54 Prime Sums & Elementary Turán–Kubilius -/

section

open _root_.Finset

namespace Ws54

/-! ### Chebyshev upper bound on `π(x)` -/

theorem chebyshev_pi_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ C * x / Real.log x := by
  refine ⟨2 * Real.log 4 + 2, by positivity, fun x hx ↦ ?_⟩
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos hx1
  have hpi := Chebyshev.pi_le_log4_mul_div hx1
  have hsqrt_log : Real.log √x = Real.log x / 2 := Real.log_sqrt hx0.le
  have hlog_le : Real.log x ≤ 2 * √x := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx0)
    linarith [hsqrt_log]
  have hsqrt_le : √x ≤ 2 * x / Real.log x := by
    rw [le_div_iff₀ hlog]
    calc
      √x * Real.log x ≤ √x * (2 * √x) :=
        mul_le_mul_of_nonneg_left hlog_le (Real.sqrt_nonneg x)
      _ = 2 * (√x * √x) := by ring
      _ = 2 * x := by rw [Real.mul_self_sqrt hx0.le]
  calc
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ Real.log 4 * x / Real.log √x + √x := hpi
    _ = 2 * Real.log 4 * x / Real.log x + √x := by
      rw [hsqrt_log]
      ring
    _ ≤ 2 * Real.log 4 * x / Real.log x + 2 * x / Real.log x := by linarith
    _ = (2 * Real.log 4 + 2) * x / Real.log x := by ring

/-! ### Elementary harmonic and reciprocal-square bounds -/

private lemma harmonic_Ioc_le_log (M N : ℕ) (hM : 1 ≤ M) (hMN : M ≤ N) :
    ∑ n ∈ Finset.Ioc M N, (1 : ℝ) / (n : ℝ) ≤ Real.log ((N : ℝ) / (M : ℝ)) := by
  induction N, hMN using Nat.le_induction with
  | base =>
    simp [div_self (show (M : ℝ) ≠ 0 by positivity)]
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      have h2 : Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) =
          -Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
        rw [← Real.log_inv, inv_div]
      rw [h2] at h1
      have h3 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
        push_cast
        field_simp
        ring
      linarith
    rw [Finset.sum_Ioc_succ_top hk]
    calc
      ∑ n ∈ Finset.Ioc M k, (1 : ℝ) / (n : ℝ) + (1 : ℝ) / ((k + 1 : ℕ) : ℝ)
        ≤ Real.log ((k : ℝ) / (M : ℝ)) + Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) :=
          add_le_add ih hstep
      _ = Real.log (((k : ℝ) / (M : ℝ)) * (((k + 1 : ℕ) : ℝ) / (k : ℝ))) :=
          (Real.log_mul (div_pos hk_pos hM_pos).ne' (div_pos hk1_pos hk_pos).ne').symm
      _ = Real.log (((k + 1 : ℕ) : ℝ) / (M : ℝ)) := by
          congr 1
          field_simp

theorem harmonic_Ioc_le (M N : ℕ) (hM : 1 ≤ M) (hMN : M ≤ N) :
    ∑ n ∈ Finset.Ioc M N, (1 : ℝ) / (n : ℝ) ≤ Real.log ((N : ℝ) / (M : ℝ)) + 1 / (M : ℝ) := by
  have h1 := harmonic_Ioc_le_log M N hM hMN
  have h2 : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
  linarith

private lemma recip_sq_Ioc_le (P N : ℕ) (hP : 1 ≤ P) (hPN : P ≤ N) :
    ∑ n ∈ Finset.Ioc P N, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 / (P : ℝ) - 1 / (N : ℝ) := by
  induction N, hPN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
      have hdiff : 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) =
          1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
        push_cast
        field_simp
        ring
      rw [hdiff]
      gcongr
      rw [sq]
      gcongr
      omega
    rw [Finset.sum_Ioc_succ_top hk]
    linarith

theorem prime_recip_sq_sum_le (P N : ℕ) (hP : 2 ≤ P) :
    ∑ p ∈ (Finset.Ioc P N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 2 / (P : ℝ) := by
  have hsub :
      ∑ p ∈ (Finset.Ioc P N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2) ≤
      ∑ n ∈ Finset.Ioc P N, (1 : ℝ) / ((n : ℝ) ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
  rcases le_or_gt N P with hNP | hPN
  · rw [Finset.Ioc_eq_empty_of_le hNP, Finset.filter_empty, Finset.sum_empty]
    positivity
  · have h1 := recip_sq_Ioc_le P N (by omega) hPN.le
    have h2 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    have h3 : (0 : ℝ) ≤ 1 / (P : ℝ) := by positivity
    have h4 : (2 : ℝ) / (P : ℝ) = 2 * (1 / (P : ℝ)) := by ring
    linarith

/-! ### Mertens' First Theorem -/

private lemma log_factorial_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (n.factorial : ℝ) ∧
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  constructor
  · have hst := Stirling.le_log_factorial_stirling (n := n) (by omega)
    have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have hlog2pi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg h2pi
    linarith
  · have hfac_le : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
      exact_mod_cast Nat.factorial_le_pow n
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    calc
      Real.log (n.factorial : ℝ) ≤ Real.log ((n : ℝ) ^ n) := Real.log_le_log hfac_pos hfac_le
      _ = (n : ℝ) * Real.log (n : ℝ) := Real.log_pow (n : ℝ) n

private lemma sum_inv_mul_sqrt_le (n : ℕ) :
    ∑ m ∈ Finset.Icc 2 n, (1 : ℝ) / ((m : ℝ) * √(m : ℝ)) ≤ 2 := by
  rcases lt_or_ge n 2 with hn | hn
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    norm_num
  · have htele :
        ∑ m ∈ Finset.Icc 2 n, (1 : ℝ) / ((m : ℝ) * √(m : ℝ)) ≤
        2 / √(1 : ℝ) - 2 / √(n : ℝ) := by
      induction n, hn using Nat.le_induction with
      | base =>
        simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_ofNat, Real.sqrt_one, div_one]
        have hsqrt2_pos : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
        have hsq2 : √(2 : ℝ) * √(2 : ℝ) = 2 := Real.mul_self_sqrt (by norm_num)
        have hdiv2 : (2 : ℝ) / √(2 : ℝ) = √(2 : ℝ) := by
          rw [div_eq_iff hsqrt2_pos.ne']
          linarith
        have hge : (5 / 4 : ℝ) ≤ √(2 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
        rw [hdiv2, div_le_iff₀ (by positivity)]
        nlinarith
      | succ k hk ih =>
        have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hsk_pos : 0 < √(k : ℝ) := Real.sqrt_pos.mpr hk_pos
        have hsk1_pos : 0 < √((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1_pos
        have hsk_le : √(k : ℝ) ≤ √((k + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
        have hsq_diff : (√((k + 1 : ℕ) : ℝ) - √(k : ℝ)) * (√((k + 1 : ℕ) : ℝ) + √(k : ℝ)) = 1 := by
          have h1 := Real.mul_self_sqrt hk1_pos.le
          have h2 := Real.mul_self_sqrt hk_pos.le
          push_cast at h1 ⊢
          nlinarith
        have hstep :
            (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * √((k + 1 : ℕ) : ℝ)) ≤
            2 / √(k : ℝ) - 2 / √((k + 1 : ℕ) : ℝ) := by
          have hdenom :
              √(k : ℝ) * √((k + 1 : ℕ) : ℝ) * (√((k + 1 : ℕ) : ℝ) + √(k : ℝ)) ≤
              2 * (((k + 1 : ℕ) : ℝ) * √((k + 1 : ℕ) : ℝ)) := by
            have h1 : √(k : ℝ) * √((k + 1 : ℕ) : ℝ) ≤ √((k + 1 : ℕ) : ℝ) * √((k + 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hsk_le hsk1_pos.le
            have h2 : √((k + 1 : ℕ) : ℝ) * √((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) :=
              Real.mul_self_sqrt hk1_pos.le
            have h3 : √((k + 1 : ℕ) : ℝ) + √(k : ℝ) ≤ 2 * √((k + 1 : ℕ) : ℝ) := by linarith
            calc
              √(k : ℝ) * √((k + 1 : ℕ) : ℝ) * (√((k + 1 : ℕ) : ℝ) + √(k : ℝ))
                ≤ ((k + 1 : ℕ) : ℝ) * (2 * √((k + 1 : ℕ) : ℝ)) :=
                  mul_le_mul (h1.trans_eq h2) h3 (by positivity) hk1_pos.le
              _ = 2 * (((k + 1 : ℕ) : ℝ) * √((k + 1 : ℕ) : ℝ)) := by ring
          have hdiff_eq :
              2 / √(k : ℝ) - 2 / √((k + 1 : ℕ) : ℝ) =
              2 / (√(k : ℝ) * √((k + 1 : ℕ) : ℝ) * (√((k + 1 : ℕ) : ℝ) + √(k : ℝ))) := by
            have hsum_pos : 0 < √((k + 1 : ℕ) : ℝ) + √(k : ℝ) := by positivity
            field_simp
            linarith [hsq_diff]
          rw [hdiff_eq]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        rw [Finset.sum_Icc_succ_top (by omega)]
        linarith
    have hnonneg : (0 : ℝ) ≤ 2 / √(n : ℝ) := by positivity
    simp only [Real.sqrt_one, div_one] at htele
    linarith

private lemma log_prime_div_mul_sub_one_sum_le (n : ℕ) :
    ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
      Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 8 := by
  have hsub : (Finset.Icc 1 n).filter Nat.Prime ⊆ Finset.Icc 2 n := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨hp.2.two_le, hp.1.2⟩
  have hterm : ∀ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
      Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      4 * ((1 : ℝ) / ((p : ℝ) * √(p : ℝ))) := by
    intro p hp
    have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hp2r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have hlogp : Real.log (p : ℝ) ≤ 2 * √(p : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp_pos)
      have h2 : Real.log √(p : ℝ) = Real.log (p : ℝ) / 2 := Real.log_sqrt hp_pos.le
      linarith
    have hpm1 : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
    have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hsq : √(p : ℝ) * √(p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
    calc
      Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
        ≤ (2 * √(p : ℝ)) / ((p : ℝ) * ((p : ℝ) / 2)) := by
          gcongr
      _ = 4 * ((1 : ℝ) / ((p : ℝ) * √(p : ℝ))) := by
          have hsp : √(p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
          field_simp
          nlinarith [hsq]
  calc
    ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
      ≤ ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
          4 * ((1 : ℝ) / ((p : ℝ) * √(p : ℝ))) := Finset.sum_le_sum hterm
    _ = 4 * ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
          (1 : ℝ) / ((p : ℝ) * √(p : ℝ)) := (Finset.mul_sum ..).symm
    _ ≤ 4 * ∑ m ∈ Finset.Icc 2 n, (1 : ℝ) / ((m : ℝ) * √(m : ℝ)) := by
        gcongr
    _ ≤ 4 * 2 := by
        exact mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_le n) (by norm_num)
    _ = 8 := by norm_num

private lemma log_factorial_eq_sum_padicValNat (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        (padicValNat p n.factorial : ℝ) * Real.log (p : ℝ) := by
  have hfac_ne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hpf : n.factorial.primeFactors = (Finset.Icc 1 n).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      exact ⟨⟨hp.one_le, hp.dvd_factorial.mp hdvd⟩, hp⟩
    · rintro ⟨⟨_, hpn⟩, hp⟩
      exact ⟨hp, hp.dvd_factorial.mpr hpn, hfac_ne⟩
  have hprod : (n.factorial : ℝ) =
      ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        ((p : ℝ) ^ (padicValNat p n.factorial)) := by
    have hnat : n.factorial =
        ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p ^ (n.factorial.factorization p) := by
      rw [← hpf, ← Nat.prod_factorization_eq_prod_primeFactors,
        Nat.prod_factorization_pow_eq_self hfac_ne]
    conv_lhs => rw [hnat]
    push_cast
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [Nat.factorization_def _ (Finset.mem_filter.mp hp).2]
  rw [hprod, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Real.log_pow]
  · intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by
      exact_mod_cast (Finset.mem_filter.mp hp).2.pos
    exact (pow_pos hp_pos _).ne'

private lemma mertens_first_nat {n : ℕ} (hn : 1 ≤ n) :
    |∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) -
      Real.log (n : ℝ)| ≤ 9 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let Ps := (Finset.Icc 1 n).filter Nat.Prime
  -- Decompose padicValNat p (n!) = n / p + padicValNat p ((n / p)!)
  have hval : ∀ p ∈ Ps,
      (padicValNat p n.factorial : ℝ) =
        ((n / p : ℕ) : ℝ) + (padicValNat p (n / p).factorial : ℝ) := by
    intro p hp
    have : Fact p.Prime := ⟨(Finset.mem_filter.mp hp).2⟩
    have h1 : padicValNat p n.factorial = padicValNat p (p * (n / p)).factorial :=
      (padicValNat_mul_div_factorial n).symm
    have h2 : padicValNat p (p * (n / p)).factorial =
        padicValNat p (n / p).factorial + n / p :=
      padicValNat_factorial_mul (n / p)
    have h3 : padicValNat p n.factorial = n / p + padicValNat p (n / p).factorial := by
      omega
    exact_mod_cast h3
  have hlogfac :
      Real.log (n.factorial : ℝ) =
        ∑ p ∈ Ps, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) +
        ∑ p ∈ Ps, (padicValNat p (n / p).factorial : ℝ) * Real.log (p : ℝ) := by
    rw [log_factorial_eq_sum_padicValNat, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [hval p hp, add_mul]
  -- Define the two error sums
  let E1 : ℝ := (1 / (n : ℝ)) *
      ∑ p ∈ Ps, ((n : ℝ) / (p : ℝ) - ((n / p : ℕ) : ℝ)) * Real.log (p : ℝ)
  let E2 : ℝ := (1 / (n : ℝ)) *
      ∑ p ∈ Ps, (padicValNat p (n / p).factorial : ℝ) * Real.log (p : ℝ)
  have hM_eq :
      ∑ p ∈ Ps, Real.log (p : ℝ) / (p : ℝ) - Real.log (n.factorial : ℝ) / (n : ℝ) =
        E1 - E2 := by
    have hsum1 :
        ∑ p ∈ Ps, Real.log (p : ℝ) / (p : ℝ) =
          (1 / (n : ℝ)) * ∑ p ∈ Ps, ((n : ℝ) / (p : ℝ)) * Real.log (p : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      field_simp
    rw [hsum1, hlogfac]
    simp only [E1, E2]
    have hsub_eq :
        ∑ p ∈ Ps, ((n : ℝ) / (p : ℝ) - ((n / p : ℕ) : ℝ)) * Real.log (p : ℝ) =
        ∑ p ∈ Ps, ((n : ℝ) / (p : ℝ)) * Real.log (p : ℝ) -
        ∑ p ∈ Ps, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsub_eq]
    ring
  -- Bound E1 ∈ [0, log 4]
  have hE1_nonneg : 0 ≤ E1 := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun p hp ↦ ?_)
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
    have hdiv_le : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / (p : ℝ) := Nat.cast_div_le
    exact mul_nonneg (by linarith) hlogp
  have hE1_le : E1 ≤ Real.log 4 := by
    have hsum_le :
        ∑ p ∈ Ps, ((n : ℝ) / (p : ℝ) - ((n / p : ℕ) : ℝ)) * Real.log (p : ℝ) ≤
          ∑ p ∈ Ps, Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
      have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
      have hrem : (n : ℝ) / (p : ℝ) - ((n / p : ℕ) : ℝ) ≤ 1 := by
        have hmod := Nat.div_add_mod n p
        have hmod_lt : ((n % p : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast Nat.mod_lt n hp_prime.pos
        have hcast : (n : ℝ) = (p : ℝ) * ((n / p : ℕ) : ℝ) + ((n % p : ℕ) : ℝ) := by
          exact_mod_cast hmod.symm
        rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
        linarith
      nlinarith
    have htheta_eq : ∑ p ∈ Ps, Real.log (p : ℝ) = Chebyshev.theta (n : ℝ) := by
      rw [Chebyshev.theta, Nat.floor_natCast]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext p
      simp only [Ps, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      exact ⟨fun ⟨⟨_, h2⟩, hp⟩ ↦ ⟨⟨hp.pos, h2⟩, hp⟩, fun ⟨⟨_, h2⟩, hp⟩ ↦ ⟨⟨hp.one_le, h2⟩, hp⟩⟩
    have htheta_le : Chebyshev.theta (n : ℝ) ≤ Real.log 4 * (n : ℝ) :=
      Chebyshev.theta_le_log4_mul_x hn_pos.le
    calc
      E1 ≤ (1 / (n : ℝ)) * ∑ p ∈ Ps, Real.log (p : ℝ) := by
        exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (1 / (n : ℝ)) * Chebyshev.theta (n : ℝ) := by rw [htheta_eq]
      _ ≤ (1 / (n : ℝ)) * (Real.log 4 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left htheta_le (by positivity)
      _ = Real.log 4 := by field_simp
  -- Bound E2 ∈ [0, 8]
  have hE2_nonneg : 0 ≤ E2 := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun p hp ↦ ?_)
    have hlogp : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
    positivity
  have hE2_le : E2 ≤ 8 := by
    have hterm_le : ∀ p ∈ Ps,
        (padicValNat p (n / p).factorial : ℝ) * Real.log (p : ℝ) ≤
          (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
      intro p hp
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      have : Fact p.Prime := ⟨hp_prime⟩
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
      have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
        linarith
      have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
      have hval_le : ((p : ℝ) - 1) * (padicValNat p (n / p).factorial : ℝ) ≤ ((n / p : ℕ) : ℝ) := by
        rcases eq_or_ne (n / p) 0 with h0 | hne
        · simp [h0]
        · have hlt := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hne
          have hcast : ((p - 1 : ℕ) : ℝ) * (padicValNat p (n / p).factorial : ℝ) ≤
              ((n / p : ℕ) : ℝ) := by
            exact_mod_cast hlt.le
          rwa [Nat.cast_sub hp_prime.one_le, Nat.cast_one] at hcast
      have hdiv_le : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / (p : ℝ) := Nat.cast_div_le
      have hv : (padicValNat p (n / p).factorial : ℝ) ≤
          (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        rw [le_div_iff₀ (mul_pos hp_pos hpm1_pos)]
        have h1 : ((p : ℝ) - 1) * (padicValNat p (n / p).factorial : ℝ) ≤ (n : ℝ) / (p : ℝ) :=
          hval_le.trans hdiv_le
        have h2 := (le_div_iff₀ hp_pos).mp h1
        linarith
      calc
        (padicValNat p (n / p).factorial : ℝ) * Real.log (p : ℝ)
          ≤ ((n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_right hv hlogp
        _ = (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by ring
    calc
      E2 ≤ (1 / (n : ℝ)) * ∑ p ∈ Ps,
            (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by positivity)
      _ = ∑ p ∈ Ps, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
          rw [← Finset.mul_sum, ← mul_assoc, one_div_mul_cancel hn_pos.ne', one_mul]
      _ ≤ 8 := log_prime_div_mul_sub_one_sum_le n
  -- Combine with Stirling/factorial bounds
  have hlog4_le : Real.log 4 ≤ 8 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  have hfac := log_factorial_bounds hn
  have hfac_div_lo : Real.log (n : ℝ) - 1 ≤ Real.log (n.factorial : ℝ) / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    linarith [hfac.1]
  have hfac_div_hi : Real.log (n.factorial : ℝ) / (n : ℝ) ≤ Real.log (n : ℝ) := by
    rw [div_le_iff₀ hn_pos]
    linarith [hfac.2]
  rw [abs_le]
  constructor <;> linarith

theorem mertens_first :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log p / (p : ℝ) - Real.log x| ≤ C := by
  refine ⟨10, by norm_num, fun x hx ↦ ?_⟩
  have hx0 : 0 ≤ x := by linarith
  have hn2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx
  have hn1 : 1 ≤ ⌊x⌋₊ := by omega
  have hn_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by positivity
  have hnat := mertens_first_nat hn1
  have hlog_diff : 0 ≤ Real.log x - Real.log (⌊x⌋₊ : ℝ) ∧
      Real.log x - Real.log (⌊x⌋₊ : ℝ) ≤ 1 := by
    constructor
    · have : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
        Real.log_le_log hn_pos (Nat.floor_le hx0)
      linarith
    · rw [← Real.log_div (by linarith : x ≠ 0) hn_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < x) hn_pos)
      have h2 : x / (⌊x⌋₊ : ℝ) - 1 ≤ 1 := by
        have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
        have hge : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hn1
        rw [sub_le_iff_le_add, div_le_iff₀ hn_pos]
        linarith
      linarith
  rw [abs_le] at hnat ⊢
  constructor <;> linarith

/-! ### Mertens' Second Theorem & Interval Corollary -/

private lemma hasDerivAt_neg_inv_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun u : ℝ ↦ -(Real.log u)⁻¹) (1 / (t * Real.log t ^ 2)) t := by
  have ht0 : t ≠ 0 := by linarith
  have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
  have h2 : HasDerivAt (fun u ↦ (Real.log u)⁻¹) (-(t⁻¹) / Real.log t ^ 2) t :=
    h1.inv hlog0
  have h3 : HasDerivAt (fun u ↦ -(Real.log u)⁻¹) (-(-(t⁻¹) / Real.log t ^ 2)) t := h2.neg
  convert h3 using 1
  field_simp

private lemma hasDerivAt_log_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun u : ℝ ↦ Real.log (Real.log u)) (1 / (t * Real.log t)) t := by
  have ht0 : t ≠ 0 := by linarith
  have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
  have h2 := h1.log hlog0
  convert h2 using 1
  field_simp

private lemma integrableOn_inv_mul_log_sq {a : ℝ} (ha : 1 < a) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ 1 / (t * Real.log t ^ 2)) (Set.Ioi a) := by
  refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg'
    (g := fun u ↦ -(Real.log u)⁻¹) (l := 0) ?_ ?_ ?_
  · intro t ht
    exact hasDerivAt_neg_inv_log (ha.trans_le ht)
  · intro t ht
    have ht1 : 1 < t := ha.trans ht
    have hlog : 0 < Real.log t := Real.log_pos ht1
    positivity
  · simpa using Real.tendsto_log_atTop.inv_tendsto_atTop.neg

private lemma integral_Ioi_inv_mul_log_sq {a : ℝ} (ha : 1 < a) :
    ∫ t in Set.Ioi a, 1 / (t * Real.log t ^ 2) = 1 / Real.log a := by
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
    (g := fun u ↦ -(Real.log u)⁻¹) (l := 0)
    (fun t ht ↦ hasDerivAt_neg_inv_log (ha.trans_le ht))
    (fun t ht ↦ by
      have ht1 : 1 < t := ha.trans ht
      have hlog : 0 < Real.log t := Real.log_pos ht1
      positivity)
    (by simpa using Real.tendsto_log_atTop.inv_tendsto_atTop.neg)
  rw [h]
  simp [one_div]

theorem mertens_second :
    ∃ (B C : ℝ), 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
        Real.log (Real.log x) - B| ≤ C / Real.log x := by
  obtain ⟨C1, hC1, hM1⟩ := mertens_first
  let c : ℕ → ℝ := fun k ↦ if k.Prime then Real.log (k : ℝ) / (k : ℝ) else 0
  let A : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k
  let R : ℝ → ℝ := fun t ↦ A t - Real.log t
  let g : ℝ → ℝ := fun t ↦ R t / (t * Real.log t ^ 2)
  have hc0 : c 0 = 0 := by simp [c, Nat.not_prime_zero]
  have hc1 : c 1 = 0 := by simp [c, Nat.not_prime_one]
  have hA_eq : ∀ t : ℝ, A t =
      ∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
    intro t
    simp only [A, c, Finset.sum_filter]
    rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons]
    simp only [Nat.not_prime_zero, ↓reduceIte, zero_add]
    rfl
  have hR_bdd : ∀ t : ℝ, 2 ≤ t → |R t| ≤ C1 := by
    intro t ht
    simpa [R, hA_eq t] using hM1 t ht
  -- Integrability of g on Set.Ioi 2
  have hg_loc_A : MeasureTheory.LocallyIntegrableOn
      (fun t : ℝ ↦ (1 / (t * Real.log t ^ 2)) * A t) (Set.Ici (2 : ℝ)) := by
    refine locallyIntegrableOn_mul_sum_Icc c (by norm_num) ?_
    refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ici
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le (by norm_num) ht
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have hden : t * Real.log t ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 2 hlog0)
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hg_loc_log : MeasureTheory.LocallyIntegrableOn
      (fun t : ℝ ↦ 1 / (t * Real.log t)) (Set.Ici (2 : ℝ)) := by
    refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ici
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le (by norm_num) ht
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have hden : t * Real.log t ≠ 0 := mul_ne_zero ht0 hlog0
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hg_meas : MeasureTheory.AEStronglyMeasurable g
      (MeasureTheory.volume.restrict (Set.Ioi (2 : ℝ))) := by
    have hsub := (hg_loc_A.sub hg_loc_log).aestronglyMeasurable.mono_set Set.Ioi_subset_Ici_self
    refine hsub.congr ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := lt_trans (by norm_num) ht
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    simp only [Pi.sub_apply, g, R]
    field_simp
  have hg_int_Ioi2 : MeasureTheory.IntegrableOn g (Set.Ioi (2 : ℝ)) := by
    refine MeasureTheory.Integrable.mono'
      ((integrableOn_inv_mul_log_sq (a := 2) (by norm_num)).const_mul C1)
      hg_meas ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht2 : 2 ≤ t := le_of_lt ht
    have ht1 : 1 < t := by linarith
    have ht0 : 0 < t := by linarith
    have hlog0 : 0 < Real.log t := Real.log_pos ht1
    rw [Real.norm_eq_abs]
    simp only [g, abs_div, abs_of_pos (mul_pos ht0 (pow_pos hlog0 2))]
    calc
      |R t| / (t * Real.log t ^ 2) ≤ C1 / (t * Real.log t ^ 2) :=
        div_le_div_of_nonneg_right (hR_bdd t ht2) (by positivity)
      _ = C1 * (1 / (t * Real.log t ^ 2)) := by ring
  let I_inf : ℝ := ∫ t in Set.Ioi (2 : ℝ), g t
  refine ⟨1 - Real.log (Real.log 2) + I_inf, 2 * C1, by positivity, fun x hx ↦ ?_⟩
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  -- Apply Abel summation with f(t) = (log t)⁻¹
  have hsum_lhs :
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, (Real.log (k : ℝ))⁻¹ * c k := by
    rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons]
    simp only [Nat.cast_zero, hc0, mul_zero, zero_add]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k.Prime
    · have hlogk : Real.log (k : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast hk.one_lt)).ne'
      simp only [c, hk, ↓reduceIte]
      field_simp
    · simp [c, hk]
  have hderiv_inv_log : ∀ t : ℝ, 1 < t →
      deriv (fun u ↦ (Real.log u)⁻¹) t = -(t * Real.log t ^ 2)⁻¹ := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht).ne'
    have hd : HasDerivAt (fun u ↦ (Real.log u)⁻¹) (-(t * Real.log t ^ 2)⁻¹) t := by
      have h1 := (Real.hasDerivAt_log ht0).inv hlog0
      rwa [show -t⁻¹ / Real.log t ^ 2 = -(t * Real.log t ^ 2)⁻¹ by field_simp] at h1
    exact hd.deriv
  have habel :
      ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, (Real.log (k : ℝ))⁻¹ * c k =
        (Real.log x)⁻¹ * A x -
          ∫ t in Set.Ioc (2 : ℝ) x, deriv (fun u ↦ (Real.log u)⁻¹) t * A t := by
    refine sum_mul_eq_sub_integral_mul₁ c hc0 hc1 x (f := fun u ↦ (Real.log u)⁻¹) ?_ ?_
    · intro t ht
      have ht1 : 1 < t := lt_of_lt_of_le (by norm_num) ht.1
      have ht0 : t ≠ 0 := by linarith
      have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
      fun_prop
    · refine (ContinuousOn.integrableOn_Icc (f := fun t ↦ -(t * Real.log t ^ 2)⁻¹) fun t ht ↦ ?_).congr_fun
        (fun t ht ↦ (hderiv_inv_log t (lt_of_lt_of_le (by norm_num) ht.1)).symm) measurableSet_Icc
      have ht1 : 1 < t := lt_of_lt_of_le (by norm_num) ht.1
      have ht0 : t ≠ 0 := by linarith
      have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
      have hden : t * Real.log t ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 2 hlog0)
      exact ContinuousAt.continuousWithinAt (by fun_prop)
  -- Rewrite the Abel integral as ∫_{2}^x A(t)/(t log^2 t)
  have hint_eq :
      -(∫ t in Set.Ioc (2 : ℝ) x, deriv (fun u ↦ (Real.log u)⁻¹) t * A t) =
        ∫ t in Set.Ioc (2 : ℝ) x, (1 / (t * Real.log t)) + g t := by
    rw [← MeasureTheory.integral_neg]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have ht1 : 1 < t := lt_trans (by norm_num) ht.1
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    rw [hderiv_inv_log t ht1]
    simp only [g, R]
    field_simp
    ring
  -- Integrability on Set.Ioc 2 x
  have hlog_int_Ioc : MeasureTheory.IntegrableOn (fun t : ℝ ↦ 1 / (t * Real.log t))
      (Set.Ioc (2 : ℝ) x) :=
    (hg_loc_log.integrableOn_compact_subset Set.Icc_subset_Ici_self isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hg_int_Ioc : MeasureTheory.IntegrableOn g (Set.Ioc (2 : ℝ) x) :=
    hg_int_Ioi2.mono_set (Set.Ioc_subset_Ioi_self)
  have hg_int_Ioix : MeasureTheory.IntegrableOn g (Set.Ioi x) :=
    hg_int_Ioi2.mono_set (Set.Ioi_subset_Ioi hx)
  -- Evaluate ∫_{2}^x 1/(t log t) = log (log x) - log (log 2)
  have hint_loglog :
      ∫ t in Set.Ioc (2 : ℝ) x, 1 / (t * Real.log t) =
        Real.log (Real.log x) - Real.log (Real.log 2) := by
    rw [← intervalIntegral.integral_of_le hx]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u ↦ Real.log (Real.log u)) ?_ ?_
    · intro t ht
      rw [Set.uIcc_of_le hx] at ht
      exact hasDerivAt_log_log (lt_of_lt_of_le (by norm_num) ht.1)
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
      exact hlog_int_Ioc
  -- Split ∫_{Ioi 2} g = ∫_{Ioc 2 x} g + ∫_{Ioi x} g
  have hsplit : I_inf = (∫ t in Set.Ioc (2 : ℝ) x, g t) + ∫ t in Set.Ioi x, g t := by
    have hunion : Set.Ioi (2 : ℝ) = Set.Ioc (2 : ℝ) x ∪ Set.Ioi x :=
      (Set.Ioc_union_Ioi_eq_Ioi hx).symm
    have hdisj : Disjoint (Set.Ioc (2 : ℝ) x) (Set.Ioi x) := by
      rw [Set.disjoint_left]
      intro t ht1 ht2
      exact not_lt.mpr ht1.2 ht2
    dsimp only [I_inf]
    rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hg_int_Ioc hg_int_Ioix]
  -- Bound the tail |∫_{Ioi x} g| ≤ C1 / log x
  have htail : |∫ t in Set.Ioi x, g t| ≤ C1 / Real.log x := by
    calc
      |∫ t in Set.Ioi x, g t|
        ≤ ∫ t in Set.Ioi x, |g t| := by
          simpa only [Real.norm_eq_abs] using
            MeasureTheory.norm_integral_le_integral_norm (f := g)
      _ ≤ ∫ t in Set.Ioi x, C1 * (1 / (t * Real.log t ^ 2)) := by
          refine MeasureTheory.setIntegral_mono_on hg_int_Ioix.abs
            ((integrableOn_inv_mul_log_sq hx1).const_mul C1) measurableSet_Ioi fun t ht ↦ ?_
          have ht2 : 2 ≤ t := le_trans hx (le_of_lt ht)
          have ht1 : 1 < t := by linarith
          have ht0 : 0 < t := by linarith
          have hlogt : 0 < Real.log t := Real.log_pos ht1
          simp only [g, abs_div, abs_of_pos (mul_pos ht0 (pow_pos hlogt 2))]
          calc
            |R t| / (t * Real.log t ^ 2) ≤ C1 / (t * Real.log t ^ 2) :=
              div_le_div_of_nonneg_right (hR_bdd t ht2) (by positivity)
            _ = C1 * (1 / (t * Real.log t ^ 2)) := by ring
      _ = C1 * ∫ t in Set.Ioi x, 1 / (t * Real.log t ^ 2) :=
          MeasureTheory.integral_const_mul _ _
      _ = C1 * (1 / Real.log x) := by rw [integral_Ioi_inv_mul_log_sq hx1]
      _ = C1 / Real.log x := by ring
  -- Combine all pieces
  have hident :
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
        Real.log (Real.log x) - (1 - Real.log (Real.log 2) + I_inf) =
      R x / Real.log x - ∫ t in Set.Ioi x, g t := by
    have hint_add :
        ∫ t in Set.Ioc (2 : ℝ) x, (1 / (t * Real.log t)) + g t =
          (∫ t in Set.Ioc (2 : ℝ) x, 1 / (t * Real.log t)) + ∫ t in Set.Ioc (2 : ℝ) x, g t :=
      MeasureTheory.integral_add hlog_int_Ioc hg_int_Ioc
    have hAx : (Real.log x)⁻¹ * A x = 1 + R x / Real.log x := by
      simp only [R]
      field_simp
      ring
    linarith [hsum_lhs, habel, hint_eq, hint_add, hint_loglog, hsplit, hAx]
  rw [hident]
  calc
    |R x / Real.log x - ∫ t in Set.Ioi x, g t|
      ≤ |R x / Real.log x| + |∫ t in Set.Ioi x, g t| := abs_sub _ _
    _ = |R x| / Real.log x + |∫ t in Set.Ioi x, g t| := by
        rw [abs_div, abs_of_pos hlogx]
    _ ≤ C1 / Real.log x + C1 / Real.log x :=
        add_le_add (div_le_div_of_nonneg_right (hR_bdd x hx) hlogx.le) htail
    _ = 2 * C1 / Real.log x := by ring

theorem mertens_prime_recip_Ioc :
    ∃ C : ℝ, 0 < C ∧ ∀ (y x : ℝ), 2 ≤ y → y ≤ x →
      |∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
        Real.log (Real.log x / Real.log y)| ≤ C / Real.log y := by
  obtain ⟨B, C, hC, hM2⟩ := mertens_second
  refine ⟨2 * C, by positivity, fun y x hy hyx ↦ ?_⟩
  have hx : 2 ≤ x := hy.trans hyx
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog_le : Real.log y ≤ Real.log x := Real.log_le_log (by linarith) hyx
  have hfl_y : 1 ≤ ⌊y⌋₊ := by
    have : 2 ≤ ⌊y⌋₊ := Nat.le_floor hy
    omega
  have hfl_le : ⌊y⌋₊ ≤ ⌊x⌋₊ := Nat.floor_le_floor hyx
  have hsum_split :
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
        ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) +
        ∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    rw [← Finset.sum_union]
    · congr 1
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · intro ⟨⟨h1, h2⟩, hp⟩
        rcases le_or_gt p ⌊y⌋₊ with hpy | hpy
        · exact Or.inl ⟨⟨h1, hpy⟩, hp⟩
        · exact Or.inr ⟨⟨hpy, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, h2.trans hfl_le⟩, hp⟩
        · exact ⟨⟨by omega, h2⟩, hp⟩
    · rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp1 hp2
      omega
  have hdiff :
      ∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
        Real.log (Real.log x / Real.log y) =
      (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
        Real.log (Real.log x) - B) -
      (∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
        Real.log (Real.log y) - B) := by
    rw [Real.log_div hlogx.ne' hlogy.ne']
    linarith
  rw [hdiff]
  calc
    |(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
        Real.log (Real.log x) - B) -
      (∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
        Real.log (Real.log y) - B)|
      ≤ |∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
          Real.log (Real.log x) - B| +
        |∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
          Real.log (Real.log y) - B| := abs_sub _ _
    _ ≤ C / Real.log x + C / Real.log y := add_le_add (hM2 x hx) (hM2 y hy)
    _ ≤ C / Real.log y + C / Real.log y := by
        gcongr
    _ = 2 * C / Real.log y := by ring

/-! ### Exact divisor count in `(A, 2A]` & Elementary Turán–Kubilius -/

private lemma card_Ioc_multiples (A d : ℕ) (hd : 1 ≤ d) :
    #((Finset.Ioc A (2 * A)).filter fun a ↦ d ∣ a) = 2 * A / d - A / d := by
  have hd_pos : 0 < d := by omega
  have hbij :
      #((Finset.Ioc A (2 * A)).filter fun a ↦ d ∣ a) =
        #(Finset.Ioc (A / d) (2 * A / d)) := by
    symm
    refine Finset.card_bij (fun k _ ↦ d * k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Ioc, Finset.mem_filter] at hk ⊢
      refine ⟨⟨?_, ?_⟩, dvd_mul_right d k⟩
      · have h1 := (Nat.div_lt_iff_lt_mul hd_pos).mp hk.1
        linarith
      · have h2 := (Nat.le_div_iff_mul_le hd_pos).mp hk.2
        linarith
    · intro k1 _ k2 _ h
      exact Nat.eq_of_mul_eq_mul_left hd_pos h
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_Ioc] at ha
      obtain ⟨k, rfl⟩ := ha.2
      refine ⟨k, ?_, rfl⟩
      simp only [Finset.mem_Ioc]
      refine ⟨(Nat.div_lt_iff_lt_mul hd_pos).mpr (by linarith),
        (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith)⟩
  rw [hbij, Nat.card_Ioc]

private lemma card_Ioc_multiples_bounds (A d : ℕ) (hd : 1 ≤ d) :
    (A : ℝ) / (d : ℝ) - 1 ≤ (#((Finset.Ioc A (2 * A)).filter fun a ↦ d ∣ a) : ℝ) ∧
    (#((Finset.Ioc A (2 * A)).filter fun a ↦ d ∣ a) : ℝ) ≤ (A : ℝ) / (d : ℝ) + 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  rw [card_Ioc_multiples A d hd]
  have hle : A / d ≤ 2 * A / d := Nat.div_le_div_right (by omega)
  rw [Nat.cast_sub hle]
  have h1 : (A : ℝ) / (d : ℝ) - 1 ≤ ((A / d : ℕ) : ℝ) ∧
      ((A / d : ℕ) : ℝ) ≤ (A : ℝ) / (d : ℝ) := by
    refine ⟨?_, Nat.cast_div_le⟩
    have hmod := Nat.div_add_mod A d
    have hlt : ((A % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast Nat.mod_lt A (by omega)
    have hcast : (A : ℝ) = (d : ℝ) * ((A / d : ℕ) : ℝ) + ((A % d : ℕ) : ℝ) := by
      exact_mod_cast hmod.symm
    rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
    linarith
  have h2 : (2 * A : ℝ) / (d : ℝ) - 1 ≤ ((2 * A / d : ℕ) : ℝ) ∧
      ((2 * A / d : ℕ) : ℝ) ≤ (2 * A : ℝ) / (d : ℝ) := by
    refine ⟨?_, by exact_mod_cast (Nat.cast_div_le (m := 2 * A) (n := d) (α := ℝ))⟩
    have hmod := Nat.div_add_mod (2 * A) d
    have hlt : (((2 * A) % d : ℕ) : ℝ) < (d : ℝ) := by
      exact_mod_cast Nat.mod_lt (2 * A) (by omega)
    have hcast : (2 * A : ℝ) = (d : ℝ) * ((2 * A / d : ℕ) : ℝ) + (((2 * A) % d : ℕ) : ℝ) := by
      exact_mod_cast hmod.symm
    rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
    linarith
  have htwo : (2 * A : ℝ) / (d : ℝ) - (A : ℝ) / (d : ℝ) = (A : ℝ) / (d : ℝ) := by ring
  constructor <;> linarith

theorem turan_kubilius_missing_primes (P Q A : ℕ) (hP : 2 ≤ P) (hPQ : P < Q) (hA : 1 ≤ A) :
    let S : ℝ := ∑ p ∈ (Finset.Ioc P Q).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
    0 < S →
      (#((Finset.Ioc A (2 * A)).filter fun a ↦
        ∀ p ∈ (Finset.Ioc P Q).filter Nat.Prime, ¬ (p ∣ a)) : ℝ) ≤
        (A : ℝ) / S + 4 * (Q : ℝ) ^ 2 / S ^ 2 := by
  intro S hS
  let I := Finset.Ioc A (2 * A)
  let Ps := (Finset.Ioc P Q).filter Nat.Prime
  let ω : ℕ → ℝ := fun a ↦ ∑ p ∈ Ps, if p ∣ a then (1 : ℝ) else 0
  have hI_card : (#I : ℝ) = (A : ℝ) := by
    simp only [I, Nat.card_Ioc]
    have : 2 * A - A = A := by omega
    exact_mod_cast this
  -- Chebyshev / Markov inequality on the second moment
  have hmarkov :
      S ^ 2 * (#(I.filter fun a ↦ ∀ p ∈ Ps, ¬ (p ∣ a)) : ℝ) ≤
        ∑ a ∈ I, (ω a - S) ^ 2 := by
    have hsub :
        ∑ a ∈ I.filter (fun a ↦ ∀ p ∈ Ps, ¬ (p ∣ a)), (ω a - S) ^ 2 ≤
          ∑ a ∈ I, (ω a - S) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
    have hconst :
        ∑ a ∈ I.filter (fun a ↦ ∀ p ∈ Ps, ¬ (p ∣ a)), (ω a - S) ^ 2 =
          S ^ 2 * (#(I.filter fun a ↦ ∀ p ∈ Ps, ¬ (p ∣ a)) : ℝ) := by
      calc
        ∑ a ∈ I.filter (fun a ↦ ∀ p ∈ Ps, ¬ (p ∣ a)), (ω a - S) ^ 2
          = ∑ _a ∈ I.filter (fun a ↦ ∀ p ∈ Ps, ¬ (p ∣ a)), S ^ 2 := by
            refine Finset.sum_congr rfl fun a ha ↦ ?_
            have h0 : ω a = 0 := by
              refine Finset.sum_eq_zero fun p hp ↦ ?_
              simp [(Finset.mem_filter.mp ha).2 p hp]
            rw [h0]
            ring
        _ = S ^ 2 * (#(I.filter fun a ↦ ∀ p ∈ Ps, ¬ (p ∣ a)) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    linarith
  -- Expand ∑_{a ∈ I} (ω a - S)^2
  have hexpand :
      ∑ a ∈ I, (ω a - S) ^ 2 =
        (∑ a ∈ I, ω a ^ 2) - 2 * S * (∑ a ∈ I, ω a) + (A : ℝ) * S ^ 2 := by
    have h1 : ∀ a ∈ I, (ω a - S) ^ 2 = ω a ^ 2 - 2 * S * ω a + S ^ 2 := fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hI_card]
  -- First moment lower bound
  have hfirst_eq : ∑ a ∈ I, ω a = ∑ p ∈ Ps, (#(I.filter fun a ↦ p ∣ a) : ℝ) := by
    simp only [ω]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfirst_lo : (A : ℝ) * S - (#Ps : ℝ) ≤ ∑ a ∈ I, ω a := by
    rw [hfirst_eq]
    calc
      (A : ℝ) * S - (#Ps : ℝ)
        = ∑ p ∈ Ps, ((A : ℝ) / (p : ℝ) - 1) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 1
          simp only [S, Ps, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ by ring
      _ ≤ ∑ p ∈ Ps, (#(I.filter fun a ↦ p ∣ a) : ℝ) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          exact (card_Ioc_multiples_bounds A p (Finset.mem_filter.mp hp).2.one_le).1
  -- Second moment upper bound
  have hsecond_eq :
      ∑ a ∈ I, ω a ^ 2 =
        ∑ p ∈ Ps, ∑ q ∈ Ps, (#(I.filter fun a ↦ p ∣ a ∧ q ∣ a) : ℝ) := by
    have hsq : ∀ a ∈ I,
        ω a ^ 2 = ∑ p ∈ Ps, ∑ q ∈ Ps, if p ∣ a ∧ q ∣ a then (1 : ℝ) else 0 := by
      intro a _
      simp only [ω, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      split_ifs <;> simp_all
    rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsecond_hi :
      ∑ a ∈ I, ω a ^ 2 ≤ (A : ℝ) * S + (A : ℝ) * S ^ 2 + (#Ps : ℝ) ^ 2 := by
    rw [hsecond_eq]
    have hpair : ∀ p ∈ Ps, ∀ q ∈ Ps,
        (#(I.filter fun a ↦ p ∣ a ∧ q ∣ a) : ℝ) ≤
          (if p = q then (A : ℝ) / (p : ℝ) else (A : ℝ) / ((p : ℝ) * (q : ℝ))) + 1 := by
      intro p hp q hq
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      have hq_prime : q.Prime := (Finset.mem_filter.mp hq).2
      by_cases hpq : p = q
      · subst hpq
        simp only [↓reduceIte, and_self]
        exact (card_Ioc_multiples_bounds A p hp_prime.one_le).2
      · simp only [hpq, ↓reduceIte]
        have hcop : Nat.Coprime p q := (Nat.coprime_primes hp_prime hq_prime).mpr hpq
        have hfilt :
            (I.filter fun a ↦ p ∣ a ∧ q ∣ a) = (I.filter fun a ↦ p * q ∣ a) := by
          ext a
          simp only [Finset.mem_filter]
          exact and_congr_right fun _ ↦
            ⟨fun ⟨h1, h2⟩ ↦ hcop.mul_dvd_of_dvd_of_dvd h1 h2,
              fun h ↦ ⟨(dvd_mul_right p q).trans h, (dvd_mul_left q p).trans h⟩⟩
        rw [hfilt]
        have hpq1 : 1 ≤ p * q := Nat.mul_pos hp_prime.pos hq_prime.pos
        have hbd := (card_Ioc_multiples_bounds A (p * q) hpq1).2
        simpa [Nat.cast_mul] using hbd
    have hsum_le :
        ∑ p ∈ Ps, ∑ q ∈ Ps, (#(I.filter fun a ↦ p ∣ a ∧ q ∣ a) : ℝ) ≤
          ∑ p ∈ Ps, ∑ q ∈ Ps,
            ((if p = q then (A : ℝ) / (p : ℝ) else (A : ℝ) / ((p : ℝ) * (q : ℝ))) + 1) :=
      Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ hpair p hp q hq
    have hdiag_le :
        ∑ p ∈ Ps, ∑ q ∈ Ps,
          ((if p = q then (A : ℝ) / (p : ℝ) else (A : ℝ) / ((p : ℝ) * (q : ℝ))) + 1) ≤
        (A : ℝ) * S + (A : ℝ) * S ^ 2 + (#Ps : ℝ) ^ 2 := by
      have hterm_le : ∀ p ∈ Ps, ∀ q ∈ Ps,
          (if p = q then (A : ℝ) / (p : ℝ) else (A : ℝ) / ((p : ℝ) * (q : ℝ))) + 1 ≤
            (if p = q then (A : ℝ) / (p : ℝ) else 0) + (A : ℝ) / ((p : ℝ) * (q : ℝ)) + 1 := by
        intro p _ q _
        split_ifs
        · have : (0 : ℝ) ≤ (A : ℝ) / ((p : ℝ) * (q : ℝ)) := by positivity
          linarith
        · linarith
      calc
        ∑ p ∈ Ps, ∑ q ∈ Ps,
            ((if p = q then (A : ℝ) / (p : ℝ) else (A : ℝ) / ((p : ℝ) * (q : ℝ))) + 1)
          ≤ ∑ p ∈ Ps, ∑ q ∈ Ps,
              ((if p = q then (A : ℝ) / (p : ℝ) else 0) +
                (A : ℝ) / ((p : ℝ) * (q : ℝ)) + 1) :=
            Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ hterm_le p hp q hq
        _ = (∑ p ∈ Ps, ∑ q ∈ Ps, if p = q then (A : ℝ) / (p : ℝ) else 0) +
            (∑ p ∈ Ps, ∑ q ∈ Ps, (A : ℝ) / ((p : ℝ) * (q : ℝ))) +
            ∑ p ∈ Ps, ∑ _q ∈ Ps, (1 : ℝ) := by
            simp only [Finset.sum_add_distrib]
        _ = (A : ℝ) * S + (A : ℝ) * S ^ 2 + (#Ps : ℝ) ^ 2 := by
            have h1 : ∑ p ∈ Ps, ∑ q ∈ Ps, (if p = q then (A : ℝ) / (p : ℝ) else 0) =
                (A : ℝ) * S := by
              have hinner : ∀ p ∈ Ps,
                  ∑ q ∈ Ps, (if p = q then (A : ℝ) / (p : ℝ) else 0) = (A : ℝ) / (p : ℝ) := by
                intro p hp
                rw [Finset.sum_ite_eq Ps p]
                simp [hp]
              rw [Finset.sum_congr rfl hinner]
              simp only [S, Ps, Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ ↦ by ring
            have h2 : ∑ p ∈ Ps, ∑ q ∈ Ps, (A : ℝ) / ((p : ℝ) * (q : ℝ)) =
                (A : ℝ) * S ^ 2 := by
              simp only [S, Ps, sq, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
            have h3 : ∑ _p ∈ Ps, ∑ _q ∈ Ps, (1 : ℝ) = (#Ps : ℝ) ^ 2 := by
              simp [sq]
            rw [h1, h2, h3]
    exact hsum_le.trans hdiag_le
  -- Bound #Ps ≤ Q and S ≤ Q
  have hPs_le : (#Ps : ℝ) ≤ (Q : ℝ) := by
    have h1 : #Ps ≤ #(Finset.Ioc P Q) := Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : #(Finset.Ioc P Q) ≤ Q := by
      rw [Nat.card_Ioc]
      omega
    exact_mod_cast h1.trans h2
  have hS_le : S ≤ (#Ps : ℝ) := by
    calc
      S = ∑ p ∈ Ps, (1 : ℝ) / (p : ℝ) := rfl
      _ ≤ ∑ _p ∈ Ps, (1 : ℝ) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (Finset.mem_filter.mp hp).2.one_le
          exact div_le_one_of_le₀ hp1 (by positivity)
      _ = (#Ps : ℝ) := by simp
  have hQ_ge1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (show 1 ≤ Q by omega)
  have herr_le : (#Ps : ℝ) ^ 2 + 2 * S * (#Ps : ℝ) ≤ 4 * (Q : ℝ) ^ 2 := by
    have hPs_nonneg : (0 : ℝ) ≤ (#Ps : ℝ) := by positivity
    have hS_le_Q : S ≤ (Q : ℝ) := hS_le.trans hPs_le
    nlinarith
  have hmoment :
      S ^ 2 * (#(I.filter fun a ↦ ∀ p ∈ Ps, ¬ (p ∣ a)) : ℝ) ≤
        (A : ℝ) * S + 4 * (Q : ℝ) ^ 2 := by
    have h1 : ∑ a ∈ I, (ω a - S) ^ 2 ≤
        (A : ℝ) * S + (#Ps : ℝ) ^ 2 + 2 * S * (#Ps : ℝ) := by
      rw [hexpand]
      nlinarith [hfirst_lo, hsecond_hi]
    linarith
  have hS2_pos : 0 < S ^ 2 := sq_pos_of_pos hS
  rw [show (A : ℝ) / S + 4 * (Q : ℝ) ^ 2 / S ^ 2 =
      ((A : ℝ) * S + 4 * (Q : ℝ) ^ 2) / S ^ 2 by field_simp]
  rw [le_div_iff₀ hS2_pos]
  linarith

/-! ### Numbers divisible by a large prime square -/

open scoped Classical in
theorem card_div_prime_sq_le (P A : ℕ) (hP : 2 ≤ P) (hA : 1 ≤ A) :
    (#((Finset.Ioc A (2 * A)).filter fun a ↦
      ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ a) : ℝ) ≤
      2 * (A : ℝ) / (P : ℝ) + Real.sqrt (2 * (A : ℝ)) := by
  let N := Nat.sqrt (2 * A)
  let I := Finset.Ioc A (2 * A)
  let Ps := (Finset.Ioc P N).filter Nat.Prime
  have hsub :
      (I.filter fun a ↦ ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ a) ⊆
        Ps.biUnion fun p ↦ I.filter fun a ↦ p ^ 2 ∣ a := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Ioc, I, Ps, N] at ha ⊢
    obtain ⟨⟨ha1, ha2⟩, p, hp, hPp, hdvd⟩ := ha
    have ha_pos : 0 < a := by omega
    have hp2_le : p ^ 2 ≤ 2 * A := (Nat.le_of_dvd ha_pos hdvd).trans ha2
    have hp_le_N : p ≤ Nat.sqrt (2 * A) := by
      rw [Nat.le_sqrt, ← sq]
      exact hp2_le
    exact ⟨p, ⟨⟨hPp, hp_le_N⟩, hp⟩, ⟨ha1, ha2⟩, hdvd⟩
  have hcard_le :
      (#(I.filter fun a ↦ ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ a) : ℝ) ≤
        ∑ p ∈ Ps, (#(I.filter fun a ↦ p ^ 2 ∣ a) : ℝ) := by
    have hnat :
        #(I.filter fun a ↦ ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ a) ≤
          ∑ p ∈ Ps, #(I.filter fun a ↦ p ^ 2 ∣ a) :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  have hsum_bd :
      ∑ p ∈ Ps, (#(I.filter fun a ↦ p ^ 2 ∣ a) : ℝ) ≤
        ∑ p ∈ Ps, ((A : ℝ) / ((p : ℝ) ^ 2) + 1) := by
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hp2_pos : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp_prime.pos
    have hbd := (card_Ioc_multiples_bounds A (p ^ 2) hp2_pos).2
    simpa [Nat.cast_pow] using hbd
  have hPs_le_sqrt : (#Ps : ℝ) ≤ Real.sqrt (2 * (A : ℝ)) := by
    have h1 : #Ps ≤ N := by
      calc
        #Ps ≤ #(Finset.Ioc P N) := Finset.card_le_card (Finset.filter_subset _ _)
        _ = N - P := Nat.card_Ioc P N
        _ ≤ N := Nat.sub_le N P
    have h2 : (N : ℝ) ≤ Real.sqrt (2 * (A : ℝ)) := by
      rw [Real.le_sqrt (Nat.cast_nonneg N) (by positivity)]
      have hsq : N * N ≤ 2 * A := Nat.sqrt_le (2 * A)
      have hsq' : (N : ℝ) * (N : ℝ) ≤ 2 * (A : ℝ) := by exact_mod_cast hsq
      nlinarith
    exact (Nat.cast_le.mpr h1).trans h2
  calc
    (#(I.filter fun a ↦ ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ a) : ℝ)
      ≤ ∑ p ∈ Ps, ((A : ℝ) / ((p : ℝ) ^ 2) + 1) := hcard_le.trans hsum_bd
    _ = (A : ℝ) * (∑ p ∈ Ps, (1 : ℝ) / ((p : ℝ) ^ 2)) + (#Ps : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun p _ ↦ by ring
    _ ≤ (A : ℝ) * (2 / (P : ℝ)) + Real.sqrt (2 * (A : ℝ)) := by
        gcongr
        exact prime_recip_sq_sum_le P N hP
    _ = 2 * (A : ℝ) / (P : ℝ) + Real.sqrt (2 * (A : ℝ)) := by ring

end Ws54
end
end

/-! ### Upstream module `Erdos1201/Ws54CofactorSetup.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-! # WS54 Cofactor Setup, Scale Ladder, and Density Bounds -/

section

open _root_.Finset

namespace Ws54

/-! ### Scale Ladder Structure and Analytic Bounds -/

/-- A disjoint sequence of prime intervals `(P j, Q j]` (`j : Fin J`) with exponents `α j`
and Ramaré slice resolutions `H j`, satisfying all Matomäki–Radziwiłł ladder inequalities. -/
structure ScaleLadder (X : ℕ) (ε αTop : ℝ) where
  J : ℕ
  hJ : 1 ≤ J
  P : Fin J → ℕ
  Q : Fin J → ℕ
  α : Fin J → ℝ
  H : Fin J → ℕ
  hP_ge : ∀ j, 4 ≤ P j
  hPQ : ∀ j, P j < Q j
  hQ_top : ∀ j, (Q j : ℝ) ≤ (X : ℝ) ^ (ε / 8)
  hdisj : ∀ (i j : Fin J), i < j → Q i < P j
  hα_pos : ∀ j, 0 < α j
  hα_le : ∀ j, α j ≤ αTop
  hα_mono : ∀ (i j : Fin J), i < j → α i < α j
  hH_pos : ∀ j, 1 ≤ H j

/-- The bottom scale index `0 : Fin L.J`. -/
def ScaleLadder.jZero {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop) : Fin L.J :=
  ⟨0, L.hJ⟩

/-- The top scale index `L.J - 1 : Fin L.J`. -/
def ScaleLadder.jLast {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop) : Fin L.J :=
  ⟨L.J - 1, Nat.sub_lt L.hJ zero_lt_one⟩

/-- The reciprocal prime sum `S_j = ∑_{p ∈ (P j, Q j]} 1/p`. -/
noncomputable def ScaleLadder.primeSum {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) : ℝ :=
  ∑ p ∈ (Finset.Ioc (L.P j) (L.Q j)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)

/-- The Ramaré slice count proxy `V j = H j * (log (Q j) + 1)`. -/
noncomputable def ScaleLadder.sliceFactor {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) : ℝ :=
  (L.H j : ℝ) * (Real.log (L.Q j : ℝ) + 1)

/-- Maximum prime multiplicity between consecutive scales `j - 1` and `j`. -/
noncomputable def ScaleLadder.stepKMax {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) (_hj : 0 < j.val) : ℕ :=
  let j' : Fin L.J := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
  ⌊Real.log (L.P j : ℝ) / Real.log (L.P j' : ℝ)⌋₊ + 1

/-- Maximum prime multiplicity between consecutive scales `j - 1` (lower endpoint `P j'`) and
`j` (upper endpoint `Q j`), covering all Ramaré slices `q_v ∈ [P j, Q j]`. -/
noncomputable def ScaleLadder.stepKMaxQ {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) (_hj : 0 < j.val) : ℕ :=
  let j' : Fin L.J := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
  ⌊Real.log (L.Q j : ℝ) / Real.log (L.P j' : ℝ)⌋₊ + 1

/-- Maximum prime multiplicity between the top scale `P jLast` and `X`. -/
noncomputable def ScaleLadder.topK {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop) : ℕ :=
  ⌈Real.log (X : ℝ) / Real.log (L.P L.jLast : ℝ)⌉₊

/-- Full analytic ladder inequalities (L1)–(L4) required by the Ramaré ladder and top-scale
`U` estimates. -/
structure ScaleLadder.Bounds {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (h : ℕ) (ρ K_cut : ℝ) : Prop where
  hQ0_le : (L.Q L.jZero : ℝ) ≤ (h : ℝ) / K_cut
  hP0_inv : 1 / (L.P L.jZero : ℝ) ≤ ρ
  hH0_inv : 1 / (L.H L.jZero : ℝ) ≤ ρ
  hL1_slice :
    (L.H L.jZero : ℝ) ^ 2 * (Real.log (L.Q L.jZero : ℝ) + 1) ^ 2 *
      (L.P L.jZero : ℝ) ^ (-(2 * L.α L.jZero)) ≤ ρ
  hS_pos : ∀ j : Fin L.J, 0 < L.primeSum j
  hS_inv_sum : ∑ j : Fin L.J, (1 / L.primeSum j) ≤ ρ
  hHP_inv_sum : ∑ j : Fin L.J, (1 / (L.H j : ℝ) + 1 / (L.P j : ℝ)) ≤ ρ
  hstep_Q : ∀ (j : Fin L.J) (_hj : 0 < j.val),
    let j' : Fin L.J := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
    (L.Q j' : ℝ) ≤ (L.P j : ℝ) ^ ((L.α j - L.α j') / 4)
  hstep_k : ∀ (j : Fin L.J) (hj : 0 < j.val),
    let j' : Fin L.J := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
    L.stepKMax j hj ≤ L.H j'
  hstep_bound : ∀ (j : Fin L.J) (hj : 0 < j.val),
    let j' : Fin L.J := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
    (L.sliceFactor j) ^ 2 * (L.sliceFactor j') *
      ((Nat.factorial (2 * L.stepKMax j hj) : ℝ)) * (L.Q j' : ℝ) *
      (L.P j : ℝ) ^ (-2 * (L.α j - L.α j')) ≤ ρ / (2 : ℝ) ^ (j.val + 1)
  htop_log : (Real.log (X : ℝ)) ^ ((9 : ℝ) / 10) ≤ Real.log (L.P L.jLast : ℝ)
  htop_k : L.topK ≤ L.H L.jLast
  htop_slice : L.sliceFactor L.jLast ≤ (X : ℝ) ^ (αTop / 2)
  hstep_kQ : ∀ (j : Fin L.J) (hj : 0 < j.val),
    let j' : Fin L.J := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
    L.stepKMaxQ j hj ≤ L.H j'
  hstep_log_kQ : ∀ (j : Fin L.J) (hj : 0 < j.val),
    let j' : Fin L.J := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
    Real.log ((L.stepKMaxQ j hj + 1 : ℕ) : ℝ) ≤ (L.α j - L.α j') * Real.log (L.P j' : ℝ)
  hstep_boundQ : ∀ (j : Fin L.J) (hj : 0 < j.val),
    let j' : Fin L.J := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
    (L.sliceFactor j) ^ 2 * (L.sliceFactor j') *
      ((L.stepKMaxQ j hj + 1 : ℕ) : ℝ) * (L.Q j' : ℝ) ^ 2 *
      (L.P j : ℝ) ^ (-(L.α j - L.α j')) ≤ ρ / (2 : ℝ) ^ (j.val + 1)
  hQ_last_le : (L.Q L.jLast : ℝ) ≤ (X : ℝ) ^ (αTop / 4)

/-! ### Cofactor Sets and Indicator Functions -/

open scoped Classical in
/-- All cofactors `a ∈ (⌊X^(ε/4)⌋, ⌊X^(ε/2)⌋]`. -/
noncomputable def allCofactors (X : ℕ) (ε : ℝ) : Finset ℕ :=
  Finset.Ioc ⌊(X : ℝ) ^ (ε / 4)⌋₊ ⌊(X : ℝ) ^ (ε / 2)⌋₊

open scoped Classical in
/-- Good cofactors: `a ∈ allCofactors X ε` having a prime factor in `(L.P j, L.Q j]` for every `j`
and no prime-square factor `q^2 ∣ a` with `q > L.P ⟨0, L.hJ⟩`. -/
noncomputable def goodCofactors {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop) : Finset ℕ :=
  (allCofactors X ε).filter fun a ↦
    (∀ j : Fin L.J, ∃ q : ℕ, q.Prime ∧ L.P j < q ∧ q ≤ L.Q j ∧ q ∣ a) ∧
    (∀ q : ℕ, q.Prime → L.P ⟨0, L.hJ⟩ < q → ¬ (q ^ 2 ∣ a))

open scoped Classical in
/-- Indicator of integers `n ∈ [X, 4X]` having a cofactor `a ∈ allCofactors X ε` with `n / a`
prime. -/
noncomputable def gAll (X : ℕ) (ε : ℝ) (n : ℕ) : ℝ :=
  if n ∈ Finset.Icc X (4 * X) ∧ ∃ a ∈ allCofactors X ε, a ∣ n ∧ (n / a).Prime then 1 else 0

open scoped Classical in
/-- Indicator of integers `n ∈ [X, 4X]` having a good cofactor `a ∈ goodCofactors L` with `n / a`
prime. -/
noncomputable def gGood {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop) (n : ℕ) : ℝ :=
  if n ∈ Finset.Icc X (4 * X) ∧ ∃ a ∈ goodCofactors L, a ∣ n ∧ (n / a).Prime then 1 else 0

open scoped Classical in
/-- Difference `gAll X ε n - gGood L n`, supported on integers with a bad cofactor. -/
noncomputable def gBad {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop) (n : ℕ) : ℝ :=
  gAll X ε n - gGood L n

/-! ### Basic Indicator Inequalities -/

theorem gAll_nonneg (X : ℕ) (ε : ℝ) (n : ℕ) : 0 ≤ gAll X ε n := by
  unfold gAll
  split_ifs <;> norm_num

theorem gAll_le_one (X : ℕ) (ε : ℝ) (n : ℕ) : gAll X ε n ≤ 1 := by
  unfold gAll
  split_ifs <;> norm_num

theorem gGood_nonneg {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop) (n : ℕ) :
    0 ≤ gGood L n := by
  unfold gGood
  split_ifs <;> norm_num

theorem gGood_le_one {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop) (n : ℕ) :
    gGood L n ≤ 1 := by
  unfold gGood
  split_ifs <;> norm_num

open scoped Classical in
theorem gGood_le_gAll {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop) (n : ℕ) :
    gGood L n ≤ gAll X ε n := by
  unfold gGood gAll
  split_ifs with h1 h2
  · rfl
  · exfalso
    apply h2
    refine ⟨h1.1, ?_⟩
    obtain ⟨a, ha, hdvd, hp⟩ := h1.2
    exact ⟨a, (Finset.mem_filter.mp ha).1, hdvd, hp⟩
  · norm_num
  · rfl

theorem gBad_nonneg {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop) (n : ℕ) :
    0 ≤ gBad L n := by
  unfold gBad
  linarith [gGood_le_gAll L n]

theorem gBad_le_one {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop) (n : ℕ) :
    gBad L n ≤ 1 := by
  unfold gBad
  linarith [gAll_le_one X ε n, gGood_nonneg L n]

/-! ### Uniqueness and Size of the Large Prime Factor -/

private lemma real_ge_one_of_rpow_ge_four {X : ℕ} {θ : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1)
    (hX : 4 ≤ (X : ℝ) ^ θ) : 4 ≤ (X : ℝ) := by
  by_contra hlt
  push Not at hlt
  rcases eq_or_ne X 0 with rfl | hX0
  · simp [Real.zero_rpow hθ_pos.ne'] at hX
    linarith
  · have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hX0
    have hpow : (X : ℝ) ^ θ ≤ (X : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 hθ_le
    rw [Real.rpow_one] at hpow
    linarith

theorem unique_large_prime_factor {X : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hX : 4 ≤ (X : ℝ) ^ (ε / 2)) {n : ℕ} (hn : n ∈ Finset.Icc X (4 * X)) :
    (∀ a ∈ allCofactors X ε, a ∣ n → (n / a).Prime →
      ((2 * X : ℕ) : ℝ) ^ (1 - ε) < ((n / a : ℕ) : ℝ)) ∧
    (∀ a₁ ∈ allCofactors X ε, ∀ a₂ ∈ allCofactors X ε,
      a₁ ∣ n → a₂ ∣ n → (n / a₁).Prime → (n / a₂).Prime → a₁ = a₂) := by
  have hX_ge4 : (4 : ℝ) ≤ (X : ℝ) :=
    real_ge_one_of_rpow_ge_four (by linarith) (by linarith) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by linarith
  have hn_lo : (X : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  have hn_hi : (n : ℝ) ≤ 4 * (X : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
  have hdiv_ge : ∀ a ∈ allCofactors X ε, a ∣ n →
      (X : ℝ) ^ (1 - ε / 2) ≤ ((n / a : ℕ) : ℝ) := by
    intro a ha hdvd
    have ha_mem := Finset.mem_Ioc.mp ha
    have ha_pos_nat : 0 < a := Nat.pos_of_ne_zero (by omega)
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos_nat
    have ha_le : (a : ℝ) ≤ (X : ℝ) ^ (ε / 2) :=
      (Nat.cast_le.mpr ha_mem.2).trans (Nat.floor_le (by positivity))
    have hcast : ((n / a : ℕ) : ℝ) = (n : ℝ) / (a : ℝ) := by
      exact_mod_cast Nat.cast_div hdvd ha_pos.ne'
    rw [hcast]
    calc
      (X : ℝ) ^ (1 - ε / 2) = (X : ℝ) / (X : ℝ) ^ (ε / 2) := by
        rw [Real.rpow_sub hX_pos, Real.rpow_one]
      _ ≤ (n : ℝ) / (a : ℝ) := by
        exact div_le_div₀ (by linarith) hn_lo ha_pos ha_le
  constructor
  · intro a ha hdvd _
    have h2_le : (2 : ℝ) ^ (1 - ε) ≤ 2 := by
      calc
        (2 : ℝ) ^ (1 - ε) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    have hpow_lt : ((2 * X : ℕ) : ℝ) ^ (1 - ε) < (X : ℝ) ^ (1 - ε / 2) := by
      have hmul : ((2 * X : ℕ) : ℝ) ^ (1 - ε) = (2 : ℝ) ^ (1 - ε) * (X : ℝ) ^ (1 - ε) := by
        push_cast
        exact Real.mul_rpow (by norm_num) hX_pos.le
      rw [hmul]
      have hsplit : (X : ℝ) ^ (1 - ε / 2) = (X : ℝ) ^ (ε / 2) * (X : ℝ) ^ (1 - ε) := by
        rw [← Real.rpow_add hX_pos]
        congr 1
        ring
      rw [hsplit]
      have hXp : 0 < (X : ℝ) ^ (1 - ε) := Real.rpow_pos_of_pos hX_pos _
      have h2lt : (2 : ℝ) ^ (1 - ε) < (X : ℝ) ^ (ε / 2) := by linarith
      exact mul_lt_mul_of_pos_right h2lt hXp
    exact hpow_lt.trans_le (hdiv_ge a ha hdvd)
  · intro a₁ ha₁ a₂ ha₂ hdvd₁ hdvd₂ hp₁ hp₂
    by_cases hpeq : n / a₁ = n / a₂
    · have h1 : a₁ * (n / a₁) = n := Nat.mul_div_cancel' hdvd₁
      have h2 : a₂ * (n / a₂) = n := Nat.mul_div_cancel' hdvd₂
      rw [hpeq] at h1
      exact Nat.eq_of_mul_eq_mul_right hp₂.pos (h1.trans h2.symm)
    · exfalso
      have hcop : Nat.Coprime (n / a₁) (n / a₂) := (Nat.coprime_primes hp₁ hp₂).mpr hpeq
      have hprod_dvd : (n / a₁) * (n / a₂) ∣ n :=
        hcop.mul_dvd_of_dvd_of_dvd (Nat.div_dvd_of_dvd hdvd₁) (Nat.div_dvd_of_dvd hdvd₂)
      have hn_pos : 0 < n := by
        have hX_nat : 4 ≤ X := by exact_mod_cast hX_ge4
        have := (Finset.mem_Icc.mp hn).1
        omega
      have hprod_le : (((n / a₁ : ℕ) : ℝ)) * (((n / a₂ : ℕ) : ℝ)) ≤ (n : ℝ) := by
        exact_mod_cast Nat.le_of_dvd hn_pos hprod_dvd
      have h1 := hdiv_ge a₁ ha₁ hdvd₁
      have h2 := hdiv_ge a₂ ha₂ hdvd₂
      have hprod_ge : (X : ℝ) ^ (2 - ε) ≤ (((n / a₁ : ℕ) : ℝ)) * (((n / a₂ : ℕ) : ℝ)) := by
        have hmul : (X : ℝ) ^ (2 - ε) = (X : ℝ) ^ (1 - ε / 2) * (X : ℝ) ^ (1 - ε / 2) := by
          rw [← Real.rpow_add hX_pos]
          congr 1
          ring
        rw [hmul]
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      have hX_gt : 4 * (X : ℝ) < (X : ℝ) ^ (2 - ε) := by
        have hsplit : (X : ℝ) ^ (2 - ε) = (X : ℝ) ^ (1 - ε) * (X : ℝ) := by
          rw [← Real.rpow_add_one hX_pos.ne']
          congr 1
          ring
        rw [hsplit]
        have h4lt : (4 : ℝ) < (X : ℝ) ^ (1 - ε) := by
          have h1e : ε / 2 < 1 - ε := by linarith
          have hX_gt1 : (1 : ℝ) < (X : ℝ) := by linarith
          have hlt := Real.rpow_lt_rpow_of_exponent_lt hX_gt1 h1e
          linarith
        exact mul_lt_mul_of_pos_right h4lt hX_pos
      linarith

open scoped Classical in
theorem gGood_eq_one_imp_large_prime {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hX : 4 ≤ (X : ℝ) ^ (ε / 2)) {n : ℕ}
    (hg : gGood L n = 1) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ((2 * X : ℕ) : ℝ) ^ (1 - ε) < (p : ℝ) := by
  unfold gGood at hg
  split_ifs at hg with h
  · obtain ⟨hn, a, ha, hdvd, hp⟩ := h
    have ha_all : a ∈ allCofactors X ε := (Finset.mem_filter.mp ha).1
    exact ⟨n / a, hp, Nat.div_dvd_of_dvd hdvd,
      (unique_large_prime_factor hε0 hε1 hX hn).1 a ha_all hdvd hp⟩
  · norm_num at hg

/-! ### Upper Bound on `∑ gBad L n` via Dyadic Turán–Kubilius -/

private lemma card_multiples_prime_quot_le {X a : ℕ} (ha : 1 ≤ a) :
    #((Finset.Icc X (4 * X)).filter fun n ↦ a ∣ n ∧ (n / a).Prime) ≤
      Nat.primeCounting (4 * X / a) := by
  have ha_pos : 0 < a := by omega
  have hcard :
      #((Finset.Icc X (4 * X)).filter fun n ↦ a ∣ n ∧ (n / a).Prime) ≤
        #((Finset.Icc 1 (4 * X / a)).filter Nat.Prime) := by
    refine Finset.card_le_card_of_injOn (fun n ↦ n / a) ?_ ?_
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      exact ⟨⟨hn.2.2.one_le, Nat.div_le_div_right hn.1.2⟩, hn.2.2⟩
    · intro n₁ hn₁ n₂ hn₂ hdiv
      simp only [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
      dsimp only at hdiv
      have h1 : a * (n₁ / a) = n₁ := Nat.mul_div_cancel' hn₁.2.1
      have h2 : a * (n₂ / a) = n₂ := Nat.mul_div_cancel' hn₂.2.1
      rw [hdiv] at h1
      exact h1.symm.trans h2
  refine hcard.trans ?_
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  refine Finset.card_le_card fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hp ⊢
  exact ⟨Nat.lt_succ_of_le hp.1.2, hp.2⟩

open scoped Classical in
theorem gBad_sum_le :
    ∃ C_bad : ℝ, 0 < C_bad ∧ ∀ {X : ℕ} {ε αTop ρ : ℝ} (L : ScaleLadder X ε αTop),
      0 < ε → ε < 1 / 4 → 0 < ρ → ρ ≤ 1 →
      4 ≤ (X : ℝ) ^ (ε / 4) →
      (∀ j : Fin L.J, 0 < L.primeSum j) →
      (∑ j : Fin L.J, (1 / L.primeSum j)) ≤ ρ →
      1 / (L.P L.jZero : ℝ) ≤ ρ →
      (1 / (X : ℝ)) * ∑ n ∈ Finset.Icc X (4 * X), gBad L n ≤ C_bad * ρ := by
  obtain ⟨C_pi, hC_pi, hpi⟩ := chebyshev_pi_le
  refine ⟨312 * C_pi, by positivity, fun {X ε αTop ρ} L hε0 hε1 hρ0 hρ1 hX4 hS_pos hS_sum hP0 ↦ ?_⟩
  have hX_ge4 : (4 : ℝ) ≤ (X : ℝ) :=
    real_ge_one_of_rpow_ge_four (by linarith) (by linarith) hX4
  have hX_ge16 : (16 : ℝ) ≤ (X : ℝ) := by
    have h1 : (4 : ℝ) ^ (4 : ℝ) ≤ ((X : ℝ) ^ (ε / 4)) ^ (4 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hX4 (by norm_num)
    rw [← Real.rpow_mul (by linarith)] at h1
    have h2 : (X : ℝ) ^ (ε / 4 * 4) ≤ (X : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_one] at h2
    have h44 : (4 : ℝ) ^ (4 : ℝ) = 256 := by norm_num
    linarith
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hlogX_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp 1 ≤ (X : ℝ) := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  let badCof : Finset ℕ := allCofactors X ε \ goodCofactors L
  -- Step 1: Bound ∑ gBad L n by sum over badCof
  have hsum_bad_le :
      ∑ n ∈ Finset.Icc X (4 * X), gBad L n ≤
        ∑ a ∈ badCof, (#((Finset.Icc X (4 * X)).filter fun n ↦ a ∣ n ∧ (n / a).Prime) : ℝ) := by
    have hsub :
        (Finset.Icc X (4 * X)).filter (fun n ↦ gBad L n ≠ 0) ⊆
          badCof.biUnion fun a ↦ (Finset.Icc X (4 * X)).filter fun n ↦ a ∣ n ∧ (n / a).Prime := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_biUnion, badCof, Finset.mem_sdiff] at hn ⊢
      have hg_all : gAll X ε n = 1 := by
        have hle := gGood_le_gAll L n
        have hne : gAll X ε n - gGood L n ≠ 0 := hn.2
        unfold gAll at hle hne ⊢
        unfold gGood at hle hne
        split_ifs at hle hne ⊢ <;> first | rfl | linarith | norm_num at hne
      have hg_good : gGood L n = 0 := by
        have hne : gAll X ε n - gGood L n ≠ 0 := hn.2
        rw [hg_all] at hne
        unfold gGood at hne ⊢
        split_ifs at hne ⊢ <;> first | rfl | linarith | norm_num at hne
      unfold gAll at hg_all
      split_ifs at hg_all with hall
      · obtain ⟨a, ha_all, hdvd, hp⟩ := hall.2
        have ha_not_good : a ∉ goodCofactors L := by
          intro ha_good
          unfold gGood at hg_good
          rw [ite_eq_left ⟨hn.1, a, ha_good, hdvd, hp⟩] at hg_good
          norm_num at hg_good
        exact ⟨a, ⟨ha_all, ha_not_good⟩, hn.1, hdvd, hp⟩
      · norm_num at hg_all
    have hle_card :
        ∑ n ∈ Finset.Icc X (4 * X), gBad L n ≤
          (#((Finset.Icc X (4 * X)).filter fun n ↦ gBad L n ≠ 0) : ℝ) := by
      calc
        ∑ n ∈ Finset.Icc X (4 * X), gBad L n
          = ∑ n ∈ (Finset.Icc X (4 * X)).filter (fun n ↦ gBad L n ≠ 0), gBad L n := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            split_ifs with h
            · rfl
            · push Not at h; exact h
        _ ≤ ∑ _n ∈ (Finset.Icc X (4 * X)).filter (fun n ↦ gBad L n ≠ 0), (1 : ℝ) :=
            Finset.sum_le_sum fun n _ ↦ gBad_le_one L n
        _ = (#((Finset.Icc X (4 * X)).filter fun n ↦ gBad L n ≠ 0) : ℝ) := by simp
    have hnat :
        #((Finset.Icc X (4 * X)).filter fun n ↦ gBad L n ≠ 0) ≤
          ∑ a ∈ badCof, #((Finset.Icc X (4 * X)).filter fun n ↦ a ∣ n ∧ (n / a).Prime) :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact hle_card.trans (by exact_mod_cast hnat)
  -- Step 2: Bound each cofactor's prime multiples via Chebyshev
  have hterm_cheb : ∀ a ∈ badCof,
      (#((Finset.Icc X (4 * X)).filter fun n ↦ a ∣ n ∧ (n / a).Prime) : ℝ) ≤
        (8 * C_pi * (X : ℝ) / Real.log (X : ℝ)) * (1 / (a : ℝ)) := by
    intro a ha
    have ha_all : a ∈ allCofactors X ε := (Finset.mem_sdiff.mp ha).1
    have ha_mem := Finset.mem_Ioc.mp ha_all
    have ha1 : 1 ≤ a := by omega
    have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
    have ha_le : (a : ℝ) ≤ (X : ℝ) ^ (ε / 2) :=
      (Nat.cast_le.mpr ha_mem.2).trans (Nat.floor_le (by positivity))
    have hq_ge : (X : ℝ) ^ ((1 : ℝ) / 2) ≤ 4 * (X : ℝ) / (a : ℝ) := by
      calc
        (X : ℝ) ^ ((1 : ℝ) / 2) ≤ (X : ℝ) ^ (1 - ε / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = (X : ℝ) / (X : ℝ) ^ (ε / 2) := by
          rw [Real.rpow_sub hX_pos, Real.rpow_one]
        _ ≤ 4 * (X : ℝ) / (a : ℝ) :=
          div_le_div₀ (by linarith) (by linarith) ha_pos ha_le
    have hq_ge2 : (2 : ℝ) ≤ 4 * (X : ℝ) / (a : ℝ) := by
      have hsq : (2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
        have h4 : (2 : ℝ) ^ (2 : ℝ) ≤ (X : ℝ) := by
          have : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
          linarith
        have := Real.rpow_le_rpow (by norm_num) h4 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        rwa [← Real.rpow_mul (by norm_num), show (2 : ℝ) * (1 / 2) = 1 by norm_num,
          Real.rpow_one] at this
      linarith
    have hlog_ge : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log (4 * (X : ℝ) / (a : ℝ)) := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hX_pos _) hq_ge
      rwa [Real.log_rpow hX_pos] at h1
    have hfl_eq : ⌊4 * (X : ℝ) / (a : ℝ)⌋₊ = 4 * X / a := by
      rw [Nat.floor_eq_iff (by positivity)]
      constructor
      · exact_mod_cast (Nat.cast_div_le (m := 4 * X) (n := a) (α := ℝ))
      · have hmod := Nat.div_add_mod (4 * X) a
        have hlt : (((4 * X) % a : ℕ) : ℝ) < (a : ℝ) := by
          exact_mod_cast Nat.mod_lt (4 * X) (by omega)
        have hcast : (4 * (X : ℝ)) = (a : ℝ) * ((4 * X / a : ℕ) : ℝ) + (((4 * X) % a : ℕ) : ℝ) := by
          exact_mod_cast hmod.symm
        rw [div_lt_iff₀ ha_pos]
        linarith
    have hcard_le : (#((Finset.Icc X (4 * X)).filter fun n ↦ a ∣ n ∧ (n / a).Prime) : ℝ) ≤
        (Nat.primeCounting ⌊4 * (X : ℝ) / (a : ℝ)⌋₊ : ℝ) := by
      rw [hfl_eq]
      exact_mod_cast card_multiples_prime_quot_le ha1
    calc
      (#((Finset.Icc X (4 * X)).filter fun n ↦ a ∣ n ∧ (n / a).Prime) : ℝ)
        ≤ (Nat.primeCounting ⌊4 * (X : ℝ) / (a : ℝ)⌋₊ : ℝ) := hcard_le
      _ ≤ C_pi * (4 * (X : ℝ) / (a : ℝ)) / Real.log (4 * (X : ℝ) / (a : ℝ)) := hpi _ hq_ge2
      _ ≤ C_pi * (4 * (X : ℝ) / (a : ℝ)) / ((1 / 2 : ℝ) * Real.log (X : ℝ)) := by
          gcongr
      _ = (8 * C_pi * (X : ℝ) / Real.log (X : ℝ)) * (1 / (a : ℝ)) := by ring
  -- Step 3: Dyadic decomposition of badCof
  let A0 : ℕ := ⌊(X : ℝ) ^ (ε / 4)⌋₊
  let B0 : ℕ := ⌊(X : ℝ) ^ (ε / 2)⌋₊
  let K : ℕ := ⌊Real.log (X : ℝ) / Real.log 2⌋₊ + 1
  have hA0_ge2 : 2 ≤ A0 := by
    have : 4 ≤ A0 := Nat.le_floor hX4
    omega
  have hA0_ge_half : (1 / 2 : ℝ) * (X : ℝ) ^ (ε / 4) ≤ (A0 : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ (ε / 4))
    change (X : ℝ) ^ (ε / 4) < (A0 : ℝ) + 1 at hlt
    linarith
  have hcover : badCof ⊆ (Finset.range K).biUnion fun k ↦
      badCof ∩ Finset.Ioc (2 ^ k * A0) (2 * (2 ^ k * A0)) := by
    intro a ha
    have ha_mem := Finset.mem_Ioc.mp (Finset.mem_sdiff.mp ha).1
    have ha_gt : A0 < a := ha_mem.1
    have ha_le_B0 : a ≤ B0 := ha_mem.2
    have hB0_le_X : (B0 : ℝ) ≤ (X : ℝ) := by
      calc
        (B0 : ℝ) ≤ (X : ℝ) ^ (ε / 2) := Nat.floor_le (by positivity)
        _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = (X : ℝ) := Real.rpow_one _
    have h2K_gt : (X : ℝ) < (2 : ℝ) ^ K := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hK_gt : Real.log (X : ℝ) / Real.log 2 < (K : ℝ) := by
        simpa [K] using Nat.lt_floor_add_one (Real.log (X : ℝ) / Real.log 2)
      have hmul : Real.log (X : ℝ) < (K : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2_pos).mp hK_gt
      have hexp := Real.exp_lt_exp.mpr hmul
      rw [Real.exp_log hX_pos, ← Real.log_pow, Real.exp_log (by positivity)] at hexp
      exact hexp
    have ha_lt_2K : a ≤ 2 ^ K * A0 := by
      have hX_lt : X < 2 ^ K := by exact_mod_cast h2K_gt
      have hB0_le : B0 ≤ X := by exact_mod_cast hB0_le_X
      calc
        a ≤ B0 := ha_le_B0
        _ ≤ X := hB0_le
        _ ≤ 2 ^ K := hX_lt.le
        _ = 2 ^ K * 1 := (mul_one _).symm
        _ ≤ 2 ^ K * A0 := Nat.mul_le_mul_left _ (by omega)
    -- Find largest k < K with 2^k * A0 < a
    have hex : ∃ k : ℕ, k < K ∧ 2 ^ k * A0 < a ∧ a ≤ 2 * (2 ^ k * A0) := by
      let S := (Finset.range K).filter fun k ↦ 2 ^ k * A0 < a
      have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using ha_gt⟩⟩
      let k := S.max' hS_ne
      have hk_mem := Finset.mem_filter.mp (S.max'_mem hS_ne)
      have hk_lt : k < K := Finset.mem_range.mp hk_mem.1
      refine ⟨k, hk_lt, hk_mem.2, ?_⟩
      by_contra hgt
      push Not at hgt
      have hpow : 2 * (2 ^ k * A0) = 2 ^ (k + 1) * A0 := by ring
      rw [hpow] at hgt
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk_lt) with hk1_eq | hk1_lt
      · rw [Nat.succ_eq_add_one] at hk1_eq
        rw [hk1_eq] at hgt
        omega
      · have hk1_mem : k + 1 ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1_lt, hgt⟩
        have hle := S.le_max' (k + 1) hk1_mem
        omega
    obtain ⟨k, hk_lt, hlo, hhi⟩ := hex
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt,
      Finset.mem_inter.mpr ⟨ha, Finset.mem_Ioc.mpr ⟨hlo, hhi⟩⟩⟩
  -- Step 4: Bound ∑_{a ∈ badCof ∩ I_k} 1/a ≤ 13 * ρ on each dyadic block
  have hS_ge1 : ∀ j : Fin L.J, (1 : ℝ) ≤ L.primeSum j := by
    intro j
    have hle : 1 / L.primeSum j ≤ ∑ i : Fin L.J, (1 / L.primeSum i) :=
      Finset.single_le_sum (f := fun i : Fin L.J ↦ 1 / L.primeSum i)
        (fun i _ ↦ by have := hS_pos i; positivity) (Finset.mem_univ j)
    have h1 : 1 / L.primeSum j ≤ 1 := hle.trans (hS_sum.trans hρ1)
    exact (div_le_one (hS_pos j)).mp h1
  have hblock_sum : ∀ k ∈ Finset.range K,
      ∑ a ∈ badCof ∩ Finset.Ioc (2 ^ k * A0) (2 * (2 ^ k * A0)), (1 : ℝ) / (a : ℝ) ≤ 13 * ρ := by
    intro k _
    let A := 2 ^ k * A0
    have hA_ge_A0 : A0 ≤ A := Nat.le_mul_of_pos_left A0 (by positivity)
    have hA_ge1 : 1 ≤ A := by omega
    have hA_pos : (0 : ℝ) < (A : ℝ) := by positivity
    have hA_ge_half : (1 / 2 : ℝ) * (X : ℝ) ^ (ε / 4) ≤ (A : ℝ) :=
      hA0_ge_half.trans (by exact_mod_cast hA_ge_A0)
    -- Every element of badCof ∩ I_k either misses primes in some (P j, Q j] or has q^2 ∣ a
    have hbad_sub :
        badCof ∩ Finset.Ioc A (2 * A) ⊆
          (Finset.univ.biUnion fun j : Fin L.J ↦
            (Finset.Ioc A (2 * A)).filter fun a ↦
              ∀ p ∈ (Finset.Ioc (L.P j) (L.Q j)).filter Nat.Prime, ¬ (p ∣ a)) ∪
          ((Finset.Ioc A (2 * A)).filter fun a ↦
            ∃ q : ℕ, q.Prime ∧ L.P L.jZero < q ∧ q ^ 2 ∣ a) := by
      intro a ha
      obtain ⟨ha_bad, ha_I⟩ := Finset.mem_inter.mp ha
      obtain ⟨ha_all, ha_not_good⟩ := Finset.mem_sdiff.mp ha_bad
      simp only [goodCofactors, Finset.mem_filter, ha_all, true_and, not_and_or] at ha_not_good
      rw [Finset.mem_union]
      rcases ha_not_good with hmiss | hsq
      · left
        push Not at hmiss
        obtain ⟨j, hj⟩ := hmiss
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨ha_I, ?_⟩⟩
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
        exact hj p hp.2 hp.1.1 hp.1.2
      · right
        push Not at hsq
        exact Finset.mem_filter.mpr ⟨ha_I, hsq⟩
    have hcard_bad :
        (#(badCof ∩ Finset.Ioc A (2 * A)) : ℝ) ≤ 13 * ρ * (A : ℝ) := by
      have hcard_union :
          (#(badCof ∩ Finset.Ioc A (2 * A)) : ℝ) ≤
            (∑ j : Fin L.J,
              (#((Finset.Ioc A (2 * A)).filter fun a ↦
                ∀ p ∈ (Finset.Ioc (L.P j) (L.Q j)).filter Nat.Prime, ¬ (p ∣ a)) : ℝ)) +
            (#((Finset.Ioc A (2 * A)).filter fun a ↦
              ∃ q : ℕ, q.Prime ∧ L.P L.jZero < q ∧ q ^ 2 ∣ a) : ℝ) := by
        have h1 : #(badCof ∩ Finset.Ioc A (2 * A)) ≤
            (∑ j : Fin L.J,
              #((Finset.Ioc A (2 * A)).filter fun a ↦
                ∀ p ∈ (Finset.Ioc (L.P j) (L.Q j)).filter Nat.Prime, ¬ (p ∣ a))) +
            #((Finset.Ioc A (2 * A)).filter fun a ↦
              ∃ q : ℕ, q.Prime ∧ L.P L.jZero < q ∧ q ^ 2 ∣ a) := by
          calc
            #(badCof ∩ Finset.Ioc A (2 * A))
              ≤ #(Finset.univ.biUnion fun j : Fin L.J ↦
                  (Finset.Ioc A (2 * A)).filter fun a ↦
                    ∀ p ∈ (Finset.Ioc (L.P j) (L.Q j)).filter Nat.Prime, ¬ (p ∣ a)) +
                #((Finset.Ioc A (2 * A)).filter fun a ↦
                  ∃ q : ℕ, q.Prime ∧ L.P L.jZero < q ∧ q ^ 2 ∣ a) :=
                (Finset.card_le_card hbad_sub).trans (Finset.card_union_le _ _)
            _ ≤ _ := Nat.add_le_add_right Finset.card_biUnion_le _
        exact_mod_cast h1
      have htk_sum :
          ∑ j : Fin L.J,
            (#((Finset.Ioc A (2 * A)).filter fun a ↦
              ∀ p ∈ (Finset.Ioc (L.P j) (L.Q j)).filter Nat.Prime, ¬ (p ∣ a)) : ℝ) ≤
            9 * (A : ℝ) * ρ := by
        have hterm : ∀ j : Fin L.J,
            (#((Finset.Ioc A (2 * A)).filter fun a ↦
              ∀ p ∈ (Finset.Ioc (L.P j) (L.Q j)).filter Nat.Prime, ¬ (p ∣ a)) : ℝ) ≤
              9 * (A : ℝ) * (1 / L.primeSum j) := by
          intro j
          have hP2 : 2 ≤ L.P j := by have := L.hP_ge j; omega
          have htk := turan_kubilius_missing_primes (L.P j) (L.Q j) A hP2 (L.hPQ j) hA_ge1
            (hS_pos j)
          have hQ2 : (L.Q j : ℝ) ^ 2 ≤ 2 * (A : ℝ) := by
            have h1 : (L.Q j : ℝ) ^ 2 ≤ ((X : ℝ) ^ (ε / 8)) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (L.hQ_top j) 2
            have h2 : ((X : ℝ) ^ (ε / 8)) ^ 2 = (X : ℝ) ^ (ε / 4) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
              congr 1
              ring
            linarith
          have hS_inv_sq : 1 / (L.primeSum j) ^ 2 ≤ 1 / L.primeSum j := by
            have hSj1 := hS_ge1 j
            have hSj0 := hS_pos j
            rw [div_le_div_iff₀ (sq_pos_of_pos hSj0) hSj0]
            nlinarith
          have h4Q : 4 * (L.Q j : ℝ) ^ 2 / (L.primeSum j) ^ 2 ≤
              8 * (A : ℝ) * (1 / L.primeSum j) := by
            calc
              4 * (L.Q j : ℝ) ^ 2 / (L.primeSum j) ^ 2
                = 4 * (L.Q j : ℝ) ^ 2 * (1 / (L.primeSum j) ^ 2) := by ring
              _ ≤ 4 * (2 * (A : ℝ)) * (1 / L.primeSum j) :=
                  mul_le_mul (by linarith) hS_inv_sq (by positivity) (by positivity)
              _ = 8 * (A : ℝ) * (1 / L.primeSum j) := by ring
          calc
            (#((Finset.Ioc A (2 * A)).filter fun a ↦
                ∀ p ∈ (Finset.Ioc (L.P j) (L.Q j)).filter Nat.Prime, ¬ (p ∣ a)) : ℝ)
              ≤ (A : ℝ) / L.primeSum j + 4 * (L.Q j : ℝ) ^ 2 / (L.primeSum j) ^ 2 := htk
            _ ≤ (A : ℝ) * (1 / L.primeSum j) + 8 * (A : ℝ) * (1 / L.primeSum j) := by
                have : (A : ℝ) / L.primeSum j = (A : ℝ) * (1 / L.primeSum j) := by ring
                linarith
            _ = 9 * (A : ℝ) * (1 / L.primeSum j) := by ring
        calc
          ∑ j : Fin L.J,
              (#((Finset.Ioc A (2 * A)).filter fun a ↦
                ∀ p ∈ (Finset.Ioc (L.P j) (L.Q j)).filter Nat.Prime, ¬ (p ∣ a)) : ℝ)
            ≤ ∑ j : Fin L.J, 9 * (A : ℝ) * (1 / L.primeSum j) :=
              Finset.sum_le_sum fun j _ ↦ hterm j
          _ = 9 * (A : ℝ) * ∑ j : Fin L.J, (1 / L.primeSum j) := (Finset.mul_sum ..).symm
          _ ≤ 9 * (A : ℝ) * ρ := by gcongr
      have hsq_bd :
          (#((Finset.Ioc A (2 * A)).filter fun a ↦
            ∃ q : ℕ, q.Prime ∧ L.P L.jZero < q ∧ q ^ 2 ∣ a) : ℝ) ≤ 4 * (A : ℝ) * ρ := by
        have hP0_ge2 : 2 ≤ L.P L.jZero := by have := L.hP_ge L.jZero; omega
        have hcard_sq := card_div_prime_sq_le (L.P L.jZero) A hP0_ge2 hA_ge1
        have hP0_le_sqrt : (L.P L.jZero : ℝ) ≤ Real.sqrt (2 * (A : ℝ)) := by
          rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]
          have hP0_le_Q0 : (L.P L.jZero : ℝ) ≤ (L.Q L.jZero : ℝ) := by
            exact_mod_cast (L.hPQ L.jZero).le
          have h1 : (L.P L.jZero : ℝ) ^ 2 ≤ ((X : ℝ) ^ (ε / 8)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (hP0_le_Q0.trans (L.hQ_top L.jZero)) 2
          have h2 : ((X : ℝ) ^ (ε / 8)) ^ 2 = (X : ℝ) ^ (ε / 4) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
            congr 1
            ring
          linarith
        have hP0_pos : (0 : ℝ) < (L.P L.jZero : ℝ) := by positivity
        have hsqrt_le : Real.sqrt (2 * (A : ℝ)) ≤ 2 * (A : ℝ) / (L.P L.jZero : ℝ) := by
          rw [le_div_iff₀ hP0_pos]
          have hsq_eq : Real.sqrt (2 * (A : ℝ)) * Real.sqrt (2 * (A : ℝ)) = 2 * (A : ℝ) :=
            Real.mul_self_sqrt (by positivity)
          have := mul_le_mul_of_nonneg_left hP0_le_sqrt (Real.sqrt_nonneg (2 * (A : ℝ)))
          linarith
        have h4 : 4 * (A : ℝ) / (L.P L.jZero : ℝ) ≤ 4 * (A : ℝ) * ρ := by
          calc
            4 * (A : ℝ) / (L.P L.jZero : ℝ) = 4 * (A : ℝ) * (1 / (L.P L.jZero : ℝ)) := by ring
            _ ≤ 4 * (A : ℝ) * ρ := by gcongr
        have hsum2 :
            2 * (A : ℝ) / (L.P L.jZero : ℝ) + 2 * (A : ℝ) / (L.P L.jZero : ℝ) =
              4 * (A : ℝ) / (L.P L.jZero : ℝ) := by ring
        linarith
      linarith
    calc
      ∑ a ∈ badCof ∩ Finset.Ioc A (2 * A), (1 : ℝ) / (a : ℝ)
        ≤ ∑ _a ∈ badCof ∩ Finset.Ioc A (2 * A), (1 : ℝ) / (A : ℝ) := by
          refine Finset.sum_le_sum fun a ha ↦ ?_
          have ha_gt : A < a := (Finset.mem_Ioc.mp (Finset.mem_inter.mp ha).2).1
          exact one_div_le_one_div_of_le hA_pos (by exact_mod_cast ha_gt.le)
      _ = (#(badCof ∩ Finset.Ioc A (2 * A)) : ℝ) * (1 / (A : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (13 * ρ * (A : ℝ)) * (1 / (A : ℝ)) := by gcongr
      _ = 13 * ρ := by field_simp
  -- Step 5: Combine over all K dyadic blocks
  have hsum_biUnion :
      ∀ (S : Finset ℕ) (f : ℕ → Finset ℕ),
        ∑ a ∈ S.biUnion f, (1 : ℝ) / (a : ℝ) ≤ ∑ k ∈ S, ∑ a ∈ f k, (1 : ℝ) / (a : ℝ) := by
    intro S f
    induction S using Finset.induction_on with
    | empty => simp
    | insert k s hks ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hks]
      have hunion := Finset.sum_union_inter (s₁ := f k) (s₂ := s.biUnion f)
        (f := fun a : ℕ ↦ (1 : ℝ) / (a : ℝ))
      have hnonneg : (0 : ℝ) ≤ ∑ a ∈ f k ∩ s.biUnion f, (1 : ℝ) / (a : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith
  have hbad_recip : ∑ a ∈ badCof, (1 : ℝ) / (a : ℝ) ≤ (K : ℝ) * (13 * ρ) := by
    calc
      ∑ a ∈ badCof, (1 : ℝ) / (a : ℝ)
        ≤ ∑ a ∈ (Finset.range K).biUnion (fun k ↦
            badCof ∩ Finset.Ioc (2 ^ k * A0) (2 * (2 ^ k * A0))), (1 : ℝ) / (a : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ ↦ by positivity
      _ ≤ ∑ k ∈ Finset.range K,
            ∑ a ∈ badCof ∩ Finset.Ioc (2 ^ k * A0) (2 * (2 ^ k * A0)), (1 : ℝ) / (a : ℝ) :=
          hsum_biUnion _ _
      _ ≤ ∑ _k ∈ Finset.range K, (13 * ρ) := Finset.sum_le_sum hblock_sum
      _ = (K : ℝ) * (13 * ρ) := by simp
  have hK_le : (K : ℝ) ≤ 3 * Real.log (X : ℝ) := by
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        have hexp1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at this
    have hfl : (⌊Real.log (X : ℝ) / Real.log 2⌋₊ : ℝ) ≤ Real.log (X : ℝ) / Real.log 2 :=
      Nat.floor_le (by positivity)
    have hdiv : Real.log (X : ℝ) / Real.log 2 ≤ 2 * Real.log (X : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hK_cast : (K : ℝ) = (⌊Real.log (X : ℝ) / Real.log 2⌋₊ : ℝ) + 1 := by
      simp [K]
    linarith
  calc
    (1 / (X : ℝ)) * ∑ n ∈ Finset.Icc X (4 * X), gBad L n
      ≤ (1 / (X : ℝ)) * ∑ a ∈ badCof,
          (#((Finset.Icc X (4 * X)).filter fun n ↦ a ∣ n ∧ (n / a).Prime) : ℝ) := by
        gcongr
    _ ≤ (1 / (X : ℝ)) * ∑ a ∈ badCof,
          (8 * C_pi * (X : ℝ) / Real.log (X : ℝ)) * (1 / (a : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_cheb) (by positivity)
    _ = (8 * C_pi / Real.log (X : ℝ)) * ∑ a ∈ badCof, (1 : ℝ) / (a : ℝ) := by
        rw [← Finset.mul_sum]
        field_simp
    _ ≤ (8 * C_pi / Real.log (X : ℝ)) * ((K : ℝ) * (13 * ρ)) := by gcongr
    _ ≤ (8 * C_pi / Real.log (X : ℝ)) * ((3 * Real.log (X : ℝ)) * (13 * ρ)) := by gcongr
    _ = 312 * C_pi * ρ := by field_simp; ring

/-! ### Multiplicative Average Lower Bound for `gAll` -/

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hexp1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

theorem multAvg_gAll_ge {ε δ₂ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hδ0 : 0 < δ₂) (hδ1 : δ₂ ≤ 1 / 2) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ x : ℝ, (X : ℝ) ≤ x → x ≤ 2 * (X : ℝ) →
      (1 / δ₂) * ∑ n ∈ (Finset.Icc X (4 * X)).filter
        (fun n : ℕ ↦ x < (n : ℝ) ∧ (n : ℝ) ≤ x * Real.exp δ₂),
        gAll X ε n / (n : ℝ) ≥ ε / 16 := by
  obtain ⟨C_M, hC_M, hMert⟩ := mertens_prime_recip_Ioc
  -- Choose X₀ large enough for all asymptotic bounds simultaneously
  have h1 : Filter.Tendsto (fun X : ℕ ↦ (X : ℝ) ^ (ε / 4)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < ε / 4)).comp tendsto_natCast_atTop_atTop
  have h2 : Filter.Tendsto (fun X : ℕ ↦ Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ X : ℕ in Filter.atTop,
      64 ≤ (X : ℝ) ^ (ε / 4) ∧
      20 / (δ₂ * ε) ≤ (X : ℝ) ^ (ε / 4) ∧
      4 ≤ (X : ℝ) ^ (ε / 2) ∧
      (80 * C_M / ε + 100 / ε ^ 2 + 100) ≤ Real.log (X : ℝ) := by
    have h1a := h1.eventually_ge_atTop 64
    have h1b := h1.eventually_ge_atTop (20 / (δ₂ * ε))
    have h1c := ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < ε / 2)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 4
    have h2a := h2.eventually_ge_atTop (80 * C_M / ε + 100 / ε ^ 2 + 100)
    filter_upwards [h1a, h1b, h1c, h2a] with X ha hb hc hd
    exact ⟨ha, hb, hc, hd⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X₀, hX₀⟩ := hev
  refine ⟨X₀, fun X hX x hx_lo hx_hi ↦ ?_⟩
  obtain ⟨hX_64, hX_de, hX_4, hlogX_big⟩ := hX₀ X hX
  have hX_ge4 : (4 : ℝ) ≤ (X : ℝ) :=
    real_ge_one_of_rpow_ge_four (by linarith) (by linarith) hX_4
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hx_pos : 0 < x := by linarith
  have hexp_le2 : Real.exp δ₂ ≤ 2 := (Real.exp_le_exp.mpr hδ1).trans exp_half_le_two
  let y : ℝ := 8 * (X : ℝ) ^ (1 - ε / 2)
  let z : ℝ := (1 / 4) * (X : ℝ) ^ (1 - ε / 4)
  have hy_ge2 : (2 : ℝ) ≤ y := by
    have : (1 : ℝ) ≤ (X : ℝ) ^ (1 - ε / 2) := Real.one_le_rpow (by linarith) (by linarith)
    dsimp [y]; linarith
  have hy_le_z : y ≤ z := by
    dsimp [y, z]
    have hsplit : (X : ℝ) ^ (1 - ε / 4) = (X : ℝ) ^ (ε / 4) * (X : ℝ) ^ (1 - ε / 2) := by
      rw [← Real.rpow_add hX_pos]
      congr 1
      ring
    rw [hsplit]
    have hXp : 0 < (X : ℝ) ^ (1 - ε / 2) := Real.rpow_pos_of_pos hX_pos _
    nlinarith
  let Ps : Finset ℕ := (Finset.Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime
  let Ap : ℕ → Finset ℕ := fun p ↦ Finset.Ioc ⌊x / (p : ℝ)⌋₊ ⌊x * Real.exp δ₂ / (p : ℝ)⌋₊
  let Sx : Finset ℕ := (Finset.Icc X (4 * X)).filter
    fun n ↦ x < (n : ℝ) ∧ (n : ℝ) ≤ x * Real.exp δ₂
  -- Every (p, a) ∈ Ps.sigma Ap produces a distinct element a * p ∈ Sx with gAll = 1
  have hmem_all : ∀ p ∈ Ps, ∀ a ∈ Ap p,
      a * p ∈ Sx ∧ a ∈ allCofactors X ε := by
    intro p hp a ha
    have hp_mem := Finset.mem_filter.mp hp
    have hp_Ioc := Finset.mem_Ioc.mp hp_mem.1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_mem.2.pos
    have hp_gt_y : y < (p : ℝ) := by
      have h1 := Nat.lt_floor_add_one y
      have h2 : (⌊y⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp_Ioc.1
      linarith
    have hp_le_z : (p : ℝ) ≤ z := (Nat.cast_le.mpr hp_Ioc.2).trans (Nat.floor_le (by positivity))
    have ha_Ioc := Finset.mem_Ioc.mp ha
    have ha_gt : x / (p : ℝ) < (a : ℝ) := by
      have h1 := Nat.lt_floor_add_one (x / (p : ℝ))
      have h2 : (⌊x / (p : ℝ)⌋₊ : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast ha_Ioc.1
      linarith
    have ha_le : (a : ℝ) ≤ x * Real.exp δ₂ / (p : ℝ) :=
      (Nat.cast_le.mpr ha_Ioc.2).trans (Nat.floor_le (by positivity))
    have hap_gt_x : x < ((a * p : ℕ) : ℝ) := by
      push_cast
      exact (div_lt_iff₀ hp_pos).mp ha_gt
    have hap_le_xexp : ((a * p : ℕ) : ℝ) ≤ x * Real.exp δ₂ := by
      push_cast
      exact (le_div_iff₀ hp_pos).mp ha_le
    have ha_lo_cof : ⌊(X : ℝ) ^ (ε / 4)⌋₊ < a := by
      have h1 : (X : ℝ) ^ (ε / 4) < (a : ℝ) := by
        calc
          (X : ℝ) ^ (ε / 4) < 4 * (X : ℝ) ^ (ε / 4) := by
            have : (0 : ℝ) < (X : ℝ) ^ (ε / 4) := Real.rpow_pos_of_pos hX_pos _
            linarith
          _ = (X : ℝ) / z := by
            dsimp [z]
            rw [Real.rpow_sub hX_pos, Real.rpow_one]
            field_simp
          _ ≤ x / (p : ℝ) :=
            div_le_div₀ (by linarith) hx_lo hp_pos hp_le_z
          _ < (a : ℝ) := ha_gt
      have h2 : (⌊(X : ℝ) ^ (ε / 4)⌋₊ : ℝ) ≤ (X : ℝ) ^ (ε / 4) := Nat.floor_le (by positivity)
      exact_mod_cast h2.trans_lt h1
    have ha_hi_cof : a ≤ ⌊(X : ℝ) ^ (ε / 2)⌋₊ := by
      have h1 : (a : ℝ) ≤ (1 / 2 : ℝ) * (X : ℝ) ^ (ε / 2) := by
        calc
          (a : ℝ) ≤ x * Real.exp δ₂ / (p : ℝ) := ha_le
          _ ≤ (2 * (X : ℝ) * 2) / y :=
            div_le_div₀ (by positivity) (by nlinarith) (by linarith) hp_gt_y.le
          _ = (1 / 2 : ℝ) * (X : ℝ) ^ (ε / 2) := by
            dsimp [y]
            rw [Real.rpow_sub hX_pos, Real.rpow_one]
            field_simp
            ring
      have h2 : (a : ℝ) ≤ (X : ℝ) ^ (ε / 2) := by
        have : (0 : ℝ) ≤ (X : ℝ) ^ (ε / 2) := by positivity
        linarith
      exact Nat.le_floor h2
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hap_gt_x, hap_le_xexp⟩,
      Finset.mem_Ioc.mpr ⟨ha_lo_cof, ha_hi_cof⟩⟩
    · exact_mod_cast (hx_lo.trans_lt hap_gt_x).le
    · have : ((a * p : ℕ) : ℝ) ≤ 4 * (X : ℝ) := by nlinarith
      exact_mod_cast this
  -- Sum over Sx is at least sum over Ps.sigma Ap
  have hsum_ge_sigma :
      ∑ p ∈ Ps, ∑ a ∈ Ap p, (1 : ℝ) / (x * Real.exp δ₂) ≤
        ∑ n ∈ Sx, gAll X ε n / (n : ℝ) := by
    let f : (Σ _ : ℕ, ℕ) → ℕ := fun pa ↦ pa.2 * pa.1
    have hmap : ∀ pa ∈ Ps.sigma Ap, f pa ∈ Sx := fun pa hpa ↦ by
      obtain ⟨hp, ha⟩ := Finset.mem_sigma.mp hpa
      exact (hmem_all pa.1 hp pa.2 ha).1
    have hinj : Set.InjOn f (Ps.sigma Ap : Set (Σ _ : ℕ, ℕ)) := by
      intro pa₁ hpa₁ pa₂ hpa₂ heq
      obtain ⟨hp₁, ha₁⟩ := Finset.mem_sigma.mp hpa₁
      obtain ⟨hp₂, ha₂⟩ := Finset.mem_sigma.mp hpa₂
      have hm₁ := hmem_all pa₁.1 hp₁ pa₁.2 ha₁
      have hm₂ := hmem_all pa₂.1 hp₂ pa₂.2 ha₂
      have hprime₁ : pa₁.1.Prime := (Finset.mem_filter.mp hp₁).2
      have hprime₂ : pa₂.1.Prime := (Finset.mem_filter.mp hp₂).2
      have hn : f pa₁ ∈ Finset.Icc X (4 * X) := (Finset.mem_filter.mp hm₁.1).1
      have hdiv₁ : pa₁.2 ∣ f pa₁ := dvd_mul_right pa₁.2 pa₁.1
      have hdiv₂ : pa₂.2 ∣ f pa₁ := heq ▸ dvd_mul_right pa₂.2 pa₂.1
      have ha₁_pos : 0 < pa₁.2 := by
        have := (Finset.mem_Ioc.mp hm₁.2).1; omega
      have ha₂_pos : 0 < pa₂.2 := by
        have := (Finset.mem_Ioc.mp hm₂.2).1; omega
      have hq₁ : f pa₁ / pa₁.2 = pa₁.1 := Nat.mul_div_right pa₁.1 ha₁_pos
      have hq₂ : f pa₁ / pa₂.2 = pa₂.1 := by
        dsimp [f] at heq ⊢
        rw [heq, Nat.mul_div_right pa₂.1 ha₂_pos]
      have ha_eq : pa₁.2 = pa₂.2 :=
        (unique_large_prime_factor hε0 hε1 hX_4 hn).2 pa₁.2 hm₁.2 pa₂.2 hm₂.2 hdiv₁ hdiv₂
          (hq₁ ▸ hprime₁) (hq₂ ▸ hprime₂)
      have hp_eq : pa₁.1 = pa₂.1 := by
        dsimp [f] at heq
        rw [ha_eq] at heq
        exact Nat.eq_of_mul_eq_mul_left ha₂_pos heq
      cases pa₁; cases pa₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at hp_eq ha_eq ⊢
      exact ⟨hp_eq, ha_eq⟩
    calc
      ∑ p ∈ Ps, ∑ a ∈ Ap p, (1 : ℝ) / (x * Real.exp δ₂)
        = ∑ pa ∈ Ps.sigma Ap, (1 : ℝ) / (x * Real.exp δ₂) :=
          (Finset.sum_sigma Ps Ap (fun _ ↦ (1 : ℝ) / (x * Real.exp δ₂))).symm
      _ ≤ ∑ pa ∈ Ps.sigma Ap, gAll X ε (f pa) / ((f pa : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun pa hpa ↦ ?_
          obtain ⟨hp, ha⟩ := Finset.mem_sigma.mp hpa
          have hm := hmem_all pa.1 hp pa.2 ha
          have ha_pos : 0 < pa.2 := by have := (Finset.mem_Ioc.mp hm.2).1; omega
          have hprime : pa.1.Prime := (Finset.mem_filter.mp hp).2
          have hg1 : gAll X ε (f pa) = 1 := by
            unfold gAll
            rw [ite_eq_left ⟨(Finset.mem_filter.mp hm.1).1, pa.2, hm.2, dvd_mul_right pa.2 pa.1,
              by simpa [f, Nat.mul_div_right pa.1 ha_pos] using hprime⟩]
          rw [hg1]
          have hfp_pos : (0 : ℝ) < ((f pa : ℕ) : ℝ) := by
            have := (Finset.mem_filter.mp hm.1).2.1
            linarith
          have hfp_le : ((f pa : ℕ) : ℝ) ≤ x * Real.exp δ₂ := (Finset.mem_filter.mp hm.1).2.2
          exact one_div_le_one_div_of_le hfp_pos hfp_le
      _ = ∑ n ∈ (Ps.sigma Ap).image f, gAll X ε n / (n : ℝ) :=
          (Finset.sum_image (f := fun n : ℕ ↦ gAll X ε n / (n : ℝ))
            fun a ha b hb h ↦ hinj ha hb h).symm
      _ ≤ ∑ n ∈ Sx, gAll X ε n / (n : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ ↦ ?_
          · intro n hn
            obtain ⟨pa, hpa, rfl⟩ := Finset.mem_image.mp hn
            exact hmap pa hpa
          · exact div_nonneg (gAll_nonneg X ε n) (Nat.cast_nonneg n)
  -- Lower bound each #Ap p
  have hAp_lo : ∀ p ∈ Ps,
      x * (Real.exp δ₂ - 1) / (p : ℝ) - 1 ≤ (#(Ap p) : ℝ) := by
    intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp δ₂ := Real.one_le_exp hδ0.le
    have hle : ⌊x / (p : ℝ)⌋₊ ≤ ⌊x * Real.exp δ₂ / (p : ℝ)⌋₊ :=
      Nat.floor_le_floor (div_le_div_of_nonneg_right (by nlinarith) hp_pos.le)
    simp only [Ap, Nat.card_Ioc, Nat.cast_sub hle]
    have hhi := Nat.lt_floor_add_one (x * Real.exp δ₂ / (p : ℝ))
    have hlo : (⌊x / (p : ℝ)⌋₊ : ℝ) ≤ x / (p : ℝ) := Nat.floor_le (by positivity)
    have hdiff : x * Real.exp δ₂ / (p : ℝ) - x / (p : ℝ) = x * (Real.exp δ₂ - 1) / (p : ℝ) := by
      ring
    linarith
  have hsum_lo :
      ((Real.exp δ₂ - 1) / Real.exp δ₂) * (∑ p ∈ Ps, (1 : ℝ) / (p : ℝ)) -
        (#Ps : ℝ) / (x * Real.exp δ₂) ≤
        ∑ p ∈ Ps, ∑ _a ∈ Ap p, (1 : ℝ) / (x * Real.exp δ₂) := by
    have hterm : ∀ p ∈ Ps,
        ((Real.exp δ₂ - 1) / Real.exp δ₂) * ((1 : ℝ) / (p : ℝ)) - 1 / (x * Real.exp δ₂) ≤
          ∑ _a ∈ Ap p, (1 : ℝ) / (x * Real.exp δ₂) := by
      intro p hp
      rw [Finset.sum_const, nsmul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_right (hAp_lo p hp)
        (show (0 : ℝ) ≤ 1 / (x * Real.exp δ₂) by positivity)
      calc
        ((Real.exp δ₂ - 1) / Real.exp δ₂) * ((1 : ℝ) / (p : ℝ)) - 1 / (x * Real.exp δ₂)
          = (x * (Real.exp δ₂ - 1) / (p : ℝ) - 1) * (1 / (x * Real.exp δ₂)) := by
            field_simp
        _ ≤ (#(Ap p) : ℝ) * (1 / (x * Real.exp δ₂)) := h1
    calc
      ((Real.exp δ₂ - 1) / Real.exp δ₂) * (∑ p ∈ Ps, (1 : ℝ) / (p : ℝ)) -
          (#Ps : ℝ) / (x * Real.exp δ₂)
        = ∑ p ∈ Ps, (((Real.exp δ₂ - 1) / Real.exp δ₂) * ((1 : ℝ) / (p : ℝ)) -
            1 / (x * Real.exp δ₂)) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ ∑ p ∈ Ps, ∑ _a ∈ Ap p, (1 : ℝ) / (x * Real.exp δ₂) := Finset.sum_le_sum hterm
  -- Bound the Mertens prime reciprocal sum
  have hlog_y_lo : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log y := by
    have h1 : (X : ℝ) ^ ((1 : ℝ) / 2) ≤ y := by
      dsimp [y]
      calc
        (X : ℝ) ^ ((1 : ℝ) / 2) ≤ (X : ℝ) ^ (1 - ε / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ ≤ 8 * (X : ℝ) ^ (1 - ε / 2) := by
          have : (0 : ℝ) ≤ (X : ℝ) ^ (1 - ε / 2) := by positivity
          linarith
    have h2 := Real.log_le_log (Real.rpow_pos_of_pos hX_pos _) h1
    rwa [Real.log_rpow hX_pos] at h2
  have hlog_y_pos : 0 < Real.log y := by
    have : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
    linarith
  have hlog_ratio : 1 + ε / 4 ≤ Real.log z / Real.log y := by
    have hlogz : Real.log z = (1 - ε / 4) * Real.log (X : ℝ) - Real.log 4 := by
      dsimp [z]
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hX_pos _).ne',
        Real.log_rpow hX_pos, Real.log_div (by norm_num) (by norm_num), Real.log_one]
      ring
    have hlogy : Real.log y = (1 - ε / 2) * Real.log (X : ℝ) + Real.log 8 := by
      dsimp [y]
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hX_pos _).ne', Real.log_rpow hX_pos]
      ring
    rw [le_div_iff₀ hlog_y_pos, hlogz, hlogy]
    have hlog4 : Real.log 4 ≤ 4 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
    have hlog8 : Real.log 8 ≤ 8 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num); linarith
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hlog8_nn : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
    have hquad : (100 / ε ^ 2 : ℝ) ≤ Real.log (X : ℝ) := by
      have : (0 : ℝ) ≤ 80 * C_M / ε := by positivity
      linarith
    have hmul_eps : (100 : ℝ) ≤ ε ^ 2 * Real.log (X : ℝ) := by
      have h1 := (div_le_iff₀ (sq_pos_of_pos hε0)).mp hquad
      linarith
    nlinarith only [hε0, hε1, hlog4, hlog8, hlog4_nn, hlog8_nn, hmul_eps]
  have hlog_log_ratio : ε / 5 ≤ Real.log (Real.log z / Real.log y) := by
    have h1 : Real.log (1 + ε / 4) ≤ Real.log (Real.log z / Real.log y) :=
      Real.log_le_log (by linarith) hlog_ratio
    have h2 : (ε / 4) / (1 + ε / 4) ≤ Real.log (1 + ε / 4) := by
      have hpos : 0 < 1 + ε / 4 := by linarith
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      rw [Real.log_inv] at hinv
      have hident : 1 - (1 + ε / 4)⁻¹ = (ε / 4) / (1 + ε / 4) := by field_simp; ring
      linarith
    have h3 : ε / 5 ≤ (ε / 4) / (1 + ε / 4) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith only [hε0, hε1]
    linarith
  have hmert_lo : 7 * ε / 40 ≤ ∑ p ∈ Ps, (1 : ℝ) / (p : ℝ) := by
    have hm := hMert y z hy_ge2 hy_le_z
    have herr : C_M / Real.log y ≤ ε / 40 := by
      have hlogX_C : 80 * C_M / ε ≤ Real.log (X : ℝ) := by
        have : (0 : ℝ) ≤ 100 / ε ^ 2 := by positivity
        linarith
      rw [div_le_iff₀ hlog_y_pos]
      have h2 : 80 * C_M ≤ Real.log (X : ℝ) * ε := (div_le_iff₀ hε0).mp hlogX_C
      nlinarith only [hε0, hlog_y_lo, h2]
    change |∑ p ∈ Ps, (1 : ℝ) / (p : ℝ) - Real.log (Real.log z / Real.log y)| ≤ C_M / Real.log y at hm
    rw [abs_le] at hm
    linarith
  -- Bound the error term #Ps / (δ₂ * x * exp δ₂) ≤ ε / 80
  have hPs_err : (#Ps : ℝ) / (δ₂ * x * Real.exp δ₂) ≤ ε / 80 := by
    have hPs_le : (#Ps : ℝ) ≤ z := by
      have h1 : #Ps ≤ ⌊z⌋₊ := by
        calc
          #Ps ≤ #(Finset.Ioc ⌊y⌋₊ ⌊z⌋₊) := Finset.card_le_card (Finset.filter_subset _ _)
          _ = ⌊z⌋₊ - ⌊y⌋₊ := Nat.card_Ioc _ _
          _ ≤ ⌊z⌋₊ := Nat.sub_le _ _
      exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp δ₂ := Real.one_le_exp hδ0.le
    calc
      (#Ps : ℝ) / (δ₂ * x * Real.exp δ₂)
        ≤ z / (δ₂ * (X : ℝ) * 1) := by
          refine div_le_div₀ (by positivity) hPs_le (by positivity) ?_
          exact mul_le_mul (mul_le_mul_of_nonneg_left hx_lo hδ0.le) hexp_ge1 (by norm_num)
            (by positivity)
      _ = 1 / (4 * δ₂ * (X : ℝ) ^ (ε / 4)) := by
          dsimp [z]
          rw [Real.rpow_sub hX_pos, Real.rpow_one]
          field_simp
      _ ≤ ε / 80 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have h1 : 20 ≤ (X : ℝ) ^ (ε / 4) * (δ₂ * ε) :=
            (div_le_iff₀ (mul_pos hδ0 hε0)).mp hX_de
          nlinarith only [h1]
  -- Bound (exp δ₂ - 1) / (δ₂ * exp δ₂) ≥ 1 / 2
  have hfac_ge : (1 / 2 : ℝ) ≤ (Real.exp δ₂ - 1) / (δ₂ * Real.exp δ₂) := by
    rw [le_div_iff₀ (mul_pos hδ0 (Real.exp_pos δ₂))]
    have h1 : δ₂ + 1 ≤ Real.exp δ₂ := Real.add_one_le_exp δ₂
    nlinarith only [hδ0, h1, hexp_le2]
  -- Combine all bounds
  have hcomb :
      (1 / δ₂) * ∑ n ∈ Sx, gAll X ε n / (n : ℝ) ≥
        ((Real.exp δ₂ - 1) / (δ₂ * Real.exp δ₂)) * (∑ p ∈ Ps, (1 : ℝ) / (p : ℝ)) -
          (#Ps : ℝ) / (δ₂ * x * Real.exp δ₂) := by
    have h1 := mul_le_mul_of_nonneg_left (hsum_lo.trans hsum_ge_sigma)
      (show (0 : ℝ) ≤ 1 / δ₂ by positivity)
    have heq :
        (1 / δ₂) * (((Real.exp δ₂ - 1) / Real.exp δ₂) * (∑ p ∈ Ps, (1 : ℝ) / (p : ℝ)) -
          (#Ps : ℝ) / (x * Real.exp δ₂)) =
        ((Real.exp δ₂ - 1) / (δ₂ * Real.exp δ₂)) * (∑ p ∈ Ps, (1 : ℝ) / (p : ℝ)) -
          (#Ps : ℝ) / (δ₂ * x * Real.exp δ₂) := by ring
    linarith
  have hprod_ge : (1 / 2 : ℝ) * (7 * ε / 40) ≤
      ((Real.exp δ₂ - 1) / (δ₂ * Real.exp δ₂)) * (∑ p ∈ Ps, (1 : ℝ) / (p : ℝ)) :=
    mul_le_mul hfac_ge hmert_lo (by positivity) (by positivity)
  linarith

/-! ### Construction of the Scale Ladder (`exists_scaleLadder`) -/

private lemma sum_range_inv_mul_succ (J : ℕ) :
    ∑ j ∈ Finset.range J, (1 : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) =
      1 - 1 / ((J : ℝ) + 1) := by
  induction J with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

private lemma sum_fin_inv_mul_succ_le (J : ℕ) :
    ∑ j : Fin J, (1 : ℝ) / (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)) ≤ 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)))]
  rw [sum_range_inv_mul_succ]
  have : (0 : ℝ) ≤ 1 / ((J : ℝ) + 1) := by positivity
  linarith

private lemma log_le_self_of_pos {x : ℝ} (hx : 0 < x) : Real.log x ≤ x := by
  linarith [Real.log_le_sub_one_of_pos hx]

private lemma log_add_one_le_self {x : ℝ} (hx : 1 ≤ x) : Real.log x + 1 ≤ x := by
  linarith [Real.log_le_sub_one_of_pos (show 0 < x by linarith)]

private lemma log_le_mul_add_log_inv {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    Real.log x ≤ c * x + Real.log (1 / c) := by
  have h1 : x = (c * x) * (1 / c) := by field_simp
  have h2 : Real.log x = Real.log (c * x) + Real.log (1 / c) := by
    conv_lhs => rw [h1]
    exact Real.log_mul (mul_pos hc hx).ne' (one_div_pos.mpr hc).ne'
  linarith [log_le_self_of_pos (mul_pos hc hx)]

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

private lemma floor_exp_bounds {u : ℝ} (hu : 2 ≤ u) :
    4 ≤ ⌊Real.exp u⌋₊ ∧
    u - 1 ≤ Real.log (⌊Real.exp u⌋₊ : ℝ) ∧
    Real.log (⌊Real.exp u⌋₊ : ℝ) ≤ u := by
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith only [hexp1, hsq]
  have hexp_ge4 : (4 : ℝ) ≤ Real.exp u := hexp2.trans (Real.exp_le_exp.mpr hu)
  have hfl_ge4 : 4 ≤ ⌊Real.exp u⌋₊ := Nat.le_floor hexp_ge4
  have hfl_pos : (0 : ℝ) < (⌊Real.exp u⌋₊ : ℝ) := by exact_mod_cast (show 0 < ⌊Real.exp u⌋₊ by omega)
  have hfl_le : (⌊Real.exp u⌋₊ : ℝ) ≤ Real.exp u := Nat.floor_le (Real.exp_pos u).le
  have hfl_lo : Real.exp u / 2 ≤ (⌊Real.exp u⌋₊ : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.exp u)
    linarith
  refine ⟨hfl_ge4, ?_, ?_⟩
  · have hlog := Real.log_le_log (by positivity) hfl_lo
    rw [Real.log_div (Real.exp_pos u).ne' (by norm_num), Real.log_exp] at hlog
    linarith [log_two_le_one]
  · have hlog := Real.log_le_log hfl_pos hfl_le
    rwa [Real.log_exp] at hlog

private lemma log_factorial_le_mul_log {n : ℕ} (_hn : 1 ≤ n) :
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hfac_le : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  calc
    Real.log (n.factorial : ℝ) ≤ Real.log ((n : ℝ) ^ n) := Real.log_le_log hfac_pos hfac_le
    _ = (n : ℝ) * Real.log (n : ℝ) := Real.log_pow (n : ℝ) n

/-! #### Inductive Tower Sequence for `exists_scaleLadder` -/

private noncomputable def towerC0 (αTop ρ C_M : ℝ) : ℝ :=
  max 100 (Real.log (64 / αTop) + 10 / ρ + C_M + 10)

private noncomputable def towerAlpha (αTop : ℝ) (j : ℕ) : ℝ :=
  αTop * (1 - 1 / (2 : ℝ) ^ (j + 1))

private noncomputable def towerGap (αTop : ℝ) (j : ℕ) : ℝ :=
  αTop / (2 : ℝ) ^ (j + 2)

private noncomputable def towerM (ρ : ℝ) (j : ℕ) : ℝ :=
  (2 / ρ) * (((j : ℝ) + 1) * ((j : ℝ) + 2)) + 2

private noncomputable def towerB (αTop ρ : ℝ) (j : ℕ) : ℝ :=
  (16 / towerGap αTop j) * Real.exp (towerM ρ j)

private noncomputable def towerL (αTop ρ C_M : ℝ) : ℕ → ℝ
  | 0 => 40000 * towerC0 αTop ρ C_M / towerGap αTop 0
  | j + 1 => Real.exp ((towerGap αTop j / 32) * towerL αTop ρ C_M j)

private noncomputable def towerU (αTop ρ C_M : ℝ) (j : ℕ) : ℝ :=
  Real.exp (towerM ρ j) * towerL αTop ρ C_M j

private lemma towerGap_pos {αTop : ℝ} (hα : 0 < αTop) (j : ℕ) : 0 < towerGap αTop j := by
  unfold towerGap
  positivity

private lemma towerGap_eq_sub (αTop : ℝ) (j : ℕ) :
    towerAlpha αTop (j + 1) - towerAlpha αTop j = towerGap αTop j := by
  unfold towerAlpha towerGap
  rw [pow_succ (2 : ℝ) (j + 1)]
  field_simp
  ring

private lemma towerC0_bounds {αTop ρ C_M : ℝ} (hα0 : 0 < αTop) (hα1 : αTop < 1 / 20)
    (hρ0 : 0 < ρ) (hCM : 0 < C_M) :
    100 ≤ towerC0 αTop ρ C_M ∧
    Real.log (64 / αTop) ≤ towerC0 αTop ρ C_M ∧
    10 / ρ ≤ towerC0 αTop ρ C_M ∧
    C_M + 10 ≤ towerC0 αTop ρ C_M ∧
    Real.log (1 / ρ) ≤ towerC0 αTop ρ C_M := by
  have hlog64_nn : 0 ≤ Real.log (64 / αTop) := by
    refine Real.log_nonneg ?_
    rw [one_le_div hα0]
    linarith
  have h1 : 100 ≤ towerC0 αTop ρ C_M := le_max_left _ _
  have h2 : Real.log (64 / αTop) + 10 / ρ + C_M + 10 ≤ towerC0 αTop ρ C_M := le_max_right _ _
  have h10rho_pos : 0 < 10 / ρ := by positivity
  have h1le10 : 1 / ρ ≤ 10 / ρ := by
    rw [div_le_div_iff_of_pos_right hρ0]
    norm_num
  have hlog_rho : Real.log (1 / ρ) ≤ 10 / ρ :=
    (log_le_self_of_pos (one_div_pos.mpr hρ0)).trans h1le10
  refine ⟨h1, ?_, ?_, ?_, ?_⟩ <;> linarith

private lemma towerL_inv {αTop ρ C_M : ℝ} (hα0 : 0 < αTop) (hα1 : αTop < 1 / 20)
    (hρ0 : 0 < ρ) (hCM : 0 < C_M) (j : ℕ) :
    towerC0 αTop ρ C_M * ((j : ℝ) + 2) ^ 2 ≤
      (towerGap αTop j / 10000) * towerL αTop ρ C_M j := by
  obtain ⟨hC100, hClog, _, _, _⟩ := towerC0_bounds hα0 hα1 hρ0 hCM
  induction j with
  | zero =>
    unfold towerL
    have hg0 : towerGap αTop 0 ≠ 0 := (towerGap_pos hα0 0).ne'
    simp only [Nat.cast_zero]
    field_simp
    ring_nf
    rfl
  | succ k ih =>
    let C0 := towerC0 αTop ρ C_M
    let A := (towerGap αTop k / 32) * towerL αTop ρ C_M k
    have hA_ge : 300 * C0 * ((k : ℝ) + 2) ^ 2 ≤ A := by
      have hscale : A = (10000 / 32 : ℝ) * ((towerGap αTop k / 10000) * towerL αTop ρ C_M k) := by
        dsimp [A]; ring
      have hnn : 0 ≤ C0 * ((k : ℝ) + 2) ^ 2 := by positivity
      dsimp [C0] at hnn ⊢
      linarith
    have hg1_pos : 0 < towerGap αTop (k + 1) := towerGap_pos hα0 (k + 1)
    have hrhs_pos : 0 < (10000 / towerGap αTop (k + 1)) * C0 * (((k + 1 : ℕ) : ℝ) + 2) ^ 2 := by
      positivity
    -- Show log of RHS ≤ A
    have hlog_rhs :
        Real.log ((10000 / towerGap αTop (k + 1)) * C0 * (((k + 1 : ℕ) : ℝ) + 2) ^ 2) ≤ A := by
      have hrewrite :
          (10000 / towerGap αTop (k + 1)) * C0 * (((k + 1 : ℕ) : ℝ) + 2) ^ 2 =
            ((10000 / 64) * (64 / αTop)) * ((2 : ℝ) ^ (k + 3) * (C0 * ((k : ℝ) + 3) ^ 2)) := by
        unfold towerGap
        push_cast
        field_simp
        ring
      rw [hrewrite]
      have hpos1 : 0 < (10000 / 64 : ℝ) * (64 / αTop) := by positivity
      have hpos2 : 0 < (2 : ℝ) ^ (k + 3) * (C0 * ((k : ℝ) + 3) ^ 2) := by positivity
      have hpos3 : 0 < C0 * ((k : ℝ) + 3) ^ 2 := by positivity
      rw [Real.log_mul hpos1.ne' hpos2.ne',
        Real.log_mul (by norm_num) (by positivity),
        Real.log_mul (by positivity) hpos3.ne',
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow]
      have hl1 : Real.log (10000 / 64 : ℝ) ≤ 200 := by
        linarith [log_le_self_of_pos (show (0 : ℝ) < 10000 / 64 by norm_num)]
      have hl2 : Real.log C0 ≤ C0 := log_le_self_of_pos (by linarith)
      have hl3 : Real.log ((k : ℝ) + 3) ≤ (k : ℝ) + 3 := log_le_self_of_pos (by positivity)
      have h2l : ((k + 3 : ℕ) : ℝ) * Real.log 2 ≤ ((k : ℝ) + 3) := by
        push_cast
        nlinarith only [log_two_le_one]
      have hk_sq : (k : ℝ) + 3 ≤ ((k : ℝ) + 2) ^ 2 := by
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith only [hk_nn]
      have hC_ge1 : (1 : ℝ) ≤ ((k : ℝ) + 2) ^ 2 := by
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith only [hk_nn]
      have hsum_le :
          Real.log (10000 / 64 : ℝ) + Real.log (64 / αTop) +
            (((k + 3 : ℕ) : ℝ) * Real.log 2 +
              (Real.log C0 + (2 : ℝ) * Real.log ((k : ℝ) + 3))) ≤
          300 * C0 * ((k : ℝ) + 2) ^ 2 := by
        nlinarith only [hC100, hClog, hl1, hl2, hl3, h2l, hk_sq, hC_ge1]
      exact hsum_le.trans hA_ge
    have hexp := Real.exp_le_exp.mpr hlog_rhs
    rw [Real.exp_log hrhs_pos] at hexp
    change C0 * (((k + 1 : ℕ) : ℝ) + 2) ^ 2 ≤ (towerGap αTop (k + 1) / 10000) * Real.exp A
    have hmul := mul_le_mul_of_nonneg_left hexp
      (show (0 : ℝ) ≤ towerGap αTop (k + 1) / 10000 by positivity)
    calc
      C0 * (((k + 1 : ℕ) : ℝ) + 2) ^ 2
        = (towerGap αTop (k + 1) / 10000) *
            ((10000 / towerGap αTop (k + 1)) * C0 * (((k + 1 : ℕ) : ℝ) + 2) ^ 2) := by
          field_simp
      _ ≤ (towerGap αTop (k + 1) / 10000) * Real.exp A := hmul

private lemma towerL_ge_two_pow {αTop ρ C_M : ℝ} (hα0 : 0 < αTop) (hα1 : αTop < 1 / 20)
    (hρ0 : 0 < ρ) (hCM : 0 < C_M) (j : ℕ) :
    (2 : ℝ) ^ (j + 2) ≤ towerL αTop ρ C_M j ∧
    10000 * towerC0 αTop ρ C_M ≤ towerL αTop ρ C_M j := by
  have hinv := towerL_inv hα0 hα1 hρ0 hCM j
  obtain ⟨hC100, _, _, _, _⟩ := towerC0_bounds hα0 hα1 hρ0 hCM
  have hg_pos : 0 < towerGap αTop j := towerGap_pos hα0 j
  have hL_ge :
      (10000 / towerGap αTop j) * towerC0 αTop ρ C_M * ((j : ℝ) + 2) ^ 2 ≤
        towerL αTop ρ C_M j := by
    have h1 := mul_le_mul_of_nonneg_left hinv (show (0 : ℝ) ≤ 10000 / towerGap αTop j by positivity)
    have h2 : (10000 / towerGap αTop j) * ((towerGap αTop j / 10000) * towerL αTop ρ C_M j) =
        towerL αTop ρ C_M j := by field_simp
    linarith
  have hdiv_ge : (2 : ℝ) ^ (j + 2) ≤ 10000 / towerGap αTop j := by
    unfold towerGap
    rw [le_div_iff₀ (by positivity)]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (j + 2) := by positivity
    have : (2 : ℝ) ^ (j + 2) * (αTop / (2 : ℝ) ^ (j + 2)) = αTop := by field_simp
    linarith
  have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 2) := one_le_pow₀ (by norm_num)
  have hsq_ge1 : (1 : ℝ) ≤ ((j : ℝ) + 2) ^ 2 := by
    have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    nlinarith only [this]
  constructor
  · have hC1 : (1 : ℝ) ≤ towerC0 αTop ρ C_M := by linarith
    calc
      (2 : ℝ) ^ (j + 2) ≤ (10000 / towerGap αTop j) * 1 * 1 := by linarith
      _ ≤ (10000 / towerGap αTop j) * towerC0 αTop ρ C_M * ((j : ℝ) + 2) ^ 2 := by gcongr
      _ ≤ towerL αTop ρ C_M j := hL_ge
  · have hinv_ge : (10000 : ℝ) ≤ 10000 / towerGap αTop j := by
      rw [le_div_iff₀ hg_pos]
      have hg_le1 : towerGap αTop j ≤ 1 := by
        unfold towerGap
        rw [div_le_one (by positivity)]
        linarith
      nlinarith only [hg_le1]
    calc
      10000 * towerC0 αTop ρ C_M
        = 10000 * towerC0 αTop ρ C_M * 1 := by ring
      _ ≤ (10000 / towerGap αTop j) * towerC0 αTop ρ C_M * ((j : ℝ) + 2) ^ 2 := by gcongr
      _ ≤ towerL αTop ρ C_M j := hL_ge

private lemma log_towerB_le {αTop ρ C_M : ℝ} (hα0 : 0 < αTop) (hα1 : αTop < 1 / 20)
    (hρ0 : 0 < ρ) (hCM : 0 < C_M) (j : ℕ) :
    Real.log (towerB αTop ρ j) ≤ 3 * towerC0 αTop ρ C_M * ((j : ℝ) + 2) ^ 2 := by
  obtain ⟨hC100, hClog, hCrho, _, _⟩ := towerC0_bounds hα0 hα1 hρ0 hCM
  unfold towerB towerM towerGap
  have hrew :
      16 / (αTop / (2 : ℝ) ^ (j + 2)) *
          Real.exp (2 / ρ * (((j : ℝ) + 1) * ((j : ℝ) + 2)) + 2) =
        ((16 / αTop) * (2 : ℝ) ^ (j + 2)) *
          Real.exp (2 / ρ * (((j : ℝ) + 1) * ((j : ℝ) + 2)) + 2) := by
    field_simp
  rw [hrew, Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
  have h1 : Real.log (16 / αTop) ≤ Real.log (64 / αTop) :=
    Real.log_le_log (by positivity) (by gcongr; norm_num)
  have h2 : ((j + 2 : ℕ) : ℝ) * Real.log 2 ≤ (j : ℝ) + 2 := by
    push_cast
    nlinarith only [log_two_le_one]
  have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have h3 : (2 / ρ) * (((j : ℝ) + 1) * ((j : ℝ) + 2)) ≤ towerC0 αTop ρ C_M * ((j : ℝ) + 2) ^ 2 := by
    have : ((j : ℝ) + 1) * ((j : ℝ) + 2) ≤ ((j : ℝ) + 2) ^ 2 := by nlinarith only [hj_nn]
    have h2rho : 2 / ρ ≤ towerC0 αTop ρ C_M := by
      have h2le10 : 2 / ρ ≤ 10 / ρ := by
        rw [div_le_div_iff_of_pos_right hρ0]; norm_num
      linarith
    exact mul_le_mul h2rho this (by positivity) (by linarith)
  have hsq1 : (1 : ℝ) ≤ ((j : ℝ) + 2) ^ 2 := by nlinarith only [hj_nn]
  have hj2_sq : (j : ℝ) + 2 ≤ ((j : ℝ) + 2) ^ 2 := by nlinarith only [hj_nn]
  nlinarith only [hC100, hClog, h1, h2, h3, hsq1, hj2_sq]

private lemma towerB_mul_L_lt_next {αTop ρ C_M : ℝ} (hα0 : 0 < αTop) (hα1 : αTop < 1 / 20)
    (hρ0 : 0 < ρ) (hCM : 0 < C_M) (j : ℕ) :
    towerB αTop ρ j * towerL αTop ρ C_M j < towerL αTop ρ C_M (j + 1) := by
  obtain ⟨hC100, hClog, _, _, _⟩ := towerC0_bounds hα0 hα1 hρ0 hCM
  have hinv := towerL_inv hα0 hα1 hρ0 hCM j
  have hL_pos : 0 < towerL αTop ρ C_M j := by
    have := (towerL_ge_two_pow hα0 hα1 hρ0 hCM j).1
    have : (0 : ℝ) < (2 : ℝ) ^ (j + 2) := by positivity
    linarith
  have hg_pos : 0 < towerGap αTop j := towerGap_pos hα0 j
  have hB_pos : 0 < towerB αTop ρ j := by unfold towerB; positivity
  have hlogB := log_towerB_le hα0 hα1 hρ0 hCM j
  have hlogL :
      Real.log (towerL αTop ρ C_M j) ≤
        (towerGap αTop j / 64) * towerL αTop ρ C_M j +
          2 * towerC0 αTop ρ C_M * ((j : ℝ) + 2) ^ 2 := by
    have h1 := log_le_mul_add_log_inv hL_pos (show 0 < towerGap αTop j / 64 by positivity)
    have h2 : Real.log (1 / (towerGap αTop j / 64)) =
        Real.log (64 / αTop) + ((j + 2 : ℕ) : ℝ) * Real.log 2 := by
      have heq : 1 / (towerGap αTop j / 64) = (64 / αTop) * (2 : ℝ) ^ (j + 2) := by
        unfold towerGap; field_simp
      rw [heq, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have h3 : ((j + 2 : ℕ) : ℝ) * Real.log 2 ≤ (j : ℝ) + 2 := by
      push_cast; nlinarith only [log_two_le_one]
    have h4 : Real.log (1 / (towerGap αTop j / 64)) ≤
        2 * towerC0 αTop ρ C_M * ((j : ℝ) + 2) ^ 2 := by
      rw [h2]
      have hsq1 : (1 : ℝ) ≤ ((j : ℝ) + 2) ^ 2 := by nlinarith only [hj_nn]
      have hj2_sq : (j : ℝ) + 2 ≤ ((j : ℝ) + 2) ^ 2 := by nlinarith only [hj_nn]
      nlinarith only [hC100, hClog, h3, hsq1, hj2_sq]
    linarith
  have hlog_lt :
      Real.log (towerB αTop ρ j * towerL αTop ρ C_M j) <
        (towerGap αTop j / 32) * towerL αTop ρ C_M j := by
    rw [Real.log_mul hB_pos.ne' hL_pos.ne']
    have hC_pos : 0 < towerC0 αTop ρ C_M * ((j : ℝ) + 2) ^ 2 := by positivity
    have hscale1 : (towerGap αTop j / 64) * towerL αTop ρ C_M j =
        (10000 / 64 : ℝ) * ((towerGap αTop j / 10000) * towerL αTop ρ C_M j) := by ring
    have hscale2 : (towerGap αTop j / 32) * towerL αTop ρ C_M j =
        (10000 / 32 : ℝ) * ((towerGap αTop j / 10000) * towerL αTop ρ C_M j) := by ring
    linarith
  have hexp := Real.exp_lt_exp.mpr hlog_lt
  rw [Real.exp_log (mul_pos hB_pos hL_pos)] at hexp
  exact hexp

private lemma towerB_le_rpow {αTop ρ C_M : ℝ} (hα0 : 0 < αTop) (hα1 : αTop < 1 / 20)
    (hρ0 : 0 < ρ) (hCM : 0 < C_M) {j : ℕ} (hj : 1 ≤ j) :
    towerB αTop ρ j ≤ (towerL αTop ρ C_M j) ^ ((1 : ℝ) / 20) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hinv := towerL_inv hα0 hα1 hρ0 hCM i
  have hlogB := log_towerB_le hα0 hα1 hρ0 hCM (i + 1)
  have hB_pos : 0 < towerB αTop ρ (i + 1) := by
    unfold towerB
    have := towerGap_pos hα0 (i + 1)
    positivity
  have hlog_le :
      Real.log (towerB αTop ρ (i + 1)) ≤
        (1 / 20 : ℝ) * ((towerGap αTop i / 32) * towerL αTop ρ C_M i) := by
    have hi_nn : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have hquad : (((i + 1 : ℕ) : ℝ) + 2) ^ 2 ≤ (9 / 4 : ℝ) * ((i : ℝ) + 2) ^ 2 := by
      push_cast; nlinarith only [hi_nn]
    have hC_pos : 0 < towerC0 αTop ρ C_M := by
      linarith [(towerC0_bounds hα0 hα1 hρ0 hCM).1]
    have h1 : 3 * towerC0 αTop ρ C_M * (((i + 1 : ℕ) : ℝ) + 2) ^ 2 ≤
        7 * towerC0 αTop ρ C_M * ((i : ℝ) + 2) ^ 2 := by
      nlinarith only [hC_pos, hquad]
    have hscale : (1 / 20 : ℝ) * ((towerGap αTop i / 32) * towerL αTop ρ C_M i) =
        (10000 / 640 : ℝ) * ((towerGap αTop i / 10000) * towerL αTop ρ C_M i) := by ring
    have hnn : 0 ≤ towerC0 αTop ρ C_M * ((i : ℝ) + 2) ^ 2 := by positivity
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_log hB_pos] at hexp
  calc
    towerB αTop ρ (i + 1)
      ≤ Real.exp ((1 / 20 : ℝ) * ((towerGap αTop i / 32) * towerL αTop ρ C_M i)) := hexp
    _ = (Real.exp ((towerGap αTop i / 32) * towerL αTop ρ C_M i)) ^ ((1 : ℝ) / 20) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
        ring_nf
    _ = (towerL αTop ρ C_M (i + 1)) ^ ((1 : ℝ) / 20) := rfl

private lemma log_towerL_ge_quad {αTop ρ C_M : ℝ} (hα0 : 0 < αTop) (hα1 : αTop < 1 / 20)
    (hρ0 : 0 < ρ) (hCM : 0 < C_M) {j : ℕ} (hj : 1 ≤ j) :
    300 * towerC0 αTop ρ C_M * ((j : ℝ) + 1) ^ 2 ≤ Real.log (towerL αTop ρ C_M j) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hinv := towerL_inv hα0 hα1 hρ0 hCM i
  change 300 * towerC0 αTop ρ C_M * (((i + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
    Real.log (Real.exp ((towerGap αTop i / 32) * towerL αTop ρ C_M i))
  rw [Real.log_exp]
  push_cast
  have hscale : (towerGap αTop i / 32) * towerL αTop ρ C_M i =
      (10000 / 32 : ℝ) * ((towerGap αTop i / 10000) * towerL αTop ρ C_M i) := by ring
  have hnn : 0 ≤ towerC0 αTop ρ C_M * ((i : ℝ) + 2) ^ 2 := by
    have : 0 ≤ towerC0 αTop ρ C_M := by linarith [(towerC0_bounds hα0 hα1 hρ0 hCM).1]
    positivity
  have hsq : ((i : ℝ) + 1 + 1) ^ 2 = ((i : ℝ) + 2) ^ 2 := by ring
  rw [hsq]
  linarith

/-! #### Finite Truncated Log-Ladder (Unifying Case 1 and Case 2) -/

open scoped Classical in
private lemma exists_truncated_log_ladder {ε αTop ρ C_M : ℝ}
    (hα0 : 0 < αTop) (hα1 : αTop < 1 / 20) (hρ0 : 0 < ρ) (hCM : 0 < C_M)
    {X : ℕ} (hX_log : 2 ≤ Real.log (X : ℝ))
    (hT_gt1 : towerL αTop ρ C_M 1 < (Real.log (X : ℝ)) ^ ((19 : ℝ) / 20)) :
    ∃ (J : ℕ) (hJ : 2 ≤ J) (L_fin U_fin : Fin J → ℝ),
      (∀ j : Fin J, j.val + 1 < J →
        L_fin j = towerL αTop ρ C_M j.val ∧ U_fin j = towerU αTop ρ C_M j.val) ∧
      (Real.log (X : ℝ)) ^ ((19 : ℝ) / 21) ≤ L_fin ⟨J - 1, by omega⟩ ∧
      L_fin ⟨J - 1, by omega⟩ ≤ (Real.log (X : ℝ)) ^ ((19 : ℝ) / 20) ∧
      U_fin ⟨J - 1, by omega⟩ = min (ε / 8) (αTop / 4) * Real.log (X : ℝ) ∧
      (∀ (j : Fin J) (_hj : 0 < j.val),
        let j' : Fin J := ⟨j.val - 1, by omega⟩
        towerB αTop ρ j'.val * L_fin j' ≤ L_fin j ∧
        L_fin j ≤ Real.exp ((towerGap αTop j'.val / 32) * L_fin j')) ∧
      100 * towerC0 αTop ρ C_M * (J : ℝ) ^ 2 ≤ Real.log (Real.log (X : ℝ)) := by
  let T : ℝ := (Real.log (X : ℝ)) ^ ((19 : ℝ) / 20)
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hex : ∃ m : ℕ, T ≤ towerL αTop ρ C_M (m + 1) := by
    obtain ⟨m, hm⟩ := exists_nat_gt T
    refine ⟨m, ?_⟩
    have hpow := (towerL_ge_two_pow hα0 hα1 hρ0 hCM (m + 1)).1
    have hnat : (m : ℝ) ≤ (2 : ℝ) ^ (m + 3) := by
      have : m ≤ 2 ^ (m + 3) := (Nat.lt_two_pow_self (n := m)).le.trans
        (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact_mod_cast this
    linarith
  let m : ℕ := Nat.find hex
  have hm_spec : T ≤ towerL αTop ρ C_M (m + 1) := Nat.find_spec hex
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have h0 : m = 0 := by omega
    rw [h0] at hm_spec
    linarith
  have hm_lt : towerL αTop ρ C_M m < T := by
    have hmin := Nat.find_min hex (show m - 1 < m by omega)
    push Not at hmin
    have : m - 1 + 1 = m := by omega
    rwa [this] at hmin
  have hlog_Lm_lt : Real.log (towerL αTop ρ C_M m) ≤ Real.log (Real.log (X : ℝ)) := by
    have hT_le_logX : T ≤ Real.log (X : ℝ) := by
      dsimp [T]
      calc
        (Real.log (X : ℝ)) ^ ((19 : ℝ) / 20) ≤ (Real.log (X : ℝ)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = Real.log (X : ℝ) := Real.rpow_one _
    have hLm_pos : 0 < towerL αTop ρ C_M m := by
      have := (towerL_ge_two_pow hα0 hα1 hρ0 hCM m).1
      have : (0 : ℝ) < (2 : ℝ) ^ (m + 2) := by positivity
      linarith
    exact Real.log_le_log hLm_pos (hm_lt.le.trans hT_le_logX)
  have hquad_m := log_towerL_ge_quad hα0 hα1 hρ0 hCM hm_pos
  have hC_pos : 0 < towerC0 αTop ρ C_M := by linarith [(towerC0_bounds hα0 hα1 hρ0 hCM).1]
  by_cases hcase : towerB αTop ρ m * towerL αTop ρ C_M m ≤ T
  · -- Case 1: J = m + 2, add final scale at L = T
    let J : ℕ := m + 2
    let L_fin : Fin J → ℝ := fun j ↦ if j.val ≤ m then towerL αTop ρ C_M j.val else T
    let U_fin : Fin J → ℝ := fun j ↦
      if j.val ≤ m then towerU αTop ρ C_M j.val else min (ε / 8) (αTop / 4) * Real.log (X : ℝ)
    refine ⟨J, by omega, L_fin, U_fin, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      have hjm : j.val ≤ m := by omega
      simp [L_fin, U_fin, hjm]
    · have hnot : ¬ (J - 1 ≤ m) := by omega
      simp only [L_fin, hnot, ↓reduceIte, T]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    · have hnot : ¬ (J - 1 ≤ m) := by omega
      simp only [L_fin, hnot, ↓reduceIte, T, le_refl]
    · have hnot : ¬ (J - 1 ≤ m) := by omega
      simp only [U_fin, hnot, ↓reduceIte]
    · intro j hj
      dsimp only
      have hj'm : j.val - 1 ≤ m := by omega
      by_cases hjm : j.val ≤ m
      · simp only [L_fin, hj'm, hjm, ↓reduceIte]
        have hsucc : j.val = (j.val - 1) + 1 := by omega
        rw [hsucc]
        exact ⟨(towerB_mul_L_lt_next hα0 hα1 hρ0 hCM (j.val - 1)).le, le_refl _⟩
      · have hjeq : j.val - 1 = m := by omega
        simp only [L_fin, hj'm, hjm, ↓reduceIte]
        rw [hjeq]
        exact ⟨hcase, hm_spec⟩
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      have hsq : ((J : ℝ)) ^ 2 ≤ 3 * ((m : ℝ) + 1) ^ 2 := by
        have hJc : (J : ℝ) = (m : ℝ) + 2 := by exact_mod_cast (rfl : J = m + 2)
        rw [hJc]
        nlinarith only [hm1]
      nlinarith only [hC_pos, hquad_m, hlog_Lm_lt, hsq]
  · -- Case 2: J = m + 1, keep P_m and stretch U_m to (ε / 8) log X
    push Not at hcase
    let J : ℕ := m + 1
    let L_fin : Fin J → ℝ := fun j ↦ towerL αTop ρ C_M j.val
    let U_fin : Fin J → ℝ := fun j ↦
      if j.val < m then towerU αTop ρ C_M j.val else min (ε / 8) (αTop / 4) * Real.log (X : ℝ)
    refine ⟨J, by omega, L_fin, U_fin, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      have hjm : j.val < m := by omega
      simp [L_fin, U_fin, hjm]
    · have hjeq : J - 1 = m := by omega
      simp only [L_fin, hjeq]
      have hB_le := towerB_le_rpow hα0 hα1 hρ0 hCM hm_pos
      have hLm_pos : 0 < towerL αTop ρ C_M m := by
        have := (towerL_ge_two_pow hα0 hα1 hρ0 hCM m).1
        have : (0 : ℝ) < (2 : ℝ) ^ (m + 2) := by positivity
        linarith
      have hprod_le : T ≤ (towerL αTop ρ C_M m) ^ ((21 : ℝ) / 20) := by
        calc
          T ≤ towerB αTop ρ m * towerL αTop ρ C_M m := hcase.le
          _ ≤ (towerL αTop ρ C_M m) ^ ((1 : ℝ) / 20) * towerL αTop ρ C_M m :=
              mul_le_mul_of_nonneg_right hB_le hLm_pos.le
          _ = (towerL αTop ρ C_M m) ^ ((21 : ℝ) / 20) := by
              rw [← Real.rpow_add_one hLm_pos.ne']
              congr 1; norm_num
      have hrpow := Real.rpow_le_rpow (by positivity) hprod_le (show (0 : ℝ) ≤ 20 / 21 by norm_num)
      rw [← Real.rpow_mul hLm_pos.le, show ((21 : ℝ) / 20) * (20 / 21) = 1 by norm_num,
        Real.rpow_one] at hrpow
      dsimp [T] at hrpow
      rw [← Real.rpow_mul hlogX_pos.le, show ((19 : ℝ) / 20) * (20 / 21) = 19 / 21 by norm_num]
        at hrpow
      exact hrpow
    · have hjeq : J - 1 = m := by omega
      simp only [L_fin, hjeq]
      exact hm_lt.le
    · have hnot : ¬ (J - 1 < m) := by omega
      simp only [U_fin, hnot, ↓reduceIte]
    · intro j hj
      dsimp only [L_fin]
      have hsucc : j.val = (j.val - 1) + 1 := by omega
      rw [hsucc]
      exact ⟨(towerB_mul_L_lt_next hα0 hα1 hρ0 hCM (j.val - 1)).le, le_refl _⟩
    · have hJc : (J : ℝ) = (m : ℝ) + 1 := by exact_mod_cast (rfl : J = m + 1)
      rw [hJc]
      nlinarith only [hC_pos, hquad_m, hlog_Lm_lt]

/-! #### Main Scale Ladder Existence Theorem -/

private structure LogLadderCtx (X : ℕ) (ε αTop ρ C_M : ℝ) where
  hε0 : 0 < ε
  hε1 : ε < 1 / 4
  hα0 : 0 < αTop
  hα1 : αTop < 1 / 20
  hρ0 : 0 < ρ
  hρ1 : ρ < 1 / 4
  hC_M : 0 < C_M
  hlogX16 : 16 ≤ Real.log (X : ℝ)
  hlogX_top : 4 / min (ε / 8) (αTop / 4) ≤ Real.log (X : ℝ)
  hpow210 : 2 ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 210)
  hpow20 : 2 / min (ε / 8) (αTop / 4) ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 20)
  hpow79 : 16 / αTop ≤ (Real.log (X : ℝ)) ^ ((79 : ℝ) / 100)
  hloglog_big : 40 * (|Real.log (min (ε / 8) (αTop / 4) / 2)| + 10) ≤ Real.log (Real.log (X : ℝ))
  hXa_big : 16 / αTop + 2 ≤ (X : ℝ) ^ (αTop / 8)
  hlogX_pos : 0 < Real.log (X : ℝ)
  hX_gt1 : (1 : ℝ) < (X : ℝ)
  hX_pos : (0 : ℝ) < (X : ℝ)
  J : ℕ
  hJ2 : 2 ≤ J
  L_fin : Fin J → ℝ
  U_fin : Fin J → ℝ
  hLU_eq : ∀ (j : Fin J), j.val + 1 < J →
    L_fin j = towerL αTop ρ C_M j.val ∧ U_fin j = towerU αTop ρ C_M j.val
  hL_last_lo : (Real.log (X : ℝ)) ^ ((19 : ℝ) / 21) ≤ L_fin ⟨J - 1, by omega⟩
  hL_last_hi : L_fin ⟨J - 1, by omega⟩ ≤ (Real.log (X : ℝ)) ^ ((19 : ℝ) / 20)
  hU_last : U_fin ⟨J - 1, by omega⟩ = min (ε / 8) (αTop / 4) * Real.log (X : ℝ)
  hstep : ∀ (j : Fin J) (hj : 0 < j.val),
    towerB αTop ρ (j.val - 1) * L_fin ⟨j.val - 1, by omega⟩ ≤ L_fin j ∧
    L_fin j ≤ Real.exp ((towerGap αTop (j.val - 1) / 32) * L_fin ⟨j.val - 1, by omega⟩)
  hJ_loglog : 100 * towerC0 αTop ρ C_M * (J : ℝ) ^ 2 ≤ Real.log (Real.log (X : ℝ))

private noncomputable def LogLadderCtx.P_fn {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) : ℕ :=
  ⌊Real.exp (d.L_fin j)⌋₊

private noncomputable def LogLadderCtx.Q_fn {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) : ℕ :=
  ⌊Real.exp (d.U_fin j)⌋₊

private noncomputable def LogLadderCtx.α_fn {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) : ℝ :=
  towerAlpha αTop j.val

private noncomputable def LogLadderCtx.gap_fn {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) : ℝ :=
  if 0 < j.val then towerGap αTop (j.val - 1) else αTop / 2

private noncomputable def LogLadderCtx.H_fn {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) : ℕ :=
  max 1 ⌊(d.P_fn j : ℝ) ^ (d.gap_fn j / 4)⌋₊

private lemma LogLadderCtx.gap_pos_le {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) :
    0 < d.gap_fn j ∧ d.gap_fn j ≤ αTop := by
  dsimp [LogLadderCtx.gap_fn]
  split_ifs
  · refine ⟨towerGap_pos d.hα0 _, ?_⟩
    unfold towerGap
    exact div_le_self d.hα0.le (one_le_pow₀ (by norm_num))
  · exact ⟨by linarith [d.hα0], by linarith [d.hα0]⟩

private lemma LogLadderCtx.L_ge_base {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) :
    10000 * towerC0 αTop ρ C_M ≤ d.L_fin j := by
  have hC100 := (towerC0_bounds d.hα0 d.hα1 d.hρ0 d.hC_M).1
  by_cases hj : j.val + 1 < d.J
  · rw [(d.hLU_eq j hj).1]
    exact (towerL_ge_two_pow d.hα0 d.hα1 d.hρ0 d.hC_M j.val).2
  · have hj_gt : 0 < j.val := by have := d.hJ2; have := j.isLt; omega
    let j' : Fin d.J := ⟨j.val - 1, by omega⟩
    have hj'_lt : j'.val + 1 < d.J := by dsimp [j']; have := j.isLt; omega
    have hL' : 10000 * towerC0 αTop ρ C_M ≤ d.L_fin j' := by
      rw [(d.hLU_eq j' hj'_lt).1]
      exact (towerL_ge_two_pow d.hα0 d.hα1 d.hρ0 d.hC_M j'.val).2
    have hB_ge1 : (1 : ℝ) ≤ towerB αTop ρ j'.val := by
      unfold towerB towerGap towerM
      have h1 : (1 : ℝ) ≤ 16 / (αTop / (2 : ℝ) ^ (j'.val + 2)) := by
        have hα0 := d.hα0
        rw [one_le_div (by positivity)]
        have : αTop / (2 : ℝ) ^ (j'.val + 2) ≤ αTop :=
          div_le_self hα0.le (one_le_pow₀ (by norm_num))
        linarith [d.hα1]
      have hρ0 := d.hρ0
      have h2 : (1 : ℝ) ≤ Real.exp (2 / ρ * (((j'.val : ℝ) + 1) * ((j'.val : ℝ) + 2)) + 2) :=
        Real.one_le_exp (by positivity)
      nlinarith only [h1, h2]
    have hst := (d.hstep j hj_gt).1
    have hL'_nn : 0 ≤ d.L_fin j' := by linarith
    nlinarith only [hL', hB_ge1, hst, hL'_nn]

private lemma LogLadderCtx.L_ge100 {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) :
    100 ≤ d.L_fin j := by
  have hC100 := (towerC0_bounds d.hα0 d.hα1 d.hρ0 d.hC_M).1
  linarith [d.L_ge_base j]

private lemma LogLadderCtx.U_ge_L_add2 {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) :
    d.L_fin j + 2 ≤ d.U_fin j := by
  by_cases hj : j.val + 1 < d.J
  · rw [(d.hLU_eq j hj).1, (d.hLU_eq j hj).2]
    unfold towerU towerM
    have hρ0 := d.hρ0
    have hexp : (2 : ℝ) ≤ Real.exp (2 / ρ * (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)) + 2) := by
      have h1 : (0 : ℝ) ≤ 2 / ρ * (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)) := by positivity
      linarith [Real.add_one_le_exp (2 / ρ * (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)) + 2)]
    have hL := d.L_ge100 j
    rw [(d.hLU_eq j hj).1] at hL
    nlinarith only [hexp, hL]
  · have hjeq : j = ⟨d.J - 1, by have := d.hJ2; omega⟩ :=
      Fin.ext (by dsimp only; have := j.isLt; omega)
    rw [hjeq, d.hU_last]
    have hlogX_pos := d.hlogX_pos
    let cTop : ℝ := min (ε / 8) (αTop / 4)
    have hcTop_pos : 0 < cTop := lt_min (by linarith [d.hε0]) (by linarith [d.hα0])
    have h1 : (Real.log (X : ℝ)) ^ ((19 : ℝ) / 20) ≤ (cTop / 2) * Real.log (X : ℝ) := by
      have hsplit : Real.log (X : ℝ) =
          (Real.log (X : ℝ)) ^ ((1 : ℝ) / 20) * (Real.log (X : ℝ)) ^ ((19 : ℝ) / 20) := by
        rw [← Real.rpow_add hlogX_pos]; norm_num
      have h2 := mul_le_mul_of_nonneg_right d.hpow20
        (show (0 : ℝ) ≤ (Real.log (X : ℝ)) ^ ((19 : ℝ) / 20) by positivity)
      rw [← hsplit] at h2
      have h4 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ cTop / 2 by positivity)
      have h5 : (cTop / 2) * ((2 / cTop) * (Real.log (X : ℝ)) ^ ((19 : ℝ) / 20)) =
          (Real.log (X : ℝ)) ^ ((19 : ℝ) / 20) := by field_simp
      linarith
    have h2 : (2 : ℝ) ≤ (cTop / 2) * Real.log (X : ℝ) := by
      have := (div_le_iff₀ hcTop_pos).mp d.hlogX_top
      linarith
    linarith [d.hL_last_hi]

private lemma LogLadderCtx.P_bds {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) :
    4 ≤ d.P_fn j ∧ d.L_fin j - 1 ≤ Real.log (d.P_fn j : ℝ) ∧ Real.log (d.P_fn j : ℝ) ≤ d.L_fin j :=
  floor_exp_bounds (by linarith [d.L_ge100 j])

private lemma LogLadderCtx.Q_bds {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) :
    4 ≤ d.Q_fn j ∧ d.U_fin j - 1 ≤ Real.log (d.Q_fn j : ℝ) ∧ Real.log (d.Q_fn j : ℝ) ≤ d.U_fin j :=
  floor_exp_bounds (by linarith [d.L_ge100 j, d.U_ge_L_add2 j])

private lemma LogLadderCtx.PQ_lt {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) :
    d.P_fn j < d.Q_fn j := by
  have hlt : Real.log (d.P_fn j : ℝ) < Real.log (d.Q_fn j : ℝ) := by
    linarith [(d.P_bds j).2.2, (d.Q_bds j).2.1, d.U_ge_L_add2 j]
  have hPpos : (0 : ℝ) < (d.P_fn j : ℝ) := by
    exact_mod_cast (show 0 < d.P_fn j by have := (d.P_bds j).1; omega)
  have hQpos : (0 : ℝ) < (d.Q_fn j : ℝ) := by
    exact_mod_cast (show 0 < d.Q_fn j by have := (d.Q_bds j).1; omega)
  exact_mod_cast (Real.log_lt_log_iff hPpos hQpos).mp hlt

private lemma LogLadderCtx.step_U_le_L {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) (hj : 0 < j.val) :
    (16 / d.gap_fn j) * d.U_fin ⟨j.val - 1, by omega⟩ ≤ d.L_fin j := by
  let j' : Fin d.J := ⟨j.val - 1, by omega⟩
  have hj'_lt : j'.val + 1 < d.J := by dsimp [j']; have := j.isLt; omega
  have hgap_eq : d.gap_fn j = towerGap αTop j'.val := by simp [LogLadderCtx.gap_fn, hj, j']
  rw [hgap_eq, (d.hLU_eq j' hj'_lt).2]
  unfold towerU
  have h1 := (d.hstep j hj).1
  rw [(d.hLU_eq j' hj'_lt).1] at h1
  unfold towerB at h1
  have heq : 16 / towerGap αTop j'.val * (Real.exp (towerM ρ j'.val) * towerL αTop ρ C_M j'.val) =
      16 / towerGap αTop j'.val * Real.exp (towerM ρ j'.val) * towerL αTop ρ C_M j'.val := by ring
  linarith

private lemma LogLadderCtx.step_QP_lt {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) (hj : 0 < j.val) :
    d.Q_fn ⟨j.val - 1, by omega⟩ < d.P_fn j := by
  let j' : Fin d.J := ⟨j.val - 1, by omega⟩
  have h1 := d.step_U_le_L j hj
  have h16 : (16 : ℝ) ≤ 16 / d.gap_fn j := by
    rw [le_div_iff₀ (d.gap_pos_le j).1]
    linarith [(d.gap_pos_le j).2, d.hα1]
  have hU' : 100 ≤ d.U_fin j' := by linarith [d.L_ge100 j', d.U_ge_L_add2 j']
  have hU_lt : d.U_fin j' + 2 ≤ d.L_fin j := by nlinarith only [h1, h16, hU']
  have hlog_lt : Real.log (d.Q_fn j' : ℝ) < Real.log (d.P_fn j : ℝ) := by
    linarith [(d.Q_bds j').2.2, (d.P_bds j).2.1]
  have hQpos : (0 : ℝ) < (d.Q_fn j' : ℝ) := by
    exact_mod_cast (show 0 < d.Q_fn j' by have := (d.Q_bds j').1; omega)
  have hPpos : (0 : ℝ) < (d.P_fn j : ℝ) := by
    exact_mod_cast (show 0 < d.P_fn j by have := (d.P_bds j).1; omega)
  exact_mod_cast (Real.log_lt_log_iff hQpos hPpos).mp hlog_lt

private lemma LogLadderCtx.disj {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (i j : Fin d.J) (hij : i < j) :
    d.Q_fn i < d.P_fn j := by
  have hmono : ∀ (a b : Fin d.J), a.val < b.val → d.Q_fn a < d.P_fn b := by
    intro a b
    induction hb : b.val generalizing b with
    | zero => intro h; omega
    | succ k ih =>
      intro hab
      let b' : Fin d.J := ⟨k, by have := b.isLt; omega⟩
      have hstep1 : d.Q_fn b' < d.P_fn b := by
        have hb_pos : 0 < b.val := by omega
        have h := d.step_QP_lt b hb_pos
        have heq : (⟨b.val - 1, by omega⟩ : Fin d.J) = b' := Fin.ext (by dsimp [b']; omega)
        rwa [heq] at h
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
      · have heq : a = b' := Fin.ext rfl
        rwa [heq]
      · exact (ih b' rfl hlt).trans ((d.PQ_lt b').trans hstep1)
  exact hmono i j hij

private lemma LogLadderCtx.Q_top {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) :
    (d.Q_fn j : ℝ) ≤ (X : ℝ) ^ (ε / 8) := by
  let jL : Fin d.J := ⟨d.J - 1, by have := d.hJ2; omega⟩
  have hlast : (d.Q_fn jL : ℝ) ≤ (X : ℝ) ^ (ε / 8) := by
    have h1 : (d.Q_fn jL : ℝ) ≤ Real.exp (d.U_fin jL) := Nat.floor_le (Real.exp_pos _).le
    rw [d.hU_last] at h1
    have h2 : Real.exp (min (ε / 8) (αTop / 4) * Real.log (X : ℝ)) =
        (X : ℝ) ^ (min (ε / 8) (αTop / 4)) := by
      rw [Real.rpow_def_of_pos d.hX_pos]; ring_nf
    have h3 : (X : ℝ) ^ (min (ε / 8) (αTop / 4)) ≤ (X : ℝ) ^ (ε / 8) :=
      Real.rpow_le_rpow_of_exponent_le d.hX_gt1.le (min_le_left _ _)
    linarith
  by_cases hjeq : j = jL
  · rwa [hjeq]
  · have hjlt : j < jL := Fin.lt_def.mpr (by
      have hne : j.val ≠ d.J - 1 := fun h ↦ hjeq (Fin.ext h)
      dsimp [jL]; have := j.isLt; omega)
    have hle : d.Q_fn j ≤ d.Q_fn jL := ((d.disj j jL hjlt).trans (d.PQ_lt jL)).le
    exact (Nat.cast_le.mpr hle).trans hlast

private noncomputable def LogLadderCtx.toScaleLadder {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) : ScaleLadder X ε αTop where
  J := d.J
  hJ := by have := d.hJ2; omega
  P := d.P_fn
  Q := d.Q_fn
  α := d.α_fn
  H := d.H_fn
  hP_ge := fun j ↦ (d.P_bds j).1
  hPQ := d.PQ_lt
  hQ_top := d.Q_top
  hdisj := d.disj
  hα_pos := fun j ↦ by
    dsimp [LogLadderCtx.α_fn, towerAlpha]
    have h2 : (1 : ℝ) / (2 : ℝ) ^ (j.val + 1) ≤ 1 / 2 := by
      have : (2 : ℝ) ≤ (2 : ℝ) ^ (j.val + 1) := by
        calc
          (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ (j.val + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      exact one_div_le_one_div_of_le (by norm_num) this
    nlinarith only [d.hα0, h2]
  hα_le := fun j ↦ by
    dsimp [LogLadderCtx.α_fn, towerAlpha]
    have : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (j.val + 1) := by positivity
    nlinarith only [d.hα0, this]
  hα_mono := fun i j hij ↦ by
    dsimp [LogLadderCtx.α_fn, towerAlpha]
    have hlt : (2 : ℝ) ^ (i.val + 1) < (2 : ℝ) ^ (j.val + 1) :=
      pow_lt_pow_right₀ (by norm_num) (Nat.add_lt_add_right hij 1)
    have hdiv : 1 / (2 : ℝ) ^ (j.val + 1) < 1 / (2 : ℝ) ^ (i.val + 1) :=
      one_div_lt_one_div_of_lt (by positivity) hlt
    nlinarith only [d.hα0, hdiv]
  hH_pos := fun j ↦ le_max_left _ _

private lemma LogLadderCtx.gap_L_ge {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) :
    10000 * towerC0 αTop ρ C_M * ((j.val : ℝ) + 1) ^ 2 ≤ d.gap_fn j * d.L_fin j := by
  have hC100 := (towerC0_bounds d.hα0 d.hα1 d.hρ0 d.hC_M).1
  by_cases hj0 : j.val = 0
  · have hj_lt : j.val + 1 < d.J := by have := d.hJ2; omega
    have hgap0 : d.gap_fn j = 2 * towerGap αTop 0 := by
      dsimp [LogLadderCtx.gap_fn, towerGap]; rw [ite_eq_right (by omega)]; ring
    have hL0 : d.L_fin j = towerL αTop ρ C_M 0 := by
      rw [(d.hLU_eq j hj_lt).1, hj0]
    have hinv := towerL_inv d.hα0 d.hα1 d.hρ0 d.hC_M 0
    rw [hgap0, hL0, hj0]
    simp only [Nat.cast_zero] at hinv ⊢
    linarith
  · have hj_pos : 0 < j.val := by omega
    let j' : Fin d.J := ⟨j.val - 1, by omega⟩
    have hj'_lt : j'.val + 1 < d.J := by dsimp [j']; have := j.isLt; omega
    have hgap_eq : d.gap_fn j = towerGap αTop j'.val := by simp [LogLadderCtx.gap_fn, hj_pos, j']
    have hinv := towerL_inv d.hα0 d.hα1 d.hρ0 d.hC_M j'.val
    have hL_ge : towerL αTop ρ C_M j'.val ≤ d.L_fin j := by
      have h1 := (d.hstep j hj_pos).1
      rw [(d.hLU_eq j' hj'_lt).1] at h1
      have hB_ge1 : (1 : ℝ) ≤ towerB αTop ρ j'.val := by
        unfold towerB towerGap towerM
        have hb1 : (1 : ℝ) ≤ 16 / (αTop / (2 : ℝ) ^ (j'.val + 2)) := by
          have hα0 := d.hα0
          rw [one_le_div (by positivity)]
          have : αTop / (2 : ℝ) ^ (j'.val + 2) ≤ αTop :=
            div_le_self hα0.le (one_le_pow₀ (by norm_num))
          linarith [d.hα1]
        have hρ0 := d.hρ0
        have hb2 : (1 : ℝ) ≤ Real.exp (2 / ρ * (((j'.val : ℝ) + 1) * ((j'.val : ℝ) + 2)) + 2) :=
          Real.one_le_exp (by positivity)
        nlinarith only [hb1, hb2]
      have hL'_nn : 0 ≤ towerL αTop ρ C_M j'.val := by
        linarith [(towerL_ge_two_pow d.hα0 d.hα1 d.hρ0 d.hC_M j'.val).2]
      nlinarith only [h1, hB_ge1, hL'_nn]
    have hj'c : (j'.val : ℝ) + 2 = (j.val : ℝ) + 1 := by
      have : j'.val + 1 = j.val := by dsimp [j']; omega
      have : ((j'.val + 1 : ℕ) : ℝ) = (j.val : ℝ) := by exact_mod_cast this
      push_cast at this; linarith
    rw [hgap_eq]
    have hmul := mul_le_mul_of_nonneg_left hL_ge (towerGap_pos d.hα0 j'.val).le
    rw [← hj'c]
    linarith

private lemma LogLadderCtx.H_bounds {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) :
    (1 / 2 : ℝ) * (d.P_fn j : ℝ) ^ (d.gap_fn j / 4) ≤ (d.H_fn j : ℝ) ∧
    (d.H_fn j : ℝ) ≤ (d.P_fn j : ℝ) ^ (d.gap_fn j / 4) ∧
    (4 / ρ) * (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)) ≤ (d.H_fn j : ℝ) ∧
    (d.H_fn j : ℝ) ≤ (d.P_fn j : ℝ) := by
  obtain ⟨hC100, _, hCrho, _, _⟩ := towerC0_bounds d.hα0 d.hα1 d.hρ0 d.hC_M
  have hρ0 := d.hρ0
  have hPpos : (0 : ℝ) < (d.P_fn j : ℝ) := by
    exact_mod_cast (show 0 < d.P_fn j by have := (d.P_bds j).1; omega)
  have hPge1 : (1 : ℝ) ≤ (d.P_fn j : ℝ) := by
    exact_mod_cast (show 1 ≤ d.P_fn j by have := (d.P_bds j).1; omega)
  have hlogP_ge : (1 / 2 : ℝ) * d.L_fin j ≤ Real.log (d.P_fn j : ℝ) := by
    linarith [(d.P_bds j).2.1, d.L_ge100 j]
  have hexp_arg :
      1000 * towerC0 αTop ρ C_M * ((j.val : ℝ) + 1) ^ 2 ≤
        (d.gap_fn j / 4) * Real.log (d.P_fn j : ℝ) := by
    have h1 := d.gap_L_ge j
    have hg_nn : 0 ≤ d.gap_fn j := (d.gap_pos_le j).1.le
    have hC_nn : 0 ≤ towerC0 αTop ρ C_M * ((j.val : ℝ) + 1) ^ 2 := by positivity
    nlinarith only [h1, hlogP_ge, hg_nn, hC_nn]
  have hPrpow_ge :
      Real.exp (1000 * towerC0 αTop ρ C_M * ((j.val : ℝ) + 1) ^ 2) ≤
        (d.P_fn j : ℝ) ^ (d.gap_fn j / 4) := by
    rw [Real.rpow_def_of_pos hPpos]
    exact Real.exp_le_exp.mpr (by linarith)
  have hj_nn : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg j.val
  have hPrpow_big :
      (8 / ρ) * (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)) + 2 ≤
        (d.P_fn j : ℝ) ^ (d.gap_fn j / 4) := by
    have hlin := Real.add_one_le_exp (1000 * towerC0 αTop ρ C_M * ((j.val : ℝ) + 1) ^ 2)
    have hsq : ((j.val : ℝ) + 1) * ((j.val : ℝ) + 2) ≤ 2 * ((j.val : ℝ) + 1) ^ 2 := by
      nlinarith only [hj_nn]
    have h16rho : 16 / ρ ≤ 100 * towerC0 αTop ρ C_M := by
      have hrew : 16 / ρ = (16 / 10 : ℝ) * (10 / ρ) := by ring
      have hpos : 0 < 10 / ρ := by positivity
      linarith
    have h1 : (8 / ρ) * (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)) ≤
        100 * towerC0 αTop ρ C_M * ((j.val : ℝ) + 1) ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 8 / ρ by positivity)
      have h3 := mul_le_mul_of_nonneg_right h16rho (sq_nonneg ((j.val : ℝ) + 1))
      have hrew : (8 / ρ) * (2 * ((j.val : ℝ) + 1) ^ 2) = (16 / ρ) * ((j.val : ℝ) + 1) ^ 2 := by
        ring
      linarith
    have hC_ge : (100 : ℝ) ≤ towerC0 αTop ρ C_M * ((j.val : ℝ) + 1) ^ 2 := by
      nlinarith only [hC100, hj_nn]
    linarith
  have hPrpow_ge2 : (2 : ℝ) ≤ (d.P_fn j : ℝ) ^ (d.gap_fn j / 4) := by
    have : (0 : ℝ) ≤ (8 / ρ) * (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)) := by positivity
    linarith
  have hfl_ge1 : 1 ≤ ⌊(d.P_fn j : ℝ) ^ (d.gap_fn j / 4)⌋₊ := Nat.le_floor (by linarith)
  have hH_eq : d.H_fn j = ⌊(d.P_fn j : ℝ) ^ (d.gap_fn j / 4)⌋₊ := max_eq_right hfl_ge1
  have hH_le : (d.H_fn j : ℝ) ≤ (d.P_fn j : ℝ) ^ (d.gap_fn j / 4) := by
    rw [hH_eq]; exact Nat.floor_le (by positivity)
  have hH_lo : (1 / 2 : ℝ) * (d.P_fn j : ℝ) ^ (d.gap_fn j / 4) ≤ (d.H_fn j : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((d.P_fn j : ℝ) ^ (d.gap_fn j / 4))
    rw [hH_eq]; linarith
  have hH_le_P : (d.H_fn j : ℝ) ≤ (d.P_fn j : ℝ) := by
    calc
      (d.H_fn j : ℝ) ≤ (d.P_fn j : ℝ) ^ (d.gap_fn j / 4) := hH_le
      _ ≤ (d.P_fn j : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hPge1 (by linarith [(d.gap_pos_le j).2, d.hα1])
      _ = (d.P_fn j : ℝ) := Real.rpow_one _
  have hH_big : (4 / ρ) * (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)) ≤ (d.H_fn j : ℝ) := by
    have hrew : (4 / ρ) * (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)) =
        (1 / 2 : ℝ) * ((8 / ρ) * (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2))) := by ring
    linarith
  exact ⟨hH_lo, hH_le, hH_big, hH_le_P⟩

private lemma LogLadderCtx.primeSum_ge {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M)
    (hMert : ∀ x y : ℝ, 2 ≤ x → x ≤ y →
      |(∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        Real.log (Real.log y / Real.log x)| ≤ C_M / Real.log x)
    (j : Fin d.J) :
    (2 / ρ) * (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)) ≤ d.toScaleLadder.primeSum j := by
  obtain ⟨_, _, hCrho, hCCM, _⟩ := towerC0_bounds d.hα0 d.hα1 d.hρ0 d.hC_M
  have hρ0 := d.hρ0
  have hlogX_pos := d.hlogX_pos
  have hP2 : (2 : ℝ) ≤ (d.P_fn j : ℝ) := by
    exact_mod_cast (show 2 ≤ d.P_fn j by have := (d.P_bds j).1; omega)
  have hPQ_r : (d.P_fn j : ℝ) ≤ (d.Q_fn j : ℝ) := by exact_mod_cast (d.PQ_lt j).le
  have hm := hMert (d.P_fn j : ℝ) (d.Q_fn j : ℝ) hP2 hPQ_r
  rw [Nat.floor_natCast, Nat.floor_natCast, abs_le] at hm
  have hlogP_ge : (1 / 2 : ℝ) * d.L_fin j ≤ Real.log (d.P_fn j : ℝ) := by
    linarith [(d.P_bds j).2.1, d.L_ge100 j]
  have hlogP_pos : 0 < Real.log (d.P_fn j : ℝ) := by linarith [d.L_ge100 j]
  have hCM_err : C_M / Real.log (d.P_fn j : ℝ) ≤ 1 := by
    rw [div_le_one hlogP_pos]
    linarith [d.L_ge_base j, hCCM]
  have hlog_ratio :
      (2 / ρ) * (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)) + 1 ≤
        Real.log (Real.log (d.Q_fn j : ℝ) / Real.log (d.P_fn j : ℝ)) := by
    by_cases hj : j.val + 1 < d.J
    · have hU := (d.hLU_eq j hj).2
      have hL := (d.hLU_eq j hj).1
      have hdiv_ge : (1 / 2 : ℝ) * Real.exp (towerM ρ j.val) ≤
          Real.log (d.Q_fn j : ℝ) / Real.log (d.P_fn j : ℝ) := by
        rw [le_div_iff₀ hlogP_pos]
        have hlogQ := (d.Q_bds j).2.1
        have hlogP := (d.P_bds j).2.2
        rw [hU] at hlogQ
        unfold towerU at hlogQ
        rw [← hL] at hlogQ
        have hexp2 : (2 : ℝ) ≤ Real.exp (towerM ρ j.val) := by
          unfold towerM
          have h0 : (0 : ℝ) ≤ 2 / ρ * (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)) := by positivity
          linarith [Real.add_one_le_exp (2 / ρ * (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)) + 2)]
        have hL100 := d.L_ge100 j
        nlinarith only [hlogQ, hlogP, hexp2, hL100]
      have hlog1 := Real.log_le_log (by positivity) hdiv_ge
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
        Real.log_div (by norm_num) (by norm_num), Real.log_one] at hlog1
      unfold towerM at hlog1
      linarith [log_two_le_one]
    · let jL : Fin d.J := ⟨d.J - 1, by have := d.hJ2; omega⟩
      have hjeq : j = jL := Fin.ext (by dsimp [jL]; have := j.isLt; omega)
      rw [hjeq]
      let cTop : ℝ := min (ε / 8) (αTop / 4)
      have hcTop_pos : 0 < cTop := lt_min (by linarith [d.hε0]) (by linarith [d.hα0])
      have hlogQ_ge : (cTop / 2) * Real.log (X : ℝ) ≤ Real.log (d.Q_fn jL : ℝ) := by
        have hlogQ := (d.Q_bds jL).2.1
        rw [d.hU_last] at hlogQ
        have : (2 : ℝ) ≤ (cTop / 2) * Real.log (X : ℝ) := by
          have := (div_le_iff₀ hcTop_pos).mp d.hlogX_top; linarith
        linarith
      have hlogP_le : Real.log (d.P_fn jL : ℝ) ≤ (Real.log (X : ℝ)) ^ ((19 : ℝ) / 20) :=
        (d.P_bds jL).2.2.trans d.hL_last_hi
      have hdiv_ge : (cTop / 2) * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 20) ≤
          Real.log (d.Q_fn jL : ℝ) / Real.log (d.P_fn jL : ℝ) := by
        have hlogP_pos' : 0 < Real.log (d.P_fn jL : ℝ) := by rw [← hjeq]; exact hlogP_pos
        rw [le_div_iff₀ hlogP_pos']
        have hsplit : Real.log (X : ℝ) =
            (Real.log (X : ℝ)) ^ ((1 : ℝ) / 20) * (Real.log (X : ℝ)) ^ ((19 : ℝ) / 20) := by
          rw [← Real.rpow_add hlogX_pos]; norm_num
        have h1 := mul_le_mul_of_nonneg_left hlogP_le
          (show (0 : ℝ) ≤ (cTop / 2) * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 20) by positivity)
        have h2 : (cTop / 2) * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 20) *
            (Real.log (X : ℝ)) ^ ((19 : ℝ) / 20) = (cTop / 2) * Real.log (X : ℝ) := by
          rw [mul_assoc, ← hsplit]
        linarith
      have hlog1 := Real.log_le_log (by positivity) hdiv_ge
      rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hlogX_pos _).ne',
        Real.log_rpow hlogX_pos] at hlog1
      have hJ_quad :
          (2 / ρ) * (((jL.val : ℝ) + 1) * ((jL.val : ℝ) + 2)) ≤
            (1 / 40 : ℝ) * Real.log (Real.log (X : ℝ)) := by
        have hJ1 : (jL.val : ℝ) + 1 = (d.J : ℝ) := by
          have : jL.val + 1 = d.J := by dsimp [jL]; have := d.hJ2; omega
          exact_mod_cast this
        have hJ2r : (2 : ℝ) ≤ (d.J : ℝ) := by exact_mod_cast d.hJ2
        have hprod_le : (d.J : ℝ) * ((d.J : ℝ) + 1) ≤ 2 * (d.J : ℝ) ^ 2 := by nlinarith only [hJ2r]
        have hrho_le : (2 / ρ) * (2 * (d.J : ℝ) ^ 2) ≤
            (4 / 10 : ℝ) * towerC0 αTop ρ C_M * (d.J : ℝ) ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_right hCrho (sq_nonneg (d.J : ℝ))
          have hrew : (2 / ρ) * (2 * (d.J : ℝ) ^ 2) = (4 / 10 : ℝ) * ((10 / ρ) * (d.J : ℝ) ^ 2) := by
            ring
          have hrew2 : (4 / 10 : ℝ) * (towerC0 αTop ρ C_M * (d.J : ℝ) ^ 2) =
              (4 / 10 : ℝ) * towerC0 αTop ρ C_M * (d.J : ℝ) ^ 2 := by ring
          linarith
        have h2 := mul_le_mul_of_nonneg_left hprod_le (show (0 : ℝ) ≤ 2 / ρ by positivity)
        have hJ2eq : (jL.val : ℝ) + 2 = (d.J : ℝ) + 1 := by linarith
        rw [hJ1, hJ2eq]
        have hC_nn : 0 ≤ towerC0 αTop ρ C_M * (d.J : ℝ) ^ 2 := by
          have := (towerC0_bounds d.hα0 d.hα1 d.hρ0 d.hC_M).1; positivity
        have hsc : (4 / 10 : ℝ) * towerC0 αTop ρ C_M * (d.J : ℝ) ^ 2 =
            (4 / 1000 : ℝ) * (100 * towerC0 αTop ρ C_M * (d.J : ℝ) ^ 2) := by ring
        have hsc2 : 100 * towerC0 αTop ρ C_M * (d.J : ℝ) ^ 2 =
            100 * (towerC0 αTop ρ C_M * (d.J : ℝ) ^ 2) := by ring
        linarith [d.hJ_loglog]
      have hlog_eps : -|Real.log (cTop / 2)| ≤ Real.log (cTop / 2) := neg_abs_le _
      linarith [d.hloglog_big]
  change (2 / ρ) * (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)) ≤
    ∑ p ∈ (Finset.Ioc (d.P_fn j) (d.Q_fn j)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
  linarith

private lemma LogLadderCtx.bounds_L1_slice {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) :
    (d.toScaleLadder.H d.toScaleLadder.jZero : ℝ) ^ 2 *
      (Real.log (d.toScaleLadder.Q d.toScaleLadder.jZero : ℝ) + 1) ^ 2 *
      (d.toScaleLadder.P d.toScaleLadder.jZero : ℝ) ^
        (-(2 * d.toScaleLadder.α d.toScaleLadder.jZero)) ≤ ρ := by
  obtain ⟨hC100, hClog, hCrho, _, hClogrho⟩ := towerC0_bounds d.hα0 d.hα1 d.hρ0 d.hC_M
  let C0 := towerC0 αTop ρ C_M
  change 100 ≤ C0 at hC100
  let j0 : Fin d.J := ⟨0, by have := d.hJ2; omega⟩
  have hα0 := d.hα0
  have hρ0 := d.hρ0
  have hα_j0 : d.toScaleLadder.α d.toScaleLadder.jZero = αTop / 2 := by
    dsimp [LogLadderCtx.toScaleLadder, ScaleLadder.jZero, LogLadderCtx.α_fn, towerAlpha]; ring
  change (d.H_fn j0 : ℝ) ^ 2 * (Real.log (d.Q_fn j0 : ℝ) + 1) ^ 2 *
      (d.P_fn j0 : ℝ) ^ (-(2 * d.toScaleLadder.α d.toScaleLadder.jZero)) ≤ ρ
  rw [hα_j0]
  have hP0_pos : (0 : ℝ) < (d.P_fn j0 : ℝ) := by
    exact_mod_cast (show 0 < d.P_fn j0 by have := (d.P_bds j0).1; omega)
  have hgap0 : d.gap_fn j0 = αTop / 2 := by simp [LogLadderCtx.gap_fn, j0]
  have hH0_le : (d.H_fn j0 : ℝ) ≤ (d.P_fn j0 : ℝ) ^ (αTop / 8) := by
    have h := (d.H_bounds j0).2.1
    rw [hgap0] at h
    simpa [show αTop / 2 / 4 = αTop / 8 by ring] using h
  have hH0_sq : (d.H_fn j0 : ℝ) ^ 2 ≤ (d.P_fn j0 : ℝ) ^ (αTop / 4) := by
    calc
      (d.H_fn j0 : ℝ) ^ 2 ≤ ((d.P_fn j0 : ℝ) ^ (αTop / 8)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hH0_le 2
      _ = (d.P_fn j0 : ℝ) ^ (αTop / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hP0_pos.le]; congr 1; ring
  have hQ0_pos : 0 < Real.log (d.Q_fn j0 : ℝ) + 1 := by
    have : 0 ≤ Real.log (d.Q_fn j0 : ℝ) := Real.log_nonneg (by
      exact_mod_cast (show 1 ≤ d.Q_fn j0 by have := (d.Q_bds j0).1; omega))
    linarith
  have hgapL0 : 10000 * C0 ≤ (αTop / 2) * d.L_fin j0 := by
    have h := d.gap_L_ge j0
    rw [hgap0] at h
    simp only [j0, Nat.cast_zero] at h
    linarith
  have hlogQ0_le : Real.log (Real.log (d.Q_fn j0 : ℝ) + 1) ≤ (αTop / 16) * d.L_fin j0 := by
    have hj0_lt : j0.val + 1 < d.J := by dsimp [j0]; have := d.hJ2; omega
    have hU0 : d.U_fin j0 = towerU αTop ρ C_M 0 := (d.hLU_eq j0 hj0_lt).2
    have hL0 : d.L_fin j0 = towerL αTop ρ C_M 0 := (d.hLU_eq j0 hj0_lt).1
    have hU0_le : Real.log (d.Q_fn j0 : ℝ) + 1 ≤ 2 * Real.exp (towerM ρ 0) * d.L_fin j0 := by
      have h1 := (d.Q_bds j0).2.2
      rw [hU0] at h1
      unfold towerU at h1
      rw [← hL0] at h1
      have h2 : (1 : ℝ) ≤ Real.exp (towerM ρ 0) := Real.one_le_exp (by unfold towerM; positivity)
      have h3 := d.L_ge100 j0
      nlinarith only [h1, h2, h3]
    have hL0_pos : 0 < d.L_fin j0 := by linarith [d.L_ge100 j0]
    have hlog1 := Real.log_le_log hQ0_pos hU0_le
    rw [Real.log_mul (by positivity) hL0_pos.ne',
      Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog1
    have hM0_le : towerM ρ 0 ≤ 2 * C0 := by
      unfold towerM
      simp only [Nat.cast_zero]
      have hrew : 2 / ρ * ((0 + 1 : ℝ) * (0 + 2)) = (4 / 10 : ℝ) * (10 / ρ) := by ring
      have hpos : 0 < 10 / ρ := by positivity
      linarith
    have hlogL0 : Real.log (d.L_fin j0) ≤ (αTop / 32) * d.L_fin j0 + Real.log (32 / αTop) := by
      have h := log_le_mul_add_log_inv hL0_pos (show 0 < αTop / 32 by positivity)
      simpa [one_div_div] using h
    have hlog32 : Real.log (32 / αTop) ≤ C0 :=
      (Real.log_le_log (by positivity) (by gcongr; norm_num)).trans hClog
    have hsc1 : (αTop / 2) * d.L_fin j0 = 16 * ((αTop / 32) * d.L_fin j0) := by ring
    have hsc2 : (αTop / 16) * d.L_fin j0 = 2 * ((αTop / 32) * d.L_fin j0) := by ring
    linarith [log_two_le_one]
  have hQ0_sq_le : (Real.log (d.Q_fn j0 : ℝ) + 1) ^ 2 ≤ ρ * (d.P_fn j0 : ℝ) ^ (3 * αTop / 4) := by
    have hlog_lhs :
        Real.log ((Real.log (d.Q_fn j0 : ℝ) + 1) ^ 2) ≤
          Real.log (ρ * (d.P_fn j0 : ℝ) ^ (3 * αTop / 4)) := by
      rw [Real.log_pow, Real.log_mul hρ0.ne' (Real.rpow_pos_of_pos hP0_pos _).ne',
        Real.log_rpow hP0_pos]
      push_cast
      have hlogP0_lo : (1 / 2 : ℝ) * d.L_fin j0 ≤ Real.log (d.P_fn j0 : ℝ) := by
        linarith [(d.P_bds j0).2.1, d.L_ge100 j0]
      have hneg_rho : -C0 ≤ Real.log ρ := by
        have h := hClogrho
        rw [Real.log_div (by norm_num) hρ0.ne', Real.log_one, zero_sub] at h
        linarith
      have hP_lo : (3 / 4 : ℝ) * ((αTop / 2) * d.L_fin j0) ≤
          (3 * αTop / 4) * Real.log (d.P_fn j0 : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hlogP0_lo (show (0 : ℝ) ≤ 3 * αTop / 4 by positivity)
        have hrew : (3 * αTop / 4) * ((1 / 2 : ℝ) * d.L_fin j0) =
            (3 / 4 : ℝ) * ((αTop / 2) * d.L_fin j0) := by ring
        linarith
      have hsc2 : (αTop / 16) * d.L_fin j0 = (1 / 8 : ℝ) * ((αTop / 2) * d.L_fin j0) := by ring
      linarith
    have hexp := Real.exp_le_exp.mpr hlog_lhs
    rw [Real.exp_log (sq_pos_of_pos hQ0_pos),
      Real.exp_log (mul_pos hρ0 (Real.rpow_pos_of_pos hP0_pos _))] at hexp
    exact hexp
  have hrpow_comb :
      (d.P_fn j0 : ℝ) ^ (αTop / 4) * (d.P_fn j0 : ℝ) ^ (3 * αTop / 4) *
        (d.P_fn j0 : ℝ) ^ (-(2 * (αTop / 2))) = 1 := by
    rw [← Real.rpow_add hP0_pos, ← Real.rpow_add hP0_pos]
    have : αTop / 4 + 3 * αTop / 4 + -(2 * (αTop / 2)) = 0 := by ring
    rw [this, Real.rpow_zero]
  calc
    (d.H_fn j0 : ℝ) ^ 2 * (Real.log (d.Q_fn j0 : ℝ) + 1) ^ 2 *
        (d.P_fn j0 : ℝ) ^ (-(2 * (αTop / 2)))
      ≤ (d.P_fn j0 : ℝ) ^ (αTop / 4) * (ρ * (d.P_fn j0 : ℝ) ^ (3 * αTop / 4)) *
          (d.P_fn j0 : ℝ) ^ (-(2 * (αTop / 2))) := by gcongr
    _ = ρ * ((d.P_fn j0 : ℝ) ^ (αTop / 4) * (d.P_fn j0 : ℝ) ^ (3 * αTop / 4) *
          (d.P_fn j0 : ℝ) ^ (-(2 * (αTop / 2)))) := by ring
    _ = ρ := by rw [hrpow_comb, mul_one]

private lemma LogLadderCtx.bounds_step_Q {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) (hj : 0 < j.val) :
    let j' : Fin d.J := ⟨j.val - 1, by omega⟩
    (d.toScaleLadder.Q j' : ℝ) ≤
      (d.toScaleLadder.P j : ℝ) ^ ((d.toScaleLadder.α j - d.toScaleLadder.α j') / 4) := by
  dsimp only
  let j' : Fin d.J := ⟨j.val - 1, by omega⟩
  have hα_diff : d.toScaleLadder.α j - d.toScaleLadder.α j' = d.gap_fn j := by
    dsimp [LogLadderCtx.toScaleLadder, LogLadderCtx.α_fn, LogLadderCtx.gap_fn, j']
    rw [ite_eq_left hj]
    have hsucc : j.val = (j.val - 1) + 1 := by omega
    conv_lhs => rw [hsucc]
    exact towerGap_eq_sub αTop (j.val - 1)
  rw [hα_diff]
  have hPpos : (0 : ℝ) < (d.P_fn j : ℝ) := by
    exact_mod_cast (show 0 < d.P_fn j by have := (d.P_bds j).1; omega)
  have hQpos : (0 : ℝ) < (d.Q_fn j' : ℝ) := by
    exact_mod_cast (show 0 < d.Q_fn j' by have := (d.Q_bds j').1; omega)
  have hg_pos := (d.gap_pos_le j).1
  have h1 := d.step_U_le_L j hj
  have h2 : d.U_fin j' ≤ (d.gap_fn j / 16) * d.L_fin j := by
    have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ d.gap_fn j / 16 by positivity)
    have hcancel : (d.gap_fn j / 16) * ((16 / d.gap_fn j) * d.U_fin j') = d.U_fin j' := by
      have := hg_pos.ne'; field_simp
    linarith
  have hlogP_lo : (1 / 2 : ℝ) * d.L_fin j ≤ Real.log (d.P_fn j : ℝ) := by
    linarith [(d.P_bds j).2.1, d.L_ge100 j]
  have hlog_le : Real.log (d.Q_fn j' : ℝ) ≤ (d.gap_fn j / 4) * Real.log (d.P_fn j : ℝ) := by
    have hlogQ := (d.Q_bds j').2.2
    have h1' := mul_le_mul_of_nonneg_left hlogP_lo (show (0 : ℝ) ≤ d.gap_fn j / 4 by positivity)
    have hrew : (d.gap_fn j / 4) * ((1 / 2 : ℝ) * d.L_fin j) =
        2 * ((d.gap_fn j / 16) * d.L_fin j) := by ring
    have hnn : 0 ≤ (d.gap_fn j / 16) * d.L_fin j := by
      have := d.L_ge100 j; positivity
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_log hQpos] at hexp
  change (d.Q_fn j' : ℝ) ≤ (d.P_fn j : ℝ) ^ (d.gap_fn j / 4)
  rwa [Real.rpow_def_of_pos hPpos, mul_comm]

private lemma LogLadderCtx.bounds_step_k {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) (hj : 0 < j.val) :
    d.toScaleLadder.stepKMax j hj ≤ d.toScaleLadder.H ⟨j.val - 1, by change j.val - 1 < d.J; omega⟩ := by
  have hC100 := (towerC0_bounds d.hα0 d.hα1 d.hρ0 d.hC_M).1
  dsimp only [ScaleLadder.stepKMax, LogLadderCtx.toScaleLadder]
  let j' : Fin d.J := ⟨j.val - 1, by omega⟩
  have hgap_eq : d.gap_fn j = towerGap αTop j'.val := by simp [LogLadderCtx.gap_fn, hj, j']
  have hgap_prev : d.gap_fn j' = 2 * d.gap_fn j := by
    rw [hgap_eq]
    dsimp [LogLadderCtx.gap_fn, j']
    split_ifs with h0
    · unfold towerGap
      have hsub : j.val - 1 - 1 + 2 = j.val := by omega
      have hadd : j.val - 1 + 2 = j.val + 1 := by omega
      rw [hsub, hadd, pow_succ]; field_simp
    · have h0' : j.val - 1 = 0 := by omega
      rw [h0']; unfold towerGap; norm_num; ring
  have hlogP'_lo : (1 / 2 : ℝ) * d.L_fin j' ≤ Real.log (d.P_fn j' : ℝ) := by
    linarith [(d.P_bds j').2.1, d.L_ge100 j']
  have hlogP'_ge2 : (2 : ℝ) ≤ Real.log (d.P_fn j' : ℝ) := by linarith [d.L_ge100 j']
  have hk_le_L :
      ((⌊Real.log (d.P_fn j : ℝ) / Real.log (d.P_fn j' : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ d.L_fin j := by
    have hfl : (⌊Real.log (d.P_fn j : ℝ) / Real.log (d.P_fn j' : ℝ)⌋₊ : ℝ) ≤
        Real.log (d.P_fn j : ℝ) / Real.log (d.P_fn j' : ℝ) := Nat.floor_le
      (div_nonneg (by linarith [(d.P_bds j).2.1, d.L_ge100 j]) (by linarith))
    have hdiv : Real.log (d.P_fn j : ℝ) / Real.log (d.P_fn j' : ℝ) ≤ d.L_fin j / 2 :=
      div_le_div₀ (by linarith [d.L_ge100 j]) (d.P_bds j).2.2 (by norm_num) hlogP'_ge2
    push_cast
    linarith [d.L_ge100 j]
  have hL_le_exp : d.L_fin j ≤ Real.exp ((d.gap_fn j / 32) * d.L_fin j') := by
    rw [hgap_eq]; exact (d.hstep j hj).2
  have hP'_pos : (0 : ℝ) < (d.P_fn j' : ℝ) := by
    exact_mod_cast (show 0 < d.P_fn j' by have := (d.P_bds j').1; omega)
  have hH'_ge : Real.exp ((d.gap_fn j / 32) * d.L_fin j') ≤ (d.H_fn j' : ℝ) := by
    have hH' := (d.H_bounds j').1
    have hg_pos := (d.gap_pos_le j).1
    have h1 : (d.gap_fn j / 32) * d.L_fin j' + 1 ≤
        (d.gap_fn j' / 4) * Real.log (d.P_fn j' : ℝ) := by
      rw [hgap_prev]
      have hinv := d.gap_L_ge j'
      rw [hgap_prev] at hinv
      have h100 : (100 : ℝ) ≤ towerC0 αTop ρ C_M * ((j'.val : ℝ) + 1) ^ 2 := by
        have : (0 : ℝ) ≤ (j'.val : ℝ) := Nat.cast_nonneg _
        nlinarith only [hC100, this]
      have hmul := mul_le_mul_of_nonneg_left hlogP'_lo
        (show (0 : ℝ) ≤ 2 * d.gap_fn j / 4 by positivity)
      have hsc1 : (2 * d.gap_fn j / 4) * ((1 / 2 : ℝ) * d.L_fin j') =
          (1 / 8 : ℝ) * (2 * d.gap_fn j * d.L_fin j') := by ring
      have hsc2 : (d.gap_fn j / 32) * d.L_fin j' =
          (1 / 64 : ℝ) * (2 * d.gap_fn j * d.L_fin j') := by ring
      linarith
    have hexp1 : Real.exp 1 * Real.exp ((d.gap_fn j / 32) * d.L_fin j') ≤
        (d.P_fn j' : ℝ) ^ (d.gap_fn j' / 4) := by
      rw [← Real.exp_add, Real.rpow_def_of_pos hP'_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hepos : 0 < Real.exp ((d.gap_fn j / 32) * d.L_fin j') := Real.exp_pos _
    nlinarith only [hH', hexp1, he2, hepos]
  exact_mod_cast (hk_le_L.trans (hL_le_exp.trans hH'_ge))

private lemma LogLadderCtx.bounds_step_bound {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) (hj : 0 < j.val) :
    let j' : Fin d.J := ⟨j.val - 1, by omega⟩
    (d.toScaleLadder.sliceFactor j) ^ 2 * (d.toScaleLadder.sliceFactor j') *
      ((Nat.factorial (2 * d.toScaleLadder.stepKMax j hj) : ℝ)) * (d.toScaleLadder.Q j' : ℝ) *
      (d.toScaleLadder.P j : ℝ) ^ (-2 * (d.toScaleLadder.α j - d.toScaleLadder.α j')) ≤
      ρ / (2 : ℝ) ^ (j.val + 1) := by
  obtain ⟨hC100, hClog, hCrho, _, hClogrho⟩ := towerC0_bounds d.hα0 d.hα1 d.hρ0 d.hC_M
  let C0 := towerC0 αTop ρ C_M
  change 100 ≤ C0 at hC100
  dsimp only [ScaleLadder.sliceFactor, ScaleLadder.stepKMax]
  let j' : Fin d.J := ⟨j.val - 1, by omega⟩
  let k_max : ℕ := ⌊Real.log (d.P_fn j : ℝ) / Real.log (d.P_fn j' : ℝ)⌋₊ + 1
  have hα_diff : d.toScaleLadder.α j - d.toScaleLadder.α j' = d.gap_fn j := by
    dsimp [LogLadderCtx.toScaleLadder, LogLadderCtx.α_fn, LogLadderCtx.gap_fn, j']
    rw [ite_eq_left hj]
    have hsucc : j.val = (j.val - 1) + 1 := by omega
    conv_lhs => rw [hsucc]
    exact towerGap_eq_sub αTop (j.val - 1)
  rw [hα_diff]
  change ((d.H_fn j : ℝ) * (Real.log (d.Q_fn j : ℝ) + 1)) ^ 2 *
      ((d.H_fn j' : ℝ) * (Real.log (d.Q_fn j' : ℝ) + 1)) *
      ((Nat.factorial (2 * k_max) : ℝ)) * (d.Q_fn j' : ℝ) *
      (d.P_fn j : ℝ) ^ (-2 * d.gap_fn j) ≤ ρ / (2 : ℝ) ^ (j.val + 1)
  have hα0 := d.hα0
  have hρ0 := d.hρ0
  have hgap_eq : d.gap_fn j = towerGap αTop j'.val := by simp [LogLadderCtx.gap_fn, hj, j']
  have hg_pos : 0 < d.gap_fn j := (d.gap_pos_le j).1
  have hPpos : (0 : ℝ) < (d.P_fn j : ℝ) := by
    exact_mod_cast (show 0 < d.P_fn j by have := (d.P_bds j).1; omega)
  have hlogP_lo : (1 / 2 : ℝ) * d.L_fin j ≤ Real.log (d.P_fn j : ℝ) := by
    linarith [(d.P_bds j).2.1, d.L_ge100 j]
  have hlogP'_lo : (1 / 2 : ℝ) * d.L_fin j' ≤ Real.log (d.P_fn j' : ℝ) := by
    linarith [(d.P_bds j').2.1, d.L_ge100 j']
  have hL_ge_L' : d.L_fin j' ≤ d.L_fin j := by
    have h1 := d.step_U_le_L j hj
    have h16 : (16 : ℝ) ≤ 16 / d.gap_fn j := by
      rw [le_div_iff₀ hg_pos]; linarith [(d.gap_pos_le j).2, d.hα1]
    have hU' := d.U_ge_L_add2 j'
    have hL' := d.L_ge100 j'
    nlinarith only [h1, h16, hU', hL']
  -- Factor 1: H_j^2 ≤ P_j^{g / 2}
  have hH_sq : (d.H_fn j : ℝ) ^ 2 ≤ (d.P_fn j : ℝ) ^ (d.gap_fn j / 2) := by
    calc
      (d.H_fn j : ℝ) ^ 2 ≤ ((d.P_fn j : ℝ) ^ (d.gap_fn j / 4)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (d.H_bounds j).2.1 2
      _ = (d.P_fn j : ℝ) ^ (d.gap_fn j / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hPpos.le]; congr 1; ring
  -- Factor 2: V j' * Q j' ≤ Q j'^3 ≤ P_j^{3 g / 8}
  have hQ'_le : (d.Q_fn j' : ℝ) ≤ (d.P_fn j : ℝ) ^ (d.gap_fn j / 8) := by
    have hQpos : (0 : ℝ) < (d.Q_fn j' : ℝ) := by
      exact_mod_cast (show 0 < d.Q_fn j' by have := (d.Q_bds j').1; omega)
    have h1 := d.step_U_le_L j hj
    have h2 : d.U_fin j' ≤ (d.gap_fn j / 16) * d.L_fin j := by
      have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ d.gap_fn j / 16 by positivity)
      have hcancel : (d.gap_fn j / 16) * ((16 / d.gap_fn j) * d.U_fin j') = d.U_fin j' := by
        have := hg_pos.ne'; field_simp
      linarith
    have hlog_le : Real.log (d.Q_fn j' : ℝ) ≤ (d.gap_fn j / 8) * Real.log (d.P_fn j : ℝ) := by
      have hlogQ := (d.Q_bds j').2.2
      have h1' := mul_le_mul_of_nonneg_left hlogP_lo (show (0 : ℝ) ≤ d.gap_fn j / 8 by positivity)
      have hrew : (d.gap_fn j / 8) * ((1 / 2 : ℝ) * d.L_fin j) =
          (d.gap_fn j / 16) * d.L_fin j := by ring
      linarith
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log hQpos] at hexp
    rwa [Real.rpow_def_of_pos hPpos, mul_comm]
  have hVQ' : (d.H_fn j' : ℝ) * (Real.log (d.Q_fn j' : ℝ) + 1) * (d.Q_fn j' : ℝ) ≤
      (d.P_fn j : ℝ) ^ (3 * d.gap_fn j / 8) := by
    have hH'Q' : (d.H_fn j' : ℝ) ≤ (d.Q_fn j' : ℝ) :=
      (d.H_bounds j').2.2.2.trans (by exact_mod_cast (d.PQ_lt j').le)
    have hlogQ' : Real.log (d.Q_fn j' : ℝ) + 1 ≤ (d.Q_fn j' : ℝ) :=
      log_add_one_le_self (by exact_mod_cast (show 1 ≤ d.Q_fn j' by have := (d.Q_bds j').1; omega))
    have hlogQ'_nn : 0 ≤ Real.log (d.Q_fn j' : ℝ) + 1 := by
      have : 0 ≤ Real.log (d.Q_fn j' : ℝ) := Real.log_nonneg
        (by exact_mod_cast (show 1 ≤ d.Q_fn j' by have := (d.Q_bds j').1; omega))
      linarith
    calc
      (d.H_fn j' : ℝ) * (Real.log (d.Q_fn j' : ℝ) + 1) * (d.Q_fn j' : ℝ)
        ≤ (d.Q_fn j' : ℝ) * (d.Q_fn j' : ℝ) * (d.Q_fn j' : ℝ) := by gcongr
      _ = (d.Q_fn j' : ℝ) ^ 3 := by ring
      _ ≤ ((d.P_fn j : ℝ) ^ (d.gap_fn j / 8)) ^ 3 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hQ'_le 3
      _ = (d.P_fn j : ℝ) ^ (3 * d.gap_fn j / 8) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hPpos.le]; congr 1; ring
  -- Factor 3: (2 * k_max)! ≤ P_j^{g / 3}
  have hfac_le : ((Nat.factorial (2 * k_max) : ℝ)) ≤ (d.P_fn j : ℝ) ^ (d.gap_fn j / 3) := by
    have hk_ge1 : 1 ≤ 2 * k_max := by omega
    have hfac_pos : (0 : ℝ) < ((Nat.factorial (2 * k_max) : ℝ)) := by
      exact_mod_cast Nat.factorial_pos _
    have h2k_le : ((2 * k_max : ℕ) : ℝ) ≤ 6 * (d.L_fin j / d.L_fin j') := by
      have hL'_pos : 0 < d.L_fin j' := by linarith [d.L_ge100 j']
      have hfl : (⌊Real.log (d.P_fn j : ℝ) / Real.log (d.P_fn j' : ℝ)⌋₊ : ℝ) ≤
          Real.log (d.P_fn j : ℝ) / Real.log (d.P_fn j' : ℝ) :=
        Nat.floor_le (div_nonneg (by linarith [d.L_ge100 j]) (by linarith [d.L_ge100 j']))
      have hdiv : Real.log (d.P_fn j : ℝ) / Real.log (d.P_fn j' : ℝ) ≤
          2 * (d.L_fin j / d.L_fin j') := by
        calc
          Real.log (d.P_fn j : ℝ) / Real.log (d.P_fn j' : ℝ)
            ≤ d.L_fin j / ((1 / 2 : ℝ) * d.L_fin j') :=
              div_le_div₀ (by linarith [d.L_ge100 j]) (d.P_bds j).2.2 (by positivity) hlogP'_lo
          _ = 2 * (d.L_fin j / d.L_fin j') := by ring
      have h1_le : (1 : ℝ) ≤ d.L_fin j / d.L_fin j' := (one_le_div hL'_pos).mpr hL_ge_L'
      have hcast : ((2 * k_max : ℕ) : ℝ) =
          2 * ((⌊Real.log (d.P_fn j : ℝ) / Real.log (d.P_fn j' : ℝ)⌋₊ : ℝ) + 1) := by
        dsimp [k_max]; push_cast; ring
      linarith
    have hlog_2k : Real.log ((2 * k_max : ℕ) : ℝ) ≤ (d.gap_fn j / 24) * d.L_fin j' := by
      have hL'_ge1 : (1 : ℝ) ≤ d.L_fin j' := by linarith [d.L_ge100 j']
      have h2k_exp : ((2 * k_max : ℕ) : ℝ) ≤ 6 * Real.exp ((d.gap_fn j / 32) * d.L_fin j') := by
        calc
          ((2 * k_max : ℕ) : ℝ) ≤ 6 * (d.L_fin j / d.L_fin j') := h2k_le
          _ ≤ 6 * d.L_fin j := by
              gcongr; exact div_le_self (by linarith [d.L_ge100 j]) hL'_ge1
          _ ≤ 6 * Real.exp ((d.gap_fn j / 32) * d.L_fin j') := by
              gcongr; rw [hgap_eq]; exact (d.hstep j hj).2
      have hlog1 := Real.log_le_log (by exact_mod_cast (show 0 < 2 * k_max by omega)) h2k_exp
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog1
      have hlog6 : Real.log 6 ≤ 6 := log_le_self_of_pos (by norm_num)
      have hj'_lt : j'.val + 1 < d.J := by dsimp [j']; have := j.isLt; omega
      have hinv := towerL_inv d.hα0 d.hα1 d.hρ0 d.hC_M j'.val
      rw [← (d.hLU_eq j' hj'_lt).1, ← hgap_eq] at hinv
      have hC_ge : (100 : ℝ) ≤ C0 * ((j'.val : ℝ) + 2) ^ 2 := by
        have : (0 : ℝ) ≤ (j'.val : ℝ) := Nat.cast_nonneg _
        nlinarith only [hC100, this]
      have hsc1 : (d.gap_fn j / 32) * d.L_fin j' = (1 / 32 : ℝ) * (d.gap_fn j * d.L_fin j') := by ring
      have hsc2 : (d.gap_fn j / 24) * d.L_fin j' = (1 / 24 : ℝ) * (d.gap_fn j * d.L_fin j') := by ring
      dsimp [C0] at hC_ge
      linarith
    have hlog_fac : Real.log ((Nat.factorial (2 * k_max) : ℝ)) ≤
        (d.gap_fn j / 3) * Real.log (d.P_fn j : ℝ) := by
      have h1 := log_factorial_le_mul_log hk_ge1
      have h2 : ((2 * k_max : ℕ) : ℝ) * Real.log ((2 * k_max : ℕ) : ℝ) ≤
          (6 * (d.L_fin j / d.L_fin j')) * ((d.gap_fn j / 24) * d.L_fin j') :=
        mul_le_mul h2k_le hlog_2k
          (Real.log_nonneg (by exact_mod_cast hk_ge1))
          (by have := d.L_ge100 j; have := d.L_ge100 j'; positivity)
      have h3 : (6 * (d.L_fin j / d.L_fin j')) * ((d.gap_fn j / 24) * d.L_fin j') =
          (d.gap_fn j / 4) * d.L_fin j := by
        have hL'_ne : d.L_fin j' ≠ 0 := by linarith [d.L_ge100 j']
        field_simp; ring
      have h4 : (d.gap_fn j / 4) * d.L_fin j ≤ (d.gap_fn j / 3) * Real.log (d.P_fn j : ℝ) := by
        have hlogP_lo' : (3 / 4 : ℝ) * d.L_fin j ≤ Real.log (d.P_fn j : ℝ) := by
          linarith [(d.P_bds j).2.1, d.L_ge100 j]
        have hmul := mul_le_mul_of_nonneg_left hlogP_lo' (show (0 : ℝ) ≤ d.gap_fn j / 3 by positivity)
        have hrew : (d.gap_fn j / 3) * ((3 / 4 : ℝ) * d.L_fin j) = (d.gap_fn j / 4) * d.L_fin j := by
          ring
        linarith
      linarith
    have hexp := Real.exp_le_exp.mpr hlog_fac
    rw [Real.exp_log hfac_pos] at hexp
    rwa [Real.rpow_def_of_pos hPpos, mul_comm (Real.log _)]
  -- Factor 4: (log Q_j + 1)^2 ≤ (ρ / 2^(j + 1)) * P_j^{g / 2}
  have hlogQ_sq : (Real.log (d.Q_fn j : ℝ) + 1) ^ 2 ≤
      (ρ / (2 : ℝ) ^ (j.val + 1)) * (d.P_fn j : ℝ) ^ (d.gap_fn j / 2) := by
    have hQpos : 0 < Real.log (d.Q_fn j : ℝ) + 1 := by
      have : 0 ≤ Real.log (d.Q_fn j : ℝ) := Real.log_nonneg
        (by exact_mod_cast (show 1 ≤ d.Q_fn j by have := (d.Q_bds j).1; omega))
      linarith
    have hL_pos : 0 < d.L_fin j := by linarith [d.L_ge100 j]
    have hgapL : 10000 * C0 * ((j.val : ℝ) + 1) ^ 2 ≤ d.gap_fn j * d.L_fin j := d.gap_L_ge j
    have hlogL : Real.log (d.L_fin j) ≤ (d.gap_fn j / 30) * d.L_fin j := by
      have h1 := log_le_mul_add_log_inv hL_pos (show 0 < d.gap_fn j / 40 by positivity)
      have h2 : Real.log (1 / (d.gap_fn j / 40)) =
          Real.log (40 / αTop) + ((j'.val + 2 : ℕ) : ℝ) * Real.log 2 := by
        have heq : 1 / (d.gap_fn j / 40) = (40 / αTop) * (2 : ℝ) ^ (j'.val + 2) := by
          rw [hgap_eq]; unfold towerGap; field_simp
        rw [heq, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have h3 : Real.log (40 / αTop) ≤ C0 :=
        (Real.log_le_log (by positivity) (by gcongr; norm_num)).trans hClog
      have hj'c : ((j'.val + 2 : ℕ) : ℝ) = (j.val : ℝ) + 1 := by
        have h1 : j'.val + 2 = j.val + 1 := by dsimp [j']; omega
        rw [h1]; push_cast; rfl
      have h4 : ((j'.val + 2 : ℕ) : ℝ) * Real.log 2 ≤ (j.val : ℝ) + 1 := by
        rw [hj'c]; nlinarith only [log_two_le_one]
      have hj_nn : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
      have h1le : (1 : ℝ) ≤ ((j.val : ℝ) + 1) ^ 2 := by nlinarith only [hj_nn]
      have hle_sq : (j.val : ℝ) + 1 ≤ ((j.val : ℝ) + 1) ^ 2 := by nlinarith only [hj_nn]
      have h5 : Real.log (1 / (d.gap_fn j / 40)) ≤ 2 * C0 * ((j.val : ℝ) + 1) ^ 2 := by
        rw [h2]; nlinarith only [hC100, h3, h4, h1le, hle_sq]
      have hsc1 : (d.gap_fn j / 40) * d.L_fin j = (1 / 40 : ℝ) * (d.gap_fn j * d.L_fin j) := by ring
      have hsc2 : (d.gap_fn j / 30) * d.L_fin j = (1 / 30 : ℝ) * (d.gap_fn j * d.L_fin j) := by ring
      have hsc3 : 10000 * C0 * ((j.val : ℝ) + 1) ^ 2 =
          5000 * (2 * C0 * ((j.val : ℝ) + 1) ^ 2) := by ring
      have hgl_nn : 0 ≤ d.gap_fn j * d.L_fin j := by positivity
      linarith
    have hlog_U : Real.log (Real.log (d.Q_fn j : ℝ) + 1) ≤ (d.gap_fn j / 12) * d.L_fin j := by
      have hsc_30 : (d.gap_fn j / 30) * d.L_fin j = (1 / 30 : ℝ) * (d.gap_fn j * d.L_fin j) := by ring
      have hsc_12 : (d.gap_fn j / 12) * d.L_fin j = (1 / 12 : ℝ) * (d.gap_fn j * d.L_fin j) := by ring
      by_cases hj_lt : j.val + 1 < d.J
      · have hU_le : Real.log (d.Q_fn j : ℝ) + 1 ≤ 2 * Real.exp (towerM ρ j.val) * d.L_fin j := by
          have h1 := (d.Q_bds j).2.2
          rw [(d.hLU_eq j hj_lt).2] at h1
          unfold towerU at h1
          rw [← (d.hLU_eq j hj_lt).1] at h1
          have h2 : (1 : ℝ) ≤ Real.exp (towerM ρ j.val) :=
            Real.one_le_exp (by unfold towerM; positivity)
          have h3 := d.L_ge100 j
          nlinarith only [h1, h2, h3]
        have hlog1 := Real.log_le_log hQpos hU_le
        rw [Real.log_mul (by positivity) hL_pos.ne',
          Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog1
        have hM_le : towerM ρ j.val ≤ 2 * C0 * ((j.val : ℝ) + 1) ^ 2 := by
          unfold towerM
          have hj_nn : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
          have hsq : ((j.val : ℝ) + 1) * ((j.val : ℝ) + 2) ≤ 2 * ((j.val : ℝ) + 1) ^ 2 := by
            nlinarith only [hj_nn]
          have h2rho : 4 / ρ ≤ C0 := by
            have hrew : 4 / ρ = (4 / 10 : ℝ) * (10 / ρ) := by ring
            have : 0 < 10 / ρ := by positivity
            linarith
          have h1 := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 2 / ρ by positivity)
          have h2 := mul_le_mul_of_nonneg_right h2rho (sq_nonneg ((j.val : ℝ) + 1))
          have hrew : (2 / ρ) * (2 * ((j.val : ℝ) + 1) ^ 2) =
              (4 / ρ) * ((j.val : ℝ) + 1) ^ 2 := by ring
          have hC_ge : (2 : ℝ) ≤ C0 * ((j.val : ℝ) + 1) ^ 2 := by nlinarith only [hC100, hj_nn]
          linarith
        have h1_le : (1 : ℝ) ≤ C0 * ((j.val : ℝ) + 1) ^ 2 := by
          have : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
          nlinarith only [hC100, this]
        linarith [log_two_le_one]
      · have hjeq : j = ⟨d.J - 1, by have := d.hJ2; omega⟩ :=
          Fin.ext (by dsimp only; have := j.isLt; omega)
        have hU_le : Real.log (d.Q_fn j : ℝ) + 1 ≤ 2 * (d.L_fin j) ^ 2 := by
          have h1 : Real.log (d.Q_fn j : ℝ) ≤ (ε / 8) * Real.log (X : ℝ) := by
            have h := (d.Q_bds j).2.2
            have hU : d.U_fin j = min (ε / 8) (αTop / 4) * Real.log (X : ℝ) := by rw [hjeq, d.hU_last]
            have hmin : min (ε / 8) (αTop / 4) ≤ ε / 8 := min_le_left _ _
            nlinarith only [h, hU, hmin, d.hlogX_pos]
          have hlogX_pos := d.hlogX_pos
          have hlogX_le : Real.log (X : ℝ) ≤ (d.L_fin j) ^ 2 := by
            have hr := Real.rpow_le_rpow (by positivity) d.hL_last_lo
              (show (0 : ℝ) ≤ 21 / 19 by norm_num)
            rw [← Real.rpow_mul hlogX_pos.le,
              show ((19 : ℝ) / 21) * (21 / 19) = 1 by norm_num, Real.rpow_one] at hr
            rw [← hjeq] at hr
            have hLge1 : (1 : ℝ) ≤ d.L_fin j := by linarith [d.L_ge100 j]
            have h2 : (d.L_fin j) ^ ((21 : ℝ) / 19) ≤ (d.L_fin j) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hLge1 (by norm_num)
            rw [Real.rpow_two] at h2
            exact hr.trans h2
          have hL100 := d.L_ge100 j
          have hε_le : (ε / 8) * Real.log (X : ℝ) ≤ Real.log (X : ℝ) := by
            nlinarith only [d.hε0, d.hε1, hlogX_pos]
          nlinarith only [h1, hlogX_le, hL100, hε_le]
        have hlog1 := Real.log_le_log hQpos hU_le
        rw [Real.log_mul (by norm_num) (sq_pos_of_pos hL_pos).ne', Real.log_pow] at hlog1
        have h1_le : (1 : ℝ) ≤ (1 / 1000 : ℝ) * (d.gap_fn j * d.L_fin j) := by
          have : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
          have hC_ge : (100 : ℝ) ≤ C0 * ((j.val : ℝ) + 1) ^ 2 := by nlinarith only [hC100, this]
          linarith
        push_cast at hlog1
        linarith [log_two_le_one]
    have hlog_ineq :
        Real.log ((Real.log (d.Q_fn j : ℝ) + 1) ^ 2) ≤
          Real.log ((ρ / (2 : ℝ) ^ (j.val + 1)) * (d.P_fn j : ℝ) ^ (d.gap_fn j / 2)) := by
      rw [Real.log_pow,
        Real.log_mul (by positivity) (Real.rpow_pos_of_pos hPpos _).ne',
        Real.log_div hρ0.ne' (by positivity), Real.log_pow, Real.log_rpow hPpos]
      have hneg_rho : -C0 ≤ Real.log ρ := by
        have h := hClogrho
        rw [Real.log_div (by norm_num) hρ0.ne', Real.log_one, zero_sub] at h
        linarith
      have h2j : ((j.val : ℝ) + 1) * Real.log 2 ≤ (j.val : ℝ) + 1 := by
        nlinarith only [log_two_le_one]
      have hj_nn : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
      have h1le : (1 : ℝ) ≤ ((j.val : ℝ) + 1) ^ 2 := by nlinarith only [hj_nn]
      have hle_sq : (j.val : ℝ) + 1 ≤ ((j.val : ℝ) + 1) ^ 2 := by nlinarith only [hj_nn]
      have hpen : C0 + ((j.val : ℝ) + 1) ≤ 2 * C0 * ((j.val : ℝ) + 1) ^ 2 := by
        nlinarith only [hC100, h1le, hle_sq]
      have hlogP_hi : (d.gap_fn j / 4) * d.L_fin j ≤ (d.gap_fn j / 2) * Real.log (d.P_fn j : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hlogP_lo (show (0 : ℝ) ≤ d.gap_fn j / 2 by positivity)
        have hrew : (d.gap_fn j / 2) * ((1 / 2 : ℝ) * d.L_fin j) = (d.gap_fn j / 4) * d.L_fin j := by
          ring
        linarith
      have hsc_12 : (d.gap_fn j / 12) * d.L_fin j = (1 / 12 : ℝ) * (d.gap_fn j * d.L_fin j) := by ring
      have hsc_4 : (d.gap_fn j / 4) * d.L_fin j = (1 / 4 : ℝ) * (d.gap_fn j * d.L_fin j) := by ring
      have hsc_gap : 10000 * C0 * ((j.val : ℝ) + 1) ^ 2 =
          5000 * (2 * C0 * ((j.val : ℝ) + 1) ^ 2) := by ring
      push_cast
      linarith
    have hexp := Real.exp_le_exp.mpr hlog_ineq
    rw [Real.exp_log (sq_pos_of_pos hQpos),
      Real.exp_log (mul_pos (by positivity) (Real.rpow_pos_of_pos hPpos _))] at hexp
    exact hexp
  -- Combine all four factors
  have hP_ge1 : (1 : ℝ) ≤ (d.P_fn j : ℝ) := by
    exact_mod_cast (show 1 ≤ d.P_fn j by have := (d.P_bds j).1; omega)
  have hrpow_le1 :
      (d.P_fn j : ℝ) ^ (d.gap_fn j / 2) * (d.P_fn j : ℝ) ^ (d.gap_fn j / 2) *
        (d.P_fn j : ℝ) ^ (3 * d.gap_fn j / 8) * (d.P_fn j : ℝ) ^ (d.gap_fn j / 3) *
        (d.P_fn j : ℝ) ^ (-2 * d.gap_fn j) ≤ 1 := by
    rw [← Real.rpow_add hPpos, ← Real.rpow_add hPpos, ← Real.rpow_add hPpos,
      ← Real.rpow_add hPpos]
    have hexp_neg :
        d.gap_fn j / 2 + d.gap_fn j / 2 + 3 * d.gap_fn j / 8 + d.gap_fn j / 3 +
          -2 * d.gap_fn j ≤ 0 := by linarith
    calc
      (d.P_fn j : ℝ) ^ (d.gap_fn j / 2 + d.gap_fn j / 2 + 3 * d.gap_fn j / 8 +
          d.gap_fn j / 3 + -2 * d.gap_fn j)
        ≤ (d.P_fn j : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP_ge1 hexp_neg
      _ = 1 := Real.rpow_zero _
  have hrew :
      ((d.H_fn j : ℝ) * (Real.log (d.Q_fn j : ℝ) + 1)) ^ 2 *
        ((d.H_fn j' : ℝ) * (Real.log (d.Q_fn j' : ℝ) + 1)) *
        ((Nat.factorial (2 * k_max) : ℝ)) * (d.Q_fn j' : ℝ) *
        (d.P_fn j : ℝ) ^ (-2 * d.gap_fn j) =
      (d.H_fn j : ℝ) ^ 2 * (Real.log (d.Q_fn j : ℝ) + 1) ^ 2 *
        ((d.H_fn j' : ℝ) * (Real.log (d.Q_fn j' : ℝ) + 1) * (d.Q_fn j' : ℝ)) *
        ((Nat.factorial (2 * k_max) : ℝ)) * (d.P_fn j : ℝ) ^ (-2 * d.gap_fn j) := by ring
  rw [hrew]
  calc
    (d.H_fn j : ℝ) ^ 2 * (Real.log (d.Q_fn j : ℝ) + 1) ^ 2 *
        ((d.H_fn j' : ℝ) * (Real.log (d.Q_fn j' : ℝ) + 1) * (d.Q_fn j' : ℝ)) *
        ((Nat.factorial (2 * k_max) : ℝ)) * (d.P_fn j : ℝ) ^ (-2 * d.gap_fn j)
      ≤ (d.P_fn j : ℝ) ^ (d.gap_fn j / 2) *
          ((ρ / (2 : ℝ) ^ (j.val + 1)) * (d.P_fn j : ℝ) ^ (d.gap_fn j / 2)) *
          (d.P_fn j : ℝ) ^ (3 * d.gap_fn j / 8) *
          (d.P_fn j : ℝ) ^ (d.gap_fn j / 3) *
          (d.P_fn j : ℝ) ^ (-2 * d.gap_fn j) := by
        have hnn1 : 0 ≤ (d.H_fn j' : ℝ) * (Real.log (d.Q_fn j' : ℝ) + 1) * (d.Q_fn j' : ℝ) := by
          have : 0 ≤ Real.log (d.Q_fn j' : ℝ) := Real.log_nonneg
            (by exact_mod_cast (show 1 ≤ d.Q_fn j' by have := (d.Q_bds j').1; omega))
          positivity
        gcongr
    _ = (ρ / (2 : ℝ) ^ (j.val + 1)) *
          ((d.P_fn j : ℝ) ^ (d.gap_fn j / 2) * (d.P_fn j : ℝ) ^ (d.gap_fn j / 2) *
            (d.P_fn j : ℝ) ^ (3 * d.gap_fn j / 8) * (d.P_fn j : ℝ) ^ (d.gap_fn j / 3) *
            (d.P_fn j : ℝ) ^ (-2 * d.gap_fn j)) := by ring
    _ ≤ (ρ / (2 : ℝ) ^ (j.val + 1)) * 1 :=
        mul_le_mul_of_nonneg_left hrpow_le1 (by positivity)
    _ = ρ / (2 : ℝ) ^ (j.val + 1) := mul_one _

private lemma LogLadderCtx.bounds_top_log {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) :
    (Real.log (X : ℝ)) ^ ((9 : ℝ) / 10) ≤
      Real.log (d.toScaleLadder.P d.toScaleLadder.jLast : ℝ) := by
  let jL : Fin d.J := ⟨d.J - 1, by have := d.hJ2; omega⟩
  have hjL : d.toScaleLadder.jLast = jL := Fin.ext rfl
  rw [hjL]
  change (Real.log (X : ℝ)) ^ ((9 : ℝ) / 10) ≤ Real.log (d.P_fn jL : ℝ)
  have hlogP := (d.P_bds jL).2.1
  have hsplit : (Real.log (X : ℝ)) ^ ((19 : ℝ) / 21) =
      (Real.log (X : ℝ)) ^ ((1 : ℝ) / 210) * (Real.log (X : ℝ)) ^ ((9 : ℝ) / 10) := by
    rw [← Real.rpow_add d.hlogX_pos]; congr 1; norm_num
  have hge1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ ((9 : ℝ) / 10) :=
    Real.one_le_rpow (by linarith [d.hlogX16]) (by norm_num)
  nlinarith only [hlogP, d.hL_last_lo, hsplit, d.hpow210, hge1]

private lemma LogLadderCtx.bounds_top_k {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) :
    d.toScaleLadder.topK ≤ d.toScaleLadder.H d.toScaleLadder.jLast := by
  have hC100 := (towerC0_bounds d.hα0 d.hα1 d.hρ0 d.hC_M).1
  have hlogX_pos := d.hlogX_pos
  have hα0 := d.hα0
  let jL : Fin d.J := ⟨d.J - 1, by have := d.hJ2; omega⟩
  have hjL : d.toScaleLadder.jLast = jL := Fin.ext rfl
  dsimp only [ScaleLadder.topK]
  rw [hjL]
  change ⌈Real.log (X : ℝ) / Real.log (d.P_fn jL : ℝ)⌉₊ ≤ d.H_fn jL
  have hlogP_ge : (Real.log (X : ℝ)) ^ ((9 : ℝ) / 10) ≤ Real.log (d.P_fn jL : ℝ) := by
    have h := d.bounds_top_log
    rw [hjL] at h
    exact h
  have hk_le : (⌈Real.log (X : ℝ) / Real.log (d.P_fn jL : ℝ)⌉₊ : ℝ) ≤
      2 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 10) := by
    have hceil : (⌈Real.log (X : ℝ) / Real.log (d.P_fn jL : ℝ)⌉₊ : ℝ) <
        Real.log (X : ℝ) / Real.log (d.P_fn jL : ℝ) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg hlogX_pos.le (by positivity))
    have hdiv : Real.log (X : ℝ) / Real.log (d.P_fn jL : ℝ) ≤
        (Real.log (X : ℝ)) ^ ((1 : ℝ) / 10) := by
      calc
        Real.log (X : ℝ) / Real.log (d.P_fn jL : ℝ)
          ≤ Real.log (X : ℝ) / (Real.log (X : ℝ)) ^ ((9 : ℝ) / 10) :=
            div_le_div_of_nonneg_left hlogX_pos.le (by positivity) hlogP_ge
        _ = (Real.log (X : ℝ)) ^ ((1 : ℝ) / 10) := by
            have h1 : Real.log (X : ℝ) / (Real.log (X : ℝ)) ^ ((9 : ℝ) / 10) =
                (Real.log (X : ℝ)) ^ ((1 : ℝ) - (9 : ℝ) / 10) := by
              rw [Real.rpow_sub hlogX_pos, Real.rpow_one]
            rw [h1]; congr 1; norm_num
    have hge1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 10) :=
      Real.one_le_rpow (by linarith [d.hlogX16]) (by norm_num)
    linarith
  have h2J_le : (2 : ℝ) ^ d.J ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 100) := by
    have hJ_le : (d.J : ℝ) ≤ (1 / 100 : ℝ) * Real.log (Real.log (X : ℝ)) := by
      have hJ_ge1 : (1 : ℝ) ≤ (d.J : ℝ) := by exact_mod_cast (show 1 ≤ d.J by have := d.hJ2; omega)
      have hJ_le_sq : (d.J : ℝ) ≤ (d.J : ℝ) ^ 2 := by nlinarith only [hJ_ge1]
      nlinarith only [d.hJ_loglog, hC100, hJ_le_sq]
    have hlog_le : Real.log ((2 : ℝ) ^ d.J) ≤ (1 / 100 : ℝ) * Real.log (Real.log (X : ℝ)) := by
      rw [Real.log_pow]; nlinarith only [hJ_le, log_two_le_one]
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log (by positivity)] at hexp
    rwa [Real.rpow_def_of_pos hlogX_pos, mul_comm]
  have hgapL_ge : αTop / (Real.log (X : ℝ)) ^ ((1 : ℝ) / 100) ≤ d.gap_fn jL := by
    have hgap_eq : d.gap_fn jL = αTop / (2 : ℝ) ^ d.J := by
      dsimp [LogLadderCtx.gap_fn, jL]
      rw [ite_eq_left (by have := d.hJ2; omega)]
      unfold towerGap
      congr 2
      have := d.hJ2; omega
    rw [hgap_eq]
    exact div_le_div_of_nonneg_left hα0.le (by positivity) h2J_le
  have harg_ge : 4 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 10) ≤
      (d.gap_fn jL / 4) * Real.log (d.P_fn jL : ℝ) := by
    calc
      4 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 10)
        ≤ ((αTop / 4) * (Real.log (X : ℝ)) ^ ((79 : ℝ) / 100)) *
            (Real.log (X : ℝ)) ^ ((1 : ℝ) / 10) := by
          have h1 := mul_le_mul_of_nonneg_left d.hpow79 (show (0 : ℝ) ≤ αTop / 4 by positivity)
          have h2 : (αTop / 4) * (16 / αTop) = 4 := by field_simp; norm_num
          have h3 : (4 : ℝ) ≤ (αTop / 4) * (Real.log (X : ℝ)) ^ ((79 : ℝ) / 100) := by linarith
          exact mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = (αTop / (Real.log (X : ℝ)) ^ ((1 : ℝ) / 100) / 4) *
            (Real.log (X : ℝ)) ^ ((9 : ℝ) / 10) := by
          have hsub : (Real.log (X : ℝ)) ^ ((79 : ℝ) / 100) * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 10) =
              (Real.log (X : ℝ)) ^ ((9 : ℝ) / 10) / (Real.log (X : ℝ)) ^ ((1 : ℝ) / 100) := by
            rw [← Real.rpow_add hlogX_pos, ← Real.rpow_sub hlogX_pos]; congr 1; norm_num
          rw [mul_assoc, hsub]; ring
      _ ≤ (d.gap_fn jL / 4) * Real.log (d.P_fn jL : ℝ) := by
          have : 0 ≤ d.gap_fn jL := (d.gap_pos_le jL).1.le
          gcongr
  have hPpos : (0 : ℝ) < (d.P_fn jL : ℝ) := by
    exact_mod_cast (show 0 < d.P_fn jL by have := (d.P_bds jL).1; omega)
  have hH_ge : 2 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 10) ≤ (d.H_fn jL : ℝ) := by
    have hH := (d.H_bounds jL).1
    have hexp : 4 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 10) ≤ (d.P_fn jL : ℝ) ^ (d.gap_fn jL / 4) := by
      rw [Real.rpow_def_of_pos hPpos]
      have hlin := Real.add_one_le_exp (4 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 10))
      have hmono : Real.exp (4 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 10)) ≤
          Real.exp (Real.log (d.P_fn jL : ℝ) * (d.gap_fn jL / 4)) :=
        Real.exp_le_exp.mpr (by linarith [harg_ge])
      linarith
    linarith
  exact_mod_cast (hk_le.trans hH_ge)

private lemma LogLadderCtx.bounds_top_slice {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) :
    d.toScaleLadder.sliceFactor d.toScaleLadder.jLast ≤ (X : ℝ) ^ (αTop / 2) := by
  have hα0 := d.hα0
  have hX_pos := d.hX_pos
  have hX_gt1 := d.hX_gt1
  let jL : Fin d.J := ⟨d.J - 1, by have := d.hJ2; omega⟩
  have hjL : d.toScaleLadder.jLast = jL := Fin.ext rfl
  dsimp only [ScaleLadder.sliceFactor]
  rw [hjL]
  change (d.H_fn jL : ℝ) * (Real.log (d.Q_fn jL : ℝ) + 1) ≤ (X : ℝ) ^ (αTop / 2)
  have hPpos : (0 : ℝ) < (d.P_fn jL : ℝ) := by
    exact_mod_cast (show 0 < d.P_fn jL by have := (d.P_bds jL).1; omega)
  have hPge1 : (1 : ℝ) ≤ (d.P_fn jL : ℝ) := by
    exact_mod_cast (show 1 ≤ d.P_fn jL by have := (d.P_bds jL).1; omega)
  have hH_le : (d.H_fn jL : ℝ) ≤ (X : ℝ) ^ (αTop / 4) := by
    calc
      (d.H_fn jL : ℝ) ≤ (d.P_fn jL : ℝ) ^ (d.gap_fn jL / 4) := (d.H_bounds jL).2.1
      _ ≤ (d.P_fn jL : ℝ) ^ (αTop / 4) :=
          Real.rpow_le_rpow_of_exponent_le hPge1 (by linarith [(d.gap_pos_le jL).2])
      _ ≤ ((X : ℝ) ^ (ε / 8)) ^ (αTop / 4) :=
          Real.rpow_le_rpow hPpos.le
            ((by exact_mod_cast (d.PQ_lt jL).le : (d.P_fn jL : ℝ) ≤ (d.Q_fn jL : ℝ)).trans (d.Q_top jL))
            (by positivity)
      _ = (X : ℝ) ^ ((ε / 8) * (αTop / 4)) := (Real.rpow_mul hX_pos.le _ _).symm
      _ ≤ (X : ℝ) ^ (αTop / 4) :=
          Real.rpow_le_rpow_of_exponent_le hX_gt1.le (by nlinarith only [d.hε0, d.hε1, hα0])
  have hlogQ_le : Real.log (d.Q_fn jL : ℝ) + 1 ≤ (X : ℝ) ^ (αTop / 4) := by
    have h1 : Real.log (d.Q_fn jL : ℝ) ≤ Real.log (X : ℝ) := by
      have h := (d.Q_bds jL).2.2
      rw [d.hU_last] at h
      have hmin : min (ε / 8) (αTop / 4) ≤ ε / 8 := min_le_left _ _
      nlinarith only [h, hmin, d.hε0, d.hε1, d.hlogX_pos]
    have hlogX_le : Real.log (X : ℝ) + 1 ≤ (X : ℝ) ^ (αTop / 4) := by
      have h2 := log_le_self_of_pos (Real.rpow_pos_of_pos hX_pos (αTop / 8))
      rw [Real.log_rpow hX_pos] at h2
      have h3 : Real.log (X : ℝ) ≤ (8 / αTop) * (X : ℝ) ^ (αTop / 8) := by
        have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 8 / αTop by positivity)
        have hcancel : (8 / αTop) * ((αTop / 8) * Real.log (X : ℝ)) = Real.log (X : ℝ) := by
          field_simp
        linarith
      have hsq : (X : ℝ) ^ (αTop / 4) = (X : ℝ) ^ (αTop / 8) * (X : ℝ) ^ (αTop / 8) := by
        rw [← Real.rpow_add hX_pos]; congr 1; ring
      have hXp : (1 : ℝ) ≤ (X : ℝ) ^ (αTop / 8) := Real.one_le_rpow hX_gt1.le (by positivity)
      have hrew : 16 / αTop = 2 * (8 / αTop) := by ring
      have h8pos : (0 : ℝ) < 8 / αTop := by positivity
      nlinarith only [h3, hsq, d.hXa_big, hXp, hrew, h8pos]
    linarith
  have hprod_eq : (X : ℝ) ^ (αTop / 4) * (X : ℝ) ^ (αTop / 4) = (X : ℝ) ^ (αTop / 2) := by
    rw [← Real.rpow_add hX_pos]; congr 1; ring
  have hlogQ_nn : 0 ≤ Real.log (d.Q_fn jL : ℝ) + 1 := by
    have : 0 ≤ Real.log (d.Q_fn jL : ℝ) := Real.log_nonneg
      (by exact_mod_cast (show 1 ≤ d.Q_fn jL by have := (d.Q_bds jL).1; omega))
    linarith
  calc
    (d.H_fn jL : ℝ) * (Real.log (d.Q_fn jL : ℝ) + 1)
      ≤ (X : ℝ) ^ (αTop / 4) * (X : ℝ) ^ (αTop / 4) :=
        mul_le_mul hH_le hlogQ_le hlogQ_nn (by positivity)
    _ = (X : ℝ) ^ (αTop / 2) := hprod_eq

private lemma LogLadderCtx.bounds_Q_last_le {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) :
    (d.toScaleLadder.Q d.toScaleLadder.jLast : ℝ) ≤ (X : ℝ) ^ (αTop / 4) := by
  let jL : Fin d.J := ⟨d.J - 1, by have := d.hJ2; omega⟩
  have hjL : d.toScaleLadder.jLast = jL := Fin.ext rfl
  rw [hjL]
  change (d.Q_fn jL : ℝ) ≤ (X : ℝ) ^ (αTop / 4)
  have h1 : (d.Q_fn jL : ℝ) ≤ Real.exp (d.U_fin jL) := Nat.floor_le (Real.exp_pos _).le
  rw [d.hU_last] at h1
  have h2 : Real.exp (min (ε / 8) (αTop / 4) * Real.log (X : ℝ)) =
      (X : ℝ) ^ (min (ε / 8) (αTop / 4)) := by
    rw [Real.rpow_def_of_pos d.hX_pos]; ring_nf
  have h3 : (X : ℝ) ^ (min (ε / 8) (αTop / 4)) ≤ (X : ℝ) ^ (αTop / 4) :=
    Real.rpow_le_rpow_of_exponent_le d.hX_gt1.le (min_le_right _ _)
  linarith

private lemma LogLadderCtx.stepKMaxQ_add_one_le_U {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) (hj : 0 < j.val) :
    ((d.toScaleLadder.stepKMaxQ j hj + 1 : ℕ) : ℝ) ≤ d.U_fin j := by
  dsimp only [ScaleLadder.stepKMaxQ, LogLadderCtx.toScaleLadder]
  let j' : Fin d.J := ⟨j.val - 1, by omega⟩
  have hlogP'_ge2 : (2 : ℝ) ≤ Real.log (d.P_fn j' : ℝ) := by
    linarith [(d.P_bds j').2.1, d.L_ge100 j']
  have hU_ge100 : (100 : ℝ) ≤ d.U_fin j := by linarith [d.L_ge100 j, d.U_ge_L_add2 j]
  have hlogQ_nn : 0 ≤ Real.log (d.Q_fn j : ℝ) := by linarith [(d.Q_bds j).2.1]
  have hfl : (⌊Real.log (d.Q_fn j : ℝ) / Real.log (d.P_fn j' : ℝ)⌋₊ : ℝ) ≤
      Real.log (d.Q_fn j : ℝ) / Real.log (d.P_fn j' : ℝ) :=
    Nat.floor_le (div_nonneg hlogQ_nn (by linarith))
  have hdiv : Real.log (d.Q_fn j : ℝ) / Real.log (d.P_fn j' : ℝ) ≤ d.U_fin j / 2 :=
    div_le_div₀ (by linarith) (d.Q_bds j).2.2 (by norm_num) hlogP'_ge2
  push_cast
  linarith

private lemma LogLadderCtx.log_U_le_gap_L_prev {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) (hj : 0 < j.val) :
    let j' : Fin d.J := ⟨j.val - 1, by omega⟩
    Real.log (d.U_fin j) + 1 ≤ (d.gap_fn j / 4) * d.L_fin j' := by
  dsimp only
  obtain ⟨hC100, _, hCrho, _, _⟩ := towerC0_bounds d.hα0 d.hα1 d.hρ0 d.hC_M
  let C0 := towerC0 αTop ρ C_M
  change 100 ≤ C0 at hC100
  let j' : Fin d.J := ⟨j.val - 1, by omega⟩
  have hgap_eq : d.gap_fn j = towerGap αTop j'.val := by simp [LogLadderCtx.gap_fn, hj, j']
  have hU_pos : 0 < d.U_fin j := by linarith [d.L_ge100 j, d.U_ge_L_add2 j]
  by_cases hj_lt : j.val + 1 < d.J
  · have hj'_lt : j'.val + 1 < d.J := by dsimp [j']; have := j.isLt; omega
    have hU_eq : d.U_fin j = Real.exp (towerM ρ j.val) * d.L_fin j := by
      rw [(d.hLU_eq j hj_lt).2, (d.hLU_eq j hj_lt).1]; rfl
    have hL_pos : 0 < d.L_fin j := by linarith [d.L_ge100 j]
    have hL_le : d.L_fin j ≤ Real.exp ((d.gap_fn j / 32) * d.L_fin j') := by
      rw [hgap_eq]; exact (d.hstep j hj).2
    have hlogU : Real.log (d.U_fin j) ≤ towerM ρ j.val + (d.gap_fn j / 32) * d.L_fin j' := by
      rw [hU_eq, Real.log_mul (Real.exp_pos _).ne' hL_pos.ne', Real.log_exp]
      have hlogL := Real.log_le_log hL_pos hL_le
      rw [Real.log_exp] at hlogL
      linarith
    have hinv := towerL_inv d.hα0 d.hα1 d.hρ0 d.hC_M j'.val
    rw [← (d.hLU_eq j' hj'_lt).1, ← hgap_eq] at hinv
    have hM_le : towerM ρ j.val ≤ 2 * C0 * ((j'.val : ℝ) + 2) ^ 2 := by
      unfold towerM
      have hρ0 := d.hρ0
      have hj'_nn : (0 : ℝ) ≤ (j'.val : ℝ) := Nat.cast_nonneg _
      have hj_eq : (j.val : ℝ) = (j'.val : ℝ) + 1 := by
        have : j.val = j'.val + 1 := by dsimp [j']; omega
        exact_mod_cast this
      have hprod : ((j.val : ℝ) + 1) * ((j.val : ℝ) + 2) ≤ 2 * ((j'.val : ℝ) + 2) ^ 2 := by
        rw [hj_eq]; nlinarith only [hj'_nn]
      have h4rho : 4 / ρ ≤ C0 := by
        have hrew : 4 / ρ = (4 / 10 : ℝ) * (10 / ρ) := by ring
        have : 0 < 10 / ρ := by positivity
        linarith
      have h1 := mul_le_mul_of_nonneg_left hprod (show (0 : ℝ) ≤ 2 / ρ by positivity)
      have h2 := mul_le_mul_of_nonneg_right h4rho (sq_nonneg ((j'.val : ℝ) + 2))
      have hrew : (2 / ρ) * (2 * ((j'.val : ℝ) + 2) ^ 2) =
          (4 / ρ) * ((j'.val : ℝ) + 2) ^ 2 := by ring
      have hC_ge : (2 : ℝ) ≤ C0 * ((j'.val : ℝ) + 2) ^ 2 := by nlinarith only [hC100, hj'_nn]
      linarith
    have h1_le : (1 : ℝ) ≤ C0 * ((j'.val : ℝ) + 2) ^ 2 := by
      have : (0 : ℝ) ≤ (j'.val : ℝ) := Nat.cast_nonneg _
      nlinarith only [hC100, this]
    have hsc1 : (d.gap_fn j / 32) * d.L_fin j' = (1 / 32 : ℝ) * (d.gap_fn j * d.L_fin j') := by ring
    have hsc2 : (d.gap_fn j / 4) * d.L_fin j' = (1 / 4 : ℝ) * (d.gap_fn j * d.L_fin j') := by ring
    dsimp [C0] at hM_le h1_le
    linarith
  · have hjeq : j = ⟨d.J - 1, by have := d.hJ2; omega⟩ :=
      Fin.ext (by dsimp only; have := j.isLt; omega)
    have hU_le : d.U_fin j ≤ Real.log (X : ℝ) := by
      rw [hjeq, d.hU_last]
      have hmin : min (ε / 8) (αTop / 4) ≤ ε / 8 := min_le_left _ _
      nlinarith only [hmin, d.hε0, d.hε1, d.hlogX_pos]
    have hlogU : Real.log (d.U_fin j) ≤ Real.log (Real.log (X : ℝ)) :=
      Real.log_le_log hU_pos hU_le
    have hpow_le : (Real.log (X : ℝ)) ^ ((19 : ℝ) / 21) ≤
        Real.exp ((d.gap_fn j / 32) * d.L_fin j') := by
      have h1 : (Real.log (X : ℝ)) ^ ((19 : ℝ) / 21) ≤ d.L_fin j := by
        rw [hjeq]; exact d.hL_last_lo
      have h2 : d.L_fin j ≤ Real.exp ((d.gap_fn j / 32) * d.L_fin j') := by
        rw [hgap_eq]; exact (d.hstep j hj).2
      exact h1.trans h2
    have hlog_pow := Real.log_le_log (Real.rpow_pos_of_pos d.hlogX_pos _) hpow_le
    rw [Real.log_rpow d.hlogX_pos, Real.log_exp] at hlog_pow
    have hll_big : (400 : ℝ) ≤ Real.log (Real.log (X : ℝ)) := by
      have : 0 ≤ |Real.log (min (ε / 8) (αTop / 4) / 2)| := abs_nonneg _
      linarith [d.hloglog_big]
    have hsc : (d.gap_fn j / 4) * d.L_fin j' = 8 * ((d.gap_fn j / 32) * d.L_fin j') := by ring
    linarith

private lemma LogLadderCtx.bounds_step_kQ {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) (hj : 0 < j.val) :
    let j' : Fin d.J := ⟨j.val - 1, by omega⟩
    d.toScaleLadder.stepKMaxQ j hj ≤ d.toScaleLadder.H j' := by
  dsimp only
  let j' : Fin d.J := ⟨j.val - 1, by omega⟩
  have hgap_eq : d.gap_fn j = towerGap αTop j'.val := by simp [LogLadderCtx.gap_fn, hj, j']
  have hgap_prev : d.gap_fn j' = 2 * d.gap_fn j := by
    rw [hgap_eq]
    dsimp [LogLadderCtx.gap_fn, j']
    split_ifs with h0
    · unfold towerGap
      have hsub : j.val - 1 - 1 + 2 = j.val := by omega
      have hadd : j.val - 1 + 2 = j.val + 1 := by omega
      rw [hsub, hadd, pow_succ]; field_simp
    · have h0' : j.val - 1 = 0 := by omega
      rw [h0']; unfold towerGap; norm_num; ring
  have hk_le_U : (d.toScaleLadder.stepKMaxQ j hj : ℝ) ≤ d.U_fin j := by
    have h := d.stepKMaxQ_add_one_le_U j hj
    push_cast at h
    linarith
  have hlogU := d.log_U_le_gap_L_prev j hj
  have hlogP'_lo : (1 / 2 : ℝ) * d.L_fin j' ≤ Real.log (d.P_fn j' : ℝ) := by
    linarith [(d.P_bds j').2.1, d.L_ge100 j']
  have hg_pos : 0 < d.gap_fn j := (d.gap_pos_le j).1
  have h1 : Real.log (d.U_fin j) + 1 ≤ (d.gap_fn j' / 4) * Real.log (d.P_fn j' : ℝ) := by
    rw [hgap_prev]
    have hmul := mul_le_mul_of_nonneg_left hlogP'_lo
      (show (0 : ℝ) ≤ 2 * d.gap_fn j / 4 by positivity)
    have hrew : (2 * d.gap_fn j / 4) * ((1 / 2 : ℝ) * d.L_fin j') =
        (d.gap_fn j / 4) * d.L_fin j' := by ring
    linarith
  have hU_pos : 0 < d.U_fin j := by linarith [d.L_ge100 j, d.U_ge_L_add2 j]
  have hP'_pos : (0 : ℝ) < (d.P_fn j' : ℝ) := by
    exact_mod_cast (show 0 < d.P_fn j' by have := (d.P_bds j').1; omega)
  have hexp1 : Real.exp 1 * d.U_fin j ≤ (d.P_fn j' : ℝ) ^ (d.gap_fn j' / 4) := by
    have h := Real.exp_le_exp.mpr h1
    rw [Real.exp_add, Real.exp_log hU_pos, mul_comm (d.U_fin j)] at h
    rwa [Real.rpow_def_of_pos hP'_pos, mul_comm (Real.log _)]
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hU_le_H' : d.U_fin j ≤ (d.H_fn j' : ℝ) := by
    have hH' := (d.H_bounds j').1
    nlinarith only [hH', hexp1, he2, hU_pos]
  change d.toScaleLadder.stepKMaxQ j hj ≤ d.H_fn j'
  exact_mod_cast (hk_le_U.trans hU_le_H')

private lemma LogLadderCtx.bounds_step_log_kQ {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) (hj : 0 < j.val) :
    let j' : Fin d.J := ⟨j.val - 1, by omega⟩
    Real.log ((d.toScaleLadder.stepKMaxQ j hj + 1 : ℕ) : ℝ) ≤
      (d.toScaleLadder.α j - d.toScaleLadder.α j') * Real.log (d.toScaleLadder.P j' : ℝ) := by
  dsimp only
  let j' : Fin d.J := ⟨j.val - 1, by omega⟩
  have hα_diff : d.toScaleLadder.α j - d.toScaleLadder.α j' = d.gap_fn j := by
    dsimp [LogLadderCtx.toScaleLadder, LogLadderCtx.α_fn, LogLadderCtx.gap_fn, j']
    rw [ite_eq_left hj]
    have hsucc : j.val = (j.val - 1) + 1 := by omega
    conv_lhs => rw [hsucc]
    exact towerGap_eq_sub αTop (j.val - 1)
  rw [hα_diff]
  change Real.log ((d.toScaleLadder.stepKMaxQ j hj + 1 : ℕ) : ℝ) ≤
    d.gap_fn j * Real.log (d.P_fn j' : ℝ)
  have hk_pos : (0 : ℝ) < ((d.toScaleLadder.stepKMaxQ j hj + 1 : ℕ) : ℝ) := by positivity
  have hlog_k_le : Real.log ((d.toScaleLadder.stepKMaxQ j hj + 1 : ℕ) : ℝ) ≤
      Real.log (d.U_fin j) := Real.log_le_log hk_pos (d.stepKMaxQ_add_one_le_U j hj)
  have hlogU := d.log_U_le_gap_L_prev j hj
  have hlogP'_lo : (1 / 2 : ℝ) * d.L_fin j' ≤ Real.log (d.P_fn j' : ℝ) := by
    linarith [(d.P_bds j').2.1, d.L_ge100 j']
  have hg_pos : 0 < d.gap_fn j := (d.gap_pos_le j).1
  have hL'_pos : 0 < d.L_fin j' := by linarith [d.L_ge100 j']
  have hmul := mul_le_mul_of_nonneg_left hlogP'_lo hg_pos.le
  nlinarith only [hlog_k_le, hlogU, hmul, hg_pos, hL'_pos]

private lemma LogLadderCtx.bounds_step_boundQ {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) (hj : 0 < j.val) :
    let j' : Fin d.J := ⟨j.val - 1, by omega⟩
    (d.toScaleLadder.sliceFactor j) ^ 2 * (d.toScaleLadder.sliceFactor j') *
      ((d.toScaleLadder.stepKMaxQ j hj + 1 : ℕ) : ℝ) * (d.toScaleLadder.Q j' : ℝ) ^ 2 *
      (d.toScaleLadder.P j : ℝ) ^ (-(d.toScaleLadder.α j - d.toScaleLadder.α j')) ≤
      ρ / (2 : ℝ) ^ (j.val + 1) := by
  obtain ⟨hC100, hClog, hCrho, _, hClogrho⟩ := towerC0_bounds d.hα0 d.hα1 d.hρ0 d.hC_M
  let C0 := towerC0 αTop ρ C_M
  change 100 ≤ C0 at hC100
  dsimp only [ScaleLadder.sliceFactor]
  let j' : Fin d.J := ⟨j.val - 1, by omega⟩
  have hα_diff : d.toScaleLadder.α j - d.toScaleLadder.α j' = d.gap_fn j := by
    dsimp [LogLadderCtx.toScaleLadder, LogLadderCtx.α_fn, LogLadderCtx.gap_fn, j']
    rw [ite_eq_left hj]
    have hsucc : j.val = (j.val - 1) + 1 := by omega
    conv_lhs => rw [hsucc]
    exact towerGap_eq_sub αTop (j.val - 1)
  rw [hα_diff]
  change ((d.H_fn j : ℝ) * (Real.log (d.Q_fn j : ℝ) + 1)) ^ 2 *
      ((d.H_fn j' : ℝ) * (Real.log (d.Q_fn j' : ℝ) + 1)) *
      ((d.toScaleLadder.stepKMaxQ j hj + 1 : ℕ) : ℝ) * (d.Q_fn j' : ℝ) ^ 2 *
      (d.P_fn j : ℝ) ^ (-d.gap_fn j) ≤ ρ / (2 : ℝ) ^ (j.val + 1)
  have hα0 := d.hα0
  have hρ0 := d.hρ0
  have hgap_eq : d.gap_fn j = towerGap αTop j'.val := by simp [LogLadderCtx.gap_fn, hj, j']
  have hg_pos : 0 < d.gap_fn j := (d.gap_pos_le j).1
  have hPpos : (0 : ℝ) < (d.P_fn j : ℝ) := by
    exact_mod_cast (show 0 < d.P_fn j by have := (d.P_bds j).1; omega)
  have hlogP_lo : (1 / 2 : ℝ) * d.L_fin j ≤ Real.log (d.P_fn j : ℝ) := by
    linarith [(d.P_bds j).2.1, d.L_ge100 j]
  -- Factor 1: H_j^2 ≤ P_j^{g / 2}
  have hH_sq : (d.H_fn j : ℝ) ^ 2 ≤ (d.P_fn j : ℝ) ^ (d.gap_fn j / 2) := by
    calc
      (d.H_fn j : ℝ) ^ 2 ≤ ((d.P_fn j : ℝ) ^ (d.gap_fn j / 4)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (d.H_bounds j).2.1 2
      _ = (d.P_fn j : ℝ) ^ (d.gap_fn j / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hPpos.le]; congr 1; ring
  -- Factor 2: V j' * Q j'^2 ≤ Q j'^3 ≤ P_j^{g / 4}
  have hQ'_le : (d.Q_fn j' : ℝ) ≤ (d.P_fn j : ℝ) ^ (d.gap_fn j / 12) := by
    have hQpos : (0 : ℝ) < (d.Q_fn j' : ℝ) := by
      exact_mod_cast (show 0 < d.Q_fn j' by have := (d.Q_bds j').1; omega)
    have h1 := d.step_U_le_L j hj
    have h2 : d.U_fin j' ≤ (d.gap_fn j / 16) * d.L_fin j := by
      have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ d.gap_fn j / 16 by positivity)
      have hcancel : (d.gap_fn j / 16) * ((16 / d.gap_fn j) * d.U_fin j') = d.U_fin j' := by
        have := hg_pos.ne'; field_simp
      linarith
    have hlogP_34 : (3 / 4 : ℝ) * d.L_fin j ≤ Real.log (d.P_fn j : ℝ) := by
      linarith [(d.P_bds j).2.1, d.L_ge100 j]
    have hlog_le : Real.log (d.Q_fn j' : ℝ) ≤ (d.gap_fn j / 12) * Real.log (d.P_fn j : ℝ) := by
      have hlogQ := (d.Q_bds j').2.2
      have h1' := mul_le_mul_of_nonneg_left hlogP_34 (show (0 : ℝ) ≤ d.gap_fn j / 12 by positivity)
      have hrew : (d.gap_fn j / 12) * ((3 / 4 : ℝ) * d.L_fin j) =
          (d.gap_fn j / 16) * d.L_fin j := by ring
      linarith
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log hQpos] at hexp
    rwa [Real.rpow_def_of_pos hPpos, mul_comm]
  have hVQ'_sq : (d.H_fn j' : ℝ) * (Real.log (d.Q_fn j' : ℝ) + 1) * (d.Q_fn j' : ℝ) ^ 2 ≤
      (d.P_fn j : ℝ) ^ (d.gap_fn j / 4) := by
    have hQ'pos : (0 : ℝ) < (d.Q_fn j' : ℝ) := by
      exact_mod_cast (show 0 < d.Q_fn j' by have := (d.Q_bds j').1; omega)
    have hQ'ge1 : (1 : ℝ) ≤ (d.Q_fn j' : ℝ) := by
      exact_mod_cast (show 1 ≤ d.Q_fn j' by have := (d.Q_bds j').1; omega)
    have hP'pos : (0 : ℝ) < (d.P_fn j' : ℝ) := by
      exact_mod_cast (show 0 < d.P_fn j' by have := (d.P_bds j').1; omega)
    have hP'ge1 : (1 : ℝ) ≤ (d.P_fn j' : ℝ) := by
      exact_mod_cast (show 1 ≤ d.P_fn j' by have := (d.P_bds j').1; omega)
    have hH'_le : (d.H_fn j' : ℝ) ≤ (d.Q_fn j' : ℝ) ^ ((1 : ℝ) / 4) := by
      calc
        (d.H_fn j' : ℝ) ≤ (d.P_fn j' : ℝ) ^ (d.gap_fn j' / 4) := (d.H_bounds j').2.1
        _ ≤ (d.P_fn j' : ℝ) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow_of_exponent_le hP'ge1 (by linarith [(d.gap_pos_le j').2, d.hα1])
        _ ≤ (d.Q_fn j' : ℝ) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow hP'pos.le (by exact_mod_cast (d.PQ_lt j').le) (by norm_num)
    have hlogQ'_le : Real.log (d.Q_fn j' : ℝ) + 1 ≤ (d.Q_fn j' : ℝ) ^ ((1 : ℝ) / 2) := by
      have hlogQ'_ge100 : (100 : ℝ) ≤ Real.log (d.Q_fn j' : ℝ) := by
        linarith [(d.Q_bds j').2.1, d.U_ge_L_add2 j', d.L_ge100 j']
      have hQ'4_ge : (26 : ℝ) ≤ (d.Q_fn j' : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [Real.rpow_def_of_pos hQ'pos]
        have hlin := Real.add_one_le_exp (25 : ℝ)
        have hmono : Real.exp (25 : ℝ) ≤ Real.exp (Real.log (d.Q_fn j' : ℝ) * ((1 : ℝ) / 4)) :=
          Real.exp_le_exp.mpr (by linarith)
        linarith
      have hlog_le_4 : Real.log (d.Q_fn j' : ℝ) ≤ 4 * (d.Q_fn j' : ℝ) ^ ((1 : ℝ) / 4) := by
        have h := log_le_self_of_pos (Real.rpow_pos_of_pos hQ'pos ((1 : ℝ) / 4))
        rw [Real.log_rpow hQ'pos] at h
        linarith
      have hsq : (d.Q_fn j' : ℝ) ^ ((1 : ℝ) / 2) =
          (d.Q_fn j' : ℝ) ^ ((1 : ℝ) / 4) * (d.Q_fn j' : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_add hQ'pos]; congr 1; norm_num
      nlinarith only [hQ'4_ge, hlog_le_4, hsq]
    have hlogQ'_nn : 0 ≤ Real.log (d.Q_fn j' : ℝ) + 1 := by
      have : 0 ≤ Real.log (d.Q_fn j' : ℝ) := Real.log_nonneg hQ'ge1
      linarith
    have hV'_le : (d.H_fn j' : ℝ) * (Real.log (d.Q_fn j' : ℝ) + 1) ≤ (d.Q_fn j' : ℝ) := by
      calc
        (d.H_fn j' : ℝ) * (Real.log (d.Q_fn j' : ℝ) + 1)
          ≤ (d.Q_fn j' : ℝ) ^ ((1 : ℝ) / 4) * (d.Q_fn j' : ℝ) ^ ((1 : ℝ) / 2) :=
            mul_le_mul hH'_le hlogQ'_le hlogQ'_nn (by positivity)
        _ = (d.Q_fn j' : ℝ) ^ ((3 : ℝ) / 4) := by
            rw [← Real.rpow_add hQ'pos]; congr 1; norm_num
        _ ≤ (d.Q_fn j' : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hQ'ge1 (by norm_num)
        _ = (d.Q_fn j' : ℝ) := Real.rpow_one _
    calc
      (d.H_fn j' : ℝ) * (Real.log (d.Q_fn j' : ℝ) + 1) * (d.Q_fn j' : ℝ) ^ 2
        ≤ (d.Q_fn j' : ℝ) * (d.Q_fn j' : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hV'_le (sq_nonneg _)
      _ = (d.Q_fn j' : ℝ) ^ 3 := by ring
      _ ≤ ((d.P_fn j : ℝ) ^ (d.gap_fn j / 12)) ^ 3 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hQ'_le 3
      _ = (d.P_fn j : ℝ) ^ (d.gap_fn j / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hPpos.le]; congr 1; ring
  -- Factor 3: (log Q_j + 1)^2 * (stepKMaxQ + 1) ≤ (ρ / 2^(j + 1)) * P_j^{g / 4}
  have hlogQ_kQ :
      (Real.log (d.Q_fn j : ℝ) + 1) ^ 2 * ((d.toScaleLadder.stepKMaxQ j hj + 1 : ℕ) : ℝ) ≤
        (ρ / (2 : ℝ) ^ (j.val + 1)) * (d.P_fn j : ℝ) ^ (d.gap_fn j / 4) := by
    have hQpos : 0 < Real.log (d.Q_fn j : ℝ) + 1 := by
      have : 0 ≤ Real.log (d.Q_fn j : ℝ) := Real.log_nonneg
        (by exact_mod_cast (show 1 ≤ d.Q_fn j by have := (d.Q_bds j).1; omega))
      linarith
    have hkQ_le : ((d.toScaleLadder.stepKMaxQ j hj + 1 : ℕ) : ℝ) ≤
        2 * (Real.log (d.Q_fn j : ℝ) + 1) := by
      dsimp only [ScaleLadder.stepKMaxQ, LogLadderCtx.toScaleLadder]
      have hlogP'_ge1 : (1 : ℝ) ≤ Real.log (d.P_fn j' : ℝ) := by
        linarith [(d.P_bds j').2.1, d.L_ge100 j']
      have hlogQ_nn : 0 ≤ Real.log (d.Q_fn j : ℝ) := Real.log_nonneg
        (by exact_mod_cast (show 1 ≤ d.Q_fn j by have := (d.Q_bds j).1; omega))
      have hfl : (⌊Real.log (d.Q_fn j : ℝ) / Real.log (d.P_fn j' : ℝ)⌋₊ : ℝ) ≤
          Real.log (d.Q_fn j : ℝ) / Real.log (d.P_fn j' : ℝ) :=
        Nat.floor_le (div_nonneg hlogQ_nn (by linarith))
      have hdiv : Real.log (d.Q_fn j : ℝ) / Real.log (d.P_fn j' : ℝ) ≤ Real.log (d.Q_fn j : ℝ) :=
        div_le_self hlogQ_nn hlogP'_ge1
      push_cast
      linarith
    have hL_pos : 0 < d.L_fin j := by linarith [d.L_ge100 j]
    have hgapL : 10000 * C0 * ((j.val : ℝ) + 1) ^ 2 ≤ d.gap_fn j * d.L_fin j := d.gap_L_ge j
    have hlogL : Real.log (d.L_fin j) ≤ (d.gap_fn j / 100) * d.L_fin j := by
      have h1 := log_le_mul_add_log_inv hL_pos (show 0 < d.gap_fn j / 120 by positivity)
      have h2 : Real.log (1 / (d.gap_fn j / 120)) =
          Real.log 2 + Real.log (60 / αTop) + ((j'.val + 2 : ℕ) : ℝ) * Real.log 2 := by
        have heq : 1 / (d.gap_fn j / 120) = (2 * (60 / αTop)) * (2 : ℝ) ^ (j'.val + 2) := by
          rw [hgap_eq]; unfold towerGap; field_simp; ring
        rw [heq, Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have h3 : Real.log (60 / αTop) ≤ C0 :=
        (Real.log_le_log (by positivity) (by gcongr; norm_num)).trans hClog
      have hj'c : ((j'.val + 2 : ℕ) : ℝ) = (j.val : ℝ) + 1 := by
        have h1 : j'.val + 2 = j.val + 1 := by dsimp [j']; omega
        rw [h1]; push_cast; rfl
      have h4 : ((j'.val + 2 : ℕ) : ℝ) * Real.log 2 ≤ (j.val : ℝ) + 1 := by
        rw [hj'c]; nlinarith only [log_two_le_one]
      have hj_nn : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
      have h1le : (1 : ℝ) ≤ ((j.val : ℝ) + 1) ^ 2 := by nlinarith only [hj_nn]
      have hle_sq : (j.val : ℝ) + 1 ≤ ((j.val : ℝ) + 1) ^ 2 := by nlinarith only [hj_nn]
      have h5 : Real.log (1 / (d.gap_fn j / 120)) ≤ 2 * C0 * ((j.val : ℝ) + 1) ^ 2 := by
        rw [h2]; nlinarith only [hC100, h3, h4, h1le, hle_sq, log_two_le_one]
      have hsc1 : (d.gap_fn j / 120) * d.L_fin j = (1 / 120 : ℝ) * (d.gap_fn j * d.L_fin j) := by ring
      have hsc2 : (d.gap_fn j / 100) * d.L_fin j = (1 / 100 : ℝ) * (d.gap_fn j * d.L_fin j) := by ring
      have hsc3 : 10000 * C0 * ((j.val : ℝ) + 1) ^ 2 =
          5000 * (2 * C0 * ((j.val : ℝ) + 1) ^ 2) := by ring
      have hgl_nn : 0 ≤ d.gap_fn j * d.L_fin j := by positivity
      linarith
    have hlog_U : Real.log (Real.log (d.Q_fn j : ℝ) + 1) ≤ (d.gap_fn j / 40) * d.L_fin j := by
      have hsc_100 : (d.gap_fn j / 100) * d.L_fin j = (1 / 100 : ℝ) * (d.gap_fn j * d.L_fin j) := by
        ring
      have hsc_40 : (d.gap_fn j / 40) * d.L_fin j = (1 / 40 : ℝ) * (d.gap_fn j * d.L_fin j) := by ring
      by_cases hj_lt : j.val + 1 < d.J
      · have hU_le : Real.log (d.Q_fn j : ℝ) + 1 ≤ 2 * Real.exp (towerM ρ j.val) * d.L_fin j := by
          have h1 := (d.Q_bds j).2.2
          rw [(d.hLU_eq j hj_lt).2] at h1
          unfold towerU at h1
          rw [← (d.hLU_eq j hj_lt).1] at h1
          have h2 : (1 : ℝ) ≤ Real.exp (towerM ρ j.val) :=
            Real.one_le_exp (by unfold towerM; positivity)
          have h3 := d.L_ge100 j
          nlinarith only [h1, h2, h3]
        have hlog1 := Real.log_le_log hQpos hU_le
        rw [Real.log_mul (by positivity) hL_pos.ne',
          Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog1
        have hM_le : towerM ρ j.val ≤ 2 * C0 * ((j.val : ℝ) + 1) ^ 2 := by
          unfold towerM
          have hj_nn : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
          have hsq : ((j.val : ℝ) + 1) * ((j.val : ℝ) + 2) ≤ 2 * ((j.val : ℝ) + 1) ^ 2 := by
            nlinarith only [hj_nn]
          have h2rho : 4 / ρ ≤ C0 := by
            have hrew : 4 / ρ = (4 / 10 : ℝ) * (10 / ρ) := by ring
            have : 0 < 10 / ρ := by positivity
            linarith
          have h1 := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 2 / ρ by positivity)
          have h2 := mul_le_mul_of_nonneg_right h2rho (sq_nonneg ((j.val : ℝ) + 1))
          have hrew : (2 / ρ) * (2 * ((j.val : ℝ) + 1) ^ 2) =
              (4 / ρ) * ((j.val : ℝ) + 1) ^ 2 := by ring
          have hC_ge : (2 : ℝ) ≤ C0 * ((j.val : ℝ) + 1) ^ 2 := by nlinarith only [hC100, hj_nn]
          linarith
        have h1_le : (1 : ℝ) ≤ C0 * ((j.val : ℝ) + 1) ^ 2 := by
          have : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
          nlinarith only [hC100, this]
        linarith [log_two_le_one]
      · have hjeq : j = ⟨d.J - 1, by have := d.hJ2; omega⟩ :=
          Fin.ext (by dsimp only; have := j.isLt; omega)
        have hU_le : Real.log (d.Q_fn j : ℝ) + 1 ≤ 2 * (d.L_fin j) ^ 2 := by
          have h1 : Real.log (d.Q_fn j : ℝ) ≤ (ε / 8) * Real.log (X : ℝ) := by
            have h := (d.Q_bds j).2.2
            have hU : d.U_fin j = min (ε / 8) (αTop / 4) * Real.log (X : ℝ) := by rw [hjeq, d.hU_last]
            have hmin : min (ε / 8) (αTop / 4) ≤ ε / 8 := min_le_left _ _
            nlinarith only [h, hU, hmin, d.hlogX_pos]
          have hlogX_pos := d.hlogX_pos
          have hlogX_le : Real.log (X : ℝ) ≤ (d.L_fin j) ^ 2 := by
            have hr := Real.rpow_le_rpow (by positivity) d.hL_last_lo
              (show (0 : ℝ) ≤ 21 / 19 by norm_num)
            rw [← Real.rpow_mul hlogX_pos.le,
              show ((19 : ℝ) / 21) * (21 / 19) = 1 by norm_num, Real.rpow_one] at hr
            rw [← hjeq] at hr
            have hLge1 : (1 : ℝ) ≤ d.L_fin j := by linarith [d.L_ge100 j]
            have h2 : (d.L_fin j) ^ ((21 : ℝ) / 19) ≤ (d.L_fin j) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hLge1 (by norm_num)
            rw [Real.rpow_two] at h2
            exact hr.trans h2
          have hL100 := d.L_ge100 j
          have hε_le : (ε / 8) * Real.log (X : ℝ) ≤ Real.log (X : ℝ) := by
            nlinarith only [d.hε0, d.hε1, hlogX_pos]
          nlinarith only [h1, hlogX_le, hL100, hε_le]
        have hlog1 := Real.log_le_log hQpos hU_le
        rw [Real.log_mul (by norm_num) (sq_pos_of_pos hL_pos).ne', Real.log_pow] at hlog1
        have h1_le : (1 : ℝ) ≤ (1 / 1000 : ℝ) * (d.gap_fn j * d.L_fin j) := by
          have : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
          have hC_ge : (100 : ℝ) ≤ C0 * ((j.val : ℝ) + 1) ^ 2 := by nlinarith only [hC100, this]
          linarith
        push_cast at hlog1
        linarith [log_two_le_one]
    have hlog_ineq :
        Real.log (2 * (Real.log (d.Q_fn j : ℝ) + 1) ^ 3) ≤
          Real.log ((ρ / (2 : ℝ) ^ (j.val + 1)) * (d.P_fn j : ℝ) ^ (d.gap_fn j / 4)) := by
      rw [Real.log_mul (by norm_num) (pow_pos hQpos 3).ne', Real.log_pow,
        Real.log_mul (by positivity) (Real.rpow_pos_of_pos hPpos _).ne',
        Real.log_div hρ0.ne' (by positivity), Real.log_pow, Real.log_rpow hPpos]
      have hneg_rho : -C0 ≤ Real.log ρ := by
        have h := hClogrho
        rw [Real.log_div (by norm_num) hρ0.ne', Real.log_one, zero_sub] at h
        linarith
      have h2j : ((j.val : ℝ) + 1) * Real.log 2 ≤ (j.val : ℝ) + 1 := by
        nlinarith only [log_two_le_one]
      have hj_nn : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
      have h1le : (1 : ℝ) ≤ ((j.val : ℝ) + 1) ^ 2 := by nlinarith only [hj_nn]
      have hle_sq : (j.val : ℝ) + 1 ≤ ((j.val : ℝ) + 1) ^ 2 := by nlinarith only [hj_nn]
      have hpen : C0 + ((j.val : ℝ) + 1) + 1 ≤ 2 * C0 * ((j.val : ℝ) + 1) ^ 2 := by
        nlinarith only [hC100, h1le, hle_sq]
      have hlogP_hi : (d.gap_fn j / 8) * d.L_fin j ≤ (d.gap_fn j / 4) * Real.log (d.P_fn j : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hlogP_lo (show (0 : ℝ) ≤ d.gap_fn j / 4 by positivity)
        have hrew : (d.gap_fn j / 4) * ((1 / 2 : ℝ) * d.L_fin j) = (d.gap_fn j / 8) * d.L_fin j := by
          ring
        linarith
      have hsc_40 : (d.gap_fn j / 40) * d.L_fin j = (1 / 40 : ℝ) * (d.gap_fn j * d.L_fin j) := by ring
      have hsc_8 : (d.gap_fn j / 8) * d.L_fin j = (1 / 8 : ℝ) * (d.gap_fn j * d.L_fin j) := by ring
      have hsc_gap : 10000 * C0 * ((j.val : ℝ) + 1) ^ 2 =
          5000 * (2 * C0 * ((j.val : ℝ) + 1) ^ 2) := by ring
      push_cast
      linarith [log_two_le_one]
    have h2cube : 2 * (Real.log (d.Q_fn j : ℝ) + 1) ^ 3 ≤
        (ρ / (2 : ℝ) ^ (j.val + 1)) * (d.P_fn j : ℝ) ^ (d.gap_fn j / 4) := by
      have hexp := Real.exp_le_exp.mpr hlog_ineq
      rw [Real.exp_log (mul_pos (by norm_num) (pow_pos hQpos 3)),
        Real.exp_log (mul_pos (by positivity) (Real.rpow_pos_of_pos hPpos _))] at hexp
      exact hexp
    calc
      (Real.log (d.Q_fn j : ℝ) + 1) ^ 2 * ((d.toScaleLadder.stepKMaxQ j hj + 1 : ℕ) : ℝ)
        ≤ (Real.log (d.Q_fn j : ℝ) + 1) ^ 2 * (2 * (Real.log (d.Q_fn j : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hkQ_le (sq_nonneg _)
      _ = 2 * (Real.log (d.Q_fn j : ℝ) + 1) ^ 3 := by ring
      _ ≤ (ρ / (2 : ℝ) ^ (j.val + 1)) * (d.P_fn j : ℝ) ^ (d.gap_fn j / 4) := h2cube
  -- Combine all three factors
  have hrpow_eq1 :
      (d.P_fn j : ℝ) ^ (d.gap_fn j / 2) * (d.P_fn j : ℝ) ^ (d.gap_fn j / 4) *
        (d.P_fn j : ℝ) ^ (d.gap_fn j / 4) * (d.P_fn j : ℝ) ^ (-d.gap_fn j) = 1 := by
    rw [← Real.rpow_add hPpos, ← Real.rpow_add hPpos, ← Real.rpow_add hPpos]
    have hexp0 : d.gap_fn j / 2 + d.gap_fn j / 4 + d.gap_fn j / 4 + -d.gap_fn j = 0 := by ring
    rw [hexp0, Real.rpow_zero]
  have hrew :
      ((d.H_fn j : ℝ) * (Real.log (d.Q_fn j : ℝ) + 1)) ^ 2 *
        ((d.H_fn j' : ℝ) * (Real.log (d.Q_fn j' : ℝ) + 1)) *
        ((d.toScaleLadder.stepKMaxQ j hj + 1 : ℕ) : ℝ) * (d.Q_fn j' : ℝ) ^ 2 *
        (d.P_fn j : ℝ) ^ (-d.gap_fn j) =
      (d.H_fn j : ℝ) ^ 2 *
        ((Real.log (d.Q_fn j : ℝ) + 1) ^ 2 * ((d.toScaleLadder.stepKMaxQ j hj + 1 : ℕ) : ℝ)) *
        ((d.H_fn j' : ℝ) * (Real.log (d.Q_fn j' : ℝ) + 1) * (d.Q_fn j' : ℝ) ^ 2) *
        (d.P_fn j : ℝ) ^ (-d.gap_fn j) := by ring
  rw [hrew]
  calc
    (d.H_fn j : ℝ) ^ 2 *
        ((Real.log (d.Q_fn j : ℝ) + 1) ^ 2 * ((d.toScaleLadder.stepKMaxQ j hj + 1 : ℕ) : ℝ)) *
        ((d.H_fn j' : ℝ) * (Real.log (d.Q_fn j' : ℝ) + 1) * (d.Q_fn j' : ℝ) ^ 2) *
        (d.P_fn j : ℝ) ^ (-d.gap_fn j)
      ≤ (d.P_fn j : ℝ) ^ (d.gap_fn j / 2) *
          ((ρ / (2 : ℝ) ^ (j.val + 1)) * (d.P_fn j : ℝ) ^ (d.gap_fn j / 4)) *
          (d.P_fn j : ℝ) ^ (d.gap_fn j / 4) *
          (d.P_fn j : ℝ) ^ (-d.gap_fn j) := by
        have hnn1 : 0 ≤ (d.H_fn j' : ℝ) * (Real.log (d.Q_fn j' : ℝ) + 1) * (d.Q_fn j' : ℝ) ^ 2 := by
          have : 0 ≤ Real.log (d.Q_fn j' : ℝ) := Real.log_nonneg
            (by exact_mod_cast (show 1 ≤ d.Q_fn j' by have := (d.Q_bds j').1; omega))
          positivity
        gcongr
    _ = (ρ / (2 : ℝ) ^ (j.val + 1)) *
          ((d.P_fn j : ℝ) ^ (d.gap_fn j / 2) * (d.P_fn j : ℝ) ^ (d.gap_fn j / 4) *
            (d.P_fn j : ℝ) ^ (d.gap_fn j / 4) * (d.P_fn j : ℝ) ^ (-d.gap_fn j)) := by ring
    _ = ρ / (2 : ℝ) ^ (j.val + 1) := by rw [hrpow_eq1, mul_one]

open scoped Classical in
/-- Existence of a complete Matomäki–Radziwiłł prime-interval scale ladder satisfying all analytic
bounds `(L1)`–`(L4)` for sufficiently large `h` and `X ≥ X₀`. -/
theorem exists_scaleLadder {ε αTop ρ K_cut : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hα0 : 0 < αTop) (hα1 : αTop < 1 / 20)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 4)
    (hK : 1 ≤ K_cut) :
    ∃ h₀ : ℕ, 100 ≤ h₀ ∧ ∀ h ≥ h₀, ∃ X₀ : ℕ, ∀ X ≥ X₀,
      ∃ L : ScaleLadder X ε αTop, L.Bounds h ρ K_cut := by
  obtain ⟨C_M, hC_M, hMert⟩ := mertens_prime_recip_Ioc
  let Q0_target : ℕ := ⌊Real.exp (towerU αTop ρ C_M 0)⌋₊
  let h₀ : ℕ := max 100 ⌈K_cut * (Q0_target : ℝ)⌉₊
  refine ⟨h₀, le_max_left _ _, fun h hh ↦ ?_⟩
  have hlogX_top : Filter.Tendsto (fun X : ℕ ↦ Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglogX_top :
      Filter.Tendsto (fun X : ℕ ↦ Real.log (Real.log (X : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hlogX_top
  have hT_top :
      Filter.Tendsto (fun X : ℕ ↦ (Real.log (X : ℝ)) ^ ((19 : ℝ) / 20)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 19 / 20)).comp hlogX_top
  have hpow210_top :
      Filter.Tendsto (fun X : ℕ ↦ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 210)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 210)).comp hlogX_top
  have hpow20_top :
      Filter.Tendsto (fun X : ℕ ↦ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 20)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp hlogX_top
  have hpow79_top :
      Filter.Tendsto (fun X : ℕ ↦ (Real.log (X : ℝ)) ^ ((79 : ℝ) / 100)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 79 / 100)).comp hlogX_top
  have hXa_top :
      Filter.Tendsto (fun X : ℕ ↦ (X : ℝ) ^ (αTop / 8)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < αTop / 8)).comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ X : ℕ in Filter.atTop,
      16 ≤ Real.log (X : ℝ) ∧
      4 / min (ε / 8) (αTop / 4) ≤ Real.log (X : ℝ) ∧
      towerL αTop ρ C_M 1 + 1 ≤ (Real.log (X : ℝ)) ^ ((19 : ℝ) / 20) ∧
      2 ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 210) ∧
      2 / min (ε / 8) (αTop / 4) ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 20) ∧
      16 / αTop ≤ (Real.log (X : ℝ)) ^ ((79 : ℝ) / 100) ∧
      40 * (|Real.log (min (ε / 8) (αTop / 4) / 2)| + 10) ≤ Real.log (Real.log (X : ℝ)) ∧
      16 / αTop + 2 ≤ (X : ℝ) ^ (αTop / 8) := by
    filter_upwards
      [hlogX_top.eventually_ge_atTop 16,
       hlogX_top.eventually_ge_atTop (4 / min (ε / 8) (αTop / 4)),
       hT_top.eventually_ge_atTop (towerL αTop ρ C_M 1 + 1),
       hpow210_top.eventually_ge_atTop 2,
       hpow20_top.eventually_ge_atTop (2 / min (ε / 8) (αTop / 4)),
       hpow79_top.eventually_ge_atTop (16 / αTop),
       hloglogX_top.eventually_ge_atTop (40 * (|Real.log (min (ε / 8) (αTop / 4) / 2)| + 10)),
       hXa_top.eventually_ge_atTop (16 / αTop + 2)]
      with X h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X₀, hX₀⟩ := hev
  refine ⟨X₀, fun X hX ↦ ?_⟩
  obtain ⟨hlogX16, hlogX_top, hT_gt1, hpow210, hpow20, hpow79, hloglog_big, hXa_big⟩ := hX₀ X hX
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hX_gt1 : (1 : ℝ) < (X : ℝ) := by
    by_contra hle; push Not at hle
    have : Real.log (X : ℝ) ≤ 0 := Real.log_nonpos (Nat.cast_nonneg X) hle
    linarith
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  obtain ⟨J, hJ2, L_fin, U_fin, hLU_eq, hL_last_lo, hL_last_hi, hU_last, hstep, hJ_loglog⟩ :=
    exists_truncated_log_ladder (ε := ε) hα0 hα1 hρ0 hC_M (by linarith) (by linarith)
  let d : LogLadderCtx X ε αTop ρ C_M :=
    { hε0, hε1, hα0, hα1, hρ0, hρ1, hC_M, hlogX16, hlogX_top, hpow210, hpow20, hpow79,
      hloglog_big, hXa_big, hlogX_pos, hX_gt1, hX_pos, J, hJ2, L_fin, U_fin, hLU_eq,
      hL_last_lo, hL_last_hi, hU_last, hstep, hJ_loglog }
  refine ⟨d.toScaleLadder, ?_⟩
  have hS_ge : ∀ j : Fin d.J,
      (2 / ρ) * (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)) ≤ d.toScaleLadder.primeSum j :=
    fun j ↦ d.primeSum_ge hMert j
  refine
    { hQ0_le := ?_
      hP0_inv := ?_
      hH0_inv := ?_
      hL1_slice := d.bounds_L1_slice
      hS_pos := fun j ↦ by
        have h1 := hS_ge j
        have h2 : (0 : ℝ) < (2 / ρ) * (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)) := by positivity
        linarith
      hS_inv_sum := ?_
      hHP_inv_sum := ?_
      hstep_Q := fun j hj ↦ d.bounds_step_Q j hj
      hstep_k := fun j hj ↦ d.bounds_step_k j hj
      hstep_bound := fun j hj ↦ d.bounds_step_bound j hj
      htop_log := d.bounds_top_log
      htop_k := d.bounds_top_k
      htop_slice := d.bounds_top_slice
      hstep_kQ := fun j hj ↦ d.bounds_step_kQ j hj
      hstep_log_kQ := fun j hj ↦ d.bounds_step_log_kQ j hj
      hstep_boundQ := fun j hj ↦ d.bounds_step_boundQ j hj
      hQ_last_le := d.bounds_Q_last_le }
  · -- hQ0_le
    let j0 : Fin d.J := ⟨0, by have := d.hJ2; omega⟩
    have hQ0_eq : d.Q_fn j0 = Q0_target := by
      dsimp [LogLadderCtx.Q_fn, Q0_target]
      rw [(d.hLU_eq j0 (by dsimp [j0]; have := d.hJ2; omega)).2]
    change (d.Q_fn j0 : ℝ) ≤ (h : ℝ) / K_cut
    rw [hQ0_eq, le_div_iff₀ (by linarith)]
    have h1 : K_cut * (Q0_target : ℝ) ≤ (⌈K_cut * (Q0_target : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈K_cut * (Q0_target : ℝ)⌉₊ : ℝ) ≤ (h : ℝ) := by
      exact_mod_cast (le_max_right 100 _).trans hh
    linarith
  · -- hP0_inv
    let j0 : Fin d.J := ⟨0, by have := d.hJ2; omega⟩
    change 1 / (d.P_fn j0 : ℝ) ≤ ρ
    have hH := d.H_bounds j0
    have hP_ge : 1 / ρ ≤ (d.P_fn j0 : ℝ) := by
      have h1 : (0 : ℝ) < 1 / ρ := one_div_pos.mpr hρ0
      have hj0 : (j0.val : ℝ) = 0 := by simp [j0]
      rw [hj0] at hH
      have hrew : 4 / ρ * ((0 + 1 : ℝ) * (0 + 2)) = 8 * (1 / ρ) := by ring
      linarith
    have hP_pos : (0 : ℝ) < (d.P_fn j0 : ℝ) := by
      have : (0 : ℝ) < 1 / ρ := one_div_pos.mpr hρ0
      linarith
    rw [div_le_iff₀ hP_pos]
    have := mul_le_mul_of_nonneg_left hP_ge hρ0.le
    have hcancel : ρ * (1 / ρ) = 1 := by field_simp
    linarith
  · -- hH0_inv
    let j0 : Fin d.J := ⟨0, by have := d.hJ2; omega⟩
    change 1 / (d.H_fn j0 : ℝ) ≤ ρ
    have hH := d.H_bounds j0
    have hH_ge : 1 / ρ ≤ (d.H_fn j0 : ℝ) := by
      have h1 : (0 : ℝ) < 1 / ρ := one_div_pos.mpr hρ0
      have hj0 : (j0.val : ℝ) = 0 := by simp [j0]
      rw [hj0] at hH
      have hrew : 4 / ρ * ((0 + 1 : ℝ) * (0 + 2)) = 8 * (1 / ρ) := by ring
      linarith
    have hH_pos : (0 : ℝ) < (d.H_fn j0 : ℝ) := by
      have : (0 : ℝ) < 1 / ρ := one_div_pos.mpr hρ0
      linarith
    rw [div_le_iff₀ hH_pos]
    have := mul_le_mul_of_nonneg_left hH_ge hρ0.le
    have hcancel : ρ * (1 / ρ) = 1 := by field_simp
    linarith
  · -- hS_inv_sum
    have hterm : ∀ j : Fin d.J,
        1 / d.toScaleLadder.primeSum j ≤
          (ρ / 2) * (1 / (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2))) := by
      intro j
      have h1 := hS_ge j
      have h2 : (0 : ℝ) < (2 / ρ) * (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)) := by positivity
      calc
        1 / d.toScaleLadder.primeSum j
          ≤ 1 / ((2 / ρ) * (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2))) :=
            one_div_le_one_div_of_le h2 h1
        _ = (ρ / 2) * (1 / (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2))) := by field_simp
    calc
      ∑ j : Fin d.J, (1 / d.toScaleLadder.primeSum j)
        ≤ ∑ j : Fin d.J, (ρ / 2) * (1 / (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2))) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (ρ / 2) * ∑ j : Fin d.J, (1 / (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2))) :=
          (Finset.mul_sum ..).symm
      _ ≤ (ρ / 2) * 1 := mul_le_mul_of_nonneg_left (sum_fin_inv_mul_succ_le d.J) (by positivity)
      _ ≤ ρ := by linarith
  · -- hHP_inv_sum
    have hterm : ∀ j : Fin d.J,
        1 / (d.H_fn j : ℝ) + 1 / (d.P_fn j : ℝ) ≤
          (ρ / 2) * (1 / (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2))) := by
      intro j
      have hH := d.H_bounds j
      have hHpos : (0 : ℝ) < (d.H_fn j : ℝ) := by
        exact_mod_cast (show 0 < d.H_fn j by have : 1 ≤ d.H_fn j := d.toScaleLadder.hH_pos j; omega)
      have hinv_P : 1 / (d.P_fn j : ℝ) ≤ 1 / (d.H_fn j : ℝ) :=
        one_div_le_one_div_of_le hHpos hH.2.2.2
      have hinv_H : 1 / (d.H_fn j : ℝ) ≤
          (ρ / 4) * (1 / (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2))) := by
        have hpos : (0 : ℝ) < (4 / ρ) * (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)) := by positivity
        calc
          1 / (d.H_fn j : ℝ)
            ≤ 1 / ((4 / ρ) * (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2))) :=
              one_div_le_one_div_of_le hpos hH.2.2.1
          _ = (ρ / 4) * (1 / (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2))) := by field_simp
      linarith
    calc
      ∑ j : Fin d.J, (1 / (d.H_fn j : ℝ) + 1 / (d.P_fn j : ℝ))
        ≤ ∑ j : Fin d.J, (ρ / 2) * (1 / (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2))) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (ρ / 2) * ∑ j : Fin d.J, (1 / (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2))) :=
          (Finset.mul_sum ..).symm
      _ ≤ (ρ / 2) * 1 := mul_le_mul_of_nonneg_left (sum_fin_inv_mul_succ_le d.J) (by positivity)
      _ ≤ ρ := by linarith

end Ws54
end
end

/-! ### Upstream module `Erdos1201/Ws54RamareLadder.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-!
# WS54 Ramaré Ladder, `T`/`U` Integral Split, and Top-Scale `U` Cardinality Bound

This module implements the Matomäki–Radziwiłł Ramaré decoupling ladder across the prime
scale intervals `(L.P j, L.Q j]` (`j : Fin L.J`), proves the `L²` splitting bound
`integral_T_and_U_split` separating the small-polynomial sets `T_set` from the top-scale
exceptional set `U_set`, and establishes the discrete mean-value cardinality bound
`exceptional_set_U_card_bound` for 1-well-spaced subsets of `U_set`.
-/

section

open _root_.Finset

namespace Ws54

/- ### Section 1: Ramaré Slices, Prime Polynomials, and `T`/`U` Sets -/

/-- The logarithmic Ramaré slice index `⌊H_j * log q⌋₊` of `q` at scale `j`. -/
noncomputable def sliceIdx {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) (q : ℕ) : ℕ :=
  ⌊(L.H j : ℝ) * Real.log (q : ℝ)⌋₊

/-- The finite range of slice indices covering `(L.P j, L.Q j]`. -/
noncomputable def sliceRange {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) : Finset ℕ :=
  Finset.Icc ⌊(L.H j : ℝ) * Real.log (L.P j : ℝ)⌋₊ ⌊(L.H j : ℝ) * Real.log (L.Q j : ℝ)⌋₊

/-- The lower endpoint `q_v = max(P_j, exp(v / H_j))` of slice `v` at scale `j`. -/
noncomputable def sliceEndpoint {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) (v : ℕ) : ℝ :=
  max (L.P j : ℝ) (Real.exp ((v : ℝ) / (L.H j : ℝ)))

/-- The primes in `(L.P j, L.Q j]` belonging to Ramaré slice `v`. -/
noncomputable def primesInSlice {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) (v : ℕ) : Finset ℕ :=
  (Finset.Ioc (L.P j) (L.Q j)).filter (fun q ↦ q.Prime ∧ sliceIdx L j q = v)

/-- The prime Dirichlet polynomial `Q_{j,v}(t) = ∑_{q ∈ primesInSlice L j v} q^{-1 - it}`. -/
noncomputable def Q_poly {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) (v : ℕ) (t : ℝ) : ℂ :=
  ∑ q ∈ primesInSlice L j v, ((1 / (q : ℝ) : ℝ) : ℂ) *
    Complex.exp (-(t : ℂ) * Complex.I * (Real.log (q : ℝ) : ℂ))

/-- Smallness condition at scale `j`: every slice polynomial `Q_{j,v}(t)` satisfies
`‖Q_{j,v}(t)‖ ≤ q_v^{-α_j}`. -/
def IsSmallAtScale {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) (t : ℝ) : Prop :=
  ∀ v ∈ sliceRange L j, ‖Q_poly L j v t‖ ≤ (sliceEndpoint L j v) ^ (-(L.α j))

/-- The set `T_j ⊆ [T₁, Tmax]` where `j` is the first scale at which `IsSmallAtScale` holds. -/
def T_set {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (T₁ Tmax : ℝ) (j : Fin L.J) : Set ℝ :=
  {t ∈ Set.Icc T₁ Tmax | IsSmallAtScale L j t ∧ ∀ i : Fin L.J, i < j → ¬ IsSmallAtScale L i t}

/-- The exceptional set `U ⊆ [T₁, Tmax]` where `IsSmallAtScale` fails at every scale `j`. -/
def U_set {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (T₁ Tmax : ℝ) : Set ℝ :=
  {t ∈ Set.Icc T₁ Tmax | ∀ j : Fin L.J, ¬ IsSmallAtScale L j t}

/- ### Elementary Slice Bounds -/

private lemma log_P_gt_one {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop) (j : Fin L.J) :
    1 < Real.log (L.P j : ℝ) := by
  have hP4 : (4 : ℝ) ≤ (L.P j : ℝ) := by exact_mod_cast L.hP_ge j
  have hexp : Real.exp 1 < (L.P j : ℝ) := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hP4
  have hlog := Real.log_lt_log (Real.exp_pos 1) hexp
  rwa [Real.log_exp] at hlog

private lemma log_Q_gt_one {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop) (j : Fin L.J) :
    1 < Real.log (L.Q j : ℝ) := by
  have hPQ : (L.P j : ℝ) < (L.Q j : ℝ) := by exact_mod_cast L.hPQ j
  have hPpos : (0 : ℝ) < (L.P j : ℝ) := by
    have := L.hP_ge j; positivity
  exact (log_P_gt_one L j).trans (Real.log_lt_log hPpos hPQ)

private lemma sliceRange_card_le {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop) (j : Fin L.J) :
    ((sliceRange L j).card : ℝ) ≤ L.sliceFactor j := by
  have hH1 : (1 : ℝ) ≤ (L.H j : ℝ) := by exact_mod_cast L.hH_pos j
  have hlogQ_nn : 0 ≤ Real.log (L.Q j : ℝ) := by linarith [log_Q_gt_one L j]
  have hsub : sliceRange L j ⊆ Finset.Icc 0 ⌊(L.H j : ℝ) * Real.log (L.Q j : ℝ)⌋₊ :=
    Finset.Icc_subset_Icc (Nat.zero_le _) le_rfl
  have hcard_nat : (sliceRange L j).card ≤ ⌊(L.H j : ℝ) * Real.log (L.Q j : ℝ)⌋₊ + 1 := by
    have h1 := Finset.card_le_card hsub
    rw [Nat.card_Icc] at h1
    omega
  have hfl : (⌊(L.H j : ℝ) * Real.log (L.Q j : ℝ)⌋₊ : ℝ) ≤ (L.H j : ℝ) * Real.log (L.Q j : ℝ) :=
    Nat.floor_le (by positivity)
  have hcast : ((sliceRange L j).card : ℝ) ≤ (⌊(L.H j : ℝ) * Real.log (L.Q j : ℝ)⌋₊ : ℝ) + 1 := by
    exact_mod_cast hcard_nat
  unfold ScaleLadder.sliceFactor
  nlinarith

private lemma sliceEndpoint_bounds {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) {v : ℕ} (hv : v ∈ sliceRange L j) :
    (L.P j : ℝ) ≤ sliceEndpoint L j v ∧ sliceEndpoint L j v ≤ (L.Q j : ℝ) := by
  constructor
  · exact le_max_left _ _
  · refine max_le (by exact_mod_cast (L.hPQ j).le) ?_
    have hv_le : v ≤ ⌊(L.H j : ℝ) * Real.log (L.Q j : ℝ)⌋₊ := (Finset.mem_Icc.mp hv).2
    have hHpos : (0 : ℝ) < (L.H j : ℝ) := by exact_mod_cast L.hH_pos j
    have hlogQ_nn : 0 ≤ Real.log (L.Q j : ℝ) := by linarith [log_Q_gt_one L j]
    have hv_real : (v : ℝ) ≤ (L.H j : ℝ) * Real.log (L.Q j : ℝ) :=
      (Nat.cast_le.mpr hv_le).trans (Nat.floor_le (by positivity))
    have hdiv : (v : ℝ) / (L.H j : ℝ) ≤ Real.log (L.Q j : ℝ) := by
      rw [div_le_iff₀ hHpos]
      linarith
    have hQpos : (0 : ℝ) < (L.Q j : ℝ) := by
      exact_mod_cast (show 0 < L.Q j by have := L.hP_ge j; have := L.hPQ j; omega)
    calc
      Real.exp ((v : ℝ) / (L.H j : ℝ)) ≤ Real.exp (Real.log (L.Q j : ℝ)) :=
        Real.exp_le_exp.mpr hdiv
      _ = (L.Q j : ℝ) := Real.exp_log hQpos

private lemma sliceIdx_mem_sliceRange {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) {q : ℕ} (hq : q ∈ Finset.Ioc (L.P j) (L.Q j)) :
    sliceIdx L j q ∈ sliceRange L j := by
  have hmem := Finset.mem_Ioc.mp hq
  have hPpos : (0 : ℝ) < (L.P j : ℝ) := by
    exact_mod_cast (show 0 < L.P j by have := L.hP_ge j; omega)
  have hqpos : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast (show 0 < q by have := L.hP_ge j; have := hmem.1; omega)
  have hHnn : (0 : ℝ) ≤ (L.H j : ℝ) := Nat.cast_nonneg _
  refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
  · exact Nat.floor_le_floor (mul_le_mul_of_nonneg_left
      (Real.log_le_log hPpos (by exact_mod_cast hmem.1.le)) hHnn)
  · exact Nat.floor_le_floor (mul_le_mul_of_nonneg_left
      (Real.log_le_log hqpos (by exact_mod_cast hmem.2)) hHnn)

private lemma primesInSlice_bounds {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) {v q : ℕ} (hq : q ∈ primesInSlice L j v) :
    q.Prime ∧ L.P j < q ∧ q ≤ L.Q j ∧
      sliceEndpoint L j v ≤ (q : ℝ) ∧
      (q : ℝ) < sliceEndpoint L j v * Real.exp (1 / (L.H j : ℝ)) := by
  simp only [primesInSlice, Finset.mem_filter, Finset.mem_Ioc] at hq
  obtain ⟨⟨hPq, hqQ⟩, hprime, hv⟩ := hq
  have hHpos : (0 : ℝ) < (L.H j : ℝ) := by exact_mod_cast L.hH_pos j
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hprime.pos
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_le)
  have hv_le : (v : ℝ) ≤ (L.H j : ℝ) * Real.log (q : ℝ) := by
    rw [← hv]
    exact Nat.floor_le (by positivity)
  have hv_lt : (L.H j : ℝ) * Real.log (q : ℝ) < (v : ℝ) + 1 := by
    rw [← hv]
    exact Nat.lt_floor_add_one _
  have hexp_le : Real.exp ((v : ℝ) / (L.H j : ℝ)) ≤ (q : ℝ) := by
    have hdiv : (v : ℝ) / (L.H j : ℝ) ≤ Real.log (q : ℝ) := by
      rw [div_le_iff₀ hHpos]; linarith
    calc
      Real.exp ((v : ℝ) / (L.H j : ℝ)) ≤ Real.exp (Real.log (q : ℝ)) := Real.exp_le_exp.mpr hdiv
      _ = (q : ℝ) := Real.exp_log hqpos
  have hq_lt_exp : (q : ℝ) < Real.exp ((v : ℝ) / (L.H j : ℝ)) * Real.exp (1 / (L.H j : ℝ)) := by
    have hdiv : Real.log (q : ℝ) < (v : ℝ) / (L.H j : ℝ) + 1 / (L.H j : ℝ) := by
      rw [← add_div, lt_div_iff₀ hHpos]
      linarith
    calc
      (q : ℝ) = Real.exp (Real.log (q : ℝ)) := (Real.exp_log hqpos).symm
      _ < Real.exp ((v : ℝ) / (L.H j : ℝ) + 1 / (L.H j : ℝ)) := Real.exp_lt_exp.mpr hdiv
      _ = Real.exp ((v : ℝ) / (L.H j : ℝ)) * Real.exp (1 / (L.H j : ℝ)) := Real.exp_add _ _
  refine ⟨hprime, hPq, hqQ, max_le (by exact_mod_cast hPq.le) hexp_le, ?_⟩
  exact hq_lt_exp.trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

private lemma primesInSlice_biUnion {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop) (j : Fin L.J) :
    (sliceRange L j).biUnion (primesInSlice L j) =
      (Finset.Ioc (L.P j) (L.Q j)).filter Nat.Prime := by
  ext q
  simp only [Finset.mem_biUnion, primesInSlice, Finset.mem_filter]
  constructor
  · rintro ⟨_, _, hIoc, hprime, _⟩
    exact ⟨hIoc, hprime⟩
  · rintro ⟨hIoc, hprime⟩
    exact ⟨sliceIdx L j q, sliceIdx_mem_sliceRange L j hIoc, hIoc, hprime, rfl⟩

private lemma primesInSlice_pairwiseDisjoint {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) :
    (sliceRange L j : Set ℕ).PairwiseDisjoint (primesInSlice L j) := by
  intro v₁ _ v₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro q h1 h2
  simp only [primesInSlice, Finset.mem_filter] at h1 h2
  exact hne (h1.2.2.symm.trans h2.2.2)

private lemma sum_inv_primesInSlice_le_one {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) (v : ℕ) :
    ∑ q ∈ primesInSlice L j v, (1 : ℝ) / (q : ℝ) ≤ 1 := by
  let S := primesInSlice L j v
  let qv := sliceEndpoint L j v
  have hqv_ge4 : (4 : ℝ) ≤ qv := le_trans (by exact_mod_cast L.hP_ge j) (le_max_left _ _)
  have hexp_le : Real.exp (1 / (L.H j : ℝ)) ≤ Real.exp 1 := by
    refine Real.exp_le_exp.mpr ?_
    have hH1 : (1 : ℝ) ≤ (L.H j : ℝ) := by exact_mod_cast L.hH_pos j
    exact div_le_one_of_le₀ hH1 (by positivity)
  have hexp1_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  rcases lt_or_ge qv 8 with hlt8 | hge8
  · -- Small endpoint q_v < 8: all primes in S lie in {5, 7, 11, 13, 17, 19, 23}
    have hsub : S ⊆ ({5, 7, 11, 13, 17, 19, 23} : Finset ℕ) := by
      intro q hq
      obtain ⟨hprime, hPq, _, _, hq_lt⟩ := primesInSlice_bounds L j hq
      have hq5 : 5 ≤ q := by have := L.hP_ge j; omega
      have hq_lt24 : (q : ℝ) < 24 := by
        calc
          (q : ℝ) < qv * Real.exp (1 / (L.H j : ℝ)) := hq_lt
          _ ≤ qv * Real.exp 1 := mul_le_mul_of_nonneg_left hexp_le (by linarith)
          _ < 8 * 3 := mul_lt_mul hlt8 hexp1_lt3.le (Real.exp_pos 1) (by norm_num)
          _ = 24 := by norm_num
      have hq23 : q ≤ 23 := by
        have : q < 24 := by exact_mod_cast hq_lt24
        omega
      have : q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 := by
        have hmem : q ∈ Finset.Icc 5 23 := Finset.mem_Icc.mpr ⟨hq5, hq23⟩
        revert hprime
        fin_cases hmem <;> decide
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    calc
      ∑ q ∈ S, (1 : ℝ) / (q : ℝ)
        ≤ ∑ q ∈ ({5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (1 : ℝ) / (q : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ ≤ 1 := by norm_num
  · -- Large endpoint q_v ≥ 8: primes > 4 are odd, so {q - 1, q} are pairwise disjoint
    let M : ℕ := ⌊qv⌋₊
    let N : ℕ := ⌊qv * Real.exp 1⌋₊
    have hM8 : 8 ≤ M := Nat.le_floor hge8
    have hM2_ge6 : 6 ≤ M - 2 := by omega
    rcases lt_or_ge N (M - 2) with hNM | hMN
    · -- S is empty
      have hS_empty : S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro q hq
        obtain ⟨_, _, _, hqv_le, hq_lt⟩ := primesInSlice_bounds L j hq
        have hq_ge_M : M ≤ q := Nat.floor_le_of_le hqv_le
        have hq_le_N : q ≤ N := Nat.le_floor (hq_lt.le.trans
          (mul_le_mul_of_nonneg_left hexp_le (by linarith)))
        omega
      change ∑ q ∈ S, (1 : ℝ) / (q : ℝ) ≤ 1
      rw [hS_empty]
      simp
    · -- Map (q, true) ↦ q and (q, false) ↦ q - 1 into Finset.Ioc (M - 2) N
      have h2sum :
          2 * ∑ q ∈ S, (1 : ℝ) / (q : ℝ) ≤ ∑ n ∈ Finset.Ioc (M - 2) N, (1 : ℝ) / (n : ℝ) := by
        have hodd : ∀ q ∈ S, Odd q := by
          intro q hq
          obtain ⟨hprime, hPq, _, _, _⟩ := primesInSlice_bounds L j hq
          have hne2 : q ≠ 2 := by have := L.hP_ge j; omega
          exact hprime.odd_of_ne_two hne2
        have hpair_le :
            2 * ∑ q ∈ S, (1 : ℝ) / (q : ℝ) ≤
              ∑ q ∈ S, ((1 : ℝ) / ((q - 1 : ℕ) : ℝ) + (1 : ℝ) / (q : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun q hq ↦ ?_
          obtain ⟨hprime, _, _, _, _⟩ := primesInSlice_bounds L j hq
          have hqm1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by
            have := hprime.two_le; exact_mod_cast (show 0 < q - 1 by omega)
          have hle : (1 : ℝ) / (q : ℝ) ≤ (1 : ℝ) / ((q - 1 : ℕ) : ℝ) :=
            one_div_le_one_div_of_le hqm1_pos (by exact_mod_cast Nat.sub_le q 1)
          linarith
        have hdisj : Disjoint S (S.image (fun q ↦ q - 1)) := by
          rw [Finset.disjoint_left]
          intro x hxS hxImg
          rcases Finset.mem_image.mp hxImg with ⟨y, hyS, rfl⟩
          have hxo := hodd (y - 1) hxS
          have hyo := hodd y hyS
          obtain ⟨k, hk⟩ := hyo
          have : Even (y - 1) := ⟨k, by omega⟩
          exact (Nat.not_even_iff_odd.mpr hxo) this
        have hinj : Set.InjOn (fun q : ℕ ↦ q - 1) (S : Set ℕ) := by
          intro x hx y hy hxy
          have hx2 := (primesInSlice_bounds L j hx).1.two_le
          have hy2 := (primesInSlice_bounds L j hy).1.two_le
          dsimp only at hxy
          omega
        have hsum_union :
            ∑ q ∈ S, ((1 : ℝ) / ((q - 1 : ℕ) : ℝ) + (1 : ℝ) / (q : ℝ)) =
              ∑ n ∈ S ∪ S.image (fun q ↦ q - 1), (1 : ℝ) / (n : ℝ) := by
          rw [Finset.sum_union hdisj, Finset.sum_image (fun x hx y hy h ↦ hinj hx hy h),
            Finset.sum_add_distrib, add_comm]
        have hsub : S ∪ S.image (fun q ↦ q - 1) ⊆ Finset.Ioc (M - 2) N := by
          intro n hn
          rcases Finset.mem_union.mp hn with h1 | h2
          · obtain ⟨_, _, _, hqv_le, hq_lt⟩ := primesInSlice_bounds L j h1
            have hn_ge_M : M ≤ n := Nat.floor_le_of_le hqv_le
            have hn_le_N : n ≤ N := Nat.le_floor (hq_lt.le.trans
              (mul_le_mul_of_nonneg_left hexp_le (by linarith)))
            exact Finset.mem_Ioc.mpr ⟨by omega, hn_le_N⟩
          · rcases Finset.mem_image.mp h2 with ⟨q, hq, rfl⟩
            obtain ⟨_, _, _, hqv_le, hq_lt⟩ := primesInSlice_bounds L j hq
            have hq_ge_M : M ≤ q := Nat.floor_le_of_le hqv_le
            have hq_le_N : q ≤ N := Nat.le_floor (hq_lt.le.trans
              (mul_le_mul_of_nonneg_left hexp_le (by linarith)))
            exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
        calc
          2 * ∑ q ∈ S, (1 : ℝ) / (q : ℝ)
            ≤ ∑ n ∈ S ∪ S.image (fun q ↦ q - 1), (1 : ℝ) / (n : ℝ) := by
              rw [← hsum_union]; exact hpair_le
          _ ≤ ∑ n ∈ Finset.Ioc (M - 2) N, (1 : ℝ) / (n : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      have hharm := harmonic_Ioc_le (M - 2) N (by omega) hMN
      have hM2_pos : (0 : ℝ) < ((M - 2 : ℕ) : ℝ) := by positivity
      have hM2_ge : (5 / 8 : ℝ) * qv ≤ ((M - 2 : ℕ) : ℝ) := by
        have hlt : qv < (M : ℝ) + 1 := Nat.lt_floor_add_one qv
        have hcast : ((M - 2 : ℕ) : ℝ) = (M : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        linarith
      have hN_le : (N : ℝ) ≤ qv * Real.exp 1 := Nat.floor_le (by positivity)
      have hratio : (N : ℝ) / ((M - 2 : ℕ) : ℝ) ≤ (8 / 5 : ℝ) * Real.exp 1 := by
        calc
          (N : ℝ) / ((M - 2 : ℕ) : ℝ)
            ≤ (qv * Real.exp 1) / ((5 / 8 : ℝ) * qv) :=
              div_le_div₀ (by positivity) hN_le (by positivity) hM2_ge
          _ = (8 / 5 : ℝ) * Real.exp 1 := by field_simp [show qv ≠ 0 by linarith]
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      have hlog_le : Real.log ((N : ℝ) / ((M - 2 : ℕ) : ℝ)) ≤ 8 / 5 := by
        calc
          Real.log ((N : ℝ) / ((M - 2 : ℕ) : ℝ))
            ≤ Real.log ((8 / 5 : ℝ) * Real.exp 1) :=
              Real.log_le_log (div_pos hN_pos hM2_pos) hratio
          _ = Real.log (8 / 5 : ℝ) + 1 := by
              rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
          _ ≤ ((8 / 5 : ℝ) - 1) + 1 := by
              linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 / 5 by norm_num)]
          _ = 8 / 5 := by ring
      have hinv_le : (1 : ℝ) / ((M - 2 : ℕ) : ℝ) ≤ 1 / 6 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hM2_ge6)
      linarith

/- ### Section 2: Measurability, Partition, and Integral Split -/

private lemma continuous_Q_poly {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) (v : ℕ) : Continuous (Q_poly L j v) := by
  unfold Q_poly
  refine continuous_finsetSum _ fun q _ ↦ ?_
  refine continuous_const.mul (Complex.continuous_exp.comp ?_)
  exact ((Complex.continuous_ofReal.neg.mul continuous_const).mul continuous_const)

private lemma measurableSet_isSmallAtScale {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) : MeasurableSet {t : ℝ | IsSmallAtScale L j t} := by
  have heq : {t : ℝ | IsSmallAtScale L j t} =
      ⋂ v ∈ sliceRange L j, {t : ℝ | ‖Q_poly L j v t‖ ≤ (sliceEndpoint L j v) ^ (-(L.α j))} := by
    ext t
    simp [IsSmallAtScale]
  rw [heq]
  refine Finset.measurableSet_biInter _ fun v _ ↦ ?_
  exact (isClosed_le (continuous_Q_poly L j v).norm continuous_const).measurableSet

private lemma T_set_measurable {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (T₁ Tmax : ℝ) (j : Fin L.J) : MeasurableSet (T_set L T₁ Tmax j) := by
  have heq : T_set L T₁ Tmax j =
      (Set.Icc T₁ Tmax ∩ {t : ℝ | IsSmallAtScale L j t}) ∩
        ⋂ i ∈ Finset.univ.filter (fun i : Fin L.J ↦ i < j), {t : ℝ | IsSmallAtScale L i t}ᶜ := by
    ext t
    simp only [T_set, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.mem_compl_iff]
    tauto
  rw [heq]
  refine (measurableSet_Icc.inter (measurableSet_isSmallAtScale L j)).inter ?_
  exact Finset.measurableSet_biInter _ fun i _ ↦ (measurableSet_isSmallAtScale L i).compl

/-- Measurability of the top-scale exceptional set `U_set L T₁ Tmax`. -/
theorem U_set_measurable {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop) (T₁ Tmax : ℝ) :
    MeasurableSet (U_set L T₁ Tmax) := by
  have heq : U_set L T₁ Tmax =
      Set.Icc T₁ Tmax ∩ ⋂ j : Fin L.J, {t : ℝ | IsSmallAtScale L j t}ᶜ := by
    ext t
    simp [U_set]
  rw [heq]
  exact measurableSet_Icc.inter (MeasurableSet.iInter fun j ↦ (measurableSet_isSmallAtScale L j).compl)

/-- `U_set L T₁ Tmax` is contained in `[T₁, Tmax]`. -/
theorem U_set_subset {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop) (T₁ Tmax : ℝ) :
    U_set L T₁ Tmax ⊆ Set.Icc T₁ Tmax :=
  fun _ ht ↦ ht.1

private lemma Icc_eq_union_T_U {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop) (T₁ Tmax : ℝ) :
    Set.Icc T₁ Tmax = (⋃ j : Fin L.J, T_set L T₁ Tmax j) ∪ U_set L T₁ Tmax := by
  open scoped Classical in
  ext t
  simp only [Set.mem_union, Set.mem_iUnion]
  constructor
  · intro ht
    by_cases h : ∃ j : Fin L.J, IsSmallAtScale L j t
    · left
      let S := Finset.univ.filter fun j : Fin L.J ↦ IsSmallAtScale L j t
      have hS : S.Nonempty := by
        obtain ⟨j, hj⟩ := h
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      let j₀ := S.min' hS
      have hj₀_mem := Finset.mem_filter.mp (S.min'_mem hS)
      refine ⟨j₀, ht, hj₀_mem.2, fun i hi hsm ↦ ?_⟩
      have hi_mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsm⟩
      exact not_lt.mpr (S.min'_le i hi_mem) hi
    · right
      push Not at h
      exact ⟨ht, h⟩
  · rintro (⟨j, hj⟩ | hu)
    · exact hj.1
    · exact hu.1

private lemma integral_Icc_split_T_U {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    {T₁ Tmax : ℝ} (hT : T₁ ≤ Tmax) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ t in T₁..Tmax, f t =
      (∑ j : Fin L.J, ∫ t in T_set L T₁ Tmax j, f t) + ∫ t in U_set L T₁ Tmax, f t := by
  rw [intervalIntegral.integral_of_le hT, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
    Icc_eq_union_T_U L T₁ Tmax]
  have hint_Icc : MeasureTheory.IntegrableOn f (Set.Icc T₁ Tmax) MeasureTheory.volume :=
    hf.integrableOn_Icc
  have hint_T : ∀ j : Fin L.J,
      MeasureTheory.IntegrableOn f (T_set L T₁ Tmax j) MeasureTheory.volume :=
    fun j ↦ hint_Icc.mono_set (fun _ ht ↦ ht.1)
  have hint_U : MeasureTheory.IntegrableOn f (U_set L T₁ Tmax) MeasureTheory.volume :=
    hint_Icc.mono_set (U_set_subset L T₁ Tmax)
  have hint_unionT :
      MeasureTheory.IntegrableOn f (⋃ j : Fin L.J, T_set L T₁ Tmax j) MeasureTheory.volume := by
    have heq : (⋃ j : Fin L.J, T_set L T₁ Tmax j) = ⋃ j ∈ (Finset.univ : Finset (Fin L.J)),
        T_set L T₁ Tmax j := by simp
    rw [heq]
    exact MeasureTheory.integrableOn_finset_iUnion.mpr fun j _ ↦ hint_T j
  have hdisj_TU : Disjoint (⋃ j : Fin L.J, T_set L T₁ Tmax j) (U_set L T₁ Tmax) := by
    rw [Set.disjoint_left]
    intro t hTmem hUmem
    rcases Set.mem_iUnion.mp hTmem with ⟨j, hj⟩
    exact hUmem.2 j hj.2.1
  rw [MeasureTheory.setIntegral_union hdisj_TU (U_set_measurable L T₁ Tmax) hint_unionT hint_U]
  congr 1
  have hdisj_T :
      ((Finset.univ : Finset (Fin L.J)) : Set (Fin L.J)).PairwiseDisjoint (T_set L T₁ Tmax) := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro t h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h2.2.2 j₁ hlt h1.2.1
    · exact h1.2.2 j₂ hgt h2.2.1
  have heq : (⋃ j : Fin L.J, T_set L T₁ Tmax j) =
      ⋃ j ∈ (Finset.univ : Finset (Fin L.J)), T_set L T₁ Tmax j := by simp
  rw [heq, MeasureTheory.integral_biUnion_finset Finset.univ
    (fun j _ ↦ T_set_measurable L T₁ Tmax j) hdisj_T (fun j _ ↦ hint_T j)]

/- ### Section 3: Ramaré Decoupling and Error Term `E_j` -/

private lemma exp_one_div_sub_one_le {H : ℕ} (hH : 1 ≤ H) :
    Real.exp (1 / (H : ℝ)) - 1 ≤ 2 / (H : ℝ) := by
  set x : ℝ := 1 / (H : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    exact div_le_one_of_le₀ hH1 (by positivity)
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (show 0 ≤ 1 - x by linarith) hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hconv
  have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hx2 : 2 / (H : ℝ) = 2 * x := by ring
  nlinarith

private lemma one_sub_inv_exp_one_div_le (H : ℕ) :
    1 - (Real.exp (1 / (H : ℝ)))⁻¹ ≤ 1 / (H : ℝ) := by
  rw [← Real.exp_neg]
  linarith [Real.add_one_le_exp (-(1 / (H : ℝ)))]

private lemma X_rpow_facts {X : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hX16 : 16 ≤ (X : ℝ) ^ (ε / 4)) :
    4 ≤ (X : ℝ) ^ (ε / 8) ∧
    256 ≤ (X : ℝ) ^ (ε / 2) ∧
    256 ≤ (X : ℝ) ∧
    256 ≤ (X : ℝ) ^ (1 - ε) ∧
    (X : ℝ) ^ (ε / 8) < (X : ℝ) ^ (1 - ε / 2) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    by_contra hle
    push Not at hle
    have hX0 : X = 0 := by
      have : (X : ℝ) ≤ 0 := hle
      exact_mod_cast (le_antisymm this (Nat.cast_nonneg X))
    subst hX0
    simp [Real.zero_rpow (show ε / 4 ≠ 0 by linarith)] at hX16
    linarith
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by
    have : 1 ≤ X := by
      by_contra hlt
      have : X = 0 := by omega
      subst this
      simp [Real.zero_rpow (show ε / 4 ≠ 0 by linarith)] at hX16
      linarith
    exact_mod_cast this
  have h8 : 4 ≤ (X : ℝ) ^ (ε / 8) := by
    have hsq : ((X : ℝ) ^ (ε / 8)) ^ 2 = (X : ℝ) ^ (ε / 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
      congr 1; ring
    nlinarith [Real.rpow_pos_of_pos hXpos (ε / 8)]
  have h2 : 256 ≤ (X : ℝ) ^ (ε / 2) := by
    have hsq : ((X : ℝ) ^ (ε / 4)) ^ 2 = (X : ℝ) ^ (ε / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
      congr 1; ring
    nlinarith
  have hX256 : 256 ≤ (X : ℝ) := by
    have h1 : (X : ℝ) ^ (ε / 2) ≤ (X : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    rw [Real.rpow_one] at h1
    linarith
  have h1e : 256 ≤ (X : ℝ) ^ (1 - ε) := by
    have h1 : (X : ℝ) ^ (ε / 2) ≤ (X : ℝ) ^ (1 - ε) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    linarith
  have hlt : (X : ℝ) ^ (ε / 8) < (X : ℝ) ^ (1 - ε / 2) :=
    Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
  exact ⟨h8, h2, hX256, h1e, hlt⟩

open scoped Classical in
/-- Restricted cofactors `b` at scale `j` and slice `v` after factoring out a prime `q ∈ (P_j, Q_j]`. -/
private noncomputable def bGood {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) (v : ℕ) : Finset ℕ :=
  (Finset.Ioc ⌊(X : ℝ) ^ (ε / 4) / sliceEndpoint L j v⌋₊
              ⌊(X : ℝ) ^ (ε / 2) / sliceEndpoint L j v⌋₊).filter fun b ↦
    (∀ i : Fin L.J, i ≠ j → ∃ q' : ℕ, q'.Prime ∧ L.P i < q' ∧ q' ≤ L.Q i ∧ q' ∣ b) ∧
    (∀ q' : ℕ, q'.Prime → L.P L.jZero < q' → ¬ (q' ^ 2 ∣ b))

/-- Number of distinct prime divisors of `b` in `(L.P j, L.Q j]`. -/
private def omegaAt {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop) (j : Fin L.J) (b : ℕ) : ℕ :=
  ((Finset.Ioc (L.P j) (L.Q j)).filter (fun q ↦ q.Prime ∧ q ∣ b)).card

open scoped Classical in
/-- Ramaré cofactor weight `r_{j,v}(m)`. -/
private noncomputable def rCoeff {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) (v : ℕ) (m : ℕ) : ℝ :=
  if (X : ℝ) / sliceEndpoint L j v ≤ (m : ℝ) ∧ (m : ℝ) ≤ 4 * (X : ℝ) / sliceEndpoint L j v then
    ∑ b ∈ (bGood L j v).filter (fun b ↦ b ∣ m ∧ (m / b).Prime),
      (1 : ℝ) / ((omegaAt L j b + 1 : ℕ) : ℝ)
  else 0

/-- Ramaré cofactor Dirichlet polynomial `R_{j,v}(t)`. -/
private noncomputable def R_poly {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) (v : ℕ) (t : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 (4 * X), ((rCoeff L j v m / (m : ℝ) : ℝ) : ℂ) *
    Complex.exp (-(t : ℂ) * Complex.I * (Real.log (m : ℝ) : ℂ))

/-- Decoupled approximation coefficient `cApprox L j n` of `∑_v Q_{j,v} R_{j,v}`. -/
private noncomputable def cApprox {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) (n : ℕ) : ℝ :=
  ∑ q ∈ (Finset.Ioc (L.P j) (L.Q j)).filter (fun q ↦ q.Prime ∧ q ∣ n),
    rCoeff L j (sliceIdx L j q) (n / q)

private lemma rCoeff_nonneg {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) (v m : ℕ) : 0 ≤ rCoeff L j v m := by
  unfold rCoeff
  split_ifs
  · exact Finset.sum_nonneg fun _ _ ↦ by positivity
  · exact le_rfl

private lemma rCoeff_ne_zero_bounds {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) (v m : ℕ) (hm : rCoeff L j v m ≠ 0) :
    (X : ℝ) / sliceEndpoint L j v ≤ (m : ℝ) ∧ (m : ℝ) ≤ 4 * (X : ℝ) / sliceEndpoint L j v := by
  unfold rCoeff at hm
  split_ifs at hm with h
  · exact h
  · exact absurd rfl hm

private lemma bGood_unique_factor {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hX16 : 16 ≤ (X : ℝ) ^ (ε / 4))
    (j : Fin L.J) {v : ℕ} (hv : v ∈ sliceRange L j) {m : ℕ}
    (hm_lo : (X : ℝ) / sliceEndpoint L j v ≤ (m : ℝ))
    (hm_hi : (m : ℝ) ≤ 4 * (X : ℝ) / sliceEndpoint L j v)
    {b₁ b₂ : ℕ} (hb₁ : b₁ ∈ bGood L j v) (hb₂ : b₂ ∈ bGood L j v)
    (hdvd₁ : b₁ ∣ m) (hdvd₂ : b₂ ∣ m) (hp₁ : (m / b₁).Prime) (hp₂ : (m / b₂).Prime) :
    b₁ = b₂ := by
  open scoped Classical in
  obtain ⟨_, _, hX256, h1e, _⟩ := X_rpow_facts hε0 hε1 hX16
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hqv_pos : (0 : ℝ) < sliceEndpoint L j v := by
    have := L.hP_ge j
    have := (sliceEndpoint_bounds L j hv).1
    linarith [show (4 : ℝ) ≤ (L.P j : ℝ) by exact_mod_cast L.hP_ge j]
  have hqv_ge4 : (4 : ℝ) ≤ sliceEndpoint L j v :=
    (by exact_mod_cast L.hP_ge j : (4 : ℝ) ≤ (L.P j : ℝ)).trans (sliceEndpoint_bounds L j hv).1
  by_cases hpeq : m / b₁ = m / b₂
  · have h1 : b₁ * (m / b₁) = m := Nat.mul_div_cancel' hdvd₁
    have h2 : b₂ * (m / b₂) = m := Nat.mul_div_cancel' hdvd₂
    rw [hpeq] at h1
    exact Nat.eq_of_mul_eq_mul_right hp₂.pos (h1.trans h2.symm)
  · exfalso
    have hcop : Nat.Coprime (m / b₁) (m / b₂) := (Nat.coprime_primes hp₁ hp₂).mpr hpeq
    have hprod_dvd : (m / b₁) * (m / b₂) ∣ m :=
      hcop.mul_dvd_of_dvd_of_dvd (Nat.div_dvd_of_dvd hdvd₁) (Nat.div_dvd_of_dvd hdvd₂)
    have hm_pos : 0 < m := by
      have h1 : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (div_pos hXpos hqv_pos) hm_lo
      exact_mod_cast h1
    have hprod_le : (((m / b₁ : ℕ) : ℝ)) * (((m / b₂ : ℕ) : ℝ)) ≤ (m : ℝ) := by
      exact_mod_cast Nat.le_of_dvd hm_pos hprod_dvd
    have hquot_ge : ∀ b ∈ bGood L j v, b ∣ m → (X : ℝ) ^ (1 - ε / 2) ≤ ((m / b : ℕ) : ℝ) := by
      intro b hb hdvd
      have hb_mem := Finset.mem_Ioc.mp (Finset.mem_filter.mp hb).1
      have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
      have hb_le : (b : ℝ) ≤ (X : ℝ) ^ (ε / 2) / sliceEndpoint L j v :=
        (Nat.cast_le.mpr hb_mem.2).trans (Nat.floor_le (by positivity))
      have hcast : ((m / b : ℕ) : ℝ) = (m : ℝ) / (b : ℝ) := by
        exact_mod_cast Nat.cast_div hdvd hb_pos.ne'
      rw [hcast]
      calc
        (X : ℝ) ^ (1 - ε / 2)
          = ((X : ℝ) / sliceEndpoint L j v) / ((X : ℝ) ^ (ε / 2) / sliceEndpoint L j v) := by
            rw [Real.rpow_sub hXpos, Real.rpow_one]
            field_simp [hqv_pos.ne']
        _ ≤ (m : ℝ) / (b : ℝ) := div_le_div₀ (by positivity) hm_lo hb_pos hb_le
    have h1 := hquot_ge b₁ hb₁ hdvd₁
    have h2 := hquot_ge b₂ hb₂ hdvd₂
    have hprod_ge : (X : ℝ) ^ (2 - ε) ≤ (((m / b₁ : ℕ) : ℝ)) * (((m / b₂ : ℕ) : ℝ)) := by
      have hmul : (X : ℝ) ^ (2 - ε) = (X : ℝ) ^ (1 - ε / 2) * (X : ℝ) ^ (1 - ε / 2) := by
        rw [← Real.rpow_add hXpos]; congr 1; ring
      rw [hmul]
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hm_le_X : (m : ℝ) ≤ (X : ℝ) := by
      calc
        (m : ℝ) ≤ 4 * (X : ℝ) / sliceEndpoint L j v := hm_hi
        _ ≤ 4 * (X : ℝ) / 4 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hqv_ge4
        _ = (X : ℝ) := by ring
    have hX_lt : (X : ℝ) < (X : ℝ) ^ (2 - ε) := by
      have hsplit : (X : ℝ) ^ (2 - ε) = (X : ℝ) ^ (1 - ε) * (X : ℝ) := by
        rw [← Real.rpow_add_one hXpos.ne']; congr 1; ring
      rw [hsplit]
      nlinarith
    linarith

private lemma rCoeff_le_one {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hX16 : 16 ≤ (X : ℝ) ^ (ε / 4))
    (j : Fin L.J) {v : ℕ} (hv : v ∈ sliceRange L j) (m : ℕ) :
    rCoeff L j v m ≤ 1 := by
  open scoped Classical in
  unfold rCoeff
  split_ifs with h
  · let F := (bGood L j v).filter (fun b ↦ b ∣ m ∧ (m / b).Prime)
    have hcard : F.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro b₁ hb₁ b₂ hb₂
      simp only [F, Finset.mem_filter] at hb₁ hb₂
      exact bGood_unique_factor L hε0 hε1 hX16 j hv h.1 h.2 hb₁.1 hb₂.1 hb₁.2.1 hb₂.2.1
        hb₁.2.2 hb₂.2.2
    calc
      ∑ b ∈ F, (1 : ℝ) / ((omegaAt L j b + 1 : ℕ) : ℝ)
        ≤ ∑ _b ∈ F, (1 : ℝ) := by
          refine Finset.sum_le_sum fun b _ ↦ ?_
          exact div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ omegaAt L j b + 1 by omega))
            (by positivity)
      _ = (F.card : ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast hcard
  · norm_num

private lemma sum_Q_mul_R_eq_dirPoly {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hX16 : 16 ≤ (X : ℝ) ^ (ε / 4))
    (j : Fin L.J) (t : ℝ) :
    ∑ v ∈ sliceRange L j, Q_poly L j v t * R_poly L j v t =
      dirPoly (fun n ↦ ((cApprox L j n / (n : ℝ) : ℝ) : ℂ)) (12 * X) t := by
  obtain ⟨h8, _, hX256, _, _⟩ := X_rpow_facts hε0 hε1 hX16
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have h1 :
      ∑ v ∈ sliceRange L j, Q_poly L j v t * R_poly L j v t =
        ∑ q ∈ (Finset.Ioc (L.P j) (L.Q j)).filter Nat.Prime,
          ((1 / (q : ℝ) : ℝ) : ℂ) *
            Complex.exp (-(t : ℂ) * Complex.I * (Real.log (q : ℝ) : ℂ)) *
            R_poly L j (sliceIdx L j q) t := by
    calc
      ∑ v ∈ sliceRange L j, Q_poly L j v t * R_poly L j v t
        = ∑ v ∈ sliceRange L j, ∑ q ∈ primesInSlice L j v,
            ((1 / (q : ℝ) : ℝ) : ℂ) *
              Complex.exp (-(t : ℂ) * Complex.I * (Real.log (q : ℝ) : ℂ)) *
              R_poly L j v t := by
            refine Finset.sum_congr rfl fun v _ ↦ by rw [Q_poly, Finset.sum_mul]
      _ = ∑ v ∈ sliceRange L j, ∑ q ∈ primesInSlice L j v,
            ((1 / (q : ℝ) : ℝ) : ℂ) *
              Complex.exp (-(t : ℂ) * Complex.I * (Real.log (q : ℝ) : ℂ)) *
              R_poly L j (sliceIdx L j q) t := by
            refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun q hq ↦ ?_
            rw [(Finset.mem_filter.mp hq).2.2]
      _ = ∑ q ∈ (sliceRange L j).biUnion (primesInSlice L j),
            ((1 / (q : ℝ) : ℝ) : ℂ) *
              Complex.exp (-(t : ℂ) * Complex.I * (Real.log (q : ℝ) : ℂ)) *
              R_poly L j (sliceIdx L j q) t :=
            (Finset.sum_biUnion (primesInSlice_pairwiseDisjoint L j)).symm
      _ = _ := by rw [primesInSlice_biUnion]
  rw [h1]
  -- Expand R_poly and reindex (q, m) ↔ (n = q * m, q)
  have h2 :
      ∀ q ∈ (Finset.Ioc (L.P j) (L.Q j)).filter Nat.Prime,
        ((1 / (q : ℝ) : ℝ) : ℂ) *
          Complex.exp (-(t : ℂ) * Complex.I * (Real.log (q : ℝ) : ℂ)) *
          R_poly L j (sliceIdx L j q) t =
        ∑ n ∈ Finset.Icc 1 (12 * X),
          if q ∣ n then
            ((rCoeff L j (sliceIdx L j q) (n / q) / (n : ℝ) : ℝ) : ℂ) *
              Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))
          else 0 := by
    intro q hq
    have hq_Ioc : q ∈ Finset.Ioc (L.P j) (L.Q j) := (Finset.mem_filter.mp hq).1
    have hq_prime : q.Prime := (Finset.mem_filter.mp hq).2
    have hq_slice : q ∈ primesInSlice L j (sliceIdx L j q) :=
      Finset.mem_filter.mpr ⟨hq_Ioc, hq_prime, rfl⟩
    obtain ⟨_, _, _, hqv_le, hq_lt⟩ := primesInSlice_bounds L j hq_slice
    have hv_mem : sliceIdx L j q ∈ sliceRange L j := sliceIdx_mem_sliceRange L j hq_Ioc
    have hqv_ge4 : (4 : ℝ) ≤ sliceEndpoint L j (sliceIdx L j q) :=
      (by exact_mod_cast L.hP_ge j : (4 : ℝ) ≤ (L.P j : ℝ)).trans
        (sliceEndpoint_bounds L j hv_mem).1
    have hqv_le_Q : sliceEndpoint L j (sliceIdx L j q) ≤ (X : ℝ) ^ (ε / 8) :=
      (sliceEndpoint_bounds L j hv_mem).2.trans (L.hQ_top j)
    have hexp_lt3 : Real.exp (1 / (L.H j : ℝ)) < 3 := by
      have hH1 : (1 : ℝ) ≤ (L.H j : ℝ) := by exact_mod_cast L.hH_pos j
      have h1 : Real.exp (1 / (L.H j : ℝ)) ≤ Real.exp 1 :=
        Real.exp_le_exp.mpr (div_le_one_of_le₀ hH1 (by positivity))
      linarith [Real.exp_one_lt_d9]
    rw [R_poly, Finset.mul_sum]
    open scoped Classical in
    have hLHS :
        ∑ m ∈ Finset.Icc 1 (4 * X),
          ((1 / (q : ℝ) : ℝ) : ℂ) *
            Complex.exp (-(t : ℂ) * Complex.I * (Real.log (q : ℝ) : ℂ)) *
            (((rCoeff L j (sliceIdx L j q) m / (m : ℝ) : ℝ) : ℂ) *
              Complex.exp (-(t : ℂ) * Complex.I * (Real.log (m : ℝ) : ℂ))) =
        ∑ m ∈ (Finset.Icc 1 (4 * X)).filter (fun m ↦ rCoeff L j (sliceIdx L j q) m ≠ 0),
          ((rCoeff L j (sliceIdx L j q) m / ((q * m : ℕ) : ℝ) : ℝ) : ℂ) *
            Complex.exp (-(t : ℂ) * Complex.I * (Real.log ((q * m : ℕ) : ℝ) : ℂ)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      by_cases hr : rCoeff L j (sliceIdx L j q) m = 0
      · simp [hr]
      · rw [ite_eq_left hr]
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
        have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_prime.pos
        have hlog : Real.log ((q * m : ℕ) : ℝ) = Real.log (q : ℝ) + Real.log (m : ℝ) := by
          rw [Nat.cast_mul, Real.log_mul hqpos.ne' hmpos.ne']
        have hcoeff : ((1 / (q : ℝ) : ℝ) : ℂ) * ((rCoeff L j (sliceIdx L j q) m / (m : ℝ) : ℝ) : ℂ) =
            ((rCoeff L j (sliceIdx L j q) m / ((q * m : ℕ) : ℝ) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul]
          congr 1
          rw [Nat.cast_mul]
          ring
        have hexp :
            Complex.exp (-(t : ℂ) * Complex.I * (Real.log (q : ℝ) : ℂ)) *
              Complex.exp (-(t : ℂ) * Complex.I * (Real.log (m : ℝ) : ℂ)) =
            Complex.exp (-(t : ℂ) * Complex.I * (Real.log ((q * m : ℕ) : ℝ) : ℂ)) := by
          rw [← Complex.exp_add, hlog]
          congr 1
          push_cast
          ring
        calc
          ((1 / (q : ℝ) : ℝ) : ℂ) *
              Complex.exp (-(t : ℂ) * Complex.I * (Real.log (q : ℝ) : ℂ)) *
              (((rCoeff L j (sliceIdx L j q) m / (m : ℝ) : ℝ) : ℂ) *
                Complex.exp (-(t : ℂ) * Complex.I * (Real.log (m : ℝ) : ℂ)))
            = (((1 / (q : ℝ) : ℝ) : ℂ) * ((rCoeff L j (sliceIdx L j q) m / (m : ℝ) : ℝ) : ℂ)) *
              (Complex.exp (-(t : ℂ) * Complex.I * (Real.log (q : ℝ) : ℂ)) *
                Complex.exp (-(t : ℂ) * Complex.I * (Real.log (m : ℝ) : ℂ))) := by ring
          _ = _ := by rw [hcoeff, hexp]
    have hRHS :
        ∑ n ∈ Finset.Icc 1 (12 * X),
          (if q ∣ n then
            ((rCoeff L j (sliceIdx L j q) (n / q) / (n : ℝ) : ℝ) : ℂ) *
              Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))
          else 0) =
        ∑ n ∈ (Finset.Icc 1 (12 * X)).filter
            (fun n ↦ q ∣ n ∧ rCoeff L j (sliceIdx L j q) (n / q) ≠ 0),
          ((rCoeff L j (sliceIdx L j q) (n / q) / (n : ℝ) : ℝ) : ℂ) *
            Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      by_cases h1 : q ∣ n <;> by_cases h2 : rCoeff L j (sliceIdx L j q) (n / q) = 0 <;> simp [h1, h2]
    rw [hLHS, hRHS]
    refine Finset.sum_bij (fun m _ ↦ q * m) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      obtain ⟨⟨hm1, _⟩, hr⟩ := hm
      obtain ⟨hmlo, hmhi⟩ := rCoeff_ne_zero_bounds L j (sliceIdx L j q) m hr
      have hqm1 : 1 ≤ q * m := Nat.mul_pos hq_prime.pos (by omega)
      have hqm12 : q * m ≤ 12 * X := by
        have hlt : ((q * m : ℕ) : ℝ) < 12 * (X : ℝ) := by
          rw [Nat.cast_mul]
          calc
            (q : ℝ) * (m : ℝ)
              ≤ (q : ℝ) * (4 * (X : ℝ) / sliceEndpoint L j (sliceIdx L j q)) := by gcongr
            _ < (sliceEndpoint L j (sliceIdx L j q) * Real.exp (1 / (L.H j : ℝ))) *
                  (4 * (X : ℝ) / sliceEndpoint L j (sliceIdx L j q)) := by
                have h4X_pos : (0 : ℝ) < 4 * (X : ℝ) / sliceEndpoint L j (sliceIdx L j q) :=
                  div_pos (by positivity) (by linarith)
                exact mul_lt_mul_of_pos_right hq_lt h4X_pos
            _ = 4 * Real.exp (1 / (L.H j : ℝ)) * (X : ℝ) := by
                field_simp [show sliceEndpoint L j (sliceIdx L j q) ≠ 0 by linarith]
            _ < 4 * 3 * (X : ℝ) := by nlinarith
            _ = 12 * (X : ℝ) := by ring
        have hlt_nat : q * m < 12 * X := by exact_mod_cast hlt
        omega
      refine ⟨⟨hqm1, hqm12⟩, dvd_mul_right q m, ?_⟩
      rwa [Nat.mul_div_right m hq_prime.pos]
    · intro m₁ _ m₂ _ h
      exact Nat.eq_of_mul_eq_mul_left hq_prime.pos h
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨⟨_, _⟩, hdvd, hr⟩ := hn
      obtain ⟨hmlo, hmhi⟩ := rCoeff_ne_zero_bounds L j (sliceIdx L j q) (n / q) hr
      have hnq1 : 1 ≤ n / q := by
        have hge : (1 : ℝ) ≤ ((n / q : ℕ) : ℝ) := by
          have h1 : (1 : ℝ) ≤ (X : ℝ) / sliceEndpoint L j (sliceIdx L j q) := by
            rw [one_le_div (by linarith)]
            calc
              sliceEndpoint L j (sliceIdx L j q) ≤ (X : ℝ) ^ (ε / 8) := hqv_le_Q
              _ ≤ (X : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
              _ = (X : ℝ) := Real.rpow_one _
          linarith
        exact_mod_cast hge
      have hnq4 : n / q ≤ 4 * X := by
        have hle : ((n / q : ℕ) : ℝ) ≤ 4 * (X : ℝ) := by
          calc
            ((n / q : ℕ) : ℝ) ≤ 4 * (X : ℝ) / sliceEndpoint L j (sliceIdx L j q) := hmhi
            _ ≤ 4 * (X : ℝ) / 4 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hqv_ge4
            _ ≤ 4 * (X : ℝ) := by linarith
        exact_mod_cast hle
      exact ⟨n / q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hnq1, hnq4⟩, hr⟩,
        Nat.mul_div_cancel' hdvd⟩
    · intro m _
      rw [Nat.mul_div_right m hq_prime.pos]
  rw [Finset.sum_congr rfl h2, Finset.sum_comm]
  unfold dirPoly
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  dsimp only
  unfold cApprox
  rw [Finset.sum_div, Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hqp : q.Prime <;> by_cases hdvd : q ∣ n <;> simp [hqp, hdvd]

private lemma cApprox_nonneg {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) (n : ℕ) : 0 ≤ cApprox L j n :=
  Finset.sum_nonneg fun _ _ ↦ rCoeff_nonneg L j _ _

private lemma cApprox_le_one {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hX16 : 16 ≤ (X : ℝ) ^ (ε / 4))
    (j : Fin L.J) (n : ℕ) : cApprox L j n ≤ 1 := by
  open scoped Classical in
  obtain ⟨_, h2, hX256, h1e, _⟩ := X_rpow_facts hε0 hε1 hX16
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hexp_lt3 : Real.exp (1 / (L.H j : ℝ)) < 3 := by
    have hH1 : (1 : ℝ) ≤ (L.H j : ℝ) := by exact_mod_cast L.hH_pos j
    have h1 : Real.exp (1 / (L.H j : ℝ)) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr (div_le_one_of_le₀ hH1 (by positivity))
    linarith [Real.exp_one_lt_d9]
  let Qs := (Finset.Ioc (L.P j) (L.Q j)).filter (fun q ↦ q.Prime ∧ q ∣ n)
  let QsActive := Qs.filter (fun q ↦ rCoeff L j (sliceIdx L j q) (n / q) ≠ 0)
  have hc_eq : cApprox L j n = ∑ q ∈ QsActive, rCoeff L j (sliceIdx L j q) (n / q) := by
    symm
    dsimp only [QsActive]
    rw [Finset.sum_filter]
    unfold cApprox
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases h : rCoeff L j (sliceIdx L j q) (n / q) = 0 <;> simp [h]
  rw [hc_eq]
  rcases QsActive.eq_empty_or_nonempty with hEmpty | ⟨q₀, hq₀⟩
  · simp [hEmpty]
  · -- Extract unique cofactor a = q * b across all active q ∈ QsActive
    have hfactor_info : ∀ q ∈ QsActive,
        ∃ b ∈ bGood L j (sliceIdx L j q),
          b ∣ (n / q) ∧ ((n / q) / b).Prime ∧
          rCoeff L j (sliceIdx L j q) (n / q) = (1 : ℝ) / ((omegaAt L j b + 1 : ℕ) : ℝ) ∧
          (X : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ 12 * (X : ℝ) ∧
          ((q * b : ℕ) : ℝ) ≤ 3 * (X : ℝ) ^ (ε / 2) := by
      intro q hq
      have hq_mem := Finset.mem_filter.mp hq
      have hq_Qs := Finset.mem_filter.mp hq_mem.1
      have hq_Ioc := hq_Qs.1
      have hq_prime := hq_Qs.2.1
      have hq_dvd := hq_Qs.2.2
      have hr_ne := hq_mem.2
      obtain ⟨hmlo, hmhi⟩ := rCoeff_ne_zero_bounds L j (sliceIdx L j q) (n / q) hr_ne
      have hv_mem := sliceIdx_mem_sliceRange L j hq_Ioc
      have hq_slice : q ∈ primesInSlice L j (sliceIdx L j q) :=
        Finset.mem_filter.mpr ⟨hq_Ioc, hq_prime, rfl⟩
      obtain ⟨_, _, _, hqv_le, hq_lt⟩ := primesInSlice_bounds L j hq_slice
      have hqv_pos : (0 : ℝ) < sliceEndpoint L j (sliceIdx L j q) := by
        have := (sliceEndpoint_bounds L j hv_mem).1
        have : (4 : ℝ) ≤ (L.P j : ℝ) := by exact_mod_cast L.hP_ge j
        linarith
      let F := (bGood L j (sliceIdx L j q)).filter (fun b ↦ b ∣ (n / q) ∧ ((n / q) / b).Prime)
      have hF_ne : F.Nonempty := by
        by_contra hF_empty
        rw [Finset.not_nonempty_iff_eq_empty] at hF_empty
        apply hr_ne
        unfold rCoeff
        rw [ite_eq_left ⟨hmlo, hmhi⟩]
        simp [F, hF_empty]
      obtain ⟨b, hb⟩ := hF_ne
      have hb_mem := Finset.mem_filter.mp hb
      have hF_eq : F = {b} := by
        ext b'
        simp only [Finset.mem_singleton]
        constructor
        · intro hb'
          have hb'_mem := Finset.mem_filter.mp hb'
          exact bGood_unique_factor L hε0 hε1 hX16 j hv_mem hmlo hmhi
            hb'_mem.1 hb_mem.1 hb'_mem.2.1 hb_mem.2.1 hb'_mem.2.2 hb_mem.2.2
        · rintro rfl; exact hb
      have hr_eq : rCoeff L j (sliceIdx L j q) (n / q) = (1 : ℝ) / ((omegaAt L j b + 1 : ℕ) : ℝ) := by
        unfold rCoeff
        rw [ite_eq_left ⟨hmlo, hmhi⟩]
        change ∑ x ∈ F, (1 : ℝ) / ((omegaAt L j x + 1 : ℕ) : ℝ) = _
        rw [hF_eq, Finset.sum_singleton]
      have hn_cast : (n : ℝ) = (q : ℝ) * ((n / q : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hq_dvd).symm
      have hn_lo : (X : ℝ) ≤ (n : ℝ) := by
        rw [hn_cast]
        calc
          (X : ℝ) = sliceEndpoint L j (sliceIdx L j q) *
              ((X : ℝ) / sliceEndpoint L j (sliceIdx L j q)) := by
            field_simp [hqv_pos.ne']
          _ ≤ (q : ℝ) * ((n / q : ℕ) : ℝ) :=
            mul_le_mul hqv_le hmlo (by positivity) (by positivity)
      have hn_hi : (n : ℝ) ≤ 12 * (X : ℝ) := by
        rw [hn_cast]
        calc
          (q : ℝ) * ((n / q : ℕ) : ℝ)
            ≤ (sliceEndpoint L j (sliceIdx L j q) * Real.exp (1 / (L.H j : ℝ))) *
                (4 * (X : ℝ) / sliceEndpoint L j (sliceIdx L j q)) :=
              mul_le_mul hq_lt.le hmhi (by positivity) (by positivity)
          _ = 4 * Real.exp (1 / (L.H j : ℝ)) * (X : ℝ) := by
              field_simp [hqv_pos.ne']
          _ ≤ 4 * 3 * (X : ℝ) := by nlinarith
          _ = 12 * (X : ℝ) := by ring
      have hqb_le : ((q * b : ℕ) : ℝ) ≤ 3 * (X : ℝ) ^ (ε / 2) := by
        have hb_hi : (b : ℝ) ≤ (X : ℝ) ^ (ε / 2) / sliceEndpoint L j (sliceIdx L j q) :=
          (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hb_mem.1).1).2).trans
            (Nat.floor_le (by positivity))
        rw [Nat.cast_mul]
        calc
          (q : ℝ) * (b : ℝ)
            ≤ (sliceEndpoint L j (sliceIdx L j q) * Real.exp (1 / (L.H j : ℝ))) *
                ((X : ℝ) ^ (ε / 2) / sliceEndpoint L j (sliceIdx L j q)) :=
              mul_le_mul hq_lt.le hb_hi (by positivity) (by positivity)
          _ = Real.exp (1 / (L.H j : ℝ)) * (X : ℝ) ^ (ε / 2) := by
              field_simp [hqv_pos.ne']
          _ ≤ 3 * (X : ℝ) ^ (ε / 2) := by
              exact mul_le_mul_of_nonneg_right hexp_lt3.le (by positivity)
      exact ⟨b, hb_mem.1, hb_mem.2.1, hb_mem.2.2, hr_eq, hn_lo, hn_hi, hqb_le⟩
    obtain ⟨b₀, _, hb₀_dvd, hp₀, _, hn_lo, hn_hi, ha₀_le⟩ := hfactor_info q₀ hq₀
    let a₀ : ℕ := q₀ * b₀
    have hq₀_dvd : q₀ ∣ n := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₀).1).2.2
    have hq₀_prime : q₀.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₀).1).2.1
    have ha₀_dvd : a₀ ∣ n := by
      obtain ⟨c, hc⟩ := hb₀_dvd
      refine ⟨c, ?_⟩
      have h1 : q₀ * (n / q₀) = n := Nat.mul_div_cancel' hq₀_dvd
      rw [hc] at h1
      dsimp only [a₀]
      linarith
    have hp₀_eq : n / a₀ = (n / q₀) / b₀ := (Nat.div_div_eq_div_mul n q₀ b₀).symm
    -- Every active q has q * b = a₀ and hence q ∣ a₀ and omegaAt L j a₀ ≤ omegaAt L j b + 1
    have hsame_a : ∀ q ∈ QsActive, ∀ b ∈ bGood L j (sliceIdx L j q),
        b ∣ (n / q) → ((n / q) / b).Prime → ((q * b : ℕ) : ℝ) ≤ 3 * (X : ℝ) ^ (ε / 2) →
        q * b = a₀ := by
      intro q hq b _ hb_dvd hp ha_le
      have hq_dvd : q ∣ n := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.2
      have hq_prime : q.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.1
      have ha_dvd : q * b ∣ n := by
        obtain ⟨c, hc⟩ := hb_dvd
        refine ⟨c, ?_⟩
        have h1 : q * (n / q) = n := Nat.mul_div_cancel' hq_dvd
        rw [hc] at h1
        linarith
      have hp_eq : n / (q * b) = (n / q) / b := (Nat.div_div_eq_div_mul n q b).symm
      by_cases hpeq : n / (q * b) = n / a₀
      · have h1 : (q * b) * (n / (q * b)) = n := Nat.mul_div_cancel' ha_dvd
        have h2 : a₀ * (n / a₀) = n := Nat.mul_div_cancel' ha₀_dvd
        rw [hpeq] at h1
        exact Nat.eq_of_mul_eq_mul_right (by rw [hp₀_eq]; exact hp₀.pos) (h1.trans h2.symm)
      · exfalso
        have hp1 : (n / (q * b)).Prime := by rwa [hp_eq]
        have hp2 : (n / a₀).Prime := by rwa [hp₀_eq]
        have hcop : Nat.Coprime (n / (q * b)) (n / a₀) := (Nat.coprime_primes hp1 hp2).mpr hpeq
        have hprod_dvd : (n / (q * b)) * (n / a₀) ∣ n :=
          hcop.mul_dvd_of_dvd_of_dvd (Nat.div_dvd_of_dvd ha_dvd) (Nat.div_dvd_of_dvd ha₀_dvd)
        have hn_pos : 0 < n := by exact_mod_cast (show (0 : ℝ) < (n : ℝ) by linarith)
        have hprod_le : (((n / (q * b) : ℕ) : ℝ)) * (((n / a₀ : ℕ) : ℝ)) ≤ (n : ℝ) := by
          exact_mod_cast Nat.le_of_dvd hn_pos hprod_dvd
        have hdiv_ge : ∀ a : ℕ, 0 < a → a ∣ n → (a : ℝ) ≤ 3 * (X : ℝ) ^ (ε / 2) →
            (1 / 3 : ℝ) * (X : ℝ) ^ (1 - ε / 2) ≤ ((n / a : ℕ) : ℝ) := by
          intro a ha_pos hadvd hale
          have ha_posr : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
          have hcast : ((n / a : ℕ) : ℝ) = (n : ℝ) / (a : ℝ) := by
            exact_mod_cast Nat.cast_div hadvd ha_posr.ne'
          rw [hcast]
          calc
            (1 / 3 : ℝ) * (X : ℝ) ^ (1 - ε / 2)
              = (X : ℝ) / (3 * (X : ℝ) ^ (ε / 2)) := by
                rw [Real.rpow_sub hXpos, Real.rpow_one]; ring
            _ ≤ (n : ℝ) / (a : ℝ) := div_le_div₀ (by positivity) hn_lo ha_posr hale
        have ha_pos : 0 < q * b := Nat.mul_pos hq_prime.pos (by
          by_contra h0; simp only [Nat.eq_zero_of_not_pos h0, Nat.div_zero] at hp
          exact Nat.not_prime_zero hp)
        have ha₀_pos : 0 < a₀ := Nat.mul_pos hq₀_prime.pos (by
          by_contra h0; simp only [Nat.eq_zero_of_not_pos h0, Nat.div_zero] at hp₀
          exact Nat.not_prime_zero hp₀)
        have h1 := hdiv_ge (q * b) ha_pos ha_dvd ha_le
        have h2 := hdiv_ge a₀ ha₀_pos ha₀_dvd ha₀_le
        have hprod_ge : (1 / 9 : ℝ) * (X : ℝ) ^ (2 - ε) ≤
            (((n / (q * b) : ℕ) : ℝ)) * (((n / a₀ : ℕ) : ℝ)) := by
          have hmul : (1 / 9 : ℝ) * (X : ℝ) ^ (2 - ε) =
              ((1 / 3 : ℝ) * (X : ℝ) ^ (1 - ε / 2)) * ((1 / 3 : ℝ) * (X : ℝ) ^ (1 - ε / 2)) := by
            have : (X : ℝ) ^ (2 - ε) = (X : ℝ) ^ (1 - ε / 2) * (X : ℝ) ^ (1 - ε / 2) := by
              rw [← Real.rpow_add hXpos]; congr 1; ring
            rw [this]; ring
          rw [hmul]
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
        have hX_gt : 12 * (X : ℝ) < (1 / 9 : ℝ) * (X : ℝ) ^ (2 - ε) := by
          have hsplit : (X : ℝ) ^ (2 - ε) = (X : ℝ) ^ (1 - ε) * (X : ℝ) := by
            rw [← Real.rpow_add_one hXpos.ne']; congr 1; ring
          rw [hsplit]
          nlinarith
        linarith
    let Pa₀ := (Finset.Ioc (L.P j) (L.Q j)).filter (fun q ↦ q.Prime ∧ q ∣ a₀)
    have hsub : QsActive ⊆ Pa₀ := by
      intro q hq
      obtain ⟨b, hb, hb_dvd, hp, _, _, _, ha_le⟩ := hfactor_info q hq
      have heq := hsame_a q hq b hb hb_dvd hp ha_le
      have hq_Qs := Finset.mem_filter.mp (Finset.mem_filter.mp hq).1
      exact Finset.mem_filter.mpr ⟨hq_Qs.1, hq_Qs.2.1, heq ▸ dvd_mul_right q b⟩
    have hPa₀_pos : 0 < Pa₀.card := by
      exact Finset.card_pos.mpr ⟨q₀, hsub hq₀⟩
    have hterm : ∀ q ∈ QsActive,
        rCoeff L j (sliceIdx L j q) (n / q) ≤ (1 : ℝ) / (Pa₀.card : ℝ) := by
      intro q hq
      obtain ⟨b, hb, hb_dvd, hp, hr_eq, _, _, ha_le⟩ := hfactor_info q hq
      have heq := hsame_a q hq b hb hb_dvd hp ha_le
      rw [hr_eq]
      have hq_prime : q.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.1
      have hcard_le : Pa₀.card ≤ omegaAt L j b + 1 := by
        have hsub_ins : Pa₀ ⊆ insert q ((Finset.Ioc (L.P j) (L.Q j)).filter (fun r ↦ r.Prime ∧ r ∣ b)) := by
          intro r hr
          simp only [Pa₀, Finset.mem_filter, Finset.mem_insert] at hr ⊢
          rw [← heq] at hr
          rcases hr.2.1.dvd_mul.mp hr.2.2 with hrq | hrb
          · left; exact (Nat.prime_dvd_prime_iff_eq hr.2.1 hq_prime).mp hrq
          · right; exact ⟨hr.1, hr.2.1, hrb⟩
        exact (Finset.card_le_card hsub_ins).trans (Finset.card_insert_le _ _)
      exact one_div_le_one_div_of_le (by exact_mod_cast hPa₀_pos) (by exact_mod_cast hcard_le)
    calc
      ∑ q ∈ QsActive, rCoeff L j (sliceIdx L j q) (n / q)
        ≤ ∑ _q ∈ QsActive, (1 : ℝ) / (Pa₀.card : ℝ) := Finset.sum_le_sum hterm
      _ = (QsActive.card : ℝ) / (Pa₀.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ (Pa₀.card : ℝ) / (Pa₀.card : ℝ) := by gcongr
      _ = 1 := div_self (by exact_mod_cast hPa₀_pos.ne')

private lemma cApprox_eq_gGood_of_good {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hX16 : 16 ≤ (X : ℝ) ^ (ε / 4))
    (j : Fin L.J) {n : ℕ}
    (hB1a : ¬ ((X : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (X : ℝ) * Real.exp (1 / (L.H j : ℝ))))
    (hB1b : ¬ (4 * (X : ℝ) / Real.exp (1 / (L.H j : ℝ)) ≤ (n : ℝ) ∧
        (n : ℝ) ≤ 4 * (X : ℝ) * Real.exp (1 / (L.H j : ℝ))))
    (hB2 : ¬ ∃ q : ℕ, q.Prime ∧ L.P j < q ∧ q ≤ L.Q j ∧ q ^ 2 ∣ n)
    (hB3 : ¬ ∃ a : ℕ, (X : ℝ) ^ (ε / 4) / Real.exp (1 / (L.H j : ℝ)) ≤ (a : ℝ) ∧
        (a : ℝ) ≤ (X : ℝ) ^ (ε / 4) * Real.exp (1 / (L.H j : ℝ)) ∧ a ∣ n)
    (hB4 : ¬ ∃ a : ℕ, (X : ℝ) ^ (ε / 2) / Real.exp (1 / (L.H j : ℝ)) ≤ (a : ℝ) ∧
        (a : ℝ) ≤ (X : ℝ) ^ (ε / 2) * Real.exp (1 / (L.H j : ℝ)) ∧ a ∣ n) :
    cApprox L j n = gGood L n := by
  open scoped Classical in
  obtain ⟨_, _, hX256, _, hlt_exp⟩ := X_rpow_facts hε0 hε1 hX16
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  set E : ℝ := Real.exp (1 / (L.H j : ℝ))
  have hE_gt1 : 1 < E := by
    have : 0 < 1 / (L.H j : ℝ) := by have := L.hH_pos j; positivity
    exact Real.one_lt_exp_iff.mpr this
  have hE_pos : 0 < E := by linarith
  -- Case 1: n < X or n > 4 * X * E: both sides are 0
  rcases lt_or_ge (n : ℝ) (X : ℝ) with hn_lt | hn_geX
  · have hg0 : gGood L n = 0 := by
      unfold gGood
      rw [ite_eq_right]
      intro h
      have : (X : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp h.1).1
      linarith
    have hc0 : cApprox L j n = 0 := by
      unfold cApprox
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      by_contra hr
      obtain ⟨hmlo, _⟩ := rCoeff_ne_zero_bounds L j (sliceIdx L j q) (n / q) hr
      have hq_mem := Finset.mem_filter.mp hq
      have hq_slice : q ∈ primesInSlice L j (sliceIdx L j q) :=
        Finset.mem_filter.mpr ⟨hq_mem.1, hq_mem.2.1, rfl⟩
      obtain ⟨_, _, _, hqv_le, _⟩ := primesInSlice_bounds L j hq_slice
      have hqv_pos : (0 : ℝ) < sliceEndpoint L j (sliceIdx L j q) := by
        unfold sliceEndpoint
        have : (4 : ℝ) ≤ (L.P j : ℝ) := by exact_mod_cast L.hP_ge j
        linarith [le_max_left (L.P j : ℝ) (Real.exp ((sliceIdx L j q : ℝ) / (L.H j : ℝ)))]
      have hn_cast : (n : ℝ) = (q : ℝ) * ((n / q : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hq_mem.2.2).symm
      have hn_ge : (X : ℝ) ≤ (n : ℝ) := by
        rw [hn_cast]
        calc
          (X : ℝ) = sliceEndpoint L j (sliceIdx L j q) *
              ((X : ℝ) / sliceEndpoint L j (sliceIdx L j q)) := by field_simp [hqv_pos.ne']
          _ ≤ (q : ℝ) * ((n / q : ℕ) : ℝ) :=
            mul_le_mul hqv_le hmlo (by positivity) (by positivity)
      linarith
    rw [hc0, hg0]
  rcases lt_or_ge (4 * (X : ℝ) * E) (n : ℝ) with hn_gt | hn_le4E
  · have hg0 : gGood L n = 0 := by
      unfold gGood
      rw [ite_eq_right]
      intro h
      have h1 : (n : ℝ) ≤ 4 * (X : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp h.1).2
      have h2 : 4 * (X : ℝ) ≤ 4 * (X : ℝ) * E := by nlinarith
      linarith
    have hc0 : cApprox L j n = 0 := by
      unfold cApprox
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      by_contra hr
      obtain ⟨_, hmhi⟩ := rCoeff_ne_zero_bounds L j (sliceIdx L j q) (n / q) hr
      have hq_mem := Finset.mem_filter.mp hq
      have hq_slice : q ∈ primesInSlice L j (sliceIdx L j q) :=
        Finset.mem_filter.mpr ⟨hq_mem.1, hq_mem.2.1, rfl⟩
      obtain ⟨_, _, _, _, hq_lt⟩ := primesInSlice_bounds L j hq_slice
      have hqv_pos : (0 : ℝ) < sliceEndpoint L j (sliceIdx L j q) := by
        unfold sliceEndpoint
        have : (4 : ℝ) ≤ (L.P j : ℝ) := by exact_mod_cast L.hP_ge j
        linarith [le_max_left (L.P j : ℝ) (Real.exp ((sliceIdx L j q : ℝ) / (L.H j : ℝ)))]
      have hn_cast : (n : ℝ) = (q : ℝ) * ((n / q : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hq_mem.2.2).symm
      have hn_le : (n : ℝ) ≤ 4 * (X : ℝ) * E := by
        rw [hn_cast]
        calc
          (q : ℝ) * ((n / q : ℕ) : ℝ)
            ≤ (sliceEndpoint L j (sliceIdx L j q) * E) *
                (4 * (X : ℝ) / sliceEndpoint L j (sliceIdx L j q)) :=
              mul_le_mul hq_lt.le hmhi (by positivity) (by positivity)
          _ = 4 * (X : ℝ) * E := by field_simp [hqv_pos.ne']
      linarith
    rw [hc0, hg0]
  -- Case 2: X * E < n < 4 * X / E
  have hn_gt_XE : (X : ℝ) * E < (n : ℝ) := by
    by_contra hle; push Not at hle; exact hB1a ⟨hn_geX, hle⟩
  have hn_lt_4XE : (n : ℝ) < 4 * (X : ℝ) / E := by
    by_contra hge; push Not at hge; exact hB1b ⟨hge, hn_le4E⟩
  have hn_Icc : n ∈ Finset.Icc X (4 * X) := by
    refine Finset.mem_Icc.mpr ⟨by exact_mod_cast hn_geX, ?_⟩
    have h4X : (n : ℝ) ≤ 4 * (X : ℝ) := by
      have h1 : 4 * (X : ℝ) / E ≤ 4 * (X : ℝ) :=
        div_le_self (by positivity) hE_gt1.le
      linarith
    exact_mod_cast h4X
  by_cases hg : ∃ a ∈ goodCofactors L, a ∣ n ∧ (n / a).Prime
  · -- Subcase 2a: gGood L n = 1
    have hg1 : gGood L n = 1 := by
      unfold gGood; rw [ite_eq_left ⟨hn_Icc, hg⟩]
    rw [hg1]
    obtain ⟨a, ha_good, ha_dvd, hp_prime⟩ := hg
    have ha_mem := Finset.mem_filter.mp ha_good
    have ha_all := Finset.mem_Ioc.mp ha_mem.1
    have ha_primes := ha_mem.2.1
    have ha_sqfree := ha_mem.2.2
    have ha_gt_lo : (X : ℝ) ^ (ε / 4) < (a : ℝ) :=
      (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.succ_le_of_lt ha_all.1)
    have ha_le_hi : (a : ℝ) ≤ (X : ℝ) ^ (ε / 2) :=
      (Nat.cast_le.mpr ha_all.2).trans (Nat.floor_le (by positivity))
    have ha_gt_loE : (X : ℝ) ^ (ε / 4) * E < (a : ℝ) := by
      by_contra hle; push Not at hle
      have h1 : (X : ℝ) ^ (ε / 4) / E ≤ (a : ℝ) :=
        (div_le_self (by positivity) hE_gt1.le).trans ha_gt_lo.le
      exact hB3 ⟨a, h1, hle, ha_dvd⟩
    have ha_lt_hiE : (a : ℝ) < (X : ℝ) ^ (ε / 2) / E := by
      by_contra hge; push Not at hge
      have h1 : (a : ℝ) ≤ (X : ℝ) ^ (ε / 2) * E :=
        ha_le_hi.trans (le_mul_of_one_le_right (by positivity) hE_gt1.le)
      exact hB4 ⟨a, hge, h1, ha_dvd⟩
    -- Prime factors of n in (P_j, Q_j] equal prime factors of a in (P_j, Q_j]
    have hP_eq : (Finset.Ioc (L.P j) (L.Q j)).filter (fun q ↦ q.Prime ∧ q ∣ n) =
        (Finset.Ioc (L.P j) (L.Q j)).filter (fun q ↦ q.Prime ∧ q ∣ a) := by
      ext q
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hqIoc, hqp, hqn⟩
        refine ⟨hqIoc, hqp, ?_⟩
        have hmul : a * (n / a) = n := Nat.mul_div_cancel' ha_dvd
        rw [← hmul] at hqn
        rcases hqp.dvd_mul.mp hqn with hqa | hqp'
        · exact hqa
        · exfalso
          have hqeq : q = n / a := (Nat.prime_dvd_prime_iff_eq hqp hp_prime).mp hqp'
          have hq_le : (q : ℝ) ≤ (X : ℝ) ^ (ε / 8) :=
            (Nat.cast_le.mpr (Finset.mem_Ioc.mp hqIoc).2).trans (L.hQ_top j)
          have ha_pos : (0 : ℝ) < (a : ℝ) :=
            lt_trans (by positivity : (0 : ℝ) < (X : ℝ) ^ (ε / 4)) ha_gt_lo
          have hp_ge : (X : ℝ) ^ (1 - ε / 2) ≤ ((n / a : ℕ) : ℝ) := by
            have hcast : ((n / a : ℕ) : ℝ) = (n : ℝ) / (a : ℝ) := by
              exact_mod_cast Nat.cast_div ha_dvd ha_pos.ne'
            rw [hcast]
            calc
              (X : ℝ) ^ (1 - ε / 2) = (X : ℝ) / (X : ℝ) ^ (ε / 2) := by
                rw [Real.rpow_sub hXpos, Real.rpow_one]
              _ ≤ (n : ℝ) / (a : ℝ) := div_le_div₀ (by positivity) hn_geX ha_pos ha_le_hi
          rw [hqeq] at hq_le
          linarith
      · rintro ⟨hqIoc, hqp, hqa⟩
        exact ⟨hqIoc, hqp, hqa.trans ha_dvd⟩
    -- For every q dividing a in (P_j, Q_j], rCoeff = 1 / omegaAt L j a
    have hterm_eq : ∀ q ∈ (Finset.Ioc (L.P j) (L.Q j)).filter (fun q ↦ q.Prime ∧ q ∣ a),
        rCoeff L j (sliceIdx L j q) (n / q) = (1 : ℝ) / (omegaAt L j a : ℝ) := by
      intro q hq
      have hq_mem := Finset.mem_filter.mp hq
      have hq_Ioc := hq_mem.1
      have hq_prime := hq_mem.2.1
      have hq_dvd_a := hq_mem.2.2
      have hq_dvd_n : q ∣ n := hq_dvd_a.trans ha_dvd
      have hv_mem := sliceIdx_mem_sliceRange L j hq_Ioc
      have hq_slice : q ∈ primesInSlice L j (sliceIdx L j q) :=
        Finset.mem_filter.mpr ⟨hq_Ioc, hq_prime, rfl⟩
      obtain ⟨_, _, _, hqv_le, hq_lt⟩ := primesInSlice_bounds L j hq_slice
      set qv : ℝ := sliceEndpoint L j (sliceIdx L j q)
      have hqv_pos : (0 : ℝ) < qv := by
        have : (4 : ℝ) ≤ (L.P j : ℝ) := by exact_mod_cast L.hP_ge j
        linarith [(sliceEndpoint_bounds L j hv_mem).1]
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_prime.pos
      have hm_cast : ((n / q : ℕ) : ℝ) = (n : ℝ) / (q : ℝ) := by
        exact_mod_cast Nat.cast_div hq_dvd_n hq_pos.ne'
      have hm_lo : (X : ℝ) / qv ≤ ((n / q : ℕ) : ℝ) := by
        rw [hm_cast]
        calc
          (X : ℝ) / qv = ((X : ℝ) * E) / (qv * E) := by field_simp [hE_pos.ne', hqv_pos.ne']
          _ ≤ (n : ℝ) / (q : ℝ) := div_le_div₀ (by positivity) hn_gt_XE.le hq_pos hq_lt.le
      have hm_hi : ((n / q : ℕ) : ℝ) ≤ 4 * (X : ℝ) / qv := by
        rw [hm_cast]
        calc
          (n : ℝ) / (q : ℝ) ≤ (4 * (X : ℝ) / E) / qv :=
            div_le_div₀ (by positivity) hn_lt_4XE.le hqv_pos hqv_le
          _ ≤ 4 * (X : ℝ) / qv := by
            have h1 : 4 * (X : ℝ) / E ≤ 4 * (X : ℝ) := div_le_self (by positivity) hE_gt1.le
            exact div_le_div_of_nonneg_right h1 hqv_pos.le
      let b : ℕ := a / q
      have hb_cast : (b : ℝ) = (a : ℝ) / (q : ℝ) := by
        dsimp only [b]
        exact Nat.cast_div hq_dvd_a hq_pos.ne'
      have hb_good : b ∈ bGood L j (sliceIdx L j q) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, ?_, ?_⟩
        · have hb_gt : (X : ℝ) ^ (ε / 4) / qv < (b : ℝ) := by
            rw [hb_cast]
            calc
              (X : ℝ) ^ (ε / 4) / qv = ((X : ℝ) ^ (ε / 4) * E) / (qv * E) := by
                field_simp [hE_pos.ne', hqv_pos.ne']
              _ ≤ ((X : ℝ) ^ (ε / 4) * E) / (q : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) hq_pos hq_lt.le
              _ < (a : ℝ) / (q : ℝ) :=
                div_lt_div_of_pos_right ha_gt_loE hq_pos
          have hfl : (⌊(X : ℝ) ^ (ε / 4) / qv⌋₊ : ℝ) < (b : ℝ) :=
            (Nat.floor_le (by positivity)).trans_lt hb_gt
          exact_mod_cast hfl
        · have hb_le : (b : ℝ) ≤ (X : ℝ) ^ (ε / 2) / qv := by
            rw [hb_cast]
            calc
              (a : ℝ) / (q : ℝ) ≤ ((X : ℝ) ^ (ε / 2) / E) / qv :=
                div_le_div₀ (by positivity) ha_lt_hiE.le hqv_pos hqv_le
              _ ≤ (X : ℝ) ^ (ε / 2) / qv :=
                div_le_div_of_nonneg_right (div_le_self (by positivity) hE_gt1.le) hqv_pos.le
          exact Nat.le_floor hb_le
        · intro i hij
          obtain ⟨q', hq'p, hPi, hQi, hq'a⟩ := ha_primes i
          have hq'ne : q' ≠ q := by
            intro heq; subst heq
            rcases lt_or_gt_of_ne hij with hlt | hgt
            · have := L.hdisj i j hlt
              have := (Finset.mem_Ioc.mp hq_Ioc).1
              omega
            · have := L.hdisj j i hgt
              have := (Finset.mem_Ioc.mp hq_Ioc).2
              omega
          have hqb : q * b = a := Nat.mul_div_cancel' hq_dvd_a
          rw [← hqb] at hq'a
          rcases hq'p.dvd_mul.mp hq'a with hq'q | hq'b
          · exact absurd ((Nat.prime_dvd_prime_iff_eq hq'p hq_prime).mp hq'q) hq'ne
          · exact ⟨q', hq'p, hPi, hQi, hq'b⟩
        · intro q' hq'p hP0 hsq
          exact ha_sqfree q' hq'p hP0 (hsq.trans (Nat.div_dvd_of_dvd hq_dvd_a))
      have hb_dvd_m : b ∣ n / q := by
        obtain ⟨c, hc⟩ := ha_dvd
        have hqb : q * b = a := Nat.mul_div_cancel' hq_dvd_a
        refine ⟨c, ?_⟩
        apply Nat.eq_of_mul_eq_mul_left hq_prime.pos
        calc
          q * (n / q) = n := Nat.mul_div_cancel' hq_dvd_n
          _ = a * c := hc
          _ = q * (b * c) := by rw [← hqb, mul_assoc]
      have hdiv_eq : (n / q) / b = n / a := by
        rw [Nat.div_div_eq_div_mul, Nat.mul_div_cancel' hq_dvd_a]
      have hF_eq : (bGood L j (sliceIdx L j q)).filter (fun b' ↦ b' ∣ (n / q) ∧ ((n / q) / b').Prime) = {b} := by
        ext b'
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hb'g, hb'd, hb'p⟩
          exact bGood_unique_factor L hε0 hε1 hX16 j hv_mem hm_lo hm_hi hb'g hb_good
            hb'd hb_dvd_m hb'p (hdiv_eq ▸ hp_prime)
        · rintro rfl
          exact ⟨hb_good, hb_dvd_m, hdiv_eq ▸ hp_prime⟩
      -- Also ¬(q ∣ b) because ¬(q^2 ∣ n)
      have hq_not_dvd_b : ¬ (q ∣ b) := by
        intro hqb_dvd
        have hq2_a : q ^ 2 ∣ a := by
          obtain ⟨c, hc⟩ := hqb_dvd
          have hqb : q * b = a := Nat.mul_div_cancel' hq_dvd_a
          refine ⟨c, ?_⟩
          rw [← hqb, hc, sq]; ring
        have hqIoc := Finset.mem_Ioc.mp hq_Ioc
        exact hB2 ⟨q, hq_prime, hqIoc.1, hqIoc.2, hq2_a.trans ha_dvd⟩
      have homega_eq : omegaAt L j b + 1 = omegaAt L j a := by
        unfold omegaAt
        have hins :
            (Finset.Ioc (L.P j) (L.Q j)).filter (fun r ↦ r.Prime ∧ r ∣ a) =
              insert q ((Finset.Ioc (L.P j) (L.Q j)).filter (fun r ↦ r.Prime ∧ r ∣ b)) := by
          have hqb : q * b = a := Nat.mul_div_cancel' hq_dvd_a
          ext r
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hrIoc, hrp, hra⟩
            rw [← hqb] at hra
            rcases hrp.dvd_mul.mp hra with hrq | hrb
            · left; exact (Nat.prime_dvd_prime_iff_eq hrp hq_prime).mp hrq
            · right; exact ⟨hrIoc, hrp, hrb⟩
          · rintro (rfl | ⟨hrIoc, hrp, hrb⟩)
            · exact ⟨hq_Ioc, hq_prime, hq_dvd_a⟩
            · exact ⟨hrIoc, hrp, hrb.trans (Nat.div_dvd_of_dvd hq_dvd_a)⟩
        have hnotmem : q ∉ (Finset.Ioc (L.P j) (L.Q j)).filter (fun r ↦ r.Prime ∧ r ∣ b) := by
          simp [hq_not_dvd_b]
        rw [hins, Finset.card_insert_of_notMem hnotmem]
      unfold rCoeff
      rw [ite_eq_left ⟨hm_lo, hm_hi⟩, hF_eq, Finset.sum_singleton, homega_eq]
    -- Sum over all q dividing a in (P_j, Q_j]
    have homega_pos : 0 < omegaAt L j a := by
      obtain ⟨q, hqp, hPj, hQj, hqa⟩ := ha_primes j
      exact Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hPj, hQj⟩, hqp, hqa⟩⟩
    unfold cApprox
    rw [hP_eq, Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul]
    change (omegaAt L j a : ℝ) * ((1 : ℝ) / (omegaAt L j a : ℝ)) = 1
    exact mul_one_div_cancel (by exact_mod_cast homega_pos.ne')
  · -- Subcase 2b: gGood L n = 0
    have hg0 : gGood L n = 0 := by
      unfold gGood; rw [ite_eq_right]; intro h; exact hg h.2
    rw [hg0]
    unfold cApprox
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    by_contra hr
    obtain ⟨hmlo, hmhi⟩ := rCoeff_ne_zero_bounds L j (sliceIdx L j q) (n / q) hr
    have hq_mem := Finset.mem_filter.mp hq
    have hq_Ioc := hq_mem.1
    have hq_prime := hq_mem.2.1
    have hq_dvd_n := hq_mem.2.2
    have hq_slice : q ∈ primesInSlice L j (sliceIdx L j q) :=
      Finset.mem_filter.mpr ⟨hq_Ioc, hq_prime, rfl⟩
    obtain ⟨_, _, _, hqv_le, hq_lt⟩ := primesInSlice_bounds L j hq_slice
    set qv : ℝ := sliceEndpoint L j (sliceIdx L j q)
    have hqv_pos : (0 : ℝ) < qv := by
      dsimp only [qv]
      unfold sliceEndpoint
      have : (4 : ℝ) ≤ (L.P j : ℝ) := by exact_mod_cast L.hP_ge j
      linarith [le_max_left (L.P j : ℝ) (Real.exp ((sliceIdx L j q : ℝ) / (L.H j : ℝ)))]
    let F := (bGood L j (sliceIdx L j q)).filter (fun b ↦ b ∣ (n / q) ∧ ((n / q) / b).Prime)
    have hF_ne : F.Nonempty := by
      by_contra hF_empty
      rw [Finset.not_nonempty_iff_eq_empty] at hF_empty
      apply hr
      unfold rCoeff
      rw [ite_eq_left ⟨hmlo, hmhi⟩]
      simp [F, hF_empty]
    obtain ⟨b, hb⟩ := hF_ne
    have hb_mem := Finset.mem_filter.mp hb
    have hb_g := Finset.mem_filter.mp hb_mem.1
    have hb_Ioc := Finset.mem_Ioc.mp hb_g.1
    let a : ℕ := q * b
    have ha_dvd : a ∣ n := by
      obtain ⟨c, hc⟩ := hb_mem.2.1
      refine ⟨c, ?_⟩
      have h1 : q * (n / q) = n := Nat.mul_div_cancel' hq_dvd_n
      rw [hc] at h1
      dsimp only [a]; linarith
    have hp_prime : (n / a).Prime := by
      rw [show n / a = (n / q) / b from (Nat.div_div_eq_div_mul n q b).symm]
      exact hb_mem.2.2
    have ha_good : a ∈ goodCofactors L := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, ?_, ?_⟩
      · have hb_gt : (X : ℝ) ^ (ε / 4) / qv < (b : ℝ) :=
          (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.succ_le_of_lt hb_Ioc.1)
        have ha_gt : (X : ℝ) ^ (ε / 4) < (a : ℝ) := by
          rw [Nat.cast_mul]
          calc
            (X : ℝ) ^ (ε / 4) = qv * ((X : ℝ) ^ (ε / 4) / qv) := by field_simp [hqv_pos.ne']
            _ < qv * (b : ℝ) := mul_lt_mul_of_pos_left hb_gt hqv_pos
            _ ≤ (q : ℝ) * (b : ℝ) := mul_le_mul_of_nonneg_right hqv_le (by positivity)
        have hfl : (⌊(X : ℝ) ^ (ε / 4)⌋₊ : ℝ) < (a : ℝ) :=
          (Nat.floor_le (by positivity)).trans_lt ha_gt
        exact_mod_cast hfl
      · have hb_le : (b : ℝ) ≤ (X : ℝ) ^ (ε / 2) / qv :=
          (Nat.cast_le.mpr hb_Ioc.2).trans (Nat.floor_le (by positivity))
        have ha_le_E : (a : ℝ) ≤ (X : ℝ) ^ (ε / 2) * E := by
          rw [Nat.cast_mul]
          calc
            (q : ℝ) * (b : ℝ) ≤ (qv * E) * ((X : ℝ) ^ (ε / 2) / qv) :=
              mul_le_mul hq_lt.le hb_le (by positivity) (by positivity)
            _ = (X : ℝ) ^ (ε / 2) * E := by field_simp [hqv_pos.ne']
        have ha_lt_lo : (a : ℝ) < (X : ℝ) ^ (ε / 2) / E := by
          by_contra hge; push Not at hge
          exact hB4 ⟨a, hge, ha_le_E, ha_dvd⟩
        exact Nat.le_floor (ha_lt_lo.le.trans (div_le_self (by positivity) hE_gt1.le))
      · intro i
        by_cases hij : i = j
        · subst hij
          exact ⟨q, hq_prime, (Finset.mem_Ioc.mp hq_Ioc).1, (Finset.mem_Ioc.mp hq_Ioc).2,
            dvd_mul_right q b⟩
        · obtain ⟨q', hq'p, hPi, hQi, hq'b⟩ := hb_g.2.1 i hij
          exact ⟨q', hq'p, hPi, hQi, hq'b.trans (dvd_mul_left b q)⟩
      · intro q' hq'p hP0 hq'2
        by_cases hqq' : q' = q
        · subst hqq'
          exact hB2 ⟨q', hq'p, (Finset.mem_Ioc.mp hq_Ioc).1, (Finset.mem_Ioc.mp hq_Ioc).2,
            hq'2.trans ha_dvd⟩
        · have hcop : Nat.Coprime (q' ^ 2) q :=
            ((Nat.coprime_primes hq'p hq_prime).mpr hqq').pow_left 2
          exact hb_g.2.2 q' hq'p hP0 (hcop.dvd_of_dvd_mul_left hq'2)
    exact hg ⟨a, ha_good, ha_dvd, hp_prime⟩

private lemma card_multiples_Icc_le (N a : ℕ) (ha : 1 ≤ a) :
    (#((Finset.Icc 1 N).filter fun n ↦ a ∣ n) : ℝ) ≤ (N : ℝ) / (a : ℝ) := by
  have ha_pos : 0 < a := by omega
  have hcard : #((Finset.Icc 1 N).filter fun n ↦ a ∣ n) ≤ N / a := by
    calc
      #((Finset.Icc 1 N).filter fun n ↦ a ∣ n)
        ≤ #(Finset.Icc 1 (N / a)) := by
          refine Finset.card_le_card_of_injOn (fun n ↦ n / a) ?_ ?_
          · intro n hn
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
            refine ⟨?_, Nat.div_le_div_right hn.1.2⟩
            obtain ⟨k, rfl⟩ := hn.2
            have hk : 1 ≤ k := by
              by_contra h0; simp only [Nat.eq_zero_of_not_pos (by omega : ¬ 0 < k), mul_zero] at hn
              omega
            rwa [Nat.mul_div_right k ha_pos]
          · intro n₁ hn₁ n₂ hn₂ hdiv
            simp only [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
            dsimp only at hdiv
            have h1 : a * (n₁ / a) = n₁ := Nat.mul_div_cancel' hn₁.2
            have h2 : a * (n₂ / a) = n₂ := Nat.mul_div_cancel' hn₂.2
            rw [hdiv] at h1
            exact h1.symm.trans h2
      _ = N / a := by rw [Nat.card_Icc]; exact Nat.add_sub_cancel (N / a) 1
  exact (Nat.cast_le.mpr hcard).trans Nat.cast_div_le

open scoped Classical in
private lemma card_div_by_window_le {X H P : ℕ} {A : ℝ}
    (hH : 1 ≤ H) (hP : 4 ≤ P) (hA16 : 16 ≤ A) (hPA : (P : ℝ) ≤ A) :
    (#((Finset.Icc 1 (12 * X)).filter fun n ↦
      ∃ a : ℕ, A / Real.exp (1 / (H : ℝ)) ≤ (a : ℝ) ∧
        (a : ℝ) ≤ A * Real.exp (1 / (H : ℝ)) ∧ a ∣ n) : ℝ) ≤
      24 * (X : ℝ) / (H : ℝ) + 120 * (X : ℝ) / (P : ℝ) := by
  set E : ℝ := Real.exp (1 / (H : ℝ))
  have hE_gt1 : 1 < E := Real.one_lt_exp_iff.mpr (by positivity)
  have hE_lt3 : E < 3 := by
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have h1 : E ≤ Real.exp 1 := Real.exp_le_exp.mpr (div_le_one_of_le₀ hH1 (by positivity))
    linarith [Real.exp_one_lt_d9]
  let M : ℕ := ⌈A / E⌉₊
  let N : ℕ := ⌊A * E⌋₊
  have hM6 : 6 ≤ M := by
    have hgt5 : (5 : ℝ) < A / E := by
      rw [lt_div_iff₀ (by linarith)]
      linarith
    have : (5 : ℝ) < (M : ℝ) := hgt5.trans_le (Nat.le_ceil _)
    have : 5 < M := by exact_mod_cast this
    omega
  have hsub :
      ((Finset.Icc 1 (12 * X)).filter fun n ↦
        ∃ a : ℕ, A / E ≤ (a : ℝ) ∧ (a : ℝ) ≤ A * E ∧ a ∣ n) ⊆
      (Finset.Ioc (M - 1) N).biUnion fun a ↦ (Finset.Icc 1 (12 * X)).filter (a ∣ ·) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Ioc] at hn ⊢
    obtain ⟨hnIcc, a, hlo, hhi, hdvd⟩ := hn
    have hMa : M ≤ a := Nat.ceil_le.mpr hlo
    have haN : a ≤ N := Nat.le_floor hhi
    exact ⟨a, ⟨by omega, haN⟩, hnIcc, hdvd⟩
  have hcard1 :
      (#((Finset.Icc 1 (12 * X)).filter fun n ↦
        ∃ a : ℕ, A / E ≤ (a : ℝ) ∧ (a : ℝ) ≤ A * E ∧ a ∣ n) : ℝ) ≤
      12 * (X : ℝ) * ∑ a ∈ Finset.Ioc (M - 1) N, (1 : ℝ) / (a : ℝ) := by
    have hnat :
        #((Finset.Icc 1 (12 * X)).filter fun n ↦
          ∃ a : ℕ, A / E ≤ (a : ℝ) ∧ (a : ℝ) ≤ A * E ∧ a ∣ n) ≤
        ∑ a ∈ Finset.Ioc (M - 1) N, #((Finset.Icc 1 (12 * X)).filter (a ∣ ·)) :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    calc
      (#((Finset.Icc 1 (12 * X)).filter fun n ↦
          ∃ a : ℕ, A / E ≤ (a : ℝ) ∧ (a : ℝ) ≤ A * E ∧ a ∣ n) : ℝ)
        ≤ ∑ a ∈ Finset.Ioc (M - 1) N, (#((Finset.Icc 1 (12 * X)).filter (a ∣ ·)) : ℝ) := by
          exact_mod_cast hnat
      _ ≤ ∑ a ∈ Finset.Ioc (M - 1) N, (12 * (X : ℝ)) / (a : ℝ) := by
          refine Finset.sum_le_sum fun a ha ↦ ?_
          have ha1 : 1 ≤ a := by have := (Finset.mem_Ioc.mp ha).1; omega
          simpa [Nat.cast_mul] using card_multiples_Icc_le (12 * X) a ha1
      _ = 12 * (X : ℝ) * ∑ a ∈ Finset.Ioc (M - 1) N, (1 : ℝ) / (a : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ by ring
  rcases lt_or_ge N (M - 1) with hNM | hMN
  · rw [Finset.Ioc_eq_empty_of_le (by omega), Finset.sum_empty, mul_zero] at hcard1
    exact hcard1.trans (by positivity)
  · have hharm := harmonic_Ioc_le (M - 1) N (by omega) hMN
    have hM1_ge : A / E - 1 ≤ ((M - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      linarith [Nat.le_ceil (A / E)]
    have hM1_ge_A4 : A / 4 ≤ ((M - 1 : ℕ) : ℝ) := by
      have h1 : A / 3 ≤ A / E := div_le_div_of_nonneg_left (by linarith) (by linarith) hE_lt3.le
      linarith
    have hM1_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by linarith
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
    have hinv_le : (1 : ℝ) / ((M - 1 : ℕ) : ℝ) ≤ 4 / (P : ℝ) := by
      calc
        (1 : ℝ) / ((M - 1 : ℕ) : ℝ) ≤ 1 / (A / 4) := one_div_le_one_div_of_le (by linarith) hM1_ge_A4
        _ = 4 / A := by ring
        _ ≤ 4 / (P : ℝ) := div_le_div_of_nonneg_left (by norm_num) hP_pos hPA
    have hu_lt : E / A < 1 / 2 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    have h1mu_pos : 0 < 1 - E / A := by linarith
    have hM1_fac : (A / E) * (1 - E / A) ≤ ((M - 1 : ℕ) : ℝ) := by
      have : (A / E) * (1 - E / A) = A / E - 1 := by field_simp [show A ≠ 0 by linarith, show E ≠ 0 by linarith]
      linarith
    have hratio : (N : ℝ) / ((M - 1 : ℕ) : ℝ) ≤ E ^ 2 * (1 - E / A)⁻¹ := by
      have hN_le : (N : ℝ) ≤ A * E := Nat.floor_le (by positivity)
      calc
        (N : ℝ) / ((M - 1 : ℕ) : ℝ)
          ≤ (A * E) / ((A / E) * (1 - E / A)) :=
            div_le_div₀ (by positivity) hN_le (by positivity) hM1_fac
        _ = E ^ 2 * (1 - E / A)⁻¹ := by
            field_simp [show A ≠ 0 by linarith, show E ≠ 0 by linarith, h1mu_pos.ne']
    have hlog_inv : Real.log ((1 - E / A)⁻¹) ≤ 6 / (P : ℝ) := by
      calc
        Real.log ((1 - E / A)⁻¹) ≤ (1 - E / A)⁻¹ - 1 :=
          Real.log_le_sub_one_of_pos (inv_pos.mpr h1mu_pos)
        _ = (E / A) / (1 - E / A) := by
            rw [eq_div_iff h1mu_pos.ne', sub_mul, inv_mul_cancel₀ h1mu_pos.ne', one_mul]
            ring
        _ ≤ (E / A) / (1 / 2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
        _ = 2 * E / A := by ring
        _ ≤ 6 / A := div_le_div_of_nonneg_right (by linarith) (by linarith)
        _ ≤ 6 / (P : ℝ) := div_le_div_of_nonneg_left (by norm_num) hP_pos hPA
    have hlog_le : Real.log ((N : ℝ) / ((M - 1 : ℕ) : ℝ)) ≤ 2 / (H : ℝ) + 6 / (P : ℝ) := by
      calc
        Real.log ((N : ℝ) / ((M - 1 : ℕ) : ℝ))
          ≤ Real.log (E ^ 2 * (1 - E / A)⁻¹) := Real.log_le_log (div_pos hN_pos hM1_pos) hratio
        _ = 2 * Real.log E + Real.log ((1 - E / A)⁻¹) := by
            rw [Real.log_mul (by positivity) (inv_pos.mpr h1mu_pos).ne', Real.log_pow]
            norm_num
        _ = 2 / (H : ℝ) + Real.log ((1 - E / A)⁻¹) := by
            simp only [E, Real.log_exp]; ring
        _ ≤ 2 / (H : ℝ) + 6 / (P : ℝ) := by linarith
    have hsum_le : ∑ a ∈ Finset.Ioc (M - 1) N, (1 : ℝ) / (a : ℝ) ≤ 2 / (H : ℝ) + 10 / (P : ℝ) := by
      have hP10 : 4 / (P : ℝ) + 6 / (P : ℝ) = 10 / (P : ℝ) := by ring
      linarith [hharm, hinv_le, hlog_le, hP10]
    calc
      (#((Finset.Icc 1 (12 * X)).filter fun n ↦
          ∃ a : ℕ, A / E ≤ (a : ℝ) ∧ (a : ℝ) ≤ A * E ∧ a ∣ n) : ℝ)
        ≤ 12 * (X : ℝ) * ∑ a ∈ Finset.Ioc (M - 1) N, (1 : ℝ) / (a : ℝ) := hcard1
      _ ≤ 12 * (X : ℝ) * (2 / (H : ℝ) + 10 / (P : ℝ)) := by gcongr
      _ = 24 * (X : ℝ) / (H : ℝ) + 120 * (X : ℝ) / (P : ℝ) := by ring

private lemma ramare_error_l2_sum_le {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hX16 : 16 ≤ (X : ℝ) ^ (ε / 4))
    (j : Fin L.J) :
    ∑ n ∈ Finset.Icc 1 (12 * X),
      ‖(((gGood L n - cApprox L j n) / (n : ℝ) : ℝ) : ℂ)‖ ^ 2 ≤
      266 * (1 / (L.H j : ℝ) + 1 / (L.P j : ℝ)) / (X : ℝ) := by
  open scoped Classical in
  obtain ⟨h8, h2, hX256, _, _⟩ := X_rpow_facts hε0 hε1 hX16
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hP_pos : (0 : ℝ) < (L.P j : ℝ) := by
    exact_mod_cast (show 0 < L.P j by have := L.hP_ge j; omega)
  have hH_pos : (0 : ℝ) < (L.H j : ℝ) := by exact_mod_cast L.hH_pos j
  set E : ℝ := Real.exp (1 / (L.H j : ℝ))
  have hE_gt1 : 1 < E := Real.one_lt_exp_iff.mpr (by positivity)
  have hP_le_X4 : (L.P j : ℝ) ≤ (X : ℝ) ^ (ε / 4) := by
    calc
      (L.P j : ℝ) ≤ (L.Q j : ℝ) := by exact_mod_cast (L.hPQ j).le
      _ ≤ (X : ℝ) ^ (ε / 8) := L.hQ_top j
      _ ≤ (X : ℝ) ^ (ε / 4) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hP_le_X2 : (L.P j : ℝ) ≤ (X : ℝ) ^ (ε / 2) :=
    hP_le_X4.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hP_le_X : (L.P j : ℝ) ≤ (X : ℝ) :=
    hP_le_X2.trans (by
      calc (X : ℝ) ^ (ε / 2) ≤ (X : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = (X : ℝ) := Real.rpow_one _)
  have hone_le_XP : (1 : ℝ) ≤ (X : ℝ) / (L.P j : ℝ) := (one_le_div hP_pos).mpr hP_le_X
  -- Define the four bad sets inside Finset.Icc 1 (12 * X)
  let B1a : Finset ℕ :=
    (Finset.Icc 1 (12 * X)).filter fun n ↦ (X : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (X : ℝ) * E
  let B1b : Finset ℕ :=
    (Finset.Icc 1 (12 * X)).filter fun n ↦ 4 * (X : ℝ) / E ≤ (n : ℝ) ∧ (n : ℝ) ≤ 4 * (X : ℝ) * E
  let B2 := (Finset.Icc 1 (12 * X)).filter fun n ↦
    ∃ q : ℕ, q.Prime ∧ L.P j < q ∧ q ≤ L.Q j ∧ q ^ 2 ∣ n
  let B3 := (Finset.Icc 1 (12 * X)).filter fun n ↦
    ∃ a : ℕ, (X : ℝ) ^ (ε / 4) / E ≤ (a : ℝ) ∧ (a : ℝ) ≤ (X : ℝ) ^ (ε / 4) * E ∧ a ∣ n
  let B4 := (Finset.Icc 1 (12 * X)).filter fun n ↦
    ∃ a : ℕ, (X : ℝ) ^ (ε / 2) / E ≤ (a : ℝ) ∧ (a : ℝ) ≤ (X : ℝ) ^ (ε / 2) * E ∧ a ∣ n
  let Diff := (Finset.Icc 1 (12 * X)).filter fun n ↦ gGood L n ≠ cApprox L j n
  -- Every n ∈ Diff has n ≥ X (for n < X, both gGood and cApprox are 0) and lies in B1a ∪ B1b ∪ B2 ∪ B3 ∪ B4
  have hDiff_geX : ∀ n ∈ Diff, (X : ℝ) ≤ (n : ℝ) := by
    intro n hn
    by_contra hlt
    push Not at hlt
    have hne : gGood L n ≠ cApprox L j n := (Finset.mem_filter.mp hn).2
    have hg0 : gGood L n = 0 := by
      unfold gGood; rw [ite_eq_right]; intro h
      have : (X : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp h.1).1
      linarith
    have hc0 : cApprox L j n = 0 := by
      unfold cApprox
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      by_contra hr
      obtain ⟨hmlo, _⟩ := rCoeff_ne_zero_bounds L j (sliceIdx L j q) (n / q) hr
      have hq_mem := Finset.mem_filter.mp hq
      have hq_slice : q ∈ primesInSlice L j (sliceIdx L j q) :=
        Finset.mem_filter.mpr ⟨hq_mem.1, hq_mem.2.1, rfl⟩
      obtain ⟨_, _, _, hqv_le, _⟩ := primesInSlice_bounds L j hq_slice
      have hqv_pos : (0 : ℝ) < sliceEndpoint L j (sliceIdx L j q) := by
        unfold sliceEndpoint
        have : (4 : ℝ) ≤ (L.P j : ℝ) := by exact_mod_cast L.hP_ge j
        linarith [le_max_left (L.P j : ℝ) (Real.exp ((sliceIdx L j q : ℝ) / (L.H j : ℝ)))]
      have hn_cast : (n : ℝ) = (q : ℝ) * ((n / q : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hq_mem.2.2).symm
      have hn_ge : (X : ℝ) ≤ (n : ℝ) := by
        rw [hn_cast]
        calc
          (X : ℝ) = sliceEndpoint L j (sliceIdx L j q) *
              ((X : ℝ) / sliceEndpoint L j (sliceIdx L j q)) := by field_simp [hqv_pos.ne']
          _ ≤ (q : ℝ) * ((n / q : ℕ) : ℝ) :=
            mul_le_mul hqv_le hmlo (by positivity) (by positivity)
      linarith
    exact hne (hg0.trans hc0.symm)
  have hDiff_sub : Diff ⊆ B1a ∪ (B1b ∪ (B2 ∪ (B3 ∪ B4))) := by
    intro n hn
    have hn_Icc := (Finset.mem_filter.mp hn).1
    have hne := (Finset.mem_filter.mp hn).2
    by_contra hnot
    simp only [Finset.mem_union, B1a, B1b, B2, B3, B4, Finset.mem_filter, hn_Icc, true_and,
      not_or] at hnot
    obtain ⟨h1a, h1b, h2', h3, h4⟩ := hnot
    exact hne (cApprox_eq_gGood_of_good L hε0 hε1 hX16 j h1a h1b h2' h3 h4).symm
  -- Cardinality bounds on each bad set
  have hB1a_card : (B1a.card : ℝ) ≤ 2 * (X : ℝ) / (L.H j : ℝ) + (X : ℝ) / (L.P j : ℝ) := by
    have hsub : B1a ⊆ Finset.Icc X ⌊(X : ℝ) * E⌋₊ := by
      intro n hn
      obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hlo, Nat.le_floor hhi⟩
    have hle : B1a.card ≤ ⌊(X : ℝ) * E⌋₊ + 1 - X := (Finset.card_le_card hsub).trans_eq (Nat.card_Icc _ _)
    have hX_le_fl : X ≤ ⌊(X : ℝ) * E⌋₊ := Nat.le_floor (by nlinarith)
    have hcast : (B1a.card : ℝ) ≤ (⌊(X : ℝ) * E⌋₊ : ℝ) + 1 - (X : ℝ) := by
      have h1 : (B1a.card : ℝ) ≤ ((⌊(X : ℝ) * E⌋₊ + 1 - X : ℕ) : ℝ) := by exact_mod_cast hle
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at h1
      exact h1
    have hfl : (⌊(X : ℝ) * E⌋₊ : ℝ) ≤ (X : ℝ) * E := Nat.floor_le (by positivity)
    have hE1 : E - 1 ≤ 2 / (L.H j : ℝ) := exp_one_div_sub_one_le (L.hH_pos j)
    have hmul : (X : ℝ) * (E - 1) ≤ 2 * (X : ℝ) / (L.H j : ℝ) := by
      calc (X : ℝ) * (E - 1) ≤ (X : ℝ) * (2 / (L.H j : ℝ)) := by gcongr
        _ = 2 * (X : ℝ) / (L.H j : ℝ) := by ring
    linarith
  have hB1b_card : (B1b.card : ℝ) ≤ 12 * (X : ℝ) / (L.H j : ℝ) + (X : ℝ) / (L.P j : ℝ) := by
    have hsub : B1b ⊆ Finset.Icc ⌈4 * (X : ℝ) / E⌉₊ ⌊4 * (X : ℝ) * E⌋₊ := by
      intro n hn
      obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hlo, Nat.le_floor hhi⟩
    have hle : B1b.card ≤ ⌊4 * (X : ℝ) * E⌋₊ + 1 - ⌈4 * (X : ℝ) / E⌉₊ :=
      (Finset.card_le_card hsub).trans_eq (Nat.card_Icc _ _)
    rcases lt_or_ge (⌊4 * (X : ℝ) * E⌋₊ + 1) ⌈4 * (X : ℝ) / E⌉₊ with hlt | hge
    · have : B1b.card = 0 := by omega
      rw [this, Nat.cast_zero]; positivity
    · have hcast : (B1b.card : ℝ) ≤ (⌊4 * (X : ℝ) * E⌋₊ : ℝ) + 1 - (⌈4 * (X : ℝ) / E⌉₊ : ℝ) := by
        have h1 : (B1b.card : ℝ) ≤ ((⌊4 * (X : ℝ) * E⌋₊ + 1 - ⌈4 * (X : ℝ) / E⌉₊ : ℕ) : ℝ) := by
          exact_mod_cast hle
        rw [Nat.cast_sub hge, Nat.cast_add, Nat.cast_one] at h1
        exact h1
      have hfl : (⌊4 * (X : ℝ) * E⌋₊ : ℝ) ≤ 4 * (X : ℝ) * E := Nat.floor_le (by positivity)
      have hcl : 4 * (X : ℝ) / E ≤ (⌈4 * (X : ℝ) / E⌉₊ : ℝ) := Nat.le_ceil _
      have hE1 : E - 1 ≤ 2 / (L.H j : ℝ) := exp_one_div_sub_one_le (L.hH_pos j)
      have hE2 : 1 - E⁻¹ ≤ 1 / (L.H j : ℝ) := one_sub_inv_exp_one_div_le (L.H j)
      have hEdiff : 4 * (X : ℝ) * E - 4 * (X : ℝ) / E ≤ 12 * (X : ℝ) / (L.H j : ℝ) := by
        have hrew : 4 * (X : ℝ) * E - 4 * (X : ℝ) / E = 4 * (X : ℝ) * ((E - 1) + (1 - E⁻¹)) := by
          rw [div_eq_mul_inv]; ring
        rw [hrew]
        calc
          4 * (X : ℝ) * ((E - 1) + (1 - E⁻¹))
            ≤ 4 * (X : ℝ) * (2 / (L.H j : ℝ) + 1 / (L.H j : ℝ)) := by
              exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 12 * (X : ℝ) / (L.H j : ℝ) := by ring
      linarith
  have hB2_card : (B2.card : ℝ) ≤ 24 * (X : ℝ) / (L.P j : ℝ) := by
    let Ps := (Finset.Ioc (L.P j) (L.Q j)).filter Nat.Prime
    have hsub : B2 ⊆ Ps.biUnion fun q ↦ (Finset.Icc 1 (12 * X)).filter (q ^ 2 ∣ ·) := by
      intro n hn
      simp only [B2, Ps, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Ioc] at hn ⊢
      obtain ⟨hnIcc, q, hqp, hPq, hqQ, hq2⟩ := hn
      exact ⟨q, ⟨⟨hPq, hqQ⟩, hqp⟩, hnIcc, hq2⟩
    have hnat : B2.card ≤ ∑ q ∈ Ps, #((Finset.Icc 1 (12 * X)).filter (q ^ 2 ∣ ·)) :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    calc
      (B2.card : ℝ) ≤ ∑ q ∈ Ps, (#((Finset.Icc 1 (12 * X)).filter (q ^ 2 ∣ ·)) : ℝ) := by
        exact_mod_cast hnat
      _ ≤ ∑ q ∈ Ps, (12 * (X : ℝ)) / ((q : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun q hq ↦ ?_
        have hq2_1 : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q (Finset.mem_filter.mp hq).2.pos
        simpa [Nat.cast_mul, Nat.cast_pow] using card_multiples_Icc_le (12 * X) (q ^ 2) hq2_1
      _ = 12 * (X : ℝ) * ∑ q ∈ Ps, (1 : ℝ) / ((q : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 12 * (X : ℝ) * (2 / (L.P j : ℝ)) := by
        gcongr
        exact prime_recip_sq_sum_le (L.P j) (L.Q j) (by have := L.hP_ge j; omega)
      _ = 24 * (X : ℝ) / (L.P j : ℝ) := by ring
  have hB3_card : (B3.card : ℝ) ≤ 24 * (X : ℝ) / (L.H j : ℝ) + 120 * (X : ℝ) / (L.P j : ℝ) :=
    card_div_by_window_le (L.hH_pos j) (L.hP_ge j) hX16 hP_le_X4
  have hB4_card : (B4.card : ℝ) ≤ 24 * (X : ℝ) / (L.H j : ℝ) + 120 * (X : ℝ) / (L.P j : ℝ) :=
    card_div_by_window_le (L.hH_pos j) (L.hP_ge j) (by linarith) hP_le_X2
  have hDiff_card :
      (Diff.card : ℝ) ≤ 266 * (1 / (L.H j : ℝ) + 1 / (L.P j : ℝ)) * (X : ℝ) := by
    have hnat : Diff.card ≤ B1a.card + B1b.card + B2.card + B3.card + B4.card := by
      calc
        Diff.card ≤ (B1a ∪ (B1b ∪ (B2 ∪ (B3 ∪ B4)))).card := Finset.card_le_card hDiff_sub
        _ ≤ B1a.card + (B1b ∪ (B2 ∪ (B3 ∪ B4))).card := Finset.card_union_le _ _
        _ ≤ B1a.card + (B1b.card + (B2 ∪ (B3 ∪ B4)).card) := by gcongr; exact Finset.card_union_le _ _
        _ ≤ B1a.card + (B1b.card + (B2.card + (B3 ∪ B4).card)) := by
            gcongr; exact Finset.card_union_le _ _
        _ ≤ B1a.card + (B1b.card + (B2.card + (B3.card + B4.card))) := by
            gcongr; exact Finset.card_union_le _ _
        _ = B1a.card + B1b.card + B2.card + B3.card + B4.card := by omega
    have hcast : (Diff.card : ℝ) ≤
        (B1a.card : ℝ) + (B1b.card : ℝ) + (B2.card : ℝ) + (B3.card : ℝ) + (B4.card : ℝ) := by
      exact_mod_cast hnat
    have hHsum : 2 * (X : ℝ) / (L.H j : ℝ) + 12 * (X : ℝ) / (L.H j : ℝ) +
        24 * (X : ℝ) / (L.H j : ℝ) + 24 * (X : ℝ) / (L.H j : ℝ) =
        62 * (X : ℝ) / (L.H j : ℝ) := by ring
    have hPsum : (X : ℝ) / (L.P j : ℝ) + (X : ℝ) / (L.P j : ℝ) + 24 * (X : ℝ) / (L.P j : ℝ) +
        120 * (X : ℝ) / (L.P j : ℝ) + 120 * (X : ℝ) / (L.P j : ℝ) =
        266 * (X : ℝ) / (L.P j : ℝ) := by ring
    have h62 : (62 : ℝ) * (X : ℝ) / (L.H j : ℝ) ≤ 266 * (X : ℝ) / (L.H j : ℝ) := by
      gcongr; norm_num
    have hring :
        266 * (X : ℝ) / (L.H j : ℝ) + 266 * (X : ℝ) / (L.P j : ℝ) =
          266 * (1 / (L.H j : ℝ) + 1 / (L.P j : ℝ)) * (X : ℝ) := by ring
    linarith
  -- Bound the L² sum over Finset.Icc 1 (12 * X) by Diff.card / X^2
  calc
    ∑ n ∈ Finset.Icc 1 (12 * X),
        ‖(((gGood L n - cApprox L j n) / (n : ℝ) : ℝ) : ℂ)‖ ^ 2
      = ∑ n ∈ Diff, ((gGood L n - cApprox L j n) / (n : ℝ)) ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        by_cases h : gGood L n = cApprox L j n
        · simp [h]
        · rw [ite_eq_left h]
    _ ≤ ∑ _n ∈ Diff, (1 / (X : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hdiff_abs : |gGood L n - cApprox L j n| ≤ 1 := by
          rw [abs_le]
          have hg0 := gGood_nonneg L n
          have hg1 := gGood_le_one L n
          have hc0 := cApprox_nonneg L j n
          have hc1 := cApprox_le_one L hε0 hε1 hX16 j n
          constructor <;> linarith
        have hn_geX := hDiff_geX n hn
        have hdiv : |(gGood L n - cApprox L j n) / (n : ℝ)| ≤ 1 / (X : ℝ) := by
          rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < (n : ℝ))]
          exact div_le_div₀ zero_le_one hdiff_abs hXpos hn_geX
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hdiv 2
        simpa [sq_abs, div_pow] using hsq
    _ = (Diff.card : ℝ) / (X : ℝ) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ (266 * (1 / (L.H j : ℝ) + 1 / (L.P j : ℝ)) * (X : ℝ)) / (X : ℝ) ^ 2 := by gcongr
    _ = 266 * (1 / (L.H j : ℝ) + 1 / (L.P j : ℝ)) / (X : ℝ) := by
        field_simp [hXpos.ne']

private lemma dirPolyReal_gGood_eq_dirPoly {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (hX : 1 ≤ X) (t : ℝ) :
    dirPolyReal (gGood L) X t =
      dirPoly (fun n ↦ ((gGood L n / (n : ℝ) : ℝ) : ℂ)) (12 * X) t := by
  unfold dirPolyReal dirPoly
  have hsub : Finset.Icc X (4 * X) ⊆ Finset.Icc 1 (12 * X) :=
    Finset.Icc_subset_Icc hX (by omega)
  rw [← Finset.sum_subset hsub]
  intro n _ hnot
  have hg0 : gGood L n = 0 := by
    unfold gGood; rw [ite_eq_right]; intro h; exact hnot h.1
  simp [hg0]

/- ### Section 4: Partial-Injection LCM Lemma for Prime Tuples -/

private lemma exists_partial_inj_lcm :
    ∀ {m n : ℕ} (p : Fin m → ℕ) (q : Fin n → ℕ),
      (∀ i, (p i).Prime) → (∀ j, (q j).Prime) →
      ∃ f : Fin m → Option (Fin n),
        (∀ i₁ i₂ j, f i₁ = some j → f i₂ = some j → i₁ = i₂) ∧
        (∀ i j, f i = some j → p i = q j) ∧
        Nat.lcm (∏ i, p i) (∏ j, q j) =
          (∏ i, p i) * ∏ j ∈ Finset.univ.filter (fun j ↦ ∀ i, f i ≠ some j), q j := by
  intro m
  induction m with
  | zero =>
    intro n p q _ _
    refine ⟨Fin.elim0, fun i₁ ↦ i₁.elim0, fun i ↦ i.elim0, ?_⟩
    simp
  | succ m ih =>
    intro n p q hp hq
    let p' : Fin m → ℕ := fun i ↦ p i.castSucc
    obtain ⟨f', hf'_inj, hf'_eq, hf'_lcm⟩ := ih p' q (fun i ↦ hp i.castSucc) hq
    let r : ℕ := p (Fin.last m)
    have hr : r.Prime := hp (Fin.last m)
    let U' : Finset (Fin n) := Finset.univ.filter (fun j ↦ ∀ i : Fin m, f' i ≠ some j)
    let P' : ℕ := ∏ i : Fin m, p' i
    let Q : ℕ := ∏ j : Fin n, q j
    have hP'_prod : (∏ i : Fin (m + 1), p i) = P' * r := Fin.prod_univ_castSucc p
    have hP'_pos : 0 < P' := Finset.prod_pos fun i _ ↦ (hp i.castSucc).pos
    by_cases hmatch : ∃ j₀ ∈ U', q j₀ = r
    · obtain ⟨j₀, hj₀_U', hqj₀⟩ := hmatch
      have hj₀_free : ∀ i : Fin m, f' i ≠ some j₀ := (Finset.mem_filter.mp hj₀_U').2
      let f : Fin (m + 1) → Option (Fin n) := Fin.snoc f' (some j₀)
      have hf_inj : ∀ i₁ i₂ j, f i₁ = some j → f i₂ = some j → i₁ = i₂ := by
        intro i₁ i₂ j
        refine Fin.lastCases ?_ (fun a₁ ↦ ?_) i₁ <;> refine Fin.lastCases ?_ (fun a₂ ↦ ?_) i₂
        · intro _ _; rfl
        · intro h1 h2
          simp only [f, Fin.snoc_last, Fin.snoc_castSucc] at h1 h2
          have hj : j₀ = j := Option.some.inj h1
          subst hj
          exact absurd h2 (hj₀_free a₂)
        · intro h1 h2
          simp only [f, Fin.snoc_last, Fin.snoc_castSucc] at h1 h2
          have hj : j₀ = j := Option.some.inj h2
          subst hj
          exact absurd h1 (hj₀_free a₁)
        · intro h1 h2
          simp only [f, Fin.snoc_castSucc] at h1 h2
          exact congrArg Fin.castSucc (hf'_inj a₁ a₂ j h1 h2)
      have hf_eq : ∀ i j, f i = some j → p i = q j := by
        intro i j
        refine Fin.lastCases ?_ (fun a ↦ ?_) i
        · intro hij
          simp only [f, Fin.snoc_last] at hij
          have hj : j₀ = j := Option.some.inj hij
          subst hj
          exact hqj₀.symm
        · intro hij
          simp only [f, Fin.snoc_castSucc] at hij
          exact hf'_eq a j hij
      have hU_eq : Finset.univ.filter (fun j ↦ ∀ i : Fin (m + 1), f i ≠ some j) = U'.erase j₀ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, U']
        constructor
        · intro h
          refine ⟨?_, fun i ↦ by simpa [f] using h i.castSucc⟩
          intro hj
          subst hj
          exact h (Fin.last m) (by simp [f])
        · rintro ⟨hne, hrest⟩ i
          refine Fin.lastCases ?_ (fun a ↦ ?_) i
          · simp [f, Ne.symm hne]
          · simpa [f] using hrest a
      have hU'_prod : (∏ j ∈ U', q j) = r * ∏ j ∈ U'.erase j₀, q j := by
        rw [← Finset.mul_prod_erase U' q hj₀_U', hqj₀]
      have hlcm_eq : Nat.lcm (P' * r) Q = Nat.lcm P' Q := by
        apply Nat.dvd_antisymm
        · refine Nat.lcm_dvd ?_ (Nat.dvd_lcm_right P' Q)
          rw [hf'_lcm, hU'_prod]
          exact ⟨∏ j ∈ U'.erase j₀, q j, by ring⟩
        · exact Nat.lcm_dvd ((dvd_mul_right P' r).trans (Nat.dvd_lcm_left _ _))
            (Nat.dvd_lcm_right _ _)
      refine ⟨f, hf_inj, hf_eq, ?_⟩
      rw [hP'_prod, hU_eq, hlcm_eq, hf'_lcm, hU'_prod]
      ring
    · push Not at hmatch
      let f : Fin (m + 1) → Option (Fin n) := Fin.snoc f' none
      have hf_inj : ∀ i₁ i₂ j, f i₁ = some j → f i₂ = some j → i₁ = i₂ := by
        intro i₁ i₂ j
        refine Fin.lastCases ?_ (fun a₁ ↦ ?_) i₁ <;> refine Fin.lastCases ?_ (fun a₂ ↦ ?_) i₂
        · intro _ _; rfl
        · intro h1 _; simp [f] at h1
        · intro _ h2; simp [f] at h2
        · intro h1 h2
          simp only [f, Fin.snoc_castSucc] at h1 h2
          exact congrArg Fin.castSucc (hf'_inj a₁ a₂ j h1 h2)
      have hf_eq : ∀ i j, f i = some j → p i = q j := by
        intro i j
        refine Fin.lastCases ?_ (fun a ↦ ?_) i
        · intro hij; simp [f] at hij
        · intro hij
          simp only [f, Fin.snoc_castSucc] at hij
          exact hf'_eq a j hij
      have hU_eq : Finset.univ.filter (fun j ↦ ∀ i : Fin (m + 1), f i ≠ some j) = U' := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, U']
        constructor
        · intro h i
          simpa [f] using h i.castSucc
        · intro h i
          refine Fin.lastCases ?_ (fun a ↦ ?_) i
          · simp [f]
          · simpa [f] using h a
      let M : ℕ := ∏ j ∈ U', q j
      have hcop : Nat.Coprime r M := by
        refine Nat.Coprime.prod_right fun j hj ↦ ?_
        exact (Nat.coprime_primes hr (hq j)).mpr (Ne.symm (hmatch j hj))
      have hlcm_eq : Nat.lcm (P' * r) Q = (P' * r) * M := by
        apply Nat.dvd_antisymm
        · refine Nat.lcm_dvd (dvd_mul_right _ _) ?_
          have hQ_dvd : Q ∣ P' * M := by
            rw [← hf'_lcm]
            exact Nat.dvd_lcm_right P' Q
          exact hQ_dvd.trans ⟨r, by ring⟩
        · have hPr_dvd : P' * r ∣ Nat.lcm (P' * r) Q := Nat.dvd_lcm_left _ _
          obtain ⟨t, ht⟩ := hPr_dvd
          have hPM_dvd : P' * M ∣ Nat.lcm (P' * r) Q := by
            rw [← hf'_lcm]
            exact Nat.lcm_dvd ((dvd_mul_right P' r).trans (Nat.dvd_lcm_left _ _))
              (Nat.dvd_lcm_right _ _)
          rw [ht] at hPM_dvd
          have hM_dvd_rt : M ∣ r * t := by
            have h1 : P' * M ∣ P' * (r * t) := by
              simpa [mul_assoc] using hPM_dvd
            exact (Nat.mul_dvd_mul_iff_left hP'_pos).mp h1
          have hM_dvd_t : M ∣ t := hcop.symm.dvd_of_dvd_mul_left hM_dvd_rt
          obtain ⟨s, rfl⟩ := hM_dvd_t
          exact ⟨s, by rw [ht]; ring⟩
      refine ⟨f, hf_inj, hf_eq, ?_⟩
      rw [hP'_prod, hU_eq, hlcm_eq]

private lemma sum_prod_piFinset {R : Type*} [CommSemiring R] {k : ℕ} (S : Finset ℕ)
    (g : Fin k → ℕ → R) :
    ∑ q ∈ Fintype.piFinset (fun _ : Fin k ↦ S), ∏ j : Fin k, g j (q j) =
      ∏ j : Fin k, ∑ r ∈ S, g j r := by
  have h1 : (∏ j : Fin k, ∑ r ∈ S, g j r) = ∏ j : Fin k, ∑ r : S, g j r.1 :=
    Finset.prod_congr rfl fun j _ ↦ (Finset.sum_coe_sort S (g j)).symm
  rw [h1, Fintype.prod_sum]
  symm
  refine Finset.sum_bij (fun (q : Fin k → S) _ (j : Fin k) ↦ (q j).1) ?_ ?_ ?_ ?_
  · intro q _
    exact Fintype.mem_piFinset.mpr fun j ↦ (q j).2
  · intro q₁ _ q₂ _ h
    funext j
    exact Subtype.ext (congrFun h j)
  · intro q hq
    refine ⟨fun j ↦ ⟨q j, Fintype.mem_piFinset.mp hq j⟩, Finset.mem_univ _, rfl⟩
  · intro _ _
    rfl

private lemma sum_inv_lcm_prime_tuples_le (k : ℕ) (S : Finset ℕ)
    (hS_prime : ∀ r ∈ S, r.Prime)
    (hS_sum : ∑ r ∈ S, (1 : ℝ) / (r : ℝ) ≤ 1) :
    let Sk := Fintype.piFinset fun _ : Fin k ↦ S
    ∑ p ∈ Sk, ∑ q ∈ Sk, (1 : ℝ) / (Nat.lcm (∏ i, p i) (∏ j, q j) : ℝ) ≤
      ((k + 1 : ℕ) : ℝ) ^ k := by
  open scoped Classical in
  intro Sk
  let Pinj : Finset (Fin k → Option (Fin k)) :=
    Finset.univ.filter fun f ↦ ∀ i₁ i₂ j, f i₁ = some j → f i₂ = some j → i₁ = i₂
  let U : (Fin k → Option (Fin k)) → Finset (Fin k) :=
    fun f ↦ Finset.univ.filter fun j ↦ ∀ i : Fin k, f i ≠ some j
  -- Pointwise bound: sum over all partial injections dominates the single witness
  have hpt : ∀ p ∈ Sk, ∀ q ∈ Sk,
      (1 : ℝ) / (Nat.lcm (∏ i, p i) (∏ j, q j) : ℝ) ≤
        ∑ f ∈ Pinj,
          if (∀ i j, f i = some j → p i = q j) then
            (1 : ℝ) / ((∏ i, (p i : ℝ)) * ∏ j ∈ U f, (q j : ℝ))
          else 0 := by
    intro p hp q hq
    have hp_prime : ∀ i, (p i).Prime := fun i ↦ hS_prime (p i) (Fintype.mem_piFinset.mp hp i)
    have hq_prime : ∀ j, (q j).Prime := fun j ↦ hS_prime (q j) (Fintype.mem_piFinset.mp hq j)
    obtain ⟨f₀, hf₀_inj, hf₀_eq, hf₀_lcm⟩ := exists_partial_inj_lcm p q hp_prime hq_prime
    have hf₀_mem : f₀ ∈ Pinj := Finset.mem_filter.mpr ⟨Finset.mem_univ f₀, hf₀_inj⟩
    calc
      (1 : ℝ) / (Nat.lcm (∏ i, p i) (∏ j, q j) : ℝ)
        = (if (∀ i j, f₀ i = some j → p i = q j) then
            (1 : ℝ) / ((∏ i, (p i : ℝ)) * ∏ j ∈ U f₀, (q j : ℝ))
          else 0) := by
            rw [ite_eq_left hf₀_eq, hf₀_lcm]
            push_cast
            rfl
      _ ≤ ∑ f ∈ Pinj,
            (if (∀ i j, f i = some j → p i = q j) then
              (1 : ℝ) / ((∏ i, (p i : ℝ)) * ∏ j ∈ U f, (q j : ℝ))
            else 0) :=
          Finset.single_le_sum
            (f := fun f ↦ if (∀ i j, f i = some j → p i = q j) then
              (1 : ℝ) / ((∏ i, (p i : ℝ)) * ∏ j ∈ U f, (q j : ℝ)) else 0)
            (fun f _ ↦ by split_ifs <;> positivity) hf₀_mem
  -- For fixed f ∈ Pinj and p ∈ Sk, the sum over q ∈ Sk is ≤ 1 / ∏ i, p i
  have hinner : ∀ f ∈ Pinj, ∀ p ∈ Sk,
      ∑ q ∈ Sk,
        (if (∀ i j, f i = some j → p i = q j) then
          (1 : ℝ) / ((∏ i, (p i : ℝ)) * ∏ j ∈ U f, (q j : ℝ))
        else 0) ≤
        (1 : ℝ) / (∏ i, (p i : ℝ)) := by
    intro f hf p hp
    have hf_inj := (Finset.mem_filter.mp hf).2
    let g : Fin k → ℕ → ℝ := fun j r ↦
      if h : ∃ i, f i = some j then (if r = p h.choose then 1 else 0)
      else (1 : ℝ) / (r : ℝ)
    have hprod_eq : ∀ q : Fin k → ℕ,
        (if (∀ i j, f i = some j → p i = q j) then
          (1 : ℝ) / (∏ j ∈ U f, (q j : ℝ))
        else 0) = ∏ j : Fin k, g j (q j) := by
      intro q
      by_cases hcond : ∀ i j, f i = some j → p i = q j
      · rw [ite_eq_left hcond, one_div, ← Finset.prod_inv_distrib]
        have hsplit : (∏ j : Fin k, g j (q j)) =
            (∏ j ∈ U f, g j (q j)) * ∏ j ∈ (Finset.univ : Finset (Fin k)) \ U f, g j (q j) := by
          rw [← Finset.prod_union disjoint_sdiff_self_right,
            Finset.union_sdiff_of_subset (Finset.subset_univ _)]
        rw [hsplit]
        have h1 : ∏ j ∈ U f, g j (q j) = ∏ j ∈ U f, ((q j : ℝ))⁻¹ := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hno : ¬ ∃ i, f i = some j := by
            push Not
            exact (Finset.mem_filter.mp hj).2
          simp [g, hno, one_div]
        have h2 : ∏ j ∈ (Finset.univ : Finset (Fin k)) \ U f, g j (q j) = 1 := by
          refine Finset.prod_eq_one fun j hj ↦ ?_
          have hex : ∃ i, f i = some j := by
            have hnot := (Finset.mem_sdiff.mp hj).2
            simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
              not_not] at hnot
            exact hnot
          have hEq : q j = p hex.choose := (hcond hex.choose j hex.choose_spec).symm
          simp [g, hex, hEq]
        rw [h1, h2, mul_one]
      · rw [ite_eq_right hcond]
        push Not at hcond
        obtain ⟨i, j, hij, hne⟩ := hcond
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        have hex : ∃ i', f i' = some j := ⟨i, hij⟩
        have hch : hex.choose = i := hf_inj hex.choose i j hex.choose_spec hij
        have hne' : q j ≠ p hex.choose := by rw [hch]; exact Ne.symm hne
        simp [g, hex, hne']
    have hq_sum_le :
        ∑ q ∈ Sk,
          (if (∀ i j, f i = some j → p i = q j) then
            (1 : ℝ) / (∏ j ∈ U f, (q j : ℝ))
          else 0) ≤ 1 := by
      simp_rw [hprod_eq]
      rw [sum_prod_piFinset S g]
      calc
        ∏ j : Fin k, ∑ r ∈ S, g j r
          ≤ ∏ _j : Fin k, (1 : ℝ) := by
            refine Finset.prod_le_prod₀ (fun j _ ↦ Finset.sum_nonneg fun r _ ↦ ?_) fun j _ ↦ ?_
            · dsimp only [g]
              split_ifs <;> positivity
            · by_cases hex : ∃ i, f i = some j
              · have hmem : p hex.choose ∈ S := Fintype.mem_piFinset.mp hp hex.choose
                have hsum1 : ∑ r ∈ S, g j r = 1 := by
                  simp only [g, dite_eq_left hex]
                  rw [Finset.sum_ite_eq' S (p hex.choose), ite_eq_left hmem]
                exact hsum1.le
              · have hsumS : ∑ r ∈ S, g j r = ∑ r ∈ S, (1 : ℝ) / (r : ℝ) := by
                  refine Finset.sum_congr rfl fun r _ ↦ by simp [g, hex]
                rw [hsumS]
                exact hS_sum
        _ = 1 := by simp
    have hfactor :
        ∑ q ∈ Sk,
          (if (∀ i j, f i = some j → p i = q j) then
            (1 : ℝ) / ((∏ i, (p i : ℝ)) * ∏ j ∈ U f, (q j : ℝ))
          else 0) =
        ((1 : ℝ) / (∏ i, (p i : ℝ))) *
          ∑ q ∈ Sk,
            (if (∀ i j, f i = some j → p i = q j) then
              (1 : ℝ) / (∏ j ∈ U f, (q j : ℝ))
            else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      split_ifs <;> ring
    rw [hfactor]
    have hPpos : 0 ≤ (1 : ℝ) / (∏ i, (p i : ℝ)) := by positivity
    calc
      ((1 : ℝ) / (∏ i, (p i : ℝ))) * _ ≤ ((1 : ℝ) / (∏ i, (p i : ℝ))) * 1 :=
        mul_le_mul_of_nonneg_left hq_sum_le hPpos
      _ = (1 : ℝ) / (∏ i, (p i : ℝ)) := mul_one _
  -- Sum over p ∈ Sk of 1 / ∏ i, p i is ≤ 1
  have hp_sum_le : ∑ p ∈ Sk, (1 : ℝ) / (∏ i, (p i : ℝ)) ≤ 1 := by
    have hprod : ∑ p ∈ Sk, (1 : ℝ) / (∏ i, (p i : ℝ)) =
        ∏ _i : Fin k, ∑ r ∈ S, (1 : ℝ) / (r : ℝ) := by
      rw [← sum_prod_piFinset S (fun (_ : Fin k) (r : ℕ) ↦ (1 : ℝ) / (r : ℝ))]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ by rw [one_div]
    rw [hprod]
    calc
      ∏ _i : Fin k, ∑ r ∈ S, (1 : ℝ) / (r : ℝ)
        ≤ ∏ _i : Fin k, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
            fun _ _ ↦ hS_sum
      _ = 1 := by simp
  -- Card of Pinj is ≤ (k + 1)^k
  have hPinj_card : (Pinj.card : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ k := by
    have h1 : Pinj.card ≤ Fintype.card (Fin k → Option (Fin k)) :=
      Finset.card_le_univ Pinj
    have h2 : Fintype.card (Fin k → Option (Fin k)) = (k + 1) ^ k := by
      simp [Fintype.card_option, Fintype.card_fin]
    exact_mod_cast (h1.trans_eq h2)
  -- Assemble the full sum bound
  calc
    ∑ p ∈ Sk, ∑ q ∈ Sk, (1 : ℝ) / (Nat.lcm (∏ i, p i) (∏ j, q j) : ℝ)
      ≤ ∑ p ∈ Sk, ∑ q ∈ Sk, ∑ f ∈ Pinj,
          (if (∀ i j, f i = some j → p i = q j) then
            (1 : ℝ) / ((∏ i, (p i : ℝ)) * ∏ j ∈ U f, (q j : ℝ))
          else 0) :=
        Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ hpt p hp q hq
    _ = ∑ f ∈ Pinj, ∑ p ∈ Sk, ∑ q ∈ Sk,
          (if (∀ i j, f i = some j → p i = q j) then
            (1 : ℝ) / ((∏ i, (p i : ℝ)) * ∏ j ∈ U f, (q j : ℝ))
          else 0) := by
        calc
          ∑ p ∈ Sk, ∑ q ∈ Sk, ∑ f ∈ Pinj,
              (if (∀ i j, f i = some j → p i = q j) then
                (1 : ℝ) / ((∏ i, (p i : ℝ)) * ∏ j ∈ U f, (q j : ℝ))
              else 0)
            = ∑ p ∈ Sk, ∑ f ∈ Pinj, ∑ q ∈ Sk,
                (if (∀ i j, f i = some j → p i = q j) then
                  (1 : ℝ) / ((∏ i, (p i : ℝ)) * ∏ j ∈ U f, (q j : ℝ))
                else 0) := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ f ∈ Pinj, ∑ p ∈ Sk, ∑ q ∈ Sk,
                (if (∀ i j, f i = some j → p i = q j) then
                  (1 : ℝ) / ((∏ i, (p i : ℝ)) * ∏ j ∈ U f, (q j : ℝ))
                else 0) := Finset.sum_comm
    _ ≤ ∑ _f ∈ Pinj, (1 : ℝ) := by
        refine Finset.sum_le_sum fun f hf ↦ ?_
        exact (Finset.sum_le_sum fun p hp ↦ hinner f hf p hp).trans hp_sum_le
    _ = (Pinj.card : ℝ) := by simp
    _ ≤ ((k + 1 : ℕ) : ℝ) ^ k := hPinj_card

/- ### Section 5: Scale-by-Scale Ramaré Bounds and `integral_T_and_U_split` -/

private lemma continuous_dirPoly_local (a : ℕ → ℂ) (N : ℕ) : Continuous (dirPoly a N) := by
  unfold dirPoly
  refine continuous_finsetSum _ fun _ _ ↦ ?_
  refine continuous_const.mul (Complex.continuous_exp.comp ?_)
  exact ((Complex.continuous_ofReal.neg.mul continuous_const).mul continuous_const)

private lemma continuous_R_poly {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) (v : ℕ) : Continuous (R_poly L j v) := by
  unfold R_poly
  refine continuous_finsetSum _ fun _ _ ↦ ?_
  refine continuous_const.mul (Complex.continuous_exp.comp ?_)
  exact ((Complex.continuous_ofReal.neg.mul continuous_const).mul continuous_const)

private lemma setIntegral_le_intervalIntegral_zero {S : Set ℝ} {T₁ Tmax : ℝ}
    (hT₁ : 1 ≤ T₁) (hT : T₁ ≤ Tmax) (hS : S ⊆ Set.Icc T₁ Tmax)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ t, 0 ≤ f t) :
    ∫ t in S, f t ≤ ∫ t in (0 : ℝ)..Tmax, f t := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  have hsub : S ⊆ Set.Ioc 0 Tmax := fun t ht ↦ by
    have hIcc := hS ht
    exact ⟨by linarith [hIcc.1], hIcc.2⟩
  exact MeasureTheory.setIntegral_mono_set
    ((hf_cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
    (Filter.Eventually.of_forall hf_nn)
    (Filter.Eventually.of_forall hsub)

private lemma dirPoly_sub (a b : ℕ → ℂ) (N : ℕ) (t : ℝ) :
    dirPoly a N t - dirPoly b N t = dirPoly (fun n ↦ a n - b n) N t := by
  unfold dirPoly
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

private lemma ramare_error_integral_le {X : ℕ} {ε αTop T₁ Tmax C_mvt : ℝ}
    (L : ScaleLadder X ε αTop)
    (hC_mvt : 0 < C_mvt)
    (hmvt : ∀ (T : ℝ) (N : ℕ) (a : ℕ → ℂ), 0 < T → 1 ≤ N →
      ∫ t in (0 : ℝ)..T, ‖dirPoly a N t‖ ^ 2 ≤
        C_mvt * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hX16 : 16 ≤ (X : ℝ) ^ (ε / 4))
    (hT₁ : 1 ≤ T₁) (hT : T₁ ≤ Tmax) (hTmax : Tmax ≤ (X : ℝ))
    (j : Fin L.J) :
    ∫ t in T_set L T₁ Tmax j,
      ‖dirPolyReal (gGood L) X t - ∑ v ∈ sliceRange L j, Q_poly L j v t * R_poly L j v t‖ ^ 2 ≤
      3458 * C_mvt * (1 / (L.H j : ℝ) + 1 / (L.P j : ℝ)) := by
  obtain ⟨_, _, hX256, _, _⟩ := X_rpow_facts hε0 hε1 hX16
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hX1 : 1 ≤ X := by
    have : (1 : ℝ) ≤ (X : ℝ) := by linarith
    exact_mod_cast this
  let coeff : ℕ → ℂ := fun n ↦ (((gGood L n - cApprox L j n) / (n : ℝ) : ℝ) : ℂ)
  have heq : ∀ t : ℝ,
      dirPolyReal (gGood L) X t - ∑ v ∈ sliceRange L j, Q_poly L j v t * R_poly L j v t =
        dirPoly coeff (12 * X) t := by
    intro t
    rw [dirPolyReal_gGood_eq_dirPoly L hX1 t, sum_Q_mul_R_eq_dirPoly L hε0 hε1 hX16 j t,
      dirPoly_sub]
    unfold dirPoly
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    congr 1
    dsimp only [coeff]
    push_cast
    ring
  simp_rw [heq]
  have hsub : T_set L T₁ Tmax j ⊆ Set.Icc T₁ Tmax := fun _ ht ↦ ht.1
  have hle1 : ∫ t in T_set L T₁ Tmax j, ‖dirPoly coeff (12 * X) t‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..Tmax, ‖dirPoly coeff (12 * X) t‖ ^ 2 :=
    setIntegral_le_intervalIntegral_zero hT₁ hT hsub
      (((continuous_dirPoly_local coeff (12 * X)).norm).pow 2) (fun _ ↦ sq_nonneg _)
  have hle2 := hmvt Tmax (12 * X) coeff (by linarith) (by omega)
  have hl2 := ramare_error_l2_sum_le L hε0 hε1 hX16 j
  have hT_bound : Tmax + ((12 * X : ℕ) : ℝ) ≤ 13 * (X : ℝ) := by
    push_cast; linarith
  calc
    ∫ t in T_set L T₁ Tmax j, ‖dirPoly coeff (12 * X) t‖ ^ 2
      ≤ ∫ t in (0 : ℝ)..Tmax, ‖dirPoly coeff (12 * X) t‖ ^ 2 := hle1
    _ ≤ C_mvt * (Tmax + ((12 * X : ℕ) : ℝ)) *
          ∑ n ∈ Finset.Icc 1 (12 * X), ‖coeff n‖ ^ 2 := hle2
    _ ≤ C_mvt * (13 * (X : ℝ)) *
          (266 * (1 / (L.H j : ℝ) + 1 / (L.P j : ℝ)) / (X : ℝ)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hT_bound hC_mvt.le) hl2
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    _ = 3458 * C_mvt * (1 / (L.H j : ℝ) + 1 / (L.P j : ℝ)) := by
        field_simp [hXpos.ne']
        ring

private lemma R_poly_jZero_integral_le {X : ℕ} {ε αTop T₁ Tmax C_mvt : ℝ}
    (L : ScaleLadder X ε αTop)
    (hC_mvt : 0 < C_mvt)
    (hmvt : ∀ (T : ℝ) (N : ℕ) (a : ℕ → ℂ), 0 < T → 1 ≤ N →
      ∫ t in (0 : ℝ)..T, ‖dirPoly a N t‖ ^ 2 ≤
        C_mvt * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hX16 : 16 ≤ (X : ℝ) ^ (ε / 4))
    (hT₁ : 1 ≤ T₁) (hT : T₁ ≤ Tmax)
    (hTQ0 : Tmax * (L.Q L.jZero : ℝ) ≤ (X : ℝ))
    {v : ℕ} (hv : v ∈ sliceRange L L.jZero) :
    ∫ t in (0 : ℝ)..Tmax, ‖R_poly L L.jZero v t‖ ^ 2 ≤ 20 * C_mvt := by
  obtain ⟨_, _, hX256, _, _⟩ := X_rpow_facts hε0 hε1 hX16
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  set qv : ℝ := sliceEndpoint L L.jZero v
  obtain ⟨hP_qv, hqv_Q⟩ := sliceEndpoint_bounds L L.jZero hv
  have hqv_ge4 : (4 : ℝ) ≤ qv := (by exact_mod_cast L.hP_ge L.jZero : (4 : ℝ) ≤ (L.P L.jZero : ℝ)).trans hP_qv
  have hqv_pos : (0 : ℝ) < qv := by linarith
  have hT_qv : Tmax * qv ≤ (X : ℝ) :=
    (mul_le_mul_of_nonneg_left hqv_Q (by linarith)).trans hTQ0
  have hT_le_div : Tmax ≤ (X : ℝ) / qv := (le_div_iff₀ hqv_pos).mpr hT_qv
  let Mv : ℕ := ⌊4 * (X : ℝ) / qv⌋₊
  have hMv_ge1 : 1 ≤ Mv := by
    have h4 : (4 : ℝ) ≤ 4 * (X : ℝ) / qv := by
      have : (1 : ℝ) ≤ (X : ℝ) / qv := by linarith
      rw [mul_div_assoc]
      linarith
    have : 4 ≤ Mv := Nat.le_floor h4
    omega
  have hMv_le4X : Mv ≤ 4 * X := by
    have h1 : (Mv : ℝ) ≤ 4 * (X : ℝ) / qv := Nat.floor_le (by positivity)
    have h2 : 4 * (X : ℝ) / qv ≤ (X : ℝ) := by
      rw [div_le_iff₀ hqv_pos]; nlinarith
    have h3 : (Mv : ℝ) ≤ ((4 * X : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h3
  let aR : ℕ → ℂ := fun m ↦ ((rCoeff L L.jZero v m / (m : ℝ) : ℝ) : ℂ)
  have hR_eq : ∀ t : ℝ, R_poly L L.jZero v t = dirPoly aR Mv t := by
    intro t
    unfold R_poly dirPoly
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hMv_le4X) ?_
    intro m hm hnot
    have hm_gt : Mv < m := by
      simp only [Finset.mem_Icc] at hm hnot
      omega
    have hm_gt_real : 4 * (X : ℝ) / qv < (m : ℝ) := by
      have h1 : 4 * (X : ℝ) / qv < (Mv : ℝ) + 1 := Nat.lt_floor_add_one (4 * (X : ℝ) / qv)
      have h2 : (Mv : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hm_gt
      linarith
    have hr0 : rCoeff L L.jZero v m = 0 := by
      by_contra hne
      have hmhi := (rCoeff_ne_zero_bounds L L.jZero v m hne).2
      linarith
    simp [aR, hr0]
  simp_rw [hR_eq]
  have hmvt_app := hmvt Tmax Mv aR (by linarith) hMv_ge1
  have hl2 : ∑ m ∈ Finset.Icc 1 Mv, ‖aR m‖ ^ 2 ≤ 4 * qv / (X : ℝ) := by
    calc
      ∑ m ∈ Finset.Icc 1 Mv, ‖aR m‖ ^ 2
        ≤ ∑ _m ∈ Finset.Icc 1 Mv, (qv / (X : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          dsimp only [aR]
          rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
          by_cases hr0 : rCoeff L L.jZero v m = 0
          · simp [hr0]; positivity
          · obtain ⟨hmlo, _⟩ := rCoeff_ne_zero_bounds L L.jZero v m hr0
            have hr_nn := rCoeff_nonneg L L.jZero v m
            have hr_le1 := rCoeff_le_one L hε0 hε1 hX16 L.jZero hv m
            have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (div_pos hXpos hqv_pos) hmlo
            have hdiv : rCoeff L L.jZero v m / (m : ℝ) ≤ qv / (X : ℝ) := by
              calc
                rCoeff L L.jZero v m / (m : ℝ)
                  ≤ 1 / ((X : ℝ) / qv) :=
                    div_le_div₀ zero_le_one hr_le1 (div_pos hXpos hqv_pos) hmlo
                _ = qv / (X : ℝ) := by field_simp [hXpos.ne', hqv_pos.ne']
            exact pow_le_pow_left₀ (by positivity) hdiv 2
      _ = (Mv : ℝ) * (qv / (X : ℝ)) ^ 2 := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ (4 * (X : ℝ) / qv) * (qv / (X : ℝ)) ^ 2 := by
          exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (sq_nonneg _)
      _ = 4 * qv / (X : ℝ) := by field_simp [hXpos.ne', hqv_pos.ne']
  have hT_Mv : Tmax + (Mv : ℝ) ≤ 5 * (X : ℝ) / qv := by
    have hfl : (Mv : ℝ) ≤ 4 * (X : ℝ) / qv := Nat.floor_le (by positivity)
    have hsum : (X : ℝ) / qv + 4 * (X : ℝ) / qv = 5 * (X : ℝ) / qv := by ring
    linarith
  calc
    ∫ t in (0 : ℝ)..Tmax, ‖dirPoly aR Mv t‖ ^ 2
      ≤ C_mvt * (Tmax + (Mv : ℝ)) * ∑ m ∈ Finset.Icc 1 Mv, ‖aR m‖ ^ 2 := hmvt_app
    _ ≤ C_mvt * (5 * (X : ℝ) / qv) * (4 * qv / (X : ℝ)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hT_Mv hC_mvt.le) hl2
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    _ = 20 * C_mvt := by field_simp [hXpos.ne', hqv_pos.ne']; ring

private lemma main_term_jZero_le {X h : ℕ} {ε αTop ρ K_cut T₁ Tmax C_mvt : ℝ}
    (L : ScaleLadder X ε αTop)
    (hC_mvt : 0 < C_mvt)
    (hmvt : ∀ (T : ℝ) (N : ℕ) (a : ℕ → ℂ), 0 < T → 1 ≤ N →
      ∫ t in (0 : ℝ)..T, ‖dirPoly a N t‖ ^ 2 ≤
        C_mvt * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hX16 : 16 ≤ (X : ℝ) ^ (ε / 4))
    (hT₁ : 1 ≤ T₁) (hT : T₁ ≤ Tmax)
    (hTQ0 : Tmax * (L.Q L.jZero : ℝ) ≤ (X : ℝ))
    (hB : L.Bounds h ρ K_cut) :
    ∫ t in T_set L T₁ Tmax L.jZero,
      ‖∑ v ∈ sliceRange L L.jZero, Q_poly L L.jZero v t * R_poly L L.jZero v t‖ ^ 2 ≤
      20 * C_mvt * ρ := by
  let S := T_set L T₁ Tmax L.jZero
  have hS_sub : S ⊆ Set.Icc T₁ Tmax := fun _ ht ↦ ht.1
  have hP0_pos : (0 : ℝ) < (L.P L.jZero : ℝ) := by
    exact_mod_cast (show 0 < L.P L.jZero by have := L.hP_ge L.jZero; omega)
  have hα0_pos : 0 < L.α L.jZero := L.hα_pos L.jZero
  have hpt : ∀ t ∈ S,
      ‖∑ v ∈ sliceRange L L.jZero, Q_poly L L.jZero v t * R_poly L L.jZero v t‖ ^ 2 ≤
        ((sliceRange L L.jZero).card : ℝ) * (L.P L.jZero : ℝ) ^ (-(2 * L.α L.jZero)) *
          ∑ v ∈ sliceRange L L.jZero, ‖R_poly L L.jZero v t‖ ^ 2 := by
    intro t ht
    have hsmall : IsSmallAtScale L L.jZero t := ht.2.1
    have h1 : ‖∑ v ∈ sliceRange L L.jZero, Q_poly L L.jZero v t * R_poly L L.jZero v t‖ ≤
        ∑ v ∈ sliceRange L L.jZero, ‖Q_poly L L.jZero v t‖ * ‖R_poly L L.jZero v t‖ := by
      calc
        ‖∑ v ∈ sliceRange L L.jZero, Q_poly L L.jZero v t * R_poly L L.jZero v t‖
          ≤ ∑ v ∈ sliceRange L L.jZero, ‖Q_poly L L.jZero v t * R_poly L L.jZero v t‖ :=
            norm_sum_le _ _
        _ = ∑ v ∈ sliceRange L L.jZero, ‖Q_poly L L.jZero v t‖ * ‖R_poly L L.jZero v t‖ := by
            refine Finset.sum_congr rfl fun v _ ↦ norm_mul _ _
    have h2 : (∑ v ∈ sliceRange L L.jZero, ‖Q_poly L L.jZero v t‖ * ‖R_poly L L.jZero v t‖) ^ 2 ≤
        ((sliceRange L L.jZero).card : ℝ) *
          ∑ v ∈ sliceRange L L.jZero, (‖Q_poly L L.jZero v t‖ * ‖R_poly L L.jZero v t‖) ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := sliceRange L L.jZero)
        (f := fun v ↦ ‖Q_poly L L.jZero v t‖ * ‖R_poly L L.jZero v t‖)
    have h3 : ∑ v ∈ sliceRange L L.jZero, (‖Q_poly L L.jZero v t‖ * ‖R_poly L L.jZero v t‖) ^ 2 ≤
        (L.P L.jZero : ℝ) ^ (-(2 * L.α L.jZero)) *
          ∑ v ∈ sliceRange L L.jZero, ‖R_poly L L.jZero v t‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v hv ↦ ?_
      rw [mul_pow]
      have hQle : ‖Q_poly L L.jZero v t‖ ≤ (L.P L.jZero : ℝ) ^ (-(L.α L.jZero)) := by
        calc
          ‖Q_poly L L.jZero v t‖ ≤ (sliceEndpoint L L.jZero v) ^ (-(L.α L.jZero)) := hsmall v hv
          _ ≤ (L.P L.jZero : ℝ) ^ (-(L.α L.jZero)) :=
              Real.rpow_le_rpow_of_nonpos hP0_pos (sliceEndpoint_bounds L L.jZero hv).1 (by linarith)
      have hQsq : ‖Q_poly L L.jZero v t‖ ^ 2 ≤ (L.P L.jZero : ℝ) ^ (-(2 * L.α L.jZero)) := by
        calc
          ‖Q_poly L L.jZero v t‖ ^ 2
            ≤ ((L.P L.jZero : ℝ) ^ (-(L.α L.jZero))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hQle 2
          _ = (L.P L.jZero : ℝ) ^ (-(2 * L.α L.jZero)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hP0_pos.le]; congr 1; push_cast; ring
      exact mul_le_mul_of_nonneg_right hQsq (sq_nonneg _)
    calc
      ‖∑ v ∈ sliceRange L L.jZero, Q_poly L L.jZero v t * R_poly L L.jZero v t‖ ^ 2
        ≤ (∑ v ∈ sliceRange L L.jZero, ‖Q_poly L L.jZero v t‖ * ‖R_poly L L.jZero v t‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ ((sliceRange L L.jZero).card : ℝ) *
            ∑ v ∈ sliceRange L L.jZero, (‖Q_poly L L.jZero v t‖ * ‖R_poly L L.jZero v t‖) ^ 2 := h2
      _ ≤ ((sliceRange L L.jZero).card : ℝ) *
            ((L.P L.jZero : ℝ) ^ (-(2 * L.α L.jZero)) *
              ∑ v ∈ sliceRange L L.jZero, ‖R_poly L L.jZero v t‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
      _ = ((sliceRange L L.jZero).card : ℝ) * (L.P L.jZero : ℝ) ^ (-(2 * L.α L.jZero)) *
            ∑ v ∈ sliceRange L L.jZero, ‖R_poly L L.jZero v t‖ ^ 2 := by ring
  have hcont_lhs : Continuous (fun t ↦
      ‖∑ v ∈ sliceRange L L.jZero, Q_poly L L.jZero v t * R_poly L L.jZero v t‖ ^ 2) := by
    have hsum : Continuous (fun t ↦
        ∑ v ∈ sliceRange L L.jZero, Q_poly L L.jZero v t * R_poly L L.jZero v t) :=
      continuous_finsetSum _ fun v _ ↦ (continuous_Q_poly L L.jZero v).mul (continuous_R_poly L L.jZero v)
    exact (hsum.norm).pow 2
  have hcont_R : ∀ v : ℕ, Continuous (fun t ↦ ‖R_poly L L.jZero v t‖ ^ 2) :=
    fun v ↦ ((continuous_R_poly L L.jZero v).norm).pow 2
  have hcont_rhs : Continuous (fun t ↦
      ((sliceRange L L.jZero).card : ℝ) * (L.P L.jZero : ℝ) ^ (-(2 * L.α L.jZero)) *
        ∑ v ∈ sliceRange L L.jZero, ‖R_poly L L.jZero v t‖ ^ 2) :=
    continuous_const.mul (continuous_finsetSum _ fun v _ ↦ hcont_R v)
  have hint_mono :
      ∫ t in S, ‖∑ v ∈ sliceRange L L.jZero, Q_poly L L.jZero v t * R_poly L L.jZero v t‖ ^ 2 ≤
        ∫ t in S, ((sliceRange L L.jZero).card : ℝ) * (L.P L.jZero : ℝ) ^ (-(2 * L.α L.jZero)) *
          ∑ v ∈ sliceRange L L.jZero, ‖R_poly L L.jZero v t‖ ^ 2 := by
    refine MeasureTheory.setIntegral_mono_on
      (hcont_lhs.integrableOn_Icc.mono_set hS_sub)
      (hcont_rhs.integrableOn_Icc.mono_set hS_sub)
      (T_set_measurable L T₁ Tmax L.jZero) hpt
  have hint_pull :
      ∫ t in S, ((sliceRange L L.jZero).card : ℝ) * (L.P L.jZero : ℝ) ^ (-(2 * L.α L.jZero)) *
          ∑ v ∈ sliceRange L L.jZero, ‖R_poly L L.jZero v t‖ ^ 2 =
        ((sliceRange L L.jZero).card : ℝ) * (L.P L.jZero : ℝ) ^ (-(2 * L.α L.jZero)) *
          ∑ v ∈ sliceRange L L.jZero, ∫ t in S, ‖R_poly L L.jZero v t‖ ^ 2 := by
    rw [MeasureTheory.integral_const_mul]
    congr 1
    exact MeasureTheory.integral_finsetSum _ fun v _ ↦ (hcont_R v).integrableOn_Icc.mono_set hS_sub
  have hsum_R : ∑ v ∈ sliceRange L L.jZero, ∫ t in S, ‖R_poly L L.jZero v t‖ ^ 2 ≤
      ((sliceRange L L.jZero).card : ℝ) * (20 * C_mvt) := by
    calc
      ∑ v ∈ sliceRange L L.jZero, ∫ t in S, ‖R_poly L L.jZero v t‖ ^ 2
        ≤ ∑ _v ∈ sliceRange L L.jZero, (20 * C_mvt) := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          exact (setIntegral_le_intervalIntegral_zero hT₁ hT hS_sub (hcont_R v)
            (fun _ ↦ sq_nonneg _)).trans
            (R_poly_jZero_integral_le L hC_mvt hmvt hε0 hε1 hX16 hT₁ hT hTQ0 hv)
      _ = ((sliceRange L L.jZero).card : ℝ) * (20 * C_mvt) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_sq : ((sliceRange L L.jZero).card : ℝ) ^ 2 ≤
      (L.H L.jZero : ℝ) ^ 2 * (Real.log (L.Q L.jZero : ℝ) + 1) ^ 2 := by
    have h1 := sliceRange_card_le L L.jZero
    have h2 : ((sliceRange L L.jZero).card : ℝ) ^ 2 ≤ (L.sliceFactor L.jZero) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
    simpa [ScaleLadder.sliceFactor, mul_pow] using h2
  calc
    ∫ t in S, ‖∑ v ∈ sliceRange L L.jZero, Q_poly L L.jZero v t * R_poly L L.jZero v t‖ ^ 2
      ≤ ((sliceRange L L.jZero).card : ℝ) * (L.P L.jZero : ℝ) ^ (-(2 * L.α L.jZero)) *
          ∑ v ∈ sliceRange L L.jZero, ∫ t in S, ‖R_poly L L.jZero v t‖ ^ 2 := by
        rw [← hint_pull]; exact hint_mono
    _ ≤ ((sliceRange L L.jZero).card : ℝ) * (L.P L.jZero : ℝ) ^ (-(2 * L.α L.jZero)) *
          (((sliceRange L L.jZero).card : ℝ) * (20 * C_mvt)) := by
        exact mul_le_mul_of_nonneg_left hsum_R (by positivity)
    _ = 20 * C_mvt * (((sliceRange L L.jZero).card : ℝ) ^ 2 *
          (L.P L.jZero : ℝ) ^ (-(2 * L.α L.jZero))) := by ring
    _ ≤ 20 * C_mvt * ((L.H L.jZero : ℝ) ^ 2 * (Real.log (L.Q L.jZero : ℝ) + 1) ^ 2 *
          (L.P L.jZero : ℝ) ^ (-(2 * L.α L.jZero))) := by
        gcongr
    _ ≤ 20 * C_mvt * ρ := by
        exact mul_le_mul_of_nonneg_left hB.hL1_slice (by positivity)

private lemma Q_poly_pow_eq_sum_piFinset {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) (w k : ℕ) (t : ℝ) :
    (Q_poly L j w t) ^ k =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin k ↦ primesInSlice L j w),
        ((1 / ((∏ i : Fin k, p i : ℕ) : ℝ) : ℝ) : ℂ) *
          Complex.exp (-(t : ℂ) * Complex.I * (Real.log ((∏ i : Fin k, p i : ℕ) : ℝ) : ℂ)) := by
  have hpow : (Q_poly L j w t) ^ k = ∏ _i : Fin k, Q_poly L j w t := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpow]
  unfold Q_poly
  rw [← sum_prod_piFinset (primesInSlice L j w)
    (fun (_ : Fin k) (q : ℕ) ↦ ((1 / (q : ℝ) : ℝ) : ℂ) *
      Complex.exp (-(t : ℂ) * Complex.I * (Real.log (q : ℝ) : ℂ)))]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
  have hpos : ∀ i : Fin k, ((p i : ℕ) : ℝ) ≠ 0 := fun i ↦ by
    have hprime : (p i).Prime := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hp i)).2.1
    exact_mod_cast hprime.ne_zero
  congr 1
  · rw [← Complex.ofReal_prod]
    congr 1
    rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ by rw [one_div]
  · congr 1
    rw [← Finset.mul_sum, Nat.cast_prod, Real.log_prod (fun i _ ↦ hpos i), Complex.ofReal_sum]

private lemma R_mul_Q_pow_integral_le {X h : ℕ} {ε αTop ρ K_cut T₁ Tmax C_mvt : ℝ}
    (L : ScaleLadder X ε αTop)
    (hC_mvt : 0 < C_mvt)
    (hmvt : ∀ (T : ℝ) (N : ℕ) (a : ℕ → ℂ), 0 < T → 1 ≤ N →
      ∫ t in (0 : ℝ)..T, ‖dirPoly a N t‖ ^ 2 ≤
        C_mvt * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hX16 : 16 ≤ (X : ℝ) ^ (ε / 4))
    (hT₁ : 1 ≤ T₁) (hT : T₁ ≤ Tmax) (hTmax : Tmax ≤ (X : ℝ))
    (hB : L.Bounds h ρ K_cut)
    (j : Fin L.J) (hj : 0 < j.val)
    {v w : ℕ} (hv : v ∈ sliceRange L j)
    (hw : w ∈ sliceRange L ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩) :
    let j' : Fin L.J := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
    let k : ℕ := ⌊Real.log (sliceEndpoint L j v) / Real.log (sliceEndpoint L j' w)⌋₊ + 1
    ∫ t in (0 : ℝ)..Tmax, ‖R_poly L j v t * (Q_poly L j' w t) ^ k‖ ^ 2 ≤
      52 * C_mvt * (L.Q j' : ℝ) * ((k + 1 : ℕ) : ℝ) ^ k := by
  open scoped Classical in
  intro j' k
  obtain ⟨_, _, hX256, _, _⟩ := X_rpow_facts hε0 hε1 hX16
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hj'_lt : j' < j := by
    change j.val - 1 < j.val; omega
  set qv : ℝ := sliceEndpoint L j v
  set qw : ℝ := sliceEndpoint L j' w
  obtain ⟨hPj_qv, hqv_Qj⟩ := sliceEndpoint_bounds L j hv
  obtain ⟨hPj'_qw, hqw_Qj'⟩ := sliceEndpoint_bounds L j' hw
  have hQj'_lt_Pj : (L.Q j' : ℝ) < (L.P j : ℝ) := by exact_mod_cast L.hdisj j' j hj'_lt
  have hPj'_ge4 : (4 : ℝ) ≤ (L.P j' : ℝ) := by exact_mod_cast L.hP_ge j'
  have hqw_ge4 : (4 : ℝ) ≤ qw := hPj'_ge4.trans hPj'_qw
  have hqw_pos : (0 : ℝ) < qw := by linarith
  have hqv_ge4 : (4 : ℝ) ≤ qv := (by exact_mod_cast L.hP_ge j : (4 : ℝ) ≤ (L.P j : ℝ)).trans hPj_qv
  have hqv_pos : (0 : ℝ) < qv := by linarith
  have hlog_Pj'_gt1 : 1 < Real.log (L.P j' : ℝ) := log_P_gt_one L j'
  have hlog_qw_gt1 : 1 < Real.log qw := hlog_Pj'_gt1.trans_le (Real.log_le_log (by linarith) hPj'_qw)
  have hlog_qw_pos : 0 < Real.log qw := by linarith
  have hlog_qv_gt1 : 1 < Real.log qv :=
    (log_P_gt_one L j).trans_le (Real.log_le_log (by linarith) hPj_qv)
  have hk_le_kMax : k ≤ L.stepKMaxQ j hj := by
    dsimp only [k, ScaleLadder.stepKMaxQ]
    have hdiv : Real.log qv / Real.log qw ≤ Real.log (L.Q j : ℝ) / Real.log (L.P j' : ℝ) := by
      exact div_le_div₀ (by linarith [log_Q_gt_one L j]) (Real.log_le_log hqv_pos hqv_Qj)
        (by linarith) (Real.log_le_log (by linarith) hPj'_qw)
    exact Nat.add_le_add_right (Nat.floor_mono hdiv) 1
  have hk_le_Hj' : k ≤ L.H j' := hk_le_kMax.trans (hB.hstep_kQ j hj)
  -- Key sandwich: qv < qw ^ k ≤ qv * (L.Q j')
  have hqv_lt_qwk : qv < qw ^ k := by
    have hlt : Real.log qv / Real.log qw < (k : ℝ) := by
      dsimp only [k]; push_cast; exact Nat.lt_floor_add_one _
    have hlt_log : Real.log qv < (k : ℝ) * Real.log qw := (div_lt_iff₀ hlog_qw_pos).mp hlt
    rw [← Real.log_pow] at hlt_log
    exact (Real.log_lt_log_iff hqv_pos (pow_pos hqw_pos k)).mp hlt_log
  have hqwk_le : qw ^ k ≤ qv * (L.Q j' : ℝ) := by
    have hfl : (⌊Real.log qv / Real.log qw⌋₊ : ℝ) ≤ Real.log qv / Real.log qw :=
      Nat.floor_le (by positivity)
    have hle_log : (⌊Real.log qv / Real.log qw⌋₊ : ℝ) * Real.log qw ≤ Real.log qv :=
      (le_div_iff₀ hlog_qw_pos).mp hfl
    rw [← Real.log_pow] at hle_log
    have hpow_le : qw ^ ⌊Real.log qv / Real.log qw⌋₊ ≤ qv :=
      (Real.log_le_log_iff (pow_pos hqw_pos _) hqv_pos).mp hle_log
    calc
      qw ^ k = qw ^ ⌊Real.log qv / Real.log qw⌋₊ * qw := by dsimp only [k]; rw [pow_succ]
      _ ≤ qv * (L.Q j' : ℝ) := mul_le_mul hpow_le hqw_Qj' hqw_pos.le hqv_pos.le
  set S : Finset ℕ := primesInSlice L j' w
  set Sk : Finset (Fin k → ℕ) := Fintype.piFinset fun _ : Fin k ↦ S
  have hexp_k_lt3 : Real.exp ((k : ℝ) / (L.H j' : ℝ)) < 3 := by
    have hHpos : (0 : ℝ) < (L.H j' : ℝ) := by exact_mod_cast L.hH_pos j'
    have hle1 : (k : ℝ) / (L.H j' : ℝ) ≤ 1 :=
      (div_le_one hHpos).mpr (by exact_mod_cast hk_le_Hj')
    have := Real.exp_le_exp.mpr hle1
    linarith [Real.exp_one_lt_d9]
  have hd_bounds : ∀ p ∈ Sk,
      qv < ((∏ i : Fin k, p i : ℕ) : ℝ) ∧
      ((∏ i : Fin k, p i : ℕ) : ℝ) ≤ 3 * qv * (L.Q j' : ℝ) ∧
      1 ≤ ∏ i : Fin k, p i := by
    intro p hp
    have hpi : ∀ i : Fin k, p i ∈ S := fun i ↦ Fintype.mem_piFinset.mp hp i
    have hlo : qw ^ k ≤ ((∏ i : Fin k, p i : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
      calc
        qw ^ k = ∏ _i : Fin k, qw := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∏ i : Fin k, (p i : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ hqw_pos.le) fun i _ ↦ (primesInSlice_bounds L j' (hpi i)).2.2.2.1
    have hhi : ((∏ i : Fin k, p i : ℕ) : ℝ) ≤ 3 * qv * (L.Q j' : ℝ) := by
      rw [Nat.cast_prod]
      calc
        ∏ i : Fin k, (p i : ℝ)
          ≤ ∏ _i : Fin k, (qw * Real.exp (1 / (L.H j' : ℝ))) :=
            Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦
              (primesInSlice_bounds L j' (hpi i)).2.2.2.2.le
        _ = qw ^ k * Real.exp ((k : ℝ) / (L.H j' : ℝ)) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← Real.exp_nat_mul]
            congr 2; ring
        _ ≤ (qv * (L.Q j' : ℝ)) * 3 :=
            mul_le_mul hqwk_le hexp_k_lt3.le (Real.exp_pos _).le (by positivity)
        _ = 3 * qv * (L.Q j' : ℝ) := by ring
    have hpos : 1 ≤ ∏ i : Fin k, p i :=
      Finset.one_le_prod fun i _ ↦ (primesInSlice_bounds L j' (hpi i)).1.pos
    exact ⟨hqv_lt_qwk.trans_le hlo, hhi, hpos⟩
  let N_max : ℕ := 12 * X * L.Q j'
  have hN_pos : 1 ≤ N_max := by
    have hX1 : 1 ≤ X := by exact_mod_cast (show (1 : ℝ) ≤ (X : ℝ) by linarith)
    have hQ1 : 1 ≤ L.Q j' := by have := L.hP_ge j'; have := L.hPQ j'; omega
    exact Nat.mul_pos (Nat.mul_pos (by omega) hX1) hQ1
  let cN : ℕ → ℝ := fun n ↦
    ∑ p ∈ Sk, if (∏ i : Fin k, p i) ∣ n then rCoeff L j v (n / ∏ i : Fin k, p i) / (n : ℝ) else 0
  have hprod_eq : ∀ t : ℝ,
      R_poly L j v t * (Q_poly L j' w t) ^ k = dirPoly (fun n ↦ (cN n : ℂ)) N_max t := by
    intro t
    rw [Q_poly_pow_eq_sum_piFinset L j' w k t]
    unfold R_poly
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    have hinner : ∀ p ∈ Sk,
        ∑ m ∈ Finset.Icc 1 (4 * X),
          (((rCoeff L j v m / (m : ℝ) : ℝ) : ℂ) *
            Complex.exp (-(t : ℂ) * Complex.I * (Real.log (m : ℝ) : ℂ))) *
          (((1 / ((∏ i : Fin k, p i : ℕ) : ℝ) : ℝ) : ℂ) *
            Complex.exp (-(t : ℂ) * Complex.I * (Real.log ((∏ i : Fin k, p i : ℕ) : ℝ) : ℂ))) =
        ∑ n ∈ Finset.Icc 1 N_max,
          if (∏ i : Fin k, p i) ∣ n then
            (((rCoeff L j v (n / ∏ i : Fin k, p i) / (n : ℝ) : ℝ) : ℂ) *
              Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)))
          else 0 := by
      intro p hp
      set d : ℕ := ∏ i : Fin k, p i
      obtain ⟨_, hd_hi, hd1⟩ := hd_bounds p hp
      have hd_pos : 0 < d := by omega
      have hterm_eq : ∀ m ∈ Finset.Icc 1 (4 * X),
          (((rCoeff L j v m / (m : ℝ) : ℝ) : ℂ) *
            Complex.exp (-(t : ℂ) * Complex.I * (Real.log (m : ℝ) : ℂ))) *
          (((1 / (d : ℝ) : ℝ) : ℂ) *
            Complex.exp (-(t : ℂ) * Complex.I * (Real.log (d : ℝ) : ℂ))) =
          (((rCoeff L j v m / ((m * d : ℕ) : ℝ) : ℝ) : ℂ) *
            Complex.exp (-(t : ℂ) * Complex.I * (Real.log ((m * d : ℕ) : ℝ) : ℂ))) := by
        intro m hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by have := (Finset.mem_Icc.mp hm).1; omega)
        have hd_posr : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
        have hexp :
            Complex.exp (-(t : ℂ) * Complex.I * (Real.log (m : ℝ) : ℂ)) *
              Complex.exp (-(t : ℂ) * Complex.I * (Real.log (d : ℝ) : ℂ)) =
            Complex.exp (-(t : ℂ) * Complex.I * (Real.log ((m * d : ℕ) : ℝ) : ℂ)) := by
          rw [← Complex.exp_add, Nat.cast_mul, Real.log_mul hm_pos.ne' hd_posr.ne']
          congr 1; push_cast; ring
        have hcoef :
            ((rCoeff L j v m / (m : ℝ) : ℝ) : ℂ) * ((1 / (d : ℝ) : ℝ) : ℂ) =
              ((rCoeff L j v m / ((m * d : ℕ) : ℝ) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul]; congr 1; rw [Nat.cast_mul]; ring
        calc
          _ = (((rCoeff L j v m / (m : ℝ) : ℝ) : ℂ) * ((1 / (d : ℝ) : ℝ) : ℂ)) *
                (Complex.exp (-(t : ℂ) * Complex.I * (Real.log (m : ℝ) : ℂ)) *
                  Complex.exp (-(t : ℂ) * Complex.I * (Real.log (d : ℝ) : ℂ))) := by ring
          _ = _ := by rw [hcoef, hexp]
      rw [Finset.sum_congr rfl hterm_eq]
      -- Restrict both sides to active terms where rCoeff ≠ 0
      have hlhs_f :
          ∑ m ∈ Finset.Icc 1 (4 * X),
            (((rCoeff L j v m / ((m * d : ℕ) : ℝ) : ℝ) : ℂ) *
              Complex.exp (-(t : ℂ) * Complex.I * (Real.log ((m * d : ℕ) : ℝ) : ℂ))) =
          ∑ m ∈ (Finset.Icc 1 (4 * X)).filter (fun m ↦ rCoeff L j v m ≠ 0),
            (((rCoeff L j v m / ((m * d : ℕ) : ℝ) : ℝ) : ℂ) *
              Complex.exp (-(t : ℂ) * Complex.I * (Real.log ((m * d : ℕ) : ℝ) : ℂ))) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases hr : rCoeff L j v m = 0 <;> simp [hr]
      have hrhs_f :
          ∑ n ∈ Finset.Icc 1 N_max,
            (if d ∣ n then
              (((rCoeff L j v (n / d) / (n : ℝ) : ℝ) : ℂ) *
                Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)))
            else 0) =
          ∑ n ∈ (Finset.Icc 1 N_max).filter (fun n ↦ d ∣ n ∧ rCoeff L j v (n / d) ≠ 0),
            (((rCoeff L j v (n / d) / (n : ℝ) : ℝ) : ℂ) *
              Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        by_cases hdvd : d ∣ n
        · by_cases hr : rCoeff L j v (n / d) = 0 <;> simp [hdvd, hr]
        · simp [hdvd]
      rw [hlhs_f, hrhs_f]
      refine Finset.sum_bij (fun m _ ↦ m * d) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
        obtain ⟨⟨hm1, _⟩, hr⟩ := hm
        obtain ⟨_, hmhi⟩ := rCoeff_ne_zero_bounds L j v m hr
        have hmd1 : 1 ≤ m * d := Nat.mul_pos (by omega) hd_pos
        have hmd_le : m * d ≤ N_max := by
          have hreal : ((m * d : ℕ) : ℝ) ≤ (N_max : ℝ) := by
            rw [Nat.cast_mul]
            calc
              (m : ℝ) * (d : ℝ)
                ≤ (4 * (X : ℝ) / qv) * (3 * qv * (L.Q j' : ℝ)) :=
                  mul_le_mul hmhi hd_hi (by positivity) (by positivity)
              _ = 12 * (X : ℝ) * (L.Q j' : ℝ) := by field_simp [hqv_pos.ne']; ring
              _ = (N_max : ℝ) := by dsimp only [N_max]; push_cast; ring
          exact_mod_cast hreal
        refine ⟨⟨hmd1, hmd_le⟩, dvd_mul_left d m, ?_⟩
        rwa [Nat.mul_div_cancel m hd_pos]
      · intro m₁ _ m₂ _ h
        exact Nat.eq_of_mul_eq_mul_right hd_pos h
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn
        obtain ⟨⟨_, _⟩, hdvd, hr⟩ := hn
        obtain ⟨hmlo, hmhi⟩ := rCoeff_ne_zero_bounds L j v (n / d) hr
        have hnd1 : 1 ≤ n / d := by
          have hqv_le_X : qv ≤ (X : ℝ) := by
            calc
              qv ≤ (L.Q j : ℝ) := hqv_Qj
              _ ≤ (X : ℝ) ^ (ε / 8) := L.hQ_top j
              _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
              _ = (X : ℝ) := Real.rpow_one _
          have h1 : (1 : ℝ) ≤ ((n / d : ℕ) : ℝ) :=
            ((one_le_div hqv_pos).mpr hqv_le_X).trans hmlo
          exact_mod_cast h1
        have hnd4 : n / d ≤ 4 * X := by
          have hle : ((n / d : ℕ) : ℝ) ≤ 4 * (X : ℝ) := by
            calc
              ((n / d : ℕ) : ℝ) ≤ 4 * (X : ℝ) / qv := hmhi
              _ ≤ 4 * (X : ℝ) / 4 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hqv_ge4
              _ ≤ 4 * (X : ℝ) := by linarith
          exact_mod_cast hle
        exact ⟨n / d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hnd1, hnd4⟩, hr⟩,
          Nat.div_mul_cancel hdvd⟩
      · intro m _
        rw [Nat.mul_div_cancel m hd_pos]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    unfold dirPoly
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [cN]
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hdvd : (∏ i : Fin k, p i) ∣ n <;> simp [hdvd]
  simp_rw [hprod_eq]
  -- Bound the L² norm of cN using sum_inv_lcm_prime_tuples_le
  have hl2 : ∑ n ∈ Finset.Icc 1 N_max, ‖(cN n : ℂ)‖ ^ 2 ≤
      (4 / (X : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ k := by
    have hsq_expand :
        ∑ n ∈ Finset.Icc 1 N_max, ‖(cN n : ℂ)‖ ^ 2 =
          ∑ p ∈ Sk, ∑ q ∈ Sk, ∑ n ∈ Finset.Icc 1 N_max,
            (if (∏ i : Fin k, p i) ∣ n then rCoeff L j v (n / ∏ i : Fin k, p i) / (n : ℝ) else 0) *
            (if (∏ i : Fin k, q i) ∣ n then rCoeff L j v (n / ∏ i : Fin k, q i) / (n : ℝ) else 0) := by
      calc
        ∑ n ∈ Finset.Icc 1 N_max, ‖(cN n : ℂ)‖ ^ 2
          = ∑ n ∈ Finset.Icc 1 N_max, (cN n) ^ 2 := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        _ = ∑ n ∈ Finset.Icc 1 N_max, ∑ p ∈ Sk, ∑ q ∈ Sk,
              (if (∏ i : Fin k, p i) ∣ n then rCoeff L j v (n / ∏ i : Fin k, p i) / (n : ℝ) else 0) *
              (if (∏ i : Fin k, q i) ∣ n then rCoeff L j v (n / ∏ i : Fin k, q i) / (n : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            dsimp only [cN]
            rw [sq, Finset.sum_mul_sum]
        _ = ∑ p ∈ Sk, ∑ n ∈ Finset.Icc 1 N_max, ∑ q ∈ Sk,
              (if (∏ i : Fin k, p i) ∣ n then rCoeff L j v (n / ∏ i : Fin k, p i) / (n : ℝ) else 0) *
              (if (∏ i : Fin k, q i) ∣ n then rCoeff L j v (n / ∏ i : Fin k, q i) / (n : ℝ) else 0) :=
            Finset.sum_comm
        _ = ∑ p ∈ Sk, ∑ q ∈ Sk, ∑ n ∈ Finset.Icc 1 N_max,
              (if (∏ i : Fin k, p i) ∣ n then rCoeff L j v (n / ∏ i : Fin k, p i) / (n : ℝ) else 0) *
              (if (∏ i : Fin k, q i) ∣ n then rCoeff L j v (n / ∏ i : Fin k, q i) / (n : ℝ) else 0) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hsq_expand]
    have hpair : ∀ p ∈ Sk, ∀ q ∈ Sk,
        ∑ n ∈ Finset.Icc 1 N_max,
          (if (∏ i : Fin k, p i) ∣ n then rCoeff L j v (n / ∏ i : Fin k, p i) / (n : ℝ) else 0) *
          (if (∏ i : Fin k, q i) ∣ n then rCoeff L j v (n / ∏ i : Fin k, q i) / (n : ℝ) else 0) ≤
        (4 / (X : ℝ)) * ((1 : ℝ) / (Nat.lcm (∏ i : Fin k, p i) (∏ i : Fin k, q i) : ℝ)) := by
      intro p hp q hq
      set d₁ : ℕ := ∏ i : Fin k, p i
      set d₂ : ℕ := ∏ i : Fin k, q i
      set L₁₂ : ℕ := Nat.lcm d₁ d₂
      obtain ⟨hd₁_gt_qv, _, hd₁_1⟩ := hd_bounds p hp
      obtain ⟨_, _, hd₂_1⟩ := hd_bounds q hq
      have hd₁_pos : (0 : ℝ) < (d₁ : ℝ) := by linarith
      have hL₁₂_1 : 1 ≤ L₁₂ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
      have hL₁₂_pos : (0 : ℝ) < (L₁₂ : ℝ) := by exact_mod_cast hL₁₂_1
      let GoodN : Finset ℕ := (Finset.Icc 1 N_max).filter fun n ↦
        d₁ ∣ n ∧ d₂ ∣ n ∧ rCoeff L j v (n / d₁) ≠ 0
      have hsum_eq :
          ∑ n ∈ Finset.Icc 1 N_max,
            (if d₁ ∣ n then rCoeff L j v (n / d₁) / (n : ℝ) else 0) *
            (if d₂ ∣ n then rCoeff L j v (n / d₂) / (n : ℝ) else 0) =
          ∑ n ∈ GoodN, (rCoeff L j v (n / d₁) / (n : ℝ)) * (rCoeff L j v (n / d₂) / (n : ℝ)) := by
        symm
        dsimp only [GoodN]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        by_cases h1 : d₁ ∣ n
        · by_cases h2 : d₂ ∣ n
          · by_cases hr : rCoeff L j v (n / d₁) = 0 <;> simp [h1, h2, hr]
          · simp [h1, h2]
        · simp [h1]
      rw [hsum_eq]
      have hGood_sub : GoodN ⊆ (Finset.Icc 1 ⌊4 * (d₁ : ℝ) * (X : ℝ) / qv⌋₊).filter (L₁₂ ∣ ·) := by
        intro n hn
        simp only [GoodN, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        obtain ⟨⟨hn1, _⟩, hd₁n, hd₂n, hr⟩ := hn
        obtain ⟨_, hmhi⟩ := rCoeff_ne_zero_bounds L j v (n / d₁) hr
        have hn_cast : (n : ℝ) = ((n / d₁ : ℕ) : ℝ) * (d₁ : ℝ) := by
          exact_mod_cast (Nat.div_mul_cancel hd₁n).symm
        have hn_hi : (n : ℝ) ≤ 4 * (d₁ : ℝ) * (X : ℝ) / qv := by
          rw [hn_cast]
          calc
            ((n / d₁ : ℕ) : ℝ) * (d₁ : ℝ) ≤ (4 * (X : ℝ) / qv) * (d₁ : ℝ) :=
              mul_le_mul_of_nonneg_right hmhi hd₁_pos.le
            _ = 4 * (d₁ : ℝ) * (X : ℝ) / qv := by ring
        exact ⟨⟨hn1, Nat.le_floor hn_hi⟩, Nat.lcm_dvd hd₁n hd₂n⟩
      have hGood_card : (GoodN.card : ℝ) ≤ (4 * (d₁ : ℝ) * (X : ℝ) / qv) / (L₁₂ : ℝ) := by
        calc
          (GoodN.card : ℝ)
            ≤ (#((Finset.Icc 1 ⌊4 * (d₁ : ℝ) * (X : ℝ) / qv⌋₊).filter (L₁₂ ∣ ·)) : ℝ) := by
              exact_mod_cast Finset.card_le_card hGood_sub
          _ ≤ (⌊4 * (d₁ : ℝ) * (X : ℝ) / qv⌋₊ : ℝ) / (L₁₂ : ℝ) :=
              card_multiples_Icc_le _ L₁₂ hL₁₂_1
          _ ≤ (4 * (d₁ : ℝ) * (X : ℝ) / qv) / (L₁₂ : ℝ) := by
              exact div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) hL₁₂_pos.le
      calc
        ∑ n ∈ GoodN, (rCoeff L j v (n / d₁) / (n : ℝ)) * (rCoeff L j v (n / d₂) / (n : ℝ))
          ≤ ∑ _n ∈ GoodN, (qv / ((d₁ : ℝ) * (X : ℝ))) ^ 2 := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            obtain ⟨_, hd₁n, _, hr⟩ := Finset.mem_filter.mp hn
            obtain ⟨hmlo, _⟩ := rCoeff_ne_zero_bounds L j v (n / d₁) hr
            have hn_cast : (n : ℝ) = ((n / d₁ : ℕ) : ℝ) * (d₁ : ℝ) := by
              exact_mod_cast (Nat.div_mul_cancel hd₁n).symm
            have hn_lo : (d₁ : ℝ) * (X : ℝ) / qv ≤ (n : ℝ) := by
              rw [hn_cast]
              calc
                (d₁ : ℝ) * (X : ℝ) / qv = ((X : ℝ) / qv) * (d₁ : ℝ) := by ring
                _ ≤ ((n / d₁ : ℕ) : ℝ) * (d₁ : ℝ) := mul_le_mul_of_nonneg_right hmlo hd₁_pos.le
            have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn_lo
            have h1 : rCoeff L j v (n / d₁) / (n : ℝ) ≤ qv / ((d₁ : ℝ) * (X : ℝ)) := by
              calc
                rCoeff L j v (n / d₁) / (n : ℝ)
                  ≤ 1 / ((d₁ : ℝ) * (X : ℝ) / qv) :=
                    div_le_div₀ zero_le_one (rCoeff_le_one L hε0 hε1 hX16 j hv _) (by positivity) hn_lo
                _ = qv / ((d₁ : ℝ) * (X : ℝ)) := by field_simp [hqv_pos.ne', hd₁_pos.ne', hXpos.ne']
            have h2 : rCoeff L j v (n / d₂) / (n : ℝ) ≤ qv / ((d₁ : ℝ) * (X : ℝ)) := by
              calc
                rCoeff L j v (n / d₂) / (n : ℝ)
                  ≤ 1 / ((d₁ : ℝ) * (X : ℝ) / qv) :=
                    div_le_div₀ zero_le_one (rCoeff_le_one L hε0 hε1 hX16 j hv _) (by positivity) hn_lo
                _ = qv / ((d₁ : ℝ) * (X : ℝ)) := by field_simp [hqv_pos.ne', hd₁_pos.ne', hXpos.ne']
            rw [sq]
            exact mul_le_mul h1 h2 (div_nonneg (rCoeff_nonneg L j v _) hn_pos.le) (by positivity)
        _ = (GoodN.card : ℝ) * (qv / ((d₁ : ℝ) * (X : ℝ))) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((4 * (d₁ : ℝ) * (X : ℝ) / qv) / (L₁₂ : ℝ)) * (qv / ((d₁ : ℝ) * (X : ℝ))) ^ 2 :=
            mul_le_mul_of_nonneg_right hGood_card (sq_nonneg _)
        _ = (qv / (d₁ : ℝ)) * ((4 / (X : ℝ)) * ((1 : ℝ) / (L₁₂ : ℝ))) := by
            field_simp [hqv_pos.ne', hd₁_pos.ne', hXpos.ne', hL₁₂_pos.ne']
        _ ≤ 1 * ((4 / (X : ℝ)) * ((1 : ℝ) / (L₁₂ : ℝ))) := by
            exact mul_le_mul_of_nonneg_right ((div_le_one hd₁_pos).mpr hd₁_gt_qv.le) (by positivity)
        _ = (4 / (X : ℝ)) * ((1 : ℝ) / (L₁₂ : ℝ)) := one_mul _
    calc
      ∑ p ∈ Sk, ∑ q ∈ Sk, ∑ n ∈ Finset.Icc 1 N_max,
          (if (∏ i : Fin k, p i) ∣ n then rCoeff L j v (n / ∏ i : Fin k, p i) / (n : ℝ) else 0) *
          (if (∏ i : Fin k, q i) ∣ n then rCoeff L j v (n / ∏ i : Fin k, q i) / (n : ℝ) else 0)
        ≤ ∑ p ∈ Sk, ∑ q ∈ Sk,
            (4 / (X : ℝ)) * ((1 : ℝ) / (Nat.lcm (∏ i : Fin k, p i) (∏ i : Fin k, q i) : ℝ)) :=
          Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ hpair p hp q hq
      _ = (4 / (X : ℝ)) * ∑ p ∈ Sk, ∑ q ∈ Sk,
            (1 : ℝ) / (Nat.lcm (∏ i : Fin k, p i) (∏ i : Fin k, q i) : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ by rw [Finset.mul_sum]
      _ ≤ (4 / (X : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ k := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact sum_inv_lcm_prime_tuples_le k S
            (fun r hr ↦ (Finset.mem_filter.mp hr).2.1)
            (sum_inv_primesInSlice_le_one L j' w)
  have hQ_ge1 : (1 : ℝ) ≤ (L.Q j' : ℝ) := by
    have := L.hP_ge j'; have := L.hPQ j'
    exact_mod_cast (show 1 ≤ L.Q j' by omega)
  have hTN : Tmax + (N_max : ℝ) ≤ 13 * (X : ℝ) * (L.Q j' : ℝ) := by
    have hN_cast : (N_max : ℝ) = 12 * (X : ℝ) * (L.Q j' : ℝ) := by
      dsimp only [N_max]; push_cast; ring
    rw [hN_cast]
    nlinarith
  calc
    ∫ t in (0 : ℝ)..Tmax, ‖dirPoly (fun n ↦ (cN n : ℂ)) N_max t‖ ^ 2
      ≤ C_mvt * (Tmax + (N_max : ℝ)) * ∑ n ∈ Finset.Icc 1 N_max, ‖(cN n : ℂ)‖ ^ 2 :=
        hmvt Tmax N_max (fun n ↦ (cN n : ℂ)) (by linarith) hN_pos
    _ ≤ C_mvt * (13 * (X : ℝ) * (L.Q j' : ℝ)) * ((4 / (X : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ k) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hTN hC_mvt.le) hl2
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    _ = 52 * C_mvt * (L.Q j' : ℝ) * ((k + 1 : ℕ) : ℝ) ^ k := by
        field_simp [hXpos.ne']
        ring

private lemma main_term_step_le {X h : ℕ} {ε αTop ρ K_cut T₁ Tmax C_mvt : ℝ}
    (L : ScaleLadder X ε αTop)
    (hC_mvt : 0 < C_mvt)
    (hmvt : ∀ (T : ℝ) (N : ℕ) (a : ℕ → ℂ), 0 < T → 1 ≤ N →
      ∫ t in (0 : ℝ)..T, ‖dirPoly a N t‖ ^ 2 ≤
        C_mvt * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hα1 : αTop < 1 / 20)
    (hX16 : 16 ≤ (X : ℝ) ^ (ε / 4))
    (hT₁ : 1 ≤ T₁) (hT : T₁ ≤ Tmax) (hTmax : Tmax ≤ (X : ℝ))
    (hB : L.Bounds h ρ K_cut)
    (j : Fin L.J) (hj : 0 < j.val) :
    ∫ t in T_set L T₁ Tmax j,
      ‖∑ v ∈ sliceRange L j, Q_poly L j v t * R_poly L j v t‖ ^ 2 ≤
      52 * C_mvt * (ρ / (2 : ℝ) ^ (j.val + 1)) := by
  let j' : Fin L.J := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
  have hj'_lt : j' < j := by change j.val - 1 < j.val; omega
  let S := T_set L T₁ Tmax j
  have hS_sub : S ⊆ Set.Icc T₁ Tmax := fun _ ht ↦ ht.1
  let kfn : ℕ → ℕ → ℕ := fun v w ↦
    ⌊Real.log (sliceEndpoint L j v) / Real.log (sliceEndpoint L j' w)⌋₊ + 1
  have hα_gap : 0 < L.α j - L.α j' := sub_pos.mpr (L.hα_mono j' j hj'_lt)
  have hαj'_pos : 0 < L.α j' := L.hα_pos j'
  have h2αj'_le1 : 2 * L.α j' ≤ 1 := by linarith [L.hα_le j']
  -- Pointwise upper bound on T_set L T₁ Tmax j
  have hpt : ∀ t ∈ S,
      ‖∑ v ∈ sliceRange L j, Q_poly L j v t * R_poly L j v t‖ ^ 2 ≤
        ((sliceRange L j).card : ℝ) *
          ∑ v ∈ sliceRange L j, ∑ w ∈ sliceRange L j',
            (sliceEndpoint L j v) ^ (-(2 * L.α j)) *
              (sliceEndpoint L j' w) ^ (2 * (kfn v w : ℝ) * L.α j') *
              ‖R_poly L j v t * (Q_poly L j' w t) ^ (kfn v w)‖ ^ 2 := by
    intro t ht
    have hsmall : IsSmallAtScale L j t := ht.2.1
    have hnot_prev : ¬ IsSmallAtScale L j' t := ht.2.2 j' hj'_lt
    unfold IsSmallAtScale at hnot_prev
    push Not at hnot_prev
    obtain ⟨w₀, hw₀, hQ_big⟩ := hnot_prev
    have hqw₀_pos : (0 : ℝ) < sliceEndpoint L j' w₀ := by
      have : (4 : ℝ) ≤ (L.P j' : ℝ) := by exact_mod_cast L.hP_ge j'
      linarith [(sliceEndpoint_bounds L j' hw₀).1]
    have hone_lt : 1 < (sliceEndpoint L j' w₀) ^ (L.α j') * ‖Q_poly L j' w₀ t‖ := by
      have hpos : 0 < (sliceEndpoint L j' w₀) ^ (L.α j') := Real.rpow_pos_of_pos hqw₀_pos _
      have hmul := mul_lt_mul_of_pos_left hQ_big hpos
      rw [← Real.rpow_add hqw₀_pos, add_neg_cancel, Real.rpow_zero] at hmul
      exact hmul
    have hone_le_sum : ∀ v ∈ sliceRange L j,
        (1 : ℝ) ≤ ∑ w ∈ sliceRange L j',
          (sliceEndpoint L j' w) ^ (2 * (kfn v w : ℝ) * L.α j') *
            ‖(Q_poly L j' w t) ^ (kfn v w)‖ ^ 2 := by
      intro v _
      have hpow : (1 : ℝ) ≤ ((sliceEndpoint L j' w₀) ^ (L.α j') * ‖Q_poly L j' w₀ t‖) ^ (2 * kfn v w₀) :=
        one_le_pow₀ hone_lt.le
      have hrew :
          ((sliceEndpoint L j' w₀) ^ (L.α j') * ‖Q_poly L j' w₀ t‖) ^ (2 * kfn v w₀) =
            (sliceEndpoint L j' w₀) ^ (2 * (kfn v w₀ : ℝ) * L.α j') *
              ‖(Q_poly L j' w₀ t) ^ (kfn v w₀)‖ ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hqw₀_pos.le, norm_pow, ← pow_mul]
        congr 1
        · congr 1; push_cast; ring
        · rw [mul_comm]
      rw [hrew] at hpow
      refine hpow.trans (Finset.single_le_sum
        (f := fun w ↦ (sliceEndpoint L j' w) ^ (2 * (kfn v w : ℝ) * L.α j') *
          ‖(Q_poly L j' w t) ^ (kfn v w)‖ ^ 2) (fun w hw ↦ ?_) hw₀)
      have hqw_pos : (0 : ℝ) < sliceEndpoint L j' w := by
        have : (4 : ℝ) ≤ (L.P j' : ℝ) := by exact_mod_cast L.hP_ge j'
        linarith [(sliceEndpoint_bounds L j' hw).1]
      exact mul_nonneg (Real.rpow_nonneg hqw_pos.le _) (sq_nonneg _)
    have hcs1 : ‖∑ v ∈ sliceRange L j, Q_poly L j v t * R_poly L j v t‖ ≤
        ∑ v ∈ sliceRange L j, ‖Q_poly L j v t‖ * ‖R_poly L j v t‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)
    have hcs2 : (∑ v ∈ sliceRange L j, ‖Q_poly L j v t‖ * ‖R_poly L j v t‖) ^ 2 ≤
        ((sliceRange L j).card : ℝ) *
          ∑ v ∈ sliceRange L j, (‖Q_poly L j v t‖ * ‖R_poly L j v t‖) ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := sliceRange L j)
        (f := fun v ↦ ‖Q_poly L j v t‖ * ‖R_poly L j v t‖)
    calc
      ‖∑ v ∈ sliceRange L j, Q_poly L j v t * R_poly L j v t‖ ^ 2
        ≤ ((sliceRange L j).card : ℝ) *
            ∑ v ∈ sliceRange L j, (‖Q_poly L j v t‖ * ‖R_poly L j v t‖) ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _) hcs1 2).trans hcs2
      _ ≤ ((sliceRange L j).card : ℝ) *
            ∑ v ∈ sliceRange L j, ∑ w ∈ sliceRange L j',
              (sliceEndpoint L j v) ^ (-(2 * L.α j)) *
                (sliceEndpoint L j' w) ^ (2 * (kfn v w : ℝ) * L.α j') *
                ‖R_poly L j v t * (Q_poly L j' w t) ^ (kfn v w)‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v hv ↦ ?_) (Nat.cast_nonneg _)
          have hqv_pos : (0 : ℝ) < sliceEndpoint L j v := by
            have : (4 : ℝ) ≤ (L.P j : ℝ) := by exact_mod_cast L.hP_ge j
            linarith [(sliceEndpoint_bounds L j hv).1]
          have hQsq : ‖Q_poly L j v t‖ ^ 2 ≤ (sliceEndpoint L j v) ^ (-(2 * L.α j)) := by
            calc
              ‖Q_poly L j v t‖ ^ 2
                ≤ ((sliceEndpoint L j v) ^ (-(L.α j))) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) (hsmall v hv) 2
              _ = (sliceEndpoint L j v) ^ (-(2 * L.α j)) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hqv_pos.le]; congr 1; push_cast; ring
          calc
            (‖Q_poly L j v t‖ * ‖R_poly L j v t‖) ^ 2
              = ‖Q_poly L j v t‖ ^ 2 * ‖R_poly L j v t‖ ^ 2 := mul_pow _ _ _
            _ ≤ (sliceEndpoint L j v) ^ (-(2 * L.α j)) * ‖R_poly L j v t‖ ^ 2 :=
                mul_le_mul_of_nonneg_right hQsq (sq_nonneg _)
            _ = (sliceEndpoint L j v) ^ (-(2 * L.α j)) * ‖R_poly L j v t‖ ^ 2 * 1 := (mul_one _).symm
            _ ≤ (sliceEndpoint L j v) ^ (-(2 * L.α j)) * ‖R_poly L j v t‖ ^ 2 *
                  ∑ w ∈ sliceRange L j',
                    (sliceEndpoint L j' w) ^ (2 * (kfn v w : ℝ) * L.α j') *
                      ‖(Q_poly L j' w t) ^ (kfn v w)‖ ^ 2 :=
                mul_le_mul_of_nonneg_left (hone_le_sum v hv) (by positivity)
            _ = ∑ w ∈ sliceRange L j',
                  (sliceEndpoint L j v) ^ (-(2 * L.α j)) *
                    (sliceEndpoint L j' w) ^ (2 * (kfn v w : ℝ) * L.α j') *
                    ‖R_poly L j v t * (Q_poly L j' w t) ^ (kfn v w)‖ ^ 2 := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun w _ ↦ ?_
                rw [norm_mul, mul_pow]
                ring
  -- Integrate the pointwise bound over S
  have hcont_lhs : Continuous (fun t ↦
      ‖∑ v ∈ sliceRange L j, Q_poly L j v t * R_poly L j v t‖ ^ 2) := by
    have hsum : Continuous (fun t ↦ ∑ v ∈ sliceRange L j, Q_poly L j v t * R_poly L j v t) :=
      continuous_finsetSum _ fun v _ ↦ (continuous_Q_poly L j v).mul (continuous_R_poly L j v)
    exact (hsum.norm).pow 2
  have hcont_term : ∀ v w : ℕ, Continuous (fun t ↦
      ‖R_poly L j v t * (Q_poly L j' w t) ^ (kfn v w)‖ ^ 2) := fun v w ↦
    (((continuous_R_poly L j v).mul ((continuous_Q_poly L j' w).pow _)).norm).pow 2
  have hcont_rhs : Continuous (fun t ↦
      ((sliceRange L j).card : ℝ) *
        ∑ v ∈ sliceRange L j, ∑ w ∈ sliceRange L j',
          (sliceEndpoint L j v) ^ (-(2 * L.α j)) *
            (sliceEndpoint L j' w) ^ (2 * (kfn v w : ℝ) * L.α j') *
            ‖R_poly L j v t * (Q_poly L j' w t) ^ (kfn v w)‖ ^ 2) :=
    continuous_const.mul (continuous_finsetSum _ fun v _ ↦ continuous_finsetSum _ fun w _ ↦
      continuous_const.mul (hcont_term v w))
  have hint_mono :
      ∫ t in S, ‖∑ v ∈ sliceRange L j, Q_poly L j v t * R_poly L j v t‖ ^ 2 ≤
        ((sliceRange L j).card : ℝ) *
          ∑ v ∈ sliceRange L j, ∑ w ∈ sliceRange L j',
            (sliceEndpoint L j v) ^ (-(2 * L.α j)) *
              (sliceEndpoint L j' w) ^ (2 * (kfn v w : ℝ) * L.α j') *
              ∫ t in S, ‖R_poly L j v t * (Q_poly L j' w t) ^ (kfn v w)‖ ^ 2 := by
    have h1 := MeasureTheory.setIntegral_mono_on
      ((hcont_lhs.integrableOn_Icc (μ := MeasureTheory.volume)).mono_set hS_sub)
      ((hcont_rhs.integrableOn_Icc (μ := MeasureTheory.volume)).mono_set hS_sub)
      (T_set_measurable L T₁ Tmax j) hpt
    have h2 :
        ∫ t in S, ((sliceRange L j).card : ℝ) *
            ∑ v ∈ sliceRange L j, ∑ w ∈ sliceRange L j',
              (sliceEndpoint L j v) ^ (-(2 * L.α j)) *
                (sliceEndpoint L j' w) ^ (2 * (kfn v w : ℝ) * L.α j') *
                ‖R_poly L j v t * (Q_poly L j' w t) ^ (kfn v w)‖ ^ 2 =
          ((sliceRange L j).card : ℝ) *
            ∑ v ∈ sliceRange L j, ∑ w ∈ sliceRange L j',
              (sliceEndpoint L j v) ^ (-(2 * L.α j)) *
                (sliceEndpoint L j' w) ^ (2 * (kfn v w : ℝ) * L.α j') *
                ∫ t in S, ‖R_poly L j v t * (Q_poly L j' w t) ^ (kfn v w)‖ ^ 2 := by
      rw [MeasureTheory.integral_const_mul]
      congr 1
      have hint_w : ∀ v w : ℕ,
          MeasureTheory.IntegrableOn
            (fun t ↦ (sliceEndpoint L j v) ^ (-(2 * L.α j)) *
              (sliceEndpoint L j' w) ^ (2 * (kfn v w : ℝ) * L.α j') *
              ‖R_poly L j v t * (Q_poly L j' w t) ^ (kfn v w)‖ ^ 2)
            S MeasureTheory.volume := fun v w ↦
        ((hcont_term v w).const_mul _).integrableOn_Icc.mono_set hS_sub
      have hint_v : ∀ v : ℕ,
          MeasureTheory.IntegrableOn
            (fun t ↦ ∑ w ∈ sliceRange L j',
              (sliceEndpoint L j v) ^ (-(2 * L.α j)) *
                (sliceEndpoint L j' w) ^ (2 * (kfn v w : ℝ) * L.α j') *
                ‖R_poly L j v t * (Q_poly L j' w t) ^ (kfn v w)‖ ^ 2)
            S MeasureTheory.volume := fun v ↦
        (continuous_finsetSum _ fun w _ ↦ (hcont_term v w).const_mul _).integrableOn_Icc.mono_set hS_sub
      rw [MeasureTheory.integral_finsetSum _ fun v _ ↦ hint_v v]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [MeasureTheory.integral_finsetSum _ fun w _ ↦ hint_w v w]
      refine Finset.sum_congr rfl fun w _ ↦ MeasureTheory.integral_const_mul _ _
    linarith
  -- Bound each (v, w) term uniformly using hstep_log_kQ and hstep_boundQ
  have hterm_vw : ∀ v ∈ sliceRange L j, ∀ w ∈ sliceRange L j',
      (sliceEndpoint L j v) ^ (-(2 * L.α j)) *
        (sliceEndpoint L j' w) ^ (2 * (kfn v w : ℝ) * L.α j') *
        ∫ t in S, ‖R_poly L j v t * (Q_poly L j' w t) ^ (kfn v w)‖ ^ 2 ≤
      52 * C_mvt *
        (((L.stepKMaxQ j hj + 1 : ℕ) : ℝ) * (L.Q j' : ℝ) ^ 2 *
          (L.P j : ℝ) ^ (-(L.α j - L.α j'))) := by
    intro v hv w hw
    set qv : ℝ := sliceEndpoint L j v
    set qw : ℝ := sliceEndpoint L j' w
    set k : ℕ := kfn v w
    obtain ⟨hPj_qv, hqv_Qj⟩ := sliceEndpoint_bounds L j hv
    obtain ⟨hPj'_qw, hqw_Qj'⟩ := sliceEndpoint_bounds L j' hw
    have hPj_pos : (0 : ℝ) < (L.P j : ℝ) := by
      exact_mod_cast (show 0 < L.P j by have := L.hP_ge j; omega)
    have hPj'_pos : (0 : ℝ) < (L.P j' : ℝ) := by
      exact_mod_cast (show 0 < L.P j' by have := L.hP_ge j'; omega)
    have hQj'_ge1 : (1 : ℝ) ≤ (L.Q j' : ℝ) := by
      have := L.hP_ge j'; have := L.hPQ j'
      exact_mod_cast (show 1 ≤ L.Q j' by omega)
    have hqv_pos : (0 : ℝ) < qv := lt_of_lt_of_le hPj_pos hPj_qv
    have hqw_pos : (0 : ℝ) < qw := lt_of_lt_of_le hPj'_pos hPj'_qw
    have hlog_qw_pos : 0 < Real.log qw :=
      lt_of_lt_of_le (by linarith [log_P_gt_one L j']) (Real.log_le_log hPj'_pos hPj'_qw)
    have hint_le : ∫ t in S, ‖R_poly L j v t * (Q_poly L j' w t) ^ k‖ ^ 2 ≤
        52 * C_mvt * (L.Q j' : ℝ) * ((k + 1 : ℕ) : ℝ) ^ k :=
      (setIntegral_le_intervalIntegral_zero hT₁ hT hS_sub (hcont_term v w)
        (fun _ ↦ sq_nonneg _)).trans
        (R_mul_Q_pow_integral_le L hC_mvt hmvt hε0 hε1 hX16 hT₁ hT hTmax hB j hj hv hw)
    -- Bound qw ^ (2 * k * α j') ≤ qv ^ (2 * α j') * L.Q j'
    have hqwk_le : qw ^ k ≤ qv * (L.Q j' : ℝ) := by
      have hfl : (⌊Real.log qv / Real.log qw⌋₊ : ℝ) ≤ Real.log qv / Real.log qw :=
        Nat.floor_le (by
          have : 0 < Real.log qv := lt_of_lt_of_le (by linarith [log_P_gt_one L j])
            (Real.log_le_log hPj_pos hPj_qv)
          positivity)
      have hle_log : (⌊Real.log qv / Real.log qw⌋₊ : ℝ) * Real.log qw ≤ Real.log qv :=
        (le_div_iff₀ hlog_qw_pos).mp hfl
      rw [← Real.log_pow] at hle_log
      have hpow_le : qw ^ ⌊Real.log qv / Real.log qw⌋₊ ≤ qv :=
        (Real.log_le_log_iff (pow_pos hqw_pos _) hqv_pos).mp hle_log
      calc
        qw ^ k = qw ^ ⌊Real.log qv / Real.log qw⌋₊ * qw := by dsimp only [k, kfn]; rw [pow_succ]
        _ ≤ qv * (L.Q j' : ℝ) := mul_le_mul hpow_le hqw_Qj' hqw_pos.le hqv_pos.le
    have hqw_rpow : qw ^ (2 * (k : ℝ) * L.α j') ≤ qv ^ (2 * L.α j') * (L.Q j' : ℝ) := by
      calc
        qw ^ (2 * (k : ℝ) * L.α j')
          = (qw ^ k) ^ (2 * L.α j') := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hqw_pos.le]; congr 1; ring
        _ ≤ (qv * (L.Q j' : ℝ)) ^ (2 * L.α j') :=
            Real.rpow_le_rpow (pow_nonneg hqw_pos.le k) hqwk_le (by positivity)
        _ = qv ^ (2 * L.α j') * (L.Q j' : ℝ) ^ (2 * L.α j') :=
            Real.mul_rpow hqv_pos.le (by positivity)
        _ ≤ qv ^ (2 * L.α j') * (L.Q j' : ℝ) ^ (1 : ℝ) := by gcongr
        _ = qv ^ (2 * L.α j') * (L.Q j' : ℝ) := by rw [Real.rpow_one]
    -- Bound ((k + 1) : ℝ) ^ k ≤ ((stepKMaxQ + 1) : ℝ) * qv ^ (α j - α j')
    have hk_le_kMax : k ≤ L.stepKMaxQ j hj := by
      dsimp only [k, kfn, ScaleLadder.stepKMaxQ]
      have hdiv : Real.log qv / Real.log qw ≤ Real.log (L.Q j : ℝ) / Real.log (L.P j' : ℝ) :=
        div_le_div₀ (by linarith [log_Q_gt_one L j])
          (Real.log_le_log hqv_pos hqv_Qj)
          (by linarith [log_P_gt_one L j']) (Real.log_le_log hPj'_pos hPj'_qw)
      exact Nat.add_le_add_right (Nat.floor_mono hdiv) 1
    have hk_pow_le : ((k + 1 : ℕ) : ℝ) ^ k ≤
        ((L.stepKMaxQ j hj + 1 : ℕ) : ℝ) * qv ^ (L.α j - L.α j') := by
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hk_split : ((k + 1 : ℕ) : ℝ) ^ k =
          ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ ⌊Real.log qv / Real.log qw⌋₊ := by
        dsimp only [k, kfn]; rw [pow_succ']
      rw [hk_split]
      have hfac1 : ((k + 1 : ℕ) : ℝ) ≤ ((L.stepKMaxQ j hj + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right hk_le_kMax 1
      have hfac2 : ((k + 1 : ℕ) : ℝ) ^ ⌊Real.log qv / Real.log qw⌋₊ ≤ qv ^ (L.α j - L.α j') := by
        have hlog_le : Real.log (((k + 1 : ℕ) : ℝ) ^ ⌊Real.log qv / Real.log qw⌋₊) ≤
            Real.log (qv ^ (L.α j - L.α j')) := by
          rw [Real.log_pow, Real.log_rpow hqv_pos]
          have hfl : (⌊Real.log qv / Real.log qw⌋₊ : ℝ) ≤ Real.log qv / Real.log qw :=
            Nat.floor_le (by
              have : 0 < Real.log qv := lt_of_lt_of_le (by linarith [log_P_gt_one L j])
                (Real.log_le_log hPj_pos hPj_qv)
              positivity)
          have hlog_k : Real.log ((k + 1 : ℕ) : ℝ) ≤ (L.α j - L.α j') * Real.log qw := by
            calc
              Real.log ((k + 1 : ℕ) : ℝ) ≤ Real.log ((L.stepKMaxQ j hj + 1 : ℕ) : ℝ) :=
                Real.log_le_log hk1_pos hfac1
              _ ≤ (L.α j - L.α j') * Real.log (L.P j' : ℝ) := hB.hstep_log_kQ j hj
              _ ≤ (L.α j - L.α j') * Real.log qw :=
                mul_le_mul_of_nonneg_left (Real.log_le_log hPj'_pos hPj'_qw) hα_gap.le
          calc
            (⌊Real.log qv / Real.log qw⌋₊ : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)
              ≤ (Real.log qv / Real.log qw) * ((L.α j - L.α j') * Real.log qw) :=
                mul_le_mul hfl hlog_k (Real.log_nonneg (by exact_mod_cast (show 1 ≤ k + 1 by omega)))
                  (by
                    have : 0 < Real.log qv := lt_of_lt_of_le (by linarith [log_P_gt_one L j])
                      (Real.log_le_log hPj_pos hPj_qv)
                    positivity)
            _ = (L.α j - L.α j') * Real.log qv := by field_simp [hlog_qw_pos.ne']
        exact (Real.log_le_log_iff (pow_pos hk1_pos _) (Real.rpow_pos_of_pos hqv_pos _)).mp hlog_le
      exact mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
    -- Combine all factors
    have hqv_comb :
        qv ^ (-(2 * L.α j)) * qv ^ (2 * L.α j') * qv ^ (L.α j - L.α j') =
          qv ^ (-(L.α j - L.α j')) := by
      rw [← Real.rpow_add hqv_pos, ← Real.rpow_add hqv_pos]
      congr 1; ring
    have hqv_to_Pj : qv ^ (-(L.α j - L.α j')) ≤ (L.P j : ℝ) ^ (-(L.α j - L.α j')) :=
      Real.rpow_le_rpow_of_nonpos hPj_pos hPj_qv (by linarith)
    calc
      qv ^ (-(2 * L.α j)) * qw ^ (2 * (k : ℝ) * L.α j') *
          ∫ t in S, ‖R_poly L j v t * (Q_poly L j' w t) ^ k‖ ^ 2
        ≤ qv ^ (-(2 * L.α j)) * (qv ^ (2 * L.α j') * (L.Q j' : ℝ)) *
            (52 * C_mvt * (L.Q j' : ℝ) * (((L.stepKMaxQ j hj + 1 : ℕ) : ℝ) * qv ^ (L.α j - L.α j'))) := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left hqw_rpow (Real.rpow_nonneg hqv_pos.le _))
            (hint_le.trans (mul_le_mul_of_nonneg_left hk_pow_le (by positivity)))
            (MeasureTheory.setIntegral_nonneg (T_set_measurable L T₁ Tmax j) fun _ _ ↦ sq_nonneg _)
            (by positivity)
      _ = 52 * C_mvt * (((L.stepKMaxQ j hj + 1 : ℕ) : ℝ) * (L.Q j' : ℝ) ^ 2 *
            (qv ^ (-(2 * L.α j)) * qv ^ (2 * L.α j') * qv ^ (L.α j - L.α j'))) := by ring
      _ = 52 * C_mvt * (((L.stepKMaxQ j hj + 1 : ℕ) : ℝ) * (L.Q j' : ℝ) ^ 2 *
            qv ^ (-(L.α j - L.α j'))) := by rw [hqv_comb]
      _ ≤ 52 * C_mvt * (((L.stepKMaxQ j hj + 1 : ℕ) : ℝ) * (L.Q j' : ℝ) ^ 2 *
            (L.P j : ℝ) ^ (-(L.α j - L.α j'))) := by gcongr
  -- Sum over v and w and apply hstep_boundQ
  have hcard_j := sliceRange_card_le L j
  have hcard_j' := sliceRange_card_le L j'
  calc
    ∫ t in S, ‖∑ v ∈ sliceRange L j, Q_poly L j v t * R_poly L j v t‖ ^ 2
      ≤ ((sliceRange L j).card : ℝ) *
          ∑ v ∈ sliceRange L j, ∑ w ∈ sliceRange L j',
            (sliceEndpoint L j v) ^ (-(2 * L.α j)) *
              (sliceEndpoint L j' w) ^ (2 * (kfn v w : ℝ) * L.α j') *
              ∫ t in S, ‖R_poly L j v t * (Q_poly L j' w t) ^ (kfn v w)‖ ^ 2 := hint_mono
    _ ≤ ((sliceRange L j).card : ℝ) *
          ∑ _v ∈ sliceRange L j, ∑ _w ∈ sliceRange L j',
            52 * C_mvt * (((L.stepKMaxQ j hj + 1 : ℕ) : ℝ) * (L.Q j' : ℝ) ^ 2 *
              (L.P j : ℝ) ^ (-(L.α j - L.α j'))) := by
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun v hv ↦ Finset.sum_le_sum fun w hw ↦ hterm_vw v hv w hw)
          (Nat.cast_nonneg _)
    _ = 52 * C_mvt * ((((sliceRange L j).card : ℝ) ^ 2 * ((sliceRange L j').card : ℝ)) *
          ((L.stepKMaxQ j hj + 1 : ℕ) : ℝ) * (L.Q j' : ℝ) ^ 2 *
          (L.P j : ℝ) ^ (-(L.α j - L.α j'))) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ 52 * C_mvt * (((L.sliceFactor j) ^ 2 * (L.sliceFactor j')) *
          ((L.stepKMaxQ j hj + 1 : ℕ) : ℝ) * (L.Q j' : ℝ) ^ 2 *
          (L.P j : ℝ) ^ (-(L.α j - L.α j'))) := by
        have hsq : ((sliceRange L j).card : ℝ) ^ 2 ≤ (L.sliceFactor j) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_j 2
        gcongr
    _ ≤ 52 * C_mvt * (ρ / (2 : ℝ) ^ (j.val + 1)) := by
        exact mul_le_mul_of_nonneg_left (hB.hstep_boundQ j hj) (by positivity)

private lemma sum_inv_two_pow_fin_le_one (J : ℕ) :
    ∑ j : Fin J, (1 : ℝ) / (2 : ℝ) ^ (j.val + 1) ≤ 1 := by
  have h1 : ∑ j : Fin J, (1 : ℝ) / (2 : ℝ) ^ (j.val + 1) =
      ∑ k ∈ Finset.range J, (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (1 : ℝ) / (2 : ℝ) ^ (k + 1))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ', one_div_pow]
    ring
  rw [h1, ← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ J := by positivity
  have hsimp : (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ J - 1) / (1 / 2 - 1)) = 1 - (1 / 2 : ℝ) ^ J := by ring
  linarith

/-- Splitting the $L^2$ integral of the good-cofactor Dirichlet polynomial on $[T_1, T_{\max}]$
into the Ramaré ladder scales $T_j$ (bounded by $C_R \rho$) and the exceptional set $U$. -/
theorem integral_T_and_U_split :
    ∃ C_R : ℝ, 0 < C_R ∧
      ∀ {ε αTop ρ K_cut : ℝ} {h X : ℕ} {T₁ Tmax : ℝ}
        (L : ScaleLadder X ε αTop),
        0 < ε → ε < 1 / 4 → 0 < αTop → αTop < 1 / 20 →
        0 < ρ → ρ < 1 / 4 → 1 ≤ K_cut →
        1 ≤ T₁ → T₁ ≤ Tmax → Tmax ≤ (X : ℝ) →
        Tmax * (L.Q L.jZero : ℝ) ≤ (X : ℝ) →
        16 ≤ (X : ℝ) ^ (ε / 4) →
        L.Bounds h ρ K_cut →
        ∫ t in T₁..Tmax, ‖dirPolyReal (gGood L) X t‖ ^ 2 ≤
          C_R * ρ + ∫ t in U_set L T₁ Tmax, ‖dirPolyReal (gGood L) X t‖ ^ 2 := by
  obtain ⟨C_mvt, hC_mvt, hmvt⟩ := dirichlet_mvt_zero_T
  refine ⟨7060 * C_mvt, by positivity, ?_⟩
  intro ε αTop ρ K_cut h X T₁ Tmax L hε0 hε1 _ hα1 hρ0 _ _ hT₁ hT hTmax hTQ0 hX16 hB
  have hcont_F : Continuous (fun t ↦ ‖dirPolyReal (gGood L) X t‖ ^ 2) := by
    have h1 : Continuous (dirPolyReal (gGood L) X) := by
      unfold dirPolyReal
      refine continuous_finsetSum _ fun _ _ ↦ ?_
      refine continuous_const.mul (Complex.continuous_exp.comp ?_)
      exact ((Complex.continuous_ofReal.neg.mul continuous_const).mul continuous_const)
    exact (h1.norm).pow 2
  rw [integral_Icc_split_T_U L hT hcont_F]
  -- Bound each scale j by 2 * (error_j + main_j)
  have hscale : ∀ j : Fin L.J,
      ∫ t in T_set L T₁ Tmax j, ‖dirPolyReal (gGood L) X t‖ ^ 2 ≤
        6916 * C_mvt * (1 / (L.H j : ℝ) + 1 / (L.P j : ℝ)) +
          (if j.val = 0 then 40 * C_mvt * ρ else 104 * C_mvt * (ρ / (2 : ℝ) ^ (j.val + 1))) := by
    intro j
    let A : ℝ → ℂ := fun t ↦ ∑ v ∈ sliceRange L j, Q_poly L j v t * R_poly L j v t
    let E : ℝ → ℂ := fun t ↦ dirPolyReal (gGood L) X t - A t
    have hcont_A : Continuous A :=
      continuous_finsetSum _ fun v _ ↦ (continuous_Q_poly L j v).mul (continuous_R_poly L j v)
    have hcont_F' : Continuous (dirPolyReal (gGood L) X) := by
      unfold dirPolyReal
      refine continuous_finsetSum _ fun _ _ ↦ ?_
      refine continuous_const.mul (Complex.continuous_exp.comp ?_)
      exact ((Complex.continuous_ofReal.neg.mul continuous_const).mul continuous_const)
    have hcont_E : Continuous E := hcont_F'.sub hcont_A
    have hS_sub : T_set L T₁ Tmax j ⊆ Set.Icc T₁ Tmax := fun _ ht ↦ ht.1
    have htri : ∀ t : ℝ, ‖dirPolyReal (gGood L) X t‖ ^ 2 ≤ 2 * ‖E t‖ ^ 2 + 2 * ‖A t‖ ^ 2 := by
      intro t
      have h1 : ‖dirPolyReal (gGood L) X t‖ ≤ ‖E t‖ + ‖A t‖ := by
        have : dirPolyReal (gGood L) X t = E t + A t := by dsimp only [E]; ring
        rw [this]
        exact norm_add_le _ _
      have h2 : ‖dirPolyReal (gGood L) X t‖ ^ 2 ≤ (‖E t‖ + ‖A t‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖E t‖ - ‖A t‖)]
    have hsplit_int :
        ∫ t in T_set L T₁ Tmax j, ‖dirPolyReal (gGood L) X t‖ ^ 2 ≤
          2 * (∫ t in T_set L T₁ Tmax j, ‖E t‖ ^ 2) +
            2 * (∫ t in T_set L T₁ Tmax j, ‖A t‖ ^ 2) := by
      have hintE : MeasureTheory.IntegrableOn (fun t ↦ ‖E t‖ ^ 2) (T_set L T₁ Tmax j) MeasureTheory.volume :=
        ((hcont_E.norm).pow 2).integrableOn_Icc.mono_set hS_sub
      have hintA : MeasureTheory.IntegrableOn (fun t ↦ ‖A t‖ ^ 2) (T_set L T₁ Tmax j) MeasureTheory.volume :=
        ((hcont_A.norm).pow 2).integrableOn_Icc.mono_set hS_sub
      have hmono := MeasureTheory.setIntegral_mono_on
        (hcont_F.integrableOn_Icc.mono_set hS_sub)
        ((hintE.const_mul 2).add (hintA.const_mul 2))
        (T_set_measurable L T₁ Tmax j) (fun t _ ↦ htri t)
      simp only [Pi.add_apply] at hmono
      rw [MeasureTheory.integral_add (hintE.const_mul 2) (hintA.const_mul 2),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmono
      exact hmono
    have herr := ramare_error_integral_le L hC_mvt hmvt hε0 hε1 hX16 hT₁ hT hTmax j
    by_cases hj0 : j.val = 0
    · rw [ite_eq_left hj0]
      have hj_eq : j = L.jZero := Fin.ext hj0
      subst hj_eq
      have hmain := main_term_jZero_le L hC_mvt hmvt hε0 hε1 hX16 hT₁ hT hTQ0 hB
      linarith
    · rw [ite_eq_right hj0]
      have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj0
      have hmain := main_term_step_le L hC_mvt hmvt hε0 hε1 hα1 hX16 hT₁ hT hTmax hB j hj_pos
      linarith
  have hsum_bound :
      ∑ j : Fin L.J, ∫ t in T_set L T₁ Tmax j, ‖dirPolyReal (gGood L) X t‖ ^ 2 ≤ 7060 * C_mvt * ρ := by
    have h1 :
        ∑ j : Fin L.J, ∫ t in T_set L T₁ Tmax j, ‖dirPolyReal (gGood L) X t‖ ^ 2 ≤
          (∑ j : Fin L.J, 6916 * C_mvt * (1 / (L.H j : ℝ) + 1 / (L.P j : ℝ))) +
          (∑ j : Fin L.J, if j.val = 0 then 40 * C_mvt * ρ else 104 * C_mvt * (ρ / (2 : ℝ) ^ (j.val + 1))) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ ↦ hscale j
    have herr_sum :
        ∑ j : Fin L.J, 6916 * C_mvt * (1 / (L.H j : ℝ) + 1 / (L.P j : ℝ)) ≤ 6916 * C_mvt * ρ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hB.hHP_inv_sum (by positivity)
    have hmain_sum :
        (∑ j : Fin L.J, if j.val = 0 then 40 * C_mvt * ρ else 104 * C_mvt * (ρ / (2 : ℝ) ^ (j.val + 1))) ≤
          144 * C_mvt * ρ := by
      have hpt_le : ∀ j : Fin L.J,
          (if j.val = 0 then 40 * C_mvt * ρ else 104 * C_mvt * (ρ / (2 : ℝ) ^ (j.val + 1))) ≤
            (if j = L.jZero then 40 * C_mvt * ρ else 0) +
              104 * C_mvt * ρ * ((1 : ℝ) / (2 : ℝ) ^ (j.val + 1)) := by
        intro j
        by_cases hj0 : j.val = 0
        · have hjeq : j = L.jZero := Fin.ext hj0
          rw [ite_eq_left hj0, ite_eq_left hjeq]
          have : 0 ≤ 104 * C_mvt * ρ * ((1 : ℝ) / (2 : ℝ) ^ (j.val + 1)) := by positivity
          linarith
        · have hjne : j ≠ L.jZero := fun h ↦ hj0 (congrArg Fin.val h)
          rw [ite_eq_right hj0, ite_eq_right hjne, zero_add]
          ring_nf
          rfl
      calc
        ∑ j : Fin L.J, (if j.val = 0 then 40 * C_mvt * ρ else 104 * C_mvt * (ρ / (2 : ℝ) ^ (j.val + 1)))
          ≤ (∑ j : Fin L.J, if j = L.jZero then 40 * C_mvt * ρ else 0) +
              ∑ j : Fin L.J, 104 * C_mvt * ρ * ((1 : ℝ) / (2 : ℝ) ^ (j.val + 1)) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun j _ ↦ hpt_le j
        _ = 40 * C_mvt * ρ + (104 * C_mvt * ρ) * ∑ j : Fin L.J, (1 : ℝ) / (2 : ℝ) ^ (j.val + 1) := by
            rw [Finset.sum_ite_eq' Finset.univ L.jZero, ite_eq_left (Finset.mem_univ _), ← Finset.mul_sum]
        _ ≤ 40 * C_mvt * ρ + (104 * C_mvt * ρ) * 1 := by
            gcongr
            exact sum_inv_two_pow_fin_le_one L.J
        _ = 144 * C_mvt * ρ := by ring
    linarith
  linarith

/- ### Section 6: Top-Scale Exceptional Set `U` Bound (`exceptional_set_U_card_bound`) -/

private lemma Q_pow_discrete_mvt_le {X h : ℕ} {ε αTop ρ K_cut T₁ Tmax C_dmvt : ℝ}
    (L : ScaleLadder X ε αTop)
    (hC_dmvt : 0 < C_dmvt)
    (hdmvt : ∀ (T : ℝ) (N : ℕ) (a : ℕ → ℂ) (W : Finset ℝ),
      1 ≤ T → 1 ≤ N → WellSpaced W → (∀ t ∈ W, |t| ≤ T) →
      ∑ t ∈ W, ‖dirPoly a N t‖ ^ 2 ≤
        C_dmvt * (T + (N : ℝ)) * (1 + (Real.log (N : ℝ)) ^ 2) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)
    (hα0 : 0 < αTop) (hα1 : αTop < 1 / 20)
    (hX16 : 16 ≤ X)
    (hT₁ : 1 ≤ T₁) (hT : T₁ ≤ Tmax) (hTmax : Tmax ≤ (X : ℝ))
    (hB : L.Bounds h ρ K_cut)
    {W : Finset ℝ} (hW : WellSpaced W) (hWU : ∀ t ∈ W, t ∈ U_set L T₁ Tmax)
    {w : ℕ} (hw : w ∈ sliceRange L L.jLast) :
    let kw : ℕ := ⌈Real.log (X : ℝ) / Real.log (sliceEndpoint L L.jLast w)⌉₊
    ∑ t ∈ W, ‖(Q_poly L L.jLast w t) ^ kw‖ ^ 2 ≤
      40 * C_dmvt * (L.Q L.jLast : ℝ) * (Real.log (X : ℝ)) ^ 2 * ((kw + 1 : ℕ) : ℝ) ^ kw := by
  open scoped Classical in
  intro kw
  let jL := L.jLast
  set qw : ℝ := sliceEndpoint L jL w
  obtain ⟨hPL_qw, hqw_QL⟩ := sliceEndpoint_bounds L jL hw
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX_ge16 : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX16
  have hPL_ge4 : (4 : ℝ) ≤ (L.P jL : ℝ) := by exact_mod_cast L.hP_ge jL
  have hqw_ge4 : (4 : ℝ) ≤ qw := hPL_ge4.trans hPL_qw
  have hqw_pos : (0 : ℝ) < qw := by linarith
  have hlog_PL_gt1 : 1 < Real.log (L.P jL : ℝ) := log_P_gt_one L jL
  have hlog_qw_gt1 : 1 < Real.log qw :=
    hlog_PL_gt1.trans_le (Real.log_le_log (by linarith) hPL_qw)
  have hlog_qw_pos : 0 < Real.log qw := by linarith
  have hlog_X_gt1 : 1 < Real.log (X : ℝ) := by
    have he : Real.exp 1 < (X : ℝ) := by linarith [Real.exp_one_lt_d9]
    have := Real.log_lt_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hkw_pos : 1 ≤ kw := by
    have hpos : 0 < Real.log (X : ℝ) / Real.log qw := div_pos (by linarith) hlog_qw_pos
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
  have hkw_le_topK : kw ≤ L.topK := by
    dsimp only [kw, ScaleLadder.topK]
    refine Nat.ceil_mono ?_
    exact div_le_div_of_nonneg_left (by linarith) (by linarith) (Real.log_le_log (by linarith) hPL_qw)
  have hkw_le_H : kw ≤ L.H jL := hkw_le_topK.trans hB.htop_k
  -- Key sandwich: X ≤ qw ^ kw ≤ X * L.Q jL
  have hX_le_qwk : (X : ℝ) ≤ qw ^ kw := by
    have hle : Real.log (X : ℝ) / Real.log qw ≤ (kw : ℝ) := Nat.le_ceil _
    have hle_log : Real.log (X : ℝ) ≤ (kw : ℝ) * Real.log qw := (div_le_iff₀ hlog_qw_pos).mp hle
    rw [← Real.log_pow] at hle_log
    exact (Real.log_le_log_iff hXpos (pow_pos hqw_pos kw)).mp hle_log
  have hqwk_le : qw ^ kw ≤ (X : ℝ) * (L.Q jL : ℝ) := by
    have hlt_sub : ((kw - 1 : ℕ) : ℝ) < Real.log (X : ℝ) / Real.log qw := by
      by_contra hge
      push Not at hge
      have hceil : kw ≤ kw - 1 := Nat.ceil_le.mpr hge
      omega
    have hlt_log : ((kw - 1 : ℕ) : ℝ) * Real.log qw < Real.log (X : ℝ) :=
      (lt_div_iff₀ hlog_qw_pos).mp hlt_sub
    rw [← Real.log_pow] at hlt_log
    have hpow_le : qw ^ (kw - 1) ≤ (X : ℝ) :=
      ((Real.log_lt_log_iff (pow_pos hqw_pos _) hXpos).mp hlt_log).le
    calc
      qw ^ kw = qw ^ (kw - 1) * qw := by
        conv_lhs => rw [show kw = (kw - 1) + 1 by omega, pow_succ]
      _ ≤ (X : ℝ) * (L.Q jL : ℝ) := mul_le_mul hpow_le hqw_QL hqw_pos.le hXpos.le
  set S : Finset ℕ := primesInSlice L jL w
  set Sk : Finset (Fin kw → ℕ) := Fintype.piFinset fun _ : Fin kw ↦ S
  have hexp_lt3 : Real.exp ((kw : ℝ) / (L.H jL : ℝ)) < 3 := by
    have hHpos : (0 : ℝ) < (L.H jL : ℝ) := by exact_mod_cast L.hH_pos jL
    have hle1 : (kw : ℝ) / (L.H jL : ℝ) ≤ 1 := (div_le_one hHpos).mpr (by exact_mod_cast hkw_le_H)
    have := Real.exp_le_exp.mpr hle1
    linarith [Real.exp_one_lt_d9]
  let N_top : ℕ := 3 * X * L.Q jL
  have hQL_ge1 : 1 ≤ L.Q jL := by have := L.hP_ge jL; have := L.hPQ jL; omega
  have hN_pos : 1 ≤ N_top := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hQL_ge1
  have hprod_bounds : ∀ p ∈ Sk,
      (X : ℝ) ≤ ((∏ i : Fin kw, p i : ℕ) : ℝ) ∧
      ∏ i : Fin kw, p i ∈ Finset.Icc 1 N_top := by
    intro p hp
    have hpi : ∀ i : Fin kw, p i ∈ S := fun i ↦ Fintype.mem_piFinset.mp hp i
    have hlo : (X : ℝ) ≤ ((∏ i : Fin kw, p i : ℕ) : ℝ) := by
      calc
        (X : ℝ) ≤ qw ^ kw := hX_le_qwk
        _ = ∏ _i : Fin kw, qw := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∏ i : Fin kw, (p i : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ hqw_pos.le) fun i _ ↦ (primesInSlice_bounds L jL (hpi i)).2.2.2.1
        _ = ((∏ i : Fin kw, p i : ℕ) : ℝ) := by rw [Nat.cast_prod]
    have hhi : ((∏ i : Fin kw, p i : ℕ) : ℝ) ≤ (N_top : ℝ) := by
      rw [Nat.cast_prod]
      calc
        ∏ i : Fin kw, (p i : ℝ)
          ≤ ∏ _i : Fin kw, (qw * Real.exp (1 / (L.H jL : ℝ))) :=
            Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦
              (primesInSlice_bounds L jL (hpi i)).2.2.2.2.le
        _ = qw ^ kw * Real.exp ((kw : ℝ) / (L.H jL : ℝ)) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← Real.exp_nat_mul]
            congr 2; ring
        _ ≤ ((X : ℝ) * (L.Q jL : ℝ)) * 3 :=
            mul_le_mul hqwk_le hexp_lt3.le (Real.exp_pos _).le (by positivity)
        _ = (N_top : ℝ) := by dsimp only [N_top]; push_cast; ring
    have hd1 : 1 ≤ ∏ i : Fin kw, p i :=
      Finset.one_le_prod fun i _ ↦ (primesInSlice_bounds L jL (hpi i)).1.pos
    exact ⟨hlo, Finset.mem_Icc.mpr ⟨hd1, by exact_mod_cast hhi⟩⟩
  let aw : ℕ → ℂ := fun n ↦
    ((∑ p ∈ Sk.filter (fun p ↦ ∏ i : Fin kw, p i = n), (1 : ℝ) / (n : ℝ) : ℝ) : ℂ)
  have hQpow_eq : ∀ t : ℝ, (Q_poly L jL w t) ^ kw = dirPoly aw N_top t := by
    intro t
    rw [Q_poly_pow_eq_sum_piFinset L jL w kw t]
    rw [← Finset.sum_fiberwise_of_maps_to (fun p hp ↦ (hprod_bounds p hp).2)]
    unfold dirPoly
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [aw]
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have heq : (∏ i : Fin kw, p i) = n := (Finset.mem_filter.mp hp).2
    rw [heq]
  change ∑ t ∈ W, ‖(Q_poly L jL w t) ^ kw‖ ^ 2 ≤ _
  simp_rw [hQpow_eq]
  have hW_abs : ∀ t ∈ W, |t| ≤ Tmax := fun t ht ↦ by
    have hIcc := (hWU t ht).1
    rw [abs_of_nonneg (by linarith [hIcc.1])]
    exact hIcc.2
  have hdmvt_app := hdmvt Tmax N_top aw W (by linarith) hN_pos hW hW_abs
  -- Bound the L² sum of aw via sum_inv_lcm_prime_tuples_le
  have hl2 : ∑ n ∈ Finset.Icc 1 N_top, ‖aw n‖ ^ 2 ≤ ((kw + 1 : ℕ) : ℝ) ^ kw / (X : ℝ) := by
    have hrew :
        ∑ n ∈ Finset.Icc 1 N_top, ‖aw n‖ ^ 2 =
          ∑ p ∈ Sk, ∑ q ∈ Sk, ∑ n ∈ Finset.Icc 1 N_top,
            if (∏ i : Fin kw, p i = n) ∧ (∏ i : Fin kw, q i = n) then (1 : ℝ) / ((n : ℝ) ^ 2) else 0 := by
      calc
        ∑ n ∈ Finset.Icc 1 N_top, ‖aw n‖ ^ 2
          = ∑ n ∈ Finset.Icc 1 N_top,
              (∑ p ∈ Sk.filter (fun p ↦ ∏ i : Fin kw, p i = n), (1 : ℝ) / (n : ℝ)) ^ 2 := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            dsimp only [aw]
            rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        _ = ∑ n ∈ Finset.Icc 1 N_top, ∑ p ∈ Sk, ∑ q ∈ Sk,
              if (∏ i : Fin kw, p i = n) ∧ (∏ i : Fin kw, q i = n) then (1 : ℝ) / ((n : ℝ) ^ 2) else 0 := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [sq, Finset.sum_mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            by_cases hp : ∏ i : Fin kw, p i = n
            · rw [ite_eq_left hp, Finset.sum_filter]
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              by_cases hq : ∏ i : Fin kw, q i = n <;> simp [hp, hq, sq]
            · rw [ite_eq_right hp]
              symm
              refine Finset.sum_eq_zero fun q _ ↦ by simp [hp]
        _ = ∑ p ∈ Sk, ∑ n ∈ Finset.Icc 1 N_top, ∑ q ∈ Sk,
              if (∏ i : Fin kw, p i = n) ∧ (∏ i : Fin kw, q i = n) then (1 : ℝ) / ((n : ℝ) ^ 2) else 0 :=
            Finset.sum_comm
        _ = ∑ p ∈ Sk, ∑ q ∈ Sk, ∑ n ∈ Finset.Icc 1 N_top,
              if (∏ i : Fin kw, p i = n) ∧ (∏ i : Fin kw, q i = n) then (1 : ℝ) / ((n : ℝ) ^ 2) else 0 :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hrew]
    have hpair : ∀ p ∈ Sk, ∀ q ∈ Sk,
        (∑ n ∈ Finset.Icc 1 N_top,
          if (∏ i : Fin kw, p i = n) ∧ (∏ i : Fin kw, q i = n) then (1 : ℝ) / ((n : ℝ) ^ 2) else 0) ≤
        (1 / (X : ℝ)) * ((1 : ℝ) / (Nat.lcm (∏ i : Fin kw, p i) (∏ i : Fin kw, q i) : ℝ)) := by
      intro p hp q hq
      set d₁ : ℕ := ∏ i : Fin kw, p i
      set d₂ : ℕ := ∏ i : Fin kw, q i
      by_cases heq : d₁ = d₂
      · rw [heq, Nat.lcm_self]
        have hd₂_mem : d₂ ∈ Finset.Icc 1 N_top := (hprod_bounds q hq).2
        have hd₂_geX : (X : ℝ) ≤ (d₂ : ℝ) := (hprod_bounds q hq).1
        have hsum_d₂ :
            (∑ n ∈ Finset.Icc 1 N_top, if d₂ = n ∧ d₂ = n then (1 : ℝ) / ((n : ℝ) ^ 2) else 0) =
              (1 : ℝ) / ((d₂ : ℝ) ^ 2) := by
          have hcond : ∀ n, (d₂ = n ∧ d₂ = n) ↔ n = d₂ := fun n ↦ by tauto
          simp_rw [hcond]
          rw [Finset.sum_ite_eq' (Finset.Icc 1 N_top) d₂, ite_eq_left hd₂_mem]
        rw [hsum_d₂]
        have hd₂_pos : (0 : ℝ) < (d₂ : ℝ) := lt_of_lt_of_le hXpos hd₂_geX
        calc
          (1 : ℝ) / ((d₂ : ℝ) ^ 2) = (1 / (d₂ : ℝ)) * (1 / (d₂ : ℝ)) := by ring
          _ ≤ (1 / (X : ℝ)) * (1 / (d₂ : ℝ)) :=
            mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hXpos hd₂_geX) (by positivity)
      · have hzero :
            ∑ n ∈ Finset.Icc 1 N_top,
              (if d₁ = n ∧ d₂ = n then (1 : ℝ) / ((n : ℝ) ^ 2) else 0) = 0 := by
          refine Finset.sum_eq_zero fun n _ ↦ ?_
          rw [ite_eq_right]; rintro ⟨rfl, h2⟩; exact heq h2.symm
        rw [hzero]
        positivity
    calc
      ∑ p ∈ Sk, ∑ q ∈ Sk, ∑ n ∈ Finset.Icc 1 N_top,
          (if (∏ i : Fin kw, p i = n) ∧ (∏ i : Fin kw, q i = n) then (1 : ℝ) / ((n : ℝ) ^ 2) else 0)
        ≤ ∑ p ∈ Sk, ∑ q ∈ Sk,
            (1 / (X : ℝ)) * ((1 : ℝ) / (Nat.lcm (∏ i : Fin kw, p i) (∏ i : Fin kw, q i) : ℝ)) :=
          Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ hpair p hp q hq
      _ = (1 / (X : ℝ)) * ∑ p ∈ Sk, ∑ q ∈ Sk,
            (1 : ℝ) / (Nat.lcm (∏ i : Fin kw, p i) (∏ i : Fin kw, q i) : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]
      _ ≤ (1 / (X : ℝ)) * ((kw + 1 : ℕ) : ℝ) ^ kw := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact sum_inv_lcm_prime_tuples_le kw S
            (fun r hr ↦ (Finset.mem_filter.mp hr).2.1)
            (sum_inv_primesInSlice_le_one L jL w)
      _ = ((kw + 1 : ℕ) : ℝ) ^ kw / (X : ℝ) := by ring
  -- Bound (Tmax + N_top) ≤ 4 * X * L.Q jL and (1 + (log N_top)^2) ≤ 10 * (log X)^2
  have hQL_le_X : (L.Q jL : ℝ) ≤ (X : ℝ) := by
    calc
      (L.Q jL : ℝ) ≤ (X : ℝ) ^ (αTop / 4) := hB.hQ_last_le
      _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = (X : ℝ) := Real.rpow_one _
  have hTN : Tmax + (N_top : ℝ) ≤ 4 * (X : ℝ) * (L.Q jL : ℝ) := by
    have hQL1 : (1 : ℝ) ≤ (L.Q jL : ℝ) := by exact_mod_cast hQL_ge1
    have hN_cast : (N_top : ℝ) = 3 * (X : ℝ) * (L.Q jL : ℝ) := by
      dsimp only [N_top]; push_cast; ring
    rw [hN_cast]; nlinarith
  have hlogN : 1 + (Real.log (N_top : ℝ)) ^ 2 ≤ 10 * (Real.log (X : ℝ)) ^ 2 := by
    have hN_le_X3 : (N_top : ℝ) ≤ (X : ℝ) ^ 3 := by
      have hN_cast : (N_top : ℝ) = 3 * (X : ℝ) * (L.Q jL : ℝ) := by
        dsimp only [N_top]; push_cast; ring
      rw [hN_cast]
      have h1 : 3 * (X : ℝ) * (L.Q jL : ℝ) ≤ 3 * (X : ℝ) * (X : ℝ) :=
        mul_le_mul_of_nonneg_left hQL_le_X (by positivity)
      have h2 : 3 * (X : ℝ) * (X : ℝ) ≤ (X : ℝ) ^ 3 := by nlinarith
      linarith
    have hlog_le : Real.log (N_top : ℝ) ≤ 3 * Real.log (X : ℝ) := by
      calc
        Real.log (N_top : ℝ) ≤ Real.log ((X : ℝ) ^ 3) :=
          Real.log_le_log (by exact_mod_cast hN_pos) hN_le_X3
        _ = 3 * Real.log (X : ℝ) := by rw [Real.log_pow]; norm_num
    have hlog_nn : 0 ≤ Real.log (N_top : ℝ) := Real.log_nonneg (by exact_mod_cast hN_pos)
    have hsq : (Real.log (N_top : ℝ)) ^ 2 ≤ (3 * Real.log (X : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlog_nn hlog_le 2
    nlinarith
  calc
    ∑ t ∈ W, ‖dirPoly aw N_top t‖ ^ 2
      ≤ C_dmvt * (Tmax + (N_top : ℝ)) * (1 + (Real.log (N_top : ℝ)) ^ 2) *
          ∑ n ∈ Finset.Icc 1 N_top, ‖aw n‖ ^ 2 := hdmvt_app
    _ ≤ C_dmvt * (4 * (X : ℝ) * (L.Q jL : ℝ)) * (10 * (Real.log (X : ℝ)) ^ 2) *
          (((kw + 1 : ℕ) : ℝ) ^ kw / (X : ℝ)) := by
        have h1 : C_dmvt * (Tmax + (N_top : ℝ)) * (1 + (Real.log (N_top : ℝ)) ^ 2) ≤
            C_dmvt * (4 * (X : ℝ) * (L.Q jL : ℝ)) * (10 * (Real.log (X : ℝ)) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hTN hC_dmvt.le) hlogN (by positivity) (by positivity)
        exact mul_le_mul h1 hl2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    _ = 40 * C_dmvt * (L.Q jL : ℝ) * (Real.log (X : ℝ)) ^ 2 * ((kw + 1 : ℕ) : ℝ) ^ kw := by
        field_simp [hXpos.ne']
        ring

/-- Cardinality bound for any 1-well-spaced subset $W \subset U \subset [T_1, T_{\max}]$:
$|W| \le X^{3 \alpha_{\mathrm{top}}}$ for all sufficiently large $X \ge X_0(\varepsilon, \alpha_{\mathrm{top}})$. -/
theorem exceptional_set_U_card_bound {ε αTop : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hα0 : 0 < αTop) (hα1 : αTop < 1 / 20) :
    ∃ X₀ : ℕ, ∀ (X h : ℕ) (ρ K_cut T₁ Tmax : ℝ) (L : ScaleLadder X ε αTop),
      X₀ ≤ X → 0 < ρ → ρ < 1 / 4 → 1 ≤ K_cut →
      1 ≤ T₁ → T₁ ≤ Tmax → Tmax ≤ (X : ℝ) →
      L.Bounds h ρ K_cut →
      ∀ W : Finset ℝ, WellSpaced W → (∀ t ∈ W, t ∈ U_set L T₁ Tmax) →
        (W.card : ℝ) ≤ (X : ℝ) ^ (3 * αTop) := by
  obtain ⟨C_dmvt, hC_dmvt, hdmvt⟩ := dirichlet_discrete_mvt
  let U₀ : ℝ := max 4 (max ((160 / αTop) ^ 2) (10 * (|Real.log (40 * C_dmvt)| + 1) / αTop))
  refine ⟨⌈Real.exp U₀⌉₊, ?_⟩
  intro X h ρ K_cut T₁ Tmax L hX0 _ _ _ hT₁ hT hTmax hB W hW hWU
  have hU₀_ge4 : 4 ≤ U₀ := le_max_left _ _
  have hX_ge_exp : Real.exp U₀ ≤ (X : ℝ) := (Nat.le_ceil (Real.exp U₀)).trans (by exact_mod_cast hX0)
  have hX_ge16_real : (16 : ℝ) ≤ (X : ℝ) := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h16 : (16 : ℝ) ≤ Real.exp 4 := by
      calc
        (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
        _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    exact h16.trans ((Real.exp_le_exp.mpr hU₀_ge4).trans hX_ge_exp)
  have hX16 : 16 ≤ X := by exact_mod_cast hX_ge16_real
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  set u : ℝ := Real.log (X : ℝ)
  have hu_ge_U₀ : U₀ ≤ u := by
    have := Real.log_le_log (Real.exp_pos U₀) hX_ge_exp
    rwa [Real.log_exp] at this
  have hu_ge4 : 4 ≤ u := hU₀_ge4.trans hu_ge_U₀
  have hu_pos : 0 < u := by linarith
  let jL := L.jLast
  let kfn : ℕ → ℕ := fun w ↦ ⌈u / Real.log (sliceEndpoint L jL w)⌉₊
  -- For every t ∈ W, 1 ≤ ∑ w ∈ sliceRange L jL, qw^(2 * kw * α jL) * ‖Q_{jL, w}(t)^kw‖^2
  have hpt : ∀ t ∈ W,
      (1 : ℝ) ≤ ∑ w ∈ sliceRange L jL,
        (sliceEndpoint L jL w) ^ (2 * (kfn w : ℝ) * L.α jL) *
          ‖(Q_poly L jL w t) ^ (kfn w)‖ ^ 2 := by
    intro t ht
    have hnot : ¬ IsSmallAtScale L jL t := (hWU t ht).2 jL
    unfold IsSmallAtScale at hnot
    push Not at hnot
    obtain ⟨w₀, hw₀, hQ_big⟩ := hnot
    have hqw₀_pos : (0 : ℝ) < sliceEndpoint L jL w₀ := by
      have : (4 : ℝ) ≤ (L.P jL : ℝ) := by exact_mod_cast L.hP_ge jL
      linarith [(sliceEndpoint_bounds L jL hw₀).1]
    have hone_lt : 1 < (sliceEndpoint L jL w₀) ^ (L.α jL) * ‖Q_poly L jL w₀ t‖ := by
      have hpos : 0 < (sliceEndpoint L jL w₀) ^ (L.α jL) := Real.rpow_pos_of_pos hqw₀_pos _
      have hmul := mul_lt_mul_of_pos_left hQ_big hpos
      rw [← Real.rpow_add hqw₀_pos, add_neg_cancel, Real.rpow_zero] at hmul
      exact hmul
    have hpow : (1 : ℝ) ≤ ((sliceEndpoint L jL w₀) ^ (L.α jL) * ‖Q_poly L jL w₀ t‖) ^ (2 * kfn w₀) :=
      one_le_pow₀ hone_lt.le
    have hrew :
        ((sliceEndpoint L jL w₀) ^ (L.α jL) * ‖Q_poly L jL w₀ t‖) ^ (2 * kfn w₀) =
          (sliceEndpoint L jL w₀) ^ (2 * (kfn w₀ : ℝ) * L.α jL) *
            ‖(Q_poly L jL w₀ t) ^ (kfn w₀)‖ ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hqw₀_pos.le, norm_pow, ← pow_mul]
      congr 1
      · congr 1; push_cast; ring
      · rw [mul_comm]
    rw [hrew] at hpow
    refine hpow.trans (Finset.single_le_sum
      (f := fun w ↦ (sliceEndpoint L jL w) ^ (2 * (kfn w : ℝ) * L.α jL) *
        ‖(Q_poly L jL w t) ^ (kfn w)‖ ^ 2) (fun w hw ↦ ?_) hw₀)
    have hqw_pos : (0 : ℝ) < sliceEndpoint L jL w := by
      have : (4 : ℝ) ≤ (L.P jL : ℝ) := by exact_mod_cast L.hP_ge jL
      linarith [(sliceEndpoint_bounds L jL hw).1]
    exact mul_nonneg (Real.rpow_nonneg hqw_pos.le _) (sq_nonneg _)
  -- Bound the sub-exponential factor 40 * C_dmvt * u^2 * (topK + 1)^topK ≤ X ^ (αTop / 5)
  have hsubexp : 40 * C_dmvt * u ^ 2 * ((L.topK + 1 : ℕ) : ℝ) ^ L.topK ≤ (X : ℝ) ^ (αTop / 5) := by
    have htopK_le : (L.topK : ℝ) ≤ 2 * u ^ ((1 : ℝ) / 10) := by
      have hlog_PL_pos : 0 < Real.log (L.P jL : ℝ) := by linarith [log_P_gt_one L jL]
      have hdiv_le : u / Real.log (L.P jL : ℝ) ≤ u ^ ((1 : ℝ) / 10) := by
        calc
          u / Real.log (L.P jL : ℝ) ≤ u / u ^ ((9 : ℝ) / 10) :=
            div_le_div_of_nonneg_left hu_pos.le (Real.rpow_pos_of_pos hu_pos _) hB.htop_log
          _ = u ^ (1 : ℝ) / u ^ ((9 : ℝ) / 10) := by rw [Real.rpow_one]
          _ = u ^ ((1 : ℝ) / 10) := by
            rw [← Real.rpow_sub hu_pos]
            congr 1; norm_num
      have hu10_ge1 : (1 : ℝ) ≤ u ^ ((1 : ℝ) / 10) :=
        Real.one_le_rpow (by linarith) (by norm_num)
      have hceil_lt : (L.topK : ℝ) < u / Real.log (L.P jL : ℝ) + 1 :=
        Nat.ceil_lt_add_one (div_nonneg hu_pos.le hlog_PL_pos.le)
      linarith
    have htopK1_le : ((L.topK + 1 : ℕ) : ℝ) ≤ 3 * u ^ ((1 : ℝ) / 10) := by
      have hu10_ge1 : (1 : ℝ) ≤ u ^ ((1 : ℝ) / 10) :=
        Real.one_le_rpow (by linarith) (by norm_num)
      push_cast; linarith
    have hlog_u2 : Real.log (u ^ 2) ≤ 10 * u ^ ((1 : ℝ) / 5) := by
      have h1 : u = (u ^ ((1 : ℝ) / 5)) ^ (5 : ℝ) := by
        rw [← Real.rpow_mul hu_pos.le]; norm_num
      have hlog_u : Real.log u ≤ 5 * u ^ ((1 : ℝ) / 5) := by
        conv_lhs => rw [h1]
        rw [Real.log_rpow (Real.rpow_pos_of_pos hu_pos _)]
        have hle := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos ((1 : ℝ) / 5))
        linarith
      rw [Real.log_pow]
      push_cast
      linarith
    have hlog_topK : Real.log (((L.topK + 1 : ℕ) : ℝ) ^ L.topK) ≤ 6 * u ^ ((1 : ℝ) / 5) := by
      rw [Real.log_pow]
      have hlog1 : Real.log ((L.topK + 1 : ℕ) : ℝ) ≤ 3 * u ^ ((1 : ℝ) / 10) := by
        calc
          Real.log ((L.topK + 1 : ℕ) : ℝ) ≤ Real.log (3 * u ^ ((1 : ℝ) / 10)) :=
            Real.log_le_log (by positivity) htopK1_le
          _ ≤ 3 * u ^ ((1 : ℝ) / 10) - 1 := Real.log_le_sub_one_of_pos (by positivity)
          _ ≤ 3 * u ^ ((1 : ℝ) / 10) := by linarith
      calc
        (L.topK : ℝ) * Real.log ((L.topK + 1 : ℕ) : ℝ)
          ≤ (2 * u ^ ((1 : ℝ) / 10)) * (3 * u ^ ((1 : ℝ) / 10)) :=
            mul_le_mul htopK_le hlog1 (Real.log_nonneg (by exact_mod_cast (show 1 ≤ L.topK + 1 by omega)))
              (by positivity)
        _ = 6 * (u ^ ((1 : ℝ) / 10) * u ^ ((1 : ℝ) / 10)) := by ring
        _ = 6 * u ^ ((1 : ℝ) / 5) := by
            rw [← Real.rpow_add hu_pos]; congr 2; norm_num
    have hlog_C : Real.log (40 * C_dmvt) ≤ (αTop / 10) * u := by
      have hu_ge : 10 * (|Real.log (40 * C_dmvt)| + 1) / αTop ≤ u :=
        (le_max_right _ _).trans ((le_max_right _ _).trans hu_ge_U₀)
      have hmul := (div_le_iff₀ hα0).mp hu_ge
      have habs : Real.log (40 * C_dmvt) ≤ |Real.log (40 * C_dmvt)| := le_abs_self _
      linarith
    have h16_le : 16 * u ^ ((1 : ℝ) / 5) ≤ (αTop / 10) * u := by
      have hu_sq : (160 / αTop) ^ 2 ≤ u :=
        (le_max_left _ _).trans ((le_max_right _ _).trans hu_ge_U₀)
      have hsqrt : 160 / αTop ≤ u ^ ((1 : ℝ) / 2) := by
        have h1 : (160 / αTop) ^ (2 : ℝ) ≤ u := by exact_mod_cast hu_sq
        have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        rw [← Real.rpow_mul (by positivity)] at h2
        norm_num at h2
        exact h2
      have hpow_mono : u ^ ((1 : ℝ) / 2) ≤ u ^ ((4 : ℝ) / 5) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hdiv : 160 / αTop ≤ u ^ ((4 : ℝ) / 5) := hsqrt.trans hpow_mono
      have hmul : 160 ≤ αTop * u ^ ((4 : ℝ) / 5) := by
        have := (div_le_iff₀ hα0).mp hdiv; linarith
      have hu_split : u = u ^ ((4 : ℝ) / 5) * u ^ ((1 : ℝ) / 5) := by
        rw [← Real.rpow_add hu_pos]; norm_num
      have hstep : 160 * u ^ ((1 : ℝ) / 5) ≤ αTop * u := by
        calc
          160 * u ^ ((1 : ℝ) / 5) ≤ (αTop * u ^ ((4 : ℝ) / 5)) * u ^ ((1 : ℝ) / 5) :=
            mul_le_mul_of_nonneg_right hmul (by positivity)
          _ = αTop * (u ^ ((4 : ℝ) / 5) * u ^ ((1 : ℝ) / 5)) := by ring
          _ = αTop * u := by rw [← hu_split]
      linarith
    have hlog_tot :
        Real.log (40 * C_dmvt * u ^ 2 * ((L.topK + 1 : ℕ) : ℝ) ^ L.topK) ≤
          Real.log ((X : ℝ) ^ (αTop / 5)) := by
      rw [Real.log_rpow hXpos,
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
      linarith
    exact (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hXpos _)).mp hlog_tot
  -- Bound each slice w ∈ sliceRange L jL uniformly
  have hslice_w : ∀ w ∈ sliceRange L jL,
      (sliceEndpoint L jL w) ^ (2 * (kfn w : ℝ) * L.α jL) *
        ∑ t ∈ W, ‖(Q_poly L jL w t) ^ (kfn w)‖ ^ 2 ≤
      (X : ℝ) ^ (2 * αTop + αTop / 40 + αTop / 4 + αTop / 5) := by
    intro w hw
    set qw : ℝ := sliceEndpoint L jL w
    set kw : ℕ := kfn w
    obtain ⟨hPL_qw, hqw_QL⟩ := sliceEndpoint_bounds L jL hw
    have hPL_ge4 : (4 : ℝ) ≤ (L.P jL : ℝ) := by exact_mod_cast L.hP_ge jL
    have hqw_pos : (0 : ℝ) < qw := by linarith
    have hlog_qw_pos : 0 < Real.log qw :=
      lt_of_lt_of_le (by linarith [log_P_gt_one L jL]) (Real.log_le_log (by linarith) hPL_qw)
    have hkw_pos : 1 ≤ kw := by
      have hpos : 0 < u / Real.log qw := div_pos hu_pos hlog_qw_pos
      exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
    have hkw_le_topK : kw ≤ L.topK := by
      dsimp only [kw, kfn, ScaleLadder.topK]
      refine Nat.ceil_mono ?_
      exact div_le_div_of_nonneg_left hu_pos.le (by linarith [log_P_gt_one L jL])
        (Real.log_le_log (by linarith) hPL_qw)
    have hqwk_le : qw ^ kw ≤ (X : ℝ) * (L.Q jL : ℝ) := by
      have hlt_sub : ((kw - 1 : ℕ) : ℝ) < u / Real.log qw := by
        by_contra hge; push Not at hge
        have : kw ≤ kw - 1 := Nat.ceil_le.mpr hge; omega
      have hlt_log : ((kw - 1 : ℕ) : ℝ) * Real.log qw < u := (lt_div_iff₀ hlog_qw_pos).mp hlt_sub
      rw [← Real.log_pow] at hlt_log
      have hpow_le : qw ^ (kw - 1) ≤ (X : ℝ) :=
        ((Real.log_lt_log_iff (pow_pos hqw_pos _) hXpos).mp hlt_log).le
      calc
        qw ^ kw = qw ^ (kw - 1) * qw := by
          conv_lhs => rw [show kw = (kw - 1) + 1 by omega, pow_succ]
        _ ≤ (X : ℝ) * (L.Q jL : ℝ) := mul_le_mul hpow_le hqw_QL hqw_pos.le hXpos.le
    have hqw_rpow : qw ^ (2 * (kw : ℝ) * L.α jL) ≤ (X : ℝ) ^ (2 * αTop + αTop / 40) := by
      have hXQL_ge1 : (1 : ℝ) ≤ (X : ℝ) * (L.Q jL : ℝ) := by
        have h1 : (4 : ℝ) ≤ (L.Q jL : ℝ) := by
          have := L.hP_ge jL; have := L.hPQ jL; exact_mod_cast (show 4 ≤ L.Q jL by omega)
        nlinarith
      calc
        qw ^ (2 * (kw : ℝ) * L.α jL)
          = (qw ^ kw) ^ (2 * L.α jL) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hqw_pos.le]; congr 1; ring
        _ ≤ ((X : ℝ) * (L.Q jL : ℝ)) ^ (2 * L.α jL) :=
            Real.rpow_le_rpow (pow_nonneg hqw_pos.le kw) hqwk_le (by linarith [L.hα_pos jL])
        _ ≤ ((X : ℝ) * (L.Q jL : ℝ)) ^ (2 * αTop) :=
            Real.rpow_le_rpow_of_exponent_le hXQL_ge1 (by linarith [L.hα_le jL])
        _ ≤ ((X : ℝ) * (X : ℝ) ^ (αTop / 4)) ^ (2 * αTop) :=
            Real.rpow_le_rpow (by positivity)
              (mul_le_mul_of_nonneg_left hB.hQ_last_le hXpos.le) (by positivity)
        _ = (X : ℝ) ^ ((1 + αTop / 4) * (2 * αTop)) := by
            have h1 : (X : ℝ) * (X : ℝ) ^ (αTop / 4) = (X : ℝ) ^ (1 + αTop / 4) := by
              rw [Real.rpow_add hXpos, Real.rpow_one]
            rw [h1, ← Real.rpow_mul hXpos.le]
        _ ≤ (X : ℝ) ^ (2 * αTop + αTop / 40) := by
            refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
            nlinarith
    have hk_pow_mono : ((kw + 1 : ℕ) : ℝ) ^ kw ≤ ((L.topK + 1 : ℕ) : ℝ) ^ L.topK := by
      have hbase : ((kw + 1 : ℕ) : ℝ) ≤ ((L.topK + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right hkw_le_topK 1
      calc
        ((kw + 1 : ℕ) : ℝ) ^ kw ≤ ((L.topK + 1 : ℕ) : ℝ) ^ kw :=
          pow_le_pow_left₀ (by positivity) hbase kw
        _ ≤ ((L.topK + 1 : ℕ) : ℝ) ^ L.topK :=
          pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ L.topK + 1 by omega)) hkw_le_topK
    have hdmvt_w := Q_pow_discrete_mvt_le L hC_dmvt hdmvt hα0 hα1 hX16 hT₁ hT hTmax hB hW hWU hw
    have hsum_w :
        ∑ t ∈ W, ‖(Q_poly L jL w t) ^ kw‖ ^ 2 ≤ (X : ℝ) ^ (αTop / 4 + αTop / 5) := by
      calc
        ∑ t ∈ W, ‖(Q_poly L jL w t) ^ kw‖ ^ 2
          ≤ 40 * C_dmvt * (L.Q jL : ℝ) * u ^ 2 * ((kw + 1 : ℕ) : ℝ) ^ kw := hdmvt_w
        _ = (L.Q jL : ℝ) * (40 * C_dmvt * u ^ 2 * ((kw + 1 : ℕ) : ℝ) ^ kw) := by ring
        _ ≤ (X : ℝ) ^ (αTop / 4) * (40 * C_dmvt * u ^ 2 * ((L.topK + 1 : ℕ) : ℝ) ^ L.topK) := by
            refine mul_le_mul hB.hQ_last_le ?_ (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left hk_pow_mono (by positivity)
        _ ≤ (X : ℝ) ^ (αTop / 4) * (X : ℝ) ^ (αTop / 5) :=
            mul_le_mul_of_nonneg_left hsubexp (by positivity)
        _ = (X : ℝ) ^ (αTop / 4 + αTop / 5) := (Real.rpow_add hXpos _ _).symm
    calc
      qw ^ (2 * (kw : ℝ) * L.α jL) * ∑ t ∈ W, ‖(Q_poly L jL w t) ^ kw‖ ^ 2
        ≤ (X : ℝ) ^ (2 * αTop + αTop / 40) * (X : ℝ) ^ (αTop / 4 + αTop / 5) :=
          mul_le_mul hqw_rpow hsum_w (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = (X : ℝ) ^ (2 * αTop + αTop / 40 + αTop / 4 + αTop / 5) := by
          rw [← Real.rpow_add hXpos]; congr 1; ring
  -- Assemble the full cardinality bound
  calc
    (W.card : ℝ)
      = ∑ _t ∈ W, (1 : ℝ) := by simp
    _ ≤ ∑ t ∈ W, ∑ w ∈ sliceRange L jL,
          (sliceEndpoint L jL w) ^ (2 * (kfn w : ℝ) * L.α jL) *
            ‖(Q_poly L jL w t) ^ (kfn w)‖ ^ 2 := Finset.sum_le_sum hpt
    _ = ∑ w ∈ sliceRange L jL,
          (sliceEndpoint L jL w) ^ (2 * (kfn w : ℝ) * L.α jL) *
            ∑ t ∈ W, ‖(Q_poly L jL w t) ^ (kfn w)‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ ↦ by rw [Finset.mul_sum]
    _ ≤ ∑ _w ∈ sliceRange L jL, (X : ℝ) ^ (2 * αTop + αTop / 40 + αTop / 4 + αTop / 5) :=
        Finset.sum_le_sum hslice_w
    _ = ((sliceRange L jL).card : ℝ) * (X : ℝ) ^ (2 * αTop + αTop / 40 + αTop / 4 + αTop / 5) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (X : ℝ) ^ (αTop / 2) * (X : ℝ) ^ (2 * αTop + αTop / 40 + αTop / 4 + αTop / 5) := by
        exact mul_le_mul_of_nonneg_right ((sliceRange_card_le L jL).trans hB.htop_slice) (by positivity)
    _ = (X : ℝ) ^ (αTop / 2 + (2 * αTop + αTop / 40 + αTop / 4 + αTop / 5)) :=
        (Real.rpow_add hXpos _ _).symm
    _ ≤ (X : ℝ) ^ (3 * αTop) := by
        refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
        linarith

end Ws54
end
end

/-! ### Upstream module `Erdos1201/Ws54ExpSums.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-! # WS54 Elementary Exponential Sums (Euler–Maclaurin & van der Corput) -/

namespace Ws54

/-
## Section 1: Basic definitions (`nit`, `trapWeight`, `exp2piI`) and algebraic lemmas
-/

/-- Multiplicative character `n ↦ n^{-it} = exp(-i t log n)` for `n ≥ 1`. -/
noncomputable def nit (t : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))

/-- Standard additive character `x ↦ e(x) = exp(2πi x)`. -/
noncomputable def exp2piI (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

/-- Continuous piecewise-linear trapezoidal weight with integer knots `N/2`, `N`, `2N`,
`2N + N/2`, equal to `1` on `[N, 2N]` and `0` outside `(N/2, 2N + N/2)`. -/
noncomputable def trapWeight (N : ℕ) (u : ℝ) : ℝ :=
  if u ≤ ((N / 2 : ℕ) : ℝ) then 0
  else if u < (N : ℝ) then (u - ((N / 2 : ℕ) : ℝ)) / ((N - N / 2 : ℕ) : ℝ)
  else if u ≤ 2 * (N : ℝ) then 1
  else if u ≤ ((2 * N + N / 2 : ℕ) : ℝ) then
    (((2 * N + N / 2 : ℕ) : ℝ) - u) / ((N / 2 : ℕ) : ℝ)
  else 0

lemma norm_nit (t : ℝ) (n : ℕ) : ‖nit t n‖ = 1 := by
  unfold nit
  have h : -(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ) =
      ((-t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma nit_mul (t : ℝ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    nit t (m * n) = nit t m * nit t n := by
  unfold nit
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hm) (Nat.cast_ne_zero.mpr hn)]
  push_cast
  rw [mul_add, Complex.exp_add]

lemma nit_conj (t : ℝ) (n : ℕ) : starRingEnd ℂ (nit t n) = nit (-t) n := by
  unfold nit
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma nit_add (s t : ℝ) (n : ℕ) : nit (s + t) n = nit s n * nit t n := by
  unfold nit
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma norm_exp2piI (x : ℝ) : ‖exp2piI x‖ = 1 := by
  unfold exp2piI
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) =
      ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma exp2piI_add (x y : ℝ) : exp2piI (x + y) = exp2piI x * exp2piI y := by
  unfold exp2piI
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma exp2piI_sub (x y : ℝ) : exp2piI (x - y) = exp2piI x * starRingEnd ℂ (exp2piI y) := by
  unfold exp2piI
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma exp2piI_neg (x : ℝ) : exp2piI (-x) = starRingEnd ℂ (exp2piI x) := by
  unfold exp2piI
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma exp2piI_int_mul (m : ℤ) : exp2piI (m : ℝ) = 1 := by
  unfold exp2piI
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((m : ℝ) : ℂ) =
      (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma exp2piI_sub_int (x : ℝ) (m : ℤ) : exp2piI (x - (m : ℝ)) = exp2piI x := by
  rw [sub_eq_add_neg, exp2piI_add, ← Int.cast_neg, exp2piI_int_mul, mul_one]

lemma nit_eq_exp2piI (t : ℝ) (n : ℕ) :
    nit t n = exp2piI (-t / (2 * Real.pi) * Real.log (n : ℝ)) := by
  unfold nit exp2piI
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

lemma trapWeight_nonneg (N : ℕ) (u : ℝ) : 0 ≤ trapWeight N u := by
  unfold trapWeight
  split_ifs with h1 h2 h3 h4
  · exact le_refl 0
  · apply div_nonneg
    · linarith
    · positivity
  · norm_num
  · apply div_nonneg
    · linarith
    · positivity
  · exact le_refl 0

lemma trapWeight_le_one (N : ℕ) (u : ℝ) : trapWeight N u ≤ 1 := by
  unfold trapWeight
  split_ifs with h1 h2 h3 h4
  · norm_num
  · have hle : N / 2 ≤ N := Nat.div_le_self N 2
    have hcast : ((N - N / 2 : ℕ) : ℝ) = (N : ℝ) - ((N / 2 : ℕ) : ℝ) :=
      Nat.cast_sub hle
    have hpos : 0 < ((N - N / 2 : ℕ) : ℝ) := by
      rw [hcast]
      linarith
    rw [div_le_one hpos, hcast]
    linarith
  · exact le_refl 1
  · by_cases h0 : N / 2 = 0
    · simp [h0]
    · have hpos : (0 : ℝ) < ((N / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      rw [div_le_one hpos]
      push_cast
      linarith
  · norm_num

lemma trapWeight_eq_one_of_mem_Icc {N : ℕ} {u : ℝ} (hN : 1 ≤ N)
    (h1 : (N : ℝ) ≤ u) (h2 : u ≤ 2 * (N : ℝ)) : trapWeight N u = 1 := by
  unfold trapWeight
  have hhalf : ((N / 2 : ℕ) : ℝ) < (N : ℝ) := by
    exact_mod_cast Nat.div_lt_self (by omega) (by omega)
  rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left h2]

lemma trapWeight_eq_zero_of_le {N : ℕ} {u : ℝ} (hu : u ≤ ((N / 2 : ℕ) : ℝ)) :
    trapWeight N u = 0 := by
  unfold trapWeight
  rw [ite_eq_left hu]

lemma trapWeight_eq_zero_of_ge_right {N : ℕ} {u : ℝ} (hN : 2 ≤ N)
    (hu : ((2 * N + N / 2 : ℕ) : ℝ) ≤ u) : trapWeight N u = 0 := by
  unfold trapWeight
  have h1 : ((N / 2 : ℕ) : ℝ) < ((2 * N + N / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : N / 2 < 2 * N + N / 2)
  have h2 : (N : ℝ) < ((2 * N + N / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : N < 2 * N + N / 2)
  have h3 : 2 * (N : ℝ) < ((2 * N + N / 2 : ℕ) : ℝ) := by
    have : 2 * N < 2 * N + N / 2 := by omega
    exact_mod_cast this
  rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]
  split_ifs with h4
  · have heq : u = ((2 * N + N / 2 : ℕ) : ℝ) := le_antisymm h4 hu
    simp [heq]
  · rfl

/-- Real-variable version of `u ↦ exp(-i t log u)`. -/
private noncomputable def nitR (t u : ℝ) : ℂ :=
  Complex.exp (-(t : ℂ) * Complex.I * (Real.log u : ℂ))

private lemma nitR_nat (t : ℝ) (n : ℕ) : nitR t (n : ℝ) = nit t n := rfl

private lemma norm_nitR (t u : ℝ) : ‖nitR t u‖ = 1 := by
  unfold nitR
  have h : -(t : ℂ) * Complex.I * (Real.log u : ℂ) =
      ((-t * Real.log u : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma hasDerivAt_nitR (t : ℝ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (nitR t) ((-(t : ℂ) * Complex.I / (u : ℂ)) * nitR t u) u := by
  unfold nitR
  have hlog : HasDerivAt (fun x : ℝ ↦ (Real.log x : ℂ)) ((u⁻¹ : ℝ) : ℂ) u :=
    (Real.hasDerivAt_log hu).ofReal_comp
  have hmul : HasDerivAt (fun x : ℝ ↦ -(t : ℂ) * Complex.I * (Real.log x : ℂ))
      (-(t : ℂ) * Complex.I * ((u⁻¹ : ℝ) : ℂ)) u :=
    hlog.const_mul (-(t : ℂ) * Complex.I)
  refine hmul.cexp.congr_deriv ?_
  push_cast
  ring

private lemma hasDerivAt_dirichlet_antideriv {t : ℝ} (ht : t ≠ 0) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ nitR t x / (-(t : ℂ) * Complex.I))
      (((1 / u : ℝ) : ℂ) * nitR t u) u := by
  refine ((hasDerivAt_nitR t hu).div_const (-(t : ℂ) * Complex.I)).congr_deriv ?_
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  push_cast
  field_simp [htC, huC]

private lemma hasDerivAt_dirichlet_integrand (t : ℝ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ ((1 / x : ℝ) : ℂ) * nitR t x)
      ((-(1 + (t : ℂ) * Complex.I) / (u : ℂ) ^ 2) * nitR t u) u := by
  have hinv : HasDerivAt (fun x : ℝ ↦ ((1 / x : ℝ) : ℂ)) ((-(1 / u ^ 2 : ℝ)) : ℂ) u := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(u ^ 2)⁻¹) u := hasDerivAt_inv hu
    have h2 : (fun x : ℝ ↦ ((1 / x : ℝ) : ℂ)) = (fun x : ℝ ↦ ((x⁻¹ : ℝ) : ℂ)) := by
      ext x; simp [one_div]
    rw [h2]
    simpa [one_div] using h1.ofReal_comp
  refine (hinv.mul (hasDerivAt_nitR t hu)).congr_deriv ?_
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  push_cast
  field_simp [huC]
  ring

theorem dirichlet_zeta_em1 :
    ∃ C : ℝ, 0 < C ∧ ∀ (M N : ℕ) (t : ℝ), 1 ≤ M → M ≤ N → t ≠ 0 →
      ‖∑ n ∈ Finset.Ioc M N, ((1 : ℝ) / (n : ℝ) : ℂ) * nit t n‖ ≤
        C * (1 / |t| + (1 + |t|) / (M : ℝ)) := by
  refine ⟨2, by norm_num, ?_⟩
  intro M N t hM hMN ht
  let f : ℝ → ℂ := fun u ↦ ((1 / u : ℝ) : ℂ) * nitR t u
  let F : ℝ → ℂ := fun u ↦ nitR t u / (-(t : ℂ) * Complex.I)
  let df : ℝ → ℂ := fun u ↦ (-(1 + (t : ℂ) * Complex.I) / (u : ℂ) ^ 2) * nitR t u
  have hf_cont : ∀ a b : ℝ, 0 < a → a ≤ b → ContinuousOn f (Set.Icc a b) := by
    intro a b ha _
    refine ContinuousOn.mul ?_ ?_
    · refine Complex.continuous_ofReal.comp_continuousOn ?_
      refine continuousOn_const.div continuousOn_id ?_
      intro x hx; linarith [hx.1]
    · refine Complex.continuous_exp.comp_continuousOn ?_
      refine continuousOn_const.mul ?_
      refine Complex.continuous_ofReal.comp_continuousOn ?_
      refine Real.continuousOn_log.mono ?_
      intro x hx; exact ne_of_gt (lt_of_lt_of_le ha hx.1)
  have hdf_cont : ∀ a b : ℝ, 0 < a → a ≤ b → ContinuousOn df (Set.Icc a b) := by
    intro a b ha _
    refine ContinuousOn.mul ?_ ?_
    · refine continuousOn_const.div ?_ ?_
      · exact (Complex.continuous_ofReal.comp_continuousOn continuousOn_id).pow 2
      · intro x hx
        have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le ha hx.1)
        exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hx0)
    · refine Complex.continuous_exp.comp_continuousOn ?_
      refine continuousOn_const.mul ?_
      refine Complex.continuous_ofReal.comp_continuousOn ?_
      refine Real.continuousOn_log.mono ?_
      intro x hx; exact ne_of_gt (lt_of_lt_of_le ha hx.1)
  have hdf_bound : ∀ u : ℝ, 0 < u → ‖df u‖ ≤ (1 + |t|) / u ^ 2 := by
    intro u hu
    simp only [df, norm_mul, norm_div, norm_neg, norm_nitR, mul_one, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    gcongr
    calc ‖(1 : ℂ) + (t : ℂ) * Complex.I‖
        ≤ ‖(1 : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = 1 + |t| := by simp [Complex.norm_real]
  -- Bound each step `‖f(n) - ∫_{n-1}^n f(u) du‖ ≤ (1 + |t|) * (1/(n-1) - 1/n)`
  have hstep : ∀ n ∈ Finset.Ioc M N,
      ‖f (n : ℝ) - ∫ u in ((n - 1 : ℕ) : ℝ)..(n : ℝ), f u‖ ≤
        (1 + |t|) * (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
    intro n hn
    have hn_gt : M < n := (Finset.mem_Ioc.mp hn).1
    have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < n - 1)
    have hnm1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : n - 1 ≤ n)
    have hlen : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this]
      push_cast; ring
    have hconst : ∫ _ in ((n - 1 : ℕ) : ℝ)..(n : ℝ), f (n : ℝ) = f (n : ℝ) := by
      rw [intervalIntegral.integral_const, hlen, one_smul]
    have hf_int : IntervalIntegrable f MeasureTheory.volume ((n - 1 : ℕ) : ℝ) (n : ℝ) :=
      (hf_cont _ _ hnm1_pos hnm1_le).intervalIntegrable_of_Icc hnm1_le
    rw [← hconst, ← intervalIntegral.integral_sub intervalIntegrable_const hf_int]
    have hinner : ∀ u ∈ Set.Icc ((n - 1 : ℕ) : ℝ) (n : ℝ),
        ‖f (n : ℝ) - f u‖ ≤ (1 + |t|) * (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
      intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le hnm1_pos hu.1
      have hftc : ∫ v in u..(n : ℝ), df v = f (n : ℝ) - f u := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        · intro x hx
          rw [Set.uIcc_of_le hu.2] at hx
          exact hasDerivAt_dirichlet_integrand t (ne_of_gt (lt_of_lt_of_le hu_pos hx.1))
        · exact (hdf_cont u (n : ℝ) hu_pos hu.2).intervalIntegrable_of_Icc hu.2
      rw [← hftc]
      have hint1 : IntervalIntegrable (fun v ↦ ‖df v‖) MeasureTheory.volume u (n : ℝ) :=
        ((hdf_cont u (n : ℝ) hu_pos hu.2).norm).intervalIntegrable_of_Icc hu.2
      have hint2 : IntervalIntegrable (fun v : ℝ ↦ (1 + |t|) / v ^ 2)
          MeasureTheory.volume ((n - 1 : ℕ) : ℝ) (n : ℝ) := by
        apply ContinuousOn.intervalIntegrable_of_Icc hnm1_le
        refine continuousOn_const.div (continuousOn_id.pow 2) ?_
        intro x hx; exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le hnm1_pos hx.1))
      have hint2' : IntervalIntegrable (fun v : ℝ ↦ (1 + |t|) / v ^ 2)
          MeasureTheory.volume u (n : ℝ) := by
        apply ContinuousOn.intervalIntegrable_of_Icc hu.2
        refine continuousOn_const.div (continuousOn_id.pow 2) ?_
        intro x hx; exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le hu_pos hx.1))
      have hle1 : ‖∫ v in u..(n : ℝ), df v‖ ≤ ∫ v in u..(n : ℝ), ‖df v‖ :=
        intervalIntegral.norm_integral_le_integral_norm hu.2
      have hle2 : ∫ v in u..(n : ℝ), ‖df v‖ ≤ ∫ v in u..(n : ℝ), (1 + |t|) / v ^ 2 := by
        apply intervalIntegral.integral_mono_on hu.2 hint1 hint2'
        intro v hv
        exact hdf_bound v (lt_of_lt_of_le hu_pos hv.1)
      have hle3 : ∫ v in u..(n : ℝ), (1 + |t|) / v ^ 2 ≤
          ∫ v in ((n - 1 : ℕ) : ℝ)..(n : ℝ), (1 + |t|) / v ^ 2 := by
        have hint_left : IntervalIntegrable (fun v : ℝ ↦ (1 + |t|) / v ^ 2)
            MeasureTheory.volume ((n - 1 : ℕ) : ℝ) u := by
          apply ContinuousOn.intervalIntegrable_of_Icc hu.1
          refine continuousOn_const.div (continuousOn_id.pow 2) ?_
          intro x hx; exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le hnm1_pos hx.1))
        have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_left hint2'
        have hnonneg : 0 ≤ ∫ v in ((n - 1 : ℕ) : ℝ)..u, (1 + |t|) / v ^ 2 := by
          apply intervalIntegral.integral_nonneg hu.1
          intro v _; positivity
        linarith
      have hval : ∫ v in ((n - 1 : ℕ) : ℝ)..(n : ℝ), (1 + |t|) / v ^ 2 =
          (1 + |t|) * (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
        have hderiv : ∀ x ∈ Set.uIcc ((n - 1 : ℕ) : ℝ) (n : ℝ),
            HasDerivAt (fun v : ℝ ↦ -(1 + |t|) / v) ((1 + |t|) / x ^ 2) x := by
          intro x hx
          rw [Set.uIcc_of_le hnm1_le] at hx
          have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le hnm1_pos hx.1)
          have h1 : HasDerivAt (fun v : ℝ ↦ v⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx0
          have h2 := h1.const_mul (-(1 + |t|))
          have hfn : (fun v : ℝ ↦ -(1 + |t|) / v) = (fun v : ℝ ↦ -(1 + |t|) * v⁻¹) := by
            ext v; rw [div_eq_mul_inv]
          rw [hfn]
          refine h2.congr_deriv ?_
          rw [div_eq_mul_inv]; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint2]
        ring
      linarith
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 + |t|) *
      (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ))) (f := fun u ↦ f (n : ℝ) - f u)
      (a := ((n - 1 : ℕ) : ℝ)) (b := (n : ℝ)) (by
        intro u hu
        rw [Set.uIoc_of_le hnm1_le] at hu
        exact hinner u ⟨le_of_lt hu.1, hu.2⟩)
    rwa [hlen, abs_of_pos zero_lt_one, mul_one] at hnorm
  -- Split `∑ f(n)` into `∫_M^N f(u) du` + `∑ (f(n) - ∫_{n-1}^n f(u) du)`
  have hsum_int : ∑ n ∈ Finset.Ioc M N, ∫ u in ((n - 1 : ℕ) : ℝ)..(n : ℝ), f u =
      ∫ u in (M : ℝ)..(N : ℝ), f u := by
    clear hstep
    induction N, hMN using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ioc_succ_top hk, ih]
      simp only [Nat.add_sub_cancel]
      have hk_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk_le : (M : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      have hk1_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ k)
      have h1 : IntervalIntegrable f MeasureTheory.volume (M : ℝ) (k : ℝ) :=
        (hf_cont _ _ hk_pos hk_le).intervalIntegrable_of_Icc hk_le
      have h2 : IntervalIntegrable f MeasureTheory.volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
        (hf_cont _ _ (lt_of_lt_of_le hk_pos hk_le) hk1_le).intervalIntegrable_of_Icc hk1_le
      exact intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hmain_int : ‖∫ u in (M : ℝ)..(N : ℝ), f u‖ ≤ 2 / |t| := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hMN_R : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hMN
    have hftc : ∫ u in (M : ℝ)..(N : ℝ), f u = F (N : ℝ) - F (M : ℝ) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro x hx
        rw [Set.uIcc_of_le hMN_R] at hx
        exact hasDerivAt_dirichlet_antideriv ht (ne_of_gt (lt_of_lt_of_le hM_pos hx.1))
      · exact (hf_cont _ _ hM_pos hMN_R).intervalIntegrable_of_Icc hMN_R
    rw [hftc]
    have hFN : ‖F (N : ℝ)‖ = 1 / |t| := by
      simp [F, norm_nitR, Complex.norm_real]
    have hFM : ‖F (M : ℝ)‖ = 1 / |t| := by
      simp [F, norm_nitR, Complex.norm_real]
    calc ‖F (N : ℝ) - F (M : ℝ)‖
        ≤ ‖F (N : ℝ)‖ + ‖F (M : ℝ)‖ := norm_sub_le _ _
      _ = 2 / |t| := by rw [hFN, hFM]; ring
  have htele : ∑ n ∈ Finset.Ioc M N, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
      1 / (M : ℝ) - 1 / (N : ℝ) := by
    clear hstep hsum_int hmain_int
    induction N, hMN using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ioc_succ_top hk, ih]
      simp only [Nat.add_sub_cancel]
      ring
  have hdiff : ∑ n ∈ Finset.Ioc M N, ((1 : ℝ) / (n : ℝ) : ℂ) * nit t n =
      (∫ u in (M : ℝ)..(N : ℝ), f u) +
        ∑ n ∈ Finset.Ioc M N, (f (n : ℝ) - ∫ u in ((n - 1 : ℕ) : ℝ)..(n : ℝ), f u) := by
    rw [← hsum_int, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [f, nitR_nat]
  rw [hdiff]
  have herr_sum :
      ‖∑ n ∈ Finset.Ioc M N, (f (n : ℝ) - ∫ u in ((n - 1 : ℕ) : ℝ)..(n : ℝ), f u)‖ ≤
        (1 + |t|) / (M : ℝ) := by
    calc ‖∑ n ∈ Finset.Ioc M N, (f (n : ℝ) - ∫ u in ((n - 1 : ℕ) : ℝ)..(n : ℝ), f u)‖
        ≤ ∑ n ∈ Finset.Ioc M N, ‖f (n : ℝ) - ∫ u in ((n - 1 : ℕ) : ℝ)..(n : ℝ), f u‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ioc M N, (1 + |t|) * (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) :=
          Finset.sum_le_sum hstep
      _ = (1 + |t|) * ∑ n ∈ Finset.Ioc M N, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
          rw [← Finset.mul_sum]
      _ = (1 + |t|) * (1 / (M : ℝ) - 1 / (N : ℝ)) := by rw [htele]
      _ ≤ (1 + |t|) * (1 / (M : ℝ)) := by
          have h1 : 0 ≤ 1 + |t| := by positivity
          have h2 : 0 ≤ 1 / (N : ℝ) := by positivity
          nlinarith
      _ = (1 + |t|) / (M : ℝ) := by ring
  calc ‖(∫ u in (M : ℝ)..(N : ℝ), f u) +
        ∑ n ∈ Finset.Ioc M N, (f (n : ℝ) - ∫ u in ((n - 1 : ℕ) : ℝ)..(n : ℝ), f u)‖
      ≤ ‖∫ u in (M : ℝ)..(N : ℝ), f u‖ +
          ‖∑ n ∈ Finset.Ioc M N, (f (n : ℝ) - ∫ u in ((n - 1 : ℕ) : ℝ)..(n : ℝ), f u)‖ :=
        norm_add_le _ _
    _ ≤ 2 / |t| + (1 + |t|) / (M : ℝ) := add_le_add hmain_int herr_sum
    _ ≤ 2 * (1 / |t| + (1 + |t|) / (M : ℝ)) := by
        have hnonneg : 0 ≤ (1 + |t|) / (M : ℝ) := by positivity
        have h2t : 2 * (1 / |t|) = 2 / |t| := by ring
        linarith

/-
## Section 3: Summation by parts (Abel summation) & Kusmin–Landau
-/

private lemma abel_identity_Ioc (M N : ℕ) (hMN : M < N) (w : ℕ → ℝ) (z : ℕ → ℂ) :
    ∑ n ∈ Finset.Ioc M N, (w n : ℂ) * z n =
      (w N : ℂ) * (∑ k ∈ Finset.Ioc M N, z k) -
        ∑ n ∈ Finset.Ico (M + 1) N,
          (((w (n + 1) - w n : ℝ) : ℂ)) * (∑ k ∈ Finset.Ioc M n, z k) := by
  induction N, hMN using Nat.le_induction with
  | base =>
    have h1 : Finset.Ioc M (M + 1) = {M + 1} := by ext x; simp
    simp [h1]
  | succ m hm ih =>
    rw [Finset.sum_Ioc_succ_top (by omega), ih]
    rw [Finset.sum_Ico_succ_top hm]
    rw [Finset.sum_Ioc_succ_top (by omega)]
    push_cast
    ring

private lemma sum_Ico_sub_eq (a b : ℕ) (hab : a ≤ b) (g : ℕ → ℝ) :
    ∑ n ∈ Finset.Ico a b, (g (n + 1) - g n) = g b - g a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    ring

lemma abel_summation_Ioc {M N : ℕ} (hMN : M ≤ N) (w : ℕ → ℝ) (z : ℕ → ℂ)
    {W B : ℝ} (hW : 0 ≤ W) (hB : 0 ≤ B)
    (hw_bd : ∀ n ∈ Finset.Ioc M N, 0 ≤ w n ∧ w n ≤ W)
    (hw_mono : (∀ m n, M < m → m ≤ n → n ≤ N → w m ≤ w n) ∨
      (∀ m n, M < m → m ≤ n → n ≤ N → w n ≤ w m))
    (hS : ∀ k, M ≤ k → k ≤ N → ‖∑ n ∈ Finset.Ioc M k, z n‖ ≤ B) :
    ‖∑ n ∈ Finset.Ioc M N, (w n : ℂ) * z n‖ ≤ 2 * W * B := by
  by_cases hlt : M < N
  · rw [abel_identity_Ioc M N hlt w z]
    have hterm1 : ‖(w N : ℂ) * ∑ k ∈ Finset.Ioc M N, z k‖ ≤ W * B := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hwN := hw_bd N (Finset.mem_Ioc.mpr ⟨hlt, le_refl N⟩)
      rw [abs_of_nonneg hwN.1]
      exact mul_le_mul hwN.2 (hS N hMN (le_refl N)) (norm_nonneg _) hW
    have hvar : ∑ n ∈ Finset.Ico (M + 1) N, |w (n + 1) - w n| ≤ W := by
      have hwM1 := hw_bd (M + 1) (Finset.mem_Ioc.mpr ⟨Nat.lt_succ_self M, hlt⟩)
      have hwN := hw_bd N (Finset.mem_Ioc.mpr ⟨hlt, le_refl N⟩)
      rcases hw_mono with hinc | hdec
      · have hcongr : ∑ n ∈ Finset.Ico (M + 1) N, |w (n + 1) - w n| =
            ∑ n ∈ Finset.Ico (M + 1) N, (w (n + 1) - w n) := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [Finset.mem_Ico] at hn
          rw [abs_of_nonneg]
          linarith [hinc n (n + 1) (by omega) (Nat.le_succ n) (by omega)]
        rw [hcongr, sum_Ico_sub_eq (M + 1) N hlt w]
        linarith [hwM1.1, hwN.2]
      · have hcongr : ∑ n ∈ Finset.Ico (M + 1) N, |w (n + 1) - w n| =
            ∑ n ∈ Finset.Ico (M + 1) N, (-(w (n + 1)) - (-(w n))) := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [Finset.mem_Ico] at hn
          rw [abs_of_nonpos]
          · ring
          · linarith [hdec n (n + 1) (by omega) (Nat.le_succ n) (by omega)]
        rw [hcongr, sum_Ico_sub_eq (M + 1) N hlt (fun n ↦ -w n)]
        linarith [hwM1.2, hwN.1]
    have hterm2 : ‖∑ n ∈ Finset.Ico (M + 1) N,
        (((w (n + 1) - w n : ℝ) : ℂ)) * ∑ k ∈ Finset.Ioc M n, z k‖ ≤ W * B := by
      calc ‖∑ n ∈ Finset.Ico (M + 1) N,
            (((w (n + 1) - w n : ℝ) : ℂ)) * ∑ k ∈ Finset.Ioc M n, z k‖
          ≤ ∑ n ∈ Finset.Ico (M + 1) N,
              ‖(((w (n + 1) - w n : ℝ) : ℂ)) * ∑ k ∈ Finset.Ioc M n, z k‖ :=
            norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Ico (M + 1) N, |w (n + 1) - w n| * B := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            rw [Finset.mem_Ico] at hn
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hS n (by omega) (by omega)) (abs_nonneg _)
        _ = (∑ n ∈ Finset.Ico (M + 1) N, |w (n + 1) - w n|) * B := by
            rw [← Finset.sum_mul]
        _ ≤ W * B := mul_le_mul_of_nonneg_right hvar hB
    calc ‖(w N : ℂ) * ∑ k ∈ Finset.Ioc M N, z k -
          ∑ n ∈ Finset.Ico (M + 1) N,
            (((w (n + 1) - w n : ℝ) : ℂ)) * ∑ k ∈ Finset.Ioc M n, z k‖
        ≤ ‖(w N : ℂ) * ∑ k ∈ Finset.Ioc M N, z k‖ +
            ‖∑ n ∈ Finset.Ico (M + 1) N,
              (((w (n + 1) - w n : ℝ) : ℂ)) * ∑ k ∈ Finset.Ioc M n, z k‖ :=
          norm_sub_le _ _
      _ ≤ W * B + W * B := add_le_add hterm1 hterm2
      _ = 2 * W * B := by ring
  · have heq : M = N := by omega
    subst heq
    simp only [Finset.Ioc_eq_empty_of_le (le_refl M), Finset.sum_empty, norm_zero]
    positivity

private lemma sin_pi_ge_two_mul_theta {x θ : ℝ} (hθ : 0 < θ) (hx1 : θ ≤ x) (hx2 : x ≤ 1 - θ) :
    2 * θ ≤ Real.sin (Real.pi * x) := by
  by_cases hhalf : x ≤ 1 / 2
  · have h0 : 0 ≤ Real.pi * x := by nlinarith [Real.pi_pos]
    have h1 : Real.pi * x ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hsin := Real.mul_le_sin h0 h1
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsimp : 2 / Real.pi * (Real.pi * x) = 2 * x := by field_simp
    linarith
  · push Not at hhalf
    have h0 : 0 ≤ Real.pi * (1 - x) := by nlinarith [Real.pi_pos]
    have h1 : Real.pi * (1 - x) ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hsin := Real.mul_le_sin h0 h1
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsimp : 2 / Real.pi * (Real.pi * (1 - x)) = 2 * (1 - x) := by field_simp
    have hsym : Real.sin (Real.pi * (1 - x)) = Real.sin (Real.pi * x) := by
      have : Real.pi * (1 - x) = Real.pi - Real.pi * x := by ring
      rw [this, Real.sin_pi_sub]
    linarith

private lemma cot_pi_antitone {x y : ℝ} (hx0 : 0 < x) (hxy : x ≤ y) (hy1 : y < 1) :
    Real.cos (Real.pi * y) / Real.sin (Real.pi * y) ≤
      Real.cos (Real.pi * x) / Real.sin (Real.pi * x) := by
  have hsx : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hsy : 0 < Real.sin (Real.pi * y) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  rw [div_le_div_iff₀ hsy hsx]
  have hsub : Real.cos (Real.pi * x) * Real.sin (Real.pi * y) -
      Real.cos (Real.pi * y) * Real.sin (Real.pi * x) =
      Real.sin (Real.pi * (y - x)) := by
    have : Real.pi * (y - x) = Real.pi * y - Real.pi * x := by ring
    rw [this, Real.sin_sub]
    ring
  have hnonneg : 0 ≤ Real.sin (Real.pi * (y - x)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  linarith

private lemma cot_factor_mul_exp2piI_sub_one {x : ℝ} (hsin : Real.sin (Real.pi * x) ≠ 0) :
    (-(1 / 2 : ℂ) - (Complex.I / 2) * ((Real.cos (Real.pi * x) / Real.sin (Real.pi * x) : ℝ) : ℂ)) *
      (exp2piI x - 1) = 1 := by
  unfold exp2piI
  have heq : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * (Real.pi * x) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq, Complex.exp_mul_I]
  set s : ℂ := (Real.sin (Real.pi * x) : ℂ)
  set c : ℂ := (Real.cos (Real.pi * x) : ℂ)
  have hcos : Complex.cos ((2 * (Real.pi * x) : ℝ) : ℂ) = 1 - 2 * s ^ 2 := by
    rw [← Complex.ofReal_cos, Real.cos_two_mul']
    have : Real.cos (Real.pi * x) ^ 2 - Real.sin (Real.pi * x) ^ 2 =
        1 - 2 * Real.sin (Real.pi * x) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (Real.pi * x)]
    rw [this]
    simp only [s, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_pow]
  have hsin2 : Complex.sin ((2 * (Real.pi * x) : ℝ) : ℂ) = 2 * s * c := by
    rw [← Complex.ofReal_sin, Real.sin_two_mul]
    simp only [s, c, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [hcos, hsin2]
  have hsinC : s ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hpyth : s ^ 2 + c ^ 2 = 1 := by
    simp only [s, c]
    exact_mod_cast Real.sin_sq_add_cos_sq (Real.pi * x)
  rw [Complex.ofReal_div]
  change (-(1 / 2 : ℂ) - Complex.I / 2 * (c / s)) * (1 - 2 * s ^ 2 + 2 * s * c * Complex.I - 1) = 1
  field_simp [hsinC]
  linear_combination 2 * s * hpyth - 2 * s * c ^ 2 * Complex.I_sq

private lemma sum_Ico_parts (a b : ℕ) (hab : a < b) (c s : ℕ → ℂ) :
    ∑ n ∈ Finset.Ico a b, c n * (s (n + 1) - s n) =
      c (b - 1) * s b - c a * s a -
        ∑ n ∈ Finset.Ico a (b - 1), (c (n + 1) - c n) * s (n + 1) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp
    ring
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top (by omega), ih]
    simp only [Nat.add_sub_cancel]
    have hm1 : a ≤ m - 1 := by omega
    have hsplit : Finset.Ico a m = insert (m - 1) (Finset.Ico a (m - 1)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotmem : m - 1 ∉ Finset.Ico a (m - 1) := by simp
    rw [hsplit, Finset.sum_insert hnotmem]
    have hsucc : m - 1 + 1 = m := by omega
    rw [hsucc]
    ring

lemma kusmin_landau {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℝ) {θ : ℝ}
    (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hΔ_bd : ∀ n ∈ Finset.Ico a b, θ ≤ f (n + 1) - f n ∧ f (n + 1) - f n ≤ 1 - θ)
    (hΔ_mono : ∀ m n, a ≤ m → m ≤ n → n < b → f (m + 1) - f m ≤ f (n + 1) - f n) :
    ‖∑ n ∈ Finset.Icc a b, exp2piI (f n)‖ ≤ 2 / θ := by
  by_cases hlt : a < b
  · let Δ : ℕ → ℝ := fun n ↦ f (n + 1) - f n
    let s : ℕ → ℂ := fun n ↦ exp2piI (f n)
    let cotΔ : ℕ → ℝ := fun n ↦ Real.cos (Real.pi * Δ n) / Real.sin (Real.pi * Δ n)
    let c : ℕ → ℂ := fun n ↦ -(1 / 2 : ℂ) - (Complex.I / 2) * (cotΔ n : ℂ)
    have hcot_bd : ∀ n ∈ Finset.Ico a b, |cotΔ n| ≤ 1 / (2 * θ) := by
      intro n hn
      have hbd := hΔ_bd n hn
      have hsin : 2 * θ ≤ Real.sin (Real.pi * Δ n) := sin_pi_ge_two_mul_theta hθ hbd.1 hbd.2
      have hsin_pos : 0 < Real.sin (Real.pi * Δ n) := by linarith
      simp only [cotΔ, abs_div, abs_of_pos hsin_pos]
      calc |Real.cos (Real.pi * Δ n)| / Real.sin (Real.pi * Δ n)
          ≤ 1 / Real.sin (Real.pi * Δ n) := by
            gcongr
            exact Real.abs_cos_le_one _
        _ ≤ 1 / (2 * θ) := by
            gcongr
    have hc_bd : ∀ n ∈ Finset.Ico a b, ‖c n‖ ≤ 1 / 2 + 1 / (4 * θ) := by
      intro n hn
      calc ‖-(1 / 2 : ℂ) - (Complex.I / 2) * (cotΔ n : ℂ)‖
          ≤ ‖-(1 / 2 : ℂ)‖ + ‖(Complex.I / 2) * (cotΔ n : ℂ)‖ := norm_sub_le _ _
        _ = 1 / 2 + (1 / 2) * |cotΔ n| := by
            simp [Complex.norm_real]
        _ ≤ 1 / 2 + (1 / 2) * (1 / (2 * θ)) := by
            gcongr
            exact hcot_bd n hn
        _ = 1 / 2 + 1 / (4 * θ) := by ring
    have hrewrite : ∑ n ∈ Finset.Ico a b, s n =
        ∑ n ∈ Finset.Ico a b, c n * (s (n + 1) - s n) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hbd := hΔ_bd n hn
      have hsin_pos : 0 < Real.sin (Real.pi * Δ n) := by
        linarith [sin_pi_ge_two_mul_theta hθ hbd.1 hbd.2]
      have hs_diff : s (n + 1) - s n = s n * (exp2piI (Δ n) - 1) := by
        simp only [s, Δ]
        have hf : f (n + 1) = f n + (f (n + 1) - f n) := by ring
        conv_lhs => rw [hf, exp2piI_add]
        ring
      rw [hs_diff, ← mul_assoc, mul_comm (c n) (s n), mul_assoc,
        cot_factor_mul_exp2piI_sub_one (ne_of_gt hsin_pos), mul_one]
    have hsplit : ∑ n ∈ Finset.Icc a b, s n = (∑ n ∈ Finset.Ico a b, s n) + s b := by
      have hset : Finset.Icc a b = insert b (Finset.Ico a b) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hset, Finset.sum_insert (by simp), add_comm]
    rw [show (∑ n ∈ Finset.Icc a b, exp2piI (f n)) = ∑ n ∈ Finset.Icc a b, s n from rfl,
      hsplit, hrewrite, sum_Ico_parts a b hlt c s]
    have ha_mem : a ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨le_refl a, hlt⟩
    have hbm1_mem : b - 1 ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hsum_diff : ‖∑ n ∈ Finset.Ico a (b - 1), (c (n + 1) - c n) * s (n + 1)‖ ≤
        1 / (2 * θ) := by
      have hnorm_step : ∀ n ∈ Finset.Ico a (b - 1),
          ‖(c (n + 1) - c n) * s (n + 1)‖ = (1 / 2) * (cotΔ n - cotΔ (n + 1)) := by
        intro n hn
        rw [Finset.mem_Ico] at hn
        have hdiff_c : c (n + 1) - c n =
            (Complex.I / 2) * (((cotΔ n - cotΔ (n + 1) : ℝ) : ℂ)) := by
          simp only [c]
          push_cast
          ring
        rw [hdiff_c, norm_mul, norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_eq_abs]
        have hs1 : ‖s (n + 1)‖ = 1 := norm_exp2piI _
        rw [hs1, mul_one]
        have hbd1 := hΔ_bd n (Finset.mem_Ico.mpr ⟨hn.1, by omega⟩)
        have hbd2 := hΔ_bd (n + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        have hmono := hΔ_mono n (n + 1) hn.1 (Nat.le_succ n) (by omega)
        have hcot_le : cotΔ (n + 1) ≤ cotΔ n :=
          cot_pi_antitone (by linarith) hmono (by linarith)
        rw [abs_of_nonneg (by linarith)]
      calc ‖∑ n ∈ Finset.Ico a (b - 1), (c (n + 1) - c n) * s (n + 1)‖
          ≤ ∑ n ∈ Finset.Ico a (b - 1), ‖(c (n + 1) - c n) * s (n + 1)‖ := norm_sum_le _ _
        _ = ∑ n ∈ Finset.Ico a (b - 1), (1 / 2) * (cotΔ n - cotΔ (n + 1)) :=
            Finset.sum_congr rfl hnorm_step
        _ = (1 / 2) * ∑ n ∈ Finset.Ico a (b - 1), ((-cotΔ (n + 1)) - (-cotΔ n)) := by
            rw [← Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun n _ ↦ by ring
        _ = (1 / 2) * (cotΔ a - cotΔ (b - 1)) := by
            rw [sum_Ico_sub_eq a (b - 1) (by omega) (fun n ↦ -cotΔ n)]
            ring
        _ ≤ (1 / 2) * (|cotΔ a| + |cotΔ (b - 1)|) := by
            have h1 := le_abs_self (cotΔ a)
            have h2 := neg_le_abs (cotΔ (b - 1))
            linarith
        _ ≤ (1 / 2) * (1 / (2 * θ) + 1 / (2 * θ)) := by
            gcongr
            · exact hcot_bd a ha_mem
            · exact hcot_bd (b - 1) hbm1_mem
        _ = 1 / (2 * θ) := by ring
    have hsb : ‖s b‖ = 1 := norm_exp2piI _
    have hsa : ‖s a‖ = 1 := norm_exp2piI _
    have hcb : ‖c (b - 1) * s b‖ ≤ 1 / 2 + 1 / (4 * θ) := by
      rw [norm_mul, hsb, mul_one]; exact hc_bd (b - 1) hbm1_mem
    have hca : ‖c a * s a‖ ≤ 1 / 2 + 1 / (4 * θ) := by
      rw [norm_mul, hsa, mul_one]; exact hc_bd a ha_mem
    have htri1 : ‖c (b - 1) * s b - c a * s a -
        ∑ n ∈ Finset.Ico a (b - 1), (c (n + 1) - c n) * s (n + 1) + s b‖ ≤
        ‖c (b - 1) * s b‖ + ‖c a * s a‖ +
          ‖∑ n ∈ Finset.Ico a (b - 1), (c (n + 1) - c n) * s (n + 1)‖ + ‖s b‖ := by
      calc ‖c (b - 1) * s b - c a * s a -
            ∑ n ∈ Finset.Ico a (b - 1), (c (n + 1) - c n) * s (n + 1) + s b‖
          ≤ ‖c (b - 1) * s b - c a * s a -
              ∑ n ∈ Finset.Ico a (b - 1), (c (n + 1) - c n) * s (n + 1)‖ + ‖s b‖ :=
            norm_add_le _ _
        _ ≤ (‖c (b - 1) * s b - c a * s a‖ +
              ‖∑ n ∈ Finset.Ico a (b - 1), (c (n + 1) - c n) * s (n + 1)‖) + ‖s b‖ := by
            gcongr; exact norm_sub_le _ _
        _ ≤ (‖c (b - 1) * s b‖ + ‖c a * s a‖ +
              ‖∑ n ∈ Finset.Ico a (b - 1), (c (n + 1) - c n) * s (n + 1)‖) + ‖s b‖ := by
            gcongr; exact norm_sub_le _ _
        _ = _ := by ring
    have h2le : (2 : ℝ) ≤ 1 / θ := by
      rw [le_div_iff₀ hθ]; linarith
    have hfinal : (1 / 2 + 1 / (4 * θ)) + (1 / 2 + 1 / (4 * θ)) + 1 / (2 * θ) + 1 = 2 + 1 / θ := by
      field_simp; ring
    have h2div : 2 / θ = 1 / θ + 1 / θ := by ring
    linarith
  · have heq : a = b := by omega
    subst heq
    simp only [Finset.Icc_self, Finset.sum_singleton, norm_exp2piI]
    rw [le_div_iff₀ hθ]
    linarith

/-
## Section 4: van der Corput 2nd derivative test (`vdc_2nd_deriv`)
-/

private lemma vdc_2nd_diff {M N : ℕ} (hMN : M ≤ N) (f : ℕ → ℝ) {lam R : ℝ}
    (hlam : 0 < lam) (hR : 1 ≤ R)
    (hstep : ∀ n, M + 1 ≤ n → n + 1 ≤ N - 1 →
      lam ≤ (f (n + 2) - f (n + 1)) - (f (n + 1) - f n))
    (hspan : M + 2 ≤ N →
      (f N - f (N - 1)) - (f (M + 2) - f (M + 1)) ≤ R * lam * ((N - M : ℕ) : ℝ)) :
    ‖∑ n ∈ Finset.Ioc M N, exp2piI (f n)‖ ≤
      16 * R * (((N - M : ℕ) : ℝ) * Real.sqrt lam + 1 / Real.sqrt lam) := by
  by_cases hlam_big : 1 / 4 ≤ lam
  · have hsqrt : 1 / 2 ≤ Real.sqrt lam := by
      have h1 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← h1]
      exact Real.sqrt_le_sqrt hlam_big
    calc ‖∑ n ∈ Finset.Ioc M N, exp2piI (f n)‖
        ≤ ∑ n ∈ Finset.Ioc M N, ‖exp2piI (f n)‖ := norm_sum_le _ _
      _ = ((N - M : ℕ) : ℝ) := by simp [norm_exp2piI]
      _ ≤ 16 * R * (((N - M : ℕ) : ℝ) * Real.sqrt lam + 1 / Real.sqrt lam) := by
          have h1 : 0 ≤ 1 / Real.sqrt lam := by positivity
          have h2 : ((N - M : ℕ) : ℝ) ≤ 2 * (((N - M : ℕ) : ℝ) * Real.sqrt lam) := by nlinarith
          nlinarith
  · push Not at hlam_big
    set θ : ℝ := Real.sqrt lam with hθ_def
    have hθ_pos : 0 < θ := Real.sqrt_pos.mpr hlam
    have hθ_lt : θ < 1 / 2 := by
      have h1 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← h1]
      exact Real.sqrt_lt_sqrt (le_of_lt hlam) hlam_big
    have hθ_sq : θ ^ 2 = lam := Real.sq_sqrt (le_of_lt hlam)
    have h1_le_inv : 1 ≤ 1 / θ := by
      rw [le_div_iff₀ hθ_pos]; linarith
    by_cases hsmall : N < M + 2
    · by_cases heq : M = N
      · subst heq
        simp only [Finset.Ioc_eq_empty_of_le (le_refl M), Finset.sum_empty, norm_zero]
        positivity
      · have hN1 : N = M + 1 := by omega
        subst hN1
        have hsing : Finset.Ioc M (M + 1) = {M + 1} := by ext x; simp
        simp only [hsing, Finset.sum_singleton, norm_exp2piI]
        have h0 : 0 ≤ (((M + 1 - M : ℕ) : ℝ) * θ) := by positivity
        nlinarith
    · push Not at hsmall
      let Δ : ℕ → ℝ := fun n ↦ f (n + 1) - f n
      -- Step growth of `Δ` on `Ioc M (N - 1)`
      have hΔ_growth : ∀ p q, M + 1 ≤ p → p ≤ q → q ≤ N - 1 →
          lam * ((q - p : ℕ) : ℝ) ≤ Δ q - Δ p := by
        intro p q hp hpq hq
        induction q, hpq using Nat.le_induction with
        | base => simp
        | succ k hk ih =>
          have hih := ih (by omega)
          have h1 := hstep k (by omega) (by omega)
          have hsub : ((k + 1 - p : ℕ) : ℝ) = ((k - p : ℕ) : ℝ) + 1 := by
            have : k + 1 - p = (k - p) + 1 := by omega
            rw [this]; push_cast; ring
          rw [hsub]
          dsimp only [Δ] at hih ⊢
          linarith
      have hΔ_mono : ∀ p q, M + 1 ≤ p → p ≤ q → q ≤ N - 1 → Δ p ≤ Δ q := by
        intro p q hp hpq hq
        have hg := hΔ_growth p q hp hpq hq
        have h0 : 0 ≤ lam * ((q - p : ℕ) : ℝ) := by positivity
        linarith
      set S : Finset ℕ := Finset.Ioc M (N - 1) with hS_def
      have hsplit_N : Finset.Ioc M N = insert N S := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert, S]; omega
      have hN_notmem : N ∉ S := by simp [S]; omega
      set m0 : ℤ := ⌊Δ (M + 1)⌋ with hm0_def
      set m1 : ℤ := ⌊Δ (N - 1)⌋ + 1 with hm1_def
      let cls : ℕ → ℤ × Bool := fun n ↦
        let m : ℤ := ⌊Δ n⌋
        if Δ n < (m : ℝ) + θ then (m, true)
        else if Δ n ≤ (m : ℝ) + 1 - θ then (m, false)
        else (m + 1, true)
      have hmaps : ∀ n ∈ S, cls n ∈ (Finset.Icc m0 m1) ×ˢ ({true, false} : Finset Bool) := by
        intro n hn
        rw [Finset.mem_Ioc] at hn
        have hlo : Δ (M + 1) ≤ Δ n := hΔ_mono (M + 1) n (le_refl _) (by omega) hn.2
        have hhi : Δ n ≤ Δ (N - 1) := hΔ_mono n (N - 1) (by omega) hn.2 (le_refl _)
        have hfl_lo : m0 ≤ ⌊Δ n⌋ := Int.floor_mono hlo
        have hfl_hi : ⌊Δ n⌋ ≤ ⌊Δ (N - 1)⌋ := Int.floor_mono hhi
        simp only [cls, Finset.mem_product, Finset.mem_Icc, Finset.mem_insert,
          Finset.mem_singleton]
        split_ifs <;> refine ⟨⟨by omega, by omega⟩, by simp⟩
      have hfiber_sum : ∑ n ∈ S, exp2piI (f n) =
          ∑ p ∈ (Finset.Icc m0 m1) ×ˢ ({true, false} : Finset Bool),
            ∑ n ∈ S.filter (fun n ↦ cls n = p), exp2piI (f n) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      -- Bound each `(m, true)` fiber (near-integer points)
      have htrue_bd : ∀ m : ℤ,
          ‖∑ n ∈ S.filter (fun n ↦ cls n = (m, true)), exp2piI (f n)‖ ≤ 3 / θ := by
        intro m
        set F := S.filter (fun n ↦ cls n = (m, true))
        by_cases hne : F.Nonempty
        · have hmem_bd : ∀ n ∈ F, (m : ℝ) - θ < Δ n ∧ Δ n < (m : ℝ) + θ := by
            intro n hn
            simp only [F, Finset.mem_filter, cls] at hn
            have hfl_le : (⌊Δ n⌋ : ℝ) ≤ Δ n := Int.floor_le (Δ n)
            have hfl_lt : Δ n < (⌊Δ n⌋ : ℝ) + 1 := Int.lt_floor_add_one (Δ n)
            rcases hn with ⟨_, hcls⟩
            split_ifs at hcls with h1 h2
            · have hm_eq : ⌊Δ n⌋ = m := by simpa using congrArg Prod.fst hcls
              rw [← hm_eq]
              exact ⟨by linarith, h1⟩
            · simp at hcls
            · have hm_eq : ⌊Δ n⌋ + 1 = m := by simpa using congrArg Prod.fst hcls
              have hmR : (m : ℝ) = (⌊Δ n⌋ : ℝ) + 1 := by exact_mod_cast hm_eq.symm
              push Not at h2
              exact ⟨by linarith, by linarith⟩
          let p := F.min' hne
          let q := F.max' hne
          have hpF : p ∈ F := Finset.min'_mem F hne
          have hqF : q ∈ F := Finset.max'_mem F hne
          have hpS : p ∈ S := (Finset.mem_filter.mp hpF).1
          have hqS : q ∈ S := (Finset.mem_filter.mp hqF).1
          have hpq : p ≤ q := Finset.min'_le F q hqF
          have hsub : F ⊆ Finset.Icc p q := by
            intro x hx
            exact Finset.mem_Icc.mpr ⟨Finset.min'_le F x hx, Finset.le_max' F x hx⟩
          have hcard : F.card ≤ q - p + 1 := by
            calc F.card ≤ (Finset.Icc p q).card := Finset.card_le_card hsub
              _ = q + 1 - p := Nat.card_Icc p q
              _ = q - p + 1 := by omega
          have hgrowth := hΔ_growth p q (by have := (Finset.mem_Ioc.mp hpS).1; omega) hpq
            (Finset.mem_Ioc.mp hqS).2
          have hp_bd := hmem_bd p hpF
          have hq_bd := hmem_bd q hqF
          have hqp_le : ((q - p : ℕ) : ℝ) ≤ 2 / θ := by
            have hlt2 : lam * ((q - p : ℕ) : ℝ) < 2 * θ := by linarith
            rw [← hθ_sq] at hlt2
            have h1 : θ * ((q - p : ℕ) : ℝ) < 2 := by nlinarith
            rw [le_div_iff₀ hθ_pos]
            linarith
          calc ‖∑ n ∈ F, exp2piI (f n)‖
              ≤ ∑ n ∈ F, ‖exp2piI (f n)‖ := norm_sum_le _ _
            _ = (F.card : ℝ) := by simp [norm_exp2piI]
            _ ≤ ((q - p + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
            _ = ((q - p : ℕ) : ℝ) + 1 := by push_cast; ring
            _ ≤ 2 / θ + 1 := by linarith
            _ ≤ 3 / θ := by
                have : 2 / θ + 1 / θ = 3 / θ := by ring
                linarith
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
          simp only [Finset.sum_empty, norm_zero]
          positivity
      -- Bound each `(m, false)` fiber (away-from-integer points) via Kusmin–Landau
      have hfalse_bd : ∀ m : ℤ,
          ‖∑ n ∈ S.filter (fun n ↦ cls n = (m, false)), exp2piI (f n)‖ ≤ 2 / θ := by
        intro m
        set F := S.filter (fun n ↦ cls n = (m, false))
        by_cases hne : F.Nonempty
        · have hmem_iff : ∀ n ∈ S, n ∈ F ↔ (m : ℝ) + θ ≤ Δ n ∧ Δ n ≤ (m : ℝ) + 1 - θ := by
            intro n hnS
            simp only [F, Finset.mem_filter, cls, hnS, true_and]
            constructor
            · intro hcls
              split_ifs at hcls with h1 h2
              · simp at hcls
              · have hm_eq : ⌊Δ n⌋ = m := by simpa using congrArg Prod.fst hcls
                rw [← hm_eq]
                exact ⟨by linarith, h2⟩
              · simp at hcls
            · rintro ⟨h1, h2⟩
              have hfl : ⌊Δ n⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
              rw [hfl, ite_eq_right (by linarith), ite_eq_left h2]
          let p := F.min' hne
          let q := F.max' hne
          have hpF : p ∈ F := Finset.min'_mem F hne
          have hqF : q ∈ F := Finset.max'_mem F hne
          have hpS : p ∈ S := (Finset.mem_filter.mp hpF).1
          have hqS : q ∈ S := (Finset.mem_filter.mp hqF).1
          have hpq : p ≤ q := Finset.min'_le F q hqF
          have hF_eq : F = Finset.Icc p q := by
            ext x
            constructor
            · intro hx
              exact Finset.mem_Icc.mpr ⟨Finset.min'_le F x hx, Finset.le_max' F x hx⟩
            · intro hx
              rw [Finset.mem_Icc] at hx
              have hxS : x ∈ S := by
                rw [Finset.mem_Ioc] at hpS hqS ⊢
                omega
              rw [hmem_iff x hxS]
              have hp_bd := (hmem_iff p hpS).mp hpF
              have hq_bd := (hmem_iff q hqS).mp hqF
              have h1 := hΔ_mono p x (by have := (Finset.mem_Ioc.mp hpS).1; omega) hx.1
                (Finset.mem_Ioc.mp hxS).2
              have h2 := hΔ_mono x q (by have := (Finset.mem_Ioc.mp hxS).1; omega) hx.2
                (Finset.mem_Ioc.mp hqS).2
              exact ⟨by linarith, by linarith⟩
          rw [hF_eq]
          let g : ℕ → ℝ := fun n ↦ f n - (m : ℝ) * (n : ℝ)
          have hcongr : ∑ n ∈ Finset.Icc p q, exp2piI (f n) =
              ∑ n ∈ Finset.Icc p q, exp2piI (g n) := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            simp only [g]
            have : (m : ℝ) * (n : ℝ) = ((m * (n : ℤ) : ℤ) : ℝ) := by push_cast; ring
            rw [this, exp2piI_sub_int]
          rw [hcongr]
          apply kusmin_landau hpq g hθ_pos (le_of_lt hθ_lt)
          · intro n hn
            rw [Finset.mem_Ico] at hn
            have hnS : n ∈ S := by
              rw [Finset.mem_Ioc] at hpS hqS ⊢; omega
            have hnF : n ∈ F := by rw [hF_eq]; exact Finset.mem_Icc.mpr ⟨hn.1, le_of_lt hn.2⟩
            have hbd := (hmem_iff n hnS).mp hnF
            have hg : g (n + 1) - g n = Δ n - (m : ℝ) := by
              simp only [g, Δ]; push_cast; ring
            rw [hg]
            exact ⟨by linarith, by linarith⟩
          · intro x y hx hxy hy
            have hgx : g (x + 1) - g x = Δ x - (m : ℝ) := by simp only [g, Δ]; push_cast; ring
            have hgy : g (y + 1) - g y = Δ y - (m : ℝ) := by simp only [g, Δ]; push_cast; ring
            rw [hgx, hgy]
            have hp_lo := (Finset.mem_Ioc.mp hpS).1
            have hq_hi := (Finset.mem_Ioc.mp hqS).2
            linarith [hΔ_mono x y (by omega) hxy (by omega)]
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
          simp only [Finset.sum_empty, norm_zero]
          positivity
      -- Combine fiber bounds
      have hS_bd : ‖∑ n ∈ S, exp2piI (f n)‖ ≤ ((Finset.Icc m0 m1).card : ℝ) * (5 / θ) := by
        rw [hfiber_sum, Finset.sum_product]
        calc ‖∑ m ∈ Finset.Icc m0 m1,
              ∑ b ∈ ({true, false} : Finset Bool),
                ∑ n ∈ S.filter (fun n ↦ cls n = (m, b)), exp2piI (f n)‖
            ≤ ∑ m ∈ Finset.Icc m0 m1,
                ‖∑ b ∈ ({true, false} : Finset Bool),
                  ∑ n ∈ S.filter (fun n ↦ cls n = (m, b)), exp2piI (f n)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ m ∈ Finset.Icc m0 m1, (5 / θ) := by
              refine Finset.sum_le_sum fun m _ ↦ ?_
              rw [Finset.sum_pair (by decide : true ≠ false)]
              calc ‖(∑ n ∈ S.filter (fun n ↦ cls n = (m, true)), exp2piI (f n)) +
                    ∑ n ∈ S.filter (fun n ↦ cls n = (m, false)), exp2piI (f n)‖
                  ≤ ‖∑ n ∈ S.filter (fun n ↦ cls n = (m, true)), exp2piI (f n)‖ +
                      ‖∑ n ∈ S.filter (fun n ↦ cls n = (m, false)), exp2piI (f n)‖ :=
                    norm_add_le _ _
                _ ≤ 3 / θ + 2 / θ := add_le_add (htrue_bd m) (hfalse_bd m)
                _ = 5 / θ := by ring
          _ = ((Finset.Icc m0 m1).card : ℝ) * (5 / θ) := by simp
      have hm_le : m0 ≤ m1 := by
        have hlo : Δ (M + 1) ≤ Δ (N - 1) := hΔ_mono (M + 1) (N - 1) (le_refl _) (by omega) (le_refl _)
        have := Int.floor_mono hlo
        omega
      have hcard_m : ((Finset.Icc m0 m1).card : ℝ) ≤ R * lam * ((N - M : ℕ) : ℝ) + 3 := by
        have hcardZ : ((Finset.Icc m0 m1).card : ℤ) = m1 + 1 - m0 := by
          rw [Int.card_Icc]
          exact Int.toNat_of_nonneg (by omega)
        have hcardR : ((Finset.Icc m0 m1).card : ℝ) = (m1 : ℝ) + 1 - (m0 : ℝ) := by
          exact_mod_cast hcardZ
        rw [hcardR]
        have h1 : (⌊Δ (N - 1)⌋ : ℝ) ≤ Δ (N - 1) := Int.floor_le _
        have h2 : Δ (M + 1) - 1 < (⌊Δ (M + 1)⌋ : ℝ) := by linarith [Int.lt_floor_add_one (Δ (M + 1))]
        have hsp := hspan hsmall
        have hN_eq : N - 1 + 1 = N := by omega
        have hΔ_N : Δ (N - 1) = f N - f (N - 1) := by simp only [Δ, hN_eq]
        have hΔ_M : Δ (M + 1) = f (M + 2) - f (M + 1) := rfl
        simp only [hm0_def, hm1_def, Int.cast_add, Int.cast_one]
        linarith
      rw [hsplit_N, Finset.sum_insert hN_notmem]
      calc ‖exp2piI (f N) + ∑ n ∈ S, exp2piI (f n)‖
          ≤ ‖exp2piI (f N)‖ + ‖∑ n ∈ S, exp2piI (f n)‖ := norm_add_le _ _
        _ ≤ 1 + ((Finset.Icc m0 m1).card : ℝ) * (5 / θ) := by
            rw [norm_exp2piI]; linarith
        _ ≤ 1 / θ + (R * lam * ((N - M : ℕ) : ℝ) + 3) * (5 / θ) := by
            have h5 : 0 ≤ 5 / θ := by positivity
            nlinarith
        _ = 5 * R * ((N - M : ℕ) : ℝ) * θ + 16 / θ := by
            rw [← hθ_sq]
            field_simp [ne_of_gt hθ_pos]
            ring
        _ ≤ 16 * R * (((N - M : ℕ) : ℝ) * θ + 1 / θ) := by
            have h0 : 0 ≤ ((N - M : ℕ) : ℝ) * θ := by positivity
            have h1 : 0 ≤ 1 / θ := by positivity
            have h16 : 16 / θ = 16 * (1 / θ) := by ring
            nlinarith

private lemma constant_sign_on_Icc {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Set.Icc a b)) {lam : ℝ} (hlam : 0 < lam)
    (habs : ∀ x ∈ Set.Icc a b, lam ≤ |g x|) :
    (∀ x ∈ Set.Icc a b, lam ≤ g x) ∨ (∀ x ∈ Set.Icc a b, lam ≤ -g x) := by
  have ha : a ∈ Set.Icc a b := ⟨le_refl a, hab⟩
  rcases le_total 0 (g a) with hga | hga
  · left
    intro x hx
    have hgx_pos : 0 < g x := by
      by_contra hle
      push Not at hle
      have hga_pos : 0 < g a := by
        have := habs a ha
        rw [abs_of_nonneg hga] at this
        linarith
      have h0_mem : (0 : ℝ) ∈ Set.Icc (g x) (g a) := ⟨hle, le_of_lt hga_pos⟩
      have hsub : Set.Icc a x ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hx.2
      obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc' hx.1 (hcont.mono hsub) h0_mem
      have := habs c (hsub hc)
      rw [hgc, abs_zero] at this
      linarith
    have := habs x hx
    rwa [abs_of_pos hgx_pos] at this
  · right
    intro x hx
    have hgx_neg : g x < 0 := by
      by_contra hge
      push Not at hge
      have hga_neg : g a < 0 := by
        have := habs a ha
        rw [abs_of_nonpos hga] at this
        linarith
      have h0_mem : (0 : ℝ) ∈ Set.Icc (g a) (g x) := ⟨le_of_lt hga_neg, hge⟩
      have hsub : Set.Icc a x ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hx.2
      obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc hx.1 (hcont.mono hsub) h0_mem
      have := habs c (hsub hc)
      rw [hgc, abs_zero] at this
      linarith
    have := habs x hx
    rwa [abs_of_neg hgx_neg] at this

private lemma continuousAt_iteratedDeriv_of_contDiffAt {k : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ k f x) : ContinuousAt (iteratedDeriv k f) x := by
  have h1 := hf.continuousAt_iteratedFDeriv (le_refl (k : WithTop ℕ∞))
  have h2 : iteratedDeriv k f =
      (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ ℝ) ℝ ↦ L (fun _ ↦ 1)) ∘
        iteratedFDeriv ℝ k f := by
    ext y; exact iteratedDeriv_eq_iteratedFDeriv
  rw [h2]
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ) ℝ (fun _ ↦ 1)).continuous.continuousAt.comp h1

private lemma hasDerivAt_iteratedDeriv_of_contDiffAt (k : ℕ) {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ (k + 1 : ℕ) f x) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  have hdiffF : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) x :=
    hf.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
  have hcomp : DifferentiableAt ℝ (iteratedDeriv k f) x := by
    have h2 : iteratedDeriv k f =
        (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ ℝ) ℝ ↦ L (fun _ ↦ 1)) ∘
          iteratedFDeriv ℝ k f := by
      ext y; exact iteratedDeriv_eq_iteratedFDeriv
    rw [h2]
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ) ℝ (fun _ ↦ 1)).differentiableAt.comp
      x hdiffF
  rw [iteratedDeriv_succ]
  exact hcomp.hasDerivAt

private lemma vdc_2nd_deriv_pos {M N : ℕ} (hMN : M ≤ N) (f : ℝ → ℝ) {lam R : ℝ}
    (hlam : 0 < lam) (hR : 1 ≤ R)
    (hdiff : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), ContDiffAt ℝ 2 f x)
    (hbd : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ),
      lam ≤ iteratedDeriv 2 f x ∧ iteratedDeriv 2 f x ≤ R * lam) :
    ‖∑ n ∈ Finset.Ioc M N, exp2piI (f (n : ℝ))‖ ≤
      16 * R * (((N - M : ℕ) : ℝ) * Real.sqrt lam + 1 / Real.sqrt lam) := by
  have hderiv1 : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), HasDerivAt f (deriv f x) x := by
    intro x hx
    exact ((hdiff x hx).differentiableAt (by norm_num)).hasDerivAt
  have hderiv2 : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ),
      HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
    intro x hx
    simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv_of_contDiffAt 1 (hdiff x hx)
  have hstep_exact : ∀ x : ℝ, (M : ℝ) ≤ x → x + 2 ≤ (N : ℝ) →
      lam ≤ (f (x + 2) - f (x + 1)) - (f (x + 1) - f x) ∧
        (f (x + 2) - f (x + 1)) - (f (x + 1) - f x) ≤ R * lam := by
    intro x hx1 hx2
    let h : ℝ → ℝ := fun u ↦ f (u + 1) - f u
    have hh_deriv : ∀ u ∈ Set.Icc x (x + 1), HasDerivAt h (deriv f (u + 1) - deriv f u) u := by
      intro u hu
      have hu1 : u ∈ Set.Icc (M : ℝ) (N : ℝ) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hu2 : u + 1 ∈ Set.Icc (M : ℝ) (N : ℝ) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hd1 : HasDerivAt (fun v ↦ f (v + 1)) (deriv f (u + 1)) u := by
        have hcomp := (hderiv1 (u + 1) hu2).comp u ((hasDerivAt_id u).add_const (1 : ℝ))
        simpa [Function.comp_def, mul_one] using hcomp
      exact hd1.sub (hderiv1 u hu1)
    have hh_cont : ContinuousOn h (Set.Icc x (x + 1)) :=
      fun u hu ↦ (hh_deriv u hu).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope h (fun u ↦ deriv f (u + 1) - deriv f u)
      (by linarith : x < x + 1) hh_cont (fun u hu ↦ hh_deriv u ⟨le_of_lt hu.1, le_of_lt hu.2⟩)
    have hξ_sub : Set.Icc ξ (ξ + 1) ⊆ Set.Icc (M : ℝ) (N : ℝ) := by
      intro u hu; exact ⟨by linarith [hξ.1, hu.1], by linarith [hξ.2, hu.2]⟩
    have hdf_cont : ContinuousOn (deriv f) (Set.Icc ξ (ξ + 1)) :=
      fun u hu ↦ (hderiv2 u (hξ_sub hu)).continuousAt.continuousWithinAt
    obtain ⟨η, hη, hη_eq⟩ := exists_hasDerivAt_eq_slope (deriv f) (iteratedDeriv 2 f)
      (by linarith : ξ < ξ + 1) hdf_cont
      (fun u hu ↦ hderiv2 u (hξ_sub ⟨le_of_lt hu.1, le_of_lt hu.2⟩))
    have hval : (f (x + 2) - f (x + 1)) - (f (x + 1) - f x) = iteratedDeriv 2 f η := by
      have h1 : (h (x + 1) - h x) / ((x + 1) - x) = (f (x + 2) - f (x + 1)) - (f (x + 1) - f x) := by
        simp only [h]; ring
      have h2 : (deriv f (ξ + 1) - deriv f ξ) / ((ξ + 1) - ξ) = deriv f (ξ + 1) - deriv f ξ := by
        ring
      linarith
    rw [hval]
    exact hbd η (hξ_sub ⟨le_of_lt hη.1, le_of_lt hη.2⟩)
  apply vdc_2nd_diff hMN (fun n ↦ f (n : ℝ)) hlam hR
  · intro n hn1 hn2
    have h := hstep_exact (n : ℝ) (by exact_mod_cast (by omega : M ≤ n))
      (by exact_mod_cast (by omega : n + 2 ≤ N))
    have hc1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hc2 : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
    rw [hc1, hc2]
    exact h.1
  · intro hsmall
    have htele : (f (N : ℝ) - f ((N - 1 : ℕ) : ℝ)) - (f ((M + 2 : ℕ) : ℝ) - f ((M + 1 : ℕ) : ℝ)) =
        ∑ n ∈ Finset.Ico (M + 1) (N - 1),
          ((f ((n + 2 : ℕ) : ℝ) - f ((n + 1 : ℕ) : ℝ)) - (f ((n + 1 : ℕ) : ℝ) - f (n : ℝ))) := by
      have h := sum_Ico_sub_eq (M + 1) (N - 1) (by omega)
        (fun n ↦ f ((n + 1 : ℕ) : ℝ) - f (n : ℝ))
      have hN1 : N - 1 + 1 = N := by omega
      rw [hN1] at h
      exact h.symm
    rw [htele]
    calc ∑ n ∈ Finset.Ico (M + 1) (N - 1),
          ((f ((n + 2 : ℕ) : ℝ) - f ((n + 1 : ℕ) : ℝ)) - (f ((n + 1 : ℕ) : ℝ) - f (n : ℝ)))
        ≤ ∑ _n ∈ Finset.Ico (M + 1) (N - 1), (R * lam) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          rw [Finset.mem_Ico] at hn
          have h := hstep_exact (n : ℝ) (by exact_mod_cast (by omega : M ≤ n))
            (by exact_mod_cast (by omega : n + 2 ≤ N))
          have hc1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
          have hc2 : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
          rw [hc1, hc2]
          exact h.2
      _ = ((N - 1 - (M + 1) : ℕ) : ℝ) * (R * lam) := by simp
      _ ≤ ((N - M : ℕ) : ℝ) * (R * lam) := by
          have hsub : ((N - 1 - (M + 1) : ℕ) : ℝ) ≤ ((N - M : ℕ) : ℝ) := by
            exact_mod_cast (by omega : N - 1 - (M + 1) ≤ N - M)
          exact mul_le_mul_of_nonneg_right hsub (by positivity)
      _ = R * lam * ((N - M : ℕ) : ℝ) := by ring

theorem vdc_2nd_deriv {M N : ℕ} (hMN : M ≤ N) (f : ℝ → ℝ) {lam R : ℝ}
    (hlam : 0 < lam) (hR : 1 ≤ R)
    (hdiff : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), ContDiffAt ℝ 2 f x)
    (hbd : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ),
      lam ≤ |iteratedDeriv 2 f x| ∧ |iteratedDeriv 2 f x| ≤ R * lam) :
    ‖∑ n ∈ Finset.Ioc M N, exp2piI (f (n : ℝ))‖ ≤
      16 * R * (((N - M : ℕ) : ℝ) * Real.sqrt lam + 1 / Real.sqrt lam) := by
  have hcont : ContinuousOn (iteratedDeriv 2 f) (Set.Icc (M : ℝ) (N : ℝ)) :=
    fun x hx ↦ (continuousAt_iteratedDeriv_of_contDiffAt (hdiff x hx)).continuousWithinAt
  rcases constant_sign_on_Icc (Nat.cast_le.mpr hMN) hcont hlam (fun x hx ↦ (hbd x hx).1) with
    hpos | hneg
  · refine vdc_2nd_deriv_pos hMN f hlam hR hdiff fun x hx ↦ ⟨hpos x hx, ?_⟩
    have := (hbd x hx).2
    rwa [abs_of_pos (lt_of_lt_of_le hlam (hpos x hx))] at this
  · have hconj : ‖∑ n ∈ Finset.Ioc M N, exp2piI (f (n : ℝ))‖ =
        ‖∑ n ∈ Finset.Ioc M N, exp2piI ((-f) (n : ℝ))‖ := by
      have h1 : ∑ n ∈ Finset.Ioc M N, exp2piI ((-f) (n : ℝ)) =
          starRingEnd ℂ (∑ n ∈ Finset.Ioc M N, exp2piI (f (n : ℝ))) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        exact exp2piI_neg (f (n : ℝ))
      rw [h1, Complex.norm_conj]
    rw [hconj]
    refine vdc_2nd_deriv_pos hMN (-f) hlam hR (fun x hx ↦ (hdiff x hx).neg) fun x hx ↦ ?_
    rw [iteratedDeriv_neg]
    refine ⟨hneg x hx, ?_⟩
    have := (hbd x hx).2
    rwa [← abs_neg, abs_of_pos (lt_of_lt_of_le hlam (hneg x hx))] at this

/-
## Section 5: Combined 2nd-order Euler–Maclaurin + van der Corput (`trap_dirichlet_bound`)
-/

private lemma trapezoid_unit_err (k : ℕ) {g g' g'' : ℝ → ℂ} {M : ℝ} (_hM : 0 ≤ M)
    (hg : ∀ u ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ), HasDerivAt g (g' u) u)
    (hg' : ∀ u ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ), HasDerivAt g' (g'' u) u)
    (hg''_cont : ContinuousOn g'' (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)))
    (hg''_bd : ∀ u ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ), ‖g'' u‖ ≤ M) :
    ‖(g (k : ℝ) + g ((k + 1 : ℕ) : ℝ)) / 2 -
        ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), g u‖ ≤ M / 2 := by
  have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
  have hlen : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
  let p : ℝ → ℂ := fun u ↦ (((u - (k : ℝ)) * (u - ((k + 1 : ℕ) : ℝ)) / 2 : ℝ) : ℂ)
  let p' : ℝ → ℂ := fun u ↦ ((u - ((k : ℝ) + 1 / 2) : ℝ) : ℂ)
  let H : ℝ → ℂ := fun u ↦ p u * g' u - p' u * g u
  have hp_deriv : ∀ u : ℝ, HasDerivAt p (p' u) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ ↦ x - (k : ℝ)) 1 u := (hasDerivAt_id u).sub_const _
    have h2 : HasDerivAt (fun x : ℝ ↦ x - ((k + 1 : ℕ) : ℝ)) 1 u := (hasDerivAt_id u).sub_const _
    have h3 := (h1.mul h2).div_const (2 : ℝ)
    refine h3.ofReal_comp.congr_deriv ?_
    simp only [p']
    push_cast
    ring
  have hp'_deriv : ∀ u : ℝ, HasDerivAt p' 1 u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ ↦ x - ((k : ℝ) + 1 / 2)) 1 u := (hasDerivAt_id u).sub_const _
    simpa [p'] using h1.ofReal_comp
  have hH_deriv : ∀ u ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ),
      HasDerivAt H (p u * g'' u - g u) u := by
    intro u hu
    rw [Set.uIcc_of_le hle] at hu
    have hd1 := (hp_deriv u).mul (hg' u hu)
    have hd2 := (hp'_deriv u).mul (hg u hu)
    refine (hd1.sub hd2).congr_deriv ?_
    ring
  have hg_cont : ContinuousOn g (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) :=
    fun u hu ↦ (hg u hu).continuousAt.continuousWithinAt
  have hp_cont : ContinuousOn p (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) :=
    fun u _ ↦ (hp_deriv u).continuousAt.continuousWithinAt
  have hint_g : IntervalIntegrable g MeasureTheory.volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
    hg_cont.intervalIntegrable_of_Icc hle
  have hint_pg'' : IntervalIntegrable (fun u ↦ p u * g'' u) MeasureTheory.volume
      (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
    (hp_cont.mul hg''_cont).intervalIntegrable_of_Icc hle
  have hftc : ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), (p u * g'' u - g u) =
      H ((k + 1 : ℕ) : ℝ) - H (k : ℝ) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv (hint_pg''.sub hint_g)
  have hH_val : H ((k + 1 : ℕ) : ℝ) - H (k : ℝ) = -(g (k : ℝ) + g ((k + 1 : ℕ) : ℝ)) / 2 := by
    simp only [H, p, p']
    push_cast
    ring
  rw [intervalIntegral.integral_sub hint_pg'' hint_g, hH_val] at hftc
  have hdiff : (g (k : ℝ) + g ((k + 1 : ℕ) : ℝ)) / 2 - ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), g u =
      -(∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), p u * g'' u) := by
    linear_combination hftc
  rw [hdiff, norm_neg]
  have hnorm_bd : ∀ u ∈ Set.uIoc (k : ℝ) ((k + 1 : ℕ) : ℝ), ‖p u * g'' u‖ ≤ M / 2 := by
    intro u hu
    rw [Set.uIoc_of_le hle] at hu
    have huIcc : u ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) := ⟨le_of_lt hu.1, hu.2⟩
    have hp_le : ‖p u‖ ≤ 1 / 2 := by
      simp only [p, Complex.norm_real, Real.norm_eq_abs]
      have h1 : 0 ≤ u - (k : ℝ) := by linarith [huIcc.1]
      have h2 : u - (k : ℝ) ≤ 1 := by linarith [huIcc.2, hlen]
      have h3 : 0 ≤ ((k + 1 : ℕ) : ℝ) - u := by linarith [huIcc.2]
      have h4 : ((k + 1 : ℕ) : ℝ) - u ≤ 1 := by linarith [huIcc.1, hlen]
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul,
        abs_of_nonneg h1]
      have habs : |u - ((k + 1 : ℕ) : ℝ)| = ((k + 1 : ℕ) : ℝ) - u := by
        rw [abs_of_nonpos (by linarith)]; ring
      rw [habs]
      nlinarith
    calc ‖p u * g'' u‖ = ‖p u‖ * ‖g'' u‖ := norm_mul _ _
      _ ≤ (1 / 2) * M := mul_le_mul hp_le (hg''_bd u huIcc) (norm_nonneg _) (by norm_num)
      _ = M / 2 := by ring
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const hnorm_bd
  rwa [hlen, abs_of_pos zero_lt_one, mul_one] at hbound

private lemma sum_Ico_trapezoid (p q : ℕ) (hpq : p < q) (g : ℕ → ℂ) :
    ∑ k ∈ Finset.Ico p q, (g k + g (k + 1)) / 2 =
      (g p + g q) / 2 + ∑ k ∈ Finset.Ioo p q, g k := by
  induction q, hpq using Nat.le_induction with
  | base =>
    have h1 : Finset.Ico p (p + 1) = {p} := by ext x; simp
    have h2 : Finset.Ioo p (p + 1) = ∅ := by ext x; simp
    simp [h1, h2]
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top (by omega), ih]
    have hsplit : Finset.Ioo p (m + 1) = insert m (Finset.Ioo p m) := by
      ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    have hnotmem : m ∉ Finset.Ioo p m := by simp
    rw [hsplit, Finset.sum_insert hnotmem]
    ring

private lemma trapezoid_interval_err {p q : ℕ} (hpq : p < q) {g g' g'' : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ u ∈ Set.Icc (p : ℝ) (q : ℝ), HasDerivAt g (g' u) u)
    (hg' : ∀ u ∈ Set.Icc (p : ℝ) (q : ℝ), HasDerivAt g' (g'' u) u)
    (hg''_cont : ContinuousOn g'' (Set.Icc (p : ℝ) (q : ℝ)))
    (hg''_bd : ∀ u ∈ Set.Icc (p : ℝ) (q : ℝ), ‖g'' u‖ ≤ M) :
    ‖((g (p : ℝ) + g (q : ℝ)) / 2 + ∑ k ∈ Finset.Ioo p q, g (k : ℝ)) -
        ∫ u in (p : ℝ)..(q : ℝ), g u‖ ≤ ((q - p : ℕ) : ℝ) * (M / 2) := by
  have hg_cont : ContinuousOn g (Set.Icc (p : ℝ) (q : ℝ)) :=
    fun u hu ↦ (hg u hu).continuousAt.continuousWithinAt
  have hint_sum : ∑ k ∈ Finset.Ico p q, ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), g u =
      ∫ u in (p : ℝ)..(q : ℝ), g u := by
    have hle : p ≤ q := le_of_lt hpq
    clear hpq
    induction q, hle using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hsub1 : Set.Icc (p : ℝ) (m : ℝ) ⊆ Set.Icc (p : ℝ) ((m + 1 : ℕ) : ℝ) :=
        Set.Icc_subset_Icc_right (by exact_mod_cast Nat.le_succ m)
      have hsub2 : Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ) ⊆ Set.Icc (p : ℝ) ((m + 1 : ℕ) : ℝ) :=
        Set.Icc_subset_Icc_left (by exact_mod_cast hm)
      rw [Finset.sum_Ico_succ_top hm, ih (fun u hu ↦ hg u (hsub1 hu))
        (fun u hu ↦ hg' u (hsub1 hu)) (hg''_cont.mono hsub1) (fun u hu ↦ hg''_bd u (hsub1 hu))
        (hg_cont.mono hsub1)]
      exact intervalIntegral.integral_add_adjacent_intervals
        ((hg_cont.mono hsub1).intervalIntegrable_of_Icc (by exact_mod_cast hm))
        ((hg_cont.mono hsub2).intervalIntegrable_of_Icc (by exact_mod_cast Nat.le_succ m))
  rw [← sum_Ico_trapezoid p q hpq (fun k ↦ g (k : ℝ)), ← hint_sum, ← Finset.sum_sub_distrib]
  calc ‖∑ k ∈ Finset.Ico p q,
        ((g (k : ℝ) + g ((k + 1 : ℕ) : ℝ)) / 2 - ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), g u)‖
      ≤ ∑ k ∈ Finset.Ico p q,
          ‖(g (k : ℝ) + g ((k + 1 : ℕ) : ℝ)) / 2 - ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), g u‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.Ico p q, (M / 2) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_Ico] at hk
        have hsub : Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) ⊆ Set.Icc (p : ℝ) (q : ℝ) :=
          Set.Icc_subset_Icc (by exact_mod_cast hk.1) (by exact_mod_cast hk.2)
        exact trapezoid_unit_err k hM (fun u hu ↦ hg u (hsub hu)) (fun u hu ↦ hg' u (hsub hu))
          (hg''_cont.mono hsub) (fun u hu ↦ hg''_bd u (hsub hu))
    _ = ((q - p : ℕ) : ℝ) * (M / 2) := by simp

private lemma hasDerivAt_nitR_G1 (t : ℝ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ (x : ℂ) * nitR t x / (1 - (t : ℂ) * Complex.I)) (nitR t u) u := by
  have hden : (1 : ℂ) - (t : ℂ) * Complex.I ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  have hx : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
  have hprod := (hx.mul (hasDerivAt_nitR t hu)).div_const (1 - (t : ℂ) * Complex.I)
  refine hprod.congr_deriv ?_
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  field_simp [hden, huC]
  ring

private lemma hasDerivAt_nitR_G2 (t : ℝ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt
      (fun x : ℝ ↦ (x : ℂ) ^ 2 * nitR t x / ((1 - (t : ℂ) * Complex.I) * (2 - (t : ℂ) * Complex.I)))
      ((u : ℂ) * nitR t u / (1 - (t : ℂ) * Complex.I)) u := by
  have hden1 : (1 : ℂ) - (t : ℂ) * Complex.I ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre
  have hden2 : (2 : ℂ) - (t : ℂ) * Complex.I ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre
  have hx2 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ 2) (2 * (u : ℂ)) u := by
    have h := ((hasDerivAt_id u).ofReal_comp).pow 2
    refine h.congr_deriv ?_
    simp
  have hprod := (hx2.mul (hasDerivAt_nitR t hu)).div_const
    ((1 - (t : ℂ) * Complex.I) * (2 - (t : ℂ) * Complex.I))
  refine hprod.congr_deriv ?_
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  field_simp [hden1, hden2, huC]
  ring

private lemma affine_nitR_integral (α β t : ℝ) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    let G1 : ℝ → ℂ := fun u ↦ (u : ℂ) * nitR t u / (1 - (t : ℂ) * Complex.I)
    let G2 : ℝ → ℂ := fun u ↦
      (u : ℂ) ^ 2 * nitR t u / ((1 - (t : ℂ) * Complex.I) * (2 - (t : ℂ) * Complex.I))
    ∫ u in p..q, ((α * u + β : ℝ) : ℂ) * nitR t u =
      (((α * q + β : ℝ) : ℂ) * G1 q - (α : ℂ) * G2 q) -
        (((α * p + β : ℝ) : ℂ) * G1 p - (α : ℂ) * G2 p) := by
  intro G1 G2
  have hderiv : ∀ u ∈ Set.uIcc p q,
      HasDerivAt (fun x : ℝ ↦ ((α * x + β : ℝ) : ℂ) * G1 x - (α : ℂ) * G2 x)
        (((α * u + β : ℝ) : ℂ) * nitR t u) u := by
    intro u hu
    rw [Set.uIcc_of_le hpq] at hu
    have hu0 : u ≠ 0 := ne_of_gt (lt_of_lt_of_le hp hu.1)
    have hlin : HasDerivAt (fun x : ℝ ↦ ((α * x + β : ℝ) : ℂ)) (α : ℂ) u := by
      have h1 : HasDerivAt (fun x : ℝ ↦ α * x + β) α u := by
        simpa using ((hasDerivAt_id u).const_mul α).add_const β
      exact h1.ofReal_comp
    have h1 := hlin.mul (hasDerivAt_nitR_G1 t hu0)
    have h2 := (hasDerivAt_nitR_G2 t hu0).const_mul (α : ℂ)
    refine (h1.sub h2).congr_deriv ?_
    ring
  have hcont : ContinuousOn (fun u : ℝ ↦ ((α * u + β : ℝ) : ℂ) * nitR t u) (Set.Icc p q) := by
    refine ContinuousOn.mul ?_ ?_
    · exact Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
    · refine Complex.continuous_exp.comp_continuousOn ?_
      refine continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn ?_)
      refine Real.continuousOn_log.mono fun x hx ↦ ne_of_gt (lt_of_lt_of_le hp hx.1)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hpq)

private lemma affine_nitR_derivs (α β t : ℝ) {u : ℝ} (hu : u ≠ 0) :
    let g : ℝ → ℂ := fun x ↦ ((α * x + β : ℝ) : ℂ) * nitR t x
    let g' : ℝ → ℂ := fun x ↦
      ((α : ℂ) + ((α * x + β : ℝ) : ℂ) * (-(t : ℂ) * Complex.I / (x : ℂ))) * nitR t x
    let g'' : ℝ → ℂ := fun x ↦
      (2 * (α : ℂ) * (-(t : ℂ) * Complex.I / (x : ℂ)) +
        ((α * x + β : ℝ) : ℂ) * (((t : ℂ) * Complex.I - (t : ℂ) ^ 2) / (x : ℂ) ^ 2)) * nitR t x
    HasDerivAt g (g' u) u ∧ HasDerivAt g' (g'' u) u := by
  intro g g' g''
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  have hlin : HasDerivAt (fun x : ℝ ↦ ((α * x + β : ℝ) : ℂ)) (α : ℂ) u := by
    have h1 : HasDerivAt (fun x : ℝ ↦ α * x + β) α u := by
      simpa using ((hasDerivAt_id u).const_mul α).add_const β
    exact h1.ofReal_comp
  have hg : HasDerivAt g (g' u) u := by
    refine (hlin.mul (hasDerivAt_nitR t hu)).congr_deriv ?_
    simp only [g']
    ring
  have hg' : HasDerivAt g' (g'' u) u := by
    have hinv : HasDerivAt (fun x : ℝ ↦ -(t : ℂ) * Complex.I / (x : ℂ))
        ((t : ℂ) * Complex.I / (u : ℂ) ^ 2) u := by
      have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)⁻¹) (-(1 / (u : ℂ) ^ 2)) u := by
        have h := ((hasDerivAt_id u).ofReal_comp).inv huC
        refine h.congr_deriv ?_
        simp [neg_div]
      have h2 := h1.const_mul (-(t : ℂ) * Complex.I)
      have hfn : (fun x : ℝ ↦ -(t : ℂ) * Complex.I / (x : ℂ)) =
          (fun x : ℝ ↦ -(t : ℂ) * Complex.I * (x : ℂ)⁻¹) := by
        ext x; rw [div_eq_mul_inv]
      rw [hfn]
      refine h2.congr_deriv ?_
      ring
    have hcoef : HasDerivAt
        (fun x : ℝ ↦ (α : ℂ) + ((α * x + β : ℝ) : ℂ) * (-(t : ℂ) * Complex.I / (x : ℂ)))
        ((α : ℂ) * (-(t : ℂ) * Complex.I / (u : ℂ)) +
          ((α * u + β : ℝ) : ℂ) * ((t : ℂ) * Complex.I / (u : ℂ) ^ 2)) u := by
      simpa using (hlin.mul hinv).const_add (α : ℂ)
    refine (hcoef.mul (hasDerivAt_nitR t hu)).congr_deriv ?_
    simp only [g'']
    field_simp [huC]
    linear_combination (((α * u + β : ℝ) : ℂ) * (t : ℂ) ^ 2 * nitR t u) * Complex.I_sq
  exact ⟨hg, hg'⟩

private lemma trap_sum_decomp (N : ℕ) (hN : 4 ≤ N) (t : ℝ) :
    let a := N / 2
    let b := N
    let c := 2 * N
    let d := 2 * N + N / 2
    let g1 : ℝ → ℂ := fun u ↦ (((1 / ((b - a : ℕ) : ℝ)) * u +
      (-(a : ℝ) / ((b - a : ℕ) : ℝ)) : ℝ) : ℂ) * nitR t u
    let g2 : ℝ → ℂ := fun u ↦ (((0 : ℝ) * u + 1 : ℝ) : ℂ) * nitR t u
    let g3 : ℝ → ℂ := fun u ↦ (((-(1 / ((d - c : ℕ) : ℝ))) * u +
      ((d : ℝ) / ((d - c : ℕ) : ℝ)) : ℝ) : ℂ) * nitR t u
    ∑ n ∈ Finset.Icc 1 (3 * N), (trapWeight N (n : ℝ) : ℂ) * nit t n =
      ((g1 (a : ℝ) + g1 (b : ℝ)) / 2 + ∑ k ∈ Finset.Ioo a b, g1 (k : ℝ)) +
      ((g2 (b : ℝ) + g2 (c : ℝ)) / 2 + ∑ k ∈ Finset.Ioo b c, g2 (k : ℝ)) +
      ((g3 (c : ℝ) + g3 (d : ℝ)) / 2 + ∑ k ∈ Finset.Ioo c d, g3 (k : ℝ)) := by
  intro a b c d g1 g2 g3
  have hab : a < b := by omega
  have hbc : b < c := by omega
  have hcd : c < d := by omega
  have hd3 : d ≤ 3 * N := by omega
  have hba_pos : (0 : ℝ) < ((b - a : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b - a)
  have hdc_pos : (0 : ℝ) < ((d - c : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - c)
  have hba_cast : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub (le_of_lt hab)
  have hdc_cast : ((d - c : ℕ) : ℝ) = (d : ℝ) - (c : ℝ) := Nat.cast_sub (le_of_lt hcd)
  have hg1a : g1 (a : ℝ) = 0 := by
    simp only [g1]
    have h0 : 1 / ((b - a : ℕ) : ℝ) * (a : ℝ) + -(a : ℝ) / ((b - a : ℕ) : ℝ) = 0 := by ring
    rw [h0]; simp
  have hg1b : g1 (b : ℝ) = nit t b := by
    simp only [g1, nitR_nat]
    have h1 : 1 / ((b - a : ℕ) : ℝ) * (b : ℝ) + -(a : ℝ) / ((b - a : ℕ) : ℝ) = 1 := by
      field_simp [ne_of_gt hba_pos]; linarith [hba_cast]
    rw [h1]; simp
  have hg2b : g2 (b : ℝ) = nit t b := by simp [g2, nitR_nat]
  have hg2c : g2 (c : ℝ) = nit t c := by simp [g2, nitR_nat]
  have hg3c : g3 (c : ℝ) = nit t c := by
    simp only [g3, nitR_nat]
    have h1 : -(1 / ((d - c : ℕ) : ℝ)) * (c : ℝ) + (d : ℝ) / ((d - c : ℕ) : ℝ) = 1 := by
      field_simp [ne_of_gt hdc_pos]; linarith [hdc_cast]
    rw [h1]; simp
  have hg3d : g3 (d : ℝ) = 0 := by
    simp only [g3]
    have h0 : -(1 / ((d - c : ℕ) : ℝ)) * (d : ℝ) + (d : ℝ) / ((d - c : ℕ) : ℝ) = 0 := by ring
    rw [h0]; simp
  -- Reduce `Icc 1 (3*N)` to `Ioo a d`
  have hreduce : ∑ n ∈ Finset.Icc 1 (3 * N), (trapWeight N (n : ℝ) : ℂ) * nit t n =
      ∑ n ∈ Finset.Ioo a d, (trapWeight N (n : ℝ) : ℂ) * nit t n := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro n hn; rw [Finset.mem_Ioo] at hn; rw [Finset.mem_Icc]; omega
    · intro n hn hnnot
      rw [Finset.mem_Icc] at hn; rw [Finset.mem_Ioo] at hnnot
      have h0 : trapWeight N (n : ℝ) = 0 := by
        by_cases hle : n ≤ a
        · exact trapWeight_eq_zero_of_le (by exact_mod_cast hle)
        · have hge : d ≤ n := by omega
          exact trapWeight_eq_zero_of_ge_right (by omega) (by exact_mod_cast hge)
      simp [h0]
  rw [hreduce, hg1a, hg1b, hg2b, hg2c, hg3c, hg3d]
  -- Partition `Ioo a d` into `Ioo a b ∪ {b} ∪ Ioo b c ∪ {c} ∪ Ioo c d`
  have hpart : ∑ n ∈ Finset.Ioo a d, (trapWeight N (n : ℝ) : ℂ) * nit t n =
      (∑ k ∈ Finset.Ioo a b, (trapWeight N (k : ℝ) : ℂ) * nit t k) +
      (trapWeight N (b : ℝ) : ℂ) * nit t b +
      (∑ k ∈ Finset.Ioo b c, (trapWeight N (k : ℝ) : ℂ) * nit t k) +
      (trapWeight N (c : ℝ) : ℂ) * nit t c +
      (∑ k ∈ Finset.Ioo c d, (trapWeight N (k : ℝ) : ℂ) * nit t k) := by
    have h1 : Finset.Ioo a d = Finset.Ioo a b ∪ ({b} ∪ (Finset.Ioo b c ∪ ({c} ∪ Finset.Ioo c d))) := by
      ext x; simp only [Finset.mem_Ioo, Finset.mem_union, Finset.mem_singleton]; omega
    rw [h1]
    rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx; simp only [Finset.mem_Ioo, Finset.mem_union, Finset.mem_singleton] at hx ⊢; omega)]
    rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx; simp only [Finset.mem_Ioo, Finset.mem_union, Finset.mem_singleton] at hx ⊢; omega)]
    rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx; simp only [Finset.mem_Ioo, Finset.mem_union, Finset.mem_singleton] at hx ⊢; omega)]
    rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx; simp only [Finset.mem_Ioo, Finset.mem_singleton] at hx ⊢; omega)]
    simp only [Finset.sum_singleton]
    ring
  rw [hpart]
  have hwb : trapWeight N (b : ℝ) = 1 :=
    trapWeight_eq_one_of_mem_Icc (by omega) (le_refl _) (by linarith [show (0 : ℝ) ≤ (N : ℝ) by positivity])
  have hwc : trapWeight N (c : ℝ) = 1 :=
    trapWeight_eq_one_of_mem_Icc (by omega) (by push_cast [c]; linarith) (by push_cast [c]; linarith)
  have hsum1 : ∑ k ∈ Finset.Ioo a b, (trapWeight N (k : ℝ) : ℂ) * nit t k =
      ∑ k ∈ Finset.Ioo a b, g1 (k : ℝ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ioo] at hk
    have ha_lt : ((N / 2 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast hk.1
    have hb_lt : (k : ℝ) < (N : ℝ) := by exact_mod_cast hk.2
    have hw : trapWeight N (k : ℝ) =
        1 / ((b - a : ℕ) : ℝ) * (k : ℝ) + -(a : ℝ) / ((b - a : ℕ) : ℝ) := by
      unfold trapWeight
      rw [ite_eq_right (by linarith), ite_eq_left hb_lt]
      simp only [a, b]
      ring
    simp only [g1, nitR_nat, hw]
  have hsum2 : ∑ k ∈ Finset.Ioo b c, (trapWeight N (k : ℝ) : ℂ) * nit t k =
      ∑ k ∈ Finset.Ioo b c, g2 (k : ℝ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ioo] at hk
    have hw : trapWeight N (k : ℝ) = 1 :=
      trapWeight_eq_one_of_mem_Icc (by omega) (by exact_mod_cast (le_of_lt hk.1))
        (by exact_mod_cast (le_of_lt hk.2))
    simp [g2, nitR_nat, hw]
  have hsum3 : ∑ k ∈ Finset.Ioo c d, (trapWeight N (k : ℝ) : ℂ) * nit t k =
      ∑ k ∈ Finset.Ioo c d, g3 (k : ℝ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ioo] at hk
    have hc_lt : 2 * (N : ℝ) < (k : ℝ) := by exact_mod_cast hk.1
    have hd_lt : (k : ℝ) < ((2 * N + N / 2 : ℕ) : ℝ) := by exact_mod_cast hk.2
    have h1 : ((N / 2 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : N / 2 < k)
    have h2 : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : N ≤ k)
    have hw : trapWeight N (k : ℝ) =
        -(1 / ((d - c : ℕ) : ℝ)) * (k : ℝ) + (d : ℝ) / ((d - c : ℕ) : ℝ) := by
      unfold trapWeight
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left (le_of_lt hd_lt)]
      have hdc_eq : d - c = N / 2 := by omega
      simp only [d, hdc_eq]
      ring
    simp only [g3, nitR_nat, hw]
  rw [hwb, hwc, hsum1, hsum2, hsum3]
  simp only [Complex.ofReal_one, one_mul]
  ring

private lemma affine_nitR_trapezoid_err {N : ℕ} (hN_pos : (0 : ℝ) < (N : ℝ)) (t : ℝ)
    {p q : ℕ} {α β : ℝ} (hp_ge : (N : ℝ) / 3 ≤ (p : ℝ)) (hpq : p < q)
    (hα_le : |α| ≤ 3 / (N : ℝ))
    (hlin_le : ∀ u ∈ Set.Icc (p : ℝ) (q : ℝ), |α * u + β| ≤ 1) :
    ‖(((((α * (p : ℝ) + β : ℝ) : ℂ) * nitR t (p : ℝ) +
        ((α * (q : ℝ) + β : ℝ) : ℂ) * nitR t (q : ℝ)) / 2 +
        ∑ k ∈ Finset.Ioo p q, ((α * (k : ℝ) + β : ℝ) : ℂ) * nitR t (k : ℝ)) -
        ∫ u in (p : ℝ)..(q : ℝ), ((α * u + β : ℝ) : ℂ) * nitR t u)‖ ≤
      ((q - p : ℕ) : ℝ) * (((27 * |t| + 9 * t ^ 2) / (N : ℝ) ^ 2) / 2) := by
  let g'' : ℝ → ℂ := fun x ↦
    (2 * (α : ℂ) * (-(t : ℂ) * Complex.I / (x : ℂ)) +
      ((α * x + β : ℝ) : ℂ) * (((t : ℂ) * Complex.I - (t : ℂ) ^ 2) / (x : ℂ) ^ 2)) * nitR t x
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hcont_g'' : ContinuousOn g'' (Set.Icc (p : ℝ) (q : ℝ)) := by
    have hnit_cont : ContinuousOn (nitR t) (Set.Icc (p : ℝ) (q : ℝ)) := by
      refine Complex.continuous_exp.comp_continuousOn ?_
      refine continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn ?_)
      exact Real.continuousOn_log.mono fun x hx ↦ ne_of_gt (lt_of_lt_of_le hp_pos hx.1)
    have hxC : ContinuousOn (fun x : ℝ ↦ (x : ℂ)) (Set.Icc (p : ℝ) (q : ℝ)) :=
      Complex.continuous_ofReal.comp_continuousOn continuousOn_id
    have hx_ne : ∀ x ∈ Set.Icc (p : ℝ) (q : ℝ), (x : ℂ) ≠ 0 := fun x hx ↦
      Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le hp_pos hx.1))
    refine ContinuousOn.mul ?_ hnit_cont
    refine ContinuousOn.add ?_ ?_
    · exact continuousOn_const.mul (continuousOn_const.div hxC hx_ne)
    · refine ContinuousOn.mul ?_ ?_
      · exact Complex.continuous_ofReal.comp_continuousOn
          ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
      · exact continuousOn_const.div (hxC.pow 2) (fun x hx ↦ pow_ne_zero 2 (hx_ne x hx))
  refine trapezoid_interval_err (g := fun x : ℝ ↦ ((α * x + β : ℝ) : ℂ) * nitR t x)
    (g' := fun x : ℝ ↦
      ((α : ℂ) + ((α * x + β : ℝ) : ℂ) * (-(t : ℂ) * Complex.I / (x : ℂ))) * nitR t x)
    (g'' := g'') hpq (by positivity)
    (fun u hu ↦ (affine_nitR_derivs α β t (ne_of_gt (lt_of_lt_of_le hp_pos hu.1))).1)
    (fun u hu ↦ (affine_nitR_derivs α β t (ne_of_gt (lt_of_lt_of_le hp_pos hu.1))).2)
    hcont_g'' ?_
  intro u hu
  have hu_ge : (N : ℝ) / 3 ≤ u := le_trans hp_ge hu.1
  have hu_pos : 0 < u := by linarith
  have hnorm_it : ‖(t : ℂ) * Complex.I - (t : ℂ) ^ 2‖ ≤ |t| + t ^ 2 := by
    calc ‖(t : ℂ) * Complex.I - (t : ℂ) ^ 2‖
        ≤ ‖(t : ℂ) * Complex.I‖ + ‖(t : ℂ) ^ 2‖ := norm_sub_le _ _
      _ = |t| + t ^ 2 := by simp [Complex.norm_real, sq_abs]
  calc ‖g'' u‖
      = ‖2 * (α : ℂ) * (-(t : ℂ) * Complex.I / (u : ℂ)) +
          ((α * u + β : ℝ) : ℂ) * (((t : ℂ) * Complex.I - (t : ℂ) ^ 2) / (u : ℂ) ^ 2)‖ := by
        simp only [g'', norm_mul, norm_nitR, mul_one]
    _ ≤ ‖2 * (α : ℂ) * (-(t : ℂ) * Complex.I / (u : ℂ))‖ +
          ‖((α * u + β : ℝ) : ℂ) * (((t : ℂ) * Complex.I - (t : ℂ) ^ 2) / (u : ℂ) ^ 2)‖ :=
        norm_add_le _ _
    _ ≤ 2 * (3 / (N : ℝ)) * (|t| / ((N : ℝ) / 3)) + 1 * ((|t| + t ^ 2) / ((N : ℝ) / 3) ^ 2) := by
        apply add_le_add
        · simp only [norm_mul, norm_div, norm_neg, Complex.norm_ofNat, Complex.norm_real,
            Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_pos hu_pos]
          have h1 : |t| / u ≤ |t| / ((N : ℝ) / 3) := by gcongr
          have h2 : 2 * |α| ≤ 2 * (3 / (N : ℝ)) := by linarith
          exact mul_le_mul h2 h1 (by positivity) (by positivity)
        · simp only [norm_mul, norm_div, Complex.norm_real, norm_pow, Real.norm_eq_abs,
            abs_of_pos hu_pos]
          have h1 : ‖(t : ℂ) * Complex.I - (t : ℂ) ^ 2‖ / u ^ 2 ≤
              (|t| + t ^ 2) / ((N : ℝ) / 3) ^ 2 := by
            have hsq : ((N : ℝ) / 3) ^ 2 ≤ u ^ 2 := by nlinarith
            calc ‖(t : ℂ) * Complex.I - (t : ℂ) ^ 2‖ / u ^ 2
                ≤ (|t| + t ^ 2) / u ^ 2 := by gcongr
              _ ≤ (|t| + t ^ 2) / ((N : ℝ) / 3) ^ 2 := by gcongr
          exact mul_le_mul (hlin_le u hu) h1 (by positivity) (by norm_num)
    _ = (27 * |t| + 9 * t ^ 2) / (N : ℝ) ^ 2 := by
        field_simp [ne_of_gt hN_pos]
        ring

private lemma trap_dirichlet_small_t {N : ℕ} {t : ℝ} (hN : 4 ≤ N) (ht : t ≠ 0)
    (ht_le : |t| ≤ (N : ℝ) ^ ((2 : ℝ) / 3)) :
    ‖∑ n ∈ Finset.Icc 1 (3 * N), (trapWeight N (n : ℝ) : ℂ) * nit t n‖ ≤
      108 * ((N : ℝ) / t ^ 2 + (N : ℝ) ^ ((2 : ℝ) / 3)) := by
  let a := N / 2
  let b := N
  let c := 2 * N
  let d := 2 * N + N / 2
  let α1 : ℝ := 1 / ((b - a : ℕ) : ℝ)
  let β1 : ℝ := -(a : ℝ) / ((b - a : ℕ) : ℝ)
  let α2 : ℝ := 0
  let β2 : ℝ := 1
  let α3 : ℝ := -(1 / ((d - c : ℕ) : ℝ))
  let β3 : ℝ := (d : ℝ) / ((d - c : ℕ) : ℝ)
  let g1 : ℝ → ℂ := fun u ↦ ((α1 * u + β1 : ℝ) : ℂ) * nitR t u
  let g2 : ℝ → ℂ := fun u ↦ ((α2 * u + β2 : ℝ) : ℂ) * nitR t u
  let g3 : ℝ → ℂ := fun u ↦ ((α3 * u + β3 : ℝ) : ℂ) * nitR t u
  let G2 : ℝ → ℂ := fun u ↦
    (u : ℂ) ^ 2 * nitR t u / ((1 - (t : ℂ) * Complex.I) * (2 - (t : ℂ) * Complex.I))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have ha_ge : (N : ℝ) / 3 ≤ (a : ℝ) := by
    have : N ≤ 3 * (N / 2) := by omega
    have hR : (N : ℝ) ≤ 3 * (a : ℝ) := by exact_mod_cast this
    linarith
  have hd_le : (d : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast (by omega : d ≤ 3 * N)
  have hba_ge : (N : ℝ) / 3 ≤ ((b - a : ℕ) : ℝ) := by
    have : N ≤ 3 * (b - a) := by omega
    have hR : (N : ℝ) ≤ 3 * ((b - a : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hdc_ge : (N : ℝ) / 3 ≤ ((d - c : ℕ) : ℝ) := by
    have : N ≤ 3 * (d - c) := by omega
    have hR : (N : ℝ) ≤ 3 * ((d - c : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  set M_err : ℝ := (27 * |t| + 9 * t ^ 2) / (N : ℝ) ^ 2 with hMerr_def
  have hα1_le : |α1| ≤ 3 / (N : ℝ) := by
    have hα1_pos : 0 < α1 := div_pos zero_lt_one (by linarith)
    rw [abs_of_pos hα1_pos]
    simp only [α1]
    rw [div_le_div_iff₀ (by linarith) hN_pos]
    linarith
  have hα3_le : |α3| ≤ 3 / (N : ℝ) := by
    have hpos : (0 : ℝ) < 1 / ((d - c : ℕ) : ℝ) := div_pos zero_lt_one (by linarith)
    simp only [α3, abs_neg, abs_of_pos hpos]
    rw [div_le_div_iff₀ (by linarith) hN_pos]
    linarith
  -- Trapezoid remainder on each of the 3 pieces
  have h1_err := affine_nitR_trapezoid_err (α := α1) (β := β1) hN_pos t ha_ge (by omega : a < b) hα1_le (by
    intro u hu
    have hba_cast : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub (by omega)
    have hval : α1 * u + β1 = (u - (a : ℝ)) / ((b - a : ℕ) : ℝ) := by simp only [α1, β1]; ring
    rw [hval, abs_of_nonneg (div_nonneg (by linarith [hu.1]) (by linarith)),
      div_le_one (by linarith), hba_cast]
    linarith [hu.2])
  have h2_err := affine_nitR_trapezoid_err (α := α2) (β := β2) hN_pos t
    (le_trans ha_ge (by exact_mod_cast (by omega : a ≤ b))) (by omega : b < c) (by
    simp only [α2, abs_zero]; positivity) (by
    intro u _; simp [α2, β2])
  have h3_err := affine_nitR_trapezoid_err (α := α3) (β := β3) hN_pos t
    (le_trans ha_ge (by exact_mod_cast (by omega : a ≤ c))) (by omega : c < d) hα3_le (by
    intro u hu
    have hdc_cast : ((d - c : ℕ) : ℝ) = (d : ℝ) - (c : ℝ) := Nat.cast_sub (by omega)
    have hval : α3 * u + β3 = ((d : ℝ) - u) / ((d - c : ℕ) : ℝ) := by simp only [α3, β3]; ring
    rw [hval, abs_of_nonneg (div_nonneg (by linarith [hu.2]) (by linarith)),
      div_le_one (by linarith), hdc_cast]
    linarith [hu.1])
  -- Compute exact sum of the 3 integrals (all `G1` terms cancel!)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith
  have hb_pos : (0 : ℝ) < (b : ℝ) := hN_pos
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  have hint1 := affine_nitR_integral α1 β1 t (q := (b : ℝ)) ha_pos
    (by exact_mod_cast (by omega : a ≤ b))
  have hint2 := affine_nitR_integral α2 β2 t (q := (c : ℝ)) hb_pos
    (by exact_mod_cast (by omega : b ≤ c))
  have hint3 := affine_nitR_integral α3 β3 t (q := (d : ℝ)) hc_pos
    (by exact_mod_cast (by omega : c ≤ d))
  have hlin1a : α1 * (a : ℝ) + β1 = 0 := by simp only [α1, β1]; ring
  have hlin1b : α1 * (b : ℝ) + β1 = 1 := by
    have hba_cast : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub (by omega)
    simp only [α1, β1]
    field_simp [ne_of_gt (by linarith : (0 : ℝ) < ((b - a : ℕ) : ℝ))]
    linarith
  have hlin3c : α3 * (c : ℝ) + β3 = 1 := by
    have hdc_cast : ((d - c : ℕ) : ℝ) = (d : ℝ) - (c : ℝ) := Nat.cast_sub (by omega)
    simp only [α3, β3]
    field_simp [ne_of_gt (by linarith : (0 : ℝ) < ((d - c : ℕ) : ℝ))]
    linarith
  have hlin3d : α3 * (d : ℝ) + β3 = 0 := by simp only [α3, β3]; ring
  have hint_total :
      (∫ u in (a : ℝ)..(b : ℝ), g1 u) + (∫ u in (b : ℝ)..(c : ℝ), g2 u) +
        (∫ u in (c : ℝ)..(d : ℝ), g3 u) =
      -(α1 : ℂ) * (G2 (b : ℝ) - G2 (a : ℝ)) - (α3 : ℂ) * (G2 (d : ℝ) - G2 (c : ℝ)) := by
    dsimp only [g1, g2, g3]
    rw [hint1, hint2, hint3, hlin1a, hlin1b, hlin3c, hlin3d]
    simp only [α2, β2, zero_mul, zero_add, Complex.ofReal_zero, Complex.ofReal_one]
    ring
  -- Bound `‖G2 u‖ ≤ 9 * N^2 / t^2` for `0 ≤ u ≤ 3 * N`
  have hG2_bd : ∀ u : ℝ, 0 ≤ u → u ≤ 3 * (N : ℝ) → ‖G2 u‖ ≤ 9 * (N : ℝ) ^ 2 / t ^ 2 := by
    intro u hu0 hu3
    have h1 : |t| ≤ ‖(1 : ℂ) - (t : ℂ) * Complex.I‖ := by
      have := Complex.abs_im_le_norm ((1 : ℂ) - (t : ℂ) * Complex.I)
      simpa using this
    have h2 : |t| ≤ ‖(2 : ℂ) - (t : ℂ) * Complex.I‖ := by
      have := Complex.abs_im_le_norm ((2 : ℂ) - (t : ℂ) * Complex.I)
      simpa using this
    have ht_pos : 0 < |t| := abs_pos.mpr ht
    have hden_ge : t ^ 2 ≤
        ‖(1 : ℂ) - (t : ℂ) * Complex.I‖ * ‖(2 : ℂ) - (t : ℂ) * Complex.I‖ := by
      rw [← sq_abs]
      nlinarith
    simp only [G2, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hu0, norm_nitR, mul_one]
    calc u ^ 2 / (‖(1 : ℂ) - (t : ℂ) * Complex.I‖ * ‖(2 : ℂ) - (t : ℂ) * Complex.I‖)
        ≤ (3 * (N : ℝ)) ^ 2 / t ^ 2 := by
          apply div_le_div₀ (by positivity) (by nlinarith) (sq_pos_of_ne_zero ht) hden_ge
      _ = 9 * (N : ℝ) ^ 2 / t ^ 2 := by ring
  have hint_bd :
      ‖(∫ u in (a : ℝ)..(b : ℝ), g1 u) + (∫ u in (b : ℝ)..(c : ℝ), g2 u) +
        (∫ u in (c : ℝ)..(d : ℝ), g3 u)‖ ≤ 108 * ((N : ℝ) / t ^ 2) := by
    rw [hint_total]
    have hG2a := hG2_bd (a : ℝ) (by positivity) (by exact_mod_cast (by omega : a ≤ 3 * N))
    have hG2b := hG2_bd (b : ℝ) (by positivity) (by exact_mod_cast (by omega : b ≤ 3 * N))
    have hG2c := hG2_bd (c : ℝ) (by positivity) (by exact_mod_cast (by omega : c ≤ 3 * N))
    have hG2d := hG2_bd (d : ℝ) (by positivity) hd_le
    have hdiff1 : ‖G2 (b : ℝ) - G2 (a : ℝ)‖ ≤ 18 * (N : ℝ) ^ 2 / t ^ 2 := by
      calc ‖G2 (b : ℝ) - G2 (a : ℝ)‖ ≤ ‖G2 (b : ℝ)‖ + ‖G2 (a : ℝ)‖ := norm_sub_le _ _
        _ ≤ 9 * (N : ℝ) ^ 2 / t ^ 2 + 9 * (N : ℝ) ^ 2 / t ^ 2 := add_le_add hG2b hG2a
        _ = 18 * (N : ℝ) ^ 2 / t ^ 2 := by ring
    have hdiff2 : ‖G2 (d : ℝ) - G2 (c : ℝ)‖ ≤ 18 * (N : ℝ) ^ 2 / t ^ 2 := by
      calc ‖G2 (d : ℝ) - G2 (c : ℝ)‖ ≤ ‖G2 (d : ℝ)‖ + ‖G2 (c : ℝ)‖ := norm_sub_le _ _
        _ ≤ 9 * (N : ℝ) ^ 2 / t ^ 2 + 9 * (N : ℝ) ^ 2 / t ^ 2 := add_le_add hG2d hG2c
        _ = 18 * (N : ℝ) ^ 2 / t ^ 2 := by ring
    calc ‖-(α1 : ℂ) * (G2 (b : ℝ) - G2 (a : ℝ)) - (α3 : ℂ) * (G2 (d : ℝ) - G2 (c : ℝ))‖
        ≤ ‖-(α1 : ℂ) * (G2 (b : ℝ) - G2 (a : ℝ))‖ + ‖(α3 : ℂ) * (G2 (d : ℝ) - G2 (c : ℝ))‖ :=
          norm_sub_le _ _
      _ ≤ (3 / (N : ℝ)) * (18 * (N : ℝ) ^ 2 / t ^ 2) + (3 / (N : ℝ)) * (18 * (N : ℝ) ^ 2 / t ^ 2) := by
          apply add_le_add
          · rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul hα1_le hdiff1 (norm_nonneg _) (by positivity)
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul hα3_le hdiff2 (norm_nonneg _) (by positivity)
      _ = 108 * ((N : ℝ) / t ^ 2) := by
          field_simp [ne_of_gt hN_pos, ht]
          ring
  -- Bound the trapezoid remainder using `|t| ≤ N^(2/3)`
  have hrem_bd : (((b - a : ℕ) : ℝ) + ((c - b : ℕ) : ℝ) + ((d - c : ℕ) : ℝ)) * (M_err / 2) ≤
      36 * (N : ℝ) ^ ((2 : ℝ) / 3) := by
    have hlen_le : ((b - a : ℕ) : ℝ) + ((c - b : ℕ) : ℝ) + ((d - c : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      have : (b - a) + (c - b) + (d - c) ≤ 2 * N := by omega
      exact_mod_cast this
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have ht_div : |t| / (N : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := by
      calc |t| / (N : ℝ) ≤ |t| / 1 := by gcongr
        _ = |t| := div_one _
        _ ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := ht_le
    have ht2_div : t ^ 2 / (N : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := by
      have hsq : t ^ 2 ≤ ((N : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg t) ht_le 2
      have hpow : ((N : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 / (N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ ((2 : ℝ) / 3)) 2,
          ← Real.rpow_mul (le_of_lt hN_pos)]
        conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_sub hN_pos]
        norm_num
      have hmono : (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      calc t ^ 2 / (N : ℝ) ≤ ((N : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 / (N : ℝ) := by gcongr
        _ = (N : ℝ) ^ ((1 : ℝ) / 3) := hpow
        _ ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := hmono
    calc (((b - a : ℕ) : ℝ) + ((c - b : ℕ) : ℝ) + ((d - c : ℕ) : ℝ)) * (M_err / 2)
        ≤ (2 * (N : ℝ)) * (M_err / 2) := mul_le_mul_of_nonneg_right hlen_le (by positivity)
      _ = 27 * (|t| / (N : ℝ)) + 9 * (t ^ 2 / (N : ℝ)) := by
          rw [hMerr_def]; field_simp [ne_of_gt hN_pos]
      _ ≤ 27 * (N : ℝ) ^ ((2 : ℝ) / 3) + 9 * (N : ℝ) ^ ((2 : ℝ) / 3) := by linarith
      _ = 36 * (N : ℝ) ^ ((2 : ℝ) / 3) := by ring
  -- Combine decomposition, integral bound, and 3 remainder bounds
  rw [trap_sum_decomp N hN t]
  set T1 := (g1 (a : ℝ) + g1 (b : ℝ)) / 2 + ∑ k ∈ Finset.Ioo a b, g1 (k : ℝ)
  set T2 := (g2 (b : ℝ) + g2 (c : ℝ)) / 2 + ∑ k ∈ Finset.Ioo b c, g2 (k : ℝ)
  set T3 := (g3 (c : ℝ) + g3 (d : ℝ)) / 2 + ∑ k ∈ Finset.Ioo c d, g3 (k : ℝ)
  set I1 := ∫ u in (a : ℝ)..(b : ℝ), g1 u
  set I2 := ∫ u in (b : ℝ)..(c : ℝ), g2 u
  set I3 := ∫ u in (c : ℝ)..(d : ℝ), g3 u
  have hsplit : T1 + T2 + T3 = (I1 + I2 + I3) + ((T1 - I1) + (T2 - I2) + (T3 - I3)) := by ring
  rw [hsplit]
  have htri : ‖(I1 + I2 + I3) + ((T1 - I1) + (T2 - I2) + (T3 - I3))‖ ≤
      ‖I1 + I2 + I3‖ + (‖T1 - I1‖ + ‖T2 - I2‖ + ‖T3 - I3‖) := by
    calc ‖(I1 + I2 + I3) + ((T1 - I1) + (T2 - I2) + (T3 - I3))‖
        ≤ ‖I1 + I2 + I3‖ + ‖(T1 - I1) + (T2 - I2) + (T3 - I3)‖ := norm_add_le _ _
      _ ≤ ‖I1 + I2 + I3‖ + (‖(T1 - I1) + (T2 - I2)‖ + ‖T3 - I3‖) := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖I1 + I2 + I3‖ + (‖T1 - I1‖ + ‖T2 - I2‖ + ‖T3 - I3‖) := by
          gcongr; exact norm_add_le _ _
  have hpow_nonneg : 0 ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  linarith

private lemma iteratedDeriv_two_log {x : ℝ} (hx : x ≠ 0) :
    iteratedDeriv 2 Real.log x = -(x ^ 2)⁻¹ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have heq : deriv Real.log =ᶠ[nhds x] (fun u : ℝ ↦ u⁻¹) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with u hu
    exact (Real.hasDerivAt_log hu).deriv
  rw [heq.deriv_eq]
  exact (hasDerivAt_inv hx).deriv

private lemma trap_dirichlet_large_t {N : ℕ} {t : ℝ} (hN : 4 ≤ N)
    (ht_lo : (N : ℝ) ^ ((2 : ℝ) / 3) < |t|) (ht_hi : |t| ≤ 4 * (N : ℝ)) :
    ‖∑ n ∈ Finset.Icc 1 (3 * N), (trapWeight N (n : ℝ) : ℂ) * nit t n‖ ≤
      100000 * (N : ℝ) ^ ((2 : ℝ) / 3) := by
  let a := N / 2
  let b := N
  let c := 2 * N
  let d := 2 * N + N / 2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have ht_pos : 0 < |t| := lt_of_le_of_lt (by positivity) ht_lo
  have ha_ge : (N : ℝ) / 3 ≤ (a : ℝ) := by
    have : N ≤ 3 * (N / 2) := by omega
    have hR : (N : ℝ) ≤ 3 * (a : ℝ) := by exact_mod_cast this
    linarith
  have hd_le : (d : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast (by omega : d ≤ 3 * N)
  -- Uniform bound on any subinterval `Ioc p q ⊆ Ioc a d` via `vdc_2nd_deriv`
  have hvdc_sub : ∀ p q : ℕ, a ≤ p → p ≤ q → q ≤ d →
      ‖∑ n ∈ Finset.Ioc p q, nit t n‖ ≤ 15552 * (N : ℝ) ^ ((2 : ℝ) / 3) := by
    intro p q hap hpq hqd
    let f : ℝ → ℝ := fun u ↦ (-t / (2 * Real.pi)) * Real.log u
    have hcongr : ∑ n ∈ Finset.Ioc p q, nit t n = ∑ n ∈ Finset.Ioc p q, exp2piI (f (n : ℝ)) :=
      Finset.sum_congr rfl fun n _ ↦ nit_eq_exp2piI t n
    rw [hcongr]
    set lam : ℝ := |t| / (18 * Real.pi * (N : ℝ) ^ 2) with hlam_def
    have hlam_pos : 0 < lam := by positivity
    have hvdc := vdc_2nd_deriv hpq f hlam_pos (by norm_num : (1 : ℝ) ≤ 81) (by
      intro x hx
      have hx0 : x ≠ 0 := ne_of_gt (by
        have : (N : ℝ) / 3 ≤ (p : ℝ) := le_trans ha_ge (by exact_mod_cast hap)
        linarith [hx.1])
      exact contDiffAt_const.mul (Real.contDiffAt_log.mpr hx0)) (by
      intro x hx
      have hx_lo : (N : ℝ) / 3 ≤ x := le_trans ha_ge (le_trans (by exact_mod_cast hap) hx.1)
      have hx_hi : x ≤ 3 * (N : ℝ) := le_trans hx.2 (le_trans (by exact_mod_cast hqd) hd_le)
      have hx_pos : 0 < x := by linarith
      have hd2 : iteratedDeriv 2 f x = (-t / (2 * Real.pi)) * (-(x ^ 2)⁻¹) := by
        show iteratedDeriv 2 (fun u ↦ (-t / (2 * Real.pi)) * Real.log u) x = _
        rw [iteratedDeriv_const_mul_field, iteratedDeriv_two_log (ne_of_gt hx_pos)]
      rw [hd2, abs_mul, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi),
        abs_neg, abs_inv, abs_of_pos (sq_pos_of_pos hx_pos)]
      have hsimp : |t| / (2 * Real.pi) * (x ^ 2)⁻¹ = |t| / (2 * Real.pi * x ^ 2) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]; ring
      rw [hsimp]
      constructor
      · rw [hlam_def]
        have hsq : x ^ 2 ≤ 9 * (N : ℝ) ^ 2 := by nlinarith
        have hden : 2 * Real.pi * x ^ 2 ≤ 18 * Real.pi * (N : ℝ) ^ 2 := by
          nlinarith [Real.pi_pos]
        exact div_le_div_of_nonneg_left (le_of_lt ht_pos) (by positivity) hden
      · rw [hlam_def]
        have hsq : (N : ℝ) ^ 2 / 9 ≤ x ^ 2 := by nlinarith
        have hden : 2 * Real.pi * ((N : ℝ) ^ 2 / 9) ≤ 2 * Real.pi * x ^ 2 := by
          nlinarith [Real.pi_pos]
        calc |t| / (2 * Real.pi * x ^ 2)
            ≤ |t| / (2 * Real.pi * ((N : ℝ) ^ 2 / 9)) :=
              div_le_div_of_nonneg_left (le_of_lt ht_pos) (by positivity) hden
          _ = 81 * (|t| / (18 * Real.pi * (N : ℝ) ^ 2)) := by
              field_simp [Real.pi_ne_zero, ne_of_gt hN_pos]; ring)
    -- Bound `((q - p) * √lam + 1 / √lam) ≤ 12 * N^(2/3)`
    have hlen_le : ((q - p : ℕ) : ℝ) ≤ 3 * (N : ℝ) := by
      have : q - p ≤ 3 * N := by omega
      exact_mod_cast this
    have hN_sqrt_lam : (N : ℝ) * Real.sqrt lam ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := by
      have h1 : ((N : ℝ) * Real.sqrt lam) ^ 2 ≤ ((N : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hlam_pos), hlam_def]
        have hcancel : (N : ℝ) ^ 2 * (|t| / (18 * Real.pi * (N : ℝ) ^ 2)) = |t| / (18 * Real.pi) := by
          field_simp [Real.pi_ne_zero, ne_of_gt hN_pos]
        rw [hcancel]
        have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hleN : |t| / (18 * Real.pi) ≤ (N : ℝ) := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        have hN_le_pow : (N : ℝ) ≤ ((N : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ ((2 : ℝ) / 3)) 2,
            ← Real.rpow_mul (le_of_lt hN_pos)]
          conv_lhs => rw [← Real.rpow_one (N : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        linarith
      nlinarith [sq_nonneg ((N : ℝ) * Real.sqrt lam - (N : ℝ) ^ ((2 : ℝ) / 3)),
        Real.sqrt_nonneg lam, Real.rpow_nonneg (le_of_lt hN_pos) ((2 : ℝ) / 3)]
    have hinv_sqrt_lam : 1 / Real.sqrt lam ≤ 9 * (N : ℝ) ^ ((2 : ℝ) / 3) := by
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have h1 : (1 / Real.sqrt lam) ^ 2 ≤ (9 * (N : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hlam_pos), hlam_def, one_div_div]
        have hpow_eq : ((N : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 * (N : ℝ) ^ ((2 : ℝ) / 3) = (N : ℝ) ^ 2 := by
          rw [← pow_succ, ← Real.rpow_natCast ((N : ℝ) ^ ((2 : ℝ) / 3)) 3,
            ← Real.rpow_mul (le_of_lt hN_pos)]
          norm_num
        rw [div_le_iff₀ ht_pos]
        have hmul : (9 * (N : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 * (N : ℝ) ^ ((2 : ℝ) / 3) = 81 * (N : ℝ) ^ 2 := by
          calc (9 * (N : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 * (N : ℝ) ^ ((2 : ℝ) / 3)
              = 81 * (((N : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 * (N : ℝ) ^ ((2 : ℝ) / 3)) := by ring
            _ = 81 * (N : ℝ) ^ 2 := by rw [hpow_eq]
        have hlt_mul : (9 * (N : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 * (N : ℝ) ^ ((2 : ℝ) / 3) ≤
            (9 * (N : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 * |t| := by
          exact mul_le_mul_of_nonneg_left (le_of_lt ht_lo) (by positivity)
        nlinarith [sq_pos_of_pos hN_pos]
      have hpos1 : 0 ≤ 1 / Real.sqrt lam := by positivity
      have hpos2 : 0 ≤ 9 * (N : ℝ) ^ ((2 : ℝ) / 3) := by positivity
      nlinarith
    calc ‖∑ n ∈ Finset.Ioc p q, exp2piI (f (n : ℝ))‖
        ≤ 16 * 81 * (((q - p : ℕ) : ℝ) * Real.sqrt lam + 1 / Real.sqrt lam) := hvdc
      _ ≤ 16 * 81 * (3 * (N : ℝ) * Real.sqrt lam + 1 / Real.sqrt lam) := by
          have h0 : 0 ≤ Real.sqrt lam := Real.sqrt_nonneg _
          nlinarith
      _ ≤ 16 * 81 * (3 * (N : ℝ) ^ ((2 : ℝ) / 3) + 9 * (N : ℝ) ^ ((2 : ℝ) / 3)) := by
          linarith
      _ = 15552 * (N : ℝ) ^ ((2 : ℝ) / 3) := by ring
  -- Split `Icc 1 (3*N)` into `Ioc a b`, `Ioc b c`, `Ioc c d`
  have hsplit : ∑ n ∈ Finset.Icc 1 (3 * N), (trapWeight N (n : ℝ) : ℂ) * nit t n =
      (∑ n ∈ Finset.Ioc a b, (trapWeight N (n : ℝ) : ℂ) * nit t n) +
      (∑ n ∈ Finset.Ioc b c, (trapWeight N (n : ℝ) : ℂ) * nit t n) +
      (∑ n ∈ Finset.Ioc c d, (trapWeight N (n : ℝ) : ℂ) * nit t n) := by
    have hred : ∑ n ∈ Finset.Icc 1 (3 * N), (trapWeight N (n : ℝ) : ℂ) * nit t n =
        ∑ n ∈ Finset.Ioc a d, (trapWeight N (n : ℝ) : ℂ) * nit t n := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro n hn; rw [Finset.mem_Ioc] at hn; rw [Finset.mem_Icc]; omega
      · intro n hn hnnot
        rw [Finset.mem_Icc] at hn; rw [Finset.mem_Ioc] at hnnot
        have h0 : trapWeight N (n : ℝ) = 0 := by
          by_cases hle : n ≤ a
          · exact trapWeight_eq_zero_of_le (by exact_mod_cast hle)
          · exact trapWeight_eq_zero_of_ge_right (by omega) (by exact_mod_cast (by omega : d ≤ n))
        simp [h0]
    rw [hred]
    have hu : Finset.Ioc a d = (Finset.Ioc a b ∪ Finset.Ioc b c) ∪ Finset.Ioc c d := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
    rw [hu, Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx; simp only [Finset.mem_Ioc, Finset.mem_union] at hx ⊢; omega),
      Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx; simp only [Finset.mem_Ioc] at hx ⊢; omega)]
  have hpiece1 : ‖∑ n ∈ Finset.Ioc a b, (trapWeight N (n : ℝ) : ℂ) * nit t n‖ ≤
      2 * 1 * (15552 * (N : ℝ) ^ ((2 : ℝ) / 3)) := by
    apply abel_summation_Ioc (by omega : a ≤ b) (fun n ↦ trapWeight N (n : ℝ)) (nit t)
      (by norm_num) (by positivity)
      (fun n _ ↦ ⟨trapWeight_nonneg N _, trapWeight_le_one N _⟩)
    · left
      intro m n hm hmn hn
      by_cases hn_eq : n = N
      · rw [hn_eq, trapWeight_eq_one_of_mem_Icc (by omega) (le_refl _) (by linarith)]
        exact trapWeight_le_one N _
      · have hm_lt : (m : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : m < N)
        have hn_lt : (n : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : n < N)
        have hm_gt : ((N / 2 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast hm
        have hn_gt : ((N / 2 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : N / 2 < n)
        unfold trapWeight
        rw [ite_eq_right (by linarith), ite_eq_left hm_lt, ite_eq_right (by linarith), ite_eq_left hn_lt]
        gcongr
    · intro k hk1 hk2; exact hvdc_sub a k (le_refl _) hk1 (by omega)
  have hpiece2 : ‖∑ n ∈ Finset.Ioc b c, (trapWeight N (n : ℝ) : ℂ) * nit t n‖ ≤
      2 * 1 * (15552 * (N : ℝ) ^ ((2 : ℝ) / 3)) := by
    apply abel_summation_Ioc (by omega : b ≤ c) (fun n ↦ trapWeight N (n : ℝ)) (nit t)
      (by norm_num) (by positivity)
      (fun n _ ↦ ⟨trapWeight_nonneg N _, trapWeight_le_one N _⟩)
    · left
      intro m n hm hmn hn
      have hwm : trapWeight N (m : ℝ) = 1 :=
        trapWeight_eq_one_of_mem_Icc (by omega) (by exact_mod_cast (by omega : N ≤ m))
          (by exact_mod_cast (by omega : m ≤ 2 * N))
      have hwn : trapWeight N (n : ℝ) = 1 :=
        trapWeight_eq_one_of_mem_Icc (by omega) (by exact_mod_cast (by omega : N ≤ n))
          (by exact_mod_cast hn)
      rw [hwm, hwn]
    · intro k hk1 hk2; exact hvdc_sub b k (by omega) hk1 (by omega)
  have hpiece3 : ‖∑ n ∈ Finset.Ioc c d, (trapWeight N (n : ℝ) : ℂ) * nit t n‖ ≤
      2 * 1 * (15552 * (N : ℝ) ^ ((2 : ℝ) / 3)) := by
    apply abel_summation_Ioc (by omega : c ≤ d) (fun n ↦ trapWeight N (n : ℝ)) (nit t)
      (by norm_num) (by positivity)
      (fun n _ ↦ ⟨trapWeight_nonneg N _, trapWeight_le_one N _⟩)
    · right
      intro m n hm hmn hn
      have hm_gt : 2 * (N : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hn_gt : 2 * (N : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 * N < n)
      have hm_le : (m : ℝ) ≤ ((2 * N + N / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ d)
      have hn_le : (n : ℝ) ≤ ((2 * N + N / 2 : ℕ) : ℝ) := by exact_mod_cast hn
      have hhalf_lt : ((N / 2 : ℕ) : ℝ) < 2 * (N : ℝ) := by exact_mod_cast (by omega : N / 2 < 2 * N)
      have hN_lt : (N : ℝ) < 2 * (N : ℝ) := by linarith
      unfold trapWeight
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left hn_le,
        ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left hm_le]
      gcongr
    · intro k hk1 hk2; exact hvdc_sub c k (by omega) hk1 hk2
  rw [hsplit]
  have htri : ‖(∑ n ∈ Finset.Ioc a b, (trapWeight N (n : ℝ) : ℂ) * nit t n) +
      (∑ n ∈ Finset.Ioc b c, (trapWeight N (n : ℝ) : ℂ) * nit t n) +
      (∑ n ∈ Finset.Ioc c d, (trapWeight N (n : ℝ) : ℂ) * nit t n)‖ ≤
      ‖∑ n ∈ Finset.Ioc a b, (trapWeight N (n : ℝ) : ℂ) * nit t n‖ +
      ‖∑ n ∈ Finset.Ioc b c, (trapWeight N (n : ℝ) : ℂ) * nit t n‖ +
      ‖∑ n ∈ Finset.Ioc c d, (trapWeight N (n : ℝ) : ℂ) * nit t n‖ := by
    calc _ ≤ ‖(∑ n ∈ Finset.Ioc a b, (trapWeight N (n : ℝ) : ℂ) * nit t n) +
              (∑ n ∈ Finset.Ioc b c, (trapWeight N (n : ℝ) : ℂ) * nit t n)‖ +
              ‖∑ n ∈ Finset.Ioc c d, (trapWeight N (n : ℝ) : ℂ) * nit t n‖ := norm_add_le _ _
      _ ≤ _ := by gcongr; exact norm_add_le _ _
  have hpow_nonneg : 0 ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  linarith

theorem trap_dirichlet_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (t : ℝ), 4 ≤ N → t ≠ 0 → |t| ≤ 4 * (N : ℝ) →
      ‖∑ n ∈ Finset.Icc 1 (3 * N), (trapWeight N (n : ℝ) : ℂ) * nit t n‖ ≤
        C * ((N : ℝ) / t ^ 2 + (N : ℝ) ^ ((2 : ℝ) / 3)) := by
  refine ⟨100000, by norm_num, ?_⟩
  intro N t hN ht ht_hi
  by_cases hsmall : |t| ≤ (N : ℝ) ^ ((2 : ℝ) / 3)
  · have h := trap_dirichlet_small_t hN ht hsmall
    have hnonneg : 0 ≤ (N : ℝ) / t ^ 2 + (N : ℝ) ^ ((2 : ℝ) / 3) := by positivity
    linarith
  · push Not at hsmall
    have h := trap_dirichlet_large_t hN hsmall ht_hi
    have hnonneg : 0 ≤ (N : ℝ) / t ^ 2 := by positivity
    linarith

/-
## Section 6: Weyl–van der Corput `k`-th derivative test (`vdc_kth_deriv`)
-/

private lemma norm_sq_eq_mul_conj_re (w : ℂ) : ‖w‖ ^ 2 = (w * starRingEnd ℂ w).re := by
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma van_der_corput_ineq {M N H : ℕ} (hMN : M ≤ N) (hH : 1 ≤ H)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ = 1) :
    ‖∑ n ∈ Finset.Ioc M N, z n‖ ^ 2 ≤
      (((N - M : ℕ) : ℝ) + (H : ℝ)) / (H : ℝ) *
        (((N - M : ℕ) : ℝ) +
          2 * ∑ d ∈ Finset.Ico 1 H,
            ‖∑ n ∈ Finset.Ioc M (N - d), z (n + d) * starRingEnd ℂ (z n)‖) := by
  set I : Finset ℕ := Finset.Ioc M (N + H)
  let g : ℕ → ℕ → ℂ := fun m h ↦ if M + h < m ∧ m ≤ N + h then z (m - h) else 0
  have hI_card : (I.card : ℝ) = ((N - M : ℕ) : ℝ) + (H : ℝ) := by
    have hc : I.card = N - M + H := by simp only [I, Nat.card_Ioc]; omega
    rw [hc]; push_cast; ring
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  -- Step 1: `H * ∑_{Ioc M N} z n = ∑_{m ∈ I} ∑_{h ∈ range H} g m h`
  have hshift : ∀ h ∈ Finset.range H, ∑ m ∈ I, g m h = ∑ n ∈ Finset.Ioc M N, z n := by
    intro h hh
    rw [Finset.mem_range] at hh
    have hfilt : ∑ m ∈ I, g m h =
        ∑ m ∈ I.filter (fun m ↦ M + h < m ∧ m ≤ N + h), z (m - h) := by
      simp only [g, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    rw [hfilt]
    have hset : I.filter (fun m ↦ M + h < m ∧ m ≤ N + h) = Finset.Ioc (M + h) (N + h) := by
      ext m; simp only [I, Finset.mem_filter, Finset.mem_Ioc]; omega
    rw [hset]
    symm
    refine Finset.sum_nbij (fun n ↦ n + h) ?_ ?_ ?_ ?_
    · intro n hn; rw [Finset.mem_Ioc] at hn ⊢; omega
    · intro a _ b _ hab; dsimp only at hab; omega
    · intro m hm
      rw [Finset.mem_coe, Finset.mem_Ioc] at hm
      exact ⟨m - h, by rw [Finset.mem_coe, Finset.mem_Ioc]; omega, by dsimp only; omega⟩
    · intro n _; simp
  have hH_mul : ((H : ℕ) : ℂ) * ∑ n ∈ Finset.Ioc M N, z n =
      ∑ m ∈ I, ∑ h ∈ Finset.range H, g m h := by
    rw [Finset.sum_comm]
    calc ((H : ℕ) : ℂ) * ∑ n ∈ Finset.Ioc M N, z n
        = ∑ _h ∈ Finset.range H, ∑ n ∈ Finset.Ioc M N, z n := by simp
      _ = ∑ h ∈ Finset.range H, ∑ m ∈ I, g m h :=
          Finset.sum_congr rfl fun h hh ↦ (hshift h hh).symm
  -- Step 2: Cauchy–Schwarz
  have hcs : ((H : ℝ) * ‖∑ n ∈ Finset.Ioc M N, z n‖) ^ 2 ≤
      (I.card : ℝ) * ∑ m ∈ I, ‖∑ h ∈ Finset.range H, g m h‖ ^ 2 := by
    have hnorm_eq : (H : ℝ) * ‖∑ n ∈ Finset.Ioc M N, z n‖ =
        ‖∑ m ∈ I, ∑ h ∈ Finset.range H, g m h‖ := by
      rw [← hH_mul, norm_mul, Complex.norm_natCast]
    rw [hnorm_eq]
    have htri : ‖∑ m ∈ I, ∑ h ∈ Finset.range H, g m h‖ ≤
        ∑ m ∈ I, (1 : ℝ) * ‖∑ h ∈ Finset.range H, g m h‖ := by
      simpa using norm_sum_le I (fun m ↦ ∑ h ∈ Finset.range H, g m h)
    have hsq : ‖∑ m ∈ I, ∑ h ∈ Finset.range H, g m h‖ ^ 2 ≤
        (∑ m ∈ I, (1 : ℝ) * ‖∑ h ∈ Finset.range H, g m h‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs' := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ ↦ (1 : ℝ))
      (fun m ↦ ‖∑ h ∈ Finset.range H, g m h‖)
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs'
    exact le_trans hsq hcs'
  -- Step 3: Expand `∑ m ∈ I, ‖∑ h ∈ range H, g m h‖ ^ 2`
  let K : ℕ → ℕ → ℂ := fun h₁ h₂ ↦ ∑ m ∈ I, g m h₁ * starRingEnd ℂ (g m h₂)
  have hexpand : ∑ m ∈ I, ‖∑ h ∈ Finset.range H, g m h‖ ^ 2 =
      ∑ p ∈ Finset.range H ×ˢ Finset.range H, (K p.1 p.2).re := by
    have h1 : ∀ m ∈ I, ‖∑ h ∈ Finset.range H, g m h‖ ^ 2 =
        ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H, (g m h₁ * starRingEnd ℂ (g m h₂)).re := by
      intro m _
      rw [norm_sq_eq_mul_conj_re, map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
      rw [Complex.re_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_product]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₂ _ ↦ ?_
    rw [Complex.re_sum]
  -- Evaluate `K h₁ h₂` on diagonal and off-diagonal
  have hK_diag : ∀ h ∈ Finset.range H, (K h h).re = ((N - M : ℕ) : ℝ) := by
    intro h hh
    rw [Finset.mem_range] at hh
    have h1 : K h h = ∑ m ∈ I, (if M + h < m ∧ m ≤ N + h then (1 : ℂ) else 0) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [g]
      split_ifs
      · rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
      · simp
    rw [h1, Complex.re_sum]
    have h2 : ∑ m ∈ I, (if M + h < m ∧ m ≤ N + h then (1 : ℂ) else 0).re =
        ((I.filter (fun m ↦ M + h < m ∧ m ≤ N + h)).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs <;> simp
    rw [h2]
    have hset : I.filter (fun m ↦ M + h < m ∧ m ≤ N + h) = Finset.Ioc (M + h) (N + h) := by
      ext m; simp only [I, Finset.mem_filter, Finset.mem_Ioc]; omega
    rw [hset, Nat.card_Ioc]
    have : N + h - (M + h) = N - M := by omega
    rw [this]
  have hK_lt : ∀ h₁ ∈ Finset.range H, ∀ h₂ ∈ Finset.range H, h₁ < h₂ →
      K h₁ h₂ = ∑ n ∈ Finset.Ioc M (N - (h₂ - h₁)),
        z (n + (h₂ - h₁)) * starRingEnd ℂ (z n) := by
    intro h₁ hh₁ h₂ hh₂ hlt
    rw [Finset.mem_range] at hh₁ hh₂
    have h1 : K h₁ h₂ = ∑ m ∈ I.filter (fun m ↦ M + h₂ < m ∧ m ≤ N + h₁),
        z (m - h₁) * starRingEnd ℂ (z (m - h₂)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [g]
      by_cases hc1 : M + h₁ < m ∧ m ≤ N + h₁ <;> by_cases hc2 : M + h₂ < m ∧ m ≤ N + h₂
      · rw [ite_eq_left hc1, ite_eq_left hc2, ite_eq_left ⟨hc2.1, hc1.2⟩]
      · rw [ite_eq_left hc1, ite_eq_right hc2, map_zero, mul_zero, ite_eq_right (by omega)]
      · rw [ite_eq_right hc1, zero_mul, ite_eq_right (by omega)]
      · rw [ite_eq_right hc1, zero_mul, ite_eq_right (by omega)]
    rw [h1]
    have hset : I.filter (fun m ↦ M + h₂ < m ∧ m ≤ N + h₁) = Finset.Ioc (M + h₂) (N + h₁) := by
      ext m; simp only [I, Finset.mem_filter, Finset.mem_Ioc]; omega
    rw [hset]
    refine Finset.sum_nbij (fun m ↦ m - h₂) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_Ioc] at hm ⊢; omega
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_Ioc] at ha hb; dsimp only at hab; omega
    · intro n hn
      rw [Finset.mem_coe, Finset.mem_Ioc] at hn
      exact ⟨n + h₂, by rw [Finset.mem_coe, Finset.mem_Ioc]; omega, by dsimp only; omega⟩
    · intro m hm
      rw [Finset.mem_Ioc] at hm
      have hsub : m - h₁ = m - h₂ + (h₂ - h₁) := by omega
      rw [hsub]
  have hK_symm : ∀ h₁ h₂, (K h₂ h₁).re = (K h₁ h₂).re := by
    intro h₁ h₂
    have hc : K h₂ h₁ = starRingEnd ℂ (K h₁ h₂) := by
      simp only [K, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      refine Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
    rw [hc, Complex.conj_re]
  -- Split `range H ×ˢ range H` into diagonal, upper triangle, lower triangle
  set P := Finset.range H ×ˢ Finset.range H
  set Pdiag := P.filter (fun p ↦ p.1 = p.2)
  set Plt := P.filter (fun p ↦ p.1 < p.2)
  set Pgt := P.filter (fun p ↦ p.2 < p.1)
  have hP_union : P = Pdiag ∪ (Plt ∪ Pgt) := by
    ext p
    simp only [Pdiag, Plt, Pgt, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inr (Or.inl ⟨hp, h⟩)
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr (Or.inr ⟨hp, h⟩)
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj1 : Disjoint Pdiag (Plt ∪ Pgt) := by
    rw [Finset.disjoint_left]
    intro p hp; simp only [Pdiag, Plt, Pgt, Finset.mem_filter, Finset.mem_union] at hp ⊢; omega
  have hdisj2 : Disjoint Plt Pgt := by
    rw [Finset.disjoint_left]
    intro p hp; simp only [Plt, Pgt, Finset.mem_filter] at hp ⊢; omega
  have hdiag_sum : ∑ p ∈ Pdiag, (K p.1 p.2).re = (H : ℝ) * ((N - M : ℕ) : ℝ) := by
    have hbij : ∑ p ∈ Pdiag, (K p.1 p.2).re = ∑ h ∈ Finset.range H, (K h h).re := by
      symm
      refine Finset.sum_nbij (fun h ↦ (h, h)) ?_ ?_ ?_ ?_
      · intro h hh; simp [Pdiag, P, hh]
      · intro a _ b _ hab; simpa using hab
      · intro p hp
        simp only [Finset.mem_coe, Pdiag, P, Finset.mem_filter, Finset.mem_product] at hp
        exact ⟨p.1, hp.1.1, Prod.ext rfl hp.2⟩
      · intro _ _; rfl
    rw [hbij]
    calc ∑ h ∈ Finset.range H, (K h h).re
        = ∑ _h ∈ Finset.range H, ((N - M : ℕ) : ℝ) := Finset.sum_congr rfl hK_diag
      _ = (H : ℝ) * ((N - M : ℕ) : ℝ) := by simp
  have hgt_eq_lt : ∑ p ∈ Pgt, (K p.1 p.2).re = ∑ p ∈ Plt, (K p.1 p.2).re := by
    refine Finset.sum_nbij (fun p ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Pgt, Plt, P, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro a _ b _ hab; exact Prod.ext (congrArg Prod.snd hab) (congrArg Prod.fst hab)
    · intro p hp
      simp only [Finset.mem_coe, Plt, P, Finset.mem_filter, Finset.mem_product] at hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [Finset.mem_coe, Pgt, P, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p _; exact hK_symm p.2 p.1
  have hlt_bd : ∑ p ∈ Plt, (K p.1 p.2).re ≤
      (H : ℝ) * ∑ d ∈ Finset.Ico 1 H,
        ‖∑ n ∈ Finset.Ioc M (N - d), z (n + d) * starRingEnd ℂ (z n)‖ := by
    have hmaps : ∀ p ∈ Plt, p.2 - p.1 ∈ Finset.Ico 1 H := by
      intro p hp
      simp only [Plt, P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      rw [Finset.mem_Ico]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd ↦ ?_
    set F := Plt.filter (fun p ↦ p.2 - p.1 = d)
    have hF_card : (F.card : ℝ) ≤ (H : ℝ) := by
      have hinj : F.card ≤ (Finset.range H).card := by
        refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
        · intro p hp
          simp only [F, Plt, P, Finset.mem_filter, Finset.mem_product, Finset.mem_coe] at hp ⊢
          exact hp.1.1.1
        · intro a ha b hb hab
          simp only [F, Plt, P, Finset.mem_filter, Finset.mem_product, Finset.mem_coe] at ha hb
          exact Prod.ext hab (by omega)
      simpa using (Nat.cast_le (α := ℝ)).mpr hinj
    calc ∑ p ∈ F, (K p.1 p.2).re
        ≤ ∑ _p ∈ F, ‖∑ n ∈ Finset.Ioc M (N - d), z (n + d) * starRingEnd ℂ (z n)‖ := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          simp only [F, Plt, P, Finset.mem_filter, Finset.mem_product] at hp
          rw [hK_lt p.1 hp.1.1.1 p.2 hp.1.1.2 hp.1.2, hp.2]
          exact Complex.re_le_norm _
      _ = (F.card : ℝ) * ‖∑ n ∈ Finset.Ioc M (N - d), z (n + d) * starRingEnd ℂ (z n)‖ := by simp
      _ ≤ (H : ℝ) * ‖∑ n ∈ Finset.Ioc M (N - d), z (n + d) * starRingEnd ℂ (z n)‖ :=
          mul_le_mul_of_nonneg_right hF_card (norm_nonneg _)
  have hsum_bd : ∑ m ∈ I, ‖∑ h ∈ Finset.range H, g m h‖ ^ 2 ≤
      (H : ℝ) * (((N - M : ℕ) : ℝ) +
        2 * ∑ d ∈ Finset.Ico 1 H,
          ‖∑ n ∈ Finset.Ioc M (N - d), z (n + d) * starRingEnd ℂ (z n)‖) := by
    rw [hexpand, hP_union, Finset.sum_union hdisj1, Finset.sum_union hdisj2,
      hdiag_sum, hgt_eq_lt]
    linarith
  have hmain : (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.Ioc M N, z n‖ ^ 2 ≤
      (((N - M : ℕ) : ℝ) + (H : ℝ)) *
        ((H : ℝ) * (((N - M : ℕ) : ℝ) +
          2 * ∑ d ∈ Finset.Ico 1 H,
            ‖∑ n ∈ Finset.Ioc M (N - d), z (n + d) * starRingEnd ℂ (z n)‖)) := by
    calc (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.Ioc M N, z n‖ ^ 2
        = ((H : ℝ) * ‖∑ n ∈ Finset.Ioc M N, z n‖) ^ 2 := by ring
      _ ≤ (I.card : ℝ) * ∑ m ∈ I, ‖∑ h ∈ Finset.range H, g m h‖ ^ 2 := hcs
      _ = (((N - M : ℕ) : ℝ) + (H : ℝ)) * ∑ m ∈ I, ‖∑ h ∈ Finset.range H, g m h‖ ^ 2 := by
          rw [hI_card]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum_bd (by positivity)
  have hH2_pos : (0 : ℝ) < (H : ℝ) ^ 2 := sq_pos_of_pos hH_pos
  have hdiv := (le_div_iff₀' hH2_pos).mpr hmain
  refine le_trans hdiv ?_
  have heq : (((N - M : ℕ) : ℝ) + (H : ℝ)) *
      ((H : ℝ) * (((N - M : ℕ) : ℝ) +
        2 * ∑ d ∈ Finset.Ico 1 H,
          ‖∑ n ∈ Finset.Ioc M (N - d), z (n + d) * starRingEnd ℂ (z n)‖)) / (H : ℝ) ^ 2 =
      (((N - M : ℕ) : ℝ) + (H : ℝ)) / (H : ℝ) *
        (((N - M : ℕ) : ℝ) +
          2 * ∑ d ∈ Finset.Ico 1 H,
            ‖∑ n ∈ Finset.Ioc M (N - d), z (n + d) * starRingEnd ℂ (z n)‖) := by
    field_simp [ne_of_gt hH_pos]
  rw [heq]

private lemma sum_rpow_neg_le {H : ℕ} (hH : 1 ≤ H) {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 1 / 2) :
    ∑ d ∈ Finset.Ico 1 H, (d : ℝ) ^ (-α) ≤ 2 * (H : ℝ) ^ (1 - α) := by
  have hstep : ∀ d ∈ Finset.Ico 1 H,
      (1 - α) * (d : ℝ) ^ (-α) ≤ (d : ℝ) ^ (1 - α) - ((d - 1 : ℕ) : ℝ) ^ (1 - α) := by
    intro d hd
    rw [Finset.mem_Ico] at hd
    have hlt : ((d - 1 : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : d - 1 < d)
    have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (1 - α)) (Set.Icc ((d - 1 : ℕ) : ℝ) (d : ℝ)) := by
      intro x _
      exact (Real.continuousAt_rpow_const x (1 - α) (Or.inr (by linarith))).continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo ((d - 1 : ℕ) : ℝ) (d : ℝ),
        HasDerivAt (fun u : ℝ ↦ u ^ (1 - α)) ((1 - α) * x ^ (-α)) x := by
      intro x hx
      have hx0 : 0 < x := lt_of_le_of_lt (by positivity) hx.1
      have h := Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl (ne_of_gt hx0))
      refine h.congr_deriv ?_
      have : 1 - α - 1 = -α := by ring
      rw [this]
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ (1 - α))
      (fun x ↦ (1 - α) * x ^ (-α)) hlt hcont hderiv
    have hlen : (d : ℝ) - ((d - 1 : ℕ) : ℝ) = 1 := by
      have hd1 : d = (d - 1) + 1 := by omega
      conv_lhs => arg 1; rw [hd1]
      push_cast
      ring
    rw [hlen, div_one] at hξ_eq
    have hξ_pos : 0 < ξ := lt_of_le_of_lt (by positivity) hξ.1
    have hrpow : (d : ℝ) ^ (-α) ≤ ξ ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hξ_pos (le_of_lt hξ.2) (by linarith)
    nlinarith
  have htele : ∑ d ∈ Finset.Ico 1 H, ((d : ℝ) ^ (1 - α) - ((d - 1 : ℕ) : ℝ) ^ (1 - α)) =
      ((H - 1 : ℕ) : ℝ) ^ (1 - α) := by
    have h : ∑ d ∈ Finset.Ico 1 H, ((d : ℝ) ^ (1 - α) - ((d - 1 : ℕ) : ℝ) ^ (1 - α)) =
        ∑ d ∈ Finset.Ico 0 (H - 1), (((d + 1 : ℕ) : ℝ) ^ (1 - α) - (d : ℝ) ^ (1 - α)) := by
      refine Finset.sum_nbij (fun d ↦ d - 1) ?_ ?_ ?_ ?_
      · intro d hd; rw [Finset.mem_Ico] at hd ⊢; omega
      · intro a ha b hb hab; dsimp only at hab; rw [Finset.mem_coe, Finset.mem_Ico] at ha hb; omega
      · intro k hk
        rw [Finset.mem_coe, Finset.mem_Ico] at hk
        exact ⟨k + 1, by rw [Finset.mem_coe, Finset.mem_Ico]; omega, by dsimp only; omega⟩
      · intro d hd
        rw [Finset.mem_Ico] at hd
        have : d - 1 + 1 = d := by omega
        rw [this]
    rw [h, sum_Ico_sub_eq 0 (H - 1) (Nat.zero_le _) (fun d ↦ (d : ℝ) ^ (1 - α))]
    simp [Real.zero_rpow (by linarith : 1 - α ≠ 0)]
  have hsum : (1 - α) * ∑ d ∈ Finset.Ico 1 H, (d : ℝ) ^ (-α) ≤ (H : ℝ) ^ (1 - α) := by
    calc (1 - α) * ∑ d ∈ Finset.Ico 1 H, (d : ℝ) ^ (-α)
        = ∑ d ∈ Finset.Ico 1 H, (1 - α) * (d : ℝ) ^ (-α) := Finset.mul_sum _ _ _
      _ ≤ ∑ d ∈ Finset.Ico 1 H, ((d : ℝ) ^ (1 - α) - ((d - 1 : ℕ) : ℝ) ^ (1 - α)) :=
          Finset.sum_le_sum hstep
      _ = ((H - 1 : ℕ) : ℝ) ^ (1 - α) := htele
      _ ≤ (H : ℝ) ^ (1 - α) :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.sub_le H 1) (by linarith)
  have hsum_nonneg : 0 ≤ ∑ d ∈ Finset.Ico 1 H, (d : ℝ) ^ (-α) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  nlinarith

private lemma vdc_shift_deriv_bounds {k M N d : ℕ} (hMd : M < N - d) (hd : 1 ≤ d)
    {g : ℝ → ℝ} {lam R : ℝ} (hlam : 0 < lam)
    (hg_diff : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), ContDiffAt ℝ (k + 1) g x)
    (hg_bd : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ),
      lam ≤ iteratedDeriv (k + 1) g x ∧ iteratedDeriv (k + 1) g x ≤ R * lam) :
    (∀ x ∈ Set.Icc (M : ℝ) ((N - d : ℕ) : ℝ), ContDiffAt ℝ k (fun u ↦ g (u + (d : ℝ)) - g u) x) ∧
    (∀ x ∈ Set.Icc (M : ℝ) ((N - d : ℕ) : ℝ),
      (d : ℝ) * lam ≤ |iteratedDeriv k (fun u ↦ g (u + (d : ℝ)) - g u) x| ∧
      |iteratedDeriv k (fun u ↦ g (u + (d : ℝ)) - g u) x| ≤ R * ((d : ℝ) * lam)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hsub_eq : ((N - d : ℕ) : ℝ) + (d : ℝ) = (N : ℝ) := by
    have : N - d + d = N := by omega
    exact_mod_cast this
  have hIcc_sub : ∀ x ∈ Set.Icc (M : ℝ) ((N - d : ℕ) : ℝ),
      Set.Icc x (x + (d : ℝ)) ⊆ Set.Icc (M : ℝ) (N : ℝ) := by
    intro x hx u hu
    exact ⟨by linarith [hx.1, hu.1], by linarith [hx.2, hu.2, hsub_eq]⟩
  have hdiff_shift : ∀ x ∈ Set.Icc (M : ℝ) ((N - d : ℕ) : ℝ),
      ContDiffAt ℝ k (fun u ↦ g (u + (d : ℝ))) x ∧ ContDiffAt ℝ k g x := by
    intro x hx
    have hx1 : x ∈ Set.Icc (M : ℝ) (N : ℝ) := hIcc_sub x hx ⟨le_refl _, by linarith⟩
    have hx2 : x + (d : ℝ) ∈ Set.Icc (M : ℝ) (N : ℝ) := hIcc_sub x hx ⟨by linarith, le_refl _⟩
    have h1 : ContDiffAt ℝ k (fun u ↦ g (u + (d : ℝ))) x :=
      ((hg_diff (x + (d : ℝ)) hx2).comp x (contDiffAt_id.add contDiffAt_const)).of_le
        (by exact_mod_cast Nat.le_succ k)
    have h2 : ContDiffAt ℝ k g x := (hg_diff x hx1).of_le (by exact_mod_cast Nat.le_succ k)
    exact ⟨h1, h2⟩
  refine ⟨fun x hx ↦ (hdiff_shift x hx).1.sub (hdiff_shift x hx).2, ?_⟩
  intro x hx
  have hsub := hIcc_sub x hx
  have ⟨h1, h2⟩ := hdiff_shift x hx
  have hid : iteratedDeriv k (fun u ↦ g (u + (d : ℝ)) - g u) x =
      iteratedDeriv k g (x + (d : ℝ)) - iteratedDeriv k g x := by
    have h := iteratedDeriv_sub h1 h2
    rw [iteratedDeriv_comp_add_const] at h
    exact h
  have hderiv_k : ∀ u ∈ Set.Icc x (x + (d : ℝ)),
      HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g u) u :=
    fun u hu ↦ hasDerivAt_iteratedDeriv_of_contDiffAt k (hg_diff u (hsub hu))
  have hcont_k : ContinuousOn (iteratedDeriv k g) (Set.Icc x (x + (d : ℝ))) :=
    fun u hu ↦ (hderiv_k u hu).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (iteratedDeriv k g)
    (iteratedDeriv (k + 1) g) (by linarith : x < x + (d : ℝ)) hcont_k
    (fun u hu ↦ hderiv_k u ⟨le_of_lt hu.1, le_of_lt hu.2⟩)
  have hval : iteratedDeriv k (fun u ↦ g (u + (d : ℝ)) - g u) x =
      (d : ℝ) * iteratedDeriv (k + 1) g ξ := by
    rw [hid]
    have hden : x + (d : ℝ) - x = (d : ℝ) := by ring
    rw [hden, eq_div_iff (ne_of_gt hd_pos)] at hξ_eq
    linarith
  have hξ_bd := hg_bd ξ (hsub ⟨le_of_lt hξ.1, le_of_lt hξ.2⟩)
  rw [hval, abs_of_pos (mul_pos hd_pos (lt_of_lt_of_le hlam hξ_bd.1))]
  exact ⟨mul_le_mul_of_nonneg_left hξ_bd.1 (le_of_lt hd_pos), by nlinarith [hξ_bd.2]⟩

private lemma vdc_kth_deriv_pos_step {k : ℕ} (hk : 2 ≤ k) {C : ℝ} (hC1 : 1 ≤ C)
    (hC_bd : ∀ (M N : ℕ) (f : ℝ → ℝ) (lam R : ℝ),
      M ≤ N → 0 < lam → 1 ≤ R →
      (∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), ContDiffAt ℝ k f x) →
      (∀ x ∈ Set.Icc (M : ℝ) (N : ℝ),
        lam ≤ |iteratedDeriv k f x| ∧ |iteratedDeriv k f x| ≤ R * lam) →
      ‖∑ n ∈ Finset.Ioc M N, exp2piI (f (n : ℝ))‖ ≤
        C * R * (((N - M : ℕ) : ℝ) * lam ^ ((1 : ℝ) / ((2 : ℝ) ^ k - 2)) +
          ((N - M : ℕ) : ℝ) ^ (1 - (2 : ℝ) / (2 : ℝ) ^ (k - 1)) *
            lam ^ (-((1 : ℝ) / ((2 : ℝ) ^ k - 2)))))
    {M N : ℕ} {g : ℝ → ℝ} {lam R : ℝ}
    (hMN : M ≤ N) (hlt : M < N) (hlam : 0 < lam) (hR : 1 ≤ R)
    (hH1 : 1 ≤ lam ^ (-(1 : ℝ) / ((2 : ℝ) ^ k - 1)))
    (hHL : lam ^ (-(1 : ℝ) / ((2 : ℝ) ^ k - 1)) ≤ ((N - M : ℕ) : ℝ))
    (hg_diff : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), ContDiffAt ℝ (k + 1) g x)
    (hg_bd : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ),
      lam ≤ iteratedDeriv (k + 1) g x ∧ iteratedDeriv (k + 1) g x ≤ R * lam) :
    ‖∑ n ∈ Finset.Ioc M N, exp2piI (g (n : ℝ))‖ ≤
      5 * C * R * (((N - M : ℕ) : ℝ) * lam ^ ((1 : ℝ) / (2 * ((2 : ℝ) ^ k - 1))) +
        ((N - M : ℕ) : ℝ) ^ (1 - (2 : ℝ) / (2 : ℝ) ^ k) *
          lam ^ (-((1 : ℝ) / (2 * ((2 : ℝ) ^ k - 1))))) := by
  set L : ℝ := ((N - M : ℕ) : ℝ) with hL_def
  have hL_pos : 0 < L := by rw [hL_def]; exact_mod_cast (by omega : 0 < N - M)
  set K : ℝ := (2 : ℝ) ^ k with hK_def
  have hK_ge : 4 ≤ K := by
    rw [hK_def]
    have : (2 : ℕ) ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    exact_mod_cast this
  have hK_pos : 0 < K := by linarith
  have hK2_pos : 0 < K - 2 := by linarith
  have hK1_pos : 0 < K - 1 := by linarith
  have hKprev_eq : (2 : ℝ) ^ (k - 1) = K / 2 := by
    have hk1 : k = (k - 1) + 1 := by omega
    rw [hK_def]
    conv_rhs => rw [hk1, pow_succ]
    ring
  set α : ℝ := 1 / (K - 2) with hα_def
  set β : ℝ := 1 - 2 / (K / 2) with hβ_def
  set α' : ℝ := 1 / (2 * (K - 1)) with hα'_def
  set β' : ℝ := 1 - 2 / K with hβ'_def
  have hα_pos : 0 < α := by rw [hα_def]; positivity
  have hα_le : α ≤ 1 / 2 := by
    rw [hα_def, div_le_div_iff₀ hK2_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hβ_nonneg : 0 ≤ β := by
    rw [hβ_def, sub_nonneg, div_le_one (by linarith)]
    linarith
  set H_real : ℝ := lam ^ (-(1 : ℝ) / (K - 1)) with hHreal_def
  have hHreal_pos : 0 < H_real := Real.rpow_pos_of_pos hlam _
  set H : ℕ := Nat.floor H_real with hH_def
  have hH_ge1 : 1 ≤ H := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have := Nat.lt_floor_add_one H_real
    rw [← hH_def, h0] at this
    simp at this
    linarith)
  have hH_le_real : (H : ℝ) ≤ H_real := Nat.floor_le (le_of_lt hHreal_pos)
  have hH_ge_half : H_real / 2 ≤ (H : ℝ) := by
    have hlt1 : H_real < (H : ℝ) + 1 := Nat.lt_floor_add_one H_real
    have hH1R : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_ge1
    linarith
  have hH_le_L : (H : ℝ) ≤ L := le_trans hH_le_real hHL
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  -- Apply van der Corput A-process
  have hvdc_A := van_der_corput_ineq hMN hH_ge1 (fun n ↦ exp2piI (g (n : ℝ)))
    (fun _ ↦ norm_exp2piI _)
  -- Apply induction hypothesis to each shift `d ∈ Ico 1 H`
  have hSd_bd : ∀ d ∈ Finset.Ico 1 H,
      ‖∑ n ∈ Finset.Ioc M (N - d),
        exp2piI (g ((n + d : ℕ) : ℝ)) * starRingEnd ℂ (exp2piI (g (n : ℝ)))‖ ≤
      C * R * (L * ((d : ℝ) * lam) ^ α + L ^ β * ((d : ℝ) * lam) ^ (-α)) := by
    intro d hd
    rw [Finset.mem_Ico] at hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    by_cases hMd : N - d ≤ M
    · have hemp : Finset.Ioc M (N - d) = ∅ := Finset.Ioc_eq_empty_of_le hMd
      rw [hemp, Finset.sum_empty, norm_zero]
      positivity
    push Not at hMd
    let gd : ℝ → ℝ := fun x ↦ g (x + (d : ℝ)) - g x
    have hcongr : ∑ n ∈ Finset.Ioc M (N - d),
        exp2piI (g ((n + d : ℕ) : ℝ)) * starRingEnd ℂ (exp2piI (g (n : ℝ))) =
        ∑ n ∈ Finset.Ioc M (N - d), exp2piI (gd (n : ℝ)) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [gd, Nat.cast_add]
      exact (exp2piI_sub _ _).symm
    rw [hcongr]
    obtain ⟨hgd_diff, hgd_bd⟩ := vdc_shift_deriv_bounds hMd hd.1 hlam hg_diff hg_bd
    have hih_d := hC_bd M (N - d) gd ((d : ℝ) * lam) R (le_of_lt hMd)
      (mul_pos hd_pos hlam) hR hgd_diff hgd_bd
    have hlen_d : ((N - d - M : ℕ) : ℝ) ≤ L := by
      rw [hL_def]
      exact_mod_cast (by omega : N - d - M ≤ N - M)
    rw [hKprev_eq] at hih_d
    refine le_trans hih_d ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right hlen_d (by positivity)
    · exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) hlen_d hβ_nonneg) (by positivity)
  -- Sum `hSd_bd` over `d ∈ Ico 1 H`
  have hsum_d1 : ∑ d ∈ Finset.Ico 1 H, ((d : ℝ) * lam) ^ α ≤
      (H : ℝ) * (H_real * lam) ^ α := by
    calc ∑ d ∈ Finset.Ico 1 H, ((d : ℝ) * lam) ^ α
        ≤ ∑ _d ∈ Finset.Ico 1 H, (H_real * lam) ^ α := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          rw [Finset.mem_Ico] at hd
          have hd_le : (d : ℝ) ≤ H_real := le_trans (by exact_mod_cast le_of_lt hd.2) hH_le_real
          exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right hd_le (le_of_lt hlam))
            (le_of_lt hα_pos)
      _ = ((H - 1 : ℕ) : ℝ) * (H_real * lam) ^ α := by simp
      _ ≤ (H : ℝ) * (H_real * lam) ^ α :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le H 1) (by positivity)
  have hsum_d2 : ∑ d ∈ Finset.Ico 1 H, ((d : ℝ) * lam) ^ (-α) ≤
      4 * (H : ℝ) * (H_real * lam) ^ (-α) := by
    have hfactor : ∑ d ∈ Finset.Ico 1 H, ((d : ℝ) * lam) ^ (-α) =
        (∑ d ∈ Finset.Ico 1 H, (d : ℝ) ^ (-α)) * lam ^ (-α) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ ↦ Real.mul_rpow (by positivity) (le_of_lt hlam)
    rw [hfactor]
    have hsum_neg := sum_rpow_neg_le hH_ge1 hα_pos hα_le
    have hH_rpow_split : (H : ℝ) ^ (1 - α) = (H : ℝ) * (H : ℝ) ^ (-α) := by
      rw [sub_eq_add_neg, Real.rpow_add hH_pos, Real.rpow_one]
    have hH_neg_le : (H : ℝ) ^ (-α) ≤ 2 * H_real ^ (-α) := by
      have h1 : (H : ℝ) ^ (-α) ≤ (H_real / 2) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hH_ge_half (by linarith)
      have h2 : (H_real / 2) ^ (-α) = 2 ^ α * H_real ^ (-α) := by
        rw [div_eq_mul_inv, Real.mul_rpow (le_of_lt hHreal_pos) (by positivity),
          Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          neg_neg, mul_comm]
      have h2α : (2 : ℝ) ^ α ≤ 2 := by
        conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h3 : (2 : ℝ) ^ α * H_real ^ (-α) ≤ 2 * H_real ^ (-α) :=
        mul_le_mul_of_nonneg_right h2α (by positivity)
      linarith
    have hprod_eq : H_real ^ (-α) * lam ^ (-α) = (H_real * lam) ^ (-α) :=
      (Real.mul_rpow (le_of_lt hHreal_pos) (le_of_lt hlam)).symm
    calc (∑ d ∈ Finset.Ico 1 H, (d : ℝ) ^ (-α)) * lam ^ (-α)
        ≤ (2 * (H : ℝ) ^ (1 - α)) * lam ^ (-α) :=
          mul_le_mul_of_nonneg_right hsum_neg (by positivity)
      _ = 2 * (H : ℝ) * ((H : ℝ) ^ (-α) * lam ^ (-α)) := by rw [hH_rpow_split]; ring
      _ ≤ 2 * (H : ℝ) * ((2 * H_real ^ (-α)) * lam ^ (-α)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right hH_neg_le (by positivity)
      _ = 4 * (H : ℝ) * (H_real * lam) ^ (-α) := by rw [← hprod_eq]; ring
  -- Key exponent identities: `(H_real * lam) ^ α = lam ^ (1 / (K - 1))`
  have hHlam_pow : (H_real * lam) ^ α = lam ^ ((1 : ℝ) / (K - 1)) := by
    rw [hHreal_def]
    conv_lhs => arg 1; rhs; rw [← Real.rpow_one lam]
    rw [← Real.rpow_add hlam, ← Real.rpow_mul (le_of_lt hlam)]
    congr 1
    rw [hα_def]
    field_simp [ne_of_gt hK1_pos, ne_of_gt hK2_pos]
    ring
  have hHlam_neg_pow : (H_real * lam) ^ (-α) = lam ^ (-((1 : ℝ) / (K - 1))) := by
    rw [Real.rpow_neg (by positivity), hHlam_pow, ← Real.rpow_neg (le_of_lt hlam)]
  have hHinv : 1 / H_real = lam ^ ((1 : ℝ) / (K - 1)) := by
    rw [hHreal_def, one_div, ← Real.rpow_neg (le_of_lt hlam)]
    congr 1; ring
  have hL_ratio : (L + (H : ℝ)) / (H : ℝ) ≤ 2 * L / (H : ℝ) := by
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hH_pos)
  have hL_ratio_Hreal : 2 * L / (H : ℝ) * L ≤ 4 * L ^ 2 * lam ^ ((1 : ℝ) / (K - 1)) := by
    have h1 : 1 / (H : ℝ) ≤ 2 / H_real := by
      rw [div_le_div_iff₀ hH_pos hHreal_pos]; linarith
    calc 2 * L / (H : ℝ) * L = 2 * L ^ 2 * (1 / (H : ℝ)) := by ring
      _ ≤ 2 * L ^ 2 * (2 / H_real) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 4 * L ^ 2 * (1 / H_real) := by ring
      _ = 4 * L ^ 2 * lam ^ ((1 : ℝ) / (K - 1)) := by rw [hHinv]
  have hsum_Sd_total : ∑ d ∈ Finset.Ico 1 H,
      ‖∑ n ∈ Finset.Ioc M (N - d),
        exp2piI (g ((n + d : ℕ) : ℝ)) * starRingEnd ℂ (exp2piI (g (n : ℝ)))‖ ≤
      C * R * (H : ℝ) * (L * lam ^ ((1 : ℝ) / (K - 1)) +
        4 * L ^ β * lam ^ (-((1 : ℝ) / (K - 1)))) := by
    calc ∑ d ∈ Finset.Ico 1 H,
          ‖∑ n ∈ Finset.Ioc M (N - d),
            exp2piI (g ((n + d : ℕ) : ℝ)) * starRingEnd ℂ (exp2piI (g (n : ℝ)))‖
        ≤ ∑ d ∈ Finset.Ico 1 H,
            (C * R * (L * ((d : ℝ) * lam) ^ α + L ^ β * ((d : ℝ) * lam) ^ (-α))) :=
          Finset.sum_le_sum hSd_bd
      _ = C * R * (L * (∑ d ∈ Finset.Ico 1 H, ((d : ℝ) * lam) ^ α) +
            L ^ β * (∑ d ∈ Finset.Ico 1 H, ((d : ℝ) * lam) ^ (-α))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ C * R * (L * ((H : ℝ) * (H_real * lam) ^ α) +
            L ^ β * (4 * (H : ℝ) * (H_real * lam) ^ (-α))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hsum_d1 (le_of_lt hL_pos)
          · exact mul_le_mul_of_nonneg_left hsum_d2 (by positivity)
      _ = C * R * (H : ℝ) * (L * lam ^ ((1 : ℝ) / (K - 1)) +
            4 * L ^ β * lam ^ (-((1 : ℝ) / (K - 1)))) := by
          rw [hHlam_pow, hHlam_neg_pow]; ring
  have hL_sq_beta : L * L ^ β = (L ^ β') ^ 2 := by
    rw [← Real.rpow_natCast (L ^ β') 2, ← Real.rpow_mul (le_of_lt hL_pos)]
    conv_lhs => lhs; rw [← Real.rpow_one L]
    rw [← Real.rpow_add hL_pos]
    congr 1
    rw [hβ_def, hβ'_def]
    field_simp [ne_of_gt hK_pos]
    ring
  have hlam_sq1 : lam ^ ((1 : ℝ) / (K - 1)) = (lam ^ α') ^ 2 := by
    rw [← Real.rpow_natCast (lam ^ α') 2, ← Real.rpow_mul (le_of_lt hlam)]
    congr 1; rw [hα'_def]; push_cast; field_simp [ne_of_gt hK1_pos]
  have hlam_sq2 : lam ^ (-((1 : ℝ) / (K - 1))) = (lam ^ (-α')) ^ 2 := by
    rw [← Real.rpow_natCast (lam ^ (-α')) 2, ← Real.rpow_mul (le_of_lt hlam)]
    congr 1; rw [hα'_def]; push_cast; field_simp [ne_of_gt hK1_pos]
  have hsq_bound : ‖∑ n ∈ Finset.Ioc M N, exp2piI (g (n : ℝ))‖ ^ 2 ≤
      (5 * C * R * (L * lam ^ α' + L ^ β' * lam ^ (-α'))) ^ 2 := by
    have hv1 : ‖∑ n ∈ Finset.Ioc M N, exp2piI (g (n : ℝ))‖ ^ 2 ≤
        2 * L / (H : ℝ) * (L + 2 * (C * R * (H : ℝ) *
          (L * lam ^ ((1 : ℝ) / (K - 1)) + 4 * L ^ β * lam ^ (-((1 : ℝ) / (K - 1)))))) := by
      refine le_trans hvdc_A ?_
      apply mul_le_mul hL_ratio
      · linarith
      · positivity
      · positivity
    have hv2 : 2 * L / (H : ℝ) * (L + 2 * (C * R * (H : ℝ) *
          (L * lam ^ ((1 : ℝ) / (K - 1)) + 4 * L ^ β * lam ^ (-((1 : ℝ) / (K - 1)))))) =
        2 * L / (H : ℝ) * L + 4 * C * R * L ^ 2 * lam ^ ((1 : ℝ) / (K - 1)) +
          16 * C * R * (L * L ^ β) * lam ^ (-((1 : ℝ) / (K - 1))) := by
      field_simp [ne_of_gt hH_pos]; ring
    rw [hv2, hL_sq_beta, hlam_sq1, hlam_sq2] at hv1
    have hterm1 : 2 * L / (H : ℝ) * L ≤ 4 * L ^ 2 * (lam ^ α') ^ 2 := by
      rwa [← hlam_sq1]
    have hCR : 1 ≤ C * R := one_le_mul_of_one_le_of_one_le hC1 hR
    have hX_nonneg : 0 ≤ L * lam ^ α' :=
      mul_nonneg (le_of_lt hL_pos) (Real.rpow_nonneg (le_of_lt hlam) _)
    have hY_nonneg : 0 ≤ L ^ β' * lam ^ (-α') :=
      mul_nonneg (Real.rpow_nonneg (le_of_lt hL_pos) _) (Real.rpow_nonneg (le_of_lt hlam) _)
    set X : ℝ := L * lam ^ α'
    set Y : ℝ := L ^ β' * lam ^ (-α')
    have hX1 : 4 * L ^ 2 * (lam ^ α') ^ 2 = 4 * X ^ 2 := by simp only [X]; ring
    have hX2 : 4 * C * R * L ^ 2 * (lam ^ α') ^ 2 = 4 * C * R * X ^ 2 := by simp only [X]; ring
    have hY2 : 16 * C * R * (L ^ β') ^ 2 * (lam ^ (-α')) ^ 2 = 16 * C * R * Y ^ 2 := by
      simp only [Y]; ring
    rw [hX2, hY2] at hv1
    rw [hX1] at hterm1
    have h20 : (4 + 4 * C * R) * X ^ 2 + 16 * C * R * Y ^ 2 ≤
        25 * (C * R) ^ 2 * (X + Y) ^ 2 := by
      have h1 : 4 + 4 * C * R ≤ 25 * (C * R) ^ 2 := by nlinarith only [hCR]
      have h2 : 16 * C * R ≤ 25 * (C * R) ^ 2 := by nlinarith only [hCR]
      have hXY : X ^ 2 + Y ^ 2 ≤ (X + Y) ^ 2 := by nlinarith only [hX_nonneg, hY_nonneg]
      nlinarith only [h1, h2, hXY, hCR, sq_nonneg X, sq_nonneg Y]
    have h5sq : (5 * C * R * (X + Y)) ^ 2 = 25 * (C * R) ^ 2 * (X + Y) ^ 2 := by ring
    rw [h5sq]
    linarith only [hv1, hterm1, h20]
  have hrhs_nonneg : 0 ≤ 5 * C * R * (L * lam ^ α' + L ^ β' * lam ^ (-α')) :=
    mul_nonneg (by positivity)
      (add_nonneg (mul_nonneg (le_of_lt hL_pos) (Real.rpow_nonneg (le_of_lt hlam) _))
        (mul_nonneg (Real.rpow_nonneg (le_of_lt hL_pos) _) (Real.rpow_nonneg (le_of_lt hlam) _)))
  exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) hrhs_nonneg hsq_bound

private lemma vdc_kth_deriv_aux (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M N : ℕ) (f : ℝ → ℝ) (lam R : ℝ),
      M ≤ N → 0 < lam → 1 ≤ R →
      (∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), ContDiffAt ℝ k f x) →
      (∀ x ∈ Set.Icc (M : ℝ) (N : ℝ),
        lam ≤ |iteratedDeriv k f x| ∧ |iteratedDeriv k f x| ≤ R * lam) →
      ‖∑ n ∈ Finset.Ioc M N, exp2piI (f (n : ℝ))‖ ≤
        C * R * (((N - M : ℕ) : ℝ) * lam ^ ((1 : ℝ) / ((2 : ℝ) ^ k - 2)) +
          ((N - M : ℕ) : ℝ) ^ (1 - (2 : ℝ) / (2 : ℝ) ^ (k - 1)) *
            lam ^ (-((1 : ℝ) / ((2 : ℝ) ^ k - 2)))) := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨16, by norm_num, ?_⟩
    intro M N f lam R hMN hlam hR hdiff hbd
    have h2 := vdc_2nd_deriv hMN f hlam hR hdiff hbd
    have hexp1 : (1 : ℝ) / ((2 : ℝ) ^ (2 : ℕ) - 2) = 1 / 2 := by norm_num
    have hexp2 : (1 : ℝ) - (2 : ℝ) / (2 : ℝ) ^ ((2 : ℕ) - 1) = 0 := by norm_num
    rw [hexp1, hexp2, Real.rpow_zero, one_mul, ← Real.sqrt_eq_rpow,
      Real.rpow_neg (le_of_lt hlam), ← Real.sqrt_eq_rpow, ← one_div]
    exact h2
  | succ k hk ih =>
    obtain ⟨C, hC1, hC_bd⟩ := ih
    refine ⟨5 * C, by linarith, ?_⟩
    intro M N f lam R hMN hlam hR hdiff hbd
    by_cases heq : M = N
    · subst heq
      simp only [Finset.Ioc_eq_empty_of_le (le_refl M), Finset.sum_empty, norm_zero]
      positivity
    have hlt : M < N := by omega
    set L : ℝ := ((N - M : ℕ) : ℝ) with hL_def
    have hL1 : 1 ≤ L := by rw [hL_def]; exact_mod_cast (by omega : 1 ≤ N - M)
    have hL_pos : 0 < L := by linarith
    set K : ℝ := (2 : ℝ) ^ k with hK_def
    have hK_ge : 4 ≤ K := by
      rw [hK_def]
      have : (2 : ℕ) ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      exact_mod_cast this
    have hK_pos : 0 < K := by linarith
    have hK1_pos : 0 < K - 1 := by linarith
    have h2K2_eq : (2 : ℝ) ^ (k + 1) - 2 = 2 * (K - 1) := by
      rw [pow_succ]; ring
    set α' : ℝ := 1 / (2 * (K - 1)) with hα'_def
    set β' : ℝ := 1 - 2 / K with hβ'_def
    have htarget_rw :
        L * lam ^ ((1 : ℝ) / ((2 : ℝ) ^ (k + 1) - 2)) +
          L ^ (1 - (2 : ℝ) / (2 : ℝ) ^ (k + 1 - 1)) *
            lam ^ (-((1 : ℝ) / ((2 : ℝ) ^ (k + 1) - 2))) =
        L * lam ^ α' + L ^ β' * lam ^ (-α') := by
      rw [h2K2_eq, Nat.add_sub_cancel]
    rw [htarget_rw]
    have htriv_S : ‖∑ n ∈ Finset.Ioc M N, exp2piI (f (n : ℝ))‖ ≤ L := by
      calc ‖∑ n ∈ Finset.Ioc M N, exp2piI (f (n : ℝ))‖
          ≤ ∑ n ∈ Finset.Ioc M N, ‖exp2piI (f (n : ℝ))‖ := norm_sum_le _ _
        _ = L := by simp [norm_exp2piI, hL_def]
    set H_real : ℝ := lam ^ (-(1 : ℝ) / (K - 1)) with hHreal_def
    -- Edge case 1: `H_real < 1` (so `lam > 1`)
    by_cases hH1 : H_real < 1
    · have hlam_gt1 : 1 ≤ lam := by
        by_contra hlt1
        push Not at hlt1
        have hge1 : 1 ≤ lam ^ (-(1 : ℝ) / (K - 1)) := by
          have hneg_exp : -(1 : ℝ) / (K - 1) ≤ 0 := by
            rw [neg_div]; exact neg_nonpos.mpr (by positivity)
          have h1 := Real.rpow_le_rpow_of_nonpos hlam (le_of_lt hlt1) hneg_exp
          rwa [Real.one_rpow] at h1
        linarith
      have hpow_ge1 : 1 ≤ lam ^ α' := Real.one_le_rpow hlam_gt1 (by positivity)
      have hL_le : L ≤ L * lam ^ α' := le_mul_of_one_le_right (le_of_lt hL_pos) hpow_ge1
      have h2_nonneg : 0 ≤ L ^ β' * lam ^ (-α') := by positivity
      have h5CR : 1 ≤ 5 * C * R := by nlinarith
      nlinarith
    push Not at hH1
    -- Edge case 2: `L < H_real`
    by_cases hHL : L < H_real
    · have hsqrt_H : H_real ^ ((1 : ℝ) / 2) = lam ^ (-α') := by
        rw [hHreal_def, ← Real.rpow_mul (le_of_lt hlam)]
        congr 1
        rw [hα'_def]
        field_simp [ne_of_gt hK1_pos]
      have hLhalf_le : L ^ ((1 : ℝ) / 2) ≤ lam ^ (-α') := by
        rw [← hsqrt_H]
        exact Real.rpow_le_rpow (le_of_lt hL_pos) (le_of_lt hHL) (by norm_num)
      have hexp_ge1 : 1 ≤ β' + 1 / 2 := by
        rw [hβ'_def]
        have h2K : 2 / K ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hK_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        linarith
      have hL_le : L ≤ L ^ β' * lam ^ (-α') := by
        calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
          _ ≤ L ^ (β' + 1 / 2) := Real.rpow_le_rpow_of_exponent_le hL1 hexp_ge1
          _ = L ^ β' * L ^ ((1 : ℝ) / 2) := Real.rpow_add hL_pos _ _
          _ ≤ L ^ β' * lam ^ (-α') := mul_le_mul_of_nonneg_left hLhalf_le (by positivity)
      have h1_nonneg : 0 ≤ L * lam ^ α' := by positivity
      have h5CR : 1 ≤ 5 * C * R := by nlinarith
      nlinarith
    push Not at hHL
    -- Main interior case: `1 ≤ H_real ≤ L`
    -- First reduce to positive `(k + 1)`-th derivative via `constant_sign_on_Icc`
    suffices hpos_case : ∀ (g : ℝ → ℝ),
        (∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), ContDiffAt ℝ (k + 1) g x) →
        (∀ x ∈ Set.Icc (M : ℝ) (N : ℝ),
          lam ≤ iteratedDeriv (k + 1) g x ∧ iteratedDeriv (k + 1) g x ≤ R * lam) →
        ‖∑ n ∈ Finset.Ioc M N, exp2piI (g (n : ℝ))‖ ≤
          5 * C * R * (L * lam ^ α' + L ^ β' * lam ^ (-α')) by
      have hcont : ContinuousOn (iteratedDeriv (k + 1) f) (Set.Icc (M : ℝ) (N : ℝ)) :=
        fun x hx ↦ (continuousAt_iteratedDeriv_of_contDiffAt (hdiff x hx)).continuousWithinAt
      rcases constant_sign_on_Icc (Nat.cast_le.mpr hMN) hcont hlam (fun x hx ↦ (hbd x hx).1) with
        hpos | hneg
      · refine hpos_case f hdiff fun x hx ↦ ⟨hpos x hx, ?_⟩
        have := (hbd x hx).2
        rwa [abs_of_pos (lt_of_lt_of_le hlam (hpos x hx))] at this
      · have hconj : ‖∑ n ∈ Finset.Ioc M N, exp2piI (f (n : ℝ))‖ =
            ‖∑ n ∈ Finset.Ioc M N, exp2piI ((-f) (n : ℝ))‖ := by
          have h1 : ∑ n ∈ Finset.Ioc M N, exp2piI ((-f) (n : ℝ)) =
              starRingEnd ℂ (∑ n ∈ Finset.Ioc M N, exp2piI (f (n : ℝ))) := by
            rw [map_sum]
            exact Finset.sum_congr rfl fun n _ ↦ exp2piI_neg (f (n : ℝ))
          rw [h1, Complex.norm_conj]
        rw [hconj]
        refine hpos_case (-f) (fun x hx ↦ (hdiff x hx).neg) fun x hx ↦ ?_
        rw [iteratedDeriv_neg]
        refine ⟨hneg x hx, ?_⟩
        have := (hbd x hx).2
        rwa [← abs_neg, abs_of_pos (lt_of_lt_of_le hlam (hneg x hx))] at this
    intro g hg_diff hg_bd
    exact vdc_kth_deriv_pos_step hk hC1 hC_bd hMN hlt hlam hR hH1 hHL hg_diff hg_bd

/-- Elementary Weyl–van der Corput `k`-th derivative test for `k ≥ 2`, proved by
induction on `k` via the Weyl A-process Cauchy–Schwarz step and the `k = 2` base case. -/
theorem vdc_kth_deriv (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M N : ℕ) (f : ℝ → ℝ) (lam R : ℝ),
      M ≤ N → 0 < lam → 1 ≤ R →
      (∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), ContDiffAt ℝ k f x) →
      (∀ x ∈ Set.Icc (M : ℝ) (N : ℝ),
        lam ≤ |iteratedDeriv k f x| ∧ |iteratedDeriv k f x| ≤ R * lam) →
      ‖∑ n ∈ Finset.Ioc M N, exp2piI (f (n : ℝ))‖ ≤
        C * R * (((N - M : ℕ) : ℝ) * lam ^ ((1 : ℝ) / ((2 : ℝ) ^ k - 2)) +
          ((N - M : ℕ) : ℝ) ^ (1 - (2 : ℝ) / (2 : ℝ) ^ (k - 1)) *
            lam ^ (-((1 : ℝ) / ((2 : ℝ) ^ k - 2)))) := by
  obtain ⟨C, hC1, hC_bd⟩ := vdc_kth_deriv_aux k hk
  exact ⟨C, by linarith, hC_bd⟩

/-
## Section 7: Polynomial-range power saving (`zeta_poly_power_saving`)
-/

private lemma iteratedDeriv_log (k : ℕ) (hk : 1 ≤ k) {x : ℝ} (hx : x ≠ 0) :
    iteratedDeriv k Real.log x =
      (-1 : ℝ) ^ (k - 1) * ((Nat.factorial (k - 1) : ℕ) : ℝ) / x ^ k := by
  induction k, hk using Nat.le_induction generalizing x with
  | base =>
    simp only [iteratedDeriv_one, Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one,
      mul_one, pow_one, one_div]
    exact (Real.hasDerivAt_log hx).deriv
  | succ m hm ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv m Real.log =ᶠ[nhds x]
        (fun u : ℝ ↦ (-1 : ℝ) ^ (m - 1) * ((Nat.factorial (m - 1) : ℕ) : ℝ) / u ^ m) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with u hu
      exact ih hu
    rw [heq.deriv_eq]
    have hpow : HasDerivAt (fun u : ℝ ↦ (u ^ m)⁻¹) (-(m : ℝ) * x ^ (m - 1) / (x ^ m) ^ 2) x := by
      have h1 : HasDerivAt (fun u : ℝ ↦ u ^ m) ((m : ℝ) * x ^ (m - 1)) x := hasDerivAt_pow m x
      have h2 := h1.inv (pow_ne_zero m hx)
      refine h2.congr_deriv ?_
      ring
    have hconst := hpow.const_mul ((-1 : ℝ) ^ (m - 1) * ((Nat.factorial (m - 1) : ℕ) : ℝ))
    have hfn : (fun u : ℝ ↦ (-1 : ℝ) ^ (m - 1) * ((Nat.factorial (m - 1) : ℕ) : ℝ) / u ^ m) =
        (fun u : ℝ ↦ (-1 : ℝ) ^ (m - 1) * ((Nat.factorial (m - 1) : ℕ) : ℝ) * (u ^ m)⁻¹) := by
      ext u; rw [div_eq_mul_inv]
    rw [hfn, hconst.deriv]
    have hm1 : m = (m - 1) + 1 := by omega
    have hfac : (Nat.factorial m : ℝ) = (m : ℝ) * (Nat.factorial (m - 1) : ℝ) := by
      have hm1R : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast hm1
      conv_lhs => rw [hm1, Nat.factorial_succ]
      push_cast
      rw [hm1R]
    simp only [Nat.add_sub_cancel]
    rw [hfac]
    have hpow_simp : x ^ (m - 1) / (x ^ m) ^ 2 = 1 / x ^ (m + 1) := by
      have h1 : x ^ (m + 1) * x ^ (m - 1) = (x ^ m) ^ 2 := by
        rw [← pow_add, ← pow_mul]
        congr 1; omega
      field_simp [pow_ne_zero m hx, pow_ne_zero (m + 1) hx]
      linarith
    have hsign : (-1 : ℝ) ^ m = (-1 : ℝ) ^ (m - 1) * (-1) := by
      conv_lhs => rw [hm1, pow_succ]
    rw [hsign]
    have hx_ne : x ^ m ≠ 0 := pow_ne_zero m hx
    have hx1_ne : x ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hx
    calc (-1 : ℝ) ^ (m - 1) * (Nat.factorial (m - 1) : ℝ) * (-(m : ℝ) * x ^ (m - 1) / (x ^ m) ^ 2)
        = (-1 : ℝ) ^ (m - 1) * (-1) * ((m : ℝ) * (Nat.factorial (m - 1) : ℝ)) *
            (x ^ (m - 1) / (x ^ m) ^ 2) := by ring
      _ = (-1 : ℝ) ^ (m - 1) * (-1) * ((m : ℝ) * (Nat.factorial (m - 1) : ℝ)) *
            (1 / x ^ (m + 1)) := by rw [hpow_simp]
      _ = _ := by ring

private lemma exists_interval_cover (K : ℕ) (hK : 2 ≤ K) {A t_abs : ℝ} (hA : 1 ≤ A)
    (ht_lo : A ^ ((1 : ℝ) / 2) ≤ t_abs) (ht_hi : t_abs ≤ A ^ K) :
    ∃ k ∈ Finset.Icc 2 (K + 1),
      A ^ ((k : ℝ) - 3 / 2) ≤ t_abs ∧ t_abs ≤ A ^ ((k : ℝ) - 1 / 2) := by
  induction K, hK using Nat.le_induction with
  | base =>
    by_cases h1 : t_abs ≤ A ^ ((3 : ℝ) / 2)
    · refine ⟨2, by simp, ?_, ?_⟩
      · rw [show ((2 : ℕ) : ℝ) - 3 / 2 = 1 / 2 by norm_num]; exact ht_lo
      · rw [show ((2 : ℕ) : ℝ) - 1 / 2 = 3 / 2 by norm_num]; exact h1
    · push Not at h1
      refine ⟨3, by simp, ?_, ?_⟩
      · rw [show ((3 : ℕ) : ℝ) - 3 / 2 = 3 / 2 by norm_num]; exact le_of_lt h1
      · have hle : A ^ (2 : ℕ) ≤ A ^ ((3 : ℝ) - 1 / 2) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
        exact le_trans ht_hi hle
  | succ m hm ih =>
    by_cases hle : t_abs ≤ A ^ m
    · obtain ⟨k, hk, h1, h2⟩ := ih hle
      exact ⟨k, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
        le_trans (Finset.mem_Icc.mp hk).2 (Nat.le_succ _)⟩, h1, h2⟩
    · push Not at hle
      by_cases hmid : t_abs ≤ A ^ ((m : ℝ) + 1 / 2)
      · refine ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
        · have h1 : A ^ (((m + 1 : ℕ) : ℝ) - 3 / 2) ≤ A ^ m := by
            rw [← Real.rpow_natCast]
            apply Real.rpow_le_rpow_of_exponent_le hA
            push_cast; linarith
          exact le_trans h1 (le_of_lt hle)
        · have heq : ((m + 1 : ℕ) : ℝ) - 1 / 2 = (m : ℝ) + 1 / 2 := by push_cast; ring
          rw [heq]; exact hmid
      · push Not at hmid
        refine ⟨m + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
        · have heq : ((m + 2 : ℕ) : ℝ) - 3 / 2 = (m : ℝ) + 1 / 2 := by push_cast; ring
          rw [heq]; exact le_of_lt hmid
        · have h1 : A ^ (m + 1) ≤ A ^ (((m + 2 : ℕ) : ℝ) - 1 / 2) := by
            rw [← Real.rpow_natCast]
            apply Real.rpow_le_rpow_of_exponent_le hA
            push_cast; linarith
          exact le_trans ht_hi h1

private lemma zeta_poly_power_saving_for_k (k : ℕ) (hk : 2 ≤ k) :
    ∃ B : ℝ, 0 < B ∧ ∀ (A M N : ℕ) (t : ℝ),
      4 ≤ A → A ≤ M → M ≤ N → N ≤ 2 * A →
      (A : ℝ) ^ ((k : ℝ) - 3 / 2) ≤ |t| → |t| ≤ (A : ℝ) ^ ((k : ℝ) - 1 / 2) →
      ‖∑ n ∈ Finset.Ioc M N, ((1 : ℝ) / (n : ℝ) : ℂ) * nit t n‖ ≤
        B * (A : ℝ) ^ (-((1 : ℝ) / (4 * (2 : ℝ) ^ (k - 1)))) := by
  obtain ⟨Ck, hCk_pos, hCk_bd⟩ := vdc_kth_deriv k hk
  set Q : ℝ := (2 : ℝ) ^ (k - 1) with hQ_def
  have hQ_ge2 : 2 ≤ Q := by
    rw [hQ_def]
    have : 2 ^ 1 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this
  have hQ_pos : 0 < Q := by linarith
  have h2Q_eq : (2 : ℝ) ^ k - 2 = 2 * Q - 2 := by
    have hk1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk1, pow_succ]
    rw [hQ_def]; ring
  have h2Q2_pos : 0 < 2 * Q - 2 := by linarith
  set γ : ℝ := (Nat.factorial (k - 1) : ℝ) / (2 * Real.pi * (2 : ℝ) ^ k) with hγ_def
  have hγ_pos : 0 < γ := by
    have hfac : 0 < (Nat.factorial (k - 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  set B : ℝ := 2 * Ck * (2 : ℝ) ^ k *
    (γ ^ ((1 : ℝ) / (2 * Q - 2)) + γ ^ (-((1 : ℝ) / (2 * Q - 2)))) with hB_def
  refine ⟨B, by positivity, ?_⟩
  intro A M N t hA hAM hMN hN2A ht_lo ht_hi
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast (by omega : 1 ≤ A)
  have ht_pos : 0 < |t| := lt_of_lt_of_le (Real.rpow_pos_of_pos hA_pos _) ht_lo
  -- Bound partial sums `∑_{n ∈ Ioc M r} nit t n` for all `M ≤ r ≤ N`
  have hpartial : ∀ r : ℕ, M ≤ r → r ≤ N →
      ‖∑ n ∈ Finset.Ioc M r, nit t n‖ ≤
        (B / 2) * (A : ℝ) * (A : ℝ) ^ (-((1 : ℝ) / (4 * Q))) := by
    intro r hMr hrN
    let f : ℝ → ℝ := fun u ↦ (-t / (2 * Real.pi)) * Real.log u
    have hcongr : ∑ n ∈ Finset.Ioc M r, nit t n = ∑ n ∈ Finset.Ioc M r, exp2piI (f (n : ℝ)) :=
      Finset.sum_congr rfl fun n _ ↦ nit_eq_exp2piI t n
    rw [hcongr]
    set lam : ℝ := γ * (|t| / (A : ℝ) ^ k) with hlam_def
    have hlam_pos : 0 < lam := by positivity
    have hR_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.one_le_pow k 2 (by norm_num)
    have hdiff : ∀ x ∈ Set.Icc (M : ℝ) (r : ℝ), ContDiffAt ℝ k f x := by
      intro x hx
      have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le hA_pos (le_trans (by exact_mod_cast hAM) hx.1))
      exact contDiffAt_const.mul (Real.contDiffAt_log.mpr hx0)
    have hbd : ∀ x ∈ Set.Icc (M : ℝ) (r : ℝ),
        lam ≤ |iteratedDeriv k f x| ∧ |iteratedDeriv k f x| ≤ (2 : ℝ) ^ k * lam := by
      intro x hx
      have hx_lo : (A : ℝ) ≤ x := le_trans (by exact_mod_cast hAM) hx.1
      have hx_hi : x ≤ 2 * (A : ℝ) :=
        le_trans hx.2 (le_trans (Nat.cast_le.mpr hrN) (by exact_mod_cast hN2A))
      have hx_pos : 0 < x := lt_of_lt_of_le hA_pos hx_lo
      have hdk : iteratedDeriv k f x =
          (-t / (2 * Real.pi)) *
            ((-1 : ℝ) ^ (k - 1) * ((Nat.factorial (k - 1) : ℕ) : ℝ) / x ^ k) := by
        show iteratedDeriv k (fun u ↦ (-t / (2 * Real.pi)) * Real.log u) x = _
        rw [iteratedDeriv_const_mul_field, iteratedDeriv_log k (by omega) (ne_of_gt hx_pos)]
      rw [hdk, abs_mul, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi),
        abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _) : (0 : ℝ) < (Nat.factorial (k - 1) : ℝ)),
        abs_of_pos (pow_pos hx_pos k)]
      have hsimp : |t| / (2 * Real.pi) * ((Nat.factorial (k - 1) : ℝ) / x ^ k) =
          (Nat.factorial (k - 1) : ℝ) * |t| / (2 * Real.pi * x ^ k) := by ring
      rw [hsimp]
      have hpow_lo : (A : ℝ) ^ k ≤ x ^ k := pow_le_pow_left₀ (le_of_lt hA_pos) hx_lo k
      have hpow_hi : x ^ k ≤ (2 : ℝ) ^ k * (A : ℝ) ^ k := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (le_of_lt hx_pos) hx_hi k
      constructor
      · rw [hlam_def, hγ_def]
        have hden : 2 * Real.pi * x ^ k ≤ 2 * Real.pi * ((2 : ℝ) ^ k * (A : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hpow_hi (by positivity)
        have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ (Nat.factorial (k - 1) : ℝ) * |t|)
          (by positivity) hden
        refine le_trans ?_ h1
        apply le_of_eq
        field_simp [Real.pi_ne_zero, ne_of_gt hA_pos]
      · rw [hlam_def, hγ_def]
        have hden : 2 * Real.pi * (A : ℝ) ^ k ≤ 2 * Real.pi * x ^ k :=
          mul_le_mul_of_nonneg_left hpow_lo (by positivity)
        have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ (Nat.factorial (k - 1) : ℝ) * |t|)
          (by positivity) hden
        refine le_trans h1 ?_
        apply le_of_eq
        field_simp [Real.pi_ne_zero, ne_of_gt hA_pos]
    have hvdc := hCk_bd M r f lam ((2 : ℝ) ^ k) hMr hlam_pos hR_ge1 hdiff hbd
    rw [h2Q_eq] at hvdc
    have hlen_le : ((r - M : ℕ) : ℝ) ≤ (A : ℝ) := by
      exact_mod_cast (by omega : r - M ≤ A)
    have hratio_lo : (A : ℝ) ^ (-(3 : ℝ) / 2) ≤ |t| / (A : ℝ) ^ k := by
      rw [le_div_iff₀ (pow_pos hA_pos k), ← Real.rpow_natCast (A : ℝ) k, ← Real.rpow_add hA_pos]
      have : -(3 : ℝ) / 2 + (k : ℝ) = (k : ℝ) - 3 / 2 := by ring
      rw [this]; exact ht_lo
    have hratio_hi : |t| / (A : ℝ) ^ k ≤ (A : ℝ) ^ (-(1 : ℝ) / 2) := by
      rw [div_le_iff₀ (pow_pos hA_pos k), ← Real.rpow_natCast (A : ℝ) k, ← Real.rpow_add hA_pos]
      have : -(1 : ℝ) / 2 + (k : ℝ) = (k : ℝ) - 1 / 2 := by ring
      rw [this]; exact ht_hi
    -- Bound term 1: `(r - M) * lam^(1/(2Q-2)) ≤ A * γ^(1/(2Q-2)) * A^(-1/(4Q))`
    have hterm1 : ((r - M : ℕ) : ℝ) * lam ^ ((1 : ℝ) / (2 * Q - 2)) ≤
        (A : ℝ) * γ ^ ((1 : ℝ) / (2 * Q - 2)) * (A : ℝ) ^ (-((1 : ℝ) / (4 * Q))) := by
      have hlam_hi : lam ^ ((1 : ℝ) / (2 * Q - 2)) ≤
          γ ^ ((1 : ℝ) / (2 * Q - 2)) * (A : ℝ) ^ (-((1 : ℝ) / (4 * Q))) := by
        rw [hlam_def, Real.mul_rpow (le_of_lt hγ_pos) (by positivity)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc (|t| / (A : ℝ) ^ k) ^ ((1 : ℝ) / (2 * Q - 2))
            ≤ ((A : ℝ) ^ (-(1 : ℝ) / 2)) ^ ((1 : ℝ) / (2 * Q - 2)) :=
              Real.rpow_le_rpow (by positivity) hratio_hi (by positivity)
          _ = (A : ℝ) ^ ((-(1 : ℝ) / 2) * ((1 : ℝ) / (2 * Q - 2))) :=
              (Real.rpow_mul (le_of_lt hA_pos) _ _).symm
          _ ≤ (A : ℝ) ^ (-((1 : ℝ) / (4 * Q))) := by
              apply Real.rpow_le_rpow_of_exponent_le hA1
              have h1 : (-(1 : ℝ) / 2) * ((1 : ℝ) / (2 * Q - 2)) = -((1 : ℝ) / (4 * Q - 4)) := by
                field_simp [ne_of_gt h2Q2_pos]; ring
              rw [h1, neg_le_neg_iff]
              exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
      calc ((r - M : ℕ) : ℝ) * lam ^ ((1 : ℝ) / (2 * Q - 2))
          ≤ (A : ℝ) * (γ ^ ((1 : ℝ) / (2 * Q - 2)) * (A : ℝ) ^ (-((1 : ℝ) / (4 * Q)))) :=
            mul_le_mul hlen_le hlam_hi (by positivity) (le_of_lt hA_pos)
        _ = (A : ℝ) * γ ^ ((1 : ℝ) / (2 * Q - 2)) * (A : ℝ) ^ (-((1 : ℝ) / (4 * Q))) := by ring
    -- Bound term 2: `(r - M)^(1 - 2/Q) * lam^(-1/(2Q-2)) ≤ A * γ^(-1/(2Q-2)) * A^(-1/(4Q))`
    have hterm2 : ((r - M : ℕ) : ℝ) ^ (1 - (2 : ℝ) / Q) * lam ^ (-((1 : ℝ) / (2 * Q - 2))) ≤
        (A : ℝ) * γ ^ (-((1 : ℝ) / (2 * Q - 2))) * (A : ℝ) ^ (-((1 : ℝ) / (4 * Q))) := by
      have hexp_nonneg : 0 ≤ 1 - (2 : ℝ) / Q := by
        rw [sub_nonneg, div_le_one hQ_pos]; exact hQ_ge2
      have hlen_pow : ((r - M : ℕ) : ℝ) ^ (1 - (2 : ℝ) / Q) ≤ (A : ℝ) ^ (1 - (2 : ℝ) / Q) :=
        Real.rpow_le_rpow (by positivity) hlen_le hexp_nonneg
      have hlam_lo : lam ^ (-((1 : ℝ) / (2 * Q - 2))) ≤
          γ ^ (-((1 : ℝ) / (2 * Q - 2))) * (A : ℝ) ^ ((3 : ℝ) / (4 * Q - 4)) := by
        rw [hlam_def, Real.mul_rpow (le_of_lt hγ_pos) (by positivity)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc (|t| / (A : ℝ) ^ k) ^ (-((1 : ℝ) / (2 * Q - 2)))
            ≤ ((A : ℝ) ^ (-(3 : ℝ) / 2)) ^ (-((1 : ℝ) / (2 * Q - 2))) :=
              Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hA_pos _) hratio_lo
                (neg_nonpos.mpr (by positivity))
          _ = (A : ℝ) ^ ((-(3 : ℝ) / 2) * (-((1 : ℝ) / (2 * Q - 2)))) :=
              (Real.rpow_mul (le_of_lt hA_pos) _ _).symm
          _ = (A : ℝ) ^ ((3 : ℝ) / (4 * Q - 4)) := by
              congr 1; field_simp [ne_of_gt h2Q2_pos]; ring
      have hexp_comb : 1 - (2 : ℝ) / Q + (3 : ℝ) / (4 * Q - 4) ≤ 1 - (1 : ℝ) / (4 * Q) := by
        have h4Q4 : 0 < 4 * Q - 4 := by linarith
        have hQ1 : 0 < Q - 1 := by linarith
        have hdiff_eq : (1 - (1 : ℝ) / (4 * Q)) - (1 - (2 : ℝ) / Q + (3 : ℝ) / (4 * Q - 4)) =
            (4 * Q - 7) / (4 * Q * (Q - 1)) := by
          field_simp [ne_of_gt hQ_pos, ne_of_gt h4Q4, ne_of_gt hQ1]; ring
        have hpos_diff : 0 ≤ (4 * Q - 7) / (4 * Q * (Q - 1)) :=
          div_nonneg (by linarith) (by nlinarith)
        linarith
      calc ((r - M : ℕ) : ℝ) ^ (1 - (2 : ℝ) / Q) * lam ^ (-((1 : ℝ) / (2 * Q - 2)))
          ≤ (A : ℝ) ^ (1 - (2 : ℝ) / Q) *
              (γ ^ (-((1 : ℝ) / (2 * Q - 2))) * (A : ℝ) ^ ((3 : ℝ) / (4 * Q - 4))) :=
            mul_le_mul hlen_pow hlam_lo (by positivity) (by positivity)
        _ = γ ^ (-((1 : ℝ) / (2 * Q - 2))) *
              ((A : ℝ) ^ (1 - (2 : ℝ) / Q) * (A : ℝ) ^ ((3 : ℝ) / (4 * Q - 4))) := by ring
        _ = γ ^ (-((1 : ℝ) / (2 * Q - 2))) * (A : ℝ) ^ (1 - (2 : ℝ) / Q + (3 : ℝ) / (4 * Q - 4)) := by
            rw [← Real.rpow_add hA_pos]
        _ ≤ γ ^ (-((1 : ℝ) / (2 * Q - 2))) * (A : ℝ) ^ (1 - (1 : ℝ) / (4 * Q)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA1 hexp_comb) (by positivity)
        _ = (A : ℝ) * γ ^ (-((1 : ℝ) / (2 * Q - 2))) * (A : ℝ) ^ (-((1 : ℝ) / (4 * Q))) := by
            rw [show (1 : ℝ) - (1 : ℝ) / (4 * Q) = 1 + (-((1 : ℝ) / (4 * Q))) by ring,
              Real.rpow_add hA_pos, Real.rpow_one]; ring
    calc ‖∑ n ∈ Finset.Ioc M r, exp2piI (f (n : ℝ))‖
        ≤ Ck * (2 : ℝ) ^ k * (((r - M : ℕ) : ℝ) * lam ^ ((1 : ℝ) / (2 * Q - 2)) +
            ((r - M : ℕ) : ℝ) ^ (1 - (2 : ℝ) / Q) * lam ^ (-((1 : ℝ) / (2 * Q - 2)))) := hvdc
      _ ≤ Ck * (2 : ℝ) ^ k *
            ((A : ℝ) * γ ^ ((1 : ℝ) / (2 * Q - 2)) * (A : ℝ) ^ (-((1 : ℝ) / (4 * Q))) +
             (A : ℝ) * γ ^ (-((1 : ℝ) / (2 * Q - 2))) * (A : ℝ) ^ (-((1 : ℝ) / (4 * Q)))) :=
          mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)
      _ = (B / 2) * (A : ℝ) * (A : ℝ) ^ (-((1 : ℝ) / (4 * Q))) := by
          rw [hB_def]; ring
  -- Apply Abel summation with `w n = 1 / n` (antitone, `0 ≤ 1/n ≤ 1/A`)
  have hcast : ∑ n ∈ Finset.Ioc M N, ((1 : ℝ) / (n : ℝ) : ℂ) * nit t n =
      ∑ n ∈ Finset.Ioc M N, (((1 / (n : ℝ) : ℝ) : ℂ)) * nit t n := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp
  rw [hcast]
  have habel := abel_summation_Ioc hMN (fun n ↦ 1 / (n : ℝ)) (nit t)
    (W := 1 / (A : ℝ)) (B := (B / 2) * (A : ℝ) * (A : ℝ) ^ (-((1 : ℝ) / (4 * Q))))
    (by positivity) (by positivity)
    (by
      intro n hn
      rw [Finset.mem_Ioc] at hn
      have hn_ge : (A : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : A ≤ n)
      exact ⟨by positivity, one_div_le_one_div_of_le hA_pos hn_ge⟩)
    (Or.inr fun m n hm hmn _ ↦
      one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast hmn))
    hpartial
  refine le_trans habel ?_
  apply le_of_eq
  field_simp [ne_of_gt hA_pos]

/-- Power saving for `∑_{n ∈ Ioc M N} (1 / n) * n^{-it}` in the polynomial range
`A^(1/2) ≤ |t| ≤ A^K` (`K ≥ 2`). -/
theorem zeta_poly_power_saving (K : ℕ) (hK : 2 ≤ K) :
    ∃ (δ C : ℝ), 0 < δ ∧ 0 < C ∧ ∀ (A M N : ℕ) (t : ℝ),
      4 ≤ A → A ≤ M → M ≤ N → N ≤ 2 * A →
      (A : ℝ) ^ ((1 : ℝ) / 2) ≤ |t| → |t| ≤ (A : ℝ) ^ K →
      ‖∑ n ∈ Finset.Ioc M N, ((1 : ℝ) / (n : ℝ) : ℂ) * nit t n‖ ≤ C * (A : ℝ) ^ (-δ) := by
  open scoped Classical in
  have hex : ∀ k : ℕ, ∃ B : ℝ, 0 < B ∧
      (2 ≤ k → ∀ (A M N : ℕ) (t : ℝ),
        4 ≤ A → A ≤ M → M ≤ N → N ≤ 2 * A →
        (A : ℝ) ^ ((k : ℝ) - 3 / 2) ≤ |t| → |t| ≤ (A : ℝ) ^ ((k : ℝ) - 1 / 2) →
        ‖∑ n ∈ Finset.Ioc M N, ((1 : ℝ) / (n : ℝ) : ℂ) * nit t n‖ ≤
          B * (A : ℝ) ^ (-((1 : ℝ) / (4 * (2 : ℝ) ^ (k - 1))))) := by
    intro k
    by_cases hk : 2 ≤ k
    · obtain ⟨B, hB_pos, hB_bd⟩ := zeta_poly_power_saving_for_k k hk
      exact ⟨B, hB_pos, fun _ ↦ hB_bd⟩
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hk⟩
  choose B hB_pos hB_bd using hex
  set δ : ℝ := 1 / (4 * (2 : ℝ) ^ K) with hδ_def
  set C : ℝ := ∑ k ∈ Finset.Icc 2 (K + 1), B k with hC_def
  have hC_pos : 0 < C := by
    have h2mem : 2 ∈ Finset.Icc 2 (K + 1) := Finset.mem_Icc.mpr ⟨le_refl 2, by omega⟩
    calc 0 < B 2 := hB_pos 2
      _ ≤ ∑ k ∈ Finset.Icc 2 (K + 1), B k :=
          Finset.single_le_sum (fun k _ ↦ le_of_lt (hB_pos k)) h2mem
  refine ⟨δ, C, by positivity, hC_pos, ?_⟩
  intro A M N t hA hAM hMN hN2A ht_lo ht_hi
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast (by omega : 1 ≤ A)
  obtain ⟨k, hk_mem, hkt_lo, hkt_hi⟩ := exists_interval_cover K hK hA1 ht_lo ht_hi
  have hk_bounds := Finset.mem_Icc.mp hk_mem
  have h1 := hB_bd k hk_bounds.1 A M N t hA hAM hMN hN2A hkt_lo hkt_hi
  have hBk_le_C : B k ≤ C :=
    Finset.single_le_sum (fun j _ ↦ le_of_lt (hB_pos j)) hk_mem
  have hpow_le : (A : ℝ) ^ (-((1 : ℝ) / (4 * (2 : ℝ) ^ (k - 1)))) ≤ (A : ℝ) ^ (-δ) := by
    apply Real.rpow_le_rpow_of_exponent_le hA1
    rw [hδ_def, neg_le_neg_iff]
    have h2pow : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ K := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : k - 1 ≤ K)
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  calc ‖∑ n ∈ Finset.Ioc M N, ((1 : ℝ) / (n : ℝ) : ℂ) * nit t n‖
      ≤ B k * (A : ℝ) ^ (-((1 : ℝ) / (4 * (2 : ℝ) ^ (k - 1)))) := h1
    _ ≤ C * (A : ℝ) ^ (-δ) :=
        mul_le_mul hBk_le_C hpow_le (by positivity) (le_of_lt hC_pos)

end Ws54
end

/-! ### Upstream module `Erdos1201/Ws54HalaszMont.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-!
# WS54 Halász–Montgomery Duality Inequalities for Dirichlet Polynomials
-/

namespace Ws54

/-
## Section 1: Polynomial-range trapezoidal Dirichlet kernel bound (`trap_dirichlet_bound_poly`)
-/

/-- Core Halász–Montgomery duality inequality: given a uniform `ℓ¹` bound `B ≥ 0` on the
trapezoidal Dirichlet kernel over a finite frequency set `W`, bounds the discrete mean
square of any dyadic Dirichlet polynomial over `W`. -/
theorem halasz_montgomery_of_kernel (N : ℕ) (W : Finset ℝ) (a : ℕ → ℂ) (B : ℝ)
    (hN : 4 ≤ N) (hB_nn : 0 ≤ B)
    (hB : ∀ t₁ ∈ W,
      ∑ t₂ ∈ W, ‖∑ n ∈ Finset.Icc 1 (3 * N), (trapWeight N (n : ℝ) : ℂ) * nit (t₁ - t₂) n‖ ≤ B) :
    ∑ t ∈ W, ‖∑ n ∈ Finset.Icc N (2 * N), a n * nit t n‖ ^ 2 ≤
      B * ∑ n ∈ Finset.Icc N (2 * N), ‖a n‖ ^ 2 := by
  set D : ℝ → ℂ := fun t ↦ ∑ n ∈ Finset.Icc N (2 * N), a n * nit t n
  set S : ℝ := ∑ t ∈ W, ‖D t‖ ^ 2
  set A : ℝ := ∑ n ∈ Finset.Icc N (2 * N), ‖a n‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · rw [← hS0]
    exact mul_nonneg hB_nn hA_nn
  set c : ℝ → ℂ := fun t ↦ starRingEnd ℂ (D t)
  set H : ℝ → ℂ := fun u ↦ ∑ n ∈ Finset.Icc 1 (3 * N), (trapWeight N (n : ℝ) : ℂ) * nit u n
  have hsum_c_sq : ∑ t ∈ W, ‖c t‖ ^ 2 = S := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [c]
  have hS_eq : (S : ℂ) = ∑ n ∈ Finset.Icc N (2 * N), a n * (∑ t ∈ W, c t * nit t n) := by
    calc (S : ℂ)
        = ∑ t ∈ W, ((‖D t‖ ^ 2 : ℝ) : ℂ) := by simp [S]
      _ = ∑ t ∈ W, c t * D t := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          simp only [c]
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      _ = ∑ t ∈ W, ∑ n ∈ Finset.Icc N (2 * N), c t * (a n * nit t n) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          simp only [D, Finset.mul_sum]
      _ = ∑ n ∈ Finset.Icc N (2 * N), ∑ t ∈ W, c t * (a n * nit t n) := Finset.sum_comm
      _ = ∑ n ∈ Finset.Icc N (2 * N), a n * (∑ t ∈ W, c t * nit t n) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ by ring
  have hS_le_sum : S ≤ ∑ n ∈ Finset.Icc N (2 * N), ‖a n‖ * ‖∑ t ∈ W, c t * nit t n‖ := by
    have h1 : ‖(S : ℂ)‖ = S := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS_nn]
    rw [← h1, hS_eq]
    calc ‖∑ n ∈ Finset.Icc N (2 * N), a n * (∑ t ∈ W, c t * nit t n)‖
        ≤ ∑ n ∈ Finset.Icc N (2 * N), ‖a n * (∑ t ∈ W, c t * nit t n)‖ := norm_sum_le _ _
      _ = ∑ n ∈ Finset.Icc N (2 * N), ‖a n‖ * ‖∑ t ∈ W, c t * nit t n‖ := by
          refine Finset.sum_congr rfl fun n _ ↦ norm_mul _ _
  have hCS : S ^ 2 ≤ A * ∑ n ∈ Finset.Icc N (2 * N), ‖∑ t ∈ W, c t * nit t n‖ ^ 2 := by
    have hsq : S ^ 2 ≤ (∑ n ∈ Finset.Icc N (2 * N), ‖a n‖ * ‖∑ t ∈ W, c t * nit t n‖) ^ 2 :=
      pow_le_pow_left₀ hS_nn hS_le_sum 2
    exact le_trans hsq (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  have hweight_le :
      ∑ n ∈ Finset.Icc N (2 * N), ‖∑ t ∈ W, c t * nit t n‖ ^ 2 ≤
        ∑ n ∈ Finset.Icc 1 (3 * N), trapWeight N (n : ℝ) * ‖∑ t ∈ W, c t * nit t n‖ ^ 2 := by
    have hcongr : ∑ n ∈ Finset.Icc N (2 * N), ‖∑ t ∈ W, c t * nit t n‖ ^ 2 =
        ∑ n ∈ Finset.Icc N (2 * N), trapWeight N (n : ℝ) * ‖∑ t ∈ W, c t * nit t n‖ ^ 2 := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_Icc] at hn
      rw [trapWeight_eq_one_of_mem_Icc (by omega) (by exact_mod_cast hn.1)
        (by exact_mod_cast hn.2), one_mul]
    rw [hcongr]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ ↦
      mul_nonneg (trapWeight_nonneg N (n : ℝ)) (sq_nonneg _)
    intro n hn
    rw [Finset.mem_Icc] at hn ⊢
    omega
  set Q : ℝ := ∑ n ∈ Finset.Icc 1 (3 * N), trapWeight N (n : ℝ) * ‖∑ t ∈ W, c t * nit t n‖ ^ 2
  have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun n _ ↦
    mul_nonneg (trapWeight_nonneg N (n : ℝ)) (sq_nonneg _)
  have hQ_eq : (Q : ℂ) = ∑ t₁ ∈ W, ∑ t₂ ∈ W, c t₁ * starRingEnd ℂ (c t₂) * H (t₁ - t₂) := by
    calc (Q : ℂ)
        = ∑ n ∈ Finset.Icc 1 (3 * N),
            (trapWeight N (n : ℝ) : ℂ) * ((‖∑ t ∈ W, c t * nit t n‖ ^ 2 : ℝ) : ℂ) := by
          simp [Q]
      _ = ∑ n ∈ Finset.Icc 1 (3 * N),
            (trapWeight N (n : ℝ) : ℂ) *
              ((∑ t₁ ∈ W, c t₁ * nit t₁ n) * starRingEnd ℂ (∑ t₂ ∈ W, c t₂ * nit t₂ n)) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      _ = ∑ n ∈ Finset.Icc 1 (3 * N),
            ∑ t₁ ∈ W, ∑ t₂ ∈ W,
              c t₁ * starRingEnd ℂ (c t₂) * ((trapWeight N (n : ℝ) : ℂ) * nit (t₁ - t₂) n) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [map_sum, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
          rw [map_mul, nit_conj, sub_eq_add_neg, nit_add]
          ring
      _ = ∑ t₁ ∈ W, ∑ n ∈ Finset.Icc 1 (3 * N), ∑ t₂ ∈ W,
            c t₁ * starRingEnd ℂ (c t₂) * ((trapWeight N (n : ℝ) : ℂ) * nit (t₁ - t₂) n) :=
          Finset.sum_comm
      _ = ∑ t₁ ∈ W, ∑ t₂ ∈ W, ∑ n ∈ Finset.Icc 1 (3 * N),
            c t₁ * starRingEnd ℂ (c t₂) * ((trapWeight N (n : ℝ) : ℂ) * nit (t₁ - t₂) n) := by
          refine Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_comm
      _ = ∑ t₁ ∈ W, ∑ t₂ ∈ W, c t₁ * starRingEnd ℂ (c t₂) * H (t₁ - t₂) := by
          refine Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_congr rfl fun t₂ _ ↦ ?_
          simp only [H, Finset.mul_sum]
  have hH_symm : ∀ u : ℝ, ‖H (-u)‖ = ‖H u‖ := by
    intro u
    have hconj : starRingEnd ℂ (H u) = H (-u) := by
      simp only [H, map_sum, map_mul, Complex.conj_ofReal, nit_conj]
    rw [← hconj, Complex.norm_conj]
  have hQ_le : Q ≤ B * S := by
    have hQ_norm : ‖(Q : ℂ)‖ = Q := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hQ_nn]
    have hstep1 : Q ≤ ∑ t₁ ∈ W, ∑ t₂ ∈ W, ‖c t₁‖ * ‖c t₂‖ * ‖H (t₁ - t₂)‖ := by
      rw [← hQ_norm, hQ_eq]
      calc ‖∑ t₁ ∈ W, ∑ t₂ ∈ W, c t₁ * starRingEnd ℂ (c t₂) * H (t₁ - t₂)‖
          ≤ ∑ t₁ ∈ W, ‖∑ t₂ ∈ W, c t₁ * starRingEnd ℂ (c t₂) * H (t₁ - t₂)‖ := norm_sum_le _ _
        _ ≤ ∑ t₁ ∈ W, ∑ t₂ ∈ W, ‖c t₁ * starRingEnd ℂ (c t₂) * H (t₁ - t₂)‖ :=
            Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
        _ = ∑ t₁ ∈ W, ∑ t₂ ∈ W, ‖c t₁‖ * ‖c t₂‖ * ‖H (t₁ - t₂)‖ := by
            refine Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_congr rfl fun t₂ _ ↦ ?_
            simp
    have hstep2 : ∑ t₁ ∈ W, ∑ t₂ ∈ W, ‖c t₁‖ * ‖c t₂‖ * ‖H (t₁ - t₂)‖ ≤
        (1 / 2 : ℝ) * (∑ t₁ ∈ W, ‖c t₁‖ ^ 2 * ∑ t₂ ∈ W, ‖H (t₁ - t₂)‖) +
        (1 / 2 : ℝ) * (∑ t₂ ∈ W, ‖c t₂‖ ^ 2 * ∑ t₁ ∈ W, ‖H (t₁ - t₂)‖) := by
      have hterm : ∀ t₁ ∈ W, ∀ t₂ ∈ W,
          ‖c t₁‖ * ‖c t₂‖ * ‖H (t₁ - t₂)‖ ≤
            (1 / 2 : ℝ) * (‖c t₁‖ ^ 2 * ‖H (t₁ - t₂)‖) +
            (1 / 2 : ℝ) * (‖c t₂‖ ^ 2 * ‖H (t₁ - t₂)‖) := by
        intro t₁ _ t₂ _
        have ham : 2 * (‖c t₁‖ * ‖c t₂‖) ≤ ‖c t₁‖ ^ 2 + ‖c t₂‖ ^ 2 := by
          nlinarith [sq_nonneg (‖c t₁‖ - ‖c t₂‖)]
        have hH_nn : 0 ≤ ‖H (t₁ - t₂)‖ := norm_nonneg _
        nlinarith
      calc ∑ t₁ ∈ W, ∑ t₂ ∈ W, ‖c t₁‖ * ‖c t₂‖ * ‖H (t₁ - t₂)‖
          ≤ ∑ t₁ ∈ W, ∑ t₂ ∈ W,
              ((1 / 2 : ℝ) * (‖c t₁‖ ^ 2 * ‖H (t₁ - t₂)‖) +
               (1 / 2 : ℝ) * (‖c t₂‖ ^ 2 * ‖H (t₁ - t₂)‖)) :=
            Finset.sum_le_sum fun t₁ ht₁ ↦ Finset.sum_le_sum fun t₂ ht₂ ↦ hterm t₁ ht₁ t₂ ht₂
        _ = (1 / 2 : ℝ) * (∑ t₁ ∈ W, ∑ t₂ ∈ W, ‖c t₁‖ ^ 2 * ‖H (t₁ - t₂)‖) +
            (1 / 2 : ℝ) * (∑ t₁ ∈ W, ∑ t₂ ∈ W, ‖c t₂‖ ^ 2 * ‖H (t₁ - t₂)‖) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = (1 / 2 : ℝ) * (∑ t₁ ∈ W, ‖c t₁‖ ^ 2 * ∑ t₂ ∈ W, ‖H (t₁ - t₂)‖) +
            (1 / 2 : ℝ) * (∑ t₂ ∈ W, ‖c t₂‖ ^ 2 * ∑ t₁ ∈ W, ‖H (t₁ - t₂)‖) := by
            congr 1
            · congr 1
              refine Finset.sum_congr rfl fun t₁ _ ↦ (Finset.mul_sum _ _ _).symm
            · congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun t₂ _ ↦ (Finset.mul_sum _ _ _).symm
    have hsum1 : ∑ t₁ ∈ W, ‖c t₁‖ ^ 2 * ∑ t₂ ∈ W, ‖H (t₁ - t₂)‖ ≤ B * S := by
      calc ∑ t₁ ∈ W, ‖c t₁‖ ^ 2 * ∑ t₂ ∈ W, ‖H (t₁ - t₂)‖
          ≤ ∑ t₁ ∈ W, ‖c t₁‖ ^ 2 * B :=
            Finset.sum_le_sum fun t₁ ht₁ ↦ mul_le_mul_of_nonneg_left (hB t₁ ht₁) (sq_nonneg _)
        _ = (∑ t₁ ∈ W, ‖c t₁‖ ^ 2) * B := (Finset.sum_mul _ _ _).symm
        _ = B * S := by rw [hsum_c_sq, mul_comm]
    have hsum2 : ∑ t₂ ∈ W, ‖c t₂‖ ^ 2 * ∑ t₁ ∈ W, ‖H (t₁ - t₂)‖ ≤ B * S := by
      have hsym : ∀ t₂ ∈ W, ∑ t₁ ∈ W, ‖H (t₁ - t₂)‖ ≤ B := by
        intro t₂ ht₂
        have heq : ∑ t₁ ∈ W, ‖H (t₁ - t₂)‖ = ∑ t₁ ∈ W, ‖H (t₂ - t₁)‖ := by
          refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
          rw [show t₁ - t₂ = -(t₂ - t₁) by ring, hH_symm]
        rw [heq]
        exact hB t₂ ht₂
      calc ∑ t₂ ∈ W, ‖c t₂‖ ^ 2 * ∑ t₁ ∈ W, ‖H (t₁ - t₂)‖
          ≤ ∑ t₂ ∈ W, ‖c t₂‖ ^ 2 * B :=
            Finset.sum_le_sum fun t₂ ht₂ ↦ mul_le_mul_of_nonneg_left (hsym t₂ ht₂) (sq_nonneg _)
        _ = (∑ t₂ ∈ W, ‖c t₂‖ ^ 2) * B := (Finset.sum_mul _ _ _).symm
        _ = B * S := by rw [hsum_c_sq, mul_comm]
    linarith
  have hS2 : S ^ 2 ≤ A * (B * S) :=
    le_trans hCS (mul_le_mul_of_nonneg_left (le_trans hweight_le hQ_le) hA_nn)
  nlinarith

/-
## Section 3: Well-spaced inverse-square sum (`wellSpaced_inv_sq_sum_le`)
-/

private lemma sum_inv_sq_Icc_le_two (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  · have haux : ∀ m : ℕ, 1 ≤ m →
        ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 - 1 / (m : ℝ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
        have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hdiff : (1 : ℝ) / ((m : ℝ) + 1) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) := by
          have : 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) = 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
            field_simp [hmpos.ne', hm1pos.ne']
            ring
          rw [this]
          apply one_div_le_one_div_of_le (mul_pos hmpos hm1pos)
          nlinarith
        push_cast
        linarith
    have hle := haux M (Nat.pos_of_ne_zero hM)
    have : 0 ≤ (1 : ℝ) / (M : ℝ) := by positivity
    linarith

open scoped Classical in
/-- For any 1-well-spaced finite set `W ⊂ ℝ` and `t₁ ∈ W`, the off-diagonal inverse-square
sum `∑_{t₂ ∈ W \ {t₁}} 1 / (t₁ - t₂)²` is at most `8` (in fact at most `4`). -/
theorem wellSpaced_inv_sq_sum_le {W : Finset ℝ} (hW : WellSpaced W) {t₁ : ℝ} (ht₁ : t₁ ∈ W) :
    ∑ t₂ ∈ W.erase t₁, (1 : ℝ) / (t₁ - t₂) ^ 2 ≤ 8 := by
  have hsplit : W.erase t₁ =
      ((W.erase t₁).filter (· < t₁)) ∪ ((W.erase t₁).filter (t₁ < ·)) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ⟨hne, hx⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨⟨hne, hx⟩, hlt⟩
      · exact Or.inr ⟨⟨hne, hx⟩, hgt⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint ((W.erase t₁).filter (· < t₁)) ((W.erase t₁).filter (t₁ < ·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter] at hx1 hx2
    linarith
  have hhalf : ∀ (S : Finset ℝ) (s : ℝ),
      (s = 1 ∨ s = -1) →
      (∀ x ∈ S, x ∈ W ∧ 1 ≤ s * (x - t₁)) →
      ∑ x ∈ S, (1 : ℝ) / (t₁ - x) ^ 2 ≤ 2 := by
    intro S s hs hS
    let φ : ℝ → ℕ := fun x ↦ Nat.floor (s * (x - t₁))
    have hinj : Set.InjOn φ (S : Set ℝ) := by
      intro x hx y hy hxy
      by_contra hne
      have hxW := (hS x hx).1
      have hyW := (hS y hy).1
      have hsep : 1 ≤ |x - y| := hW x hxW y hyW hne
      have hx_nn : 0 ≤ s * (x - t₁) := by linarith [(hS x hx).2]
      have hy_nn : 0 ≤ s * (y - t₁) := by linarith [(hS y hy).2]
      have hx_lo : (φ x : ℝ) ≤ s * (x - t₁) := Nat.floor_le hx_nn
      have hx_hi : s * (x - t₁) < (φ x : ℝ) + 1 := Nat.lt_floor_add_one _
      have hy_lo : (φ y : ℝ) ≤ s * (y - t₁) := Nat.floor_le hy_nn
      have hy_hi : s * (y - t₁) < (φ y : ℝ) + 1 := Nat.lt_floor_add_one _
      have hφ_eq : (φ x : ℝ) = (φ y : ℝ) := by exact_mod_cast hxy
      have hdiff_abs : |s * (x - t₁) - s * (y - t₁)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hmul : |s * (x - t₁) - s * (y - t₁)| = |x - y| := by
        have : s * (x - t₁) - s * (y - t₁) = s * (x - y) := by ring
        rw [this, abs_mul]
        rcases hs with rfl | rfl <;> simp
      linarith
    have hge1 : ∀ x ∈ S, 1 ≤ φ x := by
      intro x hx
      exact Nat.one_le_iff_ne_zero.mpr (by
        intro h0
        have := Nat.lt_floor_add_one (s * (x - t₁))
        change s * (x - t₁) < (φ x : ℝ) + 1 at this
        rw [h0] at this
        simp at this
        linarith [(hS x hx).2])
    set M : ℕ := (S.image φ).sup id
    have hsub : S.image φ ⊆ Finset.Icc 1 M := by
      intro k hk
      rw [Finset.mem_Icc]
      rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
      exact ⟨hge1 x hx, Finset.le_sup (f := id) hk⟩
    calc ∑ x ∈ S, (1 : ℝ) / (t₁ - x) ^ 2
        ≤ ∑ x ∈ S, (1 : ℝ) / (φ x : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          have hφ_pos : (0 : ℝ) < (φ x : ℝ) := by exact_mod_cast (by have := hge1 x hx; omega : 0 < φ x)
          have hx_nn : 0 ≤ s * (x - t₁) := by linarith [(hS x hx).2]
          have hφ_le : (φ x : ℝ) ≤ s * (x - t₁) := Nat.floor_le hx_nn
          have hsq : (φ x : ℝ) ^ 2 ≤ (t₁ - x) ^ 2 := by
            have h1 : (φ x : ℝ) ^ 2 ≤ (s * (x - t₁)) ^ 2 :=
              pow_le_pow_left₀ (le_of_lt hφ_pos) hφ_le 2
            have h2 : (s * (x - t₁)) ^ 2 = (t₁ - x) ^ 2 := by
              rcases hs with rfl | rfl <;> ring
            linarith
          exact one_div_le_one_div_of_le (pow_pos hφ_pos 2) hsq
      _ = ∑ k ∈ S.image φ, (1 : ℝ) / (k : ℝ) ^ 2 := by
          rw [Finset.sum_image (fun x hx y hy hxy ↦ hinj hx hy hxy)]
      _ ≤ ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ ≤ 2 := sum_inv_sq_Icc_le_two M
  have hleft : ∑ t₂ ∈ (W.erase t₁).filter (· < t₁), (1 : ℝ) / (t₁ - t₂) ^ 2 ≤ 2 := by
    refine hhalf _ (-1) (Or.inr rfl) fun x hx ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_erase] at hx
    have hsep := hW t₁ ht₁ x hx.1.2 (Ne.symm hx.1.1)
    rw [abs_of_pos (sub_pos.mpr hx.2)] at hsep
    exact ⟨hx.1.2, by linarith⟩
  have hright : ∑ t₂ ∈ (W.erase t₁).filter (t₁ < ·), (1 : ℝ) / (t₁ - t₂) ^ 2 ≤ 2 := by
    refine hhalf _ 1 (Or.inl rfl) fun x hx ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_erase] at hx
    have hsep := hW x hx.1.2 t₁ ht₁ hx.1.1
    rw [abs_of_pos (sub_pos.mpr hx.2)] at hsep
    exact ⟨hx.1.2, by linarith⟩
  rw [hsplit, Finset.sum_union hdisj]
  linarith

/-
## Section 4: Short-range and polynomial-range Halász–Montgomery inequalities
-/

/-- Short-range Halász–Montgomery inequality (`|t₁ - t₂| ≤ 4 N`, explicit exponent `2/3`). -/
theorem halasz_montgomery_short :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (W : Finset ℝ) (a : ℕ → ℂ),
      4 ≤ N → WellSpaced W → (∀ t₁ ∈ W, ∀ t₂ ∈ W, |t₁ - t₂| ≤ 4 * (N : ℝ)) →
      ∑ t ∈ W, ‖∑ n ∈ Finset.Icc N (2 * N), a n * nit t n‖ ^ 2 ≤
        C * ((N : ℝ) + (W.card : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3)) *
          ∑ n ∈ Finset.Icc N (2 * N), ‖a n‖ ^ 2 := by
  open scoped Classical in
  obtain ⟨C₀, hC₀_pos, htrap⟩ := trap_dirichlet_bound
  refine ⟨3 + 8 * C₀, by positivity, fun N W a hN hW hdist ↦ ?_⟩
  set B : ℝ := (3 + 8 * C₀) * ((N : ℝ) + (W.card : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3))
  have hB_nn : 0 ≤ B := by positivity
  refine halasz_montgomery_of_kernel N W a B hN hB_nn fun t₁ ht₁ ↦ ?_
  rw [← Finset.add_sum_erase _ _ ht₁]
  have hdiag :
      ‖∑ n ∈ Finset.Icc 1 (3 * N), (trapWeight N (n : ℝ) : ℂ) * nit (t₁ - t₁) n‖ ≤
        3 * (N : ℝ) := by
    calc ‖∑ n ∈ Finset.Icc 1 (3 * N), (trapWeight N (n : ℝ) : ℂ) * nit (t₁ - t₁) n‖
        ≤ ∑ n ∈ Finset.Icc 1 (3 * N),
            ‖(trapWeight N (n : ℝ) : ℂ) * nit (t₁ - t₁) n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 (3 * N), (1 : ℝ) := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (trapWeight_nonneg N (n : ℝ)), norm_nit, mul_one]
          exact trapWeight_le_one N (n : ℝ)
      _ = 3 * (N : ℝ) := by simp
  have hoff :
      ∑ t₂ ∈ W.erase t₁,
        ‖∑ n ∈ Finset.Icc 1 (3 * N), (trapWeight N (n : ℝ) : ℂ) * nit (t₁ - t₂) n‖ ≤
        8 * C₀ * (N : ℝ) + C₀ * (W.card : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3) := by
    calc ∑ t₂ ∈ W.erase t₁,
          ‖∑ n ∈ Finset.Icc 1 (3 * N), (trapWeight N (n : ℝ) : ℂ) * nit (t₁ - t₂) n‖
        ≤ ∑ t₂ ∈ W.erase t₁, C₀ * ((N : ℝ) / (t₁ - t₂) ^ 2 + (N : ℝ) ^ ((2 : ℝ) / 3)) := by
          refine Finset.sum_le_sum fun t₂ ht₂ ↦ ?_
          have hne : t₂ ≠ t₁ := (Finset.mem_erase.mp ht₂).1
          have ht₂W : t₂ ∈ W := (Finset.mem_erase.mp ht₂).2
          exact htrap N (t₁ - t₂) hN (sub_ne_zero.mpr (Ne.symm hne)) (hdist t₁ ht₁ t₂ ht₂W)
      _ = C₀ * ((N : ℝ) * (∑ t₂ ∈ W.erase t₁, (1 : ℝ) / (t₁ - t₂) ^ 2) +
            ((W.erase t₁).card : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            Finset.mul_sum]
          congr 1
          congr 1
          refine Finset.sum_congr rfl fun t₂ _ ↦ by ring
      _ ≤ C₀ * ((N : ℝ) * 8 + (W.card : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3)) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hC₀_pos)
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left (wellSpaced_inv_sq_sum_le hW ht₁) (by positivity)
          · have hcard : ((W.erase t₁).card : ℝ) ≤ (W.card : ℝ) := by
              exact_mod_cast Finset.card_le_card (Finset.erase_subset t₁ W)
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 8 * C₀ * (N : ℝ) + C₀ * (W.card : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3) := by ring
  have hW_nn : 0 ≤ (W.card : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  dsimp only [B]
  nlinarith

/-- Short-range Halász–Montgomery inequality over the double-dyadic interval `Icc X (4 * X)`. -/
theorem halasz_montgomery_short_Icc4 :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) (W : Finset ℝ) (a : ℕ → ℂ),
      4 ≤ X → WellSpaced W → (∀ t₁ ∈ W, ∀ t₂ ∈ W, |t₁ - t₂| ≤ 4 * (X : ℝ)) →
      ∑ t ∈ W, ‖∑ n ∈ Finset.Icc X (4 * X), a n * nit t n‖ ^ 2 ≤
        C * ((X : ℝ) + (W.card : ℝ) * (X : ℝ) ^ ((2 : ℝ) / 3)) *
          ∑ n ∈ Finset.Icc X (4 * X), ‖a n‖ ^ 2 := by
  obtain ⟨C₀, hC₀_pos, hhm⟩ := halasz_montgomery_short
  refine ⟨4 * C₀, by positivity, fun X W a hX hW hdist ↦ ?_⟩
  have hsplit_set : Finset.Icc X (4 * X) =
      Finset.Icc X (2 * X) ∪ Finset.Icc (2 * X + 1) (4 * X) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc X (2 * X)) (Finset.Icc (2 * X + 1) (4 * X)) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_Icc] at h1 h2
    omega
  have hpt : ∀ t ∈ W,
      ‖∑ n ∈ Finset.Icc X (4 * X), a n * nit t n‖ ^ 2 ≤
        2 * ‖∑ n ∈ Finset.Icc X (2 * X), a n * nit t n‖ ^ 2 +
        2 * ‖∑ n ∈ Finset.Icc (2 * X + 1) (4 * X), a n * nit t n‖ ^ 2 := by
    intro t _
    rw [hsplit_set, Finset.sum_union hdisj]
    set z₁ : ℂ := ∑ n ∈ Finset.Icc X (2 * X), a n * nit t n
    set z₂ : ℂ := ∑ n ∈ Finset.Icc (2 * X + 1) (4 * X), a n * nit t n
    have htri : ‖z₁ + z₂‖ ≤ ‖z₁‖ + ‖z₂‖ := norm_add_le z₁ z₂
    have hsq : ‖z₁ + z₂‖ ^ 2 ≤ (‖z₁‖ + ‖z₂‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖z₁‖ - ‖z₂‖)]
  have hsum_split :
      ∑ t ∈ W, ‖∑ n ∈ Finset.Icc X (4 * X), a n * nit t n‖ ^ 2 ≤
        2 * (∑ t ∈ W, ‖∑ n ∈ Finset.Icc X (2 * X), a n * nit t n‖ ^ 2) +
        2 * (∑ t ∈ W, ‖∑ n ∈ Finset.Icc (2 * X + 1) (4 * X), a n * nit t n‖ ^ 2) := by
    calc ∑ t ∈ W, ‖∑ n ∈ Finset.Icc X (4 * X), a n * nit t n‖ ^ 2
        ≤ ∑ t ∈ W, (2 * ‖∑ n ∈ Finset.Icc X (2 * X), a n * nit t n‖ ^ 2 +
            2 * ‖∑ n ∈ Finset.Icc (2 * X + 1) (4 * X), a n * nit t n‖ ^ 2) :=
          Finset.sum_le_sum hpt
      _ = 2 * (∑ t ∈ W, ‖∑ n ∈ Finset.Icc X (2 * X), a n * nit t n‖ ^ 2) +
          2 * (∑ t ∈ W, ‖∑ n ∈ Finset.Icc (2 * X + 1) (4 * X), a n * nit t n‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hpart1 := hhm X W a hX hW hdist
  let a₂ : ℕ → ℂ := fun n ↦ if 2 * X + 1 ≤ n then a n else 0
  have hsub2 : Finset.Icc (2 * X + 1) (4 * X) ⊆ Finset.Icc (2 * X) (2 * (2 * X)) := by
    intro n hn
    rw [Finset.mem_Icc] at hn ⊢
    omega
  have ha₂_poly : ∀ t : ℝ,
      ∑ n ∈ Finset.Icc (2 * X + 1) (4 * X), a n * nit t n =
        ∑ n ∈ Finset.Icc (2 * X) (2 * (2 * X)), a₂ n * nit t n := by
    intro t
    calc ∑ n ∈ Finset.Icc (2 * X + 1) (4 * X), a n * nit t n
        = ∑ n ∈ Finset.Icc (2 * X + 1) (4 * X), a₂ n * nit t n := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          simp only [a₂, ite_eq_left (Finset.mem_Icc.mp hn).1]
      _ = ∑ n ∈ Finset.Icc (2 * X) (2 * (2 * X)), a₂ n * nit t n := by
          refine Finset.sum_subset hsub2 fun n hn hnot ↦ ?_
          rw [Finset.mem_Icc] at hn hnot
          have hlt : ¬ (2 * X + 1 ≤ n) := by omega
          simp only [a₂, ite_eq_right hlt, zero_mul]
  have ha₂_norm :
      ∑ n ∈ Finset.Icc (2 * X) (2 * (2 * X)), ‖a₂ n‖ ^ 2 =
        ∑ n ∈ Finset.Icc (2 * X + 1) (4 * X), ‖a n‖ ^ 2 := by
    symm
    calc ∑ n ∈ Finset.Icc (2 * X + 1) (4 * X), ‖a n‖ ^ 2
        = ∑ n ∈ Finset.Icc (2 * X + 1) (4 * X), ‖a₂ n‖ ^ 2 := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          simp only [a₂, ite_eq_left (Finset.mem_Icc.mp hn).1]
      _ = ∑ n ∈ Finset.Icc (2 * X) (2 * (2 * X)), ‖a₂ n‖ ^ 2 := by
          refine Finset.sum_subset hsub2 fun n hn hnot ↦ ?_
          rw [Finset.mem_Icc] at hn hnot
          have hlt : ¬ (2 * X + 1 ≤ n) := by omega
          simp only [a₂, ite_eq_right hlt, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
  have hdist2 : ∀ t₁ ∈ W, ∀ t₂ ∈ W, |t₁ - t₂| ≤ 4 * ((2 * X : ℕ) : ℝ) := by
    intro t₁ ht₁ t₂ ht₂
    have h1 := hdist t₁ ht₁ t₂ ht₂
    push_cast
    linarith
  have hpart2_raw := hhm (2 * X) W a₂ (by omega) hW hdist2
  simp_rw [← ha₂_poly] at hpart2_raw
  rw [ha₂_norm] at hpart2_raw
  have h2X_pow : ((2 * X : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ≤ 2 * (X : ℝ) ^ ((2 : ℝ) / 3) := by
    push_cast
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hcoeff2 :
      C₀ * (((2 * X : ℕ) : ℝ) + (W.card : ℝ) * ((2 * X : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) ≤
        2 * C₀ * ((X : ℝ) + (W.card : ℝ) * (X : ℝ) ^ ((2 : ℝ) / 3)) := by
    have h1 : ((2 * X : ℕ) : ℝ) + (W.card : ℝ) * ((2 * X : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ≤
        2 * ((X : ℝ) + (W.card : ℝ) * (X : ℝ) ^ ((2 : ℝ) / 3)) := by
      have hcast : ((2 * X : ℕ) : ℝ) = 2 * (X : ℝ) := by push_cast; ring
      have hmul : (W.card : ℝ) * ((2 * X : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ≤
          (W.card : ℝ) * (2 * (X : ℝ) ^ ((2 : ℝ) / 3)) :=
        mul_le_mul_of_nonneg_left h2X_pow (by positivity)
      linarith
    nlinarith
  have hnorm_sum :
      ∑ n ∈ Finset.Icc X (4 * X), ‖a n‖ ^ 2 =
        (∑ n ∈ Finset.Icc X (2 * X), ‖a n‖ ^ 2) +
        (∑ n ∈ Finset.Icc (2 * X + 1) (4 * X), ‖a n‖ ^ 2) := by
    rw [hsplit_set, Finset.sum_union hdisj]
  have hpart2 :
      ∑ t ∈ W, ‖∑ n ∈ Finset.Icc (2 * X + 1) (4 * X), a n * nit t n‖ ^ 2 ≤
        2 * C₀ * ((X : ℝ) + (W.card : ℝ) * (X : ℝ) ^ ((2 : ℝ) / 3)) *
          ∑ n ∈ Finset.Icc (2 * X + 1) (4 * X), ‖a n‖ ^ 2 :=
    le_trans hpart2_raw (mul_le_mul_of_nonneg_right hcoeff2
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hA1_nn : 0 ≤ ∑ n ∈ Finset.Icc X (2 * X), ‖a n‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hF_nn : 0 ≤ C₀ * ((X : ℝ) + (W.card : ℝ) * (X : ℝ) ^ ((2 : ℝ) / 3)) := by positivity
  rw [hnorm_sum]
  nlinarith

end Ws54
end

/-! ### Upstream module `Erdos1201/Ws54TopScaleU.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-!
# WS54 Top-Scale `U` Mean-Square Integral Bound

This module proves `integral_U_small`, bounding `∫ t in U, ‖dirPolyReal (gGood L) X t‖ ^ 2`
over any sparse frequency set `U ⊆ [T₁, Tmax]` whose 1-well-spaced subsets have size at most
`X ^ (3 * αTop)`.
-/

namespace Ws54

/-
## Section 1: Continuity and Unit-Interval Discretization
-/

private lemma continuous_dirPolyReal_local (c : ℕ → ℝ) (X : ℕ) :
    Continuous (dirPolyReal c X) := by
  unfold dirPolyReal
  fun_prop

private lemma dirPolyReal_eq_sum_nit (c : ℕ → ℝ) (X : ℕ) (t : ℝ) :
    dirPolyReal c X t =
      ∑ n ∈ Finset.Icc X (4 * X), ((c n / (n : ℝ) : ℝ) : ℂ) * nit t n :=
  rfl

private lemma dirPolyReal_gGood_eq_sub {X : ℕ} {ε αTop : ℝ}
    (L : ScaleLadder X ε αTop) (t : ℝ) :
    dirPolyReal (gGood L) X t = dirPolyReal (gAll X ε) X t - dirPolyReal (gBad L) X t := by
  simp only [dirPolyReal_eq_sum_nit, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hsub : gGood L n = gAll X ε n - gBad L n := by
    unfold gBad
    ring
  rw [hsub, sub_div]
  push_cast
  ring

private lemma norm_sub_sq_le_two_mul (z w : ℂ) :
    ‖z - w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  have htri : ‖z - w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le z w
  have hsq : ‖z - w‖ ^ 2 ≤ (‖z‖ + ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖z‖ - ‖w‖)]

open scoped Classical in
/-- Unit-interval discretization: bounds `∫ t in S, ‖F t‖ ^ 2` for continuous `F` on a
measurable set `S ⊆ [T₁, Tmax] ⊆ [1, X]` by the sum over two 1-well-spaced finite subsets
`W_even, W_odd ⊆ S` plus an error `4 / X`. -/
private lemma integral_le_wellSpaced_sum {F : ℝ → ℂ} (hF : Continuous F)
    {X : ℕ} (hX : 1 ≤ X) {T₁ Tmax : ℝ} (hT₁ : 1 ≤ T₁) (hTmax : Tmax ≤ (X : ℝ))
    {S : Set ℝ} (hS_meas : MeasurableSet S) (hS_sub : S ⊆ Set.Icc T₁ Tmax) :
    ∃ W_even W_odd : Finset ℝ,
      WellSpaced W_even ∧ WellSpaced W_odd ∧
      (∀ t ∈ W_even, t ∈ S) ∧ (∀ t ∈ W_odd, t ∈ S) ∧
      ∫ t in S, ‖F t‖ ^ 2 ≤
        (∑ t ∈ W_even, ‖F t‖ ^ 2) + (∑ t ∈ W_odd, ‖F t‖ ^ 2) + 4 / (X : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  let I : Finset ℤ := Finset.Icc ⌊T₁⌋ ⌊Tmax⌋
  let Sm : ℤ → Set ℝ := fun m ↦ S ∩ Set.Ico (m : ℝ) ((m : ℝ) + 1)
  have hSm_meas : ∀ m : ℤ, MeasurableSet (Sm m) :=
    fun m ↦ hS_meas.inter measurableSet_Ico
  have hSm_disj : Set.PairwiseDisjoint (I : Set ℤ) Sm := by
    intro m₁ _ m₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro t ht₁ ht₂
    have h1 : ⌊t⌋ = m₁ := Int.floor_eq_iff.mpr ⟨ht₁.2.1, ht₁.2.2⟩
    have h2 : ⌊t⌋ = m₂ := Int.floor_eq_iff.mpr ⟨ht₂.2.1, ht₂.2.2⟩
    exact hne (h1.symm.trans h2)
  have hS_eq : S = ⋃ m ∈ I, Sm m := by
    ext t
    simp only [Set.mem_iUnion, Sm, Set.mem_inter_iff, Set.mem_Ico]
    constructor
    · intro ht
      have ht_Icc := hS_sub ht
      refine ⟨⌊t⌋, ?_, ht, Int.floor_le t, Int.lt_floor_add_one t⟩
      rw [Finset.mem_Icc]
      exact ⟨Int.floor_mono ht_Icc.1, Int.floor_mono ht_Icc.2⟩
    · rintro ⟨_, _, ht, _, _⟩
      exact ht
  have hcont_sq : Continuous (fun t : ℝ ↦ ‖F t‖ ^ 2) := (hF.norm).pow 2
  have hint_Sm : ∀ m ∈ I, MeasureTheory.IntegrableOn (fun t : ℝ ↦ ‖F t‖ ^ 2) (Sm m) :=
    fun m _ ↦ hcont_sq.integrableOn_Icc.mono_set (Set.inter_subset_left.trans hS_sub)
  have hint_split : ∫ t in S, ‖F t‖ ^ 2 = ∑ m ∈ I, ∫ t in Sm m, ‖F t‖ ^ 2 := by
    conv_lhs => rw [hS_eq]
    exact MeasureTheory.integral_biUnion_finset I (fun m _ ↦ hSm_meas m) hSm_disj hint_Sm
  let I_ne : Finset ℤ := I.filter fun m ↦ (Sm m).Nonempty
  have hint_ne : ∑ m ∈ I, ∫ t in Sm m, ‖F t‖ ^ 2 = ∑ m ∈ I_ne, ∫ t in Sm m, ‖F t‖ ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ I) fun m hm hnot ↦ ?_
    have hemp : Sm m = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro t ht
      exact hnot (Finset.mem_filter.mpr ⟨hm, ⟨t, ht⟩⟩)
    simp [hemp]
  have hI_card : I.card ≤ X := by
    have hsub : I ⊆ Finset.Icc (1 : ℤ) (X : ℤ) := by
      intro m hm
      rw [Finset.mem_Icc] at hm ⊢
      have h1 : (1 : ℤ) ≤ ⌊T₁⌋ := Int.le_floor.mpr (by exact_mod_cast hT₁)
      have h2 : ⌊Tmax⌋ ≤ (X : ℤ) := by
        have := Int.floor_mono hTmax
        rwa [Int.floor_natCast] at this
      omega
    have hle := Finset.card_le_card hsub
    have hcard_Icc : (Finset.Icc (1 : ℤ) (X : ℤ)).card = X := by
      rw [Int.card_Icc]
      omega
    omega
  -- Choose an almost-maximizer `pt m ∈ Sm m` on each nonempty slice
  have hbdd_Icc : BddAbove ((fun t : ℝ ↦ ‖F t‖ ^ 2) '' Set.Icc T₁ Tmax) :=
    (isCompact_Icc.image hcont_sq).bddAbove
  have hex_pt : ∀ m : ℤ, m ∈ I_ne →
      ∃ t ∈ Sm m, sSup ((fun x : ℝ ↦ ‖F x‖ ^ 2) '' Sm m) - 1 / (X : ℝ) ^ 2 ≤ ‖F t‖ ^ 2 := by
    intro m hm
    have hne : (Sm m).Nonempty := (Finset.mem_filter.mp hm).2
    have himg_ne : ((fun x : ℝ ↦ ‖F x‖ ^ 2) '' Sm m).Nonempty := hne.image _
    have hlt : sSup ((fun x : ℝ ↦ ‖F x‖ ^ 2) '' Sm m) - 1 / (X : ℝ) ^ 2 <
        sSup ((fun x : ℝ ↦ ‖F x‖ ^ 2) '' Sm m) := by
      have : (0 : ℝ) < 1 / (X : ℝ) ^ 2 := by positivity
      linarith
    obtain ⟨y, hy, hylt⟩ := exists_lt_of_lt_csSup himg_ne hlt
    rcases hy with ⟨t, ht, rfl⟩
    exact ⟨t, ht, le_of_lt hylt⟩
  let pt : ℤ → ℝ := fun m ↦ if hm : m ∈ I_ne then (hex_pt m hm).choose else 0
  have hpt : ∀ m (hm : m ∈ I_ne), pt m ∈ Sm m ∧
      sSup ((fun x : ℝ ↦ ‖F x‖ ^ 2) '' Sm m) - 1 / (X : ℝ) ^ 2 ≤ ‖F (pt m)‖ ^ 2 := by
    intro m hm
    simp only [pt, dite_eq_left hm]
    exact (hex_pt m hm).choose_spec
  -- Bound each slice integral by `‖F (pt m)‖ ^ 2 + 1 / X ^ 2`
  have hslice_bd : ∀ m ∈ I_ne,
      ∫ t in Sm m, ‖F t‖ ^ 2 ≤ ‖F (pt m)‖ ^ 2 + 1 / (X : ℝ) ^ 2 := by
    intro m hm
    have hm_I : m ∈ I := (Finset.mem_filter.mp hm).1
    have ⟨ht_mem, ht_ge⟩ := hpt m hm
    let M : ℝ := sSup ((fun x : ℝ ↦ ‖F x‖ ^ 2) '' Sm m)
    have hbdd_m : BddAbove ((fun x : ℝ ↦ ‖F x‖ ^ 2) '' Sm m) :=
      hbdd_Icc.mono (Set.image_mono (Set.inter_subset_left.trans hS_sub))
    have hM_ge : ∀ t ∈ Sm m, ‖F t‖ ^ 2 ≤ M :=
      fun t ht ↦ le_csSup hbdd_m ⟨t, ht, rfl⟩
    have hM_nn : 0 ≤ M := le_trans (sq_nonneg _) (hM_ge (pt m) ht_mem)
    have hvol_le : MeasureTheory.volume (Sm m) ≤ 1 := by
      calc MeasureTheory.volume (Sm m)
          ≤ MeasureTheory.volume (Set.Ico (m : ℝ) ((m : ℝ) + 1)) :=
            MeasureTheory.measure_mono Set.inter_subset_right
        _ = ENNReal.ofReal (((m : ℝ) + 1) - (m : ℝ)) := Real.volume_Ico
        _ = 1 := by simp
    have hvol_fin : MeasureTheory.volume (Sm m) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hvol_le ENNReal.one_lt_top)
    have hvol_real : (MeasureTheory.volume (Sm m)).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hvol_le
    have hint_le : ∫ t in Sm m, ‖F t‖ ^ 2 ≤ ∫ _ in Sm m, M := by
      refine MeasureTheory.setIntegral_mono_on (hint_Sm m hm_I)
        (MeasureTheory.integrableOn_const (hs := hvol_fin)) (hSm_meas m) hM_ge
    rw [MeasureTheory.setIntegral_const, MeasureTheory.Measure.real_def, smul_eq_mul] at hint_le
    have hM_le : (MeasureTheory.volume (Sm m)).toReal * M ≤ M := by
      nlinarith
    have hM_pt : M ≤ ‖F (pt m)‖ ^ 2 + 1 / (X : ℝ) ^ 2 := by
      dsimp only [M]
      linarith
    linarith
  -- Split `I_ne` by parity of `m` to get two 1-well-spaced sets
  let I_even : Finset ℤ := I_ne.filter Even
  let I_odd : Finset ℤ := I_ne.filter (fun m ↦ ¬ Even m)
  have hpt_inj : Set.InjOn pt (I_ne : Set ℤ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    have h1 := (hpt m₁ hm₁).1.2
    have h2 := (hpt m₂ hm₂).1.2
    rw [heq] at h1
    have hf1 : ⌊pt m₂⌋ = m₁ := Int.floor_eq_iff.mpr ⟨h1.1, h1.2⟩
    have hf2 : ⌊pt m₂⌋ = m₂ := Int.floor_eq_iff.mpr ⟨h2.1, h2.2⟩
    exact hf1.symm.trans hf2
  let W_even : Finset ℝ := I_even.image pt
  let W_odd : Finset ℝ := I_odd.image pt
  have hws_of_sep : ∀ (J : Finset ℤ), J ⊆ I_ne →
      (∀ m₁ ∈ J, ∀ m₂ ∈ J, m₁ ≠ m₂ → m₁ + 2 ≤ m₂ ∨ m₂ + 2 ≤ m₁) →
      WellSpaced (J.image pt) := by
    intro J hJ hsep t₁ ht₁ t₂ ht₂ hne
    rcases Finset.mem_image.mp ht₁ with ⟨m₁, hm₁, rfl⟩
    rcases Finset.mem_image.mp ht₂ with ⟨m₂, hm₂, rfl⟩
    have hmne : m₁ ≠ m₂ := fun h ↦ hne (congrArg pt h)
    have h1 := (hpt m₁ (hJ hm₁)).1.2
    have h2 := (hpt m₂ (hJ hm₂)).1.2
    rcases hsep m₁ hm₁ m₂ hm₂ hmne with hle | hle
    · have hleR : (m₁ : ℝ) + 2 ≤ (m₂ : ℝ) := by exact_mod_cast hle
      have hdiff : 1 ≤ pt m₂ - pt m₁ := by linarith [h1.2, h2.1]
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      exact hdiff
    · have hleR : (m₂ : ℝ) + 2 ≤ (m₁ : ℝ) := by exact_mod_cast hle
      have hdiff : 1 ≤ pt m₁ - pt m₂ := by linarith [h1.1, h2.2]
      rw [abs_of_nonneg (by linarith)]
      exact hdiff
  have hW_even : WellSpaced W_even := by
    refine hws_of_sep I_even (Finset.filter_subset _ _) fun m₁ hm₁ m₂ hm₂ hne ↦ ?_
    obtain ⟨k₁, hk₁⟩ := (Finset.mem_filter.mp hm₁).2
    obtain ⟨k₂, hk₂⟩ := (Finset.mem_filter.mp hm₂).2
    omega
  have hW_odd : WellSpaced W_odd := by
    refine hws_of_sep I_odd (Finset.filter_subset _ _) fun m₁ hm₁ m₂ hm₂ hne ↦ ?_
    obtain ⟨k₁, hk₁⟩ := Int.not_even_iff_odd.mp (Finset.mem_filter.mp hm₁).2
    obtain ⟨k₂, hk₂⟩ := Int.not_even_iff_odd.mp (Finset.mem_filter.mp hm₂).2
    omega
  have hWe_sub : ∀ t ∈ W_even, t ∈ S := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨m, hm, rfl⟩
    exact (hpt m (Finset.filter_subset _ _ hm)).1.1
  have hWo_sub : ∀ t ∈ W_odd, t ∈ S := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨m, hm, rfl⟩
    exact (hpt m (Finset.filter_subset _ _ hm)).1.1
  refine ⟨W_even, W_odd, hW_even, hW_odd, hWe_sub, hWo_sub, ?_⟩
  have hsum_We : ∑ t ∈ W_even, ‖F t‖ ^ 2 = ∑ m ∈ I_even, ‖F (pt m)‖ ^ 2 :=
    Finset.sum_image fun m₁ hm₁ m₂ hm₂ h ↦
      hpt_inj (Finset.filter_subset _ _ hm₁) (Finset.filter_subset _ _ hm₂) h
  have hsum_Wo : ∑ t ∈ W_odd, ‖F t‖ ^ 2 = ∑ m ∈ I_odd, ‖F (pt m)‖ ^ 2 :=
    Finset.sum_image fun m₁ hm₁ m₂ hm₂ h ↦
      hpt_inj (Finset.filter_subset _ _ hm₁) (Finset.filter_subset _ _ hm₂) h
  have hI_split : ∑ m ∈ I_ne, ‖F (pt m)‖ ^ 2 =
      (∑ m ∈ I_even, ‖F (pt m)‖ ^ 2) + (∑ m ∈ I_odd, ‖F (pt m)‖ ^ 2) :=
    (Finset.sum_filter_add_sum_filter_not I_ne Even (fun m ↦ ‖F (pt m)‖ ^ 2)).symm
  have hcard_ne : (I_ne.card : ℝ) ≤ (X : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card (Finset.filter_subset _ I)) hI_card
  have herr_le : (I_ne.card : ℝ) * (1 / (X : ℝ) ^ 2) ≤ 4 / (X : ℝ) := by
    calc (I_ne.card : ℝ) * (1 / (X : ℝ) ^ 2)
        ≤ (X : ℝ) * (1 / (X : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard_ne (by positivity)
      _ = 1 / (X : ℝ) := by field_simp [hX_pos.ne']
      _ ≤ 4 / (X : ℝ) := by gcongr; norm_num
  calc ∫ t in S, ‖F t‖ ^ 2
      = ∑ m ∈ I_ne, ∫ t in Sm m, ‖F t‖ ^ 2 := hint_split.trans hint_ne
    _ ≤ ∑ m ∈ I_ne, (‖F (pt m)‖ ^ 2 + 1 / (X : ℝ) ^ 2) := Finset.sum_le_sum hslice_bd
    _ = (∑ m ∈ I_ne, ‖F (pt m)‖ ^ 2) + (I_ne.card : ℝ) * (1 / (X : ℝ) ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ = (∑ t ∈ W_even, ‖F t‖ ^ 2) + (∑ t ∈ W_odd, ‖F t‖ ^ 2) +
          (I_ne.card : ℝ) * (1 / (X : ℝ) ^ 2) := by
        rw [hI_split, hsum_We, hsum_Wo]
    _ ≤ (∑ t ∈ W_even, ‖F t‖ ^ 2) + (∑ t ∈ W_odd, ‖F t‖ ^ 2) + 4 / (X : ℝ) := by
        linarith

/-
## Section 2: Mean-Square Bound for `gBad` on Sparse Sets `U`
-/

private lemma integral_gBad_le {C_HM C_bad ε αTop ρ T₁ Tmax : ℝ}
    {X : ℕ} (L : ScaleLadder X ε αTop) (U : Set ℝ)
    (hC_HM : 0 < C_HM) (hC_bad : 0 < C_bad)
    (hHM : ∀ (W : Finset ℝ) (a : ℕ → ℂ),
      WellSpaced W → (∀ t₁ ∈ W, ∀ t₂ ∈ W, |t₁ - t₂| ≤ 4 * (X : ℝ)) →
      ∑ t ∈ W, ‖∑ n ∈ Finset.Icc X (4 * X), a n * nit t n‖ ^ 2 ≤
        C_HM * ((X : ℝ) + (W.card : ℝ) * (X : ℝ) ^ ((2 : ℝ) / 3)) *
          ∑ n ∈ Finset.Icc X (4 * X), ‖a n‖ ^ 2)
    (hBad_sum : (1 / (X : ℝ)) * ∑ n ∈ Finset.Icc X (4 * X), gBad L n ≤ C_bad * ρ)
    (hX4 : 4 ≤ X) (hα_le : 3 * αTop ≤ 1 / 3) (hρ : 0 < ρ)
    (hX_ρ : 4 / ρ ≤ (X : ℝ))
    (hT₁ : 1 ≤ T₁) (hTmax : Tmax ≤ (X : ℝ))
    (hU_meas : MeasurableSet U) (hU_sub : U ⊆ Set.Icc T₁ Tmax)
    (hU_card : ∀ W : Finset ℝ, WellSpaced W → (∀ t ∈ W, t ∈ U) →
      (W.card : ℝ) ≤ (X : ℝ) ^ (3 * αTop)) :
    ∫ t in U, ‖dirPolyReal (gBad L) X t‖ ^ 2 ≤ (4 * C_HM * C_bad + 1) * ρ := by
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  obtain ⟨W_even, W_odd, hWe_ws, hWo_ws, hWe_sub, hWo_sub, hdisc⟩ :=
    integral_le_wellSpaced_sum (continuous_dirPolyReal_local (gBad L) X)
      hX1 hT₁ hTmax hU_meas hU_sub
  let a : ℕ → ℂ := fun n ↦ ((gBad L n / (n : ℝ) : ℝ) : ℂ)
  have hcoeff_sq : ∑ n ∈ Finset.Icc X (4 * X), ‖a n‖ ^ 2 ≤ C_bad * ρ / (X : ℝ) := by
    have hstep1 : ∑ n ∈ Finset.Icc X (4 * X), ‖a n‖ ^ 2 ≤
        (1 / (X : ℝ) ^ 2) * ∑ n ∈ Finset.Icc X (4 * X), gBad L n := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hnX : (X : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1
      have hgb0 : 0 ≤ gBad L n := gBad_nonneg L n
      have hgb1 : gBad L n ≤ 1 := gBad_le_one L n
      have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hX_pos hnX
      simp only [a, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow]
      have hsq_le : (gBad L n) ^ 2 ≤ gBad L n := by nlinarith
      have hden_le : (X : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
        pow_le_pow_left₀ hX_pos.le hnX 2
      calc (gBad L n) ^ 2 / (n : ℝ) ^ 2
          ≤ gBad L n / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right hsq_le (sq_nonneg _)
        _ ≤ gBad L n / (X : ℝ) ^ 2 :=
            div_le_div_of_nonneg_left hgb0 (pow_pos hX_pos 2) hden_le
        _ = 1 / (X : ℝ) ^ 2 * gBad L n := by ring
    calc ∑ n ∈ Finset.Icc X (4 * X), ‖a n‖ ^ 2
        ≤ (1 / (X : ℝ) ^ 2) * ∑ n ∈ Finset.Icc X (4 * X), gBad L n := hstep1
      _ = (1 / (X : ℝ)) * ((1 / (X : ℝ)) * ∑ n ∈ Finset.Icc X (4 * X), gBad L n) := by ring
      _ ≤ (1 / (X : ℝ)) * (C_bad * ρ) :=
          mul_le_mul_of_nonneg_left hBad_sum (by positivity)
      _ = C_bad * ρ / (X : ℝ) := by ring
  have hW_bd : ∀ W : Finset ℝ, WellSpaced W → (∀ t ∈ W, t ∈ U) →
      ∑ t ∈ W, ‖dirPolyReal (gBad L) X t‖ ^ 2 ≤ 2 * C_HM * C_bad * ρ := by
    intro W hW_ws hW_sub
    have hdist : ∀ t₁ ∈ W, ∀ t₂ ∈ W, |t₁ - t₂| ≤ 4 * (X : ℝ) := by
      intro t₁ ht₁ t₂ ht₂
      have h1 := hU_sub (hW_sub t₁ ht₁)
      have h2 := hU_sub (hW_sub t₂ ht₂)
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have hcard_term : (W.card : ℝ) * (X : ℝ) ^ ((2 : ℝ) / 3) ≤ (X : ℝ) := by
      calc (W.card : ℝ) * (X : ℝ) ^ ((2 : ℝ) / 3)
          ≤ (X : ℝ) ^ (3 * αTop) * (X : ℝ) ^ ((2 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right (hU_card W hW_ws hW_sub) (by positivity)
        _ = (X : ℝ) ^ (3 * αTop + (2 : ℝ) / 3) := (Real.rpow_add hX_pos _ _).symm
        _ ≤ (X : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
        _ = (X : ℝ) := Real.rpow_one _
    have hhm := hHM W a hW_ws hdist
    have hsum_eq : ∑ t ∈ W, ‖dirPolyReal (gBad L) X t‖ ^ 2 =
        ∑ t ∈ W, ‖∑ n ∈ Finset.Icc X (4 * X), a n * nit t n‖ ^ 2 := rfl
    rw [hsum_eq]
    calc ∑ t ∈ W, ‖∑ n ∈ Finset.Icc X (4 * X), a n * nit t n‖ ^ 2
        ≤ C_HM * ((X : ℝ) + (W.card : ℝ) * (X : ℝ) ^ ((2 : ℝ) / 3)) *
            ∑ n ∈ Finset.Icc X (4 * X), ‖a n‖ ^ 2 := hhm
      _ ≤ C_HM * (2 * (X : ℝ)) * (C_bad * ρ / (X : ℝ)) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left (by linarith) hC_HM.le
          · exact hcoeff_sq
          · exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          · positivity
      _ = 2 * C_HM * C_bad * ρ := by field_simp [hX_pos.ne']
  have hWe_bd := hW_bd W_even hWe_ws hWe_sub
  have hWo_bd := hW_bd W_odd hWo_ws hWo_sub
  have herr : 4 / (X : ℝ) ≤ ρ := by
    rw [div_le_iff₀ hX_pos]
    have := (div_le_iff₀ hρ).mp hX_ρ
    linarith
  linarith

/-
## Section 3: Exact Prime–Cofactor Factorization of `dirPolyReal (gAll X ε) X`
-/

/-- Prime range `Ioc ⌊X^(1 - ε/2) / 2⌋ ⌊8 * X^(1 - ε/4)⌋` filtered to primes. -/
private noncomputable def topPrimeRange (X : ℕ) (ε : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊(X : ℝ) ^ (1 - ε / 2) / 2⌋₊ ⌊8 * (X : ℝ) ^ (1 - ε / 4)⌋₊).filter Nat.Prime

/-- Lower cofactor cutoff for a fixed prime `p`. -/
private noncomputable def cofLo (X : ℕ) (ε : ℝ) (p : ℕ) : ℕ :=
  max ⌊(X : ℝ) ^ (ε / 4)⌋₊ ((X - 1) / p)

/-- Upper cofactor cutoff for a fixed prime `p`. -/
private noncomputable def cofHi (X : ℕ) (ε : ℝ) (p : ℕ) : ℕ :=
  min ⌊(X : ℝ) ^ (ε / 2)⌋₊ (4 * X / p)

private lemma mem_Ioc_cof_iff {X p a : ℕ} {ε : ℝ} (hX : 1 ≤ X) (hp : 0 < p) :
    a ∈ Finset.Ioc (cofLo X ε p) (cofHi X ε p) ↔
      a ∈ allCofactors X ε ∧ a * p ∈ Finset.Icc X (4 * X) := by
  simp only [Finset.mem_Ioc, Finset.mem_Icc, allCofactors, cofLo, cofHi, max_lt_iff, le_min_iff]
  have hlo : (X - 1) / p < a ↔ X ≤ a * p := by
    rw [Nat.div_lt_iff_lt_mul hp]
    omega
  have hhi : a ≤ 4 * X / p ↔ a * p ≤ 4 * X := Nat.le_div_iff_mul_le hp
  tauto

private lemma prime_quot_mem_topPrimeRange {X n a : ℕ} {ε : ℝ}
    (hX_pos : (0 : ℝ) < (X : ℝ))
    (hn : n ∈ Finset.Icc X (4 * X)) (ha : a ∈ allCofactors X ε)
    (hdvd : a ∣ n) (hp : (n / a).Prime) :
    n / a ∈ topPrimeRange X ε := by
  have ha_mem := Finset.mem_Ioc.mp ha
  have ha_pos_nat : 0 < a := by omega
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos_nat
  have ha_gt : (X : ℝ) ^ (ε / 4) < (a : ℝ) := by
    have h1 : (X : ℝ) ^ (ε / 4) < (⌊(X : ℝ) ^ (ε / 4)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : ⌊(X : ℝ) ^ (ε / 4)⌋₊ + 1 ≤ a := ha_mem.1
    have h2R : (⌊(X : ℝ) ^ (ε / 4)⌋₊ : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast h2
    linarith
  have ha_le : (a : ℝ) ≤ (X : ℝ) ^ (ε / 2) :=
    (Nat.cast_le.mpr ha_mem.2).trans (Nat.floor_le (by positivity))
  have hn_lo : (X : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1
  have hn_hi : (n : ℝ) ≤ 4 * (X : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
  have hcast : ((n / a : ℕ) : ℝ) = (n : ℝ) / (a : ℝ) := by
    exact_mod_cast Nat.cast_div hdvd ha_pos.ne'
  simp only [topPrimeRange, Finset.mem_filter, Finset.mem_Ioc]
  refine ⟨⟨?_, ?_⟩, hp⟩
  · have hge : (X : ℝ) ^ (1 - ε / 2) ≤ ((n / a : ℕ) : ℝ) := by
      rw [hcast]
      calc (X : ℝ) ^ (1 - ε / 2) = (X : ℝ) / (X : ℝ) ^ (ε / 2) := by
            rw [Real.rpow_sub hX_pos, Real.rpow_one]
        _ ≤ (n : ℝ) / (a : ℝ) := div_le_div₀ (by linarith) hn_lo ha_pos ha_le
    have hfl : (⌊(X : ℝ) ^ (1 - ε / 2) / 2⌋₊ : ℝ) ≤ (X : ℝ) ^ (1 - ε / 2) / 2 :=
      Nat.floor_le (by positivity)
    have hpos_pow : 0 < (X : ℝ) ^ (1 - ε / 2) := Real.rpow_pos_of_pos hX_pos _
    exact_mod_cast (show (⌊(X : ℝ) ^ (1 - ε / 2) / 2⌋₊ : ℝ) < ((n / a : ℕ) : ℝ) by linarith)
  · refine Nat.le_floor ?_
    rw [hcast]
    calc (n : ℝ) / (a : ℝ)
        ≤ 4 * (X : ℝ) / (X : ℝ) ^ (ε / 4) :=
          div_le_div₀ (by positivity) hn_hi (Real.rpow_pos_of_pos hX_pos _) ha_gt.le
      _ = 4 * (X : ℝ) ^ (1 - ε / 4) := by
          rw [Real.rpow_sub hX_pos, Real.rpow_one, mul_div_assoc]
      _ ≤ 8 * (X : ℝ) ^ (1 - ε / 4) := by
          have : 0 ≤ (X : ℝ) ^ (1 - ε / 4) := by positivity
          linarith

open scoped Classical in
private lemma dirPolyReal_gAll_factor {X : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hX4 : 4 ≤ (X : ℝ) ^ (ε / 2)) (hX1 : 1 ≤ X) (t : ℝ) :
    dirPolyReal (gAll X ε) X t =
      ∑ p ∈ topPrimeRange X ε,
        ((1 / (p : ℝ) : ℝ) : ℂ) * nit t p *
          ∑ a ∈ Finset.Ioc (cofLo X ε p) (cofHi X ε p),
            ((1 : ℝ) / (a : ℝ) : ℂ) * nit t a := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  let Sn : Finset ℕ := (Finset.Icc X (4 * X)).filter fun n ↦
    ∃ a ∈ allCofactors X ε, a ∣ n ∧ (n / a).Prime
  have hLHS : dirPolyReal (gAll X ε) X t =
      ∑ n ∈ Sn, ((1 / (n : ℝ) : ℝ) : ℂ) * nit t n := by
    rw [dirPolyReal_eq_sum_nit, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    unfold gAll
    by_cases h : ∃ a ∈ allCofactors X ε, a ∣ n ∧ (n / a).Prime
    · rw [ite_eq_left ⟨hn, h⟩, ite_eq_left h]
    · rw [ite_eq_right (fun h' ↦ h h'.2), ite_eq_right h]
      simp
  let Spa : Finset (Σ _p : ℕ, ℕ) :=
    (topPrimeRange X ε).sigma fun p ↦ Finset.Ioc (cofLo X ε p) (cofHi X ε p)
  have hRHS :
      ∑ p ∈ topPrimeRange X ε,
        ((1 / (p : ℝ) : ℝ) : ℂ) * nit t p *
          ∑ a ∈ Finset.Ioc (cofLo X ε p) (cofHi X ε p),
            ((1 : ℝ) / (a : ℝ) : ℂ) * nit t a =
      ∑ x ∈ Spa, ((1 / ((x.2 * x.1 : ℕ) : ℝ) : ℝ) : ℂ) * nit t (x.2 * x.1) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha_all : a ∈ allCofactors X ε := ((mem_Ioc_cof_iff hX1 hp_prime.pos).mp ha).1
    have ha_ne : a ≠ 0 := by
      have := (Finset.mem_Ioc.mp ha_all).1
      omega
    rw [nit_mul t ha_ne hp_prime.ne_zero, Nat.cast_mul]
    push_cast
    ring
  rw [hLHS, hRHS]
  symm
  refine Finset.sum_nbij (fun x : Σ _p : ℕ, ℕ ↦ x.2 * x.1) ?_ ?_ ?_ ?_
  · intro ⟨p, a⟩ hx
    simp only [Spa, Finset.mem_sigma] at hx
    have hp_prime : p.Prime := (Finset.mem_filter.mp hx.1).2
    have ⟨ha_all, hap_Icc⟩ := (mem_Ioc_cof_iff hX1 hp_prime.pos).mp hx.2
    have ha_pos : 0 < a := by
      have := (Finset.mem_Ioc.mp ha_all).1
      omega
    refine Finset.mem_filter.mpr ⟨hap_Icc, a, ha_all, dvd_mul_right a p, ?_⟩
    rwa [Nat.mul_div_cancel_left p ha_pos]
  · intro ⟨p₁, a₁⟩ hx₁ ⟨p₂, a₂⟩ hx₂ heq
    simp only [Spa, Finset.mem_coe, Finset.mem_sigma] at hx₁ hx₂
    dsimp only at heq
    have hp₁ : p₁.Prime := (Finset.mem_filter.mp hx₁.1).2
    have hp₂ : p₂.Prime := (Finset.mem_filter.mp hx₂.1).2
    have ⟨ha₁, hn₁⟩ := (mem_Ioc_cof_iff hX1 hp₁.pos).mp hx₁.2
    have ⟨ha₂, _⟩ := (mem_Ioc_cof_iff hX1 hp₂.pos).mp hx₂.2
    have ha₁_pos : 0 < a₁ := by have := (Finset.mem_Ioc.mp ha₁).1; omega
    have ha₂_pos : 0 < a₂ := by have := (Finset.mem_Ioc.mp ha₂).1; omega
    have huniq := (unique_large_prime_factor hε0 hε1 hX4 hn₁).2 a₁ ha₁ a₂ ha₂
      (dvd_mul_right a₁ p₁)
      (by rw [heq]; exact dvd_mul_right a₂ p₂)
      (by rwa [Nat.mul_div_cancel_left p₁ ha₁_pos])
      (by rw [heq, Nat.mul_div_cancel_left p₂ ha₂_pos]; exact hp₂)
    subst huniq
    have hp_eq : p₁ = p₂ := Nat.eq_of_mul_eq_mul_left ha₁_pos heq
    subst hp_eq
    rfl
  · intro n hn
    simp only [Sn, Finset.mem_coe, Finset.mem_filter] at hn
    obtain ⟨hn_Icc, a, ha_all, hdvd, hp⟩ := hn
    have hp_mem : n / a ∈ topPrimeRange X ε :=
      prime_quot_mem_topPrimeRange hX_pos hn_Icc ha_all hdvd hp
    have hap : a * (n / a) = n := Nat.mul_div_cancel' hdvd
    have ha_mem : a ∈ Finset.Ioc (cofLo X ε (n / a)) (cofHi X ε (n / a)) :=
      (mem_Ioc_cof_iff hX1 hp.pos).mpr ⟨ha_all, by rwa [hap]⟩
    exact ⟨⟨n / a, a⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨hp_mem, ha_mem⟩), hap⟩
  · intro _ _
    rfl

private lemma topPrimeRange_recip_sum_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∃ X_mert : ℕ, ∀ X ≥ X_mert,
      ∑ p ∈ topPrimeRange X ε, (1 : ℝ) / (p : ℝ) ≤ 3 := by
  obtain ⟨C_M, hC_M, hMert⟩ := mertens_prime_recip_Ioc
  have h1 : Filter.Tendsto (fun X : ℕ ↦ (X : ℝ) ^ (1 - ε / 2)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 - ε / 2)).comp tendsto_natCast_atTop_atTop
  have h2 : Filter.Tendsto (fun X : ℕ ↦ Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ X : ℕ in Filter.atTop,
      1 ≤ X ∧
      4 ≤ (X : ℝ) ^ (1 - ε / 2) ∧
      max (4 * Real.log 2) (max (Real.log 8) (2 * C_M)) ≤ Real.log (X : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1, h1.eventually_ge_atTop 4,
      h2.eventually_ge_atTop (max (4 * Real.log 2) (max (Real.log 8) (2 * C_M)))]
      with X hX1 hX4 hlog
    exact ⟨hX1, hX4, hlog⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X_mert, hX_mert⟩ := hev
  refine ⟨X_mert, fun X hX ↦ ?_⟩
  obtain ⟨hX1, hXpow, hlogX⟩ := hX_mert X hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  let y : ℝ := (X : ℝ) ^ (1 - ε / 2) / 2
  let x : ℝ := 8 * (X : ℝ) ^ (1 - ε / 4)
  have hy2 : 2 ≤ y := by dsimp only [y]; linarith
  have hyx : y ≤ x := by
    have hpow : (X : ℝ) ^ (1 - ε / 2) ≤ (X : ℝ) ^ (1 - ε / 4) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    dsimp only [y, x]
    linarith [Real.rpow_pos_of_pos hX_pos (1 - ε / 4)]
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog8_nn : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  have hlogX_ge_4log2 : 4 * Real.log 2 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlogX
  have hlogX_ge_log8 : Real.log 8 ≤ Real.log (X : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlogX
  have hlogX_ge_2CM : 2 * C_M ≤ Real.log (X : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlogX
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hlogy_ge : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log y := by
    have hy_eq : Real.log y = (1 - ε / 2) * Real.log (X : ℝ) - Real.log 2 := by
      dsimp only [y]
      rw [Real.log_div (Real.rpow_pos_of_pos hX_pos _).ne' (by norm_num),
        Real.log_rpow hX_pos]
    rw [hy_eq]
    nlinarith
  have hlogx_le : Real.log x ≤ 2 * Real.log (X : ℝ) := by
    have hx_eq : Real.log x = Real.log 8 + (1 - ε / 4) * Real.log (X : ℝ) := by
      dsimp only [x]
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hX_pos _).ne',
        Real.log_rpow hX_pos]
    rw [hx_eq]
    nlinarith
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hratio_le : Real.log x / Real.log y ≤ 4 := by
    rw [div_le_iff₀ hlogy_pos]
    nlinarith
  have hlog_ratio_le : Real.log (Real.log x / Real.log y) ≤ 2 := by
    calc Real.log (Real.log x / Real.log y)
        ≤ Real.log 4 := Real.log_le_log (div_pos hlogx_pos hlogy_pos) hratio_le
      _ = Real.log ((2 : ℝ) ^ (2 : ℕ)) := by norm_num
      _ = 2 * Real.log 2 := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * (2 - 1) := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      _ = 2 := by norm_num
  have herr_le : C_M / Real.log y ≤ 1 := by
    rw [div_le_one hlogy_pos]
    linarith
  have hm := (abs_le.mp (hMert y x hy2 hyx)).2
  change ∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ 3
  linarith

/-
## Section 4: Mid-Range (`U_mid`) and High-Range (`U_hi`) Bounds for `gAll`
-/

private lemma integral_inv_sq_Icc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, (1 : ℝ) / t ^ 2 = 1 / a - 1 / b := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun u : ℝ ↦ -(1 / u)) (1 / x ^ 2) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le ha hx.1)
    have h1 : HasDerivAt (fun u : ℝ ↦ -(u⁻¹)) (-(-(x ^ 2)⁻¹)) x := (hasDerivAt_inv hx0).neg
    have hfn : (fun u : ℝ ↦ -(1 / u)) = (fun u : ℝ ↦ -(u⁻¹)) := by ext u; simp [one_div]
    rw [hfn]
    refine h1.congr_deriv ?_
    simp [one_div]
  have hint : IntervalIntegrable (fun t : ℝ ↦ (1 : ℝ) / t ^ 2) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    refine continuousOn_const.div (continuousOn_id.pow 2) fun x hx ↦ ?_
    exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le ha hx.1))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma integral_sq_Icc (a b : ℝ) :
    ∫ t in a..b, t ^ 2 = b ^ 3 / 3 - a ^ 3 / 3 := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3) (x ^ 2) x := by
    intro x _
    have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 3) (3 * x ^ 2) x := by
      simpa using (hasDerivAt_pow 3 x)
    refine (h1.div_const 3).congr_deriv ?_
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ 2) MeasureTheory.volume a b :=
    (continuous_id.pow 2).intervalIntegrable a b
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

private lemma integral_gAll_mid_le {C_em ε T₁ Tmax : ℝ} {X : ℕ} (U : Set ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hC_em : 0 < C_em)
    (hem1 : ∀ (M N : ℕ) (t : ℝ), 1 ≤ M → M ≤ N → t ≠ 0 →
      ‖∑ n ∈ Finset.Ioc M N, ((1 : ℝ) / (n : ℝ) : ℂ) * nit t n‖ ≤
        C_em * (1 / |t| + (1 + |t|) / (M : ℝ)))
    (hX_eps4 : 4 ≤ (X : ℝ) ^ (ε / 4))
    (hX_T₁ : T₁ ≤ (X : ℝ) ^ (ε / 8))
    (hprime_sum : ∑ p ∈ topPrimeRange X ε, (1 : ℝ) / (p : ℝ) ≤ 3)
    (hT₁ : 1 ≤ T₁) (hU_meas : MeasurableSet U) (hU_sub : U ⊆ Set.Icc T₁ Tmax) :
    ∫ t in U ∩ Set.Iic ((X : ℝ) ^ (ε / 8)), ‖dirPolyReal (gAll X ε) X t‖ ^ 2 ≤
      114 * C_em ^ 2 * (1 / T₁) := by
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hX0 : X = 0 := by
      have : (X : ℝ) < 1 := hlt
      exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast this)
    subst hX0
    simp [Real.zero_rpow (by linarith only [hε0] : ε / 4 ≠ 0)] at hX_eps4
    linarith only [hX_eps4]
  have hX1 : 1 ≤ X := by exact_mod_cast hX_ge1
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith only [hX_ge1]
  have hX_eps2 : 4 ≤ (X : ℝ) ^ (ε / 2) :=
    le_trans hX_eps4 (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith))
  set T_cut : ℝ := (X : ℝ) ^ (ε / 8)
  have hT_cut_pos : 0 < T_cut := Real.rpow_pos_of_pos hX_pos _
  have hT₁_pos : 0 < T₁ := by linarith
  have hpt : ∀ t ∈ Set.Icc T₁ T_cut,
      ‖dirPolyReal (gAll X ε) X t‖ ^ 2 ≤
        18 * C_em ^ 2 * (1 / t ^ 2) + 288 * C_em ^ 2 * (t ^ 2 / (X : ℝ) ^ (ε / 2)) := by
    intro t ht
    have ht1 : 1 ≤ t := le_trans hT₁ ht.1
    have ht_pos : 0 < t := by linarith
    have hinner : ∀ p ∈ topPrimeRange X ε,
        ‖∑ a ∈ Finset.Ioc (cofLo X ε p) (cofHi X ε p),
          ((1 : ℝ) / (a : ℝ) : ℂ) * nit t a‖ ≤
        C_em * (1 / t + 4 * t / (X : ℝ) ^ (ε / 4)) := by
      intro p _
      by_cases hMN : cofLo X ε p ≤ cofHi X ε p
      · have hfl_ge4 : 4 ≤ ⌊(X : ℝ) ^ (ε / 4)⌋₊ := Nat.le_floor hX_eps4
        have hM_ge4 : 4 ≤ cofLo X ε p := le_trans hfl_ge4 (le_max_left _ _)
        have hM_ge_half : (1 / 2 : ℝ) * (X : ℝ) ^ (ε / 4) ≤ (cofLo X ε p : ℝ) := by
          have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ (ε / 4))
          have hle : (⌊(X : ℝ) ^ (ε / 4)⌋₊ : ℝ) ≤ (cofLo X ε p : ℝ) :=
            Nat.cast_le.mpr (le_max_left _ _)
          linarith
        have hbd := hem1 (cofLo X ε p) (cofHi X ε p) t (by omega) hMN ht_pos.ne'
        rw [abs_of_pos ht_pos] at hbd
        refine le_trans hbd ?_
        apply mul_le_mul_of_nonneg_left _ hC_em.le
        have hterm2 : (1 + t) / (cofLo X ε p : ℝ) ≤ 4 * t / (X : ℝ) ^ (ε / 4) := by
          calc (1 + t) / (cofLo X ε p : ℝ)
              ≤ (2 * t) / ((1 / 2 : ℝ) * (X : ℝ) ^ (ε / 4)) :=
                div_le_div₀ (by linarith) (by linarith) (by positivity) hM_ge_half
            _ = 4 * t / (X : ℝ) ^ (ε / 4) := by ring
        linarith
      · push Not at hMN
        rw [Finset.Ioc_eq_empty_of_le hMN.le, Finset.sum_empty, norm_zero]
        positivity
    have hD_le : ‖dirPolyReal (gAll X ε) X t‖ ≤
        3 * C_em * (1 / t + 4 * t / (X : ℝ) ^ (ε / 4)) := by
      rw [dirPolyReal_gAll_factor hε0 hε1 hX_eps2 hX1 t]
      calc ‖∑ p ∈ topPrimeRange X ε,
              ((1 / (p : ℝ) : ℝ) : ℂ) * nit t p *
                ∑ a ∈ Finset.Ioc (cofLo X ε p) (cofHi X ε p),
                  ((1 : ℝ) / (a : ℝ) : ℂ) * nit t a‖
          ≤ ∑ p ∈ topPrimeRange X ε,
              ‖((1 / (p : ℝ) : ℝ) : ℂ) * nit t p *
                ∑ a ∈ Finset.Ioc (cofLo X ε p) (cofHi X ε p),
                  ((1 : ℝ) / (a : ℝ) : ℂ) * nit t a‖ := norm_sum_le _ _
        _ ≤ ∑ p ∈ topPrimeRange X ε,
              ((1 : ℝ) / (p : ℝ)) * (C_em * (1 / t + 4 * t / (X : ℝ) ^ (ε / 4))) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ)), norm_nit, mul_one]
            exact mul_le_mul_of_nonneg_left (hinner p hp) (by positivity)
        _ = (∑ p ∈ topPrimeRange X ε, (1 : ℝ) / (p : ℝ)) *
              (C_em * (1 / t + 4 * t / (X : ℝ) ^ (ε / 4))) := (Finset.sum_mul ..).symm
        _ ≤ 3 * (C_em * (1 / t + 4 * t / (X : ℝ) ^ (ε / 4))) :=
            mul_le_mul_of_nonneg_right hprime_sum (by positivity)
        _ = 3 * C_em * (1 / t + 4 * t / (X : ℝ) ^ (ε / 4)) := by ring
    have hsq : ‖dirPolyReal (gAll X ε) X t‖ ^ 2 ≤
        (3 * C_em * (1 / t + 4 * t / (X : ℝ) ^ (ε / 4))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hD_le 2
    have hpow2 : ((X : ℝ) ^ (ε / 4)) ^ 2 = (X : ℝ) ^ (ε / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
      congr 1; ring
    have hsplit_sq : (1 / t + 4 * t / (X : ℝ) ^ (ε / 4)) ^ 2 ≤
        2 * (1 / t ^ 2) + 32 * (t ^ 2 / (X : ℝ) ^ (ε / 2)) := by
      have h1 : (1 / t + 4 * t / (X : ℝ) ^ (ε / 4)) ^ 2 ≤
          2 * (1 / t) ^ 2 + 2 * (4 * t / (X : ℝ) ^ (ε / 4)) ^ 2 := by
        nlinarith [sq_nonneg (1 / t - 4 * t / (X : ℝ) ^ (ε / 4))]
      have h2 : (1 / t) ^ 2 = 1 / t ^ 2 := by ring
      have h3 : (4 * t / (X : ℝ) ^ (ε / 4)) ^ 2 = 16 * (t ^ 2 / (X : ℝ) ^ (ε / 2)) := by
        rw [div_pow, hpow2]; ring
      linarith
    have h9 : (3 * C_em * (1 / t + 4 * t / (X : ℝ) ^ (ε / 4))) ^ 2 =
        9 * C_em ^ 2 * (1 / t + 4 * t / (X : ℝ) ^ (ε / 4)) ^ 2 := by ring
    nlinarith [sq_nonneg C_em]
  have hsub_mid : U ∩ Set.Iic T_cut ⊆ Set.Icc T₁ T_cut :=
    fun t ht ↦ ⟨(hU_sub ht.1).1, ht.2⟩
  let g : ℝ → ℝ := fun t ↦
    18 * C_em ^ 2 * (1 / t ^ 2) + 288 * C_em ^ 2 * (t ^ 2 / (X : ℝ) ^ (ε / 2))
  have hg_cont : ContinuousOn g (Set.Icc T₁ T_cut) := by
    refine ContinuousOn.add ?_ ?_
    · refine continuousOn_const.mul (continuousOn_const.div (continuousOn_id.pow 2) fun x hx ↦ ?_)
      exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le hT₁_pos hx.1))
    · exact continuousOn_const.mul ((continuousOn_id.pow 2).div_const _)
  have hD_int_mid : MeasureTheory.IntegrableOn (fun t : ℝ ↦ ‖dirPolyReal (gAll X ε) X t‖ ^ 2)
      (U ∩ Set.Iic T_cut) :=
    (((continuous_dirPolyReal_local (gAll X ε) X).norm).pow 2).integrableOn_Icc.mono_set hsub_mid
  have hg_int_Icc : MeasureTheory.IntegrableOn g (Set.Icc T₁ T_cut) :=
    hg_cont.integrableOn_Icc
  have hstep1 : ∫ t in U ∩ Set.Iic T_cut, ‖dirPolyReal (gAll X ε) X t‖ ^ 2 ≤
      ∫ t in Set.Icc T₁ T_cut, g t := by
    calc ∫ t in U ∩ Set.Iic T_cut, ‖dirPolyReal (gAll X ε) X t‖ ^ 2
        ≤ ∫ t in U ∩ Set.Iic T_cut, g t :=
          MeasureTheory.setIntegral_mono_on hD_int_mid (hg_int_Icc.mono_set hsub_mid)
            (hU_meas.inter measurableSet_Iic) (fun t ht ↦ hpt t (hsub_mid ht))
      _ ≤ ∫ t in Set.Icc T₁ T_cut, g t :=
          MeasureTheory.setIntegral_mono_set hg_int_Icc
            (Filter.Eventually.of_forall fun t ↦ by dsimp only [g]; positivity)
            (Filter.Eventually.of_forall hsub_mid)
  have hint_g : ∫ t in Set.Icc T₁ T_cut, g t ≤ 114 * C_em ^ 2 * (1 / T₁) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hX_T₁]
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ 18 * C_em ^ 2 * (1 / t ^ 2))
        MeasureTheory.volume T₁ T_cut := by
      apply ContinuousOn.intervalIntegrable_of_Icc hX_T₁
      refine continuousOn_const.mul (continuousOn_const.div (continuousOn_id.pow 2) fun x hx ↦ ?_)
      exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le hT₁_pos hx.1))
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ 288 * C_em ^ 2 * (t ^ 2 / (X : ℝ) ^ (ε / 2)))
        MeasureTheory.volume T₁ T_cut :=
      (continuous_const.mul ((continuous_id.pow 2).div_const _)).intervalIntegrable T₁ T_cut
    change ∫ t in T₁..T_cut, (18 * C_em ^ 2 * (1 / t ^ 2) +
        288 * C_em ^ 2 * (t ^ 2 / (X : ℝ) ^ (ε / 2))) ≤ _
    rw [intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_const_mul,
      show (fun t : ℝ ↦ 288 * C_em ^ 2 * (t ^ 2 / (X : ℝ) ^ (ε / 2))) =
        fun t : ℝ ↦ (288 * C_em ^ 2 / (X : ℝ) ^ (ε / 2)) * t ^ 2 by ext t; ring,
      intervalIntegral.integral_const_mul,
      integral_inv_sq_Icc hT₁_pos hX_T₁, integral_sq_Icc T₁ T_cut]
    have hterm1 : 1 / T₁ - 1 / T_cut ≤ 1 / T₁ := by
      have : 0 ≤ 1 / T_cut := by positivity
      linarith
    have hT_cut3 : T_cut ^ 3 / (X : ℝ) ^ (ε / 2) = 1 / T_cut := by
      dsimp only [T_cut]
      have h1 : ((X : ℝ) ^ (ε / 8)) ^ 3 = (X : ℝ) ^ (3 * ε / 8) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; congr 1; ring
      rw [h1, ← Real.rpow_sub hX_pos, show 3 * ε / 8 - ε / 2 = -(ε / 8) by ring,
        Real.rpow_neg hX_pos.le, one_div]
    have hterm2 : (288 * C_em ^ 2 / (X : ℝ) ^ (ε / 2)) * (T_cut ^ 3 / 3 - T₁ ^ 3 / 3) ≤
        96 * C_em ^ 2 * (1 / T₁) := by
      have hsub_le : T_cut ^ 3 / 3 - T₁ ^ 3 / 3 ≤ T_cut ^ 3 / 3 := by
        linarith [show (0 : ℝ) ≤ T₁ ^ 3 / 3 by positivity]
      have h1 : (288 * C_em ^ 2 / (X : ℝ) ^ (ε / 2)) * (T_cut ^ 3 / 3 - T₁ ^ 3 / 3) ≤
          (288 * C_em ^ 2 / (X : ℝ) ^ (ε / 2)) * (T_cut ^ 3 / 3) :=
        mul_le_mul_of_nonneg_left hsub_le (by positivity)
      have h2 : (288 * C_em ^ 2 / (X : ℝ) ^ (ε / 2)) * (T_cut ^ 3 / 3) =
          96 * C_em ^ 2 * (1 / T_cut) := by
        calc (288 * C_em ^ 2 / (X : ℝ) ^ (ε / 2)) * (T_cut ^ 3 / 3)
            = 96 * C_em ^ 2 * (T_cut ^ 3 / (X : ℝ) ^ (ε / 2)) := by ring
          _ = 96 * C_em ^ 2 * (1 / T_cut) := by rw [hT_cut3]
      have h3 : 1 / T_cut ≤ 1 / T₁ := one_div_le_one_div_of_le hT₁_pos hX_T₁
      nlinarith [sq_nonneg C_em]
    nlinarith [sq_nonneg C_em]
  exact hstep1.trans hint_g

private lemma cofHi_le_eight_mul_cofLo {X p : ℕ} {ε : ℝ}
    (hp : 2 ≤ p) (hfl : 16 ≤ ⌊(X : ℝ) ^ (ε / 4)⌋₊) (hMN : cofLo X ε p < cofHi X ε p) :
    cofHi X ε p ≤ 8 * cofLo X ε p := by
  have hp_pos : 0 < p := by omega
  have hM_ge16 : 16 ≤ cofLo X ε p := le_trans hfl (le_max_left _ _)
  have hdiv_gt : 16 < 4 * X / p := lt_of_le_of_lt hM_ge16 (lt_of_lt_of_le hMN (min_le_right _ _))
  have h17p : 17 * p ≤ 4 * X := (Nat.le_div_iff_mul_le hp_pos).mp (by omega)
  have hp_le_Xm1 : p ≤ X - 1 := by omega
  set q : ℕ := (X - 1) / p
  have hq_ge1 : 1 ≤ q := (Nat.le_div_iff_mul_le hp_pos).mpr (by simpa using hp_le_Xm1)
  have hX_le : X ≤ (q + 1) * p := by
    have hmod : p * q + (X - 1) % p = X - 1 := Nat.div_add_mod (X - 1) p
    have hlt := Nat.mod_lt (X - 1) hp_pos
    have : X - 1 < (q + 1) * p := by nlinarith
    omega
  have h4X_le : 4 * X ≤ 8 * q * p := by nlinarith
  have hdiv_le : 4 * X / p ≤ 8 * q := Nat.div_le_of_le_mul (by rw [mul_comm p]; exact h4X_le)
  exact le_trans (min_le_right _ _) (le_trans hdiv_le (Nat.mul_le_mul_left 8 (le_max_right _ _)))

private lemma sum_Ioc_dyadic_split {M N : ℕ} (hN8 : N ≤ 8 * M) (f : ℕ → ℂ) :
    ∑ a ∈ Finset.Ioc M N, f a =
      (∑ a ∈ Finset.Ioc M (min N (2 * M)), f a) +
      (∑ a ∈ Finset.Ioc (2 * M) (min N (4 * M)), f a) +
      (∑ a ∈ Finset.Ioc (4 * M) (min N (8 * M)), f a) := by
  have hunion : Finset.Ioc M N =
      (Finset.Ioc M (min N (2 * M)) ∪ Finset.Ioc (2 * M) (min N (4 * M))) ∪
      Finset.Ioc (4 * M) (min N (8 * M)) := by
    ext a
    simp only [Finset.mem_Ioc, Finset.mem_union, le_min_iff]
    omega
  have hd1 : Disjoint (Finset.Ioc M (min N (2 * M))) (Finset.Ioc (2 * M) (min N (4 * M))) := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    simp only [Finset.mem_Ioc, le_min_iff] at h1 h2
    omega
  have hd2 : Disjoint (Finset.Ioc M (min N (2 * M)) ∪ Finset.Ioc (2 * M) (min N (4 * M)))
      (Finset.Ioc (4 * M) (min N (8 * M))) := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    simp only [Finset.mem_union, Finset.mem_Ioc, le_min_iff] at h1 h2
    omega
  rw [hunion, Finset.sum_union hd2, Finset.sum_union hd1]

private lemma dyadic_piece_hi_bound {ε δ_zeta C_em C_zeta : ℝ} {K X A N' : ℕ} {t : ℝ}
    (hε0 : 0 < ε) (hC_em : 0 < C_em) (hC_zeta : 0 < C_zeta) (hδz : 0 < δ_zeta)
    (hK_ge : 4 / ε + 2 ≤ (K : ℝ))
    (hem1 : ∀ (M N : ℕ) (s : ℝ), 1 ≤ M → M ≤ N → s ≠ 0 →
      ‖∑ n ∈ Finset.Ioc M N, ((1 : ℝ) / (n : ℝ) : ℂ) * nit s n‖ ≤
        C_em * (1 / |s| + (1 + |s|) / (M : ℝ)))
    (hzeta : ∀ (A₀ M N : ℕ) (s : ℝ),
      4 ≤ A₀ → A₀ ≤ M → M ≤ N → N ≤ 2 * A₀ →
      (A₀ : ℝ) ^ ((1 : ℝ) / 2) ≤ |s| → |s| ≤ (A₀ : ℝ) ^ K →
      ‖∑ n ∈ Finset.Ioc M N, ((1 : ℝ) / (n : ℝ) : ℂ) * nit s n‖ ≤ C_zeta * (A₀ : ℝ) ^ (-δ_zeta))
    (hX_ge1 : (1 : ℝ) ≤ (X : ℝ))
    (hX_2K : (2 : ℝ) ^ K ≤ (X : ℝ) ^ (ε / 2))
    (hA4 : 4 ≤ A) (hAN' : A ≤ N') (hN'2A : N' ≤ 2 * A)
    (hA_lo : (1 / 2 : ℝ) * (X : ℝ) ^ (ε / 4) ≤ (A : ℝ))
    (ht_lo : (X : ℝ) ^ (ε / 8) ≤ t) (ht_hi : t ≤ (X : ℝ)) :
    ‖∑ a ∈ Finset.Ioc A N', ((1 : ℝ) / (a : ℝ) : ℂ) * nit t a‖ ≤
      max (5 * C_em) (C_zeta * (2 : ℝ) ^ δ_zeta) *
        (X : ℝ) ^ (-(min (ε / 8) (ε * δ_zeta / 4))) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have ht_pos : 0 < t := lt_of_lt_of_le (Real.rpow_pos_of_pos hX_pos _) ht_lo
  have ht_ge1 : 1 ≤ t := le_trans (Real.one_le_rpow hX_ge1 (by linarith)) ht_lo
  set η₀ : ℝ := min (ε / 8) (ε * δ_zeta / 4)
  set C_piece : ℝ := max (5 * C_em) (C_zeta * (2 : ℝ) ^ δ_zeta)
  by_cases htsqrt : t < (A : ℝ) ^ ((1 : ℝ) / 2)
  · have hbd := hem1 A N' t (by omega) hAN' ht_pos.ne'
    rw [abs_of_pos ht_pos] at hbd
    have h1 : 1 / t ≤ (X : ℝ) ^ (-η₀) := by
      calc 1 / t ≤ 1 / (X : ℝ) ^ (ε / 8) :=
            one_div_le_one_div_of_le (Real.rpow_pos_of_pos hX_pos _) ht_lo
        _ = (X : ℝ) ^ (-(ε / 8)) := by rw [Real.rpow_neg hX_pos.le, one_div]
        _ ≤ (X : ℝ) ^ (-η₀) :=
            Real.rpow_le_rpow_of_exponent_le hX_ge1 (neg_le_neg (min_le_left _ _))
    have h2 : (1 + t) / (A : ℝ) ≤ 4 * (X : ℝ) ^ (-η₀) := by
      have hnum : 1 + t ≤ 2 * (A : ℝ) ^ ((1 : ℝ) / 2) := by linarith
      have hA_inv : (A : ℝ) ^ ((1 : ℝ) / 2) / (A : ℝ) = (A : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hA_pos]
        congr 1; norm_num
      have hA_pow : (A : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * (X : ℝ) ^ (-(ε / 8)) := by
        have hstep1 : (A : ℝ) ^ (-(1 / 2 : ℝ)) ≤
            ((1 / 2 : ℝ) * (X : ℝ) ^ (ε / 4)) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hA_lo (by norm_num)
        have hstep2 : ((1 / 2 : ℝ) * (X : ℝ) ^ (ε / 4)) ^ (-(1 / 2 : ℝ)) =
            (2 : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ (-(ε / 8)) := by
          rw [Real.mul_rpow (by norm_num) (by positivity),
            ← Real.rpow_mul hX_pos.le, show (ε / 4) * (-(1 / 2 : ℝ)) = -(ε / 8) by ring,
            one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg]
        have h2sqrt : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 := by
          conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        calc (A : ℝ) ^ (-(1 / 2 : ℝ))
            ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ (-(ε / 8)) := by linarith
          _ ≤ 2 * (X : ℝ) ^ (-(ε / 8)) :=
              mul_le_mul_of_nonneg_right h2sqrt (by positivity)
      have hX_η : (X : ℝ) ^ (-(ε / 8)) ≤ (X : ℝ) ^ (-η₀) :=
        Real.rpow_le_rpow_of_exponent_le hX_ge1 (neg_le_neg (min_le_left _ _))
      calc (1 + t) / (A : ℝ)
          ≤ (2 * (A : ℝ) ^ ((1 : ℝ) / 2)) / (A : ℝ) :=
            div_le_div_of_nonneg_right hnum hA_pos.le
        _ = 2 * ((A : ℝ) ^ ((1 : ℝ) / 2) / (A : ℝ)) := by ring
        _ = 2 * (A : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hA_inv]
        _ ≤ 2 * (2 * (X : ℝ) ^ (-(ε / 8))) := by linarith
        _ ≤ 4 * (X : ℝ) ^ (-η₀) := by linarith
    calc ‖∑ a ∈ Finset.Ioc A N', ((1 : ℝ) / (a : ℝ) : ℂ) * nit t a‖
        ≤ C_em * (1 / t + (1 + t) / (A : ℝ)) := hbd
      _ ≤ C_em * ((X : ℝ) ^ (-η₀) + 4 * (X : ℝ) ^ (-η₀)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC_em.le
      _ = 5 * C_em * (X : ℝ) ^ (-η₀) := by ring
      _ ≤ C_piece * (X : ℝ) ^ (-η₀) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · push Not at htsqrt
    have ht_lo' : (A : ℝ) ^ ((1 : ℝ) / 2) ≤ |t| := by rwa [abs_of_pos ht_pos]
    have ht_hi' : |t| ≤ (A : ℝ) ^ K := by
      rw [abs_of_pos ht_pos]
      have hK_exp : 1 + ε / 2 ≤ (K : ℝ) * (ε / 4) := by
        have := mul_le_mul_of_nonneg_right hK_ge (show (0 : ℝ) ≤ ε / 4 by linarith)
        have hcalc : (4 / ε + 2) * (ε / 4) = 1 + ε / 2 := by field_simp [hε0.ne']; ring
        linarith
      have hpow_ge : (2 : ℝ) ^ K * (X : ℝ) ≤ ((X : ℝ) ^ (ε / 4)) ^ K := by
        calc (2 : ℝ) ^ K * (X : ℝ)
            ≤ (X : ℝ) ^ (ε / 2) * (X : ℝ) :=
              mul_le_mul_of_nonneg_right hX_2K hX_pos.le
          _ = (X : ℝ) ^ (1 + ε / 2) := by
              rw [add_comm, Real.rpow_add hX_pos, Real.rpow_one]
          _ ≤ (X : ℝ) ^ ((K : ℝ) * (ε / 4)) :=
              Real.rpow_le_rpow_of_exponent_le hX_ge1 hK_exp
          _ = ((X : ℝ) ^ (ε / 4)) ^ K := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le, mul_comm]
      have hX_le_halfK : (X : ℝ) ≤ ((1 / 2 : ℝ) * (X : ℝ) ^ (ε / 4)) ^ K := by
        rw [mul_pow, one_div, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
        linarith
      exact le_trans ht_hi (le_trans hX_le_halfK (pow_le_pow_left₀ (by positivity) hA_lo K))
    have hbd := hzeta A A N' t hA4 le_rfl hAN' hN'2A ht_lo' ht_hi'
    have hA_pow : (A : ℝ) ^ (-δ_zeta) ≤ (2 : ℝ) ^ δ_zeta * (X : ℝ) ^ (-η₀) := by
      have h1 : (A : ℝ) ^ (-δ_zeta) ≤ ((1 / 2 : ℝ) * (X : ℝ) ^ (ε / 4)) ^ (-δ_zeta) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hA_lo (by linarith)
      have h2 : ((1 / 2 : ℝ) * (X : ℝ) ^ (ε / 4)) ^ (-δ_zeta) =
          (2 : ℝ) ^ δ_zeta * (X : ℝ) ^ (-(ε * δ_zeta / 4)) := by
        rw [Real.mul_rpow (by norm_num) (by positivity),
          ← Real.rpow_mul hX_pos.le, show (ε / 4) * (-δ_zeta) = -(ε * δ_zeta / 4) by ring,
          one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg]
      have h3 : (X : ℝ) ^ (-(ε * δ_zeta / 4)) ≤ (X : ℝ) ^ (-η₀) :=
        Real.rpow_le_rpow_of_exponent_le hX_ge1 (neg_le_neg (min_le_right _ _))
      calc (A : ℝ) ^ (-δ_zeta)
          ≤ (2 : ℝ) ^ δ_zeta * (X : ℝ) ^ (-(ε * δ_zeta / 4)) := by linarith
        _ ≤ (2 : ℝ) ^ δ_zeta * (X : ℝ) ^ (-η₀) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
    calc ‖∑ a ∈ Finset.Ioc A N', ((1 : ℝ) / (a : ℝ) : ℂ) * nit t a‖
        ≤ C_zeta * (A : ℝ) ^ (-δ_zeta) := hbd
      _ ≤ C_zeta * ((2 : ℝ) ^ δ_zeta * (X : ℝ) ^ (-η₀)) :=
          mul_le_mul_of_nonneg_left hA_pow hC_zeta.le
      _ = C_zeta * (2 : ℝ) ^ δ_zeta * (X : ℝ) ^ (-η₀) := by ring
      _ ≤ C_piece * (X : ℝ) ^ (-η₀) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma norm_dirPolyReal_gAll_hi_le {ε δ_zeta C_em C_zeta : ℝ} {K X : ℕ} {t : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hC_em : 0 < C_em) (hC_zeta : 0 < C_zeta) (hδz : 0 < δ_zeta)
    (hK_ge : 4 / ε + 2 ≤ (K : ℝ))
    (hem1 : ∀ (M N : ℕ) (s : ℝ), 1 ≤ M → M ≤ N → s ≠ 0 →
      ‖∑ n ∈ Finset.Ioc M N, ((1 : ℝ) / (n : ℝ) : ℂ) * nit s n‖ ≤
        C_em * (1 / |s| + (1 + |s|) / (M : ℝ)))
    (hzeta : ∀ (A₀ M N : ℕ) (s : ℝ),
      4 ≤ A₀ → A₀ ≤ M → M ≤ N → N ≤ 2 * A₀ →
      (A₀ : ℝ) ^ ((1 : ℝ) / 2) ≤ |s| → |s| ≤ (A₀ : ℝ) ^ K →
      ‖∑ n ∈ Finset.Ioc M N, ((1 : ℝ) / (n : ℝ) : ℂ) * nit s n‖ ≤ C_zeta * (A₀ : ℝ) ^ (-δ_zeta))
    (hX_eps4 : 16 ≤ (X : ℝ) ^ (ε / 4))
    (hX_2K : (2 : ℝ) ^ K ≤ (X : ℝ) ^ (ε / 2))
    (hprime_sum : ∑ p ∈ topPrimeRange X ε, (1 : ℝ) / (p : ℝ) ≤ 3)
    (ht_lo : (X : ℝ) ^ (ε / 8) ≤ t) (ht_hi : t ≤ (X : ℝ)) :
    ‖dirPolyReal (gAll X ε) X t‖ ≤
      9 * max (5 * C_em) (C_zeta * (2 : ℝ) ^ δ_zeta) *
        (X : ℝ) ^ (-(min (ε / 8) (ε * δ_zeta / 4))) := by
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hX0 : X = 0 := by exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast hlt)
    subst hX0
    simp [Real.zero_rpow (by linarith : ε / 4 ≠ 0)] at hX_eps4
    linarith
  have hX1 : 1 ≤ X := by exact_mod_cast hX_ge1
  have hX_eps2 : 4 ≤ (X : ℝ) ^ (ε / 2) :=
    le_trans (by linarith : (4 : ℝ) ≤ (X : ℝ) ^ (ε / 4))
      (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith))
  set C_piece : ℝ := max (5 * C_em) (C_zeta * (2 : ℝ) ^ δ_zeta)
  set η₀ : ℝ := min (ε / 8) (ε * δ_zeta / 4)
  have hC_piece_nn : 0 ≤ C_piece := le_trans (by positivity) (le_max_left _ _)
  have hinner : ∀ p ∈ topPrimeRange X ε,
      ‖∑ a ∈ Finset.Ioc (cofLo X ε p) (cofHi X ε p),
        ((1 : ℝ) / (a : ℝ) : ℂ) * nit t a‖ ≤ 3 * C_piece * (X : ℝ) ^ (-η₀) := by
    intro p hp
    have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
    set M := cofLo X ε p
    set N := cofHi X ε p
    by_cases hMN : M < N
    · have hfl16 : 16 ≤ ⌊(X : ℝ) ^ (ε / 4)⌋₊ := Nat.le_floor hX_eps4
      have hM16 : 16 ≤ M := le_trans hfl16 (le_max_left _ _)
      have hM_lo : (1 / 2 : ℝ) * (X : ℝ) ^ (ε / 4) ≤ (M : ℝ) := by
        have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ (ε / 4))
        have hle : (⌊(X : ℝ) ^ (ε / 4)⌋₊ : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
        linarith
      have hN8 : N ≤ 8 * M := cofHi_le_eight_mul_cofLo hp2 hfl16 hMN
      rw [sum_Ioc_dyadic_split hN8]
      have hpiece : ∀ A : ℕ, M ≤ A →
          ‖∑ a ∈ Finset.Ioc A (min N (2 * A)), ((1 : ℝ) / (a : ℝ) : ℂ) * nit t a‖ ≤
            C_piece * (X : ℝ) ^ (-η₀) := by
        intro A hMA
        by_cases hle : A ≤ min N (2 * A)
        · exact dyadic_piece_hi_bound hε0 hC_em hC_zeta hδz hK_ge hem1 hzeta hX_ge1 hX_2K
            (by omega) hle (min_le_right _ _)
            (le_trans hM_lo (Nat.cast_le.mpr hMA)) ht_lo ht_hi
        · push Not at hle
          rw [Finset.Ioc_eq_empty_of_le hle.le, Finset.sum_empty, norm_zero]
          positivity
      have hp1 := hpiece M le_rfl
      have hp2' : ‖∑ a ∈ Finset.Ioc (2 * M) (min N (4 * M)),
          ((1 : ℝ) / (a : ℝ) : ℂ) * nit t a‖ ≤ C_piece * (X : ℝ) ^ (-η₀) := by
        simpa [show 2 * (2 * M) = 4 * M by ring] using hpiece (2 * M) (by omega)
      have hp3 : ‖∑ a ∈ Finset.Ioc (4 * M) (min N (8 * M)),
          ((1 : ℝ) / (a : ℝ) : ℂ) * nit t a‖ ≤ C_piece * (X : ℝ) ^ (-η₀) := by
        simpa [show 2 * (4 * M) = 8 * M by ring] using hpiece (4 * M) (by omega)
      have htri1 := norm_add_le
        ((∑ a ∈ Finset.Ioc M (min N (2 * M)), ((1 : ℝ) / (a : ℝ) : ℂ) * nit t a) +
         ∑ a ∈ Finset.Ioc (2 * M) (min N (4 * M)), ((1 : ℝ) / (a : ℝ) : ℂ) * nit t a)
        (∑ a ∈ Finset.Ioc (4 * M) (min N (8 * M)), ((1 : ℝ) / (a : ℝ) : ℂ) * nit t a)
      have htri2 := norm_add_le
        (∑ a ∈ Finset.Ioc M (min N (2 * M)), ((1 : ℝ) / (a : ℝ) : ℂ) * nit t a)
        (∑ a ∈ Finset.Ioc (2 * M) (min N (4 * M)), ((1 : ℝ) / (a : ℝ) : ℂ) * nit t a)
      linarith
    · push Not at hMN
      rw [Finset.Ioc_eq_empty_of_le hMN, Finset.sum_empty, norm_zero]
      positivity
  rw [dirPolyReal_gAll_factor hε0 hε1 hX_eps2 hX1 t]
  calc ‖∑ p ∈ topPrimeRange X ε,
          ((1 / (p : ℝ) : ℝ) : ℂ) * nit t p *
            ∑ a ∈ Finset.Ioc (cofLo X ε p) (cofHi X ε p),
              ((1 : ℝ) / (a : ℝ) : ℂ) * nit t a‖
      ≤ ∑ p ∈ topPrimeRange X ε,
          ‖((1 / (p : ℝ) : ℝ) : ℂ) * nit t p *
            ∑ a ∈ Finset.Ioc (cofLo X ε p) (cofHi X ε p),
              ((1 : ℝ) / (a : ℝ) : ℂ) * nit t a‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ topPrimeRange X ε,
          ((1 : ℝ) / (p : ℝ)) * (3 * C_piece * (X : ℝ) ^ (-η₀)) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ)), norm_nit, mul_one]
        exact mul_le_mul_of_nonneg_left (hinner p hp) (by positivity)
    _ = (∑ p ∈ topPrimeRange X ε, (1 : ℝ) / (p : ℝ)) * (3 * C_piece * (X : ℝ) ^ (-η₀)) :=
        (Finset.sum_mul ..).symm
    _ ≤ 3 * (3 * C_piece * (X : ℝ) ^ (-η₀)) :=
        mul_le_mul_of_nonneg_right hprime_sum (by positivity)
    _ = 9 * C_piece * (X : ℝ) ^ (-η₀) := by ring

private lemma integral_gAll_hi_le {ε αTop δ_zeta C_em C_zeta ρ T₁ Tmax : ℝ} {K X : ℕ}
    (U : Set ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hC_em : 0 < C_em) (hC_zeta : 0 < C_zeta) (hδz : 0 < δ_zeta) (hρ : 0 < ρ)
    (hK_ge : 4 / ε + 2 ≤ (K : ℝ))
    (hα_le : αTop ≤ min (ε / 8) (ε * δ_zeta / 4) / 2)
    (hem1 : ∀ (M N : ℕ) (s : ℝ), 1 ≤ M → M ≤ N → s ≠ 0 →
      ‖∑ n ∈ Finset.Ioc M N, ((1 : ℝ) / (n : ℝ) : ℂ) * nit s n‖ ≤
        C_em * (1 / |s| + (1 + |s|) / (M : ℝ)))
    (hzeta : ∀ (A₀ M N : ℕ) (s : ℝ),
      4 ≤ A₀ → A₀ ≤ M → M ≤ N → N ≤ 2 * A₀ →
      (A₀ : ℝ) ^ ((1 : ℝ) / 2) ≤ |s| → |s| ≤ (A₀ : ℝ) ^ K →
      ‖∑ n ∈ Finset.Ioc M N, ((1 : ℝ) / (n : ℝ) : ℂ) * nit s n‖ ≤ C_zeta * (A₀ : ℝ) ^ (-δ_zeta))
    (hX_eps4 : 16 ≤ (X : ℝ) ^ (ε / 4))
    (hX_2K : (2 : ℝ) ^ K ≤ (X : ℝ) ^ (ε / 2))
    (hX_hi : 4 * (9 * max (5 * C_em) (C_zeta * (2 : ℝ) ^ δ_zeta)) ^ 2 / ρ ≤
      (X : ℝ) ^ (min (ε / 8) (ε * δ_zeta / 4) / 2))
    (hX_ρ : 8 / ρ ≤ (X : ℝ))
    (hprime_sum : ∑ p ∈ topPrimeRange X ε, (1 : ℝ) / (p : ℝ) ≤ 3)
    (hT₁ : 1 ≤ T₁) (hTmax : Tmax ≤ (X : ℝ))
    (hU_meas : MeasurableSet U) (hU_sub : U ⊆ Set.Icc T₁ Tmax)
    (hU_card : ∀ W : Finset ℝ, WellSpaced W → (∀ t ∈ W, t ∈ U) →
      (W.card : ℝ) ≤ (X : ℝ) ^ (3 * αTop)) :
    ∫ t in U ∩ Set.Ioi ((X : ℝ) ^ (ε / 8)), ‖dirPolyReal (gAll X ε) X t‖ ^ 2 ≤ ρ := by
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hX0 : X = 0 := by exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast hlt)
    subst hX0
    simp [Real.zero_rpow (by linarith only [hε0] : ε / 4 ≠ 0)] at hX_eps4
    linarith only [hX_eps4]
  have hX1 : 1 ≤ X := by exact_mod_cast hX_ge1
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith only [hX_ge1]
  set T_cut : ℝ := (X : ℝ) ^ (ε / 8)
  set η₀ : ℝ := min (ε / 8) (ε * δ_zeta / 4)
  set C_piece : ℝ := max (5 * C_em) (C_zeta * (2 : ℝ) ^ δ_zeta)
  have hC_piece_nn : 0 ≤ C_piece := le_trans (by positivity) (le_max_left _ _)
  obtain ⟨W_even, W_odd, hWe_ws, hWo_ws, hWe_sub, hWo_sub, hdisc⟩ :=
    integral_le_wellSpaced_sum (continuous_dirPolyReal_local (gAll X ε) X)
      hX1 hT₁ hTmax (hU_meas.inter measurableSet_Ioi)
      (Set.inter_subset_left.trans hU_sub)
  have hW_bd : ∀ W : Finset ℝ, WellSpaced W → (∀ t ∈ W, t ∈ U ∩ Set.Ioi T_cut) →
      ∑ t ∈ W, ‖dirPolyReal (gAll X ε) X t‖ ^ 2 ≤
        (9 * C_piece) ^ 2 * (X : ℝ) ^ (-(η₀ / 2)) := by
    intro W hW_ws hW_sub
    have hpt : ∀ t ∈ W, ‖dirPolyReal (gAll X ε) X t‖ ^ 2 ≤
        (9 * C_piece) ^ 2 * (X : ℝ) ^ (-(2 * η₀)) := by
      intro t ht
      have ht_mem := hW_sub t ht
      have ht_lo : (X : ℝ) ^ (ε / 8) ≤ t := le_of_lt ht_mem.2
      have ht_hi : t ≤ (X : ℝ) := le_trans (hU_sub ht_mem.1).2 hTmax
      have h1 := norm_dirPolyReal_gAll_hi_le hε0 hε1 hC_em hC_zeta hδz hK_ge hem1 hzeta
        hX_eps4 hX_2K hprime_sum ht_lo ht_hi
      have hsq : ‖dirPolyReal (gAll X ε) X t‖ ^ 2 ≤
          (9 * C_piece * (X : ℝ) ^ (-η₀)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hpow : ((X : ℝ) ^ (-η₀)) ^ 2 = (X : ℝ) ^ (-(2 * η₀)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
        congr 1; ring
      calc ‖dirPolyReal (gAll X ε) X t‖ ^ 2
          ≤ (9 * C_piece * (X : ℝ) ^ (-η₀)) ^ 2 := hsq
        _ = (9 * C_piece) ^ 2 * ((X : ℝ) ^ (-η₀)) ^ 2 := by ring
        _ = (9 * C_piece) ^ 2 * (X : ℝ) ^ (-(2 * η₀)) := by rw [hpow]
    have hcard : (W.card : ℝ) ≤ (X : ℝ) ^ (3 * αTop) :=
      hU_card W hW_ws fun t ht ↦ (hW_sub t ht).1
    calc ∑ t ∈ W, ‖dirPolyReal (gAll X ε) X t‖ ^ 2
        ≤ ∑ _t ∈ W, ((9 * C_piece) ^ 2 * (X : ℝ) ^ (-(2 * η₀))) := Finset.sum_le_sum hpt
      _ = (W.card : ℝ) * ((9 * C_piece) ^ 2 * (X : ℝ) ^ (-(2 * η₀))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (X : ℝ) ^ (3 * αTop) * ((9 * C_piece) ^ 2 * (X : ℝ) ^ (-(2 * η₀))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (9 * C_piece) ^ 2 * ((X : ℝ) ^ (3 * αTop) * (X : ℝ) ^ (-(2 * η₀))) := by ring
      _ = (9 * C_piece) ^ 2 * (X : ℝ) ^ (3 * αTop - 2 * η₀) := by
          rw [← Real.rpow_add hX_pos, sub_eq_add_neg]
      _ ≤ (9 * C_piece) ^ 2 * (X : ℝ) ^ (-(η₀ / 2)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith only [hα_le])) (by positivity)
  have hWe_bd := hW_bd W_even hWe_ws hWe_sub
  have hWo_bd := hW_bd W_odd hWo_ws hWo_sub
  have hterm_main : 2 * ((9 * C_piece) ^ 2 * (X : ℝ) ^ (-(η₀ / 2))) ≤ ρ / 2 := by
    have hXη_pos : 0 < (X : ℝ) ^ (η₀ / 2) := Real.rpow_pos_of_pos hX_pos _
    have hmul : 4 * (9 * C_piece) ^ 2 ≤ ρ * (X : ℝ) ^ (η₀ / 2) := by
      simpa [mul_comm] using (div_le_iff₀ hρ).mp hX_hi
    rw [Real.rpow_neg hX_pos.le, ← div_eq_mul_inv]
    have hrew : 2 * ((9 * C_piece) ^ 2 / (X : ℝ) ^ (η₀ / 2)) =
        (2 * (9 * C_piece) ^ 2) / (X : ℝ) ^ (η₀ / 2) := by ring
    rw [hrew, div_le_iff₀ hXη_pos]
    linarith only [hmul]
  have hterm_err : 4 / (X : ℝ) ≤ ρ / 2 := by
    rw [div_le_iff₀ hX_pos]
    have h8 : 8 ≤ (X : ℝ) * ρ := (div_le_iff₀ hρ).mp hX_ρ
    linarith only [h8]
  linarith only [hdisc, hWe_bd, hWo_bd, hterm_main, hterm_err]

/-
## Section 5: Main Public Theorem (`integral_U_small`)
-/

/-- Mean-square upper bound on `∫ t in U, ‖dirPolyReal (gGood L) X t‖ ^ 2` over any sparse
frequency set `U ⊆ [T₁, Tmax]` whose 1-well-spaced subsets have size at most `X ^ (3 * αTop)`. -/
theorem integral_U_small {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∃ (αTop C_U : ℝ), 0 < αTop ∧ αTop < 1 / 20 ∧ 0 < C_U ∧
      ∀ {ρ K_cut T₁ : ℝ}, 0 < ρ → ρ < 1 / 4 → 1 ≤ K_cut → 1 ≤ T₁ →
        ∃ X₀ : ℕ, ∀ {X h : ℕ} {Tmax : ℝ} (L : ScaleLadder X ε αTop) (U : Set ℝ),
          X₀ ≤ X → T₁ ≤ Tmax → Tmax ≤ (X : ℝ) →
          L.Bounds h ρ K_cut →
          MeasurableSet U → U ⊆ Set.Icc T₁ Tmax →
          (∀ W : Finset ℝ, WellSpaced W → (∀ t ∈ W, t ∈ U) →
            (W.card : ℝ) ≤ (X : ℝ) ^ (3 * αTop)) →
          ∫ t in U, ‖dirPolyReal (gGood L) X t‖ ^ 2 ≤ C_U * (ρ + 1 / T₁) := by
  let K : ℕ := ⌈4 / ε⌉₊ + 2
  have hK2 : 2 ≤ K := by omega
  have hK_ge : 4 / ε + 2 ≤ (K : ℝ) := by
    have hceil : 4 / ε ≤ (⌈4 / ε⌉₊ : ℝ) := Nat.le_ceil (4 / ε)
    simp only [K, Nat.cast_add, Nat.cast_ofNat]
    linarith
  obtain ⟨δ_zeta, C_zeta, hδz, hCz, hzeta⟩ := zeta_poly_power_saving K hK2
  obtain ⟨C_em, hC_em, hem1⟩ := dirichlet_zeta_em1
  obtain ⟨C_HM, hC_HM, hHM⟩ := halasz_montgomery_short_Icc4
  obtain ⟨C_bad, hC_bad, hgBad_sum⟩ := gBad_sum_le
  obtain ⟨X_mert, hX_mert⟩ := topPrimeRange_recip_sum_le hε0 hε1
  let η₀ : ℝ := min (ε / 8) (ε * δ_zeta / 4)
  have hη₀_pos : 0 < η₀ := lt_min (by linarith) (by positivity)
  let αTop : ℝ := min (1 / 30) (η₀ / 2)
  have hα_pos : 0 < αTop := lt_min (by norm_num) (by linarith)
  have hα_lt : αTop < 1 / 20 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h3α_le : 3 * αTop ≤ 1 / 3 := by
    have : αTop ≤ 1 / 30 := min_le_left _ _
    linarith
  have hα_le_η : αTop ≤ η₀ / 2 := min_le_right _ _
  let C_U : ℝ := max (8 * C_HM * C_bad + 4) (228 * C_em ^ 2)
  have hC_U_pos : 0 < C_U := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨αTop, C_U, hα_pos, hα_lt, hC_U_pos, ?_⟩
  intro ρ K_cut T₁ hρ0 hρ1 _hK_cut hT₁
  let C_piece : ℝ := max (5 * C_em) (C_zeta * (2 : ℝ) ^ δ_zeta)
  have htend_eps4 : Filter.Tendsto (fun X : ℕ ↦ (X : ℝ) ^ (ε / 4)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < ε / 4)).comp tendsto_natCast_atTop_atTop
  have htend_eps8 : Filter.Tendsto (fun X : ℕ ↦ (X : ℝ) ^ (ε / 8)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < ε / 8)).comp tendsto_natCast_atTop_atTop
  have htend_eps2 : Filter.Tendsto (fun X : ℕ ↦ (X : ℝ) ^ (ε / 2)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < ε / 2)).comp tendsto_natCast_atTop_atTop
  have htend_η : Filter.Tendsto (fun X : ℕ ↦ (X : ℝ) ^ (η₀ / 2)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < η₀ / 2)).comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ X : ℕ in Filter.atTop,
      4 ≤ X ∧
      X_mert ≤ X ∧
      8 / ρ ≤ (X : ℝ) ∧
      16 ≤ (X : ℝ) ^ (ε / 4) ∧
      T₁ ≤ (X : ℝ) ^ (ε / 8) ∧
      (2 : ℝ) ^ K ≤ (X : ℝ) ^ (ε / 2) ∧
      4 * (9 * C_piece) ^ 2 / ρ ≤ (X : ℝ) ^ (η₀ / 2) := by
    filter_upwards [Filter.eventually_ge_atTop 4,
      Filter.eventually_ge_atTop X_mert,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (8 / ρ),
      htend_eps4.eventually_ge_atTop 16,
      htend_eps8.eventually_ge_atTop T₁,
      htend_eps2.eventually_ge_atTop ((2 : ℝ) ^ K),
      htend_η.eventually_ge_atTop (4 * (9 * C_piece) ^ 2 / ρ)]
      with X h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X₀, hX₀⟩ := hev
  refine ⟨X₀, fun {X h Tmax} L U hX _hT hTmax hB hU_meas hU_sub hU_card ↦ ?_⟩
  obtain ⟨hX4, hXmert, hX_ρ8, hX_eps4, hX_T₁, hX_2K, hX_hi⟩ := hX₀ X hX
  have hprime_sum : ∑ p ∈ topPrimeRange X ε, (1 : ℝ) / (p : ℝ) ≤ 3 := hX_mert X hXmert
  -- Step 1: Split `gGood = gAll - gBad`
  have hint_good : MeasureTheory.IntegrableOn (fun t : ℝ ↦ ‖dirPolyReal (gGood L) X t‖ ^ 2) U :=
    (((continuous_dirPolyReal_local (gGood L) X).norm).pow 2).integrableOn_Icc.mono_set hU_sub
  have hint_all : MeasureTheory.IntegrableOn (fun t : ℝ ↦ ‖dirPolyReal (gAll X ε) X t‖ ^ 2) U :=
    (((continuous_dirPolyReal_local (gAll X ε) X).norm).pow 2).integrableOn_Icc.mono_set hU_sub
  have hint_bad : MeasureTheory.IntegrableOn (fun t : ℝ ↦ ‖dirPolyReal (gBad L) X t‖ ^ 2) U :=
    (((continuous_dirPolyReal_local (gBad L) X).norm).pow 2).integrableOn_Icc.mono_set hU_sub
  have hsplit_good :
      ∫ t in U, ‖dirPolyReal (gGood L) X t‖ ^ 2 ≤
        2 * (∫ t in U, ‖dirPolyReal (gAll X ε) X t‖ ^ 2) +
        2 * (∫ t in U, ‖dirPolyReal (gBad L) X t‖ ^ 2) := by
    have hmono : ∫ t in U, ‖dirPolyReal (gGood L) X t‖ ^ 2 ≤
        ∫ t in U, (2 * ‖dirPolyReal (gAll X ε) X t‖ ^ 2 +
          2 * ‖dirPolyReal (gBad L) X t‖ ^ 2) := by
      refine MeasureTheory.setIntegral_mono_on hint_good
        ((hint_all.const_mul 2).add (hint_bad.const_mul 2)) hU_meas fun t _ ↦ ?_
      rw [dirPolyReal_gGood_eq_sub L t]
      exact norm_sub_sq_le_two_mul _ _
    rw [MeasureTheory.integral_add (hint_all.const_mul 2) (hint_bad.const_mul 2),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmono
    exact hmono
  -- Step 2: Bound `gBad` integral
  have hBad_sum_inst : (1 / (X : ℝ)) * ∑ n ∈ Finset.Icc X (4 * X), gBad L n ≤ C_bad * ρ :=
    hgBad_sum L hε0 hε1 hρ0 (by linarith) (by linarith) hB.hS_pos hB.hS_inv_sum hB.hP0_inv
  have hBad_int : ∫ t in U, ‖dirPolyReal (gBad L) X t‖ ^ 2 ≤ (4 * C_HM * C_bad + 1) * ρ :=
    integral_gBad_le L U hC_HM hC_bad
      (fun W a hW hdist ↦ hHM X W a hX4 hW hdist)
      hBad_sum_inst hX4 h3α_le hρ0
      (le_trans (div_le_div_of_nonneg_right (by norm_num) hρ0.le) hX_ρ8)
      hT₁ hTmax hU_meas hU_sub hU_card
  -- Step 3: Split `U` at `T_cut = X ^ (ε / 8)` for `gAll`
  set T_cut : ℝ := (X : ℝ) ^ (ε / 8)
  have hU_union : U = (U ∩ Set.Iic T_cut) ∪ (U ∩ Set.Ioi T_cut) := by
    ext t
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi]
    constructor
    · intro ht
      rcases le_or_gt t T_cut with hle | hgt
      · exact Or.inl ⟨ht, hle⟩
      · exact Or.inr ⟨ht, hgt⟩
    · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
  have hU_disj : Disjoint (U ∩ Set.Iic T_cut) (U ∩ Set.Ioi T_cut) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    exact not_lt.mpr (Set.mem_Iic.mp ht1.2) (Set.mem_Ioi.mp ht2.2)
  have hAll_split :
      ∫ t in U, ‖dirPolyReal (gAll X ε) X t‖ ^ 2 =
        (∫ t in U ∩ Set.Iic T_cut, ‖dirPolyReal (gAll X ε) X t‖ ^ 2) +
        (∫ t in U ∩ Set.Ioi T_cut, ‖dirPolyReal (gAll X ε) X t‖ ^ 2) := by
    conv_lhs => rw [hU_union]
    exact MeasureTheory.setIntegral_union hU_disj (hU_meas.inter measurableSet_Ioi)
      (hint_all.mono_set Set.inter_subset_left) (hint_all.mono_set Set.inter_subset_left)
  have hAll_mid :
      ∫ t in U ∩ Set.Iic T_cut, ‖dirPolyReal (gAll X ε) X t‖ ^ 2 ≤ 114 * C_em ^ 2 * (1 / T₁) :=
    integral_gAll_mid_le U hε0 hε1 hC_em hem1 (by linarith) hX_T₁ hprime_sum hT₁ hU_meas hU_sub
  have hAll_hi :
      ∫ t in U ∩ Set.Ioi T_cut, ‖dirPolyReal (gAll X ε) X t‖ ^ 2 ≤ ρ :=
    integral_gAll_hi_le U hε0 hε1 hC_em hCz hδz hρ0 hK_ge hα_le_η hem1 hzeta
      hX_eps4 hX_2K hX_hi hX_ρ8 hprime_sum hT₁ hTmax hU_meas hU_sub hU_card
  -- Step 4: Combine all estimates
  have hC1 : 8 * C_HM * C_bad + 4 ≤ C_U := le_max_left _ _
  have hC2 : 228 * C_em ^ 2 ≤ C_U := le_max_right _ _
  have hinvT₁_nn : 0 ≤ 1 / T₁ := by positivity
  calc ∫ t in U, ‖dirPolyReal (gGood L) X t‖ ^ 2
      ≤ 2 * (∫ t in U, ‖dirPolyReal (gAll X ε) X t‖ ^ 2) +
          2 * (∫ t in U, ‖dirPolyReal (gBad L) X t‖ ^ 2) := hsplit_good
    _ ≤ 2 * (114 * C_em ^ 2 * (1 / T₁) + ρ) + 2 * ((4 * C_HM * C_bad + 1) * ρ) := by
        linarith
    _ = (8 * C_HM * C_bad + 4) * ρ + (228 * C_em ^ 2) * (1 / T₁) := by ring
    _ ≤ C_U * ρ + C_U * (1 / T₁) :=
        add_le_add (mul_le_mul_of_nonneg_right hC1 hρ0.le)
          (mul_le_mul_of_nonneg_right hC2 hinvT₁_nn)
    _ = C_U * (ρ + 1 / T₁) := by ring

end Ws54
end

/-! ### Upstream module `Erdos1201/Ws54Assembly.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-! # WS54 Final Assembly for Erdős Problem 1201 -/

section

open _root_.Finset

namespace Ws54

private lemma exp_le_one_add_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp t ≤ 1 + 2 * t := by
  have h1 : 1 - t ≤ Real.exp (-t) := by
    have := Real.add_one_le_exp (-t)
    linarith
  have hpos : 0 < 1 - t := by linarith
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  have hprod : (1 - t) * Real.exp t ≤ 1 := by
    calc (1 - t) * Real.exp t
        ≤ Real.exp (-t) * Real.exp t := mul_le_mul_of_nonneg_right h1 hexp_pos.le
      _ = Real.exp (-t + t) := (Real.exp_add (-t) t).symm
      _ = 1 := by simp
  have hquad : 1 ≤ (1 - t) * (1 + 2 * t) := by nlinarith
  have hle : (1 - t) * Real.exp t ≤ (1 - t) * (1 + 2 * t) := hprod.trans hquad
  exact le_of_mul_le_mul_left hle hpos

open scoped Classical in
private lemma multAvg_gGood_eq_zero_of_mem_BadDyadic {X h : ℕ} {ε αTop : ℝ}
    (L : ScaleLadder X ε αTop)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hh : 1 ≤ h)
    (hX_2h : 2 * h ≤ X) (hX_pow : 4 ≤ (X : ℝ) ^ (ε / 2))
    {n : ℕ} (hn : n ∈ BadDyadic X (4 * h) ε)
    {u : ℝ} (hu : u ∈ Set.Ico (Real.log (n : ℝ)) (Real.log ((n : ℝ) + 1))) :
    multAvg (gGood L) X ((h : ℝ) / (2 * (X : ℝ))) (Real.exp u) = 0 := by
  have hn_mem := Finset.mem_filter.mp hn
  have hn_Ico := Finset.mem_Ico.mp hn_mem.1
  have hn_bad := hn_mem.2
  have hX_pos : (0 : ℝ) < (X : ℝ) := by
    have : 0 < X := by omega
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hx_ge : (n : ℝ) ≤ Real.exp u := by
    have := Real.exp_le_exp.mpr hu.1
    rwa [Real.exp_log hn_pos] at this
  have hx_lt : Real.exp u < (n : ℝ) + 1 := by
    have := Real.exp_lt_exp.mpr hu.2
    rwa [Real.exp_log (by linarith)] at this
  set δ₁ : ℝ := (h : ℝ) / (2 * (X : ℝ))
  have hδ₁_nonneg : 0 ≤ δ₁ := by positivity
  have hδ₁_le : δ₁ ≤ 1 / 2 := by
    dsimp only [δ₁]
    rw [div_le_iff₀ (by positivity)]
    have h2h : (2 * h : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_2h
    linarith
  unfold multAvg
  suffices hsum :
      ∑ m ∈ (Finset.Icc X (4 * X)).filter
        (fun (m : ℕ) ↦ Real.exp u < (m : ℝ) ∧ (m : ℝ) ≤ Real.exp u * Real.exp δ₁),
        gGood L m / (m : ℝ) = 0 by
    rw [hsum, mul_zero]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hm_f := Finset.mem_filter.mp hm
  have hm_gt : Real.exp u < (m : ℝ) := hm_f.2.1
  have hm_le : (m : ℝ) ≤ Real.exp u * Real.exp δ₁ := hm_f.2.2
  have hn_lt_m : n < m := by
    have : (n : ℝ) < (m : ℝ) := lt_of_le_of_lt hx_ge hm_gt
    exact_mod_cast this
  have hm_le_nk : m ≤ n + 4 * h := by
    have hexp := exp_le_one_add_two_mul hδ₁_nonneg hδ₁_le
    have h1 : Real.exp u * Real.exp δ₁ ≤ ((n : ℝ) + 1) * (1 + 2 * δ₁) := by
      exact mul_le_mul hx_lt.le hexp (Real.exp_pos _).le (by linarith)
    have h2 : 2 * δ₁ = (h : ℝ) / (X : ℝ) := by
      dsimp only [δ₁]; field_simp
    have h3 : ((n : ℝ) + 1) * (1 + 2 * δ₁) ≤ (n : ℝ) + 1 + 2 * (h : ℝ) := by
      rw [h2]
      have hn1_le : (n : ℝ) + 1 ≤ 2 * (X : ℝ) := by
        have : n + 1 ≤ 2 * X := by omega
        exact_mod_cast this
      have hdiv : ((n : ℝ) + 1) * ((h : ℝ) / (X : ℝ)) ≤ 2 * (h : ℝ) := by
        calc ((n : ℝ) + 1) * ((h : ℝ) / (X : ℝ))
            ≤ (2 * (X : ℝ)) * ((h : ℝ) / (X : ℝ)) :=
              mul_le_mul_of_nonneg_right hn1_le (by positivity)
          _ = 2 * (h : ℝ) := by field_simp
      linarith
    have h4 : (m : ℝ) ≤ (n : ℝ) + 4 * (h : ℝ) := by
      have hh_real : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      linarith
    have h5 : (m : ℝ) ≤ ((n + 4 * h : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h5
  have hg_zero : gGood L m = 0 := by
    by_contra hne
    have hg1 : gGood L m = 1 := by
      unfold gGood at hne ⊢
      split_ifs at hne ⊢
      · rfl
      · exact False.elim (hne rfl)
    obtain ⟨p, hp_prime, hp_dvd, hp_gt⟩ := gGood_eq_one_imp_large_prime L hε0 hε1 hX_pow hg1
    have hi_le : m - n ≤ 4 * h := by omega
    have hadd : n + (m - n) = m := by omega
    have hp_le := hn_bad (m - n) hi_le p hp_prime (by rwa [hadd])
    linarith
  rw [hg_zero, zero_div]

open scoped Classical in
private lemma multAvg_gGood_eq_sub {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (δ x : ℝ) :
    multAvg (gGood L) X δ x = multAvg (gAll X ε) X δ x - multAvg (gBad L) X δ x := by
  unfold multAvg
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  unfold gBad
  ring

open scoped Classical in
private lemma card_S_bad_le {X k : ℕ} {ε αTop δ₂ μ B_bad : ℝ}
    (L : ScaleLadder X ε αTop)
    (hX : 1 ≤ X) (hδ0 : 0 < δ₂) (hμ : 0 < μ)
    (hX_δ : (2 : ℝ) / δ₂ ≤ (X : ℝ))
    (hsum_bad : ∑ m ∈ Finset.Icc X (4 * X), gBad L m ≤ B_bad) :
    let S_bad : Finset ℕ := (BadDyadic X k ε).filter fun n ↦
      ∃ u ∈ Set.Ico (Real.log (n : ℝ)) (Real.log ((n : ℝ) + 1)),
        μ < multAvg (gBad L) X δ₂ (Real.exp u)
    (S_bad.card : ℝ) ≤ (5 / μ) * B_bad := by
  intro S_bad
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hstep1 : ∀ n ∈ S_bad,
      μ * δ₂ * (X : ℝ) ≤
        ∑ m ∈ Finset.Icc X (4 * X),
          if (n : ℝ) < (m : ℝ) ∧ (m : ℝ) ≤ ((n : ℝ) + 1) * Real.exp δ₂
          then gBad L m else 0 := by
    intro n hn
    have hn_f := Finset.mem_filter.mp hn
    have hn_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hn_f.1).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 0 < n := by omega
      exact_mod_cast this
    obtain ⟨u, hu, hμ_lt⟩ := hn_f.2
    have hx_ge : (n : ℝ) ≤ Real.exp u := by
      have := Real.exp_le_exp.mpr hu.1
      rwa [Real.exp_log hn_pos] at this
    have hx_lt : Real.exp u < (n : ℝ) + 1 := by
      have := Real.exp_lt_exp.mpr hu.2
      rwa [Real.exp_log (by linarith)] at this
    unfold multAvg at hμ_lt
    have hmul : μ * δ₂ < ∑ m ∈ (Finset.Icc X (4 * X)).filter
        (fun (m : ℕ) ↦ Real.exp u < (m : ℝ) ∧ (m : ℝ) ≤ Real.exp u * Real.exp δ₂),
        gBad L m / (m : ℝ) := by
      have h1 := mul_lt_mul_of_pos_right hμ_lt hδ0
      rwa [one_div, inv_mul_eq_div, div_mul_cancel₀ _ hδ0.ne'] at h1
    have hle_X : ∑ m ∈ (Finset.Icc X (4 * X)).filter
        (fun (m : ℕ) ↦ Real.exp u < (m : ℝ) ∧ (m : ℝ) ≤ Real.exp u * Real.exp δ₂),
        gBad L m / (m : ℝ) ≤
      (1 / (X : ℝ)) * ∑ m ∈ Finset.Icc X (4 * X),
        if (n : ℝ) < (m : ℝ) ∧ (m : ℝ) ≤ ((n : ℝ) + 1) * Real.exp δ₂
        then gBad L m else 0 := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_le_sum fun m hm ↦ ?_
      have hm_ge : (X : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      split_ifs with h1 h2 h2
      · rw [one_div, inv_mul_eq_div]
        exact div_le_div_of_nonneg_left (gBad_nonneg L m) hX_pos hm_ge
      · exfalso
        apply h2
        exact ⟨lt_of_le_of_lt hx_ge h1.1,
          h1.2.trans (mul_le_mul_of_nonneg_right hx_lt.le (Real.exp_pos _).le)⟩
      · exact mul_nonneg (by positivity) (gBad_nonneg L m)
      · simp
    have hcomb := mul_le_mul_of_nonneg_right (hmul.le.trans hle_X) hX_pos.le
    have hcancel : (1 / (X : ℝ)) * (∑ m ∈ Finset.Icc X (4 * X),
        if (n : ℝ) < (m : ℝ) ∧ (m : ℝ) ≤ ((n : ℝ) + 1) * Real.exp δ₂
        then gBad L m else 0) * (X : ℝ) =
      ∑ m ∈ Finset.Icc X (4 * X),
        if (n : ℝ) < (m : ℝ) ∧ (m : ℝ) ≤ ((n : ℝ) + 1) * Real.exp δ₂
        then gBad L m else 0 := by
      field_simp
    linarith
  have hsum_all :
      (S_bad.card : ℝ) * (μ * δ₂ * (X : ℝ)) ≤
        ∑ m ∈ Finset.Icc X (4 * X),
          (∑ n ∈ S_bad,
            if (n : ℝ) < (m : ℝ) ∧ (m : ℝ) ≤ ((n : ℝ) + 1) * Real.exp δ₂
            then gBad L m else 0) := by
    calc (S_bad.card : ℝ) * (μ * δ₂ * (X : ℝ))
        = ∑ _n ∈ S_bad, (μ * δ₂ * (X : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ S_bad, ∑ m ∈ Finset.Icc X (4 * X),
            if (n : ℝ) < (m : ℝ) ∧ (m : ℝ) ≤ ((n : ℝ) + 1) * Real.exp δ₂
            then gBad L m else 0 := Finset.sum_le_sum hstep1
      _ = ∑ m ∈ Finset.Icc X (4 * X), ∑ n ∈ S_bad,
            if (n : ℝ) < (m : ℝ) ∧ (m : ℝ) ≤ ((n : ℝ) + 1) * Real.exp δ₂
            then gBad L m else 0 := Finset.sum_comm
  have hinner : ∀ m ∈ Finset.Icc X (4 * X),
      (∑ n ∈ S_bad,
        if (n : ℝ) < (m : ℝ) ∧ (m : ℝ) ≤ ((n : ℝ) + 1) * Real.exp δ₂
        then gBad L m else 0) ≤
      (5 * (X : ℝ) * δ₂) * gBad L m := by
    intro m hm
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (gBad_nonneg L m)
    set K : ℕ := ⌊(m : ℝ) * δ₂⌋₊ + 2
    have hsub : S_bad.filter (fun (n : ℕ) ↦ (n : ℝ) < (m : ℝ) ∧ (m : ℝ) ≤ ((n : ℝ) + 1) * Real.exp δ₂) ⊆
        Finset.Ico (m - K) m := by
      intro n hn
      have hcond := (Finset.mem_filter.mp hn).2
      have hnm : n < m := by exact_mod_cast hcond.1
      have hexp_neg : 1 - δ₂ ≤ Real.exp (-δ₂) := by
        have := Real.add_one_le_exp (-δ₂)
        linarith
      have hm_le_n1 : (m : ℝ) * Real.exp (-δ₂) ≤ (n : ℝ) + 1 := by
        have h1 := mul_le_mul_of_nonneg_right hcond.2 (Real.exp_pos (-δ₂)).le
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h1
        exact h1
      have hm_sub : (m : ℝ) - (m : ℝ) * δ₂ ≤ (n : ℝ) + 1 := by
        have h1 : (m : ℝ) * (1 - δ₂) ≤ (m : ℝ) * Real.exp (-δ₂) :=
          mul_le_mul_of_nonneg_left hexp_neg (Nat.cast_nonneg m)
        linarith
      have hK_gt : (m : ℝ) * δ₂ + 1 < (K : ℝ) := by
        dsimp only [K]
        have hfl := Nat.lt_floor_add_one ((m : ℝ) * δ₂)
        push_cast
        linarith
      have hmn_lt : (m : ℝ) - (n : ℝ) < (K : ℝ) := by linarith
      have hmn_nat : m - n < K := by
        have hcast : ((m - n : ℕ) : ℝ) = (m : ℝ) - (n : ℝ) := Nat.cast_sub hnm.le
        exact_mod_cast (hcast.symm ▸ hmn_lt)
      exact Finset.mem_Ico.mpr ⟨by omega, hnm⟩
    have hcard_le : (S_bad.filter (fun (n : ℕ) ↦
        (n : ℝ) < (m : ℝ) ∧ (m : ℝ) ≤ ((n : ℝ) + 1) * Real.exp δ₂)).card ≤ K := by
      calc _ ≤ (Finset.Ico (m - K) m).card := Finset.card_le_card hsub
        _ = m - (m - K) := Nat.card_Ico _ _
        _ ≤ K := by omega
    have hK_le : (K : ℝ) ≤ 5 * (X : ℝ) * δ₂ := by
      dsimp only [K]
      have hfl : (⌊(m : ℝ) * δ₂⌋₊ : ℝ) ≤ (m : ℝ) * δ₂ := Nat.floor_le (by positivity)
      have hm_le : (m : ℝ) ≤ 4 * (X : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).2
      have h2_le : 2 ≤ (X : ℝ) * δ₂ := by
        have := (div_le_iff₀ hδ0).mp hX_δ
        linarith
      have hmd : (m : ℝ) * δ₂ ≤ 4 * (X : ℝ) * δ₂ := by
        nlinarith [hm_le, hδ0]
      push_cast
      linarith
    exact (Nat.cast_le.mpr hcard_le).trans hK_le
  have htot : (S_bad.card : ℝ) * (μ * δ₂ * (X : ℝ)) ≤ (5 * (X : ℝ) * δ₂) * B_bad := by
    calc (S_bad.card : ℝ) * (μ * δ₂ * (X : ℝ))
        ≤ ∑ m ∈ Finset.Icc X (4 * X), (5 * (X : ℝ) * δ₂) * gBad L m :=
          hsum_all.trans (Finset.sum_le_sum hinner)
      _ = (5 * (X : ℝ) * δ₂) * ∑ m ∈ Finset.Icc X (4 * X), gBad L m :=
          (Finset.mul_sum ..).symm
      _ ≤ (5 * (X : ℝ) * δ₂) * B_bad :=
          mul_le_mul_of_nonneg_left hsum_bad (by positivity)
  have hden_pos : 0 < μ * δ₂ * (X : ℝ) := by positivity
  rw [← le_div_iff₀ hden_pos] at htot
  have hrhs : (5 * (X : ℝ) * δ₂) * B_bad / (μ * δ₂ * (X : ℝ)) = (5 / μ) * B_bad := by
    field_simp
  linarith

open scoped Classical in
private lemma dyadic_bad_bound_step
    {ε αTop η C_mvt C_bad C_R C_U μ B_var ρ T₁ δ₂ K_cut : ℝ} {h X : ℕ}
    (L : ScaleLadder X ε αTop)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hCmvt : 0 < C_mvt)
    (hMVT : ∀ (T : ℝ) (N : ℕ) (a : ℕ → ℂ), 0 < T → 1 ≤ N →
      ∫ t in (-T)..T, ‖dirPoly a N t‖ ^ 2 ≤ C_mvt * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)
    (hμ_eq : μ = ε / 32) (hμ : 0 < μ)
    (hBvar_eq : B_var = (η / 8) * μ ^ 2)
    (hρ_var : 4 * (C_R + C_U) * ρ ≤ B_var / 4)
    (hρ_bad : (5 * C_bad * ρ) / μ ≤ η / 4)
    (hT₁_pos : 0 < T₁)
    (hT₁_var : 4 * C_U * (1 / T₁) ≤ B_var / 4)
    (hδ₂_pos : 0 < δ₂) (hδ₂_le : δ₂ ≤ 1 / 2)
    (hδ₂_var : 4 * (T₁ ^ 3 * δ₂ ^ 2) ≤ B_var / 4)
    (hK_pos : 0 < K_cut)
    (hK_var : 256 * C_mvt * (4 / K_cut + 4 / K_cut ^ 2) ≤ B_var / 4)
    (hh_ge1 : 1 ≤ h)
    (hX_ge16 : 16 ≤ X) (hX_2h : 2 * h ≤ X)
    (hX_δ₁₂ : (h : ℝ) / (2 * δ₂) ≤ (X : ℝ))
    (hX_Tmax : T₁ * (h : ℝ) / K_cut ≤ (X : ℝ))
    (hX_δ₂ : (2 : ℝ) / δ₂ ≤ (X : ℝ))
    (hX_pow2 : 4 ≤ (X : ℝ) ^ (ε / 2))
    (hInt_Tmax :
      ∫ t in T₁..(K_cut * (X : ℝ) / (h : ℝ)), ‖dirPolyReal (gGood L) X t‖ ^ 2 ≤
        C_R * ρ + C_U * (ρ + 1 / T₁))
    (hgAll_ge : ∀ x : ℝ, (X : ℝ) ≤ x → x ≤ 2 * (X : ℝ) →
      multAvg (gAll X ε) X δ₂ x ≥ ε / 16)
    (hsum_bad : ∑ m ∈ Finset.Icc X (4 * X), gBad L m ≤ C_bad * ρ * (X : ℝ)) :
    (#(BadDyadic X (4 * h) ε) : ℝ) ≤ (η / 2) * (X : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  let δ₁ : ℝ := (h : ℝ) / (2 * (X : ℝ))
  let Tmax : ℝ := K_cut * (X : ℝ) / (h : ℝ)
  have hδ₁_pos : 0 < δ₁ := by positivity
  have hδ₁_le_δ₂ : δ₁ ≤ δ₂ := by
    show (h : ℝ) / (2 * (X : ℝ)) ≤ δ₂
    rw [div_le_iff₀ (by positivity)]
    have h1 := (div_le_iff₀ (show (0 : ℝ) < 2 * δ₂ by positivity)).mp hX_δ₁₂
    linarith [h1]
  have hT₁_le_Tmax : T₁ ≤ Tmax := by
    show T₁ ≤ K_cut * (X : ℝ) / (h : ℝ)
    rw [le_div_iff₀ hh_pos]
    have h1 := (div_le_iff₀ hK_pos).mp hX_Tmax
    linarith [h1]
  have hParseval :
      ∫ u in Real.log (X : ℝ)..Real.log (2 * (X : ℝ)),
        (multAvg (gGood L) X δ₁ (Real.exp u) - multAvg (gGood L) X δ₂ (Real.exp u)) ^ 2 ≤ B_var := by
    have hP := short_interval_parseval_bound hCmvt
      (fun T N a hT hN ↦ by simpa [dirPoly] using hMVT T N a hT hN)
      (gGood L) X δ₁ δ₂ T₁ Tmax (by omega) hδ₁_pos hδ₁_le_δ₂ hδ₂_le hT₁_pos hT₁_le_Tmax
      (gGood_nonneg L) (gGood_le_one L)
    have htail1 : 1 / (Tmax * δ₁ ^ 2 * (X : ℝ)) ≤ 4 / K_cut := by
      have heq : Tmax * δ₁ ^ 2 * (X : ℝ) = K_cut * (h : ℝ) / 4 := by
        dsimp only [Tmax, δ₁]; field_simp; ring
      rw [heq]
      have h1 : K_cut / 4 ≤ K_cut * (h : ℝ) / 4 := by
        have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh_ge1
        nlinarith [hK_pos, hh1]
      calc 1 / (K_cut * (h : ℝ) / 4)
          ≤ 1 / (K_cut / 4) := one_div_le_one_div_of_le (by positivity) h1
        _ = 4 / K_cut := by field_simp
    have htail2 : 1 / (Tmax * δ₁) ^ 2 = 4 / K_cut ^ 2 := by
      have heq : Tmax * δ₁ = K_cut / 2 := by
        dsimp only [Tmax, δ₁]; field_simp
      rw [heq]; field_simp; ring
    have htail :
        256 * C_mvt * (1 / (Tmax * δ₁ ^ 2 * (X : ℝ)) + 1 / (Tmax * δ₁) ^ 2) ≤ B_var / 4 := by
      calc 256 * C_mvt * (1 / (Tmax * δ₁ ^ 2 * (X : ℝ)) + 1 / (Tmax * δ₁) ^ 2)
          ≤ 256 * C_mvt * (4 / K_cut + 4 / K_cut ^ 2) := by
            rw [htail2]
            exact mul_le_mul_of_nonneg_left (add_le_add htail1 le_rfl) (by positivity)
        _ ≤ B_var / 4 := hK_var
    have hmid : 4 * (∫ t in T₁..Tmax, ‖dirPolyReal (gGood L) X t‖ ^ 2) ≤ B_var / 2 := by
      have h1 : 4 * (∫ t in T₁..Tmax, ‖dirPolyReal (gGood L) X t‖ ^ 2) ≤
          4 * (C_R + C_U) * ρ + 4 * C_U * (1 / T₁) := by
        have h2 : 4 * (C_R * ρ + C_U * (ρ + 1 / T₁)) =
            4 * (C_R + C_U) * ρ + 4 * C_U * (1 / T₁) := by ring
        linarith [hInt_Tmax, h2]
      linarith [h1, hρ_var, hT₁_var]
    linarith [hP, hδ₂_var, hmid, htail]
  set S_bad : Finset ℕ := (BadDyadic X (4 * h) ε).filter fun n ↦
    ∃ u ∈ Set.Ico (Real.log (n : ℝ)) (Real.log ((n : ℝ) + 1)),
      μ < multAvg (gBad L) X δ₂ (Real.exp u)
  set S_good : Finset ℕ := (BadDyadic X (4 * h) ε).filter fun n ↦
    ∀ u ∈ Set.Ico (Real.log (n : ℝ)) (Real.log ((n : ℝ) + 1)),
      multAvg (gBad L) X δ₂ (Real.exp u) ≤ μ
  have hBad_sub : BadDyadic X (4 * h) ε ⊆ S_good ∪ S_bad := by
    intro n hn
    rw [Finset.mem_union]
    by_cases hcond : ∃ u ∈ Set.Ico (Real.log (n : ℝ)) (Real.log ((n : ℝ) + 1)),
        μ < multAvg (gBad L) X δ₂ (Real.exp u)
    · right; exact Finset.mem_filter.mpr ⟨hn, hcond⟩
    · left
      refine Finset.mem_filter.mpr ⟨hn, fun u hu ↦ ?_⟩
      by_contra hgt
      exact hcond ⟨u, hu, lt_of_not_ge hgt⟩
  have hS_good_le : (S_good.card : ℝ) ≤ (η / 4) * (X : ℝ) := by
    have hsub_Ico : S_good ⊆ Finset.Ico X (2 * X) :=
      (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hgood_cond : ∀ n ∈ S_good, ∀ u ∈ Set.Ico (Real.log (n : ℝ)) (Real.log ((n : ℝ) + 1)),
        multAvg (gGood L) X δ₁ (Real.exp u) = 0 ∧ μ ≤ multAvg (gGood L) X δ₂ (Real.exp u) := by
      intro n hn u hu
      have hn_f := Finset.mem_filter.mp hn
      have hn_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hn_f.1).1
      have hzero := multAvg_gGood_eq_zero_of_mem_BadDyadic L hε0 hε1 hh_ge1 hX_2h hX_pow2 hn_f.1 hu
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hx_ge_X : (X : ℝ) ≤ Real.exp u := by
        have h1 : (n : ℝ) ≤ Real.exp u := by
          have := Real.exp_le_exp.mpr hu.1; rwa [Real.exp_log hn_pos] at this
        have h2 : (X : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_Ico.1
        linarith [h1, h2]
      have hx_le_2X : Real.exp u ≤ 2 * (X : ℝ) := by
        have h1 : Real.exp u < (n : ℝ) + 1 := by
          have := Real.exp_lt_exp.mpr hu.2; rwa [Real.exp_log (by linarith [hn_pos])] at this
        have h2 : (n : ℝ) + 1 ≤ 2 * (X : ℝ) := by
          have : n + 1 ≤ 2 * X := by omega
          exact_mod_cast this
        linarith [h1, h2]
      have hgAll := hgAll_ge (Real.exp u) hx_ge_X hx_le_2X
      have hgBad_le : multAvg (gBad L) X δ₂ (Real.exp u) ≤ μ := hn_f.2 u hu
      refine ⟨hzero, ?_⟩
      rw [multAvg_gGood_eq_sub]
      linarith [hgAll, hgBad_le, hμ_eq]
    have hcard := card_bad_of_multAvg_l2 (gGood L) X δ₁ δ₂ B_var μ S_good (by omega) hμ
      hsub_Ico hParseval hgood_cond
    have hrhs : (2 * (X : ℝ)) * B_var / μ ^ 2 = (η / 4) * (X : ℝ) := by
      rw [hBvar_eq]; field_simp; ring
    linarith [hcard, hrhs]
  have hS_bad_le : (S_bad.card : ℝ) ≤ (η / 4) * (X : ℝ) := by
    have h1 := card_S_bad_le (k := 4 * h) L (by omega) hδ₂_pos hμ hX_δ₂ hsum_bad
    calc (S_bad.card : ℝ)
        ≤ (5 / μ) * (C_bad * ρ * (X : ℝ)) := h1
      _ = ((5 * C_bad * ρ) / μ) * (X : ℝ) := by ring
      _ ≤ (η / 4) * (X : ℝ) := mul_le_mul_of_nonneg_right hρ_bad hX_pos.le
  have hcard_union : #(BadDyadic X (4 * h) ε) ≤ S_good.card + S_bad.card :=
    (Finset.card_le_card hBad_sub).trans (Finset.card_union_le _ _)
  have hcard_real : (#(BadDyadic X (4 * h) ε) : ℝ) ≤ (S_good.card : ℝ) + (S_bad.card : ℝ) := by
    exact_mod_cast hcard_union
  linarith [hcard_real, hS_good_le, hS_bad_le]

open scoped Classical in
/-- Core dyadic bad-set density bound for every `ε ∈ (0, 1/4)` and `η > 0`: there exist `k, X₀`
such that for all `X ≥ X₀`, `|BadDyadic X k ε| ≤ (η / 2) * X`. -/
theorem dyadic_bad_bound :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → ∀ η : ℝ, 0 < η →
      ∃ k : ℕ, ∃ X₀ : ℕ, ∀ X ≥ X₀, (#(BadDyadic X k ε) : ℝ) ≤ (η / 2) * (X : ℝ) := by
  intro ε hε0 hε1 η hη
  -- Step 1: Collect all universal / ε-dependent constants
  obtain ⟨C_mvt, hCmvt, hMVT⟩ := dirichlet_mvt
  obtain ⟨C_bad, hCbad, hgBad⟩ := gBad_sum_le
  obtain ⟨C_R, hCR, hRamare⟩ := integral_T_and_U_split
  obtain ⟨αTop, C_U, hα0, hα1, hCU, hU_small⟩ := integral_U_small hε0 hε1
  -- Step 2: Fix non-circular parameter chain
  set μ : ℝ := ε / 32
  have hμ : 0 < μ := by dsimp only [μ]; positivity
  set B_var : ℝ := (η / 8) * μ ^ 2
  have hBvar : 0 < B_var := by dsimp only [B_var]; positivity
  set ρ : ℝ := min (1 / 8) (min (B_var / (16 * (C_R + C_U))) (η * μ / (20 * C_bad)))
  have hρ0 : 0 < ρ := by
    dsimp only [ρ]
    exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hρ1 : ρ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hρ_var : 4 * (C_R + C_U) * ρ ≤ B_var / 4 := by
    have h1 : ρ ≤ B_var / (16 * (C_R + C_U)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hden : 0 < 16 * (C_R + C_U) := by positivity
    have h2 := (le_div_iff₀ hden).mp h1
    linarith
  have hρ_bad : (5 * C_bad * ρ) / μ ≤ η / 4 := by
    have h1 : ρ ≤ η * μ / (20 * C_bad) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hden : 0 < 20 * C_bad := by positivity
    have h2 := (le_div_iff₀ hden).mp h1
    rw [div_le_iff₀ hμ]
    linarith
  set T₁ : ℝ := max 1 (16 * C_U / B_var)
  have hT₁_ge1 : 1 ≤ T₁ := le_max_left _ _
  have hT₁_pos : 0 < T₁ := by linarith
  have hT₁_var : 4 * C_U * (1 / T₁) ≤ B_var / 4 := by
    have h1 : 16 * C_U / B_var ≤ T₁ := le_max_right _ _
    have h2 : 16 * C_U ≤ T₁ * B_var := (div_le_iff₀ hBvar).mp h1
    rw [mul_one_div, div_le_iff₀ hT₁_pos]
    linarith
  set δ₂ : ℝ := min (1 / 2) (Real.sqrt (B_var / (16 * T₁ ^ 3)))
  have hδ₂_pos : 0 < δ₂ := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hδ₂_le : δ₂ ≤ 1 / 2 := min_le_left _ _
  have hδ₂_var : 4 * (T₁ ^ 3 * δ₂ ^ 2) ≤ B_var / 4 := by
    have h1 : δ₂ ≤ Real.sqrt (B_var / (16 * T₁ ^ 3)) := min_le_right _ _
    have hsq : δ₂ ^ 2 ≤ B_var / (16 * T₁ ^ 3) := by
      calc δ₂ ^ 2 ≤ (Real.sqrt (B_var / (16 * T₁ ^ 3))) ^ 2 :=
            pow_le_pow_left₀ hδ₂_pos.le h1 2
        _ = B_var / (16 * T₁ ^ 3) := Real.sq_sqrt (by positivity)
    have h2 : 16 * T₁ ^ 3 * δ₂ ^ 2 ≤ B_var := by
      have := (le_div_iff₀ (show (0 : ℝ) < 16 * T₁ ^ 3 by positivity)).mp hsq
      linarith
    linarith
  set K_cut : ℝ := max 1 (8192 * C_mvt / B_var)
  have hK_ge1 : 1 ≤ K_cut := le_max_left _ _
  have hK_pos : 0 < K_cut := by linarith
  have hK_var : 256 * C_mvt * (4 / K_cut + 4 / K_cut ^ 2) ≤ B_var / 4 := by
    have h1 : 8192 * C_mvt / B_var ≤ K_cut := le_max_right _ _
    have h2 : 8192 * C_mvt ≤ K_cut * B_var := (div_le_iff₀ hBvar).mp h1
    have hsq_le : 1 / K_cut ^ 2 ≤ 1 / K_cut := by
      have hK_le_sq : K_cut ≤ K_cut ^ 2 := by nlinarith
      exact one_div_le_one_div_of_le hK_pos hK_le_sq
    have hsum : 4 / K_cut + 4 / K_cut ^ 2 ≤ 8 / K_cut := by
      have : 4 / K_cut ^ 2 ≤ 4 / K_cut := by
        calc 4 / K_cut ^ 2 = 4 * (1 / K_cut ^ 2) := by ring
          _ ≤ 4 * (1 / K_cut) := mul_le_mul_of_nonneg_left hsq_le (by norm_num)
          _ = 4 / K_cut := by ring
      have h8 : 4 / K_cut + 4 / K_cut = 8 / K_cut := by ring
      linarith
    calc 256 * C_mvt * (4 / K_cut + 4 / K_cut ^ 2)
        ≤ 256 * C_mvt * (8 / K_cut) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (2048 * C_mvt) / K_cut := by ring
      _ ≤ B_var / 4 := by
          rw [div_le_iff₀ hK_pos]
          linarith
  -- Step 3: Obtain `h` and `k = 4 * h`, then unify all `X₀` thresholds
  obtain ⟨h₀, hh₀, hladder⟩ := exists_scaleLadder hε0 hε1 hα0 hα1 hρ0 hρ1 hK_ge1
  set h : ℕ := max h₀ (max 100 ⌈K_cut⌉₊)
  have hh_ge_h₀ : h₀ ≤ h := le_max_left _ _
  have hh_ge100 : 100 ≤ h := (le_max_left 100 _).trans (le_max_right _ _)
  have hh_ge1 : 1 ≤ h := by omega
  have hK_le_h : K_cut ≤ (h : ℝ) :=
    (Nat.le_ceil K_cut).trans (by exact_mod_cast (le_max_right 100 _).trans (le_max_right _ _))
  obtain ⟨X₀_lad, hX₀_lad⟩ := hladder h hh_ge_h₀
  obtain ⟨X₀_gAll, hX₀_gAll⟩ := multAvg_gAll_ge hε0 hε1 hδ₂_pos hδ₂_le
  obtain ⟨X₀_Ucard, hX₀_Ucard⟩ := exceptional_set_U_card_bound hε0 hε1 hα0 hα1
  obtain ⟨X₀_Usmall, hX₀_Usmall⟩ := hU_small hρ0 hρ1 hK_ge1 hT₁_ge1
  have hpow_ev : ∀ᶠ X : ℕ in Filter.atTop, 16 ≤ (X : ℝ) ^ (ε / 4) :=
    ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < ε / 4)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 16
  obtain ⟨X₀_pow, hX₀_pow⟩ := Filter.eventually_atTop.mp hpow_ev
  set X₀_aux : ℕ :=
    max (max 16 (2 * h))
      (max ⌈(h : ℝ) / (2 * δ₂)⌉₊ (max ⌈T₁ * (h : ℝ) / K_cut⌉₊ ⌈(2 : ℝ) / δ₂⌉₊))
  set X₀ : ℕ := max (max X₀_lad X₀_gAll) (max (max X₀_Ucard X₀_Usmall) (max X₀_pow X₀_aux))
  refine ⟨4 * h, X₀, fun X hX ↦ ?_⟩
  -- Unpack all thresholds for `X ≥ X₀`
  have hX_lad : X₀_lad ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hX_gAll : X₀_gAll ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hX_Ucard : X₀_Ucard ≤ X :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hX))
  have hX_Usmall : X₀_Usmall ≤ X :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hX))
  have hX_pow16 : 16 ≤ (X : ℝ) ^ (ε / 4) :=
    hX₀_pow X ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX)))
  have hX_aux : X₀_aux ≤ X :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
  have hX_ge16 : 16 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX_aux)
  have hX_2h : 2 * h ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX_aux)
  have hX_δ₁₂ : (h : ℝ) / (2 * δ₂) ≤ (X : ℝ) :=
    (Nat.le_ceil _).trans
      (by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hX_aux))
  have hX_Tmax : T₁ * (h : ℝ) / K_cut ≤ (X : ℝ) :=
    (Nat.le_ceil _).trans
      (by exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX_aux))))
  have hX_δ₂ : (2 : ℝ) / δ₂ ≤ (X : ℝ) :=
    (Nat.le_ceil _).trans
      (by exact_mod_cast ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX_aux))))
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hX_pow4 : 4 ≤ (X : ℝ) ^ (ε / 4) := by linarith
  have hX_pow2 : 4 ≤ (X : ℝ) ^ (ε / 2) := by
    have h1 : (X : ℝ) ^ (ε / 4) ≤ (X : ℝ) ^ (ε / 2) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    linarith
  -- Step 4: Obtain the scale ladder `L` and set `Tmax`
  obtain ⟨L, hB⟩ := hX₀_lad X hX_lad
  set Tmax : ℝ := K_cut * (X : ℝ) / (h : ℝ)
  have hT₁_le_Tmax : T₁ ≤ Tmax := by
    dsimp only [Tmax]
    rw [le_div_iff₀ hh_pos]
    have h1 := (div_le_iff₀ hK_pos).mp hX_Tmax
    linarith [h1]
  have hTmax_le_X : Tmax ≤ (X : ℝ) := by
    dsimp only [Tmax]
    rw [div_le_iff₀ hh_pos]
    nlinarith [hK_le_h, hX_pos]
  have hTmax_Q0 : Tmax * (L.Q L.jZero : ℝ) ≤ (X : ℝ) := by
    dsimp only [Tmax]
    have hQ := hB.hQ0_le
    calc K_cut * (X : ℝ) / (h : ℝ) * (L.Q L.jZero : ℝ)
        ≤ K_cut * (X : ℝ) / (h : ℝ) * ((h : ℝ) / K_cut) :=
          mul_le_mul_of_nonneg_left hQ (by positivity)
      _ = (X : ℝ) := by field_simp
  -- Step 5: Bound the L² integral on `[T₁, Tmax]` and the bad-cofactor sum, then finish
  have hInt_Tmax :
      ∫ t in T₁..Tmax, ‖dirPolyReal (gGood L) X t‖ ^ 2 ≤ C_R * ρ + C_U * (ρ + 1 / T₁) := by
    have h1 := hRamare L hε0 hε1 hα0 hα1 hρ0 hρ1 hK_ge1 hT₁_ge1 hT₁_le_Tmax hTmax_le_X
      hTmax_Q0 hX_pow16 hB
    have hUcard : ∀ W : Finset ℝ, WellSpaced W → (∀ t ∈ W, t ∈ U_set L T₁ Tmax) →
        (W.card : ℝ) ≤ (X : ℝ) ^ (3 * αTop) :=
      hX₀_Ucard X h ρ K_cut T₁ Tmax L hX_Ucard hρ0 hρ1 hK_ge1 hT₁_ge1 hT₁_le_Tmax hTmax_le_X hB
    have h2 := hX₀_Usmall L (U_set L T₁ Tmax) hX_Usmall hT₁_le_Tmax hTmax_le_X hB
      (U_set_measurable L T₁ Tmax) (U_set_subset L T₁ Tmax) hUcard
    linarith [h1, h2]
  have hsum_bad : ∑ m ∈ Finset.Icc X (4 * X), gBad L m ≤ C_bad * ρ * (X : ℝ) := by
    have h1 := hgBad L hε0 hε1 hρ0 (by linarith [hρ1]) hX_pow4 hB.hS_pos hB.hS_inv_sum hB.hP0_inv
    have h2 := mul_le_mul_of_nonneg_right h1 hX_pos.le
    have hcancel : (1 / (X : ℝ)) * (∑ m ∈ Finset.Icc X (4 * X), gBad L m) * (X : ℝ) =
        ∑ m ∈ Finset.Icc X (4 * X), gBad L m := by field_simp
    linarith [h2, hcancel]
  exact dyadic_bad_bound_step L hε0 hε1 hCmvt hMVT rfl hμ rfl hρ_var hρ_bad hT₁_pos hT₁_var
    hδ₂_pos hδ₂_le hδ₂_var hK_pos hK_var hh_ge1 hX_ge16 hX_2h hX_δ₁₂ hX_Tmax hX_δ₂ hX_pow2
    hInt_Tmax (hX₀_gAll X hX_gAll) hsum_bad

open scoped Classical in
/-- Unconditional lower-density proof of Erdős Problem 1201 (`Ws54Set` is defeq to
`Erdos1201Set`). -/
theorem erdos_1201_proof :
    ∀ (ε : ℝ), ε > 0 → ∀ (η : EReal), η > 0 → ∃ k : ℕ,
      Filter.atTop.liminf (fun x : ℕ ↦
        (((Nat.count (· ∈ Ws54Set ε k) x : ℝ) / (x : ℝ)) : EReal)) ≥ (1 - η : EReal) :=
  erdos_1201_of_dyadic_bound dyadic_bad_bound

end Ws54
end
end

/-! ### Upstream module `Solution.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

section

open _root_.Nat _root_.Filter _root_.Finset

open scoped Classical in
theorem erdos_1201 :
    ∀ ε > 0, ∀ η > 0, ∃ k : ℕ,
      atTop.liminf (fun x : ℕ ↦
        (((count (· ∈ Erdos1201Set ε k) x : ℝ) / (x : ℝ)) : EReal)) ≥ (1 - η : EReal) := by
  exact Ws54.erdos_1201_proof

end
end

#print axioms erdos_1201
-- 'Erdos1201.erdos_1201' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos1201
