import Mathlib

namespace Erdos440

/-
# Erdős Problem 440

Let $A=\{a_1<a_2<\cdots\}\subseteq \mathbb{N}$ be infinite and let $A(x)$ count the number of
indices for which $\mathrm{lcm}(a_i,a_{i+1})\leq x$. Is it true that $A(x) \ll x^{1/2}$?

How large can
\[\liminf \frac{A(x)}{x^{1/2}}\]
be?

The answer to the first question is **yes**, and the $\liminf$ is at most $1$, by Erdős and
Szemerédi: `erdos_440` shows that $A(x) = O(x^{1/2})$, that $\limsup A(x)/x^{1/2} \leq \sum_{n\geq
1} \frac{1}{n^{1/2}(n+1)}$ with equality for some $A$, and that $\liminf A(x)/x^{1/2} \leq 1$ with
equality for $A = \mathbb{N}$.

Formalised in `plby/lean-proofs` (`src/latest/ErdosProblems/Erdos440.lean`), with Codex and GPT-5.6
Sol as formal authors; the 5 modules forming its import closure are flattened here in dependency
order, with the upstream trust-base print lines and trailing `alias` removed. No mathematical
content is changed.
-/
/-! ### Upstream module `ErdosProblems/Erdos440/Liminf.lean` -/

section
open scoped BigOperators _root_.Topology
open _root_.Filter _root_.Finset

namespace Erdos440Liminf

/-! A generic finite nested-selection device. -/

lemma exists_finset_extension {α : Type*}
    {u s : Finset α} {m : ℕ} (hus : u ⊆ s) (hu : u.card ≤ m) (hm : m ≤ s.card) :
    ∃ v : Finset α, u ⊆ v ∧ v ⊆ s ∧ v.card = m := by
  classical
  obtain ⟨w, hwsu, hwcard⟩ :=
    Finset.exists_subset_card_eq (s := s \ u) (n := m - u.card) (by
      rw [Finset.card_sdiff, Finset.inter_eq_left.2 hus]
      omega)
  refine ⟨u ∪ w, Finset.subset_union_left, ?_, ?_⟩
  · exact Finset.union_subset hus (hwsu.trans (Finset.sdiff_subset))
  · rw [Finset.card_union_of_disjoint]
    · omega
    · exact Finset.disjoint_left.2 fun x hxu hxw ↦ (Finset.mem_sdiff.1 (hwsu hxw)).2 hxu

section Selection

variable {α : Type*} [DecidableEq α]

structure SelectionSystem (α : Type*) [DecidableEq α] where
  sets : ℕ → Finset α
  sizes : ℕ → ℕ
  sets_mono : ∀ n, sets n ⊆ sets (n + 1)
  sizes_mono : Monotone sizes
  enough : ∀ n, sizes n ≤ (sets n).card

noncomputable def nestedSelection (D : SelectionSystem α) :
    ∀ n, {u : Finset α // u ⊆ D.sets n ∧ u.card = D.sizes n}
  | 0 => by
      classical
      let h := Finset.exists_subset_card_eq (D.enough 0)
      exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2⟩
  | n + 1 => by
      classical
      let u := nestedSelection D n
      let h := exists_finset_extension
        (u.property.1.trans (D.sets_mono n))
        (by simpa [u.property.2] using D.sizes_mono (Nat.le_succ n)) (D.enough (n + 1))
      exact ⟨h.choose, h.choose_spec.2.1, h.choose_spec.2.2⟩

lemma nestedSelection_subset_succ (D : SelectionSystem α) (n : ℕ) :
    (nestedSelection D n : Finset α) ⊆ nestedSelection D (n + 1) := by
  classical
  simp only [nestedSelection]
  let h := exists_finset_extension
    ((nestedSelection D n).property.1.trans (D.sets_mono n))
    (by simpa [(nestedSelection D n).property.2] using D.sizes_mono (Nat.le_succ n))
    (D.enough (n + 1))
  exact h.choose_spec.1

lemma nestedSelection_card (D : SelectionSystem α) (n : ℕ) :
    (nestedSelection D n : Finset α).card = D.sizes n :=
  (nestedSelection D n).property.2

lemma nestedSelection_subset (D : SelectionSystem α) (n : ℕ) :
    (nestedSelection D n : Finset α) ⊆ D.sets n :=
  (nestedSelection D n).property.1

lemma sum_nestedSelection_lower (D : SelectionSystem α) (p : ℕ)
    (weight : α → ℚ) (lower : ℕ → ℚ)
    (hsizes : ∀ n, D.sizes n = p * n)
    (hpoint : ∀ n i, i ∈ D.sets (n + 1) → lower (n + 1) ≤ weight i)
    (R : ℕ) :
    ∑ n ∈ Finset.range R, (p : ℚ) * lower (n + 1) ≤
      ∑ i ∈ (nestedSelection D R : Finset α), weight i := by
  induction R with
  | zero =>
      have hcard : (nestedSelection D 0 : Finset α).card = 0 := by
        rw [nestedSelection_card, hsizes]
        simp
      rw [Finset.card_eq_zero.mp hcard]
      simp
  | succ R ih =>
      let u := (nestedSelection D R : Finset α)
      let v := (nestedSelection D (R + 1) : Finset α)
      have huv : u ⊆ v := nestedSelection_subset_succ D R
      have hdiff_card : (v \ u).card = p := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.2 huv,
          show v.card = D.sizes (R + 1) from nestedSelection_card D (R + 1),
          show u.card = D.sizes R from nestedSelection_card D R, hsizes, hsizes]
        simp [Nat.mul_succ]
      have hdiff_sets : v \ u ⊆ D.sets (R + 1) := by
        exact (Finset.sdiff_subset.trans (nestedSelection_subset D (R + 1)))
      have hnew : (p : ℚ) * lower (R + 1) ≤ ∑ i ∈ v \ u, weight i := by
        have h := Finset.card_nsmul_le_sum (v \ u) weight (lower (R + 1))
          (fun i hi ↦ hpoint R i (hdiff_sets hi))
        simpa [hdiff_card, nsmul_eq_mul] using h
      have hsplit :
          (∑ i ∈ v \ u, weight i) + ∑ i ∈ u, weight i = ∑ i ∈ v, weight i :=
        Finset.sum_sdiff huv
      rw [Finset.sum_range_succ]
      linarith

end Selection

section Lcm

structure IncreasingPositiveSequence where
  val : ℕ → ℕ
  pos : ∀ i, 0 < val i
  strictMono : StrictMono val

def edgeLcm (A : IncreasingPositiveSequence) (i : ℕ) : ℕ :=
  Nat.lcm (A.val i) (A.val (i + 1))

lemma gcd_le_gap (A : IncreasingPositiveSequence) (i : ℕ) :
    Nat.gcd (A.val i) (A.val (i + 1)) ≤ A.val (i + 1) - A.val i := by
  have hai : A.val i ≤ A.val (i + 1) := (A.strictMono (Nat.lt_succ_self i)).le
  apply Nat.le_of_dvd (Nat.sub_pos_of_lt (A.strictMono (Nat.lt_succ_self i)))
  exact (Nat.dvd_sub_iff_left hai (Nat.gcd_dvd_left _ _)).2 (Nat.gcd_dvd_right _ _)

lemma edgeLcm_pos (A : IncreasingPositiveSequence) (i : ℕ) : 0 < edgeLcm A i := by
  exact Nat.lcm_pos (A.pos i) (A.pos (i + 1))

lemma reciprocal_edge_le_drop (A : IncreasingPositiveSequence) (i : ℕ) :
    (1 : ℚ) / edgeLcm A i ≤ 1 / A.val i - 1 / A.val (i + 1) := by
  have hai : (0 : ℚ) < A.val i := by exact_mod_cast A.pos i
  have hais : (0 : ℚ) < A.val (i + 1) := by exact_mod_cast A.pos (i + 1)
  have hl : (0 : ℚ) < edgeLcm A i := by exact_mod_cast edgeLcm_pos A i
  have hg : (Nat.gcd (A.val i) (A.val (i + 1)) : ℚ) ≤
      ((A.val (i + 1) - A.val i : ℕ) : ℚ) := by
    exact_mod_cast gcd_le_gap A i
  have hprod :
      (edgeLcm A i : ℚ) * Nat.gcd (A.val i) (A.val (i + 1)) =
        A.val i * A.val (i + 1) := by
    exact_mod_cast Nat.lcm_mul_gcd (A.val i) (A.val (i + 1))
  calc
    (1 : ℚ) / edgeLcm A i =
        Nat.gcd (A.val i) (A.val (i + 1)) / (A.val i * A.val (i + 1)) := by
      field_simp
      nlinarith
    _ ≤ ((A.val (i + 1) - A.val i : ℕ) : ℚ) /
        (A.val i * A.val (i + 1)) := by
      exact div_le_div_of_nonneg_right hg (by positivity)
    _ = 1 / A.val i - 1 / A.val (i + 1) := by
      rw [Nat.cast_sub (A.strictMono (Nat.lt_succ_self i)).le]
      field_simp

lemma sum_range_drop (u : ℕ → ℚ) (N : ℕ) :
    ∑ i ∈ Finset.range N, (u i - u (i + 1)) = u 0 - u N := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      ring

lemma inv_sq_ge_inv_mul_succ (n : ℕ) (hn : 0 < n) :
    (1 : ℚ) / (n * (n + 1)) ≤ 1 / n ^ 2 := by
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  field_simp
  nlinarith

lemma sum_shifted_inv_sq_lower (m R : ℕ) :
    (1 : ℚ) / (m + 1) - 1 / (m + R + 1) ≤
      ∑ j ∈ Finset.range R, (1 : ℚ) / (m + j + 1) ^ 2 := by
  calc
    (1 : ℚ) / (m + 1) - 1 / (m + R + 1) =
        ∑ j ∈ Finset.range R,
          ((1 : ℚ) / (m + j + 1) - 1 / (m + j + 2)) := by
      induction R with
      | zero => simp
      | succ R ih =>
          rw [Finset.sum_range_succ, ← ih]
          push_cast
          ring
    _ ≤ ∑ j ∈ Finset.range R, (1 : ℚ) / (m + j + 1) ^ 2 := by
      apply Finset.sum_le_sum
      intro j hj
      have h₁ : (0 : ℚ) < m + j + 1 := by positivity
      have h₂ : (0 : ℚ) < m + j + 2 := by positivity
      field_simp
      nlinarith

lemma square_layer_sum_lower (p q m R : ℕ) (hp : 0 < p) (hq : 0 < q) :
    (p : ℚ) / q ^ 2 * ((1 : ℚ) / (m + 1) - 1 / (m + R + 1)) ≤
      ∑ j ∈ Finset.range R, (p : ℚ) / (q * (m + j + 1)) ^ 2 := by
  have hbase := sum_shifted_inv_sq_lower m R
  calc
    (p : ℚ) / q ^ 2 * ((1 : ℚ) / (m + 1) - 1 / (m + R + 1)) ≤
        (p : ℚ) / q ^ 2 *
          (∑ j ∈ Finset.range R, (1 : ℚ) / (m + j + 1) ^ 2) := by
      exact mul_le_mul_of_nonneg_left hbase (by positivity)
    _ = ∑ j ∈ Finset.range R, (p : ℚ) / (q * (m + j + 1)) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      field_simp

lemma sum_Ico_drop (u : ℕ → ℚ) {k N : ℕ} (hkn : k ≤ N) :
    ∑ i ∈ Finset.Ico k N, (u i - u (i + 1)) = u k - u N := by
  rw [Finset.sum_Ico_eq_sub _ hkn, sum_range_drop, sum_range_drop]
  ring

lemma sum_Ico_reciprocal_edge_le (A : IncreasingPositiveSequence) {k N : ℕ} (hkn : k ≤ N) :
    ∑ i ∈ Finset.Ico k N, (1 : ℚ) / edgeLcm A i ≤ 1 / A.val k - 1 / A.val N := by
  calc
    ∑ i ∈ Finset.Ico k N, (1 : ℚ) / edgeLcm A i
        ≤ ∑ i ∈ Finset.Ico k N, ((1 : ℚ) / A.val i - 1 / A.val (i + 1)) := by
          exact Finset.sum_le_sum fun i hi ↦ reciprocal_edge_le_drop A i
    _ = 1 / A.val k - 1 / A.val N := sum_Ico_drop (fun i ↦ (1 : ℚ) / A.val i) hkn

lemma sum_Ico_reciprocal_edge_le_inv (A : IncreasingPositiveSequence) {k N : ℕ} (hkn : k ≤ N) :
    ∑ i ∈ Finset.Ico k N, (1 : ℚ) / edgeLcm A i ≤ 1 / A.val k := by
  exact (sum_Ico_reciprocal_edge_le A hkn).trans (by
    have : (0 : ℚ) ≤ 1 / A.val N := by positivity
    linarith)

def goodEdges (A : IncreasingPositiveSequence) (x : ℕ) : Finset ℕ :=
  (Finset.range x).filter fun i ↦ edgeLcm A i ≤ x

def count (A : IncreasingPositiveSequence) (x : ℕ) : ℕ := (goodEdges A x).card

lemma index_succ_le (A : IncreasingPositiveSequence) (i : ℕ) : i + 1 ≤ A.val i := by
  induction i with
  | zero => have := A.pos 0; omega
  | succ i ih =>
      have hstep : A.val i < A.val (i + 1) := A.strictMono (Nat.lt_succ_self i)
      change i + 2 ≤ A.val (i + 1)
      omega

lemma edgeLcm_ge_right (A : IncreasingPositiveSequence) (i : ℕ) :
    A.val (i + 1) ≤ edgeLcm A i := by
  exact Nat.le_of_dvd (edgeLcm_pos A i) (Nat.dvd_lcm_right _ _)

lemma index_lt_of_edgeLcm_le (A : IncreasingPositiveSequence) {i x : ℕ}
    (hix : edgeLcm A i ≤ x) : i < x := by
  have := index_succ_le A (i + 1)
  have := edgeLcm_ge_right A i
  omega

lemma mem_goodEdges_iff (A : IncreasingPositiveSequence) {i x : ℕ} :
    i ∈ goodEdges A x ↔ edgeLcm A i ≤ x := by
  simp only [goodEdges, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨index_lt_of_edgeLcm_le A h, h⟩⟩

lemma goodEdges_mono (A : IncreasingPositiveSequence) {x y : ℕ} (hxy : x ≤ y) :
    goodEdges A x ⊆ goodEdges A y := by
  intro i hi
  rw [mem_goodEdges_iff] at hi ⊢
  exact hi.trans hxy

def tailGoodEdges (A : IncreasingPositiveSequence) (k x : ℕ) : Finset ℕ :=
  goodEdges A x \ Finset.range k

lemma tailGoodEdges_mono (A : IncreasingPositiveSequence) (k : ℕ) {x y : ℕ} (hxy : x ≤ y) :
    tailGoodEdges A k x ⊆ tailGoodEdges A k y :=
  Finset.sdiff_subset_sdiff (goodEdges_mono A hxy) (Subset.rfl)

lemma card_tailGoodEdges_lower (A : IncreasingPositiveSequence) (k x : ℕ) :
    count A x - k ≤ (tailGoodEdges A k x).card := by
  rw [tailGoodEdges, Finset.card_sdiff]
  have hinter : (Finset.range k ∩ goodEdges A x).card ≤ k := by
    simpa using Finset.card_le_card (Finset.inter_subset_left :
      Finset.range k ∩ goodEdges A x ⊆ Finset.range k)
  simp only [count]
  omega

lemma tailGoodEdges_subset_Ico (A : IncreasingPositiveSequence) {k x : ℕ} :
    tailGoodEdges A k x ⊆ Finset.Ico k x := by
  intro i hi
  have hgood := (Finset.mem_sdiff.1 hi).1
  have hk : k ≤ i := by simpa using (Finset.mem_sdiff.1 hi).2
  have hx : i < x := (Finset.mem_range.1 (Finset.mem_filter.1 hgood).1)
  simpa using And.intro hk hx

theorem not_all_square_counts_large (A : IncreasingPositiveSequence)
    {p q n₀ : ℕ} (hq : 0 < q) (hpq : q < p) :
    ¬ ∀ n ≥ n₀, p * n ≤ count A ((q * n) ^ 2) := by
  intro hlarge
  let m := n₀ + q ^ 2 + 1
  let k := p * m
  let threshold : ℕ → ℕ := fun j ↦ (q * (m + j)) ^ 2
  let S : ℕ → Finset ℕ := fun j ↦ tailGoodEdges A k (threshold j)
  have hm₀ : n₀ ≤ m := by dsimp [m]; omega
  have hmpos : 0 < m := by simp [m]
  have hSmono : ∀ j, S j ⊆ S (j + 1) := by
    intro j
    apply tailGoodEdges_mono
    dsimp [threshold]
    apply Nat.pow_le_pow_left
    exact Nat.mul_le_mul_left q (by omega)
  have hScard : ∀ j, p * j ≤ (S j).card := by
    intro j
    have hc := hlarge (m + j) (hm₀.trans (Nat.le_add_right m j))
    have ht := card_tailGoodEdges_lower A k (threshold j)
    calc
      p * j ≤ count A (threshold j) - k := by
        dsimp [threshold, k] at hc ⊢
        rw [Nat.mul_add] at hc
        omega
      _ ≤ (S j).card := ht
  let D : SelectionSystem ℕ := {
    sets := S
    sizes := fun j ↦ p * j
    sets_mono := hSmono
    sizes_mono := fun i j hij ↦ Nat.mul_le_mul_left p hij
    enough := hScard
  }
  let weight : ℕ → ℚ := fun i ↦ 1 / edgeLcm A i
  let lower : ℕ → ℚ := fun j ↦ 1 / (threshold j : ℚ)
  have hp : 0 < p := lt_of_lt_of_le hq hpq.le
  have hpoint : ∀ j i, i ∈ D.sets (j + 1) → lower (j + 1) ≤ weight i := by
    intro j i hi
    have hiS : i ∈ S (j + 1) := hi
    have hLnat : edgeLcm A i ≤ threshold (j + 1) := by
      exact (mem_goodEdges_iff A).1 (Finset.mem_sdiff.1 hiS).1
    have hL : (edgeLcm A i : ℚ) ≤ threshold (j + 1) := by exact_mod_cast hLnat
    dsimp [lower, weight]
    exact one_div_le_one_div_of_le (by exact_mod_cast edgeLcm_pos A i) hL
  let R := p * (m + 1) * (p * m + 1)
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hlayers :
      ∑ j ∈ Finset.range R, (p : ℚ) / (q * (m + j + 1)) ^ 2 ≤
        ∑ i ∈ (nestedSelection D R : Finset ℕ), weight i := by
    have hsel := sum_nestedSelection_lower D p weight lower (fun n ↦ rfl) hpoint R
    calc
      ∑ j ∈ Finset.range R, (p : ℚ) / (q * (m + j + 1)) ^ 2 =
          ∑ j ∈ Finset.range R, (p : ℚ) * lower (j + 1) := by
        apply Finset.sum_congr rfl
        intro j hj
        dsimp [lower, threshold]
        norm_num [Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
        field_simp
        ring
      _ ≤ ∑ i ∈ (nestedSelection D R : Finset ℕ), weight i := hsel
  have hselected_subset :
      (nestedSelection D R : Finset ℕ) ⊆ Finset.Ico k (threshold R) := by
    exact (nestedSelection_subset D R).trans (tailGoodEdges_subset_Ico A)
  have hkR : k ≤ threshold R := by
    have hRk : k ≤ R := by
      dsimp [R, k]
      have hm1 : 1 ≤ m + 1 := by omega
      have hpm1 : 1 ≤ p * m + 1 := by omega
      nlinarith
    have hq1 : 1 ≤ q := hq
    have hbase : R ≤ q * (m + R) := by nlinarith
    have hbase1 : 1 ≤ q * (m + R) := by nlinarith
    dsimp [threshold]
    nlinarith
  have hselected_upper :
      ∑ i ∈ (nestedSelection D R : Finset ℕ), weight i ≤ 1 / A.val k := by
    calc
      ∑ i ∈ (nestedSelection D R : Finset ℕ), weight i ≤
          ∑ i ∈ Finset.Ico k (threshold R), (1 : ℚ) / edgeLcm A i := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hselected_subset
        intro i hiI hiU
        positivity
      _ ≤ 1 / A.val k := sum_Ico_reciprocal_edge_le_inv A hkR
  have hAk : (1 : ℚ) / A.val k ≤ 1 / (k + 1) := by
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast index_succ_le A k)
  have hsum_lower := square_layer_sum_lower p q m R hp hq
  have hfinite :
      (1 : ℚ) / (k + 1) <
        (p : ℚ) / q ^ 2 * ((1 : ℚ) / (m + 1) - 1 / (m + R + 1)) := by
    have hpq_succ : q + 1 ≤ p := by omega
    have hp2 : q ^ 2 + 1 ≤ p ^ 2 := by
      have hsquare := Nat.pow_le_pow_left hpq_succ 2
      nlinarith
    have hqm : q ^ 2 + 1 ≤ m := by simp [m]
    have hnum : q ^ 2 * (m + 1) + 1 ≤ p * (p * m + 1) := by
      have hmul := Nat.mul_le_mul_right m hp2
      nlinarith
    have hasymp :
        (1 : ℚ) / (k + 1) +
            1 / (q ^ 2 * (m + 1) * (p * m + 1)) ≤
          (p : ℚ) / q ^ 2 * (1 / (m + 1)) := by
      have hnumq :
          (q : ℚ) ^ 2 * (m + 1) + 1 ≤ p * (p * m + 1) := by exact_mod_cast hnum
      dsimp [k]
      norm_num [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at hnumq ⊢
      field_simp
      nlinarith
    have herror :
        (p : ℚ) / q ^ 2 * (1 / (m + R + 1)) <
          1 / (q ^ 2 * (m + 1) * (p * m + 1)) := by
      have hRlarge : p * (m + 1) * (p * m + 1) < m + R + 1 := by
        dsimp [R]
        omega
      have hRlargeq :
          (p : ℚ) * (m + 1) * (p * m + 1) < m + R + 1 := by exact_mod_cast hRlarge
      field_simp
      nlinarith
    linarith
  have :
      (p : ℚ) / q ^ 2 * ((1 : ℚ) / (m + 1) - 1 / (m + R + 1)) ≤
        1 / (k + 1) :=
    hsum_lower.trans (hlayers.trans (hselected_upper.trans hAk))
  linarith

theorem frequently_square_count_lt (A : IncreasingPositiveSequence)
    {p q : ℕ} (hq : 0 < q) (hpq : q < p) :
    ∀ n₀, ∃ n ≥ n₀, count A ((q * n) ^ 2) < p * n := by
  intro n₀
  by_contra h
  push Not at h
  exact not_all_square_counts_large A hq hpq h

noncomputable def normalizedCount (A : IncreasingPositiveSequence) (x : ℕ) : ℝ :=
  (count A x : ℝ) / Real.sqrt x

lemma normalizedCount_nonneg (A : IncreasingPositiveSequence) (x : ℕ) :
    0 ≤ normalizedCount A x := by
  exact div_nonneg (by positivity) (Real.sqrt_nonneg _)

theorem frequently_normalizedCount_le_rat (A : IncreasingPositiveSequence)
    (q : ℕ) (hq : 0 < q) :
    ∃ᶠ x in Filter.atTop,
      normalizedCount A x ≤ ((q + 1 : ℕ) : ℝ) / q := by
  rw [Filter.frequently_atTop]
  intro X
  obtain ⟨n, hn, hcount⟩ :=
    frequently_square_count_lt A hq (Nat.lt_succ_self q) (max X 1)
  let x := (q * n) ^ 2
  have hnX : X ≤ n := (le_max_left X 1).trans hn
  have hnpos : 0 < n := lt_of_lt_of_le (by omega : 0 < max X 1) hn
  have hqn : 0 < q * n := Nat.mul_pos hq hnpos
  have hXx : X ≤ x := by
    dsimp [x]
    have hnqn : n ≤ q * n := by nlinarith
    have hqnpow : q * n ≤ (q * n) ^ 2 := by nlinarith
    omega
  refine ⟨x, hXx, ?_⟩
  have hxcast : (x : ℝ) = ((q * n : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast rfl
  have hsqrt : Real.sqrt x = (q * n : ℕ) := by
    rw [hxcast, Real.sqrt_sq_eq_abs, abs_of_nonneg]
    positivity
  have hcount_real : (count A x : ℝ) ≤ ((q + 1) * n : ℕ) := by
    exact_mod_cast (Nat.le_of_lt hcount)
  rw [normalizedCount, hsqrt]
  calc
    (count A x : ℝ) / (q * n : ℕ) ≤ (((q + 1) * n : ℕ) : ℝ) / (q * n : ℕ) := by
      exact div_le_div_of_nonneg_right hcount_real (by positivity)
    _ = ((q + 1 : ℕ) : ℝ) / q := by
      push_cast
      field_simp

theorem liminf_normalizedCount_le_one (A : IncreasingPositiveSequence) :
    Filter.atTop.liminf (normalizedCount A) ≤ 1 := by
  by_contra hle
  have hlt : (1 : ℝ) < Filter.atTop.liminf (normalizedCount A) := lt_of_not_ge hle
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
  let q := n + 1
  have hq : 0 < q := by simp [q]
  have hfreq := frequently_normalizedCount_le_rat A q hq
  have hbounded :
      IsBoundedUnder (fun x y : ℝ ↦ x ≥ y) Filter.atTop (normalizedCount A) := by
    refine ⟨0, ?_⟩
    simpa only [Filter.eventually_map] using
      (Filter.Eventually.of_forall (normalizedCount_nonneg A))
  have hlim :
      Filter.atTop.liminf (normalizedCount A) ≤ ((q + 1 : ℕ) : ℝ) / q :=
    Filter.liminf_le_of_frequently_le hfreq hbounded
  have hrat : ((q + 1 : ℕ) : ℝ) / q < Filter.atTop.liminf (normalizedCount A) := by
    have hqreal : (0 : ℝ) < q := by positivity
    have hrewrite : ((q + 1 : ℕ) : ℝ) / q = 1 + 1 / (n + 1 : ℝ) := by
      dsimp [q]
      push_cast
      field_simp
    rw [hrewrite]
    linarith
  exact (not_lt_of_ge hlim) hrat

end Lcm

end Erdos440Liminf

end

/-! ### Upstream module `ErdosProblems/Erdos440/SharpUpper.lean` -/

section
open scoped BigOperators
open _root_.Filter

namespace Erdos440SharpUpper

/-- A positive strictly increasing sequence of natural numbers. -/
structure IncreasingSequence where
  val : ℕ → ℕ
  positive : ∀ i, 0 < val i
  strictMono : StrictMono val

namespace IncreasingSequence

variable (A : IncreasingSequence)

def gap (i : ℕ) : ℕ := A.val (i + 1) - A.val i

def edgeLcm (i : ℕ) : ℕ := Nat.lcm (A.val i) (A.val (i + 1))

def goodIndices (x : ℕ) : Finset ℕ :=
  (Finset.range x).filter fun i ↦ A.edgeLcm i ≤ x

def countingFunction (x : ℕ) : ℕ := (A.goodIndices x).card

def smallGapIndices (x j : ℕ) : Finset ℕ :=
  (A.goodIndices x).filter fun i ↦ A.gap i ≤ j

def partialGapSum (x j : ℕ) : ℕ :=
  ∑ i ∈ A.smallGapIndices x j, A.gap i

@[simp] theorem mem_goodIndices {i x : ℕ} :
    i ∈ A.goodIndices x ↔ i < x ∧ A.edgeLcm i ≤ x := by
  simp [goodIndices]

theorem val_lt_succ (i : ℕ) : A.val i < A.val (i + 1) :=
  A.strictMono (Nat.lt_succ_self i)

theorem gap_pos (i : ℕ) : 0 < A.gap i := by
  simpa [gap] using Nat.sub_pos_of_lt (A.val_lt_succ i)

theorem gap_add (i : ℕ) : A.val i + A.gap i = A.val (i + 1) := by
  simp [gap, Nat.add_sub_of_le (Nat.le_of_lt (A.val_lt_succ i))]

theorem gcd_le_gap (i : ℕ) : Nat.gcd (A.val i) (A.val (i + 1)) ≤ A.gap i := by
  have hdvd : Nat.gcd (A.val i) (A.val (i + 1)) ∣ A.gap i := by
    rw [gap]
    exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  exact Nat.le_of_dvd (A.gap_pos i) hdvd

theorem product_le_gap_mul {i x j : ℕ} (hi : i ∈ A.goodIndices x)
    (hgap : A.gap i ≤ j) : A.val i * A.val (i + 1) ≤ j * x := by
  have hg := A.gcd_le_gap i
  have hl := (A.mem_goodIndices.mp hi).2
  calc
    A.val i * A.val (i + 1) =
        Nat.gcd (A.val i) (A.val (i + 1)) * Nat.lcm (A.val i) (A.val (i + 1)) := by
          rw [Nat.gcd_mul_lcm]
    _ ≤ A.gap i * x := Nat.mul_le_mul hg hl
    _ ≤ j * x := Nat.mul_le_mul_right x hgap

theorem val_sq_le {i x j : ℕ} (hi : i ∈ A.goodIndices x)
    (hgap : A.gap i ≤ j) : A.val i ^ 2 ≤ j * x := by
  have hp := A.product_le_gap_mul hi hgap
  have hv := Nat.le_of_lt (A.val_lt_succ i)
  nlinarith [Nat.mul_le_mul_left (A.val i) hv]

@[simp] theorem mem_smallGapIndices {i x j : ℕ} :
    i ∈ A.smallGapIndices x j ↔ i ∈ A.goodIndices x ∧ A.gap i ≤ j := by
  simp [smallGapIndices]

theorem val_le_sqrt_mul {i x j : ℕ} (hi : i ∈ A.smallGapIndices x j) :
    A.val i ≤ Nat.sqrt (j * x) := by
  rw [Nat.le_sqrt']
  exact A.val_sq_le (A.mem_smallGapIndices.mp hi).1 (A.mem_smallGapIndices.mp hi).2

theorem sum_gap_range (n : ℕ) :
    (∑ i ∈ Finset.range n, A.gap i) = A.val n - A.val 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have h0 : A.val 0 ≤ A.val n := A.strictMono.monotone (Nat.zero_le n)
      have hn : A.val n ≤ A.val (n + 1) := Nat.le_of_lt (A.val_lt_succ n)
      simp only [gap]
      omega

/-- The selected intervals `[a_i,a_{i+1})` have total length at most the
right endpoint of the last selected interval.  We express this without interval
unions: add the nonselected, nonnegative gaps up to the maximum selected index
and telescope. -/
theorem partialGapSum_le_sqrt_add (x j : ℕ) :
    A.partialGapSum x j ≤ Nat.sqrt (j * x) + j := by
  classical
  let s := A.smallGapIndices x j
  by_cases hs : s.Nonempty
  · let m := s.max' hs
    have hm : m ∈ s := s.max'_mem hs
    have hsubset : s ⊆ Finset.range (m + 1) := by
      intro i hi
      have him : i ≤ m := s.le_max' i hi
      simpa using Nat.lt_succ_of_le him
    have hsum_subset :
        (∑ i ∈ s, A.gap i) ≤ ∑ i ∈ Finset.range (m + 1), A.gap i := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsubset (by simp)
    have htel :
        (∑ i ∈ Finset.range (m + 1), A.gap i) = A.val (m + 1) - A.val 0 := by
      exact A.sum_gap_range (m + 1)
    have hendpoint : A.val (m + 1) ≤ Nat.sqrt (j * x) + j := by
      rw [← A.gap_add m]
      exact Nat.add_le_add (A.val_le_sqrt_mul hm) (A.mem_smallGapIndices.mp hm).2
    calc
      A.partialGapSum x j = ∑ i ∈ s, A.gap i := rfl
      _ ≤ ∑ i ∈ Finset.range (m + 1), A.gap i := hsum_subset
      _ = A.val (m + 1) - A.val 0 := htel
      _ ≤ A.val (m + 1) := Nat.sub_le _ _
      _ ≤ Nat.sqrt (j * x) + j := hendpoint
  · have : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp [partialGapSum, s, this]

/-- At the full gap cutoff the intervals all end by `x`, so their total
length is at most `x`. -/
theorem partialGapSum_diagonal_le (x : ℕ) : A.partialGapSum x x ≤ x := by
  classical
  have hgap_of_good : ∀ {i}, i ∈ A.goodIndices x → A.gap i ≤ x := by
    intro i hi
    have hlcm_pos : 0 < A.edgeLcm i :=
      Nat.lcm_pos (A.positive i) (A.positive (i + 1))
    have hright : A.val (i + 1) ≤ A.edgeLcm i :=
      Nat.le_of_dvd hlcm_pos (Nat.dvd_lcm_right _ _)
    exact (Nat.sub_le _ _).trans (hright.trans (A.mem_goodIndices.mp hi).2)
  have hsmall : A.smallGapIndices x x = A.goodIndices x := by
    ext i
    simp only [mem_smallGapIndices]
    constructor
    · exact And.left
    · intro hi
      exact ⟨hi, hgap_of_good hi⟩
  let s := A.goodIndices x
  by_cases hs : s.Nonempty
  · let m := s.max' hs
    have hm : m ∈ s := s.max'_mem hs
    have hsubset : s ⊆ Finset.range (m + 1) := by
      intro i hi
      simpa using Nat.lt_succ_of_le (s.le_max' i hi)
    have hsum_subset :
        (∑ i ∈ s, A.gap i) ≤ ∑ i ∈ Finset.range (m + 1), A.gap i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (by simp)
    have hendpoint : A.val (m + 1) ≤ x := by
      have hlcm_pos : 0 < A.edgeLcm m :=
        Nat.lcm_pos (A.positive m) (A.positive (m + 1))
      have hright : A.val (m + 1) ≤ A.edgeLcm m :=
        Nat.le_of_dvd hlcm_pos (Nat.dvd_lcm_right _ _)
      exact hright.trans (A.mem_goodIndices.mp hm).2
    calc
      A.partialGapSum x x = ∑ i ∈ s, A.gap i := by simp [partialGapSum, hsmall, s]
      _ ≤ ∑ i ∈ Finset.range (m + 1), A.gap i := hsum_subset
      _ = A.val (m + 1) - A.val 0 := A.sum_gap_range (m + 1)
      _ ≤ A.val (m + 1) := Nat.sub_le _ _
      _ ≤ x := hendpoint
  · have : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp [partialGapSum, hsmall, s, this]

theorem gap_le_of_mem_goodIndices {i x : ℕ} (hi : i ∈ A.goodIndices x) :
    A.gap i ≤ x := by
  have hlcm_pos : 0 < A.edgeLcm i := by
    exact Nat.lcm_pos (A.positive i) (A.positive (i + 1))
  have hright : A.val (i + 1) ≤ A.edgeLcm i := by
    exact Nat.le_of_dvd hlcm_pos (Nat.dvd_lcm_right _ _)
  exact (Nat.sub_le _ _).trans (hright.trans (A.mem_goodIndices.mp hi).2)

/-- The finite telescoping identity behind Abel summation. -/
theorem one_eq_gap_div_add_sum (d x : ℕ) (hd : 0 < d) (hdx : d ≤ x) :
    (1 : ℝ) = (d : ℝ) / x +
      ∑ j ∈ Finset.Ico d x, (d : ℝ) / ((j : ℝ) * (j + 1)) := by
  induction x with
  | zero => omega
  | succ x ih =>
      by_cases heq : d = x + 1
      · subst d
        have hne : (↑(x + 1) : ℝ) ≠ 0 := by positivity
        rw [Finset.Ico_self, Finset.sum_empty, add_zero, div_self hne]
      · have hdx' : d ≤ x := by omega
        rw [Finset.sum_Ico_succ_top hdx']
        have hxnat : 0 < x := hd.trans_le hdx'
        have hx : (x : ℝ) ≠ 0 := by exact_mod_cast hxnat.ne'
        have hxs : ((x : ℝ) + 1) ≠ 0 := by positivity
        have halg :
            (d : ℝ) / (x + 1) + (d : ℝ) / ((x : ℝ) * (x + 1)) = (d : ℝ) / x := by
          field_simp
        calc
          (1 : ℝ) = (d : ℝ) / x +
              ∑ j ∈ Finset.Ico d x, (d : ℝ) / ((j : ℝ) * (j + 1)) := ih hdx'
          _ = (d : ℝ) / (x + 1) +
              (∑ j ∈ Finset.Ico d x, (d : ℝ) / ((j : ℝ) * (j + 1)) +
                (d : ℝ) / ((x : ℝ) * (x + 1))) := by
                  rw [← halg]
                  ring
          _ = (d : ℝ) / (↑(x + 1) : ℝ) +
              (∑ j ∈ Finset.Ico d x, (d : ℝ) / ((j : ℝ) * (j + 1)) +
                (d : ℝ) / ((x : ℝ) * (x + 1))) := by
                  norm_num

theorem filter_Ico_one_eq_Ico (d x : ℕ) (hd : 0 < d) :
    (Finset.Ico 1 x).filter (fun j ↦ d ≤ j) = Finset.Ico d x := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_Ico]
  omega

theorem one_eq_gap_div_add_sum_if (d x : ℕ) (hd : 0 < d) (hdx : d ≤ x) :
    (1 : ℝ) = (d : ℝ) / x +
      ∑ j ∈ Finset.Ico 1 x,
        if d ≤ j then (d : ℝ) / ((j : ℝ) * (j + 1)) else 0 := by
  rw [← Finset.sum_filter]
  rw [filter_Ico_one_eq_Ico d x hd]
  exact one_eq_gap_div_add_sum d x hd hdx

theorem sum_good_if_div (x j : ℕ) (D : ℝ) :
    (∑ i ∈ A.goodIndices x,
        if A.gap i ≤ j then (A.gap i : ℝ) / D else 0) =
      (A.partialGapSum x j : ℝ) / D := by
  rw [← Finset.sum_filter]
  change (∑ i ∈ A.smallGapIndices x j, (A.gap i : ℝ) / D) = _
  change (∑ i ∈ A.smallGapIndices x j, (A.gap i : ℝ) / D) =
    (↑(∑ i ∈ A.smallGapIndices x j, A.gap i) : ℝ) / D
  rw [Nat.cast_sum, Finset.sum_div]

/-- Exact finite Abel summation for the gap distribution of good edges. -/
theorem countingFunction_abel (x : ℕ) :
    (A.countingFunction x : ℝ) = (A.partialGapSum x x : ℝ) / x +
      ∑ j ∈ Finset.Ico 1 x,
        (A.partialGapSum x j : ℝ) / ((j : ℝ) * (j + 1)) := by
  classical
  calc
    (A.countingFunction x : ℝ) = ∑ i ∈ A.goodIndices x, (1 : ℝ) := by
      simp [countingFunction]
    _ = ∑ i ∈ A.goodIndices x,
        ((A.gap i : ℝ) / x +
          ∑ j ∈ Finset.Ico 1 x,
            if A.gap i ≤ j then
              (A.gap i : ℝ) / ((j : ℝ) * (j + 1)) else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact one_eq_gap_div_add_sum_if (A.gap i) x (A.gap_pos i)
        (A.gap_le_of_mem_goodIndices hi)
    _ = (∑ i ∈ A.goodIndices x, (A.gap i : ℝ) / x) +
        ∑ i ∈ A.goodIndices x,
          ∑ j ∈ Finset.Ico 1 x,
            if A.gap i ≤ j then
              (A.gap i : ℝ) / ((j : ℝ) * (j + 1)) else 0 := by
      rw [Finset.sum_add_distrib]
    _ = (A.partialGapSum x x : ℝ) / x +
        ∑ i ∈ A.goodIndices x,
          ∑ j ∈ Finset.Ico 1 x,
            if A.gap i ≤ j then
              (A.gap i : ℝ) / ((j : ℝ) * (j + 1)) else 0 := by
      congr 1
      calc
        (∑ i ∈ A.goodIndices x, (A.gap i : ℝ) / x) =
            ∑ i ∈ A.goodIndices x,
              if A.gap i ≤ x then (A.gap i : ℝ) / x else 0 := by
                apply Finset.sum_congr rfl
                intro i hi
                simp [A.gap_le_of_mem_goodIndices hi]
        _ = (A.partialGapSum x x : ℝ) / x := A.sum_good_if_div x x (x : ℝ)
    _ = (A.partialGapSum x x : ℝ) / x +
        ∑ j ∈ Finset.Ico 1 x,
          ∑ i ∈ A.goodIndices x,
            if A.gap i ≤ j then
              (A.gap i : ℝ) / ((j : ℝ) * (j + 1)) else 0 := by
      rw [Finset.sum_comm]
    _ = (A.partialGapSum x x : ℝ) / x +
        ∑ j ∈ Finset.Ico 1 x,
          (A.partialGapSum x j : ℝ) / ((j : ℝ) * (j + 1)) := by
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      exact A.sum_good_if_div x j ((j : ℝ) * (j + 1))

/-- The sharp finite upper estimate before replacing natural square roots by
real square roots. -/
theorem countingFunction_le_natSqrt_sum (x : ℕ) (hx : 0 < x) :
    (A.countingFunction x : ℝ) ≤ 1 +
      ∑ j ∈ Finset.Ico 1 x,
        ((Nat.sqrt (j * x) : ℕ) + j : ℝ) / ((j : ℝ) * (j + 1)) := by
  rw [A.countingFunction_abel x]
  have hfirst : (A.partialGapSum x x : ℝ) / x ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < x)]
    exact_mod_cast A.partialGapSum_diagonal_le x
  have hsum :
      (∑ j ∈ Finset.Ico 1 x,
          (A.partialGapSum x j : ℝ) / ((j : ℝ) * (j + 1))) ≤
        ∑ j ∈ Finset.Ico 1 x,
          ((Nat.sqrt (j * x) : ℕ) + j : ℝ) / ((j : ℝ) * (j + 1)) := by
    apply Finset.sum_le_sum
    intro j hj
    apply div_le_div_of_nonneg_right
    · exact_mod_cast A.partialGapSum_le_sqrt_add x j
    · positivity
  linarith

noncomputable def sharpKernel (j : ℕ) : ℝ :=
  1 / (Real.sqrt j * (j + 1))

noncomputable def harmonicKernel (j : ℕ) : ℝ :=
  1 / (j + 1 : ℕ)

theorem sharpKernel_nonneg (j : ℕ) : 0 ≤ sharpKernel j := by
  unfold sharpKernel
  positivity

theorem sharpKernel_le_pseries (j : ℕ) :
    sharpKernel j ≤ 1 / (j : ℝ) ^ (3 / 2 : ℝ) := by
  rcases j with _ | j
  · simp [sharpKernel]
  · have hj : (0 : ℝ) < (j + 1 : ℕ) := by positivity
    have hsqrt : 0 < Real.sqrt (j + 1 : ℕ) := Real.sqrt_pos.2 hj
    have hden :
        Real.sqrt (j + 1 : ℕ) * (j + 1 : ℕ) ≤
          Real.sqrt (j + 1 : ℕ) * ((j + 1 : ℕ) + 1) := by
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hsqrt)
      norm_num
    have hpow :
        Real.sqrt (j + 1 : ℕ) * (j + 1 : ℕ) =
          ((j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      convert (Real.rpow_add_one hj.ne' (1 / 2 : ℝ)).symm using 1
      norm_num
    rw [sharpKernel, ← hpow]
    exact one_div_le_one_div_of_le (mul_pos hsqrt hj) hden

theorem summable_sharpKernel : Summable sharpKernel := by
  apply Summable.of_nonneg_of_le sharpKernel_nonneg sharpKernel_le_pseries
  exact Real.summable_one_div_nat_rpow.mpr (by norm_num)

noncomputable def sharpConstant : ℝ := ∑' j : ℕ, sharpKernel j

theorem sharp_partial_le_constant (s : Finset ℕ) :
    (∑ j ∈ s, sharpKernel j) ≤ sharpConstant := by
  exact summable_sharpKernel.sum_le_tsum s (fun j _ ↦ sharpKernel_nonneg j)

theorem natSqrt_summand_le_kernel (x j : ℕ) (hj : 0 < j) :
    ((Nat.sqrt (j * x) : ℕ) + j : ℝ) / ((j : ℝ) * (j + 1)) ≤
      Real.sqrt x * sharpKernel j + harmonicKernel j := by
  have hsqrt : (Nat.sqrt (j * x) : ℝ) ≤ Real.sqrt j * Real.sqrt x := by
    calc
      (Nat.sqrt (j * x) : ℝ) ≤ Real.sqrt (↑(j * x) : ℝ) :=
        Real.nat_sqrt_le_real_sqrt
      _ = Real.sqrt ((j : ℝ) * (x : ℝ)) := by norm_num
      _ = Real.sqrt j * Real.sqrt x := Real.sqrt_mul (by positivity) _
  have hden : (0 : ℝ) ≤ (j : ℝ) * (j + 1) := by positivity
  calc
    ((Nat.sqrt (j * x) : ℕ) + j : ℝ) / ((j : ℝ) * (j + 1)) ≤
        (Real.sqrt j * Real.sqrt x + j) / ((j : ℝ) * (j + 1)) := by
      apply div_le_div_of_nonneg_right _ hden
      simpa only [add_comm] using add_le_add_right hsqrt (j : ℝ)
    _ = Real.sqrt x * sharpKernel j + harmonicKernel j := by
      have hjr : (0 : ℝ) < j := by exact_mod_cast hj
      have hsr : 0 < Real.sqrt j := Real.sqrt_pos.2 hjr
      have hsq : Real.sqrt j * Real.sqrt j = (j : ℝ) := by
        nlinarith [Real.sq_sqrt (le_of_lt hjr)]
      simp only [sharpKernel, harmonicKernel]
      norm_num only [Nat.cast_add, Nat.cast_one]
      field_simp
      nlinarith

/-- Sharp finite upper bound with precisely the Erdős--Szemerédi series kernel
and a harmonic error. -/
theorem countingFunction_le_sharp_partial (x : ℕ) (hx : 0 < x) :
    (A.countingFunction x : ℝ) ≤ 1 +
      Real.sqrt x * (∑ j ∈ Finset.Ico 1 x, sharpKernel j) +
      ∑ j ∈ Finset.Ico 1 x, harmonicKernel j := by
  calc
    (A.countingFunction x : ℝ) ≤ 1 +
        ∑ j ∈ Finset.Ico 1 x,
          ((Nat.sqrt (j * x) : ℕ) + j : ℝ) / ((j : ℝ) * (j + 1)) :=
      A.countingFunction_le_natSqrt_sum x hx
    _ ≤ 1 + ∑ j ∈ Finset.Ico 1 x,
        (Real.sqrt x * sharpKernel j + harmonicKernel j) := by
      have hsum :
          (∑ j ∈ Finset.Ico 1 x,
            ((Nat.sqrt (j * x) : ℕ) + j : ℝ) / ((j : ℝ) * (j + 1))) ≤
          ∑ j ∈ Finset.Ico 1 x,
            (Real.sqrt x * sharpKernel j + harmonicKernel j) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjone : 1 ≤ j := (Finset.mem_Ico.mp hj).1
        exact natSqrt_summand_le_kernel x j (Nat.zero_lt_of_lt hjone)
      linarith
    _ = 1 + Real.sqrt x * (∑ j ∈ Finset.Ico 1 x, sharpKernel j) +
        ∑ j ∈ Finset.Ico 1 x, harmonicKernel j := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      ring

theorem harmonic_partial_le_one_add_log (x : ℕ) :
    (∑ j ∈ Finset.Ico 1 x, harmonicKernel j) ≤ 1 + Real.log x := by
  have hsubset : Finset.Ico 1 x ⊆ Finset.range x := by
    intro j hj
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
  have hsum :
      (∑ j ∈ Finset.Ico 1 x, harmonicKernel j) ≤
        ∑ j ∈ Finset.range x, harmonicKernel j := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hsubset (by
      intro j hj hnot
      unfold harmonicKernel
      positivity)
  have heq :
      (∑ j ∈ Finset.range x, harmonicKernel j) = (harmonic x : ℝ) := by
    simp only [harmonicKernel, harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    simp only [one_div]
  calc
    (∑ j ∈ Finset.Ico 1 x, harmonicKernel j) ≤
        ∑ j ∈ Finset.range x, harmonicKernel j := hsum
    _ = (harmonic x : ℝ) := heq
    _ ≤ 1 + Real.log x := harmonic_le_one_add_log x

theorem countingFunction_div_sqrt_le (x : ℕ) (hx : 0 < x) :
    (A.countingFunction x : ℝ) / Real.sqrt x ≤
      sharpConstant + (2 + Real.log x) / Real.sqrt x := by
  have hfinite := A.countingFunction_le_sharp_partial x hx
  have hpartial :
      (∑ j ∈ Finset.Ico 1 x, sharpKernel j) ≤ sharpConstant :=
    sharp_partial_le_constant _
  have hmul :
      Real.sqrt x * (∑ j ∈ Finset.Ico 1 x, sharpKernel j) ≤
        Real.sqrt x * sharpConstant :=
    mul_le_mul_of_nonneg_left hpartial (Real.sqrt_nonneg _)
  have hharm := harmonic_partial_le_one_add_log x
  have hnum :
      (A.countingFunction x : ℝ) ≤
        Real.sqrt x * sharpConstant + (2 + Real.log x) := by
    linarith
  have hsqrt : 0 < Real.sqrt x := Real.sqrt_pos.2 (by exact_mod_cast hx)
  calc
    (A.countingFunction x : ℝ) / Real.sqrt x ≤
        (Real.sqrt x * sharpConstant + (2 + Real.log x)) / Real.sqrt x :=
      div_le_div_of_nonneg_right hnum hsqrt.le
    _ = sharpConstant + (2 + Real.log x) / Real.sqrt x := by
      field_simp

theorem tendsto_harmonicError :
    Tendsto (fun x : ℕ ↦ (2 + Real.log x) / Real.sqrt x) atTop (nhds 0) := by
  have hcast : Tendsto (fun x : ℕ ↦ (x : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hsqrt : Tendsto (fun x : ℕ ↦ Real.sqrt x) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hcast
  have hconst : Tendsto (fun x : ℕ ↦ (2 : ℝ) / Real.sqrt x) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsqrt
  have hlogReal :
      Tendsto (fun y : ℝ ↦ Real.log y / Real.sqrt y) atTop (nhds 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
  have hlog : Tendsto (fun x : ℕ ↦ Real.log x / Real.sqrt x) atTop (nhds 0) :=
    hlogReal.comp hcast
  convert hconst.add hlog using 1
  · funext x
    ring_nf
  · norm_num

/-- Epsilon/eventual formulation of `limsup (A(x)/sqrt x) ≤ c`. -/
theorem eventually_countingFunction_div_sqrt_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop,
      (A.countingFunction x : ℝ) / Real.sqrt x ≤ sharpConstant + ε := by
  have herr : ∀ᶠ x : ℕ in atTop, (2 + Real.log x) / Real.sqrt x < ε :=
    (tendsto_order.1 tendsto_harmonicError).2 ε hε
  filter_upwards [herr, eventually_gt_atTop 0] with x hxerr hxpos
  have hmain := A.countingFunction_div_sqrt_le x hxpos
  linarith

end IncreasingSequence

end Erdos440SharpUpper

end

/-! ### Upstream module `ErdosProblems/Erdos440/Constant.lean` -/

section
/-!
# The analytic constant in Erdős Problem 440

This file isolates the convergent series

`c = ∑ d ≥ 1, 1 / (√d (d + 1))`.

The indexing below is shifted by one, so that the `n`-th term has `d = n + 1`.
-/

open scoped BigOperators _root_.Topology
open _root_.Filter _root_.Finset

namespace Erdos440Constant

/-- The `d = n + 1` term of the sharp Erdős--Szemerédi constant. -/
noncomputable def sharpTerm (n : ℕ) : ℝ :=
  1 / (Real.sqrt (n + 1 : ℝ) * (n + 2 : ℝ))

/-- The same kernel with the mathematical (unshifted) positive index `d`.
Its value at `d = 0` is zero. -/
noncomputable def unshiftedSharpTerm (d : ℕ) : ℝ :=
  1 / (Real.sqrt d * (d + 1 : ℝ))

/-- The sharp universal coefficient, indexed over positive integers. -/
noncomputable def sharpConstant : ℝ :=
  ∑' n : ℕ, sharpTerm n

/-- The first `N` positive-index terms of the sharp series. -/
noncomputable def sharpPartialSum (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, sharpTerm n

/-- The first `N` terms in the difference-of-square-roots form used by
partial summation in the sharp estimate. -/
noncomputable def incrementPartialSum (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N,
    (Real.sqrt (n + 1 : ℝ) - Real.sqrt n) / (n + 1 : ℝ)

@[simp] theorem unshiftedSharpTerm_zero : unshiftedSharpTerm 0 = 0 := by
  simp [unshiftedSharpTerm]

@[simp] theorem unshiftedSharpTerm_succ (n : ℕ) :
    unshiftedSharpTerm (n + 1) = sharpTerm n := by
  unfold unshiftedSharpTerm sharpTerm
  norm_num only [Nat.cast_add, Nat.cast_one]
  ring

private lemma three_halves_rpow (n : ℕ) :
    |(n : ℝ) + 1| ^ (3 / 2 : ℝ) =
      Real.sqrt (n + 1 : ℝ) * (n + 1 : ℝ) := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [abs_of_pos hpos, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
    Real.rpow_add hpos]
  simp only [Real.rpow_one, ← Real.sqrt_eq_rpow]

theorem sharpTerm_nonneg (n : ℕ) : 0 ≤ sharpTerm n := by
  unfold sharpTerm
  positivity

theorem summable_sharpTerm : Summable sharpTerm := by
  have hp : Summable (fun n : ℕ ↦ 1 / |(n : ℝ) + 1| ^ (3 / 2 : ℝ)) :=
    (Real.summable_one_div_nat_add_rpow 1 (3 / 2)).2 (by norm_num)
  apply Summable.of_nonneg_of_le (f := fun n : ℕ ↦
      1 / |(n : ℝ) + 1| ^ (3 / 2 : ℝ))
  · intro n
    unfold sharpTerm
    positivity
  · intro n
    unfold sharpTerm
    rw [three_halves_rpow]
    apply one_div_le_one_div_of_le
    · positivity
    · gcongr
      norm_num
  · exact hp

theorem summable_unshiftedSharpTerm : Summable unshiftedSharpTerm := by
  apply (summable_nat_add_iff 1).mp
  simpa only [unshiftedSharpTerm_succ] using summable_sharpTerm

/-- This makes explicit that the shifted definition of `sharpConstant` is
literally the series over `d ≥ 1` from the mathematical statement. -/
theorem sharpConstant_eq_unshifted_tsum :
    sharpConstant = ∑' d : ℕ, unshiftedSharpTerm d := by
  have htail := summable_unshiftedSharpTerm.sum_add_tsum_nat_add 1
  rw [sharpConstant]
  calc
    (∑' n : ℕ, sharpTerm n) =
        ∑' n : ℕ, unshiftedSharpTerm (n + 1) := by
      apply tsum_congr
      intro n
      rw [unshiftedSharpTerm_succ]
    _ = ∑' d : ℕ, unshiftedSharpTerm d := by
      simpa only [sum_range_one, unshiftedSharpTerm_zero, zero_add] using htail

theorem sharpPartialSum_le_constant (N : ℕ) :
    sharpPartialSum N ≤ sharpConstant := by
  unfold sharpPartialSum sharpConstant
  exact summable_sharpTerm.sum_le_tsum (Finset.range N)
    (fun n _ ↦ sharpTerm_nonneg n)

theorem sharpPartialSum_tendsto :
    Tendsto sharpPartialSum atTop (nhds sharpConstant) := by
  unfold sharpPartialSum sharpConstant
  exact summable_sharpTerm.hasSum.tendsto_sum_nat

theorem sqrt_remainder_tendsto :
    Tendsto (fun N : ℕ ↦ Real.sqrt N / (N + 1 : ℝ)) atTop (nhds 0) := by
  have hsqrt : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun N : ℕ ↦ (Real.sqrt (N : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hsqrt
  apply squeeze_zero' (g := fun N : ℕ ↦ (Real.sqrt (N : ℝ))⁻¹)
  · filter_upwards with N
    positivity
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hspos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hN)
    have hsquare : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) :=
      Real.sq_sqrt (by positivity)
    rw [inv_eq_one_div, le_div_iff₀ hspos, div_mul_eq_mul_div, ← pow_two, hsquare]
    exact (div_le_one (by positivity)).2 (by norm_num)
  · exact hinv

/-- Finite Abel-summation identity.  In unshifted notation this says

`sum_{d=1}^N (√d - √(d-1))/d = sum_{d=1}^N 1/(√d(d+1)) + √N/(N+1)`.
-/
theorem incrementPartialSum_eq (N : ℕ) :
    incrementPartialSum N =
      sharpPartialSum N + Real.sqrt N / (N + 1 : ℝ) := by
  induction N with
  | zero => norm_num [incrementPartialSum, sharpPartialSum]
  | succ N ih =>
      simp only [incrementPartialSum, sharpPartialSum] at ih ⊢
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      unfold sharpTerm
      have hspos : 0 < Real.sqrt (N + 1 : ℝ) := by positivity
      have hsquare : Real.sqrt (N + 1 : ℝ) ^ 2 = (N + 1 : ℝ) :=
        Real.sq_sqrt (by positivity)
      have hlocal :
          Real.sqrt N / (N + 1 : ℝ) +
              (Real.sqrt (N + 1 : ℝ) - Real.sqrt N) / (N + 1 : ℝ) =
            1 / (Real.sqrt (N + 1 : ℝ) * (N + 2 : ℝ)) +
              Real.sqrt (N + 1 : ℝ) / (N + 2 : ℝ) := by
        field_simp
        nlinarith
      calc
        _ = (∑ x ∈ Finset.range N,
                1 / (Real.sqrt (x + 1 : ℝ) * (x + 2 : ℝ))) +
              (Real.sqrt N / (N + 1 : ℝ) +
                (Real.sqrt (N + 1 : ℝ) - Real.sqrt N) / (N + 1 : ℝ)) := by
            ring
        _ = (∑ x ∈ Finset.range N,
                1 / (Real.sqrt (x + 1 : ℝ) * (x + 2 : ℝ))) +
              (1 / (Real.sqrt (N + 1 : ℝ) * (N + 2 : ℝ)) +
                Real.sqrt (N + 1 : ℝ) / (N + 2 : ℝ)) := by
            rw [hlocal]
        _ = _ := by
            norm_num [Nat.cast_add, Nat.cast_one]
            ring

theorem incrementPartialSum_tendsto :
    Tendsto incrementPartialSum atTop (nhds sharpConstant) := by
  have h := sharpPartialSum_tendsto.add sqrt_remainder_tendsto
  simpa only [add_zero] using h.congr'
    (Eventually.of_forall fun N ↦ (incrementPartialSum_eq N).symm)

/-- The logarithmic/harmonic loss occurring in the finite sharp bound. -/
noncomputable def harmonicError (x : ℕ) : ℝ :=
  (2 + Real.log x) / Real.sqrt x

theorem harmonicError_tendsto :
    Tendsto harmonicError atTop (nhds 0) := by
  have hcast : Tendsto (fun x : ℕ ↦ (x : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hsqrt : Tendsto (fun x : ℕ ↦ Real.sqrt x) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hcast
  have hconst : Tendsto (fun x : ℕ ↦ (2 : ℝ) / Real.sqrt x) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsqrt
  have hlogReal :
      Tendsto (fun y : ℝ ↦ Real.log y / Real.sqrt y) atTop (nhds 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop
        (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
  have hlog : Tendsto (fun x : ℕ ↦ Real.log x / Real.sqrt x) atTop (nhds 0) :=
    hlogReal.comp hcast
  unfold harmonicError
  convert hconst.add hlog using 1
  · funext x
    ring_nf
  · norm_num

/-- An abstract bridge from the standard finite sharp estimate to its
eventual `c + ε` consequence.  It can be applied directly to the counting
function once its finite estimate has been established. -/
theorem eventually_normalized_le_of_finite_bound
    (F : ℕ → ℝ)
    (hfinite : ∀ x : ℕ, 0 < x →
      F x / Real.sqrt x ≤ sharpConstant + harmonicError x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop,
      F x / Real.sqrt x ≤ sharpConstant + ε := by
  have herr : ∀ᶠ x : ℕ in atTop, harmonicError x < ε :=
    (tendsto_order.1 harmonicError_tendsto).2 ε hε
  filter_upwards [herr, eventually_gt_atTop 0] with x hxerr hxpos
  exact (hfinite x hxpos).trans (by linarith)

end Erdos440Constant

end

/-! ### Upstream module `ErdosProblems/Erdos440/SharpConstruction.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

namespace Erdos440SharpConstruction

open scoped BigOperators
open _root_.Filter

set_option autoImplicit false

/-!
This file isolates the finite blocks in the sharpness construction for
Erdős Problem 440.  For a height `X` and a gap parameter `d`, the block
consists of the multiples `d*m` with

`sqrt ((d-1)X) / d < m < sqrt (X/d)`.

The slightly shortened upper endpoint makes the lcm estimate integral and
free of rounding qualifications.  It loses at most a bounded number of terms
from each block, which is harmless in the diagonal construction.
-/

/-- First multiplier in the `d`-th finite block. -/
def blockStart (X d : ℕ) : ℕ := Nat.sqrt ((d - 1) * X) / d + 1

/-- Exclusive upper endpoint for multipliers in the `d`-th finite block. -/
def blockStop (X d : ℕ) : ℕ := Nat.sqrt (X / d)

/-- The ordered `d`-th block. -/
def block (X d : ℕ) : List ℕ :=
  (List.Ico (blockStart X d) (blockStop X d)).map (d * ·)

@[simp] theorem length_block (X d : ℕ) :
    (block X d).length = blockStop X d - blockStart X d := by
  simp [block]

@[simp] theorem mem_block {X d a : ℕ} :
    a ∈ block X d ↔ ∃ m, blockStart X d ≤ m ∧ m < blockStop X d ∧ a = d * m := by
  simp [block]
  aesop

/-- Every block is strictly increasing when its gap parameter is positive. -/
theorem block_pairwise_lt {X d : ℕ} (hd : 0 < d) :
    (block X d).Pairwise (· < ·) := by
  rw [block, List.pairwise_map]
  exact (List.Ico.pairwise_lt _ _).imp (Nat.mul_lt_mul_left hd).2

/-- Scaling two consecutive coprime integers by `d` scales their lcm by `d`. -/
theorem lcm_consecutive_multiples (d m : ℕ) :
    Nat.lcm (d * m) (d * (m + 1)) = d * (m * (m + 1)) := by
  rw [Nat.lcm_mul_left]
  rw [Nat.Coprime.lcm_eq_mul]
  simp [Nat.Coprime]

/-- The conservative upper endpoint of a block gives the required lcm bound. -/
theorem lcm_consecutive_multiples_le {X d m : ℕ}
    (hm : m + 1 ≤ blockStop X d) :
    Nat.lcm (d * m) (d * (m + 1)) ≤ X := by
  rw [lcm_consecutive_multiples]
  have hsquare : (blockStop X d) * (blockStop X d) ≤ X / d := by
    exact Nat.sqrt_le (X / d)
  have hmm : m * (m + 1) ≤ (blockStop X d) * (blockStop X d) := by
    exact Nat.mul_le_mul (Nat.le_trans (Nat.le_succ m) hm) hm
  have hmul : d * (m * (m + 1)) ≤ d * (X / d) :=
    Nat.mul_le_mul_left d (hmm.trans hsquare)
  exact hmul.trans (Nat.mul_div_le X d)

/-- Every adjacent pair inside a block has lcm at most `X`. -/
theorem block_isChain_lcm_le {X d : ℕ} :
    (block X d).IsChain fun a b ↦ Nat.lcm a b ≤ X := by
  rw [block, List.isChain_map]
  exact (List.Ico.isChain_succ _ _).imp_of_mem_imp fun m n _ hn hnstep ↦ by
    subst n
    apply lcm_consecutive_multiples_le
    exact Nat.le_of_lt (List.Ico.mem.mp hn).2

/-- Every term of the `d`-th block lies at or below the upper quadratic
boundary `d*X`. -/
theorem sq_le_mul_of_mem_block {X d a : ℕ} (ha : a ∈ block X d) :
    a * a ≤ d * X := by
  obtain ⟨m, _, hmstop, rfl⟩ := mem_block.mp ha
  have hmle : m * m ≤ X / d :=
    Nat.le_sqrt.mp (Nat.le_of_lt hmstop)
  calc
    (d * m) * (d * m) = (d * d) * (m * m) := by ring
    _ ≤ (d * d) * (X / d) := Nat.mul_le_mul_left (d * d) hmle
    _ = d * (d * (X / d)) := by ring
    _ ≤ d * X := Nat.mul_le_mul_left d (Nat.mul_div_le X d)

/-- Every term of a positive-parameter block is strictly above its lower
quadratic boundary. -/
theorem mul_lt_sq_of_mem_block {X d a : ℕ} (hd : 0 < d)
    (ha : a ∈ block X d) :
    (d - 1) * X < a * a := by
  obtain ⟨m, hmstart, _, rfl⟩ := mem_block.mp ha
  have hquot : Nat.sqrt ((d - 1) * X) / d < m := by
    simpa [blockStart] using hmstart
  have hsqrt : Nat.sqrt ((d - 1) * X) < d * m := by
    simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hd).mp hquot
  have hsq :
      (Nat.sqrt ((d - 1) * X) + 1) *
          (Nat.sqrt ((d - 1) * X) + 1) ≤ (d * m) * (d * m) :=
    Nat.mul_le_mul (Nat.succ_le_of_lt hsqrt) (Nat.succ_le_of_lt hsqrt)
  exact (Nat.lt_succ_sqrt ((d - 1) * X)).trans_le hsq

/-- Blocks with increasing gap parameters occupy disjoint ordered quadratic
annuli, so every entry of the earlier block precedes every entry of the later
block. -/
theorem lt_of_mem_blocks {X d e a b : ℕ} (hd : 0 < d) (hde : d < e)
    (ha : a ∈ block X d) (hb : b ∈ block X e) : a < b := by
  have ha2 : a * a ≤ d * X := sq_le_mul_of_mem_block ha
  have hde' : d ≤ e - 1 := by omega
  have hmid : d * X ≤ (e - 1) * X := Nat.mul_le_mul_right X hde'
  have hb2 : (e - 1) * X < b * b :=
    mul_lt_sq_of_mem_block (lt_trans hd hde) hb
  exact Nat.mul_self_lt_mul_self_iff.mp (ha2.trans_lt (hmid.trans_lt hb2))

/-- Concatenation of the first `J` positive blocks. -/
def initialBlocks (X J : ℕ) : List ℕ :=
  (List.Ico 1 (J + 1)).flatMap (block X)

/-- The finite block construction, including all blocks with parameters
`1,...,J`, is a strictly increasing list. -/
theorem initialBlocks_pairwise_lt (X J : ℕ) :
    (initialBlocks X J).Pairwise (· < ·) := by
  rw [initialBlocks, List.pairwise_flatMap]
  constructor
  · intro d hd
    exact block_pairwise_lt (List.Ico.mem.mp hd).1
  · exact (List.Ico.pairwise_lt 1 (J + 1)).imp_of_mem
      (fun hd _ hde ↦ fun a ha b hb ↦
        lt_of_mem_blocks (List.Ico.mem.mp hd).1 hde ha hb)

/-- The exact length of a block yields a convenient rounding-error estimate:
the expected difference of the two integer square-root cutoffs exceeds the
actual length by at most one. -/
theorem blockStop_le_length_add_start (X d : ℕ) :
    blockStop X d ≤ (block X d).length + blockStart X d := by
  simp only [length_block]
  omega

/-- Expanded exact cardinal formula for the `d`-th block. -/
theorem length_block_eq_sqrt_cutoffs (X d : ℕ) :
    (block X d).length =
      Nat.sqrt (X / d) - Nat.sqrt ((d - 1) * X) / d - 1 := by
  simp only [length_block, blockStop, blockStart]
  omega

/-- The length of the concatenated finite construction is the sum of its
block lengths; this is the finite sum whose normalized limit gives the
partial sums of the Erdős--Szemerédi constant. -/
theorem length_initialBlocks (X J : ℕ) :
    (initialBlocks X J).length =
      ((List.Ico 1 (J + 1)).map fun d ↦ (block X d).length).sum := by
  simp [initialBlocks]

/-- Indices of adjacent pairs in a finite list whose lcm is at most `X`.
The `getD` defaults are never used on the range in question. -/
def goodInternalEdgeIndices (X : ℕ) (l : List ℕ) : Finset ℕ :=
  (Finset.range (l.length - 1)).filter fun i ↦
    Nat.lcm (l.getD i 0) (l.getD (i + 1) 0) ≤ X

/-- A chain all of whose adjacent lcms are at most `X` contributes exactly
`length-1` good internal edges. -/
theorem card_goodInternalEdgeIndices_eq {X : ℕ} {l : List ℕ}
    (hl : l.IsChain fun a b ↦ Nat.lcm a b ≤ X) :
    (goodInternalEdgeIndices X l).card = l.length - 1 := by
  unfold goodInternalEdgeIndices
  rw [Finset.filter_eq_self.2]
  · simp
  · intro i hi
    have hi' : i + 1 < l.length := by
      have hirange := Finset.mem_range.mp hi
      omega
    rw [List.getD_eq_getElem l 0 (by omega), List.getD_eq_getElem l 0 hi']
    exact List.isChain_iff_getElem.mp hl i hi'

/-- Consequently the exact good-edge count supplied by one finite block is
its length minus one. -/
theorem card_goodInternalEdgeIndices_block (X d : ℕ) :
    (goodInternalEdgeIndices X (block X d)).card = (block X d).length - 1 :=
  card_goodInternalEdgeIndices_eq block_isChain_lcm_le

/-! ## Cutoff-truncated stages for the diagonal construction -/

/-- First multiplier after also imposing the absolute cutoff `C`. -/
def truncatedBlockStart (C X d : ℕ) : ℕ :=
  max (blockStart X d) (C / d + 1)

/-- The `d`-th block with all terms at most `C` removed. -/
def truncatedBlock (C X d : ℕ) : List ℕ :=
  (List.Ico (truncatedBlockStart C X d) (blockStop X d)).map (d * ·)

@[simp] theorem length_truncatedBlock (C X d : ℕ) :
    (truncatedBlock C X d).length =
      blockStop X d - truncatedBlockStart C X d := by
  simp [truncatedBlock]

@[simp] theorem mem_truncatedBlock {C X d a : ℕ} :
    a ∈ truncatedBlock C X d ↔
      ∃ m, truncatedBlockStart C X d ≤ m ∧ m < blockStop X d ∧ a = d * m := by
  simp [truncatedBlock]
  aesop

/-- Truncation preserves strict increase inside a block. -/
theorem truncatedBlock_pairwise_lt {C X d : ℕ} (hd : 0 < d) :
    (truncatedBlock C X d).Pairwise (· < ·) := by
  rw [truncatedBlock, List.pairwise_map]
  exact (List.Ico.pairwise_lt _ _).imp (Nat.mul_lt_mul_left hd).2

/-- Truncation preserves the internal lcm bound. -/
theorem truncatedBlock_isChain_lcm_le {C X d : ℕ} :
    (truncatedBlock C X d).IsChain fun a b ↦ Nat.lcm a b ≤ X := by
  rw [truncatedBlock, List.isChain_map]
  exact (List.Ico.isChain_succ _ _).imp_of_mem_imp fun m n _ hn hnstep ↦ by
    subst n
    apply lcm_consecutive_multiples_le
    exact Nat.le_of_lt (List.Ico.mem.mp hn).2

/-- Every entry surviving the cutoff is strictly larger than the cutoff. -/
theorem cutoff_lt_of_mem_truncatedBlock {C X d a : ℕ} (hd : 0 < d)
    (ha : a ∈ truncatedBlock C X d) : C < a := by
  obtain ⟨m, hmstart, _, rfl⟩ := mem_truncatedBlock.mp ha
  have hquot : C / d < m := by
    have : C / d + 1 ≤ truncatedBlockStart C X d :=
      Nat.le_max_right _ _
    omega
  simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hd).mp hquot

/-- A truncated block remains a sub-block of the original quadratic annulus. -/
theorem mem_block_of_mem_truncatedBlock {C X d a : ℕ}
    (ha : a ∈ truncatedBlock C X d) : a ∈ block X d := by
  obtain ⟨m, hmstart, hmstop, rfl⟩ := mem_truncatedBlock.mp ha
  exact mem_block.mpr
    ⟨m, (Nat.le_max_left _ _).trans hmstart, hmstop, rfl⟩

/-- Concatenation of cutoff-truncated blocks `1,...,J`. -/
def truncatedStage (C X J : ℕ) : List ℕ :=
  (List.Ico 1 (J + 1)).flatMap (truncatedBlock C X)

/-- A truncated stage is strictly increasing. -/
theorem truncatedStage_pairwise_lt (C X J : ℕ) :
    (truncatedStage C X J).Pairwise (· < ·) := by
  rw [truncatedStage, List.pairwise_flatMap]
  constructor
  · intro d hd
    exact truncatedBlock_pairwise_lt (List.Ico.mem.mp hd).1
  · exact (List.Ico.pairwise_lt 1 (J + 1)).imp_of_mem
      (fun hd _ hde ↦ fun a ha b hb ↦
        lt_of_mem_blocks (List.Ico.mem.mp hd).1 hde
          (mem_block_of_mem_truncatedBlock ha)
          (mem_block_of_mem_truncatedBlock hb))

/-- Every term in a truncated stage lies above the old maximum `C`. -/
theorem cutoff_lt_of_mem_truncatedStage {C X J a : ℕ}
    (ha : a ∈ truncatedStage C X J) : C < a := by
  obtain ⟨d, hd, had⟩ := List.mem_flatMap.mp ha
  exact cutoff_lt_of_mem_truncatedBlock (List.Ico.mem.mp hd).1 had

/-- The exact good internal-edge count for a truncated block. -/
theorem card_goodInternalEdgeIndices_truncatedBlock (C X d : ℕ) :
    (goodInternalEdgeIndices X (truncatedBlock C X d)).card =
      (truncatedBlock C X d).length - 1 :=
  card_goodInternalEdgeIndices_eq truncatedBlock_isChain_lcm_le

/-! ## A concrete infinite diagonal scaffold -/

/-- Cutoff before stage `r`.  The next cutoff is an elementary upper bound
for all entries of stage `r`. -/
def stageCutoff : ℕ → ℕ
  | 0 => 0
  | r + 1 => (r + 1) * ((stageCutoff r + 1) * (r + 2)) ^ 2

/-- Basic scale at stage `r`. -/
def stageScale (r : ℕ) : ℕ := (stageCutoff r + 1) * (r + 2)

/-- Height used at stage `r`; the fourth power makes the old cutoff negligible
compared with its square root. -/
def stageHeight (r : ℕ) : ℕ := stageScale r ^ 4

/-- Number of annular blocks used at stage `r`. -/
def stageWidth (r : ℕ) : ℕ := r + 1

/-- The concrete `r`-th finite stage. -/
def sharpStage (r : ℕ) : List ℕ :=
  truncatedStage (stageCutoff r) (stageHeight r) (stageWidth r)

@[simp] theorem stageCutoff_succ (r : ℕ) :
    stageCutoff (r + 1) = stageWidth r * stageScale r ^ 2 := by
  simp [stageCutoff, stageWidth, stageScale]

/-- Exact integer square root of the chosen fourth-power stage height. -/
theorem sqrt_stageHeight (r : ℕ) :
    Nat.sqrt (stageHeight r) = stageScale r ^ 2 := by
  rw [stageHeight]
  rw [show stageScale r ^ 4 = (stageScale r ^ 2) * (stageScale r ^ 2) by ring]
  exact Nat.sqrt_eq _

/-- The cutoffs dominate the stage number. -/
theorem le_stageCutoff (r : ℕ) : r ≤ stageCutoff r := by
  induction r with
  | zero => simp [stageCutoff]
  | succ r _ =>
      rw [stageCutoff_succ]
      simp only [stageWidth]
      have hscale : 1 ≤ stageScale r ^ 2 := by
        have : 1 ≤ stageScale r := by
          simp only [stageScale]
          have hpos : 0 < (stageCutoff r + 1) * (r + 2) :=
            Nat.mul_pos (by omega) (by omega)
          omega
        nlinarith
      nlinarith

/-- The stage cutoffs are strictly increasing. -/
theorem stageCutoff_strictMono : StrictMono stageCutoff := by
  apply strictMono_nat_of_lt_succ
  intro r
  rw [stageCutoff_succ]
  have hscale : stageCutoff r < stageScale r := by
    simp only [stageScale]
    nlinarith
  have hscalePos : 0 < stageScale r := by simp [stageScale]
  have hsq : stageScale r ≤ stageScale r ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ hscalePos
  have hwidth : 0 < stageWidth r := by simp [stageWidth]
  exact hscale.trans_le (hsq.trans (Nat.le_mul_of_pos_left _ hwidth))

/-- Every stage is nonempty: its first block contains `cutoff+1`. -/
theorem stage_seed_mem (r : ℕ) : stageCutoff r + 1 ∈ sharpStage r := by
  rw [sharpStage, truncatedStage]
  apply List.mem_flatMap.mpr
  refine ⟨1, ?_, ?_⟩
  · simp [stageWidth]
  · apply mem_truncatedBlock.mpr
    refine ⟨stageCutoff r + 1, ?_, ?_, by simp⟩
    · simp [truncatedBlockStart, blockStart]
    · rw [blockStop, Nat.div_one, sqrt_stageHeight]
      have hlt : stageCutoff r + 1 < stageScale r := by
        simp only [stageScale]
        nlinarith
      have hpos : 0 < stageScale r := by simp [stageScale]
      exact hlt.trans_le (by
        rw [pow_two]
        exact Nat.le_mul_of_pos_right _ hpos)

/-- Every term of a stage is below the next cutoff. -/
theorem mem_sharpStage_lt_nextCutoff {r a : ℕ} (ha : a ∈ sharpStage r) :
    a < stageCutoff (r + 1) := by
  rw [sharpStage, truncatedStage] at ha
  obtain ⟨d, hd, had⟩ := List.mem_flatMap.mp ha
  obtain ⟨m, _, hmstop, rfl⟩ := mem_truncatedBlock.mp had
  have hdpos : 0 < d := (List.Ico.mem.mp hd).1
  have hdle : d ≤ stageWidth r := by
    have := (List.Ico.mem.mp hd).2
    simp only [stageWidth] at this ⊢
    omega
  have hdiv : stageHeight r / d ≤ stageHeight r := Nat.div_le_self _ _
  have hsqrt : Nat.sqrt (stageHeight r / d) ≤ stageScale r ^ 2 := by
    rw [← sqrt_stageHeight r]
    exact Nat.sqrt_le_sqrt hdiv
  have hm : m < stageScale r ^ 2 := hmstop.trans_le hsqrt
  calc
    d * m < d * stageScale r ^ 2 := (Nat.mul_lt_mul_left hdpos).2 hm
    _ ≤ stageWidth r * stageScale r ^ 2 := Nat.mul_le_mul_right _ hdle
    _ = stageCutoff (r + 1) := (stageCutoff_succ r).symm

/-- Every term of an earlier stage precedes every term of a later stage. -/
theorem lt_of_mem_sharpStages {r s a b : ℕ} (hrs : r < s)
    (ha : a ∈ sharpStage r) (hb : b ∈ sharpStage s) : a < b := by
  have haCut : a < stageCutoff (r + 1) := mem_sharpStage_lt_nextCutoff ha
  have hCut : stageCutoff (r + 1) ≤ stageCutoff s :=
    stageCutoff_strictMono.monotone (Nat.succ_le_iff.mpr hrs)
  have hbCut : stageCutoff s < b := by
    simpa [sharpStage] using (cutoff_lt_of_mem_truncatedStage hb)
  exact haCut.trans_le hCut |>.trans hbCut

/-- The set obtained by taking the union of all concrete stages. -/
def sharpSet : Set ℕ := {a | ∃ r, a ∈ sharpStage r}

/-- The stage union is unbounded, hence infinite. -/
theorem sharpSet_infinite : sharpSet.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  refine ⟨stageCutoff (N + 1) + 1, ?_, ?_⟩
  · exact ⟨N + 1, stage_seed_mem (N + 1)⟩
  · have := le_stageCutoff (N + 1)
    omega

/-- Increasing enumeration of the concrete stage union. -/
noncomputable def sharpSequence (i : ℕ) : ℕ :=
  Nat.nth (· ∈ sharpSet) i

/-- The concrete diagonal scaffold is an exact strictly increasing sequence. -/
theorem sharpSequence_strictMono : StrictMono sharpSequence :=
  Nat.nth_strictMono sharpSet_infinite

/-- All entries of the concrete diagonal scaffold are positive. -/
theorem sharpSequence_pos (i : ℕ) : 0 < sharpSequence i := by
  have hi : sharpSequence i ∈ sharpSet := Nat.nth_mem_of_infinite sharpSet_infinite i
  obtain ⟨r, hir⟩ := hi
  exact (Nat.zero_le (stageCutoff r)).trans_lt (cutoff_lt_of_mem_truncatedStage hir)

/-! ## Internal block edges are genuine consecutive edges of the union -/

/-- Two consecutive multipliers surviving in a stage block give two elements
of that stage. -/
theorem internal_pair_mem_sharpStage {r d m : ℕ}
    (hd : d ∈ List.Ico 1 (stageWidth r + 1))
    (hm0 : truncatedBlockStart (stageCutoff r) (stageHeight r) d ≤ m)
    (hm1 : m + 1 < blockStop (stageHeight r) d) :
    d * m ∈ sharpStage r ∧ d * (m + 1) ∈ sharpStage r := by
  rw [sharpStage, truncatedStage]
  constructor <;> apply List.mem_flatMap.mpr <;> refine ⟨d, hd, ?_⟩
  · exact mem_truncatedBlock.mpr ⟨m, hm0, by omega, rfl⟩
  · exact mem_truncatedBlock.mpr ⟨m + 1, hm0.trans (Nat.le_succ _), hm1, rfl⟩

/-- No element of the complete stage union lies strictly between two
consecutive surviving multiples in one block. -/
theorem no_sharpSet_between_internal {r d m z : ℕ}
    (hd : d ∈ List.Ico 1 (stageWidth r + 1))
    (hm0 : truncatedBlockStart (stageCutoff r) (stageHeight r) d ≤ m)
    (hm1 : m + 1 < blockStop (stageHeight r) d)
    (hz : z ∈ sharpSet) :
    ¬(d * m < z ∧ z < d * (m + 1)) := by
  intro hazb
  obtain ⟨t, hzt⟩ := hz
  have habStage := internal_pair_mem_sharpStage hd hm0 hm1
  rcases lt_trichotomy t r with htr | htreq | hrt
  · have hza : z < d * m := lt_of_mem_sharpStages htr hzt habStage.1
    omega
  · subst t
    rw [sharpStage, truncatedStage] at hzt
    obtain ⟨e, he, hze⟩ := List.mem_flatMap.mp hzt
    rcases lt_trichotomy e d with hed | heq | hde
    · have hza : z < d * m :=
        lt_of_mem_blocks (List.Ico.mem.mp he).1 hed
          (mem_block_of_mem_truncatedBlock hze)
          (mem_block_of_mem_truncatedBlock
            (mem_truncatedBlock.mpr ⟨m, hm0, by omega, rfl⟩))
      omega
    · subst e
      obtain ⟨n, _, _, hzn⟩ := mem_truncatedBlock.mp hze
      rw [hzn] at hazb
      have hdpos : 0 < d := (List.Ico.mem.mp hd).1
      have hmn : m < n := (Nat.mul_lt_mul_left hdpos).mp hazb.1
      have hnm : n < m + 1 := (Nat.mul_lt_mul_left hdpos).mp hazb.2
      omega
    · have hbz : d * (m + 1) < z :=
        lt_of_mem_blocks (List.Ico.mem.mp hd).1 hde
          (mem_block_of_mem_truncatedBlock
            (mem_truncatedBlock.mpr ⟨m + 1, hm0.trans (Nat.le_succ _), hm1, rfl⟩))
          (mem_block_of_mem_truncatedBlock hze)
      omega
  · have hbz : d * (m + 1) < z :=
      lt_of_mem_sharpStages hrt habStage.2 hzt
    omega

/-- Every internal block edge appears at two consecutive indices of the
increasing enumeration `sharpSequence`. -/
theorem exists_sharpSequence_consecutive_internal {r d m : ℕ}
    (hd : d ∈ List.Ico 1 (stageWidth r + 1))
    (hm0 : truncatedBlockStart (stageCutoff r) (stageHeight r) d ≤ m)
    (hm1 : m + 1 < blockStop (stageHeight r) d) :
    ∃ i, sharpSequence i = d * m ∧ sharpSequence (i + 1) = d * (m + 1) := by
  have habStage := internal_pair_mem_sharpStage hd hm0 hm1
  have haSet : d * m ∈ sharpSet := ⟨r, habStage.1⟩
  have hbSet : d * (m + 1) ∈ sharpSet := ⟨r, habStage.2⟩
  obtain ⟨i, hi⟩ : ∃ i, sharpSequence i = d * m := by
    have hinf : {x : ℕ | x ∈ sharpSet}.Infinite := by
      simpa only [Set.ofPred_mem_eq] using sharpSet_infinite
    have harange : d * m ∈ Set.range (Nat.nth (· ∈ sharpSet)) := by
      rw [Nat.range_nth_of_infinite hinf]
      exact haSet
    obtain ⟨i, hi⟩ := harange
    exact ⟨i, by simpa [sharpSequence] using hi⟩
  obtain ⟨j, hj⟩ : ∃ j, sharpSequence j = d * (m + 1) := by
    have hinf : {x : ℕ | x ∈ sharpSet}.Infinite := by
      simpa only [Set.ofPred_mem_eq] using sharpSet_infinite
    have hbrange : d * (m + 1) ∈ Set.range (Nat.nth (· ∈ sharpSet)) := by
      rw [Nat.range_nth_of_infinite hinf]
      exact hbSet
    obtain ⟨j, hj⟩ := hbrange
    exact ⟨j, by simpa [sharpSequence] using hj⟩
  have hdpos : 0 < d := (List.Ico.mem.mp hd).1
  have hab : d * m < d * (m + 1) :=
    (Nat.mul_lt_mul_left hdpos).2 (Nat.lt_succ_self m)
  have hij : i < j := by
    rw [← sharpSequence_strictMono.lt_iff_lt, hi, hj]
    exact hab
  have hnextMem : sharpSequence (i + 1) ∈ sharpSet :=
    Nat.nth_mem_of_infinite sharpSet_infinite (i + 1)
  have haNext : d * m < sharpSequence (i + 1) := by
    rw [← hi]
    exact sharpSequence_strictMono (Nat.lt_succ_self i)
  have hbNext : d * (m + 1) ≤ sharpSequence (i + 1) := by
    by_contra h
    have hnextb : sharpSequence (i + 1) < d * (m + 1) := Nat.lt_of_not_ge h
    exact no_sharpSet_between_internal hd hm0 hm1 hnextMem ⟨haNext, hnextb⟩
  have hNextb : sharpSequence (i + 1) ≤ d * (m + 1) := by
    rw [← hj]
    exact sharpSequence_strictMono.monotone (Nat.succ_le_iff.mpr hij)
  exact ⟨i, hi, le_antisymm hNextb hbNext⟩

/-! ## A finite injective family of good indices at every stage height -/

/-- All internal multiplier pairs in stage `r`, represented by their block
parameter and their first multiplier. -/
def stageEdgePairs (r : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Ico 1 (stageWidth r + 1)).product
      (Finset.range (stageScale r ^ 2))).filter fun p ↦
    truncatedBlockStart (stageCutoff r) (stageHeight r) p.1 ≤ p.2 ∧
      p.2 + 1 < blockStop (stageHeight r) p.1

/-- The multiplier cutoff of every stage block is below the common square
scale. -/
theorem blockStop_stage_le_scale_sq (r d : ℕ) :
    blockStop (stageHeight r) d ≤ stageScale r ^ 2 := by
  rw [blockStop, ← sqrt_stageHeight r]
  exact Nat.sqrt_le_sqrt (Nat.div_le_self _ _)

@[simp] theorem mem_stageEdgePairs {r d m : ℕ} :
    (d, m) ∈ stageEdgePairs r ↔
      d ∈ Finset.Ico 1 (stageWidth r + 1) ∧
      m < stageScale r ^ 2 ∧
      truncatedBlockStart (stageCutoff r) (stageHeight r) d ≤ m ∧
      m + 1 < blockStop (stageHeight r) d := by
  simp [stageEdgePairs, and_assoc, and_left_comm, and_comm]

/-- Each encoded internal multiplier pair produces consecutive terms of the
infinite sequence. -/
theorem exists_consecutive_of_mem_stageEdgePairs {r d m : ℕ}
    (h : (d, m) ∈ stageEdgePairs r) :
    ∃ i, sharpSequence i = d * m ∧ sharpSequence (i + 1) = d * (m + 1) := by
  rw [mem_stageEdgePairs] at h
  exact exists_sharpSequence_consecutive_internal
    (by simpa using h.1) h.2.2.1 h.2.2.2

/-- Chosen index of an internal edge. -/
noncomputable def stageEdgeIndex (r : ℕ) (p : {p // p ∈ stageEdgePairs r}) : ℕ :=
  (exists_consecutive_of_mem_stageEdgePairs p.2).choose

theorem stageEdgeIndex_spec (r : ℕ) (p : {p // p ∈ stageEdgePairs r}) :
    sharpSequence (stageEdgeIndex r p) = p.1.1 * p.1.2 ∧
      sharpSequence (stageEdgeIndex r p + 1) = p.1.1 * (p.1.2 + 1) :=
  (exists_consecutive_of_mem_stageEdgePairs p.2).choose_spec

/-- Different internal multiplier pairs have different first terms. -/
theorem stageEdgePair_start_injective (r : ℕ) :
    Function.Injective (fun p : {p // p ∈ stageEdgePairs r} ↦ p.1.1 * p.1.2) := by
  intro p q hpq
  rcases p with ⟨⟨d, m⟩, hp⟩
  rcases q with ⟨⟨e, n⟩, hq⟩
  simp only at hpq ⊢
  rw [mem_stageEdgePairs] at hp hq
  have hdpos : 0 < d := (Finset.mem_Ico.mp hp.1).1
  have hepos : 0 < e := (Finset.mem_Ico.mp hq.1).1
  rcases lt_trichotomy d e with hde | hde | hed
  · have hlt : d * m < e * n :=
      lt_of_mem_blocks hdpos hde
        (mem_block_of_mem_truncatedBlock
          (mem_truncatedBlock.mpr ⟨m, hp.2.2.1, by omega, rfl⟩))
        (mem_block_of_mem_truncatedBlock
          (mem_truncatedBlock.mpr ⟨n, hq.2.2.1, by omega, rfl⟩))
    omega
  · subst e
    have hm : m = n := Nat.eq_of_mul_eq_mul_left hdpos hpq
    subst n
    rfl
  · have hlt : e * n < d * m :=
      lt_of_mem_blocks hepos hed
        (mem_block_of_mem_truncatedBlock
          (mem_truncatedBlock.mpr ⟨n, hq.2.2.1, by omega, rfl⟩))
        (mem_block_of_mem_truncatedBlock
          (mem_truncatedBlock.mpr ⟨m, hp.2.2.1, by omega, rfl⟩))
    omega

/-- Chosen internal edges have distinct indices. -/
theorem stageEdgeIndex_injective (r : ℕ) : Function.Injective (stageEdgeIndex r) := by
  intro p q hpq
  apply stageEdgePair_start_injective r
  exact (stageEdgeIndex_spec r p).1.symm.trans <|
    (congrArg sharpSequence hpq).trans (stageEdgeIndex_spec r q).1

/-- The exact finite version of the original counting function for the
concrete sharpness sequence. -/
noncomputable def sharpGoodIndices (X : ℕ) : Finset ℕ :=
  (Finset.range X).filter fun i ↦
    Nat.lcm (sharpSequence i) (sharpSequence (i + 1)) ≤ X

/-- The `i`-th entry of any positive strictly increasing natural sequence is
at least `i+1`. -/
theorem index_add_one_le_sharpSequence (i : ℕ) : i + 1 ≤ sharpSequence i := by
  induction i with
  | zero => exact Nat.succ_le_iff.mpr (sharpSequence_pos 0)
  | succ i ih =>
      have hs := sharpSequence_strictMono (Nat.lt_succ_self i)
      have h := ih.trans_lt hs
      simpa [Nat.succ_eq_add_one] using Nat.succ_le_of_lt h

/-- A good edge index is automatically below its height cutoff. -/
theorem index_lt_of_sharp_lcm_le {i X : ℕ}
    (hi : Nat.lcm (sharpSequence i) (sharpSequence (i + 1)) ≤ X) : i < X := by
  have hright : sharpSequence (i + 1) ≤
      Nat.lcm (sharpSequence i) (sharpSequence (i + 1)) := by
    apply Nat.le_of_dvd
    · exact Nat.lcm_pos (sharpSequence_pos i) (sharpSequence_pos (i + 1))
    · exact Nat.dvd_lcm_right _ _
  have hindex : i + 2 ≤ sharpSequence (i + 1) := by
    simpa [Nat.add_assoc] using index_add_one_le_sharpSequence (i + 1)
  omega

@[simp] theorem mem_sharpGoodIndices {i X : ℕ} :
    i ∈ sharpGoodIndices X ↔
      Nat.lcm (sharpSequence i) (sharpSequence (i + 1)) ≤ X := by
  rw [sharpGoodIndices, Finset.mem_filter]
  constructor
  · exact fun h ↦ h.2
  · exact fun h ↦ ⟨Finset.mem_range.mpr (index_lt_of_sharp_lcm_le h), h⟩

/-- Every encoded internal edge at stage `r` is counted at height
`stageHeight r`. -/
theorem stageEdgeIndex_mem_good (r : ℕ) (p : {p // p ∈ stageEdgePairs r}) :
    stageEdgeIndex r p ∈ sharpGoodIndices (stageHeight r) := by
  rw [mem_sharpGoodIndices, (stageEdgeIndex_spec r p).1, (stageEdgeIndex_spec r p).2]
  exact lcm_consecutive_multiples_le (by
    rw [blockStop]
    have hp := p.2
    rw [mem_stageEdgePairs] at hp
    exact Nat.le_of_lt hp.2.2.2)

/-- The actual counting function at a stage height dominates the number of
all internal edges in that stage. -/
theorem card_stageEdgePairs_le_countingFunction (r : ℕ) :
    (stageEdgePairs r).card ≤ (sharpGoodIndices (stageHeight r)).card := by
  rw [← Finset.card_attach]
  exact Finset.card_le_card_of_injOn (f := stageEdgeIndex r)
    (fun p _ ↦ stageEdgeIndex_mem_good r p)
    (fun _ _ _ _ h ↦ stageEdgeIndex_injective r h)

/-- Sigma-type presentation of the same internal edges, convenient for
computing their cardinality as a sum of block contributions. -/
def stageEdgeData (r : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.Ico 1 (stageWidth r + 1)).sigma fun d ↦
    Finset.Ico (truncatedBlockStart (stageCutoff r) (stageHeight r) d)
      (blockStop (stageHeight r) d - 1)

/-- Mapping sigma data to ordinary pairs identifies `stageEdgeData` with
`stageEdgePairs`. -/
theorem image_stageEdgeData (r : ℕ) :
    (stageEdgeData r).image (fun p ↦ (p.1, p.2)) = stageEdgePairs r := by
  ext p
  rcases p with ⟨d, m⟩
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨p, hp, hpval⟩
    rcases p with ⟨e, n⟩
    simp only [Prod.mk.injEq] at hpval
    rcases hpval with ⟨rfl, rfl⟩
    simp only [stageEdgeData, Finset.mem_sigma, Finset.mem_Ico] at hp
    rw [mem_stageEdgePairs]
    refine ⟨Finset.mem_Ico.mpr hp.1, ?_, hp.2.1, ?_⟩
    · exact (hp.2.2.trans_le (Nat.sub_le _ _)).trans_le
        (blockStop_stage_le_scale_sq r e)
    · omega
  · intro hp
    rw [mem_stageEdgePairs] at hp
    refine ⟨⟨d, m⟩, ?_, rfl⟩
    simp only [stageEdgeData, Finset.mem_sigma, Finset.mem_Ico]
    refine ⟨Finset.mem_Ico.mp hp.1, hp.2.2.1, ?_⟩
    omega

/-- Exact sum formula for the number of encoded internal edges. -/
theorem card_stageEdgePairs (r : ℕ) :
    (stageEdgePairs r).card =
      ∑ d ∈ Finset.Ico 1 (stageWidth r + 1),
        ((truncatedBlock (stageCutoff r) (stageHeight r) d).length - 1) := by
  rw [← image_stageEdgeData r]
  rw [Finset.card_image_of_injective]
  · rw [stageEdgeData, Finset.card_sigma]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Nat.card_Ico, length_truncatedBlock]
    omega
  · intro p q hpq
    rcases p with ⟨d, m⟩
    rcases q with ⟨e, n⟩
    simp only [Prod.mk.injEq] at hpq
    rcases hpq with ⟨rfl, rfl⟩
    rfl

/-! ## Quantitative lower estimate for a stage -/

/-- Taking a natural quotient and then a natural square root loses less than
two compared with taking the corresponding real square root. -/
theorem real_sqrt_div_lt_nat_sqrt_div_add_two {X d : ℕ} (hd : 0 < d) :
    Real.sqrt ((X : ℝ) / d) < (Nat.sqrt (X / d) : ℝ) + 2 := by
  have hfloor : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / d := by
    exact Nat.cast_div_le
  have hceil : (X : ℝ) / d < ((X / d : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ (by exact_mod_cast hd)]
    norm_cast
    exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (X / d))
  have hsqrt : Real.sqrt ((X : ℝ) / d) <
      Real.sqrt ((X / d : ℕ) : ℝ) + 1 := by
    rw [Real.sqrt_lt (by positivity) (by positivity)]
    have hs := Real.sq_sqrt (show 0 ≤ ((X / d : ℕ) : ℝ) by positivity)
    nlinarith [Real.sqrt_nonneg ((X / d : ℕ) : ℝ)]
  have hnat := Real.real_sqrt_lt_nat_sqrt_succ (a := X / d)
  linarith

/-- Lower real estimate for the common upper multiplier cutoff at a stage. -/
theorem blockStop_stage_lower {r d : ℕ} (hd : 0 < d) :
    (stageScale r ^ 2 : ℝ) / Real.sqrt d - 2 <
      (blockStop (stageHeight r) d : ℝ) := by
  have h := real_sqrt_div_lt_nat_sqrt_div_add_two
    (X := stageHeight r) hd
  have hsqrt : Real.sqrt ((stageHeight r : ℝ) / d) =
      (stageScale r ^ 2 : ℝ) / Real.sqrt d := by
    rw [Real.sqrt_div (by positivity)]
    congr 1
    rw [stageHeight]
    push_cast
    rw [show (stageScale r : ℝ) ^ 4 = ((stageScale r : ℝ) ^ 2) ^ 2 by ring]
    rw [Real.sqrt_sq (by positivity)]
  change Real.sqrt ((stageHeight r : ℝ) / d) <
      (blockStop (stageHeight r) d : ℝ) + 2 at h
  rw [hsqrt] at h
  linarith

/-- The untruncated lower endpoint has the expected real upper estimate. -/
theorem blockStart_stage_upper {r d : ℕ} (hd : 0 < d) :
    (blockStart (stageHeight r) d : ℝ) ≤
      (stageScale r ^ 2 : ℝ) * Real.sqrt (d - 1) / d + 1 := by
  have hsqrtNat : (Nat.sqrt ((d - 1) * stageHeight r) : ℝ) ≤
      Real.sqrt (((d - 1) * stageHeight r : ℕ) : ℝ) :=
    Real.nat_sqrt_le_real_sqrt
  have hdiv : ((Nat.sqrt ((d - 1) * stageHeight r) / d : ℕ) : ℝ) ≤
      (Nat.sqrt ((d - 1) * stageHeight r) : ℝ) / d := Nat.cast_div_le
  have hsqrt : Real.sqrt (((d - 1) * stageHeight r : ℕ) : ℝ) =
      (stageScale r ^ 2 : ℝ) * Real.sqrt (d - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (Nat.succ_le_iff.mpr hd)]
    simp only [Nat.cast_one]
    have hdreal : (1 : ℝ) ≤ d := by exact_mod_cast (Nat.succ_le_iff.mpr hd)
    rw [Real.sqrt_mul (sub_nonneg.mpr hdreal)]
    rw [stageHeight]
    push_cast
    rw [show (stageScale r : ℝ) ^ 4 = ((stageScale r : ℝ) ^ 2) ^ 2 by ring]
    rw [Real.sqrt_sq (by positivity)]
    ring
  rw [blockStart, Nat.cast_add, Nat.cast_one]
  calc
    ((Nat.sqrt ((d - 1) * stageHeight r) / d : ℕ) : ℝ) + 1 ≤
        (Nat.sqrt ((d - 1) * stageHeight r) : ℝ) / d + 1 := by gcongr
    _ ≤ Real.sqrt (((d - 1) * stageHeight r : ℕ) : ℝ) / d + 1 := by gcongr
    _ = (stageScale r ^ 2 : ℝ) * Real.sqrt (d - 1) / d + 1 := by rw [hsqrt]

/-- Truncation raises a block start by at most `cutoff+1`. -/
theorem truncatedBlockStart_stage_upper {r d : ℕ} (hd : 0 < d) :
    (truncatedBlockStart (stageCutoff r) (stageHeight r) d : ℝ) ≤
      (stageScale r ^ 2 : ℝ) * Real.sqrt (d - 1) / d +
        (stageCutoff r : ℝ) + 2 := by
  rw [truncatedBlockStart, Nat.cast_max]
  apply max_le
  · have hc : (0 : ℝ) ≤ stageCutoff r := by positivity
    exact (blockStart_stage_upper hd).trans (by
      have hs : 0 ≤ (stageScale r ^ 2 : ℝ) * Real.sqrt (d - 1) / d := by positivity
      linarith)
  · have hdiv : ((stageCutoff r / d : ℕ) : ℝ) ≤
        (stageCutoff r : ℝ) / d := Nat.cast_div_le
    have hdreal : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have : (stageCutoff r : ℝ) / d ≤ stageCutoff r := by
      exact div_le_self (by positivity) hdreal
    rw [Nat.cast_add, Nat.cast_one]
    have hs : 0 ≤ (stageScale r ^ 2 : ℝ) * Real.sqrt (d - 1) / d := by positivity
    linarith

/-- Casting natural truncated subtraction to the reals is at least real
subtraction. -/
theorem sub_le_natCast_tsub (a b : ℕ) :
    (a : ℝ) - b ≤ (a - b : ℕ) := by
  by_cases hba : b ≤ a
  · rw [Nat.cast_sub hba]
  · have hab : a ≤ b := Nat.le_of_not_ge hba
    rw [Nat.sub_eq_zero_of_le hab, Nat.cast_zero]
    exact sub_nonpos.mpr (by exact_mod_cast hab)

/-- Limiting normalized contribution of the block with gap `d`. -/
noncomputable def blockCoefficient (d : ℕ) : ℝ :=
  1 / Real.sqrt d - Real.sqrt (d - 1) / d

/-- Quantitative lower bound for the number of internal edges in one
truncated stage block. -/
theorem stageBlockEdges_lower {r d : ℕ} (hd : 0 < d) :
    (stageScale r ^ 2 : ℝ) * blockCoefficient d - stageCutoff r - 5 ≤
      ((truncatedBlock (stageCutoff r) (stageHeight r) d).length - 1 : ℕ) := by
  have hstop := (blockStop_stage_lower (r := r) hd).le
  have hstart := truncatedBlockStart_stage_upper (r := r) hd
  have hlenCast := sub_le_natCast_tsub
    (blockStop (stageHeight r) d)
    (truncatedBlockStart (stageCutoff r) (stageHeight r) d)
  have hedgeCast := sub_le_natCast_tsub
    (truncatedBlock (stageCutoff r) (stageHeight r) d).length 1
  rw [← length_truncatedBlock] at hlenCast
  rw [blockCoefficient]
  have hsqrtPos : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hrewrite : (stageScale r ^ 2 : ℝ) / Real.sqrt d =
      (stageScale r ^ 2 : ℝ) * (1 / Real.sqrt d) := by field_simp
  rw [hrewrite] at hstop
  ring_nf at hstop hstart hlenCast hedgeCast ⊢
  linarith

/-- Partial sum of block coefficients used at stage `r`. -/
noncomputable def stageCoefficientSum (r : ℕ) : ℝ :=
  ∑ d ∈ Finset.Ico 1 (stageWidth r + 1), blockCoefficient d

/-- The annular coefficient is the difference-of-square-roots summand used
in the analytic evaluation of the sharp constant. -/
theorem blockCoefficient_succ (n : ℕ) :
    blockCoefficient (n + 1) =
      (Real.sqrt (n + 1 : ℝ) - Real.sqrt n) / (n + 1 : ℝ) := by
  unfold blockCoefficient
  norm_num only [Nat.cast_add, Nat.cast_one]
  ring_nf
  have hspos : 0 < Real.sqrt (1 + (n : ℝ)) := by positivity
  have hsquare : Real.sqrt (1 + (n : ℝ)) ^ 2 = 1 + (n : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hrecip : 1 / Real.sqrt (1 + (n : ℝ)) =
      Real.sqrt (1 + (n : ℝ)) / (1 + (n : ℝ)) := by
    field_simp
    nlinarith
  have hrecip' : (Real.sqrt (1 + (n : ℝ)))⁻¹ =
      Real.sqrt (1 + (n : ℝ)) * (1 + (n : ℝ))⁻¹ := by
    simpa only [div_eq_mul_inv, one_mul] using hrecip
  rw [hrecip']

/-- Reindexing identifies the sum of the first `N` annular coefficients with
the partial sum whose convergence is proved in `Erdos440.Constant`. -/
theorem sum_blockCoefficient_Ico (N : ℕ) :
    (∑ d ∈ Finset.Ico 1 (N + 1), blockCoefficient d) =
      Erdos440Constant.incrementPartialSum N := by
  induction N with
  | zero => simp [Erdos440Constant.incrementPartialSum]
  | succ N ih =>
      rw [Finset.sum_Ico_succ_top (by omega), ih]
      calc
        Erdos440Constant.incrementPartialSum N + blockCoefficient (N + 1) =
            Erdos440Constant.incrementPartialSum N +
              (Real.sqrt (N + 1 : ℝ) - Real.sqrt N) / (N + 1 : ℝ) := by
                rw [blockCoefficient_succ]
        _ = Erdos440Constant.incrementPartialSum (N + 1) := by
          simp only [Erdos440Constant.incrementPartialSum, Finset.sum_range_succ]

/-- The stage coefficient is exactly the first `stageWidth r` terms of the
sharp coefficient series. -/
theorem stageCoefficientSum_eq_incrementPartialSum (r : ℕ) :
    stageCoefficientSum r =
      Erdos440Constant.incrementPartialSum (stageWidth r) := by
  exact sum_blockCoefficient_Ico (stageWidth r)

/-- The analytic constant module and the universal upper-bound module use the
same sharp constant (with shifted and unshifted indexing, respectively). -/
theorem analyticSharpConstant_eq_universalSharpConstant :
    Erdos440Constant.sharpConstant =
      Erdos440SharpUpper.IncreasingSequence.sharpConstant := by
  rw [Erdos440Constant.sharpConstant_eq_unshifted_tsum]
  unfold Erdos440SharpUpper.IncreasingSequence.sharpConstant
  apply tsum_congr
  intro d
  rfl

/-- Quantitative lower bound for all encoded good edges at a stage. -/
theorem stageEdgePairs_lower (r : ℕ) :
    (stageScale r ^ 2 : ℝ) * stageCoefficientSum r -
        stageWidth r * ((stageCutoff r : ℝ) + 5) ≤
      (stageEdgePairs r).card := by
  let D := Finset.Ico 1 (stageWidth r + 1)
  have hsum :
      ∑ d ∈ D,
          ((stageScale r ^ 2 : ℝ) * blockCoefficient d - stageCutoff r - 5) ≤
        ∑ d ∈ D,
          (((truncatedBlock (stageCutoff r) (stageHeight r) d).length - 1 : ℕ) : ℝ) := by
    apply Finset.sum_le_sum
    intro d hdD
    exact stageBlockEdges_lower (Finset.mem_Ico.mp hdD).1
  calc
    (stageScale r ^ 2 : ℝ) * stageCoefficientSum r -
          stageWidth r * ((stageCutoff r : ℝ) + 5) =
        ∑ d ∈ D,
          ((stageScale r ^ 2 : ℝ) * blockCoefficient d - stageCutoff r - 5) := by
            rw [stageCoefficientSum]
            change _ = ∑ d ∈ Finset.Ico 1 (stageWidth r + 1), _
            rw [Finset.mul_sum]
            simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
              Nat.card_Ico]
            push_cast
            ring
    _ ≤ ∑ d ∈ D,
          (((truncatedBlock (stageCutoff r) (stageHeight r) d).length - 1 : ℕ) : ℝ) := hsum
    _ = (stageEdgePairs r).card := by
      rw [card_stageEdgePairs]
      push_cast
      rfl

/-- Relative rounding and truncation error in the stage lower bound. -/
noncomputable def stageError (r : ℕ) : ℝ :=
  stageWidth r * ((stageCutoff r : ℝ) + 5) / (stageScale r ^ 2 : ℝ)

theorem stageError_nonneg (r : ℕ) : 0 ≤ stageError r := by
  unfold stageError
  positivity

/-- The deliberately enlarged scale makes the whole-stage error at most
`5/(r+2)`. -/
theorem stageError_le (r : ℕ) : stageError r ≤ 5 / (r + 2 : ℝ) := by
  have hq : 0 < (stageScale r ^ 2 : ℝ) := by
    have : 0 < stageScale r := by simp [stageScale]
    positivity
  have hr : 0 < (r + 2 : ℝ) := by positivity
  rw [stageError, div_le_div_iff₀ hq hr]
  have hw : (stageWidth r : ℝ) ≤ r + 2 := by
    rw [stageWidth]
    push_cast
    linarith
  have hc : (stageCutoff r : ℝ) + 5 ≤ 5 * (stageCutoff r + 1) := by
    have hc0 : (0 : ℝ) ≤ stageCutoff r := by positivity
    linarith
  have hone : (1 : ℝ) ≤ stageCutoff r + 1 := by
    have hc0 : (0 : ℝ) ≤ stageCutoff r := by positivity
    linarith
  rw [stageScale]
  push_cast
  calc
    (stageWidth r : ℝ) * ((stageCutoff r : ℝ) + 5) * ((r : ℝ) + 2) ≤
        ((r : ℝ) + 2) * ((5 : ℝ) * ((stageCutoff r : ℝ) + 1)) *
          ((r : ℝ) + 2) := by
          gcongr
    _ ≤ (5 : ℝ) * ((((stageCutoff r : ℝ) + 1) * ((r : ℝ) + 2)) ^ 2) := by
      have hrr : 0 ≤ ((r : ℝ) + 2) ^ 2 := sq_nonneg _
      nlinarith

/-! ## Passage from the quantitative stage bound to sharpness -/

/-- The coefficient sums along the concrete stages converge to the analytic
sharp constant. -/
theorem stageCoefficientSum_tendsto :
    Tendsto stageCoefficientSum atTop
      (nhds Erdos440Constant.sharpConstant) := by
  have h := Erdos440Constant.incrementPartialSum_tendsto.comp
    (tendsto_add_atTop_nat 1)
  refine h.congr' (Eventually.of_forall fun r ↦ ?_)
  exact (stageCoefficientSum_eq_incrementPartialSum r).symm

/-- The relative error in the concrete stages tends to zero. -/
theorem stageError_tendsto : Tendsto stageError atTop (nhds 0) := by
  apply squeeze_zero' (g := fun r : ℕ ↦ 5 / (r + 2 : ℝ))
  · exact Eventually.of_forall stageError_nonneg
  · exact Eventually.of_forall stageError_le
  · have h := (tendsto_const_div_atTop_nhds_zero_nat (5 : ℝ)).comp
        (tendsto_add_atTop_nat 2)
    refine h.congr' (Eventually.of_forall fun r ↦ ?_)
    norm_num only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]

/-- The normalized quantitative lower bounds converge to the sharp constant. -/
theorem stageLowerBound_tendsto :
    Tendsto (fun r ↦ stageCoefficientSum r - stageError r) atTop
      (nhds Erdos440Constant.sharpConstant) := by
  simpa only [sub_zero] using stageCoefficientSum_tendsto.sub stageError_tendsto

/-- Real square root of the chosen perfect fourth-power height. -/
theorem real_sqrt_stageHeight (r : ℕ) :
    Real.sqrt (stageHeight r : ℝ) = (stageScale r ^ 2 : ℕ) := by
  rw [stageHeight]
  push_cast
  rw [show (stageScale r : ℝ) ^ 4 = ((stageScale r : ℝ) ^ 2) ^ 2 by ring]
  exact Real.sqrt_sq (sq_nonneg _)

/-- Every stage height dominates its stage index. -/
theorem le_stageHeight (r : ℕ) : r ≤ stageHeight r := by
  have hscale : r + 2 ≤ stageScale r := by
    rw [stageScale]
    nlinarith [Nat.zero_le (stageCutoff r)]
  have hscalePos : 0 < stageScale r := by omega
  have hsqPos : 0 < stageScale r ^ 2 := pow_pos hscalePos 2
  have hs_le_sq : stageScale r ≤ stageScale r ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ hscalePos
  have hsq_le_fourth : stageScale r ^ 2 ≤ stageScale r ^ 4 := by
    calc
      stageScale r ^ 2 ≤ (stageScale r ^ 2) * (stageScale r ^ 2) :=
        Nat.le_mul_of_pos_right _ hsqPos
      _ = stageScale r ^ 4 := by ring
  exact (by omega : r ≤ stageScale r) |>.trans (hs_le_sq.trans hsq_le_fourth)

/-- The selected heights form a cofinal sequence. -/
theorem stageHeight_tendsto : Tendsto stageHeight atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro N
  exact ⟨N, fun r hr ↦ hr.trans (le_stageHeight r)⟩

/-- The concrete increasing sequence, packaged in the format used by the
universal upper-bound development. -/
noncomputable def sharpIncreasingSequence :
    Erdos440SharpUpper.IncreasingSequence where
  val := sharpSequence
  positive := sharpSequence_pos
  strictMono := sharpSequence_strictMono

@[simp] theorem sharpIncreasingSequence_val (i : ℕ) :
    sharpIncreasingSequence.val i = sharpSequence i := rfl

/-- Our directly defined finite good-index set agrees definitionally with
the counting-function API used in the upper-bound file. -/
theorem sharpGoodIndices_eq_goodIndices (X : ℕ) :
    sharpGoodIndices X = sharpIncreasingSequence.goodIndices X := rfl

/-- Normalized counting function of the concrete sharp sequence. -/
noncomputable def sharpNormalizedCount (X : ℕ) : ℝ :=
  (sharpIncreasingSequence.countingFunction X : ℝ) / Real.sqrt X

theorem sharpNormalizedCount_nonneg (X : ℕ) : 0 ≤ sharpNormalizedCount X := by
  unfold sharpNormalizedCount
  positivity

/-- At every selected height, the normalized counting function dominates
the convergent stage lower bound. -/
theorem stageLowerBound_le_normalizedCount (r : ℕ) :
    stageCoefficientSum r - stageError r ≤
      sharpNormalizedCount (stageHeight r) := by
  have hscale : 0 < (stageScale r ^ 2 : ℝ) := by
    have : 0 < stageScale r := by simp [stageScale]
    positivity
  have hpairs := stageEdgePairs_lower r
  have hcardNat := card_stageEdgePairs_le_countingFunction r
  have hcard : ((stageEdgePairs r).card : ℝ) ≤
      ((sharpGoodIndices (stageHeight r)).card : ℝ) := by
    exact_mod_cast hcardNat
  have hraw :
      (stageScale r ^ 2 : ℝ) * stageCoefficientSum r -
          stageWidth r * ((stageCutoff r : ℝ) + 5) ≤
        ((sharpGoodIndices (stageHeight r)).card : ℝ) :=
    hpairs.trans hcard
  unfold sharpNormalizedCount Erdos440SharpUpper.IncreasingSequence.countingFunction
  rw [← sharpGoodIndices_eq_goodIndices, real_sqrt_stageHeight]
  norm_num only [Nat.cast_pow]
  rw [le_div_iff₀ hscale]
  calc
    (stageCoefficientSum r - stageError r) * (stageScale r ^ 2 : ℝ) =
        (stageScale r ^ 2 : ℝ) * stageCoefficientSum r -
          stageWidth r * ((stageCutoff r : ℝ) + 5) := by
            rw [stageError]
            have hbase : (stageScale r : ℝ) ≠ 0 := by
              intro hzero
              rw [hzero] at hscale
              norm_num at hscale
            field_simp [hbase]
    _ ≤ ((sharpGoodIndices (stageHeight r)).card : ℝ) := hraw

/-- Epsilon form of sharpness along the selected cofinal stages.  This is
often the most convenient interface for downstream limsup proofs. -/
theorem eventually_stage_normalizedCount_gt
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop,
      Erdos440SharpUpper.IncreasingSequence.sharpConstant - ε <
        sharpNormalizedCount (stageHeight r) := by
  have hevent : ∀ᶠ r : ℕ in atTop,
      Erdos440Constant.sharpConstant - ε <
        stageCoefficientSum r - stageError r :=
    (tendsto_order.1 stageLowerBound_tendsto).1 _ (sub_lt_self _ hε)
  filter_upwards [hevent] with r hr
  rw [← analyticSharpConstant_eq_universalSharpConstant]
  exact hr.trans_le (stageLowerBound_le_normalizedCount r)

/-- The sharp lower values occur frequently in the original height variable,
not merely after reindexing by the stages. -/
theorem frequently_sharpNormalizedCount_gt
    {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ X : ℕ in atTop,
      Erdos440SharpUpper.IncreasingSequence.sharpConstant - ε <
        sharpNormalizedCount X := by
  rw [frequently_atTop]
  intro N
  have hN : ∀ᶠ r : ℕ in atTop, N ≤ stageHeight r :=
    stageHeight_tendsto.eventually (eventually_ge_atTop N)
  obtain ⟨r, hrsharp, hrN⟩ :=
    ((eventually_stage_normalizedCount_gt hε).and hN).exists
  exact ⟨stageHeight r, hrN, hrsharp⟩

/-- The limsup of the normalized counting function for the concrete sequence
is at least the sharp constant. -/
theorem universalSharpConstant_le_limsup_sharpNormalizedCount :
    Erdos440SharpUpper.IncreasingSequence.sharpConstant ≤
      limsup sharpNormalizedCount atTop := by
  have hbdd : IsBoundedUnder (· ≤ ·) atTop sharpNormalizedCount := by
    apply isBoundedUnder_of_eventually_le
    simpa only [sharpNormalizedCount] using
      sharpIncreasingSequence.eventually_countingFunction_div_sqrt_le 1 zero_lt_one
  have hcob : IsCoboundedUnder (· ≤ ·) atTop sharpNormalizedCount :=
    isCoboundedUnder_le_of_le atTop sharpNormalizedCount_nonneg
  rw [le_limsup_iff hcob hbdd]
  intro y hy
  have hε : 0 < Erdos440SharpUpper.IncreasingSequence.sharpConstant - y := sub_pos.mpr hy
  simpa only [sub_sub_cancel] using frequently_sharpNormalizedCount_gt hε

end Erdos440SharpConstruction

end

/-! ### Upstream module `ErdosProblems/Erdos440.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
This is a Lean formalization of a solution to Erdős Problem 440.
https://www.erdosproblems.com/forum/thread/440

Informal authors:
- Paul Erdős
- Endre Szemerédi

Formal authors:
- Codex
- GPT-5.6 Sol

URLs:
- https://github.com/plby/lean-proofs/blob/main/ErdosProblems/Erdos440.md
-/

/-!
# Erdős Problem 440

For a strictly increasing sequence of positive natural numbers, let its
counting function be the number of indices whose adjacent least common
multiple is at most the threshold.

The file proves the square-root upper bound, the sharp universal limsup
constant of Erdős--Szemerédi, and that the largest possible liminf is one.

References:

* P. Erdős and E. Szemerédi, *Megjegyzések az American Mathematical
  Monthly egy problémájáról*, Matematikai Lapok 28 (1980), 121--124.
* W. van Doorn, *Sequences with bounded lcm for consecutive elements*.
-/

open scoped BigOperators _root_.NNReal _root_.Topology
open _root_.Filter _root_.Finset

section

/-- The data of an infinite increasing sequence of positive integers. -/
structure IncreasingSequence where
  value : ℕ → ℕ
  positive : ∀ i, 0 < value i
  strictMono : StrictMono value

namespace IncreasingSequence

instance : CoeFun IncreasingSequence (fun _ => ℕ → ℕ) :=
  ⟨IncreasingSequence.value⟩

/-- The least common multiple attached to the edge from i to i + 1. -/
def edgeLcm (A : IncreasingSequence) (i : ℕ) : ℕ :=
  Nat.lcm (A i) (A (i + 1))

/-- The finite set of all good edges at threshold x.

The range x is exact: an edge with least common multiple at most x has
index strictly below x.
-/
def goodEdges (A : IncreasingSequence) (x : ℕ) : Finset ℕ :=
  (Finset.range x).filter fun i => edgeLcm A i ≤ x

/-- The counting function in Erdős Problem 440. -/
def count (A : IncreasingSequence) (x : ℕ) : ℕ :=
  (goodEdges A x).card

/-- The normalized counting function.  At x = 0 this is zero. -/
noncomputable def ratio (A : IncreasingSequence) (x : ℕ) : ℝ :=
  (count A x : ℝ) / Real.sqrt x

lemma index_succ_le (A : IncreasingSequence) (i : ℕ) : i + 1 ≤ A i := by
  induction i with
  | zero =>
      exact Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (A.positive 0))
  | succ i ih =>
      have hstep : A i < A (i + 1) := A.strictMono (Nat.lt_succ_self i)
      omega

lemma index_add_two_le (A : IncreasingSequence) (i : ℕ) : i + 2 ≤ A (i + 1) := by
  simpa [Nat.add_assoc] using A.index_succ_le (i + 1)

lemma value_dvd_edgeLcm_left (A : IncreasingSequence) (i : ℕ) :
    A i ∣ A.edgeLcm i :=
  Nat.dvd_lcm_left _ _

lemma value_dvd_edgeLcm_right (A : IncreasingSequence) (i : ℕ) :
    A (i + 1) ∣ A.edgeLcm i :=
  Nat.dvd_lcm_right _ _

lemma value_le_edgeLcm_left (A : IncreasingSequence) (i : ℕ) :
    A i ≤ A.edgeLcm i := by
  exact Nat.le_of_dvd (Nat.lcm_pos (A.positive i) (A.positive (i + 1)))
    (A.value_dvd_edgeLcm_left i)

lemma value_le_edgeLcm_right (A : IncreasingSequence) (i : ℕ) :
    A (i + 1) ≤ A.edgeLcm i := by
  exact Nat.le_of_dvd (Nat.lcm_pos (A.positive i) (A.positive (i + 1)))
    (A.value_dvd_edgeLcm_right i)

lemma index_add_two_le_edgeLcm (A : IncreasingSequence) (i : ℕ) :
    i + 2 ≤ A.edgeLcm i :=
  (A.index_add_two_le i).trans (A.value_le_edgeLcm_right i)

lemma edge_lt_threshold {A : IncreasingSequence} {i x : ℕ}
    (hi : A.edgeLcm i ≤ x) : i < x := by
  have := A.index_add_two_le_edgeLcm i
  omega

lemma mem_goodEdges_iff {A : IncreasingSequence} {i x : ℕ} :
    i ∈ A.goodEdges x ↔ A.edgeLcm i ≤ x := by
  simp only [goodEdges, Finset.mem_filter, Finset.mem_range]
  constructor
  · exact And.right
  · intro hi
    exact ⟨edge_lt_threshold hi, hi⟩

lemma count_eq_card_filter_range (A : IncreasingSequence) (x N : ℕ) (hxN : x ≤ N) :
    A.count x = ((Finset.range N).filter fun i => A.edgeLcm i ≤ x).card := by
  have heq :
      (Finset.range N).filter (fun i => A.edgeLcm i ≤ x) = A.goodEdges x := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, mem_goodEdges_iff]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨(edge_lt_threshold h).trans_le hxN, h⟩
  rw [count, heq]

lemma count_eq_ncard (A : IncreasingSequence) (x : ℕ) :
    A.count x = {i : ℕ | A.edgeLcm i ≤ x}.ncard := by
  let hfinite : Set.Finite {i : ℕ | A.edgeLcm i ≤ x} :=
    Set.Finite.subset (Set.finite_Iio x) fun i hi => edge_lt_threshold hi
  rw [count, Set.ncard_eq_toFinset_card _ hfinite]
  congr 1
  ext i
  simp [mem_goodEdges_iff]

/-- The gcd of two consecutive entries is at most their positive gap. -/
lemma gcd_le_gap (A : IncreasingSequence) (i : ℕ) :
    Nat.gcd (A i) (A (i + 1)) ≤ A (i + 1) - A i := by
  have hlt : A i < A (i + 1) := A.strictMono (Nat.lt_succ_self i)
  apply Nat.le_of_dvd (Nat.sub_pos_of_lt hlt)
  exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)

/-- The reciprocal of an edge lcm is at most the reciprocal drop of its
endpoints. -/
lemma reciprocal_edgeLcm_le_drop (A : IncreasingSequence) (i : ℕ) :
    (1 : ℝ) / A.edgeLcm i ≤ (1 : ℝ) / A i - (1 : ℝ) / A (i + 1) := by
  have hai : 0 < (A i : ℝ) := by
    exact_mod_cast A.positive i
  have haj : 0 < (A (i + 1) : ℝ) := by
    exact_mod_cast A.positive (i + 1)
  have hlcm : 0 < (A.edgeLcm i : ℝ) := by
    exact_mod_cast Nat.lcm_pos (A.positive i) (A.positive (i + 1))
  have hgap :
      (Nat.gcd (A i) (A (i + 1)) : ℝ) ≤ (A (i + 1) : ℝ) - (A i : ℝ) := by
    rw [← Nat.cast_sub (Nat.le_of_lt (A.strictMono (Nat.lt_succ_self i)))]
    exact_mod_cast A.gcd_le_gap i
  calc
    (1 : ℝ) / A.edgeLcm i =
        (Nat.gcd (A i) (A (i + 1)) : ℝ) / ((A i : ℝ) * A (i + 1)) := by
      field_simp
      unfold edgeLcm
      exact_mod_cast (by
        calc
          A i * A (i + 1) = Nat.gcd (A i) (A (i + 1)) * Nat.lcm (A i) (A (i + 1)) :=
            (Nat.gcd_mul_lcm (A i) (A (i + 1))).symm
          _ = Nat.lcm (A i) (A (i + 1)) * Nat.gcd (A i) (A (i + 1)) :=
            Nat.mul_comm _ _)
    _ ≤ ((A (i + 1) : ℝ) - A i) / ((A i : ℝ) * A (i + 1)) := by
      exact div_le_div_of_nonneg_right hgap (mul_nonneg hai.le haj.le)
    _ = (1 : ℝ) / A i - (1 : ℝ) / A (i + 1) := by
      field_simp

/-- A finite subset of consecutive reciprocal drops is bounded by the full
telescoping interval. -/
lemma sum_subset_drops_le (A : IncreasingSequence) {k N : ℕ} (s : Finset ℕ)
    (hkN : k ≤ N) (hs : ∀ i ∈ s, k ≤ i ∧ i < N) :
    ∑ i ∈ s, ((1 : ℝ) / A i - (1 : ℝ) / A (i + 1)) ≤
      (1 : ℝ) / A k - (1 : ℝ) / A N := by
  classical
  have hsubset : s ⊆ Finset.Ico k N := by
    intro i hi
    exact Finset.mem_Ico.mpr (hs i hi)
  calc
    ∑ i ∈ s, ((1 : ℝ) / A i - (1 : ℝ) / A (i + 1)) ≤
        ∑ i ∈ Finset.Ico k N, ((1 : ℝ) / A i - (1 : ℝ) / A (i + 1)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
      intro i hi _
      have hmono : A i ≤ A (i + 1) :=
        Nat.le_of_lt (A.strictMono (Nat.lt_succ_self i))
      have hpos : 0 < (A i : ℝ) := by
        exact_mod_cast A.positive i
      exact sub_nonneg.mpr (one_div_le_one_div_of_le hpos (by exact_mod_cast hmono))
    _ = (1 : ℝ) / A k - (1 : ℝ) / A N := by
      rw [Finset.sum_Ico_eq_sub _ hkN, Finset.sum_range_sub', Finset.sum_range_sub']
      ring

/-- The reciprocal mass of any finite family of edges in an index interval
is at most the reciprocal of the first sequence element. -/
lemma sum_subset_edgeLcm_le (A : IncreasingSequence) {k N : ℕ} (s : Finset ℕ)
    (hkN : k ≤ N) (hs : ∀ i ∈ s, k ≤ i ∧ i < N) :
    ∑ i ∈ s, (1 : ℝ) / A.edgeLcm i ≤ (1 : ℝ) / A k := by
  calc
    ∑ i ∈ s, (1 : ℝ) / A.edgeLcm i ≤
        ∑ i ∈ s, ((1 : ℝ) / A i - (1 : ℝ) / A (i + 1)) := by
      exact Finset.sum_le_sum fun i _ => A.reciprocal_edgeLcm_le_drop i
    _ ≤ (1 : ℝ) / A k - (1 : ℝ) / A N := A.sum_subset_drops_le s hkN hs
    _ ≤ (1 : ℝ) / A k := sub_le_self _ (by positivity)

private lemma reciprocal_drop_rat {m n : ℕ} (hm : 0 < m) (h : m < n) :
    (1 : ℚ) / Nat.lcm m n ≤ 1 / m - 1 / n := by
  have hn : 0 < n := hm.trans h
  have hgcd_dvd : Nat.gcd m n ∣ n - m :=
    Nat.dvd_sub (Nat.gcd_dvd_right m n) (Nat.gcd_dvd_left m n)
  have hgcd_le : Nat.gcd m n ≤ n - m :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt h) hgcd_dvd
  calc
    (1 : ℚ) / Nat.lcm m n = Nat.gcd m n / (m * n) := by
      field_simp
      exact_mod_cast (by
        calc
          m * n = Nat.gcd m n * Nat.lcm m n := (Nat.gcd_mul_lcm m n).symm
          _ = Nat.lcm m n * Nat.gcd m n := Nat.mul_comm _ _)
    _ ≤ (n - m : ℕ) / (m * n) := by
      exact (div_le_div_iff_of_pos_right (by positivity : (0 : ℚ) < m * n)).2
        (by exact_mod_cast hgcd_le)
    _ = 1 / m - 1 / n := by
      rw [Nat.cast_sub h.le]
      field_simp

private lemma reciprocal_lcm_le_drop_rat {m n x : ℕ} (hm : 0 < m) (h : m < n)
    (hl : Nat.lcm m n ≤ x) :
    (1 : ℚ) / x ≤ 1 / m - 1 / n := by
  have hn : 0 < n := hm.trans h
  have hlcm : 0 < Nat.lcm m n := Nat.lcm_pos hm hn
  exact (one_div_le_one_div_of_le (by exact_mod_cast hlcm) (by exact_mod_cast hl)).trans
    (reciprocal_drop_rat hm h)

private lemma high_goodEdges_card_le_sqrt (A : IncreasingSequence) (x : ℕ) :
    ((A.goodEdges x).filter fun i => Nat.sqrt x < A i).card ≤ Nat.sqrt x := by
  classical
  let s := Nat.sqrt x
  let H := (A.goodEdges x).filter fun i => s < A i
  change H.card ≤ s
  by_cases hx : x = 0
  · subst x
    simp [H, goodEdges]
  have hxpos : 0 < x := Nat.pos_of_ne_zero hx
  have hex : ∃ i, s < A i := by
    refine ⟨s + 1, ?_⟩
    exact (Nat.lt_succ_self s).trans_le (A.strictMono.id_le (s + 1))
  let k := Nat.find hex
  have hk : s < A k := Nat.find_spec hex
  have hcut : (Finset.range x).filter (fun i => s < A i) = Finset.Ico k x := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hix, hai⟩
      exact ⟨Nat.find_min' hex hai, hix⟩
    · rintro ⟨hki, hix⟩
      exact ⟨hix, hk.trans_le (A.strictMono.monotone hki)⟩
  by_cases hH : H.Nonempty
  · obtain ⟨j, hjH⟩ := hH
    have hjGood : j ∈ A.goodEdges x := (Finset.mem_filter.mp hjH).1
    have hjHigh : s < A j := (Finset.mem_filter.mp hjH).2
    have hjx : j < x := Finset.mem_range.mp (Finset.mem_filter.mp hjGood).1
    have hkj : k ≤ j := Nat.find_min' hex hjHigh
    have hkx : k ≤ x := hkj.trans hjx.le
    have hHsub : H ⊆ (Finset.range x).filter (fun i => s < A i) := by
      intro i hi
      have hi' := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi'.1).1, hi'.2⟩
    have hterm_nonneg (i : ℕ) :
        (0 : ℚ) ≤ 1 / A i - 1 / A (i + 1) := by
      apply sub_nonneg.mpr
      exact one_div_le_one_div_of_le (by exact_mod_cast A.positive i)
        (by exact_mod_cast (A.strictMono (Nat.lt_succ_self i)).le)
    have heach (i : ℕ) (hi : i ∈ H) :
        (1 : ℚ) / x ≤ 1 / A i - 1 / A (i + 1) := by
      have hiGood : i ∈ A.goodEdges x := (Finset.mem_filter.mp hi).1
      have hilcm : A.edgeLcm i ≤ x := (Finset.mem_filter.mp hiGood).2
      exact reciprocal_lcm_le_drop_rat (A.positive i)
        (A.strictMono (Nat.lt_succ_self i)) hilcm
    have hsum_lower :
        (H.card : ℚ) / x ≤ ∑ i ∈ H, (1 / A i - 1 / A (i + 1) : ℚ) := by
      calc
        (H.card : ℚ) / x = ∑ _i ∈ H, (1 : ℚ) / x := by
          simp [div_eq_mul_inv]
        _ ≤ ∑ i ∈ H, (1 / A i - 1 / A (i + 1) : ℚ) := by
          exact Finset.sum_le_sum fun i hi => heach i hi
    have hsum_subset :
        (∑ i ∈ H, (1 / A i - 1 / A (i + 1) : ℚ)) ≤
          ∑ i ∈ Finset.Ico k x, (1 / A i - 1 / A (i + 1) : ℚ) := by
      rw [← hcut]
      exact Finset.sum_le_sum_of_subset_of_nonneg hHsub fun i _ _ => hterm_nonneg i
    have htel :
        (∑ i ∈ Finset.Ico k x, (1 / A i - 1 / A (i + 1) : ℚ)) =
          1 / A k - 1 / A x := by
      calc
        (∑ i ∈ Finset.Ico k x, (1 / A i - 1 / A (i + 1) : ℚ)) =
            -∑ i ∈ Finset.Ico k x, (1 / A (i + 1) - 1 / A i : ℚ) := by
              rw [← Finset.sum_neg_distrib]
              apply Finset.sum_congr rfl
              intro i _
              ring
        _ = -(1 / A x - 1 / A k) := by
          rw [Finset.sum_Ico_sub (fun i => (1 : ℚ) / A i) hkx]
        _ = 1 / A k - 1 / A x := by ring
    have hak : s + 1 ≤ A k := Nat.succ_le_iff.mpr hk
    have htail : (1 / A k - 1 / A x : ℚ) ≤ 1 / (s + 1) := by
      have hkrecip : (1 : ℚ) / A k ≤ 1 / (s + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hak)
      have haxnonneg : (0 : ℚ) ≤ 1 / A x := by positivity
      linarith
    have hfrac : (H.card : ℚ) / x ≤ 1 / (s + 1) :=
      hsum_lower.trans (hsum_subset.trans (htel.le.trans htail))
    have hmulQ : (H.card : ℚ) * (s + 1) ≤ x := by
      have h := (div_le_div_iff₀ (by exact_mod_cast hxpos : (0 : ℚ) < x)
        (by positivity : (0 : ℚ) < s + 1)).mp hfrac
      simpa using h
    have hmul : H.card * (s + 1) ≤ x := by
      exact_mod_cast hmulQ
    have hxsq : x < (s + 1) * (s + 1) := by
      simpa [s, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt x
    have hstrict : H.card * (s + 1) < (s + 1) * (s + 1) := hmul.trans_lt hxsq
    exact Nat.lt_succ_iff.mp ((Nat.mul_lt_mul_right (Nat.succ_pos s)).mp hstrict)
  · simp only [Finset.not_nonempty_iff_eq_empty] at hH
    simp [hH]

/-- Tao's elementary square-root bound, in a rounded all-natural form. -/
theorem count_le_two_sqrt_add_two (A : IncreasingSequence) (x : ℕ) :
    A.count x ≤ 2 * Nat.sqrt x + 2 := by
  classical
  let G := A.goodEdges x
  let s := Nat.sqrt x
  have hlow : (G.filter fun i => A i ≤ s).card ≤ s + 1 := by
    calc
      (G.filter fun i => A i ≤ s).card ≤ (Finset.range (s + 1)).card := by
        apply Finset.card_le_card
        intro i hi
        have hais : A i ≤ s := (Finset.mem_filter.mp hi).2
        exact Finset.mem_range.mpr
          (Nat.lt_succ_of_le ((A.strictMono.id_le i).trans hais))
      _ = s + 1 := Finset.card_range _
  have hhigh : (G.filter fun i => ¬A i ≤ s).card ≤ s := by
    simpa only [G, s, Nat.not_le] using high_goodEdges_card_le_sqrt A x
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := G) (fun i => A i ≤ s)
  change G.card ≤ 2 * s + 2
  omega

/-- The literal affirmative answer to the first question: the counting
function is big-O of the square root. -/
theorem count_isBigO_sqrt (A : IncreasingSequence) :
    (fun x : ℕ => (A.count x : ℝ)) =O[atTop]
      (fun x : ℕ => Real.sqrt x) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hsqrt_one : (1 : ℝ) ≤ Real.sqrt x := by
    have hcast : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    simpa using Real.sqrt_le_sqrt hcast
  have hnat_sqrt : (Nat.sqrt x : ℝ) ≤ Real.sqrt x := by
    apply Real.le_sqrt_of_sq_le
    have hs : Nat.sqrt x ^ 2 ≤ x := Nat.sqrt_le' x
    exact_mod_cast hs
  have hcountNat := A.count_le_two_sqrt_add_two x
  have hcount : (A.count x : ℝ) ≤ 2 * Nat.sqrt x + 2 := by
    exact_mod_cast hcountNat
  have hcount_nonneg : (0 : ℝ) ≤ A.count x := Nat.cast_nonneg _
  simp only [Real.norm_eq_abs, abs_of_nonneg hcount_nonneg,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  nlinarith

end IncreasingSequence

/-- The summand in the sharp Erdős--Szemerédi constant.  Its value at zero is
zero in Lean, so summing over all naturals is the same as summing from one. -/
noncomputable abbrev sharpKernel : ℕ → ℝ :=
  Erdos440SharpUpper.IncreasingSequence.sharpKernel

/-- The sharp universal coefficient given by the sum from d = 1 to infinity
of 1 / (sqrt d * (d + 1)). -/
noncomputable abbrev sharpConstant : ℝ :=
  Erdos440SharpUpper.IncreasingSequence.sharpConstant

private def toSharpUpper (A : IncreasingSequence) :
    Erdos440SharpUpper.IncreasingSequence where
  val := A.value
  positive := A.positive
  strictMono := A.strictMono

private lemma toSharpUpper_count (A : IncreasingSequence) (x : ℕ) :
    (toSharpUpper A).countingFunction x = A.count x := rfl

/-- Finite form of the sharp Erdős--Szemerédi upper estimate. -/
theorem count_le_sharp_partial (A : IncreasingSequence) (x : ℕ) (hx : 0 < x) :
    (A.count x : ℝ) ≤ 1 +
      Real.sqrt x * (∑ j ∈ Finset.Ico 1 x, sharpKernel j) +
      ∑ j ∈ Finset.Ico 1 x, (1 : ℝ) / (j + 1 : ℕ) := by
  simpa only [toSharpUpper_count,
    Erdos440SharpUpper.IncreasingSequence.harmonicKernel] using
    (toSharpUpper A).countingFunction_le_sharp_partial x hx

/-- Epsilon form of the sharp asymptotic universal bound. -/
theorem eventually_ratio_le_sharpConstant (A : IncreasingSequence)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, A.ratio x ≤ sharpConstant + ε := by
  simpa only [IncreasingSequence.ratio, toSharpUpper_count] using
    (toSharpUpper A).eventually_countingFunction_div_sqrt_le ε hε

/-- Every sequence has normalized limsup at most the sharp constant. -/
theorem limsup_ratio_le_sharpConstant (A : IncreasingSequence) :
    atTop.limsup A.ratio ≤ sharpConstant := by
  apply le_of_forall_pos_le_add
  intro ε hε
  exact Filter.limsup_le_of_le
    (Filter.isCoboundedUnder_le_of_le atTop fun x =>
      div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
    (eventually_ratio_le_sharpConstant A ε hε)

private def toLiminfSequence (A : IncreasingSequence) :
    Erdos440Liminf.IncreasingPositiveSequence where
  val := A.value
  pos := A.positive
  strictMono := A.strictMono

private lemma toLiminfSequence_count (A : IncreasingSequence) (x : ℕ) :
    Erdos440Liminf.count (toLiminfSequence A) x = A.count x := rfl

/-- Erdős and Szemerédi's universal liminf theorem. -/
theorem liminf_ratio_le_one (A : IncreasingSequence) :
    atTop.liminf A.ratio ≤ 1 := by
  have hfun : Erdos440Liminf.normalizedCount (toLiminfSequence A) = A.ratio := by
    funext x
    rw [Erdos440Liminf.normalizedCount, IncreasingSequence.ratio,
      toLiminfSequence_count]
  rw [← hfun]
  exact Erdos440Liminf.liminf_normalizedCount_le_one (toLiminfSequence A)

/-- The increasing sequence of all positive natural numbers. -/
def positiveNaturals : IncreasingSequence where
  value := Nat.succ
  positive := Nat.succ_pos
  strictMono := fun _ _ hij => Nat.succ_lt_succ hij

@[simp] lemma positiveNaturals_apply (i : ℕ) : positiveNaturals i = i + 1 := rfl

/-- Adjacent positive integers are coprime, so their lcm is their product. -/
theorem positiveNaturals_edgeLcm (i : ℕ) :
    positiveNaturals.edgeLcm i = (i + 1) * (i + 2) := by
  have hcop : Nat.Coprime (i + 1) (i + 2) := by
    rw [show i + 2 = 1 + (i + 1) by omega, Nat.coprime_add_self_right]
    simp
  simpa [IncreasingSequence.edgeLcm, positiveNaturals, Nat.add_assoc] using hcop.lcm_eq_mul

/-- The largest n at most x satisfying n(n+1) ≤ x. -/
def triangularRoot (x : ℕ) : ℕ :=
  Nat.findGreatest (fun n => n * (n + 1) ≤ x) x

lemma triangularRoot_le (x : ℕ) : triangularRoot x ≤ x :=
  Nat.findGreatest_le x

lemma triangularRoot_spec (x : ℕ) :
    triangularRoot x * (triangularRoot x + 1) ≤ x :=
  Nat.findGreatest_spec (P := fun n => n * (n + 1) ≤ x)
    (m := 0) (n := x) (Nat.zero_le x) (by simp)

lemma le_triangularRoot_of_mul_succ_le {n x : ℕ} (hnx : n ≤ x)
    (h : n * (n + 1) ≤ x) : n ≤ triangularRoot x :=
  Nat.le_findGreatest hnx h

lemma lt_succ_mul_succ_triangularRoot (x : ℕ) :
    x < (triangularRoot x + 1) * (triangularRoot x + 2) := by
  apply Nat.lt_of_not_ge
  intro hnext
  have hbound : triangularRoot x + 1 ≤ x := by
    have hfactor : triangularRoot x + 1 ≤
        (triangularRoot x + 1) * (triangularRoot x + 2) := by
      nlinarith
    omega
  have hnot := (Nat.findGreatest_eq_iff.mp
    (rfl : Nat.findGreatest (fun n => n * (n + 1) ≤ x) x = triangularRoot x)).2.2
      (Nat.lt_succ_self (triangularRoot x)) hbound
  exact hnot (by simpa [Nat.add_assoc] using hnext)

theorem positiveNaturals_goodEdges (x : ℕ) :
    positiveNaturals.goodEdges x = Finset.range (triangularRoot x) := by
  ext i
  simp only [IncreasingSequence.goodEdges, Finset.mem_filter, Finset.mem_range]
  rw [positiveNaturals_edgeLcm]
  constructor
  · rintro ⟨hix, hi⟩
    have hip : i + 1 ≤ x := by omega
    have hir : i + 1 ≤ triangularRoot x :=
      le_triangularRoot_of_mul_succ_le hip (by simpa [Nat.add_assoc] using hi)
    omega
  · intro hir
    have hix : i < x := lt_of_lt_of_le hir (triangularRoot_le x)
    have hi1 : i + 1 ≤ triangularRoot x := by omega
    have hi2 : i + 2 ≤ triangularRoot x + 1 := by omega
    refine ⟨hix, ?_⟩
    exact le_trans (Nat.mul_le_mul hi1 hi2) (triangularRoot_spec x)

/-- Exact evaluation of the counting function for the positive integers. -/
theorem positiveNaturals_count (x : ℕ) :
    positiveNaturals.count x = triangularRoot x := by
  rw [IncreasingSequence.count, positiveNaturals_goodEdges, Finset.card_range]

lemma positiveNaturals_count_le_sqrt (x : ℕ) :
    (positiveNaturals.count x : ℝ) ≤ Real.sqrt x := by
  rw [positiveNaturals_count]
  apply Real.le_sqrt_of_sq_le
  have hsq : triangularRoot x * triangularRoot x ≤ x := le_trans
    (Nat.mul_le_mul_left (triangularRoot x) (Nat.le_succ (triangularRoot x)))
    (triangularRoot_spec x)
  have hsq' : (triangularRoot x : ℝ) * triangularRoot x ≤ x := by
    exact_mod_cast hsq
  simpa [pow_two] using hsq'

lemma sqrt_lt_positiveNaturals_count_add_two (x : ℕ) :
    Real.sqrt x < positiveNaturals.count x + 2 := by
  rw [positiveNaturals_count]
  rw [Real.sqrt_lt' (by positivity)]
  have hnext := lt_succ_mul_succ_triangularRoot x
  exact_mod_cast lt_of_lt_of_le hnext (by nlinarith :
    (triangularRoot x + 1) * (triangularRoot x + 2) ≤
      (triangularRoot x + 2) ^ 2)

/-- The positive integers attain the universal liminf coefficient one. -/
theorem positiveNaturals_ratio_tendsto_one :
    Tendsto positiveNaturals.ratio atTop (𝓝 1) := by
  have hsqrt : Tendsto (fun x : ℕ => Real.sqrt (x : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun x : ℕ => (Real.sqrt (x : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsqrt
  have hlower : Tendsto
      (fun x : ℕ => 1 - 2 * (Real.sqrt (x : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have hspos : 0 < Real.sqrt (x : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hx)
    have hsupper := sqrt_lt_positiveNaturals_count_add_two x
    rw [IncreasingSequence.ratio, le_div_iff₀ hspos]
    have hinv_mul : (Real.sqrt (x : ℝ))⁻¹ * Real.sqrt (x : ℝ) = 1 :=
      inv_mul_cancel₀ hspos.ne'
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have hspos : 0 < Real.sqrt (x : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hx)
    rw [IncreasingSequence.ratio, div_le_one hspos]
    exact positiveNaturals_count_le_sqrt x

/-- Hence the liminf coefficient one is attained. -/
theorem positiveNaturals_liminf_eq_one :
    atTop.liminf positiveNaturals.ratio = 1 :=
  positiveNaturals_ratio_tendsto_one.liminf_eq

/-! ## Sharpness of the universal limsup constant -/

/-- The explicit diagonal block construction attaining the sharp
Erdős--Szemerédi constant. -/
noncomputable def sharpSequenceWitness : IncreasingSequence where
  value := Erdos440SharpConstruction.sharpSequence
  positive := Erdos440SharpConstruction.sharpSequence_pos
  strictMono := Erdos440SharpConstruction.sharpSequence_strictMono

@[simp] theorem sharpSequenceWitness_apply (i : ℕ) :
    sharpSequenceWitness i = Erdos440SharpConstruction.sharpSequence i := rfl

/-- The public normalized counting function agrees with the one used in the
construction module. -/
theorem sharpSequenceWitness_ratio (x : ℕ) :
    sharpSequenceWitness.ratio x =
      Erdos440SharpConstruction.sharpNormalizedCount x := rfl

/-- The sharp constant is attained by one explicit increasing sequence. -/
theorem sharpSequenceWitness_limsup_eq_sharpConstant :
    atTop.limsup sharpSequenceWitness.ratio = sharpConstant := by
  apply le_antisymm
  · exact limsup_ratio_le_sharpConstant sharpSequenceWitness
  · have hratio : sharpSequenceWitness.ratio =
        Erdos440SharpConstruction.sharpNormalizedCount := by
      funext x
      exact sharpSequenceWitness_ratio x
    rw [hratio]
    exact Erdos440SharpConstruction.universalSharpConstant_le_limsup_sharpNormalizedCount

/-! ## Complete resolution -/

/-- The complete resolution of Erdős Problem 440.

The five conjuncts say respectively that every counting function is
`O(√x)`, that the Erdős--Szemerédi series is the universal limsup
coefficient, that this coefficient is sharp, that every normalized liminf
is at most one, and that one is attained by the positive integers. -/
theorem erdos_440 :
    (∀ A : IncreasingSequence,
      (fun x : ℕ ↦ (A.count x : ℝ)) =O[atTop] (fun x : ℕ ↦ Real.sqrt x)) ∧
    (∀ A : IncreasingSequence, atTop.limsup A.ratio ≤ sharpConstant) ∧
    (∃ A : IncreasingSequence, atTop.limsup A.ratio = sharpConstant) ∧
    (∀ A : IncreasingSequence, atTop.liminf A.ratio ≤ 1) ∧
    (∃ A : IncreasingSequence, atTop.liminf A.ratio = 1) := by
  exact ⟨IncreasingSequence.count_isBigO_sqrt, limsup_ratio_le_sharpConstant,
    ⟨sharpSequenceWitness, sharpSequenceWitness_limsup_eq_sharpConstant⟩,
    liminf_ratio_le_one, ⟨positiveNaturals, positiveNaturals_liminf_eq_one⟩⟩

end

end

#print axioms erdos_440
-- 'Erdos440.erdos_440' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos440
