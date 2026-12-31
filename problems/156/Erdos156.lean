import Mathlib

namespace Erdos156

/-
# Erdős Problem 156

Does there exist a maximal Sidon set $A\subset \{1,\ldots,N\}$ of size $O(N^{1/3})$?

The answer is **yes**, as Howe, Huffman, Kohlmeyer and Kruer proved. `erdos_156` shows that the
least size of a maximal Sidon subset of $\{1,\ldots,N\}$ is $O(N^{1/3})$.

Formalised by Mira Leung in `miraleung/formal-conjectures-proofs` (`erdos-156/Solution.lean`); the 2
modules forming its import closure are flattened here in dependency order, with the `module` and
`public` keywords removed. No mathematical content is changed.

Declarations that `erdos_156` does not depend on have been removed.
-/
/-! ### Upstream module `Erdos156.lean` -/

/-!
# Proof of Erdős Problem 156

Complete sorry-free proof that the smallest maximal Sidon subset of
`{1, ..., N}` has cardinality `O(N^(1/3))`.
-/

/-- A Sidon set is a set such that all pairwise sums of elements are distinct
apart from coincidences forced by the commutativity of addition. -/
def IsSidon {α : Type*} [AddCommMonoid α] (A : Set α) : Prop :=
  ∀ᵉ (i₁ ∈ A) (j₁ ∈ A) (i₂ ∈ A) (j₂ ∈ A),
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

open _root_.Set in
/-- `IsMaximalSidonSetIn A N` means `A ⊆ {1, …, N}` is Sidon and cannot be
extended within `{1, …, N}` while remaining Sidon. -/
def _root_.Set.IsMaximalSidonSetIn (A : Set ℕ) (N : ℕ) : Prop :=
  A ⊆ Set.Icc 1 N ∧ IsSidon A ∧
    ∀ ⦃x : ℕ⦄, x ∈ Set.Icc 1 N → x ∉ A → ¬ IsSidon (A ∪ {x})

section Erdos156Helpers

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

open _root_.Set in
private theorem _root_.Set.IsSidon.subset {α : Type*} [AddCommMonoid α] {A B : Set α}
    (hB : IsSidon B) (hAB : A ⊆ B) : IsSidon A :=
  fun _ _ _ _ _ _ _ _ _ ↦ hB _ (hAB ‹_›) _ (hAB ‹_›) _ (hAB ‹_›) _ (hAB ‹_›) ‹_›

open _root_.Finset in
private theorem _root_.Finset.IsSidon.eq_of_tsub {A : Finset ℕ} (hA : IsSidon (A : Set ℕ))
    {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : a₁ ∈ A) (hb₁ : b₁ ∈ A) (ha₂ : a₂ ∈ A) (hb₂ : b₂ ∈ A)
    (h₁ : b₁ < a₁) (h₂ : b₂ < a₂) (heq : a₁ - b₁ = a₂ - b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hsum : a₁ + b₂ = a₂ + b₁ := by omega
  rcases hA a₁ ha₁ a₂ ha₂ b₂ hb₂ b₁ hb₁ hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · omega

open _root_.Finset _root_.Filter

namespace Erdos156Patterns

/-- An affine real-valued function on `ℝ^d`. -/
def IsAffine {d : ℕ} (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∃ (c : ℝ) (a : Fin d → ℝ), ∀ v, f v = c + ∑ j, a j * v j

private lemma isAffine_neg {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : IsAffine f) :
    IsAffine (fun v ↦ -f v) := by
  rcases hf with ⟨c, a, h⟩
  refine ⟨-c, fun j ↦ -a j, fun v ↦ ?_⟩
  simp only [h v, neg_mul, Finset.sum_neg_distrib]
  ring

private lemma isAffine_sub_const {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : IsAffine f) (r : ℝ) :
    IsAffine (fun v ↦ f v - r) := by
  rcases hf with ⟨c, a, h⟩
  refine ⟨c - r, a, fun v ↦ ?_⟩
  dsimp only
  rw [h v]
  ring

private lemma isAffine_sub {d : ℕ} {f g : (Fin d → ℝ) → ℝ} (hf : IsAffine f) (hg : IsAffine g) :
    IsAffine (fun v ↦ f v - g v) := by
  rcases hf with ⟨cf, af, hfv⟩
  rcases hg with ⟨cg, ag, hgv⟩
  refine ⟨cf - cg, fun j ↦ af j - ag j, fun v ↦ ?_⟩
  simp only [hfv v, hgv v, sub_mul, Finset.sum_sub_distrib]
  ring

private noncomputable def posSupp {d q : ℕ} (f : Fin q → (Fin d → ℝ) → ℝ)
    (v : Fin d → ℝ) : Finset (Fin q) :=
  open scoped Classical in
  Finset.univ.filter (fun i ↦ 0 < f i v)

private lemma mem_posSupp {d q : ℕ} (f : Fin q → (Fin d → ℝ) → ℝ)
    (v : Fin d → ℝ) (i : Fin q) : i ∈ posSupp f v ↔ 0 < f i v := by
  classical
  simp [posSupp]

private lemma card_le_of_shatters_posSupp {d q : ℕ}
    (f : Fin q → (Fin d → ℝ) → ℝ) (hf : ∀ i, IsAffine (f i))
    {T : Finset (Fin q)}
    (hsh : (open scoped Classical in
      Finset.univ.filter (fun A : Finset (Fin q) ↦ ∃ v, posSupp f v = A)).Shatters T) :
    T.card ≤ d + 1 := by
  classical
  by_contra hlt
  push Not at hlt
  choose c a hca using hf
  let L : Fin q → (Fin (d + 1) → ℝ) := fun i ↦ Fin.cons (α := fun _ ↦ ℝ) (c i) (a i)
  let hom : (Fin d → ℝ) → (Fin (d + 1) → ℝ) := fun v ↦ Fin.cons (α := fun _ ↦ ℝ) (1 : ℝ) v
  have hL : ∀ i v, f i v = ∑ k : Fin (d + 1), L i k * hom v k := by
    intro i v
    rw [Fin.sum_univ_succ]
    simp [L, hom, hca i v]
  have hdep : ¬ LinearIndependent ℝ (fun i : T ↦ L i.1) := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_coe, Module.finrank_fin_fun] at hcard
    omega
  rw [Fintype.not_linearIndependent_iff] at hdep
  rcases hdep with ⟨μ, hμsum, ⟨i₀, hi₀⟩⟩
  have hpos_exists : ∃ μ' : T → ℝ, (∑ i : T, μ' i • L i.1 = 0) ∧ ∃ j₀ : T, 0 < μ' j₀ := by
    rcases lt_or_gt_of_ne hi₀ with hneg | hpos
    · refine ⟨fun i ↦ -μ i, ?_, i₀, neg_pos.mpr hneg⟩
      simp only [neg_smul, Finset.sum_neg_distrib, hμsum, neg_zero]
    · exact ⟨μ, hμsum, i₀, hpos⟩
  rcases hpos_exists with ⟨μ', hμ'sum, ⟨j₀, hj₀⟩⟩
  let U : Finset (Fin q) := T.filter (fun i ↦ if h : i ∈ T then 0 < μ' ⟨i, h⟩ else False)
  have hUT : U ⊆ T := Finset.filter_subset _ _
  obtain ⟨A, hA, hTA⟩ := hsh hUT
  rw [Finset.mem_filter] at hA
  rcases hA.2 with ⟨v, rfl⟩
  have hU_iff : ∀ i : T, 0 < f i.1 v ↔ 0 < μ' i := by
    intro i
    have h1 : i.1 ∈ T ∩ posSupp f v ↔ i.1 ∈ U := by rw [hTA]
    simp only [Finset.mem_inter, i.2, true_and, mem_posSupp, U, Finset.mem_filter] at h1
    exact h1
  have hterm_nonneg : ∀ i ∈ (Finset.univ : Finset T), 0 ≤ μ' i * f i.1 v := by
    intro i _
    by_cases hpos : 0 < μ' i
    · exact mul_nonneg hpos.le ((hU_iff i).mpr hpos).le
    · have hle : μ' i ≤ 0 := le_of_not_gt hpos
      have hfle : f i.1 v ≤ 0 := le_of_not_gt fun hfv ↦ hpos ((hU_iff i).mp hfv)
      exact mul_nonneg_of_nonpos_of_nonpos hle hfle
  have hsum_pos : 0 < ∑ i : T, μ' i * f i.1 v := by
    refine Finset.sum_pos' hterm_nonneg ⟨j₀, Finset.mem_univ _, ?_⟩
    exact mul_pos hj₀ ((hU_iff j₀).mpr hj₀)
  have hsum_zero : ∑ i : T, μ' i * f i.1 v = 0 := by
    calc ∑ i : T, μ' i * f i.1 v
        = ∑ i : T, μ' i * (∑ k : Fin (d + 1), L i.1 k * hom v k) := by
          simp_rw [hL]
      _ = ∑ i : T, ∑ k : Fin (d + 1), (μ' i * L i.1 k) * hom v k := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k : Fin (d + 1), (∑ i : T, μ' i * L i.1 k) * hom v k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_mul]
      _ = ∑ k : Fin (d + 1), (0 : ℝ) * hom v k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hk := congr_fun hμ'sum k
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
          rw [hk]
      _ = 0 := by simp
  linarith

private lemma posSupp_family_card_le {d q : ℕ}
    (f : Fin q → (Fin d → ℝ) → ℝ) (hf : ∀ i, IsAffine (f i)) :
    (open scoped Classical in
      Finset.univ.filter (fun A : Finset (Fin q) ↦ ∃ v, posSupp f v = A)).card ≤
        (d + 2) * (q + 1) ^ (d + 1) := by
  classical
  set 𝒜 : Finset (Finset (Fin q)) :=
    Finset.univ.filter (fun A : Finset (Fin q) ↦ ∃ v, posSupp f v = A)
  have hvc : 𝒜.vcDim ≤ d + 1 := by
    unfold Finset.vcDim
    refine Finset.sup_le fun T hT ↦ ?_
    exact card_le_of_shatters_posSupp f hf (Finset.mem_shatterer.mp hT)
  calc 𝒜.card
      ≤ 𝒜.shatterer.card := Finset.card_le_card_shatterer 𝒜
    _ ≤ ∑ k ∈ Finset.Iic 𝒜.vcDim, (Fintype.card (Fin q)).choose k :=
        Finset.card_shatterer_le_sum_vcDim
    _ ≤ ∑ k ∈ Finset.Iic (d + 1), q.choose k := by
        rw [Fintype.card_fin]
        exact Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr hvc)
    _ ≤ ∑ _k ∈ Finset.Iic (d + 1), (q + 1) ^ (d + 1) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk' : k ≤ d + 1 := Finset.mem_Iic.mp hk
        calc q.choose k
            ≤ q ^ k := Nat.choose_le_pow q k
          _ ≤ (q + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ q) k
          _ ≤ (q + 1) ^ (d + 1) := Nat.pow_le_pow_right (Nat.succ_pos q) hk'
    _ = (d + 2) * (q + 1) ^ (d + 1) := by
        rw [Finset.sum_const, Nat.card_Iic, smul_eq_mul]

/-- Lemma 2.1 (Affine sign patterns): the number of distinct labels determined by the joint
sign patterns of `q` affine functions on `ℝ^d` is at most `((d + 2) * (q + 1) ^ (d + 1)) ^ 2`. -/
theorem affine_sign_patterns_card_le {d q : ℕ} {α : Type*}
    (f : Fin q → (Fin d → ℝ) → ℝ) (hf : ∀ i, IsAffine (f i))
    (S : Set (Fin d → ℝ)) (label : (Fin d → ℝ) → α)
    (hdet : ∀ u ∈ S, ∀ v ∈ S,
      (∀ i, (0 < f i u ↔ 0 < f i v) ∧ (f i u < 0 ↔ f i v < 0)) →
      label u = label v) :
    ∃ F : Finset α, (∀ v ∈ S, label v ∈ F) ∧
      F.card ≤ ((d + 2) * (q + 1) ^ (d + 1)) ^ 2 := by
  classical
  let g : Fin q → (Fin d → ℝ) → ℝ := fun i v ↦ -f i v
  have hg : ∀ i, IsAffine (g i) := fun i ↦ isAffine_neg (hf i)
  let 𝒜pos : Finset (Finset (Fin q)) :=
    Finset.univ.filter (fun A : Finset (Fin q) ↦ ∃ v, posSupp f v = A)
  let 𝒜neg : Finset (Finset (Fin q)) :=
    Finset.univ.filter (fun A : Finset (Fin q) ↦ ∃ v, posSupp g v = A)
  let sig : (Fin d → ℝ) → Finset (Fin q) × Finset (Fin q) :=
    fun v ↦ (posSupp f v, posSupp g v)
  let P : Finset (Finset (Fin q) × Finset (Fin q)) :=
    (𝒜pos ×ˢ 𝒜neg).filter (fun p ↦ ∃ v ∈ S, sig v = p)
  have hp_ex : ∀ p ∈ P, ∃ v ∈ S, sig v = p := fun p hp ↦ (Finset.mem_filter.mp hp).2
  let F : Finset α :=
    P.attach.image (fun p ↦ label (Classical.choose (hp_ex p.1 p.2)))
  refine ⟨F, ?_, ?_⟩
  · intro v hv
    have hp : sig v ∈ P := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ⟨v, hv, rfl⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v, rfl⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v, rfl⟩⟩
    let u := Classical.choose (hp_ex (sig v) hp)
    have hu : u ∈ S ∧ sig u = sig v := Classical.choose_spec (hp_ex (sig v) hp)
    have hlab : label u = label v := by
      refine hdet u hu.1 v hv fun i ↦ ?_
      have hpos : posSupp f u = posSupp f v := congr_arg Prod.fst hu.2
      have hneg : posSupp g u = posSupp g v := congr_arg Prod.snd hu.2
      constructor
      · have := Finset.ext_iff.mp hpos i
        simpa [mem_posSupp] using this
      · have := Finset.ext_iff.mp hneg i
        simpa [mem_posSupp, g] using this
    rw [← hlab]
    exact Finset.mem_image.mpr ⟨⟨sig v, hp⟩, Finset.mem_attach _ _, rfl⟩
  · have hpos_le : 𝒜pos.card ≤ (d + 2) * (q + 1) ^ (d + 1) := posSupp_family_card_le f hf
    have hneg_le : 𝒜neg.card ≤ (d + 2) * (q + 1) ^ (d + 1) := posSupp_family_card_le g hg
    calc F.card
        ≤ P.attach.card := Finset.card_image_le
      _ = P.card := Finset.card_attach
      _ ≤ (𝒜pos ×ˢ 𝒜neg).card := Finset.card_filter_le _ _
      _ = 𝒜pos.card * 𝒜neg.card := Finset.card_product _ _
      _ ≤ ((d + 2) * (q + 1) ^ (d + 1)) * ((d + 2) * (q + 1) ^ (d + 1)) :=
          Nat.mul_le_mul hpos_le hneg_le
      _ = ((d + 2) * (q + 1) ^ (d + 1)) ^ 2 := (sq _).symm

/-- Lemma 2.2 (Fractional-part tests): the number of labels determined by `t` comparisons
`Int.fract (f i v) < g i v` with `f i, g i` affine and `|f i v| ≤ B` on `S` is at most
`((d + 2) * (2 * t * (2 * B + 1) + 1) ^ (d + 1)) ^ 2`. -/
theorem fractional_part_tests_card_le {d t B : ℕ} {α : Type*}
    (f g : Fin t → (Fin d → ℝ) → ℝ)
    (hf : ∀ i, IsAffine (f i)) (hg : ∀ i, IsAffine (g i))
    (S : Set (Fin d → ℝ)) (hB : ∀ v ∈ S, ∀ i, |f i v| ≤ B)
    (label : (Fin d → ℝ) → α)
    (hdet : ∀ u ∈ S, ∀ v ∈ S,
      (∀ i, Int.fract (f i u) < g i u ↔ Int.fract (f i v) < g i v) →
      label u = label v) :
    ∃ F : Finset α, (∀ v ∈ S, label v ∈ F) ∧
      F.card ≤ ((d + 2) * (2 * t * (2 * B + 1) + 1) ^ (d + 1)) ^ 2 := by
  let e : (Fin 2 × Fin t) × Fin (2 * B + 1) ≃ Fin (2 * t * (2 * B + 1)) :=
    (finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv
  let kVal : Fin (2 * B + 1) → ℤ := fun j ↦ (j.val : ℤ) - (B : ℤ)
  let h : Fin (2 * t * (2 * B + 1)) → (Fin d → ℝ) → ℝ := fun idx v ↦
    match e.symm idx with
    | ((b, i), j) =>
      if b.val = 0 then f i v - (kVal j : ℝ)
      else f i v - g i v - (kVal j : ℝ)
  have hh : ∀ idx, IsAffine (h idx) := by
    intro idx
    rcases heq : e.symm idx with ⟨⟨b, i⟩, j⟩
    have hfun : h idx = if b.val = 0 then (fun v ↦ f i v - (kVal j : ℝ))
        else (fun v ↦ f i v - g i v - (kVal j : ℝ)) := by
      funext v
      simp only [h, heq]
      split_ifs <;> rfl
    rw [hfun]
    split_ifs
    · exact isAffine_sub_const (hf i) _
    · exact isAffine_sub_const (isAffine_sub (hf i) (hg i)) _
  refine affine_sign_patterns_card_le h hh S label ?_
  intro u hu v hv hsign
  refine hdet u hu v hv fun i ↦ ?_
  have hk_range : ∀ x : ℝ, |x| ≤ B → ∃ j : Fin (2 * B + 1), kVal j = ⌊x⌋ := by
    intro x hx
    rw [abs_le] at hx
    have hlo : -(B : ℤ) ≤ ⌊x⌋ := by
      rw [Int.le_floor]
      exact_mod_cast hx.1
    have hhi : ⌊x⌋ ≤ (B : ℤ) := by
      have h1 : (⌊x⌋ : ℝ) ≤ (B : ℝ) := (Int.floor_le x).trans hx.2
      exact_mod_cast h1
    refine ⟨⟨(⌊x⌋ + (B : ℤ)).toNat, by omega⟩, ?_⟩
    simp only [kVal]
    omega
  have hsign0 : ∀ j : Fin (2 * B + 1),
      f i u - (kVal j : ℝ) < 0 ↔ f i v - (kVal j : ℝ) < 0 := by
    intro j
    have hs := (hsign (e ((⟨0, by decide⟩, i), j))).2
    simpa [h] using hs
  have hsign1 : ∀ j : Fin (2 * B + 1),
      f i u - g i u - (kVal j : ℝ) < 0 ↔ f i v - g i v - (kVal j : ℝ) < 0 := by
    intro j
    have hs := (hsign (e ((⟨1, by decide⟩, i), j))).2
    simpa [h] using hs
  obtain ⟨ju, hju⟩ := hk_range (f i u) (hB u hu i)
  obtain ⟨jv, hjv⟩ := hk_range (f i v) (hB v hv i)
  have hfloor_eq : ⌊f i u⌋ = ⌊f i v⌋ := by
    apply le_antisymm
    · rw [Int.le_floor, ← hju]
      have hnu : ¬ (f i u - (kVal ju : ℝ) < 0) := by
        rw [hju]
        linarith [Int.floor_le (f i u)]
      have hnv : ¬ (f i v - (kVal ju : ℝ) < 0) := mt (hsign0 ju).mpr hnu
      linarith
    · rw [Int.le_floor, ← hjv]
      have hnv : ¬ (f i v - (kVal jv : ℝ) < 0) := by
        rw [hjv]
        linarith [Int.floor_le (f i v)]
      have hnu : ¬ (f i u - (kVal jv : ℝ) < 0) := mt (hsign0 jv).mp hnv
      linarith
  have h1 := hsign1 ju
  rw [Int.fract, Int.fract, ← hfloor_eq, ← hju]
  constructor <;> intro hlt
  · have : f i u - g i u - (kVal ju : ℝ) < 0 := by linarith
    have := h1.mp this
    linarith
  · have : f i v - g i v - (kVal ju : ℝ) < 0 := by linarith
    have := h1.mpr this
    linarith

private def rotEquiv {m : ℕ} (hm : 0 < m) (r : Fin m) : Fin m ≃ Fin m where
  toFun i := ⟨(i.val + r.val) % m, Nat.mod_lt _ hm⟩
  invFun j := ⟨(j.val + (m - r.val)) % m, Nat.mod_lt _ hm⟩
  left_inv i := by
    ext
    dsimp only
    have hi := i.isLt
    have hr := r.isLt
    rw [Nat.mod_add_mod]
    have heq : i.val + r.val + (m - r.val) = i.val + m := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  right_inv j := by
    ext
    dsimp only
    have hj := j.isLt
    have hr := r.isLt
    rw [Nat.mod_add_mod]
    have heq : j.val + (m - r.val) + r.val = j.val + m := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

/-- Lemma 2.3 (Common hitting word with rotations): for fixed `b ≥ 2` and a polynomially
bounded sequence of families `G m` of nonempty subsets of `Fin b` at each coordinate `Fin m`,
there exists `m ≥ 2` and a word `w : Fin m → Fin b` such that every cyclic rotation of `w`
hits every `M ∈ G m`. -/
theorem exists_hitting_word_rotations {b : ℕ} (hb : 2 ≤ b) (A B : ℕ)
    (G : ∀ m : ℕ, Finset (Fin m → Finset (Fin b)))
    (hne : ∀ m (M : Fin m → Finset (Fin b)), M ∈ G m → ∀ i, (M i).Nonempty)
    (hcard : ∀ m ≥ 1, (G m).card ≤ A * m ^ B) :
    ∃ (m : ℕ) (hm : 2 ≤ m) (w : Fin m → Fin b),
      ∀ (r : Fin m) (M : Fin m → Finset (Fin b)), M ∈ G m →
        ∃ i : Fin m, w ⟨(i.val + r.val) % m, Nat.mod_lt _ (by omega)⟩ ∈ M i := by
  classical
  let r : ℝ := ((b - 1 : ℕ) : ℝ) / (b : ℝ)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt_one : r < 1 := by
    dsimp only [r]
    rw [div_lt_one hb_pos]
    have : b - 1 < b := by omega
    exact_mod_cast this
  have htend : Tendsto (fun m : ℕ ↦ (A : ℝ) * ((m : ℝ) ^ (B + 1) * r ^ m)) atTop (nhds 0) := by
    simpa [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one (B + 1) hr_nonneg hr_lt_one).const_mul (A : ℝ)
  have hev : ∀ᶠ m : ℕ in atTop, (A : ℝ) * ((m : ℝ) ^ (B + 1) * r ^ m) < 1 :=
    htend.eventually (gt_mem_nhds zero_lt_one)
  rcases Filter.eventually_atTop.mp hev with ⟨M₀, hM₀⟩
  let m : ℕ := max M₀ 2
  have hm : 2 ≤ m := le_max_right M₀ 2
  have hm_pos : 0 < m := by omega
  have hreal_lt : (A : ℝ) * ((m : ℝ) ^ (B + 1) * r ^ m) < 1 := hM₀ m (le_max_left M₀ 2)
  have hnat_lt : A * m ^ (B + 1) * (b - 1) ^ m < b ^ m := by
    have hbp : (0 : ℝ) < (b : ℝ) ^ m := pow_pos hb_pos m
    have hmul : (A : ℝ) * ((m : ℝ) ^ (B + 1) * (((b - 1 : ℕ) : ℝ) ^ m / (b : ℝ) ^ m)) < 1 := by
      simpa [r, div_pow] using hreal_lt
    have h2 : (A : ℝ) * (m : ℝ) ^ (B + 1) * ((b - 1 : ℕ) : ℝ) ^ m < (b : ℝ) ^ m := by
      have := (mul_lt_mul_of_pos_right hmul hbp)
      field_simp [hbp.ne'] at this
      linarith
    exact_mod_cast h2
  let bad (M : Fin m → Finset (Fin b)) (rot : Fin m) : Finset (Fin m → Fin b) :=
    Finset.univ.filter (fun w ↦ ∀ i : Fin m, w (rotEquiv hm_pos rot i) ∉ M i)
  have hbad_card : ∀ M ∈ G m, ∀ rot : Fin m, (bad M rot).card ≤ (b - 1) ^ m := by
    intro M hM rot
    have hmap : (bad M rot).card = (Fintype.piFinset (fun i : Fin m ↦ (M i)ᶜ)).card := by
      refine Finset.card_bij (fun w _ ↦ fun i ↦ w (rotEquiv hm_pos rot i)) ?_ ?_ ?_
      · intro w hw
        rw [Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_compl]
        exact (Finset.mem_filter.mp hw).2 i
      · intro w₁ _ w₂ _ heq
        funext j
        have h := congr_fun heq ((rotEquiv hm_pos rot).symm j)
        simpa using h
      · intro w' hw'
        refine ⟨fun j ↦ w' ((rotEquiv hm_pos rot).symm j), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun i ↦ ?_⟩
          dsimp only
          rw [Equiv.symm_apply_apply]
          exact Finset.mem_compl.mp ((Fintype.mem_piFinset.mp hw') i)
        · funext i
          simp
    rw [hmap, Fintype.card_piFinset]
    calc ∏ i : Fin m, ((M i)ᶜ).card
        ≤ ∏ _i : Fin m, (b - 1) := by
          refine Finset.prod_le_prod fun i _ ↦ ?_
          rw [Finset.card_compl, Fintype.card_fin]
          have hpos_i : 1 ≤ (M i).card := Finset.card_pos.mpr (hne m M hM i)
          omega
      _ = (b - 1) ^ m := by simp
  let allBad : Finset (Fin m → Fin b) :=
    Finset.univ.biUnion (fun rot : Fin m ↦ (G m).biUnion (fun M ↦ bad M rot))
  have hallBad_lt : allBad.card < (Finset.univ : Finset (Fin m → Fin b)).card := by
    have huniv : (Finset.univ : Finset (Fin m → Fin b)).card = b ^ m := by
      simp
    rw [huniv]
    have hle : allBad.card ≤ A * m ^ (B + 1) * (b - 1) ^ m := by
      calc allBad.card
          ≤ ∑ rot : Fin m, ((G m).biUnion (fun M ↦ bad M rot)).card := Finset.card_biUnion_le
        _ ≤ ∑ rot : Fin m, ∑ M ∈ G m, (bad M rot).card :=
            Finset.sum_le_sum fun rot _ ↦ Finset.card_biUnion_le
        _ ≤ ∑ _rot : Fin m, ∑ _M ∈ G m, (b - 1) ^ m := by
            refine Finset.sum_le_sum fun rot _ ↦ Finset.sum_le_sum fun M hM ↦ ?_
            exact hbad_card M hM rot
        _ = m * ((G m).card * (b - 1) ^ m) := by
            simp [Finset.sum_const, smul_eq_mul]
        _ ≤ m * ((A * m ^ B) * (b - 1) ^ m) := by
            gcongr
            exact hcard m (by omega)
        _ = A * m ^ (B + 1) * (b - 1) ^ m := by ring
    exact lt_of_le_of_lt hle hnat_lt
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hallBad_lt
  refine ⟨m, hm, w, fun rot M hM ↦ ?_⟩
  by_contra hnone
  push Not at hnone
  apply hw
  refine Finset.mem_biUnion.mpr ⟨rot, Finset.mem_univ _, ?_⟩
  refine Finset.mem_biUnion.mpr ⟨M, hM, ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnone⟩

end Erdos156Patterns

namespace Erdos156Seed

/- ### Local interfaces matching Section 2 (Finite Pattern Selection) -/

/-- An affine real-valued function on `ℝ^d`. -/
def IsAffine {d : ℕ} (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∃ (c : ℝ) (a : Fin d → ℝ), ∀ v, f v = c + ∑ j, a j * v j

/-- Lemma 2.2 interface: upper bound on distinct fractional-part comparison patterns. -/
def FracPartBoundProp : Prop :=
  ∀ {d t B : ℕ} (f g : Fin t → (Fin d → ℝ) → ℝ) (S : Set (Fin d → ℝ)),
    (∀ i, IsAffine (f i)) →
    (∀ i, IsAffine (g i)) →
    (∀ v ∈ S, ∀ i, |f i v| ≤ (B : ℝ)) →
    (Set.image (fun v (i : Fin t) =>
      open scoped Classical in decide (Int.fract (f i v) < g i v)) S).ncard ≤
      ((d + 2) * (2 * t * (2 * B + 1) + 1) ^ (d + 1)) ^ 2

/-- Lemma 2.3 interface: existence of a common hitting word for polynomially many matrices. -/
def HittingWordProp : Prop :=
  ∀ {b A B : ℕ}, 2 ≤ b →
    ∀ (𝒢 : ∀ m : ℕ, Finset (Fin m → Finset (Fin b))),
      (∀ m, ∀ G ∈ 𝒢 m, ∀ i : Fin m, (G i).Nonempty) →
      (∀ m, (𝒢 m).card ≤ A * m ^ B) →
      ∃ M₀ : ℕ, ∀ m ≥ M₀, ∃ w : Fin m → Fin b,
        ∀ G ∈ 𝒢 m, ∃ i : Fin m, w i ∈ G i

/- ### Shared arithmetic helpers -/

private lemma two_ne_zero_zmod {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  have hge : 2 ≤ p := hp.two_le
  have hp2 : p = 2 := le_antisymm hle hge
  obtain ⟨k, hk⟩ := hodd
  omega

private lemma sidon_of_sum_and_sq_mod {p a b c d : ℕ} (hp : p.Prime) (hodd : Odd p)
    (ha : a < p) (hc : c < p) (hd : d < p)
    (hsum : a + b = c + d) (hsq : a ^ 2 % p + b ^ 2 % p = c ^ 2 % p + d ^ 2 % p) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have : Fact p.Prime := ⟨hp⟩
  have hsumZ : (a : ZMod p) + (b : ZMod p) = (c : ZMod p) + (d : ZMod p) := by
    simpa [Nat.cast_add] using congrArg (Nat.cast : ℕ → ZMod p) hsum
  have hsqZ : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 = (c : ZMod p) ^ 2 + (d : ZMod p) ^ 2 := by
    have h1 : ((a ^ 2 % p + b ^ 2 % p : ℕ) : ZMod p) =
        ((c ^ 2 % p + d ^ 2 % p : ℕ) : ZMod p) := congrArg (Nat.cast : ℕ → ZMod p) hsq
    simp only [Nat.cast_add, ZMod.natCast_mod, Nat.cast_pow] at h1
    exact h1
  have hprod : (2 : ZMod p) * ((a : ZMod p) - c) * ((a : ZMod p) - d) = 0 := by
    have h2ab : (2 : ZMod p) * a * b = 2 * c * d := by
      have hsqsum : ((a : ZMod p) + b) ^ 2 = ((c : ZMod p) + d) ^ 2 := by rw [hsumZ]
      linear_combination hsqsum - hsqZ
    linear_combination 2 * (a : ZMod p) * hsumZ - h2ab
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp hodd
  have hfac : ((a : ZMod p) - c) * ((a : ZMod p) - d) = 0 := by
    have : (2 : ZMod p) * (((a : ZMod p) - c) * ((a : ZMod p) - d)) = 0 := by
      linear_combination hprod
    exact (mul_eq_zero.mp this).resolve_left h2
  rcases mul_eq_zero.mp hfac with hac | had
  · have hacz : (a : ZMod p) = (c : ZMod p) := sub_eq_zero.mp hac
    have ha_eq : a = c := by
      have := congrArg ZMod.val hacz
      rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hc] at this
    exact Or.inl ⟨ha_eq, by omega⟩
  · have hadz : (a : ZMod p) = (d : ZMod p) := sub_eq_zero.mp had
    have ha_eq : a = d := by
      have := congrArg ZMod.val hadz
      rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hd] at this
    exact Or.inr ⟨ha_eq, by omega⟩

/- ### Section 3: The quadratic seed and exact differences -/

/-- Modulus scale `Q p = 2 p^2`. -/
def Q (p : ℕ) : ℕ := 2 * p ^ 2

/-- Quadratic seed map `cp p t = t + 2 p (t^2 mod p)`. -/
def cp (p t : ℕ) : ℕ := t + 2 * p * (t ^ 2 % p)

/-- The quadratic Sidon seed `Cp p = {cp p t | 0 ≤ t < p}`. -/
def Cp (p : ℕ) : Finset ℕ := (Finset.range p).image (cp p)

theorem cp_lt_Q {p t : ℕ} (ht : t < p) : cp p t < Q p := by
  have hp : 0 < p := Nat.pos_of_ne_zero (by omega)
  have hmod : t ^ 2 % p < p := Nat.mod_lt (t ^ 2) hp
  unfold cp Q
  nlinarith

theorem quadraticSeed_isSidon {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    IsSidon (Cp p : Set ℕ) := by
  intro x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ heq
  simp only [Finset.mem_coe, Cp, Finset.mem_image, Finset.mem_range] at hx₁ hy₁ hx₂ hy₂
  obtain ⟨t₁, ht₁, rfl⟩ := hx₁
  obtain ⟨s₁, hs₁, rfl⟩ := hy₁
  obtain ⟨t₂, ht₂, rfl⟩ := hx₂
  obtain ⟨s₂, hs₂, rfl⟩ := hy₂
  have heq' : (t₁ + t₂) + (2 * p) * (t₁ ^ 2 % p + t₂ ^ 2 % p) =
      (s₁ + s₂) + (2 * p) * (s₁ ^ 2 % p + s₂ ^ 2 % p) := by
    unfold cp at heq; linarith
  have hmod := congrArg (· % (2 * p)) heq'
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega : t₁ + t₂ < 2 * p),
    Nat.mod_eq_of_lt (by omega : s₁ + s₂ < 2 * p)] at hmod
  have hsq : t₁ ^ 2 % p + t₂ ^ 2 % p = s₁ ^ 2 % p + s₂ ^ 2 % p := by
    have h2p : 0 < 2 * p := by have := hp.pos; omega
    have hmul : (2 * p) * (t₁ ^ 2 % p + t₂ ^ 2 % p) =
        (2 * p) * (s₁ ^ 2 % p + s₂ ^ 2 % p) := by omega
    exact Nat.eq_of_mul_eq_mul_left h2p hmul
  rcases sidon_of_sum_and_sq_mod hp hodd ht₁ hs₁ hs₂ hmod hsq with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- Lemma 3.2 (Exact lift with two carries). -/
theorem quadratic_exact_lift {p d H : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hd1 : 1 ≤ d) (hdp : d < p) (hH1 : 1 ≤ H) (hHp : H < p) :
    let t : ℕ := (((H + d ^ 2 : ZMod p) * (2 * d : ZMod p)⁻¹).val)
    let σ : ℕ := if t < d then 1 else 0
    let u : ℕ := t + p * σ - d
    let ε : ℕ := if t ^ 2 % p < H then 1 else 0
    t < p ∧ u < p ∧
      (cp p t : ℤ) - (cp p u : ℤ) =
        (d : ℤ) - (p : ℤ) * (σ : ℤ) + 2 * (p : ℤ) * (H : ℤ) -
          (ε : ℤ) * (Q p : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  have _ := hH1
  intro t σ u ε
  have ht : t < p := ZMod.val_lt _
  have hu : u < p := by
    dsimp only [u, σ]
    split_ifs <;> omega
  have htu_int : (t : ℤ) - (u : ℤ) = (d : ℤ) - (p : ℤ) * (σ : ℤ) := by
    dsimp only [u, σ]
    split_ifs <;> omega
  have h2d_ne : (2 * d : ZMod p) ≠ 0 := by
    have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp hodd
    have hd_ne : (d : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ d := (ZMod.natCast_eq_zero_iff d p).mp h0
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    exact mul_ne_zero h2 hd_ne
  have ht_zmod : (t : ZMod p) = ((H : ZMod p) + (d : ZMod p) ^ 2) * (2 * (d : ZMod p))⁻¹ := by
    dsimp only [t]
    rw [ZMod.natCast_zmod_val]
  have h2dt : (2 * (d : ZMod p)) * (t : ZMod p) = (H : ZMod p) + (d : ZMod p) ^ 2 := by
    rw [ht_zmod, mul_comm, mul_assoc, inv_mul_cancel₀ h2d_ne, mul_one]
  have hu_add : u + d = t + p * σ := by
    dsimp only [u, σ]
    split_ifs <;> omega
  have hu_zmod : (u : ZMod p) = (t : ZMod p) - (d : ZMod p) := by
    have h1 : ((u + d : ℕ) : ZMod p) = ((t + p * σ : ℕ) : ZMod p) :=
      congrArg (Nat.cast : ℕ → ZMod p) hu_add
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero] at h1
    linear_combination h1
  have hsq_zmod : (t : ZMod p) ^ 2 = (u : ZMod p) ^ 2 + (H : ZMod p) := by
    rw [hu_zmod]
    linear_combination h2dt
  have hmod_eq : t ^ 2 % p = (u ^ 2 % p + H) % p := by
    have h1 : ((t ^ 2 % p : ℕ) : ZMod p) = ((u ^ 2 % p + H : ℕ) : ZMod p) := by
      simp only [Nat.cast_add, ZMod.natCast_mod, Nat.cast_pow]
      exact hsq_zmod
    have h2 := congrArg ZMod.val h1
    rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.pos), ZMod.val_natCast] at h2
    exact h2
  have hu2_lt : u ^ 2 % p < p := Nat.mod_lt _ hp.pos
  have hsq_diff :
      ((t ^ 2 % p : ℕ) : ℤ) - ((u ^ 2 % p : ℕ) : ℤ) =
        (H : ℤ) - (ε : ℤ) * (p : ℤ) := by
    by_cases hsum : u ^ 2 % p + H < p
    · have ht2 : t ^ 2 % p = u ^ 2 % p + H := by
        rw [hmod_eq, Nat.mod_eq_of_lt hsum]
      have hε : ε = 0 := ite_eq_right (by omega)
      rw [hε, ht2]; push_cast; ring
    · have hsum_lt : u ^ 2 % p + H - p < p := by omega
      have ht2 : t ^ 2 % p = u ^ 2 % p + H - p := by
        rw [hmod_eq, Nat.mod_eq_sub_mod (by omega : p ≤ u ^ 2 % p + H),
          Nat.mod_eq_of_lt hsum_lt]
      have hε : ε = 1 := ite_eq_left (by omega)
      rw [hε, ht2]
      have hsub : ((u ^ 2 % p + H - p : ℕ) : ℤ) =
          ((u ^ 2 % p : ℕ) : ℤ) + (H : ℤ) - (p : ℤ) := by omega
      rw [hsub]
      push_cast
      ring
  refine ⟨ht, hu, ?_⟩
  have hcp_t : (cp p t : ℤ) = (t : ℤ) + 2 * (p : ℤ) * ((t ^ 2 % p : ℕ) : ℤ) := by
    unfold cp; simp [Nat.cast_add, Nat.cast_mul]
  have hcp_u : (cp p u : ℤ) = (u : ℤ) + 2 * (p : ℤ) * ((u ^ 2 % p : ℕ) : ℤ) := by
    unfold cp; simp [Nat.cast_add, Nat.cast_mul]
  have hQ : (Q p : ℤ) = 2 * (p : ℤ) ^ 2 := by unfold Q; push_cast; ring
  rw [hcp_t, hcp_u, hQ]
  linear_combination htu_int + 2 * (p : ℤ) * hsq_diff

/-- Equation (3.3): shifted version of Lemma 3.2. -/
theorem quadratic_exact_lift_shift {p d H τ k : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hd1 : 1 ≤ d) (hdp : d < p) (hH1 : 1 ≤ H) (hHp : H < p) :
    let t : ℕ := (((H + d ^ 2 : ZMod p) * (2 * d : ZMod p)⁻¹).val)
    let σ : ℕ := if t < d then 1 else 0
    let u : ℕ := t + p * σ - d
    let ε : ℕ := if t ^ 2 % p < H then 1 else 0
    t < p ∧ u < p ∧
      (d : ℤ) + (p : ℤ) * (τ : ℤ) + 2 * (p : ℤ) * ((H : ℤ) + (k : ℤ)) =
        (cp p t : ℤ) - (cp p u : ℤ) + (p : ℤ) * (2 * (k : ℤ) + (τ : ℤ) + (σ : ℤ)) +
          (ε : ℤ) * (Q p : ℤ) := by
  intro t σ u ε
  obtain ⟨ht, hu, hlift⟩ := quadratic_exact_lift hp hodd hd1 hdp hH1 hHp
  refine ⟨ht, hu, ?_⟩
  linear_combination -hlift

/- ### Section 4: Separated covering alphabets -/

/-- A covering alphabet (Definition 4.1). -/
structure CoverAlphabet where
  b : ℕ
  hb : 2 ≤ b
  M : ℕ
  δ : Fin b → ℕ
  ε : Fin b → ℕ
  hδ_le : ∀ ℓ, δ ℓ ≤ M
  hε_le : ∀ ℓ, ε ℓ ≤ 1
  delta_sidon : ∀ i j k l : Fin b,
    δ i + δ j = δ k + δ l → (i = k ∧ j = l) ∨ (i = l ∧ j = k)
  covers : ∀ (p : ℕ), p.Prime → Odd p → ∀ (y : ℕ),
    2 * p * (M + 2) ≤ y → y < 2 * p * (p - 1) → ¬ p ∣ y →
    ∃ (ℓ : Fin b) (t u : ℕ), t < p ∧ u < p ∧
      (y : ℤ) = (cp p t : ℤ) - (cp p u : ℤ) + (p : ℤ) * δ ℓ + (ε ℓ : ℤ) * Q p

private lemma fract_int_div_eq_zmod_val_div {p : ℕ} (hp : 0 < p) (a : ℤ) :
    Int.fract ((a : ℝ) / (p : ℝ)) = (((a : ZMod p).val : ℕ) : ℝ) / (p : ℝ) := by
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hpZ : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp
  set r : ℤ := a % (p : ℤ)
  set q : ℤ := a / (p : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg a (ne_of_gt hpZ)
  have hrp : r < (p : ℤ) := Int.emod_lt_of_pos a hpZ
  have hdiv : a = (p : ℤ) * q + r := (Int.mul_ediv_add_emod a (p : ℤ)).symm
  have hreal : (a : ℝ) / (p : ℝ) = (q : ℝ) + (r : ℝ) / (p : ℝ) := by
    have hdivR : (a : ℝ) = (p : ℝ) * (q : ℝ) + (r : ℝ) := by exact_mod_cast hdiv
    rw [hdivR, add_div, mul_div_cancel_left₀ _ (ne_of_gt hpR)]
  have hfract : Int.fract ((a : ℝ) / (p : ℝ)) = (r : ℝ) / (p : ℝ) := by
    rw [hreal, Int.fract_intCast_add, Int.fract_eq_self.mpr]
    constructor
    · exact div_nonneg (by exact_mod_cast hr0) (le_of_lt hpR)
    · rw [div_lt_one hpR]; exact_mod_cast hrp
  rw [hfract]
  have hr_nat : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
  have hr_lt : r.toNat < p := by omega
  have hz : (a : ZMod p) = (r.toNat : ZMod p) := by
    calc (a : ZMod p) = (((p : ℤ) * q + r : ℤ) : ZMod p) := by rw [← hdiv]
      _ = (r : ZMod p) := by
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
          zero_add]
      _ = ((r.toNat : ℤ) : ZMod p) := by rw [hr_nat]
      _ = (r.toNat : ZMod p) := by rw [Int.cast_natCast]
  have hval : (a : ZMod p).val = r.toNat := by
    rw [hz, ZMod.val_natCast_of_lt hr_lt]
  rw [hval]
  congr 1
  exact_mod_cast hr_nat.symm

private def seqA (m : ℕ) (i : Fin m) : ℕ := i.val + 2 * m * i.val ^ 2

private lemma seqA_sidon {m : ℕ} {i j k l : Fin m}
    (heq : seqA m i + seqA m j = seqA m k + seqA m l) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by have := i.isLt; omega)
  have heq' : (i.val + j.val) + (2 * m) * (i.val ^ 2 + j.val ^ 2) =
      (k.val + l.val) + (2 * m) * (k.val ^ 2 + l.val ^ 2) := by
    unfold seqA at heq; linarith
  have hmod := congrArg (· % (2 * m)) heq'
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by have := i.isLt; have := j.isLt; omega),
    Nat.mod_eq_of_lt (by have := k.isLt; have := l.isLt; omega)] at hmod
  have hsq : i.val ^ 2 + j.val ^ 2 = k.val ^ 2 + l.val ^ 2 := by
    have hmul : (2 * m) * (i.val ^ 2 + j.val ^ 2) = (2 * m) * (k.val ^ 2 + l.val ^ 2) := by
      omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  have hprod : ((i.val : ℤ) - k.val) * ((i.val : ℤ) - l.val) = 0 := by
    have hsumZ : (i.val : ℤ) + j.val = k.val + l.val := by exact_mod_cast hmod
    have hsqZ : (i.val : ℤ) ^ 2 + j.val ^ 2 = k.val ^ 2 + l.val ^ 2 := by exact_mod_cast hsq
    nlinarith
  rcases mul_eq_zero.mp hprod with hik | hil
  · have h1 : i = k := Fin.ext (by omega)
    have h2 : j = l := Fin.ext (by omega)
    exact Or.inl ⟨h1, h2⟩
  · have h1 : i = l := Fin.ext (by omega)
    have h2 : j = k := Fin.ext (by omega)
    exact Or.inr ⟨h1, h2⟩

private lemma seqA_le {m : ℕ} (i : Fin m) : seqA m i ≤ 3 * m ^ 3 := by
  have hi : i.val < m := i.isLt
  unfold seqA
  have h1 : i.val ≤ m ^ 3 := le_trans (le_of_lt hi) (Nat.le_self_pow (by norm_num) m)
  have h2 : i.val ^ 2 ≤ m ^ 2 := by nlinarith
  have h3 : 2 * m * i.val ^ 2 ≤ 2 * m * m ^ 2 := Nat.mul_le_mul_left (2 * m) h2
  nlinarith

private def coverTestF (lam m : ℕ) (idx : Fin (2 * m)) (v : Fin 8 → ℝ) : ℝ :=
  if h : idx.val < m then
    let ki : ℝ := ((lam * seqA m ⟨idx.val, h⟩ : ℕ) : ℝ)
    v 0 - ki * v 1
  else
    let ki : ℝ := ((lam * seqA m ⟨idx.val - m, by omega⟩ : ℕ) : ℝ)
    v 3 + ki * v 4 + ki ^ 2 * v 5

private def coverTestG (lam m : ℕ) (idx : Fin (2 * m)) (v : Fin 8 → ℝ) : ℝ :=
  if h : idx.val < m then
    v 2
  else
    let ki : ℝ := ((lam * seqA m ⟨idx.val - m, by omega⟩ : ℕ) : ℝ)
    v 6 - ki * v 7

private lemma coverTestF_isAffine (lam m : ℕ) (idx : Fin (2 * m)) :
    IsAffine (coverTestF lam m idx) := by
  unfold coverTestF
  split_ifs with h
  · set ki : ℝ := ((lam * seqA m ⟨idx.val, h⟩ : ℕ) : ℝ)
    refine ⟨0, ![1, -ki, 0, 0, 0, 0, 0, 0], fun v => ?_⟩
    simp [Fin.sum_univ_eight]
    ring
  · set ki : ℝ := ((lam * seqA m ⟨idx.val - m, by omega⟩ : ℕ) : ℝ)
    refine ⟨0, ![0, 0, 0, 1, ki, ki ^ 2, 0, 0], fun v => ?_⟩
    simp [Fin.sum_univ_eight]

private lemma coverTestG_isAffine (lam m : ℕ) (idx : Fin (2 * m)) :
    IsAffine (coverTestG lam m idx) := by
  unfold coverTestG
  split_ifs with h
  · refine ⟨0, ![0, 0, 1, 0, 0, 0, 0, 0], fun v => ?_⟩
    simp [Fin.sum_univ_eight]
  · set ki : ℝ := ((lam * seqA m ⟨idx.val - m, by omega⟩ : ℕ) : ℝ)
    refine ⟨0, ![0, 0, 0, 0, 0, 0, 1, -ki], fun v => ?_⟩
    simp [Fin.sum_univ_eight]
    ring

private lemma coverTestF_abs_le {lam m : ℕ} (hlam : 1 ≤ lam) (hm : 1 ≤ m)
    (idx : Fin (2 * m)) {v : Fin 8 → ℝ} (hv : ∀ j, 0 ≤ v j ∧ v j ≤ 1) :
    |coverTestF lam m idx v| ≤ ((16 * lam ^ 2 * m ^ 6 : ℕ) : ℝ) := by
  have h1 : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm3 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ hm1
  have hlm : (1 : ℝ) ≤ (lam : ℝ) * (m : ℝ) ^ 3 := by nlinarith
  have hrhs : ((16 * lam ^ 2 * m ^ 6 : ℕ) : ℝ) = 16 * (lam : ℝ) ^ 2 * (m : ℝ) ^ 6 := by
    push_cast; ring
  rw [hrhs]
  unfold coverTestF
  split_ifs with h
  · set i : Fin m := ⟨idx.val, h⟩
    have hki_nat : lam * seqA m i ≤ 3 * lam * m ^ 3 := by
      have := seqA_le i
      nlinarith
    have hki : ((lam * seqA m i : ℕ) : ℝ) ≤ 3 * (lam : ℝ) * (m : ℝ) ^ 3 := by
      exact_mod_cast hki_nat
    have hki0 : (0 : ℝ) ≤ ((lam * seqA m i : ℕ) : ℝ) := Nat.cast_nonneg _
    have habs : |v 0 - ((lam * seqA m i : ℕ) : ℝ) * v 1| ≤
        |v 0| + |((lam * seqA m i : ℕ) : ℝ) * v 1| := abs_sub _ _
    rw [abs_of_nonneg (hv 0).1, abs_mul, abs_of_nonneg hki0, abs_of_nonneg (hv 1).1] at habs
    have hbound : v 0 + ((lam * seqA m i : ℕ) : ℝ) * v 1 ≤
        1 + 3 * (lam : ℝ) * (m : ℝ) ^ 3 := by
      nlinarith [(hv 0).2, (hv 1).2]
    nlinarith
  · set i : Fin m := ⟨idx.val - m, by omega⟩
    have hki_nat : lam * seqA m i ≤ 3 * lam * m ^ 3 := by
      have := seqA_le i
      nlinarith
    have hki : ((lam * seqA m i : ℕ) : ℝ) ≤ 3 * (lam : ℝ) * (m : ℝ) ^ 3 := by
      exact_mod_cast hki_nat
    have hki0 : (0 : ℝ) ≤ ((lam * seqA m i : ℕ) : ℝ) := Nat.cast_nonneg _
    have hnonneg : 0 ≤ v 3 + ((lam * seqA m i : ℕ) : ℝ) * v 4 +
        ((lam * seqA m i : ℕ) : ℝ) ^ 2 * v 5 := by
      nlinarith [(hv 3).1, (hv 4).1, (hv 5).1]
    rw [abs_of_nonneg hnonneg]
    have hsq : ((lam * seqA m i : ℕ) : ℝ) ^ 2 ≤ (3 * (lam : ℝ) * (m : ℝ) ^ 3) ^ 2 := by
      nlinarith
    have hbound : v 3 + ((lam * seqA m i : ℕ) : ℝ) * v 4 +
        ((lam * seqA m i : ℕ) : ℝ) ^ 2 * v 5 ≤
        1 + 3 * (lam : ℝ) * (m : ℝ) ^ 3 + (3 * (lam : ℝ) * (m : ℝ) ^ 3) ^ 2 := by
      nlinarith [(hv 3).2, (hv 4).2, (hv 5).2]
    nlinarith

private def matOfPattern (m : ℕ) (τ : Fin 2) (pat : Fin (2 * m) → Bool) :
    Fin m → Finset (Fin 6) :=
  fun i =>
    let σ : ℕ := if pat ⟨i.val, by omega⟩ then 1 else 0
    let ε : ℕ := if pat ⟨m + i.val, by omega⟩ then 1 else 0
    let s : ℕ := τ.val + σ
    {⟨2 * s + ε, by
      have hσ : σ ≤ 1 := by dsimp [σ]; split_ifs <;> omega
      have hε : ε ≤ 1 := by dsimp [ε]; split_ifs <;> omega
      have hτ : τ.val ≤ 1 := by have := τ.isLt; omega
      dsimp [s]; omega⟩}

private lemma poly_bound_cover {lam m : ℕ} (hlam : 1 ≤ lam) (hm : 1 ≤ m) :
    2 * ((8 + 2) * (2 * (2 * m) * (2 * (16 * lam ^ 2 * m ^ 6) + 1) + 1) ^ (8 + 1)) ^ 2 ≤
      (200 * (133 * lam ^ 2) ^ 18) * m ^ 126 := by
  have h1 : 1 ≤ lam ^ 2 * m ^ 6 := by
    have : 1 ≤ lam ^ 2 := Nat.one_le_pow 2 lam hlam
    have : 1 ≤ m ^ 6 := Nat.one_le_pow 6 m hm
    nlinarith
  have h2 : 2 * (16 * lam ^ 2 * m ^ 6) + 1 ≤ 33 * lam ^ 2 * m ^ 6 := by nlinarith
  have h3 : 2 * (2 * m) * (2 * (16 * lam ^ 2 * m ^ 6) + 1) + 1 ≤ 133 * lam ^ 2 * m ^ 7 := by
    have h4 : 2 * (2 * m) * (2 * (16 * lam ^ 2 * m ^ 6) + 1) ≤
        2 * (2 * m) * (33 * lam ^ 2 * m ^ 6) := Nat.mul_le_mul_left _ h2
    have h5 : 1 ≤ lam ^ 2 * m ^ 7 := by
      have : 1 ≤ m ^ 7 := Nat.one_le_pow 7 m hm
      have : 1 ≤ lam ^ 2 := Nat.one_le_pow 2 lam hlam
      nlinarith
    have h6 : 2 * (2 * m) * (33 * lam ^ 2 * m ^ 6) = 132 * lam ^ 2 * m ^ 7 := by ring
    linarith
  have hpow : (2 * (2 * m) * (2 * (16 * lam ^ 2 * m ^ 6) + 1) + 1) ^ 9 ≤
      (133 * lam ^ 2 * m ^ 7) ^ 9 := Nat.pow_le_pow_left h3 9
  have hmul : 10 * (2 * (2 * m) * (2 * (16 * lam ^ 2 * m ^ 6) + 1) + 1) ^ 9 ≤
      10 * (133 * lam ^ 2 * m ^ 7) ^ 9 := Nat.mul_le_mul_left 10 hpow
  have hsq : (10 * (2 * (2 * m) * (2 * (16 * lam ^ 2 * m ^ 6) + 1) + 1) ^ 9) ^ 2 ≤
      (10 * (133 * lam ^ 2 * m ^ 7) ^ 9) ^ 2 := Nat.pow_le_pow_left hmul 2
  have hrhs : 2 * (10 * (133 * lam ^ 2 * m ^ 7) ^ 9) ^ 2 =
      (200 * (133 * lam ^ 2) ^ 18) * m ^ 126 := by ring
  change 2 * (10 * (2 * (2 * m) * (2 * (16 * lam ^ 2 * m ^ 6) + 1) + 1) ^ 9) ^ 2 ≤ _
  linarith

/-- Proposition 4.2 (Separated covering alphabets). -/
theorem exists_separated_covering_alphabet
    (hFrac : FracPartBoundProp) (hHit : HittingWordProp) (G : ℕ) :
    ∃ L : CoverAlphabet,
      ∀ i j k l : Fin L.b,
        ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k)) →
        G < Int.natAbs ((L.δ i : ℤ) + L.δ j - L.δ k - L.δ l) := by
  classical
  set lam : ℕ := G + 3
  have hlam : 1 ≤ lam := by omega
  set S : Set (Fin 8 → ℝ) := {v | ∀ j, 0 ≤ v j ∧ v j ≤ 1}
  let patFn : ∀ m : ℕ, (Fin 8 → ℝ) → (Fin (2 * m) → Bool) :=
    fun m v idx => decide (Int.fract (coverTestF lam m idx v) < coverTestG lam m idx v)
  let P : ∀ m : ℕ, Finset (Fin (2 * m) → Bool) :=
    fun m => (Set.image (patFn m) S).toFinset
  let 𝒢 : ∀ m : ℕ, Finset (Fin m → Finset (Fin 6)) :=
    fun m =>
      if m = 0 then ∅
      else ((Finset.univ : Finset (Fin 2)) ×ˢ P m).image (fun x => matOfPattern m x.1 x.2)
  have hne : ∀ m, ∀ mat ∈ 𝒢 m, ∀ i : Fin m, (mat i).Nonempty := by
    intro m mat hmat i
    dsimp only [𝒢] at hmat
    split_ifs at hmat with hm0
    · simp at hmat
    · rw [Finset.mem_image] at hmat
      obtain ⟨⟨τ, pat⟩, _, rfl⟩ := hmat
      exact Finset.singleton_nonempty _
  set A : ℕ := 200 * (133 * lam ^ 2) ^ 18
  have hcard : ∀ m, (𝒢 m).card ≤ A * m ^ 126 := by
    intro m
    dsimp only [𝒢]
    split_ifs with hm0
    · simp
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hP : (P m).card ≤
          ((8 + 2) * (2 * (2 * m) * (2 * (16 * lam ^ 2 * m ^ 6) + 1) + 1) ^ (8 + 1)) ^ 2 := by
        have hnc : (P m).card = (Set.image (patFn m) S).ncard := by
          dsimp only [P]
          rw [Set.ncard_eq_toFinset_card']
        rw [hnc]
        exact hFrac (coverTestF lam m) (coverTestG lam m) S
          (coverTestF_isAffine lam m) (coverTestG_isAffine lam m)
          (fun v hv idx => coverTestF_abs_le hlam hm1 idx hv)
      calc (((Finset.univ : Finset (Fin 2)) ×ˢ P m).image
              (fun x => matOfPattern m x.1 x.2)).card
          ≤ ((Finset.univ : Finset (Fin 2)) ×ˢ P m).card := Finset.card_image_le
        _ = 2 * (P m).card := by rw [Finset.card_product, Finset.card_fin]
        _ ≤ 2 * ((8 + 2) * (2 * (2 * m) * (2 * (16 * lam ^ 2 * m ^ 6) + 1) + 1) ^ (8 + 1)) ^ 2 :=
            Nat.mul_le_mul_left 2 hP
        _ ≤ A * m ^ 126 := poly_bound_cover hlam hm1
  obtain ⟨M₀, hM₀⟩ := hHit (b := 6) (A := A) (B := 126) (by norm_num) 𝒢 hne hcard
  set m : ℕ := max M₀ 2
  have hm2 : 2 ≤ m := le_max_right M₀ 2
  have hm_ge : M₀ ≤ m := le_max_left M₀ 2
  have hm_ne : m ≠ 0 := by omega
  obtain ⟨w, hw⟩ := hM₀ m hm_ge
  let M : ℕ := 6 * lam * m ^ 3 + 2
  let δ : Fin m → ℕ := fun i => 2 * (lam * seqA m i) + (w i).val / 2
  let ε : Fin m → ℕ := fun i => (w i).val % 2
  have hsep : ∀ i j k l : Fin m,
      ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k)) →
      G < Int.natAbs ((δ i : ℤ) + δ j - δ k - δ l) := by
    intro i j k l hne_pair
    have ha_ne : seqA m i + seqA m j ≠ seqA m k + seqA m l := fun h => hne_pair (seqA_sidon h)
    set da : ℤ := (seqA m i : ℤ) + seqA m j - seqA m k - seqA m l
    set ds : ℤ := ((w i).val / 2 : ℕ) + ((w j).val / 2 : ℕ) -
      ((w k).val / 2 : ℕ) - ((w l).val / 2 : ℕ)
    have hda_ne : da ≠ 0 := by omega
    have hda_abs : 1 ≤ |da| := by
      rcases lt_or_gt_of_ne hda_ne with h | h
      · rw [abs_of_neg h]; omega
      · rw [abs_of_pos h]; omega
    have hds_abs : |ds| ≤ 4 := by
      have hwi : (w i).val / 2 ≤ 2 := by have := (w i).isLt; omega
      have hwj : (w j).val / 2 ≤ 2 := by have := (w j).isLt; omega
      have hwk : (w k).val / 2 ≤ 2 := by have := (w k).isLt; omega
      have hwl : (w l).val / 2 ≤ 2 := by have := (w l).isLt; omega
      rw [abs_le]; constructor <;> omega
    have hdiff : (δ i : ℤ) + δ j - δ k - δ l = 2 * (lam : ℤ) * da + ds := by
      dsimp only [δ, da, ds]; push_cast; ring
    have hbig : (G : ℤ) < |(δ i : ℤ) + δ j - δ k - δ l| := by
      rw [hdiff]
      have htri : |2 * (lam : ℤ) * da| - |ds| ≤ |2 * (lam : ℤ) * da + ds| := by
        have hadd := abs_add_le (2 * (lam : ℤ) * da + ds) (-ds)
        rw [add_neg_cancel_right, abs_neg] at hadd
        linarith
      have hmul : 2 * (lam : ℤ) ≤ |2 * (lam : ℤ) * da| := by
        rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ 2 * (lam : ℤ))]
        nlinarith
      omega
    have hnat : ((Int.natAbs ((δ i : ℤ) + δ j - δ k - δ l) : ℕ) : ℤ) =
        |(δ i : ℤ) + δ j - δ k - δ l| := Int.natCast_natAbs _
    omega
  refine ⟨⟨m, hm2, M, δ, ε, ?_, ?_, ?_, ?_⟩, hsep⟩
  · intro i
    dsimp only [δ, M]
    have ha := seqA_le i
    have hwi : (w i).val / 2 ≤ 2 := by have := (w i).isLt; omega
    nlinarith
  · intro i
    dsimp only [ε]
    omega
  · intro i j k l heq
    by_contra hne_pair
    have hgt := hsep i j k l hne_pair
    have hzero : (δ i : ℤ) + δ j - δ k - δ l = 0 := by omega
    rw [hzero] at hgt
    simp at hgt
  · intro p hp hodd y hy_lo hy_hi hndvd
    have : Fact p.Prime := ⟨hp⟩
    have hp_pos : 0 < p := hp.pos
    have hp_gt : M + 3 ≤ p := by
      have : 2 * p * (M + 2) < 2 * p * (p - 1) := lt_of_le_of_lt hy_lo hy_hi
      have : M + 2 < p - 1 := Nat.lt_of_mul_lt_mul_left this
      omega
    set d : ℕ := y % p
    set q : ℕ := y / p
    set τ : ℕ := q % 2
    set Y : ℕ := q / 2
    have hd1 : 1 ≤ d := by
      have hne0 : y % p ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
      omega
    have hdp : d < p := Nat.mod_lt y hp_pos
    have hτ2 : τ < 2 := Nat.mod_lt q (by norm_num)
    have hy_decomp : y = d + p * τ + 2 * p * Y := by
      have h1 : p * q + d = y := Nat.div_add_mod y p
      have h2 : 2 * Y + τ = q := Nat.div_add_mod q 2
      nlinarith
    have hY_lo : M + 2 ≤ Y := by
      have : 2 * p * (M + 2) < 2 * p * (Y + 1) := by nlinarith
      have : M + 2 < Y + 1 := Nat.lt_of_mul_lt_mul_left this
      omega
    have hY_hi : Y < p := by
      have : 2 * p * Y < 2 * p * (p - 1) := by nlinarith
      have : Y < p - 1 := Nat.lt_of_mul_lt_mul_left this
      omega
    set r : ZMod p := (2 * (d : ZMod p))⁻¹
    set u₀ : ZMod p := r * ((Y : ZMod p) + (d : ZMod p) ^ 2)
    let v : Fin 8 → ℝ :=
      ![((u₀.val : ℕ) : ℝ) / (p : ℝ),
        ((r.val : ℕ) : ℝ) / (p : ℝ),
        (d : ℝ) / (p : ℝ),
        (((u₀ ^ 2).val : ℕ) : ℝ) / (p : ℝ),
        (((-2 * u₀ * r).val : ℕ) : ℝ) / (p : ℝ),
        (((r ^ 2).val : ℕ) : ℝ) / (p : ℝ),
        (Y : ℝ) / (p : ℝ),
        (1 : ℝ) / (p : ℝ)]
    have hvS : v ∈ S := by
      have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
      intro j
      fin_cases j <;> dsimp only [v]
      · exact ⟨div_nonneg (Nat.cast_nonneg _) hpR.le,
          (div_le_one hpR).mpr (Nat.cast_le.mpr (ZMod.val_lt u₀).le)⟩
      · exact ⟨div_nonneg (Nat.cast_nonneg _) hpR.le,
          (div_le_one hpR).mpr (Nat.cast_le.mpr (ZMod.val_lt r).le)⟩
      · exact ⟨div_nonneg (Nat.cast_nonneg _) hpR.le,
          (div_le_one hpR).mpr (Nat.cast_le.mpr hdp.le)⟩
      · exact ⟨div_nonneg (Nat.cast_nonneg _) hpR.le,
          (div_le_one hpR).mpr (Nat.cast_le.mpr (ZMod.val_lt (u₀ ^ 2)).le)⟩
      · exact ⟨div_nonneg (Nat.cast_nonneg _) hpR.le,
          (div_le_one hpR).mpr (Nat.cast_le.mpr (ZMod.val_lt (-2 * u₀ * r)).le)⟩
      · exact ⟨div_nonneg (Nat.cast_nonneg _) hpR.le,
          (div_le_one hpR).mpr (Nat.cast_le.mpr (ZMod.val_lt (r ^ 2)).le)⟩
      · exact ⟨div_nonneg (Nat.cast_nonneg _) hpR.le,
          (div_le_one hpR).mpr (Nat.cast_le.mpr hY_hi.le)⟩
      · exact ⟨div_nonneg (by norm_num) hpR.le,
          (div_le_one hpR).mpr (by exact_mod_cast hp.one_lt.le)⟩
    have hpat_mem : patFn m v ∈ P m := by
      dsimp only [P]
      rw [Set.mem_toFinset]
      exact ⟨v, hvS, rfl⟩
    let τ' : Fin 2 := ⟨τ, hτ2⟩
    have hmat_mem : matOfPattern m τ' (patFn m v) ∈ 𝒢 m := by
      dsimp only [𝒢]
      rw [ite_eq_right hm_ne, Finset.mem_image]
      exact ⟨⟨τ', patFn m v⟩,
        Finset.mem_product.mpr ⟨Finset.mem_univ _, hpat_mem⟩, rfl⟩
    obtain ⟨i, hi_hit⟩ := hw (matOfPattern m τ' (patFn m v)) hmat_mem
    set ki : ℕ := lam * seqA m i
    have hki_le_M : ki ≤ M := by
      dsimp only [ki, M]
      have := seqA_le i
      nlinarith
    set Hi : ℕ := Y - ki
    have hHi1 : 1 ≤ Hi := by omega
    have hHip : Hi < p := by omega
    have hHi_add : Hi + ki = Y := by omega
    set ti : ℕ := (((Hi + d ^ 2 : ZMod p) * r).val)
    set σi : ℕ := if ti < d then 1 else 0
    set ui : ℕ := ti + p * σi - d
    set εi : ℕ := if ti ^ 2 % p < Hi then 1 else 0
    have hti_eq : ((Hi : ZMod p) + (d : ZMod p) ^ 2) * r = u₀ - (ki : ZMod p) * r := by
      have hHiZ : (Hi : ZMod p) = (Y : ZMod p) - (ki : ZMod p) := by
        have h1 : ((Hi + ki : ℕ) : ZMod p) = (Y : ZMod p) :=
          congrArg (Nat.cast : ℕ → ZMod p) hHi_add
        rw [Nat.cast_add] at h1
        linear_combination h1
      dsimp only [u₀]
      rw [hHiZ]
      ring
    have htest1 : patFn m v ⟨i.val, by omega⟩ = decide (ti < d) := by
      have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
      have hv0 : v 0 = ((u₀.val : ℕ) : ℝ) / (p : ℝ) := rfl
      have hv1 : v 1 = ((r.val : ℕ) : ℝ) / (p : ℝ) := rfl
      have hv2 : v 2 = (d : ℝ) / (p : ℝ) := rfl
      dsimp only [patFn]
      rw [decide_eq_decide]
      unfold coverTestF coverTestG
      rw [dite_eq_left i.isLt, dite_eq_left i.isLt]
      have hf_eq : v 0 - ((lam * seqA m ⟨i.val, i.isLt⟩ : ℕ) : ℝ) * v 1 =
          (((u₀.val : ℤ) - (ki : ℤ) * (r.val : ℤ) : ℤ) : ℝ) / (p : ℝ) := by
        have hki_eq : lam * seqA m ⟨i.val, i.isLt⟩ = ki := rfl
        rw [hki_eq, hv0, hv1]
        simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
        ring
      have ha1_zmod : (((u₀.val : ℤ) - (ki : ℤ) * (r.val : ℤ) : ℤ) : ZMod p) =
          ((Hi : ZMod p) + (d : ZMod p) ^ 2) * r := by
        simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
        exact hti_eq.symm
      rw [hf_eq, hv2, fract_int_div_eq_zmod_val_div hp_pos, ha1_zmod]
      change (ti : ℝ) / (p : ℝ) < (d : ℝ) / (p : ℝ) ↔ ti < d
      rw [div_lt_div_iff_of_pos_right hpR]
      exact_mod_cast Iff.rfl
    have htest2 : patFn m v ⟨m + i.val, by omega⟩ = decide (ti ^ 2 % p < Hi) := by
      have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
      have hv3 : v 3 = (((u₀ ^ 2).val : ℕ) : ℝ) / (p : ℝ) := rfl
      have hv4 : v 4 = (((-2 * u₀ * r).val : ℕ) : ℝ) / (p : ℝ) := rfl
      have hv5 : v 5 = (((r ^ 2).val : ℕ) : ℝ) / (p : ℝ) := rfl
      have hv6 : v 6 = (Y : ℝ) / (p : ℝ) := rfl
      have hv7 : v 7 = (1 : ℝ) / (p : ℝ) := rfl
      dsimp only [patFn]
      rw [decide_eq_decide]
      unfold coverTestF coverTestG
      have hnot : ¬ (m + i.val < m) := by omega
      rw [dite_eq_right hnot, dite_eq_right hnot]
      have hsub : (⟨m + i.val - m, by omega⟩ : Fin m) = i :=
        Fin.ext (Nat.add_sub_cancel_left m i.val)
      have hki_eq : lam * seqA m ⟨m + i.val - m, by omega⟩ = ki := by rw [hsub]
      rw [hki_eq]
      set a2 : ℤ := ((u₀ ^ 2).val : ℤ) + (ki : ℤ) * ((-2 * u₀ * r).val : ℤ) +
        (ki : ℤ) ^ 2 * ((r ^ 2).val : ℤ)
      have hf_eq : v 3 + (ki : ℝ) * v 4 + (ki : ℝ) ^ 2 * v 5 = (a2 : ℝ) / (p : ℝ) := by
        rw [hv3, hv4, hv5]
        dsimp only [a2]
        simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
        ring
      have ha2_zmod : (a2 : ZMod p) = ((ti ^ 2 : ℕ) : ZMod p) := by
        have hti_cast : (ti : ZMod p) = u₀ - (ki : ZMod p) * r := by
          dsimp only [ti]
          rw [ZMod.natCast_zmod_val, hti_eq]
        dsimp only [a2]
        simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
          ZMod.natCast_zmod_val, Nat.cast_pow]
        rw [hti_cast]
        ring
      have hg_eq : v 6 - (ki : ℝ) * v 7 = (Hi : ℝ) / (p : ℝ) := by
        have hHiR : (Hi : ℝ) = (Y : ℝ) - (ki : ℝ) := by
          have : (Hi : ℝ) + (ki : ℝ) = (Y : ℝ) := by exact_mod_cast hHi_add
          linarith
        rw [hv6, hv7, hHiR]
        ring
      rw [hf_eq, hg_eq, fract_int_div_eq_zmod_val_div hp_pos, ha2_zmod, ZMod.val_natCast]
      rw [div_lt_div_iff_of_pos_right hpR]
      exact_mod_cast Iff.rfl
    dsimp only [matOfPattern] at hi_hit
    rw [Finset.mem_singleton] at hi_hit
    have hσ_eq : (if decide (ti < d) then (1 : ℕ) else 0) = σi := by
      dsimp only [σi]; by_cases h : ti < d <;> simp [h]
    have hε_eq : (if decide (ti ^ 2 % p < Hi) then (1 : ℕ) else 0) = εi := by
      dsimp only [εi]; by_cases h : ti ^ 2 % p < Hi <;> simp [h]
    have hw_val : (w i).val = 2 * (τ + σi) + εi := by
      have hval := congrArg Fin.val hi_hit
      dsimp only [τ'] at hval
      rw [htest1, htest2, hσ_eq, hε_eq] at hval
      exact hval
    have hεi_le : εi ≤ 1 := by dsimp only [εi]; split_ifs <;> omega
    have hw_div : (w i).val / 2 = τ + σi := by omega
    have hw_mod : (w i).val % 2 = εi := by omega
    obtain ⟨hti_lt, hui_lt, hlift⟩ :=
      quadratic_exact_lift_shift (τ := τ) (k := ki) hp hodd hd1 hdp hHi1 hHip
    refine ⟨i, ti, ui, hti_lt, hui_lt, ?_⟩
    have hy_int : (y : ℤ) =
        (d : ℤ) + (p : ℤ) * (τ : ℤ) + 2 * (p : ℤ) * ((Hi : ℤ) + (ki : ℤ)) := by
      have : y = d + p * τ + 2 * p * (Hi + ki) := by rw [hHi_add]; exact hy_decomp
      exact_mod_cast this
    have hδ_eq : (δ i : ℤ) = 2 * (ki : ℤ) + (τ : ℤ) + (σi : ℤ) := by
      dsimp only [δ, ki]
      rw [hw_div]
      push_cast
      ring
    have hε_val : (ε i : ℤ) = (εi : ℤ) := by
      dsimp only [ε]
      rw [hw_mod]
    rw [hy_int, hδ_eq, hε_val]
    exact hlift

/- ### Section 5: Two alphabets suffice -/

/-- Compatibility condition for a shift `T` modulo `K` (Proposition 5.1). -/
def CompatibleShift (L : CoverAlphabet) (K p T : ℕ) : Prop :=
  T < K ∧
  (∀ i j k l : Fin L.b,
    (4 * p + T + L.δ i + 2 * p * L.ε i) + (4 * p + T + L.δ j + 2 * p * L.ε j) ≡
    (4 * p + T + L.δ k + 2 * p * L.ε k) + (4 * p + T + L.δ l + 2 * p * L.ε l) [MOD K] →
    (i = k ∧ j = l) ∨ (i = l ∧ j = k)) ∧
  (∀ i j k : Fin L.b,
    ¬ ((4 * p + T + L.δ i + 2 * p * L.ε i) + (4 * p + T + L.δ j + 2 * p * L.ε j) ≡
       (4 * p + T + L.δ k + 2 * p * L.ε k) [MOD K]))

private lemma exists_compatibleShift_of_unshifted_sidon
    (L : CoverAlphabet) {K p : ℕ} (hK : L.b ^ 3 < K)
    (hsid : ∀ i j k l : Fin L.b,
      (L.δ i + 2 * p * L.ε i) + (L.δ j + 2 * p * L.ε j) ≡
      (L.δ k + 2 * p * L.ε k) + (L.δ l + 2 * p * L.ε l) [MOD K] →
      (i = k ∧ j = l) ∨ (i = l ∧ j = k)) :
    ∃ T, CompatibleShift L K p T := by
  have hK_pos : 0 < K := by omega
  have : NeZero K := ⟨Nat.ne_of_gt hK_pos⟩
  let u : Fin L.b → ℕ := fun ℓ => L.δ ℓ + 2 * p * L.ε ℓ
  let bad : Finset (ZMod K) :=
    ((Finset.univ : Finset (Fin L.b)) ×ˢ
      ((Finset.univ : Finset (Fin L.b)) ×ˢ (Finset.univ : Finset (Fin L.b)))).image
      (fun x => (u x.2.2 : ZMod K) - (u x.1 : ZMod K) - (u x.2.1 : ZMod K))
  have hbad_lt : bad.card < (Finset.univ : Finset (ZMod K)).card := by
    rw [Finset.card_univ, ZMod.card]
    calc bad.card ≤ (Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ) :
            Finset (Fin L.b × Fin L.b × Fin L.b)).card := Finset.card_image_le
      _ = L.b ^ 3 := by simp; ring
      _ < K := hK
  obtain ⟨c, -, hc_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
  let T : ℕ := (c - ((4 * p : ℕ) : ZMod K)).val
  have hT_lt : T < K := ZMod.val_lt _
  have h4pT : ((4 * p + T : ℕ) : ZMod K) = c := by
    rw [Nat.cast_add]
    dsimp only [T]
    rw [ZMod.natCast_zmod_val]
    ring
  refine ⟨T, hT_lt, ?_, ?_⟩
  · intro i j k l hmod
    have hz : (((4 * p + T + L.δ i + 2 * p * L.ε i) +
          (4 * p + T + L.δ j + 2 * p * L.ε j) : ℕ) : ZMod K) =
        (((4 * p + T + L.δ k + 2 * p * L.ε k) +
          (4 * p + T + L.δ l + 2 * p * L.ε l) : ℕ) : ZMod K) :=
      (ZMod.natCast_eq_natCast_iff _ _ K).mpr hmod
    have hz' : ((u i + u j : ℕ) : ZMod K) = ((u k + u l : ℕ) : ZMod K) := by
      dsimp only [u]
      simp only [Nat.cast_add] at hz ⊢
      linear_combination hz
    exact hsid i j k l ((ZMod.natCast_eq_natCast_iff _ _ K).mp hz')
  · intro i j k hmod
    have hz : (((4 * p + T + L.δ i + 2 * p * L.ε i) +
          (4 * p + T + L.δ j + 2 * p * L.ε j) : ℕ) : ZMod K) =
        (((4 * p + T + L.δ k + 2 * p * L.ε k) : ℕ) : ZMod K) :=
      (ZMod.natCast_eq_natCast_iff _ _ K).mpr hmod
    have hc_eq : c = (u k : ZMod K) - (u i : ZMod K) - (u j : ZMod K) := by
      have h1 : (c + (u i : ZMod K)) + (c + (u j : ZMod K)) = c + (u k : ZMod K) := by
        rw [← h4pT]
        dsimp only [u]
        simpa only [Nat.cast_add, add_assoc] using hz
      linear_combination h1
    apply hc_not_bad
    rw [Finset.mem_image]
    exact ⟨⟨i, j, k⟩, by simp, hc_eq.symm⟩

/-- Proposition 5.1 (Two alphabets suffice). -/
theorem exists_two_tagged_alphabets
    (hFrac : FracPartBoundProp) (hHit : HittingWordProp) :
    ∃ (L₁ L₂ : CoverAlphabet) (K : ℕ), 1 ≤ K ∧
      ∀ p : ℕ, (∃ T, CompatibleShift L₁ K p T) ∨ (∃ T, CompatibleShift L₂ K p T) := by
  obtain ⟨L₁, -⟩ := exists_separated_covering_alphabet hFrac hHit 0
  obtain ⟨L₂, hsep₂⟩ := exists_separated_covering_alphabet hFrac hHit (4 * L₁.M)
  let K : ℕ := 4 * (L₁.M + L₂.M) + L₁.b ^ 3 + L₂.b ^ 3 + 1
  refine ⟨L₁, L₂, K, by omega, fun p => ?_⟩
  by_cases h1 : ∀ i j k l : Fin L₁.b,
      (L₁.δ i + 2 * p * L₁.ε i) + (L₁.δ j + 2 * p * L₁.ε j) ≡
      (L₁.δ k + 2 * p * L₁.ε k) + (L₁.δ l + 2 * p * L₁.ε l) [MOD K] →
      (i = k ∧ j = l) ∨ (i = l ∧ j = k)
  · exact Or.inl (exists_compatibleShift_of_unshifted_sidon L₁ (by omega) h1)
  · right
    apply exists_compatibleShift_of_unshifted_sidon L₂ (by omega)
    by_contra h2
    push Not at h1 h2
    obtain ⟨i₁, j₁, k₁, l₁, hmod₁, hne₁⟩ := h1
    obtain ⟨i₂, j₂, k₂, l₂, hmod₂, hne₂⟩ := h2
    have hne₁' : ¬ ((i₁ = k₁ ∧ j₁ = l₁) ∨ (i₁ = l₁ ∧ j₁ = k₁)) := by tauto
    have hne₂' : ¬ ((i₂ = k₂ ∧ j₂ = l₂) ∨ (i₂ = l₂ ∧ j₂ = k₂)) := by tauto
    set d₁ : ℤ := (L₁.δ i₁ : ℤ) + L₁.δ j₁ - L₁.δ k₁ - L₁.δ l₁
    set e₁ : ℤ := (L₁.ε i₁ : ℤ) + L₁.ε j₁ - L₁.ε k₁ - L₁.ε l₁
    set d₂ : ℤ := (L₂.δ i₂ : ℤ) + L₂.δ j₂ - L₂.δ k₂ - L₂.δ l₂
    set e₂ : ℤ := (L₂.ε i₂ : ℤ) + L₂.ε j₂ - L₂.ε k₂ - L₂.ε l₂
    have hdvd₁ : (K : ℤ) ∣ d₁ + 2 * (p : ℤ) * e₁ := by
      have hmodZ :
          (((L₁.δ i₁ + 2 * p * L₁.ε i₁) +
            (L₁.δ j₁ + 2 * p * L₁.ε j₁) : ℕ) : ℤ) ≡
          (((L₁.δ k₁ + 2 * p * L₁.ε k₁) +
            (L₁.δ l₁ + 2 * p * L₁.ε l₁) : ℕ) : ℤ) [ZMOD (K : ℤ)] :=
        Int.natCast_modEq_iff.mpr hmod₁
      have hsub := Int.ModEq.dvd hmodZ.symm
      convert hsub using 1
      dsimp only [d₁, e₁]; push_cast; ring
    have hdvd₂ : (K : ℤ) ∣ d₂ + 2 * (p : ℤ) * e₂ := by
      have hmodZ :
          (((L₂.δ i₂ + 2 * p * L₂.ε i₂) +
            (L₂.δ j₂ + 2 * p * L₂.ε j₂) : ℕ) : ℤ) ≡
          (((L₂.δ k₂ + 2 * p * L₂.ε k₂) +
            (L₂.δ l₂ + 2 * p * L₂.ε l₂) : ℕ) : ℤ) [ZMOD (K : ℤ)] :=
        Int.natCast_modEq_iff.mpr hmod₂
      have hsub := Int.ModEq.dvd hmodZ.symm
      convert hsub using 1
      dsimp only [d₂, e₂]; push_cast; ring
    have hd₁_ne : d₁ ≠ 0 := by
      intro h0
      exact hne₁' (L₁.delta_sidon i₁ j₁ k₁ l₁ (by omega))
    have hd₁_abs : |d₁| ≤ 2 * (L₁.M : ℤ) := by
      have := L₁.hδ_le i₁; have := L₁.hδ_le j₁
      have := L₁.hδ_le k₁; have := L₁.hδ_le l₁
      rw [abs_le]; constructor <;> omega
    have he₁_abs : |e₁| ≤ 2 := by
      have := L₁.hε_le i₁; have := L₁.hε_le j₁
      have := L₁.hε_le k₁; have := L₁.hε_le l₁
      rw [abs_le]; constructor <;> omega
    have hd₂_abs : |d₂| ≤ 2 * (L₂.M : ℤ) := by
      have := L₂.hδ_le i₂; have := L₂.hδ_le j₂
      have := L₂.hδ_le k₂; have := L₂.hδ_le l₂
      rw [abs_le]; constructor <;> omega
    have he₂_abs : |e₂| ≤ 2 := by
      have := L₂.hε_le i₂; have := L₂.hε_le j₂
      have := L₂.hε_le k₂; have := L₂.hε_le l₂
      rw [abs_le]; constructor <;> omega
    have he₁_ne : e₁ ≠ 0 := by
      intro he0
      rw [he0, mul_zero, add_zero] at hdvd₁
      have hlt : |d₁| < (K : ℤ) := by omega
      have h0 : d₁ = 0 := by
        obtain ⟨q, hq⟩ := hdvd₁
        rcases eq_or_ne q 0 with rfl | hqne
        · simpa using hq
        · have hq1 : 1 ≤ |q| := by
            rcases lt_or_gt_of_ne hqne with h | h
            · rw [abs_of_neg h]; omega
            · rw [abs_of_pos h]; omega
          have hge : (K : ℤ) ≤ |d₁| := by
            rw [hq, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ K)]
            nlinarith
          omega
      exact hd₁_ne h0
    have hdvd_elim : (K : ℤ) ∣ e₂ * d₁ - e₁ * d₂ := by
      have hcomb :
          (K : ℤ) ∣
            e₂ * (d₁ + 2 * (p : ℤ) * e₁) - e₁ * (d₂ + 2 * (p : ℤ) * e₂) :=
        dvd_sub (dvd_mul_of_dvd_right hdvd₁ e₂) (dvd_mul_of_dvd_right hdvd₂ e₁)
      convert hcomb using 1
      ring
    have helim_lt : |e₂ * d₁ - e₁ * d₂| < (K : ℤ) := by
      have h1 : |e₂ * d₁ - e₁ * d₂| ≤ |e₂ * d₁| + |e₁ * d₂| := abs_sub _ _
      rw [abs_mul, abs_mul] at h1
      have h2 : |e₂| * |d₁| ≤ 2 * (2 * (L₁.M : ℤ)) :=
        mul_le_mul he₂_abs hd₁_abs (abs_nonneg _) (by norm_num)
      have h3 : |e₁| * |d₂| ≤ 2 * (2 * (L₂.M : ℤ)) :=
        mul_le_mul he₁_abs hd₂_abs (abs_nonneg _) (by norm_num)
      omega
    have helim_zero : e₂ * d₁ - e₁ * d₂ = 0 := by
      obtain ⟨q, hq⟩ := hdvd_elim
      rcases eq_or_ne q 0 with rfl | hqne
      · simpa using hq
      · have hq1 : 1 ≤ |q| := by
          rcases lt_or_gt_of_ne hqne with h | h
          · rw [abs_of_neg h]; omega
          · rw [abs_of_pos h]; omega
        have hge : (K : ℤ) ≤ |e₂ * d₁ - e₁ * d₂| := by
          rw [hq, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ K)]
          nlinarith
        omega
    have he₁_ge : 1 ≤ |e₁| := by
      rcases lt_or_gt_of_ne he₁_ne with h | h
      · rw [abs_of_neg h]; omega
      · rw [abs_of_pos h]; omega
    have hd₂_le : |d₂| ≤ 4 * (L₁.M : ℤ) := by
      have heq_mul : e₁ * d₂ = e₂ * d₁ := by linarith
      calc |d₂| = 1 * |d₂| := (one_mul _).symm
        _ ≤ |e₁| * |d₂| := mul_le_mul_of_nonneg_right he₁_ge (abs_nonneg _)
        _ = |e₁ * d₂| := (abs_mul _ _).symm
        _ = |e₂ * d₁| := by rw [heq_mul]
        _ = |e₂| * |d₁| := abs_mul _ _
        _ ≤ 2 * (2 * (L₁.M : ℤ)) :=
            mul_le_mul he₂_abs hd₁_abs (abs_nonneg _) (by norm_num)
        _ = 4 * (L₁.M : ℤ) := by ring
    have hsep := hsep₂ i₂ j₂ k₂ l₂ hne₂'
    have hnat : ((Int.natAbs d₂ : ℕ) : ℤ) = |d₂| := Int.natCast_natAbs d₂
    omega

/- ### Section 6: Sidon union with arbitrary anchor labels -/

/-- The increasing Sidon ruler `ar r h = 2 r h + (h^2 mod r)`. -/
def ar (r h : ℕ) : ℕ := 2 * r * h + h ^ 2 % r

private lemma ar_isSidon {r h₁ h₂ h₃ h₄ : ℕ} (hr : r.Prime) (hodd : Odd r)
    (hh₁ : h₁ < r) (hh₃ : h₃ < r) (hh₄ : h₄ < r)
    (heq : ar r h₁ + ar r h₂ = ar r h₃ + ar r h₄) :
    (h₁ = h₃ ∧ h₂ = h₄) ∨ (h₁ = h₄ ∧ h₂ = h₃) := by
  have heq' : (h₁ ^ 2 % r + h₂ ^ 2 % r) + (2 * r) * (h₁ + h₂) =
      (h₃ ^ 2 % r + h₄ ^ 2 % r) + (2 * r) * (h₃ + h₄) := by
    unfold ar at heq; linarith
  have hm1 : h₁ ^ 2 % r < r := Nat.mod_lt _ hr.pos
  have hm2 : h₂ ^ 2 % r < r := Nat.mod_lt _ hr.pos
  have hm3 : h₃ ^ 2 % r < r := Nat.mod_lt _ hr.pos
  have hm4 : h₄ ^ 2 % r < r := Nat.mod_lt _ hr.pos
  have hmod := congrArg (· % (2 * r)) heq'
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega : h₁ ^ 2 % r + h₂ ^ 2 % r < 2 * r),
    Nat.mod_eq_of_lt (by omega : h₃ ^ 2 % r + h₄ ^ 2 % r < 2 * r)] at hmod
  have hsum : h₁ + h₂ = h₃ + h₄ := by
    have hmul : (2 * r) * (h₁ + h₂) = (2 * r) * (h₃ + h₄) := by omega
    exact Nat.eq_of_mul_eq_mul_left (by have := hr.pos; omega) hmul
  exact sidon_of_sum_and_sq_mod hr hodd hh₁ hh₃ hh₄ hsum hmod

/-- Anchor baseline `Bh`. -/
def Bh (K p r T h : ℕ) : ℕ := p * (K * ar r h + 4 * p + T)

/-- Labeled anchor `Ah`. -/
def Ah (L : CoverAlphabet) (K p r T : ℕ) (ℓ : ℕ → Fin L.b) (h : ℕ) : ℕ :=
  Bh K p r T h + p * L.δ (ℓ h) + L.ε (ℓ h) * Q p

private def zh (L : CoverAlphabet) (K p r T : ℕ) (ℓ : ℕ → Fin L.b) (h : ℕ) : ℕ :=
  K * ar r h + 4 * p + T + L.δ (ℓ h) + 2 * p * L.ε (ℓ h)

private lemma Ah_eq_mul_zh (L : CoverAlphabet) (K p r T : ℕ) (ℓ : ℕ → Fin L.b) (h : ℕ) :
    Ah L K p r T ℓ h = p * zh L K p r T ℓ h := by
  unfold Ah Bh zh Q
  ring

private lemma Ah_ge_four_p_sq (L : CoverAlphabet) (K p r T : ℕ)
    (ℓ : ℕ → Fin L.b) (h : ℕ) :
    4 * p ^ 2 ≤ Ah L K p r T ℓ h := by
  rw [Ah_eq_mul_zh]
  calc 4 * p ^ 2 = p * (4 * p) := by ring
    _ ≤ p * zh L K p r T ℓ h := Nat.mul_le_mul_left p (by unfold zh; omega)

private lemma cp_mod_p {p t : ℕ} (ht : t < p) : cp p t % p = t := by
  unfold cp
  rw [show 2 * p * (t ^ 2 % p) = p * (2 * (t ^ 2 % p)) by ring, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ht]

/-- Lemma 6.1: Sidon property of the union of `Cp` and arbitrarily labeled anchors `Ah`. -/
theorem seed_anchor_union_isSidon
    {L : CoverAlphabet} {K p r T H : ℕ}
    (hp : p.Prime) (hp_odd : Odd p)
    (hr : r.Prime) (hr_odd : Odd r)
    (hHr : H < r) (hK : 1 ≤ K)
    (hcompat : CompatibleShift L K p T)
    (ℓ : ℕ → Fin L.b) :
    IsSidon ((Cp p ∪ (Finset.range (H + 1)).image (Ah L K p r T ℓ) :
      Finset ℕ) : Set ℕ) := by
  have hseed_lt : ∀ x ∈ Cp p, x < 2 * p ^ 2 := by
    intro x hx
    simp only [Cp, Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    exact cp_lt_Q ht
  have hanch_ge : ∀ x ∈ (Finset.range (H + 1)).image (Ah L K p r T ℓ), 4 * p ^ 2 ≤ x := by
    intro x hx
    simp only [Finset.mem_image] at hx
    obtain ⟨h, -, rfl⟩ := hx
    exact Ah_ge_four_p_sq L K p r T ℓ h
  have hzh_modK : ∀ h,
      zh L K p r T ℓ h ≡ 4 * p + T + L.δ (ℓ h) + 2 * p * L.ε (ℓ h) [MOD K] := by
    intro h
    unfold zh
    rw [Nat.ModEq,
      show K * ar r h + 4 * p + T + L.δ (ℓ h) + 2 * p * L.ε (ℓ h) =
        K * ar r h + (4 * p + T + L.δ (ℓ h) + 2 * p * L.ε (ℓ h)) by ring,
      Nat.mul_add_mod]
  have hcase21 : ∀ h₁ h₂ h₃ t : ℕ, t < p →
      Ah L K p r T ℓ h₁ + Ah L K p r T ℓ h₂ = cp p t + Ah L K p r T ℓ h₃ → False := by
    intro h₁ h₂ h₃ t ht heq
    rw [Ah_eq_mul_zh, Ah_eq_mul_zh, Ah_eq_mul_zh] at heq
    have hmod := congrArg (· % p) heq
    have hL : (p * zh L K p r T ℓ h₁ + p * zh L K p r T ℓ h₂) % p = 0 := by
      rw [← mul_add, Nat.mul_mod_right]
    have hR : (cp p t + p * zh L K p r T ℓ h₃) % p = t := by
      rw [Nat.add_mul_mod_self_left, cp_mod_p ht]
    rw [hL, hR] at hmod
    have ht0 : t = 0 := hmod.symm
    subst ht0
    have hcp0 : cp p 0 = 0 := by unfold cp; simp
    rw [hcp0, zero_add, ← mul_add] at heq
    have hzh : zh L K p r T ℓ h₁ + zh L K p r T ℓ h₂ = zh L K p r T ℓ h₃ :=
      Nat.eq_of_mul_eq_mul_left hp.pos heq
    have hmodK :
        (4 * p + T + L.δ (ℓ h₁) + 2 * p * L.ε (ℓ h₁)) +
        (4 * p + T + L.δ (ℓ h₂) + 2 * p * L.ε (ℓ h₂)) ≡
        (4 * p + T + L.δ (ℓ h₃) + 2 * p * L.ε (ℓ h₃)) [MOD K] := by
      have hzK :
          zh L K p r T ℓ h₁ + zh L K p r T ℓ h₂ ≡ zh L K p r T ℓ h₃ [MOD K] := by
        rw [hzh]
      exact ((hzh_modK h₁).add (hzh_modK h₂)).symm.trans (hzK.trans (hzh_modK h₃))
    exact hcompat.2.2 (ℓ h₁) (ℓ h₂) (ℓ h₃) hmodK
  have hcase11 : ∀ t u h₁ h₂ : ℕ, t < p → u < p →
      cp p t + Ah L K p r T ℓ h₁ = cp p u + Ah L K p r T ℓ h₂ →
      cp p t = cp p u ∧ Ah L K p r T ℓ h₁ = Ah L K p r T ℓ h₂ := by
    intro t u h₁ h₂ ht hu heq
    have hmod := congrArg (· % p) heq
    rw [Ah_eq_mul_zh, Ah_eq_mul_zh, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      cp_mod_p ht, cp_mod_p hu] at hmod
    subst hmod
    exact ⟨rfl, by omega⟩
  have hcase22 :
      ∀ h₁ h₂ h₃ h₄ : ℕ, h₁ ≤ H → h₂ ≤ H → h₃ ≤ H → h₄ ≤ H →
      Ah L K p r T ℓ h₁ + Ah L K p r T ℓ h₂ =
        Ah L K p r T ℓ h₃ + Ah L K p r T ℓ h₄ →
      (Ah L K p r T ℓ h₁ = Ah L K p r T ℓ h₃ ∧
        Ah L K p r T ℓ h₂ = Ah L K p r T ℓ h₄) ∨
      (Ah L K p r T ℓ h₁ = Ah L K p r T ℓ h₄ ∧
        Ah L K p r T ℓ h₂ = Ah L K p r T ℓ h₃) := by
    intro h₁ h₂ h₃ h₄ hh₁ hh₂ hh₃ hh₄ heq
    rw [Ah_eq_mul_zh, Ah_eq_mul_zh, Ah_eq_mul_zh, Ah_eq_mul_zh, ← mul_add, ← mul_add] at heq
    have hzh : zh L K p r T ℓ h₁ + zh L K p r T ℓ h₂ =
        zh L K p r T ℓ h₃ + zh L K p r T ℓ h₄ := Nat.eq_of_mul_eq_mul_left hp.pos heq
    have hmodK :
        (4 * p + T + L.δ (ℓ h₁) + 2 * p * L.ε (ℓ h₁)) +
        (4 * p + T + L.δ (ℓ h₂) + 2 * p * L.ε (ℓ h₂)) ≡
        (4 * p + T + L.δ (ℓ h₃) + 2 * p * L.ε (ℓ h₃)) +
        (4 * p + T + L.δ (ℓ h₄) + 2 * p * L.ε (ℓ h₄)) [MOD K] := by
      have hzK : zh L K p r T ℓ h₁ + zh L K p r T ℓ h₂ ≡
          zh L K p r T ℓ h₃ + zh L K p r T ℓ h₄ [MOD K] := by rw [hzh]
      exact ((hzh_modK h₁).add (hzh_modK h₂)).symm.trans
        (hzK.trans ((hzh_modK h₃).add (hzh_modK h₄)))
    have hlabels := hcompat.2.1 (ℓ h₁) (ℓ h₂) (ℓ h₃) (ℓ h₄) hmodK
    have hoff_eq :
        (4 * p + T + L.δ (ℓ h₁) + 2 * p * L.ε (ℓ h₁)) +
        (4 * p + T + L.δ (ℓ h₂) + 2 * p * L.ε (ℓ h₂)) =
        (4 * p + T + L.δ (ℓ h₃) + 2 * p * L.ε (ℓ h₃)) +
        (4 * p + T + L.δ (ℓ h₄) + 2 * p * L.ε (ℓ h₄)) := by
      rcases hlabels with ⟨h13, h24⟩ | ⟨h14, h23⟩
      · rw [h13, h24]
      · rw [h14, h23]; ring
    have har_mul : K * (ar r h₁ + ar r h₂) = K * (ar r h₃ + ar r h₄) := by
      unfold zh at hzh; linarith
    have har_eq : ar r h₁ + ar r h₂ = ar r h₃ + ar r h₄ :=
      Nat.eq_of_mul_eq_mul_left (by omega) har_mul
    rcases ar_isSidon hr hr_odd (by omega) (by omega) (by omega) har_eq with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  intro x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ heq
  simp only [Finset.mem_coe, Finset.mem_union] at hx₁ hy₁ hx₂ hy₂
  rcases hx₁ with hx₁ | hx₁ <;> rcases hx₂ with hx₂ | hx₂ <;>
    rcases hy₁ with hy₁ | hy₁ <;> rcases hy₂ with hy₂ | hy₂
  · exact quadraticSeed_isSidon hp hp_odd x₁ (by simpa) y₁ (by simpa)
      x₂ (by simpa) y₂ (by simpa) heq
  · have := hseed_lt x₁ hx₁; have := hseed_lt x₂ hx₂; have := hanch_ge y₂ hy₂; omega
  · have := hseed_lt x₁ hx₁; have := hseed_lt x₂ hx₂; have := hanch_ge y₁ hy₁; omega
  · have := hseed_lt x₁ hx₁; have := hseed_lt x₂ hx₂; have := hanch_ge y₁ hy₁; omega
  · have := hseed_lt y₁ hy₁; have := hseed_lt y₂ hy₂; have := hanch_ge x₂ hx₂; omega
  · simp only [Cp, Finset.mem_image, Finset.mem_range] at hx₁ hy₁ hx₂ hy₂
    obtain ⟨t, ht, rfl⟩ := hx₁
    obtain ⟨u, hu, rfl⟩ := hy₁
    obtain ⟨h₁, -, rfl⟩ := hx₂
    obtain ⟨h₂, -, rfl⟩ := hy₂
    exact Or.inl (hcase11 t u h₁ h₂ ht hu heq)
  · simp only [Cp, Finset.mem_image, Finset.mem_range] at hx₁ hy₁ hx₂ hy₂
    obtain ⟨t, ht, rfl⟩ := hx₁
    obtain ⟨h₂, -, rfl⟩ := hy₁
    obtain ⟨h₁, -, rfl⟩ := hx₂
    obtain ⟨u, hu, rfl⟩ := hy₂
    have ⟨h1, h2⟩ := hcase11 t u h₁ h₂ ht hu (by linarith)
    exact Or.inr ⟨h1, h2⟩
  · simp only [Cp, Finset.mem_image, Finset.mem_range] at hx₁ hy₁ hx₂ hy₂
    obtain ⟨t, ht, rfl⟩ := hx₁
    obtain ⟨h₃, -, rfl⟩ := hy₁
    obtain ⟨h₁, -, rfl⟩ := hx₂
    obtain ⟨h₄, -, rfl⟩ := hy₂
    exact False.elim (hcase21 h₃ h₄ h₁ t ht heq.symm)
  · have := hseed_lt y₁ hy₁; have := hseed_lt y₂ hy₂; have := hanch_ge x₁ hx₁; omega
  · simp only [Cp, Finset.mem_image, Finset.mem_range] at hx₁ hy₁ hx₂ hy₂
    obtain ⟨h₁, -, rfl⟩ := hx₁
    obtain ⟨u, hu, rfl⟩ := hy₁
    obtain ⟨t, ht, rfl⟩ := hx₂
    obtain ⟨h₂, -, rfl⟩ := hy₂
    have ⟨h1, h2⟩ := hcase11 t u h₁ h₂ ht hu (by linarith)
    exact Or.inr ⟨h2, h1⟩
  · simp only [Cp, Finset.mem_image, Finset.mem_range] at hx₁ hy₁ hx₂ hy₂
    obtain ⟨h₁, -, rfl⟩ := hx₁
    obtain ⟨h₂, -, rfl⟩ := hy₁
    obtain ⟨t, ht, rfl⟩ := hx₂
    obtain ⟨u, hu, rfl⟩ := hy₂
    have ⟨h1, h2⟩ := hcase11 t u h₁ h₂ ht hu (by linarith)
    exact Or.inl ⟨h2, h1⟩
  · simp only [Cp, Finset.mem_image, Finset.mem_range] at hx₁ hy₁ hx₂ hy₂
    obtain ⟨h₁, -, rfl⟩ := hx₁
    obtain ⟨h₃, -, rfl⟩ := hy₁
    obtain ⟨t, ht, rfl⟩ := hx₂
    obtain ⟨h₄, -, rfl⟩ := hy₂
    exact False.elim (hcase21 h₃ h₄ h₁ t ht (by linarith))
  · have := hseed_lt y₁ hy₁; have := hseed_lt y₂ hy₂; have := hanch_ge x₁ hx₁; omega
  · simp only [Cp, Finset.mem_image, Finset.mem_range] at hx₁ hy₁ hx₂ hy₂
    obtain ⟨h₁, -, rfl⟩ := hx₁
    obtain ⟨t, ht, rfl⟩ := hy₁
    obtain ⟨h₂, -, rfl⟩ := hx₂
    obtain ⟨h₃, -, rfl⟩ := hy₂
    exact False.elim (hcase21 h₁ h₂ h₃ t ht heq)
  · simp only [Cp, Finset.mem_image, Finset.mem_range] at hx₁ hy₁ hx₂ hy₂
    obtain ⟨h₁, -, rfl⟩ := hx₁
    obtain ⟨h₃, -, rfl⟩ := hy₁
    obtain ⟨h₂, -, rfl⟩ := hx₂
    obtain ⟨t, ht, rfl⟩ := hy₂
    exact False.elim (hcase21 h₁ h₂ h₃ t ht (by linarith))
  · simp only [Finset.mem_image, Finset.mem_range] at hx₁ hy₁ hx₂ hy₂
    obtain ⟨h₁, hh₁, rfl⟩ := hx₁
    obtain ⟨h₃, hh₃, rfl⟩ := hy₁
    obtain ⟨h₂, hh₂, rfl⟩ := hx₂
    obtain ⟨h₄, hh₄, rfl⟩ := hy₂
    exact hcase22 h₁ h₂ h₃ h₄ (by omega) (by omega) (by omega) (by omega) heq

end Erdos156Seed

namespace Erdos156Window

/- ### Shared definitions (Sections 2–6) -/

/-- A real function on `Fin d → ℝ` is affine if it has the form `c + ∑ j, a j * v j`. -/
def IsAffine {d : ℕ} (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∃ (c : ℝ) (a : Fin d → ℝ), ∀ v, f v = c + ∑ j, a j * v j

/-- Quadratic seed span `Q_p = 2 p^2`. -/
def Q (p : ℕ) : ℕ := 2 * p ^ 2

/-- Quadratic seed element `c_p(t) = t + 2 p (t^2 mod p)`. -/
def cp (p t : ℕ) : ℕ := t + 2 * p * (t ^ 2 % p)

/-- Quadratic Sidon seed `C_p = {c_p(t) : 0 ≤ t < p}`. -/
def Cp (p : ℕ) : Finset ℕ := (Finset.range p).image (cp p)

/-- A finite covering alphabet (Definition 4.1). -/
structure CoverAlphabet where
  b : ℕ
  hb : 2 ≤ b
  M : ℕ
  δ : Fin b → ℕ
  ε : Fin b → ℕ
  hδ : ∀ i, δ i ≤ M
  hε : ∀ i, ε i ≤ 1
  hSidon : ∀ i j k l : Fin b,
    δ i + δ j = δ k + δ l → (i = k ∧ j = l) ∨ (i = l ∧ j = k)
  hCover : ∀ (p : ℕ), Nat.Prime p → p ≠ 2 →
    ∀ y : ℕ, ¬ p ∣ y → 2 * p * (M + 2) ≤ y → y < 2 * p * (p - 1) →
      ∃ (i : Fin b) (t u : ℕ), t < p ∧ u < p ∧
        (y : ℤ) = (cp p t : ℤ) - (cp p u : ℤ) + (p * δ i : ℤ) + (ε i * Q p : ℤ)

/-- Increasing Sidon ruler `a_r(h) = 2 r h + (h^2 mod r)`. -/
def ar (r h : ℕ) : ℕ := 2 * r * h + h ^ 2 % r

/-- Baseline `B_h = p (K a_r(h) + 4 p + T)`. -/
def Bh (K p r T h : ℕ) : ℕ := p * (K * ar r h + 4 * p + T)

/-- Anchor `A_h = p (K a_r(h) + 4 p + T + δ_{ℓ_h} + 2 p ε_{ℓ_h})`. -/
def Ah (L : CoverAlphabet) (K p r T : ℕ) (ℓ : ℕ → Fin L.b) (h : ℕ) : ℕ :=
  p * (K * ar r h + 4 * p + T + L.δ (ℓ h) + 2 * p * L.ε (ℓ h))

/-- Tag residue `4 p + T + δ_i + 2 p ε_i` (before reduction modulo `K`). -/
def tag (L : CoverAlphabet) (p T : ℕ) (i : Fin L.b) : ℕ :=
  4 * p + T + L.δ i + 2 * p * L.ε i

/-- Compatibility condition from Proposition 5.1: tags are Sidon and sum-free modulo `K`. -/
def HasGoodTags (L : CoverAlphabet) (K p T : ℕ) : Prop :=
  (∀ i j k l : Fin L.b,
    (tag L p T i + tag L p T j) % K = (tag L p T k + tag L p T l) % K →
    (i = k ∧ j = l) ∨ (i = l ∧ j = k)) ∧
  (∀ i j k : Fin L.b,
    (tag L p T i + tag L p T j) % K ≠ tag L p T k % K)

/-- Local copy of `Erdos156.minMaximalSidonSet` (definitionally equal to it). -/
noncomputable def minMaximalSidonSet (N : ℕ) : ℕ :=
  open scoped Classical in
  sInf (((Finset.Icc 1 N).powerset.filter fun (A : Finset ℕ) ↦
    Set.IsMaximalSidonSetIn (A : Set ℕ) N).image Finset.card : Set ℕ)

/-- Relationship `A_h = B_h + p δ_{ℓ_h} + ε_{ℓ_h} Q_p`. -/
lemma Ah_eq_Bh_add (L : CoverAlphabet) (K p r T : ℕ) (ℓ : ℕ → Fin L.b) (h : ℕ) :
    Ah L K p r T ℓ h = Bh K p r T h + p * L.δ (ℓ h) + L.ε (ℓ h) * Q p := by
  unfold Ah Bh Q
  ring

/- ### Section 7: Uniform periodic window coverage (Proposition 7.1) -/

/-- Carry entry `e_j = ((h^2 mod r) + 2 h j + j^2) / r` (7.2). -/
def carryEntry (r h j : ℕ) : ℕ :=
  (h ^ 2 % r + 2 * h * j + j ^ 2) / r

/-- Carry vector `(e_0, ..., e_{R-1})` on a window of length `R`. -/
def carryVec (r h R : ℕ) : Fin R → ℕ :=
  fun j => carryEntry r h j.val

/-- Exact ruler difference identity (7.3):
`a_r(h + j) - a_r(h) = 2 (r + h) j + j^2 - r e_j`. -/
lemma ar_add_sub_ar {r : ℕ} (_hr : 1 ≤ r) (h j : ℕ) :
    (ar r (h + j) : ℤ) - (ar r h : ℤ) =
      2 * ((r : ℤ) + h) * j + (j : ℤ) ^ 2 - (r : ℤ) * (carryEntry r h j : ℤ) := by
  unfold ar carryEntry
  set N : ℕ := h ^ 2 % r + 2 * h * j + j ^ 2
  have hmod : (h + j) ^ 2 % r = N % r := by
    have h1 : (h + j) ^ 2 = h ^ 2 + (2 * h * j + j ^ 2) := by ring
    have h2 : N = h ^ 2 % r + (2 * h * j + j ^ 2) := by dsimp [N]; ring
    rw [h1, h2]
    simp [Nat.add_mod]
  have hdiv : r * (N / r) + N % r = N := Nat.div_add_mod N r
  have hdivZ : (r : ℤ) * ((N / r : ℕ) : ℤ) + ((N % r : ℕ) : ℤ) = (N : ℤ) := by
    exact_mod_cast hdiv
  have hNZ : (N : ℤ) = ((h ^ 2 % r : ℕ) : ℤ) + 2 * (h : ℤ) * (j : ℤ) + (j : ℤ) ^ 2 := by
    dsimp [N]
  rw [hmod]
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_add, Nat.cast_ofNat]
  linarith

/-- Carry entries are bounded by `R^2` when `h < r` and `j < R`. -/
lemma carryEntry_lt {r h j R : ℕ} (hr : 1 ≤ r) (hh : h < r) (hj : j < R) :
    carryEntry r h j < R ^ 2 := by
  unfold carryEntry
  apply Nat.div_lt_of_lt_mul
  have h1 : h ^ 2 % r < r := Nat.mod_lt _ (by omega)
  have h2 : 2 * h * j ≤ 2 * r * j := by nlinarith
  have h3 : j ^ 2 ≤ r * j ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  have h4 : (j + 1) ^ 2 ≤ R ^ 2 := Nat.pow_le_pow_left (by omega) 2
  nlinarith

/-- Real expression inside the floor in (7.2). -/
private def carryReal (j : ℕ) (v : Fin 3 → ℝ) : ℝ :=
  v 0 + (j : ℝ) * v 1 + ((j ^ 2 : ℕ) : ℝ) * v 2

/-- Real parameter vector associated to `(r, h)`. -/
private noncomputable def carryParam (r h : ℕ) : Fin 3 → ℝ
  | ⟨0, _⟩ => ((h ^ 2 % r : ℕ) : ℝ) / (r : ℝ)
  | ⟨1, _⟩ => (2 * (h : ℝ)) / (r : ℝ)
  | ⟨2, _⟩ => 1 / (r : ℝ)

private lemma carryReal_param {r h j : ℕ} (hr : 1 ≤ r) :
    carryReal j (carryParam r h) =
      ((h ^ 2 % r + 2 * h * j + j ^ 2 : ℕ) : ℝ) / (r : ℝ) := by
  unfold carryReal carryParam
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hr0]

private lemma floor_carryReal_param {r h j : ℕ} (hr : 1 ≤ r) :
    ⌊carryReal j (carryParam r h)⌋₊ = carryEntry r h j := by
  rw [carryReal_param hr]
  unfold carryEntry
  exact Nat.floor_div_eq_div _ _

private lemma carryReal_nonneg_and_lt {r h j R : ℕ} (hr : 1 ≤ r) (hh : h < r) (hj : j < R) :
    0 ≤ carryReal j (carryParam r h) ∧ carryReal j (carryParam r h) < (R ^ 2 : ℕ) := by
  rw [carryReal_param hr]
  constructor
  · positivity
  · have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
    rw [div_lt_iff₀ hrpos]
    have h1 : h ^ 2 % r < r := Nat.mod_lt _ (by omega)
    have h2 : 2 * h * j ≤ 2 * r * j := by nlinarith
    have h3 : j ^ 2 ≤ r * j ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
    have h4 : (j + 1) ^ 2 ≤ R ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hnat : h ^ 2 % r + 2 * h * j + j ^ 2 < R ^ 2 * r := by nlinarith
    exact_mod_cast hnat

private lemma isAffine_carryTest (j k : ℕ) :
    IsAffine (fun v : Fin 3 → ℝ => carryReal j v - (k : ℝ)) := by
  refine ⟨-(k : ℝ), fun i => match i with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => (j : ℝ)
    | ⟨2, _⟩ => ((j ^ 2 : ℕ) : ℝ), fun v => ?_⟩
  simp only [carryReal, Fin.sum_univ_three]
  ring

/-- Polynomial bound (7.4) on the number of carry vectors on an `R`-window via Lemma 2.1. -/
lemma exists_carry_finset
    (hSign : ∀ {d q : ℕ} {α : Type} (f : Fin q → (Fin d → ℝ) → ℝ),
      (∀ i, IsAffine (f i)) →
      ∀ (S : Set (Fin d → ℝ)) (label : (Fin d → ℝ) → α),
      (∀ u ∈ S, ∀ v ∈ S,
        (∀ i, (0 < f i u ↔ 0 < f i v) ∧ (f i u < 0 ↔ f i v < 0)) →
        label u = label v) →
      ∃ F : Finset α, (∀ v ∈ S, label v ∈ F) ∧
        F.card ≤ ((d + 2) * (q + 1) ^ (d + 1)) ^ 2)
    {R : ℕ} (hR : 1 ≤ R) :
    ∃ C : Finset (Fin R → ℕ),
      (∀ e ∈ C, ∀ j : Fin R, e j < R ^ 2) ∧
      (∀ r h : ℕ, 1 ≤ r → h < r → carryVec r h R ∈ C) ∧
      C.card ≤ 6400 * R ^ 24 := by
  let q := R * R ^ 2
  let f : Fin q → (Fin 3 → ℝ) → ℝ := fun i v =>
    carryReal (i.val / R ^ 2) v - ((i.val % R ^ 2 : ℕ) : ℝ)
  have hf : ∀ i, IsAffine (f i) := fun i => isAffine_carryTest _ _
  let S : Set (Fin 3 → ℝ) :=
    {v | ∀ j : Fin R, 0 ≤ carryReal j.val v ∧ carryReal j.val v < (R ^ 2 : ℕ)}
  let label : (Fin 3 → ℝ) → (Fin R → ℕ) := fun v j => ⌊carryReal j.val v⌋₊
  have hdet : ∀ u ∈ S, ∀ v ∈ S,
      (∀ i, (0 < f i u ↔ 0 < f i v) ∧ (f i u < 0 ↔ f i v < 0)) →
      label u = label v := by
    intro u hu v hv hsign
    funext j
    have hu0 : 0 ≤ carryReal j.val u := (hu j).1
    have hu1 : label u j < R ^ 2 := (Nat.floor_lt hu0).2 (hu j).2
    have hv0 : 0 ≤ carryReal j.val v := (hv j).1
    have hv1 : label v j < R ^ 2 := (Nat.floor_lt hv0).2 (hv j).2
    have hR2 : 0 < R ^ 2 := by positivity
    have hle_iff : ∀ k : ℕ, k < R ^ 2 → (k ≤ label u j ↔ k ≤ label v j) := by
      intro k hk
      have hidx : j.val * R ^ 2 + k < q := by
        dsimp [q]
        have hj : j.val + 1 ≤ R := j.isLt
        nlinarith
      let i : Fin q := ⟨j.val * R ^ 2 + k, hidx⟩
      have hdiv : i.val / R ^ 2 = j.val := by
        dsimp [i]
        rw [mul_comm j.val, Nat.mul_add_div hR2, Nat.div_eq_of_lt hk, add_zero]
      have hmod : i.val % R ^ 2 = k := by
        dsimp [i]
        rw [mul_comm j.val, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
      have hs := (hsign i).2
      dsimp [f] at hs
      rw [hdiv, hmod] at hs
      rw [Nat.le_floor_iff hu0, Nat.le_floor_iff hv0]
      constructor
      · intro h; by_contra hlt; push Not at hlt
        have : carryReal j.val u - (k : ℝ) < 0 := hs.mpr (by linarith)
        linarith
      · intro h; by_contra hlt; push Not at hlt
        have : carryReal j.val v - (k : ℝ) < 0 := hs.mp (by linarith)
        linarith
    exact le_antisymm ((hle_iff _ hu1).1 le_rfl) ((hle_iff _ hv1).2 le_rfl)
  obtain ⟨F, hFmem, hFcard⟩ := hSign f hf S label hdet
  refine ⟨F.filter (fun e => ∀ j : Fin R, e j < R ^ 2), ?_, ?_, ?_⟩
  · intro e he
    exact (Finset.mem_filter.1 he).2
  · intro r h hr hh
    rw [Finset.mem_filter]
    refine ⟨?_, fun j => carryEntry_lt hr hh j.isLt⟩
    have hS : carryParam r h ∈ S := fun j => carryReal_nonneg_and_lt hr hh j.isLt
    have heq : label (carryParam r h) = carryVec r h R := by
      funext j
      exact floor_carryReal_param hr
    rw [← heq]
    exact hFmem _ hS
  · have hfilt : (F.filter (fun e => ∀ j : Fin R, e j < R ^ 2)).card ≤ F.card :=
      Finset.card_filter_le _ _
    have hq_eq : q = R ^ 3 := by dsimp [q]; ring
    have hq1 : q + 1 ≤ 2 * R ^ 3 := by
      rw [hq_eq]
      have : 1 ≤ R ^ 3 := Nat.one_le_pow 3 R hR
      omega
    have hpow : (q + 1) ^ 4 ≤ (2 * R ^ 3) ^ 4 := Nat.pow_le_pow_left hq1 4
    have hcalc : ((3 + 2) * (q + 1) ^ (3 + 1)) ^ 2 ≤ 6400 * R ^ 24 := by
      calc ((3 + 2) * (q + 1) ^ (3 + 1)) ^ 2
          = (5 * (q + 1) ^ 4) ^ 2 := by ring
        _ ≤ (5 * (2 * R ^ 3) ^ 4) ^ 2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 5 hpow) 2
        _ = 6400 * R ^ 24 := by ring
    exact hfilt.trans (hFcard.trans hcalc)

/-- Fractional part of `Z / p` equals `((Z : ZMod p).val : ℝ) / p`. -/
lemma fract_int_div_eq_zmod_val {p : ℕ} [NeZero p] (Z : ℤ) :
    Int.fract ((Z : ℝ) / (p : ℝ)) = ((Z : ZMod p).val : ℝ) / (p : ℝ) := by
  set r : ℕ := (Z : ZMod p).val
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast NeZero.pos p
  have hr_lt : r < p := ZMod.val_lt _
  have hz : ((Z - (r : ℤ) : ℤ) : ZMod p) = 0 := by
    push_cast
    simp [r]
  have hdvd : (p : ℤ) ∣ Z - (r : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hz
  obtain ⟨q, hq⟩ := hdvd
  have hZ : (Z : ℝ) / (p : ℝ) = (r : ℝ) / (p : ℝ) + (q : ℝ) := by
    have hqR : (Z : ℝ) - (r : ℝ) = (p : ℝ) * (q : ℝ) := by exact_mod_cast hq
    field_simp [hp_pos.ne']
    linarith
  rw [hZ, Int.fract_add_intCast, Int.fract_eq_self]
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one hp_pos]
  exact_mod_cast hr_lt

/-- Exact good-label criterion (Section 7.2, equations (7.5)–(7.6)). -/
lemma good_label_criterion
    {p : ℕ} (hp : Nat.Prime p) (_hp2 : p ≠ 2)
    {d n ε : ℕ} (hd1 : 1 ≤ d) (hdp : d < p) (hn1 : 2 ≤ n) (hnp : n ≤ 2 * p - 3)
    (hε : ε ≤ 1) :
    letI : Fact p.Prime := ⟨hp⟩
    let σ : ℕ := n % 2
    let H : ℕ := (n + σ) / 2
    let Tval : ℕ := ((((H : ZMod p) + (d : ZMod p) ^ 2) * (2 * (d : ZMod p))⁻¹)).val
    (∃ t u : ℕ, t < p ∧ u < p ∧
      (cp p t : ℤ) - (cp p u : ℤ) =
        (d : ℤ) + (p : ℤ) * (n : ℤ) - (ε : ℤ) * (Q p : ℤ)) ↔
    ((Tval < d ↔ σ = 1) ∧ (Tval ^ 2 % p < H ↔ ε = 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  intro σ H Tval
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hσ_le : σ ≤ 1 := by dsimp [σ]; omega
  have h2H : 2 * H = n + σ := by dsimp [H, σ]; omega
  have hH1 : 1 ≤ H := by omega
  have hHp : H < p := by omega
  have hpZ0 : (p : ZMod p) = 0 := ZMod.natCast_self p
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 h0
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hd_ne : (d : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ d := (ZMod.natCast_eq_zero_iff d p).1 h0
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have h2d_ne : (2 * (d : ZMod p)) ≠ 0 := mul_ne_zero h2_ne hd_ne
  have hTlt : Tval < p := ZMod.val_lt _
  have hTcast : (Tval : ZMod p) = ((H : ZMod p) + (d : ZMod p) ^ 2) * (2 * (d : ZMod p))⁻¹ := by
    dsimp [Tval]
    exact ZMod.natCast_zmod_val _
  have h2dT : (2 * (d : ZMod p)) * (Tval : ZMod p) = (H : ZMod p) + (d : ZMod p) ^ 2 := by
    rw [hTcast]
    field_simp [h2d_ne]
  constructor
  · rintro ⟨t, u, htp, hup, heq⟩
    have hdiff_eq : ((t : ℤ) - (u : ℤ)) +
        2 * (p : ℤ) * (((t ^ 2 % p : ℕ) : ℤ) - ((u ^ 2 % p : ℕ) : ℤ)) =
        (d : ℤ) + (p : ℤ) * (n : ℤ) - (ε : ℤ) * (2 * (p : ℤ) ^ 2) := by
      unfold cp Q at heq
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at heq
      linarith
    have hdvd_tu : (p : ℤ) ∣ ((t : ℤ) - (u : ℤ) - (d : ℤ)) := by
      refine ⟨(n : ℤ) - 2 * (ε : ℤ) * (p : ℤ) -
        2 * (((t ^ 2 % p : ℕ) : ℤ) - ((u ^ 2 % p : ℕ) : ℤ)), ?_⟩
      linarith
    obtain ⟨k, hk⟩ := hdvd_tu
    have hk_cases : k = 0 ∨ k = -1 := by
      have hlo : -((p : ℤ) * 2) < (t : ℤ) - (u : ℤ) - (d : ℤ) := by omega
      have hhi : (t : ℤ) - (u : ℤ) - (d : ℤ) < (p : ℤ) := by omega
      have hk_lo : -2 < k := by nlinarith
      have hk_hi : k < 1 := by nlinarith
      omega
    set σ' : ℕ := if t < d then 1 else 0
    have htu_eq : (t : ℤ) - (u : ℤ) = (d : ℤ) - (p : ℤ) * (σ' : ℤ) := by
      rcases hk_cases with rfl | rfl
      · have htd : d ≤ t := by omega
        have : σ' = 0 := ite_eq_right (by omega)
        rw [this]; simp; linarith
      · have htd : t < d := by omega
        have : σ' = 1 := ite_eq_left htd
        rw [this]; simp; linarith
    have hmid : (n : ℤ) + (σ' : ℤ) =
        2 * ((((t ^ 2 % p : ℕ) : ℤ) - ((u ^ 2 % p : ℕ) : ℤ)) + (ε : ℤ) * (p : ℤ)) := by
      have hp0 : (p : ℤ) ≠ 0 := by omega
      apply mul_left_cancel₀ hp0
      linarith
    have hσ'_eq : σ' = σ := by
      have : (n + σ') % 2 = 0 := by omega
      dsimp [σ]
      have : σ' ≤ 1 := by dsimp [σ']; split_ifs <;> omega
      omega
    have hquad_eq : ((t ^ 2 % p : ℕ) : ℤ) - ((u ^ 2 % p : ℕ) : ℤ) =
        (H : ℤ) - (ε : ℤ) * (p : ℤ) := by
      linarith
    have htu_zmod : (t : ZMod p) - (u : ZMod p) = (d : ZMod p) := by
      have hcast := congr_arg (Int.cast : ℤ → ZMod p) htu_eq
      push_cast at hcast
      simpa [hpZ0] using hcast
    have hsq_zmod : (t : ZMod p) ^ 2 - (u : ZMod p) ^ 2 = (H : ZMod p) := by
      have hcast := congr_arg (Int.cast : ℤ → ZMod p) hquad_eq
      push_cast at hcast
      simpa [hpZ0] using hcast
    have h2dt : (2 * (d : ZMod p)) * (t : ZMod p) = (H : ZMod p) + (d : ZMod p) ^ 2 := by
      have hu_eq : (u : ZMod p) = (t : ZMod p) - (d : ZMod p) := by
        linear_combination -htu_zmod
      rw [hu_eq] at hsq_zmod
      linear_combination hsq_zmod
    have ht_zmod : (t : ZMod p) = (Tval : ZMod p) := by
      apply mul_left_cancel₀ h2d_ne
      rw [h2dt, h2dT]
    have ht_eq : t = Tval := by
      have h1 := congr_arg ZMod.val ht_zmod
      rw [ZMod.val_natCast_of_lt htp, ZMod.val_natCast_of_lt hTlt] at h1
      exact h1
    subst ht_eq
    refine ⟨?_, ?_⟩
    · dsimp [σ'] at hσ'_eq
      split_ifs at hσ'_eq with h
      · exact ⟨fun _ => hσ'_eq.symm, fun _ => h⟩
      · exact ⟨fun h' => absurd h' h, fun h1 => by omega⟩
    · have hu2lt : u ^ 2 % p < p := Nat.mod_lt _ (by omega)
      constructor
      · intro hlt
        by_contra hne
        have hε0 : ε = 0 := by omega
        rw [hε0] at hquad_eq
        omega
      · intro hε1
        rw [hε1] at hquad_eq
        omega
  · rintro ⟨hσ_iff, hε_iff⟩
    refine ⟨Tval, Tval + p * σ - d, hTlt, ?_, ?_⟩
    · by_cases h1 : σ = 1
      · have htd : Tval < d := hσ_iff.2 h1
        rw [h1]; omega
      · have h0 : σ = 0 := by omega
        have htd : d ≤ Tval := by
          by_contra hlt
          exact h1 (hσ_iff.1 (by omega))
        rw [h0]; omega
    · set u : ℕ := Tval + p * σ - d
      have htu_eq : (Tval : ℤ) - (u : ℤ) = (d : ℤ) - (p : ℤ) * (σ : ℤ) := by
        dsimp [u]
        by_cases h1 : σ = 1
        · have htd : Tval < d := hσ_iff.2 h1
          rw [h1]; omega
        · have h0 : σ = 0 := by omega
          have htd : d ≤ Tval := by
            by_contra hlt
            exact h1 (hσ_iff.1 (by omega))
          rw [h0]; omega
      have htu_zmod : (u : ZMod p) = (Tval : ZMod p) - (d : ZMod p) := by
        have hcast := congr_arg (Int.cast : ℤ → ZMod p) htu_eq
        push_cast at hcast
        rw [hpZ0, zero_mul, sub_zero] at hcast
        linear_combination -hcast
      have hsq_zmod : (Tval : ZMod p) ^ 2 - (u : ZMod p) ^ 2 = (H : ZMod p) := by
        rw [htu_zmod]
        linear_combination h2dT
      have hdvd : (p : ℤ) ∣ (((Tval ^ 2 % p : ℕ) : ℤ) - ((u ^ 2 % p : ℕ) : ℤ) - (H : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        linear_combination hsq_zmod
      obtain ⟨k, hk⟩ := hdvd
      have ht2 : Tval ^ 2 % p < p := Nat.mod_lt _ (by omega)
      have hu2 : u ^ 2 % p < p := Nat.mod_lt _ (by omega)
      have hk_cases : k = 0 ∨ k = -1 := by
        have hlo : -((p : ℤ) * 2) <
            ((Tval ^ 2 % p : ℕ) : ℤ) - ((u ^ 2 % p : ℕ) : ℤ) - (H : ℤ) := by omega
        have hhi : ((Tval ^ 2 % p : ℕ) : ℤ) - ((u ^ 2 % p : ℕ) : ℤ) - (H : ℤ) < (p : ℤ) := by
          omega
        have hk_lo : -2 < k := by nlinarith
        have hk_hi : k < 1 := by nlinarith
        omega
      have hquad_eq : ((Tval ^ 2 % p : ℕ) : ℤ) - ((u ^ 2 % p : ℕ) : ℤ) =
          (H : ℤ) - (ε : ℤ) * (p : ℤ) := by
        rcases hk_cases with rfl | rfl
        · have hge : H ≤ Tval ^ 2 % p := by omega
          have hε0 : ε = 0 := by
            by_contra hne
            have h1 : ε = 1 := by omega
            have := hε_iff.2 h1
            omega
          rw [hε0, Nat.cast_zero, zero_mul, sub_zero]
          linarith
        · have hlt : Tval ^ 2 % p < H := by omega
          have hε1 : ε = 1 := hε_iff.1 hlt
          rw [hε1, Nat.cast_one, one_mul]
          linarith
      have hcp_T : (cp p Tval : ℤ) = (Tval : ℤ) + 2 * (p : ℤ) * ((Tval ^ 2 % p : ℕ) : ℤ) := by
        unfold cp; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      have hcp_u : (cp p u : ℤ) = (u : ℤ) + 2 * (p : ℤ) * ((u ^ 2 % p : ℕ) : ℤ) := by
        unfold cp; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      have hQp : (Q p : ℤ) = 2 * (p : ℤ) ^ 2 := by
        unfold Q; rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have h2HZ : 2 * (H : ℤ) = (n : ℤ) + (σ : ℤ) := by exact_mod_cast h2H
      rw [hcp_T, hcp_u, hQp]
      linear_combination htu_eq + 2 * (p : ℤ) * hquad_eq + (p : ℤ) * h2HZ

/- #### Section 7.3: Counting good-label matrices via Lemma 2.2 -/

private lemma isAffine_linear {d : ℕ} (a : Fin d → ℝ) :
    IsAffine (fun v => ∑ k : Fin d, a k * v k) :=
  ⟨0, a, fun v => by simp⟩

/-- Parity bit `σ_{jℓ}` determined solely by carry vector `e` and parity triple `(pm, pA, pB)`. -/
private def sigmaFn (L : CoverAlphabet) (K R : ℕ) (e : Fin R → ℕ)
    (pm pA pB : Fin 2) (j : Fin R) (ℓ : Fin L.b) : ℕ :=
  (pm.val + pA.val * j.val + K * j.val ^ 2 + pB.val * e j + L.δ ℓ) % 2

/-- The five integer features `F_{jℓ} = (1, j, j^2, e_j, δ_ℓ - σ_{jℓ})` (7.7). -/
private def featVec (L : CoverAlphabet) (K R : ℕ) (e : Fin R → ℕ)
    (pm pA pB : Fin 2) (j : Fin R) (ℓ : Fin L.b) : Fin 5 → ℤ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => (j.val : ℤ)
  | ⟨2, _⟩ => ((j.val ^ 2 : ℕ) : ℤ)
  | ⟨3, _⟩ => (e j : ℤ)
  | ⟨4, _⟩ => (L.δ ℓ : ℤ) - (sigmaFn L K R e pm pA pB j ℓ : ℤ)

private lemma featVec_abs_le {L : CoverAlphabet} {K R : ℕ} (hR : 1 ≤ R)
    {e : Fin R → ℕ} (he : ∀ j, e j < R ^ 2) (pm pA pB : Fin 2)
    (j : Fin R) (ℓ : Fin L.b) (a : Fin 5) :
    |(featVec L K R e pm pA pB j ℓ a : ℝ)| ≤ (((L.M + 2) * R ^ 2 : ℕ) : ℝ) := by
  set Mnat : ℕ := (L.M + 2) * R ^ 2
  have h1 : 1 ≤ R ^ 2 := Nat.one_le_pow 2 R hR
  have hj : j.val < R := j.isLt
  have hj2 : j.val ^ 2 < R ^ 2 := Nat.pow_lt_pow_left hj (by norm_num)
  have hej : e j < R ^ 2 := he j
  have hδ : L.δ ℓ ≤ L.M := L.hδ ℓ
  have hσ : sigmaFn L K R e pm pA pB j ℓ ≤ 1 := by unfold sigmaFn; omega
  have hR2_le : R ^ 2 ≤ Mnat := Nat.le_mul_of_pos_left _ (by omega)
  have hM2_le : L.M + 2 ≤ Mnat := Nat.le_mul_of_pos_right _ (by omega)
  have hR_le : R ≤ R ^ 2 := by nlinarith
  have hgoalZ : |featVec L K R e pm pA pB j ℓ a| ≤ (Mnat : ℤ) := by
    fin_cases a <;> simp only [featVec]
    · norm_num; omega
    · rw [abs_of_nonneg (by positivity)]; omega
    · rw [abs_of_nonneg (by positivity)]; omega
    · rw [abs_of_nonneg (by positivity)]; omega
    · rw [abs_le]; constructor <;> omega
  exact_mod_cast hgoalZ

private def coeffLin (F : Fin 5 → ℤ) : Fin 36 → ℝ :=
  fun k => if h : k.val < 5 then (F ⟨k.val, h⟩ : ℝ) else 0

private def coeffQuad (F : Fin 5 → ℤ) : Fin 36 → ℝ :=
  fun k =>
    if h : 5 ≤ k.val ∧ k.val < 30 then
      ((F ⟨(k.val - 5) / 5, by omega⟩ * F ⟨(k.val - 5) % 5, by omega⟩ : ℤ) : ℝ)
    else 0

private def coeffHeight (F : Fin 5 → ℤ) : Fin 36 → ℝ :=
  fun k => if h : 30 ≤ k.val ∧ k.val < 35 then (F ⟨k.val - 30, by omega⟩ : ℝ) else 0

private def coeffD : Fin 36 → ℝ :=
  fun k => if k.val = 35 then 1 else 0

private def linForm (F : Fin 5 → ℤ) (v : Fin 36 → ℝ) : ℝ :=
  ∑ k : Fin 36, coeffLin F k * v k

private def quadForm (F : Fin 5 → ℤ) (v : Fin 36 → ℝ) : ℝ :=
  ∑ k : Fin 36, coeffQuad F k * v k

private def heightForm (F : Fin 5 → ℤ) (v : Fin 36 → ℝ) : ℝ :=
  ∑ k : Fin 36, coeffHeight F k * v k

private def dForm (v : Fin 36 → ℝ) : ℝ :=
  ∑ k : Fin 36, coeffD k * v k

private lemma linForm_eq (F : Fin 5 → ℤ) (v : Fin 36 → ℝ) :
    linForm F v = ∑ a : Fin 5, (F a : ℝ) * v ⟨a.val, by omega⟩ := by
  unfold linForm coeffLin
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin 36 => k.val < 5)]
  have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin 36 => ¬ k.val < 5),
      (if h : k.val < 5 then (F ⟨k.val, h⟩ : ℝ) else 0) * v k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hnot : ¬ k.val < 5 := (Finset.mem_filter.1 hk).2
    simp [hnot]
  rw [hzero, add_zero]
  symm
  refine Finset.sum_nbij (fun a : Fin 5 => (⟨a.val, by omega⟩ : Fin 36)) ?_ ?_ ?_ ?_
  · intro a _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, a.isLt⟩
  · intro a₁ _ a₂ _ h; ext; simpa using congr_arg Fin.val h
  · intro k hk
    have hlt : k.val < 5 := (Finset.mem_filter.1 hk).2
    exact ⟨⟨k.val, hlt⟩, Finset.mem_univ _, by ext; rfl⟩
  · intro a _; simp [a.isLt]

private lemma heightForm_eq (F : Fin 5 → ℤ) (v : Fin 36 → ℝ) :
    heightForm F v = ∑ a : Fin 5, (F a : ℝ) * v ⟨30 + a.val, by omega⟩ := by
  unfold heightForm coeffHeight
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun k : Fin 36 => 30 ≤ k.val ∧ k.val < 35)]
  have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin 36 => ¬ (30 ≤ k.val ∧ k.val < 35)),
      (if h : 30 ≤ k.val ∧ k.val < 35 then (F ⟨k.val - 30, by omega⟩ : ℝ) else 0) * v k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hnot : ¬ (30 ≤ k.val ∧ k.val < 35) := (Finset.mem_filter.1 hk).2
    simp [hnot]
  rw [hzero, add_zero]
  symm
  refine Finset.sum_nbij (fun a : Fin 5 => (⟨30 + a.val, by omega⟩ : Fin 36)) ?_ ?_ ?_ ?_
  · intro a _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega⟩
  · intro a₁ _ a₂ _ h; ext; have := congr_arg Fin.val h; dsimp at this; omega
  · intro k hk
    have hlt : 30 ≤ k.val ∧ k.val < 35 := (Finset.mem_filter.1 hk).2
    exact ⟨⟨k.val - 30, by omega⟩, Finset.mem_univ _, by ext; dsimp; omega⟩
  · intro a _
    have hcond : 30 ≤ 30 + a.val ∧ 30 + a.val < 35 := by omega
    simp [hcond]

private lemma quadForm_eq (F : Fin 5 → ℤ) (v : Fin 36 → ℝ) :
    quadForm F v = ∑ a : Fin 5, ∑ b : Fin 5,
      ((F a * F b : ℤ) : ℝ) * v ⟨5 + 5 * a.val + b.val, by omega⟩ := by
  unfold quadForm coeffQuad
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun k : Fin 36 => 5 ≤ k.val ∧ k.val < 30)]
  have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin 36 => ¬ (5 ≤ k.val ∧ k.val < 30)),
      (if h : 5 ≤ k.val ∧ k.val < 30 then
        ((F ⟨(k.val - 5) / 5, by omega⟩ * F ⟨(k.val - 5) % 5, by omega⟩ : ℤ) : ℝ)
      else 0) * v k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hnot : ¬ (5 ≤ k.val ∧ k.val < 30) := (Finset.mem_filter.1 hk).2
    simp [hnot]
  rw [hzero, add_zero]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij
    (fun ab : Fin 5 × Fin 5 => (⟨5 + 5 * ab.1.val + ab.2.val, by omega⟩ : Fin 36))
    ?_ ?_ ?_ ?_
  · intro ab _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega⟩
  · intro ab₁ _ ab₂ _ h
    have hv := congr_arg Fin.val h
    dsimp at hv
    ext <;> omega
  · intro k hk
    have hlt : 5 ≤ k.val ∧ k.val < 30 := (Finset.mem_filter.1 hk).2
    refine ⟨(⟨(k.val - 5) / 5, by omega⟩, ⟨(k.val - 5) % 5, by omega⟩),
      Finset.mem_univ _, ?_⟩
    ext; dsimp; omega
  · intro ab _
    have hcond : 5 ≤ 5 + 5 * ab.1.val + ab.2.val ∧ 5 + 5 * ab.1.val + ab.2.val < 30 := by omega
    have h1 : (⟨(5 + 5 * ab.1.val + ab.2.val - 5) / 5, by omega⟩ : Fin 5) = ab.1 := by
      ext; dsimp; omega
    have h2 : (⟨(5 + 5 * ab.1.val + ab.2.val - 5) % 5, by omega⟩ : Fin 5) = ab.2 := by
      ext; dsimp; omega
    dsimp only
    rw [dite_eq_left hcond, h1, h2]

private lemma dForm_eq (v : Fin 36 → ℝ) : dForm v = v ⟨35, by omega⟩ := by
  unfold dForm coeffD
  rw [Finset.sum_eq_single ⟨35, by omega⟩]
  · simp
  · intro k _ hk
    have : k.val ≠ 35 := fun h => hk (Fin.ext h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Good-label matrix produced from a 36-dimensional real parameter vector `v`. -/
private noncomputable def goodMat (L : CoverAlphabet) (K R : ℕ) (e : Fin R → ℕ)
    (pm pA pB : Fin 2) (v : Fin 36 → ℝ) : Fin R → Finset (Fin L.b) :=
  fun j => Finset.univ.filter fun ℓ =>
    (Int.fract (linForm (featVec L K R e pm pA pB j ℓ) v) < dForm v ↔
      sigmaFn L K R e pm pA pB j ℓ = 1) ∧
    (Int.fract (quadForm (featVec L K R e pm pA pB j ℓ) v) <
      heightForm (featVec L K R e pm pA pB j ℓ) v ↔ L.ε ℓ = 1)

private lemma pow_bound_37 (c R : ℕ) :
    (38 * (c * R ^ 5) ^ 37) ^ 2 = (38 * c ^ 37) ^ 2 * R ^ 370 := by
  rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  ring

private lemma mul_pow_394 (c m : ℕ) :
    (6400 * m ^ 24 * 8) * (c * m ^ 370) = (6400 * 8 * c) * m ^ 394 := by
  calc (6400 * m ^ 24 * 8) * (c * m ^ 370)
      = (6400 * 8 * c) * (m ^ 24 * m ^ 370) := by ring
    _ = (6400 * 8 * c) * m ^ (24 + 370) := by rw [← pow_add]
    _ = (6400 * 8 * c) * m ^ 394 := by rw [show 24 + 370 = 394 by norm_num]

/-- Bounding the number of good-label matrices for fixed carries and parity bits via Lemma 2.2. -/
private lemma exists_fixed_carry_matrices
    (hFrac : ∀ {d t B : ℕ} {α : Type} (f g : Fin t → (Fin d → ℝ) → ℝ),
      (∀ i, IsAffine (f i)) → (∀ i, IsAffine (g i)) →
      ∀ (S : Set (Fin d → ℝ)), (∀ v ∈ S, ∀ i, |f i v| ≤ B) →
      ∀ (label : (Fin d → ℝ) → α),
      (∀ u ∈ S, ∀ v ∈ S,
        (∀ i, Int.fract (f i u) < g i u ↔ Int.fract (f i v) < g i v) →
        label u = label v) →
      ∃ F : Finset α, (∀ v ∈ S, label v ∈ F) ∧
        F.card ≤ ((d + 2) * (2 * t * (2 * B + 1) + 1) ^ (d + 1)) ^ 2)
    (L : CoverAlphabet) (K R : ℕ) (hR : 1 ≤ R)
    (e : Fin R → ℕ) (he : ∀ j, e j < R ^ 2) (pm pA pB : Fin 2) :
    let S36 : Set (Fin 36 → ℝ) := {v | ∀ k : Fin 36, k.val < 30 → 0 ≤ v k ∧ v k ≤ 1}
    ∃ F : Finset (Fin R → Finset (Fin L.b)),
      (∀ v ∈ S36, goodMat L K R e pm pA pB v ∈ F) ∧
      F.card ≤ (38 * (292 * L.b * (L.M + 2) ^ 2 + 1) ^ 37) ^ 2 * R ^ 370 := by
  intro S36
  have hb0 : 0 < L.b := by have := L.hb; omega
  have hRb : 0 < R * L.b := Nat.mul_pos (by omega) hb0
  let t : ℕ := 2 * (R * L.b)
  let B : ℕ := 36 * ((L.M + 2) * R ^ 2) ^ 2
  let jOf : Fin t → Fin R := fun i => ⟨(i.val % (R * L.b)) / L.b, by
    have hlt : i.val % (R * L.b) < R * L.b := Nat.mod_lt _ hRb
    have hlt' : i.val % (R * L.b) < L.b * R := by rw [mul_comm L.b R]; exact hlt
    exact Nat.div_lt_of_lt_mul hlt'⟩
  let ℓOf : Fin t → Fin L.b := fun i => ⟨(i.val % (R * L.b)) % L.b, Nat.mod_lt _ hb0⟩
  let f : Fin t → (Fin 36 → ℝ) → ℝ := fun i v =>
    if i.val / (R * L.b) = 0 then
      linForm (featVec L K R e pm pA pB (jOf i) (ℓOf i)) v
    else
      quadForm (featVec L K R e pm pA pB (jOf i) (ℓOf i)) v
  let g : Fin t → (Fin 36 → ℝ) → ℝ := fun i v =>
    if i.val / (R * L.b) = 0 then
      dForm v
    else
      heightForm (featVec L K R e pm pA pB (jOf i) (ℓOf i)) v
  have hf : ∀ i, IsAffine (f i) := by
    intro i; dsimp [f]; split_ifs <;> exact isAffine_linear _
  have hg : ∀ i, IsAffine (g i) := by
    intro i; dsimp [g]; split_ifs <;> exact isAffine_linear _
  have hbound : ∀ v ∈ S36, ∀ i, |f i v| ≤ (B : ℝ) := by
    intro v hv i
    set Mfeat : ℝ := (((L.M + 2) * R ^ 2 : ℕ) : ℝ)
    have hM1 : (1 : ℝ) ≤ Mfeat := by
      have hnat : 1 ≤ (L.M + 2) * R ^ 2 := by
        have := Nat.one_le_pow 2 R hR; nlinarith
      dsimp [Mfeat]
      exact_mod_cast hnat
    have hB_eq : (B : ℝ) = (36 : ℝ) * Mfeat ^ 2 := by
      dsimp [B, Mfeat]; push_cast; ring
    rw [hB_eq]
    have hsum_le : ∀ (c : Fin 36 → ℝ),
        (∀ k : Fin 36, |c k * v k| ≤ Mfeat ^ 2) →
        |∑ k : Fin 36, c k * v k| ≤ (36 : ℝ) * Mfeat ^ 2 := by
      intro c hc
      calc |∑ k : Fin 36, c k * v k|
          ≤ ∑ k : Fin 36, |c k * v k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin 36, Mfeat ^ 2 := Finset.sum_le_sum (fun k _ => hc k)
        _ = (36 : ℝ) * Mfeat ^ 2 := by simp
    dsimp [f]
    split_ifs
    · apply hsum_le
      intro k
      dsimp [coeffLin]
      split_ifs with hk
      · have hvk : |v k| ≤ 1 := by
          have := hv k (by omega)
          rw [abs_le]; constructor <;> linarith
        have hF : |(featVec L K R e pm pA pB (jOf i) (ℓOf i) ⟨k.val, hk⟩ : ℝ)| ≤ Mfeat :=
          featVec_abs_le hR he pm pA pB _ _ _
        rw [abs_mul]
        calc _ ≤ Mfeat * 1 := mul_le_mul hF hvk (abs_nonneg _) (by linarith)
          _ = Mfeat := mul_one _
          _ ≤ Mfeat ^ 2 := by nlinarith
      · simp; positivity
    · apply hsum_le
      intro k
      dsimp [coeffQuad]
      split_ifs with hk
      · have hvk : |v k| ≤ 1 := by
          have := hv k (by omega)
          rw [abs_le]; constructor <;> linarith
        have hF1 : |(featVec L K R e pm pA pB (jOf i) (ℓOf i)
            ⟨(k.val - 5) / 5, by omega⟩ : ℝ)| ≤ Mfeat :=
          featVec_abs_le hR he pm pA pB _ _ _
        have hF2 : |(featVec L K R e pm pA pB (jOf i) (ℓOf i)
            ⟨(k.val - 5) % 5, by omega⟩ : ℝ)| ≤ Mfeat :=
          featVec_abs_le hR he pm pA pB _ _ _
        rw [abs_mul, Int.cast_mul, abs_mul]
        have hprod : |(featVec L K R e pm pA pB (jOf i) (ℓOf i)
            ⟨(k.val - 5) / 5, by omega⟩ : ℝ)| *
            |(featVec L K R e pm pA pB (jOf i) (ℓOf i)
            ⟨(k.val - 5) % 5, by omega⟩ : ℝ)| ≤ Mfeat ^ 2 := by
          rw [sq]; exact mul_le_mul hF1 hF2 (abs_nonneg _) (by linarith)
        calc _ ≤ Mfeat ^ 2 * 1 := mul_le_mul hprod hvk (abs_nonneg _) (by positivity)
          _ = Mfeat ^ 2 := mul_one _
      · simp; positivity
  have hdet : ∀ u ∈ S36, ∀ v ∈ S36,
      (∀ i, Int.fract (f i u) < g i u ↔ Int.fract (f i v) < g i v) →
      goodMat L K R e pm pA pB u = goodMat L K R e pm pA pB v := by
    intro u _ v _ hcmp
    funext j
    ext ℓ
    simp only [goodMat, Finset.mem_filter, Finset.mem_univ, true_and]
    have hrem_lt : j.val * L.b + ℓ.val < R * L.b := by
      have hj : j.val + 1 ≤ R := j.isLt
      have hℓ : ℓ.val < L.b := ℓ.isLt
      nlinarith
    have hidx0 : j.val * L.b + ℓ.val < t := by dsimp [t]; omega
    have hidx1 : R * L.b + (j.val * L.b + ℓ.val) < t := by dsimp [t]; omega
    let i0 : Fin t := ⟨j.val * L.b + ℓ.val, hidx0⟩
    let i1 : Fin t := ⟨R * L.b + (j.val * L.b + ℓ.val), hidx1⟩
    have hj0 : jOf i0 = j := by
      ext; dsimp [jOf, i0]
      rw [Nat.mod_eq_of_lt hrem_lt, mul_comm j.val, Nat.mul_add_div hb0,
        Nat.div_eq_of_lt ℓ.isLt, add_zero]
    have hℓ0 : ℓOf i0 = ℓ := by
      ext; dsimp [ℓOf, i0]
      rw [Nat.mod_eq_of_lt hrem_lt, mul_comm j.val, Nat.mul_add_mod, Nat.mod_eq_of_lt ℓ.isLt]
    have hj1 : jOf i1 = j := by
      ext; dsimp [jOf, i1]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt hrem_lt, mul_comm j.val, Nat.mul_add_div hb0,
        Nat.div_eq_of_lt ℓ.isLt, add_zero]
    have hℓ1 : ℓOf i1 = ℓ := by
      ext; dsimp [ℓOf, i1]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt hrem_lt, mul_comm j.val, Nat.mul_add_mod,
        Nat.mod_eq_of_lt ℓ.isLt]
    have hdiv0 : i0.val / (R * L.b) = 0 := Nat.div_eq_of_lt hrem_lt
    have hdiv1 : i1.val / (R * L.b) ≠ 0 := by
      dsimp [i1]; rw [Nat.add_div_left _ hRb]; exact Nat.succ_ne_zero _
    have hc0 := hcmp i0
    dsimp [f, g] at hc0
    rw [ite_eq_left hdiv0, ite_eq_left hdiv0, ite_eq_left hdiv0, ite_eq_left hdiv0, hj0, hℓ0] at hc0
    have hc1 := hcmp i1
    dsimp [f, g] at hc1
    rw [ite_eq_right hdiv1, ite_eq_right hdiv1, ite_eq_right hdiv1, ite_eq_right hdiv1, hj1, hℓ1] at hc1
    rw [hc0, hc1]
  obtain ⟨F, hFmem, hFcard⟩ := hFrac f g hf hg S36 hbound (goodMat L K R e pm pA pB) hdet
  refine ⟨F, hFmem, ?_⟩
  have hR1 : 1 ≤ R ^ 4 := Nat.one_le_pow 4 R hR
  have hR5 : 1 ≤ R ^ 5 := Nat.one_le_pow 5 R hR
  have hM2 : 1 ≤ (L.M + 2) ^ 2 := Nat.one_le_pow 2 (L.M + 2) (by omega)
  have hinner : 2 * t * (2 * B + 1) + 1 ≤ (292 * L.b * (L.M + 2) ^ 2 + 1) * R ^ 5 := by
    have hB_eq : B = 36 * (L.M + 2) ^ 2 * R ^ 4 := by dsimp [B]; ring
    have ht_eq : t = 2 * L.b * R := by dsimp [t]; ring
    rw [hB_eq, ht_eq]
    have h2B1 : 2 * (36 * (L.M + 2) ^ 2 * R ^ 4) + 1 ≤ 73 * (L.M + 2) ^ 2 * R ^ 4 := by
      have : 1 ≤ (L.M + 2) ^ 2 * R ^ 4 := Nat.mul_pos (by omega) (by omega)
      linarith
    have hmul : 2 * (2 * L.b * R) * (2 * (36 * (L.M + 2) ^ 2 * R ^ 4) + 1) ≤
        292 * L.b * (L.M + 2) ^ 2 * R ^ 5 := by
      calc 2 * (2 * L.b * R) * (2 * (36 * (L.M + 2) ^ 2 * R ^ 4) + 1)
          ≤ 2 * (2 * L.b * R) * (73 * (L.M + 2) ^ 2 * R ^ 4) :=
            Nat.mul_le_mul_left _ h2B1
        _ = 292 * L.b * (L.M + 2) ^ 2 * R ^ 5 := by ring
    calc 2 * (2 * L.b * R) * (2 * (36 * (L.M + 2) ^ 2 * R ^ 4) + 1) + 1
        ≤ 292 * L.b * (L.M + 2) ^ 2 * R ^ 5 + R ^ 5 := Nat.add_le_add hmul hR5
      _ = (292 * L.b * (L.M + 2) ^ 2 + 1) * R ^ 5 := by ring
  have hpow := Nat.pow_le_pow_left hinner 37
  have hfinal : ((36 + 2) * (2 * t * (2 * B + 1) + 1) ^ (36 + 1)) ^ 2 ≤
      (38 * (292 * L.b * (L.M + 2) ^ 2 + 1) ^ 37) ^ 2 * R ^ 370 := by
    rw [show 36 + 2 = 38 by norm_num, show 36 + 1 = 37 by norm_num]
    calc (38 * (2 * t * (2 * B + 1) + 1) ^ 37) ^ 2
        ≤ (38 * ((292 * L.b * (L.M + 2) ^ 2 + 1) * R ^ 5) ^ 37) ^ 2 :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_left 38 hpow) 2
      _ = (38 * (292 * L.b * (L.M + 2) ^ 2 + 1) ^ 37) ^ 2 * R ^ 370 := pow_bound_37 _ R
  exact hFcard.trans hfinal

/-- Real parameter vector in `Fin 36 → ℝ` realizing the exact good-label matrix for a window
`(p, r, h, T, x)`. -/
private noncomputable def windowParam (K p r h m₀ d : ℕ) (_hp : 1 ≤ p) : Fin 36 → ℝ :=
  letI : NeZero p := ⟨by omega⟩
  let A : ℕ := 2 * K * (r + h)
  let B : ℕ := K * r
  let ρ : ZMod p := (4 * (d : ZMod p))⁻¹
  let c : Fin 5 → ZMod p :=
    ![ρ * ((m₀ : ZMod p) + 2 * (d : ZMod p) ^ 2), -ρ * (A : ZMod p),
      -ρ * (K : ZMod p), ρ * (B : ZMod p), -ρ]
  let wH : Fin 5 → ℝ :=
    ![(m₀ : ℝ) / (2 * (p : ℝ)), -(A : ℝ) / (2 * (p : ℝ)),
      -(K : ℝ) / (2 * (p : ℝ)), (B : ℝ) / (2 * (p : ℝ)), -1 / (2 * (p : ℝ))]
  fun k =>
    if h1 : k.val < 5 then
      ((c ⟨k.val, h1⟩).val : ℝ) / (p : ℝ)
    else if h2 : k.val < 30 then
      (((c ⟨(k.val - 5) / 5, by omega⟩ * c ⟨(k.val - 5) % 5, by omega⟩)).val : ℝ) / (p : ℝ)
    else if h3 : k.val < 35 then
      wH ⟨k.val - 30, by omega⟩
    else
      (d : ℝ) / (p : ℝ)

private lemma windowParam_in_box {K p r h m₀ d : ℕ} (hp : 1 ≤ p) :
    ∀ k : Fin 36, k.val < 30 →
      0 ≤ windowParam K p r h m₀ d hp k ∧ windowParam K p r h m₀ d hp k ≤ 1 := by
  intro k hk
  have : NeZero p := ⟨by omega⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  unfold windowParam
  split_ifs
  · refine ⟨by positivity, ?_⟩
    rw [div_le_one hp_pos]
    exact_mod_cast (ZMod.val_lt _).le
  · refine ⟨by positivity, ?_⟩
    rw [div_le_one hp_pos]
    exact_mod_cast (ZMod.val_lt _).le

/-- Proposition 7.1 (Uniform periodic coverage): there exist `R ≥ 2` and a periodic word
`w : Fin R → Fin L.b` covering every window satisfying (7.1). -/
theorem exists_periodic_word
    (hSign : ∀ {d q : ℕ} {α : Type} (f : Fin q → (Fin d → ℝ) → ℝ),
      (∀ i, IsAffine (f i)) →
      ∀ (S : Set (Fin d → ℝ)) (label : (Fin d → ℝ) → α),
      (∀ u ∈ S, ∀ v ∈ S,
        (∀ i, (0 < f i u ↔ 0 < f i v) ∧ (f i u < 0 ↔ f i v < 0)) →
        label u = label v) →
      ∃ F : Finset α, (∀ v ∈ S, label v ∈ F) ∧
        F.card ≤ ((d + 2) * (q + 1) ^ (d + 1)) ^ 2)
    (hFrac : ∀ {d t B : ℕ} {α : Type} (f g : Fin t → (Fin d → ℝ) → ℝ),
      (∀ i, IsAffine (f i)) → (∀ i, IsAffine (g i)) →
      ∀ (S : Set (Fin d → ℝ)), (∀ v ∈ S, ∀ i, |f i v| ≤ B) →
      ∀ (label : (Fin d → ℝ) → α),
      (∀ u ∈ S, ∀ v ∈ S,
        (∀ i, Int.fract (f i u) < g i u ↔ Int.fract (f i v) < g i v) →
        label u = label v) →
      ∃ F : Finset α, (∀ v ∈ S, label v ∈ F) ∧
        F.card ≤ ((d + 2) * (2 * t * (2 * B + 1) + 1) ^ (d + 1)) ^ 2)
    (hHit : ∀ {b : ℕ}, 2 ≤ b → ∀ (A B : ℕ) (G : ∀ m : ℕ, Finset (Fin m → Finset (Fin b))),
      (∀ m M, M ∈ G m → ∀ i, (M i).Nonempty) →
      (∀ m ≥ 1, (G m).card ≤ A * m ^ B) →
      ∃ (m : ℕ) (hm : 2 ≤ m) (w : Fin m → Fin b),
        ∀ (r : Fin m) M, M ∈ G m →
          ∃ i : Fin m, w ⟨(i.val + r.val) % m, Nat.mod_lt _ (by omega)⟩ ∈ M i)
    (L : CoverAlphabet) (K : ℕ) (_hK : 1 ≤ K) :
    ∃ (R : ℕ) (hR : 2 ≤ R) (w : Fin R → Fin L.b),
      ∀ (p r h T x : ℕ), Nat.Prime p → p ≠ 2 → 1 ≤ r → h < r → ¬ p ∣ x →
        (∀ j < R, Bh K p r T (h + j) + 2 * p * (L.M + 2) ≤ x ∧
          x < Bh K p r T (h + j) + 2 * p * (p - 1)) →
        ∃ j < R, ∃ t u : ℕ, t < p ∧ u < p ∧
          (x : ℤ) =
            (Ah L K p r T (fun k => w ⟨k % R, Nat.mod_lt _ (by omega)⟩) (h + j) : ℤ) +
            (cp p t : ℤ) - (cp p u : ℤ) := by
  classical
  let C1 : ℕ := (38 * (292 * L.b * (L.M + 2) ^ 2 + 1) ^ 37) ^ 2
  let Aconst : ℕ := 6400 * 8 * C1
  have hG_exists : ∀ m : ℕ, ∃ Gm : Finset (Fin m → Finset (Fin L.b)),
      (∀ M ∈ Gm, ∀ i, (M i).Nonempty) ∧
      (1 ≤ m → Gm.card ≤ Aconst * m ^ 394) ∧
      (1 ≤ m → ∀ (r h : ℕ), 1 ≤ r → h < r →
        ∀ (pm pA pB : Fin 2) (v : Fin 36 → ℝ),
          (∀ k : Fin 36, k.val < 30 → 0 ≤ v k ∧ v k ≤ 1) →
          (∀ j : Fin m, (goodMat L K m (carryVec r h m) pm pA pB v j).Nonempty) →
          goodMat L K m (carryVec r h m) pm pA pB v ∈ Gm) := by
    intro m
    by_cases hm : 1 ≤ m
    · obtain ⟨C, hC_lt, hC_mem, hC_card⟩ := exists_carry_finset hSign hm
      let perPair : (Fin m → ℕ) × (Fin 2 × Fin 2 × Fin 2) →
          Finset (Fin m → Finset (Fin L.b)) := fun p =>
        if he : ∀ j : Fin m, p.1 j < m ^ 2 then
          (exists_fixed_carry_matrices hFrac L K m hm p.1 he p.2.1 p.2.2.1 p.2.2.2).choose
        else ∅
      let Gall := (C ×ˢ (Finset.univ : Finset (Fin 2 × Fin 2 × Fin 2))).biUnion perPair
      let Gm := Gall.filter (fun M => ∀ i : Fin m, (M i).Nonempty)
      refine ⟨Gm, fun M hM => (Finset.mem_filter.1 hM).2, ?_, ?_⟩
      · intro _
        have h1 : Gm.card ≤ Gall.card := Finset.card_filter_le _ _
        have h2 : Gall.card ≤
            ∑ p ∈ C ×ˢ (Finset.univ : Finset (Fin 2 × Fin 2 × Fin 2)), (perPair p).card :=
          Finset.card_biUnion_le
        have h3 : ∀ p ∈ C ×ˢ (Finset.univ : Finset (Fin 2 × Fin 2 × Fin 2)),
            (perPair p).card ≤ C1 * m ^ 370 := by
          intro p hp
          have he : ∀ j : Fin m, p.1 j < m ^ 2 := hC_lt p.1 (Finset.mem_product.1 hp).1
          dsimp [perPair]
          rw [dite_eq_left he]
          exact (exists_fixed_carry_matrices hFrac L K m hm p.1 he p.2.1 p.2.2.1
            p.2.2.2).choose_spec.2
        have h4 : ∑ p ∈ C ×ˢ (Finset.univ : Finset (Fin 2 × Fin 2 × Fin 2)), (perPair p).card ≤
            (C ×ˢ (Finset.univ : Finset (Fin 2 × Fin 2 × Fin 2))).card * (C1 * m ^ 370) := by
          calc _ ≤ ∑ _p ∈ C ×ˢ (Finset.univ : Finset (Fin 2 × Fin 2 × Fin 2)), (C1 * m ^ 370) :=
                Finset.sum_le_sum h3
            _ = _ := by simp
        have hprod_card : (C ×ˢ (Finset.univ : Finset (Fin 2 × Fin 2 × Fin 2))).card ≤
            6400 * m ^ 24 * 8 := by
          rw [Finset.card_product]
          have huniv : (Finset.univ : Finset (Fin 2 × Fin 2 × Fin 2)).card = 8 := by decide
          rw [huniv]
          exact Nat.mul_le_mul_right 8 hC_card
        calc Gm.card
            ≤ (6400 * m ^ 24 * 8) * (C1 * m ^ 370) :=
              h1.trans (h2.trans (h4.trans (Nat.mul_le_mul_right _ hprod_card)))
          _ = Aconst * m ^ 394 := mul_pow_394 C1 m
      · intro _ r h hr hh pm pA pB v hv hne
        rw [Finset.mem_filter]
        refine ⟨?_, hne⟩
        rw [Finset.mem_biUnion]
        refine ⟨(carryVec r h m, (pm, pA, pB)),
          Finset.mem_product.2 ⟨hC_mem r h hr hh, Finset.mem_univ _⟩, ?_⟩
        have he : ∀ j : Fin m, carryVec r h m j < m ^ 2 :=
          fun j => carryEntry_lt hr hh j.isLt
        dsimp [perPair]
        rw [dite_eq_left he]
        exact (exists_fixed_carry_matrices hFrac L K m hm (carryVec r h m) he pm pA
          pB).choose_spec.1 v hv
    · exact ⟨∅, by simp, by omega, by omega⟩
  let G : ∀ m : ℕ, Finset (Fin m → Finset (Fin L.b)) := fun m => (hG_exists m).choose
  obtain ⟨R, hR, w, hw⟩ := hHit L.hb Aconst 394 G
    (fun m => (hG_exists m).choose_spec.1) (fun m => (hG_exists m).choose_spec.2.1)
  refine ⟨R, hR, w, ?_⟩
  intro p r h T x hp hp2 hr hh hndvd hwin
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp1 : 1 ≤ p := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  set d : ℕ := x % p
  have hd1 : 1 ≤ d := by
    have hne : x % p ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hdp : d < p := Nat.mod_lt _ (by omega)
  have h0win := hwin 0 (by omega)
  simp only [add_zero] at h0win
  have hBh0_le : Bh K p r T h ≤ x := by omega
  set m₀ : ℕ := (x - Bh K p r T h) / p
  have hBh0_dvd : p ∣ Bh K p r T h := ⟨K * ar r h + 4 * p + T, rfl⟩
  have hx_decomp : (x : ℤ) - (Bh K p r T h : ℤ) = (d : ℤ) + (p : ℤ) * (m₀ : ℤ) := by
    obtain ⟨q0, hq0⟩ := hBh0_dvd
    have hmod : (x - Bh K p r T h) % p = d := by
      have hsub : x = (x - Bh K p r T h) + p * q0 := by omega
      dsimp [d]
      conv_lhs => rw [← Nat.add_mul_mod_self_left (x - Bh K p r T h) p q0]
      rw [← hsub]
    have hdiv := Nat.div_add_mod (x - Bh K p r T h) p
    rw [hmod] at hdiv
    have hdivZ : (p : ℤ) * (m₀ : ℤ) + (d : ℤ) = ((x - Bh K p r T h : ℕ) : ℤ) := by
      exact_mod_cast hdiv
    rw [Nat.cast_sub hBh0_le] at hdivZ
    linarith
  set A : ℕ := 2 * K * (r + h)
  set B : ℕ := K * r
  let pm : Fin 2 := ⟨m₀ % 2, Nat.mod_lt _ (by norm_num)⟩
  let pA : Fin 2 := ⟨A % 2, Nat.mod_lt _ (by norm_num)⟩
  let pB : Fin 2 := ⟨B % 2, Nat.mod_lt _ (by norm_num)⟩
  let v := windowParam K p r h m₀ d hp1
  let M := goodMat L K R (carryVec r h R) pm pA pB v
  have hgood_iff : ∀ (j : Fin R) (ℓ : Fin L.b),
      ℓ ∈ M j ↔
        ∃ t u : ℕ, t < p ∧ u < p ∧
          (x : ℤ) = (Bh K p r T (h + j.val) : ℤ) + (p * L.δ ℓ : ℤ) +
            (L.ε ℓ * Q p : ℤ) + (cp p t : ℤ) - (cp p u : ℤ) := by
    intro j ℓ
    set e_j : ℕ := carryEntry r h j.val
    set t_row : ℤ := (A : ℤ) * j.val + (K : ℤ) * (j.val : ℤ) ^ 2 - (B : ℤ) * (e_j : ℤ)
    have hBh_shift : (Bh K p r T (h + j.val) : ℤ) =
        (Bh K p r T h : ℤ) + (p : ℤ) * t_row := by
      have har := ar_add_sub_ar hr h j.val
      unfold Bh
      dsimp [t_row, A, B, e_j]
      linear_combination (p : ℤ) * (K : ℤ) * har
    have hjwin := hwin j.val j.isLt
    have hdiff_x : (x : ℤ) - (Bh K p r T (h + j.val) : ℤ) =
        (d : ℤ) + (p : ℤ) * ((m₀ : ℤ) - t_row) := by
      linarith
    have hmt_lo : 2 * ((L.M : ℤ) + 2) ≤ (m₀ : ℤ) - t_row := by nlinarith
    have hjwin2Z : (x : ℤ) < (Bh K p r T (h + j.val) : ℤ) + 2 * (p : ℤ) * ((p : ℤ) - 1) := by
      have h1 : (x : ℤ) < (Bh K p r T (h + j.val) : ℤ) + 2 * (p : ℤ) * ((p - 1 : ℕ) : ℤ) := by
        exact_mod_cast hjwin.2
      have h2 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
      rw [h2] at h1
      exact h1
    have hmt_hi : (m₀ : ℤ) - t_row ≤ 2 * (p : ℤ) - 3 := by nlinarith
    set nZ : ℤ := (m₀ : ℤ) - t_row - (L.δ ℓ : ℤ)
    have hδ_le : L.δ ℓ ≤ L.M := L.hδ ℓ
    have hnZ_lo : 2 ≤ nZ := by dsimp [nZ]; omega
    have hnZ_hi : nZ ≤ 2 * (p : ℤ) - 3 := by dsimp [nZ]; omega
    set n : ℕ := nZ.toNat
    have hn_eq : (n : ℤ) = nZ := Int.toNat_of_nonneg (by omega)
    have hn1 : 2 ≤ n := by omega
    have hnp : n ≤ 2 * p - 3 := by omega
    have hσ_eq : n % 2 = sigmaFn L K R (carryVec r h R) pm pA pB j ℓ := by
      unfold sigmaFn carryVec
      dsimp [pm, pA, pB]
      have hsum_even : (n : ℤ) +
          ((m₀ % 2 + A % 2 * j.val + K * j.val ^ 2 + B % 2 * e_j + L.δ ℓ : ℕ) : ℤ) =
          2 * ((m₀ / 2 : ℤ) + (m₀ % 2 : ℤ) - (A / 2 : ℤ) * j.val +
            (B / 2 : ℤ) * e_j + (B % 2 : ℤ) * e_j) := by
        rw [hn_eq]
        dsimp [nZ, t_row]
        have h1 : (m₀ : ℤ) = 2 * ((m₀ / 2 : ℕ) : ℤ) + ((m₀ % 2 : ℕ) : ℤ) := by omega
        have h2 : (A : ℤ) = 2 * ((A / 2 : ℕ) : ℤ) + ((A % 2 : ℕ) : ℤ) := by omega
        have h3 : (B : ℤ) = 2 * ((B / 2 : ℕ) : ℤ) + ((B % 2 : ℕ) : ℤ) := by omega
        push_cast at h1 h2 h3
        linear_combination h1 - (j.val : ℤ) * h2 + (e_j : ℤ) * h3
      have hmod2 : ((n + (m₀ % 2 + A % 2 * j.val + K * j.val ^ 2 +
          B % 2 * e_j + L.δ ℓ) : ℕ) : ℤ) % 2 = 0 := by
        rw [Nat.cast_add, hsum_even]
        omega
      have hmod2_nat : (n + (m₀ % 2 + A % 2 * j.val + K * j.val ^ 2 +
          B % 2 * carryEntry r h j.val + L.δ ℓ)) % 2 = 0 := by
        dsimp [e_j] at hmod2
        exact_mod_cast hmod2
      omega
    set σ : ℕ := n % 2
    set H : ℕ := (n + σ) / 2
    set Tval : ℕ := ((((H : ZMod p) + (d : ZMod p) ^ 2) * (2 * (d : ZMod p))⁻¹)).val
    have h2H : 2 * H = n + σ := by dsimp [H, σ]; omega
    have hcrit := good_label_criterion hp hp2 hd1 hdp hn1 hnp (L.hε ℓ)
    set F : Fin 5 → ℤ := featVec L K R (carryVec r h R) pm pA pB j ℓ
    have h2H_feat : (2 * (H : ℤ)) =
        (m₀ : ℤ) * F 0 + (-(A : ℤ)) * F 1 + (-(K : ℤ)) * F 2 + (B : ℤ) * F 3 + (-1) * F 4 := by
      have hF4 : F 4 = (L.δ ℓ : ℤ) - (σ : ℤ) := by
        simp [F, featVec, σ, hσ_eq]
      have hF0 : F 0 = 1 := rfl
      have hF1 : F 1 = (j.val : ℤ) := rfl
      have hF2 : F 2 = ((j.val ^ 2 : ℕ) : ℤ) := rfl
      have hF3 : F 3 = (e_j : ℤ) := rfl
      rw [hF0, hF1, hF2, hF3, hF4]
      have : 2 * (H : ℤ) = (n : ℤ) + (σ : ℤ) := by exact_mod_cast h2H
      rw [this, hn_eq]
      dsimp [nZ, t_row]
      ring
    have hheight : heightForm F v = (H : ℝ) / (p : ℝ) := by
      rw [heightForm_eq, Fin.sum_univ_five]
      dsimp [v, windowParam]
      have h2HR : (2 * (H : ℝ)) =
          (m₀ : ℝ) * (F 0 : ℝ) + (-(A : ℝ)) * (F 1 : ℝ) + (-(K : ℝ)) * (F 2 : ℝ) +
            (B : ℝ) * (F 3 : ℝ) + (-1) * (F 4 : ℝ) := by
        exact_mod_cast h2H_feat
      field_simp [hp_pos.ne']
      linarith
    have hdform : dForm v = (d : ℝ) / (p : ℝ) := by
      rw [dForm_eq]
      dsimp [v, windowParam]
    set ρ : ZMod p := (4 * (d : ZMod p))⁻¹
    set c : Fin 5 → ZMod p :=
      ![ρ * ((m₀ : ZMod p) + 2 * (d : ZMod p) ^ 2), -ρ * (A : ZMod p),
        -ρ * (K : ZMod p), ρ * (B : ZMod p), -ρ]
    have h2_ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 h0
      have := Nat.le_of_dvd (by norm_num) hdvd; omega
    have hd_ne : (d : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ d := (ZMod.natCast_eq_zero_iff d p).1 h0
      have := Nat.le_of_dvd (by omega) hdvd; omega
    have hsum_c : (∑ a : Fin 5, (F a : ZMod p) * c a) = (Tval : ZMod p) := by
      rw [Fin.sum_univ_five]
      have hcastH := congr_arg (Int.cast : ℤ → ZMod p) h2H_feat
      push_cast at hcastH
      have hTcast : (Tval : ZMod p) =
          ((H : ZMod p) + (d : ZMod p) ^ 2) * (2 * (d : ZMod p))⁻¹ := ZMod.natCast_zmod_val _
      rw [hTcast]
      have h4d_ne : (4 * (d : ZMod p)) ≠ 0 := by
        have : (4 : ZMod p) = 2 * 2 := by norm_num
        rw [this]
        exact mul_ne_zero (mul_ne_zero h2_ne h2_ne) hd_ne
      have h2d_ne : (2 * (d : ZMod p)) ≠ 0 := mul_ne_zero h2_ne hd_ne
      have h2rho : (2 : ZMod p) * ρ = (2 * (d : ZMod p))⁻¹ := by
        dsimp [ρ]
        apply mul_left_cancel₀ h4d_ne
        have h4 : (4 * (d : ZMod p)) = 2 * (2 * (d : ZMod p)) := by ring
        calc (4 * (d : ZMod p)) * (2 * (4 * (d : ZMod p))⁻¹)
            = 2 * ((4 * (d : ZMod p)) * (4 * (d : ZMod p))⁻¹) := by ring
          _ = 2 := by rw [mul_inv_cancel₀ h4d_ne, mul_one]
          _ = (4 * (d : ZMod p)) * (2 * (d : ZMod p))⁻¹ := by
              rw [h4, mul_assoc, mul_inv_cancel₀ h2d_ne, mul_one]
      have hF0 : (F 0 : ZMod p) = 1 := by simp [F, featVec]
      dsimp [c]
      calc (F 0 : ZMod p) * (ρ * ((m₀ : ZMod p) + 2 * (d : ZMod p) ^ 2)) +
            (F 1 : ZMod p) * (-ρ * (A : ZMod p)) +
            (F 2 : ZMod p) * (-ρ * (K : ZMod p)) +
            (F 3 : ZMod p) * (ρ * (B : ZMod p)) +
            (F 4 : ZMod p) * (-ρ)
          = ρ * (((m₀ : ZMod p) * (F 0 : ZMod p) + (-(A : ZMod p)) * (F 1 : ZMod p) +
              (-(K : ZMod p)) * (F 2 : ZMod p) + (B : ZMod p) * (F 3 : ZMod p) +
              (-1) * (F 4 : ZMod p)) + 2 * (d : ZMod p) ^ 2 * (F 0 : ZMod p)) := by ring
        _ = ρ * (2 * (H : ZMod p) + 2 * (d : ZMod p) ^ 2 * 1) := by rw [← hcastH, hF0]
        _ = ((H : ZMod p) + (d : ZMod p) ^ 2) * (2 * ρ) := by ring
        _ = ((H : ZMod p) + (d : ZMod p) ^ 2) * (2 * (d : ZMod p))⁻¹ := by rw [h2rho]
    have hlin_fract : Int.fract (linForm F v) = (Tval : ℝ) / (p : ℝ) := by
      set Z : ℤ := ∑ a : Fin 5, F a * ((c a).val : ℤ)
      have hlin_eq : linForm F v = (Z : ℝ) / (p : ℝ) := by
        rw [linForm_eq]
        dsimp [Z]
        push_cast
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp [v, windowParam, c]
        rw [dite_eq_left a.isLt]
        ring
      rw [hlin_eq, fract_int_div_eq_zmod_val]
      have hZ_zmod : (Z : ZMod p) = (Tval : ZMod p) := by
        dsimp [Z]
        push_cast
        have : ∀ a : Fin 5, ((c a).val : ZMod p) = c a := fun a => ZMod.natCast_zmod_val _
        simp_rw [this]
        exact hsum_c
      rw [hZ_zmod, ZMod.val_natCast_of_lt (ZMod.val_lt _)]
    have hquad_fract : Int.fract (quadForm F v) = ((Tval ^ 2 % p : ℕ) : ℝ) / (p : ℝ) := by
      set Z₂ : ℤ := ∑ a : Fin 5, ∑ b : Fin 5, (F a * F b) * (((c a * c b).val : ℕ) : ℤ)
      have hquad_eq : quadForm F v = (Z₂ : ℝ) / (p : ℝ) := by
        rw [quadForm_eq]
        dsimp [Z₂]
        push_cast
        simp_rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        have hnot1 : ¬ (5 + 5 * a.val + b.val < 5) := by omega
        have h2 : 5 + 5 * a.val + b.val < 30 := by omega
        have hdiv : (5 + 5 * a.val + b.val - 5) / 5 = a.val := by omega
        have hmod : (5 + 5 * a.val + b.val - 5) % 5 = b.val := by omega
        dsimp [v, windowParam, c]
        rw [dite_eq_right hnot1, dite_eq_left h2]
        have heq1 : (⟨(5 + 5 * a.val + b.val - 5) / 5, by omega⟩ : Fin 5) = a := Fin.ext hdiv
        have heq2 : (⟨(5 + 5 * a.val + b.val - 5) % 5, by omega⟩ : Fin 5) = b := Fin.ext hmod
        rw [heq1, heq2]
        ring
      rw [hquad_eq, fract_int_div_eq_zmod_val]
      have hZ2_zmod : (Z₂ : ZMod p) = ((Tval ^ 2 % p : ℕ) : ZMod p) := by
        dsimp [Z₂]
        push_cast
        have hval : ∀ a b : Fin 5, (((c a * c b).val : ℕ) : ZMod p) = c a * c b :=
          fun a b => ZMod.natCast_zmod_val _
        simp_rw [hval]
        calc ∑ a : Fin 5, ∑ b : Fin 5, (F a : ZMod p) * (F b : ZMod p) * (c a * c b)
            = (∑ a : Fin 5, (F a : ZMod p) * c a) * (∑ b : Fin 5, (F b : ZMod p) * c b) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => by ring
          _ = (Tval : ZMod p) ^ 2 := by rw [hsum_c, sq]
          _ = ((Tval ^ 2 % p : ℕ) : ZMod p) := by rw [ZMod.natCast_mod]; push_cast; rfl
      rw [hZ2_zmod, ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))]
    simp only [M, goodMat, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hlin_fract, hdform, hquad_fract, hheight, ← hσ_eq]
    rw [div_lt_div_iff_of_pos_right hp_pos, div_lt_div_iff_of_pos_right hp_pos]
    rw [Nat.cast_lt, Nat.cast_lt]
    dsimp only at hcrit
    rw [← hcrit]
    constructor <;> rintro ⟨t, u, htp, hup, heq⟩ <;> refine ⟨t, u, htp, hup, ?_⟩
    · have : (x : ℤ) - ((Bh K p r T (h + j.val) : ℤ) + (p * L.δ ℓ : ℤ) + (L.ε ℓ * Q p : ℤ)) =
          (d : ℤ) + (p : ℤ) * (n : ℤ) - (L.ε ℓ : ℤ) * (Q p : ℤ) := by
        rw [hn_eq]; dsimp [nZ]; linarith
      linarith
    · have : (x : ℤ) - ((Bh K p r T (h + j.val) : ℤ) + (p * L.δ ℓ : ℤ) + (L.ε ℓ * Q p : ℤ)) =
          (d : ℤ) + (p : ℤ) * (n : ℤ) - (L.ε ℓ : ℤ) * (Q p : ℤ) := by
        rw [hn_eq]; dsimp [nZ]; linarith
      linarith
  have hM_nonempty : ∀ j : Fin R, (M j).Nonempty := by
    intro j
    have hjwin := hwin j.val j.isLt
    set y : ℕ := x - Bh K p r T (h + j.val)
    have hBh_le : Bh K p r T (h + j.val) ≤ x := by omega
    have hy_ndvd : ¬ p ∣ y := by
      intro hdvd
      have hBh_dvd : p ∣ Bh K p r T (h + j.val) := ⟨K * ar r (h + j.val) + 4 * p + T, rfl⟩
      have hx_eq : x = y + Bh K p r T (h + j.val) := (Nat.sub_add_cancel hBh_le).symm
      rw [hx_eq] at hndvd
      exact hndvd (dvd_add hdvd hBh_dvd)
    have hy_lo : 2 * p * (L.M + 2) ≤ y := by omega
    have hy_hi : y < 2 * p * (p - 1) := by omega
    obtain ⟨ℓ, t, u, htp, hup, hy_eq⟩ := L.hCover p hp hp2 y hy_ndvd hy_lo hy_hi
    refine ⟨ℓ, (hgood_iff j ℓ).2 ⟨t, u, htp, hup, ?_⟩⟩
    have hyZ : (y : ℤ) = (x : ℤ) - (Bh K p r T (h + j.val) : ℤ) := by omega
    linarith
  have hM_mem : M ∈ G R :=
    (hG_exists R).choose_spec.2.2 (by omega) r h hr hh pm pA pB v
      (windowParam_in_box hp1) hM_nonempty
  let rot : Fin R := ⟨h % R, Nat.mod_lt _ (by omega)⟩
  obtain ⟨j, hj_mem⟩ := hw rot M hM_mem
  obtain ⟨t, u, htp, hup, heq⟩ := (hgood_iff j _).1 hj_mem
  refine ⟨j.val, j.isLt, t, u, htp, hup, ?_⟩
  have hidx_eq : (j.val + rot.val) % R = (h + j.val) % R := by
    dsimp [rot]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_comm]
  have hAh := Ah_eq_Bh_add L K p r T (fun k => w ⟨k % R, Nat.mod_lt _ (by omega)⟩) (h + j.val)
  have hw_eq : w ⟨(j.val + rot.val) % R, Nat.mod_lt _ (by omega)⟩ =
      w ⟨(h + j.val) % R, Nat.mod_lt _ (by omega)⟩ := by
    congr 1; exact Fin.ext hidx_eq
  rw [hw_eq] at heq
  have hAhZ : (Ah L K p r T (fun k => w ⟨k % R, Nat.mod_lt _ (by omega)⟩) (h + j.val) : ℤ) =
      (Bh K p r T (h + j.val) : ℤ) +
        (p * L.δ (w ⟨(h + j.val) % R, Nat.mod_lt _ (by omega)⟩) : ℤ) +
        (L.ε (w ⟨(h + j.val) % R, Nat.mod_lt _ (by omega)⟩) * Q p : ℤ) := by
    exact_mod_cast hAh
  linarith

/- ### Section 8: Interior blocking and maximal completion (Lemmas 8.1 & 8.2) -/

/-- The periodic covering property of a word `w` of period `R ≥ 2` (Proposition 7.1). -/
def IsPeriodicCover (L : CoverAlphabet) (K R : ℕ) (hR : 2 ≤ R) (w : Fin R → Fin L.b) : Prop :=
  ∀ (p r h T x : ℕ), Nat.Prime p → p ≠ 2 → 1 ≤ r → h < r → ¬ p ∣ x →
    (∀ j < R, Bh K p r T (h + j) + 2 * p * (L.M + 2) ≤ x ∧
      x < Bh K p r T (h + j) + 2 * p * (p - 1)) →
    ∃ j < R, ∃ t u : ℕ, t < p ∧ u < p ∧
      (x : ℤ) =
        (Ah L K p r T (fun k => w ⟨k % R, Nat.mod_lt _ (by omega)⟩) (h + j) : ℤ) +
        (cp p t : ℤ) - (cp p u : ℤ)

/-- Step bounds (6.1) for the Sidon ruler `a_r`: `r < a_r(h+1) - a_r(h) < 3 r`. -/
lemma ar_step_bounds {r : ℕ} (hr : 1 ≤ r) (h : ℕ) :
    ar r h + r < ar r (h + 1) ∧ ar r (h + 1) < ar r h + 3 * r := by
  unfold ar
  have h1 : h ^ 2 % r < r := Nat.mod_lt _ (by omega)
  have h2 : (h + 1) ^ 2 % r < r := Nat.mod_lt _ (by omega)
  have hmul : 2 * r * (h + 1) = 2 * r * h + 2 * r := by ring
  rw [hmul]
  omega

/-- Baseline `B_h` is strictly increasing and increases by at most `3 K p r` per step (8.2). -/
lemma Bh_step_bounds {K p r T : ℕ} (hK : 1 ≤ K) (hp : 1 ≤ p) (hr : 1 ≤ r) (h : ℕ) :
    Bh K p r T h < Bh K p r T (h + 1) ∧
    Bh K p r T (h + 1) ≤ Bh K p r T h + 3 * K * p * r := by
  have ⟨hlo, hhi⟩ := ar_step_bounds hr h
  unfold Bh
  have hKp : 0 < K * p := Nat.mul_pos hK hp
  constructor <;> nlinarith

lemma Bh_mono {K p r T : ℕ} (hK : 1 ≤ K) (hp : 1 ≤ p) (hr : 1 ≤ r) {a b : ℕ} (hab : a ≤ b) :
    Bh K p r T a ≤ Bh K p r T b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact le_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega)).trans (Bh_step_bounds hK hp hr b).1.le

lemma Bh_add_le {K p r T : ℕ} (hK : 1 ≤ K) (hp : 1 ≤ p) (hr : 1 ≤ r) (a d : ℕ) :
    Bh K p r T (a + d) ≤ Bh K p r T a + d * (3 * K * p * r) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := (Bh_step_bounds (T := T) hK hp hr (a + d)).2
    have hadd : a + (d + 1) = (a + d) + 1 := by omega
    rw [hadd]
    calc Bh K p r T (a + d + 1)
        ≤ Bh K p r T (a + d) + 3 * K * p * r := hstep
      _ ≤ (Bh K p r T a + d * (3 * K * p * r)) + 3 * K * p * r := Nat.add_le_add_right ih _
      _ = Bh K p r T a + (d + 1) * (3 * K * p * r) := by ring

/-- Placement assumptions (8.1). -/
structure PlacementHyp (L : CoverAlphabet) (K R p r T N : ℕ) : Prop where
  hK : 1 ≤ K
  hR : 2 ≤ R
  hp : Nat.Prime p
  hp2 : p ≠ 2
  hr : Nat.Prime r
  hr2 : r ≠ 2
  hrp : r ≤ p
  hT : T < K
  hM : 4 * (L.M + K + 4) ≤ p
  hKR : 6 * K * R * r ≤ p
  hRr : R ≤ r
  hN_lo : 10 * p ^ 2 ≤ N
  hN_hi : N < Bh K p r T (r - 1)
  hN_div : N / p ≤ p ^ 2

/-- Seed-and-anchor set `S = C_p ∪ {A_h : 0 ≤ h ≤ H}`. -/
def seedAnchorSet (L : CoverAlphabet) (K p r T H : ℕ) (ℓ : ℕ → Fin L.b) : Finset ℕ :=
  Cp p ∪ (Finset.range (H + 1)).image (Ah L K p r T ℓ)

/-- Construction of the truncation index `H` in (8.4), with `R - 1 ≤ H < r - 1`. -/
lemma exists_truncation_H {L : CoverAlphabet} {K R p r T N : ℕ}
    (hyp : PlacementHyp L K R p r T N) :
    ∃ H : ℕ, R - 1 ≤ H ∧ H < r - 1 ∧
      Bh K p r T H + Q p + p * L.M + 1 ≤ N ∧
      N < Bh K p r T (H + 1) + Q p + p * L.M + 1 := by
  have hp3 : 3 ≤ p := by have := hyp.hp.two_le; have := hyp.hp2; omega
  have hr3 : 3 ≤ r := by have := hyp.hr.two_le; have := hyp.hr2; omega
  have hRΔ : 2 * (R * (3 * K * p * r)) ≤ p ^ 2 := by
    have := hyp.hKR
    nlinarith
  have hB0 : Bh K p r T 0 = 4 * p ^ 2 + p * T := by
    unfold Bh ar; simp; ring
  have hBR : Bh K p r T (R - 1) ≤ 4 * p ^ 2 + p * T + R * (3 * K * p * r) := by
    have h1 := Bh_add_le (T := T) hyp.hK (show 1 ≤ p by omega) (show 1 ≤ r by omega) 0 (R - 1)
    simp only [zero_add, hB0] at h1
    have h2 : (R - 1) * (3 * K * p * r) ≤ R * (3 * K * p * r) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hPR : Bh K p r T (R - 1) + Q p + p * L.M + 1 ≤ N := by
    have hQ : Q p = 2 * p ^ 2 := rfl
    have hM := hyp.hM
    have hT := hyp.hT
    have hN := hyp.hN_lo
    nlinarith
  let P : ℕ → Prop := fun h => Bh K p r T h + Q p + p * L.M + 1 ≤ N
  let F : Finset ℕ := (Finset.range r).filter P
  have hR_mem : R - 1 ∈ F := by
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, hPR⟩
    have := hyp.hRr; have := hyp.hR; omega
  have hFne : F.Nonempty := ⟨R - 1, hR_mem⟩
  let H := F.max' hFne
  have hH_mem : H ∈ F := Finset.max'_mem F hFne
  have hH_lt_r : H < r := Finset.mem_range.1 (Finset.mem_filter.1 hH_mem).1
  have hH_P : P H := (Finset.mem_filter.1 hH_mem).2
  have hR_le_H : R - 1 ≤ H := Finset.le_max' F (R - 1) hR_mem
  have hH_ne : H ≠ r - 1 := by
    intro heq
    have := hyp.hN_hi
    dsimp [P] at hH_P
    rw [heq] at hH_P
    omega
  have hH_lt : H < r - 1 := by omega
  have hnot_succ : ¬ P (H + 1) := by
    intro hP1
    have hmem1 : H + 1 ∈ F := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hP1⟩
    have := Finset.le_max' F (H + 1) hmem1
    omega
  refine ⟨H, hR_le_H, hH_lt, hH_P, by dsimp [P] at hnot_succ; omega⟩

/-- All elements of `S = C_p ∪ {A_h : 0 ≤ h ≤ H}` lie in `[0, N)`. -/
lemma seedAnchorSet_subset_range {L : CoverAlphabet} {K R p r T N H : ℕ}
    (hyp : PlacementHyp L K R p r T N) (ℓ : ℕ → Fin L.b)
    (hH_bound : Bh K p r T H + Q p + p * L.M + 1 ≤ N) :
    seedAnchorSet L K p r T H ℓ ⊆ Finset.range N := by
  have hp3 : 3 ≤ p := by have := hyp.hp.two_le; have := hyp.hp2; omega
  have hr3 : 3 ≤ r := by have := hyp.hr.two_le; have := hyp.hr2; omega
  intro x hx
  rw [Finset.mem_range]
  rcases Finset.mem_union.1 hx with hxCp | hxA
  · rcases Finset.mem_image.1 hxCp with ⟨t, ht, rfl⟩
    have htp : t < p := Finset.mem_range.1 ht
    have hmod : t ^ 2 % p < p := Nat.mod_lt _ (by omega)
    have hN := hyp.hN_lo
    unfold cp
    nlinarith
  · rcases Finset.mem_image.1 hxA with ⟨h, hh, rfl⟩
    have hhH : h ≤ H := Nat.lt_succ_iff.1 (Finset.mem_range.1 hh)
    have hBh : Bh K p r T h ≤ Bh K p r T H :=
      Bh_mono hyp.hK (by omega) (by omega) hhH
    have hδ : L.δ (ℓ h) ≤ L.M := L.hδ _
    have hε : L.ε (ℓ h) ≤ 1 := L.hε _
    rw [Ah_eq_Bh_add]
    have h1 : p * L.δ (ℓ h) ≤ p * L.M := Nat.mul_le_mul_left p hδ
    have h2 : L.ε (ℓ h) * Q p ≤ Q p := by
      calc L.ε (ℓ h) * Q p ≤ 1 * Q p := Nat.mul_le_mul_right _ hε
        _ = Q p := one_mul _
    omega

/-- Cardinality bound (8.5): `|S| ≤ 2 p`. -/
lemma seedAnchorSet_card_le {L : CoverAlphabet} {K R p r T N H : ℕ}
    (hyp : PlacementHyp L K R p r T N) (ℓ : ℕ → Fin L.b) (hH : H < r - 1) :
    (seedAnchorSet L K p r T H ℓ).card ≤ 2 * p := by
  have h1 : (seedAnchorSet L K p r T H ℓ).card ≤
      (Cp p).card + ((Finset.range (H + 1)).image (Ah L K p r T ℓ)).card :=
    Finset.card_union_le _ _
  have h2 : (Cp p).card ≤ p := by
    calc (Cp p).card ≤ (Finset.range p).card := Finset.card_image_le
      _ = p := Finset.card_range p
  have h3 : ((Finset.range (H + 1)).image (Ah L K p r T ℓ)).card ≤ H + 1 := by
    calc _ ≤ (Finset.range (H + 1)).card := Finset.card_image_le
      _ = H + 1 := Finset.card_range (H + 1)
  have := hyp.hrp
  omega

/-- Lemma 8.1 (Interior points are blocked): every nonmultiple of `p` in
`[B_{R-1} + J, B_H + J)` outside `S` destroys Sidonicity when adjoined to `S`. -/
theorem blocks_interior {L : CoverAlphabet} {K R p r T N H : ℕ}
    (hyp : PlacementHyp L K R p r T N)
    {w : Fin R → Fin L.b} (hw : IsPeriodicCover L K R hyp.hR w)
    (hRH : R - 1 ≤ H) (hHr : H < r - 1)
    {x : ℕ}
    (hxS : x ∉ seedAnchorSet L K p r T H
      (fun k => w ⟨k % R, Nat.mod_lt _ (by have := hyp.hR; omega)⟩))
    (hndvd : ¬ p ∣ x)
    (hx_lo : Bh K p r T (R - 1) + 2 * p * (L.M + 2) ≤ x)
    (hx_hi : x < Bh K p r T H + 2 * p * (L.M + 2)) :
    ¬ IsSidon ((seedAnchorSet L K p r T H
        (fun k => w ⟨k % R, Nat.mod_lt _ (by have := hyp.hR; omega)⟩) : Set ℕ) ∪ {x}) := by
  let ℓ : ℕ → Fin L.b := fun k => w ⟨k % R, Nat.mod_lt _ (by have := hyp.hR; omega)⟩
  let J : ℕ := 2 * p * (L.M + 2)
  let Δ : ℕ := 3 * K * p * r
  have hp3 : 3 ≤ p := by have := hyp.hp.two_le; have := hyp.hp2; omega
  have hr3 : 3 ≤ r := by have := hyp.hr.two_le; have := hyp.hr2; omega
  have hR2 : 2 ≤ R := hyp.hR
  have hJ_le : 2 * J ≤ p ^ 2 := by
    dsimp [J]; have := hyp.hM; nlinarith
  have hRΔ_le : 2 * (R * Δ) ≤ p ^ 2 := by
    dsimp [Δ]; have := hyp.hKR; nlinarith
  have hJRΔ : J + R * Δ ≤ 2 * p * (p - 1) := by
    have hp1 : p - 1 + 1 = p := by omega
    have hp_sq : p ^ 2 ≤ 2 * p * (p - 1) := by nlinarith
    omega
  let I : Finset ℕ := (Finset.range (H + 1)).filter (fun t => Bh K p r T t + J ≤ x)
  have hR_mem : R - 1 ∈ I := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hx_lo⟩
  let t : ℕ := I.max' ⟨R - 1, hR_mem⟩
  have ht_mem : t ∈ I := Finset.max'_mem I ⟨R - 1, hR_mem⟩
  have ht_le_H : t ≤ H := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 ht_mem).1)
  have ht_lo : Bh K p r T t + J ≤ x := (Finset.mem_filter.1 ht_mem).2
  have hR_le_t : R - 1 ≤ t := Finset.le_max' I (R - 1) hR_mem
  have ht_lt_H : t < H := by
    by_contra hge
    have hteq : t = H := by omega
    rw [hteq] at ht_lo
    omega
  have hx_lt_succ : x < Bh K p r T (t + 1) + J := by
    by_contra hge
    push Not at hge
    have hmem1 : t + 1 ∈ I := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hge⟩
    have := Finset.le_max' I (t + 1) hmem1
    omega
  set h : ℕ := t + 1 - R
  have hh_r : h < r := by omega
  have hwin : ∀ j < R, Bh K p r T (h + j) + 2 * p * (L.M + 2) ≤ x ∧
      x < Bh K p r T (h + j) + 2 * p * (p - 1) := by
    intro j hj
    have hhj_le : h + j ≤ t := by omega
    have hlo : Bh K p r T (h + j) + J ≤ x :=
      (Nat.add_le_add_right (Bh_mono hyp.hK (by omega) (by omega) hhj_le) J).trans ht_lo
    have hstep : Bh K p r T (t + 1) ≤ Bh K p r T (h + j) + R * Δ := by
      have hdiff : t + 1 = (h + j) + (R - j) := by omega
      rw [hdiff]
      have h1 := Bh_add_le (T := T) hyp.hK (show 1 ≤ p by omega) (show 1 ≤ r by omega)
        (h + j) (R - j)
      have h2 : (R - j) * Δ ≤ R * Δ := Nat.mul_le_mul_right Δ (by omega)
      exact h1.trans (Nat.add_le_add_left h2 _)
    have hhi : x < Bh K p r T (h + j) + 2 * p * (p - 1) := by omega
    exact ⟨hlo, hhi⟩
  obtain ⟨j, hjR, u₁, u₂, hu₁, hu₂, hrep⟩ :=
    hw p r h T x hyp.hp hyp.hp2 (by omega) hh_r hndvd hwin
  have hsum : x + cp p u₂ = Ah L K p r T ℓ (h + j) + cp p u₁ := by
    have : (x : ℤ) + (cp p u₂ : ℤ) = (Ah L K p r T ℓ (h + j) : ℤ) + (cp p u₁ : ℤ) := by
      linarith
    exact_mod_cast this
  intro hSid
  have hx_in : x ∈ (seedAnchorSet L K p r T H ℓ : Set ℕ) ∪ {x} := Set.mem_union_right _ rfl
  have hA_inS : Ah L K p r T ℓ (h + j) ∈ seedAnchorSet L K p r T H ℓ := by
    apply Finset.mem_union_right
    exact Finset.mem_image.2 ⟨h + j, Finset.mem_range.2 (by omega), rfl⟩
  have hu₁_inS : cp p u₁ ∈ seedAnchorSet L K p r T H ℓ := by
    apply Finset.mem_union_left
    exact Finset.mem_image.2 ⟨u₁, Finset.mem_range.2 hu₁, rfl⟩
  have hu₂_inS : cp p u₂ ∈ seedAnchorSet L K p r T H ℓ := by
    apply Finset.mem_union_left
    exact Finset.mem_image.2 ⟨u₂, Finset.mem_range.2 hu₂, rfl⟩
  have hcases := hSid x hx_in (Ah L K p r T ℓ (h + j)) (Set.mem_union_left _ hA_inS)
    (cp p u₂) (Set.mem_union_left _ hu₂_inS) (cp p u₁) (Set.mem_union_left _ hu₁_inS) hsum
  rcases hcases with ⟨hx1, _⟩ | ⟨hx1, _⟩
  · exact hxS (hx1 ▸ hA_inS)
  · exact hxS (hx1 ▸ hu₁_inS)

/-- Sidon set in an interval `[a, a + L]` satisfies `|B| (|B| - 1) ≤ 2 L`. -/
lemma sidon_interval_card_bound {B : Finset ℕ} (hB : IsSidon (B : Set ℕ)) {a L : ℕ}
    (hI : ∀ x ∈ B, a ≤ x ∧ x ≤ a + L) :
    B.card * (B.card - 1) ≤ 2 * L := by
  let P : Finset (ℕ × ℕ) := B.offDiag.filter (fun p => p.2 < p.1)
  let Qset : Finset (ℕ × ℕ) := B.offDiag.filter (fun p => p.1 < p.2)
  have hdisj : Disjoint P Qset := by
    rw [Finset.disjoint_left]
    intro p hp hq
    have h1 := (Finset.mem_filter.1 hp).2
    have h2 := (Finset.mem_filter.1 hq).2
    omega
  have hunion : P ∪ Qset = B.offDiag := by
    ext p
    simp only [P, Qset, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro ⟨h1, h2, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨⟨h1, h2, hne⟩, hlt⟩
      · exact Or.inl ⟨⟨h1, h2, hne⟩, hgt⟩
  have hswap : P.card = Qset.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hoff, hlt⟩ := Finset.mem_filter.1 hp
      obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.1 hoff
      exact Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨h2, h1, hne.symm⟩, hlt⟩
    · intro p₁ _ p₂ _ h
      ext
      · exact congr_arg Prod.snd h
      · exact congr_arg Prod.fst h
    · intro q hq
      obtain ⟨hoff, hlt⟩ := Finset.mem_filter.1 hq
      obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.1 hoff
      exact ⟨(q.2, q.1),
        Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨h2, h1, hne.symm⟩, hlt⟩, rfl⟩
  have hoff_card : B.card * (B.card - 1) = 2 * P.card := by
    have h1 : B.offDiag.card = B.card * B.card - B.card := Finset.offDiag_card B
    have h2 : B.card * B.card - B.card = B.card * (B.card - 1) := by
      cases B.card with
      | zero => simp
      | succ n => simp [Nat.mul_succ, Nat.succ_mul]
    rw [← h2, ← h1, ← hunion, Finset.card_union_of_disjoint hdisj, ← hswap, two_mul]
  have hP_le : P.card ≤ L := by
    have hmaps : ∀ p ∈ P, p.1 - p.2 ∈ Finset.Icc 1 L := by
      intro p hp
      obtain ⟨hoff, hlt⟩ := Finset.mem_filter.1 hp
      obtain ⟨h1, h2, _⟩ := Finset.mem_offDiag.1 hoff
      have hi1 := hI p.1 h1
      have hi2 := hI p.2 h2
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 - p.2) (P : Set (ℕ × ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨hoff₁, hlt₁⟩ := Finset.mem_filter.1 hp₁
      obtain ⟨ha₁, hb₁, _⟩ := Finset.mem_offDiag.1 hoff₁
      obtain ⟨hoff₂, hlt₂⟩ := Finset.mem_filter.1 hp₂
      obtain ⟨ha₂, hb₂, _⟩ := Finset.mem_offDiag.1 hoff₂
      have ⟨h1, h2⟩ := Finset.IsSidon.eq_of_tsub hB ha₁ hb₁ ha₂ hb₂ hlt₁ hlt₂ heq
      exact Prod.ext h1 h2
    calc P.card ≤ (Finset.Icc 1 L).card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = L := by simp
  omega

/-- Every Sidon subset `S ⊆ [0, N)` extends to an inclusion-maximal Sidon subset of `[0, N)`. -/
lemma exists_maximal_sidon_in_range {N : ℕ} {S : Finset ℕ}
    (hSN : S ⊆ Finset.range N) (hS : IsSidon (S : Set ℕ)) :
    ∃ A : Finset ℕ, S ⊆ A ∧ A ⊆ Finset.range N ∧ IsSidon (A : Set ℕ) ∧
      ∀ x < N, x ∉ A → ¬ IsSidon ((A : Set ℕ) ∪ {x}) := by
  classical
  let ℱ := (Finset.range N).powerset.filter (fun B => S ⊆ B ∧ IsSidon (B : Set ℕ))
  have hSmem : S ∈ ℱ := Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hSN, subset_rfl, hS⟩
  obtain ⟨A, hAmem, hAmax⟩ := Finset.exists_max_image ℱ Finset.card ⟨S, hSmem⟩
  obtain ⟨hApow, hSA, hASid⟩ := Finset.mem_filter.1 hAmem
  have hAN : A ⊆ Finset.range N := Finset.mem_powerset.1 hApow
  refine ⟨A, hSA, hAN, hASid, ?_⟩
  intro x hxN hxA hSid'
  have hmem' : insert x A ∈ ℱ := by
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hyA
      · exact Finset.mem_range.2 hxN
      · exact hAN hyA
    · exact hSA.trans (Finset.subset_insert x A)
    · simpa [Finset.coe_insert, Set.union_singleton] using hSid'
  have hcard := hAmax (insert x A) hmem'
  rw [Finset.card_insert_of_notMem hxA] at hcard
  omega

/-- Shifting a maximal Sidon set in `[0, N)` by `+1` yields a maximal Sidon set in `{1, ..., N}`. -/
lemma isMaximalSidonSetIn_shift {N : ℕ} {A : Finset ℕ}
    (hAN : A ⊆ Finset.range N) (hSid : IsSidon (A : Set ℕ))
    (hMax : ∀ x < N, x ∉ A → ¬ IsSidon ((A : Set ℕ) ∪ {x})) :
    Set.IsMaximalSidonSetIn ((A.image (· + 1) : Finset ℕ) : Set ℕ) N := by
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hy) with ⟨x, hxA, rfl⟩
    have hxN : x < N := Finset.mem_range.1 (hAN hxA)
    exact ⟨by omega, by omega⟩
  · intro y₁ hy₁ y₂ hy₂ y₃ hy₃ y₄ hy₄ hsum
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hy₁) with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hy₂) with ⟨x₂, hx₂, rfl⟩
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hy₃) with ⟨x₃, hx₃, rfl⟩
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hy₄) with ⟨x₄, hx₄, rfl⟩
    have hsum' : x₁ + x₃ = x₂ + x₄ := by omega
    rcases hSid x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄ hsum' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · intro y hy hy_not hSid'
    have hy1 : 1 ≤ y := hy.1
    have hyN : y ≤ N := hy.2
    set x : ℕ := y - 1
    have hxN : x < N := by omega
    have hxA : x ∉ A := by
      intro hx
      apply hy_not
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨x, hx, by omega⟩)
    apply hMax x hxN hxA
    intro a₁ ha₁ a₂ ha₂ a₃ ha₃ a₄ ha₄ hsum
    have hmap : ∀ a ∈ (A : Set ℕ) ∪ {x},
        a + 1 ∈ ((A.image (· + 1) : Finset ℕ) : Set ℕ) ∪ {y} := by
      intro a ha
      rcases ha with haA | rfl
      · exact Set.mem_union_left _ (Finset.mem_coe.2 (Finset.mem_image.2 ⟨a, haA, rfl⟩))
      · exact Set.mem_union_right _ (show x + 1 = y by dsimp [x]; omega)
    have hcases := hSid' (a₁ + 1) (hmap a₁ ha₁) (a₂ + 1) (hmap a₂ ha₂)
      (a₃ + 1) (hmap a₃ ha₃) (a₄ + 1) (hmap a₄ ha₄) (by omega)
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩

/-- Lemma 8.2 (Cost of completion, shifted to `[1, N]`): under (8.1), if the seed-and-anchor set
is Sidon then there is a maximal Sidon set `A ⊆ {1, ..., N}` with `|A| ≤ 14 p`. -/
theorem exists_maximal_sidon_completion_shifted {L : CoverAlphabet} {K R p r T N : ℕ}
    (hyp : PlacementHyp L K R p r T N)
    {w : Fin R → Fin L.b} (hw : IsPeriodicCover L K R hyp.hR w)
    (hSidSeed : ∀ H < r,
      IsSidon ((seedAnchorSet L K p r T H
        (fun k => w ⟨k % R, Nat.mod_lt _ (by have := hyp.hR; omega)⟩) : Finset ℕ) : Set ℕ)) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ Set.IsMaximalSidonSetIn (A : Set ℕ) N ∧
      A.card ≤ 14 * p := by
  classical
  let ℓ : ℕ → Fin L.b := fun k => w ⟨k % R, Nat.mod_lt _ (by have := hyp.hR; omega)⟩
  let J : ℕ := 2 * p * (L.M + 2)
  let Δ : ℕ := 3 * K * p * r
  have hp3 : 3 ≤ p := by have := hyp.hp.two_le; have := hyp.hp2; omega
  have hr3 : 3 ≤ r := by have := hyp.hr.two_le; have := hyp.hr2; omega
  obtain ⟨H, hRH, hHr, hH_le, hH_max⟩ := exists_truncation_H hyp
  let S := seedAnchorSet L K p r T H ℓ
  have hSN : S ⊆ Finset.range N := seedAnchorSet_subset_range hyp ℓ hH_le
  have hSSid : IsSidon (S : Set ℕ) := hSidSeed H (by omega)
  have hScard : S.card ≤ 2 * p := seedAnchorSet_card_le hyp ℓ hHr
  obtain ⟨A, hSA, hAN, hASid, hAMax⟩ := exists_maximal_sidon_in_range hSN hSSid
  let A₁ := A.filter (fun x => x < Bh K p r T (R - 1) + J)
  let A₂ := A.filter (fun x => Bh K p r T H + J ≤ x)
  let A₃ := A.filter (fun x => p ∣ x)
  have hcover : A ⊆ S ∪ A₁ ∪ A₂ ∪ A₃ := by
    intro x hxA
    by_cases hxS : x ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hxS))
    by_cases h1 : x < Bh K p r T (R - 1) + J
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hxA, h1⟩)))
    by_cases h2 : Bh K p r T H + J ≤ x
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hxA, h2⟩))
    by_cases h3 : p ∣ x
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hxA, h3⟩)
    exfalso
    have hsub : (S : Set ℕ) ∪ {x} ⊆ (A : Set ℕ) := by
      intro y hy
      rcases hy with hyS | rfl
      · exact hSA hyS
      · exact hxA
    have hSidSx : IsSidon ((S : Set ℕ) ∪ {x}) := Set.IsSidon.subset hASid hsub
    exact blocks_interior hyp hw hRH hHr hxS h3 (by omega) (by omega) hSidSx
  have hA₁_card : A₁.card ≤ 5 * p := by
    have hB0 : Bh K p r T 0 = 4 * p ^ 2 + p * T := by unfold Bh ar; simp; ring
    have hBR : Bh K p r T (R - 1) ≤ 4 * p ^ 2 + p * T + R * Δ := by
      have h1 := Bh_add_le (T := T) hyp.hK (show 1 ≤ p by omega) (show 1 ≤ r by omega) 0 (R - 1)
      simp only [zero_add, hB0] at h1
      have h2 : (R - 1) * Δ ≤ R * Δ := Nat.mul_le_mul_right Δ (by omega)
      exact h1.trans (Nat.add_le_add_left h2 _)
    have hRΔ : 2 * (R * Δ) ≤ p ^ 2 := by dsimp [Δ]; have := hyp.hKR; nlinarith
    have hJ : 2 * J ≤ p ^ 2 := by dsimp [J]; have := hyp.hM; nlinarith
    have hdiam : Bh K p r T (R - 1) + J ≤ 10 * p ^ 2 := by
      have hM := hyp.hM; have hT := hyp.hT; nlinarith
    have hI : ∀ x ∈ A₁, 0 ≤ x ∧ x ≤ 0 + 10 * p ^ 2 := by
      intro x hx
      have hlt := (Finset.mem_filter.1 hx).2
      omega
    have hSid1 : IsSidon (A₁ : Set ℕ) :=
      Set.IsSidon.subset hASid (Finset.coe_subset.2 (Finset.filter_subset _ _))
    have hbd := sidon_interval_card_bound hSid1 hI
    by_contra hlt
    push Not at hlt
    have h1 : 5 * p + 1 ≤ A₁.card := hlt
    have h2 : 5 * p ≤ A₁.card - 1 := by omega
    have h3 : (5 * p + 1) * (5 * p) ≤ A₁.card * (A₁.card - 1) := Nat.mul_le_mul h1 h2
    nlinarith
  have hA₂_card : A₂.card ≤ 5 * p := by
    have hstep := (Bh_step_bounds (T := T) hyp.hK (show 1 ≤ p by omega)
      (show 1 ≤ r by omega) H).2
    have hRΔ : 2 * (R * Δ) ≤ p ^ 2 := by dsimp [Δ]; have := hyp.hKR; nlinarith
    have hΔ : 2 * Δ ≤ p ^ 2 := by
      have hR2 : 2 ≤ R := hyp.hR
      have : Δ ≤ R * Δ := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hN_ub : N ≤ Bh K p r T H + J + 10 * p ^ 2 := by
      have hstep' : Bh K p r T (H + 1) ≤ Bh K p r T H + Δ := hstep
      have hQ : Q p = 2 * p ^ 2 := rfl
      have hM := hyp.hM
      nlinarith
    have hI : ∀ x ∈ A₂, Bh K p r T H + J ≤ x ∧ x ≤ (Bh K p r T H + J) + 10 * p ^ 2 := by
      intro x hx
      have ⟨hxA, hge⟩ := Finset.mem_filter.1 hx
      have hxN : x < N := Finset.mem_range.1 (hAN hxA)
      omega
    have hSid2 : IsSidon (A₂ : Set ℕ) :=
      Set.IsSidon.subset hASid (Finset.coe_subset.2 (Finset.filter_subset _ _))
    have hbd := sidon_interval_card_bound hSid2 hI
    by_contra hlt
    push Not at hlt
    have h1 : 5 * p + 1 ≤ A₂.card := hlt
    have h2 : 5 * p ≤ A₂.card - 1 := by omega
    have h3 : (5 * p + 1) * (5 * p) ≤ A₂.card * (A₂.card - 1) := Nat.mul_le_mul h1 h2
    nlinarith
  have hA₃_card : A₃.card ≤ 2 * p := by
    let B₃ := A₃.image (fun x => x / p)
    have hcard_eq : B₃.card = A₃.card := by
      refine Finset.card_image_of_injOn ?_
      intro x hx y hy hxy
      have hpx : p ∣ x := (Finset.mem_filter.1 hx).2
      have hpy : p ∣ y := (Finset.mem_filter.1 hy).2
      have h1 : p * (x / p) = x := Nat.mul_div_cancel' hpx
      have h2 : p * (y / p) = y := Nat.mul_div_cancel' hpy
      dsimp at hxy
      rw [← h1, ← h2, hxy]
    have hSid3 : IsSidon (B₃ : Set ℕ) := by
      intro y₁ hy₁ y₂ hy₂ y₃ hy₃ y₄ hy₄ hsum
      rcases Finset.mem_image.1 (Finset.mem_coe.1 hy₁) with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_image.1 (Finset.mem_coe.1 hy₂) with ⟨x₂, hx₂, rfl⟩
      rcases Finset.mem_image.1 (Finset.mem_coe.1 hy₃) with ⟨x₃, hx₃, rfl⟩
      rcases Finset.mem_image.1 (Finset.mem_coe.1 hy₄) with ⟨x₄, hx₄, rfl⟩
      have hx₁A := (Finset.mem_filter.1 hx₁).1
      have hx₂A := (Finset.mem_filter.1 hx₂).1
      have hx₃A := (Finset.mem_filter.1 hx₃).1
      have hx₄A := (Finset.mem_filter.1 hx₄).1
      have hd₁ := Nat.mul_div_cancel' (Finset.mem_filter.1 hx₁).2
      have hd₂ := Nat.mul_div_cancel' (Finset.mem_filter.1 hx₂).2
      have hd₃ := Nat.mul_div_cancel' (Finset.mem_filter.1 hx₃).2
      have hd₄ := Nat.mul_div_cancel' (Finset.mem_filter.1 hx₄).2
      have hsumX : x₁ + x₃ = x₂ + x₄ := by
        calc x₁ + x₃ = p * (x₁ / p) + p * (x₃ / p) := by rw [hd₁, hd₃]
          _ = p * (x₁ / p + x₃ / p) := by ring
          _ = p * (x₂ / p + x₄ / p) := by rw [hsum]
          _ = p * (x₂ / p) + p * (x₄ / p) := by ring
          _ = x₂ + x₄ := by rw [hd₂, hd₄]
      rcases hASid x₁ hx₁A x₂ hx₂A x₃ hx₃A x₄ hx₄A hsumX with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    have hI : ∀ y ∈ B₃, 0 ≤ y ∧ y ≤ 0 + p ^ 2 := by
      intro y hy
      rcases Finset.mem_image.1 hy with ⟨x, hx, rfl⟩
      have hxN : x < N := Finset.mem_range.1 (hAN (Finset.mem_filter.1 hx).1)
      have hdiv : x / p ≤ N / p := Nat.div_le_div_right hxN.le
      exact ⟨Nat.zero_le _, by simpa using hdiv.trans hyp.hN_div⟩
    have hbd := sidon_interval_card_bound hSid3 hI
    rw [hcard_eq] at hbd
    by_contra hlt
    push Not at hlt
    have h1 : 2 * p + 1 ≤ A₃.card := hlt
    have h2 : 2 * p ≤ A₃.card - 1 := by omega
    have h3 : (2 * p + 1) * (2 * p) ≤ A₃.card * (A₃.card - 1) := Nat.mul_le_mul h1 h2
    nlinarith
  have hAcard : A.card ≤ 14 * p := by
    have h1 : A.card ≤ (S ∪ A₁ ∪ A₂ ∪ A₃).card := Finset.card_le_card hcover
    have h2 : (S ∪ A₁ ∪ A₂ ∪ A₃).card ≤ S.card + A₁.card + A₂.card + A₃.card := by
      calc (S ∪ A₁ ∪ A₂ ∪ A₃).card
          ≤ (S ∪ A₁ ∪ A₂).card + A₃.card := Finset.card_union_le _ _
        _ ≤ (S ∪ A₁).card + A₂.card + A₃.card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ S.card + A₁.card + A₂.card + A₃.card :=
            Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
    omega
  refine ⟨A.image (· + 1), ?_, isMaximalSidonSetIn_shift hAN hASid hAMax, ?_⟩
  · intro y hy
    rcases Finset.mem_image.1 hy with ⟨x, hxA, rfl⟩
    have hxN : x < N := Finset.mem_range.1 (hAN hxA)
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  · calc (A.image (· + 1)).card ≤ A.card := Finset.card_image_le
      _ ≤ 14 * p := hAcard

/- ### Section 9: Bertrand's postulate and Erdős Problem 156 -/

/-- Prime selection at cubic scale using Bertrand's postulate (Section 9, (9.2)). -/
lemma choose_primes_at_scale {Lstar n : ℕ} (hL : 16 ≤ Lstar) (hn : 2 ≤ n) :
    ∃ p r : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ Nat.Prime r ∧ r ≠ 2 ∧
      Lstar * n < p ∧ p ≤ 2 * Lstar * n ∧ n < r ∧ r ≤ 2 * n ∧ r ≤ p := by
  have hLn : Lstar * n ≠ 0 := by nlinarith
  have hn0 : n ≠ 0 := by omega
  obtain ⟨p, hp, hplo, hphi⟩ := Nat.exists_prime_lt_and_le_two_mul (Lstar * n) hLn
  obtain ⟨r, hr, hrlo, hrhi⟩ := Nat.exists_prime_lt_and_le_two_mul n hn0
  refine ⟨p, r, hp, by nlinarith, hr, by omega, hplo, by nlinarith, hrlo, hrhi, by nlinarith⟩

/-- Cube-root floor bound: if `n^3 ≤ N`, then `n ≤ ⌊(N : ℝ)^(1/3)⌋₊`. -/
lemma le_floor_rpow_one_third {n N : ℕ} (h : n ^ 3 ≤ N) :
    n ≤ Nat.floor ((N : ℝ) ^ (1 / 3 : ℝ)) := by
  apply Nat.le_floor
  have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hpow : (n : ℝ) ^ (3 : ℕ) ≤ (N : ℝ) := by exact_mod_cast h
  have hle : ((n : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hpow (by norm_num)
  have hlhs : ((n : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnR]
    norm_num
  linarith

/-- Theorem 1.1 (Section 9): eventually every `{1, ..., N}` admits a maximal Sidon set of size
at most `C * ⌊N^(1/3)⌋₊`. -/
theorem eventual_small_maximal_sets
    (hSign : ∀ {d q : ℕ} {α : Type} (f : Fin q → (Fin d → ℝ) → ℝ),
      (∀ i, IsAffine (f i)) →
      ∀ (S : Set (Fin d → ℝ)) (label : (Fin d → ℝ) → α),
      (∀ u ∈ S, ∀ v ∈ S,
        (∀ i, (0 < f i u ↔ 0 < f i v) ∧ (f i u < 0 ↔ f i v < 0)) →
        label u = label v) →
      ∃ F : Finset α, (∀ v ∈ S, label v ∈ F) ∧
        F.card ≤ ((d + 2) * (q + 1) ^ (d + 1)) ^ 2)
    (hFrac : ∀ {d t B : ℕ} {α : Type} (f g : Fin t → (Fin d → ℝ) → ℝ),
      (∀ i, IsAffine (f i)) → (∀ i, IsAffine (g i)) →
      ∀ (S : Set (Fin d → ℝ)), (∀ v ∈ S, ∀ i, |f i v| ≤ B) →
      ∀ (label : (Fin d → ℝ) → α),
      (∀ u ∈ S, ∀ v ∈ S,
        (∀ i, Int.fract (f i u) < g i u ↔ Int.fract (f i v) < g i v) →
        label u = label v) →
      ∃ F : Finset α, (∀ v ∈ S, label v ∈ F) ∧
        F.card ≤ ((d + 2) * (2 * t * (2 * B + 1) + 1) ^ (d + 1)) ^ 2)
    (hHit : ∀ {b : ℕ}, 2 ≤ b → ∀ (A B : ℕ) (G : ∀ m : ℕ, Finset (Fin m → Finset (Fin b))),
      (∀ m M, M ∈ G m → ∀ i, (M i).Nonempty) →
      (∀ m ≥ 1, (G m).card ≤ A * m ^ B) →
      ∃ (m : ℕ) (hm : 2 ≤ m) (w : Fin m → Fin b),
        ∀ (r : Fin m) M, M ∈ G m →
          ∃ i : Fin m, w ⟨(i.val + r.val) % m, Nat.mod_lt _ (by omega)⟩ ∈ M i)
    (hTwo : ∃ (L₁ L₂ : CoverAlphabet) (K : ℕ), 1 ≤ K ∧
      ∀ p : ℕ, (∃ T < K, HasGoodTags L₁ K p T) ∨ (∃ T < K, HasGoodTags L₂ K p T))
    (hUnion : ∀ (L : CoverAlphabet) (K p r T H : ℕ) (ℓ : ℕ → Fin L.b),
      1 ≤ K → Nat.Prime p → p ≠ 2 → Nat.Prime r → r ≠ 2 → H < r → T < K →
      HasGoodTags L K p T → IsSidon ((seedAnchorSet L K p r T H ℓ : Finset ℕ) : Set ℕ)) :
    ∃ (C N₀ : ℕ), ∀ N ≥ N₀,
      ∃ A : Finset ℕ, Set.IsMaximalSidonSetIn (A : Set ℕ) N ∧
        A.card ≤ C * Nat.floor ((N : ℝ) ^ (1 / 3 : ℝ)) := by
  classical
  obtain ⟨L₁, L₂, K, hK, hPick⟩ := hTwo
  obtain ⟨R₁, hR₁, w₁, hw₁⟩ := exists_periodic_word hSign hFrac hHit L₁ K hK
  obtain ⟨R₂, hR₂, w₂, hw₂⟩ := exists_periodic_word hSign hFrac hHit L₂ K hK
  let Rstar : ℕ := R₁ + R₂
  let Mstar : ℕ := L₁.M + L₂.M
  let Lstar : ℕ := 12 * K * Rstar + 16
  let n₀ : ℕ := 40 * Lstar ^ 2 + 4 * (Mstar + K + 4) + Rstar + 2
  refine ⟨28 * Lstar, n₀ ^ 3, ?_⟩
  intro N hN
  have hEx : ∃ m : ℕ, N < (m + 1) ^ 3 :=
    ⟨N, by
      calc N < N + 1 := Nat.lt_succ_self N
        _ = (N + 1) ^ 1 := (pow_one _).symm
        _ ≤ (N + 1) ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos N) (by decide)⟩
  let n : ℕ := Nat.find hEx
  have hn_hi : N < (n + 1) ^ 3 := Nat.find_spec hEx
  have hn0_ge2 : 2 ≤ n₀ := by dsimp [n₀]; omega
  have hn_ge_n0 : n₀ ≤ n := by
    by_contra hlt
    have hle : n + 1 ≤ n₀ := by omega
    have hpow : (n + 1) ^ 3 ≤ n₀ ^ 3 := Nat.pow_le_pow_left hle 3
    omega
  have hn_pos : 1 ≤ n := by omega
  have hn_lo : n ^ 3 ≤ N := by
    have hpred : ¬ (N < (n - 1 + 1) ^ 3) := Nat.find_min hEx (by omega)
    have hEq : n - 1 + 1 = n := by omega
    rw [hEq] at hpred
    omega
  obtain ⟨p, r, hp, hp2, hr, hr2, hplo, hphi, hrlo, hrhi, hrp⟩ :=
    choose_primes_at_scale (by dsimp [Lstar]; omega : 16 ≤ Lstar) (by omega : 2 ≤ n)
  have hLstar_ge : 16 ≤ Lstar := by dsimp [Lstar]; omega
  have hBuild : ∀ (L : CoverAlphabet) (R : ℕ) (hR : 2 ≤ R) (w : Fin R → Fin L.b),
      IsPeriodicCover L K R hR w → R ≤ Rstar → L.M ≤ Mstar →
      (∃ T < K, HasGoodTags L K p T) →
      ∃ A : Finset ℕ, Set.IsMaximalSidonSetIn (A : Set ℕ) N ∧
        A.card ≤ 28 * Lstar * Nat.floor ((N : ℝ) ^ (1 / 3 : ℝ)) := by
    intro L R hR w hw hRle hMle ⟨T, hT, hTag⟩
    have hyp : PlacementHyp L K R p r T N := {
      hK := hK
      hR := hR
      hp := hp
      hp2 := hp2
      hr := hr
      hr2 := hr2
      hrp := hrp
      hT := hT
      hM := by
        have h1 : 4 * (L.M + K + 4) ≤ n₀ := by dsimp [n₀]; omega
        have h2 : n ≤ Lstar * n := Nat.le_mul_of_pos_left n (by omega)
        omega
      hKR := by
        have h1 : 6 * K * R * r ≤ 12 * K * Rstar * n := by
          have : R * r ≤ Rstar * (2 * n) := Nat.mul_le_mul hRle hrhi
          nlinarith
        have h2 : 12 * K * Rstar * n ≤ Lstar * n := by
          dsimp [Lstar]; nlinarith
        omega
      hRr := by
        have : R ≤ n₀ := by dsimp [n₀]; omega
        omega
      hN_lo := by
        have h1 : 10 * p ^ 2 ≤ 40 * Lstar ^ 2 * n ^ 2 := by nlinarith
        have h2 : 40 * Lstar ^ 2 ≤ n₀ := by dsimp [n₀]; omega
        have h3 : 40 * Lstar ^ 2 * n ^ 2 ≤ n ^ 3 := by
          calc 40 * Lstar ^ 2 * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right _ (by omega)
            _ = n ^ 3 := by ring
        omega
      hN_hi := by
        have hr2_ge : 2 ≤ r := hr.two_le
        have har_ge : r ^ 2 ≤ ar r (r - 1) := by
          unfold ar
          have h1 : r ≤ 2 * (r - 1) := by omega
          have h2 : r * r ≤ r * (2 * (r - 1)) := Nat.mul_le_mul_left r h1
          calc r ^ 2 = r * r := sq r
            _ ≤ r * (2 * (r - 1)) := h2
            _ = 2 * r * (r - 1) := by ring
            _ ≤ 2 * r * (r - 1) + (r - 1) ^ 2 % r := Nat.le_add_right _ _
        have hBh_ge : p * (K * r ^ 2) ≤ Bh K p r T (r - 1) := by
          unfold Bh
          have : K * r ^ 2 ≤ K * ar r (r - 1) + 4 * p + T := by
            have := Nat.mul_le_mul_left K har_ge; omega
          exact Nat.mul_le_mul_left p this
        have hKr2 : r ^ 2 ≤ K * r ^ 2 := Nat.le_mul_of_pos_left _ hK
        have hp16 : 16 * n ≤ p := by nlinarith
        have hrn2 : n ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hrlo.le 2
        have h16 : 16 * n ^ 3 ≤ p * (K * r ^ 2) := by
          calc 16 * n ^ 3 = (16 * n) * n ^ 2 := by ring
            _ ≤ p * r ^ 2 := Nat.mul_le_mul hp16 hrn2
            _ ≤ p * (K * r ^ 2) := Nat.mul_le_mul_left p hKr2
        have hcube : (n + 1) ^ 3 ≤ 16 * n ^ 3 := by
          calc (n + 1) ^ 3 ≤ (2 * n) ^ 3 := Nat.pow_le_pow_left (by omega) 3
            _ = 8 * n ^ 3 := by ring
            _ ≤ 16 * n ^ 3 := by omega
        omega
      hN_div := by
        apply Nat.div_le_of_le_mul
        have hnp : n + 1 ≤ p := by nlinarith
        have hpow : (n + 1) ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hnp 3
        calc N ≤ (n + 1) ^ 3 := hn_hi.le
          _ ≤ p ^ 3 := hpow
          _ = p * p ^ 2 := by ring
    }
    obtain ⟨A, _, hAMax, hAcard⟩ := exists_maximal_sidon_completion_shifted hyp hw
      (fun H hHr => hUnion L K p r T H _ hK hp hp2 hr hr2 hHr hT hTag)
    refine ⟨A, hAMax, ?_⟩
    have hfl := le_floor_rpow_one_third hn_lo
    calc A.card ≤ 14 * p := hAcard
      _ ≤ 14 * (2 * Lstar * n) := Nat.mul_le_mul_left 14 hphi
      _ = 28 * Lstar * n := by ring
      _ ≤ 28 * Lstar * Nat.floor ((N : ℝ) ^ (1 / 3 : ℝ)) := Nat.mul_le_mul_left _ hfl
  rcases hPick p with h1 | h2
  · exact hBuild L₁ R₁ hR₁ w₁ hw₁ (by dsimp [Rstar]; omega) (by dsimp [Mstar]; omega) h1
  · exact hBuild L₂ R₂ hR₂ w₂ hw₂ (by dsimp [Rstar]; omega) (by dsimp [Mstar]; omega) h2

/-- Bridge from `eventual_small_maximal_sets` to the asymptotic statement of Erdős Problem 156:
`(fun N ↦ (minMaximalSidonSet N : ℝ)) =O[atTop] (fun N ↦ (N : ℝ) ^ (1 / 3 : ℝ))`. -/
theorem erdos_156_of_eventual
    (hEv : ∃ (C N₀ : ℕ), ∀ N ≥ N₀,
      ∃ A : Finset ℕ, Set.IsMaximalSidonSetIn (A : Set ℕ) N ∧
        A.card ≤ C * Nat.floor ((N : ℝ) ^ (1 / 3 : ℝ))) :
    (fun N ↦ (minMaximalSidonSet N : ℝ)) =O[atTop] (fun N ↦ (N : ℝ) ^ (1 / 3 : ℝ)) := by
  classical
  obtain ⟨C, N₀, hC⟩ := hEv
  rw [Asymptotics.isBigO_iff]
  refine ⟨(C : ℝ), Filter.eventually_atTop.2 ⟨N₀, fun N hN => ?_⟩⟩
  obtain ⟨A, hAMax, hAcard⟩ := hC N hN
  have hAsub : A ⊆ Finset.Icc 1 N := by
    intro x hx
    have hxIcc := hAMax.1 (Finset.mem_coe.2 hx)
    exact Finset.mem_Icc.2 hxIcc
  have hMem : A.card ∈ ((((Finset.Icc 1 N).powerset.filter fun (B : Finset ℕ) ↦
      Set.IsMaximalSidonSetIn (B : Set ℕ) N).image Finset.card : Finset ℕ) : Set ℕ) := by
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨A, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hAsub, hAMax⟩, rfl⟩
  have hInf : minMaximalSidonSet N ≤ A.card := by
    unfold minMaximalSidonSet
    exact Nat.sInf_le hMem
  have hRpow_nn : (0 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hRpow_nn]
  calc (minMaximalSidonSet N : ℝ)
      ≤ (A.card : ℝ) := by exact_mod_cast hInf
    _ ≤ ((C * Nat.floor ((N : ℝ) ^ (1 / 3 : ℝ)) : ℕ) : ℝ) := by exact_mod_cast hAcard
    _ = (C : ℝ) * (Nat.floor ((N : ℝ) ^ (1 / 3 : ℝ)) : ℝ) := by push_cast; rfl
    _ ≤ (C : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.floor_le hRpow_nn) (Nat.cast_nonneg C)

end Erdos156Window

namespace Erdos156Glue

private lemma fracPartBound : Erdos156Seed.FracPartBoundProp := by
  intro d t B f g S hf hg hB
  classical
  let label : (Fin d → ℝ) → (Fin t → Bool) := fun v i ↦
    open scoped Classical in decide (Int.fract (f i v) < g i v)
  obtain ⟨F, hFmem, hFcard⟩ :=
    Erdos156Patterns.fractional_part_tests_card_le f g hf hg S hB label
      (fun u _ v _ h ↦ by
        funext i
        dsimp only [label]
        simp [h i])
  have hsub : Set.image label S ⊆ (F : Set (Fin t → Bool)) := by
    rintro _ ⟨v, hv, rfl⟩
    exact Finset.mem_coe.mpr (hFmem v hv)
  calc (Set.image label S).ncard
      ≤ (F : Set (Fin t → Bool)).ncard := Set.ncard_le_ncard hsub F.finite_toSet
    _ = F.card := Set.ncard_coe_finset F
    _ ≤ ((d + 2) * (2 * t * (2 * B + 1) + 1) ^ (d + 1)) ^ 2 := hFcard

private lemma hittingWord : Erdos156Seed.HittingWordProp := by
  intro b A B hb 𝒢 hne hcard
  classical
  let r : ℝ := ((b - 1 : ℕ) : ℝ) / (b : ℝ)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt_one : r < 1 := by
    dsimp only [r]
    rw [div_lt_one hb_pos]
    have : b - 1 < b := by omega
    exact_mod_cast this
  have htend : Tendsto (fun m : ℕ ↦ (A : ℝ) * ((m : ℝ) ^ B * r ^ m)) atTop (nhds 0) := by
    simpa [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one B hr_nonneg hr_lt_one).const_mul (A : ℝ)
  have hev : ∀ᶠ m : ℕ in atTop, (A : ℝ) * ((m : ℝ) ^ B * r ^ m) < 1 :=
    htend.eventually (gt_mem_nhds zero_lt_one)
  rcases Filter.eventually_atTop.mp hev with ⟨M₀, hM₀⟩
  refine ⟨max M₀ 1, fun m hm ↦ ?_⟩
  have hreal_lt : (A : ℝ) * ((m : ℝ) ^ B * r ^ m) < 1 := hM₀ m (le_trans (le_max_left _ _) hm)
  have hnat_lt : A * m ^ B * (b - 1) ^ m < b ^ m := by
    have hbp : (0 : ℝ) < (b : ℝ) ^ m := pow_pos hb_pos m
    have hmul : (A : ℝ) * ((m : ℝ) ^ B * (((b - 1 : ℕ) : ℝ) ^ m / (b : ℝ) ^ m)) < 1 := by
      simpa [r, div_pow] using hreal_lt
    have h2 : (A : ℝ) * (m : ℝ) ^ B * ((b - 1 : ℕ) : ℝ) ^ m < (b : ℝ) ^ m := by
      have := mul_lt_mul_of_pos_right hmul hbp
      field_simp [hbp.ne'] at this
      linarith
    exact_mod_cast h2
  let bad (G : Fin m → Finset (Fin b)) : Finset (Fin m → Fin b) :=
    Finset.univ.filter (fun w ↦ ∀ i : Fin m, w i ∉ G i)
  have hbad_card : ∀ G ∈ 𝒢 m, (bad G).card ≤ (b - 1) ^ m := by
    intro G hG
    have hmap : bad G = Fintype.piFinset (fun i : Fin m ↦ (G i)ᶜ) := by
      ext w
      simp [bad, Fintype.mem_piFinset]
    rw [hmap, Fintype.card_piFinset]
    calc ∏ i : Fin m, ((G i)ᶜ).card
        ≤ ∏ _i : Fin m, (b - 1) := by
          refine Finset.prod_le_prod fun i _ ↦ ?_
          rw [Finset.card_compl, Fintype.card_fin]
          have hpos_i : 1 ≤ (G i).card := Finset.card_pos.mpr (hne m G hG i)
          omega
      _ = (b - 1) ^ m := by simp
  let allBad : Finset (Fin m → Fin b) := (𝒢 m).biUnion bad
  have hallBad_lt : allBad.card < (Finset.univ : Finset (Fin m → Fin b)).card := by
    rw [Finset.card_univ, Fintype.card_pi]
    simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    have hle : allBad.card ≤ A * m ^ B * (b - 1) ^ m := by
      calc allBad.card
          ≤ ∑ G ∈ 𝒢 m, (bad G).card := Finset.card_biUnion_le
        _ ≤ ∑ _G ∈ 𝒢 m, (b - 1) ^ m := Finset.sum_le_sum fun G hG ↦ hbad_card G hG
        _ = (𝒢 m).card * (b - 1) ^ m := by simp [Finset.sum_const, smul_eq_mul]
        _ ≤ A * m ^ B * (b - 1) ^ m := Nat.mul_le_mul_right _ (hcard m)
    exact lt_of_le_of_lt hle hnat_lt
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hallBad_lt
  refine ⟨w, fun G hG ↦ ?_⟩
  by_contra hnone
  push Not at hnone
  apply hw
  exact Finset.mem_biUnion.mpr ⟨G, hG, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnone⟩⟩

private def toWindowAlphabet (L : Erdos156Seed.CoverAlphabet) :
    Erdos156Window.CoverAlphabet where
  b := L.b
  hb := L.hb
  M := L.M
  δ := L.δ
  ε := L.ε
  hδ := L.hδ_le
  hε := L.hε_le
  hSidon := L.delta_sidon
  hCover := fun p hp hp2 y hndvd hlo hhi ↦ by
    obtain ⟨ℓ, t, u, ht, hu, heq⟩ := L.covers p hp (hp.odd_of_ne_two hp2) y hlo hhi hndvd
    refine ⟨ℓ, t, u, ht, hu, ?_⟩
    convert heq using 1
    simp only [Nat.cast_mul, Erdos156Seed.cp, Erdos156Window.cp, Erdos156Seed.Q, Erdos156Window.Q]

private def toSeedAlphabet (L : Erdos156Window.CoverAlphabet) :
    Erdos156Seed.CoverAlphabet where
  b := L.b
  hb := L.hb
  M := L.M
  δ := L.δ
  ε := L.ε
  hδ_le := L.hδ
  hε_le := L.hε
  delta_sidon := L.hSidon
  covers := fun p hp hodd y hlo hhi hndvd ↦ by
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (by decide : ¬ Odd 2) hodd
    obtain ⟨ℓ, t, u, ht, hu, heq⟩ := L.hCover p hp hp2 y hndvd hlo hhi
    refine ⟨ℓ, t, u, ht, hu, ?_⟩
    convert heq using 1
    simp only [Nat.cast_mul, Erdos156Seed.cp, Erdos156Window.cp, Erdos156Seed.Q, Erdos156Window.Q]

private lemma compat_to_goodTags {L : Erdos156Seed.CoverAlphabet} {K p T : ℕ}
    (h : Erdos156Seed.CompatibleShift L K p T) :
    T < K ∧ Erdos156Window.HasGoodTags (toWindowAlphabet L) K p T :=
  ⟨h.1, fun i j k l hmod ↦ h.2.1 i j k l hmod, fun i j k hmod ↦ h.2.2 i j k hmod⟩

private lemma goodTags_to_compat {L : Erdos156Window.CoverAlphabet} {K p T : ℕ}
    (hT : T < K) (hTag : Erdos156Window.HasGoodTags L K p T) :
    Erdos156Seed.CompatibleShift (toSeedAlphabet L) K p T :=
  ⟨hT, fun i j k l hmod ↦ hTag.1 i j k l hmod, fun i j k hmod ↦ hTag.2 i j k hmod⟩

private lemma union_isSidon
    (L : Erdos156Window.CoverAlphabet) (K p r T H : ℕ) (ℓ : ℕ → Fin L.b)
    (hK : 1 ≤ K) (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hr : Nat.Prime r) (hr2 : r ≠ 2) (hHr : H < r) (hT : T < K)
    (hTag : Erdos156Window.HasGoodTags L K p T) :
    IsSidon ((Erdos156Window.seedAnchorSet L K p r T H ℓ : Finset ℕ) : Set ℕ) := by
  have hSid := Erdos156Seed.seed_anchor_union_isSidon
    (L := toSeedAlphabet L) (K := K) (p := p) (r := r) (T := T) (H := H)
    hp (hp.odd_of_ne_two hp2) hr (hr.odd_of_ne_two hr2) hHr hK
    (goodTags_to_compat hT hTag) ℓ
  have hEq : Erdos156Window.seedAnchorSet L K p r T H ℓ =
      Erdos156Seed.Cp p ∪ (Finset.range (H + 1)).image
        (Erdos156Seed.Ah (toSeedAlphabet L) K p r T ℓ) := by
    unfold Erdos156Window.seedAnchorSet
    congr 1
    refine Finset.image_congr fun h _ ↦ ?_
    rw [Erdos156Window.Ah_eq_Bh_add]
    rfl
  rw [hEq]
  exact hSid

theorem erdos_156_proof :
    (fun N ↦ (Erdos156Window.minMaximalSidonSet N : ℝ)) =O[atTop]
      (fun N ↦ (N : ℝ) ^ (1 / 3 : ℝ)) := by
  apply Erdos156Window.erdos_156_of_eventual
  refine Erdos156Window.eventual_small_maximal_sets
    (fun f hf S label hdet ↦ Erdos156Patterns.affine_sign_patterns_card_le f hf S label hdet)
    (fun f g hf hg S hB label hdet ↦
      Erdos156Patterns.fractional_part_tests_card_le f g hf hg S hB label hdet)
    (fun hb A B G hne hcard ↦
      Erdos156Patterns.exists_hitting_word_rotations hb A B G hne hcard)
    ?_ union_isSidon
  obtain ⟨L₁, L₂, K, hK, hPick⟩ :=
    Erdos156Seed.exists_two_tagged_alphabets fracPartBound hittingWord
  refine ⟨toWindowAlphabet L₁, toWindowAlphabet L₂, K, hK, fun p ↦ ?_⟩
  rcases hPick p with ⟨T, hT⟩ | ⟨T, hT⟩
  · exact Or.inl ⟨T, compat_to_goodTags hT⟩
  · exact Or.inr ⟨T, compat_to_goodTags hT⟩

end Erdos156Glue

end Erdos156Helpers

section

open _root_.Finset _root_.Filter

/-- The size of the smallest maximal Sidon set in `{1, ..., N}`. -/
noncomputable def minMaximalSidonSet (N : ℕ) : ℕ :=
  open scoped Classical in
  sInf (((Icc 1 N).powerset.filter fun (A : Finset ℕ) ↦
    Set.IsMaximalSidonSetIn (A : Set ℕ) N).image card : Set ℕ)

theorem erdos_156_proof :
    (fun N ↦ (minMaximalSidonSet N : ℝ)) =O[atTop] (fun N ↦ (N : ℝ) ^ (1 / 3 : ℝ)) :=
  Erdos156Glue.erdos_156_proof

end
/-! ### Upstream module `Solution.lean` -/

/-!
# Proved Solution

Connects `Erdos156.erdos_156` (matching `Challenge.lean` and
`FormalConjectures/ErdosProblems/156.lean`) to the complete sorry-free
proof `Erdos156.erdos_156_proof`.
-/

section

open _root_.Finset _root_.Filter

theorem erdos_156 :
    (fun N ↦ (minMaximalSidonSet N : ℝ)) =O[atTop] (fun N ↦ (N : ℝ) ^ (1 / 3 : ℝ)) :=
  erdos_156_proof

end

#print axioms erdos_156
-- 'Erdos156.erdos_156' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos156
