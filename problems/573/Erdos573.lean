import Mathlib

namespace Erdos573

/-
# Erdős Problem 573

Is it true that
\[\mathrm{ex}(n;\{C_3,C_4\})\sim (n/2)^{3/2}?\]

The answer is **no**, as Howe, Huffman, Kohlmeyer and Kruer proved. `erdos_573` shows that the ratio
of $\mathrm{ex}(n;\{C_3,C_4\})$ to $(n/2)^{3/2}$ does not tend to $1$: for infinitely many $n$ it is
larger than $1.00001$.

Formalised by Mira Leung in `miraleung/formal-conjectures-proofs` (`erdos-573/Solution.lean`); the 6
modules forming its import closure are flattened here in dependency order, with the `module` and
`public` keywords removed. One tactic step was adjusted so that it works with all of Mathlib
imported. No mathematical content is changed.

Declarations that `erdos_573` does not depend on have been removed.
-/
/-! ### Upstream module `Erdos573/FieldData.lean` -/

namespace Erdos573Clean

instance : Fact (Nat.Prime 659) := ⟨by norm_num⟩

/-- Generator `2^14 mod 659 = 568` of the order-47 subgroup `M ≤ (ZMod 659)ˣ`. -/
def mGen : ZMod 659 := 568

/-- Subgroup `M ≤ (ZMod 659)ˣ` of order `47` (index `14`). -/
def MSet : Finset (ZMod 659) :=
  (Finset.range 47).image (fun i => mGen ^ i)

/-- First piece-half label set `S = {1, ..., 7}` in `ZMod 659`. -/
def SSet : Finset (ZMod 659) := {1, 2, 3, 4, 5, 6, 7}

/-- Second piece-half label set `T = {-1, ..., -7}` in `ZMod 659`. -/
def TSet : Finset (ZMod 659) := {-1, -2, -3, -4, -5, -6, -7}

/-- Forbidden `φ(u⁻¹)` values `F = {1, ..., 10}` in `ZMod 659`. -/
def FSet : Finset (ZMod 659) := {1, 2, 3, 4, 5, 6, 7, 8, 9, 10}

/-- The label set in `ZMod 659` for piece `(m, b)`. -/
def pieceLabels (m : ZMod 659) (b : Bool) : Finset (ZMod 659) :=
  (if b then SSet else TSet).image (m * ·)

lemma mGen_pow_47 : mGen ^ 47 = 1 := by decide
lemma mGen_ne_zero : mGen ≠ 0 := by decide

private lemma mGen_pow_ne_one : ∀ k ∈ Finset.Ioo 0 47, mGen ^ k ≠ 1 := by decide

lemma MSet_card : MSet.card = 47 := by
  rw [MSet, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  rw [Finset.coe_range, Set.mem_Iio] at hi hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hpow : mGen ^ (j - i) = 1 := by
      have h1 : mGen ^ i * mGen ^ (j - i) = mGen ^ i * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' h.le, mul_one]
        exact hij.symm
      exact mul_left_cancel₀ (pow_ne_zero i mGen_ne_zero) h1
    exact mGen_pow_ne_one (j - i) (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩) hpow
  · have hpow : mGen ^ (i - j) = 1 := by
      have h1 : mGen ^ j * mGen ^ (i - j) = mGen ^ j * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' h.le, mul_one]
        exact hij
      exact mul_left_cancel₀ (pow_ne_zero j mGen_ne_zero) h1
    exact mGen_pow_ne_one (i - j) (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩) hpow

lemma SSet_card : SSet.card = 7 := by decide
lemma TSet_card : TSet.card = 7 := by decide
lemma FSet_card : FSet.card = 10 := by decide

lemma zero_not_mem_FSet : (0 : ZMod 659) ∉ FSet := by decide
lemma zero_not_mem_SSet : (0 : ZMod 659) ∉ SSet := by decide
lemma zero_not_mem_TSet : (0 : ZMod 659) ∉ TSet := by decide

lemma ne_zero_of_mem_MSet {m : ZMod 659} (hm : m ∈ MSet) : m ≠ 0 := by
  simp only [MSet, Finset.mem_image, Finset.mem_range] at hm
  rcases hm with ⟨i, _, rfl⟩
  exact pow_ne_zero i mGen_ne_zero

lemma mul_mem_MSet {m₁ m₂ : ZMod 659} (hm₁ : m₁ ∈ MSet) (hm₂ : m₂ ∈ MSet) :
    m₁ * m₂ ∈ MSet := by
  simp only [MSet, Finset.mem_image, Finset.mem_range] at hm₁ hm₂ ⊢
  rcases hm₁ with ⟨i, _, rfl⟩
  rcases hm₂ with ⟨j, _, rfl⟩
  refine ⟨(i + j) % 47, Nat.mod_lt _ (by norm_num), ?_⟩
  rw [← pow_add]
  have hdiv : i + j = 47 * ((i + j) / 47) + (i + j) % 47 := (Nat.div_add_mod (i + j) 47).symm
  calc mGen ^ ((i + j) % 47)
      = (mGen ^ 47) ^ ((i + j) / 47) * mGen ^ ((i + j) % 47) := by rw [mGen_pow_47, one_pow, one_mul]
    _ = mGen ^ (47 * ((i + j) / 47) + (i + j) % 47) := by rw [pow_add, pow_mul]
    _ = mGen ^ (i + j) := by rw [← hdiv]

lemma inv_mem_MSet {m : ZMod 659} (hm : m ∈ MSet) : m⁻¹ ∈ MSet := by
  simp only [MSet, Finset.mem_image, Finset.mem_range] at hm ⊢
  rcases hm with ⟨i, hi, rfl⟩
  refine ⟨(47 - i) % 47, Nat.mod_lt _ (by norm_num), ?_⟩
  refine (inv_eq_of_mul_eq_one_right ?_).symm
  rw [← pow_add]
  have h47 : i + (47 - i) % 47 = 47 * ((i + (47 - i) % 47) / 47) := by omega
  rw [h47, pow_mul, mGen_pow_47, one_pow]

lemma mem_FSet_of_mem_SSet {s : ZMod 659} (hs : s ∈ SSet) : s ∈ FSet := by
  simp only [SSet, FSet, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma neg_mem_FSet_of_mem_TSet {t : ZMod 659} (ht : t ∈ TSet) : -t ∈ FSet := by
  simp only [TSet, FSet, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma ne_zero_of_mem_pieceLabels {m : ZMod 659} (hm : m ∈ MSet) (b : Bool) {c : ZMod 659}
    (hc : c ∈ pieceLabels m b) : c ≠ 0 := by
  have hm0 : m ≠ 0 := ne_zero_of_mem_MSet hm
  simp only [pieceLabels, Finset.mem_image] at hc
  rcases hc with ⟨a, ha, rfl⟩
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at ha
  · exact mul_ne_zero hm0 (fun h => zero_not_mem_TSet (h ▸ ha))
  · exact mul_ne_zero hm0 (fun h => zero_not_mem_SSet (h ▸ ha))

lemma pieceLabels_card {m : ZMod 659} (hm : m ∈ MSet) (b : Bool) :
    (pieceLabels m b).card = 7 := by
  have hm0 : m ≠ 0 := ne_zero_of_mem_MSet hm
  rw [pieceLabels, Finset.card_image_of_injective _ (mul_right_injective₀ hm0)]
  cases b
  · exact TSet_card
  · exact SSet_card

/-- A element `x ∈ ZMod 659` is in `MSet` iff `x ≠ 0 ∧ x ^ 47 = 1`, wait:
`x ∈ MSet → x ^ 47 = 1`, which is way faster to negate (`x ^ 47 ≠ 1`)! -/
private lemma pow_47_eq_one_of_mem_MSet {m : ZMod 659} (hm : m ∈ MSet) : m ^ 47 = 1 := by
  simp only [MSet, Finset.mem_image, Finset.mem_range] at hm
  rcases hm with ⟨i, _, rfl⟩
  rw [← pow_mul, mul_comm, pow_mul, mGen_pow_47, one_pow]

private lemma ST_ratio_pow_47_ne_one :
    ∀ a ∈ SSet ∪ TSet, ∀ b ∈ SSet ∪ TSet, a ≠ b → (a * b⁻¹) ^ 47 ≠ 1 := by
  decide +kernel

private lemma SSet_disjoint_TSet : Disjoint SSet TSet := by decide

lemma pieceLabels_disjoint :
    ∀ m₁ ∈ MSet, ∀ m₂ ∈ MSet, ∀ b₁ b₂ : Bool,
      (m₁, b₁) ≠ (m₂, b₂) → Disjoint (pieceLabels m₁ b₁) (pieceLabels m₂ b₂) := by
  intro m₁ hm₁ m₂ hm₂ b₁ b₂ hne
  rw [Finset.disjoint_left]
  intro c hc₁ hc₂
  simp only [pieceLabels, Finset.mem_image] at hc₁ hc₂
  rcases hc₁ with ⟨a₁, ha₁, rfl⟩
  rcases hc₂ with ⟨a₂, ha₂, heq⟩
  have hm₁0 : m₁ ≠ 0 := ne_zero_of_mem_MSet hm₁
  have ha₁_ST : a₁ ∈ SSet ∪ TSet := by
    cases b₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] at ha₁
    · exact Finset.mem_union_right _ ha₁
    · exact Finset.mem_union_left _ ha₁
  have ha₂_ST : a₂ ∈ SSet ∪ TSet := by
    cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at ha₂
    · exact Finset.mem_union_right _ ha₂
    · exact Finset.mem_union_left _ ha₂
  have ha₂0 : a₂ ≠ 0 := by
    rcases Finset.mem_union.mp ha₂_ST with h | h
    · exact fun h0 => zero_not_mem_SSet (h0 ▸ h)
    · exact fun h0 => zero_not_mem_TSet (h0 ▸ h)
  by_cases ha : a₁ = a₂
  · subst ha
    have hm_eq : m₁ = m₂ := mul_right_cancel₀ ha₂0 heq.symm
    subst hm_eq
    have hb : b₁ ≠ b₂ := fun h => hne (by subst h; rfl)
    cases b₁ <;> cases b₂ <;> simp at hb ha₁ ha₂
    · exact Finset.disjoint_left.mp SSet_disjoint_TSet ha₂ ha₁
    · exact Finset.disjoint_left.mp SSet_disjoint_TSet ha₁ ha₂
  · have hratio : a₁ * a₂⁻¹ = m₁⁻¹ * m₂ := by
      have h1 : m₁ * a₁ = m₂ * a₂ := heq.symm
      calc a₁ * a₂⁻¹ = m₁⁻¹ * (m₁ * a₁) * a₂⁻¹ := by rw [← mul_assoc, inv_mul_cancel₀ hm₁0, one_mul]
        _ = m₁⁻¹ * (m₂ * a₂) * a₂⁻¹ := by rw [h1]
        _ = m₁⁻¹ * m₂ := by rw [mul_assoc, mul_assoc, mul_inv_cancel₀ ha₂0, mul_one]
    have hmem : a₁ * a₂⁻¹ ∈ MSet := hratio ▸ mul_mem_MSet (inv_mem_MSet hm₁) hm₂
    exact ST_ratio_pow_47_ne_one a₁ ha₁_ST a₂ ha₂_ST ha (pow_47_eq_one_of_mem_MSet hmem)

lemma internal_pairs_card :
    ((SSet ×ˢ TSet).filter fun p => p.1 - p.2 ∈ FSet).card = 39 := by
  decide

end Erdos573Clean

/-! ### Upstream module `Erdos573/AffineGraph.lean` -/

namespace Erdos573Clean

section Construction

variable (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod 659) K]
variable (φ : K →ₗ[ZMod 659] ZMod 659)

/-- Allowed `u`-coordinates in the root part `A`: `u ≠ 0` and `φ(u⁻¹) ∉ FSet`. -/
def USet : Finset K :=
  Finset.univ.filter fun u => u ≠ 0 ∧ φ u⁻¹ ∉ FSet

/-- Allowed `x`-coordinates in piece `(m, b)`: `φ(x) ∈ pieceLabels m b`. -/
def pieceXSet (m : ZMod 659) (b : Bool) : Finset K :=
  Finset.univ.filter fun x => φ x ∈ pieceLabels m b

/-- Root part vertices `A = U × K`. -/
abbrev RootV := USet K φ × K

/-- Piece index `(m, b)` with `m ∈ MSet` and `b : Bool`. -/
abbrev PieceIdx := MSet × Bool

/-- Piece part vertices `⨆_{m ∈ M} (B_m ⊔ C_m)`. -/
abbrev PieceV := (Σ idx : PieceIdx, pieceXSet K φ idx.1.1 idx.2) × K

/-- Vertex type of the counterexample graph `G_q`. -/
abbrev Vertex := RootV K φ ⊕ PieceV K φ

variable {K φ}

omit [DecidableEq K] in
lemma pieceX_ne_zero {m : ZMod 659} (hm : m ∈ MSet) {b : Bool} {x : K}
    (hx : x ∈ pieceXSet K φ m b) : x ≠ 0 := by
  simp only [pieceXSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  intro h0
  rw [h0, map_zero] at hx
  exact ne_zero_of_mem_pieceLabels hm b hx rfl

lemma rootU_ne_zero {u : K} (hu : u ∈ USet K φ) : u ≠ 0 := by
  simp only [USet, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  exact hu.1

lemma rootU_inv_not_mem {u : K} (hu : u ∈ USet K φ) : φ u⁻¹ ∉ FSet := by
  simp only [USet, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  exact hu.2

/-- Internal adjacency condition between a `true`-piece vertex `(x, y)` and a
`false`-piece vertex `(z, w)` in the same piece `m ∈ MSet`. -/
def internalAdj (m : ZMod 659) (x y z w : K) : Prop :=
  y - w = m • (x⁻¹ * z⁻¹) ∧ φ (m⁻¹ • x) - φ (m⁻¹ • z) ∈ FSet

instance (m : ZMod 659) (x y z w : K) : Decidable (internalAdj (φ := φ) m x y z w) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Adjacency relation of the counterexample graph `G_q`. -/
def graphAdj : Vertex K φ → Vertex K φ → Prop
  | Sum.inl (u, v), Sum.inr (⟨_, ⟨x, _⟩⟩, y) => v - y = u.1 * x⁻¹
  | Sum.inr (⟨_, ⟨x, _⟩⟩, y), Sum.inl (u, v) => v - y = u.1 * x⁻¹
  | Sum.inr (⟨⟨⟨m₁, _⟩, b₁⟩, ⟨x₁, _⟩⟩, y₁), Sum.inr (⟨⟨⟨m₂, _⟩, b₂⟩, ⟨x₂, _⟩⟩, y₂) =>
      m₁ = m₂ ∧ b₁ ≠ b₂ ∧
        if b₁ then internalAdj (φ := φ) m₁ x₁ y₁ x₂ y₂
        else internalAdj (φ := φ) m₂ x₂ y₂ x₁ y₁
  | Sum.inl _, Sum.inl _ => False

lemma graphAdj_symm : Std.Symm (graphAdj (K := K) (φ := φ)) := by
  refine ⟨?_⟩
  rintro (⟨u, v⟩ | ⟨⟨⟨⟨m₁, hm₁⟩, b₁⟩, ⟨x₁, hx₁⟩⟩, y₁⟩)
         (⟨u', v'⟩ | ⟨⟨⟨⟨m₂, hm₂⟩, b₂⟩, ⟨x₂, hx₂⟩⟩, y₂⟩) h
  · exact h
  · exact h
  · exact h
  · rcases h with ⟨rfl, hb, hadj⟩
    refine ⟨rfl, hb.symm, ?_⟩
    cases b₁ <;> cases b₂ <;> simp only [ne_eq, not_true_eq_false, Bool.false_eq_true] at hb
    · simpa using hadj
    · simpa using hadj

lemma graphAdj_loopless : Std.Irrefl (graphAdj (K := K) (φ := φ)) := by
  refine ⟨fun v h => ?_⟩
  rcases v with ⟨u, v⟩ | ⟨⟨⟨⟨m, hm⟩, b⟩, ⟨x, hx⟩⟩, y⟩
  · exact h
  · exact h.2.1 rfl

variable (K φ)

/-- The clean-room counterexample graph `G_q` over `(K, φ)`. -/
def affineGraph : SimpleGraph (Vertex K φ) where
  Adj := graphAdj
  symm := graphAdj_symm
  loopless := graphAdj_loopless

instance : DecidableRel (affineGraph K φ).Adj := by
  intro a b
  rcases a with ⟨u, v⟩ | ⟨⟨⟨⟨m₁, hm₁⟩, b₁⟩, ⟨x₁, hx₁⟩⟩, y₁⟩ <;>
  rcases b with ⟨u', v'⟩ | ⟨⟨⟨⟨m₂, hm₂⟩, b₂⟩, ⟨x₂, hx₂⟩⟩, y₂⟩
  · exact inferInstanceAs (Decidable False)
  · exact inferInstanceAs (Decidable (v - y₂ = u.1 * x₂⁻¹))
  · exact inferInstanceAs (Decidable (v' - y₁ = u'.1 * x₁⁻¹))
  · exact inferInstanceAs (Decidable (m₁ = m₂ ∧ b₁ ≠ b₂ ∧
      if b₁ then internalAdj (φ := φ) m₁ x₁ y₁ x₂ y₂
      else internalAdj (φ := φ) m₂ x₂ y₂ x₁ y₁))

end Construction

end Erdos573Clean

/-! ### Upstream module `Erdos573/CycleFree.lean` -/

namespace Erdos573Clean

open _root_.SimpleGraph

section CycleFree

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod 659) K]
variable {φ : K →ₗ[ZMod 659] ZMod 659}

omit [Fintype K] [DecidableEq K] in
private lemma algebraMap_ne_zero_of_mem_MSet {m : ZMod 659} (hm : m ∈ MSet) :
    (algebraMap (ZMod 659) K m) ≠ 0 := by
  have hm0 : m ≠ 0 := ne_zero_of_mem_MSet hm
  intro h0
  apply hm0
  exact (RingHom.injective (algebraMap (ZMod 659) K)) (h0.trans (map_zero _).symm)

omit [DecidableEq K] in
private lemma pieceX_same_idx_of_eq {m₁ m₂ : ZMod 659} (hm₁ : m₁ ∈ MSet) (hm₂ : m₂ ∈ MSet)
    {b₁ b₂ : Bool} {x : K}
    (hx₁ : x ∈ pieceXSet K φ m₁ b₁) (hx₂ : x ∈ pieceXSet K φ m₂ b₂) :
    m₁ = m₂ ∧ b₁ = b₂ := by
  simp only [pieceXSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
  by_contra hne
  have hne' : (m₁, b₁) ≠ (m₂, b₂) := fun h => hne (Prod.ext_iff.mp h)
  exact Finset.disjoint_left.mp (pieceLabels_disjoint m₁ hm₁ m₂ hm₂ b₁ b₂ hne') hx₁ hx₂

omit [DecidableEq K] in
private lemma phi_inv_mem_FSet_of_SSet {m : ZMod 659} (hm : m ∈ MSet) {x : K}
    (hx : x ∈ pieceXSet K φ m true) : φ (m⁻¹ • x) ∈ FSet := by
  simp only [pieceXSet, Finset.mem_filter, Finset.mem_univ, true_and, pieceLabels,
    ↓reduceIte, Finset.mem_image] at hx
  rcases hx with ⟨s, hs, hφ⟩
  rw [map_smul, smul_eq_mul, ← hφ, ← mul_assoc, inv_mul_cancel₀ (ne_zero_of_mem_MSet hm), one_mul]
  exact mem_FSet_of_mem_SSet hs

omit [DecidableEq K] in
private lemma phi_neg_inv_mem_FSet_of_TSet {m : ZMod 659} (hm : m ∈ MSet) {z : K}
    (hz : z ∈ pieceXSet K φ m false) : φ (-(m⁻¹ • z)) ∈ FSet := by
  simp only [pieceXSet, Finset.mem_filter, Finset.mem_univ, true_and, pieceLabels,
    Bool.false_eq_true, ↓reduceIte, Finset.mem_image] at hz
  rcases hz with ⟨t, ht, hφ⟩
  rw [map_neg, map_smul, smul_eq_mul, ← hφ, ← mul_assoc,
    inv_mul_cancel₀ (ne_zero_of_mem_MSet hm), one_mul]
  exact neg_mem_FSet_of_mem_TSet ht

private lemma no_C3_root (a : RootV K φ) (b c : PieceV K φ)
    (hab : (affineGraph K φ).Adj (Sum.inl a) (Sum.inr b))
    (hbc : (affineGraph K φ).Adj (Sum.inr b) (Sum.inr c))
    (hca : (affineGraph K φ).Adj (Sum.inr c) (Sum.inl a)) : False := by
  rcases a with ⟨⟨u, hu⟩, v⟩
  rcases b with ⟨⟨⟨⟨m₁, hm₁⟩, b₁⟩, ⟨x, hx⟩⟩, y⟩
  rcases c with ⟨⟨⟨⟨m₂, hm₂⟩, b₂⟩, ⟨z, hz⟩⟩, w⟩
  change v - y = u * x⁻¹ at hab
  change v - w = u * z⁻¹ at hca
  rcases hbc with ⟨rfl, hb, hadj⟩
  have hu0 : u ≠ 0 := rootU_ne_zero hu
  have hx0 : x ≠ 0 := pieceX_ne_zero hm₁ hx
  have hz0 : z ≠ 0 := pieceX_ne_zero hm₁ hz
  have hm0 : (algebraMap (ZMod 659) K m₁) ≠ 0 := algebraMap_ne_zero_of_mem_MSet hm₁
  cases b₁ <;> cases b₂ <;> simp only [ne_eq, not_true_eq_false, Bool.false_eq_true] at hb
  · -- b₁ = false, b₂ = true
    dsimp only [Bool.false_eq_true, ↓reduceIte, internalAdj] at hadj
    rcases hadj with ⟨hyw, hF⟩
    have hxz : z ≠ x := by
      intro heq
      subst heq
      have := (pieceX_same_idx_of_eq hm₁ hm₁ hz hx).2
      contradiction
    have h1 : w - y = (algebraMap (ZMod 659) K m₁) * z⁻¹ * x⁻¹ := by
      rw [hyw, Algebra.smul_def]
      ring
    have h2 : w - y = u * (x⁻¹ - z⁻¹) := by
      calc w - y = (v - y) - (v - w) := by ring
        _ = u * x⁻¹ - u * z⁻¹ := by rw [hab, hca]
        _ = u * (x⁻¹ - z⁻¹) := by ring
    have h3 : u * (z - x) = algebraMap (ZMod 659) K m₁ := by
      have hmul := congrArg (· * (z * x)) (h2.symm.trans h1)
      have hl : u * (x⁻¹ - z⁻¹) * (z * x) = u * (z - x) := by
        field_simp [hx0, hz0]
      have hr : (algebraMap (ZMod 659) K m₁) * z⁻¹ * x⁻¹ * (z * x) =
          algebraMap (ZMod 659) K m₁ := by
        field_simp [hx0, hz0]
      rw [hl, hr] at hmul
      exact hmul
    have hzx0 : z - x ≠ 0 := sub_ne_zero.mpr hxz
    have huinv : u⁻¹ = m₁⁻¹ • (z - x) := by
      rw [Algebra.smul_def, map_inv₀]
      have : u * ((algebraMap (ZMod 659) K m₁)⁻¹ * (z - x)) = 1 := by
        calc u * ((algebraMap (ZMod 659) K m₁)⁻¹ * (z - x))
            = (algebraMap (ZMod 659) K m₁)⁻¹ * (u * (z - x)) := by ring
          _ = (algebraMap (ZMod 659) K m₁)⁻¹ * (algebraMap (ZMod 659) K m₁) := by rw [h3]
          _ = 1 := inv_mul_cancel₀ hm0
      exact inv_eq_of_mul_eq_one_right this
    have hnot := rootU_inv_not_mem hu
    rw [huinv, smul_sub, map_sub] at hnot
    exact hnot hF
  · -- b₁ = true, b₂ = false
    dsimp only [↓reduceIte, internalAdj] at hadj
    rcases hadj with ⟨hyw, hF⟩
    have hxz : x ≠ z := by
      intro heq
      subst heq
      have := (pieceX_same_idx_of_eq hm₁ hm₁ hx hz).2
      contradiction
    have h1 : y - w = (algebraMap (ZMod 659) K m₁) * x⁻¹ * z⁻¹ := by
      rw [hyw, Algebra.smul_def]
      ring
    have h2 : y - w = u * (z⁻¹ - x⁻¹) := by
      calc y - w = (v - w) - (v - y) := by ring
        _ = u * z⁻¹ - u * x⁻¹ := by rw [hca, hab]
        _ = u * (z⁻¹ - x⁻¹) := by ring
    have h3 : u * (x - z) = algebraMap (ZMod 659) K m₁ := by
      have hmul := congrArg (· * (x * z)) (h2.symm.trans h1)
      have hl : u * (z⁻¹ - x⁻¹) * (x * z) = u * (x - z) := by
        field_simp [hx0, hz0]
      have hr : (algebraMap (ZMod 659) K m₁) * x⁻¹ * z⁻¹ * (x * z) =
          algebraMap (ZMod 659) K m₁ := by
        field_simp [hx0, hz0]
      rw [hl, hr] at hmul
      exact hmul
    have huinv : u⁻¹ = m₁⁻¹ • (x - z) := by
      rw [Algebra.smul_def, map_inv₀]
      have : u * ((algebraMap (ZMod 659) K m₁)⁻¹ * (x - z)) = 1 := by
        calc u * ((algebraMap (ZMod 659) K m₁)⁻¹ * (x - z))
            = (algebraMap (ZMod 659) K m₁)⁻¹ * (u * (x - z)) := by ring
          _ = (algebraMap (ZMod 659) K m₁)⁻¹ * (algebraMap (ZMod 659) K m₁) := by rw [h3]
          _ = 1 := inv_mul_cancel₀ hm0
      exact inv_eq_of_mul_eq_one_right this
    have hnot := rootU_inv_not_mem hu
    rw [huinv, smul_sub, map_sub] at hnot
    exact hnot hF

private lemma no_C3 (v₀ v₁ v₂ : Vertex K φ)
    (h01 : (affineGraph K φ).Adj v₀ v₁)
    (h12 : (affineGraph K φ).Adj v₁ v₂)
    (h20 : (affineGraph K φ).Adj v₂ v₀) : False := by
  rcases v₀ with a₀ | p₀ <;> rcases v₁ with a₁ | p₁ <;> rcases v₂ with a₂ | p₂
  · exact h01
  · exact h01
  · exact h20
  · exact no_C3_root a₀ p₁ p₂ h01 h12 h20
  · exact h12
  · exact no_C3_root a₁ p₂ p₀ h12 h20 h01
  · exact no_C3_root a₂ p₀ p₁ h20 h01 h12
  · rcases p₀ with ⟨⟨⟨⟨m₀, _⟩, b₀⟩, _⟩, _⟩
    rcases p₁ with ⟨⟨⟨⟨m₁, _⟩, b₁⟩, _⟩, _⟩
    rcases p₂ with ⟨⟨⟨⟨m₂, _⟩, b₂⟩, _⟩, _⟩
    have hb01 : b₀ ≠ b₁ := h01.2.1
    have hb12 : b₁ ≠ b₂ := h12.2.1
    have hb20 : b₂ ≠ b₀ := h20.2.1
    cases b₀ <;> cases b₁ <;> cases b₂ <;> simp at hb01 hb12 hb20

theorem affineGraph_free_C3 : (cycleGraph 3).Free (affineGraph K φ) := by
  intro ⟨f⟩
  have h01 : (affineGraph K φ).Adj (f 0) (f 1) := f.toHom.map_adj (by decide)
  have h12 : (affineGraph K φ).Adj (f 1) (f 2) := f.toHom.map_adj (by decide)
  have h20 : (affineGraph K φ).Adj (f 2) (f 0) := f.toHom.map_adj (by decide)
  exact no_C3 (f 0) (f 1) (f 2) h01 h12 h20

private lemma two_roots_no_C4 (a₁ a₂ : RootV K φ) (p₁ p₂ : PieceV K φ)
    (ha : a₁ ≠ a₂) (hp : p₁ ≠ p₂)
    (h1 : (affineGraph K φ).Adj (Sum.inl a₁) (Sum.inr p₁))
    (h2 : (affineGraph K φ).Adj (Sum.inr p₁) (Sum.inl a₂))
    (h3 : (affineGraph K φ).Adj (Sum.inl a₂) (Sum.inr p₂))
    (h4 : (affineGraph K φ).Adj (Sum.inr p₂) (Sum.inl a₁)) : False := by
  rcases a₁ with ⟨⟨u₁, hu₁⟩, v₁⟩
  rcases a₂ with ⟨⟨u₂, hu₂⟩, v₂⟩
  rcases p₁ with ⟨⟨⟨⟨m₁, hm₁⟩, b₁⟩, ⟨x₁, hx₁⟩⟩, y₁⟩
  rcases p₂ with ⟨⟨⟨⟨m₂, hm₂⟩, b₂⟩, ⟨x₂, hx₂⟩⟩, y₂⟩
  change v₁ - y₁ = u₁ * x₁⁻¹ at h1
  change v₂ - y₁ = u₂ * x₁⁻¹ at h2
  change v₂ - y₂ = u₂ * x₂⁻¹ at h3
  change v₁ - y₂ = u₁ * x₂⁻¹ at h4
  have hx12 : x₁ ≠ x₂ := by
    intro heq
    subst heq
    obtain ⟨rfl, rfl⟩ := pieceX_same_idx_of_eq hm₁ hm₂ hx₁ hx₂
    have hy : y₁ = y₂ := by
      have : v₁ - y₁ = v₁ - y₂ := by rw [h1, h4]
      exact sub_right_inj.mp this
    subst hy
    exact hp rfl
  have hmul : (u₁ - u₂) * (x₁⁻¹ - x₂⁻¹) = 0 := by
    have e1 : v₁ - v₂ = (u₁ - u₂) * x₁⁻¹ := by
      calc v₁ - v₂ = (v₁ - y₁) - (v₂ - y₁) := by ring
        _ = u₁ * x₁⁻¹ - u₂ * x₁⁻¹ := by rw [h1, h2]
        _ = (u₁ - u₂) * x₁⁻¹ := by ring
    have e2 : v₁ - v₂ = (u₁ - u₂) * x₂⁻¹ := by
      calc v₁ - v₂ = (v₁ - y₂) - (v₂ - y₂) := by ring
        _ = u₁ * x₂⁻¹ - u₂ * x₂⁻¹ := by rw [h4, h3]
        _ = (u₁ - u₂) * x₂⁻¹ := by ring
    calc (u₁ - u₂) * (x₁⁻¹ - x₂⁻¹) = (u₁ - u₂) * x₁⁻¹ - (u₁ - u₂) * x₂⁻¹ := by ring
      _ = (v₁ - v₂) - (v₁ - v₂) := by rw [← e1, ← e2]
      _ = 0 := sub_self _
  rcases mul_eq_zero.mp hmul with hu | hxinv
  · have hu_eq : u₁ = u₂ := sub_eq_zero.mp hu
    subst hu_eq
    have hv_eq : v₁ = v₂ := by
      have : v₁ - v₂ = (u₁ - u₁) * x₁⁻¹ := by
        calc v₁ - v₂ = (v₁ - y₁) - (v₂ - y₁) := by ring
          _ = u₁ * x₁⁻¹ - u₁ * x₁⁻¹ := by rw [h1, h2]
          _ = (u₁ - u₁) * x₁⁻¹ := by ring
      rw [sub_self, zero_mul] at this
      exact sub_eq_zero.mp this
    subst hv_eq
    exact ha rfl
  · exact hx12 (inv_injective (sub_eq_zero.mp hxinv))

private lemma four_pieces_no_C4 (p₀ p₁ p₂ p₃ : PieceV K φ)
    (h02 : p₀ ≠ p₂) (h13 : p₁ ≠ p₃)
    (h01 : (affineGraph K φ).Adj (Sum.inr p₀) (Sum.inr p₁))
    (h12 : (affineGraph K φ).Adj (Sum.inr p₁) (Sum.inr p₂))
    (h23 : (affineGraph K φ).Adj (Sum.inr p₂) (Sum.inr p₃))
    (h30 : (affineGraph K φ).Adj (Sum.inr p₃) (Sum.inr p₀)) : False := by
  rcases p₀ with ⟨⟨⟨⟨m₀, hm₀⟩, b₀⟩, ⟨x₀, hx₀⟩⟩, y₀⟩
  rcases p₁ with ⟨⟨⟨⟨m₁, hm₁⟩, b₁⟩, ⟨x₁, hx₁⟩⟩, y₁⟩
  rcases p₂ with ⟨⟨⟨⟨m₂, hm₂⟩, b₂⟩, ⟨x₂, hx₂⟩⟩, y₂⟩
  rcases p₃ with ⟨⟨⟨⟨m₃, hm₃⟩, b₃⟩, ⟨x₃, hx₃⟩⟩, y₃⟩
  rcases h01 with ⟨rfl, hb01, hadj01⟩
  rcases h12 with ⟨rfl, hb12, hadj12⟩
  rcases h23 with ⟨rfl, hb23, hadj23⟩
  rcases h30 with ⟨hmem_eq, hb30, hadj30⟩
  have hm0_ne : (algebraMap (ZMod 659) K m₀) ≠ 0 := algebraMap_ne_zero_of_mem_MSet hm₀
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;>
    simp only [ne_eq, not_true_eq_false, Bool.false_eq_true] at hb01 hb12 hb23 hb30
  · -- b₀ = false, b₁ = true, b₂ = false, b₃ = true
    dsimp only [Bool.false_eq_true, ↓reduceIte, internalAdj] at hadj01 hadj12 hadj23 hadj30
    have e01 : y₁ - y₀ = (algebraMap (ZMod 659) K m₀) * x₁⁻¹ * x₀⁻¹ := by
      rw [hadj01.1, Algebra.smul_def]; ring
    have e12 : y₁ - y₂ = (algebraMap (ZMod 659) K m₀) * x₁⁻¹ * x₂⁻¹ := by
      rw [hadj12.1, Algebra.smul_def]; ring
    have e23 : y₃ - y₂ = (algebraMap (ZMod 659) K m₀) * x₃⁻¹ * x₂⁻¹ := by
      rw [hadj23.1, Algebra.smul_def]; ring
    have e30 : y₃ - y₀ = (algebraMap (ZMod 659) K m₀) * x₃⁻¹ * x₀⁻¹ := by
      rw [hadj30.1, Algebra.smul_def]; ring
    have hprod : (algebraMap (ZMod 659) K m₀) * (x₁⁻¹ - x₃⁻¹) * (x₀⁻¹ - x₂⁻¹) = 0 := by
      have d1 : y₀ - y₂ = (algebraMap (ZMod 659) K m₀) * x₁⁻¹ * (x₂⁻¹ - x₀⁻¹) := by
        calc y₀ - y₂ = (y₁ - y₂) - (y₁ - y₀) := by ring
          _ = _ := by rw [e12, e01]; ring
      have d2 : y₀ - y₂ = (algebraMap (ZMod 659) K m₀) * x₃⁻¹ * (x₂⁻¹ - x₀⁻¹) := by
        calc y₀ - y₂ = (y₃ - y₂) - (y₃ - y₀) := by ring
          _ = _ := by rw [e23, e30]; ring
      calc (algebraMap (ZMod 659) K m₀) * (x₁⁻¹ - x₃⁻¹) * (x₀⁻¹ - x₂⁻¹)
          = -((algebraMap (ZMod 659) K m₀) * x₁⁻¹ * (x₂⁻¹ - x₀⁻¹) -
              (algebraMap (ZMod 659) K m₀) * x₃⁻¹ * (x₂⁻¹ - x₀⁻¹)) := by ring
        _ = -((y₀ - y₂) - (y₀ - y₂)) := by rw [← d1, ← d2]
        _ = 0 := by ring
    rcases mul_eq_zero.mp hprod with h1 | h2
    · rcases mul_eq_zero.mp h1 with hm | hx13
      · exact hm0_ne hm
      · have heq : x₁ = x₃ := inv_injective (sub_eq_zero.mp hx13)
        subst heq
        have hy : y₁ = y₃ := by
          have : y₁ - y₀ = y₃ - y₀ := by rw [e01, e30]
          exact sub_left_inj.mp this
        subst hy
        exact h13 rfl
    · have heq : x₀ = x₂ := inv_injective (sub_eq_zero.mp h2)
      subst heq
      have hy : y₀ = y₂ := by
        have : y₁ - y₀ = y₁ - y₂ := by rw [e01, e12]
        exact sub_right_inj.mp this
      subst hy
      exact h02 rfl
  · -- b₀ = true, b₁ = false, b₂ = true, b₃ = false
    dsimp only [Bool.false_eq_true, ↓reduceIte, internalAdj] at hadj01 hadj12 hadj23 hadj30
    have e01 : y₀ - y₁ = (algebraMap (ZMod 659) K m₀) * x₀⁻¹ * x₁⁻¹ := by
      rw [hadj01.1, Algebra.smul_def]; ring
    have e12 : y₂ - y₁ = (algebraMap (ZMod 659) K m₀) * x₂⁻¹ * x₁⁻¹ := by
      rw [hadj12.1, Algebra.smul_def]; ring
    have e23 : y₂ - y₃ = (algebraMap (ZMod 659) K m₀) * x₂⁻¹ * x₃⁻¹ := by
      rw [hadj23.1, Algebra.smul_def]; ring
    have e30 : y₀ - y₃ = (algebraMap (ZMod 659) K m₀) * x₀⁻¹ * x₃⁻¹ := by
      rw [hadj30.1, Algebra.smul_def]; ring
    have hprod : (algebraMap (ZMod 659) K m₀) * (x₀⁻¹ - x₂⁻¹) * (x₁⁻¹ - x₃⁻¹) = 0 := by
      have d1 : y₀ - y₂ = (algebraMap (ZMod 659) K m₀) * x₁⁻¹ * (x₀⁻¹ - x₂⁻¹) := by
        calc y₀ - y₂ = (y₀ - y₁) - (y₂ - y₁) := by ring
          _ = _ := by rw [e01, e12]; ring
      have d2 : y₀ - y₂ = (algebraMap (ZMod 659) K m₀) * x₃⁻¹ * (x₀⁻¹ - x₂⁻¹) := by
        calc y₀ - y₂ = (y₀ - y₃) - (y₂ - y₃) := by ring
          _ = _ := by rw [e30, e23]; ring
      calc (algebraMap (ZMod 659) K m₀) * (x₀⁻¹ - x₂⁻¹) * (x₁⁻¹ - x₃⁻¹)
          = (algebraMap (ZMod 659) K m₀) * x₁⁻¹ * (x₀⁻¹ - x₂⁻¹) -
            (algebraMap (ZMod 659) K m₀) * x₃⁻¹ * (x₀⁻¹ - x₂⁻¹) := by ring
        _ = (y₀ - y₂) - (y₀ - y₂) := by rw [← d1, ← d2]
        _ = 0 := sub_self _
    rcases mul_eq_zero.mp hprod with h1 | h2
    · rcases mul_eq_zero.mp h1 with hm | hx02
      · exact hm0_ne hm
      · have heq : x₀ = x₂ := inv_injective (sub_eq_zero.mp hx02)
        subst heq
        have hy : y₀ = y₂ := by
          have : y₀ - y₁ = y₂ - y₁ := by rw [e01, e12]
          exact sub_left_inj.mp this
        subst hy
        exact h02 rfl
    · have heq : x₁ = x₃ := inv_injective (sub_eq_zero.mp h2)
      subst heq
      have hy : y₁ = y₃ := by
        have : y₀ - y₁ = y₀ - y₃ := by rw [e01, e30]
        exact sub_right_inj.mp this
      subst hy
      exact h13 rfl

private lemma one_root_no_C4 (a : RootV K φ) (p₁ p₂ p₃ : PieceV K φ)
    (hp : p₁ ≠ p₃)
    (h1 : (affineGraph K φ).Adj (Sum.inl a) (Sum.inr p₁))
    (h2 : (affineGraph K φ).Adj (Sum.inr p₁) (Sum.inr p₂))
    (h3 : (affineGraph K φ).Adj (Sum.inr p₂) (Sum.inr p₃))
    (h4 : (affineGraph K φ).Adj (Sum.inr p₃) (Sum.inl a)) : False := by
  rcases a with ⟨⟨u, hu⟩, v⟩
  rcases p₁ with ⟨⟨⟨⟨m₁, hm₁⟩, b₁⟩, ⟨x₁, hx₁⟩⟩, y₁⟩
  rcases p₂ with ⟨⟨⟨⟨m₂, hm₂⟩, b₂⟩, ⟨x₂, hx₂⟩⟩, y₂⟩
  rcases p₃ with ⟨⟨⟨⟨m₃, hm₃⟩, b₃⟩, ⟨x₃, hx₃⟩⟩, y₃⟩
  change v - y₁ = u * x₁⁻¹ at h1
  change v - y₃ = u * x₃⁻¹ at h4
  rcases h2 with ⟨rfl, hb12, hadj12⟩
  rcases h3 with ⟨rfl, hb23, hadj23⟩
  have hu0 : u ≠ 0 := rootU_ne_zero hu
  have hm0 : (algebraMap (ZMod 659) K m₁) ≠ 0 := algebraMap_ne_zero_of_mem_MSet hm₁
  have hx13 : x₁ ≠ x₃ := by
    intro heq
    subst heq
    have hb13 : b₁ = b₃ := by
      cases b₁ <;> cases b₂ <;> cases b₃ <;> simp at hb12 hb23 <;> rfl
    subst hb13
    have hy : y₁ = y₃ := by
      have : v - y₁ = v - y₃ := by rw [h1, h4]
      exact sub_right_inj.mp this
    subst hy
    exact hp rfl
  cases b₁ <;> cases b₂ <;> cases b₃ <;>
    simp only [ne_eq, not_true_eq_false, Bool.false_eq_true] at hb12 hb23
  · -- b₁ = false, b₂ = true, b₃ = false
    dsimp only [Bool.false_eq_true, ↓reduceIte, internalAdj] at hadj12 hadj23
    have e1 : v - y₂ = (u - algebraMap (ZMod 659) K m₁ * x₂⁻¹) * x₁⁻¹ := by
      calc v - y₂ = (v - y₁) + (y₁ - y₂) := by ring
        _ = u * x₁⁻¹ - (y₂ - y₁) := by rw [h1]; ring
        _ = u * x₁⁻¹ - (algebraMap (ZMod 659) K m₁ * x₂⁻¹ * x₁⁻¹) := by
            rw [hadj12.1, Algebra.smul_def]; ring
        _ = _ := by ring
    have e3 : v - y₂ = (u - algebraMap (ZMod 659) K m₁ * x₂⁻¹) * x₃⁻¹ := by
      calc v - y₂ = (v - y₃) + (y₃ - y₂) := by ring
        _ = u * x₃⁻¹ - (y₂ - y₃) := by rw [h4]; ring
        _ = u * x₃⁻¹ - (algebraMap (ZMod 659) K m₁ * x₂⁻¹ * x₃⁻¹) := by
            rw [hadj23.1, Algebra.smul_def]; ring
        _ = _ := by ring
    have hmul : (u - algebraMap (ZMod 659) K m₁ * x₂⁻¹) * (x₁⁻¹ - x₃⁻¹) = 0 := by
      calc (u - algebraMap (ZMod 659) K m₁ * x₂⁻¹) * (x₁⁻¹ - x₃⁻¹)
          = (u - algebraMap (ZMod 659) K m₁ * x₂⁻¹) * x₁⁻¹ -
            (u - algebraMap (ZMod 659) K m₁ * x₂⁻¹) * x₃⁻¹ := by ring
        _ = (v - y₂) - (v - y₂) := by rw [← e1, ← e3]
        _ = 0 := sub_self _
    rcases mul_eq_zero.mp hmul with hcoeff | hxdiff
    · have hu_eq : u = algebraMap (ZMod 659) K m₁ * x₂⁻¹ := sub_eq_zero.mp hcoeff
      have hx20 : x₂ ≠ 0 := pieceX_ne_zero hm₁ hx₂
      have huinv : u⁻¹ = m₁⁻¹ • x₂ := by
        rw [Algebra.smul_def, map_inv₀]
        refine inv_eq_of_mul_eq_one_right ?_
        rw [hu_eq]
        field_simp [hm0, hx20]
      have hnot := rootU_inv_not_mem hu
      rw [huinv] at hnot
      exact hnot (phi_inv_mem_FSet_of_SSet hm₁ hx₂)
    · exact hx13 (inv_injective (sub_eq_zero.mp hxdiff))
  · -- b₁ = true, b₂ = false, b₃ = true
    dsimp only [↓reduceIte, internalAdj] at hadj12 hadj23
    have e1 : v - y₂ = (u + algebraMap (ZMod 659) K m₁ * x₂⁻¹) * x₁⁻¹ := by
      calc v - y₂ = (v - y₁) + (y₁ - y₂) := by ring
        _ = u * x₁⁻¹ + algebraMap (ZMod 659) K m₁ * x₁⁻¹ * x₂⁻¹ := by
            rw [h1, hadj12.1, Algebra.smul_def]; ring
        _ = _ := by ring
    have e3 : v - y₂ = (u + algebraMap (ZMod 659) K m₁ * x₂⁻¹) * x₃⁻¹ := by
      calc v - y₂ = (v - y₃) + (y₃ - y₂) := by ring
        _ = u * x₃⁻¹ + algebraMap (ZMod 659) K m₁ * x₃⁻¹ * x₂⁻¹ := by
            rw [h4, hadj23.1, Algebra.smul_def]; ring
        _ = _ := by ring
    have hmul : (u + algebraMap (ZMod 659) K m₁ * x₂⁻¹) * (x₁⁻¹ - x₃⁻¹) = 0 := by
      calc (u + algebraMap (ZMod 659) K m₁ * x₂⁻¹) * (x₁⁻¹ - x₃⁻¹)
          = (u + algebraMap (ZMod 659) K m₁ * x₂⁻¹) * x₁⁻¹ -
            (u + algebraMap (ZMod 659) K m₁ * x₂⁻¹) * x₃⁻¹ := by ring
        _ = (v - y₂) - (v - y₂) := by rw [← e1, ← e3]
        _ = 0 := sub_self _
    rcases mul_eq_zero.mp hmul with hcoeff | hxdiff
    · have hu_eq : u = -(algebraMap (ZMod 659) K m₁ * x₂⁻¹) := eq_neg_of_add_eq_zero_left hcoeff
      have hx20 : x₂ ≠ 0 := pieceX_ne_zero hm₁ hx₂
      have huinv : u⁻¹ = -(m₁⁻¹ • x₂) := by
        rw [Algebra.smul_def, map_inv₀]
        refine inv_eq_of_mul_eq_one_right ?_
        rw [hu_eq]
        field_simp [hm0, hx20]
      have hnot := rootU_inv_not_mem hu
      rw [huinv] at hnot
      exact hnot (phi_neg_inv_mem_FSet_of_TSet hm₁ hx₂)
    · exact hx13 (inv_injective (sub_eq_zero.mp hxdiff))

private lemma no_C4 (v₀ v₁ v₂ v₃ : Vertex K φ)
    (h02 : v₀ ≠ v₂) (h13 : v₁ ≠ v₃)
    (h01 : (affineGraph K φ).Adj v₀ v₁)
    (h12 : (affineGraph K φ).Adj v₁ v₂)
    (h23 : (affineGraph K φ).Adj v₂ v₃)
    (h30 : (affineGraph K φ).Adj v₃ v₀) : False := by
  rcases v₀ with a₀ | p₀ <;> rcases v₁ with a₁ | p₁ <;>
  rcases v₂ with a₂ | p₂ <;> rcases v₃ with a₃ | p₃
  · exact h01
  · exact h01
  · exact h01
  · exact h01
  · exact h30
  · exact two_roots_no_C4 a₀ a₂ p₁ p₃ (by simpa using h02) (by simpa using h13) h01 h12 h23 h30
  · exact h30
  · exact one_root_no_C4 a₀ p₁ p₂ p₃ (by simpa using h13) h01 h12 h23 h30
  · exact h12
  · exact h12
  · exact two_roots_no_C4 a₁ a₃ p₂ p₀ (by simpa using h13) (by simpa using h02.symm) h12 h23 h30 h01
  · exact one_root_no_C4 a₁ p₂ p₃ p₀ (by simpa using h02.symm) h12 h23 h30 h01
  · exact h23
  · exact one_root_no_C4 a₂ p₃ p₀ p₁ (by simpa using h13.symm) h23 h30 h01 h12
  · exact one_root_no_C4 a₃ p₀ p₁ p₂ (by simpa using h02) h30 h01 h12 h23
  · exact four_pieces_no_C4 p₀ p₁ p₂ p₃ (by simpa using h02) (by simpa using h13) h01 h12 h23 h30

theorem affineGraph_free_C4 : (cycleGraph 4).Free (affineGraph K φ) := by
  intro ⟨f⟩
  have h01 : (affineGraph K φ).Adj (f 0) (f 1) := f.toHom.map_adj (by decide)
  have h12 : (affineGraph K φ).Adj (f 1) (f 2) := f.toHom.map_adj (by decide)
  have h23 : (affineGraph K φ).Adj (f 2) (f 3) := f.toHom.map_adj (by decide)
  have h30 : (affineGraph K φ).Adj (f 3) (f 0) := f.toHom.map_adj (by decide)
  have h02 : f 0 ≠ f 2 := f.injective.ne (by decide)
  have h13 : f 1 ≠ f 3 := f.injective.ne (by decide)
  exact no_C4 (f 0) (f 1) (f 2) (f 3) h02 h13 h01 h12 h23 h30

end CycleFree

end Erdos573Clean

/-! ### Upstream module `Erdos573/Counting.lean` -/

namespace Erdos573Clean

section Counting

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod 659) K]
variable {φ : K →ₗ[ZMod 659] ZMod 659}

/-- The fiber of `φ` at `c : ZMod 659`. -/
def fiber (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod 659) K]
    (φ : K →ₗ[ZMod 659] ZMod 659) (c : ZMod 659) : Finset K :=
  Finset.univ.filter fun x => φ x = c

lemma fiber_card_eq (hφ : Function.Surjective φ) (c : ZMod 659) :
    (fiber K φ c).card = (fiber K φ 0).card := by
  rcases hφ c with ⟨x₀, rfl⟩
  refine Finset.card_bij (fun x _ => x - x₀) ?_ ?_ ?_
  · intro x hx
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [map_sub, hx]
    exact sub_self _
  · intro x₁ _ x₂ _ h
    exact sub_left_inj.mp h
  · intro y hy
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    refine ⟨y + x₀, ?_, add_sub_cancel_right y x₀⟩
    rw [map_add, hy, zero_add]

lemma card_eq_659_mul_fiber (hφ : Function.Surjective φ) :
    Fintype.card K = 659 * (fiber K φ 0).card := by
  have hpart : (Finset.univ : Finset K) = Finset.biUnion Finset.univ (fiber K φ) := by
    ext x
    simp [fiber]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (ZMod 659)) (fiber K φ) := by
    intro c₁ _ c₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    exact hne (hx₁.symm.trans hx₂)
  calc Fintype.card K
      = (Finset.univ : Finset K).card := rfl
    _ = (Finset.biUnion Finset.univ (fiber K φ)).card := by rw [hpart]
    _ = ∑ c : ZMod 659, (fiber K φ c).card := Finset.card_biUnion hdisj
    _ = ∑ _c : ZMod 659, (fiber K φ 0).card := Finset.sum_congr rfl (fun c _ => fiber_card_eq hφ c)
    _ = 659 * (fiber K φ 0).card := by simp [ZMod.card]

lemma card_filter_mem_finset (hφ : Function.Surjective φ) (S : Finset (ZMod 659)) :
    (Finset.univ.filter fun x : K => φ x ∈ S).card = S.card * (fiber K φ 0).card := by
  have hpart : (Finset.univ.filter fun x : K => φ x ∈ S) = S.biUnion (fiber K φ) := by
    ext x
    simp [fiber]
  have hdisj : Set.PairwiseDisjoint (S : Set (ZMod 659)) (fiber K φ) := by
    intro c₁ _ c₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    exact hne (hx₁.symm.trans hx₂)
  rw [hpart, Finset.card_biUnion hdisj]
  calc ∑ c ∈ S, (fiber K φ c).card
      = ∑ _c ∈ S, (fiber K φ 0).card := Finset.sum_congr rfl (fun c _ => fiber_card_eq hφ c)
    _ = S.card * (fiber K φ 0).card := by simp

lemma USet_card (hφ : Function.Surjective φ) :
    (USet K φ).card = 649 * (fiber K φ 0).card - 1 := by
  set r := (fiber K φ 0).card
  have hq : Fintype.card K = 659 * r := card_eq_659_mul_fiber hφ
  have hbij : (USet K φ).card =
      (Finset.univ.filter fun u : K => u ≠ 0 ∧ φ u ∉ FSet).card := by
    refine Finset.card_bij (fun u _ => u⁻¹) ?_ ?_ ?_
    · intro u hu
      simp only [USet, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact ⟨inv_ne_zero hu.1, hu.2⟩
    · intro u₁ _ u₂ _ h
      exact inv_injective h
    · intro u hu
      simp only [USet, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact ⟨u⁻¹, ⟨inv_ne_zero hu.1, by simpa using hu.2⟩, inv_inv u⟩
  rw [hbij]
  have hsplit : (Finset.univ.filter fun u : K => u ≠ 0) =
      (Finset.univ.filter fun u : K => u ≠ 0 ∧ φ u ∉ FSet) ∪
      (Finset.univ.filter fun u : K => φ u ∈ FSet) := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hu
      by_cases hF : φ u ∈ FSet
      · exact Or.inr hF
      · exact Or.inl ⟨hu, hF⟩
    · rintro (⟨hu, _⟩ | hF)
      · exact hu
      · intro h0
        rw [h0, map_zero] at hF
        exact zero_not_mem_FSet hF
  have hdisj : Disjoint (Finset.univ.filter fun u : K => u ≠ 0 ∧ φ u ∉ FSet)
      (Finset.univ.filter fun u : K => φ u ∈ FSet) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h1.2 h2
  have htot : (Finset.univ.filter fun u : K => u ≠ 0).card = Fintype.card K - 1 := by
    have h0 : (Finset.univ : Finset K) = insert 0 (Finset.univ.filter fun u : K => u ≠ 0) := by
      ext u
      simp [em]
    have hnot : (0 : K) ∉ Finset.univ.filter (fun u : K => u ≠ 0) := by simp
    have hc := congrArg Finset.card h0
    rw [Finset.card_insert_of_notMem hnot, Finset.card_univ] at hc
    omega
  have hFcard : (Finset.univ.filter fun u : K => φ u ∈ FSet).card = 10 * r := by
    rw [card_filter_mem_finset hφ FSet, FSet_card]
  have hsum := congrArg Finset.card hsplit
  rw [Finset.card_union_of_disjoint hdisj, htot, hFcard, hq] at hsum
  omega

lemma pieceXSet_card (hφ : Function.Surjective φ) {m : ZMod 659} (hm : m ∈ MSet) (b : Bool) :
    (pieceXSet K φ m b).card = 7 * (fiber K φ 0).card := by
  rw [pieceXSet, card_filter_mem_finset hφ (pieceLabels m b), pieceLabels_card hm b]

lemma vertex_card (hφ : Function.Surjective φ) :
    Fintype.card (Vertex K φ) = (1307 * (fiber K φ 0).card - 1) * Fintype.card K := by
  set r := (fiber K φ 0).card
  have hr_pos : 1 ≤ r := by
    have hpos : 0 < Fintype.card K := Fintype.card_pos
    have hq := card_eq_659_mul_fiber hφ
    omega
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe,
    USet_card hφ, Fintype.card_sigma]
  have hpiece : (∑ idx : PieceIdx, Fintype.card (pieceXSet K φ idx.1.1 idx.2)) = 658 * r := by
    have h1 : ∀ idx : PieceIdx, Fintype.card (pieceXSet K φ idx.1.1 idx.2) = 7 * r := by
      intro ⟨⟨m, hm⟩, b⟩
      rw [Fintype.card_coe, pieceXSet_card hφ hm b]
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_coe, MSet_card,
      Fintype.card_bool, smul_eq_mul]
    ring
  rw [hpiece]
  have h1 : 649 * r - 1 + 658 * r = 1307 * r - 1 := by omega
  rw [← add_mul, h1]

/-- Root-to-piece edges as an explicit type. -/
private abbrev RootEdgeIdx (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 659) K] (φ : K →ₗ[ZMod 659] ZMod 659) :=
  RootV K φ × (Σ idx : PieceIdx, pieceXSet K φ idx.1.1 idx.2)

/-- Internal piece-to-piece edges as an explicit type. -/
private abbrev InternalEdgeIdx (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 659) K] (φ : K →ₗ[ZMod 659] ZMod 659) :=
  (Σ m : MSet, { p : pieceXSet K φ m.1 true × pieceXSet K φ m.1 false //
    φ (m.1⁻¹ • p.1.1) - φ (m.1⁻¹ • p.2.1) ∈ FSet }) × K

private def edgeEmbed (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 659) K] (φ : K →ₗ[ZMod 659] ZMod 659) :
    RootEdgeIdx K φ ⊕ InternalEdgeIdx K φ ↪ Sym2 (Vertex K φ) where
  toFun
    | Sum.inl ((u, v), ⟨idx, x⟩) =>
        s(Sum.inl (u, v), Sum.inr (⟨idx, x⟩, v - u.1 * x.1⁻¹))
    | Sum.inr (⟨m, ⟨(x, z), _⟩⟩, y) =>
        s(Sum.inr (⟨(m, true), x⟩, y),
          Sum.inr (⟨(m, false), z⟩, y - m.1 • (x.1⁻¹ * z.1⁻¹)))
  inj' := by
    rintro (⟨⟨u₁, v₁⟩, ⟨idx₁, x₁⟩⟩ | ⟨⟨m₁, ⟨⟨x₁, z₁⟩, h₁⟩⟩, y₁⟩)
           (⟨⟨u₂, v₂⟩, ⟨idx₂, x₂⟩⟩ | ⟨⟨m₂, ⟨⟨x₂, z₂⟩, h₂⟩⟩, y₂⟩) heq
    · simp only [Sym2.eq_iff] at heq
      rcases heq with ⟨hL, hR⟩ | ⟨hL, _⟩
      · cases hL
        have hidx : (⟨idx₁, x₁⟩ : Σ idx : PieceIdx, pieceXSet K φ idx.1.1 idx.2) = ⟨idx₂, x₂⟩ :=
          (Prod.mk.inj (Sum.inr.inj hR)).1
        rw [hidx]
      · cases hL
    · simp at heq
    · simp at heq
    · simp only [Sym2.eq_iff] at heq
      rcases heq with ⟨hL, hR⟩ | ⟨hL, _⟩
      · have hL' := Prod.mk.inj (Sum.inr.inj hL)
        have hR' := Prod.mk.inj (Sum.inr.inj hR)
        have hy : y₁ = y₂ := hL'.2
        subst hy
        have hm : m₁ = m₂ := by
          have := congrArg (fun p : Σ idx : PieceIdx, pieceXSet K φ idx.1.1 idx.2 => p.1.1) hL'.1
          exact this
        subst hm
        have hx : x₁ = x₂ := by
          have := hL'.1
          simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at this
          exact this
        have hz : z₁ = z₂ := by
          have := hR'.1
          simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at this
          exact this
        subst hx hz
        rfl
      · have hL' := Prod.mk.inj (Sum.inr.inj hL)
        have hb := congrArg (fun p : Σ idx : PieceIdx, pieceXSet K φ idx.1.1 idx.2 => p.1.2) hL'.1
        simp at hb

private lemma edgeEmbed_mem (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 659) K] (φ : K →ₗ[ZMod 659] ZMod 659)
    (e : RootEdgeIdx K φ ⊕ InternalEdgeIdx K φ) :
    edgeEmbed K φ e ∈ (affineGraph K φ).edgeFinset := by
  rw [SimpleGraph.mem_edgeFinset]
  rcases e with ⟨⟨u, v⟩, ⟨idx, x⟩⟩ | ⟨⟨m, ⟨⟨x, z⟩, hF⟩⟩, y⟩
  · change v - (v - u.1 * x.1⁻¹) = u.1 * x.1⁻¹
    ring
  · refine ⟨rfl, by decide, ?_⟩
    change internalAdj (φ := φ) m.1 x.1 y z.1 (y - m.1 • (x.1⁻¹ * z.1⁻¹))
    refine ⟨?_, hF⟩
    ring

private lemma internal_pairs_for_m_card (hφ : Function.Surjective φ) {m : ZMod 659}
    (hm : m ∈ MSet) :
    Fintype.card { p : pieceXSet K φ m true × pieceXSet K φ m false //
      φ (m⁻¹ • p.1.1) - φ (m⁻¹ • p.2.1) ∈ FSet } = 39 * (fiber K φ 0).card ^ 2 := by
  set r := (fiber K φ 0).card
  have hm0 : m ≠ 0 := ne_zero_of_mem_MSet hm
  let P : Finset (K × K) := Finset.univ.filter fun p =>
    φ p.1 ∈ pieceLabels m true ∧ φ p.2 ∈ pieceLabels m false ∧
      φ (m⁻¹ • p.1) - φ (m⁻¹ • p.2) ∈ FSet
  have hcard1 : Fintype.card { p : pieceXSet K φ m true × pieceXSet K φ m false //
      φ (m⁻¹ • p.1.1) - φ (m⁻¹ • p.2.1) ∈ FSet } = P.card := by
    rw [Fintype.card_subtype]
    refine Finset.card_bij (fun p _ => (p.1.1, p.2.1)) ?_ ?_ ?_
    · intro ⟨⟨x, hx⟩, ⟨z, hz⟩⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [pieceXSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx hz
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hx, hz, hp⟩
    · intro ⟨⟨x₁, _⟩, ⟨z₁, _⟩⟩ _ ⟨⟨x₂, _⟩, ⟨z₂, _⟩⟩ _ heq
      cases heq
      rfl
    · intro ⟨x, z⟩ hp
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨(⟨x, by simp [pieceXSet, hp.1]⟩, ⟨z, by simp [pieceXSet, hp.2.1]⟩), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hp.2.2
  rw [hcard1]
  let Q : Finset (ZMod 659 × ZMod 659) := (SSet ×ˢ TSet).filter fun p => p.1 - p.2 ∈ FSet
  have hP : P = Q.biUnion (fun q => fiber K φ (m * q.1) ×ˢ fiber K φ (m * q.2)) := by
    ext ⟨x, z⟩
    simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_product, fiber, pieceLabels, ↓reduceIte, Bool.false_eq_true, Finset.mem_image]
    constructor
    · rintro ⟨⟨s, hs, hxs⟩, ⟨t, ht, hzt⟩, hF⟩
      refine ⟨(s, t), ⟨⟨hs, ht⟩, ?_⟩, hxs.symm, hzt.symm⟩
      dsimp only
      rw [map_smul, smul_eq_mul, ← hxs, ← mul_assoc, inv_mul_cancel₀ hm0, one_mul,
          map_smul, smul_eq_mul, ← hzt, ← mul_assoc, inv_mul_cancel₀ hm0, one_mul] at hF
      exact hF
    · rintro ⟨⟨s, t⟩, ⟨⟨hs, ht⟩, hF⟩, hxs, hzt⟩
      dsimp only at hF hxs hzt
      refine ⟨⟨s, hs, hxs.symm⟩, ⟨t, ht, hzt.symm⟩, ?_⟩
      rw [map_smul, smul_eq_mul, hxs, ← mul_assoc, inv_mul_cancel₀ hm0, one_mul,
          map_smul, smul_eq_mul, hzt, ← mul_assoc, inv_mul_cancel₀ hm0, one_mul]
      exact hF
  have hdisj : Set.PairwiseDisjoint (Q : Set (ZMod 659 × ZMod 659))
      (fun q => fiber K φ (m * q.1) ×ˢ fiber K φ (m * q.2)) := by
    intro q₁ _ q₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ⟨x, z⟩ h1 h2
    simp only [Finset.mem_product, fiber, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have hq1 : q₁.1 = q₂.1 := mul_left_cancel₀ hm0 (h1.1.symm.trans h2.1)
    have hq2 : q₁.2 = q₂.2 := mul_left_cancel₀ hm0 (h1.2.symm.trans h2.2)
    exact hne (Prod.ext hq1 hq2)
  rw [hP, Finset.card_biUnion hdisj]
  have hfib : ∀ q : ZMod 659 × ZMod 659,
      (fiber K φ (m * q.1) ×ˢ fiber K φ (m * q.2)).card = r * r := by
    intro q
    rw [Finset.card_product]
    simp_rw [fiber_card_eq hφ]
    rfl
  simp_rw [hfib]
  rw [Finset.sum_const, smul_eq_mul, show Q.card = 39 from internal_pairs_card]
  ring

lemma edge_card_ge (hφ : Function.Surjective φ) :
    (428875 * (fiber K φ 0).card ^ 2 - 658 * (fiber K φ 0).card) * Fintype.card K ≤
      (affineGraph K φ).edgeFinset.card := by
  set r := (fiber K φ 0).card
  have hinj : Fintype.card (RootEdgeIdx K φ ⊕ InternalEdgeIdx K φ) ≤
      (affineGraph K φ).edgeFinset.card := by
    calc Fintype.card (RootEdgeIdx K φ ⊕ InternalEdgeIdx K φ)
        = (Finset.univ.map (edgeEmbed K φ)).card := (Finset.card_map (edgeEmbed K φ)).symm
      _ ≤ (affineGraph K φ).edgeFinset.card := by
          refine Finset.card_le_card ?_
          intro e he
          simp only [Finset.mem_map, Finset.mem_univ, true_and] at he
          rcases he with ⟨x, rfl⟩
          exact edgeEmbed_mem K φ x
  have hroot : Fintype.card (RootEdgeIdx K φ) = (649 * r - 1) * Fintype.card K * (658 * r) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, USet_card hφ, Fintype.card_sigma]
    have hpiece : (∑ idx : PieceIdx, Fintype.card (pieceXSet K φ idx.1.1 idx.2)) = 658 * r := by
      have h1 : ∀ idx : PieceIdx, Fintype.card (pieceXSet K φ idx.1.1 idx.2) = 7 * r := by
        intro ⟨⟨m, hm⟩, b⟩
        rw [Fintype.card_coe, pieceXSet_card hφ hm b]
      simp_rw [h1]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_coe, MSet_card,
        Fintype.card_bool, smul_eq_mul]
      ring
    rw [hpiece]
  have hint : Fintype.card (InternalEdgeIdx K φ) = 47 * (39 * r ^ 2) * Fintype.card K := by
    rw [Fintype.card_prod, Fintype.card_sigma]
    have h1 : ∀ m : MSet, Fintype.card { p : pieceXSet K φ m.1 true × pieceXSet K φ m.1 false //
        φ (m.1⁻¹ • p.1.1) - φ (m.1⁻¹ • p.2.1) ∈ FSet } = 39 * r ^ 2 := by
      intro ⟨m, hm⟩
      exact internal_pairs_for_m_card hφ hm
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, MSet_card, smul_eq_mul]
  rw [Fintype.card_sum, hroot, hint] at hinj
  have hr_pos : 1 ≤ r := by
    have hpos : 0 < Fintype.card K := Fintype.card_pos
    have hq := card_eq_659_mul_fiber hφ
    omega
  have halg : (428875 * r ^ 2 - 658 * r) * Fintype.card K =
      (649 * r - 1) * Fintype.card K * (658 * r) + 47 * (39 * r ^ 2) * Fintype.card K := by
    zify [hr_pos]
    have h1 : 1 ≤ 649 * r := by omega
    have h2 : 658 * r ≤ 428875 * r ^ 2 := by nlinarith
    rw [Nat.cast_sub h2, Nat.cast_sub h1]
    push_cast
    ring
  omega

end Counting

end Erdos573Clean

/-! ### Upstream module `Erdos573/Asymptotics.lean` -/

namespace Erdos573Clean

open _root_.Filter _root_.Asymptotics _root_.SimpleGraph

/-- Surjective `ZMod 659`-linear functional on `GaloisField 659 (h + 1)`. -/
private noncomputable def exists_surj_linear (h : ℕ) :
    { φ : GaloisField 659 (h + 1) →ₗ[ZMod 659] ZMod 659 // Function.Surjective φ } := by
  let K := GaloisField 659 (h + 1)
  let b := Module.Free.chooseBasis (ZMod 659) K
  have hne : Nonempty (Module.Free.ChooseBasisIndex (ZMod 659) K) := b.index_nonempty
  let i₀ := Classical.arbitrary (Module.Free.ChooseBasisIndex (ZMod 659) K)
  refine ⟨b.coord i₀, fun c => ⟨c • b i₀, ?_⟩⟩
  rw [map_smul, Module.Basis.coord_apply, b.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- Transporting a `cycleGraph k`-free graph along a vertex equivalence preserves `Free`. -/
private lemma free_of_equiv {α β : Type*} {G : SimpleGraph α} {k : ℕ}
    (e : α ≃ β) (hfree : (cycleGraph k).Free G) :
    (cycleGraph k).Free (G.map e.toEmbedding) := by
  intro ⟨f⟩
  apply hfree
  refine ⟨⟨⟨fun i => e.symm (f i), ?_⟩, fun i j hij => f.injective (e.symm.injective hij)⟩⟩
  intro u v huv
  have hadj : (G.map e.toEmbedding).Adj (f u) (f v) := f.toHom.map_adj huv
  rw [SimpleGraph.map_adj] at hadj
  rcases hadj with ⟨a, b, hab, ha, hb⟩
  have h1 : e.symm (f u) = a := by simp [← ha]
  have h2 : e.symm (f v) = b := by simp [← hb]
  rw [h1, h2]
  exact hab

/-- Transporting a finite graph along a vertex equivalence preserves `edgeFinset.card`. -/
private lemma card_edgeFinset_map_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (G : SimpleGraph α) [DecidableRel G.Adj]
    (e : α ≃ β) [DecidableRel (G.map e.toEmbedding).Adj] :
    (G.map e.toEmbedding).edgeFinset.card = G.edgeFinset.card := by
  refine Finset.card_bij (fun x _ => Sym2.map e.symm x) ?_ ?_ ?_
  · intro x hx
    induction x using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hx
      rw [SimpleGraph.map_adj] at hx
      rcases hx with ⟨a, b, hab, ha, hb⟩
      have h1 : e.symm u = a := by simp [← ha]
      have h2 : e.symm v = b := by simp [← hb]
      simpa [Sym2.map_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, h1, h2] using hab
  · intro x₁ _ x₂ _ h
    have hinj : Function.Injective (Sym2.map e.symm) := Sym2.map.injective e.symm.injective
    exact hinj h
  · intro x hx
    induction x using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hx
      refine ⟨s(e a, e b), ?_, ?_⟩
      · simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        rw [SimpleGraph.map_adj]
        exact ⟨a, b, hx, rfl, rfl⟩
      · simp [Sym2.map_mk]

/-- Lower bound on any `{C_3, C_4}`-free extremal function at `n = (1307 * 659^h - 1) * 659^(h+1)`. -/
lemma extremal_lower_bound (ex : ℕ → ℕ)
    (hex : ∀ n (G : SimpleGraph (Fin n)), ∀ [DecidableRel G.Adj],
      (∀ k ∈ ({3, 4} : Set ℕ), (cycleGraph k).Free G) → G.edgeFinset.card ≤ ex n)
    (h : ℕ) :
    (428875 * (659 ^ h) ^ 2 - 658 * 659 ^ h) * 659 ^ (h + 1) ≤
      ex ((1307 * 659 ^ h - 1) * 659 ^ (h + 1)) := by
  let K := GaloisField 659 (h + 1)
  let : Fintype K := Fintype.ofFinite K
  let : DecidableEq K := Classical.decEq K
  have hKcard : Fintype.card K = 659 ^ (h + 1) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 659 (h + 1) (Nat.succ_ne_zero h)
  obtain ⟨φ, hφ⟩ := exists_surj_linear h
  have hr_eq : (fiber K φ 0).card = 659 ^ h := by
    have h1 : Fintype.card K = 659 * (fiber K φ 0).card := card_eq_659_mul_fiber hφ
    have h2 : 659 ^ (h + 1) = 659 * 659 ^ h := by simp [pow_succ']
    omega
  have hn_eq : Fintype.card (Vertex K φ) = (1307 * 659 ^ h - 1) * 659 ^ (h + 1) := by
    rw [vertex_card hφ, hr_eq, hKcard]
  let e : Vertex K φ ≃ Fin ((1307 * 659 ^ h - 1) * 659 ^ (h + 1)) :=
    Fintype.equivFinOfCardEq hn_eq
  let G : SimpleGraph (Fin ((1307 * 659 ^ h - 1) * 659 ^ (h + 1))) :=
    (affineGraph K φ).map e.toEmbedding
  let : DecidableRel G.Adj := Classical.decRel G.Adj
  have hfree : ∀ k ∈ ({3, 4} : Set ℕ), (cycleGraph k).Free G := by
    intro k hk
    rcases hk with rfl | rfl
    · exact free_of_equiv e affineGraph_free_C3
    · exact free_of_equiv e affineGraph_free_C4
  have hsup : G.edgeFinset.card ≤ ex ((1307 * 659 ^ h - 1) * 659 ^ (h + 1)) :=
    hex _ G hfree
  have hedge : (428875 * (659 ^ h) ^ 2 - 658 * 659 ^ h) * 659 ^ (h + 1) ≤ G.edgeFinset.card := by
    rw [card_edgeFinset_map_equiv (affineGraph K φ) e]
    simpa [hr_eq, hKcard] using edge_card_ge (K := K) (φ := φ) hφ
  exact hedge.trans hsup

/-- Main disproof of Erdős Problem 573, parameterized over any `{C_3, C_4}`-free extremal function. -/
theorem erdos_573_disproof (ex : ℕ → ℕ)
    (hex : ∀ n (G : SimpleGraph (Fin n)), ∀ [DecidableRel G.Adj],
      (∀ k ∈ ({3, 4} : Set ℕ), (cycleGraph k).Free G) → G.edgeFinset.card ≤ ex n) :
    ¬ ((fun n : ℕ ↦ (ex n : ℝ)) ~[atTop]
      fun n : ℕ ↦ ((n : ℝ) / 2) ^ (3 / 2 : ℝ)) := by
  intro hasymp
  have hbound : ∀ᶠ n in atTop,
      (ex n : ℝ) ≤ (100001 / 100000 : ℝ) * ((n : ℝ) / 2) ^ (3 / 2 : ℝ) := by
    have h1 := hasymp.bound (by norm_num : (0 : ℝ) < 1 / 100000)
    filter_upwards [h1] with n hn
    have hnn : (0 : ℝ) ≤ ((n : ℝ) / 2) ^ (3 / 2 : ℝ) := by positivity
    simp only [Pi.sub_apply, Real.norm_eq_abs] at hn
    rw [abs_of_nonneg hnn] at hn
    have hsub := sub_le_iff_le_add.mp (le_abs_self _ |>.trans hn)
    linarith
  rw [eventually_atTop] at hbound
  rcases hbound with ⟨N, hN⟩
  let h := N + 1
  let r : ℕ := 659 ^ h
  let q : ℕ := 659 ^ (h + 1)
  let n : ℕ := (1307 * r - 1) * q
  have hr_ge : 658 ≤ r := by
    have : 659 ≤ 659 ^ h := Nat.le_self_pow (by omega) 659
    omega
  have hq_eq : q = 659 * r := by simp [q, r, pow_succ']
  have hn_ge : N ≤ n := by
    have h1 : 1 ≤ 1307 * r - 1 := by omega
    have h2 : N < 659 ^ h :=
      Nat.lt_trans (Nat.lt_succ_self N) (Nat.lt_pow_self (by norm_num : 1 < 659))
    have h3 : r ≤ q := by rw [hq_eq]; omega
    have h4 : q ≤ n := Nat.le_mul_of_pos_left q h1
    omega
  have hup := hN n hn_ge
  have hlow := extremal_lower_bound ex hex h
  have hlow_real : (((428875 * r ^ 2 - 658 * r) * q : ℕ) : ℝ) ≤ (ex n : ℝ) := by
    exact_mod_cast hlow
  have hle : (((428875 * r ^ 2 - 658 * r) * q : ℕ) : ℝ) ≤
      (100001 / 100000 : ℝ) * ((n : ℝ) / 2) ^ (3 / 2 : ℝ) := hlow_real.trans hup
  have hsq : (((428875 * r ^ 2 - 658 * r) * q : ℕ) : ℝ) ^ 2 ≤
      ((100001 / 100000 : ℝ) * ((n : ℝ) / 2) ^ (3 / 2 : ℝ)) ^ 2 := by
    gcongr
  have hrpow : (((n : ℝ) / 2) ^ (3 / 2 : ℝ)) ^ 2 = ((n : ℝ) / 2) ^ 3 := by
    rw [← Real.rpow_natCast (((n : ℝ) / 2) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [mul_pow, hrpow] at hsq
  have he_lb : (428874 * 659 * (r : ℝ) ^ 3) ≤ (((428875 * r ^ 2 - 658 * r) * q : ℕ) : ℝ) := by
    have hsub : 658 * r ≤ 428875 * r ^ 2 := by nlinarith
    rw [Nat.cast_mul, Nat.cast_sub hsub]
    push_cast [hq_eq]
    have hr_real : (658 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge
    nlinarith
  have hn_ub : (n : ℝ) ≤ 1307 * 659 * (r : ℝ) ^ 2 := by
    have hsub : 1 ≤ 1307 * r := by omega
    rw [show (n : ℝ) = (((1307 * r - 1 : ℕ) * q : ℕ) : ℝ) by rfl, Nat.cast_mul, Nat.cast_sub hsub]
    push_cast [hq_eq]
    nlinarith
  have hsq_lb : (428874 * 659 * (r : ℝ) ^ 3) ^ 2 ≤
      (100001 / 100000 : ℝ) ^ 2 * ((1307 * 659 * (r : ℝ) ^ 2) / 2) ^ 3 := by
    have hA : (428874 * 659 * (r : ℝ) ^ 3) ^ 2 ≤
        (((428875 * r ^ 2 - 658 * r) * q : ℕ) : ℝ) ^ 2 := by
      gcongr
    have hB : ((n : ℝ) / 2) ^ 3 ≤ ((1307 * 659 * (r : ℝ) ^ 2) / 2) ^ 3 := by
      gcongr
    nlinarith [sq_nonneg (100001 / 100000 : ℝ)]
  have hr_pos : (0 : ℝ) < (r : ℝ) ^ 6 := by positivity
  have hconst : (100001 / 100000 : ℝ) ^ 2 * (1307 * 659 / 2 : ℝ) ^ 3 <
      (428874 * 659 : ℝ) ^ 2 := by norm_num
  have hcontra : (100001 / 100000 : ℝ) ^ 2 * ((1307 * 659 * (r : ℝ) ^ 2) / 2) ^ 3 <
      (428874 * 659 * (r : ℝ) ^ 3) ^ 2 := by
    have hL : (100001 / 100000 : ℝ) ^ 2 * ((1307 * 659 * (r : ℝ) ^ 2) / 2) ^ 3 =
        ((100001 / 100000 : ℝ) ^ 2 * (1307 * 659 / 2 : ℝ) ^ 3) * (r : ℝ) ^ 6 := by ring
    have hR : (428874 * 659 * (r : ℝ) ^ 3) ^ 2 = (428874 * 659 : ℝ) ^ 2 * (r : ℝ) ^ 6 := by ring
    rw [hL, hR]
    exact mul_lt_mul_of_pos_right hconst hr_pos
  linarith

end Erdos573Clean

/-! ### Upstream module `Solution.lean` -/

section

open _root_.Filter _root_.Asymptotics _root_.SimpleGraph

open scoped Classical in
/-- $\mathrm{ex}(n;\{C_k : k \in L\})$: the greatest number of edges of a simple graph on `n`
vertices that contains no cycle $C_k$ with $k \in L$ as a (not necessarily induced) subgraph. -/
noncomputable def cycleExtremalNumber (L : Set ℕ) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun G : SimpleGraph (Fin n) => ∀ k ∈ L, (cycleGraph k).Free G).sup
    fun G => G.edgeFinset.card

/-- Disproof of Erdős Problem 573: `ex(n; {C_3, C_4})` is not asymptotic to `(n / 2) ^ (3 / 2)`. -/
theorem erdos_573 :
    ¬ ((fun n : ℕ ↦ (cycleExtremalNumber {3, 4} n : ℝ)) ~[atTop]
      fun n : ℕ ↦ ((n : ℝ) / 2) ^ (3 / 2 : ℝ)) := by
  classical
  refine Erdos573Clean.erdos_573_disproof (cycleExtremalNumber {3, 4}) ?_
  intro n G _ hfree
  unfold cycleExtremalNumber
  have hmem : G ∈ Finset.univ.filter (fun G' : SimpleGraph (Fin n) =>
      ∀ k ∈ ({3, 4} : Set ℕ), (cycleGraph k).Free G') :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ G, hfree⟩
  have hle := Finset.le_sup (f := fun G' : SimpleGraph (Fin n) => G'.edgeFinset.card) hmem
  convert hle

end

#print axioms erdos_573
-- 'Erdos573.erdos_573' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos573
