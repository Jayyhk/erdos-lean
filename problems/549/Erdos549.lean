import Mathlib

namespace Erdos549

/-
# Erdős Problem 549

If $T$ is a tree which is a bipartite graph with $k$ vertices in one class and $2k$ vertices in the
other class then $R(T)=4k-1$.

The answer is **no**: Norin, Sun and Zhao proved that if $T$ consists of two stars, on $k$ and $2k$
vertices, with an edge joining their centres, then $R(T) \geq (4.2-o(1))k$. `erdos_549` disproves
the claim with an explicit finite counterexample instead, at $k=4$: the double star whose centres
have $3$ and $7$ leaves, and a $2$-colouring of the edges of $K_{15}$ with no monochromatic copy of
it, so that $R(T) \neq 15 = 4k-1$. The asymptotic bound is not formalised.

Formalised by Alexander Wilms in `8xp4jtb47i5h/erdos549-lean` (`Solution.lean`); the 4 modules
forming its import closure are flattened here in dependency order, with their `module` and `public`
keywords removed. No mathematical content is changed.

Declarations that `erdos_549` does not depend on have been removed.
-/
/-! ### Upstream module `Erdos549/Defs.lean` -/

/-! The graph Ramsey numbers of Formal Conjectures
(`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean`), copied verbatim. -/

open _root_.SimpleGraph in
/--
The two-color Ramsey number `graphRamsey G H` is the minimum number of vertices `n`
such that every 2-coloring of the edges of the complete graph on `n` vertices contains
a copy of `G` in the first color or a copy of `H` in the second color.
A 2-coloring of the complete graph on `Fin n` is represented by a graph `C` (the edges of the
first color) and its complement `Cᶜ` (the edges of the second color).
-/
noncomputable def _root_.SimpleGraph.graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

open _root_.SimpleGraph in
/-- The diagonal graph Ramsey number `R(G, G)`. -/
noncomputable def _root_.SimpleGraph.diagonalGraphRamsey {α : Type*} [Fintype α] (G : SimpleGraph α) : ℕ :=
  graphRamsey G G

/-! ### Upstream module `Erdos549/Proof.lean` -/

/-!
# A counterexample to Erdős Problem 549

The double star `T` on `Fin 4 ⊕ Fin 8`: centres `v = inl 0` and `u = inr 0`, with `inl i`
adjacent to `inr j` iff `i = 0 ∨ j = 0`. So `v` has the 7 leaves `inr j` (`j ≠ 0`) and `u` has
the 3 leaves `inl i` (`i ≠ 0`). The graph `C` on `Fin 15` is a 2-colouring of `K₁₅` in which
neither `C` nor `Cᶜ` contains `T`, so `R(T) ≥ 16 > 15 = 4·4 - 1`.
-/

namespace Erdos549Proof

open _root_.SimpleGraph _root_.Finset

/-! ### The tree -/

/-- Adjacency of the double star. -/
def dsAdj : Fin 4 ⊕ Fin (2 * 4) → Fin 4 ⊕ Fin (2 * 4) → Bool
  | .inl i, .inr j => decide (i = 0 ∨ j = 0)
  | .inr j, .inl i => decide (i = 0 ∨ j = 0)
  | _, _ => false

/-- The double star `S(3,7)` with parts of sizes `4` and `8`. -/
def T : SimpleGraph (Fin 4 ⊕ Fin (2 * 4)) where
  Adj p q := dsAdj p q = true
  symm := ⟨fun p q h => by
    cases p <;> cases q <;> simp_all [dsAdj]⟩
  loopless := ⟨fun p h => by
    cases p <;> simp [dsAdj] at h⟩

instance : DecidableRel T.Adj := fun p q => inferInstanceAs (Decidable (dsAdj p q = true))

lemma T_adj_inl_inr (i : Fin 4) (j : Fin (2 * 4)) (h : i = 0 ∨ j = 0) :
    T.Adj (.inl i) (.inr j) := by
  simp [T, dsAdj, h]

lemma T_adj_inr_inl (i : Fin 4) (j : Fin (2 * 4)) (h : i = 0 ∨ j = 0) :
    T.Adj (.inr j) (.inl i) := (T_adj_inl_inr i j h).symm

lemma no_inl (x₁ x₂ : Fin 4) : ¬ T.Adj (.inl x₁) (.inl x₂) := by simp [T, dsAdj]

lemma no_inr (y₁ y₂ : Fin (2 * 4)) : ¬ T.Adj (.inr y₁) (.inr y₂) := by simp [T, dsAdj]

lemma reach_v (p : Fin 4 ⊕ Fin (2 * 4)) : T.Reachable p (.inl 0) := by
  rcases p with i | j
  · by_cases hi : i = 0
    · subst hi; rfl
    · exact (T_adj_inl_inr i 0 (.inr rfl)).reachable.trans
        (T_adj_inr_inl 0 0 (.inl rfl)).reachable
  · exact (T_adj_inr_inl 0 j (.inl rfl)).reachable

lemma T_connected : T.Connected :=
  ⟨fun p q => (reach_v p).trans (reach_v q).symm⟩

lemma T_card_edges : T.edgeFinset.card = 11 := by decide +kernel

lemma T_isTree : T.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨T_connected, ?_⟩
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, T_card_edges]
  simp

/-! ### Copies of the tree -/

/-- The obstruction: some edge `xy` with `|N(y)| ≥ 8`, `|N(x)| ≥ 4` and at least ten vertices
other than `x, y` adjacent to `x` or `y`. -/
def Obstructed (G : SimpleGraph (Fin 15)) [DecidableRel G.Adj] : Prop :=
  ∃ x y, G.Adj x y ∧ 8 ≤ (univ.filter (G.Adj y)).card ∧ 4 ≤ (univ.filter (G.Adj x)).card ∧
    10 ≤ (univ.filter (fun z => z ≠ x ∧ z ≠ y ∧ (G.Adj x z ∨ G.Adj y z))).card

lemma obstructed_of_copy (G : SimpleGraph (Fin 15)) [DecidableRel G.Adj] (f : Copy T G) :
    Obstructed G := by
  have hinj : Function.Injective f := f.injective
  have hadj : ∀ {p q}, T.Adj p q → G.Adj (f p) (f q) := fun h => f.toHom.map_adj h
  refine ⟨f (.inr 0), f (.inl 0), hadj (T_adj_inr_inl 0 0 (.inl rfl)), ?_, ?_, ?_⟩
  · have : (univ.image (fun j : Fin (2 * 4) => f (.inr j))) ⊆ univ.filter (G.Adj (f (.inl 0))) := by
      intro z hz
      simp only [mem_image, mem_univ, true_and] at hz
      obtain ⟨j, rfl⟩ := hz
      simpa using hadj (T_adj_inl_inr 0 j (.inl rfl))
    have hc := card_le_card this
    rwa [card_image_of_injective _ (fun a b h => Sum.inr_injective (hinj h)), card_univ,
      Fintype.card_fin] at hc
  · have : (univ.image (fun i : Fin 4 => f (.inl i))) ⊆ univ.filter (G.Adj (f (.inr 0))) := by
      intro z hz
      simp only [mem_image, mem_univ, true_and] at hz
      obtain ⟨i, rfl⟩ := hz
      simpa using hadj (T_adj_inr_inl i 0 (.inr rfl))
    have hc := card_le_card this
    rwa [card_image_of_injective _ (fun a b h => Sum.inl_injective (hinj h)), card_univ,
      Fintype.card_fin] at hc
  · let L : Finset (Fin 4 ⊕ Fin (2 * 4)) := univ.filter (fun p => p ≠ .inl 0 ∧ p ≠ .inr 0)
    have hL : L.card = 10 := by decide
    have : L.image f ⊆ univ.filter (fun z => z ≠ f (.inr 0) ∧ z ≠ f (.inl 0) ∧
        (G.Adj (f (.inr 0)) z ∨ G.Adj (f (.inl 0)) z)) := by
      intro z hz
      simp only [mem_image, L, mem_filter, mem_univ, true_and] at hz
      obtain ⟨p, ⟨hp1, hp2⟩, rfl⟩ := hz
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨fun h => hp2 (hinj h), fun h => hp1 (hinj h), ?_⟩
      rcases p with i | j
      · exact .inl (hadj (T_adj_inr_inl i 0 (.inr rfl)))
      · exact .inr (hadj (T_adj_inl_inr 0 j (.inl rfl)))
    have hc := card_le_card this
    rwa [card_image_of_injective _ hinj, hL] at hc

/-! ### The colouring -/

/-- Rows of the first colour class, as bitmasks. -/
def rows : List ℕ :=
  [14514, 26125, 22858, 23814, 7009, 7953, 27796, 26433, 24764, 13490, 17130, 4221, 2621,
    17347, 9678]

/-- The first colour class of the 2-colouring of `K₁₅`. -/
def C : SimpleGraph (Fin 15) where
  Adj x y := x ≠ y ∧ (rows.getD x 0).testBit y = true
  symm := ⟨fun x y h => ⟨h.1.symm, by
    have key : ∀ x y : Fin 15, (rows.getD x 0).testBit y = true →
        (rows.getD y 0).testBit x = true := by decide +kernel
    exact key x y h.2⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

instance : DecidableRel C.Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ (rows.getD x 0).testBit y = true))

lemma not_obstructed_C : ¬ Obstructed C := by
  unfold Obstructed; decide +kernel

lemma not_obstructed_Cc : ¬ Obstructed Cᶜ := by
  unfold Obstructed; decide +kernel

lemma not_contained_C : ¬ T.IsContained C := fun ⟨f⟩ => not_obstructed_C (obstructed_of_copy _ f)

lemma not_contained_Cc : ¬ T.IsContained Cᶜ := fun ⟨f⟩ =>
  not_obstructed_Cc (obstructed_of_copy _ f)

end Erdos549Proof

namespace Erdos549Proof

open _root_.SimpleGraph

/-- `R(T) ≠ 15`: if it were, `15` would lie in the defining set, but `C` is a colouring of
`K₁₅` with no monochromatic `T`. -/
lemma diagonalGraphRamsey_T_ne : diagonalGraphRamsey T ≠ 15 := by
  intro h
  unfold diagonalGraphRamsey graphRamsey at h
  have hne := Nat.nonempty_of_pos_sInf (by rw [h]; decide)
  have hmem := Nat.sInf_mem hne
  rw [h] at hmem
  rcases hmem C with hc | hc
  · exact not_contained_C hc
  · exact not_contained_Cc hc

theorem disproof :
    ¬ ∀ (k : ℕ) (hk : 2 ≤ k) (T : SimpleGraph (Fin k ⊕ Fin (2 * k))),
      T.IsTree →
      (∀ x₁ x₂, ¬ T.Adj (Sum.inl x₁) (Sum.inl x₂)) →
      (∀ y₁ y₂, ¬ T.Adj (Sum.inr y₁) (Sum.inr y₂)) →
      SimpleGraph.diagonalGraphRamsey T = 4 * k - 1 := by
  intro H
  exact diagonalGraphRamsey_T_ne (H 4 (by decide) T T_isTree no_inl no_inr)

end Erdos549Proof

/-! ### Upstream module `Erdos549.lean` -/

/-! ### Upstream module `Solution.lean` -/

/-!
# Proved solution

The statement of `Challenge.lean`, proved with `k = 4`: the double star `S(3,7)` with parts of
sizes 4 and 8 has Ramsey number at least 16, witnessed by an explicit 2-colouring of `K₁₅` with
no monochromatic copy (`Erdos549Proof.C`).
-/

/-- Erdős Problem 549 has a negative answer already for `k = 4`. -/
theorem erdos_549 :
    ¬ ∀ (k : ℕ) (hk : 2 ≤ k) (T : SimpleGraph (Fin k ⊕ Fin (2 * k))),
      T.IsTree →
      (∀ x₁ x₂, ¬ T.Adj (Sum.inl x₁) (Sum.inl x₂)) →
      (∀ y₁ y₂, ¬ T.Adj (Sum.inr y₁) (Sum.inr y₂)) →
      SimpleGraph.diagonalGraphRamsey T = 4 * k - 1 :=
  Erdos549Proof.disproof

#print axioms erdos_549
-- 'Erdos549.erdos_549' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos549
