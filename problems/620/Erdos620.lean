import Mathlib

namespace Erdos620

/-
# Erdős Problem 620

If $G$ is a graph on $n$ vertices without a $K_4$ then how large a triangle-free induced subgraph
must $G$ contain?

Let $f(n)$ be the largest size that is always possible. `erdos_620` proves that $f(n)\asymp
\sqrt{n\log n}$, a theorem of Morris, Sahasrabudhe and Verstraëte.

Formalised by Mira Leung in `miraleung/formal-conjectures-proofs` (`erdos-620/Solution.lean`); the
14 modules forming its import closure are flattened here in dependency order, with the `module` and
`public` keywords removed. No mathematical content is changed.

Declarations that `erdos_620` does not depend on have been removed.
-/
/-! ### Upstream module `Erdos620/Defs.lean` -/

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

/-- The maximum number of vertices of an induced triangle-free subgraph of `G` -- that is, the
largest size of a vertex set of `G` spanning no triangle. -/
noncomputable def triangleFreeNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.univ.powerset.filter
    (fun S : Finset V => G.CliqueFreeOn (S : Set V) 3)).sup Finset.card

/-- `f n` is the largest `m` such that every $K_4$-free graph on `n` vertices contains an
induced triangle-free subgraph on `m` vertices. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧ triangleFreeNumber G = k}

/-- Any triangle-free vertex set is a lower bound for `triangleFreeNumber`. -/
theorem card_le_triangleFreeNumber {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (hS : G.CliqueFreeOn (S : Set V) 3) : S.card ≤ triangleFreeNumber G := by
  classical
  unfold triangleFreeNumber
  exact Finset.le_sup (f := Finset.card) (by simpa using hS)

end

/-! ### Upstream module `Erdos620/GraphConst.lean` -/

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
# Deterministic Graph Construction for Erdős Problem 620

This module formalizes the deterministic combinatorial backbone of the simplified Morris–Sahasrabudhe–Verstraëte
[MSV26] $s = 3$ upper-bound construction for the Erdős–Rogers function $f(n)$:

1. **Hypergraph 2-section closed pairs** (`closedOffDiag`), monotonicity, union bounds,
   pullback double-counting (`card_closedOffDiag_pullback_le`), and the 2-step intersection-graph
   bound (`card_closedOffDiag_le`).
2. **The $K_4$-free construction** (`msvGraph`), including Observation 2.2
   (`unique_idx_of_Gprime_adj`), deterministic $K_4$-freeness (`msvGraph_cliqueFree_four`),
   and the deterministic deletion-closure witnesses (`deleted_A_edge_witness`,
   `deleted_B_edge_witness`).
-/

namespace Upper

/-! ### Part 1: Hypergraph 2-section closed pairs -/

open scoped Classical in
/-- The ordered off-diagonal pairs `(x, y)` in `S` connected by a 1-step or 2-step walk
through the family `sets` (i.e., `∃ α β z, x ∈ sets α ∧ z ∈ sets α ∧ z ∈ sets β ∧ y ∈ sets β`). -/
noncomputable def closedOffDiag {V ι : Type*} [DecidableEq V]
    (sets : ι → Finset V) (S : Finset V) : Finset (V × V) :=
  S.offDiag.filter fun p =>
    ∃ α β : ι, ∃ z : V, p.1 ∈ sets α ∧ z ∈ sets α ∧ z ∈ sets β ∧ p.2 ∈ sets β

/-- Membership characterization for `closedOffDiag`. -/
theorem mem_closedOffDiag {V ι : Type*} [DecidableEq V]
    {sets : ι → Finset V} {S : Finset V} {p : V × V} :
    p ∈ closedOffDiag sets S ↔
      p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧
        ∃ α β : ι, ∃ z : V, p.1 ∈ sets α ∧ z ∈ sets α ∧ z ∈ sets β ∧ p.2 ∈ sets β := by
  classical
  simp [closedOffDiag, Finset.mem_offDiag, and_assoc]

/-- Symmetry of `closedOffDiag`. -/
theorem closedOffDiag_symm {V ι : Type*} [DecidableEq V]
    {sets : ι → Finset V} {S : Finset V} {x y : V}
    (h : (x, y) ∈ closedOffDiag sets S) :
    (y, x) ∈ closedOffDiag sets S := by
  rw [mem_closedOffDiag] at h ⊢
  obtain ⟨hx, hy, hne, α, β, z, h1, h2, h3, h4⟩ := h
  exact ⟨hy, hx, hne.symm, β, α, z, h4, h3, h2, h1⟩

/-- Two distinct vertices of `S` lying in the same set `sets α` form a closed pair. -/
theorem mem_closedOffDiag_of_mem_same {V ι : Type*} [DecidableEq V]
    {sets : ι → Finset V} {S : Finset V} {x y : V} {α : ι}
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y)
    (hxα : x ∈ sets α) (hyα : y ∈ sets α) :
    (x, y) ∈ closedOffDiag sets S :=
  mem_closedOffDiag.mpr ⟨hx, hy, hne, α, α, y, hxα, hyα, hyα, hyα⟩

/-- Two distinct vertices of `S` linked by a 2-step walk `sets α`, `sets β` through `z`
form a closed pair. -/
theorem mem_closedOffDiag_of_two_step {V ι : Type*} [DecidableEq V]
    {sets : ι → Finset V} {S : Finset V} {x y z : V} {α β : ι}
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y)
    (hxα : x ∈ sets α) (hzα : z ∈ sets α) (hzβ : z ∈ sets β) (hyβ : y ∈ sets β) :
    (x, y) ∈ closedOffDiag sets S :=
  mem_closedOffDiag.mpr ⟨hx, hy, hne, α, β, z, hxα, hzα, hzβ, hyβ⟩

/-- `closedOffDiag` is monotone under domination of set families. -/
theorem closedOffDiag_mono_sets {V ι₁ ι₂ : Type*} [DecidableEq V]
    {sets₁ : ι₁ → Finset V} {sets₂ : ι₂ → Finset V} {S : Finset V}
    (hdom : ∀ α : ι₁, ∃ β : ι₂, sets₁ α ⊆ sets₂ β) :
    closedOffDiag sets₁ S ⊆ closedOffDiag sets₂ S := by
  intro p hp
  rw [mem_closedOffDiag] at hp ⊢
  obtain ⟨h1, h2, hne, α, β, z, hxα, hzα, hzβ, hyβ⟩ := hp
  obtain ⟨α', hα'⟩ := hdom α
  obtain ⟨β', hβ'⟩ := hdom β
  exact ⟨h1, h2, hne, α', β', z, hα' hxα, hα' hzα, hβ' hzβ, hβ' hyβ⟩

/-- Cardinality bound for the union of closed pairs of two families. -/
theorem card_closedOffDiag_union_le {V ιA ιB : Type*} [DecidableEq V]
    (setsA : ιA → Finset V) (setsB : ιB → Finset V) (S : Finset V) :
    (closedOffDiag setsA S ∪ closedOffDiag setsB S).card ≤
      (closedOffDiag setsA S).card + (closedOffDiag setsB S).card :=
  Finset.card_union_le _ _

/-- The pullback of a set family `sets` on `W` along a map `φ : V → W`. -/
def pullSets {V W ι : Type*} [Fintype V] [DecidableEq W]
    (φ : V → W) (sets : ι → Finset W) (i : ι) : Finset V :=
  Finset.univ.filter fun x : V => φ x ∈ sets i

/-- Membership in `pullSets`. -/
theorem mem_pullSets {V W ι : Type*} [Fintype V] [DecidableEq W]
    {φ : V → W} {sets : ι → Finset W} {i : ι} {x : V} :
    x ∈ pullSets φ sets i ↔ φ x ∈ sets i := by
  simp [pullSets]

/-- The intersection graph on an index set `ι`: two distinct indices are adjacent iff
their sets have nonempty intersection. -/
def interGraph {V ι : Type*} [DecidableEq V] (sets : ι → Finset V) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ (sets i ∩ sets j).Nonempty
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [Finset.inter_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Adjacency characterization for `interGraph`. -/
theorem interGraph_adj {V ι : Type*} [DecidableEq V]
    {sets : ι → Finset V} {i j : ι} :
    (interGraph sets).Adj i j ↔ i ≠ j ∧ (sets i ∩ sets j).Nonempty :=
  Iff.rfl

/-- Pullback double-counting bound for `closedOffDiag`: every closed pair `(x, y)` in `S`
under the pulled-back family either collides in the same fiber `φ x = φ y` or projects to
a closed pair `(φ x, φ y)` in `Fin N`. -/
theorem card_closedOffDiag_pullback_le {n N m : ℕ}
    (φ : Fin n → Fin N) (sets : Fin m → Finset (Fin N)) (S : Finset (Fin n)) :
    (closedOffDiag (pullSets φ sets) S).card ≤
      (∑ u : Fin N, (S.filter (fun x => φ x = u)).card *
        ((S.filter (fun x => φ x = u)).card - 1)) +
      ∑ p ∈ closedOffDiag sets Finset.univ,
        (S.filter (fun x => φ x = p.1)).card * (S.filter (fun x => φ x = p.2)).card := by
  classical
  set E := closedOffDiag (pullSets φ sets) S
  have hsplit : E.card =
      (E.filter fun p => φ p.1 = φ p.2).card +
      (E.filter fun p => ¬ φ p.1 = φ p.2).card :=
    (Finset.card_filter_add_card_filter_not (s := E) (p := fun p => φ p.1 = φ p.2)).symm
  rw [hsplit]
  refine Nat.add_le_add ?_ ?_
  · have hsub : E.filter (fun p => φ p.1 = φ p.2) ⊆
        Finset.univ.biUnion fun u : Fin N => (S.filter (fun x => φ x = u)).offDiag := by
      intro p hp
      rw [Finset.mem_filter, mem_closedOffDiag] at hp
      rw [Finset.mem_biUnion]
      refine ⟨φ p.1, Finset.mem_univ _, ?_⟩
      rw [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨hp.1.1, rfl⟩, ⟨hp.1.2.1, hp.2.symm⟩, hp.1.2.2.1⟩
    calc (E.filter fun p => φ p.1 = φ p.2).card
        ≤ (Finset.univ.biUnion fun u : Fin N =>
            (S.filter (fun x => φ x = u)).offDiag).card := Finset.card_le_card hsub
      _ ≤ ∑ u : Fin N, ((S.filter (fun x => φ x = u)).offDiag).card := Finset.card_biUnion_le
      _ = ∑ u : Fin N, (S.filter (fun x => φ x = u)).card *
            ((S.filter (fun x => φ x = u)).card - 1) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.offDiag_card, Nat.mul_sub_one]
  · have hsub : E.filter (fun p => ¬ φ p.1 = φ p.2) ⊆
        (closedOffDiag sets Finset.univ).biUnion fun q =>
          (S.filter (fun x => φ x = q.1)) ×ˢ (S.filter (fun x => φ x = q.2)) := by
      intro p hp
      rw [Finset.mem_filter, mem_closedOffDiag] at hp
      obtain ⟨⟨h1, h2, _, α, β, z, hxα, hzα, hzβ, hyβ⟩, hneφ⟩ := hp
      rw [mem_pullSets] at hxα hzα hzβ hyβ
      rw [Finset.mem_biUnion]
      refine ⟨(φ p.1, φ p.2), ?_, ?_⟩
      · exact mem_closedOffDiag.mpr
          ⟨Finset.mem_univ _, Finset.mem_univ _, hneφ, α, β, φ z, hxα, hzα, hzβ, hyβ⟩
      · rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨h1, rfl⟩, ⟨h2, rfl⟩⟩
    calc (E.filter fun p => ¬ φ p.1 = φ p.2).card
        ≤ ((closedOffDiag sets Finset.univ).biUnion fun q =>
            (S.filter (fun x => φ x = q.1)) ×ˢ (S.filter (fun x => φ x = q.2))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ q ∈ closedOffDiag sets Finset.univ,
            ((S.filter (fun x => φ x = q.1)) ×ˢ (S.filter (fun x => φ x = q.2))).card :=
          Finset.card_biUnion_le
      _ = ∑ q ∈ closedOffDiag sets Finset.univ,
            (S.filter (fun x => φ x = q.1)).card * (S.filter (fun x => φ x = q.2)).card := by
          refine Finset.sum_congr rfl fun q _ => Finset.card_product _ _

/-- Two-step intersection-graph upper bound on `closedOffDiag` (Eq. (646)). -/
theorem card_closedOffDiag_le {N m : ℕ}
    (sets : Fin m → Finset (Fin N)) (T : Finset (Fin N)) :
    let a : Fin m → ℕ := fun i => (sets i ∩ T).card
    let H := interGraph sets
    open scoped Classical in
    (closedOffDiag sets T).card ≤
      (∑ i : Fin m, a i * (a i - 1)) +
      ∑ p ∈ Finset.univ.offDiag.filter (fun p : Fin m × Fin m => H.Adj p.1 p.2),
        a p.1 * a p.2 := by
  classical
  intro a H
  have hsub : closedOffDiag sets T ⊆
      (Finset.univ.biUnion fun i : Fin m => (sets i ∩ T).offDiag) ∪
      ((Finset.univ.offDiag.filter fun p : Fin m × Fin m => H.Adj p.1 p.2).biUnion
        fun p => (sets p.1 ∩ T) ×ˢ (sets p.2 ∩ T)) := by
    intro q hq
    rw [mem_closedOffDiag] at hq
    obtain ⟨h1, h2, hne, α, β, z, hxα, hzα, hzβ, hyβ⟩ := hq
    rw [Finset.mem_union]
    by_cases hαβ : α = β
    · left
      subst hαβ
      rw [Finset.mem_biUnion]
      refine ⟨α, Finset.mem_univ _, ?_⟩
      rw [Finset.mem_offDiag]
      exact ⟨Finset.mem_inter.mpr ⟨hxα, h1⟩, Finset.mem_inter.mpr ⟨hyβ, h2⟩, hne⟩
    · right
      rw [Finset.mem_biUnion]
      refine ⟨(α, β), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_offDiag]
        exact ⟨⟨Finset.mem_univ _, Finset.mem_univ _, hαβ⟩,
          hαβ, ⟨z, Finset.mem_inter.mpr ⟨hzα, hzβ⟩⟩⟩
      · rw [Finset.mem_product]
        exact ⟨Finset.mem_inter.mpr ⟨hxα, h1⟩, Finset.mem_inter.mpr ⟨hyβ, h2⟩⟩
  calc (closedOffDiag sets T).card
      ≤ ((Finset.univ.biUnion fun i : Fin m => (sets i ∩ T).offDiag) ∪
          ((Finset.univ.offDiag.filter fun p : Fin m × Fin m => H.Adj p.1 p.2).biUnion
            fun p => (sets p.1 ∩ T) ×ˢ (sets p.2 ∩ T))).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ.biUnion fun i : Fin m => (sets i ∩ T).offDiag).card +
        ((Finset.univ.offDiag.filter fun p : Fin m × Fin m => H.Adj p.1 p.2).biUnion
          fun p => (sets p.1 ∩ T) ×ˢ (sets p.2 ∩ T)).card :=
        Finset.card_union_le _ _
    _ ≤ (∑ i : Fin m, ((sets i ∩ T).offDiag).card) +
        ∑ p ∈ Finset.univ.offDiag.filter (fun p : Fin m × Fin m => H.Adj p.1 p.2),
          ((sets p.1 ∩ T) ×ˢ (sets p.2 ∩ T)).card :=
        Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
    _ = (∑ i : Fin m, a i * (a i - 1)) +
        ∑ p ∈ Finset.univ.offDiag.filter (fun p : Fin m × Fin m => H.Adj p.1 p.2),
          a p.1 * a p.2 := by
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.offDiag_card, Nat.mul_sub_one]
        · refine Finset.sum_congr rfl fun p _ => Finset.card_product _ _

/-! ### Part 2: The MSV26 $s = 3$ Graph Construction `msvGraph` -/

/-- The color assigned to vertex `x : Fin n` by block `α : Fin m ⊕ Fin m`. -/
def colorAt {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3))
    (α : Fin m ⊕ Fin m) (x : Fin n) : Option (Fin 3) :=
  match α with
  | Sum.inl i => cA i (φA x)
  | Sum.inr i => cB i (φB x)

/-- The vertex support `vset α` of block `α` in `Fin n`. -/
def vset {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3))
    (α : Fin m ⊕ Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n => (colorAt φA φB cA cB α x).isSome

/-- Membership in `vset` in terms of `colorAt`. -/
theorem mem_vset_iff {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {α : Fin m ⊕ Fin m} {x : Fin n} :
    x ∈ vset φA φB cA cB α ↔ (colorAt φA φB cA cB α x).isSome := by
  simp [vset]

/-- Membership in an $A$-block `vset (Sum.inl i)`. -/
theorem mem_vset_inl {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {i : Fin m} {x : Fin n} :
    x ∈ vset φA φB cA cB (Sum.inl i) ↔ (cA i (φA x)).isSome :=
  mem_vset_iff

/-- Membership in a $B$-block `vset (Sum.inr i)`. -/
theorem mem_vset_inr {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {i : Fin m} {x : Fin n} :
    x ∈ vset φA φB cA cB (Sum.inr i) ↔ (cB i (φB x)).isSome :=
  mem_vset_iff

/-- Adjacency inside block `α`: `x` and `y` receive distinct `Fin 3` colors from block `α`. -/
def jAdj {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3))
    (α : Fin m ⊕ Fin m) (x y : Fin n) : Prop :=
  ∃ a b : Fin 3,
    colorAt φA φB cA cB α x = some a ∧
    colorAt φA φB cA cB α y = some b ∧
    a ≠ b

/-- Symmetry of `jAdj`. -/
theorem jAdj_symm {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {α : Fin m ⊕ Fin m} {x y : Fin n}
    (h : jAdj φA φB cA cB α x y) :
    jAdj φA φB cA cB α y x := by
  obtain ⟨a, b, ha, hb, hne⟩ := h
  exact ⟨b, a, hb, ha, hne.symm⟩

/-- `jAdj` is irreflexive. -/
theorem jAdj_ne {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {α : Fin m ⊕ Fin m} {x y : Fin n}
    (h : jAdj φA φB cA cB α x y) :
    x ≠ y := by
  rintro rfl
  obtain ⟨a, b, ha, hb, hne⟩ := h
  rw [ha] at hb
  exact hne (Option.some.inj hb)

/-- Left endpoint of `jAdj` lies in `vset`. -/
theorem jAdj_mem_vset_left {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {α : Fin m ⊕ Fin m} {x y : Fin n}
    (h : jAdj φA φB cA cB α x y) :
    x ∈ vset φA φB cA cB α := by
  obtain ⟨a, _, ha, _, _⟩ := h
  simp [vset, ha]

/-- Right endpoint of `jAdj` lies in `vset`. -/
theorem jAdj_mem_vset_right {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {α : Fin m ⊕ Fin m} {x y : Fin n}
    (h : jAdj φA φB cA cB α x y) :
    y ∈ vset φA φB cA cB α :=
  jAdj_mem_vset_left (jAdj_symm h)

/-- The raw union graph `G*` before edge deletions. -/
def Gstar {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) : SimpleGraph (Fin n) where
  Adj x y := ∃ α : Fin m ⊕ Fin m, jAdj φA φB cA cB α x y
  symm := ⟨fun _ _ => fun ⟨α, h⟩ => ⟨α, jAdj_symm h⟩⟩
  loopless := ⟨fun _ => fun ⟨_, h⟩ => jAdj_ne h rfl⟩

/-- Adjacency in `Gstar`. -/
theorem Gstar_adj {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n} :
    (Gstar φA φB cA cB).Adj x y ↔ ∃ α : Fin m ⊕ Fin m, jAdj φA φB cA cB α x y :=
  Iff.rfl

/-- First deletion predicate `D₁`: `(x, y)` lies in at least two distinct blocks `vset α`, `vset β`. -/
def inD1 {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) (x y : Fin n) : Prop :=
  ∃ α β : Fin m ⊕ Fin m, α ≠ β ∧
    x ∈ vset φA φB cA cB α ∧ y ∈ vset φA φB cA cB α ∧
    x ∈ vset φA φB cA cB β ∧ y ∈ vset φA φB cA cB β

/-- Symmetry of `inD1`. -/
theorem inD1_symm {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n}
    (h : inD1 φA φB cA cB x y) :
    inD1 φA φB cA cB y x := by
  obtain ⟨α, β, hne, hxα, hyα, hxβ, hyβ⟩ := h
  exact ⟨α, β, hne, hyα, hxα, hyβ, hxβ⟩

/-- The intermediate graph `G' = G* \ D₁`. -/
def Gprime {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) : SimpleGraph (Fin n) where
  Adj x y := (Gstar φA φB cA cB).Adj x y ∧ ¬ inD1 φA φB cA cB x y
  symm := ⟨fun _ _ h => ⟨(Gstar φA φB cA cB).symm.symm _ _ h.1, fun hd => h.2 (inD1_symm hd)⟩⟩
  loopless := ⟨fun _ h => (Gstar φA φB cA cB).loopless.irrefl _ h.1⟩

/-- Adjacency in `Gprime`. -/
theorem Gprime_adj {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n} :
    (Gprime φA φB cA cB).Adj x y ↔
      (Gstar φA φB cA cB).Adj x y ∧ ¬ inD1 φA φB cA cB x y :=
  Iff.rfl

/-- Observation 2.2: every edge of `G'` lies in a unique block `vset α`, and `jAdj α x y` holds
for that unique `α`. -/
theorem unique_idx_of_Gprime_adj {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n}
    (h : (Gprime φA φB cA cB).Adj x y) :
    ∃! α : Fin m ⊕ Fin m,
      x ∈ vset φA φB cA cB α ∧ y ∈ vset φA φB cA cB α := by
  obtain ⟨⟨α, hα⟩, hnotD1⟩ := h
  refine ⟨α, ⟨jAdj_mem_vset_left hα, jAdj_mem_vset_right hα⟩, ?_⟩
  intro β ⟨hxβ, hyβ⟩
  by_contra hne
  exact hnotD1 ⟨β, α, hne, hxβ, hyβ, jAdj_mem_vset_left hα, jAdj_mem_vset_right hα⟩

/-- The unique block index `α : Fin m ⊕ Fin m` containing an edge of `G'`. -/
noncomputable def edgeIdx {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n}
    (h : (Gprime φA φB cA cB).Adj x y) : Fin m ⊕ Fin m :=
  (unique_idx_of_Gprime_adj h).choose

/-- Both endpoints of a `G'`-edge belong to `vset (edgeIdx h)`. -/
theorem edgeIdx_mem_vset {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n}
    (h : (Gprime φA φB cA cB).Adj x y) :
    x ∈ vset φA φB cA cB (edgeIdx h) ∧ y ∈ vset φA φB cA cB (edgeIdx h) :=
  (unique_idx_of_Gprime_adj h).choose_spec.1

/-- Uniqueness of `edgeIdx`: any block containing both `x` and `y` equals `edgeIdx h`. -/
theorem edgeIdx_eq_of_mem {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n}
    (h : (Gprime φA φB cA cB).Adj x y) {β : Fin m ⊕ Fin m}
    (hx : x ∈ vset φA φB cA cB β) (hy : y ∈ vset φA φB cA cB β) :
    edgeIdx h = β :=
  ((unique_idx_of_Gprime_adj h).choose_spec.2 β ⟨hx, hy⟩).symm

/-- The unique block `edgeIdx h` witnesses `jAdj` for the `G'`-edge `(x, y)`. -/
theorem edgeIdx_jAdj {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n}
    (h : (Gprime φA φB cA cB).Adj x y) :
    jAdj φA φB cA cB (edgeIdx h) x y := by
  obtain ⟨α, hα⟩ := h.1
  have hEq : edgeIdx h = α :=
    edgeIdx_eq_of_mem h (jAdj_mem_vset_left hα) (jAdj_mem_vset_right hα)
  rwa [hEq]

/-- Predicate indicating `(x, y)` is covered by some $A$-block `vset (Sum.inl j)`. -/
def isAEdge {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) (x y : Fin n) : Prop :=
  ∃ j : Fin m, x ∈ vset φA φB cA cB (Sum.inl j) ∧ y ∈ vset φA φB cA cB (Sum.inl j)

/-- Predicate indicating `(x, y)` is covered by some $B$-block `vset (Sum.inr l)`. -/
def isBEdge {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) (x y : Fin n) : Prop :=
  ∃ l : Fin m, x ∈ vset φA φB cA cB (Sum.inr l) ∧ y ∈ vset φA φB cA cB (Sum.inr l)

/-- Symmetry of `isAEdge`. -/
theorem isAEdge_symm {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n}
    (h : isAEdge φA φB cA cB x y) :
    isAEdge φA φB cA cB y x :=
  let ⟨j, hx, hy⟩ := h; ⟨j, hy, hx⟩

/-- On an edge of `G'`, `isAEdge` holds iff `edgeIdx` is an $A$-block. -/
theorem isAEdge_iff_edgeIdx_isLeft {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n}
    (h : (Gprime φA φB cA cB).Adj x y) :
    isAEdge φA φB cA cB x y ↔ (edgeIdx h).isLeft := by
  constructor
  · rintro ⟨j, hx, hy⟩
    rw [edgeIdx_eq_of_mem h hx hy]
    rfl
  · intro hl
    cases hα : edgeIdx h with
    | inl j =>
      have hm := edgeIdx_mem_vset h
      rw [hα] at hm
      exact ⟨j, hm⟩
    | inr l =>
      rw [hα] at hl
      simp at hl

/-- On an edge of `G'`, `isBEdge` holds iff `edgeIdx` is a $B$-block. -/
theorem isBEdge_iff_edgeIdx_isRight {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n}
    (h : (Gprime φA φB cA cB).Adj x y) :
    isBEdge φA φB cA cB x y ↔ (edgeIdx h).isRight := by
  constructor
  · rintro ⟨l, hx, hy⟩
    rw [edgeIdx_eq_of_mem h hx hy]
    rfl
  · intro hr
    cases hα : edgeIdx h with
    | inl j =>
      rw [hα] at hr
      simp at hr
    | inr l =>
      have hm := edgeIdx_mem_vset h
      rw [hα] at hm
      exact ⟨l, hm⟩

/-- On an edge of `G'`, `isBEdge` is the negation of `isAEdge`. -/
theorem isBEdge_iff_not_isAEdge {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n}
    (h : (Gprime φA φB cA cB).Adj x y) :
    isBEdge φA φB cA cB x y ↔ ¬ isAEdge φA φB cA cB x y := by
  rw [isBEdge_iff_edgeIdx_isRight h, isAEdge_iff_edgeIdx_isLeft h]
  cases edgeIdx h <;> simp

/-- A "bad" triangle in `G'`: a 3-clique of `G'` not contained in any single block `vset α`. -/
def BadTri {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) (T : Finset (Fin n)) : Prop :=
  (Gprime φA φB cA cB).IsNClique 3 T ∧ ∀ α : Fin m ⊕ Fin m, ¬ (T ⊆ vset φA φB cA cB α)

open scoped Classical in
/-- Deterministic edge selection from a 3-vertex set `T`: picks the unique minority-color edge
if the triangle is mixed (1 $A$-edge + 2 $B$-edges or 2 $A$-edges + 1 $B$-edge), and picks
the edge between the two smallest vertices of `T` if monochromatic. Returns `none` if
`T.card ≠ 3`. -/
noncomputable def chosenEdge {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) (T : Finset (Fin n)) : Option (Sym2 (Fin n)) :=
  match T.sort (· ≤ ·) with
  | [a, b, c] =>
    let b1 := decide (isAEdge φA φB cA cB a b)
    let b2 := decide (isAEdge φA φB cA cB a c)
    let b3 := decide (isAEdge φA φB cA cB b c)
    if b2 == b3 then some s(a, b)
    else if b1 == b3 then some s(a, c)
    else some s(b, c)
  | _ => none

/-- Helper: any 3-element `Finset (Fin n)` sorts to `[a, b, c]` with `a < b < c` and
`T = {a, b, c}`. -/
theorem sort_eq_triple_of_card_three {n : ℕ} {T : Finset (Fin n)} (hcard : T.card = 3) :
    ∃ a b c : Fin n,
      T.sort (· ≤ ·) = [a, b, c] ∧ a < b ∧ b < c ∧ T = {a, b, c} := by
  have hlen : (T.sort (· ≤ ·)).length = 3 := by
    rw [Finset.length_sort, hcard]
  have hp : (T.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort T (· ≤ ·)
  have hnd : (T.sort (· ≤ ·)).Nodup := Finset.sort_nodup T (· ≤ ·)
  match hsort : T.sort (· ≤ ·) with
  | [a, b, c] =>
    rw [hsort] at hp hnd
    have hab_le : a ≤ b := (List.pairwise_cons.mp hp).1 b (by simp)
    have hbc_le : b ≤ c := (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1 c (by simp)
    have hab_ne : a ≠ b := (List.pairwise_cons.mp hnd).1 b (by simp)
    have hbc_ne : b ≠ c := (List.pairwise_cons.mp (List.pairwise_cons.mp hnd).2).1 c (by simp)
    refine ⟨a, b, c, rfl, lt_of_le_of_ne hab_le hab_ne, lt_of_le_of_ne hbc_le hbc_ne, ?_⟩
    ext x
    rw [← Finset.mem_sort (r := (· ≤ ·)), hsort]
    simp
  | [] => simp [hsort] at hlen
  | [_] => simp [hsort] at hlen
  | [_, _] => simp [hsort] at hlen
  | _ :: _ :: _ :: _ :: _ => simp [hsort] at hlen

/-- Every 3-element `Finset (Fin n)` has a chosen edge between two distinct vertices of `T`. -/
theorem chosenEdge_exists_of_card_three {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) {T : Finset (Fin n)} (hcard : T.card = 3) :
    ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ chosenEdge φA φB cA cB T = some s(x, y) := by
  obtain ⟨a, b, c, hsort, hab, hbc, hT⟩ := sort_eq_triple_of_card_three hcard
  have hac : a < c := lt_trans hab hbc
  unfold chosenEdge
  rw [hsort]
  dsimp only
  split_ifs
  · exact ⟨a, by simp [hT], b, by simp [hT], ne_of_lt hab, rfl⟩
  · exact ⟨a, by simp [hT], c, by simp [hT], ne_of_lt hac, rfl⟩
  · exact ⟨b, by simp [hT], c, by simp [hT], ne_of_lt hbc, rfl⟩

/-- Key minority-edge property of `chosenEdge`: if `T.card = 3` and `chosenEdge T = some s(x, y)`,
then `x, y` are distinct vertices of `T`, and the third vertex `z ∈ T` satisfies
`isAEdge x z ↔ isAEdge y z` (the two non-chosen edges of `T` have the same $A/B$ color). -/
theorem chosenEdge_spec {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {T : Finset (Fin n)} {x y : Fin n}
    (hcard : T.card = 3) (hch : chosenEdge φA φB cA cB T = some s(x, y)) :
    x ∈ T ∧ y ∈ T ∧ x ≠ y ∧
      ∃ z ∈ T, z ≠ x ∧ z ≠ y ∧ T = {x, y, z} ∧
        (isAEdge φA φB cA cB x z ↔ isAEdge φA φB cA cB y z) := by
  classical
  obtain ⟨a, b, c, hsort, hab, hbc, hT⟩ := sort_eq_triple_of_card_three hcard
  have hac : a < c := lt_trans hab hbc
  have hab' : a ≠ b := ne_of_lt hab
  have hbc' : b ≠ c := ne_of_lt hbc
  have hac' : a ≠ c := ne_of_lt hac
  unfold chosenEdge at hch
  rw [hsort] at hch
  dsimp only at hch
  split_ifs at hch with h23 h13
  · have hEq : s(a, b) = s(x, y) := Option.some.inj hch
    have hiff : isAEdge φA φB cA cB a c ↔ isAEdge φA φB cA cB b c := by
      have hbeq : decide (isAEdge φA φB cA cB a c) = decide (isAEdge φA φB cA cB b c) :=
        beq_iff_eq.mp h23
      constructor <;> intro h
      · exact of_decide_eq_true (hbeq ▸ decide_eq_true h)
      · exact of_decide_eq_true (hbeq.symm ▸ decide_eq_true h)
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by simp [hT], by simp [hT], hab', c, by simp [hT], hac'.symm, hbc'.symm, hT, hiff⟩
    · refine ⟨by simp [hT], by simp [hT], hab'.symm, c, by simp [hT], hbc'.symm, hac'.symm, ?_,
        hiff.symm⟩
      rw [hT]; ext u; simp; tauto
  · have hEq : s(a, c) = s(x, y) := Option.some.inj hch
    have hiff : isAEdge φA φB cA cB a b ↔ isAEdge φA φB cA cB c b := by
      have hbeq : decide (isAEdge φA φB cA cB a b) = decide (isAEdge φA φB cA cB b c) :=
        beq_iff_eq.mp h13
      constructor <;> intro h
      · exact isAEdge_symm (of_decide_eq_true (hbeq ▸ decide_eq_true h))
      · exact of_decide_eq_true (hbeq.symm ▸ decide_eq_true (isAEdge_symm h))
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by simp [hT], by simp [hT], hac', b, by simp [hT], hab'.symm, hbc', ?_, hiff⟩
      rw [hT]; ext u; simp; tauto
    · refine ⟨by simp [hT], by simp [hT], hac'.symm, b, by simp [hT], hbc', hab'.symm, ?_,
        hiff.symm⟩
      rw [hT]; ext u; simp; tauto
  · have hEq : s(b, c) = s(x, y) := Option.some.inj hch
    have h12 : decide (isAEdge φA φB cA cB a b) = decide (isAEdge φA φB cA cB a c) := by
      revert h23 h13
      cases decide (isAEdge φA φB cA cB a b) <;>
      cases decide (isAEdge φA φB cA cB a c) <;>
      cases decide (isAEdge φA φB cA cB b c) <;> simp
    have hiff : isAEdge φA φB cA cB b a ↔ isAEdge φA φB cA cB c a := by
      constructor <;> intro h
      · exact isAEdge_symm (of_decide_eq_true (h12 ▸ decide_eq_true (isAEdge_symm h)))
      · exact isAEdge_symm (of_decide_eq_true (h12.symm ▸ decide_eq_true (isAEdge_symm h)))
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by simp [hT], by simp [hT], hbc', a, by simp [hT], hab', hac', ?_, hiff⟩
      rw [hT]; ext u; simp; tauto
    · refine ⟨by simp [hT], by simp [hT], hbc'.symm, a, by simp [hT], hac', hab', ?_, hiff.symm⟩
      rw [hT]; ext u; simp; tauto

/-- Second deletion predicate `D₂`: `s(x, y)` is the chosen edge of some bad triangle `T` in `G'`. -/
def inD2 {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) (x y : Fin n) : Prop :=
  ∃ T : Finset (Fin n), BadTri φA φB cA cB T ∧ chosenEdge φA φB cA cB T = some s(x, y)

/-- Symmetry of `inD2`. -/
theorem inD2_symm {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n}
    (h : inD2 φA φB cA cB x y) :
    inD2 φA φB cA cB y x := by
  obtain ⟨T, hBad, hch⟩ := h
  exact ⟨T, hBad, by simpa [Sym2.eq_swap] using hch⟩

/-- The final $K_4$-free MSV26 graph `G = G' \ D₂`. -/
def msvGraph {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) : SimpleGraph (Fin n) where
  Adj x y := (Gprime φA φB cA cB).Adj x y ∧ ¬ inD2 φA φB cA cB x y
  symm := ⟨fun _ _ h => ⟨(Gprime φA φB cA cB).symm.symm _ _ h.1, fun hd => h.2 (inD2_symm hd)⟩⟩
  loopless := ⟨fun _ h => (Gprime φA φB cA cB).loopless.irrefl _ h.1⟩

/-- Adjacency in `msvGraph`. -/
theorem msvGraph_adj {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n} :
    (msvGraph φA φB cA cB).Adj x y ↔
      (Gprime φA φB cA cB).Adj x y ∧ ¬ inD2 φA φB cA cB x y :=
  Iff.rfl

/-- Lemma 2.3: the graph `msvGraph` is deterministically $K_4$-free. -/
theorem msvGraph_cliqueFree_four {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) :
    (msvGraph φA φB cA cB).CliqueFree 4 := by
  intro K hK
  obtain ⟨hK_clique, hK_card⟩ := hK
  -- Every 3-subset T ⊆ K is a triangle in G' and not a bad triangle, hence lies in some vset α.
  have hTri : ∀ T : Finset (Fin n), T ⊆ K → T.card = 3 →
      ∃ α : Fin m ⊕ Fin m, T ⊆ vset φA φB cA cB α := by
    intro T hTK hTcard
    by_contra hno
    push Not at hno
    have hTclique : (Gprime φA φB cA cB).IsNClique 3 T := by
      refine ⟨?_, hTcard⟩
      intro x hx y hy hne
      exact (hK_clique (hTK hx) (hTK hy) hne).1
    have hBad : BadTri φA φB cA cB T := ⟨hTclique, hno⟩
    obtain ⟨x, hxT, y, hyT, hne, hch⟩ := chosenEdge_exists_of_card_three φA φB cA cB hTcard
    exact (hK_clique (hTK hxT) (hTK hyT) hne).2 ⟨T, hBad, hch⟩
  -- Extract two distinct vertices v3, v2 ∈ K, and two distinct vertices v0, v1 ∈ K \ {v2, v3}.
  have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v3, hv3K⟩ := hKne
  set T1 := K.erase v3
  have hT1_sub : T1 ⊆ K := Finset.erase_subset v3 K
  have hT1_card : T1.card = 3 := by
    rw [Finset.card_erase_of_mem hv3K, hK_card]
  obtain ⟨v2, hv2T1⟩ := Finset.card_pos.mp (by omega : 0 < T1.card)
  have hv2K : v2 ∈ K := hT1_sub hv2T1
  have hv23 : v2 ≠ v3 := (Finset.mem_erase.mp hv2T1).1
  set T2 := K.erase v2
  have hT2_sub : T2 ⊆ K := Finset.erase_subset v2 K
  have hT2_card : T2.card = 3 := by
    rw [Finset.card_erase_of_mem hv2K, hK_card]
  set R := T1.erase v2
  have hR_card : R.card = 2 := by
    rw [Finset.card_erase_of_mem hv2T1, hT1_card]
  obtain ⟨v0, hv0R⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
  obtain ⟨v1, hv1R'⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hv0R, hR_card]; decide : 0 < (R.erase v0).card)
  have hv10 : v1 ≠ v0 := (Finset.mem_erase.mp hv1R').1
  have hv1R : v1 ∈ R := Finset.mem_of_mem_erase hv1R'
  have hv0_T1 : v0 ∈ T1 := Finset.mem_of_mem_erase hv0R
  have hv1_T1 : v1 ∈ T1 := Finset.mem_of_mem_erase hv1R
  have hv0_T2 : v0 ∈ T2 := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv0R).1, hT1_sub hv0_T1⟩
  have hv1_T2 : v1 ∈ T2 := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv1R).1, hT1_sub hv1_T1⟩
  -- T1 and T2 each lie in a single block, and they share the G'-edge (v0, v1), so α1 = α2.
  obtain ⟨α1, hα1⟩ := hTri T1 hT1_sub hT1_card
  obtain ⟨α2, hα2⟩ := hTri T2 hT2_sub hT2_card
  have hadj01 : (Gprime φA φB cA cB).Adj v0 v1 :=
    (hK_clique (hT1_sub hv0_T1) (hT1_sub hv1_T1) hv10.symm).1
  have hα_eq : α1 = α2 := by
    have h1 := edgeIdx_eq_of_mem hadj01 (hα1 hv0_T1) (hα1 hv1_T1)
    have h2 := edgeIdx_eq_of_mem hadj01 (hα2 hv0_T2) (hα2 hv1_T2)
    exact h1.symm.trans h2
  subst hα_eq
  -- Hence all 4 vertices of K lie in vset α1.
  have hK_vset : K ⊆ vset φA φB cA cB α1 := by
    intro x hxK
    by_cases hx3 : x = v3
    · subst hx3
      exact hα2 (Finset.mem_erase.mpr ⟨hv23.symm, hv3K⟩)
    · exact hα1 (Finset.mem_erase.mpr ⟨hx3, hxK⟩)
  -- Define the proper 3-coloring map K → Fin 3 induced by colorAt α1.
  let col : K → Fin 3 := fun x =>
    (colorAt φA φB cA cB α1 x.1).get (mem_vset_iff.mp (hK_vset x.2))
  have hcol_inj : Function.Injective col := by
    intro x y hxy
    by_contra hne
    have hneVal : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    have hadj : (Gprime φA φB cA cB).Adj x.1 y.1 := (hK_clique x.2 y.2 hneVal).1
    have hj : jAdj φA φB cA cB α1 x.1 y.1 := by
      have hIdx := edgeIdx_eq_of_mem hadj (hK_vset x.2) (hK_vset y.2)
      have hj' := edgeIdx_jAdj hadj
      rwa [hIdx] at hj'
    obtain ⟨a, b, ha, hb, hab⟩ := hj
    have hca : col x = a := by simp [col, ha]
    have hcb : col y = b := by simp [col, hb]
    exact hab (hca.symm.trans (hxy.trans hcb))
  have hle : Fintype.card K ≤ Fintype.card (Fin 3) := Fintype.card_le_of_injective col hcol_inj
  simp [hK_card] at hle

/-- Claim 4.2 (A-side): Deterministic deletion-closure witness for an $A$-edge in block `j`
that is deleted in `msvGraph`. -/
theorem deleted_A_edge_witness {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {j : Fin m} {x y : Fin n}
    (hj : jAdj φA φB cA cB (Sum.inl j) x y)
    (hdel : ¬ (msvGraph φA φB cA cB).Adj x y) :
    (∃ l : Fin m, x ∈ vset φA φB cA cB (Sum.inr l) ∧ y ∈ vset φA φB cA cB (Sum.inr l)) ∨
    (∃ j' : Fin m, j' ≠ j ∧
      x ∈ vset φA φB cA cB (Sum.inl j') ∧ y ∈ vset φA φB cA cB (Sum.inl j')) ∨
    (∃ l1 l2 : Fin m, ∃ z : Fin n,
      x ∈ vset φA φB cA cB (Sum.inr l1) ∧ z ∈ vset φA φB cA cB (Sum.inr l1) ∧
      z ∈ vset φA φB cA cB (Sum.inr l2) ∧ y ∈ vset φA φB cA cB (Sum.inr l2)) ∨
    (∃ j1 j2 : Fin m, j1 ≠ j ∧ j2 ≠ j ∧ j1 ≠ j2 ∧ ∃ z : Fin n,
      x ∈ vset φA φB cA cB (Sum.inl j1) ∧ z ∈ vset φA φB cA cB (Sum.inl j1) ∧
      z ∈ vset φA φB cA cB (Sum.inl j2) ∧ y ∈ vset φA φB cA cB (Sum.inl j2)) := by
  have hx_j : x ∈ vset φA φB cA cB (Sum.inl j) := jAdj_mem_vset_left hj
  have hy_j : y ∈ vset φA φB cA cB (Sum.inl j) := jAdj_mem_vset_right hj
  have hGstar : (Gstar φA φB cA cB).Adj x y := ⟨Sum.inl j, hj⟩
  by_cases hD1 : inD1 φA φB cA cB x y
  · obtain ⟨α, β, hαβ, hxα, hyα, hxβ, hyβ⟩ := hD1
    -- At least one of α, β is distinct from Sum.inl j.
    have hother : ∃ γ : Fin m ⊕ Fin m, γ ≠ Sum.inl j ∧
        x ∈ vset φA φB cA cB γ ∧ y ∈ vset φA φB cA cB γ := by
      by_cases hα : α = Sum.inl j
      · exact ⟨β, fun hβ => hαβ (hα.trans hβ.symm), hxβ, hyβ⟩
      · exact ⟨α, hα, hxα, hyα⟩
    obtain ⟨γ, hγne, hxγ, hyγ⟩ := hother
    cases γ with
    | inr l =>
      exact Or.inl ⟨l, hxγ, hyγ⟩
    | inl j' =>
      exact Or.inr (Or.inl ⟨j', fun h => hγne (congrArg Sum.inl h), hxγ, hyγ⟩)
  · have hGp : (Gprime φA φB cA cB).Adj x y := ⟨hGstar, hD1⟩
    have hD2 : inD2 φA φB cA cB x y := by
      by_contra hnotD2
      exact hdel ⟨hGp, hnotD2⟩
    obtain ⟨T, ⟨⟨hTclique, hTcard⟩, hTnotSub⟩, hch⟩ := hD2
    obtain ⟨hxT, hyT, _, z, hzT, hzx, hzy, hTeq, hcolor⟩ := chosenEdge_spec hTcard hch
    have hxz : (Gprime φA φB cA cB).Adj x z := hTclique hxT hzT hzx.symm
    have hyz : (Gprime φA φB cA cB).Adj y z := hTclique hyT hzT hzy.symm
    by_cases hA : isAEdge φA φB cA cB x z
    · -- Both (x, z) and (y, z) are A-edges.
      have hA_yz : isAEdge φA φB cA cB y z := hcolor.mp hA
      obtain ⟨j1, hxj1, hzj1⟩ := hA
      obtain ⟨j2, hyj2, hzj2⟩ := hA_yz
      have hj1_ne_j : j1 ≠ j := by
        intro hEq
        subst hEq
        apply hTnotSub (Sum.inl j1)
        intro u hu
        rw [hTeq] at hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact hx_j
        · rcases Finset.mem_insert.mp hu with rfl | hu
          · exact hy_j
          · rw [Finset.mem_singleton.mp hu]; exact hzj1
      have hj2_ne_j : j2 ≠ j := by
        intro hEq
        subst hEq
        apply hTnotSub (Sum.inl j2)
        intro u hu
        rw [hTeq] at hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact hx_j
        · rcases Finset.mem_insert.mp hu with rfl | hu
          · exact hy_j
          · rw [Finset.mem_singleton.mp hu]; exact hzj2
      have hj1_ne_j2 : j1 ≠ j2 := by
        intro hEq
        subst hEq
        apply hTnotSub (Sum.inl j1)
        intro u hu
        rw [hTeq] at hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact hxj1
        · rcases Finset.mem_insert.mp hu with rfl | hu
          · exact hyj2
          · rw [Finset.mem_singleton.mp hu]; exact hzj1
      exact Or.inr (Or.inr (Or.inr
        ⟨j1, j2, hj1_ne_j, hj2_ne_j, hj1_ne_j2, z, hxj1, hzj1, hzj2, hyj2⟩))
    · -- Both (x, z) and (y, z) are B-edges.
      have hB_xz : isBEdge φA φB cA cB x z := (isBEdge_iff_not_isAEdge hxz).mpr hA
      have hB_yz : isBEdge φA φB cA cB y z :=
        (isBEdge_iff_not_isAEdge hyz).mpr (fun h => hA (hcolor.mpr h))
      obtain ⟨l1, hxl1, hzl1⟩ := hB_xz
      obtain ⟨l2, hyl2, hzl2⟩ := hB_yz
      exact Or.inr (Or.inr (Or.inl ⟨l1, l2, z, hxl1, hzl1, hzl2, hyl2⟩))

end Upper
end

/-! ### Upstream module `Erdos620/ProbBase.lean` -/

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
# Finite Probability Infrastructure for Erdős Problem 620 (Upper Bound)

Elementary, measure-theory-free finite probability bounds used in the upper-bound construction
for Erdős Problem 620, including:

1. Combinatorial and real inequalities (`choose_le_mul_div_pow`, `one_sub_le_exp_neg`,
   `binom_upper_tail_le`, `exists_of_weighted_prob_lt_one`) and exact moment/variance
   identities for independent Bernoulli weights (`bernWeight`).
2. Product weights on i.i.d. `Option (Fin 3)` colorings (`optWeight`, `rowWeight`, `matWeight`),
   marginal subset probabilities, single-row triangle-miss bounds, and Lemma 4.1
   (`prob_QA_small_le`).
3. Uniform function counting bounds for max bucket size (Lemma 3.2b), projection coverage
   (Observation 3.2), and existence of good map pairs (`exists_good_maps`).
-/

namespace Upper

/-! ### 1. Elementary Combinatorial & Real Bounds -/

/-- Upper bound on binomial coefficients: $\binom{n}{k} \le (e n / k)^k$ for $k \ge 1$. -/
theorem choose_le_mul_div_pow (n k : ℕ) (hk : 1 ≤ k) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * n / k) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hexp_pos : (0 : ℝ) < (Real.exp 1) ^ k := pow_pos (Real.exp_pos 1) k
  have h1 : (n.choose k : ℝ) * (k.factorial : ℝ) ≤ (n : ℝ) ^ k := by
    have hnat : k.factorial * n.choose k ≤ n ^ k := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n k
    have hreal : ((k.factorial * n.choose k : ℕ) : ℝ) ≤ ((n ^ k : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hreal
    linarith
  have h2 : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1) ^ k := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ)) (k + 1)
    have hterm : (k : ℝ) ^ k / (k.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) := by
      exact Finset.single_le_sum (f := fun i => (k : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ => div_nonneg (pow_nonneg (le_of_lt hk_pos) i) (by positivity))
        (Finset.mem_range.mpr (Nat.lt_succ_self k))
    have hexp_eq : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
      rw [← Real.exp_nat_mul, mul_one]
    linarith
  have h3 : (k : ℝ) ^ k ≤ (Real.exp 1) ^ k * (k.factorial : ℝ) := by
    rwa [div_le_iff₀ hfact_pos] at h2
  rw [div_pow, mul_pow, le_div_iff₀ (pow_pos hk_pos k)]
  have h4 : (n.choose k : ℝ) * (k : ℝ) ^ k ≤
      (n.choose k : ℝ) * ((Real.exp 1) ^ k * (k.factorial : ℝ)) :=
    mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
  have h5 : (n.choose k : ℝ) * ((Real.exp 1) ^ k * (k.factorial : ℝ)) =
      (Real.exp 1) ^ k * ((n.choose k : ℝ) * (k.factorial : ℝ)) := by ring
  have h6 : (Real.exp 1) ^ k * ((n.choose k : ℝ) * (k.factorial : ℝ)) ≤
      (Real.exp 1) ^ k * (n : ℝ) ^ k :=
    mul_le_mul_of_nonneg_left h1 (le_of_lt hexp_pos)
  linarith

/-- Elementary exponential bound $1 - x \le e^{-x}$. -/
theorem one_sub_le_exp_neg (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  have h := Real.add_one_le_exp (-x)
  linarith

/-- Elementary upper-tail bound for a binomial sum:
$\sum_{j=h}^m \binom{m}{j} q^j (1-q)^{m-j} \le 2^m q^h$ for $q \in [0, 1]$. -/
theorem binom_upper_tail_le (m h : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∑ j ∈ Finset.Icc h m, (m.choose j : ℝ) * q ^ j * (1 - q) ^ (m - j) ≤
      (2 : ℝ) ^ m * q ^ h := by
  have h1mq0 : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have h1mq1 : 1 - q ≤ 1 := by linarith
  calc
    ∑ j ∈ Finset.Icc h m, (m.choose j : ℝ) * q ^ j * (1 - q) ^ (m - j)
      ≤ ∑ j ∈ Finset.Icc h m, (m.choose j : ℝ) * q ^ h := by
        apply Finset.sum_le_sum
        intro j hj
        have hle : h ≤ j := (Finset.mem_Icc.mp hj).1
        have hpow1 : (1 - q) ^ (m - j) ≤ 1 := pow_le_one₀ h1mq0 h1mq1
        have hpow2 : q ^ j ≤ q ^ h := pow_le_pow_of_le_one hq0 hq1 hle
        have hmul : (m.choose j : ℝ) * q ^ j * (1 - q) ^ (m - j) ≤
            (m.choose j : ℝ) * q ^ j * 1 :=
          mul_le_mul_of_nonneg_left hpow1 (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 j))
        have hmul2 : (m.choose j : ℝ) * q ^ j ≤ (m.choose j : ℝ) * q ^ h :=
          mul_le_mul_of_nonneg_left hpow2 (Nat.cast_nonneg _)
        linarith
    _ = (∑ j ∈ Finset.Icc h m, (m.choose j : ℝ)) * q ^ h := by
        rw [Finset.sum_mul]
    _ ≤ (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ)) * q ^ h := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hq0 h)
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
        · intro j _ _
          exact Nat.cast_nonneg _
    _ = (2 : ℝ) ^ m * q ^ h := by
        have hsum : ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) = (2 : ℝ) ^ m := by
          exact_mod_cast Nat.sum_range_choose m
        rw [hsum]

/-- Probabilistic method extraction: if a normalized weight on a finite space puts mass $< 1$ on
`¬ P`, then some outcome satisfies `P`. -/
theorem exists_of_weighted_prob_lt_one {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (_hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (P : Ω → Prop) [DecidablePred P]
    (hlt : ∑ ω ∈ Finset.univ.filter (fun ω => ¬ P ω), w ω < 1) :
    ∃ ω, P ω := by
  by_contra h
  push Not at h
  have hfilt : Finset.univ.filter (fun ω => ¬ P ω) = Finset.univ := by
    ext ω
    simp [h ω]
  rw [hfilt, hsum] at hlt
  exact lt_irrefl 1 hlt

/-- Independent Bernoulli product weight of a subset `T : Finset ι` under marginal
probabilities `q : ι → ℝ`. -/
noncomputable def bernWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ)
    (T : Finset ι) : ℝ :=
  (∏ i ∈ T, q i) * (∏ i ∈ Finset.univ \ T, (1 - q i))

/-- `bernWeight q T` is nonnegative when every `q i ∈ [0, 1]`. -/
theorem bernWeight_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (T : Finset ι) :
    0 ≤ bernWeight q T := by
  unfold bernWeight
  exact mul_nonneg
    (Finset.prod_nonneg fun i _ => (hq i).1)
    (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hq i).2)

/-- Marginal probability that an independent Bernoulli subset contains a given set `A`. -/
theorem sum_bernWeight_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (A : Finset ι) :
    ∑ T : Finset ι, (if A ⊆ T then bernWeight q T else 0) = ∏ i ∈ A, q i := by
  let S : Finset ι := Finset.univ \ A
  have hprod : ∏ i ∈ S, (q i + (1 - q i)) =
      ∑ U ∈ S.powerset, (∏ i ∈ U, q i) * (∏ i ∈ S \ U, (1 - q i)) :=
    Finset.prod_add q (fun i => 1 - q i) S
  have hS1 : ∏ i ∈ S, (q i + (1 - q i)) = 1 := by
    refine Finset.prod_eq_one fun i _ => by ring
  rw [hS1] at hprod
  have hbij : ∑ T : Finset ι, (if A ⊆ T then bernWeight q T else 0) =
      ∑ U ∈ S.powerset, bernWeight q (A ∪ U) := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_nbij (fun U => A ∪ U) ?_ ?_ ?_ ?_
    · intro U _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Finset.subset_union_left
    · intro U₁ hU₁ U₂ hU₂ heq
      dsimp only at heq
      have hdisj₁ : Disjoint A U₁ :=
        Disjoint.mono_right (Finset.mem_powerset.mp hU₁) Finset.disjoint_sdiff
      have hdisj₂ : Disjoint A U₂ :=
        Disjoint.mono_right (Finset.mem_powerset.mp hU₂) Finset.disjoint_sdiff
      ext x
      constructor
      · intro hx
        have hx' : x ∈ A ∪ U₂ := heq ▸ Finset.mem_union_right A hx
        rcases Finset.mem_union.mp hx' with hxA | hxU₂
        · exact absurd hx (Finset.disjoint_left.mp hdisj₁ hxA)
        · exact hxU₂
      · intro hx
        have hx' : x ∈ A ∪ U₁ := heq.symm ▸ Finset.mem_union_right A hx
        rcases Finset.mem_union.mp hx' with hxA | hxU₁
        · exact absurd hx (Finset.disjoint_left.mp hdisj₂ hxA)
        · exact hxU₁
    · intro T hT
      have hAT : A ⊆ T := (Finset.mem_filter.mp hT).2
      refine ⟨T \ A, Finset.mem_powerset.mpr ?_, ?_⟩
      · intro x hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
      · exact Finset.union_sdiff_of_subset hAT
    · intro _ _
      rfl
  rw [hbij]
  have hterm : ∀ U ∈ S.powerset,
      bernWeight q (A ∪ U) =
        (∏ i ∈ A, q i) * ((∏ i ∈ U, q i) * (∏ i ∈ S \ U, (1 - q i))) := by
    intro U hU
    have hdisj : Disjoint A U :=
      Disjoint.mono_right (Finset.mem_powerset.mp hU) Finset.disjoint_sdiff
    have hsdiff : Finset.univ \ (A ∪ U) = S \ U := by
      ext x
      simp [S, Finset.mem_sdiff, Finset.mem_union, not_or]
    unfold bernWeight
    rw [Finset.prod_union hdisj, hsdiff, mul_assoc]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hprod, mul_one]

/-- The independent Bernoulli weights sum to `1`. -/
theorem sum_bernWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) :
    ∑ T : Finset ι, bernWeight q T = 1 := by
  have h := sum_bernWeight_subset q (∅ : Finset ι)
  simpa using h

/-- Marginal probability that `i ∈ T` under `bernWeight q`. -/
theorem sum_bernWeight_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (i : ι) :
    ∑ T : Finset ι, (if i ∈ T then bernWeight q T else 0) = q i := by
  have h := sum_bernWeight_subset q ({i} : Finset ι)
  simpa [Finset.singleton_subset_iff] using h

/-- Joint probability that `i ∈ T ∧ j ∈ T` for `i ≠ j` under `bernWeight q`. -/
theorem sum_bernWeight_mem_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (i j : ι) (hij : i ≠ j) :
    ∑ T : Finset ι, (if i ∈ T ∧ j ∈ T then bernWeight q T else 0) = q i * q j := by
  have h := sum_bernWeight_subset q ({i, j} : Finset ι)
  have hsub : ∀ T : Finset ι, ({i, j} : Finset ι) ⊆ T ↔ i ∈ T ∧ j ∈ T := by
    intro T
    simp [Finset.insert_subset_iff]
  simpa [hsub, Finset.prod_pair hij] using h

/-- Expected cardinality of `T` under `bernWeight q`. -/
theorem sum_bernWeight_card {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) :
    ∑ T : Finset ι, bernWeight q T * (T.card : ℝ) = ∑ i : ι, q i := by
  have hcard : ∀ T : Finset ι,
      bernWeight q T * (T.card : ℝ) = ∑ i : ι, (if i ∈ T then bernWeight q T else 0) := by
    intro T
    have hc : (T.card : ℝ) = ∑ i : ι, (if i ∈ T then (1 : ℝ) else 0) := by
      simp
    rw [hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  simp_rw [hcard]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => sum_bernWeight_mem q i

/-- Variance identity for `T.card` under `bernWeight q`. -/
theorem sum_bernWeight_card_sub_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) :
    ∑ T : Finset ι, bernWeight q T * ((T.card : ℝ) - ∑ i : ι, q i) ^ 2 =
      ∑ i : ι, q i * (1 - q i) := by
  set μ : ℝ := ∑ i : ι, q i
  have hsq : ∑ T : Finset ι, bernWeight q T * (T.card : ℝ) ^ 2 =
      ∑ i : ι, ∑ j : ι, (if i = j then q i else q i * q j) := by
    have hterm : ∀ T : Finset ι,
        bernWeight q T * (T.card : ℝ) ^ 2 =
          ∑ i : ι, ∑ j : ι, (if i ∈ T ∧ j ∈ T then bernWeight q T else 0) := by
      intro T
      have hc : (T.card : ℝ) = ∑ i : ι, (if i ∈ T then (1 : ℝ) else 0) := by
        simp
      rw [sq, hc, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> simp [hi, hj]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      simpa using sum_bernWeight_mem q i
    · simp only [hij, ↓reduceIte]
      exact sum_bernWeight_mem_pair q i j hij
  have hpair_sum :
      ∑ i : ι, ∑ j : ι, (if i = j then q i else q i * q j) =
        (∑ i : ι, q i * (1 - q i)) + μ ^ 2 := by
    have hμsq : μ ^ 2 = ∑ i : ι, ∑ j : ι, q i * q j := by
      rw [sq, Finset.sum_mul_sum]
    rw [hμsq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsplit : ∑ j : ι, (if i = j then q i else q i * q j) =
        q i - q i * q i + ∑ j : ι, q i * q j := by
      have hterm : ∀ j : ι, (if i = j then q i else q i * q j) =
          q i * q j + (if i = j then q i - q i * q i else 0) := by
        intro j
        split_ifs with h
        · subst h; ring
        · ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
    rw [hsplit]
    ring
  have hexpand : ∀ T : Finset ι,
      bernWeight q T * ((T.card : ℝ) - μ) ^ 2 =
        bernWeight q T * (T.card : ℝ) ^ 2 - 2 * μ * (bernWeight q T * (T.card : ℝ)) +
          μ ^ 2 * bernWeight q T := by
    intro T; ring
  simp_rw [hexpand]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hsq, hpair_sum, sum_bernWeight_card, sum_bernWeight]
  ring

/-! ### 2. Product Weight on i.i.d. `Option (Fin 3)` Colorings -/

/-- Single-coordinate probability weight on `Option (Fin 3)`: `none` has weight `1 - p`,
and each of the 3 colors `some a` has weight `p / 3`. -/
noncomputable def optWeight (p : ℝ) : Option (Fin 3) → ℝ
  | none => 1 - p
  | some _ => p / 3

/-- Product weight on a single coloring row `Fin N → Option (Fin 3)`. -/
noncomputable def rowWeight (p : ℝ) {N : ℕ} (c : Fin N → Option (Fin 3)) : ℝ :=
  ∏ u : Fin N, optWeight p (c u)

/-- Product weight on an `m × N` coloring matrix `Fin m → Fin N → Option (Fin 3)`. -/
noncomputable def matWeight (p : ℝ) {m N : ℕ} (c : Fin m → Fin N → Option (Fin 3)) : ℝ :=
  ∏ i : Fin m, rowWeight p (c i)

/-- `optWeight p x` is nonnegative for `p ∈ [0, 1]`. -/
theorem optWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Option (Fin 3)) :
    0 ≤ optWeight p x := by
  cases x with
  | none => exact sub_nonneg.mpr hp1
  | some _ => exact div_nonneg hp0 (by norm_num)

/-- `optWeight p` sums to `1`. -/
theorem sum_optWeight (p : ℝ) : ∑ x : Option (Fin 3), optWeight p x = 1 := by
  rw [Fintype.sum_option, Fin.sum_univ_three]
  simp only [optWeight]
  ring

/-- `rowWeight p c` is nonnegative for `p ∈ [0, 1]`. -/
theorem rowWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {N : ℕ}
    (c : Fin N → Option (Fin 3)) : 0 ≤ rowWeight p c :=
  Finset.prod_nonneg fun u _ => optWeight_nonneg hp0 hp1 (c u)

/-- `rowWeight p` sums to `1`. -/
theorem sum_rowWeight (p : ℝ) (N : ℕ) :
    ∑ c : Fin N → Option (Fin 3), rowWeight p c = 1 := by
  unfold rowWeight
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun _ _ => sum_optWeight p

/-- `matWeight p c` is nonnegative for `p ∈ [0, 1]`. -/
theorem matWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {m N : ℕ}
    (c : Fin m → Fin N → Option (Fin 3)) : 0 ≤ matWeight p c :=
  Finset.prod_nonneg fun i _ => rowWeight_nonneg hp0 hp1 (c i)

/-- `matWeight p` sums to `1`. -/
theorem sum_matWeight (p : ℝ) (m N : ℕ) :
    ∑ c : Fin m → Fin N → Option (Fin 3), matWeight p c = 1 := by
  unfold matWeight
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun _ _ => sum_rowWeight p N

/-- Predicate that coloring row `c` displays all three colors on `T`. -/
def hasTriOn {N : ℕ} (c : Fin N → Option (Fin 3)) (T : Finset (Fin N)) : Prop :=
  ∀ a : Fin 3, ∃ u ∈ T, c u = some a

instance instDecidableHasTriOn {N : ℕ} (c : Fin N → Option (Fin 3)) (T : Finset (Fin N)) :
    Decidable (hasTriOn c T) := by
  unfold hasTriOn
  infer_instance

/-- Exact probability that a random row omits a fixed color `a : Fin 3` on `T`. -/
theorem sum_rowWeight_avoid_color (p : ℝ) {N : ℕ} (T : Finset (Fin N)) (a : Fin 3) :
    ∑ c : Fin N → Option (Fin 3),
      (if ∀ u ∈ T, c u ≠ some a then rowWeight p c else 0) = (1 - p / 3) ^ T.card := by
  let f : Fin N → Option (Fin 3) → ℝ := fun u x =>
    if u ∈ T then (if x ≠ some a then optWeight p x else 0) else optWeight p x
  have hfactor : ∀ c : Fin N → Option (Fin 3),
      (if ∀ u ∈ T, c u ≠ some a then rowWeight p c else 0) = ∏ u : Fin N, f u (c u) := by
    intro c
    split_ifs with h
    · unfold rowWeight
      refine Finset.prod_congr rfl fun u _ => ?_
      by_cases hu : u ∈ T
      · simp [f, hu, h u hu]
      · simp [f, hu]
    · push Not at h
      rcases h with ⟨u, hu, heq⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
      simp [f, hu, heq]
  simp_rw [hfactor]
  rw [← Fintype.prod_sum]
  have hcol : ∀ u : Fin N, ∑ x : Option (Fin 3), f u x = if u ∈ T then 1 - p / 3 else 1 := by
    intro u
    by_cases hu : u ∈ T
    · simp only [f, hu, ↓reduceIte]
      have hsplit : (∑ x : Option (Fin 3), (if x ≠ some a then optWeight p x else 0)) +
          optWeight p (some a) = ∑ x : Option (Fin 3), optWeight p x := by
        have hdecomp : ∀ x : Option (Fin 3),
            optWeight p x = (if x ≠ some a then optWeight p x else 0) +
              (if x = some a then optWeight p x else 0) := by
          intro x; split_ifs <;> simp_all
        conv_rhs => rw [Finset.sum_congr rfl fun x _ => hdecomp x, Finset.sum_add_distrib]
        simp [Finset.sum_ite_eq']
      have hval : optWeight p (some a) = p / 3 := rfl
      rw [sum_optWeight, hval] at hsplit
      linarith
    · simp only [f, hu, ↓reduceIte]
      exact sum_optWeight p
  simp_rw [hcol]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hfilt : Finset.univ.filter (fun u : Fin N => u ∈ T) = T := by
    ext u; simp
  rw [hfilt]

/-- Single-row triangle-miss probability bound:
$\mathbb{P}[\neg\mathrm{hasTriOn}(c, T)] \le 3 (1 - p/3)^{|T|}$. -/
theorem sum_rowWeight_no_triangle_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {N : ℕ} (T : Finset (Fin N)) :
    ∑ c : Fin N → Option (Fin 3),
      (if ¬ hasTriOn c T then rowWeight p c else 0) ≤ 3 * (1 - p / 3) ^ T.card := by
  calc
    ∑ c : Fin N → Option (Fin 3), (if ¬ hasTriOn c T then rowWeight p c else 0)
      ≤ ∑ c : Fin N → Option (Fin 3),
          ∑ a : Fin 3, (if ∀ u ∈ T, c u ≠ some a then rowWeight p c else 0) := by
        apply Finset.sum_le_sum
        intro c _
        have hnn : 0 ≤ rowWeight p c := rowWeight_nonneg hp0 hp1 c
        by_cases htri : hasTriOn c T
        · simp only [htri, not_true_eq_false, ↓reduceIte]
          exact Finset.sum_nonneg fun a _ => by split_ifs <;> linarith
        · simp only [htri, not_false_eq_true, ↓reduceIte]
          have hex : ∃ a : Fin 3, ∀ u ∈ T, c u ≠ some a := by
            unfold hasTriOn at htri
            push Not at htri
            exact htri
          rcases hex with ⟨a₀, ha₀⟩
          calc
            rowWeight p c
              = (if ∀ u ∈ T, c u ≠ some a₀ then rowWeight p c else 0) := (ite_eq_left ha₀).symm
            _ ≤ ∑ a : Fin 3, (if ∀ u ∈ T, c u ≠ some a then rowWeight p c else 0) :=
                Finset.single_le_sum
                  (f := fun a : Fin 3 => if ∀ u ∈ T, c u ≠ some a then rowWeight p c else 0)
                  (fun a _ => by split_ifs <;> linarith) (Finset.mem_univ a₀)
    _ = ∑ a : Fin 3, ∑ c : Fin N → Option (Fin 3),
          (if ∀ u ∈ T, c u ≠ some a then rowWeight p c else 0) := Finset.sum_comm
    _ = ∑ _a : Fin 3, (1 - p / 3) ^ T.card := by
        refine Finset.sum_congr rfl fun a _ => sum_rowWeight_avoid_color p T a
    _ = 3 * (1 - p / 3) ^ T.card := by
        simp

/-- Set of rows in coloring matrix `c` that display all three colors on `T`. -/
def QA {m N : ℕ} (c : Fin m → Fin N → Option (Fin 3)) (T : Finset (Fin N)) : Finset (Fin m) :=
  Finset.univ.filter (fun i => hasTriOn (c i) T)

/-- Lemma 4.1: if the single-row triangle-miss probability on `T` is bounded by `q` with
`4 * q ≤ exp(-2)`, then the probability that at most `m / 2` rows display all three colors on `T`
is at most `exp(-m)`. -/
theorem prob_QA_small_le {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {m N : ℕ} (T : Finset (Fin N))
    (hmiss : 3 * (1 - p / 3) ^ T.card ≤ q)
    (hq_exp : 4 * q ≤ Real.exp (-2)) :
    ∑ c : Fin m → Fin N → Option (Fin 3),
      (if (QA c T).card ≤ m / 2 then matWeight p c else 0) ≤ Real.exp (-(m : ℝ)) := by
  set r : ℝ := ∑ row : Fin N → Option (Fin 3),
    (if ¬ hasTriOn row T then rowWeight p row else 0)
  have hr0 : 0 ≤ r :=
    Finset.sum_nonneg fun row _ => by
      split_ifs
      · exact le_rfl
      · exact rowWeight_nonneg hp0 hp1 row
  have hr_le_q : r ≤ q := le_trans (sum_rowWeight_no_triangle_le hp0 hp1 T) hmiss
  have hr1 : r ≤ 1 := le_trans hr_le_q hq1
  have hhit_sum : ∑ row : Fin N → Option (Fin 3),
      (if hasTriOn row T then rowWeight p row else 0) = 1 - r := by
    have hadd :
        (∑ row : Fin N → Option (Fin 3), (if hasTriOn row T then rowWeight p row else 0)) + r =
          ∑ row : Fin N → Option (Fin 3), rowWeight p row := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun row _ => by split_ifs <;> ring
    rw [sum_rowWeight] at hadd
    linarith
  let miss : (Fin m → Fin N → Option (Fin 3)) → Finset (Fin m) :=
    fun c => Finset.univ.filter (fun i => ¬ hasTriOn (c i) T)
  have hfiber : ∀ I : Finset (Fin m),
      ∑ c : Fin m → Fin N → Option (Fin 3),
        (if miss c = I then matWeight p c else 0) = r ^ I.card * (1 - r) ^ (m - I.card) := by
    intro I
    let g : Fin m → (Fin N → Option (Fin 3)) → ℝ := fun i row =>
      if i ∈ I then (if ¬ hasTriOn row T then rowWeight p row else 0)
      else (if hasTriOn row T then rowWeight p row else 0)
    have hfactor : ∀ c : Fin m → Fin N → Option (Fin 3),
        (if miss c = I then matWeight p c else 0) = ∏ i : Fin m, g i (c i) := by
      intro c
      split_ifs with h
      · unfold matWeight
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hi : i ∈ I
        · have hnot : ¬ hasTriOn (c i) T := by
            have : i ∈ miss c := h.symm ▸ hi
            exact (Finset.mem_filter.mp this).2
          simp [g, hi, hnot]
        · have hyes : hasTriOn (c i) T := by
            have : i ∉ miss c := by rwa [h]
            simp only [miss, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this
            exact this
          simp [g, hi, hyes]
      · have hex : ∃ i : Fin m, (i ∈ I ∧ hasTriOn (c i) T) ∨ (i ∉ I ∧ ¬ hasTriOn (c i) T) := by
          by_contra hall
          apply h
          ext i
          simp only [miss, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi : i ∈ I <;> by_cases ht : hasTriOn (c i) T
          · exact absurd ⟨i, Or.inl ⟨hi, ht⟩⟩ hall
          · simp [hi, ht]
          · simp [hi, ht]
          · exact absurd ⟨i, Or.inr ⟨hi, ht⟩⟩ hall
        rcases hex with ⟨i, ⟨hi, hyes⟩ | ⟨hi, hnot⟩⟩
        · symm
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          simp [g, hi, hyes]
        · symm
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          simp [g, hi, hnot]
    simp_rw [hfactor]
    rw [← Fintype.prod_sum]
    have hrow : ∀ i : Fin m, ∑ row : Fin N → Option (Fin 3), g i row =
        if i ∈ I then r else 1 - r := by
      intro i
      by_cases hi : i ∈ I
      · simp only [g, hi, ↓reduceIte]; rfl
      · simp only [g, hi, ↓reduceIte]; exact hhit_sum
    simp_rw [hrow]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have hf1 : (Finset.univ.filter (fun i : Fin m => i ∈ I)).card = I.card := by
      congr 1; ext i; simp
    have hf2 : (Finset.univ.filter (fun i : Fin m => i ∉ I)).card = m - I.card := by
      have hcompl : Finset.univ.filter (fun i : Fin m => i ∉ I) = Finset.univ \ I := by
        ext i; simp
      rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    rw [hf1, hf2]
  set h : ℕ := m - m / 2
  have hcond : ∀ c : Fin m → Fin N → Option (Fin 3),
      ((QA c T).card ≤ m / 2) ↔ h ≤ (miss c).card := by
    intro c
    have hsum_card : (QA c T).card + (miss c).card = m := by
      have hdisj : Disjoint (QA c T) (miss c) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        exact (Finset.mem_filter.mp hi2).2 (Finset.mem_filter.mp hi1).2
      have hunion : QA c T ∪ miss c = Finset.univ := by
        ext i
        simp only [QA, miss, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (em (hasTriOn (c i) T))
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  have hgroup :
      ∑ c : Fin m → Fin N → Option (Fin 3),
        (if (QA c T).card ≤ m / 2 then matWeight p c else 0) =
      ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin m) => h ≤ I.card),
        r ^ I.card * (1 - r) ^ (m - I.card) := by
    have hpart : ∀ c : Fin m → Fin N → Option (Fin 3),
        (if (QA c T).card ≤ m / 2 then matWeight p c else 0) =
          ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin m) => h ≤ I.card),
            (if miss c = I then matWeight p c else 0) := by
      intro c
      by_cases hqa : (QA c T).card ≤ m / 2
      · have hc : h ≤ (miss c).card := (hcond c).mp hqa
        simp only [hqa, ↓reduceIte]
        symm
        rw [Finset.sum_eq_single (miss c)]
        · simp
        · intro I _ hne
          simp [Ne.symm hne]
        · intro hnot
          exfalso
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
      · have hc : ¬ h ≤ (miss c).card := mt (hcond c).mpr hqa
        simp only [hqa, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun I hI => ?_
        have hIcard : h ≤ I.card := (Finset.mem_filter.mp hI).2
        have hne : miss c ≠ I := fun heq => hc (heq ▸ hIcard)
        simp [hne]
    simp_rw [hpart]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => hfiber I
  have hby_card :
      ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin m) => h ≤ I.card),
        r ^ I.card * (1 - r) ^ (m - I.card) =
      ∑ j ∈ Finset.Icc h m, (m.choose j : ℝ) * r ^ j * (1 - r) ^ (m - j) := by
    have hcard_le : ∀ I : Finset (Fin m), I.card ≤ m := fun I => by
      simpa using Finset.card_le_univ I
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := Finset.card) (t := Finset.Icc h m)
      (fun I hI => Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hI).2, hcard_le I⟩)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjh : h ≤ j := (Finset.mem_Icc.mp hj).1
    have hfilt_eq :
        (Finset.univ.filter (fun I : Finset (Fin m) => h ≤ I.card)).filter
          (fun I => I.card = j) = (Finset.univ : Finset (Fin m)).powersetCard j := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      constructor
      · intro ⟨_, hcj⟩; exact hcj
      · intro hcj; exact ⟨hcj ▸ hjh, hcj⟩
    rw [hfilt_eq]
    have hconst : ∀ I ∈ (Finset.univ : Finset (Fin m)).powersetCard j,
        r ^ I.card * (1 - r) ^ (m - I.card) = r ^ j * (1 - r) ^ (m - j) := by
      intro I hI
      rw [(Finset.mem_powersetCard.mp hI).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hgroup, hby_card]
  have htail := binom_upper_tail_le m h r hr0 hr1
  have hrpow : r ^ h ≤ q ^ h := pow_le_pow_left₀ hr0 hr_le_q h
  have h2hm : m ≤ 2 * h := by omega
  set a : ℝ := Real.exp (-1) / 2
  have ha0 : 0 ≤ a := div_nonneg (le_of_lt (Real.exp_pos _)) (by norm_num)
  have ha1 : a ≤ 1 := by
    have hexp1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    dsimp only [a]
    linarith
  have hq_le_a2 : q ≤ a ^ 2 := by
    have ha2 : a ^ 2 = Real.exp (-2) / 4 := by
      dsimp only [a]
      rw [div_pow, ← Real.exp_nat_mul]
      norm_num
    rw [ha2]
    linarith
  have hqpow : q ^ h ≤ a ^ m := by
    calc
      q ^ h ≤ (a ^ 2) ^ h := pow_le_pow_left₀ hq0 hq_le_a2 h
      _ = a ^ (2 * h) := by rw [← pow_mul]
      _ ≤ a ^ m := pow_le_pow_of_le_one ha0 ha1 h2hm
  have ham : (2 : ℝ) ^ m * a ^ m = Real.exp (-(m : ℝ)) := by
    dsimp only [a]
    rw [← mul_pow]
    have h2a : (2 : ℝ) * (Real.exp (-1) / 2) = Real.exp (-1) := by ring
    rw [h2a, ← Real.exp_nat_mul]
    congr 1
    ring
  calc
    ∑ j ∈ Finset.Icc h m, (m.choose j : ℝ) * r ^ j * (1 - r) ^ (m - j)
      ≤ (2 : ℝ) ^ m * r ^ h := htail
    _ ≤ (2 : ℝ) ^ m * q ^ h := mul_le_mul_of_nonneg_left hrpow (by positivity)
    _ ≤ (2 : ℝ) ^ m * a ^ m := mul_le_mul_of_nonneg_left hqpow (by positivity)
    _ = Real.exp (-(m : ℝ)) := ham

/-! ### 3. Deterministic Good Maps Existence (Obs 3.2 & Lemma 3.2b) -/

/-- For any fixed subset `S : Finset (Fin n)` and target `u : Fin N`, the number of functions
`φ : Fin n → Fin N` mapping all of `S` to `u` is `N ^ (n - S.card)`. -/
theorem card_maps_const_on {n N : ℕ} (S : Finset (Fin n)) (u : Fin N) :
    (Finset.univ.filter (fun φ : Fin n → Fin N => ∀ x ∈ S, φ x = u)).card =
      N ^ (n - S.card) := by
  let A : Fin n → Finset (Fin N) := fun x => if x ∈ S then {u} else Finset.univ
  have heq : Finset.univ.filter (fun φ : Fin n → Fin N => ∀ x ∈ S, φ x = u) =
      Fintype.piFinset A := by
    ext φ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, A]
    constructor
    · intro h x
      split_ifs with hx
      · exact Finset.mem_singleton.mpr (h x hx)
      · exact Finset.mem_univ _
    · intro h x hx
      have hx' := h x
      simp only [hx, ↓reduceIte, Finset.mem_singleton] at hx'
      exact hx'
  rw [heq, Fintype.card_piFinset]
  have hcard : ∀ x : Fin n, (A x).card = if x ∈ S then 1 else N := by
    intro x
    by_cases hx : x ∈ S
    · simp [A, hx]
    · simp [A, hx]
  simp_rw [hcard]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  have hcompl : (Finset.univ.filter (fun x : Fin n => x ∉ S)).card = n - S.card := by
    have : Finset.univ.filter (fun x : Fin n => x ∉ S) = Finset.univ \ S := by
      ext x; simp
    rw [this, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [hcompl]

/-- General max-bucket probability bound for uniform maps `φ : Fin n → Fin N`. -/
theorem prob_max_bucket_ge_le {n N t : ℕ} (hN : 1 ≤ N) :
    ((Finset.univ.filter (fun φ : Fin n → Fin N =>
        ∃ u : Fin N, t ≤ (Finset.univ.filter (fun x => φ x = u)).card)).card : ℝ) /
      (N : ℝ) ^ n ≤ (N : ℝ) * ((n.choose t : ℝ) / (N : ℝ) ^ t) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  by_cases htn : t ≤ n
  · have hsub :
        Finset.univ.filter (fun φ : Fin n → Fin N =>
          ∃ u : Fin N, t ≤ (Finset.univ.filter (fun x => φ x = u)).card) ⊆
        Finset.univ.biUnion (fun u : Fin N =>
          ((Finset.univ : Finset (Fin n)).powersetCard t).biUnion (fun S =>
            Finset.univ.filter (fun φ : Fin n → Fin N => ∀ x ∈ S, φ x = u))) := by
      intro φ hφ
      rcases (Finset.mem_filter.mp hφ).2 with ⟨u, hu⟩
      rcases Finset.exists_subset_card_eq hu with ⟨S, hSsub, hScard⟩
      refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ φ, fun x hx => (Finset.mem_filter.mp (hSsub hx)).2⟩
    have hcard_le :
        (Finset.univ.filter (fun φ : Fin n → Fin N =>
          ∃ u : Fin N, t ≤ (Finset.univ.filter (fun x => φ x = u)).card)).card ≤
        N * (n.choose t * N ^ (n - t)) := by
      calc
        (Finset.univ.filter (fun φ : Fin n → Fin N =>
            ∃ u : Fin N, t ≤ (Finset.univ.filter (fun x => φ x = u)).card)).card
          ≤ (Finset.univ.biUnion (fun u : Fin N =>
              ((Finset.univ : Finset (Fin n)).powersetCard t).biUnion (fun S =>
                Finset.univ.filter (fun φ : Fin n → Fin N => ∀ x ∈ S, φ x = u)))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ u : Fin N,
              (((Finset.univ : Finset (Fin n)).powersetCard t).biUnion (fun S =>
                Finset.univ.filter (fun φ : Fin n → Fin N => ∀ x ∈ S, φ x = u))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ u : Fin N,
              ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
                (Finset.univ.filter (fun φ : Fin n → Fin N => ∀ x ∈ S, φ x = u)).card :=
            Finset.sum_le_sum fun u _ => Finset.card_biUnion_le
        _ = ∑ _u : Fin N,
              ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard t, N ^ (n - t) := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun S hS => ?_
            rw [card_maps_const_on, (Finset.mem_powersetCard.mp hS).2]
        _ = N * (n.choose t * N ^ (n - t)) := by
            simp [Finset.card_powersetCard]
    have hreal :
        ((Finset.univ.filter (fun φ : Fin n → Fin N =>
            ∃ u : Fin N, t ≤ (Finset.univ.filter (fun x => φ x = u)).card)).card : ℝ) ≤
          (N : ℝ) * ((n.choose t : ℝ) * (N : ℝ) ^ (n - t)) := by
      exact_mod_cast hcard_le
    rw [div_le_iff₀ (pow_pos hNpos n)]
    calc
      ((Finset.univ.filter (fun φ : Fin n → Fin N =>
          ∃ u : Fin N, t ≤ (Finset.univ.filter (fun x => φ x = u)).card)).card : ℝ)
        ≤ (N : ℝ) * ((n.choose t : ℝ) * (N : ℝ) ^ (n - t)) := hreal
      _ = (N : ℝ) * ((n.choose t : ℝ) / (N : ℝ) ^ t) * (N : ℝ) ^ n := by
          have hpow : (N : ℝ) ^ (n - t) * (N : ℝ) ^ t = (N : ℝ) ^ n := by
            rw [← pow_add, Nat.sub_add_cancel htn]
          have hNt_ne : (N : ℝ) ^ t ≠ 0 := ne_of_gt (pow_pos hNpos t)
          field_simp [hNt_ne]
          rw [mul_assoc, hpow]
  · have hempty :
        Finset.univ.filter (fun φ : Fin n → Fin N =>
          ∃ u : Fin N, t ≤ (Finset.univ.filter (fun x => φ x = u)).card) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro φ _
      push Not
      intro u
      have hle : (Finset.univ.filter (fun x : Fin n => φ x = u)).card ≤ n := by
        simpa using Finset.card_le_univ (Finset.univ.filter (fun x : Fin n => φ x = u))
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity

/-- Lemma 3.2b (Max bucket size): under `e * n ≤ 3 * r * N`, the fraction of maps
`φ : Fin n → Fin N` with some fiber of size at least `6 * r` is at most `N * (1 / 2) ^ (6 * r)`. -/
theorem prob_max_bucket_ge_six_r_le {n N r : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N)
    (hn : Real.exp 1 * n ≤ 3 * r * N) :
    ((Finset.univ.filter (fun φ : Fin n → Fin N =>
        ∃ u : Fin N, 6 * r ≤ (Finset.univ.filter (fun x => φ x = u)).card)).card : ℝ) /
      (N : ℝ) ^ n ≤ (N : ℝ) * (1 / 2 : ℝ) ^ (6 * r) := by
  have h6r : 1 ≤ 6 * r := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hchoose := choose_le_mul_div_pow n (6 * r) h6r
  have hratio : (n.choose (6 * r) : ℝ) / (N : ℝ) ^ (6 * r) ≤ (1 / 2 : ℝ) ^ (6 * r) := by
    have hdiv : Real.exp 1 * (n : ℝ) / ((6 * r : ℕ) : ℝ) / (N : ℝ) ≤ 1 / 2 := by
      rw [div_div, div_le_iff₀ (by positivity)]
      push_cast
      linarith
    calc
      (n.choose (6 * r) : ℝ) / (N : ℝ) ^ (6 * r)
        ≤ (Real.exp 1 * (n : ℝ) / ((6 * r : ℕ) : ℝ)) ^ (6 * r) / (N : ℝ) ^ (6 * r) :=
          div_le_div_of_nonneg_right hchoose (by positivity)
      _ = (Real.exp 1 * (n : ℝ) / ((6 * r : ℕ) : ℝ) / (N : ℝ)) ^ (6 * r) := by
          rw [← div_pow]
      _ ≤ (1 / 2 : ℝ) ^ (6 * r) :=
          pow_le_pow_left₀ (by positivity) hdiv (6 * r)
  calc
    ((Finset.univ.filter (fun φ : Fin n → Fin N =>
        ∃ u : Fin N, 6 * r ≤ (Finset.univ.filter (fun x => φ x = u)).card)).card : ℝ) /
      (N : ℝ) ^ n
      ≤ (N : ℝ) * ((n.choose (6 * r) : ℝ) / (N : ℝ) ^ (6 * r)) := prob_max_bucket_ge_le hN
    _ ≤ (N : ℝ) * (1 / 2 : ℝ) ^ (6 * r) :=
        mul_le_mul_of_nonneg_left hratio (le_of_lt hNpos)

/-- For fixed `I : Finset (Fin n)` and `T : Finset (Fin N)`, the number of maps
`φ : Fin n → Fin N` sending all of `I` into `T` is `T.card ^ I.card * N ^ (n - I.card)`. -/
theorem card_maps_into {n N : ℕ} (I : Finset (Fin n)) (T : Finset (Fin N)) :
    (Finset.univ.filter (fun φ : Fin n → Fin N => I.image φ ⊆ T)).card =
      T.card ^ I.card * N ^ (n - I.card) := by
  let A : Fin n → Finset (Fin N) := fun x => if x ∈ I then T else Finset.univ
  have heq : Finset.univ.filter (fun φ : Fin n → Fin N => I.image φ ⊆ T) =
      Fintype.piFinset A := by
    ext φ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      Finset.image_subset_iff, A]
    constructor
    · intro h x
      split_ifs with hx
      · exact h x hx
      · exact Finset.mem_univ _
    · intro h x hx
      have hx' := h x
      simp only [hx, ↓reduceIte] at hx'
      exact hx'
  rw [heq, Fintype.card_piFinset]
  have hcard : ∀ x : Fin n, (A x).card = if x ∈ I then T.card else N := by
    intro x
    by_cases hx : x ∈ I
    · simp [A, hx]
    · simp [A, hx]
  simp_rw [hcard]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hf1 : (Finset.univ.filter (fun x : Fin n => x ∈ I)).card = I.card := by
    congr 1; ext x; simp
  have hf2 : (Finset.univ.filter (fun x : Fin n => x ∉ I)).card = n - I.card := by
    have : Finset.univ.filter (fun x : Fin n => x ∉ I) = Finset.univ \ I := by
      ext x; simp
    rw [this, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [hf1, hf2]

/-- Observation 3.2 (single map): for fixed `I : Finset (Fin n)` of size `4 * k`, the fraction of
maps `φ : Fin n → Fin N` with `|(I.image φ)| < k` is at most
`N.choose k * (k / N) ^ (4 * k)`. -/
theorem prob_proj_bad_le {n N k : ℕ} (hN : 1 ≤ N) (hkN : k ≤ N)
    (I : Finset (Fin n)) (hI : I.card = 4 * k) :
    ((Finset.univ.filter (fun φ : Fin n → Fin N => (I.image φ).card < k)).card : ℝ) /
      (N : ℝ) ^ n ≤ (N.choose k : ℝ) * ((k : ℝ) / N) ^ (4 * k) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hIn : I.card ≤ n := by simpa using Finset.card_le_univ I
  have hsub :
      Finset.univ.filter (fun φ : Fin n → Fin N => (I.image φ).card < k) ⊆
      ((Finset.univ : Finset (Fin N)).powersetCard k).biUnion (fun T =>
        Finset.univ.filter (fun φ : Fin n → Fin N => I.image φ ⊆ T)) := by
    intro φ hφ
    have hlt : (I.image φ).card < k := (Finset.mem_filter.mp hφ).2
    have hcompl_card : k - (I.image φ).card ≤ (Finset.univ \ I.image φ).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    rcases Finset.exists_subset_card_eq hcompl_card with ⟨U, hUsub, hUcard⟩
    have hdisj : Disjoint (I.image φ) U :=
      Disjoint.mono_right hUsub Finset.disjoint_sdiff
    let T : Finset (Fin N) := I.image φ ∪ U
    have hTcard : T.card = k := by
      dsimp only [T]
      rw [Finset.card_union_of_disjoint hdisj, hUcard]
      omega
    refine Finset.mem_biUnion.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ φ, Finset.subset_union_left⟩
  have hcard_le :
      (Finset.univ.filter (fun φ : Fin n → Fin N => (I.image φ).card < k)).card ≤
        N.choose k * (k ^ (4 * k) * N ^ (n - 4 * k)) := by
    calc
      (Finset.univ.filter (fun φ : Fin n → Fin N => (I.image φ).card < k)).card
        ≤ (((Finset.univ : Finset (Fin N)).powersetCard k).biUnion (fun T =>
            Finset.univ.filter (fun φ : Fin n → Fin N => I.image φ ⊆ T))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
            (Finset.univ.filter (fun φ : Fin n → Fin N => I.image φ ⊆ T)).card :=
          Finset.card_biUnion_le
      _ = ∑ _T ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
            (k ^ (4 * k) * N ^ (n - 4 * k)) := by
          refine Finset.sum_congr rfl fun T hT => ?_
          rw [card_maps_into, (Finset.mem_powersetCard.mp hT).2, hI]
      _ = N.choose k * (k ^ (4 * k) * N ^ (n - 4 * k)) := by
          simp [Finset.card_powersetCard]
  have hreal :
      ((Finset.univ.filter (fun φ : Fin n → Fin N => (I.image φ).card < k)).card : ℝ) ≤
        (N.choose k : ℝ) * ((k : ℝ) ^ (4 * k) * (N : ℝ) ^ (n - 4 * k)) := by
    exact_mod_cast hcard_le
  have h4kn : 4 * k ≤ n := hI ▸ hIn
  rw [div_le_iff₀ (pow_pos hNpos n)]
  calc
    ((Finset.univ.filter (fun φ : Fin n → Fin N => (I.image φ).card < k)).card : ℝ)
      ≤ (N.choose k : ℝ) * ((k : ℝ) ^ (4 * k) * (N : ℝ) ^ (n - 4 * k)) := hreal
    _ = (N.choose k : ℝ) * ((k : ℝ) / N) ^ (4 * k) * (N : ℝ) ^ n := by
        have hpow : (N : ℝ) ^ (n - 4 * k) * (N : ℝ) ^ (4 * k) = (N : ℝ) ^ n := by
          rw [← pow_add, Nat.sub_add_cancel h4kn]
        have hN4k_ne : (N : ℝ) ^ (4 * k) ≠ 0 := ne_of_gt (pow_pos hNpos (4 * k))
        rw [div_pow]
        field_simp [hN4k_ne]
        rw [mul_assoc, hpow]

/-- Observation 3.2 (pair of maps): the fraction of pairs `(φA, φB)` failing the projection
property `∀ I, 4 * k ≤ I.card → k ≤ (I.image φA).card ∨ k ≤ (I.image φB).card` is at most
`n.choose (4 * k) * (N.choose k * (k / N) ^ (4 * k)) ^ 2`. -/
theorem prob_proj_pair_bad_le {n N k : ℕ} (hN : 1 ≤ N) (hkN : k ≤ N) :
    ((Finset.univ.filter (fun p : (Fin n → Fin N) × (Fin n → Fin N) =>
        ¬ ∀ I : Finset (Fin n), 4 * k ≤ I.card →
          k ≤ (I.image p.1).card ∨ k ≤ (I.image p.2).card)).card : ℝ) /
      ((N : ℝ) ^ n) ^ 2 ≤
    (n.choose (4 * k) : ℝ) * ((N.choose k : ℝ) * ((k : ℝ) / N) ^ (4 * k)) ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  let badSingle : Finset (Fin n) → Finset (Fin n → Fin N) :=
    fun J => Finset.univ.filter (fun φ : Fin n → Fin N => (J.image φ).card < k)
  have hsub :
      Finset.univ.filter (fun p : (Fin n → Fin N) × (Fin n → Fin N) =>
        ¬ ∀ I : Finset (Fin n), 4 * k ≤ I.card →
          k ≤ (I.image p.1).card ∨ k ≤ (I.image p.2).card) ⊆
      ((Finset.univ : Finset (Fin n)).powersetCard (4 * k)).biUnion (fun J =>
        badSingle J ×ˢ badSingle J) := by
    intro p hp
    have hfail := (Finset.mem_filter.mp hp).2
    push Not at hfail
    rcases hfail with ⟨I, hIcard, hA, hB⟩
    rcases Finset.exists_subset_card_eq hIcard with ⟨J, hJI, hJcard⟩
    refine Finset.mem_biUnion.mpr ⟨J, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ J, hJcard⟩, ?_⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ p.1, ?_⟩
      exact lt_of_le_of_lt (Finset.card_le_card (Finset.image_subset_image hJI)) hA
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ p.2, ?_⟩
      exact lt_of_le_of_lt (Finset.card_le_card (Finset.image_subset_image hJI)) hB
  have hcard_le :
      ((Finset.univ.filter (fun p : (Fin n → Fin N) × (Fin n → Fin N) =>
        ¬ ∀ I : Finset (Fin n), 4 * k ≤ I.card →
          k ≤ (I.image p.1).card ∨ k ≤ (I.image p.2).card)).card : ℝ) ≤
      ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (4 * k),
        ((badSingle J).card : ℝ) ^ 2 := by
    have hnat :
        (Finset.univ.filter (fun p : (Fin n → Fin N) × (Fin n → Fin N) =>
          ¬ ∀ I : Finset (Fin n), 4 * k ≤ I.card →
            k ≤ (I.image p.1).card ∨ k ≤ (I.image p.2).card)).card ≤
        ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (4 * k),
          (badSingle J).card * (badSingle J).card := by
      calc
        _ ≤ (((Finset.univ : Finset (Fin n)).powersetCard (4 * k)).biUnion (fun J =>
              badSingle J ×ˢ badSingle J)).card := Finset.card_le_card hsub
        _ ≤ ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (4 * k),
              (badSingle J ×ˢ badSingle J).card := Finset.card_biUnion_le
        _ = ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (4 * k),
              (badSingle J).card * (badSingle J).card := by
            refine Finset.sum_congr rfl fun J _ => Finset.card_product _ _
    have hreal :
        ((Finset.univ.filter (fun p : (Fin n → Fin N) × (Fin n → Fin N) =>
          ¬ ∀ I : Finset (Fin n), 4 * k ≤ I.card →
            k ≤ (I.image p.1).card ∨ k ≤ (I.image p.2).card)).card : ℝ) ≤
        ((∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (4 * k),
          (badSingle J).card * (badSingle J).card : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa [sq] using hreal
  calc
    ((Finset.univ.filter (fun p : (Fin n → Fin N) × (Fin n → Fin N) =>
        ¬ ∀ I : Finset (Fin n), 4 * k ≤ I.card →
          k ≤ (I.image p.1).card ∨ k ≤ (I.image p.2).card)).card : ℝ) / ((N : ℝ) ^ n) ^ 2
      ≤ (∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (4 * k),
          ((badSingle J).card : ℝ) ^ 2) / ((N : ℝ) ^ n) ^ 2 :=
        div_le_div_of_nonneg_right hcard_le (by positivity)
    _ = ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (4 * k),
          (((badSingle J).card : ℝ) / (N : ℝ) ^ n) ^ 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun J _ => (div_pow _ _ 2).symm
    _ ≤ ∑ _J ∈ (Finset.univ : Finset (Fin n)).powersetCard (4 * k),
          ((N.choose k : ℝ) * ((k : ℝ) / N) ^ (4 * k)) ^ 2 := by
        refine Finset.sum_le_sum fun J hJ => ?_
        have hJcard : J.card = 4 * k := (Finset.mem_powersetCard.mp hJ).2
        have hsingle := prob_proj_bad_le hN hkN J hJcard
        exact pow_le_pow_left₀ (by positivity) hsingle 2
    _ = (n.choose (4 * k) : ℝ) * ((N.choose k : ℝ) * ((k : ℝ) / N) ^ (4 * k)) ^ 2 := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]

/-- Existence of a pair of good maps `φA φB : Fin n → Fin N` satisfying both the max-bucket-size
bound (`≤ 6 * r`) and the projection property (`4 * k ≤ I.card → k ≤ |φA(I)| ∨ k ≤ |φB(I)|`). -/
theorem exists_good_maps {n N r k : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N) (hkN : k ≤ N)
    (hn : Real.exp 1 * n ≤ 3 * r * N)
    (hbucket : (N : ℝ) * (1 / 2 : ℝ) ^ (6 * r) < 1 / 4)
    (hproj : (n.choose (4 * k) : ℝ) * ((N.choose k : ℝ) * ((k : ℝ) / N) ^ (4 * k)) ^ 2 < 1 / 2) :
    ∃ φA φB : Fin n → Fin N,
      (∀ u : Fin N, (Finset.univ.filter (fun x => φA x = u)).card ≤ 6 * r) ∧
      (∀ u : Fin N, (Finset.univ.filter (fun x => φB x = u)).card ≤ 6 * r) ∧
      (∀ I : Finset (Fin n), 4 * k ≤ I.card →
        k ≤ (I.image φA).card ∨ k ≤ (I.image φB).card) := by
  classical
  let Ω := (Fin n → Fin N) × (Fin n → Fin N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hden_pos : (0 : ℝ) < ((N : ℝ) ^ n) ^ 2 := by positivity
  let w : Ω → ℝ := fun _ => 1 / ((N : ℝ) ^ n) ^ 2
  have hw : ∀ p : Ω, 0 ≤ w p := fun _ => by positivity
  have hcardΩ : (Fintype.card Ω : ℝ) = ((N : ℝ) ^ n) ^ 2 := by
    have : Fintype.card Ω = N ^ n * N ^ n := by
      simp [Ω, Fintype.card_prod, Fintype.card_fin]
    rw [this]
    push_cast
    ring
  have hsum : ∑ p : Ω, w p = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardΩ]
    field_simp [ne_of_gt hden_pos]
  let badB : Finset (Fin n → Fin N) :=
    Finset.univ.filter (fun φ : Fin n → Fin N =>
      ∃ u : Fin N, 6 * r ≤ (Finset.univ.filter (fun x => φ x = u)).card)
  let bad1 : Finset Ω := badB ×ˢ Finset.univ
  let bad2 : Finset Ω := Finset.univ ×ˢ badB
  let bad3 : Finset Ω :=
    Finset.univ.filter (fun p : Ω =>
      ¬ ∀ I : Finset (Fin n), 4 * k ≤ I.card →
        k ≤ (I.image p.1).card ∨ k ≤ (I.image p.2).card)
  let P : Ω → Prop := fun p =>
    (∀ u : Fin N, (Finset.univ.filter (fun x => p.1 x = u)).card < 6 * r) ∧
    (∀ u : Fin N, (Finset.univ.filter (fun x => p.2 x = u)).card < 6 * r) ∧
    (∀ I : Finset (Fin n), 4 * k ≤ I.card →
      k ≤ (I.image p.1).card ∨ k ≤ (I.image p.2).card)
  have hsub : Finset.univ.filter (fun p : Ω => ¬ P p) ⊆ bad1 ∪ bad2 ∪ bad3 := by
    intro p hp
    have hnot := (Finset.mem_filter.mp hp).2
    by_cases h1 : ∀ u : Fin N, (Finset.univ.filter (fun x => p.1 x = u)).card < 6 * r
    · by_cases h2 : ∀ u : Fin N, (Finset.univ.filter (fun x => p.2 x = u)).card < 6 * r
      · refine Finset.mem_union_right _ ?_
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, fun h3 => hnot ⟨h1, h2, h3⟩⟩
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        refine Finset.mem_product.mpr ⟨Finset.mem_univ p.1, ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ p.2, ?_⟩
        push Not at h2
        exact h2
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ p.2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ p.1, ?_⟩
      push Not at h1
      exact h1
  have hwt : ∀ S : Finset Ω, ∑ p ∈ S, w p = (S.card : ℝ) / ((N : ℝ) ^ n) ^ 2 := by
    intro S
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hw1 : ∑ p ∈ bad1, w p < 1 / 4 := by
    rw [hwt]
    have hc : (bad1.card : ℝ) = (badB.card : ℝ) * (N : ℝ) ^ n := by
      have : bad1.card = badB.card * N ^ n := by
        dsimp only [bad1]
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin]
      rw [this]
      push_cast
      rfl
    rw [hc]
    have hdiv : (badB.card : ℝ) * (N : ℝ) ^ n / ((N : ℝ) ^ n) ^ 2 =
        (badB.card : ℝ) / (N : ℝ) ^ n := by
      have hne : (N : ℝ) ^ n ≠ 0 := ne_of_gt (pow_pos hNpos n)
      field_simp [hne]
    rw [hdiv]
    exact lt_of_le_of_lt (prob_max_bucket_ge_six_r_le hr hN hn) hbucket
  have hw2 : ∑ p ∈ bad2, w p < 1 / 4 := by
    rw [hwt]
    have hc : (bad2.card : ℝ) = (N : ℝ) ^ n * (badB.card : ℝ) := by
      have : bad2.card = N ^ n * badB.card := by
        dsimp only [bad2]
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin]
      rw [this]
      push_cast
      rfl
    rw [hc]
    have hdiv : (N : ℝ) ^ n * (badB.card : ℝ) / ((N : ℝ) ^ n) ^ 2 =
        (badB.card : ℝ) / (N : ℝ) ^ n := by
      have hne : (N : ℝ) ^ n ≠ 0 := ne_of_gt (pow_pos hNpos n)
      field_simp [hne]
    rw [hdiv]
    exact lt_of_le_of_lt (prob_max_bucket_ge_six_r_le hr hN hn) hbucket
  have hw3 : ∑ p ∈ bad3, w p < 1 / 2 := by
    rw [hwt]
    exact lt_of_le_of_lt (prob_proj_pair_bad_le hN hkN) hproj
  have hsum_union_le : ∀ s₁ s₂ : Finset Ω,
      ∑ p ∈ s₁ ∪ s₂, w p ≤ (∑ p ∈ s₁, w p) + ∑ p ∈ s₂, w p := by
    intro s₁ s₂
    have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := w)
    have hnn : 0 ≤ ∑ p ∈ s₁ ∩ s₂, w p := Finset.sum_nonneg fun p _ => hw p
    linarith
  have hlt : ∑ p ∈ Finset.univ.filter (fun p : Ω => ¬ P p), w p < 1 := by
    calc
      ∑ p ∈ Finset.univ.filter (fun p : Ω => ¬ P p), w p
        ≤ ∑ p ∈ bad1 ∪ bad2 ∪ bad3, w p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hw p)
      _ ≤ (∑ p ∈ bad1 ∪ bad2, w p) + ∑ p ∈ bad3, w p :=
          hsum_union_le (bad1 ∪ bad2) bad3
      _ ≤ (∑ p ∈ bad1, w p) + (∑ p ∈ bad2, w p) + ∑ p ∈ bad3, w p := by
          linarith [hsum_union_le bad1 bad2]
      _ < 1 / 4 + 1 / 4 + 1 / 2 := by linarith
      _ = 1 := by norm_num
  rcases exists_of_weighted_prob_lt_one w hw hsum P hlt with ⟨⟨φA, φB⟩, hA, hB, hP⟩
  exact ⟨φA, φB, fun u => le_of_lt (hA u), fun u => le_of_lt (hB u), hP⟩

end Upper
end

/-! ### Upstream module `Erdos620/IndSetCalc.lean` -/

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
# Independent-Set / Triangle-Free Calculation for Erdős Problem 620 (Upper Bound)

This module formalizes Lemma 3.4 and Claim 4.2 of the simplified Morris–Sahasrabudhe–Verstraëte
[MSV26] $s = 3$ upper-bound construction for the Erdős–Rogers function $f(n)$:

1. **Active vertex sets** (`activeSets`) and their pullback identification with `vset`.
2. **Equivariant tie-breaking triangle selection** (`pickColor`, `liftPerm`, `triHits`),
   2-transitivity counting on `Equiv.Perm {x // x ∈ I₀}` (`card_perm_pair_mem`), and the
   single-step hitting probability bound (`sum_triHits_le`).
3. **Random-ordering witness and reverse Markov** (Claim 4.2: `prefixX`, `stepGood`,
   `exists_witness_of_mem_QA`, `card_perm_after_ge`, `card_perm_many_stepGood_ge`).
4. **Inductive chain-rule bound** (`sum_all_stepGood_le`, `sum_many_stepGood_le`) and the main
   exported probability bound `prob_closed_and_triangleFree_le`.
-/

namespace Upper

/-! ### 1. Active Sets and Pullback Identification -/

/-- The active vertex set of row `j` in a coloring matrix `c : Fin m → Fin N → Option (Fin 3)`. -/
def activeSets {m N : ℕ} (c : Fin m → Fin N → Option (Fin 3)) (j : Fin m) : Finset (Fin N) :=
  Finset.univ.filter (fun u => (c j u).isSome)

/-- Membership characterization for `activeSets`. -/
theorem mem_activeSets {m N : ℕ} {c : Fin m → Fin N → Option (Fin 3)} {j : Fin m} {u : Fin N} :
    u ∈ activeSets c j ↔ (c j u).isSome := by
  simp [activeSets]

/-- The pullback of `activeSets cA` along `φA` agrees with the $A$-side `vset`. -/
theorem pullSets_activeSets_inl {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) (j : Fin m) :
    pullSets φA (activeSets cA) j = vset φA φB cA cB (Sum.inl j) := by
  ext x
  simp [mem_pullSets, mem_activeSets, mem_vset_inl]

/-- The pullback of `activeSets cB` along `φB` agrees with the $B$-side `vset`. -/
theorem pullSets_activeSets_inr {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) (j : Fin m) :
    pullSets φB (activeSets cB) j = vset φA φB cA cB (Sum.inr j) := by
  ext x
  simp [mem_pullSets, mem_activeSets, mem_vset_inr]

/-! ### 2. Equivariant Tie-Breaking and Single-Step Hitting Bound -/

/-- For a row `c : Fin N → Option (Fin 3)` and tie-breaker permutation
`τ : Equiv.Perm {x : Fin n // x ∈ I₀}`, picks the vertex `x ∈ I₀` of color `a` minimizing
`(τ x).1` in `Fin n` (if color `a` appears on `I₀`). -/
def pickColor {n N : ℕ} (φA : Fin n → Fin N) (I₀ : Finset (Fin n))
    (c : Fin N → Option (Fin 3)) (τ : Equiv.Perm {x : Fin n // x ∈ I₀}) (a : Fin 3) :
    Option {x : Fin n // x ∈ I₀} :=
  let S : Finset (Fin n) :=
    (Finset.univ.filter (fun x : {x : Fin n // x ∈ I₀} => c (φA x.1) = some a)).image
      (fun x => (τ x).1)
  if h : S.Nonempty then
    have hu : S.min' h ∈ I₀ := by
      have hm := Finset.min'_mem S h
      rcases Finset.mem_image.mp hm with ⟨x, _, hx⟩
      rw [← hx]
      exact (τ x).2
    some (τ.symm ⟨S.min' h, hu⟩)
  else
    none

/-- If `hasTriOn c (I₀.image φA)`, then `pickColor` returns `some x` with `c (φA x.1) = some a`
for every color `a : Fin 3`. -/
theorem pickColor_spec_of_hasTriOn {n N : ℕ} {φA : Fin n → Fin N} {I₀ : Finset (Fin n)}
    {c : Fin N → Option (Fin 3)} {τ : Equiv.Perm {x : Fin n // x ∈ I₀}}
    (htri : hasTriOn c (I₀.image φA)) (a : Fin 3) :
    ∃ x : {x : Fin n // x ∈ I₀},
      pickColor φA I₀ c τ a = some x ∧ c (φA x.1) = some a := by
  obtain ⟨u, huImg, hcu⟩ := htri a
  rcases Finset.mem_image.mp huImg with ⟨x₀, hx₀, rfl⟩
  let F : Finset {x : Fin n // x ∈ I₀} :=
    Finset.univ.filter (fun x : {x : Fin n // x ∈ I₀} => c (φA x.1) = some a)
  let S : Finset (Fin n) := F.image (fun x => (τ x).1)
  have hS : S.Nonempty := by
    refine ⟨(τ ⟨x₀, hx₀⟩).1, Finset.mem_image.mpr ⟨⟨x₀, hx₀⟩, ?_, rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcu⟩
  have hm := Finset.min'_mem S hS
  rcases Finset.mem_image.mp hm with ⟨y, hyF, hyEq⟩
  have hycol : c (φA y.1) = some a := (Finset.mem_filter.mp hyF).2
  have hu : S.min' hS ∈ I₀ := by
    rw [← hyEq]
    exact (τ y).2
  have hsub : (⟨S.min' hS, hu⟩ : {x : Fin n // x ∈ I₀}) = τ y := Subtype.ext hyEq.symm
  refine ⟨τ.symm ⟨S.min' hS, hu⟩, ?_, ?_⟩
  · unfold pickColor
    exact dite_eq_left hS
  · rw [hsub, Equiv.symm_apply_apply]
    exact hycol

open scoped Classical in
/-- Lift a permutation `σ` of `{x // x ∈ I₀}` to `Fin N` via `φA` (acting as identity outside
`I₀.image φA`). -/
noncomputable def liftPermFun {n N : ℕ} (φA : Fin n → Fin N) (I₀ : Finset (Fin n))
    (σ : Equiv.Perm {x : Fin n // x ∈ I₀}) (u : Fin N) : Fin N :=
  if h : ∃ x : {x : Fin n // x ∈ I₀}, φA x.1 = u then
    φA (σ (Classical.choose h)).1
  else
    u

/-- On `φA x.1` for `x ∈ I₀`, `liftPermFun` acts as `φA (σ x).1` when `φA` is injective on `I₀`. -/
theorem liftPermFun_apply_of_mem {n N : ℕ} {φA : Fin n → Fin N} {I₀ : Finset (Fin n)}
    (hinj : Set.InjOn φA (I₀ : Set (Fin n))) (σ : Equiv.Perm {x : Fin n // x ∈ I₀})
    (x : {x : Fin n // x ∈ I₀}) :
    liftPermFun φA I₀ σ (φA x.1) = φA (σ x).1 := by
  classical
  unfold liftPermFun
  have h : ∃ y : {x : Fin n // x ∈ I₀}, φA y.1 = φA x.1 := ⟨x, rfl⟩
  rw [dite_eq_left h]
  have hch : Classical.choose h = x :=
    Subtype.ext (hinj (Classical.choose h).2 x.2 (Classical.choose_spec h))
  rw [hch]

/-- `liftPermFun` lifts `σ : Equiv.Perm {x // x ∈ I₀}` to an `Equiv.Perm (Fin N)`. -/
noncomputable def liftPerm {n N : ℕ} (φA : Fin n → Fin N) (I₀ : Finset (Fin n))
    (hinj : Set.InjOn φA (I₀ : Set (Fin n))) (σ : Equiv.Perm {x : Fin n // x ∈ I₀}) :
    Equiv.Perm (Fin N) where
  toFun := liftPermFun φA I₀ σ
  invFun := liftPermFun φA I₀ σ.symm
  left_inv u := by
    classical
    by_cases h : ∃ x : {x : Fin n // x ∈ I₀}, φA x.1 = u
    · obtain ⟨x, rfl⟩ := h
      rw [liftPermFun_apply_of_mem hinj σ x, liftPermFun_apply_of_mem hinj σ.symm (σ x),
        Equiv.symm_apply_apply]
    · have h1 : liftPermFun φA I₀ σ u = u := by unfold liftPermFun; rw [dite_eq_right h]
      have h2 : liftPermFun φA I₀ σ.symm u = u := by unfold liftPermFun; rw [dite_eq_right h]
      rw [h1, h2]
  right_inv u := by
    classical
    by_cases h : ∃ x : {x : Fin n // x ∈ I₀}, φA x.1 = u
    · obtain ⟨x, rfl⟩ := h
      rw [liftPermFun_apply_of_mem hinj σ.symm x, liftPermFun_apply_of_mem hinj σ (σ.symm x),
        Equiv.apply_symm_apply]
    · have h1 : liftPermFun φA I₀ σ.symm u = u := by unfold liftPermFun; rw [dite_eq_right h]
      have h2 : liftPermFun φA I₀ σ u = u := by unfold liftPermFun; rw [dite_eq_right h]
      rw [h1, h2]

/-- Action of `σ : Equiv.Perm {x // x ∈ I₀}` on a coloring row `c : Fin N → Option (Fin 3)`. -/
noncomputable def actRow {n N : ℕ} (φA : Fin n → Fin N) (I₀ : Finset (Fin n))
    (hinj : Set.InjOn φA (I₀ : Set (Fin n))) (σ : Equiv.Perm {x : Fin n // x ∈ I₀})
    (c : Fin N → Option (Fin 3)) : Fin N → Option (Fin 3) :=
  fun u => c ((liftPerm φA I₀ hinj σ).symm u)

/-- Evaluation of `actRow` on `φA x.1` for `x ∈ I₀`. -/
theorem actRow_apply_of_mem {n N : ℕ} {φA : Fin n → Fin N} {I₀ : Finset (Fin n)}
    (hinj : Set.InjOn φA (I₀ : Set (Fin n))) (σ : Equiv.Perm {x : Fin n // x ∈ I₀})
    (c : Fin N → Option (Fin 3)) (x : {x : Fin n // x ∈ I₀}) :
    actRow φA I₀ hinj σ c (φA x.1) = c (φA (σ.symm x).1) := by
  unfold actRow
  change c (liftPermFun φA I₀ σ.symm (φA x.1)) = c (φA (σ.symm x).1)
  rw [liftPermFun_apply_of_mem hinj σ.symm x]

/-- `actRow` is an equivalence on `Fin N → Option (Fin 3)`. -/
noncomputable def actRowEquiv {n N : ℕ} (φA : Fin n → Fin N) (I₀ : Finset (Fin n))
    (hinj : Set.InjOn φA (I₀ : Set (Fin n))) (σ : Equiv.Perm {x : Fin n // x ∈ I₀}) :
    Equiv.Perm (Fin N → Option (Fin 3)) where
  toFun := actRow φA I₀ hinj σ
  invFun c u := c (liftPerm φA I₀ hinj σ u)
  left_inv c := by
    funext u
    simp [actRow]
  right_inv c := by
    funext u
    simp [actRow]

/-- `rowWeight` is invariant under `actRow`. -/
theorem rowWeight_actRow {n N : ℕ} (p : ℝ) {φA : Fin n → Fin N} {I₀ : Finset (Fin n)}
    (hinj : Set.InjOn φA (I₀ : Set (Fin n))) (σ : Equiv.Perm {x : Fin n // x ∈ I₀})
    (c : Fin N → Option (Fin 3)) :
    rowWeight p (actRow φA I₀ hinj σ c) = rowWeight p c := by
  unfold rowWeight actRow
  exact Equiv.prod_comp (liftPerm φA I₀ hinj σ).symm (fun u => optWeight p (c u))

/-- `hasTriOn` on `I₀.image φA` is invariant under `actRow`. -/
theorem hasTriOn_actRow_iff {n N : ℕ} {φA : Fin n → Fin N} {I₀ : Finset (Fin n)}
    (hinj : Set.InjOn φA (I₀ : Set (Fin n))) (σ : Equiv.Perm {x : Fin n // x ∈ I₀})
    (c : Fin N → Option (Fin 3)) :
    hasTriOn (actRow φA I₀ hinj σ c) (I₀.image φA) ↔ hasTriOn c (I₀.image φA) := by
  unfold hasTriOn
  constructor <;> intro h a
  · obtain ⟨u, huImg, hcu⟩ := h a
    rcases Finset.mem_image.mp huImg with ⟨x, hx, rfl⟩
    rw [actRow_apply_of_mem hinj σ c ⟨x, hx⟩] at hcu
    exact ⟨φA (σ.symm ⟨x, hx⟩).1, Finset.mem_image_of_mem φA (σ.symm ⟨x, hx⟩).2, hcu⟩
  · obtain ⟨u, huImg, hcu⟩ := h a
    rcases Finset.mem_image.mp huImg with ⟨x, hx, rfl⟩
    refine ⟨φA (σ ⟨x, hx⟩).1, Finset.mem_image_of_mem φA (σ ⟨x, hx⟩).2, ?_⟩
    rw [actRow_apply_of_mem hinj σ c (σ ⟨x, hx⟩), Equiv.symm_apply_apply]
    exact hcu

/-- Equivariance of `pickColor` under simultaneous action `(actRow σ c, σ.symm.trans τ)`. -/
theorem pickColor_actRow {n N : ℕ} {φA : Fin n → Fin N} {I₀ : Finset (Fin n)}
    (hinj : Set.InjOn φA (I₀ : Set (Fin n))) (σ τ : Equiv.Perm {x : Fin n // x ∈ I₀})
    (c : Fin N → Option (Fin 3)) (a : Fin 3) :
    pickColor φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) a =
      (pickColor φA I₀ c τ a).map σ := by
  let S₁ : Finset (Fin n) :=
    (Finset.univ.filter (fun x : {x : Fin n // x ∈ I₀} =>
      actRow φA I₀ hinj σ c (φA x.1) = some a)).image (fun x => ((σ.symm.trans τ) x).1)
  let S₀ : Finset (Fin n) :=
    (Finset.univ.filter (fun x : {x : Fin n // x ∈ I₀} =>
      c (φA x.1) = some a)).image (fun x => (τ x).1)
  have hSeq : S₁ = S₀ := by
    ext u
    simp only [S₁, S₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hcx, rfl⟩
      rw [actRow_apply_of_mem hinj σ c x] at hcx
      exact ⟨σ.symm x, hcx, rfl⟩
    · rintro ⟨y, hcy, rfl⟩
      refine ⟨σ y, ?_, ?_⟩
      · rw [actRow_apply_of_mem hinj σ c (σ y), Equiv.symm_apply_apply]
        exact hcy
      · simp
  unfold pickColor
  change (if h : S₁.Nonempty then
      some ((σ.symm.trans τ).symm ⟨S₁.min' h, _⟩)
    else none) =
    (if h : S₀.Nonempty then
      some (τ.symm ⟨S₀.min' h, _⟩)
    else none).map σ
  by_cases h0 : S₀.Nonempty
  · have h1 : S₁.Nonempty := hSeq.symm ▸ h0
    rw [dite_eq_left h1, dite_eq_left h0]
    simp only [Option.map_some, Option.some.injEq]
    have hmin : S₁.min' h1 = S₀.min' h0 := by
      congr 1
    have hsub : (⟨S₁.min' h1, (by
      have hm := Finset.min'_mem S₁ h1
      rcases Finset.mem_image.mp hm with ⟨x, _, hx⟩
      rw [← hx]
      exact ((σ.symm.trans τ) x).2)⟩ : {x : Fin n // x ∈ I₀}) =
      ⟨S₀.min' h0, (by
      have hm := Finset.min'_mem S₀ h0
      rcases Finset.mem_image.mp hm with ⟨x, _, hx⟩
      rw [← hx]
      exact (τ x).2)⟩ := Subtype.ext hmin
    rw [hsub]
    simp
  · have h1 : ¬ S₁.Nonempty := hSeq.symm ▸ h0
    rw [dite_eq_right h1, dite_eq_right h0]
    rfl

/-- Event that row `c` displays all three colors on `I₀.image φA` and the tie-broken triangle
picked by `pickColor` has at least one ordered pair in `X`. -/
def triHits {n N : ℕ} (φA : Fin n → Fin N) (I₀ : Finset (Fin n))
    (c : Fin N → Option (Fin 3)) (τ : Equiv.Perm {x : Fin n // x ∈ I₀})
    (X : Finset (Fin n × Fin n)) : Prop :=
  hasTriOn c (I₀.image φA) ∧
    ∃ a b : Fin 3, ∃ x y : {x : Fin n // x ∈ I₀},
      pickColor φA I₀ c τ a = some x ∧
      pickColor φA I₀ c τ b = some y ∧
      (x.1, y.1) ∈ X

/-- Exact 2-transitivity counting identity for `Equiv.Perm {x // x ∈ I₀}`: for any distinct
`x, y ∈ I₀` and any `X ⊆ I₀.offDiag`, the fraction of permutations sending `(x, y)` into `X` is
`|X| / (k (k - 1))`. -/
theorem card_perm_pair_mem {n k : ℕ} {I₀ : Finset (Fin n)} (hI₀ : I₀.card = k)
    (x y : {x : Fin n // x ∈ I₀}) (hxy : x ≠ y)
    (X : Finset (Fin n × Fin n)) (hX : X ⊆ I₀.offDiag) :
    (Finset.univ.filter (fun σ : Equiv.Perm {x : Fin n // x ∈ I₀} =>
      ((σ x).1, (σ y).1) ∈ X)).card * (k * (k - 1)) =
      X.card * Fintype.card (Equiv.Perm {x : Fin n // x ∈ I₀}) := by
  let F : Fin n × Fin n → Finset (Equiv.Perm {x : Fin n // x ∈ I₀}) :=
    fun p => Finset.univ.filter (fun σ => ((σ x).1, (σ y).1) = p)
  have hfiber_eq : ∀ p ∈ I₀.offDiag, ∀ q ∈ I₀.offDiag, (F p).card = (F q).card := by
    intro p hp q hq
    rcases Finset.mem_offDiag.mp hp with ⟨hp1, hp2, hpne⟩
    rcases Finset.mem_offDiag.mp hq with ⟨hq1, hq2, hqne⟩
    let p₁ : {x : Fin n // x ∈ I₀} := ⟨p.1, hp1⟩
    let p₂ : {x : Fin n // x ∈ I₀} := ⟨p.2, hp2⟩
    let q₁ : {x : Fin n // x ∈ I₀} := ⟨q.1, hq1⟩
    let q₂ : {x : Fin n // x ∈ I₀} := ⟨q.2, hq2⟩
    have hp12 : p₁ ≠ p₂ := fun h => hpne (congrArg Subtype.val h)
    have hq12 : q₁ ≠ q₂ := fun h => hqne (congrArg Subtype.val h)
    let e₁ : Equiv.Perm {x : Fin n // x ∈ I₀} := Equiv.swap p₁ q₁
    let e₂ : Equiv.Perm {x : Fin n // x ∈ I₀} := Equiv.swap (e₁ p₂) q₂
    let e : Equiv.Perm {x : Fin n // x ∈ I₀} := e₁.trans e₂
    have he1 : e p₁ = q₁ := by
      dsimp only [e, e₂]
      have he1p1 : e₁ p₁ = q₁ := Equiv.swap_apply_left p₁ q₁
      rw [Equiv.trans_apply, he1p1]
      have hne1 : q₁ ≠ e₁ p₂ := by
        intro hEq
        apply hp12
        exact e₁.injective (he1p1.trans hEq)
      exact Equiv.swap_apply_of_ne_of_ne hne1 hq12
    have he2 : e p₂ = q₂ := by
      dsimp only [e, e₂]
      rw [Equiv.trans_apply]
      exact Equiv.swap_apply_left (e₁ p₂) q₂
    refine Finset.card_nbij (fun σ => σ.trans e) ?_ ?_ ?_
    · intro σ hσ
      have hpair : ((σ x).1, (σ y).1) = p := (Finset.mem_filter.mp hσ).2
      have hσx : σ x = p₁ := Subtype.ext (congrArg Prod.fst hpair)
      have hσy : σ y = p₂ := Subtype.ext (congrArg Prod.snd hpair)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      ext <;> simp [hσx, hσy, he1, he2, q₁, q₂]
    · intro σ₁ _ σ₂ _ hEq
      apply Equiv.ext
      intro z
      apply e.injective
      exact congrArg (fun π => π z) hEq
    · intro σ hσ
      have hpair : ((σ x).1, (σ y).1) = q := (Finset.mem_filter.mp hσ).2
      have hσx : σ x = q₁ := Subtype.ext (congrArg Prod.fst hpair)
      have hσy : σ y = q₂ := Subtype.ext (congrArg Prod.snd hpair)
      refine ⟨σ.trans e.symm, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have h1 : e.symm q₁ = p₁ := (Equiv.symm_apply_eq e).mpr he1.symm
        have h2 : e.symm q₂ = p₂ := (Equiv.symm_apply_eq e).mpr he2.symm
        ext <;> simp [hσx, hσy, h1, h2, p₁, p₂]
      · ext z
        simp
  let p₀ : Fin n × Fin n := (x.1, y.1)
  have hp₀ : p₀ ∈ I₀.offDiag :=
    Finset.mem_offDiag.mpr ⟨x.2, y.2, fun h => hxy (Subtype.ext h)⟩
  have hcount : ∀ S : Finset (Fin n × Fin n), S ⊆ I₀.offDiag →
      (Finset.univ.filter (fun σ : Equiv.Perm {x : Fin n // x ∈ I₀} =>
        ((σ x).1, (σ y).1) ∈ S)).card = S.card * (F p₀).card := by
    intro S hS
    rw [Finset.card_eq_sum_ones,
      ← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm {x : Fin n // x ∈ I₀} =>
        ((σ x).1, (σ y).1)) (t := S) (fun σ hσ => (Finset.mem_filter.mp hσ).2)]
    have hterm : ∀ p ∈ S,
        ∑ σ ∈ (Finset.univ.filter (fun σ : Equiv.Perm {x : Fin n // x ∈ I₀} =>
          ((σ x).1, (σ y).1) ∈ S)).filter (fun σ => ((σ x).1, (σ y).1) = p), 1 =
        (F p₀).card := by
      intro p hp
      have hfilt : (Finset.univ.filter (fun σ : Equiv.Perm {x : Fin n // x ∈ I₀} =>
          ((σ x).1, (σ y).1) ∈ S)).filter (fun σ => ((σ x).1, (σ y).1) = p) = F p := by
        ext σ
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro h; exact ⟨h ▸ hp, h⟩
      rw [hfilt, ← Finset.card_eq_sum_ones]
      exact hfiber_eq p (hS hp) p₀ hp₀
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hXcount := hcount X hX
  have hallcount := hcount I₀.offDiag Finset.Subset.rfl
  have hall_univ : Finset.univ.filter (fun σ : Equiv.Perm {x : Fin n // x ∈ I₀} =>
      ((σ x).1, (σ y).1) ∈ I₀.offDiag) = Finset.univ := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Finset.mem_offDiag]
    exact ⟨(σ x).2, (σ y).2, fun h => hxy (σ.injective (Subtype.ext h))⟩
  rw [hall_univ, Finset.card_univ] at hallcount
  have hoff_card : I₀.offDiag.card = k * (k - 1) := by
    rw [Finset.offDiag_card, hI₀, Nat.mul_sub_one]
  rw [hoff_card] at hallcount
  rw [hXcount, hallcount]
  ring

/-- Single-step hitting bound: for any fixed symmetric `X ⊆ I₀.offDiag` with `|X| ≤ β k²`,
the `rowWeight`-weighted average over `(τ, c)` of `triHits c τ X` is at most `6 β`. -/
theorem sum_triHits_le {n N k : ℕ} (hk : 2 ≤ k)
    {p β : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {φA : Fin n → Fin N} {I₀ : Finset (Fin n)} (hI₀ : I₀.card = k)
    (hinj : Set.InjOn φA (I₀ : Set (Fin n)))
    {X : Finset (Fin n × Fin n)} (hX_sub : X ⊆ I₀.offDiag)
    (hX_symm : ∀ u v, (u, v) ∈ X → (v, u) ∈ X)
    (hX_card : (X.card : ℝ) ≤ β * (k : ℝ) ^ 2) :
    open scoped Classical in
    ∑ τ : Equiv.Perm {x : Fin n // x ∈ I₀},
      ∑ c : Fin N → Option (Fin 3),
        (if triHits φA I₀ c τ X then rowWeight p c else 0)
    ≤ (Fintype.card (Equiv.Perm {x : Fin n // x ∈ I₀}) : ℝ) * (6 * β) := by
  classical
  let G := Equiv.Perm {x : Fin n // x ∈ I₀}
  let g : ℕ := Fintype.card G
  have hg_pos : (0 : ℝ) < (g : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := G)
  have hk_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hk_cast : ((k * (k - 1) : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hratio : 3 * (X.card : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 6 * β := by
    rw [div_le_iff₀ hk_pos]
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hsq : (k : ℝ) ^ 2 ≤ 2 * ((k : ℝ) * ((k : ℝ) - 1)) := by nlinarith
    have hβ0 : 0 ≤ β := by
      have hk2_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by nlinarith
      have hX0 : (0 : ℝ) ≤ (X.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    nlinarith
  -- Step 1: For each σ : G, reindex (τ, c) by (σ.symm.trans τ, actRow σ c).
  have hreindex : ∀ σ : G,
      ∑ τ : G, ∑ c : Fin N → Option (Fin 3),
        (if triHits φA I₀ c τ X then rowWeight p c else 0) =
      ∑ τ : G, ∑ c : Fin N → Option (Fin 3),
        (if triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X then rowWeight p c else 0) := by
    intro σ
    let eτ : Equiv.Perm G :=
      { toFun := fun τ => σ.symm.trans τ
        invFun := fun τ => σ.trans τ
        left_inv := fun τ => by ext z; simp
        right_inv := fun τ => by ext z; simp }
    rw [← Equiv.sum_comp eτ]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← Equiv.sum_comp (actRowEquiv φA I₀ hinj σ)]
    refine Finset.sum_congr rfl fun c _ => ?_
    change (if triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X
        then rowWeight p (actRow φA I₀ hinj σ c) else 0) = _
    rw [rowWeight_actRow p hinj σ c]
  -- Step 2: Average over all σ : G and bound the inner σ-sum for each fixed (τ, c).
  have hmul_le :
      (g : ℝ) * (∑ τ : G, ∑ c : Fin N → Option (Fin 3),
        (if triHits φA I₀ c τ X then rowWeight p c else 0)) ≤
      (g : ℝ) * ((g : ℝ) * (6 * β)) := by
    have hlhs :
        (g : ℝ) * (∑ τ : G, ∑ c : Fin N → Option (Fin 3),
          (if triHits φA I₀ c τ X then rowWeight p c else 0)) =
        ∑ τ : G, ∑ c : Fin N → Option (Fin 3),
          ∑ σ : G, (if triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X
            then rowWeight p c else 0) := by
      calc
        (g : ℝ) * (∑ τ : G, ∑ c : Fin N → Option (Fin 3),
            (if triHits φA I₀ c τ X then rowWeight p c else 0))
          = ∑ _σ : G, ∑ τ : G, ∑ c : Fin N → Option (Fin 3),
              (if triHits φA I₀ c τ X then rowWeight p c else 0) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ∑ σ : G, ∑ τ : G, ∑ c : Fin N → Option (Fin 3),
              (if triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X
                then rowWeight p c else 0) :=
              Finset.sum_congr rfl fun σ _ => hreindex σ
        _ = ∑ τ : G, ∑ σ : G, ∑ c : Fin N → Option (Fin 3),
              (if triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X
                then rowWeight p c else 0) := Finset.sum_comm
        _ = ∑ τ : G, ∑ c : Fin N → Option (Fin 3), ∑ σ : G,
              (if triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X
                then rowWeight p c else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hlhs]
    have hinner : ∀ τ : G, ∀ c : Fin N → Option (Fin 3),
        ∑ σ : G, (if triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X
            then rowWeight p c else 0) ≤
          rowWeight p c * ((g : ℝ) * (6 * β)) := by
      intro τ c
      have hrw : 0 ≤ rowWeight p c := rowWeight_nonneg hp0 hp1 c
      by_cases htri : hasTriOn c (I₀.image φA)
      · obtain ⟨v0, hv0, hc0⟩ := pickColor_spec_of_hasTriOn (τ := τ) htri 0
        obtain ⟨v1, hv1, hc1⟩ := pickColor_spec_of_hasTriOn (τ := τ) htri 1
        obtain ⟨v2, hv2, hc2⟩ := pickColor_spec_of_hasTriOn (τ := τ) htri 2
        have h01 : v0 ≠ v1 := by
          intro h; rw [h, hc1] at hc0; simp at hc0
        have h02 : v0 ≠ v2 := by
          intro h; rw [h, hc2] at hc0; simp at hc0
        have h12 : v1 ≠ v2 := by
          intro h; rw [h, hc2] at hc1; simp at hc1
        let A01 : Finset G := Finset.univ.filter fun σ : G => ((σ v0).1, (σ v1).1) ∈ X
        let A02 : Finset G := Finset.univ.filter fun σ : G => ((σ v0).1, (σ v2).1) ∈ X
        let A12 : Finset G := Finset.univ.filter fun σ : G => ((σ v1).1, (σ v2).1) ∈ X
        have hsub_hit : Finset.univ.filter (fun σ : G =>
            triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X) ⊆
            A01 ∪ A02 ∪ A12 := by
          intro σ hσ
          rcases (Finset.mem_filter.mp hσ).2 with ⟨_, a, b, x, y, hx, hy, hxyX⟩
          rw [pickColor_actRow hinj σ τ c a] at hx
          rw [pickColor_actRow hinj σ τ c b] at hy
          have hpick : ∀ d : Fin 3, ∀ z : {x : Fin n // x ∈ I₀},
              (pickColor φA I₀ c τ d).map σ = some z →
              z = σ (match d with | 0 => v0 | 1 => v1 | 2 => v2) := by
            intro d z hz
            match d with
            | ⟨0, _⟩ =>
              change (pickColor φA I₀ c τ 0).map σ = some z at hz
              rw [hv0] at hz; exact (Option.some.inj hz).symm
            | ⟨1, _⟩ =>
              change (pickColor φA I₀ c τ 1).map σ = some z at hz
              rw [hv1] at hz; exact (Option.some.inj hz).symm
            | ⟨2, _⟩ =>
              change (pickColor φA I₀ c τ 2).map σ = some z at hz
              rw [hv2] at hz; exact (Option.some.inj hz).symm
          have hx' := hpick a x hx
          have hy' := hpick b y hy
          have hne_xy : x.1 ≠ y.1 := (Finset.mem_offDiag.mp (hX_sub hxyX)).2.2
          rw [hx', hy'] at hxyX hne_xy
          fin_cases a <;> fin_cases b
          · exact absurd rfl hne_xy
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxyX⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxyX⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX_symm _ _ hxyX⟩))
          · exact absurd rfl hne_xy
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxyX⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX_symm _ _ hxyX⟩))
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX_symm _ _ hxyX⟩)
          · exact absurd rfl hne_xy
        have hcard_union :
            (Finset.univ.filter (fun σ : G =>
              triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X)).card ≤
            A01.card + A02.card + A12.card := by
          calc
            (Finset.univ.filter (fun σ : G =>
                triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X)).card
              ≤ (A01 ∪ A02 ∪ A12).card := Finset.card_le_card hsub_hit
            _ ≤ (A01 ∪ A02).card + A12.card := Finset.card_union_le _ _
            _ ≤ A01.card + A02.card + A12.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        have hA01 : (A01.card : ℝ) = (X.card : ℝ) * (g : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
          have h := card_perm_pair_mem hI₀ v0 v1 h01 X hX_sub
          have hr : (A01.card : ℝ) * ((k * (k - 1) : ℕ) : ℝ) = (X.card : ℝ) * (g : ℝ) := by
            exact_mod_cast h
          rw [hk_cast] at hr
          exact eq_div_of_mul_eq (ne_of_gt hk_pos) hr
        have hA02 : (A02.card : ℝ) = (X.card : ℝ) * (g : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
          have h := card_perm_pair_mem hI₀ v0 v2 h02 X hX_sub
          have hr : (A02.card : ℝ) * ((k * (k - 1) : ℕ) : ℝ) = (X.card : ℝ) * (g : ℝ) := by
            exact_mod_cast h
          rw [hk_cast] at hr
          exact eq_div_of_mul_eq (ne_of_gt hk_pos) hr
        have hA12 : (A12.card : ℝ) = (X.card : ℝ) * (g : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
          have h := card_perm_pair_mem hI₀ v1 v2 h12 X hX_sub
          have hr : (A12.card : ℝ) * ((k * (k - 1) : ℕ) : ℝ) = (X.card : ℝ) * (g : ℝ) := by
            exact_mod_cast h
          rw [hk_cast] at hr
          exact eq_div_of_mul_eq (ne_of_gt hk_pos) hr
        have hsum_eq :
            ∑ σ : G, (if triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X
              then rowWeight p c else 0) =
            ((Finset.univ.filter (fun σ : G =>
              triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X)).card : ℝ) *
              rowWeight p c := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [hsum_eq]
        have hcard_real :
            ((Finset.univ.filter (fun σ : G =>
              triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X)).card : ℝ) ≤
            (g : ℝ) * (6 * β) := by
          have hcast : ((Finset.univ.filter (fun σ : G =>
              triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X)).card : ℝ) ≤
              (A01.card : ℝ) + (A02.card : ℝ) + (A12.card : ℝ) := by
            exact_mod_cast hcard_union
          have h3eq : (A01.card : ℝ) + (A02.card : ℝ) + (A12.card : ℝ) =
              (g : ℝ) * (3 * (X.card : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) := by
            rw [hA01, hA02, hA12]
            ring
          have hmul : (g : ℝ) * (3 * (X.card : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) ≤
              (g : ℝ) * (6 * β) :=
            mul_le_mul_of_nonneg_left hratio (le_of_lt hg_pos)
          linarith
        have := mul_le_mul_of_nonneg_right hcard_real hrw
        linarith
      · have hzero : ∀ σ : G,
            ¬ triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X := by
          intro σ hhit
          exact htri ((hasTriOn_actRow_iff hinj σ c).mp hhit.1)
        have hsum0 :
            ∑ σ : G, (if triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X
              then rowWeight p c else 0) = 0 := by
          refine Finset.sum_eq_zero fun σ _ => ite_eq_right (hzero σ)
        rw [hsum0]
        have hβ0 : 0 ≤ β := by
          have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hk2_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by nlinarith
          have hX0 : (0 : ℝ) ≤ (X.card : ℝ) := Nat.cast_nonneg _
          nlinarith
        exact mul_nonneg hrw (mul_nonneg (le_of_lt hg_pos) (by linarith))
    calc
      ∑ τ : G, ∑ c : Fin N → Option (Fin 3),
          ∑ σ : G, (if triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X
            then rowWeight p c else 0)
        ≤ ∑ τ : G, ∑ c : Fin N → Option (Fin 3), rowWeight p c * ((g : ℝ) * (6 * β)) := by
            refine Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun c _ => hinner τ c
      _ = ∑ _τ : G, (∑ c : Fin N → Option (Fin 3), rowWeight p c) * ((g : ℝ) * (6 * β)) := by
            refine Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
      _ = (g : ℝ) * ((g : ℝ) * (6 * β)) := by
            simp_rw [sum_rowWeight p N, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            rfl
  exact le_of_mul_le_mul_left hmul_le hg_pos

/-! ### 3. Random Ordering Witness & Reverse Markov (Claim 4.2) -/

open scoped Classical in
/-- The closed off-diagonal pairs in `I₀` generated by all $B$-blocks together with the $A$-blocks
appearing strictly before position `t` in the ordering `π : Equiv.Perm (Fin m)`. -/
noncomputable def prefixX {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cB : Fin m → Fin N → Option (Fin 3)) (I₀ : Finset (Fin n))
    (cA : Fin m → Fin N → Option (Fin 3)) (π : Equiv.Perm (Fin m)) (t : Fin m) :
    Finset (Fin n × Fin n) :=
  closedOffDiag (pullSets φB (activeSets cB)) I₀ ∪
  closedOffDiag (fun s : {s : Fin m // s < t} => pullSets φA (activeSets cA) (π s.1)) I₀

/-- `prefixX` is always a subset of `I₀.offDiag`. -/
theorem prefixX_subset_offDiag {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cB : Fin m → Fin N → Option (Fin 3)) (I₀ : Finset (Fin n))
    (cA : Fin m → Fin N → Option (Fin 3)) (π : Equiv.Perm (Fin m)) (t : Fin m) :
    prefixX φA φB cB I₀ cA π t ⊆ I₀.offDiag := by
  intro p hp
  unfold prefixX at hp
  rcases Finset.mem_union.mp hp with h1 | h2
  · rw [mem_closedOffDiag] at h1
    exact Finset.mem_offDiag.mpr ⟨h1.1, h1.2.1, h1.2.2.1⟩
  · rw [mem_closedOffDiag] at h2
    exact Finset.mem_offDiag.mpr ⟨h2.1, h2.2.1, h2.2.2.1⟩

/-- `prefixX` is symmetric. -/
theorem prefixX_symm {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cB : Fin m → Fin N → Option (Fin 3)) (I₀ : Finset (Fin n))
    (cA : Fin m → Fin N → Option (Fin 3)) (π : Equiv.Perm (Fin m)) (t : Fin m)
    {u v : Fin n} (h : (u, v) ∈ prefixX φA φB cB I₀ cA π t) :
    (v, u) ∈ prefixX φA φB cB I₀ cA π t := by
  unfold prefixX at h ⊢
  rcases Finset.mem_union.mp h with h1 | h2
  · exact Finset.mem_union_left _ (closedOffDiag_symm h1)
  · exact Finset.mem_union_right _ (closedOffDiag_symm h2)

/-- `prefixX` is contained in the full union of $A$- and $B$-closed pairs. -/
theorem prefixX_subset_all {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cB : Fin m → Fin N → Option (Fin 3)) (I₀ : Finset (Fin n))
    (cA : Fin m → Fin N → Option (Fin 3)) (π : Equiv.Perm (Fin m)) (t : Fin m) :
    prefixX φA φB cB I₀ cA π t ⊆
      closedOffDiag (pullSets φA (activeSets cA)) I₀ ∪
      closedOffDiag (pullSets φB (activeSets cB)) I₀ := by
  unfold prefixX
  refine Finset.union_subset Finset.subset_union_right ?_
  refine Finset.Subset.trans ?_ Finset.subset_union_left
  exact closedOffDiag_mono_sets fun s => ⟨π s.1, Finset.Subset.rfl⟩

/-- `prefixX ... t` depends only on the rows `cA (π s)` with `s < t`. -/
theorem prefixX_congr {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cB : Fin m → Fin N → Option (Fin 3)) (I₀ : Finset (Fin n))
    {cA₁ cA₂ : Fin m → Fin N → Option (Fin 3)} (π : Equiv.Perm (Fin m)) (t : Fin m)
    (heq : ∀ s : Fin m, s < t → cA₁ (π s) = cA₂ (π s)) :
    prefixX φA φB cB I₀ cA₁ π t = prefixX φA φB cB I₀ cA₂ π t := by
  unfold prefixX
  congr 1
  have hfun : (fun s : {s : Fin m // s < t} => pullSets φA (activeSets cA₁) (π s.1)) =
      (fun s : {s : Fin m // s < t} => pullSets φA (activeSets cA₂) (π s.1)) := by
    funext s
    ext x
    simp [pullSets, activeSets, heq s.1 s.2]
  rw [hfun]

/-- Step-`t` hitting event along ordering `π`: the prefix closed set has size at most `β k²` and
the triangle chosen in row `π t` hits `prefixX ... t`. -/
def stepGood {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cB : Fin m → Fin N → Option (Fin 3)) (I₀ : Finset (Fin n)) (β : ℝ) (k : ℕ)
    (cA : Fin m → Fin N → Option (Fin 3))
    (τ : Fin m → Equiv.Perm {x : Fin n // x ∈ I₀})
    (π : Equiv.Perm (Fin m)) (t : Fin m) : Prop :=
  ((prefixX φA φB cB I₀ cA π t).card : ℝ) ≤ β * (k : ℝ) ^ 2 ∧
    triHits φA I₀ (cA (π t)) (τ (π t)) (prefixX φA φB cB I₀ cA π t)

/-- `stepGood ... t` depends only on `(cA (π s), τ (π s))` for `s ≤ t`. -/
theorem stepGood_congr {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cB : Fin m → Fin N → Option (Fin 3)) (I₀ : Finset (Fin n)) (β : ℝ) (k : ℕ)
    {cA₁ cA₂ : Fin m → Fin N → Option (Fin 3)}
    {τ₁ τ₂ : Fin m → Equiv.Perm {x : Fin n // x ∈ I₀}}
    (π : Equiv.Perm (Fin m)) (t : Fin m)
    (heqC : ∀ s : Fin m, s ≤ t → cA₁ (π s) = cA₂ (π s))
    (heqT : τ₁ (π t) = τ₂ (π t)) :
    stepGood φA φB cB I₀ β k cA₁ τ₁ π t ↔ stepGood φA φB cB I₀ β k cA₂ τ₂ π t := by
  unfold stepGood
  have hp : prefixX φA φB cB I₀ cA₁ π t = prefixX φA φB cB I₀ cA₂ π t :=
    prefixX_congr φA φB cB I₀ π t (fun s hs => heqC s (le_of_lt hs))
  rw [hp, heqC t le_rfl, heqT]

/-- Deterministic witness per active triangle row `j ∈ QA cA (I₀.image φA)`: if `I₀` is
triangle-free in `msvGraph` and has at most `β k²` total closed pairs, then there exists a witness
set `W ⊆ Fin m` of size at most 2 not containing `j` such that whenever `j` appears after all of `W`
in `π`, `stepGood` holds at position `π.symm j`. -/
theorem exists_witness_of_mem_QA {n N m k : ℕ}
    {φA φB : Fin n → Fin N} {cA cB : Fin m → Fin N → Option (Fin 3)}
    {I₀ : Finset (Fin n)} {β : ℝ}
    (hcf : (msvGraph φA φB cA cB).CliqueFreeOn (I₀ : Set (Fin n)) 3)
    (hclosed : ((closedOffDiag (pullSets φA (activeSets cA)) I₀ ∪
      closedOffDiag (pullSets φB (activeSets cB)) I₀).card : ℝ) ≤ β * (k : ℝ) ^ 2)
    (τ : Fin m → Equiv.Perm {x : Fin n // x ∈ I₀})
    {j : Fin m} (hj : j ∈ QA cA (I₀.image φA)) :
    ∃ W : Finset (Fin m), j ∉ W ∧ W.card ≤ 2 ∧
      ∀ π : Equiv.Perm (Fin m),
        (∀ w ∈ W, π.symm w < π.symm j) →
        stepGood φA φB cB I₀ β k cA τ π (π.symm j) := by
  have htri : hasTriOn (cA j) (I₀.image φA) := (Finset.mem_filter.mp hj).2
  obtain ⟨v0, hv0, hc0⟩ := pickColor_spec_of_hasTriOn (τ := τ j) htri 0
  obtain ⟨v1, hv1, hc1⟩ := pickColor_spec_of_hasTriOn (τ := τ j) htri 1
  obtain ⟨v2, hv2, hc2⟩ := pickColor_spec_of_hasTriOn (τ := τ j) htri 2
  have h01 : v0.1 ≠ v1.1 := by
    intro h; rw [h, hc1] at hc0; simp at hc0
  have h02 : v0.1 ≠ v2.1 := by
    intro h; rw [h, hc2] at hc0; simp at hc0
  have h12 : v1.1 ≠ v2.1 := by
    intro h; rw [h, hc2] at hc1; simp at hc1
  let S3 : Finset (Fin n) := {v0.1, v1.1, v2.1}
  have hS3_sub : (S3 : Set (Fin n)) ⊆ (I₀ : Set (Fin n)) := by
    intro u hu
    simp only [S3, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact v0.2
    · exact v1.2
    · exact v2.2
  have hS3_card : S3.card = 3 := by
    dsimp only [S3]
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  have hnot_clique : ¬ (msvGraph φA φB cA cB).IsNClique 3 S3 := hcf hS3_sub
  -- At least one pair among {v0, v1, v2} is non-adjacent in msvGraph.
  have hmissing :
      ∃ a b : Fin 3, ∃ x y : {x : Fin n // x ∈ I₀},
        pickColor φA I₀ (cA j) (τ j) a = some x ∧
        pickColor φA I₀ (cA j) (τ j) b = some y ∧
        jAdj φA φB cA cB (Sum.inl j) x.1 y.1 ∧
        ¬ (msvGraph φA φB cA cB).Adj x.1 y.1 := by
    by_contra hall
    push Not at hall
    apply hnot_clique
    refine ⟨?_, hS3_card⟩
    intro u hu v hv huv
    have h01_adj : (msvGraph φA φB cA cB).Adj v0.1 v1.1 :=
      hall 0 1 v0 v1 hv0 hv1 ⟨0, 1, hc0, hc1, by decide⟩
    have h02_adj : (msvGraph φA φB cA cB).Adj v0.1 v2.1 :=
      hall 0 2 v0 v2 hv0 hv2 ⟨0, 2, hc0, hc2, by decide⟩
    have h12_adj : (msvGraph φA φB cA cB).Adj v1.1 v2.1 :=
      hall 1 2 v1 v2 hv1 hv2 ⟨1, 2, hc1, hc2, by decide⟩
    simp only [S3, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact absurd rfl huv
    · exact h01_adj
    · exact h02_adj
    · exact (msvGraph φA φB cA cB).symm.symm _ _ h01_adj
    · exact absurd rfl huv
    · exact h12_adj
    · exact (msvGraph φA φB cA cB).symm.symm _ _ h02_adj
    · exact (msvGraph φA φB cA cB).symm.symm _ _ h12_adj
    · exact absurd rfl huv
  obtain ⟨a, b, x, y, hx, hy, hjAdj, hdel⟩ := hmissing
  have hne : x.1 ≠ y.1 := jAdj_ne hjAdj
  have hprefix_card : ∀ π : Equiv.Perm (Fin m),
      ((prefixX φA φB cB I₀ cA π (π.symm j)).card : ℝ) ≤ β * (k : ℝ) ^ 2 := by
    intro π
    have hle : (prefixX φA φB cB I₀ cA π (π.symm j)).card ≤
        (closedOffDiag (pullSets φA (activeSets cA)) I₀ ∪
          closedOffDiag (pullSets φB (activeSets cB)) I₀).card :=
      Finset.card_le_card (prefixX_subset_all φA φB cB I₀ cA π (π.symm j))
    exact le_trans (by exact_mod_cast hle) hclosed
  have hmem_to_step : ∀ π : Equiv.Perm (Fin m),
      (x.1, y.1) ∈ prefixX φA φB cB I₀ cA π (π.symm j) →
      stepGood φA φB cB I₀ β k cA τ π (π.symm j) := by
    intro π hxyP
    refine ⟨hprefix_card π, ?_⟩
    rw [Equiv.apply_symm_apply]
    exact ⟨htri, a, b, x, y, hx, hy, hxyP⟩
  rcases deleted_A_edge_witness hjAdj hdel with
    ⟨l, hxl, hyl⟩ |
    ⟨j', hj'ne, hxj', hyj'⟩ |
    ⟨l1, l2, z, hxl1, hzl1, hzl2, hyl2⟩ |
    ⟨j1, j2, hj1ne, hj2ne, _, z, hxj1, hzj1, hzj2, hyj2⟩
  · -- Case 1: covered by a single B-block l.
    refine ⟨∅, by simp, by simp, fun π _ => hmem_to_step π ?_⟩
    rw [← pullSets_activeSets_inr φA φB cA cB l] at hxl hyl
    exact Finset.mem_union_left _ (mem_closedOffDiag_of_mem_same x.2 y.2 hne hxl hyl)
  · -- Case 2: covered by another A-block j' ≠ j.
    refine ⟨{j'}, by simp [hj'ne.symm], by simp, fun π hord => hmem_to_step π ?_⟩
    have hj'lt : π.symm j' < π.symm j := hord j' (Finset.mem_singleton_self j')
    rw [← pullSets_activeSets_inl φA φB cA cB j'] at hxj' hyj'
    refine Finset.mem_union_right _
      (mem_closedOffDiag_of_mem_same (α := ⟨π.symm j', hj'lt⟩) x.2 y.2 hne ?_ ?_)
    · simpa [Equiv.apply_symm_apply] using hxj'
    · simpa [Equiv.apply_symm_apply] using hyj'
  · -- Case 3: 2-step walk through B-blocks l1, l2.
    refine ⟨∅, by simp, by simp, fun π _ => hmem_to_step π ?_⟩
    rw [← pullSets_activeSets_inr φA φB cA cB l1] at hxl1 hzl1
    rw [← pullSets_activeSets_inr φA φB cA cB l2] at hzl2 hyl2
    exact Finset.mem_union_left _ (mem_closedOffDiag_of_two_step x.2 y.2 hne hxl1 hzl1 hzl2 hyl2)
  · -- Case 4: 2-step walk through A-blocks j1, j2 ≠ j.
    refine ⟨{j1, j2}, ?_, ?_, fun π hord => hmem_to_step π ?_⟩
    · simp [hj1ne.symm, hj2ne.symm]
    · exact le_trans (Finset.card_insert_le _ _) (by simp)
    · have hj1lt : π.symm j1 < π.symm j := hord j1 (by simp)
      have hj2lt : π.symm j2 < π.symm j := hord j2 (by simp)
      rw [← pullSets_activeSets_inl φA φB cA cB j1] at hxj1 hzj1
      rw [← pullSets_activeSets_inl φA φB cA cB j2] at hzj2 hyj2
      refine Finset.mem_union_right _
        (mem_closedOffDiag_of_two_step (z := z) (α := ⟨π.symm j1, hj1lt⟩) (β := ⟨π.symm j2, hj2lt⟩)
          x.2 y.2 hne ?_ ?_ ?_ ?_)
      · simpa [Equiv.apply_symm_apply] using hxj1
      · simpa [Equiv.apply_symm_apply] using hzj1
      · simpa [Equiv.apply_symm_apply] using hzj2
      · simpa [Equiv.apply_symm_apply] using hyj2

/-- At least a `1/3` fraction of permutations `π : Equiv.Perm (Fin m)` place `j` after every
element of a set `W` of size at most `2` not containing `j`. -/
theorem card_perm_after_ge {m : ℕ} (j : Fin m) (W : Finset (Fin m))
    (hjW : j ∉ W) (hW : W.card ≤ 2) :
    Fintype.card (Equiv.Perm (Fin m)) ≤
      3 * (Finset.univ.filter (fun π : Equiv.Perm (Fin m) =>
        ∀ w ∈ W, π.symm w < π.symm j)).card := by
  let U : Finset (Fin m) := insert j W
  have hU_card : U.card ≤ 3 := by
    rw [Finset.card_insert_of_notMem hjW]
    omega
  let A : Fin m → Finset (Equiv.Perm (Fin m)) := fun u =>
    Finset.univ.filter (fun π : Equiv.Perm (Fin m) => ∀ w ∈ U, w ≠ u → π.symm w < π.symm u)
  have hAj : A j = Finset.univ.filter (fun π : Equiv.Perm (Fin m) =>
      ∀ w ∈ W, π.symm w < π.symm j) := by
    ext π
    simp only [A, U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h w hw
      have hne : w ≠ j := fun hEq => hjW (hEq ▸ hw)
      exact h w (Or.inr hw) hne
    · intro h w hw hne
      rcases hw with rfl | hw
      · exact absurd rfl hne
      · exact h w hw
  have hcover : (Finset.univ : Finset (Equiv.Perm (Fin m))) ⊆ U.biUnion A := by
    intro π _
    have hUne : (U.image π.symm).Nonempty :=
      ⟨π.symm j, Finset.mem_image_of_mem π.symm (Finset.mem_insert_self j W)⟩
    have hM_mem := Finset.max'_mem (U.image π.symm) hUne
    rcases Finset.mem_image.mp hM_mem with ⟨u, huU, huEq⟩
    refine Finset.mem_biUnion.mpr ⟨u, huU, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro w hwU hwu
    have hle : π.symm w ≤ (U.image π.symm).max' hUne :=
      Finset.le_max' _ _ (Finset.mem_image_of_mem π.symm hwU)
    rw [← huEq] at hle
    exact lt_of_le_of_ne hle (fun hEq => hwu (π.symm.injective hEq))
  have hcard_eq : ∀ u ∈ U, (A u).card = (A j).card := by
    intro u huU
    let sw : Equiv.Perm (Fin m) := Equiv.swap j u
    have hswU : ∀ w ∈ U, sw w ∈ U := by
      intro w hw
      by_cases hwj : w = j
      · subst hwj; dsimp only [sw]; rw [Equiv.swap_apply_left]; exact huU
      · by_cases hwu : w = u
        · subst hwu; dsimp only [sw]; rw [Equiv.swap_apply_right]; exact Finset.mem_insert_self j W
        · rw [Equiv.swap_apply_of_ne_of_ne hwj hwu]; exact hw
    refine Finset.card_nbij (fun π => π.trans sw) ?_ ?_ ?_
    · intro π hπ
      have hπ' := (Finset.mem_filter.mp hπ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hwU hwj => ?_⟩
      have hsw_ne : sw w ≠ u := by
        intro hEq
        apply hwj
        have : sw w = sw j := hEq.trans (Equiv.swap_apply_left j u).symm
        exact sw.injective this
      have hlt := hπ' (sw w) (hswU w hwU) hsw_ne
      simpa [sw, Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.swap_apply_left] using hlt
    · intro π₁ _ π₂ _ hEq
      apply Equiv.ext
      intro z
      apply sw.injective
      exact congrArg (fun e => e z) hEq
    · intro π hπ
      have hπ' := (Finset.mem_filter.mp hπ).2
      refine ⟨π.trans sw, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hwU hwu => ?_⟩
        have hsw_ne : sw w ≠ j := by
          intro hEq
          apply hwu
          have : sw w = sw u := hEq.trans (Equiv.swap_apply_right j u).symm
          exact sw.injective this
        have hlt := hπ' (sw w) (hswU w hwU) hsw_ne
        simpa [sw, Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.swap_apply_right] using hlt
      · ext z
        simp [sw]
  calc
    Fintype.card (Equiv.Perm (Fin m))
      = (Finset.univ : Finset (Equiv.Perm (Fin m))).card := (Finset.card_univ).symm
    _ ≤ (U.biUnion A).card := Finset.card_le_card hcover
    _ ≤ ∑ u ∈ U, (A u).card := Finset.card_biUnion_le
    _ = ∑ _u ∈ U, (A j).card := Finset.sum_congr rfl hcard_eq
    _ = U.card * (A j).card := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 3 * (A j).card := Nat.mul_le_mul_right _ hU_card
    _ = 3 * (Finset.univ.filter (fun π : Equiv.Perm (Fin m) =>
          ∀ w ∈ W, π.symm w < π.symm j)).card := by rw [hAj]

/-- Reverse Markov bound on random orderings `π : Equiv.Perm (Fin m)`: on any `cA` where `I₀` is
triangle-free in `msvGraph`, has at most `β k²` closed pairs, and has more than `m / 2` active
triangle rows, at least a `1/12` fraction of orderings `π` achieve at least `m / 12` `stepGood`
steps. -/
theorem card_perm_many_stepGood_ge {n N m k : ℕ} (hm : 12 ≤ m)
    {φA φB : Fin n → Fin N} {cA cB : Fin m → Fin N → Option (Fin 3)}
    {I₀ : Finset (Fin n)} {β : ℝ}
    (hcf : (msvGraph φA φB cA cB).CliqueFreeOn (I₀ : Set (Fin n)) 3)
    (hclosed : ((closedOffDiag (pullSets φA (activeSets cA)) I₀ ∪
      closedOffDiag (pullSets φB (activeSets cB)) I₀).card : ℝ) ≤ β * (k : ℝ) ^ 2)
    (hQA : m / 2 < (QA cA (I₀.image φA)).card)
    (τ : Fin m → Equiv.Perm {x : Fin n // x ∈ I₀}) :
    open scoped Classical in
    Fintype.card (Equiv.Perm (Fin m)) ≤
      12 * (Finset.univ.filter (fun π : Equiv.Perm (Fin m) =>
        m / 12 ≤ (Finset.univ.filter (fun t : Fin m =>
          stepGood φA φB cB I₀ β k cA τ π t)).card)).card := by
  classical
  let Y : Equiv.Perm (Fin m) → ℕ := fun π =>
    (Finset.univ.filter (fun t : Fin m => stepGood φA φB cB I₀ β k cA τ π t)).card
  let P : ℕ := Fintype.card (Equiv.Perm (Fin m))
  let K : ℕ := (Finset.univ.filter (fun π : Equiv.Perm (Fin m) => m / 12 ≤ Y π)).card
  -- Lower bound on 3 * ∑ π, Y π via double counting over j ∈ QA.
  have hsum_ge : (QA cA (I₀.image φA)).card * P ≤ 3 * ∑ π : Equiv.Perm (Fin m), Y π := by
    have hY_sum : ∑ π : Equiv.Perm (Fin m), Y π =
        ∑ j : Fin m, ∑ π : Equiv.Perm (Fin m),
          (if stepGood φA φB cB I₀ β k cA τ π (π.symm j) then 1 else 0) := by
      have h1 : ∀ π : Equiv.Perm (Fin m),
          Y π = ∑ j : Fin m, (if stepGood φA φB cB I₀ β k cA τ π (π.symm j) then 1 else 0) := by
        intro π
        dsimp only [Y]
        rw [Finset.card_filter]
        exact (Equiv.sum_comp π.symm (fun t =>
          if stepGood φA φB cB I₀ β k cA τ π t then 1 else 0)).symm
      simp_rw [h1]
      exact Finset.sum_comm
    rw [hY_sum, Finset.mul_sum]
    have hQA_le : ∑ j ∈ QA cA (I₀.image φA), P ≤
        ∑ j ∈ QA cA (I₀.image φA),
          3 * ∑ π : Equiv.Perm (Fin m),
            (if stepGood φA φB cB I₀ β k cA τ π (π.symm j) then 1 else 0) := by
      refine Finset.sum_le_sum fun j hj => ?_
      obtain ⟨W, hjW, hW, hgood⟩ := exists_witness_of_mem_QA hcf hclosed τ hj
      have hperm := card_perm_after_ge j W hjW hW
      have hsub : Finset.univ.filter (fun π : Equiv.Perm (Fin m) =>
          ∀ w ∈ W, π.symm w < π.symm j) ⊆
          Finset.univ.filter (fun π : Equiv.Perm (Fin m) =>
            stepGood φA φB cB I₀ β k cA τ π (π.symm j)) := by
        intro π hπ
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood π (Finset.mem_filter.mp hπ).2⟩
      have hcard_le := Finset.card_le_card hsub
      conv_rhs at hcard_le => rw [Finset.card_filter]
      exact le_trans hperm (Nat.mul_le_mul_left 3 hcard_le)
    have hsub_all : ∑ j ∈ QA cA (I₀.image φA),
          3 * ∑ π : Equiv.Perm (Fin m),
            (if stepGood φA φB cB I₀ β k cA τ π (π.symm j) then 1 else 0) ≤
        ∑ j : Fin m,
          3 * ∑ π : Equiv.Perm (Fin m),
            (if stepGood φA φB cB I₀ β k cA τ π (π.symm j) then 1 else 0) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    calc
      (QA cA (I₀.image φA)).card * P
        = ∑ _j ∈ QA cA (I₀.image φA), P := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := le_trans hQA_le hsub_all
  -- Upper bound on 12 * ∑ π, Y π via reverse Markov split at m / 12.
  have hsum_le : 12 * ∑ π : Equiv.Perm (Fin m), Y π ≤ P * m + K * (12 * m) := by
    rw [Finset.mul_sum]
    have hpt : ∀ π : Equiv.Perm (Fin m),
        12 * Y π ≤ m + (if m / 12 ≤ Y π then 12 * m else 0) := by
      intro π
      have hYle : Y π ≤ m := by
        simpa [Y] using Finset.card_le_univ (Finset.univ.filter (fun t : Fin m =>
          stepGood φA φB cB I₀ β k cA τ π t))
      split_ifs with h
      · omega
      · omega
    calc
      ∑ π : Equiv.Perm (Fin m), 12 * Y π
        ≤ ∑ π : Equiv.Perm (Fin m), (m + (if m / 12 ≤ Y π then 12 * m else 0)) :=
          Finset.sum_le_sum fun π _ => hpt π
      _ = (∑ _π : Equiv.Perm (Fin m), m) +
          (∑ π : Equiv.Perm (Fin m), if m / 12 ≤ Y π then 12 * m else 0) :=
          Finset.sum_add_distrib
      _ = P * m + K * (12 * m) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
            ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have h2m : 2 * m ≤ 4 * (QA cA (I₀.image φA)).card := by omega
  have h12 : 2 * m * P ≤ P * m + K * (12 * m) := by
    calc
      2 * m * P
        ≤ 4 * (QA cA (I₀.image φA)).card * P := Nat.mul_le_mul_right P h2m
      _ = 4 * ((QA cA (I₀.image φA)).card * P) := by ring
      _ ≤ 4 * (3 * ∑ π : Equiv.Perm (Fin m), Y π) := Nat.mul_le_mul_left 4 hsum_ge
      _ = 12 * ∑ π : Equiv.Perm (Fin m), Y π := by ring
      _ ≤ P * m + K * (12 * m) := hsum_le
  have hm_pos : 0 < m := by omega
  have hcancel : m * P ≤ m * (12 * K) := by nlinarith
  exact Nat.le_of_mul_le_mul_left hcancel hm_pos

/-! ### 4. Inductive Chain-Rule Bound and Main Theorem (Lemma 3.4) -/

/-- Explicit equivalence splitting `Fin m → α` into coordinate `j₀` and the remaining coordinates. -/
def splitAt {m : ℕ} {α : Type*} (j₀ : Fin m) :
    (Fin m → α) ≃ α × ({i : Fin m // i ≠ j₀} → α) where
  toFun f := (f j₀, fun i => f i.1)
  invFun p i := if h : i = j₀ then p.1 else p.2 ⟨i, h⟩
  left_inv f := by
    funext i
    by_cases h : i = j₀
    · subst h; simp
    · simp [h]
  right_inv p := by
    rcases p with ⟨x, g⟩
    ext
    · simp
    · rename_i i
      simp [i.2]

/-- Chain-rule bound for a fixed ordering `π : Equiv.Perm (Fin m)` and a fixed subset `R ⊆ Fin m`
contained in `{0, ..., s - 1}`. -/
theorem sum_all_stepGood_le {n N m k : ℕ} (hk : 2 ≤ k)
    {p β : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hβ : 0 ≤ β)
    (φA φB : Fin n → Fin N)
    (cB : Fin m → Fin N → Option (Fin 3))
    (I₀ : Finset (Fin n)) (hI₀ : I₀.card = k)
    (hinj : Set.InjOn φA (I₀ : Set (Fin n)))
    (π : Equiv.Perm (Fin m)) :
    ∀ s : ℕ, s ≤ m →
      ∀ R : Finset (Fin m), (∀ t ∈ R, t.val < s) →
        open scoped Classical in
        ∑ cA : Fin m → Fin N → Option (Fin 3),
          ∑ τ : Fin m → Equiv.Perm {x : Fin n // x ∈ I₀},
            (if ∀ t ∈ R, stepGood φA φB cB I₀ β k cA τ π t then matWeight p cA else 0)
        ≤ (Fintype.card (Equiv.Perm {x : Fin n // x ∈ I₀}) : ℝ) ^ m * (6 * β) ^ R.card := by
  classical
  let G := Equiv.Perm {x : Fin n // x ∈ I₀}
  let g : ℕ := Fintype.card G
  intro s
  induction s with
  | zero =>
    intro _ R hR
    have hR0 : R = ∅ := by
      ext t
      simp only [Finset.notMem_empty, iff_false]
      intro ht
      exact Nat.not_lt_zero t.val (hR t ht)
    subst hR0
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, ↓reduceIte,
      Finset.card_empty, pow_zero, mul_one]
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, sum_matWeight p m N, mul_one]
    push_cast
    exact le_rfl
  | succ s ih =>
    intro hsm R hR
    let t₀ : Fin m := ⟨s, by omega⟩
    by_cases ht₀ : t₀ ∈ R
    · let R' : Finset (Fin m) := R.erase t₀
      have hR'_lt : ∀ t ∈ R', t.val < s := by
        intro t ht
        have hne : t ≠ t₀ := (Finset.mem_erase.mp ht).1
        have hlt : t.val < s + 1 := hR t (Finset.mem_of_mem_erase ht)
        have hval_ne : t.val ≠ s := fun h => hne (Fin.ext h)
        omega
      have hR_card : R.card = R'.card + 1 := (Finset.card_erase_add_one ht₀).symm
      let j₀ : Fin m := π t₀
      let defaultRow : Fin N → Option (Fin 3) := fun _ => none
      let defaultPerm : G := Equiv.refl _
      -- Split both cA and τ at coordinate j₀.
      have hsplit_lhs :
          ∑ cA : Fin m → Fin N → Option (Fin 3),
            ∑ τ : Fin m → G,
              (if ∀ t ∈ R, stepGood φA φB cB I₀ β k cA τ π t then matWeight p cA else 0) =
          ∑ cRest : {i : Fin m // i ≠ j₀} → (Fin N → Option (Fin 3)),
            ∑ τRest : {i : Fin m // i ≠ j₀} → G,
              ∑ r : Fin N → Option (Fin 3),
                ∑ τ₀ : G,
                  (if ∀ t ∈ R, stepGood φA φB cB I₀ β k
                      ((splitAt j₀).symm (r, cRest))
                      ((splitAt j₀).symm (τ₀, τRest)) π t
                    then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) := by
        rw [← Equiv.sum_comp (splitAt j₀).symm, Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun cRest _ => ?_
        have hinner : ∀ r : Fin N → Option (Fin 3),
            ∑ τ : Fin m → G,
              (if ∀ t ∈ R, stepGood φA φB cB I₀ β k ((splitAt j₀).symm (r, cRest)) τ π t
                then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) =
            ∑ τRest : {i : Fin m // i ≠ j₀} → G, ∑ τ₀ : G,
              (if ∀ t ∈ R, stepGood φA φB cB I₀ β k
                  ((splitAt j₀).symm (r, cRest))
                  ((splitAt j₀).symm (τ₀, τRest)) π t
                then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) := by
          intro r
          rw [← Equiv.sum_comp (splitAt j₀).symm, Fintype.sum_prod_type_right]
        simp_rw [hinner]
        exact Finset.sum_comm
      have hsplit_rhs :
          ∑ cA : Fin m → Fin N → Option (Fin 3),
            ∑ τ : Fin m → G,
              (if ∀ t ∈ R', stepGood φA φB cB I₀ β k cA τ π t then matWeight p cA else 0) =
          ∑ cRest : {i : Fin m // i ≠ j₀} → (Fin N → Option (Fin 3)),
            ∑ τRest : {i : Fin m // i ≠ j₀} → G,
              ∑ r : Fin N → Option (Fin 3),
                ∑ τ₀ : G,
                  (if ∀ t ∈ R', stepGood φA φB cB I₀ β k
                      ((splitAt j₀).symm (r, cRest))
                      ((splitAt j₀).symm (τ₀, τRest)) π t
                    then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) := by
        rw [← Equiv.sum_comp (splitAt j₀).symm, Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun cRest _ => ?_
        have hinner : ∀ r : Fin N → Option (Fin 3),
            ∑ τ : Fin m → G,
              (if ∀ t ∈ R', stepGood φA φB cB I₀ β k ((splitAt j₀).symm (r, cRest)) τ π t
                then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) =
            ∑ τRest : {i : Fin m // i ≠ j₀} → G, ∑ τ₀ : G,
              (if ∀ t ∈ R', stepGood φA φB cB I₀ β k
                  ((splitAt j₀).symm (r, cRest))
                  ((splitAt j₀).symm (τ₀, τRest)) π t
                then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) := by
          intro r
          rw [← Equiv.sum_comp (splitAt j₀).symm, Fintype.sum_prod_type_right]
        simp_rw [hinner]
        exact Finset.sum_comm
      -- Bound the inner (r, τ₀)-sum for each fixed (cRest, τRest).
      have hinner_le :
          ∀ cRest : {i : Fin m // i ≠ j₀} → (Fin N → Option (Fin 3)),
          ∀ τRest : {i : Fin m // i ≠ j₀} → G,
          ∑ r : Fin N → Option (Fin 3),
            ∑ τ₀ : G,
              (if ∀ t ∈ R, stepGood φA φB cB I₀ β k
                  ((splitAt j₀).symm (r, cRest))
                  ((splitAt j₀).symm (τ₀, τRest)) π t
                then matWeight p ((splitAt j₀).symm (r, cRest)) else 0)
          ≤ (6 * β) *
            ∑ r : Fin N → Option (Fin 3),
              ∑ τ₀ : G,
                (if ∀ t ∈ R', stepGood φA φB cB I₀ β k
                    ((splitAt j₀).symm (r, cRest))
                    ((splitAt j₀).symm (τ₀, τRest)) π t
                  then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) := by
        intro cRest τRest
        let cRef := (splitAt j₀).symm (defaultRow, cRest)
        let τRef := (splitAt j₀).symm (defaultPerm, τRest)
        let X₀ : Finset (Fin n × Fin n) := prefixX φA φB cB I₀ cRef π t₀
        let restW : ℝ := ∏ i ∈ Finset.univ.erase j₀, rowWeight p (cRef i)
        have hrestW_nn : 0 ≤ restW :=
          Finset.prod_nonneg fun i _ => rowWeight_nonneg hp0 hp1 (cRef i)
        have hmat_factor : ∀ r : Fin N → Option (Fin 3),
            matWeight p ((splitAt j₀).symm (r, cRest)) = rowWeight p r * restW := by
          intro r
          unfold matWeight
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
          have hj0 : (splitAt j₀).symm (r, cRest) j₀ = r := by simp [splitAt]
          rw [hj0]
          congr 1
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne : i ≠ j₀ := (Finset.mem_erase.mp hi).1
          simp [cRef, splitAt, hne]
        have hprefix_indep : ∀ r : Fin N → Option (Fin 3),
            prefixX φA φB cB I₀ ((splitAt j₀).symm (r, cRest)) π t₀ = X₀ := by
          intro r
          refine prefixX_congr φA φB cB I₀ π t₀ fun u hu => ?_
          have hne : π u ≠ j₀ := fun hEq => ne_of_lt hu (π.injective hEq)
          simp [cRef, splitAt, hne]
        have hR'_indep : ∀ r : Fin N → Option (Fin 3), ∀ τ₀ : G,
            (∀ t ∈ R', stepGood φA φB cB I₀ β k
              ((splitAt j₀).symm (r, cRest)) ((splitAt j₀).symm (τ₀, τRest)) π t) ↔
            (∀ t ∈ R', stepGood φA φB cB I₀ β k cRef τRef π t) := by
          intro r τ₀
          refine forall₂_congr fun t ht => ?_
          have ht_lt : t < t₀ := Fin.mk_lt_mk.mpr (hR'_lt t ht)
          refine stepGood_congr φA φB cB I₀ β k π t (fun u hu => ?_) ?_
          · have hult : u < t₀ := lt_of_le_of_lt hu ht_lt
            have hne : π u ≠ j₀ := fun hEq => ne_of_lt hult (π.injective hEq)
            simp [cRef, splitAt, hne]
          · have hne : π t ≠ j₀ := fun hEq => ne_of_lt ht_lt (π.injective hEq)
            simp [τRef, splitAt, hne]
        have hR_iff : ∀ r : Fin N → Option (Fin 3), ∀ τ₀ : G,
            (∀ t ∈ R, stepGood φA φB cB I₀ β k
              ((splitAt j₀).symm (r, cRest)) ((splitAt j₀).symm (τ₀, τRest)) π t) ↔
            ((∀ t ∈ R', stepGood φA φB cB I₀ β k cRef τRef π t) ∧
              ((X₀.card : ℝ) ≤ β * (k : ℝ) ^ 2 ∧ triHits φA I₀ r τ₀ X₀)) := by
          intro r τ₀
          have hmem_R : ∀ t : Fin m, t ∈ R ↔ t = t₀ ∨ t ∈ R' := by
            intro t
            simp only [R', Finset.mem_erase]
            constructor
            · intro ht; by_cases h : t = t₀ <;> simp [h, ht]
            · rintro (rfl | ⟨_, ht⟩); exact ht₀; exact ht
          have hsplit_all :
              (∀ t ∈ R, stepGood φA φB cB I₀ β k
                ((splitAt j₀).symm (r, cRest)) ((splitAt j₀).symm (τ₀, τRest)) π t) ↔
              (∀ t ∈ R', stepGood φA φB cB I₀ β k
                ((splitAt j₀).symm (r, cRest)) ((splitAt j₀).symm (τ₀, τRest)) π t) ∧
              stepGood φA φB cB I₀ β k
                ((splitAt j₀).symm (r, cRest)) ((splitAt j₀).symm (τ₀, τRest)) π t₀ := by
            constructor
            · intro h
              exact ⟨fun t ht => h t (Finset.mem_of_mem_erase ht), h t₀ ht₀⟩
            · rintro ⟨h1, h2⟩ t ht
              rcases (hmem_R t).mp ht with rfl | ht'
              · exact h2
              · exact h1 t ht'
          rw [hsplit_all, hR'_indep r τ₀]
          unfold stepGood
          have hr0 : (splitAt j₀).symm (r, cRest) (π t₀) = r := by
            change (splitAt j₀).symm (r, cRest) j₀ = r; simp [splitAt]
          have hτ0 : (splitAt j₀).symm (τ₀, τRest) (π t₀) = τ₀ := by
            change (splitAt j₀).symm (τ₀, τRest) j₀ = τ₀; simp [splitAt]
          rw [hprefix_indep r, hr0, hτ0]
        by_cases hPrest : ∀ t ∈ R', stepGood φA φB cB I₀ β k cRef τRef π t
        · -- Evaluate the RHS sum when P_rest holds.
          have hrhs_eq :
              ∑ r : Fin N → Option (Fin 3), ∑ τ₀ : G,
                (if ∀ t ∈ R', stepGood φA φB cB I₀ β k
                    ((splitAt j₀).symm (r, cRest))
                    ((splitAt j₀).symm (τ₀, τRest)) π t
                  then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) =
              restW * (g : ℝ) := by
            have hterm : ∀ r : Fin N → Option (Fin 3), ∀ τ₀ : G,
                (if ∀ t ∈ R', stepGood φA φB cB I₀ β k
                    ((splitAt j₀).symm (r, cRest))
                    ((splitAt j₀).symm (τ₀, τRest)) π t
                  then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) =
                rowWeight p r * restW := by
              intro r τ₀
              rw [ite_eq_left ((hR'_indep r τ₀).mpr hPrest), hmat_factor r]
            simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← Finset.mul_sum, ← Finset.sum_mul, sum_rowWeight p N, one_mul]
            ring
          rw [hrhs_eq]
          by_cases hXcard : (X₀.card : ℝ) ≤ β * (k : ℝ) ^ 2
          · have hlhs_eq :
                ∑ r : Fin N → Option (Fin 3), ∑ τ₀ : G,
                  (if ∀ t ∈ R, stepGood φA φB cB I₀ β k
                      ((splitAt j₀).symm (r, cRest))
                      ((splitAt j₀).symm (τ₀, τRest)) π t
                    then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) =
                restW * ∑ τ₀ : G, ∑ r : Fin N → Option (Fin 3),
                  (if triHits φA I₀ r τ₀ X₀ then rowWeight p r else 0) := by
              have hterm : ∀ r : Fin N → Option (Fin 3), ∀ τ₀ : G,
                  (if ∀ t ∈ R, stepGood φA φB cB I₀ β k
                      ((splitAt j₀).symm (r, cRest))
                      ((splitAt j₀).symm (τ₀, τRest)) π t
                    then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) =
                  restW * (if triHits φA I₀ r τ₀ X₀ then rowWeight p r else 0) := by
                intro r τ₀
                simp only [hR_iff r τ₀]
                rw [hmat_factor r]
                by_cases hhit : triHits φA I₀ r τ₀ X₀
                · rw [ite_eq_left ⟨hPrest, hXcard, hhit⟩, ite_eq_left hhit]
                  ring
                · rw [ite_eq_right (fun h => hhit h.2.2), ite_eq_right hhit, mul_zero]
              simp_rw [hterm]
              rw [Finset.sum_comm]
              simp_rw [← Finset.mul_sum]
            rw [hlhs_eq]
            have hstep := sum_triHits_le hk hp0 hp1 hI₀ hinj
              (prefixX_subset_offDiag φA φB cB I₀ cRef π t₀)
              (fun _ _ h => prefixX_symm φA φB cB I₀ cRef π t₀ h) hXcard
            have hmul := mul_le_mul_of_nonneg_left hstep hrestW_nn
            linarith
          · have hlhs_zero :
                ∑ r : Fin N → Option (Fin 3), ∑ τ₀ : G,
                  (if ∀ t ∈ R, stepGood φA φB cB I₀ β k
                      ((splitAt j₀).symm (r, cRest))
                      ((splitAt j₀).symm (τ₀, τRest)) π t
                    then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) = 0 := by
              refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun τ₀ _ => ?_
              simp only [hR_iff r τ₀, hXcard, false_and, and_false, ↓reduceIte]
            rw [hlhs_zero]
            exact mul_nonneg (by linarith) (mul_nonneg hrestW_nn (Nat.cast_nonneg g))
        · have hlhs_zero :
              ∑ r : Fin N → Option (Fin 3), ∑ τ₀ : G,
                (if ∀ t ∈ R, stepGood φA φB cB I₀ β k
                    ((splitAt j₀).symm (r, cRest))
                    ((splitAt j₀).symm (τ₀, τRest)) π t
                  then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) = 0 := by
            refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun τ₀ _ => ?_
            simp only [hR_iff r τ₀, hPrest, false_and, ↓reduceIte]
          have hrhs_zero :
              ∑ r : Fin N → Option (Fin 3), ∑ τ₀ : G,
                (if ∀ t ∈ R', stepGood φA φB cB I₀ β k
                    ((splitAt j₀).symm (r, cRest))
                    ((splitAt j₀).symm (τ₀, τRest)) π t
                  then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) = 0 := by
            refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun τ₀ _ => ?_
            rw [ite_eq_right (mt (hR'_indep r τ₀).mp hPrest)]
          rw [hlhs_zero, hrhs_zero, mul_zero]
      -- Assemble via IH on R'.
      have hih := ih (by omega) R' hR'_lt
      calc
        ∑ cA : Fin m → Fin N → Option (Fin 3),
          ∑ τ : Fin m → G,
            (if ∀ t ∈ R, stepGood φA φB cB I₀ β k cA τ π t then matWeight p cA else 0)
          = ∑ cRest, ∑ τRest, ∑ r, ∑ τ₀,
              (if ∀ t ∈ R, stepGood φA φB cB I₀ β k
                  ((splitAt j₀).symm (r, cRest))
                  ((splitAt j₀).symm (τ₀, τRest)) π t
                then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) := hsplit_lhs
        _ ≤ ∑ cRest, ∑ τRest, (6 * β) * ∑ r, ∑ τ₀,
              (if ∀ t ∈ R', stepGood φA φB cB I₀ β k
                  ((splitAt j₀).symm (r, cRest))
                  ((splitAt j₀).symm (τ₀, τRest)) π t
                then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) :=
              Finset.sum_le_sum fun cRest _ => Finset.sum_le_sum fun τRest _ =>
                hinner_le cRest τRest
        _ = (6 * β) * ∑ cRest, ∑ τRest, ∑ r, ∑ τ₀,
              (if ∀ t ∈ R', stepGood φA φB cB I₀ β k
                  ((splitAt j₀).symm (r, cRest))
                  ((splitAt j₀).symm (τ₀, τRest)) π t
                then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun cRest _ => (Finset.mul_sum _ _ _).symm
        _ = (6 * β) * ∑ cA : Fin m → Fin N → Option (Fin 3),
              ∑ τ : Fin m → G,
                (if ∀ t ∈ R', stepGood φA φB cB I₀ β k cA τ π t then matWeight p cA else 0) := by
              rw [hsplit_rhs]
        _ ≤ (6 * β) * ((g : ℝ) ^ m * (6 * β) ^ R'.card) :=
              mul_le_mul_of_nonneg_left hih (by linarith)
        _ = (g : ℝ) ^ m * (6 * β) ^ R.card := by
              rw [hR_card, pow_succ]
              ring
    · refine ih (by omega) R fun t ht => ?_
      have hlt : t.val < s + 1 := hR t ht
      have hne : t ≠ t₀ := fun h => ht₀ (h ▸ ht)
      have hval_ne : t.val ≠ s := fun h => hne (Fin.ext h)
      omega

/-- Union bound over `m / 12`-subsets for a fixed ordering `π : Equiv.Perm (Fin m)`. -/
theorem sum_many_stepGood_le {n N m k : ℕ} (hk : 2 ≤ k) (hm : 12 ≤ m)
    {p β : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hβ : 0 ≤ β)
    (φA φB : Fin n → Fin N)
    (cB : Fin m → Fin N → Option (Fin 3))
    (I₀ : Finset (Fin n)) (hI₀ : I₀.card = k)
    (hinj : Set.InjOn φA (I₀ : Set (Fin n)))
    (π : Equiv.Perm (Fin m)) :
    open scoped Classical in
    ∑ cA : Fin m → Fin N → Option (Fin 3),
      ∑ τ : Fin m → Equiv.Perm {x : Fin n // x ∈ I₀},
        (if m / 12 ≤ (Finset.univ.filter (fun t : Fin m =>
            stepGood φA φB cB I₀ β k cA τ π t)).card
          then matWeight p cA else 0)
    ≤ (Fintype.card (Equiv.Perm {x : Fin n // x ∈ I₀}) : ℝ) ^ m *
        (Real.exp 1 * (m : ℝ) / ((m / 12 : ℕ) : ℝ) * (6 * β)) ^ (m / 12) := by
  classical
  let G := Equiv.Perm {x : Fin n // x ∈ I₀}
  let g : ℕ := Fintype.card G
  let r : ℕ := m / 12
  have hr1 : 1 ≤ r := by omega
  have hpoint : ∀ cA : Fin m → Fin N → Option (Fin 3), ∀ τ : Fin m → G,
      (if r ≤ (Finset.univ.filter (fun t : Fin m =>
          stepGood φA φB cB I₀ β k cA τ π t)).card
        then matWeight p cA else 0) ≤
      ∑ R ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
        (if ∀ t ∈ R, stepGood φA φB cB I₀ β k cA τ π t then matWeight p cA else 0) := by
    intro cA τ
    have hnn : 0 ≤ matWeight p cA := matWeight_nonneg hp0 hp1 cA
    split_ifs with hcard
    · obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hcard
      have hRmem : R ∈ (Finset.univ : Finset (Fin m)).powersetCard r :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ R, hRcard⟩
      have hRall : ∀ t ∈ R, stepGood φA φB cB I₀ β k cA τ π t :=
        fun t ht => (Finset.mem_filter.mp (hRsub ht)).2
      calc
        matWeight p cA
          = (if ∀ t ∈ R, stepGood φA φB cB I₀ β k cA τ π t then matWeight p cA else 0) :=
            (ite_eq_left hRall).symm
        _ ≤ ∑ R' ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
              (if ∀ t ∈ R', stepGood φA φB cB I₀ β k cA τ π t then matWeight p cA else 0) :=
            Finset.single_le_sum
              (f := fun R' => if ∀ t ∈ R', stepGood φA φB cB I₀ β k cA τ π t then matWeight p cA else 0)
              (fun _ _ => by split_ifs <;> linarith) hRmem
    · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
  have hchoose := choose_le_mul_div_pow m r hr1
  calc
    ∑ cA : Fin m → Fin N → Option (Fin 3),
      ∑ τ : Fin m → G,
        (if r ≤ (Finset.univ.filter (fun t : Fin m =>
            stepGood φA φB cB I₀ β k cA τ π t)).card
          then matWeight p cA else 0)
      ≤ ∑ cA : Fin m → Fin N → Option (Fin 3),
          ∑ τ : Fin m → G,
            ∑ R ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
              (if ∀ t ∈ R, stepGood φA φB cB I₀ β k cA τ π t then matWeight p cA else 0) :=
        Finset.sum_le_sum fun cA _ => Finset.sum_le_sum fun τ _ => hpoint cA τ
    _ = ∑ cA : Fin m → Fin N → Option (Fin 3),
          ∑ R ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
            ∑ τ : Fin m → G,
              (if ∀ t ∈ R, stepGood φA φB cB I₀ β k cA τ π t then matWeight p cA else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ R ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
          ∑ cA : Fin m → Fin N → Option (Fin 3),
            ∑ τ : Fin m → G,
              (if ∀ t ∈ R, stepGood φA φB cB I₀ β k cA τ π t then matWeight p cA else 0) :=
        Finset.sum_comm
    _ ≤ ∑ R ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
          (g : ℝ) ^ m * (6 * β) ^ r := by
        refine Finset.sum_le_sum fun R hR => ?_
        have hRcard : R.card = r := (Finset.mem_powersetCard.mp hR).2
        rw [← hRcard]
        exact sum_all_stepGood_le hk hp0 hp1 hβ φA φB cB I₀ hI₀ hinj π m le_rfl R
          (fun t _ => t.isLt)
    _ = (m.choose r : ℝ) * ((g : ℝ) ^ m * (6 * β) ^ r) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
    _ ≤ (Real.exp 1 * (m : ℝ) / (r : ℝ)) ^ r * ((g : ℝ) ^ m * (6 * β) ^ r) :=
        mul_le_mul_of_nonneg_right hchoose
          (mul_nonneg (pow_nonneg (Nat.cast_nonneg g) m) (pow_nonneg (by linarith) r))
    _ = (g : ℝ) ^ m * (Real.exp 1 * (m : ℝ) / (r : ℝ) * (6 * β)) ^ r := by
        rw [mul_pow]
        ring

/-- Main theorem (Lemma 3.4 + Claim 4.2): probability bound on the joint event that `I₀` is
triangle-free in `msvGraph` and has at most `β k²` closed off-diagonal pairs. -/
theorem prob_closed_and_triangleFree_le
    {n N m k : ℕ} (hk : 2 ≤ k) (hm : 12 ≤ m)
    {p q β : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hβ : 0 ≤ β)
    (φA φB : Fin n → Fin N)
    (cB : Fin m → Fin N → Option (Fin 3))
    (I₀ : Finset (Fin n)) (hI₀ : I₀.card = k)
    (hinj : Set.InjOn φA (I₀ : Set (Fin n)))
    (hmiss : 3 * (1 - p / 3) ^ k ≤ q)
    (hq_exp : 4 * q ≤ Real.exp (-2)) :
    open scoped Classical in
    ∑ cA : Fin m → Fin N → Option (Fin 3),
      (if (msvGraph φA φB cA cB).CliqueFreeOn (I₀ : Set (Fin n)) 3 ∧
          ((closedOffDiag (pullSets φA (activeSets cA)) I₀ ∪
            closedOffDiag (pullSets φB (activeSets cB)) I₀).card : ℝ) ≤ β * (k : ℝ) ^ 2
        then matWeight p cA else 0)
    ≤ Real.exp (-(m : ℝ)) +
      12 * (Real.exp 1 * (m : ℝ) / ((m / 12 : ℕ) : ℝ) * (6 * β)) ^ (m / 12) := by
  classical
  let T : Finset (Fin N) := I₀.image φA
  have hT_card : T.card = k := by
    rw [Finset.card_image_of_injOn hinj, hI₀]
  let Good : (Fin m → Fin N → Option (Fin 3)) → Prop := fun cA =>
    (msvGraph φA φB cA cB).CliqueFreeOn (I₀ : Set (Fin n)) 3 ∧
    ((closedOffDiag (pullSets φA (activeSets cA)) I₀ ∪
      closedOffDiag (pullSets φB (activeSets cB)) I₀).card : ℝ) ≤ β * (k : ℝ) ^ 2 ∧
    m / 2 < (QA cA T).card
  -- Step 1: Split into `(QA cA T).card ≤ m / 2` and `Good cA`.
  have hsplit :
      ∑ cA : Fin m → Fin N → Option (Fin 3),
        (if (msvGraph φA φB cA cB).CliqueFreeOn (I₀ : Set (Fin n)) 3 ∧
            ((closedOffDiag (pullSets φA (activeSets cA)) I₀ ∪
              closedOffDiag (pullSets φB (activeSets cB)) I₀).card : ℝ) ≤ β * (k : ℝ) ^ 2
          then matWeight p cA else 0)
      ≤ (∑ cA : Fin m → Fin N → Option (Fin 3),
            (if (QA cA T).card ≤ m / 2 then matWeight p cA else 0)) +
        (∑ cA : Fin m → Fin N → Option (Fin 3),
            (if Good cA then matWeight p cA else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun cA _ => ?_
    have hnn : 0 ≤ matWeight p cA := matWeight_nonneg hp0 hp1 cA
    by_cases hqa : (QA cA T).card ≤ m / 2
    · by_cases hmain : (msvGraph φA φB cA cB).CliqueFreeOn (I₀ : Set (Fin n)) 3 ∧
          ((closedOffDiag (pullSets φA (activeSets cA)) I₀ ∪
            closedOffDiag (pullSets φB (activeSets cB)) I₀).card : ℝ) ≤ β * (k : ℝ) ^ 2
      · have hnotG : ¬ Good cA := fun hG => not_lt_of_ge hqa hG.2.2
        simp [hmain, hqa, hnotG]
      · simp only [hmain, ↓reduceIte, hqa]
        split_ifs <;> linarith
    · have hgt : m / 2 < (QA cA T).card := lt_of_not_ge hqa
      by_cases hmain : (msvGraph φA φB cA cB).CliqueFreeOn (I₀ : Set (Fin n)) 3 ∧
          ((closedOffDiag (pullSets φA (activeSets cA)) I₀ ∪
            closedOffDiag (pullSets φB (activeSets cB)) I₀).card : ℝ) ≤ β * (k : ℝ) ^ 2
      · have hG : Good cA := ⟨hmain.1, hmain.2, hgt⟩
        simp [hmain, hqa, hG]
      · have hnotG : ¬ Good cA := fun hG => hmain ⟨hG.1, hG.2.1⟩
        simp [hmain, hqa, hnotG]
  -- Step 2: Bound the small-QA part via Lemma 4.1 (`prob_QA_small_le`).
  have hpart1 :
      ∑ cA : Fin m → Fin N → Option (Fin 3),
        (if (QA cA T).card ≤ m / 2 then matWeight p cA else 0) ≤ Real.exp (-(m : ℝ)) := by
    refine prob_QA_small_le hp0 hp1 hq0 hq1 T ?_ hq_exp
    rwa [hT_card]
  -- Step 3: Bound the Good part by averaging over τ and π.
  have hpart2 :
      ∑ cA : Fin m → Fin N → Option (Fin 3), (if Good cA then matWeight p cA else 0) ≤
        12 * (Real.exp 1 * (m : ℝ) / ((m / 12 : ℕ) : ℝ) * (6 * β)) ^ (m / 12) := by
    let G := Equiv.Perm {x : Fin n // x ∈ I₀}
    let g : ℕ := Fintype.card G
    let P : ℕ := Fintype.card (Equiv.Perm (Fin m))
    have hgmP_pos : (0 : ℝ) < (g : ℝ) ^ m * (P : ℝ) := by
      have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast Fintype.card_pos (α := G)
      have hP_pos : (0 : ℝ) < (P : ℝ) := by
        exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin m))
      exact mul_pos (pow_pos hg_pos m) hP_pos
    have hmul :
        ((g : ℝ) ^ m * (P : ℝ)) *
          (∑ cA : Fin m → Fin N → Option (Fin 3), (if Good cA then matWeight p cA else 0)) ≤
        ((g : ℝ) ^ m * (P : ℝ)) *
          (12 * (Real.exp 1 * (m : ℝ) / ((m / 12 : ℕ) : ℝ) * (6 * β)) ^ (m / 12)) := by
      calc
        ((g : ℝ) ^ m * (P : ℝ)) *
            (∑ cA : Fin m → Fin N → Option (Fin 3), (if Good cA then matWeight p cA else 0))
          = ∑ cA : Fin m → Fin N → Option (Fin 3),
              ∑ _τ : Fin m → G, (if Good cA then (P : ℝ) * matWeight p cA else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun cA _ => ?_
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                nsmul_eq_mul]
              split_ifs <;> push_cast <;> ring
        _ ≤ ∑ cA : Fin m → Fin N → Option (Fin 3),
              ∑ τ : Fin m → G,
                12 * ∑ π : Equiv.Perm (Fin m),
                  (if m / 12 ≤ (Finset.univ.filter (fun t : Fin m =>
                      stepGood φA φB cB I₀ β k cA τ π t)).card
                    then matWeight p cA else 0) := by
              refine Finset.sum_le_sum fun cA _ => Finset.sum_le_sum fun τ _ => ?_
              have hnn : 0 ≤ matWeight p cA := matWeight_nonneg hp0 hp1 cA
              split_ifs with hG
              · have hrm := card_perm_many_stepGood_ge hm hG.1 hG.2.1 hG.2.2 τ
                have hrmR : (P : ℝ) ≤
                    12 * ((Finset.univ.filter (fun π : Equiv.Perm (Fin m) =>
                      m / 12 ≤ (Finset.univ.filter (fun t : Fin m =>
                        stepGood φA φB cB I₀ β k cA τ π t)).card)).card : ℝ) := by
                  exact_mod_cast hrm
                have hsum_eq :
                    ∑ π : Equiv.Perm (Fin m),
                      (if m / 12 ≤ (Finset.univ.filter (fun t : Fin m =>
                          stepGood φA φB cB I₀ β k cA τ π t)).card
                        then matWeight p cA else 0) =
                    ((Finset.univ.filter (fun π : Equiv.Perm (Fin m) =>
                      m / 12 ≤ (Finset.univ.filter (fun t : Fin m =>
                        stepGood φA φB cB I₀ β k cA τ π t)).card)).card : ℝ) *
                      matWeight p cA := by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                rw [hsum_eq]
                have := mul_le_mul_of_nonneg_right hrmR hnn
                linarith
              · exact mul_nonneg (by norm_num)
                  (Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith)
        _ = 12 * ∑ π : Equiv.Perm (Fin m),
              ∑ cA : Fin m → Fin N → Option (Fin 3),
                ∑ τ : Fin m → G,
                  (if m / 12 ≤ (Finset.univ.filter (fun t : Fin m =>
                      stepGood φA φB cB I₀ β k cA τ π t)).card
                    then matWeight p cA else 0) := by
              have h1 : ∀ cA : Fin m → Fin N → Option (Fin 3),
                  ∑ τ : Fin m → G,
                    12 * ∑ π : Equiv.Perm (Fin m),
                      (if m / 12 ≤ (Finset.univ.filter (fun t : Fin m =>
                          stepGood φA φB cB I₀ β k cA τ π t)).card
                        then matWeight p cA else 0) =
                  12 * ∑ π : Equiv.Perm (Fin m),
                    ∑ τ : Fin m → G,
                      (if m / 12 ≤ (Finset.univ.filter (fun t : Fin m =>
                          stepGood φA φB cB I₀ β k cA τ π t)).card
                        then matWeight p cA else 0) := by
                intro cA
                rw [← Finset.mul_sum, Finset.sum_comm]
              simp_rw [h1]
              rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ 12 * ∑ _π : Equiv.Perm (Fin m),
              (g : ℝ) ^ m *
                (Real.exp 1 * (m : ℝ) / ((m / 12 : ℕ) : ℝ) * (6 * β)) ^ (m / 12) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ => ?_) (by norm_num)
              exact sum_many_stepGood_le hk hm hp0 hp1 hβ φA φB cB I₀ hI₀ hinj π
        _ = ((g : ℝ) ^ m * (P : ℝ)) *
              (12 * (Real.exp 1 * (m : ℝ) / ((m / 12 : ℕ) : ℝ) * (6 * β)) ^ (m / 12)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              ring
    exact le_of_mul_le_mul_left hmul hgmP_pos
  linarith

end Upper
end

/-! ### Upstream module `Erdos620/Section5Base.lean` -/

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
# Section 5 Probabilistic Base Lemmas for Erdős Problem 620

Self-contained probabilistic and combinatorial base lemmas for the Section 5
pseudorandomness properties in the upper bound for Erdős Problem 620:
- Bernoulli matrix measure `boolMatWeight` on `Fin m → Fin N → Bool`
- Exact subset probabilities and upper tail bounds (single set, independent rows/columns)
- Bipartition / max-cut lemma (`exists_bipartition_edges_ge`)
- Properties 5.0, 5.2, 5.3, and 5.6 (including the truncation witness and stars-and-bars count)
-/

namespace Upper

/-! ### 1. Boolean matrix product measure and tail bounds -/

/-- Product Bernoulli(`p`) weight on `m × N` Boolean matrices. -/
def boolMatWeight {m N : ℕ} (p : ℝ) (M : Fin m → Fin N → Bool) : ℝ :=
  ∏ i : Fin m, ∏ u : Fin N, if M i u then p else 1 - p

lemma boolMatWeight_nonneg {m N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (M : Fin m → Fin N → Bool) :
    0 ≤ boolMatWeight p M := by
  unfold boolMatWeight
  refine Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun u _ => ?_
  split_ifs <;> linarith

lemma boolMatWeight_transpose {m N : ℕ} (p : ℝ) (M : Fin m → Fin N → Bool) :
    boolMatWeight p (fun u i => M i u) = boolMatWeight p M := by
  unfold boolMatWeight
  exact Finset.prod_comm

/-- Exact probability that all entries in `E` are `true`. -/
lemma sum_boolMatWeight_true_on {m N : ℕ} (p : ℝ) (E : Finset (Fin m × Fin N)) :
    ∑ M : Fin m → Fin N → Bool,
      (if ∀ e ∈ E, M e.1 e.2 = true then boolMatWeight p M else 0) = p ^ E.card := by
  have hcur :
      ∑ M : Fin m → Fin N → Bool,
        (if ∀ e ∈ E, M e.1 e.2 = true then boolMatWeight p M else 0) =
      ∑ f : Fin m × Fin N → Bool,
        (if ∀ e ∈ E, f e = true then ∏ e : Fin m × Fin N, if f e then p else 1 - p else 0) := by
    symm
    refine Fintype.sum_equiv (Equiv.curry (Fin m) (Fin N) Bool) _ _ fun f => ?_
    simp only [Equiv.curry_apply, Function.curry_apply, boolMatWeight]
    congr 1
    · exact Fintype.prod_prod_type fun e : Fin m × Fin N => if f e then p else 1 - p
  rw [hcur]
  have hpt : ∀ f : Fin m × Fin N → Bool,
      (if ∀ e ∈ E, f e = true then ∏ e : Fin m × Fin N, if f e then p else 1 - p else 0) =
      ∏ e : Fin m × Fin N,
        if e ∈ E then (if f e then p else 0) else (if f e then p else 1 - p) := by
    intro f
    by_cases hf : ∀ e ∈ E, f e = true
    · rw [ite_eq_left hf]
      refine Finset.prod_congr rfl fun e _ => ?_
      by_cases he : e ∈ E
      · rw [ite_eq_left he, ite_eq_left (hf e he), ite_eq_left (hf e he)]
      · rw [ite_eq_right he]
    · rw [ite_eq_right hf]
      push Not at hf
      rcases hf with ⟨e₀, he₀E, hfe₀⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ e₀) ?_
      rw [ite_eq_left he₀E, ite_eq_right hfe₀]
  simp_rw [hpt]
  have hps := Fintype.prod_sum (fun (e : Fin m × Fin N) (b : Bool) =>
    if e ∈ E then (if b then p else 0) else (if b then p else 1 - p))
  rw [← hps]
  have hfactor : ∀ e : Fin m × Fin N,
      (∑ b : Bool, if e ∈ E then (if b then p else 0) else (if b then p else 1 - p)) =
      if e ∈ E then p else 1 := by
    intro e
    rw [Fintype.sum_bool]
    by_cases he : e ∈ E <;> simp [he]
  simp_rw [hfactor]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Generic finite union bound under `boolMatWeight`. -/
lemma sum_boolMatWeight_le_sum_of_exists {m N : ℕ} {α : Type*} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset α) (Q : (Fin m → Fin N → Bool) → Prop) {dQ : DecidablePred Q}
    (P : α → (Fin m → Fin N → Bool) → Prop) {dP : ∀ x, DecidablePred (P x)}
    (hcov : ∀ M, Q M → ∃ x ∈ S, P x M) :
    ∑ M : Fin m → Fin N → Bool, (if Q M then boolMatWeight p M else 0) ≤
      ∑ x ∈ S, ∑ M : Fin m → Fin N → Bool, (if P x M then boolMatWeight p M else 0) := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun M _ => ?_
  by_cases hQ : Q M
  · rw [ite_eq_left hQ]
    rcases hcov M hQ with ⟨x, hxS, hxP⟩
    calc
      boolMatWeight p M = (if P x M then boolMatWeight p M else 0) := by rw [ite_eq_left hxP]
      _ ≤ ∑ y ∈ S, (if P y M then boolMatWeight p M else 0) := by
        refine Finset.single_le_sum (f := fun y => if P y M then boolMatWeight p M else 0) ?_ hxS
        intro y _
        split_ifs
        · exact boolMatWeight_nonneg hp0 hp1 M
        · exact le_rfl
  · rw [ite_eq_right hQ]
    refine Finset.sum_nonneg fun y _ => ?_
    split_ifs
    · exact boolMatWeight_nonneg hp0 hp1 M
    · exact le_rfl

/-- Independent-row upper tail bound. -/
theorem sum_boolMatWeight_rows_count_ge_le {m N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (I : Finset (Fin m)) (a : Fin m → ℕ) (T : Finset (Fin N)) :
    ∑ M : Fin m → Fin N → Bool,
      (if ∀ i ∈ I, a i ≤ (T.filter (fun u => M i u = true)).card
        then boolMatWeight p M else 0) ≤
      ∏ i ∈ I, ((T.card.choose (a i) : ℝ) * p ^ (a i)) := by
  classical
  let Fam : Finset (Fin m → Finset (Fin N)) :=
    Fintype.piFinset fun i => if i ∈ I then T.powersetCard (a i) else {∅}
  let mkE : (Fin m → Finset (Fin N)) → Finset (Fin m × Fin N) :=
    fun F => I.biUnion fun i => (F i).image (Prod.mk i)
  have hcov : ∀ M : Fin m → Fin N → Bool,
      (∀ i ∈ I, a i ≤ (T.filter (fun u => M i u = true)).card) →
      ∃ F ∈ Fam, ∀ e ∈ mkE F, M e.1 e.2 = true := by
    intro M hM
    have hch : ∀ i : Fin m, ∃ s : Finset (Fin N),
        (i ∈ I → s ⊆ T.filter (fun u => M i u = true) ∧ s.card = a i) ∧
        (i ∉ I → s = ∅) := by
      intro i
      by_cases hi : i ∈ I
      · rcases Finset.exists_subset_card_eq (hM i hi) with ⟨s, hs1, hs2⟩
        exact ⟨s, fun _ => ⟨hs1, hs2⟩, fun h => absurd hi h⟩
      · exact ⟨∅, fun h => absurd h hi, fun _ => rfl⟩
    choose F hF1 hF2 using hch
    refine ⟨F, ?_, ?_⟩
    · simp only [Fam, Fintype.mem_piFinset]
      intro i
      by_cases hi : i ∈ I
      · rw [ite_eq_left hi, Finset.mem_powersetCard]
        exact ⟨(hF1 i hi).1.trans (Finset.filter_subset _ _), (hF1 i hi).2⟩
      · rw [ite_eq_right hi, Finset.mem_singleton]
        exact hF2 i hi
    · intro e he
      simp only [mkE, Finset.mem_biUnion, Finset.mem_image] at he
      rcases he with ⟨i, hi, u, hu, rfl⟩
      exact (Finset.mem_filter.mp ((hF1 i hi).1 hu)).2
  have hcardE : ∀ F ∈ Fam, (mkE F).card = ∑ i ∈ I, a i := by
    intro F hF
    simp only [Fam, Fintype.mem_piFinset] at hF
    have hdisj : Set.PairwiseDisjoint (↑I : Set (Fin m)) (fun i => (F i).image (Prod.mk i)) := by
      intro i _ j _ hij
      change Disjoint ((F i).image (Prod.mk i)) ((F j).image (Prod.mk j))
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_image.mp he1 with ⟨u1, _, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨u2, _, h⟩
      exact hij (Prod.mk.inj h).1.symm
    rw [Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    have hFi := hF i
    rw [ite_eq_left hi, Finset.mem_powersetCard] at hFi
    exact hFi.2
  have hcardFam : (Fam.card : ℝ) = ∏ i ∈ I, (T.card.choose (a i) : ℝ) := by
    have h1 : Fam.card = ∏ i : Fin m, (if i ∈ I then T.powersetCard (a i) else {∅}).card :=
      Fintype.card_piFinset _
    have h2 : Fam.card = ∏ i ∈ I, T.card.choose (a i) := by
      rw [h1]
      have hite : ∀ i : Fin m,
          (if i ∈ I then T.powersetCard (a i) else {∅}).card =
          if i ∈ I then T.card.choose (a i) else 1 := by
        intro i
        by_cases hi : i ∈ I
        · rw [ite_eq_left hi, ite_eq_left hi, Finset.card_powersetCard]
        · rw [ite_eq_right hi, ite_eq_right hi, Finset.card_singleton]
      simp_rw [hite]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext i
      simp
    rw [h2, Nat.cast_prod]
  calc
    ∑ M : Fin m → Fin N → Bool,
        (if ∀ i ∈ I, a i ≤ (T.filter (fun u => M i u = true)).card
          then boolMatWeight p M else 0)
      ≤ ∑ F ∈ Fam, ∑ M : Fin m → Fin N → Bool,
          (if ∀ e ∈ mkE F, M e.1 e.2 = true then boolMatWeight p M else 0) :=
        sum_boolMatWeight_le_sum_of_exists hp0 hp1 Fam _ _ hcov
    _ = ∑ F ∈ Fam, p ^ (∑ i ∈ I, a i) := by
        refine Finset.sum_congr rfl fun F hF => ?_
        rw [sum_boolMatWeight_true_on, hcardE F hF]
    _ = (Fam.card : ℝ) * p ^ (∑ i ∈ I, a i) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (∏ i ∈ I, (T.card.choose (a i) : ℝ)) * (∏ i ∈ I, p ^ (a i)) := by
        rw [hcardFam, Finset.prod_pow_eq_pow_sum]
    _ = ∏ i ∈ I, ((T.card.choose (a i) : ℝ) * p ^ (a i)) := by
        rw [← Finset.prod_mul_distrib]

/-- Independent-column upper tail bound (transpose of `sum_boolMatWeight_rows_count_ge_le`). -/
theorem sum_boolMatWeight_cols_count_ge_le {m N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (D : Finset (Fin N)) (a : Fin N → ℕ) (Hset : Finset (Fin m)) :
    ∑ M : Fin m → Fin N → Bool,
      (if ∀ u ∈ D, a u ≤ (Hset.filter (fun i => M i u = true)).card
        then boolMatWeight p M else 0) ≤
      ∏ u ∈ D, ((Hset.card.choose (a u) : ℝ) * p ^ (a u)) := by
  have heq :
      ∑ M : Fin m → Fin N → Bool,
        (if ∀ u ∈ D, a u ≤ (Hset.filter (fun i => M i u = true)).card
          then boolMatWeight p M else 0) =
      ∑ M' : Fin N → Fin m → Bool,
        (if ∀ u ∈ D, a u ≤ (Hset.filter (fun i => M' u i = true)).card
          then boolMatWeight p M' else 0) := by
    refine Fintype.sum_equiv (Equiv.piComm fun _ _ => Bool) _ _ fun M => ?_
    change (if ∀ u ∈ D, a u ≤ (Hset.filter (fun i => M i u = true)).card
        then boolMatWeight p M else 0) =
      (if ∀ u ∈ D, a u ≤ (Hset.filter (fun i => M i u = true)).card
        then boolMatWeight p (fun u i => M i u) else 0)
    rw [boolMatWeight_transpose]
  rw [heq]
  exact sum_boolMatWeight_rows_count_ge_le hp0 hp1 D a Hset

/-! ### 2. Max-Cut / Bipartition Lemma -/

/-- Every induced subgraph on `Y` has a bipartition `Y = Y₁ ⊔ Y₂` capturing at least
one quarter of all ordered edges in `Y.offDiag`. -/
theorem exists_bipartition_edges_ge {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (Y : Finset V) :
    ∃ Y1 Y2 : Finset V, Disjoint Y1 Y2 ∧ Y1 ∪ Y2 = Y ∧
      (Y.offDiag.filter (fun e => H.Adj e.1 e.2)).card ≤
        4 * ((Y1.product Y2).filter (fun e => H.Adj e.1 e.2)).card := by
  classical
  set E := Y.offDiag.filter (fun e => H.Adj e.1 e.2)
  by_cases hE : E.card = 0
  · refine ⟨∅, Y, Finset.disjoint_empty_left Y, Finset.empty_union Y, ?_⟩
    omega
  · have hEne : E.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hE)
    rcases hEne with ⟨⟨u₀, v₀⟩, he₀⟩
    have hu₀v₀ := Finset.mem_offDiag.mp (Finset.mem_filter.mp he₀).1
    have hY2 : 2 ≤ Y.card := by
      have hsub : ({u₀, v₀} : Finset V) ⊆ Y := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hu₀v₀.1
        · exact hu₀v₀.2.1
      calc
        2 = ({u₀, v₀} : Finset V).card := (Finset.card_pair hu₀v₀.2.2).symm
        _ ≤ Y.card := Finset.card_le_card hsub
    have hfilt : ∀ Y1 ∈ Y.powerset,
        ((Y1.product (Y \ Y1)).filter (fun e => H.Adj e.1 e.2)) =
          E.filter (fun e => e.1 ∈ Y1 ∧ e.2 ∉ Y1) := by
      intro Y1 hY1
      have hY1sub : Y1 ⊆ Y := Finset.mem_powerset.mp hY1
      ext ⟨u, v⟩
      change (u, v) ∈ (Y1 ×ˢ (Y \ Y1)).filter (fun e => H.Adj e.1 e.2) ↔ _
      simp only [E, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_offDiag]
      constructor
      · rintro ⟨⟨hu1, hvY, hv1⟩, hadj⟩
        refine ⟨⟨⟨hY1sub hu1, hvY, fun huv => hv1 (huv ▸ hu1)⟩, hadj⟩, hu1, hv1⟩
      · rintro ⟨⟨⟨_, hvY, _⟩, hadj⟩, hu1, hv1⟩
        exact ⟨⟨hu1, hvY, hv1⟩, hadj⟩
    have hpair : ∀ e ∈ E,
        (Y.powerset.filter (fun Y1 => e.1 ∈ Y1 ∧ e.2 ∉ Y1)).card = 2 ^ (Y.card - 2) := by
      intro ⟨u, v⟩ he
      have huv := Finset.mem_offDiag.mp (Finset.mem_filter.mp he).1
      have huY : u ∈ Y := huv.1
      have hvY : v ∈ Y := huv.2.1
      have hne : u ≠ v := huv.2.2
      have hcard_erase : ((Y.erase u).erase v).card = Y.card - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hvY⟩),
          Finset.card_erase_of_mem huY]
        omega
      rw [← hcard_erase, ← Finset.card_powerset]
      refine Finset.card_bij (fun Y1 _ => Y1.erase u) ?_ ?_ ?_
      · intro Y1 hY1
        simp only [Finset.mem_filter, Finset.mem_powerset] at hY1 ⊢
        intro x hx
        have hxu : x ≠ u := (Finset.mem_erase.mp hx).1
        have hxY1 : x ∈ Y1 := (Finset.mem_erase.mp hx).2
        have hxv : x ≠ v := fun hxv => hY1.2.2 (hxv ▸ hxY1)
        exact Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, hY1.1 hxY1⟩⟩
      · intro Y1 hY1 Y2 hY2 hEq
        simp only [Finset.mem_filter] at hY1 hY2
        have h1 := Finset.insert_erase hY1.2.1
        have h2 := Finset.insert_erase hY2.2.1
        rw [← h1, ← h2, hEq]
      · intro S hS
        have hSsub : S ⊆ (Y.erase u).erase v := Finset.mem_powerset.mp hS
        have huS : u ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hSsub h)).2).1 rfl
        have hvS : v ∉ S := fun h => (Finset.mem_erase.mp (hSsub h)).1 rfl
        refine ⟨insert u S, ?_, Finset.erase_insert huS⟩
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, true_or, true_and]
        refine ⟨?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxS
          · exact huY
          · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hSsub hxS))
        · rintro (hvu | hvS')
          · exact hne hvu.symm
          · exact hvS hvS'
    have hsum :
        ∑ Y1 ∈ Y.powerset, ((Y1.product (Y \ Y1)).filter (fun e => H.Adj e.1 e.2)).card =
          E.card * 2 ^ (Y.card - 2) := by
      calc
        ∑ Y1 ∈ Y.powerset, ((Y1.product (Y \ Y1)).filter (fun e => H.Adj e.1 e.2)).card
          = ∑ Y1 ∈ Y.powerset, (E.filter (fun e => e.1 ∈ Y1 ∧ e.2 ∉ Y1)).card :=
            Finset.sum_congr rfl fun Y1 hY1 => by rw [hfilt Y1 hY1]
        _ = ∑ Y1 ∈ Y.powerset, ∑ e ∈ E, (if e.1 ∈ Y1 ∧ e.2 ∉ Y1 then 1 else 0) := by
            refine Finset.sum_congr rfl fun Y1 _ => ?_
            rw [Finset.card_filter]
        _ = ∑ e ∈ E, ∑ Y1 ∈ Y.powerset, (if e.1 ∈ Y1 ∧ e.2 ∉ Y1 then 1 else 0) :=
            Finset.sum_comm
        _ = ∑ e ∈ E, (Y.powerset.filter (fun Y1 => e.1 ∈ Y1 ∧ e.2 ∉ Y1)).card := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.card_filter]
        _ = ∑ _e ∈ E, 2 ^ (Y.card - 2) := Finset.sum_congr rfl hpair
        _ = E.card * 2 ^ (Y.card - 2) := by rw [Finset.sum_const, smul_eq_mul]
    have h4sum :
        ∑ _Y1 ∈ Y.powerset, E.card =
          ∑ Y1 ∈ Y.powerset, (4 * ((Y1.product (Y \ Y1)).filter (fun e => H.Adj e.1 e.2)).card) := by
      rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_powerset, smul_eq_mul]
      have hpow : 4 * 2 ^ (Y.card - 2) = 2 ^ Y.card := by
        calc
          4 * 2 ^ (Y.card - 2) = 2 ^ 2 * 2 ^ (Y.card - 2) := by norm_num
          _ = 2 ^ (2 + (Y.card - 2)) := (pow_add 2 2 (Y.card - 2)).symm
          _ = 2 ^ Y.card := by congr 1; omega
      calc
        2 ^ Y.card * E.card = E.card * (4 * 2 ^ (Y.card - 2)) := by rw [hpow, mul_comm]
        _ = 4 * (E.card * 2 ^ (Y.card - 2)) := by ring
    by_contra hcontra
    push Not at hcontra
    have hlt :
        ∑ Y1 ∈ Y.powerset, (4 * ((Y1.product (Y \ Y1)).filter (fun e => H.Adj e.1 e.2)).card) <
          ∑ _Y1 ∈ Y.powerset, E.card := by
      refine Finset.sum_lt_sum_of_nonempty ⟨∅, Finset.empty_mem_powerset Y⟩ fun Y1 hY1 => ?_
      have hY1sub : Y1 ⊆ Y := Finset.mem_powerset.mp hY1
      exact hcontra Y1 (Y \ Y1) disjoint_sdiff_self_right (Finset.union_sdiff_of_subset hY1sub)
    omega

/-! ### 3. Property 5.0: Maximum set size -/

theorem prob_max_set_size_bad_le {m N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Mmax : ℕ) :
    ∑ M : Fin m → Fin N → Bool,
      (if ∃ i : Fin m, Mmax ≤ (Finset.univ.filter (fun u : Fin N => M i u = true)).card
        then boolMatWeight p M else 0) ≤
      (m : ℝ) * (N.choose Mmax : ℝ) * p ^ Mmax := by
  calc
    ∑ M : Fin m → Fin N → Bool,
        (if ∃ i : Fin m, Mmax ≤ (Finset.univ.filter (fun u : Fin N => M i u = true)).card
          then boolMatWeight p M else 0)
      ≤ ∑ i : Fin m, ∑ M : Fin m → Fin N → Bool,
          (if Mmax ≤ (Finset.univ.filter (fun u : Fin N => M i u = true)).card
            then boolMatWeight p M else 0) :=
        sum_boolMatWeight_le_sum_of_exists hp0 hp1 Finset.univ _ _ (fun _ ⟨i, hi⟩ => ⟨i, Finset.mem_univ i, hi⟩)
    _ ≤ ∑ _i : Fin m, ((N.choose Mmax : ℝ) * p ^ Mmax) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h := sum_boolMatWeight_rows_count_ge_le (m := m) (N := N) hp0 hp1 {i} (fun _ => Mmax) Finset.univ
        simpa [Finset.card_univ] using h
    _ = (m : ℝ) * (N.choose Mmax : ℝ) * p ^ Mmax := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-! ### 4. Property 5.2: Maximum vertex degree -/

theorem prob_max_deg_bad_le {m N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Δ0 : ℕ) :
    ∑ M : Fin m → Fin N → Bool,
      (if ∃ u : Fin N, Δ0 ≤ (Finset.univ.filter (fun i : Fin m => M i u = true)).card
        then boolMatWeight p M else 0) ≤
      (N : ℝ) * (m.choose Δ0 : ℝ) * p ^ Δ0 := by
  have heq :
      ∑ M : Fin m → Fin N → Bool,
        (if ∃ u : Fin N, Δ0 ≤ (Finset.univ.filter (fun i : Fin m => M i u = true)).card
          then boolMatWeight p M else 0) =
      ∑ M' : Fin N → Fin m → Bool,
        (if ∃ u : Fin N, Δ0 ≤ (Finset.univ.filter (fun i : Fin m => M' u i = true)).card
          then boolMatWeight p M' else 0) := by
    refine Fintype.sum_equiv (Equiv.piComm fun _ _ => Bool) _ _ fun M => ?_
    change (if ∃ u : Fin N, Δ0 ≤ (Finset.univ.filter (fun i : Fin m => M i u = true)).card
        then boolMatWeight p M else 0) =
      (if ∃ u : Fin N, Δ0 ≤ (Finset.univ.filter (fun i : Fin m => M i u = true)).card
        then boolMatWeight p (fun u i => M i u) else 0)
    rw [boolMatWeight_transpose]
  rw [heq]
  exact prob_max_set_size_bad_le hp0 hp1 Δ0

/-! ### 5. Property 5.3: Few high-degree vertices inside small set families -/

/-- Degree of vertex `u` inside the sub-family of sets `Hset`. -/
def degIn {m N : ℕ} (M : Fin m → Fin N → Bool) (Hset : Finset (Fin m)) (u : Fin N) : ℕ :=
  (Hset.filter (fun i => M i u = true)).card

theorem prob_few_high_deg_bad_le {m N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Hmax : ℕ) :
    ∑ M : Fin m → Fin N → Bool,
      (if ∃ Hset : Finset (Fin m), Hset.card ≤ Hmax ∧
          Hset.card < (Finset.univ.filter (fun u : Fin N => 8 ≤ degIn M Hset u)).card
        then boolMatWeight p M else 0) ≤
      ∑ h ∈ Finset.Icc 8 Hmax,
        (m.choose h : ℝ) * (N.choose (h + 1) : ℝ) * ((h.choose 8 : ℝ) * p ^ 8) ^ (h + 1) := by
  refine le_trans (b := ∑ h ∈ Finset.Icc 8 Hmax,
        ∑ M : Fin m → Fin N → Bool,
          (if ∃ Hset ∈ (Finset.univ : Finset (Fin m)).powersetCard h,
              ∃ D ∈ (Finset.univ : Finset (Fin N)).powersetCard (h + 1),
                ∀ u ∈ D, 8 ≤ degIn M Hset u
            then boolMatWeight p M else 0)) ?_ (Finset.sum_le_sum fun h _ => ?_)
  · rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun M _ => ?_
    split_ifs with hQ
    · rcases hQ with ⟨Hset, hHle, hHlt⟩
      have hpos : 0 < (Finset.univ.filter (fun u : Fin N => 8 ≤ degIn M Hset u)).card :=
        Nat.lt_of_le_of_lt (Nat.zero_le _) hHlt
      rcases Finset.card_pos.mp hpos with ⟨u₀, hu₀⟩
      have h8le : 8 ≤ Hset.card := by
        have h1' : 8 ≤ degIn M Hset u₀ := (Finset.mem_filter.mp hu₀).2
        have h2' : degIn M Hset u₀ ≤ Hset.card := Finset.card_filter_le _ _
        exact le_trans h1' h2'
      rcases Finset.exists_subset_card_eq (Nat.succ_le_of_lt hHlt) with ⟨D, hDsub, hDcard⟩
      have hmem : Hset.card ∈ Finset.Icc 8 Hmax := Finset.mem_Icc.mpr ⟨h8le, hHle⟩
      have hP : ∃ Hset' ∈ (Finset.univ : Finset (Fin m)).powersetCard Hset.card,
          ∃ D' ∈ (Finset.univ : Finset (Fin N)).powersetCard (Hset.card + 1),
            ∀ u ∈ D', 8 ≤ degIn M Hset' u :=
        ⟨Hset, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
          D, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hDcard⟩,
          fun u hu => (Finset.mem_filter.mp (hDsub hu)).2⟩
      calc
        boolMatWeight p M
          = (if ∃ Hset' ∈ (Finset.univ : Finset (Fin m)).powersetCard Hset.card,
                ∃ D' ∈ (Finset.univ : Finset (Fin N)).powersetCard (Hset.card + 1),
                  ∀ u ∈ D', 8 ≤ degIn M Hset' u
              then boolMatWeight p M else 0) := by rw [ite_eq_left hP]
        _ ≤ ∑ h ∈ Finset.Icc 8 Hmax,
              (if ∃ Hset' ∈ (Finset.univ : Finset (Fin m)).powersetCard h,
                  ∃ D' ∈ (Finset.univ : Finset (Fin N)).powersetCard (h + 1),
                    ∀ u ∈ D', 8 ≤ degIn M Hset' u
                then boolMatWeight p M else 0) := by
          refine Finset.single_le_sum
            (f := fun h => if ∃ Hset' ∈ (Finset.univ : Finset (Fin m)).powersetCard h,
                ∃ D' ∈ (Finset.univ : Finset (Fin N)).powersetCard (h + 1),
                  ∀ u ∈ D', 8 ≤ degIn M Hset' u
              then boolMatWeight p M else 0) (fun h _ => ?_) hmem
          split_ifs
          · exact boolMatWeight_nonneg hp0 hp1 M
          · exact le_rfl
    · refine Finset.sum_nonneg fun h _ => ?_
      split_ifs
      · exact boolMatWeight_nonneg hp0 hp1 M
      · exact le_rfl
  · have h2 :
        ∑ M : Fin m → Fin N → Bool,
          (if ∃ Hset ∈ (Finset.univ : Finset (Fin m)).powersetCard h,
              ∃ D ∈ (Finset.univ : Finset (Fin N)).powersetCard (h + 1),
                ∀ u ∈ D, 8 ≤ degIn M Hset u
            then boolMatWeight p M else 0) ≤
        ∑ Hset ∈ (Finset.univ : Finset (Fin m)).powersetCard h,
          ∑ M : Fin m → Fin N → Bool,
            (if ∃ D ∈ (Finset.univ : Finset (Fin N)).powersetCard (h + 1),
                ∀ u ∈ D, 8 ≤ degIn M Hset u
              then boolMatWeight p M else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun M _ => ?_
      split_ifs with hQ
      · rcases hQ with ⟨Hset, hHmem, hD⟩
        calc
          boolMatWeight p M
            = (if ∃ D ∈ (Finset.univ : Finset (Fin N)).powersetCard (h + 1),
                  ∀ u ∈ D, 8 ≤ degIn M Hset u
                then boolMatWeight p M else 0) := by rw [ite_eq_left hD]
          _ ≤ ∑ Hset' ∈ (Finset.univ : Finset (Fin m)).powersetCard h,
                (if ∃ D ∈ (Finset.univ : Finset (Fin N)).powersetCard (h + 1),
                    ∀ u ∈ D, 8 ≤ degIn M Hset' u
                  then boolMatWeight p M else 0) := by
            refine Finset.single_le_sum
              (f := fun Hset' => if ∃ D ∈ (Finset.univ : Finset (Fin N)).powersetCard (h + 1),
                  ∀ u ∈ D, 8 ≤ degIn M Hset' u
                then boolMatWeight p M else 0) (fun _ _ => ?_) hHmem
            split_ifs
            · exact boolMatWeight_nonneg hp0 hp1 M
            · exact le_rfl
      · refine Finset.sum_nonneg fun _ _ => ?_
        split_ifs
        · exact boolMatWeight_nonneg hp0 hp1 M
        · exact le_rfl
    calc
      ∑ M : Fin m → Fin N → Bool,
          (if ∃ Hset ∈ (Finset.univ : Finset (Fin m)).powersetCard h,
              ∃ D ∈ (Finset.univ : Finset (Fin N)).powersetCard (h + 1),
                ∀ u ∈ D, 8 ≤ degIn M Hset u
            then boolMatWeight p M else 0)
        ≤ ∑ Hset ∈ (Finset.univ : Finset (Fin m)).powersetCard h,
            ∑ D ∈ (Finset.univ : Finset (Fin N)).powersetCard (h + 1),
              ∑ M : Fin m → Fin N → Bool,
                (if ∀ u ∈ D, 8 ≤ degIn M Hset u then boolMatWeight p M else 0) := by
          refine h2.trans (Finset.sum_le_sum fun Hset _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun M _ => ?_
          split_ifs with hQ
          · rcases hQ with ⟨D, hDmem, hD⟩
            calc
              boolMatWeight p M
                = (if ∀ u ∈ D, 8 ≤ degIn M Hset u then boolMatWeight p M else 0) := by
                    rw [ite_eq_left hD]
              _ ≤ ∑ D' ∈ (Finset.univ : Finset (Fin N)).powersetCard (h + 1),
                    (if ∀ u ∈ D', 8 ≤ degIn M Hset u then boolMatWeight p M else 0) := by
                refine Finset.single_le_sum
                  (f := fun D' => if ∀ u ∈ D', 8 ≤ degIn M Hset u then boolMatWeight p M else 0)
                  (fun _ _ => ?_) hDmem
                split_ifs
                · exact boolMatWeight_nonneg hp0 hp1 M
                · exact le_rfl
          · refine Finset.sum_nonneg fun _ _ => ?_
            split_ifs
            · exact boolMatWeight_nonneg hp0 hp1 M
            · exact le_rfl
      _ ≤ ∑ Hset ∈ (Finset.univ : Finset (Fin m)).powersetCard h,
            ∑ _D ∈ (Finset.univ : Finset (Fin N)).powersetCard (h + 1),
              ((h.choose 8 : ℝ) * p ^ 8) ^ (h + 1) := by
          refine Finset.sum_le_sum fun Hset hHset => Finset.sum_le_sum fun D hD => ?_
          have hHcard : Hset.card = h := (Finset.mem_powersetCard.mp hHset).2
          have hDcard : D.card = h + 1 := (Finset.mem_powersetCard.mp hD).2
          have hcol := sum_boolMatWeight_cols_count_ge_le (m := m) (N := N) hp0 hp1 D (fun _ => 8) Hset
          rw [hHcard, Finset.prod_const, hDcard] at hcol
          exact hcol
      _ = (m.choose h : ℝ) * (N.choose (h + 1) : ℝ) * ((h.choose 8 : ℝ) * p ^ 8) ^ (h + 1) := by
          simp [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-! ### 6. Property 5.6: Truncation witness, stars-and-bars, and big-intersection tail -/

/-- General integer interpolation: if `∑ l ≤ K ≤ ∑ u` on `S`, there exists `a` between `l` and `u`
summing to `K`. -/
private lemma exists_between_sum_eq {α : Type*} [DecidableEq α] (S : Finset α)
    (l u : α → ℕ) (hlu : ∀ i ∈ S, l i ≤ u i) (K : ℕ)
    (hlow : ∑ i ∈ S, l i ≤ K) (hhigh : K ≤ ∑ i ∈ S, u i) :
    ∃ a : α → ℕ, (∀ i ∈ S, l i ≤ a i ∧ a i ≤ u i) ∧ ∑ i ∈ S, a i = K := by
  induction S using Finset.induction_on generalizing K with
  | empty =>
    refine ⟨fun _ => 0, fun _ h => False.elim (Finset.notMem_empty _ h), ?_⟩
    simp at hlow hhigh ⊢
    omega
  | @insert j S hj ih =>
    rw [Finset.sum_insert hj] at hlow hhigh
    have hluS : ∀ i ∈ S, l i ≤ u i := fun i hi => hlu i (Finset.mem_insert_of_mem hi)
    have hlj : l j ≤ u j := hlu j (Finset.mem_insert_self j S)
    set aj := min (u j) (K - ∑ i ∈ S, l i)
    have hlj_aj : l j ≤ aj := le_min hlj (by omega)
    have haj_uj : aj ≤ u j := min_le_left _ _
    have haj_le : aj ≤ K - ∑ i ∈ S, l i := min_le_right _ _
    have hsum_le : ∑ i ∈ S, l i ≤ ∑ i ∈ S, u i := Finset.sum_le_sum hluS
    have hK'_low : ∑ i ∈ S, l i ≤ K - aj := by omega
    have hK'_high : K - aj ≤ ∑ i ∈ S, u i := by
      rcases min_cases (u j) (K - ∑ i ∈ S, l i) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> omega
    rcases ih hluS (K - aj) hK'_low hK'_high with ⟨a', ha'lu, ha'sum⟩
    refine ⟨Function.update a' j aj, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · simp [Function.update_self, hlj_aj, haj_uj]
      · have hij : i ≠ j := fun h => hj (h ▸ hiS)
        simp [Function.update_of_ne hij, ha'lu i hiS]
    · rw [Finset.sum_insert hj, Function.update_self]
      have hcongr : ∑ i ∈ S, Function.update a' j aj i = ∑ i ∈ S, a' i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        exact Function.update_of_ne (by rintro rfl; exact hj hi) _ _
      rw [hcongr, ha'sum]
      omega

/-- Truncation Lemma: if the sum of `x i` over `{i | C ≤ x i}` exceeds `C * t`,
there is a subset `S` of size `1 ≤ |S| ≤ t` and truncated weights `C ≤ a i ≤ x i`
summing to `C * t`. -/
theorem exists_truncated_witness {m : ℕ} {C t : ℕ} (hC : 1 ≤ C) (ht : 1 ≤ t) (x : Fin m → ℕ)
    (hsum : C * t < ∑ i ∈ Finset.univ.filter (fun i => C ≤ x i), x i) :
    ∃ (S : Finset (Fin m)) (a : Fin m → ℕ),
      1 ≤ S.card ∧ S.card ≤ t ∧ (∀ i ∈ S, C ≤ a i ∧ a i ≤ x i) ∧ ∑ i ∈ S, a i = C * t := by
  classical
  set B := Finset.univ.filter (fun i : Fin m => C ≤ x i)
  set Cand := B.powerset.filter (fun S => C * t ≤ ∑ i ∈ S, x i)
  have hBmem : B ∈ Cand :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl B), Nat.le_of_lt hsum⟩
  rcases Finset.exists_min_image Cand Finset.card ⟨B, hBmem⟩ with ⟨S, hSm, hSmin⟩
  have hSsub : S ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp hSm).1
  have hSsum : C * t ≤ ∑ i ∈ S, x i := (Finset.mem_filter.mp hSm).2
  have hCx : ∀ i ∈ S, C ≤ x i := fun i hi => (Finset.mem_filter.mp (hSsub hi)).2
  have hSpos : 1 ≤ S.card := by
    by_contra h0
    have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hSe, Finset.sum_empty] at hSsum
    have hCt : 1 ≤ C * t := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    omega
  have hSle : S.card ≤ t := by
    by_contra hgt
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    rcases hSne with ⟨i₀, hi₀⟩
    set S' := S.erase i₀
    have hS'sub : S' ⊆ B := (Finset.erase_subset i₀ S).trans hSsub
    have hS'card : t ≤ S'.card := by
      rw [Finset.card_erase_of_mem hi₀]
      omega
    have hS'sum : C * t ≤ ∑ i ∈ S', x i := by
      calc
        C * t ≤ C * S'.card := Nat.mul_le_mul_left C hS'card
        _ = ∑ _i ∈ S', C := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ i ∈ S', x i := Finset.sum_le_sum fun i hi => hCx i (Finset.mem_of_mem_erase hi)
    have hS'mem : S' ∈ Cand :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS'sub, hS'sum⟩
    have hmin := hSmin S' hS'mem
    have hlt : S'.card < S.card := Finset.card_erase_lt_of_mem hi₀
    omega
  have hlow : ∑ _i ∈ S, C ≤ C * t := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left C hSle
  rcases exists_between_sum_eq S (fun _ => C) x hCx (C * t) hlow hSsum with ⟨a, ha, hasum⟩
  exact ⟨S, a, hSpos, hSle, ha, hasum⟩

/-- Strictly monotone functions from `Fin d` to `ℕ` with equal images are equal. -/
private lemma eq_of_strictMono_image_eq {d : ℕ} {f g : Fin d → ℕ}
    (hf : StrictMono f) (hg : StrictMono g)
    (him : Finset.univ.image f = Finset.univ.image g) : f = g := by
  have hcard : (Finset.univ.image f).card = d := by
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
  have hfemb : f = (Finset.univ.image f).orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique hcard (fun i => Finset.mem_image_of_mem f (Finset.mem_univ i)) hf
  have hgemb : g = (Finset.univ.image f).orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique hcard
      (fun i => by rw [him]; exact Finset.mem_image_of_mem g (Finset.mem_univ i)) hg
  exact hfemb.trans hgemb.symm

/-- Stars-and-bars upper bound: the number of positive integer tuples on `S` (`|S| = d`)
with each entry `≥ C ≥ 1` summing to `K` is at most `K.choose d`. -/
lemma card_compositions_ge_le_choose {m : ℕ} (S : Finset (Fin m)) {C K d : ℕ}
    (hC : 1 ≤ C) (hS : S.card = d) :
    ((Fintype.piFinset fun i : Fin m => if i ∈ S then Finset.Icc C K else {0}).filter
      (fun a => ∑ i ∈ S, a i = K)).card ≤ K.choose d := by
  classical
  let e : Fin d ≃ S := (S.equivFinOfCardEq hS).symm
  let Φ : (Fin m → ℕ) → Finset ℕ := fun a =>
    Finset.univ.image fun j : Fin d => (∑ k ∈ Finset.Iic j, a (e k).1) - 1
  have hmono : ∀ a ∈ (Fintype.piFinset fun i : Fin m =>
      if i ∈ S then Finset.Icc C K else {0}).filter (fun a => ∑ i ∈ S, a i = K),
      StrictMono (fun j : Fin d => (∑ k ∈ Finset.Iic j, a (e k).1) - 1) := by
    intro a ha j1 j2 hlt
    have ha1 := (Finset.mem_filter.mp ha).1
    simp only [Fintype.mem_piFinset] at ha1
    have hpos : ∀ k : Fin d, 1 ≤ a (e k).1 := by
      intro k
      have hk := ha1 (e k).1
      rw [ite_eq_left (e k).2, Finset.mem_Icc] at hk
      omega
    have hsub : Finset.Iic j1 ⊆ (Finset.Iic j2).erase j2 := by
      intro k hk
      exact Finset.mem_erase.mpr ⟨ne_of_lt (lt_of_le_of_lt (Finset.mem_Iic.mp hk) hlt),
        Finset.mem_Iic.mpr (le_trans (Finset.mem_Iic.mp hk) (le_of_lt hlt))⟩
    have hsum1 : 1 ≤ ∑ k ∈ Finset.Iic j1, a (e k).1 := by
      calc
        1 ≤ a (e j1).1 := hpos j1
        _ ≤ ∑ k ∈ Finset.Iic j1, a (e k).1 :=
          Finset.single_le_sum (f := fun k => a (e k).1)
            (fun _ _ => Nat.zero_le _) (Finset.mem_Iic.mpr le_rfl)
    have hsum_lt : ∑ k ∈ Finset.Iic j1, a (e k).1 < ∑ k ∈ Finset.Iic j2, a (e k).1 := by
      have h1 : ∑ k ∈ Finset.Iic j1, a (e k).1 ≤ ∑ k ∈ (Finset.Iic j2).erase j2, a (e k).1 :=
        Finset.sum_le_sum_of_subset hsub
      have h2 : ∑ k ∈ (Finset.Iic j2).erase j2, a (e k).1 + a (e j2).1 =
          ∑ k ∈ Finset.Iic j2, a (e k).1 :=
        Finset.sum_erase_add _ _ (Finset.mem_Iic.mpr le_rfl)
      have h3 := hpos j2
      omega
    dsimp only
    omega
  have hmaps : ∀ a ∈ (Fintype.piFinset fun i : Fin m =>
      if i ∈ S then Finset.Icc C K else {0}).filter (fun a => ∑ i ∈ S, a i = K),
      Φ a ∈ (Finset.range K).powersetCard d := by
    intro a ha
    have hsum : ∑ i ∈ S, a i = K := (Finset.mem_filter.mp ha).2
    have hsum_d : ∑ k : Fin d, a (e k).1 = K := by
      rw [← hsum]
      calc
        ∑ k : Fin d, a (e k).1 = ∑ x : S, a x.1 := Fintype.sum_equiv e _ _ (fun _ => rfl)
        _ = ∑ i ∈ S, a i := Finset.sum_coe_sort S a
    have ha1 := (Finset.mem_filter.mp ha).1
    simp only [Fintype.mem_piFinset] at ha1
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      rw [Finset.mem_range]
      have hpos : 1 ≤ a (e j).1 := by
        have hj := ha1 (e j).1
        rw [ite_eq_left (e j).2, Finset.mem_Icc] at hj
        omega
      have h1 : 1 ≤ ∑ k ∈ Finset.Iic j, a (e k).1 :=
        le_trans hpos (Finset.single_le_sum (f := fun k => a (e k).1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_Iic.mpr le_rfl))
      have h2 : ∑ k ∈ Finset.Iic j, a (e k).1 ≤ K := by
        rw [← hsum_d]
        exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      omega
    · rw [Finset.card_image_of_injective _ (hmono a ha).injective, Finset.card_univ, Fintype.card_fin]
  have hinj : Set.InjOn Φ ↑((Fintype.piFinset fun i : Fin m =>
      if i ∈ S then Finset.Icc C K else {0}).filter (fun a => ∑ i ∈ S, a i = K)) := by
    intro a1 ha1 a2 ha2 hEq
    have hfg := eq_of_strictMono_image_eq (hmono a1 ha1) (hmono a2 ha2) hEq
    have hpos : ∀ a ∈ (Fintype.piFinset fun i : Fin m =>
        if i ∈ S then Finset.Icc C K else {0}).filter (fun a => ∑ i ∈ S, a i = K),
        ∀ j : Fin d, 1 ≤ ∑ k ∈ Finset.Iic j, a (e k).1 := by
      intro a ha j
      have hmem := (Finset.mem_filter.mp ha).1
      simp only [Fintype.mem_piFinset] at hmem
      have hj := hmem (e j).1
      rw [ite_eq_left (e j).2, Finset.mem_Icc] at hj
      exact le_trans (by omega)
        (Finset.single_le_sum (f := fun k => a (e k).1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_Iic.mpr le_rfl))
    have hps : ∀ j : Fin d, ∑ k ∈ Finset.Iic j, a1 (e k).1 = ∑ k ∈ Finset.Iic j, a2 (e k).1 := by
      intro j
      have h1 := congr_fun hfg j
      have hp1 := hpos a1 ha1 j
      have hp2 := hpos a2 ha2 j
      omega
    have hval : ∀ j : Fin d, a1 (e j).1 = a2 (e j).1 := by
      intro j
      induction hj : j.1 using Nat.strong_induction_on generalizing j with
      | _ n ih =>
        have h1 := hps j
        have h2 : ∑ k ∈ (Finset.Iic j).erase j, a1 (e k).1 =
            ∑ k ∈ (Finset.Iic j).erase j, a2 (e k).1 := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkj : k < j := lt_of_le_of_ne (Finset.mem_Iic.mp (Finset.mem_of_mem_erase hk))
            (Finset.ne_of_mem_erase hk)
          exact ih k.1 (hj ▸ hkj) k rfl
        have h3 := Finset.sum_erase_add (Finset.Iic j) (fun k => a1 (e k).1) (Finset.mem_Iic.mpr le_rfl)
        have h4 := Finset.sum_erase_add (Finset.Iic j) (fun k => a2 (e k).1) (Finset.mem_Iic.mpr le_rfl)
        omega
    ext i
    by_cases hi : i ∈ S
    · have := hval (e.symm ⟨i, hi⟩)
      simpa using this
    · have h1 := (Finset.mem_filter.mp ha1).1
      have h2 := (Finset.mem_filter.mp ha2).1
      simp only [Fintype.mem_piFinset] at h1 h2
      have h1i := h1 i
      have h2i := h2 i
      rw [ite_eq_right hi, Finset.mem_singleton] at h1i h2i
      rw [h1i, h2i]
  calc
    ((Fintype.piFinset fun i : Fin m => if i ∈ S then Finset.Icc C K else {0}).filter
        (fun a => ∑ i ∈ S, a i = K)).card
      ≤ ((Finset.range K).powersetCard d).card := Finset.card_le_card_of_injOn Φ hmaps hinj
    _ = K.choose d := by rw [Finset.card_powersetCard, Finset.card_range]

/-- Elementary binomial upper bound: `choose t k ≤ (e * t / k)^k` for `1 ≤ k`. -/
lemma choose_le_exp_mul_div_pow (t : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (t.choose k : ℝ) ≤ (Real.exp 1 * (t : ℝ) / (k : ℝ)) ^ k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfacpos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hdesc : (k.factorial : ℝ) * (t.choose k : ℝ) ≤ (t : ℝ) ^ k := by
    have hnat : k.factorial * t.choose k ≤ t ^ k := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow t k
    exact_mod_cast hnat
  have h1 : (t.choose k : ℝ) ≤ (t : ℝ) ^ k / (k.factorial : ℝ) :=
    (le_div_iff₀' hfacpos).mpr hdesc
  have hexp : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1) ^ k := by
    calc
      (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
        Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
      _ = (Real.exp 1) ^ k := by rw [← Real.exp_nat_mul, mul_one]
  have h2 : (t : ℝ) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1 * (t : ℝ) / (k : ℝ)) ^ k := by
    rw [div_pow, mul_pow]
    have hmul := mul_le_mul_of_nonneg_right hexp (div_nonneg (pow_nonneg (Nat.cast_nonneg t) k)
      (pow_nonneg hkpos.le k))
    have hlhs : (k : ℝ) ^ k / (k.factorial : ℝ) * ((t : ℝ) ^ k / (k : ℝ) ^ k) =
        (t : ℝ) ^ k / (k.factorial : ℝ) := by
      have hkpow : (k : ℝ) ^ k ≠ 0 := pow_ne_zero k hkpos.ne'
      field_simp
    have hrhs : (Real.exp 1) ^ k * ((t : ℝ) ^ k / (k : ℝ) ^ k) =
        (Real.exp 1) ^ k * (t : ℝ) ^ k / (k : ℝ) ^ k := by ring
    linarith
  exact h1.trans h2

/-- Property 5.6: upper tail on the total intersection size of heavy sets with a `t`-set `T`. -/
theorem prob_few_big_intersections_bad_le {m N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {C t : ℕ} (hC : 1 ≤ C) (ht : 1 ≤ t) :
    ∑ M : Fin m → Fin N → Bool,
      (if ∃ T : Finset (Fin N), T.card = t ∧
          C * t < ∑ i ∈ Finset.univ.filter (fun i : Fin m =>
            C ≤ (T.filter (fun u => M i u = true)).card),
            (T.filter (fun u => M i u = true)).card
        then boolMatWeight p M else 0) ≤
      (N.choose t : ℝ) * ∑ d ∈ Finset.Icc 1 t,
        (m.choose d : ℝ) * ((C * t).choose d : ℝ) *
          (Real.exp 1 * (t : ℝ) * p / (C : ℝ)) ^ (C * t) := by
  classical
  have hCpos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbase_nonneg : 0 ≤ Real.exp 1 * (t : ℝ) * p / (C : ℝ) :=
    div_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg 1) (Nat.cast_nonneg t)) hp0) hCpos.le
  have hstep1 :
      ∑ M : Fin m → Fin N → Bool,
        (if ∃ T : Finset (Fin N), T.card = t ∧
            C * t < ∑ i ∈ Finset.univ.filter (fun i : Fin m =>
              C ≤ (T.filter (fun u => M i u = true)).card),
              (T.filter (fun u => M i u = true)).card
          then boolMatWeight p M else 0) ≤
      ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard t,
        ∑ M : Fin m → Fin N → Bool,
          (if C * t < ∑ i ∈ Finset.univ.filter (fun i : Fin m =>
              C ≤ (T.filter (fun u => M i u = true)).card),
              (T.filter (fun u => M i u = true)).card
            then boolMatWeight p M else 0) :=
    sum_boolMatWeight_le_sum_of_exists hp0 hp1 _ _ _ fun _ ⟨T, hTcard, hTlt⟩ =>
      ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩, hTlt⟩
  have hinner : ∀ T ∈ (Finset.univ : Finset (Fin N)).powersetCard t,
      ∑ M : Fin m → Fin N → Bool,
        (if C * t < ∑ i ∈ Finset.univ.filter (fun i : Fin m =>
            C ≤ (T.filter (fun u => M i u = true)).card),
            (T.filter (fun u => M i u = true)).card
          then boolMatWeight p M else 0) ≤
      ∑ d ∈ Finset.Icc 1 t,
        (m.choose d : ℝ) * ((C * t).choose d : ℝ) *
          (Real.exp 1 * (t : ℝ) * p / (C : ℝ)) ^ (C * t) := by
    intro T hT
    have hTcard : T.card = t := (Finset.mem_powersetCard.mp hT).2
    let compSet : Finset (Fin m) → Finset (Fin m → ℕ) := fun S =>
      (Fintype.piFinset fun i : Fin m => if i ∈ S then Finset.Icc C (C * t) else {0}).filter
        (fun a => ∑ i ∈ S, a i = C * t)
    have hcov_d : ∀ M : Fin m → Fin N → Bool,
        C * t < ∑ i ∈ Finset.univ.filter (fun i : Fin m =>
          C ≤ (T.filter (fun u => M i u = true)).card),
          (T.filter (fun u => M i u = true)).card →
        ∃ d ∈ Finset.Icc 1 t,
          ∃ S ∈ (Finset.univ : Finset (Fin m)).powersetCard d,
            ∃ a ∈ compSet S, ∀ i ∈ S, a i ≤ (T.filter (fun u => M i u = true)).card := by
      intro M hM
      rcases exists_truncated_witness hC ht (fun i => (T.filter (fun u => M i u = true)).card) hM
        with ⟨S, a, hS1, hSt, haS, hasum⟩
      let a' : Fin m → ℕ := fun i => if i ∈ S then a i else 0
      refine ⟨S.card, Finset.mem_Icc.mpr ⟨hS1, hSt⟩,
        S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, a', ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · simp only [Fintype.mem_piFinset]
          intro i
          by_cases hi : i ∈ S
          · simp only [a', ite_eq_left hi, Finset.mem_Icc]
            refine ⟨(haS i hi).1, ?_⟩
            rw [← hasum]
            exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
          · simp [a', hi]
        · rw [← hasum]
          exact Finset.sum_congr rfl fun i hi => ite_eq_left hi
      · intro i hi
        simpa [a', hi] using (haS i hi).2
    calc
      ∑ M : Fin m → Fin N → Bool,
          (if C * t < ∑ i ∈ Finset.univ.filter (fun i : Fin m =>
              C ≤ (T.filter (fun u => M i u = true)).card),
              (T.filter (fun u => M i u = true)).card
            then boolMatWeight p M else 0)
        ≤ ∑ d ∈ Finset.Icc 1 t,
            ∑ M : Fin m → Fin N → Bool,
              (if ∃ S ∈ (Finset.univ : Finset (Fin m)).powersetCard d,
                  ∃ a ∈ compSet S, ∀ i ∈ S, a i ≤ (T.filter (fun u => M i u = true)).card
                then boolMatWeight p M else 0) :=
          sum_boolMatWeight_le_sum_of_exists hp0 hp1 (Finset.Icc 1 t) _ _ hcov_d
      _ ≤ ∑ d ∈ Finset.Icc 1 t,
            ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard d,
              ∑ a ∈ compSet S,
                ∑ M : Fin m → Fin N → Bool,
                  (if ∀ i ∈ S, a i ≤ (T.filter (fun u => M i u = true)).card
                    then boolMatWeight p M else 0) := by
          refine Finset.sum_le_sum fun d _ => ?_
          have hS :
              ∑ M : Fin m → Fin N → Bool,
                (if ∃ S ∈ (Finset.univ : Finset (Fin m)).powersetCard d,
                    ∃ a ∈ compSet S, ∀ i ∈ S, a i ≤ (T.filter (fun u => M i u = true)).card
                  then boolMatWeight p M else 0) ≤
              ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard d,
                ∑ M : Fin m → Fin N → Bool,
                  (if ∃ a ∈ compSet S, ∀ i ∈ S, a i ≤ (T.filter (fun u => M i u = true)).card
                    then boolMatWeight p M else 0) :=
            sum_boolMatWeight_le_sum_of_exists hp0 hp1 _ _ _ (fun _ h => h)
          refine hS.trans (Finset.sum_le_sum fun S _ => ?_)
          exact sum_boolMatWeight_le_sum_of_exists hp0 hp1 _ _ _ (fun _ h => h)
      _ ≤ ∑ d ∈ Finset.Icc 1 t,
            ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard d,
              ∑ _a ∈ compSet S,
                (Real.exp 1 * (t : ℝ) * p / (C : ℝ)) ^ (C * t) := by
          refine Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun S _ =>
            Finset.sum_le_sum fun a ha => ?_
          have ha_mem := (Finset.mem_filter.mp ha).1
          have ha_sum : ∑ i ∈ S, a i = C * t := (Finset.mem_filter.mp ha).2
          simp only [Fintype.mem_piFinset] at ha_mem
          have hrow := sum_boolMatWeight_rows_count_ge_le (m := m) (N := N) hp0 hp1 S a T
          rw [hTcard] at hrow
          refine hrow.trans ?_
          have hprod_le :
              ∏ i ∈ S, ((t.choose (a i) : ℝ) * p ^ (a i)) ≤
                ∏ i ∈ S, (Real.exp 1 * (t : ℝ) * p / (C : ℝ)) ^ (a i) := by
            refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _)) ?_
            intro i hi
            have hai := ha_mem i
            rw [ite_eq_left hi, Finset.mem_Icc] at hai
            have hai_pos : 1 ≤ a i := le_trans hC hai.1
            have hch := choose_le_exp_mul_div_pow t hai_pos
            have h1 : (t.choose (a i) : ℝ) * p ^ (a i) ≤
                (Real.exp 1 * (t : ℝ) * p / (a i : ℝ)) ^ (a i) := by
              calc
                (t.choose (a i) : ℝ) * p ^ (a i)
                  ≤ (Real.exp 1 * (t : ℝ) / (a i : ℝ)) ^ (a i) * p ^ (a i) :=
                    mul_le_mul_of_nonneg_right hch (pow_nonneg hp0 _)
                _ = (Real.exp 1 * (t : ℝ) / (a i : ℝ) * p) ^ (a i) := (mul_pow _ _ _).symm
                _ = (Real.exp 1 * (t : ℝ) * p / (a i : ℝ)) ^ (a i) := by ring
            have h2 : (Real.exp 1 * (t : ℝ) * p / (a i : ℝ)) ^ (a i) ≤
                (Real.exp 1 * (t : ℝ) * p / (C : ℝ)) ^ (a i) := by
              refine pow_le_pow_left₀ ?_ ?_ (a i)
              · exact div_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg 1) (Nat.cast_nonneg t)) hp0)
                  (Nat.cast_nonneg _)
              · exact div_le_div_of_nonneg_left
                  (mul_nonneg (mul_nonneg (Real.exp_nonneg 1) (Nat.cast_nonneg t)) hp0)
                  hCpos (Nat.cast_le.mpr hai.1)
            exact h1.trans h2
          rw [Finset.prod_pow_eq_pow_sum, ha_sum] at hprod_le
          exact hprod_le
      _ ≤ ∑ d ∈ Finset.Icc 1 t,
            (m.choose d : ℝ) * ((C * t).choose d : ℝ) *
              (Real.exp 1 * (t : ℝ) * p / (C : ℝ)) ^ (C * t) := by
          refine Finset.sum_le_sum fun d _ => ?_
          calc
            ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard d,
                ∑ _a ∈ compSet S, (Real.exp 1 * (t : ℝ) * p / (C : ℝ)) ^ (C * t)
              = ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard d,
                  ((compSet S).card : ℝ) * (Real.exp 1 * (t : ℝ) * p / (C : ℝ)) ^ (C * t) := by
                refine Finset.sum_congr rfl fun S _ => ?_
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin m)).powersetCard d,
                  ((C * t).choose d : ℝ) * (Real.exp 1 * (t : ℝ) * p / (C : ℝ)) ^ (C * t) := by
                refine Finset.sum_le_sum fun S hS => ?_
                have hScard : S.card = d := (Finset.mem_powersetCard.mp hS).2
                exact mul_le_mul_of_nonneg_right
                  (Nat.cast_le.mpr (card_compositions_ge_le_choose S hC hScard))
                  (pow_nonneg hbase_nonneg _)
            _ = (m.choose d : ℝ) * ((C * t).choose d : ℝ) *
                  (Real.exp 1 * (t : ℝ) * p / (C : ℝ)) ^ (C * t) := by
                rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
                  Fintype.card_fin, nsmul_eq_mul]
                ring
  calc
    ∑ M : Fin m → Fin N → Bool,
        (if ∃ T : Finset (Fin N), T.card = t ∧
            C * t < ∑ i ∈ Finset.univ.filter (fun i : Fin m =>
              C ≤ (T.filter (fun u => M i u = true)).card),
              (T.filter (fun u => M i u = true)).card
          then boolMatWeight p M else 0)
      ≤ ∑ _T ∈ (Finset.univ : Finset (Fin N)).powersetCard t,
          ∑ d ∈ Finset.Icc 1 t,
            (m.choose d : ℝ) * ((C * t).choose d : ℝ) *
              (Real.exp 1 * (t : ℝ) * p / (C : ℝ)) ^ (C * t) :=
        hstep1.trans (Finset.sum_le_sum hinner)
    _ = (N.choose t : ℝ) * ∑ d ∈ Finset.Icc 1 t,
          (m.choose d : ℝ) * ((C * t).choose d : ℝ) *
            (Real.exp 1 * (t : ℝ) * p / (C : ℝ)) ^ (C * t) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]

end Upper
end

/-! ### Upstream module `Erdos620/Section5Sparse.lean` -/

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
# Section 5 Sparse & Asymmetric Intersection Bounds and Deterministic Deduction (Erdős 620)

This module formalizes the second half of Section 5 for the upper bound in Erdős Problem 620:
- `boolSets` and `bipEdges`: set family and bipartite intersection-graph edge counts from a
  Boolean incidence matrix `M : Fin m → Fin N → Bool`.
- `sum_boolMatWeight_disjoint_cols_le`: joint column-degree upper tail for disjoint set families.
- `prob_sparse_inter_bad_le` (Lemma 5.4): sparse intersection probability bound.
- `prob_asym_inter_bad_le` (Lemma 5.5): asymmetric intersection probability bound.
- `card_closedOffDiag_le_of_good` (Lemma 5.1): deterministic upper bound on `closedOffDiag`
  from Properties 5.0, 5.2, 5.4, 5.5, and 5.6.
-/

namespace Upper

/-! ### 1. Matrix-induced set family and bipartite intersection edges -/

/-- Decidability of adjacency in the intersection graph of a finite set family. -/
instance instDecidableRelInterGraphAdj {V ι : Type*} [DecidableEq V] [DecidableEq ι]
    (sets : ι → Finset V) : DecidableRel (interGraph sets).Adj := fun i j =>
  decidable_of_iff (i ≠ j ∧ sets i ∩ sets j ≠ ∅) (by
    rw [interGraph_adj, Finset.nonempty_iff_ne_empty])

/-- The set family on `Fin N` defined by the rows of a Boolean matrix `M`. -/
def boolSets {m N : ℕ} (M : Fin m → Fin N → Bool) (i : Fin m) : Finset (Fin N) :=
  Finset.univ.filter (fun u => M i u = true)

/-- The number of ordered pairs `(y, z) ∈ Y × Z` that are adjacent in `interGraph (boolSets M)`. -/
def bipEdges {m N : ℕ} (M : Fin m → Fin N → Bool) (Y Z : Finset (Fin m)) : ℕ :=
  ((Y.product Z).filter (fun e => (interGraph (boolSets M)).Adj e.1 e.2)).card

private lemma mem_boolSets {m N : ℕ} {M : Fin m → Fin N → Bool} {i : Fin m} {u : Fin N} :
    u ∈ boolSets M i ↔ M i u = true := by
  simp [boolSets]

private lemma bipEdges_comm {m N : ℕ} (M : Fin m → Fin N → Bool) (Y Z : Finset (Fin m)) :
    bipEdges M Y Z = bipEdges M Z Y := by
  unfold bipEdges
  refine Finset.card_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at he ⊢
    exact ⟨⟨he.1.2, he.1.1⟩, (interGraph (boolSets M)).symm.symm _ _ he.2⟩
  · intro e1 _ e2 _ h
    exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
  · intro e he
    simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at he
    refine ⟨(e.2, e.1), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product]
    exact ⟨⟨he.1.2, he.1.1⟩, (interGraph (boolSets M)).symm.symm _ _ he.2⟩

private lemma bipEdges_le_card_mul {m N : ℕ} (M : Fin m → Fin N → Bool) (Y Z : Finset (Fin m)) :
    bipEdges M Y Z ≤ Y.card * Z.card := by
  calc
    bipEdges M Y Z ≤ (Y.product Z).card := Finset.card_filter_le _ _
    _ = Y.card * Z.card := Finset.card_product Y Z

private lemma bipEdges_le_sum_degIn {m N : ℕ} (M : Fin m → Fin N → Bool) (Y Z : Finset (Fin m)) :
    bipEdges M Y Z ≤
      ∑ u ∈ Finset.univ.filter (fun u : Fin N => 1 ≤ degIn M Y u ∧ 1 ≤ degIn M Z u),
        degIn M Y u * degIn M Z u := by
  set D := Finset.univ.filter (fun u : Fin N => 1 ≤ degIn M Y u ∧ 1 ≤ degIn M Z u)
  have hsub :
      (Y.product Z).filter (fun e => (interGraph (boolSets M)).Adj e.1 e.2) ⊆
        D.biUnion fun u =>
          (Y.filter (fun i => M i u = true)) ×ˢ (Z.filter (fun i => M i u = true)) := by
    intro e he
    simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, interGraph_adj] at he
    rcases he.2.2 with ⟨u, hu⟩
    rw [Finset.mem_inter, mem_boolSets, mem_boolSets] at hu
    have hy : e.1 ∈ Y.filter (fun i => M i u = true) := Finset.mem_filter.mpr ⟨he.1.1, hu.1⟩
    have hz : e.2 ∈ Z.filter (fun i => M i u = true) := Finset.mem_filter.mpr ⟨he.1.2, hu.2⟩
    have huD : u ∈ D :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u,
        Finset.card_pos.mpr ⟨e.1, hy⟩, Finset.card_pos.mpr ⟨e.2, hz⟩⟩
    exact Finset.mem_biUnion.mpr ⟨u, huD, Finset.mem_product.mpr ⟨hy, hz⟩⟩
  calc
    bipEdges M Y Z
      ≤ (D.biUnion fun u =>
          (Y.filter (fun i => M i u = true)) ×ˢ (Z.filter (fun i => M i u = true))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ u ∈ D,
          ((Y.filter (fun i => M i u = true)) ×ˢ (Z.filter (fun i => M i u = true))).card :=
        Finset.card_biUnion_le
    _ = ∑ u ∈ D, degIn M Y u * degIn M Z u := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.card_product, degIn, degIn]

private lemma degIn_mono {m N : ℕ} (M : Fin m → Fin N → Bool) {Y1 Y2 : Finset (Fin m)}
    (hsub : Y1 ⊆ Y2) (u : Fin N) : degIn M Y1 u ≤ degIn M Y2 u :=
  Finset.card_le_card (Finset.filter_subset_filter _ hsub)

/-! ### 2. Elementary analytic and combinatorial helpers -/

private lemma sum_union_le_nat {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℕ) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  omega

private lemma sum_biUnion_le_nat {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℕ) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_nat (t a) (s.biUnion t) f).trans (Nat.add_le_add_left ih _)

private lemma choose_le_pow_real (n k : ℕ) : (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by
  have hnat : n.choose k ≤ n ^ k := by
    have h1 : k.factorial * n.choose k ≤ n ^ k := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n k
    have hfac : 1 ≤ k.factorial := Nat.factorial_pos k
    exact le_trans (Nat.le_mul_of_pos_left _ hfac) h1
  exact_mod_cast hnat

private lemma pow_le_rpow_inv_pow {x : ℝ} (hx : 1 ≤ x) {K u A : ℕ} (hK : 1 ≤ K)
    (hKuA : K * u ≤ A) :
    x ^ u ≤ (x ^ ((1 : ℝ) / (K : ℝ))) ^ A := by
  have hx0 : 0 ≤ x := by linarith
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : (u : ℝ) ≤ (A : ℝ) / (K : ℝ) := by
    rw [le_div_iff₀ hKpos]
    have hKuA' : ((K * u : ℕ) : ℝ) ≤ (A : ℝ) := Nat.cast_le.mpr hKuA
    push_cast at hKuA'
    linarith
  calc
    x ^ u = x ^ (u : ℝ) := (Real.rpow_natCast x u).symm
    _ ≤ x ^ ((A : ℝ) / (K : ℝ)) := Real.rpow_le_rpow_of_exponent_le hx hle
    _ = x ^ (((1 : ℝ) / (K : ℝ)) * (A : ℝ)) := by ring_nf
    _ = (x ^ ((1 : ℝ) / (K : ℝ))) ^ (A : ℝ) := Real.rpow_mul hx0 _ _
    _ = (x ^ ((1 : ℝ) / (K : ℝ))) ^ A := Real.rpow_natCast _ A

private lemma sum_Icc_pow_le_two_mul {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, r ^ k ≤ 2 * r := by
  have hgeom : ∀ k : ℕ, (1 - r) * (∑ j ∈ Finset.range k, r ^ j) = 1 - r ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hrange : ∑ j ∈ Finset.range n, r ^ j ≤ 2 := by
    have h1 := hgeom n
    have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
    have hs0 : 0 ≤ ∑ j ∈ Finset.range n, r ^ j :=
      Finset.sum_nonneg fun j _ => pow_nonneg hr0 j
    nlinarith
  have hshift : ∑ k ∈ Finset.Icc 1 n, r ^ k = r * ∑ j ∈ Finset.range n, r ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_range]
      omega
    · intro k1 hk1 k2 hk2 h
      rw [Finset.mem_Icc] at hk1 hk2
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hk' : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk']
      rw [pow_succ']
  rw [hshift]
  nlinarith

private lemma sum_range_pow_two (k : ℕ) :
    ∑ j ∈ Finset.range k, (2 : ℝ) ^ j = (2 : ℝ) ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma sum_pow_two_le_two_mul_of_le (S : Finset ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ y ∈ S, (2 : ℝ) ^ y ≤ B) :
    ∑ y ∈ S, (2 : ℝ) ^ y ≤ 2 * B := by
  by_cases hne : S.Nonempty
  · set ym := S.max' hne
    have hsub : S ⊆ Finset.range (ym + 1) := by
      intro y hy
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Finset.le_max' S y hy)
    have hym_mem : ym ∈ S := Finset.max'_mem S hne
    calc
      ∑ y ∈ S, (2 : ℝ) ^ y
        ≤ ∑ y ∈ Finset.range (ym + 1), (2 : ℝ) ^ y :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg (by norm_num) _
      _ = (2 : ℝ) ^ (ym + 1) - 1 := sum_range_pow_two (ym + 1)
      _ ≤ 2 * (2 : ℝ) ^ ym := by rw [pow_succ]; linarith
      _ ≤ 2 * B := by linarith [hS ym hym_mem]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    linarith

private lemma sum_Icc_pow_two_le_four_mul {Mmax : ℕ} (hMmax : 1 ≤ Mmax) :
    ∑ y ∈ Finset.Icc 1 (Nat.log 2 Mmax + 1), (2 : ℝ) ^ y ≤ 4 * (Mmax : ℝ) := by
  set L := Nat.log 2 Mmax + 1
  have hlog : 2 ^ Nat.log 2 Mmax ≤ Mmax := Nat.pow_log_le_self 2 (by omega)
  have h2L : (2 : ℝ) ^ L ≤ 2 * (Mmax : ℝ) := by
    have hnat : 2 ^ L ≤ 2 * Mmax := by
      calc
        2 ^ L = 2 ^ Nat.log 2 Mmax * 2 := pow_succ 2 (Nat.log 2 Mmax)
        _ ≤ Mmax * 2 := Nat.mul_le_mul_right 2 hlog
        _ = 2 * Mmax := mul_comm _ _
    exact_mod_cast hnat
  have hsub : Finset.Icc 1 L ⊆ Finset.range (L + 1) := by
    intro y hy
    rw [Finset.mem_Icc] at hy
    rw [Finset.mem_range]
    omega
  calc
    ∑ y ∈ Finset.Icc 1 L, (2 : ℝ) ^ y
      ≤ ∑ y ∈ Finset.range (L + 1), (2 : ℝ) ^ y :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg (by norm_num) _
    _ = (2 : ℝ) ^ (L + 1) - 1 := sum_range_pow_two (L + 1)
    _ ≤ 2 * (2 : ℝ) ^ L := by rw [pow_succ]; linarith
    _ ≤ 4 * (Mmax : ℝ) := by linarith

/-! ### 3. Joint disjoint-set column-degree upper tail -/

/-- Joint upper tail bound for column degrees in two disjoint row subsets `Y` and `Z`. -/
theorem sum_boolMatWeight_disjoint_cols_le
    {m N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Y Z : Finset (Fin m)} (hdisj : Disjoint Y Z)
    (D : Finset (Fin N)) (a b : Fin N → ℕ) :
    ∑ M : Fin m → Fin N → Bool,
      (if (∀ u ∈ D, a u ≤ degIn M Y u ∧ b u ≤ degIn M Z u)
        then boolMatWeight p M else 0) ≤
      ∏ u ∈ D, ((Y.card.choose (a u) : ℝ) * (Z.card.choose (b u) : ℝ) * p ^ (a u + b u)) := by
  classical
  let FamA : Finset (Fin N → Finset (Fin m)) :=
    Fintype.piFinset fun u => if u ∈ D then Y.powersetCard (a u) else {∅}
  let FamB : Finset (Fin N → Finset (Fin m)) :=
    Fintype.piFinset fun u => if u ∈ D then Z.powersetCard (b u) else {∅}
  let Fam : Finset ((Fin N → Finset (Fin m)) × (Fin N → Finset (Fin m))) := FamA ×ˢ FamB
  let mkE : (Fin N → Finset (Fin m)) × (Fin N → Finset (Fin m)) → Finset (Fin m × Fin N) :=
    fun AB => D.biUnion fun u =>
      (AB.1 u).image (fun i => (i, u)) ∪ (AB.2 u).image (fun i => (i, u))
  have hcov : ∀ M : Fin m → Fin N → Bool,
      (∀ u ∈ D, a u ≤ degIn M Y u ∧ b u ≤ degIn M Z u) →
      ∃ AB ∈ Fam, ∀ e ∈ mkE AB, M e.1 e.2 = true := by
    intro M hM
    have hchA : ∀ u : Fin N, ∃ s : Finset (Fin m),
        (u ∈ D → s ⊆ Y.filter (fun i => M i u = true) ∧ s.card = a u) ∧
        (u ∉ D → s = ∅) := by
      intro u
      by_cases hu : u ∈ D
      · rcases Finset.exists_subset_card_eq (hM u hu).1 with ⟨s, hs1, hs2⟩
        exact ⟨s, fun _ => ⟨hs1, hs2⟩, fun h => absurd hu h⟩
      · exact ⟨∅, fun h => absurd h hu, fun _ => rfl⟩
    have hchB : ∀ u : Fin N, ∃ s : Finset (Fin m),
        (u ∈ D → s ⊆ Z.filter (fun i => M i u = true) ∧ s.card = b u) ∧
        (u ∉ D → s = ∅) := by
      intro u
      by_cases hu : u ∈ D
      · rcases Finset.exists_subset_card_eq (hM u hu).2 with ⟨s, hs1, hs2⟩
        exact ⟨s, fun _ => ⟨hs1, hs2⟩, fun h => absurd hu h⟩
      · exact ⟨∅, fun h => absurd h hu, fun _ => rfl⟩
    choose A hA1 hA2 using hchA
    choose B hB1 hB2 using hchB
    refine ⟨(A, B), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · simp only [FamA, Fintype.mem_piFinset]
      intro u
      by_cases hu : u ∈ D
      · rw [ite_eq_left hu, Finset.mem_powersetCard]
        exact ⟨(hA1 u hu).1.trans (Finset.filter_subset _ _), (hA1 u hu).2⟩
      · rw [ite_eq_right hu, Finset.mem_singleton]
        exact hA2 u hu
    · simp only [FamB, Fintype.mem_piFinset]
      intro u
      by_cases hu : u ∈ D
      · rw [ite_eq_left hu, Finset.mem_powersetCard]
        exact ⟨(hB1 u hu).1.trans (Finset.filter_subset _ _), (hB1 u hu).2⟩
      · rw [ite_eq_right hu, Finset.mem_singleton]
        exact hB2 u hu
    · intro e he
      simp only [mkE, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image] at he
      rcases he with ⟨u, hu, ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩⟩
      · exact (Finset.mem_filter.mp ((hA1 u hu).1 hi)).2
      · exact (Finset.mem_filter.mp ((hB1 u hu).1 hi)).2
  have hcardE : ∀ AB ∈ Fam, (mkE AB).card = ∑ u ∈ D, (a u + b u) := by
    intro ⟨A, B⟩ hAB
    rcases Finset.mem_product.mp hAB with ⟨hA, hB⟩
    simp only [FamA, FamB, Fintype.mem_piFinset] at hA hB
    have hdisjCols : Set.PairwiseDisjoint (↑D : Set (Fin N))
        (fun u => (A u).image (fun i => (i, u)) ∪ (B u).image (fun i => (i, u))) := by
      intro u1 _ u2 _ hu12
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [Finset.mem_union, Finset.mem_image] at he1 he2
      have h1 : e.2 = u1 := by
        rcases he1 with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ <;> rfl
      have h2 : e.2 = u2 := by
        rcases he2 with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ <;> rfl
      exact hu12 (h1.symm.trans h2)
    rw [Finset.card_biUnion hdisjCols]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hAu := hA u
    have hBu := hB u
    rw [ite_eq_left hu, Finset.mem_powersetCard] at hAu hBu
    have hdisjAB : Disjoint ((A u).image (fun i => (i, u))) ((B u).image (fun i => (i, u))) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_image.mp he1 with ⟨i1, hi1, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨i2, hi2, hEq⟩
      have hi12 : i2 = i1 := (Prod.mk.inj hEq).1
      rw [hi12] at hi2
      exact Finset.disjoint_left.mp hdisj (hAu.1 hi1) (hBu.1 hi2)
    rw [Finset.card_union_of_disjoint hdisjAB,
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
      hAu.2, hBu.2]
  have hcardFamA : FamA.card = ∏ u ∈ D, Y.card.choose (a u) := by
    rw [Fintype.card_piFinset]
    have hite : ∀ u : Fin N,
        (if u ∈ D then Y.powersetCard (a u) else {∅}).card =
        if u ∈ D then Y.card.choose (a u) else 1 := by
      intro u
      by_cases hu : u ∈ D
      · rw [ite_eq_left hu, ite_eq_left hu, Finset.card_powersetCard]
      · rw [ite_eq_right hu, ite_eq_right hu, Finset.card_singleton]
    simp_rw [hite]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext u; simp
  have hcardFamB : FamB.card = ∏ u ∈ D, Z.card.choose (b u) := by
    rw [Fintype.card_piFinset]
    have hite : ∀ u : Fin N,
        (if u ∈ D then Z.powersetCard (b u) else {∅}).card =
        if u ∈ D then Z.card.choose (b u) else 1 := by
      intro u
      by_cases hu : u ∈ D
      · rw [ite_eq_left hu, ite_eq_left hu, Finset.card_powersetCard]
      · rw [ite_eq_right hu, ite_eq_right hu, Finset.card_singleton]
    simp_rw [hite]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext u; simp
  have hcardFam : (Fam.card : ℝ) =
      (∏ u ∈ D, (Y.card.choose (a u) : ℝ)) * (∏ u ∈ D, (Z.card.choose (b u) : ℝ)) := by
    rw [Finset.card_product, hcardFamA, hcardFamB, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod]
  calc
    ∑ M : Fin m → Fin N → Bool,
        (if (∀ u ∈ D, a u ≤ degIn M Y u ∧ b u ≤ degIn M Z u)
          then boolMatWeight p M else 0)
      ≤ ∑ AB ∈ Fam, ∑ M : Fin m → Fin N → Bool,
          (if ∀ e ∈ mkE AB, M e.1 e.2 = true then boolMatWeight p M else 0) :=
        sum_boolMatWeight_le_sum_of_exists hp0 hp1 Fam _ _ hcov
    _ = ∑ AB ∈ Fam, p ^ (∑ u ∈ D, (a u + b u)) := by
        refine Finset.sum_congr rfl fun AB hAB => ?_
        rw [sum_boolMatWeight_true_on, hcardE AB hAB]
    _ = (Fam.card : ℝ) * p ^ (∑ u ∈ D, (a u + b u)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (∏ u ∈ D, (Y.card.choose (a u) : ℝ)) * (∏ u ∈ D, (Z.card.choose (b u) : ℝ)) *
          (∏ u ∈ D, p ^ (a u + b u)) := by
        rw [hcardFam, Finset.prod_pow_eq_pow_sum]
    _ = ∏ u ∈ D, ((Y.card.choose (a u) : ℝ) * (Z.card.choose (b u) : ℝ) * p ^ (a u + b u)) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

/-! ### 4. Shared union-bound helper for fixed degree profiles `(α, β)` -/

private lemma sum_boolMatWeight_union {m N : ℕ} {α : Type*} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset α) (Q : (Fin m → Fin N → Bool) → Prop) [DecidablePred Q]
    (P : α → (Fin m → Fin N → Bool) → Prop) [∀ x, DecidablePred (P x)]
    (hcov : ∀ M, Q M → ∃ x ∈ S, P x M) :
    ∑ M : Fin m → Fin N → Bool, (if Q M then boolMatWeight p M else 0) ≤
      ∑ x ∈ S, ∑ M : Fin m → Fin N → Bool, (if P x M then boolMatWeight p M else 0) :=
  sum_boolMatWeight_le_sum_of_exists hp0 hp1 S Q P hcov

/-- For fixed sizes `(y, z, d)` and column degree profiles `α, β : Fin d → ℕ`, bound the
probability that there exist disjoint `Y, Z` of sizes `y, z` and `D` of size `d` whose
ordered column degrees dominate `(α, β)`. -/
private lemma sum_boolMatWeight_fixed_profile_le
    {m N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (y z d : ℕ) (α β : Fin d → ℕ) :
    open scoped Classical in
    ∑ M : Fin m → Fin N → Bool,
      (if ∃ Y ∈ (Finset.univ : Finset (Fin m)).powersetCard y,
          ∃ Z ∈ (Finset.univ : Finset (Fin m)).powersetCard z,
            Disjoint Y Z ∧
            ∃ D ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
              ∀ hD : D.card = d, ∀ u (hu : u ∈ D),
                α ((D.equivFinOfCardEq hD) ⟨u, hu⟩) ≤ degIn M Y u ∧
                β ((D.equivFinOfCardEq hD) ⟨u, hu⟩) ≤ degIn M Z u
        then boolMatWeight p M else 0) ≤
      (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) *
        (y : ℝ) ^ (∑ k : Fin d, α k) * (z : ℝ) ^ (∑ k : Fin d, β k) *
        p ^ ((∑ k : Fin d, α k) + (∑ k : Fin d, β k)) := by
  classical
  set A := ∑ k : Fin d, α k
  set B := ∑ k : Fin d, β k
  set PY := (Finset.univ : Finset (Fin m)).powersetCard y
  set PZ := (Finset.univ : Finset (Fin m)).powersetCard z
  set PD := (Finset.univ : Finset (Fin N)).powersetCard d
  have hstep1 :
      ∑ M : Fin m → Fin N → Bool,
        (if ∃ Y ∈ PY, ∃ Z ∈ PZ, Disjoint Y Z ∧ ∃ D ∈ PD,
            ∀ hD : D.card = d, ∀ u (hu : u ∈ D),
              α ((D.equivFinOfCardEq hD) ⟨u, hu⟩) ≤ degIn M Y u ∧
              β ((D.equivFinOfCardEq hD) ⟨u, hu⟩) ≤ degIn M Z u
          then boolMatWeight p M else 0) ≤
      ∑ Y ∈ PY, ∑ Z ∈ PZ, ∑ D ∈ PD,
        ∑ M : Fin m → Fin N → Bool,
          (if Disjoint Y Z ∧
              ∀ hD : D.card = d, ∀ u (hu : u ∈ D),
                α ((D.equivFinOfCardEq hD) ⟨u, hu⟩) ≤ degIn M Y u ∧
                β ((D.equivFinOfCardEq hD) ⟨u, hu⟩) ≤ degIn M Z u
            then boolMatWeight p M else 0) := by
    refine (sum_boolMatWeight_union hp0 hp1 PY _ _ (fun _ h => h)).trans ?_
    refine Finset.sum_le_sum fun Y _ => ?_
    refine (sum_boolMatWeight_union hp0 hp1 PZ _ _ (fun _ h => h)).trans ?_
    refine Finset.sum_le_sum fun Z _ => ?_
    refine sum_boolMatWeight_union hp0 hp1 PD _ _ ?_
    rintro M ⟨hdisj, D, hDmem, hdeg⟩
    exact ⟨D, hDmem, hdisj, hdeg⟩
  refine hstep1.trans ?_
  have hinner : ∀ Y ∈ PY, ∀ Z ∈ PZ, ∀ D ∈ PD,
      ∑ M : Fin m → Fin N → Bool,
        (if Disjoint Y Z ∧
            ∀ hD : D.card = d, ∀ u (hu : u ∈ D),
              α ((D.equivFinOfCardEq hD) ⟨u, hu⟩) ≤ degIn M Y u ∧
              β ((D.equivFinOfCardEq hD) ⟨u, hu⟩) ≤ degIn M Z u
          then boolMatWeight p M else 0) ≤
      (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B) := by
    intro Y hY Z hZ D hD
    have hYcard : Y.card = y := (Finset.mem_powersetCard.mp hY).2
    have hZcard : Z.card = z := (Finset.mem_powersetCard.mp hZ).2
    have hDcard : D.card = d := (Finset.mem_powersetCard.mp hD).2
    by_cases hdisj : Disjoint Y Z
    · let eD : D ≃ Fin d := D.equivFinOfCardEq hDcard
      let aD : Fin N → ℕ := fun u => if hu : u ∈ D then α (eD ⟨u, hu⟩) else 0
      let bD : Fin N → ℕ := fun u => if hu : u ∈ D then β (eD ⟨u, hu⟩) else 0
      have hle_disj :
          ∑ M : Fin m → Fin N → Bool,
            (if Disjoint Y Z ∧
                ∀ hD' : D.card = d, ∀ u (hu : u ∈ D),
                  α ((D.equivFinOfCardEq hD') ⟨u, hu⟩) ≤ degIn M Y u ∧
                  β ((D.equivFinOfCardEq hD') ⟨u, hu⟩) ≤ degIn M Z u
              then boolMatWeight p M else 0) ≤
          ∑ M : Fin m → Fin N → Bool,
            (if ∀ u ∈ D, aD u ≤ degIn M Y u ∧ bD u ≤ degIn M Z u
              then boolMatWeight p M else 0) := by
        refine Finset.sum_le_sum fun M _ => ?_
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso
          apply h2
          intro u hu
          simpa [aD, bD, eD, hu] using h1.2 hDcard u hu
        · exact boolMatWeight_nonneg hp0 hp1 M
        · exact le_rfl
      have hsumA : ∑ u ∈ D, aD u = A := by
        calc
          ∑ u ∈ D, aD u = ∑ x : D, aD x.1 := (Finset.sum_coe_sort D aD).symm
          _ = ∑ x : D, α (eD x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            simp [aD, x.2]
          _ = ∑ k : Fin d, α k := Fintype.sum_equiv eD _ _ (fun _ => rfl)
      have hsumB : ∑ u ∈ D, bD u = B := by
        calc
          ∑ u ∈ D, bD u = ∑ x : D, bD x.1 := (Finset.sum_coe_sort D bD).symm
          _ = ∑ x : D, β (eD x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            simp [bD, x.2]
          _ = ∑ k : Fin d, β k := Fintype.sum_equiv eD _ _ (fun _ => rfl)
      refine hle_disj.trans ((sum_boolMatWeight_disjoint_cols_le hp0 hp1 hdisj D aD bD).trans ?_)
      rw [hYcard, hZcard]
      calc
        ∏ u ∈ D, ((y.choose (aD u) : ℝ) * (z.choose (bD u) : ℝ) * p ^ (aD u + bD u))
          ≤ ∏ u ∈ D, ((y : ℝ) ^ (aD u) * (z : ℝ) ^ (bD u) * p ^ (aD u + bD u)) := by
            refine Finset.prod_le_prod₀
              (fun u _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
                (pow_nonneg hp0 _)) ?_
            intro u _
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp0 _)
            exact mul_le_mul (choose_le_pow_real y (aD u)) (choose_le_pow_real z (bD u))
              (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg y) _)
        _ = (∏ u ∈ D, (y : ℝ) ^ (aD u)) * (∏ u ∈ D, (z : ℝ) ^ (bD u)) *
              (∏ u ∈ D, p ^ (aD u + bD u)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        _ = (y : ℝ) ^ (∑ u ∈ D, aD u) * (z : ℝ) ^ (∑ u ∈ D, bD u) *
              p ^ (∑ u ∈ D, (aD u + bD u)) := by
            rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
        _ = (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B) := by
            rw [Finset.sum_add_distrib, hsumA, hsumB]
    · have hzero :
          ∑ M : Fin m → Fin N → Bool,
            (if Disjoint Y Z ∧
                ∀ hD' : D.card = d, ∀ u (hu : u ∈ D),
                  α ((D.equivFinOfCardEq hD') ⟨u, hu⟩) ≤ degIn M Y u ∧
                  β ((D.equivFinOfCardEq hD') ⟨u, hu⟩) ≤ degIn M Z u
              then boolMatWeight p M else 0) = 0 := by
        refine Finset.sum_eq_zero fun M _ => ?_
        simp [hdisj]
      rw [hzero]
      exact mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg y) A)
        (pow_nonneg (Nat.cast_nonneg z) B)) (pow_nonneg hp0 _)
  calc
    ∑ Y ∈ PY, ∑ Z ∈ PZ, ∑ D ∈ PD,
        ∑ M : Fin m → Fin N → Bool,
          (if Disjoint Y Z ∧
              ∀ hD : D.card = d, ∀ u (hu : u ∈ D),
                α ((D.equivFinOfCardEq hD) ⟨u, hu⟩) ≤ degIn M Y u ∧
                β ((D.equivFinOfCardEq hD) ⟨u, hu⟩) ≤ degIn M Z u
            then boolMatWeight p M else 0)
      ≤ ∑ _Y ∈ PY, ∑ _Z ∈ PZ, ∑ _D ∈ PD, ((y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)) :=
        Finset.sum_le_sum fun Y hY => Finset.sum_le_sum fun Z hZ =>
          Finset.sum_le_sum fun D hD => hinner Y hY Z hZ D hD
    _ = (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) *
          (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B) := by
        simp only [PY, PZ, PD, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring

/-! ### 5. Lemma 5.4: Sparse Intersection Probability Bound -/

private lemma sparse_prof_bound
    {m N Δ0 Msum Kint y z d A B : ℕ}
    (hm : 1 ≤ m) (hN : 1 ≤ N) (hKint : 1 ≤ Kint)
    (hy1 : 1 ≤ y) (hyM : y ≤ Msum) (hz1 : 1 ≤ z) (hzM : z ≤ Msum) (hd1 : 1 ≤ d)
    (hdA : d ≤ A) (hAB : A ≤ B) (hKint_le_A : Kint * (y + z) ≤ A)
    {p δ η : ℝ} (hp0 : 0 ≤ p) (hδ : 0 < δ) (hη0 : 0 < η) (hη1 : η < 1)
    (hδ_le_ΔB : δ * (y : ℝ) * (z : ℝ) ≤ (Δ0 : ℝ) * (B : ℝ))
    (hcase1_a : (m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * (Msum : ℝ) * p ≤ η)
    (hcase1_b : (N : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * (Msum : ℝ) * p ≤ η)
    (hbase_ge : (Msum : ℝ) ≤ Real.sqrt (Real.exp 1 * (N : ℝ) * ((Δ0 : ℝ) * (Kint : ℝ) / δ)))
    (hcase2 : (m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) *
        Real.sqrt (Real.exp 1 * (N : ℝ) * ((Δ0 : ℝ) * (Kint : ℝ) / δ)) * p ≤ η) :
    (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) *
      (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B) ≤
    η ^ d * (η ^ Kint) ^ y * (η ^ Kint) ^ z := by
  have hdB : d ≤ B := le_trans hdA hAB
  have hAB_ge : d + Kint * (y + z) ≤ A + B := by omega
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hm_bound : (m.choose y : ℝ) * (m.choose z : ℝ) ≤
      ((m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ))) ^ A := by
    calc
      (m.choose y : ℝ) * (m.choose z : ℝ)
        ≤ (m : ℝ) ^ y * (m : ℝ) ^ z :=
          mul_le_mul (choose_le_pow_real m y) (choose_le_pow_real m z)
            (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg m) y)
      _ = (m : ℝ) ^ (y + z) := (pow_add _ _ _).symm
      _ ≤ ((m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ))) ^ A :=
          pow_le_rpow_inv_pow hm1 hKint hKint_le_A
  have hη_AB :
      (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) *
        (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B) ≤ η ^ (A + B) := by
    by_cases hcase : Kint * d ≤ B
    · have hN_bound : (N.choose d : ℝ) ≤ ((N : ℝ) ^ ((1 : ℝ) / (Kint : ℝ))) ^ B :=
        (choose_le_pow_real N d).trans (pow_le_rpow_inv_pow hN1 hKint hcase)
      have h1 : (m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * (y : ℝ) * p ≤ η := by
        have hyM' : (y : ℝ) ≤ (Msum : ℝ) := Nat.cast_le.mpr hyM
        have h0 : 0 ≤ (m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg m) _
        have hmle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hyM' h0) hp0
        exact hmle.trans hcase1_a
      have h2 : (N : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * (z : ℝ) * p ≤ η := by
        have hzM' : (z : ℝ) ≤ (Msum : ℝ) := Nat.cast_le.mpr hzM
        have h0 : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg N) _
        have hnle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hzM' h0) hp0
        exact hnle.trans hcase1_b
      have hprod1 : (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) ≤
          ((m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ))) ^ A * ((N : ℝ) ^ ((1 : ℝ) / (Kint : ℝ))) ^ B :=
        mul_le_mul hm_bound hN_bound (Nat.cast_nonneg _)
          (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _) A)
      have hyzp_nonneg : 0 ≤ (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B) := by positivity
      calc
        (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) *
            (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)
          = ((m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ)) *
              ((y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)) := by ring
        _ ≤ (((m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ))) ^ A *
              ((N : ℝ) ^ ((1 : ℝ) / (Kint : ℝ))) ^ B) *
              ((y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)) :=
            mul_le_mul_of_nonneg_right hprod1 hyzp_nonneg
        _ = ((m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * (y : ℝ) * p) ^ A *
              ((N : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * (z : ℝ) * p) ^ B := by
            rw [pow_add, mul_pow, mul_pow, mul_pow, mul_pow]; ring
        _ ≤ η ^ A * η ^ B :=
            mul_le_mul
              (pow_le_pow_left₀ (by positivity) h1 A)
              (pow_le_pow_left₀ (by positivity) h2 B)
              (by positivity) (pow_nonneg hη0.le A)
        _ = η ^ (A + B) := (pow_add η A B).symm
    · set S := Real.sqrt (Real.exp 1 * (N : ℝ) * ((Δ0 : ℝ) * (Kint : ℝ) / δ))
      have hrad_nonneg : 0 ≤ Real.exp 1 * (N : ℝ) * ((Δ0 : ℝ) * (Kint : ℝ) / δ) := by positivity
      have hSsq : S ^ 2 = Real.exp 1 * (N : ℝ) * ((Δ0 : ℝ) * (Kint : ℝ) / δ) :=
        Real.sq_sqrt hrad_nonneg
      have hypos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (by omega)
      have hzpos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hS_ge_y : (y : ℝ) ≤ S := le_trans (Nat.cast_le.mpr hyM) hbase_ge
      have hS_ge_z : (z : ℝ) ≤ S := le_trans (Nat.cast_le.mpr hzM) hbase_ge
      have hSy_ge1 : 1 ≤ S / (y : ℝ) := (one_le_div hypos).mpr hS_ge_y
      have hSz_ge1 : 1 ≤ S / (z : ℝ) := (one_le_div hzpos).mpr hS_ge_z
      have hB_le : (B : ℝ) ≤ (Kint : ℝ) * (d : ℝ) := by
        have hnat : B ≤ Kint * d := by omega
        exact_mod_cast hnat
      have hyz_bound : (y : ℝ) * (z : ℝ) ≤ ((Δ0 : ℝ) * (Kint : ℝ) / δ) * (d : ℝ) := by
        have h1 : δ * ((y : ℝ) * (z : ℝ)) ≤ (Δ0 : ℝ) * (Kint : ℝ) * (d : ℝ) := by
          have hΔ0 : (0 : ℝ) ≤ (Δ0 : ℝ) := Nat.cast_nonneg Δ0
          calc
            δ * ((y : ℝ) * (z : ℝ)) = δ * (y : ℝ) * (z : ℝ) := by ring
            _ ≤ (Δ0 : ℝ) * (B : ℝ) := hδ_le_ΔB
            _ ≤ (Δ0 : ℝ) * ((Kint : ℝ) * (d : ℝ)) := mul_le_mul_of_nonneg_left hB_le hΔ0
            _ = (Δ0 : ℝ) * (Kint : ℝ) * (d : ℝ) := by ring
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
        linarith
      have hexp_le : Real.exp 1 * (N : ℝ) / (d : ℝ) ≤ (S / (y : ℝ)) * (S / (z : ℝ)) := by
        have h1 : Real.exp 1 * (N : ℝ) * ((y : ℝ) * (z : ℝ)) ≤
            Real.exp 1 * (N : ℝ) * (((Δ0 : ℝ) * (Kint : ℝ) / δ) * (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hyz_bound (by positivity)
        have h2 : Real.exp 1 * (N : ℝ) * ((y : ℝ) * (z : ℝ)) ≤ S ^ 2 * (d : ℝ) := by
          rw [hSsq]; linarith
        rw [div_mul_div_comm, div_le_div_iff₀ hdpos (mul_pos hypos hzpos)]
        linarith
      have hN_bound : (N.choose d : ℝ) ≤ (S / (y : ℝ)) ^ A * (S / (z : ℝ)) ^ B := by
        calc
          (N.choose d : ℝ)
            ≤ (Real.exp 1 * (N : ℝ) / (d : ℝ)) ^ d := choose_le_exp_mul_div_pow N hd1
          _ ≤ ((S / (y : ℝ)) * (S / (z : ℝ))) ^ d :=
              pow_le_pow_left₀ (by positivity) hexp_le d
          _ = (S / (y : ℝ)) ^ d * (S / (z : ℝ)) ^ d := mul_pow _ _ d
          _ ≤ (S / (y : ℝ)) ^ A * (S / (z : ℝ)) ^ B :=
              mul_le_mul (pow_le_pow_right₀ hSy_ge1 hdA) (pow_le_pow_right₀ hSz_ge1 hdB)
                (by positivity) (by positivity)
      have hprod2 : (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) ≤
          ((m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ))) ^ A * ((S / (y : ℝ)) ^ A * (S / (z : ℝ)) ^ B) :=
        mul_le_mul hm_bound hN_bound (Nat.cast_nonneg _)
          (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _) A)
      have hSp_le : S * p ≤ η := by
        have hm_rpow : (1 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) :=
          Real.one_le_rpow hm1 (by positivity)
        have hSp0 : 0 ≤ S * p := mul_nonneg (Real.sqrt_nonneg _) hp0
        have h1 : S * p ≤ (m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * (S * p) :=
          le_mul_of_one_le_left hSp0 hm_rpow
        calc S * p ≤ (m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * (S * p) := h1
          _ = (m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * S * p := by ring
          _ ≤ η := hcase2
      have hyzp_nonneg : 0 ≤ (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B) := by positivity
      have hcancel :
          (((m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ))) ^ A * ((S / (y : ℝ)) ^ A * (S / (z : ℝ)) ^ B)) *
            ((y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)) =
          ((m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * S * p) ^ A * (S * p) ^ B := by
        rw [pow_add, div_pow, div_pow, mul_pow, mul_pow, mul_pow]
        have hyA : (y : ℝ) ^ A ≠ 0 := pow_ne_zero A hypos.ne'
        have hzB : (z : ℝ) ^ B ≠ 0 := pow_ne_zero B hzpos.ne'
        field_simp
      calc
        (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) *
            (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)
          = ((m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ)) *
              ((y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)) := by ring
        _ ≤ (((m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ))) ^ A *
              ((S / (y : ℝ)) ^ A * (S / (z : ℝ)) ^ B)) *
              ((y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)) :=
            mul_le_mul_of_nonneg_right hprod2 hyzp_nonneg
        _ = ((m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * S * p) ^ A * (S * p) ^ B := hcancel
        _ ≤ η ^ A * η ^ B :=
            mul_le_mul
              (pow_le_pow_left₀ (by positivity) hcase2 A)
              (pow_le_pow_left₀ (by positivity) hSp_le B)
              (by positivity) (pow_nonneg hη0.le A)
        _ = η ^ (A + B) := (pow_add η A B).symm
  calc
    (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) *
        (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)
      ≤ η ^ (A + B) := hη_AB
    _ ≤ η ^ (d + Kint * (y + z)) := pow_le_pow_of_le_one hη0.le hη1.le hAB_ge
    _ = η ^ d * (η ^ Kint) ^ y * (η ^ Kint) ^ z := by
        rw [pow_add, mul_add, pow_add, pow_mul, pow_mul, mul_assoc]

/-- Lemma 5.4: upper bound on the probability that `M` has max column degree `≤ Δ0` yet admits
disjoint families `Y, Z` with `|Y| + |Z| ≤ Msum` and more than `δ |Y| |Z| + K1 (|Y| + |Z|)`
intersection-graph edges between `Y` and `Z`. -/
theorem prob_sparse_inter_bad_le
    {m N Δ0 Msum Kint : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) (hΔ : 1 ≤ Δ0) (hKint : 1 ≤ Kint)
    {p δ K1 η : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 < δ) (hK1 : 0 ≤ K1) (hη0 : 0 < η) (hη1 : η < 1)
    (hK1_ge : (Kint : ℝ) * (Δ0 : ℝ) ≤ K1)
    (hcase1_a : (m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * (Msum : ℝ) * p ≤ η)
    (hcase1_b : (N : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * (Msum : ℝ) * p ≤ η)
    (hbase_ge : (Msum : ℝ) ≤ Real.sqrt (Real.exp 1 * (N : ℝ) * ((Δ0 : ℝ) * (Kint : ℝ) / δ)))
    (hcase2 : (m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) *
        Real.sqrt (Real.exp 1 * (N : ℝ) * ((Δ0 : ℝ) * (Kint : ℝ) / δ)) * p ≤ η)
    (hgeom : (Δ0 : ℝ) ^ 2 * η ≤ 1 / 2)
    (hgeom2 : η ^ Kint ≤ 1 / 2) :
    open scoped Classical in
    ∑ M : Fin m → Fin N → Bool,
      (if (∀ u : Fin N, degIn M Finset.univ u ≤ Δ0) ∧
          ∃ Y Z : Finset (Fin m), Disjoint Y Z ∧ Y.card + Z.card ≤ Msum ∧
            δ * (Y.card : ℝ) * (Z.card : ℝ) + K1 * ((Y.card : ℝ) + (Z.card : ℝ)) < (bipEdges M Y Z : ℝ)
        then boolMatWeight p M else 0)
    ≤ 16 * (Δ0 : ℝ) ^ 2 * η * (η ^ Kint) ^ 2 := by
  classical
  let Prof : (d : ℕ) → Finset (Fin d → ℕ) := fun d =>
    Fintype.piFinset fun _ : Fin d => Finset.Icc 1 Δ0
  let GoodProf (y z d : ℕ) (α β : Fin d → ℕ) : Prop :=
    let A := ∑ k : Fin d, α k
    let B := ∑ k : Fin d, β k
    Kint * (y + z) ≤ A ∧ A ≤ B ∧ δ * (y : ℝ) * (z : ℝ) ≤ (Δ0 : ℝ) * (B : ℝ)
  let HasWit (y z d : ℕ) (α β : Fin d → ℕ) (M : Fin m → Fin N → Bool) : Prop :=
    ∃ Y ∈ (Finset.univ : Finset (Fin m)).powersetCard y,
      ∃ Z ∈ (Finset.univ : Finset (Fin m)).powersetCard z,
        Disjoint Y Z ∧
        ∃ D ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
          ∀ hD : D.card = d, ∀ u (hu : u ∈ D),
            α ((D.equivFinOfCardEq hD) ⟨u, hu⟩) ≤ degIn M Y u ∧
            β ((D.equivFinOfCardEq hD) ⟨u, hu⟩) ≤ degIn M Z u
  -- Deterministic witness extraction (with WLOG A ≤ B by symmetry of (Y, Z))
  have hcov_y : ∀ M : Fin m → Fin N → Bool,
      ((∀ u : Fin N, degIn M Finset.univ u ≤ Δ0) ∧
        ∃ Y Z : Finset (Fin m), Disjoint Y Z ∧ Y.card + Z.card ≤ Msum ∧
          δ * (Y.card : ℝ) * (Z.card : ℝ) + K1 * ((Y.card : ℝ) + (Z.card : ℝ)) < (bipEdges M Y Z : ℝ)) →
      ∃ y ∈ Finset.Icc 1 Msum, ∃ z ∈ Finset.Icc 1 Msum, ∃ d ∈ Finset.Icc 1 N,
        ∃ α ∈ Prof d, ∃ β ∈ Prof d, GoodProf y z d α β ∧ HasWit y z d α β M := by
    rintro M ⟨hdeg, Y0, Z0, hdisj0, hsum0, hlt0⟩
    set D0 := Finset.univ.filter (fun u : Fin N => 1 ≤ degIn M Y0 u ∧ 1 ≤ degIn M Z0 u)
    -- Swap (Y0, Z0) if necessary so ∑_{u ∈ D} degIn M Y u ≤ ∑_{u ∈ D} degIn M Z u
    have hsym : ∃ Y Z : Finset (Fin m), Disjoint Y Z ∧ Y.card + Z.card ≤ Msum ∧
        δ * (Y.card : ℝ) * (Z.card : ℝ) + K1 * ((Y.card : ℝ) + (Z.card : ℝ)) < (bipEdges M Y Z : ℝ) ∧
        let D := Finset.univ.filter (fun u : Fin N => 1 ≤ degIn M Y u ∧ 1 ≤ degIn M Z u)
        ∑ u ∈ D, degIn M Y u ≤ ∑ u ∈ D, degIn M Z u := by
      by_cases hle : ∑ u ∈ D0, degIn M Y0 u ≤ ∑ u ∈ D0, degIn M Z0 u
      · exact ⟨Y0, Z0, hdisj0, hsum0, hlt0, hle⟩
      · refine ⟨Z0, Y0, hdisj0.symm, by omega, ?_, ?_⟩
        · rw [bipEdges_comm]
          linarith
        · have hDeq : Finset.univ.filter (fun u : Fin N => 1 ≤ degIn M Z0 u ∧ 1 ≤ degIn M Y0 u) = D0 := by
            ext u; simp only [D0, Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
          rw [hDeq]
          omega
    rcases hsym with ⟨Y, Z, hdisj, hsum, hlt, hAB⟩
    set D := Finset.univ.filter (fun u : Fin N => 1 ≤ degIn M Y u ∧ 1 ≤ degIn M Z u)
    set y := Y.card
    set z := Z.card
    set d := D.card
    have hbip_pos : 0 < bipEdges M Y Z := by
      have h0 : 0 ≤ δ * (y : ℝ) * (z : ℝ) + K1 * ((y : ℝ) + (z : ℝ)) := by positivity
      have h1 : (0 : ℝ) < (bipEdges M Y Z : ℝ) := lt_of_le_of_lt h0 hlt
      exact_mod_cast h1
    have hy1 : 1 ≤ y := by
      by_contra hy0
      have hYe : Y = ∅ := Finset.card_eq_zero.mp (by omega)
      have hle : bipEdges M Y Z ≤ 0 := by
        calc bipEdges M Y Z ≤ Y.card * Z.card := bipEdges_le_card_mul M Y Z
          _ = 0 := by simp [hYe]
      omega
    have hz1 : 1 ≤ z := by
      by_contra hz0
      have hZe : Z = ∅ := Finset.card_eq_zero.mp (by omega)
      have hle : bipEdges M Y Z ≤ 0 := by
        calc bipEdges M Y Z ≤ Y.card * Z.card := bipEdges_le_card_mul M Y Z
          _ = 0 := by simp [hZe]
      omega
    have hbip_sum := bipEdges_le_sum_degIn M Y Z
    have hd1 : 1 ≤ d := by
      by_contra hd0
      have hDe : D = ∅ := Finset.card_eq_zero.mp (by omega)
      change bipEdges M Y Z ≤ ∑ u ∈ D, degIn M Y u * degIn M Z u at hbip_sum
      rw [hDe, Finset.sum_empty] at hbip_sum
      omega
    have hdN : d ≤ N := by
      calc d ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = N := by simp
    let eD : D ≃ Fin d := D.equivFinOfCardEq rfl
    let α : Fin d → ℕ := fun k => degIn M Y (eD.symm k).1
    let β : Fin d → ℕ := fun k => degIn M Z (eD.symm k).1
    have hα_mem : α ∈ Prof d := by
      simp only [Prof, Fintype.mem_piFinset, Finset.mem_Icc]
      intro k
      have hu := (Finset.mem_filter.mp (eD.symm k).2).2
      exact ⟨hu.1, le_trans (degIn_mono M (Finset.subset_univ Y) _) (hdeg _)⟩
    have hβ_mem : β ∈ Prof d := by
      simp only [Prof, Fintype.mem_piFinset, Finset.mem_Icc]
      intro k
      have hu := (Finset.mem_filter.mp (eD.symm k).2).2
      exact ⟨hu.2, le_trans (degIn_mono M (Finset.subset_univ Z) _) (hdeg _)⟩
    have hsumα : ∑ k : Fin d, α k = ∑ u ∈ D, degIn M Y u := by
      calc
        ∑ k : Fin d, α k = ∑ x : D, degIn M Y x.1 := Fintype.sum_equiv eD.symm _ _ (fun _ => rfl)
        _ = ∑ u ∈ D, degIn M Y u := Finset.sum_coe_sort D _
    have hsumβ : ∑ k : Fin d, β k = ∑ u ∈ D, degIn M Z u := by
      calc
        ∑ k : Fin d, β k = ∑ x : D, degIn M Z x.1 := Fintype.sum_equiv eD.symm _ _ (fun _ => rfl)
        _ = ∑ u ∈ D, degIn M Z u := Finset.sum_coe_sort D _
    have hbip_le_ΔA : bipEdges M Y Z ≤ Δ0 * ∑ u ∈ D, degIn M Y u := by
      calc
        bipEdges M Y Z ≤ ∑ u ∈ D, degIn M Y u * degIn M Z u := hbip_sum
        _ ≤ ∑ u ∈ D, degIn M Y u * Δ0 := by
          refine Finset.sum_le_sum fun u _ => Nat.mul_le_mul_left _ ?_
          exact le_trans (degIn_mono M (Finset.subset_univ Z) u) (hdeg u)
        _ = (∑ u ∈ D, degIn M Y u) * Δ0 := (Finset.sum_mul _ _ _).symm
        _ = Δ0 * ∑ u ∈ D, degIn M Y u := mul_comm _ _
    have hbip_real : (bipEdges M Y Z : ℝ) ≤ (Δ0 : ℝ) * (∑ u ∈ D, degIn M Y u : ℕ) := by
      exact_mod_cast hbip_le_ΔA
    have hKint_le_A : Kint * (y + z) ≤ ∑ k : Fin d, α k := by
      rw [hsumα]
      have hΔpos : (0 : ℝ) < (Δ0 : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : (Kint : ℝ) * (Δ0 : ℝ) * ((y : ℝ) + (z : ℝ)) <
          (Δ0 : ℝ) * ((∑ u ∈ D, degIn M Y u : ℕ) : ℝ) := by
        have hδyz : 0 ≤ δ * (y : ℝ) * (z : ℝ) := by positivity
        have h2 : (Kint : ℝ) * (Δ0 : ℝ) * ((y : ℝ) + (z : ℝ)) ≤ K1 * ((y : ℝ) + (z : ℝ)) :=
          mul_le_mul_of_nonneg_right hK1_ge (by positivity)
        linarith
      have h2 : (Kint : ℝ) * ((y : ℝ) + (z : ℝ)) < ((∑ u ∈ D, degIn M Y u : ℕ) : ℝ) := by
        nlinarith
      have h3 : ((Kint * (y + z) : ℕ) : ℝ) < ((∑ u ∈ D, degIn M Y u : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_add]
        exact h2
      exact Nat.le_of_lt (Nat.cast_lt.mp h3)
    have hδ_le_ΔB : δ * (y : ℝ) * (z : ℝ) ≤ (Δ0 : ℝ) * ((∑ k : Fin d, β k : ℕ) : ℝ) := by
      rw [hsumβ]
      have hK1yz : 0 ≤ K1 * ((y : ℝ) + (z : ℝ)) := by positivity
      have hAB' : ((∑ u ∈ D, degIn M Y u : ℕ) : ℝ) ≤ ((∑ u ∈ D, degIn M Z u : ℕ) : ℝ) :=
        Nat.cast_le.mpr hAB
      have hΔ0 : (0 : ℝ) ≤ (Δ0 : ℝ) := Nat.cast_nonneg Δ0
      nlinarith
    refine ⟨y, Finset.mem_Icc.mpr ⟨hy1, by omega⟩,
      z, Finset.mem_Icc.mpr ⟨hz1, by omega⟩,
      d, Finset.mem_Icc.mpr ⟨hd1, hdN⟩,
      α, hα_mem, β, hβ_mem, ⟨hKint_le_A, by rw [hsumα, hsumβ]; exact hAB, hδ_le_ΔB⟩, ?_⟩
    refine ⟨Y, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
      Z, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, hdisj,
      D, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, ?_⟩
    intro _ u hu
    simp [α, β, eD]
  -- Core per-profile analytic bound: each valid `(y, z, d, α, β)` contributes `≤ η^d * (η^Kint)^(y+z)`
  have hprof_bound : ∀ y ∈ Finset.Icc 1 Msum, ∀ z ∈ Finset.Icc 1 Msum, ∀ d ∈ Finset.Icc 1 N,
      ∀ α ∈ Prof d, ∀ β ∈ Prof d, GoodProf y z d α β →
      (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) *
        (y : ℝ) ^ (∑ k : Fin d, α k) * (z : ℝ) ^ (∑ k : Fin d, β k) *
        p ^ ((∑ k : Fin d, α k) + (∑ k : Fin d, β k)) ≤
      η ^ d * (η ^ Kint) ^ y * (η ^ Kint) ^ z := by
    intro y hy z hz d hd α hα β hβ hgood
    rw [Finset.mem_Icc] at hy hz hd
    simp only [Prof, Fintype.mem_piFinset, Finset.mem_Icc] at hα hβ
    have hdA : d ≤ ∑ k : Fin d, α k := by
      calc d = ∑ _k : Fin d, 1 := by simp
        _ ≤ ∑ k : Fin d, α k := Finset.sum_le_sum fun k _ => (hα k).1
    exact sparse_prof_bound hm hN hKint hy.1 hy.2 hz.1 hz.2 hd.1 hdA hgood.2.1 hgood.1
      hp0 hδ hη0 hη1 hgood.2.2 hcase1_a hcase1_b hbase_ge hcase2
  -- Assemble the union bound over `(y, z, d, α, β)`
  have hunion :
      ∑ M : Fin m → Fin N → Bool,
        (if (∀ u : Fin N, degIn M Finset.univ u ≤ Δ0) ∧
            ∃ Y Z : Finset (Fin m), Disjoint Y Z ∧ Y.card + Z.card ≤ Msum ∧
              δ * (Y.card : ℝ) * (Z.card : ℝ) + K1 * ((Y.card : ℝ) + (Z.card : ℝ)) < (bipEdges M Y Z : ℝ)
          then boolMatWeight p M else 0) ≤
      ∑ y ∈ Finset.Icc 1 Msum, ∑ z ∈ Finset.Icc 1 Msum, ∑ d ∈ Finset.Icc 1 N,
        ∑ α ∈ Prof d, ∑ β ∈ Prof d,
          ∑ M : Fin m → Fin N → Bool,
            (if GoodProf y z d α β ∧ HasWit y z d α β M then boolMatWeight p M else 0) := by
    refine (sum_boolMatWeight_union hp0 hp1 (Finset.Icc 1 Msum) _ _ hcov_y).trans ?_
    refine Finset.sum_le_sum fun y _ => ?_
    refine (sum_boolMatWeight_union hp0 hp1 (Finset.Icc 1 Msum) _ _ (fun _ h => h)).trans ?_
    refine Finset.sum_le_sum fun z _ => ?_
    refine (sum_boolMatWeight_union hp0 hp1 (Finset.Icc 1 N) _ _ (fun _ h => h)).trans ?_
    refine Finset.sum_le_sum fun d _ => ?_
    refine (sum_boolMatWeight_union hp0 hp1 (Prof d) _ _ (fun _ h => h)).trans ?_
    refine Finset.sum_le_sum fun α _ => ?_
    exact sum_boolMatWeight_union hp0 hp1 (Prof d) _ _ (fun _ h => h)
  have hcardProf : ∀ d : ℕ, ((Prof d).card : ℝ) = (Δ0 : ℝ) ^ d := by
    intro d
    have hnat : (Prof d).card = Δ0 ^ d := by
      simp [Prof, Fintype.card_piFinset, Nat.card_Icc]
    exact_mod_cast hnat
  calc
    ∑ M : Fin m → Fin N → Bool,
        (if (∀ u : Fin N, degIn M Finset.univ u ≤ Δ0) ∧
            ∃ Y Z : Finset (Fin m), Disjoint Y Z ∧ Y.card + Z.card ≤ Msum ∧
              δ * (Y.card : ℝ) * (Z.card : ℝ) + K1 * ((Y.card : ℝ) + (Z.card : ℝ)) < (bipEdges M Y Z : ℝ)
          then boolMatWeight p M else 0)
      ≤ ∑ y ∈ Finset.Icc 1 Msum, ∑ z ∈ Finset.Icc 1 Msum, ∑ d ∈ Finset.Icc 1 N,
          ∑ _α ∈ Prof d, ∑ _β ∈ Prof d, (η ^ d * (η ^ Kint) ^ y * (η ^ Kint) ^ z) := by
        refine hunion.trans (Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun z hz =>
          Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun α hα => Finset.sum_le_sum fun β hβ => ?_)
        by_cases hgood : GoodProf y z d α β
        · have hle_wit :
              ∑ M : Fin m → Fin N → Bool,
                (if GoodProf y z d α β ∧ HasWit y z d α β M then boolMatWeight p M else 0) =
              ∑ M : Fin m → Fin N → Bool,
                (if HasWit y z d α β M then boolMatWeight p M else 0) := by
            refine Finset.sum_congr rfl fun M _ => by simp [hgood]
          rw [hle_wit]
          exact (sum_boolMatWeight_fixed_profile_le hp0 hp1 y z d α β).trans
            (hprof_bound y hy z hz d hd α hα β hβ hgood)
        · have hzero :
              ∑ M : Fin m → Fin N → Bool,
                (if GoodProf y z d α β ∧ HasWit y z d α β M then boolMatWeight p M else 0) = 0 := by
            refine Finset.sum_eq_zero fun M _ => by simp [hgood]
          rw [hzero]
          positivity
    _ = (∑ d ∈ Finset.Icc 1 N, ((Δ0 : ℝ) ^ 2 * η) ^ d) *
        (∑ y ∈ Finset.Icc 1 Msum, (η ^ Kint) ^ y) *
        (∑ z ∈ Finset.Icc 1 Msum, (η ^ Kint) ^ z) := by
        have hinner : ∀ y z d : ℕ,
            ∑ _α ∈ Prof d, ∑ _β ∈ Prof d, (η ^ d * (η ^ Kint) ^ y * (η ^ Kint) ^ z) =
              ((Δ0 : ℝ) ^ 2 * η) ^ d * (η ^ Kint) ^ y * (η ^ Kint) ^ z := by
          intro y z d
          simp only [Finset.sum_const, nsmul_eq_mul, hcardProf]
          rw [mul_pow, ← pow_mul]
          ring
        simp_rw [hinner]
        have hsum1 : ∀ y z : ℕ,
            ∑ d ∈ Finset.Icc 1 N, ((Δ0 : ℝ) ^ 2 * η) ^ d * (η ^ Kint) ^ y * (η ^ Kint) ^ z =
              (∑ d ∈ Finset.Icc 1 N, ((Δ0 : ℝ) ^ 2 * η) ^ d) * (η ^ Kint) ^ y * (η ^ Kint) ^ z := by
          intro y z
          rw [Finset.sum_mul, Finset.sum_mul]
        have hsum2 : ∀ y : ℕ,
            ∑ z ∈ Finset.Icc 1 Msum,
              (∑ d ∈ Finset.Icc 1 N, ((Δ0 : ℝ) ^ 2 * η) ^ d) * (η ^ Kint) ^ y * (η ^ Kint) ^ z =
              (∑ d ∈ Finset.Icc 1 N, ((Δ0 : ℝ) ^ 2 * η) ^ d) * (η ^ Kint) ^ y *
                (∑ z ∈ Finset.Icc 1 Msum, (η ^ Kint) ^ z) := by
          intro y
          rw [← Finset.mul_sum]
        simp_rw [hsum1, hsum2, ← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ (2 * ((Δ0 : ℝ) ^ 2 * η)) * (2 * η ^ Kint) * (2 * η ^ Kint) := by
        have hs1 := sum_Icc_pow_le_two_mul (by positivity : 0 ≤ (Δ0 : ℝ) ^ 2 * η) hgeom N
        have hs2 := sum_Icc_pow_le_two_mul (pow_nonneg hη0.le Kint) hgeom2 Msum
        have hpos1 : 0 ≤ ∑ d ∈ Finset.Icc 1 N, ((Δ0 : ℝ) ^ 2 * η) ^ d :=
          Finset.sum_nonneg fun _ _ => by positivity
        have hpos2 : 0 ≤ ∑ y ∈ Finset.Icc 1 Msum, (η ^ Kint) ^ y :=
          Finset.sum_nonneg fun _ _ => by positivity
        refine mul_le_mul (mul_le_mul hs1 hs2 hpos2 (by positivity)) hs2 hpos2 (by positivity)
    _ ≤ 16 * (Δ0 : ℝ) ^ 2 * η * (η ^ Kint) ^ 2 := by
        have hnonneg : 0 ≤ (Δ0 : ℝ) ^ 2 * η * (η ^ Kint) ^ 2 := by positivity
        linarith

/-! ### 6. Lemma 5.5: Asymmetric Intersection Probability Bound -/

/-- Lemma 5.5: upper bound on the probability that `M` has max column degree `≤ Δ0` and
Property 5.3 for sets of size `≤ Ymax`, yet admits disjoint families `Y, Z` with `1 ≤ |Y| ≤ Ymax`,
`Zmin_mult * |Y| ≤ |Z| ≤ Zmax`, and more than `C_asym * |Z|` intersection-graph edges. -/
theorem prob_asym_inter_bad_le
    {m N Δ0 Ymax Zmin_mult Zmax C_asym Kint : ℕ}
    (hm : 1 ≤ m) (hN : 1 ≤ N) (hΔ : 1 ≤ Δ0) (hKint : 1 ≤ Kint)
    {p η : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hη0 : 0 < η) (hη1 : η < 1)
    (hZmin1 : Δ0 * Δ0 ≤ Zmin_mult)
    (hZmin2 : 2 * Kint * Δ0 ≤ Zmin_mult)
    (hCasym : 1 + 14 * Kint ≤ C_asym)
    (hcase1_a : (m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * (Ymax : ℝ) * p ≤ η)
    (hcase1_b : ((m : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * (Zmax : ℝ) * p ≤ η)
    (hbase_ge : (Zmax : ℝ) ≤ Real.sqrt (Real.exp 1 * (N : ℝ)))
    (hcase2_a : (m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * Real.sqrt (Real.exp 1 * (N : ℝ)) * (Ymax : ℝ) * p ≤ η)
    (hcase2_b : (m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * Real.sqrt (Real.exp 1 * (N : ℝ)) * p ≤ η)
    (hgeom : (Δ0 : ℝ) ^ 2 * η ≤ 1 / 2)
    (hgeom2 : η ^ Kint ≤ 1 / 2) :
    open scoped Classical in
    ∑ M : Fin m → Fin N → Bool,
      (if (∀ u : Fin N, degIn M Finset.univ u ≤ Δ0) ∧
          (∀ Hset : Finset (Fin m), Hset.card ≤ Ymax →
            (Finset.univ.filter (fun u : Fin N => 8 ≤ degIn M Hset u)).card ≤ Hset.card) ∧
          ∃ Y Z : Finset (Fin m), Disjoint Y Z ∧ 1 ≤ Y.card ∧ Y.card ≤ Ymax ∧
            Zmin_mult * Y.card ≤ Z.card ∧ Z.card ≤ Zmax ∧
            C_asym * Z.card < bipEdges M Y Z
        then boolMatWeight p M else 0)
    ≤ 8 * (Δ0 : ℝ) ^ 2 * η * (η ^ Kint) ^ 2 := by
  classical
  let Prof : (d : ℕ) → Finset (Fin d → ℕ) := fun d =>
    Fintype.piFinset fun _ : Fin d => Finset.Icc 1 Δ0
  let GoodProf (y z d : ℕ) (α β : Fin d → ℕ) : Prop :=
    2 * Kint * y ≤ (∑ k : Fin d, α k) ∧ 2 * Kint * z ≤ (∑ k : Fin d, β k)
  let HasWit (y z d : ℕ) (α β : Fin d → ℕ) (M : Fin m → Fin N → Bool) : Prop :=
    ∃ Y ∈ (Finset.univ : Finset (Fin m)).powersetCard y,
      ∃ Z ∈ (Finset.univ : Finset (Fin m)).powersetCard z,
        Disjoint Y Z ∧
        ∃ D ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
          ∀ hD : D.card = d, ∀ u (hu : u ∈ D),
            α ((D.equivFinOfCardEq hD) ⟨u, hu⟩) ≤ degIn M Y u ∧
            β ((D.equivFinOfCardEq hD) ⟨u, hu⟩) ≤ degIn M Z u
  -- Witness extraction
  have hcov_y : ∀ M : Fin m → Fin N → Bool,
      ((∀ u : Fin N, degIn M Finset.univ u ≤ Δ0) ∧
        (∀ Hset : Finset (Fin m), Hset.card ≤ Ymax →
          (Finset.univ.filter (fun u : Fin N => 8 ≤ degIn M Hset u)).card ≤ Hset.card) ∧
        ∃ Y Z : Finset (Fin m), Disjoint Y Z ∧ 1 ≤ Y.card ∧ Y.card ≤ Ymax ∧
          Zmin_mult * Y.card ≤ Z.card ∧ Z.card ≤ Zmax ∧
          C_asym * Z.card < bipEdges M Y Z) →
      ∃ y ∈ Finset.Icc 1 Ymax, ∃ z ∈ Finset.Icc 1 Zmax, ∃ d ∈ Finset.Icc 1 N,
        ∃ α ∈ Prof d, ∃ β ∈ Prof d, GoodProf y z d α β ∧ HasWit y z d α β M := by
    rintro M ⟨hdeg, hP53, Y, Z, hdisj, hy1, hyMax, hZmin, hzMax, hlt⟩
    set D := Finset.univ.filter (fun u : Fin N => 1 ≤ degIn M Y u ∧ 1 ≤ degIn M Z u)
    set y := Y.card
    set z := Z.card
    set d := D.card
    have hz1 : 1 ≤ z := by
      have hZm1 : 1 ≤ Zmin_mult := le_trans (Nat.mul_pos (by omega) (by omega)) hZmin1
      have : 1 * 1 ≤ Zmin_mult * y := Nat.mul_le_mul hZm1 hy1
      omega
    have hbip_sum := bipEdges_le_sum_degIn M Y Z
    have hd1 : 1 ≤ d := by
      by_contra hd0
      have hDe : D = ∅ := Finset.card_eq_zero.mp (by omega)
      change bipEdges M Y Z ≤ ∑ u ∈ D, degIn M Y u * degIn M Z u at hbip_sum
      rw [hDe, Finset.sum_empty] at hbip_sum
      omega
    have hdN : d ≤ N := by
      calc d ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = N := by simp
    let eD : D ≃ Fin d := D.equivFinOfCardEq rfl
    let α : Fin d → ℕ := fun k => degIn M Y (eD.symm k).1
    let β : Fin d → ℕ := fun k => degIn M Z (eD.symm k).1
    have hα_mem : α ∈ Prof d := by
      simp only [Prof, Fintype.mem_piFinset, Finset.mem_Icc]
      intro k
      have hu := (Finset.mem_filter.mp (eD.symm k).2).2
      exact ⟨hu.1, le_trans (degIn_mono M (Finset.subset_univ Y) _) (hdeg _)⟩
    have hβ_mem : β ∈ Prof d := by
      simp only [Prof, Fintype.mem_piFinset, Finset.mem_Icc]
      intro k
      have hu := (Finset.mem_filter.mp (eD.symm k).2).2
      exact ⟨hu.2, le_trans (degIn_mono M (Finset.subset_univ Z) _) (hdeg _)⟩
    have hsumα : ∑ k : Fin d, α k = ∑ u ∈ D, degIn M Y u := by
      calc
        ∑ k : Fin d, α k = ∑ x : D, degIn M Y x.1 := Fintype.sum_equiv eD.symm _ _ (fun _ => rfl)
        _ = ∑ u ∈ D, degIn M Y u := Finset.sum_coe_sort D _
    have hsumβ : ∑ k : Fin d, β k = ∑ u ∈ D, degIn M Z u := by
      calc
        ∑ k : Fin d, β k = ∑ x : D, degIn M Z x.1 := Fintype.sum_equiv eD.symm _ _ (fun _ => rfl)
        _ = ∑ u ∈ D, degIn M Z u := Finset.sum_coe_sort D _
    -- Bound `2 * Kint * y ≤ A`
    have hA_ge : 2 * Kint * y ≤ ∑ k : Fin d, α k := by
      rw [hsumα]
      have hbip_le_ΔA : bipEdges M Y Z ≤ Δ0 * ∑ u ∈ D, degIn M Y u := by
        calc
          bipEdges M Y Z ≤ ∑ u ∈ D, degIn M Y u * degIn M Z u := hbip_sum
          _ ≤ ∑ u ∈ D, degIn M Y u * Δ0 := by
            refine Finset.sum_le_sum fun u _ => Nat.mul_le_mul_left _ ?_
            exact le_trans (degIn_mono M (Finset.subset_univ Z) u) (hdeg u)
          _ = (∑ u ∈ D, degIn M Y u) * Δ0 := (Finset.sum_mul _ _ _).symm
          _ = Δ0 * ∑ u ∈ D, degIn M Y u := mul_comm _ _
      have h1 : Δ0 * (2 * Kint * y) ≤ Δ0 * ∑ u ∈ D, degIn M Y u := by
        calc
          Δ0 * (2 * Kint * y) = (2 * Kint * Δ0) * y := by ring
          _ ≤ Zmin_mult * y := Nat.mul_le_mul_right y hZmin2
          _ ≤ z := hZmin
          _ ≤ C_asym * z := Nat.le_mul_of_pos_left z (by omega)
          _ ≤ bipEdges M Y Z := Nat.le_of_lt hlt
          _ ≤ Δ0 * ∑ u ∈ D, degIn M Y u := hbip_le_ΔA
      exact Nat.le_of_mul_le_mul_left h1 (by omega)
    -- Bound `2 * Kint * z ≤ B` via Property 5.3 split of `D` into `degIn M Y u ≥ 8` vs `≤ 7`
    have hB_ge : 2 * Kint * z ≤ ∑ k : Fin d, β k := by
      rw [hsumβ]
      set Dhi := D.filter (fun u => 8 ≤ degIn M Y u)
      set Dlo := D.filter (fun u => ¬ (8 ≤ degIn M Y u))
      have hsplit : ∑ u ∈ D, degIn M Y u * degIn M Z u =
          (∑ u ∈ Dhi, degIn M Y u * degIn M Z u) + (∑ u ∈ Dlo, degIn M Y u * degIn M Z u) :=
        (Finset.sum_filter_add_sum_filter_not D (fun u => 8 ≤ degIn M Y u) _).symm
      have hhi : ∑ u ∈ Dhi, degIn M Y u * degIn M Z u ≤ z := by
        have hDhi_le : Dhi.card ≤ y := by
          have hsub : Dhi ⊆ Finset.univ.filter (fun u : Fin N => 8 ≤ degIn M Y u) := by
            intro u hu
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2⟩
          exact le_trans (Finset.card_le_card hsub) (hP53 Y hyMax)
        calc
          ∑ u ∈ Dhi, degIn M Y u * degIn M Z u
            ≤ ∑ _u ∈ Dhi, (Δ0 * Δ0) := by
              refine Finset.sum_le_sum fun u _ => Nat.mul_le_mul
                (le_trans (degIn_mono M (Finset.subset_univ Y) u) (hdeg u))
                (le_trans (degIn_mono M (Finset.subset_univ Z) u) (hdeg u))
          _ = Dhi.card * (Δ0 * Δ0) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ y * (Δ0 * Δ0) := Nat.mul_le_mul_right _ hDhi_le
          _ = (Δ0 * Δ0) * y := mul_comm _ _
          _ ≤ Zmin_mult * y := Nat.mul_le_mul_right y hZmin1
          _ ≤ z := hZmin
      have hlo : ∑ u ∈ Dlo, degIn M Y u * degIn M Z u ≤ 7 * ∑ u ∈ D, degIn M Z u := by
        calc
          ∑ u ∈ Dlo, degIn M Y u * degIn M Z u
            ≤ ∑ u ∈ Dlo, 7 * degIn M Z u := by
              refine Finset.sum_le_sum fun u hu => ?_
              have hlt8 := (Finset.mem_filter.mp hu).2
              exact Nat.mul_le_mul_right _ (by omega)
          _ = 7 * ∑ u ∈ Dlo, degIn M Z u := (Finset.mul_sum _ _ _).symm
          _ ≤ 7 * ∑ u ∈ D, degIn M Z u :=
              Nat.mul_le_mul_left 7 (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
      have hbip_le : bipEdges M Y Z ≤ z + 7 * ∑ u ∈ D, degIn M Z u := by
        change bipEdges M Y Z ≤ ∑ u ∈ D, degIn M Y u * degIn M Z u at hbip_sum
        omega
      have hCasym_z : (1 + 14 * Kint) * z ≤ C_asym * z := Nat.mul_le_mul_right z hCasym
      have h14 : 14 * Kint * z < 7 * ∑ u ∈ D, degIn M Z u := by
        have : z + 14 * Kint * z = (1 + 14 * Kint) * z := by ring
        omega
      have h7 : 7 * (2 * Kint * z) = 14 * Kint * z := by ring
      omega
    refine ⟨y, Finset.mem_Icc.mpr ⟨hy1, hyMax⟩,
      z, Finset.mem_Icc.mpr ⟨hz1, hzMax⟩,
      d, Finset.mem_Icc.mpr ⟨hd1, hdN⟩,
      α, hα_mem, β, hβ_mem, ⟨hA_ge, hB_ge⟩, ?_⟩
    refine ⟨Y, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
      Z, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, hdisj,
      D, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, ?_⟩
    intro _ u hu
    simp [α, β, eD]
  -- Core per-profile analytic bound
  have hprof_bound : ∀ y ∈ Finset.Icc 1 Ymax, ∀ z ∈ Finset.Icc 1 Zmax, ∀ d ∈ Finset.Icc 1 N,
      ∀ α ∈ Prof d, ∀ β ∈ Prof d, GoodProf y z d α β →
      (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) *
        (y : ℝ) ^ (∑ k : Fin d, α k) * (z : ℝ) ^ (∑ k : Fin d, β k) *
        p ^ ((∑ k : Fin d, α k) + (∑ k : Fin d, β k)) ≤
      η ^ d * (η ^ Kint) ^ y * (η ^ Kint) ^ z := by
    intro y hy z hz d hd α hα β hβ hgood
    rw [Finset.mem_Icc] at hy hz hd
    simp only [Prof, Fintype.mem_piFinset, Finset.mem_Icc] at hα hβ
    set A := ∑ k : Fin d, α k
    set B := ∑ k : Fin d, β k
    have hdA : d ≤ A := by
      calc d = ∑ _k : Fin d, 1 := by simp
        _ ≤ ∑ k : Fin d, α k := Finset.sum_le_sum fun k _ => (hα k).1
    have hdB : d ≤ B := by
      calc d = ∑ _k : Fin d, 1 := by simp
        _ ≤ ∑ k : Fin d, β k := Finset.sum_le_sum fun k _ => (hβ k).1
    have hAB_ge : d + Kint * (y + z) ≤ A + B := by
      have h1 : 2 * Kint * y ≤ A := hgood.1
      have h2 : 2 * Kint * z ≤ B := hgood.2
      have h3 : 2 * (d + Kint * (y + z)) ≤ 2 * (A + B) := by
        calc
          2 * (d + Kint * (y + z)) = d + d + (2 * Kint * y + 2 * Kint * z) := by ring
          _ ≤ A + B + (A + B) := by omega
          _ = 2 * (A + B) := by ring
      omega
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h2K : 1 ≤ 2 * Kint := by omega
    have hcast2K : ((2 * Kint : ℕ) : ℝ) = (2 * Kint : ℝ) := by push_cast; rfl
    have hm_y : (m.choose y : ℝ) ≤ ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ A := by
      rw [← hcast2K]
      exact (choose_le_pow_real m y).trans (pow_le_rpow_inv_pow hm1 h2K hgood.1)
    have hm_z : (m.choose z : ℝ) ≤ ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ B := by
      rw [← hcast2K]
      exact (choose_le_pow_real m z).trans (pow_le_rpow_inv_pow hm1 h2K hgood.2)
    have hη_AB :
        (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) *
          (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B) ≤ η ^ (A + B) := by
      by_cases hcase : 2 * Kint * d ≤ B
      · -- Case 1: `2 * Kint * d ≤ B`
        have hN_d : (N.choose d : ℝ) ≤ ((N : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ B := by
          rw [← hcast2K]
          exact (choose_le_pow_real N d).trans (pow_le_rpow_inv_pow hN1 h2K hcase)
        have h1 : (m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * (y : ℝ) * p ≤ η := by
          have hyM : (y : ℝ) ≤ (Ymax : ℝ) := Nat.cast_le.mpr hy.2
          have h0 : 0 ≤ (m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) :=
            Real.rpow_nonneg (Nat.cast_nonneg m) _
          nlinarith [mul_le_mul_of_nonneg_left hyM h0]
        have h2 : ((m : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * (z : ℝ) * p ≤ η := by
          have hzM : (z : ℝ) ≤ (Zmax : ℝ) := Nat.cast_le.mpr hz.2
          have h0 : 0 ≤ ((m : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / (2 * Kint : ℝ)) :=
            Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg N)) _
          nlinarith [mul_le_mul_of_nonneg_left hzM h0]
        have hmN_rpow :
            (m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) =
            ((m : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / (2 * Kint : ℝ)) :=
          (Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg N)).symm
        have hprod1 : (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) ≤
            ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ A *
            (((m : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ B := by
          calc
            (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ)
              ≤ (((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ A *
                  ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ B) *
                  ((N : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ B :=
                mul_le_mul (mul_le_mul hm_y hm_z (Nat.cast_nonneg _) (by positivity)) hN_d
                  (Nat.cast_nonneg _) (by positivity)
            _ = ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ A *
                  ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) *
                    (N : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ B := by
                rw [mul_pow]; ring
            _ = ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ A *
                  (((m : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ B := by
                rw [hmN_rpow]
        have hyzp_nonneg : 0 ≤ (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B) := by positivity
        calc
          (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) *
              (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)
            = ((m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ)) *
                ((y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)) := by ring
          _ ≤ (((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ A *
                (((m : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ B) *
                ((y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)) :=
              mul_le_mul_of_nonneg_right hprod1 hyzp_nonneg
          _ = ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * (y : ℝ) * p) ^ A *
                (((m : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * (z : ℝ) * p) ^ B := by
              rw [pow_add, mul_pow, mul_pow, mul_pow, mul_pow]; ring
          _ ≤ η ^ A * η ^ B :=
              mul_le_mul
                (pow_le_pow_left₀ (by positivity) h1 A)
                (pow_le_pow_left₀ (by positivity) h2 B)
                (by positivity) (pow_nonneg hη0.le A)
          _ = η ^ (A + B) := (pow_add η A B).symm
      · -- Case 2: `B < 2 * Kint * d` ⇒ `z < d`
        set S := Real.sqrt (Real.exp 1 * (N : ℝ))
        have hSsq : S ^ 2 = Real.exp 1 * (N : ℝ) := Real.sq_sqrt (by positivity)
        have hz_lt_d : z < d := by
          have h1 : 2 * Kint * z < 2 * Kint * d := lt_of_le_of_lt hgood.2 (by omega)
          exact Nat.lt_of_mul_lt_mul_left h1
        have hzpos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr (by omega)
        have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
        have hzd : (z : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt hz_lt_d)
        have hS_ge_z : (z : ℝ) ≤ S := le_trans (Nat.cast_le.mpr hz.2) hbase_ge
        have hS_ge1 : (1 : ℝ) ≤ S := le_trans (by exact_mod_cast hz.1) hS_ge_z
        have hSz_ge1 : 1 ≤ S / (z : ℝ) := (one_le_div hzpos).mpr hS_ge_z
        have hexp_le : Real.exp 1 * (N : ℝ) / (d : ℝ) ≤ S * (S / (z : ℝ)) := by
          rw [← hSsq, mul_div_assoc', sq]
          exact div_le_div_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
            hzpos hzd
        have hN_d : (N.choose d : ℝ) ≤ S ^ A * (S / (z : ℝ)) ^ B := by
          calc
            (N.choose d : ℝ)
              ≤ (Real.exp 1 * (N : ℝ) / (d : ℝ)) ^ d := choose_le_exp_mul_div_pow N hd.1
            _ ≤ (S * (S / (z : ℝ))) ^ d := pow_le_pow_left₀ (by positivity) hexp_le d
            _ = S ^ d * (S / (z : ℝ)) ^ d := mul_pow _ _ d
            _ ≤ S ^ A * (S / (z : ℝ)) ^ B :=
                mul_le_mul (pow_le_pow_right₀ hS_ge1 hdA) (pow_le_pow_right₀ hSz_ge1 hdB)
                  (by positivity) (by positivity)
        have h1 : (m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * S * (y : ℝ) * p ≤ η := by
          have hyM : (y : ℝ) ≤ (Ymax : ℝ) := Nat.cast_le.mpr hy.2
          have h0 : 0 ≤ (m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * S :=
            mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _) (Real.sqrt_nonneg _)
          nlinarith [mul_le_mul_of_nonneg_left hyM h0, hcase2_a]
        have hprod2 : (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) ≤
            ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ A *
            ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ B *
            (S ^ A * (S / (z : ℝ)) ^ B) :=
          mul_le_mul (mul_le_mul hm_y hm_z (Nat.cast_nonneg _) (by positivity)) hN_d
            (Nat.cast_nonneg _) (by positivity)
        have hyzp_nonneg : 0 ≤ (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B) := by positivity
        have hcancel :
            (((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ A *
              ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ B *
              (S ^ A * (S / (z : ℝ)) ^ B)) *
              ((y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)) =
            ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * S * (y : ℝ) * p) ^ A *
              ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * S * p) ^ B := by
          rw [pow_add, div_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
          have hzB : (z : ℝ) ^ B ≠ 0 := pow_ne_zero B hzpos.ne'
          field_simp
        calc
          (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) *
              (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)
            = ((m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ)) *
                ((y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)) := by ring
          _ ≤ (((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ A *
                ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ B *
                (S ^ A * (S / (z : ℝ)) ^ B)) *
                ((y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)) :=
              mul_le_mul_of_nonneg_right hprod2 hyzp_nonneg
          _ = ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * S * (y : ℝ) * p) ^ A *
                ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * S * p) ^ B := hcancel
          _ ≤ η ^ A * η ^ B :=
              mul_le_mul
                (pow_le_pow_left₀ (by positivity) h1 A)
                (pow_le_pow_left₀ (by positivity) hcase2_b B)
                (by positivity) (pow_nonneg hη0.le A)
          _ = η ^ (A + B) := (pow_add η A B).symm
    calc
      (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) *
          (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)
        ≤ η ^ (A + B) := hη_AB
      _ ≤ η ^ (d + Kint * (y + z)) := pow_le_pow_of_le_one hη0.le hη1.le hAB_ge
      _ = η ^ d * (η ^ Kint) ^ y * (η ^ Kint) ^ z := by
          rw [pow_add, mul_add, pow_add, pow_mul, pow_mul, mul_assoc]
  -- Assemble union bound
  have hunion :
      ∑ M : Fin m → Fin N → Bool,
        (if (∀ u : Fin N, degIn M Finset.univ u ≤ Δ0) ∧
            (∀ Hset : Finset (Fin m), Hset.card ≤ Ymax →
              (Finset.univ.filter (fun u : Fin N => 8 ≤ degIn M Hset u)).card ≤ Hset.card) ∧
            ∃ Y Z : Finset (Fin m), Disjoint Y Z ∧ 1 ≤ Y.card ∧ Y.card ≤ Ymax ∧
              Zmin_mult * Y.card ≤ Z.card ∧ Z.card ≤ Zmax ∧
              C_asym * Z.card < bipEdges M Y Z
          then boolMatWeight p M else 0) ≤
      ∑ y ∈ Finset.Icc 1 Ymax, ∑ z ∈ Finset.Icc 1 Zmax, ∑ d ∈ Finset.Icc 1 N,
        ∑ α ∈ Prof d, ∑ β ∈ Prof d,
          ∑ M : Fin m → Fin N → Bool,
            (if GoodProf y z d α β ∧ HasWit y z d α β M then boolMatWeight p M else 0) := by
    refine (sum_boolMatWeight_union hp0 hp1 (Finset.Icc 1 Ymax) _ _ hcov_y).trans ?_
    refine Finset.sum_le_sum fun y _ => ?_
    refine (sum_boolMatWeight_union hp0 hp1 (Finset.Icc 1 Zmax) _ _ (fun _ h => h)).trans ?_
    refine Finset.sum_le_sum fun z _ => ?_
    refine (sum_boolMatWeight_union hp0 hp1 (Finset.Icc 1 N) _ _ (fun _ h => h)).trans ?_
    refine Finset.sum_le_sum fun d _ => ?_
    refine (sum_boolMatWeight_union hp0 hp1 (Prof d) _ _ (fun _ h => h)).trans ?_
    refine Finset.sum_le_sum fun α _ => ?_
    exact sum_boolMatWeight_union hp0 hp1 (Prof d) _ _ (fun _ h => h)
  have hcardProf : ∀ d : ℕ, ((Prof d).card : ℝ) = (Δ0 : ℝ) ^ d := by
    intro d
    have hnat : (Prof d).card = Δ0 ^ d := by
      simp [Prof, Fintype.card_piFinset, Nat.card_Icc]
    exact_mod_cast hnat
  calc
    ∑ M : Fin m → Fin N → Bool,
        (if (∀ u : Fin N, degIn M Finset.univ u ≤ Δ0) ∧
            (∀ Hset : Finset (Fin m), Hset.card ≤ Ymax →
              (Finset.univ.filter (fun u : Fin N => 8 ≤ degIn M Hset u)).card ≤ Hset.card) ∧
            ∃ Y Z : Finset (Fin m), Disjoint Y Z ∧ 1 ≤ Y.card ∧ Y.card ≤ Ymax ∧
              Zmin_mult * Y.card ≤ Z.card ∧ Z.card ≤ Zmax ∧
              C_asym * Z.card < bipEdges M Y Z
          then boolMatWeight p M else 0)
      ≤ ∑ y ∈ Finset.Icc 1 Ymax, ∑ z ∈ Finset.Icc 1 Zmax, ∑ d ∈ Finset.Icc 1 N,
          ∑ _α ∈ Prof d, ∑ _β ∈ Prof d, (η ^ d * (η ^ Kint) ^ y * (η ^ Kint) ^ z) := by
        refine hunion.trans (Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun z hz =>
          Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun α hα => Finset.sum_le_sum fun β hβ => ?_)
        by_cases hgood : GoodProf y z d α β
        · have hle_wit :
              ∑ M : Fin m → Fin N → Bool,
                (if GoodProf y z d α β ∧ HasWit y z d α β M then boolMatWeight p M else 0) =
              ∑ M : Fin m → Fin N → Bool,
                (if HasWit y z d α β M then boolMatWeight p M else 0) := by
            refine Finset.sum_congr rfl fun M _ => by simp [hgood]
          rw [hle_wit]
          exact (sum_boolMatWeight_fixed_profile_le hp0 hp1 y z d α β).trans
            (hprof_bound y hy z hz d hd α hα β hβ hgood)
        · have hzero :
              ∑ M : Fin m → Fin N → Bool,
                (if GoodProf y z d α β ∧ HasWit y z d α β M then boolMatWeight p M else 0) = 0 := by
            refine Finset.sum_eq_zero fun M _ => by simp [hgood]
          rw [hzero]
          positivity
    _ = (∑ d ∈ Finset.Icc 1 N, ((Δ0 : ℝ) ^ 2 * η) ^ d) *
        (∑ y ∈ Finset.Icc 1 Ymax, (η ^ Kint) ^ y) *
        (∑ z ∈ Finset.Icc 1 Zmax, (η ^ Kint) ^ z) := by
        have hinner : ∀ y z d : ℕ,
            ∑ _α ∈ Prof d, ∑ _β ∈ Prof d, (η ^ d * (η ^ Kint) ^ y * (η ^ Kint) ^ z) =
              ((Δ0 : ℝ) ^ 2 * η) ^ d * (η ^ Kint) ^ y * (η ^ Kint) ^ z := by
          intro y z d
          simp only [Finset.sum_const, nsmul_eq_mul, hcardProf]
          rw [mul_pow, ← pow_mul]
          ring
        simp_rw [hinner]
        have hsum1 : ∀ y z : ℕ,
            ∑ d ∈ Finset.Icc 1 N, ((Δ0 : ℝ) ^ 2 * η) ^ d * (η ^ Kint) ^ y * (η ^ Kint) ^ z =
              (∑ d ∈ Finset.Icc 1 N, ((Δ0 : ℝ) ^ 2 * η) ^ d) * (η ^ Kint) ^ y * (η ^ Kint) ^ z := by
          intro y z
          rw [Finset.sum_mul, Finset.sum_mul]
        have hsum2 : ∀ y : ℕ,
            ∑ z ∈ Finset.Icc 1 Zmax,
              (∑ d ∈ Finset.Icc 1 N, ((Δ0 : ℝ) ^ 2 * η) ^ d) * (η ^ Kint) ^ y * (η ^ Kint) ^ z =
              (∑ d ∈ Finset.Icc 1 N, ((Δ0 : ℝ) ^ 2 * η) ^ d) * (η ^ Kint) ^ y *
                (∑ z ∈ Finset.Icc 1 Zmax, (η ^ Kint) ^ z) := by
          intro y
          rw [← Finset.mul_sum]
        simp_rw [hsum1, hsum2, ← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ (2 * ((Δ0 : ℝ) ^ 2 * η)) * (2 * η ^ Kint) * (2 * η ^ Kint) := by
        have hs1 := sum_Icc_pow_le_two_mul (by positivity : 0 ≤ (Δ0 : ℝ) ^ 2 * η) hgeom N
        have hs2 := sum_Icc_pow_le_two_mul (pow_nonneg hη0.le Kint) hgeom2 Ymax
        have hs3 := sum_Icc_pow_le_two_mul (pow_nonneg hη0.le Kint) hgeom2 Zmax
        have hpos1 : 0 ≤ ∑ d ∈ Finset.Icc 1 N, ((Δ0 : ℝ) ^ 2 * η) ^ d :=
          Finset.sum_nonneg fun _ _ => by positivity
        have hpos2 : 0 ≤ ∑ y ∈ Finset.Icc 1 Ymax, (η ^ Kint) ^ y :=
          Finset.sum_nonneg fun _ _ => by positivity
        have hpos3 : 0 ≤ ∑ z ∈ Finset.Icc 1 Zmax, (η ^ Kint) ^ z :=
          Finset.sum_nonneg fun _ _ => by positivity
        refine mul_le_mul (mul_le_mul hs1 hs2 hpos2 (by positivity)) hs3 hpos3 (by positivity)
    _ = 8 * (Δ0 : ℝ) ^ 2 * η * (η ^ Kint) ^ 2 := by ring

/-! ### 7. Lemma 5.1: Deterministic Deduction of the `closedOffDiag` Upper Bound -/

private lemma closedOffDiag_partC_le
    {m N Mmax Δ0 C_big Ymax Zmin_mult C_asym Msum t L : ℕ}
    (hYmax : 1 ≤ Ymax) {δ K1 : ℝ} (hδ : 0 ≤ δ) (hK1 : 0 ≤ K1)
    (M : Fin m → Fin N → Bool) (a : Fin m → ℕ)
    (D0 Dbig : Finset (Fin m)) (Dx : ℕ → Finset (Fin m))
    (hD0_def : ∀ i ∈ D0, a i < C_big)
    (hDx_sub : ∀ x, ∀ i ∈ Dx x, i ∈ Dbig ∧ 2 ^ (x - 1) ≤ a i ∧ a i < 2 ^ x)
    (hDbig_eq : Dbig = (Finset.Icc 1 L).biUnion Dx)
    (hdisj_D0_Dx : ∀ x, Disjoint D0 (Dx x))
    (hD0_card : D0.card ≤ Δ0 * t) (hDx_card : ∀ x, (Dx x).card ≤ Δ0 * t)
    (hMsum : Δ0 * t + Δ0 * t ≤ Msum)
    (hP2 : ∑ i ∈ Dbig, a i ≤ C_big * t)
    (hsum_dyadic : ∑ x ∈ Finset.Icc 1 L, (2 : ℝ) ^ x * ((Dx x).card : ℝ) ≤
      2 * (C_big : ℝ) * (t : ℝ))
    (hsum_pow2 : ∑ y ∈ Finset.Icc 1 L, (2 : ℝ) ^ y ≤ 4 * (Mmax : ℝ))
    (hP3 : ∀ Y Z : Finset (Fin m), Disjoint Y Z → Y.card + Z.card ≤ Msum →
      (bipEdges M Y Z : ℝ) ≤ δ * (Y.card : ℝ) * (Z.card : ℝ) + K1 * ((Y.card : ℝ) + (Z.card : ℝ)))
    (hP4 : ∀ Y Z : Finset (Fin m), Disjoint Y Z → 1 ≤ Y.card → Y.card ≤ Ymax →
      Zmin_mult * Y.card ≤ Z.card → Z.card ≤ Msum →
      (bipEdges M Y Z : ℝ) ≤ (C_asym : ℝ) * (Z.card : ℝ)) :
    2 * ((∑ p ∈ (D0 ×ˢ Dbig).filter (fun p => (interGraph (boolSets M)).Adj p.1 p.2),
            a p.1 * a p.2 : ℕ) : ℝ) ≤
      2 * (C_big : ℝ) * (4 * (Mmax : ℝ) * ((C_asym : ℝ) * (Δ0 : ℝ) * (t : ℝ) + (Zmin_mult : ℝ) * (Ymax : ℝ) ^ 2) +
        δ * ((Δ0 : ℝ) * (t : ℝ)) * (2 * (C_big : ℝ) * (t : ℝ)) +
        K1 * (4 * (C_big : ℝ) * (Δ0 : ℝ) * (t : ℝ) ^ 2 / (Ymax : ℝ) + 2 * (C_big : ℝ) * (t : ℝ))) := by
  classical
  set H := interGraph (boolSets M)
  set E0B := (D0 ×ˢ Dbig).filter (fun p => H.Adj p.1 p.2)
  have hdecomp : ∑ p ∈ E0B, a p.1 * a p.2 ≤
      C_big * ∑ y ∈ Finset.Icc 1 L, 2 ^ y * bipEdges M D0 (Dx y) := by
    have hsub : E0B ⊆ (Finset.Icc 1 L).biUnion fun y =>
        (D0.product (Dx y)).filter (fun p => H.Adj p.1 p.2) := by
      intro p hp
      simp only [E0B, Finset.mem_filter, Finset.mem_product] at hp
      rw [hDbig_eq, Finset.mem_biUnion] at hp
      rcases hp.1.2 with ⟨y, hy, hp2⟩
      exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hp.1.1, hp2⟩, hp.2⟩⟩
    calc
      ∑ p ∈ E0B, a p.1 * a p.2
        ≤ ∑ p ∈ (Finset.Icc 1 L).biUnion (fun y =>
            (D0.product (Dx y)).filter (fun p => H.Adj p.1 p.2)), a p.1 * a p.2 :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ ∑ y ∈ Finset.Icc 1 L,
            ∑ p ∈ (D0.product (Dx y)).filter (fun p => H.Adj p.1 p.2), a p.1 * a p.2 :=
          sum_biUnion_le_nat _ _ _
      _ ≤ ∑ y ∈ Finset.Icc 1 L,
            ∑ _p ∈ (D0.product (Dx y)).filter (fun p => H.Adj p.1 p.2), (C_big * 2 ^ y) := by
          refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun p hp => ?_
          simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hp
          exact Nat.mul_le_mul (Nat.le_of_lt (hD0_def p.1 hp.1.1))
            (Nat.le_of_lt (hDx_sub y p.2 hp.1.2).2.2)
      _ = ∑ y ∈ Finset.Icc 1 L, (C_big * 2 ^ y) * bipEdges M D0 (Dx y) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_const, smul_eq_mul, mul_comm, bipEdges]
      _ = C_big * ∑ y ∈ Finset.Icc 1 L, 2 ^ y * bipEdges M D0 (Dx y) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
  set Ssmall := (Finset.Icc 1 L).filter (fun y => (Dx y).card ≤ Ymax)
  set Slarge := (Finset.Icc 1 L).filter (fun y => ¬ (Dx y).card ≤ Ymax)
  have hsplit_S :
      ∑ y ∈ Finset.Icc 1 L, (2 : ℝ) ^ y * (bipEdges M D0 (Dx y) : ℝ) =
      (∑ y ∈ Ssmall, (2 : ℝ) ^ y * (bipEdges M D0 (Dx y) : ℝ)) +
      (∑ y ∈ Slarge, (2 : ℝ) ^ y * (bipEdges M D0 (Dx y) : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hsmall :
      ∑ y ∈ Ssmall, (2 : ℝ) ^ y * (bipEdges M D0 (Dx y) : ℝ) ≤
      4 * (Mmax : ℝ) * ((C_asym : ℝ) * (Δ0 : ℝ) * (t : ℝ) + (Zmin_mult : ℝ) * (Ymax : ℝ) ^ 2) := by
    have hterm : ∀ y ∈ Ssmall,
        (bipEdges M D0 (Dx y) : ℝ) ≤
          (C_asym : ℝ) * (Δ0 : ℝ) * (t : ℝ) + (Zmin_mult : ℝ) * (Ymax : ℝ) ^ 2 := by
      intro y hy
      have hyLe : (Dx y).card ≤ Ymax := (Finset.mem_filter.mp hy).2
      by_cases h0 : (Dx y).card = 0
      · have hEmpty : Dx y = ∅ := Finset.card_eq_zero.mp h0
        have hbip0 : bipEdges M D0 (Dx y) = 0 := by
          rw [hEmpty]
          have hle := bipEdges_le_card_mul M D0 ∅
          simp at hle
          exact hle
        rw [hbip0, Nat.cast_zero]
        positivity
      · by_cases hZ : Zmin_mult * (Dx y).card ≤ D0.card
        · rw [bipEdges_comm]
          have h1 := hP4 (Dx y) D0 (hdisj_D0_Dx y).symm (by omega) hyLe hZ (by omega)
          have hD0r : (D0.card : ℝ) ≤ (Δ0 : ℝ) * (t : ℝ) := by exact_mod_cast hD0_card
          have h2 : (C_asym : ℝ) * (D0.card : ℝ) ≤ (C_asym : ℝ) * (Δ0 : ℝ) * (t : ℝ) := by
            have : (0 : ℝ) ≤ (C_asym : ℝ) := Nat.cast_nonneg _
            nlinarith
          have h3 : 0 ≤ (Zmin_mult : ℝ) * (Ymax : ℝ) ^ 2 := by positivity
          linarith
        · have hnat : bipEdges M D0 (Dx y) ≤ Zmin_mult * Ymax ^ 2 := by
            calc
              bipEdges M D0 (Dx y) ≤ D0.card * (Dx y).card := bipEdges_le_card_mul M D0 (Dx y)
              _ ≤ (Zmin_mult * (Dx y).card) * (Dx y).card := Nat.mul_le_mul_right _ (by omega)
              _ ≤ (Zmin_mult * Ymax) * Ymax :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ hyLe) hyLe
              _ = Zmin_mult * Ymax ^ 2 := by ring
          have hr : (bipEdges M D0 (Dx y) : ℝ) ≤ (Zmin_mult : ℝ) * (Ymax : ℝ) ^ 2 := by
            exact_mod_cast hnat
          have h3 : 0 ≤ (C_asym : ℝ) * (Δ0 : ℝ) * (t : ℝ) := by positivity
          linarith
    calc
      ∑ y ∈ Ssmall, (2 : ℝ) ^ y * (bipEdges M D0 (Dx y) : ℝ)
        ≤ ∑ y ∈ Ssmall, (2 : ℝ) ^ y *
            ((C_asym : ℝ) * (Δ0 : ℝ) * (t : ℝ) + (Zmin_mult : ℝ) * (Ymax : ℝ) ^ 2) :=
          Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hterm y hy) (by positivity)
      _ = (∑ y ∈ Ssmall, (2 : ℝ) ^ y) *
            ((C_asym : ℝ) * (Δ0 : ℝ) * (t : ℝ) + (Zmin_mult : ℝ) * (Ymax : ℝ) ^ 2) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ y ∈ Finset.Icc 1 L, (2 : ℝ) ^ y) *
            ((C_asym : ℝ) * (Δ0 : ℝ) * (t : ℝ) + (Zmin_mult : ℝ) * (Ymax : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
            (by positivity)
      _ ≤ 4 * (Mmax : ℝ) *
            ((C_asym : ℝ) * (Δ0 : ℝ) * (t : ℝ) + (Zmin_mult : ℝ) * (Ymax : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hsum_pow2 (by positivity)
  have hlarge :
      ∑ y ∈ Slarge, (2 : ℝ) ^ y * (bipEdges M D0 (Dx y) : ℝ) ≤
      δ * ((Δ0 : ℝ) * (t : ℝ)) * (2 * (C_big : ℝ) * (t : ℝ)) +
      K1 * (4 * (C_big : ℝ) * (Δ0 : ℝ) * (t : ℝ) ^ 2 / (Ymax : ℝ) + 2 * (C_big : ℝ) * (t : ℝ)) := by
    have hYpos : (0 : ℝ) < (Ymax : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2y_le : ∀ y ∈ Slarge, (2 : ℝ) ^ y ≤ 2 * (C_big : ℝ) * (t : ℝ) / (Ymax : ℝ) := by
      intro y hy
      have hyIcc := (Finset.mem_filter.mp hy).1
      have hyGt := (Finset.mem_filter.mp hy).2
      rw [Finset.mem_Icc] at hyIcc
      have hnat : 2 ^ y * Ymax ≤ 2 * (C_big * t) := by
        have hpow : 2 ^ y = 2 * 2 ^ (y - 1) := by
          have hy' : y = (y - 1) + 1 := by omega
          conv_lhs => rw [hy', pow_succ']
        calc
          2 ^ y * Ymax = 2 * (2 ^ (y - 1) * Ymax) := by rw [hpow]; ring
          _ ≤ 2 * (2 ^ (y - 1) * (Dx y).card) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (by omega))
          _ = 2 * ∑ _i ∈ Dx y, 2 ^ (y - 1) := by rw [Finset.sum_const, smul_eq_mul]; ring
          _ ≤ 2 * ∑ i ∈ Dx y, a i :=
            Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun i hi => (hDx_sub y i hi).2.1)
          _ ≤ 2 * ∑ i ∈ Dbig, a i :=
            Nat.mul_le_mul_left 2 (Finset.sum_le_sum_of_subset fun i hi => (hDx_sub y i hi).1)
          _ ≤ 2 * (C_big * t) := Nat.mul_le_mul_left 2 hP2
      rw [le_div_iff₀ hYpos]
      have hr : ((2 ^ y * Ymax : ℕ) : ℝ) ≤ ((2 * (C_big * t) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      push_cast at hr
      linarith
    have hB0 : 0 ≤ 2 * (C_big : ℝ) * (t : ℝ) / (Ymax : ℝ) :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        hYpos.le
    have hsum_Slarge : ∑ y ∈ Slarge, (2 : ℝ) ^ y ≤ 4 * (C_big : ℝ) * (t : ℝ) / (Ymax : ℝ) :=
      (sum_pow_two_le_two_mul_of_le Slarge hB0 h2y_le).trans_eq (by ring)
    have hdyad_Slarge :
        ∑ y ∈ Slarge, (2 : ℝ) ^ y * ((Dx y).card : ℝ) ≤ 2 * (C_big : ℝ) * (t : ℝ) :=
      le_trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _))
        hsum_dyadic
    have hD0r : (D0.card : ℝ) ≤ (Δ0 : ℝ) * (t : ℝ) := by exact_mod_cast hD0_card
    calc
      ∑ y ∈ Slarge, (2 : ℝ) ^ y * (bipEdges M D0 (Dx y) : ℝ)
        ≤ ∑ y ∈ Slarge, (2 : ℝ) ^ y *
            (δ * (D0.card : ℝ) * ((Dx y).card : ℝ) + K1 * ((D0.card : ℝ) + ((Dx y).card : ℝ))) := by
          refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num) _)
          exact hP3 D0 (Dx y) (hdisj_D0_Dx y) (by have := hDx_card y; omega)
      _ = δ * (D0.card : ℝ) * (∑ y ∈ Slarge, (2 : ℝ) ^ y * ((Dx y).card : ℝ)) +
          K1 * ((D0.card : ℝ) * (∑ y ∈ Slarge, (2 : ℝ) ^ y) +
            (∑ y ∈ Slarge, (2 : ℝ) ^ y * ((Dx y).card : ℝ))) := by
          have h1 : ∀ y : ℕ,
              (2 : ℝ) ^ y * (δ * (D0.card : ℝ) * ((Dx y).card : ℝ) +
                K1 * ((D0.card : ℝ) + ((Dx y).card : ℝ))) =
              (δ * (D0.card : ℝ)) * ((2 : ℝ) ^ y * ((Dx y).card : ℝ)) +
              (K1 * (D0.card : ℝ)) * (2 : ℝ) ^ y +
              K1 * ((2 : ℝ) ^ y * ((Dx y).card : ℝ)) := fun y => by ring
          simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
      _ ≤ δ * ((Δ0 : ℝ) * (t : ℝ)) * (2 * (C_big : ℝ) * (t : ℝ)) +
          K1 * (((Δ0 : ℝ) * (t : ℝ)) * (4 * (C_big : ℝ) * (t : ℝ) / (Ymax : ℝ)) +
            2 * (C_big : ℝ) * (t : ℝ)) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul (mul_le_mul_of_nonneg_left hD0r hδ) hdyad_Slarge
              (Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _))
              (mul_nonneg hδ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
          · refine mul_le_mul_of_nonneg_left (add_le_add ?_ hdyad_Slarge) hK1
            exact mul_le_mul hD0r hsum_Slarge
              (Finset.sum_nonneg fun _ _ => pow_nonneg (by norm_num) _)
              (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      _ = δ * ((Δ0 : ℝ) * (t : ℝ)) * (2 * (C_big : ℝ) * (t : ℝ)) +
          K1 * (4 * (C_big : ℝ) * (Δ0 : ℝ) * (t : ℝ) ^ 2 / (Ymax : ℝ) +
            2 * (C_big : ℝ) * (t : ℝ)) := by ring
  have hdecomp_r : ((∑ p ∈ E0B, a p.1 * a p.2 : ℕ) : ℝ) ≤
      (C_big : ℝ) * ∑ y ∈ Finset.Icc 1 L, (2 : ℝ) ^ y * (bipEdges M D0 (Dx y) : ℝ) := by
    calc
      ((∑ p ∈ E0B, a p.1 * a p.2 : ℕ) : ℝ)
        ≤ ((C_big * ∑ y ∈ Finset.Icc 1 L, 2 ^ y * bipEdges M D0 (Dx y) : ℕ) : ℝ) :=
          Nat.cast_le.mpr hdecomp
      _ = (C_big : ℝ) * ∑ y ∈ Finset.Icc 1 L, (2 : ℝ) ^ y * (bipEdges M D0 (Dx y) : ℝ) := by
          push_cast; rfl
  have hcomb : ∑ y ∈ Finset.Icc 1 L, (2 : ℝ) ^ y * (bipEdges M D0 (Dx y) : ℝ) ≤
      4 * (Mmax : ℝ) * ((C_asym : ℝ) * (Δ0 : ℝ) * (t : ℝ) + (Zmin_mult : ℝ) * (Ymax : ℝ) ^ 2) +
      δ * ((Δ0 : ℝ) * (t : ℝ)) * (2 * (C_big : ℝ) * (t : ℝ)) +
      K1 * (4 * (C_big : ℝ) * (Δ0 : ℝ) * (t : ℝ) ^ 2 / (Ymax : ℝ) + 2 * (C_big : ℝ) * (t : ℝ)) := by
    rw [hsplit_S]
    linarith
  have hC0 : (0 : ℝ) ≤ (C_big : ℝ) := Nat.cast_nonneg _
  nlinarith

private lemma closedOffDiag_partD_le
    {m N Mmax Δ0 C_big Msum t L : ℕ}
    {δ K1 : ℝ} (hδ : 0 ≤ δ) (hK1 : 0 ≤ K1)
    (M : Fin m → Fin N → Bool) (a : Fin m → ℕ)
    (Dbig : Finset (Fin m)) (Dx : ℕ → Finset (Fin m))
    (hDx_lt : ∀ x, ∀ i ∈ Dx x, a i < 2 ^ x)
    (hDbig_eq : Dbig = (Finset.Icc 1 L).biUnion Dx)
    (hdisj_Dx : Pairwise (fun x y => Disjoint (Dx x) (Dx y)))
    (hDx_card : ∀ x, (Dx x).card ≤ Δ0 * t)
    (hMsum : Δ0 * t + Δ0 * t ≤ Msum)
    (hsum_dyadic : ∑ x ∈ Finset.Icc 1 L, (2 : ℝ) ^ x * ((Dx x).card : ℝ) ≤
      2 * (C_big : ℝ) * (t : ℝ))
    (hsum_pow2 : ∑ y ∈ Finset.Icc 1 L, (2 : ℝ) ^ y ≤ 4 * (Mmax : ℝ))
    (hP3 : ∀ Y Z : Finset (Fin m), Disjoint Y Z → Y.card + Z.card ≤ Msum →
      (bipEdges M Y Z : ℝ) ≤ δ * (Y.card : ℝ) * (Z.card : ℝ) + K1 * ((Y.card : ℝ) + (Z.card : ℝ))) :
    ((∑ p ∈ Dbig.offDiag.filter (fun p => (interGraph (boolSets M)).Adj p.1 p.2),
        a p.1 * a p.2 : ℕ) : ℝ) ≤
      16 * δ * (C_big : ℝ) ^ 2 * (t : ℝ) ^ 2 +
      64 * K1 * (C_big : ℝ) * (Mmax : ℝ) * (t : ℝ) := by
  classical
  set H := interGraph (boolSets M)
  set EBB := Dbig.offDiag.filter (fun p => H.Adj p.1 p.2)
  let Exy : ℕ × ℕ → Finset (Fin m × Fin m) := fun xy =>
    if xy.1 = xy.2 then (Dx xy.1).offDiag.filter (fun p => H.Adj p.1 p.2)
    else ((Dx xy.1).product (Dx xy.2)).filter (fun p => H.Adj p.1 p.2)
  have hsub : EBB ⊆ ((Finset.Icc 1 L) ×ˢ (Finset.Icc 1 L)).biUnion Exy := by
    intro p hp
    simp only [EBB, Finset.mem_filter, Finset.mem_offDiag] at hp
    rcases hp with ⟨⟨hp1, hp2, hne⟩, hadj⟩
    rw [hDbig_eq, Finset.mem_biUnion] at hp1 hp2
    rcases hp1 with ⟨x, hx, hpx⟩
    rcases hp2 with ⟨y, hy, hpy⟩
    refine Finset.mem_biUnion.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, ?_⟩
    simp only [Exy]
    by_cases hxy : x = y
    · subst hxy
      rw [ite_eq_left rfl]
      exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hpx, hpy, hne⟩, hadj⟩
    · rw [ite_eq_right hxy]
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpx, hpy⟩, hadj⟩
  have hEBB_nat : ∑ p ∈ EBB, a p.1 * a p.2 ≤
      ∑ xy ∈ (Finset.Icc 1 L) ×ˢ (Finset.Icc 1 L), 2 ^ xy.1 * 2 ^ xy.2 * (Exy xy).card := by
    calc
      ∑ p ∈ EBB, a p.1 * a p.2
        ≤ ∑ p ∈ ((Finset.Icc 1 L) ×ˢ (Finset.Icc 1 L)).biUnion Exy, a p.1 * a p.2 :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ ∑ xy ∈ (Finset.Icc 1 L) ×ˢ (Finset.Icc 1 L), ∑ p ∈ Exy xy, a p.1 * a p.2 :=
          sum_biUnion_le_nat _ _ _
      _ ≤ ∑ xy ∈ (Finset.Icc 1 L) ×ˢ (Finset.Icc 1 L),
            ∑ _p ∈ Exy xy, (2 ^ xy.1 * 2 ^ xy.2) := by
          refine Finset.sum_le_sum fun xy _ => Finset.sum_le_sum fun p hp => ?_
          simp only [Exy] at hp
          split_ifs at hp with hxy
          · have hmem := Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1
            rw [← hxy]
            exact Nat.mul_le_mul (Nat.le_of_lt (hDx_lt xy.1 p.1 hmem.1))
              (Nat.le_of_lt (hDx_lt xy.1 p.2 hmem.2.1))
          · have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
            exact Nat.mul_le_mul (Nat.le_of_lt (hDx_lt xy.1 p.1 hmem.1))
              (Nat.le_of_lt (hDx_lt xy.2 p.2 hmem.2))
      _ = ∑ xy ∈ (Finset.Icc 1 L) ×ˢ (Finset.Icc 1 L), 2 ^ xy.1 * 2 ^ xy.2 * (Exy xy).card := by
          refine Finset.sum_congr rfl fun xy _ => by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hExy_bound : ∀ x ∈ Finset.Icc 1 L, ∀ y ∈ Finset.Icc 1 L,
      ((Exy (x, y)).card : ℝ) ≤
        4 * (δ * ((Dx x).card : ℝ) * ((Dx y).card : ℝ) +
          K1 * (((Dx x).card : ℝ) + ((Dx y).card : ℝ))) := by
    intro x _ y _
    simp only [Exy]
    by_cases hxy : x = y
    · subst hxy
      rw [ite_eq_left rfl]
      rcases exists_bipartition_edges_ge H (Dx x) with ⟨Y1, Y2, hdisj12, hunion12, hcut⟩
      have hYsum : Y1.card + Y2.card = (Dx x).card := by
        rw [← Finset.card_union_of_disjoint hdisj12, hunion12]
      have hP3_12 := hP3 Y1 Y2 hdisj12 (by have := hDx_card x; omega)
      have hcut_r : (((Dx x).offDiag.filter (fun p => H.Adj p.1 p.2)).card : ℝ) ≤
          4 * (bipEdges M Y1 Y2 : ℝ) := by
        change _ ≤ 4 * (((Y1.product Y2).filter (fun e => H.Adj e.1 e.2)).card : ℝ)
        exact_mod_cast hcut
      have hY1 : (Y1.card : ℝ) ≤ ((Dx x).card : ℝ) := by exact_mod_cast (by omega : Y1.card ≤ (Dx x).card)
      have hY2 : (Y2.card : ℝ) ≤ ((Dx x).card : ℝ) := by exact_mod_cast (by omega : Y2.card ≤ (Dx x).card)
      have hmul : (Y1.card : ℝ) * (Y2.card : ℝ) ≤ ((Dx x).card : ℝ) * ((Dx x).card : ℝ) :=
        mul_le_mul hY1 hY2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      nlinarith
    · rw [ite_eq_right hxy]
      have h1 := hP3 (Dx x) (Dx y) (hdisj_Dx hxy)
        (by have := hDx_card x; have := hDx_card y; omega)
      have h0 : 0 ≤ δ * ((Dx x).card : ℝ) * ((Dx y).card : ℝ) +
          K1 * (((Dx x).card : ℝ) + ((Dx y).card : ℝ)) := by positivity
      change (bipEdges M (Dx x) (Dx y) : ℝ) ≤ _
      linarith
  have hEBB_r : ((∑ p ∈ EBB, a p.1 * a p.2 : ℕ) : ℝ) ≤
      ∑ x ∈ Finset.Icc 1 L, ∑ y ∈ Finset.Icc 1 L,
        (2 : ℝ) ^ x * (2 : ℝ) ^ y * ((Exy (x, y)).card : ℝ) := by
    calc
      ((∑ p ∈ EBB, a p.1 * a p.2 : ℕ) : ℝ)
        ≤ ((∑ xy ∈ (Finset.Icc 1 L) ×ˢ (Finset.Icc 1 L), 2 ^ xy.1 * 2 ^ xy.2 * (Exy xy).card : ℕ) : ℝ) :=
          Nat.cast_le.mpr hEBB_nat
      _ = ((∑ x ∈ Finset.Icc 1 L, ∑ y ∈ Finset.Icc 1 L,
            2 ^ x * 2 ^ y * (Exy (x, y)).card : ℕ) : ℝ) := by
          rw [Finset.sum_product]
      _ = ∑ x ∈ Finset.Icc 1 L, ∑ y ∈ Finset.Icc 1 L,
            (2 : ℝ) ^ x * (2 : ℝ) ^ y * ((Exy (x, y)).card : ℝ) := by
          push_cast; rfl
  calc
    ((∑ p ∈ EBB, a p.1 * a p.2 : ℕ) : ℝ)
      ≤ ∑ x ∈ Finset.Icc 1 L, ∑ y ∈ Finset.Icc 1 L,
          (2 : ℝ) ^ x * (2 : ℝ) ^ y *
            (4 * (δ * ((Dx x).card : ℝ) * ((Dx y).card : ℝ) +
              K1 * (((Dx x).card : ℝ) + ((Dx y).card : ℝ)))) :=
        hEBB_r.trans (Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
          mul_le_mul_of_nonneg_left (hExy_bound x hx y hy)
            (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _)))
    _ = 4 * δ * (∑ x ∈ Finset.Icc 1 L, (2 : ℝ) ^ x * ((Dx x).card : ℝ)) *
          (∑ y ∈ Finset.Icc 1 L, (2 : ℝ) ^ y * ((Dx y).card : ℝ)) +
        8 * K1 * (∑ x ∈ Finset.Icc 1 L, (2 : ℝ) ^ x * ((Dx x).card : ℝ)) *
          (∑ y ∈ Finset.Icc 1 L, (2 : ℝ) ^ y) := by
        set U := ∑ x ∈ Finset.Icc 1 L, (2 : ℝ) ^ x * ((Dx x).card : ℝ)
        set V := ∑ y ∈ Finset.Icc 1 L, (2 : ℝ) ^ y
        have hinner : ∀ x ∈ Finset.Icc 1 L,
            ∑ y ∈ Finset.Icc 1 L, (2 : ℝ) ^ x * (2 : ℝ) ^ y *
              (4 * (δ * ((Dx x).card : ℝ) * ((Dx y).card : ℝ) +
                K1 * (((Dx x).card : ℝ) + ((Dx y).card : ℝ)))) =
            4 * δ * ((2 : ℝ) ^ x * ((Dx x).card : ℝ)) * U +
            4 * K1 * ((2 : ℝ) ^ x * ((Dx x).card : ℝ)) * V +
            4 * K1 * (2 : ℝ) ^ x * U := by
          intro x _
          have hrewrite : ∀ y : ℕ,
              (2 : ℝ) ^ x * (2 : ℝ) ^ y *
                (4 * (δ * ((Dx x).card : ℝ) * ((Dx y).card : ℝ) +
                  K1 * (((Dx x).card : ℝ) + ((Dx y).card : ℝ)))) =
              (4 * δ * ((2 : ℝ) ^ x * ((Dx x).card : ℝ))) * ((2 : ℝ) ^ y * ((Dx y).card : ℝ)) +
              (4 * K1 * ((2 : ℝ) ^ x * ((Dx x).card : ℝ))) * (2 : ℝ) ^ y +
              (4 * K1 * (2 : ℝ) ^ x) * ((2 : ℝ) ^ y * ((Dx y).card : ℝ)) := fun y => by ring
          simp_rw [hrewrite, Finset.sum_add_distrib, ← Finset.mul_sum]
          rfl
        rw [Finset.sum_congr rfl hinner]
        simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        ring
    _ ≤ 4 * δ * (2 * (C_big : ℝ) * (t : ℝ)) * (2 * (C_big : ℝ) * (t : ℝ)) +
        8 * K1 * (2 * (C_big : ℝ) * (t : ℝ)) * (4 * (Mmax : ℝ)) := by
        have hU0 : 0 ≤ ∑ x ∈ Finset.Icc 1 L, (2 : ℝ) ^ x * ((Dx x).card : ℝ) :=
          Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _)
        have hV0 : 0 ≤ ∑ y ∈ Finset.Icc 1 L, (2 : ℝ) ^ y :=
          Finset.sum_nonneg fun _ _ => pow_nonneg (by norm_num) _
        refine add_le_add ?_ ?_
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hsum_dyadic (by positivity))
            hsum_dyadic hU0 (by positivity)
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hsum_dyadic (by positivity))
            hsum_pow2 hV0 (by positivity)
    _ = 16 * δ * (C_big : ℝ) ^ 2 * (t : ℝ) ^ 2 +
        64 * K1 * (C_big : ℝ) * (Mmax : ℝ) * (t : ℝ) := by ring

/-- Lemma 5.1: deterministic upper bound on `(closedOffDiag (boolSets M) T).card` given
Properties 5.0 (max set size), 5.2 (max vertex degree), 5.6 (heavy-set intersection sum),
5.4 (sparse intersection edges), and 5.5 (asymmetric intersection edges). -/
theorem card_closedOffDiag_le_of_good
    {m N Mmax Δ0 C_big Ymax Zmin_mult C_asym Msum : ℕ}
    (hMmax : 1 ≤ Mmax) (hCbig : 1 ≤ C_big) (hYmax : 1 ≤ Ymax)
    {δ K1 : ℝ} (hδ : 0 ≤ δ) (hK1 : 0 ≤ K1)
    (M : Fin m → Fin N → Bool) (T : Finset (Fin N))
    (hP0 : ∀ i : Fin m, (boolSets M i).card ≤ Mmax)
    (hP1 : ∀ u : Fin N, degIn M Finset.univ u ≤ Δ0)
    (hP2 : ∑ i ∈ Finset.univ.filter (fun i : Fin m => C_big ≤ (boolSets M i ∩ T).card),
            (boolSets M i ∩ T).card ≤ C_big * T.card)
    (hP3 : ∀ Y Z : Finset (Fin m), Disjoint Y Z → Y.card + Z.card ≤ Msum →
            (bipEdges M Y Z : ℝ) ≤ δ * (Y.card : ℝ) * (Z.card : ℝ) + K1 * ((Y.card : ℝ) + (Z.card : ℝ)))
    (hP4 : ∀ Y Z : Finset (Fin m), Disjoint Y Z → 1 ≤ Y.card → Y.card ≤ Ymax →
            Zmin_mult * Y.card ≤ Z.card → Z.card ≤ Msum →
            (bipEdges M Y Z : ℝ) ≤ (C_asym : ℝ) * (Z.card : ℝ))
    (hMsum : 2 * Δ0 * T.card ≤ Msum) :
    ((closedOffDiag (boolSets M) T).card : ℝ) ≤
      (C_big : ℝ) * (Mmax : ℝ) * (T.card : ℝ) + (C_big : ℝ) * (Δ0 : ℝ) * (T.card : ℝ) +
      (C_big : ℝ) ^ 2 * (4 * δ * ((Δ0 : ℝ) * (T.card : ℝ)) ^ 2 + 4 * K1 * (Δ0 : ℝ) * (T.card : ℝ)) +
      2 * (C_big : ℝ) * (4 * (Mmax : ℝ) * ((C_asym : ℝ) * (Δ0 : ℝ) * (T.card : ℝ) + (Zmin_mult : ℝ) * (Ymax : ℝ) ^ 2) +
        δ * ((Δ0 : ℝ) * (T.card : ℝ)) * (2 * (C_big : ℝ) * (T.card : ℝ)) +
        K1 * (4 * (C_big : ℝ) * (Δ0 : ℝ) * (T.card : ℝ) ^ 2 / (Ymax : ℝ) + 2 * (C_big : ℝ) * (T.card : ℝ))) +
      16 * δ * (C_big : ℝ) ^ 2 * (T.card : ℝ) ^ 2 +
      64 * K1 * (C_big : ℝ) * (Mmax : ℝ) * (T.card : ℝ) := by
  classical
  set a : Fin m → ℕ := fun i => (boolSets M i ∩ T).card
  set H := interGraph (boolSets M)
  set t := T.card
  set L := Nat.log 2 Mmax + 1
  set D0 := Finset.univ.filter (fun i : Fin m => 1 ≤ a i ∧ a i < C_big)
  set Dbig := Finset.univ.filter (fun i : Fin m => C_big ≤ a i)
  let Dx : ℕ → Finset (Fin m) := fun x =>
    Finset.univ.filter (fun i : Fin m => C_big ≤ a i ∧ 2 ^ (x - 1) ≤ a i ∧ a i < 2 ^ x)
  have h2Δ : Δ0 * t + Δ0 * t ≤ Msum := by
    have hEq : Δ0 * t + Δ0 * t = 2 * Δ0 * t := by ring
    omega
  have ha_le : ∀ i : Fin m, a i ≤ Mmax := fun i =>
    le_trans (Finset.card_le_card Finset.inter_subset_left) (hP0 i)
  have hsum_a : ∑ i : Fin m, a i ≤ Δ0 * t := by
    have hEq : ∑ i : Fin m, a i = ∑ u ∈ T, degIn M Finset.univ u := by
      calc
        ∑ i : Fin m, a i
          = ∑ i : Fin m, ∑ u ∈ T, (if M i u = true then 1 else 0) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hfilt : boolSets M i ∩ T = T.filter (fun u => M i u = true) := by
              ext u; simp [boolSets, and_comm]
            rw [show a i = (boolSets M i ∩ T).card from rfl, hfilt, Finset.card_filter]
        _ = ∑ u ∈ T, ∑ i : Fin m, (if M i u = true then 1 else 0) := Finset.sum_comm
        _ = ∑ u ∈ T, degIn M Finset.univ u := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [degIn, Finset.card_filter]
    rw [hEq]
    calc
      ∑ u ∈ T, degIn M Finset.univ u ≤ ∑ _u ∈ T, Δ0 := Finset.sum_le_sum fun u _ => hP1 u
      _ = t * Δ0 := by rw [Finset.sum_const, smul_eq_mul]
      _ = Δ0 * t := mul_comm _ _
  have hD0_card : D0.card ≤ Δ0 * t := by
    calc
      D0.card = ∑ _i ∈ D0, 1 := by simp
      _ ≤ ∑ i ∈ D0, a i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.1
      _ ≤ ∑ i : Fin m, a i := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ ≤ Δ0 * t := hsum_a
  have hDx_card : ∀ x, (Dx x).card ≤ Δ0 * t := by
    intro x
    calc
      (Dx x).card = ∑ _i ∈ Dx x, 1 := by simp
      _ ≤ ∑ i ∈ Dx x, a i := Finset.sum_le_sum fun i hi => le_trans hCbig (Finset.mem_filter.mp hi).2.1
      _ ≤ ∑ i : Fin m, a i := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ ≤ Δ0 * t := hsum_a
  have hdisj_D0_Dx : ∀ x, Disjoint D0 (Dx x) := by
    intro x
    rw [Finset.disjoint_left]
    intro i hi0 hix
    have h1 := (Finset.mem_filter.mp hi0).2.2
    have h2 := (Finset.mem_filter.mp hix).2.1
    omega
  have hdisj_Dx : Pairwise (fun x y => Disjoint (Dx x) (Dx y)) := by
    intro x y hxy
    rw [Finset.disjoint_left]
    intro i hix hiy
    have hx := (Finset.mem_filter.mp hix).2.2
    have hy := (Finset.mem_filter.mp hiy).2.2
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have hpow : 2 ^ x ≤ 2 ^ (y - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have hpow : 2 ^ y ≤ 2 ^ (x - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  have hDbig_eq : Dbig = (Finset.Icc 1 L).biUnion Dx := by
    ext i
    simp only [Dbig, Dx, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hCi
      have hai_pos : 1 ≤ a i := le_trans hCbig hCi
      set x := Nat.log 2 (a i) + 1
      refine ⟨x, ⟨by omega, ?_⟩, hCi, ?_, ?_⟩
      · have hlog := Nat.log_mono_right (ha_le i) (b := 2)
        omega
      · simpa [x] using Nat.pow_log_le_self 2 (by omega : a i ≠ 0)
      · exact Nat.lt_pow_succ_log_self (by norm_num) (a i)
    · rintro ⟨_, _, hCi, _, _⟩
      exact hCi
  have hsum_dyadic_nat : ∑ x ∈ Finset.Icc 1 L, 2 ^ x * (Dx x).card ≤ 2 * (C_big * t) := by
    calc
      ∑ x ∈ Finset.Icc 1 L, 2 ^ x * (Dx x).card
        = ∑ x ∈ Finset.Icc 1 L, ∑ _i ∈ Dx x, 2 ^ x := by
          refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ Finset.Icc 1 L, ∑ i ∈ Dx x, (2 * a i) := by
          refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mem_Icc] at hx
          have hlo := (Finset.mem_filter.mp hi).2.2.1
          have hpow : 2 ^ x = 2 * 2 ^ (x - 1) := by
            have hx' : x = (x - 1) + 1 := by omega
            conv_lhs => rw [hx', pow_succ']
          omega
      _ = 2 * ∑ x ∈ Finset.Icc 1 L, ∑ i ∈ Dx x, a i := by
          simp_rw [← Finset.mul_sum]
      _ = 2 * ∑ i ∈ Dbig, a i := by
          rw [hDbig_eq, Finset.sum_biUnion (fun x _ y _ hxy => hdisj_Dx hxy)]
      _ ≤ 2 * (C_big * t) := Nat.mul_le_mul_left 2 hP2
  have hsum_dyadic : ∑ x ∈ Finset.Icc 1 L, (2 : ℝ) ^ x * ((Dx x).card : ℝ) ≤
      2 * (C_big : ℝ) * (t : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hsum_dyadic_nat
    push_cast at h
    linarith
  have hsum_pow2 : ∑ y ∈ Finset.Icc 1 L, (2 : ℝ) ^ y ≤ 4 * (Mmax : ℝ) :=
    sum_Icc_pow_two_le_four_mul hMmax
  -- Part A: diagonal sum `∑ i, a i * (a i - 1)`
  have hPartA : ((∑ i : Fin m, a i * (a i - 1) : ℕ) : ℝ) ≤
      (C_big : ℝ) * (Mmax : ℝ) * (t : ℝ) + (C_big : ℝ) * (Δ0 : ℝ) * (t : ℝ) := by
    have hnat : ∑ i : Fin m, a i * (a i - 1) ≤ C_big * Mmax * t + C_big * Δ0 * t := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => C_big ≤ a i)]
      refine Nat.add_le_add ?_ ?_
      · calc
          ∑ i ∈ Dbig, a i * (a i - 1)
            ≤ ∑ i ∈ Dbig, a i * Mmax :=
              Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ 1) (ha_le i))
          _ = (∑ i ∈ Dbig, a i) * Mmax := (Finset.sum_mul _ _ _).symm
          _ ≤ (C_big * t) * Mmax := Nat.mul_le_mul_right Mmax hP2
          _ = C_big * Mmax * t := by ring
      · calc
          ∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ C_big ≤ a i), a i * (a i - 1)
            ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ C_big ≤ a i), a i * C_big := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hlt := (Finset.mem_filter.mp hi).2
              exact Nat.mul_le_mul_left _ (by omega)
          _ = (∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ C_big ≤ a i), a i) * C_big :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ (∑ i : Fin m, a i) * C_big :=
              Nat.mul_le_mul_right C_big (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _))
          _ ≤ (Δ0 * t) * C_big := Nat.mul_le_mul_right C_big hsum_a
          _ = C_big * Δ0 * t := by ring
    exact_mod_cast hnat
  -- Split off-diagonal sum into `(D0, D0)`, `(D0, Dbig)`, `(Dbig, D0)`, `(Dbig, Dbig)`
  set Eall := Finset.univ.offDiag.filter (fun p : Fin m × Fin m => H.Adj p.1 p.2)
  set E00 := D0.offDiag.filter (fun p : Fin m × Fin m => H.Adj p.1 p.2)
  set E0B := (D0 ×ˢ Dbig).filter (fun p : Fin m × Fin m => H.Adj p.1 p.2)
  set EB0 := (Dbig ×ˢ D0).filter (fun p : Fin m × Fin m => H.Adj p.1 p.2)
  set EBB := Dbig.offDiag.filter (fun p : Fin m × Fin m => H.Adj p.1 p.2)
  have hsplit_offDiag :
      ∑ p ∈ Eall, a p.1 * a p.2 ≤
        (∑ p ∈ E00, a p.1 * a p.2) +
        2 * (∑ p ∈ E0B, a p.1 * a p.2) +
        (∑ p ∈ EBB, a p.1 * a p.2) := by
    have hsym_0B : ∑ p ∈ EB0, a p.1 * a p.2 = ∑ p ∈ E0B, a p.1 * a p.2 := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [EB0, E0B, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, H.symm.symm _ _ hp.2⟩
      · intro p1 _ p2 _ h
        exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · intro p hp
        simp only [E0B, Finset.mem_filter, Finset.mem_product] at hp
        refine ⟨(p.2, p.1), ?_, rfl⟩
        simp only [EB0, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hp.1.2, hp.1.1⟩, H.symm.symm _ _ hp.2⟩
      · intro p _; exact mul_comm _ _
    have hsub : Eall.filter (fun p => 1 ≤ a p.1 ∧ 1 ≤ a p.2) ⊆ ((E00 ∪ E0B) ∪ EB0) ∪ EBB := by
      intro p hp
      simp only [Eall, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨⟨hne, hadj⟩, ha1, ha2⟩
      have h1 : p.1 ∈ D0 ∨ p.1 ∈ Dbig := by
        by_cases h : C_big ≤ a p.1
        · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1, by omega⟩
      have h2 : p.2 ∈ D0 ∨ p.2 ∈ Dbig := by
        by_cases h : C_big ≤ a p.2
        · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha2, by omega⟩
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨h1, h2, hne⟩, hadj⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, hadj⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, hadj⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨h1, h2, hne⟩, hadj⟩)
    have hfilter_eq : ∑ p ∈ Eall, a p.1 * a p.2 =
        ∑ p ∈ Eall.filter (fun p => 1 ≤ a p.1 ∧ 1 ≤ a p.2), a p.1 * a p.2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
      simp only [Finset.mem_filter] at hnot
      push Not at hnot
      have hzero : a p.1 = 0 ∨ a p.2 = 0 := by
        have := hnot hp
        by_cases h1 : 1 ≤ a p.1
        · right; have := this h1; omega
        · left; omega
      rcases hzero with h | h <;> simp [h]
    rw [hfilter_eq]
    calc
      ∑ p ∈ Eall.filter (fun p => 1 ≤ a p.1 ∧ 1 ≤ a p.2), a p.1 * a p.2
        ≤ ∑ p ∈ ((E00 ∪ E0B) ∪ EB0) ∪ EBB, a p.1 * a p.2 := Finset.sum_le_sum_of_subset hsub
      _ ≤ (∑ p ∈ (E00 ∪ E0B) ∪ EB0, a p.1 * a p.2) + ∑ p ∈ EBB, a p.1 * a p.2 :=
          sum_union_le_nat _ _ _
      _ ≤ (∑ p ∈ E00 ∪ E0B, a p.1 * a p.2) + (∑ p ∈ EB0, a p.1 * a p.2) +
            ∑ p ∈ EBB, a p.1 * a p.2 :=
          Nat.add_le_add_right (sum_union_le_nat _ _ _) _
      _ ≤ (∑ p ∈ E00, a p.1 * a p.2) + (∑ p ∈ E0B, a p.1 * a p.2) +
            (∑ p ∈ EB0, a p.1 * a p.2) + ∑ p ∈ EBB, a p.1 * a p.2 :=
          Nat.add_le_add_right (Nat.add_le_add_right (sum_union_le_nat _ _ _) _) _
      _ = (∑ p ∈ E00, a p.1 * a p.2) + 2 * (∑ p ∈ E0B, a p.1 * a p.2) +
            ∑ p ∈ EBB, a p.1 * a p.2 := by rw [hsym_0B]; ring
  -- Part B: `(D0, D0)`
  have hPartB : ((∑ p ∈ E00, a p.1 * a p.2 : ℕ) : ℝ) ≤
      (C_big : ℝ) ^ 2 * (4 * δ * ((Δ0 : ℝ) * (t : ℝ)) ^ 2 + 4 * K1 * (Δ0 : ℝ) * (t : ℝ)) := by
    have h1 : ∑ p ∈ E00, a p.1 * a p.2 ≤ C_big ^ 2 * E00.card := by
      calc
        ∑ p ∈ E00, a p.1 * a p.2 ≤ ∑ _p ∈ E00, C_big ^ 2 := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hmem := Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1
          have h1 := (Finset.mem_filter.mp hmem.1).2.2
          have h2 := (Finset.mem_filter.mp hmem.2.1).2.2
          rw [sq]
          exact Nat.mul_le_mul (Nat.le_of_lt h1) (Nat.le_of_lt h2)
        _ = E00.card * C_big ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ = C_big ^ 2 * E00.card := mul_comm _ _
    rcases exists_bipartition_edges_ge H D0 with ⟨Y1, Y2, hdisj12, hunion12, hcut⟩
    have hYsum : Y1.card + Y2.card = D0.card := by
      rw [← Finset.card_union_of_disjoint hdisj12, hunion12]
    have hYle : Y1.card + Y2.card ≤ Msum := by omega
    have hY1_le : (Y1.card : ℝ) ≤ (Δ0 : ℝ) * (t : ℝ) := by exact_mod_cast (by omega : Y1.card ≤ Δ0 * t)
    have hY2_le : (Y2.card : ℝ) ≤ (Δ0 : ℝ) * (t : ℝ) := by exact_mod_cast (by omega : Y2.card ≤ Δ0 * t)
    have hYsum_le : (Y1.card : ℝ) + (Y2.card : ℝ) ≤ (Δ0 : ℝ) * (t : ℝ) := by
      exact_mod_cast (by omega : Y1.card + Y2.card ≤ Δ0 * t)
    have hcut_real : (E00.card : ℝ) ≤ 4 * (bipEdges M Y1 Y2 : ℝ) := by
      change (E00.card : ℝ) ≤ 4 * (((Y1.product Y2).filter (fun e => H.Adj e.1 e.2)).card : ℝ)
      exact_mod_cast hcut
    have hP3_12 := hP3 Y1 Y2 hdisj12 hYle
    have hE00 : (E00.card : ℝ) ≤
        4 * δ * ((Δ0 : ℝ) * (t : ℝ)) ^ 2 + 4 * K1 * (Δ0 : ℝ) * (t : ℝ) := by
      have hmul : (Y1.card : ℝ) * (Y2.card : ℝ) ≤ ((Δ0 : ℝ) * (t : ℝ)) ^ 2 := by
        rw [sq]
        exact mul_le_mul hY1_le hY2_le (Nat.cast_nonneg _) (by positivity)
      nlinarith
    have h1r : ((∑ p ∈ E00, a p.1 * a p.2 : ℕ) : ℝ) ≤ (C_big : ℝ) ^ 2 * (E00.card : ℝ) := by
      exact_mod_cast h1
    exact h1r.trans (mul_le_mul_of_nonneg_left hE00 (sq_nonneg _))
  -- Part C: `2 * (D0, Dbig)`
  have hPartC := closedOffDiag_partC_le hYmax hδ hK1 M a D0 Dbig Dx
    (fun i hi => (Finset.mem_filter.mp hi).2.2)
    (fun x i hi =>
      let h := (Finset.mem_filter.mp hi).2
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, h.1⟩, h.2.1, h.2.2⟩)
    hDbig_eq hdisj_D0_Dx hD0_card hDx_card h2Δ hP2 hsum_dyadic hsum_pow2 hP3 hP4
  -- Part D: `(Dbig, Dbig)`
  have hPartD := closedOffDiag_partD_le (Mmax := Mmax) (C_big := C_big) hδ hK1 M a Dbig Dx
    (fun x i hi => (Finset.mem_filter.mp hi).2.2.2)
    hDbig_eq hdisj_Dx hDx_card h2Δ hsum_dyadic hsum_pow2 hP3
  -- Combine with `GraphConst.card_closedOffDiag_le`
  have hmain : ((closedOffDiag (boolSets M) T).card : ℝ) ≤
      ((∑ i : Fin m, a i * (a i - 1) : ℕ) : ℝ) +
      ((∑ p ∈ E00, a p.1 * a p.2 : ℕ) : ℝ) +
      2 * ((∑ p ∈ E0B, a p.1 * a p.2 : ℕ) : ℝ) +
      ((∑ p ∈ EBB, a p.1 * a p.2 : ℕ) : ℝ) := by
    have hnat1 : (closedOffDiag (boolSets M) T).card ≤
        (∑ i : Fin m, a i * (a i - 1)) + ∑ p ∈ Eall, a p.1 * a p.2 := by
      have h := card_closedOffDiag_le (boolSets M) T
      dsimp only at h
      refine h.trans_eq ?_
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p
      simp [Eall, H]
    have hnat : (closedOffDiag (boolSets M) T).card ≤
        (∑ i : Fin m, a i * (a i - 1)) +
        ((∑ p ∈ E00, a p.1 * a p.2) + 2 * (∑ p ∈ E0B, a p.1 * a p.2) + ∑ p ∈ EBB, a p.1 * a p.2) :=
      hnat1.trans (Nat.add_le_add_left hsplit_offDiag _)
    have hr := (Nat.cast_le (α := ℝ)).mpr hnat
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hr
    linarith
  linarith

end Upper
end

/-! ### Upstream module `Erdos620/UpperAssembly.lean` -/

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
# Final Upper-Bound Assembly for Erdős Problem 620

Assembles the Morris–Sahasrabudhe–Verstraëte [MSV26] $s = 3$ upper bound for Erdős Problem 620:
1. Swap symmetry of `msvGraph` (`msvGraph_swap`).
2. Exact pushforward from `matWeight` to `boolMatWeight` (`sum_matWeight_comp_toBool`).
3. Deterministic random-subsampling Lemma 3.5 (`card_closedOffDiag_pullback_le_of_uniform_bound`).
4. Abstract finite-$n$ existence theorem (`exists_msvGraph_small_triFree`).
5. Asymptotic parameter instantiation proving `erdos_620_upper`.
-/

namespace Upper

/-! ### Part 1: Swap Symmetry of `msvGraph` -/

private lemma colorAt_swap {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) (α : Fin m ⊕ Fin m) (x : Fin n) :
    colorAt φB φA cB cA α x = colorAt φA φB cA cB α.swap x := by
  cases α <;> rfl

private lemma vset_swap {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) (α : Fin m ⊕ Fin m) :
    vset φB φA cB cA α = vset φA φB cA cB α.swap := by
  ext x
  simp only [vset, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [colorAt_swap]

private lemma jAdj_swap {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) (α : Fin m ⊕ Fin m) (x y : Fin n) :
    jAdj φB φA cB cA α x y ↔ jAdj φA φB cA cB α.swap x y := by
  unfold jAdj
  rw [colorAt_swap φA φB cA cB α x, colorAt_swap φA φB cA cB α y]

private lemma Gstar_swap {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) :
    Gstar φB φA cB cA = Gstar φA φB cA cB := by
  ext x y
  simp only [Gstar_adj]
  constructor
  · rintro ⟨α, h⟩
    exact ⟨α.swap, (jAdj_swap φA φB cA cB α x y).mp h⟩
  · rintro ⟨α, h⟩
    exact ⟨α.swap, (jAdj_swap φA φB cA cB α.swap x y).mpr (by simpa [Sum.swap_swap] using h)⟩

private lemma inD1_swap {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) (x y : Fin n) :
    inD1 φB φA cB cA x y ↔ inD1 φA φB cA cB x y := by
  unfold inD1
  constructor
  · rintro ⟨α, β, hne, h1, h2, h3, h4⟩
    rw [vset_swap φA φB cA cB α] at h1 h2
    rw [vset_swap φA φB cA cB β] at h3 h4
    exact ⟨α.swap, β.swap, fun h => hne (by simpa [Sum.swap_swap] using congrArg Sum.swap h),
      h1, h2, h3, h4⟩
  · rintro ⟨α, β, hne, h1, h2, h3, h4⟩
    refine ⟨α.swap, β.swap, fun h => hne (by simpa [Sum.swap_swap] using congrArg Sum.swap h), ?_⟩
    rw [vset_swap φA φB cA cB α.swap, vset_swap φA φB cA cB β.swap,
      Sum.swap_swap, Sum.swap_swap]
    exact ⟨h1, h2, h3, h4⟩

private lemma Gprime_swap {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) :
    Gprime φB φA cB cA = Gprime φA φB cA cB := by
  ext x y
  simp [Gprime_adj, Gstar_swap, inD1_swap]

private lemma BadTri_swap {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) (T : Finset (Fin n)) :
    BadTri φB φA cB cA T ↔ BadTri φA φB cA cB T := by
  unfold BadTri
  rw [Gprime_swap]
  constructor
  · rintro ⟨hcli, hno⟩
    refine ⟨hcli, fun α hsub => hno α.swap ?_⟩
    rwa [vset_swap, Sum.swap_swap]
  · rintro ⟨hcli, hno⟩
    refine ⟨hcli, fun α hsub => hno α.swap ?_⟩
    rwa [vset_swap] at hsub

private lemma isAEdge_swap_iff_isBEdge {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) (x y : Fin n) :
    isAEdge φB φA cB cA x y ↔ isBEdge φA φB cA cB x y := by
  unfold isAEdge isBEdge
  constructor
  · rintro ⟨j, hx, hy⟩
    rw [vset_swap φA φB cA cB (Sum.inl j), Sum.swap_inl] at hx hy
    exact ⟨j, hx, hy⟩
  · rintro ⟨j, hx, hy⟩
    refine ⟨j, ?_, ?_⟩ <;> rwa [vset_swap φA φB cA cB (Sum.inl j), Sum.swap_inl]

private lemma chosenEdge_swap_of_BadTri {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) {T : Finset (Fin n)}
    (hBad : BadTri φA φB cA cB T) :
    chosenEdge φB φA cB cA T = chosenEdge φA φB cA cB T := by
  classical
  obtain ⟨a, b, c, hsort, hab, hbc, hT⟩ := sort_eq_triple_of_card_three hBad.1.2
  have hac : a < c := lt_trans hab hbc
  have hadj_ab : (Gprime φA φB cA cB).Adj a b :=
    hBad.1.1 (by simp [hT]) (by simp [hT]) (ne_of_lt hab)
  have hadj_ac : (Gprime φA φB cA cB).Adj a c :=
    hBad.1.1 (by simp [hT]) (by simp [hT]) (ne_of_lt hac)
  have hadj_bc : (Gprime φA φB cA cB).Adj b c :=
    hBad.1.1 (by simp [hT]) (by simp [hT]) (ne_of_lt hbc)
  have h1 : isAEdge φB φA cB cA a b ↔ ¬ isAEdge φA φB cA cB a b :=
    (isAEdge_swap_iff_isBEdge φA φB cA cB a b).trans (isBEdge_iff_not_isAEdge hadj_ab)
  have h2 : isAEdge φB φA cB cA a c ↔ ¬ isAEdge φA φB cA cB a c :=
    (isAEdge_swap_iff_isBEdge φA φB cA cB a c).trans (isBEdge_iff_not_isAEdge hadj_ac)
  have h3 : isAEdge φB φA cB cA b c ↔ ¬ isAEdge φA φB cA cB b c :=
    (isAEdge_swap_iff_isBEdge φA φB cA cB b c).trans (isBEdge_iff_not_isAEdge hadj_bc)
  have hnot_beq : ∀ x y : Bool, ((!x) == (!y)) = (x == y) := by
    intro x y; cases x <;> cases y <;> rfl
  unfold chosenEdge
  rw [hsort]
  dsimp only
  have hb1 : decide (isAEdge φB φA cB cA a b) = !decide (isAEdge φA φB cA cB a b) := by
    by_cases h : isAEdge φA φB cA cB a b <;> simp [h1, h]
  have hb2 : decide (isAEdge φB φA cB cA a c) = !decide (isAEdge φA φB cA cB a c) := by
    by_cases h : isAEdge φA φB cA cB a c <;> simp [h2, h]
  have hb3 : decide (isAEdge φB φA cB cA b c) = !decide (isAEdge φA φB cA cB b c) := by
    by_cases h : isAEdge φA φB cA cB b c <;> simp [h3, h]
  rw [hb1, hb2, hb3, hnot_beq, hnot_beq]

/-- Swapping the two families `(φA, cA)` and `(φB, cB)` leaves `msvGraph` unchanged. -/
theorem msvGraph_swap {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) :
    msvGraph φB φA cB cA = msvGraph φA φB cA cB := by
  ext x y
  simp only [msvGraph_adj, Gprime_swap]
  refine and_congr_right fun _ => not_congr ?_
  unfold inD2
  constructor
  · rintro ⟨T, hBad, hch⟩
    have hBad' : BadTri φA φB cA cB T := (BadTri_swap φA φB cA cB T).mp hBad
    rw [chosenEdge_swap_of_BadTri φA φB cA cB hBad'] at hch
    exact ⟨T, hBad', hch⟩
  · rintro ⟨T, hBad, hch⟩
    refine ⟨T, (BadTri_swap φA φB cA cB T).mpr hBad, ?_⟩
    rwa [chosenEdge_swap_of_BadTri φA φB cA cB hBad]

/-! ### Part 2: Exact Pushforward from `matWeight` to `boolMatWeight` -/

/-- Support indicator matrix of an `Option (Fin 3)` coloring matrix. -/
def toBool {m N : ℕ} (c : Fin m → Fin N → Option (Fin 3)) : Fin m → Fin N → Bool :=
  fun i u => (c i u).isSome

/-- `activeSets c` coincides with `boolSets (toBool c)`. -/
theorem activeSets_eq_boolSets_toBool {m N : ℕ} (c : Fin m → Fin N → Option (Fin 3)) :
    activeSets c = boolSets (toBool c) := by
  funext i
  ext u
  rw [activeSets, boolSets, Finset.mem_filter, Finset.mem_filter]
  simp [toBool]

private lemma sum_optWeight_fiber (p : ℝ) (b : Bool) :
    ∑ o : Option (Fin 3), (if o.isSome = b then optWeight p o else 0) = if b then p else 1 - p := by
  cases b
  · rw [Fintype.sum_option, Fin.sum_univ_three]
    simp [optWeight]
  · rw [Fintype.sum_option, Fin.sum_univ_three]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.isSome_some, optWeight]
    ring

private lemma sum_rowWeight_fiber {N : ℕ} (p : ℝ) (row : Fin N → Bool) :
    ∑ r : Fin N → Option (Fin 3),
      (if (fun u => (r u).isSome) = row then rowWeight p r else 0) =
    ∏ u : Fin N, if row u then p else 1 - p := by
  have hfactor : ∀ r : Fin N → Option (Fin 3),
      (if (fun u => (r u).isSome) = row then rowWeight p r else 0) =
      ∏ u : Fin N, (if (r u).isSome = row u then optWeight p (r u) else 0) := by
    intro r
    split_ifs with h
    · unfold rowWeight
      refine Finset.prod_congr rfl fun u _ => ?_
      have hu : (r u).isSome = row u := congrFun h u
      simp [hu]
    · have hex : ∃ u : Fin N, (r u).isSome ≠ row u := by
        by_contra hall
        push Not at hall
        exact h (funext hall)
      rcases hex with ⟨u, hu⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
      simp [hu]
  simp_rw [hfactor]
  rw [← Fintype.prod_sum (fun u o => if o.isSome = row u then optWeight p o else 0)]
  refine Finset.prod_congr rfl fun u _ => sum_optWeight_fiber p (row u)

private lemma sum_matWeight_fiber {m N : ℕ} (p : ℝ) (M : Fin m → Fin N → Bool) :
    ∑ c : Fin m → Fin N → Option (Fin 3),
      (if toBool c = M then matWeight p c else 0) = boolMatWeight p M := by
  have hfactor : ∀ c : Fin m → Fin N → Option (Fin 3),
      (if toBool c = M then matWeight p c else 0) =
      ∏ i : Fin m, (if (fun u => (c i u).isSome) = M i then rowWeight p (c i) else 0) := by
    intro c
    split_ifs with h
    · unfold matWeight
      refine Finset.prod_congr rfl fun i _ => ?_
      have hi : (fun u => (c i u).isSome) = M i := congrFun h i
      simp [hi]
    · have hex : ∃ i : Fin m, (fun u => (c i u).isSome) ≠ M i := by
        by_contra hall
        push Not at hall
        exact h (funext hall)
      rcases hex with ⟨i, hi⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [hi]
  simp_rw [hfactor]
  rw [← Fintype.prod_sum (fun i r => if (fun u => (r u).isSome) = M i then rowWeight p r else 0)]
  unfold boolMatWeight
  refine Finset.prod_congr rfl fun i _ => sum_rowWeight_fiber p (M i)

/-- Exact pushforward identity from `matWeight p` to `boolMatWeight p` along `toBool`. -/
theorem sum_matWeight_comp_toBool {m N : ℕ} (p : ℝ) (f : (Fin m → Fin N → Bool) → ℝ) :
    ∑ c : Fin m → Fin N → Option (Fin 3), f (toBool c) * matWeight p c =
    ∑ M : Fin m → Fin N → Bool, f M * boolMatWeight p M := by
  have hpart : ∀ c : Fin m → Fin N → Option (Fin 3),
      f (toBool c) * matWeight p c =
      ∑ M : Fin m → Fin N → Bool, if toBool c = M then f M * matWeight p c else 0 := by
    intro c
    symm
    rw [Finset.sum_eq_single (toBool c)]
    · simp
    · intro M _ hne
      simp [Ne.symm hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp_rw [hpart]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun M _ => ?_
  have hmul : ∀ c : Fin m → Fin N → Option (Fin 3),
      (if toBool c = M then f M * matWeight p c else 0) =
      f M * (if toBool c = M then matWeight p c else 0) := by
    intro c; split_ifs <;> ring
  simp_rw [hmul, ← Finset.mul_sum, sum_matWeight_fiber]

/-- Indicator pushforward from `matWeight p` to `boolMatWeight p` along `toBool`. -/
theorem sum_matWeight_ite_toBool {m N : ℕ} (p : ℝ)
    (P : (Fin m → Fin N → Bool) → Prop) [DecidablePred P] :
    ∑ c : Fin m → Fin N → Option (Fin 3), (if P (toBool c) then matWeight p c else 0) =
    ∑ M : Fin m → Fin N → Bool, (if P M then boolMatWeight p M else 0) := by
  have h := sum_matWeight_comp_toBool (m := m) (N := N) p (fun M => if P M then (1 : ℝ) else 0)
  simpa using h

/-! ### Part 3: Deterministic Lemma 3.5 (Zero-Chernoff Random Subsampling) -/

/-- Deterministic Lemma 3.5: if `closedOffDiag sets T` is bounded by `c5 * |T|²` for all
`T ⊆ Fin N` with `tmin ≤ |T| ≤ tmax`, and every fiber of `φ` has size at most `6 * r`,
then for any `I₀ ⊆ Fin n` of size `k`, the pulled-back closed pairs in `I₀` satisfy
`|closedOffDiag (pullSets φ sets) I₀| ≤ 6 r k + c5 k² + (c5 + 10) (6 r k)`. -/
theorem card_closedOffDiag_pullback_le_of_uniform_bound
    {n N m r k tmin tmax : ℕ} {c5 : ℝ}
    (hr : 1 ≤ r) (hk : 1 ≤ k) (hc5 : 0 ≤ c5)
    (htmin : 2 * (tmin : ℝ) ≤ (k : ℝ) / (6 * (r : ℝ)))
    (htmax : 3 * ((k : ℝ) / (6 * (r : ℝ))) / 2 ≤ (tmax : ℝ))
    (φ : Fin n → Fin N) (sets : Fin m → Finset (Fin N))
    (hfib : ∀ u : Fin N, (Finset.univ.filter (fun x => φ x = u)).card ≤ 6 * r)
    (hgood : ∀ T : Finset (Fin N), tmin ≤ T.card → T.card ≤ tmax →
      ((closedOffDiag sets T).card : ℝ) ≤ c5 * (T.card : ℝ) ^ 2)
    (I₀ : Finset (Fin n)) (hI₀ : I₀.card = k) :
    ((closedOffDiag (pullSets φ sets) I₀).card : ℝ) ≤
      (6 * (r : ℝ)) * (k : ℝ) +
      c5 * (k : ℝ) ^ 2 +
      (c5 + 10) * (6 * (r : ℝ)) * (k : ℝ) := by
  classical
  let f : Fin N → ℕ := fun u => (I₀.filter (fun x => φ x = u)).card
  have hf_le : ∀ u : Fin N, f u ≤ 6 * r := fun u =>
    le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ I₀))) (hfib u)
  have hf_sum : ∑ u : Fin N, f u = k := by
    rw [← hI₀, Finset.card_eq_sum_ones,
      ← Finset.sum_fiberwise_of_maps_to (g := φ) (t := (Finset.univ : Finset (Fin N)))
        (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.card_eq_sum_ones]
  have hrpos : (0 : ℝ) < 6 * (r : ℝ) := by
    have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    linarith
  let q : Fin N → ℝ := fun u => (f u : ℝ) / (6 * (r : ℝ))
  have hq : ∀ u : Fin N, 0 ≤ q u ∧ q u ≤ 1 := by
    intro u
    refine ⟨div_nonneg (Nat.cast_nonneg _) hrpos.le, ?_⟩
    rw [div_le_one hrpos]
    have hle : ((f u : ℕ) : ℝ) ≤ ((6 * r : ℕ) : ℝ) := Nat.cast_le.mpr (hf_le u)
    push_cast at hle
    exact hle
  set μ : ℝ := ∑ u : Fin N, q u
  have hμ_eq : μ = (k : ℝ) / (6 * (r : ℝ)) := by
    dsimp only [μ, q]
    rw [← Finset.sum_div]
    have hcast : (∑ u : Fin N, (f u : ℝ)) = (k : ℝ) := by exact_mod_cast hf_sum
    rw [hcast]
  have hμ_nonneg : 0 ≤ μ := by
    rw [hμ_eq]
    exact div_nonneg (Nat.cast_nonneg _) hrpos.le
  -- Bound the collision (same-fiber) term
  have hterm1 :
      ((∑ u : Fin N, f u * (f u - 1) : ℕ) : ℝ) ≤ (6 * (r : ℝ)) * (k : ℝ) := by
    have hnat : ∑ u : Fin N, f u * (f u - 1) ≤ (6 * r) * k := by
      calc
        ∑ u : Fin N, f u * (f u - 1)
          ≤ ∑ u : Fin N, f u * (6 * r) :=
            Finset.sum_le_sum fun u _ => Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ _) (hf_le u))
        _ = (∑ u : Fin N, f u) * (6 * r) := (Finset.sum_mul _ _ _).symm
        _ = (6 * r) * k := by rw [hf_sum, mul_comm]
    have hr' : ((∑ u : Fin N, f u * (f u - 1) : ℕ) : ℝ) ≤ (((6 * r) * k : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hr'
  -- Express the cross-fiber term as (6 r)^2 times the bernWeight q expectation of |closedOffDiag sets T|
  have hcross_eq :
      ((∑ p ∈ closedOffDiag sets Finset.univ, f p.1 * f p.2 : ℕ) : ℝ) =
      (6 * (r : ℝ)) ^ 2 *
        ∑ T : Finset (Fin N), bernWeight q T * ((closedOffDiag sets T).card : ℝ) := by
    have h1 : ((∑ p ∈ closedOffDiag sets Finset.univ, f p.1 * f p.2 : ℕ) : ℝ) =
        (6 * (r : ℝ)) ^ 2 * ∑ p ∈ closedOffDiag sets Finset.univ, q p.1 * q p.2 := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [q]
      field_simp [hrpos.ne']
    rw [h1]
    congr 1
    have hpair : ∀ p ∈ closedOffDiag sets Finset.univ,
        q p.1 * q p.2 = ∑ T : Finset (Fin N), (if p.1 ∈ T ∧ p.2 ∈ T then bernWeight q T else 0) := by
      intro p hp
      have hne : p.1 ≠ p.2 := (mem_closedOffDiag.mp hp).2.2.1
      exact (sum_bernWeight_mem_pair q p.1 p.2 hne).symm
    rw [Finset.sum_congr rfl hpair, Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hfilt : (closedOffDiag sets Finset.univ).filter (fun p => p.1 ∈ T ∧ p.2 ∈ T) =
        closedOffDiag sets T := by
      ext p
      simp only [Finset.mem_filter, mem_closedOffDiag, Finset.mem_univ, true_and]
      tauto
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Pointwise bound on |closedOffDiag sets T| for every T : Finset (Fin N)
  have hpt : ∀ T : Finset (Fin N),
      ((closedOffDiag sets T).card : ℝ) ≤
        c5 * (T.card : ℝ) ^ 2 + 10 * ((T.card : ℝ) - μ) ^ 2 := by
    intro T
    by_cases hmid : tmin ≤ T.card ∧ T.card ≤ tmax
    · have h1 := hgood T hmid.1 hmid.2
      have h2 : 0 ≤ 10 * ((T.card : ℝ) - μ) ^ 2 := by positivity
      linarith
    · have hdev : μ ^ 2 ≤ 4 * ((T.card : ℝ) - μ) ^ 2 := by
        rw [not_and_or, not_le, not_le] at hmid
        rcases hmid with hlt | hgt
        · have hle : (T.card : ℝ) ≤ (tmin : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt hlt)
          have hgap : μ / 2 ≤ μ - (T.card : ℝ) := by linarith [htmin, hμ_eq]
          nlinarith
        · have hge : (tmax : ℝ) ≤ (T.card : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt hgt)
          have hgap : μ / 2 ≤ (T.card : ℝ) - μ := by linarith [htmax, hμ_eq]
          nlinarith
      have hcard_le : ((closedOffDiag sets T).card : ℝ) ≤ (T.card : ℝ) ^ 2 := by
        have hsub : closedOffDiag sets T ⊆ T ×ˢ T := by
          intro p hp
          rw [mem_closedOffDiag] at hp
          exact Finset.mem_product.mpr ⟨hp.1, hp.2.1⟩
        have hnat : (closedOffDiag sets T).card ≤ T.card * T.card := by
          simpa [Finset.card_product] using Finset.card_le_card hsub
        have hr' : ((closedOffDiag sets T).card : ℝ) ≤ ((T.card * T.card : ℕ) : ℝ) :=
          Nat.cast_le.mpr hnat
        simpa [sq] using hr'
      have hTsq : (T.card : ℝ) ^ 2 ≤ 2 * μ ^ 2 + 2 * ((T.card : ℝ) - μ) ^ 2 := by
        nlinarith [sq_nonneg ((T.card : ℝ) - 2 * μ)]
      have hc5_nn : 0 ≤ c5 * (T.card : ℝ) ^ 2 := by positivity
      linarith
  -- Expectation bounds under bernWeight q
  have hvar_le :
      ∑ T : Finset (Fin N), bernWeight q T * ((T.card : ℝ) - μ) ^ 2 ≤ μ := by
    rw [sum_bernWeight_card_sub_sq q]
    refine Finset.sum_le_sum fun u _ => ?_
    have hqu := hq u
    nlinarith
  have hsq_le :
      ∑ T : Finset (Fin N), bernWeight q T * (T.card : ℝ) ^ 2 ≤ μ + μ ^ 2 := by
    have hid : ∀ T : Finset (Fin N),
        bernWeight q T * (T.card : ℝ) ^ 2 =
        bernWeight q T * ((T.card : ℝ) - μ) ^ 2 +
        2 * μ * (bernWeight q T * (T.card : ℝ)) -
        μ ^ 2 * bernWeight q T := fun T => by ring
    simp_rw [hid]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_bernWeight_card q, sum_bernWeight q]
    linarith
  have hexp_le :
      ∑ T : Finset (Fin N), bernWeight q T * ((closedOffDiag sets T).card : ℝ) ≤
      c5 * μ ^ 2 + (c5 + 10) * μ := by
    calc
      ∑ T : Finset (Fin N), bernWeight q T * ((closedOffDiag sets T).card : ℝ)
        ≤ ∑ T : Finset (Fin N),
            bernWeight q T * (c5 * (T.card : ℝ) ^ 2 + 10 * ((T.card : ℝ) - μ) ^ 2) :=
          Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (hpt T) (bernWeight_nonneg hq T)
      _ = c5 * (∑ T : Finset (Fin N), bernWeight q T * (T.card : ℝ) ^ 2) +
          10 * (∑ T : Finset (Fin N), bernWeight q T * ((T.card : ℝ) - μ) ^ 2) := by
          have hrew : ∀ T : Finset (Fin N),
              bernWeight q T * (c5 * (T.card : ℝ) ^ 2 + 10 * ((T.card : ℝ) - μ) ^ 2) =
              c5 * (bernWeight q T * (T.card : ℝ) ^ 2) +
              10 * (bernWeight q T * ((T.card : ℝ) - μ) ^ 2) := fun T => by ring
          simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ c5 * (μ + μ ^ 2) + 10 * μ := by nlinarith
      _ = c5 * μ ^ 2 + (c5 + 10) * μ := by ring
  have hterm2 :
      ((∑ p ∈ closedOffDiag sets Finset.univ, f p.1 * f p.2 : ℕ) : ℝ) ≤
      c5 * (k : ℝ) ^ 2 + (c5 + 10) * (6 * (r : ℝ)) * (k : ℝ) := by
    rw [hcross_eq]
    have hmul := mul_le_mul_of_nonneg_left hexp_le (sq_nonneg (6 * (r : ℝ)))
    have hcalc : (6 * (r : ℝ)) ^ 2 * (c5 * μ ^ 2 + (c5 + 10) * μ) =
        c5 * (k : ℝ) ^ 2 + (c5 + 10) * (6 * (r : ℝ)) * (k : ℝ) := by
      rw [hμ_eq]
      field_simp [hrpos.ne']
    linarith
  have hpull : ((closedOffDiag (pullSets φ sets) I₀).card : ℝ) ≤
      ((∑ u : Fin N, f u * (f u - 1) : ℕ) : ℝ) +
      ((∑ p ∈ closedOffDiag sets Finset.univ, f p.1 * f p.2 : ℕ) : ℝ) := by
    have hnat := card_closedOffDiag_pullback_le φ sets I₀
    have hr' : ((closedOffDiag (pullSets φ sets) I₀).card : ℝ) ≤
        (((∑ u : Fin N, f u * (f u - 1)) +
          ∑ p ∈ closedOffDiag sets Finset.univ, f p.1 * f p.2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [Nat.cast_add] using hr'
  have _ := hk
  linarith

/-! ### Part 4: Abstract Finite-$n$ Main Existence Theorem -/

/-- Bundled Section 5 pseudorandomness event on a Boolean incidence matrix `M`. -/
def GoodSec5 {m N : ℕ} (tmin tmax Mmax Δ0 C_big Ymax Zmin_mult C_asym Msum : ℕ)
    (δ K1 : ℝ) (M : Fin m → Fin N → Bool) : Prop :=
  (∀ i : Fin m, (boolSets M i).card ≤ Mmax) ∧
  (∀ u : Fin N, degIn M Finset.univ u ≤ Δ0) ∧
  (∀ Hset : Finset (Fin m), Hset.card ≤ Ymax →
    (Finset.univ.filter (fun u : Fin N => 8 ≤ degIn M Hset u)).card ≤ Hset.card) ∧
  (∀ T : Finset (Fin N), tmin ≤ T.card → T.card ≤ tmax →
    ∑ i ∈ Finset.univ.filter (fun i : Fin m => C_big ≤ (boolSets M i ∩ T).card),
      (boolSets M i ∩ T).card ≤ C_big * T.card) ∧
  (∀ Y Z : Finset (Fin m), Disjoint Y Z → Y.card + Z.card ≤ Msum →
    (bipEdges M Y Z : ℝ) ≤ δ * (Y.card : ℝ) * (Z.card : ℝ) + K1 * ((Y.card : ℝ) + (Z.card : ℝ))) ∧
  (∀ Y Z : Finset (Fin m), Disjoint Y Z → 1 ≤ Y.card → Y.card ≤ Ymax →
    Zmin_mult * Y.card ≤ Z.card → Z.card ≤ Msum →
    (bipEdges M Y Z : ℝ) ≤ (C_asym : ℝ) * (Z.card : ℝ))

/-- Upper bound on the failure probability `P(¬ GoodSec5)` under `boolMatWeight p`. -/
theorem prob_not_GoodSec5_le
    {m N tmin tmax Mmax Δ0 C_big Ymax Zmin_mult C_asym Msum Kint : ℕ}
    (hm : 1 ≤ m) (hN : 1 ≤ N) (htmin1 : 1 ≤ tmin) (hΔ : 1 ≤ Δ0) (hCbig : 1 ≤ C_big)
    (hKint : 1 ≤ Kint)
    {p δ K1 η : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 < δ) (hK1 : 0 ≤ K1)
    (hη0 : 0 < η) (hη1 : η < 1)
    (hK1_ge : (Kint : ℝ) * (Δ0 : ℝ) ≤ K1)
    (hS_c1a : (m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * (Msum : ℝ) * p ≤ η)
    (hS_c1b : (N : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * (Msum : ℝ) * p ≤ η)
    (hS_base : (Msum : ℝ) ≤ Real.sqrt (Real.exp 1 * (N : ℝ) * ((Δ0 : ℝ) * (Kint : ℝ) / δ)))
    (hS_c2 : (m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) *
        Real.sqrt (Real.exp 1 * (N : ℝ) * ((Δ0 : ℝ) * (Kint : ℝ) / δ)) * p ≤ η)
    (hZmin1 : Δ0 * Δ0 ≤ Zmin_mult)
    (hZmin2 : 2 * Kint * Δ0 ≤ Zmin_mult)
    (hCasym : 1 + 14 * Kint ≤ C_asym)
    (hA_c1a : (m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * (Ymax : ℝ) * p ≤ η)
    (hA_c1b : ((m : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * (Msum : ℝ) * p ≤ η)
    (hA_base : (Msum : ℝ) ≤ Real.sqrt (Real.exp 1 * (N : ℝ)))
    (hA_c2a : (m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * Real.sqrt (Real.exp 1 * (N : ℝ)) * (Ymax : ℝ) * p ≤ η)
    (hA_c2b : (m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * Real.sqrt (Real.exp 1 * (N : ℝ)) * p ≤ η)
    (hgeom : (Δ0 : ℝ) ^ 2 * η ≤ 1 / 2)
    (hgeom2 : η ^ Kint ≤ 1 / 2) :
    open scoped Classical in
    ∑ M : Fin m → Fin N → Bool,
      (if ¬ GoodSec5 tmin tmax Mmax Δ0 C_big Ymax Zmin_mult C_asym Msum δ K1 M
        then boolMatWeight p M else 0) ≤
      (m : ℝ) * (N.choose Mmax : ℝ) * p ^ Mmax +
      (N : ℝ) * (m.choose Δ0 : ℝ) * p ^ Δ0 +
      (∑ h ∈ Finset.Icc 8 Ymax,
        (m.choose h : ℝ) * (N.choose (h + 1) : ℝ) * ((h.choose 8 : ℝ) * p ^ 8) ^ (h + 1)) +
      (∑ t ∈ Finset.Icc tmin tmax,
        (N.choose t : ℝ) * ∑ d ∈ Finset.Icc 1 t,
          (m.choose d : ℝ) * ((C_big * t).choose d : ℝ) *
            (Real.exp 1 * (t : ℝ) * p / (C_big : ℝ)) ^ (C_big * t)) +
      16 * (Δ0 : ℝ) ^ 2 * η * (η ^ Kint) ^ 2 +
      8 * (Δ0 : ℝ) ^ 2 * η * (η ^ Kint) ^ 2 := by
  classical
  let E0 (M : Fin m → Fin N → Bool) : Prop :=
    ∃ i : Fin m, Mmax ≤ (Finset.univ.filter (fun u : Fin N => M i u = true)).card
  let E1 (M : Fin m → Fin N → Bool) : Prop :=
    ∃ u : Fin N, Δ0 ≤ (Finset.univ.filter (fun i : Fin m => M i u = true)).card
  let E2 (M : Fin m → Fin N → Bool) : Prop :=
    ∃ Hset : Finset (Fin m), Hset.card ≤ Ymax ∧
      Hset.card < (Finset.univ.filter (fun u : Fin N => 8 ≤ degIn M Hset u)).card
  let E3 (M : Fin m → Fin N → Bool) : Prop :=
    ∃ t ∈ Finset.Icc tmin tmax,
      ∃ T : Finset (Fin N), T.card = t ∧
        C_big * t < ∑ i ∈ Finset.univ.filter (fun i : Fin m =>
          C_big ≤ (T.filter (fun u => M i u = true)).card),
          (T.filter (fun u => M i u = true)).card
  let E4 (M : Fin m → Fin N → Bool) : Prop :=
    (∀ u : Fin N, degIn M Finset.univ u ≤ Δ0) ∧
    ∃ Y Z : Finset (Fin m), Disjoint Y Z ∧ Y.card + Z.card ≤ Msum ∧
      δ * (Y.card : ℝ) * (Z.card : ℝ) + K1 * ((Y.card : ℝ) + (Z.card : ℝ)) < (bipEdges M Y Z : ℝ)
  let E5 (M : Fin m → Fin N → Bool) : Prop :=
    (∀ u : Fin N, degIn M Finset.univ u ≤ Δ0) ∧
    (∀ Hset : Finset (Fin m), Hset.card ≤ Ymax →
      (Finset.univ.filter (fun u : Fin N => 8 ≤ degIn M Hset u)).card ≤ Hset.card) ∧
    ∃ Y Z : Finset (Fin m), Disjoint Y Z ∧ 1 ≤ Y.card ∧ Y.card ≤ Ymax ∧
      Zmin_mult * Y.card ≤ Z.card ∧ Z.card ≤ Msum ∧
      C_asym * Z.card < bipEdges M Y Z
  have hcov : ∀ M : Fin m → Fin N → Bool,
      ¬ GoodSec5 tmin tmax Mmax Δ0 C_big Ymax Zmin_mult C_asym Msum δ K1 M →
      E0 M ∨ E1 M ∨ E2 M ∨ E3 M ∨ E4 M ∨ E5 M := by
    intro M hnot
    by_cases h0 : E0 M
    · exact Or.inl h0
    by_cases h1 : E1 M
    · exact Or.inr (Or.inl h1)
    by_cases h2 : E2 M
    · exact Or.inr (Or.inr (Or.inl h2))
    by_cases h3 : E3 M
    · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    have hP0 : ∀ i : Fin m, (boolSets M i).card ≤ Mmax := by
      intro i
      by_contra hgt
      exact h0 ⟨i, by unfold boolSets at hgt; omega⟩
    have hP1 : ∀ u : Fin N, degIn M Finset.univ u ≤ Δ0 := by
      intro u
      by_contra hgt
      exact h1 ⟨u, by unfold degIn at hgt; omega⟩
    have hP2 : ∀ Hset : Finset (Fin m), Hset.card ≤ Ymax →
        (Finset.univ.filter (fun u : Fin N => 8 ≤ degIn M Hset u)).card ≤ Hset.card := by
      intro Hset hH
      by_contra hgt
      exact h2 ⟨Hset, hH, by omega⟩
    have hP3 : ∀ T : Finset (Fin N), tmin ≤ T.card → T.card ≤ tmax →
        ∑ i ∈ Finset.univ.filter (fun i : Fin m => C_big ≤ (boolSets M i ∩ T).card),
          (boolSets M i ∩ T).card ≤ C_big * T.card := by
      intro T hlo hhi
      by_contra hgt
      have hfilt_eq : ∀ i : Fin m, boolSets M i ∩ T = T.filter (fun u => M i u = true) := by
        intro i; ext u; simp [boolSets, and_comm]
      simp_rw [hfilt_eq] at hgt
      exact h3 ⟨T.card, Finset.mem_Icc.mpr ⟨hlo, hhi⟩, T, rfl, by omega⟩
    by_cases h4 : E4 M
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
    have hP4 : ∀ Y Z : Finset (Fin m), Disjoint Y Z → Y.card + Z.card ≤ Msum →
        (bipEdges M Y Z : ℝ) ≤ δ * (Y.card : ℝ) * (Z.card : ℝ) + K1 * ((Y.card : ℝ) + (Z.card : ℝ)) := by
      intro Y Z hdisj hsum
      by_contra hgt
      exact h4 ⟨hP1, Y, Z, hdisj, hsum, lt_of_not_ge hgt⟩
    by_cases h5 : E5 M
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5))))
    have hP5 : ∀ Y Z : Finset (Fin m), Disjoint Y Z → 1 ≤ Y.card → Y.card ≤ Ymax →
        Zmin_mult * Y.card ≤ Z.card → Z.card ≤ Msum →
        (bipEdges M Y Z : ℝ) ≤ (C_asym : ℝ) * (Z.card : ℝ) := by
      intro Y Z hdisj hy1 hyM hZmin hZmax
      by_contra hgt
      have hlt_nat : C_asym * Z.card < bipEdges M Y Z := by
        have hlt_r : ((C_asym * Z.card : ℕ) : ℝ) < (bipEdges M Y Z : ℝ) := by
          push_cast; exact lt_of_not_ge hgt
        exact_mod_cast hlt_r
      exact h5 ⟨hP1, hP2, Y, Z, hdisj, hy1, hyM, hZmin, hZmax, hlt_nat⟩
    exact False.elim (hnot ⟨hP0, hP1, hP2, hP3, hP4, hP5⟩)
  have hsplit :
      ∑ M : Fin m → Fin N → Bool,
        (if ¬ GoodSec5 tmin tmax Mmax Δ0 C_big Ymax Zmin_mult C_asym Msum δ K1 M
          then boolMatWeight p M else 0) ≤
      (∑ M, if E0 M then boolMatWeight p M else 0) +
      (∑ M, if E1 M then boolMatWeight p M else 0) +
      (∑ M, if E2 M then boolMatWeight p M else 0) +
      (∑ M, if E3 M then boolMatWeight p M else 0) +
      (∑ M, if E4 M then boolMatWeight p M else 0) +
      (∑ M, if E5 M then boolMatWeight p M else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun M _ => ?_
    have hw : 0 ≤ boolMatWeight p M := boolMatWeight_nonneg hp0 hp1 M
    have h0 : 0 ≤ (if E0 M then boolMatWeight p M else 0) := by split_ifs <;> linarith
    have h1 : 0 ≤ (if E1 M then boolMatWeight p M else 0) := by split_ifs <;> linarith
    have h2 : 0 ≤ (if E2 M then boolMatWeight p M else 0) := by split_ifs <;> linarith
    have h3 : 0 ≤ (if E3 M then boolMatWeight p M else 0) := by split_ifs <;> linarith
    have h4 : 0 ≤ (if E4 M then boolMatWeight p M else 0) := by split_ifs <;> linarith
    have h5 : 0 ≤ (if E5 M then boolMatWeight p M else 0) := by split_ifs <;> linarith
    by_cases hbad : ¬ GoodSec5 tmin tmax Mmax Δ0 C_big Ymax Zmin_mult C_asym Msum δ K1 M
    · rw [ite_eq_left hbad]
      rcases hcov M hbad with h | h | h | h | h | h
      · rw [ite_eq_left h]; linarith
      · rw [ite_eq_left h]; linarith
      · rw [ite_eq_left h]; linarith
      · rw [ite_eq_left h]; linarith
      · rw [ite_eq_left h]; linarith
      · rw [ite_eq_left h]; linarith
    · rw [ite_eq_right hbad]
      linarith
  have hB0 := prob_max_set_size_bad_le (m := m) (N := N) hp0 hp1 Mmax
  have hB1 := prob_max_deg_bad_le (m := m) (N := N) hp0 hp1 Δ0
  have hB2 := prob_few_high_deg_bad_le (m := m) (N := N) hp0 hp1 Ymax
  have hB3 :
      ∑ M : Fin m → Fin N → Bool, (if E3 M then boolMatWeight p M else 0) ≤
      ∑ t ∈ Finset.Icc tmin tmax,
        (N.choose t : ℝ) * ∑ d ∈ Finset.Icc 1 t,
          (m.choose d : ℝ) * ((C_big * t).choose d : ℝ) *
            (Real.exp 1 * (t : ℝ) * p / (C_big : ℝ)) ^ (C_big * t) := by
    calc
      ∑ M : Fin m → Fin N → Bool, (if E3 M then boolMatWeight p M else 0)
        ≤ ∑ t ∈ Finset.Icc tmin tmax,
            ∑ M : Fin m → Fin N → Bool,
              (if ∃ T : Finset (Fin N), T.card = t ∧
                  C_big * t <
                    ∑ i ∈ Finset.univ.filter (fun i : Fin m =>
                      C_big ≤ (T.filter (fun u => M i u = true)).card),
                      (T.filter (fun u => M i u = true)).card
                then boolMatWeight p M else 0) :=
          sum_boolMatWeight_le_sum_of_exists hp0 hp1 (Finset.Icc tmin tmax) E3 _ (fun _ h => h)
      _ ≤ ∑ t ∈ Finset.Icc tmin tmax,
            (N.choose t : ℝ) * ∑ d ∈ Finset.Icc 1 t,
              (m.choose d : ℝ) * ((C_big * t).choose d : ℝ) *
                (Real.exp 1 * (t : ℝ) * p / (C_big : ℝ)) ^ (C_big * t) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have ht1 : 1 ≤ t := le_trans htmin1 (Finset.mem_Icc.mp ht).1
          exact prob_few_big_intersections_bad_le (m := m) (N := N) hp0 hp1 hCbig ht1
  have hB4 := prob_sparse_inter_bad_le (m := m) (N := N) (Δ0 := Δ0) (Msum := Msum) (Kint := Kint)
    hm hN hΔ hKint hp0 hp1 hδ hK1 hη0 hη1 hK1_ge hS_c1a hS_c1b hS_base hS_c2 hgeom hgeom2
  have hB5 := prob_asym_inter_bad_le (m := m) (N := N) (Δ0 := Δ0) (Ymax := Ymax)
    (Zmin_mult := Zmin_mult) (Zmax := Msum) (C_asym := C_asym) (Kint := Kint)
    hm hN hΔ hKint hp0 hp1 hη0 hη1 hZmin1 hZmin2 hCasym hA_c1a hA_c1b hA_base hA_c2a hA_c2b
    hgeom hgeom2
  linarith

private lemma exists_injOn_subset_of_le_card_image {n N k : ℕ}
    (φ : Fin n → Fin N) {S : Finset (Fin n)} (himg : k ≤ (S.image φ).card) :
    ∃ I₀ : Finset (Fin n), I₀ ⊆ S ∧ I₀.card = k ∧ Set.InjOn φ (I₀ : Set (Fin n)) := by
  classical
  rcases Finset.exists_subset_card_eq himg with ⟨U, hUsub, hUcard⟩
  let g : {u : Fin N // u ∈ U} → Fin n := fun u =>
    Classical.choose (Finset.mem_image.mp (hUsub u.2))
  have hg_mem : ∀ u : {u : Fin N // u ∈ U}, g u ∈ S := fun u =>
    (Classical.choose_spec (Finset.mem_image.mp (hUsub u.2))).1
  have hg_eq : ∀ u : {u : Fin N // u ∈ U}, φ (g u) = u.1 := fun u =>
    (Classical.choose_spec (Finset.mem_image.mp (hUsub u.2))).2
  have hg_inj : Function.Injective g := by
    intro u1 u2 hEq
    exact Subtype.ext ((hg_eq u1).symm.trans ((congrArg φ hEq).trans (hg_eq u2)))
  refine ⟨U.attach.image g, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
    exact hg_mem u
  · rw [Finset.card_image_of_injective _ hg_inj, Finset.card_attach, hUcard]
  · intro x hx y hy hφ
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨u1, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨u2, _, rfl⟩
    have hu : u1 = u2 := Subtype.ext ((hg_eq u1).symm.trans (hφ.trans (hg_eq u2)))
    rw [hu]

/-- Abstract finite-$n$ existence theorem: under the good-maps hypotheses, Section 5
pseudorandomness hypotheses, Lemma 3.5 bounds, and triangle-free union bound, there exists
a $K_4$-free graph `G` on `Fin n` with no induced triangle-free subgraph of size `≥ 4 * k`. -/
theorem exists_msvGraph_small_triFree
    {n N m r k tmin tmax Mmax Δ0 C_big Ymax Zmin_mult C_asym Msum Kint : ℕ}
    (hr : 1 ≤ r) (hN : 1 ≤ N) (hk2 : 2 ≤ k) (hkN : k ≤ N) (hm12 : 12 ≤ m)
    (htmin1 : 1 ≤ tmin) (hMmax : 1 ≤ Mmax) (hΔ : 1 ≤ Δ0) (hCbig : 1 ≤ C_big)
    (hYmax : 1 ≤ Ymax) (hKint : 1 ≤ Kint)
    {p q β c5 δ K1 η : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hβ : 0 ≤ β) (hc5 : 0 ≤ c5) (hδ : 0 < δ) (hK1 : 0 ≤ K1)
    (hη0 : 0 < η) (hη1 : η < 1)
    -- Good-maps hypotheses
    (hn_map : Real.exp 1 * n ≤ 3 * r * N)
    (hbucket : (N : ℝ) * (1 / 2 : ℝ) ^ (6 * r) < 1 / 4)
    (hproj : (n.choose (4 * k) : ℝ) * ((N.choose k : ℝ) * ((k : ℝ) / N) ^ (4 * k)) ^ 2 < 1 / 2)
    -- Lemma 3.5 & Lemma 5.1 hypotheses
    (htmin : 2 * (tmin : ℝ) ≤ (k : ℝ) / (6 * (r : ℝ)))
    (htmax : 3 * ((k : ℝ) / (6 * (r : ℝ))) / 2 ≤ (tmax : ℝ))
    (hMsum_ge : 2 * Δ0 * tmax ≤ Msum)
    (hL51_le : ∀ t : ℕ, tmin ≤ t → t ≤ tmax →
      (C_big : ℝ) * (Mmax : ℝ) * (t : ℝ) + (C_big : ℝ) * (Δ0 : ℝ) * (t : ℝ) +
      (C_big : ℝ) ^ 2 * (4 * δ * ((Δ0 : ℝ) * (t : ℝ)) ^ 2 + 4 * K1 * (Δ0 : ℝ) * (t : ℝ)) +
      2 * (C_big : ℝ) * (4 * (Mmax : ℝ) * ((C_asym : ℝ) * (Δ0 : ℝ) * (t : ℝ) + (Zmin_mult : ℝ) * (Ymax : ℝ) ^ 2) +
        δ * ((Δ0 : ℝ) * (t : ℝ)) * (2 * (C_big : ℝ) * (t : ℝ)) +
        K1 * (4 * (C_big : ℝ) * (Δ0 : ℝ) * (t : ℝ) ^ 2 / (Ymax : ℝ) + 2 * (C_big : ℝ) * (t : ℝ))) +
      16 * δ * (C_big : ℝ) ^ 2 * (t : ℝ) ^ 2 +
      64 * K1 * (C_big : ℝ) * (Mmax : ℝ) * (t : ℝ) ≤ c5 * (t : ℝ) ^ 2)
    (hL35_le : 2 * ((6 * (r : ℝ)) * (k : ℝ) + c5 * (k : ℝ) ^ 2 +
      (c5 + 10) * (6 * (r : ℝ)) * (k : ℝ)) ≤ β * (k : ℝ) ^ 2)
    -- Section 5 probabilistic hypotheses
    (hK1_ge : (Kint : ℝ) * (Δ0 : ℝ) ≤ K1)
    (hS_c1a : (m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * (Msum : ℝ) * p ≤ η)
    (hS_c1b : (N : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * (Msum : ℝ) * p ≤ η)
    (hS_base : (Msum : ℝ) ≤ Real.sqrt (Real.exp 1 * (N : ℝ) * ((Δ0 : ℝ) * (Kint : ℝ) / δ)))
    (hS_c2 : (m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) *
        Real.sqrt (Real.exp 1 * (N : ℝ) * ((Δ0 : ℝ) * (Kint : ℝ) / δ)) * p ≤ η)
    (hZmin1 : Δ0 * Δ0 ≤ Zmin_mult)
    (hZmin2 : 2 * Kint * Δ0 ≤ Zmin_mult)
    (hCasym : 1 + 14 * Kint ≤ C_asym)
    (hA_c1a : (m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * (Ymax : ℝ) * p ≤ η)
    (hA_c1b : ((m : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * (Msum : ℝ) * p ≤ η)
    (hA_base : (Msum : ℝ) ≤ Real.sqrt (Real.exp 1 * (N : ℝ)))
    (hA_c2a : (m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * Real.sqrt (Real.exp 1 * (N : ℝ)) * (Ymax : ℝ) * p ≤ η)
    (hA_c2b : (m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * Real.sqrt (Real.exp 1 * (N : ℝ)) * p ≤ η)
    (hgeom : (Δ0 : ℝ) ^ 2 * η ≤ 1 / 2)
    (hgeom2 : η ^ Kint ≤ 1 / 2)
    -- Section 5 total probability < 1/4
    (hSec5_lt :
      (m : ℝ) * (N.choose Mmax : ℝ) * p ^ Mmax +
      (N : ℝ) * (m.choose Δ0 : ℝ) * p ^ Δ0 +
      (∑ h ∈ Finset.Icc 8 Ymax,
        (m.choose h : ℝ) * (N.choose (h + 1) : ℝ) * ((h.choose 8 : ℝ) * p ^ 8) ^ (h + 1)) +
      (∑ t ∈ Finset.Icc tmin tmax,
        (N.choose t : ℝ) * ∑ d ∈ Finset.Icc 1 t,
          (m.choose d : ℝ) * ((C_big * t).choose d : ℝ) *
            (Real.exp 1 * (t : ℝ) * p / (C_big : ℝ)) ^ (C_big * t)) +
      16 * (Δ0 : ℝ) ^ 2 * η * (η ^ Kint) ^ 2 +
      8 * (Δ0 : ℝ) ^ 2 * η * (η ^ Kint) ^ 2 < 1 / 4)
    -- IndSetCalc hypotheses
    (hmiss : 3 * (1 - p / 3) ^ k ≤ q)
    (hq_exp : 4 * q ≤ Real.exp (-2))
    (hInd_lt :
      2 * (n.choose k : ℝ) *
        (Real.exp (-(m : ℝ)) +
          12 * (Real.exp 1 * (m : ℝ) / ((m / 12 : ℕ) : ℝ) * (6 * β)) ^ (m / 12)) < 1 / 2) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧
      ∀ S : Finset (Fin n), G.CliqueFreeOn (S : Set (Fin n)) 3 → S.card < 4 * k := by
  classical
  -- Step 1: Pick deterministic good maps φA, φB
  obtain ⟨φA, φB, hfibA, hfibB, hprojAB⟩ :=
    exists_good_maps hr hN hkN hn_map hbucket hproj
  let CMat := Fin m → Fin N → Option (Fin 3)
  let Ω := CMat × CMat
  let w : Ω → ℝ := fun ω => matWeight p ω.1 * matWeight p ω.2
  have hsumC : ∑ c : CMat, matWeight p c = 1 := sum_matWeight p m N
  have hw_nn : ∀ ω : Ω, 0 ≤ w ω := fun ω =>
    mul_nonneg (matWeight_nonneg hp0 hp1 ω.1) (matWeight_nonneg hp0 hp1 ω.2)
  have hw_sum : ∑ ω : Ω, w ω = 1 := by
    rw [Fintype.sum_prod_type]
    dsimp only [w]
    simp_rw [← Finset.mul_sum, hsumC, mul_one]
    exact hsumC
  let GS := GoodSec5 (m := m) (N := N) tmin tmax Mmax Δ0 C_big Ymax Zmin_mult C_asym Msum δ K1
  -- Step 2: Deterministic deduction: GS (toBool c) implies the uniform closedOffDiag bound
  have hGS_unif : ∀ c : CMat, GS (toBool c) →
      ∀ T : Finset (Fin N), tmin ≤ T.card → T.card ≤ tmax →
        ((closedOffDiag (activeSets c) T).card : ℝ) ≤ c5 * (T.card : ℝ) ^ 2 := by
    intro c hG T hlo hhi
    rw [activeSets_eq_boolSets_toBool]
    have hMsum_T : 2 * Δ0 * T.card ≤ Msum :=
      le_trans (Nat.mul_le_mul_left (2 * Δ0) hhi) hMsum_ge
    have h51 := card_closedOffDiag_le_of_good hMmax hCbig hYmax hδ.le hK1
      (toBool c) T hG.1 hG.2.1 (hG.2.2.2.1 T hlo hhi) hG.2.2.2.2.1 hG.2.2.2.2.2 hMsum_T
    exact h51.trans (hL51_le T.card hlo hhi)
  -- Step 3: If both cA and cB satisfy GS, then any k-set I₀ has ≤ β k² total closed pairs
  have hGS_closed : ∀ (cA cB : CMat), GS (toBool cA) → GS (toBool cB) →
      ∀ I₀ : Finset (Fin n), I₀.card = k →
        ((closedOffDiag (pullSets φA (activeSets cA)) I₀ ∪
          closedOffDiag (pullSets φB (activeSets cB)) I₀).card : ℝ) ≤ β * (k : ℝ) ^ 2 := by
    intro cA cB hGA hGB I₀ hI₀
    have hk1 : 1 ≤ k := by omega
    have hA := card_closedOffDiag_pullback_le_of_uniform_bound hr hk1 hc5 htmin htmax
      φA (activeSets cA) hfibA (hGS_unif cA hGA) I₀ hI₀
    have hB := card_closedOffDiag_pullback_le_of_uniform_bound hr hk1 hc5 htmin htmax
      φB (activeSets cB) hfibB (hGS_unif cB hGB) I₀ hI₀
    have hun : ((closedOffDiag (pullSets φA (activeSets cA)) I₀ ∪
        closedOffDiag (pullSets φB (activeSets cB)) I₀).card : ℝ) ≤
        ((closedOffDiag (pullSets φA (activeSets cA)) I₀).card : ℝ) +
        ((closedOffDiag (pullSets φB (activeSets cB)) I₀).card : ℝ) := by
      have hnat := card_closedOffDiag_union_le
        (pullSets φA (activeSets cA)) (pullSets φB (activeSets cB)) I₀
      exact_mod_cast hnat
    linarith
  -- Step 4: Define the target good property and bad sub-events on Ω
  let P : Ω → Prop := fun ω =>
    ∀ S : Finset (Fin n), (msvGraph φA φB ω.1 ω.2).CliqueFreeOn (S : Set (Fin n)) 3 → S.card < 4 * k
  let BadA (I₀ : Finset (Fin n)) (ω : Ω) : Prop :=
    (msvGraph φA φB ω.1 ω.2).CliqueFreeOn (I₀ : Set (Fin n)) 3 ∧
    ((closedOffDiag (pullSets φA (activeSets ω.1)) I₀ ∪
      closedOffDiag (pullSets φB (activeSets ω.2)) I₀).card : ℝ) ≤ β * (k : ℝ) ^ 2
  let BadB (I₀ : Finset (Fin n)) (ω : Ω) : Prop :=
    (msvGraph φB φA ω.2 ω.1).CliqueFreeOn (I₀ : Set (Fin n)) 3 ∧
    ((closedOffDiag (pullSets φB (activeSets ω.2)) I₀ ∪
      closedOffDiag (pullSets φA (activeSets ω.1)) I₀).card : ℝ) ≤ β * (k : ℝ) ^ 2
  let IA : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun I₀ => Set.InjOn φA (I₀ : Set (Fin n)))
  let IB : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun I₀ => Set.InjOn φB (I₀ : Set (Fin n)))
  have hcov : ∀ ω : Ω, ¬ P ω →
      ¬ GS (toBool ω.1) ∨ ¬ GS (toBool ω.2) ∨
      (∃ I₀ ∈ IA, BadA I₀ ω) ∨ (∃ I₀ ∈ IB, BadB I₀ ω) := by
    intro ω hnot
    by_cases hGA : GS (toBool ω.1)
    · by_cases hGB : GS (toBool ω.2)
      · unfold P at hnot
        push Not at hnot
        rcases hnot with ⟨S, hScf, hScard⟩
        rcases hprojAB S hScard with himgA | himgB
        · rcases exists_injOn_subset_of_le_card_image φA himgA with ⟨I₀, hI₀S, hI₀c, hI₀inj⟩
          refine Or.inr (Or.inr (Or.inl ⟨I₀, ?_, ?_, hGS_closed ω.1 ω.2 hGA hGB I₀ hI₀c⟩))
          · exact Finset.mem_filter.mpr
              ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI₀c⟩, hI₀inj⟩
          · intro T hTI₀
            exact hScf (hTI₀.trans (Finset.coe_subset.mpr hI₀S))
        · rcases exists_injOn_subset_of_le_card_image φB himgB with ⟨I₀, hI₀S, hI₀c, hI₀inj⟩
          refine Or.inr (Or.inr (Or.inr ⟨I₀, ?_, ?_, ?_⟩))
          · exact Finset.mem_filter.mpr
              ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI₀c⟩, hI₀inj⟩
          · rw [msvGraph_swap]
            intro T hTI₀
            exact hScf (hTI₀.trans (Finset.coe_subset.mpr hI₀S))
          · rw [Finset.union_comm]
            exact hGS_closed ω.1 ω.2 hGA hGB I₀ hI₀c
      · exact Or.inr (Or.inl hGB)
    · exact Or.inl hGA
  -- Step 5: Bound each of the 4 bad event probabilities
  have hm1 : 1 ≤ m := by omega
  have hSec5_prob :
      ∑ c : CMat, (if ¬ GS (toBool c) then matWeight p c else 0) < 1 / 4 := by
    have hpush :
        (∑ c : CMat, (if ¬ GS (toBool c) then matWeight p c else 0)) =
        ∑ M : Fin m → Fin N → Bool, (if ¬ GS M then boolMatWeight p M else 0) :=
      sum_matWeight_ite_toBool p (fun M => ¬ GS M)
    rw [hpush]
    exact lt_of_le_of_lt
      (prob_not_GoodSec5_le hm1 hN htmin1 hΔ hCbig hKint hp0 hp1 hδ hK1 hη0 hη1
        hK1_ge hS_c1a hS_c1b hS_base hS_c2 hZmin1 hZmin2 hCasym
        hA_c1a hA_c1b hA_base hA_c2a hA_c2b hgeom hgeom2)
      hSec5_lt
  have hBadGS_A :
      ∑ ω : Ω, (if ¬ GS (toBool ω.1) then w ω else 0) < 1 / 4 := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ cA : CMat,
        ∑ cB : CMat, (if ¬ GS (toBool cA) then matWeight p cA * matWeight p cB else 0) =
        (if ¬ GS (toBool cA) then matWeight p cA else 0) := by
      intro cA
      by_cases h : ¬ GS (toBool cA)
      · simp_rw [ite_eq_left h]
        rw [← Finset.mul_sum, hsumC, mul_one]
      · simp [h]
    dsimp only [w]
    simp_rw [hinner]
    exact hSec5_prob
  have hBadGS_B :
      ∑ ω : Ω, (if ¬ GS (toBool ω.2) then w ω else 0) < 1 / 4 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : ∀ cB : CMat,
        ∑ cA : CMat, (if ¬ GS (toBool cB) then matWeight p cA * matWeight p cB else 0) =
        (if ¬ GS (toBool cB) then matWeight p cB else 0) := by
      intro cB
      by_cases h : ¬ GS (toBool cB)
      · simp_rw [ite_eq_left h]
        rw [← Finset.sum_mul, hsumC, one_mul]
      · simp [h]
    dsimp only [w]
    simp_rw [hinner]
    exact hSec5_prob
  set B_ind : ℝ := Real.exp (-(m : ℝ)) +
    12 * (Real.exp 1 * (m : ℝ) / ((m / 12 : ℕ) : ℝ) * (6 * β)) ^ (m / 12)
  have hB_ind_nn : 0 ≤ B_ind :=
    add_nonneg (Real.exp_pos _).le
      (mul_nonneg (by norm_num)
        (pow_nonneg
          (mul_nonneg
            (div_nonneg (mul_nonneg (Real.exp_pos 1).le (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
            (mul_nonneg (by norm_num) hβ))
          _))
  have hBadA_le :
      ∑ ω : Ω, (if ∃ I₀ ∈ IA, BadA I₀ ω then w ω else 0) ≤ (n.choose k : ℝ) * B_ind := by
    have h1 :
        ∑ ω : Ω, (if ∃ I₀ ∈ IA, BadA I₀ ω then w ω else 0) ≤
        ∑ I₀ ∈ IA, ∑ ω : Ω, (if BadA I₀ ω then w ω else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun ω _ => ?_
      by_cases h : ∃ I₀ ∈ IA, BadA I₀ ω
      · rw [ite_eq_left h]
        rcases h with ⟨I₀, hI₀, hBad⟩
        calc
          w ω = (if BadA I₀ ω then w ω else 0) := (ite_eq_left hBad).symm
          _ ≤ ∑ J ∈ IA, (if BadA J ω then w ω else 0) :=
            Finset.single_le_sum (f := fun J => if BadA J ω then w ω else 0)
              (fun J _ => by split_ifs; exact hw_nn ω; exact le_rfl) hI₀
      · rw [ite_eq_right h]
        exact Finset.sum_nonneg fun J _ => by split_ifs; exact hw_nn ω; exact le_rfl
    have h2 : ∀ I₀ ∈ IA, ∑ ω : Ω, (if BadA I₀ ω then w ω else 0) ≤ B_ind := by
      intro I₀ hI₀
      have hI₀c : I₀.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI₀).1).2
      have hI₀inj : Set.InjOn φA (I₀ : Set (Fin n)) := (Finset.mem_filter.mp hI₀).2
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      calc
        ∑ cB : CMat, ∑ cA : CMat, (if BadA I₀ (cA, cB) then matWeight p cA * matWeight p cB else 0)
          = ∑ cB : CMat, (∑ cA : CMat, (if BadA I₀ (cA, cB) then matWeight p cA else 0)) *
              matWeight p cB := by
            refine Finset.sum_congr rfl fun cB _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun cA _ => by split_ifs <;> ring
        _ ≤ ∑ cB : CMat, B_ind * matWeight p cB := by
            refine Finset.sum_le_sum fun cB _ => mul_le_mul_of_nonneg_right ?_
              (matWeight_nonneg hp0 hp1 cB)
            exact prob_closed_and_triangleFree_le hk2 hm12 hp0 hp1 hq0 hq1 hβ
              φA φB cB I₀ hI₀c hI₀inj hmiss hq_exp
        _ = B_ind := by rw [← Finset.mul_sum, hsumC, mul_one]
    have hcardIA : (IA.card : ℝ) ≤ (n.choose k : ℝ) := by
      have hnat : IA.card ≤ ((Finset.univ : Finset (Fin n)).powersetCard k).card :=
        Finset.card_filter_le _ _
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hnat
      exact_mod_cast hnat
    calc
      ∑ ω : Ω, (if ∃ I₀ ∈ IA, BadA I₀ ω then w ω else 0)
        ≤ ∑ I₀ ∈ IA, ∑ ω : Ω, (if BadA I₀ ω then w ω else 0) := h1
      _ ≤ ∑ _I₀ ∈ IA, B_ind := Finset.sum_le_sum h2
      _ = (IA.card : ℝ) * B_ind := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n.choose k : ℝ) * B_ind := mul_le_mul_of_nonneg_right hcardIA hB_ind_nn
  have hBadB_le :
      ∑ ω : Ω, (if ∃ I₀ ∈ IB, BadB I₀ ω then w ω else 0) ≤ (n.choose k : ℝ) * B_ind := by
    have h1 :
        ∑ ω : Ω, (if ∃ I₀ ∈ IB, BadB I₀ ω then w ω else 0) ≤
        ∑ I₀ ∈ IB, ∑ ω : Ω, (if BadB I₀ ω then w ω else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun ω _ => ?_
      by_cases h : ∃ I₀ ∈ IB, BadB I₀ ω
      · rw [ite_eq_left h]
        rcases h with ⟨I₀, hI₀, hBad⟩
        calc
          w ω = (if BadB I₀ ω then w ω else 0) := (ite_eq_left hBad).symm
          _ ≤ ∑ J ∈ IB, (if BadB J ω then w ω else 0) :=
            Finset.single_le_sum (f := fun J => if BadB J ω then w ω else 0)
              (fun J _ => by split_ifs; exact hw_nn ω; exact le_rfl) hI₀
      · rw [ite_eq_right h]
        exact Finset.sum_nonneg fun J _ => by split_ifs; exact hw_nn ω; exact le_rfl
    have h2 : ∀ I₀ ∈ IB, ∑ ω : Ω, (if BadB I₀ ω then w ω else 0) ≤ B_ind := by
      intro I₀ hI₀
      have hI₀c : I₀.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI₀).1).2
      have hI₀inj : Set.InjOn φB (I₀ : Set (Fin n)) := (Finset.mem_filter.mp hI₀).2
      rw [Fintype.sum_prod_type]
      calc
        ∑ cA : CMat, ∑ cB : CMat, (if BadB I₀ (cA, cB) then matWeight p cA * matWeight p cB else 0)
          = ∑ cA : CMat, matWeight p cA *
              (∑ cB : CMat, (if BadB I₀ (cA, cB) then matWeight p cB else 0)) := by
            refine Finset.sum_congr rfl fun cA _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun cB _ => by split_ifs <;> ring
        _ ≤ ∑ cA : CMat, matWeight p cA * B_ind := by
            refine Finset.sum_le_sum fun cA _ => mul_le_mul_of_nonneg_left ?_
              (matWeight_nonneg hp0 hp1 cA)
            exact prob_closed_and_triangleFree_le hk2 hm12 hp0 hp1 hq0 hq1 hβ
              φB φA cA I₀ hI₀c hI₀inj hmiss hq_exp
        _ = B_ind := by rw [← Finset.sum_mul, hsumC, one_mul]
    have hcardIB : (IB.card : ℝ) ≤ (n.choose k : ℝ) := by
      have hnat : IB.card ≤ ((Finset.univ : Finset (Fin n)).powersetCard k).card :=
        Finset.card_filter_le _ _
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hnat
      exact_mod_cast hnat
    calc
      ∑ ω : Ω, (if ∃ I₀ ∈ IB, BadB I₀ ω then w ω else 0)
        ≤ ∑ I₀ ∈ IB, ∑ ω : Ω, (if BadB I₀ ω then w ω else 0) := h1
      _ ≤ ∑ _I₀ ∈ IB, B_ind := Finset.sum_le_sum h2
      _ = (IB.card : ℝ) * B_ind := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n.choose k : ℝ) * B_ind := mul_le_mul_of_nonneg_right hcardIB hB_ind_nn
  -- Step 6: Combine union bound and extract a good (cA, cB)
  have hlt : ∑ ω ∈ Finset.univ.filter (fun ω : Ω => ¬ P ω), w ω < 1 := by
    rw [Finset.sum_filter]
    have hpt :
        ∑ ω : Ω, (if ¬ P ω then w ω else 0) ≤
        (∑ ω : Ω, if ¬ GS (toBool ω.1) then w ω else 0) +
        (∑ ω : Ω, if ¬ GS (toBool ω.2) then w ω else 0) +
        (∑ ω : Ω, if ∃ I₀ ∈ IA, BadA I₀ ω then w ω else 0) +
        (∑ ω : Ω, if ∃ I₀ ∈ IB, BadB I₀ ω then w ω else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ω _ => ?_
      have hnn := hw_nn ω
      have h0 : 0 ≤ (if ¬ GS (toBool ω.1) then w ω else 0) := by split_ifs <;> linarith
      have h1 : 0 ≤ (if ¬ GS (toBool ω.2) then w ω else 0) := by split_ifs <;> linarith
      have h2 : 0 ≤ (if ∃ I₀ ∈ IA, BadA I₀ ω then w ω else 0) := by split_ifs <;> linarith
      have h3 : 0 ≤ (if ∃ I₀ ∈ IB, BadB I₀ ω then w ω else 0) := by split_ifs <;> linarith
      by_cases hnot : ¬ P ω
      · rw [ite_eq_left hnot]
        rcases hcov ω hnot with h | h | h | h
        · rw [ite_eq_left h]; linarith
        · rw [ite_eq_left h]; linarith
        · rw [ite_eq_left h]; linarith
        · rw [ite_eq_left h]; linarith
      · rw [ite_eq_right hnot]
        linarith
    linarith
  obtain ⟨⟨cA, cB⟩, hGood⟩ := exists_of_weighted_prob_lt_one w hw_nn hw_sum P hlt
  exact ⟨msvGraph φA φB cA cB, msvGraph_cliqueFree_four φA φB cA cB, hGood⟩

/-! ### Part 5: Asymptotic Parameter Instantiation (`erdos_620_upper`) -/

private lemma ev_log_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, Real.log (n : ℝ) ≤ (n : ℝ) ^ ε := by
  have h1 : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ x ^ ε := by
    have ho := (isLittleO_log_rpow_atTop hε).bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [ho, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hrpow0 : 0 ≤ x ^ ε := Real.rpow_nonneg (by linarith) ε
    rw [Real.norm_of_nonneg hlog0, Real.norm_of_nonneg hrpow0, one_mul] at hx
    exact hx
  exact tendsto_natCast_atTop_atTop.eventually h1

private lemma ev_const_le_rpow (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, C ≤ (n : ℝ) ^ ε :=
  tendsto_natCast_atTop_atTop.eventually ((tendsto_rpow_atTop hε).eventually_ge_atTop C)

private lemma ev_const_le_log (C : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, C ≤ Real.log (n : ℝ) :=
  tendsto_natCast_atTop_atTop.eventually (Real.tendsto_log_atTop.eventually_ge_atTop C)

private lemma half_le_exp_neg_half : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
  have he4 : Real.exp 1 ≤ 4 := le_trans (le_of_lt Real.exp_one_lt_d9) (by norm_num)
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]; norm_num
  have hle2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos _) hle2

private lemma pow_half_le_inv_sq_of_four_log_le {x : ℝ} {k : ℕ}
    (hx : 1 ≤ x) (hk : 4 * Real.log x ≤ (k : ℝ)) :
    (1 / 2 : ℝ) ^ k ≤ 1 / x ^ 2 := by
  have hx0 : 0 < x := by linarith
  calc
    (1 / 2 : ℝ) ^ k ≤ (Real.exp (-(1 / 2 : ℝ))) ^ k :=
      pow_le_pow_left₀ (by norm_num) half_le_exp_neg_half k
    _ = Real.exp (-(k : ℝ) / 2) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-(Real.log x * (2 : ℕ))) :=
      Real.exp_le_exp.mpr (by push_cast; linarith)
    _ = 1 / x ^ 2 := by
      rw [Real.exp_neg, Real.exp_mul, Real.exp_log hx0, Real.rpow_natCast, one_div]

private lemma choose_le_two_pow_real (n k : ℕ) : (n.choose k : ℝ) ≤ (2 : ℝ) ^ n := by
  have hnat : n.choose k ≤ 2 ^ n := by
    calc
      n.choose k ≤ ∑ j ∈ Finset.range (n + 1), n.choose j := by
        by_cases hkn : k ≤ n
        · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))
        · rw [Nat.choose_eq_zero_of_lt (by omega)]
          exact Nat.zero_le _
      _ = 2 ^ n := Nat.sum_range_choose n
  exact_mod_cast hnat

private lemma choose_le_pow_nat_real (n k : ℕ) : (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by
  have hnat : n.choose k ≤ n ^ k := by
    have h1 : k.factorial * n.choose k ≤ n ^ k := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n k
    exact le_trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)) h1
  exact_mod_cast hnat

private lemma rpow_le_of_le_exp {x a b : ℝ} (hx : 1 ≤ x) (hab : a ≤ b) :
    x ^ a ≤ x ^ b :=
  Real.rpow_le_rpow_of_exponent_le hx hab

private noncomputable def CpV : ℝ := (2 : ℝ) ^ (-40 : ℤ)
private noncomputable def CkV : ℝ := (2 : ℝ) ^ (45 : ℕ)
private noncomputable def CmV : ℝ := (2 : ℝ) ^ (51 : ℕ)
private noncomputable def βV : ℝ := (2 : ℝ) ^ (-14 : ℤ)
private noncomputable def c5V : ℝ := βV / 4
private noncomputable def qV : ℝ := Real.exp (-2) / 4
private def CbigV : ℕ := 1024
private def KintV : ℕ := 128
private def CasymV : ℕ := 1 + 14 * KintV

private noncomputable def rV (n : ℕ) : ℕ := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 8))
private noncomputable def NV (n : ℕ) : ℕ := n / rV n
private noncomputable def kV (n : ℕ) : ℕ :=
  Nat.floor (CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
private noncomputable def mV (n : ℕ) : ℕ :=
  Nat.floor (CmV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2))
private noncomputable def pV (n : ℕ) : ℝ := CpV / Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
private noncomputable def tminV (n : ℕ) : ℕ := Nat.floor ((kV n : ℝ) / (12 * (rV n : ℝ)))
private noncomputable def tmaxV (n : ℕ) : ℕ := Nat.ceil ((kV n : ℝ) / (3 * (rV n : ℝ)))
private noncomputable def MmaxV (n : ℕ) : ℕ := Nat.ceil (6 * (NV n : ℝ) * pV n)
private noncomputable def Δ0V (n : ℕ) : ℕ := Nat.ceil ((2 : ℝ) ^ (14 : ℕ) * Real.log (n : ℝ))
private noncomputable def K1V (n : ℕ) : ℝ := (KintV : ℝ) * (Δ0V n : ℝ)
private noncomputable def δV (n : ℕ) : ℝ := (n : ℝ) ^ (-(1 : ℝ) / 64)
private noncomputable def YmaxV (n : ℕ) : ℕ := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 64))
private noncomputable def ZminV (n : ℕ) : ℕ := Δ0V n * Δ0V n + 2 * KintV * Δ0V n
private noncomputable def MsumV (n : ℕ) : ℕ := 2 * Δ0V n * tmaxV n

private structure AsympBase (n : ℕ) : Prop where
  hn2 : (2 : ℝ) ≤ (n : ℝ)
  hlog_ge : (2 : ℝ) ^ (80 : ℕ) ≤ Real.log (n : ℝ)
  hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2048)
  hC_le : (2 : ℝ) ^ (80 : ℕ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2048)

private structure CoreBounds1 (n : ℕ) : Prop where
  hx1 : (1 : ℝ) ≤ (n : ℝ)
  hxpos : (0 : ℝ) < (n : ℝ)
  hL1 : (1 : ℝ) ≤ Real.log (n : ℝ)
  hLpos : (0 : ℝ) < Real.log (n : ℝ)
  hsqrt_xL : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) =
    (n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)
  hLhalf_ge1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)
  hLhalf_le : (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 4096)
  hL32_le : (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) ≤ (n : ℝ) ^ ((2 : ℝ) / 2048)
  hsmall_inv : (n : ℝ) ^ (-(1 : ℝ) / 2048) ≤ (2 : ℝ) ^ (-80 : ℤ)
  hr_le : (rV n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 8)
  hr_ge : (n : ℝ) ^ ((1 : ℝ) / 8) / 2 ≤ (rV n : ℝ)
  hr1 : 1 ≤ rV n
  hrpos : (0 : ℝ) < (rV n : ℝ)
  hrN_ge : (n : ℝ) - (rV n : ℝ) ≤ (rV n : ℝ) * (NV n : ℝ)
  hN_le_div : (NV n : ℝ) ≤ (n : ℝ) / (rV n : ℝ)
  hN_le : (NV n : ℝ) ≤ 2 * (n : ℝ) ^ ((7 : ℝ) / 8)
  hN_le_rpow : (NV n : ℝ) ≤ (n : ℝ) ^ ((7 : ℝ) / 8 + 1 / 2048)
  hN_ge : (n : ℝ) ^ ((7 : ℝ) / 8) / 2 ≤ (NV n : ℝ)
  hN_ge_rpow : (n : ℝ) ^ ((7 : ℝ) / 8 - 1 / 2048) ≤ (NV n : ℝ)
  hN1 : 1 ≤ NV n
  hN_le_x : (NV n : ℝ) ≤ (n : ℝ)
  hk_le : (kV n : ℝ) ≤ CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
  hk_ge_31 : (31 : ℝ) / 32 * (CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ≤ (kV n : ℝ)
  hk_ge_half : (1 / 2 : ℝ) * (CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ≤ (kV n : ℝ)
  hk2 : 2 ≤ kV n
  hk_le_rpow : (kV n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + 2 / 2048)
  hkN : kV n ≤ NV n
  hm_le : (mV n : ℝ) ≤ CmV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2)
  hm_ge : (1 / 2 : ℝ) * (CmV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2)) ≤ (mV n : ℝ)
  hm24 : 24 ≤ mV n
  hm12 : 12 ≤ mV n
  hm_le_rpow : (mV n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + 3 / 2048)
  hm_le_x : (mV n : ℝ) ≤ (n : ℝ)
  hm_ge_32kL : 32 * (kV n : ℝ) * Real.log (n : ℝ) ≤ (mV n : ℝ)
  hp0 : 0 ≤ pV n
  hp1 : pV n ≤ 1
  hp_le_rpow : pV n ≤ (n : ℝ) ^ (-(1 : ℝ) / 2)
  hpk_ge : 30 ≤ pV n * (kV n : ℝ)
  hmp_le : (mV n : ℝ) * pV n ≤ 2048 * Real.log (n : ℝ)

private structure CoreBounds2 (n : ℕ) : Prop where
  hNp_ge : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (NV n : ℝ) * pV n
  hNp_ge1 : (1 : ℝ) ≤ (NV n : ℝ) * pV n
  hMmax_ge : 6 * (NV n : ℝ) * pV n ≤ (MmaxV n : ℝ)
  hMmax_le : (MmaxV n : ℝ) ≤ 7 * (NV n : ℝ) * pV n
  hMmax1 : 1 ≤ MmaxV n
  hMmax_le_x38 : (MmaxV n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 8)
  hΔ0_ge : (2 : ℝ) ^ (14 : ℕ) * Real.log (n : ℝ) ≤ (Δ0V n : ℝ)
  hΔ0_le : (Δ0V n : ℝ) ≤ (2 : ℝ) ^ (15 : ℕ) * Real.log (n : ℝ)
  hΔ0_1 : 1 ≤ Δ0V n
  hΔ0_rpow : (Δ0V n : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 2048)
  hK1_nn : 0 ≤ K1V n
  hK1_rpow : K1V n ≤ (n : ℝ) ^ ((3 : ℝ) / 2048)
  hYmax_le : (YmaxV n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 64)
  hYmax_ge : (n : ℝ) ^ ((1 : ℝ) / 64) / 2 ≤ (YmaxV n : ℝ)
  hYmax1 : 1 ≤ YmaxV n
  hZmin_rpow : (ZminV n : ℝ) ≤ (n : ℝ) ^ ((5 : ℝ) / 2048)
  htmin_cond : 2 * (tminV n : ℝ) ≤ (kV n : ℝ) / (6 * (rV n : ℝ))
  htmax_cond : 3 * ((kV n : ℝ) / (6 * (rV n : ℝ))) / 2 ≤ (tmaxV n : ℝ)
  htmin_ge_kr : (kV n : ℝ) / (24 * (rV n : ℝ)) ≤ (tminV n : ℝ)
  htmin_ge_x38 : (n : ℝ) ^ ((3 : ℝ) / 8) ≤ (tminV n : ℝ)
  htmin1 : 1 ≤ tminV n
  htmax_le_rpow : (tmaxV n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 8 + 3 / 2048)
  hMsum_rpow : (MsumV n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 8 + 6 / 2048)

private lemma msv_core_bounds_1 {n : ℕ} (hb : AsympBase n) : CoreBounds1 n := by
  have hx1 : (1 : ℝ) ≤ (n : ℝ) := by linarith [hb.hn2]
  have hxpos : (0 : ℝ) < (n : ℝ) := by linarith [hb.hn2]
  have hL1 : (1 : ℝ) ≤ Real.log (n : ℝ) := le_trans (by norm_num) hb.hlog_ge
  have hLpos : (0 : ℝ) < Real.log (n : ℝ) := by linarith
  have hsqrt_xL : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) =
      (n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) := by
    rw [Real.sqrt_mul hxpos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  have hLhalf_ge1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) :=
    Real.one_le_rpow hL1 (by norm_num)
  have hLhalf_le : (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 4096) := by
    calc
      (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) ≤ ((n : ℝ) ^ ((1 : ℝ) / 2048)) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow hLpos.le hb.hlog_le (by norm_num)
      _ = (n : ℝ) ^ ((1 : ℝ) / 4096) := by rw [← Real.rpow_mul hxpos.le]; norm_num
  have hL32_le : (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) ≤ (n : ℝ) ^ ((2 : ℝ) / 2048) := by
    calc
      (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) ≤ ((n : ℝ) ^ ((1 : ℝ) / 2048)) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow hLpos.le hb.hlog_le (by norm_num)
      _ = (n : ℝ) ^ ((3 : ℝ) / 4096) := by rw [← Real.rpow_mul hxpos.le]; norm_num
      _ ≤ (n : ℝ) ^ ((2 : ℝ) / 2048) := rpow_le_of_le_exp hx1 (by norm_num)
  have hsmall_inv : (n : ℝ) ^ (-(1 : ℝ) / 2048) ≤ (2 : ℝ) ^ (-80 : ℤ) := by
    rw [show -(1 : ℝ) / 2048 = -((1 : ℝ) / 2048) by ring, Real.rpow_neg hxpos.le]
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < (2 : ℝ) ^ (80 : ℕ)) hb.hC_le
    have heq : ((2 : ℝ) ^ (80 : ℕ))⁻¹ = (2 : ℝ) ^ (-80 : ℤ) := by norm_num
    linarith
  have hx18_ge : (2 : ℝ) ^ (80 : ℕ) ≤ (n : ℝ) ^ ((1 : ℝ) / 8) :=
    le_trans hb.hC_le (rpow_le_of_le_exp hx1 (by norm_num))
  have hr_le : (rV n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 8) :=
    Nat.floor_le (Real.rpow_nonneg hxpos.le _)
  have hr_ge : (n : ℝ) ^ ((1 : ℝ) / 8) / 2 ≤ (rV n : ℝ) := by
    have hlt : (n : ℝ) ^ ((1 : ℝ) / 8) < (rV n : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hr1 : 1 ≤ rV n := by
    have : (1 : ℝ) ≤ (rV n : ℝ) := by linarith
    exact_mod_cast this
  have hrpos : (0 : ℝ) < (rV n : ℝ) := by exact_mod_cast (by omega : 0 < rV n)
  have hrN_le : (rV n : ℝ) * (NV n : ℝ) ≤ (n : ℝ) := by
    have hnat : rV n * NV n ≤ n := Nat.mul_div_le n (rV n)
    exact_mod_cast hnat
  have hrN_ge : (n : ℝ) - (rV n : ℝ) ≤ (rV n : ℝ) * (NV n : ℝ) := by
    have hnat : n < rV n * (NV n + 1) := by
      have hdiv := Nat.div_add_mod n (rV n)
      have hmod := Nat.mod_lt n (by omega : 0 < rV n)
      change n < rV n * (n / rV n + 1)
      nlinarith
    have hr' : (n : ℝ) < (rV n : ℝ) * ((NV n : ℝ) + 1) := by exact_mod_cast hnat
    linarith
  have hN_le_div : (NV n : ℝ) ≤ (n : ℝ) / (rV n : ℝ) := (le_div_iff₀ hrpos).mpr (by linarith)
  have hN_le : (NV n : ℝ) ≤ 2 * (n : ℝ) ^ ((7 : ℝ) / 8) := by
    calc
      (NV n : ℝ) ≤ (n : ℝ) / (rV n : ℝ) := hN_le_div
      _ ≤ (n : ℝ) / ((n : ℝ) ^ ((1 : ℝ) / 8) / 2) :=
        div_le_div_of_nonneg_left hxpos.le (by positivity) hr_ge
      _ = 2 * ((n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 8)) := by rw [Real.rpow_one]; ring
      _ = 2 * (n : ℝ) ^ ((7 : ℝ) / 8) := by rw [← Real.rpow_sub hxpos]; norm_num
  have hN_le_rpow : (NV n : ℝ) ≤ (n : ℝ) ^ ((7 : ℝ) / 8 + 1 / 2048) := by
    calc
      (NV n : ℝ) ≤ 2 * (n : ℝ) ^ ((7 : ℝ) / 8) := hN_le
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) * (n : ℝ) ^ ((7 : ℝ) / 8) :=
        mul_le_mul_of_nonneg_right (le_trans (by norm_num) hb.hC_le) (Real.rpow_nonneg hxpos.le _)
      _ = (n : ℝ) ^ ((7 : ℝ) / 8 + 1 / 2048) := by rw [← Real.rpow_add hxpos]; ring_nf
  have hN_ge : (n : ℝ) ^ ((7 : ℝ) / 8) / 2 ≤ (NV n : ℝ) := by
    have h1 : (n : ℝ) / (rV n : ℝ) - 1 ≤ (NV n : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hrpos]; linarith
    have h2 : (n : ℝ) ^ ((7 : ℝ) / 8) ≤ (n : ℝ) / (rV n : ℝ) := by
      calc
        (n : ℝ) ^ ((7 : ℝ) / 8) = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 8) := by
          rw [← Real.rpow_sub hxpos]; norm_num
        _ = (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 8) := by rw [Real.rpow_one]
        _ ≤ (n : ℝ) / (rV n : ℝ) := div_le_div_of_nonneg_left hxpos.le hrpos hr_le
    have hx78 : (2 : ℝ) ≤ (n : ℝ) ^ ((7 : ℝ) / 8) :=
      le_trans (by norm_num) (le_trans hb.hC_le (rpow_le_of_le_exp hx1 (by norm_num)))
    linarith
  have hN_ge_rpow : (n : ℝ) ^ ((7 : ℝ) / 8 - 1 / 2048) ≤ (NV n : ℝ) := by
    have h2inv : (n : ℝ) ^ (-(1 : ℝ) / 2048) ≤ 1 / 2 :=
      hsmall_inv.trans (by norm_num)
    calc
      (n : ℝ) ^ ((7 : ℝ) / 8 - 1 / 2048) = (n : ℝ) ^ ((7 : ℝ) / 8) * (n : ℝ) ^ (-(1 : ℝ) / 2048) := by
        rw [← Real.rpow_add hxpos]; ring_nf
      _ ≤ (n : ℝ) ^ ((7 : ℝ) / 8) * (1 / 2) :=
        mul_le_mul_of_nonneg_left h2inv (Real.rpow_nonneg hxpos.le _)
      _ ≤ (NV n : ℝ) := by linarith
  have hN1 : 1 ≤ NV n := by
    have hx78 : (2 : ℝ) ≤ (n : ℝ) ^ ((7 : ℝ) / 8) :=
      le_trans (by norm_num) (le_trans hb.hC_le (rpow_le_of_le_exp hx1 (by norm_num)))
    have : (1 : ℝ) ≤ (NV n : ℝ) := by linarith
    exact_mod_cast this
  have hN_le_x : (NV n : ℝ) ≤ (n : ℝ) := by
    have hnat : NV n ≤ n := Nat.div_le_self n (rV n)
    exact_mod_cast hnat
  have hCk_sqrt_ge : (2 : ℝ) ^ (45 : ℕ) ≤ CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    have hsq1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
      rw [hsqrt_xL]
      exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hx1 (by norm_num)) hLhalf_ge1
    have hCk0 : (0 : ℝ) ≤ CkV := by unfold CkV; positivity
    have hCkeq : CkV = (2 : ℝ) ^ (45 : ℕ) := rfl
    nlinarith
  have hk_le : (kV n : ℝ) ≤ CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
    Nat.floor_le (by unfold CkV; positivity)
  have hk_ge_31 : (31 : ℝ) / 32 * (CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ≤ (kV n : ℝ) := by
    have hlt : CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) < (kV n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hbig : (32 : ℝ) ≤ CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
      le_trans (by norm_num) hCk_sqrt_ge
    linarith
  have hk_ge_half : (1 / 2 : ℝ) * (CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ≤ (kV n : ℝ) := by
    linarith
  have hk2 : 2 ≤ kV n := by
    have : (2 : ℝ) ≤ (kV n : ℝ) := by linarith
    exact_mod_cast this
  have hk_le_rpow : (kV n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + 2 / 2048) := by
    calc
      (kV n : ℝ) ≤ CkV * ((n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)) := by
        rwa [← hsqrt_xL]
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) * ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 4096)) := by
        refine mul_le_mul (le_trans (by unfold CkV; norm_num) hb.hC_le)
          (mul_le_mul_of_nonneg_left hLhalf_le (Real.rpow_nonneg hxpos.le _))
          (by positivity) (by positivity)
      _ = (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / 2048 + 1 / 4096) := by
        rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; ring_nf
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + 2 / 2048) := rpow_le_of_le_exp hx1 (by norm_num)
  have hkN : kV n ≤ NV n := by
    have h1 : (kV n : ℝ) ≤ (NV n : ℝ) :=
      hk_le_rpow.trans ((rpow_le_of_le_exp hx1 (by norm_num)).trans hN_ge_rpow)
    exact_mod_cast h1
  have hCm_ge : (2 : ℝ) ^ (51 : ℕ) ≤ CmV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_eq_rpow]; exact Real.one_le_rpow hx1 (by norm_num)
    have h2 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := Real.one_le_rpow hL1 (by norm_num)
    have h3 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) :=
      one_le_mul_of_one_le_of_one_le h1 h2
    have hCm0 : (0 : ℝ) ≤ CmV := by unfold CmV; positivity
    have hCmeq : CmV = (2 : ℝ) ^ (51 : ℕ) := rfl
    nlinarith
  have hm_le : (mV n : ℝ) ≤ CmV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) :=
    Nat.floor_le (by unfold CmV; positivity)
  have hm_ge : (1 / 2 : ℝ) * (CmV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2)) ≤ (mV n : ℝ) := by
    have hlt : CmV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) < (mV n : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    linarith
  have hm24 : 24 ≤ mV n := by
    have : (24 : ℝ) ≤ (mV n : ℝ) := by linarith
    exact_mod_cast this
  have hm12 : 12 ≤ mV n := by omega
  have hm_le_rpow : (mV n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + 3 / 2048) := by
    calc
      (mV n : ℝ) ≤ CmV * (n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := by
        rwa [Real.sqrt_eq_rpow] at hm_le
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) * (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((2 : ℝ) / 2048) := by
        refine mul_le_mul
          (mul_le_mul_of_nonneg_right (le_trans (by unfold CmV; norm_num) hb.hC_le)
            (Real.rpow_nonneg hxpos.le _))
          hL32_le (Real.rpow_nonneg hLpos.le _) (by positivity)
      _ = (n : ℝ) ^ ((1 : ℝ) / 2 + 3 / 2048) := by
        rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; ring_nf
  have hm_le_x : (mV n : ℝ) ≤ (n : ℝ) := by
    calc
      (mV n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + 3 / 2048) := hm_le_rpow
      _ ≤ (n : ℝ) ^ (1 : ℝ) := rpow_le_of_le_exp hx1 (by norm_num)
      _ = (n : ℝ) := Real.rpow_one _
  have hm_ge_32kL : 32 * (kV n : ℝ) * Real.log (n : ℝ) ≤ (mV n : ℝ) := by
    have hL32 : (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) * Real.log (n : ℝ) =
        (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := by
      calc
        (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) * Real.log (n : ℝ)
          = (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
        _ = (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := by
            rw [← Real.rpow_add hLpos]; norm_num
    have h1 : 32 * (kV n : ℝ) * Real.log (n : ℝ) ≤
        32 * (CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) * Real.log (n : ℝ) := by
      have : (0 : ℝ) ≤ 32 * Real.log (n : ℝ) := by positivity
      nlinarith
    have h2 : 32 * (CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) * Real.log (n : ℝ) =
        (1 / 2 : ℝ) * (CmV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2)) := by
      rw [Real.sqrt_mul hxpos.le, Real.sqrt_eq_rpow (Real.log (n : ℝ))]
      have hCm_eq : CmV = 64 * CkV := by unfold CmV CkV; norm_num
      rw [hCm_eq]
      calc
        32 * (CkV * (Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2))) * Real.log (n : ℝ)
          = 32 * CkV * Real.sqrt (n : ℝ) *
              ((Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) * Real.log (n : ℝ)) := by ring
        _ = 32 * CkV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := by rw [hL32]
        _ = (1 / 2 : ℝ) * (64 * CkV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2)) := by ring
    linarith
  have hp0 : 0 ≤ pV n := by unfold pV CpV; positivity
  have hp_le_rpow : pV n ≤ (n : ℝ) ^ (-(1 : ℝ) / 2) := by
    unfold pV
    rw [hsqrt_xL, show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hxpos.le, ← one_div]
    have hCp1 : CpV ≤ 1 := by unfold CpV; norm_num
    have hden : (n : ℝ) ^ ((1 : ℝ) / 2) ≤
        (n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) :=
      le_mul_of_one_le_right (Real.rpow_nonneg hxpos.le _) hLhalf_ge1
    calc
      CpV / ((n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2))
        ≤ 1 / ((n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)) :=
          div_le_div_of_nonneg_right hCp1 (by positivity)
      _ ≤ 1 / (n : ℝ) ^ ((1 : ℝ) / 2) :=
          one_div_le_one_div_of_le (Real.rpow_pos_of_pos hxpos _) hden
  have hp1 : pV n ≤ 1 :=
    hp_le_rpow.trans ((rpow_le_of_le_exp hx1 (by norm_num : -(1 : ℝ) / 2 ≤ 0)).trans (by simp))
  have hpk_ge : 30 ≤ pV n * (kV n : ℝ) := by
    have hsq_pos : 0 < Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
      Real.sqrt_pos.mpr (mul_pos hxpos hLpos)
    have h1 : pV n * ((31 : ℝ) / 32 * (CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))) ≤
        pV n * (kV n : ℝ) := mul_le_mul_of_nonneg_left hk_ge_31 hp0
    have h2 : pV n * ((31 : ℝ) / 32 * (CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))) = 31 := by
      unfold pV CpV CkV
      field_simp [hsq_pos.ne']
      norm_num
    linarith
  have hmp_le : (mV n : ℝ) * pV n ≤ 2048 * Real.log (n : ℝ) := by
    have h1 : (mV n : ℝ) * pV n ≤
        (CmV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2)) * pV n :=
      mul_le_mul_of_nonneg_right hm_le hp0
    have hLdiv : (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) =
        Real.log (n : ℝ) := by
      rw [← Real.rpow_sub hLpos]; norm_num
    have h2 : (CmV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2)) * pV n =
        2048 * Real.log (n : ℝ) := by
      unfold pV
      rw [Real.sqrt_mul hxpos.le, Real.sqrt_eq_rpow (Real.log (n : ℝ))]
      have hsqx : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hxpos).ne'
      have hLh : (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
      have hCmCp : CmV * CpV = 2048 := by unfold CmV CpV; norm_num
      calc
        CmV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) *
            (CpV / (Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)))
          = (CmV * CpV) * (Real.sqrt (n : ℝ) / Real.sqrt (n : ℝ)) *
              ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)) := by ring
        _ = 2048 * 1 * Real.log (n : ℝ) := by rw [hCmCp, div_self hsqx, hLdiv]
        _ = 2048 * Real.log (n : ℝ) := by ring
    linarith
  exact ⟨hx1, hxpos, hL1, hLpos, hsqrt_xL, hLhalf_ge1, hLhalf_le, hL32_le, hsmall_inv,
    hr_le, hr_ge, hr1, hrpos, hrN_ge, hN_le_div, hN_le, hN_le_rpow, hN_ge, hN_ge_rpow, hN1,
    hN_le_x, hk_le, hk_ge_31, hk_ge_half, hk2, hk_le_rpow, hkN, hm_le, hm_ge, hm24, hm12,
    hm_le_rpow, hm_le_x, hm_ge_32kL, hp0, hp1, hp_le_rpow, hpk_ge, hmp_le⟩

private lemma msv_core_bounds_2 {n : ℕ} (hb : AsympBase n) (c1 : CoreBounds1 n) :
    CoreBounds2 n := by
  have hx1 := c1.hx1
  have hxpos := c1.hxpos
  have hLpos := c1.hLpos
  have hNp_ge : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (NV n : ℝ) * pV n := by
    have h1 : (n : ℝ) ^ ((7 : ℝ) / 8 - 1 / 2048) *
        (CpV / ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 4096))) ≤ (NV n : ℝ) * pV n := by
      refine mul_le_mul c1.hN_ge_rpow ?_ (by unfold CpV; positivity) (Nat.cast_nonneg _)
      unfold pV
      rw [c1.hsqrt_xL]
      exact div_le_div_of_nonneg_left (by unfold CpV; positivity) (by positivity)
        (mul_le_mul_of_nonneg_left c1.hLhalf_le (Real.rpow_nonneg hxpos.le _))
    have hCp_ge : (n : ℝ) ^ (-(1 : ℝ) / 2048) ≤ CpV := by
      have h : (2 : ℝ) ^ (-80 : ℤ) ≤ CpV := by unfold CpV; norm_num
      exact c1.hsmall_inv.trans h
    have h2 : (n : ℝ) ^ ((1 : ℝ) / 4) ≤
        (n : ℝ) ^ ((7 : ℝ) / 8 - 1 / 2048) *
          (CpV / ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 4096))) := by
      calc
        (n : ℝ) ^ ((1 : ℝ) / 4)
          ≤ (n : ℝ) ^ ((7 : ℝ) / 8 - 1 / 2048 - 1 / 2048 - 1 / 2 - 1 / 4096) :=
            rpow_le_of_le_exp hx1 (by norm_num)
        _ = (n : ℝ) ^ ((7 : ℝ) / 8 - 1 / 2048) *
              ((n : ℝ) ^ (-(1 : ℝ) / 2048) /
                ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 4096))) := by
            rw [← Real.rpow_add hxpos, ← Real.rpow_sub hxpos, ← Real.rpow_add hxpos]; ring_nf
        _ ≤ (n : ℝ) ^ ((7 : ℝ) / 8 - 1 / 2048) *
              (CpV / ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 4096))) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hCp_ge (by positivity))
              (Real.rpow_nonneg hxpos.le _)
    linarith
  have hNp_ge1 : (1 : ℝ) ≤ (NV n : ℝ) * pV n :=
    le_trans (Real.one_le_rpow hx1 (by norm_num)) hNp_ge
  have hMmax_ge : 6 * (NV n : ℝ) * pV n ≤ (MmaxV n : ℝ) := Nat.le_ceil _
  have hMmax_le : (MmaxV n : ℝ) ≤ 7 * (NV n : ℝ) * pV n := by
    have hlt : (MmaxV n : ℝ) < 6 * (NV n : ℝ) * pV n + 1 :=
      Nat.ceil_lt_add_one (by have := c1.hp0; positivity)
    linarith
  have hMmax1 : 1 ≤ MmaxV n := by
    have : (1 : ℝ) ≤ (MmaxV n : ℝ) := by linarith
    exact_mod_cast this
  have hMmax_le_x38 : (MmaxV n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 8) := by
    have hNp_le : (NV n : ℝ) * pV n ≤ 2 * CpV * (n : ℝ) ^ ((3 : ℝ) / 8) := by
      have h1 : (NV n : ℝ) * pV n ≤
          (2 * (n : ℝ) ^ ((7 : ℝ) / 8)) * (CpV / (n : ℝ) ^ ((1 : ℝ) / 2)) := by
        refine mul_le_mul c1.hN_le ?_ c1.hp0 (by positivity)
        unfold pV; rw [c1.hsqrt_xL]
        exact div_le_div_of_nonneg_left (by unfold CpV; positivity) (Real.rpow_pos_of_pos hxpos _)
          (le_mul_of_one_le_right (Real.rpow_nonneg hxpos.le _) c1.hLhalf_ge1)
      have h2 : (2 * (n : ℝ) ^ ((7 : ℝ) / 8)) * (CpV / (n : ℝ) ^ ((1 : ℝ) / 2)) =
          2 * CpV * (n : ℝ) ^ ((3 : ℝ) / 8) := by
        have hsub : (n : ℝ) ^ ((7 : ℝ) / 8) / (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) ^ ((3 : ℝ) / 8) := by
          rw [← Real.rpow_sub hxpos]; norm_num
        calc
          (2 * (n : ℝ) ^ ((7 : ℝ) / 8)) * (CpV / (n : ℝ) ^ ((1 : ℝ) / 2))
            = 2 * CpV * ((n : ℝ) ^ ((7 : ℝ) / 8) / (n : ℝ) ^ ((1 : ℝ) / 2)) := by ring
          _ = 2 * CpV * (n : ℝ) ^ ((3 : ℝ) / 8) := by rw [hsub]
      linarith
    have h14Cp : 14 * CpV ≤ 1 := by unfold CpV; norm_num
    have hx38_nn : 0 ≤ (n : ℝ) ^ ((3 : ℝ) / 8) := Real.rpow_nonneg hxpos.le _
    nlinarith
  have hΔ0_ge : (2 : ℝ) ^ (14 : ℕ) * Real.log (n : ℝ) ≤ (Δ0V n : ℝ) := Nat.le_ceil _
  have hΔ0_le : (Δ0V n : ℝ) ≤ (2 : ℝ) ^ (15 : ℕ) * Real.log (n : ℝ) := by
    have hlt : (Δ0V n : ℝ) < (2 : ℝ) ^ (14 : ℕ) * Real.log (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by have := c1.hLpos; positivity)
    linarith [c1.hL1]
  have hΔ0_1 : 1 ≤ Δ0V n := by
    have : (1 : ℝ) ≤ (Δ0V n : ℝ) := by linarith [c1.hL1]
    exact_mod_cast this
  have hΔ0_rpow : (Δ0V n : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 2048) := by
    calc
      (Δ0V n : ℝ) ≤ (2 : ℝ) ^ (15 : ℕ) * Real.log (n : ℝ) := hΔ0_le
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) * (n : ℝ) ^ ((1 : ℝ) / 2048) :=
        mul_le_mul (le_trans (by norm_num) hb.hC_le) hb.hlog_le c1.hLpos.le (by positivity)
      _ = (n : ℝ) ^ ((2 : ℝ) / 2048) := by rw [← Real.rpow_add hxpos]; ring_nf
  have hK1_nn : 0 ≤ K1V n := by unfold K1V; positivity
  have hK1_rpow : K1V n ≤ (n : ℝ) ^ ((3 : ℝ) / 2048) := by
    unfold K1V
    calc
      (KintV : ℝ) * (Δ0V n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) * (n : ℝ) ^ ((2 : ℝ) / 2048) :=
        mul_le_mul (le_trans (by unfold KintV; norm_num) hb.hC_le) hΔ0_rpow
          (Nat.cast_nonneg _) (by positivity)
      _ = (n : ℝ) ^ ((3 : ℝ) / 2048) := by rw [← Real.rpow_add hxpos]; ring_nf
  have hYmax_le : (YmaxV n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 64) :=
    Nat.floor_le (Real.rpow_nonneg hxpos.le _)
  have hYmax_ge : (n : ℝ) ^ ((1 : ℝ) / 64) / 2 ≤ (YmaxV n : ℝ) := by
    have hlt : (n : ℝ) ^ ((1 : ℝ) / 64) < (YmaxV n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hx164 : (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 64) :=
      le_trans (by norm_num) (le_trans hb.hC_le (rpow_le_of_le_exp hx1 (by norm_num)))
    linarith
  have hYmax1 : 1 ≤ YmaxV n := by
    have hx164 : (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 64) :=
      le_trans (by norm_num) (le_trans hb.hC_le (rpow_le_of_le_exp hx1 (by norm_num)))
    have : (1 : ℝ) ≤ (YmaxV n : ℝ) := by linarith
    exact_mod_cast this
  have hZmin_rpow : (ZminV n : ℝ) ≤ (n : ℝ) ^ ((5 : ℝ) / 2048) := by
    have hZcast : (ZminV n : ℝ) = (Δ0V n : ℝ) * (Δ0V n : ℝ) + 2 * (KintV : ℝ) * (Δ0V n : ℝ) := by
      unfold ZminV; push_cast; ring
    rw [hZcast]
    have h1 : (Δ0V n : ℝ) * (Δ0V n : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 2048) := by
      calc
        (Δ0V n : ℝ) * (Δ0V n : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 2048) * (n : ℝ) ^ ((2 : ℝ) / 2048) :=
          mul_le_mul hΔ0_rpow hΔ0_rpow (Nat.cast_nonneg _) (by positivity)
        _ = (n : ℝ) ^ ((4 : ℝ) / 2048) := by rw [← Real.rpow_add hxpos]; ring_nf
    have h2 : 2 * (KintV : ℝ) * (Δ0V n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2048) := by
      calc
        2 * (KintV : ℝ) * (Δ0V n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) * (n : ℝ) ^ ((2 : ℝ) / 2048) :=
          mul_le_mul (le_trans (by unfold KintV; norm_num) hb.hC_le) hΔ0_rpow
            (Nat.cast_nonneg _) (by positivity)
        _ = (n : ℝ) ^ ((3 : ℝ) / 2048) := by rw [← Real.rpow_add hxpos]; ring_nf
    have h3 : (n : ℝ) ^ ((4 : ℝ) / 2048) + (n : ℝ) ^ ((3 : ℝ) / 2048) ≤
        2 * (n : ℝ) ^ ((4 : ℝ) / 2048) := by
      linarith [rpow_le_of_le_exp hx1 (by norm_num : (3 : ℝ) / 2048 ≤ 4 / 2048)]
    have h4 : 2 * (n : ℝ) ^ ((4 : ℝ) / 2048) ≤ (n : ℝ) ^ ((5 : ℝ) / 2048) := by
      calc
        2 * (n : ℝ) ^ ((4 : ℝ) / 2048) ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) * (n : ℝ) ^ ((4 : ℝ) / 2048) :=
          mul_le_mul_of_nonneg_right (le_trans (by norm_num) hb.hC_le) (Real.rpow_nonneg hxpos.le _)
        _ = (n : ℝ) ^ ((5 : ℝ) / 2048) := by rw [← Real.rpow_add hxpos]; ring_nf
    linarith
  have htmin_le : (tminV n : ℝ) ≤ (kV n : ℝ) / (12 * (rV n : ℝ)) := Nat.floor_le (by positivity)
  have htmin_cond : 2 * (tminV n : ℝ) ≤ (kV n : ℝ) / (6 * (rV n : ℝ)) := by
    have : 2 * ((kV n : ℝ) / (12 * (rV n : ℝ))) = (kV n : ℝ) / (6 * (rV n : ℝ)) := by ring
    linarith
  have htmax_ge : (kV n : ℝ) / (3 * (rV n : ℝ)) ≤ (tmaxV n : ℝ) := Nat.le_ceil _
  have htmax_cond : 3 * ((kV n : ℝ) / (6 * (rV n : ℝ))) / 2 ≤ (tmaxV n : ℝ) := by
    have hnn : 0 ≤ (kV n : ℝ) / (rV n : ℝ) := by positivity
    have h1 : 3 * ((kV n : ℝ) / (6 * (rV n : ℝ))) / 2 = (1 / 4 : ℝ) * ((kV n : ℝ) / (rV n : ℝ)) := by
      ring
    have h2 : (kV n : ℝ) / (3 * (rV n : ℝ)) = (1 / 3 : ℝ) * ((kV n : ℝ) / (rV n : ℝ)) := by ring
    linarith
  have hkr_ge : (1 / 2 : ℝ) * CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) / (rV n : ℝ) ≤
      (kV n : ℝ) / (rV n : ℝ) :=
    div_le_div_of_nonneg_right (by linarith [c1.hk_ge_half]) c1.hrpos.le
  have hkr_ge_x38 : 24 * (n : ℝ) ^ ((3 : ℝ) / 8) ≤ (kV n : ℝ) / (rV n : ℝ) := by
    have h1 : (n : ℝ) ^ ((3 : ℝ) / 8) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) / (rV n : ℝ) := by
      calc
        (n : ℝ) ^ ((3 : ℝ) / 8) = (n : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ) ^ ((1 : ℝ) / 8) := by
          rw [← Real.rpow_sub hxpos]; norm_num
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) / (rV n : ℝ) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hxpos.le _) c1.hrpos c1.hr_le
    have h2 : 24 * ((n : ℝ) ^ ((1 : ℝ) / 2) / (rV n : ℝ)) ≤
        (1 / 2 : ℝ) * CkV * ((n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)) / (rV n : ℝ) := by
      have hnum : 24 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤
          (1 / 2 : ℝ) * CkV * ((n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)) := by
        have h1' : (24 : ℝ) ≤ (1 / 2 : ℝ) * CkV := by unfold CkV; norm_num
        have h2' : (n : ℝ) ^ ((1 : ℝ) / 2) ≤
            (n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) :=
          le_mul_of_one_le_right (Real.rpow_nonneg hxpos.le _) c1.hLhalf_ge1
        nlinarith [Real.rpow_nonneg hxpos.le ((1 : ℝ) / 2)]
      calc
        24 * ((n : ℝ) ^ ((1 : ℝ) / 2) / (rV n : ℝ)) = (24 * (n : ℝ) ^ ((1 : ℝ) / 2)) / (rV n : ℝ) := by ring
        _ ≤ ((1 / 2 : ℝ) * CkV * ((n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2))) / (rV n : ℝ) :=
          div_le_div_of_nonneg_right hnum c1.hrpos.le
    rw [← c1.hsqrt_xL] at h2
    linarith
  have htmin_ge_kr : (kV n : ℝ) / (24 * (rV n : ℝ)) ≤ (tminV n : ℝ) := by
    have hlt : (kV n : ℝ) / (12 * (rV n : ℝ)) < (tminV n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hge2 : (2 : ℝ) ≤ (kV n : ℝ) / (12 * (rV n : ℝ)) := by
      have hx38_1 : (1 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 8) := Real.one_le_rpow hx1 (by norm_num)
      have : (kV n : ℝ) / (12 * (rV n : ℝ)) = ((kV n : ℝ) / (rV n : ℝ)) / 12 := by ring
      linarith
    have : ((kV n : ℝ) / (12 * (rV n : ℝ))) / 2 = (kV n : ℝ) / (24 * (rV n : ℝ)) := by ring
    linarith
  have htmin_ge_x38 : (n : ℝ) ^ ((3 : ℝ) / 8) ≤ (tminV n : ℝ) := by
    have : (kV n : ℝ) / (24 * (rV n : ℝ)) = ((kV n : ℝ) / (rV n : ℝ)) / 24 := by ring
    linarith
  have htmin1 : 1 ≤ tminV n := by
    have hx38_1 : (1 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 8) := Real.one_le_rpow hx1 (by norm_num)
    have : (1 : ℝ) ≤ (tminV n : ℝ) := by linarith
    exact_mod_cast this
  have htmax_le_rpow : (tmaxV n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 8 + 3 / 2048) := by
    have hlt : (tmaxV n : ℝ) < (kV n : ℝ) / (3 * (rV n : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hkr_le : (kV n : ℝ) / (rV n : ℝ) ≤ 2 * (n : ℝ) ^ ((3 : ℝ) / 8 + 2 / 2048) := by
      calc
        (kV n : ℝ) / (rV n : ℝ)
          ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + 2 / 2048) / ((n : ℝ) ^ ((1 : ℝ) / 8) / 2) :=
            div_le_div₀ (by positivity) c1.hk_le_rpow (by positivity) c1.hr_ge
        _ = 2 * ((n : ℝ) ^ ((1 : ℝ) / 2 + 2 / 2048) / (n : ℝ) ^ ((1 : ℝ) / 8)) := by ring
        _ = 2 * (n : ℝ) ^ ((3 : ℝ) / 8 + 2 / 2048) := by rw [← Real.rpow_sub hxpos]; ring_nf
    have h1 : (tmaxV n : ℝ) ≤ 2 * (n : ℝ) ^ ((3 : ℝ) / 8 + 2 / 2048) := by
      have hx38_1 : (1 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 8 + 2 / 2048) := Real.one_le_rpow hx1 (by norm_num)
      have : (kV n : ℝ) / (3 * (rV n : ℝ)) = ((kV n : ℝ) / (rV n : ℝ)) / 3 := by ring
      linarith
    calc
      (tmaxV n : ℝ) ≤ 2 * (n : ℝ) ^ ((3 : ℝ) / 8 + 2 / 2048) := h1
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) * (n : ℝ) ^ ((3 : ℝ) / 8 + 2 / 2048) :=
        mul_le_mul_of_nonneg_right (le_trans (by norm_num) hb.hC_le) (Real.rpow_nonneg hxpos.le _)
      _ = (n : ℝ) ^ ((3 : ℝ) / 8 + 3 / 2048) := by rw [← Real.rpow_add hxpos]; ring_nf
  have hMsum_rpow : (MsumV n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 8 + 6 / 2048) := by
    have hcast : (MsumV n : ℝ) = 2 * (Δ0V n : ℝ) * (tmaxV n : ℝ) := by
      unfold MsumV; push_cast; ring
    rw [hcast]
    calc
      2 * (Δ0V n : ℝ) * (tmaxV n : ℝ)
        ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) * (n : ℝ) ^ ((2 : ℝ) / 2048) *
            (n : ℝ) ^ ((3 : ℝ) / 8 + 3 / 2048) := by
          refine mul_le_mul
            (mul_le_mul (le_trans (by norm_num) hb.hC_le) hΔ0_rpow (Nat.cast_nonneg _) (by positivity))
            htmax_le_rpow (Nat.cast_nonneg _) (by positivity)
      _ = (n : ℝ) ^ ((3 : ℝ) / 8 + 6 / 2048) := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; ring_nf
  exact ⟨hNp_ge, hNp_ge1, hMmax_ge, hMmax_le, hMmax1, hMmax_le_x38, hΔ0_ge, hΔ0_le, hΔ0_1,
    hΔ0_rpow, hK1_nn, hK1_rpow, hYmax_le, hYmax_ge, hYmax1, hZmin_rpow, htmin_cond, htmax_cond,
    htmin_ge_kr, htmin_ge_x38, htmin1, htmax_le_rpow, hMsum_rpow⟩

private lemma msv_good_maps_bounds {n : ℕ} (hb : AsympBase n) (c1 : CoreBounds1 n) :
    Real.exp 1 * (n : ℝ) ≤ 3 * (rV n : ℝ) * (NV n : ℝ) ∧
    (NV n : ℝ) * (1 / 2 : ℝ) ^ (6 * rV n) < 1 / 4 ∧
    (n.choose (4 * kV n) : ℝ) *
      ((NV n |>.choose (kV n) : ℝ) * ((kV n : ℝ) / (NV n : ℝ)) ^ (4 * kV n)) ^ 2 < 1 / 2 := by
  have hx1 := c1.hx1
  have hxpos := c1.hxpos
  have hp0 := c1.hp0
  have he_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hn_map : Real.exp 1 * (n : ℝ) ≤ 3 * (rV n : ℝ) * (NV n : ℝ) := by
    have hr_le_x : 3 * (rV n : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) := by
      have h2 : 12 * (n : ℝ) ^ ((1 : ℝ) / 8) ≤ (n : ℝ) := by
        calc
          12 * (n : ℝ) ^ ((1 : ℝ) / 8) ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) * (n : ℝ) ^ ((1 : ℝ) / 8) :=
            mul_le_mul_of_nonneg_right (le_trans (by norm_num) hb.hC_le) (Real.rpow_nonneg hxpos.le _)
          _ = (n : ℝ) ^ ((1 : ℝ) / 8 + 1 / 2048) := by rw [← Real.rpow_add hxpos]; ring_nf
          _ ≤ (n : ℝ) ^ (1 : ℝ) := rpow_le_of_le_exp hx1 (by norm_num)
          _ = (n : ℝ) := Real.rpow_one _
      linarith [c1.hr_le]
    have he_275 : Real.exp 1 ≤ (11 : ℝ) / 4 := le_trans (le_of_lt Real.exp_one_lt_d9) (by norm_num)
    have hmul : Real.exp 1 * (n : ℝ) ≤ (11 : ℝ) / 4 * (n : ℝ) :=
      mul_le_mul_of_nonneg_right he_275 hxpos.le
    linarith [c1.hrN_ge]
  have hbucket : (NV n : ℝ) * (1 / 2 : ℝ) ^ (6 * rV n) < 1 / 4 := by
    have h4L : 4 * Real.log (n : ℝ) ≤ ((6 * rV n : ℕ) : ℝ) := by
      push_cast
      have h1 : 4 * Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 2048) := by linarith [hb.hlog_le]
      have h2 : 4 * (n : ℝ) ^ ((1 : ℝ) / 2048) ≤ 3 * (n : ℝ) ^ ((1 : ℝ) / 8) := by
        have h3 : (4 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2048) ≤
            (n : ℝ) ^ ((1 : ℝ) / 2048) * (n : ℝ) ^ ((1 : ℝ) / 2048) :=
          mul_le_mul_of_nonneg_right (le_trans (by norm_num) hb.hC_le) (Real.rpow_nonneg hxpos.le _)
        have h4 : (n : ℝ) ^ ((1 : ℝ) / 2048) * (n : ℝ) ^ ((1 : ℝ) / 2048) ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := by
          rw [← Real.rpow_add hxpos]; exact rpow_le_of_le_exp hx1 (by norm_num)
        have hnn : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := Real.rpow_nonneg hxpos.le _
        linarith
      linarith [c1.hr_ge]
    have hpow := pow_half_le_inv_sq_of_four_log_le hx1 h4L
    have hx_big : (8 : ℝ) < (n : ℝ) := by
      have : (2 : ℝ) ^ (80 : ℕ) ≤ (n : ℝ) := le_trans hb.hC_le (by
        calc (n : ℝ) ^ ((1 : ℝ) / 2048) ≤ (n : ℝ) ^ (1 : ℝ) := rpow_le_of_le_exp hx1 (by norm_num)
          _ = (n : ℝ) := Real.rpow_one _)
      linarith
    calc
      (NV n : ℝ) * (1 / 2 : ℝ) ^ (6 * rV n) ≤ (n : ℝ) * (1 / (n : ℝ) ^ 2) :=
        mul_le_mul c1.hN_le_x hpow (by positivity) hxpos.le
      _ = 1 / (n : ℝ) := by field_simp [hxpos.ne']
      _ < 1 / 4 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hproj :
      (n.choose (4 * kV n) : ℝ) *
        (((NV n).choose (kV n) : ℝ) * ((kV n : ℝ) / (NV n : ℝ)) ^ (4 * kV n)) ^ 2 < 1 / 2 := by
    have hN1 := c1.hN1
    have hk2 := c1.hk2
    have hNpos : (0 : ℝ) < (NV n : ℝ) := by exact_mod_cast (by omega : 0 < NV n)
    have hkpos : (0 : ℝ) < (kV n : ℝ) := by exact_mod_cast (by omega : 0 < kV n)
    have h1 : (n.choose (4 * kV n) : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (kV n : ℝ)) ^ (4 * kV n) := by
      refine (choose_le_mul_div_pow n (4 * kV n) (by omega)).trans ?_
      refine pow_le_pow_left₀ (by positivity) ?_ (4 * kV n)
      push_cast
      exact div_le_div_of_nonneg_left (by positivity) hkpos (by linarith)
    have h2 : ((NV n).choose (kV n) : ℝ) ≤ (Real.exp 1 * (NV n : ℝ) / (kV n : ℝ)) ^ kV n :=
      choose_le_mul_div_pow (NV n) (kV n) (by omega)
    have h3 : ((NV n).choose (kV n) : ℝ) * ((kV n : ℝ) / (NV n : ℝ)) ^ (4 * kV n) ≤
        (Real.exp 1 * ((kV n : ℝ) / (NV n : ℝ)) ^ 3) ^ kV n := by
      calc
        ((NV n).choose (kV n) : ℝ) * ((kV n : ℝ) / (NV n : ℝ)) ^ (4 * kV n)
          ≤ (Real.exp 1 * (NV n : ℝ) / (kV n : ℝ)) ^ kV n *
              ((kV n : ℝ) / (NV n : ℝ)) ^ (4 * kV n) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (Real.exp 1 * (NV n : ℝ) / (kV n : ℝ)) ^ kV n *
              (((kV n : ℝ) / (NV n : ℝ)) ^ 4) ^ kV n := by
            rw [← pow_mul, mul_comm 4 (kV n)]
        _ = (Real.exp 1 * (NV n : ℝ) / (kV n : ℝ) * ((kV n : ℝ) / (NV n : ℝ)) ^ 4) ^ kV n :=
            (mul_pow _ _ (kV n)).symm
        _ = (Real.exp 1 * ((kV n : ℝ) / (NV n : ℝ)) ^ 3) ^ kV n := by
            congr 1; field_simp [hNpos.ne', hkpos.ne']
    have hbase : (Real.exp 1) ^ 6 * (n : ℝ) ^ 4 * (kV n : ℝ) ^ 2 / (NV n : ℝ) ^ 6 ≤ 1 / 2 := by
      have he6 : (Real.exp 1) ^ 6 ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) :=
        le_trans (by
          have : (Real.exp 1) ^ 6 ≤ (3 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos 1).le he_lt3.le 6
          linarith) hb.hC_le
      have hk2_rpow : (kV n : ℝ) ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) + 4 / 2048) := by
        calc
          (kV n : ℝ) ^ 2 ≤ ((n : ℝ) ^ ((1 : ℝ) / 2 + 2 / 2048)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) c1.hk_le_rpow 2
          _ = (n : ℝ) ^ ((1 : ℝ) + 4 / 2048) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
      have hN6_ge : (n : ℝ) ^ ((21 : ℝ) / 4 - 6 / 2048) ≤ (NV n : ℝ) ^ 6 := by
        calc
          (n : ℝ) ^ ((21 : ℝ) / 4 - 6 / 2048) = ((n : ℝ) ^ ((7 : ℝ) / 8 - 1 / 2048)) ^ 6 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
          _ ≤ (NV n : ℝ) ^ 6 := pow_le_pow_left₀ (Real.rpow_nonneg hxpos.le _) c1.hN_ge_rpow 6
      calc
        (Real.exp 1) ^ 6 * (n : ℝ) ^ 4 * (kV n : ℝ) ^ 2 / (NV n : ℝ) ^ 6
          ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) * (n : ℝ) ^ (4 : ℝ) * (n : ℝ) ^ ((1 : ℝ) + 4 / 2048) /
              (n : ℝ) ^ ((21 : ℝ) / 4 - 6 / 2048) := by
            refine div_le_div₀ (by positivity) ?_ (Real.rpow_pos_of_pos hxpos _) hN6_ge
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            exact mul_le_mul (mul_le_mul_of_nonneg_right he6 (by positivity)) hk2_rpow
              (by positivity) (by positivity)
        _ = (n : ℝ) ^ (-(1 : ℝ) / 4 + 11 / 2048) := by
            rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_sub hxpos]; ring_nf
        _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 2048) := rpow_le_of_le_exp hx1 (by norm_num)
        _ ≤ 1 / 2 := c1.hsmall_inv.trans (by norm_num)
    calc
      (n.choose (4 * kV n) : ℝ) *
          (((NV n).choose (kV n) : ℝ) * ((kV n : ℝ) / (NV n : ℝ)) ^ (4 * kV n)) ^ 2
        ≤ (Real.exp 1 * (n : ℝ) / (kV n : ℝ)) ^ (4 * kV n) *
            ((Real.exp 1 * ((kV n : ℝ) / (NV n : ℝ)) ^ 3) ^ kV n) ^ 2 :=
          mul_le_mul h1 (pow_le_pow_left₀ (by positivity) h3 2) (by positivity) (by positivity)
      _ = ((Real.exp 1) ^ 6 * (n : ℝ) ^ 4 * (kV n : ℝ) ^ 2 / (NV n : ℝ) ^ 6) ^ kV n := by
          have hA : (Real.exp 1 * (n : ℝ) / (kV n : ℝ)) ^ (4 * kV n) =
              ((Real.exp 1 * (n : ℝ) / (kV n : ℝ)) ^ 4) ^ kV n := by
            rw [← pow_mul]
          have hB : ((Real.exp 1 * ((kV n : ℝ) / (NV n : ℝ)) ^ 3) ^ kV n) ^ 2 =
              ((Real.exp 1 * ((kV n : ℝ) / (NV n : ℝ)) ^ 3) ^ 2) ^ kV n := by
            rw [← pow_mul, mul_comm (kV n) 2, pow_mul]
          rw [hA, hB, ← mul_pow]
          congr 1
          field_simp [hNpos.ne', hkpos.ne']
      _ ≤ (1 / 2 : ℝ) ^ kV n := pow_le_pow_left₀ (by positivity) hbase (kV n)
      _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk2
      _ < 1 / 2 := by norm_num
  exact ⟨hn_map, hbucket, hproj⟩

private lemma msv_lemma51_35_bounds {n : ℕ} (c1 : CoreBounds1 n) (c2 : CoreBounds2 n) :
    (∀ t : ℕ, tminV n ≤ t → t ≤ tmaxV n →
      (CbigV : ℝ) * (MmaxV n : ℝ) * (t : ℝ) + (CbigV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) +
      (CbigV : ℝ) ^ 2 * (4 * δV n * ((Δ0V n : ℝ) * (t : ℝ)) ^ 2 + 4 * K1V n * (Δ0V n : ℝ) * (t : ℝ)) +
      2 * (CbigV : ℝ) * (4 * (MmaxV n : ℝ) *
          ((CasymV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) + (ZminV n : ℝ) * (YmaxV n : ℝ) ^ 2) +
        δV n * ((Δ0V n : ℝ) * (t : ℝ)) * (2 * (CbigV : ℝ) * (t : ℝ)) +
        K1V n * (4 * (CbigV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) ^ 2 / (YmaxV n : ℝ) +
          2 * (CbigV : ℝ) * (t : ℝ))) +
      16 * δV n * (CbigV : ℝ) ^ 2 * (t : ℝ) ^ 2 +
      64 * K1V n * (CbigV : ℝ) * (MmaxV n : ℝ) * (t : ℝ) ≤ c5V * (t : ℝ) ^ 2) ∧
    (2 * ((6 * (rV n : ℝ)) * (kV n : ℝ) + c5V * (kV n : ℝ) ^ 2 +
      (c5V + 10) * (6 * (rV n : ℝ)) * (kV n : ℝ)) ≤ βV * (kV n : ℝ) ^ 2) := by
  have hx1 := c1.hx1
  have hxpos := c1.hxpos
  have hLpos := c1.hLpos
  have hp0 := c1.hp0
  have hMmaxΔ_over_tmin : (MmaxV n : ℝ) * (Δ0V n : ℝ) / (tminV n : ℝ) ≤ (2 : ℝ) ^ (-60 : ℤ) := by
    have htmin1 := c2.htmin1
    have htmin_pos : (0 : ℝ) < (tminV n : ℝ) := by exact_mod_cast (by omega : 0 < tminV n)
    have hNp_sharp : (NV n : ℝ) * pV n ≤
        CpV * Real.sqrt (n : ℝ) / ((rV n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)) := by
      have h1 : (NV n : ℝ) * pV n ≤
          ((n : ℝ) / (rV n : ℝ)) * (CpV / Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_right c1.hN_le_div c1.hp0
      have h2 : ((n : ℝ) / (rV n : ℝ)) * (CpV / Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) =
          CpV * Real.sqrt (n : ℝ) / ((rV n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)) := by
        rw [Real.sqrt_mul hxpos.le, Real.sqrt_eq_rpow (Real.log (n : ℝ))]
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hxpos.le
        have hsqne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hxpos).ne'
        have hLhne : (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
        field_simp [c1.hrpos.ne', hsqne, hLhne]
        rw [sq, hsq]; ring
      linarith
    have htmin_sharp :
        (1 / 48 : ℝ) * CkV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) / (rV n : ℝ) ≤
        (tminV n : ℝ) := by
      have h1 : ((1 / 2 : ℝ) * (CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))) / (24 * (rV n : ℝ)) ≤
          (kV n : ℝ) / (24 * (rV n : ℝ)) :=
        div_le_div_of_nonneg_right c1.hk_ge_half (by positivity)
      rw [Real.sqrt_mul hxpos.le, Real.sqrt_eq_rpow (Real.log (n : ℝ))] at h1
      have h2 : (1 / 2 : ℝ) * (CkV * (Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2))) /
          (24 * (rV n : ℝ)) =
          (1 / 48 : ℝ) * CkV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) / (rV n : ℝ) := by
        ring
      linarith [c2.htmin_ge_kr]
    have hnum_le : (MmaxV n : ℝ) * (Δ0V n : ℝ) ≤
        7 * (2 : ℝ) ^ (15 : ℕ) * CpV * Real.sqrt (n : ℝ) *
          (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) / (rV n : ℝ) := by
      have hLmul : Real.log (n : ℝ) / (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) =
          (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) := by
        calc
          Real.log (n : ℝ) / (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)
            = (Real.log (n : ℝ)) ^ (1 : ℝ) / (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) := by
              rw [Real.rpow_one]
          _ = (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) := by
              rw [← Real.rpow_sub hLpos]; norm_num
      calc
        (MmaxV n : ℝ) * (Δ0V n : ℝ) ≤ (7 * ((NV n : ℝ) * pV n)) * ((2 : ℝ) ^ (15 : ℕ) * Real.log (n : ℝ)) :=
          mul_le_mul (by linarith [c2.hMmax_le]) c2.hΔ0_le (Nat.cast_nonneg _) (by positivity)
        _ ≤ (7 * (CpV * Real.sqrt (n : ℝ) / ((rV n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)))) *
              ((2 : ℝ) ^ (15 : ℕ) * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNp_sharp (by norm_num)) (by positivity)
        _ = 7 * (2 : ℝ) ^ (15 : ℕ) * CpV * Real.sqrt (n : ℝ) *
              (Real.log (n : ℝ) / (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)) / (rV n : ℝ) := by ring
        _ = 7 * (2 : ℝ) ^ (15 : ℕ) * CpV * Real.sqrt (n : ℝ) *
              (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) / (rV n : ℝ) := by rw [hLmul]
    rw [div_le_iff₀ htmin_pos]
    have hcoeff : 7 * (2 : ℝ) ^ (15 : ℕ) * CpV ≤ (2 : ℝ) ^ (-60 : ℤ) * ((1 / 48 : ℝ) * CkV) := by
      unfold CpV CkV; norm_num
    calc
      (MmaxV n : ℝ) * (Δ0V n : ℝ)
        ≤ 7 * (2 : ℝ) ^ (15 : ℕ) * CpV * Real.sqrt (n : ℝ) *
            (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) / (rV n : ℝ) := hnum_le
      _ ≤ ((2 : ℝ) ^ (-60 : ℤ) * ((1 / 48 : ℝ) * CkV)) * Real.sqrt (n : ℝ) *
            (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) / (rV n : ℝ) := by
          have hnn : 0 ≤ Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) / (rV n : ℝ) := by
            positivity
          have hmul := mul_le_mul_of_nonneg_right hcoeff hnn
          simpa [mul_assoc, mul_div_assoc] using hmul
      _ = (2 : ℝ) ^ (-60 : ℤ) *
            ((1 / 48 : ℝ) * CkV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) / (rV n : ℝ)) := by
          ring
      _ ≤ (2 : ℝ) ^ (-60 : ℤ) * (tminV n : ℝ) :=
          mul_le_mul_of_nonneg_left htmin_sharp (by positivity)
  have hL51_le : ∀ t : ℕ, tminV n ≤ t → t ≤ tmaxV n →
      (CbigV : ℝ) * (MmaxV n : ℝ) * (t : ℝ) + (CbigV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) +
      (CbigV : ℝ) ^ 2 * (4 * δV n * ((Δ0V n : ℝ) * (t : ℝ)) ^ 2 + 4 * K1V n * (Δ0V n : ℝ) * (t : ℝ)) +
      2 * (CbigV : ℝ) * (4 * (MmaxV n : ℝ) *
          ((CasymV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) + (ZminV n : ℝ) * (YmaxV n : ℝ) ^ 2) +
        δV n * ((Δ0V n : ℝ) * (t : ℝ)) * (2 * (CbigV : ℝ) * (t : ℝ)) +
        K1V n * (4 * (CbigV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) ^ 2 / (YmaxV n : ℝ) +
          2 * (CbigV : ℝ) * (t : ℝ))) +
      16 * δV n * (CbigV : ℝ) ^ 2 * (t : ℝ) ^ 2 +
      64 * K1V n * (CbigV : ℝ) * (MmaxV n : ℝ) * (t : ℝ) ≤ c5V * (t : ℝ) ^ 2 := by
    intro t htlo _
    have ht_ge_tmin : (tminV n : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr htlo
    have ht_ge_x38 : (n : ℝ) ^ ((3 : ℝ) / 8) ≤ (t : ℝ) := le_trans c2.htmin_ge_x38 ht_ge_tmin
    have hMΔ_t : (MmaxV n : ℝ) * (Δ0V n : ℝ) ≤ (2 : ℝ) ^ (-60 : ℤ) * (t : ℝ) := by
      have htmin1 := c2.htmin1
      have h1 : (MmaxV n : ℝ) * (Δ0V n : ℝ) ≤ (2 : ℝ) ^ (-60 : ℤ) * (tminV n : ℝ) :=
        (div_le_iff₀ (by exact_mod_cast (by omega : 0 < tminV n))).mp hMmaxΔ_over_tmin
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-60 : ℤ) by positivity]
    have hΔ0_ge1 : (1 : ℝ) ≤ (Δ0V n : ℝ) := by exact_mod_cast c2.hΔ0_1
    have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    have ht2_nn : 0 ≤ (t : ℝ) ^ 2 := sq_nonneg (t : ℝ)
    have hCbig_nn : (0 : ℝ) ≤ (CbigV : ℝ) := Nat.cast_nonneg _
    have hp1 : (CbigV : ℝ) * (MmaxV n : ℝ) * (t : ℝ) ≤ (2 : ℝ) ^ (-49 : ℤ) * (t : ℝ) ^ 2 := by
      have hM : (MmaxV n : ℝ) ≤ (2 : ℝ) ^ (-60 : ℤ) * (t : ℝ) := by
        have : (MmaxV n : ℝ) ≤ (MmaxV n : ℝ) * (Δ0V n : ℝ) :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) hΔ0_ge1
        linarith
      have hCb : (CbigV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) ≤ (2 : ℝ) ^ (-49 : ℤ) := by unfold CbigV; norm_num
      calc
        (CbigV : ℝ) * (MmaxV n : ℝ) * (t : ℝ)
          ≤ (CbigV : ℝ) * ((2 : ℝ) ^ (-60 : ℤ) * (t : ℝ)) * (t : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM hCbig_nn) ht_nn
        _ = ((CbigV : ℝ) * (2 : ℝ) ^ (-60 : ℤ)) * (t : ℝ) ^ 2 := by ring
        _ ≤ (2 : ℝ) ^ (-49 : ℤ) * (t : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hCb ht2_nn
    have hΔ_over_t : (Δ0V n : ℝ) ≤ (n : ℝ) ^ (-(1 : ℝ) / 4) * (t : ℝ) := by
      calc
        (Δ0V n : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 2048) := c2.hΔ0_rpow
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := rpow_le_of_le_exp hx1 (by norm_num)
        _ = (n : ℝ) ^ (-(1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 8) := by rw [← Real.rpow_add hxpos]; ring_nf
        _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 4) * (t : ℝ) := mul_le_mul_of_nonneg_left ht_ge_x38 (by positivity)
    have hK1Δ_over_t : K1V n * (Δ0V n : ℝ) ≤ (n : ℝ) ^ (-(1 : ℝ) / 4) * (t : ℝ) := by
      calc
        K1V n * (Δ0V n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2048) * (n : ℝ) ^ ((2 : ℝ) / 2048) :=
          mul_le_mul c2.hK1_rpow c2.hΔ0_rpow (Nat.cast_nonneg _) (by positivity)
        _ = (n : ℝ) ^ ((5 : ℝ) / 2048) := by rw [← Real.rpow_add hxpos]; ring_nf
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := rpow_le_of_le_exp hx1 (by norm_num)
        _ = (n : ℝ) ^ (-(1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 8) := by rw [← Real.rpow_add hxpos]; ring_nf
        _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 4) * (t : ℝ) := mul_le_mul_of_nonneg_left ht_ge_x38 (by positivity)
    have hxm14 : (n : ℝ) ^ (-(1 : ℝ) / 4) ≤ (2 : ℝ) ^ (-80 : ℤ) :=
      (rpow_le_of_le_exp hx1 (by norm_num)).trans c1.hsmall_inv
    have hδΔ2 : δV n * (Δ0V n : ℝ) ^ 2 ≤ (2 : ℝ) ^ (-80 : ℤ) := by
      unfold δV
      calc
        (n : ℝ) ^ (-(1 : ℝ) / 64) * (Δ0V n : ℝ) ^ 2
          ≤ (n : ℝ) ^ (-(1 : ℝ) / 64) * ((n : ℝ) ^ ((2 : ℝ) / 2048)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) c2.hΔ0_rpow 2) (by positivity)
        _ = (n : ℝ) ^ (-(1 : ℝ) / 64 + 4 / 2048) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le, ← Real.rpow_add hxpos]; ring_nf
        _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 2048) := rpow_le_of_le_exp hx1 (by norm_num)
        _ ≤ (2 : ℝ) ^ (-80 : ℤ) := c1.hsmall_inv
    have hδΔ : δV n * (Δ0V n : ℝ) ≤ (2 : ℝ) ^ (-80 : ℤ) := by
      have hδ0 : 0 ≤ δV n := by unfold δV; positivity
      have hΔle : (Δ0V n : ℝ) ≤ (Δ0V n : ℝ) ^ 2 := by nlinarith [hΔ0_ge1]
      exact (mul_le_mul_of_nonneg_left hΔle hδ0).trans hδΔ2
    have hδ_le : δV n ≤ (2 : ℝ) ^ (-80 : ℤ) := by
      unfold δV
      exact (rpow_le_of_le_exp hx1 (by norm_num)).trans c1.hsmall_inv
    have hK1Δ_Y : K1V n * (Δ0V n : ℝ) / (YmaxV n : ℝ) ≤ (2 : ℝ) ^ (-79 : ℤ) := by
      calc
        K1V n * (Δ0V n : ℝ) / (YmaxV n : ℝ)
          ≤ ((n : ℝ) ^ ((3 : ℝ) / 2048) * (n : ℝ) ^ ((2 : ℝ) / 2048)) /
              ((n : ℝ) ^ ((1 : ℝ) / 64) / 2) :=
            div_le_div₀ (by positivity)
              (mul_le_mul c2.hK1_rpow c2.hΔ0_rpow (Nat.cast_nonneg _) (by positivity))
              (by positivity) c2.hYmax_ge
        _ = 2 * (n : ℝ) ^ ((5 : ℝ) / 2048 - 1 / 64) := by
            rw [← Real.rpow_add hxpos, div_div_eq_mul_div, mul_comm _ (2 : ℝ), mul_div_assoc,
              ← Real.rpow_sub hxpos]; ring_nf
        _ ≤ 2 * (n : ℝ) ^ (-(1 : ℝ) / 2048) :=
            mul_le_mul_of_nonneg_left (rpow_le_of_le_exp hx1 (by norm_num)) (by norm_num)
        _ ≤ 2 * (2 : ℝ) ^ (-80 : ℤ) := by linarith [c1.hsmall_inv]
        _ = (2 : ℝ) ^ (-79 : ℤ) := by norm_num
    have hMZY : (MmaxV n : ℝ) * ((ZminV n : ℝ) * (YmaxV n : ℝ) ^ 2) ≤
        (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 := by
      have hY2 : (YmaxV n : ℝ) ^ 2 ≤ (n : ℝ) ^ ((2 : ℝ) / 64) := by
        calc
          (YmaxV n : ℝ) ^ 2 ≤ ((n : ℝ) ^ ((1 : ℝ) / 64)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) c2.hYmax_le 2
          _ = (n : ℝ) ^ ((2 : ℝ) / 64) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
      have ht2 : (n : ℝ) ^ ((3 : ℝ) / 4) ≤ (t : ℝ) ^ 2 := by
        calc
          (n : ℝ) ^ ((3 : ℝ) / 4) = ((n : ℝ) ^ ((3 : ℝ) / 8)) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
          _ ≤ (t : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) ht_ge_x38 2
      calc
        (MmaxV n : ℝ) * ((ZminV n : ℝ) * (YmaxV n : ℝ) ^ 2)
          ≤ (n : ℝ) ^ ((3 : ℝ) / 8) * ((n : ℝ) ^ ((5 : ℝ) / 2048) * (n : ℝ) ^ ((2 : ℝ) / 64)) :=
            mul_le_mul c2.hMmax_le_x38
              (mul_le_mul c2.hZmin_rpow hY2 (by positivity) (by positivity))
              (by positivity) (by positivity)
        _ = (n : ℝ) ^ ((3 : ℝ) / 8 + 5 / 2048 + 2 / 64) := by
            rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; ring_nf
        _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 2048) * (n : ℝ) ^ ((3 : ℝ) / 4) := by
            rw [← Real.rpow_add hxpos]; exact rpow_le_of_le_exp hx1 (by norm_num)
        _ ≤ (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 :=
            mul_le_mul c1.hsmall_inv ht2 (by positivity) (by positivity)
    have hK1Δ_t : K1V n * (Δ0V n : ℝ) ≤ (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) :=
      hK1Δ_over_t.trans (mul_le_mul_of_nonneg_right hxm14 ht_nn)
    have hΔ_t : (Δ0V n : ℝ) ≤ (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) :=
      hΔ_over_t.trans (mul_le_mul_of_nonneg_right hxm14 ht_nn)
    have hK1_le_t : K1V n ≤ (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) :=
      (le_mul_of_one_le_right c2.hK1_nn hΔ0_ge1).trans hK1Δ_t
    have h4a : (MmaxV n : ℝ) * ((CasymV : ℝ) * (Δ0V n : ℝ) * (t : ℝ)) ≤
        (CasymV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) * (t : ℝ) ^ 2 := by
      calc
        (MmaxV n : ℝ) * ((CasymV : ℝ) * (Δ0V n : ℝ) * (t : ℝ))
          = (CasymV : ℝ) * ((MmaxV n : ℝ) * (Δ0V n : ℝ)) * (t : ℝ) := by ring
        _ ≤ (CasymV : ℝ) * ((2 : ℝ) ^ (-60 : ℤ) * (t : ℝ)) * (t : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hMΔ_t (Nat.cast_nonneg _)) ht_nn
        _ = (CasymV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) * (t : ℝ) ^ 2 := by ring
    have h6 : 64 * K1V n * (CbigV : ℝ) * (MmaxV n : ℝ) * (t : ℝ) ≤
        64 * (KintV : ℝ) * (CbigV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) * (t : ℝ) ^ 2 := by
      calc
        64 * K1V n * (CbigV : ℝ) * (MmaxV n : ℝ) * (t : ℝ)
          = (64 * (KintV : ℝ) * (CbigV : ℝ)) * ((MmaxV n : ℝ) * (Δ0V n : ℝ)) * (t : ℝ) := by
            unfold K1V; ring
        _ ≤ (64 * (KintV : ℝ) * (CbigV : ℝ)) * ((2 : ℝ) ^ (-60 : ℤ) * (t : ℝ)) * (t : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hMΔ_t (by positivity)) ht_nn
        _ = 64 * (KintV : ℝ) * (CbigV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) * (t : ℝ) ^ 2 := by ring
    have h4d : K1V n * (4 * (CbigV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) ^ 2 / (YmaxV n : ℝ)) ≤
        4 * (CbigV : ℝ) * (2 : ℝ) ^ (-79 : ℤ) * (t : ℝ) ^ 2 := by
      calc
        K1V n * (4 * (CbigV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) ^ 2 / (YmaxV n : ℝ))
          = (4 * (CbigV : ℝ)) * (K1V n * (Δ0V n : ℝ) / (YmaxV n : ℝ)) * (t : ℝ) ^ 2 := by ring
        _ ≤ (4 * (CbigV : ℝ)) * (2 : ℝ) ^ (-79 : ℤ) * (t : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hK1Δ_Y (by positivity)) ht2_nn
    have h3a : 4 * δV n * ((Δ0V n : ℝ) * (t : ℝ)) ^ 2 ≤ 4 * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 := by
      calc
        4 * δV n * ((Δ0V n : ℝ) * (t : ℝ)) ^ 2
          = 4 * (δV n * (Δ0V n : ℝ) ^ 2) * (t : ℝ) ^ 2 := by ring
        _ ≤ 4 * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδΔ2 (by norm_num)) ht2_nn
    have h3b : 4 * K1V n * (Δ0V n : ℝ) * (t : ℝ) ≤ 4 * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 := by
      calc
        4 * K1V n * (Δ0V n : ℝ) * (t : ℝ)
          = 4 * (K1V n * (Δ0V n : ℝ)) * (t : ℝ) := by ring
        _ ≤ 4 * ((2 : ℝ) ^ (-80 : ℤ) * (t : ℝ)) * (t : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK1Δ_t (by norm_num)) ht_nn
        _ = 4 * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 := by ring
    have h4c : δV n * ((Δ0V n : ℝ) * (t : ℝ)) * (2 * (CbigV : ℝ) * (t : ℝ)) ≤
        2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 := by
      calc
        δV n * ((Δ0V n : ℝ) * (t : ℝ)) * (2 * (CbigV : ℝ) * (t : ℝ))
          = (2 * (CbigV : ℝ)) * (δV n * (Δ0V n : ℝ)) * (t : ℝ) ^ 2 := by ring
        _ ≤ (2 * (CbigV : ℝ)) * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδΔ (by positivity)) ht2_nn
    have h4e : K1V n * (2 * (CbigV : ℝ) * (t : ℝ)) ≤
        2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 := by
      calc
        K1V n * (2 * (CbigV : ℝ) * (t : ℝ))
          = (2 * (CbigV : ℝ)) * K1V n * (t : ℝ) := by ring
        _ ≤ (2 * (CbigV : ℝ)) * ((2 : ℝ) ^ (-80 : ℤ) * (t : ℝ)) * (t : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK1_le_t (by positivity)) ht_nn
        _ = 2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 := by ring
    have h5 : 16 * δV n * (CbigV : ℝ) ^ 2 * (t : ℝ) ^ 2 ≤
        16 * (CbigV : ℝ) ^ 2 * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 := by
      calc
        16 * δV n * (CbigV : ℝ) ^ 2 * (t : ℝ) ^ 2
          = (16 * (CbigV : ℝ) ^ 2) * δV n * (t : ℝ) ^ 2 := by ring
        _ ≤ (16 * (CbigV : ℝ) ^ 2) * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_le (by positivity)) ht2_nn
    have hp2 : (CbigV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) ≤
        (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 := by
      calc
        (CbigV : ℝ) * (Δ0V n : ℝ) * (t : ℝ)
          ≤ (CbigV : ℝ) * ((2 : ℝ) ^ (-80 : ℤ) * (t : ℝ)) * (t : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ_t hCbig_nn) ht_nn
        _ = (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 := by ring
    have hnum_sum :
        (2 : ℝ) ^ (-49 : ℤ) + (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) +
        (CbigV : ℝ) ^ 2 * (4 * (2 : ℝ) ^ (-80 : ℤ) + 4 * (2 : ℝ) ^ (-80 : ℤ)) +
        2 * (CbigV : ℝ) * (4 * ((CasymV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) + (2 : ℝ) ^ (-80 : ℤ)) +
          2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) +
          (4 * (CbigV : ℝ) * (2 : ℝ) ^ (-79 : ℤ) + 2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ))) +
        16 * (CbigV : ℝ) ^ 2 * (2 : ℝ) ^ (-80 : ℤ) +
        64 * (KintV : ℝ) * (CbigV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) ≤ c5V := by
      unfold CbigV CasymV KintV c5V βV; norm_num
    have h3_comb : (CbigV : ℝ) ^ 2 * (4 * δV n * ((Δ0V n : ℝ) * (t : ℝ)) ^ 2 +
        4 * K1V n * (Δ0V n : ℝ) * (t : ℝ)) ≤
        (CbigV : ℝ) ^ 2 * (4 * (2 : ℝ) ^ (-80 : ℤ) + 4 * (2 : ℝ) ^ (-80 : ℤ)) * (t : ℝ) ^ 2 := by
      have hadd : 4 * δV n * ((Δ0V n : ℝ) * (t : ℝ)) ^ 2 + 4 * K1V n * (Δ0V n : ℝ) * (t : ℝ) ≤
          (4 * (2 : ℝ) ^ (-80 : ℤ) + 4 * (2 : ℝ) ^ (-80 : ℤ)) * (t : ℝ) ^ 2 := by linarith
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hadd (sq_nonneg (CbigV : ℝ))
    have h4_in : 4 * (MmaxV n : ℝ) * ((CasymV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) +
          (ZminV n : ℝ) * (YmaxV n : ℝ) ^ 2) +
        δV n * ((Δ0V n : ℝ) * (t : ℝ)) * (2 * (CbigV : ℝ) * (t : ℝ)) +
        K1V n * (4 * (CbigV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) ^ 2 / (YmaxV n : ℝ) +
          2 * (CbigV : ℝ) * (t : ℝ)) ≤
        (4 * ((CasymV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) + (2 : ℝ) ^ (-80 : ℤ)) +
          2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) +
          (4 * (CbigV : ℝ) * (2 : ℝ) ^ (-79 : ℤ) + 2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ))) *
          (t : ℝ) ^ 2 := by
      have h4ab : 4 * (MmaxV n : ℝ) * ((CasymV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) +
          (ZminV n : ℝ) * (YmaxV n : ℝ) ^ 2) ≤
          4 * ((CasymV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) + (2 : ℝ) ^ (-80 : ℤ)) * (t : ℝ) ^ 2 := by
        have hlin : (MmaxV n : ℝ) * ((CasymV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) +
            (ZminV n : ℝ) * (YmaxV n : ℝ) ^ 2) =
            (MmaxV n : ℝ) * ((CasymV : ℝ) * (Δ0V n : ℝ) * (t : ℝ)) +
            (MmaxV n : ℝ) * ((ZminV n : ℝ) * (YmaxV n : ℝ) ^ 2) := by ring
        have hrhs : 4 * ((CasymV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) + (2 : ℝ) ^ (-80 : ℤ)) * (t : ℝ) ^ 2 =
            4 * ((CasymV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) * (t : ℝ) ^ 2 +
              (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2) := by ring
        linarith
      have h4de : K1V n * (4 * (CbigV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) ^ 2 / (YmaxV n : ℝ) +
          2 * (CbigV : ℝ) * (t : ℝ)) ≤
          (4 * (CbigV : ℝ) * (2 : ℝ) ^ (-79 : ℤ) + 2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ)) *
            (t : ℝ) ^ 2 := by
        have hlin : K1V n * (4 * (CbigV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) ^ 2 / (YmaxV n : ℝ) +
            2 * (CbigV : ℝ) * (t : ℝ)) =
            K1V n * (4 * (CbigV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) ^ 2 / (YmaxV n : ℝ)) +
            K1V n * (2 * (CbigV : ℝ) * (t : ℝ)) := by ring
        have hrhs : (4 * (CbigV : ℝ) * (2 : ℝ) ^ (-79 : ℤ) +
            2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ)) * (t : ℝ) ^ 2 =
            4 * (CbigV : ℝ) * (2 : ℝ) ^ (-79 : ℤ) * (t : ℝ) ^ 2 +
            2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 := by ring
        rw [hlin, hrhs]
        exact add_le_add h4d h4e
      have hrhs : (4 * ((CasymV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) + (2 : ℝ) ^ (-80 : ℤ)) +
          2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) +
          (4 * (CbigV : ℝ) * (2 : ℝ) ^ (-79 : ℤ) + 2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ))) *
          (t : ℝ) ^ 2 =
          4 * ((CasymV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) + (2 : ℝ) ^ (-80 : ℤ)) * (t : ℝ) ^ 2 +
          2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 +
          (4 * (CbigV : ℝ) * (2 : ℝ) ^ (-79 : ℤ) + 2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ)) *
            (t : ℝ) ^ 2 := by ring
      rw [hrhs]
      exact add_le_add (add_le_add h4ab h4c) h4de
    have h4_comb : 2 * (CbigV : ℝ) * (4 * (MmaxV n : ℝ) *
          ((CasymV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) + (ZminV n : ℝ) * (YmaxV n : ℝ) ^ 2) +
        δV n * ((Δ0V n : ℝ) * (t : ℝ)) * (2 * (CbigV : ℝ) * (t : ℝ)) +
        K1V n * (4 * (CbigV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) ^ 2 / (YmaxV n : ℝ) +
          2 * (CbigV : ℝ) * (t : ℝ))) ≤
        2 * (CbigV : ℝ) * (4 * ((CasymV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) + (2 : ℝ) ^ (-80 : ℤ)) +
          2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) +
          (4 * (CbigV : ℝ) * (2 : ℝ) ^ (-79 : ℤ) + 2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ))) *
          (t : ℝ) ^ 2 := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left h4_in (by positivity : 0 ≤ 2 * (CbigV : ℝ))
    have hcomb := mul_le_mul_of_nonneg_right hnum_sum ht2_nn
    have hcomb_eq :
        ((2 : ℝ) ^ (-49 : ℤ) + (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) +
        (CbigV : ℝ) ^ 2 * (4 * (2 : ℝ) ^ (-80 : ℤ) + 4 * (2 : ℝ) ^ (-80 : ℤ)) +
        2 * (CbigV : ℝ) * (4 * ((CasymV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) + (2 : ℝ) ^ (-80 : ℤ)) +
          2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) +
          (4 * (CbigV : ℝ) * (2 : ℝ) ^ (-79 : ℤ) + 2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ))) +
        16 * (CbigV : ℝ) ^ 2 * (2 : ℝ) ^ (-80 : ℤ) +
        64 * (KintV : ℝ) * (CbigV : ℝ) * (2 : ℝ) ^ (-60 : ℤ)) * (t : ℝ) ^ 2 =
        (2 : ℝ) ^ (-49 : ℤ) * (t : ℝ) ^ 2 + (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 +
        (CbigV : ℝ) ^ 2 * (4 * (2 : ℝ) ^ (-80 : ℤ) + 4 * (2 : ℝ) ^ (-80 : ℤ)) * (t : ℝ) ^ 2 +
        2 * (CbigV : ℝ) * (4 * ((CasymV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) + (2 : ℝ) ^ (-80 : ℤ)) +
          2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) +
          (4 * (CbigV : ℝ) * (2 : ℝ) ^ (-79 : ℤ) + 2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ))) *
          (t : ℝ) ^ 2 +
        16 * (CbigV : ℝ) ^ 2 * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 +
        64 * (KintV : ℝ) * (CbigV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) * (t : ℝ) ^ 2 := by ring
    rw [hcomb_eq] at hcomb
    exact (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hp1 hp2) h3_comb) h4_comb) h5) h6).trans hcomb
  have hL35_le : 2 * ((6 * (rV n : ℝ)) * (kV n : ℝ) + c5V * (kV n : ℝ) ^ 2 +
      (c5V + 10) * (6 * (rV n : ℝ)) * (kV n : ℝ)) ≤ βV * (kV n : ℝ) ^ 2 := by
    have hrk : (rV n : ℝ) ≤ (2 : ℝ) ^ (-40 : ℤ) * (kV n : ℝ) := by
      have hk_ge_x12 : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (kV n : ℝ) := by
        have h1 : (1 : ℝ) ≤ (1 / 2 : ℝ) * CkV := by unfold CkV; norm_num
        have h2 : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
          rw [c1.hsqrt_xL]; exact le_mul_of_one_le_right (by positivity) c1.hLhalf_ge1
        nlinarith [c1.hk_ge_half]
      calc
        (rV n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := c1.hr_le
        _ = (n : ℝ) ^ (-(3 : ℝ) / 8) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_add hxpos]; ring_nf
        _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 2048) * (kV n : ℝ) :=
            mul_le_mul (rpow_le_of_le_exp hx1 (by norm_num)) hk_ge_x12 (by positivity) (by positivity)
        _ ≤ (2 : ℝ) ^ (-80 : ℤ) * (kV n : ℝ) := mul_le_mul_of_nonneg_right c1.hsmall_inv (Nat.cast_nonneg _)
        _ ≤ (2 : ℝ) ^ (-40 : ℤ) * (kV n : ℝ) :=
            mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
    have hcoeff : 2 * (6 * (c5V + 11) * (2 : ℝ) ^ (-40 : ℤ) + c5V) ≤ βV := by
      unfold c5V βV; norm_num
    have hc5_11_nn : 0 ≤ 12 * (c5V + 11) := by unfold c5V βV; norm_num
    have hrk_k : (rV n : ℝ) * (kV n : ℝ) ≤ (2 : ℝ) ^ (-40 : ℤ) * (kV n : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hrk (Nat.cast_nonneg (α := ℝ) (kV n))
      simpa [sq, mul_assoc] using this
    calc
      2 * ((6 * (rV n : ℝ)) * (kV n : ℝ) + c5V * (kV n : ℝ) ^ 2 +
          (c5V + 10) * (6 * (rV n : ℝ)) * (kV n : ℝ))
        = (12 * (c5V + 11)) * ((rV n : ℝ) * (kV n : ℝ)) + 2 * c5V * (kV n : ℝ) ^ 2 := by ring
      _ ≤ (12 * (c5V + 11)) * ((2 : ℝ) ^ (-40 : ℤ) * (kV n : ℝ) ^ 2) +
            2 * c5V * (kV n : ℝ) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hrk_k hc5_11_nn) le_rfl
      _ = (2 * (6 * (c5V + 11) * (2 : ℝ) ^ (-40 : ℤ) + c5V)) * (kV n : ℝ) ^ 2 := by ring
      _ ≤ βV * (kV n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  exact ⟨hL51_le, hL35_le⟩
private structure SparseAsymHyp (n : ℕ) : Prop where
  hδ0 : 0 < δV n
  hη1 : δV n < 1
  hS_c1a : (mV n : ℝ) ^ ((1 : ℝ) / (KintV : ℝ)) * (MsumV n : ℝ) * pV n ≤ δV n
  hS_c1b : (NV n : ℝ) ^ ((1 : ℝ) / (KintV : ℝ)) * (MsumV n : ℝ) * pV n ≤ δV n
  hS_base : (MsumV n : ℝ) ≤ Real.sqrt (Real.exp 1 * (NV n : ℝ) * ((Δ0V n : ℝ) * (KintV : ℝ) / δV n))
  hS_c2 : (mV n : ℝ) ^ ((1 : ℝ) / (KintV : ℝ)) *
      Real.sqrt (Real.exp 1 * (NV n : ℝ) * ((Δ0V n : ℝ) * (KintV : ℝ) / δV n)) * pV n ≤ δV n
  hA_c1a : (mV n : ℝ) ^ ((1 : ℝ) / (2 * KintV : ℝ)) * (YmaxV n : ℝ) * pV n ≤ δV n
  hA_c1b : ((mV n : ℝ) * (NV n : ℝ)) ^ ((1 : ℝ) / (2 * KintV : ℝ)) * (MsumV n : ℝ) * pV n ≤ δV n
  hA_base : (MsumV n : ℝ) ≤ Real.sqrt (Real.exp 1 * (NV n : ℝ))
  hA_c2a : (mV n : ℝ) ^ ((1 : ℝ) / (2 * KintV : ℝ)) *
      Real.sqrt (Real.exp 1 * (NV n : ℝ)) * (YmaxV n : ℝ) * pV n ≤ δV n
  hA_c2b : (mV n : ℝ) ^ ((1 : ℝ) / (2 * KintV : ℝ)) *
      Real.sqrt (Real.exp 1 * (NV n : ℝ)) * pV n ≤ δV n
  hgeom : (Δ0V n : ℝ) ^ 2 * δV n ≤ 1 / 2
  hηKint : (δV n) ^ KintV ≤ (2 : ℝ) ^ (-80 : ℤ)
  hgeom2 : (δV n) ^ KintV ≤ 1 / 2

private lemma msv_sparse_asym_bounds {n : ℕ} (hb : AsympBase n) (c1 : CoreBounds1 n)
    (c2 : CoreBounds2 n) : SparseAsymHyp n := by
  have hx1 := c1.hx1
  have hxpos := c1.hxpos
  have hp0 := c1.hp0
  have he_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he_gt2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hδ0 : 0 < δV n := by unfold δV; exact Real.rpow_pos_of_pos hxpos _
  have hη1 : δV n < 1 := by
    unfold δV
    calc
      (n : ℝ) ^ (-(1 : ℝ) / 64) ≤ (n : ℝ) ^ (-(1 : ℝ) / 2048) := rpow_le_of_le_exp hx1 (by norm_num)
      _ ≤ (2 : ℝ) ^ (-80 : ℤ) := c1.hsmall_inv
      _ < 1 := by norm_num
  have hm_1_128 : (mV n : ℝ) ^ ((1 : ℝ) / (KintV : ℝ)) ≤ (n : ℝ) ^ ((9 : ℝ) / 2048) := by
    calc
      (mV n : ℝ) ^ ((1 : ℝ) / (KintV : ℝ))
        ≤ ((n : ℝ) ^ ((1 : ℝ) / 2 + 3 / 2048)) ^ ((1 : ℝ) / (KintV : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) c1.hm_le_rpow (by positivity)
      _ = (n : ℝ) ^ (((1 : ℝ) / 2 + 3 / 2048) * ((1 : ℝ) / (KintV : ℝ))) :=
          (Real.rpow_mul hxpos.le _ _).symm
      _ ≤ (n : ℝ) ^ ((9 : ℝ) / 2048) := rpow_le_of_le_exp hx1 (by unfold KintV; norm_num)
  have hm_1_256 : (mV n : ℝ) ^ ((1 : ℝ) / (2 * KintV : ℝ)) ≤ (n : ℝ) ^ ((5 : ℝ) / 2048) := by
    calc
      (mV n : ℝ) ^ ((1 : ℝ) / (2 * KintV : ℝ))
        ≤ ((n : ℝ) ^ ((1 : ℝ) / 2 + 3 / 2048)) ^ ((1 : ℝ) / (2 * KintV : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) c1.hm_le_rpow (by positivity)
      _ = (n : ℝ) ^ (((1 : ℝ) / 2 + 3 / 2048) * ((1 : ℝ) / (2 * KintV : ℝ))) :=
          (Real.rpow_mul hxpos.le _ _).symm
      _ ≤ (n : ℝ) ^ ((5 : ℝ) / 2048) := rpow_le_of_le_exp hx1 (by unfold KintV; norm_num)
  have hN_1_128 : (NV n : ℝ) ^ ((1 : ℝ) / (KintV : ℝ)) ≤ (n : ℝ) ^ ((15 : ℝ) / 2048) := by
    calc
      (NV n : ℝ) ^ ((1 : ℝ) / (KintV : ℝ))
        ≤ ((n : ℝ) ^ ((7 : ℝ) / 8 + 1 / 2048)) ^ ((1 : ℝ) / (KintV : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) c1.hN_le_rpow (by positivity)
      _ = (n : ℝ) ^ (((7 : ℝ) / 8 + 1 / 2048) * ((1 : ℝ) / (KintV : ℝ))) :=
          (Real.rpow_mul hxpos.le _ _).symm
      _ ≤ (n : ℝ) ^ ((15 : ℝ) / 2048) := rpow_le_of_le_exp hx1 (by unfold KintV; norm_num)
  have hmN_1_256 : ((mV n : ℝ) * (NV n : ℝ)) ^ ((1 : ℝ) / (2 * KintV : ℝ)) ≤ (n : ℝ) ^ ((12 : ℝ) / 2048) := by
    have hmN_le : (mV n : ℝ) * (NV n : ℝ) ≤ (n : ℝ) ^ ((11 : ℝ) / 8 + 4 / 2048) := by
      calc
        (mV n : ℝ) * (NV n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + 3 / 2048) * (n : ℝ) ^ ((7 : ℝ) / 8 + 1 / 2048) :=
          mul_le_mul c1.hm_le_rpow c1.hN_le_rpow (Nat.cast_nonneg _) (by positivity)
        _ = (n : ℝ) ^ ((11 : ℝ) / 8 + 4 / 2048) := by rw [← Real.rpow_add hxpos]; ring_nf
    calc
      ((mV n : ℝ) * (NV n : ℝ)) ^ ((1 : ℝ) / (2 * KintV : ℝ))
        ≤ ((n : ℝ) ^ ((11 : ℝ) / 8 + 4 / 2048)) ^ ((1 : ℝ) / (2 * KintV : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hmN_le (by positivity)
      _ = (n : ℝ) ^ (((11 : ℝ) / 8 + 4 / 2048) * ((1 : ℝ) / (2 * KintV : ℝ))) :=
          (Real.rpow_mul hxpos.le _ _).symm
      _ ≤ (n : ℝ) ^ ((12 : ℝ) / 2048) := rpow_le_of_le_exp hx1 (by unfold KintV; norm_num)
  have hS_c1a : (mV n : ℝ) ^ ((1 : ℝ) / (KintV : ℝ)) * (MsumV n : ℝ) * pV n ≤ δV n := by
    unfold δV
    calc
      (mV n : ℝ) ^ ((1 : ℝ) / (KintV : ℝ)) * (MsumV n : ℝ) * pV n
        ≤ (n : ℝ) ^ ((9 : ℝ) / 2048) * (n : ℝ) ^ ((3 : ℝ) / 8 + 6 / 2048) * (n : ℝ) ^ (-(1 : ℝ) / 2) :=
          mul_le_mul (mul_le_mul hm_1_128 c2.hMsum_rpow (Nat.cast_nonneg _) (by positivity))
            c1.hp_le_rpow c1.hp0 (by positivity)
      _ = (n : ℝ) ^ ((9 : ℝ) / 2048 + ((3 : ℝ) / 8 + 6 / 2048) + (-(1 : ℝ) / 2)) := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
      _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 64) := rpow_le_of_le_exp hx1 (by norm_num)
  have hS_c1b : (NV n : ℝ) ^ ((1 : ℝ) / (KintV : ℝ)) * (MsumV n : ℝ) * pV n ≤ δV n := by
    unfold δV
    calc
      (NV n : ℝ) ^ ((1 : ℝ) / (KintV : ℝ)) * (MsumV n : ℝ) * pV n
        ≤ (n : ℝ) ^ ((15 : ℝ) / 2048) * (n : ℝ) ^ ((3 : ℝ) / 8 + 6 / 2048) * (n : ℝ) ^ (-(1 : ℝ) / 2) :=
          mul_le_mul (mul_le_mul hN_1_128 c2.hMsum_rpow (Nat.cast_nonneg _) (by positivity))
            c1.hp_le_rpow c1.hp0 (by positivity)
      _ = (n : ℝ) ^ ((15 : ℝ) / 2048 + ((3 : ℝ) / 8 + 6 / 2048) + (-(1 : ℝ) / 2)) := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
      _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 64) := rpow_le_of_le_exp hx1 (by norm_num)
  have hsqrt_eN_ge : (n : ℝ) ^ ((7 : ℝ) / 16 - 1 / 4096) ≤ Real.sqrt (Real.exp 1 * (NV n : ℝ)) := by
    have h1 : (n : ℝ) ^ ((7 : ℝ) / 8 - 1 / 2048) ≤ Real.exp 1 * (NV n : ℝ) :=
      c1.hN_ge_rpow.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith))
    calc
      (n : ℝ) ^ ((7 : ℝ) / 16 - 1 / 4096) = Real.sqrt ((n : ℝ) ^ ((7 : ℝ) / 8 - 1 / 2048)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hxpos.le]; norm_num
      _ ≤ Real.sqrt (Real.exp 1 * (NV n : ℝ)) := Real.sqrt_le_sqrt h1
  have h_eN_le : Real.exp 1 * (NV n : ℝ) ≤ (n : ℝ) ^ ((7 : ℝ) / 8 + 2 / 2048) := by
    calc
      Real.exp 1 * (NV n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) * (n : ℝ) ^ ((7 : ℝ) / 8 + 1 / 2048) :=
        mul_le_mul (le_trans he_lt3.le (le_trans (by norm_num) hb.hC_le)) c1.hN_le_rpow
          (Nat.cast_nonneg _) (by positivity)
      _ = (n : ℝ) ^ ((7 : ℝ) / 8 + 2 / 2048) := by rw [← Real.rpow_add hxpos]; ring_nf
  have hsqrt_eN_le : Real.sqrt (Real.exp 1 * (NV n : ℝ)) ≤ (n : ℝ) ^ ((7 : ℝ) / 16 + 1 / 2048) := by
    calc
      Real.sqrt (Real.exp 1 * (NV n : ℝ)) ≤ Real.sqrt ((n : ℝ) ^ ((7 : ℝ) / 8 + 2 / 2048)) :=
        Real.sqrt_le_sqrt h_eN_le
      _ = (n : ℝ) ^ ((7 : ℝ) / 16 + 1 / 2048) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hxpos.le]; norm_num
  have hA_base : (MsumV n : ℝ) ≤ Real.sqrt (Real.exp 1 * (NV n : ℝ)) :=
    c2.hMsum_rpow.trans ((rpow_le_of_le_exp hx1 (by norm_num)).trans hsqrt_eN_ge)
  have hS_base :
      (MsumV n : ℝ) ≤ Real.sqrt (Real.exp 1 * (NV n : ℝ) * ((Δ0V n : ℝ) * (KintV : ℝ) / δV n)) := by
    have hfac : (1 : ℝ) ≤ (Δ0V n : ℝ) * (KintV : ℝ) / δV n := by
      rw [one_le_div hδ0]
      have h1 : (1 : ℝ) ≤ (Δ0V n : ℝ) * (KintV : ℝ) := by
        have hΔ1 : (1 : ℝ) ≤ (Δ0V n : ℝ) := by exact_mod_cast c2.hΔ0_1
        have hK1' : (1 : ℝ) ≤ (KintV : ℝ) := by unfold KintV; norm_num
        nlinarith
      linarith [hη1]
    exact hA_base.trans (Real.sqrt_le_sqrt (le_mul_of_one_le_right (by positivity) hfac))
  have hS_c2 : (mV n : ℝ) ^ ((1 : ℝ) / (KintV : ℝ)) *
      Real.sqrt (Real.exp 1 * (NV n : ℝ) * ((Δ0V n : ℝ) * (KintV : ℝ) / δV n)) * pV n ≤ δV n := by
    have hrad : Real.exp 1 * (NV n : ℝ) * ((Δ0V n : ℝ) * (KintV : ℝ) / δV n) ≤
        (n : ℝ) ^ ((7 : ℝ) / 8 + 1 / 64 + 5 / 2048) := by
      have h2 : (Δ0V n : ℝ) * (KintV : ℝ) / δV n ≤ (n : ℝ) ^ ((1 : ℝ) / 64 + 3 / 2048) := by
        have hδ_inv : (1 : ℝ) / δV n = (n : ℝ) ^ ((1 : ℝ) / 64) := by
          unfold δV
          rw [show -(1 : ℝ) / 64 = -((1 : ℝ) / 64) by ring, Real.rpow_neg hxpos.le, one_div, inv_inv]
        calc
          (Δ0V n : ℝ) * (KintV : ℝ) / δV n = ((Δ0V n : ℝ) * (KintV : ℝ)) * (1 / δV n) := by ring
          _ ≤ ((n : ℝ) ^ ((2 : ℝ) / 2048) * (n : ℝ) ^ ((1 : ℝ) / 2048)) * (n : ℝ) ^ ((1 : ℝ) / 64) := by
            rw [hδ_inv]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul c2.hΔ0_rpow (le_trans (by unfold KintV; norm_num) hb.hC_le)
                (by positivity) (by positivity))
              (by positivity)
          _ = (n : ℝ) ^ ((1 : ℝ) / 64 + 3 / 2048) := by
            rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; ring_nf
      calc
        Real.exp 1 * (NV n : ℝ) * ((Δ0V n : ℝ) * (KintV : ℝ) / δV n)
          ≤ (n : ℝ) ^ ((7 : ℝ) / 8 + 2 / 2048) * (n : ℝ) ^ ((1 : ℝ) / 64 + 3 / 2048) :=
            mul_le_mul h_eN_le h2 (by positivity) (by positivity)
        _ = (n : ℝ) ^ ((7 : ℝ) / 8 + 1 / 64 + 5 / 2048) := by rw [← Real.rpow_add hxpos]; ring_nf
    have hsq : Real.sqrt (Real.exp 1 * (NV n : ℝ) * ((Δ0V n : ℝ) * (KintV : ℝ) / δV n)) ≤
        (n : ℝ) ^ ((7 : ℝ) / 16 + 1 / 128 + 3 / 2048) := by
      calc
        Real.sqrt (Real.exp 1 * (NV n : ℝ) * ((Δ0V n : ℝ) * (KintV : ℝ) / δV n))
          ≤ Real.sqrt ((n : ℝ) ^ ((7 : ℝ) / 8 + 1 / 64 + 5 / 2048)) := Real.sqrt_le_sqrt hrad
        _ = (n : ℝ) ^ (((7 : ℝ) / 8 + 1 / 64 + 5 / 2048) * ((1 : ℝ) / 2)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hxpos.le]
        _ ≤ (n : ℝ) ^ ((7 : ℝ) / 16 + 1 / 128 + 3 / 2048) := rpow_le_of_le_exp hx1 (by norm_num)
    unfold δV
    calc
      (mV n : ℝ) ^ ((1 : ℝ) / (KintV : ℝ)) *
          Real.sqrt (Real.exp 1 * (NV n : ℝ) * ((Δ0V n : ℝ) * (KintV : ℝ) / (n : ℝ) ^ (-(1 : ℝ) / 64))) *
          pV n
        ≤ (n : ℝ) ^ ((9 : ℝ) / 2048) * (n : ℝ) ^ ((7 : ℝ) / 16 + 1 / 128 + 3 / 2048) *
            (n : ℝ) ^ (-(1 : ℝ) / 2) :=
          mul_le_mul (mul_le_mul hm_1_128 hsq (Real.sqrt_nonneg _) (by positivity))
            c1.hp_le_rpow c1.hp0 (by positivity)
      _ = (n : ℝ) ^ ((9 : ℝ) / 2048 + ((7 : ℝ) / 16 + 1 / 128 + 3 / 2048) + (-(1 : ℝ) / 2)) := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
      _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 64) := rpow_le_of_le_exp hx1 (by norm_num)
  have hA_c1a : (mV n : ℝ) ^ ((1 : ℝ) / (2 * KintV : ℝ)) * (YmaxV n : ℝ) * pV n ≤ δV n := by
    unfold δV
    calc
      (mV n : ℝ) ^ ((1 : ℝ) / (2 * KintV : ℝ)) * (YmaxV n : ℝ) * pV n
        ≤ (n : ℝ) ^ ((5 : ℝ) / 2048) * (n : ℝ) ^ ((1 : ℝ) / 64) * (n : ℝ) ^ (-(1 : ℝ) / 2) :=
          mul_le_mul (mul_le_mul hm_1_256 c2.hYmax_le (Nat.cast_nonneg _) (by positivity))
            c1.hp_le_rpow c1.hp0 (by positivity)
      _ = (n : ℝ) ^ ((5 : ℝ) / 2048 + 1 / 64 + (-(1 : ℝ) / 2)) := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
      _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 64) := rpow_le_of_le_exp hx1 (by norm_num)
  have hA_c1b :
      ((mV n : ℝ) * (NV n : ℝ)) ^ ((1 : ℝ) / (2 * KintV : ℝ)) * (MsumV n : ℝ) * pV n ≤ δV n := by
    unfold δV
    calc
      ((mV n : ℝ) * (NV n : ℝ)) ^ ((1 : ℝ) / (2 * KintV : ℝ)) * (MsumV n : ℝ) * pV n
        ≤ (n : ℝ) ^ ((12 : ℝ) / 2048) * (n : ℝ) ^ ((3 : ℝ) / 8 + 6 / 2048) * (n : ℝ) ^ (-(1 : ℝ) / 2) :=
          mul_le_mul (mul_le_mul hmN_1_256 c2.hMsum_rpow (Nat.cast_nonneg _) (by positivity))
            c1.hp_le_rpow c1.hp0 (by positivity)
      _ = (n : ℝ) ^ ((12 : ℝ) / 2048 + ((3 : ℝ) / 8 + 6 / 2048) + (-(1 : ℝ) / 2)) := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
      _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 64) := rpow_le_of_le_exp hx1 (by norm_num)
  have hA_c2a : (mV n : ℝ) ^ ((1 : ℝ) / (2 * KintV : ℝ)) *
      Real.sqrt (Real.exp 1 * (NV n : ℝ)) * (YmaxV n : ℝ) * pV n ≤ δV n := by
    unfold δV
    calc
      (mV n : ℝ) ^ ((1 : ℝ) / (2 * KintV : ℝ)) *
          Real.sqrt (Real.exp 1 * (NV n : ℝ)) * (YmaxV n : ℝ) * pV n
        ≤ (n : ℝ) ^ ((5 : ℝ) / 2048) * (n : ℝ) ^ ((7 : ℝ) / 16 + 1 / 2048) *
            (n : ℝ) ^ ((1 : ℝ) / 64) * (n : ℝ) ^ (-(1 : ℝ) / 2) :=
          mul_le_mul
            (mul_le_mul (mul_le_mul hm_1_256 hsqrt_eN_le (Real.sqrt_nonneg _) (by positivity))
              c2.hYmax_le (Nat.cast_nonneg _) (by positivity))
            c1.hp_le_rpow c1.hp0 (by positivity)
      _ = (n : ℝ) ^ ((5 : ℝ) / 2048 + ((7 : ℝ) / 16 + 1 / 2048) + 1 / 64 + (-(1 : ℝ) / 2)) := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
      _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 64) := rpow_le_of_le_exp hx1 (by norm_num)
  have hA_c2b : (mV n : ℝ) ^ ((1 : ℝ) / (2 * KintV : ℝ)) *
      Real.sqrt (Real.exp 1 * (NV n : ℝ)) * pV n ≤ δV n := by
    have hY1 : (1 : ℝ) ≤ (YmaxV n : ℝ) := by exact_mod_cast c2.hYmax1
    have hle : (mV n : ℝ) ^ ((1 : ℝ) / (2 * KintV : ℝ)) * Real.sqrt (Real.exp 1 * (NV n : ℝ)) * pV n ≤
        (mV n : ℝ) ^ ((1 : ℝ) / (2 * KintV : ℝ)) *
          Real.sqrt (Real.exp 1 * (NV n : ℝ)) * (YmaxV n : ℝ) * pV n := by
      have hnn : 0 ≤ (mV n : ℝ) ^ ((1 : ℝ) / (2 * KintV : ℝ)) *
          Real.sqrt (Real.exp 1 * (NV n : ℝ)) * pV n := by
        have := c1.hp0; positivity
      nlinarith
    exact hle.trans hA_c2a
  have hgeom : (Δ0V n : ℝ) ^ 2 * δV n ≤ 1 / 2 := by
    unfold δV
    calc
      (Δ0V n : ℝ) ^ 2 * (n : ℝ) ^ (-(1 : ℝ) / 64)
        ≤ ((n : ℝ) ^ ((2 : ℝ) / 2048)) ^ 2 * (n : ℝ) ^ (-(1 : ℝ) / 64) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) c2.hΔ0_rpow 2) (by positivity)
      _ = (n : ℝ) ^ ((4 : ℝ) / 2048 - 1 / 64) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le, ← Real.rpow_add hxpos]; ring_nf
      _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 2048) := rpow_le_of_le_exp hx1 (by norm_num)
      _ ≤ (2 : ℝ) ^ (-80 : ℤ) := c1.hsmall_inv
      _ ≤ 1 / 2 := by norm_num
  have hηKint : (δV n) ^ KintV ≤ (2 : ℝ) ^ (-80 : ℤ) := by
    calc
      (δV n) ^ KintV = (n : ℝ) ^ (-(2 : ℝ)) := by
        unfold δV KintV; rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
      _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 2048) := rpow_le_of_le_exp hx1 (by norm_num)
      _ ≤ (2 : ℝ) ^ (-80 : ℤ) := c1.hsmall_inv
  have hgeom2 : (δV n) ^ KintV ≤ 1 / 2 := hηKint.trans (by norm_num)
  exact ⟨hδ0, hη1, hS_c1a, hS_c1b, hS_base, hS_c2, hA_c1a, hA_c1b, hA_base, hA_c2a, hA_c2b,
    hgeom, hηKint, hgeom2⟩

private lemma msv_sec5_prob_lt {n : ℕ} (hb : AsympBase n) (c1 : CoreBounds1 n)
    (c2 : CoreBounds2 n) (sa : SparseAsymHyp n) :
    (mV n : ℝ) * ((NV n).choose (MmaxV n) : ℝ) * (pV n) ^ MmaxV n +
    (NV n : ℝ) * ((mV n).choose (Δ0V n) : ℝ) * (pV n) ^ Δ0V n +
    (∑ h ∈ Finset.Icc 8 (YmaxV n),
      ((mV n).choose h : ℝ) * ((NV n).choose (h + 1) : ℝ) * ((h.choose 8 : ℝ) * (pV n) ^ 8) ^ (h + 1)) +
    (∑ t ∈ Finset.Icc (tminV n) (tmaxV n),
      ((NV n).choose t : ℝ) * ∑ d ∈ Finset.Icc 1 t,
        ((mV n).choose d : ℝ) * ((CbigV * t).choose d : ℝ) *
          (Real.exp 1 * (t : ℝ) * pV n / (CbigV : ℝ)) ^ (CbigV * t)) +
    16 * (Δ0V n : ℝ) ^ 2 * δV n * ((δV n) ^ KintV) ^ 2 +
    8 * (Δ0V n : ℝ) ^ 2 * δV n * ((δV n) ^ KintV) ^ 2 < 1 / 4 := by
  have hx1 := c1.hx1
  have hxpos := c1.hxpos
  have hp0 := c1.hp0
  have he_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hx_ge_2_80 : (2 : ℝ) ^ (80 : ℕ) ≤ (n : ℝ) := by
    calc
      (2 : ℝ) ^ (80 : ℕ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) := hb.hC_le
      _ ≤ (n : ℝ) ^ (1 : ℝ) := rpow_le_of_le_exp hx1 (by norm_num)
      _ = (n : ℝ) := Real.rpow_one _
  have hT0 : (mV n : ℝ) * ((NV n).choose (MmaxV n) : ℝ) * (pV n) ^ MmaxV n < 1 / 24 := by
    have hch := choose_le_mul_div_pow (NV n) (MmaxV n) c2.hMmax1
    have hbase : Real.exp 1 * (NV n : ℝ) / (MmaxV n : ℝ) * pV n ≤ 1 / 2 := by
      have hM1 := c2.hMmax1
      have hMpos : (0 : ℝ) < (MmaxV n : ℝ) := by exact_mod_cast (by omega : 0 < MmaxV n)
      rw [div_mul_eq_mul_div, div_le_iff₀ hMpos]
      nlinarith [c2.hMmax_ge, he_lt3, c2.hNp_ge1]
    have h4L : 4 * Real.log (n : ℝ) ≤ (MmaxV n : ℝ) := by
      have h1 : 4 * Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 2048) := by linarith [hb.hlog_le]
      have h2 : 4 * (n : ℝ) ^ ((1 : ℝ) / 2048) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
        calc
          4 * (n : ℝ) ^ ((1 : ℝ) / 2048) ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) * (n : ℝ) ^ ((1 : ℝ) / 2048) :=
            mul_le_mul_of_nonneg_right (le_trans (by norm_num) hb.hC_le) (by positivity)
          _ = (n : ℝ) ^ ((2 : ℝ) / 2048) := by rw [← Real.rpow_add hxpos]; ring_nf
          _ ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := rpow_le_of_le_exp hx1 (by norm_num)
      linarith [c2.hMmax_ge, c2.hNp_ge]
    calc
      (mV n : ℝ) * ((NV n).choose (MmaxV n) : ℝ) * (pV n) ^ MmaxV n
        ≤ (mV n : ℝ) * ((Real.exp 1 * (NV n : ℝ) / (MmaxV n : ℝ)) ^ MmaxV n * (pV n) ^ MmaxV n) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hch (pow_nonneg c1.hp0 _)) (Nat.cast_nonneg _)
      _ = (mV n : ℝ) * (Real.exp 1 * (NV n : ℝ) / (MmaxV n : ℝ) * pV n) ^ MmaxV n := by rw [← mul_pow]
      _ ≤ (n : ℝ) * (1 / 2 : ℝ) ^ MmaxV n :=
          mul_le_mul c1.hm_le_x (pow_le_pow_left₀ (by have := c1.hp0; positivity) hbase _)
            (by positivity) hxpos.le
      _ ≤ (n : ℝ) * (1 / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (pow_half_le_inv_sq_of_four_log_le hx1 h4L) hxpos.le
      _ = 1 / (n : ℝ) := by field_simp [hxpos.ne']
      _ < 1 / 24 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hT1 : (NV n : ℝ) * ((mV n).choose (Δ0V n) : ℝ) * (pV n) ^ Δ0V n < 1 / 24 := by
    have hch := choose_le_mul_div_pow (mV n) (Δ0V n) c2.hΔ0_1
    have hbase : Real.exp 1 * (mV n : ℝ) / (Δ0V n : ℝ) * pV n ≤ 1 / 2 := by
      have hΔ1 := c2.hΔ0_1
      have hΔpos : (0 : ℝ) < (Δ0V n : ℝ) := by exact_mod_cast (by omega : 0 < Δ0V n)
      rw [div_mul_eq_mul_div, div_le_iff₀ hΔpos]
      have h1 : Real.exp 1 * ((mV n : ℝ) * pV n) ≤ 3 * (2048 * Real.log (n : ℝ)) :=
        mul_le_mul he_lt3.le c1.hmp_le (by have := c1.hp0; positivity) (by norm_num)
      have h2 : Real.exp 1 * (mV n : ℝ) * pV n = Real.exp 1 * ((mV n : ℝ) * pV n) := by ring
      linarith [c2.hΔ0_ge]
    have h4L : 4 * Real.log (n : ℝ) ≤ (Δ0V n : ℝ) := by linarith [c2.hΔ0_ge]
    calc
      (NV n : ℝ) * ((mV n).choose (Δ0V n) : ℝ) * (pV n) ^ Δ0V n
        ≤ (NV n : ℝ) * ((Real.exp 1 * (mV n : ℝ) / (Δ0V n : ℝ)) ^ Δ0V n * (pV n) ^ Δ0V n) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hch (pow_nonneg c1.hp0 _)) (Nat.cast_nonneg _)
      _ = (NV n : ℝ) * (Real.exp 1 * (mV n : ℝ) / (Δ0V n : ℝ) * pV n) ^ Δ0V n := by rw [← mul_pow]
      _ ≤ (n : ℝ) * (1 / 2 : ℝ) ^ Δ0V n :=
          mul_le_mul c1.hN_le_x (pow_le_pow_left₀ (by have := c1.hp0; positivity) hbase _)
            (by positivity) hxpos.le
      _ ≤ (n : ℝ) * (1 / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (pow_half_le_inv_sq_of_four_log_le hx1 h4L) hxpos.le
      _ = 1 / (n : ℝ) := by field_simp [hxpos.ne']
      _ < 1 / 24 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hT2 :
      (∑ h ∈ Finset.Icc 8 (YmaxV n),
        ((mV n).choose h : ℝ) * ((NV n).choose (h + 1) : ℝ) *
          ((h.choose 8 : ℝ) * (pV n) ^ 8) ^ (h + 1)) < 1 / 24 := by
    have hbase : (mV n : ℝ) * (NV n : ℝ) * (YmaxV n : ℝ) ^ 8 * (pV n) ^ 8 ≤ (n : ℝ) ^ (-(2 : ℝ)) := by
      have hY8 : (YmaxV n : ℝ) ^ 8 ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := by
        calc
          (YmaxV n : ℝ) ^ 8 ≤ ((n : ℝ) ^ ((1 : ℝ) / 64)) ^ 8 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) c2.hYmax_le 8
          _ = (n : ℝ) ^ ((1 : ℝ) / 8) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
      have hp8 : (pV n) ^ 8 ≤ (n : ℝ) ^ (-(4 : ℝ)) := by
        calc
          (pV n) ^ 8 ≤ ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ 8 := pow_le_pow_left₀ c1.hp0 c1.hp_le_rpow 8
          _ = (n : ℝ) ^ (-(4 : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
      calc
        (mV n : ℝ) * (NV n : ℝ) * (YmaxV n : ℝ) ^ 8 * (pV n) ^ 8
          ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + 3 / 2048) * (n : ℝ) ^ ((7 : ℝ) / 8 + 1 / 2048) *
              (n : ℝ) ^ ((1 : ℝ) / 8) * (n : ℝ) ^ (-(4 : ℝ)) :=
            mul_le_mul
              (mul_le_mul (mul_le_mul c1.hm_le_rpow c1.hN_le_rpow (Nat.cast_nonneg _) (by positivity))
                hY8 (by positivity) (by positivity))
              hp8 (by have := c1.hp0; positivity) (by positivity)
        _ = (n : ℝ) ^ ((1 : ℝ) / 2 + 3 / 2048 + ((7 : ℝ) / 8 + 1 / 2048) + 1 / 8 + (-(4 : ℝ))) := by
            rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
        _ ≤ (n : ℝ) ^ (-(2 : ℝ)) := rpow_le_of_le_exp hx1 (by norm_num)
    have hterm : ∀ h ∈ Finset.Icc 8 (YmaxV n),
        ((mV n).choose h : ℝ) * ((NV n).choose (h + 1) : ℝ) *
          ((h.choose 8 : ℝ) * (pV n) ^ 8) ^ (h + 1) ≤ (n : ℝ) ^ (-(2 : ℝ)) := by
      intro h hh
      have hhY : h ≤ YmaxV n := (Finset.mem_Icc.mp hh).2
      have hm12 := c1.hm12
      have hm1_r : (1 : ℝ) ≤ (mV n : ℝ) := by exact_mod_cast (by omega : 1 ≤ mV n)
      have h1 : ((mV n).choose h : ℝ) ≤ (mV n : ℝ) ^ (h + 1) :=
        (choose_le_pow_nat_real (mV n) h).trans (pow_le_pow_right₀ hm1_r (Nat.le_succ h))
      have h2 : ((NV n).choose (h + 1) : ℝ) ≤ (NV n : ℝ) ^ (h + 1) :=
        choose_le_pow_nat_real (NV n) (h + 1)
      have h3 : (h.choose 8 : ℝ) ≤ (YmaxV n : ℝ) ^ 8 :=
        (choose_le_pow_nat_real h 8).trans
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hhY) 8)
      calc
        ((mV n).choose h : ℝ) * ((NV n).choose (h + 1) : ℝ) * ((h.choose 8 : ℝ) * (pV n) ^ 8) ^ (h + 1)
          ≤ (mV n : ℝ) ^ (h + 1) * (NV n : ℝ) ^ (h + 1) * ((YmaxV n : ℝ) ^ 8 * (pV n) ^ 8) ^ (h + 1) :=
            mul_le_mul (mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity))
              (pow_le_pow_left₀ (by have := c1.hp0; positivity)
                (mul_le_mul_of_nonneg_right h3 (pow_nonneg c1.hp0 _)) (h + 1))
              (by have := c1.hp0; positivity) (by positivity)
        _ = ((mV n : ℝ) * (NV n : ℝ) * (YmaxV n : ℝ) ^ 8 * (pV n) ^ 8) ^ (h + 1) := by
            simp only [mul_pow]; ring
        _ ≤ ((n : ℝ) ^ (-(2 : ℝ))) ^ (h + 1) :=
            pow_le_pow_left₀ (by have := c1.hp0; positivity) hbase (h + 1)
        _ ≤ ((n : ℝ) ^ (-(2 : ℝ))) ^ 1 :=
            pow_le_pow_of_le_one (by positivity)
              ((rpow_le_of_le_exp hx1 (by norm_num : -(2 : ℝ) ≤ 0)).trans (by simp)) (by omega)
        _ = (n : ℝ) ^ (-(2 : ℝ)) := pow_one _
    have hcard : ((Finset.Icc 8 (YmaxV n)).card : ℝ) ≤ (n : ℝ) := by
      have hnat : (Finset.Icc 8 (YmaxV n)).card ≤ YmaxV n := by simp
      exact (Nat.cast_le.mpr hnat).trans
        (c2.hYmax_le.trans
          ((rpow_le_of_le_exp hx1 (by norm_num : (1 : ℝ) / 64 ≤ 1)).trans (by rw [Real.rpow_one])))
    calc
      ∑ h ∈ Finset.Icc 8 (YmaxV n),
          ((mV n).choose h : ℝ) * ((NV n).choose (h + 1) : ℝ) *
            ((h.choose 8 : ℝ) * (pV n) ^ 8) ^ (h + 1)
        ≤ ∑ _h ∈ Finset.Icc 8 (YmaxV n), (n : ℝ) ^ (-(2 : ℝ)) := Finset.sum_le_sum hterm
      _ = ((Finset.Icc 8 (YmaxV n)).card : ℝ) * (n : ℝ) ^ (-(2 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (n : ℝ) ^ (-(2 : ℝ)) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 1 / (n : ℝ) := by
          rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hxpos.le, Real.rpow_natCast]
          field_simp [hxpos.ne']
      _ < 1 / 24 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hT3 :
      (∑ t ∈ Finset.Icc (tminV n) (tmaxV n),
        ((NV n).choose t : ℝ) * ∑ d ∈ Finset.Icc 1 t,
          ((mV n).choose d : ℝ) * ((CbigV * t).choose d : ℝ) *
            (Real.exp 1 * (t : ℝ) * pV n / (CbigV : ℝ)) ^ (CbigV * t)) < 1 / 24 := by
    have hbase_t : ∀ t ∈ Finset.Icc (tminV n) (tmaxV n),
        2 * (Real.exp 1 * (t : ℝ) * pV n / (CbigV : ℝ)) ≤ (n : ℝ) ^ (-(1 : ℝ) / 16) := by
      intro t ht
      have htle : (t : ℝ) ≤ (tmaxV n : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp ht).2
      have hc : 2 * Real.exp 1 / (CbigV : ℝ) ≤ 1 := by
        have : (CbigV : ℝ) = 1024 := by unfold CbigV; norm_num
        rw [this]; linarith [he_lt3]
      calc
        2 * (Real.exp 1 * (t : ℝ) * pV n / (CbigV : ℝ))
          = (2 * Real.exp 1 / (CbigV : ℝ)) * ((t : ℝ) * pV n) := by ring
        _ ≤ 1 * ((tmaxV n : ℝ) * pV n) :=
            mul_le_mul hc (mul_le_mul_of_nonneg_right htle c1.hp0)
              (by have := c1.hp0; positivity) (by norm_num)
        _ ≤ (n : ℝ) ^ ((3 : ℝ) / 8 + 3 / 2048) * (n : ℝ) ^ (-(1 : ℝ) / 2) := by
            rw [one_mul]; exact mul_le_mul c2.htmax_le_rpow c1.hp_le_rpow c1.hp0 (by positivity)
        _ = (n : ℝ) ^ ((3 : ℝ) / 8 + 3 / 2048 + (-(1 : ℝ) / 2)) := (Real.rpow_add hxpos _ _).symm
        _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 16) := rpow_le_of_le_exp hx1 (by norm_num)
    have hterm_t : ∀ t ∈ Finset.Icc (tminV n) (tmaxV n),
        ((NV n).choose t : ℝ) * ∑ d ∈ Finset.Icc 1 t,
          ((mV n).choose d : ℝ) * ((CbigV * t).choose d : ℝ) *
            (Real.exp 1 * (t : ℝ) * pV n / (CbigV : ℝ)) ^ (CbigV * t) ≤
        (n : ℝ) ^ (-(2 : ℝ)) := by
      intro t ht
      have ht1 : 1 ≤ t := le_trans c2.htmin1 (Finset.mem_Icc.mp ht).1
      have htle_x : (t : ℝ) ≤ (n : ℝ) :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp ht).2).trans
          (c2.htmax_le_rpow.trans
            ((rpow_le_of_le_exp hx1 (by norm_num : (3 : ℝ) / 8 + 3 / 2048 ≤ 1)).trans
              (by rw [Real.rpow_one])))
      have hm12 := c1.hm12
      have hm1_r : (1 : ℝ) ≤ (mV n : ℝ) := by exact_mod_cast (by omega : 1 ≤ mV n)
      have hinner : ∀ d ∈ Finset.Icc 1 t,
          ((mV n).choose d : ℝ) * ((CbigV * t).choose d : ℝ) *
            (Real.exp 1 * (t : ℝ) * pV n / (CbigV : ℝ)) ^ (CbigV * t) ≤
          (n : ℝ) ^ t * ((n : ℝ) ^ (-(64 : ℝ))) ^ t := by
        intro d hd
        have hdt : d ≤ t := (Finset.mem_Icc.mp hd).2
        have h1 : ((mV n).choose d : ℝ) ≤ (n : ℝ) ^ t :=
          (choose_le_pow_nat_real (mV n) d).trans
            ((pow_le_pow_right₀ hm1_r hdt).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) c1.hm_le_x t))
        have h2 : ((CbigV * t).choose d : ℝ) ≤ (2 : ℝ) ^ (CbigV * t) :=
          choose_le_two_pow_real (CbigV * t) d
        have h3 : (2 : ℝ) ^ (CbigV * t) * (Real.exp 1 * (t : ℝ) * pV n / (CbigV : ℝ)) ^ (CbigV * t) ≤
            ((n : ℝ) ^ (-(64 : ℝ))) ^ t := by
          rw [← mul_pow]
          calc
            (2 * (Real.exp 1 * (t : ℝ) * pV n / (CbigV : ℝ))) ^ (CbigV * t)
              ≤ ((n : ℝ) ^ (-(1 : ℝ) / 16)) ^ (CbigV * t) :=
                pow_le_pow_left₀ (by have := c1.hp0; positivity) (hbase_t t ht) (CbigV * t)
            _ = (((n : ℝ) ^ (-(1 : ℝ) / 16)) ^ CbigV) ^ t := pow_mul _ CbigV t
            _ = ((n : ℝ) ^ (-(64 : ℝ))) ^ t := by
                congr 1; unfold CbigV; rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
        rw [mul_assoc]
        exact mul_le_mul h1
          ((mul_le_mul_of_nonneg_right h2 (by have := c1.hp0; positivity)).trans h3)
          (by have := c1.hp0; positivity) (by positivity)
      have hNch : ((NV n).choose t : ℝ) ≤ (n : ℝ) ^ t :=
        (choose_le_pow_nat_real (NV n) t).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) c1.hN_le_x t)
      have hcard_d : ((Finset.Icc 1 t).card : ℝ) ≤ (n : ℝ) := by
        have hnat : (Finset.Icc 1 t).card = t := by simp
        rw [hnat]; exact htle_x
      calc
        ((NV n).choose t : ℝ) * ∑ d ∈ Finset.Icc 1 t,
            ((mV n).choose d : ℝ) * ((CbigV * t).choose d : ℝ) *
              (Real.exp 1 * (t : ℝ) * pV n / (CbigV : ℝ)) ^ (CbigV * t)
          ≤ (n : ℝ) ^ t * ∑ _d ∈ Finset.Icc 1 t, ((n : ℝ) ^ t * ((n : ℝ) ^ (-(64 : ℝ))) ^ t) :=
            mul_le_mul hNch (Finset.sum_le_sum hinner)
              (Finset.sum_nonneg fun _ _ => by have := c1.hp0; positivity) (by positivity)
        _ = ((Finset.Icc 1 t).card : ℝ) * ((n : ℝ) ^ t * (n : ℝ) ^ t * ((n : ℝ) ^ (-(64 : ℝ))) ^ t) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ = ((Finset.Icc 1 t).card : ℝ) * ((n : ℝ) ^ (-(62 : ℝ))) ^ t := by
            congr 1
            rw [← mul_pow, ← mul_pow]
            congr 1
            calc
              (n : ℝ) * (n : ℝ) * (n : ℝ) ^ (-(64 : ℝ))
                = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(64 : ℝ)) := by
                  rw [Real.rpow_one]
              _ = (n : ℝ) ^ (-(62 : ℝ)) := by
                  rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; norm_num
        _ ≤ (n : ℝ) * ((n : ℝ) ^ (-(62 : ℝ))) ^ 1 :=
            mul_le_mul hcard_d
              (pow_le_pow_of_le_one (by positivity)
                ((rpow_le_of_le_exp hx1 (by norm_num : -(62 : ℝ) ≤ 0)).trans (by simp)) ht1)
              (by positivity) hxpos.le
        _ = (n : ℝ) ^ (-(61 : ℝ)) := by
            rw [pow_one]
            calc
              (n : ℝ) * (n : ℝ) ^ (-(62 : ℝ)) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(62 : ℝ)) := by
                rw [Real.rpow_one]
              _ = (n : ℝ) ^ (-(61 : ℝ)) := by rw [← Real.rpow_add hxpos]; norm_num
        _ ≤ (n : ℝ) ^ (-(2 : ℝ)) := rpow_le_of_le_exp hx1 (by norm_num)
    have hcard_t : ((Finset.Icc (tminV n) (tmaxV n)).card : ℝ) ≤ (n : ℝ) := by
      have hnat : (Finset.Icc (tminV n) (tmaxV n)).card ≤ tmaxV n := by
        have := c2.htmin1; simp; omega
      exact (Nat.cast_le.mpr hnat).trans
        (c2.htmax_le_rpow.trans
          ((rpow_le_of_le_exp hx1 (by norm_num : (3 : ℝ) / 8 + 3 / 2048 ≤ 1)).trans
            (by rw [Real.rpow_one])))
    calc
      ∑ t ∈ Finset.Icc (tminV n) (tmaxV n),
          ((NV n).choose t : ℝ) * ∑ d ∈ Finset.Icc 1 t,
            ((mV n).choose d : ℝ) * ((CbigV * t).choose d : ℝ) *
              (Real.exp 1 * (t : ℝ) * pV n / (CbigV : ℝ)) ^ (CbigV * t)
        ≤ ∑ _t ∈ Finset.Icc (tminV n) (tmaxV n), (n : ℝ) ^ (-(2 : ℝ)) := Finset.sum_le_sum hterm_t
      _ = ((Finset.Icc (tminV n) (tmaxV n)).card : ℝ) * (n : ℝ) ^ (-(2 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (n : ℝ) ^ (-(2 : ℝ)) := mul_le_mul_of_nonneg_right hcard_t (by positivity)
      _ = 1 / (n : ℝ) := by
          rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hxpos.le, Real.rpow_natCast]
          field_simp [hxpos.ne']
      _ < 1 / 24 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hT45 :
      16 * (Δ0V n : ℝ) ^ 2 * δV n * ((δV n) ^ KintV) ^ 2 +
      8 * (Δ0V n : ℝ) ^ 2 * δV n * ((δV n) ^ KintV) ^ 2 < 1 / 12 := by
    have h1 : (Δ0V n : ℝ) ^ 2 * δV n * ((δV n) ^ KintV) ^ 2 ≤
        (1 / 2 : ℝ) * ((2 : ℝ) ^ (-80 : ℤ)) ^ 2 :=
      mul_le_mul sa.hgeom (pow_le_pow_left₀ (pow_nonneg sa.hδ0.le _) sa.hηKint 2)
        (by positivity) (by norm_num)
    have h2 : 24 * ((1 / 2 : ℝ) * ((2 : ℝ) ^ (-80 : ℤ)) ^ 2) < 1 / 12 := by norm_num
    linarith
  linarith

private lemma msv_ind_bounds {n : ℕ} (hb : AsympBase n) (c1 : CoreBounds1 n) :
    3 * (1 - pV n / 3) ^ kV n ≤ qV ∧
    4 * qV ≤ Real.exp (-2) ∧
    2 * (n.choose (kV n) : ℝ) *
      (Real.exp (-(mV n : ℝ)) +
        12 * (Real.exp 1 * (mV n : ℝ) / ((mV n / 12 : ℕ) : ℝ) * (6 * βV)) ^ (mV n / 12)) < 1 / 2 := by
  have hxpos := c1.hxpos
  have he_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he_gt2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hmiss : 3 * (1 - pV n / 3) ^ kV n ≤ qV := by
    have h1 : (1 - pV n / 3) ^ kV n ≤ Real.exp (-(pV n * (kV n : ℝ) / 3)) := by
      calc
        (1 - pV n / 3) ^ kV n ≤ (Real.exp (-(pV n / 3))) ^ kV n :=
          pow_le_pow_left₀ (by linarith [c1.hp1]) (one_sub_le_exp_neg (pV n / 3)) (kV n)
        _ = Real.exp (-(pV n * (kV n : ℝ) / 3)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have h2 : Real.exp (-(pV n * (kV n : ℝ) / 3)) ≤ Real.exp (-10) :=
      Real.exp_le_exp.mpr (by linarith [c1.hpk_ge])
    have h3 : 3 * Real.exp (-10) ≤ Real.exp (-2) / 4 := by
      have he8 : (12 : ℝ) ≤ Real.exp 8 := by
        calc
          (12 : ℝ) ≤ 2 ^ 8 := by norm_num
          _ ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) he_gt2.le 8
          _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
      have hmul : Real.exp (-10) * Real.exp 8 = Real.exp (-2) := by rw [← Real.exp_add]; norm_num
      have hexp_pos : 0 < Real.exp (-10) := Real.exp_pos _
      nlinarith
    unfold qV
    linarith
  have hq_exp : 4 * qV ≤ Real.exp (-2) := by unfold qV; linarith
  have hInd_lt :
      2 * (n.choose (kV n) : ℝ) *
        (Real.exp (-(mV n : ℝ)) +
          12 * (Real.exp 1 * (mV n : ℝ) / ((mV n / 12 : ℕ) : ℝ) * (6 * βV)) ^ (mV n / 12)) < 1 / 2 := by
    have hnk : (n.choose (kV n) : ℝ) ≤ Real.exp ((kV n : ℝ) * Real.log (n : ℝ)) := by
      calc
        (n.choose (kV n) : ℝ) ≤ (n : ℝ) ^ kV n := choose_le_pow_nat_real n (kV n)
        _ = Real.exp ((kV n : ℝ) * Real.log (n : ℝ)) := by
            rw [mul_comm, Real.exp_mul, Real.exp_log hxpos, Real.rpow_natCast]
    have hk2 := c1.hk2
    have hkL : (2 : ℝ) ^ (80 : ℕ) ≤ (kV n : ℝ) * Real.log (n : ℝ) := by
      have hk1 : (1 : ℝ) ≤ (kV n : ℝ) := by exact_mod_cast (by omega : 1 ≤ kV n)
      nlinarith [hb.hlog_ge]
    have hpart1 : 2 * (n.choose (kV n) : ℝ) * Real.exp (-(mV n : ℝ)) < 1 / 4 := by
      calc
        2 * (n.choose (kV n) : ℝ) * Real.exp (-(mV n : ℝ))
          ≤ 2 * Real.exp ((kV n : ℝ) * Real.log (n : ℝ)) * Real.exp (-(mV n : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnk (by norm_num)) (Real.exp_pos _).le
        _ = 2 * Real.exp ((kV n : ℝ) * Real.log (n : ℝ) - (mV n : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add]; ring_nf
        _ ≤ 2 * Real.exp (-3) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [c1.hm_ge_32kL])) (by norm_num)
        _ < 1 / 4 := by
            have he3 : (8 : ℝ) < Real.exp 3 := by
              calc
                (8 : ℝ) = 2 ^ 3 := by norm_num
                _ < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ he_gt2 (by norm_num) (by norm_num)
                _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
            rw [Real.exp_neg]
            have : (Real.exp 3)⁻¹ < 1 / 8 := by
              rw [one_div]; exact inv_strictAnti₀ (by norm_num) he3
            linarith
    have hpart2 :
        2 * (n.choose (kV n) : ℝ) *
          (12 * (Real.exp 1 * (mV n : ℝ) / ((mV n / 12 : ℕ) : ℝ) * (6 * βV)) ^ (mV n / 12)) < 1 / 4 := by
      have hm24 := c1.hm24
      have hm12_ge : (mV n : ℝ) / 24 ≤ ((mV n / 12 : ℕ) : ℝ) := by
        have hnat : mV n ≤ 24 * (mV n / 12) := by omega
        have hr' : (mV n : ℝ) ≤ 24 * ((mV n / 12 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hm12_pos : (0 : ℝ) < ((mV n / 12 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < mV n / 12)
      have hm_div : (mV n : ℝ) / ((mV n / 12 : ℕ) : ℝ) ≤ 24 :=
        (div_le_iff₀ hm12_pos).mpr (by linarith)
      have hbase_nn : 0 ≤ Real.exp 1 * (mV n : ℝ) / ((mV n / 12 : ℕ) : ℝ) * (6 * βV) :=
        mul_nonneg
          (div_nonneg (mul_nonneg (Real.exp_pos 1).le (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
          (by unfold βV; norm_num)
      have hbase_le :
          Real.exp 1 * (mV n : ℝ) / ((mV n / 12 : ℕ) : ℝ) * (6 * βV) ≤ Real.exp (-3) := by
        have h1 : Real.exp 1 * (mV n : ℝ) / ((mV n / 12 : ℕ) : ℝ) * (6 * βV) ≤ 3 * 24 * (6 * βV) := by
          have : Real.exp 1 * (mV n : ℝ) / ((mV n / 12 : ℕ) : ℝ) =
              Real.exp 1 * ((mV n : ℝ) / ((mV n / 12 : ℕ) : ℝ)) := by ring
          rw [this]
          have h2 : Real.exp 1 * ((mV n : ℝ) / ((mV n / 12 : ℕ) : ℝ)) ≤ 3 * 24 :=
            mul_le_mul he_lt3.le hm_div (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              (by norm_num)
          have hβ0 : 0 ≤ 6 * βV := by unfold βV; norm_num
          nlinarith
        have h3 : 3 * 24 * (6 * βV) ≤ Real.exp (-3) := by
          have he3 : Real.exp 3 ≤ 27 := by
            calc
              Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
              _ ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he_lt3.le 3
              _ = 27 := by norm_num
          rw [Real.exp_neg]
          have hinv : (27 : ℝ)⁻¹ ≤ (Real.exp 3)⁻¹ := inv_anti₀ (Real.exp_pos 3) he3
          have hnum : 3 * 24 * (6 * βV) ≤ (27 : ℝ)⁻¹ := by unfold βV; norm_num
          linarith
        linarith
      have hpow_le : (Real.exp 1 * (mV n : ℝ) / ((mV n / 12 : ℕ) : ℝ) * (6 * βV)) ^ (mV n / 12) ≤
          Real.exp (-(4 * (kV n : ℝ) * Real.log (n : ℝ))) := by
        calc
          (Real.exp 1 * (mV n : ℝ) / ((mV n / 12 : ℕ) : ℝ) * (6 * βV)) ^ (mV n / 12)
            ≤ (Real.exp (-3)) ^ (mV n / 12) :=
              pow_le_pow_left₀ hbase_nn hbase_le (mV n / 12)
          _ = Real.exp (-(3 * ((mV n / 12 : ℕ) : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (-(4 * (kV n : ℝ) * Real.log (n : ℝ))) :=
              Real.exp_le_exp.mpr (by linarith [hm12_ge, c1.hm_ge_32kL])
      calc
        2 * (n.choose (kV n) : ℝ) *
            (12 * (Real.exp 1 * (mV n : ℝ) / ((mV n / 12 : ℕ) : ℝ) * (6 * βV)) ^ (mV n / 12))
          ≤ 24 * (Real.exp ((kV n : ℝ) * Real.log (n : ℝ)) *
              Real.exp (-(4 * (kV n : ℝ) * Real.log (n : ℝ)))) := by
            have hmul := mul_le_mul hnk hpow_le (pow_nonneg hbase_nn _) (Real.exp_pos _).le
            linarith
        _ = 24 * Real.exp (-(3 * (kV n : ℝ) * Real.log (n : ℝ))) := by
            rw [← Real.exp_add]; congr 2; ring
        _ ≤ 24 * Real.exp (-7) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
        _ < 1 / 4 := by
            have he7 : (128 : ℝ) < Real.exp 7 := by
              calc
                (128 : ℝ) = 2 ^ 7 := by norm_num
                _ < (Real.exp 1) ^ 7 := pow_lt_pow_left₀ he_gt2 (by norm_num) (by norm_num)
                _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
            rw [Real.exp_neg]
            have : (Real.exp 7)⁻¹ < 1 / 128 := by
              rw [one_div]; exact inv_strictAnti₀ (by norm_num) he7
            linarith
    linarith
  exact ⟨hmiss, hq_exp, hInd_lt⟩

/-- Main asymptotic theorem: Morris–Sahasrabudhe–Verstraëte [MSV26] $s = 3$ upper bound for
Erdős Problem 620. There exists $C > 0$ such that for all sufficiently large $n$, there is a
$K_4$-free graph on $n$ vertices with no induced triangle-free subgraph on more than
$C \sqrt{n \log n}$ vertices. -/
theorem erdos_620_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧
        ∀ S : Finset (Fin n), G.CliqueFreeOn (S : Set (Fin n)) 3 →
          (S.card : ℝ) ≤ C * Real.sqrt ((n : ℝ) * Real.log n) := by
  refine ⟨4 * CkV, by unfold CkV; positivity, ?_⟩
  have hev1 : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop (2 : ℝ))
  have hev2 : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ^ (80 : ℕ) ≤ Real.log (n : ℝ) :=
    ev_const_le_log ((2 : ℝ) ^ (80 : ℕ))
  have hev3 : ∀ᶠ n : ℕ in Filter.atTop, Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) :=
    ev_log_le_rpow (by norm_num)
  have hev4 : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ^ (80 : ℕ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) :=
    ev_const_le_rpow ((2 : ℝ) ^ (80 : ℕ)) (by norm_num)
  filter_upwards [hev1, hev2, hev3, hev4] with n hn2 hlog_ge hlog_le hC_le
  have hb : AsympBase n := ⟨hn2, hlog_ge, hlog_le, hC_le⟩
  have c1 := msv_core_bounds_1 hb
  have c2 := msv_core_bounds_2 hb c1
  have ⟨hn_map, hbucket, hproj⟩ := msv_good_maps_bounds hb c1
  have ⟨hL51_le, hL35_le⟩ := msv_lemma51_35_bounds c1 c2
  have sa := msv_sparse_asym_bounds hb c1 c2
  have hSec5_lt := msv_sec5_prob_lt hb c1 c2 sa
  have ⟨hmiss, hq_exp, hInd_lt⟩ := msv_ind_bounds hb c1
  have hq0 : 0 ≤ qV := by unfold qV; positivity
  have hq1 : qV ≤ 1 := by
    unfold qV
    have : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  obtain ⟨G, hK4, hTri⟩ := exists_msvGraph_small_triFree
    c1.hr1 c1.hN1 c1.hk2 c1.hkN c1.hm12 c2.htmin1 c2.hMmax1 c2.hΔ0_1
    (by unfold CbigV; norm_num) c2.hYmax1 (by unfold KintV; norm_num)
    c1.hp0 c1.hp1 hq0 hq1 (by unfold βV; positivity) (by unfold c5V βV; positivity)
    sa.hδ0 c2.hK1_nn sa.hδ0 sa.hη1
    hn_map hbucket hproj
    c2.htmin_cond c2.htmax_cond le_rfl hL51_le hL35_le
    le_rfl sa.hS_c1a sa.hS_c1b sa.hS_base sa.hS_c2
    (by unfold ZminV; omega) (by unfold ZminV; omega)
    (by unfold CasymV; omega)
    sa.hA_c1a sa.hA_c1b sa.hA_base sa.hA_c2a sa.hA_c2b sa.hgeom sa.hgeom2 hSec5_lt
    hmiss hq_exp hInd_lt
  refine ⟨G, hK4, fun S hScf => ?_⟩
  have hSlt : S.card < 4 * kV n := hTri S hScf
  have hS_le : (S.card : ℝ) ≤ 4 * (kV n : ℝ) := by
    have : S.card ≤ 4 * kV n := Nat.le_of_lt hSlt
    exact_mod_cast this
  nlinarith [c1.hk_le]

end Upper
end

/-! ### Upstream module `Erdos620/AEKSBase.lean` -/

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
# Extremal Weights, Cross-Mass Bounds, and Triangle Peeling (AEKS Base)

This module formalizes the foundational extremal-weight, random-multiplier, cross-mass,
splitting-preservation, and triangle-peeling machinery (Sections 2 and 3.1):

1. Core weighted graph functionals: `wSum`, `edgeMass`, `triMass`, `crossMass`,
   `nbhdWeight`, `commonWeight`, `nbhdTriSum`, `potF`, `gx`, `CrossMassBound`, `IsMaxPotF`.
2. Elementary monotonicity and upper-bound properties of `gx`.
3. **Lemma 2.1**: Existence, positivity, stationarity (`log (1 / w v) = nbhdWeight G w v`),
   and exact variational identity for maximizers of `potF`.
4. **Lemma 2.2**: Finite-support random multipliers for $K_r$-free graphs with mean $1$,
   bounded range, and small expected edge mass.
5. **Lemma 2.3**: Cross-mass bound with constant $16 r^2$ for maximizers of `potF` on $K_r$-free
   graphs.
6. **Lemma 3.2**: Preservation of `CrossMassBound`, `edgeMass`, `triMass`, and `nbhdWeight`
   under directed-edge-injective homomorphisms (vertex splitting, edge/vertex deletion).
7. **Lemma 3.3**: Triangle-mass counting identities and iterative edge peeling by common-neighbor
   weight threshold $\tau$.
-/

namespace AEKS

/-! ### Part 1: Core Definitions -/

/-- Total vertex weight on a finset `S`. -/
def wSum {V : Type*} (w : V → ℝ) (S : Finset V) : ℝ :=
  ∑ v ∈ S, w v

/-- Undirected weighted edge mass $M_G(w) = \frac{1}{2} \sum_{u,v} \mathbf{1}_{u \sim v} w_u w_v$. -/
noncomputable def edgeMass {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, if G.Adj u v then w u * w v else 0

/-- Undirected weighted triangle mass $T_G(w)$. -/
noncomputable def triMass {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) : ℝ :=
  (1 / 6 : ℝ) * ∑ u : V, ∑ v : V, ∑ z : V,
    if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z else 0

/-- Directed cross mass $e_{G,w}(S, D) = \sum_{u \in S} \sum_{v \in D} \mathbf{1}_{u \sim v} w_u w_v$. -/
def crossMass {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ)
    (S D : Finset V) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ D, if G.Adj u v then w u * w v else 0

/-- Open neighborhood weight $w(N_G(u))$. -/
def nbhdWeight {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (u : V) : ℝ :=
  ∑ v : V, if G.Adj u v then w v else 0

/-- Common-neighbor weight $c_{uv} = w(N_G(u) \cap N_G(v))$. -/
def commonWeight {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (u v : V) : ℝ :=
  ∑ z : V, if G.Adj u z ∧ G.Adj v z then w z else 0

/-- Neighborhood triangle-weight sum $h_u = \sum_{v \in N_G(u)} w_v c_{uv}$. -/
def nbhdTriSum {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (u : V) : ℝ :=
  ∑ v : V, if G.Adj u v then w v * commonWeight G w u v else 0

/-- Entropy-minus-edge potential $F_G(w) = \sum_v w_v (1 - \log w_v) - M_G(w)$. -/
noncomputable def potF {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) : ℝ :=
  ∑ v : V, w v * (1 - Real.log (w v)) - edgeMass G w

/-- The auxiliary cross-mass envelope $g_x(s) = s(x + \log^+(1/s))$ for $s > 0$ and $0$ for $s \le 0$. -/
noncomputable def gx (x s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else s * (x + max 0 (Real.log (1 / s)))

/-- Cross-mass bound with constant `C` for a weighted graph `(G, w)`. -/
def CrossMassBound {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (C : ℝ) : Prop :=
  ∀ x : ℝ, 1 ≤ x → ∀ S D : Finset V,
    wSum w S ≤ Real.exp x → wSum w D ≤ Real.exp x →
    crossMass G w S D ≤ C * gx x (wSum w S)

/-- Predicate expressing that `w` maximizes `potF G` over all nonnegative weight vectors. -/
def IsMaxPotF {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) : Prop :=
  (∀ v, 0 ≤ w v) ∧ ∀ q : V → ℝ, (∀ v, 0 ≤ q v) → potF G q ≤ potF G w

/-! ### Part 2: Basic Properties of `gx` -/

lemma gx_nonneg {x s : ℝ} (hx : 0 ≤ x) : 0 ≤ gx x s := by
  unfold gx
  split_ifs with hs
  · exact le_rfl
  · push Not at hs
    have h1 : 0 ≤ x + max 0 (Real.log (1 / s)) := add_nonneg hx (le_max_left _ _)
    exact mul_nonneg hs.le h1

private lemma gx_mono_of_le_one {x s₁ s₂ : ℝ} (hx : 1 ≤ x)
    (hs₁ : 0 < s₁) (h : s₁ ≤ s₂) (hs₂ : s₂ ≤ 1) : gx x s₁ ≤ gx x s₂ := by
  have hs₂pos : 0 < s₂ := lt_of_lt_of_le hs₁ h
  have hlog₁ : 0 ≤ Real.log (1 / s₁) := Real.log_nonneg ((one_le_div hs₁).mpr (h.trans hs₂))
  have hlog₂ : 0 ≤ Real.log (1 / s₂) := Real.log_nonneg ((one_le_div hs₂pos).mpr hs₂)
  unfold gx
  rw [ite_eq_right (not_le.mpr hs₁), ite_eq_right (not_le.mpr hs₂pos),
    max_eq_right hlog₁, max_eq_right hlog₂,
    one_div, Real.log_inv, one_div, Real.log_inv]
  have hlog_step : s₁ * (Real.log s₂ - Real.log s₁) ≤ s₂ - s₁ := by
    have hdiv := Real.log_le_sub_one_of_pos (div_pos hs₂pos hs₁)
    rw [Real.log_div hs₂pos.ne' hs₁.ne'] at hdiv
    have hmul := mul_le_mul_of_nonneg_left hdiv hs₁.le
    have hs1ne : s₁ ≠ 0 := hs₁.ne'
    calc s₁ * (Real.log s₂ - Real.log s₁)
        ≤ s₁ * (s₂ / s₁ - 1) := hmul
      _ = s₂ - s₁ := by field_simp
  have hlog₂_le : Real.log s₂ ≤ 0 := Real.log_nonpos hs₂pos.le hs₂
  have hcoeff : 1 ≤ x - Real.log s₂ := by linarith
  have hdiff : s₂ - s₁ ≤ (s₂ - s₁) * (x - Real.log s₂) := by
    nlinarith
  linarith

private lemma gx_mono_of_one_le {x s₁ s₂ : ℝ} (hx : 0 ≤ x)
    (hs₁ : 1 ≤ s₁) (h : s₁ ≤ s₂) : gx x s₁ ≤ gx x s₂ := by
  have hs₁pos : 0 < s₁ := lt_of_lt_of_le zero_lt_one hs₁
  have hs₂pos : 0 < s₂ := lt_of_lt_of_le hs₁pos h
  have hlog₁ : Real.log (1 / s₁) ≤ 0 :=
    Real.log_nonpos (div_nonneg zero_le_one hs₁pos.le) ((div_le_one hs₁pos).mpr hs₁)
  have hlog₂ : Real.log (1 / s₂) ≤ 0 :=
    Real.log_nonpos (div_nonneg zero_le_one hs₂pos.le) ((div_le_one hs₂pos).mpr (hs₁.trans h))
  unfold gx
  rw [ite_eq_right (not_le.mpr hs₁pos), ite_eq_right (not_le.mpr hs₂pos),
    max_eq_left hlog₁, max_eq_left hlog₂]
  nlinarith

lemma gx_mono {x s₁ s₂ : ℝ} (hx : 1 ≤ x) (hs₁ : 0 ≤ s₁) (h : s₁ ≤ s₂) :
    gx x s₁ ≤ gx x s₂ := by
  rcases eq_or_lt_of_le hs₁ with rfl | hs₁pos
  · simp only [gx, le_rfl, ↓reduceIte]
    exact gx_nonneg (by linarith)
  · by_cases h1 : 1 ≤ s₁
    · exact gx_mono_of_one_le (by linarith) h1 h
    · push Not at h1
      by_cases h2 : s₂ ≤ 1
      · exact gx_mono_of_le_one hx hs₁pos h h2
      · push Not at h2
        exact (gx_mono_of_le_one hx hs₁pos h1.le le_rfl).trans
          (gx_mono_of_one_le (by linarith) le_rfl h2.le)

lemma gx_le_two_mul_x_mul_max {x b : ℝ} (hb : 0 ≤ b) (hx : 1 ≤ x) :
    gx x b ≤ 2 * x * max b (Real.exp (-x)) := by
  set m := max b (Real.exp (-x))
  have hbm : b ≤ m := le_max_left _ _
  have hm_ge : Real.exp (-x) ≤ m := le_max_right _ _
  have hm_pos : 0 < m := lt_of_lt_of_le (Real.exp_pos (-x)) hm_ge
  have hstep : gx x b ≤ gx x m := gx_mono hx hb hbm
  have hdiv : 1 / m ≤ Real.exp x := by
    rw [div_le_iff₀ hm_pos]
    calc (1 : ℝ) = Real.exp x * Real.exp (-x) := by rw [← Real.exp_add]; simp
      _ ≤ Real.exp x * m := mul_le_mul_of_nonneg_left hm_ge (Real.exp_pos x).le
  have hlog : Real.log (1 / m) ≤ x := by
    calc Real.log (1 / m) ≤ Real.log (Real.exp x) :=
          Real.log_le_log (one_div_pos.mpr hm_pos) hdiv
      _ = x := Real.log_exp x
  have hmax : max 0 (Real.log (1 / m)) ≤ x := max_le (by linarith) hlog
  have hgx_m : gx x m ≤ 2 * x * m := by
    unfold gx
    rw [ite_eq_right (not_le.mpr hm_pos)]
    nlinarith
  exact hstep.trans hgx_m

/-! ### Part 3: Lemma 2.1 (Existence, Stationarity, and Variational Identity for `potF`) -/

private lemma edgeMass_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) : 0 ≤ edgeMass G w := by
  unfold edgeMass
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_)
  split_ifs
  · exact mul_nonneg (hw u) (hw v)
  · exact le_rfl

private lemma nbhdWeight_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (u : V) : 0 ≤ nbhdWeight G w u := by
  unfold nbhdWeight
  refine Finset.sum_nonneg fun v _ => ?_
  split_ifs
  · exact hw v
  · exact le_rfl

private lemma mul_one_sub_log_le_one {t : ℝ} (ht : 0 ≤ t) : t * (1 - Real.log t) ≤ 1 := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp
  · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr htpos)
    rw [Real.log_inv] at h
    have hmul := mul_le_mul_of_nonneg_left h htpos.le
    have htne : t ≠ 0 := htpos.ne'
    have hrhs : t * (t⁻¹ - 1) = 1 - t := by field_simp
    linarith

private lemma continuous_potF {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Continuous (potF G) := by
  unfold potF edgeMass
  refine Continuous.sub ?_ ?_
  · refine continuous_finsetSum _ fun v _ => ?_
    have hEq : (fun w : V → ℝ => w v * (1 - Real.log (w v))) =
        (fun w : V → ℝ => w v - w v * Real.log (w v)) := by
      funext w; ring
    rw [hEq]
    exact (continuous_apply v).sub (Real.continuous_mul_log.comp (continuous_apply v))
  · refine continuous_const.mul (continuous_finsetSum _ fun u _ =>
      continuous_finsetSum _ fun v _ => ?_)
    by_cases hadj : G.Adj u v
    · simp only [hadj, ↓reduceIte]
      exact (continuous_apply u).mul (continuous_apply v)
    · simp only [hadj, ↓reduceIte]
      exact continuous_const

private lemma potF_zero {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    potF G (fun _ => 0) = 0 := by
  unfold potF edgeMass
  simp

theorem exists_isMaxPotF {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ w : V → ℝ, IsMaxPotF G w := by
  classical
  set B : ℝ := Real.exp ((Fintype.card V : ℝ) + 2)
  have hB_pos : 0 < B := Real.exp_pos _
  set box : Set (V → ℝ) := Set.univ.pi (fun _ : V => Set.Icc (0 : ℝ) B)
  have hcomp : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hzero_mem : (fun _ : V => (0 : ℝ)) ∈ box := fun _ _ => ⟨le_rfl, hB_pos.le⟩
  obtain ⟨w, hw_mem, hw_max⟩ := hcomp.exists_isMaxOn ⟨_, hzero_mem⟩ (continuous_potF G).continuousOn
  refine ⟨w, fun v => (hw_mem v (Set.mem_univ v)).1, fun q hq => ?_⟩
  by_cases hq_box : q ∈ box
  · exact hw_max hq_box
  · have hzero_le : 0 ≤ potF G w := by
      rw [← potF_zero G]
      exact hw_max hzero_mem
    have hex : ∃ v₀ : V, B < q v₀ := by
      by_contra hall
      push Not at hall
      exact hq_box fun v _ => ⟨hq v, hall v⟩
    obtain ⟨v₀, hv₀⟩ := hex
    have hB_gt_one : 1 < B := Real.one_lt_exp_iff.mpr (by positivity)
    have hqv₀_gt_one : 1 < q v₀ := hB_gt_one.trans hv₀
    have hlog_gt : (Fintype.card V : ℝ) + 2 < Real.log (q v₀) := by
      calc (Fintype.card V : ℝ) + 2 = Real.log B := (Real.log_exp _).symm
        _ < Real.log (q v₀) := Real.log_lt_log hB_pos hv₀
    have hv₀_term : q v₀ * (1 - Real.log (q v₀)) < -((Fintype.card V : ℝ) + 1) := by
      have hneg : 1 - Real.log (q v₀) < -((Fintype.card V : ℝ) + 1) := by linarith
      have hneg0 : 1 - Real.log (q v₀) < 0 := by
        have : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
        linarith
      nlinarith
    have hrest : ∑ v ∈ Finset.univ.erase v₀, q v * (1 - Real.log (q v)) ≤ (Fintype.card V : ℝ) := by
      calc ∑ v ∈ Finset.univ.erase v₀, q v * (1 - Real.log (q v))
          ≤ ∑ _v ∈ Finset.univ.erase v₀, (1 : ℝ) :=
            Finset.sum_le_sum fun v _ => mul_one_sub_log_le_one (hq v)
        _ = ((Finset.univ.erase v₀).card : ℝ) := by simp
        _ ≤ (Fintype.card V : ℝ) := by
            exact_mod_cast (Finset.card_le_card (Finset.erase_subset v₀ Finset.univ)).trans_eq
              Finset.card_univ
    have hsum : ∑ v : V, q v * (1 - Real.log (q v)) < 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
      linarith
    have hq_lt : potF G q < 0 := by
      unfold potF
      have hem : 0 ≤ edgeMass G q := edgeMass_nonneg G hq
      linarith
    linarith

private lemma edgeMass_update_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (v : V) (t : ℝ) :
    edgeMass G (Function.update w v t) - edgeMass G w = (t - w v) * nbhdWeight G w v := by
  unfold edgeMass nbhdWeight
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hinner :
      ∑ u : V, ((∑ z : V, if G.Adj u z then Function.update w v t u * Function.update w v t z else 0) -
        (∑ z : V, if G.Adj u z then w u * w z else 0)) =
      2 * ((t - w v) * ∑ z : V, if G.Adj v z then w z else 0) := by
    have h1 : ∀ u : V,
        (∑ z : V, if G.Adj u z then Function.update w v t u * Function.update w v t z else 0) -
        (∑ z : V, if G.Adj u z then w u * w z else 0) =
        if u = v then (t - w v) * ∑ z : V, if G.Adj v z then w z else 0
        else if G.Adj u v then (t - w v) * w u else 0 := by
      intro u
      rw [← Finset.sum_sub_distrib]
      by_cases huv : u = v
      · subst huv
        rw [ite_eq_left rfl, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hadj : G.Adj u z
        · have hzu : z ≠ u := (G.ne_of_adj hadj).symm
          simp [hadj, Function.update_of_ne hzu]
          ring
        · simp [hadj]
      · rw [ite_eq_right huv]
        have hterm : ∀ z : V,
            (if G.Adj u z then Function.update w v t u * Function.update w v t z else 0) -
            (if G.Adj u z then w u * w z else 0) =
            if z = v then (if G.Adj u v then (t - w v) * w u else 0) else 0 := by
          intro z
          by_cases hzv : z = v
          · subst hzv
            by_cases hadj : G.Adj u z
            · simp [hadj, Function.update_of_ne huv]
              ring
            · simp [hadj]
          · simp [Function.update_of_ne huv, hzv]
        simp_rw [hterm]
        simp
    simp_rw [h1]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    simp only [↓reduceIte]
    have hrest :
        ∑ u ∈ Finset.univ.erase v,
          (if u = v then (t - w v) * ∑ z : V, if G.Adj v z then w z else 0
           else if G.Adj u v then (t - w v) * w u else 0) =
        (t - w v) * ∑ z : V, if G.Adj v z then w z else 0 := by
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
      simp only [G.loopless.irrefl v, ↓reduceIte, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun u hu => ?_
      have huv : u ≠ v := (Finset.mem_erase.mp hu).1
      rw [ite_eq_right huv]
      by_cases hadj : G.Adj u v
      · rw [ite_eq_left hadj, ite_eq_left hadj.symm]
      · rw [ite_eq_right hadj, ite_eq_right (fun h => hadj h.symm), mul_zero]
    rw [hrest]
    ring
  rw [hinner]
  ring

private lemma potF_update_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (v : V) (t : ℝ) :
    potF G (Function.update w v t) - potF G w =
      (t * (1 - Real.log t) - t * nbhdWeight G w v) -
      (w v * (1 - Real.log (w v)) - w v * nbhdWeight G w v) := by
  unfold potF
  have hsum :
      (∑ u : V, Function.update w v t u * (1 - Real.log (Function.update w v t u))) -
      (∑ u : V, w u * (1 - Real.log (w u))) =
      t * (1 - Real.log t) - w v * (1 - Real.log (w v)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    have hzero : ∑ u ∈ Finset.univ.erase v,
        (Function.update w v t u * (1 - Real.log (Function.update w v t u)) -
          w u * (1 - Real.log (w u))) = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hu).1, sub_self]
    simp [hzero]
  have hedge := edgeMass_update_sub G w v t
  linarith

theorem isMaxPotF_pos_and_stationarity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → ℝ} (hw : IsMaxPotF G w) (v : V) :
    0 < w v ∧ w v ≤ 1 ∧ Real.log (1 / w v) = nbhdWeight G w v := by
  set s : ℝ := nbhdWeight G w v
  set t₀ : ℝ := Real.exp (-s)
  have ht₀_pos : 0 < t₀ := Real.exp_pos (-s)
  have hmax : potF G (Function.update w v t₀) ≤ potF G w := by
    refine hw.2 _ fun u => ?_
    by_cases huv : u = v
    · subst huv; simp [ht₀_pos.le]
    · simp [Function.update_of_ne huv, hw.1 u]
  have hsub := potF_update_sub G w v t₀
  have hφ_t₀ : t₀ * (1 - Real.log t₀) - t₀ * s = t₀ := by
    have : Real.log t₀ = -s := Real.log_exp (-s)
    rw [this]; ring
  have hineq : t₀ ≤ w v * (1 - Real.log (w v)) - w v * s := by
    change potF G (Function.update w v t₀) - potF G w =
      (t₀ * (1 - Real.log t₀) - t₀ * s) - (w v * (1 - Real.log (w v)) - w v * s) at hsub
    linarith
  have hwv_pos : 0 < w v := by
    rcases eq_or_lt_of_le (hw.1 v) with h0 | hpos
    · exfalso
      rw [← h0] at hineq
      simp at hineq
      linarith
    · exact hpos
  have hwv_eq : w v = t₀ := by
    by_contra hne
    have hratio_ne : t₀ / w v ≠ 1 := by
      intro h1
      exact hne ((div_eq_one_iff_eq hwv_pos.ne').mp h1).symm
    have hlt := Real.log_lt_sub_one_of_pos (div_pos ht₀_pos hwv_pos) hratio_ne
    rw [Real.log_div ht₀_pos.ne' hwv_pos.ne', Real.log_exp] at hlt
    have hmul := mul_lt_mul_of_pos_left hlt hwv_pos
    have hwvne : w v ≠ 0 := hwv_pos.ne'
    have hsimp : w v * (t₀ / w v - 1) = t₀ - w v := by field_simp
    linarith
  have hs_nonneg : 0 ≤ s := nbhdWeight_nonneg G hw.1 v
  refine ⟨hwv_pos, ?_, ?_⟩
  · rw [hwv_eq]
    exact Real.exp_le_one_iff.mpr (by linarith)
  · rw [hwv_eq, one_div, Real.log_inv, Real.log_exp, neg_neg]

private lemma edgeMass_sub_eq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w q : V → ℝ) :
    edgeMass G q - edgeMass G w =
      edgeMass G (fun v => q v - w v) + ∑ v : V, (q v - w v) * nbhdWeight G w v := by
  unfold edgeMass nbhdWeight
  have h1 :
      ∑ u : V, ∑ v : V, (if G.Adj u v then (q u - w u) * (q v - w v) else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then q u * q v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then w u * w v else 0) -
      (∑ u : V, ∑ v : V, if G.Adj u v then q u * w v else 0) -
      (∑ u : V, ∑ v : V, if G.Adj u v then w u * q v else 0) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  have hsymm :
      (∑ u : V, ∑ v : V, if G.Adj u v then w u * q v else 0) =
      ∑ u : V, ∑ v : V, if G.Adj u v then q u * w v else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases hadj : G.Adj v u
    · rw [ite_eq_left hadj, ite_eq_left hadj.symm]; ring
    · rw [ite_eq_right hadj, ite_eq_right (fun h => hadj h.symm)]
  have hlin :
      ∑ u : V, (q u - w u) * (∑ v : V, if G.Adj u v then w v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then q u * w v else 0) -
      (∑ u : V, ∑ v : V, if G.Adj u v then w u * w v else 0) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  rw [h1, hsymm, hlin]
  ring

theorem potF_sub_eq_of_isMaxPotF {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w q : V → ℝ}
    (hw : IsMaxPotF G w) (hq : ∀ v, 0 ≤ q v) :
    0 ≤ potF G w - potF G q ∧
      potF G w - potF G q =
        (∑ v : V, (q v * Real.log (q v / w v) - q v + w v)) +
        edgeMass G (fun v => q v - w v) := by
  refine ⟨sub_nonneg.mpr (hw.2 q hq), ?_⟩
  have hedge := edgeMass_sub_eq G w q
  have hstat : ∀ v : V, nbhdWeight G w v = -Real.log (w v) := fun v => by
    have h := (isMaxPotF_pos_and_stationarity G hw v).2.2
    rw [one_div, Real.log_inv] at h
    exact h.symm
  have hpot : potF G w - potF G q =
      (∑ v : V, (w v * (1 - Real.log (w v)) - q v * (1 - Real.log (q v)) +
        (q v - w v) * nbhdWeight G w v)) + edgeMass G (fun v => q v - w v) := by
    unfold potF
    have hsum :
        (∑ v : V, w v * (1 - Real.log (w v))) - (∑ v : V, q v * (1 - Real.log (q v))) +
        (∑ v : V, (q v - w v) * nbhdWeight G w v) =
        ∑ v : V, (w v * (1 - Real.log (w v)) - q v * (1 - Real.log (q v)) +
          (q v - w v) * nbhdWeight G w v) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith
  rw [hpot]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hstat v]
  have hwv_pos : 0 < w v := (isMaxPotF_pos_and_stationarity G hw v).1
  rcases eq_or_lt_of_le (hq v) with hq0 | hqpos
  · rw [← hq0]
    simp
    ring
  · rw [Real.log_div hqpos.ne' hwv_pos.ne']
    ring

/-! ### Part 4: Lemma 2.2 (Random Multipliers with Small Expected Edge Mass) -/

private lemma cliqueFree_induce_of_common_nbr {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {r : ℕ} (hcf : G.CliqueFree (r + 1))
    (S : Finset V) (u : V) (hu : ∀ v ∈ S, G.Adj u v) :
    (G.induce (S : Set V)).CliqueFree r := by
  intro T hT
  let f : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let T' : Finset V := T.map f
  have hu_not_mem : u ∉ T' := by
    intro hmem
    rcases Finset.mem_map.mp hmem with ⟨x, -, hx⟩
    have hxu : x.1 = u := hx
    have := hu x.1 x.2
    rw [hxu] at this
    exact G.loopless.irrefl u this
  have hcl : G.IsNClique (r + 1) (insert u T') := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact (hxy rfl).elim
        · rcases Finset.mem_map.mp hy' with ⟨b, -, rfl⟩
          exact hu b.1 b.2
      · rcases Finset.mem_map.mp hx' with ⟨a, haT, rfl⟩
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact (hu a.1 a.2).symm
        · rcases Finset.mem_map.mp hy' with ⟨b, hbT, rfl⟩
          have hab : a ≠ b := fun h => hxy (congrArg Subtype.val h)
          exact hT.1 haT hbT hab
    · rw [Finset.card_insert_of_notMem hu_not_mem, Finset.card_map, hT.2]
  exact hcf (insert u T') hcl

private lemma no_adj_of_cliqueFree_two {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hcf : G.CliqueFree 2) (u v : V) : ¬ G.Adj u v := by
  intro hadj
  have hne : u ≠ v := G.ne_of_adj hadj
  have hcl : G.IsNClique 2 ({u, v} : Finset V) := by
    refine ⟨?_, Finset.card_pair hne⟩
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact hadj
    · exact hadj.symm
    · exact (hxy rfl).elim
  exact hcf {u, v} hcl

private lemma peel_heavy_nbhds {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ)
    (thresh : ℝ) (hth : 0 ≤ thresh) :
    ∀ (A : Finset V),
      ∃ (Vs : List (Finset V)) (R : Finset V),
        R ⊆ A ∧
        (∀ S ∈ Vs, S ⊆ A) ∧
        Vs.Pairwise Disjoint ∧
        (∀ S ∈ Vs, Disjoint S R) ∧
        (∀ v ∈ A, v ∈ R ∨ ∃ S ∈ Vs, v ∈ S) ∧
        (∀ S ∈ Vs, thresh < wSum w S ∧ ∃ u : V, ∀ v ∈ S, G.Adj u v) ∧
        (∀ u ∈ R, (∑ v ∈ R, if G.Adj u v then w v else 0) ≤ thresh) := by
  intro A
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | h n ih =>
    by_cases hex : ∃ u ∈ A, thresh < ∑ v ∈ A, if G.Adj u v then w v else 0
    · obtain ⟨u, huA, hu_heavy⟩ := hex
      let S : Finset V := A.filter (fun v => G.Adj u v)
      have hSA : S ⊆ A := Finset.filter_subset _ _
      have hSw : wSum w S = ∑ v ∈ A, if G.Adj u v then w v else 0 := by
        unfold wSum
        rw [Finset.sum_filter]
      have hS_heavy : thresh < wSum w S := by rw [hSw]; exact hu_heavy
      have hS_nonempty : S.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        rw [hempty] at hS_heavy
        unfold wSum at hS_heavy
        simp at hS_heavy
        linarith
      have hlt : (A \ S).card < n := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.sdiff_ssubset hSA hS_nonempty)
      obtain ⟨Vs', R', hR'sub, hVs'sub, hpair', hdisjR', hcov', hheavy', hrem'⟩ :=
        ih (A \ S).card hlt (A \ S) rfl
      refine ⟨S :: Vs', R', hR'sub.trans Finset.sdiff_subset, ?_, ?_, ?_, ?_, ?_, hrem'⟩
      · intro T hT
        rcases List.mem_cons.mp hT with rfl | hT'
        · exact hSA
        · exact (hVs'sub T hT').trans Finset.sdiff_subset
      · rw [List.pairwise_cons]
        refine ⟨fun T hT => ?_, hpair'⟩
        exact Finset.disjoint_left.mpr fun v hvS hvT =>
          (Finset.mem_sdiff.mp (hVs'sub T hT hvT)).2 hvS
      · intro T hT
        rcases List.mem_cons.mp hT with rfl | hT'
        · exact Finset.disjoint_left.mpr fun v hvS hvR =>
            (Finset.mem_sdiff.mp (hR'sub hvR)).2 hvS
        · exact hdisjR' T hT'
      · intro v hvA
        by_cases hvS : v ∈ S
        · exact Or.inr ⟨S, List.mem_cons_self, hvS⟩
        · rcases hcov' v (Finset.mem_sdiff.mpr ⟨hvA, hvS⟩) with hvR | ⟨T, hT, hvT⟩
          · exact Or.inl hvR
          · exact Or.inr ⟨T, List.mem_cons_of_mem S hT, hvT⟩
      · intro T hT
        rcases List.mem_cons.mp hT with rfl | hT'
        · exact ⟨hS_heavy, u, fun v hv => (Finset.mem_filter.mp hv).2⟩
        · exact hheavy' T hT'
    · push Not at hex
      refine ⟨[], A, Finset.Subset.refl _, ?_, List.Pairwise.nil, ?_, fun v hv => Or.inl hv, ?_, hex⟩
      · intro _ h; cases h
      · intro _ h; cases h
      · intro _ h; cases h

private lemma list_sum_wSum_le_univ {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (Vs : List (Finset V)) (hpair : Vs.Pairwise Disjoint) :
    (Vs.map (wSum w)).sum ≤ wSum w Finset.univ := by
  have hbi : ∀ (L : List (Finset V)), L.Pairwise Disjoint →
      (L.map (wSum w)).sum = ∑ v ∈ L.foldr (· ∪ ·) ∅, w v := by
    intro L hL
    induction L with
    | nil => simp
    | cons S rest ih =>
      rw [List.pairwise_cons] at hL
      have hdisj : Disjoint S (rest.foldr (· ∪ ·) ∅) := by
        rw [Finset.disjoint_left]
        intro v hvS hvU
        have : ∃ T ∈ rest, v ∈ T := by
          clear hL ih hvS
          induction rest with
          | nil => simp at hvU
          | cons T ts ih2 =>
            simp only [List.foldr_cons, Finset.mem_union] at hvU
            rcases hvU with hvT | hvts
            · exact ⟨T, List.mem_cons_self, hvT⟩
            · rcases ih2 hvts with ⟨T', hT', hvT'⟩
              exact ⟨T', List.mem_cons_of_mem T hT', hvT'⟩
        rcases this with ⟨T, hT, hvT⟩
        exact Finset.disjoint_left.mp (hL.1 T hT) hvS hvT
      simp only [List.map_cons, List.sum_cons, List.foldr_cons, wSum]
      rw [Finset.sum_union hdisj, ih hL.2]
  rw [hbi Vs hpair]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => hw v

private lemma edgeMass_restrict_eq_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (f : V → ℝ)
    (hf : ∀ v, v ∉ S → f v = 0) :
    edgeMass G f = edgeMass (G.induce (S : Set V)) (fun x => f x.1) := by
  unfold edgeMass
  congr 1
  have h1 :
      ∑ u : V, ∑ v : V, (if G.Adj u v then f u * f v else 0) =
      ∑ u ∈ S, ∑ v ∈ S, (if G.Adj u v then f u * f v else 0) := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro v _ hvS
      simp [hf v hvS]
    · intro u _ huS
      refine Finset.sum_eq_zero fun v _ => ?_
      simp [hf u huS]
  rw [h1]
  have h2 :
      (∑ u : S, ∑ v : S, if (G.induce (S : Set V)).Adj u v then f u.1 * f v.1 else 0) =
      ∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then f u * f v else 0 := by
    change (∑ u : S, ∑ v : S, if G.Adj u.1 v.1 then f u.1 * f v.1 else 0) = _
    rw [Finset.sum_coe_sort S (fun u => ∑ v : S, if G.Adj u v.1 then f u * f v.1 else 0)]
    refine Finset.sum_congr rfl fun u _ => ?_
    exact Finset.sum_coe_sort S (fun v => if G.Adj u v then f u * f v else 0)
  exact h2.symm

private lemma list_flatMap_sum_eq {α β : Type*} (L : List α) (f : α → List β) (g : β → ℝ) :
    ((L.flatMap f).map g).sum = (L.map (fun a => ((f a).map g).sum)).sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma list_sum_map_mul_left {α : Type*} (L : List α) (c : ℝ) (f : α → ℝ) :
    (L.map (fun a => c * f a)).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private lemma list_sum_le_sum {α : Type*} (L : List α) (f g : α → ℝ)
    (h : ∀ a ∈ L, f a ≤ g a) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem a hx))

private lemma list_sum_eq_zero_of_all_zero {α : Type*} (L : List α) (f : α → ℝ)
    (h : ∀ a ∈ L, f a = 0) : (L.map f).sum = 0 := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp [h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem a hx)]

private lemma list_sum_add {α : Type*} (L : List α) (f g : α → ℝ) :
    (L.map (fun a => f a + g a)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_sum_sub {α : Type*} (L : List α) (f g : α → ℝ) :
    (L.map (fun a => f a - g a)).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_sum_finset {α ι : Type*} (L : List α) (I : Finset ι) (f : α → ι → ℝ) :
    (L.map (fun a => ∑ i ∈ I, f a i)).sum = ∑ i ∈ I, (L.map (fun a => f a i)).sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

private lemma list_sum_eq_single_of_pairwise {α : Type*} (L : List α) (f : α → ℝ)
    (a₀ : α) (ha₀ : a₀ ∈ L) (huniq : ∀ b ∈ L, f b ≠ 0 → b = a₀)
    (hnodup : L.Nodup) : (L.map f).sum = f a₀ := by
  induction L with
  | nil => simp at ha₀
  | cons a rest ih =>
    rw [List.nodup_cons] at hnodup
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha₀ with rfl | ha₀'
    · have hrest : (rest.map f).sum = 0 := by
        refine list_sum_eq_zero_of_all_zero rest f fun b hb => ?_
        by_contra hne
        have hba := huniq b (List.mem_cons_of_mem a₀ hb) hne
        exact hnodup.1 (hba ▸ hb)
      rw [hrest, add_zero]
    · have hfa : f a = 0 := by
        by_contra hne
        have haa₀ := huniq a List.mem_cons_self hne
        exact hnodup.1 (haa₀ ▸ ha₀')
      rw [hfa, zero_add]
      exact ih ha₀' (fun b hb => huniq b (List.mem_cons_of_mem a hb)) hnodup.2

private lemma br_step_eq (r : ℕ) (hr : 2 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    (8 / ε) * ((2 : ℝ) ^ (r * (r - 2)) * (ε / 4) ^ (-((r - 2 : ℕ) : ℤ))) =
      (2 : ℝ) ^ ((r + 1) * (r + 1 - 2)) * ε ^ (-((r + 1 - 2 : ℕ) : ℤ)) := by
  have hεne : ε ≠ 0 := hε.ne'
  have h4 : (ε / 4) ^ (-((r - 2 : ℕ) : ℤ)) =
      ε ^ (-((r - 2 : ℕ) : ℤ)) * (2 : ℝ) ^ (2 * (r - 2)) := by
    rw [div_eq_mul_inv, mul_zpow]
    have h2 : ((4 : ℝ)⁻¹) ^ (-((r - 2 : ℕ) : ℤ)) = (2 : ℝ) ^ (2 * (r - 2)) := by
      have h4eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4eq, inv_zpow, zpow_neg, inv_inv, zpow_natCast, ← pow_mul]
    rw [h2]
  rw [h4]
  have hpow2 : (8 : ℝ) * (2 : ℝ) ^ (r * (r - 2)) * (2 : ℝ) ^ (2 * (r - 2)) =
      (2 : ℝ) ^ ((r + 1) * (r + 1 - 2)) := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [h8, ← pow_add, ← pow_add]
    congr 1
    have hsub1 : r + 1 - 2 = r - 1 := by omega
    rw [hsub1]
    have hk : r = (r - 2) + 2 := by omega
    have h1 : r - 1 = (r - 2) + 1 := by omega
    rw [h1]
    set k := r - 2
    have hrk : r = k + 2 := hk
    rw [hrk]
    ring
  have hpowε : ε⁻¹ * ε ^ (-((r - 2 : ℕ) : ℤ)) = ε ^ (-((r + 1 - 2 : ℕ) : ℤ)) := by
    rw [← zpow_neg_one, ← zpow_add₀ hεne]
    congr 1
    omega
  calc (8 / ε) * ((2 : ℝ) ^ (r * (r - 2)) * (ε ^ (-((r - 2 : ℕ) : ℤ)) * (2 : ℝ) ^ (2 * (r - 2))))
      = ((8 : ℝ) * (2 : ℝ) ^ (r * (r - 2)) * (2 : ℝ) ^ (2 * (r - 2))) *
          (ε⁻¹ * ε ^ (-((r - 2 : ℕ) : ℤ))) := by ring
    _ = (2 : ℝ) ^ ((r + 1) * (r + 1 - 2)) * ε ^ (-((r + 1 - 2 : ℕ) : ℤ)) := by
        rw [hpow2, hpowε]

private lemma one_le_br (r : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    1 ≤ (2 : ℝ) ^ (r * (r - 2)) * ε ^ (-((r - 2 : ℕ) : ℤ)) := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (r * (r - 2)) := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ ε ^ (-((r - 2 : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact one_le_pow₀ ((one_le_inv₀ hε).mpr (by linarith))
  exact one_le_mul_of_one_le_of_one_le h1 h2

private lemma two_le_br_succ (r : ℕ) (hr : 2 ≤ r) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    2 ≤ (2 : ℝ) ^ ((r + 1) * (r + 1 - 2)) * ε ^ (-((r + 1 - 2 : ℕ) : ℤ)) := by
  have hexp : 1 ≤ (r + 1) * (r + 1 - 2) := by
    have : 1 ≤ r + 1 - 2 := by omega
    nlinarith
  have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ ((r + 1) * (r + 1 - 2)) := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ ((r + 1) * (r + 1 - 2)) := pow_le_pow_right₀ (by norm_num) hexp
  have h2 : (1 : ℝ) ≤ ε ^ (-((r + 1 - 2 : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact one_le_pow₀ ((one_le_inv₀ hε).mpr (by linarith))
  nlinarith

theorem exists_random_multipliers {r : ℕ} (hr : 2 ≤ r)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree r)
    (w : V → ℝ) (hw : ∀ v, 0 < w v) {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 2) :
    ∃ L : List (ℝ × (V → ℝ)),
      (∀ p ∈ L, 0 ≤ p.1) ∧
      (L.map Prod.fst).sum = 1 ∧
      (∀ p ∈ L, ∀ v, 0 ≤ p.2 v ∧
        p.2 v ≤ (2 : ℝ) ^ (r * (r - 2)) * ε ^ (-((r - 2 : ℕ) : ℤ))) ∧
      (∀ v, (L.map (fun p => p.1 * p.2 v)).sum = 1) ∧
      (L.map (fun p => p.1 * edgeMass G (fun v => w v * p.2 v))).sum ≤
        ε * (wSum w Finset.univ) ^ 2 := by
  induction r, hr using Nat.le_induction generalizing V ε with
  | base =>
    refine ⟨[(1, fun _ => 1)], ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro p hp v
      simp only [List.mem_singleton] at hp
      subst hp
      simp
    · intro v; simp
    · have hem : edgeMass G (fun v => w v * 1) = 0 := by
        unfold edgeMass
        simp [no_adj_of_cliqueFree_two hcf]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul, hem]
      positivity
  | succ r hr ih =>
    set s : ℝ := wSum w Finset.univ
    set η : ℝ := ε / 4
    have hη_pos : 0 < η := by positivity
    have hs_nonneg : 0 ≤ s := Finset.sum_nonneg fun v _ => (hw v).le
    have hw_nn : ∀ v, 0 ≤ w v := fun v => (hw v).le
    obtain ⟨Vs, R, -, -, hpair, hdisjR, hcov, hheavy, hrem⟩ :=
      peel_heavy_nbhds G w (η * s) (mul_nonneg hη_pos.le hs_nonneg) Finset.univ
    have hR_edge : (1 / 2 : ℝ) * ∑ u ∈ R, ∑ v ∈ R, (if G.Adj u v then w u * w v else 0) ≤
        (1 / 2 : ℝ) * η * s ^ 2 := by
      have h1 : ∑ u ∈ R, ∑ v ∈ R, (if G.Adj u v then w u * w v else 0) ≤
          ∑ u ∈ R, w u * (η * s) := by
        refine Finset.sum_le_sum fun u hu => ?_
        have hpull : (∑ v ∈ R, if G.Adj u v then w u * w v else 0) =
            w u * ∑ v ∈ R, if G.Adj u v then w v else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          split_ifs <;> ring
        rw [hpull]
        exact mul_le_mul_of_nonneg_left (hrem u hu) (hw_nn u)
      have h2 : ∑ u ∈ R, w u * (η * s) = wSum w R * (η * s) := by
        unfold wSum; rw [Finset.sum_mul]
      have hRw : wSum w R ≤ s :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R) fun v _ _ => hw_nn v
      have hηs : 0 ≤ η * s := mul_nonneg hη_pos.le hs_nonneg
      have h3 : wSum w R * (η * s) ≤ η * s ^ 2 := by nlinarith
      linarith
    by_cases hVs_nil : Vs = []
    · have hRuniv : R = Finset.univ := by
        ext v
        simp only [Finset.mem_univ, iff_true]
        rcases hcov v (Finset.mem_univ v) with hvR | ⟨S, hS, _⟩
        · exact hvR
        · rw [hVs_nil] at hS; simp at hS
      refine ⟨[(1, fun _ => 1)], ?_, ?_, ?_, ?_, ?_⟩
      · simp
      · simp
      · intro p hp v
        simp only [List.mem_singleton] at hp
        subst hp
        exact ⟨zero_le_one, one_le_br (r + 1) hε hε_le⟩
      · intro v; simp
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul,
          mul_one]
        have hem : edgeMass G w ≤ (1 / 2 : ℝ) * η * s ^ 2 := by
          unfold edgeMass
          rw [← hRuniv]
          exact hR_edge
        have hη_le : (1 / 2 : ℝ) * η * s ^ 2 ≤ ε * s ^ 2 := by
          have : 0 ≤ s ^ 2 := sq_nonneg s
          change (1 / 2 : ℝ) * (ε / 4) * s ^ 2 ≤ ε * s ^ 2
          nlinarith
        exact hem.trans hη_le
    · obtain ⟨S₀, rest, hVs⟩ := List.exists_cons_of_ne_nil hVs_nil
      have hVs_nonempty : ∀ S ∈ Vs, S.Nonempty := fun S hS => by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hh := (hheavy S hS).1
        rw [hempty] at hh
        unfold wSum at hh
        simp at hh
        have : 0 ≤ η * s := mul_nonneg hη_pos.le hs_nonneg
        linarith
      have hVs_nodup : Vs.Nodup := by
        refine List.Pairwise.imp_of_mem ?_ hpair
        intro S T hS _ hdisj hEq
        subst hEq
        obtain ⟨v, hv⟩ := hVs_nonempty S hS
        exact Finset.disjoint_left.mp hdisj hv hv
      set b : ℝ := (Vs.map (wSum w)).sum
      have hb_le_s : b ≤ s := list_sum_wSum_le_univ w hw_nn Vs hpair
      have hS_pos : ∀ S ∈ Vs, 0 < wSum w S := fun S hS => by
        have := (hheavy S hS).1
        have : 0 ≤ η * s := mul_nonneg hη_pos.le hs_nonneg
        linarith
      have hb_pos : 0 < b := by
        have hmem : S₀ ∈ Vs := by rw [hVs]; exact List.mem_cons_self
        have h0 : 0 < wSum w S₀ := hS_pos S₀ hmem
        have hle : wSum w S₀ ≤ b := by
          rw [show b = (Vs.map (wSum w)).sum from rfl, hVs]
          simp only [List.map_cons, List.sum_cons]
          have hrest_nn : 0 ≤ (rest.map (wSum w)).sum := by
            refine List.sum_nonneg ?_
            intro x hx
            rcases List.mem_map.mp hx with ⟨T, hT, rfl⟩
            exact (hS_pos T (by rw [hVs]; exact List.mem_cons_of_mem S₀ hT)).le
          linarith
        linarith
      let pOf : Finset V → ℝ := fun S => wSum w S / (2 * b)
      have hpOf_pos : ∀ S ∈ Vs, 0 < pOf S := fun S hS =>
        div_pos (hS_pos S hS) (by positivity)
      have hpOf_gt : ∀ S ∈ Vs, ε / 8 < pOf S := fun S hS => by
        have hh : η * s < wSum w S := (hheavy S hS).1
        have h1 : (ε / 8) * (2 * b) = η * b := by
          change (ε / 8) * (2 * b) = (ε / 4) * b; ring
        have h2 : η * b ≤ η * s := mul_le_mul_of_nonneg_left hb_le_s hη_pos.le
        rw [lt_div_iff₀ (by positivity)]
        linarith
      have hε'_pos : 0 < ε / 4 := by positivity
      have hε'_le : ε / 4 ≤ 1 / 2 := by linarith
      have hrec : ∀ S : Finset V, S ∈ Vs →
          ∃ L : List (ℝ × (S → ℝ)),
            (∀ p ∈ L, 0 ≤ p.1) ∧
            (L.map Prod.fst).sum = 1 ∧
            (∀ p ∈ L, ∀ x : S, 0 ≤ p.2 x ∧
              p.2 x ≤ (2 : ℝ) ^ (r * (r - 2)) * (ε / 4) ^ (-((r - 2 : ℕ) : ℤ))) ∧
            (∀ x : S, (L.map (fun p => p.1 * p.2 x)).sum = 1) ∧
            (L.map (fun p => p.1 * edgeMass (G.induce (S : Set V))
              (fun x => w x.1 * p.2 x))).sum ≤ (ε / 4) * (wSum w S) ^ 2 := by
        intro S hS
        obtain ⟨u, hu⟩ := (hheavy S hS).2
        have hcfS : (G.induce (S : Set V)).CliqueFree r :=
          cliqueFree_induce_of_common_nbr hcf S u hu
        obtain ⟨LS, hLS1, hLS2, hLS3, hLS4, hLS5⟩ :=
          ih (G.induce (S : Set V)) hcfS (fun x => w x.1) (fun x => hw x.1) hε'_pos hε'_le
        have hwSum_eq : wSum (fun x : (S : Set V) => w x.1) Finset.univ = wSum w S := by
          unfold wSum
          convert Finset.sum_coe_sort S w
        rw [hwSum_eq] at hLS5
        exact ⟨LS, hLS1, hLS2, hLS3, hLS4, hLS5⟩
      classical
      choose recL hrec1 hrec2 hrec3 hrec4 hrec5 using hrec
      let liftS : ∀ S : Finset V, List (ℝ × (V → ℝ)) := fun S =>
        if hS : S ∈ Vs then
          (recL S hS).map (fun pm =>
            (pOf S * pm.1, fun v => if hv : v ∈ S then pm.2 ⟨v, hv⟩ / pOf S else 0))
        else []
      let mR : V → ℝ := fun v => if v ∈ R then 2 else 0
      let L : List (ℝ × (V → ℝ)) := ((1 / 2 : ℝ), mR) :: Vs.flatMap liftS
      refine ⟨L, ?_, ?_, ?_, ?_, ?_⟩
      · -- 1. All probabilities are nonnegative
        intro pm hpm
        rcases List.mem_cons.mp hpm with rfl | hpm'
        · norm_num
        · rcases List.mem_flatMap.mp hpm' with ⟨S, hS, hmem⟩
          simp only [liftS, dite_eq_left hS, List.mem_map] at hmem
          rcases hmem with ⟨q, hq, rfl⟩
          exact mul_nonneg (hpOf_pos S hS).le (hrec1 S hS q hq)
      · -- 2. Sum of probabilities is 1
        simp only [L, List.map_cons, List.sum_cons, list_flatMap_sum_eq]
        have hpart : (Vs.map (fun S => ((liftS S).map Prod.fst).sum)).sum = 1 / 2 := by
          have hcongr : Vs.map (fun S => ((liftS S).map Prod.fst).sum) = Vs.map pOf := by
            refine List.map_congr_left fun S hS => ?_
            simp only [liftS, dite_eq_left hS, List.map_map]
            change ((recL S hS).map (fun q => pOf S * q.1)).sum = pOf S
            rw [list_sum_map_mul_left, hrec2 S hS, mul_one]
          rw [hcongr]
          have hdiv : (Vs.map pOf).sum = (1 / (2 * b)) * (Vs.map (wSum w)).sum := by
            rw [← list_sum_map_mul_left]
            congr 1
            refine List.map_congr_left fun S _ => ?_
            simp only [pOf]; ring
          rw [hdiv]
          change (1 / (2 * b)) * b = 1 / 2
          field_simp [hb_pos.ne']
        rw [hpart]
        norm_num
      · -- 3. Multiplier range bounds
        intro pm hpm v
        rcases List.mem_cons.mp hpm with rfl | hpm'
        · refine ⟨by simp only [mR]; split_ifs <;> norm_num, ?_⟩
          have hmR_le : mR v ≤ 2 := by simp only [mR]; split_ifs <;> norm_num
          exact hmR_le.trans (two_le_br_succ r hr hε hε_le)
        · rcases List.mem_flatMap.mp hpm' with ⟨S, hS, hmem⟩
          simp only [liftS, dite_eq_left hS, List.mem_map] at hmem
          rcases hmem with ⟨q, hq, rfl⟩
          dsimp only
          by_cases hv : v ∈ S
          · rw [dite_eq_left hv]
            have hqb := hrec3 S hS q hq ⟨v, hv⟩
            have hp_pos := hpOf_pos S hS
            refine ⟨div_nonneg hqb.1 hp_pos.le, ?_⟩
            have hinv : (pOf S)⁻¹ ≤ 8 / ε := by
              have hp_gt := hpOf_gt S hS
              rw [inv_le_iff_one_le_mul₀ hp_pos]
              have : (8 / ε) * (ε / 8) = 1 := by field_simp [hε.ne']
              nlinarith [mul_le_mul_of_nonneg_left hp_gt.le (show (0 : ℝ) ≤ 8 / ε by positivity)]
            calc q.2 ⟨v, hv⟩ / pOf S
                = (pOf S)⁻¹ * q.2 ⟨v, hv⟩ := by ring
              _ ≤ (8 / ε) * ((2 : ℝ) ^ (r * (r - 2)) * (ε / 4) ^ (-((r - 2 : ℕ) : ℤ))) :=
                  mul_le_mul hinv hqb.2 hqb.1 (by positivity)
              _ = (2 : ℝ) ^ ((r + 1) * (r + 1 - 2)) * ε ^ (-((r + 1 - 2 : ℕ) : ℤ)) :=
                  br_step_eq r hr hε
          · rw [dite_eq_right hv]
            exact ⟨le_rfl, (one_le_br (r + 1) hε hε_le).trans' zero_le_one⟩
      · -- 4. Expected multiplier equals 1 at every vertex
        intro v
        simp only [L, List.map_cons, List.sum_cons, list_flatMap_sum_eq]
        have hS_contrib : ∀ S ∈ Vs,
            ((liftS S).map (fun p => p.1 * p.2 v)).sum = if v ∈ S then 1 else 0 := by
          intro S hS
          simp only [liftS, dite_eq_left hS, List.map_map]
          by_cases hv : v ∈ S
          · rw [ite_eq_left hv]
            have hpne : pOf S ≠ 0 := (hpOf_pos S hS).ne'
            have hmap_eq : (recL S hS).map ((fun p : ℝ × (V → ℝ) => p.1 * p.2 v) ∘
                fun pm => (pOf S * pm.1, fun u => if hu : u ∈ S then pm.2 ⟨u, hu⟩ / pOf S else 0)) =
                (recL S hS).map (fun pm => pm.1 * pm.2 ⟨v, hv⟩) := by
              refine List.map_congr_left fun pm _ => ?_
              simp only [Function.comp_apply, dite_eq_left hv]
              field_simp [hpne]
            rw [hmap_eq]
            exact hrec4 S hS ⟨v, hv⟩
          · rw [ite_eq_right hv]
            refine list_sum_eq_zero_of_all_zero _ _ fun pm _ => ?_
            simp [hv]
        have hsum_eq : (Vs.map (fun S => ((liftS S).map (fun p => p.1 * p.2 v)).sum)).sum =
            (Vs.map (fun S => if v ∈ S then (1 : ℝ) else 0)).sum := by
          congr 1
          exact List.map_congr_left hS_contrib
        rw [hsum_eq]
        rcases hcov v (Finset.mem_univ v) with hvR | ⟨S₁, hS₁, hvS₁⟩
        · have hv_not_Vs : ∀ S ∈ Vs, v ∉ S := fun S hS hvS =>
            Finset.disjoint_left.mp (hdisjR S hS) hvS hvR
          have hzero : (Vs.map (fun S => if v ∈ S then (1 : ℝ) else 0)).sum = 0 :=
            list_sum_eq_zero_of_all_zero _ _ fun S hS => ite_eq_right (hv_not_Vs S hS)
          simp [mR, hvR, hzero]
        · have hv_not_R : v ∉ R := fun hvR =>
            Finset.disjoint_left.mp (hdisjR S₁ hS₁) hvS₁ hvR
          have huniq : ∀ T ∈ Vs, (if v ∈ T then (1 : ℝ) else 0) ≠ 0 → T = S₁ := by
            intro T hT hne
            have hvT : v ∈ T := by by_contra h; exact hne (ite_eq_right h)
            by_contra hneT
            have hdisj : Disjoint T S₁ := by
              rcases List.pairwise_iff_getElem.mp hpair with hp
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hT
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hS₁
              rcases lt_trichotomy i j with hij | rfl | hji
              · exact hp i j hi hj hij
              · exact (hneT rfl).elim
              · exact (hp j i hj hi hji).symm
            exact Finset.disjoint_left.mp hdisj hvT hvS₁
          have hone : (Vs.map (fun S => if v ∈ S then (1 : ℝ) else 0)).sum = 1 := by
            rw [list_sum_eq_single_of_pairwise Vs (fun S => if v ∈ S then (1 : ℝ) else 0)
              S₁ hS₁ huniq hVs_nodup, ite_eq_left hvS₁]
          simp [mR, hv_not_R, hone]
      · -- 5. Expected edge mass bound
        simp only [L, List.map_cons, List.sum_cons, list_flatMap_sum_eq]
        have hR_term : (1 / 2 : ℝ) * edgeMass G (fun v => w v * mR v) ≤ η * s ^ 2 := by
          have hemR : edgeMass G (fun v => w v * mR v) =
              4 * ((1 / 2 : ℝ) * ∑ u ∈ R, ∑ v ∈ R, if G.Adj u v then w u * w v else 0) := by
            unfold edgeMass
            have h1 :
                ∑ u : V, ∑ v : V, (if G.Adj u v then w u * mR u * (w v * mR v) else 0) =
                ∑ u ∈ R, ∑ v ∈ R, (if G.Adj u v then 4 * (w u * w v) else 0) := by
              rw [← Finset.sum_subset (Finset.subset_univ R)]
              · refine Finset.sum_congr rfl fun u hu => ?_
                rw [← Finset.sum_subset (Finset.subset_univ R)]
                · refine Finset.sum_congr rfl fun v hv => ?_
                  simp only [mR, ite_eq_left hu, ite_eq_left hv]
                  split_ifs <;> ring
                · intro v _ hv
                  simp [mR, hv]
              · intro u _ hu
                refine Finset.sum_eq_zero fun v _ => ?_
                simp [mR, hu]
            rw [h1]
            have h2 : ∑ u ∈ R, ∑ v ∈ R, (if G.Adj u v then 4 * (w u * w v) else 0) =
                4 * ∑ u ∈ R, ∑ v ∈ R, (if G.Adj u v then w u * w v else 0) := by
              simp only [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
              split_ifs <;> ring
            rw [h2]
            ring
          rw [hemR]
          linarith
        have hVs_term :
            (Vs.map (fun S => ((liftS S).map
              (fun p => p.1 * edgeMass G (fun v => w v * p.2 v))).sum)).sum ≤
            (ε / 2) * b ^ 2 := by
          have hstep : ∀ S ∈ Vs,
              ((liftS S).map (fun p => p.1 * edgeMass G (fun v => w v * p.2 v))).sum ≤
              (ε / 2) * b * wSum w S := by
            intro S hS
            simp only [liftS, dite_eq_left hS, List.map_map]
            have hp_pos := hpOf_pos S hS
            have hpne := hp_pos.ne'
            have hmap_eq :
                (recL S hS).map ((fun p : ℝ × (V → ℝ) => p.1 * edgeMass G (fun v => w v * p.2 v)) ∘
                  fun pm => (pOf S * pm.1,
                    fun v => if hv : v ∈ S then pm.2 ⟨v, hv⟩ / pOf S else 0)) =
                (recL S hS).map (fun pm =>
                  (pOf S)⁻¹ * (pm.1 * edgeMass (G.induce (S : Set V)) (fun x => w x.1 * pm.2 x))) := by
              refine List.map_congr_left fun pm _ => ?_
              simp only [Function.comp_apply]
              have hrestr := edgeMass_restrict_eq_induce G S
                (fun v => w v * (if hv : v ∈ S then pm.2 ⟨v, hv⟩ / pOf S else 0))
                (fun v hv => by simp [hv])
              rw [hrestr]
              have hscale :
                  edgeMass (G.induce (S : Set V))
                    (fun x => w x.1 * (if hv : x.1 ∈ S then pm.2 ⟨x.1, hv⟩ / pOf S else 0)) =
                  (pOf S)⁻¹ ^ 2 *
                    edgeMass (G.induce (S : Set V)) (fun x => w x.1 * pm.2 x) := by
                unfold edgeMass
                dsimp only
                rw [← mul_assoc, mul_comm ((pOf S)⁻¹ ^ 2) (1 / 2 : ℝ), mul_assoc]
                congr 1
                simp only [Finset.mul_sum]
                refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
                have hu : (if hv : u.1 ∈ S then pm.2 ⟨u.1, hv⟩ / pOf S else 0) = pm.2 u / pOf S :=
                  dite_eq_left (Finset.mem_coe.mp u.2)
                have hv : (if hv : v.1 ∈ S then pm.2 ⟨v.1, hv⟩ / pOf S else 0) = pm.2 v / pOf S :=
                  dite_eq_left (Finset.mem_coe.mp v.2)
                rw [hu, hv]
                split_ifs <;> ring
              rw [hscale]
              field_simp [hpne]
            rw [hmap_eq, list_sum_map_mul_left]
            calc (pOf S)⁻¹ * ((recL S hS).map (fun pm =>
                    pm.1 * edgeMass (G.induce (S : Set V)) (fun x => w x.1 * pm.2 x))).sum
                ≤ (pOf S)⁻¹ * ((ε / 4) * (wSum w S) ^ 2) :=
                  mul_le_mul_of_nonneg_left (hrec5 S hS) (inv_nonneg.mpr hp_pos.le)
              _ = (ε / 2) * b * wSum w S := by
                  simp only [pOf]
                  have hSwne : wSum w S ≠ 0 := (hS_pos S hS).ne'
                  field_simp [hSwne, hb_pos.ne']
                  ring
          calc (Vs.map (fun S => ((liftS S).map
                (fun p => p.1 * edgeMass G (fun v => w v * p.2 v))).sum)).sum
              ≤ (Vs.map (fun S => (ε / 2) * b * wSum w S)).sum :=
                list_sum_le_sum Vs _ _ hstep
            _ = (ε / 2) * b * (Vs.map (wSum w)).sum := list_sum_map_mul_left Vs _ _
            _ = (ε / 2) * b ^ 2 := by change (ε / 2) * b * b = (ε / 2) * b ^ 2; ring
        have hb2_le : b ^ 2 ≤ s ^ 2 := by nlinarith
        have hfin : η * s ^ 2 + (ε / 2) * b ^ 2 ≤ ε * s ^ 2 := by
          change (ε / 4) * s ^ 2 + (ε / 2) * b ^ 2 ≤ ε * s ^ 2
          nlinarith
        linarith

/-! ### Part 5: Lemma 2.3 (Cross-Mass Bound for Maximizers of `potF`) -/

private lemma cliqueFree_induce {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {r : ℕ} (hcf : G.CliqueFree r) (S : Finset V) :
    (G.induce (S : Set V)).CliqueFree r := by
  intro T hT
  let f : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  refine hcf (T.map f) ⟨?_, by rw [Finset.card_map, hT.2]⟩
  intro x hx y hy hxy
  rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
  rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
  exact hT.1 ha hb fun h => hxy (congrArg Subtype.val h)

private lemma crossMass_disjoint_pointwise
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : V → ℝ} (hw : IsMaxPotF G w)
    {x k br Ar : ℝ} (hk_pos : 0 < k)
    (hlog_br : Real.log (1 + k * br) ≤ Ar * x)
    {S D : Finset V} (hdisj : Disjoint S D)
    {m : S → ℝ} (hm : ∀ u : S, 0 ≤ m u ∧ m u ≤ br) :
    0 ≤ (k * Ar * x * (∑ u : S, w u.1 * m u) + wSum w D) +
      (k ^ 2 * edgeMass (G.induce (S : Set V)) (fun u => w u.1 * m u) +
        (1 / 2 : ℝ) * (wSum w D) ^ 2 -
        k * ∑ u : S, ∑ v ∈ D, if G.Adj u.1 v then w u.1 * m u * w v else 0) := by
  have hw_pos : ∀ v : V, 0 < w v := fun v => (isMaxPotF_pos_and_stationarity G hw v).1
  set t : ℝ := wSum w D
  let q : V → ℝ := fun v =>
    if h : v ∈ S then (1 + k * m ⟨v, h⟩) * w v
    else if v ∈ D then 0
    else w v
  have hq_nn : ∀ v : V, 0 ≤ q v := fun v => by
    simp only [q]
    split_ifs with hvS hvD
    · have hm0 := (hm ⟨v, hvS⟩).1
      exact mul_nonneg (by positivity) (hw_pos v).le
    · exact le_rfl
    · exact (hw_pos v).le
  have hvar := potF_sub_eq_of_isMaxPotF G hw hq_nn
  have hvtx : (∑ v : V, (q v * Real.log (q v / w v) - q v + w v)) ≤
      k * Ar * x * (∑ u : S, w u.1 * m u) + t := by
    have hsplit : (∑ v : V, (q v * Real.log (q v / w v) - q v + w v)) =
        (∑ v ∈ S, (q v * Real.log (q v / w v) - q v + w v)) +
        (∑ v ∈ D, (q v * Real.log (q v / w v) - q v + w v)) := by
      rw [← Finset.sum_union hdisj]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun v _ hvSD => ?_
      rw [Finset.mem_union, not_or] at hvSD
      simp [q, hvSD.1, hvSD.2, div_self (hw_pos v).ne']
    rw [hsplit]
    have hDsum : ∑ v ∈ D, (q v * Real.log (q v / w v) - q v + w v) = t := by
      unfold t wSum
      refine Finset.sum_congr rfl fun v hvD => ?_
      have hvS : v ∉ S := Finset.disjoint_right.mp hdisj hvD
      simp [q, hvS, hvD]
    have hSsum : ∑ v ∈ S, (q v * Real.log (q v / w v) - q v + w v) ≤
        k * Ar * x * (∑ u : S, w u.1 * m u) := by
      rw [← Finset.sum_coe_sort S (fun v => q v * Real.log (q v / w v) - q v + w v),
        Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      set y : ℝ := k * m u
      have hmu := hm u
      have hy_nn : 0 ≤ y := mul_nonneg hk_pos.le hmu.1
      have hy_le : y ≤ k * br := mul_le_mul_of_nonneg_left hmu.2 hk_pos.le
      have hlog_y : Real.log (1 + y) ≤ Ar * x :=
        (Real.log_le_log (by linarith) (by linarith)).trans hlog_br
      have hlog_le_y : Real.log (1 + y) ≤ y := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + y by linarith)
        linarith
      have hstep : (1 + y) * Real.log (1 + y) - y ≤ y * (Ar * x) := by
        have h1 : (1 + y) * Real.log (1 + y) - y ≤ y * Real.log (1 + y) := by linarith
        have h2 : y * Real.log (1 + y) ≤ y * (Ar * x) := mul_le_mul_of_nonneg_left hlog_y hy_nn
        linarith
      have hq_u : q u.1 = (1 + y) * w u.1 := by simp [q, u.2, y]
      have hdiv : q u.1 / w u.1 = 1 + y := by
        rw [hq_u, mul_div_cancel_right₀ _ (hw_pos u.1).ne']
      have hrewrite : q u.1 * Real.log (q u.1 / w u.1) - q u.1 + w u.1 =
          w u.1 * ((1 + y) * Real.log (1 + y) - y) := by
        rw [hdiv, hq_u]; ring
      rw [hrewrite]
      have hmul := mul_le_mul_of_nonneg_left hstep (hw_pos u.1).le
      calc w u.1 * ((1 + y) * Real.log (1 + y) - y)
          ≤ w u.1 * (y * (Ar * x)) := hmul
        _ = k * Ar * x * (w u.1 * m u) := by simp only [y]; ring
    rw [hDsum]
    linarith
  have hedge : edgeMass G (fun v => q v - w v) ≤
      k ^ 2 * edgeMass (G.induce (S : Set V)) (fun u => w u.1 * m u) +
      (1 / 2 : ℝ) * t ^ 2 -
      k * ∑ u : S, ∑ v ∈ D, if G.Adj u.1 v then w u.1 * m u * w v else 0 := by
    let d : V → ℝ := fun v => q v - w v
    have hd_zero : ∀ v, v ∉ S ∪ D → d v = 0 := fun v hv => by
      rw [Finset.mem_union, not_or] at hv
      simp [d, q, hv.1, hv.2]
    have hd_S : ∀ v (hv : v ∈ S), d v = k * (w v * m ⟨v, hv⟩) := fun v hv => by
      simp only [d, q, dite_eq_left hv]; ring
    have hd_D : ∀ v, v ∈ D → d v = -w v := fun v hv => by
      have hvS : v ∉ S := Finset.disjoint_right.mp hdisj hv
      simp only [d, q, dite_eq_right hvS, ite_eq_left hv]; ring
    have hdecomp :
        ∑ u : V, ∑ v : V, (if G.Adj u v then d u * d v else 0) =
        (∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then d u * d v else 0) +
        (∑ u ∈ S, ∑ v ∈ D, if G.Adj u v then d u * d v else 0) +
        (∑ u ∈ D, ∑ v ∈ S, if G.Adj u v then d u * d v else 0) +
        (∑ u ∈ D, ∑ v ∈ D, if G.Adj u v then d u * d v else 0) := by
      have h1 :
          ∑ u : V, ∑ v : V, (if G.Adj u v then d u * d v else 0) =
          ∑ u ∈ S ∪ D, ∑ v ∈ S ∪ D, (if G.Adj u v then d u * d v else 0) := by
        rw [← Finset.sum_subset (Finset.subset_univ (S ∪ D))]
        · refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_subset (Finset.subset_univ (S ∪ D))]
          intro v _ hv; simp [hd_zero v hv]
        · intro u _ hu
          refine Finset.sum_eq_zero fun v _ => ?_
          simp [hd_zero u hu]
      rw [h1, Finset.sum_union hdisj]
      simp only [Finset.sum_union hdisj, Finset.sum_add_distrib]
      ring
    have hSS : (1 / 2 : ℝ) * (∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then d u * d v else 0) =
        k ^ 2 * edgeMass (G.induce (S : Set V)) (fun u => w u.1 * m u) := by
      unfold edgeMass
      dsimp only
      rw [← mul_assoc, mul_comm (k ^ 2) (1 / 2 : ℝ), mul_assoc]
      congr 1
      rw [← Finset.sum_coe_sort S (fun u => ∑ v ∈ S, if G.Adj u v then d u * d v else 0),
        Finset.mul_sum]
      refine Finset.sum_congr (by ext x; simp) fun u _ => ?_
      rw [← Finset.sum_coe_sort S (fun v => if G.Adj u.1 v then d u.1 * d v else 0),
        Finset.mul_sum]
      refine Finset.sum_congr (by ext x; simp) fun v _ => ?_
      change (if G.Adj u.1 v.1 then d u.1 * d v.1 else 0) =
        k ^ 2 * (if G.Adj u.1 v.1 then (w u.1 * m u) * (w v.1 * m v) else 0)
      have hdu : d u.1 = k * (w u.1 * m u) := hd_S u.1 u.2
      have hdv : d v.1 = k * (w v.1 * m v) := hd_S v.1 v.2
      rw [hdu, hdv]
      split_ifs <;> ring
    have hDD : ∑ u ∈ D, ∑ v ∈ D, (if G.Adj u v then d u * d v else 0) ≤ t ^ 2 := by
      calc ∑ u ∈ D, ∑ v ∈ D, (if G.Adj u v then d u * d v else 0)
          ≤ ∑ u ∈ D, ∑ v ∈ D, w u * w v := by
            refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => ?_
            rw [hd_D u hu, hd_D v hv]
            split_ifs
            · linarith
            · exact mul_nonneg (hw_pos u).le (hw_pos v).le
        _ = t ^ 2 := by
            unfold t wSum
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
    have hSD : ∑ u ∈ S, ∑ v ∈ D, (if G.Adj u v then d u * d v else 0) =
        -k * ∑ u : S, ∑ v ∈ D, if G.Adj u.1 v then w u.1 * m u * w v else 0 := by
      rw [← Finset.sum_coe_sort S (fun u => ∑ v ∈ D, if G.Adj u v then d u * d v else 0),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hdu : d u.1 = k * (w u.1 * m u) := hd_S u.1 u.2
      rw [hdu, hd_D v hv]
      split_ifs <;> ring
    have hDS : ∑ u ∈ D, ∑ v ∈ S, (if G.Adj u v then d u * d v else 0) =
        ∑ u ∈ S, ∑ v ∈ D, (if G.Adj u v then d u * d v else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases hadj : G.Adj v u
      · rw [ite_eq_left hadj, ite_eq_left hadj.symm]; ring
      · rw [ite_eq_right hadj, ite_eq_right (fun h => hadj h.symm)]
    have hem_eq : edgeMass G d = (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, if G.Adj u v then d u * d v else 0 := rfl
    rw [hem_eq, hdecomp, hDS]
    linarith
  linarith [hvar.1, hvar.2]

private lemma crossMass_disjoint_error_bound {r : ℕ} {x s t cm : ℝ}
    (hx : 1 ≤ x) (hS_lo : Real.exp (-x) ≤ s) (hS_hi : s ≤ Real.exp x)
    (ht_nn : 0 ≤ t) (hD_hi : t ≤ Real.exp x)
    (hmain : Real.exp (4 * x) * cm ≤
      Real.exp (4 * x) * (4 + 8 * ((r : ℝ) - 2) + (1 + (r : ℝ) * ((r : ℝ) - 2)) * Real.log 2) *
        x * s + t + s ^ 2 + (1 / 2 : ℝ) * t ^ 2) :
    cm ≤ (4 * (r : ℝ) ^ 2) * x * s := by
  set k : ℝ := Real.exp (4 * x)
  set Ar : ℝ := 4 + 8 * ((r : ℝ) - 2) + (1 + (r : ℝ) * ((r : ℝ) - 2)) * Real.log 2
  have hk_pos : 0 < k := Real.exp_pos _
  have hs_pos : 0 < s := lt_of_lt_of_le (Real.exp_pos (-x)) hS_lo
  have hx_nn : 0 ≤ x := by linarith
  have hexp_le1 : Real.exp x ≤ k := Real.exp_le_exp.mpr (by linarith)
  have herr1 : s ^ 2 ≤ k * (x * s) := by
    have h1 : s ≤ k * x := calc
      s ≤ Real.exp x := hS_hi
      _ ≤ k := hexp_le1
      _ = k * 1 := (mul_one k).symm
      _ ≤ k * x := mul_le_mul_of_nonneg_left hx hk_pos.le
    calc s ^ 2 = s * s := sq s
      _ ≤ (k * x) * s := mul_le_mul_of_nonneg_right h1 hs_pos.le
      _ = k * (x * s) := by ring
  have herr2 : t ≤ k * (x * s) := by
    have h1 : Real.exp x ≤ k * Real.exp (-x) := by
      simp only [k, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have h2 : t ≤ k * s := hD_hi.trans (h1.trans (mul_le_mul_of_nonneg_left hS_lo hk_pos.le))
    calc t ≤ k * s := h2
      _ = (k * s) * 1 := (mul_one _).symm
      _ ≤ (k * s) * x := mul_le_mul_of_nonneg_left hx (mul_nonneg hk_pos.le hs_pos.le)
      _ = k * (x * s) := by ring
  have herr3 : (1 / 2 : ℝ) * t ^ 2 ≤ k * (x * s) := by
    have ht2 : t ^ 2 ≤ Real.exp (2 * x) := by
      have hsq : Real.exp (2 * x) = Real.exp x ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hsq, sq, sq]
      exact mul_le_mul hD_hi hD_hi ht_nn (Real.exp_pos x).le
    have h1 : Real.exp (2 * x) ≤ k * Real.exp (-x) := by
      simp only [k, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have h2 : t ^ 2 ≤ k * s := ht2.trans (h1.trans (mul_le_mul_of_nonneg_left hS_lo hk_pos.le))
    have h3 : (1 / 2 : ℝ) * t ^ 2 ≤ k * s := by
      have : 0 ≤ t ^ 2 := sq_nonneg t
      linarith
    calc (1 / 2 : ℝ) * t ^ 2 ≤ k * s := h3
      _ = (k * s) * 1 := (mul_one _).symm
      _ ≤ (k * s) * x := mul_le_mul_of_nonneg_left hx (mul_nonneg hk_pos.le hs_pos.le)
      _ = k * (x * s) := by ring
  have hAr_le : Ar + 3 ≤ 4 * (r : ℝ) ^ 2 := by
    have hlog2_le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hsq : 0 ≤ 1 + (r : ℝ) * ((r : ℝ) - 2) := by
      have : 1 + (r : ℝ) * ((r : ℝ) - 2) = ((r : ℝ) - 1) ^ 2 := by ring
      rw [this]; exact sq_nonneg _
    have h1 : (1 + (r : ℝ) * ((r : ℝ) - 2)) * Real.log 2 ≤ 1 + (r : ℝ) * ((r : ℝ) - 2) := by
      calc (1 + (r : ℝ) * ((r : ℝ) - 2)) * Real.log 2
          ≤ (1 + (r : ℝ) * ((r : ℝ) - 2)) * 1 := mul_le_mul_of_nonneg_left hlog2_le hsq
        _ = 1 + (r : ℝ) * ((r : ℝ) - 2) := mul_one _
    have h2 : 0 ≤ 3 * ((r : ℝ) - 1) ^ 2 + 5 := by positivity
    simp only [Ar]
    linarith [h1, h2]
  have hbound : k * cm ≤ k * ((4 * (r : ℝ) ^ 2) * x * s) := by
    have h1 : k * cm ≤ k * ((Ar + 3) * x * s) := by linarith
    have h2 : (Ar + 3) * x * s ≤ (4 * (r : ℝ) ^ 2) * x * s := by
      have hxs : 0 ≤ x * s := mul_nonneg hx_nn hs_pos.le
      calc (Ar + 3) * x * s = (Ar + 3) * (x * s) := by ring
        _ ≤ (4 * (r : ℝ) ^ 2) * (x * s) := mul_le_mul_of_nonneg_right hAr_le hxs
        _ = (4 * (r : ℝ) ^ 2) * x * s := by ring
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hk_pos.le)
  exact le_of_mul_le_mul_left hbound hk_pos

private lemma crossMass_disjoint_middle {r : ℕ} (hr : 2 ≤ r)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree r)
    {w : V → ℝ} (hw : IsMaxPotF G w)
    {x : ℝ} (hx : 1 ≤ x) {S D : Finset V} (hdisj : Disjoint S D)
    (hS_lo : Real.exp (-x) ≤ wSum w S) (hS_hi : wSum w S ≤ Real.exp x)
    (hD_hi : wSum w D ≤ Real.exp x) :
    crossMass G w S D ≤ (4 * (r : ℝ) ^ 2) * x * wSum w S := by
  set s : ℝ := wSum w S
  set t : ℝ := wSum w D
  set ε : ℝ := Real.exp (-8 * x)
  set k : ℝ := Real.exp (4 * x)
  set Ar : ℝ := 4 + 8 * ((r : ℝ) - 2) + (1 + (r : ℝ) * ((r : ℝ) - 2)) * Real.log 2
  have hε_pos : 0 < ε := Real.exp_pos _
  have hk_pos : 0 < k := Real.exp_pos _
  have hε_le : ε ≤ 1 / 2 := by
    have h1 : (2 : ℝ) ≤ Real.exp (8 * x) := by
      have h := Real.add_one_le_exp (8 * x)
      linarith
    have h2 : ε = (Real.exp (8 * x))⁻¹ := by
      simp only [ε, ← Real.exp_neg]; ring_nf
    rw [h2, one_div]
    exact inv_anti₀ (by norm_num) h1
  have hw_pos : ∀ v : V, 0 < w v := fun v => (isMaxPotF_pos_and_stationarity G hw v).1
  obtain ⟨L, hL1, hL2, hL3, hL4, hL5⟩ :=
    exists_random_multipliers hr (G.induce (S : Set V)) (cliqueFree_induce hcf S)
      (fun u : S => w u.1) (fun u : S => hw_pos u.1) hε_pos hε_le
  have hwSumS : wSum (fun u : S => w u.1) Finset.univ = s := by
    unfold wSum s
    exact Finset.sum_coe_sort S w
  rw [hwSumS] at hL5
  have ht_nn : 0 ≤ t := Finset.sum_nonneg fun v _ => (hw_pos v).le
  set br : ℝ := (2 : ℝ) ^ (r * (r - 2)) * ε ^ (-((r - 2 : ℕ) : ℤ))
  have hbr_ge_one : 1 ≤ br := one_le_br r hε_pos hε_le
  have hk_ge_one : 1 ≤ k := Real.one_le_exp (by linarith)
  have hlog_br : Real.log (1 + k * br) ≤ Ar * x := by
    have h1_le : 1 ≤ k * br := one_le_mul_of_one_le_of_one_le hk_ge_one hbr_ge_one
    have h2 : 1 + k * br ≤ 2 * k * br := by linarith
    have hlog1 : Real.log (1 + k * br) ≤ Real.log (2 * k * br) :=
      Real.log_le_log (by linarith) h2
    have hlog2 : Real.log (2 * k * br) =
        (4 + 8 * ((r : ℝ) - 2)) * x + (1 + (r : ℝ) * ((r : ℝ) - 2)) * Real.log 2 := by
      have hεpow : ε ^ (-((r - 2 : ℕ) : ℤ)) = Real.exp (8 * ((r : ℝ) - 2) * x) := by
        rw [zpow_neg, zpow_natCast, ← inv_pow]
        have hεinv : ε⁻¹ = Real.exp (8 * x) := by
          simp only [ε, ← Real.exp_neg]; ring_nf
        rw [hεinv, ← Real.exp_nat_mul]
        congr 1
        have hcast : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by
          rw [Nat.cast_sub hr, Nat.cast_ofNat]
        rw [hcast]
        ring
      have h2kbr : 2 * k * br =
          (2 : ℝ) ^ (1 + r * (r - 2)) * Real.exp ((4 + 8 * ((r : ℝ) - 2)) * x) := by
        calc 2 * k * br
            = (2 * (2 : ℝ) ^ (r * (r - 2))) *
                (Real.exp (4 * x) * Real.exp (8 * ((r : ℝ) - 2) * x)) := by
                simp only [br, hεpow, k]; ring
          _ = (2 : ℝ) ^ (1 + r * (r - 2)) * Real.exp ((4 + 8 * ((r : ℝ) - 2)) * x) := by
                rw [pow_add, pow_one, ← Real.exp_add]
                congr 2
                ring
      rw [h2kbr, Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_pow, Real.log_exp]
      have hcast : ((1 + r * (r - 2) : ℕ) : ℝ) = 1 + (r : ℝ) * ((r : ℝ) - 2) := by
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_sub hr, Nat.cast_ofNat]
      rw [hcast]
      ring
    have hlog2_nn : 0 ≤ (1 + (r : ℝ) * ((r : ℝ) - 2)) * Real.log 2 := by
      have hsq : 0 ≤ 1 + (r : ℝ) * ((r : ℝ) - 2) := by
        have : 1 + (r : ℝ) * ((r : ℝ) - 2) = ((r : ℝ) - 1) ^ 2 := by ring
        rw [this]; exact sq_nonneg _
      exact mul_nonneg hsq (Real.log_nonneg (by norm_num))
    calc Real.log (1 + k * br) ≤ Real.log (2 * k * br) := hlog1
      _ = (4 + 8 * ((r : ℝ) - 2)) * x + (1 + (r : ℝ) * ((r : ℝ) - 2)) * Real.log 2 := hlog2
      _ ≤ (4 + 8 * ((r : ℝ) - 2)) * x + ((1 + (r : ℝ) * ((r : ℝ) - 2)) * Real.log 2) * x := by
          have := mul_le_mul_of_nonneg_left hx hlog2_nn
          linarith
      _ = Ar * x := by simp only [Ar]; ring
  -- Average the pointwise inequality over L
  have havg : 0 ≤ (L.map (fun pm => pm.1 * (
      (k * Ar * x * (∑ u : S, w u.1 * pm.2 u) + t) +
      (k ^ 2 * edgeMass (G.induce (S : Set V)) (fun u => w u.1 * pm.2 u) +
        (1 / 2 : ℝ) * t ^ 2 -
        k * ∑ u : S, ∑ v ∈ D, if G.Adj u.1 v then w u.1 * pm.2 u * w v else 0)))).sum := by
    refine List.sum_nonneg fun z hz => ?_
    rcases List.mem_map.mp hz with ⟨pm, hpm, rfl⟩
    exact mul_nonneg (hL1 pm hpm)
      (crossMass_disjoint_pointwise G hw hk_pos hlog_br hdisj (hL3 pm hpm))
  -- Evaluate each average term
  have hterm1 : (L.map (fun pm => pm.1 * (k * Ar * x * ∑ u : S, w u.1 * pm.2 u))).sum =
      k * Ar * x * s := by
    have h1 : (L.map (fun pm => pm.1 * (k * Ar * x * ∑ u : S, w u.1 * pm.2 u))).sum =
        k * Ar * x * (L.map (fun pm => ∑ u : S, w u.1 * (pm.1 * pm.2 u))).sum := by
      rw [← list_sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun pm _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [h1, list_sum_finset L Finset.univ]
    have h2 : ∑ u : S, (L.map (fun pm => w u.1 * (pm.1 * pm.2 u))).sum = s := by
      have : ∀ u : S, (L.map (fun pm => w u.1 * (pm.1 * pm.2 u))).sum = w u.1 := fun u => by
        rw [list_sum_map_mul_left, hL4 u, mul_one]
      simp_rw [this]
      exact Finset.sum_coe_sort S w
    rw [h2]
  have hterm2 : (L.map (fun pm => pm.1 * t)).sum = t := by
    have : (L.map (fun pm => pm.1 * t)).sum = t * (L.map Prod.fst).sum := by
      rw [← list_sum_map_mul_left]
      congr 1; refine List.map_congr_left fun pm _ => by ring
    rw [this, hL2, mul_one]
  have hterm3 : (L.map (fun pm => pm.1 * (k ^ 2 *
      edgeMass (G.induce (S : Set V)) (fun u => w u.1 * pm.2 u)))).sum ≤ s ^ 2 := by
    have h1 : (L.map (fun pm => pm.1 * (k ^ 2 *
        edgeMass (G.induce (S : Set V)) (fun u => w u.1 * pm.2 u)))).sum =
        k ^ 2 * (L.map (fun pm =>
          pm.1 * edgeMass (G.induce (S : Set V)) (fun u => w u.1 * pm.2 u))).sum := by
      rw [← list_sum_map_mul_left]
      congr 1; refine List.map_congr_left fun pm _ => by ring
    rw [h1]
    have hk2ε : k ^ 2 * ε = 1 := by
      simp only [k, ε, sq, ← Real.exp_add]
      have : 4 * x + 4 * x + -8 * x = 0 := by ring
      rw [this, Real.exp_zero]
    calc k ^ 2 * (L.map (fun pm =>
            pm.1 * edgeMass (G.induce (S : Set V)) (fun u => w u.1 * pm.2 u))).sum
        ≤ k ^ 2 * (ε * s ^ 2) := mul_le_mul_of_nonneg_left hL5 (sq_nonneg k)
      _ = (k ^ 2 * ε) * s ^ 2 := by ring
      _ = s ^ 2 := by rw [hk2ε, one_mul]
  have hterm4 : (L.map (fun pm => pm.1 * ((1 / 2 : ℝ) * t ^ 2))).sum = (1 / 2 : ℝ) * t ^ 2 := by
    have : (L.map (fun pm => pm.1 * ((1 / 2 : ℝ) * t ^ 2))).sum =
        ((1 / 2 : ℝ) * t ^ 2) * (L.map Prod.fst).sum := by
      rw [← list_sum_map_mul_left]
      congr 1; refine List.map_congr_left fun pm _ => by ring
    rw [this, hL2, mul_one]
  have hterm5 : (L.map (fun pm => pm.1 * (k *
      ∑ u : S, ∑ v ∈ D, if G.Adj u.1 v then w u.1 * pm.2 u * w v else 0))).sum =
      k * crossMass G w S D := by
    have h1 : (L.map (fun pm => pm.1 * (k *
        ∑ u : S, ∑ v ∈ D, if G.Adj u.1 v then w u.1 * pm.2 u * w v else 0))).sum =
        k * (L.map (fun pm => ∑ u : S, ∑ v ∈ D,
          if G.Adj u.1 v then (w u.1 * w v) * (pm.1 * pm.2 u) else 0)).sum := by
      rw [← list_sum_map_mul_left]
      congr 1; refine List.map_congr_left fun pm _ => ?_
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> ring
    rw [h1, list_sum_finset L Finset.univ]
    congr 1
    unfold crossMass
    rw [← Finset.sum_coe_sort S (fun u => ∑ v ∈ D, if G.Adj u v then w u * w v else 0)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [list_sum_finset L D]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hadj : G.Adj u.1 v
    · simp only [ite_eq_left hadj]
      rw [list_sum_map_mul_left, hL4 u, mul_one]
    · simp only [ite_eq_right hadj]
      exact list_sum_eq_zero_of_all_zero L _ fun _ _ => rfl
  -- Combine all 5 averaged terms
  have hexpand :
      (L.map (fun pm => pm.1 * (
        (k * Ar * x * (∑ u : S, w u.1 * pm.2 u) + t) +
        (k ^ 2 * edgeMass (G.induce (S : Set V)) (fun u => w u.1 * pm.2 u) +
          (1 / 2 : ℝ) * t ^ 2 -
          k * ∑ u : S, ∑ v ∈ D, if G.Adj u.1 v then w u.1 * pm.2 u * w v else 0)))).sum =
      (L.map (fun pm => pm.1 * (k * Ar * x * ∑ u : S, w u.1 * pm.2 u))).sum +
      (L.map (fun pm => pm.1 * t)).sum +
      (L.map (fun pm => pm.1 * (k ^ 2 *
        edgeMass (G.induce (S : Set V)) (fun u => w u.1 * pm.2 u)))).sum +
      (L.map (fun pm => pm.1 * ((1 / 2 : ℝ) * t ^ 2))).sum -
      (L.map (fun pm => pm.1 * (k *
        ∑ u : S, ∑ v ∈ D, if G.Adj u.1 v then w u.1 * pm.2 u * w v else 0))).sum := by
    rw [← list_sum_add, ← list_sum_add, ← list_sum_add, ← list_sum_sub]
    congr 1
    refine List.map_congr_left fun pm _ => by ring
  rw [hexpand, hterm1, hterm2, hterm4, hterm5] at havg
  have hmain : k * crossMass G w S D ≤ k * Ar * x * s + t + s ^ 2 + (1 / 2 : ℝ) * t ^ 2 := by
    linarith [hterm3]
  exact crossMass_disjoint_error_bound hx hS_lo hS_hi ht_nn hD_hi hmain

private lemma crossMass_disjoint {r : ℕ} (hr : 2 ≤ r)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree r)
    {w : V → ℝ} (hw : IsMaxPotF G w)
    {x : ℝ} (hx : 1 ≤ x) {S D : Finset V} (hdisj : Disjoint S D)
    (hS_hi : wSum w S ≤ Real.exp x) (hD_hi : wSum w D ≤ Real.exp x) :
    crossMass G w S D ≤ (4 * (r : ℝ) ^ 2) * gx x (wSum w S) := by
  set s : ℝ := wSum w S
  have hw_pos : ∀ v : V, 0 < w v := fun v => (isMaxPotF_pos_and_stationarity G hw v).1
  have hs_nn : 0 ≤ s := Finset.sum_nonneg fun v _ => (hw_pos v).le
  rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
  · have hS_empty : S = ∅ := by
      by_contra hne
      obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have : w v ≤ s := Finset.single_le_sum (fun u _ => (hw_pos u).le) hv
      linarith [hw_pos v]
    simp [hS_empty, crossMass, s, ← hs0, gx]
  · by_cases hlo : Real.exp (-x) ≤ s
    · have hmid := crossMass_disjoint_middle hr G hcf hw hx hdisj hlo hS_hi hD_hi
      have hxs_le : x * s ≤ gx x s := by
        unfold gx
        rw [ite_eq_right (not_le.mpr hs_pos)]
        have : 0 ≤ max 0 (Real.log (1 / s)) := le_max_left _ _
        nlinarith
      calc crossMass G w S D ≤ (4 * (r : ℝ) ^ 2) * x * s := hmid
        _ = (4 * (r : ℝ) ^ 2) * (x * s) := by ring
        _ ≤ (4 * (r : ℝ) ^ 2) * gx x s :=
            mul_le_mul_of_nonneg_left hxs_le (by positivity)
    · push Not at hlo
      set x' : ℝ := Real.log (1 / s)
      have hx'_gt : x < x' := by
        have h1 : Real.exp x < 1 / s := by
          rw [lt_div_iff₀ hs_pos]
          calc Real.exp x * s < Real.exp x * Real.exp (-x) :=
                mul_lt_mul_of_pos_left hlo (Real.exp_pos x)
            _ = 1 := by rw [← Real.exp_add]; simp
        calc x = Real.log (Real.exp x) := (Real.log_exp x).symm
          _ < Real.log (1 / s) := Real.log_lt_log (Real.exp_pos x) h1
      have hx'1 : 1 ≤ x' := by linarith
      have hlo' : Real.exp (-x') ≤ s := by
        have : Real.exp (-x') = s := by
          simp only [x', one_div, Real.log_inv, neg_neg, Real.exp_log hs_pos]
        exact this.le
      have hS_hi' : s ≤ Real.exp x' := hS_hi.trans (Real.exp_le_exp.mpr hx'_gt.le)
      have hD_hi' : wSum w D ≤ Real.exp x' := hD_hi.trans (Real.exp_le_exp.mpr hx'_gt.le)
      have hmid := crossMass_disjoint_middle hr G hcf hw hx'1 hdisj hlo' hS_hi' hD_hi'
      have hx's_le : x' * s ≤ gx x s := by
        unfold gx
        rw [ite_eq_right (not_le.mpr hs_pos)]
        have hmax : x' ≤ max 0 (Real.log (1 / s)) := le_max_right _ _
        nlinarith
      calc crossMass G w S D ≤ (4 * (r : ℝ) ^ 2) * x' * s := hmid
        _ = (4 * (r : ℝ) ^ 2) * (x' * s) := by ring
        _ ≤ (4 * (r : ℝ) ^ 2) * gx x s :=
            mul_le_mul_of_nonneg_left hx's_le (by positivity)

private lemma card_bool_pair_filter {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (huv : u ≠ v) :
    4 * (Finset.univ.filter (fun c : V → Bool => c u = true ∧ c v = false)).card =
      Fintype.card (V → Bool) := by
  let fiber (a b : Bool) : Finset (V → Bool) :=
    Finset.univ.filter (fun c : V → Bool => c u = a ∧ c v = b)
  have hcard_eq : ∀ a b : Bool, (fiber a b).card = (fiber true false).card := by
    intro a b
    refine Finset.card_bij (fun c _ => Function.update (Function.update c u true) v false)
      ?_ ?_ ?_
    · intro c _
      simp [fiber, Function.update_of_ne huv]
    · intro c₁ hc₁ c₂ hc₂ heq
      have h1 := (Finset.mem_filter.mp hc₁).2
      have h2 := (Finset.mem_filter.mp hc₂).2
      funext z
      by_cases hzu : z = u
      · subst hzu; rw [h1.1, h2.1]
      · by_cases hzv : z = v
        · subst hzv; rw [h1.2, h2.2]
        · have hz := congrFun heq z
          simpa [Function.update_of_ne hzu, Function.update_of_ne hzv] using hz
    · intro c hc
      refine ⟨Function.update (Function.update c u a) v b, ?_, ?_⟩
      · simp [fiber, Function.update_of_ne huv]
      · have hc' := (Finset.mem_filter.mp hc).2
        funext z
        by_cases hzv : z = v
        · subst hzv; simp [hc'.2]
        · by_cases hzu : z = u
          · subst hzu; simp [Function.update_of_ne huv, hc'.1]
          · simp [Function.update_of_ne hzv, Function.update_of_ne hzu]
  have hpart : (Finset.univ : Finset (V → Bool)) =
      (fiber true false ∪ fiber true true) ∪ (fiber false false ∪ fiber false true) := by
    ext c
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, fiber, true_iff]
    cases c u <;> cases c v <;> simp
  have hd1 : Disjoint (fiber true false) (fiber true true) := by
    rw [Finset.disjoint_left]; intro c h1 h2
    have a := (Finset.mem_filter.mp h1).2.2
    have b := (Finset.mem_filter.mp h2).2.2
    rw [a] at b; exact Bool.false_ne_true b
  have hd2 : Disjoint (fiber false false) (fiber false true) := by
    rw [Finset.disjoint_left]; intro c h1 h2
    have a := (Finset.mem_filter.mp h1).2.2
    have b := (Finset.mem_filter.mp h2).2.2
    rw [a] at b; exact Bool.false_ne_true b
  have hd3 : Disjoint (fiber true false ∪ fiber true true) (fiber false false ∪ fiber false true) := by
    rw [Finset.disjoint_left]; intro c h1 h2
    have hu1 : c u = true := by
      rcases Finset.mem_union.mp h1 with h | h <;> exact (Finset.mem_filter.mp h).2.1
    have hu2 : c u = false := by
      rcases Finset.mem_union.mp h2 with h | h <;> exact (Finset.mem_filter.mp h).2.1
    rw [hu1] at hu2; exact Bool.false_ne_true hu2.symm
  have htot : Fintype.card (V → Bool) =
      (fiber true false).card + (fiber true true).card +
      (fiber false false).card + (fiber false true).card := by
    rw [← Finset.card_univ, hpart, Finset.card_union_of_disjoint hd3,
      Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]
    omega
  change 4 * (fiber true false).card = Fintype.card (V → Bool)
  rw [htot, hcard_eq true true, hcard_eq false false, hcard_eq false true]
  omega

theorem crossMassBound_of_isMaxPotF {r : ℕ} (hr : 2 ≤ r)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree r)
    {w : V → ℝ} (hw : IsMaxPotF G w) :
    CrossMassBound G w (16 * (r : ℝ) ^ 2) := by
  intro x hx S D hS hD
  have hw_nn : ∀ v : V, 0 ≤ w v := hw.1
  let S' (c : V → Bool) : Finset V := S.filter (fun v => c v = true)
  let D' (c : V → Bool) : Finset V := D.filter (fun v => c v = false)
  have hstep : ∀ c : V → Bool,
      crossMass G w (S' c) (D' c) ≤ (4 * (r : ℝ) ^ 2) * gx x (wSum w S) := by
    intro c
    have hdisj : Disjoint (S' c) (D' c) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have a := (Finset.mem_filter.mp hv1).2
      have b := (Finset.mem_filter.mp hv2).2
      rw [a] at b; exact Bool.false_ne_true b.symm
    have hS'le : wSum w (S' c) ≤ wSum w S :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun v _ _ => hw_nn v
    have hD'le : wSum w (D' c) ≤ wSum w D :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun v _ _ => hw_nn v
    have hS'nn : 0 ≤ wSum w (S' c) := Finset.sum_nonneg fun v _ => hw_nn v
    calc crossMass G w (S' c) (D' c)
        ≤ (4 * (r : ℝ) ^ 2) * gx x (wSum w (S' c)) :=
          crossMass_disjoint hr G hcf hw hx hdisj (hS'le.trans hS) (hD'le.trans hD)
      _ ≤ (4 * (r : ℝ) ^ 2) * gx x (wSum w S) :=
          mul_le_mul_of_nonneg_left (gx_mono hx hS'nn hS'le) (by positivity)
  have hsum_le :
      ∑ c : V → Bool, crossMass G w (S' c) (D' c) ≤
      (Fintype.card (V → Bool) : ℝ) * ((4 * (r : ℝ) ^ 2) * gx x (wSum w S)) := by
    calc ∑ c : V → Bool, crossMass G w (S' c) (D' c)
        ≤ ∑ _c : V → Bool, ((4 * (r : ℝ) ^ 2) * gx x (wSum w S)) :=
          Finset.sum_le_sum fun c _ => hstep c
      _ = (Fintype.card (V → Bool) : ℝ) * ((4 * (r : ℝ) ^ 2) * gx x (wSum w S)) := by simp
  have hsum_eq :
      4 * ∑ c : V → Bool, crossMass G w (S' c) (D' c) =
      (Fintype.card (V → Bool) : ℝ) * crossMass G w S D := by
    unfold crossMass
    have hrewrite : ∀ c : V → Bool,
        ∑ u ∈ S' c, ∑ v ∈ D' c, (if G.Adj u v then w u * w v else 0) =
        ∑ u ∈ S, ∑ v ∈ D,
          if c u = true ∧ c v = false then (if G.Adj u v then w u * w v else 0) else 0 := by
      intro c
      simp only [S', D', Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : c u = true
      · simp only [hu, ↓reduceIte, true_and]
      · simp [hu]
    simp_rw [hrewrite]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := D)]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hadj : G.Adj u v
    · simp only [ite_eq_left hadj]
      have hcard : (∑ c : V → Bool, if c u = true ∧ c v = false then w u * w v else 0) =
          ((Finset.univ.filter (fun c : V → Bool => c u = true ∧ c v = false)).card : ℝ) *
          (w u * w v) := by
        rw [← Finset.sum_filter]
        simp
      rw [hcard]
      have h4 := card_bool_pair_filter (G.ne_of_adj hadj)
      have h4r : (4 : ℝ) *
          ((Finset.univ.filter (fun c : V → Bool => c u = true ∧ c v = false)).card : ℝ) =
          (Fintype.card (V → Bool) : ℝ) := by exact_mod_cast h4
      calc 4 * (((Finset.univ.filter (fun c : V → Bool => c u = true ∧ c v = false)).card : ℝ) *
              (w u * w v))
          = ((4 : ℝ) * ((Finset.univ.filter (fun c : V → Bool => c u = true ∧ c v = false)).card : ℝ)) *
              (w u * w v) := by ring
        _ = (Fintype.card (V → Bool) : ℝ) * (w u * w v) := by rw [h4r]
    · simp [hadj]
  have hcard_pos : (0 : ℝ) < (Fintype.card (V → Bool) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨fun _ => false⟩
  have hmul :
      (Fintype.card (V → Bool) : ℝ) * crossMass G w S D ≤
      (Fintype.card (V → Bool) : ℝ) * ((16 * (r : ℝ) ^ 2) * gx x (wSum w S)) := by
    linarith
  exact le_of_mul_le_mul_left hmul hcard_pos

/-! ### Part 6: Lemma 3.2 (Preservation under Directed-Edge-Injective Homomorphisms) -/

private lemma wSum_image_le {V V' : Type*} [DecidableEq V]
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (π : V' → V) (A : Finset V') :
    wSum w (A.image π) ≤ wSum (fun a => w (π a)) A := by
  unfold wSum
  rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := A.image π)
    (fun a ha => Finset.mem_image_of_mem π ha)]
  refine Finset.sum_le_sum fun v hv => ?_
  obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hv
  exact Finset.single_le_sum (fun b _ => hw (π b)) (Finset.mem_filter.mpr ⟨haA, rfl⟩)

theorem crossMass_le_of_dirEdgeInj {V V' : Type*} [DecidableEq V] [DecidableEq V']
    (G : SimpleGraph V) (H : SimpleGraph V') [DecidableRel G.Adj] [DecidableRel H.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (π : V' → V)
    (hmap : ∀ a b, H.Adj a b → G.Adj (π a) (π b))
    (hinj : ∀ a₁ b₁ a₂ b₂, H.Adj a₁ b₁ → H.Adj a₂ b₂ →
      π a₁ = π a₂ → π b₁ = π b₂ → a₁ = a₂ ∧ b₁ = b₂)
    (A B : Finset V') :
    crossMass H (fun a => w (π a)) A B ≤ crossMass G w (A.image π) (B.image π) := by
  unfold crossMass
  have hLHS : (∑ a ∈ A, ∑ b ∈ B, if H.Adj a b then w (π a) * w (π b) else 0) =
      ∑ p ∈ (A ×ˢ B).filter (fun p => H.Adj p.1 p.2), w (π p.1) * w (π p.2) := by
    rw [Finset.sum_filter, Finset.sum_product]
  have hRHS : (∑ u ∈ A.image π, ∑ v ∈ B.image π, if G.Adj u v then w u * w v else 0) =
      ∑ q ∈ ((A.image π) ×ˢ (B.image π)).filter (fun q => G.Adj q.1 q.2), w q.1 * w q.2 := by
    rw [Finset.sum_filter, Finset.sum_product]
  rw [hLHS, hRHS]
  let f : V' × V' → V × V := fun p => (π p.1, π p.2)
  have hf_inj : Set.InjOn f (((A ×ˢ B).filter (fun p => H.Adj p.1 p.2)) : Set (V' × V')) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hadj₁ := (Finset.mem_filter.mp hp₁).2
    have hadj₂ := (Finset.mem_filter.mp hp₂).2
    have hpair := Prod.mk.inj heq
    have := hinj p₁.1 p₁.2 p₂.1 p₂.2 hadj₁ hadj₂ hpair.1 hpair.2
    exact Prod.ext this.1 this.2
  have hf_sub : ((A ×ˢ B).filter (fun p => H.Adj p.1 p.2)).image f ⊆
      ((A.image π) ×ˢ (B.image π)).filter (fun q => G.Adj q.1 q.2) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨hpAB, hadj⟩
    rcases Finset.mem_product.mp hpAB with ⟨ha, hb⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem π ha, Finset.mem_image_of_mem π hb⟩,
        hmap p.1 p.2 hadj⟩
  calc ∑ p ∈ (A ×ˢ B).filter (fun p => H.Adj p.1 p.2), w (π p.1) * w (π p.2)
      = ∑ q ∈ ((A ×ˢ B).filter (fun p => H.Adj p.1 p.2)).image f, w q.1 * w q.2 := by
        rw [Finset.sum_image hf_inj]
    _ ≤ ∑ q ∈ ((A.image π) ×ˢ (B.image π)).filter (fun q => G.Adj q.1 q.2), w q.1 * w q.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hf_sub fun q _ _ => mul_nonneg (hw q.1) (hw q.2)

theorem crossMassBound_of_dirEdgeInj {V V' : Type*} [Fintype V] [Fintype V']
    [DecidableEq V] [DecidableEq V']
    (G : SimpleGraph V) (H : SimpleGraph V') [DecidableRel G.Adj] [DecidableRel H.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (π : V' → V)
    (hmap : ∀ a b, H.Adj a b → G.Adj (π a) (π b))
    (hinj : ∀ a₁ b₁ a₂ b₂, H.Adj a₁ b₁ → H.Adj a₂ b₂ →
      π a₁ = π a₂ → π b₁ = π b₂ → a₁ = a₂ ∧ b₁ = b₂)
    {C : ℝ} (hCB : CrossMassBound G w C) :
    CrossMassBound H (fun a => w (π a)) C := by
  intro x hx A B hA hB
  let w' : V' → ℝ := fun a => w (π a)
  have hw'_nn : ∀ a : V', 0 ≤ w' a := fun a => hw (π a)
  have hA0_le : wSum w (A.image π) ≤ wSum w' A := wSum_image_le w hw π A
  have hB0_le : wSum w (B.image π) ≤ wSum w' B := wSum_image_le w hw π B
  have hA0_nn : 0 ≤ wSum w (A.image π) := Finset.sum_nonneg fun v _ => hw v
  have hA_nn : 0 ≤ wSum w' A := Finset.sum_nonneg fun a _ => hw'_nn a
  rcases eq_or_lt_of_le hA_nn with hA0 | hApos
  · have hzero : ∀ a ∈ A, w' a = 0 := fun a ha => by
      have hle : w' a ≤ wSum w' A := Finset.single_le_sum (fun b _ => hw'_nn b) ha
      linarith [hw'_nn a]
    have hcm0 : crossMass H w' A B = 0 := by
      unfold crossMass
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b _ => ?_
      simp [hzero a ha]
    rw [hcm0, ← hA0]
    simp [gx]
  · have hA0_pos : 0 < wSum w (A.image π) := by
      have hex : ∃ a ∈ A, 0 < w (π a) := by
        by_contra hall
        push Not at hall
        have : wSum w' A ≤ 0 := Finset.sum_nonpos fun a ha => hall a ha
        linarith
      obtain ⟨a, haA, hwa⟩ := hex
      have hle : w (π a) ≤ wSum w (A.image π) :=
        Finset.single_le_sum (fun v _ => hw v) (Finset.mem_image_of_mem π haA)
      linarith
    have hC_nn : 0 ≤ C := by
      have h0 : crossMass G w (A.image π) ∅ ≤ C * gx x (wSum w (A.image π)) :=
        hCB x hx (A.image π) ∅ (hA0_le.trans hA) (by simp [wSum, (Real.exp_pos x).le])
      have hcm0 : crossMass G w (A.image π) ∅ = 0 := by simp [crossMass]
      have hgx_pos : 0 < gx x (wSum w (A.image π)) := by
        unfold gx
        rw [ite_eq_right (not_le.mpr hA0_pos)]
        exact mul_pos hA0_pos (by linarith [le_max_left (0 : ℝ) (Real.log (1 / wSum w (A.image π)))])
      rw [hcm0] at h0
      exact nonneg_of_mul_nonneg_left h0 hgx_pos
    calc crossMass H w' A B
        ≤ crossMass G w (A.image π) (B.image π) :=
          crossMass_le_of_dirEdgeInj G H w hw π hmap hinj A B
      _ ≤ C * gx x (wSum w (A.image π)) :=
          hCB x hx (A.image π) (B.image π) (hA0_le.trans hA) (hB0_le.trans hB)
      _ ≤ C * gx x (wSum w' A) :=
          mul_le_mul_of_nonneg_left (gx_mono hx hA0_nn hA0_le) hC_nn

theorem edgeMass_le_of_dirEdgeInj {V V' : Type*} [Fintype V] [Fintype V']
    [DecidableEq V] [DecidableEq V']
    (G : SimpleGraph V) (H : SimpleGraph V') [DecidableRel G.Adj] [DecidableRel H.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (π : V' → V)
    (hmap : ∀ a b, H.Adj a b → G.Adj (π a) (π b))
    (hinj : ∀ a₁ b₁ a₂ b₂, H.Adj a₁ b₁ → H.Adj a₂ b₂ →
      π a₁ = π a₂ → π b₁ = π b₂ → a₁ = a₂ ∧ b₁ = b₂) :
    edgeMass H (fun a => w (π a)) ≤ edgeMass G w := by
  have h1 := crossMass_le_of_dirEdgeInj G H w hw π hmap hinj Finset.univ Finset.univ
  have h2 : crossMass G w (Finset.univ.image π) (Finset.univ.image π) ≤
      crossMass G w Finset.univ Finset.univ := by
    unfold crossMass
    calc ∑ u ∈ Finset.univ.image π, ∑ v ∈ Finset.univ.image π, (if G.Adj u v then w u * w v else 0)
        ≤ ∑ u ∈ Finset.univ.image π, ∑ v : V, (if G.Adj u v then w u * w v else 0) :=
          Finset.sum_le_sum fun u _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => by
              split_ifs
              · exact mul_nonneg (hw u) (hw v)
              · exact le_rfl
      _ ≤ ∑ u : V, ∑ v : V, (if G.Adj u v then w u * w v else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ =>
            Finset.sum_nonneg fun v _ => by
              split_ifs
              · exact mul_nonneg (hw u) (hw v)
              · exact le_rfl
  unfold edgeMass
  have hH : (∑ a : V', ∑ b : V', if H.Adj a b then w (π a) * w (π b) else 0) =
      crossMass H (fun a => w (π a)) Finset.univ Finset.univ := rfl
  have hG : (∑ u : V, ∑ v : V, if G.Adj u v then w u * w v else 0) =
      crossMass G w Finset.univ Finset.univ := rfl
  rw [hH, hG]
  linarith

/-! ### Part 7: Lemma 3.3 (Triangle Mass Identities and Peeling) -/

theorem sum_edge_commonWeight_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) :
    (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
      (if G.Adj u v then w u * w v * commonWeight G w u v else 0) =
    3 * triMass G w := by
  unfold commonWeight triMass
  have hsum :
      ∑ u : V, ∑ v : V,
        (if G.Adj u v then w u * w v * (∑ z : V, if G.Adj u z ∧ G.Adj v z then w z else 0) else 0) =
      ∑ u : V, ∑ v : V, ∑ z : V,
        if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z else 0 := by
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : G.Adj u v
    · simp only [ite_eq_left huv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases huz : G.Adj u z <;> by_cases hvz : G.Adj v z <;> simp [huv, huz, hvz]
    · simp [huv]
  rw [hsum]
  ring

theorem sum_nbhdTriSum_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) :
    ∑ u : V, w u * nbhdTriSum G w u = 6 * triMass G w := by
  have h1 : ∑ u : V, w u * nbhdTriSum G w u =
      ∑ u : V, ∑ v : V, (if G.Adj u v then w u * w v * commonWeight G w u v else 0) := by
    unfold nbhdTriSum
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  have h2 := sum_edge_commonWeight_eq G w
  linarith

theorem triMass_le_of_nbhdWeight_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    {L : ℝ} (hL : ∀ u : V, nbhdWeight G w u ≤ L) :
    triMass G w ≤ (L / 3) * edgeMass G w := by
  have hcomm_le : ∀ u v : V, commonWeight G w u v ≤ L := fun u v => by
    have h1 : commonWeight G w u v ≤ nbhdWeight G w u := by
      unfold commonWeight nbhdWeight
      refine Finset.sum_le_sum fun z _ => ?_
      by_cases huz : G.Adj u z <;> by_cases hvz : G.Adj v z <;> simp [huz, hvz, hw z]
    exact h1.trans (hL u)
  have h3 : 3 * triMass G w ≤ L * edgeMass G w := by
    rw [← sum_edge_commonWeight_eq G w]
    unfold edgeMass
    have hsum :
        ∑ u : V, ∑ v : V, (if G.Adj u v then w u * w v * commonWeight G w u v else 0) ≤
        L * ∑ u : V, ∑ v : V, (if G.Adj u v then w u * w v else 0) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
      split_ifs
      · calc w u * w v * commonWeight G w u v
            ≤ w u * w v * L := mul_le_mul_of_nonneg_left (hcomm_le u v) (mul_nonneg (hw u) (hw v))
          _ = L * (w u * w v) := by ring
      · simp
    linarith
  linarith

private def deleteEdge {V : Type*} (G : SimpleGraph V) (a b : V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬(u = a ∧ v = b) ∧ ¬(u = b ∧ v = a)
  symm := ⟨fun _ _ ⟨h, h1, h2⟩ => ⟨h.symm, fun ⟨hu, hv⟩ => h2 ⟨hv, hu⟩, fun ⟨hu, hv⟩ => h1 ⟨hv, hu⟩⟩⟩
  loopless := ⟨fun v ⟨h, _, _⟩ => G.loopless.irrefl v h⟩

private instance deleteEdge_decidableRel {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) :
    DecidableRel (deleteEdge G a b).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ ¬(u = a ∧ v = b) ∧ ¬(u = b ∧ v = a)))

private lemma edgeMass_deleteEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) {a b : V} (hab : G.Adj a b) :
    edgeMass G w - edgeMass (deleteEdge G a b) w = w a * w b := by
  unfold edgeMass
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hab_ne : a ≠ b := G.ne_of_adj hab
  have hsum :
      ∑ u : V, ((∑ v : V, if G.Adj u v then w u * w v else 0) -
        (∑ v : V, if (deleteEdge G a b).Adj u v then w u * w v else 0)) =
      2 * (w a * w b) := by
    have hpt : ∀ u v : V,
        (if G.Adj u v then w u * w v else 0) -
        (if (deleteEdge G a b).Adj u v then w u * w v else 0) =
        (if u = a ∧ v = b then w a * w b else 0) +
        (if u = b ∧ v = a then w a * w b else 0) := by
      intro u v
      by_cases h1 : u = a ∧ v = b
      · rcases h1 with ⟨rfl, rfl⟩
        have hba : ¬(u = v ∧ v = u) := fun h => hab_ne h.1
        simp [deleteEdge, hab, hba]
      · by_cases h2 : u = b ∧ v = a
        · rcases h2 with ⟨rfl, rfl⟩
          simp [deleteEdge, hab.symm, hab_ne, hab_ne.symm, mul_comm]
        · have heq : (deleteEdge G a b).Adj u v ↔ G.Adj u v :=
            ⟨fun h => h.1, fun h => ⟨h, h1, h2⟩⟩
          simp [heq, h1, h2]
    have hrew : ∀ u : V,
        (∑ v : V, if G.Adj u v then w u * w v else 0) -
        (∑ v : V, if (deleteEdge G a b).Adj u v then w u * w v else 0) =
        (if u = a then w a * w b else 0) + (if u = b then w a * w b else 0) := by
      intro u
      rw [← Finset.sum_sub_distrib]
      simp_rw [hpt u]
      rw [Finset.sum_add_distrib]
      congr 1
      · by_cases hua : u = a <;> simp [hua]
      · by_cases hub : u = b <;> simp [hub]
    simp_rw [hrew]
    rw [Finset.sum_add_distrib]
    simp
    ring
  rw [hsum]
  ring

private lemma triMass_deleteEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) {a b : V} (hab : G.Adj a b) :
    triMass G w - triMass (deleteEdge G a b) w = w a * w b * commonWeight G w a b := by
  unfold triMass commonWeight
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hab_ne : a ≠ b := G.ne_of_adj hab
  have hba : G.Adj b a := hab.symm
  have hpt : ∀ u v z : V,
      (if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z else 0) -
      (if (deleteEdge G a b).Adj u v ∧ (deleteEdge G a b).Adj v z ∧ (deleteEdge G a b).Adj u z
        then w u * w v * w z else 0) =
      (if u = a ∧ v = b ∧ G.Adj a z ∧ G.Adj b z then w a * w b * w z else 0) +
      (if u = b ∧ v = a ∧ G.Adj a z ∧ G.Adj b z then w a * w b * w z else 0) +
      (if v = a ∧ z = b ∧ G.Adj a u ∧ G.Adj b u then w a * w b * w u else 0) +
      (if v = b ∧ z = a ∧ G.Adj a u ∧ G.Adj b u then w a * w b * w u else 0) +
      (if u = a ∧ z = b ∧ G.Adj a v ∧ G.Adj b v then w a * w b * w v else 0) +
      (if u = b ∧ z = a ∧ G.Adj a v ∧ G.Adj b v then w a * w b * w v else 0) := by
    intro u v z
    by_cases htri : G.Adj u v ∧ G.Adj v z ∧ G.Adj u z
    · rcases htri with ⟨huv, hvz, huz⟩
      by_cases h1 : u = a ∧ v = b
      · rcases h1 with ⟨rfl, rfl⟩
        simp [deleteEdge, huv, hvz, huz, hab_ne, hab_ne.symm]
      · by_cases h2 : u = b ∧ v = a
        · rcases h2 with ⟨rfl, rfl⟩
          have hlhs :
              (if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z else 0) -
              (if (deleteEdge G v u).Adj u v ∧ (deleteEdge G v u).Adj v z ∧
                (deleteEdge G v u).Adj u z then w u * w v * w z else 0) =
              w u * w v * w z := by
            simp [deleteEdge, huv, hvz, huz]
          have hrhs :
              (if u = v ∧ v = u ∧ G.Adj v z ∧ G.Adj u z then w v * w u * w z else 0) +
              (if u = u ∧ v = v ∧ G.Adj v z ∧ G.Adj u z then w v * w u * w z else 0) +
              (if v = v ∧ z = u ∧ G.Adj v u ∧ G.Adj u u then w v * w u * w u else 0) +
              (if v = u ∧ z = v ∧ G.Adj v u ∧ G.Adj u u then w v * w u * w u else 0) +
              (if u = v ∧ z = u ∧ G.Adj v v ∧ G.Adj u v then w v * w u * w v else 0) +
              (if u = u ∧ z = v ∧ G.Adj v v ∧ G.Adj u v then w v * w u * w v else 0) =
              w v * w u * w z := by
            simp [huv, hvz, huz, hab_ne, hab_ne.symm]
          rw [hlhs, hrhs]; ring
        · by_cases h3 : v = a ∧ z = b
          · rcases h3 with ⟨rfl, rfl⟩
            simp [deleteEdge, huv, hvz, huz, huv.symm, huz.symm, hab_ne, hab_ne.symm]
            ring
          · by_cases h4 : v = b ∧ z = a
            · rcases h4 with ⟨rfl, rfl⟩
              simp [deleteEdge, huv, hvz, huz, huv.symm, huz.symm, hab_ne, hab_ne.symm]
              ring
            · by_cases h5 : u = a ∧ z = b
              · rcases h5 with ⟨rfl, rfl⟩
                simp [deleteEdge, huv, hvz, huz, hvz.symm, hab_ne, hab_ne.symm]
                ring
              · by_cases h6 : u = b ∧ z = a
                · rcases h6 with ⟨rfl, rfl⟩
                  simp [deleteEdge, huv, hvz, huz, hvz.symm, hab_ne, hab_ne.symm]
                  ring
                · have htri' : (deleteEdge G a b).Adj u v ∧ (deleteEdge G a b).Adj v z ∧
                      (deleteEdge G a b).Adj u z :=
                    ⟨⟨huv, h1, h2⟩, ⟨hvz, h3, h4⟩, ⟨huz, h5, h6⟩⟩
                  have hn1 : ¬(u = a ∧ v = b ∧ G.Adj a z ∧ G.Adj b z) := fun h => h1 ⟨h.1, h.2.1⟩
                  have hn2 : ¬(u = b ∧ v = a ∧ G.Adj a z ∧ G.Adj b z) := fun h => h2 ⟨h.1, h.2.1⟩
                  have hn3 : ¬(v = a ∧ z = b ∧ G.Adj a u ∧ G.Adj b u) := fun h => h3 ⟨h.1, h.2.1⟩
                  have hn4 : ¬(v = b ∧ z = a ∧ G.Adj a u ∧ G.Adj b u) := fun h => h4 ⟨h.1, h.2.1⟩
                  have hn5 : ¬(u = a ∧ z = b ∧ G.Adj a v ∧ G.Adj b v) := fun h => h5 ⟨h.1, h.2.1⟩
                  have hn6 : ¬(u = b ∧ z = a ∧ G.Adj a v ∧ G.Adj b v) := fun h => h6 ⟨h.1, h.2.1⟩
                  simp [huv, hvz, huz, htri', hn1, hn2, hn3, hn4, hn5, hn6]
    · have hnot' : ¬((deleteEdge G a b).Adj u v ∧ (deleteEdge G a b).Adj v z ∧
          (deleteEdge G a b).Adj u z) :=
        fun ⟨h1, h2, h3⟩ => htri ⟨h1.1, h2.1, h3.1⟩
      have hnone :
          ¬(u = a ∧ v = b ∧ G.Adj a z ∧ G.Adj b z) ∧
          ¬(u = b ∧ v = a ∧ G.Adj a z ∧ G.Adj b z) ∧
          ¬(v = a ∧ z = b ∧ G.Adj a u ∧ G.Adj b u) ∧
          ¬(v = b ∧ z = a ∧ G.Adj a u ∧ G.Adj b u) ∧
          ¬(u = a ∧ z = b ∧ G.Adj a v ∧ G.Adj b v) ∧
          ¬(u = b ∧ z = a ∧ G.Adj a v ∧ G.Adj b v) := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rintro ⟨rfl, rfl, haz, hbz⟩; exact htri ⟨hab, hbz, haz⟩
        · rintro ⟨rfl, rfl, haz, hbz⟩; exact htri ⟨hba, haz, hbz⟩
        · rintro ⟨rfl, rfl, hau, hbu⟩; exact htri ⟨hau.symm, hab, hbu.symm⟩
        · rintro ⟨rfl, rfl, hau, hbu⟩; exact htri ⟨hbu.symm, hba, hau.symm⟩
        · rintro ⟨rfl, rfl, hav, hbv⟩; exact htri ⟨hav, hbv.symm, hab⟩
        · rintro ⟨rfl, rfl, hav, hbv⟩; exact htri ⟨hbv, hav.symm, hba⟩
      simp [htri, hnot', hnone.1, hnone.2.1, hnone.2.2.1, hnone.2.2.2.1,
        hnone.2.2.2.2.1, hnone.2.2.2.2.2]
  have hsum :
      ∑ u : V, ((∑ v : V, ∑ z : V, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z else 0) -
        (∑ v : V, ∑ z : V, if (deleteEdge G a b).Adj u v ∧ (deleteEdge G a b).Adj v z ∧
          (deleteEdge G a b).Adj u z then w u * w v * w z else 0)) =
      6 * (w a * w b * ∑ z : V, if G.Adj a z ∧ G.Adj b z then w z else 0) := by
    have hinner : ∀ u : V,
        (∑ v : V, ∑ z : V, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z else 0) -
        (∑ v : V, ∑ z : V, if (deleteEdge G a b).Adj u v ∧ (deleteEdge G a b).Adj v z ∧
          (deleteEdge G a b).Adj u z then w u * w v * w z else 0) =
        ∑ v : V, ∑ z : V,
          ((if u = a ∧ v = b ∧ G.Adj a z ∧ G.Adj b z then w a * w b * w z else 0) +
           (if u = b ∧ v = a ∧ G.Adj a z ∧ G.Adj b z then w a * w b * w z else 0) +
           (if v = a ∧ z = b ∧ G.Adj a u ∧ G.Adj b u then w a * w b * w u else 0) +
           (if v = b ∧ z = a ∧ G.Adj a u ∧ G.Adj b u then w a * w b * w u else 0) +
           (if u = a ∧ z = b ∧ G.Adj a v ∧ G.Adj b v then w a * w b * w v else 0) +
           (if u = b ∧ z = a ∧ G.Adj a v ∧ G.Adj b v then w a * w b * w v else 0)) := by
      intro u
      simp_rw [← Finset.sum_sub_distrib, hpt u]
    simp_rw [hinner, Finset.sum_add_distrib]
    set S := ∑ z : V, if G.Adj a z ∧ G.Adj b z then w a * w b * w z else 0
    have hS : S = w a * w b * ∑ z : V, if G.Adj a z ∧ G.Adj b z then w z else 0 := by
      simp only [S, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs <;> ring
    have t1 : ∑ u : V, ∑ v : V, ∑ z : V,
        (if u = a ∧ v = b ∧ G.Adj a z ∧ G.Adj b z then w a * w b * w z else 0) = S := by
      have h1 : ∀ u : V, (∑ v : V, ∑ z : V,
          if u = a ∧ v = b ∧ G.Adj a z ∧ G.Adj b z then w a * w b * w z else 0) =
          if u = a then S else 0 := by
        intro u; by_cases hua : u = a
        · subst hua
          simp only [↓reduceIte, true_and]
          have h2 : ∀ v : V, (∑ z : V,
              if v = b ∧ G.Adj u z ∧ G.Adj b z then w u * w b * w z else 0) =
              if v = b then S else 0 := fun v => by by_cases hvb : v = b <;> simp [hvb, S]
          simp_rw [h2]; simp
        · simp [hua]
      simp_rw [h1]; simp
    have t2 : ∑ u : V, ∑ v : V, ∑ z : V,
        (if u = b ∧ v = a ∧ G.Adj a z ∧ G.Adj b z then w a * w b * w z else 0) = S := by
      have h1 : ∀ u : V, (∑ v : V, ∑ z : V,
          if u = b ∧ v = a ∧ G.Adj a z ∧ G.Adj b z then w a * w b * w z else 0) =
          if u = b then S else 0 := by
        intro u; by_cases hub : u = b
        · subst hub
          simp only [↓reduceIte, true_and]
          have h2 : ∀ v : V, (∑ z : V,
              if v = a ∧ G.Adj a z ∧ G.Adj u z then w a * w u * w z else 0) =
              if v = a then S else 0 := fun v => by by_cases hva : v = a <;> simp [hva, S]
          simp_rw [h2]; simp
        · simp [hub]
      simp_rw [h1]; simp
    have t3 : ∑ u : V, ∑ v : V, ∑ z : V,
        (if v = a ∧ z = b ∧ G.Adj a u ∧ G.Adj b u then w a * w b * w u else 0) = S := by
      refine Finset.sum_congr rfl fun u _ => ?_
      have h1 : ∀ v : V, (∑ z : V,
          if v = a ∧ z = b ∧ G.Adj a u ∧ G.Adj b u then w a * w b * w u else 0) =
          if v = a then (if G.Adj a u ∧ G.Adj b u then w a * w b * w u else 0) else 0 := by
        intro v; by_cases hva : v = a
        · subst hva
          simp only [↓reduceIte, true_and]
          have h2 : ∀ z : V,
              (if z = b ∧ G.Adj v u ∧ G.Adj b u then w v * w b * w u else 0) =
              if z = b then (if G.Adj v u ∧ G.Adj b u then w v * w b * w u else 0) else 0 :=
            fun z => by by_cases hzb : z = b <;> simp [hzb]
          simp_rw [h2]; simp
        · simp [hva]
      simp_rw [h1]; simp
    have t4 : ∑ u : V, ∑ v : V, ∑ z : V,
        (if v = b ∧ z = a ∧ G.Adj a u ∧ G.Adj b u then w a * w b * w u else 0) = S := by
      refine Finset.sum_congr rfl fun u _ => ?_
      have h1 : ∀ v : V, (∑ z : V,
          if v = b ∧ z = a ∧ G.Adj a u ∧ G.Adj b u then w a * w b * w u else 0) =
          if v = b then (if G.Adj a u ∧ G.Adj b u then w a * w b * w u else 0) else 0 := by
        intro v; by_cases hvb : v = b
        · subst hvb
          simp only [↓reduceIte, true_and]
          have h2 : ∀ z : V,
              (if z = a ∧ G.Adj a u ∧ G.Adj v u then w a * w v * w u else 0) =
              if z = a then (if G.Adj a u ∧ G.Adj v u then w a * w v * w u else 0) else 0 :=
            fun z => by by_cases hza : z = a <;> simp [hza]
          simp_rw [h2]; simp
        · simp [hvb]
      simp_rw [h1]; simp
    have t5 : ∑ u : V, ∑ v : V, ∑ z : V,
        (if u = a ∧ z = b ∧ G.Adj a v ∧ G.Adj b v then w a * w b * w v else 0) = S := by
      have h1 : ∀ u : V, (∑ v : V, ∑ z : V,
          if u = a ∧ z = b ∧ G.Adj a v ∧ G.Adj b v then w a * w b * w v else 0) =
          if u = a then S else 0 := by
        intro u; by_cases hua : u = a
        · subst hua
          simp only [↓reduceIte, true_and]
          refine Finset.sum_congr rfl fun v _ => ?_
          have h2 : ∀ z : V,
              (if z = b ∧ G.Adj u v ∧ G.Adj b v then w u * w b * w v else 0) =
              if z = b then (if G.Adj u v ∧ G.Adj b v then w u * w b * w v else 0) else 0 :=
            fun z => by by_cases hzb : z = b <;> simp [hzb]
          simp_rw [h2]; simp
        · simp [hua]
      simp_rw [h1]; simp
    have t6 : ∑ u : V, ∑ v : V, ∑ z : V,
        (if u = b ∧ z = a ∧ G.Adj a v ∧ G.Adj b v then w a * w b * w v else 0) = S := by
      have h1 : ∀ u : V, (∑ v : V, ∑ z : V,
          if u = b ∧ z = a ∧ G.Adj a v ∧ G.Adj b v then w a * w b * w v else 0) =
          if u = b then S else 0 := by
        intro u; by_cases hub : u = b
        · subst hub
          simp only [↓reduceIte, true_and]
          refine Finset.sum_congr rfl fun v _ => ?_
          have h2 : ∀ z : V,
              (if z = a ∧ G.Adj a v ∧ G.Adj u v then w a * w u * w v else 0) =
              if z = a then (if G.Adj a v ∧ G.Adj u v then w a * w u * w v else 0) else 0 :=
            fun z => by by_cases hza : z = a <;> simp [hza]
          simp_rw [h2]; simp
        · simp [hub]
      simp_rw [h1]; simp
    rw [t1, t2, t3, t4, t5, t6, hS]
    ring
  rw [hsum]
  ring

private lemma exists_peeled_aux {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (τ : ℝ) :
    ∀ (n : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).card = n →
      ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
        G' ≤ G ∧
        (∀ u v, G'.Adj u v → τ ≤ commonWeight G' w u v) ∧
        triMass G w - τ * edgeMass G w ≤ triMass G' w - τ * edgeMass G' w := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G instG hcard
    by_cases hex : ∃ a : V, ∃ b : V, G.Adj a b ∧ commonWeight G w a b < τ
    · obtain ⟨a, b, hab, hlt⟩ := hex
      let G₁ := deleteEdge G a b
      have hG₁_le : G₁ ≤ G := fun _ _ h => h.1
      have hsub : (Finset.univ.filter (fun p : V × V => G₁.Adj p.1 p.2)) ⊂
          (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩, ?_⟩
        intro heq
        have hmem : (a, b) ∈ Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
        rw [← heq] at hmem
        exact (Finset.mem_filter.mp hmem).2.2.1 ⟨rfl, rfl⟩
      have hcard_lt : (Finset.univ.filter (fun p : V × V => G₁.Adj p.1 p.2)).card < n := by
        rw [← hcard]
        exact Finset.card_lt_card hsub
      obtain ⟨G', instG', hle', hcomm', hinv'⟩ := ih _ hcard_lt G₁ rfl
      have hedge_step : edgeMass G w - edgeMass G₁ w = w a * w b := edgeMass_deleteEdge G w hab
      have htri_step : triMass G w - triMass G₁ w = w a * w b * commonWeight G w a b :=
        triMass_deleteEdge G w hab
      have hinv_step : triMass G w - τ * edgeMass G w ≤ triMass G₁ w - τ * edgeMass G₁ w := by
        have hwab : 0 ≤ w a * w b := mul_nonneg (hw a) (hw b)
        have hmul : w a * w b * commonWeight G w a b ≤ w a * w b * τ :=
          mul_le_mul_of_nonneg_left hlt.le hwab
        have hτe : τ * (edgeMass G w - edgeMass G₁ w) = w a * w b * τ := by rw [hedge_step]; ring
        linarith
      exact ⟨G', instG', hle'.trans hG₁_le, hcomm', hinv_step.trans hinv'⟩
    · push Not at hex
      exact ⟨G, instG, le_rfl, fun u v huv => hex u v huv, le_rfl⟩

theorem exists_peeled_subgraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
      G' ≤ G ∧
      (∀ u v, G'.Adj u v → τ ≤ commonWeight G' w u v) ∧
      triMass G w - τ * edgeMass G w ≤ triMass G' w ∧
      (∀ u, (∃ v, G'.Adj u v) →
        τ ≤ nbhdWeight G' w u ∧ τ * nbhdWeight G' w u ≤ nbhdTriSum G' w u) ∧
      (∀ C : ℝ, CrossMassBound G w C → CrossMassBound G' w C) := by
  obtain ⟨G', instG', hle, hcomm, hinv⟩ :=
    exists_peeled_aux w hw τ (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).card G rfl
  refine ⟨G', instG', hle, hcomm, ?_, ?_, ?_⟩
  · have hem_nn : 0 ≤ edgeMass G' w := edgeMass_nonneg G' hw
    nlinarith
  · intro u ⟨v, huv⟩
    refine ⟨?_, ?_⟩
    · calc τ ≤ commonWeight G' w u v := hcomm u v huv
        _ ≤ nbhdWeight G' w u := by
            unfold commonWeight nbhdWeight
            refine Finset.sum_le_sum fun z _ => ?_
            by_cases huz : G'.Adj u z <;> by_cases hvz : G'.Adj v z <;> simp [huz, hvz, hw z]
    · unfold nbhdWeight nbhdTriSum
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v' _ => ?_
      by_cases huv' : G'.Adj u v'
      · simp only [ite_eq_left huv']
        calc τ * w v' = w v' * τ := by ring
          _ ≤ w v' * commonWeight G' w u v' :=
              mul_le_mul_of_nonneg_left (hcomm u v' huv') (hw v')
      · simp [huv']
  · intro C hCB
    exact crossMassBound_of_dirEdgeInj G G' w hw id (fun a b hab => hle hab)
      (fun _ _ _ _ _ _ h1 h2 => ⟨h1, h2⟩) hCB

end AEKS
end

/-! ### Upstream module `Erdos620/AEKSInfo.lean` -/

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
# Information-Theoretic Inequalities and Finite Shared Rejection Sampling

This module provides a self-contained, measure-theory-free toolkit for finite probability
distributions used in the AEKS-style proof for Erdős Problem 620:
1. Probability vectors `IsProbVec`, total variation distance `tvDist`, KL divergence `klDiv`,
   and weighted entropy `weightedEntropy` over finite types.
2. Elementary properties of `tvDist` (nonnegativity, symmetry, triangle inequality, `min`/`max`
   identities), nonnegativity of `klDiv`, and the Pinsker–Hellinger bound
   `tvDist a b ≤ Real.sqrt (klDiv a b)`.
3. Weighted entropy bounds: lower bound under a uniform density upper bound, support-weight
   upper bound, conditioning split bound on a subset $D$ and its complement, and the mixture
   entropy increment identity.
4. Finite-support shared rejection sampling (`exists_shared_rejection_law`), constructed by exact
   finite-horizon recursion over an adaptive partition of $[0, 1]$ without invoking `MeasureTheory`.
-/

namespace AEKS

/-! ### Part 1: Finite Probability Vectors, Total Variation, KL Divergence, Weighted Entropy -/

/-- A nonnegative real-valued function on a finite type whose entries sum to `1`. -/
def IsProbVec {α : Type*} [Fintype α] (a : α → ℝ) : Prop :=
  (∀ y, 0 ≤ a y) ∧ ∑ y, a y = 1

/-- Total variation distance between two real-valued functions on a finite type. -/
noncomputable def tvDist {α : Type*} [Fintype α] (a b : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ y, |a y - b y|

/-- Relative entropy (KL divergence) `∑ y, a y * Real.log (a y / b y)` on a finite type. -/
noncomputable def klDiv {α : Type*} [Fintype α] (a b : α → ℝ) : ℝ :=
  ∑ y, a y * Real.log (a y / b y)

/-- Weighted entropy `∑ y, a y * Real.log (w y / a y)` on a finite type. -/
noncomputable def weightedEntropy {α : Type*} [Fintype α] (w a : α → ℝ) : ℝ :=
  ∑ y, a y * Real.log (w y / a y)

private lemma isProbVec_le_one {α : Type*} [Fintype α] {a : α → ℝ}
    (ha : IsProbVec a) (y : α) : a y ≤ 1 := by
  rw [← ha.2]
  exact Finset.single_le_sum (fun x _ => ha.1 x) (Finset.mem_univ y)

private lemma isProbVec_exists_pos {α : Type*} [Fintype α] {a : α → ℝ}
    (ha : IsProbVec a) : ∃ y, 0 < a y := by
  by_contra h
  push Not at h
  have hzero : ∀ y, a y = 0 := fun y => le_antisymm (h y) (ha.1 y)
  have hsum : ∑ y, a y = 0 := Finset.sum_eq_zero fun y _ => hzero y
  linarith [ha.2]

theorem tvDist_nonneg {α : Type*} [Fintype α] (a b : α → ℝ) : 0 ≤ tvDist a b :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem tvDist_comm {α : Type*} [Fintype α] (a b : α → ℝ) : tvDist a b = tvDist b a := by
  simp only [tvDist]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _

theorem tvDist_triangle {α : Type*} [Fintype α] (a b c : α → ℝ) :
    tvDist a c ≤ tvDist a b + tvDist b c := by
  unfold tvDist
  rw [← mul_add, ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun y _ => abs_sub_le (a y) (b y) (c y)) (by positivity)

theorem tvDist_le_one {α : Type*} [Fintype α] {a b : α → ℝ}
    (ha : IsProbVec a) (hb : IsProbVec b) : tvDist a b ≤ 1 := by
  unfold tvDist
  have hsum : ∑ y, |a y - b y| ≤ 2 := by
    calc ∑ y, |a y - b y|
        ≤ ∑ y, (a y + b y) := by
          refine Finset.sum_le_sum fun y _ => ?_
          have h1 : |a y - b y| ≤ |a y| + |b y| := abs_sub _ _
          rwa [abs_of_nonneg (ha.1 y), abs_of_nonneg (hb.1 y)] at h1
      _ = (∑ y, a y) + ∑ y, b y := Finset.sum_add_distrib
      _ = 2 := by rw [ha.2, hb.2]; norm_num
  linarith

theorem sum_min_eq_one_sub_tvDist {α : Type*} [Fintype α] {a b : α → ℝ}
    (ha : IsProbVec a) (hb : IsProbVec b) :
    (∑ y, min (a y) (b y)) = 1 - tvDist a b := by
  have hpt : ∀ y, min (a y) (b y) = (1 / 2 : ℝ) * (a y + b y - |a y - b y|) := fun y => by
    rcases le_total (a y) (b y) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  calc ∑ y, min (a y) (b y)
      = ∑ y, (1 / 2 : ℝ) * (a y + b y - |a y - b y|) := Finset.sum_congr rfl fun y _ => hpt y
    _ = (1 / 2 : ℝ) * ∑ y, (a y + b y - |a y - b y|) := (Finset.mul_sum ..).symm
    _ = (1 / 2 : ℝ) * ((∑ y, a y) + (∑ y, b y) - ∑ y, |a y - b y|) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ = 1 - tvDist a b := by
        rw [ha.2, hb.2, tvDist]
        ring

theorem sum_max_eq_one_add_tvDist {α : Type*} [Fintype α] {a b : α → ℝ}
    (ha : IsProbVec a) (hb : IsProbVec b) :
    (∑ y, max (a y) (b y)) = 1 + tvDist a b := by
  have hpt : ∀ y, max (a y) (b y) = (1 / 2 : ℝ) * (a y + b y + |a y - b y|) := fun y => by
    rcases le_total (a y) (b y) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  calc ∑ y, max (a y) (b y)
      = ∑ y, (1 / 2 : ℝ) * (a y + b y + |a y - b y|) := Finset.sum_congr rfl fun y _ => hpt y
    _ = (1 / 2 : ℝ) * ∑ y, (a y + b y + |a y - b y|) := (Finset.mul_sum ..).symm
    _ = (1 / 2 : ℝ) * ((∑ y, a y) + (∑ y, b y) + ∑ y, |a y - b y|) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = 1 + tvDist a b := by
        rw [ha.2, hb.2, tvDist]
        ring

theorem klDiv_nonneg {α : Type*} [Fintype α] {a b : α → ℝ}
    (ha : IsProbVec a) (hb : IsProbVec b) (hab : ∀ y, 0 < a y → 0 < b y) :
    0 ≤ klDiv a b := by
  have hpt : ∀ y, a y - b y ≤ a y * Real.log (a y / b y) := fun y => by
    rcases (ha.1 y).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, zero_sub]
      linarith [hb.1 y]
    · have hbpos : 0 < b y := hab y hpos
      have hlog : Real.log (b y / a y) ≤ b y / a y - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hbpos hpos)
      have hneg : Real.log (b y / a y) = -Real.log (a y / b y) := by
        rw [Real.log_div hbpos.ne' hpos.ne', Real.log_div hpos.ne' hbpos.ne']
        ring
      have hmul : a y * Real.log (b y / a y) ≤ a y * (b y / a y - 1) :=
        mul_le_mul_of_nonneg_left hlog hpos.le
      have hrhs : a y * (b y / a y - 1) = b y - a y := by
        field_simp
      rw [hneg] at hmul
      linarith
  have hsum : ∑ y, (a y - b y) ≤ klDiv a b := Finset.sum_le_sum fun y _ => hpt y
  rw [Finset.sum_sub_distrib, ha.2, hb.2, sub_self] at hsum
  exact hsum

theorem tvDist_le_sqrt_klDiv {α : Type*} [Fintype α] {a b : α → ℝ}
    (ha : IsProbVec a) (hb : IsProbVec b) (hab : ∀ y, 0 < a y → 0 < b y) :
    tvDist a b ≤ Real.sqrt (klDiv a b) := by
  have hpt : ∀ y, 2 * a y - 2 * Real.sqrt (a y * b y) ≤ a y * Real.log (a y / b y) := fun y => by
    rcases (ha.1 y).eq_or_lt with h0 | hpos
    · rw [← h0]
      simp
    · have hbpos : 0 < b y := hab y hpos
      have hratio : 0 < b y / a y := div_pos hbpos hpos
      have hsqrt_pos : 0 < Real.sqrt (b y / a y) := Real.sqrt_pos.mpr hratio
      have hlog : Real.log (Real.sqrt (b y / a y)) ≤ Real.sqrt (b y / a y) - 1 :=
        Real.log_le_sub_one_of_pos hsqrt_pos
      have h2log : 2 * Real.log (Real.sqrt (b y / a y)) = -Real.log (a y / b y) := by
        rw [Real.log_sqrt hratio.le, Real.log_div hbpos.ne' hpos.ne',
          Real.log_div hpos.ne' hbpos.ne']
        ring
      have hmul :
          a y * (2 * Real.log (Real.sqrt (b y / a y))) ≤
            a y * (2 * (Real.sqrt (b y / a y) - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hpos.le
      have hsqrt_mul : a y * Real.sqrt (b y / a y) = Real.sqrt (a y * b y) := by
        rw [Real.sqrt_div hbpos.le, ← mul_div_assoc]
        have ha_sq : a y = Real.sqrt (a y) * Real.sqrt (a y) := (Real.mul_self_sqrt hpos.le).symm
        have hsq_pos : Real.sqrt (a y) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        calc a y * Real.sqrt (b y) / Real.sqrt (a y)
            = (Real.sqrt (a y) * Real.sqrt (a y)) * Real.sqrt (b y) / Real.sqrt (a y) := by
                rw [← ha_sq]
          _ = Real.sqrt (a y) * Real.sqrt (b y) := by field_simp
          _ = Real.sqrt (a y * b y) := (Real.sqrt_mul hpos.le (b y)).symm
      rw [h2log] at hmul
      have hrhs : a y * (2 * (Real.sqrt (b y / a y) - 1)) =
          2 * Real.sqrt (a y * b y) - 2 * a y := by
        have : a y * (2 * (Real.sqrt (b y / a y) - 1)) =
            2 * (a y * Real.sqrt (b y / a y)) - 2 * a y := by ring
        rw [this, hsqrt_mul]
      linarith
  have hhell : ∑ y, (Real.sqrt (a y) - Real.sqrt (b y)) ^ 2 ≤ klDiv a b := by
    have hsum1 :
        ∑ y, (2 * a y - 2 * Real.sqrt (a y * b y)) ≤ klDiv a b :=
      Finset.sum_le_sum fun y _ => hpt y
    have hsum2 :
        ∑ y, (Real.sqrt (a y) - Real.sqrt (b y)) ^ 2 =
          ∑ y, (2 * a y - 2 * Real.sqrt (a y * b y)) := by
      have hexp : ∀ y, (Real.sqrt (a y) - Real.sqrt (b y)) ^ 2 =
          a y + b y - 2 * Real.sqrt (a y * b y) := fun y => by
        rw [sub_sq, Real.sq_sqrt (ha.1 y), Real.sq_sqrt (hb.1 y),
          mul_assoc, ← Real.sqrt_mul (ha.1 y) (b y)]
        ring
      calc ∑ y, (Real.sqrt (a y) - Real.sqrt (b y)) ^ 2
          = ∑ y, (a y + b y - 2 * Real.sqrt (a y * b y)) :=
              Finset.sum_congr rfl fun y _ => hexp y
        _ = (∑ y, a y) + (∑ y, b y) - 2 * ∑ y, Real.sqrt (a y * b y) := by
              rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = 2 * (∑ y, a y) - 2 * ∑ y, Real.sqrt (a y * b y) := by rw [ha.2, hb.2]; ring
        _ = ∑ y, (2 * a y - 2 * Real.sqrt (a y * b y)) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith
  have hplus : ∑ y, (Real.sqrt (a y) + Real.sqrt (b y)) ^ 2 ≤ 4 := by
    have hpt_plus : ∀ y, (Real.sqrt (a y) + Real.sqrt (b y)) ^ 2 ≤ 2 * (a y + b y) := fun y => by
      have hsq : 0 ≤ (Real.sqrt (a y) - Real.sqrt (b y)) ^ 2 := sq_nonneg _
      have h1 : Real.sqrt (a y) ^ 2 = a y := Real.sq_sqrt (ha.1 y)
      have h2 : Real.sqrt (b y) ^ 2 = b y := Real.sq_sqrt (hb.1 y)
      nlinarith
    calc ∑ y, (Real.sqrt (a y) + Real.sqrt (b y)) ^ 2
        ≤ ∑ y, 2 * (a y + b y) := Finset.sum_le_sum fun y _ => hpt_plus y
      _ = 2 * ((∑ y, a y) + ∑ y, b y) := by rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = 4 := by rw [ha.2, hb.2]; norm_num
  have habs_eq : ∀ y, |a y - b y| =
      |Real.sqrt (a y) - Real.sqrt (b y)| * (Real.sqrt (a y) + Real.sqrt (b y)) := fun y => by
    have hdiff : a y - b y =
        (Real.sqrt (a y) - Real.sqrt (b y)) * (Real.sqrt (a y) + Real.sqrt (b y)) := by
      have hsq := sq_sub_sq (Real.sqrt (a y)) (Real.sqrt (b y))
      rw [Real.sq_sqrt (ha.1 y), Real.sq_sqrt (hb.1 y)] at hsq
      linarith
    rw [hdiff, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have hcs :
      (∑ y, |a y - b y|) ^ 2 ≤
        (∑ y, (Real.sqrt (a y) - Real.sqrt (b y)) ^ 2) *
          (∑ y, (Real.sqrt (a y) + Real.sqrt (b y)) ^ 2) := by
    have hrewrite :
        ∑ y, |a y - b y| =
          ∑ y, |Real.sqrt (a y) - Real.sqrt (b y)| * (Real.sqrt (a y) + Real.sqrt (b y)) :=
      Finset.sum_congr rfl fun y _ => habs_eq y
    rw [hrewrite]
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun y => |Real.sqrt (a y) - Real.sqrt (b y)|)
      (fun y => Real.sqrt (a y) + Real.sqrt (b y))
    simpa only [sq_abs] using h
  have hhell_nonneg : 0 ≤ ∑ y, (Real.sqrt (a y) - Real.sqrt (b y)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq_le : (tvDist a b) ^ 2 ≤ klDiv a b := by
    have h4 : (∑ y, |a y - b y|) ^ 2 ≤ klDiv a b * 4 := by
      calc (∑ y, |a y - b y|) ^ 2
          ≤ (∑ y, (Real.sqrt (a y) - Real.sqrt (b y)) ^ 2) *
              (∑ y, (Real.sqrt (a y) + Real.sqrt (b y)) ^ 2) := hcs
        _ ≤ (∑ y, (Real.sqrt (a y) - Real.sqrt (b y)) ^ 2) * 4 :=
              mul_le_mul_of_nonneg_left hplus hhell_nonneg
        _ ≤ klDiv a b * 4 := mul_le_mul_of_nonneg_right hhell (by positivity)
    unfold tvDist
    nlinarith
  exact Real.le_sqrt_of_sq_le hsq_le

theorem weightedEntropy_ge_neg_log {α : Type*} [Fintype α] {w a : α → ℝ} {x : ℝ}
    (ha : IsProbVec a) (_hw : ∀ y, 0 < w y) (hx : 0 < x) (hax : ∀ y, a y ≤ x * w y) :
    -Real.log x ≤ weightedEntropy w a := by
  have hpt : ∀ y, a y * (-Real.log x) ≤ a y * Real.log (w y / a y) := fun y => by
    rcases (ha.1 y).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · have hinv : x⁻¹ ≤ w y / a y := by
        rw [inv_eq_one_div, div_le_div_iff₀ hx hpos]
        linarith [hax y]
      have hlog : -Real.log x ≤ Real.log (w y / a y) := by
        rw [← Real.log_inv]
        exact Real.log_le_log (inv_pos.mpr hx) hinv
      exact mul_le_mul_of_nonneg_left hlog hpos.le
  calc -Real.log x
      = (∑ y, a y) * (-Real.log x) := by rw [ha.2, one_mul]
    _ = ∑ y, a y * (-Real.log x) := Finset.sum_mul ..
    _ ≤ ∑ y, a y * Real.log (w y / a y) := Finset.sum_le_sum fun y _ => hpt y
    _ = weightedEntropy w a := rfl

private lemma sum_weightedEntropy_le_sub {α : Type*} {w a : α → ℝ} {S : Finset α} {M : ℝ}
    (ha_nonneg : ∀ y ∈ S, 0 ≤ a y) (hw : ∀ y ∈ S, 0 < w y)
    (hM : 0 < M) (hW : ∑ y ∈ S, w y ≤ M) :
    ∑ y ∈ S, a y * Real.log (w y / a y) ≤
      (∑ y ∈ S, a y) * Real.log M - (∑ y ∈ S, a y) * Real.log (∑ y ∈ S, a y) := by
  set p := ∑ y ∈ S, a y
  have hp_nonneg : 0 ≤ p := Finset.sum_nonneg ha_nonneg
  rcases hp_nonneg.eq_or_lt with hp0 | hp_pos
  · have hzero : ∀ y ∈ S, a y = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg ha_nonneg).mp hp0.symm
    have hlhs : ∑ y ∈ S, a y * Real.log (w y / a y) = 0 :=
      Finset.sum_eq_zero fun y hy => by rw [hzero y hy, zero_mul]
    rw [hlhs, ← hp0]
    simp
  · have hpt : ∀ y ∈ S,
        a y * Real.log (w y / a y) - a y * (Real.log M - Real.log p) ≤
          (p / M) * w y - a y := fun y hy => by
      rcases (ha_nonneg y hy).eq_or_lt with h0 | hpos
      · rw [← h0]
        simp only [zero_mul, sub_self, sub_zero]
        exact mul_nonneg (div_nonneg hp_pos.le hM.le) (hw y hy).le
      · have harg : 0 < (p * w y) / (M * a y) :=
          div_pos (mul_pos hp_pos (hw y hy)) (mul_pos hM hpos)
        have hlog : Real.log ((p * w y) / (M * a y)) ≤ (p * w y) / (M * a y) - 1 :=
          Real.log_le_sub_one_of_pos harg
        have hlog_eq :
            Real.log ((p * w y) / (M * a y)) =
              Real.log (w y / a y) - (Real.log M - Real.log p) := by
          rw [Real.log_div (mul_pos hp_pos (hw y hy)).ne' (mul_pos hM hpos).ne',
            Real.log_mul hp_pos.ne' (hw y hy).ne',
            Real.log_mul hM.ne' hpos.ne',
            Real.log_div (hw y hy).ne' hpos.ne']
          ring
        have hmul :
            a y * Real.log ((p * w y) / (M * a y)) ≤
              a y * ((p * w y) / (M * a y) - 1) :=
          mul_le_mul_of_nonneg_left hlog hpos.le
        have hrhs : a y * ((p * w y) / (M * a y) - 1) = (p / M) * w y - a y := by
          field_simp
        rw [hlog_eq, mul_sub] at hmul
        linarith
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    have hbound : (p / M) * (∑ y ∈ S, w y) ≤ p := by
      calc (p / M) * (∑ y ∈ S, w y)
          ≤ (p / M) * M := mul_le_mul_of_nonneg_left hW (div_nonneg hp_pos.le hM.le)
        _ = p := div_mul_cancel₀ p hM.ne'
    linarith

theorem weightedEntropy_le_log_weight {α : Type*} [Fintype α] {w a : α → ℝ} {D : Finset α}
    (ha : IsProbVec a) (hw : ∀ y, 0 < w y) (hsupp : ∀ y, 0 < a y → y ∈ D) :
    0 < ∑ y ∈ D, w y ∧ weightedEntropy w a ≤ Real.log (∑ y ∈ D, w y) := by
  obtain ⟨y₀, hy₀⟩ := isProbVec_exists_pos ha
  have hM : 0 < ∑ y ∈ D, w y :=
    lt_of_lt_of_le (hw y₀) (Finset.single_le_sum (fun y _ => (hw y).le) (hsupp y₀ hy₀))
  refine ⟨hM, ?_⟩
  have hzero_out : ∀ y, y ∉ D → a y = 0 := fun y hy => by
    rcases (ha.1 y).eq_or_lt with h0 | hpos
    · exact h0.symm
    · exact (hy (hsupp y hpos)).elim
  have hsum_a : ∑ y ∈ D, a y = 1 := by
    rw [← ha.2]
    exact Finset.sum_subset (Finset.subset_univ D) fun y _ hy => hzero_out y hy
  have hent_eq : weightedEntropy w a = ∑ y ∈ D, a y * Real.log (w y / a y) := by
    unfold weightedEntropy
    symm
    exact Finset.sum_subset (Finset.subset_univ D) fun y _ hy => by
      rw [hzero_out y hy, zero_mul]
  rw [hent_eq]
  have h := sum_weightedEntropy_le_sub (S := D) (M := ∑ y ∈ D, w y)
    (fun y _ => ha.1 y) (fun y _ => hw y) hM le_rfl
  rw [hsum_a, one_mul, Real.log_one, mul_zero, sub_zero] at h
  exact h

private lemma binary_entropy_le_log_two {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    -(1 - δ) * Real.log (1 - δ) - δ * Real.log δ ≤ Real.log 2 := by
  have hlog2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rcases h0.eq_or_lt with rfl | hδ0
  · simp [hlog2_nonneg]
  rcases h1.eq_or_lt with rfl | hδ1
  · simp [hlog2_nonneg]
  have h1δ : 0 < 1 - δ := by linarith
  have hA : Real.log (1 / (2 * (1 - δ))) ≤ 1 / (2 * (1 - δ)) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hB : Real.log (1 / (2 * δ)) ≤ 1 / (2 * δ) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hA_eq : Real.log (1 / (2 * (1 - δ))) = -Real.log 2 - Real.log (1 - δ) := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) h1δ.ne']
    ring
  have hB_eq : Real.log (1 / (2 * δ)) = -Real.log 2 - Real.log δ := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hδ0.ne']
    ring
  have hAmul : (1 - δ) * (-Real.log 2 - Real.log (1 - δ)) ≤ 1 / 2 - (1 - δ) := by
    have := mul_le_mul_of_nonneg_left (hA_eq ▸ hA) h1δ.le
    have hrhs : (1 - δ) * (1 / (2 * (1 - δ)) - 1) = 1 / 2 - (1 - δ) := by
      field_simp
    linarith
  have hBmul : δ * (-Real.log 2 - Real.log δ) ≤ 1 / 2 - δ := by
    have := mul_le_mul_of_nonneg_left (hB_eq ▸ hB) hδ0.le
    have hrhs : δ * (1 / (2 * δ) - 1) = 1 / 2 - δ := by
      field_simp
    linarith
  linarith

theorem weightedEntropy_split_le {α : Type*} [Fintype α] [DecidableEq α]
    {w a : α → ℝ} {D : Finset α} {mD mAll : ℝ}
    (ha : IsProbVec a) (hw : ∀ y, 0 < w y)
    (hmD : 0 < mD) (hmAll : 0 < mAll)
    (hWD : ∑ y ∈ D, w y ≤ mD) (hWAll : ∑ y : α, w y ≤ mAll) :
    weightedEntropy w a ≤
      Real.log 2 + (1 - ∑ y ∈ Dᶜ, a y) * Real.log mD + (∑ y ∈ Dᶜ, a y) * Real.log mAll := by
  set δ := ∑ y ∈ Dᶜ, a y
  have hsplit_a : (∑ y ∈ D, a y) + δ = 1 := by
    rw [Finset.sum_add_sum_compl D a, ha.2]
  have hD_a : ∑ y ∈ D, a y = 1 - δ := by linarith
  have hδ0 : 0 ≤ δ := Finset.sum_nonneg fun y _ => ha.1 y
  have hδ1 : δ ≤ 1 := by
    have : 0 ≤ ∑ y ∈ D, a y := Finset.sum_nonneg fun y _ => ha.1 y
    linarith
  have hW_compl : ∑ y ∈ Dᶜ, w y ≤ mAll :=
    (Finset.sum_le_univ_sum_of_nonneg fun y => (hw y).le).trans hWAll
  have h1 := sum_weightedEntropy_le_sub (S := D) (M := mD)
    (fun y _ => ha.1 y) (fun y _ => hw y) hmD hWD
  have h2 := sum_weightedEntropy_le_sub (S := Dᶜ) (M := mAll)
    (fun y _ => ha.1 y) (fun y _ => hw y) hmAll hW_compl
  have hbin := binary_entropy_le_log_two hδ0 hδ1
  have hsplit_ent :
      weightedEntropy w a =
        (∑ y ∈ D, a y * Real.log (w y / a y)) + ∑ y ∈ Dᶜ, a y * Real.log (w y / a y) := by
    unfold weightedEntropy
    exact (Finset.sum_add_sum_compl D (fun y => a y * Real.log (w y / a y))).symm
  rw [hD_a] at h1
  linarith

theorem mixture_pos_of_pos {α β : Type*} [Fintype α] [Fintype β]
    {q : β → ℝ} {p : β → α → ℝ} {m : α → ℝ}
    (hq : IsProbVec q) (hp : ∀ z, IsProbVec (p z)) (hm : ∀ y, m y = ∑ z, q z * p z y)
    {z : β} {y : α} (hqz : 0 < q z) (hpzy : 0 < p z y) :
    0 < m y := by
  rw [hm y]
  exact lt_of_lt_of_le (mul_pos hqz hpzy)
    (Finset.single_le_sum (fun z' _ => mul_nonneg (hq.1 z') ((hp z').1 y)) (Finset.mem_univ z))

theorem weightedEntropy_mixture_sub {α β : Type*} [Fintype α] [Fintype β]
    {w : α → ℝ} {q : β → ℝ} {p : β → α → ℝ} {m : α → ℝ}
    (hq : IsProbVec q) (hp : ∀ z, IsProbVec (p z)) (hw : ∀ y, 0 < w y)
    (hm : ∀ y, m y = ∑ z, q z * p z y) :
    (∑ z, q z * klDiv (p z) m) = weightedEntropy w m - ∑ z, q z * weightedEntropy w (p z) := by
  have hpt : ∀ z y,
      q z * (p z y * Real.log (p z y / m y)) + q z * (p z y * Real.log (w y / p z y)) =
        q z * p z y * Real.log (w y / m y) := fun z y => by
    rcases (hq.1 z).eq_or_lt with hq0 | hqpos
    · rw [← hq0]; simp
    rcases ((hp z).1 y).eq_or_lt with hp0 | hppos
    · rw [← hp0]; simp
    have hmpos : 0 < m y := mixture_pos_of_pos hq hp hm hqpos hppos
    have hlog : Real.log (p z y / m y) + Real.log (w y / p z y) = Real.log (w y / m y) := by
      rw [← Real.log_mul (div_pos hppos hmpos).ne' (div_pos (hw y) hppos).ne']
      congr 1
      field_simp
    calc q z * (p z y * Real.log (p z y / m y)) + q z * (p z y * Real.log (w y / p z y))
        = q z * p z y * (Real.log (p z y / m y) + Real.log (w y / p z y)) := by ring
      _ = q z * p z y * Real.log (w y / m y) := by rw [hlog]
  have hadd :
      (∑ z, q z * klDiv (p z) m) + (∑ z, q z * weightedEntropy w (p z)) =
        weightedEntropy w m := by
    calc (∑ z, q z * klDiv (p z) m) + (∑ z, q z * weightedEntropy w (p z))
        = ∑ z, (q z * klDiv (p z) m + q z * weightedEntropy w (p z)) :=
            Finset.sum_add_distrib.symm
      _ = ∑ z, ∑ y,
            (q z * (p z y * Real.log (p z y / m y)) +
              q z * (p z y * Real.log (w y / p z y))) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            unfold klDiv weightedEntropy
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_add_distrib]
      _ = ∑ z, ∑ y, q z * p z y * Real.log (w y / m y) :=
            Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => hpt z y
      _ = ∑ y, ∑ z, q z * p z y * Real.log (w y / m y) := Finset.sum_comm
      _ = ∑ y, (∑ z, q z * p z y) * Real.log (w y / m y) :=
            Finset.sum_congr rfl fun y _ => (Finset.sum_mul ..).symm
      _ = weightedEntropy w m := by
            unfold weightedEntropy
            exact Finset.sum_congr rfl fun y _ => by rw [← hm y]
  linarith

/-! ### Part 2: Finite-Support Shared Rejection Sampling (Zero MeasureTheory) -/

/-- One-step rejection update: every index `i` that accepts `(y, k)` adopts `y`, and all others
keep their recursive value `g i`. -/
private def stepUpdate {I J : Type*} {K : ℕ}
    (acc : I → J → Fin K → Bool) (y : J) (k : Fin K) (g : I → J) : I → J :=
  fun i => if acc i y k then y else g i

/-- Exact `T`-step finite-horizon shared rejection law on `I → J`. -/
private noncomputable def rejLaw {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {K : ℕ}
    (p : I → J → ℝ) (Δ : Fin K → ℝ) (acc : I → J → Fin K → Bool) : ℕ → (I → J) → ℝ
  | 0, f => ∏ i, p i (f i)
  | T + 1, f =>
      ∑ y : J, ∑ k : Fin K, (Δ k / (Fintype.card J : ℝ)) *
        ∑ g : I → J, if stepUpdate acc y k g = f then rejLaw p Δ acc T g else 0

private lemma sum_rejLaw_succ_mul {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {K : ℕ}
    (p : I → J → ℝ) (Δ : Fin K → ℝ) (acc : I → J → Fin K → Bool)
    (T : ℕ) (φ : (I → J) → ℝ) :
    ∑ f : I → J, rejLaw p Δ acc (T + 1) f * φ f =
      ∑ y : J, ∑ k : Fin K, (Δ k / (Fintype.card J : ℝ)) *
        ∑ g : I → J, rejLaw p Δ acc T g * φ (stepUpdate acc y k g) := by
  calc ∑ f : I → J, rejLaw p Δ acc (T + 1) f * φ f
      = ∑ f : I → J, ∑ y : J, ∑ k : Fin K, (Δ k / (Fintype.card J : ℝ)) *
          ∑ g : I → J,
            (if stepUpdate acc y k g = f then rejLaw p Δ acc T g * φ f else 0) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          simp only [rejLaw, Finset.sum_mul, mul_assoc]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => ?_
          congr 1
          refine Finset.sum_congr rfl fun g _ => ?_
          split_ifs <;> ring
    _ = ∑ y : J, ∑ f : I → J, ∑ k : Fin K, (Δ k / (Fintype.card J : ℝ)) *
          ∑ g : I → J,
            (if stepUpdate acc y k g = f then rejLaw p Δ acc T g * φ f else 0) :=
          Finset.sum_comm
    _ = ∑ y : J, ∑ k : Fin K, ∑ f : I → J, (Δ k / (Fintype.card J : ℝ)) *
          ∑ g : I → J,
            (if stepUpdate acc y k g = f then rejLaw p Δ acc T g * φ f else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ y : J, ∑ k : Fin K, (Δ k / (Fintype.card J : ℝ)) *
          ∑ f : I → J, ∑ g : I → J,
            (if stepUpdate acc y k g = f then rejLaw p Δ acc T g * φ f else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
    _ = ∑ y : J, ∑ k : Fin K, (Δ k / (Fintype.card J : ℝ)) *
          ∑ g : I → J, ∑ f : I → J,
            (if stepUpdate acc y k g = f then rejLaw p Δ acc T g * φ f else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_comm]
    _ = ∑ y : J, ∑ k : Fin K, (Δ k / (Fintype.card J : ℝ)) *
          ∑ g : I → J, rejLaw p Δ acc T g * φ (stepUpdate acc y k g) := by
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => ?_
          congr 1
          refine Finset.sum_congr rfl fun g _ => ?_
          simp

private lemma rejLaw_isProbVec {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Nonempty J] {K : ℕ}
    {p : I → J → ℝ} (hp : ∀ i, IsProbVec (p i))
    {Δ : Fin K → ℝ} (hΔ_nonneg : ∀ k, 0 ≤ Δ k) (hΔ_sum : ∑ k : Fin K, Δ k = 1)
    (acc : I → J → Fin K → Bool) (T : ℕ) :
    IsProbVec (rejLaw p Δ acc T) := by
  have hm : (0 : ℝ) < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  induction T with
  | zero =>
    refine ⟨fun f => Finset.prod_nonneg fun i _ => (hp i).1 (f i), ?_⟩
    change ∑ f : I → J, ∏ i : I, p i (f i) = 1
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => (hp i).2
  | succ T ih =>
    refine ⟨fun f => ?_, ?_⟩
    · refine Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun k _ =>
        mul_nonneg (div_nonneg (hΔ_nonneg k) hm.le)
          (Finset.sum_nonneg fun g _ => ?_)
      split_ifs
      · exact ih.1 g
      · exact le_rfl
    · have h := sum_rejLaw_succ_mul p Δ acc T (fun _ => (1 : ℝ))
      simp only [mul_one] at h
      rw [h]
      simp only [ih.2, mul_one]
      have hinner : ∑ k : Fin K, Δ k / (Fintype.card J : ℝ) = 1 / (Fintype.card J : ℝ) := by
        rw [← Finset.sum_div, hΔ_sum]
      simp only [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp

private lemma rejLaw_marginal {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Nonempty J] {K : ℕ}
    {p : I → J → ℝ} (hp : ∀ i, IsProbVec (p i))
    {Δ : Fin K → ℝ} (hΔ_nonneg : ∀ k, 0 ≤ Δ k) (hΔ_sum : ∑ k : Fin K, Δ k = 1)
    {acc : I → J → Fin K → Bool}
    (hacc : ∀ i y, (∑ k : Fin K, if acc i y k then Δ k else 0) = p i y)
    (T : ℕ) (i : I) (z : J) :
    (∑ f : I → J, if f i = z then rejLaw p Δ acc T f else 0) = p i z := by
  have hm : (0 : ℝ) < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  induction T with
  | zero =>
    have hrewrite :
        ∀ f : I → J,
          (if f i = z then rejLaw p Δ acc 0 f else 0) =
            ∏ j : I, (if j = i then (if f j = z then p j (f j) else 0) else p j (f j)) := by
      intro f
      by_cases hfz : f i = z
      · rw [ite_eq_left hfz]
        change ∏ j, p j (f j) = _
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hji : j = i
        · subst hji; simp [hfz]
        · simp [hji]
      · rw [ite_eq_right hfz]
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hfz])
    calc ∑ f : I → J, (if f i = z then rejLaw p Δ acc 0 f else 0)
        = ∑ f : I → J,
            ∏ j : I, (if j = i then (if f j = z then p j (f j) else 0) else p j (f j)) :=
            Finset.sum_congr rfl fun f _ => hrewrite f
      _ = ∏ j : I, ∑ y : J,
            (if j = i then (if y = z then p j y else 0) else p j y) :=
            (Fintype.prod_sum (fun j y =>
              if j = i then (if y = z then p j y else 0) else p j y)).symm
      _ = ∏ j : I, (if j = i then p i z else 1) := by
            refine Finset.prod_congr rfl fun j _ => ?_
            by_cases hji : j = i
            · subst hji; simp
            · simp [hji, (hp j).2]
      _ = p i z := by simp
  | succ T ih =>
    have hprob := rejLaw_isProbVec hp hΔ_nonneg hΔ_sum acc T
    have hstep := sum_rejLaw_succ_mul p Δ acc T (fun f => if f i = z then (1 : ℝ) else 0)
    have hlhs :
        (∑ f : I → J, if f i = z then rejLaw p Δ acc (T + 1) f else 0) =
          ∑ f : I → J, rejLaw p Δ acc (T + 1) f * (if f i = z then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
    rw [hlhs, hstep]
    have hinner : ∀ (y : J) (k : Fin K),
        (∑ g : I → J,
          rejLaw p Δ acc T g * (if stepUpdate acc y k g i = z then (1 : ℝ) else 0)) =
        (if acc i y k then (if y = z then (1 : ℝ) else 0) else p i z) := fun y k => by
      unfold stepUpdate
      cases hacc_val : acc i y k
      · simp only [Bool.false_eq_true, ↓reduceIte]
        calc ∑ g : I → J, rejLaw p Δ acc T g * (if g i = z then (1 : ℝ) else 0)
            = ∑ g : I → J, if g i = z then rejLaw p Δ acc T g else 0 :=
                Finset.sum_congr rfl fun g _ => by split_ifs <;> ring
          _ = p i z := ih
      · simp only [↓reduceIte]
        rw [← Finset.sum_mul, hprob.2, one_mul]
    have hsum_eq :
        (∑ y : J, ∑ k : Fin K, (Δ k / (Fintype.card J : ℝ)) *
          ∑ g : I → J,
            rejLaw p Δ acc T g * (if stepUpdate acc y k g i = z then (1 : ℝ) else 0)) =
        (∑ y : J, ∑ k : Fin K,
          ((if acc i y k then (if y = z then Δ k / (Fintype.card J : ℝ) else 0) else 0) +
            (if acc i y k then 0 else Δ k / (Fintype.card J : ℝ) * p i z))) := by
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => ?_
      rw [hinner y k]
      cases acc i y k <;> split_ifs <;> ring
    rw [hsum_eq]
    have hsplit :
        (∑ y : J, ∑ k : Fin K,
          ((if acc i y k then (if y = z then Δ k / (Fintype.card J : ℝ) else 0) else 0) +
            (if acc i y k then 0 else Δ k / (Fintype.card J : ℝ) * p i z))) =
        (∑ y : J, ∑ k : Fin K,
          (if acc i y k then (if y = z then Δ k / (Fintype.card J : ℝ) else 0) else 0)) +
        (∑ y : J, ∑ k : Fin K,
          (if acc i y k then 0 else Δ k / (Fintype.card J : ℝ) * p i z)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_add_distrib
    rw [hsplit]
    have hpart1 :
        (∑ y : J, ∑ k : Fin K,
          (if acc i y k then (if y = z then Δ k / (Fintype.card J : ℝ) else 0) else 0)) =
          p i z / (Fintype.card J : ℝ) := by
      have hswap : ∀ y : J,
          (∑ k : Fin K,
            (if acc i y k then (if y = z then Δ k / (Fintype.card J : ℝ) else 0) else 0)) =
          (if y = z then (∑ k : Fin K, if acc i y k then Δ k else 0) / (Fintype.card J : ℝ)
            else 0) := fun y => by
        by_cases hyz : y = z
        · subst hyz
          simp only [↓reduceIte, Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> simp
        · simp [hyz]
      simp only [hswap, hacc, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hpart2 :
        (∑ y : J, ∑ k : Fin K,
          (if acc i y k then 0 else Δ k / (Fintype.card J : ℝ) * p i z)) =
          ((Fintype.card J : ℝ) - 1) / (Fintype.card J : ℝ) * p i z := by
      have hcomp : ∀ y : J,
          (∑ k : Fin K, if acc i y k then (0 : ℝ) else Δ k) = 1 - p i y := fun y => by
        have htot :
            (∑ k : Fin K, if acc i y k then Δ k else 0) +
              (∑ k : Fin K, if acc i y k then 0 else Δ k) = ∑ k : Fin K, Δ k := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> ring
        rw [hacc i y, hΔ_sum] at htot
        linarith
      have hrow : ∀ y : J,
          (∑ k : Fin K, (if acc i y k then 0 else Δ k / (Fintype.card J : ℝ) * p i z)) =
            (1 - p i y) / (Fintype.card J : ℝ) * p i z := fun y => by
        have hfact : ∀ k : Fin K,
            (if acc i y k then (0 : ℝ) else Δ k / (Fintype.card J : ℝ) * p i z) =
              (if acc i y k then (0 : ℝ) else Δ k) * (p i z / (Fintype.card J : ℝ)) := fun k => by
          split_ifs <;> ring
        calc ∑ k : Fin K, (if acc i y k then 0 else Δ k / (Fintype.card J : ℝ) * p i z)
            = ∑ k : Fin K, (if acc i y k then (0 : ℝ) else Δ k) *
                (p i z / (Fintype.card J : ℝ)) := Finset.sum_congr rfl fun k _ => hfact k
          _ = (∑ k : Fin K, if acc i y k then (0 : ℝ) else Δ k) *
                (p i z / (Fintype.card J : ℝ)) := (Finset.sum_mul ..).symm
          _ = (1 - p i y) / (Fintype.card J : ℝ) * p i z := by rw [hcomp y]; ring
      calc ∑ y : J, ∑ k : Fin K, (if acc i y k then 0 else Δ k / (Fintype.card J : ℝ) * p i z)
          = ∑ y : J, (1 - p i y) / (Fintype.card J : ℝ) * p i z :=
              Finset.sum_congr rfl fun y _ => hrow y
        _ = (∑ y : J, (1 - p i y)) / (Fintype.card J : ℝ) * p i z := by
              rw [← Finset.sum_mul, Finset.sum_div]
        _ = ((Fintype.card J : ℝ) - 1) / (Fintype.card J : ℝ) * p i z := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                mul_one, (hp i).2]
    rw [hpart1, hpart2]
    field_simp
    ring

private lemma rejLaw_disagree_step {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Nonempty J] {K : ℕ}
    {p : I → J → ℝ} (hp : ∀ i, IsProbVec (p i))
    {Δ : Fin K → ℝ} (hΔ_nonneg : ∀ k, 0 ≤ Δ k) (hΔ_sum : ∑ k : Fin K, Δ k = 1)
    {acc : I → J → Fin K → Bool}
    (hboth : ∀ i i' y, (∑ k : Fin K, if acc i y k && acc i' y k then Δ k else 0) =
      min (p i y) (p i' y))
    (heither : ∀ i i' y, (∑ k : Fin K, if acc i y k || acc i' y k then Δ k else 0) =
      max (p i y) (p i' y))
    (T : ℕ) (i i' : I) :
    (∑ f : I → J, if f i ≠ f i' then rejLaw p Δ acc (T + 1) f else 0) ≤
      2 * tvDist (p i) (p i') / (Fintype.card J : ℝ) +
        (1 - (1 + tvDist (p i) (p i')) / (Fintype.card J : ℝ)) *
          (∑ g : I → J, if g i ≠ g i' then rejLaw p Δ acc T g else 0) := by
  have hm : (0 : ℝ) < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hprob := rejLaw_isProbVec hp hΔ_nonneg hΔ_sum acc T
  set D := ∑ g : I → J, if g i ≠ g i' then rejLaw p Δ acc T g else 0
  have hstep := sum_rejLaw_succ_mul p Δ acc T (fun f => if f i ≠ f i' then (1 : ℝ) else 0)
  have hlhs :
      (∑ f : I → J, if f i ≠ f i' then rejLaw p Δ acc (T + 1) f else 0) =
        ∑ f : I → J, rejLaw p Δ acc (T + 1) f * (if f i ≠ f i' then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
  rw [hlhs, hstep]
  have hinner : ∀ (y : J) (k : Fin K),
      (∑ g : I → J,
        rejLaw p Δ acc T g * (if stepUpdate acc y k g i ≠ stepUpdate acc y k g i' then (1 : ℝ)
          else 0)) ≤
      (if acc i y k && acc i' y k then (0 : ℝ)
        else if acc i y k || acc i' y k then 1 else D) := fun y k => by
    unfold stepUpdate
    cases ha1 : acc i y k <;> cases ha2 : acc i' y k
    · simp only [Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      have : (∑ g : I → J, rejLaw p Δ acc T g * (if g i ≠ g i' then (1 : ℝ) else 0)) = D :=
        Finset.sum_congr rfl fun g _ => by split_ifs <;> ring
      exact le_of_eq this
    · simp only [Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      calc ∑ g : I → J, rejLaw p Δ acc T g * (if g i ≠ y then (1 : ℝ) else 0)
          ≤ ∑ g : I → J, rejLaw p Δ acc T g * 1 := by
              refine Finset.sum_le_sum fun g _ =>
                mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (hprob.1 g)
        _ = 1 := by simp [hprob.2]
    · simp only [Bool.and_false, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
      calc ∑ g : I → J, rejLaw p Δ acc T g * (if y ≠ g i' then (1 : ℝ) else 0)
          ≤ ∑ g : I → J, rejLaw p Δ acc T g * 1 := by
              refine Finset.sum_le_sum fun g _ =>
                mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (hprob.1 g)
        _ = 1 := by simp [hprob.2]
    · simp
  have hle :
      (∑ y : J, ∑ k : Fin K, (Δ k / (Fintype.card J : ℝ)) *
        ∑ g : I → J,
          rejLaw p Δ acc T g * (if stepUpdate acc y k g i ≠ stepUpdate acc y k g i' then (1 : ℝ)
            else 0)) ≤
      ∑ y : J, ∑ k : Fin K, (Δ k / (Fintype.card J : ℝ)) *
        (if acc i y k && acc i' y k then (0 : ℝ)
          else if acc i y k || acc i' y k then 1 else D) :=
    Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (hinner y k) (div_nonneg (hΔ_nonneg k) hm.le)
  have hrhs_eq :
      (∑ y : J, ∑ k : Fin K, (Δ k / (Fintype.card J : ℝ)) *
        (if acc i y k && acc i' y k then (0 : ℝ)
          else if acc i y k || acc i' y k then 1 else D)) =
      2 * tvDist (p i) (p i') / (Fintype.card J : ℝ) +
        (1 - (1 + tvDist (p i) (p i')) / (Fintype.card J : ℝ)) * D := by
    have hrow : ∀ y : J,
        (∑ k : Fin K, (Δ k / (Fintype.card J : ℝ)) *
          (if acc i y k && acc i' y k then (0 : ℝ)
            else if acc i y k || acc i' y k then 1 else D)) =
        (max (p i y) (p i' y) - min (p i y) (p i' y)) / (Fintype.card J : ℝ) +
          ((1 - max (p i y) (p i' y)) / (Fintype.card J : ℝ)) * D := fun y => by
      have hpt : ∀ k : Fin K,
          (Δ k / (Fintype.card J : ℝ)) *
            (if acc i y k && acc i' y k then (0 : ℝ)
              else if acc i y k || acc i' y k then 1 else D) =
          ((if acc i y k || acc i' y k then Δ k else 0) -
            (if acc i y k && acc i' y k then Δ k else 0)) / (Fintype.card J : ℝ) +
          ((Δ k - (if acc i y k || acc i' y k then Δ k else 0)) / (Fintype.card J : ℝ)) * D :=
        fun k => by
          cases acc i y k <;> cases acc i' y k <;> simp
      calc ∑ k : Fin K, (Δ k / (Fintype.card J : ℝ)) *
              (if acc i y k && acc i' y k then (0 : ℝ)
                else if acc i y k || acc i' y k then 1 else D)
          = (∑ k : Fin K, ((if acc i y k || acc i' y k then Δ k else 0) -
              (if acc i y k && acc i' y k then Δ k else 0)) / (Fintype.card J : ℝ)) +
            (∑ k : Fin K, ((Δ k - (if acc i y k || acc i' y k then Δ k else 0)) /
              (Fintype.card J : ℝ)) * D) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun k _ => hpt k
        _ = ((∑ k : Fin K, if acc i y k || acc i' y k then Δ k else 0) -
              (∑ k : Fin K, if acc i y k && acc i' y k then Δ k else 0)) / (Fintype.card J : ℝ) +
            (((∑ k : Fin K, Δ k) -
              (∑ k : Fin K, if acc i y k || acc i' y k then Δ k else 0)) /
                (Fintype.card J : ℝ)) * D := by
              rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_div,
                Finset.sum_sub_distrib, Finset.sum_sub_distrib]
        _ = (max (p i y) (p i' y) - min (p i y) (p i' y)) / (Fintype.card J : ℝ) +
            ((1 - max (p i y) (p i' y)) / (Fintype.card J : ℝ)) * D := by
              rw [heither i i' y, hboth i i' y, hΔ_sum]
    calc ∑ y : J, ∑ k : Fin K, (Δ k / (Fintype.card J : ℝ)) *
            (if acc i y k && acc i' y k then (0 : ℝ)
              else if acc i y k || acc i' y k then 1 else D)
        = (∑ y : J, (max (p i y) (p i' y) - min (p i y) (p i' y)) / (Fintype.card J : ℝ)) +
          (∑ y : J, ((1 - max (p i y) (p i' y)) / (Fintype.card J : ℝ)) * D) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun y _ => hrow y
      _ = ((∑ y : J, max (p i y) (p i' y)) - (∑ y : J, min (p i y) (p i' y))) /
            (Fintype.card J : ℝ) +
          (((∑ _y : J, (1 : ℝ)) - (∑ y : J, max (p i y) (p i' y))) / (Fintype.card J : ℝ)) * D := by
            rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_div,
              Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      _ = 2 * tvDist (p i) (p i') / (Fintype.card J : ℝ) +
          (1 - (1 + tvDist (p i) (p i')) / (Fintype.card J : ℝ)) * D := by
            rw [sum_max_eq_one_add_tvDist (hp i) (hp i'),
              sum_min_eq_one_sub_tvDist (hp i) (hp i'),
              Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
            field_simp
            ring
  exact hle.trans_eq hrhs_eq

private lemma rejLaw_disagree_le {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Nonempty J] {K : ℕ}
    {p : I → J → ℝ} (hp : ∀ i, IsProbVec (p i))
    {Δ : Fin K → ℝ} (hΔ_nonneg : ∀ k, 0 ≤ Δ k) (hΔ_sum : ∑ k : Fin K, Δ k = 1)
    {acc : I → J → Fin K → Bool}
    (hboth : ∀ i i' y, (∑ k : Fin K, if acc i y k && acc i' y k then Δ k else 0) =
      min (p i y) (p i' y))
    (heither : ∀ i i' y, (∑ k : Fin K, if acc i y k || acc i' y k then Δ k else 0) =
      max (p i y) (p i' y))
    (T : ℕ) (i i' : I) :
    (∑ f : I → J, if f i ≠ f i' then rejLaw p Δ acc T f else 0) ≤
      2 * tvDist (p i) (p i') / (1 + tvDist (p i) (p i')) +
        (1 - 1 / (Fintype.card J : ℝ)) ^ T := by
  set m : ℝ := (Fintype.card J : ℝ)
  set d : ℝ := tvDist (p i) (p i')
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr Fintype.card_pos
  have hm0 : 0 < m := by linarith
  have hd0 : 0 ≤ d := tvDist_nonneg (p i) (p i')
  have hd1 : d ≤ 1 := tvDist_le_one (hp i) (hp i')
  have h1d : 0 < 1 + d := by linarith
  have hr_nonneg : 0 ≤ 1 - (1 + d) / m := by
    have hsum_nonneg :
        0 ≤ ∑ y : J, ∑ k : Fin K, (if acc i y k || acc i' y k then (0 : ℝ) else Δ k) :=
      Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun k _ => by
        split_ifs
        · exact le_rfl
        · exact hΔ_nonneg k
    have hsum_eq :
        (∑ y : J, ∑ k : Fin K, (if acc i y k || acc i' y k then (0 : ℝ) else Δ k)) =
          m - (1 + d) := by
      have hrow : ∀ y : J,
          (∑ k : Fin K, (if acc i y k || acc i' y k then (0 : ℝ) else Δ k)) =
            1 - max (p i y) (p i' y) := fun y => by
        have htot :
            (∑ k : Fin K, if acc i y k || acc i' y k then Δ k else 0) +
              (∑ k : Fin K, if acc i y k || acc i' y k then 0 else Δ k) = ∑ k : Fin K, Δ k := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> ring
        rw [heither i i' y, hΔ_sum] at htot
        linarith
      calc ∑ y : J, ∑ k : Fin K, (if acc i y k || acc i' y k then (0 : ℝ) else Δ k)
          = ∑ y : J, (1 - max (p i y) (p i' y)) := Finset.sum_congr rfl fun y _ => hrow y
        _ = m - (1 + d) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
              sum_max_eq_one_add_tvDist (hp i) (hp i')]
    rw [hsum_eq] at hsum_nonneg
    rw [sub_nonneg, div_le_one hm0]
    linarith
  have hr_le : 1 - (1 + d) / m ≤ 1 - 1 / m := by
    have : 1 / m ≤ (1 + d) / m := div_le_div_of_nonneg_right (by linarith) hm0.le
    linarith
  have hbase_nonneg : 0 ≤ 1 - 1 / m := by
    rw [sub_nonneg, div_le_one hm0]
    exact hm1
  induction T with
  | zero =>
    have hprob0 := rejLaw_isProbVec hp hΔ_nonneg hΔ_sum acc 0
    have hle1 : (∑ f : I → J, if f i ≠ f i' then rejLaw p Δ acc 0 f else 0) ≤ 1 := by
      calc ∑ f : I → J, (if f i ≠ f i' then rejLaw p Δ acc 0 f else 0)
          ≤ ∑ f : I → J, rejLaw p Δ acc 0 f := by
              refine Finset.sum_le_sum fun f _ => ?_
              split_ifs
              · exact le_rfl
              · exact hprob0.1 f
        _ = 1 := hprob0.2
    have hfrac : 0 ≤ 2 * d / (1 + d) := by positivity
    rw [pow_zero]
    linarith
  | succ T ih =>
    have hstep := rejLaw_disagree_step hp hΔ_nonneg hΔ_sum hboth heither T i i'
    have hfix :
        2 * d / m + (1 - (1 + d) / m) * (2 * d / (1 + d)) = 2 * d / (1 + d) := by
      field_simp
      ring
    calc (∑ f : I → J, if f i ≠ f i' then rejLaw p Δ acc (T + 1) f else 0)
        ≤ 2 * d / m + (1 - (1 + d) / m) *
            (∑ g : I → J, if g i ≠ g i' then rejLaw p Δ acc T g else 0) := hstep
      _ ≤ 2 * d / m + (1 - (1 + d) / m) * (2 * d / (1 + d) + (1 - 1 / m) ^ T) := by
            linarith [mul_le_mul_of_nonneg_left ih hr_nonneg]
      _ = (2 * d / m + (1 - (1 + d) / m) * (2 * d / (1 + d))) +
            (1 - (1 + d) / m) * (1 - 1 / m) ^ T := by ring
      _ = 2 * d / (1 + d) + (1 - (1 + d) / m) * (1 - 1 / m) ^ T := by rw [hfix]
      _ ≤ 2 * d / (1 + d) + (1 - 1 / m) * (1 - 1 / m) ^ T := by
            linarith [mul_le_mul_of_nonneg_right hr_le (pow_nonneg hbase_nonneg T)]
      _ = 2 * d / (1 + d) + (1 - 1 / m) ^ (T + 1) := by rw [pow_succ']

private lemma sum_fin_telescope {K : ℕ} (f : Fin (K + 1) → ℝ) :
    ∀ (n : ℕ) (hn : n ≤ K),
      (∑ k : Fin K, if k.val < n then f k.succ - f k.castSucc else 0) =
        f ⟨n, Nat.lt_succ_of_le hn⟩ - f 0
  | 0, _ => by simp
  | n + 1, hn => by
    have hsplit : ∀ k : Fin K,
        (if k.val < n + 1 then f k.succ - f k.castSucc else 0) =
          (if k.val < n then f k.succ - f k.castSucc else 0) +
            (if k = ⟨n, Nat.lt_of_succ_le hn⟩ then f k.succ - f k.castSucc else 0) := fun k => by
      by_cases hlt : k.val < n
      · have hne : k ≠ ⟨n, Nat.lt_of_succ_le hn⟩ := fun h => by
          have := congrArg Fin.val h
          simp only at this
          omega
        rw [ite_eq_left (by omega), ite_eq_left hlt, ite_eq_right hne, add_zero]
      · by_cases heq : k = ⟨n, Nat.lt_of_succ_le hn⟩
        · subst heq
          simp
        · have hne : k.val ≠ n := fun h => heq (Fin.ext h)
          rw [ite_eq_right (by omega), ite_eq_right hlt, ite_eq_right heq, add_zero]
    calc ∑ k : Fin K, (if k.val < n + 1 then f k.succ - f k.castSucc else 0)
        = (∑ k : Fin K, if k.val < n then f k.succ - f k.castSucc else 0) +
          (∑ k : Fin K, if k = ⟨n, Nat.lt_of_succ_le hn⟩ then f k.succ - f k.castSucc else 0) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun k _ => hsplit k
      _ = (f ⟨n, Nat.lt_succ_of_le (Nat.le_of_succ_le hn)⟩ - f 0) +
          (f ⟨n + 1, Nat.lt_succ_of_le hn⟩ - f ⟨n, Nat.lt_succ_of_le (Nat.le_of_succ_le hn)⟩) := by
            rw [sum_fin_telescope f n (Nat.le_of_succ_le hn), Finset.sum_ite_eq']
            simp [Fin.succ, Fin.castSucc]
      _ = f ⟨n + 1, Nat.lt_succ_of_le hn⟩ - f 0 := by ring

/-- **Finite-support shared rejection sampling** (cf. Kleinberg–Tardos, Angel–Spinka, and Lemma 5.1
of the AEKS argument): given any finite family of probability distributions `(p i)_{i ∈ I}` on a
finite nonempty set `J` and any `ε > 0`, there exists a joint probability law `ν` on `I → J` with
exact marginals `p i` and pairwise disagreement probability at most `2 * tvDist (p i) (p i') + ε`. -/
theorem exists_shared_rejection_law
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty J]
    (p : I → J → ℝ) (hp : ∀ i, IsProbVec (p i)) (ε : ℝ) (hε : 0 < ε) :
    ∃ ν : (I → J) → ℝ, IsProbVec ν ∧
      (∀ i y, (∑ f : I → J, if f i = y then ν f else 0) = p i y) ∧
      (∀ i i', (∑ f : I → J, if f i ≠ f i' then ν f else 0) ≤ 2 * tvDist (p i) (p i') + ε) := by
  classical
  -- Step A: Build the sorted partition of `[0, 1]` containing `0`, `1`, and all values `p i y`.
  let S : Finset ℝ := insert 0 (insert 1 (Finset.univ.image fun z : I × J => p z.1 z.2))
  have h0S : (0 : ℝ) ∈ S := Finset.mem_insert_self 0 _
  have h1S : (1 : ℝ) ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)
  have hpS : ∀ i y, p i y ∈ S := fun i y =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨(i, y), Finset.mem_univ _, rfl⟩))
  have hS_bounds : ∀ x ∈ S, (0 : ℝ) ≤ x ∧ x ≤ 1 := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | rfl | ⟨⟨i, y⟩, rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨(hp i).1 y, isProbVec_le_one (hp i) y⟩
  have hcard_ge2 : 2 ≤ S.card := by
    have hsub : ({(0 : ℝ), 1} : Finset ℝ) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h0S
      · exact h1S
    have h2 : ({(0 : ℝ), 1} : Finset ℝ).card = 2 := by norm_num
    linarith [Finset.card_le_card hsub]
  let K : ℕ := S.card - 1
  have hK1 : S.card = K + 1 := by omega
  let e : Fin (K + 1) ↪o ℝ := S.orderEmbOfFin hK1
  have he_mem : ∀ r : Fin (K + 1), e r ∈ S := fun r => Finset.orderEmbOfFin_mem S hK1 r
  have he_surj : ∀ x ∈ S, ∃ r : Fin (K + 1), e r = x := fun x hx => by
    have hrange : Set.range e = (S : Set ℝ) := Finset.range_orderEmbOfFin S hK1
    have : x ∈ Set.range e := hrange.symm ▸ hx
    exact this
  have he0 : e 0 = 0 := by
    obtain ⟨r0, hr0⟩ := he_surj 0 h0S
    have hle1 : e 0 ≤ e r0 := e.monotone (Fin.zero_le r0)
    have hle2 : 0 ≤ e 0 := (hS_bounds _ (he_mem 0)).1
    linarith
  let Δ : Fin K → ℝ := fun k => e k.succ - e k.castSucc
  have hΔ_nonneg : ∀ k : Fin K, 0 ≤ Δ k := fun k =>
    sub_nonneg.mpr (e.monotone (Fin.castSucc_le_succ k))
  have hΔ_hit_mem : ∀ x ∈ S, (∑ k : Fin K, if e k.succ ≤ x then Δ k else 0) = x := by
    intro x hx
    obtain ⟨r, rfl⟩ := he_surj x hx
    have hiff : ∀ k : Fin K, (e k.succ ≤ e r) ↔ k.val < r.val := fun k => by
      rw [e.le_iff_le]
      simp [Fin.le_def, Fin.succ]
    calc ∑ k : Fin K, (if e k.succ ≤ e r then Δ k else 0)
        = ∑ k : Fin K, (if k.val < r.val then e k.succ - e k.castSucc else 0) :=
            Finset.sum_congr rfl fun k _ => by simp only [hiff k, Δ]
      _ = e ⟨r.val, Nat.lt_succ_of_le (Nat.le_of_lt_succ r.isLt)⟩ - e 0 :=
            sum_fin_telescope (fun j => e j) r.val (Nat.le_of_lt_succ r.isLt)
      _ = e r := by rw [he0, sub_zero]
  have hΔ_sum : ∑ k : Fin K, Δ k = 1 := by
    have h1 := hΔ_hit_mem 1 h1S
    have hall : ∀ k : Fin K, e k.succ ≤ 1 := fun k => (hS_bounds _ (he_mem k.succ)).2
    simpa only [hall, ↓reduceIte] using h1
  let acc : I → J → Fin K → Bool := fun i y k => decide (e k.succ ≤ p i y)
  have hacc_marg : ∀ i y, (∑ k : Fin K, if acc i y k then Δ k else 0) = p i y := fun i y => by
    simpa [acc] using hΔ_hit_mem (p i y) (hpS i y)
  have hacc_both : ∀ i i' y,
      (∑ k : Fin K, if acc i y k && acc i' y k then Δ k else 0) = min (p i y) (p i' y) := by
    intro i i' y
    have hmem : min (p i y) (p i' y) ∈ S := by
      rcases min_choice (p i y) (p i' y) with h | h <;> rw [h]
      · exact hpS i y
      · exact hpS i' y
    have hiff : ∀ k : Fin K,
        ((acc i y k && acc i' y k) = true) ↔ e k.succ ≤ min (p i y) (p i' y) := fun k => by
      simp [acc]
    calc ∑ k : Fin K, (if acc i y k && acc i' y k then Δ k else 0)
        = ∑ k : Fin K, (if e k.succ ≤ min (p i y) (p i' y) then Δ k else 0) :=
            Finset.sum_congr rfl fun k _ => by simp only [hiff k]
      _ = min (p i y) (p i' y) := hΔ_hit_mem _ hmem
  have hacc_either : ∀ i i' y,
      (∑ k : Fin K, if acc i y k || acc i' y k then Δ k else 0) = max (p i y) (p i' y) := by
    intro i i' y
    have hmem : max (p i y) (p i' y) ∈ S := by
      rcases max_choice (p i y) (p i' y) with h | h <;> rw [h]
      · exact hpS i y
      · exact hpS i' y
    have hiff : ∀ k : Fin K,
        ((acc i y k || acc i' y k) = true) ↔ e k.succ ≤ max (p i y) (p i' y) := fun k => by
      simp [acc]
    calc ∑ k : Fin K, (if acc i y k || acc i' y k then Δ k else 0)
        = ∑ k : Fin K, (if e k.succ ≤ max (p i y) (p i' y) then Δ k else 0) :=
            Finset.sum_congr rfl fun k _ => by simp only [hiff k]
      _ = max (p i y) (p i' y) := hΔ_hit_mem _ hmem
  -- Step D: Choose horizon `T` so `(1 - 1 / |J|)^T < ε`.
  have hm0 : (0 : ℝ) < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlt1 : 1 - 1 / (Fintype.card J : ℝ) < 1 := by
    have : 0 < 1 / (Fintype.card J : ℝ) := div_pos zero_lt_one hm0
    linarith
  obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one hε hlt1
  refine ⟨rejLaw p Δ acc T, rejLaw_isProbVec hp hΔ_nonneg hΔ_sum acc T,
    fun i y => rejLaw_marginal hp hΔ_nonneg hΔ_sum hacc_marg T i y, fun i i' => ?_⟩
  have hdis := rejLaw_disagree_le hp hΔ_nonneg hΔ_sum hacc_both hacc_either T i i'
  have hd0 : 0 ≤ tvDist (p i) (p i') := tvDist_nonneg (p i) (p i')
  have hfrac : 2 * tvDist (p i) (p i') / (1 + tvDist (p i) (p i')) ≤ 2 * tvDist (p i) (p i') := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

end AEKS
end

/-! ### Upstream module `Erdos620/AEKSWalks.lean` -/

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
# Local Walks and Entropy Smoothing (AEKS Section 4)

This module formalizes Section 4 (Lemma 4.1: Smoothing the local walks) of the AEKS-style proof
for Erdős Problem 620:

1. Explicit constants `E_const`, `A_const`, `B_const`.
2. Weighted local random walk kernels `P_step`, `Q_step`, and `K_walk` on $V$ supported on each
   open neighborhood $N_G(u)$, together with the triangle-mass-averaged row entropy
   `avgWalkEntropy` ($H_j$) and ordered-triangle-averaged total variation distance `avgTriTV`.
3. Stochasticity, commutation (`K_walk_comm_Q`), uniform density bound (`K_walk_le_mul_weight`),
   detailed balance (`K_walk_reversible`), lower bound `-Real.log x ≤ avgWalkEntropy G w j`,
   and monotonicity (`avgWalkEntropy_mono`).
4. Cross-mass entropy upper bound (`avgWalkEntropy_le_A_const`) via the global escaping-mass sets
   $S_i(v)$ and bad-center sets $B_v$.
5. **Lemma 4.1** (`exists_smooth_walk_index`): existence of a walk horizon $j < \lceil x \rceil$
   achieving $H_j \le A_C \log x$ and ordered-triangle TV average at most
   $B_C \sqrt{(\log x) / x}$.
-/

namespace AEKS

/-! ### Part 1: Constants and Local Walk Kernels -/

/-- Auxiliary cross-mass constant $E_C = 42 C^2 + 2 C$. -/
def E_const (C : ℝ) : ℝ := 42 * C ^ 2 + 2 * C

/-- Entropy upper-bound constant $A_C = 10 + E_C$. -/
def A_const (C : ℝ) : ℝ := 10 + E_const C

/-- Total-variation smoothing constant $B_C = 2 \sqrt{A_C + 1}$. -/
noncomputable def B_const (C : ℝ) : ℝ := 2 * Real.sqrt (A_const C + 1)

/-- One weighted random-walk step $P_u(v, y)$ on the induced neighborhood $G[N_G(u)]$, extended by
`0` outside $N_G(u)$. -/
noncomputable def P_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (u v y : V) : ℝ :=
  if G.Adj u v ∧ G.Adj u y ∧ G.Adj v y then w y / commonWeight G w u v else 0

/-- Lazy local walk step $Q_u = (I + P_u) / 2$ on $N_G(u)$, extended by `0` outside $N_G(u)$. -/
noncomputable def Q_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (u v y : V) : ℝ :=
  if G.Adj u v then (if v = y then (1 / 2 : ℝ) else 0) + (1 / 2 : ℝ) * P_step G w u v y else 0

/-- Local walk kernel $K_u^j = Q_u^j P_u = P_u Q_u^j$ on $N_G(u)$, extended by `0` outside
$N_G(u)$. -/
noncomputable def K_walk {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (u : V) : ℕ → V → V → ℝ
  | 0, v, y => P_step G w u v y
  | j + 1, v, y => ∑ z : V, Q_step G w u v z * K_walk G w u j z y

/-- Triangle-mass-averaged row entropy $H_j = \mathbb{E}_{(u,v) \sim \mu} H_w(K_u^j(v, \cdot))$. -/
noncomputable def avgWalkEntropy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (j : ℕ) : ℝ :=
  (1 / (6 * triMass G w)) * ∑ u : V, ∑ v : V,
    if G.Adj u v then w u * w v * commonWeight G w u v * weightedEntropy w (K_walk G w u j v) else 0

/-- Ordered-triangle-averaged total variation distance
$\mathbb{E}_{(u,v,z)} \|K_u^j(v,\cdot) - K_u^j(z,\cdot)\|_{\mathrm{TV}}$. -/
noncomputable def avgTriTV {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (j : ℕ) : ℝ :=
  (1 / (6 * triMass G w)) * ∑ u : V, ∑ v : V, ∑ z : V,
    if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then
      w u * w v * w z * tvDist (K_walk G w u j v) (K_walk G w u j z)
    else 0

/-! ### Part 2: Elementary Analytic Bounds for $x \ge 32$ -/

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
    _ = 1 := Real.log_exp 1

private lemma three_le_log_of_ge_32 {x : ℝ} (hx : 32 ≤ x) : 3 ≤ Real.log x := by
  have he : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have he3 : Real.exp 3 < 32 := by
    have hpow : Real.exp 3 = (Real.exp 1) ^ (3 : ℕ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hpow]
    have hlt : (Real.exp 1) ^ (3 : ℕ) < (3 : ℝ) ^ (3 : ℕ) :=
      pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
    norm_num at hlt
    linarith
  have hx_ge : Real.exp 3 ≤ x := le_trans he3.le hx
  calc (3 : ℝ) = Real.log (Real.exp 3) := (Real.log_exp 3).symm
    _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 3) hx_ge

private lemma log_le_div_eight_of_ge_32 {x : ℝ} (hx : 32 ≤ x) : Real.log x ≤ x / 8 := by
  have he : (5 / 2 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have h32_lt : (32 : ℝ) < Real.exp 4 := by
    have hpow : Real.exp 4 = (Real.exp 1) ^ (4 : ℕ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hpow]
    have hlt : (5 / 2 : ℝ) ^ (4 : ℕ) < (Real.exp 1) ^ (4 : ℕ) :=
      pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    norm_num at hlt
    linarith
  have hlog32 : Real.log 32 ≤ 4 := by
    calc Real.log 32 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) h32_lt.le
      _ = 4 := Real.log_exp 4
  have hdiv : Real.log (x / 32) ≤ x / 32 - 1 :=
    Real.log_le_sub_one_of_pos (by linarith)
  have hsplit : Real.log x = Real.log 32 + Real.log (x / 32) := by
    have hxpos : (0 : ℝ) < x := by linarith
    rw [Real.log_div hxpos.ne' (by norm_num)]
    ring
  linarith

private lemma exp_neg_le_inv_pow_seven {x : ℝ} (hx : 32 ≤ x) :
    Real.exp (-x) ≤ (x ^ (7 : ℕ))⁻¹ := by
  have hxpos : 0 < x := by linarith
  have h7log : 7 * Real.log x ≤ x := by
    have := log_le_div_eight_of_ge_32 hx
    linarith
  have hpow_le : x ^ (7 : ℕ) ≤ Real.exp x := by
    have hpow_eq : x ^ (7 : ℕ) = Real.exp (7 * Real.log x) := by
      rw [show (7 : ℝ) * Real.log x = ((7 : ℕ) : ℝ) * Real.log x by norm_num,
        Real.exp_nat_mul, Real.exp_log hxpos]
    rw [hpow_eq]
    exact Real.exp_le_exp.mpr h7log
  rw [Real.exp_neg]
  exact inv_anti₀ (pow_pos hxpos 7) hpow_le

private lemma one_add_exp_sq_mul_pow_six_le {x : ℝ} (hx : 32 ≤ x) :
    1 + (Real.exp x) ^ (2 : ℕ) * x ^ (6 : ℕ) ≤ Real.exp (4 * x) := by
  have hxpos : 0 < x := by linarith
  have h6log : 6 * Real.log x ≤ x := by
    have := log_le_div_eight_of_ge_32 hx
    linarith
  have hx6 : x ^ (6 : ℕ) ≤ Real.exp x := by
    have hpow_eq : x ^ (6 : ℕ) = Real.exp (6 * Real.log x) := by
      rw [show (6 : ℝ) * Real.log x = ((6 : ℕ) : ℝ) * Real.log x by norm_num,
        Real.exp_nat_mul, Real.exp_log hxpos]
    rw [hpow_eq]
    exact Real.exp_le_exp.mpr h6log
  have hexp2 : (Real.exp x) ^ (2 : ℕ) = Real.exp (2 * x) := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hprod : (Real.exp x) ^ (2 : ℕ) * x ^ (6 : ℕ) ≤ Real.exp (3 * x) := by
    calc (Real.exp x) ^ (2 : ℕ) * x ^ (6 : ℕ)
        ≤ (Real.exp x) ^ (2 : ℕ) * Real.exp x :=
          mul_le_mul_of_nonneg_left hx6 (sq_nonneg _)
      _ = Real.exp (2 * x) * Real.exp x := by rw [hexp2]
      _ = Real.exp (3 * x) := by rw [← Real.exp_add]; ring_nf
  have h1le : (1 : ℝ) ≤ Real.exp (3 * x) := Real.one_le_exp (by linarith)
  have h2le : (2 : ℝ) ≤ Real.exp x := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9
      linarith
    exact h1.trans (Real.exp_le_exp.mpr (by linarith))
  calc 1 + (Real.exp x) ^ (2 : ℕ) * x ^ (6 : ℕ)
      ≤ Real.exp (3 * x) + Real.exp (3 * x) := by linarith
    _ = 2 * Real.exp (3 * x) := by ring
    _ ≤ Real.exp x * Real.exp (3 * x) :=
        mul_le_mul_of_nonneg_right h2le (Real.exp_pos _).le
    _ = Real.exp (4 * x) := by rw [← Real.exp_add]; ring_nf

/-! ### Part 3: Basic Properties of `P_step`, `Q_step`, `K_walk`, and `triMass` -/

private lemma commonWeight_nonneg {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v) (u v : V) :
    0 ≤ commonWeight G w u v := by
  unfold commonWeight
  refine Finset.sum_nonneg fun z _ => ?_
  split_ifs
  · exact (hw z).le
  · exact le_rfl

private lemma commonWeight_le_nbhdWeight {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v) (u v : V) :
    commonWeight G w u v ≤ nbhdWeight G w u := by
  unfold commonWeight nbhdWeight
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases huz : G.Adj u z <;> by_cases hvz : G.Adj v z <;> simp [huz, hvz, (hw z).le]

theorem triMass_pos_of_edge_and_commonWeight {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x)
    (hEdge : ∃ u v, G.Adj u v)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v) :
    0 < triMass G w := by
  obtain ⟨u₀, v₀, huv₀⟩ := hEdge
  have hsum_eq :
      ∑ u : V, ∑ v : V, (if G.Adj u v then w u * w v * commonWeight G w u v else 0) =
        6 * triMass G w := by
    have h := sum_edge_commonWeight_eq G w
    linarith
  have hterm_nn : ∀ u v : V,
      0 ≤ (if G.Adj u v then w u * w v * commonWeight G w u v else 0) := fun u v => by
    split_ifs
    · exact mul_nonneg (mul_nonneg (hw u).le (hw v).le) (commonWeight_nonneg G w hw u v)
    · exact le_rfl
  have hterm_pos :
      0 < (if G.Adj u₀ v₀ then w u₀ * w v₀ * commonWeight G w u₀ v₀ else 0) := by
    rw [ite_eq_left huv₀]
    have hc : 0 < commonWeight G w u₀ v₀ := lt_of_lt_of_le (inv_pos.mpr hx) (hComm u₀ v₀ huv₀)
    exact mul_pos (mul_pos (hw u₀) (hw v₀)) hc
  have hinner :
      (if G.Adj u₀ v₀ then w u₀ * w v₀ * commonWeight G w u₀ v₀ else 0) ≤
        ∑ v : V, (if G.Adj u₀ v then w u₀ * w v * commonWeight G w u₀ v else 0) :=
    Finset.single_le_sum (fun v _ => hterm_nn u₀ v) (Finset.mem_univ v₀)
  have houter :
      (∑ v : V, (if G.Adj u₀ v then w u₀ * w v * commonWeight G w u₀ v else 0)) ≤
        ∑ u : V, ∑ v : V, (if G.Adj u v then w u * w v * commonWeight G w u v else 0) :=
    Finset.single_le_sum
      (fun u _ => Finset.sum_nonneg fun v _ => hterm_nn u v) (Finset.mem_univ u₀)
  linarith

private lemma P_step_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (u v y : V) : 0 ≤ P_step G w u v y := by
  unfold P_step
  split_ifs
  · exact div_nonneg (hw y).le (commonWeight_nonneg G w hw u v)
  · exact le_rfl

private lemma P_step_eq_zero_of_not_adj_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) {u v : V}
    (h : ¬ G.Adj u v) (y : V) : P_step G w u v y = 0 := by
  simp [P_step, h]

private lemma P_step_eq_zero_of_not_adj_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) {u y : V}
    (h : ¬ G.Adj u y) (v : V) : P_step G w u v y = 0 := by
  simp [P_step, h]

private lemma Q_step_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (u v y : V) : 0 ≤ Q_step G w u v y := by
  unfold Q_step
  by_cases huv : G.Adj u v
  · rw [ite_eq_left huv]
    have hp := P_step_nonneg G w hw u v y
    have hdiag : (0 : ℝ) ≤ if v = y then (1 / 2 : ℝ) else 0 := by split_ifs <;> norm_num
    linarith
  · rw [ite_eq_right huv]

private lemma Q_step_eq_zero_of_not_adj_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) {u v : V}
    (h : ¬ G.Adj u v) (y : V) : Q_step G w u v y = 0 := by
  simp [Q_step, h]

private lemma Q_step_eq_zero_of_not_adj_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) {u y : V}
    (h : ¬ G.Adj u y) (v : V) : Q_step G w u v y = 0 := by
  unfold Q_step
  split_ifs with huv hvy
  · subst hvy; exact (h huv).elim
  · rw [P_step_eq_zero_of_not_adj_right G w h v]; ring
  · rfl

private lemma P_step_isProbVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x) (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    {u v : V} (huv : G.Adj u v) : IsProbVec (P_step G w u v) := by
  refine ⟨fun y => P_step_nonneg G w hw u v y, ?_⟩
  have hcpos : 0 < commonWeight G w u v := lt_of_lt_of_le (inv_pos.mpr hx) (hComm u v huv)
  have hsum :
      ∑ y : V, P_step G w u v y =
        (∑ y : V, if G.Adj u y ∧ G.Adj v y then w y else 0) / commonWeight G w u v := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold P_step
    by_cases huy : G.Adj u y <;> by_cases hvy : G.Adj v y <;> simp [huv, huy, hvy]
  rw [hsum]
  exact div_self hcpos.ne'

private lemma Q_step_isProbVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x) (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    {u v : V} (huv : G.Adj u v) : IsProbVec (Q_step G w u v) := by
  refine ⟨fun y => Q_step_nonneg G w hw u v y, ?_⟩
  have hp := (P_step_isProbVec G w hw hx hComm huv).2
  calc ∑ y : V, Q_step G w u v y
      = ∑ y : V, ((if v = y then (1 / 2 : ℝ) else 0) + (1 / 2 : ℝ) * P_step G w u v y) := by
          refine Finset.sum_congr rfl fun y _ => by simp [Q_step, huv]
    _ = (∑ y : V, if v = y then (1 / 2 : ℝ) else 0) +
          (1 / 2 : ℝ) * ∑ y : V, P_step G w u v y := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = 1 / 2 + (1 / 2 : ℝ) * 1 := by simp [hp]
    _ = 1 := by norm_num

private lemma sum_Q_step_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x) (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (u v : V) : ∑ y : V, Q_step G w u v y ≤ 1 := by
  by_cases huv : G.Adj u v
  · exact le_of_eq (Q_step_isProbVec G w hw hx hComm huv).2
  · have hzero : ∑ y : V, Q_step G w u v y = 0 :=
      Finset.sum_eq_zero fun y _ => Q_step_eq_zero_of_not_adj_left G w huv y
    linarith

theorem K_walk_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (u : V) (j : ℕ) (v y : V) : 0 ≤ K_walk G w u j v y := by
  induction j generalizing v with
  | zero => exact P_step_nonneg G w hw u v y
  | succ j ih =>
    exact Finset.sum_nonneg fun z _ => mul_nonneg (Q_step_nonneg G w hw u v z) (ih z)

private lemma K_walk_eq_zero_of_not_adj_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) {u v : V}
    (h : ¬ G.Adj u v) (j : ℕ) (y : V) : K_walk G w u j v y = 0 := by
  cases j with
  | zero => exact P_step_eq_zero_of_not_adj_left G w h y
  | succ j =>
    exact Finset.sum_eq_zero fun z _ => by
      rw [Q_step_eq_zero_of_not_adj_left G w h z, zero_mul]

private lemma K_walk_eq_zero_of_not_adj_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) {u y : V}
    (h : ¬ G.Adj u y) (j : ℕ) (v : V) : K_walk G w u j v y = 0 := by
  induction j generalizing v with
  | zero => exact P_step_eq_zero_of_not_adj_right G w h v
  | succ j ih =>
    exact Finset.sum_eq_zero fun z _ => by rw [ih z, mul_zero]

theorem K_walk_support {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ)
    {u : V} {j : ℕ} {v y : V} (h : 0 < K_walk G w u j v y) :
    G.Adj u v ∧ G.Adj u y := by
  constructor
  · by_contra huv
    rw [K_walk_eq_zero_of_not_adj_left G w huv j y] at h
    exact lt_irrefl 0 h
  · by_contra huy
    rw [K_walk_eq_zero_of_not_adj_right G w huy j v] at h
    exact lt_irrefl 0 h

theorem K_walk_isProbVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x) (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    {u v : V} (huv : G.Adj u v) (j : ℕ) : IsProbVec (K_walk G w u j v) := by
  induction j generalizing v with
  | zero => exact P_step_isProbVec G w hw hx hComm huv
  | succ j ih =>
    refine ⟨fun y => K_walk_nonneg G w hw u (j + 1) v y, ?_⟩
    calc ∑ y : V, K_walk G w u (j + 1) v y
        = ∑ y : V, ∑ z : V, Q_step G w u v z * K_walk G w u j z y := rfl
      _ = ∑ z : V, ∑ y : V, Q_step G w u v z * K_walk G w u j z y := Finset.sum_comm
      _ = ∑ z : V, Q_step G w u v z * ∑ y : V, K_walk G w u j z y :=
            Finset.sum_congr rfl fun z _ => (Finset.mul_sum ..).symm
      _ = ∑ z : V, Q_step G w u v z := by
            refine Finset.sum_congr rfl fun z _ => ?_
            by_cases huz : G.Adj u z
            · rw [(ih huz).2, mul_one]
            · rw [Q_step_eq_zero_of_not_adj_right G w huz v, zero_mul]
      _ = 1 := (Q_step_isProbVec G w hw hx hComm huv).2

private lemma Q_step_comm_P_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (u v y : V) :
    ∑ z : V, Q_step G w u v z * P_step G w u z y =
      ∑ z : V, P_step G w u v z * Q_step G w u z y := by
  by_cases huv : G.Adj u v
  · have hlhs :
        ∑ z : V, Q_step G w u v z * P_step G w u z y =
          (1 / 2 : ℝ) * P_step G w u v y +
            (1 / 2 : ℝ) * ∑ z : V, P_step G w u v z * P_step G w u z y := by
      calc ∑ z : V, Q_step G w u v z * P_step G w u z y
          = ∑ z : V,
              ((if v = z then (1 / 2 : ℝ) * P_step G w u z y else 0) +
                (1 / 2 : ℝ) * (P_step G w u v z * P_step G w u z y)) := by
              refine Finset.sum_congr rfl fun z _ => ?_
              simp only [Q_step, ite_eq_left huv]
              split_ifs <;> ring
        _ = (∑ z : V, if v = z then (1 / 2 : ℝ) * P_step G w u z y else 0) +
              (1 / 2 : ℝ) * ∑ z : V, P_step G w u v z * P_step G w u z y := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = (1 / 2 : ℝ) * P_step G w u v y +
              (1 / 2 : ℝ) * ∑ z : V, P_step G w u v z * P_step G w u z y := by
              simp
    have hrhs :
        ∑ z : V, P_step G w u v z * Q_step G w u z y =
          (1 / 2 : ℝ) * P_step G w u v y +
            (1 / 2 : ℝ) * ∑ z : V, P_step G w u v z * P_step G w u z y := by
      calc ∑ z : V, P_step G w u v z * Q_step G w u z y
          = ∑ z : V,
              ((if z = y then (1 / 2 : ℝ) * P_step G w u v z else 0) +
                (1 / 2 : ℝ) * (P_step G w u v z * P_step G w u z y)) := by
              refine Finset.sum_congr rfl fun z _ => ?_
              by_cases huz : G.Adj u z
              · simp only [Q_step, ite_eq_left huz]
                split_ifs <;> ring
              · rw [P_step_eq_zero_of_not_adj_right G w huz v,
                  Q_step_eq_zero_of_not_adj_left G w huz y]
                split_ifs <;> ring
        _ = (∑ z : V, if z = y then (1 / 2 : ℝ) * P_step G w u v z else 0) +
              (1 / 2 : ℝ) * ∑ z : V, P_step G w u v z * P_step G w u z y := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = (1 / 2 : ℝ) * P_step G w u v y +
              (1 / 2 : ℝ) * ∑ z : V, P_step G w u v z * P_step G w u z y := by
              simp
    rw [hlhs, hrhs]
  · have hl : ∑ z : V, Q_step G w u v z * P_step G w u z y = 0 :=
      Finset.sum_eq_zero fun z _ => by rw [Q_step_eq_zero_of_not_adj_left G w huv z, zero_mul]
    have hr : ∑ z : V, P_step G w u v z * Q_step G w u z y = 0 :=
      Finset.sum_eq_zero fun z _ => by rw [P_step_eq_zero_of_not_adj_left G w huv z, zero_mul]
    rw [hl, hr]

theorem K_walk_comm_Q {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ)
    (u : V) (j : ℕ) (v y : V) :
    K_walk G w u (j + 1) v y = ∑ z : V, K_walk G w u j v z * Q_step G w u z y := by
  induction j generalizing v with
  | zero => exact Q_step_comm_P_step G w u v y
  | succ j ih =>
    calc K_walk G w u (j + 2) v y
        = ∑ z : V, Q_step G w u v z * K_walk G w u (j + 1) z y := rfl
      _ = ∑ z : V, Q_step G w u v z * ∑ t : V, K_walk G w u j z t * Q_step G w u t y :=
            Finset.sum_congr rfl fun z _ => by rw [ih z]
      _ = ∑ z : V, ∑ t : V, Q_step G w u v z * K_walk G w u j z t * Q_step G w u t y :=
            Finset.sum_congr rfl fun z _ => by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun t _ => (mul_assoc ..).symm
      _ = ∑ t : V, ∑ z : V, Q_step G w u v z * K_walk G w u j z t * Q_step G w u t y :=
            Finset.sum_comm
      _ = ∑ t : V, (∑ z : V, Q_step G w u v z * K_walk G w u j z t) * Q_step G w u t y :=
            Finset.sum_congr rfl fun t _ => (Finset.sum_mul ..).symm
      _ = ∑ t : V, K_walk G w u (j + 1) v t * Q_step G w u t y := rfl

private lemma P_step_le_mul_weight {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x) (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (u v y : V) : P_step G w u v y ≤ x * w y := by
  unfold P_step
  split_ifs with h
  · have hc : x⁻¹ ≤ commonWeight G w u v := hComm u v h.1
    have hcpos : 0 < commonWeight G w u v := lt_of_lt_of_le (inv_pos.mpr hx) hc
    rw [div_le_iff₀ hcpos]
    have h1 : 1 ≤ x * commonWeight G w u v := by
      have := mul_le_mul_of_nonneg_left hc hx.le
      rwa [mul_inv_cancel₀ hx.ne'] at this
    calc w y = 1 * w y := (one_mul _).symm
      _ ≤ (x * commonWeight G w u v) * w y := mul_le_mul_of_nonneg_right h1 (hw y).le
      _ = x * w y * commonWeight G w u v := by ring
  · exact mul_nonneg hx.le (hw y).le

theorem K_walk_le_mul_weight {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x) (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (u : V) (j : ℕ) (v y : V) : K_walk G w u j v y ≤ x * w y := by
  induction j generalizing v with
  | zero => exact P_step_le_mul_weight G w hw hx hComm u v y
  | succ j ih =>
    calc K_walk G w u (j + 1) v y
        = ∑ z : V, Q_step G w u v z * K_walk G w u j z y := rfl
      _ ≤ ∑ z : V, Q_step G w u v z * (x * w y) :=
            Finset.sum_le_sum fun z _ =>
              mul_le_mul_of_nonneg_left (ih z) (Q_step_nonneg G w hw u v z)
      _ = (∑ z : V, Q_step G w u v z) * (x * w y) := (Finset.sum_mul ..).symm
      _ ≤ 1 * (x * w y) :=
            mul_le_mul_of_nonneg_right (sum_Q_step_le_one G w hw hx hComm u v)
              (mul_nonneg hx.le (hw y).le)
      _ = x * w y := one_mul _

private lemma P_step_reversible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ)
    {x : ℝ} (hx : 0 < x) (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (u v y : V) :
    w v * commonWeight G w u v * P_step G w u v y =
      w y * commonWeight G w u y * P_step G w u y v := by
  unfold P_step
  by_cases h : G.Adj u v ∧ G.Adj u y ∧ G.Adj v y
  · have h' : G.Adj u y ∧ G.Adj u v ∧ G.Adj y v := ⟨h.2.1, h.1, h.2.2.symm⟩
    rw [ite_eq_left h, ite_eq_left h']
    have hcv : commonWeight G w u v ≠ 0 :=
      (lt_of_lt_of_le (inv_pos.mpr hx) (hComm u v h.1)).ne'
    have hcy : commonWeight G w u y ≠ 0 :=
      (lt_of_lt_of_le (inv_pos.mpr hx) (hComm u y h.2.1)).ne'
    field_simp
  · have h' : ¬ (G.Adj u y ∧ G.Adj u v ∧ G.Adj y v) := fun ⟨h1, h2, h3⟩ =>
      h ⟨h2, h1, h3.symm⟩
    rw [ite_eq_right h, ite_eq_right h']
    ring

private lemma Q_step_reversible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ)
    {x : ℝ} (hx : 0 < x) (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (u v y : V) :
    w v * commonWeight G w u v * Q_step G w u v y =
      w y * commonWeight G w u y * Q_step G w u y v := by
  have hQ_eq : ∀ a b : V,
      Q_step G w u a b =
        (if G.Adj u a ∧ a = b then (1 / 2 : ℝ) else 0) + (1 / 2 : ℝ) * P_step G w u a b := by
    intro a b
    by_cases hua : G.Adj u a
    · simp [Q_step, hua]
    · simp [Q_step, hua, P_step_eq_zero_of_not_adj_left G w hua b]
  rw [hQ_eq v y, hQ_eq y v, mul_add, mul_add]
  have hdiag :
      w v * commonWeight G w u v * (if G.Adj u v ∧ v = y then (1 / 2 : ℝ) else 0) =
        w y * commonWeight G w u y * (if G.Adj u y ∧ y = v then (1 / 2 : ℝ) else 0) := by
    by_cases hvy : v = y
    · subst hvy; rfl
    · have hyv : y ≠ v := Ne.symm hvy
      simp [hvy, hyv]
  have hp :
      w v * commonWeight G w u v * ((1 / 2 : ℝ) * P_step G w u v y) =
        w y * commonWeight G w u y * ((1 / 2 : ℝ) * P_step G w u y v) := by
    have := P_step_reversible G w hx hComm u v y
    linarith
  rw [hdiag, hp]

theorem K_walk_reversible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ)
    {x : ℝ} (hx : 0 < x) (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (u : V) (j : ℕ) (v y : V) :
    w v * commonWeight G w u v * K_walk G w u j v y =
      w y * commonWeight G w u y * K_walk G w u j y v := by
  induction j generalizing v y with
  | zero => exact P_step_reversible G w hx hComm u v y
  | succ j ih =>
    calc w v * commonWeight G w u v * K_walk G w u (j + 1) v y
        = ∑ z : V, (w v * commonWeight G w u v * Q_step G w u v z) * K_walk G w u j z y := by
            change w v * commonWeight G w u v * ∑ z : V, Q_step G w u v z * K_walk G w u j z y = _
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun z _ => (mul_assoc ..).symm
      _ = ∑ z : V, (w z * commonWeight G w u z * Q_step G w u z v) * K_walk G w u j z y :=
            Finset.sum_congr rfl fun z _ => by rw [Q_step_reversible G w hx hComm u v z]
      _ = ∑ z : V, Q_step G w u z v * (w z * commonWeight G w u z * K_walk G w u j z y) :=
            Finset.sum_congr rfl fun z _ => by ring
      _ = ∑ z : V, Q_step G w u z v * (w y * commonWeight G w u y * K_walk G w u j y z) :=
            Finset.sum_congr rfl fun z _ => by rw [ih z y]
      _ = w y * commonWeight G w u y * ∑ z : V, K_walk G w u j y z * Q_step G w u z v := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun z _ => by ring
      _ = w y * commonWeight G w u y * K_walk G w u (j + 1) y v := by
            rw [← K_walk_comm_Q G w u j y v]

/-! ### Part 4: Entropy Lower Bound, Increment Identity, and Monotonicity -/

theorem avgWalkEntropy_ge_neg_log {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x)
    (hEdge : ∃ u v, G.Adj u v)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (j : ℕ) : -Real.log x ≤ avgWalkEntropy G w j := by
  have hTpos : 0 < triMass G w := triMass_pos_of_edge_and_commonWeight G w hw hx hEdge hComm
  have h6Tpos : 0 < 6 * triMass G w := by linarith
  have hsum_ge :
      (-Real.log x) * (6 * triMass G w) ≤
        ∑ u : V, ∑ v : V,
          if G.Adj u v then
            w u * w v * commonWeight G w u v * weightedEntropy w (K_walk G w u j v)
          else 0 := by
    have h6T :
        6 * triMass G w =
          ∑ u : V, ∑ v : V, if G.Adj u v then w u * w v * commonWeight G w u v else 0 := by
      have := sum_edge_commonWeight_eq G w
      linarith
    rw [h6T, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases huv : G.Adj u v
    · simp only [ite_eq_left huv]
      have hent : -Real.log x ≤ weightedEntropy w (K_walk G w u j v) :=
        weightedEntropy_ge_neg_log (K_walk_isProbVec G w hw hx hComm huv j) hw hx
          (K_walk_le_mul_weight G w hw hx hComm u j v)
      have hwt_nn : 0 ≤ w u * w v * commonWeight G w u v :=
        mul_nonneg (mul_nonneg (hw u).le (hw v).le) (commonWeight_nonneg G w hw u v)
      have hmul := mul_le_mul_of_nonneg_left hent hwt_nn
      linarith
    · simp [huv]
  unfold avgWalkEntropy
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ h6Tpos]
  exact hsum_ge

private lemma avgWalkEntropy_sub_eq_avgKL {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (j : ℕ) :
    avgWalkEntropy G w (j + 1) - avgWalkEntropy G w j =
      (1 / (6 * triMass G w)) * ∑ u : V, ∑ v : V, ∑ z : V,
        if G.Adj u v then
          w u * w v * commonWeight G w u v * Q_step G w u v z *
            klDiv (K_walk G w u j z) (K_walk G w u (j + 1) v)
        else 0 := by
  have hrow : ∀ u v : V, G.Adj u v →
      (∑ z : V, Q_step G w u v z * klDiv (K_walk G w u j z) (K_walk G w u (j + 1) v)) =
        weightedEntropy w (K_walk G w u (j + 1) v) -
          ∑ z : V, Q_step G w u v z * weightedEntropy w (K_walk G w u j z) := by
    intro u v huv
    let p : V → V → ℝ := fun z =>
      if G.Adj u z then K_walk G w u j z else fun y => if y = v then (1 : ℝ) else 0
    have hp : ∀ z : V, IsProbVec (p z) := fun z => by
      dsimp only [p]
      split_ifs with huz
      · exact K_walk_isProbVec G w hw hx hComm huz j
      · refine ⟨fun y => by dsimp only; split_ifs <;> norm_num, ?_⟩
        simp
    have hm : ∀ y : V, K_walk G w u (j + 1) v y = ∑ z : V, Q_step G w u v z * p z y := fun y => by
      change ∑ z : V, Q_step G w u v z * K_walk G w u j z y = _
      refine Finset.sum_congr rfl fun z _ => ?_
      dsimp only [p]
      by_cases huz : G.Adj u z
      · simp [huz]
      · rw [ite_eq_right huz, Q_step_eq_zero_of_not_adj_right G w huz v, zero_mul, zero_mul]
    have hmix := weightedEntropy_mixture_sub
      (Q_step_isProbVec G w hw hx hComm huv) hp hw hm
    have hlhs :
        ∑ z : V, Q_step G w u v z * klDiv (p z) (K_walk G w u (j + 1) v) =
          ∑ z : V, Q_step G w u v z * klDiv (K_walk G w u j z) (K_walk G w u (j + 1) v) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      dsimp only [p]
      by_cases huz : G.Adj u z
      · simp [huz]
      · rw [Q_step_eq_zero_of_not_adj_right G w huz v, zero_mul, zero_mul]
    have hrhs :
        ∑ z : V, Q_step G w u v z * weightedEntropy w (p z) =
          ∑ z : V, Q_step G w u v z * weightedEntropy w (K_walk G w u j z) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      dsimp only [p]
      by_cases huz : G.Adj u z
      · simp [huz]
      · rw [Q_step_eq_zero_of_not_adj_right G w huz v, zero_mul, zero_mul]
    rw [← hlhs, hmix, hrhs]
  have hstat : ∀ u : V,
      (∑ v : V, if G.Adj u v then
          w u * w v * commonWeight G w u v *
            ∑ z : V, Q_step G w u v z * weightedEntropy w (K_walk G w u j z)
        else 0) =
      ∑ z : V, if G.Adj u z then
          w u * w z * commonWeight G w u z * weightedEntropy w (K_walk G w u j z)
        else 0 := fun u => by
    calc (∑ v : V, if G.Adj u v then
            w u * w v * commonWeight G w u v *
              ∑ z : V, Q_step G w u v z * weightedEntropy w (K_walk G w u j z)
          else 0)
        = ∑ v : V, ∑ z : V,
            w u * (w v * commonWeight G w u v * Q_step G w u v z) *
              weightedEntropy w (K_walk G w u j z) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            by_cases huv : G.Adj u v
            · rw [ite_eq_left huv, Finset.mul_sum]
              exact Finset.sum_congr rfl fun z _ => by ring
            · rw [ite_eq_right huv]
              symm
              exact Finset.sum_eq_zero fun z _ => by
                rw [Q_step_eq_zero_of_not_adj_left G w huv z]; ring
      _ = ∑ v : V, ∑ z : V,
            w u * (w z * commonWeight G w u z * Q_step G w u z v) *
              weightedEntropy w (K_walk G w u j z) :=
            Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun z _ => by
              rw [Q_step_reversible G w hx hComm u v z]
      _ = ∑ z : V, ∑ v : V,
            w u * (w z * commonWeight G w u z * Q_step G w u z v) *
              weightedEntropy w (K_walk G w u j z) := Finset.sum_comm
      _ = ∑ z : V,
            w u * w z * commonWeight G w u z * (∑ v : V, Q_step G w u z v) *
              weightedEntropy w (K_walk G w u j z) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun v _ => by ring
      _ = ∑ z : V, if G.Adj u z then
            w u * w z * commonWeight G w u z * weightedEntropy w (K_walk G w u j z)
          else 0 := by
            refine Finset.sum_congr rfl fun z _ => ?_
            by_cases huz : G.Adj u z
            · rw [ite_eq_left huz, (Q_step_isProbVec G w hw hx hComm huz).2, mul_one]
            · rw [ite_eq_right huz]
              have hzero : ∑ v : V, Q_step G w u z v = 0 :=
                Finset.sum_eq_zero fun v _ => Q_step_eq_zero_of_not_adj_left G w huz v
              rw [hzero]; ring
  unfold avgWalkEntropy
  rw [← mul_sub]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← hstat u, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases huv : G.Adj u v
  · simp only [ite_eq_left huv]
    rw [← mul_sub, ← hrow u v huv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  · simp [huv]

private lemma K_walk_succ_pos_of_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {u v z y : V} {j : ℕ}
    (hq : 0 < Q_step G w u v z) (hk : 0 < K_walk G w u j z y) :
    0 < K_walk G w u (j + 1) v y := by
  change 0 < ∑ z' : V, Q_step G w u v z' * K_walk G w u j z' y
  exact lt_of_lt_of_le (mul_pos hq hk)
    (Finset.single_le_sum
      (fun z' _ => mul_nonneg (Q_step_nonneg G w hw u v z') (K_walk_nonneg G w hw u j z' y))
      (Finset.mem_univ z))

theorem avgWalkEntropy_mono {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x)
    (hEdge : ∃ u v, G.Adj u v)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (j : ℕ) : avgWalkEntropy G w j ≤ avgWalkEntropy G w (j + 1) := by
  have hTpos : 0 < triMass G w := triMass_pos_of_edge_and_commonWeight G w hw hx hEdge hComm
  have hdiff := avgWalkEntropy_sub_eq_avgKL G w hw hx hComm j
  have hnn : 0 ≤ avgWalkEntropy G w (j + 1) - avgWalkEntropy G w j := by
    rw [hdiff]
    refine mul_nonneg (by positivity)
      (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun z _ => ?_)
    split_ifs with huv
    · rcases (Q_step_nonneg G w hw u v z).eq_or_lt with hq0 | hqpos
      · rw [← hq0]; simp
      · have huz : G.Adj u z := by
          by_contra h
          rw [Q_step_eq_zero_of_not_adj_right G w h v] at hqpos
          exact lt_irrefl 0 hqpos
        have hkl : 0 ≤ klDiv (K_walk G w u j z) (K_walk G w u (j + 1) v) :=
          klDiv_nonneg
            (K_walk_isProbVec G w hw hx hComm huz j)
            (K_walk_isProbVec G w hw hx hComm huv (j + 1))
            (fun y hy => K_walk_succ_pos_of_pos G w hw hqpos hy)
        have hwt : 0 ≤ w u * w v * commonWeight G w u v * Q_step G w u v z :=
          mul_nonneg
            (mul_nonneg (mul_nonneg (hw u).le (hw v).le) (commonWeight_nonneg G w hw u v))
            hqpos.le
        exact mul_nonneg hwt hkl
    · exact le_rfl
  linarith

private lemma avgWalkEntropy_mono_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x)
    (hEdge : ∃ u v, G.Adj u v)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) : avgWalkEntropy G w j₁ ≤ avgWalkEntropy G w j₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (avgWalkEntropy_mono G w hw hx hEdge hComm _)

/-! ### Part 5: Escaping-Mass Sets $S_i(v)$, Bad Centers $B_v$, and Upper Bound on $H_R$ -/

/-- Global set $S_i(v)$ containing almost all of the $i$-step local walk mass for all centers
$u \in N_G(v)$ simultaneously. -/
private noncomputable def S_set {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (x : ℝ) (v : V) : ℕ → Finset V
  | 0 => Finset.univ.filter (G.Adj v)
  | i + 1 =>
      let prev := S_set G w x v i
      prev ∪ @Finset.filter V
        (fun y => x⁻¹ ^ (6 : ℕ) / Real.exp x ≤ wSum w (Finset.univ.filter (G.Adj y) ∩ prev))
        (Classical.decPred _) Finset.univ

private lemma mem_S_set_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (x : ℝ) (v y : V) :
    y ∈ S_set G w x v 0 ↔ G.Adj v y := by
  simp [S_set]

private lemma mem_S_set_succ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (x : ℝ) (v : V) (i : ℕ) (y : V) :
    y ∈ S_set G w x v (i + 1) ↔
      y ∈ S_set G w x v i ∨
        x⁻¹ ^ (6 : ℕ) / Real.exp x ≤ wSum w (Finset.univ.filter (G.Adj y) ∩ S_set G w x v i) := by
  simp [S_set]

private lemma wSum_nbhd_eq_nbhdWeight {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (u : V) :
    wSum w (Finset.univ.filter (G.Adj u)) = nbhdWeight G w u := by
  unfold wSum nbhdWeight
  rw [Finset.sum_filter]

private lemma double_count_inter_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {L : ℝ} (hNbhd : ∀ u, nbhdWeight G w u ≤ L) (S : Finset V) :
    ∑ y : V, w y * wSum w (Finset.univ.filter (G.Adj y) ∩ S) ≤ L * wSum w S := by
  have heq :
      ∑ y : V, w y * wSum w (Finset.univ.filter (G.Adj y) ∩ S) =
        ∑ z ∈ S, w z * nbhdWeight G w z := by
    calc ∑ y : V, w y * wSum w (Finset.univ.filter (G.Adj y) ∩ S)
        = ∑ y : V, w y * ∑ z ∈ S, (if G.Adj y z then w z else 0) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            congr 1
            unfold wSum
            rw [← Finset.sum_filter]
            congr 1
            ext z
            simp [Finset.mem_inter, and_comm]
      _ = ∑ y : V, ∑ z ∈ S, (if G.Adj y z then w y * w z else 0) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
      _ = ∑ z ∈ S, ∑ y : V, (if G.Adj y z then w y * w z else 0) := Finset.sum_comm
      _ = ∑ z ∈ S, w z * nbhdWeight G w z := by
            refine Finset.sum_congr rfl fun z _ => ?_
            unfold nbhdWeight
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hyz : G.Adj y z
            · rw [ite_eq_left hyz, ite_eq_left hyz.symm]; ring
            · have hzy : ¬ G.Adj z y := fun h => hyz h.symm
              rw [ite_eq_right hyz, ite_eq_right hzy, mul_zero]
  rw [heq]
  calc ∑ z ∈ S, w z * nbhdWeight G w z
      ≤ ∑ z ∈ S, w z * L :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hNbhd z) (hw z).le
    _ = L * wSum w S := by unfold wSum; rw [← Finset.sum_mul, mul_comm]

private lemma wSum_S_set_succ_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x) (hNbhd : ∀ u, nbhdWeight G w u ≤ Real.exp x)
    (v : V) (i : ℕ) :
    wSum w (S_set G w x v (i + 1)) ≤
      (1 + (Real.exp x) ^ (2 : ℕ) * x ^ (6 : ℕ)) * wSum w (S_set G w x v i) := by
  let prev := S_set G w x v i
  let T : Finset V :=
    @Finset.filter V
      (fun y => x⁻¹ ^ (6 : ℕ) / Real.exp x ≤ wSum w (Finset.univ.filter (G.Adj y) ∩ prev))
      (Classical.decPred _) Finset.univ
  have hT_bound :
      (x⁻¹ ^ (6 : ℕ) / Real.exp x) * wSum w T ≤ Real.exp x * wSum w prev := by
    calc (x⁻¹ ^ (6 : ℕ) / Real.exp x) * wSum w T
        = ∑ y ∈ T, w y * (x⁻¹ ^ (6 : ℕ) / Real.exp x) := by
            unfold wSum; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun y _ => mul_comm _ _
      _ ≤ ∑ y ∈ T, w y * wSum w (Finset.univ.filter (G.Adj y) ∩ prev) := by
            refine Finset.sum_le_sum fun y hy => ?_
            have hcond : x⁻¹ ^ (6 : ℕ) / Real.exp x ≤
                wSum w (Finset.univ.filter (G.Adj y) ∩ prev) := by
              simpa [T] using hy
            exact mul_le_mul_of_nonneg_left hcond (hw y).le
      _ ≤ ∑ y : V, w y * wSum w (Finset.univ.filter (G.Adj y) ∩ prev) := by
            refine Finset.sum_le_univ_sum_of_nonneg fun y => ?_
            exact mul_nonneg (hw y).le (Finset.sum_nonneg fun z _ => (hw z).le)
      _ ≤ Real.exp x * wSum w prev := double_count_inter_le G w hw hNbhd prev
  have hT_le : wSum w T ≤ (Real.exp x) ^ (2 : ℕ) * x ^ (6 : ℕ) * wSum w prev := by
    have hcoeff_pos : 0 < x⁻¹ ^ (6 : ℕ) / Real.exp x :=
      div_pos (pow_pos (inv_pos.mpr hx) 6) (Real.exp_pos x)
    have hmul := mul_le_mul_of_nonneg_left hT_bound
      (mul_nonneg (Real.exp_pos x).le (pow_nonneg hx.le 6))
    have hlhs :
        Real.exp x * x ^ (6 : ℕ) * (x⁻¹ ^ (6 : ℕ) / Real.exp x * wSum w T) = wSum w T := by
      have hexp_ne : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
      have hx_ne : x ≠ 0 := hx.ne'
      rw [inv_pow]
      field_simp
    have hrhs :
        Real.exp x * x ^ (6 : ℕ) * (Real.exp x * wSum w prev) =
          (Real.exp x) ^ (2 : ℕ) * x ^ (6 : ℕ) * wSum w prev := by ring
    linarith
  have hunion : wSum w (S_set G w x v (i + 1)) ≤ wSum w prev + wSum w T := by
    change wSum w (prev ∪ T) ≤ wSum w prev + wSum w T
    unfold wSum
    have h := Finset.sum_union_inter (s₁ := prev) (s₂ := T) (f := w)
    have hinter_nn : 0 ≤ ∑ y ∈ prev ∩ T, w y := Finset.sum_nonneg fun y _ => (hw y).le
    linarith
  linarith

private lemma wSum_S_set_le_exp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 32 ≤ x) (hNbhd : ∀ u, nbhdWeight G w u ≤ Real.exp x)
    (v : V) (i : ℕ) :
    wSum w (S_set G w x v i) ≤ Real.exp (x + 4 * x * (i : ℝ)) := by
  induction i with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, add_zero]
    change wSum w (Finset.univ.filter (G.Adj v)) ≤ Real.exp x
    rw [wSum_nbhd_eq_nbhdWeight]
    exact hNbhd v
  | succ i ih =>
    have hstep := wSum_S_set_succ_le G w hw (by linarith) hNbhd v i
    have hfac := one_add_exp_sq_mul_pow_six_le hx
    have hprev_nn : 0 ≤ wSum w (S_set G w x v i) := Finset.sum_nonneg fun y _ => (hw y).le
    calc wSum w (S_set G w x v (i + 1))
        ≤ (1 + (Real.exp x) ^ (2 : ℕ) * x ^ (6 : ℕ)) * wSum w (S_set G w x v i) := hstep
      _ ≤ Real.exp (4 * x) * wSum w (S_set G w x v i) :=
            mul_le_mul_of_nonneg_right hfac hprev_nn
      _ ≤ Real.exp (4 * x) * Real.exp (x + 4 * x * (i : ℝ)) :=
            mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = Real.exp (x + 4 * x * ((i + 1 : ℕ) : ℝ)) := by
            rw [← Real.exp_add]
            congr 1
            push_cast
            ring

private lemma wSum_S_set_ceil_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 32 ≤ x) (hNbhd : ∀ u, nbhdWeight G w u ≤ Real.exp x)
    (v : V) :
    wSum w (S_set G w x v (Nat.ceil x)) ≤ Real.exp (20 * x ^ (2 : ℕ)) := by
  have hceil_le : ((Nat.ceil x : ℕ) : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hexp_le : x + 4 * x * ((Nat.ceil x : ℕ) : ℝ) ≤ 20 * x ^ (2 : ℕ) := by nlinarith
  exact (wSum_S_set_le_exp G w hw hx hNbhd v (Nat.ceil x)).trans (Real.exp_le_exp.mpr hexp_le)

private lemma K_walk_escape_mass_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x)
    (hNbhd : ∀ u, nbhdWeight G w u ≤ Real.exp x)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (u v : V) (i : ℕ) :
    ∑ y : V, (if y ∉ S_set G w x v i then K_walk G w u i v y else 0) ≤ (i : ℝ) / x ^ (4 : ℕ) := by
  induction i with
  | zero =>
    have hzero :
        ∑ y : V, (if y ∉ S_set G w x v 0 then K_walk G w u 0 v y else 0) = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hy : y ∈ S_set G w x v 0
      · simp [hy]
      · rw [ite_eq_left hy]
        have hvy : ¬ G.Adj v y := by rwa [mem_S_set_zero] at hy
        simp [K_walk, P_step, hvy]
    rw [hzero]
    simp
  | succ i ih =>
    have hsplit :
        ∑ y : V, (if y ∉ S_set G w x v (i + 1) then K_walk G w u (i + 1) v y else 0) =
          (∑ z : V, if z ∉ S_set G w x v i then
              K_walk G w u i v z *
                ∑ y : V, (if y ∉ S_set G w x v (i + 1) then Q_step G w u z y else 0)
            else 0) +
          (∑ y : V, if y ∉ S_set G w x v (i + 1) then
              ∑ z ∈ S_set G w x v i, K_walk G w u i v z * Q_step G w u z y
            else 0) := by
      have hcomm :
          ∑ y : V, (if y ∉ S_set G w x v (i + 1) then K_walk G w u (i + 1) v y else 0) =
            ∑ y : V, ∑ z : V,
              if y ∉ S_set G w x v (i + 1) then
                K_walk G w u i v z * Q_step G w u z y
              else 0 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : y ∉ S_set G w x v (i + 1)
        · simp only [ite_eq_left hy]
          exact K_walk_comm_Q G w u i v y
        · simp [hy]
      rw [hcomm]
      have hpart : ∀ y : V,
          (∑ z : V,
              if y ∉ S_set G w x v (i + 1) then K_walk G w u i v z * Q_step G w u z y else 0) =
          (∑ z : V,
              if z ∉ S_set G w x v i then
                (if y ∉ S_set G w x v (i + 1) then K_walk G w u i v z * Q_step G w u z y else 0)
              else 0) +
          (if y ∉ S_set G w x v (i + 1) then
              ∑ z ∈ S_set G w x v i, K_walk G w u i v z * Q_step G w u z y
            else 0) := fun y => by
        rw [← Finset.sum_add_sum_compl (S_set G w x v i)]
        rw [add_comm]
        congr 1
        · symm
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext z; simp
        · by_cases hy : y ∉ S_set G w x v (i + 1)
          · simp [hy]
          · simp [hy]
      simp_rw [hpart]
      rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : z ∉ S_set G w x v i
      · simp only [ite_eq_left hz, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> ring
      · simp [hz]
    have hterm1 :
        (∑ z : V, if z ∉ S_set G w x v i then
            K_walk G w u i v z *
              ∑ y : V, (if y ∉ S_set G w x v (i + 1) then Q_step G w u z y else 0)
          else 0) ≤ (i : ℝ) / x ^ (4 : ℕ) := by
      calc (∑ z : V, if z ∉ S_set G w x v i then
              K_walk G w u i v z *
                ∑ y : V, (if y ∉ S_set G w x v (i + 1) then Q_step G w u z y else 0)
            else 0)
          ≤ ∑ z : V, if z ∉ S_set G w x v i then K_walk G w u i v z else 0 := by
              refine Finset.sum_le_sum fun z _ => ?_
              by_cases hz : z ∈ S_set G w x v i
              · simp [hz]
              · rw [ite_eq_left hz, ite_eq_left hz]
                have hqle :
                    ∑ y : V, (if y ∉ S_set G w x v (i + 1) then Q_step G w u z y else 0) ≤ 1 := by
                  calc ∑ y : V, (if y ∉ S_set G w x v (i + 1) then Q_step G w u z y else 0)
                      ≤ ∑ y : V, Q_step G w u z y :=
                        Finset.sum_le_sum fun y _ => by
                          by_cases hy : y ∈ S_set G w x v (i + 1)
                          · simp [hy, Q_step_nonneg G w hw u z y]
                          · rw [ite_eq_left hy]
                    _ ≤ 1 := sum_Q_step_le_one G w hw hx hComm u z
                calc K_walk G w u i v z *
                      ∑ y : V, (if y ∉ S_set G w x v (i + 1) then Q_step G w u z y else 0)
                    ≤ K_walk G w u i v z * 1 :=
                      mul_le_mul_of_nonneg_left hqle (K_walk_nonneg G w hw u i v z)
                  _ = K_walk G w u i v z := mul_one _
        _ ≤ (i : ℝ) / x ^ (4 : ℕ) := ih
    have hterm2 :
        (∑ y : V, if y ∉ S_set G w x v (i + 1) then
            ∑ z ∈ S_set G w x v i, K_walk G w u i v z * Q_step G w u z y
          else 0) ≤ 1 / x ^ (4 : ℕ) := by
      have hpt_y : ∀ y : V,
          (if y ∉ S_set G w x v (i + 1) then
              ∑ z ∈ S_set G w x v i, K_walk G w u i v z * Q_step G w u z y
            else 0) ≤
          if G.Adj u y then w y / (x ^ (4 : ℕ) * Real.exp x) else 0 := fun y => by
        by_cases hy : y ∉ S_set G w x v (i + 1)
        · rw [ite_eq_left hy]
          by_cases huy : G.Adj u y
          · rw [ite_eq_left huy]
            have hnot_cond :
                wSum w (Finset.univ.filter (G.Adj y) ∩ S_set G w x v i) <
                  x⁻¹ ^ (6 : ℕ) / Real.exp x := by
              rw [mem_S_set_succ] at hy
              push Not at hy
              exact hy.2
            have hnot_prev : y ∉ S_set G w x v i := by
              rw [mem_S_set_succ] at hy
              push Not at hy
              exact hy.1
            have hinner_le :
                ∑ z ∈ S_set G w x v i, K_walk G w u i v z * Q_step G w u z y ≤
                  x ^ (2 : ℕ) * w y * wSum w (Finset.univ.filter (G.Adj y) ∩ S_set G w x v i) := by
              have hrhs_eq :
                  x ^ (2 : ℕ) * w y * wSum w (Finset.univ.filter (G.Adj y) ∩ S_set G w x v i) =
                    ∑ z ∈ S_set G w x v i, if G.Adj y z then (x * w z) * (x * w y) else 0 := by
                unfold wSum
                have hfilt :
                    Finset.univ.filter (G.Adj y) ∩ S_set G w x v i =
                      (S_set G w x v i).filter (G.Adj y) := by
                  ext z; simp [and_comm]
                rw [hfilt, Finset.sum_filter, Finset.mul_sum]
                refine Finset.sum_congr rfl fun z _ => ?_
                split_ifs <;> ring
              rw [hrhs_eq]
              refine Finset.sum_le_sum fun z hz => ?_
              have hzy_ne : z ≠ y := fun h => hnot_prev (h ▸ hz)
              have hq_le : Q_step G w u z y ≤ if G.Adj y z then x * w y else 0 := by
                unfold Q_step
                by_cases huz : G.Adj u z
                · rw [ite_eq_left huz, ite_eq_right hzy_ne, zero_add]
                  by_cases hyz : G.Adj y z
                  · rw [ite_eq_left hyz]
                    have hp_le := P_step_le_mul_weight G w hw hx hComm u z y
                    have hp_nn := P_step_nonneg G w hw u z y
                    linarith
                  · rw [ite_eq_right hyz]
                    have hzy : ¬ G.Adj z y := fun h => hyz h.symm
                    simp [P_step, hzy]
                · rw [ite_eq_right huz]
                  split_ifs
                  · exact mul_nonneg hx.le (hw y).le
                  · exact le_rfl
              have hk_le := K_walk_le_mul_weight G w hw hx hComm u i v z
              have hk_nn := K_walk_nonneg G w hw u i v z
              have hq_nn := Q_step_nonneg G w hw u z y
              by_cases hyz : G.Adj y z
              · rw [ite_eq_left hyz] at hq_le ⊢
                exact mul_le_mul hk_le hq_le hq_nn (mul_nonneg hx.le (hw z).le)
              · rw [ite_eq_right hyz] at hq_le ⊢
                have hq0 : Q_step G w u z y = 0 := le_antisymm hq_le hq_nn
                rw [hq0, mul_zero]
            calc ∑ z ∈ S_set G w x v i, K_walk G w u i v z * Q_step G w u z y
                ≤ x ^ (2 : ℕ) * w y * wSum w (Finset.univ.filter (G.Adj y) ∩ S_set G w x v i) :=
                  hinner_le
              _ ≤ x ^ (2 : ℕ) * w y * (x⁻¹ ^ (6 : ℕ) / Real.exp x) :=
                  mul_le_mul_of_nonneg_left hnot_cond.le (mul_nonneg (sq_nonneg x) (hw y).le)
              _ = w y / (x ^ (4 : ℕ) * Real.exp x) := by
                  have hx_ne : x ≠ 0 := hx.ne'
                  have hexp_ne : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
                  rw [inv_pow]
                  field_simp
          · rw [ite_eq_right huy]
            have hzero :
                ∑ z ∈ S_set G w x v i, K_walk G w u i v z * Q_step G w u z y = 0 :=
              Finset.sum_eq_zero fun z _ => by
                rw [Q_step_eq_zero_of_not_adj_right G w huy z, mul_zero]
            rw [hzero]
        · rw [ite_eq_right hy]
          split_ifs
          · exact div_nonneg (hw y).le (mul_nonneg (pow_nonneg hx.le 4) (Real.exp_pos x).le)
          · exact le_rfl
      calc (∑ y : V, if y ∉ S_set G w x v (i + 1) then
              ∑ z ∈ S_set G w x v i, K_walk G w u i v z * Q_step G w u z y
            else 0)
          ≤ ∑ y : V, if G.Adj u y then w y / (x ^ (4 : ℕ) * Real.exp x) else 0 :=
            Finset.sum_le_sum fun y _ => hpt_y y
        _ = nbhdWeight G w u / (x ^ (4 : ℕ) * Real.exp x) := by
            unfold nbhdWeight
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun y _ => ?_
            split_ifs <;> simp
        _ ≤ Real.exp x / (x ^ (4 : ℕ) * Real.exp x) :=
            div_le_div_of_nonneg_right (hNbhd u)
              (mul_nonneg (pow_nonneg hx.le 4) (Real.exp_pos x).le)
        _ = 1 / x ^ (4 : ℕ) := by
            have hexp_ne : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
            have hx_ne : x ≠ 0 := hx.ne'
            field_simp
    rw [hsplit]
    have hadd : (i : ℝ) / x ^ (4 : ℕ) + 1 / x ^ (4 : ℕ) = ((i + 1 : ℕ) : ℝ) / x ^ (4 : ℕ) := by
      push_cast; ring
    linarith

/-- Bad centers $B_v = \{u \in N_G(v) : w(N_G(u) \cap S_R(v)) > x^8\}$ for fixed $v$ and $R$. -/
private noncomputable def B_set {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (x : ℝ) (v : V) (R : ℕ) : Finset V :=
  @Finset.filter V
    (fun u => G.Adj v u ∧ x ^ (8 : ℕ) < wSum w (Finset.univ.filter (G.Adj u) ∩ S_set G w x v R))
    (Classical.decPred _) Finset.univ

private lemma mem_B_set {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (x : ℝ) (v : V) (R : ℕ) (u : V) :
    u ∈ B_set G w x v R ↔
      G.Adj v u ∧ x ^ (8 : ℕ) < wSum w (Finset.univ.filter (G.Adj u) ∩ S_set G w x v R) := by
  simp [B_set]

private lemma B_set_subset_nbhd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (x : ℝ) (v : V) (R : ℕ) :
    B_set G w x v R ⊆ Finset.univ.filter (G.Adj v) := by
  intro u hu
  rw [mem_B_set] at hu
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu.1⟩

private lemma wSum_B_set_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {C x : ℝ} (hC : 1 ≤ C) (hx : 32 ≤ x)
    (hCM : CrossMassBound G w C)
    (hNbhd : ∀ u, nbhdWeight G w u ≤ Real.exp x)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (v : V) (hv : ∃ u, G.Adj v u) :
    wSum w (B_set G w x v (Nat.ceil x)) ≤ 21 * C * nbhdWeight G w v / x ^ (6 : ℕ) := by
  have hxpos : 0 < x := by linarith
  set R := Nat.ceil x
  set B := B_set G w x v R
  set Nv := Finset.univ.filter (G.Adj v)
  set SR := S_set G w x v R
  obtain ⟨u₀, hvu₀⟩ := hv
  have hsv_ge : x⁻¹ ≤ nbhdWeight G w v :=
    (hComm v u₀ hvu₀).trans (commonWeight_le_nbhdWeight G w hw v u₀)
  have hsv_pos : 0 < nbhdWeight G w v := lt_of_lt_of_le (inv_pos.mpr hxpos) hsv_ge
  have hcm1 :
      crossMass G w Nv SR ≤ C * gx (20 * x ^ (2 : ℕ)) (nbhdWeight G w v) := by
    have hNv_le : wSum w Nv ≤ Real.exp (20 * x ^ (2 : ℕ)) := by
      rw [wSum_nbhd_eq_nbhdWeight]
      exact (hNbhd v).trans (Real.exp_le_exp.mpr (by nlinarith))
    have hSR_le : wSum w SR ≤ Real.exp (20 * x ^ (2 : ℕ)) :=
      wSum_S_set_ceil_le G w hw hx hNbhd v
    have h := hCM (20 * x ^ (2 : ℕ)) (by nlinarith) Nv SR hNv_le hSR_le
    rwa [wSum_nbhd_eq_nbhdWeight] at h
  have hgx_le : gx (20 * x ^ (2 : ℕ)) (nbhdWeight G w v) ≤ 21 * x ^ (2 : ℕ) * nbhdWeight G w v := by
    unfold gx
    rw [ite_eq_right (not_le.mpr hsv_pos)]
    have hinv_le : 1 / nbhdWeight G w v ≤ x := by
      rw [div_le_iff₀ hsv_pos]
      have := mul_le_mul_of_nonneg_left hsv_ge hxpos.le
      rwa [mul_inv_cancel₀ hxpos.ne'] at this
    have hlog_le : Real.log (1 / nbhdWeight G w v) ≤ x ^ (2 : ℕ) := by
      calc Real.log (1 / nbhdWeight G w v)
          ≤ Real.log x := Real.log_le_log (one_div_pos.mpr hsv_pos) hinv_le
        _ ≤ x / 8 := log_le_div_eight_of_ge_32 hx
        _ ≤ x ^ (2 : ℕ) := by nlinarith
    have hmax_le : max 0 (Real.log (1 / nbhdWeight G w v)) ≤ x ^ (2 : ℕ) :=
      max_le (sq_nonneg x) hlog_le
    nlinarith
  have hlower : x ^ (8 : ℕ) * wSum w B ≤ crossMass G w Nv SR := by
    have hcross_eq :
        crossMass G w Nv SR =
          ∑ u ∈ Nv, w u * wSum w (Finset.univ.filter (G.Adj u) ∩ SR) := by
      unfold crossMass wSum
      refine Finset.sum_congr rfl fun u _ => ?_
      have hfilt : Finset.univ.filter (G.Adj u) ∩ SR = SR.filter (G.Adj u) := by
        ext z; simp [and_comm]
      rw [hfilt, Finset.sum_filter, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
    rw [hcross_eq]
    calc x ^ (8 : ℕ) * wSum w B
        = ∑ u ∈ B, w u * x ^ (8 : ℕ) := by
            unfold wSum; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun u _ => mul_comm _ _
      _ ≤ ∑ u ∈ B, w u * wSum w (Finset.univ.filter (G.Adj u) ∩ SR) := by
            refine Finset.sum_le_sum fun u hu => ?_
            have hgt := ((mem_B_set G w x v R u).mp hu).2
            exact mul_le_mul_of_nonneg_left hgt.le (hw u).le
      _ ≤ ∑ u ∈ Nv, w u * wSum w (Finset.univ.filter (G.Adj u) ∩ SR) :=
            Finset.sum_le_sum_of_subset_of_nonneg (B_set_subset_nbhd G w x v R)
              fun u _ _ => mul_nonneg (hw u).le (Finset.sum_nonneg fun z _ => (hw z).le)
  have h8 : x ^ (8 : ℕ) * wSum w B ≤ 21 * C * x ^ (2 : ℕ) * nbhdWeight G w v := by
    have h1 := mul_le_mul_of_nonneg_left hgx_le (by linarith : 0 ≤ C)
    linarith
  rw [le_div_iff₀ (pow_pos hxpos 6)]
  have h2 : x ^ (2 : ℕ) * (wSum w B * x ^ (6 : ℕ)) ≤ x ^ (2 : ℕ) * (21 * C * nbhdWeight G w v) := by
    have hl : x ^ (2 : ℕ) * (wSum w B * x ^ (6 : ℕ)) = x ^ (8 : ℕ) * wSum w B := by ring
    have hr : x ^ (2 : ℕ) * (21 * C * nbhdWeight G w v) = 21 * C * x ^ (2 : ℕ) * nbhdWeight G w v := by
      ring
    linarith
  exact le_of_mul_le_mul_left h2 (pow_pos hxpos 2)

private lemma bad_center_mass_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {C x : ℝ} (hC : 1 ≤ C) (hx : 32 ≤ x)
    (hCM : CrossMassBound G w C)
    (hNbhd : ∀ u, nbhdWeight G w u ≤ Real.exp x)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (v : V) :
    (∑ u : V, if G.Adj u v ∧ u ∈ B_set G w x v (Nat.ceil x) then
        w u * commonWeight G w u v else 0) ≤
      (E_const C / x ^ (4 : ℕ)) * nbhdTriSum G w v := by
  have hxpos : 0 < x := by linarith
  set R := Nat.ceil x
  set B := B_set G w x v R
  set Nv := Finset.univ.filter (G.Adj v)
  have hlhs_eq :
      (∑ u : V, if G.Adj u v ∧ u ∈ B then w u * commonWeight G w u v else 0) =
        crossMass G w B Nv := by
    have h1 :
        (∑ u : V, if G.Adj u v ∧ u ∈ B then w u * commonWeight G w u v else 0) =
          ∑ u ∈ B, w u * commonWeight G w u v := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hu
      exact ((mem_B_set G w x v R u).mp hu).1.symm
    rw [h1]
    unfold crossMass commonWeight
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    have h2 :
        ∑ z ∈ Nv, (if G.Adj u z then w u * w z else 0) =
          ∑ z : V, if G.Adj v z then (if G.Adj u z then w u * w z else 0) else 0 :=
      Finset.sum_filter (G.Adj v) (fun z => if G.Adj u z then w u * w z else 0)
    rw [h2]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases huvz : G.Adj u z <;> by_cases hvz : G.Adj v z <;> simp [huvz, hvz]
  rw [hlhs_eq]
  by_cases hv : ∃ u, G.Adj v u
  · obtain ⟨u₀, hvu₀⟩ := hv
    have hsv_ge : x⁻¹ ≤ nbhdWeight G w v :=
      (hComm v u₀ hvu₀).trans (commonWeight_le_nbhdWeight G w hw v u₀)
    have hhv_ge : nbhdWeight G w v / x ≤ nbhdTriSum G w v := by
      unfold nbhdTriSum nbhdWeight
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases hvu : G.Adj v u
      · rw [ite_eq_left hvu, ite_eq_left hvu, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (hComm v u hvu) (hw u).le
      · simp [hvu]
    have hB_le : wSum w B ≤ 21 * C * nbhdWeight G w v / x ^ (6 : ℕ) :=
      wSum_B_set_le G w hw hC hx hCM hNbhd hComm v ⟨u₀, hvu₀⟩
    have hB_nn : 0 ≤ wSum w B := Finset.sum_nonneg fun u _ => (hw u).le
    have hB_exp : wSum w B ≤ Real.exp x := by
      calc wSum w B ≤ wSum w Nv :=
            Finset.sum_le_sum_of_subset_of_nonneg (B_set_subset_nbhd G w x v R)
              fun u _ _ => (hw u).le
        _ = nbhdWeight G w v := wSum_nbhd_eq_nbhdWeight G w v
        _ ≤ Real.exp x := hNbhd v
    have hNv_exp : wSum w Nv ≤ Real.exp x := by
      rw [wSum_nbhd_eq_nbhdWeight]
      exact hNbhd v
    have hcm2 : crossMass G w B Nv ≤ C * gx x (wSum w B) :=
      hCM x (by linarith) B Nv hB_exp hNv_exp
    have hgx2 : gx x (wSum w B) ≤ 2 * x * (wSum w B + Real.exp (-x)) := by
      have h1 := gx_le_two_mul_x_mul_max hB_nn (by linarith : 1 ≤ x)
      have hmax : max (wSum w B) (Real.exp (-x)) ≤ wSum w B + Real.exp (-x) :=
        max_le (by linarith [Real.exp_pos (-x)]) (by linarith)
      exact h1.trans (mul_le_mul_of_nonneg_left hmax (by linarith))
    have h2Cx_nn : 0 ≤ 2 * C * x := by positivity
    have htermA :
        2 * C * x * wSum w B ≤ (42 * C ^ (2 : ℕ) / x ^ (4 : ℕ)) * (nbhdWeight G w v / x) := by
      have hx_ne : x ≠ 0 := hxpos.ne'
      have h1 := mul_le_mul_of_nonneg_left hB_le h2Cx_nn
      have h2 :
          2 * C * x * (21 * C * nbhdWeight G w v / x ^ (6 : ℕ)) =
            (42 * C ^ (2 : ℕ) / x ^ (4 : ℕ)) * (nbhdWeight G w v / x) := by
        field_simp
        ring
      linarith
    have htermB :
        2 * C * x * Real.exp (-x) ≤ (2 * C / x ^ (4 : ℕ)) * (nbhdWeight G w v / x) := by
      have hexp7 := exp_neg_le_inv_pow_seven hx
      have hx_ne : x ≠ 0 := hxpos.ne'
      calc 2 * C * x * Real.exp (-x)
          ≤ 2 * C * x * (x ^ (7 : ℕ))⁻¹ :=
            mul_le_mul_of_nonneg_left hexp7 h2Cx_nn
        _ = (2 * C / x ^ (4 : ℕ)) * (x⁻¹ / x) := by field_simp
        _ ≤ (2 * C / x ^ (4 : ℕ)) * (nbhdWeight G w v / x) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsv_ge hxpos.le)
              (div_nonneg (by linarith) (pow_nonneg hxpos.le 4))
    have hE_nonneg : 0 ≤ E_const C / x ^ (4 : ℕ) := by
      unfold E_const
      exact div_nonneg (by nlinarith) (pow_nonneg hxpos.le 4)
    have hcomb :
        crossMass G w B Nv ≤ (E_const C / x ^ (4 : ℕ)) * (nbhdWeight G w v / x) := by
      have h1 : C * gx x (wSum w B) ≤ 2 * C * x * wSum w B + 2 * C * x * Real.exp (-x) := by
        have := mul_le_mul_of_nonneg_left hgx2 (by linarith : 0 ≤ C)
        linarith
      have hE_split :
          (E_const C / x ^ (4 : ℕ)) * (nbhdWeight G w v / x) =
            (42 * C ^ (2 : ℕ) / x ^ (4 : ℕ)) * (nbhdWeight G w v / x) +
              (2 * C / x ^ (4 : ℕ)) * (nbhdWeight G w v / x) := by
        unfold E_const; ring
      linarith
    exact hcomb.trans (mul_le_mul_of_nonneg_left hhv_ge hE_nonneg)
  · push Not at hv
    have hB_empty : B = ∅ := by
      ext u
      simp only [Finset.notMem_empty, iff_false]
      intro hu
      exact hv u ((mem_B_set G w x v R u).mp hu).1
    have hcross0 : crossMass G w B Nv = 0 := by simp [crossMass, hB_empty]
    have htri_nn : 0 ≤ nbhdTriSum G w v := by
      unfold nbhdTriSum
      refine Finset.sum_nonneg fun u _ => ?_
      split_ifs
      · exact mul_nonneg (hw u).le (commonWeight_nonneg G w hw v u)
      · exact le_rfl
    have hE_nonneg : 0 ≤ E_const C / x ^ (4 : ℕ) := by
      unfold E_const
      exact div_nonneg (by nlinarith) (pow_nonneg hxpos.le 4)
    rw [hcross0]
    exact mul_nonneg hE_nonneg htri_nn

private lemma weightedEntropy_K_walk_le_x {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x)
    (hNbhd : ∀ u, nbhdWeight G w u ≤ Real.exp x)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    {u v : V} (huv : G.Adj u v) (j : ℕ) :
    weightedEntropy w (K_walk G w u j v) ≤ x := by
  have hsupp : ∀ y : V, 0 < K_walk G w u j v y → y ∈ Finset.univ.filter (G.Adj u) := fun y hy =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ y, (K_walk_support G w hy).2⟩
  obtain ⟨hpos, hle⟩ :=
    weightedEntropy_le_log_weight (K_walk_isProbVec G w hw hx hComm huv j) hw hsupp
  have hsum_eq : ∑ y ∈ Finset.univ.filter (G.Adj u), w y = nbhdWeight G w u :=
    wSum_nbhd_eq_nbhdWeight G w u
  rw [hsum_eq] at hpos hle
  calc weightedEntropy w (K_walk G w u j v)
      ≤ Real.log (nbhdWeight G w u) := hle
    _ ≤ Real.log (Real.exp x) := Real.log_le_log hpos (hNbhd u)
    _ = x := Real.log_exp x

private lemma weightedEntropy_K_walk_good_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 32 ≤ x)
    (hNbhd : ∀ u, nbhdWeight G w u ≤ Real.exp x)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    {u v : V} (huv : G.Adj u v)
    (hgood : u ∉ B_set G w x v (Nat.ceil x)) :
    weightedEntropy w (K_walk G w u (Nat.ceil x) v) ≤
      Real.log 2 + 8 * Real.log x + ((Nat.ceil x : ℕ) : ℝ) / x ^ (3 : ℕ) := by
  have hxpos : 0 < x := by linarith
  set R := Nat.ceil x
  set α := {y : V // G.Adj u y}
  let w' : α → ℝ := fun y => w y.1
  let a' : α → ℝ := fun y => K_walk G w u R v y.1
  let D' : Finset α := Finset.univ.filter (fun y : α => y.1 ∈ S_set G w x v R)
  have hsum_sub_filter : ∀ (f : V → ℝ),
      ∑ y : α, f y.1 = ∑ y ∈ Finset.univ.filter (G.Adj u), f y := fun f =>
    Finset.sum_bij (fun (y : α) _ => y.1)
      (fun y _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hsum_sub : ∀ (f : V → ℝ), (∀ y, ¬ G.Adj u y → f y = 0) →
      ∑ y : α, f y.1 = ∑ y : V, f y := fun f hf => by
    rw [hsum_sub_filter]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (G.Adj u) f]
    have hzero : ∑ y ∈ Finset.univ.filter (fun y => ¬ G.Adj u y), f y = 0 :=
      Finset.sum_eq_zero fun y hy => hf y (Finset.mem_filter.mp hy).2
    linarith
  have ha' : IsProbVec a' := by
    refine ⟨fun y => K_walk_nonneg G w hw u R v y.1, ?_⟩
    have h1 := hsum_sub (K_walk G w u R v) fun y hy => K_walk_eq_zero_of_not_adj_right G w hy R v
    rw [h1]
    exact (K_walk_isProbVec G w hw hxpos hComm huv R).2
  have hent_eq : weightedEntropy w' a' = weightedEntropy w (K_walk G w u R v) := by
    unfold weightedEntropy
    exact hsum_sub (fun y => K_walk G w u R v y * Real.log (w y / K_walk G w u R v y))
      fun y hy => by rw [K_walk_eq_zero_of_not_adj_right G w hy R v, zero_mul]
  have hWAll : ∑ y : α, w' y ≤ Real.exp x := by
    have h1 : ∑ y : α, w' y = nbhdWeight G w u := by
      change ∑ y : α, w y.1 = nbhdWeight G w u
      rw [hsum_sub_filter, ← wSum_nbhd_eq_nbhdWeight]
      rfl
    rw [h1]
    exact hNbhd u
  have hWD : ∑ y ∈ D', w' y ≤ x ^ (8 : ℕ) := by
    have h1 : ∑ y ∈ D', w' y = wSum w (Finset.univ.filter (G.Adj u) ∩ S_set G w x v R) := by
      dsimp only [D', w']
      rw [Finset.sum_filter]
      have hsub :
          ∑ y : α, (if y.1 ∈ S_set G w x v R then w y.1 else 0) =
            ∑ y ∈ Finset.univ.filter (G.Adj u), if y ∈ S_set G w x v R then w y else 0 :=
        hsum_sub_filter (fun y => if y ∈ S_set G w x v R then w y else 0)
      rw [hsub, ← Finset.sum_filter]
      unfold wSum
      congr 1
    rw [h1]
    rw [mem_B_set] at hgood
    push Not at hgood
    exact hgood huv.symm
  have hδ_le : ∑ y ∈ D'ᶜ, a' y ≤ (R : ℝ) / x ^ (4 : ℕ) := by
    have h1 :
        ∑ y ∈ D'ᶜ, a' y =
          ∑ y : V, if y ∉ S_set G w x v R then K_walk G w u R v y else 0 := by
      have hc : D'ᶜ = Finset.univ.filter (fun y : α => y.1 ∉ S_set G w x v R) := by
        ext y; simp [D']
      rw [hc, Finset.sum_filter]
      exact hsum_sub (fun y => if y ∉ S_set G w x v R then K_walk G w u R v y else 0)
        fun y hy => by
          rw [K_walk_eq_zero_of_not_adj_right G w hy R v]
          simp
    rw [h1]
    exact K_walk_escape_mass_le G w hw hxpos hNbhd hComm u v R
  have hsplit := weightedEntropy_split_le ha' (fun y => hw y.1)
    (pow_pos hxpos 8) (Real.exp_pos x) hWD hWAll
  rw [hent_eq, Real.log_pow, Real.log_exp] at hsplit
  set δ := ∑ y ∈ D'ᶜ, a' y
  have hδ_nn : 0 ≤ δ := Finset.sum_nonneg fun y _ => ha'.1 y
  have hlogx_nn : 0 ≤ Real.log x := by linarith [three_le_log_of_ge_32 hx]
  have hterm1 : (1 - δ) * ((8 : ℕ) * Real.log x) ≤ 8 * Real.log x := by
    push_cast
    nlinarith
  have hterm2 : δ * x ≤ (R : ℝ) / x ^ (3 : ℕ) := by
    calc δ * x ≤ ((R : ℝ) / x ^ (4 : ℕ)) * x := mul_le_mul_of_nonneg_right hδ_le hxpos.le
      _ = (R : ℝ) / x ^ (3 : ℕ) := by
          have hx_ne : x ≠ 0 := hxpos.ne'
          field_simp
  linarith

theorem avgWalkEntropy_le_A_const {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {C x : ℝ} (hC : 1 ≤ C) (hx : 32 ≤ x)
    (hCM : CrossMassBound G w C)
    (hEdge : ∃ u v, G.Adj u v)
    (hNbhd : ∀ u, nbhdWeight G w u ≤ Real.exp x)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v) :
    avgWalkEntropy G w (Nat.ceil x) ≤ A_const C * Real.log x := by
  have hxpos : 0 < x := by linarith
  have hTpos : 0 < triMass G w := triMass_pos_of_edge_and_commonWeight G w hw hxpos hEdge hComm
  have h6Tpos : 0 < 6 * triMass G w := by linarith
  set R := Nat.ceil x
  set c0 := Real.log 2 + 8 * Real.log x + (R : ℝ) / x ^ (3 : ℕ)
  have hc0_nn : 0 ≤ c0 := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlogx : 0 ≤ Real.log x := by linarith [three_le_log_of_ge_32 hx]
    have hR : 0 ≤ (R : ℝ) / x ^ (3 : ℕ) := div_nonneg (Nat.cast_nonneg R) (pow_nonneg hxpos.le 3)
    linarith
  have hpt : ∀ u v : V, G.Adj u v →
      weightedEntropy w (K_walk G w u R v) ≤
        c0 + (if u ∈ B_set G w x v R then x else 0) := fun u v huv => by
    by_cases hbad : u ∈ B_set G w x v R
    · rw [ite_eq_left hbad]
      have := weightedEntropy_K_walk_le_x G w hw hxpos hNbhd hComm huv R
      linarith
    · rw [ite_eq_right hbad, add_zero]
      exact weightedEntropy_K_walk_good_le G w hw hx hNbhd hComm huv hbad
  have hsum_le :
      (∑ u : V, ∑ v : V,
          if G.Adj u v then
            w u * w v * commonWeight G w u v * weightedEntropy w (K_walk G w u R v)
          else 0) ≤
        c0 * (6 * triMass G w) +
          x * ∑ v : V, w v *
            ∑ u : V, if G.Adj u v ∧ u ∈ B_set G w x v R then w u * commonWeight G w u v else 0 := by
    have h1 :
        (∑ u : V, ∑ v : V,
            if G.Adj u v then
              w u * w v * commonWeight G w u v * weightedEntropy w (K_walk G w u R v)
            else 0) ≤
          ∑ u : V, ∑ v : V,
            ((if G.Adj u v then w u * w v * commonWeight G w u v * c0 else 0) +
              (if G.Adj u v ∧ u ∈ B_set G w x v R then
                w u * w v * commonWeight G w u v * x else 0)) := by
      refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
      by_cases huv : G.Adj u v
      · have hwt_nn : 0 ≤ w u * w v * commonWeight G w u v :=
          mul_nonneg (mul_nonneg (hw u).le (hw v).le) (commonWeight_nonneg G w hw u v)
        have hmul := mul_le_mul_of_nonneg_left (hpt u v huv) hwt_nn
        by_cases hbad : u ∈ B_set G w x v R
        · rw [ite_eq_left huv, ite_eq_left huv, ite_eq_left ⟨huv, hbad⟩]
          rw [ite_eq_left hbad] at hmul
          linarith
        · rw [ite_eq_left huv, ite_eq_left huv, ite_eq_right (fun h => hbad h.2), add_zero]
          rw [ite_eq_right hbad, add_zero] at hmul
          exact hmul
      · simp [huv]
    have hsplit :
        (∑ u : V, ∑ v : V,
            ((if G.Adj u v then w u * w v * commonWeight G w u v * c0 else 0) +
              (if G.Adj u v ∧ u ∈ B_set G w x v R then
                w u * w v * commonWeight G w u v * x else 0))) =
        (∑ u : V, ∑ v : V, if G.Adj u v then w u * w v * commonWeight G w u v * c0 else 0) +
        (∑ u : V, ∑ v : V, if G.Adj u v ∧ u ∈ B_set G w x v R then
            w u * w v * commonWeight G w u v * x else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_add_distrib
    have hpart1 :
        (∑ u : V, ∑ v : V, if G.Adj u v then w u * w v * commonWeight G w u v * c0 else 0) =
          c0 * (6 * triMass G w) := by
      have h6T :
          6 * triMass G w =
            ∑ u : V, ∑ v : V, if G.Adj u v then w u * w v * commonWeight G w u v else 0 := by
        have := sum_edge_commonWeight_eq G w
        linarith
      rw [h6T, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> ring
    have hpart2 :
        (∑ u : V, ∑ v : V, if G.Adj u v ∧ u ∈ B_set G w x v R then
            w u * w v * commonWeight G w u v * x else 0) =
          x * ∑ v : V, w v *
            ∑ u : V, if G.Adj u v ∧ u ∈ B_set G w x v R then w u * commonWeight G w u v else 0 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs <;> ring
    linarith
  have hbad_sum :
      (∑ v : V, w v *
          ∑ u : V, if G.Adj u v ∧ u ∈ B_set G w x v R then w u * commonWeight G w u v else 0) ≤
        (E_const C / x ^ (4 : ℕ)) * (6 * triMass G w) := by
    calc (∑ v : V, w v *
            ∑ u : V, if G.Adj u v ∧ u ∈ B_set G w x v R then w u * commonWeight G w u v else 0)
        ≤ ∑ v : V, w v * ((E_const C / x ^ (4 : ℕ)) * nbhdTriSum G w v) :=
          Finset.sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_left
              (bad_center_mass_le G w hw hC hx hCM hNbhd hComm v) (hw v).le
      _ = (E_const C / x ^ (4 : ℕ)) * ∑ v : V, w v * nbhdTriSum G w v := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by ring
      _ = (E_const C / x ^ (4 : ℕ)) * (6 * triMass G w) := by rw [sum_nbhdTriSum_eq G w]
  have havg_le : avgWalkEntropy G w R ≤ c0 + E_const C / x ^ (3 : ℕ) := by
    unfold avgWalkEntropy
    rw [one_div, ← div_eq_inv_mul, div_le_iff₀ h6Tpos]
    have hmul := mul_le_mul_of_nonneg_left hbad_sum hxpos.le
    have hsimp :
        x * ((E_const C / x ^ (4 : ℕ)) * (6 * triMass G w)) =
          (E_const C / x ^ (3 : ℕ)) * (6 * triMass G w) := by
      have hx_ne : x ≠ 0 := hxpos.ne'
      field_simp
    linarith
  have hlog_ge : 3 ≤ Real.log x := three_le_log_of_ge_32 hx
  have hlog2 : Real.log 2 ≤ 1 := log_two_le_one
  have hx2 : x ^ (2 : ℕ) ≥ 32 * 32 := by nlinarith
  have hx3 : x ^ (3 : ℕ) ≥ 32 * x ^ (2 : ℕ) := by
    have : x ^ (3 : ℕ) = x * x ^ (2 : ℕ) := by ring
    nlinarith
  have hR_le : (R : ℝ) / x ^ (3 : ℕ) ≤ 1 := by
    have hR_ub : (R : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    rw [div_le_one (pow_pos hxpos 3)]
    nlinarith
  have hE_le : E_const C / x ^ (3 : ℕ) ≤ E_const C * Real.log x := by
    have hE_nn : 0 ≤ E_const C := by unfold E_const; nlinarith
    have hinv : 1 / x ^ (3 : ℕ) ≤ Real.log x := by
      have h1 : 1 / x ^ (3 : ℕ) ≤ 1 := by
        rw [div_le_one (pow_pos hxpos 3)]
        nlinarith
      linarith
    have := mul_le_mul_of_nonneg_left hinv hE_nn
    simpa [div_eq_mul_inv] using this
  have hfinal : c0 + E_const C / x ^ (3 : ℕ) ≤ A_const C * Real.log x := by
    unfold A_const
    dsimp only [c0]
    linarith
  exact havg_le.trans hfinal

/-! ### Part 6: Ordered-Triangle TV Bound and Lemma 4.1 (`exists_smooth_walk_index`) -/

private lemma avgTriTV_le_two_mul_avgQTV {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x)
    (hEdge : ∃ u v, G.Adj u v)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (j : ℕ) :
    avgTriTV G w j ≤
      2 * ((1 / (6 * triMass G w)) * ∑ u : V, ∑ v : V, ∑ z : V,
        if G.Adj u v then
          w u * w v * commonWeight G w u v * Q_step G w u v z *
            tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v)
        else 0) := by
  have hTpos : 0 < triMass G w := triMass_pos_of_edge_and_commonWeight G w hw hx hEdge hComm
  have hinner : ∀ u v : V,
      (∑ z : V, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then
          w u * w v * w z * tvDist (K_walk G w u j v) (K_walk G w u j z)
        else 0) ≤
      2 * ∑ z : V, if G.Adj u v then
          w u * w v * commonWeight G w u v * Q_step G w u v z *
            tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v)
        else 0 := fun u v => by
    by_cases huv : G.Adj u v
    · have hcpos : 0 < commonWeight G w u v := lt_of_lt_of_le (inv_pos.mpr hx) (hComm u v huv)
      have hP_weight : ∀ z : V,
          (if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z else 0) =
            w u * w v * commonWeight G w u v * P_step G w u v z := fun z => by
        unfold P_step
        by_cases hvz : G.Adj v z <;> by_cases huz : G.Adj u z
        · simp only [huv, hvz, huz, and_self, ↓reduceIte]
          have hcne : commonWeight G w u v ≠ 0 := hcpos.ne'
          field_simp
        · simp [huv, hvz, huz]
        · simp [huv, hvz, huz]
        · simp [huv, hvz, huz]
      have htri :
          (∑ z : V, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then
              w u * w v * w z * tvDist (K_walk G w u j v) (K_walk G w u j z)
            else 0) ≤
          (∑ z : V, w u * w v * commonWeight G w u v * P_step G w u v z *
              tvDist (K_walk G w u j v) (K_walk G w u (j + 1) v)) +
          (∑ z : V, w u * w v * commonWeight G w u v * P_step G w u v z *
              tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun z _ => ?_
        have hwt_eq :
            (if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then
                w u * w v * w z * tvDist (K_walk G w u j v) (K_walk G w u j z)
              else 0) =
            w u * w v * commonWeight G w u v * P_step G w u v z *
              tvDist (K_walk G w u j v) (K_walk G w u j z) := by
          have := hP_weight z
          by_cases h : G.Adj u v ∧ G.Adj v z ∧ G.Adj u z
          · rw [ite_eq_left h] at this ⊢
            rw [← this]
          · rw [ite_eq_right h] at this ⊢
            rw [← this, zero_mul]
        rw [hwt_eq, ← mul_add]
        have hwt_nn : 0 ≤ w u * w v * commonWeight G w u v * P_step G w u v z :=
          mul_nonneg
            (mul_nonneg (mul_nonneg (hw u).le (hw v).le) hcpos.le)
            (P_step_nonneg G w hw u v z)
        have hd := tvDist_triangle (K_walk G w u j v) (K_walk G w u (j + 1) v) (K_walk G w u j z)
        rw [tvDist_comm (K_walk G w u (j + 1) v) (K_walk G w u j z)] at hd
        exact mul_le_mul_of_nonneg_left hd hwt_nn
      have hfirst :
          (∑ z : V, w u * w v * commonWeight G w u v * P_step G w u v z *
              tvDist (K_walk G w u j v) (K_walk G w u (j + 1) v)) =
          ∑ z : V, w u * w v * commonWeight G w u v * (if v = z then (1 : ℝ) else 0) *
              tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v) := by
        have hl :
            (∑ z : V, w u * w v * commonWeight G w u v * P_step G w u v z *
                tvDist (K_walk G w u j v) (K_walk G w u (j + 1) v)) =
              w u * w v * commonWeight G w u v * (∑ z : V, P_step G w u v z) *
                tvDist (K_walk G w u j v) (K_walk G w u (j + 1) v) := by
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [hl, (P_step_isProbVec G w hw hx hComm huv).2, mul_one]
        have hr :
            (∑ z : V, w u * w v * commonWeight G w u v * (if v = z then (1 : ℝ) else 0) *
                tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v)) =
              ∑ z : V, if v = z then
                w u * w v * commonWeight G w u v *
                  tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v)
              else 0 :=
          Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
        rw [hr]
        simp
      have hcombine :
          (∑ z : V, w u * w v * commonWeight G w u v * (if v = z then (1 : ℝ) else 0) *
              tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v)) +
          (∑ z : V, w u * w v * commonWeight G w u v * P_step G w u v z *
              tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v)) =
          2 * ∑ z : V, if G.Adj u v then
              w u * w v * commonWeight G w u v * Q_step G w u v z *
                tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v)
            else 0 := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        simp only [Q_step, ite_eq_left huv]
        split_ifs <;> ring
      linarith
    · simp [huv]
  unfold avgTriTV
  calc (1 / (6 * triMass G w)) * ∑ u : V, ∑ v : V, ∑ z : V,
          (if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then
            w u * w v * w z * tvDist (K_walk G w u j v) (K_walk G w u j z)
          else 0)
      ≤ (1 / (6 * triMass G w)) * ∑ u : V, ∑ v : V,
          (2 * ∑ z : V, if G.Adj u v then
            w u * w v * commonWeight G w u v * Q_step G w u v z *
              tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v)
          else 0) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hinner u v)
          (by positivity)
    _ = 2 * ((1 / (6 * triMass G w)) * ∑ u : V, ∑ v : V, ∑ z : V,
          if G.Adj u v then
            w u * w v * commonWeight G w u v * Q_step G w u v z *
              tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v)
          else 0) := by
        have hpull :
            (∑ u : V, ∑ v : V, 2 * ∑ z : V, if G.Adj u v then
                w u * w v * commonWeight G w u v * Q_step G w u v z *
                  tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v)
              else 0) =
            2 * ∑ u : V, ∑ v : V, ∑ z : V, if G.Adj u v then
                w u * w v * commonWeight G w u v * Q_step G w u v z *
                  tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v)
              else 0 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum ..).symm
        rw [hpull]
        ring

private lemma avgQTV_le_sqrt_entropy_inc {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x)
    (hEdge : ∃ u v, G.Adj u v)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (j : ℕ) :
    ((1 / (6 * triMass G w)) * ∑ u : V, ∑ v : V, ∑ z : V,
      if G.Adj u v then
        w u * w v * commonWeight G w u v * Q_step G w u v z *
          tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v)
      else 0) ≤
    Real.sqrt (avgWalkEntropy G w (j + 1) - avgWalkEntropy G w j) := by
  have hTpos : 0 < triMass G w := triMass_pos_of_edge_and_commonWeight G w hw hx hEdge hComm
  have h6Tpos : 0 < 6 * triMass G w := by linarith
  let μQ : V × V × V → ℝ := fun t =>
    (1 / (6 * triMass G w)) *
      (if G.Adj t.1 t.2.1 then
        w t.1 * w t.2.1 * commonWeight G w t.1 t.2.1 * Q_step G w t.1 t.2.1 t.2.2
      else 0)
  let d : V × V × V → ℝ := fun t =>
    tvDist (K_walk G w t.1 j t.2.2) (K_walk G w t.1 (j + 1) t.2.1)
  have hμQ_nn : ∀ t : V × V × V, 0 ≤ μQ t := fun t => by
    dsimp only [μQ]
    refine mul_nonneg (by positivity) ?_
    split_ifs
    · exact mul_nonneg
        (mul_nonneg (mul_nonneg (hw t.1).le (hw t.2.1).le) (commonWeight_nonneg G w hw t.1 t.2.1))
        (Q_step_nonneg G w hw t.1 t.2.1 t.2.2)
    · exact le_rfl
  have hμQ_sum : ∑ t : V × V × V, μQ t = 1 := by
    simp only [μQ, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    have hinner : ∀ u v : V,
        (∑ z : V, if G.Adj u v then
            w u * w v * commonWeight G w u v * Q_step G w u v z else 0) =
          if G.Adj u v then w u * w v * commonWeight G w u v else 0 := fun u v => by
      by_cases huv : G.Adj u v
      · simp only [ite_eq_left huv, ← Finset.mul_sum, (Q_step_isProbVec G w hw hx hComm huv).2,
          mul_one]
      · simp [huv]
    have hsum :
        (∑ u : V, ∑ v : V, ∑ z : V, if G.Adj u v then
            w u * w v * commonWeight G w u v * Q_step G w u v z else 0) = 6 * triMass G w := by
      simp_rw [hinner]
      have := sum_edge_commonWeight_eq G w
      linarith
    rw [hsum]
    field_simp
  have hlhs_eq :
      ((1 / (6 * triMass G w)) * ∑ u : V, ∑ v : V, ∑ z : V,
        if G.Adj u v then
          w u * w v * commonWeight G w u v * Q_step G w u v z *
            tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v)
        else 0) = ∑ t : V × V × V, μQ t * d t := by
    simp only [μQ, d, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> ring
  have hrhs_eq :
      avgWalkEntropy G w (j + 1) - avgWalkEntropy G w j =
        ∑ t : V × V × V, μQ t * klDiv (K_walk G w t.1 j t.2.2) (K_walk G w t.1 (j + 1) t.2.1) := by
    rw [avgWalkEntropy_sub_eq_avgKL G w hw hx hComm j]
    simp only [μQ, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun t : V × V × V => Real.sqrt (μQ t))
    (fun t : V × V × V => Real.sqrt (μQ t) * d t)
  have hleft_cs :
      ∑ t : V × V × V, Real.sqrt (μQ t) * (Real.sqrt (μQ t) * d t) =
        ∑ t : V × V × V, μQ t * d t := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hμQ_nn t)]
  have hsq1 : ∑ t : V × V × V, Real.sqrt (μQ t) ^ (2 : ℕ) = 1 := by
    calc ∑ t : V × V × V, Real.sqrt (μQ t) ^ (2 : ℕ)
        = ∑ t : V × V × V, μQ t := Finset.sum_congr rfl fun t _ => Real.sq_sqrt (hμQ_nn t)
      _ = 1 := hμQ_sum
  have hsq2 :
      ∑ t : V × V × V, (Real.sqrt (μQ t) * d t) ^ (2 : ℕ) ≤
        ∑ t : V × V × V, μQ t * klDiv (K_walk G w t.1 j t.2.2) (K_walk G w t.1 (j + 1) t.2.1) := by
    refine Finset.sum_le_sum fun t _ => ?_
    rw [mul_pow, Real.sq_sqrt (hμQ_nn t)]
    rcases (hμQ_nn t).eq_or_lt with hμ0 | hμpos
    · rw [← hμ0]; simp
    · have huv : G.Adj t.1 t.2.1 := by
        by_contra h
        simp [μQ, h] at hμpos
      have hqpos : 0 < Q_step G w t.1 t.2.1 t.2.2 := by
        by_contra h
        push Not at h
        have hq0 : Q_step G w t.1 t.2.1 t.2.2 = 0 :=
          le_antisymm h (Q_step_nonneg G w hw t.1 t.2.1 t.2.2)
        simp [μQ, huv, hq0] at hμpos
      have huz : G.Adj t.1 t.2.2 := by
        by_contra h
        rw [Q_step_eq_zero_of_not_adj_right G w h t.2.1] at hqpos
        exact lt_irrefl 0 hqpos
      have hp_z := K_walk_isProbVec G w hw hx hComm huz j
      have hp_v := K_walk_isProbVec G w hw hx hComm huv (j + 1)
      have hab : ∀ y, 0 < K_walk G w t.1 j t.2.2 y → 0 < K_walk G w t.1 (j + 1) t.2.1 y :=
        fun y hy => K_walk_succ_pos_of_pos G w hw hqpos hy
      have htv_le : d t ≤ Real.sqrt (klDiv (K_walk G w t.1 j t.2.2) (K_walk G w t.1 (j + 1) t.2.1)) :=
        tvDist_le_sqrt_klDiv hp_z hp_v hab
      have hkl_nn : 0 ≤ klDiv (K_walk G w t.1 j t.2.2) (K_walk G w t.1 (j + 1) t.2.1) :=
        klDiv_nonneg hp_z hp_v hab
      have hd_sq : d t ^ (2 : ℕ) ≤ klDiv (K_walk G w t.1 j t.2.2) (K_walk G w t.1 (j + 1) t.2.1) := by
        calc d t ^ (2 : ℕ)
            ≤ Real.sqrt (klDiv (K_walk G w t.1 j t.2.2) (K_walk G w t.1 (j + 1) t.2.1)) ^ (2 : ℕ) :=
              pow_le_pow_left₀ (tvDist_nonneg _ _) htv_le 2
          _ = klDiv (K_walk G w t.1 j t.2.2) (K_walk G w t.1 (j + 1) t.2.1) :=
              Real.sq_sqrt hkl_nn
      exact mul_le_mul_of_nonneg_left hd_sq hμpos.le
  rw [hlhs_eq, hrhs_eq]
  rw [hleft_cs, hsq1, one_mul] at hcs
  exact Real.le_sqrt_of_sq_le (hcs.trans hsq2)

/-- **Lemma 4.1 (Smoothing the local walks)**: under the cross-mass bound with constant $C \ge 1$,
neighborhood weight bound $w(N_G(u)) \le e^x$, and common-neighbor lower bound
$c_{uv} \ge x^{-1}$ for $x \ge 32$, there exists a walk index $j < \lceil x \rceil$ with
$H_j \le A_C \log x$ and ordered-triangle-averaged total variation distance at most
$B_C \sqrt{(\log x) / x}$. -/
theorem exists_smooth_walk_index
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {C x : ℝ} (hC : 1 ≤ C) (hx : 32 ≤ x)
    (hCM : CrossMassBound G w C)
    (hEdge : ∃ u v, G.Adj u v)
    (hNbhd : ∀ u, nbhdWeight G w u ≤ Real.exp x)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v) :
    ∃ j : ℕ, j < Nat.ceil x ∧
      avgWalkEntropy G w j ≤ A_const C * Real.log x ∧
      avgTriTV G w j ≤ B_const C * Real.sqrt (Real.log x / x) := by
  have hxpos : 0 < x := by linarith
  set R := Nat.ceil x
  have hR_ge_x : x ≤ (R : ℝ) := Nat.le_ceil x
  have hR_pos : 0 < R := by
    have : (0 : ℝ) < (R : ℝ) := lt_of_lt_of_le hxpos hR_ge_x
    exact Nat.cast_pos.mp this
  have htele :
      ∑ j ∈ Finset.range R, (avgWalkEntropy G w (j + 1) - avgWalkEntropy G w j) =
        avgWalkEntropy G w R - avgWalkEntropy G w 0 :=
    Finset.sum_range_sub (avgWalkEntropy G w) R
  have hHR := avgWalkEntropy_le_A_const G w hw hC hx hCM hEdge hNbhd hComm
  have hH0 := avgWalkEntropy_ge_neg_log G w hw hxpos hEdge hComm 0
  have hsum_le :
      ∑ j ∈ Finset.range R, (avgWalkEntropy G w (j + 1) - avgWalkEntropy G w j) ≤
        (A_const C + 1) * Real.log x := by
    linarith
  have hex :
      ∃ j ∈ Finset.range R,
        (R : ℝ) * (avgWalkEntropy G w (j + 1) - avgWalkEntropy G w j) ≤
          (A_const C + 1) * Real.log x := by
    by_contra h
    push Not at h
    have hgt :
        ∑ _j ∈ Finset.range R, ((A_const C + 1) * Real.log x / (R : ℝ)) <
          ∑ j ∈ Finset.range R, (avgWalkEntropy G w (j + 1) - avgWalkEntropy G w j) := by
      refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hR_pos.ne') fun j hj => ?_
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hR_pos)]
      have := h j hj
      linarith
    have hconst :
        ∑ _j ∈ Finset.range R, ((A_const C + 1) * Real.log x / (R : ℝ)) =
          (A_const C + 1) * Real.log x := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hRne : (R : ℝ) ≠ 0 := (Nat.cast_pos.mpr hR_pos).ne'
      field_simp
    linarith
  obtain ⟨j, hj_mem, hj_bound⟩ := hex
  have hj_lt : j < R := Finset.mem_range.mp hj_mem
  have hinc_nn : 0 ≤ avgWalkEntropy G w (j + 1) - avgWalkEntropy G w j := by
    linarith [avgWalkEntropy_mono G w hw hxpos hEdge hComm j]
  have hinc_le :
      avgWalkEntropy G w (j + 1) - avgWalkEntropy G w j ≤
        (A_const C + 1) * (Real.log x / x) := by
    have hxmul :
        x * (avgWalkEntropy G w (j + 1) - avgWalkEntropy G w j) ≤
          (A_const C + 1) * Real.log x :=
      (mul_le_mul_of_nonneg_right hR_ge_x hinc_nn).trans hj_bound
    rw [mul_div_assoc', le_div_iff₀ hxpos]
    linarith
  have hHj_le : avgWalkEntropy G w j ≤ A_const C * Real.log x :=
    (avgWalkEntropy_mono_le G w hw hxpos hEdge hComm hj_lt.le).trans hHR
  have hTV_le : avgTriTV G w j ≤ B_const C * Real.sqrt (Real.log x / x) := by
    have h1 := avgTriTV_le_two_mul_avgQTV G w hw hxpos hEdge hComm j
    have h2 := avgQTV_le_sqrt_entropy_inc G w hw hxpos hEdge hComm j
    have hA_nn : 0 ≤ A_const C + 1 := by
      unfold A_const E_const
      nlinarith
    have h3 :
        Real.sqrt (avgWalkEntropy G w (j + 1) - avgWalkEntropy G w j) ≤
          Real.sqrt (A_const C + 1) * Real.sqrt (Real.log x / x) := by
      calc Real.sqrt (avgWalkEntropy G w (j + 1) - avgWalkEntropy G w j)
          ≤ Real.sqrt ((A_const C + 1) * (Real.log x / x)) := Real.sqrt_le_sqrt hinc_le
        _ = Real.sqrt (A_const C + 1) * Real.sqrt (Real.log x / x) := Real.sqrt_mul hA_nn _
    unfold B_const
    linarith
  exact ⟨j, hj_lt, hHj_le, hTV_le⟩

end AEKS
end

/-! ### Upstream module `Erdos620/AEKSSplit.lean` -/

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
# Vertex Splitting, Neighborhood Reduction, and Triangle Mass Bound (AEKS Section 5)

This module formalizes Section 5 (Lemmas 5.2, 5.3, Proposition 5.4, Theorem 3.1, and
Corollary (5.10)) of the AEKS-style proof for Erdős Problem 620:

1. Explicit splitting constants `a_const`, `X_thresh`, and `C_tri`.
2. **Lemma 5.2** (`inadmissible_prob_le`): upper bound on the average inadmissibility
   probability of reversed local-walk transitions.
3. **Lemma 5.3** (`exists_split_step`): vertex-splitting step reducing neighborhood weights
   from $e^x$ to $e^{\sqrt{x}}$ while preserving almost all triangle mass, proved via
   finite-support shared rejection sampling (`AEKSInfo.exists_shared_rejection_law`) without
   measure theory.
4. **Proposition 5.4** (`exists_reduction_step`): combined peeling and vertex-splitting
   reduction step re-indexed on `Fin m`.
5. **Theorem 3.1** (`triMass_le_of_crossMassBound`): global triangle-mass bound
   $T_G(w) \le C_{\triangle}(C) M_G(w)$ under the cross-mass condition, and
   **Corollary (5.10)** (`triMass_le_of_isMaxPotF`) for maximizers of `potF` on $K_r$-free
   graphs.
-/

namespace AEKS

/-! ### Part 1: Constants and Elementary Analytic Bounds -/

/-- Splitting triangle-loss constant $a_C = 6(B_C + A_C + 2)$. -/
noncomputable def a_const (C : ℝ) : ℝ := 6 * (B_const C + A_const C + 2)

/-- Threshold parameter $X(C) = \max(32, (16 a_C)^4)$. -/
noncomputable def X_thresh (C : ℝ) : ℝ := max 32 ((16 * a_const C) ^ (4 : ℕ))

/-- Global triangle-to-edge mass constant $C_{\triangle}(C) = 2(1 + e^{X(C)} / 3)$. -/
noncomputable def C_tri (C : ℝ) : ℝ := 2 * (1 + Real.exp (X_thresh C) / 3)

lemma C_tri_nonneg {C : ℝ} : 0 ≤ C_tri C := by
  unfold C_tri
  have h : 0 ≤ Real.exp (X_thresh C) := (Real.exp_pos _).le
  linarith

private lemma A_const_nonneg {C : ℝ} (hC : 1 ≤ C) : 0 ≤ A_const C := by
  unfold A_const E_const
  nlinarith

private lemma B_const_nonneg {C : ℝ} : 0 ≤ B_const C := by
  unfold B_const
  positivity

private lemma a_const_pos {C : ℝ} (hC : 1 ≤ C) : 0 < a_const C := by
  unfold a_const
  have hA := A_const_nonneg hC
  have hB := B_const_nonneg (C := C)
  linarith

private lemma one_le_log_of_ge_32 {x : ℝ} (hx : 32 ≤ x) : 1 ≤ Real.log x := by
  have he : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have hxge : Real.exp 1 ≤ x := by linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) hxge

private lemma sqrt_log_div_le_log_div_sqrt {x : ℝ} (hx : 32 ≤ x) :
    Real.sqrt (Real.log x / x) ≤ Real.log x / Real.sqrt x := by
  have hxpos : 0 < x := by linarith
  have hlog1 : 1 ≤ Real.log x := one_le_log_of_ge_32 hx
  have hlog0 : 0 ≤ Real.log x := by linarith
  have hsqrt_le : Real.sqrt (Real.log x) ≤ Real.log x := by
    refine Real.sqrt_le_iff.mpr ⟨hlog0, ?_⟩
    nlinarith
  rw [Real.sqrt_div hlog0]
  exact div_le_div_of_nonneg_right hsqrt_le (Real.sqrt_nonneg x)

private lemma two_mul_a_const_log_div_sqrt_le_half {C t : ℝ} (hC : 1 ≤ C)
    (ht : X_thresh C ≤ t) :
    2 * a_const C * (Real.log t / Real.sqrt t) ≤ 1 / 2 := by
  have ha_pos : 0 < a_const C := a_const_pos hC
  have ht32 : 32 ≤ t := le_trans (le_max_left _ _) ht
  have ht_pos : 0 < t := by linarith
  have hpow_le : (16 * a_const C) ^ (4 : ℕ) ≤ t := le_trans (le_max_right _ _) ht
  set u : ℝ := t ^ ((1 : ℝ) / 4)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos ht_pos _
  have hu4 : u ^ (4 : ℕ) = t := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
    norm_num
  have hu2 : Real.sqrt t = u ^ (2 : ℕ) := by
    rw [← hu4, show u ^ (4 : ℕ) = (u ^ (2 : ℕ)) ^ (2 : ℕ) by ring, Real.sqrt_sq (sq_nonneg u)]
  have hlog_t : Real.log t = 4 * Real.log u := by
    rw [← hu4, Real.log_pow]
    norm_num
  have hlog_u : Real.log u ≤ u := by
    have := Real.log_le_sub_one_of_pos hu_pos
    linarith
  have hu_ge : 16 * a_const C ≤ u := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) hu_pos.le ?_
    rw [hu4]
    exact hpow_le
  have hdiv : Real.log t / Real.sqrt t ≤ 4 / u := by
    rw [hlog_t, hu2]
    have h1 : 4 * Real.log u / u ^ (2 : ℕ) ≤ 4 * u / u ^ (2 : ℕ) :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg u)
    have h2 : 4 * u / u ^ (2 : ℕ) = 4 / u := by
      have hune : u ≠ 0 := hu_pos.ne'
      field_simp
    linarith
  calc 2 * a_const C * (Real.log t / Real.sqrt t)
      ≤ 2 * a_const C * (4 / u) := mul_le_mul_of_nonneg_left hdiv (by linarith)
    _ = (8 * a_const C) / u := by ring
    _ ≤ (8 * a_const C) / (16 * a_const C) :=
        div_le_div_of_nonneg_left (by linarith) (by linarith) hu_ge
    _ = 1 / 2 := by
        have hne : a_const C ≠ 0 := ha_pos.ne'
        field_simp
        norm_num

private lemma log_div_sqrt_sq_le_half {t : ℝ} (ht : 32 ≤ t) :
    Real.log (t ^ (2 : ℕ)) / Real.sqrt (t ^ (2 : ℕ)) ≤ (1 / 2 : ℝ) * (Real.log t / Real.sqrt t) := by
  have ht_pos : 0 < t := by linarith
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hlog_nn : 0 ≤ Real.log t := by linarith [one_le_log_of_ge_32 ht]
  have hsqrt_ge4 : 4 ≤ Real.sqrt t := by
    rw [Real.le_sqrt (by norm_num) ht_pos.le]
    linarith
  have hlog_sq : Real.log (t ^ (2 : ℕ)) = 2 * Real.log t := by
    rw [Real.log_pow]
    norm_num
  have hsqrt_sq : Real.sqrt (t ^ (2 : ℕ)) = Real.sqrt t * Real.sqrt t := by
    rw [Real.sqrt_sq ht_pos.le, Real.mul_self_sqrt ht_pos.le]
  rw [hlog_sq, hsqrt_sq]
  have heq : 2 * Real.log t / (Real.sqrt t * Real.sqrt t) =
      (2 / Real.sqrt t) * (Real.log t / Real.sqrt t) := by
    ring
  rw [heq]
  have h2div : 2 / Real.sqrt t ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hsqrt_pos (by norm_num)]
    linarith
  exact mul_le_mul_of_nonneg_right h2div (div_nonneg hlog_nn hsqrt_pos.le)

/-! ### Part 2: Basic Nonnegativity Helpers -/

private lemma commonWeight_nonneg' {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (u v : V) :
    0 ≤ commonWeight G w u v := by
  unfold commonWeight
  refine Finset.sum_nonneg fun z _ => ?_
  split_ifs
  · exact hw z
  · exact le_rfl

private lemma edgeMass_nonneg' {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    0 ≤ edgeMass G w := by
  unfold edgeMass
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_)
  split_ifs
  · exact mul_nonneg (hw u) (hw v)
  · exact le_rfl

private lemma triMass_nonneg' {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    0 ≤ triMass G w := by
  unfold triMass
  refine mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun z _ => ?_)
  split_ifs
  · exact mul_nonneg (mul_nonneg (hw u) (hw v)) (hw z)
  · exact le_rfl

private lemma K_walk_eq_zero_of_not_adj_left' {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {u v : V} (h : ¬ G.Adj u v) (j : ℕ) (y : V) : K_walk G w u j v y = 0 := by
  rcases (K_walk_nonneg G w hw u j v y).eq_or_lt with h0 | hpos
  · exact h0.symm
  · exact (h (K_walk_support G w hpos).1).elim

/-! ### Part 3: Lemma 5.2 (Average Inadmissibility Probability) -/

/-- **Lemma 5.2**: under the walk smoothing assumptions and $H_j \le A_C \log x$, the average
inadmissibility probability of the reversed local-walk transition $K_u^j(y, v) < w_v e^{-\sqrt{x}}$
is at most $(A_C + 1) \log x / (\sqrt{x} + \log x)$. -/
theorem inadmissible_prob_le
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {C x : ℝ} (hx : 32 ≤ x)
    (hEdge : ∃ u v, G.Adj u v)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    {j : ℕ} (hHj : avgWalkEntropy G w j ≤ A_const C * Real.log x) :
    (1 / (6 * triMass G w)) * ∑ u : V, ∑ v : V,
      (if G.Adj u v then
        w u * w v * commonWeight G w u v *
          (∑ y : V, if K_walk G w u j y v < w v * Real.exp (-Real.sqrt x) then
            K_walk G w u j v y else 0)
      else 0) ≤
    (A_const C + 1) * Real.log x / (Real.sqrt x + Real.log x) := by
  have hxpos : 0 < x := by linarith
  have hTpos : 0 < triMass G w := triMass_pos_of_edge_and_commonWeight G w hw hxpos hEdge hComm
  have h6Tpos : 0 < 6 * triMass G w := by linarith
  have hlog1 : 1 ≤ Real.log x := one_le_log_of_ge_32 hx
  have hdenom_pos : 0 < Real.sqrt x + Real.log x := by
    have := Real.sqrt_pos.mpr hxpos
    linarith
  -- Step 1: Use reversibility of `K_walk` to swap `v ↔ y` inside each `u`.
  have hswap : ∀ u : V,
      (∑ v : V, if G.Adj u v then
        w u * w v * commonWeight G w u v *
          (∑ y : V, if K_walk G w u j y v < w v * Real.exp (-Real.sqrt x) then
            K_walk G w u j v y else 0)
      else 0) =
      (∑ v : V, if G.Adj u v then
        w u * w v * commonWeight G w u v *
          (∑ y : V, if K_walk G w u j v y < w y * Real.exp (-Real.sqrt x) then
            K_walk G w u j v y else 0)
      else 0) := fun u => by
    have hL :
        (∑ v : V, if G.Adj u v then
          w u * w v * commonWeight G w u v *
            (∑ y : V, if K_walk G w u j y v < w v * Real.exp (-Real.sqrt x) then
              K_walk G w u j v y else 0)
        else 0) =
        ∑ v : V, ∑ y : V,
          if K_walk G w u j y v < w v * Real.exp (-Real.sqrt x) then
            w u * (w v * commonWeight G w u v * K_walk G w u j v y)
          else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases huv : G.Adj u v
      · simp only [ite_eq_left huv, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> ring
      · rw [ite_eq_right huv]
        symm
        refine Finset.sum_eq_zero fun y _ => ?_
        rw [K_walk_eq_zero_of_not_adj_left' G w hw huv j y]
        split_ifs <;> ring
    have hR :
        (∑ v : V, if G.Adj u v then
          w u * w v * commonWeight G w u v *
            (∑ y : V, if K_walk G w u j v y < w y * Real.exp (-Real.sqrt x) then
              K_walk G w u j v y else 0)
        else 0) =
        ∑ v : V, ∑ y : V,
          if K_walk G w u j v y < w y * Real.exp (-Real.sqrt x) then
            w u * (w v * commonWeight G w u v * K_walk G w u j v y)
          else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases huv : G.Adj u v
      · simp only [ite_eq_left huv, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> ring
      · rw [ite_eq_right huv]
        symm
        refine Finset.sum_eq_zero fun y _ => ?_
        rw [K_walk_eq_zero_of_not_adj_left' G w hw huv j y]
        split_ifs <;> ring
    rw [hL, hR]
    calc ∑ v : V, ∑ y : V,
            (if K_walk G w u j y v < w v * Real.exp (-Real.sqrt x) then
              w u * (w v * commonWeight G w u v * K_walk G w u j v y)
            else 0)
        = ∑ v : V, ∑ y : V,
            (if K_walk G w u j y v < w v * Real.exp (-Real.sqrt x) then
              w u * (w y * commonWeight G w u y * K_walk G w u j y v)
            else 0) :=
            Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun y _ => by
              rw [K_walk_reversible G w hxpos hComm u j v y]
      _ = ∑ y : V, ∑ v : V,
            (if K_walk G w u j y v < w v * Real.exp (-Real.sqrt x) then
              w u * (w y * commonWeight G w u y * K_walk G w u j y v)
            else 0) := Finset.sum_comm
  -- Step 2: Row-wise Markov bound via weighted entropy.
  have hrow : ∀ u v : V, G.Adj u v →
      (Real.sqrt x + Real.log x) *
        (∑ y : V, if K_walk G w u j v y < w y * Real.exp (-Real.sqrt x) then
          K_walk G w u j v y else 0) ≤
      weightedEntropy w (K_walk G w u j v) + Real.log x := by
    intro u v huv
    have hp := K_walk_isProbVec G w hw hxpos hComm huv j
    have hdens := K_walk_le_mul_weight G w hw hxpos hComm u j v
    have hRHS_eq :
        weightedEntropy w (K_walk G w u j v) + Real.log x =
          ∑ y : V, K_walk G w u j v y * (Real.log (w y / K_walk G w u j v y) + Real.log x) := by
      unfold weightedEntropy
      calc (∑ y : V, K_walk G w u j v y * Real.log (w y / K_walk G w u j v y)) + Real.log x
          = (∑ y : V, K_walk G w u j v y * Real.log (w y / K_walk G w u j v y)) +
              (∑ y : V, K_walk G w u j v y) * Real.log x := by rw [hp.2, one_mul]
        _ = (∑ y : V, K_walk G w u j v y * Real.log (w y / K_walk G w u j v y)) +
              ∑ y : V, K_walk G w u j v y * Real.log x := by rw [Finset.sum_mul]
        _ = ∑ y : V, K_walk G w u j v y * (Real.log (w y / K_walk G w u j v y) + Real.log x) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun y _ => by ring
    rw [Finset.mul_sum, hRHS_eq]
    refine Finset.sum_le_sum fun y _ => ?_
    set q := K_walk G w u j v y
    have hq_nn : 0 ≤ q := hp.1 y
    rcases hq_nn.eq_or_lt with hq0 | hqpos
    · rw [← hq0]
      simp
    · have hinv : x⁻¹ ≤ w y / q := by
        rw [inv_eq_one_div, div_le_div_iff₀ hxpos hqpos]
        linarith [hdens y]
      have hlog_ge : -Real.log x ≤ Real.log (w y / q) := by
        rw [← Real.log_inv]
        exact Real.log_le_log (inv_pos.mpr hxpos) hinv
      by_cases hbad : q < w y * Real.exp (-Real.sqrt x)
      · rw [ite_eq_left hbad]
        have hexp_lt : Real.exp (Real.sqrt x) < w y / q := by
          rw [lt_div_iff₀ hqpos]
          have h1 := mul_lt_mul_of_pos_right hbad (Real.exp_pos (Real.sqrt x))
          have h2 : w y * Real.exp (-Real.sqrt x) * Real.exp (Real.sqrt x) = w y := by
            rw [mul_assoc, ← Real.exp_add]
            simp
          linarith
        have hlog_gt : Real.sqrt x < Real.log (w y / q) := by
          calc Real.sqrt x = Real.log (Real.exp (Real.sqrt x)) := (Real.log_exp _).symm
            _ < Real.log (w y / q) := Real.log_lt_log (Real.exp_pos _) hexp_lt
        have hmul := mul_le_mul_of_nonneg_left (show Real.sqrt x + Real.log x ≤
          Real.log (w y / q) + Real.log x by linarith) hqpos.le
        linarith
      · rw [ite_eq_right hbad, mul_zero]
        exact mul_nonneg hqpos.le (by linarith)
  -- Step 3: Average the row-wise bound over directed edges `(u, v)`.
  have h6T_eq :
      6 * triMass G w =
        ∑ u : V, ∑ v : V, if G.Adj u v then w u * w v * commonWeight G w u v else 0 := by
    have := sum_edge_commonWeight_eq G w
    linarith
  have hmul_le :
      (Real.sqrt x + Real.log x) *
        ((1 / (6 * triMass G w)) * ∑ u : V, ∑ v : V,
          if G.Adj u v then
            w u * w v * commonWeight G w u v *
              (∑ y : V, if K_walk G w u j y v < w v * Real.exp (-Real.sqrt x) then
                K_walk G w u j v y else 0)
          else 0) ≤
      avgWalkEntropy G w j + Real.log x := by
    simp_rw [hswap]
    have hsum_le :
        (Real.sqrt x + Real.log x) *
          (∑ u : V, ∑ v : V, if G.Adj u v then
            w u * w v * commonWeight G w u v *
              (∑ y : V, if K_walk G w u j v y < w y * Real.exp (-Real.sqrt x) then
                K_walk G w u j v y else 0)
          else 0) ≤
        (∑ u : V, ∑ v : V, if G.Adj u v then
          w u * w v * commonWeight G w u v * weightedEntropy w (K_walk G w u j v) else 0) +
        (6 * triMass G w) * Real.log x := by
      rw [h6T_eq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases huv : G.Adj u v
      · simp only [ite_eq_left huv]
        have hwt_nn : 0 ≤ w u * w v * commonWeight G w u v :=
          mul_nonneg (mul_nonneg (hw u).le (hw v).le)
            (commonWeight_nonneg' G (fun z => (hw z).le) u v)
        have h1 := mul_le_mul_of_nonneg_left (hrow u v huv) hwt_nn
        linarith
      · simp [huv]
    unfold avgWalkEntropy
    have hscale := mul_le_mul_of_nonneg_left hsum_le (show (0 : ℝ) ≤ 1 / (6 * triMass G w) by positivity)
    have hcancel : (1 / (6 * triMass G w)) * ((6 * triMass G w) * Real.log x) = Real.log x := by
      have hne : 6 * triMass G w ≠ 0 := h6Tpos.ne'
      field_simp
    have hLHS_eq :
        (1 / (6 * triMass G w)) * ((Real.sqrt x + Real.log x) *
          ∑ u : V, ∑ v : V, if G.Adj u v then
            w u * w v * commonWeight G w u v *
              (∑ y : V, if K_walk G w u j v y < w y * Real.exp (-Real.sqrt x) then
                K_walk G w u j v y else 0)
          else 0) =
        (Real.sqrt x + Real.log x) * ((1 / (6 * triMass G w)) *
          ∑ u : V, ∑ v : V, if G.Adj u v then
            w u * w v * commonWeight G w u v *
              (∑ y : V, if K_walk G w u j v y < w y * Real.exp (-Real.sqrt x) then
                K_walk G w u j v y else 0)
          else 0) := by ring
    rw [hLHS_eq, mul_add, hcancel] at hscale
    exact hscale
  rw [le_div_iff₀ hdenom_pos]
  linarith

/-! ### Part 4: Product Probability Laws and Vertex Splitting (Lemma 5.3) -/

/-- Independent product probability law over vertices `u : V`. -/
private def prodLaw {V : Type*} [Fintype V]
    (ν : V → (V → V) → ℝ) (Y : V → V → V) : ℝ :=
  ∏ u : V, ν u (Y u)

private lemma prodLaw_isProbVec {V : Type*} [Fintype V] [DecidableEq V]
    {ν : V → (V → V) → ℝ} (hν : ∀ u, IsProbVec (ν u)) :
    IsProbVec (prodLaw ν) := by
  refine ⟨fun Y => Finset.prod_nonneg fun u _ => (hν u).1 (Y u), ?_⟩
  change ∑ Y : V → V → V, ∏ u : V, ν u (Y u) = 1
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun u _ => (hν u).2

private lemma sum_prodLaw_single {V : Type*} [Fintype V] [DecidableEq V]
    {ν : V → (V → V) → ℝ} (hν : ∀ u, IsProbVec (ν u))
    (u₀ : V) (g : (V → V) → ℝ) :
    ∑ Y : V → V → V, prodLaw ν Y * g (Y u₀) = ∑ f : V → V, ν u₀ f * g f := by
  have hpt : ∀ Y : V → V → V,
      prodLaw ν Y * g (Y u₀) =
        ∏ u : V, if u = u₀ then ν u (Y u) * g (Y u) else ν u (Y u) := fun Y => by
    unfold prodLaw
    rw [← Finset.mul_prod_erase Finset.univ (fun u => ν u (Y u)) (Finset.mem_univ u₀)]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun u => if u = u₀ then ν u (Y u) * g (Y u) else ν u (Y u)) (Finset.mem_univ u₀)]
    simp only [↓reduceIte]
    have herase :
        ∏ u ∈ Finset.univ.erase u₀, (if u = u₀ then ν u (Y u) * g (Y u) else ν u (Y u)) =
          ∏ u ∈ Finset.univ.erase u₀, ν u (Y u) := by
      refine Finset.prod_congr rfl fun u hu => ?_
      rw [ite_eq_right (Finset.mem_erase.mp hu).1]
    rw [herase]
    ring
  calc ∑ Y : V → V → V, prodLaw ν Y * g (Y u₀)
      = ∑ Y : V → V → V, ∏ u : V, (if u = u₀ then ν u (Y u) * g (Y u) else ν u (Y u)) :=
          Finset.sum_congr rfl fun Y _ => hpt Y
    _ = ∏ u : V, ∑ f : V → V, (if u = u₀ then ν u f * g f else ν u f) :=
          (Fintype.prod_sum (fun u f => if u = u₀ then ν u f * g f else ν u f)).symm
    _ = ∏ u : V, (if u = u₀ then ∑ f : V → V, ν u₀ f * g f else 1) := by
          refine Finset.prod_congr rfl fun u _ => ?_
          by_cases hu : u = u₀
          · subst hu; simp
          · simp [hu, (hν u).2]
    _ = ∑ f : V → V, ν u₀ f * g f := by simp

private lemma sum_marginal_apply {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
    {ν : (I → J) → ℝ} {p : I → J → ℝ}
    (hmarg : ∀ i y, (∑ f : I → J, if f i = y then ν f else 0) = p i y)
    (i : I) (h : J → ℝ) :
    ∑ f : I → J, ν f * h (f i) = ∑ y : J, p i y * h y := by
  symm
  calc ∑ y : J, p i y * h y
      = ∑ y : J, (∑ f : I → J, if f i = y then ν f else 0) * h y :=
          Finset.sum_congr rfl fun y _ => by rw [hmarg i y]
    _ = ∑ y : J, ∑ f : I → J, (if f i = y then ν f * h y else 0) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
    _ = ∑ f : I → J, ∑ y : J, (if f i = y then ν f * h y else 0) := Finset.sum_comm
    _ = ∑ f : I → J, ν f * h (f i) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          simp

private lemma exists_le_of_expectation_le {α : Type*} [Fintype α]
    {ν : α → ℝ} (hν : IsProbVec ν) {φ : α → ℝ} {B : ℝ}
    (havg : ∑ a : α, ν a * φ a ≤ B) : ∃ a : α, φ a ≤ B := by
  by_contra h
  push Not at h
  have hex_pos : ∃ a₁ : α, 0 < ν a₁ := by
    by_contra h0
    push Not at h0
    have hzero : ∑ a : α, ν a = 0 :=
      Finset.sum_eq_zero fun a _ => le_antisymm (h0 a) (hν.1 a)
    linarith [hν.2]
  obtain ⟨a₁, ha₁⟩ := hex_pos
  have hdiff_nn : ∀ a : α, 0 ≤ ν a * (φ a - B) := fun a =>
    mul_nonneg (hν.1 a) (sub_nonneg.mpr (h a).le)
  have hdiff_pos : 0 < ν a₁ * (φ a₁ - B) := mul_pos ha₁ (sub_pos.mpr (h a₁))
  have hsum_pos : 0 < ∑ a : α, ν a * (φ a - B) :=
    lt_of_lt_of_le hdiff_pos (Finset.single_le_sum (fun a _ => hdiff_nn a) (Finset.mem_univ a₁))
  have hsum_eq : ∑ a : α, ν a * (φ a - B) = (∑ a : α, ν a * φ a) - B := by
    calc ∑ a : α, ν a * (φ a - B)
        = ∑ a : α, (ν a * φ a - ν a * B) := Finset.sum_congr rfl fun a _ => by ring
      _ = (∑ a : α, ν a * φ a) - ∑ a : α, ν a * B := by rw [Finset.sum_sub_distrib]
      _ = (∑ a : α, ν a * φ a) - (∑ a : α, ν a) * B := by rw [Finset.sum_mul]
      _ = (∑ a : α, ν a * φ a) - B := by rw [hν.2, one_mul]
  linarith

/-- The split graph $H'(Y)$ on $V \times V$ induced by a family of labels $Y : V \to V \to V$
and admissibility threshold $K_u^j(y, v) \ge w_v e^{-\sqrt{x}}$. -/
private def splitGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (x : ℝ) (j : ℕ) (Y : V → V → V) : SimpleGraph (V × V) where
  Adj a b :=
    G.Adj a.1 b.1 ∧
    a.2 = Y a.1 b.1 ∧
    b.2 = Y b.1 a.1 ∧
    w b.1 * Real.exp (-Real.sqrt x) ≤ K_walk G w a.1 j a.2 b.1 ∧
    w a.1 * Real.exp (-Real.sqrt x) ≤ K_walk G w b.1 j b.2 a.1
  symm := ⟨fun _ _ ⟨h1, h2, h3, h4, h5⟩ => ⟨h1.symm, h3, h2, h5, h4⟩⟩
  loopless := ⟨fun a ⟨h1, _⟩ => G.loopless.irrefl a.1 h1⟩

private lemma splitGraph_nbhdWeight_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x) (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (j : ℕ) (Y : V → V → V) [DecidableRel (splitGraph G w x j Y).Adj]
    (a : V × V) :
    nbhdWeight (splitGraph G w x j Y) (fun p => w p.1) a ≤ Real.exp (Real.sqrt x) := by
  rcases a with ⟨u, y⟩
  unfold nbhdWeight
  rw [Fintype.sum_prod_type]
  have hinner : ∀ v : V,
      (∑ y' : V, if (splitGraph G w x j Y).Adj (u, y) (v, y') then w v else 0) ≤
        Real.exp (Real.sqrt x) * K_walk G w u j y v := fun v => by
    have hsingle :
        (∑ y' : V, if (splitGraph G w x j Y).Adj (u, y) (v, y') then w v else 0) =
          if (splitGraph G w x j Y).Adj (u, y) (v, Y v u) then w v else 0 := by
      refine Finset.sum_eq_single (Y v u) ?_ (fun h => (h (Finset.mem_univ _)).elim)
      intro y' _ hne
      rw [ite_eq_right]
      intro hadj
      exact hne hadj.2.2.1
    rw [hsingle]
    split_ifs with hadj
    · have hadm : w v * Real.exp (-Real.sqrt x) ≤ K_walk G w u j y v := hadj.2.2.2.1
      have hmul := mul_le_mul_of_nonneg_left hadm (Real.exp_pos (Real.sqrt x)).le
      have hcancel : Real.exp (Real.sqrt x) * (w v * Real.exp (-Real.sqrt x)) = w v := by
        calc Real.exp (Real.sqrt x) * (w v * Real.exp (-Real.sqrt x))
            = w v * (Real.exp (Real.sqrt x) * Real.exp (-Real.sqrt x)) := by ring
          _ = w v * 1 := by rw [← Real.exp_add]; simp
          _ = w v := mul_one _
      linarith
    · exact mul_nonneg (Real.exp_pos _).le (K_walk_nonneg G w hw u j y v)
  have hrow_sum : ∑ v : V, K_walk G w u j y v ≤ 1 := by
    by_cases huy : G.Adj u y
    · exact le_of_eq (K_walk_isProbVec G w hw hx hComm huy j).2
    · have h0 : ∑ v : V, K_walk G w u j y v = 0 :=
        Finset.sum_eq_zero fun v _ => K_walk_eq_zero_of_not_adj_left' G w hw huy j v
      linarith
  calc ∑ v : V, ∑ y' : V, (if (splitGraph G w x j Y).Adj (u, y) (v, y') then w v else 0)
      ≤ ∑ v : V, Real.exp (Real.sqrt x) * K_walk G w u j y v :=
          Finset.sum_le_sum fun v _ => hinner v
    _ = Real.exp (Real.sqrt x) * ∑ v : V, K_walk G w u j y v := (Finset.mul_sum ..).symm
    _ ≤ Real.exp (Real.sqrt x) * 1 :=
          mul_le_mul_of_nonneg_left hrow_sum (Real.exp_pos _).le
    _ = Real.exp (Real.sqrt x) := mul_one _

/-- Deterministic triangle survival loss bound for any fixed label choice `Y`. -/
private lemma splitGraph_triMass_loss_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (x : ℝ) (j : ℕ) (Y : V → V → V) [DecidableRel (splitGraph G w x j Y).Adj] :
    6 * (triMass G w - triMass (splitGraph G w x j Y) (fun p => w p.1)) ≤
      ∑ u : V, ∑ v : V, ∑ z : V,
        if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then
          w u * w v * w z *
            ((if Y u v ≠ Y u z then (1 : ℝ) else 0) +
             (if Y v u ≠ Y v z then (1 : ℝ) else 0) +
             (if Y z u ≠ Y z v then (1 : ℝ) else 0) +
             (if K_walk G w u j (Y u v) v < w v * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
             (if K_walk G w v j (Y v u) u < w u * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
             (if K_walk G w v j (Y v z) z < w z * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
             (if K_walk G w z j (Y z v) v < w v * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
             (if K_walk G w u j (Y u z) z < w z * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
             (if K_walk G w z j (Y z u) u < w u * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0))
        else 0 := by
  classical
  let H' := splitGraph G w x j Y
  let Good : V × V × V → Prop := fun t =>
    let u := t.1; let v := t.2.1; let z := t.2.2
    G.Adj u v ∧ G.Adj v z ∧ G.Adj u z ∧
    Y u v = Y u z ∧ Y v u = Y v z ∧ Y z u = Y z v ∧
    w v * Real.exp (-Real.sqrt x) ≤ K_walk G w u j (Y u v) v ∧
    w u * Real.exp (-Real.sqrt x) ≤ K_walk G w v j (Y v u) u ∧
    w z * Real.exp (-Real.sqrt x) ≤ K_walk G w v j (Y v z) z ∧
    w v * Real.exp (-Real.sqrt x) ≤ K_walk G w z j (Y z v) v ∧
    w z * Real.exp (-Real.sqrt x) ≤ K_walk G w u j (Y u z) z ∧
    w u * Real.exp (-Real.sqrt x) ≤ K_walk G w z j (Y z u) u
  let Sgood : Finset (V × V × V) := Finset.univ.filter Good
  let TH' : Finset ((V × V) × (V × V) × (V × V)) :=
    Finset.univ.filter (fun q => H'.Adj q.1 q.2.1 ∧ H'.Adj q.2.1 q.2.2 ∧ H'.Adj q.1 q.2.2)
  let φ : V × V × V → (V × V) × (V × V) × (V × V) := fun t =>
    ((t.1, Y t.1 t.2.1), (t.2.1, Y t.2.1 t.1), (t.2.2, Y t.2.2 t.1))
  have hφ_inj : Set.InjOn φ (Sgood : Set (V × V × V)) := by
    intro t₁ _ t₂ _ heq
    have h1 : t₁.1 = t₂.1 := congrArg (fun q => q.1.1) heq
    have h2 : t₁.2.1 = t₂.2.1 := congrArg (fun q => q.2.1.1) heq
    have h3 : t₁.2.2 = t₂.2.2 := congrArg (fun q => q.2.2.1) heq
    exact Prod.ext h1 (Prod.ext h2 h3)
  have hφ_sub : Sgood.image φ ⊆ TH' := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨u, v, z⟩, ht, rfl⟩
    have hg := (Finset.mem_filter.mp ht).2
    dsimp only [Good] at hg
    rcases hg with ⟨huv, hvz, huz, heq1, heq2, heq3, ha1, ha2, ha3, ha4, ha5, ha6⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · exact ⟨huv, rfl, rfl, ha1, ha2⟩
    · refine ⟨hvz, heq2, heq3, ?_, ?_⟩
      · simpa only [φ, heq2] using ha3
      · simpa only [φ, heq3] using ha4
    · refine ⟨huz, heq1, rfl, ?_, ha6⟩
      simpa only [φ, heq1] using ha5
  have hsurv :
      (∑ u : V, ∑ v : V, ∑ z : V, if Good (u, v, z) then w u * w v * w z else 0) ≤
        6 * triMass H' (fun p => w p.1) := by
    have hLHS :
        (∑ u : V, ∑ v : V, ∑ z : V, if Good (u, v, z) then w u * w v * w z else 0) =
          ∑ t ∈ Sgood, w t.1 * w t.2.1 * w t.2.2 := by
      simp only [Sgood, Finset.sum_filter, Fintype.sum_prod_type]
    have hRHS :
        6 * triMass H' (fun p => w p.1) =
          ∑ q ∈ TH', w q.1.1 * w q.2.1.1 * w q.2.2.1 := by
      have h6 : 6 * triMass H' (fun p => w p.1) =
          ∑ a : V × V, ∑ b : V × V, ∑ c : V × V,
            if H'.Adj a b ∧ H'.Adj b c ∧ H'.Adj a c then w a.1 * w b.1 * w c.1 else 0 := by
        unfold triMass; ring
      rw [h6]
      simp only [TH', Finset.sum_filter, Fintype.sum_prod_type]
    rw [hLHS, hRHS]
    calc ∑ t ∈ Sgood, w t.1 * w t.2.1 * w t.2.2
        = ∑ q ∈ Sgood.image φ, w q.1.1 * w q.2.1.1 * w q.2.2.1 := by
            rw [Finset.sum_image hφ_inj]
      _ ≤ ∑ q ∈ TH', w q.1.1 * w q.2.1.1 * w q.2.2.1 :=
            Finset.sum_le_sum_of_subset_of_nonneg hφ_sub fun q _ _ =>
              mul_nonneg (mul_nonneg (hw q.1.1).le (hw q.2.1.1).le) (hw q.2.2.1).le
  have h6TG :
      6 * triMass G w =
        ∑ u : V, ∑ v : V, ∑ z : V,
          if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z else 0 := by
    unfold triMass; ring
  have hdiff_le :
      6 * (triMass G w - triMass H' (fun p => w p.1)) ≤
        ∑ u : V, ∑ v : V, ∑ z : V,
          ((if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z else 0) -
            (if Good (u, v, z) then w u * w v * w z else 0)) := by
    have hsub :
        (∑ u : V, ∑ v : V, ∑ z : V,
          if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z else 0) -
        (∑ u : V, ∑ v : V, ∑ z : V, if Good (u, v, z) then w u * w v * w z else 0) =
        ∑ u : V, ∑ v : V, ∑ z : V,
          ((if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z else 0) -
            (if Good (u, v, z) then w u * w v * w z else 0)) := by
      simp only [← Finset.sum_sub_distrib]
    linarith
  refine hdiff_le.trans (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
    Finset.sum_le_sum fun z _ => ?_)
  by_cases htri : G.Adj u v ∧ G.Adj v z ∧ G.Adj u z
  · rw [ite_eq_left htri, ite_eq_left htri]
    have hwt_nn : 0 ≤ w u * w v * w z :=
      mul_nonneg (mul_nonneg (hw u).le (hw v).le) (hw z).le
    have hnn1 : (0 : ℝ) ≤ if Y u v ≠ Y u z then 1 else 0 := by split_ifs <;> norm_num
    have hnn2 : (0 : ℝ) ≤ if Y v u ≠ Y v z then 1 else 0 := by split_ifs <;> norm_num
    have hnn3 : (0 : ℝ) ≤ if Y z u ≠ Y z v then 1 else 0 := by split_ifs <;> norm_num
    have hnn4 : (0 : ℝ) ≤ if K_walk G w u j (Y u v) v < w v * Real.exp (-Real.sqrt x) then 1 else 0 := by
      split_ifs <;> norm_num
    have hnn5 : (0 : ℝ) ≤ if K_walk G w v j (Y v u) u < w u * Real.exp (-Real.sqrt x) then 1 else 0 := by
      split_ifs <;> norm_num
    have hnn6 : (0 : ℝ) ≤ if K_walk G w v j (Y v z) z < w z * Real.exp (-Real.sqrt x) then 1 else 0 := by
      split_ifs <;> norm_num
    have hnn7 : (0 : ℝ) ≤ if K_walk G w z j (Y z v) v < w v * Real.exp (-Real.sqrt x) then 1 else 0 := by
      split_ifs <;> norm_num
    have hnn8 : (0 : ℝ) ≤ if K_walk G w u j (Y u z) z < w z * Real.exp (-Real.sqrt x) then 1 else 0 := by
      split_ifs <;> norm_num
    have hnn9 : (0 : ℝ) ≤ if K_walk G w z j (Y z u) u < w u * Real.exp (-Real.sqrt x) then 1 else 0 := by
      split_ifs <;> norm_num
    by_cases hg : Good (u, v, z)
    · rw [ite_eq_left hg, sub_self]
      exact mul_nonneg hwt_nn (by linarith)
    · rw [ite_eq_right hg, sub_zero]
      have hge1 : (1 : ℝ) ≤
          (if Y u v ≠ Y u z then (1 : ℝ) else 0) +
          (if Y v u ≠ Y v z then (1 : ℝ) else 0) +
          (if Y z u ≠ Y z v then (1 : ℝ) else 0) +
          (if K_walk G w u j (Y u v) v < w v * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
          (if K_walk G w v j (Y v u) u < w u * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
          (if K_walk G w v j (Y v z) z < w z * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
          (if K_walk G w z j (Y z v) v < w v * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
          (if K_walk G w u j (Y u z) z < w z * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
          (if K_walk G w z j (Y z u) u < w u * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) := by
        by_cases c1 : Y u v ≠ Y u z
        · rw [ite_eq_left c1]; linarith
        by_cases c2 : Y v u ≠ Y v z
        · rw [ite_eq_left c2]; linarith
        by_cases c3 : Y z u ≠ Y z v
        · rw [ite_eq_left c3]; linarith
        by_cases c4 : K_walk G w u j (Y u v) v < w v * Real.exp (-Real.sqrt x)
        · rw [ite_eq_left c4]; linarith
        by_cases c5 : K_walk G w v j (Y v u) u < w u * Real.exp (-Real.sqrt x)
        · rw [ite_eq_left c5]; linarith
        by_cases c6 : K_walk G w v j (Y v z) z < w z * Real.exp (-Real.sqrt x)
        · rw [ite_eq_left c6]; linarith
        by_cases c7 : K_walk G w z j (Y z v) v < w v * Real.exp (-Real.sqrt x)
        · rw [ite_eq_left c7]; linarith
        by_cases c8 : K_walk G w u j (Y u z) z < w z * Real.exp (-Real.sqrt x)
        · rw [ite_eq_left c8]; linarith
        by_cases c9 : K_walk G w z j (Y z u) u < w u * Real.exp (-Real.sqrt x)
        · rw [ite_eq_left c9]; linarith
        exfalso
        push Not at c1 c2 c3 c4 c5 c6 c7 c8 c9
        exact hg ⟨htri.1, htri.2.1, htri.2.2, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩
      calc w u * w v * w z = w u * w v * w z * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hge1 hwt_nn
  · have hng : ¬ Good (u, v, z) := fun hg => htri ⟨hg.1, hg.2.1, hg.2.2.1⟩
    simp [htri, hng]

private lemma triSum_edge_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (F : V → V → ℝ) :
    (∑ u : V, ∑ v : V, ∑ z : V,
      if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * F u v else 0) =
    ∑ u : V, ∑ v : V, if G.Adj u v then w u * w v * commonWeight G w u v * F u v else 0 := by
  unfold commonWeight
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases huv : G.Adj u v
  · rw [ite_eq_left huv, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hvz : G.Adj v z <;> by_cases huz : G.Adj u z <;> simp [huv, hvz, huz]
  · rw [ite_eq_right huv]
    exact Finset.sum_eq_zero fun z _ => by simp [huv]

private lemma triSum_swap_uv {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (F : V → V → V → ℝ) :
    (∑ u : V, ∑ v : V, ∑ z : V,
      if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * F v u z else 0) =
    ∑ u : V, ∑ v : V, ∑ z : V,
      if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * F u v z else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun z _ => ?_
  have hiff : (G.Adj v u ∧ G.Adj u z ∧ G.Adj v z) ↔ (G.Adj u v ∧ G.Adj v z ∧ G.Adj u z) :=
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
  by_cases h : G.Adj u v ∧ G.Adj v z ∧ G.Adj u z
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]; ring
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]

private lemma triSum_swap_vz {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (F : V → V → V → ℝ) :
    (∑ u : V, ∑ v : V, ∑ z : V,
      if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * F u z v else 0) =
    ∑ u : V, ∑ v : V, ∑ z : V,
      if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * F u v z else 0 := by
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun z _ => ?_
  have hiff : (G.Adj u z ∧ G.Adj z v ∧ G.Adj u v) ↔ (G.Adj u v ∧ G.Adj v z ∧ G.Adj u z) :=
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h3, h2.symm, h1⟩, fun ⟨h1, h2, h3⟩ => ⟨h3, h2.symm, h1⟩⟩
  by_cases h : G.Adj u v ∧ G.Adj v z ∧ G.Adj u z
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]; ring
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]

private lemma triSum_cycle_zuv {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (F : V → V → V → ℝ) :
    (∑ u : V, ∑ v : V, ∑ z : V,
      if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * F z u v else 0) =
    ∑ u : V, ∑ v : V, ∑ z : V,
      if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * F u v z else 0 := by
  exact (triSum_swap_vz G w (fun a b c => F b a c)).trans (triSum_swap_uv G w F)

/-- **Lemma 5.3**: given a weighted graph with positive weights, cross-mass bound $C \ge 1$,
neighborhood weights at most $e^x$, and common-neighbor weights at least $x^{-1}$ for $x \ge 32$,
there exists a split graph $H'$ on $V \times V$ whose first projection preserves weights, is
injective on directed edges, reduces all neighborhood weights to at most $e^{\sqrt{x}}$, and
retains at least $(1 - a_C \log x / \sqrt{x}) T_G(w)$ triangle mass. -/
theorem exists_split_step
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {C x : ℝ} (hC : 1 ≤ C) (hx : 32 ≤ x)
    (hCM : CrossMassBound G w C)
    (hEdge : ∃ u v, G.Adj u v)
    (hNbhd : ∀ u, nbhdWeight G w u ≤ Real.exp x)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v) :
    ∃ (H' : SimpleGraph (V × V)) (_ : DecidableRel H'.Adj),
      (∀ a b, H'.Adj a b → G.Adj a.1 b.1) ∧
      (∀ a₁ b₁ a₂ b₂, H'.Adj a₁ b₁ → H'.Adj a₂ b₂ →
        a₁.1 = a₂.1 → b₁.1 = b₂.1 → a₁ = a₂ ∧ b₁ = b₂) ∧
      (∀ a : V × V, nbhdWeight H' (fun p => w p.1) a ≤ Real.exp (Real.sqrt x)) ∧
      (1 - a_const C * Real.log x / Real.sqrt x) * triMass G w ≤
        triMass H' (fun p => w p.1) := by
  classical
  have hxpos : 0 < x := by linarith
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
  have hlog1 : 1 ≤ Real.log x := one_le_log_of_ge_32 hx
  have hlog_pos : 0 < Real.log x := by linarith
  have hTpos : 0 < triMass G w := triMass_pos_of_edge_and_commonWeight G w hw hxpos hEdge hComm
  have h6Tpos : 0 < 6 * triMass G w := by linarith
  have : Nonempty V := by
    obtain ⟨u₀, _, _⟩ := hEdge
    exact ⟨u₀⟩
  -- Step 1: Obtain smooth walk index `j` from Lemma 4.1.
  obtain ⟨j, _, hHj, hTV⟩ := exists_smooth_walk_index G w hw hC hx hCM hEdge hNbhd hComm
  -- Step 2: Build shared rejection laws independently for each `u : V`.
  let p : V → V → V → ℝ := fun u v =>
    if G.Adj u v then K_walk G w u j v else fun y => if y = u then (1 : ℝ) else 0
  have hp : ∀ u v, IsProbVec (p u v) := fun u v => by
    dsimp only [p]
    split_ifs with huv
    · exact K_walk_isProbVec G w hw hxpos hComm huv j
    · refine ⟨fun y => by dsimp only; split_ifs <;> norm_num, ?_⟩
      simp
  let ε : ℝ := Real.log x / (6 * Real.sqrt x)
  have hε : 0 < ε := by positivity
  have hex_ν : ∀ u : V, ∃ νu : (V → V) → ℝ, IsProbVec νu ∧
      (∀ v y, (∑ f : V → V, if f v = y then νu f else 0) = p u v y) ∧
      (∀ v z, (∑ f : V → V, if f v ≠ f z then νu f else 0) ≤ 2 * tvDist (p u v) (p u z) + ε) :=
    fun u => exists_shared_rejection_law (p u) (hp u) ε hε
  choose ν_fam hν_prob hν_marg hν_dis using hex_ν
  let ν : (V → V → V) → ℝ := prodLaw ν_fam
  have hν : IsProbVec ν := prodLaw_isProbVec hν_prob
  -- Step 3: Expectation of each single-coordinate bad indicator under `ν`.
  have hE_dis : ∀ u v z : V, G.Adj u v → G.Adj u z →
      (∑ Y : V → V → V, ν Y * (if Y u v ≠ Y u z then (1 : ℝ) else 0)) ≤
        2 * tvDist (K_walk G w u j v) (K_walk G w u j z) + ε := by
    intro u v z huv huz
    rw [sum_prodLaw_single hν_prob u (fun f => if f v ≠ f z then (1 : ℝ) else 0)]
    have hrew :
        (∑ f : V → V, ν_fam u f * (if f v ≠ f z then (1 : ℝ) else 0)) =
          ∑ f : V → V, if f v ≠ f z then ν_fam u f else 0 :=
      Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
    rw [hrew]
    have h := hν_dis u v z
    simpa [p, huv, huz] using h
  let inadmRow : V → V → ℝ := fun u v =>
    ∑ y : V, if K_walk G w u j y v < w v * Real.exp (-Real.sqrt x) then
      K_walk G w u j v y else 0
  have hE_inadm : ∀ u v : V, G.Adj u v →
      (∑ Y : V → V → V, ν Y *
        (if K_walk G w u j (Y u v) v < w v * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0)) =
      inadmRow u v := by
    intro u v huv
    rw [sum_prodLaw_single hν_prob u
      (fun f => if K_walk G w u j (f v) v < w v * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0)]
    rw [sum_marginal_apply (hν_marg u) v
      (fun y => if K_walk G w u j y v < w v * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0)]
    dsimp only [inadmRow, p]
    rw [ite_eq_left huv]
    exact Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
  -- Step 4: Average the deterministic triangle-loss bound over `Y ~ ν`.
  have h6T_eq :
      6 * triMass G w =
        ∑ u : V, ∑ v : V, ∑ z : V,
          if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z else 0 := by
    unfold triMass; ring
  have hcorner_sum :
      (∑ u : V, ∑ v : V, ∑ z : V,
        if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then
          w u * w v * w z * (2 * tvDist (K_walk G w u j v) (K_walk G w u j z) + ε)
        else 0) =
      (6 * triMass G w) * (2 * avgTriTV G w j + ε) := by
    have hsplit :
        (∑ u : V, ∑ v : V, ∑ z : V,
          if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then
            w u * w v * w z * (2 * tvDist (K_walk G w u j v) (K_walk G w u j z) + ε)
          else 0) =
        2 * (∑ u : V, ∑ v : V, ∑ z : V,
          if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then
            w u * w v * w z * tvDist (K_walk G w u j v) (K_walk G w u j z)
          else 0) +
        ε * (∑ u : V, ∑ v : V, ∑ z : V,
          if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z else 0) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun z _ => ?_
      split_ifs <;> ring
    rw [hsplit, ← h6T_eq]
    unfold avgTriTV
    have hne : 6 * triMass G w ≠ 0 := h6Tpos.ne'
    field_simp
  let I_avg : ℝ :=
    (1 / (6 * triMass G w)) * ∑ u : V, ∑ v : V,
      if G.Adj u v then w u * w v * commonWeight G w u v * inadmRow u v else 0
  have hI_le : I_avg ≤ (A_const C + 1) * Real.log x / Real.sqrt x := by
    have h52 : I_avg ≤ (A_const C + 1) * Real.log x / (Real.sqrt x + Real.log x) :=
      inadmissible_prob_le G w hw hx hEdge hComm hHj
    have hnum_nn : 0 ≤ (A_const C + 1) * Real.log x :=
      mul_nonneg (by linarith [A_const_nonneg hC]) hlog_pos.le
    exact h52.trans (div_le_div_of_nonneg_left hnum_nn hsqrt_pos (by linarith))
  have hinadm_sum :
      (∑ u : V, ∑ v : V, ∑ z : V,
        if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow u v else 0) =
      (6 * triMass G w) * I_avg := by
    rw [triSum_edge_eq G w inadmRow]
    dsimp only [I_avg]
    have hne : 6 * triMass G w ≠ 0 := h6Tpos.ne'
    field_simp
  have hexp_loss :
      ∑ Y : V → V → V, ν Y * (6 * (triMass G w - triMass (splitGraph G w x j Y) (fun p => w p.1))) ≤
        (6 * triMass G w) * (3 * (2 * avgTriTV G w j + ε) + 6 * I_avg) := by
    calc ∑ Y : V → V → V,
            ν Y * (6 * (triMass G w - triMass (splitGraph G w x j Y) (fun p => w p.1)))
        ≤ ∑ Y : V → V → V, ν Y *
            (∑ u : V, ∑ v : V, ∑ z : V,
              if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then
                w u * w v * w z *
                  ((if Y u v ≠ Y u z then (1 : ℝ) else 0) +
                   (if Y v u ≠ Y v z then (1 : ℝ) else 0) +
                   (if Y z u ≠ Y z v then (1 : ℝ) else 0) +
                   (if K_walk G w u j (Y u v) v < w v * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
                   (if K_walk G w v j (Y v u) u < w u * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
                   (if K_walk G w v j (Y v z) z < w z * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
                   (if K_walk G w z j (Y z v) v < w v * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
                   (if K_walk G w u j (Y u z) z < w z * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
                   (if K_walk G w z j (Y z u) u < w u * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0))
              else 0) :=
            Finset.sum_le_sum fun Y _ =>
              mul_le_mul_of_nonneg_left (splitGraph_triMass_loss_le G w hw x j Y) (hν.1 Y)
      _ = ∑ u : V, ∑ v : V, ∑ z : V,
            if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then
              w u * w v * w z *
                ((∑ Y, ν Y * (if Y u v ≠ Y u z then (1 : ℝ) else 0)) +
                 (∑ Y, ν Y * (if Y v u ≠ Y v z then (1 : ℝ) else 0)) +
                 (∑ Y, ν Y * (if Y z u ≠ Y z v then (1 : ℝ) else 0)) +
                 (∑ Y, ν Y * (if K_walk G w u j (Y u v) v < w v * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0)) +
                 (∑ Y, ν Y * (if K_walk G w v j (Y v u) u < w u * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0)) +
                 (∑ Y, ν Y * (if K_walk G w v j (Y v z) z < w z * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0)) +
                 (∑ Y, ν Y * (if K_walk G w z j (Y z v) v < w v * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0)) +
                 (∑ Y, ν Y * (if K_walk G w u j (Y u z) z < w z * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0)) +
                 (∑ Y, ν Y * (if K_walk G w z j (Y z u) u < w u * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0)))
            else 0 := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => ?_
            by_cases htri : G.Adj u v ∧ G.Adj v z ∧ G.Adj u z
            · simp only [ite_eq_left htri]
              simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun Y _ => ?_
              ring
            · simp [htri]
      _ ≤ ∑ u : V, ∑ v : V, ∑ z : V,
            if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then
              w u * w v * w z *
                ((2 * tvDist (K_walk G w u j v) (K_walk G w u j z) + ε) +
                 (2 * tvDist (K_walk G w v j u) (K_walk G w v j z) + ε) +
                 (2 * tvDist (K_walk G w z j u) (K_walk G w z j v) + ε) +
                 inadmRow u v + inadmRow v u + inadmRow v z +
                 inadmRow z v + inadmRow u z + inadmRow z u)
            else 0 := by
            refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
              Finset.sum_le_sum fun z _ => ?_
            by_cases htri : G.Adj u v ∧ G.Adj v z ∧ G.Adj u z
            · rw [ite_eq_left htri, ite_eq_left htri]
              rcases htri with ⟨huv, hvz, huz⟩
              have hwt_nn : 0 ≤ w u * w v * w z :=
                mul_nonneg (mul_nonneg (hw u).le (hw v).le) (hw z).le
              have d1 := hE_dis u v z huv huz
              have d2 := hE_dis v u z huv.symm hvz
              have d3 := hE_dis z u v huz.symm hvz.symm
              have i1 := hE_inadm u v huv
              have i2 := hE_inadm v u huv.symm
              have i3 := hE_inadm v z hvz
              have i4 := hE_inadm z v hvz.symm
              have i5 := hE_inadm u z huz
              have i6 := hE_inadm z u huz.symm
              exact mul_le_mul_of_nonneg_left (by linarith) hwt_nn
            · simp [htri]
      _ = (6 * triMass G w) * (3 * (2 * avgTriTV G w j + ε) + 6 * I_avg) := by
            let D : V → V → V → ℝ := fun a b c => 2 * tvDist (K_walk G w a j b) (K_walk G w a j c) + ε
            have hdecomp :
                (∑ u : V, ∑ v : V, ∑ z : V,
                  if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then
                    w u * w v * w z *
                      (D u v z + D v u z + D z u v +
                       inadmRow u v + inadmRow v u + inadmRow v z +
                       inadmRow z v + inadmRow u z + inadmRow z u)
                  else 0) =
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * D u v z else 0) +
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * D v u z else 0) +
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * D z u v else 0) +
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow u v else 0) +
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow v u else 0) +
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow v z else 0) +
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow z v else 0) +
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow u z else 0) +
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow z u else 0) := by
              simp only [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
                Finset.sum_congr rfl fun z _ => ?_
              split_ifs <;> ring
            change (∑ u : V, ∑ v : V, ∑ z : V,
              if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then
                w u * w v * w z *
                  (D u v z + D v u z + D z u v +
                   inadmRow u v + inadmRow v u + inadmRow v z +
                   inadmRow z v + inadmRow u z + inadmRow z u)
              else 0) = _
            rw [hdecomp]
            have hc2 : (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * D v u z else 0) =
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * D u v z else 0) :=
              triSum_swap_uv G w D
            have hc3 : (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * D z u v else 0) =
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * D u v z else 0) :=
              triSum_cycle_zuv G w D
            have hi2 : (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow v u else 0) =
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow u v else 0) :=
              triSum_swap_uv G w (fun a b _ => inadmRow a b)
            have hi3 : (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow v z else 0) =
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow u v else 0) := by
              rw [triSum_swap_uv G w (fun a b c => inadmRow a c)]
              exact triSum_swap_vz G w (fun a b _ => inadmRow a b)
            have hi4 : (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow z v else 0) =
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow u v else 0) :=
              (triSum_swap_uv G w (fun a b c => inadmRow c b)).symm.trans
                (triSum_cycle_zuv G w (fun a b _ => inadmRow a b))
            have hi5 : (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow u z else 0) =
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow u v else 0) :=
              triSum_swap_vz G w (fun a b _ => inadmRow a b)
            have hi6 : (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow z u else 0) =
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow u v else 0) :=
              triSum_cycle_zuv G w (fun a b _ => inadmRow a b)
            rw [hc2, hc3, hi2, hi3, hi4, hi5, hi6, hcorner_sum, hinadm_sum]
            ring
  -- Step 5: Combine the TV, `ε`, and inadmissibility bounds into `a_const C * log x / sqrt x`.
  have hrate :
      3 * (2 * avgTriTV G w j + ε) + 6 * I_avg ≤ a_const C * Real.log x / Real.sqrt x := by
    have hTV' : avgTriTV G w j ≤ B_const C * (Real.log x / Real.sqrt x) :=
      hTV.trans (mul_le_mul_of_nonneg_left (sqrt_log_div_le_log_div_sqrt hx) B_const_nonneg)
    have hlog_div_nn : 0 ≤ Real.log x / Real.sqrt x := div_nonneg hlog_pos.le hsqrt_pos.le
    unfold a_const
    dsimp only [ε]
    have hε_eq : 3 * (Real.log x / (6 * Real.sqrt x)) = (1 / 2 : ℝ) * (Real.log x / Real.sqrt x) := by
      ring
    have h6B : 6 * avgTriTV G w j ≤ 6 * B_const C * (Real.log x / Real.sqrt x) := by linarith
    have h6I : 6 * I_avg ≤ 6 * (A_const C + 1) * (Real.log x / Real.sqrt x) := by
      have : (A_const C + 1) * Real.log x / Real.sqrt x = (A_const C + 1) * (Real.log x / Real.sqrt x) := by ring
      linarith
    have hhead : (6 * B_const C + 1 / 2 + 6 * (A_const C + 1)) * (Real.log x / Real.sqrt x) ≤
        6 * (B_const C + A_const C + 2) * (Real.log x / Real.sqrt x) := by
      nlinarith
    have hrhs_eq :
        6 * (B_const C + A_const C + 2) * (Real.log x / Real.sqrt x) =
          6 * (B_const C + A_const C + 2) * Real.log x / Real.sqrt x := by ring
    linarith
  have hexp_bound :
      ∑ Y : V → V → V, ν Y * (6 * (triMass G w - triMass (splitGraph G w x j Y) (fun p => w p.1))) ≤
        (6 * triMass G w) * (a_const C * Real.log x / Real.sqrt x) :=
    hexp_loss.trans (mul_le_mul_of_nonneg_left hrate h6Tpos.le)
  -- Step 6: Extract a deterministic `Y₀` achieving at most the expectation.
  obtain ⟨Y₀, hY₀⟩ := exists_le_of_expectation_le hν hexp_bound
  refine ⟨splitGraph G w x j Y₀, inferInstance, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact hab.1
  · intro a₁ b₁ a₂ b₂ h₁ h₂ ha hb
    refine ⟨Prod.ext ha ?_, Prod.ext hb ?_⟩
    · rw [h₁.2.1, h₂.2.1, ha, hb]
    · rw [h₁.2.2.1, h₂.2.2.1, ha, hb]
  · intro a
    exact splitGraph_nbhdWeight_le G w hw hxpos hComm j Y₀ a
  · linarith

/-! ### Part 5: Proposition 5.4 (Combined Peeling and Splitting Reduction Step) -/

/-- **Proposition 5.4**: peeling low common-neighbor edges at threshold $x^{-1}$ and applying
Lemma 5.3 yields a positive-weighted graph on `Fin m` with the same cross-mass constant $C$,
non-increasing edge mass, neighborhood weights at most $e^{\sqrt{x}}$, and controlled triangle
loss. -/
theorem exists_reduction_step
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Fin n → ℝ) (hw : ∀ v, 0 < w v)
    {C x : ℝ} (hC : 1 ≤ C) (hx : X_thresh C < x)
    (hCM : CrossMassBound G w C)
    (hNbhd : ∀ v, nbhdWeight G w v ≤ Real.exp x) :
    ∃ (m : ℕ) (G' : SimpleGraph (Fin m)) (_ : DecidableRel G'.Adj) (w' : Fin m → ℝ),
      (∀ v, 0 < w' v) ∧
      CrossMassBound G' w' C ∧
      edgeMass G' w' ≤ edgeMass G w ∧
      (∀ v, nbhdWeight G' w' v ≤ Real.exp (Real.sqrt x)) ∧
      (1 - a_const C * Real.log x / Real.sqrt x) * triMass G w - edgeMass G w / x ≤
        triMass G' w' := by
  have hx32 : 32 ≤ x := le_trans (le_max_left _ _) hx.le
  have hxpos : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := by linarith [one_le_log_of_ge_32 hx32]
  have hrate_nn : 0 ≤ a_const C * Real.log x / Real.sqrt x := by
    have := (a_const_pos hC).le
    have := Real.sqrt_nonneg x
    positivity
  have hrate_le : a_const C * Real.log x / Real.sqrt x ≤ 1 / 4 := by
    have h := two_mul_a_const_log_div_sqrt_le_half hC hx.le
    have heq : 2 * a_const C * (Real.log x / Real.sqrt x) =
        2 * (a_const C * Real.log x / Real.sqrt x) := by ring
    linarith
  have hw_nn : ∀ v, 0 ≤ w v := fun v => (hw v).le
  -- Peel `G` at threshold `τ = x⁻¹`.
  obtain ⟨H, instH, hH_le, hH_comm, hH_tri, _, hH_cm_fn⟩ :=
    exists_peeled_subgraph G w hw_nn (inv_nonneg.mpr hxpos.le)
  have hH_cm : CrossMassBound H w C := hH_cm_fn C hCM
  have hH_nbhd : ∀ v, nbhdWeight H w v ≤ Real.exp x := fun v => by
    have hle : nbhdWeight H w v ≤ nbhdWeight G w v := by
      unfold nbhdWeight
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases hHu : H.Adj v u
      · rw [ite_eq_left hHu, ite_eq_left (hH_le hHu)]
      · rw [ite_eq_right hHu]
        split_ifs
        · exact hw_nn u
        · exact le_rfl
    exact hle.trans (hNbhd v)
  by_cases hEdge : ∃ u v, H.Adj u v
  · -- Nonempty peeled graph: apply Lemma 5.3 and re-index `Fin n × Fin n` to `Fin m`.
    obtain ⟨H', instH', hmap, hinj, hNbhd', hTri'⟩ :=
      exists_split_step H w hw hC hx32 hH_cm hEdge hH_nbhd hH_comm
    let m : ℕ := Fintype.card (Fin n × Fin n)
    let e : (Fin n × Fin n) ≃ Fin m := Fintype.equivFin (Fin n × Fin n)
    let G' : SimpleGraph (Fin m) := H'.comap e.symm
    let instG' : DecidableRel G'.Adj := fun i j => instH' (e.symm i) (e.symm j)
    let π : Fin m → Fin n := fun i => (e.symm i).1
    let w' : Fin m → ℝ := fun i => w (π i)
    have hmapG : ∀ i j, G'.Adj i j → G.Adj (π i) (π j) := fun i j hij =>
      hH_le (hmap (e.symm i) (e.symm j) hij)
    have hinjG : ∀ i₁ j₁ i₂ j₂, G'.Adj i₁ j₁ → G'.Adj i₂ j₂ →
        π i₁ = π i₂ → π j₁ = π j₂ → i₁ = i₂ ∧ j₁ = j₂ := by
      intro i₁ j₁ i₂ j₂ h₁ h₂ hi hj
      have hpair := hinj (e.symm i₁) (e.symm j₁) (e.symm i₂) (e.symm j₂) h₁ h₂ hi hj
      exact ⟨e.symm.injective hpair.1, e.symm.injective hpair.2⟩
    have hG'_nbhd : ∀ i : Fin m, nbhdWeight G' w' i ≤ Real.exp (Real.sqrt x) := fun i => by
      have heq : nbhdWeight G' w' i = nbhdWeight H' (fun p => w p.1) (e.symm i) := by
        unfold nbhdWeight
        exact Equiv.sum_comp e.symm (fun p => if H'.Adj (e.symm i) p then w p.1 else 0)
      rw [heq]
      exact hNbhd' (e.symm i)
    have hG'_tri : triMass G' w' = triMass H' (fun p => w p.1) := by
      unfold triMass
      congr 1
      have h1 : ∀ a b : Fin n × Fin n,
          (∑ k : Fin m,
            if H'.Adj a b ∧ H'.Adj b (e.symm k) ∧ H'.Adj a (e.symm k) then
              w a.1 * w b.1 * w (e.symm k).1 else 0) =
          (∑ c : Fin n × Fin n,
            if H'.Adj a b ∧ H'.Adj b c ∧ H'.Adj a c then w a.1 * w b.1 * w c.1 else 0) :=
        fun a b => Equiv.sum_comp e.symm
          (fun c => if H'.Adj a b ∧ H'.Adj b c ∧ H'.Adj a c then w a.1 * w b.1 * w c.1 else 0)
      have h2 : ∀ a : Fin n × Fin n,
          (∑ j : Fin m, ∑ k : Fin m,
            if H'.Adj a (e.symm j) ∧ H'.Adj (e.symm j) (e.symm k) ∧ H'.Adj a (e.symm k) then
              w a.1 * w (e.symm j).1 * w (e.symm k).1 else 0) =
          (∑ b : Fin n × Fin n, ∑ c : Fin n × Fin n,
            if H'.Adj a b ∧ H'.Adj b c ∧ H'.Adj a c then w a.1 * w b.1 * w c.1 else 0) := fun a => by
        simp_rw [h1 a]
        exact Equiv.sum_comp e.symm
          (fun b => ∑ c : Fin n × Fin n,
            if H'.Adj a b ∧ H'.Adj b c ∧ H'.Adj a c then w a.1 * w b.1 * w c.1 else 0)
      change (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
        if H'.Adj (e.symm i) (e.symm j) ∧ H'.Adj (e.symm j) (e.symm k) ∧
          H'.Adj (e.symm i) (e.symm k) then
          w (e.symm i).1 * w (e.symm j).1 * w (e.symm k).1 else 0) = _
      simp_rw [h2]
      exact Equiv.sum_comp e.symm
        (fun a => ∑ b : Fin n × Fin n, ∑ c : Fin n × Fin n,
          if H'.Adj a b ∧ H'.Adj b c ∧ H'.Adj a c then w a.1 * w b.1 * w c.1 else 0)
    refine ⟨m, G', instG', w', fun i => hw (π i),
      crossMassBound_of_dirEdgeInj G G' w hw_nn π hmapG hinjG hCM,
      edgeMass_le_of_dirEdgeInj G G' w hw_nn π hmapG hinjG,
      hG'_nbhd, ?_⟩
    rw [hG'_tri]
    have hcoeff_nn : 0 ≤ 1 - a_const C * Real.log x / Real.sqrt x := by linarith
    have hcoeff_le1 : 1 - a_const C * Real.log x / Real.sqrt x ≤ 1 := by linarith
    have hem_div_nn : 0 ≤ edgeMass G w / x := div_nonneg (edgeMass_nonneg' G hw_nn) hxpos.le
    have hH_tri' : triMass G w - edgeMass G w / x ≤ triMass H w := by
      have : x⁻¹ * edgeMass G w = edgeMass G w / x := by ring
      linarith
    calc (1 - a_const C * Real.log x / Real.sqrt x) * triMass G w - edgeMass G w / x
        ≤ (1 - a_const C * Real.log x / Real.sqrt x) * triMass G w -
            (1 - a_const C * Real.log x / Real.sqrt x) * (edgeMass G w / x) := by nlinarith
      _ = (1 - a_const C * Real.log x / Real.sqrt x) * (triMass G w - edgeMass G w / x) := by ring
      _ ≤ (1 - a_const C * Real.log x / Real.sqrt x) * triMass H w :=
            mul_le_mul_of_nonneg_left hH_tri' hcoeff_nn
      _ ≤ triMass H' (fun p => w p.1) := hTri'
  · -- Empty peeled graph: return the empty graph on `Fin 0`.
    push Not at hEdge
    have htriH0 : triMass H w = 0 := by
      unfold triMass
      have h0 : ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
          (if H.Adj u v ∧ H.Adj v z ∧ H.Adj u z then w u * w v * w z else 0) = 0 :=
        Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun z _ => by
          simp [hEdge u v]
      rw [h0, mul_zero]
    have htriG_le : triMass G w ≤ edgeMass G w / x := by
      have : x⁻¹ * edgeMass G w = edgeMass G w / x := by ring
      linarith
    have hw_eq : (fun a : Fin 0 => w (Fin.elim0 a)) = Fin.elim0 := by
      funext a; exact Fin.elim0 a
    have hG0_cm : CrossMassBound (⊥ : SimpleGraph (Fin 0)) Fin.elim0 C := by
      rw [← hw_eq]
      exact crossMassBound_of_dirEdgeInj G (⊥ : SimpleGraph (Fin 0)) w hw_nn Fin.elim0
        (fun a _ _ => Fin.elim0 a) (fun a _ _ _ _ _ _ _ => Fin.elim0 a) hCM
    have hG0_em : edgeMass (⊥ : SimpleGraph (Fin 0)) Fin.elim0 ≤ edgeMass G w := by
      rw [← hw_eq]
      exact edgeMass_le_of_dirEdgeInj G (⊥ : SimpleGraph (Fin 0)) w hw_nn Fin.elim0
        (fun a _ _ => Fin.elim0 a) (fun a _ _ _ _ _ _ _ => Fin.elim0 a)
    refine ⟨0, (⊥ : SimpleGraph (Fin 0)), inferInstance, Fin.elim0,
      fun v => Fin.elim0 v, hG0_cm, hG0_em, fun v => Fin.elim0 v, ?_⟩
    have htri0 : triMass (⊥ : SimpleGraph (Fin 0)) Fin.elim0 = 0 := by
      unfold triMass; simp
    rw [htri0]
    have htriG_nn : 0 ≤ triMass G w := triMass_nonneg' G hw_nn
    nlinarith

/-! ### Part 6: Iteration Helpers, Theorem 3.1, and Corollary (5.10) -/

/-- Repeated square-root parameter sequence $x_0, \sqrt{x_0}, \sqrt{\sqrt{x_0}}, \dots$ -/
private noncomputable def stepSeq (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | i + 1 => Real.sqrt (stepSeq x₀ i)

private lemma stepSeq_ge_one {x₀ : ℝ} (hx₀ : 1 ≤ x₀) (i : ℕ) : 1 ≤ stepSeq x₀ i := by
  induction i with
  | zero => exact hx₀
  | succ i ih =>
    change 1 ≤ Real.sqrt (stepSeq x₀ i)
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith

private lemma stepSeq_pow {x₀ : ℝ} (hx₀ : 1 ≤ x₀) (i : ℕ) :
    (stepSeq x₀ i) ^ (2 ^ i) = x₀ := by
  induction i with
  | zero => simp [stepSeq]
  | succ i ih =>
    have hnn : 0 ≤ stepSeq x₀ i := by linarith [stepSeq_ge_one hx₀ i]
    calc (stepSeq x₀ (i + 1)) ^ (2 ^ (i + 1))
        = (Real.sqrt (stepSeq x₀ i)) ^ (2 * 2 ^ i) := by rw [pow_succ']; rfl
      _ = ((Real.sqrt (stepSeq x₀ i)) ^ (2 : ℕ)) ^ (2 ^ i) := pow_mul _ _ _
      _ = (stepSeq x₀ i) ^ (2 ^ i) := by rw [Real.sq_sqrt hnn]
      _ = x₀ := ih

private lemma stepSeq_reverse {x₀ : ℝ} (hx₀ : 1 ≤ x₀) (j : ℕ) :
    ∀ r ≤ j, stepSeq x₀ (j - r) = (stepSeq x₀ j) ^ (2 ^ r) := by
  intro r
  induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro hr
    have hr' : r ≤ j := Nat.le_of_succ_le hr
    have hsub : j - r = (j - (r + 1)) + 1 := by omega
    have hnn : 0 ≤ stepSeq x₀ (j - (r + 1)) := by
      linarith [stepSeq_ge_one hx₀ (j - (r + 1))]
    have hih := ih hr'
    rw [hsub] at hih
    calc stepSeq x₀ (j - (r + 1))
        = (Real.sqrt (stepSeq x₀ (j - (r + 1)))) ^ (2 : ℕ) := (Real.sq_sqrt hnn).symm
      _ = (stepSeq x₀ ((j - (r + 1)) + 1)) ^ (2 : ℕ) := rfl
      _ = ((stepSeq x₀ j) ^ (2 ^ r)) ^ (2 : ℕ) := by rw [hih]
      _ = (stepSeq x₀ j) ^ (2 ^ (r + 1)) := by rw [← pow_mul, pow_succ]

private lemma exists_stepSeq_le {x₀ X : ℝ} (hx₀ : 1 ≤ x₀) (hX : 2 ≤ X) :
    ∃ k : ℕ, stepSeq x₀ k ≤ X := by
  let k : ℕ := Nat.ceil x₀
  refine ⟨k, ?_⟩
  by_contra hgt
  push Not at hgt
  have h2lt : (2 : ℝ) < stepSeq x₀ k := lt_of_le_of_lt hX hgt
  have hpow_lt : (2 : ℝ) ^ (2 ^ k) < x₀ := by
    rw [← stepSeq_pow hx₀ k]
    exact pow_lt_pow_left₀ h2lt (by norm_num) (pow_ne_zero k (by norm_num))
  have hk_lt_nat : k < 2 ^ (2 ^ k) := lt_trans Nat.lt_two_pow_self Nat.lt_two_pow_self
  have hk_lt : (k : ℝ) < (2 : ℝ) ^ (2 ^ k) := by exact_mod_cast hk_lt_nat
  have hx₀_le : x₀ ≤ (k : ℝ) := Nat.le_ceil x₀
  linarith

private lemma log_div_sqrt_pow_two_pow_le {y : ℝ} (hy : 32 ≤ y) (r : ℕ) :
    Real.log (y ^ (2 ^ r)) / Real.sqrt (y ^ (2 ^ r)) ≤
      (1 / 2 : ℝ) ^ r * (Real.log y / Real.sqrt y) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hyr : 32 ≤ y ^ (2 ^ r) := by
      have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
      calc (32 : ℝ) ≤ y := hy
        _ = y ^ (1 : ℕ) := (pow_one y).symm
        _ ≤ y ^ (2 ^ r) := pow_le_pow_right₀ (by linarith) h1
    have hpow : y ^ (2 ^ (r + 1)) = (y ^ (2 ^ r)) ^ (2 : ℕ) := by
      rw [pow_succ, pow_mul]
    rw [hpow]
    calc Real.log ((y ^ (2 ^ r)) ^ (2 : ℕ)) / Real.sqrt ((y ^ (2 ^ r)) ^ (2 : ℕ))
        ≤ (1 / 2 : ℝ) * (Real.log (y ^ (2 ^ r)) / Real.sqrt (y ^ (2 ^ r))) :=
            log_div_sqrt_sq_le_half hyr
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ r * (Real.log y / Real.sqrt y)) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 2 : ℝ) ^ (r + 1) * (Real.log y / Real.sqrt y) := by rw [pow_succ']; ring

private lemma inv_pow_two_pow_le {y : ℝ} (hy : 32 ≤ y) (r : ℕ) :
    1 / (y ^ (2 ^ r)) ≤ (1 / 2 : ℝ) ^ r * (1 / y) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hyr : 32 ≤ y ^ (2 ^ r) := by
      have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
      calc (32 : ℝ) ≤ y := hy
        _ = y ^ (1 : ℕ) := (pow_one y).symm
        _ ≤ y ^ (2 ^ r) := pow_le_pow_right₀ (by linarith) h1
    have hpow : y ^ (2 ^ (r + 1)) = (y ^ (2 ^ r)) ^ (2 : ℕ) := by
      rw [pow_succ, pow_mul]
    rw [hpow]
    have hstep : 1 / (y ^ (2 ^ r)) ^ (2 : ℕ) ≤ (1 / 2 : ℝ) * (1 / (y ^ (2 ^ r))) := by
      have hyr_pos : 0 < y ^ (2 ^ r) := by linarith
      rw [show (1 / (y ^ (2 ^ r)) ^ (2 : ℕ) : ℝ) = (1 / y ^ (2 ^ r)) * (1 / y ^ (2 ^ r)) by ring]
      have hhalf : 1 / y ^ (2 ^ r) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hyr_pos (by norm_num)]
        linarith
      exact mul_le_mul_of_nonneg_right hhalf (div_nonneg zero_le_one hyr_pos.le)
    calc 1 / (y ^ (2 ^ r)) ^ (2 : ℕ)
        ≤ (1 / 2 : ℝ) * (1 / (y ^ (2 ^ r))) := hstep
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ r * (1 / y)) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 2 : ℝ) ^ (r + 1) * (1 / y) := by rw [pow_succ']; ring

private lemma sum_half_pow_le_two (k : ℕ) :
    ∑ r ∈ Finset.range k, (1 / 2 : ℝ) ^ r ≤ 2 := by
  have hexact : ∑ r ∈ Finset.range k, (1 / 2 : ℝ) ^ r = 2 - 2 * (1 / 2 : ℝ) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [hexact]
  have hnn : 0 ≤ 2 * (1 / 2 : ℝ) ^ k := by positivity
  linarith

private lemma one_sub_sum_le_prod_one_sub {ε : ℕ → ℝ} :
    ∀ (k : ℕ), (∀ i < k, 0 ≤ ε i ∧ ε i ≤ 1) →
      1 - ∑ i ∈ Finset.range k, ε i ≤ ∏ i ∈ Finset.range k, (1 - ε i)
  | 0, _ => by simp
  | k + 1, hε => by
    have hprev := one_sub_sum_le_prod_one_sub k (fun i hi => hε i (Nat.lt_succ_of_lt hi))
    have hk := hε k (Nat.lt_succ_self k)
    have hS_nn : 0 ≤ ∑ i ∈ Finset.range k, ε i :=
      Finset.sum_nonneg fun i hi => (hε i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))).1
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hmul := mul_le_mul_of_nonneg_right hprev (sub_nonneg.mpr hk.2)
    nlinarith

/-- **Theorem 3.1**: every positive-vertex-weighted finite graph satisfying the cross-mass bound
with constant $C \ge 1$ obeys $T_G(w) \le C_{\triangle}(C) M_G(w)$. -/
theorem triMass_le_of_crossMassBound
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Fin n → ℝ) (hw : ∀ v, 0 < w v)
    {C : ℝ} (hC : 1 ≤ C) (hCM : CrossMassBound G w C) :
    triMass G w ≤ C_tri C * edgeMass G w := by
  classical
  have hw_nn : ∀ v, 0 ≤ w v := fun v => (hw v).le
  have hem_nn : 0 ≤ edgeMass G w := edgeMass_nonneg' G hw_nn
  have htri_nn : 0 ≤ triMass G w := triMass_nonneg' G hw_nn
  have hX32 : 32 ≤ X_thresh C := le_max_left _ _
  let x₀ : ℝ := max (X_thresh C) (Real.log (1 + ∑ v : Fin n, w v))
  have hx₀_ge_X : X_thresh C ≤ x₀ := le_max_left _ _
  have hx₀_ge_1 : 1 ≤ x₀ := by linarith
  have hNbhd0 : ∀ v : Fin n, nbhdWeight G w v ≤ Real.exp x₀ := fun v => by
    have hsum_nn : 0 ≤ ∑ u : Fin n, w u := Finset.sum_nonneg fun u _ => hw_nn u
    have h1 : nbhdWeight G w v ≤ ∑ u : Fin n, w u := by
      unfold nbhdWeight
      refine Finset.sum_le_sum fun u _ => ?_
      split_ifs
      · exact le_rfl
      · exact hw_nn u
    have h2 : 1 + ∑ u : Fin n, w u ≤ Real.exp x₀ := by
      rw [← Real.exp_log (by linarith : (0 : ℝ) < 1 + ∑ u : Fin n, w u)]
      exact Real.exp_le_exp.mpr (le_max_right _ _)
    linarith
  have h_exists : ∃ k : ℕ, stepSeq x₀ k ≤ X_thresh C :=
    exists_stepSeq_le hx₀_ge_1 (by linarith)
  let k : ℕ := Nat.find h_exists
  have hk_le : stepSeq x₀ k ≤ X_thresh C := Nat.find_spec h_exists
  have hk_gt : ∀ i < k, X_thresh C < stepSeq x₀ i := fun i hi =>
    lt_of_not_ge (Nat.find_min h_exists hi)
  let f : ℝ → ℝ := fun t => Real.log t / Real.sqrt t
  -- Step 1: Bound the total multiplicative loss `∑ ε_i ≤ 1 / 2` and additive loss `∑ 1 / x_i ≤ 1`.
  have hε_bounds : ∀ i < k, 0 ≤ a_const C * f (stepSeq x₀ i) ∧
      a_const C * f (stepSeq x₀ i) ≤ 1 := fun i hi => by
    have hgt : X_thresh C < stepSeq x₀ i := hk_gt i hi
    have h32 : 32 ≤ stepSeq x₀ i := le_trans hX32 hgt.le
    have hf_nn : 0 ≤ f (stepSeq x₀ i) :=
      div_nonneg (by linarith [one_le_log_of_ge_32 h32]) (Real.sqrt_nonneg _)
    have hhalf := two_mul_a_const_log_div_sqrt_le_half hC hgt.le
    refine ⟨mul_nonneg (a_const_pos hC).le hf_nn, ?_⟩
    dsimp only [f]
    linarith
  have hsum_eps : ∑ i ∈ Finset.range k, a_const C * f (stepSeq x₀ i) ≤ 1 / 2 := by
    cases hk_eq : k with
    | zero => simp
    | succ m =>
      set y : ℝ := stepSeq x₀ m
      have hy_gt : X_thresh C < y := hk_gt m (by omega)
      have hy32 : 32 ≤ y := le_trans hX32 hy_gt.le
      have hrefl :
          ∑ i ∈ Finset.range (m + 1), a_const C * f (stepSeq x₀ i) =
            ∑ r ∈ Finset.range (m + 1), a_const C * f (stepSeq x₀ (m - r)) := by
        simpa [Nat.add_sub_cancel] using
          (Finset.sum_range_reflect (fun i => a_const C * f (stepSeq x₀ i)) (m + 1)).symm
      rw [hrefl]
      calc ∑ r ∈ Finset.range (m + 1), a_const C * f (stepSeq x₀ (m - r))
          = ∑ r ∈ Finset.range (m + 1), a_const C * f (y ^ (2 ^ r)) := by
              refine Finset.sum_congr rfl fun r hr => ?_
              have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
              rw [stepSeq_reverse hx₀_ge_1 m r hrm]
        _ ≤ ∑ r ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ r * (a_const C * f y) := by
              refine Finset.sum_le_sum fun r _ => ?_
              have h1 := mul_le_mul_of_nonneg_left (log_div_sqrt_pow_two_pow_le hy32 r)
                (a_const_pos hC).le
              dsimp only [f]
              linarith
        _ = (∑ r ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ r) * (a_const C * f y) :=
              (Finset.sum_mul ..).symm
        _ ≤ 2 * (a_const C * f y) := by
              have hfy_nn : 0 ≤ a_const C * f y :=
                mul_nonneg (a_const_pos hC).le
                  (div_nonneg (by linarith [one_le_log_of_ge_32 hy32]) (Real.sqrt_nonneg _))
              exact mul_le_mul_of_nonneg_right (sum_half_pow_le_two (m + 1)) hfy_nn
        _ ≤ 1 / 2 := by
              have := two_mul_a_const_log_div_sqrt_le_half hC hy_gt.le
              dsimp only [f]
              linarith
  have hsum_inv : ∑ i ∈ Finset.range k, (1 / stepSeq x₀ i) ≤ 1 := by
    cases hk_eq : k with
    | zero => simp
    | succ m =>
      set y : ℝ := stepSeq x₀ m
      have hy_gt : X_thresh C < y := hk_gt m (by omega)
      have hy32 : 32 ≤ y := le_trans hX32 hy_gt.le
      have hrefl :
          ∑ i ∈ Finset.range (m + 1), (1 / stepSeq x₀ i) =
            ∑ r ∈ Finset.range (m + 1), (1 / stepSeq x₀ (m - r)) := by
        simpa [Nat.add_sub_cancel] using
          (Finset.sum_range_reflect (fun i => 1 / stepSeq x₀ i) (m + 1)).symm
      rw [hrefl]
      calc ∑ r ∈ Finset.range (m + 1), (1 / stepSeq x₀ (m - r))
          = ∑ r ∈ Finset.range (m + 1), (1 / y ^ (2 ^ r)) := by
              refine Finset.sum_congr rfl fun r hr => ?_
              have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
              rw [stepSeq_reverse hx₀_ge_1 m r hrm]
        _ ≤ ∑ r ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ r * (1 / y) :=
              Finset.sum_le_sum fun r _ => inv_pow_two_pow_le hy32 r
        _ = (∑ r ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ r) * (1 / y) := (Finset.sum_mul ..).symm
        _ ≤ 2 * (1 / y) :=
              mul_le_mul_of_nonneg_right (sum_half_pow_le_two (m + 1)) (by positivity)
        _ ≤ 1 := by
              have hypos : 0 < y := by linarith
              rw [mul_one_div, div_le_one hypos]
              linarith
  -- Step 2: Iterate Proposition 5.4 for `i = 0, 1, ..., k`.
  have hiter : ∀ i ≤ k,
      ∃ (m : ℕ) (Gi : SimpleGraph (Fin m)) (_ : DecidableRel Gi.Adj) (wi : Fin m → ℝ),
        (∀ v, 0 < wi v) ∧
        CrossMassBound Gi wi C ∧
        edgeMass Gi wi ≤ edgeMass G w ∧
        (∀ v, nbhdWeight Gi wi v ≤ Real.exp (stepSeq x₀ i)) ∧
        (∏ j ∈ Finset.range i, (1 - a_const C * f (stepSeq x₀ j))) * triMass G w -
          edgeMass G w * (∑ j ∈ Finset.range i, (1 / stepSeq x₀ j)) ≤ triMass Gi wi := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨n, G, inferInstance, w, hw, hCM, le_rfl, hNbhd0, ?_⟩
      simp
    | succ i ih =>
      intro hi_le
      have hi_lt : i < k := hi_le
      obtain ⟨mi, Gi, instGi, wi, hwi, hCMi, hemi, hnbi, htrii⟩ := ih (Nat.le_of_succ_le hi_le)
      have hx_gt : X_thresh C < stepSeq x₀ i := hk_gt i hi_lt
      obtain ⟨m', G', instG', w', hw', hCM', hem', hnb', htri'⟩ :=
        exists_reduction_step Gi wi hwi hC hx_gt hCMi hnbi
      have hεi := hε_bounds i hi_lt
      have hc_nn : 0 ≤ 1 - a_const C * f (stepSeq x₀ i) := sub_nonneg.mpr hεi.2
      have hc_le1 : 1 - a_const C * f (stepSeq x₀ i) ≤ 1 := by linarith [hεi.1]
      have hSi_nn : 0 ≤ ∑ j ∈ Finset.range i, (1 / stepSeq x₀ j) :=
        Finset.sum_nonneg fun j _ => div_nonneg zero_le_one (by linarith [stepSeq_ge_one hx₀_ge_1 j])
      have hxi_pos : 0 < stepSeq x₀ i := by linarith [stepSeq_ge_one hx₀_ge_1 i]
      refine ⟨m', G', instG', w', hw', hCM', hem'.trans hemi, hnb', ?_⟩
      rw [Finset.prod_range_succ, Finset.sum_range_succ]
      have h1 :
          (1 - a_const C * f (stepSeq x₀ i)) *
            ((∏ j ∈ Finset.range i, (1 - a_const C * f (stepSeq x₀ j))) * triMass G w -
              edgeMass G w * (∑ j ∈ Finset.range i, (1 / stepSeq x₀ j))) ≤
          (1 - a_const C * f (stepSeq x₀ i)) * triMass Gi wi :=
        mul_le_mul_of_nonneg_left htrii hc_nn
      have h2 : edgeMass Gi wi / stepSeq x₀ i ≤ edgeMass G w / stepSeq x₀ i :=
        div_le_div_of_nonneg_right hemi hxi_pos.le
      have h3 : (1 - a_const C * f (stepSeq x₀ i)) *
          (edgeMass G w * (∑ j ∈ Finset.range i, (1 / stepSeq x₀ j))) ≤
          edgeMass G w * (∑ j ∈ Finset.range i, (1 / stepSeq x₀ j)) := by
        nlinarith [mul_nonneg hem_nn hSi_nn]
      have h4 : a_const C * Real.log (stepSeq x₀ i) / Real.sqrt (stepSeq x₀ i) =
          a_const C * f (stepSeq x₀ i) := by
        dsimp only [f]; ring
      rw [h4] at htri'
      have h5 : edgeMass G w * (1 / stepSeq x₀ i) = edgeMass G w / stepSeq x₀ i := by ring
      linarith
  -- Step 3: Conclude at `i = k` using `triMass_le_of_nbhdWeight_le`.
  obtain ⟨mk, Gk, instGk, wk, hwk, _, hemk, hnbk, htrik⟩ := hiter k le_rfl
  have hnbk_X : ∀ v : Fin mk, nbhdWeight Gk wk v ≤ Real.exp (X_thresh C) := fun v =>
    (hnbk v).trans (Real.exp_le_exp.mpr hk_le)
  have hupper : triMass Gk wk ≤ (Real.exp (X_thresh C) / 3) * edgeMass G w := by
    calc triMass Gk wk
        ≤ (Real.exp (X_thresh C) / 3) * edgeMass Gk wk :=
            triMass_le_of_nbhdWeight_le Gk wk (fun v => (hwk v).le) hnbk_X
      _ ≤ (Real.exp (X_thresh C) / 3) * edgeMass G w :=
            mul_le_mul_of_nonneg_left hemk (by positivity)
  have hprod_ge : (1 / 2 : ℝ) ≤ ∏ j ∈ Finset.range k, (1 - a_const C * f (stepSeq x₀ j)) := by
    have hbern := one_sub_sum_le_prod_one_sub k hε_bounds
    linarith
  have hlower : (1 / 2 : ℝ) * triMass G w - edgeMass G w ≤ triMass Gk wk := by
    have h1 : (1 / 2 : ℝ) * triMass G w ≤
        (∏ j ∈ Finset.range k, (1 - a_const C * f (stepSeq x₀ j))) * triMass G w :=
      mul_le_mul_of_nonneg_right hprod_ge htri_nn
    have h2 : edgeMass G w * (∑ j ∈ Finset.range k, (1 / stepSeq x₀ j)) ≤ edgeMass G w := by
      calc edgeMass G w * (∑ j ∈ Finset.range k, (1 / stepSeq x₀ j))
          ≤ edgeMass G w * 1 := mul_le_mul_of_nonneg_left hsum_inv hem_nn
        _ = edgeMass G w := mul_one _
    linarith
  unfold C_tri
  linarith

/-- **Corollary (5.10)**: for every $K_r$-free graph ($r \ge 2$) and every maximizer `w` of
`potF H`, the triangle mass obeys $T_H(w) \le C_{\triangle}(16 r^2) M_H(w)$. -/
theorem triMass_le_of_isMaxPotF
    {r : ℕ} (hr : 2 ≤ r)
    {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (w : Fin m → ℝ) (hKr : H.CliqueFree r) (hw : IsMaxPotF H w) :
    triMass H w ≤ C_tri (16 * (r : ℝ) ^ (2 : ℕ)) * edgeMass H w := by
  have hw_pos : ∀ v, 0 < w v := fun v => (isMaxPotF_pos_and_stationarity H hw v).1
  have hC : 1 ≤ 16 * (r : ℝ) ^ (2 : ℕ) := by
    have hr' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  have hCM : CrossMassBound H w (16 * (r : ℝ) ^ (2 : ℕ)) :=
    crossMassBound_of_isMaxPotF hr H hKr hw
  exact triMass_le_of_crossMassBound H w hw_pos hC hCM

end AEKS
end

/-! ### Upstream module `Erdos620/AEKSIndSet.lean` -/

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
# From Triangle Mass to Independent Sets (AEKS Section 6)

This module formalizes Section 6 (Proposition 6.1) of the AEKS proof and the degree-threshold
deduction of the lower bound for Erdős Problem 620:

1. `exists_indepSet_of_triMass_bound`: Given a uniform triangle-mass bound
   `triMass H w ≤ B * edgeMass H w` for `potF`-maximizers on $K_r$-free graphs, every $K_r$-free
   graph on $n$ vertices with maximum degree at most $\Delta \ge 3$ has an independent set of size
   at least $n \log \Delta / (4 (3 + \frac{3}{2} B) \Delta)$.
2. `erdos_620_lower_of_triMass_bound`: Setting $\Delta = \sqrt{n \log n}$ and branching on whether
   a vertex of degree at least $\Delta$ exists yields a triangle-free induced subgraph of size
   $\Omega(\sqrt{n \log n})$ in every $K_4$-free graph on $n$ vertices.
-/

namespace AEKS

/-! ### Part 1: Elementary Real and Graph Weight Helpers -/

private lemma one_le_log_of_three_le {Δ : ℝ} (hΔ : 3 ≤ Δ) : 1 ≤ Real.log Δ := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

private lemma log_le_one_add_quarter {t : ℝ} (ht : 0 < t) : Real.log t ≤ 1 + t / 4 := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos ht (by norm_num : (0 : ℝ) < 4))
  rw [Real.log_div ht.ne' (by norm_num : (4 : ℝ) ≠ 0)] at h1
  have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
    have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have hlog4 : Real.log 4 ≤ 2 := (Real.log_le_iff_le_exp (by norm_num)).mpr hexp2
  linarith

private lemma sum_mul_nbhdWeight_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) :
    ∑ v : V, w v * nbhdWeight G w v = 2 * edgeMass G w := by
  unfold nbhdWeight edgeMass
  have h : ∑ v : V, w v * ∑ u : V, (if G.Adj v u then w u else 0) =
      ∑ v : V, ∑ u : V, (if G.Adj v u then w v * w u else 0) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> ring
  rw [h]
  ring

private lemma sum_nbhdWeight_eq_sum_degree_mul {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) :
    ∑ v : V, nbhdWeight G w v = ∑ v : V, (G.degree v : ℝ) * w v := by
  unfold nbhdWeight
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h1 : (∑ v : V, if G.Adj v u then w u else 0) =
      ∑ v : V, if G.Adj u v then w u else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hadj : G.Adj v u
    · rw [ite_eq_left hadj, ite_eq_left hadj.symm]
    · rw [ite_eq_right hadj, ite_eq_right (fun h => hadj h.symm)]
  rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 2
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext v
  simp [SimpleGraph.mem_neighborFinset]

private lemma wSum_closedNbhd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (v : V) :
    wSum w (insert v (G.neighborFinset v)) = w v + nbhdWeight G w v := by
  unfold wSum nbhdWeight
  have hv_notMem : v ∉ G.neighborFinset v := by
    simp [SimpleGraph.mem_neighborFinset]
  rw [Finset.sum_insert hv_notMem]
  congr 1
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext u
  simp [SimpleGraph.mem_neighborFinset]

/-! ### Part 2: Closed-Neighborhood Deletion Cost and Weighted Average (6.2)–(6.3) -/

private lemma potF_sub_zero_on_closedNbhd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → ℝ} (hw : IsMaxPotF G w) (v : V) :
    let Av : Finset V := insert v (G.neighborFinset v)
    let q : V → ℝ := fun x => if x ∈ Av then 0 else w x
    potF G w - potF G q = wSum w Av + edgeMass G (fun x => if x ∈ Av then w x else 0) := by
  intro Av q
  have hq : ∀ x : V, 0 ≤ q x := fun x => by
    dsimp [q]
    split_ifs
    · exact le_rfl
    · exact hw.1 x
  have hsub := (potF_sub_eq_of_isMaxPotF G hw hq).2
  rw [hsub]
  congr 1
  · unfold wSum
    have hfilt : (Finset.univ.filter (fun x : V => x ∈ Av)) = Av := by
      ext x; simp
    have hsum : (∑ x : V, (q x * Real.log (q x / w x) - q x + w x)) =
        ∑ x : V, (if x ∈ Av then w x else 0) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp [q]
      by_cases hx : x ∈ Av
      · simp [hx]
      · have hwx : 0 < w x := (isMaxPotF_pos_and_stationarity G hw x).1
        simp [hx, div_self hwx.ne']
    rw [hsum, ← Finset.sum_filter, hfilt]
  · unfold edgeMass
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    dsimp [q]
    by_cases ha : a ∈ Av <;> by_cases hb : b ∈ Av <;> simp [ha, hb]

private lemma weighted_deletion_cost_sum_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → ℝ} (hw : IsMaxPotF G w) :
    ∑ v : V, w v * (wSum w (insert v (G.neighborFinset v)) +
      edgeMass G (fun x => if x ∈ insert v (G.neighborFinset v) then w x else 0)) ≤
    (∑ v : V, w v) + 4 * edgeMass G w + 3 * triMass G w := by
  have hw_pos : ∀ v : V, 0 < w v := fun v => (isMaxPotF_pos_and_stationarity G hw v).1
  have hw_le1 : ∀ v : V, w v ≤ 1 := fun v => (isMaxPotF_pos_and_stationarity G hw v).2.1
  have hsplit :
      ∑ v : V, w v * (wSum w (insert v (G.neighborFinset v)) +
        edgeMass G (fun x => if x ∈ insert v (G.neighborFinset v) then w x else 0)) =
      (∑ v : V, w v * wSum w (insert v (G.neighborFinset v))) +
      (∑ v : V, w v * edgeMass G (fun x => if x ∈ insert v (G.neighborFinset v) then w x else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hsplit]
  have hpart1 : ∑ v : V, w v * wSum w (insert v (G.neighborFinset v)) ≤
      (∑ v : V, w v) + 2 * edgeMass G w := by
    have heq : ∑ v : V, w v * wSum w (insert v (G.neighborFinset v)) =
        (∑ v : V, w v * w v) + ∑ v : V, w v * nbhdWeight G w v := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [wSum_closedNbhd G w v]
      ring
    rw [heq, sum_mul_nbhdWeight_eq G w]
    have hsq : ∑ v : V, w v * w v ≤ ∑ v : V, w v :=
      Finset.sum_le_sum fun v _ => by nlinarith [hw_pos v, hw_le1 v]
    linarith
  have hpart2 :
      ∑ v : V, w v * edgeMass G (fun x => if x ∈ insert v (G.neighborFinset v) then w x else 0) ≤
      2 * edgeMass G w + 3 * triMass G w := by
    have hrearr :
        ∑ v : V, w v * edgeMass G (fun x => if x ∈ insert v (G.neighborFinset v) then w x else 0) =
        (1 / 2 : ℝ) * ∑ a : V, ∑ b : V,
          (if G.Adj a b then
            ∑ v : V, (if a ∈ insert v (G.neighborFinset v) ∧ b ∈ insert v (G.neighborFinset v)
              then w v * (w a * w b) else 0)
          else 0) := by
      unfold edgeMass
      have h1 :
          ∑ v : V, w v * ((1 / 2 : ℝ) * ∑ a : V, ∑ b : V,
            if G.Adj a b then
              (if a ∈ insert v (G.neighborFinset v) then w a else 0) *
              (if b ∈ insert v (G.neighborFinset v) then w b else 0)
            else 0) =
          (1 / 2 : ℝ) * ∑ v : V, ∑ a : V, ∑ b : V,
            if G.Adj a b then
              (if a ∈ insert v (G.neighborFinset v) ∧ b ∈ insert v (G.neighborFinset v)
                then w v * (w a * w b) else 0)
            else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← mul_assoc, mul_comm (w v) (1 / 2 : ℝ), mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hadj : G.Adj a b
        · simp only [hadj, ↓reduceIte]
          by_cases ha : a ∈ insert v (G.neighborFinset v) <;>
            by_cases hb : b ∈ insert v (G.neighborFinset v) <;> simp [ha, hb]
        · simp [hadj]
      rw [h1]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hadj : G.Adj a b
      · simp [hadj]
      · simp [hadj]
    rw [hrearr]
    have hinner : ∀ a b : V, G.Adj a b →
        ∑ v : V, (if a ∈ insert v (G.neighborFinset v) ∧ b ∈ insert v (G.neighborFinset v)
          then w v * (w a * w b) else 0) =
        w a * (w a * w b) + w b * (w a * w b) + w a * w b * commonWeight G w a b := by
      intro a b hab
      have hne : a ≠ b := G.ne_of_adj hab
      have hpt : ∀ v : V,
          (if a ∈ insert v (G.neighborFinset v) ∧ b ∈ insert v (G.neighborFinset v)
            then w v * (w a * w b) else 0) =
          (if v = a then w a * (w a * w b) else 0) +
          (if v = b then w b * (w a * w b) else 0) +
          (if G.Adj a v ∧ G.Adj b v then w v * (w a * w b) else 0) := by
        intro v
        by_cases hva : v = a
        · subst hva
          have ha_mem : v ∈ insert v (G.neighborFinset v) := Finset.mem_insert_self _ _
          have hb_mem : b ∈ insert v (G.neighborFinset v) :=
            Finset.mem_insert_of_mem ((G.mem_neighborFinset v b).mpr hab)
          simp [ha_mem, hb_mem, hne]
        · by_cases hvb : v = b
          · subst hvb
            have ha_mem : a ∈ insert v (G.neighborFinset v) :=
              Finset.mem_insert_of_mem ((G.mem_neighborFinset v a).mpr hab.symm)
            have hb_mem : v ∈ insert v (G.neighborFinset v) := Finset.mem_insert_self _ _
            simp [ha_mem, hb_mem, hne.symm]
          · have hiff : (a ∈ insert v (G.neighborFinset v) ∧ b ∈ insert v (G.neighborFinset v)) ↔
                (G.Adj a v ∧ G.Adj b v) := by
              simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, Ne.symm hva,
                Ne.symm hvb, false_or]
              exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
            rw [ite_eq_right hva, ite_eq_right hvb, zero_add, zero_add, if_congr hiff rfl rfl]
      simp_rw [hpt, Finset.sum_add_distrib]
      have h1 : (∑ v : V, if v = a then w a * (w a * w b) else 0) = w a * (w a * w b) := by simp
      have h2 : (∑ v : V, if v = b then w b * (w a * w b) else 0) = w b * (w a * w b) := by simp
      have h3 : (∑ v : V, if G.Adj a v ∧ G.Adj b v then w v * (w a * w b) else 0) =
          w a * w b * commonWeight G w a b := by
        unfold commonWeight
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs <;> ring
      rw [h1, h2, h3]
    have hsum_eq :
        (1 / 2 : ℝ) * ∑ a : V, ∑ b : V,
          (if G.Adj a b then
            ∑ v : V, (if a ∈ insert v (G.neighborFinset v) ∧ b ∈ insert v (G.neighborFinset v)
              then w v * (w a * w b) else 0)
          else 0) =
        (1 / 2 : ℝ) * ∑ a : V, ∑ b : V,
          (if G.Adj a b then w a * (w a * w b) + w b * (w a * w b) else 0) +
        (1 / 2 : ℝ) * ∑ a : V, ∑ b : V,
          (if G.Adj a b then w a * w b * commonWeight G w a b else 0) := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : G.Adj a b
      · simp only [hab, ↓reduceIte, hinner a b hab]
      · simp [hab]
    rw [hsum_eq, sum_edge_commonWeight_eq G w]
    have hdeg_term :
        (1 / 2 : ℝ) * ∑ a : V, ∑ b : V,
          (if G.Adj a b then w a * (w a * w b) + w b * (w a * w b) else 0) ≤
        2 * edgeMass G w := by
      unfold edgeMass
      have hbound :
          ∑ a : V, ∑ b : V, (if G.Adj a b then w a * (w a * w b) + w b * (w a * w b) else 0) ≤
          ∑ a : V, ∑ b : V, (if G.Adj a b then 2 * (w a * w b) else 0) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        split_ifs
        · have hab_pos : 0 ≤ w a * w b := mul_nonneg (hw_pos a).le (hw_pos b).le
          nlinarith [hw_le1 a, hw_le1 b]
        · exact le_rfl
      have hfactor :
          ∑ a : V, ∑ b : V, (if G.Adj a b then 2 * (w a * w b) else 0) =
          2 * ∑ a : V, ∑ b : V, (if G.Adj a b then w a * w b else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        split_ifs <;> ring
      linarith
    linarith
  linarith

/-! ### Part 3: Entropy-Degree Bounds (6.4)–(6.5) -/

private lemma two_mul_edgeMass_le_weight_mul_log_delta
    {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {w : Fin n → ℝ} (hw : IsMaxPotF G w) {Δ : ℝ} (hΔ : 3 ≤ Δ)
    (hdeg : ∀ v : Fin n, (G.degree v : ℝ) ≤ Δ) :
    2 * edgeMass G w ≤ (∑ v : Fin n, w v) * Real.log Δ := by
  set W : ℝ := ∑ v : Fin n, w v
  have hw_pos : ∀ v : Fin n, 0 < w v := fun v => (isMaxPotF_pos_and_stationarity G hw v).1
  have hstat : ∀ v : Fin n, Real.log (1 / w v) = nbhdWeight G w v :=
    fun v => (isMaxPotF_pos_and_stationarity G hw v).2.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hW_pos : 0 < W :=
    Finset.sum_pos (fun v _ => hw_pos v) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  -- Step 1: n * log (n / W) ≤ ∑ v, log (1 / w v) ≤ Δ * W
  have hlog_sum_ge : (n : ℝ) * Real.log ((n : ℝ) / W) ≤ ∑ v : Fin n, Real.log (1 / w v) := by
    have hpt : ∀ v : Fin n,
        Real.log ((n : ℝ) / W) - Real.log (1 / w v) ≤ ((n : ℝ) / W) * w v - 1 := fun v => by
      have hpos : 0 < ((n : ℝ) / W) * w v := mul_pos (div_pos hn_pos hW_pos) (hw_pos v)
      have hle := Real.log_le_sub_one_of_pos hpos
      rw [Real.log_mul (div_pos hn_pos hW_pos).ne' (hw_pos v).ne'] at hle
      rw [one_div, Real.log_inv]
      linarith
    have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hpt v
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum] at hsum
    have hcancel : (n : ℝ) / W * W = (n : ℝ) := div_mul_cancel₀ _ hW_pos.ne'
    linarith
  have hlog_sum_le : ∑ v : Fin n, Real.log (1 / w v) ≤ Δ * W := by
    calc ∑ v : Fin n, Real.log (1 / w v)
        = ∑ v : Fin n, nbhdWeight G w v := Finset.sum_congr rfl fun v _ => hstat v
      _ = ∑ v : Fin n, (G.degree v : ℝ) * w v := sum_nbhdWeight_eq_sum_degree_mul G w
      _ ≤ ∑ v : Fin n, Δ * w v :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hdeg v) (hw_pos v).le
      _ = Δ * W := by rw [← Finset.mul_sum]
  -- Step 2: Deduce n / W ≤ Δ
  have hnW_le_Δ : (n : ℝ) / W ≤ Δ := by
    by_contra hgt
    push Not at hgt
    have hΔ_pos : 0 < Δ := by linarith
    have h1_le : 1 ≤ Real.log Δ := one_le_log_of_three_le hΔ
    have hlog_lt : Real.log Δ < Real.log ((n : ℝ) / W) := Real.log_lt_log hΔ_pos hgt
    have h1_lt : 1 < Real.log ((n : ℝ) / W) := lt_of_le_of_lt h1_le hlog_lt
    have hΔW_lt : Δ * W < (n : ℝ) := (lt_div_iff₀ hW_pos).mp hgt
    have hn_lt : (n : ℝ) < (n : ℝ) * Real.log ((n : ℝ) / W) := by nlinarith
    linarith
  -- Step 3: 2 * edgeMass G w ≤ W * log (n / W)
  have hedge_le : 2 * edgeMass G w ≤ W * Real.log ((n : ℝ) / W) := by
    have h2M : 2 * edgeMass G w = ∑ v : Fin n, w v * Real.log (1 / w v) := by
      rw [← sum_mul_nbhdWeight_eq G w]
      exact Finset.sum_congr rfl fun v _ => by rw [hstat v]
    have hpt : ∀ v : Fin n,
        w v * Real.log (1 / w v) - w v * Real.log ((n : ℝ) / W) ≤ W / (n : ℝ) - w v := fun v => by
      have hpos : 0 < W / ((n : ℝ) * w v) := div_pos hW_pos (mul_pos hn_pos (hw_pos v))
      have hle := Real.log_le_sub_one_of_pos hpos
      have hratio : W / ((n : ℝ) * w v) = (1 / w v) / ((n : ℝ) / W) := by
        field_simp [hn_pos.ne', hW_pos.ne', (hw_pos v).ne']
      rw [hratio, Real.log_div (one_div_pos.mpr (hw_pos v)).ne' (div_pos hn_pos hW_pos).ne'] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (hw_pos v).le
      have hrhs : w v * ((1 / w v) / ((n : ℝ) / W) - 1) = W / (n : ℝ) - w v := by
        field_simp [hn_pos.ne', hW_pos.ne', (hw_pos v).ne']
      linarith
    have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hpt v
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hcancel : (n : ℝ) * (W / (n : ℝ)) = W := mul_div_cancel₀ _ hn_pos.ne'
    linarith
  -- Step 4: Combine with log (n / W) ≤ log Δ
  have hlog_mono : Real.log ((n : ℝ) / W) ≤ Real.log Δ :=
    Real.log_le_log (div_pos hn_pos hW_pos) hnW_le_Δ
  exact hedge_le.trans (mul_le_mul_of_nonneg_left hlog_mono hW_pos.le)

/-! ### Part 4: Proposition 6.1 (Potential Induction and Constant Test Weight) -/

private lemma exists_indepSet_potF_bound
    {r : ℕ} {B Δ : ℝ} (hB : 0 ≤ B) (hΔ : 3 ≤ Δ)
    (hTri : ∀ {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (w : Fin m → ℝ),
      H.CliqueFree r → IsMaxPotF H w → triMass H w ≤ B * edgeMass H w) :
    ∀ n : ℕ, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.CliqueFree r → (∀ v : Fin n, (G.degree v : ℝ) ≤ Δ) →
      ∃ S : Finset (Fin n), G.IsIndepSet (S : Set (Fin n)) ∧
        ∀ w : Fin n → ℝ, IsMaxPotF G w →
          potF G w / ((3 + (3 / 2 : ℝ) * B) * Real.log Δ) ≤ (S.card : ℝ) := by
  set D : ℝ := 3 + (3 / 2 : ℝ) * B
  have hD_ge : 3 ≤ D := by dsimp [D]; linarith
  have hD_pos : 0 < D := by linarith
  have hlogΔ_ge1 : 1 ≤ Real.log Δ := one_le_log_of_three_le hΔ
  have hDlog_pos : 0 < D * Real.log Δ := mul_pos hD_pos (by linarith)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ hKr hdeg
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨∅, by simp [SimpleGraph.IsIndepSet], fun w _ => ?_⟩
      have hpot0 : potF G w = 0 := by
        unfold potF edgeMass
        simp
      simp [hpot0]
    · obtain ⟨w, hw⟩ := exists_isMaxPotF G
      set W : ℝ := ∑ v : Fin n, w v
      have hw_pos : ∀ v : Fin n, 0 < w v := fun v => (isMaxPotF_pos_and_stationarity G hw v).1
      have hW_pos : 0 < W :=
        Finset.sum_pos (fun v _ => hw_pos v) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      -- Bound the weighted sum of deletion costs by W * (D * log Δ)
      have hsum_cost_le :
          ∑ v : Fin n, w v * (potF G w -
            potF G (fun x => if x ∈ insert v (G.neighborFinset v) then 0 else w x)) ≤
          W * (D * Real.log Δ) := by
        have heq :
            ∑ v : Fin n, w v * (potF G w -
              potF G (fun x => if x ∈ insert v (G.neighborFinset v) then 0 else w x)) =
            ∑ v : Fin n, w v * (wSum w (insert v (G.neighborFinset v)) +
              edgeMass G (fun x => if x ∈ insert v (G.neighborFinset v) then w x else 0)) :=
          Finset.sum_congr rfl fun v _ => by rw [potF_sub_zero_on_closedNbhd G hw v]
        rw [heq]
        have hstep1 := weighted_deletion_cost_sum_le G hw
        have htri := hTri G w hKr hw
        have h2M := two_mul_edgeMass_le_weight_mul_log_delta hn G hw hΔ hdeg
        have hcoeff_nonneg : 0 ≤ 2 + (3 / 2 : ℝ) * B := by linarith
        have hW_le : W ≤ W * Real.log Δ := by nlinarith
        have hM_term : (4 + 3 * B) * edgeMass G w ≤ (2 + (3 / 2 : ℝ) * B) * (W * Real.log Δ) := by
          have : (4 + 3 * B) * edgeMass G w = (2 + (3 / 2 : ℝ) * B) * (2 * edgeMass G w) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left h2M hcoeff_nonneg
        have hD_def : D = 3 + (3 / 2 : ℝ) * B := rfl
        nlinarith
      -- Pick a vertex v with deletion cost ≤ D * log Δ
      have hex_v : ∃ v : Fin n,
          potF G w - potF G (fun x => if x ∈ insert v (G.neighborFinset v) then 0 else w x) ≤
          D * Real.log Δ := by
        by_contra hall
        push Not at hall
        have hlt : ∑ v : Fin n, w v * (D * Real.log Δ) <
            ∑ v : Fin n, w v * (potF G w -
              potF G (fun x => if x ∈ insert v (G.neighborFinset v) then 0 else w x)) :=
          Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩
            fun v _ => mul_lt_mul_of_pos_left (hall v) (hw_pos v)
        rw [← Finset.sum_mul] at hlt
        linarith
      obtain ⟨v, hv_cost⟩ := hex_v
      set Av : Finset (Fin n) := insert v (G.neighborFinset v)
      set q : Fin n → ℝ := fun x => if x ∈ Av then 0 else w x
      set R : Finset (Fin n) := Finset.univ \ Av
      set m : ℕ := R.card
      have hm_lt : m < n := by
        have hv_mem : v ∈ Av := Finset.mem_insert_self _ _
        have hsub : R ⊆ Finset.univ.erase v := by
          intro x hx
          rw [Finset.mem_sdiff] at hx
          exact Finset.mem_erase.mpr ⟨fun h => hx.2 (h ▸ hv_mem), Finset.mem_univ x⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hcard
        omega
      let e : {x : Fin n // x ∈ R} ≃ Fin m :=
        Fintype.equivFinOfCardEq (by simp [m])
      let ι : Fin m → Fin n := fun i => (e.symm i).1
      have hι_mem : ∀ i : Fin m, ι i ∈ R := fun i => (e.symm i).2
      have hι_inj : Function.Injective ι := fun i j hij =>
        e.symm.injective (Subtype.ext hij)
      let H : SimpleGraph (Fin m) :=
        { Adj := fun i j => G.Adj (ι i) (ι j)
          symm := ⟨fun _ _ h => h.symm⟩
          loopless := ⟨fun i h => G.loopless.irrefl _ h⟩ }
      let : DecidableRel H.Adj := fun i j => inferInstanceAs (Decidable (G.Adj (ι i) (ι j)))
      have hHKr : H.CliqueFree r := by
        intro t ht
        refine hKr (t.image ι) ⟨?_, ?_⟩
        · intro x hx y hy hxy
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
          have hij : i ≠ j := fun h => hxy (congrArg ι h)
          exact ht.1 hi hj hij
        · rw [Finset.card_image_of_injective t hι_inj]
          exact ht.2
      have hHdeg : ∀ i : Fin m, (H.degree i : ℝ) ≤ Δ := fun i => by
        have hsub : (H.neighborFinset i).image ι ⊆ G.neighborFinset (ι i) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          exact (G.mem_neighborFinset (ι i) (ι j)).mpr ((H.mem_neighborFinset i j).mp hj)
        have hle : H.degree i ≤ G.degree (ι i) := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree,
            ← SimpleGraph.card_neighborFinset_eq_degree,
            ← Finset.card_image_of_injective (H.neighborFinset i) hι_inj]
          exact Finset.card_le_card hsub
        exact (Nat.cast_le.mpr hle).trans (hdeg (ι i))
      -- Compare potF G q with potF H (w ∘ ι)
      have hpot_eq : potF G q = potF H (fun i => w (ι i)) := by
        have hbij_sum : ∀ f : Fin n → ℝ, (∀ x ∈ Av, f x = 0) →
            (∑ x : Fin n, f x) = ∑ i : Fin m, f (ι i) := fun f hf => by
          have h1 : (∑ x : Fin n, f x) = ∑ x ∈ R, f x := by
            rw [← Finset.sum_subset (Finset.subset_univ R)]
            intro x _ hxR
            have hxAv : x ∈ Av := by
              by_contra hnot
              exact hxR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnot⟩)
            exact hf x hxAv
          rw [h1]
          symm
          refine Finset.sum_bij (fun i _ => ι i) (fun i _ => hι_mem i)
            (fun i₁ _ i₂ _ h => hι_inj h)
            (fun x hx => ⟨e ⟨x, hx⟩, Finset.mem_univ _, by
              change (e.symm (e ⟨x, hx⟩)).1 = x
              rw [e.symm_apply_apply]⟩)
            (fun _ _ => rfl)
        unfold potF edgeMass
        congr 1
        · rw [hbij_sum (fun x => q x * (1 - Real.log (q x))) (fun x hx => by simp [q, hx])]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hnotAv : ι i ∉ Av := (Finset.mem_sdiff.mp (hι_mem i)).2
          simp [q, hnotAv]
        · congr 1
          rw [hbij_sum (fun x => ∑ y : Fin n, if G.Adj x y then q x * q y else 0)
            (fun x hx => by simp [q, hx])]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hbij_sum (fun y => if G.Adj (ι i) y then q (ι i) * q y else 0)
            (fun y hy => by simp [q, hy])]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hi_notAv : ι i ∉ Av := (Finset.mem_sdiff.mp (hι_mem i)).2
          have hj_notAv : ι j ∉ Av := (Finset.mem_sdiff.mp (hι_mem j)).2
          simp [q, hi_notAv, hj_notAv, H]
      -- Apply induction hypothesis to H
      obtain ⟨S', hS'_ind, hS'_card⟩ := ih m hm_lt H hHKr hHdeg
      obtain ⟨wH, hwH⟩ := exists_isMaxPotF H
      have hq_le_wH : potF G q ≤ potF H wH := by
        rw [hpot_eq]
        exact hwH.2 (fun i => w (ι i)) (fun i => (hw_pos (ι i)).le)
      -- Adjoin v to S'.image ι
      refine ⟨insert v (S'.image ι), ?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
          Set.mem_image] at hx hy
        rcases hx with rfl | ⟨i, hi, rfl⟩
        · rcases hy with rfl | ⟨j, _, rfl⟩
          · exact (hxy rfl).elim
          · intro hadj
            have hj_notAv : ι j ∉ Av := (Finset.mem_sdiff.mp (hι_mem j)).2
            exact hj_notAv (Finset.mem_insert_of_mem ((G.mem_neighborFinset x (ι j)).mpr hadj))
        · rcases hy with rfl | ⟨j, hj, rfl⟩
          · intro hadj
            have hi_notAv : ι i ∉ Av := (Finset.mem_sdiff.mp (hι_mem i)).2
            exact hi_notAv (Finset.mem_insert_of_mem ((G.mem_neighborFinset y (ι i)).mpr hadj.symm))
          · have hij : i ≠ j := fun h => hxy (congrArg ι h)
            exact hS'_ind hi hj hij
      · intro w' hw'
        have hpot_w'_eq : potF G w' = potF G w :=
          le_antisymm (hw.2 w' hw'.1) (hw'.2 w hw.1)
        rw [hpot_w'_eq]
        have hv_notMem : v ∉ S'.image ι := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
          have hi_notAv : ι i ∉ Av := (Finset.mem_sdiff.mp (hι_mem i)).2
          exact hi_notAv (hi ▸ Finset.mem_insert_self v (G.neighborFinset v))
        have hcard : ((insert v (S'.image ι)).card : ℝ) = (S'.card : ℝ) + 1 := by
          rw [Finset.card_insert_of_notMem hv_notMem, Finset.card_image_of_injective S' hι_inj]
          push_cast
          ring
        rw [hcard]
        have hS'_bound := hS'_card wH hwH
        have hdiv : potF G w / (D * Real.log Δ) ≤ potF G q / (D * Real.log Δ) + 1 := by
          rw [div_le_iff₀ hDlog_pos]
          have h1 : (potF G q / (D * Real.log Δ) + 1) * (D * Real.log Δ) =
              potF G q + D * Real.log Δ := by
            field_simp [hDlog_pos.ne']
          linarith
        have hq_div : potF G q / (D * Real.log Δ) ≤ potF H wH / (D * Real.log Δ) :=
          div_le_div_of_nonneg_right hq_le_wH hDlog_pos.le
        linarith

/-- Proposition 6.1 (AEKS): Given a uniform triangle-mass bound `triMass H w ≤ B * edgeMass H w`
for `potF`-maximizers on $K_r$-free graphs, every $K_r$-free graph on `n` vertices with maximum
degree at most `Δ ≥ 3` has an independent set of size at least
`n * log Δ / (4 * (3 + 3/2 * B) * Δ)`. -/
theorem exists_indepSet_of_triMass_bound
    {r : ℕ} {B Δ : ℝ} (hB : 0 ≤ B) (hΔ : 3 ≤ Δ)
    (hTri : ∀ {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (w : Fin m → ℝ),
      H.CliqueFree r → IsMaxPotF H w → triMass H w ≤ B * edgeMass H w)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hKr : G.CliqueFree r) (hdeg : ∀ v : Fin n, (G.degree v : ℝ) ≤ Δ) :
    ∃ S : Finset (Fin n), G.IsIndepSet (S : Set (Fin n)) ∧
      (n : ℝ) * Real.log Δ / (4 * (3 + (3 / 2 : ℝ) * B) * Δ) ≤ (S.card : ℝ) := by
  set D : ℝ := 3 + (3 / 2 : ℝ) * B
  have hD_pos : 0 < D := by dsimp [D]; linarith
  have hΔ_pos : 0 < Δ := by linarith
  have hlogΔ_ge1 : 1 ≤ Real.log Δ := one_le_log_of_three_le hΔ
  have hlogΔ_pos : 0 < Real.log Δ := by linarith
  have hDlog_pos : 0 < D * Real.log Δ := mul_pos hD_pos hlogΔ_pos
  obtain ⟨S, hS_ind, hS_card⟩ := exists_indepSet_potF_bound hB hΔ hTri n G hKr hdeg
  obtain ⟨w, hw⟩ := exists_isMaxPotF G
  refine ⟨S, hS_ind, ?_⟩
  -- Constant test weight p = log Δ / Δ
  set p : ℝ := Real.log Δ / Δ
  have hp_pos : 0 < p := div_pos hlogΔ_pos hΔ_pos
  have hedge_p : edgeMass G (fun _ => p) ≤ (1 / 2 : ℝ) * (n : ℝ) * Δ * p ^ 2 := by
    unfold edgeMass
    have hsum : ∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then p * p else 0) ≤
        (n : ℝ) * (Δ * (p * p)) := by
      calc ∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then p * p else 0)
          = ∑ u : Fin n, (G.degree u : ℝ) * (p * p) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            congr 2
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            congr 1
            ext v
            simp [SimpleGraph.mem_neighborFinset]
        _ ≤ ∑ _u : Fin n, Δ * (p * p) :=
            Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (hdeg u) (by positivity)
        _ = (n : ℝ) * (Δ * (p * p)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith
  have hpot_p : (n : ℝ) * (Real.log Δ) ^ 2 / (4 * Δ) ≤ potF G (fun _ => p) := by
    have hpot_def : potF G (fun _ => p) =
        (n : ℝ) * (p * (1 - Real.log p)) - edgeMass G (fun _ => p) := by
      unfold potF
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hlog_p : Real.log p = Real.log (Real.log Δ) - Real.log Δ :=
      Real.log_div hlogΔ_pos.ne' hΔ_pos.ne'
    have hΔp : Δ * p = Real.log Δ := mul_div_cancel₀ _ hΔ_pos.ne'
    have hloglog := log_le_one_add_quarter hlogΔ_pos
    have hbracket : (1 / 4 : ℝ) * Real.log Δ ≤ 1 - Real.log p - Δ * p / 2 := by
      rw [hlog_p, hΔp]
      linarith
    have hnp_nonneg : 0 ≤ (n : ℝ) * p := mul_nonneg (Nat.cast_nonneg n) hp_pos.le
    have hmul := mul_le_mul_of_nonneg_left hbracket hnp_nonneg
    have hlhs : (n : ℝ) * p * ((1 / 4 : ℝ) * Real.log Δ) =
        (n : ℝ) * (Real.log Δ) ^ 2 / (4 * Δ) := by
      dsimp [p]
      field_simp [hΔ_pos.ne']
    have hrhs : (n : ℝ) * p * (1 - Real.log p - Δ * p / 2) =
        (n : ℝ) * (p * (1 - Real.log p)) - (1 / 2 : ℝ) * (n : ℝ) * Δ * p ^ 2 := by
      ring
    linarith
  have hp_le_w : potF G (fun _ => p) ≤ potF G w := hw.2 (fun _ => p) (fun _ => hp_pos.le)
  have hbound : (n : ℝ) * Real.log Δ / (4 * D * Δ) ≤ potF G w / (D * Real.log Δ) := by
    have hEq : (n : ℝ) * Real.log Δ / (4 * D * Δ) =
        ((n : ℝ) * (Real.log Δ) ^ 2 / (4 * Δ)) / (D * Real.log Δ) := by
      field_simp [hD_pos.ne', hΔ_pos.ne', hlogΔ_pos.ne']
    rw [hEq]
    exact div_le_div_of_nonneg_right (hpot_p.trans hp_le_w) hDlog_pos.le
  exact hbound.trans (hS_card w hw)

/-! ### Part 5: Degree-Threshold Deduction for Erdős Problem 620 -/

/-- From a uniform triangle-mass bound on $K_4$-free graphs, every $K_4$-free graph on `n` vertices
(for all sufficiently large `n`) contains a triangle-free vertex set of size
`Ω(√(n log n))`. -/
theorem erdos_620_lower_of_triMass_bound
    {B : ℝ} (hB : 0 ≤ B)
    (hTri : ∀ {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (w : Fin m → ℝ),
      H.CliqueFree 4 → IsMaxPotF H w → triMass H w ≤ B * edgeMass H w) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
        ∃ S : Finset (Fin n), G.CliqueFreeOn (S : Set (Fin n)) 3 ∧
          c * Real.sqrt ((n : ℝ) * Real.log n) ≤ (S.card : ℝ) := by
  set D : ℝ := 3 + (3 / 2 : ℝ) * B
  have hD_ge : 3 ≤ D := by dsimp [D]; linarith
  have hD_pos : 0 < D := by linarith
  refine ⟨1 / (8 * D), by positivity, Filter.eventually_atTop.mpr ⟨16, fun n hn => ?_⟩⟩
  have hn_ge16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_three_le (by linarith)
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  set Δ : ℝ := Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
  have hΔ_sq : Δ ^ 2 = (n : ℝ) * Real.log (n : ℝ) :=
    Real.sq_sqrt (mul_nonneg hn_pos.le hlogn_pos.le)
  have hΔ_ge3 : 3 ≤ Δ := by
    have h9 : (9 : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by nlinarith
    calc (3 : ℝ) = Real.sqrt 9 := by norm_num
      _ ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := Real.sqrt_le_sqrt h9
  have hΔ_pos : 0 < Δ := by linarith
  have hhalf_logn : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.log Δ := by
    have hn_le : (n : ℝ) ≤ Δ ^ 2 := by nlinarith
    have hlog_le : Real.log (n : ℝ) ≤ Real.log (Δ ^ 2) := Real.log_le_log hn_pos hn_le
    rw [Real.log_pow] at hlog_le
    push_cast at hlog_le
    linarith
  intro G hK4
  classical
  by_cases hhigh : ∃ v : Fin n, Δ ≤ (G.degree v : ℝ)
  · obtain ⟨v, hv⟩ := hhigh
    refine ⟨G.neighborFinset v, ?_, ?_⟩
    · intro t htS ht
      have hv_notMem : v ∉ t := by
        intro hvt
        have hv_nbhd : v ∈ G.neighborFinset v := Finset.mem_coe.mp (htS hvt)
        exact G.loopless.irrefl v ((G.mem_neighborFinset v v).mp hv_nbhd)
      refine hK4 (insert v t) ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
        rcases hx with rfl | hx
        · rcases hy with rfl | hy
          · exact (hxy rfl).elim
          · exact (G.mem_neighborFinset x y).mp (Finset.mem_coe.mp (htS hy))
        · rcases hy with rfl | hy
          · exact ((G.mem_neighborFinset y x).mp (Finset.mem_coe.mp (htS hx))).symm
          · exact ht.1 hx hy hxy
      · rw [Finset.card_insert_of_notMem hv_notMem, ht.2]
    · rw [SimpleGraph.card_neighborFinset_eq_degree]
      have hc_le1 : 1 / (8 * D) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      nlinarith
  · push Not at hhigh
    have hdeg : ∀ v : Fin n, (G.degree v : ℝ) ≤ Δ := fun v => (hhigh v).le
    obtain ⟨S, hS_ind, hS_card⟩ := exists_indepSet_of_triMass_bound hB hΔ_ge3 hTri G hK4 hdeg
    refine ⟨S, ?_, ?_⟩
    · intro t htS ht
      have h1lt : 1 < t.card := by
        have hcard : t.card = 3 := ht.2
        omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h1lt
      exact hS_ind (htS hx) (htS hy) hxy (ht.1 hx hy hxy)
    · have hcalc : 1 / (8 * D) * Δ ≤ (n : ℝ) * Real.log Δ / (4 * D * Δ) := by
        have hstep1 : 1 / (8 * D) * Δ = (n : ℝ) * ((1 / 2 : ℝ) * Real.log (n : ℝ)) / (4 * D * Δ) := by
          have hsq' : (n : ℝ) * Real.log (n : ℝ) = Δ * Δ := by linarith [hΔ_sq]
          field_simp [hD_pos.ne', hΔ_pos.ne']
          linarith
        rw [hstep1]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hhalf_logn hn_pos.le) (by positivity)
      exact hcalc.trans hS_card

end AEKS
end

/-! ### Upstream module `Erdos620/Bridge.lean` -/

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
# Final Assembly Bridge for Erdős Problem 620

Combines the matching asymptotic bounds for the Erdős–Rogers function $f_{3,4}(n)$:
- Upper bound: `Erdos620.Upper.erdos_620_upper` (Morris–Sahasrabudhe–Verstraëte [MSV26]).
- Lower bound: `Erdos620.AEKS.erdos_620_lower_of_triMass_bound` instantiated with
  `Erdos620.AEKS.triMass_le_of_isMaxPotF` ($r = 4$ case of the Ajtai–Erdős–Komlós–Szemerédi
  independence bound).

Together these yield $f(n) = \Theta(\sqrt{n \log n})$.
-/

section

open _root_.Asymptotics _root_.Filter

namespace Bridge

/-- Matching lower bound for Erdős Problem 620: every $K_4$-free graph on $n$ vertices
contains an induced triangle-free subgraph on at least $c \sqrt{n \log n}$ vertices. -/
theorem erdos_620_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
        ∃ S : Finset (Fin n), G.CliqueFreeOn (S : Set (Fin n)) 3 ∧
          c * Real.sqrt ((n : ℝ) * Real.log n) ≤ (S.card : ℝ) :=
  Erdos620.AEKS.erdos_620_lower_of_triMass_bound
    (B := Erdos620.AEKS.C_tri (16 * (4 : ℝ) ^ (2 : ℕ)))
    Erdos620.AEKS.C_tri_nonneg
    (fun H _ w hKr hw => Erdos620.AEKS.triMass_le_of_isMaxPotF (by decide) H w hKr hw)

/-- Combines the upper and lower bounds into `(fun n => (f' n : ℝ)) =Θ[atTop] (fun n => √(n log n))`
for any function `f' : ℕ → ℕ` satisfying the defining upper and lower bounds of `Erdos620.f`. -/
theorem erdos_620_isTheta (f' : ℕ → ℕ)
    (h_le : ∀ n (G : SimpleGraph (Fin n)) (M : ℕ), G.CliqueFree 4 →
      (∀ S : Finset (Fin n), G.CliqueFreeOn (S : Set (Fin n)) 3 → S.card ≤ M) → f' n ≤ M)
    (h_ge : ∀ n (m : ℕ), (∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
      ∃ S : Finset (Fin n), G.CliqueFreeOn (S : Set (Fin n)) 3 ∧ m ≤ S.card) → m ≤ f' n) :
    (fun n : ℕ => (f' n : ℝ)) =Θ[atTop]
      (fun n : ℕ => Real.sqrt ((n : ℝ) * Real.log n)) := by
  constructor
  · -- Upper bound: O(√(n log n))
    obtain ⟨C, hCpos, hEv⟩ := Erdos620.Upper.erdos_620_upper
    rw [isBigO_iff]
    refine ⟨C, ?_⟩
    filter_upwards [hEv] with n hn
    obtain ⟨G, hK4, hTri⟩ := hn
    set B : ℝ := C * Real.sqrt ((n : ℝ) * Real.log n)
    have hB_nn : 0 ≤ B := mul_nonneg hCpos.le (Real.sqrt_nonneg _)
    have hM : ∀ S : Finset (Fin n), G.CliqueFreeOn (S : Set (Fin n)) 3 →
        S.card ≤ Nat.floor B := fun S hS => Nat.le_floor (hTri S hS)
    have hf_le : f' n ≤ Nat.floor B := h_le n G (Nat.floor B) hK4 hM
    have hf_real : (f' n : ℝ) ≤ B :=
      le_trans (Nat.cast_le.mpr hf_le) (Nat.floor_le hB_nn)
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hf_real
  · -- Lower bound: Ω(√(n log n))
    obtain ⟨c, hcpos, hEv⟩ := erdos_620_lower
    rw [isBigO_iff]
    refine ⟨c⁻¹, ?_⟩
    filter_upwards [hEv] with n hn
    set B : ℝ := c * Real.sqrt ((n : ℝ) * Real.log n)
    have hm : ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
        ∃ S : Finset (Fin n), G.CliqueFreeOn (S : Set (Fin n)) 3 ∧ Nat.ceil B ≤ S.card := by
      intro G hK4
      obtain ⟨S, hS, hcard⟩ := hn G hK4
      exact ⟨S, hS, Nat.ceil_le.mpr hcard⟩
    have hf_ge : Nat.ceil B ≤ f' n := h_ge n (Nat.ceil B) hm
    have hB_le : B ≤ (f' n : ℝ) :=
      le_trans (Nat.le_ceil B) (Nat.cast_le.mpr hf_ge)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    have hmul : c⁻¹ * B ≤ c⁻¹ * (f' n : ℝ) :=
      mul_le_mul_of_nonneg_left hB_le (inv_nonneg.mpr hcpos.le)
    have hcancel : c⁻¹ * B = Real.sqrt ((n : ℝ) * Real.log n) := by
      dsimp [B]
      rw [← mul_assoc, inv_mul_cancel₀ hcpos.ne', one_mul]
    linarith

end Bridge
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

open _root_.Asymptotics _root_.Filter

/-- The order of growth of `f`. -/
noncomputable def erdos_620.answer : ℕ → ℝ := fun n => Real.sqrt ((n : ℝ) * Real.log n)

theorem erdos_620 : (fun n : ℕ => (f n : ℝ)) =Θ[atTop] erdos_620.answer := by
  refine Erdos620.Bridge.erdos_620_isTheta f (fun n G M hK4 hM => ?_) (fun n m hm => ?_)
  · refine le_trans (Nat.sInf_le ⟨G, hK4, rfl⟩) ?_
    classical
    exact Finset.sup_le fun S hS => hM S (Finset.mem_filter.mp hS).2
  · refine le_csInf ⟨_, ⊥, SimpleGraph.cliqueFree_bot (by norm_num), rfl⟩ ?_
    rintro k ⟨G, hK4, rfl⟩
    obtain ⟨S, hS, hcard⟩ := hm G hK4
    exact hcard.trans (card_le_triangleFreeNumber G S hS)

end
end

#print axioms erdos_620
-- 'Erdos620.erdos_620' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos620
