import Mathlib

namespace Erdos641

/-
# Erdős Problem 641

Is there some function $f$ such that for all $k\geq 1$ if a finite graph $G$ has chromatic number
$\geq f(k)$ then $G$ has $k$ edge disjoint cycles on the same set of vertices?

The answer is **no**, by Janzer, Steiner and Sudakov, already for $k = 2$: `erdos_641` shows that no
such $f$ exists.

Formalised in `plby/lean-proofs` (`src/latest/ErdosProblems/Erdos641.lean`), with Codex and GPT-5.6
Sol as formal authors; the 33 modules forming its import closure are flattened here in dependency
order, with the upstream trust-base print lines and trailing `alias` removed, and with the final
theorem named `erdos_641` (upstream `not_erdos_641`). No mathematical content is changed.

Declarations that `erdos_641` does not depend on have been removed.
-/
universe u uE uL uR

/-! ### Upstream module `ErdosProblems/Erdos182/Codegree.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The Kővári–Sós–Turán count and codegree cleaning

This file records the finite, integer-valued combinatorial core of Lemmas 3.1 and 3.2
of Janzer--Sudakov.  A bipartite graph is represented by its set of ordered edges in
`A × B`; this avoids any bookkeeping about an ambient one-part graph.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos182/Foundations.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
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
# Erdős Problem 182: foundational definitions

This file gives the literal finite-graph formulation of the problem and the
associated extremal number.  In particular, a regular subgraph is not required
to be induced or spanning, but it is required to have at least one vertex.
-/

namespace Erdos182

/-- `ContainsRegularSubgraph G k` means that `G` has a nonempty (not
necessarily induced or spanning) subgraph all of whose vertices have degree
exactly `k` inside that subgraph. -/
def ContainsRegularSubgraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ H : G.Subgraph, H.verts.Nonempty ∧
    ∀ v : H.verts, (H.coe.neighborSet v).ncard = k

/-- A graph is `k`-regular-subgraph-free if it has no nonempty `k`-regular
subgraph. -/
def IsRegularSubgraphFree {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) : Prop :=
  ¬ ContainsRegularSubgraph G k

end Erdos182

end

/-! ### Upstream module `ErdosProblems/Erdos182/RoofCore.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Roofs in finite bipartite graphs

This file contains the finite Hall-theoretic ``roof'' lemma used in the
Pyber--Rödl--Szemerédi almost-biregular extraction argument.  We use a
two-sorted bipartite graph, so that all cardinality bookkeeping stays on the
two parts and no disjointness side condition is needed.
-/

namespace Erdos182

/-- A finite bipartite graph with left vertex type `A` and right vertex type `B`. -/
structure BipartiteGraph (A B : Type*) where
  Adj : A → B → Prop

namespace BipartiteGraph

/-! ## The block-pigeonhole step in PRS extraction -/

end BipartiteGraph
end Erdos182
/-
variable {A B : Type*} [Fintype A] [Fintype B]

private theorem supportRatioNN_eq_supportRatio (G : BipartiteGraph A B) :
    (G.supportRatioNN : ℚ) = G.supportRatio := by
  rfl

private theorem maxSupportRatio_pos {G : BipartiteGraph A B} {δ r : ℕ}
    (hG : G.IsHalfRegular δ) (hr : 0 < r) (hrδ : r ≤ δ) :
    0 < G.maxSupportRatio r := by
  let hdeg : ∀ b ∈ G.supportRight, r ≤ G.rightDegree b :=
    fun b hb => hrδ.trans_eq (hG.2 b hb).symm
  let H := G.trimRightDegree G.supportRight r hdeg
  have hHreg : H.IsHalfRegular r := isHalfRegular_trimRightDegree hG hr hrδ
  have hHle : H ≤ G := G.trimRightDegree_le G.supportRight r hdeg
  exact (supportRatio_pos_of_isHalfRegular hHreg hr :
    0 < (H.supportRatioNN : ℚ)).trans_le (by
      exact_mod_cast supportRatioNN_le_maxSupportRatio hHle hHreg)

private theorem maxSupportRatio_clipped_monotone (G : BipartiteGraph A B)
    (δ : ℕ) (hδ : 0 < δ) :
    Monotone (fun i => G.maxSupportRatio (δ - min i (δ - 1))) := by
  intro i j hij
  apply maxSupportRatio_antitone_degree
  · omega
  · omega

private def restrictRightType (G : BipartiteGraph A B) (S : Finset B) :
    BipartiteGraph A S where
  Adj a b := G.Adj a b.1

private def extendRightType {S : Finset B} (H : BipartiteGraph A S) :
    BipartiteGraph A B where
  Adj a b := ∃ hb : b ∈ S, H.Adj a ⟨b, hb⟩

private def subtypeEmbedding (S : Finset B) : S ↪ B :=
  ⟨Subtype.val, Subtype.val_injective⟩

@[simp] private theorem rightDegree_restrictRightType
    (G : BipartiteGraph A B) (S : Finset B) (b : S) :
    (restrictRightType G S).rightDegree b = G.rightDegree b.1 := by
  simp [rightDegree, leftNeighbors, restrictRightType]
  rfl

private theorem extendRightType_le {G : BipartiteGraph A B} {S : Finset B}
    {H : BipartiteGraph A S} (hH : H ≤ restrictRightType G S) :
    extendRightType H ≤ G := by
  intro a b hab
  obtain ⟨hb, hab⟩ := hab
  exact hH hab

private theorem leftNeighbors_extendRightType {S : Finset B}
    (H : BipartiteGraph A S) (b : B) :
    (extendRightType H).leftNeighbors b =
      if hb : b ∈ S then H.leftNeighbors ⟨b, hb⟩ else ∅ := by
  classical
  ext a
  by_cases hb : b ∈ S
  · rw [dif_pos hb]
    simp only [mem_leftNeighbors, extendRightType]
    constructor
    · rintro ⟨hb', ha⟩
      simpa only [Subsingleton.elim hb' hb] using ha
    · intro ha
      exact ⟨hb, ha⟩
  · rw [dif_neg hb]
    simp only [mem_leftNeighbors, extendRightType, not_false_eq_true, Finset.notMem_empty]
    constructor
    · rintro ⟨hb', _⟩
      exact (hb hb').elim
    · intro h
      exact h.elim

private theorem rightDegree_extendRightType {S : Finset B}
    (H : BipartiteGraph A S) (b : B) :
    (extendRightType H).rightDegree b =
      if hb : b ∈ S then H.rightDegree ⟨b, hb⟩ else 0 := by
  rw [rightDegree, leftNeighbors_extendRightType]
  split <;> simp [rightDegree]

private theorem rightNeighbors_extendRightType {S : Finset B}
    (H : BipartiteGraph A S) (a : A) :
    (extendRightType H).rightNeighbors a =
      (H.rightNeighbors a).map (subtypeEmbedding S) := by
  classical
  ext b
  simp only [mem_rightNeighbors, extendRightType, Finset.mem_map]
  constructor
  · rintro ⟨hb, hab⟩
    exact ⟨⟨b, hb⟩, by simpa using hab, rfl⟩
  · rintro ⟨⟨b', hbmem⟩, hb', rfl⟩
    exact ⟨hbmem, hb'⟩

@[simp] private theorem leftDegree_extendRightType {S : Finset B}
    (H : BipartiteGraph A S) (a : A) :
    (extendRightType H).leftDegree a = H.leftDegree a := by
  rw [leftDegree, rightNeighbors_extendRightType, Finset.card_map]
  rfl

private theorem supportLeft_extendRightType {S : Finset B}
    (H : BipartiteGraph A S) :
    (extendRightType H).supportLeft = H.supportLeft := by
  ext a
  simp [mem_supportLeft]

private theorem supportRight_extendRightType {S : Finset B}
    (H : BipartiteGraph A S) :
    (extendRightType H).supportRight =
      H.supportRight.map (subtypeEmbedding S) := by
  classical
  ext b
  by_cases hb : b ∈ S
  · simp only [mem_supportRight, rightDegree_extendRightType, hb, dite_true,
      Finset.mem_map]
    constructor
    · intro hpos
      exact ⟨⟨b, hb⟩, by simpa [mem_supportRight] using hpos, rfl⟩
    · rintro ⟨b', hb', heq⟩
      have hsub : b' = ⟨b, hb⟩ := Subtype.ext heq
      rw [← hsub]
      simpa [mem_supportRight] using hb'
  · simp only [mem_supportRight, rightDegree_extendRightType, hb, dite_false,
      Finset.mem_map]
    constructor
    · omega
    · rintro ⟨b', _, heq⟩
      exact (hb (heq ▸ b'.property)).elim

private theorem supportRatioNN_extendRightType {S : Finset B}
    (H : BipartiteGraph A S) :
    (extendRightType H).supportRatioNN = H.supportRatioNN := by
  rw [supportRatioNN, supportRatioNN, supportLeft_extendRightType,
    supportRight_extendRightType, Finset.card_map]

private theorem restrictRightType_le {G K : BipartiteGraph A B} {S : Finset B}
    (hKG : K ≤ G) : restrictRightType K S ≤ restrictRightType G S := by
  intro a b hab
  exact hKG hab

private theorem extend_restrict_supportRight (G : BipartiteGraph A B) :
    extendRightType (restrictRightType G G.supportRight) = G := by
  ext a b
  constructor
  · rintro ⟨_, hab⟩
    exact hab
  · intro hab
    exact ⟨G.adj_mem_supportRight hab, hab⟩

private theorem extendRightType_mono {S : Finset B}
    {H K : BipartiteGraph A S} (hHK : H ≤ K) :
    extendRightType H ≤ extendRightType K := by
  intro a b hab
  obtain ⟨hb, hab⟩ := hab
  exact ⟨hb, hHK hab⟩

private theorem isHalfRegular_extendRightType {S : Finset B}
    {H : BipartiteGraph A S} {r : ℕ} (hH : H.IsHalfRegular r) :
    (extendRightType H).IsHalfRegular r := by
  rw [IsHalfRegular, supportRight_extendRightType]
  constructor
  · obtain ⟨b, hb⟩ := hH.1
    exact ⟨subtypeEmbedding S b, Finset.mem_map.mpr ⟨b, hb, rfl⟩⟩
  · intro b hb
    rw [Finset.mem_map] at hb
    obtain ⟨b', hb', rfl⟩ := hb
    rw [rightDegree_extendRightType]
    split
    · rename_i hmem
      have heq : (⟨(subtypeEmbedding S) b', hmem⟩ : S) = b' := by
        apply Subtype.ext
        rfl
      rw [heq]
      exact hH.2 b' hb'
    · rename_i hnot
      exact (hnot b'.property).elim

private def Roof.graph {G : BipartiteGraph A B} (R : G.Roof) :
    BipartiteGraph A B where
  Adj a b := R.choice b = a

@[simp] private theorem Roof.graph_adj {G : BipartiteGraph A B}
    (R : G.Roof) (a : A) (b : B) :
    R.graph.Adj a b ↔ R.choice b = a := Iff.rfl

private theorem Roof.graph_le {G : BipartiteGraph A B} (R : G.Roof) :
    R.graph ≤ G := by
  intro a b hab
  rw [← hab]
  exact R.adj_choice b

@[simp] private theorem Roof.rightDegree_graph {G : BipartiteGraph A B}
    (R : G.Roof) (b : B) : R.graph.rightDegree b = 1 := by
  classical
  rw [rightDegree]
  have heq : R.graph.leftNeighbors b = {R.choice b} := by
    ext a
    simp [leftNeighbors, eq_comm]
  simp [heq]

@[simp] private theorem Roof.leftDegree_graph {G : BipartiteGraph A B}
    (R : G.Roof) (a : A) : R.graph.leftDegree a = R.load a := by
  classical
  simp [leftDegree, rightNeighbors, Roof.load, Roof.graph, eq_comm]

@[simp] private theorem rightDegree_sdiff_roof {G : BipartiteGraph A B}
    (R : G.Roof) (b : B) : (G \ R.graph).rightDegree b = G.rightDegree b - 1 := by
  classical
  have heq :
      Finset.univ.filter (fun a => G.Adj a b ∧ ¬R.choice b = a) =
        (G.leftNeighbors b).erase (R.choice b) := by
    ext a
    simp [leftNeighbors, eq_comm, and_comm]
  simp only [rightDegree, leftNeighbors, sdiff_adj, Roof.graph_adj]
  rw [heq, card_erase_of_mem
    ((mem_leftNeighbors G (R.choice b) b).mpr (R.adj_choice b))]
  congr 2

private theorem sdiff_roof_le {G : BipartiteGraph A B} (R : G.Roof) :
    G \ R.graph ≤ G := by
  intro a b hab
  exact hab.1

private theorem rightDegree_sup_roof_of_le_sdiff {G H : BipartiteGraph A B}
    (R : G.Roof) (hH : H ≤ G \ R.graph) (b : B) :
    (R.graph ⊔ H).rightDegree b = H.rightDegree b + 1 := by
  classical
  have hnot : R.choice b ∉ H.leftNeighbors b := by
    intro hb
    have hh := hH ((mem_leftNeighbors H (R.choice b) b).mp hb)
    exact hh.2 rfl
  rw [rightDegree]
  have heq : (R.graph ⊔ H).leftNeighbors b =
      insert (R.choice b) (H.leftNeighbors b) := by
    ext a
    simp [leftNeighbors, Roof.graph, eq_comm]
  rw [heq, card_insert_of_notMem hnot]
  rfl

private theorem leftDegree_sup_roof_le {G H : BipartiteGraph A B}
    (R : G.Roof) (a : A) :
    (R.graph ⊔ H).leftDegree a ≤ R.load a + H.leftDegree a := by
  classical
  rw [leftDegree]
  have hsub : (R.graph ⊔ H).rightNeighbors a ⊆
      R.graph.rightNeighbors a ∪ H.rightNeighbors a := by
    intro b hb
    simpa [rightNeighbors] using hb
  calc
    ((R.graph ⊔ H).rightNeighbors a).card ≤
        (R.graph.rightNeighbors a ∪ H.rightNeighbors a).card := card_le_card hsub
    _ ≤ (R.graph.rightNeighbors a).card + (H.rightNeighbors a).card := card_union_le _ _
    _ = R.load a + H.leftDegree a := by
      rw [← Roof.leftDegree_graph]
      rfl

private theorem exists_regular_of_bounded_roofs (G : BipartiteGraph A B)
    (r d q : ℕ) (hreg : ∀ b, G.rightDegree b = r + d)
    (hroof : ∀ (K : BipartiteGraph A B), K ≤ G → ∀ s,
      r + 1 ≤ s → (∀ b, K.rightDegree b = s) → K.HasRoofLoadAtMost q) :
    ∃ H : BipartiteGraph A B, H ≤ G ∧
      (∀ b, H.rightDegree b = d) ∧ ∀ a, H.leftDegree a ≤ d * q := by
  induction d generalizing G with
  | zero =>
      refine ⟨⊥, ?_, ?_, ?_⟩
      · intro a b hab
        exact hab.elim
      · intro b
        simp [rightDegree, leftNeighbors]
      · intro a
        simp [leftDegree, rightNeighbors]
  | succ d ih =>
      have hdegmin : r + 1 ≤ r + (d + 1) := by omega
      obtain ⟨R, hRload⟩ := hroof G le_rfl (r + (d + 1)) hdegmin (by
        intro b
        simpa [Nat.add_assoc] using hreg b)
      let K : BipartiteGraph A B := G \ R.graph
      have hKle : K ≤ G := sdiff_roof_le R
      have hKreg : ∀ b, K.rightDegree b = r + d := by
        intro b
        rw [show K.rightDegree b = G.rightDegree b - 1 by
          simp [K, rightDegree_sdiff_roof], hreg b]
        omega
      have hKroof : ∀ (J : BipartiteGraph A B), J ≤ K → ∀ s,
          r + 1 ≤ s → (∀ b, J.rightDegree b = s) → J.HasRoofLoadAtMost q := by
        intro J hJK s hrs hJreg
        exact hroof J (hJK.trans hKle) s hrs hJreg
      obtain ⟨H, hHK, hHreg, hHmax⟩ := ih K hKreg hKroof
      refine ⟨R.graph ⊔ H, ?_, ?_, ?_⟩
      · intro a b hab
        exact hab.elim (fun h => R.graph_le h) (fun h => hKle (hHK h))
      · intro b
        rw [rightDegree_sup_roof_of_le_sdiff R hHK b, hHreg b]
      · intro a
        calc
          (R.graph ⊔ H).leftDegree a ≤ R.load a + H.leftDegree a :=
            leftDegree_sup_roof_le R a
          _ ≤ q + d * q := Nat.add_le_add (hRload a) (hHmax a)
          _ = (d + 1) * q := by ring

private theorem hasRoofLoadAtMost_ceil_maxSupportRatio
    {G : BipartiteGraph A B} {S : Finset B} {K : BipartiteGraph A S}
    {r s : ℕ} (hKG : extendRightType K ≤ G) (hr : 0 < r) (hrs : r ≤ s)
    (hs : 0 < s) (hreg : ∀ b, K.rightDegree b = s) :
    K.HasRoofLoadAtMost (Nat.ceil (G.maxSupportRatio r)) := by
  classical
  rw [hasRoofLoadAtMost_iff]
  intro X
  by_cases hX : X.Nonempty
  · let J := K.restrictRight X
    have hJR : J.supportRight = X := by
      apply supportRight_restrictRight
      intro b hb
      rw [hreg b]
      exact hs
    have hJL : J.supportLeft = K.neighborhood X := supportLeft_restrictRight K X
    have hJhalf : J.IsHalfRegular s := by
      constructor
      · rw [hJR]
        exact hX
      · intro b hb
        rw [hJR] at hb
        rw [rightDegree_restrictRight_of_mem K hb, hreg b]
    have hJG : extendRightType J ≤ G :=
      (extendRightType_mono (restrictRight_le K X)).trans hKG
    have hratio : (extendRightType J).supportRatioNN ≤ G.maxSupportRatio r :=
      (supportRatioNN_le_maxSupportRatio hJG (isHalfRegular_extendRightType hJhalf)).trans
        (maxSupportRatio_antitone_degree hr hrs)
    have hratio_eq : (extendRightType J).supportRatioNN =
        (X.card : NNRat) / (K.neighborhood X).card := by
      rw [supportRatioNN_extendRightType, supportRatioNN, hJR, hJL]
    have hNpos : 0 < (K.neighborhood X).card := by
      rw [← hJL]
      exact (supportLeft_nonempty_of_isHalfRegular hJhalf hs).card_pos
    have hfrac : (X.card : NNRat) / (K.neighborhood X).card ≤
        (Nat.ceil (G.maxSupportRatio r) : NNRat) := by
      rw [← hratio_eq]
      exact hratio.trans (Nat.le_ceil _)
    rw [div_le_iff₀ (by exact_mod_cast hNpos)] at hfrac
    exact_mod_cast hfrac
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hX, Finset.card_empty, zero_le]

private theorem exists_four_almostBiregular_of_small_quotient
    {G : BipartiteGraph A B} {A₀ : Finset A} {B₀ : Finset B}
    {L δ d : ℕ} (hG : G.IsAlmostBiregularOn A₀ B₀ L δ)
    (hd : 2 ≤ d) (hdδ : d ≤ δ)
    (hscale : L * δ ≤ 2 ^ (δ / (d - 1)))
    (ht : δ / (d - 1) ≤ 2) :
    ∃ H A₁ B₁, H ≤ G ∧ H.IsAlmostBiregularOn A₁ B₁ 4 d := by
  classical
  obtain ⟨hs, hA, hB, hr, hdense, hmax⟩ := hG
  have hδ : 0 < δ := by omega
  let hdeg : ∀ b ∈ B₀, d ≤ G.rightDegree b :=
    fun b hb => hdδ.trans_eq (hr b hb).symm
  let H := G.trimRightDegree B₀ d hdeg
  have hHG : H ≤ G := G.trimRightDegree_le B₀ d hdeg
  have hHs : H.SupportedOn A₀ B₀ := by
    intro a b hab
    exact hs (hHG hab)
  have hHr : H.IsRightRegularOn B₀ d := by
    intro b hb
    exact G.rightDegree_trimRightDegree_of_mem B₀ d hdeg hb
  have hedgeG : G.edgeCount = B₀.card * δ :=
    edgeCount_eq_card_mul_of_rightRegularOn hs hr
  have hedgeH : H.edgeCount = B₀.card * d :=
    edgeCount_eq_card_mul_of_rightRegularOn hHs hHr
  have hAB : A₀.card ≤ B₀.card := by
    exact Nat.le_of_mul_le_mul_left
      (by simpa [Nat.mul_comm, hedgeG] using hdense) hδ
  have hpow4 : 2 ^ (δ / (d - 1)) ≤ 4 := by
    interval_cases δ / (d - 1) <;> norm_num
  refine ⟨H, A₀, B₀, hHG, hHs, hA, hB, hHr, ?_, ?_⟩
  · rw [hedgeH]
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left d hAB
  · intro a ha
    calc
      H.leftDegree a * A₀.card ≤ G.leftDegree a * A₀.card := by
        gcongr
        exact leftDegree_mono hHG a
      _ ≤ L * G.edgeCount := hmax a ha
      _ = (L * δ) * B₀.card := by rw [hedgeG]; ring
      _ ≤ (2 ^ (δ / (d - 1))) * B₀.card := Nat.mul_le_mul_right _ hscale
      _ ≤ 4 * B₀.card := Nat.mul_le_mul_right _ hpow4
      _ ≤ 4 * (B₀.card * d) := by
        gcongr
        simpa using Nat.mul_le_mul_left B₀.card (show 1 ≤ d by omega)
      _ = 4 * H.edgeCount := by rw [hedgeH]

private theorem exists_eq_maxSupportRatio {G : BipartiteGraph A B} {δ r : ℕ}
    (hG : G.IsHalfRegular δ) (hr : 0 < r) (hrδ : r ≤ δ) :
    ∃ K : BipartiteGraph A B, K ≤ G ∧ K.IsHalfRegular r ∧
      K.supportRatioNN = G.maxSupportRatio r := by
  classical
  obtain ⟨K, hKmem, hKmax⟩ := exists_maximal_halfRegular hG hr hrδ
  obtain ⟨hKG, hKhalf⟩ := (G.mem_halfRegularSubgraphs K r).mp hKmem
  have hupper : G.maxSupportRatio r ≤ K.supportRatioNN := by
    apply Finset.sup_le
    intro J hJmem
    have hj := hKmax J hJmem
    have hjq : (J.supportRatioNN : ℚ) ≤ (K.supportRatioNN : ℚ) := by
      simpa only [supportRatioNN_eq_supportRatio] using hj
    exact_mod_cast hjq
  exact ⟨K, hKG, hKhalf,
    le_antisymm (supportRatioNN_le_maxSupportRatio hKG hKhalf) hupper⟩

private theorem ceil_le_four_of_le_three {x y : NNRat}
    (hy : 1 ≤ y) (hxy : x ≤ 3 * y) : (Nat.ceil x : NNRat) ≤ 4 * y := by
  calc
    (Nat.ceil x : NNRat) ≤ x + 1 :=
      (Nat.ceil_lt_add_one (show 0 ≤ x by positivity)).le
    _ ≤ 3 * y + 1 := by simpa [add_comm] using add_le_add_right hxy 1
    _ ≤ 3 * y + y := by
      simpa [add_comm] using add_le_add_left hy (3 * y)
    _ = 4 * y := by ring

private theorem exists_four_almostBiregular_of_large_quotient
    (G : BipartiteGraph A B) (A₀ : Finset A) (B₀ : Finset B)
    (L δ d : ℕ) (hG : G.IsAlmostBiregularOn A₀ B₀ L δ)
    (hd : 2 ≤ d) (hdδ : d ≤ δ)
    (hscale : L * δ ≤ 2 ^ (δ / (d - 1)))
    (htlarge : 3 ≤ δ / (d - 1)) :
    ∃ H A₁ B₁, H ≤ G ∧ H.IsAlmostBiregularOn A₁ B₁ 4 d := by
  classical
  let t := δ / (d - 1)
  have ht3 : 3 ≤ t := by simpa [t] using htlarge
  have hδ : 0 < δ := by omega
  have hhalf : G.IsHalfRegular δ :=
    isHalfRegular_of_supportedOn_isRightRegularOn hG.1 hG.2.2.1 hG.2.2.2.1 hδ
  let a : ℕ → ℚ := fun i =>
    (G.maxSupportRatio (δ - min i (δ - 1)) : ℚ)
  have hapos : ∀ i < δ, 0 < a i := by
    intro i hi
    have hp := maxSupportRatio_pos hhalf (show 0 < δ - min i (δ - 1) by omega)
      (show δ - min i (δ - 1) ≤ δ by omega)
    exact_mod_cast hp
  have hamono : Monotone a := by
    intro i j hij
    exact_mod_cast maxSupportRatio_clipped_monotone G δ hδ hij
  have haend : a (δ - 1) ≤ (2 : ℚ) ^ t * a 0 := by
    have hendNN := maxSupportRatio_endpoint_bound hG hδ
    have hendQ : (G.maxSupportRatio 1 : ℚ) ≤
        (L * δ : ℚ) * (G.maxSupportRatio δ : ℚ) := by
      exact_mod_cast hendNN
    have hscaleQ : (L * δ : ℚ) ≤ (2 : ℚ) ^ t := by
      exact_mod_cast (show L * δ ≤ 2 ^ t by simpa [t] using hscale)
    have hmain : (G.maxSupportRatio 1 : ℚ) ≤
        (2 : ℚ) ^ t * (G.maxSupportRatio δ : ℚ) :=
      hendQ.trans (mul_le_mul_of_nonneg_right hscaleQ (by positivity))
    dsimp [a]
    rw [min_self, show δ - (δ - 1) = 1 by omega]
    simpa using hmain
  obtain ⟨j, hj, hjratio⟩ :=
    exists_controlled_block a δ d t hd rfl ht3 hapos hamono haend
  let q₀ := j * (d - 1)
  let q₁ := (j + 1) * (d - 1)
  have hq₁ : q₁ ≤ δ - 1 := by simpa [q₁] using hj
  have hq₀ : q₀ ≤ δ - 1 := by
    have hq₀q₁ : q₀ ≤ q₁ := by
      dsimp [q₀, q₁]
      gcongr
      omega
    exact hq₀q₁.trans hq₁
  have hqeq : q₁ = q₀ + (d - 1) := by
    simp [q₀, q₁, Nat.add_mul]
  let s₀ := δ - q₀
  let r₀ := δ - q₀ - d
  have hs₀ : 0 < s₀ := by dsimp [s₀]; omega
  have hs₀δ : s₀ ≤ δ := Nat.sub_le _ _
  have hr₀ : 0 < r₀ + 1 := by omega
  have hrs : r₀ + d = s₀ := by dsimp [r₀, s₀]; omega
  have hrlevel : r₀ + 1 = δ - q₁ := by dsimp [r₀]; omega
  have hratio : (G.maxSupportRatio (δ - q₁) : ℚ) ≤
      3 * (G.maxSupportRatio (δ - q₀) : ℚ) := by
    simpa [a, q₀, q₁, Nat.min_eq_left hq₀, Nat.min_eq_left hq₁] using hjratio
  obtain ⟨K, hKG, hKhalf, hKratio⟩ :=
    exists_eq_maxSupportRatio hhalf hs₀ hs₀δ
  let S := K.supportRight
  let K' : BipartiteGraph A S := restrictRightType K S
  have hK'G : extendRightType K' ≤ G := by
    rw [show extendRightType K' = K by simpa [K', S] using extend_restrict_supportRight K]
    exact hKG
  have hK'reg : ∀ b, K'.rightDegree b = r₀ + d := by
    intro b
    rw [rightDegree_restrictRightType, hKhalf.2 b b.property, hrs]
  let q := Nat.ceil (G.maxSupportRatio (r₀ + 1))
  have hroof : ∀ (J : BipartiteGraph A S), J ≤ K' → ∀ s,
      r₀ + 1 ≤ s → (∀ b, J.rightDegree b = s) → J.HasRoofLoadAtMost q := by
    intro J hJK s hrs' hJreg
    apply hasRoofLoadAtMost_ceil_maxSupportRatio
        ((extendRightType_mono hJK).trans hK'G) hr₀ hrs' (by omega) hJreg
  obtain ⟨P, hPK, hPreg, hPmax⟩ :=
    exists_regular_of_bounded_roofs K' r₀ d q hK'reg hroof
  let H := extendRightType P
  have hHK : H ≤ K := by
    rw [← extend_restrict_supportRight K]
    exact extendRightType_mono hPK
  have hHG : H ≤ G := hHK.trans hKG
  have hHs : H.SupportedOn K.supportLeft K.supportRight := by
    intro x y hxy
    exact ⟨K.adj_mem_supportLeft (hHK hxy), K.adj_mem_supportRight (hHK hxy)⟩
  have hHr : H.IsRightRegularOn K.supportRight d := by
    intro b hb
    rw [rightDegree_extendRightType]
    split
    · rename_i hb'
      have heq : (⟨b, hb'⟩ : K.supportRight) = ⟨b, hb⟩ := Subtype.ext rfl
      rw [heq]
      exact hPreg ⟨b, hb⟩
    · contradiction
  have hBne : K.supportRight.Nonempty := hKhalf.1
  have hAne : K.supportLeft.Nonempty :=
    supportLeft_nonempty_of_isHalfRegular hKhalf hs₀
  have hedgeH : H.edgeCount = K.supportRight.card * d :=
    edgeCount_eq_card_mul_of_rightRegularOn hHs hHr
  have hedgeG : G.edgeCount = B₀.card * δ :=
    edgeCount_eq_card_mul_of_rightRegularOn hG.1 hG.2.2.2.1
  have hA₀B₀ : A₀.card ≤ B₀.card := by
    exact Nat.le_of_mul_le_mul_left
      (by simpa [Nat.mul_comm, hedgeG] using hG.2.2.2.2.1) hδ
  have hdisplay : (1 : NNRat) ≤
      (B₀.card : NNRat) / (A₀.card : NNRat) := by
    rw [le_div_iff₀ (by exact_mod_cast hG.2.1.card_pos)]
    norm_num
    exact_mod_cast hA₀B₀
  have hone : (1 : NNRat) ≤ K.supportRatioNN := by
    calc
      (1 : NNRat) ≤ (B₀.card : NNRat) / (A₀.card : NNRat) := hdisplay
      _ ≤ G.maxSupportRatio δ := displayedRatio_le_maxSupportRatio hG hδ
      _ ≤ G.maxSupportRatio s₀ := maxSupportRatio_antitone_degree hs₀ hs₀δ
      _ = K.supportRatioNN := hKratio.symm
  have hAB : K.supportLeft.card ≤ K.supportRight.card := by
    rw [supportRatioNN] at hone
    have hcross := (le_div_iff₀ (by exact_mod_cast hAne.card_pos)).mp hone
    norm_num at hcross
    exact_mod_cast hcross
  have hratioNN : G.maxSupportRatio (r₀ + 1) ≤
      3 * K.supportRatioNN := by
    have hq : (G.maxSupportRatio (r₀ + 1) : ℚ) ≤
        3 * (K.supportRatioNN : ℚ) := by
      rw [hrlevel, hKratio]
      simpa [s₀] using hratio
    exact_mod_cast hq
  have hqbound : (q : NNRat) ≤ 4 * K.supportRatioNN := by
    exact ceil_le_four_of_le_three hone hratioNN
  have hqcross : q * K.supportLeft.card ≤ 4 * K.supportRight.card := by
    have hqNN : (q : NNRat) * K.supportLeft.card ≤
        4 * K.supportRight.card := by
      rw [supportRatioNN] at hqbound
      have hden : 0 < (K.supportLeft.card : NNRat) := by
        exact_mod_cast hAne.card_pos
      apply (le_div_iff₀ hden).mp
      simpa [mul_div_assoc] using hqbound
    exact_mod_cast hqNN
  refine ⟨H, K.supportLeft, K.supportRight, hHG,
    hHs, hAne, hBne, hHr, ?_, ?_⟩
  · rw [hedgeH]
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left d hAB
  · intro x hx
    calc
      H.leftDegree x * K.supportLeft.card =
          P.leftDegree x * K.supportLeft.card := by
            rw [show H.leftDegree x = P.leftDegree x by simp [H]]
      _ ≤ (d * q) * K.supportLeft.card :=
        Nat.mul_le_mul_right _ (hPmax x)
      _ = d * (q * K.supportLeft.card) := by ring
      _ ≤ d * (4 * K.supportRight.card) := Nat.mul_le_mul_left d hqcross
      _ = 4 * (K.supportRight.card * d) := by ring
      _ = 4 * H.edgeCount := by rw [hedgeH]

/-- The roof extraction of Janzer--Sudakov Lemma 3.6. -/
theorem exists_four_almostBiregular_subgraph
    (G : BipartiteGraph A B) (A₀ : Finset A) (B₀ : Finset B)
    (L δ d : ℕ) (hG : G.IsAlmostBiregularOn A₀ B₀ L δ)
    (hd : 2 ≤ d) (hdδ : d ≤ δ)
    (hscale : L * δ ≤ 2 ^ (δ / (d - 1))) :
    ∃ H A₁ B₁, H ≤ G ∧ H.IsAlmostBiregularOn A₁ B₁ 4 d := by
  by_cases ht : δ / (d - 1) ≤ 2
  · exact exists_four_almostBiregular_of_small_quotient hG hd hdδ hscale ht
  · exact exists_four_almostBiregular_of_large_quotient G A₀ B₀ L δ d
      hG hd hdδ hscale (by omega)

end BipartiteGraph

end Erdos182
-/

end

/-! ### Upstream module `ErdosProblems/Erdos182/Roof.lean` -/

/-! ### Upstream module `ErdosProblems/Erdos182/PRSEntry.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The entry reduction for the Pyber--Rödl--Szemerédi theorem

This file turns an average-degree hypothesis on a finite simple graph into a
half-regular two-sorted bipartite subgraph.  All estimates are kept over the
natural numbers.  Thus `d * |V| ≤ 2 * e(G)` is the assertion that the
average degree is at least `d`, and the extracted regular degree is
`d ⌈/⌉ 4`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos182/Chevalley.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# A Chevalley--Warning lemma for divisible-degree subgraphs

For a prime `p`, put one variable on every edge of a finite simple graph and, for every
vertex, impose the polynomial equation

`sum_{e incident to v} X_e^(p - 1) = 0`.

If there are more than `(p - 1) * |V|` edges, Chevalley--Warning says that the number of
common zeroes is divisible by `p`.  Besides the all-zero solution there is consequently a
nonzero solution.  The support of such a solution is a nonempty edge set whose degree at
every vertex is divisible by `p`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos182/Konig.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# König's matching argument for regular bipartite graphs

This file contains the part of König's line-colouring theorem needed in the
formalization of Erdős Problem 182.  Namely, every finite positive regular
bipartite graph has a perfect matching, and consequently a `q`-regular
bipartite graph has a spanning `k`-regular subgraph for every `k ≤ q`.

The proof of the perfect-matching lemma verifies Hall's condition by counting
the edges between a set `u` on one side and its neighbourhood.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos182/MultiColor.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Edge-colouring regular finite bipartite multigraphs

For some arguments around Erdős Problem 182 it is useful to keep parallel
edges.  A bipartite multigraph is therefore represented by a finite type of
edges together with its two endpoint maps.  This file proves the regular case
of Kőnig's line-colouring theorem: a finite `D`-regular bipartite multigraph
decomposes into `D` perfect matchings.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos182/MultiCompletion.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Completing a bounded-degree bipartite multigraph to a regular one

The construction pads the two vertex classes to `L ⊕ R` and `R ⊕ L`.
The missing incidences on the two padded sides have the same cardinality, so
they may be paired to form new labelled edges.  Original edges embed and keep
both endpoints.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos182/TopColors.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# An exact averaging lemma for the heaviest colours

If `T` colours are chosen among `D` colours so that their total weight is
maximal, their total weight is at least the corresponding `T / D` fraction
of the weight of all colours.  The formulation over `Nat` avoids division.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos182/KonigThinning.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Exact bipartite degree thinning

Kőnig's line-colouring theorem decomposes a finite bipartite graph of
maximum degree `D` into `D` matchings.  Keeping the `T` largest colour
classes gives a subgraph of maximum degree at most `T` containing at least
the `T / D` fraction of all edges.  This file packages that consequence for
the two-sorted bipartite graphs used in the proof of Erdős Problem 182.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos182/PRSFactor.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The dense half-regular endpoint in the Pyber--Rödl--Szemerédi argument

This file turns a balanced half-regular bipartite graph whose regular degree is
sufficiently close to its maximum degree into a regular subgraph.  The proof is
the finite Alon--Friedland--Kalai argument needed here: thin the graph by
Kőnig's line-colouring theorem, use Chevalley--Warning to find a divisible
edge set, and finally split a regular bipartite graph into perfect matchings.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos182/JSKFreeBridge.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
namespace Erdos182

namespace BipartiteGraph

/-- A copy of a graph in an ambient graph carries every regular subgraph to
the ambient graph. -/
theorem containsRegularSubgraph_of_copy {X Y : Type*} [Fintype X] [Fintype Y]
    {P : SimpleGraph X} {G : SimpleGraph Y} {k : ℕ}
    (f : SimpleGraph.Copy P G) (hP : ContainsRegularSubgraph P k) :
    ContainsRegularSubgraph G k := by
  classical
  obtain ⟨J, hJne, hJreg⟩ := hP
  let L : G.Subgraph := J.map f.toHom
  let e : J.coe ≃g L.coe := f.isoSubgraphMap J
  refine ⟨L, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := hJne
    exact ⟨f v, by
      change f v ∈ f '' J.verts
      exact ⟨v, hv, rfl⟩⟩
  · intro v
    have hv : v.1 ∈ f '' J.verts := by
      exact v.2
    obtain ⟨x, hx, hxv⟩ := hv
    let xJ : J.verts := ⟨x, hx⟩
    have hev : e xJ = v := by
      apply Subtype.ext
      exact hxv
    rw [← hev]
    rw [← Set.ncard_congr' (e.mapNeighborSet xJ)]
    exact hJreg xJ

/-- A spanning-coefficient graph regular on its nonisolated support is a
regular subgraph in the support-sensitive sense used by the problem. -/
theorem containsRegularSubgraph_of_regular_support_mono
    {X : Type*} [Fintype X] {G P : SimpleGraph X} {k : ℕ}
    (hPG : P ≤ G) (hPne : P.support.Nonempty)
    (hPreg : ∀ v ∈ P.support, (P.neighborSet v).ncard = k) :
    ContainsRegularSubgraph G k := by
  let H : G.Subgraph :=
    { verts := P.support
      Adj := P.Adj
      adj_sub := fun {_ _} h ↦ hPG h
      edge_vert := fun {_ _} h ↦ h.mem_support_left
      symm := P.symm }
  have hHne : H.verts.Nonempty := by simpa [H] using hPne
  refine ⟨H, hHne, ?_⟩
  intro v
  have hcard : (H.coe.neighborSet v).ncard =
      (P.neighborSet (v : X)).ncard := by
    refine Set.ncard_congr (s := H.coe.neighborSet v)
      (t := P.neighborSet (v : X)) (fun w _ ↦ (w : X)) ?_ ?_ ?_
    · intro w hw
      change P.Adj (v : X) (w : X) at hw ⊢
      exact hw
    · intro w z _ _ hwz
      exact Subtype.ext hwz
    · intro w hw
      let z : H.verts := ⟨w, by simpa [H] using hw.mem_support_right⟩
      refine ⟨z, ?_, rfl⟩
      change P.Adj (v : X) (z : X)
      exact hw
  exact hcard.trans (hPreg v (by simp [H]))

end BipartiteGraph

end Erdos182

end

/-! ### Upstream module `ErdosProblems/Erdos182/Probability.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Boris Alexeev, Codex
-/

/-!
# Finite probability tools for Erdős Problem 182

The probabilistic arguments used in the regular-subgraph proof have finite sample
spaces.  This file records them as finite sums.  In particular, it supplies a
Bernoulli law on `Finset α`, exact first-moment identities, Markov's inequality,
and the elementary principle that some outcome attains at least the weighted
average.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos182/LowerCounting.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Boris Alexeev, Codex
-/

/-!
# Finite counting for the layered lower-bound construction

The Pyber--Rödl--Szemerédi lower-bound construction chooses, independently for
every vertex of its first layer and every later layer, one target in that later
layer.  This file isolates the purely finite union-bound step.  Its hypotheses
are deliberately stated as cardinal inequalities: the analytic part of the
construction can therefore estimate each bad-event fibre without introducing
measure-theoretic infrastructure.
-/

namespace Erdos182

noncomputable section

/-! ## Counting fixed coordinates

For the graph construction it is useful to regard all layer vertices as
members of one ambient type `V`.  A coordinate says which source/later-layer
pair is being chosen, and `allowed c` is the corresponding target layer.  We
use the partial-function type native to `Finset.pi`; since its domain is
`Finset.univ`, it contains exactly the same information as a total function.
-/

section FixedCoordinates

variable {C V : Type*} [Fintype C]

/-- A choice at every coordinate of the finite type `C`.  The proof argument
records that the coordinate belongs to `univ` and is propositionally
irrelevant. -/
abbrev FiniteChoiceOutcome (C V : Type*) [Fintype C] :=
  (c : C) → c ∈ (Finset.univ : Finset C) → V

/-- All coordinatewise choices with the value at `c` restricted to
`allowed c`. -/
def finiteChoiceSpace (allowed : C → Finset V) :
    Finset (FiniteChoiceOutcome C V) := by
  classical
  exact Finset.univ.pi allowed

@[simp]
lemma mem_finiteChoiceSpace {allowed : C → Finset V}
    {ω : FiniteChoiceOutcome C V} :
    ω ∈ finiteChoiceSpace allowed ↔
      ∀ c, ω c (Finset.mem_univ c) ∈ allowed c := by
  classical
  simp [finiteChoiceSpace]

/-- The sample-space cardinality is the product of the coordinate-set
cardinalities. -/
lemma card_finiteChoiceSpace (allowed : C → Finset V) :
    (finiteChoiceSpace allowed).card = ∏ c, (allowed c).card := by
  classical
  simp [finiteChoiceSpace]

/-- Restrict the coordinates in `D` to prescribed values. -/
def fixedChoiceSpace (allowed : C → Finset V) (D : Finset C) (value : C → V) :
    Finset (FiniteChoiceOutcome C V) := by
  classical
  exact Finset.univ.pi fun c ↦ if c ∈ D then {value c} else allowed c

lemma mem_fixedChoiceSpace {allowed : C → Finset V} {D : Finset C}
    {value : C → V} {ω : FiniteChoiceOutcome C V} :
    ω ∈ fixedChoiceSpace allowed D value ↔
      (∀ c ∈ D, ω c (Finset.mem_univ c) = value c) ∧
      (∀ c ∉ D, ω c (Finset.mem_univ c) ∈ allowed c) := by
  classical
  simp only [fixedChoiceSpace, Finset.mem_pi, Finset.mem_univ]
  constructor
  · intro h
    constructor
    · intro c hc
      simpa [hc] using h c
    · intro c hc
      simpa [hc] using h c
  · rintro ⟨hfixed, hfree⟩ c
    by_cases hc : c ∈ D
    · simpa [hc] using hfixed c hc
    · simpa [hc] using hfree c hc

/-- Fixing `r` distinct coordinates costs at least a factor `b^r`, provided
each of their coordinate sets has cardinality at least `b`.  This
division-free form remains valid even when some unrestricted coordinate sets
are empty. -/
theorem card_fixedChoiceSpace_mul_pow_le
    (allowed : C → Finset V) (D : Finset C) (value : C → V) (b : ℕ)
    (hlower : ∀ c ∈ D, b ≤ (allowed c).card) :
    (fixedChoiceSpace allowed D value).card * b ^ D.card ≤
      (finiteChoiceSpace allowed).card := by
  classical
  rw [card_finiteChoiceSpace]
  simp only [fixedChoiceSpace, Finset.card_pi]
  calc
    (∏ c, (if c ∈ D then ({value c} : Finset V) else allowed c).card) * b ^ D.card =
        (∏ c, (if c ∈ D then ({value c} : Finset V) else allowed c).card) *
          (∏ c, if c ∈ D then b else 1) := by simp
    _ = ∏ c, (if c ∈ D then ({value c} : Finset V) else allowed c).card *
          (if c ∈ D then b else 1) := by rw [Finset.prod_mul_distrib]
    _ ≤ ∏ c, (allowed c).card := by
      apply Finset.prod_le_prod'
      intro c _
      by_cases hc : c ∈ D
      · simpa [hc] using hlower c hc
      · simp [hc]

/-- A finite family of coordinate prescriptions. -/
structure CoordinateDemand (C V : Type*) where
  coords : Finset C
  value : C → V

/-- Outcomes satisfying one coordinate prescription. -/
def CoordinateDemand.outcomes (allowed : C → Finset V)
    (d : CoordinateDemand C V) : Finset (FiniteChoiceOutcome C V) :=
  fixedChoiceSpace allowed d.coords d.value

open Classical in
/-- Union-bound estimate for a family of `r`-coordinate prescriptions.  This
is the exact counting statement behind the factor
`binomial(number-of-candidate-edges, r) / b^r`. -/
theorem card_biUnion_coordinateDemand_mul_pow_le
    (allowed : C → Finset V) (family : Finset (CoordinateDemand C V))
    (r b : ℕ)
    (hcard : ∀ d ∈ family, d.coords.card = r)
    (hlower : ∀ d ∈ family, ∀ c ∈ d.coords, b ≤ (allowed c).card) :
    (family.biUnion (CoordinateDemand.outcomes allowed)).card * b ^ r ≤
      family.card * (finiteChoiceSpace allowed).card := by
  classical
  calc
    (family.biUnion (CoordinateDemand.outcomes allowed)).card * b ^ r ≤
        (∑ d ∈ family, (d.outcomes allowed).card) * b ^ r :=
      Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ d ∈ family, (d.outcomes allowed).card * b ^ r := by
      rw [Finset.sum_mul]
    _ ≤ ∑ _d ∈ family, (finiteChoiceSpace allowed).card := by
      apply Finset.sum_le_sum
      intro d hd
      rw [← hcard d hd]
      exact card_fixedChoiceSpace_mul_pow_le allowed d.coords d.value b
        (hlower d hd)
    _ = family.card * (finiteChoiceSpace allowed).card := by simp

open Classical in
/-- If the prescription family itself is bounded by a binomial coefficient,
the usual choose factor follows immediately. -/
theorem card_biUnion_coordinateDemand_mul_pow_le_choose
    (allowed : C → Finset V) (family : Finset (CoordinateDemand C V))
    (edgeCount r b : ℕ)
    (hfamily : family.card ≤ edgeCount.choose r)
    (hcard : ∀ d ∈ family, d.coords.card = r)
    (hlower : ∀ d ∈ family, ∀ c ∈ d.coords, b ≤ (allowed c).card) :
    (family.biUnion (CoordinateDemand.outcomes allowed)).card * b ^ r ≤
      edgeCount.choose r * (finiteChoiceSpace allowed).card := by
  exact (card_biUnion_coordinateDemand_mul_pow_le allowed family r b hcard hlower).trans
    (Nat.mul_le_mul_right _ hfamily)

end FixedCoordinates

section CandidateVertexSets

variable {U C V : Type*} [Fintype U] [Fintype C]

open Classical in
/-- Union the bad outcomes first over at most `choose(x,2).choose r` demanded
edge sets for each `x`-vertex candidate, and then over the `n.choose x`
candidate vertex sets.  This is the precise division-free version of

`P(bad at size x) ≤ n.choose x * (x.choose 2).choose r / b^r`.
-/
theorem card_bad_candidate_sets_mul_pow_le
    (allowed : C → Finset V) (x r b : ℕ)
    (family : Finset U → Finset (CoordinateDemand C V))
    (hfamily : ∀ S ∈ (Finset.univ : Finset U).powersetCard x,
      (family S).card ≤ (x.choose 2).choose r)
    (hcard : ∀ S ∈ (Finset.univ : Finset U).powersetCard x,
      ∀ d ∈ family S, d.coords.card = r)
    (hlower : ∀ S ∈ (Finset.univ : Finset U).powersetCard x,
      ∀ d ∈ family S, ∀ c ∈ d.coords, b ≤ (allowed c).card) :
    (((Finset.univ : Finset U).powersetCard x).biUnion fun S ↦
        (family S).biUnion (CoordinateDemand.outcomes allowed)).card * b ^ r ≤
      (Fintype.card U).choose x * (x.choose 2).choose r *
        (finiteChoiceSpace allowed).card := by
  classical
  calc
    (((Finset.univ : Finset U).powersetCard x).biUnion fun S ↦
        (family S).biUnion (CoordinateDemand.outcomes allowed)).card * b ^ r ≤
        (∑ S ∈ (Finset.univ : Finset U).powersetCard x,
          ((family S).biUnion (CoordinateDemand.outcomes allowed)).card) * b ^ r :=
      Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ S ∈ (Finset.univ : Finset U).powersetCard x,
        ((family S).biUnion (CoordinateDemand.outcomes allowed)).card * b ^ r := by
      rw [Finset.sum_mul]
    _ ≤ ∑ _S ∈ (Finset.univ : Finset U).powersetCard x,
        (x.choose 2).choose r * (finiteChoiceSpace allowed).card := by
      apply Finset.sum_le_sum
      intro S hS
      exact card_biUnion_coordinateDemand_mul_pow_le_choose
        allowed (family S) (x.choose 2) r b (hfamily S hS)
          (hcard S hS) (hlower S hS)
    _ = (Fintype.card U).choose x * (x.choose 2).choose r *
        (finiteChoiceSpace allowed).card := by
      simp [Nat.mul_assoc]

end CandidateVertexSets

/-! ## Combining all scales -/

end

end Erdos182

end

/-! ### Upstream module `ErdosProblems/Erdos182/ExactOrder.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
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
# Erdős Problem 182: passing to an exact number of vertices

The asymptotic constructions naturally produce a graph on at most `n`
vertices.  This file records that one can add isolated vertices without
changing the number of edges or creating a positive-degree regular subgraph.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos182/LowerGraph.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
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
# The deterministic layered graph used in the lower bound for Erdős 182

There is one distinguished base layer and `L` later layers.  Every base
vertex chooses one vertex in every later layer.  Thus the edges are naturally
indexed by `Fin (b none) × Fin L`.  Keeping this indexing explicit makes the
exact edge count independent of all analytic choices of the layer sizes.
-/

namespace Erdos182

/-- Vertices in a family consisting of a base layer (`none`) and `L` later
layers (`some j`). -/
abbrev LayerVertex {L : ℕ} (b : Option (Fin L) → ℕ) :=
  Σ i : Option (Fin L), Fin (b i)

/-- The union of the layers strictly after `i`. -/
noncomputable def layerStrictTail {L : ℕ} (b : Option (Fin L) → ℕ) (i : Fin L) :
    Finset (LayerVertex b) :=
  Finset.univ.filter fun v ↦ ∃ j : Fin L, v.1 = some j ∧ i < j

end Erdos182

end

/-! ### Upstream module `ErdosProblems/Erdos182/LowerCombinatorics.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Counting inequalities for the layered lower construction

These are deliberately stated over `ℝ`: this is the form used after dividing
cardinalities by the cardinality of the finite outcome space.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos182/LowerAsymptotic.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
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
# Analytic estimates for the layered PRS construction

This file contains the real-analytic and rounding estimates used in the
layered Pyber--Rődl--Szemerédi lower-bound construction.  Layers are
numbered from zero: layer `0` has real size `n / 2`, while layer `i` has
the scale called `a_(i+1)` in the mathematical write-up.
-/

open _root_.Filter _root_.Finset
open scoped _root_.Nat

namespace Erdos182

private theorem prs_natCast_choose_le_three_mul_div_pow (n k : ℕ) :
    (n.choose k : ℝ) ≤ (3 * (n : ℝ) / (k : ℝ)) ^ k := by
  by_cases hk : k = 0
  · subst k
    simp
  by_cases hkn : n < k
  · rw [Nat.choose_eq_zero_of_lt hkn]
    simpa only [Nat.cast_zero] using
      (pow_nonneg (by positivity : 0 ≤ 3 * (n : ℝ) / (k : ℝ)) k)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hfacpos : (0 : ℝ) < k ! := by positivity
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * k) := by
    rw [Real.one_le_sqrt]
    have hpi : (3 : ℝ) ≤ Real.pi := (Real.pi_gt_three : (3 : ℝ) < Real.pi).le
    nlinarith [show (1 : ℝ) ≤ k by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk]
  have hstirling : ((k : ℝ) / Real.exp 1) ^ k ≤ (k ! : ℝ) := by
    calc
      ((k : ℝ) / Real.exp 1) ^ k ≤
          Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k := by
        exact le_mul_of_one_le_left (by positivity) hsqrt
      _ ≤ (k ! : ℝ) := Stirling.le_factorial_stirling k
  have hchoose : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k ! : ℝ) :=
    Nat.choose_le_pow_div k n
  calc
    (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k ! : ℝ) := hchoose
    _ ≤ (n : ℝ) ^ k / (((k : ℝ) / Real.exp 1) ^ k) := by
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hstirling
    _ = (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
      simp only [div_pow]
      field_simp
      ring
    _ ≤ (3 * (n : ℝ) / (k : ℝ)) ^ k := by
      gcongr
      exact Real.exp_one_lt_three.le

/-- The two binomial estimates, collected in the exact form needed by the
bad-event union bound. -/
lemma prs_choose_bridge_core
    (n x B r : ℕ) (E : ℝ)
    (hx : 0 < x) (hB : 0 < B)
    (hr : 11 * x ≤ 10 * r)
    (hbase : 3 * (x : ℝ) / (2 * (B : ℝ)) ≤ 1)
    (hE : 3 * (n : ℝ) / (x : ℝ) *
      (3 * (x : ℝ) / (2 * (B : ℝ))) ^ (11 / 10 : ℝ) ≤ E) :
    (n.choose x : ℝ) * ((x.choose 2).choose r : ℝ) / (B : ℝ) ^ r ≤ E ^ x := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hrR : (11 / 10 : ℝ) * x ≤ r := by
    have hr' : (11 : ℝ) * x ≤ 10 * r := by exact_mod_cast hr
    nlinarith
  have hxr : x ≤ r := by omega
  have hrpos : (0 : ℝ) < r := by exact_mod_cast lt_of_lt_of_le hx hxr
  have hchoose2 : (x.choose 2 : ℝ) ≤ (x : ℝ) ^ 2 / 2 := by
    rw [Nat.cast_choose_two]
    nlinarith
  have hsecondbase :
      3 * (x.choose 2 : ℝ) / (r : ℝ) / (B : ℝ) ≤
        3 * (x : ℝ) / (2 * (B : ℝ)) := by
    calc
      3 * (x.choose 2 : ℝ) / (r : ℝ) / (B : ℝ)
          ≤ 3 * ((x : ℝ) ^ 2 / 2) / (r : ℝ) / (B : ℝ) := by gcongr
      _ ≤ 3 * (x : ℝ) / (2 * (B : ℝ)) := by
        have hxrR : (x : ℝ) ≤ r := by exact_mod_cast hxr
        rw [div_le_iff₀ hBR, div_le_iff₀ hrpos]
        field_simp
        nlinarith
  have hbasepos : 0 < 3 * (x : ℝ) / (2 * (B : ℝ)) := by positivity
  have hchoose1 := prs_natCast_choose_le_three_mul_div_pow n x
  have hchoose2r := prs_natCast_choose_le_three_mul_div_pow (x.choose 2) r
  have hdecay :
      (3 * (x : ℝ) / (2 * (B : ℝ))) ^ r ≤
        (3 * (x : ℝ) / (2 * (B : ℝ))) ^ ((11 / 10 : ℝ) * x) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hbasepos hbase hrR
  have hfactor :
      (3 * (n : ℝ) / (x : ℝ)) ^ x *
          (3 * (x : ℝ) / (2 * (B : ℝ))) ^ ((11 / 10 : ℝ) * x) =
        (3 * (n : ℝ) / (x : ℝ) *
          (3 * (x : ℝ) / (2 * (B : ℝ))) ^ (11 / 10 : ℝ)) ^ x := by
    rw [mul_pow]
    congr 1
    exact Real.rpow_mul_natCast hbasepos.le (11 / 10 : ℝ) x
  calc
    (n.choose x : ℝ) * ((x.choose 2).choose r : ℝ) / (B : ℝ) ^ r
        = (n.choose x : ℝ) *
            (((x.choose 2).choose r : ℝ) / (B : ℝ) ^ r) := by ring
    _ ≤ (3 * (n : ℝ) / (x : ℝ)) ^ x *
          ((3 * (x.choose 2 : ℝ) / (r : ℝ)) ^ r / (B : ℝ) ^ r) := by
      gcongr
    _ = (3 * (n : ℝ) / (x : ℝ)) ^ x *
          (3 * (x.choose 2 : ℝ) / (r : ℝ) / (B : ℝ)) ^ r := by
      congr 1
      exact (div_pow (3 * (x.choose 2 : ℝ) / (r : ℝ)) (B : ℝ) r).symm
    _ ≤ (3 * (n : ℝ) / (x : ℝ)) ^ x *
          (3 * (x : ℝ) / (2 * (B : ℝ))) ^ r := by gcongr
    _ ≤ (3 * (n : ℝ) / (x : ℝ)) ^ x *
          (3 * (x : ℝ) / (2 * (B : ℝ))) ^ ((11 / 10 : ℝ) * x) := by gcongr
    _ = (3 * (n : ℝ) / (x : ℝ) *
          (3 * (x : ℝ) / (2 * (B : ℝ))) ^ (11 / 10 : ℝ)) ^ x := hfactor
    _ ≤ E ^ x := by gcongr

/-- The elementary base appearing in `prs_choose_bridge_core` is bounded
by the cleaner layer-size bracket. -/
lemma prs_choose_base_le_badEvent_bracket
    {n x b B : ℕ} (hx : 0 < x) (hb : 0 < b) (hB : 0 < B)
    (hxb : x ≤ 1000 * b) :
    3 * (n : ℝ) / (x : ℝ) *
        (3 * (x : ℝ) / (2 * (B : ℝ))) ^ (11 / 10 : ℝ) ≤
      20 * (n : ℝ) * (b : ℝ) ^ (1 / 10 : ℝ) /
        (B : ℝ) ^ (11 / 10 : ℝ) := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hxle : (x : ℝ) ≤ 1000 * (b : ℝ) := by exact_mod_cast hxb
  have hroot1000 : (1000 : ℝ) ^ (1 / 10 : ℝ) ≤ 2 := by
    calc
      (1000 : ℝ) ^ (1 / 10 : ℝ) ≤
          ((2 : ℝ) ^ 10) ^ (1 / 10 : ℝ) := by
        exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
  have hxroot : (x : ℝ) ^ (1 / 10 : ℝ) ≤
      2 * (b : ℝ) ^ (1 / 10 : ℝ) := by
    calc
      (x : ℝ) ^ (1 / 10 : ℝ) ≤
          (1000 * (b : ℝ)) ^ (1 / 10 : ℝ) :=
        Real.rpow_le_rpow hxR.le hxle (by norm_num)
      _ = (1000 : ℝ) ^ (1 / 10 : ℝ) *
          (b : ℝ) ^ (1 / 10 : ℝ) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1000) hbR.le]
      _ ≤ 2 * (b : ℝ) ^ (1 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_right hroot1000 (Real.rpow_nonneg hbR.le _)
  have hc : ((3 : ℝ) / 2) ^ (11 / 10 : ℝ) ≤ 3 := by
    calc
      ((3 : ℝ) / 2) ^ (11 / 10 : ℝ) ≤ ((3 : ℝ) / 2) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 9 / 4 := by norm_num [Real.rpow_two]
      _ ≤ 3 := by norm_num
  have hq :
      (3 * (x : ℝ) / (2 * (B : ℝ))) ^ (11 / 10 : ℝ) =
        ((3 : ℝ) / 2) ^ (11 / 10 : ℝ) *
          (x : ℝ) ^ (11 / 10 : ℝ) /
            (B : ℝ) ^ (11 / 10 : ℝ) := by
    rw [show 3 * (x : ℝ) / (2 * (B : ℝ)) =
      ((3 : ℝ) / 2 * (x : ℝ)) / (B : ℝ) by field_simp]
    rw [Real.div_rpow (by positivity) hBR.le, Real.mul_rpow (by positivity) hxR.le]
  have hxsplit : (x : ℝ) ^ (11 / 10 : ℝ) =
      (x : ℝ) * (x : ℝ) ^ (1 / 10 : ℝ) := by
    rw [show (11 / 10 : ℝ) = 1 + 1 / 10 by norm_num,
      Real.rpow_add hxR, Real.rpow_one]
  rw [hq, hxsplit]
  have hden : 0 < (B : ℝ) ^ (11 / 10 : ℝ) := Real.rpow_pos_of_pos hBR _
  have hc' : 3 * (((3 : ℝ) / 2) ^ (11 / 10 : ℝ)) ≤ 9 := by nlinarith
  have hroot' : 9 * (x : ℝ) ^ (1 / 10 : ℝ) ≤
      18 * (b : ℝ) ^ (1 / 10 : ℝ) := by
    nlinarith [hxroot]
  field_simp [hxR.ne', hden.ne']
  have hcombine :
      3 * (((3 : ℝ) / 2) ^ (11 / 10 : ℝ)) *
          (x : ℝ) ^ (1 / 10 : ℝ) ≤
        20 * (b : ℝ) ^ (1 / 10 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hc'
      (Real.rpow_nonneg hxR.le (1 / 10 : ℝ))
    have hbpow : 0 ≤ (b : ℝ) ^ (1 / 10 : ℝ) :=
      Real.rpow_nonneg (Nat.cast_nonneg b) _
    nlinarith [h1, hroot']
  simpa [mul_assoc, mul_comm, mul_left_comm] using
    mul_le_mul_of_nonneg_left hcombine (Nat.cast_nonneg n)

/-- The logarithmic number of layers in the PRS construction. -/
noncomputable def prsLayerCount (n : ℕ) : ℕ :=
  ⌊Real.log (Real.log (n : ℝ)) / 10⌋₊

/-- The square-root logarithmic scale in the PRS construction. -/
noncomputable def prsY (n : ℕ) : ℝ :=
  Real.sqrt (Real.log (n : ℝ))

/-- The unrounded size of the layer numbered `i`. -/
noncomputable def prsRealLayerSize (n i : ℕ) : ℝ :=
  (n : ℝ) / 2 * Real.exp (-(((20 ^ (i + 1) - 20 : ℕ) : ℝ) * prsY n))

/-- The integer size of the layer numbered `i`. -/
noncomputable def prsLayerSize (n i : ℕ) : ℕ :=
  ⌊prsRealLayerSize n i⌋₊

/-- `ceil (11x/10)`, written without a real-valued ceiling. -/
def prsBadEdgeCount (x : ℕ) : ℕ :=
  (11 * x + 9) / 10

lemma eleven_mul_le_ten_mul_prsBadEdgeCount (x : ℕ) :
    11 * x ≤ 10 * prsBadEdgeCount x := by
  simp only [prsBadEdgeCount]
  omega

@[simp] lemma prsRealLayerSize_zero (n : ℕ) :
    prsRealLayerSize n 0 = (n : ℝ) / 2 := by
  simp [prsRealLayerSize]

@[simp] lemma prsLayerSize_zero (n : ℕ) :
    prsLayerSize n 0 = n / 2 := by
  simp only [prsLayerSize, prsRealLayerSize_zero]
  simpa using (Nat.floor_div_natCast (n : ℝ) 2)

/-- Logarithm of an unrounded layer size. -/
lemma log_prsRealLayerSize {n i : ℕ} (hn : 0 < n) :
    Real.log (prsRealLayerSize n i) =
      Real.log (n : ℝ) - Real.log 2 -
        ((20 ^ (i + 1) - 20 : ℕ) : ℝ) * prsY n := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  rw [prsRealLayerSize, Real.log_mul (div_ne_zero hnr.ne' (by norm_num))
      (Real.exp_ne_zero _), Real.log_div hnr.ne' (by norm_num), Real.log_exp]
  ring

/-- The layer count tends to infinity. -/
lemma tendsto_prsLayerCount_atTop : Tendsto prsLayerCount atTop atTop := by
  exact tendsto_nat_floor_atTop.comp
    ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop |>.const_mul_atTop
      (show 0 < (10 : ℝ)⁻¹ by positivity)) |>.comp tendsto_natCast_atTop_atTop |>.congr'
        (by filter_upwards [] with n; simp [div_eq_mul_inv, mul_comm]))

lemma eventually_two_le_prsLayerCount : ∀ᶠ n : ℕ in atTop, 2 ≤ prsLayerCount n :=
  tendsto_prsLayerCount_atTop.eventually_ge_atTop 2

/-- The square-root logarithmic scale tends to infinity. -/
lemma tendsto_prsY_atTop : Tendsto prsY atTop atTop := by
  exact Real.tendsto_sqrt_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma log_twenty_lt_four : Real.log 20 < 4 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 20)]
  calc
    (20 : ℝ) < (2.7 : ℝ) ^ 4 := by norm_num
    _ < (2.7182818283 : ℝ) ^ 4 := by
      exact pow_lt_pow_left₀ (by norm_num) (by norm_num)
        (by norm_num : (4 : ℕ) ≠ 0)
    _ < (Real.exp 1) ^ 4 := by
      exact pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num)
        (by norm_num : (4 : ℕ) ≠ 0)
    _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num

/-- The largest power of twenty occurring among the active layers is at
most a two-fifths power of `log n`.  The deliberately loose exponent leaves
room for the square-root factor in the definition of the layer sizes. -/
lemma prs_twenty_pow_le {n i : ℕ}
    (hL : 1 ≤ Real.log (n : ℝ)) (hi : i < prsLayerCount n) :
    ((20 ^ (i + 1) : ℕ) : ℝ) ≤ (Real.log (n : ℝ)) ^ (2 / 5 : ℝ) := by
  have hiC : i + 1 ≤ prsLayerCount n := Nat.succ_le_iff.mpr hi
  have hpow : (20 : ℝ) ^ (i + 1) ≤ (20 : ℝ) ^ prsLayerCount n := by
    exact pow_le_pow_right₀ (by norm_num) hiC
  have hlogL : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg hL
  have hC : (prsLayerCount n : ℝ) ≤ Real.log (Real.log (n : ℝ)) / 10 := by
    exact_mod_cast Nat.floor_le (div_nonneg hlogL (by norm_num))
  have hexponent :
      Real.log 20 * (prsLayerCount n : ℝ) ≤
        Real.log (Real.log (n : ℝ)) * (2 / 5 : ℝ) := by
    calc
      Real.log 20 * (prsLayerCount n : ℝ) ≤
          4 * (prsLayerCount n : ℝ) :=
        mul_le_mul_of_nonneg_right log_twenty_lt_four.le (by positivity)
      _ ≤ 4 * (Real.log (Real.log (n : ℝ)) / 10) :=
        mul_le_mul_of_nonneg_left hC (by norm_num)
      _ = Real.log (Real.log (n : ℝ)) * (2 / 5 : ℝ) := by ring
  calc
    ((20 ^ (i + 1) : ℕ) : ℝ) = (20 : ℝ) ^ (i + 1) := by norm_num
    _ ≤ (20 : ℝ) ^ prsLayerCount n := hpow
    _ = Real.exp (Real.log 20 * (prsLayerCount n : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    _ ≤ Real.exp (Real.log (Real.log (n : ℝ)) * (2 / 5 : ℝ)) :=
      Real.exp_le_exp.mpr hexponent
    _ = (Real.log (n : ℝ)) ^ (2 / 5 : ℝ) := by
      rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hL)]

/-- The exponential loss in any active layer is at most half of `log n`,
once the very slowly growing residual power of `log n` exceeds two. -/
lemma prs_layer_exponent_le {n i : ℕ}
    (hL : 1 ≤ Real.log (n : ℝ))
    (hres : 2 ≤ (Real.log (n : ℝ)) ^ (1 / 10 : ℝ))
    (hi : i < prsLayerCount n) :
    (((20 ^ (i + 1) - 20 : ℕ) : ℝ) * prsY n) ≤
      Real.log (n : ℝ) / 2 := by
  let L : ℝ := Real.log (n : ℝ)
  have hpow := prs_twenty_pow_le hL hi
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hsub : (((20 ^ (i + 1) - 20 : ℕ) : ℝ)) ≤
      ((20 ^ (i + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_le (20 ^ (i + 1)) 20
  have hsqrt : prsY n = L ^ (1 / 2 : ℝ) := by
    simp [prsY, L, Real.sqrt_eq_rpow]
  have hpnonneg : 0 ≤ L ^ (2 / 5 : ℝ) := Real.rpow_nonneg hLpos.le _
  have hhalfnonneg : 0 ≤ L ^ (1 / 2 : ℝ) := Real.rpow_nonneg hLpos.le _
  calc
    (((20 ^ (i + 1) - 20 : ℕ) : ℝ) * prsY n)
        ≤ ((20 ^ (i + 1) : ℕ) : ℝ) * prsY n :=
      mul_le_mul_of_nonneg_right hsub (by simp [prsY])
    _ ≤ L ^ (2 / 5 : ℝ) * L ^ (1 / 2 : ℝ) := by
      rw [hsqrt]
      exact mul_le_mul hpow le_rfl hhalfnonneg (by positivity)
    _ = L ^ (9 / 10 : ℝ) := by
      rw [← Real.rpow_add hLpos]
      norm_num
    _ ≤ L / 2 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      calc
        L ^ (9 / 10 : ℝ) * 2
            ≤ L ^ (9 / 10 : ℝ) * L ^ (1 / 10 : ℝ) :=
          mul_le_mul_of_nonneg_left hres (Real.rpow_nonneg hLpos.le _)
        _ = L := by
          rw [← Real.rpow_add hLpos]
          norm_num

/-- A floor of a real number at least two loses at most a factor two. -/
lemma natFloor_bounds_of_two_le {x : ℝ} (hx : 2 ≤ x) :
    0 < ⌊x⌋₊ ∧ x / 2 ≤ (⌊x⌋₊ : ℝ) ∧ (⌊x⌋₊ : ℝ) ≤ x := by
  have hx0 : 0 ≤ x := by positivity
  have hlo : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
  have hhi : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hpos : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr (by linarith)
  exact ⟨hpos, by constructor <;> nlinarith⟩

/-- Uniformly over every active layer, the real size is eventually at least
two.  This is the only analytic input needed to control all floors at once. -/
lemma eventually_two_le_prsRealLayerSize :
    ∀ᶠ n : ℕ in atTop, ∀ i < prsLayerCount n, 2 ≤ prsRealLayerSize n i := by
  have hLtop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hresTop : Tendsto
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (1 / 10 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp hLtop
  have hexpTop : Tendsto
      (fun n : ℕ ↦ Real.exp (Real.log (n : ℝ) / 2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp <|
      (hLtop.const_mul_atTop (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)).congr'
        (by filter_upwards [] with n; simp [div_eq_mul_inv, mul_comm])
  filter_upwards [hLtop.eventually_ge_atTop 1, hresTop.eventually_ge_atTop 2,
      hexpTop.eventually_ge_atTop 4] with n hL hres hexp i hi
  have hnpos : (0 : ℝ) < n := by
    have hn0 : n ≠ 0 := by
      intro hn
      subst n
      norm_num at hL
    exact_mod_cast Nat.pos_of_ne_zero hn0
  have hexponent := prs_layer_exponent_le hL hres hi
  have hprod : Real.exp (Real.log (n : ℝ) / 2) =
      (n : ℝ) * Real.exp (-(Real.log (n : ℝ) / 2)) := by
    calc
      Real.exp (Real.log (n : ℝ) / 2) =
          Real.exp (Real.log (n : ℝ) + -(Real.log (n : ℝ) / 2)) := by
        congr 1
        ring
      _ = Real.exp (Real.log (n : ℝ)) *
          Real.exp (-(Real.log (n : ℝ) / 2)) := Real.exp_add _ _
      _ = (n : ℝ) * Real.exp (-(Real.log (n : ℝ) / 2)) := by
        rw [Real.exp_log hnpos]
  calc
    2 ≤ Real.exp (Real.log (n : ℝ) / 2) / 2 := by linarith
    _ = (n : ℝ) / 2 * Real.exp (-(Real.log (n : ℝ) / 2)) := by
      rw [hprod]
      ring
    _ ≤ prsRealLayerSize n i := by
      simp only [prsRealLayerSize]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.exp_le_exp.mpr (neg_le_neg hexponent)

/-- Eventual positivity and the two floor inequalities, simultaneously for
all active layers. -/
lemma eventually_prsLayerSize_bounds :
    ∀ᶠ n : ℕ in atTop, ∀ i < prsLayerCount n,
      0 < prsLayerSize n i ∧
      prsRealLayerSize n i / 2 ≤ (prsLayerSize n i : ℝ) ∧
      (prsLayerSize n i : ℝ) ≤ prsRealLayerSize n i := by
  filter_upwards [eventually_two_le_prsRealLayerSize] with n hn i hi
  simpa only [prsLayerSize] using natFloor_bounds_of_two_le (hn i hi)

private lemma four_mul_exp_neg_two_le_one :
    4 * Real.exp (-2) ≤ (1 : ℝ) := by
  have he : (4 : ℝ) ≤ Real.exp 2 := by
    calc
      (4 : ℝ) ≤ (2.7 : ℝ) ^ 2 := by norm_num
      _ ≤ (Real.exp 1) ^ 2 := by
        exact (pow_lt_pow_left₀ (lt_of_lt_of_le (by norm_num) Real.exp_one_gt_d9.le)
          (by norm_num) (by norm_num : (2 : ℕ) ≠ 0)).le
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [Real.exp_neg]
  rw [← div_eq_mul_inv, div_le_one (Real.exp_pos 2)]
  exact he

private lemma eight_thousand_mul_exp_neg_ten_le_one :
    8000 * Real.exp (-10) ≤ (1 : ℝ) := by
  have he : (8000 : ℝ) ≤ Real.exp 10 := by
    calc
      (8000 : ℝ) ≤ (2.7 : ℝ) ^ 10 := by norm_num
      _ ≤ (Real.exp 1) ^ 10 := by
        exact (pow_lt_pow_left₀ (lt_of_lt_of_le (by norm_num) Real.exp_one_gt_d9.le)
          (by norm_num) (by norm_num : (10 : ℕ) ≠ 0)).le
      _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
  rw [Real.exp_neg]
  rw [← div_eq_mul_inv, div_le_one (Real.exp_pos 10)]
  exact he

private lemma prs_coefficient_succ (i : ℕ) :
    20 ^ (i + 2) - 20 = (20 ^ (i + 1) - 20) + 19 * 20 ^ (i + 1) := by
  have hp : 20 ≤ 20 ^ (i + 1) := by
    simpa [pow_succ] using
      (Nat.mul_le_mul_left 20 (Nat.one_le_pow i 20 (by norm_num)))
  rw [show i + 2 = (i + 1) + 1 by omega, pow_succ]
  omega

/-- Consecutive unrounded layers decay by at least a factor four as soon
as `sqrt (log n) ≥ 1`. -/
lemma four_mul_prsRealLayerSize_succ_le {n i : ℕ} (hy : 1 ≤ prsY n) :
    4 * prsRealLayerSize n (i + 1) ≤ prsRealLayerSize n i := by
  let d : ℝ := ((20 ^ (i + 1) - 20 : ℕ) : ℝ)
  let d' : ℝ := ((20 ^ (i + 2) - 20 : ℕ) : ℝ)
  have hd : d + 380 ≤ d' := by
    have hpow : 20 ≤ 20 ^ (i + 1) := by
      simpa [pow_succ] using
        (Nat.mul_le_mul_left 20 (Nat.one_le_pow i 20 (by norm_num)))
    have hnat : (20 ^ (i + 1) - 20) + 380 ≤ 20 ^ (i + 2) - 20 := by
      rw [prs_coefficient_succ]
      omega
    change (((20 ^ (i + 1) - 20 : ℕ) : ℝ) + 380 ≤
      ((20 ^ (i + 2) - 20 : ℕ) : ℝ))
    exact_mod_cast hnat
  have hgap : d * prsY n + 2 ≤ d' * prsY n := by
    have hy0 : 0 ≤ prsY n := by positivity
    have := mul_le_mul_of_nonneg_right hd hy0
    nlinarith
  have hexp : 4 * Real.exp (-(d' * prsY n)) ≤ Real.exp (-(d * prsY n)) := by
    calc
      4 * Real.exp (-(d' * prsY n))
          ≤ 4 * Real.exp (-(d * prsY n) - 2) := by
        gcongr
        linarith
      _ = Real.exp (-(d * prsY n)) * (4 * Real.exp (-2)) := by
        rw [Real.exp_sub]
        have hneg : (Real.exp 2)⁻¹ = Real.exp (-2) := (Real.exp_neg 2).symm
        rw [div_eq_mul_inv, hneg]
        ring
      _ ≤ Real.exp (-(d * prsY n)) * 1 :=
        mul_le_mul_of_nonneg_left four_mul_exp_neg_two_le_one (Real.exp_pos _).le
      _ = Real.exp (-(d * prsY n)) := by ring
  simp only [prsRealLayerSize]
  change 4 * ((n : ℝ) / 2 * Real.exp (-(d' * prsY n))) ≤
    (n : ℝ) / 2 * Real.exp (-(d * prsY n))
  have hm := mul_le_mul_of_nonneg_left hexp
    (show (0 : ℝ) ≤ (n : ℝ) / 2 by positivity)
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hm

/-- The actual separation of consecutive PRS layers is far stronger than
dyadic; this form supplies the base-at-most-one condition in the binomial
union bound. -/
lemma eight_thousand_mul_prsRealLayerSize_succ_le {n i : ℕ}
    (hy : 1 ≤ prsY n) :
    8000 * prsRealLayerSize n (i + 1) ≤ prsRealLayerSize n i := by
  let d : ℝ := ((20 ^ (i + 1) - 20 : ℕ) : ℝ)
  let d' : ℝ := ((20 ^ (i + 2) - 20 : ℕ) : ℝ)
  have hd : d + 380 ≤ d' := by
    have hpow : 20 ≤ 20 ^ (i + 1) := by
      simpa [pow_succ] using
        (Nat.mul_le_mul_left 20 (Nat.one_le_pow i 20 (by norm_num)))
    have hnat : (20 ^ (i + 1) - 20) + 380 ≤ 20 ^ (i + 2) - 20 := by
      rw [prs_coefficient_succ]
      omega
    change (((20 ^ (i + 1) - 20 : ℕ) : ℝ) + 380 ≤
      ((20 ^ (i + 2) - 20 : ℕ) : ℝ))
    exact_mod_cast hnat
  have hgap : d * prsY n + 10 ≤ d' * prsY n := by
    have hy0 : 0 ≤ prsY n := by positivity
    have := mul_le_mul_of_nonneg_right hd hy0
    nlinarith
  have hexp : 8000 * Real.exp (-(d' * prsY n)) ≤
      Real.exp (-(d * prsY n)) := by
    calc
      8000 * Real.exp (-(d' * prsY n))
          ≤ 8000 * Real.exp (-(d * prsY n) - 10) := by
        gcongr
        linarith
      _ = Real.exp (-(d * prsY n)) * (8000 * Real.exp (-10)) := by
        rw [Real.exp_sub]
        have hneg : (Real.exp 10)⁻¹ = Real.exp (-10) := (Real.exp_neg 10).symm
        rw [div_eq_mul_inv, hneg]
        ring
      _ ≤ Real.exp (-(d * prsY n)) * 1 :=
        mul_le_mul_of_nonneg_left eight_thousand_mul_exp_neg_ten_le_one
          (Real.exp_pos _).le
      _ = Real.exp (-(d * prsY n)) := by ring
  simp only [prsRealLayerSize]
  change 8000 * ((n : ℝ) / 2 * Real.exp (-(d' * prsY n))) ≤
    (n : ℝ) / 2 * Real.exp (-(d * prsY n))
  have hm := mul_le_mul_of_nonneg_left hexp
    (show (0 : ℝ) ≤ (n : ℝ) / 2 by positivity)
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hm

/-- The rounded layer sizes satisfy the convenient dyadic decay used by
the tail estimates. -/
lemma eventually_two_mul_prsLayerSize_succ_le :
    ∀ᶠ n : ℕ in atTop, ∀ i, i + 1 < prsLayerCount n →
      2 * prsLayerSize n (i + 1) ≤ prsLayerSize n i := by
  filter_upwards [eventually_prsLayerSize_bounds,
      tendsto_prsY_atTop.eventually_ge_atTop 1] with n hb hy i hi
  have hi' : i < prsLayerCount n := lt_trans (Nat.lt_succ_self i) hi
  have hdecay := four_mul_prsRealLayerSize_succ_le (n := n) (i := i) hy
  have hcast : (2 * prsLayerSize n (i + 1) : ℝ) ≤ prsLayerSize n i := by
    calc
      (2 * prsLayerSize n (i + 1) : ℝ)
          ≤ 2 * prsRealLayerSize n (i + 1) := by
        exact mul_le_mul_of_nonneg_left (hb (i + 1) hi).2.2 (by norm_num)
      _ ≤ prsRealLayerSize n i / 2 := by linarith
      _ ≤ (prsLayerSize n i : ℝ) := (hb i hi').2.1
  exact_mod_cast hcast

/-- Rounded consecutive layers retain a factor `4000` of separation. -/
lemma eventually_four_thousand_mul_prsLayerSize_succ_le :
    ∀ᶠ n : ℕ in atTop, ∀ i, i + 1 < prsLayerCount n →
      4000 * prsLayerSize n (i + 1) ≤ prsLayerSize n i := by
  filter_upwards [eventually_prsLayerSize_bounds,
      tendsto_prsY_atTop.eventually_ge_atTop 1] with n hb hy i hi
  have hi' : i < prsLayerCount n := lt_trans (Nat.lt_succ_self i) hi
  have hdecay := eight_thousand_mul_prsRealLayerSize_succ_le
    (n := n) (i := i) hy
  have hcast : (4000 * prsLayerSize n (i + 1) : ℝ) ≤ prsLayerSize n i := by
    calc
      (4000 * prsLayerSize n (i + 1) : ℝ)
          ≤ 4000 * prsRealLayerSize n (i + 1) := by
        exact mul_le_mul_of_nonneg_left (hb (i + 1) hi).2.2 (by norm_num)
      _ ≤ prsRealLayerSize n i / 2 := by nlinarith
      _ ≤ (prsLayerSize n i : ℝ) := (hb i hi').2.1
  exact_mod_cast hcast

/-- A finite dyadically decreasing sequence has total mass at most twice
its first term. -/
lemma sum_range_le_two_mul_of_two_mul_succ_le (b : ℕ → ℕ) (m : ℕ)
    (hstep : ∀ j, j + 1 < m → 2 * b (j + 1) ≤ b j) :
    ∑ j ∈ Finset.range m, b j ≤ 2 * b 0 := by
  induction m generalizing b with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ']
      by_cases hm : m = 0
      · subst m
        simp
        omega
      · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
        have htail : ∑ j ∈ Finset.range m, b (j + 1) ≤ 2 * b 1 := by
          apply ih (fun j ↦ b (j + 1))
          intro j hj
          simpa only [Nat.add_assoc, Nat.one_add] using
            hstep (j + 1) (by omega)
        have hfirst : 2 * b 1 ≤ b 0 := by
          simpa using hstep 0 (by omega)
        omega

/-- Every tail of the active rounded layers is at most twice its first
term.  The sum is empty when `i + 1 ≥ prsLayerCount n`. -/
lemma eventually_prsLayer_tail_le :
    ∀ᶠ n : ℕ in atTop, ∀ i,
      ∑ j ∈ Finset.Ico (i + 1) (prsLayerCount n), prsLayerSize n j ≤
        2 * prsLayerSize n (i + 1) := by
  filter_upwards [eventually_two_mul_prsLayerSize_succ_le] with n hstep i
  by_cases hi : i + 1 < prsLayerCount n
  · rw [Finset.sum_Ico_eq_sum_range]
    let m := prsLayerCount n - (i + 1)
    have hgeom := sum_range_le_two_mul_of_two_mul_succ_le
      (fun j ↦ prsLayerSize n (i + 1 + j)) m (by
        intro j hj
        apply hstep (i + 1 + j)
        omega)
    simpa [m, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hgeom
  · have : Finset.Ico (i + 1) (prsLayerCount n) = ∅ := by
      exact Finset.Ico_eq_empty hi
    simp [this]

/-- The active layers occupy at most `n` vertices; the remaining vertices
can therefore be padded by isolates. -/
lemma eventually_prsLayer_sum_le :
    ∀ᶠ n : ℕ in atTop,
      ∑ i ∈ Finset.range (prsLayerCount n), prsLayerSize n i ≤ n := by
  filter_upwards [eventually_prsLayer_tail_le, eventually_prsLayerSize_bounds,
      eventually_two_le_prsLayerCount,
      tendsto_prsY_atTop.eventually_ge_atTop 1] with n htail hb hC hy
  have h0 : 0 < prsLayerCount n := by omega
  have h1 : 1 < prsLayerCount n := by omega
  have hsplit :
      ∑ i ∈ Finset.range (prsLayerCount n), prsLayerSize n i =
        prsLayerSize n 0 +
          ∑ i ∈ Finset.Ico 1 (prsLayerCount n), prsLayerSize n i := by
    rw [← Finset.sum_range_add_sum_Ico (f := fun i ↦ prsLayerSize n i)
      (show 1 ≤ prsLayerCount n by omega)]
    simp
  have hdecay := four_mul_prsRealLayerSize_succ_le (n := n) (i := 0) hy
  have hreal0 : prsRealLayerSize n 0 = (n : ℝ) / 2 := prsRealLayerSize_zero n
  have hcast :
      ((prsLayerSize n 0 + 2 * prsLayerSize n 1 : ℕ) : ℝ) ≤ n := by
    norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    have hb0 := (hb 0 h0).2.2
    have hb1 := (hb 1 h1).2.2
    rw [hreal0] at hb0 hdecay
    nlinarith
  have hnat : prsLayerSize n 0 + 2 * prsLayerSize n 1 ≤ n := by
    exact_mod_cast hcast
  rw [hsplit]
  exact Nat.add_le_add_left (htail 0) _ |>.trans hnat

/-- A convenient comparison between the layer count and the square-root
logarithmic scale. -/
lemma prsLayerCount_le_prsY {n : ℕ} (hL : 1 ≤ Real.log (n : ℝ)) :
    (prsLayerCount n : ℝ) ≤ prsY n := by
  let L : ℝ := Real.log (n : ℝ)
  let y : ℝ := Real.sqrt L
  have hL0 : 0 ≤ L := hL.trans' zero_le_one
  have hy : 1 ≤ y := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_le_sqrt hL
  have hypos : 0 < y := zero_lt_one.trans_le hy
  have hsq : y * y = L := by
    simpa [y, pow_two] using Real.sq_sqrt hL0
  have hlogeq : Real.log L = 2 * Real.log y := by
    rw [← hsq, Real.log_mul hypos.ne' hypos.ne']
    ring
  have hlogy : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hypos
  have hC : (prsLayerCount n : ℝ) ≤ Real.log L / 10 := by
    exact_mod_cast Nat.floor_le
      (div_nonneg (Real.log_nonneg hL) (by norm_num : (0 : ℝ) ≤ 10))
  rw [show prsY n = y by rfl]
  rw [hlogeq] at hC
  nlinarith

private lemma prs_log_coefficient_le {i : ℕ} (hi : 1 ≤ i) :
    -(1 / 10 : ℝ) * ((20 ^ (i + 1) - 20 : ℕ) : ℝ) +
        (11 / 10 : ℝ) * ((20 ^ i - 20 : ℕ) : ℝ) ≤ -38 := by
  have hp : 20 ≤ 20 ^ i := by
    calc
      20 = 20 ^ 1 := by norm_num
      _ ≤ 20 ^ i := pow_le_pow_right₀ (by norm_num) hi
  have hp' : 20 ≤ 20 ^ (i + 1) := hp.trans
    (pow_le_pow_right₀ (by norm_num) (Nat.le_succ i))
  rw [Nat.cast_sub hp', Nat.cast_sub hp]
  norm_num only [Nat.cast_pow, Nat.cast_ofNat, pow_succ]
  have hpr : (20 : ℝ) ≤ (20 : ℝ) ^ i := by exact_mod_cast hp
  norm_num [div_eq_mul_inv]
  nlinarith

/-- The bracket in the PRS bad-event estimate decays exponentially in
`sqrt (log n)`, uniformly over all noninitial active layers. -/
lemma eventually_prs_badEvent_bracket_le :
    ∀ᶠ n : ℕ in atTop, ∀ i, 1 ≤ i → i < prsLayerCount n →
      20 * (n : ℝ) * (prsLayerSize n i : ℝ) ^ (1 / 10 : ℝ) /
          (prsLayerSize n (i - 1) : ℝ) ^ (11 / 10 : ℝ) ≤
        Real.exp (-(prsY n / 2)) := by
  have hLtop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_prsLayerSize_bounds,
      tendsto_prsY_atTop.eventually_ge_atTop 1,
      hLtop.eventually_ge_atTop 1] with n hb hy hL i hi hiC
  have hn : 0 < n := by
    by_contra hn
    have : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    norm_num at hL
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have him1 : i - 1 < prsLayerCount n := lt_of_le_of_lt (Nat.sub_le i 1) hiC
  have hbi : 0 < prsLayerSize n i := (hb i hiC).1
  have hbim1 : 0 < prsLayerSize n (i - 1) := (hb (i - 1) him1).1
  have hbiR : (0 : ℝ) < prsLayerSize n i := by exact_mod_cast hbi
  have hbim1R : (0 : ℝ) < prsLayerSize n (i - 1) := by exact_mod_cast hbim1
  have hai : 0 < prsRealLayerSize n i := by
    simp only [prsRealLayerSize]
    positivity
  have haim1 : 0 < prsRealLayerSize n (i - 1) := by
    simp only [prsRealLayerSize]
    positivity
  have hlogbi : Real.log (prsLayerSize n i : ℝ) ≤
      Real.log (prsRealLayerSize n i) :=
    Real.log_le_log (by exact_mod_cast hbi) (hb i hiC).2.2
  have hlogbim1 : Real.log (prsRealLayerSize n (i - 1) / 2) ≤
      Real.log (prsLayerSize n (i - 1) : ℝ) :=
    Real.log_le_log (by positivity) (hb (i - 1) him1).2.1
  have hlogai := log_prsRealLayerSize (i := i) hn
  have hlogaim1 : Real.log (prsRealLayerSize n (i - 1) / 2) =
      Real.log (n : ℝ) - 2 * Real.log 2 -
        ((20 ^ i - 20 : ℕ) : ℝ) * prsY n := by
    rw [Real.log_div haim1.ne' (by norm_num), log_prsRealLayerSize hn]
    rw [show i - 1 + 1 = i by omega]
    ring
  have hcoeff := prs_log_coefficient_le hi
  have hcoeffY := mul_le_mul_of_nonneg_right hcoeff (by positivity : 0 ≤ prsY n)
  have hlog20 : Real.log 20 ≤ 4 := log_twenty_lt_four.le
  have hlog2 : Real.log 2 ≤ 1 := by
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  let Q : ℝ := 20 * (n : ℝ) * (prsLayerSize n i : ℝ) ^ (1 / 10 : ℝ) /
    (prsLayerSize n (i - 1) : ℝ) ^ (11 / 10 : ℝ)
  have hQ : 0 < Q := by
    dsimp [Q]
    exact div_pos
      (mul_pos (mul_pos (by norm_num) hnr) (Real.rpow_pos_of_pos hbiR _))
      (Real.rpow_pos_of_pos hbim1R _)
  rw [← Real.log_le_iff_le_exp hQ]
  have hlogQ : Real.log Q =
      Real.log 20 + Real.log (n : ℝ) +
        (1 / 10 : ℝ) * Real.log (prsLayerSize n i : ℝ) -
        (11 / 10 : ℝ) * Real.log (prsLayerSize n (i - 1) : ℝ) := by
    dsimp [Q]
    rw [Real.log_div
        (mul_ne_zero (mul_ne_zero (by norm_num) hnr.ne')
          (Real.rpow_pos_of_pos hbiR _).ne')
        (Real.rpow_pos_of_pos hbim1R _).ne',
      Real.log_mul (mul_ne_zero (by norm_num) hnr.ne')
        (Real.rpow_pos_of_pos hbiR _).ne',
      Real.log_mul (by norm_num) hnr.ne',
      Real.log_rpow hbiR, Real.log_rpow hbim1R]
  rw [hlogQ]
  rw [hlogai] at hlogbi
  rw [hlogaim1] at hlogbim1
  nlinarith

/-- Complete numerical estimate for one PRS bad event.  This is the form
used after the union bound over the vertex set and its demanded edges. -/
lemma eventually_prs_badEvent_choose_bound :
    ∀ᶠ n : ℕ in atTop, ∀ i, 1 ≤ i → i < prsLayerCount n →
      ∀ x, 1 ≤ x → x ≤ 1000 * prsLayerSize n i →
        (n.choose x : ℝ) *
            ((x.choose 2).choose (prsBadEdgeCount x) : ℝ) /
              (prsLayerSize n (i - 1) : ℝ) ^ prsBadEdgeCount x ≤
          Real.exp (-(x : ℝ) * prsY n / 2) := by
  filter_upwards [eventually_prsLayerSize_bounds,
      eventually_four_thousand_mul_prsLayerSize_succ_le,
      eventually_prs_badEvent_bracket_le] with n hb hsep hbracket i hi hiC x hx hxb
  have hxpos : 0 < x := by omega
  have him1 : i - 1 < prsLayerCount n := lt_of_le_of_lt (Nat.sub_le i 1) hiC
  have him1succ : (i - 1) + 1 = i := by omega
  have hbi : 0 < prsLayerSize n i := (hb i hiC).1
  have hB : 0 < prsLayerSize n (i - 1) := (hb (i - 1) him1).1
  have hsep' : 4000 * prsLayerSize n i ≤ prsLayerSize n (i - 1) := by
    simpa only [him1succ] using hsep (i - 1) (by omega)
  have hbase :
      3 * (x : ℝ) / (2 * (prsLayerSize n (i - 1) : ℝ)) ≤ 1 := by
    have hxR : (x : ℝ) ≤ 1000 * prsLayerSize n i := by exact_mod_cast hxb
    have hsepR : (4000 : ℝ) * prsLayerSize n i ≤
        prsLayerSize n (i - 1) := by exact_mod_cast hsep'
    rw [div_le_one (by positivity : (0 : ℝ) <
      2 * (prsLayerSize n (i - 1) : ℝ))]
    nlinarith
  have hE : 3 * (n : ℝ) / (x : ℝ) *
      (3 * (x : ℝ) / (2 * (prsLayerSize n (i - 1) : ℝ))) ^
          (11 / 10 : ℝ) ≤ Real.exp (-(prsY n / 2)) :=
    (prs_choose_base_le_badEvent_bracket hxpos hbi hB hxb).trans
      (hbracket i hi hiC)
  have hcore := prs_choose_bridge_core n x (prsLayerSize n (i - 1))
    (prsBadEdgeCount x) (Real.exp (-(prsY n / 2))) hxpos hB
    (eleven_mul_le_ten_mul_prsBadEdgeCount x) hbase hE
  calc
    (n.choose x : ℝ) *
          ((x.choose 2).choose (prsBadEdgeCount x) : ℝ) /
            (prsLayerSize n (i - 1) : ℝ) ^ prsBadEdgeCount x
        ≤ Real.exp (-(prsY n / 2)) ^ x := hcore
    _ = Real.exp (-(x : ℝ) * prsY n / 2) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring

end Erdos182

end

/-! ### Upstream module `ErdosProblems/Erdos182/LowerUnion.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-! # The all-scales union bound in the PRS lower construction -/

namespace Erdos182

noncomputable section

/-- The exponential summands in the lower construction are powers of the
first summand. -/
lemma exp_neg_nat_succ_mul_half (y : ℝ) (x : ℕ) :
    Real.exp (-(((x + 1 : ℕ) : ℝ) * y / 2)) =
      Real.exp (-(y / 2)) ^ (x + 1) := by
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- A finite initial segment of the relevant exponential series is bounded
by twice its first term once that term is at most `1/2`. -/
lemma sum_exp_neg_succ_mul_half_le (m : ℕ) (y : ℝ)
    (hhalf : Real.exp (-(y / 2)) ≤ (1 / 2 : ℝ)) :
    ∑ x ∈ Finset.range m, Real.exp (-(((x + 1 : ℕ) : ℝ) * y / 2)) ≤
      2 * Real.exp (-(y / 2)) := by
  let q : ℝ := Real.exp (-(y / 2))
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  calc
    ∑ x ∈ Finset.range m, Real.exp (-(((x + 1 : ℕ) : ℝ) * y / 2)) =
        ∑ x ∈ Finset.range m, q * q ^ x := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [exp_neg_nat_succ_mul_half, pow_succ']
    _ ≤ ∑ x ∈ Finset.range m, q * (1 / 2 : ℝ) ^ x := by
      apply Finset.sum_le_sum
      intro x hx
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hq0 hhalf x) hq0
    _ = q * ∑ x ∈ Finset.range m, (1 / 2 : ℝ) ^ x := by
      rw [Finset.mul_sum]
    _ ≤ q * 2 :=
      mul_le_mul_of_nonneg_left (sum_geometric_two_le m) hq0
    _ = 2 * Real.exp (-(y / 2)) := by simp [q, mul_comm]

/-- The dependent finite index type for all pairs `(i,x)` with
`1 ≤ x ≤ cutoff i`.  The `Fin` coordinate stores `x-1`. -/
abbrev PRSBadIndex (L : ℕ) (cutoff : Fin L → ℕ) :=
  Σ i : Fin L, Fin (cutoff i)

/-! ## Coordinate-demand specialization -/

/-- The union of all prescribed-edge witnesses attached to the `x`-element
candidate vertex sets. -/
def prsDemandUnion
    {U C V : Type*} [Fintype U] [Fintype C]
    (allowed : C → Finset V) (x : ℕ)
    (family : Finset U → Finset (CoordinateDemand C V)) :
    Finset (FiniteChoiceOutcome C V) := by
  classical
  exact
  ((Finset.univ : Finset U).powersetCard x).biUnion fun S ↦
    (family S).biUnion (CoordinateDemand.outcomes allowed)

/-! ## The shifted PRS layers -/

/-- At union-bound index `j`, candidate sets may have sizes from one through
`1000 * b_(j+1)`.  The denominator in the prescribed-edge estimate is the
preceding layer size `b_j`. -/
def prsBadCutoff (n : ℕ) (j : Fin (prsLayerCount n - 1)) : ℕ :=
  1000 * prsLayerSize n ((j : ℕ) + 1)

end

end Erdos182

end

/-! ### Upstream module `ErdosProblems/Erdos182/Factor.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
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
# Regular factors of finite bipartite graphs

This file proves the factor lemma used in the lower-bound argument for
Erdős Problem 182: if a finite bipartite graph is `q`-regular, then it has
a spanning `r`-regular subgraph for every `r ≤ q`.

The proof is the standard one.  An incidence double count verifies Hall's
condition for every positive regular graph.  In the bipartite case Hall gives
a perfect matching; deleting it lowers every degree by one.  Induction then
extracts the required factor.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos182/LowerBridge.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Boris Alexeev, Codex
-/

/-!
# The counting/graph bridge for the layered lower construction

This file identifies a choice in the finite product space of
`LowerCounting` with the dependent choice used to define `layeredGraph`.
It also encodes possible graph edges as coordinate demands.  Thus the
abstract cylinder count becomes the concrete binomial estimate used in the
Pyber--Rödl--Szemerédi union bound.
-/

namespace Erdos182

noncomputable section

/-! ## The canonical product space -/

/-! ## Possible edges and their cylinders -/

/-! ## Passing regular factors back to the ambient graph -/

end

end Erdos182

end

/-! ### Upstream module `ErdosProblems/Erdos182/Asymptotics.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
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
# Erdős Problem 182: asymptotic bookkeeping

This file separates the analytic bookkeeping from the finite graph theory.
`logLog2` is the literal twice-iterated base-two logarithm used in the
quantitative graph theorems.  We prove that it is eventually positive and is
Theta-equivalent to the corresponding natural-log expression.  The remaining
lemmas package two-sided edge estimates as a `Theta` statement and as the
precise normalized-log meaning of `n^(1+o(1))`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos182/LowerPackaging.lean` -/

/-! ### Upstream module `ErdosProblems/Erdos182/Lower.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Boris Alexeev, Codex
-/

/-!
# The Pyber--Rödl--Szemerédi lower construction

This file assembles the exact finite layered construction, its simultaneous
bad-event count, and isolated-vertex padding.  The resulting graph has exactly
`n` vertices, has order `n log log n` edges, and contains no regular subgraph
of any degree at least three.
-/

namespace Erdos182

noncomputable section

/-- The sizes of the base layer and the `C-1` random later layers. -/
def prsShiftedLayerSizes (n : ℕ) :
    Option (Fin (prsLayerCount n - 1)) → ℕ
  | none => prsLayerSize n 0
  | some j => prsLayerSize n ((j : ℕ) + 1)

/-- The canonical inclusion of the dependent sum of later layers into all
layered vertices. -/
def laterVertexEmbedding {L : ℕ} (b : Option (Fin L) → ℕ) :
    (Σ j : Fin L, Fin (b (some j))) ↪ LayerVertex b where
  toFun x := ⟨some x.1, x.2⟩
  inj' := by
    rintro ⟨j, v⟩ ⟨k, w⟩ h
    cases h
    rfl

@[simp] lemma prsShiftedLayerSizes_some (n : ℕ)
    (j : Fin (prsLayerCount n - 1)) :
    prsShiftedLayerSizes n (some j) = prsLayerSize n ((j : ℕ) + 1) := rfl

lemma card_layerStrictTail_eq_sum {L : ℕ} (b : Option (Fin L) → ℕ)
    (i : Fin L) :
    (layerStrictTail b i).card = ∑ j : Fin L with i < j, b (some j) := by
  classical
  let source : Finset (Σ j : Fin L, Fin (b (some j))) :=
    (Finset.univ.filter fun j : Fin L ↦ i < j).sigma fun _ ↦ Finset.univ
  have heq : layerStrictTail b i =
      source.map (laterVertexEmbedding b) := by
    ext v
    rcases v with ⟨_ | j, v⟩
    · constructor
      · simp [layerStrictTail]
      · intro h
        obtain ⟨x, _hx, hx⟩ := Finset.mem_map.mp h
        have := congrArg Sigma.fst hx
        simp [laterVertexEmbedding] at this
    · constructor
      · intro h
        have hij : i < j := by simpa [layerStrictTail] using h
        apply Finset.mem_map.mpr
        exact ⟨⟨j, v⟩, by simp [source, hij], rfl⟩
      · intro h
        obtain ⟨⟨k, w⟩, hk, heq⟩ := Finset.mem_map.mp h
        have hkj : k = j := Option.some.inj (congrArg Sigma.fst heq)
        subst k
        simpa [layerStrictTail] using (by simpa [source] using hk : i < j)
  rw [heq, Finset.card_map, Finset.card_sigma]
  simp

lemma card_prsLayerStrictTail (n : ℕ) (hcount : 2 ≤ prsLayerCount n)
    (i : Fin (prsLayerCount n - 1)) :
    (layerStrictTail (prsShiftedLayerSizes n) i).card =
      ∑ j ∈ Finset.Ico (i.val + 2) (prsLayerCount n), prsLayerSize n j := by
  rw [card_layerStrictTail_eq_sum]
  rw [Finset.sum_filter]
  simp only [prsShiftedLayerSizes_some]
  have hfin :
      (∑ a : Fin (prsLayerCount n - 1),
          if i < a then prsLayerSize n (a.val + 1) else 0) =
        ∑ a : Fin (prsLayerCount n - 1),
          if i.val < a.val then prsLayerSize n (a.val + 1) else 0 := by
    apply Finset.sum_congr rfl
    intro a _ha
    rfl
  rw [hfin]
  rw [Fin.sum_univ_eq_sum_range
    (fun j ↦ if i.val < j then prsLayerSize n (j + 1) else 0)
    (prsLayerCount n - 1)]
  rw [← Finset.sum_filter]
  have hfilter :
      (Finset.range (prsLayerCount n - 1)).filter (fun j ↦ i.val < j) =
        Finset.Ico (i.val + 1) (prsLayerCount n - 1) := by
    ext j
    simp
    omega
  rw [hfilter, Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
  have hlen : prsLayerCount n - 1 - (i.val + 1) =
      prsLayerCount n - (i.val + 2) := by omega
  rw [hlen]
  apply Finset.sum_congr rfl
  intro j _hj
  congr 1
  omega

lemma prsLayerSize_antitone_below {n a z : ℕ}
    (hstep : ∀ i, i + 1 < prsLayerCount n →
      prsLayerSize n (i + 1) ≤ prsLayerSize n i)
    (haz : a ≤ z) (hz : z < prsLayerCount n) :
    prsLayerSize n z ≤ prsLayerSize n a := by
  induction z, haz using Nat.le_induction with
  | base => exact le_rfl
  | succ z haz ih =>
      exact (hstep z (by omega)).trans (ih (by omega))

/-- Choose the last scale whose layer is still at least `s/1000`.  The
geometric tail estimate then makes every strictly later layer negligible. -/
lemma exists_layerScale_of_tail
    {L : ℕ} (b : Option (Fin L) → ℕ) (hL : 0 < L) (s : ℕ) (hs : 0 < s)
    (hstart : s ≤ 1000 * b (some ⟨0, hL⟩))
    (htail : ∀ (i : Fin L) (hi : i.val + 1 < L),
      (layerStrictTail b i).card ≤
        2 * b (some ⟨i.val + 1, hi⟩)) :
    ∃ i : Fin L,
      s ≤ 1000 * b (some i) ∧ 500 * (layerStrictTail b i).card < s := by
  classical
  let P : ℕ → Prop := fun t ↦ ∃ ht : t < L,
    s ≤ 1000 * b (some ⟨t, ht⟩)
  let m := Nat.findGreatest P (L - 1)
  have hmle : m ≤ L - 1 := Nat.findGreatest_le _
  have hmL : m < L := by omega
  have hPm : P m := by
    apply Nat.findGreatest_spec (P := P) (Nat.zero_le _)
    exact ⟨hL, hstart⟩
  obtain ⟨_hmL', hmbound⟩ := hPm
  let i : Fin L := ⟨m, hmL⟩
  refine ⟨i, ?_, ?_⟩
  · exact hmbound
  · by_cases hnext : m + 1 < L
    · have hnot : ¬P (m + 1) := by
        intro hPnext
        have hle : m + 1 ≤ m := by
          apply Nat.le_findGreatest (P := P)
          · omega
          · exact hPnext
        omega
      have hsnext : 1000 * b (some ⟨m + 1, hnext⟩) < s := by
        by_contra hnlt
        apply hnot
        exact ⟨hnext, Nat.le_of_not_gt hnlt⟩
      have ht := htail i (by simpa [i] using hnext)
      have ht' : (layerStrictTail b i).card ≤
          2 * b (some ⟨m + 1, hnext⟩) := by
        simpa [i] using ht
      change 500 * (layerStrictTail b i).card < s
      omega
    · have hiLast : i.val = L - 1 := by
        dsimp [i]
        omega
      have htailEmpty : layerStrictTail b i = ∅ := by
        ext v
        constructor
        · intro hv
          have hv' : ∃ j : Fin L, v.1 = some j ∧ i < j := by
            simpa [layerStrictTail] using hv
          obtain ⟨j, _hj, hij⟩ := hv'
          have hjle : j.val ≤ L - 1 := by omega
          have hij' : i.val < j.val := hij
          omega
        · simp
      simp [htailEmpty, hs]

end

end Erdos182

end

/-! ### Upstream module `ErdosProblems/Erdos641/Construction.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# The Janzer--Steiner--Sudakov layered graph

This file defines the finite product probability space used for Erdős Problem
641.  A coordinate consists of a source vertex and a strictly later layer;
its value is one uniformly available target in that later layer.
-/

open _root_.Finset Fintype _root_.Filter
section

open Erdos182

noncomputable section

/-- Vertices in all active JSS layers. -/
abbrev JSSVertex (n : ℕ) :=
  Σ i : Fin (prsLayerCount n), Fin (prsLayerSize n i)

/-- One independent random coordinate: a source vertex and a strictly later
target layer. -/
@[ext]
structure JSSCoordinate (n : ℕ) where
  source : JSSVertex n
  targetLayer : Fin (prsLayerCount n)
  isLt : source.1 < targetLayer
deriving DecidableEq, Fintype

/-- The canonical embedding of one layer into all vertices. -/
def jssLayerEmbedding (n : ℕ) (i : Fin (prsLayerCount n)) :
    Fin (prsLayerSize n i) ↪ JSSVertex n where
  toFun v := ⟨i, v⟩
  inj' := by
    intro v w h
    exact Fin.ext (congrArg (fun z : JSSVertex n ↦ z.2.val) h)

/-- The vertices in one layer. -/
def jssLayer (n : ℕ) (i : Fin (prsLayerCount n)) : Finset (JSSVertex n) :=
  Finset.univ.map (jssLayerEmbedding n i)

@[simp] lemma card_jssLayer (n : ℕ) (i : Fin (prsLayerCount n)) :
    (jssLayer n i).card = prsLayerSize n i := by
  simp [jssLayer]

@[simp] lemma mem_jssLayer_iff {n : ℕ} {i : Fin (prsLayerCount n)}
    {v : JSSVertex n} :
    v ∈ jssLayer n i ↔ v.1 = i := by
  classical
  constructor
  · intro hv
    obtain ⟨w, _hw, hwv⟩ := Finset.mem_map.mp hv
    exact (congrArg Sigma.fst hwv).symm
  · intro hvi
    subst i
    exact Finset.mem_map.mpr ⟨v.2, Finset.mem_univ _, rfl⟩

/-- The allowed target set of a coordinate. -/
def jssAllowed {n : ℕ} (c : JSSCoordinate n) : Finset (JSSVertex n) :=
  jssLayer n c.targetLayer

@[simp] lemma card_jssAllowed {n : ℕ} (c : JSSCoordinate n) :
    (jssAllowed c).card = prsLayerSize n c.targetLayer := by
  simp [jssAllowed]

/-- An outcome chooses one target at every coordinate. -/
abbrev JSSOutcome (n : ℕ) :=
  FiniteChoiceOutcome (JSSCoordinate n) (JSSVertex n)

/-- The finite sample space of admissible outcomes. -/
def jssOutcomeSpace (n : ℕ) : Finset (JSSOutcome n) :=
  finiteChoiceSpace jssAllowed

@[simp] lemma mem_jssOutcomeSpace {n : ℕ} {ω : JSSOutcome n} :
    ω ∈ jssOutcomeSpace n ↔
      ∀ c, ω c (Finset.mem_univ c) ∈ jssAllowed c := by
  simp [jssOutcomeSpace]

lemma exists_jssTargetIndex {n : ℕ} {ω : JSSOutcome n}
    (hω : ω ∈ jssOutcomeSpace n) (c : JSSCoordinate n) :
    ∃ x : Fin (prsLayerSize n c.targetLayer),
      (⟨c.targetLayer, x⟩ : JSSVertex n) = ω c (Finset.mem_univ c) := by
  have ht := (mem_jssLayer_iff.mp ((mem_jssOutcomeSpace.mp hω) c))
  generalize hy : ω c (Finset.mem_univ c) = y at ht ⊢
  rcases y with ⟨i, x⟩
  dsimp only at ht
  subst i
  exact ⟨x, rfl⟩

/-- The target index selected by an admissible outcome. -/
def jssTargetIndex {n : ℕ} (ω : JSSOutcome n)
    (hω : ω ∈ jssOutcomeSpace n) (c : JSSCoordinate n) :
    Fin (prsLayerSize n c.targetLayer) :=
  Classical.choose (exists_jssTargetIndex hω c)

@[simp] lemma jssTargetIndex_spec {n : ℕ} (ω : JSSOutcome n)
    (hω : ω ∈ jssOutcomeSpace n) (c : JSSCoordinate n) :
    (⟨c.targetLayer, jssTargetIndex ω hω c⟩ : JSSVertex n) =
      ω c (Finset.mem_univ c) :=
  Classical.choose_spec (exists_jssTargetIndex hω c)

/-- The chosen target vertex. -/
def jssTarget {n : ℕ} (ω : JSSOutcome n)
    (hω : ω ∈ jssOutcomeSpace n) (c : JSSCoordinate n) : JSSVertex n :=
  ⟨c.targetLayer, jssTargetIndex ω hω c⟩

@[simp] lemma jssTarget_eq_outcome {n : ℕ} (ω : JSSOutcome n)
    (hω : ω ∈ jssOutcomeSpace n) (c : JSSCoordinate n) :
    jssTarget ω hω c = ω c (Finset.mem_univ c) :=
  jssTargetIndex_spec ω hω c

/-- The random layered graph attached to an admissible outcome. -/
def jssGraph {n : ℕ} (ω : JSSOutcome n)
    (hω : ω ∈ jssOutcomeSpace n) : SimpleGraph (JSSVertex n) where
  Adj a b :=
    (∃ c : JSSCoordinate n, c.source = a ∧ jssTarget ω hω c = b) ∨
    (∃ c : JSSCoordinate n, c.source = b ∧ jssTarget ω hω c = a)
  symm := ⟨by
    intro a b hab
    exact hab.elim Or.inr Or.inl⟩
  loopless := ⟨by
    intro a haa
    rcases haa with ⟨c, hca, hta⟩ | ⟨c, hca, hta⟩
    · have hfirst : c.source.1 = c.targetLayer := by
        calc
          c.source.1 = a.1 := congrArg Sigma.fst hca
          _ = (jssTarget ω hω c).1 := congrArg Sigma.fst hta.symm
          _ = c.targetLayer := rfl
      exact (ne_of_lt c.isLt) hfirst
    · have hfirst : c.source.1 = c.targetLayer := by
        calc
          c.source.1 = a.1 := congrArg Sigma.fst hca
          _ = (jssTarget ω hω c).1 := congrArg Sigma.fst hta.symm
          _ = c.targetLayer := rfl
      exact (ne_of_lt c.isLt) hfirst⟩

lemma jssGraph_adj_source_target {n : ℕ} (ω : JSSOutcome n)
    (hω : ω ∈ jssOutcomeSpace n) (c : JSSCoordinate n) :
    (jssGraph ω hω).Adj c.source (jssTarget ω hω c) := by
  exact Or.inl ⟨c, rfl, rfl⟩

/-- Every edge points from a strictly earlier layer to a later one, in one
of its two orientations. -/
lemma layer_lt_or_gt_of_jssGraph_adj {n : ℕ} {ω : JSSOutcome n}
    {hω : ω ∈ jssOutcomeSpace n} {a b : JSSVertex n}
    (hab : (jssGraph ω hω).Adj a b) : a.1 < b.1 ∨ b.1 < a.1 := by
  rcases hab with ⟨c, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  · exact Or.inl c.isLt
  · exact Or.inr c.isLt

/-- A source has at most one neighbor in any fixed later layer. -/
lemma unique_neighbor_in_later_layer {n : ℕ} {ω : JSSOutcome n}
    {hω : ω ∈ jssOutcomeSpace n} {u v w : JSSVertex n}
    (huv : (jssGraph ω hω).Adj u v) (huw : (jssGraph ω hω).Adj u w)
    (huvLayer : u.1 < v.1) (huwLayer : u.1 < w.1) (hvw : v.1 = w.1) :
    v = w := by
  rcases huv with ⟨c, hcu, hcv⟩ | ⟨c, hcv, hcu⟩
  · rcases huw with ⟨d, hdu, hdw⟩ | ⟨d, hdw, hdu⟩
    · have hcsrc : c.source = d.source := hcu.trans hdu.symm
      have hctgt : c.targetLayer = d.targetLayer := by
        calc
          c.targetLayer = v.1 := congrArg Sigma.fst hcv
          _ = w.1 := hvw
          _ = d.targetLayer := (congrArg Sigma.fst hdw).symm
      have hcd : c = d := JSSCoordinate.ext hcsrc hctgt
      subst d
      exact hcv.symm.trans hdw
    · have : w.1 < u.1 := by
        calc
          w.1 = d.source.1 := congrArg Sigma.fst hdw.symm
          _ < (jssTarget ω hω d).1 := d.isLt
          _ = u.1 := congrArg Sigma.fst hdu
      exact ((not_lt_of_ge (Nat.le_of_lt huwLayer)) this).elim
  · have : v.1 < u.1 := by
      calc
        v.1 = c.source.1 := congrArg Sigma.fst hcv.symm
        _ < (jssTarget ω hω c).1 := c.isLt
        _ = u.1 := congrArg Sigma.fst hcu
    exact ((not_lt_of_ge (Nat.le_of_lt huvLayer)) this).elim

/-- The vertex type has the expected cardinality. -/
lemma card_JSSVertex (n : ℕ) :
    Fintype.card (JSSVertex n) =
      ∑ i ∈ Finset.range (prsLayerCount n), prsLayerSize n i := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun i ↦ prsLayerSize n i) (prsLayerCount n)

/-- Eventually the construction uses at most `n` vertices. -/
lemma eventually_card_JSSVertex_le :
    ∀ᶠ n : ℕ in atTop, Fintype.card (JSSVertex n) ≤ n := by
  filter_upwards [eventually_prsLayer_sum_le] with n hn
  rw [card_JSSVertex]
  exact hn

end

end

end

/-! ### Upstream module `ErdosProblems/Erdos641/RegularFree.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Excluding 4-regular subgraphs from the JSS construction

The first half of the probabilistic argument counts dense vertex sets in
strict layer prefixes.  It reuses the generic coordinate-cylinder and PRS
analytic estimates from `Erdos182`.
-/

section

open Erdos182

noncomputable section

section
open Classical

/-- A proposed edge, consisting of a coordinate and one possible value of
that coordinate. -/
@[ext]
structure JSSDemand (n : ℕ) where
  coord : JSSCoordinate n
  targetIndex : Fin (prsLayerSize n coord.targetLayer)
deriving DecidableEq, Fintype

/-- The target vertex of a proposed edge. -/
def jssDemandTarget {n : ℕ} (d : JSSDemand n) : JSSVertex n :=
  ⟨d.coord.targetLayer, d.targetIndex⟩

/-- The unordered edge represented by a demand. -/
def jssDemandEdge {n : ℕ} (d : JSSDemand n) : Sym2 (JSSVertex n) :=
  s(d.coord.source, jssDemandTarget d)

lemma jssDemandEdge_injective {n : ℕ} :
    Function.Injective (jssDemandEdge (n := n)) := by
  rintro ⟨dc, di⟩ ⟨ec, ei⟩ h
  rw [jssDemandEdge, jssDemandEdge, Sym2.eq_iff] at h
  rcases h with h | h
  · have hsrc : dc.source = ec.source := h.1
    have htgtLayer : dc.targetLayer = ec.targetLayer :=
      congrArg Sigma.fst h.2
    have hcoord : dc = ec := JSSCoordinate.ext hsrc htgtLayer
    subst ec
    have hindex : di = ei := by
      apply Fin.ext
      exact congrArg (fun z : JSSVertex n ↦ z.2.val) h.2
    subst ei
    rfl
  · have hdlt : dc.source.1 < dc.targetLayer := dc.isLt
    have helt : ec.source.1 < ec.targetLayer := ec.isLt
    have h1 : dc.source.1 = ec.targetLayer :=
      congrArg Sigma.fst h.1
    have h2 : dc.targetLayer = ec.source.1 :=
      congrArg Sigma.fst h.2
    have : dc.source.1 < dc.source.1 := by
      calc
        dc.source.1 < dc.targetLayer := hdlt
        _ = ec.source.1 := h2
        _ < ec.targetLayer := helt
        _ = dc.source.1 := h1.symm
    exact (lt_irrefl _ this).elim

lemma jssDemandEdge_mem_graph_iff {n : ℕ} (ω : JSSOutcome n)
    (hω : ω ∈ jssOutcomeSpace n) (d : JSSDemand n) :
    jssDemandEdge d ∈ (jssGraph ω hω).edgeFinset ↔
      ω d.coord (Finset.mem_univ _) = jssDemandTarget d := by
  classical
  rw [SimpleGraph.mem_edgeFinset]
  constructor
  · intro hd
    change (jssGraph ω hω).Adj d.coord.source (jssDemandTarget d) at hd
    rcases hd with ⟨c, hcs, hct⟩ | ⟨c, hct, hcs⟩
    · have hcsrc : c.source = d.coord.source := hcs
      have hclayer : c.targetLayer = d.coord.targetLayer := by
        have h := congrArg Sigma.fst hct
        change c.targetLayer = d.coord.targetLayer at h
        exact h
      have hc : c = d.coord := JSSCoordinate.ext hcsrc hclayer
      subst c
      rw [← jssTarget_eq_outcome ω hω]
      exact hct
    · have hcsource : c.source.1 = d.coord.targetLayer := by
        have h := congrArg Sigma.fst hct
        change c.source.1 = d.coord.targetLayer at h
        exact h
      have hctarget : c.targetLayer = d.coord.source.1 := by
        have h := congrArg Sigma.fst hcs
        change c.targetLayer = d.coord.source.1 at h
        exact h
      have hreverse : d.coord.targetLayer < d.coord.source.1 := by
        calc
          d.coord.targetLayer = c.source.1 := hcsource.symm
          _ < c.targetLayer := c.isLt
          _ = d.coord.source.1 := hctarget
      exact ((not_lt_of_ge (Nat.le_of_lt d.coord.isLt)) hreverse).elim
  · intro h
    change (jssGraph ω hω).Adj d.coord.source (jssDemandTarget d)
    have ht : jssTarget ω hω d.coord = jssDemandTarget d :=
      (jssTarget_eq_outcome ω hω d.coord).trans h
    exact Or.inl ⟨d.coord, rfl, ht⟩

/-- Potential edges with both endpoints in `S`. -/
def candidateJSSDemands {n : ℕ} (S : Finset (JSSVertex n)) :
    Finset (JSSDemand n) :=
  Finset.univ.filter fun d ↦
    d.coord.source ∈ S ∧ jssDemandTarget d ∈ S

@[simp] lemma mem_candidateJSSDemands {n : ℕ} {S : Finset (JSSVertex n)}
    {d : JSSDemand n} :
    d ∈ candidateJSSDemands S ↔
      d.coord.source ∈ S ∧ jssDemandTarget d ∈ S := by
  simp [candidateJSSDemands]

/-- A set of edge demands is compatible if no coordinate is assigned two
different targets. -/
def CompatibleJSSDemands {n : ℕ} (R : Finset (JSSDemand n)) : Prop :=
  Set.InjOn JSSDemand.coord (↑R : Set (JSSDemand n))

/-- Convert compatible proposed edges into a coordinate cylinder. -/
def coordinateDemandOfJSSDemands {n : ℕ} (default : JSSOutcome n)
    (R : Finset (JSSDemand n)) :
    CoordinateDemand (JSSCoordinate n) (JSSVertex n) where
  coords := R.image JSSDemand.coord
  value c := if h : ∃ d ∈ R, d.coord = c then
      jssDemandTarget (Classical.choose h)
    else default c (Finset.mem_univ c)

/-- Candidate demands actually selected by `ω`. -/
def realizedCandidateJSSDemands {n : ℕ} (ω : JSSOutcome n)
    (S : Finset (JSSVertex n)) : Finset (JSSDemand n) :=
  (candidateJSSDemands S).filter fun d ↦
    ω d.coord (Finset.mem_univ _) = jssDemandTarget d

@[simp] lemma mem_realizedCandidateJSSDemands {n : ℕ} {ω : JSSOutcome n}
    {S : Finset (JSSVertex n)} {d : JSSDemand n} :
    d ∈ realizedCandidateJSSDemands ω S ↔
      d ∈ candidateJSSDemands S ∧
        ω d.coord (Finset.mem_univ _) = jssDemandTarget d := by
  simp [realizedCandidateJSSDemands]

lemma compatible_of_subset_realizedJSSDemands {n : ℕ} {ω : JSSOutcome n}
    {S : Finset (JSSVertex n)} {R : Finset (JSSDemand n)}
    (hR : R ⊆ realizedCandidateJSSDemands ω S) :
    CompatibleJSSDemands R := by
  intro d hd e he hcoord
  have hd' := (mem_realizedCandidateJSSDemands.mp (hR hd)).2
  have he' := (mem_realizedCandidateJSSDemands.mp (hR he)).2
  rcases d with ⟨dc, di⟩
  rcases e with ⟨ec, ei⟩
  dsimp only at hcoord ⊢
  subst ec
  have ht : jssDemandTarget (⟨dc, di⟩ : JSSDemand n) =
      jssDemandTarget ⟨dc, ei⟩ := hd'.symm.trans he'
  have hi : di = ei := by
    apply Fin.ext
    exact congrArg (fun z : JSSVertex n ↦ z.2.val) ht
  subst ei
  rfl

lemma mem_coordinateDemand_outcomes_of_subset_realizedJSS
    {n : ℕ} (ω default : JSSOutcome n) (hω : ω ∈ jssOutcomeSpace n)
    {S : Finset (JSSVertex n)} {R : Finset (JSSDemand n)}
    (hR : R ⊆ realizedCandidateJSSDemands ω S) :
    ω ∈ (coordinateDemandOfJSSDemands default R).outcomes jssAllowed := by
  classical
  rw [CoordinateDemand.outcomes, mem_fixedChoiceSpace]
  constructor
  · intro c hc
    obtain ⟨d, hdR, hdc⟩ := Finset.mem_image.mp hc
    have hex : ∃ e ∈ R, e.coord = c := ⟨d, hdR, hdc⟩
    change ω c (Finset.mem_univ _) =
      (if h : ∃ e ∈ R, e.coord = c then
        jssDemandTarget (Classical.choose h) else default c (Finset.mem_univ _))
    rw [dif_pos hex]
    have heSpec := Classical.choose_spec hex
    have hcomp := compatible_of_subset_realizedJSSDemands hR
    have hed : Classical.choose hex = d :=
      hcomp heSpec.1 hdR (heSpec.2.trans hdc.symm)
    rw [hed, ← hdc]
    exact (mem_realizedCandidateJSSDemands.mp (hR hdR)).2
  · intro c _hc
    exact (mem_jssOutcomeSpace.mp hω) c

/-- Ambient edges of `G` internal to `S`. -/
def internalJSSEdges {n : ℕ} (G : SimpleGraph (JSSVertex n))
    (S : Finset (JSSVertex n)) : Finset (Sym2 (JSSVertex n)) :=
  G.edgeFinset.filter fun e ↦ e.toFinset ⊆ S

lemma card_internalJSSEdges {n : ℕ} (G : SimpleGraph (JSSVertex n))
    (S : Finset (JSSVertex n)) :
    (internalJSSEdges G S).card =
      (G.induce (S : Set (JSSVertex n))).edgeFinset.card := by
  classical
  simpa [internalJSSEdges] using G.card_filter_edgeFinset_toFinset_subset S

lemma image_realizedCandidateJSSDemands {n : ℕ} (ω : JSSOutcome n)
    (hω : ω ∈ jssOutcomeSpace n) (S : Finset (JSSVertex n)) :
    (realizedCandidateJSSDemands ω S).image jssDemandEdge =
      internalJSSEdges (jssGraph ω hω) S := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hdS, hdreal⟩ := mem_realizedCandidateJSSDemands.mp hd
    apply Finset.mem_filter.mpr
    constructor
    · rw [jssDemandEdge_mem_graph_iff]
      exact hdreal
    · intro z hz
      have hz' : z = d.coord.source ∨ z = jssDemandTarget d := by
        simpa [jssDemandEdge, Sym2.mem_toFinset] using hz
      rcases hz' with rfl | rfl
      · exact (mem_candidateJSSDemands.mp hdS).1
      · exact (mem_candidateJSSDemands.mp hdS).2
  · intro he
    obtain ⟨heG, heS⟩ := Finset.mem_filter.mp he
    rw [SimpleGraph.mem_edgeFinset] at heG
    refine Sym2.inductionOn e (fun a b heG heS ↦ ?_) heG heS
    change (jssGraph ω hω).Adj a b at heG
    rcases heG with ⟨c, hcs, hct⟩ | ⟨c, hct, hcs⟩
    · let d : JSSDemand n := ⟨c, jssTargetIndex ω hω c⟩
      apply Finset.mem_image.mpr
      refine ⟨d, ?_, ?_⟩
      · rw [mem_realizedCandidateJSSDemands]
        constructor
        · rw [mem_candidateJSSDemands]
          constructor
          · apply heS
            change c.source ∈ s(a, b).toFinset
            rw [hcs]
            simp
          · apply heS
            change jssTarget ω hω c ∈ s(a, b).toFinset
            rw [hct]
            simp
        · simp [d, jssDemandTarget]
      · change s(c.source, jssTarget ω hω c) = s(a, b)
        rw [hcs, hct]
    · let d : JSSDemand n := ⟨c, jssTargetIndex ω hω c⟩
      apply Finset.mem_image.mpr
      refine ⟨d, ?_, ?_⟩
      · rw [mem_realizedCandidateJSSDemands]
        constructor
        · rw [mem_candidateJSSDemands]
          constructor
          · apply heS
            change c.source ∈ s(a, b).toFinset
            rw [hct]
            simp
          · apply heS
            change jssTarget ω hω c ∈ s(a, b).toFinset
            rw [hcs]
            simp
        · simp [d, jssDemandTarget]
      · change s(c.source, jssTarget ω hω c) = s(a, b)
        rw [hct, hcs]
        exact Sym2.eq_swap

lemma card_realizedCandidateJSSDemands {n : ℕ} (ω : JSSOutcome n)
    (hω : ω ∈ jssOutcomeSpace n) (S : Finset (JSSVertex n)) :
    (realizedCandidateJSSDemands ω S).card =
      ((jssGraph ω hω).induce (S : Set (JSSVertex n))).edgeFinset.card := by
  classical
  rw [← card_internalJSSEdges, ← image_realizedCandidateJSSDemands ω hω S,
    Finset.card_image_of_injective _ jssDemandEdge_injective]

/-- All compatible `r`-edge prescriptions supported on `S`. -/
def candidateJSSCoordinateDemands {n : ℕ} (default : JSSOutcome n)
    (S : Finset (JSSVertex n)) (r : ℕ) :
    Finset (CoordinateDemand (JSSCoordinate n) (JSSVertex n)) :=
  (((candidateJSSDemands S).powersetCard r).filter CompatibleJSSDemands).image
    (coordinateDemandOfJSSDemands default)

/-- Vertices in layers strictly before `i`. -/
def jssPrefix (n : ℕ) (i : Fin (prsLayerCount n)) : Finset (JSSVertex n) :=
  Finset.univ.filter fun v ↦ v.1 < i

@[simp] lemma mem_jssPrefix {n : ℕ} {i : Fin (prsLayerCount n)}
    {v : JSSVertex n} : v ∈ jssPrefix n i ↔ v.1 < i := by
  simp [jssPrefix]

/-- Empty outside the prefix; this supplies the target-size denominator. -/
def prefixJSSCoordinateDemands {n : ℕ} (default : JSSOutcome n)
    (i : Fin (prsLayerCount n)) (r : ℕ) (S : Finset (JSSVertex n)) :
    Finset (CoordinateDemand (JSSCoordinate n) (JSSVertex n)) :=
  if S ⊆ jssPrefix n i then candidateJSSCoordinateDemands default S r else ∅

/-- A potential edge internal to `S`, as an edge of the complete graph on
the subtype `S`. -/
def candidateJSSDemandEdgeIn {n : ℕ} (S : Finset (JSSVertex n))
    (d : {d : JSSDemand n // d ∈ candidateJSSDemands S}) :
    (⊤ : SimpleGraph (S : Set (JSSVertex n))).edgeFinset := by
  let u : (S : Set (JSSVertex n)) :=
    ⟨d.1.coord.source, (mem_candidateJSSDemands.mp d.2).1⟩
  let v : (S : Set (JSSVertex n)) :=
    ⟨jssDemandTarget d.1, (mem_candidateJSSDemands.mp d.2).2⟩
  refine ⟨s(u, v), ?_⟩
  simp only [SimpleGraph.mem_edgeFinset]
  intro huv
  have hbad := congrArg (fun z : (S : Set (JSSVertex n)) ↦ z.1.1) huv
  exact (ne_of_lt d.1.coord.isLt) (by simpa [u, v, jssDemandTarget] using hbad)

lemma candidateJSSDemandEdgeIn_injective {n : ℕ}
    (S : Finset (JSSVertex n)) :
    Function.Injective (candidateJSSDemandEdgeIn S) := by
  intro d e hde
  apply Subtype.ext
  apply jssDemandEdge_injective
  have h := congrArg (fun z :
      (⊤ : SimpleGraph (S : Set (JSSVertex n))).edgeFinset ↦
        Sym2.map (Function.Embedding.subtype (fun x ↦ x ∈ S)) z.1) hde
  simpa [candidateJSSDemandEdgeIn, jssDemandEdge] using h

lemma card_candidateJSSDemands_le_choose {n : ℕ}
    (S : Finset (JSSVertex n)) :
    (candidateJSSDemands S).card ≤ S.card.choose 2 := by
  classical
  have hinj := Fintype.card_le_of_injective (candidateJSSDemandEdgeIn S)
    (candidateJSSDemandEdgeIn_injective S)
  calc
    (candidateJSSDemands S).card =
        Fintype.card {d // d ∈ candidateJSSDemands S} :=
      (Fintype.card_coe _).symm
    _ ≤ Fintype.card
        ((⊤ : SimpleGraph (S : Set (JSSVertex n))).edgeFinset) := hinj
    _ = ((⊤ : SimpleGraph (S : Set (JSSVertex n))).edgeFinset).card :=
      Fintype.card_coe _
    _ ≤ (Fintype.card (S : Set (JSSVertex n))).choose 2 :=
      SimpleGraph.card_edgeFinset_le_card_choose_two
    _ = S.card.choose 2 := by simp

lemma card_candidateJSSCoordinateDemands_le_choose {n : ℕ}
    (default : JSSOutcome n) (S : Finset (JSSVertex n)) (r : ℕ) :
    (candidateJSSCoordinateDemands default S r).card ≤
      (S.card.choose 2).choose r := by
  classical
  calc
    (candidateJSSCoordinateDemands default S r).card ≤
        (((candidateJSSDemands S).powersetCard r).filter
          CompatibleJSSDemands).card := Finset.card_image_le
    _ ≤ ((candidateJSSDemands S).powersetCard r).card := Finset.card_filter_le _ _
    _ = (candidateJSSDemands S).card.choose r := Finset.card_powersetCard _ _
    _ ≤ (S.card.choose 2).choose r :=
      Nat.choose_le_choose r (card_candidateJSSDemands_le_choose S)

lemma coords_card_of_mem_candidateJSSCoordinateDemands {n : ℕ}
    (default : JSSOutcome n) (S : Finset (JSSVertex n)) (r : ℕ)
    {d : CoordinateDemand (JSSCoordinate n) (JSSVertex n)}
    (hd : d ∈ candidateJSSCoordinateDemands default S r) :
    d.coords.card = r := by
  classical
  obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨hRpowerset, hRcompatible⟩ := Finset.mem_filter.mp hR
  rw [coordinateDemandOfJSSDemands]
  have himage : (R.image JSSDemand.coord).card = R.card :=
    Finset.card_image_iff.mpr hRcompatible
  rw [himage]
  exact (Finset.mem_powersetCard.mp hRpowerset).2

lemma coords_card_of_mem_prefixJSSCoordinateDemands {n : ℕ}
    (default : JSSOutcome n) (i : Fin (prsLayerCount n))
    (S : Finset (JSSVertex n)) (r : ℕ)
    {d : CoordinateDemand (JSSCoordinate n) (JSSVertex n)}
    (hd : d ∈ prefixJSSCoordinateDemands default i r S) :
    d.coords.card = r := by
  classical
  by_cases hS : S ⊆ jssPrefix n i
  · exact coords_card_of_mem_candidateJSSCoordinateDemands default S r
      (by simpa [prefixJSSCoordinateDemands, hS] using hd)
  · simp [prefixJSSCoordinateDemands, hS] at hd

/-- Every target layer in a prefix demand has size at least the last layer
of that prefix. -/
lemma allowed_card_lower_of_mem_prefixJSSCoordinateDemands {n : ℕ}
    (default : JSSOutcome n) (i : Fin (prsLayerCount n))
    (S : Finset (JSSVertex n)) (r B : ℕ)
    (hmono : ∀ a, a < i → B ≤ prsLayerSize n a)
    {d : CoordinateDemand (JSSCoordinate n) (JSSVertex n)}
    (hd : d ∈ prefixJSSCoordinateDemands default i r S)
    {c : JSSCoordinate n} (hc : c ∈ d.coords) :
    B ≤ (jssAllowed c).card := by
  classical
  have hS : S ⊆ jssPrefix n i := by
    by_contra hnot
    simp [prefixJSSCoordinateDemands, hnot] at hd
  have hd' : d ∈ candidateJSSCoordinateDemands default S r := by
    simpa [prefixJSSCoordinateDemands, hS] using hd
  obtain ⟨R, hR, hRd⟩ := Finset.mem_image.mp hd'
  subst d
  change c ∈ R.image JSSDemand.coord at hc
  obtain ⟨e, heR, hec⟩ := Finset.mem_image.mp hc
  have heCandidate : e ∈ candidateJSSDemands S :=
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR).1).1 heR
  have htS : jssDemandTarget e ∈ S :=
    (mem_candidateJSSDemands.mp heCandidate).2
  have htPrefix : (jssDemandTarget e).1 < i :=
    mem_jssPrefix.mp (hS htS)
  have htarget : c.targetLayer = e.coord.targetLayer := by
    rw [← hec]
  rw [card_jssAllowed, htarget]
  exact hmono e.coord.targetLayer (by simpa [jssDemandTarget] using htPrefix)

end

end

end

end

/-! ### Upstream module `ErdosProblems/Erdos641/DenseFree.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Dense-prefix events in the JSS construction

This file connects the semantic dense-set obstruction to the coordinate
cylinders controlled by the PRS all-scales union bound.
-/

section

open Erdos182

noncomputable section

section
open Classical

/-- Regard `j + 1` as a layer index. -/
def jssSuccessorLayer {n : ℕ}
    (j : Fin (prsLayerCount n - 1)) : Fin (prsLayerCount n) :=
  ⟨j.val + 1, by omega⟩

@[simp] lemma val_jssSuccessorLayer {n : ℕ}
    (j : Fin (prsLayerCount n - 1)) :
    (jssSuccessorLayer j).val = j.val + 1 := rfl

/-- A bad event at layer `i`: a small set in the strict prefix spans at
least `ceil(11|S|/10)` selected edges. -/
def DenseJSSPrefixBadAt {n : ℕ} (G : SimpleGraph (JSSVertex n))
    (i : Fin (prsLayerCount n)) : Prop :=
  ∃ S : Finset (JSSVertex n),
    S.Nonempty ∧ S ⊆ jssPrefix n i ∧
      S.card ≤ 1000 * prsLayerSize n i.val ∧
        prsBadEdgeCount S.card ≤
          (G.induce (S : Set (JSSVertex n))).edgeFinset.card

/-- A semantic dense-prefix event supplies one of the concrete coordinate
cylinders in the PRS all-scales union bound. -/
lemma mem_prsDemandUnion_of_denseJSSPrefixBadAt
    {n : ℕ} (ω default : JSSOutcome n) (hω : ω ∈ jssOutcomeSpace n)
    (i : Fin (prsLayerCount n))
    (hbad : DenseJSSPrefixBadAt (jssGraph ω hω) i) :
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ 1000 * prsLayerSize n i.val ∧
      ω ∈ prsDemandUnion jssAllowed x
        (fun S ↦ prefixJSSCoordinateDemands default i
          (prsBadEdgeCount x) S) := by
  classical
  obtain ⟨S, hSne, hSprefix, hSsmall, hdense⟩ := hbad
  let r := prsBadEdgeCount S.card
  have hr : r ≤ (realizedCandidateJSSDemands ω S).card := by
    rw [card_realizedCandidateJSSDemands ω hω S]
    exact hdense
  obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hr
  have hRcandidate : R ⊆ candidateJSSDemands S := by
    intro d hd
    exact (mem_realizedCandidateJSSDemands.mp (hRsub hd)).1
  have hRcompatible : CompatibleJSSDemands R :=
    compatible_of_subset_realizedJSSDemands hRsub
  refine ⟨S.card, Finset.card_pos.mpr hSne, hSsmall, ?_⟩
  simp only [prsDemandUnion, Finset.mem_biUnion]
  refine ⟨S, ?_, coordinateDemandOfJSSDemands default R, ?_, ?_⟩
  · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩
  · simp only [prefixJSSCoordinateDemands, if_pos hSprefix,
      candidateJSSCoordinateDemands]
    apply Finset.mem_image.mpr
    refine ⟨R, ?_, rfl⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_powersetCard.mpr ⟨hRcandidate, hRcard⟩, hRcompatible⟩
  · exact mem_coordinateDemand_outcomes_of_subset_realizedJSS
      ω default hω hRsub

end

end

end

end

/-! ### Upstream module `ErdosProblems/Erdos641/Structural.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# The deterministic JSS obstruction

The probabilistic input is only the absence of a small dense strict prefix.
This file proves that a nonempty 4-regular subgraph would create precisely
such a prefix.
-/

open _root_.Finset Fintype _root_.Filter
section

open _root_.SimpleGraph
open Erdos182

noncomputable section

section
open Classical

/-- Vertices strictly after layer `i`. -/
def jssStrictTail (n : ℕ) (i : Fin (prsLayerCount n)) :
    Finset (JSSVertex n) :=
  Finset.univ.filter fun v ↦ i < v.1

@[simp] lemma mem_jssStrictTail {n : ℕ} {i : Fin (prsLayerCount n)}
    {v : JSSVertex n} : v ∈ jssStrictTail n i ↔ i < v.1 := by
  simp [jssStrictTail]

/-- Counting the sigma type layer by layer gives the cardinality of a
strict tail. -/
lemma card_jssStrictTail (n : ℕ) (i : Fin (prsLayerCount n)) :
    (jssStrictTail n i).card =
      ∑ j ∈ Finset.Ico (i.val + 1) (prsLayerCount n), prsLayerSize n j := by
  classical
  calc
    (jssStrictTail n i).card =
        ∑ v : JSSVertex n, if i < v.1 then 1 else 0 := by
      simp [jssStrictTail]
    _ = ∑ j : Fin (prsLayerCount n),
          ∑ _x : Fin (prsLayerSize n j), if i.val < j.val then 1 else 0 := by
      rw [Fintype.sum_sigma]
      rfl
    _ = ∑ j : Fin (prsLayerCount n),
          if i.val < j.val then prsLayerSize n j else 0 := by
      apply Finset.sum_congr rfl
      intro j _hj
      by_cases h : i.val < j.val <;> simp [h]
    _ = ∑ j ∈ Finset.range (prsLayerCount n),
          if i.val < j then prsLayerSize n j else 0 := by
      exact Fin.sum_univ_eq_sum_range
        (fun j ↦ if i.val < j then prsLayerSize n j else 0)
        (prsLayerCount n)
    _ = ∑ j ∈ Finset.Ico (i.val + 1) (prsLayerCount n),
          prsLayerSize n j := by
      rw [← Finset.sum_filter]
      apply Finset.sum_congr
      · ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        omega
      · intro j _hj
        rfl

/-- Every edge of the JSS graph joins distinct layers. -/
lemma no_jssGraph_edge_inside_layer {n : ℕ} {ω : JSSOutcome n}
    {hω : ω ∈ jssOutcomeSpace n} {i : Fin (prsLayerCount n)}
    {u v : JSSVertex n} (hu : u.1 = i) (hv : v.1 = i) :
    ¬ (jssGraph ω hω).Adj u v := by
  intro huv
  rcases layer_lt_or_gt_of_jssGraph_adj huv with h | h <;> omega

/-! ## Elementary finite edge regions

These helpers are kept local to the Problem 641 development so that the
proof is source-complete and does not depend on a cached auxiliary module.
-/

/-- Edges whose two endpoints lie in `S`. -/
def layeredEdgesInside {V : Type*} [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) (S : Finset V) : Finset (Sym2 V) :=
  K.edgeFinset.filter fun e ↦ ∀ v ∈ e.toFinset, v ∈ S

@[simp] lemma mem_layeredEdgesInside {V : Type*} [Fintype V]
    [DecidableEq V] {K : SimpleGraph V} {S : Finset V} {e : Sym2 V} :
    e ∈ layeredEdgesInside K S ↔
      e ∈ K.edgeFinset ∧ ∀ v ∈ e.toFinset, v ∈ S := by
  simp [layeredEdgesInside]

/-- Edges with at least one endpoint in `S`. -/
def layeredEdgesMeeting {V : Type*} [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) (S : Finset V) : Finset (Sym2 V) :=
  K.edgeFinset.filter fun e ↦ ∃ v ∈ e.toFinset, v ∈ S

@[simp] lemma mem_layeredEdgesMeeting {V : Type*} [Fintype V]
    [DecidableEq V] {K : SimpleGraph V} {S : Finset V} {e : Sym2 V} :
    e ∈ layeredEdgesMeeting K S ↔
      e ∈ K.edgeFinset ∧ ∃ v ∈ e.toFinset, v ∈ S := by
  simp [layeredEdgesMeeting]

/-- Charging an edge meeting `S` to one incident vertex bounds their number
by the sum of the degrees on `S`. -/
lemma card_layeredEdgesMeeting_le_sum_degree {V : Type*} [Fintype V]
    [DecidableEq V] (K : SimpleGraph V) (S : Finset V) :
    (layeredEdgesMeeting K S).card ≤ ∑ v ∈ S, K.degree v := by
  classical
  have hsub : layeredEdgesMeeting K S ⊆
      S.biUnion fun v ↦ K.incidenceFinset v := by
    intro e he
    obtain ⟨heK, v, hve, hvS⟩ := mem_layeredEdgesMeeting.mp he
    apply Finset.mem_biUnion.mpr
    refine ⟨v, hvS, ?_⟩
    rw [SimpleGraph.mem_incidenceFinset]
    constructor
    · exact SimpleGraph.mem_edgeFinset.mp heK
    · simpa using hve
  calc
    (layeredEdgesMeeting K S).card ≤
        (S.biUnion fun v ↦ K.incidenceFinset v).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ v ∈ S, (K.incidenceFinset v).card := Finset.card_biUnion_le
    _ = ∑ v ∈ S, K.degree v := by simp

/-- Unpack a support-sensitive regular subgraph as a spanning coefficient
graph on the ambient vertex type. -/
lemma exists_supportedRegular_of_containsRegularSubgraph
    {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk : 0 < k)
    (hcontains : ContainsRegularSubgraph G k) :
    ∃ K : SimpleGraph V, K ≤ G ∧ K.support.Nonempty ∧
      ∀ v ∈ K.support, K.degree v = k := by
  classical
  obtain ⟨H, hHne, hHreg⟩ := hcontains
  let f : H.verts ↪ V := Function.Embedding.subtype _
  let K : SimpleGraph V := H.coe.map f
  have hKG : K ≤ G := by
    intro a b hab
    obtain ⟨_hne, x, y, hxy, hxa, hyb⟩ := hab
    subst a
    subst b
    exact H.adj_sub hxy
  have hKne : K.support.Nonempty := by
    obtain ⟨v, hv⟩ := hHne
    let vH : H.verts := ⟨v, hv⟩
    have hvDegree : H.coe.degree vH = k := by
      rw [← SimpleGraph.card_neighborSet_eq_degree,
        Set.fintypeCard_eq_ncard]
      exact hHreg vH
    have hvSupport : vH ∈ H.coe.support := by
      rw [← SimpleGraph.degree_pos_iff_mem_support, hvDegree]
      exact hk
    change (H.coe.map f).support.Nonempty
    rw [SimpleGraph.support_map]
    exact ⟨f vH, vH, hvSupport, rfl⟩
  refine ⟨K, hKG, hKne, ?_⟩
  intro w hw
  change w ∈ (H.coe.map f).support at hw
  rw [SimpleGraph.support_map] at hw
  obtain ⟨v, hv, hvw⟩ := hw
  subst w
  rw [show K = H.coe.map f by rfl]
  rw [← SimpleGraph.card_neighborSet_eq_degree,
    Set.fintypeCard_eq_ncard,
    SimpleGraph.neighborSet_map,
    Set.ncard_image_of_injective _ f.injective]
  exact hHreg v

section EdgeCounts

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A degree sum over an ambient region may be restricted to the support. -/
lemma sum_degrees_eq_inter_support (K : SimpleGraph V) (A : Finset V) :
    ∑ v ∈ A, K.degree v = ∑ v ∈ K.support.toFinset ∩ A, K.degree v := by
  classical
  symm
  apply Finset.sum_subset
  · exact Finset.inter_subset_right
  · intro v hvA hvNot
    have hvNotSupport : v ∉ K.support := by
      intro hvSupport
      exact hvNot (Finset.mem_inter.mpr ⟨Set.mem_toFinset.mpr hvSupport, hvA⟩)
    exact (K.degree_eq_zero_iff_notMem_support v).mpr hvNotSupport

/-- If `H ≤ K`, a degree sum for `H` may be restricted to the support of
`K`. -/
lemma sum_degrees_eq_inter_support_of_le (H K : SimpleGraph V) (hHK : H ≤ K)
    (A : Finset V) :
    ∑ v ∈ A, H.degree v = ∑ v ∈ K.support.toFinset ∩ A, H.degree v := by
  classical
  symm
  apply Finset.sum_subset
  · exact Finset.inter_subset_right
  · intro v hvA hvNot
    have hvNotSupport : v ∉ K.support := by
      intro hvSupport
      exact hvNot (Finset.mem_inter.mpr ⟨Set.mem_toFinset.mpr hvSupport, hvA⟩)
    have hKzero : K.degree v = 0 :=
      (K.degree_eq_zero_iff_notMem_support v).mpr hvNotSupport
    have hle : H.degree v ≤ K.degree v := H.degree_le_of_le hHK
    omega

end EdgeCounts

/-- The edges of `K` running between the strict prefix and layer `i`. -/
def jssCross {n : ℕ} (K : SimpleGraph (JSSVertex n))
    (i : Fin (prsLayerCount n)) : SimpleGraph (JSSVertex n) :=
  K.between (jssPrefix n i : Set (JSSVertex n))
    (jssLayer n i : Set (JSSVertex n))

lemma jssCross_isBipartiteWith {n : ℕ} (K : SimpleGraph (JSSVertex n))
    (i : Fin (prsLayerCount n)) :
    (jssCross K i).IsBipartiteWith
      (jssPrefix n i : Set (JSSVertex n))
      (jssLayer n i : Set (JSSVertex n)) := by
  apply SimpleGraph.between_isBipartiteWith
  rw [Set.disjoint_left]
  intro v hvp hvl
  have hvlt := mem_jssPrefix.mp hvp
  have hveq := mem_jssLayer_iff.mp hvl
  omega

/-- On the prefix side, the JSS uniqueness rule bounds every cross-degree by
one. -/
lemma jssCross_degree_le_one {n : ℕ} {ω : JSSOutcome n}
    {hω : ω ∈ jssOutcomeSpace n} {K : SimpleGraph (JSSVertex n)}
    (hKG : K ≤ jssGraph ω hω) (i : Fin (prsLayerCount n))
    {u : JSSVertex n} (hu : u ∈ jssPrefix n i) :
    (jssCross K i).degree u ≤ 1 := by
  classical
  rw [← (jssCross K i).card_neighborFinset_eq_degree]
  apply Finset.card_le_one.mpr
  intro v hv w hw
  have huv := ((jssCross K i).mem_neighborFinset u v).mp hv
  have huw := ((jssCross K i).mem_neighborFinset u w).mp hw
  rw [jssCross, SimpleGraph.between_adj] at huv huw
  have hvLayer : v.1 = i := by
    rcases huv.2 with ⟨_huPrefix, hvMiddle⟩ | ⟨huMiddle, _hvPrefix⟩
    · exact mem_jssLayer_iff.mp hvMiddle
    · have huLayer := mem_jssLayer_iff.mp huMiddle
      have huPrefix := mem_jssPrefix.mp hu
      omega
  have hwLayer : w.1 = i := by
    rcases huw.2 with ⟨_huPrefix, hwMiddle⟩ | ⟨huMiddle, _hwPrefix⟩
    · exact mem_jssLayer_iff.mp hwMiddle
    · have huLayer := mem_jssLayer_iff.mp huMiddle
      have huPrefix := mem_jssPrefix.mp hu
      omega
  exact unique_neighbor_in_later_layer (hKG huv.1) (hKG huw.1)
    (by simpa [hvLayer] using mem_jssPrefix.mp hu)
    (by simpa [hwLayer] using mem_jssPrefix.mp hu) (hvLayer.trans hwLayer.symm)

/-- The cross-edge count is at most the number of supported prefix vertices. -/
lemma card_jssCross_le_prefixSupport {n : ℕ} {ω : JSSOutcome n}
    {hω : ω ∈ jssOutcomeSpace n} {K : SimpleGraph (JSSVertex n)}
    (hKG : K ≤ jssGraph ω hω) (i : Fin (prsLayerCount n)) :
    (jssCross K i).edgeFinset.card ≤
      (K.support.toFinset ∩ jssPrefix n i).card := by
  classical
  rw [← SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges
    (jssCross_isBipartiteWith K i)]
  rw [sum_degrees_eq_inter_support_of_le (jssCross K i) K
    SimpleGraph.between_le]
  calc
    ∑ v ∈ K.support.toFinset ∩ jssPrefix n i, (jssCross K i).degree v ≤
        ∑ _v ∈ K.support.toFinset ∩ jssPrefix n i, 1 := by
      apply Finset.sum_le_sum
      intro v hv
      exact jssCross_degree_le_one hKG i (Finset.mem_inter.mp hv).2
    _ = (K.support.toFinset ∩ jssPrefix n i).card := by simp

/-- For a supported 4-regular `K`, the same cross count is at most four
times the number of supported vertices in the middle layer. -/
lemma card_jssCross_le_four_mul_layerSupport {n : ℕ}
    {K : SimpleGraph (JSSVertex n)}
    (hKreg : ∀ v ∈ K.support, K.degree v = 4)
    (i : Fin (prsLayerCount n)) :
    (jssCross K i).edgeFinset.card ≤
      4 * (K.support.toFinset ∩ jssLayer n i).card := by
  classical
  rw [← SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges'
    (jssCross_isBipartiteWith K i)]
  rw [sum_degrees_eq_inter_support_of_le (jssCross K i) K
    SimpleGraph.between_le]
  calc
    ∑ v ∈ K.support.toFinset ∩ jssLayer n i, (jssCross K i).degree v ≤
        ∑ _v ∈ K.support.toFinset ∩ jssLayer n i, 4 := by
      apply Finset.sum_le_sum
      intro v hv
      exact ((jssCross K i).degree_le_of_le SimpleGraph.between_le).trans_eq
        (hKreg v (Set.mem_toFinset.mp (Finset.mem_inter.mp hv).1))
    _ = 4 * (K.support.toFinset ∩ jssLayer n i).card := by
      simp [Nat.mul_comm]

/-- Edges meeting the strict tail are bounded by four times the supported
tail size. -/
lemma card_tailMeeting_le_four_mul {n : ℕ} (K : SimpleGraph (JSSVertex n))
    (hKreg : ∀ v ∈ K.support, K.degree v = 4)
    (i : Fin (prsLayerCount n)) :
    (layeredEdgesMeeting K (jssStrictTail n i)).card ≤
      4 * (K.support.toFinset ∩ jssStrictTail n i).card := by
  classical
  calc
    (layeredEdgesMeeting K (jssStrictTail n i)).card ≤
        ∑ v ∈ jssStrictTail n i, K.degree v :=
      card_layeredEdgesMeeting_le_sum_degree K (jssStrictTail n i)
    _ = ∑ v ∈ K.support.toFinset ∩ jssStrictTail n i, K.degree v :=
      sum_degrees_eq_inter_support K (jssStrictTail n i)
    _ = ∑ _v ∈ K.support.toFinset ∩ jssStrictTail n i, 4 := by
      apply Finset.sum_congr rfl
      intro v hv
      exact hKreg v (Set.mem_toFinset.mp (Finset.mem_inter.mp hv).1)
    _ = 4 * (K.support.toFinset ∩ jssStrictTail n i).card := by
      simp [Nat.mul_comm]

/-- Every edge of a JSS subgraph is either internal to the strict prefix,
crosses from that prefix to the middle layer, or meets the strict tail. -/
lemma edgeFinset_subset_inside_cross_tail {n : ℕ} {ω : JSSOutcome n}
    {hω : ω ∈ jssOutcomeSpace n} {K : SimpleGraph (JSSVertex n)}
    (hKG : K ≤ jssGraph ω hω) (i : Fin (prsLayerCount n)) :
    K.edgeFinset ⊆
      layeredEdgesInside K (jssPrefix n i) ∪
        (jssCross K i).edgeFinset ∪
          layeredEdgesMeeting K (jssStrictTail n i) := by
  classical
  intro e he
  refine Sym2.inductionOn e (fun a b he ↦ ?_) he
  have hab : K.Adj a b := by
    rw [← K.mem_edgeSet]
    exact SimpleGraph.mem_edgeFinset.mp he
  have habG := hKG hab
  by_cases ha : a.1 < i
  · by_cases hb : b.1 < i
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      apply mem_layeredEdgesInside.mpr
      refine ⟨he, ?_⟩
      intro v hv
      have hv' : v = a ∨ v = b := by
        simpa [Sym2.mem_toFinset] using hv
      rcases hv' with rfl | rfl
      · exact mem_jssPrefix.mpr ha
      · exact mem_jssPrefix.mpr hb
    · by_cases hbTail : i < b.1
      · apply Finset.mem_union_right
        exact mem_layeredEdgesMeeting.mpr
          ⟨he, b, by simp, mem_jssStrictTail.mpr hbTail⟩
      · apply Finset.mem_union_left
        apply Finset.mem_union_right
        rw [SimpleGraph.mem_edgeFinset]
        change (jssCross K i).Adj a b
        rw [jssCross, SimpleGraph.between_adj]
        exact ⟨hab, Or.inl ⟨mem_jssPrefix.mpr ha,
          mem_jssLayer_iff.mpr (by omega)⟩⟩
  · by_cases hb : b.1 < i
    · by_cases haTail : i < a.1
      · apply Finset.mem_union_right
        exact mem_layeredEdgesMeeting.mpr
          ⟨he, a, by simp, mem_jssStrictTail.mpr haTail⟩
      · apply Finset.mem_union_left
        apply Finset.mem_union_right
        rw [SimpleGraph.mem_edgeFinset]
        change (jssCross K i).Adj a b
        rw [jssCross, SimpleGraph.between_adj]
        exact ⟨hab, Or.inr ⟨mem_jssLayer_iff.mpr (by omega),
          mem_jssPrefix.mpr hb⟩⟩
    · by_cases haTail : i < a.1
      · apply Finset.mem_union_right
        exact mem_layeredEdgesMeeting.mpr
          ⟨he, a, by simp, mem_jssStrictTail.mpr haTail⟩
      · by_cases hbTail : i < b.1
        · apply Finset.mem_union_right
          exact mem_layeredEdgesMeeting.mpr
            ⟨he, b, by simp, mem_jssStrictTail.mpr hbTail⟩
        · have haLayer : a.1 = i := by omega
          have hbLayer : b.1 = i := by omega
          exact (no_jssGraph_edge_inside_layer haLayer hbLayer habG).elim

/-- Cardinal version of the preceding three-way edge cover. -/
lemma card_edgeFinset_le_inside_cross_tail {n : ℕ} {ω : JSSOutcome n}
    {hω : ω ∈ jssOutcomeSpace n} {K : SimpleGraph (JSSVertex n)}
    (hKG : K ≤ jssGraph ω hω) (i : Fin (prsLayerCount n)) :
    K.edgeFinset.card ≤
      (layeredEdgesInside K (jssPrefix n i)).card +
        (jssCross K i).edgeFinset.card +
          (layeredEdgesMeeting K (jssStrictTail n i)).card := by
  calc
    K.edgeFinset.card ≤
        (layeredEdgesInside K (jssPrefix n i) ∪
          (jssCross K i).edgeFinset ∪
            layeredEdgesMeeting K (jssStrictTail n i)).card :=
      Finset.card_le_card (edgeFinset_subset_inside_cross_tail hKG i)
    _ ≤ (layeredEdgesInside K (jssPrefix n i)).card +
        (jssCross K i).edgeFinset.card +
          (layeredEdgesMeeting K (jssStrictTail n i)).card := by
      exact (Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)

/-- Prefix-internal edges of a subgraph are among the ambient edges induced
by the supported prefix vertices. -/
lemma card_inside_le_induce_supportInter {n : ℕ} {ω : JSSOutcome n}
    {hω : ω ∈ jssOutcomeSpace n} {K : SimpleGraph (JSSVertex n)}
    (hKG : K ≤ jssGraph ω hω) (i : Fin (prsLayerCount n)) :
    (layeredEdgesInside K (jssPrefix n i)).card ≤
      ((jssGraph ω hω).induce
        (↑(K.support.toFinset ∩ jssPrefix n i) :
          Set (JSSVertex n))).edgeFinset.card := by
  classical
  let S := K.support.toFinset ∩ jssPrefix n i
  have hsub : layeredEdgesInside K (jssPrefix n i) ⊆
      internalJSSEdges (jssGraph ω hω) S := by
    intro e he
    obtain ⟨heK, hePrefix⟩ := mem_layeredEdgesInside.mp he
    apply Finset.mem_filter.mpr
    constructor
    · exact SimpleGraph.edgeFinset_mono hKG heK
    · intro v hv
      refine Finset.mem_inter.mpr ⟨?_, hePrefix v hv⟩
      refine Set.mem_toFinset.mpr ?_
      refine Sym2.inductionOn e (fun a b heK hv ↦ ?_) heK hv
      have hab : K.Adj a b := by
        rw [← K.mem_edgeSet]
        exact SimpleGraph.mem_edgeFinset.mp heK
      have hv' : v = a ∨ v = b := by
        simpa [Sym2.mem_toFinset] using hv
      rcases hv' with rfl | rfl
      · exact hab.mem_support_left
      · exact hab.mem_support_right
  have hle : (layeredEdgesInside K (jssPrefix n i)).card ≤
      (internalJSSEdges (jssGraph ω hω) S).card :=
    Finset.card_le_card hsub
  have heq := card_internalJSSEdges (jssGraph ω hω) S
  simpa only [S] using hle.trans_eq heq

/-- Handshaking for a graph that is 4-regular on its nonempty support. -/
lemma card_edgeFinset_eq_two_mul_support {V : Type*} [Fintype V]
    (K : SimpleGraph V)
    (hKreg : ∀ v ∈ K.support, K.degree v = 4) :
    K.edgeFinset.card = 2 * K.support.ncard := by
  classical
  have hhand : 4 * K.support.ncard = 2 * K.edgeFinset.card := by
    calc
      4 * K.support.ncard = ∑ v ∈ K.support.toFinset, 4 := by
        simp [Nat.mul_comm, Set.ncard_eq_toFinset_card']
      _ = ∑ v ∈ K.support.toFinset, K.degree v := by
        apply Finset.sum_congr rfl
        intro v hv
        exact (hKreg v (Set.mem_toFinset.mp hv)).symm
      _ = 2 * K.edgeFinset.card := by
        simpa only using K.sum_degrees_support_eq_twice_card_edges
  omega

/-- At a scale where the strict tail is tiny and the middle layer is still
large, a supported 4-regular subgraph forces a forbidden dense prefix. -/
lemma denseJSSPrefixBadAt_of_supportedRegular {n : ℕ} {ω : JSSOutcome n}
    {hω : ω ∈ jssOutcomeSpace n} {K : SimpleGraph (JSSVertex n)}
    (hKG : K ≤ jssGraph ω hω) (hKne : K.support.Nonempty)
    (hKreg : ∀ v ∈ K.support, K.degree v = 4)
    (i : Fin (prsLayerCount n))
    (hscale : K.support.ncard ≤ 1000 * prsLayerSize n i.val)
    (htail : 500 * (jssStrictTail n i).card < K.support.ncard) :
    DenseJSSPrefixBadAt (jssGraph ω hω) i := by
  classical
  let X := K.support.toFinset ∩ jssPrefix n i
  let Y := K.support.toFinset ∩ jssLayer n i
  let Z := K.support.toFinset ∩ jssStrictTail n i
  let m := K.support.ncard
  let a := (layeredEdgesInside K (jssPrefix n i)).card
  let c := (jssCross K i).edgeFinset.card
  let t := (layeredEdgesMeeting K (jssStrictTail n i)).card
  have hm : 0 < m := (Set.ncard_pos (Set.toFinite K.support)).mpr hKne
  have hX : X.card ≤ m := by
    calc
      X.card ≤ K.support.toFinset.card :=
        Finset.card_le_card Finset.inter_subset_left
      _ = m := by simp [m, Set.ncard_eq_toFinset_card']
  have hXY : X.card + Y.card ≤ m := by
    have hdisj : Disjoint X Y := by
      rw [Finset.disjoint_left]
      intro v hvX hvY
      have hvlt := mem_jssPrefix.mp (Finset.mem_inter.mp hvX).2
      have hveq := mem_jssLayer_iff.mp (Finset.mem_inter.mp hvY).2
      omega
    rw [← Finset.card_union_of_disjoint hdisj]
    calc
      (X ∪ Y).card ≤ K.support.toFinset.card := by
        apply Finset.card_le_card
        intro v hv
        rcases Finset.mem_union.mp hv with hv | hv
        · exact (Finset.mem_inter.mp hv).1
        · exact (Finset.mem_inter.mp hv).1
      _ = m := by simp [m, Set.ncard_eq_toFinset_card']
  have hZtail : Z.card ≤ (jssStrictTail n i).card :=
    Finset.card_le_card Finset.inter_subset_right
  have htailZ : 500 * Z.card < m := by omega
  have hcX : c ≤ X.card := by
    simpa [c, X] using card_jssCross_le_prefixSupport hKG i
  have hcY : c ≤ 4 * Y.card := by
    simpa [c, Y] using card_jssCross_le_four_mul_layerSupport hKreg i
  have hc : 5 * c ≤ 4 * m := by omega
  have ht : t ≤ 4 * Z.card := by
    simpa [t, Z] using card_tailMeeting_le_four_mul K hKreg i
  have hedge : K.edgeFinset.card ≤ a + c + t := by
    simpa [a, c, t] using card_edgeFinset_le_inside_cross_tail hKG i
  have hcardEdge : K.edgeFinset.card = 2 * m := by
    simpa [m] using card_edgeFinset_eq_two_mul_support K hKreg
  have haDense : 11 * X.card ≤ 10 * a := by omega
  have haAmbient : a ≤
      ((jssGraph ω hω).induce (X : Set (JSSVertex n))).edgeFinset.card := by
    simpa [a, X] using card_inside_le_induce_supportInter hKG i
  have hXpos : 0 < X.card := by
    by_contra hzero
    have hXzero : X.card = 0 := by omega
    have haZero : a = 0 := by
      have hchoose := ((jssGraph ω hω).induce
        (X : Set (JSSVertex n))).card_edgeFinset_le_card_choose_two
      have hcardX : Fintype.card (X : Set (JSSVertex n)) = 0 := by
        simpa using hXzero
      have hIndZero : ((jssGraph ω hω).induce
          (X : Set (JSSVertex n))).edgeFinset.card = 0 := by
        have hle0 : ((jssGraph ω hω).induce
            (X : Set (JSSVertex n))).edgeFinset.card ≤ 0 := calc
          ((jssGraph ω hω).induce
              (X : Set (JSSVertex n))).edgeFinset.card ≤
              (Fintype.card (X : Set (JSSVertex n))).choose 2 := hchoose
          _ = 0 := by rw [hcardX]; norm_num
        omega
      omega
    omega
  refine ⟨X, Finset.card_pos.mp hXpos, ?_, ?_, ?_⟩
  · exact fun v hv ↦ (Finset.mem_inter.mp hv).2
  · exact hX.trans (by simpa [m] using hscale)
  · apply le_trans ?_ haAmbient
    simp only [prsBadEdgeCount]
    omega

/-- The analytic tail estimate selects a forbidden dense scale from every
hypothetical 4-regular subgraph.  Very large supports are disposed of at
layer zero; all other supports use the shifted PRS scale-selection lemma. -/
theorem denseJSSPrefixBad_of_containsRegularSubgraph {n : ℕ}
    (hcount : 2 ≤ prsLayerCount n)
    (htailBound : ∀ i : ℕ,
      ∑ j ∈ Finset.Ico (i + 1) (prsLayerCount n), prsLayerSize n j ≤
        2 * prsLayerSize n (i + 1))
    (ω : JSSOutcome n) (hω : ω ∈ jssOutcomeSpace n)
    (hcontains : ContainsRegularSubgraph (jssGraph ω hω) 4) :
    ∃ j : Fin (prsLayerCount n - 1),
      DenseJSSPrefixBadAt (jssGraph ω hω) (jssSuccessorLayer j) := by
  classical
  obtain ⟨K, hKG, hKne, hKreg⟩ :=
    exists_supportedRegular_of_containsRegularSubgraph (by norm_num) hcontains
  let m := K.support.ncard
  have hm : 0 < m := (Set.ncard_pos (Set.toFinite K.support)).mpr hKne
  by_cases hsmall : m ≤ 1000 * prsLayerSize n 1
  · let b := prsShiftedLayerSizes n
    have hshiftTail : ∀ (i : Fin (prsLayerCount n - 1))
        (hi : i.val + 1 < prsLayerCount n - 1),
        (layerStrictTail b i).card ≤
          2 * b (some ⟨i.val + 1, hi⟩) := by
      intro i hi
      change (layerStrictTail (prsShiftedLayerSizes n) i).card ≤
        2 * prsLayerSize n (i.val + 2)
      rw [card_prsLayerStrictTail n hcount i]
      exact htailBound (i.val + 1)
    obtain ⟨j, hjScale, hjTail⟩ :=
      exists_layerScale_of_tail b (by omega) m hm (by
        simpa [b, prsShiftedLayerSizes] using hsmall) hshiftTail
    refine ⟨j, denseJSSPrefixBadAt_of_supportedRegular hKG hKne hKreg
      (jssSuccessorLayer j) ?_ ?_⟩
    · simpa [m, b, prsShiftedLayerSizes] using hjScale
    · have hcardTail : (jssStrictTail n (jssSuccessorLayer j)).card =
          (layerStrictTail (prsShiftedLayerSizes n) j).card := by
        rw [card_jssStrictTail, card_prsLayerStrictTail n hcount j]
        rfl
      rw [hcardTail]
      simpa [m] using hjTail
  · have hlarge : 1000 * prsLayerSize n 1 < m := by omega
    let i0 : Fin (prsLayerCount n) := ⟨0, by omega⟩
    have hprefix0 : jssPrefix n i0 = ∅ := by
      ext v
      constructor
      · intro hv
        have hvlt := mem_jssPrefix.mp hv
        change v.1.val < 0 at hvlt
        omega
      · intro hv
        simp at hv
    have htail0 : (jssStrictTail n i0).card ≤
        2 * prsLayerSize n 1 := by
      rw [card_jssStrictTail]
      simpa [i0] using htailBound 0
    have hcross0 : (jssCross K i0).edgeFinset.card = 0 := by
      have hle := card_jssCross_le_prefixSupport hKG i0
      rw [hprefix0] at hle
      have hle0 : (jssCross K i0).edgeFinset.card ≤ 0 := by
        simpa using hle
      omega
    have hinside0 : (layeredEdgesInside K (jssPrefix n i0)).card = 0 := by
      rw [hprefix0]
      apply Finset.card_eq_zero.mpr
      rw [eq_empty_iff_forall_notMem]
      intro e he
      have hall := (mem_layeredEdgesInside.mp he).2
      exact Sym2.inductionOn e (fun a b hall ↦ by
        have ha : a ∈ (∅ : Finset (JSSVertex n)) := hall a (by simp)
        simp at ha) hall
    have hmeet0 : (layeredEdgesMeeting K (jssStrictTail n i0)).card ≤
        4 * (jssStrictTail n i0).card := by
      calc
        (layeredEdgesMeeting K (jssStrictTail n i0)).card ≤
            4 * (K.support.toFinset ∩ jssStrictTail n i0).card :=
          card_tailMeeting_le_four_mul K hKreg i0
        _ ≤ 4 * (jssStrictTail n i0).card := by
          exact Nat.mul_le_mul_left 4
            (Finset.card_le_card Finset.inter_subset_right)
    have hedge := card_edgeFinset_le_inside_cross_tail hKG i0
    have hcardEdge : K.edgeFinset.card = 2 * m := by
      simpa [m] using card_edgeFinset_eq_two_mul_support K hKreg
    omega

/-- Avoiding every dense successor-prefix event excludes 4-regular
subgraphs. -/
theorem isRegularSubgraphFree_four_of_avoids_dense {n : ℕ}
    (hcount : 2 ≤ prsLayerCount n)
    (htailBound : ∀ i : ℕ,
      ∑ j ∈ Finset.Ico (i + 1) (prsLayerCount n), prsLayerSize n j ≤
        2 * prsLayerSize n (i + 1))
    (ω : JSSOutcome n) (hω : ω ∈ jssOutcomeSpace n)
    (havoid : ∀ j : Fin (prsLayerCount n - 1),
      ¬ DenseJSSPrefixBadAt (jssGraph ω hω) (jssSuccessorLayer j)) :
    IsRegularSubgraphFree (jssGraph ω hω) 4 := by
  intro hcontains
  obtain ⟨j, hj⟩ := denseJSSPrefixBad_of_containsRegularSubgraph
    hcount htailBound ω hω hcontains
  exact havoid j hj

end

end

end

end

/-! ### Upstream module `ErdosProblems/Erdos641/Chromatic.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Chromatic obstruction for the JSS construction

The proof counts large monochromatic pieces in many layers.  It uses only
finite products and cardinalities; no measure-theoretic probability space is
introduced.
-/

section

open _root_.SimpleGraph
open Erdos182

noncomputable section

/-- The ceiling of `b / q`, in the generic ordered-semiring notation used by
Mathlib's floor/ceiling division API. -/
def majoritySize (b q : ℕ) : ℕ := b ⌈/⌉ q

lemma le_mul_majoritySize {b q : ℕ} (hq : 0 < q) :
    b ≤ q * majoritySize b q := by
  exact (ceilDiv_le_iff_le_mul hq).1 le_rfl

lemma majoritySize_pos {b q : ℕ} (hb : 0 < b) (hq : 0 < q) :
    0 < majoritySize b q := by
  by_contra hzero
  have hz : majoritySize b q = 0 := by omega
  have := le_mul_majoritySize (b := b) hq
  rw [hz] at this
  omega

/-- Vertices of layer `i` receiving color `a`. -/
def layerColorClass {n q : ℕ} (color : JSSVertex n → Fin q)
    (i : Fin (prsLayerCount n)) (a : Fin q) : Finset (JSSVertex n) :=
  (jssLayer n i).filter fun v ↦ color v = a

/-- Every positive layer has a color class of ceiling-average size. -/
lemma exists_majority_color {n q : ℕ} (hq : 0 < q)
    (hlayer : ∀ i < prsLayerCount n, 0 < prsLayerSize n i)
    (color : JSSVertex n → Fin q) (i : Fin (prsLayerCount n)) :
    ∃ a : Fin q, majoritySize (prsLayerSize n i) q ≤
      (layerColorClass color i a).card := by
  classical
  let r := majoritySize (prsLayerSize n i) q
  have hr : 0 < r := majoritySize_pos (hlayer i i.isLt) hq
  have hstrict : q * (r - 1) < prsLayerSize n i := by
    by_contra hnot
    have hle : prsLayerSize n i ≤ q * (r - 1) := by omega
    have hrle : majoritySize (prsLayerSize n i) q ≤ r - 1 :=
      (ceilDiv_le_iff_le_mul hq).2 hle
    dsimp only [r] at hrle hr
    omega
  obtain ⟨a, _ha, hfiber⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := jssLayer n i) (t := (Finset.univ : Finset (Fin q)))
      (f := color) (n := r - 1) (fun _v _hv ↦ Finset.mem_univ _)
      (by simpa using hstrict)
  refine ⟨a, ?_⟩
  change r ≤ ((jssLayer n i).filter fun v ↦ color v = a).card
  omega

/-- Restrict every coordinate whose source lies in `A` by deleting `T` from
its possible target set. -/
def avoidanceAllowed {n : ℕ} (A T : Finset (JSSVertex n))
    (c : JSSCoordinate n) : Finset (JSSVertex n) :=
  if c.source ∈ A then jssAllowed c \ T else jssAllowed c

/-- Outcomes in which no source in `A` selects a target in `T`. -/
def avoidanceSpace {n : ℕ} (A T : Finset (JSSVertex n)) :
    Finset (JSSOutcome n) :=
  finiteChoiceSpace (avoidanceAllowed A T)

lemma mem_avoidanceSpace {n : ℕ} {A T : Finset (JSSVertex n)}
    {ω : JSSOutcome n} :
    ω ∈ avoidanceSpace A T ↔
      ω ∈ jssOutcomeSpace n ∧
        ∀ c : JSSCoordinate n, c.source ∈ A →
          ω c (Finset.mem_univ c) ∈ jssAllowed c \ T := by
  classical
  rw [avoidanceSpace, mem_finiteChoiceSpace]
  constructor
  · intro h
    constructor
    · rw [mem_jssOutcomeSpace]
      intro c
      by_cases hc : c.source ∈ A
      · exact Finset.sdiff_subset (by
          simpa [avoidanceAllowed, hc] using h c)
      · simpa [avoidanceAllowed, hc] using h c
    · intro c hc
      simpa [avoidanceAllowed, hc] using h c
  · rintro ⟨hspace, h⟩ c
    by_cases hc : c.source ∈ A
    · simpa [avoidanceAllowed, hc] using h c hc
    · simpa [avoidanceAllowed, hc] using (mem_jssOutcomeSpace.mp hspace c)

/-- Later layers on which `T` occupies at least the ceiling-average
fraction. -/
def heavyLaterLayers (n q : ℕ) (i : Fin (prsLayerCount n))
    (T : Finset (JSSVertex n)) : Finset (Fin (prsLayerCount n)) :=
  Finset.univ.filter fun j ↦
    i < j ∧ majoritySize (prsLayerSize n j) q ≤
      (T ∩ jssLayer n j).card

@[simp] lemma mem_heavyLaterLayers {n q : ℕ}
    {i : Fin (prsLayerCount n)} {T : Finset (JSSVertex n)}
    {j : Fin (prsLayerCount n)} :
    j ∈ heavyLaterLayers n q i T ↔
      i < j ∧ majoritySize (prsLayerSize n j) q ≤
        (T ∩ jssLayer n j).card := by
  simp [heavyLaterLayers]

/-- Coordinates indexed by a source in `A` and a target layer in `J`. -/
def avoidanceCoordinateEmbedding {n : ℕ}
    (i : Fin (prsLayerCount n))
    (A : Finset (JSSVertex n)) (J : Finset (Fin (prsLayerCount n)))
    (hA : A ⊆ jssLayer n i)
    (hJ : ∀ j ∈ J, i < j) :
    (↑A) × (↑J) ↪ JSSCoordinate n where
  toFun p := ⟨p.1.1, p.2.1, by
    have hs := mem_jssLayer_iff.mp (hA p.1.2)
    have ht := hJ p.2.1 p.2.2
    simpa [hs] using ht⟩
  inj' := by
    intro p r h
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg JSSCoordinate.source h
    · apply Subtype.ext
      exact congrArg JSSCoordinate.targetLayer h

def avoidanceCoordinates {n : ℕ}
    (i : Fin (prsLayerCount n))
    (A : Finset (JSSVertex n)) (J : Finset (Fin (prsLayerCount n)))
    (hA : A ⊆ jssLayer n i)
    (hJ : ∀ j ∈ J, i < j) : Finset (JSSCoordinate n) :=
  Finset.univ.map (avoidanceCoordinateEmbedding i A J hA hJ)

lemma card_avoidanceCoordinates {n : ℕ}
    (i : Fin (prsLayerCount n))
    (A : Finset (JSSVertex n)) (J : Finset (Fin (prsLayerCount n)))
    (hA : A ⊆ jssLayer n i)
    (hJ : ∀ j ∈ J, i < j) :
    (avoidanceCoordinates i A J hA hJ).card = A.card * J.card := by
  rw [avoidanceCoordinates, Finset.card_map]
  simp

lemma mem_avoidanceCoordinates {n : ℕ}
    (i : Fin (prsLayerCount n))
    (A : Finset (JSSVertex n)) (J : Finset (Fin (prsLayerCount n)))
    (hA : A ⊆ jssLayer n i)
    (hJ : ∀ j ∈ J, i < j) {c : JSSCoordinate n}
    (hc : c ∈ avoidanceCoordinates i A J hA hJ) :
    c.source ∈ A ∧ c.targetLayer ∈ J := by
  obtain ⟨p, _hp, hpc⟩ := Finset.mem_map.mp hc
  rw [← hpc]
  exact ⟨p.1.2, p.2.2⟩

lemma q_mul_card_avoidanceAllowed_le {n q : ℕ} (hq : 0 < q)
    (i : Fin (prsLayerCount n))
    (A T : Finset (JSSVertex n)) (J : Finset (Fin (prsLayerCount n)))
    (hA : A ⊆ jssLayer n i)
    (hJheavy : J ⊆ heavyLaterLayers n q i T)
    {c : JSSCoordinate n}
    (hc : c ∈ avoidanceCoordinates i A J hA
      (fun _j hj ↦ (mem_heavyLaterLayers.mp (hJheavy hj)).1)) :
    q * (avoidanceAllowed A T c).card ≤
      (q - 1) * (jssAllowed c).card := by
  classical
  let hJ : ∀ j ∈ J, i < j :=
    fun j hj ↦ (mem_heavyLaterLayers.mp (hJheavy hj)).1
  have hc' := mem_avoidanceCoordinates i A J hA hJ hc
  have hheavy := (mem_heavyLaterLayers.mp (hJheavy hc'.2)).2
  have hceil : (jssAllowed c).card ≤
      q * (T ∩ jssLayer n c.targetLayer).card := by
    rw [card_jssAllowed]
    exact (le_mul_majoritySize hq).trans (Nat.mul_le_mul_left q hheavy)
  rw [avoidanceAllowed, if_pos hc'.1, Finset.card_sdiff]
  have hinter : (T ∩ jssAllowed c).card =
      (T ∩ jssLayer n c.targetLayer).card := by
    simp [jssAllowed]
  rw [hinter]
  calc
    q * ((jssAllowed c).card -
        (T ∩ jssLayer n c.targetLayer).card) =
        q * (jssAllowed c).card -
          q * (T ∩ jssLayer n c.targetLayer).card := by
      exact Nat.mul_sub_left_distrib _ _ _
    _ ≤ q * (jssAllowed c).card - (jssAllowed c).card :=
      Nat.sub_le_sub_left hceil _
    _ = (q - 1) * (jssAllowed c).card := by
      rw [Nat.sub_mul, one_mul]

/-- Division-free product estimate for one chromatic bad event. -/
theorem card_avoidanceSpace_mul_pow_le {n q : ℕ} (hq : 0 < q)
    (i : Fin (prsLayerCount n))
    (A T : Finset (JSSVertex n)) (J : Finset (Fin (prsLayerCount n)))
    (hA : A ⊆ jssLayer n i)
    (hJheavy : J ⊆ heavyLaterLayers n q i T) :
    (avoidanceSpace A T).card * q ^ (A.card * J.card) ≤
      (jssOutcomeSpace n).card * (q - 1) ^ (A.card * J.card) := by
  classical
  let hJ : ∀ j ∈ J, i < j :=
    fun j hj ↦ (mem_heavyLaterLayers.mp (hJheavy hj)).1
  let D := avoidanceCoordinates i A J hA hJ
  have hDcard : D.card = A.card * J.card :=
    card_avoidanceCoordinates i A J hA hJ
  rw [avoidanceSpace, jssOutcomeSpace, card_finiteChoiceSpace,
    card_finiteChoiceSpace, ← hDcard]
  calc
    (∏ c, (avoidanceAllowed A T c).card) * q ^ D.card =
        (∏ c, (avoidanceAllowed A T c).card) *
          (∏ c, if c ∈ D then q else 1) := by simp
    _ = ∏ c, (avoidanceAllowed A T c).card *
          (if c ∈ D then q else 1) := by rw [Finset.prod_mul_distrib]
    _ ≤ ∏ c, (jssAllowed c).card *
          (if c ∈ D then q - 1 else 1) := by
      apply Finset.prod_le_prod'
      intro c _hc
      by_cases hcD : c ∈ D
      · simp only [hcD, if_true]
        simpa [Nat.mul_comm] using
          q_mul_card_avoidanceAllowed_le hq i A T J hA hJheavy hcD
      · simp only [hcD, if_false, Nat.mul_one]
        by_cases hcA : c.source ∈ A
        · rw [avoidanceAllowed, if_pos hcA]
          exact Finset.card_le_card Finset.sdiff_subset
        · simp [avoidanceAllowed, hcA]
    _ = (∏ c, (jssAllowed c).card) *
          (∏ c, if c ∈ D then q - 1 else 1) := by
      rw [Finset.prod_mul_distrib]
    _ = (∏ c, (jssAllowed c).card) * (q - 1) ^ D.card := by simp

/-- Bad outcomes witnessed at a fixed first layer.  The powersets enumerate
all possible source and tail pieces; the filter retains only pieces that are
large in at least `R` later layers. -/
def chromaticBadAt (n q R : ℕ) (i : Fin (prsLayerCount n)) :
    Finset (JSSOutcome n) := by
  classical
  exact (jssLayer n i).powerset.biUnion fun A ↦
    (jssStrictTail n i).powerset.biUnion fun T ↦
      if majoritySize (prsLayerSize n i) q ≤ A.card ∧
          R ≤ (heavyLaterLayers n q i T).card then
        avoidanceSpace A T
      else ∅

/-- Union of the chromatic bad events over the possible first layers. -/
def chromaticBad (n q R : ℕ) : Finset (JSSOutcome n) :=
  Finset.univ.biUnion (chromaticBadAt n q R)

/-- A proper `q`-coloring of an admissible outcome creates a chromatic bad
event, provided the construction has at least `q(R+1)` layers. -/
lemma mem_chromaticBad_of_coloring {n q R : ℕ} (hq : 0 < q)
    (hlayer : ∀ i < prsLayerCount n, 0 < prsLayerSize n i)
    (hcount : q * (R + 1) ≤ prsLayerCount n)
    (ω : JSSOutcome n) (hω : ω ∈ jssOutcomeSpace n)
    (C : (jssGraph ω hω).Coloring (Fin q)) :
    ω ∈ chromaticBad n q R := by
  classical
  have hmajority : ∀ i : Fin (prsLayerCount n),
      ∃ a : Fin q, majoritySize (prsLayerSize n i) q ≤
        (layerColorClass C i a).card :=
    fun i ↦ exists_majority_color hq hlayer C i
  choose major hmajor using hmajority
  obtain ⟨a, _ha, haCount⟩ :=
    Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
      (s := (Finset.univ : Finset (Fin (prsLayerCount n))))
      (t := (Finset.univ : Finset (Fin q))) (f := major) (n := R + 1)
      (fun _i _hi ↦ Finset.mem_univ _) ⟨⟨0, hq⟩, Finset.mem_univ _⟩
      (by simpa using hcount)
  let L : Finset (Fin (prsLayerCount n)) :=
    Finset.univ.filter fun i ↦ major i = a
  have hLcard : R + 1 ≤ L.card := by simpa [L] using haCount
  have hLne : L.Nonempty := Finset.card_pos.mp (by omega)
  let i : Fin (prsLayerCount n) := L.min' hLne
  have hiL : i ∈ L := Finset.min'_mem L hLne
  have hErase : R ≤ (L.erase i).card := by
    rw [Finset.card_erase_of_mem hiL]
    omega
  obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hErase
  let A := layerColorClass C i a
  let T := (jssStrictTail n i).filter fun v ↦ C v = a
  have hAsub : A ⊆ jssLayer n i := Finset.filter_subset _ _
  have hTsub : T ⊆ jssStrictTail n i := Finset.filter_subset _ _
  have hJlater : ∀ j ∈ J, i < j := by
    intro j hj
    have hjErase := hJsub hj
    have hjL := (Finset.mem_erase.mp hjErase).2
    have hji := (Finset.mem_erase.mp hjErase).1
    exact (Finset.min'_le L j hjL).lt_of_ne (Ne.symm hji)
  have hJheavy : J ⊆ heavyLaterLayers n q i T := by
    intro j hj
    apply mem_heavyLaterLayers.mpr
    constructor
    · exact hJlater j hj
    · have hjL := (Finset.mem_erase.mp (hJsub hj)).2
      have hmajorEq : major j = a := Finset.mem_filter.mp hjL |>.2
      have hmaj := hmajor j
      rw [hmajorEq] at hmaj
      have hpieces : layerColorClass C j a = T ∩ jssLayer n j := by
        ext v
        constructor
        · intro hv
          have hvLayer := (Finset.mem_filter.mp hv).1
          have hvColor := (Finset.mem_filter.mp hv).2
          exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
            ⟨mem_jssStrictTail.mpr (by
              simpa [mem_jssLayer_iff.mp hvLayer] using hJlater j hj),
              hvColor⟩, hvLayer⟩
        · intro hv
          have hvT := (Finset.mem_inter.mp hv).1
          have hvLayer := (Finset.mem_inter.mp hv).2
          exact Finset.mem_filter.mpr ⟨hvLayer,
            (Finset.mem_filter.mp hvT).2⟩
      calc
        majoritySize (prsLayerSize n j) q ≤
            (layerColorClass C j a).card := hmaj
        _ = (T ∩ jssLayer n j).card := congrArg Finset.card hpieces
  have hAvoid : ω ∈ avoidanceSpace A T := by
    apply mem_avoidanceSpace.mpr
    refine ⟨hω, ?_⟩
    intro c hcA
    apply Finset.mem_sdiff.mpr
    constructor
    · exact (mem_jssOutcomeSpace.mp hω) c
    · intro htargetT
      have hsourceColor : C c.source = a :=
        (Finset.mem_filter.mp hcA).2
      have htargetColor : C (ω c (Finset.mem_univ c)) = a :=
        (Finset.mem_filter.mp htargetT).2
      have hadj := jssGraph_adj_source_target ω hω c
      have hne := C.valid hadj
      apply hne
      rw [jssTarget_eq_outcome]
      exact hsourceColor.trans htargetColor.symm
  simp only [chromaticBad, Finset.mem_biUnion]
  refine ⟨i, Finset.mem_univ _, ?_⟩
  simp only [chromaticBadAt, Finset.mem_biUnion]
  refine ⟨A, Finset.mem_powerset.mpr hAsub, T,
    Finset.mem_powerset.mpr hTsub, ?_⟩
  rw [if_pos]
  · exact hAvoid
  · constructor
    · exact hmajor i |>.trans_eq (by
        have hiMajor : major i = a := (Finset.mem_filter.mp hiL).2
        simp [A, hiMajor])
    · exact hJcard ▸ Finset.card_le_card hJheavy

end

end

end

/-! ### Upstream module `ErdosProblems/Erdos641/ChromaticCounting.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Counting the chromatic obstruction

This file turns the cylinder estimate from `Chromatic.lean` into an
exponentially small relative-cardinality bound.  The repetition parameter
`20 q²` is the quantitative slack used in the JSS majority-color argument.
-/

open _root_.Finset Fintype _root_.Filter
section

open Erdos182

noncomputable section

/-- Number of later majority layers retained for one color. -/
def chromaticRepetitions (q : ℕ) : ℕ := 20 * q ^ 2

/-- Eventually every strict tail has at most as many vertices as the layer
immediately before it. -/
lemma eventually_card_jssStrictTail_le_layer :
    ∀ᶠ n : ℕ in atTop, ∀ i : Fin (prsLayerCount n),
      (jssStrictTail n i).card ≤ prsLayerSize n i := by
  filter_upwards [eventually_prsLayer_tail_le,
      eventually_four_thousand_mul_prsLayerSize_succ_le] with n htail hstep
  intro i
  rw [card_jssStrictTail]
  by_cases hi : i.val + 1 < prsLayerCount n
  · exact (htail i).trans <| by
      have hs := hstep i.val hi
      omega
  · simpa only [Finset.Ico_eq_empty hi, Finset.sum_empty] using
      Nat.zero_le (prsLayerSize n i.val)

/-- The relative size of one retained majority-color cylinder is at most
`exp (-20 b)`, where `b` is the size of its first layer. -/
lemma avoidanceSpace_ratio_le_exp_neg_twenty {n q : ℕ}
    (hq : 0 < q) (i : Fin (prsLayerCount n))
    (A T : Finset (JSSVertex n))
    (J : Finset (Fin (prsLayerCount n)))
    (hA : A ⊆ jssLayer n i)
    (hJheavy : J ⊆ heavyLaterLayers n q i T)
    (hAsize : majoritySize (prsLayerSize n i) q ≤ A.card)
    (hJsize : chromaticRepetitions q ≤ J.card)
    (hspace : (jssOutcomeSpace n).Nonempty) :
    ((avoidanceSpace A T).card : ℝ) / (jssOutcomeSpace n).card ≤
      Real.exp (-(20 * (prsLayerSize n i : ℝ))) := by
  let m := A.card * J.card
  have hcount := card_avoidanceSpace_mul_pow_le hq i A T J hA hJheavy
  have hspacepos : (0 : ℝ) < (jssOutcomeSpace n).card := by
    exact_mod_cast Finset.card_pos.mpr hspace
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqpow : (0 : ℝ) < (q : ℝ) ^ m := pow_pos hqR _
  have hcount' : (avoidanceSpace A T).card * q ^ m ≤
      (q - 1) ^ m * (jssOutcomeSpace n).card := by
    calc
      (avoidanceSpace A T).card * q ^ m ≤
          (jssOutcomeSpace n).card * (q - 1) ^ m := by
        simpa only [m] using hcount
      _ = (q - 1) ^ m * (jssOutcomeSpace n).card := Nat.mul_comm _ _
  have hratio :
      ((avoidanceSpace A T).card : ℝ) / (jssOutcomeSpace n).card ≤
        (((q - 1 : ℕ) : ℝ) / (q : ℝ)) ^ m := by
    rw [div_pow]
    rw [div_le_div_iff₀ hspacepos hqpow]
    exact_mod_cast hcount'
  have hbase : (((q - 1 : ℕ) : ℝ) / (q : ℝ)) =
      1 - 1 / (q : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    field_simp
    ring
  have hbase0 : (0 : ℝ) ≤ 1 - 1 / (q : ℝ) := by
    rw [sub_nonneg, div_le_one hqR]
    exact_mod_cast hq
  have hexp : 1 - 1 / (q : ℝ) ≤ Real.exp (-(1 / (q : ℝ))) :=
    Real.one_sub_le_exp_neg _
  have hpowexp : (1 - 1 / (q : ℝ)) ^ m ≤
      Real.exp (-(1 / (q : ℝ))) ^ m :=
    pow_le_pow_left₀ hbase0 hexp m
  have hrewrite : Real.exp (-(1 / (q : ℝ))) ^ m =
      Real.exp (-((m : ℝ) / (q : ℝ))) := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  have hbq : prsLayerSize n i ≤ q * A.card :=
    (le_mul_majoritySize hq).trans (Nat.mul_le_mul_left q hAsize)
  have hm : 20 * q * prsLayerSize n i ≤ m := by
    dsimp [m]
    dsimp [chromaticRepetitions] at hJsize
    nlinarith [Nat.mul_le_mul_left A.card hJsize,
      Nat.mul_le_mul_left (20 * q) hbq]
  have hmR : (20 : ℝ) * prsLayerSize n i ≤ (m : ℝ) / (q : ℝ) := by
    have hm' : ((20 * q * prsLayerSize n i : ℕ) : ℝ) ≤ m := by
      exact_mod_cast hm
    norm_num only [Nat.cast_mul] at hm'
    rw [le_div_iff₀ hqR]
    nlinarith
  calc
    ((avoidanceSpace A T).card : ℝ) / (jssOutcomeSpace n).card ≤
        (((q - 1 : ℕ) : ℝ) / (q : ℝ)) ^ m := hratio
    _ = (1 - 1 / (q : ℝ)) ^ m := by rw [hbase]
    _ ≤ Real.exp (-(1 / (q : ℝ))) ^ m := hpowexp
    _ = Real.exp (-((m : ℝ) / (q : ℝ))) := hrewrite
    _ ≤ Real.exp (-(20 * (prsLayerSize n i : ℝ))) := by
      exact Real.exp_le_exp.mpr (neg_le_neg hmR)

/-- One summand in the two powerset unions defining `chromaticBadAt`. -/
def chromaticPiece (n q R : ℕ) (i : Fin (prsLayerCount n))
    (A T : Finset (JSSVertex n)) : Finset (JSSOutcome n) :=
  if majoritySize (prsLayerSize n i) q ≤ A.card ∧
      R ≤ (heavyLaterLayers n q i T).card then
    avoidanceSpace A T
  else ∅

lemma chromaticBadAt_eq_biUnion_piece (n q R : ℕ)
    (i : Fin (prsLayerCount n)) :
    chromaticBadAt n q R i =
      (jssLayer n i).powerset.biUnion fun A ↦
        (jssStrictTail n i).powerset.biUnion fun T ↦
          chromaticPiece n q R i A T := by
  rfl

/-- The cardinality of `chromaticBadAt` is at most the sum of the
cardinalities of all its powerset-indexed pieces. -/
lemma card_chromaticBadAt_le_sum_piece (n q R : ℕ)
    (i : Fin (prsLayerCount n)) :
    (chromaticBadAt n q R i).card ≤
      ∑ A ∈ (jssLayer n i).powerset,
        ∑ T ∈ (jssStrictTail n i).powerset,
          (chromaticPiece n q R i A T).card := by
  classical
  rw [chromaticBadAt_eq_biUnion_piece]
  calc
    ((jssLayer n i).powerset.biUnion fun A ↦
        (jssStrictTail n i).powerset.biUnion fun T ↦
          chromaticPiece n q R i A T).card ≤
        ∑ A ∈ (jssLayer n i).powerset,
          ((jssStrictTail n i).powerset.biUnion fun T ↦
            chromaticPiece n q R i A T).card := Finset.card_biUnion_le
    _ ≤ ∑ A ∈ (jssLayer n i).powerset,
          ∑ T ∈ (jssStrictTail n i).powerset,
            (chromaticPiece n q R i A T).card := by
      apply Finset.sum_le_sum
      intro A _hA
      exact Finset.card_biUnion_le

/-- Every powerset-indexed piece has the fixed-cylinder exponential bound. -/
lemma chromaticPiece_ratio_le {n q : ℕ} (hq : 0 < q)
    (i : Fin (prsLayerCount n)) (A T : Finset (JSSVertex n))
    (hA : A ∈ (jssLayer n i).powerset)
    (hspace : (jssOutcomeSpace n).Nonempty) :
    ((chromaticPiece n q (chromaticRepetitions q) i A T).card : ℝ) /
        (jssOutcomeSpace n).card ≤
      Real.exp (-(20 * (prsLayerSize n i : ℝ))) := by
  classical
  by_cases hgood : majoritySize (prsLayerSize n i) q ≤ A.card ∧
      chromaticRepetitions q ≤ (heavyLaterLayers n q i T).card
  · rw [chromaticPiece, if_pos hgood]
    obtain ⟨J, hJsub, hJcard⟩ :=
      Finset.exists_subset_card_eq hgood.2
    exact avoidanceSpace_ratio_le_exp_neg_twenty hq i A T J
      (Finset.mem_powerset.mp hA) hJsub hgood.1 (by omega) hspace
  · rw [chromaticPiece, if_neg hgood]
    simpa using (Real.exp_pos (-(20 * (prsLayerSize n i : ℝ)))).le

/-- The number of possible pairs `(A,T)` costs at most `exp (2b)` when the
strict tail has cardinality at most the current layer. -/
lemma powerset_pair_card_le_exp_two_mul {n : ℕ}
    (i : Fin (prsLayerCount n))
    (htail : (jssStrictTail n i).card ≤ prsLayerSize n i) :
    (((jssLayer n i).powerset.card : ℕ) : ℝ) *
        (((jssStrictTail n i).powerset.card : ℕ) : ℝ) ≤
      Real.exp (2 * (prsLayerSize n i : ℝ)) := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_two.le
  have hb : (jssLayer n i).card = prsLayerSize n i := card_jssLayer n i
  rw [Finset.card_powerset, Finset.card_powerset, hb]
  norm_num only [Nat.cast_pow, Nat.cast_ofNat]
  calc
    (2 : ℝ) ^ prsLayerSize n i *
        2 ^ (jssStrictTail n i).card ≤
      Real.exp 1 ^ prsLayerSize n i *
        Real.exp 1 ^ (jssStrictTail n i).card := by
          gcongr
    _ = Real.exp ((prsLayerSize n i : ℝ) +
        (jssStrictTail n i).card) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          ring
    _ ≤ Real.exp (2 * (prsLayerSize n i : ℝ)) := by
      apply Real.exp_le_exp.mpr
      exact_mod_cast (by omega : prsLayerSize n i +
        (jssStrictTail n i).card ≤ 2 * prsLayerSize n i)

/-- A complete layer-level chromatic union bound. -/
lemma chromaticBadAt_ratio_le_exp_neg_eighteen {n q : ℕ}
    (hq : 0 < q) (i : Fin (prsLayerCount n))
    (htail : (jssStrictTail n i).card ≤ prsLayerSize n i)
    (hspace : (jssOutcomeSpace n).Nonempty) :
    ((chromaticBadAt n q (chromaticRepetitions q) i).card : ℝ) /
        (jssOutcomeSpace n).card ≤
      Real.exp (-(18 * (prsLayerSize n i : ℝ))) := by
  classical
  have hspacepos : (0 : ℝ) < (jssOutcomeSpace n).card := by
    exact_mod_cast Finset.card_pos.mpr hspace
  calc
    ((chromaticBadAt n q (chromaticRepetitions q) i).card : ℝ) /
        (jssOutcomeSpace n).card ≤
      (↑(∑ A ∈ (jssLayer n i).powerset,
        ∑ T ∈ (jssStrictTail n i).powerset,
          (chromaticPiece n q (chromaticRepetitions q) i A T).card) : ℝ) /
            (jssOutcomeSpace n).card := by
              apply div_le_div_of_nonneg_right _ hspacepos.le
              exact_mod_cast card_chromaticBadAt_le_sum_piece n q
                (chromaticRepetitions q) i
    _ = ∑ A ∈ (jssLayer n i).powerset,
          ∑ T ∈ (jssStrictTail n i).powerset,
            ((chromaticPiece n q (chromaticRepetitions q) i A T).card : ℝ) /
              (jssOutcomeSpace n).card := by
      norm_num only [Nat.cast_sum]
      simp_rw [Finset.sum_div]
    _ ≤ ∑ _A ∈ (jssLayer n i).powerset,
          ∑ _T ∈ (jssStrictTail n i).powerset,
            Real.exp (-(20 * (prsLayerSize n i : ℝ))) := by
      apply Finset.sum_le_sum
      intro A hA
      apply Finset.sum_le_sum
      intro T _hT
      exact chromaticPiece_ratio_le hq i A T hA hspace
    _ = (((jssLayer n i).powerset.card : ℕ) : ℝ) *
          (((jssStrictTail n i).powerset.card : ℕ) : ℝ) *
            Real.exp (-(20 * (prsLayerSize n i : ℝ))) := by
      simp
      ring
    _ ≤ Real.exp (2 * (prsLayerSize n i : ℝ)) *
          Real.exp (-(20 * (prsLayerSize n i : ℝ))) := by
      gcongr
      exact powerset_pair_card_le_exp_two_mul i htail
    _ = Real.exp (-(18 * (prsLayerSize n i : ℝ))) := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- Reversing a positive strictly decreasing natural sequence bounds its
`j`-th term below by `j+1`. -/
lemma reverse_lower_of_strict_decrease {L : ℕ} (b : ℕ → ℕ)
    (hpos : ∀ i < L, 0 < b i)
    (hstep : ∀ i, i + 1 < L → b (i + 1) < b i) :
    ∀ j : Fin L, j.val + 1 ≤ b (Fin.rev j).val := by
  intro j
  have haux : ∀ d, d < L → d + 1 ≤ b (L - 1 - d) := by
    intro d
    induction d with
    | zero =>
        intro hL
        have hp := hpos (L - 1) (by omega)
        simpa only [Nat.zero_add, Nat.sub_zero] using
          (show 1 ≤ b (L - 1) by omega)
    | succ d ih =>
        intro hd
        have hi := ih (by omega)
        have hs := hstep (L - 1 - (d + 1)) (by omega)
        have heq : L - 1 - (d + 1) + 1 = L - 1 - d := by omega
        rw [heq] at hs
        omega
  have hj := haux j.val j.isLt
  change j.val + 1 ≤ b (L - (j.val + 1))
  rw [show L - (j.val + 1) = L - 1 - j.val by omega]
  exact hj

/-- Under the PRS separation estimate, the layer sizes are strictly
decreasing throughout the active range. -/
lemma prsLayerSize_strict_decrease {n : ℕ}
    (hlayer : ∀ i < prsLayerCount n, 0 < prsLayerSize n i)
    (hseparate : ∀ i, i + 1 < prsLayerCount n →
      4000 * prsLayerSize n (i + 1) ≤ prsLayerSize n i) :
    ∀ i, i + 1 < prsLayerCount n →
      prsLayerSize n (i + 1) < prsLayerSize n i := by
  intro i hi
  have hp := hlayer (i + 1) hi
  have hs := hseparate i hi
  omega

/-- The union of all chromatic bad layers has relative cardinality less
than one quarter. -/
lemma chromaticBad_ratio_lt_one_quarter {n q : ℕ} (hq : 0 < q)
    (hlayer : ∀ i < prsLayerCount n, 0 < prsLayerSize n i)
    (hseparate : ∀ i, i + 1 < prsLayerCount n →
      4000 * prsLayerSize n (i + 1) ≤ prsLayerSize n i)
    (htail : ∀ i : Fin (prsLayerCount n),
      (jssStrictTail n i).card ≤ prsLayerSize n i)
    (hspace : (jssOutcomeSpace n).Nonempty) :
    ((chromaticBad n q (chromaticRepetitions q)).card : ℝ) /
        (jssOutcomeSpace n).card < 1 / 4 := by
  classical
  let L := prsLayerCount n
  have hspacepos : (0 : ℝ) < (jssOutcomeSpace n).card := by
    exact_mod_cast Finset.card_pos.mpr hspace
  have hcard : (chromaticBad n q (chromaticRepetitions q)).card ≤
      ∑ i : Fin L, (chromaticBadAt n q (chromaticRepetitions q) i).card := by
    simpa [chromaticBad, L] using
      (Finset.card_biUnion_le :
        ((Finset.univ : Finset (Fin L)).biUnion
          (chromaticBadAt n q (chromaticRepetitions q))).card ≤
        ∑ i : Fin L, (chromaticBadAt n q (chromaticRepetitions q) i).card)
  have hreverse : ∀ j : Fin L, j.val + 1 ≤
      prsLayerSize n (Fin.rev j).val :=
    reverse_lower_of_strict_decrease (fun i ↦ prsLayerSize n i)
      hlayer (prsLayerSize_strict_decrease hlayer hseparate)
  have hhalf : Real.exp (-(36 / 2 : ℝ)) ≤ 1 / 2 := by
    calc
      Real.exp (-(36 / 2 : ℝ)) = Real.exp (-18) := by norm_num
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by norm_num)
      _ ≤ 0.3678794412 := Real.exp_neg_one_lt_d9.le
      _ ≤ 1 / 2 := by norm_num
  have hsmall : 2 * Real.exp (-18) < (1 / 4 : ℝ) := by
    have he : (8 : ℝ) < Real.exp 3 := by
      calc
        (8 : ℝ) = 2 ^ (3 : ℕ) := by norm_num
        _ < Real.exp 1 ^ (3 : ℕ) := by
          exact pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by norm_num)
        _ = Real.exp 3 := by
          rw [← Real.exp_nat_mul]
          norm_num
    have heneg : Real.exp (-18) ≤ Real.exp (-3) :=
      Real.exp_le_exp.mpr (by norm_num)
    have heinv : Real.exp (-3) < (1 / 8 : ℝ) := by
      rw [Real.exp_neg]
      simpa [one_div] using
        (one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 8) he)
    nlinarith
  calc
    ((chromaticBad n q (chromaticRepetitions q)).card : ℝ) /
        (jssOutcomeSpace n).card ≤
      (↑(∑ i : Fin L,
        (chromaticBadAt n q (chromaticRepetitions q) i).card) : ℝ) /
          (jssOutcomeSpace n).card := by
            apply div_le_div_of_nonneg_right _ hspacepos.le
            exact_mod_cast hcard
    _ = ∑ i : Fin L,
          ((chromaticBadAt n q (chromaticRepetitions q) i).card : ℝ) /
            (jssOutcomeSpace n).card := by
      norm_num only [Nat.cast_sum]
      simp_rw [Finset.sum_div]
    _ ≤ ∑ i : Fin L,
          Real.exp (-(18 * (prsLayerSize n i : ℝ))) := by
      apply Finset.sum_le_sum
      intro i _hi
      exact chromaticBadAt_ratio_le_exp_neg_eighteen hq i (htail i) hspace
    _ = ∑ j : Fin L,
          Real.exp (-(18 * (prsLayerSize n (Fin.rev j) : ℝ))) := by
      exact (Equiv.sum_comp Fin.revPerm
        (fun i : Fin L ↦ Real.exp (-(18 * (prsLayerSize n i : ℝ))))).symm
    _ ≤ ∑ j : Fin L, Real.exp (-(18 * ((j.val + 1 : ℕ) : ℝ))) := by
      apply Finset.sum_le_sum
      intro j _hj
      apply Real.exp_le_exp.mpr
      exact neg_le_neg (mul_le_mul_of_nonneg_left
        (by exact_mod_cast hreverse j) (by norm_num))
    _ = ∑ x ∈ Finset.range L,
          Real.exp (-(((x + 1 : ℕ) : ℝ) * 36 / 2)) := by
      calc
        (∑ j : Fin L, Real.exp (-(18 * ((j.val + 1 : ℕ) : ℝ)))) =
            ∑ x ∈ Finset.range L,
              Real.exp (-(18 * ((x + 1 : ℕ) : ℝ))) :=
          Fin.sum_univ_eq_sum_range
            (fun x : ℕ ↦ Real.exp (-(18 * ((x + 1 : ℕ) : ℝ)))) L
        _ = ∑ x ∈ Finset.range L,
              Real.exp (-(((x + 1 : ℕ) : ℝ) * 36 / 2)) := by
          apply Finset.sum_congr rfl
          intro x _hx
          congr 1
          push_cast
          ring
    _ ≤ 2 * Real.exp (-(36 / 2 : ℝ)) :=
      sum_exp_neg_succ_mul_half_le L 36 hhalf
    _ = 2 * Real.exp (-18) := by norm_num
    _ < 1 / 4 := hsmall

end

end

end

/-! ### Upstream module `ErdosProblems/Erdos641/Combined.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Simultaneously avoiding the two JSS obstructions

The dense-prefix demand cylinders use less than one half of the finite
sample space, while the chromatic cylinders use less than one quarter.
Their union therefore cannot cover the sample space.
-/

open _root_.Finset Fintype _root_.Filter
section

open Erdos182

noncomputable section

section
open Classical

/-- The demand family used at a shifted layer and a positive candidate-set
size `z+1`. -/
def jssDenseDemandFamily {n : ℕ} (default : JSSOutcome n)
    (j : Fin (prsLayerCount n - 1)) (z : Fin (prsBadCutoff n j))
    (S : Finset (JSSVertex n)) :
    Finset (CoordinateDemand (JSSCoordinate n) (JSSVertex n)) :=
  prefixJSSCoordinateDemands default (jssSuccessorLayer j)
    (prsBadEdgeCount (z.val + 1)) S

/-- One dense-prefix cylinder union, intersected with the admissible sample
space so that its relative cardinality has the intended denominator. -/
def jssDenseDemandBad {n : ℕ} (default : JSSOutcome n)
    (j : Fin (prsLayerCount n - 1)) (z : Fin (prsBadCutoff n j)) :
    Finset (JSSOutcome n) :=
  jssOutcomeSpace n ∩
    prsDemandUnion jssAllowed (z.val + 1)
      (jssDenseDemandFamily default j z)

/-- Union of all shifted-layer dense-prefix demand events. -/
def jssDenseDemandBadUnion {n : ℕ} (default : JSSOutcome n) :
    Finset (JSSOutcome n) :=
  (Finset.univ : Finset
    (PRSBadIndex (prsLayerCount n - 1) (prsBadCutoff n))).biUnion
      fun e ↦ jssDenseDemandBad default e.1 e.2

/-- The PRS geometric error is eventually smaller than one half. -/
lemma eventually_prs_error_lt_half :
    ∀ᶠ n : ℕ in atTop,
      2 * (prsLayerCount n : ℝ) * Real.exp (-(prsY n / 2)) < 1 / 2 := by
  have hdecay : Tendsto
      (fun x : ℝ ↦ 2 * (x ^ (1 : ℝ) * Real.exp (-(1 / 2 : ℝ) * x)))
      atTop (nhds 0) := by
    have htwo : Tendsto (fun _ : ℝ ↦ (2 : ℝ)) atTop (nhds 2) :=
      tendsto_const_nhds
    simpa using htwo.mul
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1 / 2) (by norm_num))
  have hcomp : Tendsto
      (fun n : ℕ ↦ 2 * prsY n * Real.exp (-(prsY n / 2)))
      atTop (nhds 0) := by
    have heq :
        (fun n : ℕ ↦ 2 * prsY n * Real.exp (-(prsY n / 2))) =
          (fun n : ℕ ↦ 2 * (prsY n ^ (1 : ℝ) *
            Real.exp (-(1 / 2 : ℝ) * prsY n))) := by
      funext n
      rw [Real.rpow_one]
      rw [show -(prsY n / 2) = -(1 / 2 : ℝ) * prsY n by ring]
      ring
    rw [heq]
    change Tendsto
      ((fun x : ℝ ↦ 2 * (x ^ (1 : ℝ) *
        Real.exp (-(1 / 2 : ℝ) * x))) ∘ prsY) atTop (nhds 0)
    exact hdecay.comp tendsto_prsY_atTop
  have hevent : ∀ᶠ n : ℕ in atTop,
      2 * prsY n * Real.exp (-(prsY n / 2)) < 1 / 2 :=
    hcomp.eventually (Iio_mem_nhds (by norm_num))
  have hLtop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hevent, hLtop.eventually_ge_atTop 1] with n hsmall hL
  have hC := prsLayerCount_le_prsY hL
  have hnonneg : 0 ≤ Real.exp (-(prsY n / 2)) := (Real.exp_pos _).le
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hC (by norm_num : (0 : ℝ) ≤ 2)) hnonneg)
    hsmall

/-- Quantitative relative-cardinality estimate for one shifted dense-demand
event. -/
lemma jssDenseDemandBad_ratio_le {n : ℕ} (default : JSSOutcome n)
    (hcard : Fintype.card (JSSVertex n) ≤ n)
    (hlayer : ∀ i < prsLayerCount n, 0 < prsLayerSize n i)
    (hseparate : ∀ i, i + 1 < prsLayerCount n →
      4000 * prsLayerSize n (i + 1) ≤ prsLayerSize n i)
    (honeEvent : ∀ i, 1 ≤ i → i < prsLayerCount n →
      ∀ x, 1 ≤ x → x ≤ 1000 * prsLayerSize n i →
        (n.choose x : ℝ) *
            ((x.choose 2).choose (prsBadEdgeCount x) : ℝ) /
              (prsLayerSize n (i - 1) : ℝ) ^ prsBadEdgeCount x ≤
          Real.exp (-(x : ℝ) * prsY n / 2))
    (hspace : (jssOutcomeSpace n).Nonempty)
    (j : Fin (prsLayerCount n - 1)) (z : Fin (prsBadCutoff n j)) :
    ((jssDenseDemandBad default j z).card : ℝ) /
        (jssOutcomeSpace n).card ≤
      Real.exp (-((((z : ℕ) + 1 : ℕ) : ℝ) * prsY n / 2)) := by
  classical
  let x := z.val + 1
  let r := prsBadEdgeCount x
  let b := prsLayerSize n j.val
  let family : Finset (JSSVertex n) →
      Finset (CoordinateDemand (JSSCoordinate n) (JSSVertex n)) :=
    jssDenseDemandFamily default j z
  have hfamily : ∀ S ∈ (Finset.univ : Finset (JSSVertex n)).powersetCard x,
      (family S).card ≤ (x.choose 2).choose r := by
    intro S hS
    have hScard := (Finset.mem_powersetCard.mp hS).2
    by_cases hprefix : S ⊆ jssPrefix n (jssSuccessorLayer j)
    · simpa [family, jssDenseDemandFamily,
        prefixJSSCoordinateDemands, hprefix, x, r, hScard] using
        card_candidateJSSCoordinateDemands_le_choose default S
          (prsBadEdgeCount x)
    · simp [family, jssDenseDemandFamily,
        prefixJSSCoordinateDemands, hprefix]
  have hdemandCard : ∀ S ∈
      (Finset.univ : Finset (JSSVertex n)).powersetCard x,
      ∀ d ∈ family S, d.coords.card = r := by
    intro S hS d hd
    have hScard := (Finset.mem_powersetCard.mp hS).2
    simpa [family, jssDenseDemandFamily, x, r, hScard] using
      coords_card_of_mem_prefixJSSCoordinateDemands default
        (jssSuccessorLayer j) S (prsBadEdgeCount x) hd
  have hlower : ∀ S ∈
      (Finset.univ : Finset (JSSVertex n)).powersetCard x,
      ∀ d ∈ family S, ∀ c ∈ d.coords, b ≤ (jssAllowed c).card := by
    intro S hS d hd c hc
    have hScard := (Finset.mem_powersetCard.mp hS).2
    apply allowed_card_lower_of_mem_prefixJSSCoordinateDemands default
      (jssSuccessorLayer j) S (prsBadEdgeCount x)
      (prsLayerSize n j.val) (fun k hk ↦ ?_) (by
        simpa [family, jssDenseDemandFamily, x, r, hScard] using hd) hc
    have hk' : k.val < j.val + 1 := by
      change k.val < (jssSuccessorLayer j).val at hk
      simpa using hk
    have hmono : prsLayerSize n k.val ≥ prsLayerSize n j.val :=
      prsLayerSize_antitone_below
        (fun a ha ↦ by
          have hs := hseparate a ha
          omega)
        (Nat.le_of_lt_succ hk') (by omega)
    exact hmono
  have hraw := card_bad_candidate_sets_mul_pow_le
    jssAllowed x r b family hfamily hdemandCard hlower
  have hcount : (jssDenseDemandBad default j z).card * b ^ r ≤
      (Fintype.card (JSSVertex n)).choose x * (x.choose 2).choose r *
        (jssOutcomeSpace n).card := by
    calc
      (jssDenseDemandBad default j z).card * b ^ r ≤
          (prsDemandUnion jssAllowed x family).card * b ^ r := by
        apply Nat.mul_le_mul_right
        apply Finset.card_le_card
        change jssOutcomeSpace n ∩ prsDemandUnion jssAllowed x family ⊆
          prsDemandUnion jssAllowed x family
        exact Finset.inter_subset_right
      _ ≤ (Fintype.card (JSSVertex n)).choose x *
          (x.choose 2).choose r * (jssOutcomeSpace n).card := by
        simpa [prsDemandUnion, jssOutcomeSpace, jssDenseDemandBad,
          family, x, r, b] using hraw
  have hbpos : 0 < b := hlayer j.val (by omega)
  have hspacepos : (0 : ℝ) < (jssOutcomeSpace n).card := by
    exact_mod_cast Finset.card_pos.mpr hspace
  have hdenompos : (0 : ℝ) < (b : ℝ) ^ r := by
    positivity
  have hratio :
      ((jssDenseDemandBad default j z).card : ℝ) /
          (jssOutcomeSpace n).card ≤
        ((Fintype.card (JSSVertex n)).choose x *
            (x.choose 2).choose r : ℕ) / (b : ℝ) ^ r := by
    rw [div_le_div_iff₀ hspacepos hdenompos]
    norm_num only [Nat.cast_mul, Nat.cast_pow]
    exact_mod_cast (by simpa [Nat.mul_assoc, Nat.mul_comm,
      Nat.mul_left_comm] using hcount)
  have hj : j.val + 1 < prsLayerCount n := by omega
  have hz : x ≤ 1000 * prsLayerSize n (j.val + 1) := by
    dsimp [x]
    exact z.isLt
  have hone := honeEvent (j.val + 1) (by omega) hj x (by omega) hz
  have hcoeff :
      ((Fintype.card (JSSVertex n)).choose x *
          (x.choose 2).choose r : ℕ) / (b : ℝ) ^ r ≤
        Real.exp (-((x : ℝ) * prsY n / 2)) := by
    norm_num only [Nat.cast_mul, Nat.cast_pow]
    calc
      ((Fintype.card (JSSVertex n)).choose x : ℝ) *
            ((x.choose 2).choose r : ℝ) / (b : ℝ) ^ r ≤
          (n.choose x : ℝ) * ((x.choose 2).choose r : ℝ) /
            (b : ℝ) ^ r := by
        gcongr
      _ ≤ Real.exp (-(x : ℝ) * prsY n / 2) := by
        simpa [x, r, b] using hone
      _ = Real.exp (-((x : ℝ) * prsY n / 2)) := by
        congr 1
        ring
  exact hratio.trans (by simpa [x] using hcoeff)

/-- The union of every dense-prefix demand event occupies less than one half
of the admissible sample space. -/
lemma jssDenseDemandBadUnion_ratio_lt_half {n : ℕ}
    (default : JSSOutcome n)
    (hcard : Fintype.card (JSSVertex n) ≤ n)
    (hcount : 2 ≤ prsLayerCount n)
    (hlayer : ∀ i < prsLayerCount n, 0 < prsLayerSize n i)
    (hseparate : ∀ i, i + 1 < prsLayerCount n →
      4000 * prsLayerSize n (i + 1) ≤ prsLayerSize n i)
    (honeEvent : ∀ i, 1 ≤ i → i < prsLayerCount n →
      ∀ x, 1 ≤ x → x ≤ 1000 * prsLayerSize n i →
        (n.choose x : ℝ) *
            ((x.choose 2).choose (prsBadEdgeCount x) : ℝ) /
              (prsLayerSize n (i - 1) : ℝ) ^ prsBadEdgeCount x ≤
          Real.exp (-(x : ℝ) * prsY n / 2))
    (herror : 2 * (prsLayerCount n : ℝ) *
      Real.exp (-(prsY n / 2)) < 1 / 2)
    (hspace : (jssOutcomeSpace n).Nonempty) :
    ((jssDenseDemandBadUnion default).card : ℝ) /
        (jssOutcomeSpace n).card < 1 / 2 := by
  classical
  let L := prsLayerCount n - 1
  let cutoff : Fin L → ℕ := prsBadCutoff n
  let event : PRSBadIndex L cutoff → Finset (JSSOutcome n) :=
    fun e ↦ jssDenseDemandBad default e.1 e.2
  have hspacepos : (0 : ℝ) < (jssOutcomeSpace n).card := by
    exact_mod_cast Finset.card_pos.mpr hspace
  have hcardUnion : (jssDenseDemandBadUnion default).card ≤
      ∑ e : PRSBadIndex L cutoff, (event e).card := by
    simpa [jssDenseDemandBadUnion, event, L, cutoff] using
      (Finset.card_biUnion_le :
        ((Finset.univ : Finset (PRSBadIndex L cutoff)).biUnion event).card ≤
          ∑ e : PRSBadIndex L cutoff, (event e).card)
  have hhalf : Real.exp (-(prsY n / 2)) ≤ (1 / 2 : ℝ) := by
    have hcountR : (2 : ℝ) ≤ prsLayerCount n := by exact_mod_cast hcount
    have hmul : 2 * 2 * Real.exp (-(prsY n / 2)) ≤
        2 * (prsLayerCount n : ℝ) * Real.exp (-(prsY n / 2)) := by
      gcongr
    linarith [Real.exp_pos (-(prsY n / 2))]
  calc
    ((jssDenseDemandBadUnion default).card : ℝ) /
        (jssOutcomeSpace n).card ≤
      (↑(∑ e : PRSBadIndex L cutoff, (event e).card) : ℝ) /
        (jssOutcomeSpace n).card := by
          apply div_le_div_of_nonneg_right _ hspacepos.le
          exact_mod_cast hcardUnion
    _ = ∑ e : PRSBadIndex L cutoff,
          ((event e).card : ℝ) / (jssOutcomeSpace n).card := by
      norm_num only [Nat.cast_sum]
      simp_rw [Finset.sum_div]
    _ = ∑ j : Fin L, ∑ z : Fin (cutoff j),
          ((jssDenseDemandBad default j z).card : ℝ) /
            (jssOutcomeSpace n).card := by
      rw [Fintype.sum_sigma]
    _ ≤ ∑ _j : Fin L, 2 * Real.exp (-(prsY n / 2)) := by
      apply Finset.sum_le_sum
      intro j _hj
      calc
        (∑ z : Fin (cutoff j),
            ((jssDenseDemandBad default j z).card : ℝ) /
              (jssOutcomeSpace n).card) ≤
          ∑ z : Fin (cutoff j),
            Real.exp (-((((z : ℕ) + 1 : ℕ) : ℝ) * prsY n / 2)) := by
              apply Finset.sum_le_sum
              intro z _hz
              exact jssDenseDemandBad_ratio_le default hcard hlayer hseparate
                honeEvent hspace j z
        _ = ∑ x ∈ Finset.range (cutoff j),
            Real.exp (-(((x + 1 : ℕ) : ℝ) * prsY n / 2)) := by
              exact Fin.sum_univ_eq_sum_range
                (fun x : ℕ ↦ Real.exp
                  (-(((x + 1 : ℕ) : ℝ) * prsY n / 2))) (cutoff j)
        _ ≤ 2 * Real.exp (-(prsY n / 2)) :=
          sum_exp_neg_succ_mul_half_le (cutoff j) (prsY n) hhalf
    _ = 2 * (L : ℝ) * Real.exp (-(prsY n / 2)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    _ ≤ 2 * (prsLayerCount n : ℝ) * Real.exp (-(prsY n / 2)) := by
      gcongr
      exact_mod_cast Nat.sub_le (prsLayerCount n) 1
    _ < 1 / 2 := herror

/-- For every positive number of colors, sufficiently large JSS instances
contain an admissible outcome which is both 4-regular-subgraph-free and not
colorable with those colors. -/
theorem eventually_exists_regularFree_not_colorable (q : ℕ) (hq : 0 < q) :
    ∀ᶠ n : ℕ in atTop, ∃ ω : JSSOutcome n,
      ∃ hω : ω ∈ jssOutcomeSpace n,
        IsRegularSubgraphFree (jssGraph ω hω) 4 ∧
          ¬ Nonempty ((jssGraph ω hω).Coloring (Fin q)) := by
  filter_upwards [eventually_two_le_prsLayerCount,
      eventually_prsLayerSize_bounds, eventually_card_JSSVertex_le,
      eventually_four_thousand_mul_prsLayerSize_succ_le,
      eventually_prsLayer_tail_le, eventually_card_jssStrictTail_le_layer,
      eventually_prs_error_lt_half, eventually_prs_badEvent_choose_bound,
      tendsto_prsLayerCount_atTop.eventually_ge_atTop
        (q * (chromaticRepetitions q + 1))] with
      n hcount hlayerBounds hcard hseparate htail htailCard herror
        honeEvent hcolorCount
  classical
  have hlayer : ∀ i < prsLayerCount n, 0 < prsLayerSize n i :=
    fun i hi ↦ (hlayerBounds i hi).1
  have hallowed : ∀ c : JSSCoordinate n, (jssAllowed c).Nonempty := by
    intro c
    apply Finset.card_pos.mp
    rw [card_jssAllowed]
    exact hlayer c.targetLayer c.targetLayer.isLt
  choose target htarget using hallowed
  let default : JSSOutcome n := fun c _hc ↦ target c
  have hdefault : default ∈ jssOutcomeSpace n := by
    rw [mem_jssOutcomeSpace]
    intro c
    exact htarget c
  have hspace : (jssOutcomeSpace n).Nonempty := ⟨default, hdefault⟩
  have hdense := jssDenseDemandBadUnion_ratio_lt_half default hcard hcount
    hlayer hseparate honeEvent herror hspace
  have hchrom := chromaticBad_ratio_lt_one_quarter hq hlayer hseparate
    htailCard hspace
  let bad : Finset (JSSOutcome n) :=
    jssDenseDemandBadUnion default ∪
      chromaticBad n q (chromaticRepetitions q)
  have hspacepos : (0 : ℝ) < (jssOutcomeSpace n).card := by
    exact_mod_cast Finset.card_pos.mpr hspace
  have hbadRatio : (bad.card : ℝ) / (jssOutcomeSpace n).card < 1 := by
    calc
      (bad.card : ℝ) / (jssOutcomeSpace n).card ≤
          (((jssDenseDemandBadUnion default).card +
            (chromaticBad n q (chromaticRepetitions q)).card : ℕ) : ℝ) /
              (jssOutcomeSpace n).card := by
        apply div_le_div_of_nonneg_right _ hspacepos.le
        exact_mod_cast (Finset.card_union_le
          (jssDenseDemandBadUnion default)
          (chromaticBad n q (chromaticRepetitions q)))
      _ = ((jssDenseDemandBadUnion default).card : ℝ) /
            (jssOutcomeSpace n).card +
          ((chromaticBad n q (chromaticRepetitions q)).card : ℝ) /
            (jssOutcomeSpace n).card := by
        norm_num only [Nat.cast_add]
        ring
      _ < 1 / 2 + 1 / 4 := add_lt_add hdense hchrom
      _ < 1 := by norm_num
  have hbadCard : bad.card < (jssOutcomeSpace n).card := by
    rw [div_lt_one hspacepos] at hbadRatio
    exact_mod_cast hbadRatio
  have hnsub : ¬ jssOutcomeSpace n ⊆ bad := by
    intro hsub
    exact (Nat.not_lt_of_ge (Finset.card_le_card hsub)) hbadCard
  obtain ⟨ω, hω, hωbad⟩ : ∃ ω, ω ∈ jssOutcomeSpace n ∧ ω ∉ bad := by
    by_contra hnone
    apply hnsub
    intro ω hω
    by_contra hnot
    exact hnone ⟨ω, hω, hnot⟩
  have havoidDemand : ∀ (j : Fin (prsLayerCount n - 1))
      (z : Fin (prsBadCutoff n j)),
      ω ∉ prsDemandUnion jssAllowed (z.val + 1)
        (jssDenseDemandFamily default j z) := by
    intro j z hmem
    apply hωbad
    apply Finset.mem_union_left
    rw [jssDenseDemandBadUnion]
    apply Finset.mem_biUnion.mpr
    refine ⟨⟨j, z⟩, Finset.mem_univ _, ?_⟩
    exact Finset.mem_inter.mpr ⟨hω, hmem⟩
  have havoidDense : ∀ j : Fin (prsLayerCount n - 1),
      ¬ DenseJSSPrefixBadAt (jssGraph ω hω) (jssSuccessorLayer j) := by
    intro j hbadDense
    obtain ⟨x, hx, hxcut, hxmem⟩ :=
      mem_prsDemandUnion_of_denseJSSPrefixBadAt ω default hω
        (jssSuccessorLayer j) hbadDense
    have hxcut' : x ≤ 1000 * prsLayerSize n (j.val + 1) := by
      simpa using hxcut
    let z : Fin (prsBadCutoff n j) := ⟨x - 1, by
      rw [prsBadCutoff]
      omega⟩
    apply havoidDemand j z
    have hz : z.val + 1 = x := by
      dsimp [z]
      omega
    change ω ∈ prsDemandUnion jssAllowed (z.val + 1)
      (fun S ↦ prefixJSSCoordinateDemands default (jssSuccessorLayer j)
        (prsBadEdgeCount (z.val + 1)) S)
    rw [hz]
    exact hxmem
  have hregular : IsRegularSubgraphFree (jssGraph ω hω) 4 :=
    isRegularSubgraphFree_four_of_avoids_dense hcount htail ω hω havoidDense
  have hnotColor : ¬ Nonempty ((jssGraph ω hω).Coloring (Fin q)) := by
    rintro ⟨C⟩
    apply hωbad
    apply Finset.mem_union_right
    exact mem_chromaticBad_of_coloring hq hlayer hcolorCount ω hω C
  exact ⟨ω, hω, hregular, hnotColor⟩

end

end

end

end

/-! ### Upstream module `ErdosProblems/Erdos641.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/- Original license: Apache 2.0. Note: This file has been modified. -/
/-
This is a Lean formalization of a solution to Erdős Problem 641.
https://www.erdosproblems.com/forum/thread/641

Informal authors:
- Barnabás Janzer
- Richard Steiner
- Benny Sudakov

Formal authors:
- Codex
- GPT-5.6 Sol

URLs:
- https://github.com/plby/lean-proofs/blob/main/ErdosProblems/Erdos641.md
-/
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
# Erdős Problem 641

Erdős and Hajnal asked whether sufficiently large chromatic number forces,
for every `r`, `r` pairwise edge-disjoint cycles on one common vertex set.
Janzer, Steiner and Sudakov disproved this already for `r = 2`: there are
finite graphs of arbitrarily large chromatic number with no nonempty
`4`-regular subgraph.

This file uses the literal common-vertex-set formulation.  A cycle is a
connected `2`-regular graph on `Fin m`; one injective graph homomorphism embeds
the union of all the cycles into the ambient graph.  Thus all cycles use the
same `m` ambient vertices, and lattice-disjointness says that their edge sets
are pairwise disjoint.
-/

open _root_.Finset Fintype _root_.Filter
section

open _root_.SimpleGraph
open Erdos182

open scoped Classical in
/-- A finite cycle, expressed as a connected `2`-regular graph. -/
def IsCycleGraph {V : Type*} [Fintype V] (C : SimpleGraph V) : Prop :=
  C.Connected ∧ C.IsRegularOfDegree 2

/-- `G` has `r` pairwise edge-disjoint cycles on one common vertex set.

The common set is labelled by `Fin m`.  The single copy of the supremum in
`G` forces every cycle to use the same vertex injection into `G`. -/
def HasCommonVertexCycles {V : Type*} [Fintype V]
    (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧
    ∃ C : Fin r → SimpleGraph (Fin m),
      (∀ i, IsCycleGraph (C i)) ∧
      (∀ ⦃i j : Fin r⦄, i ≠ j → Disjoint (C i) (C j)) ∧
      Nonempty (SimpleGraph.Copy (⨆ i, C i) G)

/-- The proposed positive answer to Erdős Problem 641. -/
def ErdosHajnalProperty (F : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      (F r : ℕ∞) ≤ G.chromaticNumber → HasCommonVertexCycles G r

/-- Restrict a copy of an indexed supremum to the supremum of two selected
members. -/
def copySupPair {V W : Type*} {r : ℕ} {A : Fin r → SimpleGraph V}
    {G : SimpleGraph W} (i j : Fin r)
    (f : SimpleGraph.Copy (⨆ t, A t) G) :
    SimpleGraph.Copy (A i ⊔ A j) G where
  toHom :=
    { toFun := f
      map_rel' := by
        intro a b hab
        rw [SimpleGraph.sup_adj] at hab
        apply f.toHom.map_rel
        rw [SimpleGraph.iSup_adj]
        exact hab.elim (fun h ↦ ⟨i, h⟩) (fun h ↦ ⟨j, h⟩) }
  injective' := f.injective

open scoped Classical in
/-- Two edge-disjoint `2`-regular graphs on the same nonempty vertex set
have a `4`-regular union. -/
lemma isRegularOfDegree_four_sup {m : ℕ}
    {C D : SimpleGraph (Fin m)}
    (hC : C.IsRegularOfDegree 2) (hD : D.IsRegularOfDegree 2)
    (hCD : Disjoint C D) :
    (C ⊔ D).IsRegularOfDegree 4 := by
  classical
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_sup_of_disjoint (v := v) hCD]
  simp only [Finset.card_disjUnion, SimpleGraph.card_neighborFinset_eq_degree,
    hC v, hD v]

/-- The union of two common-support edge-disjoint cycles is a nonempty
`4`-regular subgraph of the ambient graph. -/
theorem containsRegularSubgraph_four_of_commonVertexCycles
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : HasCommonVertexCycles G 2) :
    ContainsRegularSubgraph G 4 := by
  classical
  obtain ⟨m, hm, C, hcycle, hdis, hf⟩ := h
  obtain ⟨f⟩ := hf
  let i0 : Fin 2 := 0
  let i1 : Fin 2 := 1
  have hi : i0 ≠ i1 := by decide
  have hreg : (C i0 ⊔ C i1).IsRegularOfDegree 4 :=
    isRegularOfDegree_four_sup (hcycle i0).2 (hcycle i1).2 (hdis hi)
  have hsupp : (C i0 ⊔ C i1).support.Nonempty := by
    let v : Fin m := ⟨0, hm⟩
    refine ⟨v, ?_⟩
    rw [← SimpleGraph.degree_pos_iff_mem_support, hreg v]
    norm_num
  have hsmall : ContainsRegularSubgraph (C i0 ⊔ C i1) 4 :=
    Erdos182.BipartiteGraph.containsRegularSubgraph_of_regular_support_mono
      le_rfl hsupp
      (fun v _hv ↦ by
        rw [← Set.fintypeCard_eq_ncard, SimpleGraph.card_neighborSet_eq_degree]
        exact hreg v)
  exact Erdos182.BipartiteGraph.containsRegularSubgraph_of_copy
    (copySupPair i0 i1 f) hsmall

/-- A `4`-regular-subgraph-free graph has no two edge-disjoint cycles on a
common vertex set. -/
lemma not_hasCommonVertexCycles_of_four_free
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsRegularSubgraphFree G 4) :
    ¬ HasCommonVertexCycles G 2 := by
  intro h
  exact hG (containsRegularSubgraph_four_of_commonVertexCycles h)

/-- JSS counterexamples have arbitrarily large chromatic number while
remaining free of nonempty `4`-regular subgraphs. -/
theorem exists_four_regular_free_high_chromatic (k : ℕ) :
    ∃ n : ℕ, ∃ ω : JSSOutcome n, ∃ hω : ω ∈ jssOutcomeSpace n,
      (k : ℕ∞) ≤ (jssGraph ω hω).chromaticNumber ∧
        IsRegularSubgraphFree (jssGraph ω hω) 4 := by
  let q := max 1 k
  have hq : 0 < q := by simp [q]
  obtain ⟨n, ω, hω, hfree, hnotColor⟩ :=
    (eventually_exists_regularFree_not_colorable q hq).exists
  have hchi : ((q + 1 : ℕ) : ℕ∞) ≤
      (jssGraph ω hω).chromaticNumber := by
    apply SimpleGraph.le_chromaticNumber_iff_coloring.mpr
    intro m C
    by_contra hm
    apply hnotColor
    have hmq : m ≤ q := by omega
    exact C.colorable.mono (by simpa using hmq)
  refine ⟨n, ω, hω, ?_, hfree⟩
  have hkq : k ≤ q + 1 := by
    dsimp [q]
    omega
  exact (by exact_mod_cast hkq : (k : ℕ∞) ≤ ((q + 1 : ℕ) : ℕ∞)).trans hchi

/-- **Negative resolution of Erdős Problem 641.**  No function can force
`r` edge-disjoint cycles on one common vertex set solely from a chromatic
number threshold; the failure already occurs for `r = 2`. -/
theorem erdos_641 : ¬ ∃ F : ℕ → ℕ, ErdosHajnalProperty F := by
  rintro ⟨F, hF⟩
  obtain ⟨n, ω, hω, hchrom, hfree⟩ :=
    exists_four_regular_free_high_chromatic (F 2)
  have hcycles : HasCommonVertexCycles (jssGraph ω hω) 2 :=
    hF 2 (by norm_num) (V := JSSVertex n) (jssGraph ω hω) hchrom
  exact not_hasCommonVertexCycles_of_four_free hfree hcycles

end

end

#print axioms erdos_641
-- 'Erdos641.erdos_641' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos641
