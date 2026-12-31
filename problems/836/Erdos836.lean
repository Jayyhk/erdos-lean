import Mathlib
set_option linter.deprecated false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false

namespace Erdos836

/-
# Erdős Problem 836

Let $r\geq 2$ and $G$ be a $r$-uniform hypergraph with chromatic number $3$ (that is, there is a
$3$-colouring of the vertices of $G$ such that no edge is monochromatic). Suppose any two edges of
$G$ have a non-empty intersection. Must $G$ contain $O(r^2)$ many vertices? Must there be two edges
which meet in $\gg r$ many vertices?

The answer to the first question is **no**, by an example of Alon, and to the second **yes**.
`erdos_836` proves both, counting only vertices that lie in an edge.

Formalised by Linmiao Xu in `linrock/math-proofs` (`erdos-836/Solution.lean`); the 4 modules forming
its import closure are flattened here in dependency order, with the `module` and `public` keywords
removed. The final theorem `erdos_836` only combines upstream's `erdos_836.parts.i` and
`erdos_836.parts.ii`, stated without `False ↔` and `True ↔`. No mathematical content is changed.

Declarations that `erdos_836` does not depend on have been removed.
-/
/-! ### Upstream module `Erdos836Unified435.lean` -/

section

set_option maxHeartbeats 800000
set_option maxRecDepth 20000

noncomputable section
/-!
# Erdős Problem #836: Uniform Hypergraph Chromatic Colouring (Lean 4.35.0-rc2 Baseline)

Official Reference: https://www.erdosproblems.com/836
Primary Reference: Erdős, P. and Lovász, L., *Problems and results on 3-chromatic hypergraphs
and some related questions*, Infinite and finite sets (Colloq., Keszthely, 1973), Vol. II,
pp. 609–627, Colloq. Math. Soc. János Bolyai, Vol. 10, North-Holland, Amsterdam, 1975.

## Problem Statement

Let `r ≥ 2` and `H` be an `r`-uniform hypergraph with chromatic number `3` (i.e., `H` has a
proper 3-colouring with no monochromatic edge, and no proper 2-colouring). Suppose any two
edges of `H` have a non-empty intersection (`IsIntersecting H`).
1. Must `H` contain `O(r^2)` many active vertices? (Negatively resolved by Noga Alon's
   equitable-partition hypergraph with `(2r - 2) + C(2r - 2, r - 1) / 2 ≍ 4^r / √r` vertices.)
2. Must there exist two distinct edges of `H` which meet in `≫ r` many vertices? (Erdős and
   Lovász (1975) proved `≫ r / log r`; resolved affirmatively with `c = 1 / 3` via the
   minimal-blue double-counting bound `r ≤ 2t + 1`.)
3. Are there examples other than the Fano plane `PG(2, 2)` (`r = 3`) where no two distinct
   edges meet in `r - 1` vertices?
-/

section

variable {V : Type*}

/-- A finite hypergraph `H` (represented as a `Finset` of `Finset V` hyperedges) is `r`-uniform
if every hyperedge in `H` has cardinality `r`. -/
def IsUniform (r : ℕ) (H : Finset (Finset V)) : Prop :=
  ∀ e ∈ H, e.card = r

/-- A hypergraph `H` is intersecting if every pair of hyperedges in `H` has nonempty intersection. -/
def IsIntersecting [DecidableEq V] (H : Finset (Finset V)) : Prop :=
  ∀ e₁ ∈ H, ∀ e₂ ∈ H, (e₁ ∩ e₂).Nonempty

/-- The set of active vertices of `H`, i.e., the union of all hyperedges in `H`. -/
def activeVertices [DecidableEq V] (H : Finset (Finset V)) : Finset V :=
  H.biUnion id

/-- A vertex colouring `c : V → C` is proper for `H` if no hyperedge of `H` is monochromatic
(every hyperedge contains two vertices of distinct colours). -/
def IsProperColoring (H : Finset (Finset V)) {C : Type*} (c : V → C) : Prop :=
  ∀ e ∈ H, ∃ u ∈ e, ∃ v ∈ e, c u ≠ c v

/-- A hypergraph `H` is `k`-colourable if it has a proper vertex colouring with `Fin k`. -/
def IsKColorable (H : Finset (Finset V)) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, IsProperColoring H c

/-- A hypergraph `H` is 2-colourable (has Property B) if `IsKColorable H 2`. -/
def IsTwoColorable (H : Finset (Finset V)) : Prop :=
  IsKColorable H 2

/-- A hypergraph `H` is 3-colourable if `IsKColorable H 3`. -/
def IsThreeColorable (H : Finset (Finset V)) : Prop :=
  IsKColorable H 3

/-- A hypergraph `H` has chromatic number exactly `3` if it is 3-colourable and not 2-colourable. -/
def HasChromaticNumberThree (H : Finset (Finset V)) : Prop :=
  IsThreeColorable H ∧ ¬ IsTwoColorable H

/-- Statement of Erdős Problem #836, Question 2 (Linear Pairwise Intersection Conjecture):
Does there exist an absolute constant `c > 0` such that for every `r ≥ 2` and every
3-chromatic intersecting `r`-uniform hypergraph `H`, there exist two distinct edges
meeting in at least `c * r` vertices? -/
def Erdos836LinearIntersectionConjecture : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (r : ℕ), 2 ≤ r →
    ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
      IsUniform r H → IsIntersecting H → HasChromaticNumberThree H →
        ∃ e₁ ∈ H, ∃ e₂ ∈ H, e₁ ≠ e₂ ∧ c * (r : ℝ) ≤ ((e₁ ∩ e₂).card : ℝ)

/-- Vertex count of Alon's counterexample hypergraph for uniformity `r`:
`|X| + |Y| = (2r - 2) + C(2r - 2, r - 1) / 2`. -/
def alonVertexCount (r : ℕ) : ℕ :=
  (2 * r - 2) + Nat.choose (2 * r - 2) (r - 1) / 2

/-! ## Foundational Universal Lemmas -/

/-- The empty hypergraph is properly coloured by any function. -/
theorem isProperColoring_empty {C : Type*} (c : V → C) :
    IsProperColoring (∅ : Finset (Finset V)) c := by
  intro e he
  simp at he

/-- The empty hypergraph is `k`-colourable for every `k ≥ 1`. -/
theorem isKColorable_empty {k : ℕ} (hk : 0 < k) :
    IsKColorable (∅ : Finset (Finset V)) k :=
  ⟨fun _ => ⟨0, hk⟩, isProperColoring_empty _⟩

/-- The empty hypergraph is 2-colourable. -/
theorem isTwoColorable_empty : IsTwoColorable (∅ : Finset (Finset V)) :=
  isKColorable_empty (by decide)

/-- The empty hypergraph is 3-colourable. -/
theorem isThreeColorable_empty : IsThreeColorable (∅ : Finset (Finset V)) :=
  isKColorable_empty (by decide)

/-- Every non-2-colourable hypergraph is nonempty. -/
theorem nonempty_of_not_isTwoColorable {H : Finset (Finset V)} (h : ¬ IsTwoColorable H) :
    H.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  exact h isTwoColorable_empty

/-- `k`-colourability is monotone in the number of available colours `k₁ ≤ k₂`. -/
theorem isKColorable_mono_colors {H : Finset (Finset V)} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : IsKColorable H k₁) : IsKColorable H k₂ := by
  rcases h with ⟨c, hc⟩
  refine ⟨fun v => Fin.castLE hk (c v), ?_⟩
  intro e he
  rcases hc e he with ⟨u, hu, v, hv, huv⟩
  refine ⟨u, hu, v, hv, ?_⟩
  intro heq
  apply huv
  exact Fin.ext (by simpa using congrArg Fin.val heq)

/-- Every vertex in an edge `e ∈ H` belongs to `activeVertices H`. -/
theorem mem_activeVertices_of_mem_edge [DecidableEq V] {H : Finset (Finset V)} {e : Finset V}
    {v : V} (he : e ∈ H) (hv : v ∈ e) : v ∈ activeVertices H := by
  simpa [activeVertices] using ⟨e, he, hv⟩

/-! ## Unified from `IntersectingThreeChromaticHypergraphAndLovaszBounds836.lean` -/

variable {V : Type*}

/-! ## Decidability Instances for Finite Verification -/

/-! ## Section 1: Universal Star 2-Colourability & Maximum Degree Bound -/

/-! ## Section 2: Transversal Characterization & Exact Transversal Number `τ(H) = r` -/

/-- Indicator 2-colouring of a subset `T : Finset V`: vertices in `T` receive `0`, and vertices
outside `T` receive `1`. -/
def subsetColoring [DecidableEq V] (T : Finset V) : V → Fin 2 :=
  fun u => if u ∈ T then 0 else 1

/-! ## Section 3: Universal 3-Colourability of Intersecting `r`-Uniform Hypergraphs (`r ≥ 2`) -/

/-- Canonical 3-colouring induced by a base edge `e₀` and distinguished vertex `v₀ ∈ e₀`:
`v₀` receives colour `0`, `e₀ \ {v₀}` receives colour `1`, and `V \ e₀` receives colour `2`. -/
def edgeAnchorThreeColoring [DecidableEq V] (e₀ : Finset V) (v₀ : V) : V → Fin 3 :=
  fun u => if u = v₀ then 0 else if u ∈ e₀ then 1 else 2

/-- For any intersecting `r`-uniform hypergraph `H` (`r ≥ 2`), any edge `e₀ ∈ H`, and any
vertex `v₀ ∈ e₀`, `edgeAnchorThreeColoring e₀ v₀` is a proper 3-colouring of `H`. -/
theorem isProperColoring_edgeAnchorThreeColoring [DecidableEq V] {r : ℕ} (hr : 2 ≤ r)
    {H : Finset (Finset V)} (hunif : IsUniform r H) (hinter : IsIntersecting H)
    {e₀ : Finset V} (he₀ : e₀ ∈ H) {v₀ : V} (hv₀ : v₀ ∈ e₀) :
    IsProperColoring H (edgeAnchorThreeColoring e₀ v₀) := by
  intro e he
  have he_card : e.card = r := hunif e he
  have he₀_card : e₀.card = r := hunif e₀ he₀
  by_cases hv_in : v₀ ∈ e
  · have herase_pos : 0 < (e.erase v₀).card := by
      rw [Finset.card_erase_of_mem hv_in, he_card]
      omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp herase_pos
    have hu_mem : u ∈ e := Finset.mem_of_mem_erase hu
    have hu_ne : u ≠ v₀ := Finset.ne_of_mem_erase hu
    refine ⟨v₀, hv_in, u, hu_mem, ?_⟩
    by_cases hu_e₀ : u ∈ e₀ <;> simp [edgeAnchorThreeColoring, hu_ne, hu_e₀]
  · obtain ⟨x, hx⟩ := hinter e he e₀ he₀
    obtain ⟨hx_e, hx_e₀⟩ := Finset.mem_inter.mp hx
    have hx_ne : x ≠ v₀ := fun h => hv_in (h ▸ hx_e)
    have hnot_sub : ¬ e ⊆ e₀.erase v₀ := by
      intro hsub
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hv₀, he_card, he₀_card] at hle
      omega
    obtain ⟨y, hy_e, hy_not_erase⟩ := Finset.not_subset.mp hnot_sub
    have hy_ne : y ≠ v₀ := fun h => hv_in (h ▸ hy_e)
    have hy_not_e₀ : y ∉ e₀ := fun hy_e₀ =>
      hy_not_erase (Finset.mem_erase.mpr ⟨hy_ne, hy_e₀⟩)
    refine ⟨x, hx_e, y, hy_e, ?_⟩
    simp [edgeAnchorThreeColoring, hx_ne, hx_e₀, hy_ne, hy_not_e₀]

/-- **Universal 3-Colourability Theorem**: Every intersecting `r`-uniform hypergraph (`r ≥ 2`)
is 3-colourable (`χ(H) ≤ 3`). -/
theorem isThreeColorable_of_isIntersecting [DecidableEq V] {r : ℕ} (hr : 2 ≤ r)
    {H : Finset (Finset V)} (hunif : IsUniform r H) (hinter : IsIntersecting H) :
    IsThreeColorable H := by
  by_cases hne : H.Nonempty
  · obtain ⟨e₀, he₀⟩ := hne
    have he₀_pos : 0 < e₀.card := by
      rw [hunif e₀ he₀]
      omega
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp he₀_pos
    exact ⟨edgeAnchorThreeColoring e₀ v₀,
      isProperColoring_edgeAnchorThreeColoring hr hunif hinter he₀ hv₀⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact isThreeColorable_empty

/-- For any intersecting `r`-uniform hypergraph (`r ≥ 2`), having chromatic number 3 is
equivalent to not being 2-colourable. -/
theorem hasChromaticNumberThree_iff_not_isTwoColorable_of_isIntersecting [DecidableEq V]
    {r : ℕ} (hr : 2 ≤ r) {H : Finset (Finset V)} (hunif : IsUniform r H)
    (hinter : IsIntersecting H) :
    HasChromaticNumberThree H ↔ ¬ IsTwoColorable H :=
  ⟨fun h => h.2, fun h => ⟨isThreeColorable_of_isIntersecting hr hunif hinter, h⟩⟩

/-! ## Section 4: Minimum Edge Count & Erdős–Lovász Degree-Sum / Pigeonhole Bounds -/

/-! ## Section 5: Concrete Verified Extremal & Counterexample Witnesses (`r = 2, 3`) -/

/-! ## Unified from `AlonEquitablePartitionAndErdosLovaszBranchingBounds836.lean` -/

/-! ## Section 1: Handshake & Co-Degree Identities -/

/-! ## Section 2: Erdős–Lovász Pairwise Intersection & Co-Degree Bounds -/

/-! ## Section 3: Exact Identities & Projective-Plane Bounds for Linear Intersecting Hypergraphs -/

/-! ## Section 4: Vertex-Avoiding Subhypergraphs, Criticality & Erdős–Lovász Branching -/

/-! ## Section 5: Alon Equitable-Partition Exponential Lower Bounds -/

/-- Universal Central Binomial Exponential Lower Bound: `2 ^ k ≤ Nat.choose (2 * k) k` for all `k`. -/
theorem two_pow_le_choose_two_mul (k : ℕ) : 2 ^ k ≤ Nat.choose (2 * k) k := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hstep1 : Nat.choose (2 * (m + 1)) (m + 1) =
        Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) := by
      have h : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [h, Nat.choose_succ_succ]
    have hstep2 : Nat.choose (2 * m + 1) (m + 1) =
        Nat.choose (2 * m) m + Nat.choose (2 * m) (m + 1) := by
      rw [Nat.choose_succ_succ]
    have hstep3 : Nat.choose (2 * m) m ≤ Nat.choose (2 * m + 1) m := by
      cases m with
      | zero => simp
      | succ j =>
        have h : 2 * (j + 1) + 1 = (2 * (j + 1)) + 1 := rfl
        have h2 := Nat.choose_succ_succ (2 * (j + 1)) j
        dsimp only [Nat.succ_eq_add_one] at h2
        omega
    rw [pow_succ]
    omega

/-- **Universal Exponential Lower Bound for Alon Vertex Count**: For every `r ≥ 2`,
`(2 * r - 2) + 2 ^ (r - 2) ≤ alonVertexCount r`. -/
theorem two_pow_sub_two_add_two_mul_r_sub_two_le_alonVertexCount (r : ℕ) (hr : 2 ≤ r) :
    (2 * r - 2) + 2 ^ (r - 2) ≤ alonVertexCount r := by
  unfold alonVertexCount
  have hcentral := two_pow_le_choose_two_mul (r - 1)
  have hmul : 2 * (r - 1) = 2 * r - 2 := by omega
  rw [hmul] at hcentral
  have hpow : 2 ^ (r - 1) = 2 * 2 ^ (r - 2) := by
    have h1 : r - 1 = (r - 2) + 1 := by omega
    rw [h1, pow_succ, mul_comm]
  omega

end

/-! ## Ported from `AlonMinimumDegreeTransversalAndLovaszThreeUniformClassification836.lean` -/

set_option maxHeartbeats 800000
set_option maxRecDepth 20000

/-!
# Erdős Problem #836: Alon's Minimum-Degree Transversal Bound & Lovász's `r = 3` Classification

This module combines Alon's minimum-degree transversal bound with Lovász's `r = 3` intersecting
hypergraph classification.

## Main Universal Results (`∀`)

1. **Universal Transversal 2-Colourability & Alon Transversal Degree Bounds (Section 1)**:
   - `not_subset_of_isUniform_of_card_lt`: no hyperedge of an `r`-uniform hypergraph is contained in
     a vertex set of size `< r`.
   - `isProperColoring_subsetColoring_of_isTransversal_of_card_lt` and
     `isTwoColorable_of_isTransversal_of_card_lt_r`: every `r`-uniform hypergraph admitting a
     transversal of size `< r` (`τ(H) ≤ r - 1`) is 2-colourable.
   - `card_le_card_mul_of_isTransversal_of_vertexDegree_le` and
     `exists_vertex_in_transversal_mul_degree_ge_card`: for any transversal `T` of `H`,
     `H.card ≤ T.card * max_{v ∈ T} vertexDegree H v`.
   - `mul_card_activeVertices_le_card_mul_r_of_le_vertexDegree`: Alon's minimum-degree handshake
     bound `(activeVertices H).card * δ ≤ H.card * r` whenever all active vertices have degree `≥ δ`.

2. **Degree-1 Erase Transversals, Minimum Active Degree `δ(H) ≥ 2`, and Private Witnesses (Section 2)**:
   - `isTransversal_erase_of_mem_edge_of_forall_mem_imp_eq` and
     `isTwoColorable_of_mem_edge_of_forall_mem_imp_eq`: if `v ∈ e₀ ∈ H` belongs to no other edge of
     an intersecting `r`-uniform hypergraph (`r ≥ 2`), then `e₀.erase v` is a transversal of size
     `r - 1` and `H` is 2-colourable.
   - `exists_other_edge_mem_of_mem_edge_of_not_isTwoColorable`,
     `two_le_vertexDegree_of_mem_edge_of_not_isTwoColorable`, and
     `two_le_vertexDegree_of_mem_activeVertices_of_not_isTwoColorable`: every active vertex in a
     non-2-colourable intersecting `r`-uniform hypergraph (`r ≥ 2`) has degree `≥ 2` (tight at
     degree `2` on the partition vertices of Alon's construction).
   - `two_mul_card_activeVertices_le_card_mul_r_of_not_isTwoColorable` and
     `two_mul_r_le_sum_vertexDegree_of_mem_edge_of_not_isTwoColorable`: universal active-vertex
     upper bound `2 * |V(H)| ≤ |E(H)| * r` and edge degree-sum lower bound `2r ≤ ∑_{v ∈ e₀} d(v)`.
   - `exists_edge_inter_eq_singleton_of_mem_edge_of_not_isTwoColorable`: for every `e₀ ∈ H` and
     every `v ∈ e₀`, there exists a private-intersection witness `e₁ ∈ H` with `e₁ ∩ e₀ = {v}`.

3. **Unit-Intersection & Multi-Intersection Decomposition and Sharpened Co-Degree Bounds (Section 3)**:
   - `r_le_card_unitInterEdges_of_not_isTwoColorable` and
     `r_add_one_le_card_of_isIntersecting_of_not_isTwoColorable`: every edge `e₀ ∈ H` meets at
     least `r` edges of `H` in a single vertex (`r ≤ |unitInterEdges H e₀|`), yielding the
     universal minimum-edge bound `r + 1 ≤ H.card` for all `r ≥ 2`.
   - `card_unitInterEdges_add_card_multiInterEdges` and
     `card_multiInterEdges_add_r_le_card_sub_one_of_not_isTwoColorable`: exact partition of
     `H.erase e₀` into unit-intersection and multi-intersection (`≥ 2`) edges.
   - `sum_vertexDegree_le_card_sub_one_sub_r_mul_add_two_mul_r_of_not_hasPairwiseIntersectionAtLeast`:
     sharpened Erdős–Lovász–Alon co-degree bound `∑_{v ∈ e₀} d(v) ≤ (|H| - 1 - r) * k + 2r`.

4. **Alon–Lovász Degree-2 Vertex Replacement & Codimension-One Avoidance `δ(H) ≥ 3` (Section 4)**:
   - `isTransversal_insert_erase_of_forall_mem_imp_eq_or_eq` and
     `insert_erase_mem_of_forall_mem_imp_eq_or_eq_of_not_isTwoColorable`: if `v ∈ e₀` belongs only
     to `e₀` and `e₁` in a non-2-colourable intersecting `r`-uniform hypergraph (`r ≥ 2`), then for
     every `w ∈ e₁`, `insert w (e₀.erase v)` is a transversal of `H` and belongs to `H`.
   - `hasPairwiseIntersectionAtLeast_sub_one_of_vertexDegree_le_two_of_not_isTwoColorable`: any
     active vertex of degree `≤ 2` (`r ≥ 3`) forces `HasPairwiseIntersectionAtLeast H (r - 1)`.
   - `three_le_vertexDegree_of_not_hasPairwiseIntersectionAtLeast_sub_one_of_not_isTwoColorable`
     and `three_le_vertexDegree_of_isLinearHypergraph_of_not_isTwoColorable`: every non-2-colourable
     intersecting `r`-uniform hypergraph (`r ≥ 3`) avoiding pairwise intersection `r - 1` has
     minimum active-vertex degree `≥ 3`, edge degree-sum `≥ 3r`, and `3 * |V(H)| ≤ |E(H)| * r`.

5. **Lovász's `r = 3` Classification (`τ ≤ 3`), Fano Parameter Uniqueness & Controls (Section 5)**:
   - `lovasz_three_uniform_transversal_le_three` and
     `isTwoColorable_of_r_eq_three_of_isTransversal_of_card_le_two`: Lovász's `r = 3` transversal
     classification (`τ(H) ∈ {1, 2}` implies `IsTwoColorable H`; `χ(H) = 3` implies `τ(H) = 3`).
   - `vertexDegree_eq_three_of_r_eq_three_of_isLinearHypergraph_of_not_isTwoColorable`,
     `card_eq_seven_of_r_eq_three_of_isLinearHypergraph_of_not_isTwoColorable`, and
     `card_activeVertices_eq_seven_of_r_eq_three_of_isLinearHypergraph_of_not_isTwoColorable`:
     every linear 3-chromatic intersecting 3-uniform hypergraph is 3-regular on active vertices and
     has `|E(H)| = 7` and `|V(H)| = 7` (the exact parameters of the Fano plane `PG(2,2)`).
   - `tauThreeTwoColorableWitness6_*` and `alonHypergraph3_exists_vertex_degree_eq_two`: kernel-checked
     negative/positive controls certifying that `τ(H) = 3` does not imply `χ(H) = 3` on `Fin 6`
     (6 edges) and that `alonHypergraph3` achieves the minimum possible active degree `2`.
-/

/-! ## Section 1: Universal Transversal 2-Colourability & Alon Transversal Degree Bounds -/

/-! ## Section 2: Degree-1 Erase Transversals, Minimum Active Degree `δ(H) ≥ 2`, and Private Witnesses -/

/-! ## Section 3: Unit-Intersection & Multi-Intersection Decomposition and Sharpened Co-Degree Bounds -/

/-! ## Section 4: Alon–Lovász Degree-2 Vertex Replacement & Codimension-One Avoidance (`δ(H) ≥ 3`) -/

/-! ## Section 5: Lovász's `r = 3` Classification (`τ ≤ 3`), Fano Uniqueness & Concrete Controls -/

end
end
/-! ### Upstream module `FourUniformCodimensionOneAvoidingBounds836.lean` -/

section

set_option maxHeartbeats 800000
set_option maxRecDepth 20000

/-!
# Erdős Problem #836: Universal Edge & Active-Vertex Lower Bounds for 4-Uniform Codimension-One Avoiding 3-Chromatic Intersecting Hypergraphs

This module combines the sharpened Erdős–Lovász–Alon co-degree bound and the `δ(H) ≥ 3`
codimension-one avoiding degree bound to establish universal lower bounds on `|E(H)|` and `|V(H)|`
for 3-chromatic intersecting `r`-uniform hypergraphs avoiding pairwise intersection `r - 1`.

## Main Universal Results (`∀`)

1. **Universal Co-Degree & Exact Multi-Intersection Degree-Sum Identities (Section 1)**:
   - `three_mul_r_le_sum_vertexDegree_of_not_hasPairwiseIntersectionAtLeast_sub_one`:
     for `r ≥ 3`, every edge `e₀ ∈ H` of a non-2-colourable intersecting `r`-uniform hypergraph `H`
     avoiding pairwise intersection `r - 1` satisfies `3 * r ≤ ∑ v ∈ e₀, vertexDegree H v`.
   - `r_le_card_sub_one_sub_r_mul_r_sub_two_of_not_hasPairwiseIntersectionAtLeast_sub_one` and
     `two_le_card_sub_one_sub_r_of_not_hasPairwiseIntersectionAtLeast_sub_one`:
     combining `3 * r ≤ ∑_{v ∈ e₀} d(v)` with the sharpened Erdős–Lovász–Alon co-degree bound yields
     `r ≤ (H.card - 1 - r) * (r - 2)` and `2 ≤ H.card - 1 - r` for all `r ≥ 3`.
   - `card_inter_eq_two_of_mem_multiInterEdges_of_not_hasPairwiseIntersectionAtLeast_three`,
     `sum_card_inter_multiInterEdges_eq_two_mul_card_of_not_hasPairwiseIntersectionAtLeast_three`,
     and `sum_vertexDegree_eq_r_add_card_sub_one_add_card_multiInterEdges_of_not_hasPairwiseIntersectionAtLeast_three`:
     in any intersecting `r`-uniform hypergraph `H` avoiding pairwise intersection `3`, every edge
     `e ∈ multiInterEdges H e₀` meets `e₀` in exactly `2` vertices, yielding the exact algebraic
     identity `∑ v ∈ e₀, vertexDegree H v = r + (H.card - 1) + (multiInterEdges H e₀).card`.
   - `sum_vertexDegree_eq_card_add_three_add_card_multiInterEdges_of_r_eq_four` and
     `nine_le_card_add_card_multiInterEdges_of_r_eq_four`:
     for `r = 4` avoiding pairwise intersection `3`, `∑ v ∈ e₀, d(v) = H.card + 3 + |multiInterEdges H e₀|`
     and `9 ≤ H.card + (multiInterEdges H e₀).card`.

2. **Maximum-Degree Bounds, 3-Regularity Handshake Obstruction at `|H| = 7`, and Universal Edge Bound `8 ≤ |H|` for `r = 4` (Section 2)**:
   - `vertexDegree_add_three_mul_r_sub_one_le_sum_vertexDegree_of_not_hasPairwiseIntersectionAtLeast_sub_one`
     and `vertexDegree_add_three_mul_r_sub_one_le_card_sub_one_sub_r_mul_r_sub_two_add_two_mul_r`:
     for `r ≥ 3` under codimension-one avoidance, every active vertex `v ∈ activeVertices H` obeys
     `vertexDegree H v + 3 * (r - 1) ≤ (H.card - 1 - r) * (r - 2) + 2 * r`.
   - `vertexDegree_add_eleven_le_two_mul_card_of_r_eq_four_of_not_hasPairwiseIntersectionAtLeast_three`:
     at `r = 4`, every active vertex `v` satisfies `vertexDegree H v + 11 ≤ 2 * H.card`.
   - `vertexDegree_eq_three_of_r_eq_four_of_card_le_seven_of_not_hasPairwiseIntersectionAtLeast_three`:
     if `H.card ≤ 7` at `r = 4` under intersection-3 avoidance, every active vertex has exact degree `3`.
   - `eight_le_card_of_r_eq_four_of_not_hasPairwiseIntersectionAtLeast_three_of_not_isTwoColorable`
     and `eight_le_card_of_r_eq_four_of_not_hasPairwiseIntersectionAtLeast_three_of_hasChromaticNumberThree`:
     since 3-regularity at `H.card = 7` forces `3 * |V(H)| = 7 * 4 = 28` (impossible in `ℕ`), every
     4-uniform non-2-colourable (or 3-chromatic) intersecting hypergraph avoiding pairwise
     intersection `3` satisfies `8 ≤ H.card`.
   - `vertexDegree_bounds_of_r_eq_four_of_card_eq_eight_of_not_hasPairwiseIntersectionAtLeast_three`:
     at `H.card = 8`, every active vertex satisfies `3 ≤ vertexDegree H v ∧ vertexDegree H v ≤ 5`.

3. **Universal Active-Vertex Lower Bounds `2r ≤ |V(H)|` (`r ≥ 2`) and `2r + 1 ≤ |V(H)|` (`r ≥ 3`, yielding `9 ≤ |V(H)|` at `r = 4`) (Section 3)**:
   - `hasPairwiseIntersectionAtLeast_sub_one_of_card_activeVertices_le_two_mul_r_sub_one` and
     `two_mul_r_le_card_activeVertices_of_not_hasPairwiseIntersectionAtLeast_sub_one`:
     for `r ≥ 2`, private-intersection witnesses on two distinct vertices of an edge `e₀ ∈ H` force
     `2 * r ≤ (activeVertices H).card` whenever `H` avoids pairwise intersection `r - 1`.
   - `mem_or_sdiff_mem_of_subset_activeVertices_of_card_eq_r_of_not_isTwoColorable`:
     universal complementary-pair dichotomy on `(activeVertices H).card ≤ 2 * r`: for every `r`-subset
     `S ⊆ activeVertices H`, either `S ∈ H` or `activeVertices H \ S ∈ H`.
   - `hasPairwiseIntersectionAtLeast_sub_one_of_card_activeVertices_le_two_mul_r` and
     `two_mul_r_add_one_le_card_activeVertices_of_not_hasPairwiseIntersectionAtLeast_sub_one`:
     for every `r ≥ 3`, every non-2-colourable intersecting `r`-uniform hypergraph `H` avoiding
     pairwise intersection `r - 1` has at least `2 * r + 1` active vertices (`2 * r + 1 ≤ |V(H)|`).
   - `nine_le_card_activeVertices_of_r_eq_four_of_not_hasPairwiseIntersectionAtLeast_three_of_not_isTwoColorable`,
     `nine_le_card_activeVertices_of_r_eq_four_of_not_hasPairwiseIntersectionAtLeast_three_of_hasChromaticNumberThree`,
     `card_activeVertices_eq_nine_or_ten_of_r_eq_four_of_card_eq_eight_of_not_hasPairwiseIntersectionAtLeast_three`,
     and `eight_le_card_and_nine_le_card_activeVertices_of_r_eq_four_of_not_hasPairwiseIntersectionAtLeast_three`:
     at `r = 4`, `9 ≤ (activeVertices H).card`, and if `H.card = 8` then `(activeVertices H).card ∈ {9, 10}`.

4. **Concrete Verified Extremal & Projective-Plane Controls (`biplane742` and `projectivePlanePG23`) (Section 4)**:
   - `biplane742` on `Fin 7` (`7` blocks of size `4`, complement of the Fano plane): 4-uniform,
     intersecting, avoids pairwise intersection `3`, 4-regular (`δ = 4 ≥ 3`), and 2-colourable
     (together with every subhypergraph `H ⊆ biplane742`).
   - `projectivePlanePG23` on `Fin 13` (`13` lines of size `4`, cyclic shifts of `{0, 1, 3, 9} mod 13`):
     4-uniform, intersecting, linear (avoids pairwise intersection `2` and `3`), 4-regular
     (`δ = 4 ≥ 3`), and 2-colourable (together with every subhypergraph `H ⊆ projectivePlanePG23`).
-/

/-! ## Section 1: Universal Degree-Sum Lower Bounds & Exact Intersection-3 Avoiding Co-Degree Identities -/

/-! ## Section 2: Maximum Degree Upper Bounds, 3-Regularity Handshake Obstruction at `|H| = 7`, and Universal Edge Lower Bound `8 ≤ |H|` for `r = 4` -/

/-! ## Section 3: Universal Active-Vertex Lower Bounds `2r ≤ |V(H)|` (`r ≥ 2`) and `2r + 1 ≤ |V(H)|` (`r ≥ 3`, `9 ≤ |V(H)|` at `r = 4`) -/

/-! ## Section 4: Concrete Verified Extremal & Projective-Plane Controls (`biplane742` and `projectivePlanePG23`) -/

end
/-! ### Upstream module `DegreeThreeVertexReplacementAndNineEdgeBound836.lean` -/

section

set_option maxHeartbeats 800000
set_option maxRecDepth 20000

/-!
# Erdős Problem #836: Degree-3 Vertex Replacement, Multi-Intersection Co-Degree Equations, and Universal Exclusion of `|E(H)| = 8` (`9 ≤ |E(H)|`)

This module establishes the degree-3 vertex replacement and sunflower theorems, rules out
`|E(H)| = 8` (proving `9 ≤ |E(H)|`) for 4-uniform 3-chromatic intersecting hypergraphs avoiding
pairwise intersection 3, proves the universal minimal-blue bipartite double-counting bound
`r ≤ 2t + 1` (adapting and generalizing the argument of Liam Price, 2026, and
`WoshuaJolk/jig-verifier`, `Submissions/Erdos836LinearEdgeIntersection/PricePort.lean`, Apache-2.0),
and constructs Noga Alon's general-`r` equitable-partition hypergraph to resolve both
`erdos_836.parts.i` and `erdos_836.parts.ii`.
-/

section

variable {V : Type*}

/-! ## Section 1: Degree-3 Vertex Replacement, 2-Colourability Reductions & Sunflower Theorem -/

/-! ## Section 2: Multi-Intersection Co-Degree Equations & Second-Moment Degree Identities -/

/-! ## Section 3: Ruling Out `|E(H)| = 8` (`9 ≤ |E(H)|`) on `|V(H)| ∈ {9, 10}` & `|E(H)| = 9` Frontier Bounds -/

/-! ## Section 4: Universal Minimal-Blue Double-Counting Bound (`r ≤ 2t + 1`), Linear Nonexistence for `r ≥ 4`, and `|E(H)| = 9` Active-Vertex Bounds -/

/-
The minimal-blue bipartite double-counting proof of `r_le_two_mul_add_one_of_forall_card_inter_le`
below adapts and generalizes the `Fin N` proof from `WoshuaJolk/jig-verifier`
(`Submissions/Erdos836LinearEdgeIntersection/PricePort.lean`, Apache-2.0, formalizing Liam Price,
"A Linear Intersection Bound", April 2026) to arbitrary vertex types `V` with `[DecidableEq V]`.
-/

/-- A subset `B : Finset V` is a proper bipartition class for `H` if every edge `e ∈ H` contains
at least one vertex in `B` and at least one vertex outside `B`. -/
def IsProperBipartitionSet [DecidableEq V] (H : Finset (Finset V)) (B : Finset V) : Prop :=
  ∀ e ∈ H, (e ∩ B).Nonempty ∧ (e \ B).Nonempty

/-- Any hypergraph `H` admitting a proper bipartition set `B` is 2-colourable. -/
theorem isTwoColorable_of_isProperBipartitionSet [DecidableEq V]
    {H : Finset (Finset V)} {B : Finset V} (h : IsProperBipartitionSet H B) :
    IsTwoColorable H := by
  refine ⟨subsetColoring B, ?_⟩
  intro e he
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := h e he
  obtain ⟨hxe, hxB⟩ := Finset.mem_inter.mp hx
  obtain ⟨hye, hyB⟩ := Finset.mem_sdiff.mp hy
  refine ⟨x, hxe, y, hye, ?_⟩
  simp [subsetColoring, hxB, hyB]

/-- In any intersecting `r`-uniform hypergraph `H` (`A ∈ H`), `activeVertices H \ A` is disjoint
from `A` and is a proper bipartition set for `H.erase A`. -/
theorem initial_isProperBipartitionSet_sdiff [DecidableEq V] {r : ℕ}
    {H : Finset (Finset V)} (hunif : IsUniform r H) (hinter : IsIntersecting H)
    {A : Finset V} (hA : A ∈ H) :
    Disjoint A (activeVertices H \ A) ∧
      IsProperBipartitionSet (H.erase A) (activeVertices H \ A) := by
  refine ⟨disjoint_sdiff_self_right, ?_⟩
  intro e he
  obtain ⟨hne, heH⟩ := Finset.mem_erase.mp he
  constructor
  · have hnot : ¬ e ⊆ A := by
      intro hsub
      exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [hunif A hA, hunif e heH]))
    obtain ⟨x, hxe, hxA⟩ := Finset.not_subset.mp hnot
    exact ⟨x, Finset.mem_inter.mpr ⟨hxe, Finset.mem_sdiff.mpr ⟨mem_activeVertices_of_mem_edge heH hxe, hxA⟩⟩⟩
  · obtain ⟨x, hx⟩ := hinter e heH A hA
    obtain ⟨hxe, hxA⟩ := Finset.mem_inter.mp hx
    refine ⟨x, Finset.mem_sdiff.mpr ⟨hxe, ?_⟩⟩
    intro hxB
    exact (Finset.mem_sdiff.mp hxB).2 hxA

/-- Every intersecting `r`-uniform hypergraph `H` (`A ∈ H`) admits a minimum-cardinality subset
`B ⊆ activeVertices H` disjoint from `A` that is a proper bipartition set for `H.erase A`. -/
theorem exists_minimal_properBipartitionSet [DecidableEq V] {r : ℕ}
    {H : Finset (Finset V)} (hunif : IsUniform r H) (hinter : IsIntersecting H)
    {A : Finset V} (hA : A ∈ H) :
    ∃ B : Finset V, B ⊆ activeVertices H ∧ Disjoint A B ∧
      IsProperBipartitionSet (H.erase A) B ∧
      ∀ C : Finset V, C ⊆ activeVertices H → Disjoint A C →
        IsProperBipartitionSet (H.erase A) C → B.card ≤ C.card := by
  classical
  let choices : Finset (Finset V) :=
    (activeVertices H).powerset.filter (fun B =>
      Disjoint A B ∧ IsProperBipartitionSet (H.erase A) B)
  have hinit := initial_isProperBipartitionSet_sdiff hunif hinter hA
  have hne : choices.Nonempty := by
    refine ⟨activeVertices H \ A, Finset.mem_filter.mpr ⟨?_, hinit⟩⟩
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  obtain ⟨B, hB, hmin⟩ := choices.exists_min_image Finset.card hne
  obtain ⟨hB_pow, hB_disj, hB_prop⟩ := Finset.mem_filter.mp hB
  refine ⟨B, Finset.mem_powerset.mp hB_pow, hB_disj, hB_prop, ?_⟩
  intro C hC_sub hC_disj hC_prop
  exact hmin C (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hC_sub, hC_disj, hC_prop⟩)

/-- Red-Flip Witness Lemma: for every vertex `x ∈ A` of an anchor edge `A ∈ H` in a
non-2-colourable `r`-uniform hypergraph `H` (`r ≥ 2`), flipping `x` into `B` forces an edge
`F ∈ H` (`F ≠ A`) with `F \ B = {x}`. -/
theorem exists_edge_sdiff_eq_singleton_of_mem_anchor [DecidableEq V] {r : ℕ}
    (hr : 2 ≤ r) {H : Finset (Finset V)} (hunif : IsUniform r H) (hnot2 : ¬ IsTwoColorable H)
    {A B : Finset V} (hA : A ∈ H) (hd : Disjoint A B)
    (hp : IsProperBipartitionSet (H.erase A) B) {x : V} (hx : x ∈ A) :
    ∃ F ∈ H, F ≠ A ∧ F \ B = {x} := by
  have hnot : ¬ IsProperBipartitionSet H (insert x B) :=
    fun h => hnot2 (isTwoColorable_of_isProperBipartitionSet h)
  unfold IsProperBipartitionSet at hnot
  push Not at hnot
  obtain ⟨F, hF, hbad⟩ := hnot
  have hFA : F ≠ A := by
    intro heq
    subst heq
    have h1 : (F ∩ insert x B).Nonempty := ⟨x, Finset.mem_inter.mpr ⟨hx, Finset.mem_insert_self x B⟩⟩
    have hcard : 0 < (F.erase x).card := by
      rw [Finset.card_erase_of_mem hx, hunif F hF]
      omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hcard
    obtain ⟨hyx, hyF⟩ := Finset.mem_erase.mp hy
    have h2 : (F \ insert x B).Nonempty := by
      refine ⟨y, Finset.mem_sdiff.mpr ⟨hyF, ?_⟩⟩
      simp only [Finset.mem_insert, not_or]
      exact ⟨hyx, Finset.disjoint_left.mp hd hyF⟩
    exact h2.ne_empty (hbad h1)
  have hprop := hp F (Finset.mem_erase.mpr ⟨hFA, hF⟩)
  have h1 : (F ∩ insert x B).Nonempty := by
    obtain ⟨b, hb⟩ := hprop.1
    obtain ⟨hbF, hbB⟩ := Finset.mem_inter.mp hb
    exact ⟨b, Finset.mem_inter.mpr ⟨hbF, Finset.mem_insert_of_mem hbB⟩⟩
  have hsub : F ⊆ insert x B := Finset.sdiff_eq_empty_iff_subset.mp (hbad h1)
  refine ⟨F, hF, hFA, Finset.Subset.antisymm ?_ ?_⟩
  · intro y hy
    obtain ⟨hyF, hyB⟩ := Finset.mem_sdiff.mp hy
    rw [Finset.mem_singleton]
    exact (Finset.mem_insert.mp (hsub hyF)).resolve_right hyB
  · obtain ⟨y, hy⟩ := hprop.2
    obtain ⟨hyF, hyB⟩ := Finset.mem_sdiff.mp hy
    have hyx : y = x := (Finset.mem_insert.mp (hsub hyF)).resolve_right hyB
    subst hyx
    exact Finset.singleton_subset_iff.mpr hy

/-- Blue-Flip Witness Lemma: by minimality of `B`, for every vertex `b ∈ B`, removing `b` from `B`
forces an edge `E ∈ H` (`E ≠ A`) with `E ∩ B = {b}`. -/
theorem exists_edge_inter_eq_singleton_of_minimal_properBipartitionSet [DecidableEq V]
    {H : Finset (Finset V)} {A B : Finset V}
    (hB_sub : B ⊆ activeVertices H) (hd : Disjoint A B)
    (hp : IsProperBipartitionSet (H.erase A) B)
    (hmin : ∀ C : Finset V, C ⊆ activeVertices H → Disjoint A C →
      IsProperBipartitionSet (H.erase A) C → B.card ≤ C.card)
    {b : V} (hb : b ∈ B) :
    ∃ E ∈ H, E ≠ A ∧ E ∩ B = {b} := by
  have hnot : ¬ IsProperBipartitionSet (H.erase A) (B.erase b) := by
    intro h
    have hle := hmin (B.erase b) (Finset.Subset.trans (Finset.erase_subset b B) hB_sub)
      (hd.mono_right (Finset.erase_subset b B)) h
    have hpos : 0 < B.card := Finset.card_pos.mpr ⟨b, hb⟩
    rw [Finset.card_erase_of_mem hb] at hle
    omega
  unfold IsProperBipartitionSet at hnot
  push Not at hnot
  obtain ⟨E, hE, hbad⟩ := hnot
  have hprop := hp E hE
  have hempty : ¬ (E ∩ B.erase b).Nonempty := by
    intro hne
    have h2 : (E \ B.erase b).Nonempty :=
      hprop.2.mono (Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.erase_subset b B))
    exact h2.ne_empty (hbad hne)
  have hsub : E ∩ B ⊆ {b} := by
    intro z hz
    obtain ⟨hzE, hzB⟩ := Finset.mem_inter.mp hz
    rw [Finset.mem_singleton]
    by_contra hzb
    exact hempty ⟨z, Finset.mem_inter.mpr ⟨hzE, Finset.mem_erase.mpr ⟨hzb, hzB⟩⟩⟩
  obtain ⟨z, hz⟩ := hprop.1
  have hzb := Finset.mem_singleton.mp (hsub hz)
  subst hzb
  exact ⟨E, (Finset.mem_erase.mp hE).2, (Finset.mem_erase.mp hE).1,
    Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hz)⟩

/-- **Universal Minimal-Blue Double-Counting Pairwise Intersection Theorem (`r ≤ 2t + 1`)**:
In any non-2-colourable intersecting `r`-uniform hypergraph `H` (`r ≥ 2`) over any vertex type `V`
with `[DecidableEq V]`, if every pair of distinct edges meets in at most `t` vertices, then
`r ≤ 2 * t + 1`. -/
theorem r_le_two_mul_add_one_of_forall_card_inter_le [DecidableEq V] {r t : ℕ}
    (hr : 2 ≤ r) {H : Finset (Finset V)} (hunif : IsUniform r H) (hinter : IsIntersecting H)
    (hnot2 : ¬ IsTwoColorable H)
    (ht : ∀ e ∈ H, ∀ f ∈ H, e ≠ f → (e ∩ f).card ≤ t) :
    r ≤ 2 * t + 1 := by
  classical
  obtain ⟨A, hA⟩ := nonempty_of_not_isTwoColorable hnot2
  obtain ⟨B, hB_sub, hd, hp, hmin⟩ := exists_minimal_properBipartitionSet hunif hinter hA
  have hANE : A.Nonempty := Finset.card_pos.mp (by rw [hunif A hA]; omega)
  let hA_sub : Nonempty A := hANE.to_subtype
  choose F hFG hFA hred using fun x : A =>
    exists_edge_sdiff_eq_singleton_of_mem_anchor hr hunif hnot2 hA hd hp x.property
  have hxF (x : A) : x.val ∈ F x := by
    have h := Finset.mem_sdiff.mp ((hred x).symm ▸ Finset.mem_singleton_self x.val)
    exact h.1
  have hfred (x : A) (z : V) (hz : z ∈ F x) (hzB : z ∉ B) : z = x.val := by
    have : z ∈ F x \ B := Finset.mem_sdiff.mpr ⟨hz, hzB⟩
    rwa [hred x, Finset.mem_singleton] at this
  have hFinj : Function.Injective F := by
    intro x y hxy
    apply Subtype.ext
    apply hfred y x.val
    · rw [← hxy]; exact hxF x
    · exact Finset.disjoint_left.mp hd x.property
  have hdegree (b : V) (hb : b ∈ B) :
      r - t ≤ (Finset.univ.filter fun y : A => b ∈ F y).card := by
    obtain ⟨E, hE, hEA, hEB⟩ :=
      exists_edge_inter_eq_singleton_of_minimal_properBipartitionSet hB_sub hd hp hmin hb
    have hother : (Finset.univ.filter fun y : A => b ∉ F y).card ≤ (E ∩ A).card := by
      apply Finset.card_le_card_of_injOn (fun y : A => y.val)
      · intro y hy
        have hyb : b ∉ F y := (Finset.mem_filter.mp hy).2
        obtain ⟨z, hz⟩ := hinter E hE (F y) (hFG y)
        obtain ⟨hzE, hzF⟩ := Finset.mem_inter.mp hz
        have hzB : z ∉ B := by
          intro hzB
          have hzb : z = b := by
            have hz_in : z ∈ E ∩ B := Finset.mem_inter.mpr ⟨hzE, hzB⟩
            rwa [hEB, Finset.mem_singleton] at hz_in
          exact hyb (hzb ▸ hzF)
        have hzy := hfred y z hzF hzB
        exact Finset.mem_inter.mpr ⟨by simpa only [hzy] using hzE, y.property⟩
      · exact fun x _ y _ h => Subtype.ext h
    have hcount :
        (Finset.univ.filter fun y : A => b ∈ F y).card +
          (Finset.univ.filter fun y : A => b ∉ F y).card = r := by
      rw [Finset.card_filter_add_card_filter_not]
      simpa using hunif A hA
    have htE := ht E hE A hA hEA
    omega
  let x : A := Classical.choice hA_sub
  let P : Finset V := F x ∩ B
  have hP : P.card = r - 1 := by
    have h := Finset.card_inter_add_card_sdiff (F x) B
    rw [hred x, Finset.card_singleton, hunif (F x) (hFG x)] at h
    dsimp [P]
    omega
  have hdouble :
      (∑ y : A, (P.filter fun b => b ∈ F y).card) =
        ∑ b ∈ P, (Finset.univ.filter fun y : A => b ∈ F y).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun y : A => fun b : V => b ∈ F y)
  have hlower : P.card * (r - t) ≤ ∑ b ∈ P, (Finset.univ.filter fun y : A => b ∈ F y).card := by
    calc
      P.card * (r - t) = ∑ _b ∈ P, (r - t) := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun b hb => hdegree b (Finset.mem_inter.mp hb).2
  have hdiag : (P.filter fun b => b ∈ F x).card = P.card := by
    congr 1
    apply Finset.filter_eq_self.mpr
    intro b hb
    exact (Finset.mem_inter.mp hb).1
  have hupper : (∑ y : A, (P.filter fun b => b ∈ F y).card) ≤ P.card + (r - 1) * t := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x), hdiag]
    have hbound : (∑ y ∈ Finset.univ.erase x, (P.filter fun b => b ∈ F y).card) ≤ (r - 1) * t := by
      calc
        _ ≤ ∑ _y ∈ Finset.univ.erase x, t := by
          apply Finset.sum_le_sum
          intro y hy
          have hyx := (Finset.mem_erase.mp hy).1
          calc
            (P.filter fun b => b ∈ F y).card ≤ (F x ∩ F y).card := by
              apply Finset.card_le_card
              intro b hb
              obtain ⟨hbP, hby⟩ := Finset.mem_filter.mp hb
              exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hbP).1, hby⟩
            _ ≤ t := ht (F x) (hFG x) (F y) (hFG y) (fun h => hyx (hFinj h).symm)
        _ = (r - 1) * t := by simp [hunif A hA, mul_comm]
    omega
  rw [← hdouble, hP] at hlower
  rw [hP] at hupper
  have hrt : r - t ≤ t + 1 := by
    by_contra hh
    have hh_lt : t + 1 < r - t := by omega
    have hmul := Nat.mul_lt_mul_of_pos_left hh_lt (by omega : 0 < r - 1)
    nlinarith
  omega

end

/-! ## Section 5: Zero-`sorry` Conditional & Unconditional Reductions to `FormalConjectures.ErdosProblems.«836»` -/

section
variable {V : Type*}

open _root_.Finset in
/-- Every edge has exactly `r` vertices (`FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite`). -/
def _root_.Finset.IsUniform (H : Finset (Finset V)) (r : ℕ) : Prop := ∀ e ∈ H, e.card = r

open _root_.Finset in
/-- A weak proper coloring has no monochromatic edge (`FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite`). -/
def _root_.Finset.IsProperHypergraphColoring (H : Finset (Finset V)) {C : Type*} (c : V → C) : Prop :=
  ∀ e ∈ H, ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y

open _root_.Finset in
/-- The edge family admits a weak proper coloring with `k` colors (`FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite`). -/
def _root_.Finset.HypergraphColorable (H : Finset (Finset V)) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, H.IsProperHypergraphColoring c

open _root_.Finset in
/-- The weak chromatic number is exactly `k` (`FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite`). -/
def _root_.Finset.HasHypergraphChromaticNumber (H : Finset (Finset V)) (k : ℕ) : Prop :=
  H.HypergraphColorable k ∧ ∀ j < k, ¬ H.HypergraphColorable j

end

section

variable {V : Type*}

/-- Equivalence between `Finset.IsUniform H r` (`FormalConjectures`) and `Erdos836.IsUniform r H`. -/
theorem finset_isUniform_iff_isUniform {r : ℕ} {H : Finset (Finset V)} :
    H.IsUniform r ↔ IsUniform r H := Iff.rfl

/-- Equivalence between `H.HasHypergraphChromaticNumber 3` (`FormalConjectures`) and
`Erdos836.HasChromaticNumberThree H`. -/
theorem finset_hasHypergraphChromaticNumber_three_iff_hasChromaticNumberThree
    {H : Finset (Finset V)} :
    H.HasHypergraphChromaticNumber 3 ↔ HasChromaticNumberThree H := by
  constructor
  · intro h
    exact ⟨h.1, h.2 2 (by decide)⟩
  · intro h
    refine ⟨h.1, fun j hj hjcol => ?_⟩
    exact h.2 (isKColorable_mono_colors (by omega : j ≤ 2) hjcol)

/-- Equivalence between `(H : Set (Finset V)).Intersecting` (`Mathlib`/`FormalConjectures`) and
`Erdos836.IsIntersecting H`. -/
theorem set_intersecting_iff_isIntersecting [DecidableEq V] {H : Finset (Finset V)} :
    (H : Set (Finset V)).Intersecting ↔ IsIntersecting H := by
  constructor
  · intro h e₁ he₁ e₂ he₂
    exact Finset.not_disjoint_iff_nonempty_inter.mp (h he₁ he₂)
  · intro h e₁ he₁ e₂ he₂
    exact Finset.not_disjoint_iff_nonempty_inter.mpr (h e₁ he₁ e₂ he₂)

/-- **Zero-`sorry` Conditional Disproof Reduction for `erdos_836.parts.i`**:
If for every `C > 0` there exists `r ≥ 2` and a 3-chromatic intersecting `r`-uniform hypergraph `H`
on `Fin n` with `C * (r : ℝ)^2 < ((activeVertices H).card : ℝ)`, then the literal RHS of
`erdos_836.parts.i` is `False`. -/
theorem not_erdos_836_parts_i_rhs_of_superquadratic_witnesses
    (h_alon : ∀ C : ℝ, 0 < C → ∃ r : ℕ, 2 ≤ r ∧
      ∃ (n : ℕ) (H : Finset (Finset (Fin n))),
        IsUniform r H ∧ IsIntersecting H ∧ HasChromaticNumberThree H ∧
          C * (r : ℝ) ^ 2 < ((activeVertices H).card : ℝ)) :
    ¬ (∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 2 ≤ r →
      ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
        H.IsUniform r → H.HasHypergraphChromaticNumber 3 →
          (H : Set (Finset (Fin n))).Intersecting →
            ((H.biUnion id).card : ℝ) ≤ C * (r : ℝ) ^ 2) := by
  rintro ⟨C, hC, hbound⟩
  obtain ⟨r, hr, n, H, hunif, hinter, hchrom, hgt⟩ := h_alon C hC
  have hle := hbound r hr n H
    (finset_isUniform_iff_isUniform.mpr hunif)
    (finset_hasHypergraphChromaticNumber_three_iff_hasChromaticNumberThree.mpr hchrom)
    (set_intersecting_iff_isIntersecting.mpr hinter)
  change ((activeVertices H).card : ℝ) ≤ C * (r : ℝ) ^ 2 at hle
  linarith

/-- **Exact Equivalence Between the `erdos_836.parts.ii` RHS and `Erdos836LinearIntersectionConjecture`**: -/
theorem erdos_836_parts_ii_rhs_iff_erdos836LinearIntersectionConjecture :
    (∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 2 ≤ r →
      ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
        H.IsUniform r → H.HasHypergraphChromaticNumber 3 →
          (H : Set (Finset (Fin n))).Intersecting →
            ∃ e ∈ H, ∃ f ∈ H, e ≠ f ∧ c * (r : ℝ) ≤ ((e ∩ f).card : ℝ)) ↔
      Erdos836LinearIntersectionConjecture := by
  unfold Erdos836LinearIntersectionConjecture
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, fun r hr n H hunif hinter hchrom => ?_⟩
    exact h r hr n H
      (finset_isUniform_iff_isUniform.mpr hunif)
      (finset_hasHypergraphChromaticNumber_three_iff_hasChromaticNumberThree.mpr hchrom)
      (set_intersecting_iff_isIntersecting.mpr hinter)
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, fun r hr n H hunif hchrom hinter => ?_⟩
    exact h r hr n H
      (finset_isUniform_iff_isUniform.mp hunif)
      (set_intersecting_iff_isIntersecting.mp hinter)
      (finset_hasHypergraphChromaticNumber_three_iff_hasChromaticNumberThree.mp hchrom)

/-- **Unconditional Proof of `Erdos836LinearIntersectionConjecture` (`c = 1 / 3`)**: -/
theorem erdos836LinearIntersectionConjecture_proved :
    Erdos836LinearIntersectionConjecture := by
  refine ⟨1 / 3, by norm_num, ?_⟩
  intro r hr n H hunif hinter hchrom
  by_contra hnot
  have hle : ∀ e ∈ H, ∀ f ∈ H, e ≠ f → (e ∩ f).card ≤ (r - 1) / 3 := by
    intro e he f hf hne
    have hsmall : ¬ (1 / 3 : ℝ) * (r : ℝ) ≤ ((e ∩ f).card : ℝ) :=
      fun h => hnot ⟨e, he, f, hf, hne, h⟩
    have hreal : (3 : ℝ) * ((e ∩ f).card : ℝ) < (r : ℝ) := by linarith
    have hnat : 3 * (e ∩ f).card < r := by exact_mod_cast hreal
    omega
  have h := r_le_two_mul_add_one_of_forall_card_inter_le hr hunif hinter hchrom.2 hle
  omega

/-- **Unconditional Proof of the `FormalConjectures` `erdos_836.parts.ii` RHS (`c = 1 / 3`)**: -/
theorem erdos_836_parts_ii_rhs_proved :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 2 ≤ r →
      ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
        H.IsUniform r → H.HasHypergraphChromaticNumber 3 →
          (H : Set (Finset (Fin n))).Intersecting →
            ∃ e ∈ H, ∃ f ∈ H, e ≠ f ∧ c * (r : ℝ) ≤ ((e ∩ f).card : ℝ) :=
  erdos_836_parts_ii_rhs_iff_erdos836LinearIntersectionConjecture.mpr
    erdos836LinearIntersectionConjecture_proved

/-- **Unconditional Proof of `erdos_836.parts.ii` (`True ↔ ...`)**: -/
theorem erdos_836_parts_ii_proved :
    True ↔ ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 2 ≤ r →
      ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
        H.IsUniform r → H.HasHypergraphChromaticNumber 3 →
          (H : Set (Finset (Fin n))).Intersecting →
            ∃ e ∈ H, ∃ f ∈ H, e ≠ f ∧ c * (r : ℝ) ≤ ((e ∩ f).card : ℝ) :=
  ⟨fun _ => erdos_836_parts_ii_rhs_proved, fun _ => trivial⟩

end

/-! ## Section 6: General-`r` Alon Equitable-Partition Hypergraph & Unconditional Disproof of `erdos_836.parts.i` -/

section

variable {V W : Type*}

/-- Pushforward of a finite hypergraph `H` along an injective vertex map `f : V ↪ W`. -/
def mapHypergraph [DecidableEq V] [DecidableEq W] (f : V ↪ W) (H : Finset (Finset V)) :
    Finset (Finset W) :=
  H.map (Finset.mapEmbedding f).toEmbedding

/-- Pushing a hypergraph forward along an injection preserves `r`-uniformity. -/
theorem isUniform_mapHypergraph [DecidableEq V] [DecidableEq W] {r : ℕ}
    (f : V ↪ W) {H : Finset (Finset V)} (hunif : IsUniform r H) :
    IsUniform r (mapHypergraph f H) := by
  intro e he
  rcases Finset.mem_map.mp he with ⟨a, ha, rfl⟩
  simpa using hunif a ha

/-- Pushing a hypergraph forward along an injection preserves the intersecting property. -/
theorem isIntersecting_mapHypergraph [DecidableEq V] [DecidableEq W]
    (f : V ↪ W) {H : Finset (Finset V)} (hinter : IsIntersecting H) :
    IsIntersecting (mapHypergraph f H) := by
  intro e₁ he₁ e₂ he₂
  rcases Finset.mem_map.mp he₁ with ⟨a₁, ha₁, rfl⟩
  rcases Finset.mem_map.mp he₂ with ⟨a₂, ha₂, rfl⟩
  obtain ⟨x, hx⟩ := hinter a₁ ha₁ a₂ ha₂
  rcases Finset.mem_inter.mp hx with ⟨hx1, hx2⟩
  exact ⟨f x, Finset.mem_inter.mpr ⟨Finset.mem_map_of_mem f hx1, Finset.mem_map_of_mem f hx2⟩⟩

/-- Pushing a non-2-colourable hypergraph forward along an injection preserves non-2-colourability. -/
theorem not_isTwoColorable_mapHypergraph [DecidableEq V] [DecidableEq W]
    (f : V ↪ W) {H : Finset (Finset V)} (hnot2 : ¬ IsTwoColorable H) :
    ¬ IsTwoColorable (mapHypergraph f H) := by
  rintro ⟨c, hc⟩
  apply hnot2
  refine ⟨fun x => c (f x), fun e he => ?_⟩
  have he_map : e.map f ∈ mapHypergraph f H :=
    Finset.mem_map.mpr ⟨e, he, rfl⟩
  obtain ⟨u, hu, v, hv, hne⟩ := hc (e.map f) he_map
  rcases Finset.mem_map.mp hu with ⟨x, hx, rfl⟩
  rcases Finset.mem_map.mp hv with ⟨y, hy, rfl⟩
  exact ⟨x, hx, y, hy, hne⟩

/-- Pushing a hypergraph forward along an injection preserves the active-vertex count. -/
theorem card_activeVertices_mapHypergraph [DecidableEq V] [DecidableEq W]
    (f : V ↪ W) (H : Finset (Finset V)) :
    (activeVertices (mapHypergraph f H)).card = (activeVertices H).card := by
  have heq : activeVertices (mapHypergraph f H) = (activeVertices H).map f := by
    ext w
    simp [activeVertices, mapHypergraph]
    tauto
  rw [heq, Finset.card_map]

/-- Any non-zero element of `Fin 2` equals `1`. -/
theorem fin_two_eq_one_of_ne_zero {a : Fin 2} (ha : a ≠ 0) : a = 1 := by
  ext
  have hlt := a.isLt
  have hne : a.val ≠ 0 := fun h => ha (Fin.ext h)
  change a.val = 1
  omega

/-- Characterization of `a ≠ 0` in `Fin 2`. -/
theorem fin_two_ne_zero_iff_eq_one {a : Fin 2} : a ≠ 0 ↔ a = 1 :=
  ⟨fin_two_eq_one_of_ne_zero, by rintro rfl; decide⟩

/-- Half-central binomial identity `C(2r - 3, r - 2) = C(2r - 2, r - 1) / 2` for `r ≥ 2`. -/
theorem choose_two_mul_sub_three_eq_half {r : ℕ} (hr : 2 ≤ r) :
    Nat.choose (2 * r - 3) (r - 2) = Nat.choose (2 * r - 2) (r - 1) / 2 := by
  have h1 : 2 * r - 2 = (2 * r - 3) + 1 := by omega
  have h2 : r - 1 = (r - 2) + 1 := by omega
  have hsymm : Nat.choose (2 * r - 3) (r - 1) = Nat.choose (2 * r - 3) (r - 2) := by
    have hsub : 2 * r - 3 - (r - 1) = r - 2 := by omega
    rw [← hsub]
    exact (Nat.choose_symm (by omega : r - 1 ≤ 2 * r - 3)).symm
  have hpascal := Nat.choose_succ_succ (2 * r - 3) (r - 2)
  dsimp only [Nat.succ_eq_add_one] at hpascal
  rw [← h1, ← h2, hsymm] at hpascal
  omega

/-- Ambient vertex type for Alon's equitable-partition hypergraph of uniformity `r`. -/
abbrev AlonVertex (r : ℕ) := Fin (2 * r - 2) ⊕ Finset (Fin (2 * r - 2))

/-- Canonical representative of the 2-partition `{S, univ \ S}` of `Fin (2 * r - 2)`:
selects whichever part contains the base vertex with value `0`. -/
def alonCanonPart (r : ℕ) (S : Finset (Fin (2 * r - 2))) : Finset (Fin (2 * r - 2)) :=
  if ∃ x ∈ S, x.val = 0 then S else Finset.univ \ S

/-- Explicit `if-then-else` characterization of `alonCanonPart r S` for `r ≥ 2`. -/
theorem alonCanonPart_eq_ite {r : ℕ} (hr : 2 ≤ r) (S : Finset (Fin (2 * r - 2))) :
    let x₀ : Fin (2 * r - 2) := ⟨0, by omega⟩
    alonCanonPart r S = if x₀ ∈ S then S else Finset.univ \ S := by
  intro x₀
  unfold alonCanonPart
  have hiff : (∃ x ∈ S, x.val = 0) ↔ x₀ ∈ S := by
    constructor
    · rintro ⟨x, hx, hval⟩
      have hx0 : x = x₀ := Fin.ext hval
      rwa [← hx0]
    · intro hx₀
      exact ⟨x₀, hx₀, rfl⟩
  by_cases hx : x₀ ∈ S <;> simp [hiff, hx]

/-- Complement invariance of `alonCanonPart`: `S` and `univ \ S` map to the same canonical part. -/
theorem alonCanonPart_sdiff_univ {r : ℕ} (hr : 2 ≤ r) (S : Finset (Fin (2 * r - 2))) :
    alonCanonPart r (Finset.univ \ S) = alonCanonPart r S := by
  rw [alonCanonPart_eq_ite hr (Finset.univ \ S), alonCanonPart_eq_ite hr S]
  let x₀ : Fin (2 * r - 2) := ⟨0, by omega⟩
  by_cases hx : x₀ ∈ S <;> simp [hx]

/-- If `S` contains the base vertex `0`, then `alonCanonPart r S = S`. -/
theorem alonCanonPart_of_mem_zero {r : ℕ} {S : Finset (Fin (2 * r - 2))}
    {x₀ : Fin (2 * r - 2)} (hx₀ : x₀ ∈ S) (hval : x₀.val = 0) :
    alonCanonPart r S = S := by
  unfold alonCanonPart
  have hex : ∃ x ∈ S, x.val = 0 := ⟨x₀, hx₀, hval⟩
  simp [hex]

/-- Type-1 edge of Alon's hypergraph: an `r`-element subset `T ⊆ X`. -/
def alonType1Edge (r : ℕ) (T : Finset (Fin (2 * r - 2))) : Finset (AlonVertex r) :=
  T.map Function.Embedding.inl

/-- Type-2 edge of Alon's hypergraph: an `(r - 1)`-element subset `S ⊆ X` together with the
vertex in `Y` indexing the induced partition `{S, X \ S}`. -/
def alonType2Edge (r : ℕ) (S : Finset (Fin (2 * r - 2))) : Finset (AlonVertex r) :=
  insert (Sum.inr (alonCanonPart r S)) (S.map Function.Embedding.inl)

/-- All Type-1 edges of Alon's hypergraph for uniformity `r`. -/
def alonType1Family (r : ℕ) : Finset (Finset (AlonVertex r)) :=
  ((Finset.univ : Finset (Fin (2 * r - 2))).powersetCard r).image (alonType1Edge r)

/-- All Type-2 edges of Alon's hypergraph for uniformity `r`. -/
def alonType2Family (r : ℕ) : Finset (Finset (AlonVertex r)) :=
  ((Finset.univ : Finset (Fin (2 * r - 2))).powersetCard (r - 1)).image (alonType2Edge r)

/-- Alon's equitable-partition hypergraph for uniformity `r` on `AlonVertex r`. -/
def alonSumHypergraph (r : ℕ) : Finset (Finset (AlonVertex r)) :=
  alonType1Family r ∪ alonType2Family r

theorem card_alonType1Edge {r : ℕ} (T : Finset (Fin (2 * r - 2))) :
    (alonType1Edge r T).card = T.card := by
  simp [alonType1Edge]

theorem card_alonType2Edge {r : ℕ} (S : Finset (Fin (2 * r - 2))) :
    (alonType2Edge r S).card = S.card + 1 := by
  unfold alonType2Edge
  rw [Finset.card_insert_of_notMem] <;> simp

/-- Alon's hypergraph `alonSumHypergraph r` is `r`-uniform for all `r ≥ 1`. -/
theorem isUniform_alonSumHypergraph {r : ℕ} (hr : 1 ≤ r) :
    IsUniform r (alonSumHypergraph r) := by
  intro e he
  rcases Finset.mem_union.mp he with he1 | he2
  · rcases Finset.mem_image.mp he1 with ⟨T, hT, rfl⟩
    rw [card_alonType1Edge, (Finset.mem_powersetCard.mp hT).2]
  · rcases Finset.mem_image.mp he2 with ⟨S, hS, rfl⟩
    rw [card_alonType2Edge, (Finset.mem_powersetCard.mp hS).2]
    omega

theorem nonempty_inter_of_card_add_gt {r : ℕ} {A B : Finset (Fin (2 * r - 2))}
    (hcard : 2 * r - 2 < A.card + B.card) :
    (A ∩ B).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr h
  have hunion : (A ∪ B).card ≤ 2 * r - 2 := by
    calc (A ∪ B).card ≤ (Finset.univ : Finset (Fin (2 * r - 2))).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = 2 * r - 2 := by simp
  rw [Finset.card_union_of_disjoint hdisj] at hunion
  omega

theorem eq_sdiff_univ_of_disjoint_of_card_eq {r : ℕ} {S₁ S₂ : Finset (Fin (2 * r - 2))}
    (h1 : S₁.card = r - 1) (h2 : S₂.card = r - 1) (hdisj : Disjoint S₁ S₂) :
    S₂ = Finset.univ \ S₁ := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hdisj.symm hx⟩
  · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _)]
    simp [h1, h2]
    omega

/-- Alon's hypergraph `alonSumHypergraph r` is intersecting for all `r ≥ 2`. -/
theorem isIntersecting_alonSumHypergraph {r : ℕ} (hr : 2 ≤ r) :
    IsIntersecting (alonSumHypergraph r) := by
  intro e₁ he₁ e₂ he₂
  rcases Finset.mem_union.mp he₁ with h1 | h1 <;> rcases Finset.mem_union.mp he₂ with h2 | h2
  · rcases Finset.mem_image.mp h1 with ⟨T₁, hT₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨T₂, hT₂, rfl⟩
    have hc1 := (Finset.mem_powersetCard.mp hT₁).2
    have hc2 := (Finset.mem_powersetCard.mp hT₂).2
    obtain ⟨x, hx⟩ := nonempty_inter_of_card_add_gt (A := T₁) (B := T₂) (by omega)
    rcases Finset.mem_inter.mp hx with ⟨hx1, hx2⟩
    refine ⟨Sum.inl x, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩ <;> simp [alonType1Edge, hx1, hx2]
  · rcases Finset.mem_image.mp h1 with ⟨T₁, hT₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨S₂, hS₂, rfl⟩
    have hc1 := (Finset.mem_powersetCard.mp hT₁).2
    have hc2 := (Finset.mem_powersetCard.mp hS₂).2
    obtain ⟨x, hx⟩ := nonempty_inter_of_card_add_gt (A := T₁) (B := S₂) (by omega)
    rcases Finset.mem_inter.mp hx with ⟨hx1, hx2⟩
    refine ⟨Sum.inl x, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · simp [alonType1Edge, hx1]
    · simp [alonType2Edge, hx2]
  · rcases Finset.mem_image.mp h1 with ⟨S₁, hS₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨T₂, hT₂, rfl⟩
    have hc1 := (Finset.mem_powersetCard.mp hS₁).2
    have hc2 := (Finset.mem_powersetCard.mp hT₂).2
    obtain ⟨x, hx⟩ := nonempty_inter_of_card_add_gt (A := S₁) (B := T₂) (by omega)
    rcases Finset.mem_inter.mp hx with ⟨hx1, hx2⟩
    refine ⟨Sum.inl x, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · simp [alonType2Edge, hx1]
    · simp [alonType1Edge, hx2]
  · rcases Finset.mem_image.mp h1 with ⟨S₁, hS₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨S₂, hS₂, rfl⟩
    have hc1 := (Finset.mem_powersetCard.mp hS₁).2
    have hc2 := (Finset.mem_powersetCard.mp hS₂).2
    by_cases hne : (S₁ ∩ S₂).Nonempty
    · obtain ⟨x, hx⟩ := hne
      rcases Finset.mem_inter.mp hx with ⟨hx1, hx2⟩
      refine ⟨Sum.inl x, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩ <;> simp [alonType2Edge, hx1, hx2]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hdisj : Disjoint S₁ S₂ := Finset.disjoint_iff_inter_eq_empty.mpr hne
      have heq : S₂ = Finset.univ \ S₁ := eq_sdiff_univ_of_disjoint_of_card_eq hc1 hc2 hdisj
      have hcanon : alonCanonPart r S₂ = alonCanonPart r S₁ := by
        rw [heq, alonCanonPart_sdiff_univ hr]
      refine ⟨Sum.inr (alonCanonPart r S₁), Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · simp [alonType2Edge]
      · simp [alonType2Edge, hcanon]

theorem card_filter_color_le_sub_one_of_isProperColoring {r : ℕ}
    {c : AlonVertex r → Fin 2} (hc : IsProperColoring (alonSumHypergraph r) c) (k : Fin 2) :
    ((Finset.univ : Finset (Fin (2 * r - 2))).filter (fun x => c (Sum.inl x) = k)).card ≤ r - 1 := by
  by_contra hlt
  have hge : r ≤ ((Finset.univ : Finset (Fin (2 * r - 2))).filter (fun x => c (Sum.inl x) = k)).card := by omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge
  have hTmem : alonType1Edge r T ∈ alonSumHypergraph r := by
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩, rfl⟩
  obtain ⟨u, hu, v, hv, hne⟩ := hc (alonType1Edge r T) hTmem
  rcases Finset.mem_map.mp hu with ⟨x, hx, rfl⟩
  rcases Finset.mem_map.mp hv with ⟨y, hy, rfl⟩
  have hcx : c (Sum.inl x) = k := (Finset.mem_filter.mp (hTsub hx)).2
  have hcy : c (Sum.inl y) = k := (Finset.mem_filter.mp (hTsub hy)).2
  exact hne (hcx.trans hcy.symm)

/-- Alon's hypergraph `alonSumHypergraph r` is not 2-colourable for all `r ≥ 2`. -/
theorem not_isTwoColorable_alonSumHypergraph {r : ℕ} (hr : 2 ≤ r) :
    ¬ IsTwoColorable (alonSumHypergraph r) := by
  rintro ⟨c, hc⟩
  let X₀ := (Finset.univ : Finset (Fin (2 * r - 2))).filter (fun x => c (Sum.inl x) = 0)
  let X₁ := (Finset.univ : Finset (Fin (2 * r - 2))).filter (fun x => c (Sum.inl x) = 1)
  have h0_le : X₀.card ≤ r - 1 := card_filter_color_le_sub_one_of_isProperColoring hc 0
  have h1_le : X₁.card ≤ r - 1 := card_filter_color_le_sub_one_of_isProperColoring hc 1
  have hX₁_eq : X₁ = Finset.univ \ X₀ := by
    ext x
    simp only [X₀, X₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      fin_two_ne_zero_iff_eq_one]
  have hsum : X₀.card + X₁.card = 2 * r - 2 := by
    rw [hX₁_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _)]
    have : X₀.card ≤ (Finset.univ : Finset (Fin (2 * r - 2))).card := Finset.card_le_card (Finset.subset_univ _)
    simp at this ⊢
    omega
  have h0_card : X₀.card = r - 1 := by omega
  have h1_card : X₁.card = r - 1 := by omega
  let P := alonCanonPart r X₀
  have hP1 : alonCanonPart r X₁ = P := by
    dsimp [P]
    rw [hX₁_eq, alonCanonPart_sdiff_univ hr]
  by_cases hcp : c (Sum.inr P) = 0
  · have hmem0 : alonType2Edge r X₀ ∈ alonSumHypergraph r := by
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨X₀, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h0_card⟩, rfl⟩
    obtain ⟨u, hu, v, hv, hne⟩ := hc (alonType2Edge r X₀) hmem0
    have hcol : ∀ w ∈ alonType2Edge r X₀, c w = 0 := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw1
      · exact hcp
      · rcases Finset.mem_map.mp hw1 with ⟨x, hx, rfl⟩
        exact (Finset.mem_filter.mp hx).2
    exact hne ((hcol u hu).trans (hcol v hv).symm)
  · have hcp1 : c (Sum.inr P) = 1 := fin_two_eq_one_of_ne_zero hcp
    have hmem1 : alonType2Edge r X₁ ∈ alonSumHypergraph r := by
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨X₁, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h1_card⟩, rfl⟩
    obtain ⟨u, hu, v, hv, hne⟩ := hc (alonType2Edge r X₁) hmem1
    have hcol : ∀ w ∈ alonType2Edge r X₁, c w = 1 := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw1
      · rw [hP1]; exact hcp1
      · rcases Finset.mem_map.mp hw1 with ⟨x, hx, rfl⟩
        exact (Finset.mem_filter.mp hx).2
    exact hne ((hcol u hu).trans (hcol v hv).symm)

/-- Active-vertex lower bound for `alonSumHypergraph r`:
`alonVertexCount r ≤ (activeVertices (alonSumHypergraph r)).card` for all `r ≥ 2`. -/
theorem alonVertexCount_le_card_activeVertices_alonSumHypergraph {r : ℕ} (hr : 2 ≤ r) :
    alonVertexCount r ≤ (activeVertices (alonSumHypergraph r)).card := by
  let x₀ : Fin (2 * r - 2) := ⟨0, by omega⟩
  let Xset : Finset (AlonVertex r) :=
    (Finset.univ : Finset (Fin (2 * r - 2))).map Function.Embedding.inl
  let Ybase : Finset (Finset (Fin (2 * r - 2))) :=
    (((Finset.univ : Finset (Fin (2 * r - 2))).erase x₀).powersetCard (r - 2))
  let Yset : Finset (AlonVertex r) :=
    Ybase.image (fun A => Sum.inr (insert x₀ A))
  have hXsub : Xset ⊆ activeVertices (alonSumHypergraph r) := by
    intro v hv
    rcases Finset.mem_map.mp hv with ⟨x, _, rfl⟩
    have hcard_er : ((Finset.univ : Finset (Fin (2 * r - 2))).erase x).card = 2 * r - 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x)]
      simp
      omega
    obtain ⟨B, hBsub, hBcard⟩ :=
      Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin (2 * r - 2))).erase x)
        (n := r - 2) (by omega)
    let S := insert x B
    have hxB : x ∉ B := fun h => (Finset.mem_erase.mp (hBsub h)).1 rfl
    have hScard : S.card = r - 1 := by
      dsimp [S]
      rw [Finset.card_insert_of_notMem hxB, hBcard]
      omega
    have hSmem : alonType2Edge r S ∈ alonSumHypergraph r := by
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩, rfl⟩
    refine mem_activeVertices_of_mem_edge hSmem ?_
    apply Finset.mem_insert_of_mem
    exact Finset.mem_map.mpr ⟨x, Finset.mem_insert_self x B, rfl⟩
  have hYsub : Yset ⊆ activeVertices (alonSumHypergraph r) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨A, hA, rfl⟩
    rcases Finset.mem_powersetCard.mp hA with ⟨hAsub, hAcard⟩
    have hx₀A : x₀ ∉ A := fun h => (Finset.mem_erase.mp (hAsub h)).1 rfl
    let S := insert x₀ A
    have hScard : S.card = r - 1 := by
      dsimp [S]
      rw [Finset.card_insert_of_notMem hx₀A, hAcard]
      omega
    have hSmem : alonType2Edge r S ∈ alonSumHypergraph r := by
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩, rfl⟩
    have hcanon : alonCanonPart r S = S :=
      alonCanonPart_of_mem_zero (Finset.mem_insert_self x₀ A) rfl
    refine mem_activeVertices_of_mem_edge hSmem ?_
    unfold alonType2Edge
    rw [hcanon]
    exact Finset.mem_insert_self _ _
  have hdisj : Disjoint Xset Yset := by
    rw [Finset.disjoint_left]
    intro v hvX hvY
    rcases Finset.mem_map.mp hvX with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hvY with ⟨A, _, h_eq⟩
    simp at h_eq
  have hYcard : Yset.card = Nat.choose (2 * r - 3) (r - 2) := by
    dsimp [Yset]
    rw [Finset.card_image_of_injOn]
    · dsimp [Ybase]
      rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ x₀)]
      simp [show 2 * r - 2 - 1 = 2 * r - 3 by omega]
    · intro A₁ hA₁ A₂ hA₂ h_eq
      injection h_eq with hins
      have hx1 : x₀ ∉ A₁ := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hA₁).1 h)).1 rfl
      have hx2 : x₀ ∉ A₂ := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hA₂).1 h)).1 rfl
      have her := congrArg (fun S : Finset (Fin (2 * r - 2)) => S.erase x₀) hins
      simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using her
  have hXcard : Xset.card = 2 * r - 2 := by
    dsimp [Xset]
    simp
  have hunion_le : (Xset ∪ Yset).card ≤ (activeVertices (alonSumHypergraph r)).card :=
    Finset.card_le_card (Finset.union_subset hXsub hYsub)
  rw [Finset.card_union_of_disjoint hdisj, hXcard, hYcard, choose_two_mul_sub_three_eq_half hr] at hunion_le
  exact hunion_le

/-- **Alon's Equitable-Partition Construction on `Fin n` for All `r ≥ 2`**:
For every `r ≥ 2`, there exist `n : ℕ` and an `r`-uniform intersecting 3-chromatic hypergraph `H`
on `Fin n` with at least `alonVertexCount r = (2r - 2) + C(2r - 2, r - 1) / 2` active vertices. -/
theorem exists_alon_fin_hypergraph {r : ℕ} (hr : 2 ≤ r) :
    ∃ (n : ℕ) (H : Finset (Finset (Fin n))),
      IsUniform r H ∧ IsIntersecting H ∧ HasChromaticNumberThree H ∧
        alonVertexCount r ≤ (activeVertices H).card := by
  let f := (Fintype.equivFin (AlonVertex r)).toEmbedding
  let H := mapHypergraph f (alonSumHypergraph r)
  have hunif : IsUniform r H :=
    isUniform_mapHypergraph f (isUniform_alonSumHypergraph (by omega))
  have hinter : IsIntersecting H :=
    isIntersecting_mapHypergraph f (isIntersecting_alonSumHypergraph hr)
  have hnot2 : ¬ IsTwoColorable H :=
    not_isTwoColorable_mapHypergraph f (not_isTwoColorable_alonSumHypergraph hr)
  have hchrom : HasChromaticNumberThree H :=
    (hasChromaticNumberThree_iff_not_isTwoColorable_of_isIntersecting hr hunif hinter).mpr hnot2
  refine ⟨Fintype.card (AlonVertex r), H, hunif, hinter, hchrom, ?_⟩
  rw [card_activeVertices_mapHypergraph]
  exact alonVertexCount_le_card_activeVertices_alonSumHypergraph hr

/-- Elementary exponential growth inequality `(m + 2) * (m + 10)^2 < 2^(m + 8)` for all `m : ℕ`. -/
theorem mul_add_ten_sq_lt_two_pow (m : ℕ) :
    (m + 2) * (m + 10) ^ 2 < 2 ^ (m + 8) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hstep : (m + 1 + 2) * (m + 1 + 10) ^ 2 ≤ 2 * ((m + 2) * (m + 10) ^ 2) := by
      have hm2 : 0 ≤ m ^ 2 := Nat.zero_le _
      have hm3 : 0 ≤ m ^ 3 := Nat.zero_le _
      linarith
    have hpow : 2 ^ (m + 1 + 8) = 2 * 2 ^ (m + 8) := by
      rw [show m + 1 + 8 = (m + 8) + 1 by omega, pow_succ, mul_comm]
    omega

/-- For every real constant `C`, there exists `r ≥ 2` and a 3-chromatic intersecting `r`-uniform
hypergraph `H` on `Fin n` with `C * (r : ℝ)^2 < ((activeVertices H).card : ℝ)`. -/
theorem exists_superquadratic_alon_witness (C : ℝ) :
    ∃ r : ℕ, 2 ≤ r ∧
      ∃ (n : ℕ) (H : Finset (Finset (Fin n))),
        IsUniform r H ∧ IsIntersecting H ∧ HasChromaticNumberThree H ∧
          C * (r : ℝ) ^ 2 < ((activeVertices H).card : ℝ) := by
  obtain ⟨m, hm⟩ := exists_nat_gt C
  let r := m + 10
  have hr : 2 ≤ r := by omega
  obtain ⟨n, H, hunif, hinter, hchrom, hcard⟩ := exists_alon_fin_hypergraph hr
  refine ⟨r, hr, n, H, hunif, hinter, hchrom, ?_⟩
  have hlt_nat : (m + 2) * r ^ 2 < (activeVertices H).card := by
    have h1 := mul_add_ten_sq_lt_two_pow m
    have h2 := two_pow_sub_two_add_two_mul_r_sub_two_le_alonVertexCount r hr
    dsimp [r] at h2 hcard ⊢
    rw [show m + 10 - 2 = m + 8 by omega] at h2
    omega
  have hlt_real : (((m + 2) * r ^ 2 : ℕ) : ℝ) < ((activeVertices H).card : ℝ) := by
    exact_mod_cast hlt_nat
  push_cast at hlt_real
  have hr_pos : 0 < (r : ℝ) ^ 2 := by positivity
  nlinarith

/-- **Unconditional Refutation of the `FormalConjectures` `erdos_836.parts.i` RHS**: -/
theorem not_erdos_836_parts_i_rhs_proved :
    ¬ (∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 2 ≤ r →
      ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
        H.IsUniform r → H.HasHypergraphChromaticNumber 3 →
          (H : Set (Finset (Fin n))).Intersecting →
            ((H.biUnion id).card : ℝ) ≤ C * (r : ℝ) ^ 2) :=
  not_erdos_836_parts_i_rhs_of_superquadratic_witnesses (fun C _ => exists_superquadratic_alon_witness C)

/-- **Unconditional Proof of `erdos_836.parts.i` (`False ↔ ...`)**: -/
theorem erdos_836_parts_i_proved :
    False ↔ ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 2 ≤ r →
      ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
        H.IsUniform r → H.HasHypergraphChromaticNumber 3 →
          (H : Set (Finset (Fin n))).Intersecting →
            ((H.biUnion id).card : ℝ) ≤ C * (r : ℝ) ^ 2 :=
  ⟨False.elim, not_erdos_836_parts_i_rhs_proved⟩

end

end
/-! ### Upstream module `Solution.lean` -/

noncomputable section
theorem Palomar.erdos_836.parts.i :
    False ↔ ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 2 ≤ r →
      ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
        H.IsUniform r → H.HasHypergraphChromaticNumber 3 →
          (H : Set (Finset (Fin n))).Intersecting →
            ((H.biUnion id).card : ℝ) ≤ C * (r : ℝ) ^ 2 :=
  Erdos836.erdos_836_parts_i_proved

theorem Palomar.erdos_836.parts.ii :
    True ↔ ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 2 ≤ r →
      ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
        H.IsUniform r → H.HasHypergraphChromaticNumber 3 →
          (H : Set (Finset (Fin n))).Intersecting →
            ∃ e ∈ H, ∃ f ∈ H, e ≠ f ∧ c * (r : ℝ) ≤ ((e ∩ f).card : ℝ) :=
  Erdos836.erdos_836_parts_ii_proved

end

/-- Erdős Problem 836: both questions, for intersecting `r`-uniform hypergraphs with chromatic number 3.
The number of vertices (counted in the union of the edges) is not `O(r ^ 2)`, but there are always two
distinct edges meeting in at least `c * r` vertices, for an absolute `c > 0`. -/
theorem erdos_836 :
    (¬ ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 2 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
      H.IsUniform r → H.HasHypergraphChromaticNumber 3 →
        (H : Set (Finset (Fin n))).Intersecting → ((H.biUnion id).card : ℝ) ≤ C * (r : ℝ) ^ 2) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 2 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
      H.IsUniform r → H.HasHypergraphChromaticNumber 3 →
        (H : Set (Finset (Fin n))).Intersecting →
          ∃ e ∈ H, ∃ f ∈ H, e ≠ f ∧ c * (r : ℝ) ≤ ((e ∩ f).card : ℝ) :=
  ⟨fun h => Erdos836.Palomar.erdos_836.parts.i.mpr h, Erdos836.Palomar.erdos_836.parts.ii.mp True.intro⟩

#print axioms erdos_836
-- 'Erdos836.erdos_836' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos836
