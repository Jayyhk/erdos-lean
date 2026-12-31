import Mathlib

namespace Erdos546

/-
# Erdős Problem 546

Let $G$ be a graph with no isolated vertices and $m$ edges. Is it true that $R(G) \leq
2^{O(m^{1/2})}$?

The answer is **yes**, as Sudakov proved. `erdos_546` states it with an absolute constant $C$ in the
exponent.

Formalised by Linmiao Xu in `linrock/math-proofs` (`erdos-546/Proofs/Sudakov546.lean`); the 29
modules forming its import closure are flattened here in dependency order, with the `module` and
`public` keywords removed. Upstream states the final theorem as `True ↔ …`; here `erdos_546` states
the right-hand side directly. No mathematical content is changed.

Declarations that `erdos_546` does not depend on have been removed.
-/
/-! ### Upstream module `MonochromaticPairs546.lean` -/

/-!
# Monochromatic pairs for Sudakov's graph Ramsey argument

An integer version of Lemma 2.2 of Benny Sudakov,
*A conjecture of Erdős on graph Ramsey numbers*, arXiv:1002.0095.
The explicit size hypothesis avoids the vacuous negative reservoir bound
when a host is too small to contain either requested clique.
-/

section

open _root_.Finset

variable {V : Type*} [DecidableEq V]

/-- All edges within `X` and from `X` to its disjoint reservoir `Y` belong to `H`. -/
def MonoPair (H : SimpleGraph V) (X Y : Finset V) : Prop :=
  Disjoint X Y ∧ H.IsClique (X : Set V) ∧ ∀ x ∈ X, ∀ y ∈ Y, H.Adj x y

omit [DecidableEq V] in
theorem monoPair_empty (H : SimpleGraph V) (Y : Finset V) : MonoPair H ∅ Y := by
  simp [MonoPair, SimpleGraph.IsClique]

omit [DecidableEq V] in
theorem monoPair_mono {H : SimpleGraph V} {X Y X' Y' : Finset V}
    (h : MonoPair H X Y) (hX : X' ⊆ X) (hY : Y' ⊆ Y) : MonoPair H X' Y' := by
  rcases h with ⟨hd, hc, he⟩
  refine ⟨hd.mono hX hY, ?_, ?_⟩
  · exact hc.subset (by simpa using hX)
  · exact fun x hx y hy => he x (hX hx) y (hY hy)

theorem monoPair_insert {H : SimpleGraph V} {v : V} {X Y : Finset V}
    (h : MonoPair H X Y) (hvX : v ∉ X) (hvY : v ∉ Y)
    (hX : ∀ x ∈ X, H.Adj v x) (hY : ∀ y ∈ Y, H.Adj v y) :
    MonoPair H (insert v X) Y := by
  rcases h with ⟨hd, hc, he⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa using (Finset.disjoint_insert_left.mpr ⟨hvY, hd⟩)
  · intro a ha b hb hab
    simp only [Finset.mem_coe, mem_insert] at ha hb
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · exact (hab rfl).elim
      · exact hX b hb
    · rcases hb with rfl | hb
      · exact (hX a ha).symm
      · exact hc ha hb hab
  · intro a ha b hb
    rcases mem_insert.mp ha with rfl | ha
    · exact hY b hb
    · exact he a ha b hb

/-- Exact cardinality recurrence for the two neighbor colors of a vertex. -/
theorem neighbor_partition_card (H : SimpleGraph V) [DecidableRel H.Adj]
    (s : Finset V) {v : V} (hv : v ∈ s) :
    (s.filter (H.Adj v)).card + (s.filter (Hᶜ.Adj v)).card = s.card - 1 := by
  have hp : s.filter (Hᶜ.Adj v) = (s.erase v).filter (fun w => ¬ H.Adj v w) := by
    ext w
    simp [SimpleGraph.compl_adj, and_left_comm, and_assoc, eq_comm]
  have hr : s.filter (H.Adj v) = (s.erase v).filter (H.Adj v) := by
    ext w
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨hw, he⟩
      exact ⟨⟨he.ne.symm, hw⟩, he⟩
    · tauto
  rw [hp, hr, Finset.card_filter_add_card_filter_not, card_erase_of_mem hv]

/-- A recurrence with an explicit integer reservoir target. It supplies the
monochromatic-pair initialization used in the sparse graph argument. -/
theorem exists_monoPair (H : SimpleGraph V) [DecidableRel H.Adj]
    (k l r : ℕ) (s : Finset V)
    (hs : (k + l).choose k * (r + 1) ≤ s.card) :
    (∃ X Y, X ⊆ s ∧ Y ⊆ s ∧ MonoPair H X Y ∧ X.card = k ∧ r ≤ Y.card) ∨
    (∃ X Y, X ⊆ s ∧ Y ⊆ s ∧ MonoPair Hᶜ X Y ∧ X.card = l ∧ r ≤ Y.card) := by
  induction k generalizing l s with
  | zero =>
    left
    refine ⟨∅, s, empty_subset _, Subset.rfl, monoPair_empty H s, rfl, ?_⟩
    simpa using (show r ≤ s.card by simpa using (le_trans (by simp) hs))
  | succ k ihk =>
    induction l generalizing s with
    | zero =>
      right
      refine ⟨∅, s, empty_subset _, Subset.rfl, monoPair_empty Hᶜ s, rfl, ?_⟩
      simpa using (show r ≤ s.card by simpa using (le_trans (by simp) hs))
    | succ l ihl =>
      have hchoose :
          (k + 1 + (l + 1)).choose (k + 1) =
          (k + (l + 1)).choose k + (k + 1 + l).choose (k + 1) := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          (Nat.choose_succ_succ (k + l + 1) k)
      have hpos : 0 < (k + 1 + (l + 1)).choose (k + 1) :=
        Nat.choose_pos (by omega)
      have hnonempty : s.Nonempty := by
        apply card_pos.mp
        have : 0 < (k + 1 + (l + 1)).choose (k + 1) * (r + 1) :=
          Nat.mul_pos hpos (by omega)
        omega
      obtain ⟨v, hv⟩ := hnonempty
      let sr := s.filter (H.Adj v)
      let sb := s.filter (Hᶜ.Adj v)
      have hcard : sr.card + sb.card = s.card - 1 := neighbor_partition_card H s hv
      have hbranch :
          (k + (l + 1)).choose k * (r + 1) ≤ sr.card ∨
          (k + 1 + l).choose (k + 1) * (r + 1) ≤ sb.card := by
        rw [hchoose] at hs
        by_contra hn
        push Not at hn
        have hvcard : 0 < s.card := card_pos.mpr ⟨v, hv⟩
        rw [Nat.add_mul] at hs
        omega
      rcases hbranch with hr | hb
      · rcases ihk (l + 1) sr hr with hred | hblue
        · rcases hred with ⟨X, Y, hXs, hYs, hp, hX, hY⟩
          left
          refine ⟨insert v X, Y, ?_, ?_, ?_, ?_, hY⟩
          · exact insert_subset hv (hXs.trans (filter_subset _ _))
          · exact hYs.trans (filter_subset _ _)
          · apply monoPair_insert hp
            · intro hv'
              exact H.irrefl ((mem_filter.mp (hXs hv')).2)
            · intro hv'
              exact H.irrefl ((mem_filter.mp (hYs hv')).2)
            · exact fun x hx => (mem_filter.mp (hXs hx)).2
            · exact fun y hy => (mem_filter.mp (hYs hy)).2
          · rw [card_insert_of_notMem, hX]
            intro hv'
            exact H.irrefl ((mem_filter.mp (hXs hv')).2)
        · right
          rcases hblue with ⟨X, Y, hXs, hYs, hp, hX, hY⟩
          exact ⟨X, Y, hXs.trans (filter_subset _ _), hYs.trans (filter_subset _ _), hp, hX, hY⟩
      · rcases ihl sb hb with hred | hblue
        · left
          rcases hred with ⟨X, Y, hXs, hYs, hp, hX, hY⟩
          exact ⟨X, Y, hXs.trans (filter_subset _ _), hYs.trans (filter_subset _ _), hp, hX, hY⟩
        · rcases hblue with ⟨X, Y, hXs, hYs, hp, hX, hY⟩
          right
          refine ⟨insert v X, Y, ?_, ?_, ?_, ?_, hY⟩
          · exact insert_subset hv (hXs.trans (filter_subset _ _))
          · exact hYs.trans (filter_subset _ _)
          · apply monoPair_insert hp
            · intro hv'
              exact Hᶜ.irrefl ((mem_filter.mp (hXs hv')).2)
            · intro hv'
              exact Hᶜ.irrefl ((mem_filter.mp (hYs hv')).2)
            · exact fun x hx => (mem_filter.mp (hXs hx)).2
            · exact fun y hy => (mem_filter.mp (hYs hy)).2
          · rw [card_insert_of_notMem, hX]
            intro hv'
            exact Hᶜ.irrefl ((mem_filter.mp (hXs hv')).2)

end

/-! ### Upstream module `CopyGlue546.lean` -/

/-!
# Gluing a deleted vertex set into a monochromatic pair

This is the graph-copy interface used in Sudakov's Lemma 3.1. A selected finite
vertex set can be mapped into the clique side of a monochromatic pair, while
an existing non-induced copy of the deleted graph maps the remaining vertices
into its reservoir. All edges across the two parts are available.
-/

section

open _root_.SimpleGraph

/-- Glue a supplied residual copy into the reservoir of a monochromatic pair.
The complement is a complement of the selected vertex set, not of the graph. -/
theorem isContained_of_monoPair_deleted_copy {V W : Type*}
    [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (A : Finset V) (X Y : Finset W)
    (hp : MonoPair H X Y) (hcard : A.card ≤ X.card)
    (hcopy : (G.induce ((A : Set V)ᶜ)).IsContained (H.induce (Y : Set W))) :
    G.IsContained H := by
  classical
  obtain ⟨c⟩ := hcopy
  let a : A ↪ X :=
    (Function.Embedding.nonempty_of_card_le (by simpa using hcard)).some
  let f : V → W := fun v =>
    if hv : v ∈ A then (a ⟨v, hv⟩ : W)
    else (c ⟨v, hv⟩ : W)
  have hX : ∀ v, v ∈ A → f v ∈ X := by
    intro v hv
    simp [f, hv]
  have hY : ∀ v, v ∉ A → f v ∈ Y := by
    intro v hv
    simp [f, hv]
  have hf : Function.Injective f := by
    intro v w h
    by_cases hv : v ∈ A
    · by_cases hw : w ∈ A
      · have he : a ⟨v, hv⟩ = a ⟨w, hw⟩ :=
          Subtype.ext (by simpa [f, hv, hw] using h)
        exact congrArg Subtype.val (a.injective he)
      · have hwY : f v ∈ Y := by
          rw [h]
          exact hY w hw
        exact (Finset.disjoint_left.mp hp.1 (hX v hv) hwY).elim
    · by_cases hw : w ∈ A
      · have hvY : f w ∈ Y := h ▸ hY v hv
        exact (Finset.disjoint_left.mp hp.1 (hX w hw) hvY).elim
      · have he : c ⟨v, hv⟩ = c ⟨w, hw⟩ :=
          Subtype.ext (by simpa [f, hv, hw] using h)
        exact congrArg Subtype.val (c.injective he)
  refine ⟨⟨⟨f, ?_⟩, hf⟩⟩
  intro v w hvw
  by_cases hv : v ∈ A
  · by_cases hw : w ∈ A
    · exact hp.2.1 (hX v hv) (hX w hw) (fun he => hvw.ne (hf he))
    · exact hp.2.2 (f v) (hX v hv) (f w) (hY w hw)
  · by_cases hw : w ∈ A
    · exact (hp.2.2 (f w) (hX w hw) (f v) (hY v hv)).symm
    · have he : (G.induce ((A : Set V)ᶜ)).Adj ⟨v, hv⟩ ⟨w, hw⟩ := hvw
      simpa [f, hv, hw] using c.toHom.map_adj he

end

/-! ### Upstream module `RamseyBasics546.lean` -/

open _root_.SimpleGraph in
noncomputable def _root_.SimpleGraph.graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

open _root_.SimpleGraph in
noncomputable def _root_.SimpleGraph.diagonalGraphRamsey {α : Type*} [Fintype α] (G : SimpleGraph α) : ℕ :=
  graphRamsey G G

section

open _root_.SimpleGraph

/-- The exact property whose least natural witness is `graphRamsey G H`. -/
def GraphRamseyWitness {α β : Type*} (G : SimpleGraph α) (H : SimpleGraph β)
    (n : ℕ) : Prop :=
  ∀ C : SimpleGraph (Fin n), G.IsContained C ∨ H.IsContained Cᶜ

theorem graphRamsey_le_of_witness {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {H : SimpleGraph β} {n : ℕ}
    (hn : GraphRamseyWitness G H n) : SimpleGraph.graphRamsey G H ≤ n :=
  Nat.sInf_le hn

theorem diagonalGraphRamsey_le_of_witness {α : Type*} [Fintype α]
    {G : SimpleGraph α} {n : ℕ} (hn : GraphRamseyWitness G G n) :
    SimpleGraph.diagonalGraphRamsey G ≤ n :=
  graphRamsey_le_of_witness hn

/-- A graph fits into any clique at least as large as its vertex type. -/
noncomputable def copyIntoClique {V W : Type*} [Fintype V]
    (G : SimpleGraph V) (H : SimpleGraph W) (s : Finset W)
    (hs : H.IsClique (s : Set W)) (hcard : Fintype.card V ≤ s.card) : G.Copy H := by
  classical
  let f : V ↪ s :=
    (Function.Embedding.nonempty_of_card_le (by simpa using hcard)).some
  refine ⟨⟨fun v => (f v : W), ?_⟩, ?_⟩
  · intro v w hvw
    apply hs (f v).property (f w).property
    intro h
    exact hvw.ne (f.injective (Subtype.ext h))
  · intro v w h
    exact f.injective (Subtype.ext h)

theorem isContained_of_clique {V W : Type*} [Fintype V]
    (G : SimpleGraph V) (H : SimpleGraph W) (s : Finset W)
    (hs : H.IsClique (s : Set W)) (hcard : Fintype.card V ≤ s.card) : G.IsContained H :=
  ⟨copyIntoClique G H s hs hcard⟩

/-- An injective change of vertices commutes with graph complementation. -/
theorem comap_compl_of_injective {V W : Type*} (f : V → W)
    (hf : Function.Injective f) (H : SimpleGraph W) :
    SimpleGraph.comap f Hᶜ = (SimpleGraph.comap f H)ᶜ := by
  ext v w
  simp only [SimpleGraph.comap_adj, SimpleGraph.compl_adj, hf.ne_iff]

end

/-! ### Upstream module `DegreeDeletion546.lean` -/

/-!
# Degree deletion for Sudakov's sparse graph Ramsey bound

Deleting the $k$ highest-degree vertices of a graph $G$ with $m$ edges leaves
an induced subgraph in which every remaining vertex has degree at most
$2m / (k + 1)$. Also proves that a graph with $m$ edges and no isolated
vertices has at most $2m$ vertices.
-/

section

open _root_.Finset

variable {V : Type*} [Fintype V]

/-- Fewer than `r` weights exceed the total weight divided by positive `r`.
The cross-multiplied statement avoids division and rounding conventions. -/
theorem card_weight_threshold_lt (d : V → ℕ) {r : ℕ} (hr : 0 < r) :
    (univ.filter fun v => (∑ w, d w) < r * d v).card < r := by
  classical
  let b := univ.filter fun v => (∑ w, d w) < r * d v
  by_contra h
  have hcard : r ≤ b.card := Nat.le_of_not_gt h
  have hne : b.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hr hcard)
  have hstrict : b.card * (∑ w, d w) < r * ∑ v ∈ b, d v := by
    have hsum := Finset.sum_lt_sum_of_nonempty hne
      (fun v hv => (Finset.mem_filter.mp hv).2)
    simpa [Finset.sum_const, Finset.mul_sum] using hsum
  have hsum : ∑ v ∈ b, d v ≤ ∑ v, d v :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ b)
  have hmul := Nat.mul_le_mul_left r hsum
  have hcardmul := Nat.mul_le_mul_right (∑ v, d v) hcard
  omega

/-- Delete exactly `k` vertices so every remaining weight times `k + 1` is
at most the total weight. Unlike division statements this also covers `k = 0`. -/
theorem exists_delete_card_weight_bound (d : V → ℕ) {k : ℕ}
    (hk : k ≤ Fintype.card V) :
    ∃ deleted : Finset V, deleted.card = k ∧
      ∀ v ∉ deleted, (k + 1) * d v ≤ ∑ w, d w := by
  classical
  let b := univ.filter fun v => (∑ w, d w) < (k + 1) * d v
  have hb : b.card ≤ k := Nat.le_of_lt_succ
    (card_weight_threshold_lt d (Nat.succ_pos k))
  obtain ⟨deleted, hsub, hcard⟩ := Finset.exists_superset_card_eq hb hk
  refine ⟨deleted, hcard, fun v hv => ?_⟩
  by_contra hbound
  have hvb : v ∈ b := Finset.mem_filter.mpr ⟨Finset.mem_univ v,
    Nat.lt_of_not_ge hbound⟩
  exact hv (hsub hvb)

/-- A finite graph with no isolated vertices has at most twice as many
vertices as edges. The empty graph is allowed. -/
theorem card_vertices_le_twice_edges (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnoisolated : ∀ v, ¬ G.IsIsolated v) :
    Fintype.card V ≤ 2 * G.edgeFinset.card := by
  classical
  calc
    Fintype.card V = ∑ _v : V, 1 := by simp
    _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ =>
      Nat.succ_le_of_lt ((G.degree_pos v).mpr (hnoisolated v))
    _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges

/-- Deleting `k` vertices leaves every original degree at most `2m/(k+1)`;
this is at least as strong as the usual highest-degree deletion estimate. -/
theorem exists_delete_card_degree_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : k ≤ Fintype.card V) :
    ∃ deleted : Finset V, deleted.card = k ∧
      ∀ v ∉ deleted, (k + 1) * G.degree v ≤ 2 * G.edgeFinset.card := by
  simpa [G.sum_degrees_eq_twice_card_edges] using
    exists_delete_card_weight_bound (fun v => G.degree v) hk

/-- Inducing on a vertex set cannot increase a vertex's degree. -/
theorem degree_induce_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Set V) [DecidablePred (· ∈ s)] (v : s) :
    (G.induce s).degree v ≤ G.degree v := by
  classical
  have hmap := congrArg Finset.card (G.map_neighborFinset_induce (s := s) v)
  calc
    (G.induce s).degree v = (G.neighborFinset v ∩ s.toFinset).card := by
      simpa only [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree] using hmap
    _ ≤ (G.neighborFinset v).card := Finset.card_le_card Finset.inter_subset_left
    _ = G.degree v := G.card_neighborFinset_eq_degree v

/-- The degree deletion ingredient used in Sudakov's Lemma 3.1:
delete exactly `k` vertices, and every vertex in the remaining induced graph
has its degree times `k + 1` bounded by twice the original edge count. -/
theorem exists_delete_card_induced_degree_bound [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : k ≤ Fintype.card V) :
    ∃ deleted : Finset V, deleted.card = k ∧
      ∀ v : ↥((deleted : Set V)ᶜ),
        (k + 1) * (G.induce ((deleted : Set V)ᶜ)).degree v ≤
          2 * G.edgeFinset.card := by
  obtain ⟨deleted, hcard, hdegree⟩ := exists_delete_card_degree_bound G hk
  refine ⟨deleted, hcard, fun v => ?_⟩
  calc
    (k + 1) * (G.induce ((deleted : Set V)ᶜ)).degree v ≤
        (k + 1) * G.degree v := Nat.mul_le_mul_left _ (degree_induce_le G _ v)
    _ ≤ 2 * G.edgeFinset.card := hdegree v v.property

end

/-! ### Upstream module `ResidualObstruction546.lean` -/

/-! The exact high-degree deletion/copy obstruction in Sudakov Lemma 3.1.
The sparse-subset extraction and quantitative amplification are separate. -/

theorem monoPair_card_lt_of_no_copy {V W : Type*} [Fintype V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) {X Y : Finset W}
    (hp : MonoPair H X Y) (hfree : ¬ G.IsContained H) :
    X.card < Fintype.card V := by
  by_contra hn
  exact hfree (isContained_of_clique G H X hp.2.1 (Nat.le_of_not_gt hn))

/-- In a graph-free monochromatic pair, choose as many deleted target vertices
as the pair's clique size. The remainder has small degree and cannot occur
inside the pair's reservoir, since such a copy would extend to the target. -/
theorem residual_obstruction_of_monoPair {V W : Type*} [Fintype V]
    [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W)
    {X Y : Finset W} (hp : MonoPair H X Y) (hfree : ¬ G.IsContained H) :
    ∃ A : Finset V, A.card = X.card ∧
      (∀ v : ↥((A : Set V)ᶜ),
        (X.card + 1) * (G.induce ((A : Set V)ᶜ)).degree v ≤ 2 * G.edgeFinset.card) ∧
      ¬ (G.induce ((A : Set V)ᶜ)).IsContained (H.induce (Y : Set W)) := by
  have hcard := monoPair_card_lt_of_no_copy G H hp hfree
  obtain ⟨A, hAcard, hdegree⟩ := exists_delete_card_induced_degree_bound G hcard.le
  refine ⟨A, hAcard, ?_, ?_⟩
  · simpa only [← hAcard] using hdegree
  · intro hcopy
    exact hfree (isContained_of_monoPair_deleted_copy G H A X Y hp hAcard.le hcopy)

/-! ### Upstream module `DegreeMax546.lean` -/

/-! Exact maximum-degree scalar interfaces. Taking the actual finite supremum
preserves the weighted deletion bound without a ceiling loss. -/

theorem weighted_sup_bound {V : Type*} (S : Finset V) (d : V → ℕ) (k M : ℕ)
    (hdegree : ∀ v ∈ S, (k + 1) * d v ≤ M) :
    (k + 1) * S.sup d ≤ M := by
  have hquot : S.sup d ≤ M / (k + 1) := by
    apply Finset.sup_le
    intro v hv
    apply (Nat.le_div_iff_mul_le (by omega : 0 < k + 1)).mpr
    simpa only [Nat.mul_comm] using hdegree v hv
  have hprod := (Nat.le_div_iff_mul_le (by omega : 0 < k + 1)).mp hquot
  simpa only [Nat.mul_comm] using hprod

theorem sparse_degree_factor_bound (k D m a : ℕ) (hm : 0 < m)
    (hclique : (a : ℝ)^3 * Real.sqrt m ≤ k)
    (hdegree : (k + 1) * D ≤ 2 * m) :
    (a : ℝ)^3 * D ≤ 2 * Real.sqrt m := by
  have hs : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hlow := mul_le_mul_of_nonneg_right hclique hD
  have hprod : ((k : ℝ) + 1) * D ≤ 2 * m := by exact_mod_cast hdegree
  have hsq := Real.sq_sqrt (Nat.cast_nonneg m)
  apply (mul_le_mul_iff_left₀ hs).mp
  nlinarith only [hlow, hprod, hsq, hD]

/-! ### Upstream module `AmplificationDegrees546.lean` -/

/-!
# Residual maximum-degree bound for amplification

Deletes a vertex set `A` of size `|X|` from `G` and bounds the maximum degree
of the remaining induced subgraph by `2m / (|X| + 1)`.
-/

section

open _root_.SimpleGraph _root_.Finset

theorem residual_degree_data_of_monoPair {V W : Type*}
    [Fintype V] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W)
    (m a : ℕ) (hm : 0 < m) (hedges : G.edgeSet.ncard = m)
    {X Y : Finset W} (hp : MonoPair H X Y) (hfree : ¬ G.IsContained H)
    (hclique : (a : ℝ)^3 * Real.sqrt m ≤ X.card) :
    ∃ (A : Finset V) (D : ℕ), A.card = X.card ∧
      0 < Fintype.card ↥((A : Set V)ᶜ) ∧
      (∀ v : ↥((A : Set V)ᶜ), (G.induce ((A : Set V)ᶜ)).degree v ≤ D) ∧
      (a : ℝ)^3 * D ≤ 2 * Real.sqrt m ∧
      ¬ (G.induce ((A : Set V)ᶜ)).IsContained (H.induce (Y : Set W)) := by
  classical
  obtain ⟨A, hA, hdegree, hresidual_free⟩ :=
    residual_obstruction_of_monoPair G H hp hfree
  have hn : 0 < Fintype.card ↥((A : Set V)ᶜ) := by
    by_contra hn
    have hnzero : Fintype.card ↥((A : Set V)ᶜ) = 0 := by omega
    have hcl : (H.induce (Y : Set W)).IsClique
        ((∅ : Finset ↥(Y : Set W)) : Set ↥(Y : Set W)) := by
      simp [SimpleGraph.IsClique]
    exact hresidual_free (isContained_of_clique (G.induce ((A : Set V)ᶜ))
      (H.induce (Y : Set W)) ∅ hcl (by simp [hnzero]))
  let D : ℕ := univ.sup (fun v : ↥((A : Set V)ᶜ) =>
    (G.induce ((A : Set V)ᶜ)).degree v)
  have hdeg : ∀ v : ↥((A : Set V)ᶜ), (G.induce ((A : Set V)ᶜ)).degree v ≤ D := by
    intro v
    exact Finset.le_sup (f := fun w : ↥((A : Set V)ᶜ) =>
      (G.induce ((A : Set V)ᶜ)).degree w) (mem_univ v)
  have hweighted : (X.card + 1) * D ≤ 2 * G.edgeFinset.card :=
    weighted_sup_bound univ (fun v : ↥((A : Set V)ᶜ) =>
      (G.induce ((A : Set V)ᶜ)).degree v) X.card
      (2 * G.edgeFinset.card) (fun v _ => hdegree v)
  have he : G.edgeFinset.card = m := by
    rw [← hedges, ← G.coe_edgeFinset, Set.ncard_coe_finset]
  rw [he] at hweighted
  have hfactor := sparse_degree_factor_bound X.card D m a hm hclique hweighted
  exact ⟨A, D, hA, hn, hdeg, hfactor, hresidual_free⟩

end

/-! ### Upstream module `BidenseEmbedding546.lean` -/

/-!
# Greedy bounded-degree embedding and sparse-cut contrapositive

Formalizes the bounded-degree embedding argument underlying Sudakov's Lemma 2.4:
partitioning a graph of maximum degree $\Delta$ into $\Delta + 1$ independent
color classes, splitting the host into equal disjoint reservoirs, and embedding
vertices greedily unless a pair of subsets violates local density.
-/

section

open _root_.Finset
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Greedy vertex coloring with one more color than a degree upper bound. -/
theorem colorable_of_degree_le (G : SimpleGraph V) (Δ : ℕ)
    (hdegree : ∀ v, G.degree v ≤ Δ) : G.Colorable (Δ + 1) := by
  classical
  have hpartial : ∀ s : Finset V, ∃ f : V → Fin (Δ + 1),
      ∀ a ∈ s, ∀ b ∈ s, G.Adj a b → f a ≠ f b := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => ⟨0, by omega⟩, by simp⟩
    | @insert v s hv ih =>
      obtain ⟨f, hadj⟩ := ih
      let B : Finset (Fin (Δ + 1)) := (s.filter fun u => G.Adj v u).image f
      have hB : B.card ≤ Δ := by
        calc
          B.card ≤ (s.filter fun u => G.Adj v u).card := Finset.card_image_le
          _ ≤ (G.neighborFinset v).card := Finset.card_le_card (by
            intro u hu
            exact (G.mem_neighborFinset v u).mpr (Finset.mem_filter.mp hu).2)
          _ = G.degree v := G.card_neighborFinset_eq_degree v
          _ ≤ Δ := hdegree v
      have hlt : B.card < (Finset.univ : Finset (Fin (Δ + 1))).card := by
        simp only [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      let f' : V → Fin (Δ + 1) := Function.update f v x
      have hf' : f' v = x := by simp [f']
      have hfs : ∀ u ∈ s, f' u = f u := by
        intro u hu
        have huv : u ≠ v := by rintro rfl; exact hv hu
        exact Function.update_of_ne huv x f
      have hfx : ∀ u ∈ s, G.Adj v u → x ≠ f u := by
        intro u hu h vu
        exact hx (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, h⟩, vu.symm⟩)
      refine ⟨f', ?_⟩
      intro a ha b hb hab
      simp only [Finset.mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact (hab.ne rfl).elim
      · rw [hf', hfs b hb]
        exact hfx b hb hab
      · rw [hfs a ha, hf']
        exact (hfx a ha hab.symm).symm
      · rw [hfs a ha, hfs b hb]
        exact hadj a ha b hb hab
  obtain ⟨f, hf⟩ := hpartial Finset.univ
  exact ⟨{
    toFun := f
    map_rel' := fun {a b} hab => by
      simpa using hf a (Finset.mem_univ a) b (Finset.mem_univ b) hab }⟩

/-- Equal disjoint reservoirs with exact integral sizes. The finite remainder
of the host is left unused. -/
theorem exists_equal_disjoint_reservoirs (c q : ℕ)
    (hsize : c * q ≤ Fintype.card W) :
    ∃ A : Fin c → Finset W, (∀ j, (A j).card = q) ∧
      ∀ i j, i ≠ j → Disjoint (A i) (A j) := by
  classical
  obtain ⟨e⟩ : Nonempty ((Fin c × Fin q) ↪ W) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hsize)
  let A : Fin c → Finset W := fun j =>
    Finset.univ.image fun k : Fin q => e (j, k)
  refine ⟨A, ?_, ?_⟩
  · intro j
    have hinj : Function.Injective (fun k : Fin q => e (j, k)) := by
      intro k l h
      exact (Prod.mk.inj (e.injective h)).2
    simpa [A] using Finset.card_image_of_injective (Finset.univ : Finset (Fin q)) hinj
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hxi
    obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hxj
    exact hij (Prod.mk.inj (e.injective (hk.trans hl.symm))).1

theorem greedy_small_pow_budget (ε : ℝ) (hε : 0 ≤ ε)
    (hhalf : ε ≤ 1 / 2) (r : ℕ) : ((r : ℝ) + 1) * ε ^ r ≤ 1 := by
  have hhalfpower : ((r : ℝ) + 1) * (1 / 2 : ℝ) ^ r ≤ 1 := by
    induction r with
    | zero => norm_num
    | succ r ih =>
      have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r := pow_nonneg (by norm_num) r
      simp only [Nat.cast_succ, pow_succ]
      nlinarith
  exact le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hε hhalf r) (by positivity)) hhalfpower

theorem greedy_power_margin (ε : ℝ) (hε : 0 ≤ ε)
    (hhalf : ε ≤ 1 / 2) (Δ b r : ℕ) (hbr : b + r ≤ Δ) :
    (r : ℝ) * ε ^ Δ + ε ^ Δ ≤ ε ^ b := by
  have hεone : ε ≤ 1 := by linarith
  have hpow : ε ^ Δ ≤ ε ^ (b + r) :=
    pow_le_pow_of_le_one hε hεone hbr
  have hbudget := greedy_small_pow_budget ε hε hhalf r
  have hmul := mul_le_mul_of_nonneg_left hbudget (pow_nonneg hε b)
  have hscaled := mul_le_mul_of_nonneg_left hpow
    (show 0 ≤ (r : ℝ) + 1 by positivity)
  rw [pow_add] at hscaled
  nlinarith

omit [Fintype W] in
/-- The actual candidate-set embedding theorem. The host condition explicitly
bounds the low-degree vertices between distinct reservoirs. It is a local
bidensity condition, rather than an assumed embedding or a graph-theory axiom.
The sparse-cut contrapositive requires deriving this condition by averaging. -/
theorem copy_of_reservoir_bad_set_bounds (G : SimpleGraph V) (H : SimpleGraph W)
    (Δ q : ℕ) (ε : ℝ) (hε : 0 < ε) (hhalf : ε ≤ 1 / 2)
    (hdegree : ∀ v, G.degree v ≤ Δ)
    (c : G.Coloring (Fin (Δ + 1))) (A : Fin (Δ + 1) → Finset W)
    (hAcard : ∀ j, (A j).card = q)
    (hn : (Fintype.card V : ℝ) ≤ ε ^ Δ * q)
    (hbad : ∀ i j : Fin (Δ + 1), i ≠ j → ∀ C D : Finset W,
      C ⊆ A i → D ⊆ A j → ε ^ (Δ - 1) * q ≤ (D.card : ℝ) →
      ((C.filter fun z =>
        (((D.filter fun w => H.Adj z w).card : ℝ) < ε * D.card)).card : ℝ) ≤
        ε ^ Δ * q) :
    Nonempty (SimpleGraph.Copy G H) := by
  classical
  by_cases hV : Fintype.card V = 0
  · let _ : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    exact ⟨{
      toHom := { toFun := isEmptyElim, map_rel' := fun {a} => isEmptyElim a }
      injective' := fun a => isEmptyElim a }⟩
  have hεnonneg : 0 ≤ ε := le_of_lt hε
  have hεone : ε ≤ 1 := by linarith
  have hq : 0 < q := by
    by_contra h
    have hqzero : q = 0 := Nat.eq_zero_of_not_pos h
    simp only [hqzero, Nat.cast_zero, mul_zero] at hn
    have hcard : (0 : ℝ) < Fintype.card V := by exact_mod_cast Nat.pos_of_ne_zero hV
    linarith
  obtain ⟨w, _⟩ : (A ⟨0, by omega⟩).Nonempty :=
    Finset.card_pos.mp (by simpa [hAcard] using hq)
  let b : Finset V → V → ℕ := fun s y => (G.neighborFinset y ∩ s).card
  have hpartial : ∀ s : Finset V, ∃ (f : V → W) (C : V → Finset W),
      Set.InjOn f (s : Set V) ∧
      (∀ a ∈ s, ∀ a' ∈ s, G.Adj a a' → H.Adj (f a) (f a')) ∧
      ∀ y ∉ s, C y ⊆ A (c y) ∧
        (∀ u ∈ s, G.Adj y u → ∀ z ∈ C y, H.Adj z (f u)) ∧
        ε ^ b s y * q ≤ ((C y).card : ℝ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => w, fun y => A (c y), by simp [Set.InjOn], by simp, ?_⟩
      intro y _
      exact ⟨Subset.rfl, by simp, by simp [b, hAcard]⟩
    | @insert x s hx ih =>
      obtain ⟨f, C, hinj, hadj, hC⟩ := ih
      obtain ⟨hxA, hxadj, hxcard⟩ := hC x hx
      let R : Finset V := G.neighborFinset x \ s
      have hR : ∀ y ∈ R, y ∉ s ∧ G.Adj x y := by
        intro y hy
        exact ⟨(Finset.mem_sdiff.mp hy).2,
          (G.mem_neighborFinset x y).mp (Finset.mem_sdiff.mp hy).1⟩
      have hbr : b s x + R.card ≤ Δ := by
        have h := Finset.card_inter_add_card_sdiff (G.neighborFinset x) s
        simpa [b, R, G.card_neighborFinset_eq_degree] using h.le.trans (hdegree x)
      have hCmin : ∀ y ∈ R, ε ^ (Δ - 1) * q ≤ ((C y).card : ℝ) := by
        intro y hy
        obtain ⟨hys, hxy⟩ := hR y hy
        have hby : b s y + 1 ≤ Δ := by
          have hnot : x ∉ G.neighborFinset y ∩ s := by
            exact fun h => hx (Finset.mem_inter.mp h).2
          have hsub : insert x (G.neighborFinset y ∩ s) ⊆ G.neighborFinset y := by
            intro u hu
            rcases Finset.mem_insert.mp hu with rfl | hu
            · exact (G.mem_neighborFinset y _).mpr hxy.symm
            · exact (Finset.mem_inter.mp hu).1
          have hcount := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hnot, G.card_neighborFinset_eq_degree] at hcount
          exact hcount.trans (hdegree y)
        have hpow : ε ^ (Δ - 1) ≤ ε ^ b s y :=
          pow_le_pow_of_le_one hεnonneg hεone (by omega)
        exact (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg q)).trans (hC y hys).2.2
      let B : V → Finset W := fun y => (C x).filter fun z =>
        (((C y).filter fun w => H.Adj z w).card : ℝ) < ε * (C y).card
      have hB : ∀ y ∈ R, ((B y).card : ℝ) ≤ ε ^ Δ * q := by
        intro y hy
        obtain ⟨hys, hxy⟩ := hR y hy
        exact hbad (c x) (c y) (c.valid hxy) (C x) (C y) hxA
          (hC y hys).1 (hCmin y hy)
      have hsum : (∑ y ∈ R, ((B y).card : ℝ)) ≤ (R.card : ℝ) * (ε ^ Δ * q) := by
        calc
          (∑ y ∈ R, ((B y).card : ℝ)) ≤ ∑ y ∈ R, ε ^ Δ * q :=
            Finset.sum_le_sum hB
          _ = (R.card : ℝ) * (ε ^ Δ * q) := by simp
      have hs : s.card < Fintype.card V := by
        have hle := Finset.card_le_univ (insert x s)
        rw [Finset.card_insert_of_notMem hx] at hle
        omega
      have hus : ((s.image f).card : ℝ) < Fintype.card V := by
        exact_mod_cast lt_of_le_of_lt Finset.card_image_le hs
      have hmargin := mul_le_mul_of_nonneg_right
        (greedy_power_margin ε hεnonneg hhalf Δ (b s x) R.card hbr)
        (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
      have hbudget : ((s.image f).card : ℝ) + (∑ y ∈ R, ((B y).card : ℝ)) <
          ((C x).card : ℝ) := by nlinarith
      have hlt : ((s.image f) ∪ R.biUnion B).card < (C x).card := by
        have hbound := Finset.card_union_le (s.image f) (R.biUnion B)
        have hbound' := Finset.card_biUnion_le (s := R) (t := B)
        have hbudget' : (s.image f).card + (∑ y ∈ R, (B y).card) < (C x).card := by
          exact_mod_cast hbudget
        omega
      obtain ⟨z, hzC, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hzf : ∀ u ∈ s, f u ≠ z := by
        intro u hu huz
        exact hz (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, hu, huz⟩))
      have hzdegree : ∀ y ∈ R, ε * (C y).card ≤
          (((C y).filter fun w => H.Adj z w).card : ℝ) := by
        intro y hy
        by_contra h
        have hzB : z ∈ B y := Finset.mem_filter.mpr ⟨hzC, lt_of_not_ge h⟩
        exact hz (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, hy, hzB⟩))
      let f' : V → W := Function.update f x z
      let C' : V → Finset W := fun y =>
        if G.Adj y x then (C y).filter (fun w => H.Adj w z) else C y
      have hf' : f' x = z := by simp [f']
      have hfs : ∀ u ∈ s, f' u = f u := by
        intro u hu
        have hux : u ≠ x := by rintro rfl; exact hx hu
        exact Function.update_of_ne hux z f
      refine ⟨f', C', ?_, ?_, ?_⟩
      · intro a ha a' ha' heq
        simp only [Finset.mem_coe, Finset.mem_insert] at ha ha'
        rcases ha with rfl | ha <;> rcases ha' with rfl | ha'
        · rfl
        · rw [hf', hfs a' ha'] at heq
          exact (hzf a' ha' heq.symm).elim
        · rw [hfs a ha, hf'] at heq
          exact (hzf a ha heq).elim
        · apply hinj ha ha'
          simpa only [hfs a ha, hfs a' ha'] using heq
      · intro a ha a' ha' hab
        simp only [Finset.mem_insert] at ha ha'
        rcases ha with rfl | ha <;> rcases ha' with rfl | ha'
        · exact (hab.ne rfl).elim
        · rw [hf', hfs a' ha']
          exact hxadj a' ha' hab z hzC
        · rw [hfs a ha, hf']
          exact (hxadj a ha hab.symm z hzC).symm
        · rw [hfs a ha, hfs a' ha']
          exact hadj a ha a' ha' hab
      · intro y hy
        have hys : y ∉ s := fun h => hy (Finset.mem_insert_of_mem h)
        obtain ⟨hyA, hyadj, hycard⟩ := hC y hys
        have hCsub : C' y ⊆ C y := by
          simp only [C']
          split_ifs
          · exact Finset.filter_subset _ _
          · exact Subset.rfl
        refine ⟨hCsub.trans hyA, ?_, ?_⟩
        · intro u hu hyu w hw
          rcases Finset.mem_insert.mp hu with rfl | hu
          · rw [hf']
            have : C' y = (C y).filter fun w => H.Adj w z := by simp [C', hyu]
            have hw' : w ∈ (C y).filter (fun v => H.Adj v z) := by
              simpa only [this] using hw
            exact (Finset.mem_filter.mp hw').2
          · rw [hfs u hu]
            exact hyadj u hu hyu w (hCsub hw)
        · by_cases hyx : G.Adj y x
          · have hyR : y ∈ R := Finset.mem_sdiff.mpr
              ⟨(G.mem_neighborFinset x y).mpr hyx.symm, hys⟩
            have hnot : x ∉ G.neighborFinset y ∩ s :=
              fun h => hx (Finset.mem_inter.mp h).2
            have hb : b (insert x s) y = b s y + 1 := by
              dsimp [b]
              have hinter : G.neighborFinset y ∩ insert x s =
                  insert x (G.neighborFinset y ∩ s) := by
                ext u
                simp only [Finset.mem_inter, Finset.mem_insert]
                constructor
                · rintro ⟨hu, rfl | hu'⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨hu, hu'⟩
                · rintro (rfl | hu)
                  · exact ⟨(G.mem_neighborFinset y _).mpr hyx, Or.inl rfl⟩
                  · exact ⟨hu.1, Or.inr hu.2⟩
              rw [hinter, Finset.card_insert_of_notMem hnot]
            have hfilter : ((C y).filter fun w => H.Adj w z) =
                ((C y).filter fun w => H.Adj z w) := by
              ext w
              simp only [Finset.mem_filter]
              exact and_congr_right (fun _ => H.adj_comm w z)
            simp only [C', hyx, ↓reduceIte, hb, pow_succ]
            rw [hfilter]
            have hscaled := mul_le_mul_of_nonneg_left hycard hεnonneg
            exact le_trans (by nlinarith : ε ^ b s y * ε * q ≤ ε * (C y).card)
              (hzdegree y hyR)
          · have hb : b (insert x s) y = b s y := by
              dsimp [b]
              congr 1
              ext u
              simp only [Finset.mem_inter, Finset.mem_insert]
              constructor
              · rintro ⟨hu, rfl | hu'⟩
                · exact (hyx ((G.mem_neighborFinset y _).mp hu)).elim
                · exact ⟨hu, hu'⟩
              · exact fun hu => ⟨hu.1, Or.inr hu.2⟩
            simpa [C', hyx, hb] using hycard
  obtain ⟨f, _, hinj, hadj, _⟩ := hpartial Finset.univ
  exact ⟨{
    toHom := {
      toFun := f
      map_rel' := fun {a a'} hab => hadj a (Finset.mem_univ a) a'
        (Finset.mem_univ a') hab }
    injective' := fun a a' hab => hinj (Finset.mem_univ a) (Finset.mem_univ a') hab }⟩

omit [Fintype W] in
/-- Absence of an unequal sparse cut bounds the bad vertices in disjoint
reservoirs. All cross-edge counting is exact. -/
theorem reservoir_bad_set_bound_of_no_sparse_cut (H : SimpleGraph W)
    (Δ q : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (hεone : ε ≤ 1)
    (A : Fin (Δ + 1) → Finset W)
    (hAdisjoint : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hcut : ∀ X Y : Finset W, Disjoint X Y →
      ε ^ Δ * q ≤ (X.card : ℝ) → ε ^ Δ * q ≤ (Y.card : ℝ) →
      ε * X.card * Y.card < ((H.interedges X Y).card : ℝ)) :
    ∀ i j : Fin (Δ + 1), i ≠ j → ∀ C D : Finset W,
      C ⊆ A i → D ⊆ A j → ε ^ (Δ - 1) * q ≤ (D.card : ℝ) →
      ((C.filter fun z =>
        (((D.filter fun w => H.Adj z w).card : ℝ) < ε * D.card)).card : ℝ) ≤
        ε ^ Δ * q := by
  classical
  intro i j hij C D hC hD hDcard
  let B : Finset W := C.filter fun z =>
    (((D.filter fun w => H.Adj z w).card : ℝ) < ε * D.card)
  by_contra h
  have hBcard : ε ^ Δ * q < (B.card : ℝ) := lt_of_not_ge h
  have hthreshold : 0 ≤ ε ^ Δ * (q : ℝ) := by positivity
  have hBpos : 0 < B.card := by
    have h : (0 : ℝ) < B.card := lt_of_le_of_lt hthreshold hBcard
    exact_mod_cast h
  have hdisjoint : Disjoint B D :=
    Finset.disjoint_of_subset_left ((Finset.filter_subset _ _).trans hC)
      (Finset.disjoint_of_subset_right hD (hAdisjoint i j hij))
  have hDlarge : ε ^ Δ * q ≤ (D.card : ℝ) :=
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hε hεone (Nat.sub_le Δ 1))
      (Nat.cast_nonneg q)).trans hDcard
  have hcross := hcut B D hdisjoint hBcard.le hDlarge
  have heq : ((H.interedges B D).card : ℝ) =
      ∑ z ∈ B, ((D.filter fun w => H.Adj z w).card : ℝ) := by
    have heqNat : (H.interedges B D).card =
        ∑ z ∈ B, (D.filter fun w => H.Adj z w).card := by
      simp only [SimpleGraph.interedges_def, Finset.card_eq_sum_ones,
        Finset.sum_filter, Finset.sum_product]
    exact_mod_cast heqNat
  have hsum : (∑ z ∈ B, ((D.filter fun w => H.Adj z w).card : ℝ)) <
      ε * B.card * D.card := by
    calc
      (∑ z ∈ B, ((D.filter fun w => H.Adj z w).card : ℝ)) <
          ∑ _z ∈ B, ε * D.card :=
        Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hBpos)
          (fun z hz => (Finset.mem_filter.mp hz).2)
      _ = ε * B.card * D.card := by simp; ring
  linarith

/-- A rounded finite version of the bounded-degree contrapositive, with
explicit natural reservoir size. The two sparse sides may have unequal
cardinalities; exact finite averaging is required to make them equal. -/
theorem sparse_unequal_pair_of_no_copy (G : SimpleGraph V) (H : SimpleGraph W)
    (Δ q : ℕ) (ε : ℝ) (hε : 0 < ε) (hhalf : ε ≤ 1 / 2)
    (hdegree : ∀ v, G.degree v ≤ Δ)
    (hsize : (Δ + 1) * q ≤ Fintype.card W)
    (hn : (Fintype.card V : ℝ) ≤ ε ^ Δ * q)
    (hfree : ¬ Nonempty (SimpleGraph.Copy G H)) :
    ∃ X Y : Finset W, Disjoint X Y ∧
      ε ^ Δ * q ≤ (X.card : ℝ) ∧ ε ^ Δ * q ≤ (Y.card : ℝ) ∧
      ((H.interedges X Y).card : ℝ) ≤ ε * X.card * Y.card := by
  classical
  obtain ⟨c⟩ := colorable_of_degree_le G Δ hdegree
  obtain ⟨A, hAcard, hAdisjoint⟩ := exists_equal_disjoint_reservoirs (W := W)
    (Δ + 1) q hsize
  by_contra h
  push Not at h
  have hcut : ∀ X Y : Finset W, Disjoint X Y →
      ε ^ Δ * q ≤ (X.card : ℝ) → ε ^ Δ * q ≤ (Y.card : ℝ) →
      ε * X.card * Y.card < ((H.interedges X Y).card : ℝ) := h
  have hbad := reservoir_bad_set_bound_of_no_sparse_cut H Δ q ε hε.le
    (by linarith) A hAdisjoint hcut
  exact hfree (copy_of_reservoir_bad_set_bounds G H Δ q ε hε hhalf hdegree
    c A hAcard hn hbad)

theorem half_host_le_floor_reservoir (N c : ℕ) (hc : 0 < c)
    (hN : c ≤ N) : N ≤ 2 * c * (N / c) := by
  have hq : 1 ≤ N / c := (Nat.le_div_iff_mul_le hc).mpr (by simpa using hN)
  have hmod : N % c < c := Nat.mod_lt N hc
  have hrem : N % c ≤ c * (N / c) :=
    hmod.le.trans (by simpa using Nat.mul_le_mul_left c hq)
  have hdiv := Nat.div_add_mod N c
  nlinarith

/-- Host-size version with a factor of two to absorb all integral reservoir
rounding. The size hypothesis is written after multiplication by `ε^Δ`,
which is equivalent to the usual inverse-power hypothesis for positive `ε`.
The remaining equal-size extraction is an independent averaging step. -/
theorem sparse_unequal_pair_of_no_copy_large_host (G : SimpleGraph V)
    (H : SimpleGraph W) (Δ : ℕ) (ε : ℝ) (hε : 0 < ε)
    (hhalf : ε ≤ 1 / 2) (hdegree : ∀ v, G.degree v ≤ Δ)
    (hlarge : 2 * (Δ + 1 : ℝ) * Fintype.card V ≤ ε ^ Δ * Fintype.card W)
    (hfree : ¬ Nonempty (SimpleGraph.Copy G H)) :
    ∃ X Y : Finset W, Disjoint X Y ∧
      ε ^ Δ * Fintype.card W / (2 * (Δ + 1 : ℝ)) ≤ (X.card : ℝ) ∧
      ε ^ Δ * Fintype.card W / (2 * (Δ + 1 : ℝ)) ≤ (Y.card : ℝ) ∧
      ((H.interedges X Y).card : ℝ) ≤ ε * X.card * Y.card := by
  classical
  have hnpos : 0 < Fintype.card V := by
    by_contra h
    have hzero : Fintype.card V = 0 := Nat.eq_zero_of_not_pos h
    let _ : IsEmpty V := Fintype.card_eq_zero_iff.mp hzero
    exact hfree ⟨{
      toHom := { toFun := isEmptyElim, map_rel' := fun {a} => isEmptyElim a }
      injective' := fun a => isEmptyElim a }⟩
  let N := Fintype.card W
  let c := Δ + 1
  let q := N / c
  have hc : 0 < c := by dsimp [c]; omega
  have hp : 0 ≤ ε ^ Δ := pow_nonneg hε.le _
  have hpone : ε ^ Δ ≤ 1 := pow_le_one₀ hε.le (by linarith)
  have hnreal : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hnpos
  have hNreal : (c : ℝ) ≤ N := by
    dsimp [c, N]
    simp only [Nat.cast_add, Nat.cast_one]
    have hmul := mul_le_mul_of_nonneg_right hpone
      (Nat.cast_nonneg (Fintype.card W) : (0 : ℝ) ≤ Fintype.card W)
    have hleft := mul_le_mul_of_nonneg_left hnreal
      (show (0 : ℝ) ≤ 2 * (Δ + 1 : ℝ) by positivity)
    nlinarith
  have hN : c ≤ N := by exact_mod_cast hNreal
  have hfloor : N ≤ 2 * c * q := half_host_le_floor_reservoir N c hc hN
  have hfloorreal : (N : ℝ) ≤ 2 * c * q := by exact_mod_cast hfloor
  have hsize : (Δ + 1) * q ≤ Fintype.card W := by
    dsimp [q, c, N]
    exact Nat.mul_div_le _ _
  have hn : (Fintype.card V : ℝ) ≤ ε ^ Δ * q := by
    have hmul := mul_le_mul_of_nonneg_left hfloorreal hp
    have hcreal : (0 : ℝ) < c := by exact_mod_cast hc
    dsimp [c, N] at hmul hcreal
    simp only [Nat.cast_add, Nat.cast_one] at hmul hcreal
    apply le_of_mul_le_mul_left (a := 2 * (Δ + 1 : ℝ))
      (show 2 * (Δ + 1 : ℝ) * Fintype.card V ≤
        2 * (Δ + 1 : ℝ) * (ε ^ Δ * q) by nlinarith)
    positivity
  obtain ⟨X, Y, hdisjoint, hX, hY, hcross⟩ :=
    sparse_unequal_pair_of_no_copy G H Δ q ε hε hhalf hdegree hsize hn hfree
  have hthreshold : ε ^ Δ * Fintype.card W / (2 * (Δ + 1 : ℝ)) ≤ ε ^ Δ * q := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (Δ + 1 : ℝ))).mpr
    have hmul := mul_le_mul_of_nonneg_left hfloorreal hp
    dsimp [c, N] at hmul
    simp only [Nat.cast_add, Nat.cast_one] at hmul
    nlinarith
  exact ⟨X, Y, hdisjoint, hthreshold.trans hX, hthreshold.trans hY, hcross⟩

end

/-! ### Upstream module `MeanSubsets546.lean` -/

/-!
# Exact-size finite averaging for sparse cuts

The weights may have either sign. A minimum-weight subset of a prescribed
natural cardinality has average weight at most the ambient average. The
exchange proof gives a deterministic finite averaging bridge.
-/

section

open scoped Classical BigOperators

variable {V : Type*}

theorem exists_subset_card_weight_mean_le (s : Finset V) (w : V → ℝ)
    (k : ℕ) (hk : k ≤ s.card) :
    ∃ T : Finset V, T ⊆ s ∧ T.card = k ∧
      (s.card : ℝ) * (∑ x ∈ T, w x) ≤ (k : ℝ) * (∑ x ∈ s, w x) := by
  classical
  obtain ⟨T₀, hT₀sub, hT₀card⟩ := Finset.exists_subset_card_eq hk
  have hp : (s.powersetCard k).Nonempty :=
    ⟨T₀, Finset.mem_powersetCard.mpr ⟨hT₀sub, hT₀card⟩⟩
  obtain ⟨T, hTmem, hminimal⟩ :=
    (s.powersetCard k).exists_min_image (fun U => ∑ x ∈ U, w x) hp
  obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hTmem
  have hweights : ∀ x ∈ T, ∀ y ∈ s \ T, w x ≤ w y := by
    intro x hx y hy
    obtain ⟨hys, hyT⟩ := Finset.mem_sdiff.mp hy
    let T' := insert y (T.erase x)
    have hyerase : y ∉ T.erase x := fun h => hyT (Finset.mem_of_mem_erase h)
    have hT'sub : T' ⊆ s := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hys
      · exact hTsub (Finset.mem_of_mem_erase hz)
    have hT'card : T'.card = k := by
      rw [Finset.card_insert_of_notMem hyerase, Finset.card_erase_of_mem hx]
      have hpos : 0 < T.card := Finset.card_pos.mpr ⟨x, hx⟩
      omega
    have hbound := hminimal T' (Finset.mem_powersetCard.mpr ⟨hT'sub, hT'card⟩)
    dsimp only [T'] at hbound
    rw [Finset.sum_insert hyerase] at hbound
    have hsum := Finset.sum_erase_add T w hx
    linarith
  have hcompare : ((s \ T).card : ℝ) * (∑ x ∈ T, w x) ≤
      (T.card : ℝ) * (∑ y ∈ s \ T, w y) := by
    calc
      ((s \ T).card : ℝ) * (∑ x ∈ T, w x) =
          ∑ x ∈ T, ∑ _y ∈ s \ T, w x := by
        rw [Finset.mul_sum]
        simp [mul_comm]
      _ ≤ ∑ _x ∈ T, ∑ y ∈ s \ T, w y := by
        apply Finset.sum_le_sum
        intro x hx
        exact Finset.sum_le_sum (fun y hy => hweights x hx y hy)
      _ = (T.card : ℝ) * (∑ y ∈ s \ T, w y) := by simp
  have hcard : T.card + (s \ T).card = s.card := by
    rw [Finset.card_sdiff_of_subset hTsub]
    omega
  have hcardreal : (T.card : ℝ) + (s \ T).card = s.card := by exact_mod_cast hcard
  have hsum : (∑ x ∈ s \ T, w x) + (∑ x ∈ T, w x) = ∑ x ∈ s, w x := by
    exact Finset.sum_sdiff hTsub
  refine ⟨T, hTsub, hTcard, ?_⟩
  rw [← hTcard, ← hcardreal, ← hsum]
  nlinarith only [hcompare]

theorem mean_cut_count (H : SimpleGraph V) (X Y : Finset V) :
    (H.interedges X Y).card = ∑ x ∈ X, (Y.filter fun y => H.Adj x y).card := by
  classical
  simp only [SimpleGraph.interedges_def, Finset.card_eq_sum_ones,
    Finset.sum_filter, Finset.sum_product]

theorem mean_cut_count_symm (H : SimpleGraph V) (X Y : Finset V) :
    (H.interedges X Y).card = (H.interedges Y X).card := by
  classical
  have := H.symm
  exact Rel.card_interedges_comm X Y

/-- Every finite sparse cut has a sparse equal-size subcut at every prescribed
size no greater than either side. The input and output are exact graph counts.
The disjointness assumption is not needed for averaging; when supplied it is
inherited by the returned subsets. -/
theorem exists_equal_sparse_subcut (H : SimpleGraph V) (X Y : Finset V)
    (ε : ℝ) (k : ℕ) (hkX : k ≤ X.card) (hkY : k ≤ Y.card)
    (hsparse : ((H.interedges X Y).card : ℝ) ≤ ε * X.card * Y.card) :
    ∃ X' Y' : Finset V, X' ⊆ X ∧ Y' ⊆ Y ∧ X'.card = k ∧ Y'.card = k ∧
      ((H.interedges X' Y').card : ℝ) ≤ ε * (k : ℝ)^2 := by
  classical
  by_cases hk : k = 0
  · subst k
    exact ⟨∅, ∅, by simp, by simp, by simp, by simp, by simp⟩
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk
  have hXpos : (0 : ℝ) < X.card := by exact_mod_cast lt_of_lt_of_le hkpos hkX
  have hYpos : (0 : ℝ) < Y.card := by exact_mod_cast lt_of_lt_of_le hkpos hkY
  obtain ⟨X', hXsub, hXcard, hXmean⟩ := exists_subset_card_weight_mean_le X
    (fun x => ((Y.filter fun y => H.Adj x y).card : ℝ)) k hkX
  rw [← Nat.cast_sum, ← mean_cut_count H X' Y,
    ← Nat.cast_sum, ← mean_cut_count H X Y] at hXmean
  have hfirst : ((H.interedges X' Y).card : ℝ) ≤ ε * k * Y.card := by
    apply (mul_le_mul_iff_right₀ hXpos).mp
    have hmult := mul_le_mul_of_nonneg_left hsparse (show (0 : ℝ) ≤ k by positivity)
    nlinarith only [hXmean, hmult]
  obtain ⟨Y', hYsub, hYcard, hYmean⟩ := exists_subset_card_weight_mean_le Y
    (fun y => ((X'.filter fun x => H.Adj y x).card : ℝ)) k hkY
  rw [← Nat.cast_sum, ← mean_cut_count H Y' X',
    ← Nat.cast_sum, ← mean_cut_count H Y X',
    mean_cut_count_symm H Y' X', mean_cut_count_symm H Y X'] at hYmean
  refine ⟨X', Y', hXsub, hYsub, hXcard, hYcard, ?_⟩
  apply (mul_le_mul_iff_right₀ hYpos).mp
  have hmult := mul_le_mul_of_nonneg_left hfirst (show (0 : ℝ) ≤ k by positivity)
  nlinarith only [hYmean, hmult]

end

/-! ### Upstream module `SparseCut546.lean` -/

/-!
# Rounded bounded-degree sparse-cut lemma

This is a version of Sudakov Lemma 2.4 with an explicit factor of two in
the host-size hypothesis and in the denominator of the retained fraction.
It keeps arbitrary finite target and host graphs, permits isolated target
vertices, uses non-induced copies, and produces exactly equal sparse sides.
It is an auxiliary lemma for the original uniform Ramsey bound.
-/

section

open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Rounded Sudakov Lemma 2.4 bounded-degree embedding contrapositive: for
$0 < \varepsilon \le 1/2$, maximum degree $\le \Delta$, large host size
$2(\Delta + 1)|V| \le \varepsilon^\Delta |W|$, and no copy of $G$ in $H$, there
exist disjoint equal-size subsets $X, Y \subseteq W$ of cardinality
$\ge \varepsilon^\Delta |W| / (2(\Delta + 1))$ with at most
$\varepsilon |X| |Y|$ cross edges. -/
theorem boundedDegree_sparse_cut (G : SimpleGraph V) (H : SimpleGraph W)
    (Δ : ℕ) (ε : ℝ) (hε : 0 < ε) (hhalf : ε ≤ 1 / 2)
    (hdegree : ∀ v, G.degree v ≤ Δ)
    (hlarge : 2 * (Δ + 1 : ℝ) * Fintype.card V ≤ ε ^ Δ * Fintype.card W)
    (hfree : ¬ Nonempty (SimpleGraph.Copy G H)) :
    ∃ X Y : Finset W, Disjoint X Y ∧ X.card = Y.card ∧
      ε ^ Δ * Fintype.card W / (2 * (Δ + 1 : ℝ)) ≤ (X.card : ℝ) ∧
      ε ^ Δ * Fintype.card W / (2 * (Δ + 1 : ℝ)) ≤ (Y.card : ℝ) ∧
      ((H.interedges X Y).card : ℝ) ≤ ε * X.card * Y.card := by
  classical
  obtain ⟨X, Y, hdisjoint, hX, hY, hcross⟩ :=
    sparse_unequal_pair_of_no_copy_large_host G H Δ ε hε hhalf hdegree hlarge hfree
  let k := min X.card Y.card
  obtain ⟨X', Y', hXsub, hYsub, hXcard, hYcard, hcross'⟩ :=
    exists_equal_sparse_subcut H X Y ε k (Nat.min_le_left _ _)
      (Nat.min_le_right _ _) hcross
  have hk : ε ^ Δ * Fintype.card W / (2 * (Δ + 1 : ℝ)) ≤ (k : ℝ) := by
    dsimp [k]
    rw [Nat.cast_min]
    exact le_min hX hY
  refine ⟨X', Y',
    Finset.disjoint_of_subset_left hXsub
      (Finset.disjoint_of_subset_right hYsub hdisjoint),
    hXcard.trans hYcard.symm, ?_, ?_, ?_⟩
  · simpa [hXcard] using hk
  · simpa [hYcard] using hk
  · simpa [hXcard, hYcard, pow_two, mul_assoc] using hcross'

end

/-! ### Upstream module `SparseCombination546.lean` -/

/-!
# Sparse-cut cleaning for the Fox--Sudakov combination argument

These lemmas establish the two degree-cleaning steps needed before combining
two recursively constructed sparse families. Arbitrary refinement of a sparse
cut need not remain sparse. The second cleaning depends on the actual first
refinement `A`, and its conclusion permits every subsequent refinement `B`.

The depth induction then yields an exact-size sparse subset from hereditary
sparse cuts (`sparse_subset_density_of_hereditary_cuts`).
-/

section

open scoped Classical

variable {V : Type*}

/-- Vertices whose nonnegative weight is at most the stated threshold occupy
at least half the finite set, provided the average weight is at most half
the threshold. This includes a zero threshold and an empty ambient set. -/
theorem half_card_filter_weight_le (s : Finset V) (w : V → ℝ) (T : ℝ)
    (hT : 0 ≤ T) (hw : ∀ x ∈ s, 0 ≤ w x)
    (hsum : 2 * (∑ x ∈ s, w x) ≤ T * s.card) :
    s.card ≤ 2 * (s.filter fun x => w x ≤ T).card := by
  classical
  let good := s.filter fun x => w x ≤ T
  let bad := s.filter fun x => ¬ w x ≤ T
  have hcard : good.card + bad.card = s.card :=
    Finset.card_filter_add_card_filter_not (fun x => w x ≤ T)
  dsimp only [good] at hcard
  by_contra hn
  have hbad : 0 < bad.card := by omega
  have hb : bad.Nonempty := Finset.card_pos.mp hbad
  have hlt : T * bad.card < ∑ x ∈ bad, w x := by
    calc
      T * bad.card = ∑ _x ∈ bad, T := by simp [mul_comm]
      _ < ∑ x ∈ bad, w x := Finset.sum_lt_sum_of_nonempty hb (by
        intro x hx
        exact lt_of_not_ge (Finset.mem_filter.mp hx).2)
  have hle : (∑ x ∈ bad, w x) ≤ ∑ x ∈ s, w x := by
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun x hx _ => hw x hx)
  have hlarge : (s.card : ℝ) ≤ 2 * bad.card := by exact_mod_cast (show s.card ≤ 2 * bad.card by omega)
  have hmul := mul_le_mul_of_nonneg_left hlarge hT
  nlinarith

/-- The number of neighbors of `x` in the finite reservoir `Y`. -/
noncomputable def cutNeighborCount (H : SimpleGraph V) (Y : Finset V) (x : V) : ℕ :=
  (Y.filter fun y => H.Adj x y).card

/-- The oriented cut count is the sum of the degrees into the second set. -/
theorem card_interedges_eq_sum_cutNeighborCount (H : SimpleGraph V)
    (X Y : Finset V) :
    (H.interedges X Y).card = ∑ x ∈ X, cutNeighborCount H Y x := by
  classical
  simp only [SimpleGraph.interedges_def, cutNeighborCount, Finset.card_eq_sum_ones,
    Finset.sum_filter, Finset.sum_product]

/-- Double counting the cut, using symmetry of graph adjacency. -/
theorem card_interedges_symm (H : SimpleGraph V) (X Y : Finset V) :
    (H.interedges X Y).card = (H.interedges Y X).card := by
  classical
  have := H.symm
  exact Rel.card_interedges_comm X Y

/-- A pointwise degree bound gives an average cut bound. -/
theorem card_interedges_le_of_cutNeighborCount_le (H : SimpleGraph V)
    (X Y : Finset V) (T : ℝ)
    (hdeg : ∀ x ∈ X, (cutNeighborCount H Y x : ℝ) ≤ T) :
    ((H.interedges X Y).card : ℝ) ≤ T * X.card := by
  classical
  rw [card_interedges_eq_sum_cutNeighborCount, Nat.cast_sum]
  calc
    (∑ x ∈ X, (cutNeighborCount H Y x : ℝ)) ≤ ∑ _x ∈ X, T :=
      Finset.sum_le_sum hdeg
    _ = T * X.card := by simp [mul_comm]

/-- First cleaning: a cut of density at most `δ/4` has a half-sized first
side whose every vertex has degree at most `δ |Y| / 2` into the other side. -/
theorem sparse_cut_first_clean (H : SimpleGraph V) (X Y : Finset V) (δ : ℝ)
    (hδ : 0 ≤ δ)
    (hsparse : ((H.interedges X Y).card : ℝ) ≤ δ / 4 * X.card * Y.card) :
    ∃ X₁ : Finset V, X₁ ⊆ X ∧ X.card ≤ 2 * X₁.card ∧
      ∀ x ∈ X₁, (cutNeighborCount H Y x : ℝ) ≤ δ / 2 * Y.card := by
  classical
  refine ⟨X.filter fun x => (cutNeighborCount H Y x : ℝ) ≤ δ / 2 * Y.card,
    Finset.filter_subset _ _, ?_, ?_⟩
  · apply half_card_filter_weight_le
    · positivity
    · intro x hx; positivity
    · rw [← Nat.cast_sum, ← card_interedges_eq_sum_cutNeighborCount]
      nlinarith
  · intro x hx
    exact (Finset.mem_filter.mp hx).2

/-- Second cleaning after the first family has been chosen: the retained
half of `Y` has degree at most `δ |A|` into that actual family union `A`. -/
theorem sparse_cut_second_clean (H : SimpleGraph V) (A Y : Finset V) (δ : ℝ)
    (hδ : 0 ≤ δ)
    (hdeg : ∀ x ∈ A, (cutNeighborCount H Y x : ℝ) ≤ δ / 2 * Y.card) :
    ∃ Y₁ : Finset V, Y₁ ⊆ Y ∧ Y.card ≤ 2 * Y₁.card ∧
      ∀ y ∈ Y₁, (cutNeighborCount H A y : ℝ) ≤ δ * A.card := by
  classical
  have havg := card_interedges_le_of_cutNeighborCount_le H A Y (δ / 2 * Y.card) hdeg
  rw [card_interedges_symm H A Y] at havg
  refine ⟨Y.filter fun y => (cutNeighborCount H A y : ℝ) ≤ δ * A.card,
    Finset.filter_subset _ _, ?_, ?_⟩
  · apply half_card_filter_weight_le
    · positivity
    · intro y hy; positivity
    · rw [← Nat.cast_sum, ← card_interedges_eq_sum_cutNeighborCount]
      nlinarith
  · intro y hy
    exact (Finset.mem_filter.mp hy).2

/-- The robust two-cleaning interface. It allows the first recursively
constructed family to have any union `A ⊆ X₁`, and the second family to have
any union `B ⊆ Y₁`. Their aggregate cross density stays at most `δ`.
The choice of `Y₁` must take place after `A` is chosen. -/
theorem sparse_cut_two_clean (H : SimpleGraph V) (X Y : Finset V) (δ : ℝ)
    (hδ : 0 ≤ δ)
    (hsparse : ((H.interedges X Y).card : ℝ) ≤ δ / 4 * X.card * Y.card) :
    ∃ X₁ : Finset V, X₁ ⊆ X ∧ X.card ≤ 2 * X₁.card ∧
      ∀ A : Finset V, A ⊆ X₁ →
      ∃ Y₁ : Finset V, Y₁ ⊆ Y ∧ Y.card ≤ 2 * Y₁.card ∧
        ∀ B : Finset V, B ⊆ Y₁ →
          ((H.interedges A B).card : ℝ) ≤ δ * A.card * B.card := by
  classical
  obtain ⟨X₁, hXsub, hXcard, hXdeg⟩ := sparse_cut_first_clean H X Y δ hδ hsparse
  refine ⟨X₁, hXsub, hXcard, ?_⟩
  intro A hAsub
  obtain ⟨Y₁, hYsub, hYcard, hYdeg⟩ := sparse_cut_second_clean H A Y δ hδ
    (fun x hx => hXdeg x (hAsub hx))
  refine ⟨Y₁, hYsub, hYcard, ?_⟩
  intro B hBsub
  have hbound := card_interedges_le_of_cutNeighborCount_le H B A (δ * A.card)
    (fun y hy => hYdeg y (hBsub hy))
  simpa only [card_interedges_symm H B A] using hbound

/-- Exact double counting for the union of two disjoint vertex sets. -/
theorem card_interedges_union_self (H : SimpleGraph V) (A B : Finset V)
    (hAB : Disjoint A B) :
    (H.interedges (A ∪ B) (A ∪ B)).card =
      (H.interedges A A).card + (H.interedges B B).card +
        2 * (H.interedges A B).card := by
  classical
  have hleft (C : Finset V) :
      (H.interedges (A ∪ B) C).card =
        (H.interedges A C).card + (H.interedges B C).card := by
    have heq : H.interedges (A ∪ B) C = H.interedges A C ∪ H.interedges B C := by
      ext e
      simp only [SimpleGraph.mem_interedges_iff, Finset.mem_union]
      tauto
    rw [heq, Finset.card_union_of_disjoint (H.interedges_disjoint_left hAB C)]
  have hright (C : Finset V) :
      (H.interedges C (A ∪ B)).card =
        (H.interedges C A).card + (H.interedges C B).card := by
    have heq : H.interedges C (A ∪ B) = H.interedges C A ∪ H.interedges C B := by
      ext e
      simp only [SimpleGraph.mem_interedges_iff, Finset.mem_union]
      tauto
    rw [heq, Finset.card_union_of_disjoint (H.interedges_disjoint_right C hAB)]
  rw [hleft, hright, hright, card_interedges_symm H B A]
  omega

/-- A fully rounded sparse-subset consequence of a hereditary sparse-cut
hypothesis. At depth `h` the result has exactly `2^h * q` vertices. Each
cleaning loses at most a factor two, so `(2*r)^h * q` input vertices suffice.
Its oriented internal edge density is at most `δ + 2^(-h)` when `q > 0`.

The hereditary premise is a graph statement about actual disjoint cuts, not
a recurrence assumption. It is the input supplied by the bounded-degree
embedding contrapositive in the full Sudakov proof. -/
theorem sparse_subset_of_hereditary_cuts (H : SimpleGraph V) (r q : ℕ) (δ : ℝ)
    (hr : 1 ≤ r) (_hq : 0 < q) (hδ : 0 ≤ δ)
    (hsplit : ∀ S : Finset V, r * q ≤ S.card →
      ∃ X Y : Finset V, X ⊆ S ∧ Y ⊆ S ∧ Disjoint X Y ∧
        S.card ≤ r * X.card ∧ S.card ≤ r * Y.card ∧
        ((H.interedges X Y).card : ℝ) ≤ δ / 4 * X.card * Y.card) :
    ∀ (h : ℕ) (S : Finset V), (2 * r)^h * q ≤ S.card →
      ∃ U : Finset V, U ⊆ S ∧ U.card = 2^h * q ∧
        ((H.interedges U U).card : ℝ) ≤
          δ * (U.card : ℝ)^2 + (2^h : ℕ) * (q : ℝ)^2 := by
  classical
  intro h
  induction h with
  | zero =>
    intro S hsize
    obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq (by simpa using hsize)
    refine ⟨U, hUsub, by simpa using hUcard, ?_⟩
    have hcount : ((H.interedges U U).card : ℝ) ≤ (U.card : ℝ)^2 := by
      rw [pow_two]
      exact_mod_cast H.card_interedges_le_mul U U
    have hnonneg : 0 ≤ δ * (U.card : ℝ)^2 := by positivity
    simp only [pow_zero, Nat.cast_one, one_mul]
    rw [hUcard] at hcount hnonneg ⊢
    nlinarith
  | succ h ih =>
    intro S hsize
    let L : ℕ := (2 * r)^h * q
    have hbase : 0 < 2 * r := by omega
    have hpow : 1 ≤ (2 * r)^h := Nat.succ_le_of_lt (pow_pos hbase h)
    have hqL : q ≤ L := by
      simpa [L] using Nat.mul_le_mul_right q hpow
    have hsize' : 2 * r * L ≤ S.card := by
      simpa [L, pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hsize
    have hsplitSize : r * q ≤ S.card := by
      have h1 := Nat.mul_le_mul_left r hqL
      nlinarith
    obtain ⟨X, Y, hXS, hYS, hXY, hXrelative, hYrelative, hsparse⟩ := hsplit S hsplitSize
    obtain ⟨X₁, hXsub, hXhalf, hclean⟩ := sparse_cut_two_clean H X Y δ hδ hsparse
    have hLX : L ≤ X₁.card := by
      have hmult := Nat.mul_le_mul_left r hXhalf
      nlinarith
    obtain ⟨A, hAX₁, hAcard, hAedges⟩ := ih X₁ hLX
    obtain ⟨Y₁, hYsub, hYhalf, hcross⟩ := hclean A hAX₁
    have hLY : L ≤ Y₁.card := by
      have hmult := Nat.mul_le_mul_left r hYhalf
      nlinarith
    obtain ⟨B, hBY₁, hBcard, hBedges⟩ := ih Y₁ hLY
    have hAB : Disjoint A B := hXY.mono (hAX₁.trans hXsub) (hBY₁.trans hYsub)
    have hABcard : (A ∪ B).card = 2^(h+1) * q := by
      rw [Finset.card_union_of_disjoint hAB, hAcard, hBcard, pow_succ]
      ring
    refine ⟨A ∪ B, Finset.union_subset ((hAX₁.trans hXsub).trans hXS)
      ((hBY₁.trans hYsub).trans hYS), hABcard, ?_⟩
    have hcrossBound := hcross B hBY₁
    rw [card_interedges_union_self H A B hAB]
    push_cast
    rw [Finset.card_union_of_disjoint hAB]
    push_cast
    simp only [pow_succ]
    push_cast at hAedges hBedges
    simp only [pow_zero]
    nlinarith

/-- The normalized graph-density form of the rounded depth theorem. -/
theorem sparse_subset_density_of_hereditary_cuts (H : SimpleGraph V)
    (r q h : ℕ) (δ : ℝ) (hr : 1 ≤ r) (hq : 0 < q) (hδ : 0 ≤ δ)
    (hsplit : ∀ S : Finset V, r * q ≤ S.card →
      ∃ X Y : Finset V, X ⊆ S ∧ Y ⊆ S ∧ Disjoint X Y ∧
        S.card ≤ r * X.card ∧ S.card ≤ r * Y.card ∧
        ((H.interedges X Y).card : ℝ) ≤ δ / 4 * X.card * Y.card)
    (S : Finset V) (hsize : (2 * r)^h * q ≤ S.card) :
    ∃ U : Finset V, U ⊆ S ∧ U.card = 2^h * q ∧
      (H.edgeDensity U U : ℝ) ≤ δ + 1 / (2^h : ℝ) := by
  classical
  obtain ⟨U, hUsub, hUcard, hcount⟩ :=
    sparse_subset_of_hereditary_cuts H r q δ hr hq hδ hsplit h S hsize
  refine ⟨U, hUsub, hUcard, ?_⟩
  have hscalar : δ * (U.card : ℝ)^2 + (2^h : ℕ) * (q : ℝ)^2 =
      (δ + 1 / (2^h : ℝ)) * (U.card : ℝ)^2 := by
    rw [hUcard]
    push_cast
    have hp : (2^h : ℝ) ≠ 0 := by positivity
    field_simp
  rw [hscalar] at hcount
  have hUpos : (0 : ℝ) < U.card := by
    rw [hUcard]
    exact_mod_cast Nat.mul_pos (pow_pos (by omega) h) hq
  rw [SimpleGraph.edgeDensity_def]
  push_cast
  apply (div_le_iff₀ (mul_pos hUpos hUpos)).mpr
  simpa only [pow_two] using hcount

end

/-! ### Upstream module `FreeGraphSparse546.lean` -/

/-!
# Rounded sparse subsets of bounded-degree-copy-free graphs

Combines the bounded-degree sparse-cut contrapositive (`boundedDegree_sparse_cut`)
with the hereditary two-cleaning depth induction (`sparse_subset_density_of_hereditary_cuts`)
to extract a low-density subset inside any $G$-free host reservoir.
-/

section

open scoped Classical BigOperators

variable {V W : Type*} [Fintype V]

/-- Inclusion of a finite vertex set into its ambient vertex type. -/
def finsetInclusion (S : Finset W) : (S : Set W) ↪ W :=
  ⟨Subtype.val, Subtype.val_injective⟩

/-- Mapping a cut out of an induced graph preserves its exact edge count. -/
theorem card_induced_interedges_map (H : SimpleGraph W) (S : Finset W)
    (X Y : Finset (S : Set W)) :
    (H.interedges (X.map (finsetInclusion S)) (Y.map (finsetInclusion S))).card =
      ((H.induce (S : Set W)).interedges X Y).card := by
  classical
  symm
  apply Finset.card_bij (fun e _ => (e.1.val, e.2.val))
  · intro e he
    obtain ⟨hx, hy, hadj⟩ := (SimpleGraph.mem_interedges_iff (H.induce (S : Set W))).mp he
    exact (SimpleGraph.mem_interedges_iff H).mpr
      ⟨Finset.mem_map.mpr ⟨e.1, hx, rfl⟩,
        Finset.mem_map.mpr ⟨e.2, hy, rfl⟩, hadj⟩
  · intro e he f hf heq
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst heq)
    · exact Subtype.ext (congrArg Prod.snd heq)
  · intro e he
    obtain ⟨hx, hy, hadj⟩ := (SimpleGraph.mem_interedges_iff H).mp he
    obtain ⟨x, hxX, hxe⟩ := Finset.mem_map.mp hx
    obtain ⟨y, hyY, hye⟩ := Finset.mem_map.mp hy
    change x.val = e.1 at hxe
    change y.val = e.2 at hye
    refine ⟨(x, y), (SimpleGraph.mem_interedges_iff (H.induce (S : Set W))).mpr
      ⟨hxX, hyY, ?_⟩, ?_⟩
    · change H.Adj x.val y.val
      simpa only [hxe, hye] using hadj
    · exact Prod.ext hxe hye

theorem inverse_cut_size (c p a x r : ℝ) (hc : 0 < c)
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hinverse : c ≤ p * r)
    (hsize : p * a / c ≤ x) : a ≤ r * x := by
  have hs := (div_le_iff₀ hc).mp hsize
  have hsr := mul_le_mul_of_nonneg_left hs hr
  have hi := mul_le_mul_of_nonneg_right hinverse ha
  apply (mul_le_mul_iff_right₀ hc).mp
  nlinarith only [hsr, hi]

/-- A graph-free host has hereditary sparse cuts with an integer inverse
retained fraction `r`, down to sets of cardinality `r*q`. -/
theorem hereditary_cuts_of_no_copy (G : SimpleGraph V) (H : SimpleGraph W)
    (Δ r q : ℕ) (ε : ℝ) (hε : 0 < ε) (hεone : ε ≤ 1)
    (hdegree : ∀ v, G.degree v ≤ Δ)
    (hinverse : 2 * (Δ + 1 : ℝ) ≤ (ε / 8)^Δ * r)
    (hq : Fintype.card V ≤ q) (hfree : ¬ Nonempty (SimpleGraph.Copy G H)) :
    ∀ T : Finset W, r * q ≤ T.card →
      ∃ X Y : Finset W, X ⊆ T ∧ Y ⊆ T ∧ Disjoint X Y ∧
        T.card ≤ r * X.card ∧ T.card ≤ r * Y.card ∧
        ((H.interedges X Y).card : ℝ) ≤ (ε / 2) / 4 * X.card * Y.card := by
  classical
  intro T hTsize
  have hp : 0 ≤ (ε / 8)^Δ := by positivity
  have hTn : r * Fintype.card V ≤ T.card :=
    (Nat.mul_le_mul_left r hq).trans hTsize
  have hTnreal : (r : ℝ) * Fintype.card V ≤ T.card := by exact_mod_cast hTn
  have hlarge : 2 * (Δ + 1 : ℝ) * Fintype.card V ≤ (ε / 8)^Δ * T.card := by
    have hi := mul_le_mul_of_nonneg_right hinverse
      (show (0 : ℝ) ≤ Fintype.card V by positivity)
    have ht := mul_le_mul_of_nonneg_left hTnreal hp
    nlinarith only [hi, ht]
  have hTfree : ¬ Nonempty (SimpleGraph.Copy G (H.induce (T : Set W))) := by
    rintro ⟨c⟩
    exact hfree ⟨(SimpleGraph.Copy.induce H (T : Set W)).comp c⟩
  obtain ⟨X, Y, hXY, hXYcard, hXlarge, hYlarge, hcross⟩ :=
    boundedDegree_sparse_cut G (H.induce (T : Set W)) Δ (ε / 8)
      (by positivity) (by linarith) hdegree (by simpa using hlarge) hTfree
  let X' := X.map (finsetInclusion T)
  let Y' := Y.map (finsetInclusion T)
  have hXsub : X' ⊆ T := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
    exact z.property
  have hYsub : Y' ⊆ T := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
    exact z.property
  have hden : 0 < 2 * (Δ + 1 : ℝ) := by positivity
  have hXsize : (T.card : ℝ) ≤ (r : ℝ) * X.card :=
    inverse_cut_size _ _ _ _ _ hden (by positivity) (by positivity)
      hinverse (by simpa using hXlarge)
  have hYsize : (T.card : ℝ) ≤ (r : ℝ) * Y.card :=
    inverse_cut_size _ _ _ _ _ hden (by positivity) (by positivity)
      hinverse (by simpa using hYlarge)
  refine ⟨X', Y', hXsub, hYsub, ?_, ?_, ?_, ?_⟩
  · exact (Finset.disjoint_map (finsetInclusion T)).mpr hXY
  · simpa [X'] using (show T.card ≤ r * X.card by exact_mod_cast hXsize)
  · simpa [Y'] using (show T.card ≤ r * Y.card by exact_mod_cast hYsize)
  · dsimp only [X', Y']
    rw [card_induced_interedges_map]
    simp only [Finset.card_map, show (ε / 2) / 4 = ε / 8 by ring]
    convert hcross using 1
    congr 1

/-- Rounded Corollary 2.6 with explicit integer inverse cut fraction and depth.
The returned density uses oriented internal edges divided by `|U|²`.
The host may be any prescribed finite reservoir `S` in a graph-free ambient
graph. Isolated target vertices are permitted; a positive target size is
required so that floor rounding retains at least one leaf vertex. -/
theorem sparse_subset_of_no_boundedDegree_copy (G : SimpleGraph V)
    (H : SimpleGraph W) (Δ r h : ℕ) (ε : ℝ) (hr : 1 ≤ r)
    (hε : 0 < ε) (hεone : ε ≤ 1) (hn : 0 < Fintype.card V)
    (hdegree : ∀ v, G.degree v ≤ Δ)
    (hinverse : 2 * (Δ + 1 : ℝ) ≤ (ε / 8)^Δ * r)
    (hdepth : 1 / (2^h : ℝ) ≤ ε / 2)
    (hfree : ¬ Nonempty (SimpleGraph.Copy G H))
    (S : Finset W) (hsize : (2 * r)^h * Fintype.card V ≤ S.card) :
    ∃ U : Finset W, U ⊆ S ∧
      (S.card : ℝ) / (2 * (r : ℝ)^h) ≤ U.card ∧
      ((H.interedges U U).card : ℝ) ≤ ε * (U.card : ℝ)^2 := by
  classical
  let T : ℕ := (2 * r)^h
  let q : ℕ := S.card / T
  have hTpos : 0 < T := pow_pos (by omega) h
  have hqn : Fintype.card V ≤ q := by
    apply (Nat.le_div_iff_mul_le hTpos).mpr
    simpa [T, Nat.mul_comm] using hsize
  have hqpos : 0 < q := lt_of_lt_of_le hn hqn
  have hstart : (2 * r)^h * q ≤ S.card := by
    simpa [q, T, Nat.mul_comm] using Nat.div_mul_le_self S.card T
  obtain ⟨U, hUsub, hUcard, hdensity⟩ := sparse_subset_density_of_hereditary_cuts
    H r q h (ε / 2) hr hqpos (by positivity)
    (hereditary_cuts_of_no_copy G H Δ r q ε hε hεone hdegree hinverse hqn hfree)
    S hstart
  have hNround : S.card ≤ 2 * T * q := by
    have hdecomp : q * T + S.card % T = S.card := by
      simpa [q, Nat.mul_comm] using Nat.div_add_mod S.card T
    have hmod : S.card % T < T := Nat.mod_lt S.card hTpos
    have hTq : T ≤ T * q := by
      simpa using Nat.mul_le_mul_left T (Nat.succ_le_of_lt hqpos)
    nlinarith
  have hUlower : (S.card : ℝ) / (2 * (r : ℝ)^h) ≤ U.card := by
    have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    apply (div_le_iff₀ (by positivity : 0 < 2 * (r : ℝ)^h)).mpr
    have hround : (S.card : ℝ) ≤ 2 * (T : ℝ) * q := by exact_mod_cast hNround
    rw [hUcard]
    dsimp only [T] at hround
    push_cast at hround ⊢
    rw [mul_pow] at hround
    nlinarith only [hround]
  have hUpos : (0 : ℝ) < U.card := by
    rw [hUcard]
    exact_mod_cast Nat.mul_pos (pow_pos (by omega) h) hqpos
  have hcount : ((H.interedges U U).card : ℝ) ≤
      (ε / 2 + 1 / (2^h : ℝ)) * (U.card : ℝ)^2 := by
    rw [SimpleGraph.edgeDensity_def] at hdensity
    push_cast at hdensity
    have hc := (div_le_iff₀ (mul_pos hUpos hUpos)).mp hdensity
    simpa only [pow_two] using hc
  refine ⟨U, hUsub, hUlower, ?_⟩
  have hmult := mul_le_mul_of_nonneg_right hdepth (sq_nonneg (U.card : ℝ))
  nlinarith only [hcount, hmult]

end

/-! ### Upstream module `LowDensityPairs546.lean` -/

/-!
# The finite mask argument in Sudakov's small-density pair lemma

The statements below formalize the combinatorial core of Lemma 2.3 of
Benny Sudakov, *A conjecture of Erdős on graph Ramsey numbers*, arXiv:1002.0095.
Every red-neighbor mask is extended to an `r`-element subset of a blue clique.
Pigeonhole then gives a reservoir with common blue neighbors. If the original
blue clique has maximum cardinality, the reservoir has no blue clique larger
than `r`, so the binomial pair recurrence must return the red outcome.
-/

section

open _root_.Finset

variable {V : Type*} [DecidableEq V]

/-- A clique of maximum cardinality among all cliques inside `s`. -/
def MaximumClique (H : SimpleGraph V) (B s : Finset V) : Prop :=
  B ⊆ s ∧ H.IsClique (B : Set V) ∧
    ∀ Q : Finset V, Q ⊆ s → H.IsClique (Q : Set V) → Q.card ≤ B.card

theorem exists_maximumClique (H : SimpleGraph V) (s : Finset V) :
    ∃ B, MaximumClique H B s := by
  classical
  let cliques := s.powerset.filter (fun B : Finset V => H.IsClique (B : Set V))
  have hnonempty : cliques.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [cliques, SimpleGraph.IsClique]
  obtain ⟨B, hB, hmax⟩ := cliques.exists_max_image Finset.card hnonempty
  rcases mem_filter.mp hB with ⟨hBs, hBc⟩
  refine ⟨B, mem_powerset.mp hBs, hBc, ?_⟩
  intro Q hQs hQc
  exact hmax Q (mem_filter.mpr ⟨mem_powerset.mpr hQs, hQc⟩)

theorem monoPair_union_isClique {H : SimpleGraph V} {X Y : Finset V}
    (hp : MonoPair H X Y) (hY : H.IsClique (Y : Set V)) :
    H.IsClique ((X ∪ Y : Finset V) : Set V) := by
  rcases hp with ⟨hd, hX, hXY⟩
  intro a ha b hb hab
  rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
  · exact hX ha hb hab
  · exact hXY a ha b hb
  · exact (hXY b hb a ha).symm
  · exact hY ha hb hab

/-- A common red-neighbor mask leaves a blue monochromatic pair. -/
theorem monoPair_compl_of_mask {H : SimpleGraph V} {B R F : Finset V}
    (hB : Hᶜ.IsClique (B : Set V)) (hd : Disjoint B F)
    (hm : ∀ v ∈ F, ∀ b ∈ B, H.Adj v b → b ∈ R) :
    MonoPair Hᶜ (B \ R) F := by
  refine ⟨hd.mono Finset.sdiff_subset Subset.rfl, ?_, ?_⟩
  · exact hB.subset (by simp)
  · intro b hb v hv
    rcases mem_sdiff.mp hb with ⟨hb, hbR⟩
    rw [SimpleGraph.compl_adj]
    refine ⟨?_, ?_⟩
    · intro heq
      subst v
      exact Finset.disjoint_left.mp hd hb hv
    · intro hred
      exact hbR (hm v hv b hb hred.symm)

/-- Extend all red-neighbor masks to `r`-element subsets of `B`, then pigeonhole.
The multiplicative threshold is exactly the number of possible extended masks. -/
theorem exists_mask_monoPair (H : SimpleGraph V) [DecidableRel H.Adj]
    (B S : Finset V) (r q : ℕ)
    (hB : Hᶜ.IsClique (B : Set V)) (hd : Disjoint B S) (hr : r ≤ B.card)
    (hm : ∀ v ∈ S, (B.filter (H.Adj v)).card ≤ r)
    (hq : B.card.choose r * q ≤ S.card) :
    ∃ R F, R ⊆ B ∧ R.card = r ∧ F ⊆ S ∧ q ≤ F.card ∧
      MonoPair Hᶜ (B \ R) F := by
  classical
  have hcover : ∀ v ∈ S, ∃ R : Finset V,
      B.filter (H.Adj v) ⊆ R ∧ R ⊆ B ∧ R.card = r := by
    intro v hv
    exact exists_subsuperset_card_eq (filter_subset _ _) (hm v hv) hr
  let f : V → Finset V := fun v =>
    if hv : v ∈ S then Classical.choose (hcover v hv) else ∅
  have hf : ∀ v ∈ S, f v ∈ B.powersetCard r := by
    intro v hv
    simpa [f, hv] using mem_powersetCard.mpr (Classical.choose_spec (hcover v hv)).2
  obtain ⟨R, hR, hF⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := f) hf (powersetCard_nonempty.mpr hr)
    (by simpa only [card_powersetCard] using hq)
  let F := S.filter (fun v => f v = R)
  rcases mem_powersetCard.mp hR with ⟨hRB, hRcard⟩
  refine ⟨R, F, hRB, hRcard, filter_subset _ _, hF, ?_⟩
  apply monoPair_compl_of_mask hB (hd.mono Subset.rfl (filter_subset _ _))
  intro v hv b hb he
  rcases mem_filter.mp hv with ⟨hvS, hvf⟩
  have hmask := (Classical.choose_spec (hcover v hvS)).1
  have hfv : f v = Classical.choose (hcover v hvS) := by
    simp [f, hvS]
  rw [← hfv, hvf] at hmask
  exact hmask (mem_filter.mpr ⟨hb, he⟩)

/-- The large-blue-clique branch of the same mask argument. -/
theorem exists_blue_monoPair_of_clique_masks
    (H : SimpleGraph V) [DecidableRel H.Adj] (B S : Finset V) (r t q : ℕ)
    (hB : Hᶜ.IsClique (B : Set V)) (hd : Disjoint B S)
    (hr : r ≤ B.card) (ht : t + r ≤ B.card)
    (hm : ∀ v ∈ S, (B.filter (H.Adj v)).card ≤ r)
    (hsize : B.card.choose r * q ≤ S.card) :
    ∃ X Y, X ⊆ B ∧ Y ⊆ S ∧ MonoPair Hᶜ X Y ∧ X.card = t ∧ q ≤ Y.card := by
  obtain ⟨R, F, hRB, hRcard, hFS, hFcard, hp⟩ :=
    exists_mask_monoPair H B S r q hB hd hr hm hsize
  have hremain : t ≤ (B \ R).card := by
    rw [card_sdiff_of_subset hRB, hRcard]
    omega
  obtain ⟨X, hXR, hXcard⟩ := exists_subset_card_eq hremain
  exact ⟨X, F, hXR.trans Finset.sdiff_subset, hFS,
    monoPair_mono hp hXR Subset.rfl, hXcard, hFcard⟩

/-- Maximum cardinality, rather than inclusion maximality, bounds the blue
clique size in every common-mask reservoir. -/
theorem clique_card_le_mask_of_maximum {H : SimpleGraph V} {B U R F Q : Finset V}
    (hmax : MaximumClique H B U) (hRB : R ⊆ B) (hFU : F ⊆ U)
    (hp : MonoPair H (B \ R) F) (hQF : Q ⊆ F)
    (hQ : H.IsClique (Q : Set V)) : Q.card ≤ R.card := by
  have hpQ := monoPair_mono hp Subset.rfl hQF
  have hclique := monoPair_union_isClique hpQ hQ
  have hsub : (B \ R) ∪ Q ⊆ U :=
    union_subset (Finset.sdiff_subset.trans hmax.1) (hQF.trans hFU)
  have hc := hmax.2.2 ((B \ R) ∪ Q) hsub hclique
  rw [card_union_of_disjoint hpQ.1, card_sdiff_of_subset hRB] at hc
  have hcard : R.card ≤ B.card := card_le_card hRB
  omega

/-- The second half of the small-density argument, with no analytic estimates:
if a maximum blue clique has masks of size at most `r`, the pair recurrence
on one mask fiber cannot return a blue clique of size `l > r`. -/
theorem exists_red_monoPair_of_maximum_complClique_masks
    (H : SimpleGraph V) [DecidableRel H.Adj] (B U S : Finset V) (r t l q : ℕ)
    (hmax : MaximumClique Hᶜ B U) (hSU : S ⊆ U) (hd : Disjoint B S)
    (hr : r ≤ B.card) (hrl : r < l)
    (hm : ∀ v ∈ S, (B.filter (H.Adj v)).card ≤ r)
    (hsize : B.card.choose r * ((t + l).choose t * (q + 1)) ≤ S.card) :
    ∃ X Y, X ⊆ S ∧ Y ⊆ S ∧ MonoPair H X Y ∧ X.card = t ∧ q ≤ Y.card := by
  classical
  obtain ⟨R, F, hRB, hRcard, hFS, hFcard, hp⟩ :=
    exists_mask_monoPair H B S r ((t + l).choose t * (q + 1))
      hmax.2.1 hd hr hm hsize
  rcases exists_monoPair H t l q F hFcard with hred | hblue
  · rcases hred with ⟨X, Y, hXF, hYF, hpair, hXcard, hYcard⟩
    exact ⟨X, Y, hXF.trans hFS, hYF.trans hFS, hpair, hXcard, hYcard⟩
  · rcases hblue with ⟨X, Y, hXF, hYF, hpair, hXcard, hYcard⟩
    have hbound := clique_card_le_mask_of_maximum hmax hRB (hFS.trans hSU)
      hp hXF hpair.2.1
    rw [hXcard, hRcard] at hbound
    omega

end

/-! ### Upstream module `LowDensityDegreeCleaning546.lean` -/

/-!
# Degree pruning for Sudakov's small-density Ramsey lemma

`redDegreeSum` counts ordered red edges inside a finite vertex set. Removing
a vertex of red degree at least `d` charges at least `2*d` from this sum.
The resulting induced graph has red maximum degree less than `d`.
-/

section

open _root_.Finset
variable {V : Type*} [DecidableEq V]

def redDegreeSum (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) : ℕ :=
  ∑ v ∈ S, (S.filter (H.Adj v)).card

theorem neighbor_card_erase_add (H : SimpleGraph V) [DecidableRel H.Adj]
    (S : Finset V) {v : V} (hv : v ∈ S) (w : V) :
    ((S.erase v).filter (H.Adj w)).card + (if H.Adj w v then 1 else 0) =
      (S.filter (H.Adj w)).card := by
  rw [filter_erase]
  split_ifs with h
  · rw [card_erase_of_mem (mem_filter.mpr ⟨hv, h⟩)]
    have : 0 < (S.filter (H.Adj w)).card := card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, h⟩⟩
    omega
  · rw [erase_eq_of_notMem]
    · omega
    · simp [h]

theorem redDegreeSum_erase (H : SimpleGraph V) [DecidableRel H.Adj]
    (S : Finset V) {v : V} (hv : v ∈ S) :
    redDegreeSum H (S.erase v) + 2 * (S.filter (H.Adj v)).card =
      redDegreeSum H S := by
  have hsum : (∑ w ∈ S.erase v, (S.filter (H.Adj w)).card) =
      redDegreeSum H (S.erase v) + (S.filter (H.Adj v)).card := by
    calc
      (∑ w ∈ S.erase v, (S.filter (H.Adj w)).card) =
          ∑ w ∈ S.erase v,
            (((S.erase v).filter (H.Adj w)).card + if H.Adj w v then 1 else 0) := by
        apply sum_congr rfl
        intro w hw
        exact (neighbor_card_erase_add H S hv w).symm
      _ = redDegreeSum H (S.erase v) +
          ∑ w ∈ S.erase v, if H.Adj w v then 1 else 0 := by
        rw [sum_add_distrib]
        rfl
      _ = redDegreeSum H (S.erase v) + (S.filter (H.Adj v)).card := by
        rw [sum_boole]
        congr 1
        apply congrArg Finset.card
        ext w
        simp only [mem_filter, mem_erase]
        constructor
        · rintro ⟨⟨hwn, hwS⟩, hred⟩
          exact ⟨hwS, hred.symm⟩
        · rintro ⟨hwS, hred⟩
          exact ⟨⟨hred.ne.symm, hwS⟩, hred.symm⟩
  calc
    redDegreeSum H (S.erase v) + 2 * (S.filter (H.Adj v)).card =
        (∑ w ∈ S.erase v, (S.filter (H.Adj w)).card) +
          (S.filter (H.Adj v)).card := by rw [hsum]; omega
    _ = redDegreeSum H S := sum_erase_add S (fun w => (S.filter (H.Adj w)).card) hv

/-- Exact degree-pruning budget. The deleted vertices charge distinct edge
incidences; no independent density or probability assumption is used. -/
theorem exists_low_degree_subset (H : SimpleGraph V) [DecidableRel H.Adj]
    (S : Finset V) (d : ℕ) :
    ∃ T : Finset V, T ⊆ S ∧
      (∀ v ∈ T, (T.filter (H.Adj v)).card < d) ∧
      2 * d * (S.card - T.card) + redDegreeSum H T ≤ redDegreeSum H S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hsmall : ∀ v ∈ S, (S.filter (H.Adj v)).card < d
    · exact ⟨S, Subset.rfl, hsmall, by simp⟩
    · push Not at hsmall
      obtain ⟨v, hv, hlarge⟩ := hsmall
      obtain ⟨T, hT, hdeg, hbudget⟩ := ih (S.erase v) (erase_ssubset hv)
      refine ⟨T, hT.trans (erase_subset _ _), hdeg, ?_⟩
      have hcard : T.card ≤ (S.erase v).card := card_le_card hT
      have hSpos : 0 < S.card := card_pos.mpr ⟨v, hv⟩
      have herase : (S.erase v).card = S.card - 1 := card_erase_of_mem hv
      have hmass := redDegreeSum_erase H S hv
      have hdiff : S.card - T.card = (S.erase v).card - T.card + 1 := by omega
      rw [hdiff, Nat.mul_add, Nat.mul_one]
      have hcharge : 2 * d ≤ 2 * (S.filter (H.Adj v)).card := Nat.mul_le_mul_left 2 hlarge
      omega

end

/-! ### Upstream module `LowDensityCleaningCorollaries546.lean` -/

/-!
# Real density consequences of the exact degree-pruning budget

The graph degrees and all deleted cardinalities remain natural numbers.
Floors are used only to select the pruning threshold.
-/

section

open _root_.Finset
variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
theorem redDegreeSum_eq_card_interedges (H : SimpleGraph V) [DecidableRel H.Adj]
    (S : Finset V) : redDegreeSum H S = (H.interedges S S).card := by
  simp only [SimpleGraph.interedges_def, redDegreeSum, Finset.card_eq_sum_ones,
    Finset.sum_filter, Finset.sum_product]

/-- The first cleaning in Sudakov's low-density lemma, with exact natural
degrees and the original real threshold. -/
theorem exists_half_subset_degree_le_density
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) (ε : ℝ)
    (hε : 0 < ε) (hmass : (redDegreeSum H S : ℝ) ≤ ε * S.card ^ 2) :
    ∃ T : Finset V, T ⊆ S ∧ S.card ≤ 2 * T.card ∧
      ∀ v ∈ T, ((T.filter (H.Adj v)).card : ℝ) ≤ ε * S.card := by
  by_cases hS : S.card = 0
  · have hSempty : S = ∅ := card_eq_zero.mp hS
    subst S
    exact ⟨∅, Subset.rfl, by simp, by simp⟩
  have hN : (0 : ℝ) < S.card := by exact_mod_cast (Nat.pos_of_ne_zero hS)
  let d : ℕ := ⌊ε * S.card⌋₊ + 1
  have hd : ε * S.card < (d : ℝ) := by
    simpa only [d, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (ε * S.card)
  obtain ⟨T, hTS, hdeg, hcharge⟩ := exists_low_degree_subset H S d
  have hcard : T.card ≤ S.card := card_le_card hTS
  have hdiff : ((S.card - T.card : ℕ) : ℝ) = (S.card : ℝ) - T.card :=
    Nat.cast_sub hcard
  have hchargeR : 2 * (d : ℝ) * ((S.card : ℝ) - T.card) ≤ ε * S.card ^ 2 := by
    have hc : ((2 * d * (S.card - T.card) : ℕ) : ℝ) ≤ (redDegreeSum H S : ℝ) := by
      exact_mod_cast (show 2 * d * (S.card - T.card) ≤ redDegreeSum H S by omega)
    simpa only [Nat.cast_mul, Nat.cast_ofNat, hdiff] using hc.trans hmass
  have hnonneg : (0 : ℝ) ≤ (S.card : ℝ) - T.card :=
    sub_nonneg.mpr (Nat.cast_le.mpr hcard)
  have hmul := mul_le_mul_of_nonneg_right hd.le (show 0 ≤ 2 * ((S.card : ℝ) - T.card) by positivity)
  have hcancel : ε * S.card * (2 * ((S.card : ℝ) - T.card)) ≤ ε * S.card * S.card := by
    nlinarith
  have hdeleted : 2 * ((S.card : ℝ) - T.card) ≤ S.card :=
    (mul_le_mul_iff_of_pos_left (mul_pos hε hN)).mp hcancel
  refine ⟨T, hTS, ?_, ?_⟩
  · have : (S.card : ℝ) ≤ 2 * T.card := by linarith
    exact_mod_cast this
  · intro v hv
    have hfloor : (T.filter (H.Adj v)).card ≤ ⌊ε * S.card⌋₊ := by
      have := hdeg v hv
      dsimp [d] at this
      omega
    exact (Nat.cast_le.mpr hfloor).trans (Nat.floor_le (by positivity))

/-- Remove the vertices with too many red neighbors in a blue clique.
The deleted cardinality is at most one third of the original host size. -/
theorem exists_third_budget_mask_subset
    (H : SimpleGraph V) [DecidableRel H.Adj] (S B : Finset V) (N : ℕ) (ε : ℝ)
    (hε : 0 < ε) (hB : 0 < B.card)
    (hdeg : ∀ b ∈ B, ((S.filter (H.Adj b)).card : ℝ) ≤ ε * N) :
    ∃ F : Finset V, F ⊆ S \ B ∧
      ((S \ B).card : ℝ) ≤ F.card + (N : ℝ) / 3 ∧
      ∀ v ∈ F, ((B.filter (H.Adj v)).card : ℝ) ≤ 3 * ε * B.card := by
  classical
  let P := S \ B
  let w : V → ℝ := fun v => (B.filter (H.Adj v)).card
  let τ : ℝ := 3 * ε * B.card
  let F := P.filter (fun v => w v ≤ τ)
  let bad := P.filter (fun v => ¬ w v ≤ τ)
  have hpartition : F.card + bad.card = P.card := card_filter_add_card_filter_not _
  have hsum : (∑ v ∈ P, w v) ≤ ε * N * B.card := by
    have hswap : (∑ v ∈ P, (B.filter (H.Adj v)).card) =
        ∑ b ∈ B, (P.filter (H.Adj b)).card := by
      have hcard (C : Finset V) (p : V → Prop) [DecidablePred p] :
          (C.filter p).card = ∑ x ∈ C, if p x then (1 : ℕ) else 0 := by
        exact (Finset.sum_boole p C).symm
      simp_rw [hcard]
      rw [sum_comm]
      apply sum_congr rfl
      intro b hb
      apply sum_congr rfl
      intro v hv
      simp only [H.adj_comm v b]
    rw [show (∑ v ∈ P, w v) = ∑ v ∈ P, ((B.filter (H.Adj v)).card : ℝ) by rfl]
    rw [← Nat.cast_sum, hswap, Nat.cast_sum]
    calc
      (∑ b ∈ B, ((P.filter (H.Adj b)).card : ℝ)) ≤ ∑ b ∈ B, ε * N := by
        apply sum_le_sum
        intro b hb
        exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ Finset.sdiff_subset))).trans
          (hdeg b hb)
      _ = ε * N * B.card := by simp [mul_comm]
  have hbadlower : τ * bad.card ≤ ∑ v ∈ bad, w v := by
    calc
      τ * bad.card = ∑ _v ∈ bad, τ := by simp [mul_comm]
      _ ≤ ∑ v ∈ bad, w v := sum_le_sum (by
        intro v hv
        exact (lt_of_not_ge (mem_filter.mp hv).2).le)
  have hbadupper : (∑ v ∈ bad, w v) ≤ ∑ v ∈ P, w v :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; dsimp [w]; positivity)
  have hbadmass : ε * B.card * (3 * bad.card) ≤ ε * B.card * N := by
    dsimp [τ] at hbadlower
    nlinarith [hbadlower.trans (hbadupper.trans hsum)]
  have hBpos : (0 : ℝ) < B.card := by exact_mod_cast hB
  have hbadcard : 3 * (bad.card : ℝ) ≤ N :=
    (mul_le_mul_iff_of_pos_left (mul_pos hε hBpos)).mp hbadmass
  refine ⟨F, filter_subset _ _, ?_, ?_⟩
  · have hpR : (F.card : ℝ) + bad.card = P.card := by exact_mod_cast hpartition
    dsimp only [P] at hpR
    linarith
  · intro v hv
    exact (mem_filter.mp hv).2

end

/-! ### Upstream module `LowDensityBinomial546.lean` -/

/-!
# The binomial estimate for Sudakov's low-density pair argument

The effective factorial lower bound already proved in Mathlib gives the
usual `(e*n/r)^r` estimate, including explicit treatment of `r = 0`.
-/

theorem choose_le_exp_mul_div_pow (n r : ℕ) (hr : 0 < r) :
    (n.choose r : ℝ) ≤ (Real.exp 1 * n / r) ^ r := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hroot : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * r) := by
    apply Real.one_le_sqrt.mpr
    have hpi := Real.pi_gt_three
    have hprod : 3 * (r : ℝ) ≤ Real.pi * r :=
      mul_le_mul_of_nonneg_right (by linarith) hrR.le
    nlinarith
  have hfactorial : ((r : ℝ) / Real.exp 1) ^ r ≤ (r.factorial : ℝ) := by
    calc
      ((r : ℝ) / Real.exp 1) ^ r = 1 * ((r : ℝ) / Real.exp 1) ^ r := by ring
      _ ≤ Real.sqrt (2 * Real.pi * r) * ((r : ℝ) / Real.exp 1) ^ r :=
        mul_le_mul_of_nonneg_right hroot (by positivity)
      _ ≤ (r.factorial : ℝ) := Stirling.le_factorial_stirling r
  have hden : (0 : ℝ) < ((r : ℝ) / Real.exp 1) ^ r := by positivity
  calc
    (n.choose r : ℝ) ≤ (n : ℝ) ^ r / (r.factorial : ℝ) := Nat.choose_le_pow_div r n
    _ ≤ (n : ℝ) ^ r / (((r : ℝ) / Real.exp 1) ^ r) :=
      div_le_div_of_nonneg_left (by positivity) hden hfactorial
    _ = (Real.exp 1 * n / r) ^ r := by
      rw [← div_pow]
      congr 1
      field_simp [hrR.ne']

/-- The scaled form used in the mask pigeonhole and the red pair recurrence. -/
theorem choose_mul_pow_le_one (n r : ℕ) (ε : ℝ) (hε : 0 < ε)
    (hscale : Real.exp 1 * n * ε ≤ r) :
    (n.choose r : ℝ) * ε ^ r ≤ 1 := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  have hrpos : 0 < r := Nat.pos_of_ne_zero hr
  have hrR : (0 : ℝ) < r := by exact_mod_cast hrpos
  have hratio : Real.exp 1 * n / r * ε ≤ 1 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hrR).mpr
    simpa using hscale
  calc
    (n.choose r : ℝ) * ε ^ r ≤ (Real.exp 1 * n / r) ^ r * ε ^ r :=
      mul_le_mul_of_nonneg_right (choose_le_exp_mul_div_pow n r hrpos) (by positivity)
    _ = (Real.exp 1 * n / r * ε) ^ r := (mul_pow _ _ _).symm
    _ ≤ 1 ^ r := pow_le_pow_left₀ (by positivity) hratio r
    _ = 1 := by simp

/-- A convenient rational slack: the paper's coefficient `3` exceeds `e`. -/
theorem choose_mul_pow_le_one_of_three_mul (n r : ℕ) (ε : ℝ) (hε : 0 < ε)
    (hscale : 3 * ε * n ≤ r) :
    (n.choose r : ℝ) * ε ^ r ≤ 1 := by
  apply choose_mul_pow_le_one n r ε hε
  have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hmul := mul_le_mul_of_nonneg_right he (show 0 ≤ ε * n by positivity)
  nlinarith

/-! ### Upstream module `LowDensityRounded546.lean` -/

/-!
# A completely rounded integer-power low-density pair lemma

An implementation of Sudakov's Lemma 2.3 with `u = ceil (ε*t)` and reservoir
`ε^(20*u)*N`. Since `u ≤ 2*ε*t` when `ε*t ≥ 1`, this gives the same type of
lemma with real exponent constant 40. The larger absolute constant is harmless
for Erdős #546. No graph-theoretic implication is assumed.
-/

section

open _root_.Finset
variable {V : Type*} [DecidableEq V]

set_option maxHeartbeats 2000000 in
/-- The integer-power version permits any integer `u ≥ ε*t`; choosing its
ceiling gives the desired asymptotic loss. All host and clique sizes are exact
natural cardinalities, and the reservoir lower bound is a real inequality. -/
theorem exists_monoPair_of_low_density_integer_power
    (H : SimpleGraph V) [DecidableRel H.Adj] (U : Finset V) (ε : ℝ) (t u : ℕ)
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 8) (hεt : 1 ≤ ε * t)
    (hu : ε * t ≤ u) (hu1 : 1 ≤ u)
    (hsize : (t : ℝ) ≤ ε ^ (20 * u) * U.card)
    (hdensity : (redDegreeSum H U : ℝ) ≤ ε * U.card ^ 2) :
    ∃ X Y : Finset V, X ⊆ U ∧ Y ⊆ U ∧
      (MonoPair H X Y ∨ MonoPair Hᶜ X Y) ∧ X.card = t ∧
      ε ^ (20 * u) * U.card ≤ (Y.card : ℝ) := by
  classical
  have hεone : ε ≤ 1 := by linarith
  have htpos : 0 < t := by
    by_contra hn
    have : t = 0 := by omega
    norm_num [this] at hεt
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (Nat.succ_le_of_lt htpos)
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hN0 : (0 : ℝ) ≤ U.card := Nat.cast_nonneg U.card
  have huR : ε * t ≤ (u : ℝ) := hu
  have hu1R : (1 : ℝ) ≤ u := by exact_mod_cast hu1
  have hpow_small : ε ^ (20 * u) ≤ 1 / 84 := by
    calc
      ε ^ (20 * u) ≤ ε ^ 3 := pow_le_pow_of_le_one hε.le hεone (by omega)
      _ ≤ (1 / 8 : ℝ) ^ 3 := pow_le_pow_left₀ hε.le hεsmall 3
      _ ≤ 1 / 84 := by norm_num
  have hNlargeR : 84 * (t : ℝ) ≤ U.card := by
    have hp := mul_le_mul_of_nonneg_right hpow_small hN0
    nlinarith only [hp, hsize]
  have hNlarge : 84 * t ≤ U.card := by exact_mod_cast hNlargeR
  have hNpos : 0 < U.card := by omega
  obtain ⟨T, hTU, hTcard, hTdeg⟩ :=
    exists_half_subset_degree_le_density H U ε hε hdensity
  have hTpos : 0 < T.card := by omega
  obtain ⟨B, hBT, hBc, hBpos, hBbound, hBcase⟩ :
      ∃ B : Finset V, B ⊆ T ∧ Hᶜ.IsClique (B : Set V) ∧ 0 < B.card ∧
        B.card ≤ 2 * t ∧ (B.card = 2 * t ∨ MaximumClique Hᶜ B T) := by
    obtain ⟨B₀, hmax⟩ := exists_maximumClique Hᶜ T
    by_cases hbig : 2 * t ≤ B₀.card
    · obtain ⟨B, hBB, hBcard⟩ := exists_subset_card_eq hbig
      refine ⟨B, hBB.trans hmax.1, hmax.2.1.subset (by simpa using hBB), ?_, ?_, Or.inl hBcard⟩
      · omega
      · omega
    · obtain ⟨v, hv⟩ := card_pos.mp hTpos
      have hsingle : Hᶜ.IsClique (({v} : Finset V) : Set V) := by
        simp [SimpleGraph.IsClique]
      have hB1 : 1 ≤ B₀.card := by
        simpa using hmax.2.2 {v} (singleton_subset_iff.mpr hv) hsingle
      exact ⟨B₀, hmax.1, hmax.2.1, by omega, by omega, Or.inr hmax⟩
  obtain ⟨F, hFsub, hFbudget, hFmask⟩ :=
    exists_third_budget_mask_subset H T B U.card ε hε hBpos (by
      intro b hb
      exact hTdeg b (hBT hb))
  have hFB : Disjoint B F := by
    apply disjoint_left.mpr
    intro b hb hf
    exact (mem_sdiff.mp (hFsub hf)).2 hb
  have hFT : F ⊆ T := hFsub.trans Finset.sdiff_subset
  have hFU : F ⊆ U := hFT.trans hTU
  have hBcardT : B.card ≤ T.card := card_le_card hBT
  have hFlarge : (U.card : ℝ) / 7 ≤ F.card := by
    have hdiff : (((T \ B).card : ℕ) : ℝ) = (T.card : ℝ) - B.card := by
      rw [card_sdiff_of_subset hBT, Nat.cast_sub hBcardT]
    have hTcardR : (U.card : ℝ) ≤ 2 * T.card := by exact_mod_cast hTcard
    have hBboundR : (B.card : ℝ) ≤ 2 * t := by exact_mod_cast hBbound
    rw [hdiff] at hFbudget
    linarith only [hFbudget, hTcardR, hBboundR, hNlargeR]
  let r : ℕ := ⌈3 * ε * B.card⌉₊
  let l : ℕ := ⌈8 * ε * t⌉₊
  have hb0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg B.card
  have hBboundR : (B.card : ℝ) ≤ 2 * t := by exact_mod_cast hBbound
  have hepsB := mul_le_mul_of_nonneg_left hBboundR hε.le
  have hεBt : 3 * ε * B.card ≤ 6 * ε * t := by nlinarith only [hepsB]
  have hrscale : 3 * ε * B.card ≤ (r : ℝ) := Nat.le_ceil _
  have hrupper : (r : ℝ) < 3 * ε * B.card + 1 := Nat.ceil_lt_add_one (by positivity)
  have hlscale : 8 * ε * t ≤ (l : ℝ) := Nat.le_ceil _
  have hlupper : (l : ℝ) < 8 * ε * t + 1 := Nat.ceil_lt_add_one (by positivity)
  have hrB : r ≤ B.card := by
    apply Nat.ceil_le.mpr
    have hmul := mul_nonneg (show 0 ≤ (1 / 8 : ℝ) - ε by linarith) hb0
    nlinarith only [hmul, hb0]
  have hlt : l ≤ t := by
    apply Nat.ceil_le.mpr
    have hmul := mul_nonneg (show 0 ≤ (1 / 8 : ℝ) - ε by linarith) ht0
    nlinarith only [hmul, ht0]
  have hrl : r < l := by
    have hR : (r : ℝ) < l := by nlinarith only [hrupper, hεBt, hεt, hlscale]
    exact_mod_cast hR
  have hrbound : r ≤ 7 * u := by
    have : (r : ℝ) ≤ 7 * u := by nlinarith only [hrupper, hεBt, huR, hu1R]
    exact_mod_cast this
  have hlbound : l ≤ 9 * u := by
    have : (l : ℝ) ≤ 9 * u := by nlinarith only [hlupper, huR, hu1R]
    exact_mod_cast this
  have hrlt : r + l ≤ 16 * u := by omega
  have hm : ∀ v ∈ F, (B.filter (H.Adj v)).card ≤ r := by
    intro v hv
    exact Nat.cast_le.mp ((hFmask v hv).trans hrscale)
  have hsmall_binom : (B.card.choose r : ℝ) * ε ^ r ≤ 1 :=
    choose_mul_pow_le_one_of_three_mul B.card r ε hε hrscale
  have hlarge_binom : ((t + l).choose t : ℝ) * ε ^ l ≤ 1 := by
    rw [Nat.choose_symm_add]
    apply choose_mul_pow_le_one_of_three_mul (t + l) l ε hε
    have hlR : (l : ℝ) ≤ t := by exact_mod_cast hlt
    have hmul := mul_le_mul_of_nonneg_left hlR hε.le
    simp only [Nat.cast_add]
    nlinarith only [hmul, hlscale]
  let C : ℕ := B.card.choose r * (t + l).choose t
  have hCscale : (C : ℝ) * ε ^ (r + l) ≤ 1 := by
    have hmul := mul_le_mul hsmall_binom hlarge_binom (by positivity) (by norm_num : (0 : ℝ) ≤ 1)
    dsimp [C]
    rw [Nat.cast_mul, pow_add]
    nlinarith only [hmul]
  let A : ℝ := ε ^ (20 * u) * U.card
  let q : ℕ := ⌈A⌉₊
  have hA1 : 1 ≤ A := ht1.trans hsize
  have hA0 : 0 ≤ A := (by norm_num : (0 : ℝ) ≤ 1).trans hA1
  have hqA : A ≤ (q : ℝ) := Nat.le_ceil _
  have hqthree : ((q + 1 : ℕ) : ℝ) ≤ 3 * A := by
    have hqupper : (q : ℝ) < A + 1 := Nat.ceil_lt_add_one hA0
    simp only [Nat.cast_add, Nat.cast_one]
    linarith only [hqupper, hA1]
  let z : ℕ := 20 * u - (r + l)
  have hz4 : 4 ≤ z := by dsimp [z]; omega
  have hpow_split : ε ^ (20 * u) = ε ^ (r + l) * ε ^ z := by
    rw [← pow_add]
    congr 1
    dsimp [z]
    omega
  have hpz : ε ^ z ≤ 1 / 21 := by
    calc
      ε ^ z ≤ ε ^ 4 := pow_le_pow_of_le_one hε.le hεone hz4
      _ ≤ (1 / 8 : ℝ) ^ 4 := pow_le_pow_left₀ hε.le hεsmall 4
      _ ≤ 1 / 21 := by norm_num
  have hCA : (C : ℝ) * A ≤ ε ^ z * U.card := by
    have hmul := mul_le_mul_of_nonneg_right hCscale (show 0 ≤ ε ^ z * U.card by positivity)
    dsimp [A]
    rw [hpow_split]
    nlinarith only [hmul]
  have hthreshold : (C : ℝ) * (q + 1 : ℕ) ≤ (U.card : ℝ) / 7 := by
    have hqmul := mul_le_mul_of_nonneg_left hqthree (Nat.cast_nonneg C)
    have hpzmul := mul_le_mul_of_nonneg_right hpz hN0
    nlinarith only [hCA, hqmul, hpzmul]
  have hFsize : B.card.choose r * ((t + l).choose t * (q + 1)) ≤ F.card := by
    have hR : ((C * (q + 1) : ℕ) : ℝ) ≤ (F.card : ℝ) := by
      simpa only [Nat.cast_mul] using hthreshold.trans hFlarge
    have hNat : C * (q + 1) ≤ F.card := by exact_mod_cast hR
    simpa only [C, Nat.mul_assoc] using hNat
  rcases hBcase with hBlarge | hmax
  · have hrt : r ≤ t := by
      apply Nat.ceil_le.mpr
      rw [hBlarge, Nat.cast_mul, Nat.cast_ofNat]
      have hmul := mul_nonneg (show 0 ≤ (1 / 8 : ℝ) - ε by linarith) ht0
      nlinarith only [hmul, ht0]
    have htr : t + r ≤ B.card := by omega
    have hmasksize : B.card.choose r * q ≤ F.card := by
      have hchoosepos : 1 ≤ (t + l).choose t := Nat.succ_le_of_lt (Nat.choose_pos (by omega))
      have hqbound : q ≤ (t + l).choose t * (q + 1) := by
        exact (Nat.le_succ q).trans (by
          simpa only [Nat.one_mul] using Nat.mul_le_mul_right (q + 1) hchoosepos)
      exact (Nat.mul_le_mul_left _ hqbound).trans hFsize
    obtain ⟨X, Y, hXB, hYF, hp, hXcard, hYcard⟩ :=
      exists_blue_monoPair_of_clique_masks H B F r t q hBc hFB hrB htr hm hmasksize
    refine ⟨X, Y, hXB.trans (hBT.trans hTU), hYF.trans hFU, Or.inr hp, hXcard, ?_⟩
    exact hqA.trans (Nat.cast_le.mpr hYcard)
  · obtain ⟨X, Y, hXF, hYF, hp, hXcard, hYcard⟩ :=
      exists_red_monoPair_of_maximum_complClique_masks H B T F r t l q
        hmax hFT hFB hrB hrl hm hFsize
    refine ⟨X, Y, hXF.trans hFU, hYF.trans hFU, Or.inl hp, hXcard, ?_⟩
    exact hqA.trans (Nat.cast_le.mpr hYcard)

end

/-! ### Upstream module `PairLifting546.lean` -/

/-!
# Lifting monochromatic pairs from induced reservoirs

The subtype inclusion preserves non-induced copies, both monochromatic colors,
and finite cardinalities. This module supplies the ambient graph interfaces for
a density argument performed inside an induced reservoir.
-/

section

open _root_.SimpleGraph

/-- Forget the membership proofs in a finite set of subtype vertices. -/
def ambientFinset {W : Type*} (S : Set W) (X : Finset S) : Finset W :=
  X.map (Function.Embedding.subtype (fun w => w ∈ S))

theorem ambientFinset_card {W : Type*} (S : Set W) (X : Finset S) :
    (ambientFinset S X).card = X.card := by
  simp [ambientFinset]

theorem ambientFinset_subset {W : Type*} (S : Set W) (X : Finset S) :
    (ambientFinset S X : Set W) ⊆ S := by
  intro w hw
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
  exact v.property

theorem ambientFinset_subset_coe {W : Type*} (S : Finset W) (X : Finset (S : Set W)) :
    ambientFinset (S : Set W) X ⊆ S :=
  ambientFinset_subset (S : Set W) X

/-- Injective adjacency-preserving maps carry monochromatic pairs to their images. -/
theorem monoPair_map_of_copy {V W : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (c : G.Copy H) (X Y : Finset V)
    (hp : MonoPair G X Y) : MonoPair H (X.map c.toEmbedding) (Y.map c.toEmbedding) := by
  rcases hp with ⟨hd, hc, hcross⟩
  refine ⟨(Finset.disjoint_map c.toEmbedding).mpr hd, ?_, ?_⟩
  · intro x hx y hy hne
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hy
    exact c.toHom.map_adj (hc hv hw (fun he => hne (congrArg c he)))
  · intro x hx y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hy
    exact c.toHom.map_adj (hcross v hv w hw)

theorem monoPair_induce_lift {W : Type*} [DecidableEq W]
    (H : SimpleGraph W) (S : Set W) (X Y : Finset S)
    (hp : MonoPair (H.induce S) X Y) :
    MonoPair H (ambientFinset S X) (ambientFinset S Y) := by
  classical
  exact monoPair_map_of_copy (H.induce S) H
    (SimpleGraph.Embedding.induce (G := H) S).toCopy X Y hp

/-- Complementation commutes with restriction through the injective subtype inclusion. -/
theorem induce_compl_eq {W : Type*} (H : SimpleGraph W) (S : Set W) :
    (Hᶜ).induce S = (H.induce S)ᶜ := by
  change SimpleGraph.comap (fun w : S => (w : W)) Hᶜ =
    (SimpleGraph.comap (fun w : S => (w : W)) H)ᶜ
  exact comap_compl_of_injective _ Subtype.val_injective H

theorem monoPair_induce_compl_lift {W : Type*} [DecidableEq W]
    (H : SimpleGraph W) (S : Set W) (X Y : Finset S)
    (hp : MonoPair (H.induce S)ᶜ X Y) :
    MonoPair Hᶜ (ambientFinset S X) (ambientFinset S Y) := by
  apply monoPair_induce_lift Hᶜ S X Y
  rw [induce_compl_eq]
  exact hp

end

/-! ### Upstream module `AmplificationGraph546.lean` -/

/-!
# Graph-theoretic step of monochromatic-pair amplification

Given a $G$-free finite reservoir $Y$, hereditary sparse-cut extraction and
the low-density monochromatic-pair lemma produce a new monochromatic pair
$(P, Q)$ inside $Y$.
-/

section

open _root_.SimpleGraph _root_.Finset

theorem monochromatic_pair_in_free_reservoir {V W : Type*}
    [Fintype V] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W)
    (Y : Finset W) (D r h t u : ℕ) (ε : ℝ)
    (hr : 1 ≤ r) (hε : 0 < ε) (hεsmall : ε ≤ 1 / 8)
    (hn : 0 < Fintype.card V) (hdegree : ∀ v, G.degree v ≤ D)
    (hinverse : 2 * (D + 1 : ℝ) ≤ (ε / 8)^D * r)
    (hdepth : 1 / (2^h : ℝ) ≤ ε / 2)
    (hfree : ¬ G.IsContained (H.induce (Y : Set W)))
    (hextract : (2 * r)^h * Fintype.card V ≤ Y.card)
    (hεt : 1 ≤ ε * t) (hu : ε * t ≤ u) (hu1 : 1 ≤ u)
    (hpair : (t : ℝ) ≤ ε^(20 * u) * ((Y.card : ℝ) / (2 * (r : ℝ)^h))) :
    ∃ P Q : Finset W, P ⊆ Y ∧ Q ⊆ Y ∧
      (MonoPair H P Q ∨ MonoPair Hᶜ P Q) ∧ P.card = t ∧
      ε^(20 * u) * ((Y.card : ℝ) / (2 * (r : ℝ)^h)) ≤ Q.card := by
  classical
  obtain ⟨U, _, hUlower, hUdensity⟩ := sparse_subset_of_no_boundedDegree_copy
    G (H.induce (Y : Set W)) D r h ε hr hε (by linarith) hn
    (by
      intro v
      have hv := hdegree v
      simp only [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card] at hv ⊢
      exact hv)
    hinverse hdepth hfree univ (by simpa using hextract)
  have hUlower' : (Y.card : ℝ) / (2 * (r : ℝ)^h) ≤ U.card := by
    simpa using hUlower
  have hsize : (t : ℝ) ≤ ε^(20 * u) * U.card :=
    hpair.trans (mul_le_mul_of_nonneg_left hUlower' (pow_nonneg hε.le _))
  have hdensity : (redDegreeSum (H.induce (Y : Set W)) U : ℝ) ≤
      ε * U.card ^ 2 := by
    rw [redDegreeSum_eq_card_interedges]
    exact hUdensity
  obtain ⟨P, Q, _, _, hp, hPcard, hQlower⟩ :=
    exists_monoPair_of_low_density_integer_power (H.induce (Y : Set W)) U ε t u
      hε hεsmall hεt hu hu1 hsize hdensity
  refine ⟨ambientFinset (Y : Set W) P, ambientFinset (Y : Set W) Q,
    ambientFinset_subset_coe Y P, ambientFinset_subset_coe Y Q, ?_, ?_, ?_⟩
  · rcases hp with hp | hp
    · exact Or.inl (monoPair_induce_lift H (Y : Set W) P Q hp)
    · exact Or.inr (monoPair_induce_compl_lift H (Y : Set W) P Q hp)
  · simpa only [ambientFinset_card] using hPcard
  · rw [ambientFinset_card]
    exact (mul_le_mul_of_nonneg_left hUlower' (pow_nonneg hε.le _)).trans hQlower

end

/-! ### Upstream module `SudakovScalars546.lean` -/

/-!
# Scalar inequalities for Sudakov's sparse Ramsey argument

Establishes the real and natural-number inequalities used across the greedy
embedding, sparse-cut extraction, and amplification schedule.
-/

theorem nat_two_pow_ge_succ (r : ℕ) : r + 1 ≤ 2 ^ r := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [pow_succ]
    omega

theorem nat_sparse_loss_bound_index (k : ℕ) :
    8 * (k + 3) ^ 2 ≤ 9 * 2 ^ (k + 3) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hpoly : (k + 4) ^ 2 ≤ 2 * (k + 3) ^ 2 := by
      exact_mod_cast (show ((k : ℝ) + 4) ^ 2 ≤ 2 * ((k : ℝ) + 3) ^ 2 by
        nlinarith [sq_nonneg (k : ℝ), show (0 : ℝ) ≤ k from Nat.cast_nonneg k])
    calc
      8 * (k + 1 + 3) ^ 2 = 8 * (k + 4) ^ 2 := by congr 2
      _ ≤ 16 * (k + 3) ^ 2 := by nlinarith
      _ ≤ 18 * 2 ^ (k + 3) := by nlinarith
      _ = 9 * 2 ^ (k + 1 + 3) := by
        rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ]
        ring

theorem nat_sparse_loss_bound (a : ℕ) (ha : 3 ≤ a) :
    8 * a ^ 2 ≤ 9 * 2 ^ a := by
  have h := nat_sparse_loss_bound_index (a - 3)
  simpa [Nat.sub_add_cancel ha] using h

/-- An integer geometric schedule removes cube roots and iteration rounding. -/
def nextAmplificationParameter546 (a : ℕ) : ℕ := (4 * a + 2) / 3

theorem nextAmplificationParameter546_ge (a : ℕ) :
    (4 / 3 : ℝ) * a ≤ nextAmplificationParameter546 a := by
  have h : 4 * a ≤ 3 * ((4 * a + 2) / 3) := by omega
  have hreal : (4 : ℝ) * a ≤ 3 * (nextAmplificationParameter546 a : ℝ) := by
    exact_mod_cast h
  linarith

theorem nat_cube_growth_two_step (a : ℕ) (ha : 4 ≤ a) :
    (a + 2) ^ 3 ≤ 4 * a ^ 3 := by
  have hsq : 4 * a ≤ a * a := Nat.mul_le_mul_right a ha
  have hcube : 4 * (a * a) ≤ a * (a * a) := Nat.mul_le_mul_right (a * a) ha
  nlinarith

theorem nat_rounded_amplification_growth_index (k : ℕ) :
    nextAmplificationParameter546 (k + 3) ^ 3 ≤ 2 ^ (2 * (k + 3)) := by
  induction k with
  | zero => norm_num [nextAmplificationParameter546]
  | succ k ih =>
    have hbase : 4 ≤ nextAmplificationParameter546 (k + 3) := by
      dsimp [nextAmplificationParameter546]
      omega
    have hnext : nextAmplificationParameter546 (k + 1 + 3) ≤
        nextAmplificationParameter546 (k + 3) + 2 := by
      dsimp [nextAmplificationParameter546]
      omega
    have hpoly := nat_cube_growth_two_step _ hbase
    calc
      nextAmplificationParameter546 (k + 1 + 3) ^ 3 ≤
          (nextAmplificationParameter546 (k + 3) + 2) ^ 3 :=
        Nat.pow_le_pow_left hnext 3
      _ ≤ 4 * nextAmplificationParameter546 (k + 3) ^ 3 := hpoly
      _ ≤ 4 * 2 ^ (2 * (k + 3)) := Nat.mul_le_mul_left 4 ih
      _ = 2 ^ (2 * (k + 1 + 3)) := by
        rw [show 2 * (k + 1 + 3) = 2 * (k + 3) + 2 by omega, pow_add]
        norm_num
        ring

theorem nat_rounded_amplification_growth (a : ℕ) (ha : 3 ≤ a) :
    nextAmplificationParameter546 a ^ 3 ≤ 2 ^ (2 * a) := by
  have h := nat_rounded_amplification_growth_index (a - 3)
  simpa [Nat.sub_add_cancel ha] using h

/-! ### Upstream module `SudakovScalarsSuccessor546.lean` -/

/-!
# Terminal-scale and reciprocal-sum bounds for amplification

Establishes the finite reciprocal tail bound and the properties of the terminal
amplification scale `finalAmplificationParameter546 m = Nat.log2 m / 2`.
-/

/-- The final integer parameter is half the natural binary logarithm. -/
def finalAmplificationParameter546 (m : ℕ) : ℕ := Nat.log2 m / 2

theorem finalAmplificationParameter546_lower (m : ℕ) (hm : m ≠ 0) :
    2 ^ (2 * finalAmplificationParameter546 m) ≤ m := by
  have hlog : 2 ^ Nat.log2 m ≤ m := by
    rw [Nat.log2_eq_log_two]
    exact Nat.pow_log_le_self 2 hm
  have hexp : 2 * finalAmplificationParameter546 m ≤ Nat.log2 m := by
    dsimp [finalAmplificationParameter546]
    omega
  exact (Nat.pow_le_pow_right (by omega : 0 < 2) hexp).trans hlog

theorem finalAmplificationParameter546_upper (m : ℕ) :
    m < 4 * 2 ^ (2 * finalAmplificationParameter546 m) := by
  have hlog : m < 2 ^ (Nat.log2 m + 1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by omega : 1 < 2) m
  have hexp : Nat.log2 m + 1 ≤ 2 * finalAmplificationParameter546 m + 2 := by
    dsimp [finalAmplificationParameter546]
    omega
  calc
    m < 2 ^ (Nat.log2 m + 1) := hlog
    _ ≤ 2 ^ (2 * finalAmplificationParameter546 m + 2) :=
      Nat.pow_le_pow_right (by omega : 0 < 2) hexp
    _ = 4 * 2 ^ (2 * finalAmplificationParameter546 m) := by
      rw [pow_add]
      norm_num
      ring

theorem finalAmplificationParameter546_ge_three (m : ℕ) (hm : 64 ≤ m) :
    3 ≤ finalAmplificationParameter546 m := by
  have hmzero : m ≠ 0 := by omega
  have hlog : 6 ≤ Nat.log2 m := by
    rw [Nat.log2_eq_log_two]
    apply (Nat.le_log_iff_pow_le (by omega : 1 < 2) hmzero).2
    norm_num
    exact hm
  dsimp [finalAmplificationParameter546]
  omega

theorem finalAmplificationParameter546_sqrt_lower (m : ℕ) (hm : m ≠ 0) :
    (2 : ℝ) ^ finalAmplificationParameter546 m ≤ Real.sqrt m := by
  have hpower : (2 : ℝ) ^ (2 * finalAmplificationParameter546 m) ≤ m := by
    exact_mod_cast finalAmplificationParameter546_lower m hm
  apply Real.le_sqrt_of_sq_le
  rw [← pow_mul, Nat.mul_comm (finalAmplificationParameter546 m) 2]
  exact hpower

theorem finalAmplificationParameter546_clique_size (m : ℕ) (hm : 64 ≤ m) :
    (2 : ℝ) ^ (2 * finalAmplificationParameter546 m) * Real.sqrt m ≥ 2 * m := by
  have hupper : (m : ℝ) < 4 * (2 : ℝ) ^ (2 * finalAmplificationParameter546 m) := by
    exact_mod_cast finalAmplificationParameter546_upper m
  have hsqrt : (8 : ℝ) ≤ Real.sqrt m := by
    apply Real.le_sqrt_of_sq_le
    norm_num
    exact_mod_cast hm
  have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * finalAmplificationParameter546 m) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hsqrt hpow
  nlinarith

/-! ### Upstream module `SudakovAmplificationScalars546.lean` -/

/-!
Coarse amplification exponent budgets. The hypotheses expose the checked
natural-log and degree-deletion inequalities, so this module imports only
Mathlib and can be checked independently of the graph machinery.
-/

theorem nat_ceil_le_two_mul_of_one_le (x : ℝ) (hx : 1 ≤ x) :
    (Nat.ceil x : ℝ) ≤ 2 * x := by
  have h := Nat.ceil_lt_add_one (by linarith : 0 ≤ x)
  linarith

/-- The two natural ceiling estimates lose a factor of four in `u`. -/
theorem rounded_sparse_parameter_bound (a : ℕ) (s t u : ℝ)
    (ht : t ≤ 2 * (2 : ℝ) ^ (2 * a) * s)
    (hu : u ≤ 2 * t / (2 : ℝ) ^ (3 * a)) :
    u ≤ 4 * s / (2 : ℝ) ^ a := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
  have hp2 : (0 : ℝ) < (2 : ℝ) ^ (2 * a) := by positivity
  have hp3 : (0 : ℝ) < (2 : ℝ) ^ (3 * a) := by positivity
  have hu' := (le_div_iff₀ hp3).mp hu
  have hsplit : (2 : ℝ) ^ (3 * a) = (2 : ℝ) ^ (2 * a) * (2 : ℝ) ^ a := by
    rw [show 3 * a = 2 * a + a by omega, pow_add]
  rw [hsplit] at hu'
  apply (le_div_iff₀ hp).2
  apply (mul_le_mul_iff_left₀ hp2).mp
  nlinarith only [ht, hu']

theorem amplification_epsilon_bound (a : ℕ) (ha : 1 ≤ a) :
    0 < 1 / (2 : ℝ) ^ (3 * a) ∧ 1 / (2 : ℝ) ^ (3 * a) ≤ 1 / 8 := by
  have hN : 8 ≤ 2 ^ (3 * a) := by
    calc
      8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (3 * a) := Nat.pow_le_pow_right (by omega) (by omega)
  have hR : (8 : ℝ) ≤ (2 : ℝ) ^ (3 * a) := by exact_mod_cast hN
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) hR⟩

theorem amplification_sparse_scale_ge_one (a : ℕ) (s : ℝ)
    (hs : (2 : ℝ) ^ a ≤ s) :
    1 ≤ (1 / (2 : ℝ) ^ (3 * a)) * ((2 : ℝ) ^ (2 * a) * s) := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
  have hsplit : (2 : ℝ) ^ (3 * a) = (2 : ℝ) ^ (2 * a) * (2 : ℝ) ^ a := by
    rw [show 3 * a = 2 * a + a by omega, pow_add]
  have he : (1 / (2 : ℝ) ^ (3 * a)) * ((2 : ℝ) ^ (2 * a) * s) =
      s / (2 : ℝ) ^ a := by
    rw [hsplit]
    field_simp
  rw [he]
  apply (le_div_iff₀ hp).2
  simpa using hs

theorem nat_twice_size_log_threshold_bound (m A : ℕ)
    (hm : m < 4 * 2 ^ (2 * A)) :
    2 * m < 2 ^ (2 * A + 3) := by
  calc
    2 * m < 2 * (4 * 2 ^ (2 * A)) := Nat.mul_lt_mul_of_pos_left hm (by omega)
    _ = 2 ^ (2 * A + 3) := by rw [pow_add]; norm_num; ring

/-- The complete-graph Ramsey input fits the amplification exponent budget. -/
theorem ramsey_vertex_exponent_bound (m a A : ℕ)
    (ha : 3 ≤ a) (haA : a ≤ A)
    (hupper : (2 : ℝ) * m < (2 : ℝ) ^ (2 * A + 3))
    (hquad : (8 : ℝ) * (A : ℝ) ^ 2 ≤ 9 * (2 : ℝ) ^ A)
    (hsqrt : (2 : ℝ) ^ A ≤ Real.sqrt m) :
    (2 : ℝ) * m ≤ Real.rpow 2 (4 * Real.sqrt m / a) := by
  have hapos : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hA : (3 : ℝ) ≤ A := by exact_mod_cast (show 3 ≤ A by omega)
  have haA' : (a : ℝ) ≤ A := by exact_mod_cast haA
  have hs : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
  have hfirst := mul_le_mul_of_nonneg_right haA'
    (show (0 : ℝ) ≤ 2 * (A : ℝ) + 3 by positivity)
  have hsecond : (A : ℝ) * (2 * A + 3) ≤ 3 * (A : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((A : ℝ) - 3)]
  have hp := mul_le_mul_of_nonneg_left hsqrt (by norm_num : (0 : ℝ) ≤ 9)
  have hexponent : ((2 * A + 3 : ℕ) : ℝ) ≤ 4 * Real.sqrt m / a := by
    apply (le_div_iff₀ hapos).2
    push_cast
    nlinarith
  calc
    (2 : ℝ) * m ≤ (2 : ℝ) ^ (2 * A + 3) := hupper.le
    _ = Real.rpow 2 ((2 * A + 3 : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
    _ ≤ Real.rpow 2 (4 * Real.sqrt m / a) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexponent

theorem nat_extraction_ratio_bound (a D : ℕ) (hD : D + 1 ≤ 2 ^ D) :
    2 * (D + 1) * 2 ^ ((3 * a + 3) * D) ≤ 2 ^ (1 + (3 * a + 4) * D) := by
  calc
    2 * (D + 1) * 2 ^ ((3 * a + 3) * D) ≤
        2 * 2 ^ D * 2 ^ ((3 * a + 3) * D) := by gcongr
    _ = 2 ^ (1 + (3 * a + 4) * D) := by
      rw [show 1 + (3 * a + 4) * D = 1 + D + (3 * a + 3) * D by ring]
      rw [pow_add, pow_add]
      norm_num

theorem extraction_inverse_exact (a D : ℕ) :
    ((1 / (2 : ℝ) ^ (3 * a)) / 8) ^ D *
        (2 * (D + 1 : ℝ) * (2 : ℝ) ^ ((3 * a + 3) * D)) =
      2 * (D + 1 : ℝ) := by
  have he : (1 / (2 : ℝ) ^ (3 * a)) / 8 = 1 / (2 : ℝ) ^ (3 * a + 3) := by
    norm_num [pow_add, div_div]
    ring
  rw [he, one_div_pow, ← pow_mul]
  field_simp

theorem extraction_depth_bound (a : ℕ) :
    1 / (2 : ℝ) ^ (3 * a + 2) ≤ (1 / (2 : ℝ) ^ (3 * a)) / 2 := by
  rw [pow_add]
  norm_num
  have hp : (0 : ℝ) < (2 : ℝ) ^ (3 * a) := by positivity
  field_simp; nlinarith [hp]

theorem amplification_target_prefactor_bound (a : ℕ) (s : ℝ)
    (ha : 3 ≤ a) (hquad : (8 : ℝ) * (a : ℝ) ^ 2 ≤ 9 * s) :
    2 * (a : ℝ) + 1 ≤ 3 * s / a := by
  have ha' : (3 : ℝ) ≤ a := by exact_mod_cast ha
  have hapos : (0 : ℝ) < a := by linarith
  apply (le_div_iff₀ hapos).2
  nlinarith [sq_nonneg ((a : ℝ) - 3)]

/-- The two cleanings and depth `3a+2` cost at most `50 sqrt(m)/a`. -/
theorem sparse_extraction_exponent_bound (a D : ℕ) (s : ℝ)
    (ha : 3 ≤ a)
    (hquad : (8 : ℝ) * (a : ℝ) ^ 2 ≤ 9 * s)
    (hdegree : (a : ℝ) ^ 3 * D ≤ 2 * s) :
    ((3 * a + 2 : ℕ) : ℝ) * (2 + (3 * (a : ℝ) + 4) * D) + 1 ≤
      50 * s / a := by
  have ha' : (3 : ℝ) ≤ a := by exact_mod_cast ha
  have hapos : (0 : ℝ) < a := by linarith
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hcoeff : 9 * (a : ℝ) ^ 2 + 18 * a + 8 ≤ 16 * (a : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((a : ℝ) - 3)]
  have hmul := mul_le_mul_of_nonneg_right hcoeff hD
  have hmul' := mul_le_mul_of_nonneg_left hmul hapos.le
  have hsmall : (a : ℝ) * (6 * a + 5) ≤ 18 * s := by nlinarith
  apply (le_div_iff₀ hapos).2
  push_cast
  nlinarith

/-- After two ceiling losses, the rounded low-density exponent is bounded. -/
theorem low_density_rounding_loss_bound (a : ℕ) (s u : ℝ)
    (ha : 3 ≤ a) (hu : 0 ≤ u)
    (hquad : (8 : ℝ) * (a : ℝ) ^ 2 ≤ 9 * (2 : ℝ) ^ a)
    (hupper : u ≤ 4 * s / (2 : ℝ) ^ a) :
    60 * a * u ≤ 270 * s / a := by
  have hapos : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hp : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
  have hu' := (le_div_iff₀ hp).mp hupper
  have hquad' := mul_le_mul_of_nonneg_right hquad hu
  apply (le_div_iff₀ hapos).2
  nlinarith

/-! ### Upstream module `QuantitativeAmplificationParameters546.lean` -/

/-! Concrete quantitative parameters for the unconditional graph amplifier. -/

theorem quantitative_amplification_parameters546 (m a D n N : ℕ)
    (hm : 64 ≤ m) (ha : 3 ≤ a)
    (haA : a ≤ finalAmplificationParameter546 m)
    (hD : (a : ℝ) ^ 3 * D ≤ 2 * Real.sqrt m) (hn : n ≤ 2 * m)
    (hN : Real.rpow 2 (500 * Real.sqrt m / a) ≤ N) :
    ∃ (ε : ℝ) (r h t u : ℕ), 1 ≤ r ∧ 0 < ε ∧ ε ≤ 1 / 8 ∧
      2 * (D + 1 : ℝ) ≤ (ε / 8) ^ D * r ∧
      1 / (2 ^ h : ℝ) ≤ ε / 2 ∧ (2 * r) ^ h * n ≤ N ∧
      1 ≤ ε * t ∧ ε * t ≤ u ∧ 1 ≤ u ∧
      (t : ℝ) ≤ ε ^ (20 * u) * ((N : ℝ) / (2 * (r : ℝ) ^ h)) ∧
      (2 : ℝ) ^ (2 * a) * Real.sqrt m ≤ t ∧
      (N : ℝ) * Real.rpow 2 (-400 * Real.sqrt m / a) ≤
        ε ^ (20 * u) * ((N : ℝ) / (2 * (r : ℝ) ^ h)) := by
  let s : ℝ := Real.sqrt m
  let A : ℕ := finalAmplificationParameter546 m
  let ε : ℝ := 1 / (2 : ℝ) ^ (3 * a)
  let r : ℕ := 2 * (D + 1) * 2 ^ ((3 * a + 3) * D)
  let h : ℕ := 3 * a + 2
  let t : ℕ := ⌈(2 : ℝ) ^ (2 * a) * s⌉₊
  let u : ℕ := ⌈ε * t⌉₊
  let K : ℕ := 1 + (3 * a + 4) * D
  let den : ℝ := 2 * (r : ℝ) ^ h
  let Q : ℝ := ε ^ (20 * u) * ((N : ℝ) / den)
  have hmzero : m ≠ 0 := by omega
  have hapos : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hx : 0 ≤ s / a := div_nonneg hs hapos.le
  have hAthree : 3 ≤ A := finalAmplificationParameter546_ge_three m hm
  have hAquad : (8 : ℝ) * (A : ℝ) ^ 2 ≤ 9 * (2 : ℝ) ^ A := by
    exact_mod_cast nat_sparse_loss_bound A hAthree
  have haquad : (8 : ℝ) * (a : ℝ) ^ 2 ≤ 9 * (2 : ℝ) ^ a := by
    exact_mod_cast nat_sparse_loss_bound a ha
  have hAsqrt : (2 : ℝ) ^ A ≤ s := finalAmplificationParameter546_sqrt_lower m hmzero
  have hasqrt : (2 : ℝ) ^ a ≤ s := by
    have hpa : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ A := by
      exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) haA
    exact hpa.trans hAsqrt
  have haquadS : (8 : ℝ) * (a : ℝ) ^ 2 ≤ 9 * s := by
    exact haquad.trans (mul_le_mul_of_nonneg_left hasqrt (by norm_num))
  have hupper : (2 : ℝ) * m < (2 : ℝ) ^ (2 * A + 3) := by
    exact_mod_cast nat_twice_size_log_threshold_bound m A
      (finalAmplificationParameter546_upper m)
  have hvertex : (2 : ℝ) * m ≤ Real.rpow 2 (4 * s / a) :=
    ramsey_vertex_exponent_bound m a A ha haA hupper hAquad hAsqrt
  have hnreal : (n : ℝ) ≤ Real.rpow 2 (4 * s / a) := by
    have hnm : (n : ℝ) ≤ (2 : ℝ) * m := by exact_mod_cast hn
    exact hnm.trans hvertex
  obtain ⟨hε, hεsmall⟩ := amplification_epsilon_bound a (by omega)
  have hrpos : 0 < r := by dsimp [r]; positivity
  have hr : 1 ≤ r := Nat.succ_le_of_lt hrpos
  have hrnonneg : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hden : 0 < den := by dsimp [den]; positivity
  have hNnonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hinverse : 2 * (D + 1 : ℝ) ≤ (ε / 8) ^ D * r := by
    simpa [ε, r, Nat.cast_mul, Nat.cast_add, Nat.cast_pow] using
      (extraction_inverse_exact a D).ge
  have hdepth : 1 / (2 ^ h : ℝ) ≤ ε / 2 := by
    simpa [h, ε] using extraction_depth_bound a
  have hp2one : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * a) := one_le_pow₀ (by norm_num)
  have hs8 : (8 : ℝ) ≤ s := by
    apply Real.le_sqrt_of_sq_le
    norm_num
    exact_mod_cast hm
  have hbase : 1 ≤ (2 : ℝ) ^ (2 * a) * s := by
    have hh := mul_le_mul_of_nonneg_left hs8 (by positivity : 0 ≤ (2 : ℝ) ^ (2 * a))
    nlinarith only [hh, hp2one]
  have htbase : (2 : ℝ) ^ (2 * a) * s ≤ (t : ℝ) := Nat.le_ceil _
  have htupper : (t : ℝ) ≤ 2 * (2 : ℝ) ^ (2 * a) * s := by
    simpa [t, mul_assoc] using nat_ceil_le_two_mul_of_one_le _ hbase
  have hεt : 1 ≤ ε * t :=
    (amplification_sparse_scale_ge_one a s hasqrt).trans
      (mul_le_mul_of_nonneg_left htbase hε.le)
  have huscale : ε * t ≤ (u : ℝ) := Nat.le_ceil _
  have hu1 : 1 ≤ u := by exact_mod_cast hεt.trans huscale
  have huupper : (u : ℝ) ≤ 2 * (t : ℝ) / (2 : ℝ) ^ (3 * a) := by
    have hh := nat_ceil_le_two_mul_of_one_le (ε * t) hεt
    change (u : ℝ) ≤ 2 * (ε * t) at hh
    convert hh using 1; dsimp [ε]; ring
  have hubound : (u : ℝ) ≤ 4 * s / (2 : ℝ) ^ a :=
    rounded_sparse_parameter_bound a s t u htupper huupper
  have hlow : 60 * a * (u : ℝ) ≤ 270 * s / a :=
    low_density_rounding_loss_bound a s u ha (Nat.cast_nonneg u) haquad hubound
  have hextract : ((h : ℕ) : ℝ) * (2 + (3 * (a : ℝ) + 4) * D) + 1 ≤
      50 * s / a := sparse_extraction_exponent_bound a D s ha haquadS hD
  have hrnat : r ≤ 2 ^ K := nat_extraction_ratio_bound a D (nat_two_pow_ge_succ D)
  have hrreal : (r : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast hrnat
  have hhostExp : (((K + 1) * h : ℕ) : ℝ) ≤ 50 * s / a := by
    dsimp [K, h] at hextract ⊢
    push_cast at hextract ⊢
    nlinarith only [hextract]
  have hdenExp : ((1 + K * h : ℕ) : ℝ) ≤ 50 * s / a := by
    have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
    dsimp [K] at hextract ⊢
    push_cast at hextract ⊢
    nlinarith only [hextract, hh]
  have hhostBase : 2 * r ≤ 2 ^ (K + 1) := by
    calc
      2 * r ≤ 2 * 2 ^ K := Nat.mul_le_mul_left 2 hrnat
      _ = 2 ^ (K + 1) := by rw [pow_succ]; ring
  have hhostBound : (((2 * r) ^ h : ℕ) : ℝ) ≤ Real.rpow 2 (50 * s / a) := by
    calc
      (((2 * r) ^ h : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((K + 1) * h) := by
        exact_mod_cast (show (2 * r) ^ h ≤ 2 ^ ((K + 1) * h) by
          simpa only [pow_mul] using Nat.pow_le_pow_left hhostBase h)
      _ = Real.rpow 2 (((K + 1) * h : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
      _ ≤ Real.rpow 2 (50 * s / a) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hhostExp
  have hhostReal : (((2 * r) ^ h : ℕ) : ℝ) * n ≤ (N : ℝ) := by
    calc
      (((2 * r) ^ h : ℕ) : ℝ) * n ≤
          Real.rpow 2 (50 * s / a) * Real.rpow 2 (4 * s / a) :=
        mul_le_mul hhostBound hnreal (Nat.cast_nonneg n)
          (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le
      _ = Real.rpow 2 (54 * s / a) := by
        simp only [Real.rpow_eq_pow]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring
      _ ≤ Real.rpow 2 (500 * s / a) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          ring_nf at hx ⊢
          nlinarith only [hx])
      _ ≤ N := hN
  have hhost : (2 * r) ^ h * n ≤ N := by exact_mod_cast hhostReal
  have hdenBound : den ≤ Real.rpow 2 (50 * s / a) := by
    calc
      den ≤ 2 * (2 : ℝ) ^ (K * h) := by
        dsimp [den]
        have hh := pow_le_pow_left₀ hrnonneg hrreal h
        rw [← pow_mul] at hh
        exact mul_le_mul_of_nonneg_left hh (by norm_num)
      _ = Real.rpow 2 ((1 + K * h : ℕ) : ℝ) := by
        simp only [Real.rpow_eq_pow]
        rw [Real.rpow_natCast, pow_add]
        norm_num
      _ ≤ Real.rpow 2 (50 * s / a) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hdenExp
  have hεpower : ε ^ (20 * u) = Real.rpow 2 (-(60 * (a : ℝ) * u)) := by
    have he : 60 * (a : ℝ) * u = (((3 * a) * (20 * u) : ℕ) : ℝ) := by
      push_cast
      ring
    simp only [Real.rpow_eq_pow]
    rw [he, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    simp [ε, ← pow_mul]
  have hεlower : Real.rpow 2 (-270 * s / a) ≤ ε ^ (20 * u) := by
    rw [hεpower]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      ring_nf at hlow ⊢
      linarith only [hlow])
  have hinv : Real.rpow 2 (-50 * s / a) ≤ 1 / den := by
    calc
      Real.rpow 2 (-50 * s / a) = 1 / Real.rpow 2 (50 * s / a) := by
        simp only [Real.rpow_eq_pow]
        rw [show -50 * s / a = -(50 * s / a) by ring, Real.rpow_neg (by norm_num)]
        simp only [one_div]
      _ ≤ 1 / den := one_div_le_one_div_of_le hden hdenBound
  have hfrac : Real.rpow 2 (-320 * s / a) ≤ ε ^ (20 * u) / den := by
    calc
      Real.rpow 2 (-320 * s / a) =
          Real.rpow 2 (-270 * s / a) * Real.rpow 2 (-50 * s / a) := by
        simp only [Real.rpow_eq_pow]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring
      _ ≤ ε ^ (20 * u) * (1 / den) :=
        mul_le_mul hεlower hinv
          (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le
          (pow_nonneg hε.le _)
      _ = ε ^ (20 * u) / den := by ring
  have hQlower : (N : ℝ) * Real.rpow 2 (-320 * s / a) ≤ Q := by
    have hh := mul_le_mul_of_nonneg_left hfrac hNnonneg
    simpa [Q, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hh
  have hQreadiness : Real.rpow 2 (180 * s / a) ≤ Q := by
    calc
      Real.rpow 2 (180 * s / a) =
          Real.rpow 2 (500 * s / a) * Real.rpow 2 (-320 * s / a) := by
        simp only [Real.rpow_eq_pow]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring
      _ ≤ (N : ℝ) * Real.rpow 2 (-320 * s / a) :=
        mul_le_mul_of_nonneg_right hN
          (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le
      _ ≤ Q := hQlower
  have hs2m : s ≤ (2 : ℝ) * m := by
    have hsm : Real.sqrt (m : ℝ) ≤ m :=
      Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast (show 1 ≤ m by omega)))
    dsimp [s]
    nlinarith only [hsm, show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
  have hsvertex : s ≤ Real.rpow 2 (4 * s / a) := hs2m.trans hvertex
  have hpref := amplification_target_prefactor_bound a s ha haquadS
  have htBound : (t : ℝ) ≤ Real.rpow 2 (7 * s / a) := by
    calc
      (t : ℝ) ≤ 2 * (2 : ℝ) ^ (2 * a) * s := htupper
      _ ≤ 2 * (2 : ℝ) ^ (2 * a) * Real.rpow 2 (4 * s / a) :=
        mul_le_mul_of_nonneg_left hsvertex (by positivity)
      _ = Real.rpow 2 ((2 * a + 1 : ℕ) : ℝ) * Real.rpow 2 (4 * s / a) := by
        simp only [Real.rpow_eq_pow]
        rw [Real.rpow_natCast, pow_add]
        norm_num
        ring_nf; simp
      _ ≤ Real.rpow 2 (3 * s / a) * Real.rpow 2 (4 * s / a) := by
        apply mul_le_mul_of_nonneg_right _
          (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hpref
      _ = Real.rpow 2 (7 * s / a) := by
        simp only [Real.rpow_eq_pow]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring
  have htQ : (t : ℝ) ≤ Q := htBound.trans
    ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      ring_nf at hx ⊢
      nlinarith only [hx])).trans hQreadiness)
  have hfinalLoss : (N : ℝ) * Real.rpow 2 (-400 * s / a) ≤ Q := by
    have hp : Real.rpow 2 (-400 * s / a) ≤ Real.rpow 2 (-320 * s / a) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        ring_nf at hx ⊢
        nlinarith only [hx])
    exact (mul_le_mul_of_nonneg_left hp hNnonneg).trans hQlower
  exact ⟨ε, r, h, t, u, hr, hε, hεsmall, hinverse, hdepth, hhost,
    hεt, huscale, hu1, htQ, htbase, hfinalLoss⟩

/-! ### Upstream module `Amplification546.lean` -/

/-!
# One-color quantitative amplification

Combines the residual degree bound (`residual_degree_data_of_monoPair`),
the quantitative parameter schedule (`quantitative_amplification_parameters546`),
and the graph-free reservoir extraction (`monochromatic_pair_in_free_reservoir`)
to prove Sudakov's single-step monochromatic-pair amplification theorem.
-/

/-- Quantitative monochromatic-pair amplification step (Sudakov Section 3): for
$m \ge 64$, $|E(G)| = m$, $|V| \le 2m$, and scale
$3 \le a \le \lfloor \frac{1}{2}\log_2 m \rfloor$, a monochromatic pair
$(X, Y)$ in a $G$-free host $H$ with $|X| \ge a^3\sqrt{m}$ and
$|Y| \ge 2^{500\sqrt{m}/a}$ yields a monochromatic pair $(P, Q)$ inside $Y$
(in $H$ or $H^c$) with $|P| \ge 2^{2a}\sqrt{m}$ and
$|Q| \ge |Y| \cdot 2^{-400\sqrt{m}/a}$. -/
theorem quantitative_monoPair_amplification {V W : Type*}
    [Fintype V] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W)
    (m a : ℕ) (hm : 64 ≤ m) (hedges : G.edgeSet.ncard = m)
    (hvertices : Fintype.card V ≤ 2 * m)
    (ha : 3 ≤ a) (haA : a ≤ finalAmplificationParameter546 m)
    {X Y : Finset W} (hp : MonoPair H X Y)
    (hfree : ¬ G.IsContained H)
    (hX : (a : ℝ) ^ 3 * Real.sqrt m ≤ X.card)
    (hY : Real.rpow 2 (500 * Real.sqrt m / a) ≤ Y.card) :
    ∃ P Q : Finset W, P ⊆ Y ∧ Q ⊆ Y ∧
      (MonoPair H P Q ∨ MonoPair Hᶜ P Q) ∧
      (2 : ℝ) ^ (2 * a) * Real.sqrt m ≤ P.card ∧
      (Y.card : ℝ) * Real.rpow 2 (-400 * Real.sqrt m / a) ≤ Q.card := by
  classical
  obtain ⟨A, D, _, hn, hdegree, hD, hresidual_free⟩ :=
    residual_degree_data_of_monoPair G H m a (by omega) hedges hp hfree hX
  have hnupper : Fintype.card ↥((A : Set V)ᶜ) ≤ 2 * m :=
    (Fintype.card_subtype_le _).trans hvertices
  obtain ⟨ε, r, h, t, u, hr, hε, hεsmall, hinverse, hdepth,
    hextract, hεt, hu, hu1, hpair, ht, hretained⟩ :=
    quantitative_amplification_parameters546 m a D
      (Fintype.card ↥((A : Set V)ᶜ)) Y.card hm ha haA hD hnupper hY
  obtain ⟨P, Q, hPY, hQY, hmono, hPcard, hQlower⟩ :=
    monochromatic_pair_in_free_reservoir (G.induce ((A : Set V)ᶜ))
      H Y D r h t u ε hr hε hεsmall hn hdegree hinverse hdepth
      hresidual_free hextract hεt hu hu1 hpair
  refine ⟨P, Q, hPY, hQY, hmono, ?_, hretained.trans hQlower⟩
  simpa only [hPcard] using ht

/-! ### Upstream module `Initialization546.lean` -/

/-!
# Initial monochromatic pair for the amplification schedule

Applies Sudakov's Lemma 2.2 (`exists_monoPair`) at initial scale $a = 3$ to find
a monochromatic pair $(X, Y)$ with $|X| \ge 27 \sqrt{m}$ and
$|Y| \ge 2^{(500 + 1600/3)\sqrt{m}}$ inside any 2-colored complete host of
order at least $2^{2000\sqrt{m}}$.
-/

section

open _root_.SimpleGraph _root_.Finset

theorem initial_pair_for_sparse_ramsey {W : Type*} [Fintype W]
    (H : SimpleGraph W) (m : ℕ) (hm : 64 ≤ m)
    (hhost : (2 : ℝ) ^ (2000 * Real.sqrt m) ≤ Fintype.card W) :
    ∃ X Y : Finset W, (MonoPair H X Y ∨ MonoPair Hᶜ X Y) ∧
      (3 : ℝ)^3 * Real.sqrt m ≤ X.card ∧
      (2 : ℝ)^((500 + 4 * (400 : ℝ) / 3) * Real.sqrt m) ≤ Y.card := by
  classical
  let s : ℝ := Real.sqrt m
  let R : ℝ := (2 : ℝ)^((500 + 4 * (400 : ℝ) / 3) * s)
  let k : ℕ := ⌈27 * s⌉₊
  let r : ℕ := ⌈R⌉₊
  have hs : (8 : ℝ) ≤ s := by
    apply Real.le_sqrt_of_sq_le
    norm_num
    exact_mod_cast hm
  have hs0 : 0 ≤ s := by linarith
  have hR1 : 1 ≤ R := by
    calc
      (1 : ℝ) = (2 : ℝ)^((0 : ℝ)) := by simp
      _ ≤ R := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by positivity)
  have hkupper : (k : ℝ) < 27 * s + 1 := Nat.ceil_lt_add_one (by positivity)
  have hrupper : (r : ℝ) < R + 1 := Nat.ceil_lt_add_one (by linarith)
  have hrplus : (r : ℝ) + 1 ≤ 3 * R := by linarith
  have hchoose : (((k + k).choose k : ℕ) : ℝ) ≤ (2 : ℝ)^(2 * k) := by
    exact_mod_cast (by simpa [two_mul] using Nat.choose_le_two_pow (k + k) k)
  have hkpow : (2 : ℝ)^(2 * k) ≤ (2 : ℝ)^(54 * s + 2) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  have hthree : (3 : ℝ) ≤ (2 : ℝ)^((2 : ℝ)) := by norm_num
  have hslack : (54 * s + 2) +
      ((500 + 4 * (400 : ℝ) / 3) * s + 2) ≤ 2000 * s := by linarith
  have hthresholdR : (((k + k).choose k * (r + 1) : ℕ) : ℝ) ≤ Fintype.card W := by
    calc
      (((k + k).choose k * (r + 1) : ℕ) : ℝ) ≤ (2 : ℝ)^(2 * k) * (3 * R) := by
        push_cast
        exact mul_le_mul hchoose hrplus (by positivity) (by positivity)
      _ ≤ (2 : ℝ)^(54 * s + 2) * (R * (2 : ℝ)^((2 : ℝ))) := by
        apply mul_le_mul hkpow _ (by positivity) (by positivity)
        nlinarith
      _ = (2 : ℝ)^((54 * s + 2) + ((500 + 4 * (400 : ℝ) / 3) * s + 2)) := by
        dsimp [R]
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      _ ≤ (2 : ℝ)^(2000 * s) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hslack
      _ ≤ Fintype.card W := hhost
  have hthreshold : (k + k).choose k * (r + 1) ≤ (univ : Finset W).card := by
    exact_mod_cast hthresholdR
  rcases exists_monoPair H k k r univ hthreshold with h | h
  · rcases h with ⟨X, Y, _, _, hp, hX, hY⟩
    refine ⟨X, Y, Or.inl hp, ?_, ?_⟩
    · rw [hX]
      norm_num only [show (3 : ℝ)^3 = 27 by norm_num]
      exact Nat.le_ceil _
    · have hYreal : (r : ℝ) ≤ Y.card := by exact_mod_cast hY
      exact (Nat.le_ceil R).trans hYreal
  · rcases h with ⟨X, Y, _, _, hp, hX, hY⟩
    refine ⟨X, Y, Or.inr hp, ?_, ?_⟩
    · rw [hX]
      norm_num only [show (3 : ℝ)^3 = 27 by norm_num]
      exact Nat.le_ceil _
    · have hYreal : (r : ℝ) ≤ Y.card := by exact_mod_cast hY
      exact (Nat.le_ceil R).trans hYreal

end

/-! ### Upstream module `PairIterationScalars546.lean` -/

/-!
# Potential-function inequalities for the amplification schedule

Establishes the finite stopping lemma and the geometric potential drop for
reservoir sizes across amplification steps.
-/

/-- Any property that advances along a strictly increasing natural schedule
reaches a prescribed finite stopping parameter. -/
theorem exists_terminal_parameter (A : ℕ) (P : ℕ → Prop) (next : ℕ → ℕ)
    (hstart : P 3)
    (hnext : ∀ a, 3 ≤ a → a < next a)
    (hstep : ∀ a, 3 ≤ a → a < A → P a → P (next a)) :
    ∃ a, 3 ≤ a ∧ A ≤ a ∧ P a := by
  have hmain : ∀ d a, A - a = d → 3 ≤ a → P a →
      ∃ b, 3 ≤ b ∧ A ≤ b ∧ P b := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro a hd ha hp
      by_cases hAa : A ≤ a
      · exact ⟨a, ha, hAa, hp⟩
      · have haA : a < A := by omega
        have hab := hnext a ha
        have hb : 3 ≤ next a := by omega
        have hdiff : A - next a < d := by omega
        exact ih (A - next a) hdiff (next a) rfl hb (hstep a ha haA hp)
  exact hmain (A - 3) 3 rfl (by omega) hstart

/-- The remaining reciprocal budget pays for one amplification step.
The multiplicative loss is at most `2^(-L*s/a)`. -/
theorem reservoir_potential_drop (B L s a b : ℝ)
    (hL : 0 ≤ L) (hs : 0 ≤ s) (ha : 0 < a)
    (hstep : (4 / 3 : ℝ) * a ≤ b) :
    (2 : ℝ) ^ (B * s + 4 * L * s / b) ≤
      2 ^ (B * s + 4 * L * s / a) * 2 ^ (-L * s / a) := by
  have hden : (0 : ℝ) < (4 / 3 : ℝ) * a := mul_pos (by norm_num) ha
  have hinv : 1 / b ≤ (3 / 4 : ℝ) * (1 / a) := by
    calc
      1 / b ≤ 1 / ((4 / 3 : ℝ) * a) :=
        one_div_le_one_div_of_le hden hstep
      _ = (3 / 4 : ℝ) * (1 / a) := by field_simp
  have hmul := mul_le_mul_of_nonneg_left hinv
    (show 0 ≤ 4 * L * s from mul_nonneg (mul_nonneg (by norm_num) hL) hs)
  have hexp : B * s + 4 * L * s / b ≤
      (B * s + 4 * L * s / a) + (-L * s / a) := by
    simp only [div_eq_mul_inv] at hmul ⊢
    nlinarith
  calc
    (2 : ℝ) ^ (B * s + 4 * L * s / b) ≤
        2 ^ ((B * s + 4 * L * s / a) + (-L * s / a)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = _ := Real.rpow_add (by norm_num) _ _

/-- A reservoir satisfying the potential is large enough to apply a step
whose prerequisite is `2^(B*s/a)`, for parameters at least one. -/
theorem reservoir_threshold_of_potential (B L s a : ℝ)
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hs : 0 ≤ s) (ha : 1 ≤ a) :
    (2 : ℝ) ^ (B * s / a) ≤ 2 ^ (B * s + 4 * L * s / a) := by
  have hbase : B * s / a ≤ B * s := div_le_self (mul_nonneg hB hs) ha
  have hrest : 0 ≤ 4 * L * s / a := by positivity
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

theorem reservoir_initial_potential (B L s : ℝ) :
    (2 : ℝ) ^ ((B + 4 * L / 3) * s) = 2 ^ (B * s + 4 * L * s / 3) := by
  congr 1
  ring

/-! ### Upstream module `PairIteration546.lean` -/

/-!
# Finite reservoir-budget iteration

Iterates a single-step amplification map along the geometric schedule
$a \mapsto \operatorname{next}(a)$ while tracking the clique growth and
reservoir potential drop until the terminal scale $A$ is reached.
-/

theorem amplification_iteration {State : Type*}
    (valid : State → Prop) (clique reservoir : State → ℝ)
    (A : ℕ) (B L s : ℝ) (next : ℕ → ℕ)
    (hA : 3 ≤ A) (hB : 0 ≤ B) (hL : 0 ≤ L) (hs : 0 ≤ s)
    (hnext : ∀ a, 3 ≤ a → a < next a)
    (hgrowth : ∀ a, 3 ≤ a → (4 / 3 : ℝ) * a ≤ next a)
    (hcube : ∀ a, 3 ≤ a → (next a : ℝ) ^ 3 ≤ (2 : ℝ) ^ (2 * a))
    (initial : State) (hinitial : valid initial)
    (hinitial_clique : (3 : ℝ) ^ 3 * s ≤ clique initial)
    (hinitial_reservoir : (2 : ℝ) ^ ((B + 4 * L / 3) * s) ≤ reservoir initial)
    (hamp : ∀ (a : ℕ) (σ : State), 3 ≤ a → a ≤ A → valid σ →
      (a : ℝ) ^ 3 * s ≤ clique σ →
      (2 : ℝ) ^ (B * s / a) ≤ reservoir σ →
      ∃ τ, valid τ ∧ (2 : ℝ) ^ (2 * a) * s ≤ clique τ ∧
        reservoir σ * (2 : ℝ) ^ (-L * s / a) ≤ reservoir τ) :
    ∃ τ, valid τ ∧ (2 : ℝ) ^ (2 * A) * s ≤ clique τ := by
  let P : ℕ → Prop := fun a => ∃ σ, valid σ ∧
    (a : ℝ) ^ 3 * s ≤ clique σ ∧
    (2 : ℝ) ^ (B * s + 4 * L * s / a) ≤ reservoir σ
  have hstart : P 3 := by
    refine ⟨initial, hinitial, hinitial_clique, ?_⟩
    norm_num only [Nat.cast_ofNat]
    rw [← reservoir_initial_potential B L s]
    exact hinitial_reservoir
  have hstep : ∀ a, 3 ≤ a → a < A → P a → P (next a) := by
    intro a ha haA hp
    rcases hp with ⟨σ, hv, hc, hr⟩
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    have ha0 : (0 : ℝ) < a := by linarith
    have hready : (2 : ℝ) ^ (B * s / a) ≤ reservoir σ :=
      (reservoir_threshold_of_potential B L s (a : ℝ) hB hL hs ha1).trans hr
    obtain ⟨τ, hτ, hτc, hτr⟩ := hamp a σ ha haA.le hv hc hready
    refine ⟨τ, hτ, (mul_le_mul_of_nonneg_right (hcube a ha) hs).trans hτc, ?_⟩
    calc
      (2 : ℝ) ^ (B * s + 4 * L * s / next a) ≤
          2 ^ (B * s + 4 * L * s / a) * 2 ^ (-L * s / a) :=
        reservoir_potential_drop B L s (a : ℝ) (next a : ℝ) hL hs ha0 (hgrowth a ha)
      _ ≤ reservoir σ * (2 : ℝ) ^ (-L * s / a) :=
        mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg (by norm_num) _)
      _ ≤ reservoir τ := hτr
  obtain ⟨a, ha, hAa, σ, hv, hc, hr⟩ := exists_terminal_parameter A P next hstart hnext hstep
  have hcast : (A : ℝ) ≤ a := by exact_mod_cast hAa
  have hcubeA : (A : ℝ) ^ 3 ≤ (a : ℝ) ^ 3 := by
    gcongr
  have hcliqueA : (A : ℝ) ^ 3 * s ≤ clique σ :=
    (mul_le_mul_of_nonneg_right hcubeA hs).trans hc
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast (show 1 ≤ A by omega)
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hrest : 0 ≤ 4 * L * s / a := by positivity
  have hexp : B * s / A ≤ B * s + 4 * L * s / a :=
    (div_le_self (mul_nonneg hB hs) hA1).trans (by linarith)
  have hreadyA : (2 : ℝ) ^ (B * s / A) ≤ reservoir σ :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans hr
  obtain ⟨τ, hτ, hτc, _⟩ := hamp A σ hA le_rfl hv hcliqueA hreadyA
  exact ⟨τ, hτ, hτc⟩

/-! ### Upstream module `PairRamsey546.lean` -/

/-!
# Finite Ramsey witness bridge and small-edge baseline

Connects `GraphRamseyWitness` to `SimpleGraph.graphRamsey` and
`SimpleGraph.diagonalGraphRamsey`, proves the Erdős–Szekeres bound
$R(G) \le 2^{2|V|} \le 2^{4m}$ when $G$ has no isolated vertices, and
establishes $R(G) \le 2^{240\sqrt{m}}$ for all $m \le 3600$.
-/

section

open _root_.SimpleGraph _root_.Finset

theorem graphRamseyWitness_choose {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    GraphRamseyWitness G H ((Fintype.card V + Fintype.card W).choose (Fintype.card V)) := by
  classical
  intro C
  rcases exists_monoPair C (Fintype.card V) (Fintype.card W) 0 univ (by simp) with hG | hH
  · rcases hG with ⟨X, Y, _, _, hp, hX, _⟩
    exact Or.inl (isContained_of_clique G C X hp.2.1 (by omega))
  · rcases hH with ⟨X, Y, _, _, hp, hX, _⟩
    exact Or.inr (isContained_of_clique H Cᶜ X hp.2.1 (by omega))

theorem graphRamsey_le_choose {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    SimpleGraph.graphRamsey G H ≤ (Fintype.card V + Fintype.card W).choose (Fintype.card V) :=
  graphRamsey_le_of_witness (graphRamseyWitness_choose G H)

theorem graphRamsey_le_two_pow {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    SimpleGraph.graphRamsey G H ≤ 2 ^ (Fintype.card V + Fintype.card W) :=
  (graphRamsey_le_choose G H).trans (Nat.choose_le_two_pow _ _)

theorem diagonalGraphRamsey_le_two_pow {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    SimpleGraph.diagonalGraphRamsey G ≤ 2 ^ (2 * Fintype.card V) := by
  simpa [SimpleGraph.diagonalGraphRamsey, two_mul] using graphRamsey_le_two_pow G G

theorem diagonalGraphRamsey_le_two_pow_edges {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hno : ∀ v, 0 < G.degree v) :
    SimpleGraph.diagonalGraphRamsey G ≤ 2 ^ (4 * G.edgeSet.ncard) := by
  have hcard := card_vertices_le_twice_edges G (fun v => (G.degree_pos v).mp (hno v))
  have he : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  rw [he] at hcard
  exact (diagonalGraphRamsey_le_two_pow G).trans
    (Nat.pow_le_pow_right (by decide) (by omega))

/-- The elementary Ramsey bound closes the finite small-edge branch of
Sudakov's argument. It includes `m = 0` with the same statement. -/
theorem sparse_bound_small_edges {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ)
    (hno : ∀ v, 0 < G.degree v) (hedges : G.edgeSet.ncard = m)
    (hm : m ≤ 3600) :
    (SimpleGraph.diagonalGraphRamsey G : ℝ) ≤ 2 ^ ((240 : ℝ) * Real.sqrt m) := by
  have hnat := diagonalGraphRamsey_le_two_pow_edges G hno
  rw [hedges] at hnat
  have hs0 := Real.sqrt_nonneg (m : ℝ)
  have hsq := Real.sq_sqrt (Nat.cast_nonneg m)
  have hmreal : (m : ℝ) ≤ 3600 := by exact_mod_cast hm
  have hs60 : Real.sqrt (m : ℝ) ≤ 60 := by nlinarith
  have hprod : 0 ≤ Real.sqrt (m : ℝ) * (60 - Real.sqrt (m : ℝ)) :=
    mul_nonneg hs0 (by linarith)
  calc
    (SimpleGraph.diagonalGraphRamsey G : ℝ) ≤ (2 : ℝ) ^ (4 * m) := by
      exact_mod_cast hnat
    _ = (2 : ℝ) ^ ((4 * m : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ 2 ^ ((240 : ℝ) * Real.sqrt m) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; nlinarith)

end

/-! ### Upstream module `Sudakov546.lean` -/

/-!
# Assembly of Sudakov's sparse graph Ramsey theorem

Combines the initial monochromatic pair (`initial_pair_for_sparse_ramsey`),
the quantitative amplification step (`quantitative_monoPair_amplification`),
the finite potential iteration (`amplification_iteration`), and the small-edge
Erdős–Szekeres bound (`sparse_bound_small_edges`) to prove
`sparse_graph_ramsey_witness`, `sudakov_sparse_bound`, and `erdos_546`.
-/

theorem sparse_graph_ramsey_witness {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (hm : 64 ≤ m)
    (hedges : G.edgeSet.ncard = m) (hvertices : Fintype.card V ≤ 2 * m) :
    GraphRamseyWitness G G (Nat.ceil ((2 : ℝ)^(2000 * Real.sqrt m))) := by
  classical
  intro H
  by_contra hnot
  have hfree : ¬ G.IsContained H := fun hc => hnot (Or.inl hc)
  have hfree_compl : ¬ G.IsContained Hᶜ := fun hc => hnot (Or.inr hc)
  let W := Fin (Nat.ceil ((2 : ℝ)^(2000 * Real.sqrt m)))
  let State := Finset W × Finset W
  let valid : State → Prop := fun σ => MonoPair H σ.1 σ.2 ∨ MonoPair Hᶜ σ.1 σ.2
  let clique : State → ℝ := fun σ => σ.1.card
  let reservoir : State → ℝ := fun σ => σ.2.card
  let A := finalAmplificationParameter546 m
  have hA : 3 ≤ A := finalAmplificationParameter546_ge_three m hm
  have hhost : (2 : ℝ)^(2000 * Real.sqrt m) ≤ Fintype.card W := by
    simpa [W] using Nat.le_ceil ((2 : ℝ)^(2000 * Real.sqrt m))
  obtain ⟨X, Y, hmono, hclique, hreservoir⟩ := initial_pair_for_sparse_ramsey H m hm hhost
  have hnext : ∀ a, 3 ≤ a → a < nextAmplificationParameter546 a := by
    intro a ha
    dsimp [nextAmplificationParameter546]
    omega
  have hcube : ∀ a, 3 ≤ a →
      (nextAmplificationParameter546 a : ℝ)^3 ≤ (2 : ℝ)^(2 * a) := by
    intro a ha
    exact_mod_cast nat_rounded_amplification_growth a ha
  have hamp : ∀ (a : ℕ) (σ : State), 3 ≤ a → a ≤ A → valid σ →
      (a : ℝ)^3 * Real.sqrt m ≤ clique σ →
      (2 : ℝ)^(500 * Real.sqrt m / a) ≤ reservoir σ →
      ∃ τ, valid τ ∧ (2 : ℝ)^(2 * a) * Real.sqrt m ≤ clique τ ∧
        reservoir σ * (2 : ℝ)^(-400 * Real.sqrt m / a) ≤ reservoir τ := by
    intro a σ ha haA hv hc hr
    rcases hv with hv | hv
    · obtain ⟨P, Q, _, _, hPQ, hPc, hQr⟩ := quantitative_monoPair_amplification
        G H m a hm hedges hvertices ha haA hv hfree hc hr
      exact ⟨(P, Q), hPQ, hPc, hQr⟩
    · obtain ⟨P, Q, _, _, hPQ, hPc, hQr⟩ := quantitative_monoPair_amplification
        G Hᶜ m a hm hedges hvertices ha haA hv hfree_compl hc hr
      refine ⟨(P, Q), ?_, hPc, hQr⟩
      rcases hPQ with hPQ | hPQ
      · exact Or.inr hPQ
      · exact Or.inl (by simpa using hPQ)
  obtain ⟨τ, hτ, hτc⟩ := amplification_iteration valid clique reservoir A 500 400
    (Real.sqrt m) nextAmplificationParameter546 hA (by norm_num) (by norm_num)
    (Real.sqrt_nonneg _) hnext (fun a _ => nextAmplificationParameter546_ge a)
    hcube (X, Y) hmono hclique hreservoir hamp
  have hcardR : (Fintype.card V : ℝ) ≤ τ.1.card := by
    calc
      (Fintype.card V : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hvertices
      _ ≤ (2 : ℝ)^(2 * A) * Real.sqrt m := finalAmplificationParameter546_clique_size m hm
      _ ≤ τ.1.card := hτc
  have hcard : Fintype.card V ≤ τ.1.card := by exact_mod_cast hcardR
  rcases hτ with hτ | hτ
  · exact hfree (isContained_of_clique G H τ.1 hτ.2.1 hcard)
  · exact hfree_compl (isContained_of_clique G Hᶜ τ.1 hτ.2.1 hcard)

theorem sudakov_sparse_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ)
    (hno : ∀ v, 0 < G.degree v) (hedges : G.edgeSet.ncard = m) :
    (SimpleGraph.diagonalGraphRamsey G : ℝ) ≤ (2 : ℝ)^(4000 * Real.sqrt m) := by
  classical
  by_cases hsmall : m ≤ 3600
  · exact (sparse_bound_small_edges G m hno hedges hsmall).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        nlinarith [Real.sqrt_nonneg (m : ℝ)]))
  have hm : 64 ≤ m := by omega
  have hvertices := card_vertices_le_twice_edges G (fun v => (G.degree_pos v).mp (hno v))
  have he : G.edgeFinset.card = m := by
    rw [← hedges, ← G.coe_edgeFinset, Set.ncard_coe_finset]
  rw [he] at hvertices
  have hnat := diagonalGraphRamsey_le_of_witness
    (sparse_graph_ramsey_witness G m hm hedges hvertices)
  let s : ℝ := Real.sqrt m
  let P : ℝ := (2 : ℝ)^(2000 * s)
  have hs : (1 : ℝ) ≤ s := by
    apply Real.le_sqrt_of_sq_le
    norm_num
    exact_mod_cast (show 1 ≤ m by omega)
  have hP1 : 1 ≤ P := by
    calc
      (1 : ℝ) = (2 : ℝ)^((0 : ℝ)) := by simp
      _ ≤ P := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by positivity)
  have hceil : (Nat.ceil P : ℝ) < P + 1 := Nat.ceil_lt_add_one (by linarith)
  calc
    (SimpleGraph.diagonalGraphRamsey G : ℝ) ≤ Nat.ceil P := by exact_mod_cast hnat
    _ ≤ 2 * P := by linarith
    _ = (2 : ℝ)^(2000 * s + 1) := by
      rw [Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
      ring
    _ ≤ (2 : ℝ)^(4000 * s) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- The original uniform quantifiers; `True` is the expansion of `answer(True)`.
The definitions in RamseyBasics546 retain the upstream attribution. -/
theorem erdos_546 :
    ∃ C > (0 : ℝ), ∀ (m : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, 0 < G.degree v) → G.edgeSet.ncard = m →
      (SimpleGraph.diagonalGraphRamsey G : ℝ) ≤ 2 ^ (C * Real.sqrt m) := by
  refine ⟨4000, by norm_num, ?_⟩
  intro m V _ G _ hno hedges
  exact sudakov_sparse_bound G m hno hedges

#print axioms erdos_546
-- 'Erdos546.erdos_546' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos546
