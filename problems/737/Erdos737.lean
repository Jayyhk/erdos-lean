import Mathlib

namespace Erdos737

/-
# Erdős Problem 737

Let $G$ be a graph with chromatic number $\aleph_1$. Must there exist an edge $e$ such that, for all
large $n$, $G$ contains a cycle of length $n$ containing $e$?

The answer is **yes**, by Thomassen: `erdos_737` shows that every graph with chromatic number
$\aleph_1$ has an edge lying on a cycle of every sufficiently large length.

Formalised in `plby/lean-proofs` (`src/latest/ErdosProblems/Erdos737.lean`), with Codex and GPT-5.6
Sol as formal authors; the 2 modules forming its import closure are flattened here in dependency
order, with the upstream trust-base print lines and trailing `alias` removed. No mathematical
content is changed.
-/
universe u

/-! ### Upstream module `ErdosProblems/Erdos594.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/- Original license: Apache 2.0. Note: This file has been modified. -/
/-
This is a Lean formalization of a solution to Erdős Problem 594.
https://www.erdosproblems.com/forum/thread/594

Informal authors:
- Paul Erdős
- András Hajnal
- Saharon Shelah

Statement authors:
- Formal Conjectures authors

Formal authors:
- Codex
- GPT-5.6 Sol

URLs:
- https://github.com/plby/lean-proofs/blob/main/ErdosProblems/Erdos594.md
- https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/594.lean
-/
/-
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

/-!
# Erdős Problem 594

Every graph with no countable proper coloring contains all sufficiently large
odd cycles.  The mathematical proof and the correspondence between its lemmas
and this development are in `tex/594.tex`.
-/

open _root_.Function _root_.Set _root_.SimpleGraph
open scoped Ordinal

namespace Erdos594

noncomputable section

attribute [local instance] Classical.propDecidable

variable {V : Type u}

/-- A graph is uncountably chromatic when it has no coloring by natural numbers. -/
def IsUncountablyChromatic (G : SimpleGraph V) : Prop :=
  IsEmpty (G.Coloring ℕ)

lemma isUncountablyChromatic_iff_not_nonempty {G : SimpleGraph V} :
    IsUncountablyChromatic G ↔ ¬ Nonempty (G.Coloring ℕ) := by
  simp [IsUncountablyChromatic]

/-! ## Combining countable colorings -/

/-- Color a graph by choosing a countable coloring on every connected component. -/
noncomputable def coloringOfConnectedComponents (G : SimpleGraph V)
    (C : (c : G.ConnectedComponent) → c.toSimpleGraph.Coloring ℕ) :
    G.Coloring ℕ :=
  G.homOfConnectedComponents C

/-- If every connected component is countably colorable, so is the whole graph. -/
lemma nonempty_coloring_of_components (G : SimpleGraph V)
    (h : ∀ c : G.ConnectedComponent, Nonempty (c.toSimpleGraph.Coloring ℕ)) :
    Nonempty (G.Coloring ℕ) := by
  classical
  exact ⟨coloringOfConnectedComponents G (fun c ↦ Classical.choice (h c))⟩

/-- An uncountably chromatic graph has an uncountably chromatic connected component. -/
lemma exists_uncountably_chromatic_component {G : SimpleGraph V}
    (hG : IsUncountablyChromatic G) :
    ∃ c : G.ConnectedComponent, IsUncountablyChromatic c.toSimpleGraph := by
  rw [isUncountablyChromatic_iff_not_nonempty] at hG
  simp_rw [isUncountablyChromatic_iff_not_nonempty]
  by_contra! h
  exact hG (nonempty_coloring_of_components G h)

/-- A finite edge-union of countably colorable graphs is countably colorable. -/
lemma nonempty_coloring_of_le_iSup {n : ℕ} {G : SimpleGraph V}
    (H : Fin n → SimpleGraph V) (hle : G ≤ ⨆ i, H i)
    (hH : ∀ i, Nonempty ((H i).Coloring ℕ)) :
    Nonempty (G.Coloring ℕ) := by
  classical
  let C : (i : Fin n) → (H i).Coloring ℕ := fun i ↦ Classical.choice (hH i)
  let color : V → ℕ := fun v ↦ Encodable.encode (fun i ↦ C i v)
  refine ⟨SimpleGraph.Coloring.mk color ?_⟩
  intro v w hvw heq
  have hfun : (fun i ↦ C i v) = fun i ↦ C i w :=
    Encodable.encode_injective heq
  have hi : ∃ i, (H i).Adj v w := by
    simpa only [iSup_adj] using hle hvw
  obtain ⟨i, hi⟩ := hi
  exact (C i).valid hi (congrFun hfun i)

/-- In a finite edge decomposition of an uncountably chromatic graph, one
summand is uncountably chromatic. -/
lemma exists_uncountably_chromatic_of_le_iSup {n : ℕ} {G : SimpleGraph V}
    (H : Fin n → SimpleGraph V) (hle : G ≤ ⨆ i, H i)
    (hG : IsUncountablyChromatic G) :
    ∃ i, IsUncountablyChromatic (H i) := by
  rw [isUncountablyChromatic_iff_not_nonempty] at hG
  simp_rw [isUncountablyChromatic_iff_not_nonempty]
  by_contra! h
  exact hG (nonempty_coloring_of_le_iSup H hle h)

/-! ## Breadth-first layers -/

/-- Vertices at graph distance `i` from a root.  This is used only in a
connected graph, so the junk value of `SimpleGraph.dist` off the root component
does not arise. -/
def layer (G : SimpleGraph V) (root : V) (i : ℕ) : Set V :=
  {v | G.dist root v = i}

@[simp]
lemma mem_layer {G : SimpleGraph V} {root v : V} {i : ℕ} :
    v ∈ layer G root i ↔ G.dist root v = i :=
  Iff.rfl

/-- Countable colorings of all distance layers combine to color a connected graph. -/
lemma nonempty_coloring_of_layers {G : SimpleGraph V} (_hconn : G.Connected) (root : V)
    (h : ∀ i : ℕ, Nonempty ((G.induce (layer G root i)).Coloring ℕ)) :
    Nonempty (G.Coloring ℕ) := by
  classical
  let C : (i : ℕ) → (G.induce (layer G root i)).Coloring ℕ :=
    fun i ↦ Classical.choice (h i)
  let D : ℕ → V → ℕ := fun i v ↦
    if hv : v ∈ layer G root i then C i ⟨v, hv⟩ else 0
  let color : V → ℕ := fun v ↦
    Nat.pairEquiv (G.dist root v, D (G.dist root v) v)
  refine ⟨SimpleGraph.Coloring.mk color ?_⟩
  intro v w hvw heq
  have hp := Nat.pairEquiv.injective heq
  have hdist : G.dist root v = G.dist root w := congrArg Prod.fst hp
  have hcolor : D (G.dist root v) v = D (G.dist root w) w := congrArg Prod.snd hp
  have hv : v ∈ layer G root (G.dist root w) := hdist
  have hw : w ∈ layer G root (G.dist root w) := rfl
  have hadj : (G.induce (layer G root (G.dist root w))).Adj
      ⟨v, hv⟩ ⟨w, hw⟩ := hvw
  exact (C (G.dist root w)).valid hadj (by simpa [D, layer, hdist, hv, hw] using hcolor)

/-- Some breadth-first layer of a connected uncountably chromatic graph is
uncountably chromatic. -/
lemma exists_uncountably_chromatic_layer {G : SimpleGraph V}
    (hconn : G.Connected) (hG : IsUncountablyChromatic G) (root : V) :
    ∃ i : ℕ, IsUncountablyChromatic (G.induce (layer G root i)) := by
  rw [isUncountablyChromatic_iff_not_nonempty] at hG
  simp_rw [isUncountablyChromatic_iff_not_nonempty]
  by_contra! h
  exact hG (nonempty_coloring_of_layers hconn root h)

/-! ## Two geodesics and their last common vertex -/

/-- On a path, a vertex lying strictly after `w` has a strictly longer
initial segment than `w`.  Expressing "after" by membership in `dropUntil`
avoids choosing numerical positions in later arguments. -/
lemma length_takeUntil_lt_of_mem_dropUntil {G : SimpleGraph V} {a b w x : V}
    (p : G.Walk a b) (hp : p.IsPath) (hw : w ∈ p.support)
    (hx : x ∈ (p.dropUntil w hw).support) (xw : x ≠ w) :
    (p.takeUntil w hw).length <
      (p.takeUntil x (p.support_dropUntil_subset_support hw hx)).length := by
  classical
  let pw := p.takeUntil w hw
  let pr := p.dropUntil w hw
  obtain ⟨n, hxn, hnle⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  change n ≤ pr.length at hnle
  have hnpos : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro hn
    subst n
    exact xw (by simpa [pr] using hxn.symm)
  have hlen : pw.length + pr.length = p.length := by
    simpa only [Walk.length_append] using congrArg Walk.length (p.take_spec hw)
  have hposle : pw.length + n ≤ p.length := by omega
  have hget : p.getVert (pw.length + n) = x := by
    conv_lhs => rw [← p.take_spec hw]
    rw [Walk.getVert_append]
    simpa [pw, pr, hnpos.ne'] using hxn
  have hend : p.getVert
      (p.takeUntil x (p.support_dropUntil_subset_support hw hx)).length = x :=
    p.getVert_length_takeUntil _
  have heq : pw.length + n =
      (p.takeUntil x (p.support_dropUntil_subset_support hw hx)).length :=
    hp.getVert_injOn hposle (p.length_takeUntil_le_length _) (hget.trans hend.symm)
  change pw.length < (p.takeUntil x (p.support_dropUntil_subset_support hw hx)).length
  omega

/-- Every initial segment of a geodesic from `root` is again geodesic. -/
lemma length_takeUntil_eq_dist_of_geodesic {G : SimpleGraph V} {root u x : V}
    (p : G.Walk root u) (hp : p.length = G.dist root u) (hx : x ∈ p.support) :
    (p.takeUntil x hx).length = G.dist root x :=
  length_eq_dist_of_subwalk hp (p.isSubwalk_takeUntil hx)

/-- Distinct vertices in one breadth-first layer are joined through earlier
layers by a simple path of positive even length, bounded by twice the layer
index. -/
lemma exists_even_detour {G : SimpleGraph V} (hconn : G.Connected)
    {root u v : V} {i : ℕ} (hu : G.dist root u = i) (hv : G.dist root v = i)
    (huv : u ≠ v) :
    ∃ m < i, ∃ q : G.Walk u v,
      q.IsPath ∧ q.length = 2 * (m + 1) ∧
        ∀ x ∈ q.support, x ≠ u → x ≠ v → G.dist root x < i := by
  classical
  obtain ⟨p, hp_path, hp_len⟩ := hconn.exists_path_of_dist root u
  obtain ⟨r, hr_path, hr_len⟩ := hconn.exists_path_of_dist root v
  let common : Finset V := p.support.toFinset ∩ r.support.toFinset
  have hcommon : common.Nonempty := by
    refine ⟨root, ?_⟩
    simp [common, p.start_mem_support, r.start_mem_support]
  obtain ⟨w, hw_common, hw_max⟩ :=
    common.exists_max_image (G.dist root) hcommon
  have hwp : w ∈ p.support := by
    exact (by simpa [common] using hw_common : w ∈ p.support ∧ w ∈ r.support).1
  have hwr : w ∈ r.support := by
    exact (by simpa [common] using hw_common : w ∈ p.support ∧ w ∈ r.support).2
  have hp_take : (p.takeUntil w hwp).length = G.dist root w :=
    length_takeUntil_eq_dist_of_geodesic p hp_len hwp
  have hr_take : (r.takeUntil w hwr).length = G.dist root w :=
    length_takeUntil_eq_dist_of_geodesic r hr_len hwr
  have hdist_le : G.dist root w ≤ i := by
    have := p.length_takeUntil_le_length hwp
    omega
  have hdist_lt : G.dist root w < i := by
    refine lt_of_le_of_ne hdist_le ?_
    intro heq
    have hwu : w = u := by
      rw [← p.getVert_length_takeUntil hwp, hp_take, heq, ← hu, ← hp_len,
        p.getVert_length]
    have hwv : w = v := by
      rw [← r.getVert_length_takeUntil hwr, hr_take, heq, ← hv, ← hr_len,
        r.getVert_length]
    exact huv (hwu.symm.trans hwv)
  let pu : G.Walk u w := (p.dropUntil w hwp).reverse
  let rv : G.Walk w v := r.dropUntil w hwr
  have hpu_path : pu.IsPath := (hp_path.dropUntil hwp).reverse
  have hrv_path : rv.IsPath := hr_path.dropUntil hwr
  have hdisj : pu.support.Disjoint rv.support.tail := by
    intro x hxpu hxrv
    have hxpd : x ∈ (p.dropUntil w hwp).support := by
      simpa [pu, Walk.support_reverse] using hxpu
    have hxrd : x ∈ (r.dropUntil w hwr).support := List.mem_of_mem_tail hxrv
    have hwnot : w ∉ rv.support.tail := by
      have hn := hrv_path.support_nodup
      rw [← rv.cons_tail_support] at hn
      exact hn.notMem
    have hxw : x ≠ w := fun h ↦ by subst x; exact hwnot hxrv
    have hxp : x ∈ p.support := p.support_dropUntil_subset_support hwp hxpd
    have hxr : x ∈ r.support := r.support_dropUntil_subset_support hwr hxrd
    have hxcommon : x ∈ common := by simpa [common] using And.intro hxp hxr
    have hle := hw_max x hxcommon
    have hlt := length_takeUntil_lt_of_mem_dropUntil p hp_path hwp hxpd hxw
    have hxp_take := length_takeUntil_eq_dist_of_geodesic p hp_len hxp
    omega
  let q : G.Walk u v := pu.append rv
  have hq_path : q.IsPath := by
    change (pu.append rv).IsPath
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append']
    exact ⟨hpu_path.support_nodup, hrv_path.support_nodup.tail, hdisj⟩
  have hp_drop : (p.dropUntil w hwp).length = i - G.dist root w := by
    have hsplit : (p.takeUntil w hwp).length + (p.dropUntil w hwp).length = p.length := by
      simpa only [Walk.length_append] using congrArg Walk.length (p.take_spec hwp)
    omega
  have hr_drop : (r.dropUntil w hwr).length = i - G.dist root w := by
    have hsplit : (r.takeUntil w hwr).length + (r.dropUntil w hwr).length = r.length := by
      simpa only [Walk.length_append] using congrArg Walk.length (r.take_spec hwr)
    omega
  let m := i - G.dist root w - 1
  have hm : m < i := by omega
  refine ⟨m, hm, q, hq_path, ?_, ?_⟩
  · simp only [q, Walk.length_append, pu, rv, Walk.length_reverse]
    omega
  · intro x hxq hxu hxv
    change x ∈ (pu.append rv).support at hxq
    rw [Walk.mem_support_append_iff] at hxq
    rcases hxq with hxpu | hxrv
    · have hxpd : x ∈ (p.dropUntil w hwp).support := by
        simpa [pu, Walk.support_reverse] using hxpu
      have hxp : x ∈ p.support := p.support_dropUntil_subset_support hwp hxpd
      have htake := length_takeUntil_eq_dist_of_geodesic p hp_len hxp
      have hlt := p.length_takeUntil_lt_length hxp hxu
      omega
    · have hxr : x ∈ r.support :=
        r.support_dropUntil_subset_support hwr hxrv
      have htake := length_takeUntil_eq_dist_of_geodesic r hr_len hxr
      have hlt := r.length_takeUntil_lt_length hxr hxv
      omega

/-! ## The finite edge decomposition of a layer -/

/-- There is an even `u`--`v` path of the prescribed length whose internal
vertices lie strictly below layer `i`. -/
def HasEvenDetour (G : SimpleGraph V) (root : V) (i m : ℕ) (u v : V) : Prop :=
  ∃ q : G.Walk u v,
    q.IsPath ∧ q.length = 2 * (m + 1) ∧
      ∀ x ∈ q.support, x ≠ u → x ≠ v → G.dist root x < i

/-- The `m`-th auxiliary graph in the Erdős--Hajnal--Shelah decomposition of
one breadth-first layer. -/
def detourGraph (G : SimpleGraph V) (root : V) (i m : ℕ) :
    SimpleGraph (layer G root i) where
  Adj u v := G.Adj u.1 v.1 ∧ HasEvenDetour G root i m u.1 v.1
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨huv, q, hq, hlen, hinterior⟩
    refine ⟨huv.symm, q.reverse, hq.reverse, by simpa, ?_⟩
    intro x hx hxv hxu
    exact hinterior x (by simpa [Walk.support_reverse] using hx) hxu hxv⟩
  loopless := ⟨fun v h ↦ G.loopless.irrefl v.1 h.1⟩

/-- Every edge inside layer `i` belongs to one of the `i` detour graphs. -/
lemma induce_layer_le_iSup_detourGraph {G : SimpleGraph V} (hconn : G.Connected)
    (root : V) (i : ℕ) :
    G.induce (layer G root i) ≤ ⨆ m : Fin i, detourGraph G root i m := by
  intro u v huv
  have huv_val : (u : V) ≠ (v : V) := fun h ↦ huv.ne (Subtype.ext h)
  obtain ⟨m, hm, q, hq, hlen, hinterior⟩ :=
    exists_even_detour hconn u.property v.property huv_val
  rw [iSup_adj]
  refine ⟨⟨m, hm⟩, ?_⟩
  change G.Adj u.1 v.1 ∧ HasEvenDetour G root i m u.1 v.1
  exact ⟨huv, q, hq, hlen, hinterior⟩

/-- An uncountably chromatic layer has an uncountably chromatic detour class. -/
lemma exists_uncountably_chromatic_detourGraph {G : SimpleGraph V}
    (hconn : G.Connected) (root : V) (i : ℕ)
    (hi : IsUncountablyChromatic (G.induce (layer G root i))) :
    ∃ m : Fin i, IsUncountablyChromatic (detourGraph G root i m) :=
  exists_uncountably_chromatic_of_le_iSup
    (fun m : Fin i ↦ detourGraph G root i m)
    (induce_layer_le_iSup_detourGraph hconn root i) hi

/-! ## Replacing one edge of an even cycle -/

/-- The forgetful homomorphism from a detour graph to the original graph. -/
def detourGraphHom (G : SimpleGraph V) (root : V) (i m : ℕ) :
    detourGraph G root i m →g G where
  toFun v := v.1
  map_rel' h := h.1

/-- Replacing the first edge of a `2j`-cycle in the `m`-th detour graph by
its associated path produces a simple odd cycle of length `2 (m+j) + 1` in
the original graph. -/
lemma exists_odd_cycle_of_detour_cycle {G : SimpleGraph V} {root : V} {i m j : ℕ}
    {z : layer G root i} (c : (detourGraph G root i m).Walk z z)
    (hc : c.IsCycle) (hlen : c.length = 2 * j) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 2 * (m + j) + 1 := by
  cases c with
  | nil => simp [Walk.isCycle_def] at hc
  | cons hadj p =>
      have hp : p.IsPath := (Walk.cons_isCycle_iff p hadj).mp hc |>.1
      have hp_len : p.length + 1 = 2 * j := by
        rw [← Walk.length_cons hadj p]
        exact hlen
      rcases hadj with ⟨hadjG, q, hq, hq_len, hq_interior⟩
      let f := detourGraphHom G root i m
      let pG := p.map f
      have hpG : pG.IsPath := hp.map Subtype.val_injective
      have hdisj : q.support.tail.Disjoint pG.support.tail := by
        rw [List.disjoint_left]
        intro x hxq hxp
        have hxq' : x ∈ q.support := List.mem_of_mem_tail hxq
        have hxu : x ≠ (z : V) := by
          have hn : ((z : V) :: q.support.tail).Nodup := by
            simpa only [q.cons_tail_support] using hq.support_nodup
          exact fun h ↦ (List.nodup_cons.mp hn).1 (h ▸ hxq)
        have hlt := hq_interior x hxq' hxu (by
          intro hx
          subst x
          have hn := hpG.support_nodup
          rw [← pG.cons_tail_support] at hn
          exact (List.nodup_cons.mp hn).1 hxp)
        rw [Walk.support_map] at hxp
        obtain ⟨y, hyp, hyx⟩ := List.mem_map.mp (List.mem_of_mem_tail hxp)
        have hy_layer : G.dist root (y : V) = i := y.property
        simp only [f, detourGraphHom] at hyx
        subst x
        change G.dist root (y : V) < i at hlt
        omega
      refine ⟨z, q.append pG, ?_, ?_⟩
      · exact hq.isCycle_append hpG hdisj (Or.inl (by omega))
      · have hlength : q.length + p.length = 2 * (m + j) + 1 := by omega
        calc
          (q.append pG).length = q.length + pG.length := Walk.length_append q pG
          _ = 2 * (m + j) + 1 := by simpa [pG] using hlength

/-! ## The Erdős--Hajnal finite-bipartite theorem -/

/-- A concrete copy of `K_(n,n)`: the two maps are automatically disjoint,
since a common value would create a loop. -/
def ContainsCompleteBipartite (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ l r : Fin n ↪ V, ∀ a b, G.Adj (l a) (r b)

/-- Common neighbors of the range of a finite embedding. -/
def commonNeighbors (G : SimpleGraph V) {n : ℕ} (f : Fin n ↪ V) : Set V :=
  {v | ∀ a, G.Adj (f a) v}

lemma commonNeighbors_finite_of_no_completeBipartite {G : SimpleGraph V} {n : ℕ}
    (hfree : ¬ ContainsCompleteBipartite G n) (f : Fin n ↪ V) :
    (commonNeighbors G f).Finite := by
  rw [← Set.finite_coe_iff]
  by_contra hinf
  let _ : Infinite (commonNeighbors G f) := not_finite_iff_infinite.mp hinf
  let g₀ : Fin n ↪ commonNeighbors G f :=
    Fin.valEmbedding.trans (Infinite.natEmbedding (commonNeighbors G f))
  let g : Fin n ↪ V := g₀.trans (Function.Embedding.subtype _)
  apply hfree
  refine ⟨f, g, fun a b ↦ ?_⟩
  exact (g₀ b).property a

/-- One finitary closure step: adjoin the common neighbors of every embedded
`n`-set already contained in `A`. -/
def commonStep (G : SimpleGraph V) (n : ℕ) (A : Set V) : Set V :=
  A ∪ ⋃ f : Fin n ↪ A, commonNeighbors G (f.trans (Function.Embedding.subtype _))

lemma subset_commonStep (G : SimpleGraph V) (n : ℕ) (A : Set V) :
    A ⊆ commonStep G n A :=
  subset_union_left

lemma commonStep_mono (G : SimpleGraph V) (n : ℕ) : Monotone (commonStep G n) := by
  intro A B hAB x hx
  rcases hx with hx | hx
  · exact Or.inl (hAB hx)
  · right
    simp only [mem_iUnion] at hx ⊢
    obtain ⟨f, hxf⟩ := hx
    let e : A ↪ B := Set.embeddingOfSubset A B hAB
    refine ⟨f.trans e, ?_⟩
    exact hxf

lemma mk_commonStep_le {G : SimpleGraph V} {n : ℕ}
    (hfree : ¬ ContainsCompleteBipartite G n) (A : Set V) :
    Cardinal.mk (commonStep G n A) ≤ max (Cardinal.mk A) Cardinal.aleph0 := by
  let K : Cardinal := max (Cardinal.mk A) Cardinal.aleph0
  have hK : Cardinal.aleph0 ≤ K := le_max_right _ _
  have hindex : Cardinal.mk (Fin n ↪ A) ≤ K := by
    calc
      Cardinal.mk (Fin n ↪ A) ≤ Cardinal.mk (Fin n → A) :=
        Cardinal.mk_embedding_le_arrow _ _
      _ = Cardinal.mk A ^ (n : Cardinal) := by simp
      _ ≤ K := Cardinal.power_nat_le_max
  have hfiber : ∀ f : Fin n ↪ A,
      Cardinal.mk (commonNeighbors G (f.trans (Function.Embedding.subtype _))) ≤ K := by
    intro f
    exact (Cardinal.lt_aleph0_iff_set_finite.mpr
      (commonNeighbors_finite_of_no_completeBipartite hfree _)).le.trans hK
  have hunion : Cardinal.mk (⋃ f : Fin n ↪ A,
      commonNeighbors G (f.trans (Function.Embedding.subtype _))) ≤ K := by
    refine (Cardinal.mk_iUnion_le _).trans ?_
    refine (mul_le_mul' hindex (ciSup_le' hfiber)).trans ?_
    exact (Cardinal.mul_eq_self hK).le
  unfold commonStep
  refine (Cardinal.mk_union_le _ _).trans ?_
  exact (add_le_add (le_max_left _ _) hunion).trans (Cardinal.add_eq_self hK).le

/-- The closure obtained by iterating `commonStep` countably many times. -/
def commonClosure (G : SimpleGraph V) (n : ℕ) (A : Set V) : Set V :=
  ⋃ k : ℕ, (commonStep G n)^[k] A

lemma subset_commonClosure (G : SimpleGraph V) (n : ℕ) (A : Set V) :
    A ⊆ commonClosure G n A := by
  intro x hx
  rw [commonClosure, mem_iUnion]
  exact ⟨0, hx⟩

lemma commonStep_iterates_mono (G : SimpleGraph V) (n : ℕ) (A : Set V) :
    Monotone (fun k ↦ (commonStep G n)^[k] A) :=
  (commonStep_mono G n).monotone_iterate_of_le_map (subset_commonStep G n A)

lemma mk_commonStep_iterate_le {G : SimpleGraph V} {n : ℕ}
    (hfree : ¬ ContainsCompleteBipartite G n) (A : Set V) (k : ℕ) :
    Cardinal.mk ((commonStep G n)^[k] A) ≤ max (Cardinal.mk A) Cardinal.aleph0 := by
  let K : Cardinal := max (Cardinal.mk A) Cardinal.aleph0
  have hK : Cardinal.aleph0 ≤ K := le_max_right _ _
  induction k with
  | zero => exact le_max_left _ _
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (mk_commonStep_le hfree _).trans (max_le ih hK)

lemma mk_commonClosure_le {G : SimpleGraph V} {n : ℕ}
    (hfree : ¬ ContainsCompleteBipartite G n) (A : Set V) :
    Cardinal.mk (commonClosure G n A) ≤ max (Cardinal.mk A) Cardinal.aleph0 := by
  let K : Cardinal := max (Cardinal.mk A) Cardinal.aleph0
  have hK : Cardinal.aleph0 ≤ K := le_max_right _ _
  unfold commonClosure
  have hUnion := Cardinal.mk_iUnion_le_lift
    (fun k : ℕ ↦ (commonStep G n)^[k] A)
  rw [Cardinal.lift_id'.{0, u}] at hUnion
  simp only [Cardinal.lift_id'.{0, u}] at hUnion
  have hNat : Cardinal.lift.{u} (Cardinal.mk ℕ) ≤ K := by simpa using hK
  have hiter : (⨆ k : ℕ, Cardinal.mk ((commonStep G n)^[k] A)) ≤ K :=
    ciSup_le' (mk_commonStep_iterate_le hfree A)
  exact hUnion.trans (Cardinal.mul_le_of_le hK hNat hiter)

/-- The countable iteration is closed under taking common neighbors of an
embedded `n`-set.  Finiteness of `Fin n` lets us put all generators in one
finite stage. -/
lemma commonNeighbors_subset_commonClosure {G : SimpleGraph V} {n : ℕ} (A : Set V)
    (f : Fin n ↪ commonClosure G n A) :
    commonNeighbors G (f.trans (Function.Embedding.subtype _)) ⊆
      commonClosure G n A := by
  classical
  have hfstage : ∀ a : Fin n, ∃ k : ℕ, (f a : V) ∈ (commonStep G n)^[k] A := by
    intro a
    simpa only [commonClosure, mem_iUnion] using (f a).property
  choose k hk using hfstage
  let K : ℕ := Finset.univ.sup k
  have hkK (a : Fin n) : k a ≤ K := by
    exact Finset.le_sup (f := k) (Finset.mem_univ a)
  let fK : Fin n ↪ ((commonStep G n)^[K] A) :=
    { toFun := fun a ↦
        ⟨f a, (commonStep_iterates_mono G n A (hkK a)) (hk a)⟩
      inj' := by
        intro a b hab
        apply f.injective
        have hv : (f a : V) = (f b : V) :=
          congrArg (fun z : ((commonStep G n)^[K] A) ↦ (z : V)) hab
        exact Subtype.ext hv }
  intro x hx
  have hxK : x ∈ commonNeighbors G
      (fK.trans (Function.Embedding.subtype _)) := by
    intro a
    exact hx a
  have hxstep : x ∈ commonStep G n ((commonStep G n)^[K] A) := by
    right
    rw [mem_iUnion]
    exact ⟨fK, hxK⟩
  rw [commonClosure, mem_iUnion]
  refine ⟨K + 1, ?_⟩
  simpa only [Function.iterate_succ_apply'] using hxstep

lemma commonClosure_mono (G : SimpleGraph V) (n : ℕ) :
    Monotone (commonClosure G n) := by
  intro A B hAB x hx
  rw [commonClosure, mem_iUnion] at hx ⊢
  obtain ⟨k, hx⟩ := hx
  exact ⟨k, ((commonStep_mono G n).iterate k hAB) hx⟩

/-- Finitarity of the closure at a limit: an element generated from the strict
initial segment below `a` is already generated from the closed initial segment
below some single `b < a`. -/
lemma mem_commonClosure_Iio_exists_Iic [LinearOrder V] {G : SimpleGraph V}
    {n : ℕ} (hn : 0 < n) {a x : V}
    (hx : x ∈ commonClosure G n (Iio a)) :
    ∃ b < a, x ∈ commonClosure G n (Iic b) := by
  classical
  rw [commonClosure, mem_iUnion] at hx
  obtain ⟨k, hx⟩ := hx
  induction k generalizing x with
  | zero =>
      refine ⟨x, hx, subset_commonClosure G n (Iic x) ?_⟩
      exact le_rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply'] at hx
      rcases hx with hx | hx
      · exact ih hx
      · simp only [mem_iUnion] at hx
        obtain ⟨f, hxf⟩ := hx
        have hgen : ∀ j : Fin n, ∃ b < a,
            (f j : V) ∈ commonClosure G n (Iic b) := by
          intro j
          exact ih (f j).property
        choose b hb_lt hb_mem using hgen
        let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
        have huniv : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
        let bmax : V := Finset.univ.sup' huniv b
        have hb_le (j : Fin n) : b j ≤ bmax := by
          exact Finset.le_sup' b (Finset.mem_univ j)
        have hbmax_lt : bmax < a := by
          rw [Finset.sup'_lt_iff]
          intro j hj
          exact hb_lt j
        let fmax : Fin n ↪ commonClosure G n (Iic bmax) :=
          { toFun := fun j ↦
              ⟨f j, (commonClosure_mono G n
                (show Iic (b j) ⊆ Iic bmax by
                  intro y hy
                  exact hy.trans (hb_le j))) (hb_mem j)⟩
            inj' := by
              intro j₁ j₂ hj
              apply f.injective
              have hv : (f j₁ : V) = (f j₂ : V) :=
                congrArg (fun z : commonClosure G n (Iic bmax) ↦ (z : V)) hj
              exact Subtype.ext hv }
        refine ⟨bmax, hbmax_lt, ?_⟩
        apply commonNeighbors_subset_commonClosure (G := G) (A := Iic bmax) fmax
        intro j
        exact hxf j

/-- The first closed initial segment which generates a vertex. -/
noncomputable def closureRank [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (n : ℕ) (v : V) : V :=
  wellFounded_lt.min {a | v ∈ commonClosure G n (Iic a)}
    ⟨v, subset_commonClosure G n (Iic v) le_rfl⟩

lemma closureRank_mem [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (n : ℕ) (v : V) :
    v ∈ commonClosure G n (Iic (closureRank G n v)) :=
  by
    unfold closureRank
    exact wellFounded_lt.min_mem {a | v ∈ commonClosure G n (Iic a)}
      ⟨v, subset_commonClosure G n (Iic v) le_rfl⟩

lemma closureRank_le_of_mem [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (n : ℕ) {v a : V}
    (h : v ∈ commonClosure G n (Iic a)) :
    closureRank G n v ≤ a := by
  apply le_of_not_gt
  intro ha
  unfold closureRank at ha
  exact wellFounded_lt.not_lt_min {b | v ∈ commonClosure G n (Iic b)} h ha

lemma closureRank_not_mem_strict [LinearOrder V] [WellFoundedLT V]
    {G : SimpleGraph V} {n : ℕ} (hn : 0 < n) (v : V) :
    v ∉ commonClosure G n (Iio (closureRank G n v)) := by
  intro hv
  obtain ⟨b, hb, hvb⟩ := mem_commonClosure_Iio_exists_Iic hn hv
  exact (not_lt_of_ge (closureRank_le_of_mem G n hvb)) hb

/-- Vertices born at one closure rank. -/
def rankFiber [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (n : ℕ) (a : V) : Set V :=
  {v | closureRank G n v = a}

lemma rankFiber_subset_closedInitial [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (n : ℕ) (a : V) :
    rankFiber G n a ⊆ commonClosure G n (Iic a) := by
  intro v hv
  change closureRank G n v = a at hv
  rw [← hv]
  exact closureRank_mem G n v

lemma mk_rankFiber_lt [LinearOrder V] [WellFoundedLT V]
    {G : SimpleGraph V} {n : ℕ} (hfree : ¬ ContainsCompleteBipartite G n)
    (huncountable : Cardinal.aleph0 < Cardinal.mk V)
    (hord : (Cardinal.mk V).ord = typeLT V) (a : V) :
    Cardinal.mk (rankFiber G n a) < Cardinal.mk V := by
  have hIio : Cardinal.mk (Iio a) < Cardinal.mk V :=
    Cardinal.mk_Iio_lt a hord
  have hIic : Cardinal.mk (Iic a) < Cardinal.mk V := by
    rw [← Iio_insert]
    exact Cardinal.mk_insert_le.trans_lt
      (Cardinal.add_lt_of_lt huncountable.le hIio
        (Cardinal.one_lt_aleph0.trans huncountable))
  have hmax : max (Cardinal.mk (Iic a)) Cardinal.aleph0 < Cardinal.mk V :=
    max_lt hIic huncountable
  exact (Cardinal.mk_subtype_mono (rankFiber_subset_closedInitial G n a)).trans_lt
    ((mk_commonClosure_le hfree (Iic a)).trans_lt hmax)

/-- Cross-block neighbors which were born at an earlier closure rank. -/
def earlierCrossNeighbors [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (n : ℕ) (v : V) : Set V :=
  {w | closureRank G n w < closureRank G n v ∧ G.Adj w v}

lemma earlierCrossNeighbors_finite [LinearOrder V] [WellFoundedLT V]
    {G : SimpleGraph V} {n : ℕ} (hn : 0 < n) (v : V) :
    (earlierCrossNeighbors G n v).Finite := by
  rw [← Set.finite_coe_iff]
  by_contra hinf
  let _ : Infinite (earlierCrossNeighbors G n v) := not_finite_iff_infinite.mp hinf
  let f : Fin n ↪ earlierCrossNeighbors G n v :=
    Fin.valEmbedding.trans (Infinite.natEmbedding (earlierCrossNeighbors G n v))
  let fcl : Fin n ↪ commonClosure G n (Iio (closureRank G n v)) :=
    { toFun := fun j ↦
        ⟨f j, commonClosure_mono G n
          (show Iic (closureRank G n (f j : V)) ⊆ Iio (closureRank G n v) by
            intro x hx
            exact lt_of_le_of_lt hx (f j).property.1)
          (closureRank_mem G n (f j : V))⟩
      inj' := by
        intro j₁ j₂ hj
        apply f.injective
        have hv : (f j₁ : V) = (f j₂ : V) :=
          congrArg
            (fun z : commonClosure G n (Iio (closureRank G n v)) ↦ (z : V)) hj
        exact Subtype.ext hv }
  have hvcommon : v ∈ commonNeighbors G
      (fcl.trans (Function.Embedding.subtype _)) := by
    intro j
    exact (f j).property.2
  exact closureRank_not_mem_strict hn v
    (commonNeighbors_subset_commonClosure (G := G)
      (A := Iio (closureRank G n v)) fcl hvcommon)

private noncomputable def finitePredecessorColorStep {r : V → V → Prop}
    (G : SimpleGraph V) (hfin : ∀ v, {w | r w v ∧ G.Adj w v}.Finite)
    (v : V) (rec : ∀ w, r w v → ℕ) : ℕ :=
  letI : Finite {w // r w v ∧ G.Adj w v} :=
    Set.finite_coe_iff.mpr (hfin v)
  letI : Fintype {w // r w v ∧ G.Adj w v} := Fintype.ofFinite _
  (Finset.univ.sup fun w : {w // r w v ∧ G.Adj w v} ↦ rec w.1 w.2.1) + 1

/-- Greedy natural-number coloring along a well-founded relation, assuming
that every vertex has only finitely many adjacent predecessors. -/
noncomputable def finitePredecessorColor {r : V → V → Prop} (hr : WellFounded r)
    (G : SimpleGraph V) (hfin : ∀ v, {w | r w v ∧ G.Adj w v}.Finite) : V → ℕ :=
  hr.fix (finitePredecessorColorStep G hfin)

lemma finitePredecessorColor_ne {r : V → V → Prop} (hr : WellFounded r)
    (G : SimpleGraph V) (hfin : ∀ v, {w | r w v ∧ G.Adj w v}.Finite)
    {u v : V} (huv : r u v) (hadj : G.Adj u v) :
    finitePredecessorColor hr G hfin u ≠ finitePredecessorColor hr G hfin v := by
  unfold finitePredecessorColor
  apply ne_of_lt
  conv_rhs => rw [WellFounded.fix_eq]
  unfold finitePredecessorColorStep
  let _ : Finite {w // r w v ∧ G.Adj w v} :=
    Set.finite_coe_iff.mpr (hfin v)
  let _ : Fintype {w // r w v ∧ G.Adj w v} := Fintype.ofFinite _
  exact Nat.lt_succ_of_le <| Finset.le_sup
    (f := fun w : {w // r w v ∧ G.Adj w v} ↦
      hr.fix (finitePredecessorColorStep G hfin) w.1)
    (show (⟨u, huv, hadj⟩ : {w // r w v ∧ G.Adj w v}) ∈ Finset.univ by simp)

def closureRankLT [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (n : ℕ) (u v : V) : Prop :=
  closureRank G n u < closureRank G n v

lemma closureRankLT_wf [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (n : ℕ) : WellFounded (closureRankLT G n) :=
  InvImage.wf (closureRank G n) wellFounded_lt

/-- A proper coloring of all edges joining distinct rank fibers. -/
noncomputable def crossFiberColor [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (n : ℕ) (hn : 0 < n) : V → ℕ :=
  finitePredecessorColor (closureRankLT_wf G n) G
    (earlierCrossNeighbors_finite (G := G) hn)

lemma crossFiberColor_ne [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (n : ℕ) (hn : 0 < n) {u v : V}
    (hrank : closureRank G n u < closureRank G n v) (hadj : G.Adj u v) :
    crossFiberColor G n hn u ≠ crossFiberColor G n hn v :=
  finitePredecessorColor_ne (closureRankLT_wf G n) G
    (earlierCrossNeighbors_finite (G := G) hn) hrank hadj

lemma nonempty_coloring_of_mk_le_aleph0 (G : SimpleGraph V)
    (hV : Cardinal.mk V ≤ Cardinal.aleph0) : Nonempty (G.Coloring ℕ) := by
  have he : Nonempty (V ↪ ℕ) := Cardinal.lift_mk_le'.mp (by simpa using hV)
  let e : V ↪ ℕ := Classical.choice he
  refine ⟨SimpleGraph.Coloring.mk e ?_⟩
  intro u v huv heq
  exact G.ne_of_adj huv (e.injective heq)

lemma no_completeBipartite_induce {G : SimpleGraph V} {n : ℕ}
    (hfree : ¬ ContainsCompleteBipartite G n) (S : Set V) :
    ¬ ContainsCompleteBipartite (G.induce S) n := by
  rintro ⟨l, r, hlr⟩
  apply hfree
  refine ⟨l.trans (Function.Embedding.subtype _),
    r.trans (Function.Embedding.subtype _), fun a b ↦ ?_⟩
  exact hlr a b

/-- Erdős--Hajnal: omitting one finite complete bipartite graph forces a
countable coloring.  The proof is by induction on the cardinality of the
vertex type, using the closure-rank blocks above. -/
theorem nonempty_coloring_of_no_completeBipartite {n : ℕ} (hn : 0 < n) :
    ∀ {V : Type u} (G : SimpleGraph V),
      ¬ ContainsCompleteBipartite G n → Nonempty (G.Coloring ℕ) := by
  intro V
  let P : Cardinal.{u} → Prop := fun c ↦
    ∀ (W : Type u), Cardinal.mk W = c → ∀ (G : SimpleGraph W),
      ¬ ContainsCompleteBipartite G n → Nonempty (G.Coloring ℕ)
  have hP : ∀ c : Cardinal.{u}, P c := by
    intro c
    induction c using WellFoundedLT.induction with
    | ind c ih =>
        intro W hW G hfree
        by_cases hcount : Cardinal.mk W ≤ Cardinal.aleph0
        · exact nonempty_coloring_of_mk_le_aleph0 G hcount
        · have huncountable : Cardinal.aleph0 < Cardinal.mk W := lt_of_not_ge hcount
          obtain ⟨r, hr, hord⟩ := Cardinal.exists_ord_eq W
          let _ : IsWellOrder W r := hr
          let _ : LinearOrder W := IsWellOrder.linearOrder r
          let _ : WellFoundedLT W := ⟨hr.wf⟩
          have hord' : (Cardinal.mk W).ord = typeLT W := hord
          have hfiberColor (a : W) :
              Nonempty ((G.induce (rankFiber G n a)).Coloring ℕ) := by
            have hsmall := mk_rankFiber_lt hfree huncountable hord' a
            have hi := ih (Cardinal.mk (rankFiber G n a)) (hsmall.trans_eq hW)
            exact hi (rankFiber G n a) rfl (G.induce (rankFiber G n a))
              (no_completeBipartite_induce hfree _)
          let C : (a : W) → (G.induce (rankFiber G n a)).Coloring ℕ :=
            fun a ↦ Classical.choice (hfiberColor a)
          let D : W → W → ℕ := fun a v ↦
            if hv : v ∈ rankFiber G n a then C a ⟨v, hv⟩ else 0
          let color : W → ℕ := fun v ↦ Nat.pairEquiv
            (D (closureRank G n v) v, crossFiberColor G n hn v)
          refine ⟨SimpleGraph.Coloring.mk color ?_⟩
          intro v w hvw heq
          have hp := Nat.pairEquiv.injective heq
          by_cases hrank : closureRank G n v = closureRank G n w
          · have hv : v ∈ rankFiber G n (closureRank G n v) := rfl
            have hw : w ∈ rankFiber G n (closureRank G n v) := by
              exact hrank.symm
            have hlocal := (C (closureRank G n v)).valid
              (show (G.induce (rankFiber G n (closureRank G n v))).Adj
                ⟨v, hv⟩ ⟨w, hw⟩ from hvw)
            apply hlocal
            have hfst := congrArg Prod.fst hp
            change D (closureRank G n v) v = D (closureRank G n w) w at hfst
            have hDeq : D (closureRank G n v) v = D (closureRank G n v) w := by
              calc
                D (closureRank G n v) v = D (closureRank G n w) w := hfst
                _ = D (closureRank G n v) w :=
                  congrArg (fun a ↦ D a w) hrank.symm
            simpa only [D, dif_pos hv, dif_pos hw] using hDeq
          · have hcross : crossFiberColor G n hn v = crossFiberColor G n hn w :=
              congrArg Prod.snd hp
            rcases lt_or_gt_of_ne hrank with hlt | hgt
            · exact (crossFiberColor_ne G n hn hlt hvw) hcross
            · exact (crossFiberColor_ne G n hn hgt hvw.symm) hcross.symm
  exact hP (Cardinal.mk V) V rfl

/-! ## Even cycles in uncountably chromatic graphs -/

/-- The alternating vertices of a concrete `K_(j,j)` form a simple cycle of
length `2 * j`. -/
lemma exists_even_cycle_of_completeBipartite {G : SimpleGraph V} {j : ℕ}
    (hj : 2 ≤ j) (hK : ContainsCompleteBipartite G j) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 2 * j := by
  rcases hK with ⟨l, r, hlr⟩
  have heven : Even (j * 2) := ⟨j, by omega⟩
  let idx : Fin (j * 2) → Fin j := fun x ↦ ⟨x.val / 2, by omega⟩
  let leftColor : Fin (j * 2) → Prop := fun x ↦ x.val % 2 = 0
  let f : Fin (j * 2) ↪ V :=
    ⟨fun x ↦ if leftColor x then l (idx x) else r (idx x), by
      intro x y hxy
      by_cases hx : leftColor x <;> by_cases hy : leftColor y
      · have hidx : idx x = idx y := l.injective (by simpa [hx, hy] using hxy)
        apply Fin.ext
        have hmodx : x.val % 2 = 0 := hx
        have hmody : y.val % 2 = 0 := hy
        have hdiv : x.val / 2 = y.val / 2 := congrArg Fin.val hidx
        omega
      · have hcross : G.Adj (l (idx x)) (r (idx y)) := hlr _ _
        have heq : l (idx x) = r (idx y) := by simpa [hx, hy] using hxy
        exact (hcross.ne heq).elim
      · have hcross : G.Adj (l (idx y)) (r (idx x)) := hlr _ _
        have heq : r (idx x) = l (idx y) := by simpa [hx, hy] using hxy
        exact (hcross.ne heq.symm).elim
      · have hidx : idx x = idx y := r.injective (by simpa [hx, hy] using hxy)
        apply Fin.ext
        have hmodx : x.val % 2 = 1 := by omega
        have hmody : y.val % 2 = 1 := by omega
        have hdiv : x.val / 2 = y.val / 2 := congrArg Fin.val hidx
        omega⟩
  let φ : cycleGraph (j * 2) →g G :=
    ⟨f, by
      intro x y hxy
      have hcolor := (cycleGraph.bicoloring_of_even (j * 2) heven).valid hxy
      change decide (leftColor x) ≠ decide (leftColor y) at hcolor
      by_cases hx : leftColor x <;> by_cases hy : leftColor y
      · exact (hcolor (by simp [hx, hy])).elim
      · change G.Adj (if leftColor x then l (idx x) else r (idx x))
          (if leftColor y then l (idx y) else r (idx y))
        simpa [hx, hy] using hlr (idx x) (idx y)
      · change G.Adj (if leftColor x then l (idx x) else r (idx x))
          (if leftColor y then l (idx y) else r (idx y))
        simpa [hx, hy] using (hlr (idx y) (idx x)).symm
      · exact (hcolor (by simp [hx, hy])).elim⟩
  have hcopy : cycleGraph (j * 2) ⊑ G := ⟨⟨φ, f.injective⟩⟩
  obtain ⟨v, w, hw, hlen⟩ :=
    (cycleGraph_isContained_iff (n := j * 2) (by omega)).mp hcopy
  exact ⟨v, w, hw, by omega⟩

/-- Every uncountably chromatic graph contains a simple cycle of each even
length at least four. -/
lemma exists_even_cycle_of_uncountably_chromatic {G : SimpleGraph V}
    (hG : IsUncountablyChromatic G) {j : ℕ} (hj : 2 ≤ j) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 2 * j := by
  have hK : ContainsCompleteBipartite G j := by
    by_contra hfree
    exact (isUncountablyChromatic_iff_not_nonempty.mp hG)
      (nonempty_coloring_of_no_completeBipartite (by omega) G hfree)
  exact exists_even_cycle_of_completeBipartite hj hK

/-! ## Assembly of the Erdős--Hajnal--Shelah argument -/

/-- The theorem for a connected graph.  The threshold is two more than the
index of the uncountably chromatic detour class. -/
lemma eventually_odd_cycles_of_connected {G : SimpleGraph V}
    (hconn : G.Connected) (hG : IsUncountablyChromatic G) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 2 * k + 1 := by
  let root : V := Classical.choice hconn.nonempty
  obtain ⟨i, hi⟩ := exists_uncountably_chromatic_layer hconn hG root
  obtain ⟨m, hm⟩ := exists_uncountably_chromatic_detourGraph hconn root i hi
  refine ⟨m.val + 2, fun k hk ↦ ?_⟩
  let j := k - m.val
  have hj : 2 ≤ j := by omega
  obtain ⟨z, c, hc, hlen⟩ :=
    exists_even_cycle_of_uncountably_chromatic hm hj
  obtain ⟨v, w, hw, hwlen⟩ :=
    exists_odd_cycle_of_detour_cycle c hc hlen
  refine ⟨v, w, hw, ?_⟩
  omega

end

end Erdos594

/-- Erdős Problem 594: every graph without a countable coloring contains a
cycle of every sufficiently large odd length. -/
theorem erdos_594 :
    ∀ (V : Type) (G : SimpleGraph V), IsEmpty (G.Coloring ℕ) →
      ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
        ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 2 * k + 1 := by
  intro V G hG
  obtain ⟨c, hc⟩ := Erdos594.exists_uncountably_chromatic_component
    (G := G) hG
  obtain ⟨N, hN⟩ := Erdos594.eventually_odd_cycles_of_connected
    c.connected_toSimpleGraph hc
  refine ⟨N, fun k hk ↦ ?_⟩
  obtain ⟨v, w, hw, hlen⟩ := hN k hk
  let f := c.toSimpleGraph_hom
  refine ⟨f v, w.map f, hw.map Subtype.val_injective, ?_⟩
  simpa [f] using hlen

end

/-! ### Upstream module `ErdosProblems/Erdos737.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/- Original license: Apache 2.0. Note: This file has been modified. -/
/-
This is a Lean formalization of a solution to Erdős Problem 737.
https://www.erdosproblems.com/forum/thread/737

Informal authors:
- Carsten Thomassen

Formal authors:
- Codex
- GPT-5.6 Sol

URLs:
- https://github.com/plby/lean-proofs/blob/main/ErdosProblems/Erdos737.md
-/
/-
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

/-!
# Erdős Problem 737

Every graph of chromatic number `ℵ₁` has one edge that belongs to a cycle of
every sufficiently large finite length.  The mathematical proof and a detailed
Leanization plan are in `tex/737.tex`.
-/

open _root_.Function _root_.Set _root_.SimpleGraph
open scoped Ordinal _root_.Sym2

section

noncomputable section

attribute [local instance] Classical.propDecidable

variable {V : Type u}

/-- Exact chromatic number `ℵ₁`: there is an `ω₁`-coloring but no countable
coloring.  The theorem below proves a stronger result and uses only the second
conjunct. -/
def ChromaticNumberAlephOne (G : SimpleGraph V) : Prop :=
  Nonempty (G.Coloring (Set.Iio (Ordinal.omega.{0} 1))) ∧ IsEmpty (G.Coloring ℕ)

lemma ChromaticNumberAlephOne.isUncountablyChromatic {G : SimpleGraph V}
    (hG : ChromaticNumberAlephOne G) : Erdos594.IsUncountablyChromatic G :=
  hG.2

/-- A spanning forest together with its canonical two-coloring. -/
structure SpanningForestData (G : SimpleGraph V) where
  forest : SimpleGraph V
  forest_le : forest ≤ G
  acyclic : forest.IsAcyclic
  reachable_eq : forest.Reachable = G.Reachable

/-- Every graph admits a spanning forest. -/
noncomputable def spanningForestData (G : SimpleGraph V) : SpanningForestData G := by
  classical
  let F : SimpleGraph V := Classical.choose G.exists_isAcyclic_reachable_eq_le
  have hF := Classical.choose_spec G.exists_isAcyclic_reachable_eq_le
  exact ⟨F, hF.1, hF.2.1, hF.2.2⟩

/-- The canonical two-coloring of the selected spanning forest, transported
from `Fin 2` to `Bool` so that Mathlib's walk-parity lemma applies directly. -/
noncomputable def forestColoring (G : SimpleGraph V) :
    (spanningForestData G).forest.Coloring Bool :=
  (spanningForestData G).forest.recolorOfEquiv finTwoEquiv
    (spanningForestData G).acyclic.coloringTwo

noncomputable def forestColor (G : SimpleGraph V) : V → Bool :=
  forestColoring G

/-- Edges whose endpoints have the same color in a selected spanning forest.
Such an edge has an even alternate path in the forest. -/
def evenPathCore (G : SimpleGraph V) : SimpleGraph V where
  Adj v w := G.Adj v w ∧ forestColor G v = forestColor G w
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

lemma evenPathCore_le (G : SimpleGraph V) : evenPathCore G ≤ G :=
  fun _ _ h ↦ h.1

/-- Combining a countable coloring of the same-forest-color edges with the
forest two-coloring gives a countable coloring of the original graph. -/
lemma nonempty_coloring_of_evenPathCore
    (G : SimpleGraph V) (h : Nonempty ((evenPathCore G).Coloring ℕ)) :
    Nonempty (G.Coloring ℕ) := by
  classical
  let c : (evenPathCore G).Coloring ℕ := Classical.choice h
  let d : V → Bool := forestColor G
  let color : V → ℕ := fun v ↦ Nat.pairEquiv (c v, Bool.toNat (d v))
  refine ⟨SimpleGraph.Coloring.mk color ?_⟩
  intro v w hvw heq
  have hp := Nat.pairEquiv.injective heq
  by_cases hd : d v = d w
  · exact c.valid ⟨hvw, hd⟩ (congrArg Prod.fst hp)
  · apply hd
    have hnat := congrArg Prod.snd hp
    cases hv : d v <;> cases hw : d w <;> simp_all [Bool.toNat]

/-- The same-forest-color edge graph remains uncountably chromatic. -/
lemma isUncountablyChromatic_evenPathCore {G : SimpleGraph V}
    (hG : Erdos594.IsUncountablyChromatic G) :
    Erdos594.IsUncountablyChromatic (evenPathCore G) := by
  rw [Erdos594.isUncountablyChromatic_iff_not_nonempty] at hG ⊢
  exact fun h ↦ hG (nonempty_coloring_of_evenPathCore G h)

/-- An even simple path between the endpoints that avoids their edge. -/
def HasEvenAlternatePath (G : SimpleGraph V) (u v : V) : Prop :=
  ∃ p : G.Walk u v, p.IsPath ∧ Even p.length ∧ s(u, v) ∉ p.edges

/-- Every edge of `evenPathCore G` has an even alternate path in `G`, supplied
by the selected spanning forest. -/
lemma hasEvenAlternatePath_of_evenPathCore {G : SimpleGraph V} {u v : V}
    (h : (evenPathCore G).Adj u v) : HasEvenAlternatePath G u v := by
  classical
  let D := spanningForestData G
  let F := D.forest
  let c : F.Coloring Bool := forestColoring G
  have hGreach : G.Reachable u v := h.1.reachable
  have hFreach : F.Reachable u v := by
    rw [D.reachable_eq]
    exact hGreach
  obtain ⟨p, hp, _⟩ := hFreach.exists_path_of_dist
  let f : F →g G := Hom.ofLE D.forest_le
  have hcolor : c u = c v := by
    simpa [c, forestColor, F, D] using h.2
  refine ⟨p.map f, hp.map Function.injective_id, ?_, ?_⟩
  · simpa [f] using (c.even_length_iff_congr p).mpr (by simp [hcolor])
  · intro he
    have heF : s(u, v) ∈ p.edges := by
      simpa [f] using he
    exact c.valid (p.adj_of_mem_edges heF) hcolor

/-! ## The universal countable half graph -/

/-- Vertex labels for the countable half graph used by Hajnal--Komjáth. -/
inductive HalfVertex where
  | center
  | left (i : ℕ)
  | right (i : ℕ)
  deriving DecidableEq

/-- A concrete copy of the countable half graph: the center is adjacent to
every left vertex, and right vertex `i` is adjacent to left vertex `j` for
every `j < i`.  The embedding field makes all named vertices distinct. -/
structure HalfGraphCopy (G : SimpleGraph V) where
  vertex : HalfVertex ↪ V
  adj_center_left : ∀ i, G.Adj (vertex .center) (vertex (.left i))
  adj_right_left : ∀ {i j}, j < i → G.Adj (vertex (.right i)) (vertex (.left j))

/-- The optional singleton containing a chosen vertex outside `t` adjacent to
every vertex of `s`. -/
def witnessSet (G : SimpleGraph V) (s t : Finset V) : Set V :=
  if h : ∃ v : V, v ∉ t ∧ ∀ x ∈ s, G.Adj x v then
    {Classical.choose h}
  else ∅

lemma mem_witnessSet_iff {G : SimpleGraph V} {s t : Finset V} {v : V} :
    v ∈ witnessSet G s t ↔
      ∃ h : ∃ z : V, z ∉ t ∧ ∀ x ∈ s, G.Adj x z, v = Classical.choose h := by
  simp only [witnessSet]
  split_ifs with h
  · simp [h]
  · simp [h]

lemma witnessSet_spec {G : SimpleGraph V} {s t : Finset V}
    (h : ∃ v : V, v ∉ t ∧ ∀ x ∈ s, G.Adj x v) :
    ∃ z ∈ witnessSet G s t, z ∉ t ∧ ∀ x ∈ s, G.Adj x z := by
  refine ⟨Classical.choose h, ?_, (Classical.choose_spec h).1,
    (Classical.choose_spec h).2⟩
  simp [witnessSet, h]

lemma witnessSet_subsingleton (G : SimpleGraph V) (s t : Finset V) :
    (witnessSet G s t).Subsingleton := by
  simp only [witnessSet]
  split_ifs <;> simp

/-- One closure step: adjoin a selected common neighbor for every pair of
finite sets already supported in `A`, with the second finite set serving as a
finite avoidance set. -/
def witnessStep (G : SimpleGraph V) (A : Set V) : Set V :=
  A ∪ {v | ∃ s t : Finset V, s.Nonempty ∧
    (s : Set V) ⊆ A ∧ (t : Set V) ⊆ A ∧
    v ∈ witnessSet G s t}

lemma subset_witnessStep (G : SimpleGraph V) (A : Set V) :
    A ⊆ witnessStep G A :=
  subset_union_left

lemma witnessStep_mono (G : SimpleGraph V) : Monotone (witnessStep G) := by
  intro A B hAB v hv
  rcases hv with hv | ⟨s, t, hne, hs, ht, hv⟩
  · exact Or.inl (hAB hv)
  · exact Or.inr ⟨s, t, hne, hs.trans hAB, ht.trans hAB, hv⟩

/-- Finsets over a type have cardinal at most the maximum of the type's
cardinality and `ℵ₀`. -/
lemma mk_finset_le_max (A : Type u) :
    Cardinal.mk (Finset A) ≤ max (Cardinal.mk A) Cardinal.aleph0 := by
  cases finite_or_infinite A with
  | inl hfin =>
      let _ := hfin
      exact (Cardinal.lt_aleph0_iff_finite.mpr inferInstance).le.trans (le_max_right _ _)
  | inr hinf =>
      let _ := hinf
      rw [Cardinal.mk_finset_of_infinite]
      exact le_max_left _ _

/-- Forget the subtype proof in a finite set over `A`. -/
def liftFinset (A : Set V) (s : Finset A) : Finset V :=
  s.map (Function.Embedding.subtype _)

@[simp]
lemma mem_liftFinset {A : Set V} {s : Finset A} {v : V} :
    v ∈ liftFinset A s ↔ ∃ h : v ∈ A, (⟨v, h⟩ : A) ∈ s := by
  simp [liftFinset]

/-- Regard a finite set contained in `A` as a finite set of the subtype `A`. -/
def restrictFinset (A : Set V) (s : Finset V) (hs : (s : Set V) ⊆ A) : Finset A :=
  s.attach.map
    { toFun := fun x : {v // v ∈ s} ↦ ⟨x.1, hs x.2⟩
      inj' := by
        intro x y h
        apply Subtype.ext
        exact congrArg (fun z : A ↦ (z : V)) h }

lemma liftFinset_restrictFinset (A : Set V) (s : Finset V)
    (hs : (s : Set V) ⊆ A) :
    liftFinset A (restrictFinset A s hs) = s := by
  ext v
  rw [mem_liftFinset]
  constructor
  · rintro ⟨hvA, hv⟩
    rw [restrictFinset, Finset.mem_map] at hv
    obtain ⟨x, hx, hxeq⟩ := hv
    have hval : (x.1 : V) = v :=
      congrArg (fun z : A ↦ (z : V)) hxeq
    simpa [hval] using x.2
  · intro hv
    refine ⟨hs hv, ?_⟩
    rw [restrictFinset, Finset.mem_map]
    refine ⟨⟨v, hv⟩, by simp, ?_⟩
    exact Subtype.ext rfl

@[simp]
lemma mem_restrictFinset (A : Set V) (s : Finset V)
    (hs : (s : Set V) ⊆ A) (x : A) :
    x ∈ restrictFinset A s hs ↔ (x : V) ∈ s := by
  constructor
  · intro hx
    have hx' : (x : V) ∈ liftFinset A (restrictFinset A s hs) :=
      mem_liftFinset.mpr ⟨x.property, hx⟩
    simpa only [liftFinset_restrictFinset] using hx'
  · intro hx
    have hx' : (x : V) ∈ liftFinset A (restrictFinset A s hs) := by
      simpa only [liftFinset_restrictFinset] using hx
    obtain ⟨hA, hmem⟩ := mem_liftFinset.mp hx'
    have heq : (⟨(x : V), hA⟩ : A) = x := Subtype.ext rfl
    simpa only [heq] using hmem

lemma witnessStep_new_subset_iUnion (G : SimpleGraph V) (A : Set V) :
    {v | ∃ s t : Finset V, s.Nonempty ∧
      (s : Set V) ⊆ A ∧ (t : Set V) ⊆ A ∧
      v ∈ witnessSet G s t} ⊆
      ⋃ st : Finset A × Finset A,
        witnessSet G (liftFinset A st.1) (liftFinset A st.2) := by
  rintro v ⟨s, t, -, hs, ht, hv⟩
  rw [mem_iUnion]
  refine ⟨(restrictFinset A s hs, restrictFinset A t ht), ?_⟩
  simpa [liftFinset_restrictFinset] using hv

lemma mk_witnessStep_le (G : SimpleGraph V) (A : Set V) :
    Cardinal.mk (witnessStep G A) ≤ max (Cardinal.mk A) Cardinal.aleph0 := by
  let K : Cardinal := max (Cardinal.mk A) Cardinal.aleph0
  have hK : Cardinal.aleph0 ≤ K := le_max_right _ _
  have hfin : Cardinal.mk (Finset A) ≤ K := mk_finset_le_max A
  have hindex : Cardinal.mk (Finset A × Finset A) ≤ K := by
    rw [Cardinal.mk_prod]
    have hfin' : Cardinal.lift.{u} (Cardinal.mk (Finset A)) ≤
        Cardinal.lift.{u} K := Cardinal.lift_le.mpr hfin
    have hKid : Cardinal.lift.{u, u} K = K := Cardinal.lift_id'.{u, u} K
    rw [hKid] at hfin'
    exact (mul_le_mul' hfin' hfin').trans (Cardinal.mul_eq_self hK).le
  have hfiber : ∀ st : Finset A × Finset A,
      Cardinal.mk (witnessSet G (liftFinset A st.1) (liftFinset A st.2)) ≤ K := by
    intro st
    exact (witnessSet_subsingleton G _ _).cardinalMk_le_one.trans
      (Cardinal.one_le_aleph0.trans hK)
  have hunion : Cardinal.mk
      (⋃ st : Finset A × Finset A,
        witnessSet G (liftFinset A st.1) (liftFinset A st.2)) ≤ K := by
    refine (Cardinal.mk_iUnion_le _).trans ?_
    refine (mul_le_mul' hindex (ciSup_le' hfiber)).trans ?_
    exact (Cardinal.mul_eq_self hK).le
  have hnew : Cardinal.mk
      {v | ∃ s t : Finset V, s.Nonempty ∧
        (s : Set V) ⊆ A ∧ (t : Set V) ⊆ A ∧
        v ∈ witnessSet G s t} ≤ K :=
    (Cardinal.mk_subtype_mono (witnessStep_new_subset_iUnion G A)).trans hunion
  unfold witnessStep
  refine (Cardinal.mk_union_le _ _).trans ?_
  exact (add_le_add (le_max_left _ _) hnew).trans (Cardinal.add_eq_self hK).le

/-- The closure obtained by countably iterating `witnessStep`. -/
def witnessClosure (G : SimpleGraph V) (A : Set V) : Set V :=
  ⋃ k : ℕ, (witnessStep G)^[k] A

lemma subset_witnessClosure (G : SimpleGraph V) (A : Set V) :
    A ⊆ witnessClosure G A := by
  intro x hx
  rw [witnessClosure, mem_iUnion]
  exact ⟨0, hx⟩

lemma witnessStep_iterates_mono (G : SimpleGraph V) (A : Set V) :
    Monotone (fun k ↦ (witnessStep G)^[k] A) :=
  (witnessStep_mono G).monotone_iterate_of_le_map (subset_witnessStep G A)

lemma mk_witnessStep_iterate_le (G : SimpleGraph V) (A : Set V) (k : ℕ) :
    Cardinal.mk ((witnessStep G)^[k] A) ≤
      max (Cardinal.mk A) Cardinal.aleph0 := by
  let K : Cardinal := max (Cardinal.mk A) Cardinal.aleph0
  have hK : Cardinal.aleph0 ≤ K := le_max_right _ _
  induction k with
  | zero => exact le_max_left _ _
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (mk_witnessStep_le G _).trans (max_le ih hK)

lemma mk_witnessClosure_le (G : SimpleGraph V) (A : Set V) :
    Cardinal.mk (witnessClosure G A) ≤
      max (Cardinal.mk A) Cardinal.aleph0 := by
  let K : Cardinal := max (Cardinal.mk A) Cardinal.aleph0
  have hK : Cardinal.aleph0 ≤ K := le_max_right _ _
  unfold witnessClosure
  have hUnion := Cardinal.mk_iUnion_le_lift
    (fun k : ℕ ↦ (witnessStep G)^[k] A)
  rw [Cardinal.lift_id'.{0, u}] at hUnion
  simp only [Cardinal.lift_id'.{0, u}] at hUnion
  have hNat : Cardinal.lift.{u} (Cardinal.mk ℕ) ≤ K := by simpa using hK
  have hiter : (⨆ k : ℕ, Cardinal.mk ((witnessStep G)^[k] A)) ≤ K :=
    ciSup_le' (mk_witnessStep_iterate_le G A)
  exact hUnion.trans (Cardinal.mul_le_of_le hK hNat hiter)

lemma witnessClosure_mono (G : SimpleGraph V) :
    Monotone (witnessClosure G) := by
  intro A B hAB x hx
  rw [witnessClosure, mem_iUnion] at hx ⊢
  obtain ⟨k, hx⟩ := hx
  exact ⟨k, ((witnessStep_mono G).iterate k hAB) hx⟩

/-- Every selected witness whose finite parameters lie in a closed set already
lies in that closed set. -/
lemma witnessSet_subset_witnessClosure (G : SimpleGraph V) (A : Set V)
    (s t : Finset V) (hsne : s.Nonempty)
    (hs : (s : Set V) ⊆ witnessClosure G A)
    (ht : (t : Set V) ⊆ witnessClosure G A) :
    witnessSet G s t ⊆ witnessClosure G A := by
  classical
  let S : Type u := {x : V // x ∈ s ∪ t}
  have hstage : ∀ x : S, ∃ k : ℕ, (x : V) ∈ (witnessStep G)^[k] A := by
    intro x
    rcases Finset.mem_union.mp x.property with hx | hx
    · simpa only [witnessClosure, mem_iUnion] using hs hx
    · simpa only [witnessClosure, mem_iUnion] using ht hx
  choose k hk using hstage
  let K : ℕ := Finset.univ.sup k
  have hkK (x : S) : k x ≤ K :=
    Finset.le_sup (f := k) (Finset.mem_univ x)
  have hsK : (s : Set V) ⊆ (witnessStep G)^[K] A := by
    intro x hx
    let xS : S := ⟨x, Finset.mem_union_left t hx⟩
    exact (witnessStep_iterates_mono G A (hkK xS)) (hk xS)
  have htK : (t : Set V) ⊆ (witnessStep G)^[K] A := by
    intro x hx
    let xS : S := ⟨x, Finset.mem_union_right s hx⟩
    exact (witnessStep_iterates_mono G A (hkK xS)) (hk xS)
  intro z hz
  rw [witnessClosure, mem_iUnion]
  refine ⟨K + 1, ?_⟩
  rw [Function.iterate_succ_apply']
  exact Or.inr ⟨s, t, hsne, hsK, htK, hz⟩

/-- Closure under the finite common-neighbor selection operation, including
arbitrary finite avoidance. -/
lemma witnessClosure_has_witness (G : SimpleGraph V) (A : Set V)
    (s t : Finset V) (hsne : s.Nonempty)
    (hs : (s : Set V) ⊆ witnessClosure G A)
    (ht : (t : Set V) ⊆ witnessClosure G A)
    (h : ∃ v : V, v ∉ t ∧ ∀ x ∈ s, G.Adj x v) :
  ∃ z ∈ witnessClosure G A, z ∉ t ∧ ∀ x ∈ s, G.Adj x z := by
  obtain ⟨z, hz, hzt, hzs⟩ := witnessSet_spec h
  exact ⟨z, witnessSet_subset_witnessClosure G A s t hsne hs ht hz, hzt, hzs⟩

/-- Finitarity at a strict initial segment: every generated element already
comes from a closed initial segment below one member of its finite support. -/
lemma mem_witnessClosure_Iio_exists_Iic [LinearOrder V] {G : SimpleGraph V}
    {a x : V} (hx : x ∈ witnessClosure G (Iio a)) :
    ∃ b < a, x ∈ witnessClosure G (Iic b) := by
  classical
  rw [witnessClosure, mem_iUnion] at hx
  obtain ⟨k, hx⟩ := hx
  induction k generalizing x with
  | zero =>
      refine ⟨x, hx, subset_witnessClosure G (Iic x) ?_⟩
      exact le_rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply'] at hx
      rcases hx with hx | hx
      · exact ih hx
      · obtain ⟨s, t, hsne, hs, ht, hxw⟩ := hx
        let S : Type u := {z : V // z ∈ s ∪ t}
        have hSne : Nonempty S := by
          obtain ⟨z, hz⟩ := hsne
          exact ⟨⟨z, Finset.mem_union_left t hz⟩⟩
        let _ : Fintype S := Fintype.ofFinite S
        have hgen : ∀ z : S, ∃ b < a,
            (z : V) ∈ witnessClosure G (Iic b) := by
          intro z
          rcases Finset.mem_union.mp z.property with hz | hz
          · exact ih (hs hz)
          · exact ih (ht hz)
        choose b hb_lt hb_mem using hgen
        let bmax : V := Finset.univ.sup' Finset.univ_nonempty b
        have hb_le (z : S) : b z ≤ bmax :=
          Finset.le_sup' b (Finset.mem_univ z)
        have hbmax_lt : bmax < a := by
          rw [Finset.sup'_lt_iff]
          intro z hz
          exact hb_lt z
        have hsub (z : S) :
            (z : V) ∈ witnessClosure G (Iic bmax) :=
          (witnessClosure_mono G
            (show Iic (b z) ⊆ Iic bmax by
              intro y hy
              exact hy.trans (hb_le z))) (hb_mem z)
        have hsmax : (s : Set V) ⊆ witnessClosure G (Iic bmax) := by
          intro z hz
          exact hsub ⟨z, Finset.mem_union_left t hz⟩
        have htmax : (t : Set V) ⊆ witnessClosure G (Iic bmax) := by
          intro z hz
          exact hsub ⟨z, Finset.mem_union_right s hz⟩
        exact ⟨bmax, hbmax_lt,
          witnessSet_subset_witnessClosure G (Iic bmax) s t hsne hsmax htmax hxw⟩

/-- The least closed initial segment which generates a vertex. -/
noncomputable def closureRank [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (v : V) : V :=
  wellFounded_lt.min {a | v ∈ witnessClosure G (Iic a)}
    ⟨v, subset_witnessClosure G (Iic v) le_rfl⟩

lemma closureRank_mem [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (v : V) :
    v ∈ witnessClosure G (Iic (closureRank G v)) := by
  unfold closureRank
  exact wellFounded_lt.min_mem {a | v ∈ witnessClosure G (Iic a)}
    ⟨v, subset_witnessClosure G (Iic v) le_rfl⟩

lemma closureRank_le_of_mem [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) {v a : V}
    (h : v ∈ witnessClosure G (Iic a)) : closureRank G v ≤ a := by
  apply le_of_not_gt
  intro ha
  unfold closureRank at ha
  exact wellFounded_lt.not_lt_min {b | v ∈ witnessClosure G (Iic b)} h ha

lemma closureRank_not_mem_strict [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (v : V) :
    v ∉ witnessClosure G (Iio (closureRank G v)) := by
  intro hv
  obtain ⟨b, hb, hvb⟩ := mem_witnessClosure_Iio_exists_Iic hv
  exact (not_lt_of_ge (closureRank_le_of_mem G hvb)) hb

/-- Vertices born at a fixed closure rank. -/
def rankFiber [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (a : V) : Set V :=
  {v | closureRank G v = a}

lemma rankFiber_subset_closedInitial [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (a : V) :
    rankFiber G a ⊆ witnessClosure G (Iic a) := by
  intro v hv
  change closureRank G v = a at hv
  rw [← hv]
  exact closureRank_mem G v

lemma mk_rankFiber_lt [LinearOrder V] [WellFoundedLT V]
    {G : SimpleGraph V} (huncountable : Cardinal.aleph0 < Cardinal.mk V)
    (hord : (Cardinal.mk V).ord = typeLT V) (a : V) :
    Cardinal.mk (rankFiber G a) < Cardinal.mk V := by
  have hIio : Cardinal.mk (Iio a) < Cardinal.mk V :=
    Cardinal.mk_Iio_lt a hord
  have hIic : Cardinal.mk (Iic a) < Cardinal.mk V := by
    rw [← Iio_insert]
    exact Cardinal.mk_insert_le.trans_lt
      (Cardinal.add_lt_of_lt huncountable.le hIio
        (Cardinal.one_lt_aleph0.trans huncountable))
  have hmax : max (Cardinal.mk (Iic a)) Cardinal.aleph0 < Cardinal.mk V :=
    max_lt hIic huncountable
  exact (Cardinal.mk_subtype_mono (rankFiber_subset_closedInitial G a)).trans_lt
    ((mk_witnessClosure_le G (Iic a)).trans_lt hmax)

/-- Neighbors of `v` that occur at an earlier closure rank. -/
def earlierNeighbors [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (v : V) : Set V :=
  {w | closureRank G w < closureRank G v ∧ G.Adj w v}

/-- The finite-extension form of the Hajnal--Komjáth half graph.  There is a
center `a`, an infinite set `X` of its neighbors, and a reservoir `Y` in which
every nonempty finite subset of `X` has infinitely many common neighbors. -/
def HasHalfExtension (G : SimpleGraph V) : Prop :=
  ∃ (a : V) (X Y : Set V), X.Infinite ∧
    (∀ x ∈ X, G.Adj a x) ∧ a ∉ Y ∧
    ∀ (s : Finset V), s.Nonempty → (s : Set V) ⊆ X →
      {y | y ∈ Y ∧ ∀ x ∈ s, G.Adj x y}.Infinite

/-- An infinite earlier neighborhood supplies the finite-extension half graph:
the strict closure is the common-neighbor reservoir. -/
lemma hasHalfExtension_of_infinite_earlierNeighbors
    [LinearOrder V] [WellFoundedLT V] {G : SimpleGraph V} {a : V}
    (hinf : (earlierNeighbors G a).Infinite) : HasHalfExtension G := by
  classical
  let X : Set V := earlierNeighbors G a
  let Y : Set V := witnessClosure G (Iio (closureRank G a))
  have hXY : X ⊆ Y := by
    intro x hx
    exact witnessClosure_mono G
      (show Iic (closureRank G x) ⊆ Iio (closureRank G a) by
        intro z hz
        exact lt_of_le_of_lt hz hx.1)
      (closureRank_mem G x)
  refine ⟨a, X, Y, hinf, ?_, closureRank_not_mem_strict G a, ?_⟩
  · intro x hx
    exact hx.2.symm
  · intro s hsne hsX hfinite
    let t : Finset V := hfinite.toFinset
    have htY : (t : Set V) ⊆ Y := by
      intro z hz
      have hz' : z ∈ {y | y ∈ Y ∧ ∀ x ∈ s, G.Adj x y} := by
        change z ∈ hfinite.toFinset at hz
        exact hfinite.mem_toFinset.mp hz
      exact hz'.1
    have hsY : (s : Set V) ⊆ Y := hsX.trans hXY
    have hat : a ∉ t := by
      intro ha
      exact closureRank_not_mem_strict G a (htY ha)
    have hex : ∃ v : V, v ∉ t ∧ ∀ x ∈ s, G.Adj x v := by
      refine ⟨a, hat, ?_⟩
      intro x hx
      exact (show x ∈ X from hsX hx) |>.2
    obtain ⟨z, hzY, hzt, hzs⟩ :=
      witnessClosure_has_witness G (Iio (closureRank G a)) s t hsne hsY htY hex
    apply hzt
    exact hfinite.mem_toFinset.mpr ⟨hzY, hzs⟩

lemma earlierNeighbors_finite_of_no_halfExtension
    [LinearOrder V] [WellFoundedLT V] {G : SimpleGraph V}
    (hfree : ¬ HasHalfExtension G) (v : V) :
    (earlierNeighbors G v).Finite := by
  by_contra hinf
  exact hfree (hasHalfExtension_of_infinite_earlierNeighbors
    (Set.infinite_coe_iff.mp (not_finite_iff_infinite.mp
      (Set.finite_coe_iff.not.mpr hinf))))

/-- The half-extension property of an induced subgraph is inherited by the
ambient graph. -/
lemma hasHalfExtension_of_induce {G : SimpleGraph V} (S : Set V)
    (h : HasHalfExtension (G.induce S)) : HasHalfExtension G := by
  classical
  rcases h with ⟨a, X, Y, hX, haX, haY, hcommon⟩
  let ι : S → V := fun x ↦ x
  let X' : Set V := ι '' X
  let Y' : Set V := ι '' Y
  have hX' : X'.Infinite := hX.image Subtype.val_injective.injOn
  refine ⟨a, X', Y', hX', ?_, ?_, ?_⟩
  · rintro x ⟨xS, hxS, rfl⟩
    exact haX xS hxS
  · rintro ⟨a', ha'Y, ha'eq⟩
    have : a' = a := Subtype.ext ha'eq
    exact haY (this ▸ ha'Y)
  · intro s hsne hsX'
    have hsS : (s : Set V) ⊆ S := by
      intro x hx
      obtain ⟨xS, -, hxeq⟩ := hsX' hx
      rw [← hxeq]
      exact xS.property
    let sS : Finset S := restrictFinset S s hsS
    have hsSne : sS.Nonempty := by
      obtain ⟨x, hx⟩ := hsne
      exact ⟨⟨x, hsS hx⟩, (mem_restrictFinset S s hsS _).2 hx⟩
    have hsSX : (sS : Set S) ⊆ X := by
      intro x hx
      have hx' := hsX' (show (x : V) ∈ s by simpa [sS] using hx)
      obtain ⟨z, hzX, hz⟩ := hx'
      have hzx : z = x := Subtype.ext (by simpa [ι] using hz)
      simpa [hzx] using hzX
    have hC := hcommon sS hsSne hsSX
    have hImage :
        (ι '' {y | y ∈ Y ∧ ∀ x ∈ sS, (G.induce S).Adj x y}).Infinite :=
      hC.image Subtype.val_injective.injOn
    apply hImage.mono
    rintro y ⟨yS, hy, rfl⟩
    refine ⟨⟨yS, hy.1, rfl⟩, ?_⟩
    intro x hx
    let xS : S := ⟨x, hsS hx⟩
    exact hy.2 xS (by simpa [sS, xS])

def closureRankLT [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (u v : V) : Prop :=
  closureRank G u < closureRank G v

lemma closureRankLT_wf [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) : WellFounded (closureRankLT G) :=
  InvImage.wf (closureRank G) wellFounded_lt

/-- Greedy coloring of the edges joining distinct rank fibers, under failure
of the half-extension property. -/
noncomputable def crossFiberColor [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (hfree : ¬ HasHalfExtension G) : V → ℕ :=
  Erdos594.finitePredecessorColor (closureRankLT_wf G) G
    (earlierNeighbors_finite_of_no_halfExtension hfree)

lemma crossFiberColor_ne [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (hfree : ¬ HasHalfExtension G) {u v : V}
    (hrank : closureRank G u < closureRank G v) (hadj : G.Adj u v) :
    crossFiberColor G hfree u ≠ crossFiberColor G hfree v :=
  Erdos594.finitePredecessorColor_ne (closureRankLT_wf G) G
    (earlierNeighbors_finite_of_no_halfExtension hfree) hrank hadj

lemma no_halfExtension_induce {G : SimpleGraph V}
    (hfree : ¬ HasHalfExtension G) (S : Set V) :
    ¬ HasHalfExtension (G.induce S) :=
  fun h ↦ hfree (hasHalfExtension_of_induce S h)

/-- A graph without the half-extension configuration is countably colorable.
This is the closure-rank/cardinal-induction core of the
Erdős--Hajnal--Shelah argument. -/
theorem nonempty_coloring_of_no_halfExtension :
    ∀ {V : Type u} (G : SimpleGraph V),
      ¬ HasHalfExtension G → Nonempty (G.Coloring ℕ) := by
  intro V
  let P : Cardinal.{u} → Prop := fun c ↦
    ∀ (W : Type u), Cardinal.mk W = c → ∀ (G : SimpleGraph W),
      ¬ HasHalfExtension G → Nonempty (G.Coloring ℕ)
  have hP : ∀ c : Cardinal.{u}, P c := by
    intro c
    induction c using WellFoundedLT.induction with
    | ind c ih =>
        intro W hW G hfree
        by_cases hcount : Cardinal.mk W ≤ Cardinal.aleph0
        · exact Erdos594.nonempty_coloring_of_mk_le_aleph0 G hcount
        · have huncountable : Cardinal.aleph0 < Cardinal.mk W :=
            lt_of_not_ge hcount
          obtain ⟨r, hr, hord⟩ := Cardinal.exists_ord_eq W
          let _ : IsWellOrder W r := hr
          let _ : LinearOrder W := IsWellOrder.linearOrder r
          let _ : WellFoundedLT W := ⟨hr.wf⟩
          have hord' : (Cardinal.mk W).ord = typeLT W := hord
          have hfiberColor (a : W) :
              Nonempty ((G.induce (rankFiber G a)).Coloring ℕ) := by
            have hsmall := mk_rankFiber_lt (G := G) huncountable hord' a
            have hi := ih (Cardinal.mk (rankFiber G a)) (hsmall.trans_eq hW)
            exact hi (rankFiber G a) rfl (G.induce (rankFiber G a))
              (no_halfExtension_induce hfree _)
          let C : (a : W) → (G.induce (rankFiber G a)).Coloring ℕ :=
            fun a ↦ Classical.choice (hfiberColor a)
          let D : W → W → ℕ := fun a v ↦
            if hv : v ∈ rankFiber G a then C a ⟨v, hv⟩ else 0
          let color : W → ℕ := fun v ↦ Nat.pairEquiv
            (D (closureRank G v) v, crossFiberColor G hfree v)
          refine ⟨SimpleGraph.Coloring.mk color ?_⟩
          intro v w hvw heq
          have hp := Nat.pairEquiv.injective heq
          by_cases hrank : closureRank G v = closureRank G w
          · have hv : v ∈ rankFiber G (closureRank G v) := rfl
            have hw : w ∈ rankFiber G (closureRank G v) := hrank.symm
            have hlocal := (C (closureRank G v)).valid
              (show (G.induce (rankFiber G (closureRank G v))).Adj
                ⟨v, hv⟩ ⟨w, hw⟩ from hvw)
            apply hlocal
            have hfst := congrArg Prod.fst hp
            change D (closureRank G v) v = D (closureRank G w) w at hfst
            have hDeq :
                D (closureRank G v) v = D (closureRank G v) w := by
              calc
                D (closureRank G v) v = D (closureRank G w) w := hfst
                _ = D (closureRank G v) w :=
                  congrArg (fun a ↦ D a w) hrank.symm
            simpa only [D, dif_pos hv, dif_pos hw] using hDeq
          · have hcross : crossFiberColor G hfree v =
                crossFiberColor G hfree w := congrArg Prod.snd hp
            rcases lt_or_gt_of_ne hrank with hlt | hgt
            · exact (crossFiberColor_ne G hfree hlt hvw) hcross
            · exact (crossFiberColor_ne G hfree hgt hvw.symm) hcross.symm
  exact hP (Cardinal.mk V) V rfl

theorem hasHalfExtension_of_isUncountablyChromatic {G : SimpleGraph V}
    (hG : Erdos594.IsUncountablyChromatic G) : HasHalfExtension G := by
  by_contra hfree
  exact (Erdos594.isUncountablyChromatic_iff_not_nonempty.mp hG)
    (nonempty_coloring_of_no_halfExtension G hfree)

/-! ## Finite paths supplied by the half-extension configuration -/

lemma exists_walk_support_eq_cons {G : SimpleGraph V} (u : V) :
    ∀ (l : List V), (u :: l).IsChain G.Adj →
      ∃ v, ∃ p : G.Walk u v, p.support = u :: l := by
  intro l hchain
  induction l generalizing u with
  | nil => exact ⟨u, .nil, rfl⟩
  | cons v l ih =>
      cases hchain with
      | cons_cons huv htail =>
          obtain ⟨w, p, hp⟩ := ih v htail
          exact ⟨w, .cons huv p, by simp [hp]⟩

/-- An injective finite vertex sequence with adjacent successive terms is a
simple path of the prescribed length. -/
lemma exists_path_of_fin_sequence {G : SimpleGraph V} {n : ℕ}
    (f : Fin (n + 1) ↪ V)
    (hadj : ∀ (i : ℕ) (hi : i + 1 < n + 1),
      G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)) :
    ∃ p : G.Walk (f 0) (f (Fin.last n)),
      p.IsPath ∧ p.length = n ∧ p.support = List.ofFn f := by
  have hchain : (List.ofFn f).IsChain G.Adj :=
    List.isChain_ofFn.mpr hadj
  rw [List.ofFn_succ] at hchain
  obtain ⟨v, p, hsupp⟩ := exists_walk_support_eq_cons (f 0) _ hchain
  have hsupp' : p.support = List.ofFn f := by
    simpa only [List.ofFn_succ] using hsupp
  have hv : v = f (Fin.last n) := by
    have hlast := p.getLast_support
    have hlast' : (List.ofFn f).getLast (by simp) = v := by
      simpa only [hsupp'] using hlast
    exact hlast'.symm.trans (List.getLast_ofFn_succ f)
  subst v
  refine ⟨p, ?_, ?_, hsupp'⟩
  · apply SimpleGraph.Walk.IsPath.mk'
    rw [hsupp']
    exact List.nodup_ofFn.mpr f.injective
  · have hlen := p.length_support
    rw [hsupp', List.length_ofFn] at hlen
    omega

/-- Closing a nontrivial simple path by an edge back to its start produces a
cycle containing that closing edge. -/
lemma isCycle_concat_of_isPath {G : SimpleGraph V} {a r : V}
    (p : G.Walk a r) (hp : p.IsPath) (hclose : G.Adj r a)
    (hlen : 1 < p.length) :
    (p.concat hclose).IsCycle ∧
      (p.concat hclose).length = p.length + 1 ∧
      s(a, r) ∈ (p.concat hclose).edges := by
  have hstart : a ∉ p.support.tail := by
    have hnd := hp.support_nodup
    rw [← p.cons_tail_support] at hnd
    exact (List.nodup_cons.mp hnd).1
  have hdisj : p.support.tail.Disjoint hclose.toWalk.support.tail := by
    change p.support.tail.Disjoint [a]
    simpa only [List.disjoint_cons_right, List.disjoint_nil_right, and_true] using hstart
  refine ⟨?_, by simp, ?_⟩
  · rw [Walk.concat_eq_append]
    exact hp.isCycle_append (SimpleGraph.Walk.IsPath.of_adj hclose) hdisj (Or.inl hlen)
  · simp [Sym2.eq_swap]

/-- A canonical finite injective sample from an infinite set. -/
noncomputable def finEmbeddingIntoInfiniteSet (S : Set V) (hS : S.Infinite)
    (n : ℕ) : Fin n ↪ S := by
  letI : Infinite S := Set.infinite_coe_iff.mpr hS
  exact Fin.valEmbedding.trans (Infinite.natEmbedding S)

/-- An injective `(n+1)`-term sample from an infinite set whose last term is
the prescribed member `r`. -/
noncomputable def finEmbeddingWithLast (S : Set V) (hS : S.Infinite)
    (r : V) (n : ℕ) : Fin (n + 1) ↪ V := by
  let T : Set V := S \ {r}
  have hT : T.Infinite := hS.sdiff (Set.finite_singleton r)
  let e : Fin n ↪ T := finEmbeddingIntoInfiniteSet T hT n
  refine
    { toFun := fun i ↦ if hi : i.val < n then (e ⟨i.val, hi⟩ : V) else r
      inj' := ?_ }
  intro i j hij
  by_cases hi : i.val < n <;> by_cases hj : j.val < n
  · have he : e ⟨i.val, hi⟩ = e ⟨j.val, hj⟩ := by
      apply Subtype.ext
      simpa [hi, hj] using hij
    have hv : i.val = j.val :=
      congrArg (fun z : Fin n ↦ z.val) (e.injective he)
    exact Fin.ext hv
  · have hir : (e ⟨i.val, hi⟩ : V) ≠ r := (e ⟨i.val, hi⟩).property.2
    exact (hir (by simpa [hi, hj] using hij)).elim
  · have hjr : (e ⟨j.val, hj⟩ : V) ≠ r := (e ⟨j.val, hj⟩).property.2
    exact (hjr (by simpa [hi, hj] using hij.symm)).elim
  · apply Fin.ext
    omega

lemma finEmbeddingWithLast_mem (S : Set V) (hS : S.Infinite)
    (r : V) (hr : r ∈ S) (n : ℕ) (i : Fin (n + 1)) :
    finEmbeddingWithLast S hS r n i ∈ S := by
  change (if hi : i.val < n then
    ((finEmbeddingIntoInfiniteSet (S \ {r})
      (hS.sdiff (Set.finite_singleton r)) n ⟨i.val, hi⟩) : V)
    else r) ∈ S
  split_ifs with hi
  · exact (finEmbeddingIntoInfiniteSet (S \ {r})
      (hS.sdiff (Set.finite_singleton r)) n ⟨i.val, hi⟩).property.1
  · exact hr

@[simp]
lemma finEmbeddingWithLast_last (S : Set V) (hS : S.Infinite)
    (r : V) (n : ℕ) :
    finEmbeddingWithLast S hS r n (Fin.last n) = r := by
  change (if hi : (Fin.last n).val < n then
    ((finEmbeddingIntoInfiniteSet (S \ {r})
      (hS.sdiff (Set.finite_singleton r)) n ⟨(Fin.last n).val, hi⟩) : V)
    else r) = r
  simp

/-- A finite injective sample with prescribed distinct endpoints; all internal
vertices avoid `A`. -/
noncomputable def finEmbeddingWithEndsAvoid (S : Set V) (hS : S.Infinite)
    (u r : V) (hur : u ≠ r)
    (A : Finset V) (n : ℕ) : Fin (n + 2) ↪ V := by
  let T : Set V := S \ ((A : Set V) ∪ {u, r})
  have hfinite : ((A : Set V) ∪ {u, r}).Finite :=
    A.finite_toSet.union ((Set.finite_singleton r).insert u)
  have hT : T.Infinite := hS.sdiff hfinite
  let e : Fin n ↪ T := finEmbeddingIntoInfiniteSet T hT n
  refine
    { toFun := fun i ↦ if h0 : i.val = 0 then u
        else if hl : i.val = n + 1 then r
        else (e ⟨i.val - 1, by omega⟩ : V)
      inj' := ?_ }
  intro i j hij
  by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
  · exact Fin.ext (hi0.trans hj0.symm)
  · by_cases hjl : j.val = n + 1
    · have heq : u = r := by simpa [hi0, hj0, hjl] using hij
      exact (hur heq).elim
    · have hju : (e ⟨j.val - 1, by omega⟩ : V) ≠ u := by
        intro heq
        exact (e ⟨j.val - 1, by omega⟩).property.2
          (Or.inr (by simp [heq]))
      exact (hju (by simpa [hi0, hj0, hjl] using hij.symm)).elim
  · by_cases hil : i.val = n + 1
    · have heq : r = u := by simpa [hi0, hj0, hil] using hij
      exact (hur heq.symm).elim
    · have hiu : (e ⟨i.val - 1, by omega⟩ : V) ≠ u := by
        intro heq
        exact (e ⟨i.val - 1, by omega⟩).property.2
          (Or.inr (by simp [heq]))
      exact (hiu (by simpa [hi0, hj0, hil] using hij)).elim
  · by_cases hil : i.val = n + 1 <;> by_cases hjl : j.val = n + 1
    · exact Fin.ext (hil.trans hjl.symm)
    · have hjr : (e ⟨j.val - 1, by omega⟩ : V) ≠ r := by
        intro heq
        exact (e ⟨j.val - 1, by omega⟩).property.2
          (Or.inr (by simp [heq]))
      exact (hjr (by simpa [hi0, hj0, hil, hjl] using hij.symm)).elim
    · have hir : (e ⟨i.val - 1, by omega⟩ : V) ≠ r := by
        intro heq
        exact (e ⟨i.val - 1, by omega⟩).property.2
          (Or.inr (by simp [heq]))
      exact (hir (by simpa [hi0, hj0, hil, hjl] using hij)).elim
    · have he : e ⟨i.val - 1, by omega⟩ = e ⟨j.val - 1, by omega⟩ := by
        apply Subtype.ext
        simpa [hi0, hj0, hil, hjl] using hij
      have hv : i.val - 1 = j.val - 1 :=
        congrArg (fun z : Fin n ↦ z.val) (e.injective he)
      apply Fin.ext
      omega

lemma finEmbeddingWithEndsAvoid_mem (S : Set V) (hS : S.Infinite)
    (u r : V) (hu : u ∈ S) (hr : r ∈ S) (hur : u ≠ r)
    (A : Finset V) (n : ℕ) (i : Fin (n + 2)) :
    finEmbeddingWithEndsAvoid S hS u r hur A n i ∈ S := by
  change (if h0 : i.val = 0 then u else if hl : i.val = n + 1 then r else
    ((finEmbeddingIntoInfiniteSet
      (S \ ((A : Set V) ∪ {u, r}))
      (hS.sdiff (A.finite_toSet.union
        ((Set.finite_singleton r).insert u))) n
      ⟨i.val - 1, by omega⟩) : V)) ∈ S
  split_ifs
  · exact hu
  · exact hr
  · exact (finEmbeddingIntoInfiniteSet
      (S \ ((A : Set V) ∪ {u, r}))
      (hS.sdiff (A.finite_toSet.union
        ((Set.finite_singleton r).insert u))) n
      ⟨i.val - 1, by omega⟩).property.1

lemma finEmbeddingWithEndsAvoid_internal_not_mem
    (S : Set V) (hS : S.Infinite) (u r : V)
    (hur : u ≠ r) (A : Finset V) (n : ℕ) (i : Fin (n + 2))
    (hi0 : i.val ≠ 0) (hil : i.val ≠ n + 1) :
    finEmbeddingWithEndsAvoid S hS u r hur A n i ∉ A := by
  change (if h0 : i.val = 0 then u else if hl : i.val = n + 1 then r else
    ((finEmbeddingIntoInfiniteSet
      (S \ ((A : Set V) ∪ {u, r}))
      (hS.sdiff (A.finite_toSet.union
        ((Set.finite_singleton r).insert u))) n
      ⟨i.val - 1, by omega⟩) : V)) ∉ A
  rw [dif_neg hi0, dif_neg hil]
  exact fun hmem ↦ (finEmbeddingIntoInfiniteSet
    (S \ ((A : Set V) ∪ {u, r}))
    (hS.sdiff (A.finite_toSet.union
      ((Set.finite_singleton r).insert u))) n
    ⟨i.val - 1, by omega⟩).property.2 (Or.inl hmem)

@[simp]
lemma finEmbeddingWithEndsAvoid_first
    (S : Set V) (hS : S.Infinite) (u r : V)
    (hur : u ≠ r) (A : Finset V) (n : ℕ) :
    finEmbeddingWithEndsAvoid S hS u r hur A n 0 = u := by
  simp [finEmbeddingWithEndsAvoid]

@[simp]
lemma finEmbeddingWithEndsAvoid_last
    (S : Set V) (hS : S.Infinite) (u r : V)
    (hur : u ≠ r) (A : Finset V) (n : ℕ) :
    finEmbeddingWithEndsAvoid S hS u r hur A n (Fin.last (n + 1)) = r := by
  simp [finEmbeddingWithEndsAvoid]

/-- The center and reservoir of a half-extension configuration give odd
simple paths from the center to any prescribed member of `X`. -/
lemma exists_center_path
    {G : SimpleGraph V} {a r : V} {X Y : Set V}
    (hX : X.Infinite) (haX : ∀ x ∈ X, G.Adj a x) (haY : a ∉ Y)
    (hcommon : ∀ (s : Finset V), s.Nonempty → (s : Set V) ⊆ X →
      {y | y ∈ Y ∧ ∀ x ∈ s, G.Adj x y}.Infinite)
    (hr : r ∈ X) (k : ℕ) (hk : 1 ≤ k) :
    ∃ p : G.Walk a r, p.IsPath ∧ p.length = 2 * k + 1 := by
  classical
  let x : Fin (k + 1) ↪ V := finEmbeddingWithLast X hX r k
  have hxX (i : Fin (k + 1)) : x i ∈ X :=
    finEmbeddingWithLast_mem X hX r hr k i
  let s : Finset V := Finset.univ.map x
  have hsne : s.Nonempty := ⟨x 0, by simp [s]⟩
  have hsX : (s : Set V) ⊆ X := by
    intro z hz
    obtain ⟨i, -, hiz⟩ := Finset.mem_map.mp hz
    rw [← hiz]
    exact hxX i
  let C : Set V := {y | y ∈ Y ∧ ∀ z ∈ s, G.Adj z y}
  have hC : C.Infinite := hcommon s hsne hsX
  let yS : Fin k ↪ C := finEmbeddingIntoInfiniteSet C hC k
  let y : Fin k ↪ V := yS.trans (Function.Embedding.subtype _)
  have hyC (i : Fin k) : y i ∈ C := (yS i).property
  have hxS (i : Fin (k + 1)) : x i ∈ s := by simp [s]
  let f : Fin ((2 * k + 1) + 1) ↪ V :=
    { toFun := fun i ↦
        if h0 : i.val = 0 then a
        else if ho : i.val % 2 = 1 then
          x ⟨i.val / 2, by omega⟩
        else y ⟨i.val / 2 - 1, by omega⟩
      inj' := by
        intro i j hij
        by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
        · exact Fin.ext (hi0.trans hj0.symm)
        · by_cases hjo : j.val % 2 = 1
          · let jx : Fin (k + 1) := ⟨j.val / 2, by omega⟩
            have heq : a = x jx := by simpa [hi0, hj0, hjo, jx] using hij
            exact (haX (x jx) (hxX jx)).ne heq |>.elim
          · let jy : Fin k := ⟨j.val / 2 - 1, by omega⟩
            have heq : a = y jy := by simpa [hi0, hj0, hjo, jy] using hij
            exact haY (by simpa [heq] using (hyC jy).1) |>.elim
        · by_cases hio : i.val % 2 = 1
          · let ix : Fin (k + 1) := ⟨i.val / 2, by omega⟩
            have heq : x ix = a := by simpa [hi0, hj0, hio, ix] using hij
            exact (haX (x ix) (hxX ix)).ne heq.symm |>.elim
          · let iy : Fin k := ⟨i.val / 2 - 1, by omega⟩
            have heq : y iy = a := by simpa [hi0, hj0, hio, iy] using hij
            exact haY (by simpa [heq] using (hyC iy).1) |>.elim
        · by_cases hio : i.val % 2 = 1 <;> by_cases hjo : j.val % 2 = 1
          · let ix : Fin (k + 1) := ⟨i.val / 2, by omega⟩
            let jx : Fin (k + 1) := ⟨j.val / 2, by omega⟩
            have heq : x ix = x jx := by
              simpa [hi0, hj0, hio, hjo, ix, jx] using hij
            have hdiv : i.val / 2 = j.val / 2 :=
              congrArg Fin.val (x.injective heq)
            apply Fin.ext
            omega
          · let ix : Fin (k + 1) := ⟨i.val / 2, by omega⟩
            let jy : Fin k := ⟨j.val / 2 - 1, by omega⟩
            have heq : x ix = y jy := by
              simpa [hi0, hj0, hio, hjo, ix, jy] using hij
            exact ((hyC jy).2 (x ix) (hxS ix)).ne heq |>.elim
          · let iy : Fin k := ⟨i.val / 2 - 1, by omega⟩
            let jx : Fin (k + 1) := ⟨j.val / 2, by omega⟩
            have heq : y iy = x jx := by
              simpa [hi0, hj0, hio, hjo, iy, jx] using hij
            exact ((hyC iy).2 (x jx) (hxS jx)).ne heq.symm |>.elim
          · let iy : Fin k := ⟨i.val / 2 - 1, by omega⟩
            let jy : Fin k := ⟨j.val / 2 - 1, by omega⟩
            have heq : y iy = y jy := by
              simpa [hi0, hj0, hio, hjo, iy, jy] using hij
            have hdiv : i.val / 2 - 1 = j.val / 2 - 1 :=
              congrArg Fin.val (y.injective heq)
            apply Fin.ext
            omega }
  have hadj : ∀ (i : ℕ) (hi : i + 1 < (2 * k + 1) + 1),
      G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩) := by
    intro i hi
    by_cases hi0 : i = 0
    · let ix : Fin (k + 1) := ⟨0, by omega⟩
      simpa [f, hi0, ix] using haX (x ix) (hxX ix)
    · by_cases hio : i % 2 = 1
      · let ix : Fin (k + 1) := ⟨i / 2, by omega⟩
        let iy : Fin k := ⟨(i + 1) / 2 - 1, by omega⟩
        have hxy := (hyC iy).2 (x ix) (hxS ix)
        have hnext : (i + 1) % 2 ≠ 1 := by omega
        simpa [f, hi0, hio, hnext, ix, iy] using hxy
      · let iy : Fin k := ⟨i / 2 - 1, by omega⟩
        let ix : Fin (k + 1) := ⟨(i + 1) / 2, by omega⟩
        have hxy := (hyC iy).2 (x ix) (hxS ix)
        have hnext : (i + 1) % 2 = 1 := by omega
        simpa [f, hi0, hio, hnext, ix, iy] using hxy.symm
  obtain ⟨p, hp, hplen, -⟩ := exists_path_of_fin_sequence f hadj
  have hstart : f 0 = a := by simp [f]
  have hend : f (Fin.last (2 * k + 1)) = r := by
    have hfapply : f (Fin.last (2 * k + 1)) =
        x ⟨(Fin.last (2 * k + 1)).val / 2, by omega⟩ := by
      simp [f]
    have hidx :
        (⟨(Fin.last (2 * k + 1)).val / 2, by omega⟩ : Fin (k + 1)) =
          Fin.last k := by
      apply Fin.ext
      change (2 * k + 1) / 2 = k
      omega
    rw [hfapply, hidx]
    exact finEmbeddingWithLast_last X hX r k
  let p' : G.Walk a r := p.copy hstart hend
  refine ⟨p', ?_, ?_⟩
  · simpa [p'] using hp
  · simp [p', hplen]

/-- Between two distinct members of `X` there are arbitrarily long even
simple alternating paths whose internal vertices avoid a prescribed finite
set. -/
lemma exists_even_path_avoiding
    {G : SimpleGraph V} {u r : V} {X Y : Set V}
    (hX : X.Infinite)
    (hcommon : ∀ (s : Finset V), s.Nonempty → (s : Set V) ⊆ X →
      {y | y ∈ Y ∧ ∀ x ∈ s, G.Adj x y}.Infinite)
    (hu : u ∈ X) (hr : r ∈ X) (hur : u ≠ r)
    (A : Finset V) (hrA : r ∉ A) (n : ℕ) :
    ∃ p : G.Walk u r, p.IsPath ∧ p.length = 2 * (n + 1) ∧
      ∀ z ∈ p.support, z ∈ A → z = u := by
  classical
  let x : Fin (n + 2) ↪ V :=
    finEmbeddingWithEndsAvoid X hX u r hur A n
  have hxX (i : Fin (n + 2)) : x i ∈ X :=
    finEmbeddingWithEndsAvoid_mem X hX u r hu hr hur A n i
  let s : Finset V := Finset.univ.map x
  have hsne : s.Nonempty := ⟨x 0, by simp [s]⟩
  have hsX : (s : Set V) ⊆ X := by
    intro z hz
    obtain ⟨i, -, hiz⟩ := Finset.mem_map.mp hz
    rw [← hiz]
    exact hxX i
  let C : Set V := {y | y ∈ Y ∧ ∀ z ∈ s, G.Adj z y}
  have hC : C.Infinite := hcommon s hsne hsX
  let D : Set V := C \ (A : Set V)
  have hD : D.Infinite := hC.sdiff A.finite_toSet
  let yS : Fin (n + 1) ↪ D := finEmbeddingIntoInfiniteSet D hD (n + 1)
  let y : Fin (n + 1) ↪ V := yS.trans (Function.Embedding.subtype _)
  have hyD (i : Fin (n + 1)) : y i ∈ D := (yS i).property
  have hxS (i : Fin (n + 2)) : x i ∈ s := by simp [s]
  let f : Fin (2 * (n + 1) + 1) ↪ V :=
    { toFun := fun i ↦ if he : i.val % 2 = 0 then
        x ⟨i.val / 2, by omega⟩
      else y ⟨i.val / 2, by omega⟩
      inj' := by
        intro i j hij
        by_cases hie : i.val % 2 = 0 <;> by_cases hje : j.val % 2 = 0
        · let ix : Fin (n + 2) := ⟨i.val / 2, by omega⟩
          let jx : Fin (n + 2) := ⟨j.val / 2, by omega⟩
          have heq : x ix = x jx := by simpa [hie, hje, ix, jx] using hij
          have hdiv : i.val / 2 = j.val / 2 :=
            congrArg Fin.val (x.injective heq)
          apply Fin.ext
          omega
        · let ix : Fin (n + 2) := ⟨i.val / 2, by omega⟩
          let jy : Fin (n + 1) := ⟨j.val / 2, by omega⟩
          have heq : x ix = y jy := by simpa [hie, hje, ix, jy] using hij
          exact ((hyD jy).1.2 (x ix) (hxS ix)).ne heq |>.elim
        · let iy : Fin (n + 1) := ⟨i.val / 2, by omega⟩
          let jx : Fin (n + 2) := ⟨j.val / 2, by omega⟩
          have heq : y iy = x jx := by simpa [hie, hje, iy, jx] using hij
          exact ((hyD iy).1.2 (x jx) (hxS jx)).ne heq.symm |>.elim
        · let iy : Fin (n + 1) := ⟨i.val / 2, by omega⟩
          let jy : Fin (n + 1) := ⟨j.val / 2, by omega⟩
          have heq : y iy = y jy := by simpa [hie, hje, iy, jy] using hij
          have hdiv : i.val / 2 = j.val / 2 :=
            congrArg Fin.val (y.injective heq)
          apply Fin.ext
          omega }
  have hadj : ∀ (i : ℕ) (hi : i + 1 < 2 * (n + 1) + 1),
      G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩) := by
    intro i hi
    by_cases hie : i % 2 = 0
    · have hjo : (i + 1) % 2 ≠ 0 := by omega
      let ix : Fin (n + 2) := ⟨i / 2, by omega⟩
      let iy : Fin (n + 1) := ⟨(i + 1) / 2, by omega⟩
      have hxy := (hyD iy).1.2 (x ix) (hxS ix)
      change G.Adj
        (if he : i % 2 = 0 then x ⟨i / 2, by omega⟩ else y ⟨i / 2, by omega⟩)
        (if he : (i + 1) % 2 = 0 then x ⟨(i + 1) / 2, by omega⟩
          else y ⟨(i + 1) / 2, by omega⟩)
      rw [dif_pos hie, dif_neg hjo]
      exact hxy
    · have hje : (i + 1) % 2 = 0 := by omega
      let iy : Fin (n + 1) := ⟨i / 2, by omega⟩
      let ix : Fin (n + 2) := ⟨(i + 1) / 2, by omega⟩
      have hxy := (hyD iy).1.2 (x ix) (hxS ix)
      change G.Adj
        (if he : i % 2 = 0 then x ⟨i / 2, by omega⟩ else y ⟨i / 2, by omega⟩)
        (if he : (i + 1) % 2 = 0 then x ⟨(i + 1) / 2, by omega⟩
          else y ⟨(i + 1) / 2, by omega⟩)
      rw [dif_neg hie, dif_pos hje]
      exact hxy.symm
  obtain ⟨p, hp, hplen, hsupp⟩ := exists_path_of_fin_sequence f hadj
  have hstart : f 0 = u := by simp [f, x]
  have hend : f (Fin.last (2 * (n + 1))) = r := by
    have hfapply : f (Fin.last (2 * (n + 1))) = x (Fin.last (n + 1)) := by
      change (if he : (Fin.last (2 * (n + 1))).val % 2 = 0 then
        x ⟨(Fin.last (2 * (n + 1))).val / 2, by omega⟩
        else y ⟨(Fin.last (2 * (n + 1))).val / 2, by omega⟩) =
          x (Fin.last (n + 1))
      rw [dif_pos (by simp)]
      congr 1
      apply Fin.ext
      change (2 * (n + 1)) / 2 = n + 1
      omega
    rw [hfapply]
    exact finEmbeddingWithEndsAvoid_last X hX u r hur A n
  let p' : G.Walk u r := p.copy hstart hend
  refine ⟨p', by simpa [p'] using hp, by simp [p', hplen], ?_⟩
  intro z hz hza
  have hz' : z ∈ List.ofFn f := by
    simpa [p', hsupp] using hz
  simp only [List.mem_ofFn] at hz'
  obtain ⟨i, hiz⟩ := hz'
  by_cases hie : i.val % 2 = 0
  · let ix : Fin (n + 2) := ⟨i.val / 2, by omega⟩
    have hfval : f i = x ix := by
      change (if he : i.val % 2 = 0 then x ⟨i.val / 2, by omega⟩
        else y ⟨i.val / 2, by omega⟩) = x ix
      rw [dif_pos hie]
    have hzx : z = x ix := hiz.symm.trans hfval
    by_cases hi0 : ix.val = 0
    · calc
        z = x ix := hzx
        _ = x 0 := congrArg x (Fin.ext hi0)
        _ = u := finEmbeddingWithEndsAvoid_first X hX u r hur A n
    · by_cases hil : ix.val = n + 1
      · have : z = r := by
          calc z = x ix := hzx
               _ = x (Fin.last (n + 1)) := congrArg x (Fin.ext hil)
               _ = r := finEmbeddingWithEndsAvoid_last X hX u r hur A n
        exact (hrA (this ▸ hza)).elim
      · exact (finEmbeddingWithEndsAvoid_internal_not_mem
          X hX u r hur A n ix hi0 hil (hzx ▸ hza)).elim
  · let iy : Fin (n + 1) := ⟨i.val / 2, by omega⟩
    have hfval : f i = y iy := by
      change (if he : i.val % 2 = 0 then x ⟨i.val / 2, by omega⟩
        else y ⟨i.val / 2, by omega⟩) = y iy
      rw [dif_neg hie]
    have hzy : z = y iy := hiz.symm.trans hfval
    exact ((hyD iy).2 (hzy ▸ hza)).elim

/-! ## The fixed edge and all sufficiently large cycle lengths -/

/-- Strong form of Thomassen's theorem used by the public problem statement. -/
theorem eventually_cycles_through_fixed_edge {G : SimpleGraph V}
    (hG : Erdos594.IsUncountablyChromatic G) :
    ∃ a r : V, G.Adj a r ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ c : G.Walk a a,
        c.IsCycle ∧ c.length = n ∧ s(a, r) ∈ c.edges := by
  classical
  let H : SimpleGraph V := evenPathCore G
  have hH : Erdos594.IsUncountablyChromatic H :=
    isUncountablyChromatic_evenPathCore hG
  obtain ⟨a, X, Y, hX, haXH, haY, hcommonH⟩ :=
    hasHalfExtension_of_isUncountablyChromatic hH
  have haXG : ∀ x ∈ X, G.Adj a x := by
    intro x hx
    exact evenPathCore_le G (haXH x hx)
  have hcommonG : ∀ (s : Finset V), s.Nonempty → (s : Set V) ⊆ X →
      {y | y ∈ Y ∧ ∀ x ∈ s, G.Adj x y}.Infinite := by
    intro s hsne hsX
    exact (hcommonH s hsne hsX).mono (by
      intro y hy
      exact ⟨hy.1, fun x hx ↦ evenPathCore_le G (hy.2 x hx)⟩)
  obtain ⟨x₀, hx₀X⟩ := hX.nonempty
  have hax₀H : H.Adj a x₀ := haXH x₀ hx₀X
  obtain ⟨q, hqpath, hqeven, hqedge⟩ :=
    hasEvenAlternatePath_of_evenPathCore hax₀H
  let A : Finset V := q.support.toFinset
  have hexr : ∃ r ∈ X, r ∉ A := by
    by_contra h
    push Not at h
    exact hX (A.finite_toSet.subset (fun r hr ↦ h r hr))
  obtain ⟨r, hrX, hrA⟩ := hexr
  have hx₀A : x₀ ∈ A := by simp [A]
  have hx₀r : x₀ ≠ r := fun h ↦ hrA (h ▸ hx₀A)
  have harG : G.Adj a r := haXG r hrX
  refine ⟨a, r, harG, q.length + 5, ?_⟩
  intro n hn
  rcases n.even_or_odd with hneven | hnodd
  · obtain ⟨m, hm⟩ := hneven
    have hmge : 1 ≤ m - 1 := by omega
    obtain ⟨p, hppath, hplen⟩ :=
      exists_center_path hX haXG haY hcommonG hrX (m - 1) hmge
    obtain ⟨hcyc, hclen, hedge⟩ :=
      isCycle_concat_of_isPath p hppath harG.symm (by omega)
    refine ⟨p.concat harG.symm, hcyc, ?_, hedge⟩
    omega
  · obtain ⟨m, hm⟩ := hnodd
    obtain ⟨d, hd⟩ := hqeven
    let k : ℕ := m - d - 1
    obtain ⟨p, hppath, hplen, hpavoid⟩ :=
      exists_even_path_avoiding hX hcommonG hx₀X hrX hx₀r A hrA k
    have hstart_not_tail : x₀ ∉ p.support.tail := by
      have hnd := hppath.support_nodup
      rw [← p.cons_tail_support] at hnd
      exact (List.nodup_cons.mp hnd).1
    have hdisj : q.support.Disjoint p.support.tail := by
      rw [List.disjoint_left]
      intro z hzq hzp
      have hzp' : z ∈ p.support := List.mem_of_mem_tail hzp
      have hzA : z ∈ A := by simpa [A] using hzq
      have hz : z = x₀ := hpavoid z hzp' hzA
      subst z
      exact hstart_not_tail hzp
    have happPath : (q.append p).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, Walk.support_append]
      exact hqpath.support_nodup.append hppath.support_nodup.tail hdisj
    obtain ⟨hcyc, hclen, hedge⟩ :=
      isCycle_concat_of_isPath (q.append p) happPath harG.symm (by
        simp only [Walk.length_append]
        omega)
    refine ⟨(q.append p).concat harG.symm, hcyc, ?_, hedge⟩
    simp only [Walk.length_append] at hclen
    omega

end

end

/-- A cycle of a specified length containing a specified edge. -/
def CycleThroughEdgeOfLength {V : Type} (G : SimpleGraph V)
    (e : Sym2 V) (n : ℕ) : Prop :=
  ∃ v : V, ∃ c : G.Walk v v,
    c.IsCycle ∧ c.length = n ∧ e ∈ c.edges

/-- Erdős Problem 737, resolved positively by Thomassen: a graph of
chromatic number `ℵ₁` has one edge lying on a cycle of every sufficiently
large finite length. -/
theorem erdos_737 :
    ∀ (V : Type) (G : SimpleGraph V), Erdos737.ChromaticNumberAlephOne G →
      ∃ e ∈ G.edgeSet, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        CycleThroughEdgeOfLength G e n := by
  refine Iff.mp ?_ trivial
  constructor
  · intro _ V G hG
    obtain ⟨a, r, har, N, hN⟩ :=
      Erdos737.eventually_cycles_through_fixed_edge hG.isUncountablyChromatic
    refine ⟨s(a, r), G.mem_edgeSet.mpr har, N, ?_⟩
    intro n hn
    obtain ⟨c, hcyc, hlen, hedge⟩ := hN n hn
    exact ⟨a, c, hcyc, hlen, hedge⟩
  · intro _
    trivial

end

#print axioms erdos_737
-- 'Erdos737.erdos_737' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos737
