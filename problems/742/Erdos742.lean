import Mathlib

namespace Erdos742

/-
# Erdős Problem 742

Let $G$ be a graph on $n$ vertices with diameter $2$, such that deleting any edge increases the
diameter of $G$. Is it true that $G$ has at most $n^2/4$ edges?

The answer is **yes** (the Murty--Simon conjecture), as Das and Fox proved. `erdos_742` proves that
$G$ has at most $\lfloor n^2/4\rfloor$ edges, and that equality holds only for the complete
bipartite graph with parts of size $\lceil n/2\rceil$ and $\lfloor n/2\rfloor$.

Formalised by Juan Pablo Traverso Gianini in `jtraverso/murty-simon-conjecture` (`Solution.lean`);
the 7 modules forming its import closure are flattened here in dependency order, with the `module`
and `public` keywords removed. The final theorem `erdos_742` combines upstream's `murty_simon` and
`murty_simon_equality`. No mathematical content is changed.

Declarations that `erdos_742` does not depend on have been removed.
-/
/-! ### Upstream module `MurtySimon/Defs.lean` -/

section
set_option relaxedAutoImplicit false
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-!
# Diameter-2-critical graphs and matchings: definitions

A graph is *diameter-2-critical* if its diameter is `2` and deleting any edge increases the
diameter. We use Mathlib's extended diameter `SimpleGraph.ediam`. For the proofs we work with the
elementary form `DiamLeTwo G`: every two distinct vertices are adjacent or have a common neighbour,
which is equivalent to `G.ediam ≤ 2` (`ediam_le_two_iff`).

A matching is a finite set of edges of `G`, no two of which share a vertex; it is maximal if no
further edge of `G` can be added.
-/

namespace MurtySimon

open _root_.SimpleGraph

variable {V : Type*}

/-- A graph is diameter-2-critical if its diameter is `2` and deleting any edge increases the
diameter. -/
def IsDiameterTwoCritical (G : SimpleGraph V) : Prop :=
  G.ediam = 2 ∧ ∀ e ∈ G.edgeSet, 2 < (G.deleteEdges {e}).ediam

/-- A matching of `G`: a finite set of edges of `G`, no two of which share a vertex. -/
def IsEdgeMatching (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧ ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ v ∈ e, v ∉ f

/-- A maximal matching of `G`: a matching to which no further edge of `G` can be added. -/
def IsMaximalEdgeMatching [DecidableEq V] (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  IsEdgeMatching G M ∧ ∀ e ∈ G.edgeSet, e ∉ M → ¬ IsEdgeMatching G (insert e M)

/-- Every two distinct vertices are adjacent or have a common neighbour. -/
def DiamLeTwo (G : SimpleGraph V) : Prop :=
  ∀ u v, u ≠ v → G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v

theorem diamLeTwo_iff_edist (G : SimpleGraph V) : DiamLeTwo G ↔ ∀ u v, G.edist u v ≤ 2 := by
  constructor
  · intro h u v
    by_cases huv : u = v
    · subst huv; simp
    rcases h u v huv with hadj | ⟨w, h1, h2⟩
    · calc G.edist u v ≤ (Walk.cons hadj Walk.nil).length := G.edist_le _
        _ ≤ 2 := by simp
    · calc G.edist u v ≤ (Walk.cons h1 (Walk.cons h2 Walk.nil)).length := G.edist_le _
        _ = 2 := by simp
  · intro h u v huv
    have hne : G.edist u v ≠ ⊤ := ne_top_of_le_ne_top (by decide) (h u v)
    obtain ⟨p, hp⟩ := (reachable_of_edist_ne_top hne).exists_walk_length_eq_edist
    have hlen : p.length ≤ 2 := by
      have := h u v
      rw [← hp] at this
      exact_mod_cast this
    rcases p with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, p⟩⟩⟩
    · exact absurd rfl huv
    · exact Or.inl h1
    · exact Or.inr ⟨_, h1, h2⟩
    · simp at hlen

theorem ediam_le_two_iff (G : SimpleGraph V) : G.ediam ≤ 2 ↔ DiamLeTwo G := by
  rw [ediam_le_iff, diamLeTwo_iff_edist]

/-- The elementary form of diameter-2-criticality used in the proofs. -/
def IsCritical (G : SimpleGraph V) : Prop :=
  DiamLeTwo G ∧ ∀ e ∈ G.edgeSet, ¬ DiamLeTwo (G.deleteEdges {e})

theorem IsDiameterTwoCritical.isCritical {G : SimpleGraph V} (h : IsDiameterTwoCritical G) :
    IsCritical G := by
  refine ⟨(ediam_le_two_iff G).1 h.1.le, fun e he hd => ?_⟩
  have := (ediam_le_two_iff _).2 hd
  exact absurd (h.2 e he) (not_lt.2 this)

end MurtySimon

end

/-! ### Upstream module `MurtySimon/Basic.lean` -/

section
set_option relaxedAutoImplicit false
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-!
# Critical non-edges and the auxiliary graph

A non-edge `xy` is *critical* if `x` and `y` have exactly one common neighbour `u`; then
`(x, u, y)` is its *critical 2-path* (`IsMid G x y u`). Lemma 2.2 of Das–Fox: in a
diameter-2-critical graph every edge in a triangle lies on some critical 2-path
(`exists_onPath_of_triangle`).

Given a set `M` of edges, the auxiliary bipartite graph `𝓘'` of the paper has the edges of `G`
not in `M` on one side and the critical non-edges on the other, an edge `e` being joined to a
critical non-edge `f` when `e` lies on the critical 2-path of `f`. We build it on the whole of
`Sym2 V` (`aux G M`); every other element of `Sym2 V` is isolated. For `M = ∅` it is the graph
`𝓘` of the paper.
-/

namespace MurtySimon

open _root_.Finset _root_.SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- `u` is the unique common neighbour of the distinct nonadjacent vertices `x` and `y`: the
non-edge `xy` is critical with critical 2-path `(x, u, y)`. -/
def IsMid (x y u : V) : Prop :=
  x ≠ y ∧ ¬ G.Adj x y ∧ G.Adj x u ∧ G.Adj u y ∧ ∀ w, G.Adj x w → G.Adj w y → w = u

/-- A critical non-edge. -/
def IsCrit (f : Sym2 V) : Prop := ∃ x y u, f = s(x, y) ∧ IsMid G x y u

/-- `e` is an edge on the critical 2-path of the critical non-edge `f`. -/
def OnPath (e f : Sym2 V) : Prop := ∃ x y u, f = s(x, y) ∧ IsMid G x y u ∧ e = s(x, u)

/-- The auxiliary bipartite graph `𝓘'` of the paper (the graph `𝓘` for `M = ∅`), built on the
whole of `Sym2 V`. -/
def aux (M : Finset (Sym2 V)) : SimpleGraph (Sym2 V) :=
  SimpleGraph.fromRel fun e f => e ∉ M ∧ OnPath G e f

variable {G}

lemma IsMid.symm {x y u : V} (h : IsMid G x y u) : IsMid G y x u := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1.symm, fun h => h2 h.symm, h4.symm, h3.symm, fun w hw1 hw2 => h5 w hw2.symm hw1.symm⟩

lemma IsMid.unique {x y u u' : V} (h : IsMid G x y u) (h' : IsMid G x y u') : u' = u :=
  h.2.2.2.2 u' h'.2.2.1 h'.2.2.2.1

lemma IsMid.ne_left {x y u : V} (h : IsMid G x y u) : u ≠ x := h.2.2.1.ne'

lemma IsMid.ne_right {x y u : V} (h : IsMid G x y u) : u ≠ y := h.2.2.2.1.ne

lemma IsMid.unique_of_eq {x y x' y' u u' : V} (hf : s(x, y) = s(x', y')) (h : IsMid G x y u)
    (h' : IsMid G x' y' u') : u' = u := by
  rcases Sym2.eq_iff.1 hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h.unique h'
  · exact h.symm.unique h'

lemma IsMid.isCrit {x y u : V} (h : IsMid G x y u) : IsCrit G s(x, y) := ⟨x, y, u, rfl, h⟩

lemma IsCrit.not_mem_edgeSet {f : Sym2 V} (h : IsCrit G f) : f ∉ G.edgeSet := by
  obtain ⟨x, y, u, rfl, hm⟩ := h
  exact hm.2.1

lemma OnPath.mem_edgeSet {e f : Sym2 V} (h : OnPath G e f) : e ∈ G.edgeSet := by
  obtain ⟨x, y, u, -, hm, rfl⟩ := h
  exact hm.2.2.1

lemma OnPath.isCrit {e f : Sym2 V} (h : OnPath G e f) : IsCrit G f := by
  obtain ⟨x, y, u, rfl, hm, -⟩ := h
  exact hm.isCrit

lemma OnPath.ne {e f : Sym2 V} (h : OnPath G e f) : e ≠ f := by
  rintro rfl
  exact h.isCrit.not_mem_edgeSet h.mem_edgeSet

/-- The edges on the critical 2-path `(x, u, y)` are `xu` and `uy`. -/
lemma onPath_iff {x y u : V} (h : IsMid G x y u) {e : Sym2 V} :
    OnPath G e s(x, y) ↔ e = s(x, u) ∨ e = s(u, y) := by
  constructor
  · rintro ⟨x', y', u', hf, hm, rfl⟩
    have hu : u' = u := h.unique_of_eq hf hm
    subst hu
    rcases Sym2.eq_iff.1 hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr Sym2.eq_swap
  · rintro (rfl | rfl)
    · exact ⟨x, y, u, rfl, h, rfl⟩
    · exact ⟨y, x, u, Sym2.eq_swap, h.symm, Sym2.eq_swap⟩

lemma aux_adj {M : Finset (Sym2 V)} {e f : Sym2 V} :
    (aux G M).Adj e f ↔ (e ∉ M ∧ OnPath G e f) ∨ (f ∉ M ∧ OnPath G f e) := by
  rw [aux, fromRel_adj]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rintro rfl
    rcases h with h | h <;> exact h.2.ne rfl

lemma aux_mono {M N : Finset (Sym2 V)} (h : N ⊆ M) : aux G M ≤ aux G N := by
  intro e f hef
  rw [aux_adj] at hef ⊢
  rcases hef with hef | hef
  · exact Or.inl ⟨fun hN => hef.1 (h hN), hef.2⟩
  · exact Or.inr ⟨fun hN => hef.1 (h hN), hef.2⟩

/-- **Lemma 2.2.** In a diameter-2-critical graph, every edge in a triangle lies on some critical
2-path. -/
lemma exists_onPath_of_triangle (hG : IsCritical G) {x y w : V} (hxy : G.Adj x y)
    (hxw : G.Adj x w) (hwy : G.Adj w y) : ∃ f, OnPath G s(x, y) f := by
  have hnd := hG.2 s(x, y) hxy
  have hwx : w ≠ x := hxw.ne'
  have hwy' : w ≠ y := hwy.ne
  -- an edge through `w` is not `xy`
  have hw : ∀ p, s(p, w) ≠ s(x, y) := by
    intro p hp
    have : w ∈ s(x, y) := hp ▸ Sym2.mem_mk_right p w
    rcases Sym2.mem_iff.1 this with h | h
    · exact hwx h
    · exact hwy' h
  have hw' : ∀ p, s(w, p) ≠ s(x, y) := fun p => by rw [Sym2.eq_swap]; exact hw p
  have hdel : ∀ p q, (G.deleteEdges {s(x, y)}).Adj p q ↔ G.Adj p q ∧ s(p, q) ≠ s(x, y) := by
    intro p q; simp
  unfold DiamLeTwo at hnd
  push Not at hnd
  obtain ⟨a, b, hab, hnab, hcom⟩ := hnd
  simp only [hdel, not_and, not_not] at hnab hcom
  by_cases hadj : G.Adj a b
  · have he : s(a, b) = s(x, y) := hnab hadj
    exfalso
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hw' b (hcom w ⟨hxw, hw a⟩ hwy)
    · exact hw' b (hcom w ⟨hwy.symm, hw a⟩ hxw.symm)
  · obtain hab' | ⟨u, hau, hub⟩ := hG.1 a b hab
    · exact absurd hab' hadj
    -- every common neighbour uses the edge `xy`
    have huse : ∀ z, G.Adj a z → G.Adj z b → s(a, z) = s(x, y) ∨ s(z, b) = s(x, y) := by
      intro z hz1 hz2
      by_contra hcon
      push Not at hcon
      exact hcon.2 (hcom z ⟨hz1, hcon.1⟩ hz2)
    have huniq : ∀ z, G.Adj a z → G.Adj z b → z = u := by
      intro z hz1 hz2
      rcases huse z hz1 hz2 with h1 | h1 <;> rcases huse u hau hub with h2 | h2
      · exact Sym2.congr_right.1 (h1.trans h2.symm)
      · rcases Sym2.eq_iff.1 (h1.trans h2.symm) with ⟨h, -⟩ | ⟨-, h⟩
        · exact absurd (h ▸ hau) (G.loopless.irrefl u)
        · exact h
      · rcases Sym2.eq_iff.1 (h1.trans h2.symm) with ⟨h, -⟩ | ⟨h, -⟩
        · exact absurd h.symm (hz1.ne)
        · exact h
      · exact Sym2.congr_left.1 (h1.trans h2.symm)
    have hm : IsMid G a b u := ⟨hab, hadj, hau, hub, huniq⟩
    refine ⟨s(a, b), (onPath_iff hm).2 ?_⟩
    rcases huse u hau hub with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm

end MurtySimon

end

/-! ### Upstream module `MurtySimon/Components.lean` -/

section
set_option relaxedAutoImplicit false
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-!
# Counting in the components of the auxiliary graph (Lemma 2.4)

For a set `M` of edges, `Lt G M` is the left side of `𝓘'` (edges of `G` outside `M`) and `Rt G`
its right side (critical non-edges). For a connected component `C` of `aux G M` with `a` left and
`b` right vertices (`cA`, `cB`) we prove Lemma 2.4 of Das–Fox: `a ≤ b + 1`, and when `a = b + 1`
every right vertex of `C` has degree two; if moreover `a ≥ 2`, then `C` has two distinct left
vertices of degree one (the leaves of the tree `C`).
-/

namespace MurtySimon

open _root_.Finset _root_.SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

noncomputable section

variable (G) in
/-- The critical non-edges: the right side of the auxiliary graph. -/
def Rt : Finset (Sym2 V) := univ.filter (IsCrit G)

variable (G) in
/-- The edges of `G` outside `M`: the left side of the auxiliary graph. -/
def Lt (M : Finset (Sym2 V)) : Finset (Sym2 V) := univ.filter fun e => e ∈ G.edgeSet ∧ e ∉ M

variable (G) in
/-- The number of left vertices of a component. -/
def cA (M : Finset (Sym2 V)) (C : (aux G M).ConnectedComponent) : ℕ :=
  #((Lt G M).filter fun e => (aux G M).connectedComponentMk e = C)

variable (G) in
/-- The number of right vertices of a component. -/
def cB (M : Finset (Sym2 V)) (C : (aux G M).ConnectedComponent) : ℕ :=
  #((Rt G).filter fun f => (aux G M).connectedComponentMk f = C)

lemma mem_Rt {f : Sym2 V} : f ∈ Rt G ↔ IsCrit G f := by simp [Rt]

lemma mem_Lt {M : Finset (Sym2 V)} {e : Sym2 V} : e ∈ Lt G M ↔ e ∈ G.edgeSet ∧ e ∉ M := by
  simp [Lt]

lemma not_mem_Rt_of_mem_Lt {M : Finset (Sym2 V)} {e : Sym2 V} (h : e ∈ Lt G M) : e ∉ Rt G :=
  fun h' => (mem_Rt.1 h').not_mem_edgeSet (mem_Lt.1 h).1

lemma aux_adj_cases {M : Finset (Sym2 V)} {e f : Sym2 V} (h : (aux G M).Adj e f) :
    (e ∈ Lt G M ∧ f ∈ Rt G ∧ OnPath G e f) ∨ (f ∈ Lt G M ∧ e ∈ Rt G ∧ OnPath G f e) := by
  rcases aux_adj.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨mem_Lt.2 ⟨h2.mem_edgeSet, h1⟩, mem_Rt.2 h2.isCrit, h2⟩
  · exact Or.inr ⟨mem_Lt.2 ⟨h2.mem_edgeSet, h1⟩, mem_Rt.2 h2.isCrit, h2⟩

/-- The neighbours of a right vertex `xy` with critical 2-path `(x, u, y)` are the edges of the
path outside `M`. -/
lemma mem_neighborFinset_right {M : Finset (Sym2 V)} {x y u : V} (h : IsMid G x y u)
    {e : Sym2 V} : e ∈ (aux G M).neighborFinset s(x, y) ↔ (e = s(x, u) ∨ e = s(u, y)) ∧ e ∉ M := by
  rw [mem_neighborFinset, aux_adj]
  constructor
  · rintro (⟨-, h'⟩ | ⟨h1, h2⟩)
    · exact absurd h'.mem_edgeSet h.2.1
    · exact ⟨(onPath_iff h).1 h2, h1⟩
  · rintro ⟨h1, h2⟩
    exact Or.inr ⟨h2, (onPath_iff h).2 h1⟩

lemma card_neighborFinset_right_le {M : Finset (Sym2 V)} {f : Sym2 V} (hf : f ∈ Rt G) :
    #((aux G M).neighborFinset f) ≤ 2 := by
  obtain ⟨x, y, u, rfl, h⟩ := mem_Rt.1 hf
  calc #((aux G M).neighborFinset s(x, y)) ≤ #({s(x, u), s(u, y)} : Finset (Sym2 V)) := by
        apply card_le_card
        intro e he
        rcases ((mem_neighborFinset_right h).1 he).1 with rfl | rfl <;> simp
    _ ≤ 2 := card_le_two

lemma exists_adj_of_reachable {W : Type*} {H : SimpleGraph W} {v w : W} (h : H.Reachable v w)
    (hne : v ≠ w) : ∃ z, H.Adj v z := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => exact absurd rfl hne
  | cons h _ => exact ⟨_, h⟩

/-- **Lemma 2.4** of Das–Fox, in counting form. -/
theorem comp_count (M : Finset (Sym2 V)) (C : (aux G M).ConnectedComponent) :
    cA G M C ≤ cB G M C + 1 ∧
    (cA G M C = cB G M C + 1 →
      (∀ f ∈ Rt G, (aux G M).connectedComponentMk f = C →
        #((aux G M).neighborFinset f) = 2) ∧
      (2 ≤ cA G M C → ∃ l₁ ∈ Lt G M, ∃ l₂ ∈ Lt G M, l₁ ≠ l₂ ∧
        (aux G M).connectedComponentMk l₁ = C ∧ (aux G M).connectedComponentMk l₂ = C ∧
        #((aux G M).neighborFinset l₁) = 1 ∧ #((aux G M).neighborFinset l₂) = 1)) := by
  set LC := (Lt G M).filter fun e => (aux G M).connectedComponentMk e = C with hLC
  set RC := (Rt G).filter fun f => (aux G M).connectedComponentMk f = C with hRC
  have hA : cA G M C = #LC := rfl
  have hB : cB G M C = #RC := rfl
  rw [hA, hB]
  have hR2 : ∀ f ∈ RC, #((aux G M).neighborFinset f) ≤ 2 := fun f hf =>
    card_neighborFinset_right_le (mem_filter.1 hf).1
  have hRsub : ∀ f ∈ RC, (aux G M).neighborFinset f ⊆ LC := by
    intro f hf z hz
    rw [mem_neighborFinset] at hz
    obtain ⟨hf1, hf2⟩ := mem_filter.1 hf
    refine mem_filter.2 ⟨?_, ?_⟩
    · rcases aux_adj_cases hz with h | h
      · exact absurd h.1 (fun h' => not_mem_Rt_of_mem_Lt h' hf1)
      · exact h.1
    · rw [← hf2]; exact (ConnectedComponent.connectedComponentMk_eq_of_adj hz).symm
  have hLsub : ∀ e ∈ LC, (aux G M).neighborFinset e ⊆ RC := by
    intro e he z hz
    rw [mem_neighborFinset] at hz
    obtain ⟨he1, he2⟩ := mem_filter.1 he
    refine mem_filter.2 ⟨?_, ?_⟩
    · rcases aux_adj_cases hz with h | h
      · exact h.2.1
      · exact absurd h.2.1 (not_mem_Rt_of_mem_Lt he1)
    · rw [← he2]; exact (ConnectedComponent.connectedComponentMk_eq_of_adj hz).symm
  have hsum : ∑ e ∈ LC, #((aux G M).neighborFinset e) = ∑ f ∈ RC, #((aux G M).neighborFinset f) := by
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := LC) (t := RC) (r := (aux G M).Adj)
    have e1 : ∀ e ∈ LC, #(bipartiteAbove (aux G M).Adj RC e) = #((aux G M).neighborFinset e) := by
      intro e he
      congr 1
      ext z
      simp only [bipartiteAbove, mem_filter, mem_neighborFinset]
      exact ⟨fun h => h.2, fun h => ⟨hLsub e he (by simpa using h), h⟩⟩
    have e2 : ∀ f ∈ RC, #(bipartiteBelow (aux G M).Adj LC f) = #((aux G M).neighborFinset f) := by
      intro f hf
      congr 1
      ext z
      simp only [bipartiteBelow, mem_filter, mem_neighborFinset]
      exact ⟨fun h => h.2.symm, fun h => ⟨hRsub f hf (by simpa using h), h.symm⟩⟩
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2] at h
    exact h
  -- the key inequality `a + b ≤ e(C) + 1 ≤ ∑_{f ∈ RC} deg f + 1`
  have hkey : #LC + #RC ≤ ∑ f ∈ RC, #((aux G M).neighborFinset f) + 1 := by
    by_cases hS : (LC ∪ RC).Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty, union_eq_empty] at hS
      rw [hS.1, hS.2]; simp
    obtain ⟨w, hw⟩ := hS
    have hwC : (aux G M).connectedComponentMk w = C := by
      rcases mem_union.1 hw with h | h <;> exact (mem_filter.1 h).2
    have hwLR : w ∈ Lt G M ∨ w ∈ Rt G := by
      rcases mem_union.1 hw with h | h
      · exact Or.inl (mem_filter.1 h).1
      · exact Or.inr (mem_filter.1 h).1
    have hall : ∀ v, (aux G M).connectedComponentMk v = C → v ∈ LC ∪ RC := by
      intro v hv
      have hvLR : v ∈ Lt G M ∨ v ∈ Rt G := by
        by_cases hvw : v = w
        · rw [hvw]; exact hwLR
        obtain ⟨z, hz⟩ := exists_adj_of_reachable
          (ConnectedComponent.exact (hv.trans hwC.symm)) hvw
        rcases aux_adj_cases hz with h | h
        · exact Or.inl h.1
        · exact Or.inr h.2.1
      rcases hvLR with h | h
      · exact mem_union_left _ (mem_filter.2 ⟨h, hv⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨h, hv⟩)
    have hdisj : Disjoint LC RC := by
      rw [Finset.disjoint_left]
      intro e he he'
      exact not_mem_Rt_of_mem_Lt (mem_filter.1 he).1 (mem_filter.1 he').1
    have hcard : Nat.card C = #LC + #RC := by
      rw [← card_union_of_disjoint hdisj, Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext v
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro hv; exact hall v hv
      · intro hv
        rcases mem_union.1 hv with h | h <;> exact (mem_filter.1 h).2
    have hconn := C.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
    set T := RC.biUnion fun f => ((aux G M).neighborFinset f).image fun e => s(f, e) with hT
    have hTle : #T ≤ ∑ f ∈ RC, #((aux G M).neighborFinset f) :=
      card_biUnion_le.trans (sum_le_sum fun f _ => card_image_le)
    have hmem : ∀ e ∈ C.toSimpleGraph.edgeSet, Sym2.map Subtype.val e ∈ T := by
      intro e he
      induction e using Sym2.ind with
      | h a b =>
        rw [mem_edgeSet] at he
        have hab : (aux G M).Adj a.1 b.1 := he
        have ha : (aux G M).connectedComponentMk a.1 = C := a.2
        have hb : (aux G M).connectedComponentMk b.1 = C := b.2
        simp only [Sym2.map_mk, hT, mem_biUnion, mem_image, mem_neighborFinset]
        rcases aux_adj_cases hab with h | h
        · exact ⟨b.1, mem_filter.2 ⟨h.2.1, hb⟩, a.1, hab.symm, Sym2.eq_swap⟩
        · exact ⟨a.1, mem_filter.2 ⟨h.2.1, ha⟩, b.1, hab, rfl⟩
    have hedge : Nat.card C.toSimpleGraph.edgeSet ≤ #T := by
      have hinj : Function.Injective fun e : C.toSimpleGraph.edgeSet =>
          (⟨Sym2.map Subtype.val e.1, hmem e.1 e.2⟩ : (T : Set (Sym2 (Sym2 V)))) := by
        intro e₁ e₂ h
        apply Subtype.ext
        exact Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h)
      calc Nat.card C.toSimpleGraph.edgeSet ≤ Nat.card (T : Set (Sym2 (Sym2 V))) :=
            Nat.card_le_card_of_injective _ hinj
        _ = #T := by simp
    omega
  have hsumle : ∑ f ∈ RC, #((aux G M).neighborFinset f) ≤ 2 * #RC := by
    calc ∑ f ∈ RC, #((aux G M).neighborFinset f) ≤ ∑ _f ∈ RC, 2 := sum_le_sum hR2
      _ = 2 * #RC := by rw [sum_const, smul_eq_mul, mul_comm]
  refine ⟨by omega, fun heq => ⟨?_, ?_⟩⟩
  · -- every right vertex of `C` has degree exactly two
    intro f hf hfC
    have hfRC : f ∈ RC := mem_filter.2 ⟨hf, hfC⟩
    by_contra hne
    have hlt : #((aux G M).neighborFinset f) < 2 := lt_of_le_of_ne (hR2 f hfRC) hne
    have : ∑ g ∈ RC, #((aux G M).neighborFinset g) < ∑ _g ∈ RC, 2 :=
      sum_lt_sum hR2 ⟨f, hfRC, hlt⟩
    rw [sum_const, smul_eq_mul] at this
    omega
  · -- two leaves
    intro h2
    have hsumL : ∑ e ∈ LC, #((aux G M).neighborFinset e) + 2 = 2 * #LC := by omega
    -- every left vertex has a neighbour
    have hpos : ∀ e ∈ LC, 1 ≤ #((aux G M).neighborFinset e) := by
      intro e he
      obtain ⟨e', he', hne⟩ : ∃ e' ∈ LC, e' ≠ e := by
        by_contra hcon
        push Not at hcon
        have : LC ⊆ {e} := fun z hz => mem_singleton.2 (hcon z hz)
        have := card_le_card this
        simp at this
        omega
      obtain ⟨z, hz⟩ := exists_adj_of_reachable
        (ConnectedComponent.exact ((mem_filter.1 he).2.trans (mem_filter.1 he').2.symm))
        hne.symm
      exact card_pos.2 ⟨z, (mem_neighborFinset _ _ _).2 hz⟩
    set K := LC.filter fun e => #((aux G M).neighborFinset e) = 1 with hK
    have hKcard : 2 ≤ #K := by
      by_contra hcon
      push Not at hcon
      have hge : ∀ e ∈ LC, (if e ∈ K then 1 else 2) ≤ #((aux G M).neighborFinset e) := by
        intro e he
        split_ifs with hk
        · exact hpos e he
        · have h1 := hpos e he
          have : #((aux G M).neighborFinset e) ≠ 1 := fun h => hk (mem_filter.2 ⟨he, h⟩)
          omega
      have hs := sum_le_sum hge
      have hKsub : K ⊆ LC := filter_subset _ _
      have hKsum : #K = ∑ e ∈ LC, (if e ∈ K then 1 else 0) := by
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hKsub, card_eq_sum_ones]
      have hite : ∑ e ∈ LC, (if e ∈ K then 1 else 2) + #K = ∑ _e ∈ LC, 2 := by
        rw [hKsum, ← sum_add_distrib]
        exact sum_congr rfl fun e _ => by split_ifs <;> rfl
      rw [sum_const, smul_eq_mul] at hite
      omega
    obtain ⟨l₁, hl₁, l₂, hl₂, hne⟩ := one_lt_card.1 hKcard
    obtain ⟨hl₁L, hl₁d⟩ := mem_filter.1 hl₁
    obtain ⟨hl₂L, hl₂d⟩ := mem_filter.1 hl₂
    exact ⟨l₁, (mem_filter.1 hl₁L).1, l₂, (mem_filter.1 hl₂L).1, hne, (mem_filter.1 hl₁L).2,
      (mem_filter.1 hl₂L).2, hl₁d, hl₂d⟩

end

end MurtySimon

end

/-! ### Upstream module `MurtySimon/Bound.lean` -/

section
set_option relaxedAutoImplicit false
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-!
# Switch exits and the bound `|E(G) \ M| ≤ |non-edges|` (Section 2 of Das–Fox)

For a maximal matching `M`, a *switch exit* is an ordered pair `(x, y)` such that `xy` is a
noncritical non-edge, `x` is covered by `M` with partner `x* = mate M x`, and `x*y` is a vertex of
the auxiliary graph `𝓘'` (`IsExit`); it belongs to the component of `x*y` (`compOf`). We give the
exit weight `2` if `y` is uncovered (a *safe* exit) and `1` otherwise (`wt`). This is the bipartite
multigraph `𝓙` of the paper, read from the exits: every noncritical non-edge receives total weight
at most `2` (Lemma 2.7), and every left-lopsided component receives weight at least `2`
(Lemmas 2.10 and 2.11, Corollary 2.12). With Lemma 2.4 this gives Lemma 1.2 (`card_Lt_le`) and
the conditions of Corollary 2.14 in the equality case (`eq_case_conditions`).
-/

namespace MurtySimon

open _root_.Finset _root_.SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

noncomputable section

/-! ### Matchings -/

/-- `x` is covered by `M`. -/
def Covered (M : Finset (Sym2 V)) (x : V) : Prop := ∃ y, s(x, y) ∈ M

/-- The partner of `x` in `M` (`x` itself if `x` is uncovered). -/
def mate (M : Finset (Sym2 V)) (x : V) : V := if h : ∃ y, s(x, y) ∈ M then h.choose else x

variable {M : Finset (Sym2 V)}

lemma mate_spec {x : V} (h : Covered M x) : s(x, mate M x) ∈ M := by
  have h' : ∃ y, s(x, y) ∈ M := h
  rw [mate, dif_pos h']; exact h'.choose_spec

lemma IsEdgeMatching.eq_of_mem (hM : IsEdgeMatching G M) {x y z : V} (h1 : s(x, y) ∈ M)
    (h2 : s(x, z) ∈ M) : y = z := by
  by_contra hyz
  have hne : s(x, y) ≠ s(x, z) := fun h => hyz (Sym2.congr_right.1 h)
  exact hM.2 _ h1 _ h2 hne x (Sym2.mem_mk_left x y) (Sym2.mem_mk_left x z)

lemma IsEdgeMatching.mate_eq (hM : IsEdgeMatching G M) {x y : V} (h : s(x, y) ∈ M) :
    mate M x = y :=
  hM.eq_of_mem (mate_spec ⟨y, h⟩) h

lemma IsEdgeMatching.mate_mate (hM : IsEdgeMatching G M) {x : V} (h : Covered M x) :
    mate M (mate M x) = x :=
  hM.mate_eq (Sym2.eq_swap ▸ mate_spec h)

lemma covered_mate {x : V} (h : Covered M x) : Covered M (mate M x) :=
  ⟨x, Sym2.eq_swap ▸ mate_spec h⟩

lemma IsEdgeMatching.adj_mate (hM : IsEdgeMatching G M) {x : V} (h : Covered M x) :
    G.Adj x (mate M x) :=
  hM.1 _ (mate_spec h)

lemma IsEdgeMatching.mate_ne (hM : IsEdgeMatching G M) {x : V} (h : Covered M x) :
    mate M x ≠ x :=
  (hM.adj_mate h).ne'

lemma IsMaximalEdgeMatching.covered (hmax : IsMaximalEdgeMatching G M) {a b : V}
    (hab : G.Adj a b) (h : s(a, b) ∉ M) : Covered M a ∨ Covered M b := by
  by_contra hcon
  push Not at hcon
  obtain ⟨ha, hb⟩ := hcon
  have hcov : ∀ v, ∀ f ∈ M, v ∈ f → Covered M v := by
    intro v f hf hv
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hv
    exact ⟨w, hf⟩
  have hab' : ∀ v ∈ s(a, b), ¬ Covered M v := by
    intro v hv
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · exact ha
    · exact hb
  apply hmax.2 s(a, b) hab h
  refine ⟨fun e he => ?_, fun e he f hf hef v hve hvf => ?_⟩
  · rcases mem_insert.1 he with rfl | he
    · exact hab
    · exact hmax.1.1 e he
  · rcases mem_insert.1 he with rfl | he <;> rcases mem_insert.1 hf with rfl | hf
    · exact hef rfl
    · exact hab' v hve (hcov v f hf hvf)
    · exact hab' v hvf (hcov v e he hve)
    · exact hmax.1.2 e he f hf hef v hve hvf

/-! ### Critical non-edges, oriented -/

lemma IsCrit.exists_mid {x y : V} (h : IsCrit G s(x, y)) : ∃ u, IsMid G x y u := by
  obtain ⟨x', y', u, hf, hm⟩ := h
  rcases Sym2.eq_iff.1 hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨u, hm⟩
  · exact ⟨u, hm.symm⟩

/-- A non-edge with a common neighbour `w` is critical iff `w` is its unique common neighbour. -/
lemma isMid_of_isCrit {x y w : V} (h : IsCrit G s(x, y)) (hxw : G.Adj x w) (hwy : G.Adj w y) :
    IsMid G x y w := by
  obtain ⟨u, hu⟩ := h.exists_mid
  have := hu.2.2.2.2 w hxw hwy
  subst this
  exact hu

/-! ### Switch exits -/

variable (G M) in
/-- The noncritical non-edges. -/
def Nc : Finset (Sym2 V) := univ.filter fun f => f ∈ Gᶜ.edgeSet ∧ ¬ IsCrit G f

variable (G M) in
/-- `(x, y)` is a switch exit: `xy` is a noncritical non-edge, `x` is covered and `x*y` is a
vertex of `𝓘'`. -/
def IsExit (p : V × V) : Prop :=
  s(p.1, p.2) ∈ Gᶜ.edgeSet ∧ ¬ IsCrit G s(p.1, p.2) ∧ Covered M p.1 ∧
    s(mate M p.1, p.2) ∈ Lt G M ∪ Rt G

variable (G M) in
/-- The set of switch exits. -/
def exits : Finset (V × V) := univ.filter (IsExit G M)

variable (G M) in
/-- The component of `𝓘'` to which a switch exit belongs. -/
def compOf (p : V × V) : (aux G M).ConnectedComponent :=
  (aux G M).connectedComponentMk s(mate M p.1, p.2)

variable (M) in
/-- The weight of a switch exit: `2` for a safe exit, `1` otherwise. -/
def wt (p : V × V) : ℕ := if Covered M p.2 then 1 else 2

lemma one_le_wt (p : V × V) : 1 ≤ wt M p := by unfold wt; split_ifs <;> omega

/-- **Lemma 2.7.** Each noncritical non-edge receives total weight at most `2`. -/
lemma sum_wt_le : ∑ p ∈ exits G M, wt M p ≤ 2 * #(Nc G) := by
  have hmaps : ∀ p ∈ exits G M, s(p.1, p.2) ∈ Nc G := by
    intro p hp
    obtain ⟨h1, h2, -, -⟩ := (mem_filter.1 hp).2
    exact mem_filter.2 ⟨mem_univ _, h1, h2⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  calc ∑ f ∈ Nc G, ∑ p ∈ (exits G M).filter (fun p => s(p.1, p.2) = f), wt M p
      ≤ ∑ _f ∈ Nc G, 2 := by
        apply sum_le_sum
        intro f hf
        induction f using Sym2.ind with
        | h x y =>
          have hxy : x ≠ y := by
            have := (mem_filter.1 hf).2.1
            rw [mem_edgeSet, compl_adj] at this
            exact this.1
          have hsub : (exits G M).filter (fun p => s(p.1, p.2) = s(x, y)) ⊆
              ({(x, y), (y, x)} : Finset (V × V)).filter (· ∈ exits G M) := by
            intro p hp
            obtain ⟨hpX, hpf⟩ := mem_filter.1 hp
            refine mem_filter.2 ⟨?_, hpX⟩
            rcases Sym2.eq_iff.1 hpf with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · simp [Prod.ext_iff, h1, h2]
            · simp [Prod.ext_iff, h1, h2]
          refine (sum_le_sum_of_subset hsub).trans ?_
          have hne : (x, y) ≠ (y, x) := fun h => hxy (Prod.ext_iff.1 h).1
          rw [sum_filter, sum_pair hne]
          simp only [exits, mem_filter, mem_univ, true_and, IsExit, wt]
          by_cases hx : Covered M x <;> by_cases hy : Covered M y <;> simp [hx, hy] <;>
            split_ifs <;> omega
    _ = 2 * #(Nc G) := by rw [sum_const, smul_eq_mul, mul_comm]

/-- The total weight of the exits of a component. -/
def compWt (C : (aux G M).ConnectedComponent) : ℕ :=
  ∑ p ∈ (exits G M).filter (fun p => compOf G M p = C), wt M p

lemma two_le_compWt_of_safe {C : (aux G M).ConnectedComponent} {p : V × V}
    (hp : p ∈ exits G M) (hpC : compOf G M p = C) (hs : ¬ Covered M p.2) : 2 ≤ compWt C := by
  have : wt M p = 2 := by simp [wt, hs]
  rw [← this]
  exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨hp, hpC⟩)

lemma two_le_compWt_of_two {C : (aux G M).ConnectedComponent} {p q : V × V}
    (hp : p ∈ exits G M) (hpC : compOf G M p = C) (hq : q ∈ exits G M) (hqC : compOf G M q = C)
    (hpq : p ≠ q) : 2 ≤ compWt C := by
  have hsub : ({p, q} : Finset (V × V)) ⊆ (exits G M).filter (fun p => compOf G M p = C) := by
    intro r hr
    rcases mem_insert.1 hr with rfl | hr
    · exact mem_filter.2 ⟨hp, hpC⟩
    · rw [mem_singleton.1 hr]; exact mem_filter.2 ⟨hq, hqC⟩
  calc 2 ≤ wt M p + wt M q := by have := one_le_wt (M := M) p; have := one_le_wt (M := M) q; omega
    _ = ∑ r ∈ ({p, q} : Finset (V × V)), wt M r := (sum_pair hpq).symm
    _ ≤ compWt C := sum_le_sum_of_subset hsub

lemma one_le_compWt {C : (aux G M).ConnectedComponent} {p : V × V}
    (hp : p ∈ exits G M) (hpC : compOf G M p = C) : 1 ≤ compWt C :=
  (one_le_wt p).trans (single_le_sum (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨hp, hpC⟩))

/-- A switch exit `p` *recovers* the edge `ℓ`: either `x*y = ℓ`, or `x*y` is a critical non-edge
`zy` with critical 2-path `(z, u, y)` and `ℓ = uy`. -/
def Recovers (p : V × V) (ℓ : Sym2 V) : Prop :=
  s(mate M p.1, p.2) = ℓ ∨
    ∃ z u, s(mate M p.1, p.2) = s(z, p.2) ∧ IsMid G z p.2 u ∧ ℓ = s(u, p.2)

lemma Recovers.unique {p : V × V} {ℓ₁ ℓ₂ : Sym2 V} (h₁ : Recovers (G := G) (M := M) p ℓ₁)
    (h₂ : Recovers (G := G) (M := M) p ℓ₂) (hℓ₁ : ℓ₁ ∈ G.edgeSet) (hℓ₂ : ℓ₂ ∈ G.edgeSet) :
    ℓ₁ = ℓ₂ := by
  rcases h₁ with h₁ | ⟨z₁, u₁, hz₁, hm₁, rfl⟩ <;> rcases h₂ with h₂ | ⟨z₂, u₂, hz₂, hm₂, rfl⟩
  · exact h₁.symm.trans h₂
  · have : s(z₂, p.2) ∈ G.edgeSet := by rw [← hz₂, h₁]; exact hℓ₁
    exact absurd this hm₂.2.1
  · have : s(z₁, p.2) ∈ G.edgeSet := by rw [← hz₁, h₂]; exact hℓ₂
    exact absurd this hm₁.2.1
  · have hz : z₁ = z₂ := Sym2.congr_left.1 (hz₁.symm.trans hz₂)
    subst hz
    rw [hm₁.unique hm₂]

/-! ### Left-lopsided components have weight at least two -/

section Lopsided

variable (hM : IsEdgeMatching G M) {C : (aux G M).ConnectedComponent}
  (hC : cA G M C = cB G M C + 1)
include hM hC

/-- **Lemma 2.9.** Switching a left vertex of a left-lopsided component gives a noncritical
non-edge, hence a switch exit. -/
lemma exit_of_left {a b : V} (ha : Covered M a) (hab : a ≠ b) (hnadj : ¬ G.Adj a b)
    (hL : s(mate M a, b) ∈ Lt G M) (hLC : (aux G M).connectedComponentMk s(mate M a, b) = C) :
    (a, b) ∈ exits G M ∧ compOf G M (a, b) = C := by
  refine ⟨mem_filter.2 ⟨mem_univ _, ?_, ?_, ha, mem_union_left _ hL⟩, hLC⟩
  · rw [mem_edgeSet, compl_adj]; exact ⟨hab, hnadj⟩
  · intro hcrit
    have hmid : IsMid G a b (mate M a) := isMid_of_isCrit hcrit (hM.adj_mate ha) (mem_Lt.1 hL).1
    -- the critical non-edge `ab` has only one neighbour in `𝓘'`
    have hdeg := (comp_count M C).2 hC |>.1 s(a, b) (mem_Rt.2 hcrit) (by
      rw [← hLC]
      apply ConnectedComponent.connectedComponentMk_eq_of_adj
      rw [aux_adj]
      exact Or.inr ⟨(mem_Lt.1 hL).2, (onPath_iff hmid).2 (Or.inr rfl)⟩)
    have hsub : (aux G M).neighborFinset s(a, b) ⊆ {s(mate M a, b)} := by
      intro e he
      obtain ⟨h1 | h1, h2⟩ := (mem_neighborFinset_right hmid).1 he
      · exact absurd (h1 ▸ mate_spec ha) h2
      · exact mem_singleton.2 h1
    have := card_le_card hsub
    rw [card_singleton] at this
    omega

/-- **Lemma 2.10.** A component consisting of a single left vertex has a safe switch exit or two
switch exits. -/
lemma two_le_compWt_single (hmax : IsMaximalEdgeMatching G M) (hG : IsCritical G)
    (h1 : cA G M C = 1) : 2 ≤ compWt C := by
  have hB : cB G M C = 0 := by omega
  obtain ⟨e, he⟩ := card_eq_one.1 h1
  have hmem : e ∈ (Lt G M).filter fun e => (aux G M).connectedComponentMk e = C := by
    rw [he]; exact mem_singleton_self e
  have heL : e ∈ Lt G M := (mem_filter.1 hmem).1
  have heC : (aux G M).connectedComponentMk e = C := (mem_filter.1 hmem).2
  -- `e` has no neighbours in `𝓘'`
  have hnb : ∀ f, ¬ (aux G M).Adj e f := by
    intro f hf
    have hfR : f ∈ Rt G := by
      rcases aux_adj_cases hf with h | h
      · exact h.2.1
      · exact absurd h.2.1 (not_mem_Rt_of_mem_Lt heL)
    have hfC : (aux G M).connectedComponentMk f = C :=
      (ConnectedComponent.connectedComponentMk_eq_of_adj hf).symm.trans heC
    have : f ∈ (Rt G).filter fun f => (aux G M).connectedComponentMk f = C :=
      mem_filter.2 ⟨hfR, hfC⟩
    have h0 : cB G M C = #((Rt G).filter fun f => (aux G M).connectedComponentMk f = C) := rfl
    rw [hB] at h0
    exact absurd (h0 ▸ card_pos.2 ⟨f, this⟩ : 0 < 0) (lt_irrefl 0)
  induction e using Sym2.ind with
  | h x y =>
    obtain ⟨hxy, hxyM⟩ := mem_Lt.1 heL
    rw [mem_edgeSet] at hxy
    -- from a covered endpoint we get a switch exit
    have key : ∀ a b, s(a, b) = s(x, y) → Covered M a →
        (mate M a, b) ∈ exits G M ∧ compOf G M (mate M a, b) = C := by
      intro a b hab ha
      have hadj : G.Adj a b := by rw [← mem_edgeSet, hab]; exact hxy
      have habM : s(a, b) ∉ M := hab ▸ hxyM
      have hne : mate M a ≠ b := fun h => habM (h ▸ mate_spec ha)
      have hnadj : ¬ G.Adj (mate M a) b := by
        intro h'
        obtain ⟨f, hf⟩ := exists_onPath_of_triangle hG hadj (hM.adj_mate ha) h'
        exact hnb f (hab ▸ aux_adj.2 (Or.inl ⟨habM, hf⟩))
      have hmm : mate M (mate M a) = a := hM.mate_mate ha
      exact exit_of_left hM hC (covered_mate ha) hne hnadj (by rw [hmm, hab]; exact heL)
        (by rw [hmm, hab]; exact heC)
    rcases hmax.covered hxy hxyM with hx | hy
    · obtain ⟨hp, hpC⟩ := key x y rfl hx
      by_cases hy : Covered M y
      · obtain ⟨hq, hqC⟩ := key y x Sym2.eq_swap hy
        refine two_le_compWt_of_two hp hpC hq hqC ?_
        intro h
        exact hxy.ne (Prod.ext_iff.1 h).2.symm
      · exact two_le_compWt_of_safe hp hpC hy
    · obtain ⟨hp, hpC⟩ := key y x Sym2.eq_swap hy
      by_cases hx : Covered M x
      · obtain ⟨hq, hqC⟩ := key x y rfl hx
        refine two_le_compWt_of_two hp hpC hq hqC ?_
        intro h
        exact hxy.ne (Prod.ext_iff.1 h).2
      · exact two_le_compWt_of_safe hp hpC hx

/-- The analysis of one leaf in the proof of **Lemma 2.11**: either the component has weight at
least two, or the leaf produces a switch exit from which the leaf can be recovered. -/
lemma leaf_analysis (hmax : IsMaximalEdgeMatching G M) {ℓ : Sym2 V} (hℓL : ℓ ∈ Lt G M)
    (hℓC : (aux G M).connectedComponentMk ℓ = C) (hℓd : #((aux G M).neighborFinset ℓ) = 1) :
    2 ≤ compWt C ∨ ∃ p ∈ exits G M, compOf G M p = C ∧ Recovers (G := G) (M := M) p ℓ := by
  obtain ⟨f, hf⟩ := card_eq_one.1 hℓd
  have hℓf : (aux G M).Adj ℓ f := (mem_neighborFinset _ _ _).1 (hf ▸ mem_singleton_self f)
  have hnbr : ∀ g, (aux G M).Adj ℓ g → g = f := fun g hg =>
    mem_singleton.1 (hf ▸ (mem_neighborFinset _ _ _).2 hg)
  have hfC : (aux G M).connectedComponentMk f = C :=
    (ConnectedComponent.connectedComponentMk_eq_of_adj hℓf).symm.trans hℓC
  have hon : OnPath G ℓ f := by
    rcases aux_adj_cases hℓf with h | h
    · exact h.2.2
    · exact absurd h.2.1 (not_mem_Rt_of_mem_Lt hℓL)
  -- orient the critical 2-path as `(x, u, y)` with `ℓ = uy`
  obtain ⟨x, y, u, rfl, hm, hℓ⟩ : ∃ x y u, f = s(x, y) ∧ IsMid G x y u ∧ ℓ = s(u, y) := by
    obtain ⟨x, y, u, rfl, hm, rfl⟩ := hon
    exact ⟨y, x, u, Sym2.eq_swap, hm.symm, Sym2.eq_swap⟩
  subst hℓ
  have hfR : s(x, y) ∈ Rt G := mem_Rt.2 hm.isCrit
  -- both edges of the critical 2-path lie in `𝓘'`
  have hdeg := (comp_count M C).2 hC |>.1 s(x, y) hfR hfC
  have hxuM : s(x, u) ∉ M := by
    intro hin
    have hsub : (aux G M).neighborFinset s(x, y) ⊆ {s(u, y)} := by
      intro e he
      obtain ⟨h1 | h1, h2⟩ := (mem_neighborFinset_right hm).1 he
      · exact absurd (h1 ▸ hin) h2
      · exact mem_singleton.2 h1
    have := card_le_card hsub
    rw [card_singleton] at this
    omega
  have huyM : s(u, y) ∉ M := (mem_Lt.1 hℓL).2
  have hxu : G.Adj x u := hm.2.2.1
  have huy : G.Adj u y := hm.2.2.2.1
  have hxuL : s(x, u) ∈ Lt G M := mem_Lt.2 ⟨hxu, hxuM⟩
  have hxuC : (aux G M).connectedComponentMk s(x, u) = C := by
    rw [← hfC]
    apply ConnectedComponent.connectedComponentMk_eq_of_adj
    rw [aux_adj]
    exact Or.inl ⟨hxuM, (onPath_iff hm).2 (Or.inl rfl)⟩
  have hxy : x ≠ y := hm.1
  have hux : u ≠ x := hm.ne_left
  have huy' : u ≠ y := hm.ne_right
  -- Case 1: `u` covered
  have case1 : Covered M u →
      ((mate M u, x) ∈ exits G M ∧ compOf G M (mate M u, x) = C) ∨
      ((mate M u, y) ∈ exits G M ∧ compOf G M (mate M u, y) = C ∧
        Recovers (G := G) (M := M) (mate M u, y) s(u, y)) := by
    intro hu
    have hmm : mate M (mate M u) = u := hM.mate_mate hu
    have hu'x : mate M u ≠ x := fun h => hxuM (by rw [Sym2.eq_swap, ← h]; exact mate_spec hu)
    have hu'y : mate M u ≠ y := fun h => huyM (h ▸ mate_spec hu)
    by_cases h1 : G.Adj (mate M u) x
    · have h2 : ¬ G.Adj (mate M u) y := by
        intro h2
        exact hM.mate_ne hu (hm.2.2.2.2 _ h1.symm h2)
      right
      obtain ⟨hp, hpC⟩ := exit_of_left hM hC (covered_mate hu) hu'y h2
        (by rw [hmm]; exact hℓL) (by rw [hmm]; exact hℓC)
      exact ⟨hp, hpC, Or.inl (by rw [hmm])⟩
    · left
      exact exit_of_left hM hC (covered_mate hu) hu'x h1
        (by rw [hmm, Sym2.eq_swap]; exact hxuL) (by rw [hmm, Sym2.eq_swap]; exact hxuC)
  -- Case 2: `x` covered
  have case2 : Covered M x →
      ((mate M x, u) ∈ exits G M ∧ compOf G M (mate M x, u) = C) ∨
      ((mate M x, y) ∈ exits G M ∧ compOf G M (mate M x, y) = C ∧
        Recovers (G := G) (M := M) (mate M x, y) s(u, y)) := by
    intro hx
    have hmm : mate M (mate M x) = x := hM.mate_mate hx
    have hx'u : mate M x ≠ u := fun h => hxuM (h ▸ mate_spec hx)
    have hx'y : mate M x ≠ y := fun h => hm.2.1 (h ▸ hM.adj_mate hx)
    by_cases h1 : G.Adj (mate M x) u
    · right
      have h2 : ¬ G.Adj (mate M x) y := by
        intro h2
        exact hx'u (hm.2.2.2.2 _ (hM.adj_mate hx) h2)
      have hnc : ¬ IsCrit G s(mate M x, y) := by
        intro hcrit
        have hm' : IsMid G (mate M x) y u := isMid_of_isCrit hcrit h1 huy
        have hadj : (aux G M).Adj s(u, y) s(mate M x, y) :=
          aux_adj.2 (Or.inl ⟨huyM, (onPath_iff hm').2 (Or.inr rfl)⟩)
        have := hnbr _ hadj
        exact hM.mate_ne hx (Sym2.congr_left.1 this)
      refine ⟨mem_filter.2 ⟨mem_univ _, ?_, hnc, covered_mate hx, ?_⟩, ?_, ?_⟩
      · rw [mem_edgeSet, compl_adj]; exact ⟨hx'y, h2⟩
      · rw [hmm]; exact mem_union_right _ hfR
      · simp only [compOf, hmm]; exact hfC
      · exact Or.inr ⟨x, u, by rw [hmm], hm, rfl⟩
    · left
      exact exit_of_left hM hC (covered_mate hx) hx'u h1 (by rw [hmm]; exact hxuL)
        (by rw [hmm]; exact hxuC)
  have hne1 : (mate M u, x) ≠ (mate M x, u) := fun h => hux (Prod.ext_iff.1 h).2.symm
  have hne2 : (mate M u, x) ≠ (mate M x, y) := fun h => hxy (Prod.ext_iff.1 h).2
  have hne3 : (mate M x, u) ≠ (mate M u, y) := fun h => huy' (Prod.ext_iff.1 h).2
  rcases hmax.covered hxu hxuM with hx | hu
  · rcases case2 hx with ⟨hp, hpC⟩ | ⟨hp, hpC, hrec⟩
    · -- Case 2a
      by_cases hu : Covered M u
      · left
        rcases case1 hu with ⟨hq, hqC⟩ | ⟨hq, hqC, -⟩
        · exact two_le_compWt_of_two hq hqC hp hpC hne1
        · exact two_le_compWt_of_two hp hpC hq hqC hne3
      · exact Or.inl (two_le_compWt_of_safe hp hpC hu)
    · by_cases hu : Covered M u
      · rcases case1 hu with ⟨hq, hqC⟩ | ⟨hq, hqC, -⟩
        · -- Case 1a with `x` covered
          exact Or.inl (two_le_compWt_of_two hq hqC hp hpC hne2)
        · exact Or.inr ⟨_, hp, hpC, hrec⟩
      · exact Or.inr ⟨_, hp, hpC, hrec⟩
  · rcases case1 hu with ⟨hp, hpC⟩ | ⟨hp, hpC, hrec⟩
    · -- Case 1a
      by_cases hx : Covered M x
      · left
        rcases case2 hx with ⟨hq, hqC⟩ | ⟨hq, hqC, -⟩
        · exact two_le_compWt_of_two hp hpC hq hqC hne1
        · exact two_le_compWt_of_two hp hpC hq hqC hne2
      · exact Or.inl (two_le_compWt_of_safe hp hpC hx)
    · by_cases hx : Covered M x
      · rcases case2 hx with ⟨hq, hqC⟩ | ⟨hq, hqC, -⟩
        · exact Or.inl (two_le_compWt_of_two hq hqC hp hpC hne3)
        · exact Or.inr ⟨_, hp, hpC, hrec⟩
      · exact Or.inr ⟨_, hp, hpC, hrec⟩

/-- **Corollary 2.12** (Lemmas 2.10 and 2.11). Every left-lopsided component has weight at least
two. -/
lemma two_le_compWt (hmax : IsMaximalEdgeMatching G M) (hG : IsCritical G) : 2 ≤ compWt C := by
  by_cases h1 : cA G M C = 1
  · exact two_le_compWt_single hM hC hmax hG h1
  have h2 : 2 ≤ cA G M C := by omega
  obtain ⟨l₁, hl₁, l₂, hl₂, hne, hC₁, hC₂, hd₁, hd₂⟩ := (comp_count M C).2 hC |>.2 h2
  rcases leaf_analysis hM hC hmax hl₁ hC₁ hd₁ with h | ⟨p, hp, hpC, hrp⟩
  · exact h
  rcases leaf_analysis hM hC hmax hl₂ hC₂ hd₂ with h | ⟨q, hq, hqC, hrq⟩
  · exact h
  refine two_le_compWt_of_two hp hpC hq hqC ?_
  rintro rfl
  exact hne (hrp.unique hrq (mem_Lt.1 hl₁).1 (mem_Lt.1 hl₂).1)

end Lopsided

/-! ### Lemma 1.2 and the equality conditions -/

lemma sum_cA (M : Finset (Sym2 V)) : ∑ C, cA G M C = #(Lt G M) :=
  (card_eq_sum_card_fiberwise fun _ _ => mem_univ _).symm

lemma sum_cB (M : Finset (Sym2 V)) : ∑ C, cB G M C = #(Rt G) :=
  (card_eq_sum_card_fiberwise fun _ _ => mem_univ _).symm

lemma sum_compWt : ∑ C, compWt (G := G) (M := M) C = ∑ p ∈ exits G M, wt M p :=
  sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _

/-- The chain of inequalities of Section 2, with the quantities needed for the equality case:
`|E'| − |F_c| ≤ |C_ℓ| ≤ |F_nc|`, where `C_ℓ` is the set of left-lopsided components. -/
lemma main_chain (hmax : IsMaximalEdgeMatching G M) (hG : IsCritical G) :
    (#(Lt G M) : ℤ) - #(Rt G) =
      ∑ C, ((cA G M C : ℤ) - cB G M C) ∧
    (∀ C, ((cA G M C : ℤ) - cB G M C) ≤ if cA G M C = cB G M C + 1 then 1 else 0) ∧
    2 * #((univ : Finset (aux G M).ConnectedComponent).filter fun C => cA G M C = cB G M C + 1)
      + ∑ C ∈ (univ : Finset (aux G M).ConnectedComponent).filter
          (fun C => ¬ cA G M C = cB G M C + 1), compWt (G := G) (M := M) C
      ≤ 2 * #(Nc G) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_sub_distrib, ← sum_cA, ← sum_cB]; push_cast; ring
  · intro C
    have := (comp_count M C).1
    split_ifs with h <;> omega
  · have h1 : 2 * #((univ : Finset (aux G M).ConnectedComponent).filter
        fun C => cA G M C = cB G M C + 1) ≤
        ∑ C ∈ (univ : Finset (aux G M).ConnectedComponent).filter
          (fun C => cA G M C = cB G M C + 1), compWt (G := G) (M := M) C := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun C hC => two_le_compWt hmax.1 (mem_filter.1 hC).2 hmax hG
    have h2 := sum_filter_add_sum_filter_not (univ : Finset (aux G M).ConnectedComponent)
      (fun C => cA G M C = cB G M C + 1) (compWt (G := G) (M := M))
    rw [sum_compWt] at h2
    have h3 := sum_wt_le (G := G) (M := M)
    omega

/-- **Lemma 1.2** (internal form): `|E(G) \ M| ≤ |F_c| + |F_nc|`. -/
theorem card_Lt_le (hmax : IsMaximalEdgeMatching G M) (hG : IsCritical G) :
    #(Lt G M) ≤ #(Rt G) + #(Nc G) := by
  obtain ⟨h1, h2, h3⟩ := main_chain hmax hG
  have h4 : ∑ C, ((cA G M C : ℤ) - cB G M C) ≤
      #((univ : Finset (aux G M).ConnectedComponent).filter fun C => cA G M C = cB G M C + 1) := by
    calc ∑ C, ((cA G M C : ℤ) - cB G M C)
        ≤ ∑ C, (if cA G M C = cB G M C + 1 then (1 : ℤ) else 0) := sum_le_sum fun C _ => h2 C
      _ = _ := by rw [sum_boole]
  omega

/-- **Corollary 2.14.** In the equality case no component is right-lopsided and no balanced
component has a switch exit. -/
theorem eq_case_conditions (hmax : IsMaximalEdgeMatching G M) (hG : IsCritical G)
    (heq : #(Lt G M) = #(Rt G) + #(Nc G)) :
    (∀ C, cB G M C ≤ cA G M C) ∧
    (∀ C, cA G M C = cB G M C → ∀ p ∈ exits G M, compOf G M p ≠ C) := by
  obtain ⟨h1, h2, h3⟩ := main_chain hmax hG
  set L := (univ : Finset (aux G M).ConnectedComponent).filter fun C => cA G M C = cB G M C + 1
  have hsum : ∑ C, (if cA G M C = cB G M C + 1 then (1 : ℤ) else 0) = #L := by rw [sum_boole]
  refine ⟨fun C0 => ?_, fun C0 hC0 p hp hpC => ?_⟩
  · by_contra hlt
    push Not at hlt
    have h4 : ∑ C, ((cA G M C : ℤ) - cB G M C) ≤
        ∑ C, (if cA G M C = cB G M C + 1 then (1 : ℤ) else 0) - 1 := by
      rw [← sum_erase_add _ _ (mem_univ C0), ← sum_erase_add _ _ (mem_univ C0)]
      have : ∑ C ∈ univ.erase C0, ((cA G M C : ℤ) - cB G M C) ≤
          ∑ C ∈ univ.erase C0, (if cA G M C = cB G M C + 1 then (1 : ℤ) else 0) :=
        sum_le_sum fun C _ => h2 C
      have hC0 : ¬ cA G M C0 = cB G M C0 + 1 := by omega
      simp only [hC0, if_false]
      omega
    have := h3
    have h5 : 0 ≤ ∑ C ∈ (univ : Finset (aux G M).ConnectedComponent).filter
        (fun C => ¬ cA G M C = cB G M C + 1), (compWt (G := G) (M := M) C : ℤ) :=
      sum_nonneg fun _ _ => by positivity
    omega
  · have hC0L : C0 ∉ L := by simp [L]; omega
    have h4 : 1 ≤ ∑ C ∈ (univ : Finset (aux G M).ConnectedComponent).filter
        (fun C => ¬ cA G M C = cB G M C + 1), compWt (G := G) (M := M) C :=
      (one_le_compWt hp hpC).trans
        (single_le_sum (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨mem_univ _, by omega⟩))
    have h5 : ∑ C, ((cA G M C : ℤ) - cB G M C) ≤ #L := by
      rw [← hsum]; exact sum_le_sum fun C _ => h2 C
    omega

end

end MurtySimon

end

/-! ### Upstream module `MurtySimon/Equality.lean` -/

section
set_option relaxedAutoImplicit false
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-!
# The equality case (Section 3 of Das–Fox)

`G` is an *equality case* (`EqCase G`) if `|E(G) \ M| = |non-edges|` for every maximal matching
`M`. Every matching extends to a maximal one (`exists_maximal_extension`). The components of
`𝓘' = aux G M` refine those of `𝓘 = aux G ∅` (`emb`), and the pieces of a component `C` of `𝓘`
have in total the left vertices of `C` outside `M` and all right vertices of `C` (`sum_pieces`).

* Lemma 3.2 (`lemma_3_2`): in an equality case every component of `𝓘` meeting `E ∪ F_c` is
  left-lopsided, and every matching uses at most one left vertex of it.
* Lemma 3.3 (`isStar_of_lemma_3_3`): if a left-lopsided component of `𝓘` has a right vertex,
  then `G` is a star.
* Lemma 1.3 (`cliqueFree_of_eqCase`): an equality case is triangle-free.
-/

namespace MurtySimon

open _root_.Finset _root_.SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

noncomputable section

/-! ### Extending matchings -/

lemma exists_maximal_extension {N : Finset (Sym2 V)} (hN : IsEdgeMatching G N) :
    ∃ M, N ⊆ M ∧ IsMaximalEdgeMatching G M := by
  set S := (univ : Finset (Finset (Sym2 V))).filter fun M => IsEdgeMatching G M ∧ N ⊆ M
  have hS : S.Nonempty := ⟨N, mem_filter.2 ⟨mem_univ _, hN, subset_refl _⟩⟩
  obtain ⟨M, hMS, hmax⟩ := exists_max_image S card hS
  obtain ⟨hM, hNM⟩ := (mem_filter.1 hMS).2
  refine ⟨M, hNM, hM, fun e he heM hins => ?_⟩
  have := hmax (insert e M) (mem_filter.2 ⟨mem_univ _, hins, hNM.trans (subset_insert _ _)⟩)
  rw [card_insert_of_notMem heM] at this
  omega

lemma isEdgeMatching_singleton {e : Sym2 V} (he : e ∈ G.edgeSet) : IsEdgeMatching G {e} := by
  refine ⟨fun f hf => mem_singleton.1 hf ▸ he, fun f hf g hg hfg => ?_⟩
  rw [mem_singleton.1 hf, mem_singleton.1 hg] at hfg
  exact absurd rfl hfg

lemma isEdgeMatching_pair {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) : IsEdgeMatching G {s(a, b), s(c, d)} := by
  have hdisj : ∀ v ∈ s(a, b), v ∉ s(c, d) := by
    intro v hv hv'
    rcases Sym2.mem_iff.1 hv with rfl | rfl <;> rcases Sym2.mem_iff.1 hv' with h | h
    · exact hac h
    · exact had h
    · exact hbc h
    · exact hbd h
  refine ⟨fun e he => ?_, fun e he f hf hef v hve hvf => ?_⟩
  · rcases mem_insert.1 he with rfl | he
    · exact hab
    · rw [mem_singleton.1 he]; exact hcd
  · rcases mem_insert.1 he with rfl | he <;> rcases mem_insert.1 hf with rfl | hf
    · exact hef rfl
    · rw [mem_singleton.1 hf] at hvf; exact hdisj v hve hvf
    · rw [mem_singleton.1 he] at hve; exact hdisj v hvf hve
    · rw [mem_singleton.1 he, mem_singleton.1 hf] at hef; exact hef rfl

/-! ### Pieces of the components of `𝓘` -/

variable (G) in
/-- The component of `𝓘 = aux G ∅` containing a component of `𝓘' = aux G M`. -/
def emb (M : Finset (Sym2 V)) : (aux G M).ConnectedComponent → (aux G ∅).ConnectedComponent :=
  ConnectedComponent.map (Hom.ofLE (aux_mono (empty_subset M)))

lemma emb_mk (M : Finset (Sym2 V)) (v : Sym2 V) :
    emb G M ((aux G M).connectedComponentMk v) = (aux G ∅).connectedComponentMk v := rfl

/-- The left vertices of a component of `𝓘`. -/
abbrev LC0 (C : (aux G ∅).ConnectedComponent) : Finset (Sym2 V) :=
  (Lt G ∅).filter fun e => (aux G ∅).connectedComponentMk e = C

lemma sum_pieces (M : Finset (Sym2 V)) (C : (aux G ∅).ConnectedComponent) :
    ∑ D ∈ (univ : Finset (aux G M).ConnectedComponent).filter (fun D => emb G M D = C),
      ((cA G M D : ℤ) - cB G M D) = (#((LC0 C).filter (· ∉ M)) : ℤ) - cB G ∅ C := by
  set F := (univ : Finset (aux G M).ConnectedComponent).filter (fun D => emb G M D = C)
  have hA : ∑ D ∈ F, cA G M D = #((LC0 C).filter (· ∉ M)) := by
    unfold cA
    have hs : (LC0 C).filter (· ∉ M) =
        (Lt G M).filter fun e => (aux G ∅).connectedComponentMk e = C := by
      ext e; simp only [mem_filter, mem_Lt, LC0]; tauto
    rw [hs, card_eq_sum_card_fiberwise (f := (aux G M).connectedComponentMk) (t := F)]
    · refine sum_congr rfl fun D hD => ?_
      congr 1
      ext e
      simp only [mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, ?_⟩, h2⟩
        rw [← emb_mk, h2]; exact (mem_filter.1 hD).2
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · intro e he
      exact mem_filter.2 ⟨mem_univ _, by rw [emb_mk]; exact (mem_filter.1 he).2⟩
  have hB : ∑ D ∈ F, cB G M D = cB G ∅ C := by
    unfold cB
    rw [card_eq_sum_card_fiberwise (f := (aux G M).connectedComponentMk) (t := F)]
    · refine sum_congr rfl fun D hD => ?_
      congr 1
      ext e
      simp only [mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, ?_⟩, h2⟩
        rw [← emb_mk, h2]; exact (mem_filter.1 hD).2
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · intro e he
      exact mem_filter.2 ⟨mem_univ _, by rw [emb_mk]; exact (mem_filter.1 he).2⟩
  rw [sum_sub_distrib]
  push_cast [← hA, ← hB]
  rfl

/-! ### The equality case -/

variable (G) in
/-- `G` is an equality case: `|E(G) \ M| = |non-edges|` for every maximal matching `M`. -/
def EqCase : Prop := ∀ M, IsMaximalEdgeMatching G M → #(Lt G M) = #(Rt G) + #(Nc G)

lemma pieces_nonneg (hG : IsCritical G) (heq : EqCase G) {M : Finset (Sym2 V)}
    (hmax : IsMaximalEdgeMatching G M) (C : (aux G ∅).ConnectedComponent) :
    cB G ∅ C ≤ #((LC0 C).filter (· ∉ M)) := by
  have h := sum_pieces M C
  have hnn : 0 ≤ ∑ D ∈ (univ : Finset (aux G M).ConnectedComponent).filter
      (fun D => emb G M D = C), ((cA G M D : ℤ) - cB G M D) := by
    apply sum_nonneg
    intro D _
    have := (eq_case_conditions hmax hG (heq M hmax)).1 D
    omega
  omega

lemma card_LC0_split (M : Finset (Sym2 V)) (C : (aux G ∅).ConnectedComponent) :
    #((LC0 C).filter (· ∉ M)) + #((LC0 C).filter (· ∈ M)) = cA G ∅ C := by
  rw [add_comm]; exact card_filter_add_card_filter_not _

/-- **Lemma 3.2.** In an equality case every component of `𝓘` with a vertex in `E ∪ F_c` is
left-lopsided, and every matching uses at most one of its left vertices. -/
theorem lemma_3_2 (hG : IsCritical G) (heq : EqCase G) (C : (aux G ∅).ConnectedComponent)
    (hC : 1 ≤ cA G ∅ C + cB G ∅ C) :
    cA G ∅ C = cB G ∅ C + 1 ∧
      ∀ N, IsEdgeMatching G N → #((LC0 C).filter (· ∈ N)) ≤ 1 := by
  have hle := (comp_count ∅ C).1
  -- for a maximal `M`, the left vertices of `C` in `M` number at most `cA - cB`
  have hmaxM : ∀ M, IsMaximalEdgeMatching G M → #((LC0 C).filter (· ∈ M)) + cB G ∅ C ≤ cA G ∅ C :=
    fun M hmax => by
      have h1 := pieces_nonneg hG heq hmax C
      have h2 := card_LC0_split M C
      omega
  have hext : ∀ N, IsEdgeMatching G N → #((LC0 C).filter (· ∈ N)) + cB G ∅ C ≤ cA G ∅ C := by
    intro N hN
    obtain ⟨M, hNM, hmax⟩ := exists_maximal_extension hN
    have h1 : (LC0 C).filter (· ∈ N) ⊆ (LC0 C).filter (· ∈ M) := fun e he =>
      mem_filter.2 ⟨(mem_filter.1 he).1, hNM (mem_filter.1 he).2⟩
    have := card_le_card h1
    have := hmaxM M hmax
    omega
  have hge : cB G ∅ C ≤ cA G ∅ C := by
    have := hext ∅ ⟨by simp, by simp⟩
    omega
  have heqA : cA G ∅ C = cB G ∅ C + 1 := by
    by_contra hne
    have hAB : cA G ∅ C = cB G ∅ C := by omega
    have hpos : 0 < #(LC0 C) := by
      have : #(LC0 C) = cA G ∅ C := rfl
      omega
    obtain ⟨e, he⟩ := card_pos.1 hpos
    have h1 := hext {e} (isEdgeMatching_singleton (mem_Lt.1 (mem_filter.1 he).1).1)
    have h2 : 1 ≤ #((LC0 C).filter (· ∈ ({e} : Finset (Sym2 V)))) :=
      card_pos.2 ⟨e, mem_filter.2 ⟨he, mem_singleton_self e⟩⟩
    omega
  refine ⟨heqA, fun N hN => ?_⟩
  have := hext N hN
  omega

/-- **Lemma 3.3.** In an equality case, if a left-lopsided component of `𝓘` has a right vertex,
then every edge of `G` contains one fixed vertex (`G` is a star). -/
theorem lemma_3_3 (hG : IsCritical G) (heq : EqCase G) (C : (aux G ∅).ConnectedComponent)
    (hC : cA G ∅ C = cB G ∅ C + 1) (hB : 1 ≤ cB G ∅ C) :
    ∃ u, ∀ a b, G.Adj a b → a = u ∨ b = u := by
  obtain ⟨ℓ, hℓL, -, -, -, hℓC, -, hℓd, -⟩ := (comp_count ∅ C).2 hC |>.2 (by omega)
  have hone := (lemma_3_2 hG heq C (by omega)).2
  obtain ⟨f, hf⟩ := card_eq_one.1 hℓd
  have hℓf : (aux G ∅).Adj ℓ f := (mem_neighborFinset _ _ _).1 (hf ▸ mem_singleton_self f)
  have hnbr : ∀ g, (aux G ∅).Adj ℓ g → g = f := fun g hg =>
    mem_singleton.1 (hf ▸ (mem_neighborFinset _ _ _).2 hg)
  have hfC : (aux G ∅).connectedComponentMk f = C :=
    (ConnectedComponent.connectedComponentMk_eq_of_adj hℓf).symm.trans hℓC
  have hon : OnPath G ℓ f := by
    rcases aux_adj_cases hℓf with h | h
    · exact h.2.2
    · exact absurd h.2.1 (not_mem_Rt_of_mem_Lt hℓL)
  obtain ⟨x, y, u, rfl, hm, hℓ⟩ : ∃ x y u, f = s(x, y) ∧ IsMid G x y u ∧ ℓ = s(u, y) := by
    obtain ⟨x, y, u, rfl, hm, rfl⟩ := hon
    exact ⟨y, x, u, Sym2.eq_swap, hm.symm, Sym2.eq_swap⟩
  subst hℓ
  have hxu : G.Adj x u := hm.2.2.1
  have huy : G.Adj u y := hm.2.2.2.1
  have hxy : x ≠ y := hm.1
  have hux : u ≠ x := hm.ne_left
  have huy' : u ≠ y := hm.ne_right
  have hxuC : (aux G ∅).connectedComponentMk s(x, u) = C := by
    rw [← hfC]
    apply ConnectedComponent.connectedComponentMk_eq_of_adj
    rw [aux_adj]
    exact Or.inl ⟨notMem_empty _, (onPath_iff hm).2 (Or.inl rfl)⟩
  have hℓLC : s(u, y) ∈ LC0 C := mem_filter.2 ⟨hℓL, hℓC⟩
  by_cases h3 : ∀ v, G.Adj x v → v = u
  · -- Case 3: `u` is adjacent to every other vertex, and every edge contains `u`
    have hall : ∀ w, w ≠ u → G.Adj u w := by
      intro w hwu
      by_cases hwx : w = x
      · rw [hwx]; exact hxu.symm
      rcases hG.1 x w (Ne.symm hwx) with h | ⟨z, hz1, hz2⟩
      · exact absurd (h3 w h) hwu
      · rw [h3 z hz1] at hz2; exact hz2
    refine ⟨u, fun a b hab => ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨hau, hbu⟩ := hcon
    have hnot : ∀ w, s(u, w) ≠ s(a, b) := by
      intro w h
      have : u ∈ s(a, b) := h ▸ Sym2.mem_mk_left u w
      rcases Sym2.mem_iff.1 this with h' | h'
      · exact hau h'.symm
      · exact hbu h'.symm
    apply hG.2 s(a, b) hab
    intro p q hpq
    simp only [deleteEdges_adj, Set.mem_singleton_iff]
    by_cases hp : p = u
    · subst hp
      exact Or.inl ⟨hall q (Ne.symm hpq), hnot q⟩
    by_cases hq : q = u
    · subst hq
      exact Or.inl ⟨(hall p hp).symm, by rw [Sym2.eq_swap]; exact hnot p⟩
    exact Or.inr ⟨u, ⟨(hall p hp).symm, by rw [Sym2.eq_swap]; exact hnot p⟩,
      ⟨hall q hq, hnot q⟩⟩
  push Not at h3
  obtain ⟨v, hxv, hvu⟩ := h3
  exfalso
  have hvx : v ≠ x := hxv.ne'
  have hvy : v ≠ y := fun h => hm.2.1 (h ▸ hxv)
  -- the matching `{uy, xv}` and a maximal extension
  have hN : IsEdgeMatching G {s(u, y), s(x, v)} :=
    isEdgeMatching_pair huy hxv hux (Ne.symm hvu) (Ne.symm hxy) hvy.symm
  obtain ⟨M, hNM, hmax⟩ := exists_maximal_extension hN
  have hM := hmax.1
  have huyM : s(u, y) ∈ M := hNM (mem_insert_self _ _)
  have hxvM : s(x, v) ∈ M := hNM (mem_insert_of_mem (mem_singleton_self _))
  have hmatev : mate M v = x := hM.mate_eq (Sym2.eq_swap ▸ hxvM)
  have hcovv : Covered M v := ⟨x, Sym2.eq_swap ▸ hxvM⟩
  -- exactly one left vertex of `C` lies in `M`, so every piece of `C` is balanced
  have hc : #((LC0 C).filter (· ∈ M)) = 1 := by
    have h1 := hone M hM
    have h2 : 1 ≤ #((LC0 C).filter (· ∈ M)) := card_pos.2 ⟨_, mem_filter.2 ⟨hℓLC, huyM⟩⟩
    omega
  have hbal : ∀ D, emb G M D = C → cA G M D = cB G M D := by
    have hsum := sum_pieces M C
    have hsplit := card_LC0_split M C
    have hzero : ∑ D ∈ (univ : Finset (aux G M).ConnectedComponent).filter
        (fun D => emb G M D = C), ((cA G M D : ℤ) - cB G M D) = 0 := by
      rw [hsum]; omega
    have hnn : ∀ D ∈ (univ : Finset (aux G M).ConnectedComponent).filter
        (fun D => emb G M D = C), 0 ≤ ((cA G M D : ℤ) - cB G M D) := by
      intro D _
      have := (eq_case_conditions hmax hG (heq M hmax)).1 D
      omega
    intro D hD
    have := (sum_eq_zero_iff_of_nonneg hnn).1 hzero D (mem_filter.2 ⟨mem_univ _, hD⟩)
    omega
  have hnoexit : ∀ p ∈ exits G M, emb G M (compOf G M p) ≠ C := by
    intro p hp hpC
    exact (eq_case_conditions hmax hG (heq M hmax)).2 _ (hbal _ hpC) p hp rfl
  by_cases huv : G.Adj u v
  · -- Case 2: `v` is a common neighbour of `x` and `u`
    have hnyv : ¬ G.Adj y v := fun h => hvu (hm.2.2.2.2 v hxv h.symm)
    have hnc : ¬ IsCrit G s(y, v) := by
      intro hcrit
      have hm' : IsMid G y v u := isMid_of_isCrit hcrit huy.symm huv
      have hadj : (aux G ∅).Adj s(u, y) s(y, v) := by
        rw [aux_adj]
        exact Or.inl ⟨notMem_empty _, (onPath_iff hm').2 (Or.inl Sym2.eq_swap)⟩
      have := hnbr _ hadj
      rw [Sym2.eq_swap (a := x)] at this
      exact hvx (Sym2.congr_right.1 this)
    apply hnoexit (v, y)
    · refine mem_filter.2 ⟨mem_univ _, ?_, ?_, hcovv, ?_⟩
      · rw [mem_edgeSet, compl_adj]; exact ⟨hvy, fun h => hnyv h.symm⟩
      · rw [Sym2.eq_swap]; exact hnc
      · rw [hmatev]; exact mem_union_right _ (mem_Rt.2 hm.isCrit)
    · simp only [compOf, hmatev, emb_mk]; exact hfC
  · -- Case 1: `v` is a neighbour of `x` not adjacent to `u`
    have hnc : ¬ IsCrit G s(u, v) := by
      intro hcrit
      have hm' : IsMid G u v x := isMid_of_isCrit hcrit hxu.symm hxv
      have h1 : (aux G ∅).Adj s(x, v) s(u, v) := by
        rw [aux_adj]
        exact Or.inl ⟨notMem_empty _, (onPath_iff hm').2 (Or.inr rfl)⟩
      have h2 : (aux G ∅).Adj s(x, u) s(u, v) := by
        rw [aux_adj]
        exact Or.inl ⟨notMem_empty _, (onPath_iff hm').2 (Or.inl Sym2.eq_swap)⟩
      have hxvC : (aux G ∅).connectedComponentMk s(x, v) = C := by
        rw [ConnectedComponent.connectedComponentMk_eq_of_adj h1,
          ← ConnectedComponent.connectedComponentMk_eq_of_adj h2]
        exact hxuC
      have hxvL : s(x, v) ∈ LC0 C := mem_filter.2 ⟨mem_Lt.2 ⟨hxv, notMem_empty _⟩, hxvC⟩
      have hsub : ({s(u, y), s(x, v)} : Finset (Sym2 V)) ⊆
          (LC0 C).filter (· ∈ ({s(u, y), s(x, v)} : Finset (Sym2 V))) := by
        intro e he
        rcases mem_insert.1 he with rfl | he
        · exact mem_filter.2 ⟨hℓLC, mem_insert_self _ _⟩
        · rw [mem_singleton.1 he]
          exact mem_filter.2 ⟨hxvL, mem_insert_of_mem (mem_singleton_self _)⟩
      have hne : s(u, y) ≠ s(x, v) := by
        intro h
        rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hux h1
        · exact hvu h1.symm
      have := card_le_card hsub
      rw [card_pair hne] at this
      have := hone _ hN
      omega
    have hxuM : s(x, u) ∉ M := by
      intro h
      have := hM.mate_eq h
      rw [hM.mate_eq hxvM] at this
      exact hvu this
    apply hnoexit (v, u)
    · refine mem_filter.2 ⟨mem_univ _, ?_, ?_, hcovv, ?_⟩
      · rw [mem_edgeSet, compl_adj]; exact ⟨hvu, fun h => huv h.symm⟩
      · rw [Sym2.eq_swap]; exact hnc
      · rw [hmatev]; exact mem_union_left _ (mem_Lt.2 ⟨hxu, hxuM⟩)
    · simp only [compOf, hmatev, emb_mk]; exact hxuC

/-- **Lemma 1.3.** An equality case is triangle-free. -/
theorem cliqueFree_of_eqCase (hG : IsCritical G) (heq : EqCase G) : G.CliqueFree 3 := by
  intro t ht
  rw [is3Clique_iff] at ht
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := ht
  by_cases hR : (Rt G).Nonempty
  · obtain ⟨f, hf⟩ := hR
    set C := (aux G ∅).connectedComponentMk f
    have hB : 1 ≤ cB G ∅ C := card_pos.2 ⟨f, mem_filter.2 ⟨hf, rfl⟩⟩
    have hA := (lemma_3_2 hG heq C (by omega)).1
    obtain ⟨u, hu⟩ := lemma_3_3 hG heq C hA hB
    rcases hu a b hab with rfl | rfl <;> rcases hu a c hac with h | h <;>
      rcases hu b c hbc with h' | h'
    all_goals first
      | exact hab.ne (by simp_all)
      | exact hac.ne (by simp_all)
      | exact hbc.ne (by simp_all)
  · obtain ⟨g, hg⟩ := exists_onPath_of_triangle hG hab hac hbc.symm
    exact hR ⟨g, mem_Rt.2 hg.isCrit⟩

end

end MurtySimon

end

/-! ### Upstream module `MurtySimon/Main.lean` -/

section
set_option relaxedAutoImplicit false
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-!
# The Murty–Simon conjecture (Theorem 1.1 of Das–Fox)

* `card_edgeFinset_le`: an `n`-vertex diameter-2-critical graph has at most `⌊n²/4⌋` edges;
* `nonempty_iso_completeBipartiteGraph`: equality holds only for `K_{⌈n/2⌉,⌊n/2⌋}`;
* `completeBipartiteGraph_isDiameterTwoCritical`, `card_edgeSet_completeBipartiteGraph`: for
  `n ≥ 3` the graph `K_{⌈n/2⌉,⌊n/2⌋}` is diameter-2-critical with `⌊n²/4⌋` edges;
* `lemma_1_2`, `lemma_1_3`: Lemmas 1.2 and 1.3 of the paper, in the notation of the statement.

From Lemma 1.2, `2|E(G)| ≤ binom(n, 2) + |M| ≤ binom(n, 2) + ⌊n/2⌋ = 2⌊n²/4⌋` for a maximal
matching `M`. In the equality case Lemma 1.3 shows that `G` is triangle-free, and Mantel's theorem
with its equality case (Turán's theorem in Mathlib) gives `G ≅ K_{⌈n/2⌉,⌊n/2⌋}`.
-/

namespace MurtySimon

open _root_.Finset _root_.SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-! ### Counting -/

lemma two_mul_card_le {M : Finset (Sym2 V)} (hM : IsEdgeMatching G M) :
    2 * #M ≤ Fintype.card V := by
  classical
  have hcard : ∀ e ∈ M, #(univ.filter (· ∈ e)) = 2 := by
    intro e he
    have hne := hM.1 e he
    induction e using Sym2.ind with
    | h a b =>
      rw [mem_edgeSet] at hne
      have : univ.filter (· ∈ s(a, b)) = {a, b} := by
        ext v; simp [Sym2.mem_iff]
      rw [this, card_pair hne.ne]
  have hdisj : (M : Set (Sym2 V)).PairwiseDisjoint fun e => univ.filter (· ∈ e) := by
    intro e he f hf hef
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv hv'
    exact hM.2 e he f hf hef v (mem_filter.1 hv).2 (mem_filter.1 hv').2
  calc 2 * #M = ∑ e ∈ M, #(univ.filter (· ∈ e)) := by
        rw [sum_congr rfl hcard, sum_const, smul_eq_mul, mul_comm]
    _ = #(M.biUnion fun e => univ.filter (· ∈ e)) := (card_biUnion hdisj).symm
    _ ≤ #(univ : Finset V) := card_le_univ _
    _ = Fintype.card V := card_univ

lemma choose_two_add_half (n : ℕ) : n.choose 2 + n / 2 = 2 * (n ^ 2 / 4) := by
  rw [Nat.choose_two_right]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [show 2 * k * (2 * k - 1) = 2 * (k * (2 * k - 1)) by ring,
      show (2 * k) ^ 2 = 4 * k ^ 2 by ring, Nat.mul_div_cancel_left _ (by norm_num),
      Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)]
    rcases k with _ | k
    · simp
    · rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]; ring
  · rw [show 2 * k + 1 - 1 = 2 * k by omega,
      show (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) by ring,
      show (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 by ring, Nat.mul_div_cancel_left _ (by norm_num),
      show (2 * k + 1) / 2 = k by omega, show (4 * (k ^ 2 + k) + 1) / 4 = k ^ 2 + k by omega]
    ring

variable [DecidableRel G.Adj]

lemma card_sdiff_eq_card_Lt (M : Finset (Sym2 V)) : #(G.edgeFinset \ M) = #(Lt G M) := by
  congr 1; ext e; simp [mem_Lt]

lemma card_compl_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    #Gᶜ.edgeFinset = #(Rt G) + #(Nc G) := by
  classical
  have hdisj : Disjoint (Rt G) (Nc G) := by
    rw [Finset.disjoint_left]
    intro f hf hf'
    simp only [Nc, mem_filter] at hf'
    exact hf'.2.2 (mem_Rt.1 hf)
  rw [← card_union_of_disjoint hdisj]
  congr 1
  ext f
  simp only [mem_edgeFinset, mem_union, mem_Rt, Nc, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    by_cases hc : IsCrit G f
    · exact Or.inl hc
    · exact Or.inr ⟨h, hc⟩
  · rintro (h | h)
    · obtain ⟨x, y, u, rfl, hm⟩ := h
      rw [mem_edgeSet, compl_adj]; exact ⟨hm.1, hm.2.1⟩
    · exact h.1

lemma card_add_card_compl (G : SimpleGraph V) [DecidableRel G.Adj] :
    #G.edgeFinset + #Gᶜ.edgeFinset = (Fintype.card V).choose 2 := by
  rw [← card_edgeFinset_top_eq_card_choose_two, ← card_union_of_disjoint]
  · congr 1
    ext e
    induction e using Sym2.ind with
    | h a b =>
      simp only [mem_union, mem_edgeFinset, mem_edgeSet, compl_adj, top_adj]
      constructor
      · rintro (h | h)
        · exact h.ne
        · exact h.1
      · intro h
        by_cases hab : G.Adj a b
        · exact Or.inl hab
        · exact Or.inr ⟨h, hab⟩
  · rw [Finset.disjoint_left]
    intro e he he'
    rw [mem_edgeFinset] at he he'
    induction e using Sym2.ind with
    | h a b =>
      rw [mem_edgeSet] at he he'
      exact (compl_adj G a b).1 he' |>.2 he

/-! ### Lemmas 1.2 and 1.3 -/

/-- **Lemma 1.2.** For a diameter-2-critical graph and a maximal matching `M`,
`|E(G) \ M| ≤ |non-edges of G|`. -/
theorem lemma_1_2 (hG : IsDiameterTwoCritical G) {M : Finset (Sym2 V)}
    (hM : IsMaximalEdgeMatching G M) : #(G.edgeFinset \ M) ≤ #Gᶜ.edgeFinset := by
  rw [card_sdiff_eq_card_Lt, card_compl_eq]
  exact card_Lt_le hM hG.isCritical

/-- **Lemma 1.3.** A diameter-2-critical graph with equality in Lemma 1.2 for every maximal
matching is triangle-free. -/
theorem lemma_1_3 (hG : IsDiameterTwoCritical G)
    (heq : ∀ M, IsMaximalEdgeMatching G M → #(G.edgeFinset \ M) = #Gᶜ.edgeFinset) :
    G.CliqueFree 3 := by
  refine cliqueFree_of_eqCase hG.isCritical fun M hM => ?_
  rw [← card_sdiff_eq_card_Lt, ← card_compl_eq]
  exact heq M hM

/-! ### Theorem 1.1 -/

lemma two_mul_card_le_aux (hG : IsDiameterTwoCritical G) {M : Finset (Sym2 V)}
    (hM : IsMaximalEdgeMatching G M) :
    2 * #G.edgeFinset ≤ (Fintype.card V).choose 2 + #M := by
  have h1 := lemma_1_2 hG hM
  have h2 := card_add_card_compl G
  have hsub : M ⊆ G.edgeFinset := fun e he => mem_edgeFinset.2 (hM.1.1 e he)
  have h3 := card_sdiff_add_card_inter G.edgeFinset M
  rw [inter_eq_right.2 hsub] at h3
  omega

/-- **Theorem 1.1**, the bound: an `n`-vertex diameter-2-critical graph has at most `⌊n²/4⌋`
edges. -/
theorem card_edgeFinset_le (hG : IsDiameterTwoCritical G) :
    #G.edgeFinset ≤ Fintype.card V ^ 2 / 4 := by
  obtain ⟨M, -, hM⟩ := exists_maximal_extension (G := G) (N := ∅) ⟨by simp, by simp⟩
  have h1 := two_mul_card_le_aux hG hM
  have h2 := two_mul_card_le hM.1
  have h3 := choose_two_add_half (Fintype.card V)
  omega

/-- The isomorphism between the Turán graph `T(n, 2)` and `K_{⌈n/2⌉,⌊n/2⌋}`. -/
def turanEquiv (n : ℕ) : Fin n ≃ Fin ((n + 1) / 2) ⊕ Fin (n / 2) where
  toFun i := if h : i.val % 2 = 0 then Sum.inl ⟨i.val / 2, by have := i.isLt; omega⟩
    else Sum.inr ⟨i.val / 2, by have := i.isLt; omega⟩
  invFun
    | Sum.inl j => ⟨2 * j.val, by have := j.isLt; omega⟩
    | Sum.inr j => ⟨2 * j.val + 1, by have := j.isLt; omega⟩
  left_inv i := by
    by_cases h : i.val % 2 = 0
    · simp only [dif_pos h]; apply Fin.ext; dsimp only; omega
    · simp only [dif_neg h]; apply Fin.ext; dsimp only; omega
  right_inv s := by
    rcases s with j | j
    · dsimp only
      rw [dif_pos (by omega)]
      congr 1; apply Fin.ext; dsimp only; omega
    · dsimp only
      rw [dif_neg (by omega)]
      congr 1; apply Fin.ext; dsimp only; omega

/-- `T(n, 2) ≅ K_{⌈n/2⌉,⌊n/2⌋}`. -/
def turanIso (n : ℕ) :
    turanGraph n 2 ≃g completeBipartiteGraph (Fin ((n + 1) / 2)) (Fin (n / 2)) where
  toEquiv := turanEquiv n
  map_rel_iff' {a b} := by
    rw [turanGraph_adj]
    simp only [turanEquiv, completeBipartiteGraph_adj]
    by_cases ha : a.val % 2 = 0 <;> by_cases hb : b.val % 2 = 0 <;> simp [ha, hb]
    all_goals omega

/-- **Theorem 1.1**, the equality case: an `n`-vertex diameter-2-critical graph with `⌊n²/4⌋`
edges is isomorphic to `K_{⌈n/2⌉,⌊n/2⌋}`. -/
theorem nonempty_iso_completeBipartiteGraph (hG : IsDiameterTwoCritical G)
    (hE : #G.edgeFinset = Fintype.card V ^ 2 / 4) :
    Nonempty (G ≃g completeBipartiteGraph (Fin ((Fintype.card V + 1) / 2))
      (Fin (Fintype.card V / 2))) := by
  have hcf : G.CliqueFree 3 := by
    apply lemma_1_3 hG
    intro M hM
    have h1 := lemma_1_2 hG hM
    have h2 := card_add_card_compl G
    have h3 := two_mul_card_le hM.1
    have h4 := choose_two_add_half (Fintype.card V)
    have hsub : M ⊆ G.edgeFinset := fun e he => mem_edgeFinset.2 (hM.1.1 e he)
    have h5 := card_sdiff_add_card_inter G.edgeFinset M
    rw [inter_eq_right.2 hsub] at h5
    omega
  have hT : G.IsTuranMaximal 2 := by
    refine ⟨hcf, fun H _ hH => ?_⟩
    rw [hE, ← turanNumber_two]
    exact hH.card_edgeFinset_le
  obtain ⟨e⟩ := (isTuranMaximal_iff_nonempty_iso_turanGraph (by norm_num)).1 hT
  exact ⟨e.trans (turanIso _)⟩

/-! ### Sharpness -/

end MurtySimon

end

/-! ### Upstream module `Solution.lean` -/

section
set_option relaxedAutoImplicit false
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-!
# The Murty–Simon conjecture on diameter-2-critical graphs

S. Das and J. Fox, *A proof of the Murty–Simon conjecture on diameter-2-critical graphs*,
arXiv:2610.39032 (2026).

A graph is *diameter-2-critical* if its diameter is `2` and deleting any edge increases the
diameter (`IsDiameterTwoCritical`, with Mathlib's extended diameter `SimpleGraph.ediam`). The
Murty–Simon conjecture, proved for all `n` by Das and Fox (Theorem 1.1), states that every
diameter-2-critical graph on `n` vertices has at most `⌊n²/4⌋` edges, with equality only for the
balanced complete bipartite graph `K_{⌈n/2⌉,⌊n/2⌋}`.

The proofs are in the library `MurtySimon` (`MurtySimon.Main`); the definitions below are
copied verbatim from `Challenge.lean`.

Statements, in the namespace `MurtySimonConjecture`:

* `murty_simon`: the bound `|E(G)| ≤ ⌊n²/4⌋` (Theorem 1.1);
* `murty_simon_equality`: a diameter-2-critical graph with `⌊n²/4⌋` edges is isomorphic to
  `K_{⌈n/2⌉,⌊n/2⌋}` (Theorem 1.1, equality case);
* `murty_simon_sharp`: for `n ≥ 3`, `K_{⌈n/2⌉,⌊n/2⌋}` is diameter-2-critical and has `⌊n²/4⌋`
  edges, so the bound is attained;
* `lemma_1_2`: for every maximal matching `M` of a diameter-2-critical graph,
  `|E(G) \ M| ≤ |non-edges of G|` (Lemma 1.2);
* `lemma_1_3`: a diameter-2-critical graph with equality in Lemma 1.2 for every maximal matching
  is triangle-free (Lemma 1.3).

A matching is a finite set of edges of `G`, no two of which share a vertex (`IsEdgeMatching`); it
is maximal if no further edge of `G` can be added (`IsMaximalEdgeMatching`). The non-edges of `G`
are the edges of its complement `Gᶜ`.
-/

namespace MurtySimonConjecture

open _root_.Finset _root_.SimpleGraph

variable {V : Type*}

/-- A graph is diameter-2-critical if its diameter is `2` and deleting any edge increases the
diameter. -/
def IsDiameterTwoCritical (G : SimpleGraph V) : Prop :=
  G.ediam = 2 ∧ ∀ e ∈ G.edgeSet, 2 < (G.deleteEdges {e}).ediam

/-- **The Murty–Simon conjecture** (Das–Fox, Theorem 1.1): a diameter-2-critical graph on `n`
vertices has at most `⌊n²/4⌋` edges. -/
theorem murty_simon [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsDiameterTwoCritical G) : #G.edgeFinset ≤ Fintype.card V ^ 2 / 4 :=
  MurtySimon.card_edgeFinset_le hG

/-- **The equality case** (Das–Fox, Theorem 1.1): a diameter-2-critical graph on `n` vertices
with `⌊n²/4⌋` edges is isomorphic to `K_{⌈n/2⌉,⌊n/2⌋}`. -/
theorem murty_simon_equality [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : IsDiameterTwoCritical G)
    (hE : #G.edgeFinset = Fintype.card V ^ 2 / 4) :
    Nonempty (G ≃g completeBipartiteGraph (Fin ((Fintype.card V + 1) / 2))
      (Fin (Fintype.card V / 2))) :=
  MurtySimon.nonempty_iso_completeBipartiteGraph hG hE

end MurtySimonConjecture

end


/-- Erdős Problem 742 (the Murty–Simon conjecture): a graph of diameter 2 in which deleting any edge
increases the diameter has at most `⌊n² / 4⌋` edges, with equality only for the balanced complete
bipartite graph. -/
theorem erdos_742 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : MurtySimonConjecture.IsDiameterTwoCritical G) :
    G.edgeFinset.card ≤ Fintype.card V ^ 2 / 4 ∧
      (G.edgeFinset.card = Fintype.card V ^ 2 / 4 →
        Nonempty (G ≃g completeBipartiteGraph (Fin ((Fintype.card V + 1) / 2))
          (Fin (Fintype.card V / 2)))) :=
  ⟨MurtySimonConjecture.murty_simon G hG, MurtySimonConjecture.murty_simon_equality G hG⟩

#print axioms erdos_742
-- 'Erdos742.erdos_742' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos742
