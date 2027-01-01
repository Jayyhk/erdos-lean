import Mathlib

namespace Erdos593

/-
# Erdős Problem 593

Characterize those finite 3-uniform hypergraphs which appear in every 3-uniform hypergraph of
chromatic number $>\aleph_0$.

`erdos_593` proves that they are exactly those which, after isolated vertices are deleted, satisfy
three conditions: any two distinct edges share at most one vertex; in the point--edge incidence
graph every edge is incident with a bridge; and every Berge cycle has even length. This
characterisation is due to E. Li.

Formalised by Samuil Petkov in `SamPetkov/Erdos593-formalization` (`Solution.lean`); the 150 modules
forming its import closure are flattened here in dependency order, with the `module` and `public`
keywords removed. The final theorem `erdos_593` restates upstream's
`isObligatory_iff_isolatedReduction_intrinsic`. Four proof steps were written out so that they
compile with all of Mathlib imported. No mathematical content is changed.

Declarations that `erdos_593` does not depend on have been removed.
-/
universe u u' u'' u₀ u₁ v v' v'' v₀ v₁ w x y z

/-! ### Upstream module `Erdos593/TripleSystem/Basic.lean` -/

/-!
# Triple systems

An edge-indexed incidence representation of simple 3-uniform hypergraphs.  Edge
indices make the Levi graph live on the transparent sum type `V ⊕ E`, while the
external finiteness assumptions used by the structural theorem can be added as
typeclasses without changing the representation needed for later infinite hosts.
-/

/-- A simple 3-uniform hypergraph with vertex type `V` and edge-index type `E`. -/
structure TripleSystem (V : Type u) (E : Type v) where
  /-- Vertex-edge incidence. -/
  Inc : V → E → Prop
  /-- Every indexed edge contains exactly three vertices. -/
  edge_ncard : ∀ e, Set.ncard {x | Inc x e} = 3
  /-- Distinct edge indices determine distinct vertex sets. -/
  simple : Function.Injective (fun e => {x | Inc x e})

namespace TripleSystem

variable {V : Type u} {E : Type v} (F : TripleSystem V E)

/-- A point is isolated when it belongs to no hyperedge. -/
def IsIsolated (x : V) : Prop :=
  ∀ e, ¬F.Inc x e

/-- Any two distinct hyperedges of a linear triple system share at most one point. -/
def Linear : Prop :=
  ∀ ⦃e f : E⦄ ⦃x y : V⦄, e ≠ f →
    F.Inc x e → F.Inc x f → F.Inc y e → F.Inc y f → x = y

/-- An edge is represented extensionally by its set of incident vertices. -/
def edgeSet (e : E) : Set V :=
  {x | F.Inc x e}

@[simp]
theorem mem_edgeSet {x : V} {e : E} : x ∈ F.edgeSet e ↔ F.Inc x e :=
  Iff.rfl

theorem edgeSet_ncard (e : E) : (F.edgeSet e).ncard = 3 :=
  F.edge_ncard e

theorem edgeSet_injective : Function.Injective F.edgeSet :=
  F.simple

/-- Linearity can equivalently be stated as subsingleton intersection of every
pair of distinct edge sets. -/
-- ARISTOTLE_TARGET B1
theorem linear_iff_pairwise_inter_subsingleton :
    F.Linear ↔ ∀ ⦃e f : E⦄, e ≠ f →
      (F.edgeSet e ∩ F.edgeSet f).Subsingleton := by
  constructor
  · intro h e f hef x hx y hy
    exact h hef hx.1 hx.2 hy.1 hy.2
  · intro h e f x y hef hxe hxf hye hyf
    exact h hef ⟨hxe, hxf⟩ ⟨hye, hyf⟩

end TripleSystem

/-! ### Upstream module `Erdos593/TripleSystem/TriangleHostLinearity.lean` -/

/-!
# The finite triangle host and its linearity

For a type `κ`, this module constructs the triple system whose vertices are
the two-element finite subsets of `κ`, whose edges are the three-element
finite subsets of `κ`, and where incidence is inclusion.  It establishes only
the finite combinatorial layer: 3-uniformity, simplicity, and linearity.

The Ramsey/Erdős–Rado statement that makes this host uncountably chromatic is
intentionally not assumed or proved here.
-/

namespace TripleSystem
namespace TriangleHost

/-- The pair-vertices of the triangle host. -/
abbrev Pair (κ : Type u) := Set.powersetCard κ 2

/-- The triangle-edges of the triangle host. -/
abbrev Triangle (κ : Type u) := Set.powersetCard κ 3

/-- The three pair-faces of a triangle. -/
private def faces {κ : Type u} [DecidableEq κ] (t : Triangle κ) : Finset (Pair κ) :=
  (t.1.powersetCard 2).attach.map
    { toFun := fun s =>
        ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
      inj' := by
        intro a b hab
        apply Subtype.ext
        simpa using congrArg (fun p : Pair κ => p.1) hab }

private theorem mem_faces_iff {κ : Type u} [DecidableEq κ]
    (t : Triangle κ) (p : Pair κ) :
    p ∈ faces t ↔ p.1 ⊆ t.1 := by
  constructor
  · intro hp
    rcases Finset.mem_map.mp hp with ⟨s, hs, hsp⟩
    rw [← hsp]
    exact (Finset.mem_powersetCard.mp s.2).1
  · intro hp
    let s : {s : Finset κ // s ∈ t.1.powersetCard 2} :=
      ⟨p.1, Finset.mem_powersetCard.mpr ⟨hp, p.2⟩⟩
    have hs : s ∈ (t.1.powersetCard 2).attach := Finset.mem_attach _ _
    apply Finset.mem_map.mpr
    refine ⟨s, hs, ?_⟩
    apply Subtype.ext
    rfl

private theorem card_faces {κ : Type u} [DecidableEq κ]
    (t : Triangle κ) : (faces t).card = 3 := by
  simp [faces, Finset.card_powersetCard]

private theorem pair_containing_of_mem {κ : Type u} [DecidableEq κ]
    (t : Triangle κ) {v : κ} (hv : v ∈ t.1) :
    ∃ p : Pair κ, v ∈ p.1 ∧ p.1 ⊆ t.1 := by
  rcases Finset.card_eq_three.mp t.2 with ⟨a, b, c, hab, hac, hbc, ht⟩
  rw [ht] at hv ⊢
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · refine ⟨⟨{v, b}, by simp [hab]⟩, ?_, ?_⟩ <;> simp
  · refine ⟨⟨{a, v}, by simp [hab]⟩, ?_, ?_⟩ <;> simp
  · refine ⟨⟨{a, v}, by simp [hac]⟩, ?_, ?_⟩ <;> simp

/-- The 3-uniform hypergraph of triangles in `κ`, with pair-vertices. -/
def system (κ : Type u) [DecidableEq κ] : TripleSystem (Pair κ) (Triangle κ) where
  Inc p t := p.1 ⊆ t.1
  edge_ncard := by
    intro t
    change Set.ncard {p : Pair κ | p.1 ⊆ t.1} = 3
    rw [show {p : Pair κ | p.1 ⊆ t.1} = (faces t : Set (Pair κ)) by
      ext p
      exact (mem_faces_iff t p).symm]
    simpa using card_faces t
  simple := by
    intro t u htu
    apply Subtype.ext
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨p, hvp, hpt⟩ := pair_containing_of_mem t hv
      have hpu : p.1 ⊆ u.1 := (Set.ext_iff.mp htu p).mp hpt
      exact hpu hvp
    · have ht : t.1.card = 3 := t.2
      have hu : u.1.card = 3 := u.2
      omega

/-- Distinct triangle edges share at most one pair-vertex. -/
theorem linear (κ : Type u) [DecidableEq κ] : (system κ).Linear := by
  intro e f x y hef hxe hxf hye hyf
  change x.1 ⊆ e.1 at hxe
  change x.1 ⊆ f.1 at hxf
  change y.1 ⊆ e.1 at hye
  change y.1 ⊆ f.1 at hyf
  by_contra hxy
  apply hef
  apply Subtype.ext
  let z := x.1 ∪ y.1
  have hze : z ⊆ e.1 := Finset.union_subset hxe hye
  have hzf : z ⊆ f.1 := Finset.union_subset hxf hyf
  have hx : x.1.card = 2 := x.2
  have hy : y.1.card = 2 := y.2
  have he : e.1.card = 3 := e.2
  have hf : f.1.card = 3 := f.2
  have hzle : z.card ≤ 3 := by
    calc
      z.card ≤ e.1.card := Finset.card_le_card hze
      _ = 3 := he
  have hxle : 2 ≤ z.card := by
    calc
      2 = x.1.card := hx.symm
      _ ≤ z.card := Finset.card_le_card Finset.subset_union_left
  have hz : z.card = 3 := by
    by_contra hne
    have hzle_two : z.card ≤ 2 := by omega
    have hzx : z.card ≤ x.1.card := by omega
    have hzy : z.card ≤ y.1.card := by omega
    have hxz : x.1 = z := Finset.eq_of_subset_of_card_le Finset.subset_union_left hzx
    have hyz : y.1 = z := Finset.eq_of_subset_of_card_le Finset.subset_union_right hzy
    apply hxy
    apply Subtype.ext
    exact hxz.trans hyz.symm
  have hzeq : z = e.1 := by
    apply Finset.eq_of_subset_of_card_le hze
    omega
  have hzfq : z = f.1 := by
    apply Finset.eq_of_subset_of_card_le hzf
    omega
  exact hzeq.symm.trans hzfq

end TriangleHost
end TripleSystem
/-! ### Upstream module `Erdos593/TripleSystem/Embedding.lean` -/

/-!
# Triple-system embeddings

The manuscript uses non-induced embeddings: vertices are injected and every
source hyperedge is carried onto a host hyperedge, while additional host edges
among the image vertices are allowed.
-/

namespace TripleSystem

/-- A non-induced embedding of one edge-indexed triple system into another. -/
structure Embedding {V : Type u} {E : Type v} {W : Type w} {D : Type x}
    (F : TripleSystem V E) (H : TripleSystem W D) where
  /-- Injective map on vertices. -/
  vertex : V ↪ W
  /-- Choice of host hyperedge for every source hyperedge. -/
  edge : E → D
  /-- The selected host edge is exactly the image of the source edge. -/
  map_edge : ∀ e, vertex '' F.edgeSet e = H.edgeSet (edge e)

namespace Embedding

variable {V : Type u} {E : Type v} {W : Type w} {D : Type x}
variable {X : Type y} {A : Type z}
variable {F : TripleSystem V E} {H : TripleSystem W D} {K : TripleSystem X A}

/-- The identity embedding. -/
def refl (F : TripleSystem V E) : F.Embedding F where
  vertex := Function.Embedding.refl V
  edge := id
  map_edge := by
    intro e
    ext x
    simp

/-- Composition of non-induced triple-system embeddings. -/
def trans (f : F.Embedding H) (g : H.Embedding K) : F.Embedding K where
  vertex := f.vertex.trans g.vertex
  edge := g.edge ∘ f.edge
  map_edge := by
    intro e
    change (fun x => g.vertex (f.vertex x)) '' F.edgeSet e =
      K.edgeSet (g.edge (f.edge e))
    rw [← Set.image_image, f.map_edge, g.map_edge]

/-- The induced map on edge indices is injective, even though this is not a
separate field of a non-induced embedding. -/
theorem edge_injective (f : F.Embedding H) : Function.Injective f.edge := by
  intro e e' h
  apply F.edgeSet_injective
  apply Set.image_injective.mpr f.vertex.injective
  rw [f.map_edge, f.map_edge, h]

end Embedding

end TripleSystem

/-! ### Upstream module `Erdos593/TripleSystem/Obligatory.lean` -/

/-!
# Colourings, appearance, and obligatoriness

This is the infinitary-facing vocabulary for Erdős Problem 593.  It is kept
compatible with the corresponding definitions in DeepMind's
`FormalConjecturesForMathlib/Combinatorics/Hypergraph/ThreeUniform.lean`, while
using this project's edge-indexed triple systems and non-induced embeddings.
No statement or implementation from that external Apache-2.0 project is
imported.
-/

section

open scoped Cardinal

namespace TripleSystem

variable {V : Type u} {E : Type v} (F : TripleSystem V E)

/-- A vertex colouring is proper when every hyperedge contains two vertices
of different colours. -/
def IsProperColoring {C : Type w} (c : V → C) : Prop :=
  ∀ e : E, ∃ x : V, F.Inc x e ∧ ∃ y : V, F.Inc y e ∧ c x ≠ c y

/-- The least cardinality of a colour type admitting a proper colouring. -/
noncomputable def chromaticCardinal : Cardinal.{u} :=
  sInf {k : Cardinal.{u} | ∃ C : Type u, #C = k ∧
    ∃ c : V → C, F.IsProperColoring c}

/-- `F` appears in `H` when it has a non-induced triple-system embedding. -/
def Appears {W : Type u} {D : Type v}
    (F : TripleSystem V E) (H : TripleSystem W D) : Prop :=
  Nonempty (F.Embedding H)

/-- Property B for a triple system. -/
def IsTwoColorable : Prop :=
  ∃ c : V → Fin 2, F.IsProperColoring c

/-- A finite source is obligatory when it appears in every triple system of
uncountable chromatic cardinality in the ambient universes. -/
def IsObligatory : Prop :=
  ∀ (W : Type u) (D : Type v) [DecidableEq W]
    (H : TripleSystem W D), ℵ₀ < H.chromaticCardinal → F.Appears H

theorem appears_refl : F.Appears F :=
  ⟨Embedding.refl F⟩

theorem Appears.trans {W : Type u} {D : Type v} {X : Type u} {A : Type v}
    {H : TripleSystem W D} {K : TripleSystem X A}
    (hFH : F.Appears H) (hHK : H.Appears K) : F.Appears K := by
  rcases hFH with ⟨f⟩
  rcases hHK with ⟨g⟩
  exact ⟨f.trans g⟩

end TripleSystem
end

/-! ### Upstream module `Erdos593/TripleSystem/TriangleHostRamsey.lean` -/

/-!
# A Ramsey interface for the triangle host

This module isolates the exact Ramsey consequence needed to rule out a
natural-number proper colouring of `TriangleHost.system`.  It does not prove
the Ramsey hypothesis itself: that remains the separate Erdős--Rado/cardinal
layer of the classical positive-atom programme.
-/

namespace TripleSystem
namespace TriangleHost

/-- Every natural-number colouring of pair-vertices has a triangle all of whose
pair-faces have one colour. -/
def PairRamseyTriangle (κ : Type u) [DecidableEq κ] : Prop :=
  ∀ c : Pair κ → ℕ, ∃ t : Triangle κ,
    ∀ p q : Pair κ, p.1 ⊆ t.1 → q.1 ⊆ t.1 → c p = c q

/-- Under `PairRamseyTriangle`, a natural-number colouring of the triangle
host cannot be proper. -/
theorem not_isProperColoring_nat_of_pairRamseyTriangle
    (κ : Type u) [DecidableEq κ]
    (hRamsey : PairRamseyTriangle κ) (c : Pair κ → ℕ) :
    ¬ (system κ).IsProperColoring c := by
  intro hc
  obtain ⟨t, ht⟩ := hRamsey c
  rcases hc t with ⟨p, hp, q, hq, hpq⟩
  exact hpq (ht p q hp hq)

/-- Under `PairRamseyTriangle`, the triangle host has no proper countable
colouring expressed with natural-number colours. -/
theorem no_natProperColoring_of_pairRamseyTriangle
    (κ : Type u) [DecidableEq κ]
    (hRamsey : PairRamseyTriangle κ) :
    ¬ ∃ c : Pair κ → ℕ, (system κ).IsProperColoring c := by
  rintro ⟨c, hc⟩
  exact not_isProperColoring_nat_of_pairRamseyTriangle κ hRamsey c hc

end TriangleHost
end TripleSystem
/-! ### Upstream module `Erdos593/TripleSystem/CardinalPairPartition.lean` -/

/-!
# Homogeneous pair-colouring interfaces

This module isolates the finite interface between a homogeneous set for a
pair-colouring and the existing `PairRamseyTriangle` interface. It proves no
partition theorem and introduces no axioms.
-/

namespace TripleSystem
namespace TriangleHost

/-- All pair-faces contained in `H` have the same `c`-colour. -/
def PairHomogeneous {kappa : Type u} (c : Pair kappa → ℕ) (H : Set kappa) : Prop :=
  ∀ p q : Pair kappa, (p.1 : Set kappa) ⊆ H → (q.1 : Set kappa) ⊆ H → c p = c q

/-- An infinite homogeneous vertex set yields the exact triangle-host Ramsey
interface by extracting a three-element finite subset. -/
theorem pairRamseyTriangle_of_infinite_pair_homogeneous
    {kappa : Type u} [DecidableEq kappa]
    (h : ∀ c : Pair kappa → ℕ, ∃ H : Set kappa, H.Infinite ∧ PairHomogeneous c H) :
    PairRamseyTriangle kappa := by
  intro c
  obtain ⟨H, hHinf, hHmono⟩ := h c
  obtain ⟨t, htH, htcard⟩ := hHinf.exists_subset_card_eq 3
  refine ⟨⟨t, htcard⟩, ?_⟩
  intro p q hp hq
  have hp' : (p.1 : Set kappa) ⊆ t := Finset.coe_subset.2 hp
  have hq' : (q.1 : Set kappa) ⊆ t := Finset.coe_subset.2 hq
  exact hHmono p q (hp'.trans htH) (hq'.trans htH)

/-- Every `C`-colouring of two-element subsets admits three distinct points
whose contained pair-faces have a common colour. -/
def HomogeneousThreePointPairColoring
    (kappa : Type u) [DecidableEq kappa] (C : Type v) : Prop :=
  ∀ c : Pair kappa → C, ∃ a b d : kappa,
    a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
      ∀ p q : Pair kappa,
        p.1 ⊆ ({a, b, d} : Finset kappa) →
        q.1 ⊆ ({a, b, d} : Finset kappa) →
        c p = c q

/-- The homogeneous-three-point interface, specialized to natural colours,
implies the existing triangle-host Ramsey interface. -/
theorem pairRamseyTriangle_of_homogeneousThreePoint
    (kappa : Type u) [DecidableEq kappa]
    (h : HomogeneousThreePointPairColoring kappa ℕ) :
    PairRamseyTriangle kappa := by
  intro c
  obtain ⟨a, b, d, hab, had, hbd, hc⟩ := h c
  refine ⟨⟨{a, b, d}, by simp [hab, had, hbd]⟩, ?_⟩
  intro p q hp hq
  exact hc p q hp hq

/-- The two finite forms of the natural-colour interface are equivalent. -/
theorem homogeneousThreePoint_of_pairRamseyTriangle
    (kappa : Type u) [DecidableEq kappa]
    (h : PairRamseyTriangle kappa) :
    HomogeneousThreePointPairColoring kappa ℕ := by
  intro c
  obtain ⟨t, ht⟩ := h c
  rcases Finset.card_eq_three.mp t.2 with ⟨a, b, d, hab, had, hbd, htd⟩
  refine ⟨a, b, d, hab, had, hbd, ?_⟩
  intro p q hp hq
  apply ht p q
  · rw [htd]
    exact hp
  · rw [htd]
    exact hq

theorem homogeneousThreePointPairColoring_iff_pairRamseyTriangle
    (kappa : Type u) [DecidableEq kappa] :
    HomogeneousThreePointPairColoring kappa ℕ ↔ PairRamseyTriangle kappa := by
  constructor
  · exact pairRamseyTriangle_of_homogeneousThreePoint kappa
  · exact homogeneousThreePoint_of_pairRamseyTriangle kappa

end TriangleHost
end TripleSystem
/-! ### Upstream module `Erdos593/TripleSystem/ErdosRadoCarrier.lean` -/

/-!
# Erdos--Rado carrier interface

This module fixes the base-universe carrier of cardinality the successor of
the continuum and records the exact infinite homogeneous-set premise needed
by the countably-coloured Erdos--Rado special case.  It intentionally does
not assert or prove that premise.
-/

namespace TripleSystem
namespace TriangleHost

/-- The base-universe carrier of cardinality `(2^aleph0)^+`. -/
noncomputable abbrev ErdosRadoCarrier : Type :=
  (Order.succ (Cardinal.continuum : Cardinal)).out

/-- The chosen cardinal carrier has decidable equality, noncomputably. -/
noncomputable instance erdosRadoCarrierDecidableEq : DecidableEq ErdosRadoCarrier :=
  Classical.decEq _

/-- The carrier has exactly the desired successor-of-continuum cardinality. -/
theorem mk_erdosRadoCarrier :
    Cardinal.mk ErdosRadoCarrier = Order.succ (Cardinal.continuum : Cardinal) :=
  Cardinal.mk_out _

/-- The precise countably-coloured infinite homogeneous-set consequence that
a future Erdos--Rado formalization must establish. -/
def ErdosRadoHomogeneousPairSet : Prop :=
  ∀ c : Pair ErdosRadoCarrier → ℕ, ∃ H : Set ErdosRadoCarrier,
    H.Infinite ∧ PairHomogeneous c H

/-- A stronger, cardinal-form target for the countably-coloured
Erdős--Rado special case.  This is an interface only: no partition
calculus theorem is asserted here. -/
def ErdosRadoUncountableHomogeneousPairSet : Prop :=
  ∀ c : Pair ErdosRadoCarrier → ℕ, ∃ H : Set ErdosRadoCarrier,
    Cardinal.aleph0 < Cardinal.mk H ∧ PairHomogeneous c H

/-- An uncountable homogeneous set supplies the infinite homogeneous set
required by the finite Ramsey extraction bridge. -/
theorem erdosRadoHomogeneousPairSet_of_uncountable
    (h : ErdosRadoUncountableHomogeneousPairSet) :
    ErdosRadoHomogeneousPairSet := by
  intro c
  obtain ⟨H, hH, hhomogeneous⟩ := h c
  refine ⟨H, ?_, hhomogeneous⟩
  exact Set.infinite_coe_iff.mp (Cardinal.aleph0_le_mk_iff.mp hH.le)

/-- The external homogeneous-set theorem implies the local Ramsey interface.
This is only a conditional composition of the checked finite bridge. -/
theorem pairRamseyTriangle_erdosRadoCarrier_of
    (h : ErdosRadoHomogeneousPairSet) :
    PairRamseyTriangle ErdosRadoCarrier :=
  pairRamseyTriangle_of_infinite_pair_homogeneous h

/-- The stronger cardinal-form target implies the local Ramsey interface. -/
theorem pairRamseyTriangle_erdosRadoCarrier_of_uncountable
    (h : ErdosRadoUncountableHomogeneousPairSet) :
    PairRamseyTriangle ErdosRadoCarrier :=
  pairRamseyTriangle_erdosRadoCarrier_of
    (erdosRadoHomogeneousPairSet_of_uncountable h)

end TriangleHost
end TripleSystem
/-! ### Upstream module `Erdos593/TripleSystem/ErdosRado/CanonicalTrace.lean` -/

/-!
# Canonical ordinal carrier for the Erdos--Rado trace

This module provides a canonical carrier plus local data interfaces needed by
a later trace construction. It proves no partition relation, candidate
existence, coherent recursion, or global trace.
-/

namespace TripleSystem
namespace TriangleHost
namespace ErdosRado

/-- The initial ordinal whose cardinality is the successor of the continuum. -/
noncomputable abbrev TraceCarrier : Type :=
  (Order.succ (Cardinal.continuum : Cardinal)).ord.ToType

/-- The trace carrier has the desired successor-of-continuum cardinality. -/
theorem mk_traceCarrier :
    Cardinal.mk TraceCarrier = Order.succ (Cardinal.continuum : Cardinal) := by
  exact Cardinal.mk_ord_toType _

/-- Reindex the existing carrier onto the canonical ordinal carrier.
Choice is used only to obtain an equivalence from their proven equal cardinalities. -/
noncomputable def erdosRadoCarrierEquivTraceCarrier :
    Equiv ErdosRadoCarrier TraceCarrier :=
  Classical.choice <|
    Cardinal.eq.mp (mk_erdosRadoCarrier.trans mk_traceCarrier.symm)

/-- The canonical initial ordinal of cardinality `aleph1`, the trace-height cutoff. -/
noncomputable abbrev TraceHeight : Ordinal :=
  (Order.succ (Cardinal.aleph0 : Cardinal)).ord

/-- The trace-height carrier has the desired first-uncountable cardinality. -/
theorem mk_traceHeight :
    Cardinal.mk TraceHeight.ToType = Order.succ (Cardinal.aleph0 : Cardinal) := by
  exact Cardinal.mk_ord_toType _

/-- The first-uncountable trace cutoff is closed under ordinal successor. -/
theorem succ_lt_traceHeight {o : Ordinal} (ho : o < TraceHeight) :
    Order.succ o < TraceHeight := by
  exact (Cardinal.isSuccLimit_ord
    (Order.le_succ (Cardinal.aleph0))).succ_lt ho

/-- Classical decidable equality for the canonical trace carrier. -/
noncomputable instance traceCarrierDecidableEq : DecidableEq TraceCarrier :=
  Classical.decEq _

/-- The genuine two-element face determined by distinct carrier points. -/
noncomputable def tracePair (x y : TraceCarrier) (hxy : x ≠ y) :
    Pair TraceCarrier :=
  ⟨{x, y}, by simp [hxy]⟩

/-- Reversing distinct endpoints leaves their two-element face unchanged. -/
theorem tracePair_comm (x y : TraceCarrier) (hxy : x ≠ y) :
    tracePair x y hxy = tracePair y x hxy.symm := by
  apply Subtype.ext
  ext z
  simp [tracePair, eq_comm, or_comm]

/-- A colouring of two-element faces of the canonical trace carrier. -/
abbrev TraceColoring := Pair TraceCarrier → ℕ

/-- A strictly increasing ordinal-indexed prefix below an endpoint, whose
length is at most the source trace-height cutoff. -/
structure TracePrefix (α : TraceCarrier) where
  length : Ordinal
  length_le : length ≤ TraceHeight
  node : length.ToType → TraceCarrier
  node_lt_anchor : ∀ ξ, node ξ < α
  strictMono_node : StrictMono node

namespace TracePrefix

/-- A prefix node is strictly below its endpoint. -/
theorem node_ne_anchor {α : TraceCarrier} (p : TracePrefix α)
    (ξ : p.length.ToType) : p.node ξ ≠ α :=
  ne_of_lt (p.node_lt_anchor ξ)

/-- Strict monotonicity makes the ordinal-indexed prefix injective. -/
theorem node_injective {α : TraceCarrier} (p : TracePrefix α) :
    Function.Injective p.node :=
  p.strictMono_node.injective

/-- Earlier indices map to strictly earlier trace nodes. -/
theorem node_lt_node {α : TraceCarrier} (p : TracePrefix α)
    {ξ ζ : p.length.ToType} (h : ξ < ζ) : p.node ξ < p.node ζ :=
  p.strictMono_node h

/-- Distinct indices name distinct trace nodes. -/
theorem node_ne_node {α : TraceCarrier} (p : TracePrefix α)
    {ξ ζ : p.length.ToType} (h : ξ ≠ ζ) : p.node ξ ≠ p.node ζ :=
  fun hnode => h (p.strictMono_node.injective hnode)

/-- Source-native lower bound `sup (node + 1)` for a trace prefix. -/
noncomputable def lowerBound {α : TraceCarrier} (p : TracePrefix α) : Ordinal :=
  ⨆ ξ : p.length.ToType, (p.node ξ).toOrd + 1

/-- Clearing the source lower bound is exactly being above every prior trace
node. -/
theorem lowerBound_le_iff {α : TraceCarrier} (p : TracePrefix α)
    (x : TraceCarrier) :
    p.lowerBound ≤ x.toOrd ↔ ∀ ξ, p.node ξ < x := by
  constructor
  · intro h ξ
    apply ((Ordinal.ToType.mk
      (o := (Order.succ (Cardinal.continuum : Cardinal)).ord)).symm.lt_iff_lt).mp
    exact (Ordinal.lt_iSup_add_one
      (fun ξ : p.length.ToType => (p.node ξ).toOrd) ξ).trans_le h
  · intro h
    apply Ordinal.iSup_add_one_le
    intro ξ
    exact ((Ordinal.ToType.mk
      (o := (Order.succ (Cardinal.continuum : Cardinal)).ord)).symm.lt_iff_lt).mpr
        (h ξ)

/-- Every earlier trace node sees every later node in the same colour as it
sees the distinguished endpoint. -/
def EndhomogeneousTo {α : TraceCarrier} (p : TracePrefix α)
    (c : TraceColoring) : Prop :=
  ∀ ⦃ξ ζ : p.length.ToType⦄ (h : ξ < ζ),
    c (tracePair (p.node ξ) (p.node ζ)
      (ne_of_lt (p.node_lt_node h))) =
      c (tracePair (p.node ξ) α (ne_of_lt (p.node_lt_anchor ξ)))

end TracePrefix

/-- A candidate extending a live prefix below its endpoint with the prescribed
pair-colour agreements. This data alone asserts no candidate existence. -/
structure TraceCandidate (c : TraceColoring) {α : TraceCarrier}
    (p : TracePrefix α) where
  live : p.length < TraceHeight
  value : TraceCarrier
  lt_anchor : value < α
  above_prefix : ∀ ξ, p.node ξ < value
  agrees : ∀ ξ,
    c (tracePair (p.node ξ) value (ne_of_lt (above_prefix ξ))) =
      c (tracePair (p.node ξ) α (ne_of_lt (p.node_lt_anchor ξ)))

namespace TraceCandidate

/-- Each prefix node is strictly below a candidate extending that prefix. -/
theorem node_lt_value {c : TraceColoring} {α : TraceCarrier}
    {p : TracePrefix α} (q : TraceCandidate c p) (ξ : p.length.ToType) :
    p.node ξ < q.value :=
  q.above_prefix ξ

/-- Every supplied candidate lies above the source lower bound of its prefix. -/
theorem lowerBound_le_value {c : TraceColoring} {α : TraceCarrier}
    {p : TracePrefix α} (q : TraceCandidate c p) :
    p.lowerBound ≤ q.value.toOrd :=
  (p.lowerBound_le_iff q.value).mpr q.above_prefix

/-- Source-native order-and-colour eligibility of a fixed carrier point for a
fixed prefix. Prefix liveness remains an external recursion guard, so reaching
the full trace-height cutoff stays distinct from genuine candidate failure. -/
structure Eligible (c : TraceColoring) {α : TraceCarrier}
    (p : TracePrefix α) (β : TraceCarrier) : Prop where
  lt_anchor : β < α
  lowerBound_le : p.lowerBound ≤ β.toOrd
  agrees : ∀ ξ,
    c (tracePair (p.node ξ) β
      (ne_of_lt ((p.lowerBound_le_iff β).mp lowerBound_le ξ))) =
      c (tracePair (p.node ξ) α (ne_of_lt (p.node_lt_anchor ξ)))

/-- Repackage fixed-point eligibility as the existing candidate structure. -/
def ofEligible {c : TraceColoring} {α : TraceCarrier}
    {p : TracePrefix α} {β : TraceCarrier}
    (hlive : p.length < TraceHeight) (h : Eligible c p β) :
    TraceCandidate c p where
  live := hlive
  value := β
  lt_anchor := h.lt_anchor
  above_prefix := (p.lowerBound_le_iff β).mp h.lowerBound_le
  agrees := by
    intro ξ
    simpa only using h.agrees ξ

/-- Every existing candidate witnesses eligibility of its value. -/
theorem eligible_of_candidate {c : TraceColoring} {α : TraceCarrier}
    {p : TracePrefix α} (q : TraceCandidate c p) : Eligible c p q.value where
  lt_anchor := q.lt_anchor
  lowerBound_le := q.lowerBound_le_value
  agrees := by
    intro ξ
    simpa only using q.agrees ξ

/-- Eligibility is exactly the fibre of candidates with the prescribed value. -/
theorem eligible_iff_exists_candidate_value {c : TraceColoring}
    {α : TraceCarrier} (p : TracePrefix α) (β : TraceCarrier) :
    p.length < TraceHeight ∧ Eligible c p β ↔
      ∃ q : TraceCandidate c p, q.value = β := by
  constructor
  · rintro ⟨hlive, h⟩
    exact ⟨ofEligible hlive h, rfl⟩
  · rintro ⟨q, rfl⟩
    exact ⟨q.live, eligible_of_candidate q⟩

/-- A candidate value is distinct from every prefix node. -/
theorem node_ne_value {c : TraceColoring} {α : TraceCarrier}
    {p : TracePrefix α} (q : TraceCandidate c p) (ξ : p.length.ToType) :
    p.node ξ ≠ q.value :=
  ne_of_lt (q.above_prefix ξ)

/-- A candidate value is distinct from its endpoint. -/
theorem value_ne_anchor {c : TraceColoring} {α : TraceCarrier}
    {p : TracePrefix α} (q : TraceCandidate c p) : q.value ≠ α :=
  ne_of_lt q.lt_anchor

/-- The values realized by candidates extending a fixed trace prefix. -/
def valueSet (c : TraceColoring) {α : TraceCarrier} (p : TracePrefix α) :
    Set TraceCarrier :=
  {x | ∃ q : TraceCandidate c p, q.value = x}

/-- Eligibility is exactly membership in the existing candidate-value set. -/
theorem eligible_iff_mem_valueSet {c : TraceColoring}
    {α : TraceCarrier} (p : TracePrefix α) (β : TraceCarrier) :
    p.length < TraceHeight ∧ Eligible c p β ↔ β ∈ valueSet c p := by
  simpa only [valueSet, Set.mem_ofPred_eq] using
    (eligible_iff_exists_candidate_value (c := c) p β)

/-- Candidate existence is exactly liveness together with existence of a
source-eligible carrier value. -/
theorem nonempty_iff_exists_eligible {c : TraceColoring}
    {α : TraceCarrier} (p : TracePrefix α) :
    Nonempty (TraceCandidate c p) ↔
      p.length < TraceHeight ∧ ∃ β : TraceCarrier, Eligible c p β := by
  constructor
  · rintro ⟨q⟩
    exact ⟨q.live, q.value, eligible_of_candidate q⟩
  · rintro ⟨hlive, β, hβ⟩
    exact ⟨ofEligible hlive hβ⟩

theorem valueSet_nonempty {c : TraceColoring} {α : TraceCarrier}
    {p : TracePrefix α} (h : Nonempty (TraceCandidate c p)) :
    (valueSet c p).Nonempty := by
  rcases h with ⟨q⟩
  exact ⟨q.value, q, rfl⟩

/-- The least ordinal value among candidates for a nonempty prefix extension problem. -/
noncomputable def leastValue {c : TraceColoring} {α : TraceCarrier}
    {p : TracePrefix α} (h : Nonempty (TraceCandidate c p)) : TraceCarrier :=
  WellFounded.min wellFounded_lt (valueSet c p) (valueSet_nonempty h)

theorem leastValue_mem {c : TraceColoring} {α : TraceCarrier}
    {p : TracePrefix α} (h : Nonempty (TraceCandidate c p)) :
    leastValue h ∈ valueSet c p := by
  exact WellFounded.min_mem wellFounded_lt (valueSet c p) (valueSet_nonempty h)

/-- The least candidate in the canonical ordinal order, conditional on existence. -/
noncomputable def least {c : TraceColoring} {α : TraceCarrier}
    {p : TracePrefix α} (h : Nonempty (TraceCandidate c p)) : TraceCandidate c p :=
  Classical.choose (leastValue_mem h)

theorem least_value {c : TraceColoring} {α : TraceCarrier}
    {p : TracePrefix α} (h : Nonempty (TraceCandidate c p)) :
    (least h).value = leastValue h :=
  Classical.choose_spec (leastValue_mem h)

theorem not_lt_least_value {c : TraceColoring} {α : TraceCarrier}
    {p : TracePrefix α} (h : Nonempty (TraceCandidate c p))
    (q : TraceCandidate c p) : ¬ q.value < (least h).value := by
  rw [least_value]
  exact WellFounded.not_lt_min wellFounded_lt (valueSet c p) ⟨q, rfl⟩

theorem least_value_le {c : TraceColoring} {α : TraceCarrier}
    {p : TracePrefix α} (h : Nonempty (TraceCandidate c p))
    (q : TraceCandidate c p) : (least h).value ≤ q.value := by
  exact le_of_not_gt (not_lt_least_value h q)

/-- A terminal prefix admits no live candidate. -/
theorem not_nonempty_of_length_eq_traceHeight
    {c : TraceColoring} {α : TraceCarrier} (p : TracePrefix α)
    (hp : p.length = TraceHeight) : ¬ Nonempty (TraceCandidate c p) := by
  rintro ⟨q⟩
  have h := q.live
  rw [hp] at h
  exact lt_irrefl _ h

end TraceCandidate

end ErdosRado
end TriangleHost
end TripleSystem
/-! ### Upstream module `Erdos593/TripleSystem/ErdosRado/TraceExtension.lean` -/

/-!
# Local extension and reanchoring for canonical traces

This module supplies local, source-backed trace infrastructure: empty prefixes,
restrictions, reanchoring at a candidate, transport of candidates across that
reanchoring, and successor extension by an already supplied candidate.  It
does not assert that arbitrary live prefixes have candidates, and it does not
construct a global trace.
-/

namespace TripleSystem
namespace TriangleHost
namespace ErdosRado

open scoped Cardinal Ordinal

/-- The canonical successor-cardinal trace carrier is nonempty. -/
noncomputable instance traceCarrierNonempty : Nonempty TraceCarrier :=
  Cardinal.nonempty_ord_toType (Cardinal.succ_ne_zero _)

/-- The canonical ordinal carrier has a least element. -/
noncomputable instance traceCarrierOrderBot : OrderBot TraceCarrier :=
  WellFoundedLT.toOrderBot TraceCarrier

local instance : IsEmpty (0 : Ordinal).ToType :=
  Ordinal.isEmpty_toType_iff.mpr rfl

namespace TracePrefix

/-- The empty trace prefix below a fixed endpoint. -/
noncomputable def empty (a : TraceCarrier) : TracePrefix a where
  length := 0
  length_le := bot_le
  node := fun i => isEmptyElim i
  node_lt_anchor := fun i => isEmptyElim i
  strictMono_node := by
    intro i
    exact isEmptyElim i

/-- Regard an existing node sequence as a prefix below a new endpoint. -/
noncomputable def reanchor {a : TraceCarrier} (p : TracePrefix a)
    (b : TraceCarrier) (h : ∀ ξ, p.node ξ < b) : TracePrefix b where
  length := p.length
  length_le := p.length_le
  node := p.node
  node_lt_anchor := h
  strictMono_node := p.strictMono_node

@[simp]
theorem reanchor_node {a : TraceCarrier} (p : TracePrefix a)
    (b : TraceCarrier) (h : ∀ ξ, p.node ξ < b) (ξ : p.length.ToType) :
    (p.reanchor b h).node ξ = p.node ξ :=
  rfl

@[simp]
theorem reanchor_length {a : TraceCarrier} (p : TracePrefix a)
    (b : TraceCarrier) (h : ∀ ξ, p.node ξ < b) :
    (p.reanchor b h).length = p.length :=
  rfl

@[simp]
theorem reanchor_lowerBound {a : TraceCarrier} (p : TracePrefix a)
    (b : TraceCarrier) (h : ∀ ξ, p.node ξ < b) :
    (p.reanchor b h).lowerBound = p.lowerBound :=
  rfl

/-- Reanchoring preserves endhomogeneity when the new endpoint has the old
endpoint's colour code on every prefix node. -/
theorem EndhomogeneousTo.reanchor {c : TraceColoring} {a b : TraceCarrier}
    {p : TracePrefix a} (hp : p.EndhomogeneousTo c)
    (hnode : ∀ ξ, p.node ξ < b)
    (hcode : ∀ ξ,
      c (tracePair (p.node ξ) a (ne_of_lt (p.node_lt_anchor ξ))) =
        c (tracePair (p.node ξ) b (ne_of_lt (hnode ξ)))) :
    (p.reanchor b hnode).EndhomogeneousTo c := by
  intro ξ ζ hξζ
  exact (hp hξζ).trans (hcode ξ)

/-- Reanchor a prefix at one of its candidates.  The candidate axioms give
exactly the new upper bound and the colour-code compatibility needed below. -/
noncomputable def atCandidate {c : TraceColoring} {a : TraceCarrier}
    (p : TracePrefix a) (q : TraceCandidate c p) : TracePrefix q.value :=
  p.reanchor q.value q.above_prefix

@[simp]
theorem atCandidate_length {c : TraceColoring} {a : TraceCarrier}
    (p : TracePrefix a) (q : TraceCandidate c p) :
    (p.atCandidate q).length = p.length :=
  rfl

@[simp]
theorem atCandidate_node {c : TraceColoring} {a : TraceCarrier}
    (p : TracePrefix a) (q : TraceCandidate c p) (ξ : p.length.ToType) :
    (p.atCandidate q).node ξ = p.node ξ :=
  rfl

@[simp]
theorem atCandidate_lowerBound {c : TraceColoring} {a : TraceCarrier}
    (p : TracePrefix a) (q : TraceCandidate c p) :
    (p.atCandidate q).lowerBound = p.lowerBound :=
  rfl

/-- Reanchoring at a candidate preserves end-homogeneity. -/
theorem EndhomogeneousTo.atCandidate {c : TraceColoring}
    {a : TraceCarrier} {p : TracePrefix a}
    (hp : p.EndhomogeneousTo c) (q : TraceCandidate c p) :
    (p.atCandidate q).EndhomogeneousTo c := by
  change (p.reanchor q.value q.above_prefix).EndhomogeneousTo c
  exact hp.reanchor q.above_prefix (fun ξ ↦ (q.agrees ξ).symm)

/-- The canonical inclusion of a shorter ordinal-indexed prefix into its
ambient prefix. -/
noncomputable def restrictIndex {α : TraceCarrier} (p : TracePrefix α)
    {η : Ordinal} (hη : η ≤ p.length) (ξ : η.ToType) : p.length.ToType :=
  Ordinal.ToType.mk ⟨(ξ.toOrd : Ordinal), by
    exact Set.mem_Iio.mpr <| lt_of_lt_of_le
      (Set.mem_Iio.mp ((Ordinal.ToType.mk (o := η)).symm ξ).property) hη⟩

/-- Restrict a trace prefix to an initial segment of its ordinal length. -/
noncomputable def restrict {α : TraceCarrier} (p : TracePrefix α)
    (η : Ordinal) (hη : η ≤ p.length) : TracePrefix α where
  length := η
  length_le := hη.trans p.length_le
  node ξ := p.node (p.restrictIndex hη ξ)
  node_lt_anchor ξ := p.node_lt_anchor (p.restrictIndex hη ξ)
  strictMono_node := by
    intro ξ ζ hξζ
    apply p.strictMono_node
    apply (Ordinal.ToType.mk (o := p.length)).lt_iff_lt.mpr
    exact (Ordinal.ToType.mk (o := η)).symm.lt_iff_lt.mpr hξζ

/-- The canonical index inclusion preserves the represented ordinal. -/
@[simp]
theorem restrictIndex_toOrd {α : TraceCarrier} (p : TracePrefix α)
    {η : Ordinal} (hη : η ≤ p.length) (ξ : η.ToType) :
    ((p.restrictIndex hη ξ).toOrd : Ordinal) = ξ.toOrd :=
  by
    unfold restrictIndex
    exact congrArg Subtype.val ((Ordinal.ToType.mk (o := p.length)).left_inv _)

/-- Restricting at the full prefix length leaves every index unchanged. -/
@[simp]
theorem restrictIndex_self {α : TraceCarrier} (p : TracePrefix α)
    (ξ : p.length.ToType) : p.restrictIndex le_rfl ξ = ξ := by
  apply (Ordinal.ToType.mk (o := p.length)).symm.injective
  apply Subtype.ext
  exact p.restrictIndex_toOrd le_rfl ξ

/-- The nodes of a restricted prefix are the corresponding nodes of the
ambient prefix. -/
theorem restrict_node {α : TraceCarrier} (p : TracePrefix α)
    {η : Ordinal} (hη : η ≤ p.length) (ξ : η.ToType) :
    (p.restrict η hη).node ξ = p.node (p.restrictIndex hη ξ) :=
  rfl

/-- Restricting at the full prefix length is pointwise the identity on nodes.
The pointwise form avoids irrelevant proof fields in `TracePrefix` equality. -/
@[simp]
theorem restrict_self_node {α : TraceCarrier} (p : TracePrefix α)
    (ξ : p.length.ToType) :
    (p.restrict p.length le_rfl).node ξ = p.node ξ := by
  rw [restrict_node, restrictIndex_self]

/-- Nested ordinal-index inclusions compose to the direct inclusion. -/
theorem restrictIndex_comp {α : TraceCarrier} (p : TracePrefix α)
    {η θ : Ordinal} (hη : η ≤ p.length) (hθ : θ ≤ η)
    (ξ : θ.ToType) :
    p.restrictIndex hη ((p.restrict η hη).restrictIndex hθ ξ) =
      p.restrictIndex (hθ.trans hη) ξ := by
  apply (Ordinal.ToType.mk (o := p.length)).symm.injective
  apply Subtype.ext
  exact (p.restrictIndex_toOrd hη ((p.restrict η hη).restrictIndex hθ ξ)).trans
    (((p.restrict η hη).restrictIndex_toOrd hθ ξ).trans
      (p.restrictIndex_toOrd (hθ.trans hη) ξ).symm)

/-- Nested restrictions agree pointwise with the corresponding direct
restriction. This is the usable dependent-index composition law. -/
theorem restrict_restrict_node {α : TraceCarrier} (p : TracePrefix α)
    {η θ : Ordinal} (hη : η ≤ p.length) (hθ : θ ≤ η)
    (ξ : θ.ToType) :
    ((p.restrict η hη).restrict θ hθ).node ξ =
      (p.restrict θ (hθ.trans hη)).node ξ := by
  exact congrArg p.node (p.restrictIndex_comp hη hθ ξ)

/-- Restricting the index inclusion preserves strict order. -/
theorem restrictIndex_lt {α : TraceCarrier} (p : TracePrefix α)
    {η : Ordinal} (hη : η ≤ p.length) {ξ ζ : η.ToType} (hξζ : ξ < ζ) :
    p.restrictIndex hη ξ < p.restrictIndex hη ζ := by
  apply (Ordinal.ToType.mk (o := p.length)).lt_iff_lt.mpr
  exact (Ordinal.ToType.mk (o := η)).symm.lt_iff_lt.mpr hξζ

/-- Restriction can only lower the source-native prefix lower bound. -/
theorem restrict_lowerBound_le {α : TraceCarrier} (p : TracePrefix α)
    {η : Ordinal} (hη : η ≤ p.length) :
    (p.restrict η hη).lowerBound ≤ p.lowerBound := by
  apply Ordinal.iSup_le
  intro ξ
  change ((p.node (p.restrictIndex hη ξ)).toOrd : Ordinal) + 1 ≤
    ⨆ ζ : p.length.ToType, ((p.node ζ).toOrd : Ordinal) + 1
  exact Ordinal.le_iSup
    (fun ζ : p.length.ToType => ((p.node ζ).toOrd : Ordinal) + 1)
    (p.restrictIndex hη ξ)

/-- Endhomogeneity is inherited by every initial restriction. -/
theorem EndhomogeneousTo.restrict {c : TraceColoring} {α : TraceCarrier}
    {p : TracePrefix α} (hp : p.EndhomogeneousTo c)
    {η : Ordinal} (hη : η ≤ p.length) :
    (p.restrict η hη).EndhomogeneousTo c := by
  intro ξ ζ hξζ
  exact hp (p.restrictIndex_lt hη hξζ)

end TracePrefix

namespace TraceCandidate

/-- Reanchoring at `q` leaves exactly the old eligible values strictly below
`q.value`.  This is the precise cross-anchor replacement for the false
same-anchor persistence claim. -/
theorem eligible_atCandidate_iff {c : TraceColoring} {a : TraceCarrier}
    (p : TracePrefix a) (q : TraceCandidate c p) (β : TraceCarrier) :
    Eligible c (p.atCandidate q) β ↔ Eligible c p β ∧ β < q.value := by
  constructor
  · intro h
    refine ⟨?_, h.lt_anchor⟩
    refine {
      lt_anchor := h.lt_anchor.trans q.lt_anchor
      lowerBound_le := by
        simpa only [TracePrefix.atCandidate_lowerBound] using h.lowerBound_le
      agrees := by
        intro ξ
        exact (h.agrees ξ).trans (q.agrees ξ)
    }
  · rintro ⟨h, hβq⟩
    refine {
      lt_anchor := hβq
      lowerBound_le := by
        simpa only [TracePrefix.atCandidate_lowerBound] using h.lowerBound_le
      agrees := by
        intro ξ
        exact (h.agrees ξ).trans (q.agrees ξ).symm
    }

/-- Transport an old candidate below `q` to the prefix reanchored at `q`. -/
noncomputable def atCandidateOfLt {c : TraceColoring} {a : TraceCarrier}
    (p : TracePrefix a) (q r : TraceCandidate c p)
    (hrq : r.value < q.value) : TraceCandidate c (p.atCandidate q) :=
  ofEligible
    (p := p.atCandidate q)
    (by simpa only [TracePrefix.atCandidate_length] using q.live)
    ((eligible_atCandidate_iff p q r.value).2
      ⟨eligible_of_candidate r, hrq⟩)

@[simp]
theorem atCandidateOfLt_value {c : TraceColoring} {a : TraceCarrier}
    (p : TracePrefix a) (q r : TraceCandidate c p)
    (hrq : r.value < q.value) :
    (atCandidateOfLt p q r hrq).value = r.value :=
  rfl

/-- Forget the stricter anchor bound on a reanchored candidate. -/
noncomputable def ofAtCandidate {c : TraceColoring} {a : TraceCarrier}
    (p : TracePrefix a) (q : TraceCandidate c p)
    (r : TraceCandidate c (p.atCandidate q)) : TraceCandidate c p :=
  ofEligible (p := p) q.live <|
    ((eligible_atCandidate_iff p q r.value).1
      (eligible_of_candidate r)).1

@[simp]
theorem ofAtCandidate_value {c : TraceColoring} {a : TraceCarrier}
    (p : TracePrefix a) (q : TraceCandidate c p)
    (r : TraceCandidate c (p.atCandidate q)) :
    (ofAtCandidate p q r).value = r.value :=
  rfl

/-- Candidate existence after reanchoring is equivalent to an old candidate
strictly below the new anchor. -/
theorem nonempty_atCandidate_iff_exists_lt {c : TraceColoring}
    {a : TraceCarrier} (p : TracePrefix a) (q : TraceCandidate c p) :
    Nonempty (TraceCandidate c (p.atCandidate q)) ↔
      ∃ r : TraceCandidate c p, r.value < q.value := by
  constructor
  · rintro ⟨r⟩
    refine ⟨ofAtCandidate p q r, ?_⟩
    simpa only [ofAtCandidate_value] using
      ((eligible_atCandidate_iff p q r.value).1
        (eligible_of_candidate r)).2
  · rintro ⟨r, hr⟩
    exact ⟨atCandidateOfLt p q r hr⟩

/-- Reanchoring at `q` cuts the old candidate-value set off exactly below
`q.value`. -/
theorem valueSet_atCandidate {c : TraceColoring} {a : TraceCarrier}
    (p : TracePrefix a) (q : TraceCandidate c p) :
    valueSet c (p.atCandidate q) = valueSet c p ∩ Set.Iio q.value := by
  ext β
  simp only [Set.mem_inter_iff, Set.mem_Iio]
  rw [← eligible_iff_mem_valueSet (c := c) (p.atCandidate q) β,
    ← eligible_iff_mem_valueSet (c := c) p β]
  simpa only [TracePrefix.atCandidate_length, q.live, true_and] using
    eligible_atCandidate_iff p q β

/-- A candidate is least when its carrier value is below the value of every
other candidate for the same prefix.  Keeping the witness itself, rather than
only its value, is what makes canonical choices transportable across changed
anchors later in the source recursion. -/
def IsLeast {c : TraceColoring} {a : TraceCarrier} {p : TracePrefix a}
    (q : TraceCandidate c p) : Prop :=
  ∀ r : TraceCandidate c p, q.value ≤ r.value

/-- The existing well-founded minimum is least in the explicit sense used by
the source recursion. -/
theorem least_isLeast {c : TraceColoring} {a : TraceCarrier}
    {p : TracePrefix a} (hp : Nonempty (TraceCandidate c p)) :
    (least hp).IsLeast := by
  intro r
  exact least_value_le hp r

/-- Least candidates for one prefix have the same carrier value. -/
theorem IsLeast.value_eq {c : TraceColoring} {a : TraceCarrier}
    {p : TracePrefix a} {q r : TraceCandidate c p}
    (hq : q.IsLeast) (hr : r.IsLeast) : q.value = r.value := by
  exact le_antisymm (hq r) (hr q)

/-- Reanchoring a prefix at any least candidate is terminal immediately. -/
theorem not_nonempty_at_isLeast {c : TraceColoring}
    {a : TraceCarrier} {p : TracePrefix a} {q : TraceCandidate c p}
    (hq : q.IsLeast) :
    ¬ Nonempty (TraceCandidate c (p.atCandidate q)) := by
  intro hat
  rcases (nonempty_atCandidate_iff_exists_lt p q).1 hat with ⟨r, hr⟩
  exact (not_lt_of_ge (hq r)) hr

/-- A least candidate remains least after reanchoring above its value.  This
is the valid replacement for arbitrary same-anchor candidate persistence,
which is false in general. -/
theorem IsLeast.atCandidateOfLt {c : TraceColoring} {a : TraceCarrier}
    {p : TracePrefix a} {q r : TraceCandidate c p}
    (hr : r.IsLeast) (hrq : r.value < q.value) :
    (atCandidateOfLt p q r hrq).IsLeast := by
  intro s
  simpa only [atCandidateOfLt_value, ofAtCandidate_value] using
    hr (ofAtCandidate p q s)

/-- The least old candidate remains least whenever the reanchored prefix has
a candidate. -/
theorem least_atCandidate_value_eq {c : TraceColoring}
    {a : TraceCarrier} (p : TracePrefix a) (q : TraceCandidate c p)
    (hp : Nonempty (TraceCandidate c p))
    (hat : Nonempty (TraceCandidate c (p.atCandidate q))) :
    (least hat).value = (least hp).value := by
  have hOldLeNew : (least hp).value ≤ (least hat).value := by
    simpa only [ofAtCandidate_value] using
      least_value_le hp (ofAtCandidate p q (least hat))
  have hOldLtQ : (least hp).value < q.value :=
    hOldLeNew.trans_lt (least hat).lt_anchor
  apply le_antisymm
  · simpa only [atCandidateOfLt_value] using
      least_value_le hat (atCandidateOfLt p q (least hp) hOldLtQ)
  · exact hOldLeNew

/-- Reanchoring at the least candidate is terminal immediately. -/
theorem not_nonempty_at_least {c : TraceColoring}
    {a : TraceCarrier} {p : TracePrefix a}
    (hp : Nonempty (TraceCandidate c p)) :
    ¬ Nonempty (TraceCandidate c (p.atCandidate (least hp))) := by
  intro hat
  rcases (nonempty_atCandidate_iff_exists_lt p (least hp)).1 hat with ⟨r, hr⟩
  exact (not_lt_least_value hp r) hr

/-- A non-minimal endpoint has a candidate for its empty prefix, namely the
least carrier point. This is an initial seed only, not a successor-existence
theorem for arbitrary prefixes. -/
theorem nonempty_empty_of_bot_lt (c : TraceColoring)
    {a : TraceCarrier} (ha : ⊥ < a) :
    Nonempty (TraceCandidate c (TracePrefix.empty a)) := by
  refine ⟨{
    live := by
      change (0 : Ordinal) < TraceHeight
      exact Cardinal.ord_pos.mpr (Cardinal.succ_pos _)
    value := ⊥
    lt_anchor := ha
    above_prefix := by
      intro i
      have hi : (i.toOrd : Ordinal) < 0 := by
        simpa [TracePrefix.empty] using i.toOrd.2
      exact (not_lt_of_ge bot_le hi).elim
    agrees := by
      intro i
      have hi : (i.toOrd : Ordinal) < 0 := by
        simpa [TracePrefix.empty] using i.toOrd.2
      exact (not_lt_of_ge bot_le hi).elim
  }⟩

/-- The empty prefix below `a` has a candidate exactly when `a` is non-minimal. -/
theorem nonempty_empty_iff_bot_lt (c : TraceColoring) {a : TraceCarrier} :
    Nonempty (TraceCandidate c (TracePrefix.empty a)) ↔ (⊥ : TraceCarrier) < a := by
  constructor
  · rintro ⟨q⟩
    exact lt_of_le_of_lt (show (⊥ : TraceCarrier) ≤ q.value from bot_le) q.lt_anchor
  · exact nonempty_empty_of_bot_lt c

/-- The bottom endpoint has no candidate for its empty prefix. This is the
explicit boundary complementary to `nonempty_empty_of_bot_lt`. -/
theorem not_nonempty_empty_bot (c : TraceColoring) :
    ¬ Nonempty (TraceCandidate c (TracePrefix.empty (⊥ : TraceCarrier))) := by
  rintro ⟨q⟩
  exact (not_lt_of_ge (show (⊥ : TraceCarrier) ≤ q.value from bot_le) q.lt_anchor).elim

/-- A candidate for a prefix remains a candidate for every initial
restriction of that prefix. -/
noncomputable def restrict {c : TraceColoring} {α : TraceCarrier}
    {p : TracePrefix α} (q : TraceCandidate c p)
    {η : Ordinal} (hη : η ≤ p.length) :
    TraceCandidate c (p.restrict η hη) where
  live := hη.trans_lt q.live
  value := q.value
  lt_anchor := q.lt_anchor
  above_prefix ξ := q.above_prefix (p.restrictIndex hη ξ)
  agrees ξ := q.agrees (p.restrictIndex hη ξ)

@[simp]
theorem restrict_value {c : TraceColoring} {α : TraceCarrier}
    {p : TracePrefix α} (q : TraceCandidate c p)
    {η : Ordinal} (hη : η ≤ p.length) :
    (q.restrict hη).value = q.value :=
  rfl

end TraceCandidate

namespace TracePrefix

/-- Restricting before or after reanchoring at a candidate gives the same
node at every retained coordinate.  Pointwise equality avoids exposing
dependent proof fields of `TracePrefix`. -/
theorem restrict_atCandidate_node {c : TraceColoring}
    {a : TraceCarrier} (p : TracePrefix a) (q : TraceCandidate c p)
    {η : Ordinal} (hη : η ≤ p.length) (ξ : η.ToType) :
    ((p.atCandidate q).restrict η hη).node ξ =
      ((p.restrict η hη).atCandidate (q.restrict hη)).node ξ := by
  rfl

/-- The node map obtained by appending a supplied candidate value to a prefix. -/
noncomputable def snocNode {c : TraceColoring} {α : TraceCarrier}
    (p : TracePrefix α) (q : TraceCandidate c p) :
    (Order.succ p.length).ToType → TraceCarrier := fun ξ ↦
  if hξ : (ξ.toOrd : Ordinal) < p.length then
    p.node (Ordinal.ToType.mk ⟨(ξ.toOrd : Ordinal), hξ⟩)
  else
    q.value

/-- Append a supplied live candidate to a trace prefix. This is conditional on
the candidate `q`; it does not establish a candidate for the new prefix. -/
noncomputable def snoc {c : TraceColoring} {α : TraceCarrier}
    (p : TracePrefix α) (q : TraceCandidate c p) : TracePrefix α where
  length := Order.succ p.length
  length_le := Order.succ_le_iff.mpr q.live
  node := p.snocNode q
  node_lt_anchor := by
    intro ξ
    by_cases hξ : (ξ.toOrd : Ordinal) < p.length
    · simpa [TracePrefix.snocNode, hξ] using
        p.node_lt_anchor (Ordinal.ToType.mk ⟨(ξ.toOrd : Ordinal), hξ⟩)
    · simpa [TracePrefix.snocNode, hξ] using q.lt_anchor
  strictMono_node := by
    intro ξ ζ hξζ
    have hOrd : (ξ.toOrd : Ordinal) < (ζ.toOrd : Ordinal) :=
      ((Ordinal.ToType.mk (o := Order.succ p.length)).symm.lt_iff_lt).mpr hξζ
    by_cases hx : (ξ.toOrd : Ordinal) < p.length
    · by_cases hy : (ζ.toOrd : Ordinal) < p.length
      · have hOld :
          (Ordinal.ToType.mk ⟨(ξ.toOrd : Ordinal), hx⟩ : p.length.ToType) <
            Ordinal.ToType.mk ⟨(ζ.toOrd : Ordinal), hy⟩ :=
          (Ordinal.ToType.mk (o := p.length)).lt_iff_lt.mpr hOrd
        simpa [TracePrefix.snocNode, hx, hy] using p.strictMono_node hOld
      · simpa [TracePrefix.snocNode, hx, hy] using
          q.above_prefix (Ordinal.ToType.mk ⟨(ξ.toOrd : Ordinal), hx⟩)
    · have hxle : (ξ.toOrd : Ordinal) ≤ p.length :=
        Order.lt_succ_iff.mp ξ.toOrd.2
      have hxEq : (ξ.toOrd : Ordinal) = p.length :=
        le_antisymm hxle (le_of_not_gt hx)
      have hyle : (ζ.toOrd : Ordinal) ≤ p.length :=
        Order.lt_succ_iff.mp ζ.toOrd.2
      have hcontra : p.length < (ζ.toOrd : Ordinal) := by
        simpa [hxEq] using hOrd
      exact (not_lt_of_ge hyle hcontra).elim

/-- Appending a supplied live candidate keeps the prefix below the trace
cutoff. -/
theorem snoc_length_lt_traceHeight {c : TraceColoring} {α : TraceCarrier}
    (p : TracePrefix α) (q : TraceCandidate c p) :
    (p.snoc q).length < TraceHeight := by
  change Order.succ p.length < TraceHeight
  exact succ_lt_traceHeight q.live

/-- At an index inherited from the old prefix, `snoc` keeps the old node. -/
theorem snoc_node_of_lt {c : TraceColoring} {α : TraceCarrier}
    (p : TracePrefix α) (q : TraceCandidate c p)
    (ξ : (Order.succ p.length).ToType)
    (hξ : (ξ.toOrd : Ordinal) < p.length) :
    (p.snoc q).node ξ =
      p.node (Ordinal.ToType.mk ⟨(ξ.toOrd : Ordinal), hξ⟩) := by
  simp [TracePrefix.snoc, TracePrefix.snocNode, hξ]

/-- At the newly added index, `snoc` has the supplied candidate value. -/
theorem snoc_node_of_not_lt {c : TraceColoring} {α : TraceCarrier}
    (p : TracePrefix α) (q : TraceCandidate c p)
    (ξ : (Order.succ p.length).ToType)
    (hξ : ¬ (ξ.toOrd : Ordinal) < p.length) :
    (p.snoc q).node ξ = q.value := by
  simp [TracePrefix.snoc, TracePrefix.snocNode, hξ]

/-- The final index of an appended trace prefix. -/
noncomputable def snocLast {α : TraceCarrier} (p : TracePrefix α) :
    (Order.succ p.length).ToType :=
  Ordinal.ToType.mk ⟨p.length,
    Set.mem_Iio.mpr (Order.lt_succ_iff.mpr (le_refl _))⟩

theorem snocLast_toOrd {α : TraceCarrier} (p : TracePrefix α) :
    ((p.snocLast).toOrd : Ordinal) = p.length := by
  simp [TracePrefix.snocLast]

/-- The final node of an appended prefix is the supplied candidate value. -/
theorem snoc_node_last {c : TraceColoring} {α : TraceCarrier}
    (p : TracePrefix α) (q : TraceCandidate c p) :
    (p.snoc q).node p.snocLast = q.value := by
  apply TracePrefix.snoc_node_of_not_lt
  simp [TracePrefix.snocLast_toOrd]

/-- Embed an old prefix index into the corresponding index of an appended
prefix. -/
noncomputable def snocLift {α : TraceCarrier} (p : TracePrefix α)
    (ξ : p.length.ToType) : (Order.succ p.length).ToType :=
  Ordinal.ToType.mk ⟨(ξ.toOrd : Ordinal), Set.mem_Iio.mpr
    (Order.lt_succ_iff.mpr (le_of_lt (Set.mem_Iio.mp ξ.toOrd.2)))⟩

theorem snocLift_toOrd {α : TraceCarrier} (p : TracePrefix α)
    (ξ : p.length.ToType) : ((p.snocLift ξ).toOrd : Ordinal) = ξ.toOrd := by
  simp [TracePrefix.snocLift]

/-- The embedded old index retains its old node after conditional extension. -/
theorem snoc_node_lift {c : TraceColoring} {α : TraceCarrier}
    (p : TracePrefix α) (q : TraceCandidate c p) (ξ : p.length.ToType) :
    (p.snoc q).node (p.snocLift ξ) = p.node ξ := by
  have hlt : ((p.snocLift ξ).toOrd : Ordinal) < p.length := by
    rw [TracePrefix.snocLift_toOrd]
    exact Set.mem_Iio.mp ξ.toOrd.2
  rw [TracePrefix.snoc_node_of_lt p q (p.snocLift ξ) hlt]
  apply congrArg p.node
  calc
    Ordinal.ToType.mk ⟨((p.snocLift ξ).toOrd : Ordinal), Set.mem_Iio.mpr hlt⟩ =
        Ordinal.ToType.mk ξ.toOrd := by
      congr 1
      apply Subtype.ext
      simpa using p.snocLift_toOrd ξ
    _ = ξ := (Ordinal.ToType.mk (o := p.length)).apply_symm_apply ξ

/-- Every embedded old index precedes the new final index. -/
theorem snocLift_lt_last {α : TraceCarrier} (p : TracePrefix α)
    (ξ : p.length.ToType) : p.snocLift ξ < p.snocLast := by
  apply ((Ordinal.ToType.mk (o := Order.succ p.length)).symm.lt_iff_lt).mp
  change ((p.snocLift ξ).toOrd : Ordinal) < (p.snocLast.toOrd : Ordinal)
  rw [p.snocLift_toOrd, TracePrefix.snocLast_toOrd]
  exact Set.mem_Iio.mp ξ.toOrd.2

/-- Every index of an appended prefix is either inherited from the old prefix
or is the final index. -/
theorem snoc_index_lt_or_eq_last {α : TraceCarrier} (p : TracePrefix α)
    (ξ : (Order.succ p.length).ToType) :
    (ξ.toOrd : Ordinal) < p.length ∨ ξ = p.snocLast := by
  by_cases h : (ξ.toOrd : Ordinal) < p.length
  · exact Or.inl h
  · right
    have hle : (ξ.toOrd : Ordinal) ≤ p.length :=
      Order.lt_succ_iff.mp (Set.mem_Iio.mp ξ.toOrd.2)
    have heq : (ξ.toOrd : Ordinal) = p.length := le_antisymm hle (le_of_not_gt h)
    apply (Ordinal.ToType.mk (o := Order.succ p.length)).symm.injective
    apply Subtype.ext
    simpa only [TracePrefix.snocLast_toOrd] using heq

/-- The node range of a conditional successor extension consists exactly of
the old node range and the supplied candidate value. This is a local
decomposition and does not assert that a successor candidate exists. -/
theorem range_snoc_node {c : TraceColoring} {α : TraceCarrier}
    (p : TracePrefix α) (q : TraceCandidate c p) :
    Set.range (p.snoc q).node = Set.range p.node ∪ {q.value} := by
  ext x
  constructor
  · rintro ⟨ξ, rfl⟩
    rcases p.snoc_index_lt_or_eq_last ξ with hξ | rfl
    · left
      refine ⟨Ordinal.ToType.mk ⟨(ξ.toOrd : Ordinal), Set.mem_Iio.mpr hξ⟩, ?_⟩
      exact (TracePrefix.snoc_node_of_lt p q ξ hξ).symm
    · right
      simpa only [Set.mem_singleton_iff] using TracePrefix.snoc_node_last p q
  · intro hx
    rcases hx with hx | hx
    · rcases hx with ⟨ξ, rfl⟩
      exact ⟨p.snocLift ξ, p.snoc_node_lift q ξ⟩
    · rw [Set.mem_singleton_iff] at hx
      subst x
      exact ⟨p.snocLast, TracePrefix.snoc_node_last p q⟩

end TracePrefix

private theorem tracePair_congr {x y x' y' : TraceCarrier}
    (hx : x = x') (hy : y = y') (hxy : x ≠ y) (hx'y' : x' ≠ y') :
    tracePair x y hxy = tracePair x' y' hx'y' := by
  subst x
  subst y
  rfl

namespace TracePrefix

/-- Appending a supplied candidate preserves endhomogeneity to the fixed
endpoint; it asserts neither candidate existence nor a global trace. -/
theorem endhomogeneousTo_snoc {c : TraceColoring} {α : TraceCarrier}
    (p : TracePrefix α) (q : TraceCandidate c p)
    (hp : p.EndhomogeneousTo c) :
    (p.snoc q).EndhomogeneousTo c := by
  unfold EndhomogeneousTo at hp ⊢
  intro ξ ζ hξζ
  rcases p.snoc_index_lt_or_eq_last ζ with hζ | hζ
  · have hξ : (ξ.toOrd : Ordinal) < p.length :=
      lt_of_lt_of_le
        (((Ordinal.ToType.mk (o := Order.succ p.length)).symm.lt_iff_lt).mpr hξζ)
        (le_of_lt hζ)
    let ξ' : p.length.ToType :=
      Ordinal.ToType.mk ⟨(ξ.toOrd : Ordinal), hξ⟩
    let ζ' : p.length.ToType :=
      Ordinal.ToType.mk ⟨(ζ.toOrd : Ordinal), hζ⟩
    have hξζ' : ξ' < ζ' := by
      apply ((Ordinal.ToType.mk (o := p.length)).lt_iff_lt).mpr
      change (ξ.toOrd : Ordinal) < (ζ.toOrd : Ordinal)
      exact ((Ordinal.ToType.mk (o := Order.succ p.length)).symm.lt_iff_lt).mpr hξζ
    have hnodeξ : (p.snoc q).node ξ = p.node ξ' :=
      p.snoc_node_of_lt q ξ hξ
    have hnodeζ : (p.snoc q).node ζ = p.node ζ' :=
      p.snoc_node_of_lt q ζ hζ
    calc
      c (tracePair ((p.snoc q).node ξ) ((p.snoc q).node ζ)
          (ne_of_lt ((p.snoc q).node_lt_node hξζ))) =
          c (tracePair (p.node ξ') (p.node ζ')
            (ne_of_lt (p.node_lt_node hξζ'))) := by
              apply congrArg c
              exact tracePair_congr hnodeξ hnodeζ _ _
      _ = c (tracePair (p.node ξ') α (ne_of_lt (p.node_lt_anchor ξ'))) :=
          hp hξζ'
      _ = c (tracePair ((p.snoc q).node ξ) α
            (ne_of_lt ((p.snoc q).node_lt_anchor ξ))) := by
              apply congrArg c
              exact (tracePair_congr hnodeξ rfl _ _).symm
  · subst ζ
    rcases p.snoc_index_lt_or_eq_last ξ with hξ | hξ
    · let ξ' : p.length.ToType :=
        Ordinal.ToType.mk ⟨(ξ.toOrd : Ordinal), hξ⟩
      have hnodeξ : (p.snoc q).node ξ = p.node ξ' :=
        p.snoc_node_of_lt q ξ hξ
      have hlast : (p.snoc q).node p.snocLast = q.value :=
        p.snoc_node_last q
      calc
        c (tracePair ((p.snoc q).node ξ) ((p.snoc q).node p.snocLast)
            (ne_of_lt ((p.snoc q).node_lt_node hξζ))) =
            c (tracePair (p.node ξ') q.value
              (ne_of_lt (q.above_prefix ξ'))) := by
                apply congrArg c
                exact tracePair_congr hnodeξ hlast _ _
        _ = c (tracePair (p.node ξ') α (ne_of_lt (p.node_lt_anchor ξ'))) :=
            q.agrees ξ'
        _ = c (tracePair ((p.snoc q).node ξ) α
              (ne_of_lt ((p.snoc q).node_lt_anchor ξ))) := by
                apply congrArg c
                exact (tracePair_congr hnodeξ rfl _ _).symm
    · exact (lt_irrefl _ (hξ ▸ hξζ)).elim

end TracePrefix

namespace TraceCandidate

/-- Any candidate for an appended prefix retains the required colour agreement
against every node of the original prefix. This theorem remains conditional on
the appended-prefix candidate `r`. -/
theorem exists_agrees_snoc_old {c : TraceColoring} {α : TraceCarrier}
    (p : TracePrefix α) (q : TraceCandidate c p)
    (r : TraceCandidate c (p.snoc q)) (ξ : p.length.ToType) :
    ∃ h : p.node ξ < r.value,
      c (tracePair (p.node ξ) r.value (ne_of_lt h)) =
        c (tracePair (p.node ξ) α (ne_of_lt (p.node_lt_anchor ξ))) := by
  have hξsucc : (ξ.toOrd : Ordinal) < Order.succ p.length :=
    Order.lt_succ_iff.mpr (le_of_lt ξ.toOrd.2)
  let ξ' : (Order.succ p.length).ToType :=
    Ordinal.ToType.mk ⟨(ξ.toOrd : Ordinal), hξsucc⟩
  have hnode : (p.snoc q).node ξ' = p.node ξ := by
    simp [ξ', TracePrefix.snoc, TracePrefix.snocNode]
    intro hle
    exact (not_lt_of_ge hle ξ.toOrd.2).elim
  have hlt : p.node ξ < r.value := by
    rw [← hnode]
    exact r.above_prefix ξ'
  refine ⟨hlt, ?_⟩
  simpa [hnode] using r.agrees ξ'

/-- A candidate for an appended prefix lies above every inherited old node.
This remains conditional on the appended-prefix candidate `r`. -/
theorem snoc_old_value_lt {c : TraceColoring} {α : TraceCarrier}
    (p : TracePrefix α) (q : TraceCandidate c p)
    (r : TraceCandidate c (p.snoc q)) (ξ : p.length.ToType) :
    p.node ξ < r.value := by
  rw [← p.snoc_node_lift q ξ]
  exact r.above_prefix (p.snocLift ξ)

/-- A candidate for an appended prefix agrees with the anchor colour at every
inherited old node. This remains conditional on the candidate `r`. -/
theorem agrees_snoc_old {c : TraceColoring} {α : TraceCarrier}
    (p : TracePrefix α) (q : TraceCandidate c p)
    (r : TraceCandidate c (p.snoc q)) (ξ : p.length.ToType) :
    c (tracePair (p.node ξ) r.value
      (ne_of_lt (snoc_old_value_lt p q r ξ))) =
      c (tracePair (p.node ξ) α (ne_of_lt (p.node_lt_anchor ξ))) := by
  have h := r.agrees (p.snocLift ξ)
  simpa only [TracePrefix.snoc_node_lift] using h

/-- A candidate for an appended prefix lies above the appended value. This
remains conditional on the appended-prefix candidate `r`. -/
theorem snoc_value_lt {c : TraceColoring} {α : TraceCarrier}
    (p : TracePrefix α) (q : TraceCandidate c p)
    (r : TraceCandidate c (p.snoc q)) : q.value < r.value := by
  have h := r.above_prefix p.snocLast
  simpa [TracePrefix.snoc_node_last] using h

/-- A conditional successor extension only narrows the values eligible for a
candidate: every candidate for the appended prefix was already a candidate for
the old prefix. -/
theorem valueSet_snoc_subset {c : TraceColoring} {α : TraceCarrier}
    (p : TracePrefix α) (q : TraceCandidate c p) :
    valueSet c (p.snoc q) ⊆ valueSet c p := by
  intro x hx
  rcases hx with ⟨r, hr⟩
  refine ⟨{
    live := q.live
    value := r.value
    lt_anchor := r.lt_anchor
    above_prefix := fun ξ => snoc_old_value_lt p q r ξ
    agrees := fun ξ => by
      simpa using agrees_snoc_old p q r ξ
  }, hr⟩

/-- Every conditional successor candidate is both an old candidate and above
the appended value. -/
theorem valueSet_snoc_subset_inter_Ioi {c : TraceColoring} {α : TraceCarrier}
    (p : TracePrefix α) (q : TraceCandidate c p) :
    valueSet c (p.snoc q) ⊆ valueSet c p ∩ Set.Ioi q.value := by
  intro x hx
  rcases hx with ⟨r, hr⟩
  refine ⟨?_, ?_⟩
  · exact ⟨{
      live := q.live
      value := r.value
      lt_anchor := r.lt_anchor
      above_prefix := fun ξ => snoc_old_value_lt p q r ξ
      agrees := fun ξ => by
        simpa using agrees_snoc_old p q r ξ
    }, hr⟩
  · simpa [← hr] using snoc_value_lt p q r

/-- Conditional localization of the canonical successor minimum. -/
theorem least_snoc_value_mem_inter_Ioi {c : TraceColoring} {α : TraceCarrier}
    (p : TracePrefix α) (q : TraceCandidate c p)
    (h : Nonempty (TraceCandidate c (p.snoc q))) :
    (least h).value ∈ valueSet c p ∩ Set.Ioi q.value := by
  apply valueSet_snoc_subset_inter_Ioi p q
  exact ⟨least h, rfl⟩

/-- Conditional strict growth of least candidate values across a supplied
successor extension. -/
theorem least_value_lt_least_snoc {c : TraceColoring} {α : TraceCarrier}
    (p : TracePrefix α) (q : TraceCandidate c p)
    (hp : Nonempty (TraceCandidate c p))
    (hs : Nonempty (TraceCandidate c (p.snoc q))) :
    (least hp).value < (least hs).value := by
  exact lt_of_le_of_lt (least_value_le hp q)
    (Set.mem_Ioi.mp (least_snoc_value_mem_inter_Ioi p q hs).2)

/-- A candidate for an appended prefix agrees with the anchor colour at its
newly appended node. -/
theorem agrees_snoc_last {c : TraceColoring} {α : TraceCarrier}
    (p : TracePrefix α) (q : TraceCandidate c p)
    (r : TraceCandidate c (p.snoc q)) :
    c (tracePair q.value r.value (ne_of_lt (snoc_value_lt p q r))) =
      c (tracePair q.value α (ne_of_lt q.lt_anchor)) := by
  have h := r.agrees p.snocLast
  simpa [TracePrefix.snoc_node_last] using h

/-- A compatible old candidate supplies a candidate for the appended prefix.
The compatibility condition is exactly the new colour agreement; this does
not assert that such a candidate exists. -/
theorem nonempty_snoc_of_compatible_candidate {c : TraceColoring}
    {α : TraceCarrier} (p : TracePrefix α) (q r : TraceCandidate c p)
    (hqr : q.value < r.value)
    (hagree :
      c (tracePair q.value r.value (ne_of_lt hqr)) =
        c (tracePair q.value α (ne_of_lt q.lt_anchor))) :
    Nonempty (TraceCandidate c (p.snoc q)) := by
  refine ⟨{
    live := p.snoc_length_lt_traceHeight q
    value := r.value
    lt_anchor := r.lt_anchor
    above_prefix := ?_
    agrees := ?_
  }⟩
  · intro ξ
    rcases p.snoc_index_lt_or_eq_last ξ with hξ | rfl
    · let ξ' : p.length.ToType :=
        Ordinal.ToType.mk ⟨(ξ.toOrd : Ordinal), hξ⟩
      have hnode : (p.snoc q).node ξ = p.node ξ' :=
        p.snoc_node_of_lt q ξ hξ
      rw [hnode]
      exact r.above_prefix ξ'
    · simpa only [TracePrefix.snoc_node_last] using hqr
  · intro ξ
    rcases p.snoc_index_lt_or_eq_last ξ with hξ | rfl
    · let ξ' : p.length.ToType :=
        Ordinal.ToType.mk ⟨(ξ.toOrd : Ordinal), hξ⟩
      have hnode : (p.snoc q).node ξ = p.node ξ' :=
        p.snoc_node_of_lt q ξ hξ
      calc
        c (tracePair ((p.snoc q).node ξ) r.value
            (ne_of_lt (by
              rw [hnode]
              exact r.above_prefix ξ'))) =
            c (tracePair (p.node ξ') r.value
              (ne_of_lt (r.above_prefix ξ'))) := by
                apply congrArg c
                exact tracePair_congr hnode rfl _ _
        _ = c (tracePair (p.node ξ') α
              (ne_of_lt (p.node_lt_anchor ξ'))) := r.agrees ξ'
        _ = c (tracePair ((p.snoc q).node ξ) α
              (ne_of_lt (by
                rw [hnode]
                exact p.node_lt_anchor ξ'))) := by
                  apply congrArg c
                  exact (tracePair_congr hnode rfl _ _).symm
    · simpa only [TracePrefix.snoc_node_last] using hagree

/-- Exact conditional successor-existence criterion. -/
theorem nonempty_snoc_iff_exists_compatible {c : TraceColoring}
    {α : TraceCarrier} (p : TracePrefix α) (q : TraceCandidate c p) :
    Nonempty (TraceCandidate c (p.snoc q)) ↔
      ∃ r : TraceCandidate c p, ∃ hqr : q.value < r.value,
        c (tracePair q.value r.value (ne_of_lt hqr)) =
          c (tracePair q.value α (ne_of_lt q.lt_anchor)) := by
  constructor
  · rintro ⟨r⟩
    rcases valueSet_snoc_subset p q ⟨r, rfl⟩ with ⟨rOld, hvalue⟩
    refine ⟨rOld, ?_, ?_⟩
    · rw [hvalue]
      exact snoc_value_lt p q r
    · simpa only [hvalue] using agrees_snoc_last p q r
  · rintro ⟨r, hqr, hagree⟩
    exact nonempty_snoc_of_compatible_candidate p q r hqr hagree

end TraceCandidate

end ErdosRado
end TriangleHost
end TripleSystem
/-! ### Upstream module `Erdos593/TripleSystem/ErdosRado/CanonicalTree.lean` -/

/-!
# Conditional canonical trace tree

This is a source-facing interface for a *supplied* coherent trace system.  It
does not construct a trace system from a coloring, assert a global choice
principle, or state the eventual partition relation.  The construction of an
inhabitant belongs upstream; reduced-color coding and its injectivity belong
downstream.
-/

namespace TripleSystem.TriangleHost.ErdosRado

/-- An ordinal-indexed coherent trace family supplied for a fixed coloring.

`node a h` is the trace entry at index `eta`, where `h : eta < height a`.
The terminal case `height a = TraceHeight` is allowed. -/
structure CoherentTraceSystem (c : TraceColoring) where
  height : TraceCarrier → Ordinal
  height_le : ∀ a, height a ≤ TraceHeight
  node : ∀ (a : TraceCarrier) {eta : Ordinal}, eta < height a → TraceCarrier
  node_lt_anchor : ∀ (a : TraceCarrier) {eta : Ordinal} (heta : eta < height a),
    node a heta < a
  node_strict : ∀ (a : TraceCarrier) {eta zeta : Ordinal}
    (heta : eta < height a) (hzeta : zeta < height a), eta < zeta →
    node a heta < node a hzeta
  coherent_height : ∀ (a : TraceCarrier) {eta : Ordinal} (heta : eta < height a),
    height (node a heta) = eta
  coherent_prefix : ∀ (a : TraceCarrier) {eta zeta : Ordinal}
    (heta : eta < height a) (hzetaChild : zeta < height (node a heta))
    (hzetaParent : zeta < height a),
    node (node a heta) hzetaChild = node a hzetaParent

namespace CoherentTraceSystem

variable {c : TraceColoring} (T : CoherentTraceSystem c)

/-- The supplied trace of an endpoint, packaged as a `TracePrefix`. -/
noncomputable def tracePrefix (a : TraceCarrier) : TracePrefix a where
  length := T.height a
  length_le := T.height_le a
  node eta := T.node a (Set.mem_Iio.mp eta.toOrd.2)
  node_lt_anchor eta := T.node_lt_anchor a (Set.mem_Iio.mp eta.toOrd.2)
  strictMono_node := by
    intro eta theta heta
    apply T.node_strict a (Set.mem_Iio.mp eta.toOrd.2)
      (Set.mem_Iio.mp theta.toOrd.2)
    exact (Ordinal.ToType.mk (o := T.height a)).symm.lt_iff_lt.mpr heta

@[simp]
theorem tracePrefix_length (a : TraceCarrier) :
    (T.tracePrefix a).length = T.height a :=
  rfl

@[simp]
theorem tracePrefix_node (a : TraceCarrier) (eta : (T.height a).ToType) :
    (T.tracePrefix a).node eta = T.node a (Set.mem_Iio.mp eta.toOrd.2) :=
  rfl

/-- Every earlier supplied node sees every later supplied node in the same
colour as it sees the endpoint. -/
def IsEndhomogeneous : Prop :=
  ∀ (a : TraceCarrier) {eta zeta : Ordinal}
      (heta : eta < T.height a) (hzeta : zeta < T.height a) (h : eta < zeta),
      c (tracePair (T.node a heta) (T.node a hzeta)
        (ne_of_lt (T.node_strict a heta hzeta h))) =
        c (tracePair (T.node a heta) a
          (ne_of_lt (T.node_lt_anchor a heta)))

/-- A trace entry is a predecessor of the endpoint containing it. -/
def predecessor (b a : TraceCarrier) : Prop :=
  ∃ (eta : Ordinal) (heta : eta < T.height a), T.node a heta = b

theorem predecessor_lt {b a : TraceCarrier} (h : T.predecessor b a) : b < a := by
  rcases h with ⟨eta, heta, rfl⟩
  exact T.node_lt_anchor _ heta

theorem predecessor_height {b a : TraceCarrier} (h : T.predecessor b a) :
    ∃ eta : Ordinal, eta < T.height a ∧ T.height b = eta := by
  rcases h with ⟨eta, heta, rfl⟩
  exact ⟨eta, heta, T.coherent_height _ heta⟩

theorem predecessor_height_lt {b a : TraceCarrier} (h : T.predecessor b a) :
    T.height b < T.height a := by
  rcases T.predecessor_height h with ⟨eta, heta, hb⟩
  simpa [hb] using heta

/-- Coherence makes the trace predecessor relation transitive. -/
theorem predecessor_trans {d b a : TraceCarrier}
    (hdb : T.predecessor d b) (hba : T.predecessor b a) :
    T.predecessor d a := by
  rcases hba with ⟨eta, heta, rfl⟩
  rcases hdb with ⟨zeta, hzeta, hd⟩
  have hzeta_eta : zeta < eta := by
    simpa [T.coherent_height _ heta] using hzeta
  have hzeta_a : zeta < T.height a := hzeta_eta.trans heta
  refine ⟨zeta, hzeta_a, ?_⟩
  rw [← T.coherent_prefix _ heta hzeta hzeta_a]
  exact hd

theorem predecessor_subrelation :
    Subrelation T.predecessor (fun b a : TraceCarrier => b < a) :=
  fun h => T.predecessor_lt h

theorem predecessor_wellFounded : WellFounded T.predecessor := by
  refine wellFounded_lt.mono ?_
  intro b a h
  exact T.predecessor_lt h

theorem predecessor_isWellFounded : WellFounded T.predecessor :=
  T.predecessor_wellFounded

/-- The well-founded rank of a trace node for the predecessor relation. -/
noncomputable def treeRank (a : TraceCarrier) : Ordinal :=
  @WellFounded.rank TraceCarrier T.predecessor T.predecessor_wellFounded a

theorem treeRank_lt_of_predecessor {b a : TraceCarrier}
    (h : T.predecessor b a) : T.treeRank b < T.treeRank a := by
  have : WellFounded T.predecessor := T.predecessor_wellFounded
  exact WellFounded.rank_lt_of_rel h

theorem treeRank_eq_iSup (a : TraceCarrier) :
    T.treeRank a =
      ⨆ b : {b : TraceCarrier // T.predecessor b a},
        Order.succ (T.treeRank b) := by
  unfold treeRank
  have : WellFounded T.predecessor := T.predecessor_wellFounded
  exact WellFounded.rank_eq _ _

/-- The trace height is exactly the well-founded rank of its endpoint.

This is a theorem of the supplied interface, not an additional coherence field. -/
theorem treeRank_eq_height (a : TraceCarrier) : T.treeRank a = T.height a := by
  refine (wellFounded_lt : WellFounded (fun x y : TraceCarrier => x < y)).induction
    (C := fun x => T.treeRank x = T.height x) a ?_
  intro a ih
  apply le_antisymm
  · rw [T.treeRank_eq_iSup a]
    apply Ordinal.iSup_le
    rintro ⟨b, hb⟩
    rcases hb with ⟨eta, heta, rfl⟩
    rw [ih _ (T.node_lt_anchor a heta), T.coherent_height a heta]
    exact Order.succ_le_iff.mpr heta
  · by_contra hnot
    have hrank_lt_height : T.treeRank a < T.height a :=
      lt_of_not_ge hnot
    have hnode_lt : T.node a hrank_lt_height < a :=
      T.node_lt_anchor a hrank_lt_height
    have hpred : T.predecessor (T.node a hrank_lt_height) a :=
      ⟨T.treeRank a, hrank_lt_height, rfl⟩
    have hdown := T.treeRank_lt_of_predecessor hpred
    rw [ih _ hnode_lt, T.coherent_height a hrank_lt_height] at hdown
    exact (lt_irrefl _ hdown)

/-- The nodes whose supplied trace height is `rho`. -/
def level (rho : Ordinal) : Set TraceCarrier := {a | T.height a = rho}

end CoherentTraceSystem

end TripleSystem.TriangleHost.ErdosRado
/-! ### Upstream module `Erdos593/TripleSystem/ErdosRado/CanonicalLevelCode.lean` -/

/-!
# Conditional canonical level codes

This file records the code supplied by a coherent trace system.  It proves
injectivity only under explicit endhomogeneity and genuine stopping
hypotheses.  The missing source-native construction is responsible for
building a system satisfying those hypotheses.
-/

namespace TripleSystem.TriangleHost.ErdosRado
namespace CoherentTraceSystem

variable {c : TraceColoring} (T : CoherentTraceSystem c)

private theorem tracePair_congr {x y x' y' : TraceCarrier}
    (hx : x = x') (hy : y = y') (hxy : x ≠ y) (hx'y' : x' ≠ y') :
    tracePair x y hxy = tracePair x' y' hx'y' := by
  subst x
  subst y
  rfl

/-- Include a coordinate of a smaller ordinal in a larger one. -/
noncomputable def liftLevelIndex {delta rho : Ordinal} (h : delta < rho)
    (xi : delta.ToType) : rho.ToType :=
  Ordinal.ToType.mk ⟨(xi.toOrd : Ordinal),
    (Set.mem_Iio.mp xi.toOrd.2).trans h⟩

@[simp]
theorem liftLevelIndex_toOrd {delta rho : Ordinal} (h : delta < rho)
    (xi : delta.ToType) :
    ((liftLevelIndex h xi).toOrd : Ordinal) = xi.toOrd := by
  simp [liftLevelIndex]

/-- The ordinal represented by a coordinate of `rho.ToType`. -/
noncomputable def levelIndex (rho : Ordinal) (zeta : rho.ToType) : Ordinal :=
  zeta.toOrd.1

/-- A coordinate of `rho.ToType` denotes an ordinal strictly below `rho`. -/
theorem levelIndex_lt (rho : Ordinal) (zeta : rho.ToType) :
    levelIndex rho zeta < rho :=
  zeta.toOrd.2

/-- A level-code coordinate is a valid trace index for its endpoint. -/
theorem levelIndex_lt_height (rho : Ordinal) (a : T.level rho)
    (zeta : rho.ToType) :
    levelIndex rho zeta < T.height a.1 := by
  rw [a.2]
  exact levelIndex_lt rho zeta

/-- The trace node addressed by a code coordinate. -/
noncomputable def levelNode (rho : Ordinal) (a : T.level rho)
    (zeta : rho.ToType) : TraceCarrier :=
  T.node a.1 (T.levelIndex_lt_height rho a zeta)

/-- A node below a level node is the corresponding node of the original
endpoint. -/
theorem levelNode_levelNode (rho : Ordinal) (a : T.level rho)
    (zeta : rho.ToType) (xi : (levelIndex rho zeta).ToType) :
    T.levelNode (levelIndex rho zeta)
        ⟨T.levelNode rho a zeta, by
          exact T.coherent_height a.1 (T.levelIndex_lt_height rho a zeta)⟩ xi =
      T.levelNode rho a
        (liftLevelIndex (levelIndex_lt rho zeta) xi) := by
  have hparent : levelIndex (levelIndex rho zeta) xi < T.height a.1 := by
    rw [a.2]
    exact (levelIndex_lt (levelIndex rho zeta) xi).trans
      (levelIndex_lt rho zeta)
  have hcoherent := T.coherent_prefix a.1
    (T.levelIndex_lt_height rho a zeta)
    (T.levelIndex_lt_height (levelIndex rho zeta)
      ⟨T.levelNode rho a zeta, by
        exact T.coherent_height a.1 (T.levelIndex_lt_height rho a zeta)⟩ xi)
    hparent
  have hord :
      levelIndex rho (liftLevelIndex (levelIndex_lt rho zeta) xi) =
        levelIndex (levelIndex rho zeta) xi := by
    simp [levelIndex, liftLevelIndex]
  simpa only [levelNode, hord] using hcoherent

/-- Every node used by a level code lies below the endpoint. -/
theorem levelNode_lt_anchor (rho : Ordinal) (a : T.level rho)
    (zeta : rho.ToType) :
    T.levelNode rho a zeta < a.1 :=
  T.node_lt_anchor a.1 (T.levelIndex_lt_height rho a zeta)

/-- The trace of an endpoint on a fixed supplied level. -/
noncomputable def levelTracePrefix (rho : Ordinal) (a : T.level rho) :
    TracePrefix a.1 where
  length := rho
  length_le := by
    rw [← a.2]
    exact T.height_le a.1
  node := T.levelNode rho a
  node_lt_anchor := T.levelNode_lt_anchor rho a
  strictMono_node := by
    intro xi zeta hxizeta
    apply T.node_strict a.1 (T.levelIndex_lt_height rho a xi)
      (T.levelIndex_lt_height rho a zeta)
    exact (Ordinal.ToType.mk (o := rho)).symm.lt_iff_lt.mpr hxizeta

@[simp]
theorem levelTracePrefix_node (rho : Ordinal) (a : T.level rho)
    (xi : rho.ToType) :
    (T.levelTracePrefix rho a).node xi = T.levelNode rho a xi :=
  rfl

/-- The fixed-level trace prefix inherits endhomogeneity from the coherent
system. -/
theorem levelTracePrefix_endhomogeneous (hend : T.IsEndhomogeneous)
    (rho : Ordinal) (a : T.level rho) :
    (T.levelTracePrefix rho a).EndhomogeneousTo c := by
  intro xi zeta hxizeta
  have hord : levelIndex rho xi < levelIndex rho zeta :=
    (Ordinal.ToType.mk (o := rho)).symm.lt_iff_lt.mpr hxizeta
  exact hend a.1 (T.levelIndex_lt_height rho a xi)
    (T.levelIndex_lt_height rho a zeta) hord

/-- The coloring code of an endpoint at a fixed supplied trace height. -/
noncomputable def levelCode (rho : Ordinal) (a : T.level rho) :
    rho.ToType -> Nat :=
  fun zeta =>
    c (tracePair (T.levelNode rho a zeta) a.1
      (ne_of_lt (T.levelNode_lt_anchor rho a zeta)))

/-- A coordinate of the level code is the color of the corresponding trace face. -/
@[simp] theorem levelCode_apply (rho : Ordinal) (a : T.level rho)
    (zeta : rho.ToType) :
    T.levelCode rho a zeta =
      c (tracePair (T.levelNode rho a zeta) a.1
        (ne_of_lt (T.levelNode_lt_anchor rho a zeta))) :=
  rfl

/-- The code of a trace node is the corresponding restriction of its
endpoint's code. -/
theorem levelCode_levelNode (hend : T.IsEndhomogeneous)
    (rho : Ordinal) (a : T.level rho) (zeta : rho.ToType) :
    T.levelCode (levelIndex rho zeta)
        ⟨T.levelNode rho a zeta, by
          exact T.coherent_height a.1 (T.levelIndex_lt_height rho a zeta)⟩ =
      fun xi => T.levelCode rho a
        (liftLevelIndex (levelIndex_lt rho zeta) xi) := by
  funext xi
  let xi' := liftLevelIndex (levelIndex_lt rho zeta) xi
  have hxizeta : levelIndex rho xi' < levelIndex rho zeta := by
    simpa [xi', levelIndex, liftLevelIndex] using
      (levelIndex_lt (levelIndex rho zeta) xi)
  have hxi : levelIndex rho xi' < T.height a.1 :=
    T.levelIndex_lt_height rho a xi'
  have hzeta : levelIndex rho zeta < T.height a.1 :=
    T.levelIndex_lt_height rho a zeta
  have hcolor := hend a.1 hxi hzeta hxizeta
  have hnode_lt : T.levelNode rho a xi' < T.levelNode rho a zeta := by
    exact T.node_strict a.1 hxi hzeta hxizeta
  have hnode_ne : T.levelNode rho a xi' ≠ T.levelNode rho a zeta :=
    ne_of_lt hnode_lt
  unfold levelCode
  calc
    c (tracePair
        (T.levelNode (levelIndex rho zeta)
          ⟨T.levelNode rho a zeta, by
            exact T.coherent_height a.1 (T.levelIndex_lt_height rho a zeta)⟩ xi)
        (T.levelNode rho a zeta) _) =
        c (tracePair (T.levelNode rho a xi') (T.levelNode rho a zeta) _) := by
          apply congrArg c
          exact tracePair_congr (T.levelNode_levelNode rho a zeta xi) rfl _ hnode_ne
    _ = c (tracePair (T.levelNode rho a xi') a.1 _) := by
      simpa only [levelNode] using hcolor

/-- The downstream fixed-level separation obligation for source-native traces.

This is only a proposition here. It is not a theorem of `CoherentTraceSystem`.
-/
def LevelCodeInjective (rho : Ordinal) : Prop :=
  Function.Injective (T.levelCode rho)

/-- If two distinct ordered endpoints have the same nodes and the same level
code, the smaller endpoint is a forbidden candidate below the larger one. -/
theorem traceCandidate_of_lt_of_levelCode_eq
    (rho : Ordinal) (a b : T.level rho) (hrho : rho < TraceHeight)
    (hab : a.1 < b.1)
    (hnodes : ∀ zeta : rho.ToType,
      T.levelNode rho a zeta = T.levelNode rho b zeta)
    (hcode : T.levelCode rho a = T.levelCode rho b) :
    Nonempty (TraceCandidate c (T.levelTracePrefix rho b)) := by
  refine ⟨{
    live := hrho
    value := a.1
    lt_anchor := hab
    above_prefix := ?_
    agrees := ?_
  }⟩
  · intro zeta
    show T.levelNode rho b zeta < a.1
    rw [← hnodes zeta]
    exact T.levelNode_lt_anchor rho a zeta
  · intro zeta
    have hnode := hnodes zeta
    calc
      c (tracePair ((T.levelTracePrefix rho b).node zeta) a.1 _) =
          c (tracePair (T.levelNode rho a zeta) a.1 _) := by
            apply congrArg c
            exact tracePair_congr
              ((T.levelTracePrefix_node rho b zeta).trans hnode.symm) rfl _ _
      _ = c (tracePair (T.levelNode rho b zeta) b.1 _) :=
        congrFun hcode zeta

/-- Endhomogeneity, coherence, and genuine stopping at every short endpoint
make the reduced colour code injective on each short level. -/
theorem levelCodeInjective_of_stopped
    (hend : T.IsEndhomogeneous)
    (hstop : ∀ (rho : Ordinal) (a : T.level rho), rho < TraceHeight →
      ¬ Nonempty (TraceCandidate c (T.levelTracePrefix rho a)))
    (rho : Ordinal) (hrho : rho < TraceHeight) :
    T.LevelCodeInjective rho := by
  refine (wellFounded_lt : WellFounded (fun x y : Ordinal => x < y)).induction
    (C := fun theta => theta < TraceHeight -> T.LevelCodeInjective theta)
    rho ?_ hrho
  intro theta ih htheta a b hcode
  have hnodes : ∀ zeta : theta.ToType,
      T.levelNode theta a zeta = T.levelNode theta b zeta := by
    intro zeta
    have hchild :
        (⟨T.levelNode theta a zeta, by
          exact T.coherent_height a.1 (T.levelIndex_lt_height theta a zeta)⟩ :
            T.level (levelIndex theta zeta)) =
        ⟨T.levelNode theta b zeta, by
          exact T.coherent_height b.1 (T.levelIndex_lt_height theta b zeta)⟩ := by
      apply ih (levelIndex theta zeta) (levelIndex_lt theta zeta)
        ((levelIndex_lt theta zeta).trans htheta)
      rw [T.levelCode_levelNode hend theta a zeta,
        T.levelCode_levelNode hend theta b zeta]
      funext xi
      exact congrFun hcode (liftLevelIndex (levelIndex_lt theta zeta) xi)
    exact congrArg Subtype.val hchild
  apply Subtype.ext
  by_contra hab
  rcases lt_or_gt_of_ne hab with hablt | hbalt
  · exact hstop theta b htheta <|
      T.traceCandidate_of_lt_of_levelCode_eq theta a b htheta hablt hnodes hcode
  · exact hstop theta a htheta <|
      T.traceCandidate_of_lt_of_levelCode_eq theta b a htheta hbalt
        (fun zeta ↦ (hnodes zeta).symm) hcode.symm

end CoherentTraceSystem
end TripleSystem.TriangleHost.ErdosRado
/-! ### Upstream module `Erdos593/TripleSystem/ErdosRado/TraceLimit.lean` -/

/-!
# Coherent limit prefixes for canonical traces

This module isolates the limit-stage construction used by a later canonical
trace recursion.  It assumes an exact prefix at each stage below a
successor-limit ordinal together with literal initial-segment coherence, and
forms their diagonal union.  It can also package all restrictions of an
existing prefix as a coherent chain.  It does not construct candidates or a
global trace recursion.
-/

namespace TripleSystem
namespace TriangleHost
namespace ErdosRado

open scoped Cardinal Ordinal

namespace TracePrefix

/-- Canonical inclusion of an index from a shorter prefix length into a longer
prefix length. -/
noncomputable def liftIndex {α : TraceCarrier} {p q : TracePrefix α}
    (h : p.length ≤ q.length) (ξ : p.length.ToType) : q.length.ToType :=
  q.restrictIndex h ξ

theorem liftIndex_toOrd {α : TraceCarrier} {p q : TracePrefix α}
    (h : p.length ≤ q.length) (ξ : p.length.ToType) :
    ((liftIndex h ξ).toOrd : Ordinal) = ξ.toOrd := by
  simp [liftIndex, TracePrefix.restrictIndex]

/-- `p` is literally the initial segment of `q` on its own ordinal domain. -/
def IsInitialSegment {α : TraceCarrier} (p q : TracePrefix α) : Prop :=
  ∃ h : p.length ≤ q.length,
    ∀ ξ : p.length.ToType, q.node (liftIndex h ξ) = p.node ξ

/-- A family containing an exact prefix at every stage below `o`, with
literal coherence under the canonical ordinal inclusions. -/
structure LimitChain (α : TraceCarrier) (o : Ordinal) where
  stage : o.ToType → TracePrefix α
  length_eq : ∀ η, (stage η).length = η.toOrd
  coherent : ∀ {η θ : o.ToType}, η ≤ θ →
    IsInitialSegment (stage η) (stage θ)

namespace LimitChain

/-- The coherent chain of all proper restrictions of a supplied prefix.

This constructor contains no existence argument: it only packages the
initial segments already present in `p`. -/
noncomputable def ofPrefix {α : TraceCarrier} (p : TracePrefix α)
    (o : Ordinal) (ho : o ≤ p.length) : LimitChain α o where
  stage η := p.restrict η.toOrd <| by
    exact (le_of_lt (Set.mem_Iio.mp η.toOrd.2)).trans ho
  length_eq η := rfl
  coherent := by
    intro η θ hηθ
    have hord : (η.toOrd : Ordinal) ≤ θ.toOrd := by
      exact (Ordinal.ToType.mk (o := o)).symm.monotone hηθ
    let hη : (η.toOrd : Ordinal) ≤ p.length :=
      (le_of_lt (Set.mem_Iio.mp η.toOrd.2)).trans ho
    let hθ : (θ.toOrd : Ordinal) ≤ p.length :=
      (le_of_lt (Set.mem_Iio.mp θ.toOrd.2)).trans ho
    let hlen : (p.restrict η.toOrd hη).length ≤
        (p.restrict θ.toOrd hθ).length := hord
    refine ⟨hlen, ?_⟩
    intro ξ
    show p.node (p.restrictIndex hθ (liftIndex hlen ξ)) = p.node (p.restrictIndex hη ξ)
    apply congrArg p.node
    apply (Ordinal.ToType.mk (o := p.length)).symm.injective
    apply Subtype.ext
    exact (p.restrictIndex_toOrd hθ (liftIndex hlen ξ)).trans
      (((p.restrict θ.toOrd hθ).restrictIndex_toOrd hlen ξ).trans
        (p.restrictIndex_toOrd hη ξ).symm)

/-- The stage immediately after an index, available because the target
ordinal is a successor-limit ordinal. -/
noncomputable def nextStage {α : TraceCarrier} {o : Ordinal}
    (_F : LimitChain α o) (ho : Order.IsSuccLimit o)
    (ξ : o.ToType) : o.ToType :=
  Ordinal.ToType.mk ⟨Order.succ (ξ.toOrd : Ordinal),
    Set.mem_Iio.mpr (ho.succ_lt (Set.mem_Iio.mp ξ.toOrd.2))⟩

theorem nextStage_toOrd {α : TraceCarrier} {o : Ordinal}
    (F : LimitChain α o) (ho : Order.IsSuccLimit o)
    (ξ : o.ToType) :
    ((F.nextStage ho ξ).toOrd : Ordinal) =
      Order.succ (ξ.toOrd : Ordinal) := by
  simp [nextStage]

/-- The occurrence of `ξ` in its immediate successor stage. -/
noncomputable def diagonalIndex {α : TraceCarrier} {o : Ordinal}
    (F : LimitChain α o) (ho : Order.IsSuccLimit o)
    (ξ : o.ToType) : (F.stage (F.nextStage ho ξ)).length.ToType :=
  Ordinal.ToType.mk ⟨(ξ.toOrd : Ordinal), Set.mem_Iio.mpr (by
    rw [F.length_eq, F.nextStage_toOrd]
    exact Order.lt_succ (ξ.toOrd : Ordinal))⟩

theorem diagonalIndex_toOrd {α : TraceCarrier} {o : Ordinal}
    (F : LimitChain α o) (ho : Order.IsSuccLimit o)
    (ξ : o.ToType) :
    ((F.diagonalIndex ho ξ).toOrd : Ordinal) = ξ.toOrd := by
  simp [diagonalIndex]

/-- The diagonal union node assignment. -/
noncomputable def limitNode {α : TraceCarrier} {o : Ordinal}
    (F : LimitChain α o) (ho : Order.IsSuccLimit o) :
    o.ToType → TraceCarrier := fun ξ =>
  (F.stage (F.nextStage ho ξ)).node (F.diagonalIndex ho ξ)

/-- The occurrence of `ξ` in any later stage `η`. -/
noncomputable def indexAt {α : TraceCarrier} {o : Ordinal}
    (F : LimitChain α o) {η : o.ToType} (ξ : o.ToType)
    (hξη : (ξ.toOrd : Ordinal) < η.toOrd) :
    (F.stage η).length.ToType :=
  Ordinal.ToType.mk ⟨(ξ.toOrd : Ordinal), Set.mem_Iio.mpr (by
    rw [F.length_eq]
    exact hξη)⟩

theorem indexAt_toOrd {α : TraceCarrier} {o : Ordinal}
    (F : LimitChain α o) {η : o.ToType} (ξ : o.ToType)
    (hξη : (ξ.toOrd : Ordinal) < η.toOrd) :
    ((F.indexAt ξ hξη).toOrd : Ordinal) = ξ.toOrd := by
  simp [indexAt]

/-- A diagonal node agrees with its occurrence in every later supplied stage. -/
theorem limitNode_eq_stage {α : TraceCarrier} {o : Ordinal}
    (F : LimitChain α o) (ho : Order.IsSuccLimit o)
    {η : o.ToType} (ξ : o.ToType)
    (hξη : (ξ.toOrd : Ordinal) < η.toOrd) :
    F.limitNode ho ξ = (F.stage η).node (F.indexAt ξ hξη) := by
  have hnext : F.nextStage ho ξ ≤ η := by
    apply (Ordinal.ToType.mk (o := o)).symm.le_iff_le.mp
    change ((F.nextStage ho ξ).toOrd : Ordinal) ≤ η.toOrd
    rw [F.nextStage_toOrd]
    exact Order.succ_le_iff.mpr hξη
  rcases F.coherent hnext with ⟨hlen, hnode⟩
  calc
    F.limitNode ho ξ =
        (F.stage (F.nextStage ho ξ)).node (F.diagonalIndex ho ξ) := rfl
    _ = (F.stage η).node (liftIndex hlen (F.diagonalIndex ho ξ)) :=
      (hnode (F.diagonalIndex ho ξ)).symm
    _ = (F.stage η).node (F.indexAt ξ hξη) := by
      apply congrArg (F.stage η).node
      apply (Ordinal.ToType.mk (o := (F.stage η).length)).symm.injective
      apply Subtype.ext
      simp [liftIndex_toOrd, diagonalIndex_toOrd, indexAt_toOrd]

/-- Union of a coherent exact-stage family at a successor-limit length.
The construction assumes the whole coherent family and does not construct a
chain or candidate. -/
noncomputable def limitPrefix {α : TraceCarrier} {o : Ordinal}
    (F : LimitChain α o) (ho : Order.IsSuccLimit o)
    (hheight : o ≤ TraceHeight) : TracePrefix α where
  length := o
  length_le := hheight
  node := F.limitNode ho
  node_lt_anchor := by
    intro ξ
    exact (F.stage (F.nextStage ho ξ)).node_lt_anchor
      (F.diagonalIndex ho ξ)
  strictMono_node := by
    intro ξ ζ hξζ
    have hOrd : (ξ.toOrd : Ordinal) < ζ.toOrd :=
      ((Ordinal.ToType.mk (o := o)).symm.lt_iff_lt).mpr hξζ
    let η := F.nextStage ho ζ
    have hζη : (ζ.toOrd : Ordinal) < η.toOrd := by
      dsimp [η]
      rw [F.nextStage_toOrd]
      exact Order.lt_succ (ζ.toOrd : Ordinal)
    have hξη : (ξ.toOrd : Ordinal) < η.toOrd := hOrd.trans hζη
    rw [F.limitNode_eq_stage ho ξ hξη,
      F.limitNode_eq_stage ho ζ hζη]
    apply (F.stage η).strictMono_node
    apply (Ordinal.ToType.mk (o := (F.stage η).length)).lt_iff_lt.mpr
    simpa [F.indexAt_toOrd] using hOrd

/-- Every supplied stage is an initial segment of the diagonal limit prefix. -/
theorem stage_isInitialSegment_limitPrefix {α : TraceCarrier} {o : Ordinal}
    (F : LimitChain α o) (ho : Order.IsSuccLimit o)
    (hheight : o ≤ TraceHeight) (η : o.ToType) :
    IsInitialSegment (F.stage η) (F.limitPrefix ho hheight) := by
  let hlen : (F.stage η).length ≤ (F.limitPrefix ho hheight).length := by
    change (F.stage η).length ≤ o
    rw [F.length_eq]
    exact le_of_lt (Set.mem_Iio.mp η.toOrd.2)
  refine ⟨hlen, ?_⟩
  intro ξ
  have hξη : ((liftIndex hlen ξ).toOrd : Ordinal) < η.toOrd := by
    rw [liftIndex_toOrd, ← F.length_eq]
    exact Set.mem_Iio.mp ξ.toOrd.2
  change F.limitNode ho (liftIndex hlen ξ) = (F.stage η).node ξ
  rw [F.limitNode_eq_stage ho (liftIndex hlen ξ) hξη]
  apply congrArg (F.stage η).node
  calc
    F.indexAt (liftIndex hlen ξ) hξη =
        Ordinal.ToType.mk ξ.toOrd := by
      apply congrArg (Ordinal.ToType.mk (o := (F.stage η).length))
      apply Subtype.ext
      exact liftIndex_toOrd hlen ξ
    _ = ξ :=
      (Ordinal.ToType.mk (o := (F.stage η).length)).apply_symm_apply ξ

/-- Stagewise endhomogeneity survives the coherent diagonal union.  This
theorem assumes endhomogeneity of every supplied stage; it creates no stages
and no candidates. -/
theorem endhomogeneous_limitPrefix {α : TraceCarrier} {o : Ordinal}
    (F : LimitChain α o) (ho : Order.IsSuccLimit o)
    (hheight : o ≤ TraceHeight) (c : TraceColoring)
    (hend : ∀ η, (F.stage η).EndhomogeneousTo c) :
    (F.limitPrefix ho hheight).EndhomogeneousTo c := by
  change ∀ ⦃ξ ζ : o.ToType⦄ (h : ξ < ζ),
    c (tracePair (F.limitNode ho ξ) (F.limitNode ho ζ) _) =
      c (tracePair (F.limitNode ho ξ) α _)
  intro ξ ζ hξζ
  have hOrd : (ξ.toOrd : Ordinal) < ζ.toOrd :=
    ((Ordinal.ToType.mk (o := o)).symm.lt_iff_lt).mpr hξζ
  let η := F.nextStage ho ζ
  have hζη : (ζ.toOrd : Ordinal) < η.toOrd := by
    dsimp [η]
    rw [F.nextStage_toOrd]
    exact Order.lt_succ (ζ.toOrd : Ordinal)
  have hξη : (ξ.toOrd : Ordinal) < η.toOrd := hOrd.trans hζη
  have hstage : F.indexAt ξ hξη < F.indexAt ζ hζη := by
    apply (Ordinal.ToType.mk (o := (F.stage η).length)).lt_iff_lt.mpr
    simpa [F.indexAt_toOrd] using hOrd
  have hx := F.limitNode_eq_stage ho ξ hξη
  have hz := F.limitNode_eq_stage ho ζ hζη
  simpa only [hx, hz] using hend η hstage

end LimitChain
end TracePrefix
end ErdosRado
end TriangleHost
end TripleSystem
/-! ### Upstream module `Erdos593/TripleSystem/ErdosRado/TransfiniteIteration.lean` -/

/-!
# Transfinite set iteration for the Erdos--Rado trace route

This file records the Mathlib transfinite-recursion interface used by the
canonical-trace route. It is deliberately generic: a later construction must
supply the inflationary extension step and prove that its added trace nodes
satisfy the required coloring invariants.
-/

namespace TripleSystem
namespace TriangleHost
namespace ErdosRado
namespace TraceIteration

/-- A potential trace entry records the ordinal stage and the selected carrier point. -/
abbrev TraceStage : Type 1 := Ordinal × TraceCarrier

/-- The complete lattice on which the trace-extension step is iterated. -/
abbrev TraceStageSet : Type 1 := Set TraceStage

variable (step : TraceStageSet → TraceStageSet)

/-- The transfinite run of a trace-extension step, initialized at the empty set. -/
noncomputable def run (eta : Ordinal) : TraceStageSet :=
  transfiniteIterate step eta ∅

/-- The zero stage of the trace run is empty. -/
@[simp]
theorem run_zero : run step 0 = ∅ := by
  change transfiniteIterate step (0 : Ordinal) (∅ : TraceStageSet) = ∅
  rw [← Ordinal.bot_eq_zero]
  exact transfiniteIterate_bot step (∅ : TraceStageSet)

/-- A successor stage applies the extension step once. -/
theorem run_succ (eta : Ordinal) (h_eta : ¬ IsMax eta) :
    run step (Order.succ eta) = step (run step eta) := by
  simpa [run] using
    (transfiniteIterate_succ step (∅ : TraceStageSet) eta h_eta)

/-- Ordinals have no maximal element, so the successor rewrite has no side condition. -/
theorem run_succ_ordinal (eta : Ordinal) :
    run step (Order.succ eta) = step (run step eta) := by
  exact run_succ step eta (not_isMax eta)

/-- A limit stage is the supremum of all earlier stages. -/
theorem run_limit (eta : Ordinal) (h_eta : Order.IsSuccLimit eta) :
    run step eta = ⨆ xi : Set.Iio eta, run step xi.1 := by
  simpa [run] using
    (transfiniteIterate_limit step (∅ : TraceStageSet) eta h_eta)

/-- Inflationarity of the extension step makes the transfinite run monotone. -/
theorem monotone_run (hinfl : ∀ s : TraceStageSet, s ⊆ step s) :
    Monotone (run step) := by
  exact monotone_transfiniteIterate step ∅ hinfl

end TraceIteration
end ErdosRado
end TriangleHost
end TripleSystem
/-! ### Upstream module `Erdos593/TripleSystem/ErdosRado/TraceGraph.lean` -/

/-!
# Graph representation of trace prefixes

The source recursion is most naturally iterated on sets of coordinate–value pairs,
whereas the local trace API uses dependent ordinal-indexed prefixes.  This
module is the small conversion layer between those representations.  It makes
no candidate-existence or global-coherence assertion.
-/

namespace TripleSystem
namespace TriangleHost
namespace ErdosRado

open scoped Cardinal Ordinal

namespace TracePrefix

/-- The graph of a trace prefix, recording each ordinal coordinate and its
carrier value. -/
def graph {a : TraceCarrier} (p : TracePrefix a) :
    TraceIteration.TraceStageSet :=
  {z | ∃ ξ : p.length.ToType,
    z = ((ξ.toOrd : Ordinal), p.node ξ)}

@[simp]
theorem graph_empty (a : TraceCarrier) :
    (empty a).graph = ∅ := by
  ext z
  constructor
  · rintro ⟨ξ, _⟩
    have hξ : (ξ.toOrd : Ordinal) < 0 := Set.mem_Iio.mp ξ.toOrd.2
    exact (not_lt_of_ge bot_le hξ).elim
  · intro hz
    exact hz.elim

/-- Restricting a prefix cuts its graph off at the new ordinal length. -/
theorem graph_restrict {a : TraceCarrier} (p : TracePrefix a)
    {η : Ordinal} (hη : η ≤ p.length) :
    (p.restrict η hη).graph = p.graph ∩ {z | z.1 < η} := by
  ext z
  constructor
  · rintro ⟨ξ, rfl⟩
    refine ⟨?_, Set.mem_ofPred.mpr (Set.mem_Iio.mp ξ.toOrd.2)⟩
    refine ⟨p.restrictIndex hη ξ, ?_⟩
    apply Prod.ext
    · exact (p.restrictIndex_toOrd hη ξ).symm
    · rfl
  · rintro ⟨⟨ξ, rfl⟩, hξη⟩
    let ζ : η.ToType := Ordinal.ToType.mk ⟨ξ.toOrd, hξη⟩
    have hζOrd : (ζ.toOrd : Ordinal) = ξ.toOrd := by
      simp [ζ, Ordinal.ToType.toOrd]
    have hindex : p.restrictIndex hη ζ = ξ := by
      apply (Ordinal.ToType.mk (o := p.length)).symm.injective
      apply Subtype.ext
      rw [p.restrictIndex_toOrd hη]
      exact hζOrd
    refine ⟨ζ, ?_⟩
    apply Prod.ext
    · exact hζOrd.symm
    · simp only [restrict_node, hindex]

/-- Restricting through a successor coordinate consists of the preceding
restriction together with the value at that coordinate. -/
theorem graph_restrict_succ {a : TraceCarrier} (p : TracePrefix a)
    {eta : Ordinal} (heta : Order.succ eta ≤ p.length) :
    (p.restrict (Order.succ eta) heta).graph =
      (p.restrict eta ((Order.le_succ eta).trans heta)).graph ∪
        {((eta : Ordinal), p.node (Ordinal.ToType.mk
          ⟨eta, (Order.lt_succ eta).trans_le heta⟩))} := by
  rw [graph_restrict, graph_restrict]
  ext z
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hz, hzsucc⟩
    rcases lt_or_eq_of_le (Order.lt_succ_iff.mp hzsucc) with hlt | heq
    · exact Or.inl ⟨hz, hlt⟩
    · right
      rcases hz with ⟨xi, rfl⟩
      let i : p.length.ToType := Ordinal.ToType.mk
        ⟨eta, (Order.lt_succ eta).trans_le heta⟩
      have hiord : (i.toOrd : Ordinal) = eta := by
        exact congrArg Subtype.val
          ((Ordinal.ToType.mk (o := p.length)).symm_apply_apply
            ⟨eta, (Order.lt_succ eta).trans_le heta⟩)
      have hxiord : (xi.toOrd : Ordinal) = eta := heq
      have hxi : xi = i := by
        apply (Ordinal.ToType.mk (o := p.length)).symm.injective
        apply Subtype.ext
        exact hxiord.trans hiord.symm
      subst xi
      apply Prod.ext
      · exact hiord
      · rfl
  · rintro (⟨hz, hlt⟩ | rfl)
    · exact ⟨hz, hlt.trans (Order.lt_succ eta)⟩
    · let i : p.length.ToType := Ordinal.ToType.mk
        ⟨eta, (Order.lt_succ eta).trans_le heta⟩
      have hiord : (i.toOrd : Ordinal) = eta := by
        exact congrArg Subtype.val
          ((Ordinal.ToType.mk (o := p.length)).symm_apply_apply
            ⟨eta, (Order.lt_succ eta).trans_le heta⟩)
      refine ⟨⟨i, ?_⟩, Order.lt_succ eta⟩
      apply Prod.ext
      · exact hiord.symm
      · rfl

/-- Appending a candidate adds exactly the stage at the old prefix length. -/
theorem graph_snoc {c : TraceColoring} {a : TraceCarrier}
    (p : TracePrefix a) (q : TraceCandidate c p) :
    (p.snoc q).graph = p.graph ∪ {((p.length : Ordinal), q.value)} := by
  ext z
  constructor
  · rintro ⟨ξ, rfl⟩
    by_cases hξ : (ξ.toOrd : Ordinal) < p.length
    · left
      refine ⟨Ordinal.ToType.mk ⟨ξ.toOrd, hξ⟩, ?_⟩
      apply Prod.ext
      · simp [Ordinal.ToType.toOrd]
      · exact p.snoc_node_of_lt q ξ hξ
    · right
      have hle : (ξ.toOrd : Ordinal) ≤ p.length :=
        Order.lt_succ_iff.mp ξ.toOrd.2
      have heq : (ξ.toOrd : Ordinal) = p.length :=
        le_antisymm hle (le_of_not_gt hξ)
      simp only [Set.mem_singleton_iff]
      apply Prod.ext
      · exact heq
      · exact p.snoc_node_of_not_lt q ξ hξ
  · rintro (hz | hz)
    · rcases hz with ⟨ξ, rfl⟩
      refine ⟨p.snocLift ξ, ?_⟩
      apply Prod.ext
      · exact (p.snocLift_toOrd ξ).symm
      · exact (p.snoc_node_lift q ξ).symm
    · rw [Set.mem_singleton_iff] at hz
      subst z
      refine ⟨p.snocLast, ?_⟩
      apply Prod.ext
      · exact (p.snocLast_toOrd).symm
      · exact (p.snoc_node_last q).symm

/-- The graph of a coherent diagonal limit is exactly the union of the
graphs supplied at its proper stages. -/
theorem LimitChain.graph_limitPrefix {a : TraceCarrier} {o : Ordinal}
    (F : LimitChain a o) (ho : Order.IsSuccLimit o)
    (hheight : o ≤ TraceHeight) :
    (F.limitPrefix ho hheight).graph =
      ⋃ η : o.ToType, (F.stage η).graph := by
  ext z
  constructor
  · rintro ⟨ξ, rfl⟩
    rw [Set.mem_iUnion]
    refine ⟨F.nextStage ho ξ, ?_⟩
    refine ⟨F.diagonalIndex ho ξ, ?_⟩
    apply Prod.ext
    · exact (F.diagonalIndex_toOrd ho ξ).symm
    · rfl
  · rw [Set.mem_iUnion]
    rintro ⟨η, ξ, rfl⟩
    rcases F.stage_isInitialSegment_limitPrefix ho hheight η with
      ⟨hlen, hnode⟩
    refine ⟨liftIndex hlen ξ, ?_⟩
    apply Prod.ext
    · exact (liftIndex_toOrd hlen ξ).symm
    · exact (hnode ξ).symm

end TracePrefix

namespace TraceIteration

/-- The length represented by a stage graph is the supremum of the successors
of its coordinates.  The successor is essential: the raw supremum would give
the wrong answer for successor-length prefixes. -/
noncomputable def historyLength (s : TraceStageSet) : Ordinal :=
  sSup ((fun z : TraceStage => z.1 + 1) '' s)

/-- The graph representation remembers the exact length of a prefix. -/
@[simp]
theorem historyLength_graph {a : TraceCarrier} (p : TracePrefix a) :
    historyLength p.graph = p.length := by
  apply le_antisymm
  · apply csSup_le'
    rintro _ ⟨z, ⟨ξ, rfl⟩, rfl⟩
    exact Order.succ_le_iff.mpr (Set.mem_Iio.mp ξ.toOrd.2)
  · refine le_of_forall_lt fun β hβ => ?_
    let ξ : p.length.ToType := Ordinal.ToType.mk ⟨β, hβ⟩
    have hb : BddAbove ((fun z : TraceStage => z.1 + 1) '' p.graph) := by
      refine ⟨p.length, ?_⟩
      rintro _ ⟨z, ⟨ζ, rfl⟩, rfl⟩
      exact Order.succ_le_iff.mpr (Set.mem_Iio.mp ζ.toOrd.2)
    let z : TraceStage := (β, p.node ξ)
    have hz : z ∈ p.graph := by
      refine ⟨ξ, ?_⟩
      simp [z, ξ, Ordinal.ToType.toOrd]
    exact (lt_add_one β).trans_le (le_csSup hb ⟨z, hz, rfl⟩)

end TraceIteration

namespace TracePrefix

/-- The graph representation determines a trace prefix uniquely. -/
theorem graph_injective {a : TraceCarrier} :
    Function.Injective (@graph a) := by
  intro p q hgraph
  have hlength : p.length = q.length := by
    have h := congrArg TraceIteration.historyLength hgraph
    simpa using h
  cases p with
  | mk plen ple pnode panchor pmono =>
    cases q with
    | mk qlen qle qnode qanchor qmono =>
      dsimp at hlength
      subst qlen
      congr 1
      apply funext
      intro xi
      have hz : (@graph a (TracePrefix.mk plen ple pnode panchor pmono))
          ((xi.toOrd : Ordinal), pnode xi) := Exists.intro xi rfl
      rw [hgraph] at hz
      cases hz with
      | intro zeta hzeta =>
        have hxizeta : xi = zeta := by
          apply (Ordinal.ToType.mk (o := plen)).symm.injective
          apply Subtype.ext
          exact congrArg Prod.fst hzeta
        subst zeta
        exact congrArg Prod.snd hzeta

/-- Inclusion between prefix graphs is exactly the usual initial-segment
relation.  This is the bridge used to recover coherent prefix chains from the
monotonicity of a set-valued transfinite run. -/
theorem isInitialSegment_of_graph_subset {a : TraceCarrier}
    {p q : TracePrefix a} (hgraph : p.graph ⊆ q.graph) :
    p.IsInitialSegment q := by
  have hlength : p.length ≤ q.length := by
    refine le_of_forall_lt fun β hβ ↦ ?_
    let ξ : p.length.ToType := Ordinal.ToType.mk ⟨β, hβ⟩
    have hz : ((β : Ordinal), p.node ξ) ∈ p.graph := by
      refine ⟨ξ, ?_⟩
      apply Prod.ext
      · simp [ξ, Ordinal.ToType.toOrd]
      · rfl
    rcases hgraph hz with ⟨ζ, hζ⟩
    have hβζ : β = (ζ.toOrd : Ordinal) := congrArg Prod.fst hζ
    rw [hβζ]
    exact Set.mem_Iio.mp ζ.toOrd.2
  refine ⟨hlength, fun ξ ↦ ?_⟩
  have hz : ((ξ.toOrd : Ordinal), p.node ξ) ∈ p.graph := ⟨ξ, rfl⟩
  rcases hgraph hz with ⟨ζ, hζ⟩
  have hindex : liftIndex hlength ξ = ζ := by
    apply (Ordinal.ToType.mk (o := q.length)).symm.injective
    apply Subtype.ext
    rw [liftIndex_toOrd]
    exact congrArg Prod.fst hζ
  rw [hindex]
  exact (congrArg Prod.snd hζ).symm

theorem graph_subset_of_isInitialSegment {a : TraceCarrier}
    {p q : TracePrefix a} (hpq : p.IsInitialSegment q) :
    p.graph ⊆ q.graph := by
  rcases hpq with ⟨hlength, hnode⟩
  rintro z ⟨ξ, rfl⟩
  refine ⟨liftIndex hlength ξ, ?_⟩
  apply Prod.ext
  · exact (liftIndex_toOrd hlength ξ).symm
  · exact (hnode ξ).symm

theorem graph_subset_iff_isInitialSegment {a : TraceCarrier}
    {p q : TracePrefix a} :
    p.graph ⊆ q.graph ↔ p.IsInitialSegment q :=
  ⟨isInitialSegment_of_graph_subset, graph_subset_of_isInitialSegment⟩

end TracePrefix

end ErdosRado
end TriangleHost
end TripleSystem
/-! ### Upstream module `Erdos593/TripleSystem/ErdosRado/SourceRecursion.lean` -/

/-!
# The stopped source recursion

This module defines a guarded extension step on stage graphs and iterates it
transfinitely.  A graph outside the image of `TracePrefix.graph` is left
fixed.  Later modules prove the source-canonical invariant of runs from the
empty graph; that invariant is not assumed by this definition.
-/

namespace TripleSystem
namespace TriangleHost
namespace ErdosRado

open scoped Cardinal Ordinal

namespace TraceIteration

/-- A stage set represents a trace below `a` when it is the graph of some
prefix below that endpoint. -/
def RepresentsAt (a : TraceCarrier) (s : TraceStageSet) : Prop :=
  ∃ p : TracePrefix a, p.graph = s

/-- Every concrete prefix graph is represented at its endpoint. -/
theorem representsAt_graph {a : TraceCarrier} (p : TracePrefix a) :
    RepresentsAt a p.graph :=
  ⟨p, rfl⟩

/-- Decode a represented stage set to one witnessing prefix. -/
noncomputable def decodedPrefix {a : TraceCarrier} {s : TraceStageSet}
    (hs : RepresentsAt a s) : TracePrefix a :=
  Classical.choose hs

@[simp]
theorem decodedPrefix_graph {a : TraceCarrier} {s : TraceStageSet}
    (hs : RepresentsAt a s) : (decodedPrefix hs).graph = s := by
  exact Classical.choose_spec hs

/-- Graph injectivity makes decoding independent of the existential witness. -/
@[simp]
theorem decodedPrefix_eq {a : TraceCarrier} (p : TracePrefix a)
    (hs : RepresentsAt a p.graph) : decodedPrefix hs = p := by
  exact TracePrefix.graph_injective (decodedPrefix_graph hs)

private theorem least_value_eq_of_prefix_eq {c : TraceColoring}
    {a : TraceCarrier} {p q : TracePrefix a} (hpq : p = q)
    (hp : Nonempty (TraceCandidate c p))
    (hq : Nonempty (TraceCandidate c q)) :
    (TraceCandidate.least hp).value = (TraceCandidate.least hq).value := by
  subst q
  rfl

/-- Extend a represented graph by its least candidate, and leave stopped or
non-representable graphs fixed. -/
noncomputable def sourceStep (c : TraceColoring) (a : TraceCarrier)
    (s : TraceStageSet) : TraceStageSet := by
  classical
  exact
    if hs : RepresentsAt a s then
      if hp : Nonempty (TraceCandidate c (decodedPrefix hs)) then
        s ∪ {(((decodedPrefix hs).length : Ordinal),
          (TraceCandidate.least hp).value)}
      else
        s
    else
      s

theorem sourceStep_of_invalid (c : TraceColoring) (a : TraceCarrier)
    (s : TraceStageSet) (hs : ¬ RepresentsAt a s) :
    sourceStep c a s = s := by
  simp [sourceStep, hs]

theorem sourceStep_of_stopped (c : TraceColoring) (a : TraceCarrier)
    {s : TraceStageSet} (hs : RepresentsAt a s)
    (hp : ¬ Nonempty (TraceCandidate c (decodedPrefix hs))) :
    sourceStep c a s = s := by
  simp [sourceStep, hs, hp]

theorem sourceStep_of_extendable (c : TraceColoring) (a : TraceCarrier)
    {s : TraceStageSet} (hs : RepresentsAt a s)
    (hp : Nonempty (TraceCandidate c (decodedPrefix hs))) :
    sourceStep c a s =
      s ∪ {(((decodedPrefix hs).length : Ordinal),
        (TraceCandidate.least hp).value)} := by
  simp [sourceStep, hs, hp]

/-- On an extendable represented graph, the step is exactly `snoc` of the
decoded prefix by its least candidate. -/
theorem sourceStep_of_extendable_graph (c : TraceColoring) (a : TraceCarrier)
    {s : TraceStageSet} (hs : RepresentsAt a s)
    (hp : Nonempty (TraceCandidate c (decodedPrefix hs))) :
    sourceStep c a s =
      ((decodedPrefix hs).snoc (TraceCandidate.least hp)).graph := by
  rw [sourceStep_of_extendable c a hs hp,
    TracePrefix.graph_snoc, decodedPrefix_graph]

/-- On a concrete extendable prefix graph, the source step appends its least
candidate. -/
theorem sourceStep_graph_of_extendable (c : TraceColoring)
    {a : TraceCarrier} (p : TracePrefix a)
    (hp : Nonempty (TraceCandidate c p)) :
    sourceStep c a p.graph =
      (p.snoc (TraceCandidate.least hp)).graph := by
  let hs : RepresentsAt a p.graph := representsAt_graph p
  have hdecode : decodedPrefix hs = p := decodedPrefix_eq p hs
  have hp' : Nonempty (TraceCandidate c (decodedPrefix hs)) := by
    simpa only [hdecode] using hp
  have hvalue : (TraceCandidate.least hp').value =
      (TraceCandidate.least hp).value :=
    least_value_eq_of_prefix_eq hdecode hp' hp
  rw [TracePrefix.graph_snoc,
    sourceStep_of_extendable c a hs hp']
  rw [congrArg TracePrefix.length hdecode, hvalue]

/-- On a concrete stopped prefix graph, the source step remains fixed. -/
theorem sourceStep_graph_of_stopped (c : TraceColoring)
    {a : TraceCarrier} (p : TracePrefix a)
    (hp : ¬ Nonempty (TraceCandidate c p)) :
    sourceStep c a p.graph = p.graph := by
  let hs : RepresentsAt a p.graph := representsAt_graph p
  have hdecode : decodedPrefix hs = p := decodedPrefix_eq p hs
  apply sourceStep_of_stopped c a hs
  simpa only [hdecode] using hp

/-- A source step never removes a recorded stage. -/
theorem sourceStep_inflationary (c : TraceColoring) (a : TraceCarrier) :
    ∀ s : TraceStageSet, s ⊆ sourceStep c a s := by
  intro s
  by_cases hs : RepresentsAt a s
  · by_cases hp : Nonempty (TraceCandidate c (decodedPrefix hs))
    · rw [sourceStep_of_extendable c a hs hp]
      exact Set.subset_union_left
    · rw [sourceStep_of_stopped c a hs hp]
  · rw [sourceStep_of_invalid c a s hs]

/-- The transfinite source run below a fixed endpoint. -/
noncomputable def sourceRun (c : TraceColoring) (a : TraceCarrier)
    (η : Ordinal) : TraceStageSet :=
  run (sourceStep c a) η

@[simp]
theorem sourceRun_zero (c : TraceColoring) (a : TraceCarrier) :
    sourceRun c a 0 = ∅ := by
  exact run_zero (sourceStep c a)

theorem sourceRun_succ (c : TraceColoring) (a : TraceCarrier) (η : Ordinal) :
    sourceRun c a (Order.succ η) = sourceStep c a (sourceRun c a η) := by
  exact run_succ_ordinal (sourceStep c a) η

theorem sourceRun_limit (c : TraceColoring) (a : TraceCarrier) (η : Ordinal)
    (hη : Order.IsSuccLimit η) :
    sourceRun c a η = ⋃ ξ : Set.Iio η, sourceRun c a ξ.1 := by
  exact run_limit (sourceStep c a) η hη

theorem monotone_sourceRun (c : TraceColoring) (a : TraceCarrier) :
    Monotone (sourceRun c a) := by
  exact monotone_run (sourceStep c a) (sourceStep_inflationary c a)

/-- Once a source run reaches a stopped prefix graph, every later stage is
that same graph. -/
theorem sourceRun_eq_graph_of_stopped (c : TraceColoring)
    {a : TraceCarrier} (p : TracePrefix a)
    (hp : ¬ Nonempty (TraceCandidate c p))
    {η : Ordinal} (hη : sourceRun c a η = p.graph) :
    ∀ {θ : Ordinal}, η ≤ θ → sourceRun c a θ = p.graph := by
  intro θ hηθ
  induction θ using Ordinal.limitRecOn with
  | zero =>
      have hηzero : η = 0 :=
        le_antisymm hηθ (bot_le : (0 : Ordinal) ≤ η)
      simpa [hηzero] using hη
  | add_one θ ih =>
      by_cases hηθ' : η ≤ θ
      · rw [← Order.succ_eq_add_one, sourceRun_succ, ih hηθ',
          sourceStep_graph_of_stopped c p hp]
      · have hθη : θ < η := lt_of_not_ge hηθ'
        have hsuccη : θ + 1 ≤ η := by
          rw [← Order.succ_eq_add_one]
          exact Order.succ_le_of_lt hθη
        have : η = θ + 1 := le_antisymm hηθ hsuccη
        simpa [this] using hη
  | limit θ hθ ih =>
      by_cases heq : η = θ
      · simpa [heq] using hη
      · have hlt : η < θ := hηθ.lt_of_ne heq
        rw [sourceRun_limit c a θ hθ]
        apply le_antisymm
        · refine iSup_le fun ξ ↦ ?_
          by_cases hηξ : η ≤ ξ.1
          · exact le_of_eq (ih ξ.1 ξ.2 hηξ)
          · rw [← hη]
            exact monotone_sourceRun c a (le_of_not_ge hηξ)
        · rw [← hη]
          exact le_iSup (fun ξ : Set.Iio θ ↦ sourceRun c a ξ.1)
            ⟨η, hlt⟩

end TraceIteration
end ErdosRado
end TriangleHost
end TripleSystem
/-! ### Upstream module `Erdos593/TripleSystem/ErdosRado/SourceCanonical.lean` -/

/-!
# Source-canonical trace prefixes

A prefix is source-canonical when every node was chosen by the same local
rule: at coordinate `ξ`, take the least candidate available after the nodes
at earlier coordinates.  The invariant records a least-candidate witness at
each coordinate.  Candidate proof objects need not be equal, but two least
candidates have the same underlying value.

The closure lemmas below show that source-canonicality survives restriction,
one least-candidate extension, and coherent limits.
-/

namespace TripleSystem
namespace TriangleHost
namespace ErdosRado

open scoped Cardinal Ordinal

namespace TracePrefix

/-- The strict initial segment of `p` before the coordinate `ξ`. -/
noncomputable def before {a : TraceCarrier} (p : TracePrefix a)
    (ξ : p.length.ToType) : TracePrefix a :=
  p.restrict ξ.toOrd (le_of_lt (Set.mem_Iio.mp ξ.toOrd.2))

@[simp]
theorem before_length {a : TraceCarrier} (p : TracePrefix a)
    (ξ : p.length.ToType) : (p.before ξ).length = ξ.toOrd :=
  rfl

/-- Every recorded node was chosen as a least candidate for the prefix
strictly before its coordinate. -/
def IsSourceCanonicalFor {a : TraceCarrier} (p : TracePrefix a)
    (c : TraceColoring) : Prop :=
  ∀ ξ : p.length.ToType,
    ∃ q : TraceCandidate c (p.before ξ),
      q.IsLeast ∧ q.value = p.node ξ

theorem isSourceCanonicalFor_empty (c : TraceColoring) (a : TraceCarrier) :
    (empty a).IsSourceCanonicalFor c := by
  intro ξ
  have hξ : (ξ.toOrd : Ordinal) < 0 := Set.mem_Iio.mp ξ.toOrd.2
  exact (not_lt_of_ge bot_le hξ).elim

private theorem before_restrict_eq {a : TraceCarrier} (p : TracePrefix a)
    {η : Ordinal} (hη : η ≤ p.length) (ξ : η.ToType) :
    (p.restrict η hη).before ξ = p.before (p.restrictIndex hη ξ) := by
  apply graph_injective
  unfold before
  rw [graph_restrict, graph_restrict, graph_restrict]
  ext z
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  have hord : ((p.restrictIndex hη ξ).toOrd : Ordinal) =
      (ξ.toOrd : Ordinal) := p.restrictIndex_toOrd hη ξ
  constructor
  · rintro ⟨⟨hz, hzη⟩, hzξ⟩
    rw [hord]
    exact ⟨hz, hzξ⟩
  · rintro ⟨hz, hzξ⟩
    have hξη : (ξ.toOrd : Ordinal) < η := Set.mem_Iio.mp ξ.toOrd.2
    rw [hord] at hzξ
    have hzη : z.1 < η := hzξ.trans hξη
    exact ⟨⟨hz, hzη⟩, hzξ⟩

theorem IsSourceCanonicalFor.restrict {c : TraceColoring}
    {a : TraceCarrier} {p : TracePrefix a}
    (hp : p.IsSourceCanonicalFor c) {η : Ordinal} (hη : η ≤ p.length) :
    (p.restrict η hη).IsSourceCanonicalFor c := by
  intro ξ
  rcases hp (p.restrictIndex hη ξ) with ⟨q, hq, hvalue⟩
  rw [before_restrict_eq p hη ξ]
  exact ⟨q, hq, hvalue⟩

/-- Restricting the larger member of an initial-segment pair recovers the
smaller prefix. -/
theorem restrict_eq_of_isInitialSegment {a : TraceCarrier}
    (p q : TracePrefix a) (hseg : p.IsInitialSegment q) :
    q.restrict p.length hseg.choose = p := by
  apply graph_injective
  rw [graph_restrict]
  ext z
  constructor
  · rintro ⟨⟨ζ, rfl⟩, hζ⟩
    let ξ : p.length.ToType :=
      Ordinal.ToType.mk ⟨(ζ.toOrd : Ordinal), hζ⟩
    refine ⟨ξ, ?_⟩
    apply Prod.ext
    · simp [ξ, Ordinal.ToType.toOrd]
    · have hnode := hseg.choose_spec ξ
      simpa [ξ, liftIndex, TracePrefix.restrictIndex] using hnode
  · rintro ⟨ξ, rfl⟩
    refine ⟨?_, Set.mem_ofPred.mpr (Set.mem_Iio.mp ξ.toOrd.2)⟩
    refine ⟨liftIndex hseg.choose ξ, ?_⟩
    apply Prod.ext
    · exact (liftIndex_toOrd hseg.choose ξ).symm
    · exact (hseg.choose_spec ξ).symm

private theorem before_snoc_of_lt_eq {c : TraceColoring}
    {a : TraceCarrier} (p : TracePrefix a) (q : TraceCandidate c p)
    (ζ : (p.snoc q).length.ToType) (hζ : (ζ.toOrd : Ordinal) < p.length) :
    (p.snoc q).before ζ =
      p.before (Ordinal.ToType.mk ⟨(ζ.toOrd : Ordinal), hζ⟩) := by
  apply graph_injective
  unfold before
  rw [graph_restrict, graph_restrict, graph_snoc]
  ext z
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hz | rfl, hzζ⟩
    · refine ⟨hz, ?_⟩
      simpa [Ordinal.ToType.toOrd] using hzζ
    · exact (not_lt_of_ge (le_of_lt hζ) hzζ).elim
  · rintro ⟨hz, hzζ⟩
    refine ⟨Or.inl hz, ?_⟩
    simpa [Ordinal.ToType.toOrd] using hzζ

private theorem before_snoc_of_not_lt_eq {c : TraceColoring}
    {a : TraceCarrier} (p : TracePrefix a) (q : TraceCandidate c p)
    (ζ : (p.snoc q).length.ToType)
    (hζ : ¬ (ζ.toOrd : Ordinal) < p.length) :
    (p.snoc q).before ζ = p := by
  have hbound : (ζ.toOrd : Ordinal) < Order.succ p.length := by
    have h := Set.mem_Iio.mp ζ.toOrd.2
    change (ζ.toOrd : Ordinal) < Order.succ p.length at h
    exact h
  have heq : (ζ.toOrd : Ordinal) = p.length :=
    le_antisymm (Order.lt_succ_iff.mp hbound) (le_of_not_gt hζ)
  apply graph_injective
  unfold before
  rw [graph_restrict, graph_snoc]
  rw [heq]
  ext z
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hz | rfl, hzlt⟩
    · exact hz
    · exact (lt_irrefl p.length hzlt).elim
  · intro hz
    refine ⟨Or.inl hz, ?_⟩
    rcases hz with ⟨ξ, rfl⟩
    exact Set.mem_Iio.mp ξ.toOrd.2

theorem IsSourceCanonicalFor.snoc {c : TraceColoring}
    {a : TraceCarrier} {p : TracePrefix a}
    (hp : p.IsSourceCanonicalFor c) (q : TraceCandidate c p)
    (hq : q.IsLeast) : (p.snoc q).IsSourceCanonicalFor c := by
  intro ζ
  rcases p.snoc_index_lt_or_eq_last ζ with hζ | rfl
  · let ξ : p.length.ToType :=
      Ordinal.ToType.mk ⟨(ζ.toOrd : Ordinal), hζ⟩
    rcases hp ξ with ⟨r, hr, hvalue⟩
    rw [before_snoc_of_lt_eq p q ζ hζ]
    refine ⟨r, hr, ?_⟩
    rw [p.snoc_node_of_lt q ζ hζ]
    exact hvalue
  · have hnot : ¬
        (((p.snocLast : (p.snoc q).length.ToType).toOrd : Ordinal)) <
          p.length := by
      intro h
      have h' : ((p.snocLast).toOrd : Ordinal) < p.length := h
      rw [p.snocLast_toOrd] at h'
      exact (lt_irrefl p.length h').elim
    rw [before_snoc_of_not_lt_eq p q p.snocLast hnot]
    exact ⟨q, hq, (p.snoc_node_last q).symm⟩

/-- A coherent limit of source-canonical prefixes is source-canonical. -/
theorem IsSourceCanonicalFor.limitPrefix {c : TraceColoring}
    {a : TraceCarrier} {o : Ordinal} (F : LimitChain a o)
    (ho : Order.IsSuccLimit o) (hheight : o ≤ TraceHeight)
    (hcanonical : ∀ η, (F.stage η).IsSourceCanonicalFor c) :
    (F.limitPrefix ho hheight).IsSourceCanonicalFor c := by
  intro ξ
  let η := F.nextStage ho ξ
  let ζ := F.diagonalIndex ho ξ
  rcases hcanonical η ζ with ⟨q, hq, hvalue⟩
  have hseg := F.stage_isInitialSegment_limitPrefix ho hheight η
  have hstage :
      (F.limitPrefix ho hheight).restrict (F.stage η).length hseg.choose =
        F.stage η :=
    restrict_eq_of_isInitialSegment (F.stage η)
      (F.limitPrefix ho hheight) hseg
  have hstagegraph := congrArg TracePrefix.graph hstage
  rw [graph_restrict] at hstagegraph
  have hbefore : (F.stage η).before ζ =
      (F.limitPrefix ho hheight).before ξ := by
    apply graph_injective
    unfold before
    rw [graph_restrict, graph_restrict, ← hstagegraph]
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    have hord : (ζ.toOrd : Ordinal) = ξ.toOrd :=
      F.diagonalIndex_toOrd ho ξ
    constructor
    · rintro ⟨⟨hz, hzη⟩, hzζ⟩
      exact ⟨hz, by simpa [hord] using hzζ⟩
    · rintro ⟨hz, hzξ⟩
      refine ⟨⟨hz, ?_⟩, ?_⟩
      · rw [F.length_eq]
        exact lt_of_lt_of_eq (hzξ.trans (Order.lt_succ _)) (F.nextStage_toOrd ho ξ).symm
      · simpa [hord] using hzξ
  rw [← hbefore]
  refine ⟨q, hq, ?_⟩
  change q.value = F.limitNode ho ξ
  simpa [η, ζ, LimitChain.limitNode] using hvalue

end TracePrefix
end ErdosRado
end TriangleHost
end TripleSystem
/-! ### Upstream module `Erdos593/TripleSystem/ErdosRado/SourceRunInvariant.lean` -/

/-!
# The one-anchor source-run invariant

With the carrier (or anchor) `a` fixed, at every stage up to `TraceHeight`,
the source run is the graph of a
source-canonical prefix.  The prefix either has exactly the stage length, or
it is shorter and has stopped because it has no candidate.  Successor stages
append the least candidate; limit stages either inherit an earlier stopped
prefix or take the coherent limit of all exact earlier prefixes.
-/

namespace TripleSystem
namespace TriangleHost
namespace ErdosRado

open scoped Cardinal Ordinal

namespace TraceIteration

/-- The prefix-level specification expected of a source run at stage `η`.

It records four facts: the run is the graph of a prefix, that prefix is
source-canonical, its length is at most `η`, and it is either exact
(`p.length = η`) or stopped (`p.length < η` and no candidate exists).  The
length bound is redundant in either status branch, but retaining it gives
later proofs a convenient projection. -/
def SourceRunSpecAt (c : TraceColoring) (a : TraceCarrier)
    (η : Ordinal) : Prop :=
  ∃ p : TracePrefix a,
    sourceRun c a η = p.graph ∧
    p.IsSourceCanonicalFor c ∧
    p.length ≤ η ∧
    (p.length = η ∨
      (p.length < η ∧ ¬ Nonempty (TraceCandidate c p)))

/-- A stopped witness supplies the source-run specification at every later
stage strictly above the prefix length. -/
theorem sourceRunSpecAt_of_stopped_later (c : TraceColoring)
    {a : TraceCarrier} {p : TracePrefix a}
    (hcanonical : p.IsSourceCanonicalFor c)
    (hp : ¬ Nonempty (TraceCandidate c p))
    {η θ : Ordinal} (hrun : sourceRun c a η = p.graph)
    (hηθ : η ≤ θ) (hlength : p.length < θ) :
    SourceRunSpecAt c a θ := by
  refine ⟨p, sourceRun_eq_graph_of_stopped c p hp hrun hηθ,
    hcanonical, le_of_lt hlength, Or.inr ⟨hlength, hp⟩⟩

/-- The source-run specification is preserved at successor stages. -/
theorem sourceRunSpecAt_succ (c : TraceColoring) (a : TraceCarrier)
    {η : Ordinal} (hη : SourceRunSpecAt c a η) :
    SourceRunSpecAt c a (Order.succ η) := by
  rcases hη with ⟨p, hrun, hcanonical, hlength, hstatus⟩
  by_cases hp : Nonempty (TraceCandidate c p)
  · rcases hstatus with heq | ⟨hlt, hstopped⟩
    · let q : TraceCandidate c p := TraceCandidate.least hp
      refine ⟨p.snoc q, ?_, ?_, ?_, Or.inl ?_⟩
      · rw [sourceRun_succ, hrun,
          sourceStep_graph_of_extendable c p hp]
      · exact hcanonical.snoc q (TraceCandidate.least_isLeast hp)
      · change Order.succ p.length ≤ Order.succ η
        exact Order.succ_le_succ hlength
      · change Order.succ p.length = Order.succ η
        exact congrArg Order.succ heq
    · exact (hstopped hp).elim
  · exact sourceRunSpecAt_of_stopped_later c hcanonical hp hrun
      (Order.le_succ η) (hlength.trans_lt (Order.lt_succ η))

/-- At a limit stage, prior specifications assemble into the specification at
the limit. -/
theorem sourceRunSpecAt_limit_of_prior
    (c : TraceColoring) (a : TraceCarrier) (η : Ordinal)
    (hηlim : Order.IsSuccLimit η) (hηheight : η ≤ TraceHeight)
    (hspec : ∀ ξ : Set.Iio η, SourceRunSpecAt c a ξ.1) :
    SourceRunSpecAt c a η := by
  classical
  by_cases hstop : ∃ ξ : Set.Iio η, ∃ p : TracePrefix a,
      sourceRun c a ξ.1 = p.graph ∧
      p.IsSourceCanonicalFor c ∧ p.length < ξ.1 ∧
      ¬ Nonempty (TraceCandidate c p)
  -- If an earlier stage stopped, persistence settles the limit immediately.
  · rcases hstop with ⟨ξ, p, hrun, hcanonical, hlength, hterminal⟩
    exact sourceRunSpecAt_of_stopped_later c hcanonical hterminal hrun
      (le_of_lt ξ.2) (hlength.trans ξ.2)
  -- Otherwise every earlier witness has exact length and forms a coherent chain.
  · let stage : η.ToType → TracePrefix a := fun ξ ↦ Classical.choose (hspec ξ)
    have stage_spec (ξ : η.ToType) :
        sourceRun c a ξ.toOrd = (stage ξ).graph ∧
        (stage ξ).IsSourceCanonicalFor c ∧
        (stage ξ).length ≤ ξ.toOrd ∧
        ((stage ξ).length = ξ.toOrd ∨
          ((stage ξ).length < ξ.toOrd ∧
            ¬ Nonempty (TraceCandidate c (stage ξ)))) :=
      Classical.choose_spec (hspec ξ)
    have stage_run (ξ : η.ToType) :
        sourceRun c a ξ.toOrd = (stage ξ).graph :=
      (stage_spec ξ).1
    have stage_canonical (ξ : η.ToType) :
        (stage ξ).IsSourceCanonicalFor c :=
      (stage_spec ξ).2.1
    have stage_status (ξ : η.ToType) :
        (stage ξ).length = ξ.toOrd ∨
          ((stage ξ).length < ξ.toOrd ∧
            ¬ Nonempty (TraceCandidate c (stage ξ))) :=
      (stage_spec ξ).2.2.2
    have stage_length (ξ : η.ToType) : (stage ξ).length = ξ.toOrd := by
      rcases stage_status ξ with heq | hshort
      · exact heq
      · exfalso
        apply hstop
        exact ⟨ξ, stage ξ, stage_run ξ, stage_canonical ξ,
          hshort.1, hshort.2⟩
    -- Run monotonicity gives graph inclusion; the graph bridge converts this
    -- into the initial-segment relation required by `LimitChain`.
    let F : TracePrefix.LimitChain a η :=
      { stage := stage
        length_eq := stage_length
        coherent := by
          intro ξ θ hξθ
          apply TracePrefix.isInitialSegment_of_graph_subset
          rw [← stage_run ξ, ← stage_run θ]
          apply monotone_sourceRun c a
          exact (Ordinal.ToType.mk (o := η)).symm.monotone hξθ }
    let p := F.limitPrefix hηlim hηheight
    refine ⟨p, ?_, ?_, le_rfl, Or.inl rfl⟩
    · calc
        sourceRun c a η = ⋃ ξ : Set.Iio η, sourceRun c a ξ.1 :=
          sourceRun_limit c a η hηlim
        _ = ⋃ ξ : η.ToType, (F.stage ξ).graph := by
          ext z
          simp only [Set.mem_iUnion]
          constructor
          · rintro ⟨ξ, hz⟩
            let j : η.ToType := Ordinal.ToType.mk ξ
            refine ⟨j, ?_⟩
            rw [← stage_run j]
            simpa [j, Ordinal.ToType.toOrd] using hz
          · rintro ⟨ξ, hz⟩
            refine ⟨ξ.toOrd, ?_⟩
            rw [stage_run ξ]
            exact hz
        _ = p.graph := (F.graph_limitPrefix hηlim hηheight).symm
    · apply TracePrefix.IsSourceCanonicalFor.limitPrefix
      intro ξ
      exact stage_canonical ξ

/-- Every source run up to the construction height is represented by a
source-canonical prefix that is either exact or stopped. -/
theorem sourceRun_spec (c : TraceColoring) (a : TraceCarrier)
    (η : Ordinal) (hη : η ≤ TraceHeight) :
    SourceRunSpecAt c a η := by
  revert hη
  induction η using Ordinal.limitRecOn with
  | zero =>
      intro _
      refine ⟨TracePrefix.empty a, ?_,
        TracePrefix.isSourceCanonicalFor_empty c a, bot_le, Or.inl rfl⟩
      rw [sourceRun_zero, TracePrefix.graph_empty]
  | add_one η ih =>
      intro hheight
      apply sourceRunSpecAt_succ c a
      apply ih
      exact (Order.le_succ η).trans hheight
  | limit η hlim ih =>
      intro hheight
      apply sourceRunSpecAt_limit_of_prior c a η hlim hheight
      intro ξ
      apply ih ξ.1 ξ.2
      exact (le_of_lt ξ.2).trans hheight

end TraceIteration
end ErdosRado
end TriangleHost
end TripleSystem
/-! ### Upstream module `Erdos593/TripleSystem/ErdosRado/SourceCoherence.lean` -/

/-!
# Coherence of the source recursion

This module proves that a source-canonical trace is replayed by the stopped
source recursion when the recursion is anchored above the trace.  In
particular, the run below a node of the trace agrees with every earlier stage
of that trace.
-/

namespace TripleSystem
namespace TriangleHost
namespace ErdosRado

open scoped Cardinal Ordinal

namespace TraceIteration

/-- A source-canonical prefix is replayed by the source recursion below any
candidate lying above the whole prefix. -/
theorem sourceRun_at_candidate
    {c : TraceColoring} {a : TraceCarrier} {p : TracePrefix a}
    (hcanonical : p.IsSourceCanonicalFor c)
    (q : TraceCandidate c p) {eta : Ordinal} (heta : eta ≤ p.length) :
    sourceRun c q.value eta = (p.restrict eta heta).graph := by
  classical
  induction eta using Ordinal.limitRecOn with
  | zero =>
      rw [sourceRun_zero, TracePrefix.graph_restrict]
      ext z
      simp
  | add_one eta ih =>
      have hbase : eta ≤ p.length :=
        (Order.le_succ eta).trans heta
      have hi : eta < p.length :=
        (Order.lt_succ eta).trans_le heta
      let i : p.length.ToType := Ordinal.ToType.mk ⟨eta, hi⟩
      have hiord : (i.toOrd : Ordinal) = eta := by
        exact congrArg Subtype.val
          ((Ordinal.ToType.mk (o := p.length)).symm_apply_apply ⟨eta, hi⟩)
      have hbefore : p.before i = p.restrict eta hbase := by
        apply TracePrefix.graph_injective
        unfold TracePrefix.before
        rw [TracePrefix.graph_restrict, TracePrefix.graph_restrict]
        ext z
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        rw [hiord]
      have hcanonicalAt :
          ∃ r : TraceCandidate c (p.restrict eta hbase),
            r.IsLeast ∧ r.value = p.node i := by
        exact hbefore ▸ hcanonical i
      rcases hcanonicalAt with ⟨r, hrleast, hrvalue⟩
      let qeta : TraceCandidate c (p.restrict eta hbase) := q.restrict hbase
      have hrq : r.value < qeta.value := by
        rw [TraceCandidate.restrict_value, hrvalue]
        exact q.above_prefix i
      let rstep : TraceCandidate c
          ((p.restrict eta hbase).atCandidate qeta) :=
        TraceCandidate.atCandidateOfLt (p.restrict eta hbase) qeta r hrq
      have hrstepLeast : rstep.IsLeast :=
        hrleast.atCandidateOfLt hrq
      have hrstepValue : rstep.value = p.node i := by
        rw [TraceCandidate.atCandidateOfLt_value, hrvalue]
      have hextendable : Nonempty (TraceCandidate c
          ((p.restrict eta hbase).atCandidate qeta)) := ⟨rstep⟩
      have hleastValue :
          (TraceCandidate.least hextendable).value = p.node i := by
        rw [← hrstepValue]
        exact (TraceCandidate.least_isLeast hextendable).value_eq hrstepLeast
      calc
        sourceRun c q.value (eta + 1) =
            sourceRun c q.value (Order.succ eta) := by
          rw [Order.succ_eq_add_one]
        _ = sourceStep c q.value (sourceRun c q.value eta) :=
          sourceRun_succ c q.value eta
        _ = (p.restrict (eta + 1) heta).graph := by
          rw [ih hbase]
          rw [← TraceCandidate.restrict_value q hbase]
          change sourceStep c qeta.value
              ((p.restrict eta hbase).atCandidate qeta).graph = _
          rw [sourceStep_graph_of_extendable c
            ((p.restrict eta hbase).atCandidate qeta) hextendable]
          rw [TracePrefix.graph_snoc, hleastValue]
          change (p.restrict eta hbase).graph ∪
              {((eta : Ordinal), p.node i)} = _
          have hsucc : Order.succ eta ≤ p.length := by
            simpa only [Order.succ_eq_add_one] using heta
          simpa only [Order.succ_eq_add_one] using
            (TracePrefix.graph_restrict_succ p hsucc).symm
  | limit eta hlimit ih =>
      rw [sourceRun_limit c q.value eta hlimit]
      rw [TracePrefix.graph_restrict]
      ext z
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨beta, hz⟩
        rw [ih beta.1 beta.2 ((le_of_lt beta.2).trans heta)] at hz
        rw [TracePrefix.graph_restrict] at hz
        exact ⟨hz.1, hz.2.trans beta.2⟩
      · rintro ⟨hz, hzeta⟩
        let beta : Set.Iio eta :=
          ⟨Order.succ z.1, hlimit.succ_lt hzeta⟩
        refine ⟨beta, ?_⟩
        rw [ih beta.1 beta.2 ((le_of_lt beta.2).trans heta)]
        rw [TracePrefix.graph_restrict]
        exact ⟨hz, Order.lt_succ z.1⟩

/-- Below a node of a source-canonical trace, every earlier source-run stage
is the corresponding restriction of that trace. -/
theorem sourceRun_at_node_stage
    {c : TraceColoring} {a : TraceCarrier} {p : TracePrefix a}
    (hcanonical : p.IsSourceCanonicalFor c)
    (xi : p.length.ToType)
    {theta : Ordinal} (htheta : theta ≤ xi.toOrd) :
    sourceRun c (p.node xi) theta =
      (p.restrict theta
        (htheta.trans (le_of_lt xi.toOrd.2))).graph := by
  rcases hcanonical xi with ⟨qxi, _, hqxiValue⟩
  rw [← hqxiValue]
  have hbeforeCanonical : (p.before xi).IsSourceCanonicalFor c := by
    exact hcanonical.restrict (le_of_lt xi.toOrd.2)
  have hrun := sourceRun_at_candidate hbeforeCanonical qxi htheta
  have h1 := TracePrefix.graph_restrict (p.before xi) htheta
  have h2 := TracePrefix.graph_restrict p (le_of_lt (Set.mem_Iio.mp xi.toOrd.2))
  rw [hrun, h1]
  change (p.restrict xi.toOrd (le_of_lt (Set.mem_Iio.mp xi.toOrd.2))).graph ∩ _ = _
  rw [h2, TracePrefix.graph_restrict]
  ext z
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hz, _⟩, hztheta⟩
    exact ⟨hz, hztheta⟩
  · rintro ⟨hz, hztheta⟩
    exact ⟨⟨hz, hztheta.trans_le htheta⟩, hztheta⟩

end TraceIteration
end ErdosRado
end TriangleHost
end TripleSystem
/-! ### Upstream module `Erdos593/TripleSystem/ErdosRado/SourceTerminal.lean` -/

namespace TripleSystem
namespace TriangleHost
namespace ErdosRado

open scoped Cardinal Ordinal

namespace TracePrefix

/-- The part of a prefix strictly before a node, reanchored at that node. -/
noncomputable def beforeAtNode {a : TraceCarrier} (p : TracePrefix a)
    (xi : p.length.ToType) : TracePrefix (p.node xi) :=
  (p.before xi).reanchor (p.node xi) (by
    intro eta
    change (xi.toOrd : Ordinal).ToType at eta
    apply p.node_lt_node
    have hetaXi : (eta.toOrd : Ordinal) < xi.toOrd :=
      Set.mem_Iio.mp eta.toOrd.2
    apply ((Ordinal.ToType.mk (o := p.length)).symm.lt_iff_lt).mp
    change ((p.restrictIndex
      (le_of_lt (Set.mem_Iio.mp xi.toOrd.2)) eta).toOrd : Ordinal) < xi.toOrd
    rw [p.restrictIndex_toOrd]
    exact hetaXi)

@[simp]
theorem beforeAtNode_length {a : TraceCarrier} (p : TracePrefix a)
    (xi : p.length.ToType) : (p.beforeAtNode xi).length = xi.toOrd :=
  rfl

@[simp]
theorem graph_beforeAtNode {a : TraceCarrier} (p : TracePrefix a)
    (xi : p.length.ToType) :
    (p.beforeAtNode xi).graph = (p.before xi).graph :=
  rfl

end TracePrefix

namespace TraceIteration

/-- The source-run witness at the full construction height. -/
noncomputable def terminalPrefix (c : TraceColoring) (a : TraceCarrier) :
    TracePrefix a :=
  Classical.choose (sourceRun_spec c a TraceHeight le_rfl)

@[simp]
theorem terminalPrefix_graph (c : TraceColoring) (a : TraceCarrier) :
    sourceRun.{0} c a TraceHeight = (terminalPrefix c a).graph :=
  (Classical.choose_spec (sourceRun_spec c a TraceHeight le_rfl)).1

theorem terminalPrefix_canonical (c : TraceColoring) (a : TraceCarrier) :
    (terminalPrefix c a).IsSourceCanonicalFor c :=
  (Classical.choose_spec (sourceRun_spec c a TraceHeight le_rfl)).2.1

theorem terminalPrefix_length_le (c : TraceColoring) (a : TraceCarrier) :
    (terminalPrefix c a).length ≤ TraceHeight :=
  (Classical.choose_spec (sourceRun_spec c a TraceHeight le_rfl)).2.2.1

theorem terminalPrefix_status (c : TraceColoring) (a : TraceCarrier) :
    (terminalPrefix c a).length = TraceHeight ∨
      ((terminalPrefix c a).length < TraceHeight ∧
        ¬ Nonempty (TraceCandidate c (terminalPrefix c a))) :=
  (Classical.choose_spec (sourceRun_spec c a TraceHeight le_rfl)).2.2.2

theorem terminalPrefix_stopped (c : TraceColoring) (a : TraceCarrier) :
    ¬ Nonempty (TraceCandidate c (terminalPrefix c a)) := by
  rcases terminalPrefix_status c a with hfull | ⟨_, hstop⟩
  · exact TraceCandidate.not_nonempty_of_length_eq_traceHeight
      (terminalPrefix c a) hfull
  · exact hstop

/-- A source-canonical trace, viewed below one of its own nodes, has already
stopped by the full construction height. -/
theorem sourceRun_at_node_traceHeight
    {c : TraceColoring} {a : TraceCarrier} {p : TracePrefix a}
    (hp : p.IsSourceCanonicalFor c) (xi : p.length.ToType) :
    sourceRun.{0} c (p.node xi) TraceHeight = (p.beforeAtNode xi).graph := by
  rcases hp xi with ⟨q, hqleast, hqvalue⟩
  let q' : TraceCandidate c (p.before xi) := {
    live := q.live
    value := p.node xi
    lt_anchor := by simpa only [← hqvalue] using q.lt_anchor
    above_prefix := by
      intro eta
      simpa only [← hqvalue] using q.above_prefix eta
    agrees := by
      intro eta
      simpa only [← hqvalue] using q.agrees eta
  }
  have hq'least : q'.IsLeast := by
    intro r
    change p.node xi ≤ r.value
    rw [← hqvalue]
    exact hqleast r
  have hstopped :
      ¬ Nonempty (TraceCandidate c (p.beforeAtNode xi)) := by
    have hreanchor : p.beforeAtNode xi = (p.before xi).atCandidate q' := by
      apply TracePrefix.graph_injective
      rfl
    rw [hreanchor]
    exact TraceCandidate.not_nonempty_at_isLeast hq'least
  have hstage :
      sourceRun.{0} c (p.node xi) xi.toOrd = (p.beforeAtNode xi).graph := by
    rw [TracePrefix.graph_beforeAtNode]
    exact sourceRun_at_node_stage hp xi (le_refl xi.toOrd)
  exact sourceRun_eq_graph_of_stopped c (p.beforeAtNode xi) hstopped hstage
    (θ := TraceHeight)
    ((le_of_lt (Set.mem_Iio.mp xi.toOrd.2)).trans p.length_le)

@[simp]
theorem terminalPrefix_at_node (c : TraceColoring) (a : TraceCarrier)
    (xi : (terminalPrefix c a).length.ToType) :
    terminalPrefix c ((terminalPrefix c a).node xi) =
      (terminalPrefix c a).beforeAtNode xi := by
  apply TracePrefix.graph_injective
  rw [← terminalPrefix_graph]
  exact sourceRun_at_node_traceHeight (terminalPrefix_canonical c a) xi

end TraceIteration
end ErdosRado
end TriangleHost
end TripleSystem
/-! ### Upstream module `Erdos593/TripleSystem/ErdosRado/SourceEndhomogeneous.lean` -/

namespace TripleSystem
namespace TriangleHost
namespace ErdosRado

open scoped Cardinal Ordinal

namespace TracePrefix

private theorem tracePair_congr {x y x' y' : TraceCarrier}
    (hx : x = x') (hy : y = y') (hxy : x ≠ y) (hx'y' : x' ≠ y') :
    tracePair x y hxy = tracePair x' y' hx'y' := by
  subst x'
  subst y'
  rfl

/-- Source canonicity forces every earlier trace node to see the same color
at a later node as it sees at the anchor. -/
theorem IsSourceCanonicalFor.endhomogeneousTo
    {c : TraceColoring} {a : TraceCarrier} {p : TracePrefix a}
    (hp : p.IsSourceCanonicalFor c) : p.EndhomogeneousTo c := by
  intro xi zeta hxiz
  rcases hp zeta with ⟨q, _hq, hqvalue⟩
  have hord : (xi.toOrd : Ordinal) < (zeta.toOrd : Ordinal) :=
    ((Ordinal.ToType.mk (o := p.length)).symm.lt_iff_lt).mpr hxiz
  let xi' : (zeta.toOrd : Ordinal).ToType :=
    Ordinal.ToType.mk ⟨(xi.toOrd : Ordinal), Set.mem_Iio.mpr hord⟩
  have hindex : p.restrictIndex
      (le_of_lt (Set.mem_Iio.mp zeta.toOrd.2)) xi' = xi := by
    apply (Ordinal.ToType.mk (o := p.length)).symm.injective
    apply Subtype.ext
    rw [p.restrictIndex_toOrd]
    unfold xi'
    exact congrArg Subtype.val
      ((Ordinal.ToType.mk (o := (zeta.toOrd : Ordinal))).symm_apply_apply
        ⟨(xi.toOrd : Ordinal), Set.mem_Iio.mpr hord⟩)
  have hnode : (p.before zeta).node xi' = p.node xi := by
    change p.node (p.restrictIndex
      (le_of_lt (Set.mem_Iio.mp zeta.toOrd.2)) xi') = p.node xi
    rw [hindex]
  calc
    c (tracePair (p.node xi) (p.node zeta)
        (ne_of_lt (p.node_lt_node hxiz))) =
        c (tracePair ((p.before zeta).node xi') q.value
          (ne_of_lt (q.above_prefix xi'))) := by
            apply congrArg c
            exact tracePair_congr hnode.symm hqvalue.symm _ _
    _ = c (tracePair ((p.before zeta).node xi') a
          (ne_of_lt ((p.before zeta).node_lt_anchor xi'))) := q.agrees xi'
    _ = c (tracePair (p.node xi) a
          (ne_of_lt (p.node_lt_anchor xi))) := by
            apply congrArg c
            exact tracePair_congr hnode rfl _ _

end TracePrefix

namespace TraceIteration

theorem terminalPrefix_endhomogeneous (c : TraceColoring) (a : TraceCarrier) :
    (terminalPrefix c a).EndhomogeneousTo c :=
  (terminalPrefix_canonical c a).endhomogeneousTo

end TraceIteration
end ErdosRado
end TriangleHost
end TripleSystem
/-! ### Upstream module `Erdos593/TripleSystem/ErdosRado/SourceSystem.lean` -/

namespace TripleSystem
namespace TriangleHost
namespace ErdosRado

open scoped Cardinal Ordinal

namespace TraceIteration

/-- The coordinate of a terminal prefix represented by an ordinal below its
length. -/
noncomputable def terminalIndex (c : TraceColoring) (a : TraceCarrier)
    {eta : Ordinal} (heta : eta < (terminalPrefix c a).length) :
    (terminalPrefix c a).length.ToType :=
  Ordinal.ToType.mk ⟨eta, Set.mem_Iio.mpr heta⟩

@[simp]
theorem terminalIndex_toOrd (c : TraceColoring) (a : TraceCarrier)
    {eta : Ordinal} (heta : eta < (terminalPrefix c a).length) :
    ((terminalIndex c a heta).toOrd : Ordinal) = eta := by
  simp [terminalIndex]

/-- The coherent trace system obtained by taking the terminal source run at
every anchor. -/
noncomputable def sourceCoherentTraceSystem (c : TraceColoring) :
    CoherentTraceSystem c where
  height a := (terminalPrefix c a).length
  height_le a := (terminalPrefix c a).length_le
  node a eta heta := (terminalPrefix c a).node (terminalIndex c a heta)
  node_lt_anchor a eta heta :=
    (terminalPrefix c a).node_lt_anchor (terminalIndex c a heta)
  node_strict a eta zeta heta hzeta hetazeta := by
    apply (terminalPrefix c a).node_lt_node
    simpa [terminalIndex] using hetazeta
  coherent_height a eta heta := by
    have hprefix := terminalPrefix_at_node c a (terminalIndex c a heta)
    have hlength := congrArg TracePrefix.length hprefix
    simpa only [TracePrefix.beforeAtNode_length, terminalIndex_toOrd] using hlength
  coherent_prefix a eta zeta heta hzetaChild hzetaParent := by
    let xi := terminalIndex c a heta
    have hprefix := terminalPrefix_at_node c a xi
    let child := terminalPrefix c ((terminalPrefix c a).node xi)
    let childIndex := terminalIndex c ((terminalPrefix c a).node xi) hzetaChild
    have hmem : ((zeta : Ordinal), child.node childIndex) ∈ child.graph := by
      refine ⟨childIndex, ?_⟩
      apply Prod.ext
      · exact (terminalIndex_toOrd c ((terminalPrefix c a).node xi)
          hzetaChild).symm
      · rfl
    have hgraph : child.graph = ((terminalPrefix c a).before xi).graph := by
      rw [show child = terminalPrefix c ((terminalPrefix c a).node xi) from rfl,
        hprefix, TracePrefix.graph_beforeAtNode]
    rw [hgraph] at hmem
    rcases hmem with ⟨k, hk⟩
    have hkord : (k.toOrd : Ordinal) = zeta :=
      (congrArg Prod.fst hk).symm
    change child.node childIndex =
      (terminalPrefix c a).node (terminalIndex c a hzetaParent)
    calc
      child.node childIndex = ((terminalPrefix c a).before xi).node k :=
        congrArg Prod.snd hk
      _ = (terminalPrefix c a).node (terminalIndex c a hzetaParent) := by
        change (terminalPrefix c a).node
            ((terminalPrefix c a).restrictIndex (le_of_lt xi.toOrd.2) k) = _
        apply congrArg (terminalPrefix c a).node
        apply (Ordinal.ToType.mk
          (o := (terminalPrefix c a).length)).symm.injective
        apply Subtype.ext
        exact ((terminalPrefix c a).restrictIndex_toOrd _ k).trans
          (hkord.trans (terminalIndex_toOrd c a hzetaParent).symm)

@[simp]
theorem sourceCoherentTraceSystem_height (c : TraceColoring) (a : TraceCarrier) :
    (sourceCoherentTraceSystem c).height a = (terminalPrefix c a).length :=
  rfl

/-- The prefix supplied by the packaged system is the terminal source prefix. -/
@[simp]
theorem sourceCoherentTraceSystem_tracePrefix
    (c : TraceColoring) (a : TraceCarrier) :
    (sourceCoherentTraceSystem c).tracePrefix a = terminalPrefix c a := by
  apply TracePrefix.graph_injective
  ext z
  constructor
  · rintro ⟨xi, rfl⟩
    refine ⟨xi, ?_⟩
    apply Prod.ext
    · rfl
    · apply congrArg (terminalPrefix c a).node
      apply (Ordinal.ToType.mk
        (o := (terminalPrefix c a).length)).symm.injective
      apply Subtype.ext
      exact terminalIndex_toOrd c a (Set.mem_Iio.mp xi.toOrd.2)
  · rintro ⟨xi, rfl⟩
    refine ⟨xi, ?_⟩
    apply Prod.ext
    · rfl
    · apply congrArg (terminalPrefix c a).node
      apply (Ordinal.ToType.mk
        (o := (terminalPrefix c a).length)).symm.injective
      apply Subtype.ext
      exact (terminalIndex_toOrd c a (Set.mem_Iio.mp xi.toOrd.2)).symm

/-- The packaged terminal source system is endhomogeneous. -/
theorem sourceCoherentTraceSystem_isEndhomogeneous (c : TraceColoring) :
    (sourceCoherentTraceSystem c).IsEndhomogeneous := by
  intro a eta zeta heta hzeta hetazeta
  let xi := terminalIndex c a heta
  let kappa := terminalIndex c a hzeta
  have hxikappa : xi < kappa := by
    simpa [xi, kappa, terminalIndex] using hetazeta
  have hend := terminalPrefix_endhomogeneous c a hxikappa
  simpa only [sourceCoherentTraceSystem, xi, kappa] using hend

/-- On a supplied level, the system's level prefix is the terminal source
prefix at that endpoint. -/
@[simp]
theorem sourceCoherentTraceSystem_levelTracePrefix
    (c : TraceColoring) (rho : Ordinal)
    (a : (sourceCoherentTraceSystem c).level rho) :
    (sourceCoherentTraceSystem c).levelTracePrefix rho a =
      terminalPrefix c a.1 := by
  have hrho : (terminalPrefix c a.1).length = rho := a.2
  apply TracePrefix.graph_injective
  ext z
  constructor
  · rintro ⟨xi, rfl⟩
    let xi' : (terminalPrefix c a.1).length.ToType :=
      Ordinal.ToType.mk ⟨(xi.toOrd : Ordinal), by
        rw [hrho]
        exact Set.mem_Iio.mp xi.toOrd.2⟩
    have hxi' : (xi'.toOrd : Ordinal) = xi.toOrd := by
      exact congrArg Subtype.val
        ((Ordinal.ToType.mk
          (o := (terminalPrefix c a.1).length)).symm_apply_apply _)
    refine ⟨xi', ?_⟩
    apply Prod.ext
    · exact hxi'.symm
    · apply congrArg (terminalPrefix c a.1).node
      apply (Ordinal.ToType.mk
        (o := (terminalPrefix c a.1).length)).symm.injective
      apply Subtype.ext
      exact (terminalIndex_toOrd c a.1 _).trans hxi'.symm
  · rintro ⟨xi, rfl⟩
    let xi' : rho.ToType := Ordinal.ToType.mk
      ⟨(xi.toOrd : Ordinal), by
        exact (Set.mem_Iio.mp xi.toOrd.2).trans_le (le_of_eq hrho)⟩
    have hxi' : (xi'.toOrd : Ordinal) = xi.toOrd := by
      exact congrArg Subtype.val
        ((Ordinal.ToType.mk (o := rho)).symm_apply_apply _)
    refine ⟨xi', ?_⟩
    apply Prod.ext
    · exact hxi'.symm
    · apply congrArg (terminalPrefix c a.1).node
      apply (Ordinal.ToType.mk
        (o := (terminalPrefix c a.1).length)).symm.injective
      apply Subtype.ext
      exact hxi'.symm.trans (terminalIndex_toOrd c a.1 _).symm

/-- Every level prefix in the packaged source system is genuinely stopped. -/
theorem sourceCoherentTraceSystem_stopped
    (c : TraceColoring) (rho : Ordinal)
    (a : (sourceCoherentTraceSystem c).level rho) :
    ¬ Nonempty
      (TraceCandidate c
        ((sourceCoherentTraceSystem c).levelTracePrefix rho a)) := by
  rw [sourceCoherentTraceSystem_levelTracePrefix]
  exact terminalPrefix_stopped c a.1

/-- Every coloring admits a stopped coherent endhomogeneous trace system. -/
theorem stoppedCoherentTraceSystemsForEveryColoring :
    ∀ c : TraceColoring,
      ∃ T : CoherentTraceSystem c, T.IsEndhomogeneous ∧
        ∀ (rho : Ordinal) (a : T.level rho), rho < TraceHeight →
          ¬ Nonempty
            (TraceCandidate c (T.levelTracePrefix rho a)) := by
  intro c
  refine ⟨sourceCoherentTraceSystem c,
    sourceCoherentTraceSystem_isEndhomogeneous c, ?_⟩
  intro rho a _hrho
  exact sourceCoherentTraceSystem_stopped c rho a

end TraceIteration

end ErdosRado
end TriangleHost
end TripleSystem
/-! ### Upstream module `Erdos593/TripleSystem/ErdosRado/PairTransport.lean` -/

/-!
# Pair-colouring transport for the Erdos--Rado plan

This module isolates the same-universe reindexing facts used to transport
pair colourings and homogeneous vertex sets across an equivalence. It makes
no Erdos--Rado assertion.
-/

namespace TripleSystem
namespace TriangleHost

/-- Equivalences transport the project's two-element pair faces. -/
def pairEquiv {α β : Type u} (e : α ≃ β) : Pair α ≃ Pair β :=
  e.finsetCongr.subtypeEquiv (by
    intro s
    simp [Equiv.finsetCongr_apply])

@[simp] theorem coe_pairEquiv {α β : Type u} (e : α ≃ β) (p : Pair α) :
    ((pairEquiv e p).1 : Set β) = e '' (p.1 : Set α) := by
  change ((Set.powersetCard.map 2 e.toEmbedding p).1 : Set β) = _
  exact Set.powersetCard.coe_map 2 e.toEmbedding p

/-- Pull a pair colouring forward along an equivalence. -/
def transportedColor {α β : Type u} (e : α ≃ β) (c : Pair α → ℕ) : Pair β → ℕ :=
  fun q => c ((pairEquiv e).symm q)

/-- Pair homogeneity is preserved when its vertex set is mapped along an
equivalence. -/
theorem pairHomogeneous_image {α β : Type u} (e : α ≃ β) (c : Pair α → ℕ)
    (H : Set α) (h : PairHomogeneous c H) :
    PairHomogeneous (transportedColor e c) (e '' H) := by
  intro p q hp hq
  change c ((pairEquiv e).symm p) = c ((pairEquiv e).symm q)
  apply h
  · change ((pairEquiv e.symm p).1 : Set α) ⊆ H
    rw [coe_pairEquiv]
    rintro x ⟨y, hpy, rfl⟩
    rcases hp hpy with ⟨z, hz, hzy⟩
    rw [← hzy]
    simpa using hz
  · change ((pairEquiv e.symm q).1 : Set α) ⊆ H
    rw [coe_pairEquiv]
    rintro x ⟨y, hqy, rfl⟩
    rcases hq hqy with ⟨z, hz, hzy⟩
    rw [← hzy]
    simpa using hz

/-- Pull homogeneous vertices back along a same-universe equivalence.

The colouring is the forward transport of `c`, so applying `e.symm` to a
homogeneous set for that transported colouring recovers a homogeneous set for
the original colouring. -/
theorem pairHomogeneous_symm_image {α β : Type u} (e : α ≃ β) (c : Pair α → ℕ)
    (H : Set β) (h : PairHomogeneous (transportedColor e c) H) :
    PairHomogeneous c (e.symm '' H) := by
  intro p q hp hq
  have hp' : ((pairEquiv e p).1 : Set β) ⊆ H := by
    rw [coe_pairEquiv]
    rintro z ⟨x, hxp, rfl⟩
    rcases hp hxp with ⟨y, hyH, hyx⟩
    have hexy : e x = y := by
      calc
        e x = e (e.symm y) := congrArg e hyx.symm
        _ = y := e.apply_symm_apply y
    simpa [hexy] using hyH
  have hq' : ((pairEquiv e q).1 : Set β) ⊆ H := by
    rw [coe_pairEquiv]
    rintro z ⟨x, hxq, rfl⟩
    rcases hq hxq with ⟨y, hyH, hyx⟩
    have hexy : e x = y := by
      calc
        e x = e (e.symm y) := congrArg e hyx.symm
        _ = y := e.apply_symm_apply y
    simpa [hexy] using hyH
  have htransported := h (pairEquiv e p) (pairEquiv e q) hp' hq'
  change c ((pairEquiv e).symm (pairEquiv e p)) =
    c ((pairEquiv e).symm (pairEquiv e q)) at htransported
  simpa using htransported

/-- The image of a set under a same-universe equivalence has the same
cardinality. Cross-universe uses require explicit cardinal lifts. -/
theorem mk_image_eq_of_equiv {α β : Type u} (e : α ≃ β) (H : Set α) :
    Cardinal.mk (e '' H) = Cardinal.mk H :=
  Cardinal.mk_image_eq e.injective

end TriangleHost
end TripleSystem
/-! ### Upstream module `Erdos593/TripleSystem/ErdosRado/ErdosRadoCardinalArithmetic.lean` -/

/-!
# CH-free cardinal arithmetic for the canonical Erdos--Rado trace

This module records cardinal bounds supplied by the concrete canonical carrier
and by a coherent trace system.  It does not construct that system or use the
Continuum Hypothesis.  Under explicit endhomogeneity and stopping hypotheses,
the preceding module supplies level-code injectivity and this module completes
the counting argument to obtain a full-height endpoint.
-/

namespace TripleSystem.TriangleHost.ErdosRado

open Cardinal

/-- The canonical trace-height cutoff has cardinality `aleph1`. -/
theorem mk_traceHeight_eq_aleph_one :
    Cardinal.mk TraceHeight.ToType = Cardinal.aleph 1 := by
  rw [mk_traceHeight, Cardinal.succ_aleph0]

/-- Every ordinal strictly below the trace-height cutoff is countable. -/
theorem card_le_aleph0_of_lt_traceHeight {rho : Ordinal.{0}}
    (hrho : rho < TraceHeight) : rho.card <= Cardinal.aleph0 := by
  apply Cardinal.lt_aleph_one_iff.mp
  change rho < (Order.succ (Cardinal.aleph0 : Cardinal)).ord at hrho
  rw [Cardinal.lt_ord] at hrho
  simpa only [Cardinal.succ_aleph0] using hrho

/-- A natural-number code indexed by a countable ordinal has cardinality at
most the continuum. -/
theorem mk_short_nat_code_le_continuum {rho : Ordinal.{0}}
    (hrho : rho < TraceHeight) :
    Cardinal.mk (rho.ToType -> Nat) <= Cardinal.continuum := by
  rw [Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.lift_id, Cardinal.lift_id,
    Cardinal.mk_toType]
  calc
    Cardinal.aleph0 ^ rho.card <= Cardinal.aleph0 ^ Cardinal.aleph0 :=
      Cardinal.power_le_power_left Cardinal.aleph0_ne_zero
        (card_le_aleph0_of_lt_traceHeight hrho)
    _ = Cardinal.continuum := Cardinal.aleph0_power_aleph0

/-- A fixed trace level is at most continuum-sized once its supplied code is
injective.  The injectivity premise is deliberately not hidden in this bound. -/
theorem mk_level_le_continuum {c : TraceColoring}
    (T : CoherentTraceSystem c) (rho : Ordinal)
    (hrho : rho < TraceHeight) (hcode : T.LevelCodeInjective rho) :
    Cardinal.mk (T.level rho) <= Cardinal.continuum :=
  (Cardinal.mk_le_of_injective hcode).trans
    (mk_short_nat_code_le_continuum hrho)

/-- A union of at most `aleph1` continuum-sized pieces is continuum-sized.
This uses only `aleph1 <= continuum`, not CH. -/
theorem mk_iUnion_le_continuum {alpha iota : Type} (f : iota -> Set alpha)
    (hiota : Cardinal.mk iota <= Cardinal.aleph 1)
    (hpiece : ∀ i, Cardinal.mk (f i) <= Cardinal.continuum) :
    Cardinal.mk (⋃ i, f i) <= Cardinal.continuum := by
  have hsup : (⨆ i, Cardinal.mk (f i)) <= Cardinal.continuum := by
    exact ciSup_le' hpiece
  calc
    Cardinal.mk (⋃ i, f i) <= Cardinal.mk iota * ⨆ i, Cardinal.mk (f i) :=
      Cardinal.mk_iUnion_le f
    _ <= Cardinal.mk iota * Cardinal.continuum :=
      mul_le_mul_right hsup (Cardinal.mk iota)
    _ <= Cardinal.aleph 1 * Cardinal.continuum :=
      mul_le_mul_left hiota _
    _ = Cardinal.continuum := Cardinal.mul_eq_right Cardinal.aleph0_le_continuum
      Cardinal.aleph_one_le_continuum
      (Cardinal.aleph0_pos.trans Cardinal.aleph0_lt_aleph_one).ne'

/-- A stopped coherent endhomogeneous trace system must contain a full-height
endpoint.  Otherwise its short levels cover the carrier but have total size
at most the continuum. -/
theorem exists_height_eq_traceHeight_of_stopped {c : TraceColoring}
    (T : CoherentTraceSystem c) (hend : T.IsEndhomogeneous)
    (hstop : ∀ (rho : Ordinal) (a : T.level rho), rho < TraceHeight →
      ¬ Nonempty (TraceCandidate c (T.levelTracePrefix rho a))) :
    ∃ a : TraceCarrier, T.height a = TraceHeight := by
  by_contra hfull
  push Not at hfull
  have hshort (a : TraceCarrier) : T.height a < TraceHeight :=
    lt_of_le_of_ne (T.height_le a) (hfull a)
  let levels : TraceHeight.ToType -> Set TraceCarrier := fun eta =>
    T.level eta.toOrd
  have hcover : (Set.univ : Set TraceCarrier) ⊆ Set.iUnion levels := by
    intro a _
    let eta : TraceHeight.ToType :=
      Ordinal.ToType.mk ⟨T.height a, hshort a⟩
    apply Set.mem_iUnion.mpr
    refine ⟨eta, ?_⟩
    change T.height a = eta.toOrd
    simp [eta]
  have hunion : Cardinal.mk (Set.iUnion levels) <= Cardinal.continuum := by
    apply mk_iUnion_le_continuum levels
    · exact mk_traceHeight_eq_aleph_one.le
    · intro eta
      have heta : (eta.toOrd : Ordinal) < TraceHeight :=
        Set.mem_Iio.mp eta.toOrd.2
      exact mk_level_le_continuum T eta.toOrd heta
        (T.levelCodeInjective_of_stopped hend hstop eta.toOrd heta)
  have hcarrier : Cardinal.mk TraceCarrier <= Cardinal.continuum := by
    calc
      Cardinal.mk TraceCarrier = Cardinal.mk (Set.univ : Set TraceCarrier) := by simp
      _ <= Cardinal.mk (Set.iUnion levels) :=
        Cardinal.mk_le_mk_of_subset hcover
      _ <= Cardinal.continuum := hunion
  rw [mk_traceCarrier] at hcarrier
  exact (not_lt_of_ge hcarrier) (Order.lt_succ Cardinal.continuum)

/-- The full-height endpoint supplied by counting carries a full
endhomogeneous trace prefix. -/
theorem exists_full_endhomogeneous_of_stopped {c : TraceColoring}
    (T : CoherentTraceSystem c) (hend : T.IsEndhomogeneous)
    (hstop : ∀ (rho : Ordinal) (a : T.level rho), rho < TraceHeight →
      ¬ Nonempty (TraceCandidate c (T.levelTracePrefix rho a))) :
    ∃ (a : TraceCarrier) (p : TracePrefix a),
      p.length = TraceHeight ∧ p.EndhomogeneousTo c := by
  obtain ⟨a, ha⟩ := exists_height_eq_traceHeight_of_stopped T hend hstop
  let aLevel : T.level TraceHeight := ⟨a, ha⟩
  exact ⟨a, T.levelTracePrefix TraceHeight aLevel, rfl,
    T.levelTracePrefix_endhomogeneous hend TraceHeight aLevel⟩

/-- Every natural-valued map on the trace carrier has an `aleph1`-sized fibre.
The conclusion uses the carrier's successor-of-continuum cardinality and the
regularity of `aleph1`; it does not specialize a finite-color theorem. -/
theorem traceCarrier_nat_fiber (f : TraceCarrier -> Nat) :
    ∃ n : Nat, Cardinal.aleph 1 <= Cardinal.mk (f ⁻¹' ({n} : Set Nat)) := by
  refine Cardinal.infinite_pigeonhole_card f (Cardinal.aleph 1) ?_
    Cardinal.aleph0_lt_aleph_one.le ?_
  · calc
      Cardinal.aleph 1 <= Cardinal.continuum := Cardinal.aleph_one_le_continuum
      _ <= Order.succ Cardinal.continuum := Order.le_succ _
      _ = Cardinal.mk TraceCarrier := mk_traceCarrier.symm
  · rw [Cardinal.isRegular_aleph_one.cof_ord, Cardinal.mk_nat]
    exact Cardinal.aleph0_lt_aleph_one

end TripleSystem.TriangleHost.ErdosRado
/-! ### Upstream module `Erdos593/TripleSystem/ErdosRado/EndhomogeneousLift.lean` -/

/-!
# Lifting a full endhomogeneous trace to a homogeneous pair set

This module proves the downstream, conditional part of the canonical-trace
route.  Given a trace prefix whose length is exactly `TraceHeight` and whose
pair colouring is endhomogeneous to its endpoint, it extracts an uncountable
homogeneous set.  It deliberately proves neither the existence of such a
prefix nor the global Erdos--Rado theorem.
-/

namespace TripleSystem
namespace TriangleHost
namespace ErdosRado

open scoped Cardinal Ordinal

noncomputable section

/-- The colour seen by a trace node at the distinguished endpoint. -/
noncomputable def endColor {a : TraceCarrier}
    (p : TracePrefix a) (c : TraceColoring) : p.length.ToType -> Nat :=
  fun x => c (tracePair (p.node x) a (p.node_ne_anchor x))

/-- A two-element pair contained in a trace image is oriented by its two
source indices.  The case split is essential because `Pair` is unordered. -/
theorem exists_endColor_index_of_pair_subset_nodeImage
    {a : TraceCarrier} (p : TracePrefix a) (c : TraceColoring)
    (hend : p.EndhomogeneousTo c) (A : Set p.length.ToType)
    (r : Pair TraceCarrier)
    (hr : (r.1 : Set TraceCarrier) ⊆ p.node '' A) :
    exists x, x ∈ A /\ c r = endColor p c x := by
  classical
  rcases Finset.card_eq_two.mp r.2 with ⟨x, y, hxy, hrxy⟩
  have hx : x ∈ (r.1 : Set TraceCarrier) := by
    rw [hrxy]
    simp
  have hy : y ∈ (r.1 : Set TraceCarrier) := by
    rw [hrxy]
    simp
  rcases hr hx with ⟨xi, hxiA, hxEq⟩
  rcases hr hy with ⟨zeta, hzetaA, hyEq⟩
  have hxi_zeta : xi ≠ zeta := by
    intro h
    apply hxy
    calc
      x = p.node xi := hxEq.symm
      _ = p.node zeta := by rw [h]
      _ = y := hyEq
  rcases lt_or_gt_of_ne hxi_zeta with hlt | hgt
  · refine ⟨xi, hxiA, ?_⟩
    have hr_eq : r = tracePair (p.node xi) (p.node zeta)
        (ne_of_lt (p.node_lt_node hlt)) := by
      apply Subtype.ext
      rw [hrxy]
      simp [tracePair, hxEq, hyEq]
    rw [hr_eq]
    simpa [endColor] using hend hlt
  · refine ⟨zeta, hzetaA, ?_⟩
    have hr_eq : r = tracePair (p.node zeta) (p.node xi)
        (ne_of_lt (p.node_lt_node hgt)) := by
      apply Subtype.ext
      rw [hrxy]
      ext z
      simp [tracePair, hxEq, hyEq, or_comm]
    rw [hr_eq]
    simpa [endColor] using hend hgt

/-- If the endpoint colours are constant on an index set, the corresponding
trace nodes form a homogeneous pair set. -/
theorem pairHomogeneous_nodeImage_of_endColor_constant
    {a : TraceCarrier} (p : TracePrefix a) (c : TraceColoring)
    (hend : p.EndhomogeneousTo c) (A : Set p.length.ToType) (n : Nat)
    (hconstant : forall x, x ∈ A -> endColor p c x = n) :
    PairHomogeneous c (p.node '' A) := by
  intro r s hr hs
  rcases exists_endColor_index_of_pair_subset_nodeImage p c hend A r hr with
    ⟨xi, hxiA, hrc⟩
  rcases exists_endColor_index_of_pair_subset_nodeImage p c hend A s hs with
    ⟨zeta, hzetaA, hsc⟩
  calc
    c r = endColor p c xi := hrc
    _ = n := hconstant xi hxiA
    _ = endColor p c zeta := (hconstant zeta hzetaA).symm
    _ = c s := hsc.symm

/-- Injectivity of the trace-node map transfers the exact cardinality of an
index set to its trace image. -/
theorem mk_node_image_eq
    {a : TraceCarrier} (p : TracePrefix a) (A : Set p.length.ToType) :
    Cardinal.mk (p.node '' A) = Cardinal.mk A :=
  Cardinal.mk_image_eq p.node_injective

/-- A map from an uncountable same-universe type to natural numbers has an
uncountable fibre.  `ULift` puts the natural-number codomain in the source
universe before applying cardinal pigeonhole. -/
theorem exists_nat_uncountable_fiber {gamma : Type u} (f : gamma -> Nat)
    (hgamma : Cardinal.aleph0 < Cardinal.mk gamma) :
    exists n : Nat, Cardinal.aleph0 < Cardinal.mk {x : gamma | f x = n} := by
  let : Uncountable gamma := Cardinal.aleph0_lt_mk_iff.mp hgamma
  let g : gamma -> ULift.{u} Nat := fun x => ULift.up (f x)
  have hg : Cardinal.mk (ULift.{u} Nat) < Cardinal.mk gamma := by
    rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
    exact hgamma
  obtain ⟨⟨n⟩, hn⟩ := Cardinal.exists_uncountable_fiber g hg
  have heq : g ⁻¹' ({ULift.up n} : Set (ULift.{u} Nat)) =
      {x : gamma | f x = n} := by
    ext x
    simp [g]
  rw [heq] at hn
  exact ⟨n, Cardinal.aleph0_lt_mk_iff.mpr hn⟩

/-- A full-height trace has an uncountable fibre of its endpoint-colour map. -/
theorem exists_uncountable_endColor_fiber
    {a : TraceCarrier} (p : TracePrefix a) (c : TraceColoring)
    (hfull : p.length = TraceHeight) :
    exists n : Nat, exists A : Set p.length.ToType,
      Cardinal.aleph0 < Cardinal.mk A /\
        forall x, x ∈ A -> endColor p c x = n := by
  have huncountable : Cardinal.aleph0 < Cardinal.mk p.length.ToType := by
    rw [hfull, mk_traceHeight, Cardinal.succ_aleph0]
    exact Cardinal.aleph0_lt_aleph_one
  obtain ⟨n, hn⟩ := exists_nat_uncountable_fiber (endColor p c) huncountable
  refine ⟨n, {x | endColor p c x = n}, ?_, ?_⟩
  · simpa using hn
  · intro x hx
    simpa using hx

/-- A full endhomogeneous trace yields an uncountable pair-homogeneous set
inside the trace carrier. -/
theorem exists_uncountable_pairHomogeneous_of_full_endhomogeneous
    {a : TraceCarrier} (p : TracePrefix a) (c : TraceColoring)
    (hfull : p.length = TraceHeight) (hend : p.EndhomogeneousTo c) :
    exists H : Set TraceCarrier,
      Cardinal.aleph0 < Cardinal.mk H /\ PairHomogeneous c H := by
  obtain ⟨n, A, hA, hconstant⟩ :=
    exists_uncountable_endColor_fiber p c hfull
  refine ⟨p.node '' A, ?_, ?_⟩
  · rw [mk_node_image_eq]
    exact hA
  · exact pairHomogeneous_nodeImage_of_endColor_constant
      p c hend A n hconstant

/-- Reverse the carrier reindexing after a transported trace colouring has
been made homogeneous. -/
theorem erdosRado_lift_from_trace
    (c : Pair ErdosRadoCarrier -> Nat)
    (htrace : exists H : Set TraceCarrier,
      Cardinal.aleph0 < Cardinal.mk H /\
        PairHomogeneous
          (transportedColor erdosRadoCarrierEquivTraceCarrier c) H) :
    exists K : Set ErdosRadoCarrier,
      Cardinal.aleph0 < Cardinal.mk K /\ PairHomogeneous c K := by
  rcases htrace with ⟨H, hHcard, hHhom⟩
  refine ⟨erdosRadoCarrierEquivTraceCarrier.symm '' H, ?_, ?_⟩
  · rw [mk_image_eq_of_equiv erdosRadoCarrierEquivTraceCarrier.symm H]
    exact hHcard
  · exact pairHomogeneous_symm_image
      erdosRadoCarrierEquivTraceCarrier c H hHhom

/-- Conditional downstream bridge for the canonical trace route.  Its
hypothesis is deliberately an explicit full trace; this theorem does not
construct one. -/
theorem erdosRado_uncountableHomogeneous_of_full_endhomogeneous_trace
    (c : Pair ErdosRadoCarrier -> Nat)
    (htrace : exists (a : TraceCarrier) (p : TracePrefix a),
      p.length = TraceHeight /\
        p.EndhomogeneousTo
          (transportedColor erdosRadoCarrierEquivTraceCarrier c)) :
    exists K : Set ErdosRadoCarrier,
      Cardinal.aleph0 < Cardinal.mk K /\ PairHomogeneous c K := by
  rcases htrace with ⟨a, p, hfull, hend⟩
  apply erdosRado_lift_from_trace c
  exact exists_uncountable_pairHomogeneous_of_full_endhomogeneous
    p (transportedColor erdosRadoCarrierEquivTraceCarrier c) hfull hend

/-- The exact remaining global trace-construction interface for the
countably-coloured Erdos--Rado route.

This is intentionally only a proposition: it says that every colouring admits
a full-height endhomogeneous trace in the existing canonical trace carrier.
It is not proved here and must not be confused with the partition theorem. -/
def FullEndhomogeneousTraceForEveryColoring : Prop :=
  forall c : Pair ErdosRadoCarrier -> Nat,
    exists (a : TraceCarrier) (p : TracePrefix a),
      p.length = TraceHeight /\
        p.EndhomogeneousTo
          (transportedColor erdosRadoCarrierEquivTraceCarrier c)

/-- The next upstream construction interface: for every transported colouring,
produce a coherent exact-stage chain all the way to `TraceHeight`, with
endhomogeneity already verified at every proper stage.

This remains a proposition, not a theorem.  It deliberately exposes the
remaining transfinite-recursion obligation in a form that can be attacked by
successor-stage and limit-stage lemmas separately. -/
def FullEndhomogeneousLimitChainForEveryColoring : Prop :=
  forall c : Pair ErdosRadoCarrier -> Nat,
    exists a : TraceCarrier, exists F : TracePrefix.LimitChain a TraceHeight,
      forall eta : TraceHeight.ToType,
        (F.stage eta).EndhomogeneousTo
          (transportedColor erdosRadoCarrierEquivTraceCarrier c)

/-- Constructing a stopped coherent trace system for each transported
colouring is sufficient for the requested full limit chain.  The hypothesis
is the remaining source-native recursion obligation; fixed-level injectivity
and the counting contradiction are discharged upstream. -/
theorem fullEndhomogeneousLimitChain_of_stoppedCoherentTraceSystems
    (hsystem : ∀ d : TraceColoring,
      ∃ T : CoherentTraceSystem d, T.IsEndhomogeneous ∧
        ∀ (ρ : Ordinal) (a : T.level ρ), ρ < TraceHeight →
          ¬ Nonempty (TraceCandidate d (T.levelTracePrefix ρ a))) :
    FullEndhomogeneousLimitChainForEveryColoring := by
  intro c
  let d : TraceColoring :=
    transportedColor erdosRadoCarrierEquivTraceCarrier c
  obtain ⟨T, hend, hstop⟩ := hsystem d
  obtain ⟨a, p, hp, hpEnd⟩ :=
    exists_full_endhomogeneous_of_stopped T hend hstop
  let hheight : TraceHeight ≤ p.length := hp.ge
  refine ⟨a, TracePrefix.LimitChain.ofPrefix p TraceHeight hheight, ?_⟩
  intro η
  exact hpEnd.restrict
    ((le_of_lt (Set.mem_Iio.mp η.toOrd.2)).trans hheight)

/-- A coherent endhomogeneous chain through every proper stage produces the
required full-height trace by taking its limit prefix.

The universe annotation on `hlimit` is essential: `TraceHeight` lives in the
same universe expected by `TracePrefix.LimitChain.limitPrefix`, while an
unannotated `Order.IsSuccLimit` hypothesis is generalized too far by Lean. -/
theorem fullEndhomogeneousTrace_of_fullEndhomogeneousLimitChain
    (hchain : FullEndhomogeneousLimitChainForEveryColoring) :
    FullEndhomogeneousTraceForEveryColoring := by
  have hlimit : Order.IsSuccLimit.{1} TraceHeight :=
    Cardinal.isSuccLimit_ord (Order.le_succ (Cardinal.aleph0))
  intro c
  rcases hchain c with ⟨a, F, hend⟩
  refine ⟨a, F.limitPrefix hlimit le_rfl, rfl, ?_⟩
  exact F.endhomogeneous_limitPrefix hlimit le_rfl
    (transportedColor erdosRadoCarrierEquivTraceCarrier c) hend

/-- A universal full endhomogeneous trace construction is exactly sufficient
for the cardinal-form homogeneous-pair-set target.

The theorem only composes the checked full-trace extraction with the public
`ErdosRadoUncountableHomogeneousPairSet` interface; it does not construct the
traces. -/
theorem erdosRadoUncountableHomogeneousPairSet_of_fullEndhomogeneousTrace
    (htrace : FullEndhomogeneousTraceForEveryColoring) :
    ErdosRadoUncountableHomogeneousPairSet := by
  intro c
  exact erdosRado_uncountableHomogeneous_of_full_endhomogeneous_trace
    c (htrace c)

/-- A universal full endhomogeneous trace construction is sufficient for the
public pair-Ramsey interface on the Erdos--Rado carrier.

This is the final checked composition layer before the still-missing
full-height trace construction theorem. -/
theorem pairRamseyTriangle_erdosRadoCarrier_of_fullEndhomogeneousTrace
    (htrace : FullEndhomogeneousTraceForEveryColoring) :
    PairRamseyTriangle ErdosRadoCarrier :=
  pairRamseyTriangle_erdosRadoCarrier_of_uncountable
    (erdosRadoUncountableHomogeneousPairSet_of_fullEndhomogeneousTrace htrace)

end

end ErdosRado
end TriangleHost
end TripleSystem
/-! ### Upstream module `Erdos593/TripleSystem/ErdosRado/Theorem.lean` -/

namespace TripleSystem.TriangleHost.ErdosRado

/-- Every coloring admits a coherent endhomogeneous limit chain through all
proper trace stages. -/
theorem fullEndhomogeneousLimitChainForEveryColoring :
    FullEndhomogeneousLimitChainForEveryColoring :=
  fullEndhomogeneousLimitChain_of_stoppedCoherentTraceSystems
    TraceIteration.stoppedCoherentTraceSystemsForEveryColoring

/-- Every coloring admits a full-height endhomogeneous trace. -/
theorem fullEndhomogeneousTraceForEveryColoring :
    FullEndhomogeneousTraceForEveryColoring :=
  fullEndhomogeneousTrace_of_fullEndhomogeneousLimitChain
    fullEndhomogeneousLimitChainForEveryColoring

/-- The Erdos--Rado carrier has an uncountable homogeneous pair set for every
natural-valued coloring. -/
theorem erdosRadoUncountableHomogeneousPairSet :
    ErdosRadoUncountableHomogeneousPairSet :=
  erdosRadoUncountableHomogeneousPairSet_of_fullEndhomogeneousTrace
    fullEndhomogeneousTraceForEveryColoring

/-- The Erdos--Rado carrier satisfies the local pair-Ramsey interface used by
the triangle-host argument. -/
theorem pairRamseyTriangle_erdosRadoCarrier :
    PairRamseyTriangle ErdosRadoCarrier :=
  pairRamseyTriangle_erdosRadoCarrier_of_fullEndhomogeneousTrace
    fullEndhomogeneousTraceForEveryColoring

end TripleSystem.TriangleHost.ErdosRado
/-! ### Upstream module `Erdos593/TripleSystem/EdgeRestriction.lean` -/

/-!
# Edge restrictions

For reconstruction, a set of source hyperedges determines an exact subsystem
on the union of their incident vertices.  The canonical embedding records this
subsystem as a non-induced copy in the ambient triple system.
-/

namespace TripleSystem

variable {V : Type u} {E : Type v} (F : TripleSystem V E)

/-- The set of points lying on at least one edge whose index belongs to `S`. -/
def edgeSupportSet (S : Set E) : Set V :=
  {x | ∃ e : E, e ∈ S ∧ F.Inc x e}

/-- The point support of a finite family of triple edges is finite. -/
theorem edgeSupportSet_finite {S : Set E} (hS : S.Finite) :
    (F.edgeSupportSet S).Finite := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
      simp [edgeSupportSet]
  | insert hnotmem hfinite ih =>
      rename_i e S
      rw [show F.edgeSupportSet (insert e S) =
        {x : V | F.Inc x e} ∪ F.edgeSupportSet S by
          ext x
          simp [edgeSupportSet]]
      exact (Set.finite_of_ncard_ne_zero (by
        rw [F.edge_ncard e]
        decide)).union ih

/-- The type of points supported by an edge-index set. -/
abbrev EdgeSupport (S : Set E) := F.edgeSupportSet S

/-- Restrict to the edges indexed by `S`, retaining exactly their incident
points. -/
def edgeRestriction (S : Set E) : TripleSystem (F.EdgeSupport S) S where
  Inc x e := F.Inc x.1 e.1
  edge_ncard := by
    intro e
    change Set.ncard {x : F.EdgeSupport S |
      (x : V) ∈ {y : V | F.Inc y e.1}} = 3
    rw [Set.ncard_subtype]
    have hsubset : {x : V | F.Inc x e.1} ⊆
        F.edgeSupportSet S := by
      intro x hx
      exact ⟨e.1, e.2, hx⟩
    change Set.ncard ({x : V | F.Inc x e.1} ∩ F.edgeSupportSet S) = 3
    rw [Set.inter_eq_left.mpr hsubset]
    exact F.edge_ncard e.1
  simple := by
    intro e d h
    apply Subtype.ext
    apply F.simple
    ext x
    constructor
    · intro hxe
      let x' : F.EdgeSupport S := ⟨x, e.1, e.2, hxe⟩
      have hx := Set.ext_iff.mp h x'
      exact hx.mp hxe
    · intro hxd
      let x' : F.EdgeSupport S := ⟨x, d.1, d.2, hxd⟩
      have hx := Set.ext_iff.mp h x'
      exact hx.mpr hxd

@[simp]
theorem edgeRestriction_inc (S : Set E) (x : F.EdgeSupport S) (e : S) :
    (F.edgeRestriction S).Inc x e ↔ F.Inc x.1 e.1 :=
  Iff.rfl

/-- The canonical embedding of an edge restriction into the ambient system. -/
def edgeRestrictionEmbedding (S : Set E) :
    (F.edgeRestriction S).Embedding F where
  vertex := ⟨Subtype.val, Subtype.val_injective⟩
  edge := Subtype.val
  map_edge := by
    intro e
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, e.1, e.2, hx⟩, hx, rfl⟩

end TripleSystem
/-! ### Upstream module `Erdos593/TripleSystem/Isolated.lean` -/

/-!
# Isolated-point reduction

The isolated-point reduction keeps the edge-index type unchanged and restricts
the vertex type to points incident with at least one edge.  Since every point of
an edge is non-isolated, this restriction preserves every edge, its cardinality,
and simplicity.
-/

namespace TripleSystem

variable {V : Type u} {E : Type v} (F : TripleSystem V E)

/-- A triple system has no isolated points when every point lies on an edge. -/
def HasNoIsolatedPoints : Prop :=
  ∀ x, ¬F.IsIsolated x

/-- Any point incident with an edge is non-isolated. -/
theorem not_isolated_of_inc {x : V} {e : E} (hxe : F.Inc x e) :
    ¬F.IsIsolated x := by
  intro hx
  exact hx e hxe

/-- Classically, being non-isolated is equivalent to lying on some edge. -/
theorem not_isolated_iff_exists_inc {x : V} :
    ¬F.IsIsolated x ↔ ∃ e, F.Inc x e := by
  classical
  simp [IsIsolated]

/-- The type of non-isolated points of `F`. -/
abbrev NonIsolatedPoint :=
  {x : V // ¬F.IsIsolated x}

/-- Delete all isolated points while retaining the original edge indices. -/
def isolatedReduction : TripleSystem F.NonIsolatedPoint E where
  Inc x e := F.Inc x.1 e
  edge_ncard := by
    intro e
    change Set.ncard {x : F.NonIsolatedPoint |
      (x : V) ∈ {y : V | F.Inc y e}} = 3
    rw [Set.ncard_subtype]
    have hsubset : {x : V | F.Inc x e} ⊆ {x : V | ¬F.IsIsolated x} := by
      intro x hx
      exact F.not_isolated_of_inc hx
    rw [Set.inter_eq_left.mpr hsubset]
    exact F.edge_ncard e
  simple := by
    intro e f hef
    apply F.simple
    ext x
    constructor
    · intro hxe
      let x' : F.NonIsolatedPoint := ⟨x, F.not_isolated_of_inc hxe⟩
      have hiff := Set.ext_iff.mp hef x'
      exact hiff.mp hxe
    · intro hxf
      let x' : F.NonIsolatedPoint := ⟨x, F.not_isolated_of_inc hxf⟩
      have hiff := Set.ext_iff.mp hef x'
      exact hiff.mpr hxf

@[simp]
theorem isolatedReduction_inc {x : F.NonIsolatedPoint} {e : E} :
    F.isolatedReduction.Inc x e ↔ F.Inc x.1 e :=
  Iff.rfl

/-- Each reduced edge still has exactly three points. -/
theorem isolatedReduction_edge_ncard (e : E) :
    Set.ncard {x : F.NonIsolatedPoint | F.isolatedReduction.Inc x e} = 3 :=
  F.isolatedReduction.edge_ncard e

/-- Distinct edge indices remain distinct after isolated points are deleted. -/
theorem isolatedReduction_simple :
    Function.Injective (fun e => {x | F.isolatedReduction.Inc x e}) :=
  F.isolatedReduction.simple

/-- Deleting isolated points preserves linearity. -/
theorem isolatedReduction_linear (hlinear : F.Linear) :
    F.isolatedReduction.Linear := by
  intro e f x y hef hxe hxf hye hyf
  apply Subtype.ext
  exact hlinear hef hxe hxf hye hyf

/-- The isolated-point reduction has no isolated points. -/
theorem isolatedReduction_hasNoIsolatedPoints :
    F.isolatedReduction.HasNoIsolatedPoints := by
  intro x hx
  exact x.property hx

end TripleSystem

/-! ### Upstream module `Erdos593/TripleSystem/Isomorph.lean` -/

/-!
# Triple-system isomorphisms

An isomorphism of edge-indexed triple systems relabels both the vertices and
the edge indices by equivalences, and preserves incidence in both directions.
Relabelling only the vertices would not be sufficient: the edge indices are
part of the representation used by the Levi graph.
-/

namespace TripleSystem

variable {V : Type u} {E : Type v}
variable {V' : Type u'} {E' : Type v'}
variable {V'' : Type u''} {E'' : Type v''}

/-- An incidence-preserving relabelling of both vertices and edge indices. -/
structure Iso (F : TripleSystem V E) (F' : TripleSystem V' E') where
  /-- The bijective relabelling of vertices. -/
  vertexEquiv : V ≃ V'
  /-- The bijective relabelling of edge indices. -/
  edgeEquiv : E ≃ E'
  /-- Incidence is preserved and reflected by the two relabellings. -/
  map_inc_iff : ∀ x e,
    F.Inc x e ↔ F'.Inc (vertexEquiv x) (edgeEquiv e)

namespace Iso

variable {F : TripleSystem V E}
variable {F' : TripleSystem V' E'}
variable {F'' : TripleSystem V'' E''}

/-- The identity relabelling. -/
def refl (F : TripleSystem V E) : Iso F F where
  vertexEquiv := Equiv.refl V
  edgeEquiv := Equiv.refl E
  map_inc_iff := fun _ _ => Iff.rfl

/-- Reverse an isomorphism by using the inverse vertex and edge relabellings. -/
def symm (f : Iso F F') : Iso F' F where
  vertexEquiv := f.vertexEquiv.symm
  edgeEquiv := f.edgeEquiv.symm
  map_inc_iff := by
    intro x e
    simpa using
      (f.map_inc_iff (f.vertexEquiv.symm x) (f.edgeEquiv.symm e)).symm

/-- Compose two incidence-preserving relabellings. -/
def trans (f : Iso F F') (g : Iso F' F'') : Iso F F'' where
  vertexEquiv := f.vertexEquiv.trans g.vertexEquiv
  edgeEquiv := f.edgeEquiv.trans g.edgeEquiv
  map_inc_iff := by
    intro x e
    exact (f.map_inc_iff x e).trans
      (g.map_inc_iff (f.vertexEquiv x) (f.edgeEquiv e))

end Iso

/-- Two edge-indexed triple systems are isomorphic when some simultaneous
vertex-and-edge relabelling preserves incidence. -/
def Isomorphic (F : TripleSystem V E) (F' : TripleSystem V' E') : Prop :=
  Nonempty (Iso F F')

/-- Every triple system is isomorphic to itself. -/
@[refl]
theorem isomorphic_refl (F : TripleSystem V E) : Isomorphic F F :=
  ⟨Iso.refl F⟩

/-- Triple-system isomorphism is symmetric. -/
theorem Isomorphic.symm {F : TripleSystem V E} {F' : TripleSystem V' E'}
    (h : Isomorphic F F') : Isomorphic F' F :=
  h.map Iso.symm

/-- Triple-system isomorphism is transitive, including across different
vertex and edge-index types. -/
theorem Isomorphic.trans
    {F : TripleSystem V E} {F' : TripleSystem V' E'}
    {F'' : TripleSystem V'' E''}
    (h : Isomorphic F F') (h' : Isomorphic F' F'') : Isomorphic F F'' := by
  rcases h with ⟨f⟩
  rcases h' with ⟨g⟩
  exact ⟨f.trans g⟩

/-- Reversing both sides does not change whether two systems are isomorphic. -/
theorem isomorphic_comm {F : TripleSystem V E} {F' : TripleSystem V' E'} :
    Isomorphic F F' ↔ Isomorphic F' F :=
  ⟨Isomorphic.symm, Isomorphic.symm⟩

/-- On systems with fixed vertex and edge-index types, isomorphism is an
equivalence relation. -/
theorem isomorphic_equivalence :
    Equivalence (@Isomorphic V E V E) :=
  ⟨isomorphic_refl, Isomorphic.symm, Isomorphic.trans⟩

/-- The setoid of triple systems modulo simultaneous vertex-and-edge
relabelling.  This is intentionally a named definition rather than a global
instance. -/
def isomorphicSetoid : Setoid (TripleSystem V E) where
  r := Isomorphic
  iseqv := isomorphic_equivalence

end TripleSystem

/-! ### Upstream module `Erdos593/Graph/Bridge.lean` -/

/-!
# Elementary bridge lemmas

Small finite/simple-graph facts used by the Levi-graph decomposition.
-/

namespace SimpleGraph

variable {V : Type u}

/-- The manuscript-level set of bridges.  The edge-membership conjunct is
essential: mathlib's `SimpleGraph.IsBridge` is an endpoint-disconnection
predicate and does not itself assert that the unordered pair is an edge. -/
def bridgeEdges (G : _root_.SimpleGraph V) : Set (Sym2 V) :=
  {e | e ∈ G.edgeSet ∧ G.IsBridge e}

/-- An edge whose endpoint `v` has no neighbour other than `u` is a bridge. -/
-- ARISTOTLE_TARGET G1
theorem isBridge_of_adj_of_unique_neighbor
    (G : _root_.SimpleGraph V) {u v : V}
    (huv : G.Adj u v)
    (hv : ∀ ⦃w : V⦄, G.Adj v w → w = u) :
    G.IsBridge s(u, v) := by
  rw [_root_.SimpleGraph.isBridge_iff]
  intro hreach
  have hr := hreach.symm
  rw [_root_.SimpleGraph.reachable_eq_reflTransGen] at hr
  rcases hr.cases_head with h | ⟨w, hw, -⟩
  · exact huv.ne' h
  · rw [_root_.SimpleGraph.deleteEdges_adj] at hw
    obtain ⟨hgvw, hnot⟩ := hw
    have hwu : w = u := hv hgvw
    subst w
    exact hnot (by simp [Sym2.eq_swap])

end SimpleGraph

/-! ### Upstream module `Erdos593/TripleSystem/Levi.lean` -/

/-!
# Levi graphs

The Levi graph of a triple system has point-nodes on the left and hyperedge-nodes
on the right, with adjacency given by incidence.
-/

namespace TripleSystem

variable {V : Type u} {E : Type v} (F : TripleSystem V E)

/-- Directed point-to-edge incidence before `SimpleGraph.fromRel` symmetrizes it. -/
def incidenceRel : V ⊕ E → V ⊕ E → Prop
  | .inl x, .inr e => F.Inc x e
  | _, _ => False

/-- The bipartite point-edge incidence graph of a triple system. -/
def levi : _root_.SimpleGraph (V ⊕ E) :=
  _root_.SimpleGraph.fromRel F.incidenceRel

@[simp]
theorem levi_adj_point_edge {x : V} {e : E} :
    F.levi.Adj (.inl x) (.inr e) ↔ F.Inc x e := by
  simp [levi, incidenceRel]

@[simp]
theorem levi_adj_edge_point {x : V} {e : E} :
    F.levi.Adj (.inr e) (.inl x) ↔ F.Inc x e := by
  simp [levi, incidenceRel]

@[simp]
theorem not_levi_adj_point_point {x y : V} :
    ¬F.levi.Adj (.inl x) (.inl y) := by
  simp [levi, incidenceRel]

@[simp]
theorem not_levi_adj_edge_edge {e f : E} :
    ¬F.levi.Adj (.inr e) (.inr f) := by
  simp [levi, incidenceRel]

/-- A Levi hyperedge-node has exactly the three point-neighbours incident with
the corresponding hyperedge. -/
-- ARISTOTLE_TARGET B2
theorem levi_edge_neighbor_ncard (e : E) :
    (F.levi.neighborSet (.inr e)).ncard = 3 := by
  rw [show F.levi.neighborSet (.inr e) =
    Set.image (fun x : V => Sum.inl x) {x : V | F.Inc x e} by
      ext x
      cases x <;> simp +decide]
  rw [Set.ncard_image_of_injective _ Sum.inl_injective]
  exact F.edgeSet_ncard e

end TripleSystem

/-! ### Upstream module `Erdos593/TripleSystem/Intrinsic.lean` -/

/-!
# Intrinsic structural conditions

The finite structural kernel characterizes the constructive class by linearity,
a genuine Levi-graph bridge at each hyperedge-node, and even Berge-cycle length.
A Berge cycle of length `k` is represented by a Levi cycle of length `2 * k`, so
even Berge length is encoded by divisibility of the Levi-cycle length by four.
-/

namespace TripleSystem

variable {V : Type u} {E : Type v} (F : TripleSystem V E)

/-- Every Levi hyperedge-node is incident with an actual bridge edge. -/
def BridgeAtEveryEdge : Prop :=
  ∀ e : E, ∃ x : V,
    s(Sum.inl x, Sum.inr e) ∈ SimpleGraph.bridgeEdges F.levi

/-- Every Berge cycle has even length, expressed on the corresponding Levi cycle. -/
def EvenBergeCycles : Prop :=
  ∀ ⦃z : V ⊕ E⦄ (c : F.levi.Walk z z), c.IsCycle → 4 ∣ c.length

/-- The three intrinsic conditions appearing in the finite classification. -/
def Intrinsic : Prop :=
  F.Linear ∧ F.BridgeAtEveryEdge ∧ F.EvenBergeCycles

end TripleSystem

/-! ### Upstream module `Erdos593/TripleSystem/IsomorphIntrinsic.lean` -/

/-!
# Isomorphism invariance of the intrinsic conditions

The finite reconstruction is naturally obtained only up to simultaneous
vertex and edge relabelling.  This file packages the corresponding Levi-graph
isomorphism and proves that each intrinsic condition is invariant.
-/

namespace TripleSystem
namespace Iso

variable {V : Type u} {E : Type v}
variable {V' : Type u'} {E' : Type v'}
variable {F : TripleSystem V E} {F' : TripleSystem V' E'}

/-- A triple-system isomorphism induces the canonical isomorphism of Levi
graphs, with point-nodes sent to point-nodes and edge-nodes to edge-nodes. -/
-- ARISTOTLE_ISO_TARGET I1
def leviIso (f : Iso F F') : F.levi ≃g F'.levi where
  toEquiv := Equiv.sumCongr f.vertexEquiv f.edgeEquiv
  map_rel_iff' := by
    rintro (x | e) (y | d) <;> simp [f.map_inc_iff]

/-- Linearity is invariant under simultaneous vertex and edge relabelling. -/
-- ARISTOTLE_ISO_TARGET I2
theorem linear_iff (f : Iso F F') : F.Linear ↔ F'.Linear := by
  constructor
  · intro h e' d' x' y' hed hx_e hx_d hy_e hy_d
    let e := f.edgeEquiv.symm e'
    let d := f.edgeEquiv.symm d'
    let x := f.vertexEquiv.symm x'
    let y := f.vertexEquiv.symm y'
    have hed' : e ≠ d := by
      intro heq
      apply hed
      simpa [e, d] using congrArg f.edgeEquiv heq
    have hxy : x = y := h hed'
      ((f.map_inc_iff x e).mpr (by simpa [x, e] using hx_e))
      ((f.map_inc_iff x d).mpr (by simpa [x, d] using hx_d))
      ((f.map_inc_iff y e).mpr (by simpa [y, e] using hy_e))
      ((f.map_inc_iff y d).mpr (by simpa [y, d] using hy_d))
    simpa [x, y] using congrArg f.vertexEquiv hxy
  · intro h e d x y hed hx_e hx_d hy_e hy_d
    have hed' : f.edgeEquiv e ≠ f.edgeEquiv d := f.edgeEquiv.injective.ne hed
    exact f.vertexEquiv.injective <| h hed'
      ((f.map_inc_iff x e).mp hx_e) ((f.map_inc_iff x d).mp hx_d)
      ((f.map_inc_iff y e).mp hy_e) ((f.map_inc_iff y d).mp hy_d)

private theorem isBridge_iff_of_iso {A B : Type*}
    {P : _root_.SimpleGraph A} {Q : _root_.SimpleGraph B}
    (g : P ≃g Q) (a b : A) :
    P.IsBridge s(a, b) ↔ Q.IsBridge s(g a, g b) := by
  let gd : P.deleteEdges {s(a, b)} ≃g
      Q.deleteEdges {s(g a, g b)} :=
    { toEquiv := g.toEquiv
      map_rel_iff' := by
        intro x y
        simp [g.map_adj_iff] }
  change (¬(P.deleteEdges {s(a, b)}).Reachable a b) ↔
    ¬(Q.deleteEdges {s(g a, g b)}).Reachable (g a) (g b)
  exact not_congr gd.reachable_iff.symm

/-- The incident-Levi-bridge condition is invariant under isomorphism. -/
-- ARISTOTLE_ISO_TARGET I3
theorem bridgeAtEveryEdge_iff (f : Iso F F') :
    F.BridgeAtEveryEdge ↔ F'.BridgeAtEveryEdge := by
  let g := leviIso f
  constructor
  · intro h e'
    obtain ⟨x, hx⟩ := h (f.edgeEquiv.symm e')
    refine ⟨f.vertexEquiv x, ?_⟩
    rcases hx with ⟨hadj, hbridge⟩
    constructor
    · simpa [g, leviIso] using g.map_mem_edgeSet_iff.mpr hadj
    · simpa [g, leviIso] using
        (isBridge_iff_of_iso g (Sum.inl x)
          (Sum.inr (f.edgeEquiv.symm e'))).mp hbridge
  · intro h e
    obtain ⟨x', hx⟩ := h (f.edgeEquiv e)
    refine ⟨f.vertexEquiv.symm x', ?_⟩
    rcases hx with ⟨hadj, hbridge⟩
    constructor
    · have hm := g.symm.map_mem_edgeSet_iff.mpr hadj
      simpa [g, leviIso] using hm
    · have hb := (isBridge_iff_of_iso g.symm (Sum.inl x')
          (Sum.inr (f.edgeEquiv e))).mp hbridge
      simpa [g, leviIso] using hb

/-- Divisibility by four of all Levi-cycle lengths is invariant under
isomorphism. -/
-- ARISTOTLE_ISO_TARGET I4
theorem evenBergeCycles_iff (f : Iso F F') :
    F.EvenBergeCycles ↔ F'.EvenBergeCycles := by
  let g := leviIso f
  constructor
  · intro h z c hc
    let d := c.map g.symm.toHom
    have hd : d.IsCycle := hc.map g.symm.injective
    have hdiv := h d hd
    simpa [d, _root_.SimpleGraph.Walk.length_map] using hdiv
  · intro h z c hc
    let d := c.map g.toHom
    have hd : d.IsCycle := hc.map g.injective
    have hdiv := h d hd
    simpa [d, _root_.SimpleGraph.Walk.length_map] using hdiv

/-- The full intrinsic predicate is invariant under triple-system
isomorphism. -/
-- ARISTOTLE_ISO_TARGET I5
theorem intrinsic_iff (f : Iso F F') : F.Intrinsic ↔ F'.Intrinsic := by
  simp only [Intrinsic, linear_iff f, bridgeAtEveryEdge_iff f,
    evenBergeCycles_iff f]

end Iso
end TripleSystem
/-! ### Upstream module `Erdos593/TripleSystem/EmbeddingEdgeRestriction.lean` -/

/-!
# Exact edge restrictions of embeddings

An embedding need not be induced, but it is an isomorphism onto the
restriction formed by the host-edge indices it explicitly selects, provided
the source has no isolated vertices.  This is the first exact bridge from a
finite linear source to a finite linear host-edge restriction.
-/

namespace TripleSystem

namespace Embedding

variable {V : Type u} {E : Type v} {W : Type w} {D : Type x}
variable {F : TripleSystem V E} {H : TripleSystem W D}

/-- The host edge indices selected by an embedding. -/
def edgeImage (f : F.Embedding H) : Set D := Set.range f.edge

/-- The embedding identifies the source edge-index type with its image. -/
noncomputable def edgeImageEdgeEquiv (f : F.Embedding H) : E ≃ f.edgeImage :=
  Equiv.ofBijective (fun e => ⟨f.edge e, ⟨e, rfl⟩⟩) (by
    constructor
    · intro e e' h
      exact f.edge_injective (congrArg Subtype.val h)
    · intro d
      rcases d.property with ⟨e, he⟩
      refine ⟨e, ?_⟩
      exact Subtype.ext he)

/-- If the source has no isolated points, its vertices identify with the
support of the selected host edges. -/
noncomputable def edgeImageVertexEquiv (f : F.Embedding H)
    (hF : F.HasNoIsolatedPoints) : V ≃ H.EdgeSupport f.edgeImage := by
  let phi : V → H.EdgeSupport f.edgeImage := fun x =>
    ⟨f.vertex x, by
      rcases F.not_isolated_iff_exists_inc.mp (hF x) with ⟨e, hxe⟩
      change ∃ d : D, d ∈ f.edgeImage ∧ H.Inc (f.vertex x) d
      refine ⟨f.edge e, ⟨e, rfl⟩, ?_⟩
      have hset := Set.ext_iff.mp (f.map_edge e) (f.vertex x)
      exact hset.mp ⟨x, hxe, rfl⟩⟩
  apply Equiv.ofBijective phi
  constructor
  · intro x y hxy
    exact f.vertex.injective (congrArg Subtype.val hxy)
  · intro y
    rcases y.property with ⟨d, ⟨e, rfl⟩, hye⟩
    have hset := Set.ext_iff.mp (f.map_edge e) y.1
    rcases hset.mpr hye with ⟨x, hxe, hxy⟩
    refine ⟨x, ?_⟩
    exact Subtype.ext hxy

/-- An embedding is an isomorphism onto the exact restriction to its selected
host edges, once isolated source vertices have been removed. -/
noncomputable def imageEdgeRestrictionIso (f : F.Embedding H)
    (hF : F.HasNoIsolatedPoints) :
    Iso F (H.edgeRestriction f.edgeImage) where
  vertexEquiv := f.edgeImageVertexEquiv hF
  edgeEquiv := f.edgeImageEdgeEquiv
  map_inc_iff := by
    intro x e
    change F.Inc x e ↔ H.Inc (f.vertex x) (f.edge e)
    have hset := Set.ext_iff.mp (f.map_edge e) (f.vertex x)
    constructor
    · intro hxe
      exact hset.mp ⟨x, hxe, rfl⟩
    · intro hxe
      rcases hset.mpr hxe with ⟨y, hye, hyx⟩
      have hyx' : y = x := f.vertex.injective hyx
      simpa [hyx'] using hye

/-- Exact edge restrictions preserve linearity along embeddings. -/
theorem imageEdgeRestriction_linear (f : F.Embedding H)
    (hF : F.HasNoIsolatedPoints) (hlinear : F.Linear) :
    (H.edgeRestriction f.edgeImage).Linear :=
  (f.imageEdgeRestrictionIso hF).linear_iff.mp hlinear

end Embedding

end TripleSystem

/-! ### Upstream module `Erdos593/TripleSystem/EmbeddingLinearity.lean` -/

/-!
# Linearity reflected by triple-system embeddings

Although triple-system embeddings are non-induced, they carry each source
edge exactly onto a selected target edge.  Consequently target linearity
reflects back to the source.
-/

namespace TripleSystem

namespace Embedding

variable {V : Type u} {E : Type v} {W : Type w} {D : Type x}
variable {F : TripleSystem V E} {H : TripleSystem W D}

/-- A non-induced embedding into a linear target has a linear source. -/
theorem source_linear_of_target_linear
    (f : F.Embedding H) (hlinear : H.Linear) : F.Linear := by
  intro e d x y hed hxe hxd hye hyd
  apply f.vertex.injective
  apply hlinear (f.edge_injective.ne hed)
  · have hset := Set.ext_iff.mp (f.map_edge e) (f.vertex x)
    exact hset.mp ⟨x, hxe, rfl⟩
  · have hset := Set.ext_iff.mp (f.map_edge d) (f.vertex x)
    exact hset.mp ⟨x, hxd, rfl⟩
  · have hset := Set.ext_iff.mp (f.map_edge e) (f.vertex y)
    exact hset.mp ⟨y, hye, rfl⟩
  · have hset := Set.ext_iff.mp (f.map_edge d) (f.vertex y)
    exact hset.mp ⟨y, hyd, rfl⟩

/-- It is enough for the exact restriction to the selected image edges to be
linear, provided the source has no isolated vertices. -/
theorem source_linear_of_imageEdgeRestriction_linear
    (f : F.Embedding H) (hF : F.HasNoIsolatedPoints)
    (hlinear : (H.edgeRestriction f.edgeImage).Linear) : F.Linear :=
  (f.imageEdgeRestrictionIso hF).linear_iff.mpr hlinear
end Embedding

end TripleSystem

/-! ### Upstream module `Erdos593/TripleSystem/NonlinearObstruction.lean` -/

/-!
# Nonlinearity obstruction to obligatoriness

This is a generic negative-host endpoint.  It says that a non-linear source
cannot be obligatory whenever an uncountably chromatic linear host in the
ambient universes is available.  Constructing such a host is intentionally a
separate Erdős--Rado task.
-/

namespace TripleSystem

variable {V : Type u} {E : Type v} {W : Type u} {D : Type v}
variable {F : TripleSystem V E} {H : TripleSystem W D}

/-- A non-linear source fails to be obligatory in the presence of a linear
host of uncountable chromatic cardinality. -/
theorem not_isObligatory_of_not_linear_of_linear_highChromatic
    [DecidableEq W]
    (hnotlinear : ¬ F.Linear) (hHlinear : H.Linear)
    (hchi : Cardinal.aleph0 < H.chromaticCardinal) : ¬ F.IsObligatory := by
  intro hF
  rcases hF W D H hchi with ⟨f⟩
  exact hnotlinear (f.source_linear_of_target_linear hHlinear)

end TripleSystem

/-! ### Upstream module `Erdos593/TripleSystem/DisjointUnion.lean` -/

/-!
# Disjoint unions of triple systems

This file defines the binary disjoint union of two edge-indexed triple systems.
Both vertices and edge indices are tagged by a sum, so incidences occur exactly
within the corresponding summand.
-/

namespace TripleSystem

variable {V : Type u} {E : Type v} {W : Type w} {D : Type z}

/-- Incidence in a disjoint union: an incident vertex and edge must lie in the
same summand, where incidence is inherited from that summand. -/
def disjointUnionInc (F : TripleSystem V E) (G : TripleSystem W D) :
    V ⊕ W → E ⊕ D → Prop
  | .inl x, .inl e => F.Inc x e
  | .inr y, .inr d => G.Inc y d
  | .inl _, .inr _ => False
  | .inr _, .inl _ => False

/-- The binary disjoint union of two simple triple systems. -/
def disjointUnion (F : TripleSystem V E) (G : TripleSystem W D) :
    TripleSystem (V ⊕ W) (E ⊕ D) where
  Inc := disjointUnionInc F G
  edge_ncard := by
    rintro (e | d)
    · have hset :
          {x : V ⊕ W | disjointUnionInc F G x (.inl e)} =
            Sum.inl '' F.edgeSet e := by
        ext x
        cases x <;> simp [disjointUnionInc, edgeSet]
      rw [hset, Set.ncard_image_of_injective _ Sum.inl_injective,
        F.edgeSet_ncard]
    · have hset :
          {x : V ⊕ W | disjointUnionInc F G x (.inr d)} =
            Sum.inr '' G.edgeSet d := by
        ext x
        cases x <;> simp [disjointUnionInc, edgeSet]
      rw [hset, Set.ncard_image_of_injective _ Sum.inr_injective,
        G.edgeSet_ncard]
  simple := by
    intro a b hab
    cases a with
    | inl e =>
        cases b with
        | inl f =>
            apply congrArg Sum.inl
            apply F.simple
            ext x
            have hx := Set.ext_iff.mp hab (Sum.inl x)
            simpa [disjointUnionInc] using hx
        | inr d =>
            exfalso
            have hne : Set.ncard {x : V | F.Inc x e} ≠ 0 := by
              rw [F.edge_ncard e]
              decide
            obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero hne
            have hmem := (Set.ext_iff.mp hab (Sum.inl x)).mp hx
            simp [disjointUnionInc] at hmem
    | inr d =>
        cases b with
        | inl e =>
            exfalso
            have hne : Set.ncard {y : W | G.Inc y d} ≠ 0 := by
              rw [G.edge_ncard d]
              decide
            obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero hne
            have hmem := (Set.ext_iff.mp hab (Sum.inr y)).mp hy
            simp [disjointUnionInc] at hmem
        | inr c =>
            apply congrArg Sum.inr
            apply G.simple
            ext y
            have hy := Set.ext_iff.mp hab (Sum.inr y)
            simpa [disjointUnionInc] using hy

@[simp]
theorem disjointUnion_inc_inl_inl (F : TripleSystem V E) (G : TripleSystem W D)
    (x : V) (e : E) :
    (F.disjointUnion G).Inc (.inl x) (.inl e) ↔ F.Inc x e :=
  Iff.rfl

@[simp]
theorem disjointUnion_inc_inr_inr (F : TripleSystem V E) (G : TripleSystem W D)
    (y : W) (d : D) :
    (F.disjointUnion G).Inc (.inr y) (.inr d) ↔ G.Inc y d :=
  Iff.rfl

@[simp]
theorem disjointUnion_not_inc_inl_inr (F : TripleSystem V E) (G : TripleSystem W D)
    (x : V) (d : D) :
    ¬(F.disjointUnion G).Inc (.inl x) (.inr d) := by
  simp [disjointUnion, disjointUnionInc]

@[simp]
theorem disjointUnion_not_inc_inr_inl (F : TripleSystem V E) (G : TripleSystem W D)
    (y : W) (e : E) :
    ¬(F.disjointUnion G).Inc (.inr y) (.inl e) := by
  simp [disjointUnion, disjointUnionInc]

@[simp]
theorem disjointUnion_edgeSet_inl (F : TripleSystem V E) (G : TripleSystem W D)
    (e : E) :
    (F.disjointUnion G).edgeSet (.inl e) = Sum.inl '' F.edgeSet e := by
  ext x
  cases x <;> simp [edgeSet, disjointUnion, disjointUnionInc]

@[simp]
theorem disjointUnion_edgeSet_inr (F : TripleSystem V E) (G : TripleSystem W D)
    (d : D) :
    (F.disjointUnion G).edgeSet (.inr d) = Sum.inr '' G.edgeSet d := by
  ext x
  cases x <;> simp [edgeSet, disjointUnion, disjointUnionInc]

end TripleSystem

/-! ### Upstream module `Erdos593/TripleSystem/ObligatoryDisjointUnion.lean` -/

/-!
# Finite deletion and disjoint-union closure for obligatory triple systems

This file starts the infinitary-facing positive theory.  Restriction to a
vertex set retains precisely those host hyperedges contained in that set.  A
proper colouring after deleting finitely many vertices extends by assigning a
private colour to every deleted vertex; consequently finite deletion preserves
uncountable chromatic cardinality.  This lets two finite obligatory systems be
embedded successively with disjoint images.
-/

section

open scoped Cardinal

namespace TripleSystem

variable {V W X : Type u} {E D A : Type v}

section Restriction

variable (H : TripleSystem W D) (S : Set W)

/-- The edge indices retained by restriction to `S`: exactly the host edges
whose three vertices all lie in `S`. -/
abbrev RestrictedEdge := {d : D // H.edgeSet d ⊆ S}

/-- Restrict a triple system to a set of vertices, retaining precisely the
hyperedges wholly contained in that set. -/
def vertexRestriction : TripleSystem S (H.RestrictedEdge S) where
  Inc x d := H.Inc x.1 d.1
  edge_ncard := by
    intro d
    have himage :
        ((fun x : S => (x : W)) ''
            {x : S | H.Inc x.1 d.1}) = H.edgeSet d.1 := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x, d.2 hx⟩, hx, rfl⟩
    calc
      Set.ncard {x : S | H.Inc x.1 d.1} =
          Set.ncard ((fun x : S => (x : W)) ''
            {x : S | H.Inc x.1 d.1}) :=
        (Set.ncard_image_of_injective _ Subtype.val_injective).symm
      _ = Set.ncard (H.edgeSet d.1) := congrArg Set.ncard himage
      _ = 3 := H.edgeSet_ncard d.1
  simple := by
    intro d₁ d₂ hedge
    apply Subtype.ext
    apply H.edgeSet_injective
    ext x
    constructor
    · intro hx
      have hxS : x ∈ S := d₁.2 hx
      have := Set.ext_iff.mp hedge ⟨x, hxS⟩
      exact this.mp hx
    · intro hx
      have hxS : x ∈ S := d₂.2 hx
      have := Set.ext_iff.mp hedge ⟨x, hxS⟩
      exact this.mpr hx

@[simp]
theorem vertexRestriction_inc (x : S) (d : H.RestrictedEdge S) :
    (H.vertexRestriction S).Inc x d ↔ H.Inc x.1 d.1 :=
  Iff.rfl

/-- The canonical non-induced embedding of a vertex restriction into its host.
It is in fact induced on the retained edge indices, but only the weaker project
embedding interface is needed. -/
def vertexRestrictionEmbedding : (H.vertexRestriction S).Embedding H where
  vertex := ⟨Subtype.val, Subtype.val_injective⟩
  edge := Subtype.val
  map_edge := by
    intro d
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, d.2 hx⟩, hx, rfl⟩

/-- Delete `R` from the vertex set and retain exactly the edges avoiding `R`. -/
abbrev deleteVertices (R : Set W) :
    TripleSystem (Rᶜ : Set W) (H.RestrictedEdge (Rᶜ : Set W)) :=
  H.vertexRestriction (Rᶜ : Set W)

/-- The canonical embedding of a finite or infinite vertex deletion back into
the original host. -/
abbrev deleteVerticesEmbedding (R : Set W) :
    (H.deleteVertices R).Embedding H :=
  H.vertexRestrictionEmbedding (Rᶜ : Set W)

end Restriction

section ChromaticCardinal

variable (H : TripleSystem W D)

/-- Every edge contains another vertex distinct from any prescribed incident
vertex.  This elementary consequence of 3-uniformity is used when a deleted
vertex supplies one of the two colours witnessing properness. -/
theorem exists_other_incident (e : D) {x : W} (_hx : H.Inc x e) :
    ∃ y : W, H.Inc y e ∧ y ≠ x := by
  have hone : 1 < (H.edgeSet e).ncard := by
    rw [H.edgeSet_ncard]
    decide
  exact Set.exists_ne_of_one_lt_ncard hone x

/-- The set of cardinalities of proper colour types is nonempty. -/
private theorem coloringCardinals_nonempty :
    {k : Cardinal.{u} | ∃ C : Type u, #C = k ∧
      ∃ c : W → C, H.IsProperColoring c}.Nonempty := by
  refine ⟨#W, W, rfl, id, ?_⟩
  intro e
  have hne : (H.edgeSet e).ncard ≠ 0 := by
    rw [H.edgeSet_ncard]
    decide
  obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero hne
  obtain ⟨y, hy, hyx⟩ := H.exists_other_incident e hx
  exact ⟨x, hx, y, hy, hyx.symm⟩

/-- The `sInf` defining the chromatic cardinal is attained by an actual colour
type and proper colouring. -/
theorem exists_properColoring_mk_eq_chromaticCardinal :
    ∃ C : Type u, #C = H.chromaticCardinal ∧
      ∃ c : W → C, H.IsProperColoring c := by
  unfold chromaticCardinal
  exact csInf_mem (H.coloringCardinals_nonempty)

/-- Exact usable characterization of the chromatic cardinal: it is at most
`#C` exactly when a proper `C`-colouring exists. -/
theorem chromaticCardinal_le_mk_iff {C : Type u} :
    H.chromaticCardinal ≤ #C ↔ ∃ c : W → C, H.IsProperColoring c := by
  constructor
  · intro hle
    obtain ⟨C₀, hC₀, c₀, hc₀⟩ :=
      H.exists_properColoring_mk_eq_chromaticCardinal
    have hcard : #C₀ ≤ #C := hC₀.trans_le hle
    obtain ⟨i⟩ : Nonempty (C₀ ↪ C) := by
      exact (Cardinal.lift_mk_le'.mp (by simpa using hcard))
    exact ⟨fun x => i (c₀ x), fun e => by
      obtain ⟨x, hx, y, hy, hxy⟩ := hc₀ e
      exact ⟨x, hx, y, hy, i.injective.ne hxy⟩⟩
  · rintro ⟨c, hc⟩
    unfold chromaticCardinal
    exact csInf_le' ⟨C, rfl, c, hc⟩

/-- Extend a proper colouring from the deletion of `R` to the whole host by
giving every deleted vertex its own private colour. -/
theorem exists_properColoring_sum_deleted
    (R : Set W) {C : Type u} (c : (Rᶜ : Set W) → C)
    (hc : (H.deleteVertices R).IsProperColoring c) :
    ∃ c' : W → (C ⊕ R), H.IsProperColoring c' := by
  classical
  let c' : W → (C ⊕ R) := fun x =>
    if hx : x ∈ R then Sum.inr ⟨x, hx⟩ else Sum.inl (c ⟨x, hx⟩)
  refine ⟨c', ?_⟩
  intro e
  by_cases hhit : ∃ x : W, H.Inc x e ∧ x ∈ R
  · obtain ⟨x, hxe, hxR⟩ := hhit
    obtain ⟨y, hye, hyx⟩ := H.exists_other_incident e hxe
    refine ⟨x, hxe, y, hye, ?_⟩
    by_cases hyR : y ∈ R
    · rw [show c' x = Sum.inr ⟨x, hxR⟩ by simp [c', hxR],
          show c' y = Sum.inr ⟨y, hyR⟩ by simp [c', hyR]]
      intro heq
      exact hyx (congrArg (fun z : C ⊕ R => Sum.elim (fun _ => y) Subtype.val z) heq).symm
    · simp [c', hxR, hyR]
  · push Not at hhit
    let d : H.RestrictedEdge Rᶜ :=
      ⟨e, fun _ hx => hhit _ hx⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hc d
    refine ⟨x.1, hx, y.1, hy, ?_⟩
    have hxR : x.1 ∉ R := x.2
    have hyR : y.1 ∉ R := y.2
    rw [show c' x.1 = Sum.inl (c x) by simp [c', hxR],
        show c' y.1 = Sum.inl (c y) by simp [c', hyR]]
    exact Sum.inl_injective.ne hxy

/-- Deleting finitely many vertices from an uncountably chromatic host leaves
an uncountably chromatic restriction. -/
theorem aleph0_lt_chromaticCardinal_deleteVertices
    (R : Set W) (hR : R.Finite)
    (hH : ℵ₀ < H.chromaticCardinal) :
    ℵ₀ < (H.deleteVertices R).chromaticCardinal := by
  by_contra hnot
  have hdel : (H.deleteVertices R).chromaticCardinal ≤ ℵ₀ :=
    le_of_not_gt hnot
  obtain ⟨C, hC, c, hc⟩ :=
    (H.deleteVertices R).exists_properColoring_mk_eq_chromaticCardinal
  obtain ⟨c', hc'⟩ := H.exists_properColoring_sum_deleted R c hc
  have hHsum : H.chromaticCardinal ≤ #(C ⊕ R) :=
    (H.chromaticCardinal_le_mk_iff).2 ⟨c', hc'⟩
  have hCcount : #C ≤ ℵ₀ := hC.trans_le hdel
  let : Fintype R := hR.fintype
  have hRcount : #R ≤ ℵ₀ :=
    (Cardinal.lt_aleph0_of_finite R).le
  have hsum : #(C ⊕ R) ≤ ℵ₀ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_le_aleph0.2 ⟨hCcount, hRcount⟩
  exact hH.2 (hHsum.trans hsum)

end ChromaticCardinal

section DisjointEmbedding

variable {F : TripleSystem V E} {G : TripleSystem X A}
variable {H : TripleSystem W D}

/-- Embeddings with disjoint vertex images combine to an embedding of the
tagged disjoint union. -/
def Embedding.disjointUnionOfDisjoint
    (f : F.Embedding H) (g : G.Embedding H)
    (hdisj : ∀ x y, f.vertex x ≠ g.vertex y) :
    (F.disjointUnion G).Embedding H where
  vertex :=
    { toFun := Sum.elim f.vertex g.vertex
      inj' := by
        intro p q hpq
        cases p with
        | inl x =>
            cases q with
            | inl y => exact congrArg Sum.inl (f.vertex.injective hpq)
            | inr y => exact False.elim (hdisj x y hpq)
        | inr x =>
            cases q with
            | inl y => exact False.elim (hdisj y x hpq.symm)
            | inr y => exact congrArg Sum.inr (g.vertex.injective hpq) }
  edge := Sum.elim f.edge g.edge
  map_edge := by
    intro e
    cases e with
    | inl e =>
        rw [disjointUnion_edgeSet_inl]
        rw [Set.image_image]
        change f.vertex '' F.edgeSet e = H.edgeSet (f.edge e)
        exact f.map_edge e
    | inr d =>
        rw [disjointUnion_edgeSet_inr]
        rw [Set.image_image]
        change g.vertex '' G.edgeSet d = H.edgeSet (g.edge d)
        exact g.map_edge d

end DisjointEmbedding

section ObligatoryClosure

variable (F : TripleSystem V E) (G : TripleSystem X A)

/-- The class of finite obligatory triple systems is closed under tagged
disjoint union. -/
theorem IsObligatory.disjointUnion
    [Fintype V] [Fintype E] [Fintype X] [Fintype A]
    (hF : F.IsObligatory) (hG : G.IsObligatory) :
    (F.disjointUnion G).IsObligatory := by
  intro Y B _ H hH
  obtain ⟨f⟩ := hF Y B H hH
  let R : Set Y := Set.range f.vertex
  have hR : R.Finite := Set.finite_range f.vertex
  have hdelete : ℵ₀ < (H.deleteVertices R).chromaticCardinal :=
    H.aleph0_lt_chromaticCardinal_deleteVertices R hR hH
  obtain ⟨g₀⟩ := hG (Rᶜ : Set Y) (H.RestrictedEdge (Rᶜ : Set Y))
    (H.deleteVertices R) hdelete
  let g : G.Embedding H := g₀.trans (H.deleteVerticesEmbedding R)
  have hdisj : ∀ x y, f.vertex x ≠ g.vertex y := by
    intro x y heq
    have hy : (g.vertex y : Y) ∉ R := (g₀.vertex y).2
    exact hy ⟨x, heq⟩
  exact ⟨f.disjointUnionOfDisjoint g hdisj⟩

end ObligatoryClosure

end TripleSystem
end

/-! ### Upstream module `Erdos593/TripleSystem/TriangleHostRamseyTransport.lean` -/

/-!
# A universe-exact triangle-host Ramsey transport

This module transports the base-universe triangle host into the precise vertex
and edge universes of an arbitrary source system. It converts the conditional
`PairRamseyTriangle` interface into a linear, uncountably chromatic target and
therefore into the existing nonlinearity obstruction. It does not construct a
Ramsey witness or prove an Erdos--Rado partition relation.
-/

section

open scoped Cardinal

namespace TripleSystem
namespace TriangleHostTransport

variable {V : Type u} {E : Type v} {V' : Type u'} {E' : Type v'}

/-- Simultaneously relabel vertices and edge indices by equivalences. -/
def reindex (F : TripleSystem V E) (vertexEquiv : V ≃ V')
    (edgeEquiv : E ≃ E') : TripleSystem V' E' where
  Inc x e := F.Inc (vertexEquiv.symm x) (edgeEquiv.symm e)
  edge_ncard := by
    intro e
    let s : Set V' := {x | F.Inc (vertexEquiv.symm x) (edgeEquiv.symm e)}
    have hs : s = vertexEquiv '' F.edgeSet (edgeEquiv.symm e) := by
      ext x
      constructor
      · intro hx
        exact ⟨vertexEquiv.symm x, hx, vertexEquiv.apply_symm_apply x⟩
      · rintro ⟨y, hy, rfl⟩
        simpa [s, TripleSystem.edgeSet] using hy
    change s.ncard = 3
    rw [hs, Set.ncard_image_of_injective _ vertexEquiv.injective]
    exact F.edgeSet_ncard _
  simple := by
    intro e₁ e₂ h
    apply edgeEquiv.symm.injective
    apply F.edgeSet_injective
    ext x
    have hx := Set.ext_iff.mp h (vertexEquiv x)
    simpa [TripleSystem.edgeSet] using hx

/-- Incidence is preserved and reflected by `reindex`. -/
theorem reindex_inc_iff (F : TripleSystem V E) (vertexEquiv : V ≃ V')
    (edgeEquiv : E ≃ E') (x : V) (e : E) :
    (reindex F vertexEquiv edgeEquiv).Inc (vertexEquiv x) (edgeEquiv e) ↔
      F.Inc x e := by
  simp [reindex]

/-- The base-universe triangle host lifted into arbitrary ambient universes. -/
def exactSystem (κ : Type) [DecidableEq κ] :
    TripleSystem (ULift.{u} (TriangleHost.Pair κ))
      (ULift.{v} (TriangleHost.Triangle κ)) :=
  reindex (TriangleHost.system κ)
    (Equiv.ulift : ULift.{u} (TriangleHost.Pair κ) ≃ TriangleHost.Pair κ).symm
    (Equiv.ulift : ULift.{v} (TriangleHost.Triangle κ) ≃ TriangleHost.Triangle κ).symm

/-- The lift has exactly the original incidence relation on lifted data. -/
theorem exactSystem_inc_iff (κ : Type) [DecidableEq κ]
    (p : TriangleHost.Pair κ) (t : TriangleHost.Triangle κ) :
    (exactSystem.{u, v} κ).Inc (ULift.up p) (ULift.up t) ↔
      (TriangleHost.system κ).Inc p t := by
  rfl

/-- Linearity survives the exact universe lift. -/
theorem exactSystem_linear (κ : Type) [DecidableEq κ] :
    (exactSystem.{u, v} κ).Linear := by
  intro e f x y hef hxe hxf hye hyf
  apply ULift.ext
  apply TriangleHost.linear κ
  · intro hdown
    apply hef
    exact ULift.ext hdown
  · change (TriangleHost.system κ).Inc x.down e.down at hxe
    exact hxe
  · change (TriangleHost.system κ).Inc x.down f.down at hxf
    exact hxf
  · change (TriangleHost.system κ).Inc y.down e.down at hye
    exact hye
  · change (TriangleHost.system κ).Inc y.down f.down at hyf
    exact hyf

/-- A proper countable colouring of the lifted host would induce a natural
proper colouring of the base host. -/
theorem no_countableProperColoring_exactSystem
    (κ : Type) [DecidableEq κ]
    (hRamsey : TriangleHost.PairRamseyTriangle κ) :
    ¬ ∃ c : ULift.{u} (TriangleHost.Pair κ) → ULift.{u} ℕ,
      (exactSystem.{u, v} κ).IsProperColoring c := by
  rintro ⟨c, hc⟩
  let d : TriangleHost.Pair κ → ℕ := fun p => (c (ULift.up p)).down
  apply TriangleHost.not_isProperColoring_nat_of_pairRamseyTriangle κ hRamsey d
  intro t
  rcases hc (ULift.up t) with ⟨x, hx, y, hy, hxy⟩
  refine ⟨x.down, ?_, y.down, ?_, ?_⟩
  · change (TriangleHost.system κ).Inc x.down t at hx
    exact hx
  · change (TriangleHost.system κ).Inc y.down t at hy
    exact hy
  · intro hdown
    apply hxy
    apply ULift.ext
    simpa [d] using hdown

/-- Under the Ramsey interface, the lifted host is uncountably chromatic. -/
theorem aleph0_lt_chromaticCardinal_exactSystem
    (κ : Type) [DecidableEq κ]
    (hRamsey : TriangleHost.PairRamseyTriangle κ) :
    ℵ₀ < (exactSystem.{u, v} κ).chromaticCardinal := by
  by_contra hnot
  have hle : (exactSystem.{u, v} κ).chromaticCardinal ≤ ℵ₀ :=
    le_of_not_gt hnot
  have hle' : (exactSystem.{u, v} κ).chromaticCardinal ≤
      #(ULift.{u} ℕ) := by
    simpa using hle
  obtain ⟨c, hc⟩ :=
    ((exactSystem.{u, v} κ).chromaticCardinal_le_mk_iff
      (C := ULift.{u} ℕ)).mp hle'
  exact no_countableProperColoring_exactSystem.{u, v} κ hRamsey ⟨c, hc⟩

/-- A non-linear source fails obligatoriness whenever the base-universe
triangle-host Ramsey interface is available. -/
theorem not_isObligatory_of_not_linear_of_exactTriangleHost
    (F : TripleSystem V E) (hnotlinear : ¬ F.Linear)
    (κ : Type) [DecidableEq κ]
    (hRamsey : TriangleHost.PairRamseyTriangle κ) :
    ¬ F.IsObligatory := by
  let : DecidableEq (TriangleHost.Pair κ) := inferInstance
  let : DecidableEq (ULift.{u} (TriangleHost.Pair κ)) := inferInstance
  apply not_isObligatory_of_not_linear_of_linear_highChromatic
    (H := exactSystem.{u, v} κ)
  · exact hnotlinear
  · exact exactSystem_linear.{u, v} κ
  · exact aleph0_lt_chromaticCardinal_exactSystem.{u, v} κ hRamsey

end TriangleHostTransport
end TripleSystem
end

/-! ### Upstream module `Erdos593/TripleSystem/TriangleHostRamseyUnconditional.lean` -/

namespace TripleSystem

/-- Every non-linear triple system fails obligatoriness. -/
theorem not_isObligatory_of_not_linear
    {V : Type u} {E : Type v}
    (F : TripleSystem V E) (hnotlinear : ¬ F.Linear) :
    ¬ F.IsObligatory :=
  TriangleHostTransport.not_isObligatory_of_not_linear_of_exactTriangleHost
    F hnotlinear TriangleHost.ErdosRadoCarrier
      TriangleHost.ErdosRado.pairRamseyTriangle_erdosRadoCarrier

end TripleSystem
/-! ### Upstream module `Erdos593/Graph/NonInducedFactor.lean` -/

/-!
# Non-induced graph factors

The finite-trace reconstruction only needs a graph `J` to occur inside an
ambient graph `G` through an injective vertex map that preserves edges.  It
does *not* need the map to reflect adjacency: `G` may have additional edges
between vertices of the image.  This file makes that distinction explicit,
instead of using `J ↪g G`, whose induced-embedding condition is too strong.

Mathlib calls the same notion a `SimpleGraph.Copy`; the wrapper below keeps
the two proof obligations visible at finite-trace interfaces and provides the
standard conversion to the library API when an isomorphic image subgraph is
needed.
-/

namespace SimpleGraph

variable {X : Type u} {V : Type v} {W : Type w}
variable {J : _root_.SimpleGraph X} {G : _root_.SimpleGraph V}
variable {H : _root_.SimpleGraph W}

/-- A non-induced factor map from `J` into `G`: vertices are injected and
source edges are preserved.  No adjacency-reflection condition is imposed. -/
structure NonInducedFactor (J : _root_.SimpleGraph X) (G : _root_.SimpleGraph V) where
  /-- The injective vertex map. -/
  vertex : X ↪ V
  /-- Every source edge maps to a host edge. -/
  map_adj : ∀ {x y : X}, J.Adj x y → G.Adj (vertex x) (vertex y)

namespace NonInducedFactor

/-- Regard a non-induced factor as an adjacency-preserving graph homomorphism. -/
def toHom (f : NonInducedFactor J G) : J →g G where
  toFun := f.vertex
  map_rel' := f.map_adj

@[simp]
theorem toHom_apply (f : NonInducedFactor J G) (x : X) : f.toHom x = f.vertex x := rfl

/-- Convert to Mathlib's non-induced copy interface. -/
def toCopy (f : NonInducedFactor J G) : _root_.SimpleGraph.Copy J G where
  toHom := f.toHom
  injective' := f.vertex.injective

@[simp]
theorem toCopy_apply (f : NonInducedFactor J G) (x : X) : f.toCopy x = f.vertex x := rfl

/-- Build a non-induced factor from Mathlib's non-induced copy interface. -/
def ofCopy (f : _root_.SimpleGraph.Copy J G) : NonInducedFactor J G where
  vertex := f.toEmbedding
  map_adj := f.toHom.map_adj

@[simp]
theorem ofCopy_vertex (f : _root_.SimpleGraph.Copy J G) (x : X) :
    (ofCopy f).vertex x = f x := rfl

/-- The identity non-induced factor. -/
def refl (G : _root_.SimpleGraph V) : NonInducedFactor G G where
  vertex := Function.Embedding.refl V
  map_adj := fun hxy => hxy

@[simp]
theorem refl_vertex (G : _root_.SimpleGraph V) (x : V) : (refl G).vertex x = x := rfl

/-- Compose non-induced factor maps. -/
def trans (f : NonInducedFactor J G) (g : NonInducedFactor G H) :
    NonInducedFactor J H where
  vertex := f.vertex.trans g.vertex
  map_adj := fun hxy => g.map_adj (f.map_adj hxy)

@[simp]
theorem trans_vertex (f : NonInducedFactor J G) (g : NonInducedFactor G H) (x : X) :
    (f.trans g).vertex x = g.vertex (f.vertex x) := rfl

/-- Edge-set transport under a non-induced factor map. -/
theorem map_mem_edgeSet (f : NonInducedFactor J G) {e : Sym2 X}
    (he : e ∈ J.edgeSet) : e.map f.vertex ∈ G.edgeSet :=
  f.toHom.map_mem_edgeSet he

/-- Transport a walk along a non-induced factor map. -/
def mapWalk (f : NonInducedFactor J G) {x y : X} (w : J.Walk x y) :
    G.Walk (f.vertex x) (f.vertex y) :=
  w.map f.toHom

@[simp]
theorem mapWalk_length (f : NonInducedFactor J G) {x y : X} (w : J.Walk x y) :
    (f.mapWalk w).length = w.length := by
  exact _root_.SimpleGraph.Walk.length_map f.toHom w

/-- The (possibly non-induced) image subgraph selected by a factor map.  It
contains exactly the transported source edges; it is not the induced subgraph
of `G` on the vertex image. -/
abbrev imageSubgraph (f : NonInducedFactor J G) : G.Subgraph := f.toCopy.toSubgraph

/-- A factor map identifies its source with its selected image subgraph. -/
noncomputable def isoToImageSubgraph (f : NonInducedFactor J G) :
    J ≃g f.imageSubgraph.coe :=
  f.toCopy.isoToSubgraph

end NonInducedFactor

end SimpleGraph

/-! ### Upstream module `Erdos593/Graph/RootedTree.lean` -/

/-!
# Rooted-tree geometry

Depth and closed-star facts used by the running-intersection reconstruction of
the bridge-block quotient forest.
-/

namespace SimpleGraph

variable {V : Type u}

theorem eq_of_adj_of_dist_add_one
    {G : _root_.SimpleGraph V} (hG : G.IsTree)
    (root : V) {C D X : V}
    (hCX : G.Adj C X) (hDX : G.Adj D X)
    (hCdepth : G.dist root C + 1 = G.dist root X)
    (hDdepth : G.dist root D + 1 = G.dist root X) :
    C = D := by
  classical
  obtain ⟨pC, hpC, hpCdist⟩ := hG.connected.exists_path_of_dist root C
  obtain ⟨pD, hpD, hpDdist⟩ := hG.connected.exists_path_of_dist root D
  have hXnotC : X ∉ pC.support := by
    intro hX
    have hdist := G.dist_le (pC.takeUntil X hX)
    have htake := pC.length_takeUntil_le_length hX
    omega
  have hXnotD : X ∉ pD.support := by
    intro hX
    have hdist := G.dist_le (pD.takeUntil X hX)
    have htake := pD.length_takeUntil_le_length hX
    omega
  have hpCX : (pC.concat hCX).IsPath := hpC.concat hXnotC hCX
  have hpDX : (pD.concat hDX).IsPath := hpD.concat hXnotD hDX
  have hpaths : pC.concat hCX = pD.concat hDX := by
    exact Subtype.mk.inj ((hG.isAcyclic.subsingleton_path _ _).elim ⟨_, hpCX⟩ ⟨_, hpDX⟩)
  have hpenultimate := congrArg (fun p => p.penultimate) hpaths
  simpa using hpenultimate

/-- In a tree rooted at `root`, if two distinct vertices `C` and `D` lie in the
closed star of `X` and `D` is no deeper than `C`, then the common star points
towards the parent edge of `C`. -/
theorem closedStar_earlier_direction
    {G : _root_.SimpleGraph V} (hG : G.IsTree)
    (root C D X : V)
    (hCD : C ≠ D)
    (hC : C = X ∨ G.Adj C X)
    (hD : D = X ∨ G.Adj D X)
    (hdepth : G.dist root D ≤ G.dist root C) :
    (X = C ∧ G.Adj D C ∧ G.dist root D + 1 = G.dist root C) ∨
      (X ≠ C ∧ G.Adj C X ∧ G.dist root X + 1 = G.dist root C) := by
  rcases hC with (rfl | hCX)
  · left
    have hDC : G.Adj D C := by
      rcases hD with (rfl | hDC)
      · exact (hCD rfl).elim
      · exact hDC
    refine ⟨rfl, hDC, ?_⟩
    rcases hG.dist_eq_dist_add_one_of_adj root hDC with h | h
    · omega
    · exact h.symm
  · right
    refine ⟨hCX.ne', hCX, ?_⟩
    rcases hG.dist_eq_dist_add_one_of_adj root hCX with hCXup | hXup
    · exact hCXup.symm
    · exfalso
      have hDX : G.Adj D X := by
        rcases hD with (rfl | hDX)
        · omega
        · exact hDX
      rcases hG.dist_eq_dist_add_one_of_adj root hDX with hDup | hXupD
      · omega
      · have hDC : D = C :=
          Erdos593.SimpleGraph.eq_of_adj_of_dist_add_one
            hG root hDX hCX hXupD.symm hXup.symm
        exact hCD hDC.symm

end SimpleGraph

/-! ### Upstream module `Erdos593/Graph/BridgeFree.lean` -/

/-!
# Deleting all bridge edges

Finite graph infrastructure for the bridge-block decomposition of a Levi graph.
-/

namespace SimpleGraph

open scoped Sym2

variable {V : Type u}

/-- The finite set of actual bridge edges of a finite simple graph. -/
noncomputable def bridgeFinset (G : _root_.SimpleGraph V) [Fintype G.edgeSet] :
    Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter G.IsBridge

@[simp]
lemma mem_bridgeFinset {G : _root_.SimpleGraph V} [Fintype G.edgeSet] {e : Sym2 V} :
    e ∈ bridgeFinset G ↔ e ∈ G.edgeSet ∧ G.IsBridge e := by
  classical
  simp [bridgeFinset]

/-- The graph obtained by deleting every actual bridge edge. -/
noncomputable def bridgeFree (G : _root_.SimpleGraph V) [Fintype G.edgeSet]
    [DecidableEq V] : _root_.SimpleGraph V :=
  G.deleteEdges (bridgeFinset G : Set (Sym2 V))

noncomputable instance instDecidableRelBridgeFree (G : _root_.SimpleGraph V)
    [Fintype G.edgeSet] [DecidableEq V] [DecidableRel G.Adj] :
    DecidableRel (bridgeFree G).Adj := by
  unfold bridgeFree
  infer_instance

/-- After all actual bridges are deleted, no vertex has degree exactly one. -/
lemma bridgeFree_degree_ne_one [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (bridgeFree G).degree v ≠ 1 := by
  classical
  let B : Set (Sym2 V) := bridgeFinset G
  let H : _root_.SimpleGraph V := G.deleteEdges B
  change H.degree v ≠ 1
  intro hdeg
  obtain ⟨w, hvw, huniq⟩ :=
    (_root_.SimpleGraph.degree_eq_one_iff_existsUnique_adj (G := H) (v := v)).mp hdeg
  have hvwG : G.Adj v w ∧ s(v, w) ∉ B := by
    simpa [H] using hvw
  have hnbridge : ¬G.IsBridge s(v, w) := by
    intro hb
    have hmem : s(v, w) ∈ bridgeFinset G :=
      mem_bridgeFinset.mpr ⟨hvwG.1, hb⟩
    exact hvwG.2 (by simpa [B] using hmem)
  have hreach : (G.deleteEdges {s(v, w)}).Reachable v w := by
    rw [_root_.SimpleGraph.isBridge_iff] at hnbridge
    exact not_not.mp hnbridge
  obtain ⟨u, c, hc, hmem⟩ :=
    (_root_.SimpleGraph.adj_and_reachable_delete_edges_iff_exists_cycle
      (G := G) (v := v) (w := w)).mp ⟨hvwG.1, hreach⟩
  have havoid : ∀ e, e ∈ c.edges → e ∉ B := by
    intro e he hbe
    have hbe' : e ∈ bridgeFinset G := by simpa [B] using hbe
    exact (mem_bridgeFinset.mp hbe').2.notMem_edges_of_isCycle hc he
  let cH : H.Walk u u := c.toDeleteEdges B havoid
  have hcH : cH.IsCycle := by
    dsimp [cH]
    exact _root_.SimpleGraph.Walk.IsCycle.toDeleteEdges (G := G) B hc havoid
  have hedges : cH.edges = c.edges := by
    dsimp [cH, _root_.SimpleGraph.Walk.toDeleteEdges]
    apply _root_.SimpleGraph.Walk.edges_transfer
  have hmemH : s(v, w) ∈ cH.edges := by
    rw [hedges]
    exact hmem
  have hv : v ∈ cH.support := cH.fst_mem_support_of_mem_edges hmemH
  let r := cH.rotate v hv
  have hr : r.IsCycle := hcH.rotate hv
  have hsnd : H.Adj v r.snd := r.adj_snd hr.not_nil
  have hpen : H.Adj v r.penultimate := (r.adj_penultimate hr.not_nil).symm
  exact hr.snd_ne_penultimate ((huniq _ hsnd).trans (huniq _ hpen).symm)

/-- Deleting all actual bridges strictly lowers the degree at an endpoint of a bridge. -/
lemma bridgeFree_degree_lt_of_adj_isBridge [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] {v w : V}
    (hvw : G.Adj v w) (hb : G.IsBridge s(v, w)) :
    (bridgeFree G).degree v < G.degree v := by
  classical
  let H : _root_.SimpleGraph V := bridgeFree G
  change H.degree v < G.degree v
  have hle : H ≤ G := by
    dsimp [H, bridgeFree]
    exact G.deleteEdges_le _
  have hsub : H.neighborFinset v ⊆ G.neighborFinset v := by
    intro x hx
    rw [_root_.SimpleGraph.mem_neighborFinset] at hx ⊢
    exact hle hx
  have hwG : w ∈ G.neighborFinset v := by
    simpa using hvw
  have hwH : w ∉ H.neighborFinset v := by
    rw [_root_.SimpleGraph.mem_neighborFinset]
    simp [H, bridgeFree, hvw, hb]
  have hssub : H.neighborFinset v ⊂ G.neighborFinset v := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hsub, ?_⟩
    intro heq
    apply hwH
    rw [heq]
    exact hwG
  simpa only [_root_.SimpleGraph.card_neighborFinset_eq_degree] using
    Finset.card_lt_card hssub

/-- A degree-three vertex incident with an actual bridge has bridge-free degree zero or two. -/
theorem bridgeFree_degree_eq_zero_or_two [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (hdeg : G.degree v = 3)
    (hbridge : ∃ w, G.Adj v w ∧ G.IsBridge s(v, w)) :
    (bridgeFree G).degree v = 0 ∨ (bridgeFree G).degree v = 2 := by
  classical
  obtain ⟨w, hvw, hb⟩ := hbridge
  have hlt := bridgeFree_degree_lt_of_adj_isBridge G hvw hb
  have hne_one := bridgeFree_degree_ne_one G v
  omega

/-- A bridge is the unique graph edge joining its two bridge-free components.
This is the simplicity input for the later quotient forest. -/
theorem edge_eq_of_bridgeFree_reachable_endpoints_of_isBridge
    [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    {u v x y : V}
    (hAdj : G.Adj u v) (hBridge : G.IsBridge s(u, v))
    (hxy : G.Adj x y)
    (hux : (bridgeFree G).Reachable u x)
    (hvy : (bridgeFree G).Reachable v y) :
    s(x, y) = s(u, v) := by
  by_contra hne
  have hBridgeOriginal := hBridge
  rw [_root_.SimpleGraph.isBridge_iff] at hBridge
  apply hBridge
  have hmono : (bridgeFree G).Adj ≤
      (G.deleteEdges {s(u, v)}).Adj := by
    intro a b hab
    rw [bridgeFree, _root_.SimpleGraph.deleteEdges_adj] at hab
    rw [_root_.SimpleGraph.deleteEdges_adj]
    apply And.intro hab.1
    intro hmem
    have heq := Set.mem_singleton_iff.mp hmem
    apply hab.2
    rw [heq]
    exact mem_bridgeFinset.mpr (And.intro hAdj hBridgeOriginal)
  have hux' := hux.mono hmono
  have hvy' := hvy.mono hmono
  have hxy' : (G.deleteEdges {s(u, v)}).Adj x y := by
    rw [_root_.SimpleGraph.deleteEdges_adj]
    exact And.intro hxy (by simpa using hne)
  exact hux'.trans (hxy'.reachable.trans hvy'.symm)

end SimpleGraph

/-! ### Upstream module `Erdos593/Graph/BridgeQuotient.lean` -/

/-!
# Bridge-component quotient forest

The quotient whose vertices are the connected components after deleting all
actual bridges, and whose edges are the surviving cross-component edges of the
original graph.
-/

namespace SimpleGraph

open scoped Sym2

variable {V : Type u}

/-- Contract every connected component of `bridgeFree G` to one vertex. -/
noncomputable def bridgeQuotient (G : _root_.SimpleGraph V)
    [Fintype G.edgeSet] [DecidableEq V] :
    _root_.SimpleGraph (bridgeFree G).ConnectedComponent :=
  G.map (bridgeFree G).connectedComponentMk

theorem bridgeQuotient_adj_iff [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (C D : (bridgeFree G).ConnectedComponent) :
    (bridgeQuotient G).Adj C D ↔
      C ≠ D ∧ ∃ u v : V, G.Adj u v ∧ u ∈ C.supp ∧ v ∈ D.supp := by
  change (G.map (bridgeFree G).connectedComponentMk).Adj C D ↔ _
  rw [_root_.SimpleGraph.map_adj']
  constructor
  · rintro ⟨hCD, u, v, huv, hu, hv⟩
    exact ⟨hCD, u, v, huv,
      by simpa [_root_.SimpleGraph.ConnectedComponent.mem_supp_iff] using hu,
      by simpa [_root_.SimpleGraph.ConnectedComponent.mem_supp_iff] using hv⟩
  · rintro ⟨hCD, u, v, huv, hu, hv⟩
    exact ⟨hCD, u, v, huv,
      by simpa [_root_.SimpleGraph.ConnectedComponent.mem_supp_iff] using hu,
      by simpa [_root_.SimpleGraph.ConnectedComponent.mem_supp_iff] using hv⟩

/-- Every original edge crossing two bridge-free components is an actual bridge. -/
theorem isBridge_of_mem_bridgeFree_components [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    {C D : (bridgeFree G).ConnectedComponent} (hCD : C ≠ D)
    {u v : V} (huv : G.Adj u v) (hu : u ∈ C.supp) (hv : v ∈ D.supp) :
    G.IsBridge s(u, v) := by
  by_contra hnot
  have hfree : (bridgeFree G).Adj u v := by
    rw [bridgeFree, _root_.SimpleGraph.deleteEdges_adj]
    refine ⟨huv, ?_⟩
    intro hmem
    exact hnot (mem_bridgeFinset.mp hmem).2
  apply hCD
  have hu' : (bridgeFree G).connectedComponentMk u = C :=
    (_root_.SimpleGraph.ConnectedComponent.mem_supp_iff C u).mp hu
  have hv' : (bridgeFree G).connectedComponentMk v = D :=
    (_root_.SimpleGraph.ConnectedComponent.mem_supp_iff D v).mp hv
  exact hu'.symm.trans
    ((_root_.SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hfree).trans hv')

/-- Two original edges crossing the same ordered pair of bridge-free components
are the same unordered edge. -/
theorem bridgeQuotient_originalEdge_unique [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    {C D : (bridgeFree G).ConnectedComponent} (hCD : C ≠ D)
    {u v x y : V}
    (huv : G.Adj u v) (hu : u ∈ C.supp) (hv : v ∈ D.supp)
    (hxy : G.Adj x y) (hx : x ∈ C.supp) (hy : y ∈ D.supp) :
    s(x, y) = s(u, v) := by
  apply edge_eq_of_bridgeFree_reachable_endpoints_of_isBridge G huv
    (isBridge_of_mem_bridgeFree_components G hCD huv hu hv) hxy
  · exact C.reachable_of_mem_supp hu hx
  · exact D.reachable_of_mem_supp hv hy

/-- A walk in the quotient avoiding one quotient edge lifts to reachability in
the original graph avoiding the unique original bridge over that edge. -/
theorem reachable_delete_of_bridgeQuotient_walk [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    {C D : (bridgeFree G).ConnectedComponent} (hCD : C ≠ D)
    {u v : V} (huv : G.Adj u v) (hu : u ∈ C.supp) (hv : v ∈ D.supp)
    {A B : (bridgeFree G).ConnectedComponent}
    (p : ((bridgeQuotient G).deleteEdges {s(C, D)}).Walk A B)
    {a b : V} (ha : a ∈ A.supp) (hb : b ∈ B.supp) :
    (G.deleteEdges {s(u, v)}).Reachable a b := by
  have hBridge : G.IsBridge s(u, v) :=
    isBridge_of_mem_bridgeFree_components G hCD huv hu hv
  have hfreeMono : (bridgeFree G).Adj ≤
      (G.deleteEdges {s(u, v)}).Adj := by
    intro x y hxy
    rw [bridgeFree, _root_.SimpleGraph.deleteEdges_adj] at hxy
    rw [_root_.SimpleGraph.deleteEdges_adj]
    refine ⟨hxy.1, ?_⟩
    intro hmem
    have heq : s(x, y) = s(u, v) := Set.mem_singleton_iff.mp hmem
    apply hxy.2
    rw [heq]
    exact mem_bridgeFinset.mpr ⟨huv, hBridge⟩
  induction p generalizing a b with
  | @nil A =>
      exact (A.reachable_of_mem_supp ha hb).mono hfreeMono
  | @cons A X B hAX p ih =>
      rw [_root_.SimpleGraph.deleteEdges_adj] at hAX
      rcases hAX with ⟨hAX, hAXnot⟩
      rcases (bridgeQuotient_adj_iff G A X).mp hAX with
        ⟨hAneX, x, y, hxy, hxA, hyX⟩
      have hax : (G.deleteEdges {s(u, v)}).Reachable a x :=
        (A.reachable_of_mem_supp ha hxA).mono hfreeMono
      have hxyDel : (G.deleteEdges {s(u, v)}).Adj x y := by
        rw [_root_.SimpleGraph.deleteEdges_adj]
        refine ⟨hxy, ?_⟩
        intro hmem
        have hEdgeEq : s(x, y) = s(u, v) :=
          Set.mem_singleton_iff.mp hmem
        have hxA' : (bridgeFree G).connectedComponentMk x = A :=
          (_root_.SimpleGraph.ConnectedComponent.mem_supp_iff A x).mp hxA
        have hyX' : (bridgeFree G).connectedComponentMk y = X :=
          (_root_.SimpleGraph.ConnectedComponent.mem_supp_iff X y).mp hyX
        have huC' : (bridgeFree G).connectedComponentMk u = C :=
          (_root_.SimpleGraph.ConnectedComponent.mem_supp_iff C u).mp hu
        have hvD' : (bridgeFree G).connectedComponentMk v = D :=
          (_root_.SimpleGraph.ConnectedComponent.mem_supp_iff D v).mp hv
        have hQuotientEdgeEq : s(A, X) = s(C, D) := by
          have hmap := congrArg
            (fun e : Sym2 V => e.map
              (bridgeFree G).connectedComponentMk) hEdgeEq
          simpa [hxA', hyX', huC', hvD'] using hmap
        exact hAXnot (by simpa using hQuotientEdgeEq)
      exact hax.trans (hxyDel.reachable.trans (ih hyX hb))

/-- Contracting the connected components left after deleting all actual
bridges always produces a forest. -/
theorem bridgeQuotient_isAcyclic [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    (bridgeQuotient G).IsAcyclic := by
  rw [_root_.SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro C D hCDadj
  rcases (bridgeQuotient_adj_iff G C D).mp hCDadj with
    ⟨hCD, u, v, huv, hu, hv⟩
  have hBridge : G.IsBridge s(u, v) :=
    isBridge_of_mem_bridgeFree_components G hCD huv hu hv
  rw [_root_.SimpleGraph.isBridge_iff]
  rintro ⟨p⟩
  rw [_root_.SimpleGraph.isBridge_iff] at hBridge
  exact hBridge
    (reachable_delete_of_bridgeQuotient_walk G hCD huv hu hv p hu hv)

/-- Every bridge-free component containing a neighbour of `x` lies in the
closed star of the component containing `x` in the bridge quotient. -/
theorem eq_or_bridgeQuotient_adj_of_adj_mem_supp
    [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    {C : (bridgeFree G).ConnectedComponent} {x y : V}
    (hxy : G.Adj x y) (hy : y ∈ C.supp) :
    C = (bridgeFree G).connectedComponentMk x ∨
      (bridgeQuotient G).Adj C
        ((bridgeFree G).connectedComponentMk x) := by
  by_cases hC : C = (bridgeFree G).connectedComponentMk x
  · exact Or.inl hC
  · exact Or.inr ((bridgeQuotient_adj_iff G C
      ((bridgeFree G).connectedComponentMk x)).mpr
        ⟨hC, y, x, hxy.symm, hy,
          _root_.SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩)

end SimpleGraph
/-! ### Upstream module `Erdos593/TripleSystem/BridgeBlocks.lean` -/

/-!
# Bridge-deleted Levi components

Small glue lemmas connecting the intrinsic bridge condition on a triple system
to the generic bridge-deletion results for finite simple graphs.
-/

namespace TripleSystem

variable {V : Type u} {E : Type v} (F : TripleSystem V E)

/-- In a finite intrinsic triple system, every Levi hyperedge-node has either
zero or two incidences left after every bridge is deleted. -/
-- REVERSE_OBLIGATION R1
theorem levi_bridgeFree_edge_degree_eq_zero_or_two
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    [DecidableRel F.levi.Adj]
    (hbridge : F.BridgeAtEveryEdge) (e : E) :
    Or ((Erdos593.SimpleGraph.bridgeFree F.levi).degree (Sum.inr e) = 0)
       ((Erdos593.SimpleGraph.bridgeFree F.levi).degree (Sum.inr e) = 2) := by
  have hdeg : F.levi.degree (Sum.inr e) = 3 := by
    rw [(_root_.SimpleGraph.card_neighborFinset_eq_degree
          F.levi (Sum.inr e)).symm,
      _root_.SimpleGraph.neighborFinset_def,
      (Set.ncard_eq_toFinset_card'
        (F.levi.neighborSet (Sum.inr e))).symm]
    exact F.levi_edge_neighbor_ncard e
  let x := Exists.choose (hbridge e)
  have hx := Exists.choose_spec (hbridge e)
  change And (F.levi.Adj (Sum.inl x) (Sum.inr e))
      (F.levi.IsBridge s(Sum.inl x, Sum.inr e)) at hx
  exact Erdos593.SimpleGraph.bridgeFree_degree_eq_zero_or_two
    F.levi (Sum.inr e) hdeg
      (Exists.intro (Sum.inl x) (And.intro hx.1.symm (by
        simpa [Sym2.eq_swap] using hx.2)))

end TripleSystem

/-! ### Upstream module `Erdos593/TripleSystem/BridgeBlockContraction.lean` -/

/-!
# Contracting bridge-free Levi components

Component-local infrastructure for the reverse structural direction.  A
degree-two hyperedge-node in a component of the bridge-free Levi graph is
contracted to an ordinary edge between its two point-neighbours.
-/

section

open scoped Sym2

namespace TripleSystem

variable {V : Type u} {E : Type v} (F : TripleSystem V E)

namespace BridgeBlock

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  [DecidableRel F.levi.Adj]

/-- A connected component after all Levi bridges have been deleted. -/
abbrev Component :=
  (Erdos593.SimpleGraph.bridgeFree F.levi).ConnectedComponent

/-- Every bridge-free Levi component containing an edge incident with `x`
lies in the closed star of the component containing the point-node `x` in the
bridge quotient.  This is the hypergraph-facing running-intersection kernel. -/
theorem component_eq_or_leviBridgeQuotient_adj_of_inc
    {C : Component F} {x : V} {e : E}
    (heC : Sum.inr e ∈ C.supp) (hxe : F.Inc x e) :
    C = (Erdos593.SimpleGraph.bridgeFree F.levi).connectedComponentMk
          (Sum.inl x) ∨
      (Erdos593.SimpleGraph.bridgeQuotient F.levi).Adj C
        ((Erdos593.SimpleGraph.bridgeFree F.levi).connectedComponentMk
          (Sum.inl x)) := by
  exact Erdos593.SimpleGraph.eq_or_bridgeQuotient_adj_of_adj_mem_supp
    F.levi (F.levi_adj_point_edge.mpr hxe) heC

/-- The point-nodes lying in a bridge-free Levi component. -/
abbrev Point (C : Component F) :=
  {x : V // Sum.inl x ∈ C.supp}

/-- Hyperedge-nodes in `C` that genuinely contract to ordinary edges. -/
abbrev ContractibleEdge (C : Component F) :=
  {e : E //
    Sum.inr e ∈ C.supp ∧
      (Erdos593.SimpleGraph.bridgeFree F.levi).degree (Sum.inr e) = 2}

/-- `C` contains a nonbridge incidence (equivalently, an edge of the
bridge-free Levi graph). -/
def HasIncidence (C : Component F) : Prop :=
  ∃ x : V, ∃ e : E,
    Sum.inl x ∈ C.supp ∧ Sum.inr e ∈ C.supp ∧
      (Erdos593.SimpleGraph.bridgeFree F.levi).Adj (Sum.inl x) (Sum.inr e)

/-- Contract every bridge-free degree-two hyperedge-node of `C` to an
ordinary edge between its two point-neighbours. -/
def contractedGraph (C : Component F) : _root_.SimpleGraph (Point F C) where
  Adj x y := x ≠ y ∧ ∃ e : ContractibleEdge F C,
    (Erdos593.SimpleGraph.bridgeFree F.levi).Adj
        (Sum.inl x.1) (Sum.inr e.1) ∧
      (Erdos593.SimpleGraph.bridgeFree F.levi).Adj
        (Sum.inl y.1) (Sum.inr e.1)
  symm := ⟨by
    rintro x y ⟨hxy, e, hxe, hye⟩
    exact ⟨hxy.symm, e, hye, hxe⟩⟩
  loopless := ⟨by
    intro x h
    exact h.1 rfl⟩

@[simp]
theorem contractedGraph_adj (C : Component F) (x y : Point F C) :
    (contractedGraph F C).Adj x y ↔
      x ≠ y ∧ ∃ e : ContractibleEdge F C,
        (Erdos593.SimpleGraph.bridgeFree F.levi).Adj
            (Sum.inl x.1) (Sum.inr e.1) ∧
          (Erdos593.SimpleGraph.bridgeFree F.levi).Adj
            (Sum.inl y.1) (Sum.inr e.1) :=
  Iff.rfl

/-- In a component containing a nonbridge incidence, every hyperedge-node
has bridge-free degree two. -/
theorem edge_degree_eq_two_of_hasIncidence
    (hbridge : F.BridgeAtEveryEdge)
    {C : Component F} (hC : HasIncidence F C)
    {e : E} (heC : Sum.inr e ∈ C.supp) :
    (Erdos593.SimpleGraph.bridgeFree F.levi).degree (Sum.inr e) = 2 := by
  rcases F.levi_bridgeFree_edge_degree_eq_zero_or_two hbridge e with hzero | htwo
  · rcases hC with ⟨x, f, hxC, hfC, hxf⟩
    have hre : (Erdos593.SimpleGraph.bridgeFree F.levi).Reachable
        (Sum.inr e) (Sum.inl x) :=
      C.reachable_of_mem_supp heC hxC
    have hpos : 0 < (Erdos593.SimpleGraph.bridgeFree F.levi).degree (Sum.inr e) :=
      hre.degree_pos_left (by simp)
    omega
  · exact htwo

/-- Distinct degree-two hyperedge-nodes in one block cannot contract to the
same ordinary edge in a linear triple system. -/
theorem contractibleEdge_unique
    (hlinear : F.Linear)
    {C : Component F} {x y : Point F C}
    (hxy : x ≠ y)
    {e f : ContractibleEdge F C}
    (hxe : (Erdos593.SimpleGraph.bridgeFree F.levi).Adj
      (Sum.inl x.1) (Sum.inr e.1))
    (hye : (Erdos593.SimpleGraph.bridgeFree F.levi).Adj
      (Sum.inl y.1) (Sum.inr e.1))
    (hxf : (Erdos593.SimpleGraph.bridgeFree F.levi).Adj
      (Sum.inl x.1) (Sum.inr f.1))
    (hyf : (Erdos593.SimpleGraph.bridgeFree F.levi).Adj
      (Sum.inl y.1) (Sum.inr f.1)) :
    e = f := by
  have hle : Erdos593.SimpleGraph.bridgeFree F.levi ≤ F.levi := by
    dsimp only [Erdos593.SimpleGraph.bridgeFree]
    exact F.levi.deleteEdges_le _
  apply Subtype.ext
  by_contra hef
  apply hxy
  apply Subtype.ext
  apply hlinear hef
  · apply F.levi_adj_point_edge.mp
    exact hle hxe
  · apply F.levi_adj_point_edge.mp
    exact hle hxf
  · apply F.levi_adj_point_edge.mp
    exact hle hye
  · apply F.levi_adj_point_edge.mp
    exact hle hyf

/-- Adjacency in the contracted graph has a unique hyperedge witness under
linearity. -/
theorem contractedGraph_existsUnique_edge
    (hlinear : F.Linear)
    {C : Component F} {x y : Point F C}
    (hxy : (contractedGraph F C).Adj x y) :
    ∃! e : ContractibleEdge F C,
      (Erdos593.SimpleGraph.bridgeFree F.levi).Adj
          (Sum.inl x.1) (Sum.inr e.1) ∧
        (Erdos593.SimpleGraph.bridgeFree F.levi).Adj
          (Sum.inl y.1) (Sum.inr e.1) := by
  rcases (contractedGraph_adj F C x y).mp hxy with ⟨hne, e, he⟩
  refine ⟨e, he, ?_⟩
  intro f hf
  exact (contractibleEdge_unique F hlinear hne (e := e) (f := f)
    he.1 he.2 hf.1 hf.2).symm

end BridgeBlock

end TripleSystem

end

/-! ### Upstream module `Erdos593/Graph/Parity.lean` -/

/-!
# Cycle parity and bipartiteness

Mathlib characterizes two-colourability by evenness of every closed walk.  The
finite structural proof naturally produces information about simple cycles, so
we isolate the standard reduction from closed walks to simple cycles here.
-/

namespace SimpleGraph

variable {V : Type u}

/-- A simple graph is two-colourable exactly when every simple cycle has even
length. -/
-- ARISTOTLE_TARGET G5
theorem two_colorable_iff_every_cycle_even (G : _root_.SimpleGraph V) :
    G.Colorable 2 ↔
      ∀ ⦃v : V⦄ (c : G.Walk v v), c.IsCycle → Even c.length := by
  rw [_root_.SimpleGraph.two_colorable_iff_forall_loop_even]
  constructor
  · intro h v c _
    exact h v c
  · intro h v w
    induction hn : w.length using Nat.strongRec generalizing v with
    | ind n ih =>
      by_cases hc : w.IsCycle
      · simpa only [hn] using h w hc
      by_cases hs : 3 ≤ w.length
      · have hnp : ¬ w.tail.IsPath := by
          intro hp
          exact hc
            (_root_.SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
              ⟨hp, hs⟩)
        cases w with
        | nil => simp at hs
        | @cons _ x _ hadj p =>
          have hnp' : ¬ p.IsPath := by
            simpa using hnp
          rw [_root_.SimpleGraph.Walk.isPath_iff_isSubwalk_imp_nil] at hnp'
          push Not at hnp'
          obtain ⟨z, q, hqsub, hqnil⟩ := hnp'
          obtain ⟨r₁, r₂, hp⟩ := hqsub
          let r : G.Walk v v := (r₁.append r₂).cons hadj
          have hlen :
              (_root_.SimpleGraph.Walk.cons hadj p).length =
                q.length + r.length := by
            simp [r, hp, _root_.SimpleGraph.Walk.length_append]
            omega
          have hq_lt :
              q.length < (_root_.SimpleGraph.Walk.cons hadj p).length := by
            simp only [_root_.SimpleGraph.Walk.length_cons]
            simp [hp, _root_.SimpleGraph.Walk.length_append]
            omega
          have hr_lt :
              r.length < (_root_.SimpleGraph.Walk.cons hadj p).length := by
            have hqpos : 0 < q.length :=
              Nat.pos_of_ne_zero
                (fun hzero =>
                  hqnil
                    (_root_.SimpleGraph.Walk.length_eq_zero_iff.mp hzero))
            omega
          have hqeven : Even q.length :=
            ih q.length (by simpa only [hn] using hq_lt) z q rfl
          have hreven : Even r.length :=
            ih r.length (by simpa only [hn] using hr_lt) v r rfl
          rw [← hn, hlen]
          exact hqeven.add hreven
      · have hne1 : w.length ≠ 1 := by
          intro hw
          exact G.loopless.irrefl v (w.adj_of_length_eq_one hw)
        have hnsmall : n = 0 ∨ n = 2 := by omega
        rcases hnsmall with rfl | rfl <;> simp

end SimpleGraph

/-! ### Upstream module `Erdos593/TripleSystem/BridgeBlockCycleLift.lean` -/

/-!
# Lifting cycles from contracted bridge-free blocks

An edge of a contracted bridge-free Levi component remembers its unique
degree-two hyperedge-node.  Replacing each contracted edge by the associated
point-hyperedge-point segment lifts walks, paths, and cycles back to the Levi
graph.  The resulting length-doubling statement transfers even-Berge-cycle
parity to ordinary cycle parity in the contracted graph.
-/

section

open scoped Sym2

namespace TripleSystem
namespace BridgeBlock

noncomputable section

variable {V : Type u} {E : Type v} (F : TripleSystem V E)
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  [DecidableRel F.levi.Adj]

noncomputable abbrev B := Erdos593.SimpleGraph.bridgeFree F.levi

/-- Canonical hyperedge witness for an edge of the contracted graph. -/
noncomputable def edgeWitness (hlinear : F.Linear) {C : Component F}
    {x y : Point F C} (hxy : (contractedGraph F C).Adj x y) :
    ContractibleEdge F C :=
  Exists.choose (contractedGraph_existsUnique_edge F hlinear hxy)

theorem edgeWitness_spec (hlinear : F.Linear) {C : Component F}
    {x y : Point F C} (hxy : (contractedGraph F C).Adj x y) :
    (B F).Adj (Sum.inl x.1) (Sum.inr (edgeWitness F hlinear hxy).1) ∧
      (B F).Adj (Sum.inl y.1) (Sum.inr (edgeWitness F hlinear hxy).1) :=
  Exists.choose_spec (contractedGraph_existsUnique_edge F hlinear hxy) |>.1

/-- Expand every contracted edge to its two-edge point-hyperedge-point segment. -/
noncomputable def liftWalk (hlinear : F.Linear) {C : Component F} {x y : Point F C} :
    (contractedGraph F C).Walk x y →
      (B F).Walk (Sum.inl x.1) (Sum.inl y.1)
  | .nil => .nil
  | .cons hxy p =>
      .cons (edgeWitness_spec F hlinear hxy).1
        (.cons (edgeWitness_spec F hlinear hxy).2.symm (liftWalk hlinear p))

theorem liftWalk_length (hlinear : F.Linear) {C : Component F}
    {x y : Point F C} (p : (contractedGraph F C).Walk x y) :
    (liftWalk F hlinear p).length = 2 * p.length := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [liftWalk, ih, Nat.mul_add]

/-- Point-nodes in a lift are exactly the lifted contracted-walk vertices. -/
theorem point_mem_liftWalk_support_iff (hlinear : F.Linear)
    {C : Component F} {x y : Point F C}
    (p : (contractedGraph F C).Walk x y) (z : Point F C) :
    Sum.inl z.1 ∈ (liftWalk F hlinear p).support ↔ z ∈ p.support := by
  induction p with
  | nil => simp [liftWalk, Subtype.ext_iff]
  | cons h p ih => simp [liftWalk, ih, Subtype.ext_iff]

/-- Equality of chosen hyperedge witnesses forces equality of the underlying
contracted (undirected) edges.  The degree-two field of `ContractibleEdge` is
the essential input. -/
theorem contracted_edge_eq_of_edgeWitness_eq (hlinear : F.Linear)
    {C : Component F} {x y a b : Point F C}
    (hxy : (contractedGraph F C).Adj x y)
    (hab : (contractedGraph F C).Adj a b)
    (hw : edgeWitness F hlinear hxy = edgeWitness F hlinear hab) :
    s(x, y) = s(a, b) := by
  have hxySpec := edgeWitness_spec F hlinear hxy
  have haAdj :
      (B F).Adj (Sum.inl a.1)
        (Sum.inr (edgeWitness F hlinear hxy).1) := by
    rw [hw]
    exact (edgeWitness_spec F hlinear hab).1
  have hbAdj :
      (B F).Adj (Sum.inl b.1)
        (Sum.inr (edgeWitness F hlinear hxy).1) := by
    rw [hw]
    exact (edgeWitness_spec F hlinear hab).2
  have hxyNe : x ≠ y := ((contractedGraph_adj F C x y).mp hxy).1
  have hxyNodesNe : (Sum.inl x.1 : V ⊕ E) ≠ Sum.inl y.1 := by
    intro h
    apply hxyNe
    exact Subtype.ext (Sum.inl.inj h)
  have hpairSubset :
      ({Sum.inl x.1, Sum.inl y.1} : Finset (V ⊕ E)) ⊆
        (B F).neighborFinset
          (Sum.inr (edgeWitness F hlinear hxy).1) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ((B F).mem_neighborFinset _ _).2 hxySpec.1.symm
    · exact ((B F).mem_neighborFinset _ _).2 hxySpec.2.symm
  have hneighborCard :
      ((B F).neighborFinset
          (Sum.inr (edgeWitness F hlinear hxy).1)).card = 2 := by
    rw [_root_.SimpleGraph.card_neighborFinset_eq_degree]
    exact (edgeWitness F hlinear hxy).property.2
  have hpairCard :
      ({Sum.inl x.1, Sum.inl y.1} : Finset (V ⊕ E)).card = 2 := by
    simp [hxyNodesNe]
  have hpairEq :
      ({Sum.inl x.1, Sum.inl y.1} : Finset (V ⊕ E)) =
        (B F).neighborFinset
          (Sum.inr (edgeWitness F hlinear hxy).1) := by
    apply Finset.eq_of_subset_of_card_le hpairSubset
    omega
  have haMem :
      (Sum.inl a.1 : V ⊕ E) ∈
        ({Sum.inl x.1, Sum.inl y.1} : Finset (V ⊕ E)) := by
    rw [hpairEq]
    exact ((B F).mem_neighborFinset _ _).2 haAdj.symm
  have hbMem :
      (Sum.inl b.1 : V ⊕ E) ∈
        ({Sum.inl x.1, Sum.inl y.1} : Finset (V ⊕ E)) := by
    rw [hpairEq]
    exact ((B F).mem_neighborFinset _ _).2 hbAdj.symm
  have haCases : a = x ∨ a = y := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
      Subtype.ext_iff] using haMem
  have hbCases : b = x ∨ b = y := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
      Subtype.ext_iff] using hbMem
  have habNe : a ≠ b := ((contractedGraph_adj F C a b).mp hab).1
  rcases haCases with ha | ha <;> rcases hbCases with hb | hb
  · exact (habNe (ha.trans hb.symm)).elim
  · simp [ha, hb]
  · simp [ha, hb]
  · exact (habNe (ha.trans hb.symm)).elim

/-- A contracted edge witness does not occur later in a lifted walk if the
underlying contracted edge does not occur later. -/
theorem edgeWitness_not_mem_liftWalk_support (hlinear : F.Linear)
    {C : Component F} {x y z : Point F C}
    (hxy : (contractedGraph F C).Adj x y)
    (p : (contractedGraph F C).Walk y z)
    (hnot : s(x, y) ∉ p.edges) :
    Sum.inr (edgeWitness F hlinear hxy).1 ∉
      (liftWalk F hlinear p).support := by
  have aux : ∀ {u v : Point F C}
      (q : (contractedGraph F C).Walk u v),
      s(x, y) ∉ q.edges →
        Sum.inr (edgeWitness F hlinear hxy).1 ∉
          (liftWalk F hlinear q).support := by
    intro u v q
    induction q with
    | nil => simp [liftWalk]
    | @cons u w v huw q ih =>
        intro hqnot
        have hqnot' : s(x, y) ≠ s(u, w) ∧ s(x, y) ∉ q.edges := by
          simpa using hqnot
        have hwitness :
            edgeWitness F hlinear hxy ≠ edgeWitness F hlinear huw := by
          intro hw
          exact hqnot'.1
            (contracted_edge_eq_of_edgeWitness_eq F hlinear hxy huw hw)
        have hwitnessVal :
            (edgeWitness F hlinear hxy).1 ≠
              (edgeWitness F hlinear huw).1 := by
          intro hw
          exact hwitness (Subtype.ext hw)
        have htail := ih hqnot'.2
        simpa [liftWalk, hwitnessVal] using htail
  exact aux p hnot

/-- Subdivision preserves simple paths. -/
theorem liftWalk_isPath (hlinear : F.Linear) {C : Component F}
    {x y : Point F C} (p : (contractedGraph F C).Walk x y)
    (hp : p.IsPath) :
    (liftWalk F hlinear p).IsPath := by
  induction p with
  | nil => exact _root_.SimpleGraph.Walk.IsPath.nil
  | @cons x y z hxy p ih =>
      have htrail :=
        (_root_.SimpleGraph.Walk.isTrail_cons hxy p).mp hp.isTrail
      rcases (_root_.SimpleGraph.Walk.cons_isPath_iff hxy p).mp hp with
        ⟨hpTail, hxnot⟩
      have htail :
          (_root_.SimpleGraph.Walk.cons
            (edgeWitness_spec F hlinear hxy).2.symm
            (liftWalk F hlinear p)).IsPath :=
        (ih hpTail).cons
          (edgeWitness_not_mem_liftWalk_support F hlinear hxy p htrail.2)
      apply htail.cons
      simp [point_mem_liftWalk_support_iff F hlinear p x, hxnot]

/-- Core proof obligation: subdivision preserves a simple contracted cycle. -/
theorem liftWalk_isCycle (hlinear : F.Linear) {C : Component F}
    {x : Point F C} (c : (contractedGraph F C).Walk x x)
    (hc : c.IsCycle) :
    (liftWalk F hlinear c).IsCycle := by
  cases c with
  | nil => exact (_root_.SimpleGraph.Walk.not_isCycle_nil hc).elim
  | @cons _ y _ hxy p =>
      rcases (_root_.SimpleGraph.Walk.cons_isCycle_iff p hxy).mp hc with
        ⟨hp, hedge⟩
      have htail :
          (_root_.SimpleGraph.Walk.cons
            (edgeWitness_spec F hlinear hxy).2.symm
            (liftWalk F hlinear p)).IsPath :=
        (liftWalk_isPath F hlinear p hp).cons
          (edgeWitness_not_mem_liftWalk_support F hlinear hxy p hedge)
      apply (_root_.SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length).2
      constructor
      · simpa [liftWalk] using htail
      · rw [liftWalk_length]
        have := hc.three_le_length
        omega

/-- Public lift theorem, phrased in the full Levi graph. -/
theorem exists_levi_cycle_of_contractedGraph_cycle
    (hlinear : F.Linear) {C : Component F} {x : Point F C}
    (c : (contractedGraph F C).Walk x x) (hc : c.IsCycle) :
    ∃ d : F.levi.Walk (Sum.inl x.1) (Sum.inl x.1),
      d.IsCycle ∧ d.length = 2 * c.length := by
  let hle : B F ≤ F.levi := by
    dsimp only [B, Erdos593.SimpleGraph.bridgeFree]
    exact F.levi.deleteEdges_le _
  let d := (liftWalk F hlinear c).mapLe hle
  refine ⟨d, ?_, ?_⟩
  · exact (liftWalk_isCycle F hlinear c hc).mapLe hle
  · exact (_root_.SimpleGraph.Walk.length_map
      (_root_.SimpleGraph.Hom.ofLE hle) (liftWalk F hlinear c)).trans
        (liftWalk_length F hlinear c)

/-- Exact parity transfer needed for two-colourability. -/
theorem contractedGraph_every_cycle_even
    (hlinear : F.Linear) (hberge : F.EvenBergeCycles)
    (C : Component F) {x : Point F C}
    (c : (contractedGraph F C).Walk x x) (hc : c.IsCycle) :
    Even c.length := by
  obtain ⟨d, hdcycle, hdlen⟩ :=
    exists_levi_cycle_of_contractedGraph_cycle F hlinear c hc
  obtain ⟨k, hk⟩ := hberge d hdcycle
  use k
  omega

/-- Non-circular endpoint: the contracted graph is two-colourable. -/
theorem contractedGraph_colorable_two
    (hlinear : F.Linear) (hberge : F.EvenBergeCycles)
    (C : Component F) :
    (contractedGraph F C).Colorable 2 := by
  apply (Erdos593.SimpleGraph.two_colorable_iff_every_cycle_even
    (contractedGraph F C)).2
  intro x c hc
  exact contractedGraph_every_cycle_even F hlinear hberge C c hc

end
end BridgeBlock
end TripleSystem
end

/-! ### Upstream module `Erdos593/TripleSystem/BridgeBlockExpansion.lean` -/

/-!
# Reconstructing expansion data inside bridge-free Levi blocks

The bridge-free incidences at a hyperedge-node form the two core incidences of
an expansion edge.  The unique deleted incidence supplies its private point.
-/

section

open scoped Sym2

namespace TripleSystem
namespace BridgeBlock

noncomputable section

variable {V : Type u} {E : Type v} (F : TripleSystem V E)
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  [DecidableRel F.levi.Adj]

noncomputable abbrev expansionCore :=
  Erdos593.SimpleGraph.bridgeFree F.levi

/-- Hyperedge-nodes lying in a bridge-free Levi component. -/
abbrev Hyperedge (C : Component F) :=
  {e : E // Sum.inr e ∈ C.supp}

/-- A degree-two hyperedge-node has exactly one original incidence deleted by
the bridge-free reduction. -/
theorem contractibleEdge_existsUnique_privatePoint
    {C : Component F} (e : ContractibleEdge F C) :
    ∃! x : V,
      F.Inc x e.1 ∧ ¬(expansionCore F).Adj (Sum.inl x) (Sum.inr e.1) := by
  classical
  let T := F.levi.neighborFinset (Sum.inr e.1)
  let S := (expansionCore F).neighborFinset (Sum.inr e.1)
  have hle : expansionCore F ≤ F.levi := by
    dsimp only [expansionCore, Erdos593.SimpleGraph.bridgeFree]
    exact F.levi.deleteEdges_le _
  have hsub : S ⊆ T := by
    intro z hz
    rw [_root_.SimpleGraph.mem_neighborFinset] at hz ⊢
    exact hle hz
  have hdeg : F.levi.degree (Sum.inr e.1) = 3 := by
    rw [(_root_.SimpleGraph.card_neighborFinset_eq_degree
          F.levi (Sum.inr e.1)).symm,
      _root_.SimpleGraph.neighborFinset_def,
      (Set.ncard_eq_toFinset_card'
        (F.levi.neighborSet (Sum.inr e.1))).symm]
    exact F.levi_edge_neighbor_ncard e.1
  have hTcard : T.card = 3 := by
    dsimp only [T]
    rw [_root_.SimpleGraph.card_neighborFinset_eq_degree, hdeg]
  have hScard : S.card = 2 := by
    dsimp only [S]
    rw [_root_.SimpleGraph.card_neighborFinset_eq_degree]
    exact e.2.2
  have hdiff : (T \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, hTcard, hScard]
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hdiff
  have hzmem : z ∈ T \ S := by
    rw [hz]
    simp
  rcases Finset.mem_sdiff.mp hzmem with ⟨hzT, hzS⟩
  cases z with
  | inl x =>
      have hxFull : F.levi.Adj (Sum.inr e.1) (Sum.inl x) := by
        exact (F.levi.mem_neighborFinset _ _).mp hzT
      have hxNot : ¬(expansionCore F).Adj (Sum.inl x) (Sum.inr e.1) := by
        intro hx
        apply hzS
        exact ((expansionCore F).mem_neighborFinset _ _).mpr hx.symm
      refine ⟨x, ⟨F.levi_adj_edge_point.mp hxFull, hxNot⟩, ?_⟩
      intro y hy
      have hyT : (Sum.inl y : V ⊕ E) ∈ T := by
        exact (F.levi.mem_neighborFinset _ _).mpr
          (F.levi_adj_point_edge.mpr hy.1).symm
      have hyS : (Sum.inl y : V ⊕ E) ∉ S := by
        intro hymem
        apply hy.2
        exact (((expansionCore F).mem_neighborFinset _ _).mp hymem).symm
      have hymem : (Sum.inl y : V ⊕ E) ∈ T \ S :=
        Finset.mem_sdiff.mpr ⟨hyT, hyS⟩
      rw [hz] at hymem
      simpa using hymem
  | inr f =>
      have hef : F.levi.Adj (Sum.inr e.1) (Sum.inr f) :=
        (F.levi.mem_neighborFinset _ _).mp hzT
      exact (F.not_levi_adj_edge_edge hef).elim

/-- The unique point on `e` whose incidence is deleted with the Levi bridges. -/
noncomputable def privatePoint {C : Component F}
    (e : ContractibleEdge F C) : V :=
  Exists.choose (contractibleEdge_existsUnique_privatePoint F e)

theorem privatePoint_spec {C : Component F}
    (e : ContractibleEdge F C) :
    F.Inc (privatePoint F e) e.1 ∧
      ¬(expansionCore F).Adj
        (Sum.inl (privatePoint F e)) (Sum.inr e.1) :=
  (Exists.choose_spec (contractibleEdge_existsUnique_privatePoint F e)).1

/-- The deleted private incidence is an actual Levi bridge. -/
theorem privatePoint_isBridge {C : Component F}
    (e : ContractibleEdge F C) :
    F.levi.IsBridge
      s(Sum.inl (privatePoint F e), Sum.inr e.1) := by
  have hspec := privatePoint_spec F e
  have hadj : F.levi.Adj
      (Sum.inl (privatePoint F e)) (Sum.inr e.1) :=
    F.levi_adj_point_edge.mpr hspec.1
  have hmem :
      s(Sum.inl (privatePoint F e), Sum.inr e.1) ∈
        Erdos593.SimpleGraph.bridgeFinset F.levi := by
    by_contra hnot
    apply hspec.2
    change (Erdos593.SimpleGraph.bridgeFree F.levi).Adj
      (Sum.inl (privatePoint F e)) (Sum.inr e.1)
    dsimp only [Erdos593.SimpleGraph.bridgeFree]
    rw [_root_.SimpleGraph.deleteEdges_adj]
    exact ⟨hadj, hnot⟩
  exact (Erdos593.SimpleGraph.mem_bridgeFinset.mp hmem).2

/-- A private point lies outside the bridge-free component containing its
hyperedge-node. -/
theorem privatePoint_not_mem_component {C : Component F}
    (e : ContractibleEdge F C) :
    Sum.inl (privatePoint F e) ∉ C.supp := by
  intro hpC
  have hreach : (expansionCore F).Reachable
      (Sum.inl (privatePoint F e)) (Sum.inr e.1) :=
    C.reachable_of_mem_supp hpC e.2.1
  have hadj : F.levi.Adj
      (Sum.inl (privatePoint F e)) (Sum.inr e.1) :=
    F.levi_adj_point_edge.mpr (privatePoint_spec F e).1
  have hbridge := privatePoint_isBridge F e
  have hmono : (expansionCore F).Adj ≤
      (F.levi.deleteEdges
        {s(Sum.inl (privatePoint F e), Sum.inr e.1)}).Adj := by
    intro a b hab
    change (Erdos593.SimpleGraph.bridgeFree F.levi).Adj a b at hab
    dsimp only [Erdos593.SimpleGraph.bridgeFree] at hab
    rw [_root_.SimpleGraph.deleteEdges_adj] at hab
    rw [_root_.SimpleGraph.deleteEdges_adj]
    refine ⟨hab.1, ?_⟩
    intro heq
    apply hab.2
    have heq' : s(a, b) =
        s(Sum.inl (privatePoint F e), Sum.inr e.1) := by
      simpa using heq
    rw [heq']
    exact Erdos593.SimpleGraph.mem_bridgeFinset.mpr ⟨hadj, hbridge⟩
  rw [_root_.SimpleGraph.isBridge_iff] at hbridge
  exact hbridge (hreach.mono hmono)

/-- Different hyperedges in one bridge-free component have different private
points. -/
theorem privatePoint_injective (C : Component F) :
    Function.Injective (fun e : ContractibleEdge F C => privatePoint F e) := by
  intro e f hef
  change privatePoint F e = privatePoint F f at hef
  have heAdj : F.levi.Adj
      (Sum.inl (privatePoint F e)) (Sum.inr e.1) :=
    F.levi_adj_point_edge.mpr (privatePoint_spec F e).1
  have hfAdj : F.levi.Adj
      (Sum.inl (privatePoint F e)) (Sum.inr f.1) := by
    rw [hef]
    exact F.levi_adj_point_edge.mpr (privatePoint_spec F f).1
  have hreach : (expansionCore F).Reachable
      (Sum.inr e.1) (Sum.inr f.1) :=
    C.reachable_of_mem_supp e.2.1 f.2.1
  have hedge :=
    Erdos593.SimpleGraph.edge_eq_of_bridgeFree_reachable_endpoints_of_isBridge
      F.levi heAdj (privatePoint_isBridge F e) hfAdj
        (_root_.SimpleGraph.Reachable.refl _) hreach
  have hmem : (Sum.inr e.1 : V ⊕ E) ∈
      s(Sum.inl (privatePoint F e), Sum.inr f.1) := by
    rw [hedge]
    simp
  apply Subtype.ext
  simpa using hmem

/-- Incidence on a contractible edge is exactly a surviving core incidence or
the edge's private point. -/
theorem inc_iff_bridgeFree_or_privatePoint {C : Component F}
    (e : ContractibleEdge F C) (z : V) :
    F.Inc z e.1 ↔
      (expansionCore F).Adj (Sum.inl z) (Sum.inr e.1) ∨
        z = privatePoint F e := by
  constructor
  · intro hinc
    by_cases hsurvives :
        (expansionCore F).Adj (Sum.inl z) (Sum.inr e.1)
    · exact Or.inl hsurvives
    · exact Or.inr
        ((Exists.choose_spec
          (contractibleEdge_existsUnique_privatePoint F e)).2 z
            ⟨hinc, hsurvives⟩)
  · rintro (hsurvives | rfl)
    · have hle : expansionCore F ≤ F.levi := by
        dsimp only [expansionCore, Erdos593.SimpleGraph.bridgeFree]
        exact F.levi.deleteEdges_le _
      exact F.levi_adj_point_edge.mp (hle hsurvives)
    · exact (privatePoint_spec F e).1

/-- In an active component, every hyperedge-node is contractible. -/
def contractibleEdgeOfHyperedge
    (hbridge : F.BridgeAtEveryEdge) {C : Component F}
    (hC : HasIncidence F C) (e : Hyperedge F C) : ContractibleEdge F C :=
  ⟨e.1, e.2, edge_degree_eq_two_of_hasIncidence F hbridge hC e.2⟩

/-- Exact expansion data determined by an active bridge-free component: the
private-point assignment is injective, its image is disjoint from the core
component, and every component hyperedge consists precisely of its two
surviving core incidences together with its private point. -/
theorem activeComponent_privateVertexExpansionData
    (hbridge : F.BridgeAtEveryEdge) {C : Component F}
    (hC : HasIncidence F C) :
    ∃ p : Hyperedge F C → V,
      Function.Injective p ∧
      (∀ e, Sum.inl (p e) ∉ C.supp) ∧
      ∀ (e : Hyperedge F C) (z : V),
        F.Inc z e.1 ↔
          (expansionCore F).Adj (Sum.inl z) (Sum.inr e.1) ∨ z = p e := by
  let q : Hyperedge F C → ContractibleEdge F C :=
    fun e => contractibleEdgeOfHyperedge F hbridge hC e
  let p : Hyperedge F C → V := fun e => privatePoint F (q e)
  refine ⟨p, ?_, ?_, ?_⟩
  · intro e f hef
    change privatePoint F (q e) = privatePoint F (q f) at hef
    have hq : q e = q f := privatePoint_injective F C hef
    apply Subtype.ext
    change e.1 = f.1
    simpa [q, contractibleEdgeOfHyperedge] using congrArg Subtype.val hq
  · intro e
    exact privatePoint_not_mem_component F (q e)
  · intro e z
    exact inc_iff_bridgeFree_or_privatePoint F (q e) z

end
end BridgeBlock
end TripleSystem
end

/-! ### Upstream module `Erdos593/TripleSystem/Expansion.lean` -/

/-!
# Private-vertex expansions

The private-vertex expansion of a simple graph `G` has one core point for each
vertex of `G`, one private point for each edge of `G`, and one triple for each
edge.  The triple indexed by `e` consists of the two ends of `e` together with
its private point.

No finiteness or decidable-equality hypothesis is needed for this construction.
-/

namespace TripleSystem

namespace PrivateVertexExpansion

variable {V : Type u} (G : _root_.SimpleGraph V)

/-- The old graph vertices, viewed as the core-vertex type of the expansion. -/
abbrev CoreVertex (_G : _root_.SimpleGraph V) := V

/-- One private vertex for each graph edge. -/
abbrev PrivateVertex := G.edgeSet

/-- The point type of the private-vertex expansion. -/
abbrev Point := CoreVertex G ⊕ PrivateVertex G

/-- Hyperedges of the expansion are indexed by the edges of the original graph. -/
abbrev Edge := G.edgeSet

/-- Include a graph vertex as a core point of the expansion. -/
def core (x : CoreVertex G) : Point G :=
  .inl x

/-- The private point belonging to a graph edge. -/
def privateVertex (e : PrivateVertex G) : Point G :=
  .inr e

/-- Incidence in the expansion: core incidence is endpoint membership, while a
private point is incident only with the edge that indexes it. -/
def Inc (p : Point G) (e : Edge G) : Prop :=
  match p with
  | .inl x => x ∈ (e : Sym2 V)
  | .inr f => f = e

@[simp]
theorem inc_core (x : CoreVertex G) (e : Edge G) :
    Inc G (core G x) e ↔ x ∈ (e : Sym2 V) :=
  Iff.rfl

@[simp]
theorem inc_privateVertex (f : PrivateVertex G) (e : Edge G) :
    Inc G (privateVertex G f) e ↔ f = e :=
  Iff.rfl

/-- An expanded edge consists exactly of its two core endpoints and its private
point. -/
theorem incidenceSet_eq {x y : V} (he : s(x, y) ∈ G.edgeSet) :
    {p : Point G | Inc G p ⟨s(x, y), he⟩} =
      {core G x, core G y, privateVertex G ⟨s(x, y), he⟩} := by
  ext p
  rcases p with z | f <;> simp [Inc, core, privateVertex]

theorem incidenceSet_ncard (e : Edge G) :
    Set.ncard {p : Point G | Inc G p e} = 3 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ x y =>
      have hxy : x ≠ y := (show G.Adj x y from he).ne
      rw [incidenceSet_eq G he]
      exact Set.ncard_eq_three.mpr
        ⟨core G x, core G y, privateVertex G ⟨s(x, y), he⟩,
          by simpa [core] using hxy, by simp [core, privateVertex],
          by simp [core, privateVertex], rfl⟩

theorem incidenceSet_injective :
    Function.Injective (fun e : Edge G => {p : Point G | Inc G p e}) := by
  intro e f hef
  have h := Set.ext_iff.mp hef (privateVertex G e)
  simpa [Inc, privateVertex] using h

end PrivateVertexExpansion

/-- The private-vertex expansion of a simple graph as an edge-indexed simple
3-uniform triple system. -/
def privateVertexExpansion (G : _root_.SimpleGraph V) :
    TripleSystem (PrivateVertexExpansion.Point G) (PrivateVertexExpansion.Edge G) where
  Inc := PrivateVertexExpansion.Inc G
  edge_ncard := PrivateVertexExpansion.incidenceSet_ncard G
  simple := PrivateVertexExpansion.incidenceSet_injective G

@[simp]
theorem privateVertexExpansion_inc_core
    (G : _root_.SimpleGraph V) (x : PrivateVertexExpansion.CoreVertex G)
    (e : PrivateVertexExpansion.Edge G) :
    (privateVertexExpansion G).Inc (PrivateVertexExpansion.core G x) e ↔
      x ∈ (e : Sym2 V) :=
  Iff.rfl

@[simp]
theorem privateVertexExpansion_inc_privateVertex
    (G : _root_.SimpleGraph V) (f : PrivateVertexExpansion.PrivateVertex G)
    (e : PrivateVertexExpansion.Edge G) :
    (privateVertexExpansion G).Inc (PrivateVertexExpansion.privateVertex G f) e ↔
      f = e :=
  Iff.rfl

end TripleSystem

/-! ### Upstream module `Erdos593/TripleSystem/BridgeBlockPackaging.lean` -/

section

open scoped Sym2

namespace TripleSystem
namespace BridgeBlock

noncomputable section

variable {V : Type u} {E : Type v} (F : TripleSystem V E)
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  [DecidableRel F.levi.Adj]

noncomputable abbrev packagingCore :=
  Erdos593.SimpleGraph.bridgeFree F.levi

/-- The unique contractible hyperedge represented by an edge of the
contracted graph. -/
noncomputable def graphEdgeWitness (hlinear : F.Linear) {C : Component F} :
    (contractedGraph F C).edgeSet → ContractibleEdge F C := by
  intro a
  let x := a.1.out.1
  let y := a.1.out.2
  have hxy : (contractedGraph F C).Adj x y := by
    change Quot.mk (Sym2.Rel (Point F C)) a.1.out ∈
      (contractedGraph F C).edgeSet
    simpa only [Quot.out_eq] using a.2
  exact edgeWitness F hlinear hxy

theorem graphEdgeWitness_spec (hlinear : F.Linear) {C : Component F}
    (a : (contractedGraph F C).edgeSet) :
    (Erdos593.SimpleGraph.bridgeFree F.levi).Adj
        (Sum.inl a.1.out.1.1)
        (Sum.inr (graphEdgeWitness F hlinear (C := C) a).1) ∧
      (Erdos593.SimpleGraph.bridgeFree F.levi).Adj
        (Sum.inl a.1.out.2.1)
        (Sum.inr (graphEdgeWitness F hlinear (C := C) a).1) := by
  unfold graphEdgeWitness
  dsimp only
  exact edgeWitness_spec F hlinear _

/-- Contracted graph edges and degree-two hyperedge-nodes are in canonical
bijection. -/
-- ARISTOTLE_REVERSE_TARGET P1
theorem graphEdgeWitness_bijective (hlinear : F.Linear) (C : Component F) :
    Function.Bijective (graphEdgeWitness F hlinear (C := C)) := by
  constructor
  · intro a b hw
    apply Subtype.ext
    have ha : (contractedGraph F C).Adj a.1.out.1 a.1.out.2 := by
      change Quot.mk (Sym2.Rel (Point F C)) a.1.out ∈
        (contractedGraph F C).edgeSet
      simpa only [Quot.out_eq] using a.2
    have hb : (contractedGraph F C).Adj b.1.out.1 b.1.out.2 := by
      change Quot.mk (Sym2.Rel (Point F C)) b.1.out ∈
        (contractedGraph F C).edgeSet
      simpa only [Quot.out_eq] using b.2
    have hw' : edgeWitness F hlinear ha = edgeWitness F hlinear hb := by
      simpa only [graphEdgeWitness] using hw
    have hout := contracted_edge_eq_of_edgeWitness_eq F hlinear ha hb hw'
    exact a.1.out_eq.symm.trans (hout.trans b.1.out_eq)
  · intro e
    let B := packagingCore F
    have hcard : (B.neighborFinset (Sum.inr e.1)).card = 2 := by
      rw [_root_.SimpleGraph.card_neighborFinset_eq_degree]
      exact e.2.2
    obtain ⟨z, w, hzw, hneighbors⟩ := Finset.card_eq_two.mp hcard
    have hzmem : z ∈ B.neighborFinset (Sum.inr e.1) := by
      rw [hneighbors]
      simp
    have hwmem : w ∈ B.neighborFinset (Sum.inr e.1) := by
      rw [hneighbors]
      simp
    have hze : B.Adj (Sum.inr e.1) z :=
      (B.mem_neighborFinset _ _).mp hzmem
    have hwe : B.Adj (Sum.inr e.1) w :=
      (B.mem_neighborFinset _ _).mp hwmem
    have hle : B ≤ F.levi := by
      dsimp only [B, packagingCore, Erdos593.SimpleGraph.bridgeFree]
      exact F.levi.deleteEdges_le _
    rcases z with x | f
    · rcases w with y | g
      · change (packagingCore F).Adj (Sum.inr e.1) (Sum.inl x) at hze
        change (packagingCore F).Adj (Sum.inr e.1) (Sum.inl y) at hwe
        have hxC : Sum.inl x ∈ C.supp :=
          C.mem_supp_of_adj_mem_supp e.2.1 hze
        have hyC : Sum.inl y ∈ C.supp :=
          C.mem_supp_of_adj_mem_supp e.2.1 hwe
        let px : Point F C := ⟨x, hxC⟩
        let py : Point F C := ⟨y, hyC⟩
        have hxy : px ≠ py := by
          intro h
          apply hzw
          simpa [px, py] using congrArg Subtype.val h
        have hadj : (contractedGraph F C).Adj px py := by
          refine (contractedGraph_adj F C px py).mpr ⟨hxy, e, ?_, ?_⟩
          · exact hze.symm
          · exact hwe.symm
        let a : (contractedGraph F C).edgeSet :=
          ⟨s(px, py), hadj⟩
        refine ⟨a, ?_⟩
        have houtAdj : (contractedGraph F C).Adj a.1.out.1 a.1.out.2 := by
          change Quot.mk (Sym2.Rel (Point F C)) a.1.out ∈
            (contractedGraph F C).edgeSet
          simpa only [Quot.out_eq] using a.2
        have hout1 : a.1.out.1 = px ∨ a.1.out.1 = py := by
          simpa only [a, Sym2.mem_iff] using Sym2.out_fst_mem a.1
        have hout2 : a.1.out.2 = px ∨ a.1.out.2 = py := by
          simpa only [a, Sym2.mem_iff] using Sym2.out_snd_mem a.1
        have heout1 : (packagingCore F).Adj
            (Sum.inl a.1.out.1.1) (Sum.inr e.1) := by
          rcases hout1 with h | h
          · simpa only [h] using hze.symm
          · simpa only [h] using hwe.symm
        have heout2 : (packagingCore F).Adj
            (Sum.inl a.1.out.2.1) (Sum.inr e.1) := by
          rcases hout2 with h | h
          · simpa only [h] using hze.symm
          · simpa only [h] using hwe.symm
        apply (contractedGraph_existsUnique_edge F hlinear houtAdj).unique
        · exact graphEdgeWitness_spec F hlinear a
        · exact ⟨heout1, heout2⟩
      · exact (F.not_levi_adj_edge_edge (hle hwe)).elim
    · exact (F.not_levi_adj_edge_edge (hle hze)).elim

/-- The resulting canonical edge equivalence. -/
noncomputable def graphEdgeEquivContractibleEdge (hlinear : F.Linear)
    (C : Component F) :
    (contractedGraph F C).edgeSet ≃ ContractibleEdge F C :=
  Equiv.ofBijective (graphEdgeWitness F hlinear (C := C))
    (graphEdgeWitness_bijective F hlinear C)

/-- In an active component, the degree-two hyperedge subtype is canonically
equivalent to the subtype of all component hyperedges. -/
-- ARISTOTLE_REVERSE_TARGET P2
noncomputable def contractibleEdgeEquivHyperedge
    (hbridge : F.BridgeAtEveryEdge) {C : Component F}
    (hC : HasIncidence F C) : ContractibleEdge F C ≃ Hyperedge F C := by
  exact
    { toFun := fun e => ⟨e.1, e.2.1⟩
      invFun := contractibleEdgeOfHyperedge F hbridge hC
      left_inv := by
        intro e
        apply Subtype.ext
        rfl
      right_inv := by
        intro e
        apply Subtype.ext
        rfl }

/-- Contracted graph edges are canonically equivalent to the original
hyperedges belonging to an active bridge-free component. -/
noncomputable def graphEdgeEquivHyperedge
    (hlinear : F.Linear) (hbridge : F.BridgeAtEveryEdge)
    {C : Component F} (hC : HasIncidence F C) :
    (contractedGraph F C).edgeSet ≃ Hyperedge F C :=
  (graphEdgeEquivContractibleEdge F hlinear C).trans
    (contractibleEdgeEquivHyperedge F hbridge hC)

/-- Membership in a contracted ordinary edge is exactly surviving
bridge-free incidence with its hyperedge witness. -/
-- ARISTOTLE_REVERSE_TARGET P3
theorem mem_graphEdge_iff_bridgeFree_adj_graphEdgeWitness
    (hlinear : F.Linear) {C : Component F}
    (a : (contractedGraph F C).edgeSet) (x : Point F C) :
    x ∈ (a.1 : Sym2 (Point F C)) ↔
      (packagingCore F).Adj (Sum.inl x.1)
        (Sum.inr (graphEdgeWitness F hlinear (C := C) a).1) := by
  have hspec := graphEdgeWitness_spec F hlinear a
  change (packagingCore F).Adj
        (Sum.inl a.1.out.1.1)
        (Sum.inr (graphEdgeWitness F hlinear (C := C) a).1) ∧
      (packagingCore F).Adj
        (Sum.inl a.1.out.2.1)
        (Sum.inr (graphEdgeWitness F hlinear (C := C) a).1) at hspec
  have houtAdj : (contractedGraph F C).Adj a.1.out.1 a.1.out.2 := by
    change Quot.mk (Sym2.Rel (Point F C)) a.1.out ∈
      (contractedGraph F C).edgeSet
    simpa only [Quot.out_eq] using a.2
  have houtNe : a.1.out.1 ≠ a.1.out.2 :=
    ((contractedGraph_adj F C _ _).mp houtAdj).1
  constructor
  · intro hx
    have hx' : x ∈ s(a.1.out.1, a.1.out.2) := by
      change x ∈ Quot.mk (Sym2.Rel (Point F C)) a.1.out
      simpa only [Quot.out_eq] using hx
    rcases (Sym2.mem_iff.mp hx') with h | h
    · simpa only [h] using hspec.1
    · simpa only [h] using hspec.2
  · intro hx
    have hnodesNe : (Sum.inl a.1.out.1.1 : V ⊕ E) ≠
        Sum.inl a.1.out.2.1 := by
      intro h
      apply houtNe
      apply Subtype.ext
      exact Sum.inl.inj h
    have hpairSubset :
        ({Sum.inl a.1.out.1.1, Sum.inl a.1.out.2.1} : Finset (V ⊕ E)) ⊆
          (packagingCore F).neighborFinset
            (Sum.inr (graphEdgeWitness F hlinear (C := C) a).1) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ((packagingCore F).mem_neighborFinset _ _).mpr hspec.1.symm
      · exact ((packagingCore F).mem_neighborFinset _ _).mpr hspec.2.symm
    have hneighborCard :
        ((packagingCore F).neighborFinset
          (Sum.inr (graphEdgeWitness F hlinear (C := C) a).1)).card = 2 := by
      rw [_root_.SimpleGraph.card_neighborFinset_eq_degree]
      exact (graphEdgeWitness F hlinear (C := C) a).2.2
    have hpairCard :
        ({Sum.inl a.1.out.1.1, Sum.inl a.1.out.2.1} :
          Finset (V ⊕ E)).card = 2 := by
      simp [hnodesNe]
    have hpairEq :
        ({Sum.inl a.1.out.1.1, Sum.inl a.1.out.2.1} : Finset (V ⊕ E)) =
          (packagingCore F).neighborFinset
            (Sum.inr (graphEdgeWitness F hlinear (C := C) a).1) := by
      apply Finset.eq_of_subset_of_card_le hpairSubset
      omega
    have hxMem : (Sum.inl x.1 : V ⊕ E) ∈
        ({Sum.inl a.1.out.1.1, Sum.inl a.1.out.2.1} : Finset (V ⊕ E)) := by
      rw [hpairEq]
      exact ((packagingCore F).mem_neighborFinset _ _).mpr hx.symm
    have hxCases : x = a.1.out.1 ∨ x = a.1.out.2 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
        Subtype.ext_iff] using hxMem
    rcases hxCases with h | h
    · rw [h]
      exact Sym2.out_fst_mem a.1
    · rw [h]
      exact Sym2.out_snd_mem a.1

/-- The contracted graph of any bridge-free component embeds back into the
original triple system through its canonical private-vertex expansion. -/
noncomputable def componentExpansionEmbedding
    (hlinear : F.Linear) (C : Component F) :
    (privateVertexExpansion (contractedGraph F C)).Embedding F := by
  let G := contractedGraph F C
  let witness : G.edgeSet → ContractibleEdge F C :=
    graphEdgeWitness F hlinear (C := C)
  let vertexMap : PrivateVertexExpansion.Point G → V
    | .inl x => x.1
    | .inr a => privatePoint F (witness a)
  have hvertexMap : Function.Injective vertexMap := by
    intro p q hpq
    rcases p with x | a <;> rcases q with y | b
    · change x.1 = y.1 at hpq
      exact congrArg Sum.inl (Subtype.ext hpq)
    · exfalso
      change x.1 = privatePoint F (witness b) at hpq
      apply privatePoint_not_mem_component F (witness b)
      rw [← hpq]
      exact x.2
    · exfalso
      change privatePoint F (witness a) = y.1 at hpq
      apply privatePoint_not_mem_component F (witness a)
      rw [hpq]
      exact y.2
    · change privatePoint F (witness a) = privatePoint F (witness b) at hpq
      have hab : a = b := (graphEdgeWitness_bijective F hlinear C).1
        (privatePoint_injective F C hpq)
      exact congrArg Sum.inr hab
  let vertexEmbedding : PrivateVertexExpansion.Point G ↪ V :=
    { toFun := vertexMap
      inj' := hvertexMap }
  exact
    { vertex := vertexEmbedding
      edge := fun a => (witness a).1
      map_edge := by
        intro a
        ext z
        constructor
        · rintro ⟨p, hp, rfl⟩
          change (privateVertexExpansion G).Inc p a at hp
          rcases p with x | b
          · change x ∈ (a.1 : Sym2 (Point F C)) at hp
            apply (inc_iff_bridgeFree_or_privatePoint F (witness a) x.1).mpr
            left
            exact (mem_graphEdge_iff_bridgeFree_adj_graphEdgeWitness
              F hlinear a x).mp hp
          · change b = a at hp
            subst b
            exact (privatePoint_spec F (witness a)).1
        · intro hz
          change F.Inc z (witness a).1 at hz
          rcases (inc_iff_bridgeFree_or_privatePoint F (witness a) z).mp hz with
            hcore | hprivate
          · have hzC : Sum.inl z ∈ C.supp :=
              C.mem_supp_of_adj_mem_supp (witness a).2.1 hcore.symm
            let x : Point F C := ⟨z, hzC⟩
            refine ⟨Sum.inl x, ?_, ?_⟩
            · change x ∈ (a.1 : Sym2 (Point F C))
              exact (mem_graphEdge_iff_bridgeFree_adj_graphEdgeWitness
                F hlinear a x).mpr hcore
            · rfl
          · refine ⟨Sum.inr a, ?_, ?_⟩
            · rfl
            · exact hprivate.symm }

/-- The full reverse package carried by an active bridge-free component:
its graph edges cover exactly all component hyperedges, and its canonical
private-vertex expansion embeds into the original triple system. -/
structure ActiveComponentExpansionPackage (C : Component F) where
  edgeEquiv : (contractedGraph F C).edgeSet ≃ Hyperedge F C
  embedding : (privateVertexExpansion (contractedGraph F C)).Embedding F

/-- Assemble the active-component edge coverage and expansion embedding. -/
noncomputable def activeComponentExpansionPackage
    (hlinear : F.Linear) (hbridge : F.BridgeAtEveryEdge)
    {C : Component F} (hC : HasIncidence F C) :
    ActiveComponentExpansionPackage F C where
  edgeEquiv := graphEdgeEquivHyperedge F hlinear hbridge hC
  embedding := componentExpansionEmbedding F hlinear C

/-- Every active bridge-free block is represented by an embedded
private-vertex expansion of its contracted two-colourable graph. -/
-- ARISTOTLE_REVERSE_TARGET P4
noncomputable def activeComponentExpansionEmbedding
    (hlinear : F.Linear) (hbridge : F.BridgeAtEveryEdge)
    {C : Component F} (hC : HasIncidence F C) :
    (privateVertexExpansion (contractedGraph F C)).Embedding F :=
  (activeComponentExpansionPackage F hlinear hbridge hC).embedding

end
end BridgeBlock
end TripleSystem
end

/-! ### Upstream module `Erdos593/TripleSystem/OnePointAmalgamation.lean` -/

/-!
# One-point amalgamations

The vertex type is the quotient of a tagged disjoint union that identifies
exactly the two selected roots. Edge indices retain their factor tags, and
incidence is defined by the image of each factor edge under its quotient
inclusion. The final universal-property lemmas support reconstruction up to
triple-system isomorphism.
-/

namespace TripleSystem.OnePointAmalgamation

variable {V₀ : Type u₀} {E₀ : Type v₀}
variable {V₁ : Type u₁} {E₁ : Type v₁}

/-- The equivalence relation on the tagged disjoint union which identifies only
the two selected roots. -/
def Rel (r₀ : V₀) (r₁ : V₁) : Sum V₀ V₁ → Sum V₀ V₁ → Prop
  | .inl x, .inl y => x = y
  | .inr x, .inr y => x = y
  | .inl x, .inr y => x = r₀ ∧ y = r₁
  | .inr y, .inl x => y = r₁ ∧ x = r₀

theorem rel_refl (r₀ : V₀) (r₁ : V₁) (x : Sum V₀ V₁) :
    Rel r₀ r₁ x x := by
  cases x <;> simp [Rel]

theorem rel_symm (r₀ : V₀) (r₁ : V₁) {x y : Sum V₀ V₁}
    (h : Rel r₀ r₁ x y) : Rel r₀ r₁ y x := by
  cases x <;> cases y <;> simp_all [Rel]

theorem rel_trans (r₀ : V₀) (r₁ : V₁) {x y z : Sum V₀ V₁}
    (hxy : Rel r₀ r₁ x y) (hyz : Rel r₀ r₁ y z) : Rel r₀ r₁ x z := by
  cases x <;> cases y <;> cases z <;> simp_all [Rel]

/-- The setoid identifying the two selected roots and nothing else. -/
def vertexSetoid (r₀ : V₀) (r₁ : V₁) : Setoid (Sum V₀ V₁) where
  r := Rel r₀ r₁
  iseqv := ⟨
    fun x => rel_refl r₀ r₁ x,
    fun h => rel_symm r₀ r₁ h,
    fun hxy hyz => rel_trans r₀ r₁ hxy hyz⟩

/-- Vertex type of the binary one-point amalgamation. -/
abbrev Vertex (r₀ : V₀) (r₁ : V₁) := Quotient (vertexSetoid r₀ r₁)

/-- Inclusion of the left factor. -/
def left (r₀ : V₀) (r₁ : V₁) (x : V₀) : Vertex r₀ r₁ :=
  Quotient.mk (vertexSetoid r₀ r₁) (.inl x)

/-- Inclusion of the right factor. -/
def right (r₀ : V₀) (r₁ : V₁) (y : V₁) : Vertex r₀ r₁ :=
  Quotient.mk (vertexSetoid r₀ r₁) (.inr y)

@[simp]
theorem left_eq_left_iff (r₀ : V₀) (r₁ : V₁) (x y : V₀) :
    left r₀ r₁ x = left r₀ r₁ y ↔ x = y := by
  constructor
  · intro h
    exact Quotient.exact h
  · rintro rfl
    rfl

@[simp]
theorem right_eq_right_iff (r₀ : V₀) (r₁ : V₁) (x y : V₁) :
    right r₀ r₁ x = right r₀ r₁ y ↔ x = y := by
  constructor
  · intro h
    exact Quotient.exact h
  · rintro rfl
    rfl

@[simp]
theorem left_eq_right_iff (r₀ : V₀) (r₁ : V₁) (x : V₀) (y : V₁) :
    left r₀ r₁ x = right r₀ r₁ y ↔ x = r₀ ∧ y = r₁ := by
  constructor
  · intro h
    exact Quotient.exact h
  · rintro ⟨rfl, rfl⟩
    apply Quotient.sound
    exact ⟨rfl, rfl⟩

@[simp]
theorem right_eq_left_iff (r₀ : V₀) (r₁ : V₁) (y : V₁) (x : V₀) :
    right r₀ r₁ y = left r₀ r₁ x ↔ y = r₁ ∧ x = r₀ := by
  rw [eq_comm, left_eq_right_iff, and_comm]

theorem root_eq (r₀ : V₀) (r₁ : V₁) :
    left r₀ r₁ r₀ = right r₀ r₁ r₁ := by
  simp

theorem left_injective (r₀ : V₀) (r₁ : V₁) :
    Function.Injective (left r₀ r₁) := by
  intro x y h
  exact (left_eq_left_iff r₀ r₁ x y).mp h

theorem right_injective (r₀ : V₀) (r₁ : V₁) :
    Function.Injective (right r₀ r₁) := by
  intro x y h
  exact (right_eq_right_iff r₀ r₁ x y).mp h

/-- Recursor out of the amalgamated vertex type.  The only compatibility
condition is agreement at the selected roots. -/
def lift {X : Type*} (r₀ : V₀) (r₁ : V₁)
    (f₀ : V₀ → X) (f₁ : V₁ → X) (hroot : f₀ r₀ = f₁ r₁) :
    Vertex r₀ r₁ → X :=
  Quotient.lift (Sum.elim f₀ f₁) (by
    intro a b hab
    change Rel r₀ r₁ a b at hab
    cases a <;> cases b <;> simp_all [Rel])

@[simp]
theorem lift_left {X : Type*} (r₀ : V₀) (r₁ : V₁)
    (f₀ : V₀ → X) (f₁ : V₁ → X) (hroot : f₀ r₀ = f₁ r₁) (x : V₀) :
    lift r₀ r₁ f₀ f₁ hroot (left r₀ r₁ x) = f₀ x := rfl

@[simp]
theorem lift_right {X : Type*} (r₀ : V₀) (r₁ : V₁)
    (f₀ : V₀ → X) (f₁ : V₁ → X) (hroot : f₀ r₀ = f₁ r₁) (y : V₁) :
    lift r₀ r₁ f₀ f₁ hroot (right r₀ r₁ y) = f₁ y := rfl

/-- The universal map is injective when the two input maps are injective and
have exactly the selected root as their cross-factor collision. -/
theorem lift_injective {X : Type*} (r₀ : V₀) (r₁ : V₁)
    (f₀ : V₀ → X) (f₁ : V₁ → X) (hroot : f₀ r₀ = f₁ r₁)
    (h₀ : Function.Injective f₀) (h₁ : Function.Injective f₁)
    (hcross : ∀ x y, f₀ x = f₁ y ↔ x = r₀ ∧ y = r₁) :
    Function.Injective (lift r₀ r₁ f₀ f₁ hroot) := by
  intro q q' h
  induction q using Quotient.inductionOn with
  | _ a =>
      induction q' using Quotient.inductionOn with
      | _ b =>
          cases a with
          | inl x =>
              cases b with
              | inl y =>
                  apply Quotient.sound
                  exact h₀ h
              | inr y =>
                  apply Quotient.sound
                  exact (hcross x y).mp h
          | inr x =>
              cases b with
              | inl y =>
                  apply Quotient.sound
                  have hyx := (hcross y x).mp h.symm
                  exact ⟨hyx.2, hyx.1⟩
              | inr y =>
                  apply Quotient.sound
                  exact h₁ h

/-- Every amalgamated vertex comes from at least one factor. -/
theorem exists_left_or_right (r₀ : V₀) (r₁ : V₁) (q : Vertex r₀ r₁) :
    (∃ x, left r₀ r₁ x = q) ∨ (∃ y, right r₀ r₁ y = q) := by
  induction q using Quotient.inductionOn with
  | _ s =>
      cases s with
      | inl x => exact Or.inl ⟨x, rfl⟩
      | inr y => exact Or.inr ⟨y, rfl⟩

/-- Reconstruction-facing universal property: two injections whose images
cover the target and meet exactly at the selected roots induce an equivalence
from the canonical amalgamated vertex type. -/
noncomputable def vertexEquivOfMaps {W : Type*}
    (r₀ : V₀) (r₁ : V₁) (f₀ : V₀ → W) (f₁ : V₁ → W)
    (hroot : f₀ r₀ = f₁ r₁)
    (h₀ : Function.Injective f₀) (h₁ : Function.Injective f₁)
    (hcross : ∀ x y, f₀ x = f₁ y ↔ x = r₀ ∧ y = r₁)
    (hcover : ∀ w, (∃ x, f₀ x = w) ∨ (∃ y, f₁ y = w)) :
    Vertex r₀ r₁ ≃ W :=
  Equiv.ofBijective (lift r₀ r₁ f₀ f₁ hroot) ⟨
    lift_injective r₀ r₁ f₀ f₁ hroot h₀ h₁ hcross,
    by
      intro w
      rcases hcover w with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact ⟨left r₀ r₁ x, rfl⟩
      · exact ⟨right r₀ r₁ y, rfl⟩⟩

/-- Images of arbitrary subsets from opposite factors intersect in at most the
single amalgamation root. -/
theorem cross_image_inter_subsingleton (r₀ : V₀) (r₁ : V₁)
    (s : Set V₀) (t : Set V₁) :
    (left r₀ r₁ '' s ∩ right r₀ r₁ '' t).Subsingleton := by
  intro q hq q' hq'
  rcases hq.1 with ⟨x, hx, hxq⟩
  rcases hq.2 with ⟨y, hy, hyq⟩
  rcases hq'.1 with ⟨x', hx', hxq'⟩
  rcases hq'.2 with ⟨y', hy', hyq'⟩
  have hxy := (left_eq_right_iff r₀ r₁ x y).mp (hxq.trans hyq.symm)
  have hxy' := (left_eq_right_iff r₀ r₁ x' y').mp (hxq'.trans hyq'.symm)
  exact hxq.symm.trans ((congrArg (left r₀ r₁) (hxy.1.trans hxy'.1.symm)).trans hxq')

/-- Edge indices retain their factor tag. -/
abbrev Edge (E₀ : Type v₀) (E₁ : Type v₁) := E₀ ⊕ E₁

/-- Incidence in the amalgam is exactly the image of incidence in the relevant
factor; no new edge is introduced. -/
def Inc (F₀ : TripleSystem V₀ E₀) (F₁ : TripleSystem V₁ E₁)
    (r₀ : V₀) (r₁ : V₁) : Vertex r₀ r₁ → Edge E₀ E₁ → Prop
  | q, .inl e => q ∈ left r₀ r₁ '' F₀.edgeSet e
  | q, .inr e => q ∈ right r₀ r₁ '' F₁.edgeSet e

@[simp]
theorem incidenceSet_left (F₀ : TripleSystem V₀ E₀)
    (F₁ : TripleSystem V₁ E₁) (r₀ : V₀) (r₁ : V₁) (e : E₀) :
    {q | Inc F₀ F₁ r₀ r₁ q (.inl e)} =
      left r₀ r₁ '' F₀.edgeSet e := rfl

@[simp]
theorem incidenceSet_right (F₀ : TripleSystem V₀ E₀)
    (F₁ : TripleSystem V₁ E₁) (r₀ : V₀) (r₁ : V₁) (e : E₁) :
    {q | Inc F₀ F₁ r₀ r₁ q (.inr e)} =
      right r₀ r₁ '' F₁.edgeSet e := rfl

@[simp]
theorem inc_left_left_iff (F₀ : TripleSystem V₀ E₀)
    (F₁ : TripleSystem V₁ E₁) (r₀ : V₀) (r₁ : V₁)
    (x : V₀) (e : E₀) :
    Inc F₀ F₁ r₀ r₁ (left r₀ r₁ x) (.inl e) ↔ F₀.Inc x e := by
  simp [Inc]

@[simp]
theorem inc_right_right_iff (F₀ : TripleSystem V₀ E₀)
    (F₁ : TripleSystem V₁ E₁) (r₀ : V₀) (r₁ : V₁)
    (y : V₁) (e : E₁) :
    Inc F₀ F₁ r₀ r₁ (right r₀ r₁ y) (.inr e) ↔ F₁.Inc y e := by
  simp [Inc]

/-- A left-factor point is incident with a right-factor edge exactly when it is
the amalgamation root and the selected right root lies on that edge. -/
@[simp]
theorem inc_left_right_iff (F₀ : TripleSystem V₀ E₀)
    (F₁ : TripleSystem V₁ E₁) (r₀ : V₀) (r₁ : V₁)
    (x : V₀) (e : E₁) :
    Inc F₀ F₁ r₀ r₁ (left r₀ r₁ x) (.inr e) ↔
      x = r₀ ∧ F₁.Inc r₁ e := by
  simp [Inc, and_comm]

/-- A right-factor point is incident with a left-factor edge exactly when it is
the amalgamation root and the selected left root lies on that edge. -/
@[simp]
theorem inc_right_left_iff (F₀ : TripleSystem V₀ E₀)
    (F₁ : TripleSystem V₁ E₁) (r₀ : V₀) (r₁ : V₁)
    (y : V₁) (e : E₀) :
    Inc F₀ F₁ r₀ r₁ (right r₀ r₁ y) (.inl e) ↔
      y = r₁ ∧ F₀.Inc r₀ e := by
  simp [Inc, and_comm]

theorem incidenceSet_ncard (F₀ : TripleSystem V₀ E₀)
    (F₁ : TripleSystem V₁ E₁) (r₀ : V₀) (r₁ : V₁) :
    ∀ e : Edge E₀ E₁,
      Set.ncard {q | Inc F₀ F₁ r₀ r₁ q e} = 3 := by
  rintro (e | e)
  · rw [incidenceSet_left,
      Set.ncard_image_of_injective _ (left_injective r₀ r₁)]
    exact F₀.edgeSet_ncard e
  · rw [incidenceSet_right,
      Set.ncard_image_of_injective _ (right_injective r₀ r₁)]
    exact F₁.edgeSet_ncard e

theorem cross_edgeSets_ne (F₀ : TripleSystem V₀ E₀)
    (F₁ : TripleSystem V₁ E₁) (r₀ : V₀) (r₁ : V₁)
    (e : E₀) (f : E₁) :
    left r₀ r₁ '' F₀.edgeSet e ≠ right r₀ r₁ '' F₁.edgeSet f := by
  intro hsets
  have hsub : F₀.edgeSet e ⊆ ({r₀} : Set V₀) := by
    intro x hx
    have hx' : left r₀ r₁ x ∈ left r₀ r₁ '' F₀.edgeSet e :=
      ⟨x, hx, rfl⟩
    rw [hsets] at hx'
    rcases hx' with ⟨y, hy, hyx⟩
    exact (left_eq_right_iff r₀ r₁ x y).mp hyx.symm |>.1
  have hcard := Set.ncard_le_ncard hsub (Set.finite_singleton r₀)
  rw [F₀.edgeSet_ncard, Set.ncard_singleton] at hcard
  omega

theorem incidenceSet_injective (F₀ : TripleSystem V₀ E₀)
    (F₁ : TripleSystem V₁ E₁) (r₀ : V₀) (r₁ : V₁) :
    Function.Injective (fun e : Edge E₀ E₁ =>
      {q | Inc F₀ F₁ r₀ r₁ q e}) := by
  intro e f h
  cases e with
  | inl e =>
      cases f with
      | inl f =>
          congr 1
          apply F₀.edgeSet_injective
          apply (Set.image_eq_image (left_injective r₀ r₁)).mp
          exact h
      | inr f =>
          exact False.elim (cross_edgeSets_ne F₀ F₁ r₀ r₁ e f h)
  | inr e =>
      cases f with
      | inl f =>
          exact False.elim (cross_edgeSets_ne F₀ F₁ r₀ r₁ f e h.symm)
      | inr f =>
          congr 1
          apply F₁.edgeSet_injective
          apply (Set.image_eq_image (right_injective r₀ r₁)).mp
          exact h

/-- Canonical edge-indexed one-point amalgamation. -/
def amalgam (F₀ : TripleSystem V₀ E₀) (F₁ : TripleSystem V₁ E₁)
    (r₀ : V₀) (r₁ : V₁) : TripleSystem (Vertex r₀ r₁) (Edge E₀ E₁) where
  Inc := Inc F₀ F₁ r₀ r₁
  edge_ncard := incidenceSet_ncard F₀ F₁ r₀ r₁
  simple := incidenceSet_injective F₀ F₁ r₀ r₁

/-- Canonical non-induced embedding of the left factor into the amalgam. -/
def leftFactorEmbedding (F₀ : TripleSystem V₀ E₀)
    (F₁ : TripleSystem V₁ E₁) (r₀ : V₀) (r₁ : V₁) :
    F₀.Embedding (amalgam F₀ F₁ r₀ r₁) where
  vertex := ⟨left r₀ r₁, left_injective r₀ r₁⟩
  edge := Sum.inl
  map_edge := by
    intro e
    rfl

/-- Canonical non-induced embedding of the right factor into the amalgam. -/
def rightFactorEmbedding (F₀ : TripleSystem V₀ E₀)
    (F₁ : TripleSystem V₁ E₁) (r₀ : V₀) (r₁ : V₁) :
    F₁.Embedding (amalgam F₀ F₁ r₀ r₁) where
  vertex := ⟨right r₀ r₁, right_injective r₀ r₁⟩
  edge := Sum.inr
  map_edge := by
    intro e
    rfl

/-- If a target is covered by two pieces meeting only at their selected roots,
and its edge indices are exactly the tagged union with the expected edge-set
images, then it is isomorphic to the canonical one-point amalgamation. -/
noncomputable def isoOfMaps {W : Type*} {D : Type*}
    (F₀ : TripleSystem V₀ E₀) (F₁ : TripleSystem V₁ E₁)
    (K : TripleSystem W D) (r₀ : V₀) (r₁ : V₁)
    (f₀ : V₀ → W) (f₁ : V₁ → W)
    (hroot : f₀ r₀ = f₁ r₁)
    (h₀ : Function.Injective f₀) (h₁ : Function.Injective f₁)
    (hcross : ∀ x y, f₀ x = f₁ y ↔ x = r₀ ∧ y = r₁)
    (hcover : ∀ w, (∃ x, f₀ x = w) ∨ (∃ y, f₁ y = w))
    (edgeEquiv : Edge E₀ E₁ ≃ D)
    (hmap₀ : ∀ e, f₀ '' F₀.edgeSet e = K.edgeSet (edgeEquiv (.inl e)))
    (hmap₁ : ∀ e, f₁ '' F₁.edgeSet e = K.edgeSet (edgeEquiv (.inr e))) :
    Iso (amalgam F₀ F₁ r₀ r₁) K where
  vertexEquiv := vertexEquivOfMaps r₀ r₁ f₀ f₁ hroot h₀ h₁ hcross hcover
  edgeEquiv := edgeEquiv
  map_inc_iff := by
    intro q e
    let ve := vertexEquivOfMaps r₀ r₁ f₀ f₁ hroot h₀ h₁ hcross hcover
    have hve_injective : Function.Injective ve := ve.injective
    have himage : ve '' (amalgam F₀ F₁ r₀ r₁).edgeSet e =
        K.edgeSet (edgeEquiv e) := by
      cases e with
      | inl e =>
          change ve '' (left r₀ r₁ '' F₀.edgeSet e) = _
          rw [Set.image_image]
          change f₀ '' F₀.edgeSet e = _
          exact hmap₀ e
      | inr e =>
          change ve '' (right r₀ r₁ '' F₁.edgeSet e) = _
          rw [Set.image_image]
          change f₁ '' F₁.edgeSet e = _
          exact hmap₁ e
    change q ∈ (amalgam F₀ F₁ r₀ r₁).edgeSet e ↔
      ve q ∈ K.edgeSet (edgeEquiv e)
    rw [← himage]
    constructor
    · intro hq
      exact ⟨q, hq, rfl⟩
    · rintro ⟨q', hq', hqq'⟩
      exact hqq' |> hve_injective |> fun h => h ▸ hq'

/-- A finite input pair gives a finite amalgamated vertex type; package this as
a named definition so callers can opt into the noncomputable `Fintype`. -/
@[reducible]
noncomputable def vertexFintype (r₀ : V₀) (r₁ : V₁)
    [Fintype V₀] [Fintype V₁] : Fintype (Vertex r₀ r₁) :=
  Fintype.ofFinite _

end TripleSystem.OnePointAmalgamation

/-! ### Upstream module `Erdos593/TripleSystem/Constructive.lean` -/

/-!
# The finite constructive class

This file defines the class generated by finite edgeless triple systems and
private-vertex expansions of finite two-colourable graphs, with closure under
binary disjoint unions, one-point amalgamations, and isomorphism.  Binary
constructors suffice because every construction term is finite.
-/

namespace TripleSystem

/-- A universe-polymorphic empty edge-index type. -/
abbrev EdgelessEdge : Type w := ULift.{w} Empty

/-- The canonical triple system with vertex type `V` and no hyperedges. -/
def edgeless (V : Type w) : TripleSystem V EdgelessEdge where
  Inc _ e := nomatch e.down
  edge_ncard e := nomatch e.down
  simple e := nomatch e.down

/-- The constructive class generated by finite edgeless systems and
private-vertex expansions of finite two-colourable graphs, and closed under
binary disjoint unions, one-point amalgamations, and isomorphism. -/
inductive Constructible : {V E : Type w} → TripleSystem V E → Prop
  | ofEdgeless (V : Type w) [Fintype V] : Constructible (edgeless V)
  | ofExpansion {V : Type w} [Fintype V] (G : _root_.SimpleGraph V)
      (hG : G.Colorable 2) : Constructible (privateVertexExpansion G)
  | disjointUnion {V E W D : Type w}
      {F : TripleSystem V E} {G : TripleSystem W D}
      (hF : Constructible F) (hG : Constructible G) :
      Constructible (F.disjointUnion G)
  | amalgam {V₀ E₀ V₁ E₁ : Type w}
      {F₀ : TripleSystem V₀ E₀} {F₁ : TripleSystem V₁ E₁}
      (h₀ : Constructible F₀) (h₁ : Constructible F₁)
      (r₀ : V₀) (r₁ : V₁) :
      Constructible (OnePointAmalgamation.amalgam F₀ F₁ r₀ r₁)
  | ofIso {V E V' E' : Type w}
      {F : TripleSystem V E} {F' : TripleSystem V' E'}
      (hF : Constructible F) (f : Iso F F') : Constructible F'

/-- Finite edgeless systems satisfy all three intrinsic conditions
vacuously. -/
theorem edgeless_intrinsic (V : Type w) : (edgeless V).Intrinsic := by
  refine ⟨?_, ?_, ?_⟩
  · intro e
    exact Empty.elim e.down
  · intro e
    exact Empty.elim e.down
  · intro z c hc
    cases c with
    | nil => simp at hc
    | @cons u v w h p =>
        cases z with
        | inl x =>
            cases v with
            | inl y => exact ((edgeless V).not_levi_adj_point_point h).elim
            | inr e => exact Empty.elim e.down
        | inr e => exact Empty.elim e.down

end TripleSystem
/-! ### Upstream module `Erdos593/TripleSystem/BridgeBlockRestriction.lean` -/

/-!
# Exact restrictions represented by active bridge-free blocks

An active bridge-free Levi component represents not merely an embedded
private-vertex expansion, but the exact restriction of the original triple
system to the hyperedges whose Levi nodes lie in that component.  The main
point is vertex surjectivity: the support of those hyperedges consists exactly
of the component's point-nodes together with the unique private point of each
component hyperedge.
-/

section

open scoped Sym2

namespace TripleSystem
namespace BridgeBlock

noncomputable section

variable {V : Type u} {E : Type v} (F : TripleSystem V E)
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  [DecidableRel F.levi.Adj]

private noncomputable abbrev restrictionCore :=
  Erdos593.SimpleGraph.bridgeFree F.levi

/-- The original hyperedges whose Levi nodes belong to a bridge-free
component. -/
def componentHyperedgeSet (C : Component F) : Set E :=
  {e | Sum.inr e ∈ C.supp}

@[simp]
theorem mem_componentHyperedgeSet_iff {C : Component F} {e : E} :
    e ∈ componentHyperedgeSet F C ↔ Sum.inr e ∈ C.supp :=
  Iff.rfl

/-- Every point-node of an active component lies on a hyperedge belonging to
that component. -/
theorem point_mem_componentHyperedgeSupport {C : Component F}
    (hC : HasIncidence F C) (x : Point F C) :
    x.1 ∈ F.edgeSupportSet (componentHyperedgeSet F C) := by
  rcases hC with ⟨u, e, huC, heC, hue⟩
  have hreach : (restrictionCore F).Reachable (Sum.inl x.1) (Sum.inr e) :=
    C.reachable_of_mem_supp x.2 heC
  have hne : (Sum.inl x.1 : V ⊕ E) ≠ Sum.inr e := by simp
  obtain ⟨z, hxz⟩ := hreach.nonempty_neighborSet_left hne
  rcases z with y | f
  · exact (F.not_levi_adj_point_point
      ((show restrictionCore F ≤ F.levi by
        dsimp only [restrictionCore, Erdos593.SimpleGraph.bridgeFree]
        exact F.levi.deleteEdges_le _) hxz)).elim
  · have hfC : Sum.inr f ∈ C.supp :=
      C.mem_supp_of_adj_mem_supp x.2 hxz
    refine ⟨f, hfC, ?_⟩
    apply F.levi_adj_point_edge.mp
    exact (show restrictionCore F ≤ F.levi by
      dsimp only [restrictionCore, Erdos593.SimpleGraph.bridgeFree]
      exact F.levi.deleteEdges_le _) hxz

/-- The vertex map of the component expansion, with codomain restricted to
the exact support of the component hyperedges. -/
noncomputable def componentExpansionSupportMap
    (hlinear : F.Linear) {C : Component F} (hC : HasIncidence F C) :
    PrivateVertexExpansion.Point (contractedGraph F C) →
      F.EdgeSupport (componentHyperedgeSet F C)
  | .inl x =>
      ⟨x.1, point_mem_componentHyperedgeSupport F hC x⟩
  | .inr a =>
      ⟨privatePoint F (graphEdgeWitness F hlinear (C := C) a),
        ⟨(graphEdgeWitness F hlinear (C := C) a).1,
          (graphEdgeWitness F hlinear (C := C) a).2.1,
          (privatePoint_spec F
            (graphEdgeWitness F hlinear (C := C) a)).1⟩⟩

theorem componentExpansionSupportMap_injective
    (hlinear : F.Linear) {C : Component F} (hC : HasIncidence F C) :
    Function.Injective (componentExpansionSupportMap F hlinear hC) := by
  intro p q hpq
  apply (componentExpansionEmbedding F hlinear C).vertex.injective
  have hpqVal := congrArg Subtype.val hpq
  rcases p with x | a <;> rcases q with y | b <;>
    exact hpqVal

theorem componentExpansionSupportMap_surjective
    (hlinear : F.Linear) (hbridge : F.BridgeAtEveryEdge)
    {C : Component F} (hC : HasIncidence F C) :
    Function.Surjective (componentExpansionSupportMap F hlinear hC) := by
  intro z
  rcases z.2 with ⟨e, heC, hze⟩
  let eC : Hyperedge F C := ⟨e, heC⟩
  let edgeEquiv := graphEdgeEquivHyperedge F hlinear hbridge hC
  let a : (contractedGraph F C).edgeSet := edgeEquiv.symm eC
  have ha : edgeEquiv a = eC := edgeEquiv.apply_symm_apply eC
  have hwitness :
      (graphEdgeWitness F hlinear (C := C) a).1 = e := by
    have hval := congrArg Subtype.val ha
    simpa [edgeEquiv, graphEdgeEquivHyperedge,
      graphEdgeEquivContractibleEdge, contractibleEdgeEquivHyperedge] using hval
  have hzWitness :
      F.Inc z.1 (graphEdgeWitness F hlinear (C := C) a).1 := by
    rw [hwitness]
    exact hze
  rcases (inc_iff_bridgeFree_or_privatePoint F
      (graphEdgeWitness F hlinear (C := C) a) z.1).mp hzWitness with
    hcore | hprivate
  · have hzC : Sum.inl z.1 ∈ C.supp :=
      C.mem_supp_of_adj_mem_supp
        (graphEdgeWitness F hlinear (C := C) a).2.1 hcore.symm
    let x : Point F C := ⟨z.1, hzC⟩
    refine ⟨Sum.inl x, ?_⟩
    apply Subtype.ext
    rfl
  · refine ⟨Sum.inr a, ?_⟩
    apply Subtype.ext
    exact hprivate.symm

/-- The exact vertex equivalence between an active component expansion and
the support of the corresponding original hyperedges. -/
noncomputable def componentExpansionVertexEquiv
    (hlinear : F.Linear) (hbridge : F.BridgeAtEveryEdge)
    {C : Component F} (hC : HasIncidence F C) :
    PrivateVertexExpansion.Point (contractedGraph F C) ≃
      F.EdgeSupport (componentHyperedgeSet F C) :=
  Equiv.ofBijective (componentExpansionSupportMap F hlinear hC)
    ⟨componentExpansionSupportMap_injective F hlinear hC,
      componentExpansionSupportMap_surjective F hlinear hbridge hC⟩

/-- The canonical equivalence from contracted graph edges to the exact
component-hyperedge subtype used by `edgeRestriction`. -/
noncomputable def componentExpansionEdgeEquiv
    (hlinear : F.Linear) (hbridge : F.BridgeAtEveryEdge)
    {C : Component F} (hC : HasIncidence F C) :
    (contractedGraph F C).edgeSet ≃ componentHyperedgeSet F C := by
  change (contractedGraph F C).edgeSet ≃ Hyperedge F C
  exact graphEdgeEquivHyperedge F hlinear hbridge hC

@[simp]
theorem componentExpansionEdgeEquiv_val
    (hlinear : F.Linear) (hbridge : F.BridgeAtEveryEdge)
    {C : Component F} (hC : HasIncidence F C)
    (a : (contractedGraph F C).edgeSet) :
    (componentExpansionEdgeEquiv F hlinear hbridge hC a).1 =
      (graphEdgeWitness F hlinear (C := C) a).1 :=
  rfl

@[simp]
theorem componentExpansionSupportMap_val
    (hlinear : F.Linear) {C : Component F} (hC : HasIncidence F C)
    (p : PrivateVertexExpansion.Point (contractedGraph F C)) :
    (componentExpansionSupportMap F hlinear hC p).1 =
      (componentExpansionEmbedding F hlinear C).vertex p := by
  rcases p with x | a <;> rfl

/-- An active bridge-free component is exactly the restriction to its own
hyperedges, not merely an embedded copy of their private-vertex expansion. -/
noncomputable def activeComponentExpansionRestrictionIso
    (hlinear : F.Linear) (hbridge : F.BridgeAtEveryEdge)
    {C : Component F} (hC : HasIncidence F C) :
    Iso (privateVertexExpansion (contractedGraph F C))
      (F.edgeRestriction (componentHyperedgeSet F C)) where
  vertexEquiv := componentExpansionVertexEquiv F hlinear hbridge hC
  edgeEquiv := componentExpansionEdgeEquiv F hlinear hbridge hC
  map_inc_iff := by
    intro p a
    let emb := componentExpansionEmbedding F hlinear C
    have hset := Set.ext_iff.mp (emb.map_edge a) (emb.vertex p)
    change (privateVertexExpansion (contractedGraph F C)).Inc p a ↔
      F.Inc
        (componentExpansionSupportMap F hlinear hC p).1
        (componentExpansionEdgeEquiv F hlinear hbridge hC a).1
    rw [componentExpansionSupportMap_val, componentExpansionEdgeEquiv_val]
    change _ ↔ F.Inc
      ((componentExpansionEmbedding F hlinear C).vertex p)
      ((componentExpansionEmbedding F hlinear C).edge a)
    constructor
    · intro hp
      apply hset.mp
      exact ⟨p, hp, rfl⟩
    · intro hp
      rcases hset.mpr hp with ⟨q, hqa, hqp⟩
      have hq : q = p := emb.vertex.injective hqp
      subst q
      exact hqa

section Constructible

variable {V₀ E₀ : Type w} (K : TripleSystem V₀ E₀)
variable [Fintype V₀] [Fintype E₀] [DecidableEq V₀] [DecidableEq E₀]
  [DecidableRel K.levi.Adj]

/-- If the ambient finite system has the intrinsic hypotheses needed to
two-colour the contracted graph, then its exact active-component restriction
is a member of the constructive class. -/
theorem activeComponentRestriction_constructible
    (hlinear : K.Linear) (hbridge : K.BridgeAtEveryEdge)
    (hberge : K.EvenBergeCycles) {C : Component K}
    (hC : HasIncidence K C) :
    Constructible (K.edgeRestriction (componentHyperedgeSet K C)) := by
  let : Fintype (Point K C) := Fintype.ofFinite (Point K C)
  have hExpansion :
      Constructible (privateVertexExpansion (contractedGraph K C)) :=
    Constructible.ofExpansion (contractedGraph K C)
      (contractedGraph_colorable_two K hlinear hberge C)
  exact Constructible.ofIso hExpansion
    (activeComponentExpansionRestrictionIso K hlinear hbridge hC)

end Constructible

end
end BridgeBlock
end TripleSystem
end

/-! ### Upstream module `Erdos593/TripleSystem/DisjointUnionForward.lean` -/

/-!
# Forward properties of disjoint unions

The tagged summands embed canonically in a disjoint union, and linearity is
inherited componentwise.
-/

namespace TripleSystem

variable {V : Type u} {E : Type v} {W : Type w} {D : Type z}

/-- The canonical embedding of the left factor into a disjoint union. -/
def Embedding.disjointUnionInl (F : TripleSystem V E) (G : TripleSystem W D) :
    F.Embedding (F.disjointUnion G) where
  vertex := ⟨Sum.inl, Sum.inl_injective⟩
  edge := Sum.inl
  map_edge e := (disjointUnion_edgeSet_inl F G e).symm

/-- The canonical embedding of the right factor into a disjoint union. -/
def Embedding.disjointUnionInr (F : TripleSystem V E) (G : TripleSystem W D) :
    G.Embedding (F.disjointUnion G) where
  vertex := ⟨Sum.inr, Sum.inr_injective⟩
  edge := Sum.inr
  map_edge d := (disjointUnion_edgeSet_inr F G d).symm

/-- A disjoint union of linear triple systems is linear. -/
theorem disjointUnion_linear (F : TripleSystem V E) (G : TripleSystem W D)
    (hF : F.Linear) (hG : G.Linear) :
    (F.disjointUnion G).Linear := by
  intro e f x y hef hxe hxf hye hyf
  rcases e with e | d <;> rcases f with f | c <;>
    rcases x with x | x <;> rcases y with y | y <;>
    simp only [disjointUnion_inc_inl_inl, disjointUnion_inc_inr_inr,
      disjointUnion_not_inc_inl_inr, disjointUnion_not_inc_inr_inl] at *
  · exact congrArg Sum.inl (hF (Sum.inl_injective.ne_iff.mp hef) hxe hxf hye hyf)
  · exact congrArg Sum.inr (hG (Sum.inr_injective.ne_iff.mp hef) hxe hxf hye hyf)

/-- The Levi graph of a triple-system disjoint union is the graph-theoretic
disjoint sum of the two factor Levi graphs, up to the canonical reassociation
of the four tagged node types. -/
-- ARISTOTLE_FORWARD_TARGET DU1
def disjointUnionLeviIso (F : TripleSystem V E) (G : TripleSystem W D) :
    (F.disjointUnion G).levi ≃g F.levi ⊕g G.levi := by
  let e : ((V ⊕ W) ⊕ (E ⊕ D)) ≃ ((V ⊕ E) ⊕ (W ⊕ D)) :=
    { toFun := fun
        | .inl (.inl x) => .inl (.inl x)
        | .inl (.inr y) => .inr (.inl y)
        | .inr (.inl a) => .inl (.inr a)
        | .inr (.inr b) => .inr (.inr b)
      invFun := fun
        | .inl (.inl x) => .inl (.inl x)
        | .inl (.inr a) => .inr (.inl a)
        | .inr (.inl y) => .inl (.inr y)
        | .inr (.inr b) => .inr (.inr b)
      left_inv := by rintro ((x | y) | (a | b)) <;> rfl
      right_inv := by rintro ((x | a) | (y | b)) <;> rfl }
  exact
    { toEquiv := e
      map_rel_iff' := by
        rintro ((x | y) | (a | b)) ((x' | y') | (a' | b')) <;>
          simp [e] }

private theorem isBridge_iff_of_iso {A B : Type*}
    {P : _root_.SimpleGraph A} {Q : _root_.SimpleGraph B}
    (f : P ≃g Q) (a b : A) :
    P.IsBridge s(a, b) ↔ Q.IsBridge s(f a, f b) := by
  let fd : P.deleteEdges {s(a, b)} ≃g
      Q.deleteEdges {s(f a, f b)} :=
    { toEquiv := f.toEquiv
      map_rel_iff' := by
        intro x y
        simp [f.map_adj_iff] }
  change (¬(P.deleteEdges {s(a, b)}).Reachable a b) ↔
    ¬(Q.deleteEdges {s(f a, f b)}).Reachable (f a) (f b)
  exact not_congr fd.reachable_iff.symm

private theorem reachable_sum_inl_iff {A B : Type*}
    (P : _root_.SimpleGraph A) (Q : _root_.SimpleGraph B) (a b : A) :
    (P ⊕g Q).Reachable (.inl a) (.inl b) ↔ P.Reachable a b := by
  constructor
  · rintro ⟨p⟩
    let pull {s t : A ⊕ B} (p : (P ⊕g Q).Walk s t) :
        ∀ a : A, s = .inl a →
          ∃ b : A, t = .inl b ∧ Nonempty (P.Walk a b) := by
      induction p with
      | nil =>
          intro a ha
          exact ⟨a, ha, ⟨.nil⟩⟩
      | @cons u v t h p ih =>
          intro a ha
          subst u
          cases v with
          | inl a' =>
              have h' : P.Adj a a' := by simpa using h
              obtain ⟨b, hb, ⟨q⟩⟩ := ih a' rfl
              exact ⟨b, hb, ⟨.cons h' q⟩⟩
          | inr y => simp at h
    obtain ⟨b', hb', ⟨q⟩⟩ := pull p a rfl
    have hbb' : b = b' := Sum.inl_injective hb'
    subst b'
    exact ⟨q⟩
  · intro h
    exact h.map (_root_.SimpleGraph.Embedding.sumInl (G := P) (H := Q)).toHom

private theorem isBridge_sum_inl {A B : Type*}
    (P : _root_.SimpleGraph A) (Q : _root_.SimpleGraph B) (a b : A)
    (h : P.IsBridge s(a, b)) :
    (P ⊕g Q).IsBridge s(.inl a, .inl b) := by
  rw [_root_.SimpleGraph.isBridge_iff] at h ⊢
  intro hr
  apply h
  apply (reachable_sum_inl_iff (P.deleteEdges {s(a, b)}) Q a b).mp
  have hdelete :
      (P ⊕g Q).deleteEdges {s(.inl a, .inl b)} =
        P.deleteEdges {s(a, b)} ⊕g Q := by
    ext (x | x) (y | y) <;> simp
  rw [← hdelete]
  exact hr

private theorem isBridge_sum_inr {A B : Type*}
    (P : _root_.SimpleGraph A) (Q : _root_.SimpleGraph B) (a b : B)
    (h : Q.IsBridge s(a, b)) :
    (P ⊕g Q).IsBridge s(.inr a, .inr b) := by
  have hleft : (Q ⊕g P).IsBridge s(.inl a, .inl b) :=
    isBridge_sum_inl Q P a b h
  exact (isBridge_iff_of_iso (_root_.SimpleGraph.Iso.sumComm)
    (.inl a) (.inl b)).mp hleft

/-- A cycle in the left component of a graph sum lifts uniquely enough for
our purposes to a cycle of the same length in that component. -/
theorem exists_cycle_of_sum_inl {A B : Type*}
    (P : _root_.SimpleGraph A) (Q : _root_.SimpleGraph B)
    {a : A} (c : (P ⊕g Q).Walk (.inl a) (.inl a)) (hc : c.IsCycle) :
    ∃ (a' : A) (d : P.Walk a' a'), d.IsCycle ∧ c.length = d.length := by
  classical
  have hsupp : ∀ x ∈ c.support,
      x ∈ Set.range (Sum.inl : A → A ⊕ B) := by
    intro x hx
    cases x with
    | inl x => exact ⟨x, rfl⟩
    | inr y =>
        exact False.elim
          ((_root_.SimpleGraph.not_reachable_sum_inl_inr (G := P) (H := Q) a y)
            ⟨c.takeUntil (.inr y) hx⟩)
  let ci := c.induce (Set.range (Sum.inl : A → A ⊕ B)) hsupp
  let proj : (P ⊕g Q).induce (Set.range (Sum.inl : A → A ⊕ B)) →g P :=
    { toFun := fun x => Classical.choose x.2
      map_rel' := by
        intro x y hxy
        have hx := Classical.choose_spec x.2
        have hy := Classical.choose_spec y.2
        have hxy' : (P ⊕g Q).Adj x.1 y.1 :=
          _root_.SimpleGraph.induce_adj.mp hxy
        rw [← hx, ← hy] at hxy'
        simpa using hxy' }
  have hproj : Function.Injective proj := by
    intro x y hxy
    apply Subtype.ext
    have hx := Classical.choose_spec x.2
    have hy := Classical.choose_spec y.2
    rw [← hx, ← hy]
    exact congrArg Sum.inl hxy
  have hmap_ci :
      ci.map (_root_.SimpleGraph.Embedding.induce
        (G := P ⊕g Q) (Set.range (Sum.inl : A → A ⊕ B))).toHom = c := by
    simp [ci]
  have hci : ci.IsCycle := by
    apply _root_.SimpleGraph.Walk.IsCycle.of_map
    rw [hmap_ci]
    exact hc
  let d := ci.map proj
  have hd : d.IsCycle := hci.map hproj
  have hci_len : ci.length = c.length := by
    calc
      ci.length =
          (ci.map (_root_.SimpleGraph.Embedding.induce
            (G := P ⊕g Q) (Set.range (Sum.inl : A → A ⊕ B))).toHom).length := by
        symm
        apply _root_.SimpleGraph.Walk.length_map
      _ = c.length := congrArg
        (fun w : (P ⊕g Q).Walk (.inl a) (.inl a) => w.length) hmap_ci
  have hd_len : d.length = ci.length := by simp [d]
  exact ⟨proj ⟨Sum.inl a, ⟨a, rfl⟩⟩, d, hd,
    hci_len.symm.trans hd_len.symm⟩

/-- The right-component counterpart of `exists_cycle_of_sum_inl`. -/
theorem exists_cycle_of_sum_inr {A B : Type*}
    (P : _root_.SimpleGraph A) (Q : _root_.SimpleGraph B)
    {b : B} (c : (P ⊕g Q).Walk (.inr b) (.inr b)) (hc : c.IsCycle) :
    ∃ (b' : B) (d : Q.Walk b' b'), d.IsCycle ∧ c.length = d.length := by
  let f : P ⊕g Q ≃g Q ⊕g P := _root_.SimpleGraph.Iso.sumComm
  let c' := c.map f.toHom
  have hc' : c'.IsCycle := hc.map f.injective
  obtain ⟨b', d, hd, hlen⟩ := exists_cycle_of_sum_inl Q P c' hc'
  refine ⟨b', d, hd, ?_⟩
  calc
    c.length = c'.length := by
      symm
      exact _root_.SimpleGraph.Walk.length_map f.toHom c
    _ = d.length := hlen

private theorem cycle_length_dvd_sum_inl {A B : Type*}
    (P : _root_.SimpleGraph A) (Q : _root_.SimpleGraph B) (n : ℕ)
    (hP : ∀ ⦃a : A⦄ (c : P.Walk a a), c.IsCycle → n ∣ c.length)
    {a : A} (c : (P ⊕g Q).Walk (.inl a) (.inl a)) (hc : c.IsCycle) :
    n ∣ c.length := by
  classical
  have hsupp : ∀ x ∈ c.support,
      x ∈ Set.range (Sum.inl : A → A ⊕ B) := by
    intro x hx
    cases x with
    | inl x => exact ⟨x, rfl⟩
    | inr y =>
        exact False.elim
          ((_root_.SimpleGraph.not_reachable_sum_inl_inr (G := P) (H := Q) a y)
            ⟨c.takeUntil (.inr y) hx⟩)
  let ci := c.induce (Set.range (Sum.inl : A → A ⊕ B)) hsupp
  let proj : (P ⊕g Q).induce (Set.range (Sum.inl : A → A ⊕ B)) →g P :=
    { toFun := fun x => Classical.choose x.2
      map_rel' := by
        intro x y hxy
        have hx := Classical.choose_spec x.2
        have hy := Classical.choose_spec y.2
        have hxy' : (P ⊕g Q).Adj x.1 y.1 :=
          _root_.SimpleGraph.induce_adj.mp hxy
        rw [← hx, ← hy] at hxy'
        simpa using hxy' }
  have hproj : Function.Injective proj := by
    intro x y hxy
    apply Subtype.ext
    have hx := Classical.choose_spec x.2
    have hy := Classical.choose_spec y.2
    rw [← hx, ← hy]
    exact congrArg Sum.inl hxy
  have hmap_ci :
      ci.map (_root_.SimpleGraph.Embedding.induce
        (G := P ⊕g Q) (Set.range (Sum.inl : A → A ⊕ B))).toHom = c := by
    simp [ci]
  have hci : ci.IsCycle := by
    apply _root_.SimpleGraph.Walk.IsCycle.of_map
    rw [hmap_ci]
    exact hc
  let q := ci.map proj
  have hq : q.IsCycle := hci.map hproj
  have hci_len : ci.length = c.length := by
    calc
      ci.length =
          (ci.map (_root_.SimpleGraph.Embedding.induce
            (G := P ⊕g Q) (Set.range (Sum.inl : A → A ⊕ B))).toHom).length := by
        symm
        apply _root_.SimpleGraph.Walk.length_map
      _ = c.length := congrArg
        (fun w : (P ⊕g Q).Walk (.inl a) (.inl a) => w.length) hmap_ci
  have hq_len : q.length = ci.length := by simp [q]
  rw [← hci_len, ← hq_len]
  exact hP q hq

private theorem cycle_length_dvd_sum_inr {A B : Type*}
    (P : _root_.SimpleGraph A) (Q : _root_.SimpleGraph B) (n : ℕ)
    (hQ : ∀ ⦃b : B⦄ (c : Q.Walk b b), c.IsCycle → n ∣ c.length)
    {b : B} (c : (P ⊕g Q).Walk (.inr b) (.inr b)) (hc : c.IsCycle) :
    n ∣ c.length := by
  let f : P ⊕g Q ≃g Q ⊕g P := _root_.SimpleGraph.Iso.sumComm
  let c' := c.map f.toHom
  have hc' : c'.IsCycle := hc.map f.injective
  have hdiv := cycle_length_dvd_sum_inl Q P n hQ c' hc'
  rw [← _root_.SimpleGraph.Walk.length_map f.toHom c]
  exact hdiv

/-- The intrinsic bridge condition is preserved by disjoint union. -/
-- ARISTOTLE_FORWARD_TARGET DU2
theorem disjointUnion_bridgeAtEveryEdge (F : TripleSystem V E)
    (G : TripleSystem W D) (hF : F.BridgeAtEveryEdge)
    (hG : G.BridgeAtEveryEdge) :
    (F.disjointUnion G).BridgeAtEveryEdge := by
  intro e
  cases e with
  | inl e =>
      rcases hF e with ⟨x, hxedge, hxbridge⟩
      refine ⟨.inl x, ?_, ?_⟩
      · simpa using hxedge
      · have hsum := isBridge_sum_inl F.levi G.levi
          (.inl x) (.inr e) hxbridge
        have hiso := (isBridge_iff_of_iso (disjointUnionLeviIso F G)
          (.inl (.inl x)) (.inr (.inl e))).mpr hsum
        simpa [disjointUnionLeviIso] using hiso
  | inr e =>
      rcases hG e with ⟨y, hyedge, hybridge⟩
      refine ⟨.inr y, ?_, ?_⟩
      · simpa using hyedge
      · have hsum := isBridge_sum_inr F.levi G.levi
          (.inl y) (.inr e) hybridge
        have hiso := (isBridge_iff_of_iso (disjointUnionLeviIso F G)
          (.inl (.inr y)) (.inr (.inr e))).mpr hsum
        simpa [disjointUnionLeviIso] using hiso

/-- Divisibility by four of every Levi-cycle length is preserved by disjoint
union. -/
-- ARISTOTLE_FORWARD_TARGET DU3
theorem disjointUnion_evenBergeCycles (F : TripleSystem V E)
    (G : TripleSystem W D) (hF : F.EvenBergeCycles)
    (hG : G.EvenBergeCycles) :
    (F.disjointUnion G).EvenBergeCycles := by
  intro z c hc
  let f := disjointUnionLeviIso F G
  let c' := c.map f.toHom
  have hc' : c'.IsCycle := hc.map f.injective
  have hlen : c'.length = c.length := by simp [c']
  rw [← hlen]
  cases z with
  | inl z =>
      cases z with
      | inl x =>
          exact cycle_length_dvd_sum_inl F.levi G.levi 4 hF c' hc'
      | inr y =>
          exact cycle_length_dvd_sum_inr F.levi G.levi 4 hG c' hc'
  | inr z =>
      cases z with
      | inl e =>
          exact cycle_length_dvd_sum_inl F.levi G.levi 4 hF c' hc'
      | inr d =>
          exact cycle_length_dvd_sum_inr F.levi G.levi 4 hG c' hc'

/-- All three intrinsic conditions are preserved by disjoint union. -/
-- ARISTOTLE_FORWARD_TARGET DU4
theorem disjointUnion_intrinsic (F : TripleSystem V E)
    (G : TripleSystem W D) (hF : F.Intrinsic) (hG : G.Intrinsic) :
    (F.disjointUnion G).Intrinsic := by
  exact ⟨disjointUnion_linear F G hF.1 hG.1,
    disjointUnion_bridgeAtEveryEdge F G hF.2.1 hG.2.1,
    disjointUnion_evenBergeCycles F G hF.2.2 hG.2.2⟩

end TripleSystem

/-! ### Upstream module `Erdos593/TripleSystem/ExpansionIntrinsic.lean` -/

/-!
# Intrinsic bridge property of private-vertex expansions

The private point of each expanded edge is a leaf in the Levi graph, so its
incidence with the corresponding hyperedge-node is an actual bridge.
-/

namespace TripleSystem

/-- Every expanded hyperedge has the bridge to its private point. -/
-- ARISTOTLE_TARGET F2
theorem privateVertexExpansion_bridgeAtEveryEdge {V : Type u}
    (G : _root_.SimpleGraph V) :
    (privateVertexExpansion G).BridgeAtEveryEdge := by
  intro e
  let x := PrivateVertexExpansion.privateVertex G e
  have hAdj : (privateVertexExpansion G).levi.Adj (.inl x) (.inr e) := by
    simp [x]
  refine ⟨x, hAdj, ?_⟩
  rw [show s(Sum.inl x, Sum.inr e) = s(Sum.inr e, Sum.inl x) from Sym2.eq_swap]
  apply Erdos593.SimpleGraph.isBridge_of_adj_of_unique_neighbor _ hAdj.symm
  intro w hw
  rcases w with y | f
  · exact (not_levi_adj_point_point (privateVertexExpansion G) hw).elim
  · congr 1
    exact (by simpa [x] using hw : e = f).symm

end TripleSystem

/-! ### Upstream module `Erdos593/TripleSystem/ForwardExpansion.lean` -/

/-!
# Forward properties of private-vertex expansions

The generator side of the finite structural theorem starts with the elementary
intrinsic properties of the private-vertex expansion of a simple graph.
-/

namespace TripleSystem

/-- Distinct expanded graph edges meet in at most one point. -/
-- ARISTOTLE_TARGET F1
theorem privateVertexExpansion_linear {V : Type u}
    (G : _root_.SimpleGraph V) :
    (privateVertexExpansion G).Linear := by
  unfold TripleSystem.Linear
  intro e f x y
  simp [privateVertexExpansion] at *
  cases x <;> cases y <;>
    simp_all +decide [PrivateVertexExpansion.Inc]
  all_goals grind +suggestions

/-- A private point of an expanded edge cannot occur on a cycle in the Levi
graph. -/
-- ARISTOTLE_TARGET F3A
theorem privateVertex_not_mem_cycle_support {V : Type u}
    (G : _root_.SimpleGraph V)
    {z : PrivateVertexExpansion.Point G ⊕ PrivateVertexExpansion.Edge G}
    (c : (privateVertexExpansion G).levi.Walk z z) (hc : c.IsCycle)
    (e : PrivateVertexExpansion.Edge G) :
    Sum.inl (PrivateVertexExpansion.privateVertex G e) ∉ c.support := by
  let x := PrivateVertexExpansion.privateVertex G e
  let v : PrivateVertexExpansion.Point G ⊕
      PrivateVertexExpansion.Edge G := Sum.inl x
  have hAdj : (privateVertexExpansion G).levi.Adj v (.inr e) := by
    simp [v, x]
  have hbridge :
      (privateVertexExpansion G).levi.IsBridge s(v, Sum.inr e) := by
    rw [show s(v, Sum.inr e) = s(Sum.inr e, v) from Sym2.eq_swap]
    apply Erdos593.SimpleGraph.isBridge_of_adj_of_unique_neighbor _ hAdj.symm
    intro w hw
    rcases w with y | f
    · exact (not_levi_adj_point_point (privateVertexExpansion G) hw).elim
    · congr 1
      exact (by simpa [v, x] using hw : e = f).symm
  intro hx
  obtain ⟨a, ha, hxa⟩ :=
    (c.mem_support_iff_exists_mem_edges_of_not_nil hc.not_nil).mp hx
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hxa
  have haw : (privateVertexExpansion G).levi.Adj v w :=
    c.edges_subset_edgeSet ha
  rcases w with y | f
  · exact (not_levi_adj_point_point (privateVertexExpansion G) haw).elim
  · have hef : e = f := by simpa [v, x] using haw
    subst f
    exact hbridge.notMem_edges_of_isCycle hc ha

/-- A private-free core-to-core trail in an expansion Levi graph contracts to
a graph walk of exactly half its length. -/
-- ARISTOTLE_TARGET F3B
theorem exists_graph_walk_of_privateVertexExpansion_walk {V : Type u}
    (G : _root_.SimpleGraph V) {x y : V}
    (p : (privateVertexExpansion G).levi.Walk
      (Sum.inl (PrivateVertexExpansion.core G x))
      (Sum.inl (PrivateVertexExpansion.core G y)))
    (hp : p.IsTrail)
    (hprivate : ∀ e : PrivateVertexExpansion.Edge G,
      Sum.inl (PrivateVertexExpansion.privateVertex G e) ∉ p.support) :
    ∃ q : G.Walk x y, p.length = 2 * q.length := by
  induction hn : p.length using Nat.strongRec generalizing x y with
  | ind n ih =>
      cases p with
      | nil =>
          exact ⟨.nil, by simpa using hn.symm⟩
      | @cons _ w _ hxw p =>
          rcases w with w | e
          · exact (not_levi_adj_point_point
              (privateVertexExpansion G) hxw).elim
          · obtain ⟨w, hew, r, rfl⟩ := p.exists_eq_cons_of_ne (by simp)
            rcases w with w | f
            · rcases w with x' | f
              · have hxe : x ∈ (e : Sym2 V) := by simpa using hxw
                have hx'Inc : (privateVertexExpansion G).Inc
                    (PrivateVertexExpansion.core G x') e := by
                  simpa [PrivateVertexExpansion.core] using hew
                have hx'e : x' ∈ (e : Sym2 V) :=
                  (privateVertexExpansion_inc_core G x' e).mp hx'Inc
                have hxx' : x ≠ x' := by
                  intro h
                  subst x'
                  have hnot :=
                    (_root_.SimpleGraph.Walk.isTrail_cons hxw
                      (_root_.SimpleGraph.Walk.cons hew r)).mp hp |>.2
                  apply hnot
                  rw [_root_.SimpleGraph.Walk.edges_cons]
                  exact List.mem_cons.mpr (Or.inl Sym2.eq_swap)
                have heq : (e : Sym2 V) = s(x, x') :=
                  (Sym2.mem_and_mem_iff hxx').mp ⟨hxe, hx'e⟩
                have hxx'Edge : s(x, x') ∈ G.edgeSet := by
                  rw [← heq]
                  exact e.property
                have hxx'Adj : G.Adj x x' := by
                  simpa using hxx'Edge
                have hrtrail : r.IsTrail :=
                  (_root_.SimpleGraph.Walk.isTrail_cons hew r).mp
                    ((_root_.SimpleGraph.Walk.isTrail_cons hxw
                      (_root_.SimpleGraph.Walk.cons hew r)).mp hp).1 |>.1
                have hrprivate : ∀ d : PrivateVertexExpansion.Edge G,
                    Sum.inl (PrivateVertexExpansion.privateVertex G d) ∉
                      r.support := by
                  intro d hd
                  exact hprivate d (by simp [hd])
                have hr_lt : r.length <
                    (_root_.SimpleGraph.Walk.cons hxw
                      (_root_.SimpleGraph.Walk.cons hew r)).length := by
                  simp
                obtain ⟨q, hq⟩ :=
                  ih r.length (by simpa only [hn] using hr_lt)
                    r hrtrail hrprivate rfl
                refine ⟨q.cons hxx'Adj, ?_⟩
                simp only [_root_.SimpleGraph.Walk.length_cons] at hn ⊢
                omega
              · have hfmem :
                    Sum.inl (PrivateVertexExpansion.privateVertex G f) ∈
                      (_root_.SimpleGraph.Walk.cons hxw
                        (_root_.SimpleGraph.Walk.cons hew r)).support := by
                  simp only [_root_.SimpleGraph.Walk.support_cons, List.mem_cons]
                  exact Or.inr (Or.inr r.start_mem_support)
                exact (hprivate f hfmem).elim
            · exact (not_levi_adj_edge_edge
                (privateVertexExpansion G) hew).elim

/-- The private-vertex expansion of a two-colourable graph has only even
Berge cycles. No finiteness assumption is needed. -/
-- ARISTOTLE_TARGET F3
theorem privateVertexExpansion_evenBergeCycles {V : Type u}
    (G : _root_.SimpleGraph V) (hG : G.Colorable 2) :
    (privateVertexExpansion G).EvenBergeCycles := by
  classical
  intro z c hc
  obtain ⟨x, hx⟩ : ∃ x : V,
      Sum.inl (PrivateVertexExpansion.core G x) ∈ c.support := by
    rcases z with (x | e) | e
    · exact ⟨x, c.start_mem_support⟩
    · exact (privateVertex_not_mem_cycle_support G c hc e
        c.start_mem_support).elim
    · obtain ⟨w, hw, hew⟩ :=
        _root_.SimpleGraph.adj_of_mem_walk_support c hc.not_nil
          c.start_mem_support
      rcases w with (x | f) | f
      · exact ⟨x, hw⟩
      · exact (privateVertex_not_mem_cycle_support G c hc f hw).elim
      · exact (not_levi_adj_edge_edge (privateVertexExpansion G) hew).elim
  let d := c.rotate (Sum.inl (PrivateVertexExpansion.core G x)) hx
  have hdcycle : d.IsCycle := by
    exact hc.rotate hx
  have hdprivate : ∀ e : PrivateVertexExpansion.Edge G,
      Sum.inl (PrivateVertexExpansion.privateVertex G e) ∉ d.support := by
    intro e he
    apply privateVertex_not_mem_cycle_support G c hc e
    exact (c.mem_support_rotate_iff
      (Sum.inl (PrivateVertexExpansion.core G x)) hx).mp he
  obtain ⟨q, hq⟩ :=
    exists_graph_walk_of_privateVertexExpansion_walk G d hdcycle.isTrail
      hdprivate
  have hqeven : Even q.length :=
    (_root_.SimpleGraph.two_colorable_iff_forall_loop_even.mp hG) x q
  obtain ⟨k, hk⟩ := hqeven
  use k
  dsimp only [d] at hq
  simp only [_root_.SimpleGraph.Walk.length_rotate] at hq
  omega

/-- The private-vertex expansion of a two-colourable graph satisfies all three
intrinsic conditions. No finiteness assumption is needed. -/
-- ARISTOTLE_TARGET F4
theorem privateVertexExpansion_intrinsic {V : Type u}
    (G : _root_.SimpleGraph V) (hG : G.Colorable 2) :
    (privateVertexExpansion G).Intrinsic := by
  exact ⟨privateVertexExpansion_linear G,
    privateVertexExpansion_bridgeAtEveryEdge G,
    privateVertexExpansion_evenBergeCycles G hG⟩

end TripleSystem

/-! ### Upstream module `Erdos593/TripleSystem/OnePointAmalgamationIntrinsic.lean` -/

/-!
# Intrinsic conditions under one-point amalgamation

The canonical one-point amalgamation identifies exactly the two selected roots.
This file proves that the intrinsic structural conditions are preserved by that
operation.
-/

namespace TripleSystem.OnePointAmalgamation

variable {V₀ : Type u₀} {E₀ : Type v₀}
variable {V₁ : Type u₁} {E₁ : Type v₁}

private theorem walk_support_in_side_of_start
    {X : Type*} (G : SimpleGraph X) (A B : Set X) (root : X)
    (hinter : A ∩ B ⊆ {root})
    (hadj : ∀ ⦃x y⦄, G.Adj x y →
      (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B))
    {u v : X} (p : G.Walk u v) (hroot : root ∉ p.support)
    (hu : u ∈ A) : ∀ x ∈ p.support, x ∈ A := by
  induction p <;> simp_all +decide [Set.subset_def]
  grind

private theorem rooted_cycle_support_in_one_of_two_sets
    {X : Type*} (G : SimpleGraph X) (A B : Set X) (root : X)
    (hrootA : root ∈ A) (hrootB : root ∈ B)
    (hinter : A ∩ B ⊆ {root})
    (hadj : ∀ ⦃x y⦄, G.Adj x y →
      (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B))
    (c : G.Walk root root) (hc : c.IsCycle) :
    (∀ x ∈ c.support, x ∈ A) ∨ (∀ x ∈ c.support, x ∈ B) := by
  cases c with
  | nil => exact (hc.not_nil (by simp)).elim
  | cons h p =>
      have hpPath : p.IsPath := (SimpleGraph.Walk.cons_isCycle_iff p h).mp hc |>.1
      have hpNonNil : ¬ p.Nil := by
        intro hp
        exact h.ne hp.eq.symm
      have hdecomp : p.dropLast.support ++ [root] = p.support :=
        p.support_dropLast_concat hpNonNil
      have hrootNot : root ∉ p.dropLast.support := by
        intro hr
        have hn := hpPath.support_nodup
        rw [← hdecomp, List.nodup_append] at hn
        exact (hn.2.2 root hr root (by simp)) rfl
      rcases hadj h with hA | hB
      · left
        intro x hx
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hrootA
        · rw [← hdecomp] at hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact walk_support_in_side_of_start G A B root hinter hadj
              p.dropLast hrootNot hA.2 x hx
          · exact hrootA
      · right
        intro x hx
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hrootB
        · rw [← hdecomp] at hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact walk_support_in_side_of_start G B A root
              (by intro x hx; exact hinter ⟨hx.2, hx.1⟩)
              (by intro x y hxy; exact (hadj hxy).symm)
              p.dropLast hrootNot hB.2 x hx
          · exact hrootB

/-- A cycle in a graph obtained by gluing two vertex sets at one root lies
entirely in one of the two sets. -/
theorem cycle_support_in_one_of_two_sets
    {X : Type*} (G : SimpleGraph X) (A B : Set X) (root : X)
    (hrootA : root ∈ A) (hrootB : root ∈ B)
    (hinter : A ∩ B ⊆ {root})
    (hadj : ∀ ⦃x y⦄, G.Adj x y →
      (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B))
    {z : X} (c : G.Walk z z) (hc : c.IsCycle) :
    (∀ x ∈ c.support, x ∈ A) ∨ (∀ x ∈ c.support, x ∈ B) := by
  classical
  by_cases hr : root ∈ c.support
  · let d := c.rotate root hr
    have hd : d.IsCycle := hc.rotate hr
    rcases rooted_cycle_support_in_one_of_two_sets G A B root
        hrootA hrootB hinter hadj d hd with hA | hB
    · left
      intro x hx
      exact hA x ((c.mem_support_rotate_iff root hr).2 hx)
    · right
      intro x hx
      exact hB x ((c.mem_support_rotate_iff root hr).2 hx)
  · cases c with
    | nil => exact (hc.not_nil (by simp)).elim
    | cons h p =>
        rcases hadj h with hA | hB
        · exact Or.inl
            (walk_support_in_side_of_start G A B root hinter hadj
              (.cons h p) hr hA.1)
        · exact Or.inr
            (walk_support_in_side_of_start G B A root
              (by intro x hx; exact hinter ⟨hx.2, hx.1⟩)
              (by intro x y hxy; exact (hadj hxy).symm)
              (.cons h p) hr hB.1)

/-- A cycle supported on the range of a graph embedding lifts to a source
cycle of the same length. -/
theorem cycle_lifts_through_embedding
    {X Y : Type*} {G : SimpleGraph X} {H : SimpleGraph Y}
    (f : G ↪g H) {z : Y} (c : H.Walk z z) (hc : c.IsCycle)
    (hsupp : ∀ y ∈ c.support, y ∈ Set.range f) :
    ∃ (x : X) (d : G.Walk x x), d.IsCycle ∧ c.length = d.length := by
  classical
  let ci := c.induce (Set.range f) hsupp
  let g := f.isoInduceRange
  let d := ci.map g.symm.toHom
  refine ⟨g.symm ⟨z, hsupp z c.start_mem_support⟩, d, ?_, ?_⟩
  · have hmap_ci :
        ci.map (SimpleGraph.Embedding.induce
          (G := H) (Set.range f)).toHom = c := by
      simp [ci]
    have hci : ci.IsCycle := by
      apply SimpleGraph.Walk.IsCycle.of_map
      rw [hmap_ci]
      exact hc
    exact hci.map g.symm.injective
  · have hmap_ci :
        ci.map (SimpleGraph.Embedding.induce
          (G := H) (Set.range f)).toHom = c := by
      simp [ci]
    have hci_len : ci.length = c.length := by
      calc
        ci.length =
            (ci.map (SimpleGraph.Embedding.induce
              (G := H) (Set.range f)).toHom).length := by
          symm
          apply SimpleGraph.Walk.length_map
        _ = c.length := congrArg
          (fun w : H.Walk z z => w.length) hmap_ci
    have hd_len : d.length = ci.length := by simp [d]
    exact hci_len.symm.trans hd_len.symm

/-- The canonical embedding of the left factor's Levi graph into the
amalgamated Levi graph. -/
def leftLeviEmbedding
    (F₀ : TripleSystem V₀ E₀) (F₁ : TripleSystem V₁ E₁)
    (r₀ : V₀) (r₁ : V₁) :
    F₀.levi ↪g (amalgam F₀ F₁ r₀ r₁).levi where
  toFun
    | .inl x => .inl (left r₀ r₁ x)
    | .inr e => .inr (.inl e)
  inj' := by
    rintro (x | e) (y | f) h <;> simp_all
  map_rel_iff' := by
    rintro (x | e) (y | f)
    · change (amalgam F₀ F₁ r₀ r₁).levi.Adj (.inl (left r₀ r₁ x)) (.inl (left r₀ r₁ y)) ↔ _
      simp [amalgam]
    · change (amalgam F₀ F₁ r₀ r₁).levi.Adj (.inl (left r₀ r₁ x)) (.inr (.inl f)) ↔ _
      simp [amalgam]
    · change (amalgam F₀ F₁ r₀ r₁).levi.Adj (.inr (.inl e)) (.inl (left r₀ r₁ y)) ↔ _
      simp [amalgam]
    · change (amalgam F₀ F₁ r₀ r₁).levi.Adj (.inr (.inl e)) (.inr (.inl f)) ↔ _
      simp [amalgam]

/-- The canonical embedding of the right factor's Levi graph into the
amalgamated Levi graph. -/
def rightLeviEmbedding
    (F₀ : TripleSystem V₀ E₀) (F₁ : TripleSystem V₁ E₁)
    (r₀ : V₀) (r₁ : V₁) :
    F₁.levi ↪g (amalgam F₀ F₁ r₀ r₁).levi where
  toFun
    | .inl y => .inl (right r₀ r₁ y)
    | .inr e => .inr (.inr e)
  inj' := by
    rintro (x | e) (y | f) h <;> simp_all
  map_rel_iff' := by
    rintro (x | e) (y | f)
    · change (amalgam F₀ F₁ r₀ r₁).levi.Adj (.inl (right r₀ r₁ x)) (.inl (right r₀ r₁ y)) ↔ _
      simp [amalgam]
    · change (amalgam F₀ F₁ r₀ r₁).levi.Adj (.inl (right r₀ r₁ x)) (.inr (.inr f)) ↔ _
      simp [amalgam]
    · change (amalgam F₀ F₁ r₀ r₁).levi.Adj (.inr (.inr e)) (.inl (right r₀ r₁ y)) ↔ _
      simp [amalgam]
    · change (amalgam F₀ F₁ r₀ r₁).levi.Adj (.inr (.inr e)) (.inr (.inr f)) ↔ _
      simp [amalgam]

/-- One-point amalgamation preserves linearity. -/
theorem amalgam_linear
    (F₀ : TripleSystem V₀ E₀) (F₁ : TripleSystem V₁ E₁)
    (r₀ : V₀) (r₁ : V₁) (h₀ : F₀.Linear) (h₁ : F₁.Linear) :
    (amalgam F₀ F₁ r₀ r₁).Linear := by
  rw [TripleSystem.linear_iff_pairwise_inter_subsingleton]
  intro e f hef
  cases e with
  | inl e =>
      cases f with
      | inl f =>
          intro q hq q' hq'
          rcases hq.1 with ⟨x, hxe, hxq⟩
          rcases hq.2 with ⟨y, hyf, hyq⟩
          rcases hq'.1 with ⟨x', hx'e, hx'q⟩
          rcases hq'.2 with ⟨y', hy'f, hy'q⟩
          have hxy : x = y :=
            left_injective r₀ r₁ (hxq.trans hyq.symm)
          have hxy' : x' = y' :=
            left_injective r₀ r₁ (hx'q.trans hy'q.symm)
          subst y
          subst y'
          have he_ne_f : e ≠ f := by
            intro h
            exact hef (congrArg Sum.inl h)
          have hxx' : x = x' := h₀ he_ne_f hxe hyf hx'e hy'f
          exact hxq.symm.trans ((congrArg (left r₀ r₁) hxx').trans hx'q)
      | inr f =>
          exact cross_image_inter_subsingleton r₀ r₁
            (F₀.edgeSet e) (F₁.edgeSet f)
  | inr e =>
      cases f with
      | inl f =>
          intro q hq q' hq'
          exact cross_image_inter_subsingleton r₀ r₁
            (F₀.edgeSet f) (F₁.edgeSet e) ⟨hq.2, hq.1⟩ ⟨hq'.2, hq'.1⟩
      | inr f =>
          intro q hq q' hq'
          rcases hq.1 with ⟨x, hxe, hxq⟩
          rcases hq.2 with ⟨y, hyf, hyq⟩
          rcases hq'.1 with ⟨x', hx'e, hx'q⟩
          rcases hq'.2 with ⟨y', hy'f, hy'q⟩
          have hxy : x = y :=
            right_injective r₀ r₁ (hxq.trans hyq.symm)
          have hxy' : x' = y' :=
            right_injective r₀ r₁ (hx'q.trans hy'q.symm)
          subst y
          subst y'
          have he_ne_f : e ≠ f := by
            intro h
            exact hef (congrArg Sum.inr h)
          have hxx' : x = x' := h₁ he_ne_f hxe hyf hx'e hy'f
          exact hxq.symm.trans ((congrArg (right r₀ r₁) hxx').trans hx'q)

/-- An actual bridge from the left Levi factor remains an actual bridge after
attaching the right factor at one point. -/
theorem left_bridge_mem_amalgam
    (F₀ : TripleSystem V₀ E₀) (F₁ : TripleSystem V₁ E₁)
    (r₀ : V₀) (r₁ : V₁) {x : V₀} {e : E₀}
    (h : s(Sum.inl x, Sum.inr e) ∈ SimpleGraph.bridgeEdges F₀.levi) :
    s(Sum.inl (left r₀ r₁ x), Sum.inr (Sum.inl e)) ∈
      SimpleGraph.bridgeEdges (amalgam F₀ F₁ r₀ r₁).levi := by
  let pp : Vertex r₀ r₁ → V₀ := lift r₀ r₁ id (fun _ => r₀) rfl
  let p : (Vertex r₀ r₁ ⊕ Edge E₀ E₁) → (V₀ ⊕ E₀)
    | .inl q => .inl (pp q)
    | .inr (.inl f) => .inr f
    | .inr (.inr _) => .inl r₀
  have hp_left (y : V₀) : p (.inl (left r₀ r₁ y)) = .inl y := by
    rfl
  have hp_right (y : V₁) : p (.inl (right r₀ r₁ y)) = .inl r₀ := by
    rfl
  have hpoint_left (q : Vertex r₀ r₁) (f : E₀)
      (hqf : ((amalgam F₀ F₁ r₀ r₁).levi.deleteEdges
        {s(Sum.inl (left r₀ r₁ x), Sum.inr (Sum.inl e))}).Adj
          (.inl q) (.inr (.inl f))) :
      (F₀.levi.deleteEdges {s(Sum.inl x, Sum.inr e)}).Adj
          (p (.inl q)) (p (.inr (.inl f))) := by
    rw [_root_.SimpleGraph.deleteEdges_adj] at hqf ⊢
    rw [TripleSystem.levi_adj_point_edge] at hqf ⊢
    have hi := hqf.1
    change q ∈ left r₀ r₁ '' F₀.edgeSet f at hi
    rcases hi with ⟨y, hy, rfl⟩
    refine ⟨hy, ?_⟩
    intro heq
    apply hqf.2
    simpa [p, pp, Sym2.eq_iff] using heq
  have hpoint_right (q : Vertex r₀ r₁) (f : E₁)
      (hqf : ((amalgam F₀ F₁ r₀ r₁).levi.deleteEdges
        {s(Sum.inl (left r₀ r₁ x), Sum.inr (Sum.inl e))}).Adj
          (.inl q) (.inr (.inr f))) :
      p (.inl q) = p (.inr (.inr f)) := by
    rw [_root_.SimpleGraph.deleteEdges_adj,
      TripleSystem.levi_adj_point_edge] at hqf
    have hi := hqf.1
    change q ∈ right r₀ r₁ '' F₁.edgeSet f at hi
    rcases hi with ⟨y, hy, rfl⟩
    rfl
  have hstep : ∀ {a b},
      ((amalgam F₀ F₁ r₀ r₁).levi.deleteEdges
        {s(Sum.inl (left r₀ r₁ x), Sum.inr (Sum.inl e))}).Adj a b →
      (F₀.levi.deleteEdges {s(Sum.inl x, Sum.inr e)}).Adj (p a) (p b) ∨
        p a = p b := by
    intro a b hab
    rcases a with q | (f | f) <;> rcases b with q' | (g | g)
    · exact False.elim (TripleSystem.not_levi_adj_point_point
        (F := amalgam F₀ F₁ r₀ r₁)
        (((amalgam F₀ F₁ r₀ r₁).levi.deleteEdges_le _) hab))
    · exact Or.inl (hpoint_left q g hab)
    · exact Or.inr (hpoint_right q g hab)
    · have hr := hpoint_left q' f
          (((amalgam F₀ F₁ r₀ r₁).levi.deleteEdges _).adj_comm _ _ |>.mp hab)
      exact Or.inl ((F₀.levi.deleteEdges _).adj_comm _ _ |>.mp hr)
    · exact False.elim (TripleSystem.not_levi_adj_edge_edge
        (F := amalgam F₀ F₁ r₀ r₁)
        (((amalgam F₀ F₁ r₀ r₁).levi.deleteEdges_le _) hab))
    · exact False.elim (TripleSystem.not_levi_adj_edge_edge
        (F := amalgam F₀ F₁ r₀ r₁)
        (((amalgam F₀ F₁ r₀ r₁).levi.deleteEdges_le _) hab))
    · exact Or.inr (hpoint_right q' f
        (((amalgam F₀ F₁ r₀ r₁).levi.deleteEdges _).adj_comm _ _ |>.mp hab)).symm
    · exact False.elim (TripleSystem.not_levi_adj_edge_edge
        (F := amalgam F₀ F₁ r₀ r₁)
        (((amalgam F₀ F₁ r₀ r₁).levi.deleteEdges_le _) hab))
    · exact False.elim (TripleSystem.not_levi_adj_edge_edge
        (F := amalgam F₀ F₁ r₀ r₁)
        (((amalgam F₀ F₁ r₀ r₁).levi.deleteEdges_le _) hab))
  change F₀.levi.Adj (.inl x) (.inr e) ∧
    F₀.levi.IsBridge s(Sum.inl x, Sum.inr e) at h
  change (amalgam F₀ F₁ r₀ r₁).levi.Adj
      (.inl (left r₀ r₁ x)) (.inr (.inl e)) ∧
    (amalgam F₀ F₁ r₀ r₁).levi.IsBridge
      s(Sum.inl (left r₀ r₁ x), Sum.inr (Sum.inl e))
  constructor
  · rw [TripleSystem.levi_adj_point_edge] at h ⊢
    exact (inc_left_left_iff F₀ F₁ r₀ r₁ x e).mpr h.1
  · rw [_root_.SimpleGraph.isBridge_iff] at h ⊢
    intro hab
    apply h.2
    rw [_root_.SimpleGraph.reachable_eq_reflTransGen] at hab ⊢
    have hmap : ∀ {a b}, Relation.ReflTransGen
        ((amalgam F₀ F₁ r₀ r₁).levi.deleteEdges
          {s(Sum.inl (left r₀ r₁ x), Sum.inr (Sum.inl e))}).Adj a b →
        Relation.ReflTransGen (F₀.levi.deleteEdges
          {s(Sum.inl x, Sum.inr e)}).Adj (p a) (p b) := by
      intro a b hr
      induction hr with
      | refl => exact .refl
      | tail hr hadj ih =>
          rcases hstep hadj with hs | heq
          · exact ih.tail hs
          · simpa [heq] using ih
    simpa [hp_left, p] using hmap hab

/-- An actual bridge from the right Levi factor remains an actual bridge after
attaching the left factor at one point. -/
theorem right_bridge_mem_amalgam
    (F₀ : TripleSystem V₀ E₀) (F₁ : TripleSystem V₁ E₁)
    (r₀ : V₀) (r₁ : V₁) {y : V₁} {e : E₁}
    (h : s(Sum.inl y, Sum.inr e) ∈ SimpleGraph.bridgeEdges F₁.levi) :
    s(Sum.inl (right r₀ r₁ y), Sum.inr (Sum.inr e)) ∈
      SimpleGraph.bridgeEdges (amalgam F₀ F₁ r₀ r₁).levi := by
  let pp : Vertex r₀ r₁ → V₁ := lift r₀ r₁ (fun _ => r₁) id rfl
  let p : (Vertex r₀ r₁ ⊕ Edge E₀ E₁) → (V₁ ⊕ E₁)
    | .inl q => .inl (pp q)
    | .inr (.inl _) => .inl r₁
    | .inr (.inr f) => .inr f
  have hp_left (x : V₀) : p (.inl (left r₀ r₁ x)) = .inl r₁ := by
    rfl
  have hp_right (x : V₁) : p (.inl (right r₀ r₁ x)) = .inl x := by
    rfl
  have hpoint_right (q : Vertex r₀ r₁) (f : E₁)
      (hqf : ((amalgam F₀ F₁ r₀ r₁).levi.deleteEdges
        {s(Sum.inl (right r₀ r₁ y), Sum.inr (Sum.inr e))}).Adj
          (.inl q) (.inr (.inr f))) :
      (F₁.levi.deleteEdges {s(Sum.inl y, Sum.inr e)}).Adj
          (p (.inl q)) (p (.inr (.inr f))) := by
    rw [_root_.SimpleGraph.deleteEdges_adj] at hqf ⊢
    rw [TripleSystem.levi_adj_point_edge] at hqf ⊢
    have hi := hqf.1
    change q ∈ right r₀ r₁ '' F₁.edgeSet f at hi
    rcases hi with ⟨x, hx, rfl⟩
    refine ⟨hx, ?_⟩
    intro heq
    apply hqf.2
    simpa [p, pp, Sym2.eq_iff] using heq
  have hpoint_left (q : Vertex r₀ r₁) (f : E₀)
      (hqf : ((amalgam F₀ F₁ r₀ r₁).levi.deleteEdges
        {s(Sum.inl (right r₀ r₁ y), Sum.inr (Sum.inr e))}).Adj
          (.inl q) (.inr (.inl f))) :
      p (.inl q) = p (.inr (.inl f)) := by
    rw [_root_.SimpleGraph.deleteEdges_adj,
      TripleSystem.levi_adj_point_edge] at hqf
    have hi := hqf.1
    change q ∈ left r₀ r₁ '' F₀.edgeSet f at hi
    rcases hi with ⟨x, hx, rfl⟩
    rfl
  have hstep : ∀ {a b},
      ((amalgam F₀ F₁ r₀ r₁).levi.deleteEdges
        {s(Sum.inl (right r₀ r₁ y), Sum.inr (Sum.inr e))}).Adj a b →
      (F₁.levi.deleteEdges {s(Sum.inl y, Sum.inr e)}).Adj (p a) (p b) ∨
        p a = p b := by
    intro a b hab
    rcases a with q | (f | f) <;> rcases b with q' | (g | g)
    · exact False.elim (TripleSystem.not_levi_adj_point_point
        (F := amalgam F₀ F₁ r₀ r₁)
        (((amalgam F₀ F₁ r₀ r₁).levi.deleteEdges_le _) hab))
    · exact Or.inr (hpoint_left q g hab)
    · exact Or.inl (hpoint_right q g hab)
    · exact Or.inr (hpoint_left q' f
        (((amalgam F₀ F₁ r₀ r₁).levi.deleteEdges _).adj_comm _ _ |>.mp hab)).symm
    · exact False.elim (TripleSystem.not_levi_adj_edge_edge
        (F := amalgam F₀ F₁ r₀ r₁)
        (((amalgam F₀ F₁ r₀ r₁).levi.deleteEdges_le _) hab))
    · exact False.elim (TripleSystem.not_levi_adj_edge_edge
        (F := amalgam F₀ F₁ r₀ r₁)
        (((amalgam F₀ F₁ r₀ r₁).levi.deleteEdges_le _) hab))
    · have hr := hpoint_right q' f
          (((amalgam F₀ F₁ r₀ r₁).levi.deleteEdges _).adj_comm _ _ |>.mp hab)
      exact Or.inl ((F₁.levi.deleteEdges _).adj_comm _ _ |>.mp hr)
    · exact False.elim (TripleSystem.not_levi_adj_edge_edge
        (F := amalgam F₀ F₁ r₀ r₁)
        (((amalgam F₀ F₁ r₀ r₁).levi.deleteEdges_le _) hab))
    · exact False.elim (TripleSystem.not_levi_adj_edge_edge
        (F := amalgam F₀ F₁ r₀ r₁)
        (((amalgam F₀ F₁ r₀ r₁).levi.deleteEdges_le _) hab))
  change F₁.levi.Adj (.inl y) (.inr e) ∧
    F₁.levi.IsBridge s(Sum.inl y, Sum.inr e) at h
  change (amalgam F₀ F₁ r₀ r₁).levi.Adj
      (.inl (right r₀ r₁ y)) (.inr (.inr e)) ∧
    (amalgam F₀ F₁ r₀ r₁).levi.IsBridge
      s(Sum.inl (right r₀ r₁ y), Sum.inr (Sum.inr e))
  constructor
  · rw [TripleSystem.levi_adj_point_edge] at h ⊢
    exact (inc_right_right_iff F₀ F₁ r₀ r₁ y e).mpr h.1
  · rw [_root_.SimpleGraph.isBridge_iff] at h ⊢
    intro hab
    apply h.2
    rw [_root_.SimpleGraph.reachable_eq_reflTransGen] at hab ⊢
    have hmap : ∀ {a b}, Relation.ReflTransGen
        ((amalgam F₀ F₁ r₀ r₁).levi.deleteEdges
          {s(Sum.inl (right r₀ r₁ y), Sum.inr (Sum.inr e))}).Adj a b →
        Relation.ReflTransGen (F₁.levi.deleteEdges
          {s(Sum.inl y, Sum.inr e)}).Adj (p a) (p b) := by
      intro a b hr
      induction hr with
      | refl => exact .refl
      | tail hr hadj ih =>
          rcases hstep hadj with hs | heq
          · exact ih.tail hs
          · simpa [heq] using ih
    simpa [hp_right, p] using hmap hab

/-- The intrinsic bridge condition is preserved by one-point amalgamation. -/
theorem amalgam_bridgeAtEveryEdge
    (F₀ : TripleSystem V₀ E₀) (F₁ : TripleSystem V₁ E₁)
    (r₀ : V₀) (r₁ : V₁)
    (h₀ : F₀.BridgeAtEveryEdge) (h₁ : F₁.BridgeAtEveryEdge) :
    (amalgam F₀ F₁ r₀ r₁).BridgeAtEveryEdge := by
  intro e
  cases e with
  | inl e =>
      rcases h₀ e with ⟨x, hx⟩
      exact ⟨left r₀ r₁ x, left_bridge_mem_amalgam F₀ F₁ r₀ r₁ hx⟩
  | inr e =>
      rcases h₁ e with ⟨y, hy⟩
      exact ⟨right r₀ r₁ y, right_bridge_mem_amalgam F₀ F₁ r₀ r₁ hy⟩

/-- Divisibility by four of every Levi-cycle length is preserved by one-point
amalgamation. -/
theorem amalgam_evenBergeCycles
    (F₀ : TripleSystem V₀ E₀) (F₁ : TripleSystem V₁ E₁)
    (r₀ : V₀) (r₁ : V₁)
    (h₀ : F₀.EvenBergeCycles) (h₁ : F₁.EvenBergeCycles) :
    (amalgam F₀ F₁ r₀ r₁).EvenBergeCycles := by
  intro z c hc
  let f₀ := leftLeviEmbedding F₀ F₁ r₀ r₁
  let f₁ := rightLeviEmbedding F₀ F₁ r₀ r₁
  let A : Set (Vertex r₀ r₁ ⊕ Edge E₀ E₁) := Set.range f₀
  let B : Set (Vertex r₀ r₁ ⊕ Edge E₀ E₁) := Set.range f₁
  let root : Vertex r₀ r₁ ⊕ Edge E₀ E₁ := .inl (left r₀ r₁ r₀)
  have hrootA : root ∈ A := by
    exact ⟨.inl r₀, rfl⟩
  have hrootB : root ∈ B := by
    refine ⟨.inl r₁, ?_⟩
    exact congrArg Sum.inl (root_eq r₀ r₁).symm
  have hinter : A ∩ B ⊆ {root} := by
    rintro w ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
    rcases a with x | e <;> rcases b with y | f
    · replace hb : (Sum.inl (right r₀ r₁ y) : Vertex r₀ r₁ ⊕ Edge E₀ E₁) = .inl (left r₀ r₁ x) := hb
      change (Sum.inl (left r₀ r₁ x) : Vertex r₀ r₁ ⊕ Edge E₀ E₁) = .inl (left r₀ r₁ r₀)
      simp at hb ⊢
      aesop
    · replace hb : (Sum.inr (.inr f) : Vertex r₀ r₁ ⊕ Edge E₀ E₁) = .inl (left r₀ r₁ x) := hb
      simp at hb
    · replace hb : (Sum.inl (right r₀ r₁ y) : Vertex r₀ r₁ ⊕ Edge E₀ E₁) = .inr (.inl e) := hb
      simp at hb
    · replace hb : (Sum.inr (.inr f) : Vertex r₀ r₁ ⊕ Edge E₀ E₁) = .inr (.inl e) := hb
      simp at hb
  have hadj : ∀ ⦃a b⦄, (amalgam F₀ F₁ r₀ r₁).levi.Adj a b →
      (a ∈ A ∧ b ∈ A) ∨ (a ∈ B ∧ b ∈ B) := by
    intro a b hab
    rcases a with q | (e | e)
    · rcases b with q' | (f | f)
      · exact ((amalgam F₀ F₁ r₀ r₁).not_levi_adj_point_point hab).elim
      · have hi := (amalgam F₀ F₁ r₀ r₁).levi_adj_point_edge.mp hab
        change q ∈ left r₀ r₁ '' F₀.edgeSet f at hi
        rcases hi with ⟨x, hx, rfl⟩
        exact Or.inl ⟨⟨.inl x, rfl⟩, ⟨.inr f, rfl⟩⟩
      · have hi := (amalgam F₀ F₁ r₀ r₁).levi_adj_point_edge.mp hab
        change q ∈ right r₀ r₁ '' F₁.edgeSet f at hi
        rcases hi with ⟨y, hy, rfl⟩
        exact Or.inr ⟨⟨.inl y, rfl⟩, ⟨.inr f, rfl⟩⟩
    · rcases b with q' | (f | f)
      · have hi := (amalgam F₀ F₁ r₀ r₁).levi_adj_edge_point.mp hab
        change q' ∈ left r₀ r₁ '' F₀.edgeSet e at hi
        rcases hi with ⟨x, hx, rfl⟩
        exact Or.inl ⟨⟨.inr e, rfl⟩, ⟨.inl x, rfl⟩⟩
      · exact ((amalgam F₀ F₁ r₀ r₁).not_levi_adj_edge_edge hab).elim
      · exact ((amalgam F₀ F₁ r₀ r₁).not_levi_adj_edge_edge hab).elim
    · rcases b with q' | (f | f)
      · have hi := (amalgam F₀ F₁ r₀ r₁).levi_adj_edge_point.mp hab
        change q' ∈ right r₀ r₁ '' F₁.edgeSet e at hi
        rcases hi with ⟨y, hy, rfl⟩
        exact Or.inr ⟨⟨.inr e, rfl⟩, ⟨.inl y, rfl⟩⟩
      · exact ((amalgam F₀ F₁ r₀ r₁).not_levi_adj_edge_edge hab).elim
      · exact ((amalgam F₀ F₁ r₀ r₁).not_levi_adj_edge_edge hab).elim
  rcases cycle_support_in_one_of_two_sets
      (amalgam F₀ F₁ r₀ r₁).levi A B root
      hrootA hrootB hinter hadj c hc with hsupp | hsupp
  · rcases cycle_lifts_through_embedding f₀ c hc hsupp with ⟨x, d, hd, hlen⟩
    rw [hlen]
    exact h₀ d hd
  · rcases cycle_lifts_through_embedding f₁ c hc hsupp with ⟨y, d, hd, hlen⟩
    rw [hlen]
    exact h₁ d hd

/-- All three intrinsic conditions are preserved by one-point amalgamation. -/
theorem amalgam_intrinsic
    (F₀ : TripleSystem V₀ E₀) (F₁ : TripleSystem V₁ E₁)
    (r₀ : V₀) (r₁ : V₁) (h₀ : F₀.Intrinsic) (h₁ : F₁.Intrinsic) :
    (amalgam F₀ F₁ r₀ r₁).Intrinsic := by
  exact ⟨amalgam_linear F₀ F₁ r₀ r₁ h₀.1 h₁.1,
    amalgam_bridgeAtEveryEdge F₀ F₁ r₀ r₁ h₀.2.1 h₁.2.1,
    amalgam_evenBergeCycles F₀ F₁ r₀ r₁ h₀.2.2 h₁.2.2⟩

end TripleSystem.OnePointAmalgamation
/-! ### Upstream module `Erdos593/TripleSystem/ConstructiveForward.lean` -/

/-!
# Constructive systems satisfy the intrinsic conditions

This is the structural-induction endpoint for the forward half of the finite
classification.
-/

namespace TripleSystem

/-- Every system in the finite constructive class is linear, has an incident
Levi bridge at every hyperedge-node, and has only even Berge cycles. -/
theorem Constructible.intrinsic {V E : Type w}
    {F : TripleSystem V E} (h : Constructible F) : F.Intrinsic := by
  induction h with
  | ofEdgeless V =>
      exact edgeless_intrinsic V
  | ofExpansion G hG =>
      exact privateVertexExpansion_intrinsic G hG
  | disjointUnion hF hG ihF ihG =>
      exact disjointUnion_intrinsic _ _ ihF ihG
  | amalgam h₀ h₁ r₀ r₁ ih₀ ih₁ =>
      exact OnePointAmalgamation.amalgam_intrinsic _ _ r₀ r₁ ih₀ ih₁
  | ofIso hF f ihF =>
      exact (f.intrinsic_iff).mp ihF

end TripleSystem
/-! ### Upstream module `Erdos593/TripleSystem/SingleEdgePiece.lean` -/

/-!
# Canonical one-edge pieces

Hyperedge-nodes isolated after bridge deletion still contribute a one-edge
piece.  This module packages the edge as a triple system on its three incident
points and embeds that piece back into the ambient system.
-/

namespace TripleSystem

variable {V : Type u} {E : Type v} (F : TripleSystem V E)

/-- A universe-polymorphic singleton edge-index type.  Keeping this in the
vertex universe lets a one-edge piece participate in the universe-uniform
constructive class. -/
abbrev SingleEdgeIndex : Type u := ULift.{u} Unit

/-- The one-edge subsystem carried by a selected hyperedge. -/
def singleEdgePiece (e : E) :
    TripleSystem (F.edgeSet e) SingleEdgeIndex where
  Inc _ _ := True
  edge_ncard := by
    intro d
    rw [show {x : F.edgeSet e | True} =
        {x : F.edgeSet e | (x.1 : V) ∈ (Set.univ : Set V)} by simp]
    rw [Set.ncard_subtype]
    simpa using F.edge_ncard e
  simple := by
    intro a b _
    exact Subsingleton.elim a b

end TripleSystem
/-! ### Upstream module `Erdos593/TripleSystem/SingleEdgePieceConstructible.lean` -/

/-!
# Constructibility of canonical one-edge pieces

An isolated hyperedge-node left by deleting all Levi bridges contributes one
triple, even though it contributes no edge to the contracted ordinary graph.
This file identifies that triple with the private-vertex expansion of the
canonical graph `K₂`, and identifies it with the exact one-edge restriction
of the ambient triple system.
-/

namespace TripleSystem

/-- A universe-polymorphic two-element vertex type. -/
abbrev OneEdgeVertex : Type w := ULift.{w} (Fin 2)

/-- The canonical graph `K₂`, used to generate a single triple. -/
abbrev oneEdgeGraph : _root_.SimpleGraph (OneEdgeVertex.{w}) :=
  _root_.SimpleGraph.completeGraph OneEdgeVertex

/-- The unique edge of `oneEdgeGraph`. -/
def oneEdgeGraphEdge : oneEdgeGraph.{w}.edgeSet :=
  ⟨s(ULift.up 0, ULift.up 1), by simp [oneEdgeGraph]⟩

/-- Every edge of `oneEdgeGraph` is its displayed edge. -/
theorem oneEdgeGraph_edge_eq (a : oneEdgeGraph.{w}.edgeSet) :
    a = oneEdgeGraphEdge.{w} := by
  apply Subtype.ext
  rcases a with ⟨a, ha⟩
  induction a using Sym2.inductionOn with
  | _ x y =>
      change x ≠ y at ha
      rcases x with ⟨x⟩
      rcases y with ⟨y⟩
      fin_cases x <;> fin_cases y
      · exact (ha rfl).elim
      · rfl
      · simp [oneEdgeGraphEdge]
      · exact (ha rfl).elim

/-- Every point of the expansion of `K₂` is incident with its unique
expanded edge. -/
theorem oneEdgeExpansion_inc
    (p : PrivateVertexExpansion.Point oneEdgeGraph.{w})
    (a : PrivateVertexExpansion.Edge oneEdgeGraph.{w}) :
    (privateVertexExpansion oneEdgeGraph.{w}).Inc p a := by
  have ha : a = oneEdgeGraphEdge.{w} := oneEdgeGraph_edge_eq a
  subst a
  rcases p with x | b
  · change x ∈ (s(ULift.up 0, ULift.up 1) : Sym2 OneEdgeVertex)
    rcases x with ⟨x⟩
    fin_cases x <;> simp
  · change b = oneEdgeGraphEdge.{w}
    exact oneEdgeGraph_edge_eq b

/-- The canonical two-colouring of `K₂`. -/
theorem oneEdgeGraph_colorable_two : oneEdgeGraph.{w}.Colorable 2 := by
  refine ⟨_root_.SimpleGraph.Coloring.mk (fun x => x.down) ?_⟩
  intro x y hxy h
  apply hxy
  apply ULift.ext
  exact h

/-- The expansion of `K₂` has three points. -/
theorem oneEdgeExpansion_vertex_card :
    Fintype.card (PrivateVertexExpansion.Point oneEdgeGraph.{w}) = 3 := by
  have hedge : Fintype.card oneEdgeGraph.{w}.edgeSet = 1 := by
    let : Unique oneEdgeGraph.{w}.edgeSet :=
      { default := oneEdgeGraphEdge.{w}
        uniq := oneEdgeGraph_edge_eq }
    exact Fintype.card_unique
  simp only [PrivateVertexExpansion.Point, PrivateVertexExpansion.CoreVertex,
    PrivateVertexExpansion.PrivateVertex, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_ulift, hedge]

/-- The expansion of `K₂` has one edge. -/
theorem oneEdgeExpansion_edge_card :
    Fintype.card (PrivateVertexExpansion.Edge oneEdgeGraph.{w}) = 1 := by
  let : Unique oneEdgeGraph.{w}.edgeSet :=
    { default := oneEdgeGraphEdge.{w}
      uniq := oneEdgeGraph_edge_eq }
  exact Fintype.card_unique

noncomputable section

variable {V : Type u} {E : Type u} (F : TripleSystem V E)

/-- An arbitrary bijection is incidence-preserving here because both systems
have one edge and every point lies on it. -/
noncomputable def oneEdgeExpansionSingleEdgePieceIso [Fintype V] (e : E) :
    Iso (privateVertexExpansion oneEdgeGraph.{u}) (F.singleEdgePiece e) := by
  letI : Fintype (F.edgeSet e) := Fintype.ofFinite _
  exact
    { vertexEquiv := Fintype.equivOfCardEq (by
        rw [oneEdgeExpansion_vertex_card, Set.fintypeCard_eq_ncard]
        exact (F.edge_ncard e).symm)
      edgeEquiv := Fintype.equivOfCardEq (by
        rw [oneEdgeExpansion_edge_card]
        simp [SingleEdgeIndex])
      map_inc_iff := by
        intro p a
        constructor
        · intro _
          trivial
        · intro _
          exact oneEdgeExpansion_inc p a }

/-- Every canonical one-edge piece belongs to the constructive class. -/
theorem singleEdgePiece_constructible [Fintype V] (e : E) :
    Constructible (F.singleEdgePiece e) := by
  have hExpansion : Constructible
      (privateVertexExpansion oneEdgeGraph.{u}) :=
    Constructible.ofExpansion oneEdgeGraph.{u} oneEdgeGraph_colorable_two
  exact Constructible.ofIso hExpansion
    (oneEdgeExpansionSingleEdgePieceIso F e)

/-- The points on the selected edge are exactly the support of the singleton
edge-index set. -/
def singleEdgePieceRestrictionVertexEquiv (e : E) :
    F.edgeSet e ≃ F.EdgeSupport ({e} : Set E) where
  toFun x := ⟨x.1, e, Set.mem_singleton e, x.2⟩
  invFun x := ⟨x.1, by
    rcases x.2 with ⟨f, hf, hxf⟩
    have hfe : f = e := Set.mem_singleton_iff.mp hf
    subst f
    exact hxf⟩
  left_inv x := by
    apply Subtype.ext
    rfl
  right_inv x := by
    apply Subtype.ext
    rfl

/-- The unique edge index of a one-edge piece corresponds to the selected
ambient edge. -/
def singleEdgePieceRestrictionEdgeEquiv (e : E) :
    SingleEdgeIndex.{u} ≃ ({e} : Set E) where
  toFun _ := ⟨e, Set.mem_singleton e⟩
  invFun _ := ULift.up ()
  left_inv x := Subsingleton.elim _ _
  right_inv x := by
    apply Subtype.ext
    exact (Set.mem_singleton_iff.mp x.2).symm

/-- The canonical one-edge piece is exactly the ambient restriction to that
single edge. -/
def singleEdgePieceRestrictionIso (e : E) :
    Iso (F.singleEdgePiece e) (F.edgeRestriction ({e} : Set E)) where
  vertexEquiv := singleEdgePieceRestrictionVertexEquiv F e
  edgeEquiv := singleEdgePieceRestrictionEdgeEquiv e
  map_inc_iff := by
    intro x d
    constructor
    · intro _
      exact x.2
    · intro _
      trivial

/-- Every exact singleton-edge restriction belongs to the constructive
class. -/
theorem singletonEdgeRestriction_constructible [Fintype V] (e : E) :
    Constructible (F.edgeRestriction ({e} : Set E)) :=
  Constructible.ofIso (singleEdgePiece_constructible F e)
    (singleEdgePieceRestrictionIso F e)

end

end TripleSystem
/-! ### Upstream module `Erdos593/TripleSystem/DegenerateBridgeBlock.lean` -/

/-!
# Degenerate bridge-free blocks

A bridge-free Levi component containing a hyperedge-node of degree zero cannot
contain any other hyperedge-node.  Its exact ambient edge restriction is
therefore the constructible singleton-edge restriction.
-/

namespace TripleSystem
namespace BridgeBlock

variable {V E : Type w} (F : TripleSystem V E)
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  [DecidableRel F.levi.Adj]

/-- A bridge-free component containing a degree-zero hyperedge-node contains
no other hyperedge-node. -/
theorem componentHyperedgeSet_eq_singleton_of_edge_degree_zero
    {C : Component F} {e : E} (heC : Sum.inr e ∈ C.supp)
    (hzero : (Erdos593.SimpleGraph.bridgeFree F.levi).degree (Sum.inr e) = 0) :
    componentHyperedgeSet F C = {e} := by
  ext f
  constructor
  · intro hfC
    have hre : (Erdos593.SimpleGraph.bridgeFree F.levi).Reachable
        (Sum.inr e) (Sum.inr f) :=
      C.reachable_of_mem_supp heC hfC
    by_contra hef
    have hnodes : (Sum.inr e : V ⊕ E) ≠ Sum.inr f := by
      intro h
      apply hef
      exact (Sum.inr.inj h).symm
    have hpos : 0 <
        (Erdos593.SimpleGraph.bridgeFree F.levi).degree (Sum.inr e) :=
      hre.degree_pos_left hnodes
    omega
  · intro hf
    have hfe : f = e := Set.mem_singleton_iff.mp hf
    subst f
    exact heC

/-- The exact edge restriction represented by a degree-zero hyperedge
component belongs to the constructive class. -/
theorem degreeZeroComponentRestriction_constructible
    {C : Component F} {e : E} (heC : Sum.inr e ∈ C.supp)
    (hzero : (Erdos593.SimpleGraph.bridgeFree F.levi).degree (Sum.inr e) = 0) :
    Constructible (F.edgeRestriction (componentHyperedgeSet F C)) := by
  rw [componentHyperedgeSet_eq_singleton_of_edge_degree_zero F heC hzero]
  exact singletonEdgeRestriction_constructible F e

end BridgeBlock
end TripleSystem
/-! ### Upstream module `Erdos593/TripleSystem/EdgeRestrictionFull.lean` -/

/-!
# The full edge restriction

If every vertex is incident with an edge, restricting to the full edge-index
set changes only the representation: its supported-vertex and edge subtypes are
canonically equivalent to the original types.
-/

namespace TripleSystem

variable {V : Type u} {E : Type v} (F : TripleSystem V E)

/-- Under the no-isolated-points hypothesis, every vertex belongs to the
support of the full edge-index set. -/
theorem mem_edgeSupportSet_univ (hF : F.HasNoIsolatedPoints) (x : V) :
    x ∈ F.edgeSupportSet Set.univ := by
  rcases F.not_isolated_iff_exists_inc.mp (hF x) with ⟨e, hxe⟩
  exact ⟨e, Set.mem_univ e, hxe⟩

/-- The exact restriction to every edge is isomorphic to the original system
when the latter has no isolated vertices. -/
def edgeRestrictionUnivIso (hF : F.HasNoIsolatedPoints) :
    Iso (F.edgeRestriction Set.univ) F where
  vertexEquiv :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, F.mem_edgeSupportSet_univ hF x⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => rfl }
  edgeEquiv :=
    { toFun := Subtype.val
      invFun := fun e => ⟨e, Set.mem_univ e⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => rfl }
  map_inc_iff := fun _ _ => Iff.rfl

end TripleSystem
/-! ### Upstream module `Erdos593/TripleSystem/EdgeRestrictionReconstruction.lean` -/

/-!
# Reconstructing exact edge restrictions

This file identifies an edge restriction assembled from two edge-disjoint
pieces.  Disjoint vertex supports give a disjoint union, while a singleton
support intersection gives the canonical one-point amalgamation.  A finite
running-union theorem then packages repeated use of these identifications.
-/

namespace TripleSystem

variable {V : Type u} {E : Type v} (F : TripleSystem V E)

/-- Edge support commutes with binary union of edge-index sets. -/
theorem edgeSupportSet_union (S T : Set E) :
    F.edgeSupportSet (S ∪ T) = F.edgeSupportSet S ∪ F.edgeSupportSet T := by
  ext x
  simp only [edgeSupportSet, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨e, heS | heT, hxe⟩
    · exact Or.inl ⟨e, heS, hxe⟩
    · exact Or.inr ⟨e, heT, hxe⟩
  · rintro (⟨e, heS, hxe⟩ | ⟨e, heT, hxe⟩)
    · exact ⟨e, Or.inl heS, hxe⟩
    · exact ⟨e, Or.inr heT, hxe⟩

/-- For edge-disjoint index sets, their tagged sum is canonically equivalent
to their union. -/
noncomputable def edgeUnionEquiv {S T : Set E} (hST : Disjoint S T) :
    S ⊕ T ≃ (S ∪ T : Set E) := by
  classical
  exact (Equiv.Set.union hST).symm

/-- For edge sets with disjoint supports, the tagged sum of the two support
types is canonically equivalent to the support of their union. -/
noncomputable def edgeSupportUnionEquiv {S T : Set E}
    (hST : Disjoint (F.edgeSupportSet S) (F.edgeSupportSet T)) :
    F.EdgeSupport S ⊕ F.EdgeSupport T ≃ F.EdgeSupport (S ∪ T) := by
  classical
  exact (Equiv.Set.union hST).symm |>.trans
    (Set.equivOfEq (F.edgeSupportSet_union S T).symm)

/-- If two source edge sets and their vertex supports are disjoint, the exact
restriction to their union is the disjoint union of the two exact
restrictions. -/
noncomputable def edgeRestrictionUnionIsoDisjointUnion {S T : Set E}
    (hEdges : Disjoint S T)
    (hSupports : Disjoint (F.edgeSupportSet S) (F.edgeSupportSet T)) :
    Iso ((F.edgeRestriction S).disjointUnion (F.edgeRestriction T))
      (F.edgeRestriction (S ∪ T)) where
  vertexEquiv := F.edgeSupportUnionEquiv hSupports
  edgeEquiv := edgeUnionEquiv hEdges
  map_inc_iff := by
    intro x e
    cases x with
    | inl x =>
        cases e with
        | inl e =>
            change F.Inc x.1 e.1 ↔ F.Inc _ _
            simp [edgeSupportUnionEquiv, edgeUnionEquiv]
        | inr e =>
            change False ↔ F.Inc _ _
            simp only [edgeSupportUnionEquiv, edgeUnionEquiv,
              Equiv.trans_apply, Equiv.Set.union_symm_apply_left,
              Equiv.Set.union_symm_apply_right, Set.equivOfEq_apply]
            exact (iff_false_intro fun hxe =>
              Set.disjoint_left.mp hSupports x.2 ⟨e.1, e.2, hxe⟩).symm
    | inr x =>
        cases e with
        | inl e =>
            change False ↔ F.Inc _ _
            simp only [edgeSupportUnionEquiv, edgeUnionEquiv,
              Equiv.trans_apply, Equiv.Set.union_symm_apply_left,
              Equiv.Set.union_symm_apply_right, Set.equivOfEq_apply]
            exact (iff_false_intro fun hxe =>
              Set.disjoint_left.mp hSupports ⟨e.1, e.2, hxe⟩ x.2).symm
        | inr e =>
            change F.Inc x.1 e.1 ↔ F.Inc _ _
            simp [edgeSupportUnionEquiv, edgeUnionEquiv]

/-- Include the support of the left edge set into the support of a union. -/
def edgeSupportUnionLeft (S T : Set E) :
    F.EdgeSupport S → F.EdgeSupport (S ∪ T) :=
  fun x => ⟨x.1, by
    change x.1 ∈ F.edgeSupportSet (S ∪ T)
    rw [F.edgeSupportSet_union S T]
    exact Or.inl x.2⟩

/-- Include the support of the right edge set into the support of a union. -/
def edgeSupportUnionRight (S T : Set E) :
    F.EdgeSupport T → F.EdgeSupport (S ∪ T) :=
  fun x => ⟨x.1, by
    change x.1 ∈ F.edgeSupportSet (S ∪ T)
    rw [F.edgeSupportSet_union S T]
    exact Or.inr x.2⟩

/-- The left copy of the unique point in a singleton support intersection. -/
def edgeSupportLeftRoot {S T : Set E} {r : V}
    (h : F.edgeSupportSet S ∩ F.edgeSupportSet T = {r}) :
    F.EdgeSupport S := by
  refine ⟨r, ?_⟩
  have hr : r ∈ F.edgeSupportSet S ∩ F.edgeSupportSet T := by
    rw [h]
    simp
  exact hr.1

/-- The right copy of the unique point in a singleton support intersection. -/
def edgeSupportRightRoot {S T : Set E} {r : V}
    (h : F.edgeSupportSet S ∩ F.edgeSupportSet T = {r}) :
    F.EdgeSupport T := by
  refine ⟨r, ?_⟩
  have hr : r ∈ F.edgeSupportSet S ∩ F.edgeSupportSet T := by
    rw [h]
    simp
  exact hr.2

/-- If two edge-disjoint restrictions meet in exactly one ambient point, the
exact restriction to their union is their canonical one-point amalgamation at
the two copies of that point. -/
noncomputable def edgeRestrictionUnionIsoOnePointAmalgamation
    {S T : Set E} (hEdges : Disjoint S T) {r : V}
    (hSupport : F.edgeSupportSet S ∩ F.edgeSupportSet T = {r}) :
    Iso
      (OnePointAmalgamation.amalgam
        (F.edgeRestriction S) (F.edgeRestriction T)
        (F.edgeSupportLeftRoot hSupport) (F.edgeSupportRightRoot hSupport))
      (F.edgeRestriction (S ∪ T)) := by
  let f₀ : F.EdgeSupport S → F.EdgeSupport (S ∪ T) :=
    F.edgeSupportUnionLeft S T
  let f₁ : F.EdgeSupport T → F.EdgeSupport (S ∪ T) :=
    F.edgeSupportUnionRight S T
  let eEquiv : S ⊕ T ≃ (S ∪ T : Set E) := edgeUnionEquiv hEdges
  apply OnePointAmalgamation.isoOfMaps
    (F.edgeRestriction S) (F.edgeRestriction T)
    (F.edgeRestriction (S ∪ T))
    (F.edgeSupportLeftRoot hSupport) (F.edgeSupportRightRoot hSupport)
    f₀ f₁ (edgeEquiv := eEquiv)
  · apply Subtype.ext
    rfl
  · intro x y hxy
    apply Subtype.ext
    exact congrArg (fun z : F.EdgeSupport (S ∪ T) => z.1) hxy
  · intro x y hxy
    apply Subtype.ext
    exact congrArg (fun z : F.EdgeSupport (S ∪ T) => z.1) hxy
  · intro x y
    constructor
    · intro hxy
      have hval : x.1 = y.1 := congrArg Subtype.val hxy
      have hxInter : x.1 ∈ F.edgeSupportSet S ∩ F.edgeSupportSet T :=
        ⟨x.2, hval ▸ y.2⟩
      have hxr : x.1 = r := by
        have : x.1 ∈ ({r} : Set V) := hSupport ▸ hxInter
        simpa using this
      constructor
      · apply Subtype.ext
        exact hxr
      · apply Subtype.ext
        exact hval.symm.trans hxr
    · rintro ⟨rfl, rfl⟩
      apply Subtype.ext
      rfl
  · intro z
    have hz : z.1 ∈ F.edgeSupportSet S ∪ F.edgeSupportSet T :=
      (F.edgeSupportSet_union S T) ▸ z.2
    rcases hz with hzS | hzT
    · exact Or.inl ⟨⟨z.1, hzS⟩, Subtype.ext rfl⟩
    · exact Or.inr ⟨⟨z.1, hzT⟩, Subtype.ext rfl⟩
  · intro e
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hz
      refine ⟨⟨z.1, ⟨e.1, e.2, hz⟩⟩, hz, ?_⟩
      apply Subtype.ext
      rfl
  · intro e
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hz
      refine ⟨⟨z.1, ⟨e.1, e.2, hz⟩⟩, hz, ?_⟩
      apply Subtype.ext
      rfl

/-- The edgeless system on the (empty) support of the empty edge set is
isomorphic to the exact empty edge restriction. -/
noncomputable def edgelessIsoEdgeRestrictionEmpty
    (F : TripleSystem (V := V) (E := E)) :
    Iso (edgeless (F.EdgeSupport ∅)) (F.edgeRestriction ∅) where
  vertexEquiv := Equiv.refl _
  edgeEquiv := Equiv.equivOfIsEmpty _ _
  map_inc_iff := by
    intro x e
    exact isEmptyElim e

section ConstructibleReconstruction

variable {X I : Type w} (K : TripleSystem X I)

/-- Exact union of an ordered finite list of edge pieces.  The list is stored
newest piece first, so the tail is precisely the previously assembled union. -/
def edgePieceUnion : List (Set I) → Set I
  | [] => ∅
  | S :: pieces => edgePieceUnion pieces ∪ S

/-- Auditable running-intersection data for a finite reconstruction.  At each
step the new piece is edge-disjoint from the exact previous union, is itself
constructible, and its vertex support meets the previous support either in no
point or in exactly one named point. -/
def RunningEdgeAssembly : List (Set I) → Prop
  | [] => True
  | S :: pieces =>
      RunningEdgeAssembly pieces ∧
      Constructible (K.edgeRestriction S) ∧
      Disjoint (edgePieceUnion pieces) S ∧
      (Disjoint
          (K.edgeSupportSet (edgePieceUnion pieces))
          (K.edgeSupportSet S) ∨
        ∃ r : X,
          K.edgeSupportSet (edgePieceUnion pieces) ∩
            K.edgeSupportSet S = {r})

/-- The empty exact restriction belongs to the constructive class. -/
theorem edgeRestriction_empty_constructible :
    Constructible (K.edgeRestriction ∅) := by
  let : IsEmpty (K.EdgeSupport ∅) := ⟨by
    intro x
    rcases x.2 with ⟨e, he, hxe⟩
    exact he⟩
  let : Fintype (K.EdgeSupport ∅) := Fintype.ofFinite _
  exact Constructible.ofIso
    (Constructible.ofEdgeless (K.EdgeSupport ∅))
    (edgelessIsoEdgeRestrictionEmpty K)

/-- A finite running family of constructible exact pieces reconstructs the
exact restriction to their total edge union.  Both permitted gluing cases are
realized by the corresponding constructor, and the conclusion retains the
literal source edge set `edgePieceUnion pieces`. -/
theorem runningEdgeAssembly_constructible (pieces : List (Set I))
    (hpieces : K.RunningEdgeAssembly pieces) :
    Constructible (K.edgeRestriction (edgePieceUnion pieces)) := by
  induction pieces with
  | nil =>
      exact K.edgeRestriction_empty_constructible
  | cons S pieces ih =>
      rcases hpieces with ⟨hprevious, hS, hEdges, hSupports⟩
      have hPrev :
          Constructible (K.edgeRestriction (edgePieceUnion pieces)) :=
        ih hprevious
      rcases hSupports with hDisjoint | ⟨r, hRoot⟩
      · exact Constructible.ofIso
          (Constructible.disjointUnion hPrev hS)
          (K.edgeRestrictionUnionIsoDisjointUnion hEdges hDisjoint)
      · exact Constructible.ofIso
          (Constructible.amalgam hPrev hS
            (K.edgeSupportLeftRoot hRoot)
            (K.edgeSupportRightRoot hRoot))
          (K.edgeRestrictionUnionIsoOnePointAmalgamation hEdges hRoot)

end ConstructibleReconstruction

end TripleSystem
/-! ### Upstream module `Erdos593/TripleSystem/BridgeBlockRunningIntersection.lean` -/

/-!
# Running intersection for bridge-free Levi blocks

Every hyperedge belongs to the unique bridge-free Levi component containing
its Levi hyperedge-node.  This file packages those components, including the
degree-zero hyperedge components, and proves the exact edge partition and
non-isolated-point coverage used in the reverse reconstruction.

The quotient forest is rooted independently in each connected component.
Hyperedge-containing blocks are then listed component-by-component and in
nonincreasing depth order.  Since `RunningEdgeAssembly` stores the newest
piece first, its recursive assembly order is the reverse order: roots first,
with nondecreasing depth.
-/

namespace TripleSystem
namespace BridgeBlock

noncomputable section

variable {V : Type u} {E : Type v} (F : TripleSystem V E)
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  [DecidableRel F.levi.Adj]

noncomputable abbrev core :=
  Erdos593.SimpleGraph.bridgeFree F.levi

noncomputable abbrev quotientForest :=
  Erdos593.SimpleGraph.bridgeQuotient F.levi

/-- A bridge-free Levi component containing at least one hyperedge-node.
This includes singleton components coming from degree-zero hyperedge-nodes. -/
abbrev HyperedgeComponent :=
  {C : Component F // (componentHyperedgeSet F C).Nonempty}

/-- The unique hyperedge-containing bridge-free component assigned to an
original hyperedge. -/
noncomputable def hyperedgeComponentOf (e : E) : HyperedgeComponent F :=
  ⟨(core F).connectedComponentMk (Sum.inr e),
    e, _root_.SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩

@[simp]
theorem mem_hyperedgeComponentOf_set (e : E) :
    e ∈ componentHyperedgeSet F (hyperedgeComponentOf F e) :=
  _root_.SimpleGraph.ConnectedComponent.connectedComponentMk_mem

/-- Distinct hyperedge-containing bridge-free components carry disjoint
original edge sets. -/
theorem componentHyperedgeSet_disjoint
    {C D : HyperedgeComponent F} (hCD : C ≠ D) :
    Disjoint (componentHyperedgeSet F C) (componentHyperedgeSet F D) := by
  rw [Set.disjoint_left]
  intro e heC heD
  apply hCD
  apply Subtype.ext
  change Sum.inr e ∈ (C : Component F).supp at heC
  change Sum.inr e ∈ (D : Component F).supp at heD
  change (core F).connectedComponentMk (Sum.inr e) = (C : Component F) at heC
  change (core F).connectedComponentMk (Sum.inr e) = (D : Component F) at heD
  have hC := heC
  have hD := heD
  exact hC.symm.trans hD

/-- Hypergraph-facing closed-star statement for the exact component pieces:
if the piece of `C` contains `x`, then `C` is either the bridge-free component
of the point-node `x`, or is adjacent to that component in the quotient
forest. -/
theorem hyperedgeComponent_mem_closedStar
    (C : HyperedgeComponent F) {x : V}
    (hx : x ∈ F.edgeSupportSet (componentHyperedgeSet F C)) :
    (C : Component F) = (core F).connectedComponentMk (Sum.inl x) ∨
      (quotientForest F).Adj C
        ((core F).connectedComponentMk (Sum.inl x)) := by
  rcases hx with ⟨e, heC, hxe⟩
  exact component_eq_or_leviBridgeQuotient_adj_of_inc F heC hxe

/-- A connected component of the quotient forest.  Each such component will
be rooted independently. -/
abbrev QuotientTreeComponent :=
  (quotientForest F).ConnectedComponent

/-- The quotient-tree component containing a bridge-free Levi component. -/
def quotientTreeComponent (C : Component F) : QuotientTreeComponent F :=
  (quotientForest F).connectedComponentMk C

/-- A fixed root in each connected component of the quotient forest. -/
noncomputable def quotientTreeRoot (T : QuotientTreeComponent F) : Component F :=
  Classical.choose T.nonempty_supp

theorem quotientTreeRoot_mem (T : QuotientTreeComponent F) :
    quotientTreeRoot F T ∈ T.supp :=
  Classical.choose_spec T.nonempty_supp

/-- Rooted depth of a bridge-free block inside its quotient-tree component. -/
noncomputable def componentDepth (C : Component F) : ℕ :=
  (quotientForest F).dist
    (quotientTreeRoot F (quotientTreeComponent F C)) C

noncomputable local instance quotientTreeComponentFintype :
    Fintype (QuotientTreeComponent F) :=
  Fintype.ofFinite _

noncomputable local instance hyperedgeComponentFintype :
    Fintype (HyperedgeComponent F) :=
  Fintype.ofFinite _

/-- A lexicographic key: quotient-tree component first, rooted depth second,
and a finite tie-breaker last.  The last coordinate makes the key injective. -/
noncomputable def componentOrderKey (C : HyperedgeComponent F) :
    Fin (Fintype.card (QuotientTreeComponent F)) ×ₗ
      (ℕ ×ₗ Fin (Fintype.card (HyperedgeComponent F))) :=
  toLex
    ((Fintype.equivFin (QuotientTreeComponent F))
        (quotientTreeComponent F C),
      toLex (componentDepth F C,
        (Fintype.equivFin (HyperedgeComponent F)) C))

theorem componentOrderKey_injective :
    Function.Injective (componentOrderKey F) := by
  intro C D hCD
  have hlast := congrArg
    (fun z : Fin (Fintype.card (QuotientTreeComponent F)) ×ₗ
        (ℕ ×ₗ Fin (Fintype.card (HyperedgeComponent F))) =>
      (ofLex (ofLex z).2).2) hCD
  exact (Fintype.equivFin (HyperedgeComponent F)).injective hlast

/-- The linear order used only to enumerate the finite component family. -/
@[reducible] noncomputable def hyperedgeComponentLinearOrder :
    LinearOrder (HyperedgeComponent F) :=
  LinearOrder.lift' (componentOrderKey F) (componentOrderKey_injective F)

/-- All hyperedge-containing components, with deeper components placed first.
Consequently the recursive assembly order (tail before head) is rooted and
nondecreasing in depth inside each quotient-tree component. -/
noncomputable def rootedHyperedgeComponentList : List (HyperedgeComponent F) := by
  letI := hyperedgeComponentLinearOrder F
  exact Finset.univ.sort (fun C D => D ≤ C)

@[simp]
theorem mem_rootedHyperedgeComponentList (C : HyperedgeComponent F) :
    C ∈ rootedHyperedgeComponentList F := by
  classical
  let := hyperedgeComponentLinearOrder F
  simp [rootedHyperedgeComponentList]

theorem rootedHyperedgeComponentList_nodup :
    (rootedHyperedgeComponentList F).Nodup := by
  classical
  let := hyperedgeComponentLinearOrder F
  simp [rootedHyperedgeComponentList]

/-- Earlier recursive pieces have no greater rooted depth than the new head
whenever both blocks belong to the same quotient tree. -/
theorem rootedHyperedgeComponentList_pairwise_depth :
    (rootedHyperedgeComponentList F).Pairwise
      (fun C D : HyperedgeComponent F =>
        quotientTreeComponent F D = quotientTreeComponent F C →
          componentDepth F D ≤ componentDepth F C) := by
  classical
  let := hyperedgeComponentLinearOrder F
  have hsorted :
      (Finset.univ.sort (fun C D : HyperedgeComponent F => D ≤ C)).Pairwise
        (fun C D => D ≤ C) :=
    Finset.pairwise_sort _ _
  rw [rootedHyperedgeComponentList]
  refine hsorted.imp ?_
  intro C D hDC htree
  change componentOrderKey F D ≤ componentOrderKey F C at hDC
  unfold componentOrderKey at hDC
  rw [Prod.Lex.toLex_le_toLex] at hDC
  have hq :
      (Fintype.equivFin (QuotientTreeComponent F))
          (quotientTreeComponent F D) =
        (Fintype.equivFin (QuotientTreeComponent F))
          (quotientTreeComponent F C) :=
    congrArg (Fintype.equivFin (QuotientTreeComponent F)) htree
  rcases hDC with hless | ⟨heq, hrest⟩
  · exact (lt_irrefl _ (hq ▸ hless)).elim
  · rw [Prod.Lex.toLex_le_toLex] at hrest
    rcases hrest with hdepth | ⟨hdepth, _⟩
    · exact hdepth.le
    · exact hdepth.le

/-- Pieces sharing an ambient point lie in the same connected component of
the quotient forest. -/
theorem quotientTreeComponent_eq_of_common_support
    {C D : HyperedgeComponent F} {x : V}
    (hxC : x ∈ F.edgeSupportSet (componentHyperedgeSet F C))
    (hxD : x ∈ F.edgeSupportSet (componentHyperedgeSet F D)) :
    quotientTreeComponent F C = quotientTreeComponent F D := by
  let X : Component F := (core F).connectedComponentMk (Sum.inl x)
  have hC := hyperedgeComponent_mem_closedStar F C hxC
  have hD := hyperedgeComponent_mem_closedStar F D hxD
  have hCX :
      (quotientForest F).connectedComponentMk (C : Component F) =
        (quotientForest F).connectedComponentMk X := by
    rcases hC with hCX | hCX
    · exact congrArg (quotientForest F).connectedComponentMk hCX
    · exact
        _root_.SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hCX
  have hDX :
      (quotientForest F).connectedComponentMk (D : Component F) =
        (quotientForest F).connectedComponentMk X := by
    rcases hD with hDX | hDX
    · exact congrArg (quotientForest F).connectedComponentMk hDX
    · exact
        _root_.SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hDX
  exact hCX.trans hDX.symm

private theorem eq_of_adj_of_dist_add_one_in_forest
    {W : Type*} {G : _root_.SimpleGraph W} (hG : G.IsAcyclic)
    (root : W) {C D X : W}
    (hCX : G.Adj C X) (hDX : G.Adj D X)
    (hrootC : G.Reachable root C) (hrootD : G.Reachable root D)
    (hCdepth : G.dist root C + 1 = G.dist root X)
    (hDdepth : G.dist root D + 1 = G.dist root X) :
    C = D := by
  classical
  obtain ⟨pC, hpC, hpCdist⟩ := hrootC.exists_path_of_dist
  obtain ⟨pD, hpD, hpDdist⟩ := hrootD.exists_path_of_dist
  have hXnotC : X ∉ pC.support := by
    intro hX
    have hdist := G.dist_le (pC.takeUntil X hX)
    have htake := pC.length_takeUntil_le_length hX
    omega
  have hXnotD : X ∉ pD.support := by
    intro hX
    have hdist := G.dist_le (pD.takeUntil X hX)
    have htake := pD.length_takeUntil_le_length hX
    omega
  have hpCX : (pC.concat hCX).IsPath := hpC.concat hXnotC hCX
  have hpDX : (pD.concat hDX).IsPath := hpD.concat hXnotD hDX
  have hpaths : pC.concat hCX = pD.concat hDX := by
    exact Subtype.mk.inj ((hG.subsingleton_path _ _).elim ⟨_, hpCX⟩ ⟨_, hpDX⟩)
  have hpenultimate := congrArg (fun p => p.penultimate) hpaths
  simpa using hpenultimate

/-- Forest version of the rooted closed-star direction lemma.  Connectivity
is required only from the chosen root to the two compared vertices. -/
private theorem closedStar_earlier_direction_in_forest
    {W : Type*} {G : _root_.SimpleGraph W} (hG : G.IsAcyclic)
    (root C D X : W)
    (hCD : C ≠ D)
    (hC : C = X ∨ G.Adj C X)
    (hD : D = X ∨ G.Adj D X)
    (hdepth : G.dist root D ≤ G.dist root C)
    (hrootC : G.Reachable root C) (hrootD : G.Reachable root D) :
    (X = C ∧ G.Adj D C ∧ G.dist root D + 1 = G.dist root C) ∨
      (X ≠ C ∧ G.Adj C X ∧ G.dist root X + 1 = G.dist root C) := by
  rcases hC with (rfl | hCX)
  · left
    have hDC : G.Adj D C := by
      rcases hD with (rfl | hDC)
      · exact (hCD rfl).elim
      · exact hDC
    refine ⟨rfl, hDC, ?_⟩
    rcases hG.dist_eq_dist_add_one_of_adj_of_reachable root hDC hrootD with h | h
    · omega
    · exact h.symm
  · right
    refine ⟨hCX.ne', hCX, ?_⟩
    rcases hG.dist_eq_dist_add_one_of_adj_of_reachable root hCX hrootC with
      hCXup | hXup
    · exact hCXup.symm
    · exfalso
      have hDX : G.Adj D X := by
        rcases hD with (rfl | hDX)
        · omega
        · exact hDX
      rcases hG.dist_eq_dist_add_one_of_adj_of_reachable root hDX hrootD with
        hDup | hXupD
      · omega
      · have hDC : D = C :=
          eq_of_adj_of_dist_add_one_in_forest hG root hDX hCX
            hrootD hrootC hXupD.symm hXup.symm
        exact hCD hDC.symm

/-- The unique parent bridge through which an already assembled, no-deeper
piece can meet a new piece.  `inside` and `outside` orient the original Levi
edge from the new component to its parent, while `edge_eq_incidence` records
the underlying point--hyperedge incidence without orientation. -/
structure ParentBridgeWitness (C : HyperedgeComponent F) (x : V) where
  parent : Component F
  edge : E
  inside : V ⊕ E
  outside : V ⊕ E
  quotientAdj :
    (quotientForest F).Adj parent (C : Component F)
  parentDepth :
    (quotientForest F).dist
        (quotientTreeRoot F (quotientTreeComponent F C)) parent + 1 =
      componentDepth F C
  leviAdj : F.levi.Adj inside outside
  inside_mem : inside ∈ (C : Component F).supp
  outside_mem : outside ∈ parent.supp
  incidence : F.Inc x edge
  edge_eq_incidence : s(inside, outside) = s(Sum.inl x, Sum.inr edge)

/-- A common point between a new block and a distinct no-deeper block
determines an oriented Levi bridge over the parent edge of the new block. -/
theorem parentBridgeWitnessOfCommonPoint_nonempty
    {C D : HyperedgeComponent F} (hCD : C ≠ D) {x : V}
    (hxC : x ∈ F.edgeSupportSet (componentHyperedgeSet F C))
    (hxD : x ∈ F.edgeSupportSet (componentHyperedgeSet F D))
    (hdepth : componentDepth F D ≤ componentDepth F C) :
    Nonempty (ParentBridgeWitness F C x) := by
  let T : QuotientTreeComponent F := quotientTreeComponent F C
  let X : Component F := (core F).connectedComponentMk (Sum.inl x)
  have htreeDC : quotientTreeComponent F D = T :=
    quotientTreeComponent_eq_of_common_support F hxD hxC
  have hCstar := hyperedgeComponent_mem_closedStar F C hxC
  have hDstar := hyperedgeComponent_mem_closedStar F D hxD
  have hCDval : (C : Component F) ≠ (D : Component F) := by
    intro h
    exact hCD (Subtype.ext h)
  have hrootC : (quotientForest F).Reachable
      (quotientTreeRoot F T) (C : Component F) :=
    T.reachable_of_mem_supp (quotientTreeRoot_mem F T)
      _root_.SimpleGraph.ConnectedComponent.connectedComponentMk_mem
  have hrootD : (quotientForest F).Reachable
      (quotientTreeRoot F T) (D : Component F) :=
    T.reachable_of_mem_supp (quotientTreeRoot_mem F T)
      ((_root_.SimpleGraph.ConnectedComponent.mem_supp_iff T D).mpr htreeDC)
  have hdepth' :
      (quotientForest F).dist (quotientTreeRoot F T) (D : Component F) ≤
        (quotientForest F).dist (quotientTreeRoot F T) (C : Component F) := by
    simpa [componentDepth, T, htreeDC] using hdepth
  have hAcyclic := Erdos593.SimpleGraph.bridgeQuotient_isAcyclic F.levi
  rcases closedStar_earlier_direction_in_forest hAcyclic
      (quotientTreeRoot F T) (C : Component F) (D : Component F) X
      hCDval hCstar hDstar hdepth' hrootC hrootD with hparent | hparent
  · rcases hparent with ⟨hXC, hDCadj, hDdepth⟩
    rcases hxD with ⟨e, heD, hxe⟩
    refine ⟨
      { parent := D
        edge := e
        inside := Sum.inl x
        outside := Sum.inr e
        quotientAdj := hDCadj
        parentDepth := hDdepth
        leviAdj := F.levi_adj_point_edge.mpr hxe
        inside_mem := ?_
        outside_mem := heD
        incidence := hxe
        edge_eq_incidence := rfl }⟩
    simp [X, hXC]
  · rcases hparent with ⟨_, hCXadj, hXdepth⟩
    rcases hxC with ⟨e, heC, hxe⟩
    refine ⟨
      { parent := X
        edge := e
        inside := Sum.inr e
        outside := Sum.inl x
        quotientAdj := hCXadj.symm
        parentDepth := hXdepth
        leviAdj := (F.levi_adj_point_edge.mpr hxe).symm
        inside_mem := heC
        outside_mem := by
          simp [X]
        incidence := hxe
        edge_eq_incidence := Sym2.eq_swap }⟩

/-- A chosen parent-bridge witness supplied by
`parentBridgeWitnessOfCommonPoint_nonempty`. -/
noncomputable def parentBridgeWitnessOfCommonPoint
    {C D : HyperedgeComponent F} (hCD : C ≠ D) {x : V}
    (hxC : x ∈ F.edgeSupportSet (componentHyperedgeSet F C))
    (hxD : x ∈ F.edgeSupportSet (componentHyperedgeSet F D))
    (hdepth : componentDepth F D ≤ componentDepth F C) :
    ParentBridgeWitness F C x :=
  Classical.choice
    (parentBridgeWitnessOfCommonPoint_nonempty F hCD hxC hxD hdepth)

/-- Two parent-bridge witnesses for the same new component have the same
parent quotient vertex. -/
theorem ParentBridgeWitness.parent_unique
    {C : HyperedgeComponent F} {x y : V}
    (hx : ParentBridgeWitness F C x)
    (hy : ParentBridgeWitness F C y) :
    hx.parent = hy.parent := by
  let T := quotientTreeComponent F C
  have hrootC : (quotientForest F).Reachable
      (quotientTreeRoot F T) (C : Component F) :=
    T.reachable_of_mem_supp (quotientTreeRoot_mem F T)
      _root_.SimpleGraph.ConnectedComponent.connectedComponentMk_mem
  have hrootX : (quotientForest F).Reachable
      (quotientTreeRoot F T) hx.parent :=
    hrootC.trans hx.quotientAdj.symm.reachable
  have hrootY : (quotientForest F).Reachable
      (quotientTreeRoot F T) hy.parent :=
    hrootC.trans hy.quotientAdj.symm.reachable
  apply eq_of_adj_of_dist_add_one_in_forest
    (Erdos593.SimpleGraph.bridgeQuotient_isAcyclic F.levi)
    (quotientTreeRoot F T) hx.quotientAdj hy.quotientAdj hrootX hrootY
  · simpa [componentDepth, T] using hx.parentDepth
  · simpa [componentDepth, T] using hy.parentDepth

/-- The parent bridge has only one point endpoint, so two earlier pieces can
meet a new block only at the same ambient point. -/
theorem eq_of_common_support_of_depth_le
    {C D A : HyperedgeComponent F}
    (hCD : C ≠ D) (hCA : C ≠ A) {x y : V}
    (hxC : x ∈ F.edgeSupportSet (componentHyperedgeSet F C))
    (hxD : x ∈ F.edgeSupportSet (componentHyperedgeSet F D))
    (hyC : y ∈ F.edgeSupportSet (componentHyperedgeSet F C))
    (hyA : y ∈ F.edgeSupportSet (componentHyperedgeSet F A))
    (hdepthD : componentDepth F D ≤ componentDepth F C)
    (hdepthA : componentDepth F A ≤ componentDepth F C) :
    x = y := by
  let wx := parentBridgeWitnessOfCommonPoint F hCD hxC hxD hdepthD
  let wy := parentBridgeWitnessOfCommonPoint F hCA hyC hyA hdepthA
  have hparent : wx.parent = wy.parent :=
    ParentBridgeWitness.parent_unique F wx wy
  have hCparent : (C : Component F) ≠ wx.parent := by
    intro h
    apply wx.quotientAdj.ne
    exact h.symm
  have hedge : s(wy.inside, wy.outside) = s(wx.inside, wx.outside) := by
    apply Erdos593.SimpleGraph.bridgeQuotient_originalEdge_unique F.levi hCparent
      wx.leviAdj wx.inside_mem wx.outside_mem wy.leviAdj wy.inside_mem
    simpa [hparent] using wy.outside_mem
  have hincidence :
      s(Sum.inl y, Sum.inr wy.edge) = s(Sum.inl x, Sum.inr wx.edge) :=
    wy.edge_eq_incidence.symm.trans (hedge.trans wx.edge_eq_incidence)
  rcases Sym2.eq_iff.mp hincidence with h | h
  · exact Sum.inl.inj h.1 |>.symm
  · exact (Sum.inl_ne_inr h.1).elim

/-- The exact edge set attached to a hyperedge-containing component, with a
domain-specific wrapper that prevents accidental coercion of component lists
to lists of their underlying bridge-free components. -/
def componentPieceEdgeSet (C : HyperedgeComponent F) : Set E :=
  componentHyperedgeSet F (C : Component F)

/-- The edge sets of the rooted hyperedge-component list. -/
noncomputable def rootedComponentPieceList : List (Set E) :=
  (rootedHyperedgeComponentList F).map (componentPieceEdgeSet F)

/-- Membership in the exact union of the edge sets attached to a component
list. -/
theorem mem_edgePieceUnion_componentList
    (components : List (HyperedgeComponent F)) {e : E} :
    e ∈ edgePieceUnion
        (components.map (componentPieceEdgeSet F)) ↔
      ∃ C : HyperedgeComponent F,
        C ∈ components ∧ e ∈ componentPieceEdgeSet F C := by
  induction components with
  | nil => simp [edgePieceUnion]
  | cons C components ih =>
      change
        (e ∈ edgePieceUnion
            (components.map (componentPieceEdgeSet F)) ∨
          e ∈ componentPieceEdgeSet F C) ↔ _
      rw [ih]
      constructor
      · rintro (⟨D, hD, heD⟩ | heC)
        · exact ⟨D, List.mem_cons.mpr (Or.inr hD), heD⟩
        · exact ⟨C, List.mem_cons.mpr (Or.inl rfl), heC⟩
      · rintro ⟨D, hD, heD⟩
        rcases List.mem_cons.mp hD with rfl | hD
        · exact Or.inr heD
        · exact Or.inl ⟨D, hD, heD⟩

/-- The total exact edge union of the rooted component pieces is all `E`. -/
theorem edgePieceUnion_rootedComponentPieceList :
    edgePieceUnion (rootedComponentPieceList F) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro e
  rw [rootedComponentPieceList,
    mem_edgePieceUnion_componentList]
  exact ⟨hyperedgeComponentOf F e,
    mem_rootedHyperedgeComponentList F _,
    mem_hyperedgeComponentOf_set F e⟩

/-- The geometric portion of `RunningEdgeAssembly`: exact recursive
edge-disjointness and empty-or-singleton support overlap, without yet asking
that the individual restrictions be constructible. -/
def RunningEdgeAssemblyGeometry (pieces : List (Set E)) : Prop :=
  match pieces with
  | [] => True
  | S :: pieces =>
      RunningEdgeAssemblyGeometry pieces ∧
      Disjoint (edgePieceUnion pieces) S ∧
      (Disjoint
          (F.edgeSupportSet (edgePieceUnion pieces))
          (F.edgeSupportSet S) ∨
        ∃ r : V,
          F.edgeSupportSet (edgePieceUnion pieces) ∩
            F.edgeSupportSet S = {r})

/-- Any noduplicated component list in parent-after-child order has the exact
edge-disjointness and running-intersection geometry. -/
theorem componentList_runningEdgeAssemblyGeometry
    (components : List (HyperedgeComponent F))
    (hnodup : components.Nodup)
    (hdepth : components.Pairwise
      (fun C D : HyperedgeComponent F =>
        quotientTreeComponent F D = quotientTreeComponent F C →
          componentDepth F D ≤ componentDepth F C)) :
    RunningEdgeAssemblyGeometry F
      (components.map (componentPieceEdgeSet F)) := by
  induction components with
  | nil => trivial
  | cons C components ih =>
      rw [List.nodup_cons] at hnodup
      rw [List.pairwise_cons] at hdepth
      refine ⟨ih hnodup.2 hdepth.2, ?_, ?_⟩
      · rw [Set.disjoint_left]
        intro e hePrevious heC
        rcases (mem_edgePieceUnion_componentList F components).mp hePrevious with
          ⟨D, hD, heD⟩
        have hDC : D ≠ C := by
          intro h
          apply hnodup.1
          exact h ▸ hD
        exact (Set.disjoint_left.mp
          (componentHyperedgeSet_disjoint F hDC)) heD heC
      · by_cases hdisjoint : Disjoint
            (F.edgeSupportSet
              (edgePieceUnion (components.map (componentPieceEdgeSet F))))
            (F.edgeSupportSet (componentPieceEdgeSet F C))
        · exact Or.inl hdisjoint
        · right
          rcases Set.not_disjoint_iff.mp hdisjoint with
            ⟨r, hrPrevious, hrC⟩
          refine ⟨r, Set.Subset.antisymm ?_ ?_⟩
          · intro x hx
            rcases hx.1 with ⟨e, hePrevious, hxe⟩
            rcases (mem_edgePieceUnion_componentList F components).mp
                hePrevious with ⟨D, hD, heD⟩
            have hxD :
                x ∈ F.edgeSupportSet (componentPieceEdgeSet F D) :=
              ⟨e, heD, hxe⟩
            rcases hrPrevious with ⟨f, hfPrevious, hrf⟩
            rcases (mem_edgePieceUnion_componentList F components).mp
                hfPrevious with ⟨A, hA, hfA⟩
            have hrA :
                r ∈ F.edgeSupportSet (componentPieceEdgeSet F A) :=
              ⟨f, hfA, hrf⟩
            have hCD : C ≠ D := by
              intro h
              apply hnodup.1
              exact h.symm ▸ hD
            have hCA : C ≠ A := by
              intro h
              apply hnodup.1
              exact h.symm ▸ hA
            have hdepthD : componentDepth F D ≤ componentDepth F C :=
              hdepth.1 D hD
                (quotientTreeComponent_eq_of_common_support F hxD hx.2)
            have hdepthA : componentDepth F A ≤ componentDepth F C :=
              hdepth.1 A hA
                (quotientTreeComponent_eq_of_common_support F hrA hrC)
            have hxr : x = r :=
              eq_of_common_support_of_depth_le F hCD hCA
                hx.2 hxD hrC hrA hdepthD hdepthA
            simp [hxr]
          · intro x hx
            have hxr : x = r := Set.mem_singleton_iff.mp hx
            simpa [hxr] using And.intro hrPrevious hrC

/-- The canonical rooted piece list has the exact geometric hypotheses of a
running edge assembly. -/
theorem rootedComponentPieceList_runningEdgeAssemblyGeometry :
    RunningEdgeAssemblyGeometry F (rootedComponentPieceList F) := by
  apply componentList_runningEdgeAssemblyGeometry F
  · exact rootedHyperedgeComponentList_nodup F
  · exact rootedHyperedgeComponentList_pairwise_depth F

/-- Geometry plus constructibility of every listed exact restriction gives
the literal `RunningEdgeAssembly` predicate used by reconstruction.  The
current reconstruction API places vertices and edges in one universe, so this
interface follows that convention. -/
theorem RunningEdgeAssemblyGeometry.toRunningEdgeAssembly
    {X I : Type w} (K : TripleSystem X I)
    (pieces : List (Set I))
    (hgeometry : RunningEdgeAssemblyGeometry K pieces)
    (hconstructible : ∀ S ∈ pieces,
      Constructible (K.edgeRestriction S)) :
    K.RunningEdgeAssembly pieces := by
  induction pieces with
  | nil => trivial
  | cons S pieces ih =>
      rcases hgeometry with ⟨hprevious, hEdges, hSupports⟩
      refine ⟨ih hprevious ?_, hconstructible S (by simp), hEdges, hSupports⟩
      intro T hT
      exact hconstructible T (by simp [hT])

/-- Once every exact component restriction is supplied as constructible, the
canonical rooted list is a full `RunningEdgeAssembly`.  This is the interface
used to combine the active-block and degree-zero-block packaging theorems. -/
theorem rootedComponentPieceList_runningEdgeAssembly
    {X I : Type w} (K : TripleSystem X I)
    [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I]
    [DecidableRel K.levi.Adj]
    (hconstructible : ∀ C : HyperedgeComponent K,
      Constructible
        (K.edgeRestriction (componentPieceEdgeSet K C))) :
    K.RunningEdgeAssembly (rootedComponentPieceList K) := by
  apply (rootedComponentPieceList_runningEdgeAssemblyGeometry K).toRunningEdgeAssembly K
  intro S hS
  rw [rootedComponentPieceList, List.mem_map] at hS
  rcases hS with ⟨C, _, rfl⟩
  exact hconstructible C

/-- Every hyperedge-containing bridge-free component gives a constructible
exact restriction: degree zero is the singleton-edge case, while degree two
supplies a genuine active component. -/
theorem hyperedgeComponentRestriction_constructible
    {X I : Type w} (K : TripleSystem X I)
    [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I]
    [DecidableRel K.levi.Adj]
    (hlinear : K.Linear) (hbridge : K.BridgeAtEveryEdge)
    (hberge : K.EvenBergeCycles) (C : HyperedgeComponent K) :
    Constructible (K.edgeRestriction (componentPieceEdgeSet K C)) := by
  rcases C.2 with ⟨e, heC⟩
  change Sum.inr e ∈ (C : Component K).supp at heC
  rcases K.levi_bridgeFree_edge_degree_eq_zero_or_two hbridge e with
    hzero | htwo
  · change Constructible
      (K.edgeRestriction (componentHyperedgeSet K (C : Component K)))
    exact degreeZeroComponentRestriction_constructible K heC hzero
  · have hpositive : 0 <
        (Erdos593.SimpleGraph.bridgeFree K.levi).degree (Sum.inr e) := by
      omega
    rcases ((Erdos593.SimpleGraph.bridgeFree K.levi).degree_pos_iff_exists_adj
        (Sum.inr e)).mp hpositive with ⟨z, hez⟩
    have hC : HasIncidence K C := by
      rcases z with x | f
      · refine ⟨x, e, ?_, heC, hez.symm⟩
        exact (C : Component K).mem_supp_of_adj_mem_supp heC hez
      · have hle : Erdos593.SimpleGraph.bridgeFree K.levi ≤ K.levi := by
          dsimp only [Erdos593.SimpleGraph.bridgeFree]
          exact K.levi.deleteEdges_le _
        exact (K.not_levi_adj_edge_edge (hle hez)).elim
    change Constructible
      (K.edgeRestriction (componentHyperedgeSet K (C : Component K)))
    exact activeComponentRestriction_constructible K
      hlinear hbridge hberge hC

/-- The intrinsic finite hypotheses make the canonical component ordering a
full running edge assembly. -/
theorem intrinsic_rootedComponentPieceList_runningEdgeAssembly
    {X I : Type w} (K : TripleSystem X I)
    [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I]
    [DecidableRel K.levi.Adj]
    (hlinear : K.Linear) (hbridge : K.BridgeAtEveryEdge)
    (hberge : K.EvenBergeCycles) :
    K.RunningEdgeAssembly (rootedComponentPieceList K) := by
  exact rootedComponentPieceList_runningEdgeAssembly K
    (hyperedgeComponentRestriction_constructible K hlinear hbridge hberge)

/-- Exact finite reverse structural theorem after isolated vertices are
removed: the intrinsic Levi conditions reconstruct the original system from
the rooted bridge-block running assembly. -/
theorem constructible_of_intrinsic_of_hasNoIsolatedPoints
    {X I : Type w} (K : TripleSystem X I)
    [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I]
    [DecidableRel K.levi.Adj]
    (hintrinsic : K.Intrinsic) (hnoisolated : K.HasNoIsolatedPoints) :
    Constructible K := by
  rcases hintrinsic with ⟨hlinear, hbridge, hberge⟩
  have hrunning : K.RunningEdgeAssembly (rootedComponentPieceList K) :=
    intrinsic_rootedComponentPieceList_runningEdgeAssembly K
      hlinear hbridge hberge
  have hrestriction : Constructible
      (K.edgeRestriction (edgePieceUnion (rootedComponentPieceList K))) :=
    K.runningEdgeAssembly_constructible (rootedComponentPieceList K) hrunning
  rw [edgePieceUnion_rootedComponentPieceList K] at hrestriction
  exact Constructible.ofIso hrestriction
    (K.edgeRestrictionUnivIso hnoisolated)

/-- Finite structural classification on systems with no isolated points. -/
theorem constructible_iff_intrinsic_of_hasNoIsolatedPoints
    {X I : Type w} (K : TripleSystem X I)
    [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I]
    [DecidableRel K.levi.Adj]
    (hnoisolated : K.HasNoIsolatedPoints) :
    Constructible K ↔ K.Intrinsic := by
  constructor
  · exact Constructible.intrinsic
  · intro hintrinsic
    exact constructible_of_intrinsic_of_hasNoIsolatedPoints K
      hintrinsic hnoisolated

/-- Clean isolated-reduction form of the finite structural classification. -/
theorem isolatedReduction_constructible_iff_intrinsic
    {X I : Type w} (K : TripleSystem X I)
    [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I] :
    Constructible K.isolatedReduction ↔ K.isolatedReduction.Intrinsic := by
  classical
  let : Fintype K.NonIsolatedPoint := Fintype.ofFinite _
  let : DecidableRel K.isolatedReduction.levi.Adj := Classical.decRel _
  exact constructible_iff_intrinsic_of_hasNoIsolatedPoints
    K.isolatedReduction K.isolatedReduction_hasNoIsolatedPoints

end
end BridgeBlock
end TripleSystem
/-! ### Upstream module `Erdos593/TripleSystem/FiniteLiftGenerated.lean` -/

/-!
# Finite generation relative to a host graph

`FiniteLiftGenerated G` is a deliberately local, host-relative construction
class.  Its graph atoms are private-vertex expansions of finite graphs that
carry a non-induced factor map into `G`; no colourability condition is built
into the definition.  It is closed under the two exact gluing operations used
by `RunningEdgeAssemblyGeometry` and under relabelling by triple-system
isomorphism.

This module only records finite generation data.  In particular, it makes no
claim that a generated system is `Constructible`, intrinsic, or colourable.
-/

namespace TripleSystem

variable {V : Type u} (G : _root_.SimpleGraph V)

/-- Finite triple systems generated relative to a host graph `G`.

The graph-atom constructor remembers an explicit non-induced factor into the
host.  Thus the predicate is intentionally stronger than merely being a
private-vertex expansion of some finite graph, while deliberately avoiding any
host-colourability hypothesis. -/
inductive FiniteLiftGenerated : {X I : Type w} → TripleSystem X I → Prop
  | ofEdgeless (X : Type w) [Fintype X] :
      FiniteLiftGenerated (edgeless X)
  | ofFactorExpansion {X : Type w} [Fintype X]
      {J : _root_.SimpleGraph X}
      (f : Erdos593.SimpleGraph.NonInducedFactor J G) :
      FiniteLiftGenerated (privateVertexExpansion J)
  | disjointUnion {X I Y J : Type w}
      {F : TripleSystem X I} {H : TripleSystem Y J}
      (hF : FiniteLiftGenerated F) (hH : FiniteLiftGenerated H) :
      FiniteLiftGenerated (F.disjointUnion H)
  | amalgam {X I Y J : Type w}
      {F : TripleSystem X I} {H : TripleSystem Y J}
      (hF : FiniteLiftGenerated F) (hH : FiniteLiftGenerated H)
      (x : X) (y : Y) :
      FiniteLiftGenerated (OnePointAmalgamation.amalgam F H x y)
  | ofIso {X I Y J : Type w}
      {F : TripleSystem X I} {H : TripleSystem Y J}
      (hF : FiniteLiftGenerated F) (f : Iso F H) :
      FiniteLiftGenerated H

namespace FiniteLiftGenerated

/-- Ergonomic name for the host-factor expansion atom. -/
theorem ofExpansion {X : Type w} [Fintype X]
    {J : _root_.SimpleGraph X}
    (f : Erdos593.SimpleGraph.NonInducedFactor J G) :
    FiniteLiftGenerated G (privateVertexExpansion J) :=
  ofFactorExpansion f

/-- Running-intersection geometry assembles locally host-generated exact
pieces into a host-generated exact restriction of their total edge union.

The geometry supplies only the two permitted gluing cases; the hypothesis on
the listed pieces supplies their local generation witnesses. -/
theorem ofRunningEdgeAssemblyGeometry
    {X I : Type w} (K : TripleSystem X I)
    (pieces : List (Set I))
    (hgeometry : BridgeBlock.RunningEdgeAssemblyGeometry K pieces)
    (hpieces : ∀ S ∈ pieces,
      FiniteLiftGenerated G (K.edgeRestriction S)) :
    FiniteLiftGenerated G (K.edgeRestriction (edgePieceUnion pieces)) := by
  induction pieces with
  | nil =>
      let : IsEmpty (K.EdgeSupport ∅) := ⟨by
        intro x
        rcases x.2 with ⟨e, he, _⟩
        exact he⟩
      let : Fintype (K.EdgeSupport ∅) := Fintype.ofFinite _
      exact FiniteLiftGenerated.ofIso
        (FiniteLiftGenerated.ofEdgeless (K.EdgeSupport ∅))
        (edgelessIsoEdgeRestrictionEmpty K)
  | cons S pieces ih =>
      rcases hgeometry with ⟨hprevious, hEdges, hSupports⟩
      have hPrev :
          FiniteLiftGenerated G
            (K.edgeRestriction (edgePieceUnion pieces)) :=
        ih hprevious (fun T hT => hpieces T (by simp [hT]))
      have hS : FiniteLiftGenerated G (K.edgeRestriction S) :=
        hpieces S (by simp)
      rcases hSupports with hDisjoint | ⟨r, hRoot⟩
      · exact FiniteLiftGenerated.ofIso
          (FiniteLiftGenerated.disjointUnion hPrev hS)
          (K.edgeRestrictionUnionIsoDisjointUnion hEdges hDisjoint)
      · exact FiniteLiftGenerated.ofIso
          (FiniteLiftGenerated.amalgam hPrev hS
            (K.edgeSupportLeftRoot hRoot)
            (K.edgeSupportRightRoot hRoot))
          (K.edgeRestrictionUnionIsoOnePointAmalgamation hEdges hRoot)

end FiniteLiftGenerated

end TripleSystem

/-! ### Upstream module `Erdos593/TripleSystem/FiniteLiftGeneratedBridge.lean` -/

/-!
# Bridge closure for finite lift generation

Every system generated by finite private-vertex-expansion atoms has an
incident Levi bridge at every hyperedge.
-/

namespace TripleSystem

variable {V : Type u} (G : _root_.SimpleGraph V)

namespace FiniteLiftGenerated

theorem bridgeAtEveryEdge
    {X I : Type w} {K : TripleSystem X I}
    (hK : FiniteLiftGenerated G K) :
    K.BridgeAtEveryEdge := by
  induction hK with
  | ofEdgeless X =>
      exact (edgeless_intrinsic X).2.1
  | ofFactorExpansion f =>
      exact privateVertexExpansion_bridgeAtEveryEdge _
  | disjointUnion hF hH ihF ihH =>
      exact disjointUnion_bridgeAtEveryEdge _ _ ihF ihH
  | amalgam hF hH x y ihF ihH =>
      exact OnePointAmalgamation.amalgam_bridgeAtEveryEdge _ _ x y ihF ihH
  | ofIso hF f ihF =>
      exact (f.bridgeAtEveryEdge_iff).mp ihF

end FiniteLiftGenerated

end TripleSystem

/-! ### Upstream module `Erdos593/TripleSystem/SequenceLift.lean` -/

/-!
# The one-apex sequence lift

This module defines the sequence tree and the simple 3-uniform lift used in the
avoidance direction of Erdős Problem 593.  Sequence lengths range over a
concrete well-order of cardinality `ℵ₁`; a lift hyperedge consists of a graph
edge at a base node and one apex at a node extending the base by that edge.
-/

section

open scoped Cardinal Ordinal

namespace SequenceLift

/-- A concrete well-ordered index type of cardinality `ℵ₁`. -/
abbrev Index : Type u := (ω₁ : Ordinal.{u}).ToType

noncomputable instance indexNonempty : Nonempty (Index : Type u) :=
  Ordinal.nonempty_toType_iff.mpr (Cardinal.isSuccLimit_omega 1).ne_bot

/-- A graph edge used as a letter in the sequence tree. -/
abbrev Alphabet {V : Type u} (G : _root_.SimpleGraph V) : Type u := G.edgeSet

/-- A sequence of graph edges of countable ordinal length. -/
structure Node {V : Type u} (G : _root_.SimpleGraph V) where
  length : Index
  entry : Set.Iio length → Alphabet G

namespace Node

variable {V : Type u} {G : _root_.SimpleGraph V}

/-- `t` extends `q` by the prescribed next letter (and may then continue). -/
def ExtendsBy (q : Node G) (a : Alphabet G) (t : Node G) : Prop :=
  ∃ h : q.length < t.length,
    (∀ i : Set.Iio q.length,
      q.entry i = t.entry ⟨i.1, i.2.trans h⟩) ∧
    t.entry ⟨q.length, h⟩ = a

theorem ne_of_extendsBy {q t : Node G} {a : Alphabet G}
    (h : q.ExtendsBy a t) : q ≠ t := by
  intro hqt
  rcases h with ⟨hlen, _⟩
  exact hlen.ne (congrArg Node.length hqt)

end Node

/-- Vertices of the one-apex lift. -/
abbrev Point {V : Type u} (G : _root_.SimpleGraph V) : Type u := Node G × V

/-- Turn an adjacency witness into the corresponding alphabet letter. -/
def edgeLetter {V : Type u} {G : _root_.SimpleGraph V}
    {x y : V} (hxy : G.Adj x y) : Alphabet G :=
  ⟨s(x, y), hxy⟩

/-- The extensional edge sets admitted by the one-apex construction. -/
def IsEdgeSet {V : Type u} (G : _root_.SimpleGraph V)
    (S : Set (Point G)) : Prop :=
  ∃ (q t : Node G) (x y z : V) (hxy : G.Adj x y),
    q.ExtendsBy (edgeLetter hxy) t ∧
      S = {(q, x), (q, y), (t, z)}

/-- Hyperedges are represented by their vertex sets, making simplicity
definitionally transparent. -/
abbrev Edge {V : Type u} (G : _root_.SimpleGraph V) : Type u :=
  {S : Set (Point G) // IsEdgeSet G S}

/-- The lift hyperedge determined by explicit base and apex data. -/
def mkEdge {V : Type u} {G : _root_.SimpleGraph V}
    (q t : Node G) (x y z : V) (hxy : G.Adj x y)
    (hext : q.ExtendsBy (edgeLetter hxy) t) : Edge G :=
  ⟨{(q, x), (q, y), (t, z)}, ⟨q, t, x, y, z, hxy, hext, rfl⟩⟩

private theorem ncard_triple {α : Type u} {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Set α).ncard = 3 := by
  rw [Set.ncard_insert_of_notMem (by simp [hab, hac]), Set.ncard_pair hbc]

/-- The one-apex sequence lift of a graph. -/
noncomputable def system {V : Type u} (G : _root_.SimpleGraph V) :
    TripleSystem (Point G) (Edge G) where
  Inc p e := p ∈ e.1
  edge_ncard e := by
    rcases e.2 with ⟨q, t, x, y, z, hxy, hext, hset⟩
    simp only [Set.ofPred_mem_eq]
    rw [hset]
    have hqt : q ≠ t := Node.ne_of_extendsBy hext
    apply ncard_triple
    · exact fun h ↦ hxy.ne (congrArg Prod.snd h)
    · exact fun h ↦ hqt (congrArg Prod.fst h)
    · exact fun h ↦ hqt (congrArg Prod.fst h)
  simple := by
    intro e f h
    apply Subtype.ext
    simpa only [Set.ofPred_mem_eq] using h

@[simp]
theorem inc_mkEdge_iff {V : Type u} {G : _root_.SimpleGraph V}
    {p : Point G} {q t : Node G} {x y z : V} {hxy : G.Adj x y}
    {hext : q.ExtendsBy (edgeLetter hxy) t} :
    (system G).Inc p (mkEdge q t x y z hxy hext) ↔
      p = (q, x) ∨ p = (q, y) ∨ p = (t, z) := by
  simp [system, mkEdge]

/-- Restrict a global branch to the initial segment below `α`. -/
def branchNode {V : Type u} {G : _root_.SimpleGraph V}
    (a : Index → Alphabet G) (α : Index) : Node G where
  length := α
  entry i := a i.1

/-- Two restrictions of one global branch have the exact extension relation
needed by a lift edge. -/
theorem branchNode_extendsBy {V : Type u} {G : _root_.SimpleGraph V}
    (a : Index → Alphabet G) {α β : Index} (hαβ : α < β) :
    (branchNode a α).ExtendsBy (a α) (branchNode a β) := by
  refine ⟨hαβ, ?_, rfl⟩
  intro i
  rfl

/-- Choose the next branch letter from the node formed by all earlier choices. -/
noncomputable def branchLetter {V : Type u} {G : _root_.SimpleGraph V}
    (pick : Node G → Alphabet G) : Index → Alphabet G :=
  WellFounded.fix (wellFounded_lt : WellFounded ((· < ·) : Index → Index → Prop))
    fun α earlier ↦ pick ⟨α, fun i ↦ earlier i.1 i.2⟩

theorem branchLetter_eq {V : Type u} {G : _root_.SimpleGraph V}
    (pick : Node G → Alphabet G) (α : Index) :
    branchLetter pick α = pick (branchNode (branchLetter pick) α) := by
  rw [branchLetter, WellFounded.fix_eq]
  rfl

end SequenceLift

end

/-! ### Upstream module `Erdos593/TripleSystem/SequenceLiftBaseNode.lean` -/

/-!
# Canonical base nodes of sequence-lift edges

Every sequence-lift hyperedge has exactly one node containing its two
base-graph vertices. This gives the canonical trace index for grouping finite
edge restrictions.
-/

namespace SequenceLift

variable {V : Type u} {G : _root_.SimpleGraph V}

/-- `q` is the unique node of `e` which contains two distinct points of the
edge. -/
def BasedAt (q : Node G) (e : Edge G) : Prop :=
  ∃ x y : V, x ≠ y ∧ (system G).Inc (q, x) e ∧ (system G).Inc (q, y) e

/-- Every displayed lift edge is based at its displayed base node. -/
theorem mkEdge_basedAt
    {q t : Node G} {x y z : V} {hxy : G.Adj x y}
    {hext : q.ExtendsBy (edgeLetter hxy) t} :
    BasedAt q (mkEdge q t x y z hxy hext) := by
  refine ⟨x, y, hxy.ne, ?_, ?_⟩
  · exact inc_mkEdge_iff.mpr (Or.inl rfl)
  · exact inc_mkEdge_iff.mpr (Or.inr (Or.inl rfl))

/-- Any node witnessing `BasedAt` for a displayed lift edge is its displayed
base node. -/
theorem basedAt_eq_base_of_mkEdge
    {q r t : Node G} {x y z : V} {hxy : G.Adj x y}
    {hext : q.ExtendsBy (edgeLetter hxy) t}
    (hr : BasedAt r (mkEdge q t x y z hxy hext)) : r = q := by
  rcases hr with ⟨u, v, huv, hu, hv⟩
  rw [inc_mkEdge_iff] at hu hv
  by_contra hrq
  rcases hu with hu | hu | hu
  · exact hrq (congrArg Prod.fst hu)
  · exact hrq (congrArg Prod.fst hu)
  rcases hv with hv | hv | hv
  · exact hrq (congrArg Prod.fst hv)
  · exact hrq (congrArg Prod.fst hv)
  apply huv
  calc
    u = z := congrArg Prod.snd hu
    _ = v := (congrArg Prod.snd hv).symm

/-- A sequence-lift edge has a unique base node. -/
theorem basedAt_unique
    {q r : Node G} {e : Edge G}
    (hq : BasedAt q e) (hr : BasedAt r e) : q = r := by
  rcases e.2 with ⟨q0, t0, x0, y0, z0, hxy0, hext0, hset⟩
  have he : e = mkEdge q0 t0 x0 y0 z0 hxy0 hext0 := by
    apply Subtype.ext
    simpa only [mkEdge] using hset
  rw [he] at hq hr
  exact (basedAt_eq_base_of_mkEdge hq).trans
    (basedAt_eq_base_of_mkEdge hr).symm

/-- Every sequence-lift edge is based at some node. -/
theorem exists_basedAt (e : Edge G) : ∃ q : Node G, BasedAt q e := by
  rcases e.2 with ⟨q, t, x, y, z, hxy, hext, hset⟩
  have he : e = mkEdge q t x y z hxy hext := by
    apply Subtype.ext
    simpa only [mkEdge] using hset
  rw [he]
  exact ⟨q, mkEdge_basedAt⟩

/-- The canonical base node of a sequence-lift edge. -/
noncomputable def baseNode (e : Edge G) : Node G :=
  Classical.choose (exists_basedAt e)

/-- The selected canonical base node witnesses `BasedAt`. -/
theorem baseNode_basedAt (e : Edge G) : BasedAt (baseNode e) e :=
  Classical.choose_spec (exists_basedAt e)

/-- The canonical base node of an explicit lift edge is the displayed base
node. -/
theorem baseNode_mkEdge
    {q t : Node G} {x y z : V} {hxy : G.Adj x y}
    {hext : q.ExtendsBy (edgeLetter hxy) t} :
    baseNode (mkEdge q t x y z hxy hext) = q := by
  exact basedAt_unique (baseNode_basedAt _) mkEdge_basedAt

end SequenceLift
/-! ### Upstream module `Erdos593/TripleSystem/SequenceLiftBaseNormalForm.lean` -/

/-!
# Canonical normal forms for sequence-lift edges

The canonical base-node selector lets every lift edge be displayed using its
own selected base node.  At that node the edge has exactly its two graph-base
points; at every other node it has at most one point.
-/

namespace SequenceLift

variable {V : Type u} {G : _root_.SimpleGraph V}

/-- Every sequence-lift edge has a displayed representation whose source is
its canonical base node. -/
theorem exists_mkEdge_at_baseNode (e : Edge G) :
    ∃ (t : Node G) (x y z : V) (hxy : G.Adj x y)
      (hext : (baseNode e).ExtendsBy (edgeLetter hxy) t),
      e = mkEdge (baseNode e) t x y z hxy hext := by
  rcases e.2 with ⟨q, t, x, y, z, hxy, hext, hset⟩
  have he : e = mkEdge q t x y z hxy hext := by
    apply Subtype.ext
    simpa only [mkEdge] using hset
  have hq : q = baseNode e := by
    apply basedAt_unique (e := e)
    · rw [he]
      exact mkEdge_basedAt
    · exact baseNode_basedAt e
  subst q
  exact ⟨t, x, y, z, hxy, hext, he⟩

end SequenceLift
/-! ### Upstream module `Erdos593/TripleSystem/SequenceLiftTrace.lean` -/

/-!
# Linear trace uniqueness for sequence lifts

In a linear edge restriction, two sequence-lifted edges with the same
base trace and base pair must coincide.  This is the local rigidity fact
needed for the finite-trace decomposition.
-/

namespace SequenceLift

variable {V : Type u} {G : _root_.SimpleGraph V}

namespace Node

/-- The letter appended by a node extension is determined by its source and
target nodes. -/
theorem letter_eq_of_extendsBy_same_target
    {q t : Node G} {a b : Alphabet G}
    (ha : q.ExtendsBy a t) (hb : q.ExtendsBy b t) : a = b := by
  rcases ha with ⟨haLength, _, haLetter⟩
  rcases hb with ⟨hbLength, _, hbLetter⟩
  have hIndex : (⟨q.length, haLength⟩ : Set.Iio t.length) =
      ⟨q.length, hbLength⟩ := Subtype.ext (by rfl)
  calc
    a = t.entry ⟨q.length, haLength⟩ := haLetter.symm
    _ = t.entry ⟨q.length, hbLength⟩ := congrArg t.entry hIndex
    _ = b := hbLetter

end Node

/-- If two lifted-edge apexes agree over a common base trace, then the
underlying graph-edge letters agree. -/
theorem edgeLetter_eq_of_apex_eq
    {q t1 t2 : Node G} {x1 y1 x2 y2 z1 z2 : V}
    {hxy1 : G.Adj x1 y1} {hxy2 : G.Adj x2 y2}
    {hext1 : q.ExtendsBy (edgeLetter hxy1) t1}
    {hext2 : q.ExtendsBy (edgeLetter hxy2) t2}
    (hapex : (t1, z1) = (t2, z2)) :
    edgeLetter hxy1 = edgeLetter hxy2 := by
  have ht : t1 = t2 := congrArg Prod.fst hapex
  subst t2
  exact Node.letter_eq_of_extendsBy_same_target hext1 hext2

/-- In a linear restriction, two lifted edges extending the same trace by the
same base edge cannot differ. -/
theorem mkEdge_eq_of_same_basePair_of_linearTrace
    {S : Set (Edge G)}
    (hlin : ((system G).edgeRestriction S).Linear)
    {q t₁ t₂ : Node G} {x y z₁ z₂ : V}
    {hxy : G.Adj x y}
    {hext₁ : q.ExtendsBy (edgeLetter hxy) t₁}
    {hext₂ : q.ExtendsBy (edgeLetter hxy) t₂}
    (hmem₁ : mkEdge q t₁ x y z₁ hxy hext₁ ∈ S)
    (hmem₂ : mkEdge q t₂ x y z₂ hxy hext₂ ∈ S) :
    mkEdge q t₁ x y z₁ hxy hext₁ =
      mkEdge q t₂ x y z₂ hxy hext₂ := by
  let e₁ : S := ⟨mkEdge q t₁ x y z₁ hxy hext₁, hmem₁⟩
  let e₂ : S := ⟨mkEdge q t₂ x y z₂ hxy hext₂, hmem₂⟩
  let pₓ : (system G).EdgeSupport S :=
    ⟨(q, x), ⟨mkEdge q t₁ x y z₁ hxy hext₁, hmem₁,
      (inc_mkEdge_iff.mpr (Or.inl rfl))⟩⟩
  let pᵧ : (system G).EdgeSupport S :=
    ⟨(q, y), ⟨mkEdge q t₁ x y z₁ hxy hext₁, hmem₁,
      (inc_mkEdge_iff.mpr (Or.inr (Or.inl rfl)))⟩⟩
  have hpx₁ : ((system G).edgeRestriction S).Inc pₓ e₁ := by
    change (system G).Inc (q, x) (mkEdge q t₁ x y z₁ hxy hext₁)
    exact inc_mkEdge_iff.mpr (Or.inl rfl)
  have hpx₂ : ((system G).edgeRestriction S).Inc pₓ e₂ := by
    change (system G).Inc (q, x) (mkEdge q t₂ x y z₂ hxy hext₂)
    exact inc_mkEdge_iff.mpr (Or.inl rfl)
  have hpy₁ : ((system G).edgeRestriction S).Inc pᵧ e₁ := by
    change (system G).Inc (q, y) (mkEdge q t₁ x y z₁ hxy hext₁)
    exact inc_mkEdge_iff.mpr (Or.inr (Or.inl rfl))
  have hpy₂ : ((system G).edgeRestriction S).Inc pᵧ e₂ := by
    change (system G).Inc (q, y) (mkEdge q t₂ x y z₂ hxy hext₂)
    exact inc_mkEdge_iff.mpr (Or.inr (Or.inl rfl))
  have heq : e₁ = e₂ := by
    by_contra hne
    have hp : pₓ = pᵧ := hlin hne hpx₁ hpx₂ hpy₁ hpy₂
    apply hxy.ne
    exact congrArg Prod.snd (congrArg Subtype.val hp)
  simpa only [e₁, e₂] using congrArg Subtype.val heq

/-- In a linear restriction, a lifted edge is determined by its base trace,
its unordered base graph edge, and membership in the restriction. -/
theorem mkEdge_eq_of_same_edgeLetter_of_linearTrace
    {S : Set (Edge G)}
    (hlin : ((system G).edgeRestriction S).Linear)
    {q t1 t2 : Node G} {x1 y1 x2 y2 z1 z2 : V}
    {hxy1 : G.Adj x1 y1} {hxy2 : G.Adj x2 y2}
    {hext1 : q.ExtendsBy (edgeLetter hxy1) t1}
    {hext2 : q.ExtendsBy (edgeLetter hxy2) t2}
    (hletter : edgeLetter hxy1 = edgeLetter hxy2)
    (hmem1 : mkEdge q t1 x1 y1 z1 hxy1 hext1 ∈ S)
    (hmem2 : mkEdge q t2 x2 y2 z2 hxy2 hext2 ∈ S) :
    mkEdge q t1 x1 y1 z1 hxy1 hext1 =
      mkEdge q t2 x2 y2 z2 hxy2 hext2 := by
  have hpairs : s(x1, y1) = s(x2, y2) := congrArg Subtype.val hletter
  rcases Sym2.eq_iff.mp hpairs with h | h
  · rcases h with ⟨rfl, rfl⟩
    exact mkEdge_eq_of_same_basePair_of_linearTrace hlin hmem1 hmem2
  · rcases h with ⟨hxy, hyx⟩
    subst y2
    subst x2
    have hext2' : q.ExtendsBy (edgeLetter hxy1) t2 := by
      rwa [hletter]
    have hswap :
        mkEdge q t2 y1 x1 z2 hxy2 hext2 =
          mkEdge q t2 x1 y1 z2 hxy1 hext2' := by
      apply Subtype.ext
      ext p
      simp [mkEdge, or_left_comm]
    have hmem2' : mkEdge q t2 x1 y1 z2 hxy1 hext2' ∈ S := by
      rw [← hswap]
      exact hmem2
    exact (mkEdge_eq_of_same_basePair_of_linearTrace hlin hmem1 hmem2').trans
      hswap.symm

end SequenceLift

/-! ### Upstream module `Erdos593/TripleSystem/SequenceLiftBaseLetter.lean` -/

/-!
# Canonical trace letters for sequence-lift edges

Each sequence-lift edge has a unique unordered graph-edge letter at its
canonical base node.  Together with the canonical base node, that letter is a
trace key which is injective on every linear edge restriction.
-/

namespace SequenceLift

variable {V : Type u} {G : _root_.SimpleGraph V}

/-- `a` is the unordered base-graph letter of `e` in a representation at its
canonical base node. -/
def IsBaseLetter (e : Edge G) (a : Alphabet G) : Prop :=
  ∃ (t : Node G) (x y z : V) (hxy : G.Adj x y)
      (hext : (baseNode e).ExtendsBy (edgeLetter hxy) t),
    e = mkEdge (baseNode e) t x y z hxy hext ∧
      a = edgeLetter hxy

/-- Equality of two displayed lift edges at a common base node identifies
their apex points. -/
theorem apex_eq_of_mkEdge_eq_same_base
    {q t₁ t₂ : Node G} {x₁ y₁ z₁ x₂ y₂ z₂ : V}
    {hxy₁ : G.Adj x₁ y₁} {hxy₂ : G.Adj x₂ y₂}
    {hext₁ : q.ExtendsBy (edgeLetter hxy₁) t₁}
    {hext₂ : q.ExtendsBy (edgeLetter hxy₂) t₂}
    (heq :
      mkEdge q t₁ x₁ y₁ z₁ hxy₁ hext₁ =
        mkEdge q t₂ x₂ y₂ z₂ hxy₂ hext₂) :
    (t₁, z₁) = (t₂, z₂) := by
  have hinc :
      (system G).Inc (t₁, z₁) (mkEdge q t₂ x₂ y₂ z₂ hxy₂ hext₂) := by
    rw [← heq]
    exact inc_mkEdge_iff.mpr (Or.inr (Or.inr rfl))
  rcases inc_mkEdge_iff.mp hinc with h | h | h
  · exact
      (Node.ne_of_extendsBy hext₁ (congrArg Prod.fst h).symm).elim
  · exact
      (Node.ne_of_extendsBy hext₁ (congrArg Prod.fst h).symm).elim
  · exact h

/-- Every sequence-lift edge has a base letter. -/
theorem exists_isBaseLetter (e : Edge G) :
    ∃ a : Alphabet G, IsBaseLetter e a := by
  rcases exists_mkEdge_at_baseNode e with ⟨t, x, y, z, hxy, hext, he⟩
  exact ⟨edgeLetter hxy, t, x, y, z, hxy, hext, he, rfl⟩

/-- The base letter of a sequence-lift edge is unique. -/
theorem isBaseLetter_unique
    {e : Edge G} {a b : Alphabet G}
    (ha : IsBaseLetter e a) (hb : IsBaseLetter e b) :
    a = b := by
  rcases ha with ⟨t₁, x₁, y₁, z₁, hxy₁, hext₁, he₁, ha⟩
  rcases hb with ⟨t₂, x₂, y₂, z₂, hxy₂, hext₂, he₂, hb⟩
  have hmk :
      mkEdge (baseNode e) t₁ x₁ y₁ z₁ hxy₁ hext₁ =
        mkEdge (baseNode e) t₂ x₂ y₂ z₂ hxy₂ hext₂ :=
    he₁.symm.trans he₂
  have hapex : (t₁, z₁) = (t₂, z₂) :=
    apex_eq_of_mkEdge_eq_same_base hmk
  calc
    a = edgeLetter hxy₁ := ha
    _ = edgeLetter hxy₂ :=
      edgeLetter_eq_of_apex_eq
        (q := baseNode e) (hext1 := hext₁) (hext2 := hext₂) hapex
    _ = b := hb.symm

/-- The canonical unordered graph-edge letter of a sequence-lift edge. -/
noncomputable def baseLetter (e : Edge G) : Alphabet G :=
  Classical.choose (exists_isBaseLetter e)

/-- The canonical base letter satisfies its defining representation predicate. -/
theorem isBaseLetter_baseLetter (e : Edge G) :
    IsBaseLetter e (baseLetter e) :=
  Classical.choose_spec (exists_isBaseLetter e)

/-- An explicit lift edge has the letter used to construct it as its base
letter. -/
theorem isBaseLetter_mkEdge
    {q t : Node G} {x y z : V} {hxy : G.Adj x y}
    {hext : q.ExtendsBy (edgeLetter hxy) t} :
    IsBaseLetter (mkEdge q t x y z hxy hext) (edgeLetter hxy) := by
  simp only [IsBaseLetter, baseNode_mkEdge]
  exact ⟨t, x, y, z, hxy, hext, rfl, rfl⟩

/-- The canonical base letter recovers the displayed graph-edge letter. -/
theorem baseLetter_mkEdge
    {q t : Node G} {x y z : V} {hxy : G.Adj x y}
    {hext : q.ExtendsBy (edgeLetter hxy) t} :
    baseLetter (mkEdge q t x y z hxy hext) = edgeLetter hxy := by
  exact isBaseLetter_unique (isBaseLetter_baseLetter _) isBaseLetter_mkEdge

/-- On a linear restriction, the canonical base node and base letter determine
a sequence-lift edge. -/
theorem eq_of_same_baseNode_baseLetter_of_mem_of_linear
    {S : Set (Edge G)}
    (hlin : ((system G).edgeRestriction S).Linear)
    {e₁ e₂ : Edge G}
    (hmem₁ : e₁ ∈ S) (hmem₂ : e₂ ∈ S)
    (hbase : baseNode e₁ = baseNode e₂)
    (hletter : baseLetter e₁ = baseLetter e₂) :
    e₁ = e₂ := by
  rcases exists_mkEdge_at_baseNode e₁ with
    ⟨t₁, x₁, y₁, z₁, hxy₁, hext₁, he₁⟩
  rcases exists_mkEdge_at_baseNode e₂ with
    ⟨t₂, x₂, y₂, z₂, hxy₂, hext₂, he₂⟩
  have hext₂' : (baseNode e₁).ExtendsBy (edgeLetter hxy₂) t₂ := by
    rw [hbase]
    exact hext₂
  have he₂' : e₂ = mkEdge (baseNode e₁) t₂ x₂ y₂ z₂ hxy₂ hext₂' := by
    simpa only [hbase] using he₂
  have hbaseLetter₁ : baseLetter e₁ = edgeLetter hxy₁ := by
    rw [he₁]
    exact baseLetter_mkEdge
  have hbaseLetter₂ : baseLetter e₂ = edgeLetter hxy₂ := by
    rw [he₂']
    exact baseLetter_mkEdge
  have hdisplayedLetter : edgeLetter hxy₁ = edgeLetter hxy₂ := by
    calc
      edgeLetter hxy₁ = baseLetter e₁ := hbaseLetter₁.symm
      _ = baseLetter e₂ := hletter
      _ = edgeLetter hxy₂ := hbaseLetter₂
  have hmem₁' : mkEdge (baseNode e₁) t₁ x₁ y₁ z₁ hxy₁ hext₁ ∈ S := by
    rw [← he₁]
    exact hmem₁
  have hmem₂' : mkEdge (baseNode e₁) t₂ x₂ y₂ z₂ hxy₂ hext₂' ∈ S := by
    rw [← he₂']
    exact hmem₂
  calc
    e₁ = mkEdge (baseNode e₁) t₁ x₁ y₁ z₁ hxy₁ hext₁ := he₁
    _ = mkEdge (baseNode e₁) t₂ x₂ y₂ z₂ hxy₂ hext₂' :=
      mkEdge_eq_of_same_edgeLetter_of_linearTrace hlin hdisplayedLetter hmem₁' hmem₂'
    _ = e₂ := he₂'.symm

end SequenceLift
/-! ### Upstream module `Erdos593/TripleSystem/ObligatoryIsolatedReduction.lean` -/

/-!
# Isolated vertices do not affect obligatoriness

Deleting isolated vertices preserves all source edges.  The easy implication is
therefore just downward closure of appearance under a source embedding.  For
the converse, an embedding of the isolated reduction into an infinite host is
extended by sending the finitely many isolated vertices injectively into the
complement of its finite vertex image.  Since our embeddings are non-induced,
no condition on host edges involving these new vertices is required.
-/

section

open scoped Cardinal

namespace TripleSystem

variable {V W X : Type u} {E D A : Type v}
variable {F : TripleSystem V E} {G : TripleSystem X A}
variable {H : TripleSystem W D}

/-- The canonical embedding of the isolated-point reduction into the original
triple system. -/
def isolatedReductionEmbedding (F : TripleSystem V E) :
    F.isolatedReduction.Embedding F where
  vertex := ⟨Subtype.val, Subtype.val_injective⟩
  edge := id
  map_edge := by
    intro e
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, F.not_isolated_of_inc hx⟩, hx, rfl⟩

/-- Appearance is downward closed under embeddings of the source. -/
theorem Appears.of_sourceEmbedding (i : G.Embedding F) (hF : F.Appears H) :
    G.Appears H := by
  rcases hF with ⟨f⟩
  exact ⟨i.trans f⟩

/-- Obligatory systems are downward closed under embeddings of the source. -/
theorem IsObligatory.of_sourceEmbedding (i : G.Embedding F)
    (hF : F.IsObligatory) : G.IsObligatory := by
  intro Y B _ K hK
  exact (hF Y B K hK).of_sourceEmbedding i

/-- The identity vertex map is a proper colouring. -/
theorem identity_isProperColoring (H : TripleSystem W D) :
    H.IsProperColoring id := by
  intro e
  have hne : (H.edgeSet e).ncard ≠ 0 := by
    rw [H.edgeSet_ncard]
    decide
  obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero hne
  obtain ⟨y, hy, hyx⟩ := H.exists_other_incident e hx
  exact ⟨x, hx, y, hy, hyx.symm⟩

/-- The chromatic cardinal is bounded by the cardinality of the vertex type. -/
theorem chromaticCardinal_le_mk_vertices (H : TripleSystem W D) :
    H.chromaticCardinal ≤ #W :=
  (H.chromaticCardinal_le_mk_iff).2 ⟨id, H.identity_isProperColoring⟩

/-- An embedding of the isolated reduction of a finite triple system into an
infinite host extends to the whole source.  The new isolated vertices are sent
injectively into the complement of the old (finite) image. -/
noncomputable def Embedding.extendIsolatedReduction [Fintype V] [Infinite W]
    (f : F.isolatedReduction.Embedding H) : F.Embedding H := by
  classical
  let R : Set W := Set.range f.vertex
  have hR : R.Finite := Set.finite_range f.vertex
  letI : Infinite (Rᶜ : Set W) := hR.infinite_compl.to_subtype
  let toNat : {x : V // F.IsIsolated x} ↪ ℕ :=
    Classical.choice (nonempty_embedding_nat {x : V // F.IsIsolated x})
  let unused : {x : V // F.IsIsolated x} ↪ (Rᶜ : Set W) :=
    toNat.trans (Infinite.natEmbedding (Rᶜ : Set W))
  let vertexMap : V → W := fun x ↦
    if hx : F.IsIsolated x then (unused ⟨x, hx⟩ : W)
    else f.vertex ⟨x, hx⟩
  have vertexMap_injective : Function.Injective vertexMap := by
    intro x y hxy
    by_cases hx : F.IsIsolated x
    · by_cases hy : F.IsIsolated y
      · have hu : unused ⟨x, hx⟩ = unused ⟨y, hy⟩ := by
          apply Subtype.ext
          simpa [vertexMap, hx, hy] using hxy
        exact congrArg Subtype.val (unused.injective hu)
      · have hbad : (unused ⟨x, hx⟩ : W) ∈ R := by
          refine ⟨⟨y, hy⟩, ?_⟩
          simpa [vertexMap, hx, hy] using hxy.symm
        exact False.elim ((unused ⟨x, hx⟩).property hbad)
    · by_cases hy : F.IsIsolated y
      · have hbad : (unused ⟨y, hy⟩ : W) ∈ R := by
          refine ⟨⟨x, hx⟩, ?_⟩
          simpa [vertexMap, hx, hy] using hxy
        exact False.elim ((unused ⟨y, hy⟩).property hbad)
      · have hf : f.vertex ⟨x, hx⟩ = f.vertex ⟨y, hy⟩ := by
          simpa [vertexMap, hx, hy] using hxy
        exact congrArg Subtype.val (f.vertex.injective hf)
  refine
    { vertex := ⟨vertexMap, vertexMap_injective⟩
      edge := f.edge
      map_edge := ?_ }
  intro e
  calc
    vertexMap '' F.edgeSet e =
        f.vertex '' F.isolatedReduction.edgeSet e := by
      ext w
      constructor
      · rintro ⟨x, hxe, rfl⟩
        have hx : ¬F.IsIsolated x := F.not_isolated_of_inc hxe
        refine ⟨⟨x, hx⟩, hxe, ?_⟩
        simp [vertexMap, hx]
      · rintro ⟨x, hxe, rfl⟩
        refine ⟨x.1, hxe, ?_⟩
        simp [vertexMap, x.2]
    _ = H.edgeSet (f.edge e) := f.map_edge e

/-- The hard direction: if the isolated reduction of a finite triple system is
obligatory, then so is the original system. -/
theorem IsObligatory.of_isolatedReduction [Fintype V]
    (hF : F.isolatedReduction.IsObligatory) : F.IsObligatory := by
  intro Y B _ K hK
  obtain ⟨f⟩ := hF Y B K hK
  have hvertices : ℵ₀ ≤ #Y :=
    hK.le.trans K.chromaticCardinal_le_mk_vertices
  let : Infinite Y := Cardinal.aleph0_le_mk_iff.mp hvertices
  exact ⟨f.extendIsolatedReduction⟩

end TripleSystem

end

/-! ### Upstream module `Erdos593/TripleSystem/FiniteLinearImageTrace.lean` -/

/-!
# Finite linear image traces

An embedding is generally not induced, but its selected host-edge indices form
an exact edge restriction.  For a finite linear source this restriction is
finite, linear, and isomorphic to the source after isolated vertices have
been removed.
-/

namespace TripleSystem

namespace Embedding

variable {V : Type u} {E : Type v} {W : Type w} {D : Type x}
variable {F : TripleSystem V E} {H : TripleSystem W D}

/-- Removing isolated source vertices yields the same finite linear exact
trace for an arbitrary finite linear source. -/
theorem finiteLinear_isolatedReduction_imageTrace [Fintype E]
    (f : F.Embedding H) (hlinear : F.Linear) :
    let f' := (isolatedReductionEmbedding F).trans f
    f'.edgeImage.Finite ∧
      (H.edgeRestriction f'.edgeImage).Linear ∧
      Nonempty (Iso F.isolatedReduction (H.edgeRestriction f'.edgeImage)) := by
  dsimp
  have hlinear' : F.isolatedReduction.Linear :=
    F.isolatedReduction_linear hlinear
  refine ⟨Set.finite_range _, ?_, ?_⟩
  · exact ((isolatedReductionEmbedding F).trans f).imageEdgeRestriction_linear
      F.isolatedReduction_hasNoIsolatedPoints hlinear'
  · exact ⟨((isolatedReductionEmbedding F).trans f).imageEdgeRestrictionIso
      F.isolatedReduction_hasNoIsolatedPoints⟩

end Embedding

end TripleSystem

/-! ### Upstream module `Erdos593/TripleSystem/SequenceLiftFiniteTrace.lean` -/

/-!
# Finite canonical trace keys for sequence lifts

On every linear edge restriction, the canonical trace key from
`SequenceLiftBaseLetter` is injective.  This module records the resulting
extended-natural-cardinality, finite, and exact-natural-cardinality transfer.
In particular, the selected host edges of a finite linear source have one
canonical trace key per source edge.

The results are deliberately local to a specified linear restriction; they do
not assert global finiteness of arbitrary sequence-lift trace systems.
-/

/-! ### Upstream module `Erdos593/TripleSystem/SequenceLiftBaseFiber.lean` -/

/-!
# Canonical base fibres for sequence lifts

The canonical base node defines local fibres within any selected family of
sequence-lift edges.  On a linear edge restriction, the canonical base letter is
injective within each such fibre.  This supplies fibre-local cardinality
transfer without asserting that a global finite-trace decomposition exists.
-/

namespace SequenceLift

variable {V : Type u} {G : _root_.SimpleGraph V}

/-- The edges of a selected family whose canonical base node is `q`. -/
def baseFiber (S : Set (Edge G)) (q : Node G) : Set (Edge G) :=
  {e | e ∈ S ∧ baseNode e = q}

@[simp]
theorem mem_baseFiber {S : Set (Edge G)} {q : Node G} {e : Edge G} :
    e ∈ baseFiber S q ↔ e ∈ S ∧ baseNode e = q :=
  Iff.rfl

/-- Every canonical base fibre is a subfamily of its ambient edge family. -/
theorem baseFiber_subset (S : Set (Edge G)) (q : Node G) :
    baseFiber S q ⊆ S := by
  intro e he
  exact he.1

/-- On a linear restriction, a canonical base letter determines an edge inside
a fixed canonical base fibre. -/
theorem baseLetter_injOn_baseFiber_of_linear
    {S : Set (Edge G)} (q : Node G)
    (hlin : ((system G).edgeRestriction S).Linear) :
    Set.InjOn baseLetter (baseFiber S q) := by
  intro e₁ he₁ e₂ he₂ hletter
  exact eq_of_same_baseNode_baseLetter_of_mem_of_linear
    hlin he₁.1 he₂.1 (he₁.2.trans he₂.2.symm) hletter

end SequenceLift

/-! ### Upstream module `Erdos593/TripleSystem/SequenceLiftBaseApex.lean` -/

/-!
# Canonical apex points in sequence-lift base fibres

Every lift edge has one point away from its canonical base node. In a linear
canonical base fibre, that point is private to its own selected edge. These
are factor-local facts; this module makes no global trace-decomposition or
cardinality-sum claim.
-/

namespace SequenceLift

variable {V : Type u} {G : _root_.SimpleGraph V}

/-- The unique point of a lift edge lying away from its canonical base node. -/
def IsBaseApex (e : Edge G) (p : Point G) : Prop :=
  (system G).Inc p e ∧ p.1 ≠ baseNode e

/-- Every lift edge has exactly one point away from its canonical base node. -/
theorem existsUnique_isBaseApex (e : Edge G) :
    ∃! p : Point G, IsBaseApex e p := by
  rcases exists_mkEdge_at_baseNode e with ⟨t, x, y, z, hxy, hext, he⟩
  rw [he]
  refine ⟨(t, z), ?_, ?_⟩
  · constructor
    · exact inc_mkEdge_iff.mpr (Or.inr (Or.inr rfl))
    · simpa only [baseNode_mkEdge] using (Node.ne_of_extendsBy hext).symm
  · intro p hp
    rcases inc_mkEdge_iff.mp hp.1 with h | h | h
    · exfalso
      apply hp.2
      simp only [h, baseNode_mkEdge]
    · exfalso
      apply hp.2
      simp only [h, baseNode_mkEdge]
    · exact h

/-- The canonically chosen apex point of a sequence-lift edge. -/
noncomputable def baseApex (e : Edge G) : Point G :=
  Classical.choose (existsUnique_isBaseApex e).exists

/-- The canonical apex lies on its edge and is away from its base node. -/
theorem isBaseApex_baseApex (e : Edge G) :
    IsBaseApex e (baseApex e) :=
  Classical.choose_spec (existsUnique_isBaseApex e).exists

/-- The canonical apex is incident with its defining lift edge. -/
theorem inc_baseApex (e : Edge G) :
    (system G).Inc (baseApex e) e :=
  (isBaseApex_baseApex e).1

/-- The canonical apex lies over a node different from the canonical base. -/
theorem baseApex_node_ne_baseNode (e : Edge G) :
    (baseApex e).1 ≠ baseNode e :=
  (isBaseApex_baseApex e).2

/-- Any point satisfying the base-apex predicate is the chosen apex. -/
theorem eq_baseApex_of_isBaseApex {e : Edge G} {p : Point G}
    (hp : IsBaseApex e p) :
    p = baseApex e := by
  exact (existsUnique_isBaseApex e).unique hp (isBaseApex_baseApex e)

/-- The selected apex of an explicit lift edge is its displayed apex. -/
theorem baseApex_mkEdge
    {q t : Node G} {x y z : V} {hxy : G.Adj x y}
    {hext : q.ExtendsBy (edgeLetter hxy) t} :
    baseApex (mkEdge q t x y z hxy hext) = (t, z) := by
  symm
  apply eq_baseApex_of_isBaseApex
  constructor
  · exact inc_mkEdge_iff.mpr (Or.inr (Or.inr rfl))
  · simpa only [baseNode_mkEdge] using (Node.ne_of_extendsBy hext).symm

/-- Within one canonical base fibre of a linear restriction, an edge's apex is
incident with no other selected fibre edge. -/
theorem baseApex_inc_iff_eq_of_linear
    {S : Set (Edge G)} (q : Node G)
    (hlin : ((system G).edgeRestriction S).Linear)
    {e f : Edge G}
    (he : e ∈ baseFiber S q) (hf : f ∈ baseFiber S q) :
    (system G).Inc (baseApex e) f ↔ e = f := by
  constructor
  · intro hinc
    rcases exists_mkEdge_at_baseNode e with
      ⟨t₁, x₁, y₁, z₁, hxy₁, hext₁, he₁⟩
    rcases exists_mkEdge_at_baseNode f with
      ⟨t₂, x₂, y₂, z₂, hxy₂, hext₂, he₂⟩
    have hapex₁ : baseApex e = (t₁, z₁) := by
      rw [he₁]
      exact baseApex_mkEdge
    have hinc' : (system G).Inc (t₁, z₁) f := by
      rw [← hapex₁]
      exact hinc
    rw [he₂, inc_mkEdge_iff] at hinc'
    rcases hinc' with hcore | hcore | hapex
    · have hext₁' : q.ExtendsBy (edgeLetter hxy₁) t₁ := by
        simpa only [he.2] using hext₁
      have htq : t₁ ≠ q := (Node.ne_of_extendsBy hext₁').symm
      exact (htq ((congrArg Prod.fst hcore).trans hf.2)).elim
    · have hext₁' : q.ExtendsBy (edgeLetter hxy₁) t₁ := by
        simpa only [he.2] using hext₁
      have htq : t₁ ≠ q := (Node.ne_of_extendsBy hext₁').symm
      exact (htq ((congrArg Prod.fst hcore).trans hf.2)).elim
    · have hext₁' : q.ExtendsBy (edgeLetter hxy₁) t₁ := by
        simpa only [he.2] using hext₁
      have hext₂' : q.ExtendsBy (edgeLetter hxy₂) t₂ := by
        simpa only [hf.2] using hext₂
      have hletter : baseLetter e = baseLetter f := by
        calc
          baseLetter e = edgeLetter hxy₁ := by
            rw [he₁]
            exact baseLetter_mkEdge
          _ = edgeLetter hxy₂ :=
            edgeLetter_eq_of_apex_eq
              (q := q) (hext1 := hext₁') (hext2 := hext₂') hapex
          _ = baseLetter f := by
            rw [he₂]
            exact baseLetter_mkEdge.symm
      exact eq_of_same_baseNode_baseLetter_of_mem_of_linear
        hlin he.1 hf.1 (he.2.trans hf.2.symm) hletter
  · rintro rfl
    exact (isBaseApex_baseApex e).1

/-- The canonical apex assignment is injective inside every linear base fibre. -/
theorem baseApex_injOn_baseFiber_of_linear
    {S : Set (Edge G)} (q : Node G)
    (hlin : ((system G).edgeRestriction S).Linear) :
    Set.InjOn baseApex (baseFiber S q) := by
  intro e he f hf hapex
  apply (baseApex_inc_iff_eq_of_linear q hlin he hf).mp
  rw [hapex]
  exact (isBaseApex_baseApex f).1

end SequenceLift
/-! ### Upstream module `Erdos593/TripleSystem/SequenceLiftBaseIncidence.lean` -/

/-!
# Canonical incidence in one sequence-lift edge

This local normal form identifies the three points incident with a lift edge:
the two endpoints of its canonical base letter at the canonical base node,
and its canonical apex. It makes no claim about other edges or fibres.
-/

namespace SequenceLift

variable {V : Type u} (G : _root_.SimpleGraph V)

/-- A lift edge is incident exactly with the two base-letter points at its
canonical base node and with its canonical apex. -/
theorem inc_iff_baseNode_baseLetter_or_baseApex
    (e : Edge G) (p : Point G) :
    (system G).Inc p e ↔
      (p.1 = baseNode e ∧ p.2 ∈ (baseLetter e).1) ∨ p = baseApex e := by
  rcases exists_mkEdge_at_baseNode e with ⟨t, x, y, z, hxy, hext, he⟩
  rw [he, inc_mkEdge_iff, baseNode_mkEdge, baseLetter_mkEdge, baseApex_mkEdge]
  constructor
  · rintro (hp | hp | hp)
    · subst p
      left
      constructor
      · rfl
      · simp [edgeLetter]
    · subst p
      left
      constructor
      · rfl
      · simp [edgeLetter]
    · exact Or.inr hp
  · rintro (⟨hnode, hmem⟩ | hp)
    · change p.2 ∈ s(x, y) at hmem
      rcases Sym2.mem_iff.mp hmem with hx | hy
      · left
        exact Prod.ext hnode hx
      · right
        left
        exact Prod.ext hnode hy
    · exact Or.inr (Or.inr hp)

end SequenceLift
/-! ### Upstream module `Erdos593/TripleSystem/SequenceLiftBaseFiberSupport.lean` -/

/-!
# Pairwise support geometry of sequence-lift base fibres

This module isolates the strongest pairwise support consequence of linearity:
two distinct canonical base fibres have at most one supported point in common.
It is deliberately a pairwise result.  It does not establish the stronger
running-intersection condition required to assemble an arbitrary finite list
of fibres, since several singleton overlaps can still accumulate in one
assembly step.
-/

namespace SequenceLift

variable {V : Type u} {G : _root_.SimpleGraph V}

namespace Node

/-- If two nodes extend to one target and the first starts earlier, the first
already extends through the second. -/
theorem extendsBy_of_common_target_of_lt
    {q u t : Node G} {a b : Alphabet G}
    (hqt : q.ExtendsBy a t) (hut : u.ExtendsBy b t)
    (hqu : q.length < u.length) : q.ExtendsBy a u := by
  apply Exists.intro hqu
  constructor
  · intro i
    calc
      q.entry i = t.entry ⟨i.1, i.2.trans hqt.choose⟩ := hqt.choose_spec.1 i
      _ = t.entry ⟨i.1, (i.2.trans hqu).trans hut.choose⟩ := by
        exact congrArg t.entry (Subtype.ext rfl)
      _ = u.entry ⟨i.1, i.2.trans hqu⟩ :=
        (hut.choose_spec.1 ⟨i.1, i.2.trans hqu⟩).symm
  · calc
      u.entry ⟨q.length, hqu⟩ = t.entry ⟨q.length, hqu.trans hut.choose⟩ :=
        hut.choose_spec.1 ⟨q.length, hqu⟩
      _ = t.entry ⟨q.length, hqt.choose⟩ := by
        exact congrArg t.entry (Subtype.ext rfl)
      _ = a := hqt.choose_spec.2

/-- Two nodes of equal length that both extend to one target are equal. -/
theorem eq_of_common_target_of_length_eq
    {q u t : Node G} {a b : Alphabet G}
    (hqt : q.ExtendsBy a t) (hut : u.ExtendsBy b t)
    (hqu : q.length = u.length) : q = u := by
  cases q
  cases u
  cases hqu
  congr
  funext i
  calc
    _ = t.entry ⟨i.1, i.2.trans hqt.choose⟩ := hqt.choose_spec.1 i
    _ = t.entry ⟨i.1, i.2.trans hut.choose⟩ := by
      exact congrArg t.entry (Subtype.ext rfl)
    _ = _ := (hut.choose_spec.1 i).symm

end Node

/-- A point supported by two base fibres is an apex of the shorter fibre, and
the longer base node follows the shorter fibre's base letter. -/
theorem common_point_right_of_lt
    {S : Set (Edge G)} {q u : Node G} (hqlt : q.length < u.length)
    {p : Point G} {e f : Edge G}
    (he : e ∈ baseFiber S q) (hf : f ∈ baseFiber S u)
    (hpe : (system G).Inc p e) (hpf : (system G).Inc p f) :
    p = baseApex e ∧ q.ExtendsBy (baseLetter e) u := by
  rcases (inc_iff_baseNode_baseLetter_or_baseApex G e p).mp hpe with hpcore | hpApex
  · rcases (inc_iff_baseNode_baseLetter_or_baseApex G f p).mp hpf with hpucore | huApex
    · have hpq : p.1 = q := hpcore.1.trans he.2
      have hpu : p.1 = u := hpucore.1.trans hf.2
      have hqu : q = u := hpq.symm.trans hpu
      exact (hqlt.ne (congrArg Node.length hqu)).elim
    · rcases exists_mkEdge_at_baseNode f with ⟨t, x, y, z, hxy, hext, hfm⟩
      have hextu : u.ExtendsBy (edgeLetter hxy) t := by
        rw [hf.2] at hext
        exact hext
      have hapexf : baseApex f = (t, z) := by
        rw [hfm]
        exact baseApex_mkEdge
      have hpq : p.1 = q := hpcore.1.trans he.2
      have hqt : q = t := by
        calc
          q = p.1 := hpq.symm
          _ = (baseApex f).1 := congrArg Prod.fst huApex
          _ = t := congrArg Prod.fst hapexf
      have huq : u.length < q.length := by
        rw [hqt]
        exact hextu.choose
      exact (lt_asymm hqlt huq).elim
  · rcases (inc_iff_baseNode_baseLetter_or_baseApex G f p).mp hpf with hpucore | huApex
    · rcases exists_mkEdge_at_baseNode e with ⟨t, x, y, z, hxy, hext, hem⟩
      have hextq : q.ExtendsBy (edgeLetter hxy) t := by
        rw [he.2] at hext
        exact hext
      have hapexe : baseApex e = (t, z) := by
        rw [hem]
        exact baseApex_mkEdge
      have hpu : p.1 = u := hpucore.1.trans hf.2
      have htp : t = p.1 := by
        calc
          t = (baseApex e).1 := (congrArg Prod.fst hapexe).symm
          _ = p.1 := (congrArg Prod.fst hpApex).symm
      have htu : t = u := htp.trans hpu
      have hletter : baseLetter e = edgeLetter hxy := by
        rw [hem]
        exact baseLetter_mkEdge
      refine ⟨hpApex, ?_⟩
      rw [hletter]
      rw [← htu]
      exact hextq
    · rcases exists_mkEdge_at_baseNode e with ⟨t, x, y, z, hxy, hext, hem⟩
      rcases exists_mkEdge_at_baseNode f with ⟨v, w, r, s, hwr, hfext, hfm⟩
      have hextq : q.ExtendsBy (edgeLetter hxy) t := by
        rw [he.2] at hext
        exact hext
      have hextu : u.ExtendsBy (edgeLetter hwr) v := by
        rw [hf.2] at hfext
        exact hfext
      have hapexe : baseApex e = (t, z) := by
        rw [hem]
        exact baseApex_mkEdge
      have hapexf : baseApex f = (v, s) := by
        rw [hfm]
        exact baseApex_mkEdge
      have htv : t = v := by
        calc
          t = (baseApex e).1 := (congrArg Prod.fst hapexe).symm
          _ = p.1 := (congrArg Prod.fst hpApex).symm
          _ = (baseApex f).1 := congrArg Prod.fst huApex
          _ = v := congrArg Prod.fst hapexf
      have hextu' : u.ExtendsBy (edgeLetter hwr) t := by
        rw [htv]
        exact hextu
      have hletter : baseLetter e = edgeLetter hxy := by
        rw [hem]
        exact baseLetter_mkEdge
      refine ⟨hpApex, ?_⟩
      rw [hletter]
      exact Node.extendsBy_of_common_target_of_lt hextq hextu' hqlt

/-- Equal-length base fibres sharing an incident point have the same base
node. -/
theorem common_base_eq_of_length_eq
    {S : Set (Edge G)} {q u : Node G} (hqu : q.length = u.length)
    {p : Point G} {e f : Edge G}
    (he : e ∈ baseFiber S q) (hf : f ∈ baseFiber S u)
    (hpe : (system G).Inc p e) (hpf : (system G).Inc p f) : q = u := by
  rcases (inc_iff_baseNode_baseLetter_or_baseApex G e p).mp hpe with hpcore | hpApex
  · rcases (inc_iff_baseNode_baseLetter_or_baseApex G f p).mp hpf with hpucore | huApex
    · have hpq : p.1 = q := hpcore.1.trans he.2
      have hpu : p.1 = u := hpucore.1.trans hf.2
      exact hpq.symm.trans hpu
    · rcases exists_mkEdge_at_baseNode f with ⟨t, x, y, z, hxy, hext, hfm⟩
      have hextu : u.ExtendsBy (edgeLetter hxy) t := by
        rw [hf.2] at hext
        exact hext
      have hapexf : baseApex f = (t, z) := by
        rw [hfm]
        exact baseApex_mkEdge
      have hpq : p.1 = q := hpcore.1.trans he.2
      have hqt : q = t := by
        calc
          q = p.1 := hpq.symm
          _ = (baseApex f).1 := congrArg Prod.fst huApex
          _ = t := congrArg Prod.fst hapexf
      have huq : u.length < q.length := by
        rw [hqt]
        exact hextu.choose
      rw [hqu] at huq
      exact (lt_irrefl _ huq).elim
  · rcases (inc_iff_baseNode_baseLetter_or_baseApex G f p).mp hpf with hpucore | huApex
    · rcases exists_mkEdge_at_baseNode e with ⟨t, x, y, z, hxy, hext, hem⟩
      have hextq : q.ExtendsBy (edgeLetter hxy) t := by
        rw [he.2] at hext
        exact hext
      have hapexe : baseApex e = (t, z) := by
        rw [hem]
        exact baseApex_mkEdge
      have hpu : p.1 = u := hpucore.1.trans hf.2
      have htp : t = p.1 := by
        calc
          t = (baseApex e).1 := (congrArg Prod.fst hapexe).symm
          _ = p.1 := (congrArg Prod.fst hpApex).symm
      have htu : t = u := htp.trans hpu
      have hqut : q.length < u.length := by
        rw [← htu]
        exact hextq.choose
      rw [hqu] at hqut
      exact (lt_irrefl _ hqut).elim
    · rcases exists_mkEdge_at_baseNode e with ⟨t, x, y, z, hxy, hext, hem⟩
      rcases exists_mkEdge_at_baseNode f with ⟨v, w, r, s, hwr, hfext, hfm⟩
      have hextq : q.ExtendsBy (edgeLetter hxy) t := by
        rw [he.2] at hext
        exact hext
      have hextu : u.ExtendsBy (edgeLetter hwr) v := by
        rw [hf.2] at hfext
        exact hfext
      have hapexe : baseApex e = (t, z) := by
        rw [hem]
        exact baseApex_mkEdge
      have hapexf : baseApex f = (v, s) := by
        rw [hfm]
        exact baseApex_mkEdge
      have htv : t = v := by
        calc
          t = (baseApex e).1 := (congrArg Prod.fst hapexe).symm
          _ = p.1 := (congrArg Prod.fst hpApex).symm
          _ = (baseApex f).1 := congrArg Prod.fst huApex
          _ = v := congrArg Prod.fst hapexf
      have hextu' : u.ExtendsBy (edgeLetter hwr) t := by
        rw [htv]
        exact hextu
      exact Node.eq_of_common_target_of_length_eq hextq hextu' hqu

/-- Distinct canonical base fibres of a linear selected restriction have at
most one common supported point. -/
theorem baseFiber_support_inter_subsingleton_of_linear
    {S : Set (Edge G)} {q u : Node G}
    (hlin : ((system G).edgeRestriction S).Linear) (hne : q ≠ u) :
    (((system G).edgeSupportSet (baseFiber S q) ∩
      (system G).edgeSupportSet (baseFiber S u))).Subsingleton := by
  intro p hp r hr
  rcases hp with ⟨hpq, hpu⟩
  rcases hr with ⟨hrq, hru⟩
  rcases hpq with ⟨e, he, hpe⟩
  rcases hpu with ⟨f, hf, hpf⟩
  rcases hrq with ⟨e', he', hre⟩
  rcases hru with ⟨f', hf', hrf⟩
  rcases lt_trichotomy q.length u.length with hqlt | hqu | huqlt
  · rcases common_point_right_of_lt hqlt he hf hpe hpf with ⟨hpApex, hqe⟩
    rcases common_point_right_of_lt hqlt he' hf' hre hrf with ⟨hrApex, hqe'⟩
    have hletter : baseLetter e = baseLetter e' :=
      Node.letter_eq_of_extendsBy_same_target hqe hqe'
    have heq : e = e' :=
      eq_of_same_baseNode_baseLetter_of_mem_of_linear
        hlin he.1 he'.1 (he.2.trans he'.2.symm) hletter
    calc
      p = baseApex e := hpApex
      _ = baseApex e' := by rw [heq]
      _ = r := hrApex.symm
  · exact (hne (common_base_eq_of_length_eq hqu he hf hpe hpf)).elim
  · rcases common_point_right_of_lt (q := u) (u := q) huqlt hf he hpf hpe with
      ⟨hpApex, huf⟩
    rcases common_point_right_of_lt (q := u) (u := q) huqlt hf' he' hrf hre with
      ⟨hrApex, huf'⟩
    have hletter : baseLetter f = baseLetter f' :=
      Node.letter_eq_of_extendsBy_same_target huf huf'
    have hfeq : f = f' :=
      eq_of_same_baseNode_baseLetter_of_mem_of_linear
        hlin hf.1 hf'.1 (hf.2.trans hf'.2.symm) hletter
    calc
      p = baseApex f := hpApex
      _ = baseApex f' := by rw [hfeq]
      _ = r := hrApex.symm

end SequenceLift

/-! ### Upstream module `Erdos593/TripleSystem/SequenceLiftBaseFiberSupportBranchGeometry.lean` -/

/-!
# Branch geometry for sequence-lift base-fibre supports

This module exposes the elementary prefix geometry needed to audit possible
cycles in the finite base-fibre/support incidence graph.  It deliberately
contains no graph acyclicity conclusion: those cycle-level obligations remain
in the dedicated incidence-acyclicity module.
-/

namespace SequenceLift

variable {V : Type u} {G : _root_.SimpleGraph V}

namespace Node

/-- Extending through two successive nodes preserves the first prescribed
letter. -/
theorem ExtendsBy.trans
    {q u v : Node G} {a b : Alphabet G}
    (hqu : q.ExtendsBy a u) (huv : u.ExtendsBy b v) :
    q.ExtendsBy a v := by
  rcases hqu with ⟨hqu, hqu_entries, hqu_letter⟩
  rcases huv with ⟨huv, huv_entries, huv_letter⟩
  refine ⟨hqu.trans huv, ?_, ?_⟩
  · intro i
    calc
      q.entry i = u.entry ⟨i.1, i.2.trans hqu⟩ := hqu_entries i
      _ = v.entry ⟨i.1, (i.2.trans hqu).trans huv⟩ :=
        huv_entries ⟨i.1, i.2.trans hqu⟩
      _ = v.entry ⟨i.1, i.2.trans (hqu.trans huv)⟩ := by
        exact congrArg v.entry (Subtype.ext rfl)
  · calc
      v.entry ⟨q.length, hqu.trans huv⟩ =
          u.entry ⟨q.length, hqu⟩ :=
        (huv_entries ⟨q.length, hqu⟩).symm
      _ = a := hqu_letter

end Node

/-- Unpack a shared supported point of two fibres when the first base node is
strictly shorter. -/
theorem exists_baseFiber_edge_of_common_support_of_lt
    {S : Set (Edge G)} {q u : Node G} (hqu : q.length < u.length)
    {p : Point G}
    (hpq : p ∈ (system G).edgeSupportSet (baseFiber S q))
    (hpu : p ∈ (system G).edgeSupportSet (baseFiber S u)) :
    ∃ e ∈ baseFiber S q,
      p = baseApex e ∧ q.ExtendsBy (baseLetter e) u := by
  rcases hpq with ⟨e, he, hpe⟩
  rcases hpu with ⟨f, hf, hpf⟩
  exact ⟨e, he, (common_point_right_of_lt hqu he hf hpe hpf).1,
    (common_point_right_of_lt hqu he hf hpe hpf).2⟩

/-- Equal-length base fibres sharing a supported point have the same base
node. -/
theorem eq_of_common_support_of_length_eq
    {S : Set (Edge G)} {q u : Node G} (hqu : q.length = u.length)
    {p : Point G}
    (hpq : p ∈ (system G).edgeSupportSet (baseFiber S q))
    (hpu : p ∈ (system G).edgeSupportSet (baseFiber S u)) :
    q = u := by
  rcases hpq with ⟨e, he, hpe⟩
  rcases hpu with ⟨f, hf, hpf⟩
  exact common_base_eq_of_length_eq hqu he hf hpe hpf

/-- A branch out of `q` propagates across a shared supported point, provided
`q` is no longer than the new fibre and is not that fibre itself.  This is the
local induction step used when following the nontrivial arc of an incidence
cycle. -/
theorem Node.extendsBy_of_common_support_of_le
    {S : Set (Edge G)} {q u v : Node G} {a : Alphabet G}
    (hqu : q.ExtendsBy a u)
    (hqvle : q.length ≤ v.length) (hqvne : q ≠ v)
    {p : Point G}
    (hpu : p ∈ (system G).edgeSupportSet (baseFiber S u))
    (hpv : p ∈ (system G).edgeSupportSet (baseFiber S v)) :
    q.ExtendsBy a v := by
  rcases lt_trichotomy u.length v.length with huv | huv | hvu
  · rcases exists_baseFiber_edge_of_common_support_of_lt huv hpu hpv with
      ⟨e, he, hp, huv'⟩
    exact hqu.trans huv'
  · have huv' : u = v := eq_of_common_support_of_length_eq huv hpu hpv
    simpa [huv'] using hqu
  · rcases exists_baseFiber_edge_of_common_support_of_lt (S := S) (q := v) (u := u)
      hvu hpv hpu with ⟨e, he, hp, hvu'⟩
    have hqv : q.length < v.length := by
      rcases hqvle.eq_or_lt with hqv | hqv
      · exact (hqvne (Node.eq_of_common_target_of_length_eq hqu hvu' hqv)).elim
      · exact hqv
    exact Node.extendsBy_of_common_target_of_lt hqu hvu' hqv

end SequenceLift

/-! ### Upstream module `Erdos593/TripleSystem/SequenceLiftBaseFiberIndex.lean` -/

/-!
# Source indices for canonical sequence-lift base fibres

For an embedded source, a selected canonical base fibre is indexed by the
source edges whose images have that base node.  This module gives the exact
local cardinality bridge between the fibre, its base-letter image, and that
subtype of source-edge indices.  It deliberately does not assert a global
decomposition over all base nodes.
-/

/-! ### Upstream module `Erdos593/TripleSystem/SequenceLiftBaseFiberPartition.lean` -/

/-!
# Canonical base-fibre support for sequence lifts

The canonical base-node map partitions any selected family of sequence-lift
edges into its base fibres.  This module records only the set-theoretic
partition and the finite support inherited from a finite selected family.  In
particular, it supplies neither a finite trace decomposition nor a cardinality
sum over the fibres.
-/

namespace SequenceLift

variable {V : Type u} {G : _root_.SimpleGraph V}

/-- Canonical base nodes which occur in a selected family of lift edges. -/
def activeBaseNodes (S : Set (Edge G)) : Set (Node G) :=
  baseNode '' S

@[simp]
theorem mem_activeBaseNodes {S : Set (Edge G)} {q : Node G} :
    q ∈ activeBaseNodes S ↔ ∃ e ∈ S, baseNode e = q :=
  Iff.rfl

/-- Distinct canonical base nodes have disjoint fibres. -/
theorem baseFiber_disjoint {S : Set (Edge G)} {q₁ q₂ : Node G}
    (hneq : q₁ ≠ q₂) :
    Disjoint (baseFiber S q₁) (baseFiber S q₂) := by
  refine Set.disjoint_left.2 ?_
  intro e he₁ he₂
  exact hneq (he₁.2.symm.trans he₂.2)

/-- A finite selected family has finite canonical base-node support. -/
theorem finite_activeBaseNodes_of_finite {S : Set (Edge G)}
    (hS : S.Finite) :
    (activeBaseNodes S).Finite := by
  exact hS.image baseNode

end SequenceLift

/-! ### Upstream module `Erdos593/TripleSystem/SequenceLiftBaseFiberSupportIndex.lean` -/

/-!
# Finite active-base indexing for sequence-lift fibres

This module reindexes canonical base fibres by the exact subtype of active base
nodes and gives the finite support bound induced by a finite embedded source.
It does not assert a fibre-cardinality sum or a global finite-trace
decomposition.
-/

namespace SequenceLift

variable {V : Type u} {G : _root_.SimpleGraph V}

/-- The subtype of exactly the active canonical base nodes of a selected family. -/
abbrev activeBaseNodeIndex (S : Set (Edge G)) : Type u :=
  {q : Node G // q ∈ activeBaseNodes S}

/-- A finite selected family has a finite active-base index subtype. -/
theorem finite_activeBaseNodeIndex {S : Set (Edge G)}
    (hS : S.Finite) :
    Finite (activeBaseNodeIndex S) :=
  (finite_activeBaseNodes_of_finite hS).to_subtype

/-- A chosen finite enumeration of the active-base index subtype of a finite
selected family. This is supplied explicitly rather than as a global instance. -/
@[reducible]
noncomputable def activeBaseNodeIndexFintype {S : Set (Edge G)}
    (hS : S.Finite) : Fintype (activeBaseNodeIndex S) := by
  letI : Finite (activeBaseNodeIndex S) := finite_activeBaseNodeIndex hS
  exact Fintype.ofFinite _

end SequenceLift

/-! ### Upstream module `Erdos593/TripleSystem/SequenceLiftBaseFiberSupportIncidenceGraph.lean` -/

/-!
# Finite support-incidence graphs for sequence-lift base fibres

This module records the bipartite incidence graph between the active canonical
base fibres of a finite selected family and the points in its total support.
Unlike the projected support-overlap graph, a point shared by several fibres is
represented by one point-side vertex rather than a clique.  The module only
provides finite carriers and adjacency vocabulary; it does not assert an
acyclicity or ordering theorem.
-/

namespace SequenceLift

variable {V : Type u} {G : _root_.SimpleGraph V}

/-- The subtype of points in the total support of a selected edge family. -/
abbrev activeBaseFiberSupportPointIndex (S : Set (Edge G)) : Type u :=
  {p : Point G // p ∈ (system G).edgeSupportSet S}

/-- A finite selected family has a finite point-side support index subtype. -/
theorem finite_activeBaseFiberSupportPointIndex {S : Set (Edge G)}
    (hS : S.Finite) :
    Finite (activeBaseFiberSupportPointIndex S) :=
  ((system G).edgeSupportSet_finite hS).to_subtype

/-- A chosen finite enumeration of the point-side support index of a finite
selected family. This is supplied explicitly rather than as a global instance. -/
@[reducible]
noncomputable def activeBaseFiberSupportPointIndexFintype {S : Set (Edge G)}
    (hS : S.Finite) : Fintype (activeBaseFiberSupportPointIndex S) := by
  letI : Finite (activeBaseFiberSupportPointIndex S) :=
    finite_activeBaseFiberSupportPointIndex hS
  exact Fintype.ofFinite _

/-- The bipartite graph joining an active base-fibre index to each point in
that fibre's support.  The point-side carrier is the total support of `S`, so
it is finite whenever `S` is finite. -/
def baseFiberSupportIncidenceGraph (S : Set (Edge G)) :
    SimpleGraph
      (activeBaseNodeIndex S ⊕ activeBaseFiberSupportPointIndex S) :=
  SimpleGraph.fromRel fun x y =>
    match x, y with
    | .inl q, .inr p =>
        p.1 ∈ (system G).edgeSupportSet (baseFiber S q.1)
    | _, _ => False

/-- A fibre-side vertex is adjacent to a point-side vertex exactly when that
point belongs to the fibre support. -/
@[simp]
theorem baseFiberSupportIncidenceGraph_adj_inl_inr_iff
    {S : Set (Edge G)}
    {q : activeBaseNodeIndex S}
    {p : activeBaseFiberSupportPointIndex S} :
    (baseFiberSupportIncidenceGraph S).Adj (.inl q) (.inr p) ↔
      p.1 ∈ (system G).edgeSupportSet (baseFiber S q.1) := by
  simp [baseFiberSupportIncidenceGraph, SimpleGraph.fromRel_adj]

/-- The incidence relation is symmetric when read from point-side to
fibre-side vertices. -/
@[simp]
theorem baseFiberSupportIncidenceGraph_adj_inr_inl_iff
    {S : Set (Edge G)}
    {q : activeBaseNodeIndex S}
    {p : activeBaseFiberSupportPointIndex S} :
    (baseFiberSupportIncidenceGraph S).Adj (.inr p) (.inl q) ↔
      p.1 ∈ (system G).edgeSupportSet (baseFiber S q.1) := by
  simp [baseFiberSupportIncidenceGraph, SimpleGraph.fromRel_adj]

/-- There are no fibre-side to fibre-side incidence edges. -/
@[simp]
theorem not_baseFiberSupportIncidenceGraph_adj_inl_inl
    {S : Set (Edge G)}
    {q r : activeBaseNodeIndex S} :
    ¬ (baseFiberSupportIncidenceGraph S).Adj (.inl q) (.inl r) := by
  simp [baseFiberSupportIncidenceGraph, SimpleGraph.fromRel_adj]

/-- There are no point-side to point-side incidence edges. -/
@[simp]
theorem not_baseFiberSupportIncidenceGraph_adj_inr_inr
    {S : Set (Edge G)}
    {p r : activeBaseFiberSupportPointIndex S} :
    ¬ (baseFiberSupportIncidenceGraph S).Adj (.inr p) (.inr r) := by
  simp [baseFiberSupportIncidenceGraph, SimpleGraph.fromRel_adj]

end SequenceLift

/-! ### Upstream module `Erdos593/TripleSystem/SequenceLiftBaseFiberSupportIncidenceAcyclic.lean` -/

/-!
# Acyclicity of base-fibre support incidence graphs

The incidence graph has one vertex for each active canonical base fibre and
one for each point in the selected support.  In a linear restriction, a cycle
would propagate one initial base letter all the way around its fibre-side
vertices.  The two boundary support points would consequently arise from the
same base-fibre edge, contradicting simplicity of the cycle.
-/

namespace SequenceLift

variable {V : Type u} {G : _root_.SimpleGraph V}

private theorem incidence_cycle_exists_node_support
    {S : Set (Edge G)}
    {v : activeBaseNodeIndex S ⊕ activeBaseFiberSupportPointIndex S}
    (c : (baseFiberSupportIncidenceGraph S).Walk v v)
    (hc : c.IsCycle) :
    ∃ q : activeBaseNodeIndex S, (.inl q :
      activeBaseNodeIndex S ⊕ activeBaseFiberSupportPointIndex S) ∈ c.support := by
  cases v with
  | inl q =>
      refine ⟨q, ?_⟩
      simpa only [c.getVert_zero] using c.getVert_mem_support 0
  | inr p =>
      have hsnd := c.adj_snd hc.not_nil
      have hlen : 1 ≤ c.length := by
        have hthree := hc.three_le_length
        omega
      cases hs : c.snd with
      | inl q =>
          refine ⟨q, ?_⟩
          apply (c.mem_support_iff_exists_getVert).mpr
          refine ⟨1, ?_, hlen⟩
          simp [hs]
      | inr p' =>
          rw [hs] at hsnd
          exact (not_baseFiberSupportIncidenceGraph_adj_inr_inr hsnd).elim

/-- Rotate a cycle at a fibre-side vertex and expose its two endpoint
fibre--point--fibre segments. -/
private theorem rotated_incidence_cycle_boundary
    {S : Set (Edge G)}
    {v : activeBaseNodeIndex S ⊕ activeBaseFiberSupportPointIndex S}
    {q : activeBaseNodeIndex S}
    (c : (baseFiberSupportIncidenceGraph S).Walk v v)
    (hc : c.IsCycle)
    (hq : (.inl q : activeBaseNodeIndex S ⊕ activeBaseFiberSupportPointIndex S) ∈
      c.support) :
    ∃ r : (baseFiberSupportIncidenceGraph S).Walk (.inl q) (.inl q),
      r.IsCycle ∧
      (∀ x : activeBaseNodeIndex S ⊕ activeBaseFiberSupportPointIndex S,
        x ∈ r.support ↔ x ∈ c.support) ∧
      ∃ pL pR : activeBaseFiberSupportPointIndex S,
      ∃ uL uR : activeBaseNodeIndex S,
        r.snd = .inr pL ∧
        r.getVert 2 = .inl uL ∧
        r.getVert (r.length - 2) = .inl uR ∧
        r.penultimate = .inr pR ∧
        (baseFiberSupportIncidenceGraph S).Adj (.inl q) (.inr pL) ∧
        (baseFiberSupportIncidenceGraph S).Adj (.inr pL) (.inl uL) ∧
        (baseFiberSupportIncidenceGraph S).Adj (.inl uR) (.inr pR) ∧
        (baseFiberSupportIncidenceGraph S).Adj (.inr pR) (.inl q) ∧
        pL ≠ pR ∧ uL ≠ q ∧ uR ≠ q := by
  classical
  let r := c.rotate (.inl q) hq
  have hr : r.IsCycle := hc.rotate hq
  have hlen : 3 ≤ r.length := hr.three_le_length
  have hsnd : (baseFiberSupportIncidenceGraph S).Adj (.inl q) r.snd :=
    r.adj_snd hr.not_nil
  have hpen : (baseFiberSupportIncidenceGraph S).Adj r.penultimate (.inl q) :=
    r.adj_penultimate hr.not_nil
  cases hs : r.snd with
  | inl q' =>
      rw [hs] at hsnd
      exact (not_baseFiberSupportIncidenceGraph_adj_inl_inl hsnd).elim
  | inr pL =>
      cases hp : r.penultimate with
      | inl q' =>
          rw [hp] at hpen
          exact (not_baseFiberSupportIncidenceGraph_adj_inl_inl hpen).elim
      | inr pR =>
          have hLadj : (baseFiberSupportIncidenceGraph S).Adj (.inr pL)
              (r.getVert 2) := by
            rw [← hs]
            exact r.adj_getVert_succ (i := 1) (by omega)
          have hRadj : (baseFiberSupportIncidenceGraph S).Adj
              (r.getVert (r.length - 2)) (.inr pR) := by
            rw [← hp]
            have hindex : r.length - 2 + 1 = r.length - 1 := by omega
            change (baseFiberSupportIncidenceGraph S).Adj
              (r.getVert (r.length - 2)) (r.getVert (r.length - 1))
            rw [← hindex]
            exact r.adj_getVert_succ (i := r.length - 2) (by omega)
          cases hL : r.getVert 2 with
          | inr p =>
              rw [hL] at hLadj
              exact (not_baseFiberSupportIncidenceGraph_adj_inr_inr hLadj).elim
          | inl uL =>
              cases hR : r.getVert (r.length - 2) with
              | inr p =>
                  rw [hR] at hRadj
                  exact (not_baseFiberSupportIncidenceGraph_adj_inr_inr hRadj).elim
              | inl uR =>
                  refine ⟨r, hr, ?_, pL, pR, uL, uR, hs, hL, hR, hp,
                    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                  · intro x
                    dsimp [r]
                    exact c.mem_support_rotate_iff (.inl q) hq
                  · simpa [hs] using hsnd
                  · simpa [hL] using hLadj
                  · simpa [hR] using hRadj
                  · simpa [hp] using hpen
                  · intro hpLR
                    apply hr.snd_ne_penultimate
                    calc
                      r.snd = .inr pL := hs
                      _ = .inr pR := congrArg Sum.inr hpLR
                      _ = r.penultimate := hp.symm
                  · intro huL
                    have hEq : r.getVert 2 = (.inl q :
                        activeBaseNodeIndex S ⊕ activeBaseFiberSupportPointIndex S) := by
                      calc
                        r.getVert 2 = .inl uL := hL
                        _ = .inl q := congrArg Sum.inl huL
                    have hEnds := (hr.getVert_endpoint_iff (i := 2) (by omega)).mp hEq
                    omega
                  · intro huR
                    have hEq : r.getVert (r.length - 2) = (.inl q :
                        activeBaseNodeIndex S ⊕ activeBaseFiberSupportPointIndex S) := by
                      calc
                        r.getVert (r.length - 2) = .inl uR := hR
                        _ = .inl q := congrArg Sum.inl huR
                    have hEnds :=
                      (hr.getVert_endpoint_iff (i := r.length - 2) (by omega)).mp hEq
                    omega

private theorem incidence_getVert_even_is_node
    {S : Set (Edge G)} {q : activeBaseNodeIndex S}
    (r : (baseFiberSupportIncidenceGraph S).Walk (.inl q) (.inl q)) :
    ∀ k : ℕ, 2 * k ≤ r.length →
      ∃ u : activeBaseNodeIndex S, r.getVert (2 * k) = .inl u := by
  intro k
  induction k with
  | zero =>
      intro _
      exact ⟨q, by simp⟩
  | succ k ih =>
      intro hk
      have hbound : 2 * k + 2 ≤ r.length := by
        convert hk using 1
      rcases ih (by omega) with ⟨u, hu⟩
      have hmid : (baseFiberSupportIncidenceGraph S).Adj
          (.inl u) (r.getVert (2 * k + 1)) := by
        have hadj := r.adj_getVert_succ (i := 2 * k) (by omega)
        simpa [hu] using hadj
      cases hm : r.getVert (2 * k + 1) with
      | inl w =>
          rw [hm] at hmid
          exact (not_baseFiberSupportIncidenceGraph_adj_inl_inl hmid).elim
      | inr p =>
          have hnext : (baseFiberSupportIncidenceGraph S).Adj
              (.inr p) (r.getVert (2 * (k + 1))) := by
            rw [← hm]
            have hsuc : 2 * k + 1 < r.length := by omega
            have hadj := r.adj_getVert_succ (i := 2 * k + 1) hsuc
            have hindex : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
            rw [hindex] at hadj
            exact hadj
          cases hn : r.getVert (2 * (k + 1)) with
          | inl w => exact ⟨w, rfl⟩
          | inr p' =>
              rw [hn] at hnext
              exact (not_baseFiberSupportIncidenceGraph_adj_inr_inr hnext).elim

private theorem incidence_cycle_length_even
    {S : Set (Edge G)} {q : activeBaseNodeIndex S}
    (r : (baseFiberSupportIncidenceGraph S).Walk (.inl q) (.inl q)) :
    ∃ n : ℕ, r.length = 2 * n := by
  rcases Nat.even_or_odd' r.length with ⟨n, hn | hn⟩
  · exact ⟨n, hn⟩
  · have hle : 2 * n ≤ r.length := by omega
    rcases incidence_getVert_even_is_node r n hle with ⟨u, hu⟩
    have hadj := r.adj_getVert_succ (i := 2 * n) (by omega)
    have hend : r.getVert (2 * n + 1) = (.inl q :
        activeBaseNodeIndex S ⊕ activeBaseFiberSupportPointIndex S) := by
      rw [← hn]
      exact r.getVert_length
    rw [hu, hend] at hadj
    exact (not_baseFiberSupportIncidenceGraph_adj_inl_inl hadj).elim

private theorem incidence_cycle_node_ne_start
    {S : Set (Edge G)} {q : activeBaseNodeIndex S}
    (r : (baseFiberSupportIncidenceGraph S).Walk (.inl q) (.inl q))
    (hr : r.IsCycle) {i : ℕ} {u : activeBaseNodeIndex S}
    (hi : 0 < i) (hil : i < r.length)
    (hu : r.getVert i = .inl u) :
    q ≠ u := by
  intro hqu
  have hEq : r.getVert i = (.inl q :
      activeBaseNodeIndex S ⊕ activeBaseFiberSupportPointIndex S) := by
    calc
      r.getVert i = .inl u := hu
      _ = .inl q := congrArg Sum.inl hqu.symm
  have hEnds := (hr.getVert_endpoint_iff (i := i) (by omega)).mp hEq
  omega

/-- Propagate a fixed initial `ExtendsBy` branch along the fibre-side vertices
of an oriented incidence cycle. -/
private theorem extendsBy_along_incidence_cycle
    {S : Set (Edge G)} {q : activeBaseNodeIndex S}
    (r : (baseFiberSupportIncidenceGraph S).Walk (.inl q) (.inl q))
    (hr : r.IsCycle) {n : ℕ} (hlen : r.length = 2 * n)
    (hmin : ∀ u : activeBaseNodeIndex S,
      (.inl u : activeBaseNodeIndex S ⊕ activeBaseFiberSupportPointIndex S) ∈
        r.support → q.1.length ≤ u.1.length)
    {a : Alphabet G} {u1 : activeBaseNodeIndex S}
    (hu1 : r.getVert 2 = .inl u1)
    (hqu1 : q.1.ExtendsBy a u1.1) :
    ∀ k : ℕ, ∀ u : activeBaseNodeIndex S,
      1 ≤ k → k < n → r.getVert (2 * k) = .inl u → q.1.ExtendsBy a u.1 := by
  intro k
  induction k with
  | zero =>
      intro u hk
      omega
  | succ k ih =>
      intro u hk hkn hu
      cases k with
      | zero =>
          have htwo : 2 * Nat.succ 0 = 2 := by omega
          have hu' : r.getVert 2 = (.inl u :
              activeBaseNodeIndex S ⊕ activeBaseFiberSupportPointIndex S) := by
            rw [← htwo]
            exact hu
          have hEq : u = u1 := Sum.inl.inj (hu'.symm.trans hu1)
          subst u
          exact hqu1
      | succ k =>
          have hprev_le : 2 * Nat.succ k ≤ r.length := by
            rw [hlen]
            omega
          rcases incidence_getVert_even_is_node r (Nat.succ k) hprev_le with
            ⟨w, hw⟩
          have hprev : q.1.ExtendsBy a w.1 :=
            ih w (by omega) (by omega) hw
          have hmid_raw := r.adj_getVert_succ (i := 2 * Nat.succ k) (by
            rw [hlen]
            omega)
          cases hm : r.getVert (2 * Nat.succ k + 1) with
          | inl z =>
              rw [hw, hm] at hmid_raw
              exact (not_baseFiberSupportIncidenceGraph_adj_inl_inl hmid_raw).elim
          | inr p =>
              have hmid : (baseFiberSupportIncidenceGraph S).Adj (.inl w) (.inr p) := by
                simpa [hw, hm] using hmid_raw
              have hnext_raw := r.adj_getVert_succ (i := 2 * Nat.succ k + 1) (by
                rw [hlen]
                omega)
              have hindex : 2 * Nat.succ k + 1 + 1 =
                  2 * Nat.succ (Nat.succ k) := by omega
              rw [hindex, hm, hu] at hnext_raw
              have hnext : (baseFiberSupportIncidenceGraph S).Adj (.inr p) (.inl u) :=
                hnext_raw
              apply Node.extendsBy_of_common_support_of_le hprev
              · apply hmin u
                rw [← hu]
                exact r.getVert_mem_support _
              · intro hqu
                have hne : q ≠ u := incidence_cycle_node_ne_start r hr
                  (i := 2 * Nat.succ (Nat.succ k)) (u := u)
                  (by omega) (by rw [hlen]; omega) hu
                exact hne (Subtype.ext hqu)
              · exact baseFiberSupportIncidenceGraph_adj_inl_inr_iff.mp hmid
              · exact baseFiberSupportIncidenceGraph_adj_inr_inl_iff.mp hnext

/-- In a finite linear selected family, the bipartite incidence graph of
active canonical base fibres and their supported points has no simple cycle. -/
theorem baseFiberSupportIncidenceGraph_isAcyclic_of_finite_linear
    {S : Set (Edge G)} (_hS : S.Finite)
    (hlinear : ((system G).edgeRestriction S).Linear) :
    (baseFiberSupportIncidenceGraph S).IsAcyclic := by
  classical
  intro v c hc
  rcases incidence_cycle_exists_node_support c hc with ⟨q0, hq0⟩
  let Q : Set (activeBaseNodeIndex S) :=
    {q | (.inl q : activeBaseNodeIndex S ⊕ activeBaseFiberSupportPointIndex S) ∈
      c.support}
  have hQ : Q.Nonempty := by
    refine ⟨q0, ?_⟩
    simpa only [Q, Set.mem_ofPred_eq] using hq0
  let q : activeBaseNodeIndex S :=
    Function.argminOn (fun q : activeBaseNodeIndex S => q.1.length) Q hQ
  have hq : (.inl q : activeBaseNodeIndex S ⊕ activeBaseFiberSupportPointIndex S) ∈
      c.support := by
    change q ∈ Q
    exact Function.argminOn_mem _ Q hQ
  have hmin : ∀ u : activeBaseNodeIndex S,
      (.inl u : activeBaseNodeIndex S ⊕ activeBaseFiberSupportPointIndex S) ∈
        c.support → q.1.length ≤ u.1.length := by
    intro u hu
    dsimp only [q]
    exact Function.argminOn_le
      (fun q : activeBaseNodeIndex S => q.1.length) Q hu
  rcases rotated_incidence_cycle_boundary c hc hq with
    ⟨r, hr, hrsupp, pL, pR, uL, uR, hs, hL, hR, hp,
      hqL, hpLuL, huRpR, hpRq, hpLR, huLq, huRq⟩
  have hminR : ∀ u : activeBaseNodeIndex S,
      (.inl u : activeBaseNodeIndex S ⊕ activeBaseFiberSupportPointIndex S) ∈
        r.support → q.1.length ≤ u.1.length := by
    intro u hu
    exact hmin u ((hrsupp _).mp hu)
  have hpLq : pL.1 ∈ (system G).edgeSupportSet (baseFiber S q.1) :=
    baseFiberSupportIncidenceGraph_adj_inl_inr_iff.mp hqL
  have hpLuL : pL.1 ∈ (system G).edgeSupportSet (baseFiber S uL.1) :=
    baseFiberSupportIncidenceGraph_adj_inr_inl_iff.mp hpLuL
  have huLmem : (.inl uL : activeBaseNodeIndex S ⊕ activeBaseFiberSupportPointIndex S) ∈
      r.support := by
    rw [← hL]
    exact r.getVert_mem_support 2
  have hqlt : q.1.length < uL.1.length := by
    rcases (hminR uL huLmem).eq_or_lt with hEq | hlt
    · exfalso
      apply huLq
      apply Subtype.ext
      exact (eq_of_common_support_of_length_eq hEq hpLq hpLuL).symm
    · exact hlt
  rcases exists_baseFiber_edge_of_common_support_of_lt hqlt hpLq hpLuL with
    ⟨eL, heL, hpL, hquL⟩
  rcases incidence_cycle_length_even r with ⟨n, hlen⟩
  have hn2 : 2 ≤ n := by
    have hthree := hr.three_le_length
    rw [hlen] at hthree
    omega
  have hbranch := extendsBy_along_incidence_cycle r hr hlen hminR hL hquL
  have hquR : q.1.ExtendsBy (baseLetter eL) uR.1 := by
    apply hbranch (n - 1) uR
    · omega
    · omega
    · have hindex : 2 * (n - 1) = r.length - 2 := by
        rw [hlen]
        omega
      calc
        r.getVert (2 * (n - 1)) = r.getVert (r.length - 2) := by
          rw [hindex]
        _ = .inl uR := hR
  have hpRq' : pR.1 ∈ (system G).edgeSupportSet (baseFiber S q.1) :=
    baseFiberSupportIncidenceGraph_adj_inr_inl_iff.mp hpRq
  have hpRuR : pR.1 ∈ (system G).edgeSupportSet (baseFiber S uR.1) :=
    baseFiberSupportIncidenceGraph_adj_inl_inr_iff.mp huRpR
  rcases exists_baseFiber_edge_of_common_support_of_lt hquR.choose hpRq' hpRuR with
    ⟨eR, heR, hpR, hquR'⟩
  have hletter : baseLetter eL = baseLetter eR :=
    Node.letter_eq_of_extendsBy_same_target hquR hquR'
  have heq : eL = eR :=
    baseLetter_injOn_baseFiber_of_linear q.1 hlinear heL heR hletter
  apply hpLR
  apply Subtype.ext
  calc
    pL.1 = baseApex eL := hpL
    _ = baseApex eR := congrArg baseApex heq
    _ = pR.1 := hpR.symm

end SequenceLift

/-! ### Upstream module `Erdos593/TripleSystem/SequenceLiftBaseFiberSupportForestOrder.lean` -/

/-!
# Leaf-elimination orders for finite forests

This is the graph-theoretic core needed when a support-overlap graph is
acyclic.  Every finite induced subgraph of a forest has an isolated vertex or
a leaf, so its vertices can be ordered such that each vertex has at most one
neighbour later in the order.
-/

section
open _root_.SimpleGraph

variable {V : Type u}

/-- A nonempty finite acyclic graph has a vertex with at most one neighbour.

The result deliberately includes isolated vertices: this makes it apply to
arbitrary induced subgraphs during leaf elimination. -/
theorem _root_.SimpleGraph.IsAcyclic.exists_vertex_adj_unique
    {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] [Nonempty V]
    (hG : G.IsAcyclic) :
    ∃ q : V, ∀ ⦃u w : V⦄, G.Adj q u → G.Adj q w → u = w := by
  classical
  let x : V := Classical.choice (inferInstance : Nonempty V)
  by_cases hx : G.degree x = 0
  · refine ⟨x, ?_⟩
    intro u w hxu _
    have hpos : 0 < G.degree x := (G.degree_pos_iff_exists_adj x).mpr ⟨u, hxu⟩
    omega
  · have hpos : 0 < G.degree x := Nat.pos_of_ne_zero hx
    obtain ⟨y, hxy⟩ := (G.degree_pos_iff_exists_adj x).mp hpos
    let c : G.ConnectedComponent := G.connectedComponentMk x
    have hxc : x ∈ c := by
      exact SimpleGraph.ConnectedComponent.connectedComponentMk_mem (G := G)
    have hyc : y ∈ c := c.mem_supp_of_adj_mem_supp hxc hxy
    have hne : (⟨x, hxc⟩ : c) ≠ ⟨y, hyc⟩ := by
      intro h
      exact hxy.ne (congrArg Subtype.val h)
    let : Nontrivial c := ⟨⟨x, hxc⟩, ⟨y, hyc⟩, hne⟩
    obtain ⟨q, hq⟩ := (hG.isTree_connectedComponent c).exists_vert_degree_one_of_nontrivial
    have huniq : ∃! z : c, c.toSimpleGraph.Adj q z :=
      (SimpleGraph.degree_eq_one_iff_existsUnique_adj).mp hq
    refine ⟨q, ?_⟩
    intro u w hqu hqw
    have huc : u ∈ c := c.mem_supp_of_adj_mem_supp q.property hqu
    have hwc : w ∈ c := c.mem_supp_of_adj_mem_supp q.property hqw
    have hqu' : c.toSimpleGraph.Adj q ⟨u, huc⟩ :=
      (c.toSimpleGraph_adj q.property huc).mpr hqu
    have hqw' : c.toSimpleGraph.Adj q ⟨w, hwc⟩ :=
      (c.toSimpleGraph_adj q.property hwc).mpr hqw
    exact congrArg Subtype.val (huniq.unique hqu' hqw')

end

/-! ### Upstream module `Erdos593/TripleSystem/SequenceLiftBaseFiberSupportIncidenceForestOrder.lean` -/

/-!
# Dynamic leaf orders for bipartite incidence forests

For a finite set of left vertices in a bipartite forest, this module produces
an order in which each left vertex shares at most one right vertex with its
remaining tail.  The right-side carrier is pruned at every induction step to
points adjacent to at least two currently remaining left vertices.  This is
strictly weaker than requiring the projected left-overlap graph to be a
forest: many left vertices may share one common right vertex.

The sequence-lift-specific incidence graph is connected to this generic core
in a later module.
-/

section
open _root_.SimpleGraph

variable {A : Type u} {P : Type v}

/-- The undirected bipartite graph induced by a left-to-right relation. -/
def _root_.SimpleGraph.bipartiteIncidenceGraph (r : A → P → Prop) : SimpleGraph (A ⊕ P) :=
  SimpleGraph.fromRel fun x y =>
    match x, y with
    | .inl a, .inr p => r a p
    | _, _ => False

/-- The left-to-right adjacency predicate of `bipartiteIncidenceGraph`. -/
@[simp]
theorem _root_.SimpleGraph.bipartiteIncidenceGraph_adj_inl_inr_iff
    (r : A → P → Prop) (a : A) (p : P) :
    (bipartiteIncidenceGraph r).Adj (.inl a) (.inr p) ↔ r a p := by
  simp [bipartiteIncidenceGraph]

/-- The right-to-left adjacency predicate of `bipartiteIncidenceGraph`. -/
@[simp]
theorem _root_.SimpleGraph.bipartiteIncidenceGraph_adj_inr_inl_iff
    (r : A → P → Prop) (a : A) (p : P) :
    (bipartiteIncidenceGraph r).Adj (.inr p) (.inl a) ↔ r a p := by
  simp [bipartiteIncidenceGraph]

/-- Right vertices incident to at least two members of a finite left set. -/
def _root_.SimpleGraph.sharedRightPoints (r : A → P → Prop)
    [Fintype P] [DecidableEq P] [DecidableRel r]
    (t : Finset A) : Finset P :=
  Finset.univ.filter fun p => 2 ≤ (t.filter fun a => r a p).card

/-- The dynamically pruned incidence carrier: all current left vertices and
only right vertices shared by at least two of them. -/
def _root_.SimpleGraph.bipartitePruneVertices (r : A → P → Prop)
    [Fintype P] [DecidableEq A] [DecidableEq P] [DecidableRel r]
    (t : Finset A) : Finset (A ⊕ P) :=
  (t.image Sum.inl) ∪ ((sharedRightPoints r t).image Sum.inr)

@[simp]
theorem _root_.SimpleGraph.mem_sharedRightPoints
    (r : A → P → Prop) [Fintype P] [DecidableEq P] [DecidableRel r]
    (t : Finset A) (p : P) :
    p ∈ sharedRightPoints r t ↔ 2 ≤ (t.filter fun a => r a p).card := by
  simp [sharedRightPoints]

@[simp]
theorem _root_.SimpleGraph.mem_bipartitePruneVertices_inl
    (r : A → P → Prop) [Fintype P]
    [DecidableEq A] [DecidableEq P] [DecidableRel r]
    (t : Finset A) (a : A) :
    .inl a ∈ bipartitePruneVertices r t ↔ a ∈ t := by
  simp [bipartitePruneVertices]

@[simp]
theorem _root_.SimpleGraph.mem_bipartitePruneVertices_inr
    (r : A → P → Prop) [Fintype P]
    [DecidableEq A] [DecidableEq P] [DecidableRel r]
    (t : Finset A) (p : P) :
    .inr p ∈ bipartitePruneVertices r t ↔ p ∈ sharedRightPoints r t := by
  simp [bipartitePruneVertices]

/-- A left-vertex order in which every head shares at most one right point
with a member of its remaining tail. -/
def _root_.SimpleGraph.bipartiteTailPointSubsingleton (r : A → P → Prop) : List A → Prop
  | [] => True
  | a :: tail =>
      bipartiteTailPointSubsingleton r tail ∧
        ∀ p p', r a p → r a p' →
          (∃ b ∈ tail, r b p) →
          (∃ c ∈ tail, r c p') → p = p'

/-- In a nonempty finite left set of a bipartite forest, some left vertex has
at most one neighbour in the dynamically pruned incidence graph.  A right
leaf is impossible because every retained right vertex has two left
neighbours. -/
theorem _root_.SimpleGraph.IsAcyclic.exists_bipartiteLeftVertex_adj_unique
    (r : A → P → Prop) [Fintype P] [DecidableEq A] [DecidableEq P]
    [DecidableRel r] (hG : (bipartiteIncidenceGraph r).IsAcyclic)
    {t : Finset A} (ht : t.Nonempty) :
    ∃ a ∈ t, ∀ ⦃z w : A ⊕ P⦄,
      z ∈ bipartitePruneVertices r t →
      w ∈ bipartitePruneVertices r t →
      (bipartiteIncidenceGraph r).Adj (.inl a) z →
      (bipartiteIncidenceGraph r).Adj (.inl a) w → z = w := by
  classical
  let s : Finset (A ⊕ P) := bipartitePruneVertices r t
  have hs : s.Nonempty := by
    obtain ⟨a, ha⟩ := ht
    exact ⟨.inl a, (mem_bipartitePruneVertices_inl r t a).mpr ha⟩
  let : Nonempty s := hs.to_subtype
  obtain ⟨q, hq⟩ :=
    SimpleGraph.IsAcyclic.exists_vertex_adj_unique
      (hG.induce (↑s : Set (A ⊕ P)))
  rcases q with ⟨q, hqmem⟩
  rcases q with a | p
  · have ha : a ∈ t := (mem_bipartitePruneVertices_inl r t a).mp hqmem
    refine ⟨a, ha, ?_⟩
    intro z w hz hw haz haw
    let qa : ↑(↑s : Set (A ⊕ P)) := ⟨.inl a, hqmem⟩
    let z' : ↑(↑s : Set (A ⊕ P)) := ⟨z, hz⟩
    let w' : ↑(↑s : Set (A ⊕ P)) := ⟨w, hw⟩
    have haz' :
        (SimpleGraph.induce (↑s : Set (A ⊕ P))
          (bipartiteIncidenceGraph r)).Adj qa z' := by
      rw [SimpleGraph.induce_adj]
      change (bipartiteIncidenceGraph r).Adj (.inl a) z
      exact haz
    have haw' :
        (SimpleGraph.induce (↑s : Set (A ⊕ P))
          (bipartiteIncidenceGraph r)).Adj qa w' := by
      rw [SimpleGraph.induce_adj]
      change (bipartiteIncidenceGraph r).Adj (.inl a) w
      exact haw
    have heq : z' = w' := hq haz' haw'
    simpa [z', w'] using congrArg Subtype.val heq
  · have hp : p ∈ sharedRightPoints r t :=
      (mem_bipartitePruneVertices_inr r t p).mp hqmem
    have hcard : 2 ≤ (t.filter fun a => r a p).card :=
      (mem_sharedRightPoints r t p).mp hp
    have htwo : 1 < (t.filter fun a => r a p).card := by
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp htwo
    rcases Finset.mem_filter.mp ha with ⟨ha, hap⟩
    rcases Finset.mem_filter.mp hb with ⟨hb, hbp⟩
    have hma : (.inl a : A ⊕ P) ∈ s :=
      (mem_bipartitePruneVertices_inl r t a).mpr ha
    have hmb : (.inl b : A ⊕ P) ∈ s :=
      (mem_bipartitePruneVertices_inl r t b).mpr hb
    let qa : ↑(↑s : Set (A ⊕ P)) := ⟨.inr p, hqmem⟩
    let za : ↑(↑s : Set (A ⊕ P)) := ⟨.inl a, hma⟩
    let zb : ↑(↑s : Set (A ⊕ P)) := ⟨.inl b, hmb⟩
    have hqza :
        (SimpleGraph.induce (↑s : Set (A ⊕ P))
          (bipartiteIncidenceGraph r)).Adj qa za := by
      rw [SimpleGraph.induce_adj]
      change (bipartiteIncidenceGraph r).Adj (.inr p) (.inl a)
      exact (bipartiteIncidenceGraph_adj_inr_inl_iff r a p).mpr hap
    have hqzb :
        (SimpleGraph.induce (↑s : Set (A ⊕ P))
          (bipartiteIncidenceGraph r)).Adj qa zb := by
      rw [SimpleGraph.induce_adj]
      change (bipartiteIncidenceGraph r).Adj (.inr p) (.inl b)
      exact (bipartiteIncidenceGraph_adj_inr_inl_iff r b p).mpr hbp
    have heq : za = zb := hq hqza hqzb
    have heq' : (.inl a : A ⊕ P) = .inl b := by
      simpa [za, zb] using congrArg Subtype.val heq
    exact False.elim (hab (Sum.inl.inj heq'))

/-- Every finite set of left vertices in an acyclic bipartite incidence graph
has a noduplicated order with at most one shared right point at every head.
The point carrier is recomputed after each removal. -/
theorem _root_.SimpleGraph.IsAcyclic.exists_finset_bipartiteTailPointSubsingletonOrder
    (r : A → P → Prop) [Fintype P] [DecidableEq A] [DecidableEq P]
    [DecidableRel r] (hG : (bipartiteIncidenceGraph r).IsAcyclic)
    (t : Finset A) :
    ∃ l : List A,
      l.Nodup ∧ l.toFinset = t ∧ bipartiteTailPointSubsingleton r l := by
  classical
  induction t using Finset.strongInduction with
  | H t ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨a, ha, hleaf⟩ := hG.exists_bipartiteLeftVertex_adj_unique r ht
      obtain ⟨l, hlnd, hlt, hlcoh⟩ :=
        ih (t.erase a) (Finset.erase_ssubset ha)
      refine ⟨a :: l, ?_, ?_, ?_⟩
      · rw [List.nodup_cons]
        refine ⟨?_, hlnd⟩
        intro hal
        have hae : a ∈ t.erase a := by
          rw [← hlt]
          exact List.mem_toFinset.mpr hal
        exact (Finset.mem_erase.mp hae).1 rfl
      · rw [List.toFinset_cons, hlt, Finset.insert_erase ha]
      · change bipartiteTailPointSubsingleton r l ∧
          ∀ p p', r a p → r a p' →
            (∃ b ∈ l, r b p) →
            (∃ c ∈ l, r c p') → p = p'
        refine ⟨hlcoh, ?_⟩
        intro p p' hap hap' hpt hp't
        rcases hpt with ⟨b, hb, hbp⟩
        rcases hp't with ⟨c, hc, hcp'⟩
        have hbe : b ∈ t.erase a := by
          rw [← hlt]
          exact List.mem_toFinset.mpr hb
        have hce : c ∈ t.erase a := by
          rw [← hlt]
          exact List.mem_toFinset.mpr hc
        have hbT : b ∈ t := (Finset.mem_erase.mp hbe).2
        have hcT : c ∈ t := (Finset.mem_erase.mp hce).2
        have hab : a ≠ b := by
          intro hab
          subst b
          exact (Finset.mem_erase.mp hbe).1 rfl
        have hac : a ≠ c := by
          intro hac
          subst c
          exact (Finset.mem_erase.mp hce).1 rfl
        have hpactive : (.inr p : A ⊕ P) ∈ bipartitePruneVertices r t := by
          rw [mem_bipartitePruneVertices_inr]
          rw [mem_sharedRightPoints]
          have hcard : 1 < (t.filter fun x => r x p).card :=
            Finset.one_lt_card.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hap⟩,
              b, Finset.mem_filter.mpr ⟨hbT, hbp⟩, hab⟩
          omega
        have hp'active : (.inr p' : A ⊕ P) ∈ bipartitePruneVertices r t := by
          rw [mem_bipartitePruneVertices_inr]
          rw [mem_sharedRightPoints]
          have hcard : 1 < (t.filter fun x => r x p').card :=
            Finset.one_lt_card.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hap'⟩,
              c, Finset.mem_filter.mpr ⟨hcT, hcp'⟩, hac⟩
          omega
        exact Sum.inr.inj (hleaf hpactive hp'active
          ((bipartiteIncidenceGraph_adj_inl_inr_iff r a p).mpr hap)
          ((bipartiteIncidenceGraph_adj_inl_inr_iff r a p').mpr hap'))
    · have htempty : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      subst t
      exact ⟨[], by simp, by simp, trivial⟩

end

/-! ### Upstream module `Erdos593/TripleSystem/SequenceLiftBaseLetterSubgraph.lean` -/

/-!
# Graph factors generated by canonical base letters

A selected set of canonical base letters determines an exact subgraph of the
host graph. This module supplies only that graph-side construction and its
finite-carrier and selected-edge interfaces; it does not assert an expansion
isomorphism for a sequence-lift fibre.
-/

namespace SequenceLift

variable {V : Type u} (G : _root_.SimpleGraph V)

/-- The host subgraph whose edges are exactly a selected set of canonical
base letters. -/
noncomputable def baseLetterSubgraph (A : Set (Alphabet G)) : G.Subgraph :=
  { verts := {x : V | ∃ a : Alphabet G, a ∈ A ∧ x ∈ (a.1 : Sym2 V)}
    Adj := fun x y => s(x, y) ∈ ((fun a : Alphabet G => a.1) '' A)
    adj_sub := by
      intro v w h
      rcases h with ⟨a, ha, hEq⟩
      rw [← G.mem_edgeSet, ← hEq]
      exact a.property
    edge_vert := by
      intro v w h
      rcases h with ⟨a, ha, hEq⟩
      exact ⟨a, ha, by simp [hEq]⟩
    symm := ⟨by
      intro v w h
      rcases h with ⟨a, ha, hEq⟩
      refine ⟨a, ha, ?_⟩
      rw [hEq]
      exact Sym2.eq_swap⟩ }

/-- Coercing the selected-base-letter subgraph to its vertex subtype preserves
the selected host-edge set exactly. -/
theorem baseLetterSubgraph_edgeSet (A : Set (Alphabet G)) :
    (baseLetterSubgraph G A).edgeSet = ((fun a : Alphabet G => a.1) '' A) := by
  ext z
  induction z using Sym2.ind with
  | h x y => rfl

/-- A finite selected base-letter set has finite endpoint support. -/
theorem baseLetterSubgraph_finite_verts
    {A : Set (Alphabet G)} (hA : A.Finite) :
    (baseLetterSubgraph G A).verts.Finite := by
  classical
  rw [show (baseLetterSubgraph G A).verts =
      ⋃ a ∈ A, {x : V | x ∈ (a.1 : Sym2 V)} by
    ext x
    simp [baseLetterSubgraph]]
  apply hA.biUnion
  intro a ha
  rw [show ({x : V | x ∈ (a.1 : Sym2 V)}) = ↑a.1.toFinset by
    ext x
    simp]
  exact Finset.finite_toSet _

/-- The edges of the selected-base-letter factor are canonically equivalent
to the selected letters themselves. -/
noncomputable def baseLetterSubgraphEdgeEquiv (A : Set (Alphabet G)) :
    (baseLetterSubgraph G A).coe.edgeSet ≃ A := by
  let K := baseLetterSubgraph G A
  let f : K.coe.edgeSet → A := fun j =>
    let hjK : Sym2.map (fun x : K.verts => (x : V)) j.1 ∈ K.edgeSet := by
      simpa [SimpleGraph.Subgraph.edgeSet_coe] using j.2
    let e0 : Alphabet G :=
      ⟨Sym2.map (fun x : K.verts => (x : V)) j.1, K.edgeSet_subset hjK⟩
    ⟨e0, by
      rw [baseLetterSubgraph_edgeSet] at hjK
      rcases hjK with ⟨a, ha, hEq⟩
      rw [show e0 = a by
        apply Subtype.ext
        exact hEq.symm]
      exact ha⟩
  exact Equiv.ofBijective f (by
    constructor
    · intro j k hjk
      apply Subtype.ext
      apply Sym2.map.injective Subtype.val_injective
      simpa [f] using congrArg (fun a : A => a.1.1) hjk
    · intro a
      have hK : a.1.1 ∈ K.edgeSet := by
        rw [baseLetterSubgraph_edgeSet]
        exact ⟨a.1, a.2, rfl⟩
      rw [← SimpleGraph.Subgraph.image_coe_edgeSet_coe K] at hK
      rcases hK with ⟨j, hj, hmap⟩
      refine ⟨⟨j, hj⟩, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      simpa [f] using hmap)

end SequenceLift
/-! ### Upstream module `Erdos593/TripleSystem/SequenceLiftBaseFiberEquiv.lean` -/

/-!
# Fibre-local equivalence for sequence lifts

Under a linear restriction, the canonical base letter is an explicit
equivalence from each selected base fibre to its own image.  This is a
fibre-local structural interface; it makes no identification between images
from different base fibres and asserts no global trace decomposition.
-/

namespace SequenceLift

variable {V : Type u} {G : _root_.SimpleGraph V}

/-- Under a linear restriction, the canonical base letter identifies one
canonical base fibre with its own base-letter image. -/
noncomputable def baseFiberEquivBaseLetterImage_of_linear
    {S : Set (Edge G)} (q : Node G)
    (hlinear : ((system G).edgeRestriction S).Linear) :
    baseFiber S q ≃ (baseLetter '' baseFiber S q) :=
  Equiv.ofBijective
    (fun e => ⟨baseLetter e.1, ⟨e.1, e.2, rfl⟩⟩)
    (by
      constructor
      · intro e₁ e₂ h
        apply Subtype.ext
        exact baseLetter_injOn_baseFiber_of_linear q hlinear e₁.2 e₂.2
          (congrArg Subtype.val h)
      · rintro ⟨letter, e, he, rfl⟩
        exact ⟨⟨e, he⟩, rfl⟩)

end SequenceLift

/-! ### Upstream module `Erdos593/TripleSystem/SequenceLiftBaseFiberFactor.lean` -/

/-!
# Local graph factors for canonical base fibres

For a chosen sequence-lift base fibre, its canonical base letters select a
subgraph of the host. This file packages the finite-carrier and non-induced
factor portions of that construction, together with the edge equivalence
available under a linearity assumption. It deliberately does not assert the
private-vertex-expansion isomorphism of the corresponding triple-system fibre.
-/

namespace SequenceLift

variable {V : Type u} {G : _root_.SimpleGraph V}

/-- The host subgraph selected by one base fibre's base letters maps into the
host graph through its canonical non-induced copy. -/
noncomputable def baseFiberLetterSubgraphFactor
    (S : Set (Edge G)) (q : Node G) :
    Erdos593.SimpleGraph.NonInducedFactor
      (baseLetterSubgraph G (baseLetter '' baseFiber S q)).coe G :=
  Erdos593.SimpleGraph.NonInducedFactor.ofCopy
    (baseLetterSubgraph G (baseLetter '' baseFiber S q)).coeCopy

/-- Under linearity, the selected graph edges are canonically equivalent to
the chosen base fibre. -/
noncomputable def baseFiberLetterSubgraphEdgeEquiv_of_linear
    {S : Set (Edge G)} (q : Node G)
    (hlinear : ((system G).edgeRestriction S).Linear) :
    (baseLetterSubgraph G (baseLetter '' baseFiber S q)).coe.edgeSet ≃
      baseFiber S q :=
  (baseLetterSubgraphEdgeEquiv G (baseLetter '' baseFiber S q)).trans
    (baseFiberEquivBaseLetterImage_of_linear q hlinear).symm

end SequenceLift

/-! ### Upstream module `Erdos593/TripleSystem/SequenceLiftBaseFiberExpansion.lean` -/

/-!
# Private-vertex expansions of linear sequence-lift base fibres

This module identifies one chosen linear base fibre with the private-vertex
expansion of the graph selected by its canonical base letters.  The result is
strictly local in the selected edge set and the selected base node.
-/

namespace SequenceLift

variable {V : Type u} {G : _root_.SimpleGraph V}

noncomputable def baseFiberExpansionEdgeEquiv_of_linear
    {S : Set (Edge G)} (q : Node G)
    (hlinear : ((system G).edgeRestriction S).Linear) :
    (baseLetterSubgraph G (baseLetter '' baseFiber S q)).coe.edgeSet ≃
      baseFiber S q :=
  baseFiberLetterSubgraphEdgeEquiv_of_linear q hlinear

private theorem baseFiberExpansionEdgeEquiv_baseLetter
    {S : Set (Edge G)} (q : Node G)
    (hlinear : ((system G).edgeRestriction S).Linear)
    (j : (baseLetterSubgraph G (baseLetter '' baseFiber S q)).coe.edgeSet) :
    baseLetter ((baseFiberExpansionEdgeEquiv_of_linear q hlinear j).1) =
      (baseLetterSubgraphEdgeEquiv G (baseLetter '' baseFiber S q) j).1 := by
  let psi := baseFiberEquivBaseLetterImage_of_linear q hlinear
  let theta := baseLetterSubgraphEdgeEquiv G (baseLetter '' baseFiber S q)
  change baseLetter ((psi.symm (theta j)).1) = (theta j).1
  exact congrArg Subtype.val (psi.apply_symm_apply (theta j))

private theorem baseFiberExpansionEdgeEquiv_core_mem_iff
    {S : Set (Edge G)} (q : Node G)
    (hlinear : ((system G).edgeRestriction S).Linear)
    (x : (baseLetterSubgraph G (baseLetter '' baseFiber S q)).verts)
    (j : (baseLetterSubgraph G (baseLetter '' baseFiber S q)).coe.edgeSet) :
    x ∈ (j.1 : Sym2 (baseLetterSubgraph G (baseLetter '' baseFiber S q)).verts) ↔
      (x : V) ∈
        (baseLetter ((baseFiberExpansionEdgeEquiv_of_linear q hlinear j).1)).1 := by
  rw [baseFiberExpansionEdgeEquiv_baseLetter q hlinear j]
  change x ∈ j.1 ↔ (x : V) ∈
    Sym2.map (fun y : (baseLetterSubgraph G (baseLetter '' baseFiber S q)).verts =>
      (y : V)) j.1
  constructor
  · intro hx
    exact Sym2.mem_map.mpr ⟨x, hx, rfl⟩
  · intro hx
    rcases Sym2.mem_map.mp hx with ⟨y, hy, hxy⟩
    have hxy' : x = y := Subtype.ext hxy.symm
    simpa [hxy'] using hy

noncomputable def baseFiberExpansionPointEquiv_of_linear
    {S : Set (Edge G)} (q : Node G)
    (hlinear : ((system G).edgeRestriction S).Linear) :
    TripleSystem.PrivateVertexExpansion.Point
      (baseLetterSubgraph G (baseLetter '' baseFiber S q)).coe ≃
      (system G).EdgeSupport (baseFiber S q) := by
  classical
  let K := baseLetterSubgraph G (baseLetter '' baseFiber S q)
  let edgeEquiv : K.coe.edgeSet ≃ baseFiber S q :=
    baseFiberExpansionEdgeEquiv_of_linear q hlinear
  let f : TripleSystem.PrivateVertexExpansion.Point K.coe →
      (system G).EdgeSupport (baseFiber S q) := fun p =>
    match p with
    | .inl x =>
        ⟨(q, (x : V)), by
          rcases x.2 with ⟨a, ha, hx⟩
          rcases ha with ⟨e, he, hletter⟩
          refine ⟨e, he,
            (inc_iff_baseNode_baseLetter_or_baseApex G e (q, (x : V))).2 (Or.inl ?_)⟩
          constructor
          · exact he.2.symm
          · simpa [hletter] using hx⟩
    | .inr j =>
        let e := edgeEquiv j
        ⟨baseApex e.1, ⟨e.1, e.2, inc_baseApex e.1⟩⟩
  exact Equiv.ofBijective f (by
    constructor
    · intro a b hab
      rcases a with x | j <;> rcases b with y | k
      · apply congrArg Sum.inl
        apply Subtype.ext
        exact congrArg (fun z => z.2) (congrArg Subtype.val hab)
      · exfalso
        have hnode := congrArg (fun z => z.1) (congrArg Subtype.val hab)
        change q = (baseApex (edgeEquiv k).1).1 at hnode
        exact baseApex_node_ne_baseNode (edgeEquiv k).1
          (hnode.symm.trans (edgeEquiv k).2.2.symm)
      · exfalso
        have hnode := congrArg (fun z => z.1) (congrArg Subtype.val hab)
        change (baseApex (edgeEquiv j).1).1 = q at hnode
        exact baseApex_node_ne_baseNode (edgeEquiv j).1
          (hnode.trans (edgeEquiv j).2.2.symm)
      · apply congrArg Sum.inr
        apply edgeEquiv.injective
        apply Subtype.ext
        apply baseApex_injOn_baseFiber_of_linear q hlinear (edgeEquiv j).2 (edgeEquiv k).2
        exact congrArg Subtype.val hab
    · intro p
      rcases p with ⟨p, hp⟩
      change (∃ e : Edge G, e ∈ baseFiber S q ∧ (system G).Inc p e) at hp
      rcases hp with ⟨e, he, hInc⟩
      rcases (inc_iff_baseNode_baseLetter_or_baseApex G e p).1 hInc with hcore | hapex
      · let x : K.verts := ⟨p.2, ⟨baseLetter e, ⟨e, he, rfl⟩, hcore.2⟩⟩
        refine ⟨.inl x, ?_⟩
        apply Subtype.ext
        exact Prod.ext (hcore.1.trans he.2).symm rfl
      · let j : K.coe.edgeSet := edgeEquiv.symm ⟨e, he⟩
        refine ⟨.inr j, ?_⟩
        apply Subtype.ext
        change baseApex (edgeEquiv j).1 = p
        rw [show edgeEquiv j = ⟨e, he⟩ by simp [j]]
        exact hapex.symm)

/-- If the selected sequence-lift edge restriction is linear, then its fibre
over `q` is isomorphic to the private-vertex expansion of the subgraph whose
edges are exactly the fibre's canonical base letters. -/
noncomputable def baseFiber_privateVertexExpansionIso_of_linear
    {S : Set (Edge G)} (q : Node G)
    (hlinear : ((system G).edgeRestriction S).Linear) :
    TripleSystem.Iso
      (TripleSystem.privateVertexExpansion
        (baseLetterSubgraph G (baseLetter '' baseFiber S q)).coe)
      ((system G).edgeRestriction (baseFiber S q)) where
  vertexEquiv := baseFiberExpansionPointEquiv_of_linear q hlinear
  edgeEquiv := baseFiberExpansionEdgeEquiv_of_linear q hlinear
  map_inc_iff := by
    intro p j
    rcases p with x | k
    · change x ∈ (j.1 : Sym2 (baseLetterSubgraph G (baseLetter '' baseFiber S q)).verts) ↔
        (system G).Inc (q, (x : V))
          ((baseFiberExpansionEdgeEquiv_of_linear q hlinear j).1)
      constructor
      · intro hx
        apply (inc_iff_baseNode_baseLetter_or_baseApex G
          ((baseFiberExpansionEdgeEquiv_of_linear q hlinear j).1) (q, (x : V))).2
        exact Or.inl ⟨(baseFiberExpansionEdgeEquiv_of_linear q hlinear j).2.2.symm,
          (baseFiberExpansionEdgeEquiv_core_mem_iff q hlinear x j).1 hx⟩
      · intro hInc
        rcases (inc_iff_baseNode_baseLetter_or_baseApex G
          ((baseFiberExpansionEdgeEquiv_of_linear q hlinear j).1) (q, (x : V))).1 hInc with
          hcore | hapex
        · exact (baseFiberExpansionEdgeEquiv_core_mem_iff q hlinear x j).2 hcore.2
        · exfalso
          have hnode := congrArg Prod.fst hapex
          exact baseApex_node_ne_baseNode
            ((baseFiberExpansionEdgeEquiv_of_linear q hlinear j).1)
            (hnode.symm.trans
              (baseFiberExpansionEdgeEquiv_of_linear q hlinear j).2.2.symm)
    · change k = j ↔
        (system G).Inc
          (baseApex ((baseFiberExpansionEdgeEquiv_of_linear q hlinear k).1))
          ((baseFiberExpansionEdgeEquiv_of_linear q hlinear j).1)
      rw [baseApex_inc_iff_eq_of_linear q hlinear
        (baseFiberExpansionEdgeEquiv_of_linear q hlinear k).2
        (baseFiberExpansionEdgeEquiv_of_linear q hlinear j).2]
      constructor
      · intro h
        simp [h]
      · intro h
        apply (baseFiberExpansionEdgeEquiv_of_linear q hlinear).injective
        apply Subtype.ext
        exact h

/-- Finite fibre-local wrapper for the selected base-letter subgraph: it
exhibits its exact vertex subtype with a `Fintype` instance, its canonical
non-induced factor into the host graph, and the private-vertex-expansion
isomorphism of the chosen base fibre. -/
theorem exists_fintype_baseFiberLetterSubgraphFactorExpansionIso_of_linear
    {S : Set (Edge G)} (hS : S.Finite) (q : Node G)
    (hlinear : ((system G).edgeRestriction S).Linear) :
    Exists (fun _ : Fintype
      (baseLetterSubgraph G (baseLetter '' baseFiber S q)).verts =>
      And
        (Nonempty (Erdos593.SimpleGraph.NonInducedFactor
          (baseLetterSubgraph G (baseLetter '' baseFiber S q)).coe G))
        (Nonempty (TripleSystem.Iso
          (TripleSystem.privateVertexExpansion
            (baseLetterSubgraph G (baseLetter '' baseFiber S q)).coe)
          ((system G).edgeRestriction (baseFiber S q))))) := by
  classical
  let : Finite (baseLetterSubgraph G (baseLetter '' baseFiber S q)).verts :=
    Set.finite_coe_iff.mpr <|
      baseLetterSubgraph_finite_verts G <|
        (hS.subset (baseFiber_subset S q)).image baseLetter
  let : Fintype (baseLetterSubgraph G (baseLetter '' baseFiber S q)).verts :=
    Fintype.ofFinite _
  apply Exists.intro (inferInstance : Fintype
    (baseLetterSubgraph G (baseLetter '' baseFiber S q)).verts)
  exact And.intro
    (Nonempty.intro (baseFiberLetterSubgraphFactor S q))
    (Nonempty.intro (baseFiber_privateVertexExpansionIso_of_linear q hlinear))

end SequenceLift

/-! ### Upstream module `Erdos593/TripleSystem/SequenceLiftBaseFiberConstructible.lean` -/

/-!
# Constructible linear sequence-lift base fibres

This module records the exact conditional bridge from the local graph-side
description of a linear sequence-lift base fibre to constructibility.  The
extra two-colourability hypothesis is explicit: linearity alone does not make
the canonical base-letter subgraph bipartite.
-/

/-! ### Upstream module `Erdos593/Graph/CompleteBipartite.lean` -/

/-!
# Universe-compatible balanced complete bipartite graphs

This file keeps the finite graph atom used throughout the formalization out of
the triple-system layer. Both finite parts are lifted to the ambient universe,
so a copy can live in a graph whose vertex type is in that same universe.
-/

/-- A universe-compatible finite part of cardinality `n`. -/
abbrev FiniteBipartitePart (n : ℕ) := ULift.{u} (Fin n)

/-- The balanced complete bipartite graph `K_{n,n}`, with both parts in
universe `u`. -/
abbrev completeBipartiteNN (n : ℕ) :
    _root_.SimpleGraph
      (FiniteBipartitePart.{u} n ⊕ FiniteBipartitePart.{u} n) :=
  _root_.completeBipartiteGraph
    (FiniteBipartitePart.{u} n) (FiniteBipartitePart.{u} n)

/-! ### Upstream module `Erdos593/TripleSystem/PairCodegree.lean` -/

namespace TripleSystem

/-- A specified host edge completing `x` and `y` by `z`. Since a host edge
has cardinality three, the equality below forces the displayed points to be
pairwise distinct. -/
structure ThirdVertexWitness {W : Type u} {D : Type v}
    (H : TripleSystem W D) (x y z : W) where
  edge : D
  edgeSet_eq : H.edgeSet edge = {x, y, z}

private theorem ncard_triple_lt_three_of_duplicate
    {W : Type u} {x y z : W} (hdup : x = y ∨ x = z ∨ y = z) :
    ({x, y, z} : Set W).ncard < 3 := by
  rcases hdup with hxy | hxz | hyz
  · subst y
    have hle : ({x, x, z} : Set W).ncard ≤ 2 := by
      calc
        ({x, x, z} : Set W).ncard = ({x, z} : Set W).ncard := by simp
        _ ≤ ({z} : Set W).ncard + 1 := Set.ncard_insert_le x {z}
        _ = 2 := by simp
    exact Nat.lt_succ_iff.mpr hle
  · subst z
    have hle : ({x, y, x} : Set W).ncard ≤ 2 := by
      calc
        ({x, y, x} : Set W).ncard = ({y, x} : Set W).ncard := by simp
        _ = ({x, y} : Set W).ncard := by rw [Set.pair_comm y x]
        _ ≤ ({y} : Set W).ncard + 1 := Set.ncard_insert_le x {y}
        _ = 2 := by simp
    exact Nat.lt_succ_iff.mpr hle
  · subst z
    have hle : ({x, y, y} : Set W).ncard ≤ 2 := by
      calc
        ({x, y, y} : Set W).ncard = ({x, y} : Set W).ncard := by simp
        _ ≤ ({y} : Set W).ncard + 1 := Set.ncard_insert_le x {y}
        _ = 2 := by simp
    exact Nat.lt_succ_iff.mpr hle

/-- A three-element host edge cannot be displayed using duplicate vertices. -/
theorem pairwise_ne_of_edgeSet_eq_triple
    {W : Type u} {D : Type v} {H : TripleSystem W D} {e : D} {x y z : W}
    (he : H.edgeSet e = {x, y, z}) : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  have hcard : ({x, y, z} : Set W).ncard = 3 := by
    rw [← he]
    exact H.edgeSet_ncard e
  constructor
  · intro hxy
    exact (Nat.ne_of_lt
      (ncard_triple_lt_three_of_duplicate (Or.inl hxy))) hcard
  constructor
  · intro hxz
    exact (Nat.ne_of_lt
      (ncard_triple_lt_three_of_duplicate (Or.inr (Or.inl hxz)))) hcard
  · intro hyz
    exact (Nat.ne_of_lt
      (ncard_triple_lt_three_of_duplicate (Or.inr (Or.inr hyz)))) hcard

namespace ThirdVertexWitness

variable {W : Type u} {D : Type v} {H : TripleSystem W D} {x y : W}

/-- Reorder the two distinguished endpoints of a completion witness. -/
def swap {z : W} (p : ThirdVertexWitness H x y z) :
    ThirdVertexWitness H y x z where
  edge := p.edge
  edgeSet_eq := p.edgeSet_eq.trans (Set.insert_comm x y {z})

/-- Reinterpret a completion witness with one endpoint and its completion
vertex interchanged. -/
def rotate {z : W} (p : ThirdVertexWitness H x y z) :
    ThirdVertexWitness H x z y where
  edge := p.edge
  edgeSet_eq := p.edgeSet_eq.trans
    (congrArg (Set.insert x) (Set.pair_comm y z))

theorem left_ne_right {z : W} (p : ThirdVertexWitness H x y z) : x ≠ y :=
  (pairwise_ne_of_edgeSet_eq_triple p.edgeSet_eq).1

end ThirdVertexWitness

/-- Explicit, distinct third vertices together with their host-edge witnesses.
`Nonempty (PairCodegreeWitness H x y t)` is the formal codegree-at-least-`t`
assertion used by the positive-atom construction. -/
structure PairCodegreeWitness {W : Type u} {D : Type v}
    (H : TripleSystem W D) (x y : W) (t : Nat) where
  third : Fin t ↪ W
  edge : Fin t → D
  edgeSet_eq : ∀ k, H.edgeSet (edge k) = {x, y, third k}

/-- The pair `(x, y)` has at least `t` distinct, explicitly witnessed
third-vertex completions. -/
def HasPairCodegreeAtLeast (H : TripleSystem W D) (x y : W) (t : Nat) : Prop :=
  Nonempty (PairCodegreeWitness H x y t)

namespace PairCodegreeWitness

variable {W : Type u} {D : Type v} {H : TripleSystem W D}
  {x y : W} {t : Nat}

/-- Extract the one-cell witness at a given completion index. -/
def thirdWitness (p : PairCodegreeWitness H x y t) (k : Fin t) :
    ThirdVertexWitness H x y (p.third k) where
  edge := p.edge k
  edgeSet_eq := p.edgeSet_eq k

/-- Assemble a pair-codegree witness from distinct third vertices and one
completion witness for each of them. -/
def ofThirdVertexWitnesses (third : Fin t ↪ W)
    (witness : ∀ k, ThirdVertexWitness H x y (third k)) :
    PairCodegreeWitness H x y t where
  third := third
  edge := fun k => (witness k).edge
  edgeSet_eq := fun k => (witness k).edgeSet_eq

/-- Reorder the two distinguished endpoints of every completion witness. -/
def swap (p : PairCodegreeWitness H x y t) : PairCodegreeWitness H y x t where
  third := p.third
  edge := p.edge
  edgeSet_eq k := (p.edgeSet_eq k).trans (Set.insert_comm x y {p.third k})

theorem left_ne_right (p : PairCodegreeWitness H x y t) (ht : 0 < t) : x ≠ y :=
  ThirdVertexWitness.left_ne_right (thirdWitness p ⟨0, ht⟩)

end PairCodegreeWitness

/-- Pair-codegree is symmetric in its two distinguished endpoints. -/
theorem hasPairCodegreeAtLeast_comm {W : Type u} {D : Type v}
    (H : TripleSystem W D) (x y : W) (t : Nat) :
    HasPairCodegreeAtLeast H x y t ↔ HasPairCodegreeAtLeast H y x t := by
  constructor
  · rintro ⟨p⟩
    exact ⟨p.swap⟩
  · rintro ⟨p⟩
    exact ⟨p.swap⟩

end TripleSystem

/-! ### Upstream module `Erdos593/Graph/CompleteBipartiteEdges.lean` -/

/-!
# Coordinates of edges in a balanced complete bipartite graph

Every edge of `K_{n,n}` has a unique ordered pair of endpoints, one from each
distinguished part.  This module makes that representation explicit for the
universe-compatible atom used by the formalization.  It is the graph-level
API needed when a rainbow matrix is packaged as an embedding of a
private-vertex expansion.
-/

namespace CompleteBipartiteEdges

/-- The left or right finite part of the universe-compatible `K_{n,n}`. -/
abbrev Part (n : Nat) := FiniteBipartitePart.{u} n

/-- The balanced graph whose edge coordinates are considered here. -/
abbrev Graph (n : Nat) := completeBipartiteNN.{u} n

/-- The canonical edge joining a left-part point to a right-part point. -/
def edge (n : Nat) (a b : Part n) : (Graph n).edgeSet :=
  ⟨s(Sum.inl a, Sum.inr b), by simp [Graph, completeBipartiteNN]⟩

/-- Extract the unique ordered left/right coordinates of an edge of
`K_{n,n}`. -/
noncomputable def coords (n : Nat) (e : (Graph n).edgeSet) : Part n × Part n := by
  classical
  let eVal : Sym2 (Part n ⊕ Part n) := e.1
  have he : eVal ∈ (_root_.completeBipartiteGraph (Part n) (Part n)).edgeSet := by
    exact e.2
  rw [SimpleGraph.edgeSet_completeBipartiteGraph] at he
  exact Classical.choose he

/-- The extracted coordinates reconstruct the underlying unordered edge. -/
theorem coords_spec (n : Nat) (e : (Graph n).edgeSet) :
    s(Sum.inl (coords n e).1, Sum.inr (coords n e).2) = e.1 := by
  classical
  let eVal : Sym2 (Part n ⊕ Part n) := e.1
  have he : eVal ∈ Set.range
      (fun x : Part n × Part n => s(Sum.inl x.1, Sum.inr x.2)) := by
    have he' : eVal ∈ (_root_.completeBipartiteGraph (Part n) (Part n)).edgeSet := by
      exact e.2
    rw [SimpleGraph.edgeSet_completeBipartiteGraph] at he'
    exact he'
  change s(Sum.inl (coords n e).1, Sum.inr (coords n e).2) = eVal
  unfold coords
  exact Classical.choose_spec he

/-- Rebuilding an edge from its extracted coordinates is the identity. -/
theorem edge_coords (n : Nat) (e : (Graph n).edgeSet) :
    edge n (coords n e).1 (coords n e).2 = e := by
  apply Subtype.ext
  exact coords_spec n e

/-- Coordinate extraction is injective on the edges of `K_{n,n}`. -/
theorem coords_injective (n : Nat) : Function.Injective (coords n) := by
  intro e f hef
  apply Subtype.ext
  calc
    e.1 = s(Sum.inl (coords n e).1, Sum.inr (coords n e).2) :=
      (coords_spec n e).symm
    _ = s(Sum.inl (coords n f).1, Sum.inr (coords n f).2) := by rw [hef]
    _ = f.1 := coords_spec n f

/-- The canonical left/right edge constructor is injective. -/
theorem edge_injective (n : Nat) :
    Function.Injective (fun ab : Part n × Part n => edge n ab.1 ab.2) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  have h' := congrArg Subtype.val h
  rcases Sym2.eq_iff.mp h' with h' | h'
  · exact Prod.ext (Sum.inl.inj h'.1) (Sum.inr.inj h'.2)
  · simp at h'

/-- Extracting coordinates from a canonical cross edge returns the original
ordered pair. -/
theorem coords_edge (n : Nat) (a b : Part n) :
    coords n (edge n a b) = (a, b) := by
  apply edge_injective n
  change edge n (coords n (edge n a b)).1 (coords n (edge n a b)).2 =
    edge n a b
  exact edge_coords n (edge n a b)

end CompleteBipartiteEdges
/-! ### Upstream module `Erdos593/Graph/RainbowBipartite.lean` -/

/-!
# Rainbow bipartite submatrices

Sanitized standalone staging file for the finite combinatorial lemma used in
Erdos Problem 593.  No project-local declarations are imported.
-/

section

open Function

namespace RainbowBipartite

namespace Counting

/-- A finite union of event sets cannot cover a larger sample space. -/
theorem exists_avoiding_of_event_card_le
    {Omega : Type v} {Iota : Type w} [Fintype Omega] [Fintype Iota]
    (bad : Iota → Omega → Prop) [∀ i, DecidablePred (bad i)]
    (bound : ℕ)
    (hbad : ∀ i, Fintype.card {sample : Omega // bad i sample} ≤ bound)
    (hsmall : Fintype.card Iota * bound < Fintype.card Omega) :
    ∃ sample : Omega, ∀ i, ¬ bad i sample := by
  classical
  by_contra hcover
  push Not at hcover
  let forget : (Σ i, {sample : Omega // bad i sample}) → Omega := fun z ↦ z.2.1
  have hsurj : Function.Surjective forget := by
    intro sample
    obtain ⟨i, hi⟩ := hcover sample
    exact ⟨⟨i, ⟨sample, hi⟩⟩, rfl⟩
  have hcard : Fintype.card Omega ≤ Fintype.card (Σ i, {sample : Omega // bad i sample}) :=
    Fintype.card_le_of_surjective forget hsurj
  have hlt : Fintype.card Omega < Fintype.card Omega := by
    calc
      Fintype.card Omega
          ≤ Fintype.card (Σ i, {sample : Omega // bad i sample}) := hcard
      _ = ∑ i, Fintype.card {sample : Omega // bad i sample} := Fintype.card_sigma
      _ ≤ ∑ _i : Iota, bound := by
        gcongr with i
        exact hbad i
      _ = Fintype.card Iota * bound := by simp
      _ < Fintype.card Omega := hsmall
  exact (Nat.lt_irrefl _ hlt)

/-- If a predicate on functions has at most `d` choices in one distinguished
coordinate after all other coordinates are fixed, its total event set has the
corresponding product bound. -/
theorem card_function_event_le_of_fiber_le
    {Iota : Type v} {Alpha : Type w} [Fintype Iota] [DecidableEq Iota]
    [Fintype Alpha] (k : Iota) (P : (Iota → Alpha) → Prop) [DecidablePred P]
    (d : ℕ)
    (hfiber : ∀ rest : ({j : Iota // j ≠ k} → Alpha),
      Fintype.card {a : Alpha // P ((Equiv.funSplitAt k Alpha).symm (a, rest))} ≤ d) :
    Fintype.card {f : Iota → Alpha // P f} ≤
      d * Fintype.card Alpha ^ (Fintype.card Iota - 1) := by
  classical
  let R := ({j : Iota // j ≠ k} → Alpha)
  let split : (Iota → Alpha) ≃ R × Alpha :=
    (Equiv.funSplitAt k Alpha).trans (Equiv.prodComm Alpha R)
  let p : R → Alpha → Prop := fun rest a ↦ P (split.symm (rest, a))
  let eventEquiv : {f : Iota → Alpha // P f} ≃ {z : R × Alpha // p z.1 z.2} :=
    split.subtypeEquiv (by
      intro f
      simp [p])
  have hremaining : Fintype.card {j : Iota // j ≠ k} = Fintype.card Iota - 1 := by
    simp
  calc
    Fintype.card {f : Iota → Alpha // P f}
        = Fintype.card {z : R × Alpha // p z.1 z.2} :=
          Fintype.card_congr eventEquiv
    _ = Fintype.card (Σ rest : R, {a : Alpha // p rest a}) :=
      Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype p)
    _ = ∑ rest : R, Fintype.card {a : Alpha // p rest a} := Fintype.card_sigma
    _ ≤ ∑ _rest : R, d := by
      gcongr with rest
      have heq :
          Fintype.card {a : Alpha // p rest a} =
            Fintype.card {a : Alpha //
              P ((Equiv.funSplitAt k Alpha).symm (a, rest))} := by
        apply Fintype.card_congr
        apply Equiv.subtypeEquivRight
        intro a
        rfl
      exact heq.trans_le (hfiber rest)
    _ = Fintype.card R * d := by simp
    _ = d * Fintype.card Alpha ^ (Fintype.card Iota - 1) := by
      simp [R, hremaining, Nat.mul_comm]

end Counting

/-- A coloring of the balanced complete bipartite graph is locally bounded by
`t` when each color appears on fewer than `t` edges at every left and right
vertex. -/
def LocallyBounded {q : ℕ} {Gamma : Type u} (t : ℕ)
    (color : Fin q → Fin q → Gamma) : Prop :=
  (∀ x a, Nat.card {y : Fin q // color x y = a} < t) ∧
    (∀ y a, Nat.card {x : Fin q // color x y = a} < t)

/-- A pair of injective selections of rows and columns is rainbow when all
colors in the selected square are pairwise distinct. -/
def IsRainbow {n q : ℕ} {Gamma : Type u} (color : Fin q → Fin q → Gamma)
    (left : Fin n ↪ Fin q) (right : Fin n ↪ Fin q) : Prop :=
  Injective fun ij : Fin n × Fin n ↦ color (left ij.1) (right ij.2)

private abbrev Coordinate (n : ℕ) := Fin n ⊕ Fin n

private abbrev EdgePosition (n : ℕ) := Fin n × Fin n

private abbrev BadIndex (n : ℕ) :=
  EdgePosition n ⊕ (EdgePosition n ⊕ (EdgePosition n × EdgePosition n))

private def Bad {n q : ℕ} {Gamma : Type u} (color : Fin q → Fin q → Gamma) :
    BadIndex n → (Coordinate n → Fin q) → Prop
  | Sum.inl (i, i'), sample =>
      i ≠ i' ∧ sample (Sum.inl i) = sample (Sum.inl i')
  | Sum.inr (Sum.inl (j, j')), sample =>
      j ≠ j' ∧ sample (Sum.inr j) = sample (Sum.inr j')
  | Sum.inr (Sum.inr (e, e')), sample =>
      e ≠ e' ∧
        color (sample (Sum.inl e.1)) (sample (Sum.inr e.2)) =
          color (sample (Sum.inl e'.1)) (sample (Sum.inr e'.2))

private theorem funSplitAt_symm_apply_self
    {Iota Alpha : Type*} [DecidableEq Iota] (k : Iota) (a : Alpha)
    (rest : {j : Iota // j ≠ k} → Alpha) :
    (Equiv.funSplitAt k Alpha).symm (a, rest) k = a := by
  simp [Equiv.funSplitAt_symm_apply]

private theorem funSplitAt_symm_apply_of_ne
    {Iota Alpha : Type*} [DecidableEq Iota] (k j : Iota) (hjk : j ≠ k)
    (a : Alpha) (rest : {j : Iota // j ≠ k} → Alpha) :
    (Equiv.funSplitAt k Alpha).symm (a, rest) j = rest ⟨j, hjk⟩ := by
  simp [Equiv.funSplitAt_symm_apply, hjk]

/-- Manuscript Lemma 3.1, in exact finite form and with an arbitrary color
type. -/
theorem exists_rainbow_bipartite_submatrix (n t : ℕ) (hn : 0 < n) (ht : 0 < t) :
    ∃ q : ℕ, ∀ (Gamma : Type u) (color : Fin q → Fin q → Gamma),
      LocallyBounded t color →
        ∃ (left : Fin n ↪ Fin q) (right : Fin n ↪ Fin q),
          IsRainbow color left right := by
  classical
  let q := Fintype.card (BadIndex n) * t + 1
  refine ⟨q, ?_⟩
  intro Gamma color hlocal
  have hq : 0 < q := by simp [q]
  have hbad : ∀ index : BadIndex n,
      Fintype.card {sample : Coordinate n → Fin q // Bad color index sample} ≤
        t * q ^ (Fintype.card (Coordinate n) - 1) := by
    intro index
    rcases index with leftIndex | rightOrColor
    · rcases leftIndex with ⟨i, i'⟩
      by_cases hii : i = i'
      · simp [Bad, hii]
      · have hcount := Counting.card_function_event_le_of_fiber_le
          (Iota := Coordinate n) (Alpha := Fin q)
          (k := Sum.inl i') (P := Bad color (Sum.inl (i, i'))) t (by
            intro rest
            have hne : (Sum.inl i : Coordinate n) ≠ Sum.inl i' := by simp [hii]
            have hpred : ∀ a : Fin q,
                Bad color (Sum.inl (i, i'))
                    ((Equiv.funSplitAt (Sum.inl i') (Fin q)).symm (a, rest)) ↔
                  rest ⟨Sum.inl i, hne⟩ = a := by
              intro a
              simp only [Bad]
              rw [funSplitAt_symm_apply_of_ne _ _ hne,
                funSplitAt_symm_apply_self]
              simp [hii]
            calc
              Fintype.card {a : Fin q //
                  Bad color (Sum.inl (i, i'))
                    ((Equiv.funSplitAt (Sum.inl i') (Fin q)).symm (a, rest))} =
                  Fintype.card {a : Fin q // rest ⟨Sum.inl i, hne⟩ = a} :=
                Fintype.card_congr (Equiv.subtypeEquivRight hpred)
              _ = 1 := by simp
              _ ≤ t := by omega)
        simpa using hcount
    · rcases rightOrColor with rightIndex | colorIndex
      · rcases rightIndex with ⟨j, j'⟩
        by_cases hjj : j = j'
        · simp [Bad, hjj]
        · have hcount := Counting.card_function_event_le_of_fiber_le
            (Iota := Coordinate n) (Alpha := Fin q)
            (k := Sum.inr j') (P := Bad color (Sum.inr (Sum.inl (j, j')))) t (by
              intro rest
              have hne : (Sum.inr j : Coordinate n) ≠ Sum.inr j' := by simp [hjj]
              have hpred : ∀ a : Fin q,
                  Bad color (Sum.inr (Sum.inl (j, j')))
                      ((Equiv.funSplitAt (Sum.inr j') (Fin q)).symm (a, rest)) ↔
                    rest ⟨Sum.inr j, hne⟩ = a := by
                intro a
                simp only [Bad]
                rw [funSplitAt_symm_apply_of_ne _ _ hne,
                  funSplitAt_symm_apply_self]
                simp [hjj]
              calc
                Fintype.card {a : Fin q //
                    Bad color (Sum.inr (Sum.inl (j, j')))
                      ((Equiv.funSplitAt (Sum.inr j') (Fin q)).symm (a, rest))} =
                    Fintype.card {a : Fin q // rest ⟨Sum.inr j, hne⟩ = a} :=
                  Fintype.card_congr (Equiv.subtypeEquivRight hpred)
                _ = 1 := by simp
                _ ≤ t := by omega)
          simpa using hcount
      · rcases colorIndex with ⟨e, e'⟩
        by_cases heq : e = e'
        · simp [Bad, heq]
        · by_cases hright : e.2 = e'.2
          · have hleft : e.1 ≠ e'.1 := by
              intro h
              apply heq
              exact Prod.ext h hright
            have hcount := Counting.card_function_event_le_of_fiber_le
              (Iota := Coordinate n) (Alpha := Fin q)
              (k := Sum.inl e'.1)
              (P := Bad color (Sum.inr (Sum.inr (e, e')))) t (by
                intro rest
                have hL : (Sum.inl e.1 : Coordinate n) ≠ Sum.inl e'.1 := by
                  simp [hleft]
                have hR : (Sum.inr e.2 : Coordinate n) ≠ Sum.inl e'.1 := by simp
                have hR' : (Sum.inr e'.2 : Coordinate n) ≠ Sum.inl e'.1 := by simp
                let x : Fin q := rest ⟨Sum.inl e.1, hL⟩
                let y : Fin q := rest ⟨Sum.inr e.2, hR⟩
                let target : Gamma := color x y
                have hy : rest ⟨Sum.inr e'.2, hR'⟩ = y := by
                  dsimp only [y]
                  congr 1
                  apply Subtype.ext
                  simp [hright]
                have hpred : ∀ a : Fin q,
                    Bad color (Sum.inr (Sum.inr (e, e')))
                        ((Equiv.funSplitAt (Sum.inl e'.1) (Fin q)).symm (a, rest)) ↔
                      color a y = target := by
                  intro a
                  simp only [Bad]
                  rw [funSplitAt_symm_apply_of_ne _ _ hL,
                    funSplitAt_symm_apply_of_ne _ _ hR,
                    funSplitAt_symm_apply_self,
                    funSplitAt_symm_apply_of_ne _ _ hR', hy]
                  simp only [x, y, target, eq_comm]
                  exact and_iff_right heq
                have hlocalCard :
                    Fintype.card {a : Fin q // color a y = target} < t := by
                  simpa only [Nat.card_eq_fintype_card] using hlocal.2 y target
                calc
                  Fintype.card {a : Fin q //
                      Bad color (Sum.inr (Sum.inr (e, e')))
                        ((Equiv.funSplitAt (Sum.inl e'.1) (Fin q)).symm (a, rest))} =
                      Fintype.card {a : Fin q // color a y = target} :=
                    Fintype.card_congr (Equiv.subtypeEquivRight hpred)
                  _ ≤ t := hlocalCard.le)
            simpa using hcount
          · have hcount := Counting.card_function_event_le_of_fiber_le
              (Iota := Coordinate n) (Alpha := Fin q)
              (k := Sum.inr e'.2)
              (P := Bad color (Sum.inr (Sum.inr (e, e')))) t (by
                intro rest
                have hL : (Sum.inl e.1 : Coordinate n) ≠ Sum.inr e'.2 := by simp
                have hL' : (Sum.inl e'.1 : Coordinate n) ≠ Sum.inr e'.2 := by simp
                have hR : (Sum.inr e.2 : Coordinate n) ≠ Sum.inr e'.2 := by
                  simp [hright]
                let x : Fin q := rest ⟨Sum.inl e.1, hL⟩
                let x' : Fin q := rest ⟨Sum.inl e'.1, hL'⟩
                let y : Fin q := rest ⟨Sum.inr e.2, hR⟩
                let target : Gamma := color x y
                have hpred : ∀ a : Fin q,
                    Bad color (Sum.inr (Sum.inr (e, e')))
                        ((Equiv.funSplitAt (Sum.inr e'.2) (Fin q)).symm (a, rest)) ↔
                      color x' a = target := by
                  intro a
                  simp only [Bad]
                  rw [funSplitAt_symm_apply_of_ne _ _ hL,
                    funSplitAt_symm_apply_of_ne _ _ hR,
                    funSplitAt_symm_apply_of_ne _ _ hL',
                    funSplitAt_symm_apply_self]
                  simp only [x, x', y, target, eq_comm]
                  exact and_iff_right heq
                have hlocalCard :
                    Fintype.card {a : Fin q // color x' a = target} < t := by
                  simpa only [Nat.card_eq_fintype_card] using hlocal.1 x' target
                calc
                  Fintype.card {a : Fin q //
                      Bad color (Sum.inr (Sum.inr (e, e')))
                        ((Equiv.funSplitAt (Sum.inr e'.2) (Fin q)).symm (a, rest))} =
                      Fintype.card {a : Fin q // color x' a = target} :=
                    Fintype.card_congr (Equiv.subtypeEquivRight hpred)
                  _ ≤ t := hlocalCard.le)
            simpa using hcount
  have hcoord : 0 < Fintype.card (Coordinate n) :=
    Fintype.card_pos_iff.mpr ⟨Sum.inl ⟨0, hn⟩⟩
  have hsmall :
      Fintype.card (BadIndex n) *
          (t * q ^ (Fintype.card (Coordinate n) - 1)) <
        Fintype.card (Coordinate n → Fin q) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    have hcoeff : Fintype.card (BadIndex n) * t < q := by simp [q]
    have hmul :
        (Fintype.card (BadIndex n) * t) *
            q ^ (Fintype.card (Coordinate n) - 1) <
          q * q ^ (Fintype.card (Coordinate n) - 1) := by
      exact Nat.mul_lt_mul_of_pos_right hcoeff (pow_pos hq _)
    calc
      Fintype.card (BadIndex n) *
          (t * q ^ (Fintype.card (Coordinate n) - 1)) =
        (Fintype.card (BadIndex n) * t) *
          q ^ (Fintype.card (Coordinate n) - 1) := by ring
      _ < q * q ^ (Fintype.card (Coordinate n) - 1) := hmul
      _ = q ^ (Fintype.card (Coordinate n) - 1 + 1) := by
        rw [pow_succ]
        ring
      _ = q ^ Fintype.card (Coordinate n) := by
        have hcard : Fintype.card (Coordinate n) - 1 + 1 =
            Fintype.card (Coordinate n) := by omega
        rw [hcard]
  obtain ⟨sample, hsample⟩ :=
    Counting.exists_avoiding_of_event_card_le
      (bad := Bad color)
      (bound := t * q ^ (Fintype.card (Coordinate n) - 1)) hbad hsmall
  have hleftInjective : Injective (fun i : Fin n ↦ sample (Sum.inl i)) := by
    intro i i' hii
    by_contra hne
    exact hsample (Sum.inl (i, i')) ⟨hne, hii⟩
  have hrightInjective : Injective (fun j : Fin n ↦ sample (Sum.inr j)) := by
    intro j j' hjj
    by_contra hne
    exact hsample (Sum.inr (Sum.inl (j, j'))) ⟨hne, hjj⟩
  let left : Fin n ↪ Fin q := ⟨fun i ↦ sample (Sum.inl i), hleftInjective⟩
  let right : Fin n ↪ Fin q := ⟨fun j ↦ sample (Sum.inr j), hrightInjective⟩
  refine ⟨left, right, ?_⟩
  intro e e' he
  by_contra hne
  exact hsample (Sum.inr (Sum.inr (e, e'))) ⟨hne, he⟩

end RainbowBipartite
end
/-! ### Upstream module `Erdos593/TripleSystem/RainbowExpansionEmbedding.lean` -/

namespace TripleSystem

structure WitnessedBipartiteMatrix {W : Type u} {D : Type v}
    (H : TripleSystem W D) (q t : Nat) where
  left : Fin q ↪ W
  right : Fin q ↪ W
  apex : Fin q → Fin q → W
  edge : Fin q → Fin q → D
  core_disjoint : ∀ i j, left i ≠ right j
  apex_ne_left : ∀ i j k, apex i j ≠ left k
  apex_ne_right : ∀ i j k, apex i j ≠ right k
  edgeSet_eq : ∀ i j,
    H.edgeSet (edge i j) = {left i, right j, apex i j}
  locallyBounded : RainbowBipartite.LocallyBounded t apex

/-- Package independently selected cell witnesses into the matrix consumed by
the finite rainbow extraction. The global core-avoidance and local-bound
conditions remain explicit hypotheses: pair codegree alone does not supply
them. -/
def WitnessedBipartiteMatrix.ofThirdVertexWitnesses
    {W : Type u} {D : Type v} {H : TripleSystem W D} {q t : Nat}
    (left right : Fin q ↪ W) (apex : Fin q → Fin q → W)
    (cell : ∀ i j, ThirdVertexWitness H (left i) (right j) (apex i j))
    (core_disjoint : ∀ i j, left i ≠ right j)
    (apex_ne_left : ∀ i j k, apex i j ≠ left k)
    (apex_ne_right : ∀ i j k, apex i j ≠ right k)
    (locallyBounded : RainbowBipartite.LocallyBounded t apex) :
    WitnessedBipartiteMatrix H q t where
  left := left
  right := right
  apex := apex
  edge := fun i j => (cell i j).edge
  core_disjoint := core_disjoint
  apex_ne_left := apex_ne_left
  apex_ne_right := apex_ne_right
  edgeSet_eq := fun i j => (cell i j).edgeSet_eq
  locallyBounded := locallyBounded

noncomputable def WitnessedBipartiteMatrix.rainbowEmbedding
    {W : Type u} {D : Type v} {H : TripleSystem W D} {n q t : Nat}
    (M : WitnessedBipartiteMatrix H q t)
    (row column : Fin n ↪ Fin q)
    (hrainbow : RainbowBipartite.IsRainbow M.apex row column) :
    (privateVertexExpansion (completeBipartiteNN.{u} n)).Embedding H := by
  let G := completeBipartiteNN.{u} n
  let vertexMap : PrivateVertexExpansion.Point G → W
    | .inl (.inl a) => M.left (row a.down)
    | .inl (.inr b) => M.right (column b.down)
    | .inr e => M.apex (row (CompleteBipartiteEdges.coords n e).1.down)
        (column (CompleteBipartiteEdges.coords n e).2.down)
  let edgeMap : G.edgeSet → D := fun e =>
    M.edge (row (CompleteBipartiteEdges.coords n e).1.down)
      (column (CompleteBipartiteEdges.coords n e).2.down)
  have hvertexMap : Function.Injective vertexMap := by
    intro p q hpq
    rcases p with p | e <;> rcases q with q | f
    · rcases p with a | b <;> rcases q with c | d
      · have h : row a.down = row c.down := M.left.injective (by
          simpa [vertexMap] using hpq)
        have hac : a.down = c.down := row.injective h
        have hac' : a = c := ULift.ext hac
        exact congrArg (fun z => Sum.inl (Sum.inl z)) hac'
      · exfalso
        exact M.core_disjoint (row a.down) (column d.down) (by
          simpa [vertexMap] using hpq)
      · exfalso
        exact (M.core_disjoint (row c.down) (column b.down)).symm (by
          simpa [vertexMap] using hpq)
      · have h : column b.down = column d.down := M.right.injective (by
          simpa [vertexMap] using hpq)
        have hbd : b.down = d.down := column.injective h
        have hbd' : b = d := ULift.ext hbd
        exact congrArg (fun z => Sum.inl (Sum.inr z)) hbd'
    · rcases p with a | b
      · exfalso
        exact M.apex_ne_left
          (row (CompleteBipartiteEdges.coords n f).1.down)
          (column (CompleteBipartiteEdges.coords n f).2.down)
          (row a.down) (by simpa [vertexMap] using hpq.symm)
      · exfalso
        exact M.apex_ne_right
          (row (CompleteBipartiteEdges.coords n f).1.down)
          (column (CompleteBipartiteEdges.coords n f).2.down)
          (column b.down) (by simpa [vertexMap] using hpq.symm)
    · rcases q with a | b
      · exfalso
        exact M.apex_ne_left
          (row (CompleteBipartiteEdges.coords n e).1.down)
          (column (CompleteBipartiteEdges.coords n e).2.down)
          (row a.down) (by simpa [vertexMap] using hpq)
      · exfalso
        exact M.apex_ne_right
          (row (CompleteBipartiteEdges.coords n e).1.down)
          (column (CompleteBipartiteEdges.coords n e).2.down)
          (column b.down) (by simpa [vertexMap] using hpq)
    · have hcoord :
          ((CompleteBipartiteEdges.coords n e).1.down,
            (CompleteBipartiteEdges.coords n e).2.down) =
          ((CompleteBipartiteEdges.coords n f).1.down,
            (CompleteBipartiteEdges.coords n f).2.down) :=
        hrainbow (by simpa [vertexMap] using hpq)
      have hcoords : CompleteBipartiteEdges.coords n e =
          CompleteBipartiteEdges.coords n f := by
        apply Prod.ext
        · apply ULift.ext
          exact congrArg Prod.fst hcoord
        · apply ULift.ext
          exact congrArg Prod.snd hcoord
      exact congrArg Sum.inr (CompleteBipartiteEdges.coords_injective n hcoords)
  let vertexEmbedding : PrivateVertexExpansion.Point G ↪ W :=
    { toFun := vertexMap
      inj' := hvertexMap }
  exact
    { vertex := vertexEmbedding
      edge := edgeMap
      map_edge := by
        intro e
        change vertexMap '' {p | PrivateVertexExpansion.Inc G p e} =
          H.edgeSet (edgeMap e)
        rw [← CompleteBipartiteEdges.edge_coords n e]
        have hInc :
            {p | PrivateVertexExpansion.Inc G p
              (CompleteBipartiteEdges.edge n
                (CompleteBipartiteEdges.coords n e).1
                (CompleteBipartiteEdges.coords n e).2)} =
              {PrivateVertexExpansion.core G
                (Sum.inl (CompleteBipartiteEdges.coords n e).1),
               PrivateVertexExpansion.core G
                (Sum.inr (CompleteBipartiteEdges.coords n e).2),
               PrivateVertexExpansion.privateVertex G
                (CompleteBipartiteEdges.edge n
                  (CompleteBipartiteEdges.coords n e).1
                  (CompleteBipartiteEdges.coords n e).2)} := by
          change {p | PrivateVertexExpansion.Inc G p
            (⟨s(Sum.inl (CompleteBipartiteEdges.coords n e).1,
                Sum.inr (CompleteBipartiteEdges.coords n e).2), by
                simp [G, completeBipartiteNN]⟩ : G.edgeSet)} = _
          exact PrivateVertexExpansion.incidenceSet_eq G (by
            simp [G, completeBipartiteNN])
        rw [hInc]
        rw [M.edgeSet_eq]
        ext z
        simp [vertexMap, PrivateVertexExpansion.core,
          PrivateVertexExpansion.privateVertex,
          CompleteBipartiteEdges.coords_edge] }

end TripleSystem
/-! ### Upstream module `Erdos593/TripleSystem/ObligatoryAtoms.lean` -/

/-!
# Obligatory private-vertex-expansion atoms

This module is the foundational home for the balanced complete-bipartite
private-vertex-expansion atoms.  It intentionally contains no constructive
closure or bipartite-reduction imports, so the positive atom theorem can be
used by those downstream results without a dependency cycle.
-/

namespace TripleSystem

/-- The private-vertex expansion of the balanced complete bipartite graph
`K_{n,n}` in the ambient universe. -/
abbrev completeBipartiteExpansionAtom (n : ℕ) :=
  privateVertexExpansion (completeBipartiteNN.{u} n)

/-- The `K_{0,0}` expansion atom is obligatory because both its points and
edge indices are empty. -/
theorem completeBipartiteExpansionAtom_zero_isObligatory :
    (completeBipartiteExpansionAtom.{u} 0).IsObligatory := by
  intro W D _ H _
  apply Nonempty.intro
  exact
    { vertex :=
        { toFun := fun x => isEmptyElim x
          inj' := fun x => isEmptyElim x }
      edge := fun e => isEmptyElim e
      map_edge := fun e => isEmptyElim e }

end TripleSystem

/-! ### Upstream module `Erdos593/Graph/FiniteClosureLayering.lean` -/

/-!
# Finite closure layerings

This interface records the part of the closure construction needed by the
uncountable complete-bipartite forcing argument.  Its implementation will be
kept separate: in particular, the eventual construction must use
singular-cardinal-safe bounds for its countable closure stages.
-/

/-- A rank decomposition closed under a finite closure operator on `r`-sets.

The fibres are required to be smaller than the ambient carrier.  The closure
condition says that whenever every member of an `r`-set is earlier than `v`,
then every output of the closure operator on that set is earlier than `v` as
well. -/
structure FiniteClosureLayering {V : Type u} (r : ℕ)
    (Φ : {s : Finset V // s.card = r} → Finset V)
    (I : Type u) [LinearOrder I] where
  rank : V → I
  fiber_lt : ∀ i, Cardinal.mk {x : V // rank x = i} < Cardinal.mk V
  earlier_closed : ∀ (v : V) (s : Finset V) (hs : s.card = r),
    (∀ x ∈ s, rank x < rank v) →
    ∀ y ∈ Φ ⟨s, hs⟩, rank y < rank v

namespace FiniteClosureLayering

variable {V : Type u} {r : ℕ}
variable {Φ : {s : Finset V // s.card = r} → Finset V}
variable {I : Type u} [LinearOrder I]

/-- A point cannot occur in the closure of an `r`-set all of whose points are
strictly earlier than it. -/
theorem not_mem_of_all_rank_lt
    (L : FiniteClosureLayering r Φ I) (v : V) (s : Finset V)
    (hs : s.card = r) (hsmaller : ∀ x ∈ s, L.rank x < L.rank v) :
    v ∉ Φ ⟨s, hs⟩ := by
  intro hv
  exact (lt_irrefl _ (L.earlier_closed v s hs hsmaller v hv))

end FiniteClosureLayering

/-! ### Upstream module `Erdos593/Graph/FiniteClosureCardinality.lean` -/

/-!
# Cardinal bounds for finite closures

This module proves the cardinality component of the finite-closure layering
construction.  A closure step adds the finite outputs attached to all
admissible `r`-element subsets of a set.  Its countable iteration remains
strictly below an uncountable cardinal whenever the initial set does.

The proof deliberately uses an explicit bound
`max ℵ₀ #S`, rather than a regular-cardinal argument.  It is therefore valid
at singular cardinals as well.
-/

namespace FiniteClosureCardinality

open Set

variable {V : Type u}

/-- The union of all finite iterates of a set operator. -/
def iterUnion (f : Set V → Set V) (S : Set V) : Set V :=
  ⋃ n : Nat, (f^[n]) S

/-- The `r`-element finite subsets of `S`. -/
def admissible (r : Nat) (S : Set V) : Type u :=
  {s : Finset V // s.card = r ∧ ∀ x ∈ s, x ∈ S}

/-- The set underlying the finite output assigned to an admissible input. -/
def output (r : Nat) (Φ : {s : Finset V // s.card = r} → Finset V)
    {S : Set V} (s : admissible r S) : Set V :=
  ((Φ ⟨s.1, s.2.1⟩ : Finset V) : Set V)

/-- One finite-closure step. -/
def closureStep (r : Nat) (Φ : {s : Finset V // s.card = r} → Finset V)
    (S : Set V) : Set V :=
  S ∪ ⋃ s : admissible r S, output r Φ s

theorem mem_closureStep_iff
    (r : Nat) (Φ : {s : Finset V // s.card = r} → Finset V)
    (S : Set V) (x : V) :
    x ∈ closureStep r Φ S ↔ x ∈ S ∨
      ∃ s : {s : Finset V // s.card = r},
        (∀ z ∈ s.1, z ∈ S) ∧ x ∈ Φ s := by
  simp only [closureStep, Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro (hx | ⟨⟨a, ha, hinside⟩, hx⟩)
    · exact Or.inl hx
    · refine Or.inr ⟨⟨a, ha⟩, hinside, ?_⟩
      simpa [output] using hx
  · rintro (hx | ⟨s, hinside, hx⟩)
    · exact Or.inl hx
    · refine Or.inr ⟨⟨s.1, s.2, hinside⟩, ?_⟩
      simpa [output] using hx

/-- Finite closure steps are monotone in their input set. -/
theorem closureStep_mono
    (r : Nat) (Φ : {s : Finset V // s.card = r} → Finset V) :
    Monotone (closureStep r Φ) := by
  intro S T hST x hx
  rw [mem_closureStep_iff] at hx
  rw [mem_closureStep_iff]
  rcases hx with hx | ⟨s, hinside, hx⟩
  · exact Or.inl (hST hx)
  · exact Or.inr ⟨s, fun z hz => hST (hinside z hz), hx⟩

theorem mk_admissible_le_finset (r : Nat) (S : Set V) :
    Cardinal.mk (admissible r S) ≤ Cardinal.mk (Finset S) := by
  classical
  calc
    Cardinal.mk (admissible r S) ≤
        Cardinal.mk {s : Finset V // ∀ x ∈ s, x ∈ S} :=
      Cardinal.mk_subtype_le_of_subset fun _ hs => hs.2
    _ = Cardinal.mk (Finset S) :=
      (Cardinal.mk_congr (Equiv.finsetSubtypeComm fun x : V => x ∈ S)).symm

theorem mk_admissible_le
    (r : Nat) (S : Set V) (c : Cardinal.{u})
    (hc : Cardinal.aleph0 ≤ c) (hS : Cardinal.mk S ≤ c) :
    Cardinal.mk (admissible r S) ≤ c := by
  classical
  calc
    Cardinal.mk (admissible r S) ≤ Cardinal.mk (Finset S) :=
      mk_admissible_le_finset r S
    _ ≤ Cardinal.mk (List S) :=
      Cardinal.mk_le_of_surjective List.toFinset_surjective
    _ ≤ max Cardinal.aleph0 (Cardinal.mk S) := Cardinal.mk_list_le_max S
    _ ≤ c := max_le hc hS

/-- A single finite-closure step preserves every infinite cardinal bound. -/
theorem mk_closureStep_le
    (r : Nat) (Φ : {s : Finset V // s.card = r} → Finset V)
    (S : Set V) (c : Cardinal.{u})
    (hc : Cardinal.aleph0 ≤ c) (hS : Cardinal.mk S ≤ c) :
    Cardinal.mk (closureStep r Φ S) ≤ c := by
  classical
  have houtputOne (s : admissible r S) : Cardinal.mk (output r Φ s) ≤ c := by
    change Cardinal.mk ((Φ ⟨s.1, s.2.1⟩ : Finset V) : Set V) ≤ c
    exact (Cardinal.finset_card_lt_aleph0 (Φ ⟨s.1, s.2.1⟩)).le.trans hc
  have houtput :
      Cardinal.mk (⋃ s : admissible r S, output r Φ s) ≤ c := by
    calc
      Cardinal.mk (⋃ s : admissible r S, output r Φ s) ≤
          Cardinal.mk (admissible r S) *
            ⨆ s : admissible r S,
              Cardinal.mk (output r Φ s) := by
        exact Cardinal.mk_iUnion_le (output r Φ)
      _ ≤ c * c := by
        exact mul_le_mul' (mk_admissible_le r S c hc hS) (ciSup_le' houtputOne)
      _ = c := Cardinal.mul_eq_self hc
  calc
    Cardinal.mk (closureStep r Φ S) ≤
        Cardinal.mk S + Cardinal.mk (⋃ s : admissible r S, output r Φ s) :=
      Cardinal.mk_union_le _ _
    _ ≤ c + c := add_le_add hS houtput
    _ = c := Cardinal.add_eq_self hc

/-- The countable closure generated by finite closure steps. -/
def closure (r : Nat) (Φ : {s : Finset V // s.card = r} → Finset V)
    (S : Set V) : Set V :=
  iterUnion (closureStep r Φ) S

/-- A finite-closure step contains its input set. -/
theorem extensive_closureStep
    (r : Nat) (Φ : {s : Finset V // s.card = r} → Finset V) (S : Set V) :
    S ⊆ closureStep r Φ S := fun _ hx => Or.inl hx

theorem iterUnion_mem_iff
    (f : Set V → Set V) (S : Set V) (x : V) :
    x ∈ iterUnion f S ↔ ∃ n : Nat, x ∈ (f^[n]) S := by
  simp [iterUnion]

theorem iterate_stage_succ_subset
    (f : Set V → Set V) (hExt : ∀ T : Set V, T ⊆ f T)
    (S : Set V) (n : Nat) :
    (f^[n]) S ⊆ (f^[n + 1]) S := by
  simpa [Function.iterate_succ_apply'] using hExt ((f^[n]) S)

theorem iterate_stage_mono
    (f : Set V → Set V) (hExt : ∀ T : Set V, T ⊆ f T)
    (S : Set V) {n m : Nat} (hnm : n ≤ m) :
    (f^[n]) S ⊆ (f^[m]) S := by
  obtain ⟨d, rfl⟩ := Nat.le.dest hnm
  induction d with
  | zero => simp
  | succ d ih =>
      exact (ih (Nat.le_add_right _ _)).trans (by
        simpa [Nat.add_assoc] using iterate_stage_succ_subset f hExt S (n + d))

/-- A finite set in an increasing union of iterates already occurs at one
finite stage. -/
theorem finset_subset_iterate_stage
    (f : Set V → Set V) (hExt : ∀ T : Set V, T ⊆ f T)
    (S : Set V) (s : Finset V) :
    (∀ x ∈ s, x ∈ iterUnion f S) →
      ∃ n : Nat, ∀ x ∈ s, x ∈ (f^[n]) S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro _
      exact ⟨0, by simp⟩
  | @insert a s ha ih =>
      intro hs
      have haUnion : a ∈ iterUnion f S := hs a (by simp)
      rcases (iterUnion_mem_iff f S a).mp haUnion with ⟨na, hna⟩
      have hsUnion : ∀ x ∈ s, x ∈ iterUnion f S := by
        intro x hx
        exact hs x (by simp [hx])
      rcases ih hsUnion with ⟨ns, hns⟩
      refine ⟨max na ns, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact iterate_stage_mono f hExt S (Nat.le_max_left _ _) hna
      · exact iterate_stage_mono f hExt S (Nat.le_max_right _ _) (hns x hx)

/-- The seed set is contained in its finite closure. -/
theorem subset_closure
    (r : Nat) (Φ : {s : Finset V // s.card = r} → Finset V)
    (S : Set V) :
    S ⊆ closure r Φ S := by
  intro x hx
  apply (iterUnion_mem_iff (closureStep r Φ) S x).mpr
  exact ⟨0, by simpa using hx⟩

/-- The countable finite closure is closed under one further finite-output
step. -/
theorem closureStep_closure_subset
    (r : Nat) (Φ : {s : Finset V // s.card = r} → Finset V)
    (S : Set V) :
    closureStep r Φ (closure r Φ S) ⊆ closure r Φ S := by
  intro x hx
  rw [mem_closureStep_iff] at hx
  rcases hx with hx | ⟨s, hinside, hxout⟩
  · exact hx
  · have hExt : ∀ T : Set V, T ⊆ closureStep r Φ T :=
      extensive_closureStep r Φ
    obtain ⟨n, hn⟩ :=
      finset_subset_iterate_stage (closureStep r Φ) hExt S s.1 hinside
    apply (iterUnion_mem_iff (closureStep r Φ) S x).mpr
    refine ⟨n + 1, ?_⟩
    have hnext : x ∈ closureStep r Φ ((closureStep r Φ)^[n] S) := by
      rw [mem_closureStep_iff]
      exact Or.inr ⟨s, hn, hxout⟩
    simpa [Function.iterate_succ_apply'] using hnext

/-- Finite closures are monotone in their seed sets. -/
theorem closure_mono
    (r : Nat) (Φ : {s : Finset V // s.card = r} → Finset V) :
    Monotone (closure r Φ) := by
  intro S T hST x hx
  simp only [closure, iterUnion, Set.mem_iUnion] at hx ⊢
  rcases hx with ⟨n, hx⟩
  have hiter : Monotone ((closureStep r Φ)^[n]) :=
    (closureStep_mono r Φ).iterate n
  exact ⟨n, hiter hST hx⟩

/-- A countable union of iterates preserves every infinite cardinal bound
preserved by the step function. -/
theorem mk_iterUnion_le
    (f : Set V → Set V) (S : Set V) (c : Cardinal.{u})
    (hc : Cardinal.aleph0 ≤ c)
    (hstep : ∀ T : Set V, Cardinal.mk T ≤ c → Cardinal.mk (f T) ≤ c)
    (hS : Cardinal.mk S ≤ c) :
    Cardinal.mk (iterUnion f S) ≤ c := by
  have hiter : ∀ n : Nat, Cardinal.mk ((f^[n]) S) ≤ c := by
    intro n
    induction n with
    | zero => simpa using hS
    | succ n ih =>
        simpa [Function.iterate_succ_apply'] using hstep ((f^[n]) S) ih
  calc
    Cardinal.mk (iterUnion f S) ≤
        Cardinal.lift.{u} (Cardinal.mk Nat) *
          ⨆ n : Nat, Cardinal.lift.{0} (Cardinal.mk ((f^[n]) S)) := by
      simpa [iterUnion] using
        (Cardinal.mk_iUnion_le_lift (fun n : Nat => (f^[n]) S))
    _ ≤ c * c := by
      exact mul_le_mul' (by simpa using hc) (ciSup_le fun n => by simpa using hiter n)
    _ = c := Cardinal.mul_eq_self hc

/-- A finite closure of a set below an infinite cardinal stays below that
same cardinal. -/
theorem mk_closure_le
    (r : Nat) (Φ : {s : Finset V // s.card = r} → Finset V)
    (S : Set V) (c : Cardinal.{u})
    (hc : Cardinal.aleph0 ≤ c) (hS : Cardinal.mk S ≤ c) :
    Cardinal.mk (closure r Φ S) ≤ c := by
  apply mk_iterUnion_le (closureStep r Φ) S c hc
  · intro T hT
    exact mk_closureStep_le r Φ T c hc hT
  · exact hS

/-- A finite closure of a set of cardinality below an uncountable cardinal
again has cardinality below that cardinal.  No regularity assumption on `κ`
is used. -/
theorem mk_closure_lt
    (r : Nat) (Φ : {s : Finset V // s.card = r} → Finset V)
    (S : Set V) (κ : Cardinal.{u})
    (hκ : Cardinal.aleph0 < κ) (hS : Cardinal.mk S < κ) :
    Cardinal.mk (closure r Φ S) < κ := by
  let c : Cardinal.{u} := max Cardinal.aleph0 (Cardinal.mk S)
  have hc : Cardinal.aleph0 ≤ c := le_max_left _ _
  have hSc : Cardinal.mk S ≤ c := le_max_right _ _
  have hcκ : c < κ := max_lt hκ hS
  exact (mk_closure_le r Φ S c hc hSc).trans_lt hcκ

end FiniteClosureCardinality

/-! ### Upstream module `Erdos593/Graph/FiniteClosureLayeringConstruction.lean` -/

/-!
# Constructing finite closure layerings from closed covers

This module isolates the order-theoretic part of the positive-atom strategy.
Given a monotone cover by small sets which are closed under a finite-output
operator, it assigns each vertex its first cover index.  That first-entry
rank is a `FiniteClosureLayering`.

The ordinal wrapper below converts any monotone, locally small finite-output
hull into such a cover. Together with `FiniteClosureCardinality`, this also
gives the singular-cardinal-safe construction for countable finite closures.
-/

namespace FiniteClosureLayeringConstruction

open Set
open scoped Ordinal

variable {V I : Type u}

/-- The least index of a member of a well-founded cover containing `x`. -/
noncomputable def firstRank [LinearOrder I] [WellFoundedLT I]
    (C : I → Set V) (hcover : ∀ x : V, ∃ i : I, x ∈ C i) (x : V) : I :=
  wellFounded_lt.min {i | x ∈ C i} (by
    rcases hcover x with ⟨i, hi⟩
    exact ⟨i, hi⟩)

theorem firstRank_mem [LinearOrder I] [WellFoundedLT I]
    (C : I → Set V) (hcover : ∀ x : V, ∃ i : I, x ∈ C i) (x : V) :
    x ∈ C (firstRank C hcover x) := by
  unfold firstRank
  exact wellFounded_lt.min_mem {i : I | x ∈ C i} _

theorem firstRank_le_of_mem [LinearOrder I] [WellFoundedLT I]
    (C : I → Set V) (hcover : ∀ x : V, ∃ i : I, x ∈ C i)
    {x : V} {i : I} (hx : x ∈ C i) :
    firstRank C hcover x ≤ i := by
  apply le_of_not_gt
  unfold firstRank
  exact wellFounded_lt.not_lt_min {j : I | x ∈ C j} hx

/--
A monotone, small, `Φ`-closed cover produces a finite closure layering.

The condition `0 < r` is essential: when `r = 0`, the defining closure
condition would impose a constraint on the output on the empty input below
every rank, which generally cannot hold for an ordinal-style rank order.
-/
theorem exists_finiteClosureLayering_of_closed_cover
    [LinearOrder I] [WellFoundedLT I]
    {r : Nat} (Φ : {s : Finset V // s.card = r} → Finset V)
    (C : I → Set V)
    (hcover : ∀ x : V, ∃ i : I, x ∈ C i)
    (hmono : Monotone C)
    (hsmall : ∀ i : I, Cardinal.mk (C i) < Cardinal.mk V)
    (hclosed : ∀ (i : I) (s : Finset V) (hs : s.card = r),
      (∀ x ∈ s, x ∈ C i) → ∀ y ∈ Φ ⟨s, hs⟩, y ∈ C i)
    (hr : 0 < r) :
    ∃ L : FiniteClosureLayering r Φ I, L.rank = firstRank C hcover := by
  classical
  refine ⟨{ rank := firstRank C hcover
            fiber_lt := ?_
            earlier_closed := ?_ }, rfl⟩
  · intro i
    apply (Cardinal.mk_subtype_le_of_subset ?_).trans_lt (hsmall i)
    intro x hx
    change firstRank C hcover x = i at hx
    rw [← hx]
    exact firstRank_mem C hcover x
  · intro v s hs hlt
    have hspos : 0 < s.card := by
      simpa only [hs] using hr
    obtain ⟨m, hm, hmax⟩ :=
      Finset.exists_max_image s (firstRank C hcover) (Finset.card_pos.mp hspos)
    intro y hy
    have hsC : ∀ x ∈ s, x ∈ C (firstRank C hcover m) := by
      intro x hx
      exact hmono (hmax x hx) (firstRank_mem C hcover x)
    have hyC : y ∈ C (firstRank C hcover m) :=
      hclosed _ s hs hsC y hy
    exact (firstRank_le_of_mem C hcover hyC).trans_lt (hlt m hm)

/--
An ordinal-indexed small-hull construction of a finite closure layering.

Only individual initial segments of the canonical well-order of `κ` are used,
so this is valid at singular cardinals. The positive arity condition is needed
solely for the maximum-rank argument in the resulting layering.
-/
theorem exists_finiteClosureLayering_of_small_hull
    {κ : Cardinal.{u}}
    {r : Nat} (Φ : {s : Finset V // s.card = r} → Finset V)
    (hκ : Cardinal.aleph0 ≤ κ) (hV : Cardinal.mk V = κ)
    (Hull : Set V → Set V)
    (hHull_mono : Monotone Hull)
    (hHull_contains : ∀ S : Set V, S ⊆ Hull S)
    (hHull_small : ∀ S : Set V, Cardinal.mk S < κ → Cardinal.mk (Hull S) < κ)
    (hHull_closed : ∀ (S : Set V) (s : Finset V) (hs : s.card = r),
      (∀ x ∈ s, x ∈ Hull S) → ∀ y ∈ Φ ⟨s, hs⟩, y ∈ Hull S)
    (hr : 0 < r) :
    Nonempty (FiniteClosureLayering r Φ κ.ord.ToType) := by
  classical
  have hκtype : Cardinal.mk κ.ord.ToType = κ := by
    simp
  let e : V ≃ κ.ord.ToType :=
    Classical.choice (Cardinal.eq.mp (hV.trans hκtype.symm))
  refine ⟨(exists_finiteClosureLayering_of_closed_cover Φ
      (fun i : κ.ord.ToType => Hull (e.symm '' Set.Iic i)) ?_ ?_ ?_ ?_ hr).choose⟩
  · intro x
    refine ⟨e x, hHull_contains _ ?_⟩
    refine ⟨e x, ?_, e.symm_apply_apply x⟩
    change e x ≤ e x
    exact le_rfl
  · intro i j hij
    apply hHull_mono
    rintro x ⟨a, ha, rfl⟩
    exact ⟨a, ha.trans hij, rfl⟩
  · intro i
    rw [hV]
    apply hHull_small
    rw [Cardinal.mk_image_eq e.symm.injective]
    have horder : Cardinal.ord (Cardinal.mk κ.ord.ToType) = typeLT κ.ord.ToType := by
      rw [hκtype]
      exact (Ordinal.type_toType κ.ord).symm
    have htype : Cardinal.aleph0 ≤ Cardinal.mk κ.ord.ToType := by
      rwa [hκtype]
    exact (Cardinal.mk_Iic_lt i horder htype).trans_eq hκtype
  · intro i s hs hsC y hy
    exact hHull_closed _ s hs hsC y hy

/-- Every finite-output operation of positive arity on an uncountable type
has a singular-cardinal-safe finite closure layering. -/
theorem exists_finiteClosureLayering_of_uncountable
    {r : Nat} (Φ : {s : Finset V // s.card = r} → Finset V)
    (hV : Cardinal.aleph0 < Cardinal.mk V) (hr : 0 < r) :
    Nonempty (FiniteClosureLayering r Φ (Cardinal.mk V).ord.ToType) := by
  refine exists_finiteClosureLayering_of_small_hull Φ hV.le rfl
    (FiniteClosureCardinality.closure r Φ) ?_ ?_ ?_ ?_ hr
  · exact FiniteClosureCardinality.closure_mono r Φ
  · exact FiniteClosureCardinality.subset_closure r Φ
  · intro S hS
    exact FiniteClosureCardinality.mk_closure_lt r Φ S (Cardinal.mk V) hV hS
  · intro S s hs hinside y hy
    apply FiniteClosureCardinality.closureStep_closure_subset r Φ S
    rw [FiniteClosureCardinality.mem_closureStep_iff]
    exact Or.inr ⟨⟨s, hs⟩, hinside, hy⟩

end FiniteClosureLayeringConstruction

/-! ### Upstream module `Erdos593/TripleSystem/HighPairGraph.lean` -/

namespace TripleSystem

/-- A distinct pair equipped with at least `t` explicitly witnessed third
vertex completions. The explicit disequality keeps the high-pair relation
irreflexive even when `t = 0`. -/
def HighPair {W : Type u} {D : Type v}
    (H : TripleSystem W D) (t : Nat) (x y : W) : Prop :=
  x ≠ y ∧ HasPairCodegreeAtLeast H x y t

/-- The graph whose edges are distinct high-codegree pairs in a triple system. -/
def highPairGraph {W : Type u} {D : Type v}
    (H : TripleSystem W D) (t : Nat) : _root_.SimpleGraph W where
  Adj x y := HighPair H t x y
  symm := ⟨by
    rintro x y ⟨hxy, hcodeg⟩
    exact ⟨hxy.symm, (hasPairCodegreeAtLeast_comm H x y t).mp hcodeg⟩⟩
  loopless := ⟨by
    intro x hx
    exact hx.1 rfl⟩

@[simp]
theorem highPairGraph_adj {W : Type u} {D : Type v}
    (H : TripleSystem W D) (t : Nat) (x y : W) :
    (highPairGraph H t).Adj x y ↔ HighPair H t x y :=
  Iff.rfl

/-- A positive-size codegree witness determines a high pair. -/
theorem highPair_of_witness {W : Type u} {D : Type v}
    {H : TripleSystem W D} {x y : W} {t : Nat}
    (p : PairCodegreeWitness H x y t) (ht : 0 < t) : HighPair H t x y :=
  ⟨PairCodegreeWitness.left_ne_right p ht, ⟨p⟩⟩

end TripleSystem

/-! ### Upstream module `Erdos593/TripleSystem/LowCodegreeClosure.lean` -/

/-!
# Finite completion closures below a pair-codegree threshold

For a fixed ordered pair of vertices, this module packages all third vertices
which complete that pair to an edge.  If the pair does not have codegree at
least `t`, its completion set is finite, and its cardinality is strictly below
`t`.  The resulting finite outputs are the local input required by the
finite-closure layering construction used in the low-codegree branch of the
positive-atom strategy.
-/

namespace TripleSystem

variable {W : Type u} {D : Type v}

/-- The vertices which occur as a third vertex in some host edge containing
the ordered pair `(x, y)`.  The use of `Nonempty` deliberately hides the
choice of a witnessing host edge while retaining a proposition-valued set. -/
def thirdVertexSet (H : TripleSystem W D) (x y : W) : Set W :=
  {z | Nonempty (ThirdVertexWitness H x y z)}

/-- A finite family of pair completions, listed without repetitions, gives an
explicit pair-codegree witness of the same size. -/
theorem hasPairCodegreeAtLeast_of_finset_subset_thirdVertexSet
    {H : TripleSystem W D} {x y : W} {s : Finset W} {t : Nat}
    (hcard : s.card = t)
    (hsubset : (s : Set W) ⊆ thirdVertexSet H x y) :
    HasPairCodegreeAtLeast H x y t := by
  classical
  let e : (↑s : Type u) ≃ Fin t := s.equivFinOfCardEq hcard
  let third : Fin t ↪ W :=
    { toFun := fun k => (e.symm k).1
      inj' := by
        intro i j hij
        apply e.symm.injective
        apply Subtype.ext
        exact hij }
  refine ⟨PairCodegreeWitness.ofThirdVertexWitnesses third ?_⟩
  intro k
  change ThirdVertexWitness H x y ((e.symm k).1)
  exact Classical.choice (hsubset (e.symm k).property)

/-- If a pair has no `t` distinct completions, then all of its completion
vertices form a finite set. -/
theorem thirdVertexSet_finite_of_not_hasPairCodegreeAtLeast
    {H : TripleSystem W D} {x y : W} {t : Nat}
    (h : ¬ HasPairCodegreeAtLeast H x y t) :
    (thirdVertexSet H x y).Finite := by
  by_contra hinfinite
  have hinfinite' : (thirdVertexSet H x y).Infinite := hinfinite
  obtain ⟨s, hs, hcard⟩ := hinfinite'.exists_subset_card_eq t
  exact h (hasPairCodegreeAtLeast_of_finset_subset_thirdVertexSet hcard hs)

/-- The explicit finite list of all completion vertices of a pair known not
to reach the threshold `t`.  This definition depends on the low-codegree
proof only to make the finite enumeration available. -/
noncomputable def thirdVertexFinset
    {H : TripleSystem W D} {x y : W} {t : Nat}
    (h : ¬ HasPairCodegreeAtLeast H x y t) : Finset W :=
  (thirdVertexSet_finite_of_not_hasPairCodegreeAtLeast h).toFinset

theorem mem_thirdVertexFinset_iff
    {H : TripleSystem W D} {x y z : W} {t : Nat}
    (h : ¬ HasPairCodegreeAtLeast H x y t) :
    z ∈ thirdVertexFinset h ↔ Nonempty (ThirdVertexWitness H x y z) := by
  change z ∈ (thirdVertexSet_finite_of_not_hasPairCodegreeAtLeast h).toFinset ↔ _
  rw [(thirdVertexSet_finite_of_not_hasPairCodegreeAtLeast h).mem_toFinset]
  rfl

/-- A total finite output for an ordered pair: high pairs contribute no
low-codegree completion vertices, while every pair below threshold `t`
contributes all of its completion vertices. -/
noncomputable def lowCompletionFinset
    (H : TripleSystem W D) (t : Nat) (x y : W) : Finset W := by
  classical
  exact if h : HasPairCodegreeAtLeast H x y t then ∅ else thirdVertexFinset h

theorem lowCompletionFinset_eq_thirdVertexFinset_of_not_hasPairCodegreeAtLeast
    {H : TripleSystem W D} {x y : W} {t : Nat}
    (h : ¬ HasPairCodegreeAtLeast H x y t) :
    lowCompletionFinset H t x y = thirdVertexFinset h := by
  rw [lowCompletionFinset, dite_eq_right h]

theorem mem_lowCompletionFinset_iff_of_not_hasPairCodegreeAtLeast
    {H : TripleSystem W D} {x y z : W} {t : Nat}
    (h : ¬ HasPairCodegreeAtLeast H x y t) :
    z ∈ lowCompletionFinset H t x y ↔ Nonempty (ThirdVertexWitness H x y z) := by
  rw [lowCompletionFinset_eq_thirdVertexFinset_of_not_hasPairCodegreeAtLeast h]
  exact mem_thirdVertexFinset_iff h

/-- A low pair in the high-pair graph is precisely a distinct pair for which
the finite low-completion output contains every completion. -/
theorem mem_lowCompletionFinset_of_not_highPair
    {H : TripleSystem W D} {x y z : W} {t : Nat}
    (hxy : x ≠ y) (h : ¬ HighPair H t x y)
    (hz : Nonempty (ThirdVertexWitness H x y z)) :
    z ∈ lowCompletionFinset H t x y := by
  have hlow : ¬ HasPairCodegreeAtLeast H x y t := by
    intro hcodeg
    exact h ⟨hxy, hcodeg⟩
  exact (mem_lowCompletionFinset_iff_of_not_hasPairCodegreeAtLeast hlow).mpr hz

/-- The high-pair relation is symmetric in its two endpoints. -/
theorem highPair_comm
    (H : TripleSystem W D) (t : Nat) (x y : W) :
    HighPair H t x y ↔ HighPair H t y x := by
  constructor
  · rintro ⟨hxy, hcodeg⟩
    exact ⟨hxy.symm, (hasPairCodegreeAtLeast_comm H x y t).mp hcodeg⟩
  · rintro ⟨hyx, hcodeg⟩
    exact ⟨hyx.symm, (hasPairCodegreeAtLeast_comm H y x t).mp hcodeg⟩

/-- A chosen ordering of a two-element finite set.  The ordering is arbitrary,
but its two endpoints are distinct and recover the original unordered pair. -/
structure PairEndpoints (s : Finset W) where
  left : W
  right : W
  ne : left ≠ right
  eq_pair : (s : Set W) = {left, right}

/-- Choose an ordering of a two-element finite set. -/
noncomputable def choosePairEndpoints
    (s : {s : Finset W // s.card = 2}) : PairEndpoints s.1 :=
  Classical.choice (by
  classical
  obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.mp s.2
  exact ⟨⟨x, y, hxy, by simp [hs]⟩⟩)

theorem choosePairEndpoints_ne
    (s : {s : Finset W // s.card = 2}) :
    (choosePairEndpoints s).left ≠ (choosePairEndpoints s).right :=
  (choosePairEndpoints s).ne

theorem choosePairEndpoints_eq_pair
    (s : {s : Finset W // s.card = 2}) :
    (s.1 : Set W) = {(choosePairEndpoints s).left, (choosePairEndpoints s).right} :=
  (choosePairEndpoints s).eq_pair

/-- Any displayed ordering of the same two-element set agrees with the chosen
ordering, either directly or after swapping the two endpoints. -/
theorem choosePairEndpoints_eq_or_eq_swap
    (s : {s : Finset W // s.card = 2}) {x y : W}
    (hs : (s.1 : Set W) = {x, y}) :
    ((choosePairEndpoints s).left = x ∧ (choosePairEndpoints s).right = y) ∨
      ((choosePairEndpoints s).left = y ∧ (choosePairEndpoints s).right = x) := by
  have hpairs : ({x, y} : Set W) =
      {(choosePairEndpoints s).left, (choosePairEndpoints s).right} :=
    hs.symm.trans (choosePairEndpoints_eq_pair s)
  rcases Set.pair_eq_pair_iff.mp hpairs with ⟨hleft, hright⟩ | ⟨hleft, hright⟩
  · exact Or.inl ⟨hleft.symm, hright.symm⟩
  · exact Or.inr ⟨hright.symm, hleft.symm⟩

/-- A total arity-two finite-output operator.  Its input type is exactly the
one required by `FiniteClosureCardinality.closure` and
`FiniteClosureLayeringConstruction.exists_finiteClosureLayering_of_uncountable`.
The arbitrary endpoint ordering does not affect the intended low-codegree
closure because pair-codegree and third-vertex witnesses are symmetric. -/
noncomputable def lowPairClosureFinset
    (H : TripleSystem W D) (t : Nat) :
    {s : Finset W // s.card = 2} → Finset W :=
  fun s => lowCompletionFinset H t (choosePairEndpoints s).left
    (choosePairEndpoints s).right

theorem mem_lowPairClosureFinset_of_not_highPair
    {H : TripleSystem W D} {t : Nat}
    (s : {s : Finset W // s.card = 2}) {z : W}
    (h : ¬ HighPair H t (choosePairEndpoints s).left (choosePairEndpoints s).right)
    (hz : Nonempty (ThirdVertexWitness H (choosePairEndpoints s).left
      (choosePairEndpoints s).right z)) :
    z ∈ lowPairClosureFinset H t s := by
  change z ∈ lowCompletionFinset H t (choosePairEndpoints s).left
    (choosePairEndpoints s).right
  exact mem_lowCompletionFinset_of_not_highPair (choosePairEndpoints_ne s) h hz

/-- The arity-two closure operator contains every completion of any displayed
low pair.  This is the order-independent form used when a triple edge supplies
the pair `{x, y}` only as an unordered finite set. -/
theorem mem_lowPairClosureFinset_of_not_highPair_of_pair
    {H : TripleSystem W D} {t : Nat}
    (s : {s : Finset W // s.card = 2}) {x y z : W}
    (hs : (s.1 : Set W) = {x, y})
    (h : ¬ HighPair H t x y)
    (hz : Nonempty (ThirdVertexWitness H x y z)) :
    z ∈ lowPairClosureFinset H t s := by
  rcases choosePairEndpoints_eq_or_eq_swap s hs with hdirect | hswap
  · apply mem_lowPairClosureFinset_of_not_highPair s
      (by simpa [hdirect.1, hdirect.2] using h)
    simpa [hdirect.1, hdirect.2] using hz
  · have hlowSwap : ¬ HighPair H t y x := by
      intro hyx
      exact h ((highPair_comm H t x y).mpr hyx)
    have hzSwap : Nonempty (ThirdVertexWitness H y x z) := by
      rcases hz with ⟨p⟩
      exact ⟨p.swap⟩
    apply mem_lowPairClosureFinset_of_not_highPair s
      (by simpa [hswap.1, hswap.2] using hlowSwap)
    simpa [hswap.1, hswap.2] using hzSwap

end TripleSystem

/-! ### Upstream module `Erdos593/TripleSystem/LowCodegreeLayering.lean` -/

/-!
# Layering the low-codegree completion closure

This module instantiates the finite closure-layering construction with the
two-point low-codegree completion closure.  Its main local consequence is that
a completion of a low pair cannot lie strictly after both endpoints.
-/

namespace TripleSystem

variable {W : Type u} {D : Type v}

/-- The finite low-pair completion operator admits a finite closure layering
on every uncountable host vertex type. -/
theorem exists_lowPairClosureLayering_of_uncountable
    (H : TripleSystem W D) (t : Nat)
    (hW : Cardinal.aleph0 < Cardinal.mk W) :
    Nonempty (FiniteClosureLayering 2 (lowPairClosureFinset H t)
      (Cardinal.mk W).ord.ToType) := by
  exact _root_.Erdos593.FiniteClosureLayeringConstruction.exists_finiteClosureLayering_of_uncountable
    (lowPairClosureFinset H t) hW (by decide)

/-- In any layering for the low-pair completion closure, a completion vertex
of a pair that is not high at threshold `t` cannot be strictly later than both
of its endpoints. -/
theorem not_both_rank_lt_of_thirdVertexWitness_of_not_highPair
    {I : Type u} [LinearOrder I]
    {H : TripleSystem W D} {t : Nat} {x y z : W}
    (L : FiniteClosureLayering 2 (lowPairClosureFinset H t) I)
    (p : ThirdVertexWitness H x y z)
    (hxy : Not (HighPair H t x y)) :
    Not (And (L.rank x < L.rank z) (L.rank y < L.rank z)) := by
  classical
  intro hboth
  have hxz : L.rank x < L.rank z := hboth.1
  have hyz : L.rank y < L.rank z := hboth.2
  let s : {q : Finset W // q.card = 2} := by
    exact Subtype.mk ({x, y} : Finset W) (Finset.card_pair p.left_ne_right)
  have hs : (s.1 : Set W) = {x, y} := by
    dsimp only [s]
    ext w
    simp
  have hz : Membership.mem (lowPairClosureFinset H t s) z :=
    mem_lowPairClosureFinset_of_not_highPair_of_pair (H := H) (t := t)
      s hs hxy (Nonempty.intro p)
  have hnot : Not (Membership.mem (lowPairClosureFinset H t s) z) := by
    apply FiniteClosureLayering.not_mem_of_all_rank_lt L z s.1 s.2
    intro w hw
    have hwset : Membership.mem (s.1 : Set W) w := by
      exact hw
    rw [hs] at hwset
    have hw' : Or (w = x) (w = y) := by
      simpa using hwset
    cases hw' with
    | inl hwx =>
        subst w
        exact hxz
    | inr hwy =>
        subst w
        exact hyz
  exact hnot hz

end TripleSystem

/-! ### Upstream module `Erdos593/TripleSystem/MinimalBadCore.lean` -/

/-!
# Cardinal-minimal bad triple-system cores

This module isolates the cardinal-minimal-counterexample consequence needed
for the positive-atom theorem.  It deliberately does not attempt the global
colouring or the remaining closure/layering construction.
-/

section

open scoped Cardinal

namespace TripleSystem

/-- `AtomFreeUncountablyChromaticCard F κ` says that there is a triple system
on a carrier of cardinality `κ` which is uncountably chromatic and avoids the
fixed atom `F` as a non-induced subconfiguration.  The witnesses remain in the
fixed universes, so the cardinal minimisation below is universe-local. -/
def AtomFreeUncountablyChromaticCard
    {A : Type u} {E : Type v} (F : TripleSystem A E) (κ : Cardinal.{u}) : Prop :=
  ∃ (W : Type u) (D : Type v) (H : TripleSystem W D),
    Cardinal.mk W = κ ∧
      ℵ₀ < H.chromaticCardinal ∧
        ¬ F.Appears H

/-- Select the least vertex cardinality of an uncountably chromatic triple
system which avoids a fixed atom.  This is cardinal minimisation, not
minimisation under subconfiguration inclusion. -/
theorem exists_minimalAtomFreeUncountablyChromaticCard
    {A : Type u} {E : Type v} (F : TripleSystem A E)
    (h : ∃ κ : Cardinal.{u}, AtomFreeUncountablyChromaticCard F κ) :
    ∃ κ : Cardinal.{u},
      AtomFreeUncountablyChromaticCard F κ ∧
        ∀ κ' : Cardinal.{u}, κ' < κ →
          ¬ AtomFreeUncountablyChromaticCard F κ' := by
  rcases h with ⟨κ₀, hκ₀⟩
  let B : Set Cardinal.{u} := fun κ => AtomFreeUncountablyChromaticCard F κ
  have hB : B.Nonempty := ⟨κ₀, hκ₀⟩
  let κ := Cardinal.lt_wf.min B hB
  refine ⟨κ, Cardinal.lt_wf.min_mem B hB, ?_⟩
  intro κ' hκ' hbad
  exact (Cardinal.lt_wf.not_lt_min B hbad) hκ'

/-- A triple system is locally countably chromatic below its vertex cardinal
when every restriction to a strictly smaller carrier has chromatic cardinal at
most `ℵ₀`. -/
def LocallyCountablyChromaticBelow {W : Type u} {D : Type v}
    (H : TripleSystem W D) : Prop :=
  ∀ S : Set W, Cardinal.mk S < Cardinal.mk W →
    (H.vertexRestriction S).chromaticCardinal ≤ ℵ₀

/-- Cardinal minimality of an uncountably chromatic atom-free triple system
makes every restriction to a strictly smaller carrier countably chromatic. -/
theorem locallyCountablyChromaticBelow_of_minimalBad
    {A : Type u} {E : Type v} (F : TripleSystem A E)
    {W : Type u} {D : Type v} (H : TripleSystem W D)
    {κ : Cardinal.{u}}
    (hcard : Cardinal.mk W = κ)
    (hfree : ¬ F.Appears H)
    (hmin : ∀ κ' : Cardinal.{u}, κ' < κ →
      ¬ AtomFreeUncountablyChromaticCard F κ') :
    LocallyCountablyChromaticBelow H := by
  intro S hS
  apply le_of_not_gt
  intro hunc
  apply hmin (Cardinal.mk S) (by simpa [hcard] using hS)
  unfold AtomFreeUncountablyChromaticCard
  refine ⟨(S : Type u), H.RestrictedEdge S, H.vertexRestriction S, rfl, hunc, ?_⟩
  intro happ
  exact hfree (Appears.trans F happ
    (Nonempty.intro (H.vertexRestrictionEmbedding S)))

end TripleSystem

end

/-! ### Upstream module `Erdos593/Graph/CompleteBipartiteCopy.lean` -/

/-!
# Copies of balanced complete bipartite graphs

An explicit non-induced `K_{n,n}` copy is assembled from two disjoint finite
families with all cross adjacencies. The common-neighbour formulation is the
one used by the closure-chain proof of manuscript Lemma 2.1.
-/

namespace SimpleGraph

variable {V : Type u} (G : _root_.SimpleGraph V)

/-- Enumerate an `n`-element finset by the universe-compatible finite part. -/
noncomputable def finiteBipartitePartEquivFinset (s : Finset V) {n : ℕ}
    (hcard : s.card = n) : FiniteBipartitePart.{u} n ≃ s :=
  Equiv.ulift.{u, 0}.trans <|
    (finCongr hcard.symm).trans
      ((finCongr (Fintype.card_coe s).symm).trans (Fintype.equivFin s).symm)

/-- Enumerate an `n`-element finset as a universe-compatible injected side. -/
noncomputable def finiteBipartitePartEmbeddingFinset (s : Finset V) {n : ℕ}
    (hcard : s.card = n) : FiniteBipartitePart.{u} n ↪ V :=
  (finiteBipartitePartEquivFinset s hcard).toEmbedding.trans
    (Function.Embedding.subtype _)

theorem finiteBipartitePartEmbeddingFinset_mem (s : Finset V) {n : ℕ}
    (hcard : s.card = n) (i : FiniteBipartitePart.{u} n) :
    finiteBipartitePartEmbeddingFinset s hcard i ∈ s := by
  classical
  change ((finiteBipartitePartEquivFinset s hcard i : s) : V) ∈ s
  exact (finiteBipartitePartEquivFinset s hcard i).property

/-- Two disjoint injective sides with every cross edge give a non-induced
copy of `K_{n,n}`. -/
def completeBipartiteNNCopyOfEmbeddings (n : ℕ)
    (left right : FiniteBipartitePart.{u} n ↪ V)
    (hdisjoint : ∀ a b, left a ≠ right b)
    (hadj : ∀ a b, G.Adj (left a) (right b)) :
    _root_.SimpleGraph.Copy (completeBipartiteNN.{u} n) G where
  toHom :=
    { toFun := Sum.elim left right
      map_rel' := by
        intro x y hxy
        rcases x with x | x <;> rcases y with y | y
        · simp at hxy
        · exact hadj x y
        · exact (hadj y x).symm
        · simp at hxy }
  injective' := by
    intro x y hxy
    rcases x with x | x <;> rcases y with y | y
    · exact congrArg Sum.inl (left.injective hxy)
    · exact (hdisjoint x y hxy).elim
    · exact (hdisjoint y x hxy.symm).elim
    · exact congrArg Sum.inr (right.injective hxy)

/-- Common neighbours of a finite left side. -/
def commonNeighborSet {n : ℕ}
    (left : FiniteBipartitePart.{u} n ↪ V) : Set V :=
  {v | ∀ i, G.Adj (left i) v}

/-- An embedding of a second side into the common-neighbour set produces a
`K_{n,n}` copy. Disjointness follows automatically from looplessness. -/
def completeBipartiteNNCopyOfCommonNeighbors {n : ℕ}
    (left : FiniteBipartitePart.{u} n ↪ V)
    (right : FiniteBipartitePart.{u} n ↪ commonNeighborSet G left) :
    _root_.SimpleGraph.Copy (completeBipartiteNN.{u} n) G := by
  let rightV : FiniteBipartitePart.{u} n ↪ V :=
    right.trans (Function.Embedding.subtype _)
  apply completeBipartiteNNCopyOfEmbeddings G n left rightV
  · intro a b hab
    have hAdj : G.Adj (left a) (rightV b) := (right b).property a
    exact G.loopless.irrefl (left a) (hab ▸ hAdj)
  · intro a b
    exact (right b).property a

/-- In a `K_{n,n}`-free graph, the common-neighbour type of every injected
left side admits no injected second side. -/
theorem no_embedding_commonNeighbors_of_no_completeBipartiteNNCopy {n : ℕ}
    (hfree : IsEmpty
      (_root_.SimpleGraph.Copy (completeBipartiteNN.{u} n) G))
    (left : FiniteBipartitePart.{u} n ↪ V) :
    IsEmpty (FiniteBipartitePart.{u} n ↪ commonNeighborSet G left) :=
  ⟨fun right ↦ hfree.false
    (completeBipartiteNNCopyOfCommonNeighbors G left right)⟩

/-- In a `K_{n,n}`-free graph every common-neighbour set of an injected
`n`-element side is finite. -/
theorem commonNeighborSet_finite_of_no_completeBipartiteNNCopy {n : ℕ}
    (hfree : IsEmpty
      (_root_.SimpleGraph.Copy (completeBipartiteNN.{u} n) G))
    (left : FiniteBipartitePart.{u} n ↪ V) :
    Set.Finite (commonNeighborSet G left) := by
  classical
  let S := commonNeighborSet G left
  have hno := no_embedding_commonNeighbors_of_no_completeBipartiteNNCopy G hfree left
  by_contra hfinite
  let : Infinite S := Set.infinite_coe_iff.mpr hfinite
  let finToNat : FiniteBipartitePart.{u} n ↪ ℕ :=
    (Equiv.ulift.{u, 0}.toEmbedding).trans Fin.valEmbedding
  let right : FiniteBipartitePart.{u} n ↪ S :=
    finToNat.trans (Infinite.natEmbedding S)
  exact hno.false right

/-- A non-induced `K_{q,q}` copy supplies injected finite left and right
sides, with all cross adjacencies and no cross-side collisions. -/
theorem exists_finEmbeddings_of_completeBipartiteNNCopy {q : Nat}
    (f : _root_.SimpleGraph.Copy (completeBipartiteNN.{u} q) G) :
    ∃ left right : Fin q ↪ V,
      (∀ i j, left i ≠ right j) ∧ ∀ i j, G.Adj (left i) (right j) := by
  let left : Fin q ↪ V :=
    { toFun := fun i => f (Sum.inl (ULift.up i))
      inj' := by
        intro i j hij
        have h := f.injective hij
        simpa using h }
  let right : Fin q ↪ V :=
    { toFun := fun j => f (Sum.inr (ULift.up j))
      inj' := by
        intro i j hij
        have h := f.injective hij
        simpa using h }
  refine ⟨left, right, ?_, ?_⟩
  · intro i j h
    have hsrc : (completeBipartiteNN.{u} q).Adj
        (Sum.inl (ULift.up i)) (Sum.inr (ULift.up j)) := by
      simp [completeBipartiteNN]
    have htgt : G.Adj (left i) (right j) := by
      exact f.toHom.map_adj hsrc
    exact G.loopless.irrefl (left i) (h ▸ htgt)
  · intro i j
    have hsrc : (completeBipartiteNN.{u} q).Adj
        (Sum.inl (ULift.up i)) (Sum.inr (ULift.up j)) := by
      simp [completeBipartiteNN]
    exact f.toHom.map_adj hsrc

end SimpleGraph

/-! ### Upstream module `Erdos593/Graph/FiniteOutdegreeColoring.lean` -/

/-!
# Finite-outdegree colouring

This file isolates the compactness lemma used by the rooted-abundance
argument.  A family `targets x` specifies at most `d` directed neighbours of
each vertex.  The undirected graph generated by those arrows has a proper
colouring with `2 * d + 1` colours.  The finite argument is greedy deletion
after a double-counting estimate, and `Finset.rado_selection` supplies the
global colouring.
-/

namespace FiniteOutdegreeColoring

variable {α : Type u}

section Finite

variable [DecidableEq α]

/-- Neighbours, inside `s`, in the undirected graph generated by the directed
sets `targets`. -/
def neighbors (targets : α → Finset α) (s : Finset α) (x : α) : Finset α :=
  s.filter fun y => y ≠ x ∧ (y ∈ targets x ∨ x ∈ targets y)

/-- Outgoing targets which remain inside a finite set. -/
private def outgoing (targets : α → Finset α) (s : Finset α) (x : α) : Finset α :=
  (targets x).filter fun y => y ∈ s

/-- Generators inside a finite set which point to a prescribed vertex. -/
private def incoming (targets : α → Finset α) (s : Finset α) (x : α) : Finset α :=
  s.filter fun y => x ∈ targets y

private theorem neighbors_subset_union (targets : α → Finset α)
    (s : Finset α) (x : α) :
    neighbors targets s x ⊆ outgoing targets s x ∪ incoming targets s x := by
  intro y hy
  simp only [neighbors, Finset.mem_filter] at hy
  rcases hy.2.2 with hyout | hyin
  · exact Finset.mem_union_left _ (by simp [outgoing, hy.1, hyout])
  · exact Finset.mem_union_right _ (by simp [incoming, hy.1, hyin])

private theorem sum_incoming_eq_sum_outgoing (targets : α → Finset α)
    (s : Finset α) :
    (∑ x ∈ s, (incoming targets s x).card) =
      ∑ x ∈ s, (outgoing targets s x).card := by
  rw [show (∑ x ∈ s, (incoming targets s x).card) =
      ∑ x ∈ s, ∑ y ∈ s, if x ∈ targets y then 1 else 0 by
        simp only [incoming, Finset.card_filter]]
  rw [Finset.sum_comm]
  simp only [outgoing, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro y hy
  rw [← Finset.card_filter, ← Finset.card_filter]
  congr 1
  ext z
  simp [and_comm]

/-- The generated undirected graph has average degree at most `2*d` on every
finite vertex set. -/
theorem sum_neighbors_le (targets : α → Finset α) (d : ℕ)
    (hcard : ∀ x, (targets x).card ≤ d) (s : Finset α) :
    (∑ x ∈ s, (neighbors targets s x).card) ≤ 2 * s.card * d := by
  calc
    (∑ x ∈ s, (neighbors targets s x).card) ≤
        ∑ x ∈ s, ((outgoing targets s x).card + (incoming targets s x).card) := by
      gcongr with x hx
      exact (Finset.card_le_card (neighbors_subset_union targets s x)).trans
        (Finset.card_union_le _ _)
    _ = (∑ x ∈ s, (outgoing targets s x).card) +
        ∑ x ∈ s, (incoming targets s x).card := by
      simp only [Finset.sum_add_distrib]
    _ = 2 * (∑ x ∈ s, (outgoing targets s x).card) := by
      rw [sum_incoming_eq_sum_outgoing]
      rw [two_mul]
    _ ≤ 2 * (s.card * d) := by
      gcongr
      calc
        (∑ x ∈ s, (outgoing targets s x).card) ≤ ∑ _x ∈ s, d := by
          gcongr with x hx
          exact (Finset.card_filter_le _ _).trans (hcard x)
        _ = s.card * d := by simp
    _ = 2 * s.card * d := by ac_rfl

/-- Some vertex of every nonempty finite set has at most `2*d` generated
neighbours in that set. -/
theorem exists_neighbors_card_le (targets : α → Finset α) (d : ℕ)
    (hcard : ∀ x, (targets x).card ≤ d) {s : Finset α} (hs : s.Nonempty) :
    ∃ x ∈ s, (neighbors targets s x).card ≤ 2 * d := by
  by_contra h
  push Not at h
  have hlower : s.card * (2 * d + 1) ≤
      ∑ x ∈ s, (neighbors targets s x).card := by
    calc
      s.card * (2 * d + 1) = ∑ _x ∈ s, (2 * d + 1) := by simp
      _ ≤ ∑ x ∈ s, (neighbors targets s x).card := by
        gcongr with x hx
        exact Nat.succ_le_iff.mpr (h x hx)
  have hupper := sum_neighbors_le targets d hcard s
  have hpos : 0 < s.card := Finset.card_pos.mpr hs
  nlinarith

/-- Properness of a colouring on a finite vertex set for the graph generated
by `targets`. -/
def ProperOn (targets : α → Finset α) (s : Finset α)
    {C : Type*} (color : α → C) : Prop :=
  ∀ ⦃x y : α⦄, x ∈ s → y ∈ s → x ≠ y →
    (y ∈ targets x ∨ x ∈ targets y) → color x ≠ color y

/-- Every finite induced subgraph generated by `targets` has the greedy
`2*d+1` colouring. -/
theorem finite_properColoring (targets : α → Finset α) (d : ℕ)
    (hcard : ∀ x, (targets x).card ≤ d) (s : Finset α) :
    ∃ color : α → Fin (2 * d + 1), ProperOn targets s color := by
  classical
  induction hsize : s.card using Nat.strong_induction_on generalizing s with
  | h n ih =>
      by_cases hs : s.Nonempty
      · obtain ⟨x, hx, hxdeg⟩ := exists_neighbors_card_le targets d hcard hs
        have herase_card : (s.erase x).card < n := by
          rw [← hsize]
          exact Finset.card_erase_lt_of_mem hx
        obtain ⟨color, hcolor⟩ := ih (s.erase x).card herase_card (s.erase x) rfl
        let used : Finset (Fin (2 * d + 1)) :=
          (neighbors targets s x).image color
        have hused : used.card < Fintype.card (Fin (2 * d + 1)) := by
          calc
            used.card ≤ (neighbors targets s x).card := Finset.card_image_le
            _ ≤ 2 * d := hxdeg
            _ < 2 * d + 1 := Nat.lt_succ_self _
            _ = Fintype.card (Fin (2 * d + 1)) := by simp
        obtain ⟨fresh, hfresh⟩ : ∃ fresh : Fin (2 * d + 1), fresh ∉ used := by
          by_contra hall
          push Not at hall
          have huniv : used = Finset.univ := Finset.eq_univ_of_forall hall
          rw [huniv, Finset.card_univ] at hused
          exact (Nat.lt_irrefl _ hused)
        let color' : α → Fin (2 * d + 1) := fun y =>
          if y = x then fresh else color y
        refine ⟨color', ?_⟩
        intro y z hy hz hyz hadj
        by_cases hyx : y = x
        · subst y
          have hzmem : z ∈ neighbors targets s x := by
            exact Finset.mem_filter.mpr ⟨hz, hyz.symm, hadj⟩
          have hcz : color z ∈ used := by
            exact Finset.mem_image.mpr ⟨z, hzmem, rfl⟩
          simp only [color', ite_eq_left rfl, ite_eq_right hyz.symm]
          intro heq
          apply hfresh
          rw [heq]
          exact hcz
        · by_cases hzx : z = x
          · subst z
            have hymem : y ∈ neighbors targets s x := by
              exact Finset.mem_filter.mpr ⟨hy, hyx, hadj.elim Or.inr Or.inl⟩
            have hcy : color y ∈ used := by
              exact Finset.mem_image.mpr ⟨y, hymem, rfl⟩
            simp only [color', ite_eq_right hyx, ite_eq_left rfl]
            intro heq
            apply hfresh
            rw [← heq]
            exact hcy
          · simp only [color', ite_eq_right hyx, ite_eq_right hzx]
            apply hcolor
            · simpa [Finset.mem_erase, hyx] using hy
            · simpa [Finset.mem_erase, hzx] using hz
            · exact hyz
            · exact hadj
      · have hempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        exact ⟨fun _ => 0, by simp [ProperOn, hempty]⟩

end Finite

/-- A uniformly finite family of directed target sets generates a finitely
colourable undirected graph.  This is the exact de Bruijn--Erdős compactness
boundary used in the rooted-abundance proof. -/
theorem exists_coloring (targets : α → Finset α) (d : ℕ)
    (hcard : ∀ x, (targets x).card ≤ d) :
    ∃ color : α → Fin (2 * d + 1),
      ∀ ⦃x y : α⦄, x ≠ y → (y ∈ targets x ∨ x ∈ targets y) →
        color x ≠ color y := by
  classical
  let localColor : Finset α → α → Fin (2 * d + 1) := fun s =>
    Classical.choose (finite_properColoring targets d hcard s)
  have hlocal (s : Finset α) : ProperOn targets s (localColor s) :=
    Classical.choose_spec (finite_properColoring targets d hcard s)
  obtain ⟨color, hcolor⟩ := Finset.rado_selection localColor
  refine ⟨color, ?_⟩
  intro x y hxy hadj
  obtain ⟨t, hsub, hagree⟩ := hcolor {x, y}
  have hxt : x ∈ t := hsub (by simp)
  have hyt : y ∈ t := hsub (by simp)
  rw [hagree x (by simp), hagree y (by simp)]
  exact hlocal t hxt hyt hxy hadj

end FiniteOutdegreeColoring

/-! ### Upstream module `Erdos593/Graph/CountableColoring.lean` -/

/-!
# Countable graph colouring interfaces

This file turns the set-family compactness result in
`FiniteOutdegreeColoring` into graph colourings and packages the layer-product
argument used in manuscript Lemma 2.1. The genuinely infinitary construction
of a small closed layer decomposition is deliberately kept separate.
-/

namespace SimpleGraph

variable {V : Type u}

/-- A graph is countably colourable when it has a proper colouring by natural
numbers. -/
def CountablyColorable (G : _root_.SimpleGraph V) : Prop :=
  Nonempty (G.Coloring ℕ)

/-- A graph whose edges are covered by uniformly finite directed target sets
has the finite `2*d+1` colouring supplied by de Bruijn--Erdős/Rado
compactness. -/
theorem coloring_of_finite_targets (G : _root_.SimpleGraph V)
    (targets : V → Finset V) (d : ℕ)
    (hcard : ∀ x, (targets x).card ≤ d)
    (hcover : ∀ {x y : V}, G.Adj x y →
      y ∈ targets x ∨ x ∈ targets y) :
    Nonempty (G.Coloring (Fin (2 * d + 1))) := by
  classical
  obtain ⟨color, hcolor⟩ :=
    FiniteOutdegreeColoring.exists_coloring targets d hcard
  refine ⟨_root_.SimpleGraph.Coloring.mk color ?_⟩
  intro x y hxy
  exact hcolor (G.ne_of_adj hxy) (hcover hxy)

/-- Combine a countable colouring of each rank fibre with a finite colouring
of all cross-rank edges. -/
theorem countablyColorable_of_within_and_cross
    (G : _root_.SimpleGraph V) {I : Type v} (rank : V → I)
    (within : V → ℕ) {k : ℕ} (cross : V → Fin k)
    (hwithin : ∀ {x y : V}, G.Adj x y → rank x = rank y →
      within x ≠ within y)
    (hcross : ∀ {x y : V}, G.Adj x y → rank x ≠ rank y →
      cross x ≠ cross y) :
    CountablyColorable G := by
  refine ⟨_root_.SimpleGraph.Coloring.mk
    (fun x ↦ Nat.pair (within x) (cross x).val) ?_⟩
  intro x y hxy hEq
  have hp := Nat.pair_eq_pair.mp hEq
  by_cases hrank : rank x = rank y
  · exact hwithin hxy hrank hp.1
  · exact hcross hxy hrank (Fin.ext hp.2)

/-- The exact reusable layer lemma behind the graph argument. If every rank
fibre is countably colourable and every vertex has at most `d` neighbours of
smaller rank, then the whole graph is countably colourable.

No well-foundedness or cardinal assumption on the rank type is needed here;
those belong only to the construction of the ranks. -/
theorem countablyColorable_of_finite_back_neighbors
    (G : _root_.SimpleGraph V) {I : Type v} [LinearOrder I]
    (rank : V → I) (d : ℕ)
    (hfinite : ∀ x : V,
      Set.Finite {y : V | G.Adj x y ∧ rank y < rank x})
    (hcard : ∀ x : V,
      (hfinite x).toFinset.card ≤ d)
    (hfiber : ∀ i : I,
      CountablyColorable (G.induce {x : V | rank x = i})) :
    CountablyColorable G := by
  classical
  let targets : V → Finset V := fun x ↦ (hfinite x).toFinset
  have htargets_card : ∀ x, (targets x).card ≤ d := by
    intro x
    exact hcard x
  have htargets_cover : ∀ {x y : V}, G.Adj x y → rank x ≠ rank y →
      y ∈ targets x ∨ x ∈ targets y := by
    intro x y hxy hne
    rcases lt_or_gt_of_ne hne with hxyRank | hyxRank
    · right
      simp only [targets, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨hxy.symm, hxyRank⟩
    · left
      simp only [targets, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨hxy, hyxRank⟩
  let crossGraph : _root_.SimpleGraph V :=
    _root_.SimpleGraph.fromRel fun x y ↦ G.Adj x y ∧ rank x ≠ rank y
  have hcross_cover : ∀ {x y : V}, crossGraph.Adj x y →
      y ∈ targets x ∨ x ∈ targets y := by
    intro x y hxy
    rcases hxy.2 with h | h
    · exact htargets_cover h.1 h.2
    · exact htargets_cover h.1.symm h.2.symm
  obtain ⟨cross⟩ :=
    coloring_of_finite_targets crossGraph targets d htargets_card hcross_cover
  let layerColor : ∀ i : I,
      (G.induce {x : V | rank x = i}).Coloring ℕ := fun i ↦
    Classical.choice (hfiber i)
  let fiberColor : I → V → ℕ := fun i x ↦
    if hx : rank x = i then layerColor i ⟨x, hx⟩ else 0
  have hfiberColor (i : I) {x y : V} (hxy : G.Adj x y)
      (hx : rank x = i) (hy : rank y = i) :
      fiberColor i x ≠ fiberColor i y := by
    simp only [fiberColor, dite_eq_left hx, dite_eq_left hy]
    exact (layerColor i).valid hxy
  let within : V → ℕ := fun x ↦ fiberColor (rank x) x
  have hwithin : ∀ {x y : V}, G.Adj x y → rank x = rank y →
      within x ≠ within y := by
    intro x y hxy hrank
    change fiberColor (rank x) x ≠ fiberColor (rank y) y
    rw [hrank]
    exact hfiberColor (rank y) hxy hrank rfl
  apply countablyColorable_of_within_and_cross G rank within cross hwithin
  intro x y hxy hne
  exact cross.valid ⟨G.ne_of_adj hxy, Or.inl ⟨hxy, hne⟩⟩

end SimpleGraph

/-! ### Upstream module `Erdos593/Graph/CompleteBipartiteLayering.lean` -/

/-!
# Closure layerings and complete-bipartite forcing

This file supplies the local graph-theoretic half of the positive-atom
strategy.  In a `K_{n,n}`-free graph, a rank layering closed under finite
common-neighbour sets has fewer than `n` backward neighbours at every
vertex.  Thus, once its fibres are countably colourable, the whole graph is
countably colourable.

Constructing such a layering with small fibres is deliberately separate: it
is the singular-cardinal-sensitive infinitary part of the argument.
-/

namespace SimpleGraph

variable {V : Type u} (G : _root_.SimpleGraph V)

/-- If a set admits no injected `n`-element bipartite part, then it is finite. -/
theorem finite_of_no_finiteBipartitePart_embedding {n : Nat} (S : Set V)
    (hno : IsEmpty (FiniteBipartitePart.{u} n ↪ S)) :
    Set.Finite S := by
  classical
  by_contra hfinite
  let : Infinite S := Set.infinite_coe_iff.mpr hfinite
  let finToNat : FiniteBipartitePart.{u} n ↪ Nat :=
    (Equiv.ulift.{u, 0}.toEmbedding).trans Fin.valEmbedding
  let right : FiniteBipartitePart.{u} n ↪ S :=
    finToNat.trans (Infinite.natEmbedding S)
  exact hno.false right

/-- The finite set above has cardinality strictly smaller than `n`. -/
theorem toFinset_card_lt_of_no_finiteBipartitePart_embedding {n : Nat}
    (S : Set V) (hno : IsEmpty (FiniteBipartitePart.{u} n ↪ S)) :
    (finite_of_no_finiteBipartitePart_embedding S hno).toFinset.card < n := by
  classical
  let hS : Set.Finite S := finite_of_no_finiteBipartitePart_embedding S hno
  by_contra hlt
  have hle : n ≤ hS.toFinset.card := Nat.le_of_not_gt hlt
  let finIncl : Fin n ↪ Fin hS.toFinset.card :=
    { toFun := fun i ↦ ⟨i, i.isLt.trans_le hle⟩
      inj' := fun _ _ h ↦
        Fin.ext (congrArg (fun z : Fin hS.toFinset.card ↦ z.val) h) }
  let cardEquiv : Fin hS.toFinset.card ≃ hS.toFinset :=
    (finCongr (Fintype.card_coe hS.toFinset).symm).trans
      (Fintype.equivFin hS.toFinset).symm
  let finsetToSet : hS.toFinset ↪ S :=
    { toFun := fun x ↦
        ⟨x, by simpa only [Set.Finite.mem_toFinset] using x.property⟩
      inj' := by
        intro x y h
        apply Subtype.ext
        exact congrArg (fun z : S ↦ z.val) h }
  let right : FiniteBipartitePart.{u} n ↪ S :=
    (Equiv.ulift.{u, 0}.toEmbedding).trans
      (finIncl.trans (cardEquiv.toEmbedding.trans finsetToSet))
  exact hno.false right

/-- The finite common-neighbour closure of an `n`-set in a `K_{n,n}`-free
graph. -/
noncomputable def commonNeighborClosure {n : Nat}
    (hfree : IsEmpty (_root_.SimpleGraph.Copy (completeBipartiteNN.{u} n) G)) :
    {s : Finset V // s.card = n} → Finset V :=
  fun s ↦
    (commonNeighborSet_finite_of_no_completeBipartiteNNCopy G hfree
      (finiteBipartitePartEmbeddingFinset s.1 s.2)).toFinset

/-- Membership in the common-neighbour closure is exactly adjacency to every
element of its input finite set. -/
theorem mem_commonNeighborClosure_iff {n : Nat}
    (hfree : IsEmpty (_root_.SimpleGraph.Copy (completeBipartiteNN.{u} n) G))
    (s : {s : Finset V // s.card = n}) (v : V) :
    v ∈ commonNeighborClosure G hfree s ↔ ∀ x ∈ s.1, G.Adj x v := by
  classical
  constructor
  · intro hv x hx
    have hv' : v ∈ commonNeighborSet G
        (finiteBipartitePartEmbeddingFinset s.1 s.2) := by
      simpa only [commonNeighborClosure, Set.Finite.mem_toFinset] using hv
    let i : FiniteBipartitePart.{u} n :=
      (finiteBipartitePartEquivFinset s.1 s.2).symm ⟨x, hx⟩
    have hi : finiteBipartitePartEmbeddingFinset s.1 s.2 i = x := by
      change ((finiteBipartitePartEquivFinset s.1 s.2 i : s.1) : V) = x
      exact congrArg Subtype.val
        ((finiteBipartitePartEquivFinset s.1 s.2).apply_symm_apply ⟨x, hx⟩)
    rw [← hi]
    exact hv' i
  · intro hv
    simp only [commonNeighborClosure, Set.Finite.mem_toFinset, commonNeighborSet,
      Set.mem_ofPred_eq]
    intro i
    exact hv _ (finiteBipartitePartEmbeddingFinset_mem s.1 s.2 i)

/-- A common-neighbour-closed layering prohibits an injected `n`-element
family of backward neighbours at any vertex. -/
theorem no_embedding_backNeighbors_of_commonNeighborLayering
    {n : Nat} {I : Type u} [LinearOrder I]
    (hfree : IsEmpty (_root_.SimpleGraph.Copy (completeBipartiteNN.{u} n) G))
    (L : FiniteClosureLayering n (commonNeighborClosure G hfree) I) (v : V) :
    IsEmpty (FiniteBipartitePart.{u} n ↪
      {x : V | G.Adj v x ∧ L.rank x < L.rank v}) := by
  classical
  refine ⟨?_⟩
  intro e
  let eV : FiniteBipartitePart.{u} n ↪ V :=
    e.trans (Function.Embedding.subtype _)
  let s : Finset V := Finset.univ.image eV
  have hs : s.card = n := by
    dsimp [s]
    rw [Finset.card_image_iff.mpr ?_]
    · simp
    · intro a _ b _ hab
      exact eV.injective hab
  have hsmaller : ∀ x ∈ s, L.rank x < L.rank v := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, -, hix⟩
    subst x
    change L.rank (e i).val < L.rank v
    exact (e i).property.2
  have hv : v ∈ commonNeighborClosure G hfree ⟨s, hs⟩ := by
    apply (mem_commonNeighborClosure_iff G hfree ⟨s, hs⟩ v).2
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, -, hix⟩
    subst x
    change G.Adj (e i).val v
    exact (e i).property.1.symm
  exact lt_irrefl _ (L.earlier_closed v s hs hsmaller v hv)

/-- Every backward-neighbour set of a common-neighbour-closed layering is
finite. -/
theorem finite_backNeighbors_of_commonNeighborLayering
    {n : Nat} {I : Type u} [LinearOrder I]
    (hfree : IsEmpty (_root_.SimpleGraph.Copy (completeBipartiteNN.{u} n) G))
    (L : FiniteClosureLayering n (commonNeighborClosure G hfree) I) (v : V) :
    Set.Finite {x : V | G.Adj v x ∧ L.rank x < L.rank v} :=
  finite_of_no_finiteBipartitePart_embedding _
    (no_embedding_backNeighbors_of_commonNeighborLayering G hfree L v)

/-- Quantitatively, every backward-neighbour set has cardinality below `n`. -/
theorem backNeighbors_toFinset_card_lt_of_commonNeighborLayering
    {n : Nat} {I : Type u} [LinearOrder I]
    (hfree : IsEmpty (_root_.SimpleGraph.Copy (completeBipartiteNN.{u} n) G))
    (L : FiniteClosureLayering n (commonNeighborClosure G hfree) I) (v : V) :
    (finite_backNeighbors_of_commonNeighborLayering G hfree L v).toFinset.card < n :=
  toFinset_card_lt_of_no_finiteBipartitePart_embedding _
    (no_embedding_backNeighbors_of_commonNeighborLayering G hfree L v)

/-- A finite common-neighbour closure layering turns `K_{n,n}`-freeness into
countable colourability as soon as every rank fibre is countably colourable. -/
theorem countablyColorable_of_commonNeighborLayering
    {n : Nat} {I : Type u} [LinearOrder I]
    (hfree : IsEmpty (_root_.SimpleGraph.Copy (completeBipartiteNN.{u} n) G))
    (L : FiniteClosureLayering n (commonNeighborClosure G hfree) I)
    (hfiber : ∀ i : I,
      CountablyColorable (G.induce {x : V | L.rank x = i})) :
    CountablyColorable G := by
  refine countablyColorable_of_finite_back_neighbors G L.rank (n - 1) ?_ ?_ hfiber
  · intro v
    exact finite_backNeighbors_of_commonNeighborLayering G hfree L v
  · intro v
    exact Nat.le_pred_of_lt
      (backNeighbors_toFinset_card_lt_of_commonNeighborLayering G hfree L v)

end SimpleGraph

/-! ### Upstream module `Erdos593/Graph/MinimalBadCore.lean` -/

/-!
# Minimal bad cores for the complete-bipartite graph lemma

This module packages the cardinal-minimal-counterexample reduction and closes
it using the singular-cardinal-safe finite-closure layering construction.
-/

namespace SimpleGraph

variable {V : Type u}

/-- `KNNBadCard n κ` says that some graph of vertex cardinality `κ` is not
countably colourable and contains no (non-induced) copy of `K_{n,n}`.  The
witness carrier stays in the fixed universe, so cardinal minimisation below is
universe-local. -/
def KNNBadCard (n : Nat) (kappa : Cardinal.{u}) : Prop :=
  Exists fun (W : Type u) => Exists fun (H : _root_.SimpleGraph W) =>
    Cardinal.mk W = kappa ∧
      ¬ CountablyColorable H ∧
        IsEmpty (_root_.SimpleGraph.Copy (completeBipartiteNN.{u} n) H)

/-- Select the least vertex cardinality of a `K_{n,n}`-free graph that is not
countably colourable.  This is cardinal minimisation, not minimisation under
induced-subgraph inclusion. -/
theorem exists_minimalKNNBadCard {n : Nat}
    (h : Exists fun kappa : Cardinal.{u} => KNNBadCard n kappa) :
    Exists fun kappa : Cardinal.{u} =>
      KNNBadCard n kappa ∧
        ((kappa' : Cardinal.{u}) -> kappa' < kappa -> ¬ KNNBadCard n kappa') := by
  rcases h with ⟨kappa0, hkappa0⟩
  let B : Set Cardinal.{u} := fun kappa => KNNBadCard n kappa
  have hB : B.Nonempty := ⟨kappa0, hkappa0⟩
  let kappa := Cardinal.lt_wf.min B hB
  refine ⟨kappa, Cardinal.lt_wf.min_mem B hB, ?_⟩
  intro kappa' hkappa' hbad
  exact (Cardinal.lt_wf.not_lt_min B hbad) hkappa'

/-- `K_{n,n}`-freeness is inherited by induced subgraphs. -/
theorem kNNFree_induce {n : Nat} (G : _root_.SimpleGraph V)
    (hfree : IsEmpty (_root_.SimpleGraph.Copy (completeBipartiteNN.{u} n) G))
    (s : Set V) :
    IsEmpty (_root_.SimpleGraph.Copy (completeBipartiteNN.{u} n) (G.induce s)) := by
  constructor
  intro f
  exact (isEmpty_iff.mp hfree) ((_root_.SimpleGraph.Copy.induce G s).comp f)

/-- Every induced subgraph on a strictly smaller carrier is countably
colourable.  This is the precise local consequence extracted from a
cardinal-minimal bad counterexample. -/
def LocallyCountablyColorableBelow (G : _root_.SimpleGraph V) : Prop :=
  (s : Set V) -> Cardinal.mk s < Cardinal.mk V -> CountablyColorable (G.induce s)

/-- Cardinal minimality of a bad graph makes every strictly smaller induced
subgraph countably colourable. -/
theorem locallyCountablyColorableBelow_of_minimalBad
    {n : Nat} {kappa : Cardinal.{u}} (G : _root_.SimpleGraph V)
    (hcard : Cardinal.mk V = kappa)
    (hfree : IsEmpty (_root_.SimpleGraph.Copy (completeBipartiteNN.{u} n) G))
    (hmin : (kappa' : Cardinal.{u}) -> kappa' < kappa -> ¬ KNNBadCard n kappa') :
    LocallyCountablyColorableBelow G := by
  classical
  intro s hs
  by_contra hscolor
  apply hmin (Cardinal.mk s) (by simpa [hcard] using hs)
  exact ⟨s, G.induce s, rfl, hscolor, kNNFree_induce G hfree s⟩

/-- A graph on a countable carrier has a proper colouring by natural numbers. -/
theorem countablyColorable_of_countable (G : _root_.SimpleGraph V) [Countable V] :
    CountablyColorable G := by
  let : Encodable V := Encodable.ofCountable V
  apply Nonempty.intro
  apply _root_.SimpleGraph.Coloring.mk Encodable.encode
  intro x y hxy heq
  exact G.ne_of_adj hxy (Encodable.encode_injective heq)

/-- A non-countably-colourable graph has an uncountable vertex carrier. -/
theorem aleph0_lt_mk_of_not_countablyColorable
    (G : _root_.SimpleGraph V) (hG : ¬ CountablyColorable G) :
    Cardinal.aleph0 < Cardinal.mk V := by
  apply lt_of_not_ge
  intro hle
  have hcount : Countable V := Cardinal.mk_le_aleph0_iff.mp hle
  exact hG (countablyColorable_of_countable G)

/-- A finite common-neighbour closure layering becomes a global countable
colouring as soon as its individual rank fibres are strictly smaller than the
ambient carrier and hence locally countably colourable. -/
theorem countablyColorable_of_commonNeighborLayering_of_localSmall
    (G : _root_.SimpleGraph V) {n : Nat} {I : Type u} [LinearOrder I]
    (hfree : IsEmpty (_root_.SimpleGraph.Copy (completeBipartiteNN.{u} n) G))
    (L : FiniteClosureLayering n (commonNeighborClosure G hfree) I)
    (hsmall : LocallyCountablyColorableBelow G) :
    CountablyColorable G := by
  apply countablyColorable_of_commonNeighborLayering G hfree L
  intro i
  exact hsmall {x : V | L.rank x = i} (L.fiber_lt i)

/-- A cardinal-minimal non-countably-colourable `K_{n,n}`-free graph admits
no finite common-neighbour closure layering with small rank fibres.  Thus the
remaining positive-atom task is exactly the singular-cardinal-safe
construction of such a layering. -/
theorem false_of_commonNeighborLayering_of_minimalBad
    {n : Nat} {kappa : Cardinal.{u}} (G : _root_.SimpleGraph V)
    (hcard : Cardinal.mk V = kappa)
    (hfree : IsEmpty (_root_.SimpleGraph.Copy (completeBipartiteNN.{u} n) G))
    (hbad : ¬ CountablyColorable G)
    (hmin : (kappa' : Cardinal.{u}) -> kappa' < kappa -> ¬ KNNBadCard n kappa')
    {I : Type u} [LinearOrder I]
    (L : FiniteClosureLayering n (commonNeighborClosure G hfree) I) : False := by
  apply hbad
  apply countablyColorable_of_commonNeighborLayering_of_localSmall G hfree L
  exact locallyCountablyColorableBelow_of_minimalBad G hcard hfree hmin

/-- Every `K_{n,n}`-free graph is countably colourable when `n` is positive.

The proof minimizes a hypothetical bad cardinal, builds the finite common
neighbour closure layering at that cardinal without a regularity assumption,
and colours each strictly smaller rank fibre by cardinal minimality. -/
theorem countablyColorable_of_no_completeBipartiteNNCopy
    {n : Nat} (G : _root_.SimpleGraph V) (hn : 0 < n)
    (hfree : IsEmpty (_root_.SimpleGraph.Copy (completeBipartiteNN.{u} n) G)) :
    CountablyColorable G := by
  classical
  by_contra hbad
  obtain ⟨κ, hκbad, hmin⟩ :=
    exists_minimalKNNBadCard (n := n)
      ⟨Cardinal.mk V, ⟨V, G, rfl, hbad, hfree⟩⟩
  rcases hκbad with ⟨W, H, hcard, hHbad, hHfree⟩
  let L : FiniteClosureLayering n (commonNeighborClosure H hHfree)
      (Cardinal.mk W).ord.ToType :=
    (FiniteClosureLayeringConstruction.exists_finiteClosureLayering_of_uncountable
      (commonNeighborClosure H hHfree)
      (aleph0_lt_mk_of_not_countablyColorable H hHbad) hn).some
  exact false_of_commonNeighborLayering_of_minimalBad H hcard hHfree hHbad hmin L

end SimpleGraph

/-! ### Upstream module `Erdos593/TripleSystem/HighPairSelection.lean` -/

namespace TripleSystem

/-- The same finite Hall-selection principle indexed by an arbitrary finite
type. This form is convenient for the cells of a bipartite matrix, whose
natural index type is `Fin n × Fin n`. -/
theorem exists_injective_choice_of_fintype_card_add_le
    {ι : Type v} {W : Type u} [Fintype ι] [DecidableEq W] {T : Nat}
    (C : Finset W) (reservoir : ι → Fin T ↪ W)
    (hcap : C.card + Fintype.card ι ≤ T) :
    ∃ choose : ι → Fin T,
      Function.Injective (fun i => reservoir i (choose i)) ∧
      ∀ i, reservoir i (choose i) ∉ C := by
  classical
  let A : ι → Finset W := fun i => Finset.univ.map (reservoir i) \ C
  have hlarge : ∀ i : ι, Fintype.card ι ≤ (A i).card := by
    intro i
    have hsub : T - C.card ≤ (A i).card := by
      simpa [A, Finset.card_map] using
        (Finset.le_card_sdiff C (Finset.univ.map (reservoir i)))
    exact (Nat.le_sub_of_add_le' hcap).trans hsub
  have hhall : ∀ s : Finset ι, s.card ≤ (s.biUnion A).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · obtain ⟨i, hi⟩ := hs
      calc
        s.card ≤ Fintype.card ι := Finset.card_le_univ s
        _ ≤ (A i).card := hlarge i
        _ ≤ (s.biUnion A).card := Finset.card_le_card (by
          intro x hx
          exact Finset.mem_biUnion.mpr ⟨i, hi, hx⟩)
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective A).mp hhall
  choose choose hchoose using fun i =>
    (Finset.mem_map.mp (Finset.mem_sdiff.mp (hf_mem i)).1)
  refine ⟨choose, ?_, ?_⟩
  · intro i j hij
    apply hf_inj
    calc
      f i = reservoir i (choose i) := (hchoose i).2.symm
      _ = reservoir j (choose j) := hij
      _ = f j := (hchoose j).2
  · intro i
    rw [(hchoose i).2]
    exact (Finset.mem_sdiff.mp (hf_mem i)).2

end TripleSystem

/-! ### Upstream module `Erdos593/TripleSystem/HighPairMatrix.lean` -/

/-!
# Matrix assembly from high-codegree pairs

This module turns independently witnessed large pair-codegrees on a complete
left/right grid into the locally bounded matrix required by the finite
rainbow extraction. Hall selection makes all third vertices globally
distinct, which is stronger than the local multiplicity bound needed below.
-/

namespace TripleSystem

/-- A globally injective matrix of colors is locally `2`-bounded. -/
theorem locallyBounded_two_of_injective
    {W : Type u} {q : Nat} (apex : Fin q → Fin q → W)
    (hinj : Function.Injective
      (fun ij : Fin q × Fin q => apex ij.1 ij.2)) :
    RainbowBipartite.LocallyBounded 2 apex := by
  constructor
  · intro x a
    apply Nat.lt_succ_iff.mpr
    apply Finite.card_le_one_iff_subsingleton.mpr
    constructor
    intro y z
    apply Subtype.ext
    have hp : (x, y.1) = (x, z.1) := hinj (by
      change apex x y.1 = apex x z.1
      exact y.2.trans z.2.symm)
    exact congrArg Prod.snd hp
  · intro y a
    apply Nat.lt_succ_iff.mpr
    apply Finite.card_le_one_iff_subsingleton.mpr
    constructor
    intro x z
    apply Subtype.ext
    have hp : (x.1, y) = (z.1, y) := hinj (by
      change apex x.1 y = apex z.1 y
      exact x.2.trans z.2.symm)
    exact congrArg Prod.fst hp

/-- The quadratic Hall threshold can select the apex of every grid cell
globally injectively.  This strengthens the local `2`-boundedness supplied by
`exists_witnessedBipartiteMatrix_of_quadratic_highPair`, and is useful when a
single high-pair grid is itself intended to be a rainbow submatrix. -/
theorem exists_injectiveWitnessedBipartiteMatrix_of_quadratic_highPair
    {W : Type u} {D : Type v} [DecidableEq W]
    {H : TripleSystem W D} {n : Nat}
    (left right : Fin n ↪ W)
    (hhigh : ∀ i j,
      HighPair H (2 * n + n * n) (left i) (right j)) :
    ∃ M : WitnessedBipartiteMatrix H n 2,
      M.left = left ∧ M.right = right ∧
        Function.Injective (fun ij : Fin n × Fin n => M.apex ij.1 ij.2) := by
  classical
  let core : Finset W := Finset.univ.map left ∪ Finset.univ.map right
  have hcap : core.card + Fintype.card (Fin n × Fin n) ≤ 2 * n + n * n := by
    have hcore : core.card ≤ 2 * n := by
      calc
        core.card ≤ (Finset.univ.map left).card + (Finset.univ.map right).card :=
          Finset.card_union_le _ _
        _ = 2 * n := by simp [two_mul]
    simpa using Nat.add_le_add_right hcore (n * n)
  let completion : ∀ ij : Fin n × Fin n,
      PairCodegreeWitness H (left ij.1) (right ij.2) (2 * n + n * n) :=
    fun ij => Classical.choice (hhigh ij.1 ij.2).2
  obtain ⟨choose, hchoose_inj, hchoose_avoid⟩ :=
    exists_injective_choice_of_fintype_card_add_le
      (ι := Fin n × Fin n) (W := W) core
      (fun ij => (completion ij).third) hcap
  let apex : Fin n → Fin n → W :=
    fun i j => (completion (i, j)).third (choose (i, j))
  have hapex_inj : Function.Injective
      (fun ij : Fin n × Fin n => apex ij.1 ij.2) := by
    intro ij kl h
    apply hchoose_inj
    simpa [apex] using h
  have hapex_avoid : ∀ i j, apex i j ∉ core := by
    intro i j
    simpa [apex] using hchoose_avoid (i, j)
  refine ⟨{
    left := left
    right := right
    apex := apex
    edge := fun i j => (completion (i, j)).edge (choose (i, j))
    core_disjoint := fun i j => (hhigh i j).1
    apex_ne_left := fun i j k h =>
      hapex_avoid i j (h.symm ▸ Finset.mem_union_left _
        (Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩))
    apex_ne_right := fun i j k h =>
      hapex_avoid i j (h.symm ▸ Finset.mem_union_right _
        (Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩))
    edgeSet_eq := fun i j => by
      simpa [apex] using (completion (i, j)).edgeSet_eq (choose (i, j))
    locallyBounded := locallyBounded_two_of_injective apex hapex_inj
  }, rfl, rfl, hapex_inj⟩

end TripleSystem

/-! ### Upstream module `Erdos593/TripleSystem/HighPairAtomBridge.lean` -/

/-!
# The high-pair graph / positive-atom bridge

A complete bipartite copy in the high-pair graph is a finite grid of
large-codegree pairs.  At the quadratic Hall threshold, the third vertices of
that grid can be selected globally injectively, so the grid directly embeds
the corresponding private-vertex-expansion atom.  Consequently, a host
avoiding that atom has a countably colorable high-pair graph.
-/

namespace TripleSystem

open _root_.SimpleGraph

/-- A non-induced `K_{n,n}` copy in a high-pair graph supplies its two
injected sides as a complete grid of high pairs. -/
theorem highPairGrid_of_completeBipartiteNNCopy
    {W : Type u} {D : Type v} {H : TripleSystem W D} {n t : Nat}
    (f : Copy (completeBipartiteNN.{u} n) (highPairGraph H t)) :
    ∃ left right : Fin n ↪ W,
      (∀ i j, left i ≠ right j) ∧
        ∀ i j, HighPair H t (left i) (right j) := by
  let left : Fin n ↪ W :=
    { toFun := fun i => f (Sum.inl (ULift.up i))
      inj' := by
        intro i j hij
        have h := f.injective hij
        simpa using h }
  let right : Fin n ↪ W :=
    { toFun := fun j => f (Sum.inr (ULift.up j))
      inj' := by
        intro i j hij
        have h := f.injective hij
        simpa using h }
  refine ⟨left, right, ?_, ?_⟩
  · intro i j h
    have hsrc : (completeBipartiteNN.{u} n).Adj
        (Sum.inl (ULift.up i)) (Sum.inr (ULift.up j)) := by
      simp [completeBipartiteNN]
    have htgt : (highPairGraph H t).Adj (left i) (right j) := by
      exact f.toHom.map_adj hsrc
    exact (highPairGraph_adj H t (left i) (right j)).mp htgt |>.1 h
  · intro i j
    have hsrc : (completeBipartiteNN.{u} n).Adj
        (Sum.inl (ULift.up i)) (Sum.inr (ULift.up j)) := by
      simp [completeBipartiteNN]
    have htgt : (highPairGraph H t).Adj (left i) (right j) := by
      exact f.toHom.map_adj hsrc
    exact (highPairGraph_adj H t (left i) (right j)).mp htgt

/-- One complete quadratic high-pair grid has a globally rainbow apex map,
and therefore embeds the matching positive balanced expansion atom. -/
theorem nonempty_completeBipartiteExpansionEmbedding_of_quadratic_highPair
    {W : Type u} {D : Type v} [DecidableEq W]
    {H : TripleSystem W D} {n : Nat}
    (left right : Fin n ↪ W)
    (hhigh : ∀ i j,
      HighPair H (2 * n + n * n) (left i) (right j)) :
    Nonempty ((completeBipartiteExpansionAtom.{u} n).Embedding H) := by
  obtain ⟨M, _, _, hapex_inj⟩ :=
    exists_injectiveWitnessedBipartiteMatrix_of_quadratic_highPair
      left right hhigh
  let row : Fin n ↪ Fin n := Function.Embedding.refl _
  let column : Fin n ↪ Fin n := Function.Embedding.refl _
  have hrainbow : RainbowBipartite.IsRainbow M.apex row column := by
    intro ij kl h
    apply hapex_inj
    simpa [row, column] using h
  exact ⟨M.rainbowEmbedding row column hrainbow⟩

/-- Avoiding the positive `K_{n,n}` expansion rules out a non-induced
`K_{n,n}` copy in the high-pair graph at the quadratic Hall threshold. -/
theorem isEmpty_completeBipartiteNNCopy_highPairGraph_of_atomFree
    {W : Type u} {D : Type u} [DecidableEq W]
    {H : TripleSystem W D} {n : Nat}
    (hatomFree : ¬ (completeBipartiteExpansionAtom.{u} n).Appears H) :
    IsEmpty (Copy (completeBipartiteNN.{u} n)
      (highPairGraph H (2 * n + n * n))) := by
  refine ⟨?_⟩
  intro f
  obtain ⟨left, right, _, hhigh⟩ :=
    highPairGrid_of_completeBipartiteNNCopy f
  exact hatomFree ⟨
    (nonempty_completeBipartiteExpansionEmbedding_of_quadratic_highPair
      left right hhigh).some⟩

/-- In an atom-free host, the corresponding quadratic high-pair graph is
countably colorable.  This combines the finite Hall bridge above with the
singular-cardinal-safe graph coloring theorem. -/
theorem countablyColorable_highPairGraph_of_atomFree
    {W : Type u} {D : Type u} [DecidableEq W]
    {H : TripleSystem W D} {n : Nat} (hn : 0 < n)
    (hatomFree : ¬ (completeBipartiteExpansionAtom.{u} n).Appears H) :
    Erdos593.SimpleGraph.CountablyColorable
      (highPairGraph H (2 * n + n * n)) :=
  Erdos593.SimpleGraph.countablyColorable_of_no_completeBipartiteNNCopy
    (highPairGraph H (2 * n + n * n)) hn
    (isEmpty_completeBipartiteNNCopy_highPairGraph_of_atomFree hatomFree)

end TripleSystem

/-! ### Upstream module `Erdos593/TripleSystem/PredicateColoring.lean` -/

/-!
# Predicate-local colourings of triple systems

This module separates colouring a selected family of host edges from colouring
the whole triple system.  The selected family is represented by a predicate on
edge indices, so it remains compatible with the project's edge-indexed model
and does not require constructing a restricted triple system first.

The graph bridge records the elementary but frequently used observation that a
proper colouring of a graph colours every hyperedge which contains an edge of
that graph.
-/

namespace TripleSystem

variable {W : Type u} {D : Type v} (H : TripleSystem W D)

/-- A colouring is proper on the edge indices satisfying `P` when each such
hyperedge contains two vertices of different colours. -/
def IsProperColoringOn {C : Type w} (P : D → Prop) (c : W → C) : Prop :=
  ∀ e : D, P e → ∃ x : W, H.Inc x e ∧ ∃ y : W, H.Inc y e ∧ c x ≠ c y

/-- A selected family of edges is countably colourable when it has a proper
colouring by natural numbers. -/
def CountablyColorableOn (P : D → Prop) : Prop :=
  ∃ c : W → ℕ, H.IsProperColoringOn P c

/-- An indexed hyperedge contains an edge of `G`. -/
def EdgeContainsGraphEdge (G : _root_.SimpleGraph W) : D → Prop := fun e =>
  ∃ x y : W, H.Inc x e ∧ H.Inc y e ∧ G.Adj x y

/-- Two countably colourable edge families have countably colourable union.
The natural-number pairing is injective in each coordinate. -/
theorem CountablyColorableOn.union {P Q : D → Prop}
    (hP : H.CountablyColorableOn P) (hQ : H.CountablyColorableOn Q) :
    H.CountablyColorableOn (fun e => P e ∨ Q e) := by
  rcases hP with ⟨cP, hcP⟩
  rcases hQ with ⟨cQ, hcQ⟩
  refine ⟨fun z => Nat.pair (cP z) (cQ z), ?_⟩
  intro e he
  rcases he with he | he
  · rcases hcP e he with ⟨a, hae, b, hbe, hab⟩
    refine ⟨a, hae, b, hbe, ?_⟩
    intro hEq
    exact hab (Nat.pair_eq_pair.mp hEq).1
  · rcases hcQ e he with ⟨a, hae, b, hbe, hab⟩
    refine ⟨a, hae, b, hbe, ?_⟩
    intro hEq
    exact hab (Nat.pair_eq_pair.mp hEq).2

/-- A proper graph colouring is proper on every host edge containing an edge
of that graph. -/
theorem isProperColoringOn_edgeContainsGraphEdge
    {G : _root_.SimpleGraph W} {C : Type w} (c : G.Coloring C) :
    H.IsProperColoringOn (H.EdgeContainsGraphEdge G) (fun z => c z) := by
  intro e he
  rcases he with ⟨a, b, hae, hbe, hab⟩
  exact ⟨a, hae, b, hbe, c.valid hab⟩

/-- A countable graph colouring colours the hyperedges containing graph
edges.  Instantiate this with `highPairGraph H t` for the high-pair part of a
host. -/
theorem countablyColorableOn_edgeContainsGraphEdge
    {G : _root_.SimpleGraph W} (hG : Erdos593.SimpleGraph.CountablyColorable G) :
    H.CountablyColorableOn (H.EdgeContainsGraphEdge G) := by
  rcases hG with ⟨c⟩
  exact ⟨fun z => c z, H.isProperColoringOn_edgeContainsGraphEdge c⟩

end TripleSystem

/-! ### Upstream module `Erdos593/TripleSystem/HighPairEdgeColoring.lean` -/

/-!
# The high-pair / low-pair edge partition

For a fixed codegree threshold, this module partitions the indexed edges of a
triple-system host according to whether they contain a high pair.  The
high-pair part is exactly the family induced by the high-pair graph, so any
countable colouring of that graph immediately gives a proper colouring of the
selected hyperedges.  The complementary low-pair family is kept as a
predicate on the original edge indices; this avoids changing the host vertex
type before the closure argument is applied.
-/

namespace TripleSystem

variable {W : Type u} {D : Type v} (H : TripleSystem W D)

/-- The indexed host edges which contain an edge of the threshold-`t`
high-pair graph. -/
def highPairEdge (t : Nat) : D → Prop :=
  H.EdgeContainsGraphEdge (highPairGraph H t)

/-- The complementary indexed host edges: those containing no threshold-`t`
high pair. -/
def lowPairEdge (t : Nat) : D → Prop := fun e => ¬ H.highPairEdge t e

/-- An explicitly exhibited high pair inside an indexed edge puts that edge
in the high-pair family. -/
theorem highPairEdge_of_incident_highPair {t : Nat} {e : D} {x y : W}
    (hxe : H.Inc x e) (hye : H.Inc y e) (hxy : HighPair H t x y) :
    H.highPairEdge t e :=
  ⟨x, y, hxe, hye, hxy⟩

/-- A low-pair edge has no high pair among any two of its incident vertices. -/
theorem not_highPair_of_lowPairEdge {t : Nat} {e : D} {x y : W}
    (he : H.lowPairEdge t e) (hxe : H.Inc x e) (hye : H.Inc y e) :
    ¬ HighPair H t x y := by
  intro hxy
  exact he (H.highPairEdge_of_incident_highPair hxe hye hxy)

/-- The high-pair and low-pair predicates form an exhaustive partition of
the original host edge indices. -/
theorem highPairEdge_or_lowPairEdge (t : Nat) (e : D) :
    H.highPairEdge t e ∨ H.lowPairEdge t e := by
  exact Classical.em _

/-- A countable colouring of the high-pair graph colours the high-pair part
of the host edge partition. -/
theorem countablyColorableOn_highPairEdge {t : Nat}
    (hG : Erdos593.SimpleGraph.CountablyColorable (highPairGraph H t)) :
    H.CountablyColorableOn (H.highPairEdge t) := by
  simpa only [highPairEdge] using
    H.countablyColorableOn_edgeContainsGraphEdge hG

end TripleSystem

/-! ### Upstream module `Erdos593/Graph/RainbowPositiveSize.lean` -/

/-!
# Positive-size rainbow bipartite submatrices

This small wrapper records that the finite host size supplied by the rainbow
bipartite submatrix lemma is nonzero whenever the requested submatrix has
positive size.  The proof deliberately uses only the public extraction
property, rather than the particular construction of the host size.
-/

namespace RainbowBipartite

/-- For positive `n` and `t`, the rainbow bipartite submatrix lemma can be
instantiated with a positive finite host size. -/
theorem exists_pos_rainbow_bipartite_submatrix (n t : Nat) (hn : 0 < n) (ht : 0 < t) :
    ∃ q : Nat, 0 < q ∧
      ∀ (Gamma : Type u) (color : Fin q → Fin q → Gamma),
        LocallyBounded t color →
          ∃ (left : Fin n ↪ Fin q) (right : Fin n ↪ Fin q),
            IsRainbow color left right := by
  obtain ⟨q, hextract⟩ := exists_rainbow_bipartite_submatrix n t hn ht
  refine ⟨q, ?_, hextract⟩
  by_contra hq
  have hqzero : q = 0 := Nat.eq_zero_of_not_pos hq
  subst q
  let color : Fin 0 → Fin 0 → PUnit := fun x _ => Fin.elim0 x
  have hlocal : LocallyBounded t color := by
    constructor <;> intro x <;> exact Fin.elim0 x
  obtain ⟨left, _, _⟩ := hextract PUnit color hlocal
  exact Fin.elim0 (left ⟨0, hn⟩)

end RainbowBipartite
/-! ### Upstream module `Erdos593/TripleSystem/RainbowLocalBound.lean` -/

/-!
# Local rainbow bounds from low codegree

This module packages the finite argument used in the low-codegree crossing
graph branch.  If a color occurs at least `t` times in one row or column of a
witnessed bipartite grid, the corresponding base/apex pair has `t` distinct
third-vertex completions and is therefore a high pair.
-/

namespace TripleSystem

/-- A bipartite array of third-vertex witnesses is locally `t`-bounded when
no base/apex pair occurring in a row or column is high at threshold `t`.

The strict inequality in `RainbowBipartite.LocallyBounded t` matches the
usual statement that each color occurs at most `t - 1` times at a fixed
vertex. -/
theorem locallyBounded_of_not_highPair_on_cells
    {W : Type u} {D : Type v} {H : TripleSystem W D}
    {q t : Nat} (ht : 0 < t)
    (left right : Fin q ↪ W) (apex : Fin q → Fin q → W)
    (cell : ∀ i j, ThirdVertexWitness H (left i) (right j) (apex i j))
    (hleft : ∀ i j, ¬ HighPair H t (left i) (apex i j))
    (hright : ∀ i j, ¬ HighPair H t (right j) (apex i j)) :
    RainbowBipartite.LocallyBounded t apex := by
  classical
  constructor
  · intro i a
    by_contra hlt
    have hle : t ≤ Nat.card {j : Fin q // apex i j = a} :=
      Nat.le_of_not_gt hlt
    let S := {j : Fin q // apex i j = a}
    let : Fintype S := Fintype.ofFinite S
    have hle' : Fintype.card (Fin t) ≤ Fintype.card S := by
      simpa [S, Nat.card_eq_fintype_card] using hle
    obtain ⟨select⟩ := Function.Embedding.nonempty_of_card_le hle'
    let third : Fin t ↪ W :=
      select.trans ((Function.Embedding.subtype _).trans right)
    have hcell : ∀ k, ThirdVertexWitness H (left i) a (third k) := by
      intro k
      change ThirdVertexWitness H (left i) a (right (select k).1)
      simpa [(select k).property] using (cell i (select k).1).rotate
    let p : PairCodegreeWitness H (left i) a t :=
      PairCodegreeWitness.ofThirdVertexWitnesses third hcell
    let k0 : Fin t := ⟨0, ht⟩
    have hhigh : HighPair H t (left i) a := highPair_of_witness p ht
    exact hleft i (select k0).1 (by
      simpa [(select k0).property] using hhigh)
  · intro j a
    by_contra hlt
    have hle : t ≤ Nat.card {i : Fin q // apex i j = a} :=
      Nat.le_of_not_gt hlt
    let S := {i : Fin q // apex i j = a}
    let : Fintype S := Fintype.ofFinite S
    have hle' : Fintype.card (Fin t) ≤ Fintype.card S := by
      simpa [S, Nat.card_eq_fintype_card] using hle
    obtain ⟨select⟩ := Function.Embedding.nonempty_of_card_le hle'
    let third : Fin t ↪ W :=
      select.trans ((Function.Embedding.subtype _).trans left)
    have hcell : ∀ k, ThirdVertexWitness H (right j) a (third k) := by
      intro k
      change ThirdVertexWitness H (right j) a (left (select k).1)
      simpa [(select k).property] using (cell (select k).1 j).swap.rotate
    let p : PairCodegreeWitness H (right j) a t :=
      PairCodegreeWitness.ofThirdVertexWitnesses third hcell
    let k0 : Fin t := ⟨0, ht⟩
    have hhigh : HighPair H t (right j) a := highPair_of_witness p ht
    exact hright (select k0).1 j (by
      simpa [(select k0).property] using hhigh)

end TripleSystem

/-! ### Upstream module `Erdos593/TripleSystem/LowCrossingAtomBridge.lean` -/

/-!
# The low-codegree crossing graph / positive-atom bridge

For a rank map on the vertices, the low crossing graph joins two vertices on
the same rank when they have a common lower-ranked completion whose host edge
contains no high pair at the selected threshold.  A complete bipartite copy
in this graph gives a finite grid of low edges.  The lower-rank condition
keeps all selected completion vertices away from both core sides, while the
low-edge condition supplies the local rainbow bound.
-/

namespace TripleSystem

open _root_.SimpleGraph

/-- The same-rank, lower-completion graph for the low-pair part of a triple
system.  An adjacency records its completion witness and the fact that its
host edge contains no threshold-`t` high pair. -/
def lowCrossingGraph {W : Type u} {D : Type v} {I : Type w}
    [LinearOrder I] (H : TripleSystem W D) (rank : W → I) (t : Nat) :
    _root_.SimpleGraph W where
  Adj x y :=
    ∃ z : W, rank z < rank x ∧ rank x = rank y ∧
      ∃ p : ThirdVertexWitness H x y z, H.lowPairEdge t p.edge
  symm := ⟨by
    rintro x y ⟨z, hzx, hxy, p, hlow⟩
    refine ⟨z, ?_, hxy.symm, p.swap, hlow⟩
    simpa [hxy] using hzx⟩
  loopless := ⟨by
    intro x hx
    rcases hx with ⟨z, _, _, p, _⟩
    exact p.left_ne_right rfl⟩

@[simp]
theorem lowCrossingGraph_adj {W : Type u} {D : Type v} {I : Type w}
    [LinearOrder I] (H : TripleSystem W D) (rank : W → I) (t : Nat)
    (x y : W) :
    (lowCrossingGraph H rank t).Adj x y ↔
      ∃ z : W, rank z < rank x ∧ rank x = rank y ∧
        ∃ p : ThirdVertexWitness H x y z, H.lowPairEdge t p.edge :=
  Iff.rfl

/-- A `K_{q,q}` copy in the low crossing graph embeds the positive balanced
expansion whenever `q` has the finite rainbow-extraction property for the
threshold `t`.  The rank inequality is used only to prove that every chosen
apex is disjoint from the two core sides. -/
theorem nonempty_completeBipartiteExpansionEmbedding_of_lowCrossingCopy
    {W : Type u} {D : Type v} {I : Type w} [LinearOrder I]
    {H : TripleSystem W D} {rank : W → I} {n q t : Nat}
    (ht : 0 < t)
    (hq : ∀ (Gamma : Type u) (color : Fin q → Fin q → Gamma),
      RainbowBipartite.LocallyBounded t color →
        ∃ row column : Fin n ↪ Fin q,
          RainbowBipartite.IsRainbow color row column)
    (f : Copy (completeBipartiteNN.{u} q) (lowCrossingGraph H rank t)) :
    Nonempty ((completeBipartiteExpansionAtom.{u} n).Embedding H) := by
  classical
  obtain ⟨left, right, hcore, hadj⟩ :=
    Erdos593.SimpleGraph.exists_finEmbeddings_of_completeBipartiteNNCopy
      (lowCrossingGraph H rank t) f
  have hdata : ∀ i j : Fin q,
      ∃ z : W, rank z < rank (left i) ∧ rank (left i) = rank (right j) ∧
        ∃ p : ThirdVertexWitness H (left i) (right j) z,
          H.lowPairEdge t p.edge := by
    intro i j
    exact (lowCrossingGraph_adj H rank t (left i) (right j)).mp (hadj i j)
  let apex : Fin q → Fin q → W :=
    fun i j => Classical.choose (hdata i j)
  have hapex_lt : ∀ i j, rank (apex i j) < rank (left i) := by
    intro i j
    simpa [apex] using (Classical.choose_spec (hdata i j)).1
  have hsame : ∀ i j, rank (left i) = rank (right j) := by
    intro i j
    simpa [apex] using (Classical.choose_spec (hdata i j)).2.1
  let cell : ∀ i j, ThirdVertexWitness H (left i) (right j) (apex i j) :=
    fun i j => Classical.choose ((Classical.choose_spec (hdata i j)).2.2)
  have hlow : ∀ i j, H.lowPairEdge t (cell i j).edge := by
    intro i j
    exact Classical.choose_spec ((Classical.choose_spec (hdata i j)).2.2)
  have hleft_inc : ∀ i j, H.Inc (left i) (cell i j).edge := by
    intro i j
    change left i ∈ H.edgeSet (cell i j).edge
    rw [(cell i j).edgeSet_eq]
    simp
  have hright_inc : ∀ i j, H.Inc (right j) (cell i j).edge := by
    intro i j
    change right j ∈ H.edgeSet (cell i j).edge
    rw [(cell i j).edgeSet_eq]
    simp
  have hapex_inc : ∀ i j, H.Inc (apex i j) (cell i j).edge := by
    intro i j
    change apex i j ∈ H.edgeSet (cell i j).edge
    rw [(cell i j).edgeSet_eq]
    simp
  have hnot_high_left : ∀ i j, ¬ HighPair H t (left i) (apex i j) := by
    intro i j
    exact H.not_highPair_of_lowPairEdge (hlow i j)
      (hleft_inc i j) (hapex_inc i j)
  have hnot_high_right : ∀ i j, ¬ HighPair H t (right j) (apex i j) := by
    intro i j
    exact H.not_highPair_of_lowPairEdge (hlow i j)
      (hright_inc i j) (hapex_inc i j)
  have hapex_ne_left : ∀ i j k, apex i j ≠ left k := by
    intro i j k h
    have hrank : rank (left k) = rank (left i) :=
      (hsame k j).trans (hsame i j).symm
    have hlt := hapex_lt i j
    rw [h, hrank] at hlt
    exact (lt_irrefl _ hlt)
  have hapex_ne_right : ∀ i j k, apex i j ≠ right k := by
    intro i j k h
    have hrank : rank (right k) = rank (left i) :=
      (hsame i k).symm
    have hlt := hapex_lt i j
    rw [h, hrank] at hlt
    exact (lt_irrefl _ hlt)
  let M : WitnessedBipartiteMatrix H q t :=
    WitnessedBipartiteMatrix.ofThirdVertexWitnesses left right apex cell hcore
      hapex_ne_left hapex_ne_right
      (locallyBounded_of_not_highPair_on_cells ht left right apex cell
        hnot_high_left hnot_high_right)
  obtain ⟨row, column, hrainbow⟩ := hq W M.apex M.locallyBounded
  exact ⟨M.rainbowEmbedding row column hrainbow⟩

/-- At any size carrying the finite rainbow-extraction property, an atom-free
host has no complete bipartite copy in its low crossing graph. -/
theorem isEmpty_completeBipartiteNNCopy_lowCrossingGraph_of_atomFree
    {W : Type u} {D : Type u} {I : Type w} [LinearOrder I]
    {H : TripleSystem W D} {rank : W → I} {n q t : Nat}
    (ht : 0 < t)
    (hq : ∀ (Gamma : Type u) (color : Fin q → Fin q → Gamma),
      RainbowBipartite.LocallyBounded t color →
        ∃ row column : Fin n ↪ Fin q,
          RainbowBipartite.IsRainbow color row column)
    (hatomFree : ¬ (completeBipartiteExpansionAtom.{u} n).Appears H) :
    IsEmpty (Copy (completeBipartiteNN.{u} q) (lowCrossingGraph H rank t)) := by
  refine ⟨?_⟩
  intro f
  exact hatomFree ⟨
    (nonempty_completeBipartiteExpansionEmbedding_of_lowCrossingCopy
      (n := n) ht hq f).some⟩

end TripleSystem

/-! ### Upstream module `Erdos593/TripleSystem/LowCrossingColoring.lean` -/

/-!
# Countable colouring of the low crossing graph

For a positive expansion size and positive codegree threshold, the rainbow
extraction supplies a positive finite balanced biclique size.  Atom-freeness
then rules out a copy of that biclique in the low crossing graph, so the
finite forbidden-biclique graph theorem gives a colouring by natural numbers.

The host edge type is deliberately in the vertex universe: this is the
universe restriction of the public `Appears` interface for the expansion atom.
-/

namespace TripleSystem

/-- An atom-free host has a countable proper colouring of its low crossing
graph.  The finite forbidden biclique size is chosen by the positive-size
rainbow extraction theorem, which is exactly what makes the graph-colouring
theorem applicable. -/
theorem countablyColorable_lowCrossingGraph_of_atomFree
    {W : Type u} {D : Type u} {I : Type w} [LinearOrder I]
    {H : TripleSystem W D} {rank : W -> I} {n t : Nat}
    (hn : 0 < n) (ht : 0 < t)
    (hatomFree : ¬ (completeBipartiteExpansionAtom.{u} n).Appears H) :
    Erdos593.SimpleGraph.CountablyColorable (lowCrossingGraph H rank t) := by
  obtain ⟨q, hqpos, hqrainbow⟩ :=
    RainbowBipartite.exists_pos_rainbow_bipartite_submatrix n t hn ht
  apply Erdos593.SimpleGraph.countablyColorable_of_no_completeBipartiteNNCopy
    (lowCrossingGraph H rank t) hqpos
  exact isEmpty_completeBipartiteNNCopy_lowCrossingGraph_of_atomFree
    (n := n) ht hqrainbow hatomFree

end TripleSystem

/-! ### Upstream module `Erdos593/TripleSystem/LowEdgeRankClassification.lean` -/

/-!
# Rank shapes of low-pair hyperedges

The finite low-pair closure layering rules out a unique latest vertex in a
low-pair triple.  Consequently, every such triple is either contained in one
rank fibre or has exactly two equal latest vertices and one earlier vertex.
The latter alternative is recorded as an edge of the low crossing graph.
-/

namespace TripleSystem

/-- A displayed triple lies in one rank fibre. -/
def AllSameRank {W : Type u} {I : Type u}
    (rank : W → I) (x y z : W) : Prop :=
  rank x = rank y ∧ rank y = rank z

/-- A displayed pair has a common rank strictly above the remaining vertex. -/
def EqualTopRankPair {W : Type u} {I : Type u} [LT I]
    (rank : W → I) (x y z : W) : Prop :=
  rank x = rank y ∧ rank z < rank x

/-- A low-pair triple has no unique latest vertex.  More precisely, it is
either monochromatic with respect to the rank map, or one of its three pairs
is an equal top-rank pair. -/
theorem lowPair_rank_shape
    {W : Type u} {D : Type v} {I : Type u} [LinearOrder I]
    {H : TripleSystem W D} {t : Nat} {x y z : W}
    (L : FiniteClosureLayering 2 (lowPairClosureFinset H t) I)
    (p : ThirdVertexWitness H x y z)
    (hlow : H.lowPairEdge t p.edge) :
    AllSameRank L.rank x y z ∨
      EqualTopRankPair L.rank x y z ∨
        EqualTopRankPair L.rank x z y ∨
          EqualTopRankPair L.rank y z x := by
  have hx : H.Inc x p.edge := by
    change x ∈ H.edgeSet p.edge
    rw [p.edgeSet_eq]
    simp
  have hy : H.Inc y p.edge := by
    change y ∈ H.edgeSet p.edge
    rw [p.edgeSet_eq]
    simp
  have hz : H.Inc z p.edge := by
    change z ∈ H.edgeSet p.edge
    rw [p.edgeSet_eq]
    simp
  have hnot_xy : ¬ HighPair H t x y :=
    H.not_highPair_of_lowPairEdge hlow hx hy
  have hnot_xz : ¬ HighPair H t x z :=
    H.not_highPair_of_lowPairEdge hlow hx hz
  have hnot_yz : ¬ HighPair H t y z :=
    H.not_highPair_of_lowPairEdge hlow hy hz
  have hnot_top_z : ¬ (L.rank x < L.rank z ∧ L.rank y < L.rank z) :=
    not_both_rank_lt_of_thirdVertexWitness_of_not_highPair L p hnot_xy
  have hnot_top_y : ¬ (L.rank x < L.rank y ∧ L.rank z < L.rank y) :=
    not_both_rank_lt_of_thirdVertexWitness_of_not_highPair L p.rotate hnot_xz
  have hnot_top_x : ¬ (L.rank y < L.rank x ∧ L.rank z < L.rank x) :=
    not_both_rank_lt_of_thirdVertexWitness_of_not_highPair L p.swap.rotate hnot_yz
  rcases lt_trichotomy (L.rank x) (L.rank y) with hrxy | hrxy | hryx
  · rcases lt_trichotomy (L.rank z) (L.rank y) with hrzy | hrzy | hryz
    · exact False.elim (hnot_top_y ⟨hrxy, hrzy⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨hrzy.symm, hrxy⟩))
    · exact False.elim (hnot_top_z ⟨lt_trans hrxy hryz, hryz⟩)
  · rcases lt_trichotomy (L.rank z) (L.rank x) with hrzx | hrzx | hrxz
    · exact Or.inr (Or.inl ⟨hrxy, hrzx⟩)
    · exact Or.inl ⟨hrxy, hrxy.symm.trans hrzx.symm⟩
    · exact False.elim
        (hnot_top_z ⟨hrxz, by simpa [hrxy] using hrxz⟩)
  · rcases lt_trichotomy (L.rank z) (L.rank x) with hrzx | hrzx | hrxz
    · exact False.elim (hnot_top_x ⟨hryx, hrzx⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hrzx.symm, hryx⟩))
    · exact False.elim (hnot_top_z ⟨hrxz, lt_trans hryx hrxz⟩)

/-- The non-monochromatic alternatives of `lowPair_rank_shape` are precisely
edges of the low crossing graph, with the equal top-rank pair as endpoints. -/
theorem lowPair_rank_shape_or_lowCrossingAdj
    {W : Type u} {D : Type v} {I : Type u} [LinearOrder I]
    {H : TripleSystem W D} {t : Nat} {x y z : W}
    (L : FiniteClosureLayering 2 (lowPairClosureFinset H t) I)
    (p : ThirdVertexWitness H x y z)
    (hlow : H.lowPairEdge t p.edge) :
    AllSameRank L.rank x y z ∨
      (lowCrossingGraph H L.rank t).Adj x y ∨
        (lowCrossingGraph H L.rank t).Adj x z ∨
          (lowCrossingGraph H L.rank t).Adj y z := by
  rcases lowPair_rank_shape L p hlow with hall | hxy | hxz | hyz
  · exact Or.inl hall
  · refine Or.inr (Or.inl ?_)
    exact (lowCrossingGraph_adj H L.rank t x y).mpr
      ⟨z, hxy.2, hxy.1, p, hlow⟩
  · refine Or.inr (Or.inr (Or.inl ?_))
    apply (lowCrossingGraph_adj H L.rank t x z).mpr
    refine ⟨y, hxz.2, hxz.1, p.rotate, ?_⟩
    exact hlow
  · refine Or.inr (Or.inr (Or.inr ?_))
    apply (lowCrossingGraph_adj H L.rank t y z).mpr
    refine ⟨x, hyz.2, hyz.1, p.swap.rotate, ?_⟩
    exact hlow

/-- Every low-pair host edge admits a displayed three-vertex form to which
the rank classification applies.  Thus it is entirely contained in one rank
fibre or supplies an edge of the low crossing graph. -/
theorem exists_lowPair_rank_shape_or_lowCrossingAdj
    {W : Type u} {D : Type v} {I : Type u} [LinearOrder I]
    {H : TripleSystem W D} {t : Nat} {e : D}
    (L : FiniteClosureLayering 2 (lowPairClosureFinset H t) I)
    (hlow : H.lowPairEdge t e) :
    ∃ x y z : W, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      H.edgeSet e = {x, y, z} ∧
        (AllSameRank L.rank x y z ∨
          (lowCrossingGraph H L.rank t).Adj x y ∨
            (lowCrossingGraph H L.rank t).Adj x z ∨
              (lowCrossingGraph H L.rank t).Adj y z) := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hedge⟩ :=
    Set.ncard_eq_three.mp (H.edgeSet_ncard e)
  let p : ThirdVertexWitness H x y z := ⟨e, hedge⟩
  have hlow' : H.lowPairEdge t p.edge := by
    simpa [p] using hlow
  refine ⟨x, y, z, hxy, hxz, hyz, hedge, ?_⟩
  exact lowPair_rank_shape_or_lowCrossingAdj L p hlow'

end TripleSystem

/-! ### Upstream module `Erdos593/TripleSystem/ObligatoryOnePointAmalgamation.lean` -/

/-!
# Rooted abundance and obligatory one-point amalgamation

This file formalizes Section 4 of the manuscript.  It defines rooted copies and
the abundance set `R_m(F,r;H)`, constructs the uniformly finite blocking sets
at bad roots, and uses the finite-outdegree compactness lemma to prove that the
abundance restriction of an uncountably chromatic host is still uncountably
chromatic.  The final theorem combines an abundant rooted copy with an
obligatory copy of the other factor.
-/

section

open scoped Cardinal

namespace TripleSystem

variable {V W X : Type u} {E D A : Type v}

/-- A canonical countably infinite colour type living in the ambient vertex
universe. -/
abbrev CountableColor := ULift.{u} ℕ

/-- An embedding of a rooted triple system whose root has a prescribed image. -/
structure RootedEmbedding (F : TripleSystem V E) (r : V)
    (H : TripleSystem W D) (root : W) where
  /-- The underlying non-induced triple-system embedding. -/
  embedding : F.Embedding H
  /-- The selected source root is sent to the prescribed host root. -/
  map_root : embedding.vertex r = root

namespace RootedEmbedding

variable {F : TripleSystem V E} {r : V} {H : TripleSystem W D} {root : W}

/-- Regard an ordinary embedding as rooted at the image of a selected vertex. -/
def atImage (f : F.Embedding H) (r : V) : RootedEmbedding F r H (f.vertex r) where
  embedding := f
  map_root := rfl

/-- Composition of a rooted embedding with an ordinary embedding. -/
def trans {Y : Type u} {B : Type v} {K : TripleSystem Y B}
    (f : RootedEmbedding F r H root) (g : H.Embedding K) :
    RootedEmbedding F r K (g.vertex root) where
  embedding := f.embedding.trans g
  map_root := congrArg g.vertex f.map_root

/-- The host vertices in a rooted copy other than its root. -/
def offRootFinset [Fintype V] [DecidableEq V] [DecidableEq W]
    (f : RootedEmbedding F r H root) : Finset W :=
  (Finset.univ.erase r).image f.embedding.vertex

@[simp]
theorem mem_offRootFinset [Fintype V] [DecidableEq V] [DecidableEq W]
    (f : RootedEmbedding F r H root) (x : W) :
    x ∈ f.offRootFinset ↔ ∃ y : V, y ≠ r ∧ f.embedding.vertex y = x := by
  simp [offRootFinset]

theorem card_offRootFinset [Fintype V] [DecidableEq V] [DecidableEq W]
    (f : RootedEmbedding F r H root) :
    f.offRootFinset.card = Fintype.card V - 1 := by
  rw [offRootFinset, Finset.card_image_of_injective _ f.embedding.vertex.injective]
  exact Finset.card_erase_of_mem (Finset.mem_univ r)

@[simp]
theorem root_not_mem_offRootFinset [Fintype V] [DecidableEq V] [DecidableEq W]
    (f : RootedEmbedding F r H root) : root ∉ f.offRootFinset := by
  rw [mem_offRootFinset]
  rintro ⟨y, hyr, hy⟩
  apply hyr
  apply f.embedding.vertex.injective
  exact hy.trans f.map_root.symm

end RootedEmbedding

/-- Two rooted embeddings with exactly one cross-image collision combine into
an embedding of the canonical one-point amalgamation. -/
def RootedEmbedding.amalgam
    {F₀ : TripleSystem V E} {F₁ : TripleSystem X A}
    {H : TripleSystem W D} {r₀ : V} {r₁ : X} {root : W}
    (f₀ : RootedEmbedding F₀ r₀ H root)
    (f₁ : RootedEmbedding F₁ r₁ H root)
    (hcross : ∀ x y,
      f₀.embedding.vertex x = f₁.embedding.vertex y ↔ x = r₀ ∧ y = r₁) :
    (OnePointAmalgamation.amalgam F₀ F₁ r₀ r₁).Embedding H where
  vertex :=
    { toFun := OnePointAmalgamation.lift r₀ r₁
        f₀.embedding.vertex f₁.embedding.vertex (f₀.map_root.trans f₁.map_root.symm)
      inj' := OnePointAmalgamation.lift_injective r₀ r₁
        f₀.embedding.vertex f₁.embedding.vertex
        (f₀.map_root.trans f₁.map_root.symm)
        f₀.embedding.vertex.injective f₁.embedding.vertex.injective hcross }
  edge := Sum.elim f₀.embedding.edge f₁.embedding.edge
  map_edge := by
    intro e
    cases e with
    | inl e =>
        change (OnePointAmalgamation.lift r₀ r₁
          f₀.embedding.vertex f₁.embedding.vertex
            (f₀.map_root.trans f₁.map_root.symm) ''
            (OnePointAmalgamation.left r₀ r₁ '' F₀.edgeSet e)) =
          H.edgeSet (f₀.embedding.edge e)
        rw [Set.image_image]
        change f₀.embedding.vertex '' F₀.edgeSet e = _
        exact f₀.embedding.map_edge e
    | inr e =>
        change (OnePointAmalgamation.lift r₀ r₁
          f₀.embedding.vertex f₁.embedding.vertex
            (f₀.map_root.trans f₁.map_root.symm) ''
            (OnePointAmalgamation.right r₀ r₁ '' F₁.edgeSet e)) =
          H.edgeSet (f₁.embedding.edge e)
        rw [Set.image_image]
        change f₁.embedding.vertex '' F₁.edgeSet e = _
        exact f₁.embedding.map_edge e

/-- `m` rooted copies with pairwise disjoint off-root vertex sets. -/
structure RootedPacking (F : TripleSystem V E) (r : V)
    (H : TripleSystem W D) (root : W) (m : ℕ) [Fintype V]
    [DecidableEq V] [DecidableEq W] where
  /-- The indexed rooted copies. -/
  copy : Fin m → RootedEmbedding F r H root
  /-- Different copies are disjoint after deleting the common root. -/
  offRoot_disjoint : ∀ ⦃i j : Fin m⦄, i ≠ j →
    Disjoint (copy i).offRootFinset (copy j).offRootFinset

namespace RootedPacking

variable {F : TripleSystem V E} {r : V} {H : TripleSystem W D} {root : W}
variable [Fintype V] [DecidableEq V] [DecidableEq W]

/-- The empty rooted packing. -/
def zero : RootedPacking F r H root 0 where
  copy := Fin.elim0
  offRoot_disjoint := by intro i; exact Fin.elim0 i

/-- Add a rooted copy disjoint from all members of a rooted packing. -/
def snoc {m : ℕ} (p : RootedPacking F r H root m)
    (g : RootedEmbedding F r H root)
    (hdisj : ∀ i, Disjoint (p.copy i).offRootFinset g.offRootFinset) :
    RootedPacking F r H root (m + 1) where
  copy i := Sum.elim p.copy (fun _ : Fin 1 => g) (finSumFinEquiv.symm i)
  offRoot_disjoint := by
    intro i j hij
    generalize hi : finSumFinEquiv.symm i = si
    generalize hj : finSumFinEquiv.symm j = sj
    cases si with
    | inl a =>
        cases sj with
        | inl b =>
            apply p.offRoot_disjoint
            intro hab
            apply hij
            apply finSumFinEquiv.symm.injective
            simp [hi, hj, hab]
        | inr b =>
            simpa [hi, hj] using hdisj a
    | inr a =>
        cases sj with
        | inl b =>
            simpa [hi, hj] using (hdisj b).symm
        | inr b =>
            exfalso
            apply hij
            apply finSumFinEquiv.symm.injective
            have hab : a = b := Subsingleton.elim _ _
            simp [hi, hj, hab]

end RootedPacking

/-- A vertex supports `m` pairwise off-root-disjoint rooted copies. -/
def SupportsRootedCopies [Fintype V] [DecidableEq V] [DecidableEq W]
    (F : TripleSystem V E) (r : V) (H : TripleSystem W D)
    (m : ℕ) (root : W) : Prop :=
  Nonempty (RootedPacking F r H root m)

/-- The rooted-abundance set `R_m(F,r;H)` from Definition 4.2. -/
def rootedAbundance [Fintype V] [DecidableEq V] [DecidableEq W]
    (F : TripleSystem V E) (r : V) (H : TripleSystem W D) (m : ℕ) : Set W :=
  {root | SupportsRootedCopies F r H m root}

@[simp]
theorem supportsRootedCopies_zero [Fintype V] [DecidableEq V] [DecidableEq W]
    (F : TripleSystem V E) (r : V) (H : TripleSystem W D) (root : W) :
    SupportsRootedCopies F r H 0 root :=
  ⟨RootedPacking.zero⟩

/-- Pigeonhole principle in the form needed at the final amalgamation step:
fewer than `m` vertices cannot meet all `m` pairwise-disjoint pieces. -/
theorem exists_disjoint_piece_of_card_lt
    [DecidableEq W] {m : ℕ} (pieces : Fin m → Finset W)
    (hpair : ∀ ⦃i j⦄, i ≠ j → Disjoint (pieces i) (pieces j))
    (t : Finset W) (hcard : t.card < m) :
    ∃ i, Disjoint (pieces i) t := by
  classical
  by_contra h
  push Not at h
  have hmeet : ∀ i, ∃ x, x ∈ pieces i ∧ x ∈ t := by
    intro i
    exact Finset.not_disjoint_iff.mp (h i)
  let point : Fin m → W := fun i => Classical.choose (hmeet i)
  have hpoint_piece (i : Fin m) : point i ∈ pieces i :=
    (Classical.choose_spec (hmeet i)).1
  have hpoint_t (i : Fin m) : point i ∈ t :=
    (Classical.choose_spec (hmeet i)).2
  let pointInT : Fin m → t := fun i => ⟨point i, hpoint_t i⟩
  have hinj : Function.Injective pointInT := by
    intro i j hij
    by_contra hij'
    have hdisj := hpair hij'
    apply (Finset.disjoint_left.mp hdisj (hpoint_piece i))
    have hp : point i = point j := congrArg Subtype.val hij
    simpa [hp] using hpoint_piece j
  have hle : m ≤ t.card := by
    simpa using Fintype.card_le_of_injective pointInT hinj
  omega

section CountableColoring

variable (H : TripleSystem W D)

/-- A countable chromatic-cardinal bound can be represented by an actual
natural-number colouring. -/
theorem exists_natColoring_of_chromaticCardinal_le_aleph0
    (hH : H.chromaticCardinal ≤ ℵ₀) :
    ∃ c : W → CountableColor.{u}, H.IsProperColoring c := by
  apply (H.chromaticCardinal_le_mk_iff (C := CountableColor.{u})).mp
  simpa [CountableColor] using hH

/-- An actual natural-number colouring gives the corresponding cardinal
bound. -/
theorem chromaticCardinal_le_aleph0_of_natColoring
    (hH : ∃ c : W → CountableColor.{u}, H.IsProperColoring c) :
    H.chromaticCardinal ≤ ℵ₀ := by
  have hle : H.chromaticCardinal ≤ #CountableColor.{u} :=
    (H.chromaticCardinal_le_mk_iff (C := CountableColor.{u})).mpr hH
  simpa [CountableColor] using hle

/-- Colour two complementary vertex restrictions and tag the side.  No edge
crossing the partition is monochromatic because the two tags differ. -/
theorem exists_properColoring_sum_vertexRestrictions
    (S : Set W) {C₀ C₁ : Type u}
    (c₀ : S → C₀) (hc₀ : (H.vertexRestriction S).IsProperColoring c₀)
    (c₁ : (Sᶜ : Set W) → C₁)
    (hc₁ : (H.vertexRestriction (Sᶜ : Set W)).IsProperColoring c₁) :
    ∃ c : W → C₀ ⊕ C₁, H.IsProperColoring c := by
  classical
  let c : W → C₀ ⊕ C₁ := fun x =>
    if hx : x ∈ S then Sum.inl (c₀ ⟨x, hx⟩) else Sum.inr (c₁ ⟨x, hx⟩)
  refine ⟨c, ?_⟩
  intro e
  by_cases hin : ∃ x : W, H.Inc x e ∧ x ∈ S
  · obtain ⟨x, hxe, hxS⟩ := hin
    by_cases hout : ∃ y : W, H.Inc y e ∧ y ∉ S
    · obtain ⟨y, hye, hyS⟩ := hout
      refine ⟨x, hxe, y, hye, ?_⟩
      simp [c, hxS, hyS]
    · push Not at hout
      let d : H.RestrictedEdge S := ⟨e, fun z hze => hout z hze⟩
      obtain ⟨x₀, hx₀, y₀, hy₀, hxy⟩ := hc₀ d
      refine ⟨x₀.1, hx₀, y₀.1, hy₀, ?_⟩
      rw [show c x₀.1 = Sum.inl (c₀ x₀) by simp [c, x₀.2],
        show c y₀.1 = Sum.inl (c₀ y₀) by simp [c, y₀.2]]
      exact Sum.inl_injective.ne hxy
  · push Not at hin
    let d : H.RestrictedEdge (Sᶜ : Set W) := ⟨e, fun z hze => hin z hze⟩
    obtain ⟨x₁, hx₁, y₁, hy₁, hxy⟩ := hc₁ d
    refine ⟨x₁.1, hx₁, y₁.1, hy₁, ?_⟩
    have hxS : x₁.1 ∉ S := x₁.2
    have hyS : y₁.1 ∉ S := y₁.2
    rw [show c x₁.1 = Sum.inr (c₁ x₁) by simp [c, hxS],
      show c y₁.1 = Sum.inr (c₁ y₁) by simp [c, hyS]]
    exact Sum.inr_injective.ne hxy

end CountableColoring

section Blocking

variable [Fintype V] [DecidableEq V] [DecidableEq W]
variable (F : TripleSystem V E) (r : V) (H : TripleSystem W D)

/-- The greatest size below `m` of a rooted packing at `root`.  It is used only
at bad roots, where no packing of size `m` exists. -/
noncomputable def maximalRootedPackingSize (m : ℕ) (root : W) : ℕ :=
  by
    classical
    exact Nat.findGreatest (fun k => SupportsRootedCopies F r H k root) (m - 1)

theorem maximalRootedPackingSize_le (m : ℕ) (root : W) :
    maximalRootedPackingSize (F := F) (r := r) (H := H) m root ≤ m - 1 :=
  by
    classical
    unfold maximalRootedPackingSize
    exact Nat.findGreatest_le _

theorem supportsRootedCopies_maximalSize (m : ℕ) (root : W) :
    SupportsRootedCopies F r H
      (maximalRootedPackingSize (F := F) (r := r) (H := H) m root) root := by
  classical
  unfold maximalRootedPackingSize
  exact Nat.findGreatest_spec
    (P := fun k => SupportsRootedCopies F r H k root)
    (m := 0) (n := m - 1) (Nat.zero_le _)
    (supportsRootedCopies_zero F r H root)

/-- A chosen maximum rooted packing below `m`. -/
noncomputable def maximalRootedPacking (m : ℕ) (root : W) :
    RootedPacking F r H root
      (maximalRootedPackingSize (F := F) (r := r) (H := H) m root) :=
  Classical.choice (supportsRootedCopies_maximalSize F r H m root)

/-- The union of the off-root parts of a chosen maximum packing. -/
noncomputable def rootedBlockingFinset (m : ℕ) (root : W) : Finset W :=
  Finset.univ.biUnion fun i : Fin
      (maximalRootedPackingSize (F := F) (r := r) (H := H) m root) =>
    ((maximalRootedPacking (F := F) (r := r) (H := H) m root).copy i).offRootFinset

/-- Uniform size bound on the blocking set from the manuscript. -/
theorem rootedBlockingFinset_card_le (m : ℕ) (root : W) :
    (rootedBlockingFinset (F := F) (r := r) (H := H) m root).card ≤
      (m - 1) * (Fintype.card V - 1) := by
  classical
  calc
    (rootedBlockingFinset (F := F) (r := r) (H := H) m root).card ≤
        ∑ i : Fin (maximalRootedPackingSize (F := F) (r := r) (H := H) m root),
          (((maximalRootedPacking (F := F) (r := r) (H := H) m root).copy i).offRootFinset.card) := by
      simpa [rootedBlockingFinset] using
        (Finset.card_biUnion_le (s :=
          (Finset.univ : Finset (Fin (maximalRootedPackingSize
            (F := F) (r := r) (H := H) m root))))
          (t := fun i => ((maximalRootedPacking
            (F := F) (r := r) (H := H) m root).copy i).offRootFinset))
    _ = maximalRootedPackingSize (F := F) (r := r) (H := H) m root *
        (Fintype.card V - 1) := by
      simp [RootedEmbedding.card_offRootFinset]
    _ ≤ (m - 1) * (Fintype.card V - 1) := by
      gcongr
      exact maximalRootedPackingSize_le (F := F) (r := r) (H := H) m root

/-- At a bad root, the chosen blocking set meets every rooted copy. -/
theorem rootedBlockingFinset_hits (m : ℕ) (hm : 0 < m) (root : W)
    (hbad : ¬SupportsRootedCopies F r H m root)
    (g : RootedEmbedding F r H root) :
    ∃ x, x ∈ g.offRootFinset ∧
      x ∈ rootedBlockingFinset (F := F) (r := r) (H := H) m root := by
  classical
  rw [← Finset.not_disjoint_iff]
  intro hdisj
  let p := maximalRootedPacking (F := F) (r := r) (H := H) m root
  have hpieces : ∀ i, Disjoint (p.copy i).offRootFinset g.offRootFinset := by
    intro i
    apply Finset.disjoint_left.mpr
    intro x hxi hxg
    apply (Finset.disjoint_left.mp hdisj hxg)
    simp only [rootedBlockingFinset, Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ i, hxi⟩
  have hnext : SupportsRootedCopies F r H
      (maximalRootedPackingSize (F := F) (r := r) (H := H) m root + 1) root :=
    ⟨p.snoc g hpieces⟩
  have hklt : maximalRootedPackingSize (F := F) (r := r) (H := H) m root < m := by
    have hk := maximalRootedPackingSize_le (F := F) (r := r) (H := H) m root
    omega
  by_cases heq : maximalRootedPackingSize (F := F) (r := r) (H := H) m root + 1 = m
  · exact hbad (heq ▸ hnext)
  · have hnext_lt : maximalRootedPackingSize (F := F) (r := r) (H := H) m root + 1 < m := by omega
    have hbound : maximalRootedPackingSize (F := F) (r := r) (H := H) m root + 1 ≤ m - 1 := by omega
    exact (Nat.findGreatest_is_greatest
      (P := fun k => SupportsRootedCopies F r H k root)
      (Nat.lt_succ_self _) hbound) hnext

end Blocking

section RootedAbundance

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq W]
variable (F : TripleSystem V E) (r : V)

set_option linter.unusedSectionVars false in
/-- **Rooted-abundance lemma (manuscript Lemma 4.3).**  For a finite
obligatory rooted triple system, the vertices supporting any prescribed
positive finite number of pairwise off-root-disjoint copies still induce an
uncountably chromatic subsystem.  Edge finiteness is retained explicitly to
match the manuscript's finite-source hypothesis, although the blocking bound
itself uses only vertex finiteness. -/
theorem IsObligatory.rootedAbundance
    (hF : F.IsObligatory) (m : ℕ) (hm : 0 < m)
    (H : TripleSystem W D) (hH : ℵ₀ < H.chromaticCardinal) :
    ℵ₀ < (H.vertexRestriction
      (Erdos593.TripleSystem.rootedAbundance F r H m)).chromaticCardinal := by
  classical
  let R : Set W := Erdos593.TripleSystem.rootedAbundance F r H m
  let B : Set W := Rᶜ
  let bound : ℕ := (m - 1) * (Fintype.card V - 1)
  let targets : W → Finset W := fun x =>
    if hx : x ∈ B then
      rootedBlockingFinset (F := F) (r := r) (H := H) m x
    else ∅
  have htargets_card (x : W) : (targets x).card ≤ bound := by
    by_cases hx : x ∈ B
    · simpa [targets, hx, bound] using
        rootedBlockingFinset_card_le (F := F) (r := r) (H := H) m x
    · simp [targets, hx, bound]
  obtain ⟨aux, haux⟩ :=
    FiniteOutdegreeColoring.exists_coloring targets bound htargets_card
  let ColorClass (i : Fin (2 * bound + 1)) : Set W :=
    {x | x ∈ B ∧ aux x = i}
  have hclass_free (i : Fin (2 * bound + 1)) :
      ¬F.Appears (H.vertexRestriction (ColorClass i)) := by
    rintro ⟨f⟩
    let root : W := (f.vertex r).1
    have hroot_class : root ∈ ColorClass i := (f.vertex r).2
    have hroot_bad : ¬SupportsRootedCopies F r H m root := by
      have hnotR : root ∉ R := hroot_class.1
      simpa [R, Erdos593.TripleSystem.rootedAbundance] using hnotR
    let fr : RootedEmbedding F r H root :=
      (RootedEmbedding.atImage f r).trans
        (H.vertexRestrictionEmbedding (ColorClass i))
    obtain ⟨x, hxoff, hxblock⟩ :=
      rootedBlockingFinset_hits (F := F) (r := r) (H := H)
        m hm root hroot_bad fr
    obtain ⟨y, hyr, hyx⟩ := (RootedEmbedding.mem_offRootFinset fr x).mp hxoff
    have hxclass : x ∈ ColorClass i := by
      have hyclass : (f.vertex y).1 ∈ ColorClass i := (f.vertex y).2
      simpa [fr, RootedEmbedding.trans, RootedEmbedding.atImage] using hyx ▸ hyclass
    have hroot_target : x ∈ targets root := by
      simp [targets, hroot_class.1, hxblock]
    have hxr : x ≠ root := by
      intro hxr
      apply fr.root_not_mem_offRootFinset
      simpa [hxr] using hxoff
    have hne := haux hxr.symm (Or.inl hroot_target)
    exact hne (hroot_class.2.trans hxclass.2.symm)
  have hclass_count (i : Fin (2 * bound + 1)) :
      (H.vertexRestriction (ColorClass i)).chromaticCardinal ≤ ℵ₀ := by
    by_contra hnot
    have hunc : ℵ₀ < (H.vertexRestriction (ColorClass i)).chromaticCardinal :=
      lt_of_not_ge hnot
    exact hclass_free i
      (hF (ColorClass i) (H.RestrictedEdge (ColorClass i))
        (H.vertexRestriction (ColorClass i)) hunc)
  have hclass_coloring (i : Fin (2 * bound + 1)) :
      ∃ c : ColorClass i → CountableColor.{u},
        (H.vertexRestriction (ColorClass i)).IsProperColoring c :=
    (H.vertexRestriction (ColorClass i)).exists_natColoring_of_chromaticCardinal_le_aleph0
      (hclass_count i)
  let inner : ∀ i : Fin (2 * bound + 1), ColorClass i → CountableColor.{u} :=
    fun i => Classical.choose (hclass_coloring i)
  have hinner (i : Fin (2 * bound + 1)) :
      (H.vertexRestriction (ColorClass i)).IsProperColoring (inner i) :=
    Classical.choose_spec (hclass_coloring i)
  let innerFull (i : Fin (2 * bound + 1)) (x : W) : CountableColor.{u} :=
    if hx : x ∈ ColorClass i then inner i ⟨x, hx⟩ else default
  let cB : B → CountableColor.{u} := fun x =>
    ⟨Nat.pair (aux x.1).val (innerFull (aux x.1) x.1).down⟩
  have hcB : (H.vertexRestriction B).IsProperColoring cB := by
    intro d
    by_cases hdiff : ∃ x : B, (H.vertexRestriction B).Inc x d ∧
        ∃ y : B, (H.vertexRestriction B).Inc y d ∧ aux x.1 ≠ aux y.1
    · obtain ⟨x, hx, y, hy, hxy⟩ := hdiff
      refine ⟨x, hx, y, hy, ?_⟩
      intro hc
      have hp := congrArg ULift.down hc
      have hfirst := (Nat.pair_eq_pair.mp hp).1
      exact hxy (Fin.ext hfirst)
    · push Not at hdiff
      have hne : ((H.vertexRestriction B).edgeSet d).ncard ≠ 0 := by
        rw [(H.vertexRestriction B).edgeSet_ncard d]
        decide
      obtain ⟨x₀, hx₀⟩ := Set.nonempty_of_ncard_ne_zero hne
      let i : Fin (2 * bound + 1) := aux x₀.1
      have hall (z : B) (hz : (H.vertexRestriction B).Inc z d) : aux z.1 = i := by
        exact (hdiff x₀ hx₀ z hz).symm
      let dclass : H.RestrictedEdge (ColorClass i) :=
        ⟨d.1, fun z hz => by
          have hzB : z ∈ B := d.2 hz
          have hzi : aux z = i := hall ⟨z, hzB⟩ hz
          exact ⟨hzB, hzi⟩⟩
      obtain ⟨x, hx, y, hy, hxy⟩ := hinner i dclass
      let xB : B := ⟨x.1, x.2.1⟩
      let yB : B := ⟨y.1, y.2.1⟩
      refine ⟨xB, hx, yB, hy, ?_⟩
      have hcx : cB xB =
          ⟨Nat.pair i.val (inner i x).down⟩ := by
        change (⟨Nat.pair (aux x.1).val
          (innerFull (aux x.1) x.1).down⟩ : CountableColor.{u}) = _
        rw [x.2.2]
        simp [innerFull, x.2]
      have hcy : cB yB =
          ⟨Nat.pair i.val (inner i y).down⟩ := by
        change (⟨Nat.pair (aux y.1).val
          (innerFull (aux y.1) y.1).down⟩ : CountableColor.{u}) = _
        rw [y.2.2]
        simp [innerFull, y.2]
      rw [hcx, hcy]
      intro hc
      have hp := congrArg ULift.down hc
      exact hxy (ULift.down_injective ((Nat.pair_eq_pair.mp hp).2))
  have hBcount : (H.vertexRestriction B).chromaticCardinal ≤ ℵ₀ :=
    (H.vertexRestriction B).chromaticCardinal_le_aleph0_of_natColoring ⟨cB, hcB⟩
  by_contra hRnot
  have hRnot' : ¬ℵ₀ < (H.vertexRestriction R).chromaticCardinal := by
    simpa [R] using hRnot
  have hRcount : (H.vertexRestriction R).chromaticCardinal ≤ ℵ₀ :=
    le_of_not_gt hRnot'
  obtain ⟨cR, hcR⟩ :=
    (H.vertexRestriction R).exists_natColoring_of_chromaticCardinal_le_aleph0 hRcount
  obtain ⟨cB₀, hcB₀⟩ :=
    (H.vertexRestriction B).exists_natColoring_of_chromaticCardinal_le_aleph0 hBcount
  obtain ⟨cSum, hcSum⟩ :=
    H.exists_properColoring_sum_vertexRestrictions R cR hcR cB₀ hcB₀
  let encode : CountableColor.{u} ⊕ CountableColor.{u} → CountableColor.{u}
    | .inl a => ⟨Nat.pair 0 a.down⟩
    | .inr b => ⟨Nat.pair 1 b.down⟩
  have hencode : Function.Injective encode := by
    intro a b hab
    cases a with
    | inl a =>
        cases b with
        | inl b =>
            simp only [encode] at hab
            congr
            apply ULift.down_injective
            exact (Nat.pair_eq_pair.mp (congrArg ULift.down hab)).2
        | inr b =>
            simp only [encode] at hab
            have := (Nat.pair_eq_pair.mp (congrArg ULift.down hab)).1
            omega
    | inr a =>
        cases b with
        | inl b =>
            simp only [encode] at hab
            have := (Nat.pair_eq_pair.mp (congrArg ULift.down hab)).1
            omega
        | inr b =>
            simp only [encode] at hab
            congr
            apply ULift.down_injective
            exact (Nat.pair_eq_pair.mp (congrArg ULift.down hab)).2
  let c : W → CountableColor.{u} := encode ∘ cSum
  have hc : H.IsProperColoring c := by
    intro e
    obtain ⟨x, hx, y, hy, hxy⟩ := hcSum e
    exact ⟨x, hx, y, hy, hencode.ne hxy⟩
  have hHcount : H.chromaticCardinal ≤ ℵ₀ :=
    H.chromaticCardinal_le_aleph0_of_natColoring ⟨c, hc⟩
  exact hH.2 hHcount

end RootedAbundance

section ObligatoryAmalgamation

variable {F₀ : TripleSystem V E} {F₁ : TripleSystem X A}
variable [Fintype V] [Fintype E] [Fintype X] [Fintype A]
variable [DecidableEq V] [DecidableEq X]

set_option linter.unusedSectionVars false in
/-- **One-point-amalgamation closure (manuscript Proposition 4.4).**  This
includes singleton-factor cases: rooted abundance is valid there as well, and
the corresponding off-root set is empty.  The finite-edge assumptions state
the manuscript's scope explicitly even though the construction only counts
factor vertices. -/
theorem IsObligatory.onePointAmalgamation
    (h₀ : F₀.IsObligatory) (h₁ : F₁.IsObligatory) (r₀ : V) (r₁ : X) :
    (OnePointAmalgamation.amalgam F₀ F₁ r₀ r₁).IsObligatory := by
  classical
  intro W D _ H hH
  let m := Fintype.card X
  have hm : 0 < m := by
    exact Fintype.card_pos_iff.mpr ⟨r₁⟩
  let R : Set W := Erdos593.TripleSystem.rootedAbundance F₀ r₀ H m
  have hR : ℵ₀ < (H.vertexRestriction R).chromaticCardinal := by
    simpa [R] using
      IsObligatory.rootedAbundance (F := F₀) (r := r₀) h₀ m hm H hH
  obtain ⟨g₁⟩ := h₁ R (H.RestrictedEdge R) (H.vertexRestriction R) hR
  let root : W := (g₁.vertex r₁).1
  let f₁ : RootedEmbedding F₁ r₁ H root :=
    (RootedEmbedding.atImage g₁ r₁).trans (H.vertexRestrictionEmbedding R)
  have hrootR : root ∈ R := (g₁.vertex r₁).2
  have hsupp : SupportsRootedCopies F₀ r₀ H m root := by
    change SupportsRootedCopies F₀ r₀ H m root at hrootR
    exact hrootR
  obtain ⟨p⟩ := hsupp
  have htcard : f₁.offRootFinset.card < m := by
    rw [f₁.card_offRootFinset]
    simp [m, hm]
  obtain ⟨i, hdisj⟩ := exists_disjoint_piece_of_card_lt
    (fun i => (p.copy i).offRootFinset) p.offRoot_disjoint
    f₁.offRootFinset htcard
  refine ⟨RootedEmbedding.amalgam (p.copy i) f₁ ?_⟩
  intro x y
  constructor
  · intro hxy
    have hx : x = r₀ := by
      by_contra hxr
      have hxmem : (p.copy i).embedding.vertex x ∈
          (p.copy i).offRootFinset :=
        ((p.copy i).mem_offRootFinset _).2 ⟨x, hxr, rfl⟩
      by_cases hyr : y = r₁
      · subst y
        have hxeqroot : (p.copy i).embedding.vertex x = root :=
          hxy.trans f₁.map_root
        exact (p.copy i).root_not_mem_offRootFinset
          (by simpa only [hxeqroot] using hxmem)
      · have hymem : f₁.embedding.vertex y ∈ f₁.offRootFinset :=
          (f₁.mem_offRootFinset _).2 ⟨y, hyr, rfl⟩
        exact (Finset.disjoint_left.mp hdisj hxmem) (hxy ▸ hymem)
    have hy : y = r₁ := by
      apply f₁.embedding.vertex.injective
      calc
        f₁.embedding.vertex y = (p.copy i).embedding.vertex x := hxy.symm
        _ = (p.copy i).embedding.vertex r₀ := congrArg _ hx
        _ = root := (p.copy i).map_root
        _ = f₁.embedding.vertex r₁ := f₁.map_root.symm
    exact ⟨hx, hy⟩
  · rintro ⟨rfl, rfl⟩
    exact (p.copy i).map_root.trans f₁.map_root.symm

end ObligatoryAmalgamation

end TripleSystem

end

/-! ### Upstream module `Erdos593/TripleSystem/SameRankColoring.lean` -/

/-!
# Same-rank edge colourings

This module packages the fibrewise part of the positive-atom colouring
argument.  A rank map may have arbitrarily many values, but an edge whose
vertices all have one rank can be coloured using only the chosen colouring of
that one fibre.  Consequently no rank value needs to be encoded as a colour.
-/

namespace TripleSystem

variable {W : Type u} {D : Type v}

/-- The edge indices all of whose incident vertices have one common rank. -/
def sameRankEdge {I : Type u} (H : TripleSystem W D) (rank : W → I) : D → Prop :=
  fun e => ∃ i : I, ∀ x : W, H.Inc x e → rank x = i

/-- If every rank fibre is strictly smaller than the host, the local
countable-colourability hypothesis supplies one natural-number colouring for
all edges that are internal to a single rank fibre. -/
theorem countablyColorableOn_sameRankEdge_of_locallyCountablyChromaticBelow
    {I : Type u} (H : TripleSystem W D) (rank : W → I)
    (hlocal : H.LocallyCountablyChromaticBelow)
    (hfiber : ∀ i : I,
      Cardinal.mk {x : W // rank x = i} < Cardinal.mk W) :
    H.CountablyColorableOn (sameRankEdge H rank) := by
  classical
  let fiber : I → Set W := fun i => {x | rank x = i}
  have fiberEquiv (i : I) : fiber i ≃ {x : W // rank x = i} :=
    Equiv.subtypeEquivRight fun x => by simp [fiber]
  have hsmall (i : I) : Cardinal.mk (fiber i) < Cardinal.mk W := by
    calc
      Cardinal.mk (fiber i) = Cardinal.mk {x : W // rank x = i} :=
        Cardinal.mk_congr (fiberEquiv i)
      _ < Cardinal.mk W := hfiber i
  have hfiberColor (i : I) :
      ∃ c : fiber i → CountableColor.{u},
        (H.vertexRestriction (fiber i)).IsProperColoring c :=
    (H.vertexRestriction (fiber i)).exists_natColoring_of_chromaticCardinal_le_aleph0
      (hlocal (fiber i) (hsmall i))
  let inner : ∀ i : I, fiber i → CountableColor.{u} :=
    fun i => Classical.choose (hfiberColor i)
  have hinner (i : I) :
      (H.vertexRestriction (fiber i)).IsProperColoring (inner i) :=
    Classical.choose_spec (hfiberColor i)
  let c : W → ℕ := fun x => (inner (rank x) ⟨x, rfl⟩).down
  refine ⟨c, ?_⟩
  intro e he
  rcases he with ⟨i, hi⟩
  let d : H.RestrictedEdge (fiber i) := ⟨e, fun x hx => hi x hx⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hinner i d
  refine ⟨x.1, hx, y.1, hy, ?_⟩
  have hcx : c x.1 = (inner i x).down := by
    clear hx
    rcases x with ⟨x, hxmem⟩
    change rank x = i at hxmem
    cases hxmem
    rfl
  have hcy : c y.1 = (inner i y).down := by
    clear hy
    rcases y with ⟨y, hymem⟩
    change rank y = i at hymem
    cases hymem
    rfl
  rw [hcx, hcy]
  intro hEq
  exact hxy (ULift.down_injective hEq)

/-- A finite closure layering automatically provides the strict-small-fibre
hypothesis needed for same-rank edge colouring. -/
theorem countablyColorableOn_sameRankEdge_of_finiteClosureLayering
    {r : ℕ} {Φ : {s : Finset W // s.card = r} → Finset W}
    {I : Type u} [LinearOrder I] (H : TripleSystem W D)
    (L : FiniteClosureLayering r Φ I)
    (hlocal : H.LocallyCountablyChromaticBelow) :
    H.CountablyColorableOn (sameRankEdge H L.rank) :=
  countablyColorableOn_sameRankEdge_of_locallyCountablyChromaticBelow H L.rank
    hlocal L.fiber_lt

end TripleSystem

/-! ### Upstream module `Erdos593/TripleSystem/PositiveAtomColoringAssembly.lean` -/

/-!
# Assembly of the positive-atom colouring argument

At the quadratic Hall threshold, the host edges split into three families:
those containing a high pair, those contained in one low-codegree closure
rank fibre, and the remaining low edges, which contain an edge of the low
crossing graph.  Each family has a countable colouring, and the standard
natural-number pairing operation combines the three colourings.
-/

namespace TripleSystem

/-- Every edge of a host with a low-pair closure layering is either a
high-pair edge, an edge internal to one rank fibre, or contains an edge of
the corresponding low crossing graph. -/
theorem highPairEdge_or_sameRankEdge_or_lowCrossingEdge
    {W : Type u} {D : Type u} {I : Type u} [LinearOrder I]
    {H : TripleSystem W D} {t : Nat} {e : D}
    (L : FiniteClosureLayering 2 (lowPairClosureFinset H t) I) :
    H.highPairEdge t e \/ sameRankEdge H L.rank e \/
      H.EdgeContainsGraphEdge (lowCrossingGraph H L.rank t) e := by
  rcases H.highPairEdge_or_lowPairEdge t e with hhigh | hlow
  · exact Or.inl hhigh
  · obtain ⟨x, y, z, hxy, hxz, hyz, hedge, hshape⟩ :=
      exists_lowPair_rank_shape_or_lowCrossingAdj L hlow
    rcases hshape with hall | hadj | hadj | hadj
    · refine Or.inr (Or.inl ⟨L.rank x, ?_⟩)
      intro w hw
      change w ∈ H.edgeSet e at hw
      rw [hedge] at hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      · rfl
      · exact hall.1.symm
      · exact (hall.1.trans hall.2).symm
    · refine Or.inr (Or.inr ⟨x, y, ?_, ?_, hadj⟩)
      · change x ∈ H.edgeSet e
        rw [hedge]
        simp
      · change y ∈ H.edgeSet e
        rw [hedge]
        simp
    · refine Or.inr (Or.inr ⟨x, z, ?_, ?_, hadj⟩)
      · change x ∈ H.edgeSet e
        rw [hedge]
        simp
      · change z ∈ H.edgeSet e
        rw [hedge]
        simp
    · refine Or.inr (Or.inr ⟨y, z, ?_, ?_, hadj⟩)
      · change y ∈ H.edgeSet e
        rw [hedge]
        simp
      · change z ∈ H.edgeSet e
        rw [hedge]
        simp

/-- The three countable colourings furnished by the high-pair, same-rank,
and low-crossing arguments combine to a countable proper colouring of the
whole host. -/
theorem exists_natProperColoring_of_atomFree_of_lowPairClosureLayering
    {W : Type u} {D : Type u} {I : Type u}
    [DecidableEq W] [LinearOrder I]
    {H : TripleSystem W D} {n : Nat}
    (hn : 0 < n)
    (hatomFree : ¬ (completeBipartiteExpansionAtom.{u} n).Appears H)
    (L : FiniteClosureLayering 2
      (lowPairClosureFinset H (2 * n + n * n)) I)
    (hlocal : H.LocallyCountablyChromaticBelow) :
    ∃ c : W → Nat, H.IsProperColoring c := by
  have ht : 0 < 2 * n + n * n := by
    omega
  have hhigh : H.CountablyColorableOn (H.highPairEdge (2 * n + n * n)) :=
    H.countablyColorableOn_highPairEdge
      (countablyColorable_highPairGraph_of_atomFree hn hatomFree)
  have hsame : H.CountablyColorableOn (sameRankEdge H L.rank) :=
    countablyColorableOn_sameRankEdge_of_finiteClosureLayering H L hlocal
  have hcrossGraph : Erdos593.SimpleGraph.CountablyColorable
      (lowCrossingGraph H L.rank (2 * n + n * n)) :=
    countablyColorable_lowCrossingGraph_of_atomFree
      (rank := L.rank) hn ht hatomFree
  have hcross : H.CountablyColorableOn
      (H.EdgeContainsGraphEdge (lowCrossingGraph H L.rank (2 * n + n * n))) :=
    H.countablyColorableOn_edgeContainsGraphEdge hcrossGraph
  have hrest : H.CountablyColorableOn
      (fun e => sameRankEdge H L.rank e \/
        H.EdgeContainsGraphEdge (lowCrossingGraph H L.rank (2 * n + n * n)) e) :=
    CountablyColorableOn.union H hsame hcross
  have hparts : H.CountablyColorableOn
      (fun e => H.highPairEdge (2 * n + n * n) e \/
        sameRankEdge H L.rank e \/
          H.EdgeContainsGraphEdge
            (lowCrossingGraph H L.rank (2 * n + n * n)) e) :=
    CountablyColorableOn.union H hhigh hrest
  rcases hparts with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  intro e
  exact hc e (highPairEdge_or_sameRankEdge_or_lowCrossingEdge L)

end TripleSystem

/-! ### Upstream module `Erdos593/TripleSystem/PositiveAtomClassical.lean` -/

/-!
# The classical positive-atom endpoint

This module closes the cardinal-minimal-counterexample argument once the
finite low-pair closure colouring assembly is available.  The public theorem
has the same-universe host convention built into `IsObligatory`: both the
vertex and edge types of a host for the `u`-universe atom lie in `Type u`.
-/

namespace TripleSystem

/-- Every positive balanced complete-bipartite expansion atom is obligatory.

The proof is the classical cardinal-minimal argument.  If an uncountably
chromatic atom-free host existed, choose one of least vertex cardinality.  Its
strictly smaller restrictions are countably chromatic; its uncountable vertex
carrier admits a finite low-pair closure layering.  The positive-atom
colouring assembly then supplies a natural-number proper colouring of the
minimal host, contradicting its uncountable chromatic cardinal. -/
theorem completeBipartiteExpansionAtom_positive_isObligatory
    (n : Nat) (hn : 0 < n) :
    (completeBipartiteExpansionAtom.{u} n).IsObligatory := by
  intro W D _ H hunc
  classical
  by_contra hatomFree
  have hbad : exists kappa : Cardinal.{u},
      AtomFreeUncountablyChromaticCard
        (completeBipartiteExpansionAtom.{u} n) kappa := by
    refine ⟨Cardinal.mk W, W, D, H, rfl, hunc, hatomFree⟩
  obtain ⟨kappa, hkappa, hminimal⟩ :=
    exists_minimalAtomFreeUncountablyChromaticCard
      (completeBipartiteExpansionAtom.{u} n) hbad
  rcases hkappa with ⟨W0, D0, H0, hcard, hunc0, hfree0⟩
  let : DecidableEq W0 := Classical.decEq W0
  have hlocal : H0.LocallyCountablyChromaticBelow :=
    locallyCountablyChromaticBelow_of_minimalBad
      (completeBipartiteExpansionAtom.{u} n) H0 hcard hfree0 hminimal
  have hW0 : Cardinal.aleph0 < Cardinal.mk W0 :=
    lt_of_lt_of_le hunc0 H0.chromaticCardinal_le_mk_vertices
  obtain ⟨L⟩ := exists_lowPairClosureLayering_of_uncountable H0
    (2 * n + n * n) hW0
  obtain ⟨c, hc⟩ :=
    exists_natProperColoring_of_atomFree_of_lowPairClosureLayering
      hn hfree0 L hlocal
  let cCountable : W0 -> CountableColor.{u} := fun x => ULift.up (c x)
  have hcCountable : H0.IsProperColoring cCountable := by
    intro e
    obtain ⟨x, hx, y, hy, hxy⟩ := hc e
    refine ⟨x, hx, y, hy, ?_⟩
    intro hEq
    apply hxy
    simpa [cCountable] using congrArg ULift.down hEq
  have hcount : H0.chromaticCardinal <= Cardinal.aleph0 :=
    H0.chromaticCardinal_le_aleph0_of_natColoring ⟨cCountable, hcCountable⟩
  exact (not_lt_of_ge hcount) hunc0

end TripleSystem

/-! ### Upstream module `Erdos593/TripleSystem/CompleteBipartiteAtomObligatory.lean` -/

/-!
# The all-parameter balanced expansion atom theorem

This module packages the zero-size atom and the positive-size classical
endpoint into the single natural-number statement used by downstream results.
-/

namespace TripleSystem

/-- Every balanced complete-bipartite private-vertex-expansion atom is
obligatory. -/
theorem completeBipartiteExpansionAtom_isObligatory (n : Nat) :
    (completeBipartiteExpansionAtom.{u} n).IsObligatory := by
  cases n with
  | zero => exact completeBipartiteExpansionAtom_zero_isObligatory
  | succ n =>
      exact completeBipartiteExpansionAtom_positive_isObligatory n.succ n.succ_pos

end TripleSystem

/-! ### Upstream module `Erdos593/TripleSystem/ObligatoryBipartiteReduction.lean` -/

/-!
# Finite bipartite reduction for private-vertex expansions

This file formalizes the finite reduction in Corollary 3.3 of the manuscript.
Every finite two-colourable graph maps injectively and adjacency-preservingly
into a balanced finite complete bipartite graph.  Such a graph copy lifts to a
triple-system embedding of private-vertex expansions.  Consequently, the
obligatoriness of all finite `K_{n,n}^+` atoms implies the obligatoriness of
the expansion of every finite two-colourable graph.

The two finite parts are universe-lifted.  This is mathematically immaterial,
but it keeps the atom in the same vertex and edge universes as the source, as
required by the universe-indexed definition of `IsObligatory`.
-/

namespace TripleSystem

/-- Backwards-compatible triple-system-layer name for the graph-level finite
part. -/
abbrev FiniteBipartitePart (n : ℕ) := Erdos593.FiniteBipartitePart.{u} n

/-- Backwards-compatible triple-system-layer name for the graph-level
balanced complete bipartite graph. -/
abbrev completeBipartiteNN (n : ℕ) := Erdos593.completeBipartiteNN.{u} n

namespace SimpleGraph

variable {V W : Type u}
variable (G : _root_.SimpleGraph V) (H : _root_.SimpleGraph W)

/-- A finite two-colouring gives an injective adjacency-preserving map into
the balanced complete bipartite graph whose two sides both have size `|V|`.
This is a non-induced graph copy, which is the notion needed for expansion
embeddings. -/
noncomputable def copyCompleteBipartiteNN [Fintype V]
    (C : G.Coloring (Fin 2)) :
    _root_.SimpleGraph.Copy G
      (completeBipartiteNN.{u} (Fintype.card V)) := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let vertexMap : V →
      FiniteBipartitePart.{u} (Fintype.card V) ⊕
        FiniteBipartitePart.{u} (Fintype.card V) := fun x ↦
    if C x = 0 then Sum.inl (ULift.up (e x))
    else Sum.inr (ULift.up (e x))
  have hinjective : Function.Injective vertexMap := by
    intro x y hxy
    have h := congrArg
      (Sum.elim (fun z ↦ z.down) (fun z ↦ z.down)) hxy
    have he : e x = e y := by
      simpa only [vertexMap, apply_ite, Sum.elim_inl, Sum.elim_inr,
        ULift.down_up, ite_self] using h
    exact e.injective he
  refine
    { toHom :=
        { toFun := vertexMap
          map_rel' := ?_ }
      injective' := hinjective }
  intro x y hxy
  have hcolors : C x ≠ C y := C.valid hxy
  by_cases hx : C x = 0
  · have hy : C y ≠ 0 := by
      intro hy
      exact hcolors (hx.trans hy.symm)
    simp [vertexMap, hx, hy]
  · have hcx : C x = 1 := Fin.eq_one_of_ne_zero (C x) hx
    have hy : C y = 0 := by
      by_contra hy
      have hcy : C y = 1 := Fin.eq_one_of_ne_zero (C y) hy
      exact hcolors (hcx.trans hcy.symm)
    simp [vertexMap, hx, hy]

end SimpleGraph

variable {V W : Type u}
variable {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W}

/-- An injective adjacency-preserving graph map lifts canonically to a
triple-system embedding of private-vertex expansions.  Core vertices use the
given vertex injection, while each private edge point is sent to the private
point of the image edge. -/
def privateVertexExpansionEmbeddingOfCopy
    (f : _root_.SimpleGraph.Copy G H) :
    (privateVertexExpansion G).Embedding (privateVertexExpansion H) where
  vertex := Function.Embedding.sumMap f.toEmbedding f.mapEdgeSet
  edge := f.mapEdgeSet
  map_edge := by
    intro e
    rcases e with ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
        change
          f.toEmbedding.sumMap f.mapEdgeSet ''
              {p | PrivateVertexExpansion.Inc G p ⟨s(x, y), he⟩} =
            {p | PrivateVertexExpansion.Inc H p
              (f.mapEdgeSet ⟨s(x, y), he⟩)}
        rw [PrivateVertexExpansion.incidenceSet_eq G he]
        ext p
        rcases p with p | p
        · simp [Function.Embedding.sumMap, PrivateVertexExpansion.core,
            PrivateVertexExpansion.Inc,
            PrivateVertexExpansion.privateVertex,
            _root_.SimpleGraph.Copy.mapEdgeSet,
            _root_.SimpleGraph.Hom.mapEdgeSet]
          constructor
          · rintro (h | h)
            · exact Or.inl h
            · exact Or.inr h
          · rintro (h | h)
            · exact Or.inl h
            · exact Or.inr h
        · simp [Function.Embedding.sumMap, PrivateVertexExpansion.core,
            PrivateVertexExpansion.Inc,
            PrivateVertexExpansion.privateVertex,
            _root_.SimpleGraph.Copy.mapEdgeSet,
            _root_.SimpleGraph.Hom.mapEdgeSet]

/-- The isolated reduction of a finite two-colourable graph expansion embeds
in the corresponding balanced complete-bipartite expansion.  Passing through
the isolated reduction makes explicit that isolated graph vertices play no
role in the edge pattern. -/
noncomputable def isolatedExpansionEmbeddingCompleteBipartiteNN
    [Fintype V] (C : G.Coloring (Fin 2)) :
    (privateVertexExpansion G).isolatedReduction.Embedding
      (privateVertexExpansion
        (completeBipartiteNN.{u} (Fintype.card V))) :=
  (isolatedReductionEmbedding (privateVertexExpansion G)).trans
    (privateVertexExpansionEmbeddingOfCopy
      (SimpleGraph.copyCompleteBipartiteNN G C))

/-- **Finite bipartite reduction (manuscript Corollary 3.3).**

If every finite balanced complete-bipartite expansion `K_{n,n}^+` is
obligatory, then the private-vertex expansion of every finite two-colourable
graph is obligatory.  This theorem contains only the finite reduction; it
does not assert the infinitary theorem that the atoms themselves are
obligatory. -/
theorem privateVertexExpansion_isObligatory_of_completeBipartiteNN
    [Fintype V] (hG : G.Colorable 2)
    (hAtoms : ∀ n : ℕ,
      (privateVertexExpansion (completeBipartiteNN.{u} n)).IsObligatory) :
    (privateVertexExpansion G).IsObligatory := by
  classical
  obtain ⟨C⟩ := hG
  apply IsObligatory.of_isolatedReduction
  exact (hAtoms (Fintype.card V)).of_sourceEmbedding
    (isolatedExpansionEmbeddingCompleteBipartiteNN C)

end TripleSystem

/-! ### Upstream module `Erdos593/TripleSystem/ObligatoryConstructible.lean` -/

/-!
# Obligatory closure of the constructive class

This file packages the positive closure argument.  The infinitary content is
isolated in the hypothesis that the finite two-colourable expansion atoms are
obligatory; all remaining steps are the verified finite constructors.
-/

section

open scoped Cardinal

namespace TripleSystem

namespace Iso

variable {V E V' E' : Type w}
variable {F : TripleSystem V E} {F' : TripleSystem V' E'}

/-- An incidence isomorphism gives a non-induced embedding in its forward
direction. -/
def toEmbedding (f : Iso F F') : F.Embedding F' where
  vertex := f.vertexEquiv.toEmbedding
  edge := f.edgeEquiv
  map_edge := by
    intro e
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (f.map_inc_iff x e).mp hx
    · intro hy
      refine ⟨f.vertexEquiv.symm y, ?_, f.vertexEquiv.apply_symm_apply y⟩
      exact (f.map_inc_iff _ e).mpr (by simpa using hy)

end Iso

/-- Obligatory status is invariant under simultaneous relabelling of vertices
and edge indices. -/
theorem IsObligatory.ofIso {V E V' E' : Type w}
    {F : TripleSystem V E} {F' : TripleSystem V' E'}
    (hF : F.IsObligatory) (f : Iso F F') : F'.IsObligatory :=
  hF.of_sourceEmbedding f.symm.toEmbedding

/-- Every construction term carries finite vertex and edge-index types, even
though closure constructors do not expose those instances as parameters. -/
theorem Constructible.finiteTypes {V E : Type w} {F : TripleSystem V E}
    (hF : Constructible F) : Finite V ∧ Finite E := by
  induction hF with
  | ofEdgeless V =>
      exact ⟨inferInstance, inferInstance⟩
  | ofExpansion G hG =>
      classical
      let : Finite G.edgeSet :=
        Finite.of_injective Subtype.val Subtype.val_injective
      let : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
      exact ⟨inferInstance, inferInstance⟩
  | @disjointUnion V E W D F G hF hG ihF ihG =>
      classical
      let : Finite V := ihF.1
      let : Finite E := ihF.2
      let : Finite W := ihG.1
      let : Finite D := ihG.2
      let : Fintype V := Fintype.ofFinite V
      let : Fintype E := Fintype.ofFinite E
      let : Fintype W := Fintype.ofFinite W
      let : Fintype D := Fintype.ofFinite D
      exact ⟨inferInstance, inferInstance⟩
  | @amalgam V₀ E₀ V₁ E₁ F₀ F₁ h₀ h₁ r₀ r₁ ih₀ ih₁ =>
      classical
      let : Finite V₀ := ih₀.1
      let : Finite E₀ := ih₀.2
      let : Finite V₁ := ih₁.1
      let : Finite E₁ := ih₁.2
      let : Fintype V₀ := Fintype.ofFinite V₀
      let : Fintype E₀ := Fintype.ofFinite E₀
      let : Fintype V₁ := Fintype.ofFinite V₁
      let : Fintype E₁ := Fintype.ofFinite E₁
      let : Fintype (OnePointAmalgamation.Vertex r₀ r₁) :=
        OnePointAmalgamation.vertexFintype r₀ r₁
      exact ⟨inferInstance, inferInstance⟩
  | @ofIso V E V' E' F F' hF f ihF =>
      let : Finite V := ihF.1
      let : Finite E := ihF.2
      exact ⟨Finite.of_equiv V f.vertexEquiv,
        Finite.of_equiv E f.edgeEquiv⟩

/-- Every finite edgeless triple system is obligatory. -/
theorem edgeless_isObligatory (V : Type w) [Fintype V] :
    (edgeless V).IsObligatory := by
  classical
  intro W D _ H hH
  have hvertices : ℵ₀ ≤ #W :=
    hH.le.trans H.chromaticCardinal_le_mk_vertices
  let : Infinite W := Cardinal.aleph0_le_mk_iff.mp hvertices
  let vertexEmbedding : V ↪ W :=
    (Fintype.equivFin V).toEmbedding.trans
      (Fin.valEmbedding.trans (Infinite.natEmbedding W))
  refine ⟨{ vertex := vertexEmbedding, edge := ?_, map_edge := ?_ }⟩
  · intro e
    exact Empty.elim e.down
  · intro e
    exact Empty.elim e.down

/-- If every private-vertex expansion of a finite two-colourable graph is
obligatory, then every member of the finite constructive class is obligatory.
-/
theorem Constructible.isObligatory_of_expansions
    (hExpansion : ∀ {X : Type w} [Fintype X] (G : _root_.SimpleGraph X),
      G.Colorable 2 → (privateVertexExpansion G).IsObligatory)
    {V E : Type w} {F : TripleSystem V E} (hF : Constructible F) :
    F.IsObligatory := by
  induction hF with
  | ofEdgeless V =>
      exact edgeless_isObligatory V
  | ofExpansion G hG =>
      exact hExpansion G hG
  | @disjointUnion V E W D F G hF hG ihF ihG =>
      classical
      let : Finite V := hF.finiteTypes.1
      let : Finite E := hF.finiteTypes.2
      let : Finite W := hG.finiteTypes.1
      let : Finite D := hG.finiteTypes.2
      let : Fintype V := Fintype.ofFinite V
      let : Fintype E := Fintype.ofFinite E
      let : Fintype W := Fintype.ofFinite W
      let : Fintype D := Fintype.ofFinite D
      exact IsObligatory.disjointUnion F G ihF ihG
  | @amalgam V₀ E₀ V₁ E₁ F₀ F₁ h₀ h₁ r₀ r₁ ih₀ ih₁ =>
      classical
      let : Finite V₀ := h₀.finiteTypes.1
      let : Finite E₀ := h₀.finiteTypes.2
      let : Finite V₁ := h₁.finiteTypes.1
      let : Finite E₁ := h₁.finiteTypes.2
      let : Fintype V₀ := Fintype.ofFinite V₀
      let : Fintype E₀ := Fintype.ofFinite E₀
      let : Fintype V₁ := Fintype.ofFinite V₁
      let : Fintype E₁ := Fintype.ofFinite E₁
      exact IsObligatory.onePointAmalgamation ih₀ ih₁ r₀ r₁
  | ofIso hF f ihF =>
      exact ihF.ofIso f

/-- It is enough to establish obligatoriness for every balanced atom
`K_{n,n}⁺`: the finite bipartite reduction supplies the expansion hypothesis
needed by `Constructible.isObligatory_of_expansions`. -/
theorem Constructible.isObligatory_of_completeBipartiteNN
    (hAtoms : ∀ n : ℕ,
      (privateVertexExpansion (completeBipartiteNN.{w} n)).IsObligatory)
    {V E : Type w} {F : TripleSystem V E} (hF : Constructible F) :
    F.IsObligatory := by
  apply hF.isObligatory_of_expansions
  intro X _ G hG
  exact privateVertexExpansion_isObligatory_of_completeBipartiteNN hG hAtoms

/-- For the constructive closure theorem, the zero balanced atom is already
settled; it remains only to prove the positive balanced atoms obligatory. -/
theorem Constructible.isObligatory_of_positive_completeBipartiteNN
    (hAtoms : ∀ n : Nat, 0 < n →
      (privateVertexExpansion (completeBipartiteNN.{w} n)).IsObligatory)
    {V E : Type w} {F : TripleSystem V E} (hF : Constructible F) :
    F.IsObligatory := by
  apply hF.isObligatory_of_completeBipartiteNN
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact completeBipartiteExpansionAtom_zero_isObligatory
  · exact hAtoms n hn

end TripleSystem

end

/-! ### Upstream module `Erdos593/TripleSystem/ConstructiblePositiveObligatory.lean` -/

/-!
# Obligatory constructible triple systems

The all-parameter balanced complete-bipartite expansion atom theorem closes
the finite constructive closure argument: every constructible triple system
is obligatory.
-/

namespace TripleSystem

/-- Every finite constructible triple system is obligatory. -/
theorem Constructible.isObligatory
    {V E : Type u} {F : TripleSystem V E} (hF : Constructible F) :
    F.IsObligatory := by
  apply hF.isObligatory_of_positive_completeBipartiteNN
  intro n _
  simpa only [completeBipartiteExpansionAtom] using
    (completeBipartiteExpansionAtom_isObligatory.{u} n)

/-- A finite triple system whose isolated reduction is intrinsic is
obligatory. -/
theorem intrinsic_isolatedReduction_isObligatory
    {V E : Type u} (F : TripleSystem V E) [Finite V] [Finite E]
    (hF : F.isolatedReduction.Intrinsic) : F.IsObligatory := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let : Fintype E := Fintype.ofFinite E
  let : DecidableEq V := Classical.decEq V
  let : DecidableEq E := Classical.decEq E
  apply IsObligatory.of_isolatedReduction
  apply Constructible.isObligatory
  exact (BridgeBlock.isolatedReduction_constructible_iff_intrinsic F).mpr hF

end TripleSystem

/-! ### Upstream module `Erdos593/TripleSystem/SequenceLiftBaseFiberObligatory.lean` -/

/-!
# Obligatory linear sequence-lift base fibres

This is the fibre-local use of the established classical positive-atom theorem:
once a finite linear base fibre has a two-colourable canonical base-letter
subgraph, its private-vertex-expansion description makes it constructible and
hence obligatory.
-/

/-! ### Upstream module `Erdos593/TripleSystem/SequenceLiftBaseFiberAssembly.lean` -/

/-!
# Running assemblies of linear sequence-lift base fibres

The fibre-local constructibility theorem does not by itself permit a global
conclusion: distinct fibres can have interacting vertex supports.  This module
makes the missing finite gluing condition explicit.  A list is stored newest
first, and each new fibre must be edge-disjoint from the already assembled
tail and meet its total vertex support either in no point or in exactly one
point.  Under that condition, the general exact-restriction reconstruction API
assembles the local constructible pieces.
-/

namespace SequenceLift

variable {V : Type u} {G : _root_.SimpleGraph V}

/-- The geometric part of an auditable running assembly of base fibres.  The
list is newest first: the tail has already been assembled before the head is
attached.  The local constructibility requirement is supplied separately by
the linear, host-two-colourable fibre theorem. -/
def baseFiberAssemblyCompatible (S : Set (Edge G)) : List (Node G) → Prop
  | [] => True
  | q :: nodes =>
      baseFiberAssemblyCompatible S nodes ∧
      Disjoint
        (TripleSystem.edgePieceUnion (nodes.map (baseFiber S)))
        (baseFiber S q) ∧
      (Disjoint
          ((system G).edgeSupportSet
            (TripleSystem.edgePieceUnion (nodes.map (baseFiber S))))
          ((system G).edgeSupportSet (baseFiber S q)) ∨
        ∃ r : Point G,
          (system G).edgeSupportSet
              (TripleSystem.edgePieceUnion (nodes.map (baseFiber S))) ∩
            (system G).edgeSupportSet (baseFiber S q) = {r})

/-- Membership in a finite union of listed base fibres is exactly membership in
one fibre indexed by a node occurring in the list. -/
theorem mem_edgePieceUnion_baseFiberList
    (S : Set (Edge G)) (nodes : List (Node G)) {e : Edge G} :
    e ∈ TripleSystem.edgePieceUnion (nodes.map (baseFiber S)) ↔
      ∃ q, q ∈ nodes ∧ e ∈ baseFiber S q := by
  induction nodes with
  | nil =>
      simp [TripleSystem.edgePieceUnion]
  | cons q nodes ih =>
      change
        (e ∈ TripleSystem.edgePieceUnion (nodes.map (baseFiber S)) ∨
          e ∈ baseFiber S q) ↔ _
      constructor
      · rintro (he | he)
        · rcases ih.mp he with ⟨q', hq', heq'⟩
          exact ⟨q', List.mem_cons.mpr (Or.inr hq'), heq'⟩
        · exact ⟨q, List.mem_cons.mpr (Or.inl rfl), he⟩
      · rintro ⟨q', hq', he⟩
        rcases List.mem_cons.mp hq' with rfl | hq'
        · exact Or.inr he
        · exact Or.inl (ih.mpr ⟨q', hq', he⟩)

/-- A listed family of base fibres covers exactly the edge set S as soon as it
contains the canonical base node of every edge of S. -/
theorem edgePieceUnion_baseFiber_eq_of_baseNode_mem
    {S : Set (Edge G)} (nodes : List (Node G))
    (hcover : ∀ e, e ∈ S → baseNode e ∈ nodes) :
    TripleSystem.edgePieceUnion (nodes.map (baseFiber S)) = S := by
  ext e
  rw [mem_edgePieceUnion_baseFiberList]
  constructor
  · rintro ⟨q, hq, he⟩
    exact he.1
  · intro he
    exact ⟨baseNode e, hcover e he, ⟨he, rfl⟩⟩

end SequenceLift

/-! ### Upstream module `Erdos593/TripleSystem/SequenceLiftBaseFiberSupportRunningOrder.lean` -/

/-!
# Running support orders for sequence-lift base fibres

Pairwise linearity makes the support intersection of any two distinct base
fibres empty or a singleton.  To turn that pairwise fact into a running
assembly, the nonempty overlaps of a newly attached fibre with the already
assembled tail must all be the same intersection.  The recursive predicate
below records exactly that local coherence condition.
-/

namespace SequenceLift

variable {V : Type u} {G : _root_.SimpleGraph V}

/-- A list of base nodes is a coherent support running order when, at every
head `q`, all nonempty pairwise support intersections of `baseFiber S q` with
fibres in the already assembled tail are equal.  The list is newest first.

Together with the pairwise singleton-or-empty consequence of linearity, this
is the exact non-tautological condition ensuring that the head meets the
support of the whole tail in at most one point. -/
def baseFiberSupportTailOverlapCoherent
    (S : Set (Edge G)) : List (Node G) → Prop
  | [] => True
  | q :: nodes =>
      baseFiberSupportTailOverlapCoherent S nodes ∧
      ∀ u ∈ nodes, ∀ v ∈ nodes,
        (((system G).edgeSupportSet (baseFiber S q) ∩
          (system G).edgeSupportSet (baseFiber S u)).Nonempty) →
        (((system G).edgeSupportSet (baseFiber S q) ∩
          (system G).edgeSupportSet (baseFiber S v)).Nonempty) →
        ((system G).edgeSupportSet (baseFiber S q) ∩
          (system G).edgeSupportSet (baseFiber S u)) =
          ((system G).edgeSupportSet (baseFiber S q) ∩
            (system G).edgeSupportSet (baseFiber S v))

/-- Pairwise support linearity plus a noduplicated coherent support order
gives the exact recursive geometry required by `baseFiberAssemblyCompatible`.

No finiteness assumption on `S` is needed: the finite object is the supplied
list of base nodes. -/
theorem baseFiberAssemblyCompatible_of_linear_of_nodup_of_supportTailOverlapCoherent
    {S : Set (Edge G)} {nodes : List (Node G)}
    (hlinear : ((system G).edgeRestriction S).Linear)
    (hnodup : nodes.Nodup)
    (hcoherent : baseFiberSupportTailOverlapCoherent S nodes) :
    baseFiberAssemblyCompatible S nodes := by
  induction nodes with
  | nil =>
      trivial
  | cons q nodes ih =>
      rw [List.nodup_cons] at hnodup
      change baseFiberSupportTailOverlapCoherent S nodes ∧ _ at hcoherent
      rcases hcoherent with ⟨hcoherentTail, hcoherentHead⟩
      refine ⟨ih hnodup.2 hcoherentTail, ?_, ?_⟩
      · rw [Set.disjoint_left]
        intro e hePrevious heQ
        rcases (mem_edgePieceUnion_baseFiberList S nodes).mp hePrevious with
          ⟨u, hu, heU⟩
        have hqu : q ≠ u := by
          intro hq
          exact hnodup.1 (hq.symm ▸ hu)
        exact (Set.disjoint_left.mp (baseFiber_disjoint hqu)) heQ heU
      · by_cases hdisjoint : Disjoint
            ((system G).edgeSupportSet
              (TripleSystem.edgePieceUnion (nodes.map (baseFiber S))))
            ((system G).edgeSupportSet (baseFiber S q))
        · exact Or.inl hdisjoint
        · right
          rcases Set.not_disjoint_iff.mp hdisjoint with
            ⟨r, hrPrevious, hrQ⟩
          refine ⟨r, Set.Subset.antisymm ?_ ?_⟩
          · intro x hx
            rcases hx.1 with ⟨e, hePrevious, hxe⟩
            rcases (mem_edgePieceUnion_baseFiberList S nodes).mp hePrevious with
              ⟨u, hu, heU⟩
            have hxU :
                x ∈ (system G).edgeSupportSet (baseFiber S u) :=
              ⟨e, heU, hxe⟩
            rcases hrPrevious with ⟨f, hfPrevious, hrf⟩
            rcases (mem_edgePieceUnion_baseFiberList S nodes).mp hfPrevious with
              ⟨v, hv, hfV⟩
            have hrV :
                r ∈ (system G).edgeSupportSet (baseFiber S v) :=
              ⟨f, hfV, hrf⟩
            have hintersections :=
              hcoherentHead u hu v hv
                ⟨x, hx.2, hxU⟩ ⟨r, hrQ, hrV⟩
            have hqv : q ≠ v := by
              intro hqv
              exact hnodup.1 (hqv.symm ▸ hv)
            have hsubsingleton :=
              baseFiber_support_inter_subsingleton_of_linear hlinear hqv
            have hxV :
                x ∈ (system G).edgeSupportSet (baseFiber S q) ∩
                  (system G).edgeSupportSet (baseFiber S v) := by
              rw [← hintersections]
              exact ⟨hx.2, hxU⟩
            have hrV' :
                r ∈ (system G).edgeSupportSet (baseFiber S q) ∩
                  (system G).edgeSupportSet (baseFiber S v) :=
              ⟨hrQ, hrV⟩
            exact Set.mem_singleton_iff.mpr (hsubsingleton hxV hrV')
          · intro x hx
            have hxr : x = r := Set.mem_singleton_iff.mp hx
            simpa [hxr] using And.intro hrPrevious hrQ

end SequenceLift

/-! ### Upstream module `Erdos593/TripleSystem/SequenceLiftBaseFiberSupportIncidenceForestOrderBridge.lean` -/

/-!
# From incidence forests to coherent base-fibre orders

The generic bipartite incidence-forest ordering theorem removes a base fibre
only after pruning the point side to points shared by at least two remaining
fibres.  Here that order is transported to the sequence-lift base fibres.
Linearity upgrades the resulting statement that all shared points agree into
equality of the corresponding support intersections, which is exactly the
coherence hypothesis required by the running base-fibre assembly API.

The incidence-acyclicity hypothesis remains explicit.  In particular, this
module does not replace it by pairwise linearity or by acyclicity of the
stronger projected support-overlap graph.
-/

namespace SequenceLift

variable {V : Type u} {G : _root_.SimpleGraph V}

/-- Support points of a base fibre lie in the total support of the selected
family, so they can be used as vertices of the finite incidence graph. -/
theorem edgeSupportSet_baseFiber_subset
    (S : Set (Edge G)) (q : Node G) :
    (system G).edgeSupportSet (baseFiber S q) ⊆
      (system G).edgeSupportSet S := by
  rintro p ⟨e, he, hp⟩
  exact ⟨e, (baseFiber_subset S q) he, hp⟩

/-- Lift a support point of one base fibre to the active point-side carrier of
the incidence graph. -/
def activeBaseFiberSupportPointIndex_of_mem_baseFiberSupport
    {S : Set (Edge G)} {q : Node G} {p : Point G}
    (hp : p ∈ (system G).edgeSupportSet (baseFiber S q)) :
    activeBaseFiberSupportPointIndex S :=
  ⟨p, edgeSupportSet_baseFiber_subset S q hp⟩

@[simp]
theorem activeBaseFiberSupportPointIndex_of_mem_baseFiberSupport_val
    {S : Set (Edge G)} {q : Node G} {p : Point G}
    (hp : p ∈ (system G).edgeSupportSet (baseFiber S q)) :
    (activeBaseFiberSupportPointIndex_of_mem_baseFiberSupport hp).1 = p := rfl

/-- Under linearity, if the support intersections of a head fibre with two
distinct tail fibres both contain the same point, then those intersections
are equal. -/
theorem baseFiber_support_inter_eq_of_linear_of_ne_of_mem
    {S : Set (Edge G)} {q u v : Node G}
    (hlin : ((system G).edgeRestriction S).Linear)
    (hqu : q ≠ u) (hqv : q ≠ v)
    {p : Point G}
    (hpq : p ∈ (system G).edgeSupportSet (baseFiber S q))
    (hpu : p ∈ (system G).edgeSupportSet (baseFiber S u))
    (hpv : p ∈ (system G).edgeSupportSet (baseFiber S v)) :
    ((system G).edgeSupportSet (baseFiber S q) ∩
      (system G).edgeSupportSet (baseFiber S u)) =
      ((system G).edgeSupportSet (baseFiber S q) ∩
        (system G).edgeSupportSet (baseFiber S v)) := by
  apply Set.Subset.antisymm
  · intro x hx
    have hxp : x = p :=
      baseFiber_support_inter_subsingleton_of_linear hlin hqu hx ⟨hpq, hpu⟩
    subst x
    exact ⟨hpq, hpv⟩
  · intro x hx
    have hxp : x = p :=
      baseFiber_support_inter_subsingleton_of_linear hlin hqv hx ⟨hpq, hpv⟩
    subst x
    exact ⟨hpq, hpu⟩

/-- A generic dynamic incidence order of active base-fibre indices becomes a
coherent support-tail-overlap order of the corresponding base nodes. -/
theorem baseFiberSupportTailOverlapCoherent_of_bipartiteTailPointSubsingleton
    {S : Set (Edge G)} {qs : List (activeBaseNodeIndex S)}
    (hlin : ((system G).edgeRestriction S).Linear)
    (hnodup : qs.Nodup)
    (htail : SimpleGraph.bipartiteTailPointSubsingleton
      (fun (q : activeBaseNodeIndex S)
          (p : activeBaseFiberSupportPointIndex S) =>
        p.1 ∈ (system G).edgeSupportSet (baseFiber S q.1)) qs) :
    baseFiberSupportTailOverlapCoherent S (qs.map Subtype.val) := by
  induction qs with
  | nil =>
      simp [baseFiberSupportTailOverlapCoherent]
  | cons q qs ih =>
      rw [List.nodup_cons] at hnodup
      rcases htail with ⟨htail, hpoints⟩
      change baseFiberSupportTailOverlapCoherent S (qs.map Subtype.val) ∧
        ∀ u ∈ qs.map Subtype.val, ∀ v ∈ qs.map Subtype.val,
          (((system G).edgeSupportSet (baseFiber S q.1) ∩
            (system G).edgeSupportSet (baseFiber S u)).Nonempty) →
          (((system G).edgeSupportSet (baseFiber S q.1) ∩
            (system G).edgeSupportSet (baseFiber S v)).Nonempty) →
          ((system G).edgeSupportSet (baseFiber S q.1) ∩
            (system G).edgeSupportSet (baseFiber S u)) =
            ((system G).edgeSupportSet (baseFiber S q.1) ∩
              (system G).edgeSupportSet (baseFiber S v))
      refine ⟨ih hnodup.2 htail, ?_⟩
      intro u hu v hv hqu hqv
      obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hu
      obtain ⟨v', hv', rfl⟩ := List.mem_map.1 hv
      rcases hqu with ⟨p, hpq, hpu⟩
      rcases hqv with ⟨p', hpq', hpv⟩
      let pI : activeBaseFiberSupportPointIndex S :=
        activeBaseFiberSupportPointIndex_of_mem_baseFiberSupport hpq
      let pI' : activeBaseFiberSupportPointIndex S :=
        activeBaseFiberSupportPointIndex_of_mem_baseFiberSupport hpq'
      have hpIeq : pI = pI' := hpoints pI pI'
        (by simpa [pI] using hpq)
        (by simpa [pI'] using hpq')
        ⟨u', hu', by simpa [pI] using hpu⟩
        ⟨v', hv', by simpa [pI'] using hpv⟩
      have hpp' : p = p' := by
        simpa [pI, pI'] using congrArg Subtype.val hpIeq
      have hqu' : q.1 ≠ u'.1 := by
        intro hqeu
        apply hnodup.1
        have hqe : q = u' := Subtype.ext hqeu
        simpa [hqe] using hu'
      have hqv' : q.1 ≠ v'.1 := by
        intro hqev
        apply hnodup.1
        have hqe : q = v' := Subtype.ext hqev
        simpa [hqe] using hv'
      subst p'
      exact baseFiber_support_inter_eq_of_linear_of_ne_of_mem hlin hqu' hqv'
        hpq hpu hpv

/-- The sequence-lift incidence graph is the generic bipartite incidence graph
of base-fibre support membership. -/
theorem baseFiberSupportIncidenceGraph_eq_bipartiteIncidenceGraph
    (S : Set (Edge G)) :
    baseFiberSupportIncidenceGraph S =
      SimpleGraph.bipartiteIncidenceGraph
        (fun (q : activeBaseNodeIndex S)
            (p : activeBaseFiberSupportPointIndex S) =>
          p.1 ∈ (system G).edgeSupportSet (baseFiber S q.1)) := by
  ext x y
  rcases x with q | p <;> rcases y with r | s <;>
    simp [baseFiberSupportIncidenceGraph, SimpleGraph.bipartiteIncidenceGraph,
      SimpleGraph.fromRel_adj]

/-- A finite linear selected family with acyclic bipartite base-fibre support
incidence graph admits a noduplicated base-node cover with coherent support
intersections along its tail order. -/
theorem exists_baseFiberSupportTailOverlapCoherent_order_of_incidenceAcyclic
    {S : Set (Edge G)} (hS : S.Finite)
    (hlin : ((system G).edgeRestriction S).Linear)
    (hacyclic : (baseFiberSupportIncidenceGraph S).IsAcyclic) :
    ∃ nodes : List (Node G),
      nodes.Nodup ∧
        (∀ e, e ∈ S → baseNode e ∈ nodes) ∧
        baseFiberSupportTailOverlapCoherent S nodes := by
  classical
  let : Fintype (activeBaseNodeIndex S) := activeBaseNodeIndexFintype hS
  let : Fintype (activeBaseFiberSupportPointIndex S) :=
    activeBaseFiberSupportPointIndexFintype hS
  have hG :
      (SimpleGraph.bipartiteIncidenceGraph
        (fun (q : activeBaseNodeIndex S)
            (p : activeBaseFiberSupportPointIndex S) =>
          p.1 ∈ (system G).edgeSupportSet (baseFiber S q.1))).IsAcyclic := by
    rw [← baseFiberSupportIncidenceGraph_eq_bipartiteIncidenceGraph]
    exact hacyclic
  obtain ⟨qs, hnodup, hqs, htail⟩ :=
    hG.exists_finset_bipartiteTailPointSubsingletonOrder
      (fun (q : activeBaseNodeIndex S)
          (p : activeBaseFiberSupportPointIndex S) =>
        p.1 ∈ (system G).edgeSupportSet (baseFiber S q.1)) Finset.univ
  refine ⟨qs.map Subtype.val, hnodup.map Subtype.val_injective, ?_, ?_⟩
  · intro e he
    let q : activeBaseNodeIndex S := ⟨baseNode e, ⟨e, he, rfl⟩⟩
    have hqmemFinset : q ∈ qs.toFinset := by
      rw [hqs]
      exact Finset.mem_univ q
    have hqmem : q ∈ qs := List.mem_toFinset.mp hqmemFinset
    change q.1 ∈ qs.map Subtype.val
    exact List.mem_map_of_mem hqmem
  · exact baseFiberSupportTailOverlapCoherent_of_bipartiteTailPointSubsingleton
      hlin hnodup htail

/-- The incidence-forest order immediately provides the compatibility premise
for the existing recursive base-fibre assembly theorem. -/
theorem exists_baseFiberAssemblyCompatible_order_of_linear_of_incidenceAcyclic
    {S : Set (Edge G)} (hS : S.Finite)
    (hlin : ((system G).edgeRestriction S).Linear)
    (hacyclic : (baseFiberSupportIncidenceGraph S).IsAcyclic) :
    ∃ nodes : List (Node G),
      nodes.Nodup ∧
        (∀ e, e ∈ S → baseNode e ∈ nodes) ∧
        baseFiberAssemblyCompatible S nodes := by
  obtain ⟨nodes, hnodup, hcover, hcoherent⟩ :=
    exists_baseFiberSupportTailOverlapCoherent_order_of_incidenceAcyclic
      hS hlin hacyclic
  exact ⟨nodes, hnodup, hcover,
    baseFiberAssemblyCompatible_of_linear_of_nodup_of_supportTailOverlapCoherent
      hlin hnodup hcoherent⟩

end SequenceLift

/-! ### Upstream module `Erdos593/TripleSystem/SequenceLiftBaseFiberSupportRunningOrderEndpoints.lean` -/

/-!
# Constructible and obligatory endpoints for coherent base-fibre orders

The support-tail-overlap coherence condition is a genuinely additional global
ordering premise.  This module merely feeds its verified geometric consequence
into the existing N5 assembly endpoints; it does not claim that linearity or
the canonical active-base enumeration supplies that premise.
-/

/-! ### Upstream module `Erdos593/TripleSystem/SequenceLiftFiniteLiftGenerated.lean` -/

/-!
# Host-relative finite generation for linear sequence-lift restrictions

This module transports the exact finite base-fibre assembly machinery to the
host-relative `FiniteLiftGenerated` class.  Unlike the parallel
constructibility route, it records the factor map of each fibre's base-letter
graph into the ambient host and therefore does not require the host graph to
be two-colourable.

The assembly geometry remains explicit.  This file proves only the finite
linear base-fibre conclusion under a supplied compatible order; it makes no
claim that linearity alone provides such an order.
-/

namespace SequenceLift

variable {V : Type u} {G : _root_.SimpleGraph V}

/-- The geometric base-fibre compatibility predicate is precisely the generic
running-intersection geometry used by host-relative finite generation. -/
theorem baseFiberAssemblyCompatible.runningEdgeAssemblyGeometry
    {S : Set (Edge G)} :
    ∀ nodes : List (Node G),
      baseFiberAssemblyCompatible S nodes →
        TripleSystem.BridgeBlock.RunningEdgeAssemblyGeometry (system G)
          (nodes.map (baseFiber S)) := by
  intro nodes hcompatible
  induction nodes with
  | nil =>
      trivial
  | cons q nodes ih =>
      rcases hcompatible with ⟨htail, hEdges, hSupports⟩
      refine ⟨ih htail, ?_, ?_⟩
      · simpa [TripleSystem.edgePieceUnion] using hEdges
      · simpa [TripleSystem.edgePieceUnion] using hSupports

/-- A finite fibre of a linear sequence-lift restriction is generated by a
private-vertex expansion of a finite graph carrying its canonical non-induced
factor map into the ambient host. -/
theorem baseFiber_finiteLiftGenerated_of_linear
    {S : Set (Edge G)} (hS : S.Finite) (q : Node G)
    (hlinear : ((system G).edgeRestriction S).Linear) :
    TripleSystem.FiniteLiftGenerated G
      ((system G).edgeRestriction (baseFiber S q)) := by
  classical
  obtain ⟨inst, hfactor, hiso⟩ :=
    exists_fintype_baseFiberLetterSubgraphFactorExpansionIso_of_linear
      hS q hlinear
  let : Fintype
      (baseLetterSubgraph G (baseLetter '' baseFiber S q)).verts := inst
  rcases hfactor with ⟨factor⟩
  rcases hiso with ⟨iso⟩
  exact TripleSystem.FiniteLiftGenerated.ofIso
    (TripleSystem.FiniteLiftGenerated.ofExpansion G factor) iso

/-- A compatible finite assembly of linear base fibres gives a finite
host-relative generation certificate for the exact selected restriction.  The
cover equality is retained explicitly: it is a proved assembly premise rather
than an unproved global sequence-lift decomposition assertion. -/
theorem edgeRestriction_finiteLiftGenerated_of_linear_of_baseFiberAssembly
    {S : Set (Edge G)} (hS : S.Finite)
    (hlinear : ((system G).edgeRestriction S).Linear)
    (nodes : List (Node G))
    (hcover : TripleSystem.edgePieceUnion (nodes.map (baseFiber S)) = S)
    (hcompatible : baseFiberAssemblyCompatible S nodes) :
    TripleSystem.FiniteLiftGenerated G ((system G).edgeRestriction S) := by
  have hgeometry :
      TripleSystem.BridgeBlock.RunningEdgeAssemblyGeometry (system G)
        (nodes.map (baseFiber S)) :=
    baseFiberAssemblyCompatible.runningEdgeAssemblyGeometry nodes hcompatible
  have hgenerated :
      TripleSystem.FiniteLiftGenerated G
        ((system G).edgeRestriction
          (TripleSystem.edgePieceUnion (nodes.map (baseFiber S)))) :=
    TripleSystem.FiniteLiftGenerated.ofRunningEdgeAssemblyGeometry
      G (system G) (nodes.map (baseFiber S)) hgeometry (by
        intro T hT
        rw [List.mem_map] at hT
        rcases hT with ⟨q, _, rfl⟩
        exact baseFiber_finiteLiftGenerated_of_linear hS q hlinear)
  rw [hcover] at hgenerated
  exact hgenerated

end SequenceLift

/-! ### Upstream module `Erdos593/TripleSystem/SequenceLiftBaseFiberSupportIncidenceForestOrderEndpoints.lean` -/

/-!
# Endpoints from acyclic base-fibre support incidence graphs

The incidence-forest order bridge supplies both the compatible base-fibre
assembly needed for finite generation and the coherent running order needed by
the existing constructibility and obligatoriness endpoints.  The incidence
acyclicity hypothesis is deliberately explicit here.
-/

namespace SequenceLift

variable {V : Type u} {G : _root_.SimpleGraph V}

/-- A finite linear selected family whose base-fibre support incidence graph is
acyclic is host-relatively finitely generated. -/
theorem edgeRestriction_finiteLiftGenerated_of_linear_of_incidenceAcyclic
    {S : Set (Edge G)} (hS : S.Finite)
    (hlinear : ((system G).edgeRestriction S).Linear)
    (hacyclic : (baseFiberSupportIncidenceGraph S).IsAcyclic) :
    TripleSystem.FiniteLiftGenerated G ((system G).edgeRestriction S) := by
  obtain ⟨nodes, _, hcover, hcompatible⟩ :=
    exists_baseFiberAssemblyCompatible_order_of_linear_of_incidenceAcyclic
      hS hlinear hacyclic
  exact edgeRestriction_finiteLiftGenerated_of_linear_of_baseFiberAssembly
    hS hlinear nodes
    (edgePieceUnion_baseFiber_eq_of_baseNode_mem nodes hcover)
    hcompatible

end SequenceLift

/-! ### Upstream module `Erdos593/TripleSystem/FiniteLiftGeneratedConstructible.lean` -/

/-!
# Positive consequences of host-relative finite generation

This module turns host-relative finite generation into the existing positive
consequences when the ambient host graph is two-colourable.  The only local
input at a graph-factor atom is its explicit adjacency-preserving factor map
into the host; colourability pulls back along that map.
-/

/-! ### Upstream module `Erdos593/TripleSystem/SequenceLiftBaseFiberSupportIncidenceAcyclicEndpoints.lean` -/

/-!
# Unconditional endpoints for finite linear sequence-lift restrictions

The incidence-acyclicity theorem turns the verified conditional incidence
endpoints into unconditional finite-linear endpoints.  The structural
finite-generation result has no host-colourability premise; the constructible
and obligatory consequences retain the explicit two-colourability condition.
-/

namespace SequenceLift

variable {V : Type u} {G : _root_.SimpleGraph V}

/-- Every finite linear selected restriction is host-relatively finitely
generated. -/
theorem edgeRestriction_finiteLiftGenerated_of_linear
    {S : Set (Edge G)} (hS : S.Finite)
    (hlinear : ((system G).edgeRestriction S).Linear) :
    TripleSystem.FiniteLiftGenerated G ((system G).edgeRestriction S) := by
  exact edgeRestriction_finiteLiftGenerated_of_linear_of_incidenceAcyclic
    hS hlinear
    (baseFiberSupportIncidenceGraph_isAcyclic_of_finite_linear hS hlinear)

end SequenceLift

/-! ### Upstream module `Erdos593/Graph/OddClosedWalk.lean` -/

/-!
# Bounded cycle parity

An odd closed walk always contains an odd simple cycle no longer than the
walk.  This file records the bounded form needed for girth arguments.
-/

namespace SimpleGraph

variable {V : Type u}

/-- If every simple cycle of length at most `m` is even, then every closed
walk of length at most `m` is even. -/
theorem closedWalk_even_of_cycles_even_up_to
    (G : _root_.SimpleGraph V) (m : ℕ)
    (hcycle : ∀ ⦃v : V⦄ (c : G.Walk v v),
      c.IsCycle → c.length ≤ m → Even c.length) :
    ∀ ⦃v : V⦄ (w : G.Walk v v), w.length ≤ m → Even w.length := by
  intro v w hw
  induction hn : w.length using Nat.strongRec generalizing v with
  | ind n ih =>
    by_cases hc : w.IsCycle
    · simpa only [hn] using hcycle w hc hw
    by_cases hs : 3 ≤ w.length
    · have hnp : ¬ w.tail.IsPath := by
        intro hp
        exact hc
          (_root_.SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
            ⟨hp, hs⟩)
      cases w with
      | nil => simp at hs
      | @cons _ x _ hadj p =>
        have hnp' : ¬ p.IsPath := by
          simpa using hnp
        rw [_root_.SimpleGraph.Walk.isPath_iff_isSubwalk_imp_nil] at hnp'
        push Not at hnp'
        obtain ⟨z, q, hqsub, hqnil⟩ := hnp'
        obtain ⟨r₁, r₂, hp⟩ := hqsub
        let r : G.Walk v v := (r₁.append r₂).cons hadj
        have hlen :
            (_root_.SimpleGraph.Walk.cons hadj p).length =
              q.length + r.length := by
          simp [r, hp, _root_.SimpleGraph.Walk.length_append]
          omega
        have hq_lt :
            q.length < (_root_.SimpleGraph.Walk.cons hadj p).length := by
          simp only [_root_.SimpleGraph.Walk.length_cons]
          simp [hp, _root_.SimpleGraph.Walk.length_append]
          omega
        have hr_lt :
            r.length < (_root_.SimpleGraph.Walk.cons hadj p).length := by
          have hqpos : 0 < q.length :=
            Nat.pos_of_ne_zero
              (fun hzero =>
                hqnil
                  (_root_.SimpleGraph.Walk.length_eq_zero_iff.mp hzero))
          omega
        have hq_le : q.length ≤ m := by omega
        have hr_le : r.length ≤ m := by omega
        have hqeven : Even q.length :=
          ih q.length (by simpa only [hn] using hq_lt) q hq_le rfl
        have hreven : Even r.length :=
          ih r.length (by simpa only [hn] using hr_lt) r hr_le rfl
        rw [← hn, hlen]
        exact hqeven.add hreven
    · have hne1 : w.length ≠ 1 := by
        intro hwlen
        exact G.loopless.irrefl v (w.adj_of_length_eq_one hwlen)
      have hnsmall : n = 0 ∨ n = 2 := by omega
      rcases hnsmall with rfl | rfl <;> simp

/-- Equivalently, the absence of a short odd simple cycle rules out a short
odd closed walk. -/
theorem no_odd_closedWalk_up_to_of_no_odd_cycle_up_to
    (G : _root_.SimpleGraph V) (m : ℕ)
    (hcycle : ∀ ⦃v : V⦄ (c : G.Walk v v),
      c.IsCycle → c.length ≤ m → ¬ Odd c.length) :
    ∀ ⦃v : V⦄ (w : G.Walk v v), w.length ≤ m → ¬ Odd w.length := by
  intro v w hw hodd
  have heven : Even w.length :=
    closedWalk_even_of_cycles_even_up_to G m
      (fun _ c hc hcm => Nat.not_odd_iff_even.mp (hcycle c hc hcm)) w hw
  exact Nat.not_even_iff_odd.mpr hodd heven

end SimpleGraph

/-! ### Upstream module `Erdos593/TripleSystem/FiniteLiftGeneratedBergeCycleTrace.lean` -/

/-!
# Berge-cycle traces in a host graph

A finite lift is assembled from private-vertex expansions of finite graph
factors.  A Levi cycle in such an expansion contracts to a closed walk in the
factor graph, with exactly half the length.  `BergeCycleTraceTo` records only
this information.  In particular, the host walk need not be a cycle: keeping
closed walks here avoids an unnecessary cycle-extraction argument during the
structural induction.
-/

namespace TripleSystem

variable {V : Type u}

/-- Every Berge cycle of `K` contracts to a closed walk in `G` of exactly half
its Levi length. -/
def BergeCycleTraceTo (G : _root_.SimpleGraph V) (K : TripleSystem X I) : Prop :=
  ∀ ⦃z : X ⊕ I⦄ (c : K.levi.Walk z z), c.IsCycle →
    ∃ (v : V) (q : G.Walk v v), c.length = 2 * q.length

namespace BergeCycleTraceTo

/-- A bounded odd-closed-walk exclusion in the host blocks odd Berge cycles
whose Levi length is at most twice the host cutoff. -/
theorem evenBergeCycles_up_to
    (G : _root_.SimpleGraph V) {K : TripleSystem X I}
    (htrace : BergeCycleTraceTo G K) (m : ℕ)
    (hodd : ∀ ⦃v : V⦄ (q : G.Walk v v), q.length ≤ m → ¬ Odd q.length) :
    ∀ ⦃z : X ⊕ I⦄ (c : K.levi.Walk z z), c.IsCycle →
      c.length ≤ 2 * m → 4 ∣ c.length := by
  intro z c hc hclen
  obtain ⟨v, q, hlen⟩ := htrace c hc
  have hqle : q.length ≤ m := by omega
  have hqeven : Even q.length := Nat.not_odd_iff_even.mp (hodd q hqle)
  obtain ⟨k, hk⟩ := hqeven
  use k
  omega

/-- An edgeless triple system has no Berge cycle, so its trace property is
vacuous. -/
theorem edgeless (G : _root_.SimpleGraph V) (X : Type w) :
    BergeCycleTraceTo G (TripleSystem.edgeless X) := by
  intro z c hc
  cases c with
  | nil => exact (hc.not_nil (by simp)).elim
  | @cons _ y _ h p =>
      rcases z with x | e
      · rcases y with y | e
        · exact (TripleSystem.not_levi_adj_point_point
            (TripleSystem.edgeless X) h).elim
        · exact e.down.elim
      · exact e.down.elim

/-- A private-vertex expansion carrying a non-induced factor into `G` has the
host trace property. -/
theorem privateVertexExpansion_of_nonInducedFactor
    (G : _root_.SimpleGraph V) {X : Type w}
    {J : _root_.SimpleGraph X}
    (f : Erdos593.SimpleGraph.NonInducedFactor J G) :
    BergeCycleTraceTo G (privateVertexExpansion J) := by
  classical
  intro z c hc
  obtain ⟨x, hx⟩ : ∃ x : X,
      Sum.inl (PrivateVertexExpansion.core J x) ∈ c.support := by
    rcases z with (x | e) | e
    · exact ⟨x, c.start_mem_support⟩
    · exact (privateVertex_not_mem_cycle_support J c hc e
        c.start_mem_support).elim
    · obtain ⟨y, hy, hey⟩ :=
        _root_.SimpleGraph.adj_of_mem_walk_support c hc.not_nil
          c.start_mem_support
      rcases y with (x | d) | d
      · exact ⟨x, hy⟩
      · exact (privateVertex_not_mem_cycle_support J c hc d hy).elim
      · exact (not_levi_adj_edge_edge (privateVertexExpansion J) hey).elim
  let d := c.rotate (Sum.inl (PrivateVertexExpansion.core J x)) hx
  have hdcycle : d.IsCycle := hc.rotate hx
  have hdprivate : ∀ e : PrivateVertexExpansion.Edge J,
      Sum.inl (PrivateVertexExpansion.privateVertex J e) ∉ d.support := by
    intro e he
    apply privateVertex_not_mem_cycle_support J c hc e
    exact (c.mem_support_rotate_iff
      (Sum.inl (PrivateVertexExpansion.core J x)) hx).mp he
  obtain ⟨q, hq⟩ :=
    exists_graph_walk_of_privateVertexExpansion_walk J d hdcycle.isTrail
      hdprivate
  refine ⟨f.vertex x, f.mapWalk q, ?_⟩
  dsimp only [d] at hq
  simp only [_root_.SimpleGraph.Walk.length_rotate] at hq
  simpa using hq

/-- The trace property is preserved by disjoint union. -/
theorem disjointUnion
    (G : _root_.SimpleGraph V)
    (F : TripleSystem X I) (H : TripleSystem Y J)
    (hF : BergeCycleTraceTo G F) (hH : BergeCycleTraceTo G H) :
    BergeCycleTraceTo G (F.disjointUnion H) := by
  intro z c hc
  let e := disjointUnionLeviIso F H
  let c' := c.map e.toHom
  have hc' : c'.IsCycle := hc.map e.injective
  have hlength : c'.length = c.length :=
    _root_.SimpleGraph.Walk.length_map e.toHom c
  have left
      {z' : X ⊕ I}
      (d : (F.levi ⊕g H.levi).Walk (.inl z') (.inl z'))
      (hd : d.IsCycle) :
      ∃ (v : V) (q : G.Walk v v), d.length = 2 * q.length := by
    obtain ⟨zF, dF, hdF, hdlength⟩ :=
      exists_cycle_of_sum_inl F.levi H.levi d hd
    obtain ⟨v, q, hq⟩ := hF dF hdF
    exact ⟨v, q, hdlength.trans hq⟩
  have right
      {z' : Y ⊕ J}
      (d : (F.levi ⊕g H.levi).Walk (.inr z') (.inr z'))
      (hd : d.IsCycle) :
      ∃ (v : V) (q : G.Walk v v), d.length = 2 * q.length := by
    obtain ⟨zH, dH, hdH, hdlength⟩ :=
      exists_cycle_of_sum_inr F.levi H.levi d hd
    obtain ⟨v, q, hq⟩ := hH dH hdH
    exact ⟨v, q, hdlength.trans hq⟩
  rcases z with (x | y) | (i | j)
  · obtain ⟨v, q, hq⟩ := left c' hc'
    exact ⟨v, q, hlength.symm.trans hq⟩
  · obtain ⟨v, q, hq⟩ := right c' hc'
    exact ⟨v, q, hlength.symm.trans hq⟩
  · obtain ⟨v, q, hq⟩ := left c' hc'
    exact ⟨v, q, hlength.symm.trans hq⟩
  · obtain ⟨v, q, hq⟩ := right c' hc'
    exact ⟨v, q, hlength.symm.trans hq⟩

/-- The trace property is preserved by one-point amalgamation. -/
theorem amalgam
    (G : _root_.SimpleGraph V)
    (F₀ : TripleSystem X₀ I₀) (F₁ : TripleSystem X₁ I₁)
    (r₀ : X₀) (r₁ : X₁)
    (h₀ : BergeCycleTraceTo G F₀) (h₁ : BergeCycleTraceTo G F₁) :
    BergeCycleTraceTo G (OnePointAmalgamation.amalgam F₀ F₁ r₀ r₁) := by
  intro z c hc
  let f₀ := OnePointAmalgamation.leftLeviEmbedding F₀ F₁ r₀ r₁
  let f₁ := OnePointAmalgamation.rightLeviEmbedding F₀ F₁ r₀ r₁
  let A : Set (OnePointAmalgamation.Vertex r₀ r₁ ⊕
      OnePointAmalgamation.Edge I₀ I₁) := Set.range f₀
  let B : Set (OnePointAmalgamation.Vertex r₀ r₁ ⊕
      OnePointAmalgamation.Edge I₀ I₁) := Set.range f₁
  let root : OnePointAmalgamation.Vertex r₀ r₁ ⊕
      OnePointAmalgamation.Edge I₀ I₁ :=
    .inl (OnePointAmalgamation.left r₀ r₁ r₀)
  have hrootA : root ∈ A := by
    exact ⟨.inl r₀, rfl⟩
  have hrootB : root ∈ B := by
    refine ⟨.inl r₁, ?_⟩
    exact congrArg Sum.inl (OnePointAmalgamation.root_eq r₀ r₁).symm
  have hinter : A ∩ B ⊆ {root} := by
    rintro w ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
    rcases a with x | e <;> rcases b with y | f
    · replace hb : (Sum.inl (OnePointAmalgamation.right r₀ r₁ y) : OnePointAmalgamation.Vertex r₀ r₁ ⊕ OnePointAmalgamation.Edge I₀ I₁) = .inl (OnePointAmalgamation.left r₀ r₁ x) := hb
      change (Sum.inl (OnePointAmalgamation.left r₀ r₁ x) : OnePointAmalgamation.Vertex r₀ r₁ ⊕ OnePointAmalgamation.Edge I₀ I₁) = .inl (OnePointAmalgamation.left r₀ r₁ r₀)
      simp at hb ⊢
      aesop
    · replace hb : (Sum.inr (.inr f) : OnePointAmalgamation.Vertex r₀ r₁ ⊕ OnePointAmalgamation.Edge I₀ I₁) = .inl (OnePointAmalgamation.left r₀ r₁ x) := hb
      simp at hb
    · replace hb : (Sum.inl (OnePointAmalgamation.right r₀ r₁ y) : OnePointAmalgamation.Vertex r₀ r₁ ⊕ OnePointAmalgamation.Edge I₀ I₁) = .inr (.inl e) := hb
      simp at hb
    · replace hb : (Sum.inr (.inr f) : OnePointAmalgamation.Vertex r₀ r₁ ⊕ OnePointAmalgamation.Edge I₀ I₁) = .inr (.inl e) := hb
      simp at hb
  have hadj : ∀ ⦃a b⦄,
      (OnePointAmalgamation.amalgam F₀ F₁ r₀ r₁).levi.Adj a b →
      (a ∈ A ∧ b ∈ A) ∨ (a ∈ B ∧ b ∈ B) := by
    intro a b hab
    rcases a with q | (e | e)
    · rcases b with q' | (f | f)
      · exact ((OnePointAmalgamation.amalgam F₀ F₁ r₀ r₁).not_levi_adj_point_point
          hab).elim
      · have hi := (OnePointAmalgamation.amalgam F₀ F₁ r₀ r₁).levi_adj_point_edge.mp
          hab
        change q ∈ OnePointAmalgamation.left r₀ r₁ '' F₀.edgeSet f at hi
        rcases hi with ⟨x, hx, rfl⟩
        exact Or.inl ⟨⟨.inl x, rfl⟩, ⟨.inr f, rfl⟩⟩
      · have hi := (OnePointAmalgamation.amalgam F₀ F₁ r₀ r₁).levi_adj_point_edge.mp
          hab
        change q ∈ OnePointAmalgamation.right r₀ r₁ '' F₁.edgeSet f at hi
        rcases hi with ⟨y, hy, rfl⟩
        exact Or.inr ⟨⟨.inl y, rfl⟩, ⟨.inr f, rfl⟩⟩
    · rcases b with q' | (f | f)
      · have hi := (OnePointAmalgamation.amalgam F₀ F₁ r₀ r₁).levi_adj_edge_point.mp
          hab
        change q' ∈ OnePointAmalgamation.left r₀ r₁ '' F₀.edgeSet e at hi
        rcases hi with ⟨x, hx, rfl⟩
        exact Or.inl ⟨⟨.inr e, rfl⟩, ⟨.inl x, rfl⟩⟩
      · exact ((OnePointAmalgamation.amalgam F₀ F₁ r₀ r₁).not_levi_adj_edge_edge
          hab).elim
      · exact ((OnePointAmalgamation.amalgam F₀ F₁ r₀ r₁).not_levi_adj_edge_edge
          hab).elim
    · rcases b with q' | (f | f)
      · have hi := (OnePointAmalgamation.amalgam F₀ F₁ r₀ r₁).levi_adj_edge_point.mp
          hab
        change q' ∈ OnePointAmalgamation.right r₀ r₁ '' F₁.edgeSet e at hi
        rcases hi with ⟨y, hy, rfl⟩
        exact Or.inr ⟨⟨.inr e, rfl⟩, ⟨.inl y, rfl⟩⟩
      · exact ((OnePointAmalgamation.amalgam F₀ F₁ r₀ r₁).not_levi_adj_edge_edge
          hab).elim
      · exact ((OnePointAmalgamation.amalgam F₀ F₁ r₀ r₁).not_levi_adj_edge_edge
          hab).elim
  rcases OnePointAmalgamation.cycle_support_in_one_of_two_sets
      (OnePointAmalgamation.amalgam F₀ F₁ r₀ r₁).levi A B root
      hrootA hrootB hinter hadj c hc with hsupp | hsupp
  · obtain ⟨x, d, hd, hlength⟩ :=
      OnePointAmalgamation.cycle_lifts_through_embedding f₀ c hc hsupp
    obtain ⟨v, q, hq⟩ := h₀ d hd
    exact ⟨v, q, hlength.trans hq⟩
  · obtain ⟨y, d, hd, hlength⟩ :=
      OnePointAmalgamation.cycle_lifts_through_embedding f₁ c hc hsupp
    obtain ⟨v, q, hq⟩ := h₁ d hd
    exact ⟨v, q, hlength.trans hq⟩

/-- The trace property is invariant under relabelling of the triple system. -/
theorem ofIso
    (G : _root_.SimpleGraph V)
    {F : TripleSystem X I} {H : TripleSystem Y J}
    (hF : BergeCycleTraceTo G F) (f : TripleSystem.Iso F H) :
    BergeCycleTraceTo G H := by
  intro z c hc
  let e := TripleSystem.Iso.leviIso f
  let d := c.map e.symm.toHom
  have hd : d.IsCycle := hc.map e.symm.injective
  obtain ⟨v, q, hq⟩ := hF d hd
  refine ⟨v, q, ?_⟩
  have hlength : d.length = c.length :=
    _root_.SimpleGraph.Walk.length_map e.symm.toHom c
  exact hlength.symm.trans hq

end BergeCycleTraceTo

namespace FiniteLiftGenerated

/-- Every system generated by finite host-factor expansions has a
length-preserving Berge-cycle trace in the host graph. -/
theorem bergeCycleTraceTo
    (G : _root_.SimpleGraph V)
    {X I : Type w} {K : TripleSystem X I}
    (hK : FiniteLiftGenerated G K) :
    BergeCycleTraceTo G K := by
  induction hK with
  | ofEdgeless X =>
      exact BergeCycleTraceTo.edgeless G X
  | ofFactorExpansion f =>
      exact BergeCycleTraceTo.privateVertexExpansion_of_nonInducedFactor G f
  | disjointUnion hF hH ihF ihH =>
      exact BergeCycleTraceTo.disjointUnion G _ _ ihF ihH
  | amalgam hF hH x y ihF ihH =>
      exact BergeCycleTraceTo.amalgam G _ _ x y ihF ihH
  | ofIso hF f ihF =>
      exact BergeCycleTraceTo.ofIso G ihF f

end FiniteLiftGenerated

end TripleSystem

/-! ### Upstream module `Erdos593/TripleSystem/SequenceLiftEmbeddedSourceEndpoints.lean` -/

/-!
# Endpoints for finite linear sources embedded in a sequence lift

The finite-linear endpoint for a selected restriction is transported back to
an arbitrary finite source through the exact image restriction of an embedding.
The transport deliberately passes through the isolated reduction: that is the
object for which `FiniteLiftGenerated` is invariant under the exact image
isomorphism.

The source and the sequence lift share a universe here because the existing
`FiniteLiftGenerated.ofIso` API is same-universe.  A heterogeneous-universe
wrapper, if needed, should be introduced separately via an explicit `ULift`
transport rather than hidden in this endpoint.
-/

namespace SequenceLift

variable {V : Type u} {G : _root_.SimpleGraph V}
variable {X I : Type u} {F : TripleSystem X I}

/-- The isolated reduction of a finite linear source embedded in a sequence
lift is finitely lift-generated by the host graph. -/
theorem isolatedReduction_finiteLiftGenerated_of_linear_of_embedding
    [Fintype I]
    (f : F.Embedding (system G)) (hlinear : F.Linear) :
    TripleSystem.FiniteLiftGenerated G F.isolatedReduction := by
  have htrace :=
    TripleSystem.Embedding.finiteLinear_isolatedReduction_imageTrace f hlinear
  exact TripleSystem.FiniteLiftGenerated.ofIso
    (edgeRestriction_finiteLiftGenerated_of_linear htrace.1 htrace.2.1)
    (Classical.choice htrace.2.2).symm

end SequenceLift

/-! ### Upstream module `Erdos593/TripleSystem/SequenceLiftEmbeddedSourceBridge.lean` -/

/-!
# Bridge obstruction for finite linear sources embedded in a sequence lift

The finite lift-generation endpoint already gives the isolated reduction of a
finite linear embedded source. The generic finite-lift bridge invariant then
turns that into the structural bridge-at-every-edge witness used by the
classical classification obstruction side.
-/

namespace SequenceLift

variable {V : Type u} {G : _root_.SimpleGraph V}
variable {X I : Type u} {F : TripleSystem X I}

/-- The isolated reduction of a finite linear source embedded in a sequence
lift has a Levi bridge incident to every hyperedge. -/
theorem isolatedReduction_bridgeAtEveryEdge_of_linear_of_embedding
    [Fintype I]
    (f : F.Embedding (system G)) (hlinear : F.Linear) :
    F.isolatedReduction.BridgeAtEveryEdge := by
  exact TripleSystem.FiniteLiftGenerated.bridgeAtEveryEdge G
    (isolatedReduction_finiteLiftGenerated_of_linear_of_embedding f hlinear)

/-- A finite linear source whose isolated reduction has no Levi bridge
incident to some hyperedge cannot embed into a sequence lift. -/
theorem not_nonempty_embedding_of_not_isolatedReduction_bridgeAtEveryEdge
    [Fintype I]
    (hlinear : F.Linear)
    (hno : Not F.isolatedReduction.BridgeAtEveryEdge) :
    Not (Nonempty (F.Embedding (system G))) := by
  intro h
  cases h with
  | intro f =>
      exact hno (isolatedReduction_bridgeAtEveryEdge_of_linear_of_embedding f hlinear)

end SequenceLift

/-! ### Upstream module `Erdos593/TripleSystem/SequenceLiftChromatic.lean` -/

/-!
# Chromatic lower bound for the one-apex sequence lift

A proper countable colouring of the lift would recursively select an
`ω₁`-long branch.  The common colours of the selected base edges must be
pairwise distinct, giving an injection of `ω₁` into a countable type.
-/

section

open scoped Cardinal Ordinal

namespace SequenceLift

variable {V : Type u} {G : _root_.SimpleGraph V}

/-- A graph edge monochromatic in the fibre over one sequence node. -/
structure MonoEdgeAt (c : Point G → ℕ) (q : Node G) where
  x : V
  y : V
  adj : G.Adj x y
  color_eq : c (q, x) = c (q, y)

theorem nonempty_monoEdgeAt
    (hG : ¬ Nonempty (G.Coloring ℕ))
    (c : Point G → ℕ) (q : Node G) :
    Nonempty (MonoEdgeAt c q) := by
  by_contra hmono
  apply hG
  refine ⟨_root_.SimpleGraph.Coloring.mk (fun x ↦ c (q, x)) ?_⟩
  intro x y hxy hcolor
  exact hmono ⟨⟨x, y, hxy, hcolor⟩⟩

noncomputable def chosenMonoEdge
    (hG : ¬ Nonempty (G.Coloring ℕ))
    (c : Point G → ℕ) (q : Node G) : MonoEdgeAt c q :=
  Classical.choice (nonempty_monoEdgeAt hG c q)

/-- The sequence lift of an uncountably chromatic graph has no proper
`ℕ`-colouring. -/
theorem not_isProperColoring_nat
    (hG : ¬ Nonempty (G.Coloring ℕ))
    (c : Point G → ℕ) :
    ¬ (system G).IsProperColoring c := by
  intro hc
  let M : (q : Node G) → MonoEdgeAt c q :=
    fun q ↦ chosenMonoEdge hG c q
  let pick : Node G → Alphabet G := fun q ↦ edgeLetter (M q).adj
  let a : Index → Alphabet G := branchLetter pick
  let q : Index → Node G := branchNode a
  let k : Index → ℕ := fun α ↦ c (q α, (M (q α)).x)
  have hk_lt : ∀ {α β : Index}, α < β → k α ≠ k β := by
    intro α β hαβ hk
    have ha : a α = edgeLetter (M (q α)).adj := by
      simpa [a, q, pick] using branchLetter_eq pick α
    have hext : (q α).ExtendsBy (edgeLetter (M (q α)).adj) (q β) := by
      rw [← ha]
      exact branchNode_extendsBy a hαβ
    let e : Edge G :=
      mkEdge (q α) (q β) (M (q α)).x (M (q α)).y
        (M (q β)).x (M (q α)).adj hext
    rcases hc e with ⟨p, hp, p', hp', hne⟩
    have hmono : ∀ {w : Point G}, (system G).Inc w e → c w = k α := by
      intro w hw
      change (system G).Inc w
        (mkEdge (q α) (q β) (M (q α)).x (M (q α)).y
          (M (q β)).x (M (q α)).adj hext) at hw
      rcases inc_mkEdge_iff.mp hw with h | h | h
      · subst w
        rfl
      · subst w
        exact (M (q α)).color_eq.symm
      · subst w
        exact hk.symm
    exact hne ((hmono hp).trans (hmono hp').symm)
  have hk_injective : Function.Injective k := by
    intro α β hab
    rcases lt_trichotomy α β with hlt | heq | hgt
    · exact (hk_lt hlt hab).elim
    · exact heq
    · exact (hk_lt hgt hab.symm).elim
  let ku : Index → ULift.{u} ℕ := fun α ↦ ULift.up (k α)
  have hku_injective : Function.Injective ku :=
    fun α β h ↦ hk_injective (congrArg ULift.down h)
  have hcard : #(Index : Type u) ≤ #(ULift.{u} ℕ) :=
    Cardinal.mk_le_of_injective hku_injective
  have haleph : (ℵ₁ : Cardinal.{u}) ≤ (ℵ₀ : Cardinal.{u}) := by
    simp [Index] at hcard
  exact Cardinal.aleph0_lt_aleph_one.2 haleph

/-- Lemma 6.2: if the graph has no countable proper colouring, neither does its
one-apex lift, expressed as the exact chromatic-cardinal inequality used by
obligatoriness. -/
theorem aleph0_lt_chromaticCardinal
    (hG : ¬ Nonempty (G.Coloring ℕ)) :
    ℵ₀ < (system G).chromaticCardinal := by
  by_contra hnot
  have hle : (system G).chromaticCardinal ≤ ℵ₀ := le_of_not_gt hnot
  have hle' : (system G).chromaticCardinal ≤ #(ULift.{u} ℕ) := by
    simpa using hle
  obtain ⟨c, hc⟩ :=
    ((system G).chromaticCardinal_le_mk_iff (C := ULift.{u} ℕ)).mp hle'
  let d : Point G → ℕ := fun p ↦ (c p).down
  apply not_isProperColoring_nat hG d
  intro e
  rcases hc e with ⟨x, hx, y, hy, hxy⟩
  refine ⟨x, hx, y, hy, ?_⟩
  intro hdown
  apply hxy
  exact ULift.ext hdown

end SequenceLift

end

/-! ### Upstream module `Erdos593/TripleSystem/SequenceLiftMissingBridgeObstruction.lean` -/

/-!
# Missing-bridge obstruction in the sequence lift

A finite linear source whose isolated reduction is missing an incident Levi
bridge cannot be obligatory: the one-apex sequence lift of any graph without
a countable colouring is an uncountably chromatic witness which avoids it.
-/

namespace SequenceLift

variable {V : Type u} {G : _root_.SimpleGraph V}
variable {X I : Type u} {F : TripleSystem X I}

/-- A missing Levi bridge in the isolated reduction of a finite linear source
is witnessed against obligatoriness by the uncountably chromatic sequence
lift. -/
theorem not_isObligatory_of_linear_of_not_isolatedReduction_bridgeAtEveryEdge
    [Fintype I]
    (hG : ¬ Nonempty (G.Coloring ℕ))
    (hlinear : F.Linear)
    (hno : ¬ F.isolatedReduction.BridgeAtEveryEdge) :
    ¬ F.IsObligatory := by
  classical
  intro hF
  exact not_nonempty_embedding_of_not_isolatedReduction_bridgeAtEveryEdge
    hlinear hno
    (hF _ _ (system G) (aleph0_lt_chromaticCardinal hG))

end SequenceLift

/-! ### Upstream module `Erdos593/TripleSystem/SequenceLiftMissingBridgeUnconditional.lean` -/

/-!
# Unconditional missing-bridge obstruction

The complete graph on a universe lift of the Erdős--Rado carrier has no
proper colouring by natural numbers.  It therefore supplies a concrete host
for the sequence-lift obstruction: a finite linear triple system whose
isolated reduction misses an incident Levi bridge is not obligatory.
-/

section

open scoped Cardinal

namespace SequenceLift

/-- A universe-polymorphic copy of the fixed Erdős--Rado carrier. -/
abbrev MissingBridgeHostVertex : Type u :=
  ULift.{u} TripleSystem.TriangleHost.ErdosRadoCarrier

/-- The complete graph used as the concrete sequence-lift host. -/
abbrev missingBridgeHost : _root_.SimpleGraph MissingBridgeHostVertex.{u} :=
  _root_.SimpleGraph.completeGraph MissingBridgeHostVertex.{u}

/-- The complete graph on the lifted Erdős--Rado carrier has no proper
colouring by natural numbers. -/
theorem not_nonempty_coloring_missingBridgeHost :
    ¬ Nonempty (missingBridgeHost.{u}.Coloring ℕ) := by
  rintro ⟨C⟩
  have hC : Function.Injective C := by
    simpa only [Function.comp_id] using
      C.injective_comp_of_pairwise_adj (f := id) (by
        intro x y hxy
        simpa using hxy)
  let colorLift : MissingBridgeHostVertex.{u} → ULift.{u} ℕ :=
    fun x ↦ ULift.up (C x)
  have hcolorLift : Function.Injective colorLift := by
    intro x y hxy
    exact hC (congrArg ULift.down hxy)
  have hcard : Cardinal.mk MissingBridgeHostVertex.{u} ≤
      Cardinal.mk (ULift.{u} ℕ) :=
    Cardinal.mk_le_of_injective hcolorLift
  have hcard' : Order.succ (Cardinal.continuum : Cardinal.{u}) ≤ ℵ₀ := by
    simpa [MissingBridgeHostVertex,
      TripleSystem.TriangleHost.mk_erdosRadoCarrier, Cardinal.mk_nat] using hcard
  have hsucc_le_continuum :
      Order.succ (Cardinal.continuum : Cardinal.{u}) ≤ Cardinal.continuum :=
    hcard'.trans Cardinal.aleph0_le_continuum
  exact (Order.lt_succ (Cardinal.continuum : Cardinal.{u})).2
    hsucc_le_continuum

end SequenceLift

namespace TripleSystem

variable {X I : Type u}

/-- A finite linear triple system whose isolated reduction misses an incident
Levi bridge is not obligatory. -/
theorem not_isObligatory_of_linear_of_not_isolatedReduction_bridgeAtEveryEdge
    (F : TripleSystem X I) [Fintype I]
    (hlinear : F.Linear)
    (hno : ¬ F.isolatedReduction.BridgeAtEveryEdge) :
    ¬ F.IsObligatory := by
  exact SequenceLift.not_isObligatory_of_linear_of_not_isolatedReduction_bridgeAtEveryEdge
    (G := SequenceLift.missingBridgeHost.{u})
    SequenceLift.not_nonempty_coloring_missingBridgeHost.{u} hlinear hno

end TripleSystem

end

/-! ### Upstream module `Erdos593/Graph/ShiftGraph.lean` -/

/-!
# Finite shift graphs

This module begins the explicit large-odd-girth avoidance construction used in
Erdős Problem 593.  Vertices are strictly increasing finite tuples in a linear
order.  Two tuples are joined when one is obtained by shifting the other one
place along a common increasing tuple of length one greater.
-/

namespace ShiftGraph

variable (κ : Type u) [LinearOrder κ]

/-- A strictly increasing tuple of length `r`. -/
abbrev Tuple (r : ℕ) := {f : Fin r → κ // StrictMono f}

/-- The directed one-place shift relation. -/
def Shift {r : ℕ} (x y : Tuple κ r) : Prop :=
  ∃ z : Tuple κ (r + 1),
    (∀ i : Fin r, x.1 i = z.1 i.castSucc) ∧
    (∀ i : Fin r, y.1 i = z.1 i.succ)

/-- The undirected shift graph on increasing `r`-tuples. -/
def graph (r : ℕ) : _root_.SimpleGraph (Tuple κ r) :=
  _root_.SimpleGraph.fromRel (Shift κ)

/-
A directed shift of a nonempty tuple changes the tuple.
-/
theorem ne_of_shift {r : ℕ} (hr : 0 < r) {x y : Tuple κ r}
    (h : Shift κ x y) : x ≠ y := by
  obtain ⟨ z, hx, hy ⟩ := h;
  contrapose! hr;
  rcases r with ( _ | r ) <;> simp_all +decide [ Fin.forall_fin_succ, StrictMono ];
  exact absurd hx.1 ( ne_of_gt ( z.2 ( by simp +decide ) ) )

/-
Every displayed directed shift of a nonempty tuple is an edge of the
undirected shift graph.
-/
theorem adj_of_shift {r : ℕ} (hr : 0 < r) {x y : Tuple κ r}
    (h : Shift κ x y) : (graph κ r).Adj x y := by
  -- Apply the hypothesis `h_ne` to the assumption `a`.
  apply (ne_of_shift κ hr h) |> fun h_ne => by tauto;

/-
For positive tuple length, adjacency in a shift graph is exactly a shift
in one of the two directions.
-/
theorem adj_iff_shift_or_shift {r : ℕ} (hr : 0 < r) {x y : Tuple κ r} :
    (graph κ r).Adj x y ↔ Shift κ x y ∨ Shift κ y x := by
  simp +decide [ graph ];
  rintro ( h | h ) <;> [ exact ne_of_shift κ hr h; exact ne_of_shift κ hr h |> Ne.symm ]

/-
The first shift graph is the complete graph on increasing one-tuples.
-/
theorem graph_one_eq_completeGraph :
    graph κ 1 = _root_.SimpleGraph.completeGraph (Tuple κ 1) := by
  ext x y;
  simp +decide [ graph, SimpleGraph.fromRel_adj ];
  intro hxy; cases lt_or_gt_of_ne ( show x.1 0 ≠ y.1 0 from by contrapose! hxy; ext i; fin_cases i; aesop ) <;> [ left; right ] <;> use ⟨ Fin.cons ( if x.1 0 < y.1 0 then x.1 0 else y.1 0 ) ( if x.1 0 < y.1 0 then y.1 else x.1 ), ?_ ⟩ <;> simp +decide [ *, Fin.forall_fin_succ ] ;
  · simp +decide [ StrictMono, Fin.forall_fin_succ ];
    assumption;
  · grind;
  · simp +decide [ *, StrictMono, Fin.forall_fin_succ ];
    split_ifs <;> simp_all +decide [ lt_asymm ]

end ShiftGraph

/-! ### Upstream module `Erdos593/Graph/ShiftGraphChromatic.lean` -/

/-!
# Chromatic growth of finite shift graphs

This file proves the standard Erdős--Rado coloring descent for finite shift
graphs.  A coloring of the shift graph on `(r + 1)`-tuples induces a coloring
of the graph on `r`-tuples whose colors are sets of old colors.  Iterating the
construction reduces to the complete graph on increasing one-tuples.
-/

section

open scoped Cardinal

namespace ShiftGraph

variable {κ : Type u} [LinearOrder κ]

/-- Delete the last entry of an increasing tuple. -/
def init {r : ℕ} (z : Tuple κ (r + 1)) : Tuple κ r :=
  ⟨fun i ↦ z.1 i.castSucc, z.2.comp Fin.strictMono_castSucc⟩

/-- Delete the first entry of an increasing tuple. -/
def tail {r : ℕ} (z : Tuple κ (r + 1)) : Tuple κ r :=
  ⟨fun i ↦ z.1 i.succ, z.2.comp Fin.strictMono_succ⟩

theorem shift_iff_exists_init_tail {r : ℕ} {x y : Tuple κ r} :
    Shift κ x y ↔ ∃ z : Tuple κ (r + 1), init z = x ∧ tail z = y := by
  constructor
  · rintro ⟨z, hx, hy⟩
    refine ⟨z, Subtype.ext ?_, Subtype.ext ?_⟩
    · funext i
      exact (hx i).symm
    · funext i
      exact (hy i).symm
  · rintro ⟨z, rfl, rfl⟩
    exact ⟨z, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Glue two overlapping nonempty windows into one longer tuple. -/
def glue {r : ℕ} (hr : 0 < r) (z w : Tuple κ (r + 1))
    (h : tail z = init w) : Tuple κ (r + 2) :=
  ⟨Fin.cons (z.1 0) w.1, by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · have hz := (Fin.strictMono_iff_lt_succ.mp z.2) (⟨0, hr⟩ : Fin r)
      have hover := congrArg (fun q : Tuple κ r ↦ q.1 (⟨0, hr⟩ : Fin r)) h
      simpa [tail, init] using hz.trans_eq hover
    · simpa using (Fin.strictMono_iff_lt_succ.mp w.2) j⟩

@[simp]
theorem init_glue {r : ℕ} (hr : 0 < r) (z w : Tuple κ (r + 1))
    (h : tail z = init w) : init (glue hr z w h) = z := by
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rfl
  · have hover := congrArg (fun q : Tuple κ r ↦ q.1 j) h
    simpa [glue, tail, init] using hover.symm

@[simp]
theorem tail_glue {r : ℕ} (hr : 0 < r) (z w : Tuple κ (r + 1))
    (h : tail z = init w) : tail (glue hr z w h) = w := by
  apply Subtype.ext
  funext i
  rfl

theorem shift_of_tail_eq_init {r : ℕ} (hr : 0 < r) {z w : Tuple κ (r + 1)}
    (h : tail z = init w) : Shift κ z w := by
  exact (shift_iff_exists_init_tail).2 ⟨glue hr z w h, init_glue hr z w h, tail_glue hr z w h⟩

/-- The colors occurring among one-step right extensions of a tuple. -/
def extensionColors {C : Type v} {r : ℕ}
    (c : (graph κ (r + 1)).Coloring C) (x : Tuple κ r) : Set C :=
  {a | ∃ z : Tuple κ (r + 1), init z = x ∧ c z = a}

theorem extensionColors_ne_of_shift {C : Type v} {r : ℕ} (hr : 0 < r)
    (c : (graph κ (r + 1)).Coloring C) {x y : Tuple κ r} (hxy : Shift κ x y) :
    extensionColors c x ≠ extensionColors c y := by
  obtain ⟨z, hz_init, hz_tail⟩ := (shift_iff_exists_init_tail).1 hxy
  intro heq
  have hz_mem : c z ∈ extensionColors c x := ⟨z, hz_init, rfl⟩
  rw [heq] at hz_mem
  obtain ⟨w, hw_init, hcw⟩ := hz_mem
  have hzw : Shift κ z w := shift_of_tail_eq_init hr (hz_tail.trans hw_init.symm)
  exact c.valid (adj_of_shift κ (Nat.succ_pos r) hzw) hcw.symm

/-- A coloring of the `(r+1)`-shift graph induces a coloring of the `r`-shift
graph by sets of colors. -/
noncomputable def lowerColoring {C : Type v} {r : ℕ} (hr : 0 < r)
    (c : (graph κ (r + 1)).Coloring C) : (graph κ r).Coloring (Set C) :=
  SimpleGraph.Coloring.mk (extensionColors c) fun {x y} hxy ↦ by
    rw [adj_iff_shift_or_shift κ hr] at hxy
    rcases hxy with hxy | hyx
    · exact extensionColors_ne_of_shift hr c hxy
    · exact (extensionColors_ne_of_shift hr c hyx).symm

/-- A coloring of the one-dimensional shift graph is injective, since that
shift graph is complete. -/
theorem coloring_one_injective {C : Type v}
    (c : (graph κ 1).Coloring C) : Function.Injective c := by
  intro x y hxy
  by_contra hne
  exact c.valid (by rw [graph_one_eq_completeGraph]; simpa) hxy

/-- The type obtained by iterating the powerset operation `n` times. -/
def IteratedSet (C : Type v) : ℕ → Type v
  | 0 => C
  | n + 1 => IteratedSet (Set C) n

/-- Iterating coloring descent reaches the complete one-dimensional shift
graph, with an iterated powerset as color type. -/
noncomputable def lowerToOne {C : Type v} :
    ∀ n : ℕ, (graph κ (n + 1)).Coloring C →
      (graph κ 1).Coloring (IteratedSet C n)
  | 0, c => c
  | n + 1, c => lowerToOne n (lowerColoring (Nat.succ_pos n) c)

/-- Moving one successor outside the iterated-powerset definition. -/
theorem iteratedSet_succ (C : Type v) (n : ℕ) :
    IteratedSet C (n + 1) = Set (IteratedSet C n) := by
  induction n generalizing C with
  | zero => rfl
  | succ n ih => simpa only [IteratedSet] using ih (Set C)

/-- The cardinality of the `n`-fold powerset of `ℕ` is `ℶ_n`. -/
theorem mk_iteratedSet_nat (n : ℕ) :
    #(IteratedSet ℕ n) = ℶ_ (n : Ordinal) := by
  induction n with
  | zero => simp [IteratedSet, Cardinal.beth_zero]
  | succ n ih =>
    rw [iteratedSet_succ, Cardinal.mk_set, ih, ← Cardinal.beth_succ]
    change ℶ_ ((n : Ordinal) + 1) = ℶ_ (((n + 1 : ℕ) : Ordinal))
    rw [Nat.cast_add_one]

/-- Increasing one-tuples are canonically equivalent to their entries. -/
def tupleOneEquiv : Tuple κ 1 ≃ κ where
  toFun x := x.1 0
  invFun x := ⟨fun _ => x, by simp [StrictMono]⟩
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl

/-- If `κ` is larger than `ℶ_(r-1)`, the `r`th shift graph admits no coloring
by natural numbers. -/
theorem not_nonempty_coloring_nat_of_beth_lt {r : ℕ} (hr : 0 < r)
    (hκ : ℶ_ ((r - 1 : ℕ) : Ordinal) < #κ) :
    ¬ Nonempty ((graph κ r).Coloring ℕ) := by
  rintro ⟨c⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  have hinj : Function.Injective (lowerToOne n c) := coloring_one_injective _
  have hle0 := Cardinal.lift_mk_le_lift_mk_of_injective hinj
  have hle : #κ ≤ ℶ_ (n : Ordinal) := by
    rw [mk_iteratedSet_nat, Cardinal.lift_beth, Ordinal.lift_natCast] at hle0
    simpa only [Cardinal.lift_uzero, Cardinal.mk_congr tupleOneEquiv] using hle0
  rw [Nat.succ_sub_one] at hκ
  exact (not_lt_of_ge hle) hκ

end ShiftGraph

end

/-! ### Upstream module `Erdos593/Graph/ShiftGraphOddGirth.lean` -/

/-!
# Odd girth of finite shift graphs

The shift graph on increasing `r`-tuples has no odd cycle shorter than
`2 * r + 1`.  The proof rotates a cycle to a tuple whose first coordinate is
minimal.  Both incident edges then point away from that tuple.  After deleting
those two edges, projection to the first `r - 1` coordinates gives an odd
closed walk two edges shorter in the lower-dimensional shift graph.
-/

namespace ShiftGraph

variable (κ : Type u) [LinearOrder κ]

/-- Delete the last coordinate of a nonempty increasing tuple. -/
def initTuple {r : ℕ} (x : Tuple κ (r + 1)) : Tuple κ r :=
  ⟨fun i => x.1 i.castSucc, fun _ _ hij => x.2 (Fin.castSucc_lt_castSucc_iff.mpr hij)⟩

/-- A shift of nonempty tuples strictly increases the first coordinate. -/
theorem first_lt_first_of_shift {r : ℕ} {x y : Tuple κ (r + 1)}
    (h : Shift κ x y) : x.1 0 < y.1 0 := by
  obtain ⟨z, hx, hy⟩ := h
  rw [hx 0, hy 0]
  exact z.2 (by simp)

/-- Prefix projection respects a directed shift, provided the projected tuple
is still nonempty. -/
theorem shift_prefix {r : ℕ} (_hr : 0 < r) {x y : Tuple κ (r + 1)}
    (h : Shift κ x y) : Shift κ (initTuple κ x) (initTuple κ y) := by
  obtain ⟨z, hx, hy⟩ := h
  refine ⟨x, ?_, ?_⟩
  · intro i
    rfl
  · intro i
    change y.1 i.castSucc = x.1 i.succ
    rw [hy i.castSucc, hx i.succ]
    rfl

/-- Prefix projection is a graph homomorphism between consecutive positive
shift graphs. -/
def prefixHom {r : ℕ} (hr : 0 < r) : graph κ (r + 1) →g graph κ r where
  toFun := initTuple κ
  map_rel' := by
    intro x y hxy
    rw [adj_iff_shift_or_shift κ (Nat.succ_pos r)] at hxy
    rw [adj_iff_shift_or_shift κ hr]
    exact hxy.imp (shift_prefix κ hr) (shift_prefix κ hr)

/-- Two outward shifts from the same tuple have the same prefix. -/
theorem prefix_eq_of_shift_of_shift {r : ℕ} {x y z : Tuple κ (r + 1)}
    (hxy : Shift κ x y) (hxz : Shift κ x z) : initTuple κ y = initTuple κ z := by
  obtain ⟨w, hxw, hyw⟩ := hxy
  obtain ⟨w', hxw', hzw'⟩ := hxz
  ext i
  change y.1 i.castSucc = z.1 i.castSucc
  rw [hyw i.castSucc, hzw' i.castSucc]
  have hi : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
  rw [hi, ← hxw i.succ, ← hxw' i.succ]

/-- Every odd simple cycle in the shift graph on increasing `r`-tuples has
length at least `2 * r + 1`. -/
theorem odd_cycle_length_ge :
    ∀ (r : ℕ) {v : Tuple κ r} (c : (graph κ r).Walk v v),
      c.IsCycle → Odd c.length → 2 * r + 1 ≤ c.length := by
  intro r
  induction r with
  | zero =>
      intro v c hc _
      exact Nat.le_trans (by omega) hc.three_le_length
  | succ r ih =>
      intro v c hc hodd
      by_cases hr : r = 0
      · subst r
        exact hc.three_le_length
      · have hrpos : 0 < r := Nat.pos_of_ne_zero hr
        by_contra hbound
        have hclt : c.length < 2 * (r + 1) + 1 := by omega
        classical
        obtain ⟨x, hxc, hxmin⟩ :=
          Finset.exists_min_image c.support.toFinset (fun t => t.1 0)
            (by simp)
        have hxsupp : x ∈ c.support := by simpa using hxc
        let d := c.rotate x hxsupp
        have hdcycle : d.IsCycle := hc.rotate hxsupp
        have hdlen : d.length = c.length := c.length_rotate x hxsupp
        have hmin : ∀ y ∈ d.support, x.1 0 ≤ y.1 0 := by
          intro y hy
          apply hxmin y
          simpa [d, c.mem_support_rotate_iff x hxsupp] using hy
        have hdnotnil : ¬ d.Nil := hdcycle.not_nil
        let y := d.snd
        let p := d.tail
        have hpnotnil : ¬ p.Nil := by
          intro hp
          have hpzero : p.length = 0 :=
            SimpleGraph.Walk.length_eq_zero_iff.mpr hp
          have htail := d.length_tail_add_one hdnotnil
          have hthree := hdcycle.three_le_length
          simp only [p] at hpzero
          omega
        have hadj : (graph κ (r + 1)).Adj x y := by
          simpa [y, d] using d.adj_snd hdnotnil
        have hxy : Shift κ x y := by
          rw [adj_iff_shift_or_shift κ (Nat.succ_pos r)] at hadj
          rcases hadj with hxy | hyx
          · exact hxy
          · have hylt := first_lt_first_of_shift κ hyx
            have hy_mem : y ∈ d.support := by
              exact List.mem_of_mem_tail (by simpa [y, p] using d.snd_mem_tail_support hdnotnil)
            have hymin : x.1 0 ≤ y.1 0 := hmin y hy_mem
            exact (not_lt_of_ge hymin hylt).elim
        have hxp : Shift κ x p.penultimate := by
          have hadj' := p.adj_penultimate hpnotnil
          rw [adj_iff_shift_or_shift κ (Nat.succ_pos r)] at hadj'
          rcases hadj' with hpx | hxp
          · have hplt := first_lt_first_of_shift κ hpx
            have hp_mem_p : p.penultimate ∈ p.support :=
              List.mem_of_mem_dropLast (p.penultimate_mem_dropLast_support hpnotnil)
            have hp_mem_d : p.penultimate ∈ d.support := by
              apply List.mem_of_mem_tail
              rw [← d.support_tail_of_not_nil hdnotnil]
              simpa [p] using hp_mem_p
            have hpmin : x.1 0 ≤ p.penultimate.1 0 := hmin _ hp_mem_d
            exact (not_lt_of_ge hpmin hplt).elim
          · exact hxp
        have hpref : initTuple κ y = initTuple κ p.penultimate :=
          prefix_eq_of_shift_of_shift κ hxy hxp
        let q : (graph κ r).Walk (initTuple κ y) (initTuple κ y) :=
          (p.dropLast.map (prefixHom κ hrpos)).copy rfl hpref.symm
        have hqlen : q.length = c.length - 2 := by
          have htail : p.length + 1 = d.length := d.length_tail_add_one hdnotnil
          have hq : q.length = p.length - 1 := by
            refine ((p.dropLast.map (prefixHom κ hrpos)).length_copy rfl hpref.symm).trans ?_
            rw [SimpleGraph.Walk.length_map, SimpleGraph.Walk.length_dropLast]
          omega
        have hqodd : Odd q.length := by
          obtain ⟨k, hk⟩ := hodd
          refine ⟨k - 1, ?_⟩
          rw [hqlen]
          have := hc.three_le_length
          omega
        exact (Erdos593.SimpleGraph.no_odd_closedWalk_up_to_of_no_odd_cycle_up_to
          (graph κ r) (2 * r)
          (fun {_} e he hle heodd => by
            have := ih e he heodd
            omega)
          q (by rw [hqlen]; omega)) hqodd

/-- Bounded formulation of the odd-girth estimate. -/
theorem no_odd_cycle_up_to {r m : ℕ} (hm : m < 2 * r + 1) :
    ∀ ⦃v : Tuple κ r⦄ (c : (graph κ r).Walk v v),
      c.IsCycle → c.length ≤ m → ¬ Odd c.length := by
  intro v c hc hcm hodd
  have := odd_cycle_length_ge κ r c hc hodd
  omega

/-- Consequently, no odd closed walk has length below the odd-girth bound. -/
theorem no_odd_closedWalk_up_to {r m : ℕ} (hm : m < 2 * r + 1) :
    ∀ ⦃v : Tuple κ r⦄ (w : (graph κ r).Walk v v),
      w.length ≤ m → ¬ Odd w.length :=
  Erdos593.SimpleGraph.no_odd_closedWalk_up_to_of_no_odd_cycle_up_to
    (graph κ r) m (no_odd_cycle_up_to κ hm)

end ShiftGraph

/-! ### Upstream module `Erdos593/Graph/ShiftGraphHost.lean` -/

/-!
# High-chromatic host graphs with controlled odd closed walks

This packages the two shift-graph estimates into a single reusable host.
-/

section

open scoped Cardinal

namespace ShiftGraph

/-- A canonical well-order whose cardinality is the successor of the beth
number needed for the `r`-dimensional coloring obstruction. -/
def HostOrder (r : ℕ) : Type u :=
  (Order.succ (ℶ_ ((r - 1 : ℕ) : Ordinal.{u}))).ord.ToType

noncomputable instance (r : ℕ) : LinearOrder (HostOrder r) :=
  inferInstanceAs (LinearOrder (Order.succ (ℶ_ ((r - 1 : ℕ) : Ordinal.{u}))).ord.ToType)

/-- The canonical host graph for an odd-closed-walk cutoff `m`. -/
noncomputable def hostGraph (m : ℕ) : SimpleGraph (Tuple (HostOrder (m + 1)) (m + 1)) :=
  graph (HostOrder (m + 1)) (m + 1)

/-- The canonical host has no odd closed walk of length at most `m`. -/
theorem hostGraph_no_odd_closedWalk_up_to (m : ℕ) :
    ∀ ⦃v⦄ (w : (hostGraph m).Walk v v), w.length ≤ m → ¬ Odd w.length := by
  exact no_odd_closedWalk_up_to (HostOrder (m + 1)) (by omega)

/-- The canonical host has no coloring by natural numbers. -/
theorem hostGraph_not_nonempty_coloring_nat (m : ℕ) :
    ¬ Nonempty ((hostGraph m).Coloring ℕ) := by
  apply not_nonempty_coloring_nat_of_beth_lt (Nat.succ_pos m)
  simp only [HostOrder, Cardinal.mk_ord_toType]
  exact Order.lt_succ _

end ShiftGraph

end

/-! ### Upstream module `Erdos593/TripleSystem/ShiftGraphBergeObstruction.lean` -/

/-!
# Odd Berge-cycle obstruction from shift-graph hosts
-/

namespace SequenceLift

variable {X I : Type u} {F : TripleSystem X I}

/-- A specified odd Berge cycle in the isolated reduction prevents embedding
into the corresponding shift-graph sequence lift. -/
theorem not_nonempty_embedding_shiftHost_of_oddBergeCycle
    [Fintype I] (hlinear : F.Linear)
    {z : F.NonIsolatedPoint ⊕ I}
    (c : F.isolatedReduction.levi.Walk z z) (hc : c.IsCycle)
    (hodd : ¬ 4 ∣ c.length) :
    ¬ Nonempty (F.Embedding (system (ShiftGraph.hostGraph.{u} c.length))) := by
  rintro ⟨f⟩
  have hgenerated :=
    isolatedReduction_finiteLiftGenerated_of_linear_of_embedding f hlinear
  have htrace := TripleSystem.FiniteLiftGenerated.bergeCycleTraceTo
    (ShiftGraph.hostGraph.{u} c.length) hgenerated
  have heven := TripleSystem.BergeCycleTraceTo.evenBergeCycles_up_to
    (ShiftGraph.hostGraph.{u} c.length) htrace c.length
    (ShiftGraph.hostGraph_no_odd_closedWalk_up_to c.length)
    c hc (by omega)
  exact hodd heven

/-- A finite linear triple system whose isolated reduction has an odd Berge
cycle is not obligatory. -/
theorem not_isObligatory_of_linear_of_not_isolatedReduction_evenBergeCycles_shiftHost
    (F : TripleSystem X I) [Fintype I]
    (hlinear : F.Linear)
    (hno : ¬ F.isolatedReduction.EvenBergeCycles) :
    ¬ F.IsObligatory := by
  classical
  rw [TripleSystem.EvenBergeCycles] at hno
  push Not at hno
  obtain ⟨z, c, hc, hodd⟩ := hno
  intro hF
  have hembedding := hF _ _
    (system (ShiftGraph.hostGraph.{u} c.length))
    (aleph0_lt_chromaticCardinal
      (ShiftGraph.hostGraph_not_nonempty_coloring_nat c.length))
  exact not_nonempty_embedding_shiftHost_of_oddBergeCycle hlinear c hc hodd
    hembedding

end SequenceLift

/-! ### Upstream module `Erdos593/TripleSystem/ObligatoryClassification.lean` -/

/-!
# Finite obligatory triple-system classification

The theorem is deliberately stated through the isolated reduction.
-/

namespace TripleSystem

/-- A finite triple system is obligatory exactly when its isolated reduction
satisfies the intrinsic structural conditions. -/
theorem isObligatory_iff_isolatedReduction_intrinsic
    {V E : Type u} (F : TripleSystem V E) [Fintype V] [Fintype E] :
    F.IsObligatory ↔ F.isolatedReduction.Intrinsic := by
  constructor
  · intro hF
    have hlinear : F.Linear := by
      by_contra hn
      exact (not_isObligatory_of_not_linear F hn) hF
    refine ⟨F.isolatedReduction_linear hlinear, ?_, ?_⟩
    · by_contra hbridge
      exact (not_isObligatory_of_linear_of_not_isolatedReduction_bridgeAtEveryEdge
        F hlinear hbridge) hF
    · by_contra hberge
      exact (SequenceLift.not_isObligatory_of_linear_of_not_isolatedReduction_evenBergeCycles_shiftHost
        F hlinear hberge) hF
  · exact intrinsic_isolatedReduction_isObligatory F

end TripleSystem

/-! ### Upstream module `Solution.lean` -/

/-!
The imported development proves
`Erdos593.TripleSystem.isObligatory_iff_isolatedReduction_intrinsic`.
Comparator checks it against the Mathlib-only declaration in `Challenge.lean`.
-/

universe uu in
/-- Erdős Problem 593: a finite 3-uniform hypergraph `F` appears in every 3-uniform hypergraph of
uncountable chromatic number if and only if, after deleting isolated vertices, any two distinct edges
share at most one vertex, every edge-node of the point-edge incidence graph is incident with a bridge
of that graph, and every Berge cycle has even length. -/
theorem erdos_593 {V E : Type uu} (F : TripleSystem V E) [Fintype V] [Fintype E] :
    F.IsObligatory ↔ F.isolatedReduction.Linear ∧ F.isolatedReduction.BridgeAtEveryEdge ∧
      F.isolatedReduction.EvenBergeCycles :=
  F.isObligatory_iff_isolatedReduction_intrinsic

#print axioms erdos_593
-- 'Erdos593.erdos_593' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos593
