import Mathlib

namespace Erdos842

/-
# Erdős Problem 842

Let $G$ be a graph on $3n$ vertices formed by taking $n$ vertex disjoint triangles and adding a
Hamiltonian cycle (with all new edges) between these vertices. Does $G$ have chromatic number at
most $3$?

The answer is **yes**, by Fleischner and Stiebitz: `erdos_842` proves it.

Formalised in `plby/lean-proofs` (`src/latest/ErdosProblems/Erdos842.lean`), with Codex and GPT-5.6
Sol as formal authors; the 16 modules forming its import closure are flattened here in dependency
order, with the upstream trust-base print lines and trailing `alias` removed. No mathematical
content is changed.

Declarations that `erdos_842` does not depend on have been removed.
-/
universe u v

/-! ### Upstream module `ErdosProblems/Erdos842/AlonTarsi.lean` -/

/-!
# The Alon--Tarsi step for Erdős Problem 842

This file isolates the algebraic part of the cycle-plus-triangles argument.  An
edge occurrence has a tail and a head; distinct occurrences are deliberately
not quotiented, so the construction also applies when a Hamiltonian-cycle edge
coincides with a triangle edge.

The main result, `coloring_of_coeff_ne_zero`, says that a suitable nonzero
top-degree coefficient of the indexed graph polynomial produces a coloring of
the simple support with three colors.  The difficult parity argument proving
that the coefficient in the cycle-plus-triangles case is nonzero belongs in a
separate file.
-/

section

open _root_.Finsupp MvPolynomial

section Definitions

variable {V : Type u} {A : Type v}

/-- The graph polynomial of a family of directed edge occurrences. -/
noncomputable def occurrencePolynomial [Fintype A] (tail head : A → V) : MvPolynomial V ℤ :=
  ∏ a : A, (X (tail a) - X (head a))

/-- The simple graph supported by a family of directed edge occurrences.

`SimpleGraph.fromRel` both symmetrizes the relation and removes loops. -/
def occurrenceSupport (tail head : A → V) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y ↦ ∃ a, tail a = x ∧ head a = y

/-- The exponent which assigns exponent two to every vertex. -/
noncomputable def centralExponent [Fintype V] [DecidableEq V] : V →₀ ℕ :=
  ∑ x : V, single x 2

@[simp]
theorem centralExponent_apply [Fintype V] [DecidableEq V] (x : V) :
    centralExponent (V := V) x = 2 := by
  simp [centralExponent]

theorem centralExponent_degree [Fintype V] [DecidableEq V] :
    (centralExponent (V := V)).degree = 2 * Fintype.card V := by
  rw [Finsupp.degree_eq_sum]
  simp [centralExponent_apply, mul_comm]

@[simp]
theorem occurrenceSupport_adj (tail head : A → V) (x y : V) :
    (occurrenceSupport tail head).Adj x y ↔
      x ≠ y ∧
        ((∃ a, tail a = x ∧ head a = y) ∨
          ∃ a, tail a = y ∧ head a = x) := by
  simp [occurrenceSupport, SimpleGraph.fromRel_adj]

end Definitions

section PolynomialFacts

variable {V : Type u} {A : Type v} [Fintype A]

@[simp]
theorem eval_occurrencePolynomial (tail head : A → V) (color : V → ℤ) :
    eval color (occurrencePolynomial tail head) =
      ∏ a : A, (color (tail a) - color (head a)) := by
  simp [occurrencePolynomial]

theorem occurrencePolynomial_totalDegree_le_card (tail head : A → V) :
    (occurrencePolynomial tail head).totalDegree ≤ Fintype.card A := by
  classical
  calc
    (occurrencePolynomial tail head).totalDegree ≤
        ∑ a ∈ Finset.univ, (X (tail a) - X (head a) : MvPolynomial V ℤ).totalDegree := by
          simpa only [occurrencePolynomial] using
            MvPolynomial.totalDegree_finsetProd Finset.univ
              (fun a ↦ (X (tail a) - X (head a) : MvPolynomial V ℤ))
    _ ≤ ∑ _a : A, 1 := by
      apply Finset.sum_le_sum
      intro a _
      simpa using
        (MvPolynomial.totalDegree_sub
          (X (tail a) : MvPolynomial V ℤ) (X (head a) : MvPolynomial V ℤ))
    _ = Fintype.card A := by simp

theorem degree_le_totalDegree_of_coeff_ne_zero {p : MvPolynomial V ℤ} {t : V →₀ ℕ}
    (ht : p.coeff t ≠ 0) : t.degree ≤ p.totalDegree := by
  classical
  rw [Finsupp.degree_apply]
  exact MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr ht)

theorem occurrencePolynomial_totalDegree_eq_degree
    (tail head : A → V) (t : V →₀ ℕ)
    (hdegree : t.degree = Fintype.card A)
    (hcoeff : (occurrencePolynomial tail head).coeff t ≠ 0) :
    (occurrencePolynomial tail head).totalDegree = t.degree := by
  apply Nat.le_antisymm
  · simpa only [hdegree] using occurrencePolynomial_totalDegree_le_card tail head
  · exact degree_le_totalDegree_of_coeff_ne_zero hcoeff

theorem endpoint_ne_of_eval_occurrencePolynomial_ne_zero
    (tail head : A → V) (color : V → ℤ)
    (hcolor : eval color (occurrencePolynomial tail head) ≠ 0) (a : A) :
    color (tail a) ≠ color (head a) := by
  intro h
  apply hcolor
  rw [eval_occurrencePolynomial]
  apply Finset.prod_eq_zero (Finset.mem_univ a)
  simp [h]

end PolynomialFacts

section Nullstellensatz

variable {V : Type u} {A : Type v}
variable [Fintype A]

/-- A nonzero top-degree coefficient with every exponent below three gives a
three-coloring of the simple support of the edge occurrences. -/
theorem coloring_of_coeff_ne_zero [Finite V]
    (tail head : A → V) (t : V →₀ ℕ)
    (hdegree : t.degree = Fintype.card A)
    (hexponent : ∀ x, t x < 3)
    (hcoeff : (occurrencePolynomial tail head).coeff t ≠ 0) :
    (occurrenceSupport tail head).Colorable 3 := by
  classical
  let palette : Finset ℤ := {0, 1, 2}
  have palette_card : palette.card = 3 := by
    simp [palette]
  let paletteEquiv : palette ≃ Fin 3 := palette.equivFinOfCardEq palette_card
  have htotal : (occurrencePolynomial tail head).totalDegree = t.degree :=
    occurrencePolynomial_totalDegree_eq_degree tail head t hdegree hcoeff
  obtain ⟨color, color_mem, color_ne⟩ :=
    MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero
      (occurrencePolynomial tail head) t hcoeff htotal (fun _ ↦ palette) (by
        intro x
        simp [palette, hexponent x])
  let finiteColor : V → Fin 3 := fun x ↦ paletteEquiv ⟨color x, color_mem x⟩
  refine ⟨SimpleGraph.Coloring.mk finiteColor ?_⟩
  intro x y hxy
  rw [occurrenceSupport_adj] at hxy
  obtain ⟨_, ⟨a, ha, hb⟩ | ⟨a, ha, hb⟩⟩ := hxy
  · subst x
    subst y
    intro h
    have hsubtype :
        (⟨color (tail a), color_mem (tail a)⟩ : palette) =
          ⟨color (head a), color_mem (head a)⟩ := paletteEquiv.injective h
    exact (endpoint_ne_of_eval_occurrencePolynomial_ne_zero tail head color color_ne a)
      (congrArg Subtype.val hsubtype)
  · subst x
    subst y
    intro h
    have hsubtype :
        (⟨color (head a), color_mem (head a)⟩ : palette) =
          ⟨color (tail a), color_mem (tail a)⟩ := paletteEquiv.injective h
    exact (endpoint_ne_of_eval_occurrencePolynomial_ne_zero tail head color color_ne a)
      (congrArg Subtype.val hsubtype).symm

/-- Central-coefficient specialization of `coloring_of_coeff_ne_zero` for a
two-outgoing-occurrences-per-vertex family. -/
theorem coloring_of_centralCoeff_ne_zero
    [Fintype V] [DecidableEq V]
    (tail head : A → V)
    (hcard : Fintype.card A = 2 * Fintype.card V)
    (hcoeff :
      (occurrencePolynomial tail head).coeff (centralExponent (V := V)) ≠ 0) :
    (occurrenceSupport tail head).Colorable 3 := by
  apply coloring_of_coeff_ne_zero tail head (centralExponent (V := V))
  · rw [centralExponent_degree, hcard]
  · intro x
    simp
  · exact hcoeff

end Nullstellensatz

end

/-! ### Upstream module `ErdosProblems/Erdos842/Graph.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

/-!
# Erdős Problem 842: the exact graph model

This file records the graph-theoretic model used in the formalization of Erdős Problem 842.
The graph is the exact union of a spanning cycle and a factor of `n` vertex-disjoint triangles.
The disjointness condition says that the cycle edges really are the newly added edges.

The hard part of the problem is to color the canonical graph.  The results here isolate that
statement from all changes of vertex coordinates and provide the final coloring and chromatic-number
transport.
-/

open _root_.SimpleGraph

/-- The spanning cycle obtained by transporting the standard cycle on `Fin (3 * n)` along a
chosen ordering of the vertices. -/
def cyclePart {V : Type*} (n : ℕ) (cycleOrder : Fin (3 * n) ≃ V) : SimpleGraph V :=
  (cycleGraph (3 * n)).map cycleOrder.toEmbedding

/-- The factor of `n` vertex-disjoint triangles whose triangle coordinate is the first component
of `triangleCoord`.  It is the complement of the complete `n`-partite graph with parts of size
three, transported to `V`. -/
def triangleFactor {V : Type*} (n : ℕ) (triangleCoord : V ≃ Fin n × Fin 3) :
    SimpleGraph V :=
  ((completeEquipartiteGraph n 3)ᶜ).comap triangleCoord

@[simp]
lemma triangleFactor_adj {V : Type*} (n : ℕ) (triangleCoord : V ≃ Fin n × Fin 3)
    (u v : V) :
    (triangleFactor n triangleCoord).Adj u v ↔
      u ≠ v ∧ (triangleCoord u).1 = (triangleCoord v).1 := by
  simp [triangleFactor, triangleCoord.injective.eq_iff]

/-- The canonical representative in cycle coordinates.  Its triangle factor can be arbitrary:
`triangleCoord` records which triples of cycle positions form the original triangles. -/
def canonicalGraph (n : ℕ) (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3) :
    SimpleGraph (Fin (3 * n)) :=
  cycleGraph (3 * n) ⊔ triangleFactor n triangleCoord

/-- `G` is exactly a graph obtained from `n` vertex-disjoint triangles by adding every edge of a
Hamiltonian cycle.  The two displayed parts are edge-disjoint, expressing that every cycle edge
is a new edge, and the equality rules out any additional edges. -/
def IsCyclePlusTriangles {V : Type*} (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ (cycleOrder : Fin (3 * n) ≃ V) (triangleCoord : V ≃ Fin n × Fin 3),
    Disjoint (cyclePart n cycleOrder) (triangleFactor n triangleCoord) ∧
      G = cyclePart n cycleOrder ⊔ triangleFactor n triangleCoord

lemma map_sup_equiv {V W : Type*} (e : V ≃ W) (G H : SimpleGraph V) :
    (G ⊔ H).map e.toEmbedding = G.map e.toEmbedding ⊔ H.map e.toEmbedding := by
  ext u v
  simp only [SimpleGraph.map_adj, SimpleGraph.sup_adj]
  constructor
  · rintro ⟨a, b, hab | hab, rfl, rfl⟩
    · exact Or.inl ⟨a, b, hab, rfl, rfl⟩
    · exact Or.inr ⟨a, b, hab, rfl, rfl⟩
  · rintro (⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩)
    · exact ⟨a, b, Or.inl hab, rfl, rfl⟩
    · exact ⟨a, b, Or.inr hab, rfl, rfl⟩

lemma disjoint_map_equiv_iff {V W : Type*} (e : V ≃ W) (G H : SimpleGraph V) :
    Disjoint (G.map e.toEmbedding) (H.map e.toEmbedding) ↔ Disjoint G H := by
  rw [disjoint_iff_inf_le, disjoint_iff_inf_le]
  constructor
  · intro h u v huv
    exact h ⟨SimpleGraph.map_adj_apply.mpr huv.1, SimpleGraph.map_adj_apply.mpr huv.2⟩
  · intro h u v huv
    obtain ⟨a, b, hab, ha, hb⟩ :=
      (SimpleGraph.map_adj e.toEmbedding G u v).mp huv.1
    subst u
    subst v
    exact h ⟨hab, SimpleGraph.map_adj_apply.mp huv.2⟩

lemma triangleFactor_map {V : Type*} (n : ℕ) (cycleOrder : Fin (3 * n) ≃ V)
    (triangleCoord : V ≃ Fin n × Fin 3) :
    (triangleFactor n (cycleOrder.trans triangleCoord)).map cycleOrder.toEmbedding =
      triangleFactor n triangleCoord := by
  ext u v
  simp only [SimpleGraph.map_adj]
  constructor
  · rintro ⟨a, b, hab, rfl, rfl⟩
    simpa using hab
  · intro huv
    exact ⟨cycleOrder.symm u, cycleOrder.symm v, by simpa using huv, by simp, by simp⟩

/-- Transporting the canonical graph along its cycle ordering gives exactly the displayed union
on the original vertex type. -/
lemma canonicalGraph_map {V : Type*} (n : ℕ) (cycleOrder : Fin (3 * n) ≃ V)
    (triangleCoord : V ≃ Fin n × Fin 3) :
    (canonicalGraph n (cycleOrder.trans triangleCoord)).map cycleOrder.toEmbedding =
      cyclePart n cycleOrder ⊔ triangleFactor n triangleCoord := by
  rw [canonicalGraph, map_sup_equiv, triangleFactor_map]
  rfl

/-- The canonical graph associated with a graph satisfying the public model has an edge-disjoint
cycle and triangle factor. -/
lemma IsCyclePlusTriangles.exists_disjoint_canonical {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (hG : IsCyclePlusTriangles G n) :
    ∃ (cycleOrder : Fin (3 * n) ≃ V) (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3),
      Disjoint (cycleGraph (3 * n)) (triangleFactor n triangleCoord) ∧
        G = (canonicalGraph n triangleCoord).map cycleOrder.toEmbedding := by
  obtain ⟨cycleOrder, triangleCoord, hdisj, hG⟩ := hG
  refine ⟨cycleOrder, cycleOrder.trans triangleCoord, ?_, ?_⟩
  · rw [← triangleFactor_map n cycleOrder triangleCoord] at hdisj
    exact (disjoint_map_equiv_iff cycleOrder (cycleGraph (3 * n))
      (triangleFactor n (cycleOrder.trans triangleCoord))).mp hdisj
  · rw [canonicalGraph_map]
    exact hG

/-- Colorability is invariant under transporting a graph along an equivalence of vertex types. -/
lemma colorable_map_equiv_iff {V W : Type*} (e : V ≃ W) (G : SimpleGraph V) (k : ℕ) :
    (G.map e.toEmbedding).Colorable k ↔ G.Colorable k :=
  (SimpleGraph.colorable_congr (SimpleGraph.Iso.map e G)).symm

/-- A coloring theorem for every canonical graph implies the corresponding theorem for every
graph satisfying the exact public model. -/
lemma IsCyclePlusTriangles.colorable_of_canonical {V : Type*} {G : SimpleGraph V} {n k : ℕ}
    (hG : IsCyclePlusTriangles G n)
    (hcanonical : ∀ triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3,
      Disjoint (cycleGraph (3 * n)) (triangleFactor n triangleCoord) →
        (canonicalGraph n triangleCoord).Colorable k) :
    G.Colorable k := by
  obtain ⟨cycleOrder, triangleCoord, hdisj, hG⟩ := hG.exists_disjoint_canonical
  rw [hG, colorable_map_equiv_iff]
  exact hcanonical triangleCoord hdisj

end

/-! ### Upstream module `ErdosProblems/Erdos842/Parity.lean` -/

/-!
# The indexed-arc coefficient identity used in Erdős Problem 842

This file isolates the algebraic part of the Fleischner--Stiebitz/Petrov
argument.  Parallel arcs are deliberately represented by an arbitrary finite
index type `A`: this is the interface needed when a Hamiltonian-cycle arc and
a triangle arc happen to have the same endpoints.
-/

namespace Parity

variable {V A : Type*}

/-- An odd number of fibres, each contributing either `2` or `-2`, contributes
`2` modulo `4`.  This packages the last sign-forgetting step of Petrov's
constant-term argument. -/
theorem signed_two_sum_modEq_two {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ x ∈ s, f x = 2 ∨ f x = -2) (hs : Odd s.card) :
    (∑ x ∈ s, f x) ≡ 2 [ZMOD 4] := by
  have hterm : ∀ x ∈ s, f x ≡ (2 : ℤ) [ZMOD 4] := by
    intro x hx
    rcases hf x hx with h | h <;> norm_num [h]
  have hsum := Int.ModEq.sum hterm
  calc
    (∑ x ∈ s, f x) ≡ ∑ _x ∈ s, (2 : ℤ) [ZMOD 4] := hsum
    _ = (s.card : ℤ) * 2 := by simp
    _ ≡ 2 [ZMOD 4] := by
      rcases hs with ⟨k, hk⟩
      rw [hk]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      rw [Int.modEq_iff_dvd]
      refine ⟨-(k : ℤ), ?_⟩
      ring

/-- A finite directed multigraph whose arcs have explicit indices. -/
structure IndexedArcs (V A : Type*) where
  tail : A → V
  head : A → V

namespace IndexedArcs

variable [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]

variable (D : IndexedArcs V A)

/-- The graph polynomial, retaining parallel indexed arcs as separate factors. -/
noncomputable def polynomial : MvPolynomial V ℤ :=
  ∏ a : A, (MvPolynomial.X (D.tail a) - MvPolynomial.X (D.head a))

/-- The exponent of the term which chooses the head of precisely the arcs in `S`. -/
noncomputable def choiceExponent (S : Finset A) : V →₀ ℕ :=
  (∑ a ∈ (Finset.univ : Finset A) \ S, Finsupp.single (D.tail a) 1) +
    ∑ a ∈ S, Finsupp.single (D.head a) 1

/-- The exponent assigning `2` to every vertex. -/
noncomputable def centralExponent (_D : IndexedArcs V A) : V →₀ ℕ :=
  ∑ v : V, Finsupp.single v 2

/-- Number of selected arcs entering a vertex. -/
def selectedIn (S : Finset A) (v : V) : ℕ :=
  (S.filter fun a ↦ D.head a = v).card

/-- Number of selected arcs leaving a vertex. -/
def selectedOut (S : Finset A) (v : V) : ℕ :=
  (S.filter fun a ↦ D.tail a = v).card

/-- A selected indexed-arc set is Eulerian when indegree equals outdegree at every vertex. -/
def Balanced (S : Finset A) : Prop :=
  ∀ v, D.selectedIn S v = D.selectedOut S v

noncomputable instance balancedDecidable : DecidablePred D.Balanced :=
  Classical.decPred _

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A] in
private lemma prod_X_eq_monomial_sum_single (s : Finset A) (f : A → V) :
    (∏ a ∈ s, MvPolynomial.X (f a) : MvPolynomial V ℤ) =
      MvPolynomial.monomial (∑ a ∈ s, Finsupp.single (f a) 1) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.prod_insert ha, Finset.sum_insert ha, ih]
      simp [MvPolynomial.X, MvPolynomial.monomial_mul]

omit [Fintype V] [DecidableEq V] in
/-- Full subset expansion of the indexed graph polynomial. -/
theorem polynomial_eq_sum_monomial :
    D.polynomial =
      ∑ S ∈ (Finset.univ : Finset A).powerset,
        MvPolynomial.monomial (D.choiceExponent S) ((-1 : ℤ) ^ S.card) := by
  classical
  rw [polynomial, Finset.prod_sub]
  apply Finset.sum_congr rfl
  intro S hS
  rw [prod_X_eq_monomial_sum_single, prod_X_eq_monomial_sum_single]
  simp only [choiceExponent]
  rw [mul_assoc, MvPolynomial.monomial_mul]
  have hcoeff : ((-1 : MvPolynomial V ℤ) ^ S.card) =
      MvPolynomial.C ((-1 : ℤ) ^ S.card) := by
    rw [map_pow]
    simp
  rw [hcoeff]
  rw [MvPolynomial.C_mul_monomial]
  simp

omit [Fintype V] in
/-- Coefficient form of `polynomial_eq_sum_monomial`, before imposing regularity. -/
theorem coeff_polynomial (m : V →₀ ℕ) :
    MvPolynomial.coeff m D.polynomial =
      ∑ S ∈ (Finset.univ : Finset A).powerset,
        if D.choiceExponent S = m then ((-1 : ℤ) ^ S.card) else 0 := by
  classical
  rw [D.polynomial_eq_sum_monomial, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro S hS
  simp [MvPolynomial.coeff_monomial, eq_comm]

omit [Fintype A] [DecidableEq V] [DecidableEq A] in
@[simp] theorem centralExponent_apply (v : V) : D.centralExponent v = 2 := by
  classical
  simp [centralExponent]

omit [Fintype V] in
theorem choiceExponent_apply (S : Finset A) (v : V) :
    D.choiceExponent S v =
      (((Finset.univ : Finset A) \ S).filter fun a ↦ D.tail a = v).card +
        D.selectedIn S v := by
  classical
  have count_single (s : Finset A) (f : A → V) :
      (∑ a ∈ s, Finsupp.single (f a) 1) v = (s.filter fun a ↦ f a = v).card := by
    rw [Finset.card_eq_sum_ones]
    simp [Finsupp.single_apply]
  change
    (∑ a ∈ (Finset.univ : Finset A) \ S, Finsupp.single (D.tail a) 1) v +
        (∑ a ∈ S, Finsupp.single (D.head a) 1) v = _
  rw [count_single, count_single]
  rfl

omit [Fintype V] in
/-- The elementary count splitting all outgoing arcs into selected and unselected ones. -/
theorem unselectedOut_add_selectedOut (S : Finset A) (v : V) :
    (((Finset.univ : Finset A) \ S).filter fun a ↦ D.tail a = v).card +
        D.selectedOut S v =
      ((Finset.univ : Finset A).filter fun a ↦ D.tail a = v).card := by
  classical
  rw [selectedOut]
  have hd : Disjoint
      (((Finset.univ : Finset A) \ S).filter fun a ↦ D.tail a = v)
      (S.filter fun a ↦ D.tail a = v) := by
    simp only [Finset.disjoint_left, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
      true_and]
    aesop
  rw [← Finset.card_union_of_disjoint hd]
  congr 1
  ext a
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
  tauto

/-- With exactly two outgoing arcs at every vertex, a term has central exponent exactly when
its chosen arc set is Eulerian. -/
theorem choiceExponent_eq_central_iff
    (hout : ∀ v, ((Finset.univ : Finset A).filter fun a ↦ D.tail a = v).card = 2)
    (S : Finset A) :
    D.choiceExponent S = D.centralExponent ↔ D.Balanced S := by
  classical
  constructor
  · intro h v
    have hv := DFunLike.congr_fun h v
    rw [D.choiceExponent_apply, D.centralExponent_apply] at hv
    have hsplit := D.unselectedOut_add_selectedOut S v
    rw [hout v] at hsplit
    omega
  · intro h
    ext v
    rw [D.choiceExponent_apply, D.centralExponent_apply, h v]
    exact D.unselectedOut_add_selectedOut S v |>.trans (hout v)

omit [DecidableEq A] in
/-- Eulerian-subgraph interpretation of the central coefficient for a two-out-regular indexed
digraph.  This is equation (4.2) in the mathematical writeup. -/
theorem coeff_central_eq_signed_balanced
    (hout : ∀ v, ((Finset.univ : Finset A).filter fun a ↦ D.tail a = v).card = 2) :
    MvPolynomial.coeff D.centralExponent D.polynomial =
      ∑ S : Finset A, if D.Balanced S then ((-1 : ℤ) ^ S.card) else 0 := by
  classical
  rw [D.coeff_polynomial]
  simp only [Finset.powerset_univ]
  apply Finset.sum_congr rfl
  intro S hS
  simp only [D.choiceExponent_eq_central_iff hout S]

omit [DecidableEq V] [DecidableEq A] in
/-- A modulo-four value of `2` immediately makes the central coefficient nonzero. -/
theorem coeff_central_ne_zero_of_modEq_two
    (h : MvPolynomial.coeff D.centralExponent D.polynomial ≡ 2 [ZMOD 4]) :
    MvPolynomial.coeff D.centralExponent D.polynomial ≠ 0 := by
  intro hz
  rw [hz] at h
  norm_num at h

end IndexedArcs

end Parity

/-! ### Upstream module `ErdosProblems/Erdos842/CanonicalArcs.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

/-!
# Canonical indexed arcs for Erdős Problem 842

The canonical graph has one directed occurrence for each Hamiltonian-cycle edge and one for each
triangle edge.  We retain the two families as a sum type, even if their endpoints were to agree;
this is exactly the indexed-arc model required by the Alon--Tarsi coefficient argument.
-/

open _root_.SimpleGraph

/-- One occurrence for every cycle position and one occurrence for every vertex in a triangle.
The latter is interpreted as the outgoing edge in a cyclic orientation of its triangle. -/
abbrev CanonicalOccurrence (n : ℕ) := Fin (3 * n) ⊕ (Fin n × Fin 3)

/-- Cyclic successor on a finite nonempty type.  The empty case is included so that all definitions
are uniform at `n = 0`; it has no inputs. -/
def finCyclicSucc : (m : ℕ) → Fin m → Fin m
  | 0, i => i.elim0
  | _ + 1, i => i + 1

@[simp]
lemma finCyclicSucc_succ (m : ℕ) (i : Fin (m + 1)) :
    finCyclicSucc (m + 1) i = i + 1 := rfl

/-- Tail of a canonical edge occurrence. -/
def canonicalOccurrenceTail (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3) :
    CanonicalOccurrence n → Fin (3 * n)
  | .inl i => i
  | .inr jk => triangleCoord.symm jk

/-- Head of a canonical edge occurrence.  Both the spanning cycle and every triangle are oriented
cyclically. -/
def canonicalOccurrenceHead (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3) :
    CanonicalOccurrence n → Fin (3 * n)
  | .inl i => finCyclicSucc (3 * n) i
  | .inr jk => triangleCoord.symm (jk.1, jk.2 + 1)

/-- The canonical occurrences packaged for the indexed-arc parity API. -/
def canonicalIndexedArcs (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3) :
    Parity.IndexedArcs (Fin (3 * n)) (CanonicalOccurrence n) where
  tail := canonicalOccurrenceTail n triangleCoord
  head := canonicalOccurrenceHead n triangleCoord

@[simp]
lemma canonicalIndexedArcs_tail (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3) (a : CanonicalOccurrence n) :
    (canonicalIndexedArcs n triangleCoord).tail a = canonicalOccurrenceTail n triangleCoord a :=
  rfl

@[simp]
lemma canonicalIndexedArcs_head (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3) (a : CanonicalOccurrence n) :
    (canonicalIndexedArcs n triangleCoord).head a = canonicalOccurrenceHead n triangleCoord a :=
  rfl

lemma cycleGraph_adj_iff_finCyclicSucc {m : ℕ} (hm : 3 ≤ m) (u v : Fin m) :
    (cycleGraph m).Adj u v ↔ finCyclicSucc m u = v ∨ finCyclicSucc m v = u := by
  cases m with
  | zero => omega
  | succ m =>
      cases m with
      | zero => omega
      | succ m =>
          cases m with
          | zero => omega
          | succ k =>
              rw [SimpleGraph.cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add']
              simp only [finCyclicSucc_succ]
              aesop

lemma fin_three_cyclic_adj {i j : Fin 3} (hij : i ≠ j) :
    i + 1 = j ∨ j + 1 = i := by
  fin_omega

/-- Every edge of the canonical simple graph is represented by one of the indexed occurrences.
In fact the support is equal to the canonical graph; the inclusion is the direction consumed by
the coloring step. -/
lemma canonicalGraph_le_occurrenceSupport (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3) :
    canonicalGraph n triangleCoord ≤
      occurrenceSupport (canonicalOccurrenceTail n triangleCoord)
        (canonicalOccurrenceHead n triangleCoord) := by
  by_cases hn : n = 0
  · subst n
    intro u
    exact u.elim0
  · have hthree : 3 ≤ 3 * n := by omega
    intro u v huv
    have hne : u ≠ v := huv.ne
    rw [canonicalGraph, SimpleGraph.sup_adj] at huv
    rw [occurrenceSupport_adj]
    refine ⟨hne, ?_⟩
    rcases huv with hcycle | htriangle
    · rw [cycleGraph_adj_iff_finCyclicSucc hthree] at hcycle
      rcases hcycle with h | h
      · exact Or.inl ⟨Sum.inl u, rfl, h⟩
      · exact Or.inr ⟨Sum.inl v, rfl, h⟩
    · rw [triangleFactor_adj] at htriangle
      obtain ⟨huv, hfirst⟩ := htriangle
      let ui := triangleCoord u
      let vi := triangleCoord v
      have hsecond : ui.2 ≠ vi.2 := by
        intro h
        apply huv
        apply triangleCoord.injective
        exact Prod.ext hfirst h
      rcases fin_three_cyclic_adj hsecond with h | h
      · have hp : (ui.1, ui.2 + 1) = vi := by
          apply Prod.ext
          · exact hfirst
          · exact h
        exact Or.inl ⟨Sum.inr ui, by simp [canonicalOccurrenceTail, ui], by
          simp only [canonicalOccurrenceHead]
          rw [hp]
          exact triangleCoord.symm_apply_apply v⟩
      · have hp : (vi.1, vi.2 + 1) = ui := by
          apply Prod.ext
          · exact hfirst.symm
          · exact h
        exact Or.inr ⟨Sum.inr vi, by simp [canonicalOccurrenceTail, vi], by
          simp only [canonicalOccurrenceHead]
          rw [hp]
          exact triangleCoord.symm_apply_apply u⟩

/-- Every indexed occurrence is an edge of the canonical simple graph. -/
lemma occurrenceSupport_le_canonicalGraph (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3) :
    occurrenceSupport (canonicalOccurrenceTail n triangleCoord)
        (canonicalOccurrenceHead n triangleCoord) ≤
      canonicalGraph n triangleCoord := by
  by_cases hn : n = 0
  · subst n
    intro u
    exact u.elim0
  · have hthree : 3 ≤ 3 * n := by omega
    intro u v huv
    rw [occurrenceSupport_adj] at huv
    obtain ⟨-, ⟨a, ha, hb⟩ | ⟨a, ha, hb⟩⟩ := huv
    · subst u
      subst v
      cases a with
      | inl i =>
          rw [canonicalGraph, SimpleGraph.sup_adj]
          exact Or.inl ((cycleGraph_adj_iff_finCyclicSucc hthree _ _).mpr (Or.inl rfl))
      | inr jk =>
          rw [canonicalGraph, SimpleGraph.sup_adj]
          apply Or.inr
          rw [triangleFactor_adj]
          constructor
          · intro heq
            have := congrArg triangleCoord heq
            simpa [canonicalOccurrenceTail, canonicalOccurrenceHead] using congrArg Prod.snd this
          · simp [canonicalOccurrenceTail, canonicalOccurrenceHead]
    · subst u
      subst v
      cases a with
      | inl i =>
          rw [canonicalGraph, SimpleGraph.sup_adj]
          exact Or.inl ((cycleGraph_adj_iff_finCyclicSucc hthree _ _).mpr (Or.inr rfl))
      | inr jk =>
          rw [canonicalGraph, SimpleGraph.sup_adj]
          apply Or.inr
          rw [triangleFactor_adj]
          constructor
          · intro heq
            have := congrArg triangleCoord heq
            simpa [canonicalOccurrenceTail, canonicalOccurrenceHead] using congrArg Prod.snd this
          · simp [canonicalOccurrenceTail, canonicalOccurrenceHead]

@[simp]
theorem occurrenceSupport_canonicalOccurrence_eq (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3) :
    occurrenceSupport (canonicalOccurrenceTail n triangleCoord)
        (canonicalOccurrenceHead n triangleCoord) =
      canonicalGraph n triangleCoord :=
  le_antisymm (occurrenceSupport_le_canonicalGraph n triangleCoord)
    (canonicalGraph_le_occurrenceSupport n triangleCoord)

/-- There is exactly one cycle occurrence and one triangle occurrence leaving each vertex. -/
lemma canonicalOccurrence_outdegree_two (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3) (v : Fin (3 * n)) :
    ((Finset.univ : Finset (CanonicalOccurrence n)).filter fun a ↦
      canonicalOccurrenceTail n triangleCoord a = v).card = 2 := by
  classical
  have hfilter :
      ((Finset.univ : Finset (CanonicalOccurrence n)).filter fun a ↦
          canonicalOccurrenceTail n triangleCoord a = v) =
        {Sum.inl v, Sum.inr (triangleCoord v)} := by
    apply Finset.ext
    intro a
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    cases a with
    | inl i =>
        simp [canonicalOccurrenceTail]
    | inr jk =>
        simpa [canonicalOccurrenceTail] using
          (triangleCoord.symm_apply_eq (x := jk) (y := v))
  rw [hfilter]
  simp

/-- Indexed-arcs formulation of `canonicalOccurrence_outdegree_two`, ready for the parity
coefficient identity. -/
lemma canonicalIndexedArcs_outdegree_two (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3) (v : Fin (3 * n)) :
    ((Finset.univ : Finset (CanonicalOccurrence n)).filter fun a ↦
      (canonicalIndexedArcs n triangleCoord).tail a = v).card = 2 := by
  have htail : (canonicalIndexedArcs n triangleCoord).tail =
      canonicalOccurrenceTail n triangleCoord := rfl
  rw [htail]
  exact canonicalOccurrence_outdegree_two n triangleCoord v

/-- Rotate each occurrence index once around its cycle or directed triangle. -/
def canonicalOccurrenceRotate (n : ℕ) : Equiv.Perm (CanonicalOccurrence n) :=
  (finRotate (3 * n)).sumCongr ((Equiv.refl (Fin n)).prodCongr (finRotate 3))

lemma finCyclicSucc_eq_finRotate (m : ℕ) (i : Fin m) :
    finCyclicSucc m i = finRotate m i := by
  cases m with
  | zero => exact i.elim0
  | succ m => simp [finCyclicSucc, finRotate_apply]

/-- Rotating an occurrence turns its tail into its head. -/
lemma canonicalOccurrenceTail_rotate (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3) (a : CanonicalOccurrence n) :
    canonicalOccurrenceTail n triangleCoord (canonicalOccurrenceRotate n a) =
      canonicalOccurrenceHead n triangleCoord a := by
  cases a with
  | inl i =>
      simp [canonicalOccurrenceRotate, canonicalOccurrenceTail, canonicalOccurrenceHead,
        finCyclicSucc_eq_finRotate]
  | inr tj =>
      change triangleCoord.symm (tj.1, finRotate 3 tj.2) =
        triangleCoord.symm (tj.1, tj.2 + 1)
      rw [finRotate_apply]

/-- There is exactly one incoming cycle occurrence and one incoming triangle occurrence at every
canonical vertex. -/
lemma canonicalIndexedArcs_indegree_two (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3) (v : Fin (3 * n)) :
    ((Finset.univ : Finset (CanonicalOccurrence n)).filter fun a ↦
      (canonicalIndexedArcs n triangleCoord).head a = v).card = 2 := by
  classical
  let rotate := canonicalOccurrenceRotate n
  have hcard :
      ((Finset.univ : Finset (CanonicalOccurrence n)).filter fun a ↦
          (canonicalIndexedArcs n triangleCoord).head a = v).card =
        ((Finset.univ : Finset (CanonicalOccurrence n)).filter fun a ↦
          (canonicalIndexedArcs n triangleCoord).tail a = v).card := by
    apply Finset.card_bij (fun a _ ↦ rotate a)
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact (canonicalOccurrenceTail_rotate n triangleCoord a).trans ha
    · intro a ha b hb hab
      exact rotate.injective hab
    · intro b hb
      refine ⟨rotate.symm b, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      have htail := canonicalOccurrenceTail_rotate n triangleCoord (rotate.symm b)
      change canonicalOccurrenceTail n triangleCoord b = v at hb
      change canonicalOccurrenceHead n triangleCoord (rotate.symm b) = v
      simp only [rotate, Equiv.apply_symm_apply] at htail
      rw [← htail]
      exact hb
  rw [hcard]
  exact canonicalIndexedArcs_outdegree_two n triangleCoord v

/-- The occurrence family has twice as many elements as the canonical vertex type. -/
lemma canonicalOccurrence_card (n : ℕ) :
    Fintype.card (CanonicalOccurrence n) = 2 * Fintype.card (Fin (3 * n)) := by
  simp [CanonicalOccurrence]
  omega

/-- The indexed-arcs polynomial is definitionally the occurrence polynomial used by the
Alon--Tarsi coloring interface. -/
lemma canonicalIndexedArcs_polynomial (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3) :
    (canonicalIndexedArcs n triangleCoord).polynomial =
      occurrencePolynomial (canonicalOccurrenceTail n triangleCoord)
        (canonicalOccurrenceHead n triangleCoord) := rfl

/-- The two central-exponent definitions used by the parity and coloring APIs agree. -/
lemma canonicalIndexedArcs_centralExponent (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3) :
    (canonicalIndexedArcs n triangleCoord).centralExponent =
      centralExponent (V := Fin (3 * n)) := rfl

end

/-! ### Upstream module `ErdosProblems/Erdos842/ColoringBridge.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

/-!
# From the canonical coefficient to a coloring

This file joins the indexed-arc parity interface to the Alon--Tarsi coloring interface.  The two
interfaces use definitionally identical polynomials and central exponents under different names;
the bridge records those rewrites explicitly and then uses the exact occurrence-support theorem.
-/

open _root_.SimpleGraph

/-- A nonzero central coefficient of the canonical indexed-arc polynomial gives a three-coloring
of the canonical cycle-plus-triangles graph. -/
theorem canonicalGraph_colorable_of_centralCoeff_ne_zero
    (n : ℕ) (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (hcoeff :
      MvPolynomial.coeff (canonicalIndexedArcs n triangleCoord).centralExponent
        (canonicalIndexedArcs n triangleCoord).polynomial ≠ 0) :
    (canonicalGraph n triangleCoord).Colorable 3 := by
  have hcoeff' :
      MvPolynomial.coeff (centralExponent (V := Fin (3 * n)))
        (occurrencePolynomial (canonicalOccurrenceTail n triangleCoord)
          (canonicalOccurrenceHead n triangleCoord)) ≠ 0 := by
    rw [← canonicalIndexedArcs_centralExponent n triangleCoord,
      ← canonicalIndexedArcs_polynomial n triangleCoord]
    exact hcoeff
  have hsupport := coloring_of_centralCoeff_ne_zero
    (canonicalOccurrenceTail n triangleCoord)
    (canonicalOccurrenceHead n triangleCoord)
    (canonicalOccurrence_card n) hcoeff'
  rwa [occurrenceSupport_canonicalOccurrence_eq] at hsupport

/-- A coefficient theorem for every edge-disjoint canonical coordinate colors every graph in the
exact public model. -/
theorem IsCyclePlusTriangles.colorable_of_canonical_centralCoeff_ne_zero
    {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (hG : IsCyclePlusTriangles G n)
    (hcoeff : ∀ triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3,
      Disjoint (cycleGraph (3 * n)) (triangleFactor n triangleCoord) →
        MvPolynomial.coeff (canonicalIndexedArcs n triangleCoord).centralExponent
          (canonicalIndexedArcs n triangleCoord).polynomial ≠ 0) :
    G.Colorable 3 := by
  apply hG.colorable_of_canonical
  intro triangleCoord hdisj
  exact canonicalGraph_colorable_of_centralCoeff_ne_zero n triangleCoord
    (hcoeff triangleCoord hdisj)

/-- Chromatic-number form of
`IsCyclePlusTriangles.colorable_of_canonical_centralCoeff_ne_zero`. -/
theorem IsCyclePlusTriangles.chromaticNumber_le_of_canonical_centralCoeff_ne_zero
    {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (hG : IsCyclePlusTriangles G n)
    (hcoeff : ∀ triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3,
      Disjoint (cycleGraph (3 * n)) (triangleFactor n triangleCoord) →
        MvPolynomial.coeff (canonicalIndexedArcs n triangleCoord).centralExponent
          (canonicalIndexedArcs n triangleCoord).polynomial ≠ 0) :
    G.chromaticNumber ≤ 3 := by
  exact SimpleGraph.chromaticNumber_le_iff_colorable.mpr
    (hG.colorable_of_canonical_centralCoeff_ne_zero hcoeff)

end

/-! ### Upstream module `ErdosProblems/Erdos842/OddTransversal.lean` -/

/-!
# Petrov's odd-transversal parity lemma

This file develops the finite parity statement used in the proof of Erdős
Problem 842.  A transversal chooses one point from each of finitely many odd
parts.  The relation between distinct parts is symmetric and all of its
bipartite degrees are even.  Petrov's lemma says that an odd number of
transversals have even selected degree at every part.
-/

namespace OddTransversal

variable {I : Type u} (X : I → Type v)

noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- A relation between elements belonging to indexed (and possibly dependent) parts. -/
abbrev CrossRel := ∀ i j : I, X i → X j → Prop

/-- Symmetry of a relation between dependent parts. -/
def Symmetric (cross : CrossRel X) : Prop :=
  ∀ i j xi xj, cross i j xi xj ↔ cross j i xj xi

/-- The selected cross-degree of part `i` in the transversal `f`.

The explicit inequality excludes the diagonal part, so no assumption on
`cross i i` is needed by the parity theorem.
-/
noncomputable def selectedDegree [Fintype I] [DecidableEq I]
    (cross : CrossRel X) (f : ∀ i, X i) (i : I) : ℕ :=
  by
    classical
    exact ((Finset.univ.erase i).filter fun j ↦ cross i j (f i) (f j)).card

/-- A transversal is good when every selected cross-degree is even. -/
def Good [Fintype I] [DecidableEq I]
    (cross : CrossRel X) (f : ∀ i, X i) : Prop :=
  ∀ i, Even (selectedDegree X cross f i)

/-- The bipartite degree from a point of part `i` into part `j`. -/
noncomputable def crossDegree
    (cross : CrossRel X) (i j : I) [Fintype (X j)] (xi : X i) : ℕ :=
  by
    classical
    exact ((Finset.univ : Finset (X j)).filter fun xj ↦ cross i j xi xj).card

/-- The set of good transversals, as a finite subtype. -/
def goodTransversals [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)] (cross : CrossRel X) : Type _ :=
  {f : ∀ i, X i // Good X cross f}

noncomputable instance [Fintype I] [DecidableEq I] [∀ i, Fintype (X i)]
    (cross : CrossRel X) : Fintype (goodTransversals X cross) :=
  by
    classical
    letI : Fintype (∀ i, X i) := Pi.instFintype
    exact Subtype.fintype _

/-! ## Elementary parity interfaces -/

lemma odd_iff_cast_zmod_two_eq_one (m : ℕ) :
    Odd m ↔ (m : ZMod 2) = 1 := by
  constructor
  · rw [Nat.odd_iff]
    intro h
    rw [← ZMod.natCast_mod m 2, h]
    rfl
  · intro h
    rw [Nat.odd_iff]
    exact Nat.mod_eq_of_modEq ((ZMod.natCast_eq_natCast_iff m 1 2).mp h) (by omega)

lemma even_iff_cast_zmod_two_eq_zero (m : ℕ) :
    Even m ↔ (m : ZMod 2) = 0 := by
  constructor
  · rw [Nat.even_iff]
    intro h
    rw [← ZMod.natCast_mod m 2, h]
    rfl
  · intro h
    rw [Nat.even_iff]
    exact Nat.mod_eq_of_modEq ((ZMod.natCast_eq_natCast_iff m 0 2).mp h) (by omega)

lemma cast_card_filter_eq_sum_indicator
    {A : Type*} [Fintype A] (p : A → Prop) [DecidablePred p] :
    ((Finset.univ.filter p).card : ZMod 2) =
      ∑ a : A, if p a then 1 else 0 := by
  simp

lemma cast_card_subtype_eq_sum_indicator
    {A : Type*} [Fintype A] (p : A → Prop) [DecidablePred p] :
    (Fintype.card {a : A // p a} : ZMod 2) =
      ∑ a : A, if p a then 1 else 0 := by
  rw [Fintype.card_subtype]
  exact cast_card_filter_eq_sum_indicator p

lemma indicator_even_degree (m : ℕ) :
    (if Even m then (1 : ZMod 2) else 0) = 1 + (m : ZMod 2) := by
  by_cases h : Even m
  · simp [h, (even_iff_cast_zmod_two_eq_zero m).mp h]
  · have hm : (m : ZMod 2) = 1 :=
      (odd_iff_cast_zmod_two_eq_one m).mp (Nat.not_even_iff_odd.mp h)
    rw [if_neg h, hm]
    decide

lemma indicator_good_eq_prod (cross : CrossRel X)
    [Fintype I] [DecidableEq I]
    (f : ∀ i, X i) :
    (if Good X cross f then (1 : ZMod 2) else 0) =
      ∏ i : I, (1 + (selectedDegree X cross f i : ZMod 2)) := by
  classical
  by_cases h : Good X cross f
  · rw [if_pos h]
    symm
    apply Finset.prod_eq_one
    intro i _
    rw [← indicator_even_degree]
    simp [h i]
  · rw [if_neg h]
    have hn : ¬ ∀ i, Even (selectedDegree X cross f i) := by simpa [Good] using h
    simp only [not_forall] at hn
    obtain ⟨i, hi⟩ := hn
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [← indicator_even_degree]
    simp [hi]

lemma odd_goodTransversals_iff_sum_prod_eq_one
    (cross : CrossRel X) [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)] :
    Odd (Fintype.card (goodTransversals X cross)) ↔
      (∑ f : ∀ i, X i,
        ∏ i : I, (1 + (selectedDegree X cross f i : ZMod 2))) = 1 := by
  classical
  let : Fintype (∀ i, X i) := Pi.instFintype
  change Odd (Fintype.card {f : ∀ i, X i // Good X cross f}) ↔ _
  rw [odd_iff_cast_zmod_two_eq_one,
    cast_card_subtype_eq_sum_indicator (Good X cross)]
  simp_rw [indicator_good_eq_prod]

/-! ## The functional-graph dichotomy behind Petrov's cancellation -/

/-- The simple graph obtained by forgetting the directions and loops of a function. -/
def functionGraph (g : I → I) : SimpleGraph I :=
  SimpleGraph.fromRel fun i j ↦ g i = j ∧ i ≠ j

@[simp] lemma functionGraph_adj (g : I → I) (i j : I) :
    (functionGraph g).Adj i j ↔
      i ≠ j ∧ (g i = j ∨ g j = i) := by
  simp [functionGraph, SimpleGraph.fromRel_adj, eq_comm, and_or_left]
  tauto

private lemma functionGraph_edgeFinset_subset_image
    [Fintype I] [DecidableEq I] (g : I → I) :
    (functionGraph g).edgeFinset ⊆
      ((Finset.univ.filter fun i ↦ g i ≠ i).image fun i ↦ s(i, g i)) := by
  classical
  intro e he
  induction e using Sym2.inductionOn with
  | _ a b =>
      have hab : (functionGraph g).Adj a b := by
        simpa [SimpleGraph.mem_edgeFinset] using he
      rw [functionGraph_adj] at hab
      obtain ⟨hne, hab | hba⟩ := hab
      · have hmove : g a ≠ a := by rw [hab]; exact hne.symm
        apply Finset.mem_image.mpr
        exact ⟨a, by simp [hmove], by simp [hab]⟩
      · have hmove : g b ≠ b := by rw [hba]; exact hne
        apply Finset.mem_image.mpr
        exact ⟨b, by simp [hmove], by simp [hba, Sym2.eq_swap]⟩

private lemma functionGraph_moved_subset_support
    [Fintype I] [DecidableEq I] (g : I → I) :
    ↑(Finset.univ.filter fun i ↦ g i ≠ i) ⊆ (functionGraph g).support := by
  intro i hi
  have hne : g i ≠ i := by simpa using hi
  exact ((functionGraph_adj g i (g i)).mpr ⟨hne.symm, Or.inl rfl⟩).mem_support_left

/-- If the undirected functional graph has no leaf, its moved points are exactly its support. -/
private lemma moved_eq_support_of_no_degree_one
    [Fintype I] [DecidableEq I] (g : I → I)
    (hleaf : ∀ i, (functionGraph g).degree i ≠ 1) :
    (Finset.univ.filter fun i ↦ g i ≠ i) = (functionGraph g).support.toFinset := by
  classical
  let G := functionGraph g
  let moved := Finset.univ.filter fun i ↦ g i ≠ i
  have hedge_moved : G.edgeFinset.card ≤ moved.card := by
    calc
      G.edgeFinset.card ≤ (moved.image fun i ↦ s(i, g i)).card :=
        Finset.card_le_card (functionGraph_edgeFinset_subset_image g)
      _ ≤ moved.card := Finset.card_image_le
  have hmoved_support : moved ⊆ G.support.toFinset := by
    intro i hi
    exact Set.mem_toFinset.mpr (functionGraph_moved_subset_support g hi)
  have hmoved_card : moved.card ≤ G.support.toFinset.card :=
    Finset.card_le_card hmoved_support
  have hdegree : ∀ i ∈ G.support.toFinset, 2 ≤ G.degree i := by
    intro i hi
    have hpos : 0 < G.degree i :=
      (G.degree_pos_iff_mem_support i).mpr (Set.mem_toFinset.mp hi)
    have hone : G.degree i ≠ 1 := by
      exact hleaf i
    omega
  have hsupport_edge : G.support.toFinset.card ≤ G.edgeFinset.card := by
    have hsum_lower : 2 * G.support.toFinset.card ≤
        ∑ i ∈ G.support.toFinset, G.degree i := by
      calc
        2 * G.support.toFinset.card = ∑ _i ∈ G.support.toFinset, 2 := by
          simp [mul_comm]
        _ ≤ ∑ i ∈ G.support.toFinset, G.degree i :=
          Finset.sum_le_sum fun i hi ↦ hdegree i hi
    rw [G.sum_degrees_support_eq_twice_card_edges] at hsum_lower
    omega
  have hcard : moved.card = G.support.toFinset.card := by omega
  exact Finset.eq_of_subset_of_card_le hmoved_support hcard.ge

private lemma bijective_of_no_degree_one
    [Fintype I] (g : I → I)
    (hleaf : ∀ i, (functionGraph g).degree i ≠ 1) :
    Function.Bijective g := by
  classical
  have hmoved := moved_eq_support_of_no_degree_one g hleaf
  have hsurj : Function.Surjective g := by
    intro y
    by_cases hy : g y = y
    · exact ⟨y, hy⟩
    · by_contra hpre
      push Not at hpre
      have hadj : ∀ z, (functionGraph g).Adj y z ↔ z = g y := by
        intro z
        rw [functionGraph_adj]
        constructor
        · rintro ⟨_, h | h⟩
          · exact h.symm
          · exact (hpre z h).elim
        · rintro rfl
          exact ⟨Ne.symm hy, Or.inl rfl⟩
      have hneighbors : (functionGraph g).neighborFinset y = {g y} := by
        ext z
        simpa only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton] using hadj z
      have hdegree : (functionGraph g).degree y = 1 := by
        rw [← (functionGraph g).card_neighborFinset_eq_degree, hneighbors]
        simp
      exact hleaf y hdegree
  exact (Fintype.bijective_iff_surjective_and_card g).mpr ⟨hsurj, rfl⟩

private lemma inverse_ne_of_no_degree_one_of_ne_id
    [Fintype I] (g : I → I)
    (hne : g ≠ id)
    (hleaf : ∀ i, (functionGraph g).degree i ≠ 1) :
    Equiv.ofBijective g (bijective_of_no_degree_one g hleaf) ≠
      (Equiv.ofBijective g (bijective_of_no_degree_one g hleaf)).symm := by
  classical
  let hb := bijective_of_no_degree_one g hleaf
  let e := Equiv.ofBijective g hb
  have hecoe : (e : I → I) = g := Equiv.coe_ofBijective g hb
  change e ≠ e.symm
  intro he
  have hex : ∃ i, g i ≠ i := by
    by_contra hall
    push Not at hall
    apply hne
    funext i
    exact hall i
  obtain ⟨i, hi⟩ := hex
  have hsq_e : e (e i) = i := by
    have h := e.apply_symm_apply i
    rw [← he] at h
    exact h
  have hsq : g (g i) = i := by simpa only [← hecoe] using hsq_e
  have hinj : Function.Injective g := hb.injective
  have hadj : ∀ z, (functionGraph g).Adj i z ↔ z = g i := by
    intro z
    rw [functionGraph_adj]
    constructor
    · rintro ⟨_, h | h⟩
      · exact h.symm
      · exact hinj (h.trans hsq.symm)
    · rintro rfl
      exact ⟨hi.symm, Or.inl rfl⟩
  have hneighbors : (functionGraph g).neighborFinset i = {g i} := by
    ext z
    simpa only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton] using hadj z
  have hdegree : (functionGraph g).degree i = 1 := by
    rw [← (functionGraph g).card_neighborFinset_eq_degree, hneighbors]
    simp
  exact hleaf i hdegree

/-! ## Special pairs and the expansion by functional digraphs -/

/-- A transversal realizes `g` if every non-fixed arrow of `g` is a crossing.  Fixed points
represent the choice of the `1` term at that part. -/
def Realizes (cross : CrossRel X) (g : I → I) (f : ∀ i, X i) : Prop :=
  ∀ i, i ≠ g i → cross i (g i) (f i) (f (g i))

/-- The `ZMod 2` indicator of the fiber of a functional-digraph pattern. -/
noncomputable def patternWeight [Fintype I] [DecidableEq I] [∀ i, Fintype (X i)]
    (cross : CrossRel X) (g : I → I) : ZMod 2 :=
  by
    classical
    letI : Fintype (∀ i, X i) := Pi.instFintype
    exact ∑ f : ∀ i, X i, if Realizes X cross g f then 1 else 0

private lemma indicator_realizes_eq_prod
    [Fintype I] [DecidableEq I]
    (cross : CrossRel X) (g : I → I) (f : ∀ i, X i) :
    (if Realizes X cross g f then (1 : ZMod 2) else 0) =
      ∏ i : I, if i = g i ∨ cross i (g i) (f i) (f (g i)) then 1 else 0 := by
  classical
  by_cases h : Realizes X cross g f
  · rw [if_pos h]
    symm
    apply Finset.prod_eq_one
    intro i _
    by_cases hi : i = g i
    · rw [if_pos (Or.inl hi)]
    · rw [if_pos (Or.inr (h i hi))]
  · rw [if_neg h]
    have hn : ¬ ∀ i, i ≠ g i → cross i (g i) (f i) (f (g i)) := by
      simpa only [Realizes] using h
    push Not at hn
    obtain ⟨i, hi, hcross⟩ := hn
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi, hcross]

private lemma sum_one_or_cross
    [Fintype I] [DecidableEq I]
    (cross : CrossRel X) (f : ∀ i, X i) (i : I) :
    (∑ j : I, (if i = j ∨ cross i j (f i) (f j) then (1 : ZMod 2) else 0)) =
      1 + (selectedDegree X cross f i : ZMod 2) := by
  classical
  have herase :
      (∑ j ∈ (Finset.univ.erase i),
        (if i = j ∨ cross i j (f i) (f j) then (1 : ZMod 2) else 0)) =
        (selectedDegree X cross f i : ZMod 2) := by
    rw [selectedDegree, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    congr 1
    exact propext (or_iff_right (Ne.symm hji))
  calc
    (∑ j : I, (if i = j ∨ cross i j (f i) (f j) then (1 : ZMod 2) else 0)) =
        (∑ j ∈ (Finset.univ.erase i),
          (if i = j ∨ cross i j (f i) (f j) then (1 : ZMod 2) else 0)) + 1 := by
            symm
            convert Finset.sum_erase_add Finset.univ
              (fun j ↦ (if i = j ∨ cross i j (f i) (f j) then (1 : ZMod 2) else 0))
              (Finset.mem_univ i) using 1
            simp
    _ = 1 + (selectedDegree X cross f i : ZMod 2) := by rw [herase, add_comm]

/-- Expanding the even-degree indicators gives the sum over functional-digraph patterns. -/
lemma sum_patternWeight_eq_sum_good_indicator
    [Fintype I] [DecidableEq I] [∀ i, Fintype (X i)]
    (cross : CrossRel X) :
    (∑ g : I → I, patternWeight X cross g) =
      ∑ f : ∀ i, X i,
        ∏ i : I, (1 + (selectedDegree X cross f i : ZMod 2)) := by
  classical
  let : Fintype (I → I) := Pi.instFintype
  let : Fintype (∀ i, X i) := Pi.instFintype
  simp only [patternWeight]
  rw [Finset.sum_comm]
  apply Fintype.sum_congr
  intro f
  simp_rw [indicator_realizes_eq_prod]
  let coord : I → I → ZMod 2 := fun i j ↦
    if i = j ∨ cross i j (f i) (f j) then 1 else 0
  calc
    (∑ g : I → I, ∏ i : I,
        (if i = g i ∨ cross i (g i) (f i) (f (g i)) then 1 else 0)) =
        ∏ i : I, ∑ j : I, coord i j := (Fintype.prod_sum coord).symm
    _ = ∏ i : I, (1 + (selectedDegree X cross f i : ZMod 2)) := by
      apply Finset.prod_congr rfl
      intro i _
      exact sum_one_or_cross X cross f i

/-! ## Reversal of the leafless patterns -/

/-- Reverse every arrow when `g` is a permutation; leave nonpermutations unchanged. -/
noncomputable def reversePattern [Fintype I] (g : I → I) : I → I :=
  if h : Function.Bijective g then
    (Equiv.ofBijective g h).symm
  else g

lemma reversePattern_eq_of_bijective [Fintype I] (g : I → I)
    (h : Function.Bijective g) :
    reversePattern g = (Equiv.ofBijective g h).symm := by
  classical
  rw [reversePattern, dif_pos h]

lemma reversePattern_apply_apply [Fintype I] (g : I → I)
    (h : Function.Bijective g) (i : I) :
    reversePattern g (g i) = i := by
  rw [reversePattern_eq_of_bijective g h]
  exact (Equiv.ofBijective g h).symm_apply_apply i

lemma apply_reversePattern_apply [Fintype I] (g : I → I)
    (h : Function.Bijective g) (i : I) :
    g (reversePattern g i) = i := by
  rw [reversePattern_eq_of_bijective g h]
  exact (Equiv.ofBijective g h).apply_symm_apply i

lemma reversePattern_bijective [Fintype I] (g : I → I)
    (h : Function.Bijective g) :
    Function.Bijective (reversePattern g) := by
  rw [reversePattern_eq_of_bijective g h]
  exact (Equiv.ofBijective g h).symm.bijective

lemma reversePattern_involutive [Fintype I] :
    Function.Involutive (reversePattern : (I → I) → I → I) := by
  classical
  intro g
  by_cases h : Function.Bijective g
  · apply funext
    intro i
    have hr := reversePattern_bijective g h
    apply hr.injective
    rw [apply_reversePattern_apply (reversePattern g) hr]
    rw [reversePattern_apply_apply g h]
  · have hre : reversePattern g = g := by rw [reversePattern, dif_neg h]
    exact (congrArg reversePattern hre).trans hre

lemma functionGraph_reversePattern [Fintype I]
    (g : I → I) (h : Function.Bijective g) :
    functionGraph (reversePattern g) = functionGraph g := by
  ext i j
  simp only [functionGraph_adj]
  constructor
  · rintro ⟨hij, hri | hrj⟩
    · exact ⟨hij, Or.inr (by
        rw [← hri]
        exact apply_reversePattern_apply g h i)⟩
    · exact ⟨hij, Or.inl (by
        rw [← hrj]
        exact apply_reversePattern_apply g h j)⟩
  · rintro ⟨hij, hgi | hgj⟩
    · exact ⟨hij, Or.inr (by
        rw [← hgi]
        exact reversePattern_apply_apply g h i)⟩
    · exact ⟨hij, Or.inl (by
        rw [← hgj]
        exact reversePattern_apply_apply g h j)⟩

lemma realizes_reversePattern_iff [Fintype I]
    (cross : CrossRel X) (hsym : Symmetric X cross)
    (g : I → I) (h : Function.Bijective g) (f : ∀ i, X i) :
    Realizes X cross (reversePattern g) f ↔ Realizes X cross g f := by
  constructor
  · intro hr i hi
    have hrev : reversePattern g (g i) = i := reversePattern_apply_apply g h i
    have hne : g i ≠ reversePattern g (g i) := by simpa only [hrev] using hi.symm
    have hc := hr (g i) hne
    rw [hrev] at hc
    exact (hsym i (g i) (f i) (f (g i))).mpr hc
  · intro hg i hi
    have happ : g (reversePattern g i) = i := apply_reversePattern_apply g h i
    have hne : reversePattern g i ≠ g (reversePattern g i) := by
      simpa only [happ] using hi.symm
    have hc := hg (reversePattern g i) hne
    rw [happ] at hc
    exact (hsym i (reversePattern g i) (f i) (f (reversePattern g i))).mpr hc

lemma patternWeight_reversePattern [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    (cross : CrossRel X) (hsym : Symmetric X cross)
    (g : I → I) (h : Function.Bijective g) :
    patternWeight X cross (reversePattern g) = patternWeight X cross g := by
  classical
  let : Fintype (∀ i, X i) := Pi.instFintype
  simp only [patternWeight]
  apply Finset.sum_congr rfl
  intro f _
  rw [if_congr (realizes_reversePattern_iff X cross hsym g h f) rfl rfl]

lemma reversePattern_ne_of_no_degree_one_of_ne_id
    [Fintype I] (g : I → I)
    (hne : g ≠ id)
    (hleaf : ∀ i, (functionGraph g).degree i ≠ 1) :
    reversePattern g ≠ g := by
  classical
  let hb := bijective_of_no_degree_one g hleaf
  let e := Equiv.ofBijective g hb
  have hre : reversePattern g = e.symm := reversePattern_eq_of_bijective g hb
  have hcoe : (e : I → I) = g := Equiv.coe_ofBijective g hb
  intro h
  apply inverse_ne_of_no_degree_one_of_ne_id g hne hleaf
  ext i
  change e i = e.symm i
  rw [hcoe, ← h, hre]

lemma reversePattern_id [Fintype I] : reversePattern (id : I → I) = id := by
  funext i
  simpa using reversePattern_apply_apply (id : I → I) Function.bijective_id i

lemma patternWeight_id [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    (cross : CrossRel X) (hodd : ∀ i, Odd (Fintype.card (X i))) :
    patternWeight X cross id = 1 := by
  classical
  let : Fintype (∀ i, X i) := Pi.instFintype
  have hreal : ∀ f : ∀ i, X i, Realizes X cross id f := by
    intro f i hi
    exact (hi rfl).elim
  simp only [patternWeight, hreal, if_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  rw [Fintype.card_pi, Nat.cast_prod]
  apply Finset.prod_eq_one
  intro i _
  exact (odd_iff_cast_zmod_two_eq_one _).mp (hodd i)

/-- The patterns paired by reversal: nonidentity patterns whose functional graph has no leaf. -/
def IsReversalPattern [Fintype I] [DecidableEq I] (g : I → I) : Prop :=
  g ≠ id ∧ ∀ i, (functionGraph g).degree i ≠ 1

noncomputable def reversalPatterns [Fintype I] [DecidableEq I] : Finset (I → I) := by
  classical
  letI : Fintype (I → I) := Pi.instFintype
  exact Finset.univ.filter IsReversalPattern

@[simp] lemma mem_reversalPatterns [Fintype I] [DecidableEq I] (g : I → I) :
    g ∈ (reversalPatterns : Finset (I → I)) ↔ IsReversalPattern g := by
  classical
  simp [reversalPatterns]

lemma sum_patternWeight_reversalPatterns_eq_zero
    [Fintype I] [DecidableEq I] [∀ i, Fintype (X i)]
    (cross : CrossRel X) (hsym : Symmetric X cross) :
    ∑ g ∈ (reversalPatterns : Finset (I → I)), patternWeight X cross g = 0 := by
  classical
  let : Fintype (I → I) := Pi.instFintype
  apply Finset.sum_involution (fun g _ ↦ reversePattern g)
  · intro g hg
    have hs : IsReversalPattern g := (mem_reversalPatterns g).mp hg
    have hb := bijective_of_no_degree_one g hs.2
    rw [patternWeight_reversePattern X cross hsym g hb]
    change patternWeight X cross g + patternWeight X cross g = 0
    calc
      patternWeight X cross g + patternWeight X cross g =
          (2 : ZMod 2) * patternWeight X cross g := (two_mul _).symm
      _ = 0 := by rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
  · intro g hg _
    have hs : IsReversalPattern g := (mem_reversalPatterns g).mp hg
    exact reversePattern_ne_of_no_degree_one_of_ne_id g hs.1 hs.2
  · intro g _
    exact reversePattern_involutive g
  · intro g hg
    have hs : IsReversalPattern g := (mem_reversalPatterns g).mp hg
    have hb := bijective_of_no_degree_one g hs.2
    apply (mem_reversalPatterns (reversePattern g)).mpr
    constructor
    · intro hrid
      apply hs.1
      calc
        g = reversePattern (reversePattern g) := (reversePattern_involutive g).symm
        _ = reversePattern id := congrArg reversePattern hrid
        _ = id := reversePattern_id
    · intro i hi
      have hgraph := functionGraph_reversePattern g hb
      have := hs.2 i
      rw [hgraph] at hi
      exact this hi

/-! ## Even fibers at a leaf -/

/-- `p` is a leaf with unique distinct neighbour `q` among the nonloop arcs of `g`. -/
def IsLeaf (g : I → I) (p q : I) : Prop :=
  p ≠ q ∧
    (g p = q ∨ g q = p) ∧
    ∀ i, i ≠ g i → (i = p ∨ g i = p) →
      (i = p ∧ g i = q) ∨ (i = q ∧ g i = p)

lemma exists_isLeaf_of_degree_eq_one [Fintype I]
    (g : I → I) {p : I} (hdegree : (functionGraph g).degree p = 1) :
    ∃ q, IsLeaf g p q := by
  classical
  obtain ⟨q, hpq, huniq⟩ :=
    SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdegree
  have hpq' := (functionGraph_adj g p q).mp hpq
  refine ⟨q, hpq'.1, hpq'.2, ?_⟩
  intro i hi hinc
  rcases hinc with rfl | htarget
  · have hadj : (functionGraph g).Adj i (g i) :=
      (functionGraph_adj g i (g i)).mpr ⟨hi, Or.inl rfl⟩
    exact Or.inl ⟨rfl, huniq (g i) hadj⟩
  · have hip : i ≠ p := by simpa [htarget] using hi
    have hadj : (functionGraph g).Adj p i :=
      (functionGraph_adj g p i).mpr ⟨hip.symm, Or.inr htarget⟩
    exact Or.inr ⟨huniq i hadj, htarget⟩

/-- Dependent assignments away from one distinguished index. -/
abbrev Away (p : I) := ∀ i : {i : I // i ≠ p}, X i

/-- Extend an assignment away from `p` by a chosen value at `p`. -/
noncomputable def extendAway (p : I) (rest : Away X p) (xp : X p) : ∀ i, X i :=
  fun i ↦ if h : i = p then h.symm ▸ xp else rest ⟨i, h⟩

@[simp] lemma extendAway_same (p : I) (rest : Away X p) (xp : X p) :
    extendAway X p rest xp p = xp := by
  simp [extendAway]

@[simp] lemma extendAway_ne (p : I) (rest : Away X p) (xp : X p)
    {i : I} (hi : i ≠ p) :
    extendAway X p rest xp i = rest ⟨i, hi⟩ := by
  simp [extendAway, hi]

/-- The part of the realization condition supported completely away from `p`. -/
def RealizesAway (cross : CrossRel X) (g : I → I) (p : I) (rest : Away X p) : Prop :=
  ∀ i (_hi : i ≠ g i) (hip : i ≠ p) (hgp : g i ≠ p),
    cross i (g i) (rest ⟨i, hip⟩) (rest ⟨g i, hgp⟩)

lemma realizes_extendAway_iff
    (cross : CrossRel X) (hsym : Symmetric X cross)
    (g : I → I) {p q : I} (hleaf : IsLeaf g p q)
    (rest : Away X p) (xp : X p) :
    Realizes X cross g (extendAway X p rest xp) ↔
      RealizesAway X cross g p rest ∧
        cross p q xp (rest ⟨q, hleaf.1.symm⟩) := by
  classical
  constructor
  · intro hreal
    constructor
    · intro i hi hip hgp
      simpa [extendAway, hip, hgp] using hreal i hi
    · rcases hleaf.2.1 with hpq | hqp
      · have hpn : p ≠ g p := by simpa [hpq] using hleaf.1
        have hr := hreal p hpn
        rw [hpq] at hr
        rw [extendAway_same, extendAway_ne X p rest xp hleaf.1.symm] at hr
        exact hr
      · have hqn : q ≠ g q := by simpa [hqp] using hleaf.1.symm
        have hc := hreal q hqn
        rw [hqp] at hc
        rw [extendAway_ne X p rest xp hleaf.1.symm, extendAway_same] at hc
        exact (hsym q p (rest ⟨q, hleaf.1.symm⟩) xp).mp hc
  · rintro ⟨haway, hpqCross⟩ i hi
    by_cases hip : i = p
    · subst i
      have hinc := hleaf.2.2 p hi (Or.inl rfl)
      rcases hinc with h | h
      · rw [h.2, extendAway_same, extendAway_ne X p rest xp hleaf.1.symm]
        exact hpqCross
      · exact (hleaf.1 h.1).elim
    · by_cases hgp : g i = p
      · have hinc := hleaf.2.2 i hi (Or.inr hgp)
        rcases hinc with h | h
        · exact (hip h.1).elim
        · have hiq : i = q := h.1
          subst i
          have hc := (hsym p q xp (rest ⟨q, hleaf.1.symm⟩)).mp hpqCross
          rw [hgp, extendAway_ne X p rest xp hleaf.1.symm, extendAway_same]
          exact hc
      · simpa [extendAway, hip, hgp] using haway i hi hip hgp

private lemma even_leaf_fiber
    [∀ i, Fintype (X i)]
    (cross : CrossRel X) (hsym : Symmetric X cross)
    (heven : ∀ i j (xi : X i), i ≠ j → Even (crossDegree X cross i j xi))
    (g : I → I) {p q : I} (hleaf : IsLeaf g p q) (rest : Away X p) :
    Even (Fintype.card
      {xp : X p // Realizes X cross g (extendAway X p rest xp)}) := by
  classical
  by_cases haway : RealizesAway X cross g p rest
  · have hpred : ∀ xp : X p,
        Realizes X cross g (extendAway X p rest xp) ↔
          cross q p (rest ⟨q, hleaf.1.symm⟩) xp := by
      intro xp
      rw [realizes_extendAway_iff X cross hsym g hleaf rest xp]
      rw [and_iff_right haway]
      exact hsym p q xp (rest ⟨q, hleaf.1.symm⟩)
    rw [Fintype.card_subtype]
    have hfilter :
        (Finset.univ.filter fun xp : X p ↦
          Realizes X cross g (extendAway X p rest xp)) =
        Finset.univ.filter fun xp : X p ↦
          cross q p (rest ⟨q, hleaf.1.symm⟩) xp := by
      ext xp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hpred xp
    change Even ((Finset.univ.filter fun xp : X p ↦
      Realizes X cross g (extendAway X p rest xp)).card)
    rw [hfilter]
    exact heven q p (rest ⟨q, hleaf.1.symm⟩) hleaf.1.symm
  · have : IsEmpty {xp : X p // Realizes X cross g (extendAway X p rest xp)} :=
      ⟨fun xp ↦ haway
        ((realizes_extendAway_iff X cross hsym g hleaf rest xp.1).mp xp.2).1⟩
    simp

/-- Split a dependent transversal into its value at `p` and its restriction away from `p`. -/
noncomputable def piEquivSigmaAway (p : I) :
    (∀ i, X i) ≃ Σ _rest : Away X p, X p where
  toFun f := ⟨fun i ↦ f i, f p⟩
  invFun z := extendAway X p z.1 z.2
  left_inv f := by
    funext i
    by_cases hi : i = p
    · subst i
      simp
    · simp [extendAway, hi]
  right_inv z := by
    rcases z with ⟨rest, xp⟩
    apply Sigma.ext
    · funext i
      exact extendAway_ne X p rest xp i.property
    · simp

noncomputable def realizerEquivSigmaFiber [Fintype I] [∀ i, Fintype (X i)]
    (cross : CrossRel X) (g : I → I) (p : I) :
    {f : ∀ i, X i // Realizes X cross g f} ≃
      Σ rest : Away X p,
        {xp : X p // Realizes X cross g (extendAway X p rest xp)} := by
  let e := piEquivSigmaAway X p
  let eSub : {f : ∀ i, X i // Realizes X cross g f} ≃
      {z : Σ _rest : Away X p, X p //
        Realizes X cross g (extendAway X p z.1 z.2)} :=
    e.subtypeEquiv fun f ↦ by
      have heq : extendAway X p (e f).1 (e f).2 = f := e.symm_apply_apply f
      rw [heq]
  exact eSub.trans
    { toFun := fun z ↦ ⟨z.1.1, ⟨z.1.2, z.2⟩⟩
      invFun := fun z ↦ ⟨⟨z.1, z.2.1⟩, z.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

lemma even_card_realizer_of_leaf
    [Fintype I] [DecidableEq I] [∀ i, Fintype (X i)]
    (cross : CrossRel X) (hsym : Symmetric X cross)
    (heven : ∀ i j (xi : X i), i ≠ j → Even (crossDegree X cross i j xi))
    (g : I → I) {p q : I} (hleaf : IsLeaf g p q) :
    Even (Fintype.card {f : ∀ i, X i // Realizes X cross g f}) := by
  classical
  rw [Fintype.card_congr (realizerEquivSigmaFiber X cross g p), Fintype.card_sigma]
  induction (Finset.univ : Finset (Away X p)) using Finset.induction_on with
  | empty => simp
  | @insert rest s hrest ih =>
      rw [Finset.sum_insert hrest]
      exact (even_leaf_fiber X cross hsym heven g hleaf rest).add ih

lemma patternWeight_eq_zero_of_degree_eq_one
    [Fintype I] [DecidableEq I] [∀ i, Fintype (X i)]
    (cross : CrossRel X) (hsym : Symmetric X cross)
    (heven : ∀ i j (xi : X i), i ≠ j → Even (crossDegree X cross i j xi))
    (g : I → I) {p : I} (hdegree : (functionGraph g).degree p = 1) :
    patternWeight X cross g = 0 := by
  classical
  let : Fintype (∀ i, X i) := Pi.instFintype
  obtain ⟨q, hleaf⟩ := exists_isLeaf_of_degree_eq_one g hdegree
  have he := even_card_realizer_of_leaf X cross hsym heven g hleaf
  calc
    patternWeight X cross g =
        (Fintype.card {f : ∀ i, X i // Realizes X cross g f} : ZMod 2) := by
          symm
          exact cast_card_subtype_eq_sum_indicator (Realizes X cross g)
    _ = 0 := (even_iff_cast_zmod_two_eq_zero _).mp he

/-! ## Petrov's odd-transversal theorem -/

private lemma sum_patternWeight_eq_one
    [Fintype I] [DecidableEq I] [∀ i, Fintype (X i)]
    (cross : CrossRel X) (hsym : Symmetric X cross)
    (hodd : ∀ i, Odd (Fintype.card (X i)))
    (heven : ∀ i j (xi : X i), i ≠ j → Even (crossDegree X cross i j xi)) :
    (∑ g : I → I, patternWeight X cross g) = 1 := by
  classical
  let : Fintype (I → I) := Pi.instFintype
  let covered : Finset (I → I) := {id} ∪ reversalPatterns
  have hcovered : covered ⊆ Finset.univ := fun _ _ ↦ Finset.mem_univ _
  have hzero : ∀ g ∈ (Finset.univ : Finset (I → I)), g ∉ covered →
      patternWeight X cross g = 0 := by
    intro g _ hg
    have hid : g ≠ id := by
      intro h
      apply hg
      simp [covered, h]
    have hnrev : ¬ IsReversalPattern g := by
      intro hr
      apply hg
      simp [covered, hr]
    have hnotleafless : ¬ ∀ i, (functionGraph g).degree i ≠ 1 := by
      intro hall
      exact hnrev ⟨hid, hall⟩
    push Not at hnotleafless
    obtain ⟨p, hp⟩ := hnotleafless
    exact patternWeight_eq_zero_of_degree_eq_one X cross hsym heven g hp
  have hrestrict :
      ∑ g ∈ covered, patternWeight X cross g =
        ∑ g : I → I, patternWeight X cross g :=
    Finset.sum_subset hcovered hzero
  have hid_not_mem : (id : I → I) ∉ (reversalPatterns : Finset (I → I)) := by
    intro h
    have hr := (mem_reversalPatterns (id : I → I)).mp h
    exact hr.1 rfl
  have hdisj : Disjoint ({id} : Finset (I → I)) reversalPatterns := by
    rwa [Finset.disjoint_singleton_left]
  calc
    (∑ g : I → I, patternWeight X cross g) =
        ∑ g ∈ covered, patternWeight X cross g := hrestrict.symm
    _ = patternWeight X cross id +
        ∑ g ∈ (reversalPatterns : Finset (I → I)), patternWeight X cross g := by
          rw [show covered = {id} ∪ reversalPatterns from rfl,
            Finset.sum_union hdisj, Finset.sum_singleton]
    _ = 1 := by
      rw [patternWeight_id X cross hodd,
        sum_patternWeight_reversalPatterns_eq_zero X cross hsym, add_zero]

/-- **Petrov's odd-transversal lemma.**

Choose one point from every odd finite part.  If the crossing relation is symmetric and every
vertex has even degree into every other part, then an odd number of selections have even selected
degree at every part.
-/
theorem odd_goodTransversals
    [Fintype I] [DecidableEq I] [∀ i, Fintype (X i)]
    (cross : CrossRel X) (hsym : Symmetric X cross)
    (hodd : ∀ i, Odd (Fintype.card (X i)))
    (heven : ∀ i j (xi : X i), i ≠ j → Even (crossDegree X cross i j xi)) :
    Odd (Fintype.card (goodTransversals X cross)) := by
  rw [odd_goodTransversals_iff_sum_prod_eq_one]
  rw [← sum_patternWeight_eq_sum_good_indicator]
  exact sum_patternWeight_eq_one X cross hsym hodd heven

/-- Specialization used for triangle edges: there are three choices in every indexed part. -/
theorem odd_goodTransversals_fin_three (n : ℕ)
    (cross : CrossRel (fun _ : Fin n ↦ Fin 3))
    (hsym : Symmetric (fun _ : Fin n ↦ Fin 3) cross)
    (heven : ∀ i j (xi : Fin 3), i ≠ j →
      Even (crossDegree (fun _ : Fin n ↦ Fin 3) cross i j xi)) :
    Odd (Fintype.card
      (goodTransversals (fun _ : Fin n ↦ Fin 3) cross)) := by
  apply odd_goodTransversals (fun _ : Fin n ↦ Fin 3) cross hsym
  · intro i
    change Odd 3
    exact ⟨1, rfl⟩
  · exact heven

/-- Finset-cardinality form of the `Fin n`/`Fin 3` specialization. -/
theorem odd_card_good_filter_fin_three (n : ℕ)
    (cross : CrossRel (fun _ : Fin n ↦ Fin 3))
    (hsym : Symmetric (fun _ : Fin n ↦ Fin 3) cross)
    (heven : ∀ i j (xi : Fin 3), i ≠ j →
      Even (crossDegree (fun _ : Fin n ↦ Fin 3) cross i j xi)) :
    Odd ((Finset.univ.filter fun f : Fin n → Fin 3 ↦
      Good (fun _ : Fin n ↦ Fin 3) cross f).card) := by
  rw [← Fintype.card_subtype]
  exact odd_goodTransversals_fin_three n cross hsym heven

end OddTransversal

/-! ### Upstream module `ErdosProblems/Erdos842/ChordCrossing.lean` -/

/-!
# Crossing parities for chords in cyclic order

Vertices are represented by `Fin m` in their order around the Hamiltonian
cycle.  Two chords cross when exactly one endpoint of the second chord lies in
the open linear interval cut out by the endpoints of the first.  This is the
usual alternating-endpoints definition and is independent of which endpoint
of either chord is listed first.

The first part of the file proves the local parity input to Petrov's
odd-transversal theorem: a fixed chord crosses either zero or two sides of a
triangle, counted modulo two.  The second part treats a family of disjoint
chords and relates even crossing degree to the two globally alternating
endpoint orientations.
-/

namespace ChordCrossing

/-! ## Chords in an ambient finite cyclic order -/

/-- `Between a b x` means that `x` lies strictly between `a` and `b` in the
linear order obtained by cutting the cyclic order anywhere outside the three
points.  The definition is symmetric in `a` and `b`. -/
abbrev Between {m : ℕ} (a b x : Fin m) : Prop :=
  (a < x ∧ x < b) ∨ (b < x ∧ x < a)

/-- The side of the chord `ab` on which `x` lies, with the open interval as
one side. -/
def side {m : ℕ} (a b x : Fin m) : Bool :=
  decide (Between a b x)

/-- Chords `ab` and `cd` cross when exactly one of `c,d` is strictly between
`a,b`. -/
def Crosses {m : ℕ} (a b c d : Fin m) : Prop :=
  (Between a b c ∧ ¬ Between a b d) ∨
    (Between a b d ∧ ¬ Between a b c)

instance {m : ℕ} (a b c d : Fin m) : Decidable (Crosses a b c d) :=
  inferInstanceAs (Decidable
    ((Between a b c ∧ ¬ Between a b d) ∨
      (Between a b d ∧ ¬ Between a b c)))

lemma crosses_iff_side_ne {m : ℕ} (a b c d : Fin m) :
    Crosses a b c d ↔ side a b c ≠ side a b d := by
  simp only [Crosses, side]
  by_cases hc : Between a b c <;> by_cases hd : Between a b d <;> simp [hc, hd]

@[simp]
lemma between_left_self {m : ℕ} (a b : Fin m) : ¬ Between a b a := by
  simp [Between]

@[simp]
lemma between_right_self {m : ℕ} (a b : Fin m) : ¬ Between a b b := by
  simp [Between]

/-- Alternating endpoints is symmetric between the two chords.  Endpoint
disjointness is exactly what is needed at the boundary cases of the cut. -/
lemma crosses_comm_of_endpoint_ne {m : ℕ} {a b c d : Fin m}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Crosses a b c d ↔ Crosses c d a b := by
  simp only [Crosses, Between]
  omega

/-! ## The three sides of a triangle -/

/-- The side of a triangle opposite `k`.  As `k` runs through `Fin 3`, these
are the three unordered sides, each exactly once. -/
def triangleSide {m : ℕ} (t : Fin 3 → Fin m) (k : Fin 3) : Fin m × Fin m :=
  (t (k + 1), t (k + 2))

/-- Crossing relation on the three side choices of indexed triangles. -/
def triangleCrossRel {m : ℕ} {I : Type u} (triangle : I → Fin 3 → Fin m) :
    OddTransversal.CrossRel (fun _ : I ↦ Fin 3) :=
  fun i j ei ej ↦
    Crosses (triangleSide (triangle i) ei).1 (triangleSide (triangle i) ei).2
      (triangleSide (triangle j) ej).1 (triangleSide (triangle j) ej).2

/-- Around a 3-cycle, the number of changes of any Boolean label is even.
This is the local reason a chord crosses an even number of triangle sides. -/
lemma even_bool_changes_three (p : Fin 3 → Bool) :
    Even (((Finset.univ : Finset (Fin 3)).filter fun k ↦
      p (k + 1) ≠ p (k + 2)).card) := by
  classical
  rw [OddTransversal.even_iff_cast_zmod_two_eq_zero,
    OddTransversal.cast_card_filter_eq_sum_indicator]
  simp only [Fin.sum_univ_succ]
  cases h0 : p 0 <;> cases h1 : p 1 <;> cases h2 : p 2 <;>
    simp only [Fin.isValue, zero_add, ne_eq, ite_not, Fin.succ_zero_eq_one,
      Fin.reduceAdd, Fin.succ_one_eq_two, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero] <;> decide +revert

/-- A fixed chord crosses an even number (necessarily zero or two) of the
three sides of any triangle. -/
lemma even_triangle_crossings {m : ℕ} (a b : Fin m) (t : Fin 3 → Fin m) :
    Even (((Finset.univ : Finset (Fin 3)).filter fun k ↦
      Crosses a b (triangleSide t k).1 (triangleSide t k).2).card) := by
  simpa only [crosses_iff_side_ne, triangleSide] using
    even_bool_changes_three (fun k ↦ side a b (t k))

/-- The local even-degree hypothesis in the exact form expected by
`OddTransversal.crossDegree`. -/
lemma triangle_crossDegree_even {m : ℕ} {I : Type u}
    (triangle : I → Fin 3 → Fin m) (i j : I) (ei : Fin 3) :
    Even (OddTransversal.crossDegree (fun _ : I ↦ Fin 3)
      (triangleCrossRel triangle) i j ei) := by
  unfold OddTransversal.crossDegree triangleCrossRel
  convert even_triangle_crossings
    (triangleSide (triangle i) ei).1 (triangleSide (triangle i) ei).2 (triangle j) using 1
  congr 1
  ext k
  simp

/-! ## A disjoint family of selected chords -/

/-- The two endpoints belonging to each chord. -/
abbrev Endpoint (I : Type u) := I × Fin 2

/-- Crossing of two chords after all selected endpoints have been enumerated
in their cyclic order. -/
def selectedCrosses {I : Type u} [Fintype I]
    (cyclicOrder : Endpoint I ≃ Fin (2 * Fintype.card I)) (i j : I) : Prop :=
  Crosses (cyclicOrder (i, 0)) (cyclicOrder (i, 1))
    (cyclicOrder (j, 0)) (cyclicOrder (j, 1))

instance {I : Type u} [Fintype I]
    (cyclicOrder : Endpoint I ≃ Fin (2 * Fintype.card I)) (i j : I) :
    Decidable (selectedCrosses cyclicOrder i j) := by
  unfold selectedCrosses
  infer_instance

/-- Crossing degree in a selected chord family.  Including `i` itself does
not alter the count, since a chord does not cross itself. -/
def selectedCrossingDegree {I : Type u} [Fintype I]
    (cyclicOrder : Endpoint I ≃ Fin (2 * Fintype.card I)) (i : I) : ℕ :=
  ((Finset.univ : Finset I).filter fun j ↦ selectedCrosses cyclicOrder i j).card

@[simp]
lemma not_selectedCrosses_self {I : Type u} [Fintype I]
    (cyclicOrder : Endpoint I ≃ Fin (2 * Fintype.card I)) (i : I) :
    ¬ selectedCrosses cyclicOrder i i := by
  simp [selectedCrosses, Crosses]

/-- The diagonal-free form of the selected crossing degree. -/
lemma selectedCrossingDegree_eq_erase
    {I : Type u} [Fintype I] [DecidableEq I]
    (cyclicOrder : Endpoint I ≃ Fin (2 * Fintype.card I)) (i : I) :
    selectedCrossingDegree cyclicOrder i =
      ((Finset.univ.erase i).filter fun j ↦ selectedCrosses cyclicOrder i j).card := by
  classical
  unfold selectedCrossingDegree
  apply congrArg Finset.card
  ext j
  by_cases hji : j = i
  · subst j
    simp
  · simp [hji]

/-- Number of selected endpoints strictly between the two endpoints of chord
`i` in the linear representative of the cyclic order. -/
def insideEndpointCount {I : Type u} [Fintype I]
    (cyclicOrder : Endpoint I ≃ Fin (2 * Fintype.card I)) (i : I) : ℕ :=
  ((Finset.univ : Finset (Endpoint I)).filter fun p ↦
    Between (cyclicOrder (i, 0)) (cyclicOrder (i, 1)) (cyclicOrder p)).card

private lemma pair_indicator_eq_crossing_indicator {m : ℕ} (a b c d : Fin m) :
    ((if Between a b c then 1 else 0) + (if Between a b d then 1 else 0) : ZMod 2) =
      if Crosses a b c d then 1 else 0 := by
  by_cases hc : Between a b c <;> by_cases hd : Between a b d <;>
    norm_num [Crosses, hc, hd]
  decide

/-- Modulo two, an intervening endpoint contributes precisely when its chord
crosses the fixed chord. -/
lemma cast_insideEndpointCount_eq_cast_selectedCrossingDegree
    {I : Type u} [Fintype I]
    (cyclicOrder : Endpoint I ≃ Fin (2 * Fintype.card I)) (i : I) :
    (insideEndpointCount cyclicOrder i : ZMod 2) =
      (selectedCrossingDegree cyclicOrder i : ZMod 2) := by
  classical
  let a := cyclicOrder (i, 0)
  let b := cyclicOrder (i, 1)
  calc
    (insideEndpointCount cyclicOrder i : ZMod 2) =
        ∑ p : Endpoint I,
          if Between a b (cyclicOrder p) then 1 else 0 := by
      exact OddTransversal.cast_card_filter_eq_sum_indicator _
    _ = ∑ j : I,
        ((if Between a b (cyclicOrder (j, 0)) then 1 else 0) +
          if Between a b (cyclicOrder (j, 1)) then 1 else 0) := by
      rw [Fintype.sum_prod_type]
      apply Fintype.sum_congr
      intro j
      rw [Fin.sum_univ_two]
    _ = ∑ j : I, if selectedCrosses cyclicOrder i j then 1 else 0 := by
      apply Fintype.sum_congr
      intro j
      simpa only [selectedCrosses, a, b] using
        pair_indicator_eq_crossing_indicator a b
          (cyclicOrder (j, 0)) (cyclicOrder (j, 1))
    _ = (selectedCrossingDegree cyclicOrder i : ZMod 2) := by
      symm
      exact OddTransversal.cast_card_filter_eq_sum_indicator _

/-- Crossing degree is even exactly when the number of endpoints between the
ends of the chord is even. -/
lemma even_selectedCrossingDegree_iff_even_insideEndpointCount
    {I : Type u} [Fintype I]
    (cyclicOrder : Endpoint I ≃ Fin (2 * Fintype.card I)) (i : I) :
    Even (selectedCrossingDegree cyclicOrder i) ↔
      Even (insideEndpointCount cyclicOrder i) := by
  rw [OddTransversal.even_iff_cast_zmod_two_eq_zero,
    OddTransversal.even_iff_cast_zmod_two_eq_zero,
    cast_insideEndpointCount_eq_cast_selectedCrossingDegree]

/-! ## Alternating endpoint signs -/

/-- Enumerating the endpoints transports the open interval between the ends
of a chord to the corresponding interval in `Fin`. -/
lemma insideEndpointCount_eq
    {I : Type u} [Fintype I]
    (cyclicOrder : Endpoint I ≃ Fin (2 * Fintype.card I)) (i : I) :
    insideEndpointCount cyclicOrder i =
      if cyclicOrder (i, 0) < cyclicOrder (i, 1) then
        (cyclicOrder (i, 1)).val - (cyclicOrder (i, 0)).val - 1
      else
        (cyclicOrder (i, 0)).val - (cyclicOrder (i, 1)).val - 1 := by
  classical
  let a := cyclicOrder (i, 0)
  let b := cyclicOrder (i, 1)
  by_cases hab : a < b
  · rw [if_pos hab]
    calc
      insideEndpointCount cyclicOrder i =
          Fintype.card {p : Endpoint I // Between a b (cyclicOrder p)} := by
        symm
        exact Fintype.card_subtype _
      _ = Fintype.card {x : Fin (2 * Fintype.card I) // a < x ∧ x < b} := by
        apply Fintype.card_congr
        exact cyclicOrder.subtypeEquiv fun p ↦ by
          simp only [Between]
          omega
      _ = (Finset.Ioo a b).card := by
        rw [Fintype.card_subtype]
        congr 1
        ext x
        simp
      _ = b.val - a.val - 1 := by
        exact Fin.card_Ioo a b
  · rw [if_neg hab]
    calc
      insideEndpointCount cyclicOrder i =
          Fintype.card {p : Endpoint I // Between a b (cyclicOrder p)} := by
        symm
        exact Fintype.card_subtype _
      _ = Fintype.card {x : Fin (2 * Fintype.card I) // b < x ∧ x < a} := by
        apply Fintype.card_congr
        exact cyclicOrder.subtypeEquiv fun p ↦ by
          simp only [Between]
          omega
      _ = (Finset.Ioo b a).card := by
        rw [Fintype.card_subtype]
        congr 1
        ext x
        simp
      _ = a.val - b.val - 1 := by
        exact Fin.card_Ioo b a

/-- The canonical alternating sign on endpoints, determined by the sign at
rank zero.  Thus the two choices of `base` are the only two globally
alternating signings of the enumerated endpoints. -/
def alternatingSign {I : Type u} [Fintype I]
    (cyclicOrder : Endpoint I ≃ Fin (2 * Fintype.card I))
    (base : Bool) (p : Endpoint I) : Bool :=
  if (cyclicOrder p).val % 2 = 0 then base else !base

/-- A base sign is compatible with the chord family when the endpoints of
every selected chord receive opposite alternating signs. -/
def CompatibleAlternatingBase {I : Type u} [Fintype I]
    (cyclicOrder : Endpoint I ≃ Fin (2 * Fintype.card I))
    (base : Bool) : Prop :=
  ∀ i : I, alternatingSign cyclicOrder base (i, 0) ≠
    alternatingSign cyclicOrder base (i, 1)

/-- Every selected chord has even crossing degree. -/
def AllSelectedCrossingDegreesEven {I : Type u} [Fintype I]
    (cyclicOrder : Endpoint I ≃ Fin (2 * Fintype.card I)) : Prop :=
  ∀ i : I, Even (selectedCrossingDegree cyclicOrder i)

/-- For one chord, opposite endpoint signs are equivalent to even crossing
degree.  The statement is independent of the choice of the initial sign. -/
lemma alternatingSign_endpoints_ne_iff_even_crossingDegree
    {I : Type u} [Fintype I]
    (cyclicOrder : Endpoint I ≃ Fin (2 * Fintype.card I))
    (base : Bool) (i : I) :
    alternatingSign cyclicOrder base (i, 0) ≠
        alternatingSign cyclicOrder base (i, 1) ↔
      Even (selectedCrossingDegree cyclicOrder i) := by
  rw [even_selectedCrossingDegree_iff_even_insideEndpointCount,
    insideEndpointCount_eq]
  simp only [Nat.even_iff]
  have hne : cyclicOrder (i, 0) ≠ cyclicOrder (i, 1) := by
    intro h
    have hp := cyclicOrder.injective h
    have hf : (0 : Fin 2) = 1 := congrArg Prod.snd hp
    omega
  unfold alternatingSign
  by_cases hab : cyclicOrder (i, 0) < cyclicOrder (i, 1)
  · rw [if_pos hab]
    by_cases h0 : (cyclicOrder (i, 0)).val % 2 = 0 <;>
      by_cases h1 : (cyclicOrder (i, 1)).val % 2 = 0 <;>
      cases base <;> simp [h0, h1] <;> omega
  · rw [if_neg hab]
    have hba : cyclicOrder (i, 1) < cyclicOrder (i, 0) := lt_of_le_of_ne
      (not_lt.mp hab) (Ne.symm hne)
    by_cases h0 : (cyclicOrder (i, 0)).val % 2 = 0 <;>
      by_cases h1 : (cyclicOrder (i, 1)).val % 2 = 0 <;>
      cases base <;> simp [h0, h1] <;> omega

/-- All crossing degrees are even exactly when either (equivalently, both)
initial signs gives a compatible global alternating orientation. -/
theorem all_even_iff_compatibleAlternatingBase
    {I : Type u} [Fintype I]
    (cyclicOrder : Endpoint I ≃ Fin (2 * Fintype.card I)) (base : Bool) :
    AllSelectedCrossingDegreesEven cyclicOrder ↔
      CompatibleAlternatingBase cyclicOrder base := by
  simp only [AllSelectedCrossingDegreesEven, CompatibleAlternatingBase,
    alternatingSign_endpoints_ne_iff_even_crossingDegree]

end ChordCrossing

/-! ### Upstream module `ErdosProblems/Erdos842/GoodChords.lean` -/

/-!
# Good one-side-per-triangle selections

For canonical triangle coordinates, a choice in `Fin 3` specifies the side
opposite that coordinate.  This file packages the resulting crossing
relation for Petrov's odd-transversal lemma and constructs the compressed
Hamiltonian endpoint order of a selected family of sides.
-/

namespace GoodChords

open ChordCrossing

/-- The three vertices of triangle `i`, in its canonical coordinates. -/
def triangleVertices {n : ℕ}
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (i : Fin n) (j : Fin 3) : Fin (3 * n) :=
  triangleCoord.symm (i, j)

/-- Crossing relation between side choices of canonical triangles. -/
def crossRel {n : ℕ}
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3) :
    OddTransversal.CrossRel (fun _ : Fin n ↦ Fin 3) :=
  fun i j ei ej ↦ i ≠ j ∧
    triangleCrossRel (triangleVertices triangleCoord) i j ei ej

/-- Finset presentation of all good side selections. -/
noncomputable def goodSelections {n : ℕ}
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3) :
    Finset (Fin n → Fin 3) := by
  classical
  exact Finset.univ.filter fun f ↦
    OddTransversal.Good (fun _ : Fin n ↦ Fin 3) (crossRel triangleCoord) f

@[simp]
lemma mem_goodSelections {n : ℕ}
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (f : Fin n → Fin 3) :
    f ∈ goodSelections triangleCoord ↔
      OddTransversal.Good (fun _ : Fin n ↦ Fin 3) (crossRel triangleCoord) f := by
  classical
  simp [goodSelections]

/-! ## Compressing the selected endpoints in Hamiltonian order -/

/-- The endpoint of the side selected at triangle `p.1`.  Endpoint `0` is
the first component of `triangleSide`, and endpoint `1` the second. -/
def selectedEndpoint {n : ℕ}
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (f : Fin n → Fin 3) (p : Endpoint (Fin n)) : Fin (3 * n) :=
  if p.2 = 0 then
    (triangleSide (triangleVertices triangleCoord p.1) (f p.1)).1
  else
    (triangleSide (triangleVertices triangleCoord p.1) (f p.1)).2

@[simp]
lemma selectedEndpoint_zero {n : ℕ}
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (f : Fin n → Fin 3) (i : Fin n) :
    selectedEndpoint triangleCoord f (i, 0) =
      (triangleSide (triangleVertices triangleCoord i) (f i)).1 := by
  simp [selectedEndpoint]

@[simp]
lemma selectedEndpoint_one {n : ℕ}
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (f : Fin n → Fin 3) (i : Fin n) :
    selectedEndpoint triangleCoord f (i, 1) =
      (triangleSide (triangleVertices triangleCoord i) (f i)).2 := by
  simp [selectedEndpoint]

@[simp]
lemma triangleCoord_selectedEndpoint {n : ℕ}
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (f : Fin n → Fin 3) (i : Fin n) (e : Fin 2) :
    triangleCoord (selectedEndpoint triangleCoord f (i, e)) =
      (i, if e = 0 then f i + 1 else f i + 2) := by
  fin_cases e <;> simp [selectedEndpoint, triangleSide, triangleVertices]

/-- The chosen sides have pairwise distinct indexed endpoints. -/
lemma selectedEndpoint_injective {n : ℕ}
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (f : Fin n → Fin 3) :
    Function.Injective (selectedEndpoint triangleCoord f) := by
  rintro ⟨i, e⟩ ⟨j, e'⟩ h
  have hc := congrArg triangleCoord h
  rw [triangleCoord_selectedEndpoint, triangleCoord_selectedEndpoint] at hc
  have hij : i = j := congrArg Prod.fst hc
  subst j
  congr 1
  fin_cases e <;> fin_cases e' <;>
    simp at hc ⊢

/-- The vertices retained after deleting the unused vertex opposite each
selected side. -/
noncomputable def selectedVertices {n : ℕ}
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (f : Fin n → Fin 3) : Finset (Fin (3 * n)) := by
  classical
  exact Finset.univ.image (selectedEndpoint triangleCoord f)

@[simp]
lemma mem_selectedVertices {n : ℕ}
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (f : Fin n → Fin 3) (v : Fin (3 * n)) :
    v ∈ selectedVertices triangleCoord f ↔
      ∃ p : Endpoint (Fin n), selectedEndpoint triangleCoord f p = v := by
  classical
  simp [selectedVertices]

lemma card_selectedVertices {n : ℕ}
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (f : Fin n → Fin 3) :
    (selectedVertices triangleCoord f).card = 2 * Fintype.card (Fin n) := by
  classical
  unfold selectedVertices
  rw [Finset.card_image_of_injective _ (selectedEndpoint_injective triangleCoord f),
    Finset.card_univ, Fintype.card_prod]
  simp [Nat.mul_comm]

/-- The selected endpoint as an element of the retained-vertex subtype. -/
noncomputable def selectedEndpointSubtype {n : ℕ}
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (f : Fin n → Fin 3) (p : Endpoint (Fin n)) :
    selectedVertices triangleCoord f := by
  refine ⟨selectedEndpoint triangleCoord f p, ?_⟩
  exact (mem_selectedVertices triangleCoord f _).2 ⟨p, rfl⟩

/-- Each retained vertex is uniquely one selected endpoint. -/
noncomputable def endpointEquivSelectedVertices {n : ℕ}
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (f : Fin n → Fin 3) :
    Endpoint (Fin n) ≃ selectedVertices triangleCoord f := by
  apply Equiv.ofBijective (selectedEndpointSubtype triangleCoord f)
  constructor
  · intro p q h
    apply selectedEndpoint_injective triangleCoord f
    exact congrArg Subtype.val h
  · rintro ⟨v, hv⟩
    obtain ⟨p, hp⟩ := (mem_selectedVertices triangleCoord f v).1 hv
    refine ⟨p, Subtype.ext ?_⟩
    exact hp

/-- Enumerate the retained endpoints in their inherited Hamiltonian order. -/
noncomputable def endpointCyclicOrder {n : ℕ}
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (f : Fin n → Fin 3) :
    Endpoint (Fin n) ≃ Fin (2 * Fintype.card (Fin n)) :=
  (endpointEquivSelectedVertices triangleCoord f).trans
    ((selectedVertices triangleCoord f).orderIsoOfFin
      (card_selectedVertices triangleCoord f)).symm.toEquiv

/-- Compression to retained ranks preserves the inherited strict order. -/
lemma endpointCyclicOrder_lt_iff {n : ℕ}
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (f : Fin n → Fin 3) (p q : Endpoint (Fin n)) :
    endpointCyclicOrder triangleCoord f p < endpointCyclicOrder triangleCoord f q ↔
      selectedEndpoint triangleCoord f p < selectedEndpoint triangleCoord f q := by
  change
    ((selectedVertices triangleCoord f).orderIsoOfFin
      (card_selectedVertices triangleCoord f)).symm
        (endpointEquivSelectedVertices triangleCoord f p) <
      ((selectedVertices triangleCoord f).orderIsoOfFin
      (card_selectedVertices triangleCoord f)).symm
        (endpointEquivSelectedVertices triangleCoord f q) ↔ _
  rw [OrderIso.lt_iff_lt]
  rfl

lemma between_endpointCyclicOrder_iff {n : ℕ}
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (f : Fin n → Fin 3) (p q r : Endpoint (Fin n)) :
    Between (endpointCyclicOrder triangleCoord f p)
        (endpointCyclicOrder triangleCoord f q)
        (endpointCyclicOrder triangleCoord f r) ↔
      Between (selectedEndpoint triangleCoord f p)
        (selectedEndpoint triangleCoord f q)
        (selectedEndpoint triangleCoord f r) := by
  simp only [Between, endpointCyclicOrder_lt_iff]

lemma crosses_endpointCyclicOrder_iff {n : ℕ}
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (f : Fin n → Fin 3) (p q r s : Endpoint (Fin n)) :
    Crosses (endpointCyclicOrder triangleCoord f p)
        (endpointCyclicOrder triangleCoord f q)
        (endpointCyclicOrder triangleCoord f r)
        (endpointCyclicOrder triangleCoord f s) ↔
      Crosses (selectedEndpoint triangleCoord f p)
        (selectedEndpoint triangleCoord f q)
        (selectedEndpoint triangleCoord f r)
        (selectedEndpoint triangleCoord f s) := by
  simp only [Crosses, between_endpointCyclicOrder_iff]

/-- Crossing in the compressed Hamiltonian order is exactly the canonical
side-crossing relation. -/
lemma selectedCrosses_endpointCyclicOrder_iff {n : ℕ}
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (f : Fin n → Fin 3) (i j : Fin n) :
    selectedCrosses (endpointCyclicOrder triangleCoord f) i j ↔
      crossRel triangleCoord i j (f i) (f j) := by
  by_cases hij : i = j
  · subst j
    simp [crossRel]
  · unfold selectedCrosses
    rw [crosses_endpointCyclicOrder_iff]
    simp only [selectedEndpoint_zero, selectedEndpoint_one]
    simp [crossRel, triangleCrossRel, hij]

/-- The compressed-family degree is the selected degree appearing in
Petrov's `Good` predicate. -/
lemma selectedCrossingDegree_endpointCyclicOrder {n : ℕ}
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (f : Fin n → Fin 3) (i : Fin n) :
    selectedCrossingDegree (endpointCyclicOrder triangleCoord f) i =
      OddTransversal.selectedDegree (fun _ : Fin n ↦ Fin 3)
        (crossRel triangleCoord) f i := by
  classical
  rw [selectedCrossingDegree_eq_erase]
  unfold OddTransversal.selectedDegree
  apply congrArg Finset.card
  ext j
  simp only [Finset.mem_filter, Finset.mem_erase]
  exact and_congr_right fun _ ↦ selectedCrosses_endpointCyclicOrder_iff
    triangleCoord f i j

/-- A side selection is good exactly when its retained endpoints, compressed
in Hamiltonian order, all have even crossing degree. -/
theorem mem_goodSelections_iff_allSelectedCrossingDegreesEven {n : ℕ}
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (f : Fin n → Fin 3) :
    f ∈ goodSelections triangleCoord ↔
      AllSelectedCrossingDegreesEven (endpointCyclicOrder triangleCoord f) := by
  rw [mem_goodSelections]
  simp only [OddTransversal.Good, AllSelectedCrossingDegreesEven,
    selectedCrossingDegree_endpointCyclicOrder]

end GoodChords

/-! ### Upstream module `ErdosProblems/Erdos842/SignedCancellation.lean` -/

/-!
# Finite sign-reversing cancellation

Abstract finite-sum lemmas used by the Petrov/Fleischner--Stiebitz parity
argument.  The statements deliberately separate cancellation from the
description of the surviving fibres, so the same infrastructure can be used
both for triangle-factor cancellation and for chord-selection fibres.
-/

namespace SignedCancellation

/-- A fixed-point-free, sign-reversing involution on a finite set cancels its
integer-weighted sum. -/
theorem sum_eq_zero_of_involution {α : Type*} (s : Finset α) (weight : α → ℤ)
    (ι : α → α)
    (map_mem : ∀ x ∈ s, ι x ∈ s)
    (involutive : ∀ x ∈ s, ι (ι x) = x)
    (fixedPointFree : ∀ x ∈ s, ι x ≠ x)
    (negates : ∀ x ∈ s, weight (ι x) = -weight x) :
    ∑ x ∈ s, weight x = 0 := by
  classical
  apply Finset.sum_involution (fun x _ ↦ ι x)
  · intro x hx
    rw [negates x hx]
    exact add_neg_cancel _
  · intro x hx _
    exact fixedPointFree x hx
  · exact map_mem
  · exact involutive

/-- If a sign-reversing involution pairs all elements outside a chosen
survivor set, the original sum is exactly the sum over the survivors. -/
theorem sum_eq_sum_survivors {α : Type*} [DecidableEq α]
    (s survivors : Finset α) (weight : α → ℤ)
    (ι : α → α) (survivors_subset : survivors ⊆ s)
    (map_mem : ∀ x ∈ s \ survivors, ι x ∈ s \ survivors)
    (involutive : ∀ x ∈ s \ survivors, ι (ι x) = x)
    (fixedPointFree : ∀ x ∈ s \ survivors, ι x ≠ x)
    (negates : ∀ x ∈ s \ survivors, weight (ι x) = -weight x) :
    ∑ x ∈ s, weight x = ∑ x ∈ survivors, weight x := by
  classical
  have hcancel : ∑ x ∈ s \ survivors, weight x = 0 :=
    sum_eq_zero_of_involution (s \ survivors) weight ι map_mem involutive fixedPointFree negates
  rw [← Finset.sum_sdiff survivors_subset, hcancel, zero_add]

/-- Reindex a survivor sum by a finite collection of fibres. -/
theorem sum_eq_sum_fibers {α β : Type*} [DecidableEq β]
    (survivors : Finset α) (good : Finset β) (key : α → β) (weight : α → ℤ)
    (mapsTo : ∀ x ∈ survivors, key x ∈ good) :
    (∑ x ∈ survivors, weight x) =
      ∑ g ∈ good, ∑ x ∈ survivors with key x = g, weight x := by
  simpa only using (Finset.sum_fiberwise_of_maps_to mapsTo weight).symm

/-- Two same-sign unit-weight survivors in every fibre give a contribution
of `2` or `-2` from that fibre. -/
theorem fiber_sum_eq_two_or_neg_two {α β : Type*} [DecidableEq β]
    (survivors : Finset α) (key : α → β) (weight : α → ℤ) (g : β)
    (two : (survivors.filter fun x ↦ key x = g).card = 2)
    (sameUnitSign :
      (∀ x ∈ survivors, key x = g → weight x = 1) ∨
        (∀ x ∈ survivors, key x = g → weight x = -1)) :
    (∑ x ∈ survivors with key x = g, weight x) = 2 ∨
      (∑ x ∈ survivors with key x = g, weight x) = -2 := by
  rcases sameUnitSign with hpos | hneg
  · left
    calc
      (∑ x ∈ survivors with key x = g, weight x) =
          ∑ _x ∈ survivors.filter (fun x ↦ key x = g), (1 : ℤ) := by
            apply Finset.sum_congr rfl
            intro x hx
            exact hpos x (Finset.filter_subset _ _ hx) (Finset.mem_filter.mp hx).2
      _ = 2 := by simp [two]
  · right
    calc
      (∑ x ∈ survivors with key x = g, weight x) =
          ∑ _x ∈ survivors.filter (fun x ↦ key x = g), (-1 : ℤ) := by
            apply Finset.sum_congr rfl
            intro x hx
            exact hneg x (Finset.filter_subset _ _ hx) (Finset.mem_filter.mp hx).2
      _ = -2 := by simp [two]

/-- If an odd finite set of good indices parametrizes two equal-sign unit
survivors per fibre, their total sum is `2` modulo `4`. -/
theorem survivor_sum_modEq_two {α β : Type*} [DecidableEq β]
    (survivors : Finset α) (good : Finset β) (key : α → β) (weight : α → ℤ)
    (mapsTo : ∀ x ∈ survivors, key x ∈ good)
    (two : ∀ g ∈ good, (survivors.filter fun x ↦ key x = g).card = 2)
    (sameUnitSign : ∀ g ∈ good,
      (∀ x ∈ survivors, key x = g → weight x = 1) ∨
        (∀ x ∈ survivors, key x = g → weight x = -1))
    (odd_good : Odd good.card) :
    (∑ x ∈ survivors, weight x) ≡ 2 [ZMOD 4] := by
  rw [sum_eq_sum_fibers survivors good key weight mapsTo]
  exact Erdos842.Parity.signed_two_sum_modEq_two good
    (fun g ↦ ∑ x ∈ survivors with key x = g, weight x)
    (fun g hg ↦ fiber_sum_eq_two_or_neg_two survivors key weight g
      (two g hg) (sameUnitSign g hg)) odd_good

end SignedCancellation

/-! ### Upstream module `ErdosProblems/Erdos842/Coefficient.lean` -/

section
/-!
# Coefficient reductions for Erdős Problem 842

This file develops the finite combinatorics used after the generic indexed-arc coefficient
identity in `Erdos842.Parity`.  There are two independent pieces.

* A full directed triangle is balanced.  Symmetric difference with its three arcs therefore
  preserves balance and reverses the sign in the signed subset expansion.  A proper nonempty
  subset of the three arcs has one of the six possible nonzero boundary vectors, equivalently
  it specifies an oriented chord of the triangle.
* On a directed cycle, the boundary of a Boolean edge selection is the cyclic finite difference
  `s (pred v) - s v`.  If that boundary is nonzero then its fibre consists of exactly one edge
  selection; the zero fibre consists of the empty and full selections.

Together with `Parity.IndexedArcs.coeff_central_eq_signed_balanced`, these lemmas are the
algebraic and fibre-decomposition layer of the Fleischner--Stiebitz coefficient calculation.
-/

open scoped BigOperators symmDiff

namespace Coefficient

open Erdos842.Parity

section GenericCoefficient

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]

omit [DecidableEq A] in
/-- Re-export of the central coefficient identity in the namespace used by the remaining
Erdős 842 development. -/
theorem centralCoeff_eq_signedBalanced (D : IndexedArcs V A)
    (hout : ∀ v, ((Finset.univ : Finset A).filter fun a ↦ D.tail a = v).card = 2) :
    MvPolynomial.coeff D.centralExponent D.polynomial =
      ∑ S : Finset A, if D.Balanced S then ((-1 : ℤ) ^ S.card) else 0 :=
  D.coeff_central_eq_signed_balanced hout

end GenericCoefficient

section CoefficientFibres

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]

/-- The finite set which supports the signed central-coefficient sum. -/
noncomputable def balancedSelections (D : IndexedArcs V A) : Finset (Finset A) :=
  Finset.univ.filter D.Balanced

/-- The sign of an indexed-arc selection in the graph-polynomial expansion. -/
def selectionSign (S : Finset A) : ℤ := (-1 : ℤ) ^ S.card

omit [Fintype V] [DecidableEq A] in
@[simp] theorem mem_balancedSelections (D : IndexedArcs V A) (S : Finset A) :
    S ∈ balancedSelections D ↔ D.Balanced S := by
  classical
  simp [balancedSelections]

omit [DecidableEq A] in
/-- Remove the zero summands from the generic signed-balanced identity. -/
theorem centralCoeff_eq_sum_balancedSelections (D : IndexedArcs V A)
    (hout : ∀ v, ((Finset.univ : Finset A).filter fun a ↦ D.tail a = v).card = 2) :
    MvPolynomial.coeff D.centralExponent D.polynomial =
      ∑ S ∈ balancedSelections D, selectionSign S := by
  classical
  rw [centralCoeff_eq_signedBalanced D hout]
  simp [balancedSelections, selectionSign, Finset.sum_filter]

end CoefficientFibres

/-- Cyclic successor on the three directed sides of a triangle. -/
def triSucc (j : Fin 3) : Fin 3 := ⟨(j.1 + 1) % 3, by omega⟩

@[simp] theorem triSucc_zero : triSucc 0 = 1 := rfl
@[simp] theorem triSucc_one : triSucc 1 = 2 := rfl
@[simp] theorem triSucc_two : triSucc 2 = 0 := rfl

/-- Cyclic predecessor on the three directed sides of a triangle. -/
def triPred (j : Fin 3) : Fin 3 := ⟨(j.1 + 2) % 3, by omega⟩

@[simp] theorem triPred_zero : triPred 0 = 2 := rfl
@[simp] theorem triPred_one : triPred 1 = 0 := rfl
@[simp] theorem triPred_two : triPred 2 = 1 := rfl

@[simp] theorem triSucc_triPred (j : Fin 3) : triSucc (triPred j) = j := by
  fin_cases j <;> rfl

@[simp] theorem triPred_triSucc (j : Fin 3) : triPred (triSucc j) = j := by
  fin_cases j <;> rfl

theorem triSucc_injective : Function.Injective triSucc :=
  Function.LeftInverse.injective triPred_triSucc

/-- The integer boundary of a selected subset of the cyclically oriented triangle. -/
def triangleBoundary (S : Finset (Fin 3)) (j : Fin 3) : ℤ :=
  (if triPred j ∈ S then 1 else 0) - if j ∈ S then 1 else 0

/-- Complementing a triangle selection reverses its boundary. -/
theorem triangleBoundary_compl (S : Finset (Fin 3)) (j : Fin 3) :
    triangleBoundary (Finset.univ \ S) j = -triangleBoundary S j := by
  simp only [triangleBoundary, Finset.mem_sdiff, Finset.mem_univ, true_and]
  split_ifs <;> omega

/-- Every nondegenerate triangle selection has one `+1`, one `-1`, and one zero in its
boundary.  Thus it is precisely an oriented chord between the two nonzero vertices. -/
theorem triangleBoundary_nondegenerate
    (S : Finset (Fin 3)) (hne : S ≠ ∅) (hfull : S ≠ Finset.univ) :
    ∃ p q : Fin 3, p ≠ q ∧ triangleBoundary S p = 1 ∧
      triangleBoundary S q = -1 ∧
      ∀ r, r ≠ p → r ≠ q → triangleBoundary S r = 0 := by
  classical
  by_cases h0 : (0 : Fin 3) ∈ S <;>
    by_cases h1 : (1 : Fin 3) ∈ S <;>
    by_cases h2 : (2 : Fin 3) ∈ S
  · exfalso
    apply hfull
    ext j
    fin_cases j <;> simp_all
  · refine ⟨2, 0, by decide, ?_, ?_, ?_⟩
    · simp [triangleBoundary, h1, h2]
    · simp [triangleBoundary, h0, h2]
    · intro r hr0 hr2
      fin_cases r <;> simp_all [triangleBoundary]
  · refine ⟨1, 2, by decide, ?_, ?_, ?_⟩
    · simp [triangleBoundary, h0, h1]
    · simp [triangleBoundary, h1, h2]
    · intro r hr2 hr1
      fin_cases r <;> simp_all [triangleBoundary]
  · refine ⟨1, 0, by decide, ?_, ?_, ?_⟩
    · simp [triangleBoundary, h0, h1]
    · simp [triangleBoundary, h0, h2]
    · intro r hr1 hr2
      fin_cases r <;> simp_all [triangleBoundary]
  · refine ⟨0, 1, by decide, ?_, ?_, ?_⟩
    · simp [triangleBoundary, h0, h2]
    · simp [triangleBoundary, h0, h1]
    · intro r hr0 hr1
      fin_cases r <;> simp_all [triangleBoundary]
  · refine ⟨2, 1, by decide, ?_, ?_, ?_⟩
    · simp [triangleBoundary, h1, h2]
    · simp [triangleBoundary, h0, h1]
    · intro r hr1 hr0
      fin_cases r <;> simp_all [triangleBoundary]
  · refine ⟨0, 2, by decide, ?_, ?_, ?_⟩
    · simp [triangleBoundary, h0, h2]
    · simp [triangleBoundary, h1, h2]
    · intro r hr2 hr0
      fin_cases r <;> simp_all [triangleBoundary]
  · exfalso
    apply hne
    ext j
    fin_cases j <;> simp_all

/-- The unoriented chord encoded by a proper nonempty directed-triangle selection: it is indexed
by the unique vertex at which the boundary vanishes, i.e. the vertex opposite the chord. -/
def triangleChordIndex (S : Finset (Fin 3)) : Fin 3 :=
  if triangleBoundary S 0 = 0 then 0
  else if triangleBoundary S 1 = 0 then 1 else 2

theorem triangleBoundary_chordIndex_eq_zero
    (S : Finset (Fin 3)) (hne : S ≠ ∅) (hfull : S ≠ Finset.univ) :
    triangleBoundary S (triangleChordIndex S) = 0 := by
  obtain ⟨p, q, hpq, hp, hq, hrest⟩ := triangleBoundary_nondegenerate S hne hfull
  fin_cases p <;> fin_cases q <;>
    simp_all [triangleChordIndex]

/-- Complementing the directed sides reverses orientation but keeps the underlying chord. -/
theorem triangleChordIndex_compl (S : Finset (Fin 3)) :
    triangleChordIndex (Finset.univ \ S) = triangleChordIndex S := by
  unfold triangleChordIndex
  simp only [triangleBoundary_compl, neg_eq_zero]

section TriangleInIndexedArcs

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]

/-- Three indexed arcs form a coherently directed triangle.  Injectivity records that they are
three distinct occurrences, even if another arc family has parallel endpoints. -/
structure DirectedTriangle (D : IndexedArcs V A) where
  arc : Fin 3 → A
  injective_arc : Function.Injective arc
  vertex : Fin 3 → V
  tail_arc : ∀ j, D.tail (arc j) = vertex j
  head_arc : ∀ j, D.head (arc j) = vertex (triSucc j)

namespace DirectedTriangle

variable {D : IndexedArcs V A} (T : DirectedTriangle D)

/-- The indexed arc set of a directed triangle. -/
def arcSet : Finset A := Finset.univ.map ⟨T.arc, T.injective_arc⟩

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A] in
@[simp] theorem mem_arcSet (a : A) : a ∈ T.arcSet ↔ ∃ j, T.arc j = a := by
  simp [arcSet]

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A] in
@[simp] theorem arc_mem_arcSet (j : Fin 3) : T.arc j ∈ T.arcSet := by
  exact T.mem_arcSet (T.arc j) |>.2 ⟨j, rfl⟩

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A] in
@[simp] theorem card_arcSet : T.arcSet.card = 3 := by
  simp [arcSet]

omit [Fintype V] [Fintype A] [DecidableEq A] in
/-- A whole coherently directed triangle is balanced. -/
theorem arcSet_balanced : D.Balanced T.arcSet := by
  intro v
  classical
  simp only [IndexedArcs.selectedIn, IndexedArcs.selectedOut]
  have hin :
      (T.arcSet.filter fun a ↦ D.head a = v).card =
        ((Finset.univ : Finset (Fin 3)).filter fun j ↦ T.vertex (triSucc j) = v).card := by
    rw [arcSet]
    rw [Finset.filter_map, Finset.card_map]
    congr 1
    ext j
    simp [T.head_arc]
  have hout :
      (T.arcSet.filter fun a ↦ D.tail a = v).card =
        ((Finset.univ : Finset (Fin 3)).filter fun j ↦ T.vertex j = v).card := by
    rw [arcSet]
    rw [Finset.filter_map, Finset.card_map]
    congr 1
    ext j
    simp [T.tail_arc]
  rw [hin, hout]
  apply Finset.card_bij (fun j _ ↦ triSucc j)
  · intro j hj
    simpa using hj
  · intro j₁ hj₁ j₂ hj₂ heq
    exact triSucc_injective heq
  · intro j hj
    refine ⟨triPred j, ?_, ?_⟩
    · simpa using hj
    · simp

/-- Restriction of an indexed-arc selection to the three occurrences of this triangle. -/
def restriction (S : Finset A) : Finset (Fin 3) :=
  Finset.univ.filter fun j ↦ T.arc j ∈ S

omit [Fintype V] [Fintype A] [DecidableEq V] in
@[simp] theorem mem_restriction (S : Finset A) (j : Fin 3) :
    j ∈ T.restriction S ↔ T.arc j ∈ S := by
  simp [restriction]

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem restriction_eq_empty_iff (S : Finset A) :
    T.restriction S = ∅ ↔ Disjoint S T.arcSet := by
  classical
  constructor
  · intro h
    rw [Finset.disjoint_left]
    intro a haS haT
    obtain ⟨j, rfl⟩ := T.mem_arcSet a |>.mp haT
    have hj : j ∈ T.restriction S := T.mem_restriction S j |>.mpr haS
    rw [h] at hj
    simp at hj
  · intro hd
    ext j
    simp only [T.mem_restriction]
    constructor
    · intro hj
      exact False.elim ((Finset.disjoint_left.mp hd) hj (T.arc_mem_arcSet j))
    · intro hj
      simp at hj

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem restriction_eq_univ_iff (S : Finset A) :
    T.restriction S = Finset.univ ↔ T.arcSet ⊆ S := by
  classical
  constructor
  · intro h a ha
    obtain ⟨j, rfl⟩ := T.mem_arcSet a |>.mp ha
    apply T.mem_restriction S j |>.mp
    rw [h]
    simp
  · intro hsub
    apply Finset.eq_univ_iff_forall.mpr
    intro j
    exact T.mem_restriction S j |>.mpr (hsub (T.arc_mem_arcSet j))

/-- Toggle all three indexed occurrences of the triangle. -/
def toggle (S : Finset A) : Finset A := S ∆ T.arcSet

omit [Fintype V] [Fintype A] [DecidableEq V] in
@[simp] theorem toggle_toggle (S : Finset A) : T.toggle (T.toggle S) = S := by
  classical
  ext a
  simp [toggle]

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem toggle_ne (S : Finset A) : T.toggle S ≠ S := by
  classical
  intro h
  have hm := congrArg (fun U : Finset A ↦ T.arc 0 ∈ U) h
  simp [toggle, Finset.mem_symmDiff] at hm

omit [Fintype V] [Fintype A] [DecidableEq V] in
/-- On triangle restrictions, toggling the full directed triangle is complementation. -/
theorem restriction_toggle (S : Finset A) :
    T.restriction (T.toggle S) = Finset.univ \ T.restriction S := by
  classical
  ext j
  simp [restriction, toggle, Finset.mem_symmDiff, T.arc_mem_arcSet]

omit [Fintype V] [DecidableEq V] in
/-- Restricting the global complement is the complement of the triangle restriction. -/
theorem restriction_compl (S : Finset A) :
    T.restriction (Finset.univ \ S) = Finset.univ \ T.restriction S := by
  classical
  ext j
  simp [restriction]

omit [Fintype V] [Fintype A] [DecidableEq V] in
/-- Hence the predicate "empty or full triangle restriction" is invariant under toggling. -/
theorem restriction_toggle_degenerate_iff (S : Finset A) :
    (T.restriction (T.toggle S) = ∅ ∨ T.restriction (T.toggle S) = Finset.univ) ↔
      (T.restriction S = ∅ ∨ T.restriction S = Finset.univ) := by
  rw [T.restriction_toggle]
  constructor
  · rintro (h | h)
    · right
      apply Finset.eq_univ_iff_forall.mpr
      intro j
      by_contra hj
      have : j ∈ Finset.univ \ T.restriction S := by simp [hj]
      rw [h] at this
      simp at this
    · left
      ext j
      constructor
      · intro hj
        have hcomp : j ∈ Finset.univ \ T.restriction S := by
          rw [h]
          simp
        exact False.elim ((Finset.mem_sdiff.mp hcomp).2 hj)
      · intro hj
        simp at hj
  · rintro (h | h)
    · rw [h]
      simp
    · rw [h]
      simp

end DirectedTriangle

omit [Fintype V] [Fintype A] in
/-- Balanced indexed selections are closed under disjoint union. -/
theorem balanced_union_of_disjoint
    {D : IndexedArcs V A} {S U : Finset A} (hd : Disjoint S U)
    (hS : D.Balanced S) (hU : D.Balanced U) : D.Balanced (S ∪ U) := by
  classical
  intro v
  have hdin : Disjoint
      (S.filter fun a ↦ D.head a = v) (U.filter fun a ↦ D.head a = v) :=
    hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hdout : Disjoint
      (S.filter fun a ↦ D.tail a = v) (U.filter fun a ↦ D.tail a = v) :=
    hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  simp only [IndexedArcs.Balanced, IndexedArcs.selectedIn,
    IndexedArcs.selectedOut] at hS hU ⊢
  rw [Finset.filter_union, Finset.filter_union,
    Finset.card_union_of_disjoint hdin, Finset.card_union_of_disjoint hdout,
    hS v, hU v]

omit [Fintype V] [Fintype A] in
/-- Removing a balanced indexed selection from a larger balanced selection preserves balance. -/
theorem balanced_sdiff_of_subset
    {D : IndexedArcs V A} {S U : Finset A} (hsub : U ⊆ S)
    (hS : D.Balanced S) (hU : D.Balanced U) : D.Balanced (S \ U) := by
  classical
  intro v
  have hin : U.filter (fun a ↦ D.head a = v) ⊆ S.filter (fun a ↦ D.head a = v) := by
    intro a ha
    simp only [Finset.mem_filter] at ha ⊢
    exact ⟨hsub ha.1, ha.2⟩
  have hout : U.filter (fun a ↦ D.tail a = v) ⊆ S.filter (fun a ↦ D.tail a = v) := by
    intro a ha
    simp only [Finset.mem_filter] at ha ⊢
    exact ⟨hsub ha.1, ha.2⟩
  have hfin : (S \ U).filter (fun a ↦ D.head a = v) =
      S.filter (fun a ↦ D.head a = v) \ U.filter (fun a ↦ D.head a = v) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  have hfout : (S \ U).filter (fun a ↦ D.tail a = v) =
      S.filter (fun a ↦ D.tail a = v) \ U.filter (fun a ↦ D.tail a = v) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  simp only [IndexedArcs.Balanced, IndexedArcs.selectedIn,
    IndexedArcs.selectedOut] at hS hU ⊢
  rw [hfin, hfout,
    Finset.card_sdiff_of_subset hin, Finset.card_sdiff_of_subset hout,
    hS v, hU v]

omit [Fintype V] [DecidableEq A] in
/-- If the total indexed indegree and outdegree agree at every vertex, then the full occurrence
set is balanced.  This is the small adapter needed for global complementation. -/
theorem univ_balanced_of_degrees_eq
    {D : IndexedArcs V A}
    (hdeg : ∀ v,
      ((Finset.univ : Finset A).filter fun a ↦ D.head a = v).card =
        ((Finset.univ : Finset A).filter fun a ↦ D.tail a = v).card) :
    D.Balanced (Finset.univ : Finset A) := by
  intro v
  exact hdeg v

omit [Fintype V] [Fintype A] in
/-- Toggling an empty or full directed-triangle restriction preserves balancedness. -/
theorem DirectedTriangle.balanced_toggle_of_degenerate
    {D : IndexedArcs V A} (T : DirectedTriangle D) (S : Finset A)
    (hS : D.Balanced S)
    (hdeg : T.restriction S = ∅ ∨ T.restriction S = Finset.univ) :
    D.Balanced (T.toggle S) := by
  classical
  rcases hdeg with hempty | hfull
  · have hd : Disjoint S T.arcSet := (T.restriction_eq_empty_iff S).mp hempty
    rw [toggle, Finset.symmDiff_eq_union hd]
    exact balanced_union_of_disjoint hd hS T.arcSet_balanced
  · have hsub : T.arcSet ⊆ S := (T.restriction_eq_univ_iff S).mp hfull
    have htog : T.toggle S = S \ T.arcSet := by
      ext a
      simp only [toggle, Finset.mem_symmDiff, Finset.mem_sdiff]
      constructor
      · rintro (⟨haS, haT⟩ | ⟨haT, haS⟩)
        · exact ⟨haS, haT⟩
        · exact False.elim (haS (hsub haT))
      · rintro ⟨haS, haT⟩
        exact Or.inl ⟨haS, haT⟩
    rw [htog]
    exact balanced_sdiff_of_subset hsub hS T.arcSet_balanced

omit [Fintype V] [Fintype A] [DecidableEq V] in
/-- A degenerate full-triangle toggle reverses the subset-expansion sign. -/
theorem DirectedTriangle.selectionSign_toggle_of_degenerate
    {D : IndexedArcs V A} (T : DirectedTriangle D) (S : Finset A)
    (hdeg : T.restriction S = ∅ ∨ T.restriction S = Finset.univ) :
    selectionSign (T.toggle S) = -selectionSign S := by
  classical
  rcases hdeg with hempty | hfull
  · have hd : Disjoint S T.arcSet := (T.restriction_eq_empty_iff S).mp hempty
    unfold selectionSign
    rw [toggle, Finset.symmDiff_eq_union hd,
      Finset.card_union_of_disjoint hd, T.card_arcSet, pow_add]
    norm_num
  · have hsub : T.arcSet ⊆ S := (T.restriction_eq_univ_iff S).mp hfull
    have htog : T.toggle S = S \ T.arcSet := by
      ext a
      simp only [toggle, Finset.mem_symmDiff, Finset.mem_sdiff]
      aesop
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    unfold selectionSign
    rw [htog, ← hcard, T.card_arcSet, pow_add]
    norm_num

/-- The `i`th directed triangle inside the canonical indexed occurrence family. -/
def canonicalDirectedTriangle (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3) (i : Fin n) :
    DirectedTriangle (canonicalIndexedArcs n triangleCoord) where
  arc j := Sum.inr (i, j)
  injective_arc := by
    intro j k h
    simpa using congrArg (fun a : CanonicalOccurrence n ↦
      match a with | .inl _ => (0 : Fin 3) | .inr p => p.2) h
  vertex j := triangleCoord.symm (i, j)
  tail_arc j := rfl
  head_arc j := by
    simp only [canonicalIndexedArcs_head, canonicalOccurrenceHead]
    congr 2

/-- The unoriented chord selected in each canonical triangle by a nondegenerate arc selection. -/
def canonicalChordKey (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (S : Finset (CanonicalOccurrence n)) : Fin n → Fin 3 := fun i ↦
  triangleChordIndex ((canonicalDirectedTriangle n triangleCoord i).restriction S)

/-- Global complementation reverses every oriented chord and preserves the underlying chord key. -/
theorem canonicalChordKey_compl (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (S : Finset (CanonicalOccurrence n)) :
    canonicalChordKey n triangleCoord (Finset.univ \ S) =
      canonicalChordKey n triangleCoord S := by
  funext i
  rw [canonicalChordKey, canonicalChordKey,
    (canonicalDirectedTriangle n triangleCoord i).restriction_compl,
    triangleChordIndex_compl]

/-- The three vertices of each canonical triangle, regarded in Hamilton-cycle order. -/
def canonicalTriangleVertices (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (i : Fin n) (j : Fin 3) : Fin (3 * n) := triangleCoord.symm (i, j)

/-- Crossing relation for sides from distinct canonical triangles.  The explicit off-diagonal
guard is immaterial to selected degrees (which erase the diagonal) and makes symmetry literal
even though the open-interval crossing predicate is intentionally not symmetric for chords that
share an endpoint. -/
def canonicalChordCrossRel (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3) :
    OddTransversal.CrossRel (fun _ : Fin n ↦ Fin 3) :=
  fun i j ei ej ↦ i ≠ j ∧
    ChordCrossing.triangleCrossRel (canonicalTriangleVertices n triangleCoord) i j ei ej

/-- Unoriented chord selections whose selected crossing degree is even at every triangle. -/
noncomputable def canonicalGoodChordKeys (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3) :
    Finset (Fin n → Fin 3) := by
  classical
  exact Finset.univ.filter fun key ↦
    OddTransversal.Good (fun _ : Fin n ↦ Fin 3)
      (canonicalChordCrossRel n triangleCoord) key

/-- Crossing of sides belonging to two canonical triangles is a symmetric relation. -/
theorem canonical_triangleCrossRel_symmetric (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3) :
    OddTransversal.Symmetric (fun _ : Fin n ↦ Fin 3)
      (canonicalChordCrossRel n triangleCoord) := by
  intro i j ei ej
  by_cases hij : i = j
  · subst j
    simp [canonicalChordCrossRel]
  · constructor
    · rintro ⟨_, hcross⟩
      refine ⟨Ne.symm hij, ?_⟩
      apply (ChordCrossing.crosses_comm_of_endpoint_ne ?_ ?_ ?_ ?_).mp hcross
      all_goals
        intro h
        apply hij
        have hp := congrArg triangleCoord h
        dsimp [ChordCrossing.triangleCrossRel, ChordCrossing.triangleSide,
          canonicalTriangleVertices] at hp
        simpa only [Equiv.apply_symm_apply] using congrArg Prod.fst hp
    · rintro ⟨_, hcross⟩
      refine ⟨hij, ?_⟩
      apply (ChordCrossing.crosses_comm_of_endpoint_ne ?_ ?_ ?_ ?_).mpr hcross
      all_goals
        intro h
        apply hij
        have hp := congrArg triangleCoord h
        dsimp [ChordCrossing.triangleCrossRel, ChordCrossing.triangleSide,
          canonicalTriangleVertices] at hp
        simpa only [Equiv.apply_symm_apply] using congrArg Prod.fst hp

/-- Petrov's odd-transversal lemma makes the set of good canonical chord keys odd. -/
theorem canonicalGoodChordKeys_odd (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3) :
    Odd (canonicalGoodChordKeys n triangleCoord).card := by
  classical
  unfold canonicalGoodChordKeys
  apply OddTransversal.odd_card_good_filter_fin_three
  · exact canonical_triangleCrossRel_symmetric n triangleCoord
  · intro i j ei hij
    unfold canonicalChordCrossRel OddTransversal.crossDegree
    convert ChordCrossing.triangle_crossDegree_even
      (canonicalTriangleVertices n triangleCoord) i j ei using 1
    congr 1
    ext ej
    simp [hij]

/-- The Petrov-good keys in this coefficient reduction are definitionally the good selections
whose endpoint order is constructed in `GoodChords`. -/
theorem canonicalGoodChordKeys_eq_goodSelections (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3) :
    canonicalGoodChordKeys n triangleCoord = GoodChords.goodSelections triangleCoord := rfl

theorem canonical_restriction_toggle_ne (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (S : Finset (CanonicalOccurrence n)) {i k : Fin n} (hik : i ≠ k) :
    (canonicalDirectedTriangle n triangleCoord k).restriction
        ((canonicalDirectedTriangle n triangleCoord i).toggle S) =
      (canonicalDirectedTriangle n triangleCoord k).restriction S := by
  classical
  ext j
  simp only [DirectedTriangle.mem_restriction, DirectedTriangle.toggle,
    Finset.mem_symmDiff]
  have hnot : (canonicalDirectedTriangle n triangleCoord k).arc j ∉
      (canonicalDirectedTriangle n triangleCoord i).arcSet := by
    rw [(canonicalDirectedTriangle n triangleCoord i).mem_arcSet]
    simp only [canonicalDirectedTriangle, Sum.inr.injEq, Prod.mk.injEq, not_exists]
    intro q
    exact fun h ↦ hik h.1
  tauto

/-- Indices of canonical triangles whose selected restriction is empty or full. -/
noncomputable def canonicalDegenerateIndices (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (S : Finset (CanonicalOccurrence n)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦
    (canonicalDirectedTriangle n triangleCoord i).restriction S = ∅ ∨
      (canonicalDirectedTriangle n triangleCoord i).restriction S = Finset.univ

@[simp] theorem mem_canonicalDegenerateIndices (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (S : Finset (CanonicalOccurrence n)) (i : Fin n) :
    i ∈ canonicalDegenerateIndices n triangleCoord S ↔
      (canonicalDirectedTriangle n triangleCoord i).restriction S = ∅ ∨
        (canonicalDirectedTriangle n triangleCoord i).restriction S = Finset.univ := by
  classical
  simp [canonicalDegenerateIndices]

/-- Toggling a degenerate canonical triangle does not change the set of degenerate indices. -/
theorem canonicalDegenerateIndices_toggle (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (S : Finset (CanonicalOccurrence n)) (i : Fin n)
    (_hi : i ∈ canonicalDegenerateIndices n triangleCoord S) :
    canonicalDegenerateIndices n triangleCoord
        ((canonicalDirectedTriangle n triangleCoord i).toggle S) =
      canonicalDegenerateIndices n triangleCoord S := by
  classical
  ext k
  simp only [mem_canonicalDegenerateIndices]
  by_cases hik : i = k
  · subst k
    exact (canonicalDirectedTriangle n triangleCoord i).restriction_toggle_degenerate_iff S
  · rw [canonical_restriction_toggle_ne n triangleCoord S hik]

/-- Balanced selections with no empty/full triangle restriction. -/
noncomputable def canonicalSurvivors (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3) :
    Finset (Finset (CanonicalOccurrence n)) :=
  (balancedSelections (canonicalIndexedArcs n triangleCoord)).filter fun S ↦
    canonicalDegenerateIndices n triangleCoord S = ∅

@[simp] theorem mem_canonicalSurvivors (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (S : Finset (CanonicalOccurrence n)) :
    S ∈ canonicalSurvivors n triangleCoord ↔
      (canonicalIndexedArcs n triangleCoord).Balanced S ∧
        canonicalDegenerateIndices n triangleCoord S = ∅ := by
  classical
  simp [canonicalSurvivors]

/-- Globally complementing a canonical balanced selection preserves balancedness.  The proof
uses the genuinely two-in/two-out occurrence structure, rather than any property of the simple
underlying graph. -/
theorem canonical_balanced_compl (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    {S : Finset (CanonicalOccurrence n)}
    (hS : (canonicalIndexedArcs n triangleCoord).Balanced S) :
    (canonicalIndexedArcs n triangleCoord).Balanced (Finset.univ \ S) := by
  classical
  apply balanced_sdiff_of_subset (Finset.subset_univ S) _ hS
  apply univ_balanced_of_degrees_eq
  intro v
  rw [canonicalIndexedArcs_indegree_two n triangleCoord v,
    canonicalIndexedArcs_outdegree_two n triangleCoord v]

/-- Global complementation preserves exactly which triangle restrictions are degenerate. -/
theorem canonicalDegenerateIndices_compl (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (S : Finset (CanonicalOccurrence n)) :
    canonicalDegenerateIndices n triangleCoord (Finset.univ \ S) =
      canonicalDegenerateIndices n triangleCoord S := by
  classical
  ext i
  simp only [mem_canonicalDegenerateIndices,
    (canonicalDirectedTriangle n triangleCoord i).restriction_compl]
  constructor
  · rintro (h | h)
    · right
      ext j
      have hm := congrArg (fun U : Finset (Fin 3) ↦ j ∈ U) h
      simpa using hm
    · left
      ext j
      have hm := congrArg (fun U : Finset (Fin 3) ↦ j ∈ U) h
      simpa using hm
  · rintro (h | h)
    · right
      rw [h]
      simp
    · left
      rw [h]
      simp

/-- The survivor set is closed under global complementation. -/
theorem canonicalSurvivors_compl (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    {S : Finset (CanonicalOccurrence n)}
    (hS : S ∈ canonicalSurvivors n triangleCoord) :
    Finset.univ \ S ∈ canonicalSurvivors n triangleCoord := by
  rw [mem_canonicalSurvivors] at hS ⊢
  exact ⟨canonical_balanced_compl n triangleCoord hS.1,
    (canonicalDegenerateIndices_compl n triangleCoord S).trans hS.2⟩

/-- Because the canonical occurrence universe has even cardinality, complementary selections
have the same graph-polynomial sign. -/
theorem canonical_selectionSign_compl (n : ℕ)
    (S : Finset (CanonicalOccurrence n)) :
    selectionSign (Finset.univ \ S) = selectionSign S := by
  classical
  have hcard : (Finset.univ \ S).card + S.card =
      Fintype.card (CanonicalOccurrence n) := by
    simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  have hevenTotal : Even (Fintype.card (CanonicalOccurrence n)) := by
    rw [canonicalOccurrence_card]
    exact even_two_mul _
  have hevenSum : Even ((Finset.univ \ S).card + S.card) := by
    rw [hcard]
    exact hevenTotal
  unfold selectionSign
  exact neg_one_pow_congr (Nat.even_add.mp hevenSum)

/-- For a nonempty canonical graph, no occurrence selection equals its global complement. -/
theorem canonical_compl_ne_self {n : ℕ} (hn : 0 < n)
    (S : Finset (CanonicalOccurrence n)) : Finset.univ \ S ≠ S := by
  classical
  let v : Fin (3 * n) := ⟨0, by omega⟩
  let a : CanonicalOccurrence n := Sum.inl v
  intro h
  have ha := Finset.ext_iff.mp h a
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at ha
  tauto

/-- Once a chord-key fibre has cardinality two, its two elements are necessarily a survivor and
its global complement.  Thus the equal-sign assertion is not an extra fibre hypothesis. -/
theorem canonicalChord_fibre_eq_pair {n : ℕ} (hn : 0 < n)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    {S : Finset (CanonicalOccurrence n)}
    (hS : S ∈ canonicalSurvivors n triangleCoord)
    (htwo : ((canonicalSurvivors n triangleCoord).filter fun T ↦
      canonicalChordKey n triangleCoord T = canonicalChordKey n triangleCoord S).card = 2) :
    (canonicalSurvivors n triangleCoord).filter (fun T ↦
        canonicalChordKey n triangleCoord T = canonicalChordKey n triangleCoord S) =
      {S, Finset.univ \ S} := by
  classical
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro T hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rw [Finset.mem_filter]
    rcases hT with rfl | rfl
    · exact ⟨hS, rfl⟩
    · exact ⟨canonicalSurvivors_compl n triangleCoord hS,
        canonicalChordKey_compl n triangleCoord S⟩
  · rw [htwo, Finset.card_pair (canonical_compl_ne_self hn S).symm]

/-- Every two-element canonical chord fibre has a common unit sign.  Complementation supplies
the second member and preserves the sign because there are `6n` indexed occurrences. -/
theorem canonicalChord_fibre_same_unit_sign {n : ℕ} (hn : 0 < n)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (g : Fin n → Fin 3)
    (htwo : ((canonicalSurvivors n triangleCoord).filter fun S ↦
      canonicalChordKey n triangleCoord S = g).card = 2) :
    (∀ S ∈ canonicalSurvivors n triangleCoord,
        canonicalChordKey n triangleCoord S = g → selectionSign S = 1) ∨
      (∀ S ∈ canonicalSurvivors n triangleCoord,
        canonicalChordKey n triangleCoord S = g → selectionSign S = -1) := by
  classical
  let F := (canonicalSurvivors n triangleCoord).filter fun S ↦
    canonicalChordKey n triangleCoord S = g
  have hFcard : F.card = 2 := htwo
  have hFne : F.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h] at hFcard
    simp at hFcard
  obtain ⟨S, hSF⟩ := hFne
  have hS : S ∈ canonicalSurvivors n triangleCoord := (Finset.mem_filter.mp hSF).1
  have hSkey : canonicalChordKey n triangleCoord S = g := (Finset.mem_filter.mp hSF).2
  have hpair := canonicalChord_fibre_eq_pair hn triangleCoord hS (by simpa [hSkey] using htwo)
  have hall : ∀ T ∈ canonicalSurvivors n triangleCoord,
      canonicalChordKey n triangleCoord T = g → selectionSign T = selectionSign S := by
    intro T hT hTkey
    have hTF : T ∈ (canonicalSurvivors n triangleCoord).filter (fun U ↦
        canonicalChordKey n triangleCoord U = canonicalChordKey n triangleCoord S) := by
      rw [Finset.mem_filter]
      exact ⟨hT, hTkey.trans hSkey.symm⟩
    rw [hpair] at hTF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hTF
    rcases hTF with rfl | rfl
    · rfl
    · exact canonical_selectionSign_compl n S
  rcases Nat.even_or_odd S.card with heven | hodd
  · left
    intro T hT hTkey
    rw [hall T hT hTkey]
    exact heven.neg_one_pow
  · right
    intro T hT hTkey
    rw [hall T hT hTkey]
    exact hodd.neg_one_pow

/-- Toggle the least degenerate triangle, using the order on `Fin n`.  On survivors this is the
identity, but the cancellation theorem only uses it off the survivor set. -/
noncomputable def toggleFirstDegenerate (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (S : Finset (CanonicalOccurrence n)) : Finset (CanonicalOccurrence n) :=
  if h : (canonicalDegenerateIndices n triangleCoord S).Nonempty then
    (canonicalDirectedTriangle n triangleCoord
      ((canonicalDegenerateIndices n triangleCoord S).min' h)).toggle S
  else S

theorem toggleFirstDegenerate_of_nonempty (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (S : Finset (CanonicalOccurrence n))
    (h : (canonicalDegenerateIndices n triangleCoord S).Nonempty) :
    toggleFirstDegenerate n triangleCoord S =
      (canonicalDirectedTriangle n triangleCoord
        ((canonicalDegenerateIndices n triangleCoord S).min' h)).toggle S := by
  rw [toggleFirstDegenerate, dif_pos h]

theorem toggleFirstDegenerate_mem_complement (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (S : Finset (CanonicalOccurrence n))
    (hS : S ∈ balancedSelections (canonicalIndexedArcs n triangleCoord) \
      canonicalSurvivors n triangleCoord) :
    toggleFirstDegenerate n triangleCoord S ∈
      balancedSelections (canonicalIndexedArcs n triangleCoord) \
        canonicalSurvivors n triangleCoord := by
  classical
  have hbal : (canonicalIndexedArcs n triangleCoord).Balanced S :=
    mem_balancedSelections _ _ |>.mp (Finset.mem_sdiff.mp hS).1
  have hdegne : canonicalDegenerateIndices n triangleCoord S ≠ ∅ := by
    intro he
    exact (Finset.mem_sdiff.mp hS).2
      (mem_canonicalSurvivors n triangleCoord S |>.2 ⟨hbal, he⟩)
  have hnon : (canonicalDegenerateIndices n triangleCoord S).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr hdegne
  let i := (canonicalDegenerateIndices n triangleCoord S).min' hnon
  have hi : i ∈ canonicalDegenerateIndices n triangleCoord S :=
    Finset.min'_mem _ _
  have hideg := mem_canonicalDegenerateIndices n triangleCoord S i |>.mp hi
  rw [toggleFirstDegenerate_of_nonempty n triangleCoord S hnon]
  change (canonicalDirectedTriangle n triangleCoord i).toggle S ∈ _
  apply Finset.mem_sdiff.mpr
  constructor
  · apply mem_balancedSelections _ _ |>.2
    exact (canonicalDirectedTriangle n triangleCoord i).balanced_toggle_of_degenerate S
      hbal hideg
  · intro hsurv
    have hempty : canonicalDegenerateIndices n triangleCoord
        ((canonicalDirectedTriangle n triangleCoord i).toggle S) = ∅ :=
      (mem_canonicalSurvivors n triangleCoord _ |>.mp hsurv).2
    rw [canonicalDegenerateIndices_toggle n triangleCoord S i hi] at hempty
    exact hdegne hempty

theorem toggleFirstDegenerate_involutive (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (S : Finset (CanonicalOccurrence n))
    (hS : S ∈ balancedSelections (canonicalIndexedArcs n triangleCoord) \
      canonicalSurvivors n triangleCoord) :
    toggleFirstDegenerate n triangleCoord (toggleFirstDegenerate n triangleCoord S) = S := by
  classical
  have hdegne : canonicalDegenerateIndices n triangleCoord S ≠ ∅ := by
    intro he
    have hbal := mem_balancedSelections _ _ |>.mp (Finset.mem_sdiff.mp hS).1
    exact (Finset.mem_sdiff.mp hS).2
      (mem_canonicalSurvivors n triangleCoord S |>.2 ⟨hbal, he⟩)
  have hnon := Finset.nonempty_iff_ne_empty.mpr hdegne
  let i := (canonicalDegenerateIndices n triangleCoord S).min' hnon
  have hi : i ∈ canonicalDegenerateIndices n triangleCoord S := Finset.min'_mem _ _
  have hind := canonicalDegenerateIndices_toggle n triangleCoord S i hi
  rw [toggleFirstDegenerate_of_nonempty n triangleCoord S hnon]
  have hnon' : (canonicalDegenerateIndices n triangleCoord
      ((canonicalDirectedTriangle n triangleCoord i).toggle S)).Nonempty := by
    rw [hind]
    exact hnon
  rw [toggleFirstDegenerate_of_nonempty n triangleCoord _ hnon']
  have hmin : (canonicalDegenerateIndices n triangleCoord
      ((canonicalDirectedTriangle n triangleCoord i).toggle S)).min' hnon' = i := by
    apply (Finset.min'_eq_iff
      (canonicalDegenerateIndices n triangleCoord
        ((canonicalDirectedTriangle n triangleCoord i).toggle S)) hnon' i).2
    constructor
    · rw [hind]
      exact hi
    · intro b hb
      apply Finset.min'_le
      rw [← hind]
      exact hb
  rw [hmin]
  exact (canonicalDirectedTriangle n triangleCoord i).toggle_toggle S

theorem toggleFirstDegenerate_ne (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (S : Finset (CanonicalOccurrence n))
    (hS : S ∈ balancedSelections (canonicalIndexedArcs n triangleCoord) \
      canonicalSurvivors n triangleCoord) :
    toggleFirstDegenerate n triangleCoord S ≠ S := by
  classical
  have hdegne : canonicalDegenerateIndices n triangleCoord S ≠ ∅ := by
    intro he
    have hbal := mem_balancedSelections _ _ |>.mp (Finset.mem_sdiff.mp hS).1
    exact (Finset.mem_sdiff.mp hS).2
      (mem_canonicalSurvivors n triangleCoord S |>.2 ⟨hbal, he⟩)
  have hnon := Finset.nonempty_iff_ne_empty.mpr hdegne
  rw [toggleFirstDegenerate_of_nonempty n triangleCoord S hnon]
  exact (canonicalDirectedTriangle n triangleCoord _).toggle_ne S

theorem toggleFirstDegenerate_negates (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (S : Finset (CanonicalOccurrence n))
    (hS : S ∈ balancedSelections (canonicalIndexedArcs n triangleCoord) \
      canonicalSurvivors n triangleCoord) :
    selectionSign (toggleFirstDegenerate n triangleCoord S) = -selectionSign S := by
  classical
  have hdegne : canonicalDegenerateIndices n triangleCoord S ≠ ∅ := by
    intro he
    have hbal := mem_balancedSelections _ _ |>.mp (Finset.mem_sdiff.mp hS).1
    exact (Finset.mem_sdiff.mp hS).2
      (mem_canonicalSurvivors n triangleCoord S |>.2 ⟨hbal, he⟩)
  have hnon := Finset.nonempty_iff_ne_empty.mpr hdegne
  let i := (canonicalDegenerateIndices n triangleCoord S).min' hnon
  have hi : i ∈ canonicalDegenerateIndices n triangleCoord S := Finset.min'_mem _ _
  rw [toggleFirstDegenerate_of_nonempty n triangleCoord S hnon]
  exact (canonicalDirectedTriangle n triangleCoord i).selectionSign_toggle_of_degenerate S
    (mem_canonicalDegenerateIndices n triangleCoord S i |>.mp hi)

/-- Exact cancellation of every balanced subset containing an empty or full triangle
restriction.  This reduces the central coefficient to the nondegenerate survivors. -/
theorem canonicalCoeff_eq_survivor_sum (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3) :
    MvPolynomial.coeff (canonicalIndexedArcs n triangleCoord).centralExponent
        (canonicalIndexedArcs n triangleCoord).polynomial =
      ∑ S ∈ canonicalSurvivors n triangleCoord, selectionSign S := by
  rw [centralCoeff_eq_sum_balancedSelections _
    (canonicalIndexedArcs_outdegree_two n triangleCoord)]
  apply SignedCancellation.sum_eq_sum_survivors
    (balancedSelections (canonicalIndexedArcs n triangleCoord))
    (canonicalSurvivors n triangleCoord) selectionSign
    (toggleFirstDegenerate n triangleCoord)
  · intro S hS
    exact (Finset.mem_filter.mp hS).1
  · exact toggleFirstDegenerate_mem_complement n triangleCoord
  · exact toggleFirstDegenerate_involutive n triangleCoord
  · exact toggleFirstDegenerate_ne n triangleCoord
  · exact toggleFirstDegenerate_negates n triangleCoord

/-- Canonical coefficient fibre theorem after triangle-degenerate cancellation.

At this point all cancellation data are internal.  A caller supplies only the map from surviving
balanced selections to good unoriented chord selections, the fact that every good chord selection
has its two global orientations, equality of their signs, and the oddness of the good set. -/
theorem canonicalCoeff_modEq_two_of_survivor_fibres
    (n : ℕ) (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    {B : Type*} [DecidableEq B] (good : Finset B)
    (key : Finset (CanonicalOccurrence n) → B)
    (key_good : ∀ S ∈ canonicalSurvivors n triangleCoord, key S ∈ good)
    (two_orientations : ∀ g ∈ good,
      ((canonicalSurvivors n triangleCoord).filter fun S ↦ key S = g).card = 2)
    (same_sign : ∀ g ∈ good,
      (∀ S ∈ canonicalSurvivors n triangleCoord,
          key S = g → selectionSign S = 1) ∨
        (∀ S ∈ canonicalSurvivors n triangleCoord,
          key S = g → selectionSign S = -1))
    (odd_good : Odd good.card) :
    MvPolynomial.coeff (canonicalIndexedArcs n triangleCoord).centralExponent
      (canonicalIndexedArcs n triangleCoord).polynomial ≡ 2 [ZMOD 4] := by
  rw [canonicalCoeff_eq_survivor_sum n triangleCoord]
  exact SignedCancellation.survivor_sum_modEq_two
    (canonicalSurvivors n triangleCoord) good key selectionSign key_good
      two_orientations same_sign odd_good

/-- Concrete canonical reduction: Petrov's odd good-chord theorem and the equal-sign assertion
are discharged internally.  The only remaining mathematical fibre facts are that every survivor
has a good underlying chord key and that every good key has its two global orientations. -/
theorem canonicalCoeff_modEq_two_of_goodChord_fibres
    {n : ℕ} (hn : 0 < n)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (key_good : ∀ S ∈ canonicalSurvivors n triangleCoord,
      canonicalChordKey n triangleCoord S ∈ canonicalGoodChordKeys n triangleCoord)
    (two_orientations : ∀ g ∈ canonicalGoodChordKeys n triangleCoord,
      ((canonicalSurvivors n triangleCoord).filter fun S ↦
        canonicalChordKey n triangleCoord S = g).card = 2) :
    MvPolynomial.coeff (canonicalIndexedArcs n triangleCoord).centralExponent
      (canonicalIndexedArcs n triangleCoord).polynomial ≡ 2 [ZMOD 4] := by
  apply canonicalCoeff_modEq_two_of_survivor_fibres n triangleCoord
    (canonicalGoodChordKeys n triangleCoord) (canonicalChordKey n triangleCoord)
  · exact key_good
  · exact two_orientations
  · intro g hg
    exact canonicalChord_fibre_same_unit_sign hn triangleCoord g (two_orientations g hg)
  · exact canonicalGoodChordKeys_odd n triangleCoord

/-- Nonvanishing form of the concrete good-chord reduction. -/
theorem canonicalCoeff_ne_zero_of_goodChord_fibres
    {n : ℕ} (hn : 0 < n)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (key_good : ∀ S ∈ canonicalSurvivors n triangleCoord,
      canonicalChordKey n triangleCoord S ∈ canonicalGoodChordKeys n triangleCoord)
    (two_orientations : ∀ g ∈ canonicalGoodChordKeys n triangleCoord,
      ((canonicalSurvivors n triangleCoord).filter fun S ↦
        canonicalChordKey n triangleCoord S = g).card = 2) :
    MvPolynomial.coeff (canonicalIndexedArcs n triangleCoord).centralExponent
      (canonicalIndexedArcs n triangleCoord).polynomial ≠ 0 := by
  apply (canonicalIndexedArcs n triangleCoord).coeff_central_ne_zero_of_modEq_two
  exact canonicalCoeff_modEq_two_of_goodChord_fibres hn triangleCoord key_good two_orientations

/-- The empty (`n = 0`) canonical instance has polynomial and central monomial both equal to one.
This is the base case for the final all-`n` coefficient theorem. -/
theorem canonicalCoeff_ne_zero_zero
    (triangleCoord : Fin (3 * 0) ≃ Fin 0 × Fin 3) :
    MvPolynomial.coeff (canonicalIndexedArcs 0 triangleCoord).centralExponent
      (canonicalIndexedArcs 0 triangleCoord).polynomial ≠ 0 := by
  simp [IndexedArcs.centralExponent, IndexedArcs.polynomial,
    canonicalIndexedArcs, CanonicalOccurrence]

end TriangleInIndexedArcs

section CircularBoundary

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The boundary of a Boolean edge choice under a cyclic predecessor permutation. -/
def cycleBoundary (pred : Equiv.Perm ι) (S : Finset ι) (v : ι) : ℤ :=
  (if pred v ∈ S then 1 else 0) - if v ∈ S then 1 else 0

omit [Fintype ι] in
/-- Knowing only the support of the cyclic boundary is enough to propagate whether two Boolean
edge selections agree.  At a supported vertex both selections toggle; away from the support
neither toggles. -/
theorem mem_iff_mem_of_cycleBoundary_support_eq
    (pred : Equiv.Perm ι) {S T : Finset ι}
    (h : ∀ v, (cycleBoundary pred S v ≠ 0 ↔ cycleBoundary pred T v ≠ 0))
    (v : ι) :
    (v ∈ S ↔ v ∈ T) ↔ (pred v ∈ S ↔ pred v ∈ T) := by
  specialize h v
  simp only [cycleBoundary] at h
  by_cases hvS : v ∈ S <;> by_cases hvT : v ∈ T <;>
    by_cases hpS : pred v ∈ S <;> by_cases hpT : pred v ∈ T <;> simp_all

/-- On a single cyclic orbit, two Boolean selections with the same change-point set are equal or
global complements.  Unlike `eq_or_compl_of_cycleBoundary_eq`, this forgets the signs of the
changes and is the precise uniqueness statement needed for unoriented chord fibres. -/
theorem eq_or_compl_of_cycleBoundary_support_eq
    (pred : Equiv.Perm ι)
    (htrans : ∀ u v : ι, ∃ k : ℕ, (pred ^ k) u = v)
    {S T : Finset ι}
    (h : ∀ v, (cycleBoundary pred S v ≠ 0 ↔ cycleBoundary pred T v ≠ 0)) :
    S = T ∨ S = Finset.univ \ T := by
  classical
  by_cases hbase : ∃ u, (u ∈ S ↔ u ∈ T)
  · left
    ext v
    obtain ⟨u, hu⟩ := hbase
    obtain ⟨k, hk⟩ := htrans v u
    have step : ∀ x, (x ∈ S ↔ x ∈ T) ↔ (pred x ∈ S ↔ pred x ∈ T) :=
      mem_iff_mem_of_cycleBoundary_support_eq pred h
    have orbit : ∀ k : ℕ,
        (v ∈ S ↔ v ∈ T) ↔ ((pred ^ k) v ∈ S ↔ (pred ^ k) v ∈ T) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [pow_succ']
          exact ih.trans (step ((pred ^ k) v))
    exact (orbit k).mpr (by simpa [hk] using hu)
  · right
    ext v
    have hv : ¬(v ∈ S ↔ v ∈ T) := by
      intro hv
      exact hbase ⟨v, hv⟩
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto

end CircularBoundary

/-- Restrict an indexed occurrence selection to its Hamilton-cycle occurrences. -/
noncomputable def canonicalCycleRestriction (n : ℕ)
    (S : Finset (CanonicalOccurrence n)) : Finset (Fin (3 * n)) :=
  Finset.univ.filter fun v ↦ Sum.inl v ∈ S

@[simp] theorem mem_canonicalCycleRestriction (n : ℕ)
    (S : Finset (CanonicalOccurrence n)) (v : Fin (3 * n)) :
    v ∈ canonicalCycleRestriction n S ↔ Sum.inl v ∈ S := by
  classical
  simp [canonicalCycleRestriction]

/-- The predecessor of a vertex in the canonical Hamiltonian cycle. -/
noncomputable def canonicalCyclePred (n : ℕ) : Equiv.Perm (Fin (3 * n)) :=
  (finRotate (3 * n)).symm

/-- The selected outdegree splits into its unique cycle occurrence and its unique triangle
occurrence. -/
theorem canonical_selectedOut_eq (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (S : Finset (CanonicalOccurrence n)) (v : Fin (3 * n)) :
    (canonicalIndexedArcs n triangleCoord).selectedOut S v =
      (if v ∈ canonicalCycleRestriction n S then 1 else 0) +
      (if (triangleCoord v).2 ∈
          (canonicalDirectedTriangle n triangleCoord (triangleCoord v).1).restriction S
        then 1 else 0) := by
  classical
  unfold IndexedArcs.selectedOut
  have hf : S.filter (fun a ↦ (canonicalIndexedArcs n triangleCoord).tail a = v) =
      ({Sum.inl v, Sum.inr (triangleCoord v)} : Finset (CanonicalOccurrence n)).filter
        (fun a ↦ a ∈ S) := by
    ext a
    simp only [Finset.mem_filter]
    cases a with
    | inl i => simp [canonicalIndexedArcs, canonicalOccurrenceTail, and_comm]
    | inr ij =>
      constructor
      · rintro ⟨hm, ht⟩
        have hp := congrArg triangleCoord ht
        simp only [canonicalIndexedArcs_tail, canonicalOccurrenceTail,
          Equiv.apply_symm_apply] at hp
        exact ⟨by simp [hp], hm⟩
      · rintro ⟨hp, hm⟩
        have hij : ij = triangleCoord v := by simpa using hp
        subst ij
        exact ⟨hm, triangleCoord.symm_apply_apply v⟩
  rw [hf]
  by_cases hc : Sum.inl v ∈ S <;>
    by_cases ht : Sum.inr (triangleCoord v) ∈ S <;>
    simp_all [DirectedTriangle.mem_restriction, canonicalDirectedTriangle,
      Finset.filter_insert, Finset.filter_singleton]

/-- The selected indegree similarly splits into the preceding cycle occurrence and preceding
triangle side. -/
theorem canonical_selectedIn_eq (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (S : Finset (CanonicalOccurrence n)) (v : Fin (3 * n)) :
    (canonicalIndexedArcs n triangleCoord).selectedIn S v =
      (if canonicalCyclePred n v ∈ canonicalCycleRestriction n S then 1 else 0) +
      (if triPred (triangleCoord v).2 ∈
          (canonicalDirectedTriangle n triangleCoord (triangleCoord v).1).restriction S
        then 1 else 0) := by
  classical
  unfold IndexedArcs.selectedIn
  let cin : CanonicalOccurrence n := Sum.inl (canonicalCyclePred n v)
  let tin : CanonicalOccurrence n :=
    Sum.inr ((triangleCoord v).1, triPred (triangleCoord v).2)
  have hf : S.filter (fun a ↦ (canonicalIndexedArcs n triangleCoord).head a = v) =
      ({cin, tin} : Finset (CanonicalOccurrence n)).filter (fun a ↦ a ∈ S) := by
    ext a
    simp only [Finset.mem_filter]
    cases a with
    | inl u =>
      simp only [canonicalIndexedArcs_head, canonicalOccurrenceHead,
        Finset.mem_insert, Finset.mem_singleton, cin, tin, Sum.inl.injEq,
        Sum.inl_ne_inr, or_false]
      change (Sum.inl u ∈ S ∧ finCyclicSucc (3 * n) u = v) ↔
        (u = canonicalCyclePred n v ∧ Sum.inl u ∈ S)
      rw [finCyclicSucc_eq_finRotate]
      constructor
      · rintro ⟨hm, h⟩
        exact ⟨(Equiv.eq_symm_apply (finRotate (3 * n))).mpr h, hm⟩
      · rintro ⟨h, hm⟩
        exact ⟨hm, (Equiv.eq_symm_apply (finRotate (3 * n))).mp h⟩
    | inr iq =>
      constructor
      · rintro ⟨hm, ht⟩
        have hp := congrArg triangleCoord ht
        simp only [canonicalIndexedArcs_head, canonicalOccurrenceHead,
          Equiv.apply_symm_apply] at hp
        have hp' := Prod.ext_iff.mp hp
        have hi : iq.1 = (triangleCoord v).1 := hp'.1
        have hsucc : triSucc iq.2 = (triangleCoord v).2 := by
          change iq.2 + 1 = (triangleCoord v).2
          exact hp'.2
        have hq : iq.2 = triPred (triangleCoord v).2 := by
          rw [← hsucc, triPred_triSucc]
        have hiq : iq = ((triangleCoord v).1, triPred (triangleCoord v).2) :=
          Prod.ext hi hq
        exact ⟨by simp [cin, tin, hiq], hm⟩
      · rintro ⟨hp, hm⟩
        have hiq : iq = ((triangleCoord v).1, triPred (triangleCoord v).2) := by
          simpa [cin, tin] using hp
        subst iq
        refine ⟨hm, ?_⟩
        change triangleCoord.symm
          ((triangleCoord v).1, triSucc (triPred (triangleCoord v).2)) = v
        simp
  rw [hf]
  by_cases hc : Sum.inl (canonicalCyclePred n v) ∈ S <;>
    by_cases ht : Sum.inr ((triangleCoord v).1, triPred (triangleCoord v).2) ∈ S <;>
    simp_all [cin, tin, DirectedTriangle.mem_restriction, canonicalDirectedTriangle,
      Finset.filter_insert, Finset.filter_singleton]

/-- Conversely, the vertexwise boundary cancellation equations imply canonical balance. -/
theorem canonical_balanced_of_boundary (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    {S : Finset (CanonicalOccurrence n)}
    (hS : ∀ v,
      cycleBoundary (canonicalCyclePred n) (canonicalCycleRestriction n S) v +
        triangleBoundary
          ((canonicalDirectedTriangle n triangleCoord (triangleCoord v).1).restriction S)
          (triangleCoord v).2 = 0) :
    (canonicalIndexedArcs n triangleCoord).Balanced S := by
  intro v
  rw [canonical_selectedIn_eq n triangleCoord S v,
    canonical_selectedOut_eq n triangleCoord S v]
  specialize hS v
  unfold cycleBoundary triangleBoundary at hS
  split_ifs at hS ⊢ <;> omega

end Coefficient

end

/-! ### Upstream module `ErdosProblems/Erdos842/CycleBoundary.lean` -/

/-!
# Solving prescribed alternating boundaries on a finite directed cycle

The construction uses prefix parity.  Starting from a base bit, crossing a
used endpoint flips the selected/unselected state of the outgoing cycle edge.
An even number of used endpoints makes the state consistent at the wraparound.
-/

namespace CycleBoundary

/-- Canonical predecessor on the nonempty cyclic type `Fin m`. -/
noncomputable def finCyclePred {m : ℕ} (hm : 0 < m) : Equiv.Perm (Fin m) := by
  letI : NeZero m := ⟨hm.ne'⟩
  exact Equiv.subRight 1

/-- The distinguished zero vertex, without requiring a global `NeZero m` instance. -/
def finZero {m : ℕ} (hm : 0 < m) : Fin m := ⟨0, hm⟩

@[simp] theorem finZero_val {m : ℕ} (hm : 0 < m) : (finZero hm).val = 0 := rfl

/-- Away from zero, the canonical predecessor has the expected natural value. -/
theorem finCyclePred_val_of_ne_zero {m : ℕ} (hm : 0 < m) (v : Fin m)
    (hv : v ≠ finZero hm) :
    (finCyclePred hm v).val = v.val - 1 := by
  let : NeZero m := ⟨hm.ne'⟩
  have hv' : v ≠ (0 : Fin m) := by
    simpa [finZero] using hv
  simp only [finCyclePred, Equiv.subRight_apply]
  exact Fin.val_sub_one_of_ne_zero hv'

/-- Number of used endpoints up to and including `v` in the linear order on `Fin m`. -/
def prefixCount {m : ℕ} (used : Finset (Fin m)) (v : Fin m) : ℕ :=
  (used.filter fun u ↦ u ≤ v).card

/-- Encode a Boolean base bit as its natural parity value. -/
def boolNat (base : Bool) : ℕ := if base then 1 else 0

@[simp] theorem boolNat_false : boolNat false = 0 := rfl
@[simp] theorem boolNat_true : boolNat true = 1 := rfl

/-- The edge at `v` is selected exactly when the prefix parity equals the base bit. -/
noncomputable def selection {m : ℕ} (used : Finset (Fin m)) (base : Bool) : Finset (Fin m) :=
  Finset.univ.filter fun v ↦ prefixCount used v % 2 = boolNat base

@[simp] theorem mem_selection {m : ℕ} (used : Finset (Fin m)) (base : Bool) (v : Fin m) :
    v ∈ selection used base ↔ prefixCount used v % 2 = boolNat base := by
  classical
  simp [selection]

/-- Prefix count at the final vertex is the total cardinality. -/
theorem prefixCount_last {k : ℕ} (used : Finset (Fin (k + 1))) :
    prefixCount used (Fin.last k) = used.card := by
  unfold prefixCount
  congr 1
  ext u
  simp only [Finset.mem_filter]
  constructor
  · exact fun hu ↦ hu.1
  · intro hu
    exact ⟨hu, Fin.le_last u⟩

/-- Before a nonzero vertex, the prefix gains exactly that vertex when it is used. -/
theorem prefixCount_eq_pred_add_indicator {m : ℕ} (hm : 0 < m)
    (used : Finset (Fin m)) (v : Fin m) (hv : v ≠ finZero hm) :
    prefixCount used v = prefixCount used (finCyclePred hm v) + if v ∈ used then 1 else 0 := by
  classical
  have hpval : (finCyclePred hm v).val = v.val - 1 := by
    exact finCyclePred_val_of_ne_zero hm v hv
  by_cases hvu : v ∈ used
  · have heq : (used.filter fun u ↦ u ≤ v) =
        insert v (used.filter fun u ↦ u ≤ finCyclePred hm v) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hu, huv⟩
        by_cases huv' : u = v
        · exact Or.inl huv'
        · right
          refine ⟨hu, ?_⟩
          apply Fin.le_iff_val_le_val.mpr
          rw [hpval]
          have hlt : u.val < v.val := lt_of_le_of_ne huv (by simpa [Fin.ext_iff] using huv')
          omega
      · rintro (rfl | ⟨hu, huPred⟩)
        · exact ⟨hvu, le_rfl⟩
        · refine ⟨hu, ?_⟩
          apply Fin.le_iff_val_le_val.mpr
          have := Fin.le_iff_val_le_val.mp huPred
          rw [hpval] at this
          omega
    rw [prefixCount, prefixCount, heq, Finset.card_insert_of_notMem]
    · simp [hvu]
    · simp only [Finset.mem_filter]
      push Not
      intro _
      apply Fin.lt_def.mpr
      rw [hpval]
      have hvne : v.val ≠ 0 := by
        intro h
        apply hv
        apply Fin.ext
        simpa [finZero] using h
      have hvpos : 0 < v.val := Nat.pos_of_ne_zero hvne
      omega
  · have heq : (used.filter fun u ↦ u ≤ v) =
        used.filter fun u ↦ u ≤ finCyclePred hm v := by
      ext u
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hu, huv⟩
        refine ⟨hu, ?_⟩
        apply Fin.le_iff_val_le_val.mpr
        rw [hpval]
        have hne : u ≠ v := fun h ↦ hvu (h ▸ hu)
        have hlt : u.val < v.val := lt_of_le_of_ne huv (by simpa [Fin.ext_iff] using hne)
        omega
      · rintro ⟨hu, huPred⟩
        refine ⟨hu, ?_⟩
        apply Fin.le_iff_val_le_val.mpr
        have := Fin.le_iff_val_le_val.mp huPred
        rw [hpval] at this
        omega
    simp [prefixCount, heq, hvu]

/-- At zero, the predecessor prefix is the total cardinality and the zero prefix
is precisely the indicator of membership of zero. -/
theorem prefixCount_zero_and_pred {m : ℕ} (hm : 0 < m) (used : Finset (Fin m)) :
    prefixCount used (finZero hm) = (if finZero hm ∈ used then 1 else 0) ∧
      prefixCount used (finCyclePred hm (finZero hm)) = used.card := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  constructor
  · unfold prefixCount
    have heq : ((used.filter fun u ↦ u ≤ finZero (by omega : 0 < k + 1))) =
        if finZero (by omega : 0 < k + 1) ∈ used
          then {finZero (by omega : 0 < k + 1)} else ∅ := by
      ext u
      by_cases hz : finZero (by omega : 0 < k + 1) ∈ used
      · simp only [hz, ↓reduceIte, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hu, huv⟩
          apply Fin.ext
          have := Fin.le_iff_val_le_val.mp huv
          simp only [finZero_val] at this ⊢
          omega
        · rintro rfl
          exact ⟨hz, le_rfl⟩
      · simp only [hz, ↓reduceIte, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hu, huv⟩
        apply hz
        have huv0 : u = finZero (by omega : 0 < k + 1) := by
          apply Fin.ext
          have := Fin.le_iff_val_le_val.mp huv
          simp only [finZero_val] at this ⊢
          omega
        simpa [huv0] using hu
    rw [heq]
    split <;> simp
  · have hpred : finCyclePred (by omega : 0 < k + 1)
        (finZero (by omega : 0 < k + 1)) = Fin.last k := by
      let : NeZero (k + 1) := ⟨by omega⟩
      ext
      simp [finCyclePred, finZero, Fin.last]
    rw [hpred]
    exact prefixCount_last used

/-- Adding one toggles parity relative to either Boolean base. -/
theorem add_one_parity_eq_boolNat_iff_not (a : ℕ) (base : Bool) :
    (a + 1) % 2 = boolNat base ↔ ¬a % 2 = boolNat base := by
  cases base <;> simp [boolNat] <;> omega

/-- Flipping the base bit complements the selected cycle edges. -/
theorem selection_not_base {m : ℕ} (used : Finset (Fin m)) (base : Bool) :
    selection used (!base) = Finset.univ \ selection used base := by
  classical
  ext v
  rw [mem_selection]
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_selection]
  have hlt : prefixCount used v % 2 < 2 := Nat.mod_lt _ (by omega)
  cases base <;> simp only [Bool.not_false, Bool.not_true, boolNat_false, boolNat_true] <;>
    omega

/-- Across a used endpoint selection toggles; across an unused endpoint it is
unchanged.  Even cardinality is exactly what makes the assertion true at the
cyclic wraparound. -/
theorem mem_finCyclePred_selection_iff {m : ℕ} (hm : 0 < m)
    (used : Finset (Fin m)) (base : Bool) (heven : Even used.card) (v : Fin m) :
    finCyclePred hm v ∈ selection used base ↔
      if v ∈ used then v ∉ selection used base else v ∈ selection used base := by
  classical
  by_cases hv0 : v = finZero hm
  · subst v
    obtain ⟨hzero, hpred⟩ := prefixCount_zero_and_pred hm used
    obtain ⟨q, hcard⟩ := heven
    rw [mem_selection, mem_selection, hpred, hzero, hcard]
    by_cases hused : finZero hm ∈ used <;>
      cases base <;> simp [hused, boolNat] <;> omega
  · rw [mem_selection, mem_selection]
    rw [prefixCount_eq_pred_add_indicator hm used v hv0]
    by_cases hused : v ∈ used
    · simp only [hused, if_pos]
      have ht := add_one_parity_eq_boolNat_iff_not
        (prefixCount used (finCyclePred hm v)) base
      tauto
    · simp [hused]

/-- The prescribed alternating sign at a used endpoint.  The first used
endpoint has sign determined by `base`, and signs alternate in increasing
order because `prefixCount` increases by one at each used endpoint. -/
def alternatingBoundary {m : ℕ} (used : Finset (Fin m)) (base : Bool) (v : Fin m) : ℤ :=
  if v ∈ used then
    if prefixCount used v % 2 = boolNat base then -1 else 1
  else 0

/-- Exact evaluation of `Coefficient.cycleBoundary` for the canonical
prefix-parity solution. -/
theorem cycleBoundary_selection {m : ℕ} (hm : 0 < m)
    (used : Finset (Fin m)) (base : Bool) (heven : Even used.card) (v : Fin m) :
    Coefficient.cycleBoundary (finCyclePred hm) (selection used base) v =
      alternatingBoundary used base v := by
  classical
  have hpred := mem_finCyclePred_selection_iff hm used base heven v
  by_cases hused : v ∈ used
  · simp only [hused, if_pos] at hpred
    by_cases hcur : v ∈ selection used base
    · have hpred' : finCyclePred hm v ∉ selection used base := by
        simpa [hcur] using hpred
      have hpar : prefixCount used v % 2 = boolNat base :=
        (mem_selection used base v).mp hcur
      simp [Coefficient.cycleBoundary, alternatingBoundary, hused, hcur, hpred', hpar]
    · have hpred' : finCyclePred hm v ∈ selection used base := by
        exact hpred.mpr hcur
      have hpar : ¬prefixCount used v % 2 = boolNat base := by
        intro hp
        exact hcur ((mem_selection used base v).mpr hp)
      simp [Coefficient.cycleBoundary, alternatingBoundary, hused, hcur, hpred', hpar]
  · simp only [hused, if_false] at hpred
    by_cases hcur : v ∈ selection used base
    · have hpred' : finCyclePred hm v ∈ selection used base := hpred.mpr hcur
      simp [Coefficient.cycleBoundary, alternatingBoundary, hused, hcur, hpred']
    · have hpred' : finCyclePred hm v ∉ selection used base := by
        exact fun hp ↦ hcur (hpred.mp hp)
      simp [Coefficient.cycleBoundary, alternatingBoundary, hused, hcur, hpred']

/-- Every vertex can be reached from every other vertex by iterating the
canonical predecessor. -/
theorem finCyclePred_transitive {m : ℕ} (hm : 0 < m) (u v : Fin m) :
    ∃ k : ℕ, (finCyclePred hm ^ k) u = v := by
  let : NeZero m := ⟨hm.ne'⟩
  refine ⟨(u - v).val, ?_⟩
  have hpow : ∀ k : ℕ, (finCyclePred hm ^ k) u = u - Fin.ofNat m k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        simp only [finCyclePred, Equiv.subRight_apply]
        rw [show Fin.ofNat m (k + 1) = Fin.ofNat m k + 1 by
          apply Fin.ext
          change (k + 1) % m = (k % m + 1 % m) % m
          exact Nat.add_mod k 1 m]
        abel
  rw [hpow]
  have hcoe : Fin.ofNat m (u - v).val = u - v := by
    apply Fin.ext
    simp [Fin.ofNat, Nat.mod_eq_of_lt (u - v).isLt]
  rw [hcoe]
  abel

end CycleBoundary

/-! ### Upstream module `ErdosProblems/Erdos842/TriangleToggle.lean` -/

/-!
# The canonical triangle toggle

This file gives the concrete canonical interface to the generic directed-triangle lemmas in
`Coefficient`. A survivor has a proper nonempty restriction on every triangle. On every balanced
nonsurvivor, symmetric difference with the three occurrences of the least degenerate triangle is
a fixed-point-free, sign-reversing involution preserving the cancellation domain.
-/

/-! ### Upstream module `ErdosProblems/Erdos842/SurvivorChords.lean` -/

/-!
# Unoriented chord keys of canonical survivors

A nonempty proper restriction of a cyclically directed triangle has boundary values `+1`, `-1`,
and `0`.  The unique zero-boundary vertex is the side/chord key; complementing the restriction
reverses its orientation while preserving this key.  This file records the exact two-element
fiber over every key and lifts the construction to canonical survivor selections.
-/

namespace SurvivorChords

open Erdos842.Coefficient
/-! ## One directed triangle -/

/-- The unoriented chord represented by a triangle restriction: the unique zero-boundary vertex
for a nondegenerate restriction. -/
def unorientedChordKey (S : Finset (Fin 3)) : Fin 3 :=
  triangleChordIndex S

/-- A canonical representative of the two orientations of the chord opposite `k`. -/
def baseRestriction (k : Fin 3) : Finset (Fin 3) :=
  {triSucc k}

theorem zero_boundary_existsUnique
    (S : Finset (Fin 3)) (hne : S ≠ ∅) (hfull : S ≠ Finset.univ) :
    ∃! k, triangleBoundary S k = 0 := by
  refine ⟨unorientedChordKey S, triangleBoundary_chordIndex_eq_zero S hne hfull, ?_⟩
  intro k hk
  obtain ⟨p, q, hpq, hp, hq, hrest⟩ := triangleBoundary_nondegenerate S hne hfull
  have hkey := triangleBoundary_chordIndex_eq_zero S hne hfull
  have huniq : ∀ a b : Fin 3,
      triangleBoundary S a = 0 → triangleBoundary S b = 0 → a = b := by
    intro a b ha hb
    fin_cases p <;> fin_cases q <;> fin_cases a <;> fin_cases b <;> simp_all
  exact huniq k (unorientedChordKey S) hk hkey

theorem zero_boundary_iff_key
    (S : Finset (Fin 3)) (hne : S ≠ ∅) (hfull : S ≠ Finset.univ) (k : Fin 3) :
    triangleBoundary S k = 0 ↔ k = unorientedChordKey S := by
  constructor
  · intro hk
    exact (zero_boundary_existsUnique S hne hfull).unique hk
      (triangleBoundary_chordIndex_eq_zero S hne hfull)
  · rintro rfl
    exact triangleBoundary_chordIndex_eq_zero S hne hfull

/-- Complementation reverses orientation but preserves the unoriented chord. -/
@[simp] theorem unorientedChordKey_compl (S : Finset (Fin 3)) :
    unorientedChordKey (Finset.univ \ S) = unorientedChordKey S :=
  triangleChordIndex_compl S

@[simp] theorem unorientedChordKey_baseRestriction (k : Fin 3) :
    unorientedChordKey (baseRestriction k) = k := by
  fin_cases k <;> decide

lemma fin3_eq_self_or_succ_or_pred (k j : Fin 3) :
    j = k ∨ j = triSucc k ∨ j = triPred k := by
  fin_cases k <;> fin_cases j <;> simp

/-! ## Canonical survivors -/

end SurvivorChords

/-! ### Upstream module `ErdosProblems/Erdos842/OrientedRestriction.lean` -/

/-!
# Boolean orientations of a triangle chord

For each unoriented chord key `k : Fin 3`, there are exactly two proper nonempty restrictions
of the cyclically directed triangle.  This file chooses the singleton `baseRestriction k` as the
`true` orientation and its complement as the `false` orientation.  It records their complete
boundary vectors and a uniqueness principle suited to constructing canonical survivors.
-/

namespace OrientedRestriction

open Erdos842.Coefficient
open Erdos842.SurvivorChords

/-- The two oriented restrictions above an unoriented chord key.  `true` is the canonical
singleton `baseRestriction`; `false` is its complementary orientation. -/
def orientedRestriction (k : Fin 3) (isBase : Bool) : Finset (Fin 3) :=
  if isBase then baseRestriction k else Finset.univ \ baseRestriction k

/-- The boundary value at the cyclic successor of the chord key. -/
def successorBoundary (isBase : Bool) : ℤ :=
  if isBase then -1 else 1

@[simp] theorem successorBoundary_true : successorBoundary true = -1 := rfl

@[simp] theorem successorBoundary_false : successorBoundary false = 1 := rfl

/-- Both Boolean orientations select at least one directed triangle side. -/
@[simp] theorem orientedRestriction_ne_empty (k : Fin 3) (isBase : Bool) :
    orientedRestriction k isBase ≠ ∅ := by
  decide +revert

/-- Both Boolean orientations omit at least one directed triangle side. -/
@[simp] theorem orientedRestriction_ne_univ (k : Fin 3) (isBase : Bool) :
    orientedRestriction k isBase ≠ (Finset.univ : Finset (Fin 3)) := by
  decide +revert

/-- The two Boolean orientations lie over the requested unoriented chord key. -/
@[simp] theorem unorientedChordKey_orientedRestriction (k : Fin 3) (isBase : Bool) :
    unorientedChordKey (orientedRestriction k isBase) = k := by
  cases isBase <;> simp [orientedRestriction]

/-- The boundary vanishes at the unoriented chord key. -/
@[simp] theorem triangleBoundary_orientedRestriction_key (k : Fin 3) (isBase : Bool) :
    triangleBoundary (orientedRestriction k isBase) k = 0 := by
  decide +revert

/-- At `k + 1` cyclically, the boundary is `-1` for the base orientation and `+1` for its
complement. -/
@[simp] theorem triangleBoundary_orientedRestriction_succ
    (k : Fin 3) (isBase : Bool) :
    triangleBoundary (orientedRestriction k isBase) (triSucc k) =
      successorBoundary isBase := by
  decide +revert

/-- At `k + 2` cyclically, the boundary has the opposite sign from the value at `k + 1`. -/
@[simp] theorem triangleBoundary_orientedRestriction_pred
    (k : Fin 3) (isBase : Bool) :
    triangleBoundary (orientedRestriction k isBase) (triPred k) =
      -successorBoundary isBase := by
  decide +revert

/-- A proper nonempty restriction is uniquely determined by its unoriented key and its boundary
value at the cyclic successor of that key. -/
theorem eq_orientedRestriction_of_key_of_boundary_succ
    (S : Finset (Fin 3)) (k : Fin 3) (isBase : Bool)
    (hne : S ≠ ∅) (hfull : S ≠ Finset.univ)
    (hkey : unorientedChordKey S = k)
    (hsucc : triangleBoundary S (triSucc k) = successorBoundary isBase) :
    S = orientedRestriction k isBase := by
  decide +revert

end OrientedRestriction

/-! ### Upstream module `ErdosProblems/Erdos842/SurvivorFibres.lean` -/

/-!
# Canonical survivor fibres for Erdős Problem 842

This file joins the cyclic-boundary construction to the canonical survivor
and chord APIs.  It proves that the chord key of every survivor is good and
that every good key has exactly the two complementary survivor orientations.
-/

namespace SurvivorFibres

open Erdos842.Parity
open Erdos842.Coefficient

/-- The selected Hamilton-cycle occurrences of a canonical occurrence set. -/
noncomputable def cycleRestriction {n : ℕ}
    (S : Finset (CanonicalOccurrence n)) : Finset (Fin (3 * n)) :=
  Finset.univ.filter fun v ↦ Sum.inl v ∈ S

@[simp] theorem mem_cycleRestriction {n : ℕ}
    (S : Finset (CanonicalOccurrence n)) (v : Fin (3 * n)) :
    v ∈ cycleRestriction S ↔ Sum.inl v ∈ S := by
  classical
  simp [cycleRestriction]

/-- The canonical cyclic successor is inverse to our canonical predecessor. -/
theorem finCyclicSucc_eq_iff_eq_finCyclePred {m : ℕ} (hm : 0 < m)
    (u v : Fin m) :
    finCyclicSucc m u = v ↔ u = CycleBoundary.finCyclePred hm v := by
  let : NeZero m := ⟨hm.ne'⟩
  simp only [finCyclicSucc_eq_finRotate, finRotate_apply,
    CycleBoundary.finCyclePred, Equiv.subRight_apply]
  constructor <;> intro h
  · rw [← h]
    abel
  · rw [h]
    abel

/-- Balance decomposes into the cyclic boundary and the local triangle
boundary. -/
theorem cycleBoundary_add_triangleBoundary_eq_zero
    {n : ℕ} (hn : 0 < n)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    {S : Finset (CanonicalOccurrence n)}
    (hbal : (canonicalIndexedArcs n triangleCoord).Balanced S)
    (i : Fin n) (j : Fin 3) :
    cycleBoundary (CycleBoundary.finCyclePred (by omega : 0 < 3 * n))
        (cycleRestriction S) (canonicalTriangleVertices n triangleCoord i j) +
      triangleBoundary
        ((canonicalDirectedTriangle n triangleCoord i).restriction S) j = 0 := by
  classical
  let v := canonicalTriangleVertices n triangleCoord i j
  let p := CycleBoundary.finCyclePred (by omega : 0 < 3 * n) v
  have hvcoord : triangleCoord v = (i, j) := by
    simp [v, canonicalTriangleVertices]
  have hpcycle : finCyclicSucc (3 * n) p = v :=
    (finCyclicSucc_eq_iff_eq_finCyclePred (by omega : 0 < 3 * n) p v).2 rfl
  have hout :
      ((S.filter fun a ↦
        (canonicalIndexedArcs n triangleCoord).tail a = v).card) =
        (if Sum.inl v ∈ S then 1 else 0) +
          if Sum.inr (i, j) ∈ S then 1 else 0 := by
    have hset : S.filter (fun a ↦
        (canonicalIndexedArcs n triangleCoord).tail a = v) =
        (if Sum.inl v ∈ S then {Sum.inl v} else ∅) ∪
          if Sum.inr (i, j) ∈ S then {Sum.inr (i, j)} else ∅ := by
      ext a
      cases a with
      | inl u =>
          rw [Finset.mem_filter]
          change (Sum.inl u ∈ S ∧ u = v) ↔ _
          by_cases hmem : Sum.inl v ∈ S <;> simp [hmem] <;> aesop
      | inr q =>
          rw [Finset.mem_filter]
          change (Sum.inr q ∈ S ∧ triangleCoord.symm q = v) ↔ _
          have hq : triangleCoord.symm q = v ↔ q = (i, j) := by
            simp [Equiv.symm_apply_eq, hvcoord]
          rw [hq]
          by_cases hmem : Sum.inr (i, j) ∈ S <;>
            simp [hmem] <;> aesop
    rw [hset]
    by_cases hc : Sum.inl v ∈ S <;>
      by_cases ht : Sum.inr (i, j) ∈ S <;> simp [hc, ht]
  have hin :
      ((S.filter fun a ↦
        (canonicalIndexedArcs n triangleCoord).head a = v).card) =
        (if Sum.inl p ∈ S then 1 else 0) +
          if Sum.inr (i, triPred j) ∈ S then 1 else 0 := by
    have hset : S.filter (fun a ↦
        (canonicalIndexedArcs n triangleCoord).head a = v) =
        (if Sum.inl p ∈ S then {Sum.inl p} else ∅) ∪
          if Sum.inr (i, triPred j) ∈ S then {Sum.inr (i, triPred j)} else ∅ := by
      ext a
      cases a with
      | inl u =>
          rw [Finset.mem_filter]
          change (Sum.inl u ∈ S ∧ finCyclicSucc (3 * n) u = v) ↔ _
          have hu : finCyclicSucc (3 * n) u = v ↔ u = p := by
            exact finCyclicSucc_eq_iff_eq_finCyclePred (by omega : 0 < 3 * n) u v
          rw [hu]
          by_cases hmem : Sum.inl p ∈ S <;> simp [hmem] <;> aesop
      | inr q =>
          rw [Finset.mem_filter]
          change (Sum.inr q ∈ S ∧ triangleCoord.symm (q.1, q.2 + 1) = v) ↔ _
          have hq : triangleCoord.symm (q.1, q.2 + 1) = v ↔
              q = (i, triPred j) := by
            rw [Equiv.symm_apply_eq, hvcoord]
            rcases q with ⟨q1, q2⟩
            fin_cases q2 <;> fin_cases j <;> simp [triPred]
          rw [hq]
          by_cases hmem : Sum.inr (i, triPred j) ∈ S <;> simp [hmem] <;> aesop
    rw [hset]
    by_cases hc : Sum.inl p ∈ S <;>
      by_cases ht : Sum.inr (i, triPred j) ∈ S <;> simp [hc, ht]
  have hcard := hbal v
  change (S.filter fun a ↦
      (canonicalIndexedArcs n triangleCoord).head a = v).card =
    (S.filter fun a ↦
      (canonicalIndexedArcs n triangleCoord).tail a = v).card at hcard
  rw [hin, hout] at hcard
  simp only [cycleBoundary, triangleBoundary, mem_cycleRestriction,
    DirectedTriangle.mem_restriction, canonicalDirectedTriangle]
  change
    ((if Sum.inl p ∈ S then 1 else 0) - (if Sum.inl v ∈ S then 1 else 0)) +
      ((if Sum.inr (i, triPred j) ∈ S then 1 else 0) -
        (if Sum.inr (i, j) ∈ S then 1 else 0)) = 0
  split_ifs at hcard ⊢ <;> omega

/-- The inclusive prefix count of a member is one plus its rank in the
increasing enumeration of the finset. -/
theorem prefixCount_eq_orderRank_succ {m k : ℕ}
    (s : Finset (Fin m)) (hcard : s.card = k) {x : Fin m} (hx : x ∈ s) :
    CycleBoundary.prefixCount s x =
      ((s.orderIsoOfFin hcard).symm ⟨x, hx⟩).val + 1 := by
  classical
  let r := (s.orderIsoOfFin hcard).symm ⟨x, hx⟩
  change (s.filter fun y ↦ y ≤ x).card = r.val + 1
  rw [← Fin.card_Iic r]
  apply Finset.card_bij (fun y hy ↦
    (s.orderIsoOfFin hcard).symm
      ⟨y, (Finset.mem_filter.mp hy).1⟩)
  · intro y hy
    rw [Finset.mem_Iic]
    apply (s.orderIsoOfFin hcard).symm.le_iff_le.mpr
    exact (Finset.mem_filter.mp hy).2
  · intro a ha b hb hab
    exact congrArg Subtype.val ((s.orderIsoOfFin hcard).symm.injective hab)
  · intro q hq
    refine ⟨((s.orderIsoOfFin hcard) q).val, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨((s.orderIsoOfFin hcard) q).property, ?_⟩
      change (s.orderIsoOfFin hcard) q ≤ ⟨x, hx⟩
      rw [← (s.orderIsoOfFin hcard).apply_symm_apply ⟨x, hx⟩]
      apply (s.orderIsoOfFin hcard).le_iff_le.mpr
      exact Finset.mem_Iic.mp hq
    · convert (s.orderIsoOfFin hcard).symm_apply_apply q using 1

/-- For the selected chord endpoints, `prefixCount` is one plus the compressed
Hamiltonian rank used by `GoodChords.endpointCyclicOrder`. -/
theorem prefixCount_selectedEndpoint {n : ℕ}
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (key : Fin n → Fin 3) (p : ChordCrossing.Endpoint (Fin n)) :
    CycleBoundary.prefixCount (GoodChords.selectedVertices triangleCoord key)
        (GoodChords.selectedEndpoint triangleCoord key p) =
      (GoodChords.endpointCyclicOrder triangleCoord key p).val + 1 := by
  classical
  let used := GoodChords.selectedVertices triangleCoord key
  have hp : GoodChords.selectedEndpoint triangleCoord key p ∈ used :=
    (GoodChords.mem_selectedVertices triangleCoord key _).2 ⟨p, rfl⟩
  have h := prefixCount_eq_orderRank_succ used
    (GoodChords.card_selectedVertices triangleCoord key) hp
  calc
    CycleBoundary.prefixCount used
        (GoodChords.selectedEndpoint triangleCoord key p) =
        ((used.orderIsoOfFin
          (GoodChords.card_selectedVertices triangleCoord key)).symm
            ⟨GoodChords.selectedEndpoint triangleCoord key p, hp⟩).val + 1 := h
    _ = (GoodChords.endpointCyclicOrder triangleCoord key p).val + 1 := by
      congr 2

/-- The selected vertices are exactly those whose local coordinate is not the
vertex opposite the selected chord. -/
theorem mem_selectedVertices_iff_coord_ne_key {n : ℕ}
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (key : Fin n → Fin 3) (i : Fin n) (j : Fin 3) :
    GoodChords.triangleVertices triangleCoord i j ∈
        GoodChords.selectedVertices triangleCoord key ↔ j ≠ key i := by
  classical
  rw [GoodChords.mem_selectedVertices]
  constructor
  · rintro ⟨⟨q, e⟩, h⟩
    have hc := congrArg triangleCoord h
    rw [GoodChords.triangleCoord_selectedEndpoint] at hc
    simp only [GoodChords.triangleVertices, Equiv.apply_symm_apply,
      Prod.mk.injEq] at hc
    rcases hc with ⟨hqi, hcoord⟩
    intro hj
    have hcoord' : (if e = 0 then key i + 1 else key i + 2) = j := by
      simpa [hqi] using hcoord
    rw [hj] at hcoord'
    generalize hk : key i = k at hcoord'
    fin_cases e <;> fin_cases k <;> simp_all
  · intro hne
    rcases fin_three_cyclic_adj hne.symm with h | h
    · refine ⟨(i, 0), ?_⟩
      apply triangleCoord.injective
      rw [GoodChords.triangleCoord_selectedEndpoint]
      simp [GoodChords.triangleVertices, h]
    · refine ⟨(i, 1), ?_⟩
      have h2 : key i + 2 = j := by
        generalize hk : key i = k at h ⊢
        fin_cases k <;> fin_cases j <;> simp_all
      apply triangleCoord.injective
      rw [GoodChords.triangleCoord_selectedEndpoint]
      simp [GoodChords.triangleVertices, h2]

/-- In a nondegenerate directed triangle the two endpoints of the chord
opposite `triangleChordIndex` carry different boundary signs. -/
theorem triangleBoundary_chord_endpoints_ne
    (R : Finset (Fin 3)) (hne : R ≠ ∅) (hfull : R ≠ Finset.univ) :
    triangleBoundary R (triangleChordIndex R + 1) ≠
      triangleBoundary R (triangleChordIndex R + 2) := by
  revert R
  decide

/-- The cyclic boundary of a survivor is supported exactly at the two
endpoints retained from every triangle. -/
theorem survivor_cycleBoundary_support {n : ℕ} (hn : 0 < n)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    {S : Finset (CanonicalOccurrence n)}
    (hS : S ∈ canonicalSurvivors n triangleCoord) (v : Fin (3 * n)) :
    cycleBoundary (CycleBoundary.finCyclePred (by omega : 0 < 3 * n))
        (cycleRestriction S) v ≠ 0 ↔
      v ∈ GoodChords.selectedVertices triangleCoord
        (canonicalChordKey n triangleCoord S) := by
  let i := (triangleCoord v).1
  let j := (triangleCoord v).2
  have hv : v = GoodChords.triangleVertices triangleCoord i j := by
    apply triangleCoord.injective
    simp [i, j, GoodChords.triangleVertices]
  have hv' : v = canonicalTriangleVertices n triangleCoord i j := by
    simpa [canonicalTriangleVertices, GoodChords.triangleVertices] using hv
  have hbal := (mem_canonicalSurvivors n triangleCoord S).mp hS |>.1
  have hdeg := (mem_canonicalSurvivors n triangleCoord S).mp hS |>.2
  have hnondeg :
      (canonicalDirectedTriangle n triangleCoord i).restriction S ≠ ∅ ∧
        (canonicalDirectedTriangle n triangleCoord i).restriction S ≠ Finset.univ := by
    have hi : i ∉ canonicalDegenerateIndices n triangleCoord S := by
      rw [hdeg]
      simp
    rw [mem_canonicalDegenerateIndices] at hi
    push Not at hi
    exact ⟨hi.1.ne_empty, hi.2⟩
  have hsum := cycleBoundary_add_triangleBoundary_eq_zero hn triangleCoord hbal i j
  have hsum' :
      cycleBoundary (CycleBoundary.finCyclePred (by omega : 0 < 3 * n))
          (cycleRestriction S) (GoodChords.triangleVertices triangleCoord i j) +
        triangleBoundary ((canonicalDirectedTriangle n triangleCoord i).restriction S) j = 0 := by
    simpa [canonicalTriangleVertices, GoodChords.triangleVertices] using hsum
  rw [hv']
  rw [show canonicalTriangleVertices n triangleCoord i j =
    GoodChords.triangleVertices triangleCoord i j from rfl]
  rw [mem_selectedVertices_iff_coord_ne_key]
  have hzero := SurvivorChords.zero_boundary_iff_key
    ((canonicalDirectedTriangle n triangleCoord i).restriction S)
    hnondeg.1 hnondeg.2 j
  change triangleBoundary ((canonicalDirectedTriangle n triangleCoord i).restriction S) j = 0 ↔
    j = canonicalChordKey n triangleCoord S i at hzero
  constructor
  · intro hcycle hkey
    have htri : triangleBoundary
        ((canonicalDirectedTriangle n triangleCoord i).restriction S) j = 0 :=
      hzero.mpr hkey
    apply hcycle
    rw [htri] at hsum'
    simpa using hsum'
  · intro hkey hcycle
    have htri : triangleBoundary
        ((canonicalDirectedTriangle n triangleCoord i).restriction S) j = 0 := by
      rw [hcycle] at hsum'
      simpa using hsum'
    exact hkey (hzero.mp htri)

/-- A survivor's Hamilton-cycle restriction is one of the two prefix-parity
solutions for the support determined by its chord key. -/
theorem survivor_cycleRestriction_eq_selection {n : ℕ} (hn : 0 < n)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    {S : Finset (CanonicalOccurrence n)}
    (hS : S ∈ canonicalSurvivors n triangleCoord) :
    ∃ base : Bool, cycleRestriction S =
      CycleBoundary.selection
        (GoodChords.selectedVertices triangleCoord
          (canonicalChordKey n triangleCoord S)) base := by
  classical
  let used := GoodChords.selectedVertices triangleCoord
    (canonicalChordKey n triangleCoord S)
  have heven : Even used.card := by
    rw [GoodChords.card_selectedVertices]
    exact even_two_mul _
  have hsupport : ∀ v,
      (cycleBoundary (CycleBoundary.finCyclePred (by omega : 0 < 3 * n))
          (cycleRestriction S) v ≠ 0 ↔
        cycleBoundary (CycleBoundary.finCyclePred (by omega : 0 < 3 * n))
          (CycleBoundary.selection used false) v ≠ 0) := by
    intro v
    rw [survivor_cycleBoundary_support hn triangleCoord hS v,
      CycleBoundary.cycleBoundary_selection
        (by omega : 0 < 3 * n) used false heven v]
    change (v ∈ used) ↔ CycleBoundary.alternatingBoundary used false v ≠ 0
    by_cases hv : v ∈ used
    · by_cases hp : CycleBoundary.prefixCount used v % 2 = 0 <;>
        simp [CycleBoundary.alternatingBoundary, hv, hp]
    · simp [CycleBoundary.alternatingBoundary, hv]
  rcases eq_or_compl_of_cycleBoundary_support_eq
      (CycleBoundary.finCyclePred (by omega : 0 < 3 * n))
      (CycleBoundary.finCyclePred_transitive (by omega : 0 < 3 * n))
      hsupport with h | h
  · exact ⟨false, h⟩
  · refine ⟨true, ?_⟩
    change cycleRestriction S = CycleBoundary.selection used true
    have hc := CycleBoundary.selection_not_base used false
    simp only [Bool.not_false] at hc
    rw [hc]
    exact h

/-- Different prefix-parity boundary signs at two selected endpoints force
different canonical alternating Boolean signs in the compressed endpoint
order. -/
theorem alternatingSign_ne_of_boundary_ne {n : ℕ}
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (key : Fin n → Fin 3) (base : Bool)
    (p q : ChordCrossing.Endpoint (Fin n))
    (hne : CycleBoundary.alternatingBoundary
        (GoodChords.selectedVertices triangleCoord key) base
          (GoodChords.selectedEndpoint triangleCoord key p) ≠
      CycleBoundary.alternatingBoundary
        (GoodChords.selectedVertices triangleCoord key) base
          (GoodChords.selectedEndpoint triangleCoord key q)) :
    ChordCrossing.alternatingSign
        (GoodChords.endpointCyclicOrder triangleCoord key) false p ≠
      ChordCrossing.alternatingSign
        (GoodChords.endpointCyclicOrder triangleCoord key) false q := by
  classical
  let used := GoodChords.selectedVertices triangleCoord key
  have hp : GoodChords.selectedEndpoint triangleCoord key p ∈ used :=
    (GoodChords.mem_selectedVertices triangleCoord key _).2 ⟨p, rfl⟩
  have hq : GoodChords.selectedEndpoint triangleCoord key q ∈ used :=
    (GoodChords.mem_selectedVertices triangleCoord key _).2 ⟨q, rfl⟩
  rw [CycleBoundary.alternatingBoundary, if_pos hp,
    CycleBoundary.alternatingBoundary, if_pos hq] at hne
  rw [prefixCount_selectedEndpoint, prefixCount_selectedEndpoint] at hne
  unfold ChordCrossing.alternatingSign
  let rp := (GoodChords.endpointCyclicOrder triangleCoord key p).val
  let rq := (GoodChords.endpointCyclicOrder triangleCoord key q).val
  change (if rp % 2 = 0 then false else true) ≠
    (if rq % 2 = 0 then false else true)
  change (if (rp + 1) % 2 = CycleBoundary.boolNat base then (-1 : ℤ) else 1) ≠
    (if (rq + 1) % 2 = CycleBoundary.boolNat base then (-1 : ℤ) else 1) at hne
  cases base <;>
    by_cases hp0 : rp % 2 = 0 <;>
    by_cases hq0 : rq % 2 = 0 <;>
    simp [CycleBoundary.boolNat, hp0, hq0] at hne ⊢ <;> omega

/-- The chord key of every canonical survivor has even selected crossing
degree at every triangle, hence belongs to the canonical good-key finset. -/
theorem canonicalChordKey_mem_good {n : ℕ} (hn : 0 < n)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    {S : Finset (CanonicalOccurrence n)}
    (hS : S ∈ canonicalSurvivors n triangleCoord) :
    canonicalChordKey n triangleCoord S ∈
      canonicalGoodChordKeys n triangleCoord := by
  classical
  let key := canonicalChordKey n triangleCoord S
  let used := GoodChords.selectedVertices triangleCoord key
  obtain ⟨base, hcycle⟩ :=
    survivor_cycleRestriction_eq_selection hn triangleCoord hS
  have hbal := (mem_canonicalSurvivors n triangleCoord S).mp hS |>.1
  have hnondeg : ∀ i : Fin n,
      (canonicalDirectedTriangle n triangleCoord i).restriction S ≠ ∅ ∧
        (canonicalDirectedTriangle n triangleCoord i).restriction S ≠ Finset.univ := by
    intro i
    have hdeg := (mem_canonicalSurvivors n triangleCoord S).mp hS |>.2
    have hi : i ∉ canonicalDegenerateIndices n triangleCoord S := by
      rw [hdeg]
      simp
    rw [mem_canonicalDegenerateIndices] at hi
    push Not at hi
    exact ⟨hi.1.ne_empty, hi.2⟩
  have hcompat : ChordCrossing.CompatibleAlternatingBase
      (GoodChords.endpointCyclicOrder triangleCoord key) false := by
    intro i
    let p : ChordCrossing.Endpoint (Fin n) := (i, 0)
    let q : ChordCrossing.Endpoint (Fin n) := (i, 1)
    let vp := GoodChords.selectedEndpoint triangleCoord key p
    let vq := GoodChords.selectedEndpoint triangleCoord key q
    have hbp := cycleBoundary_add_triangleBoundary_eq_zero hn triangleCoord hbal
      i (key i + 1)
    have hbq := cycleBoundary_add_triangleBoundary_eq_zero hn triangleCoord hbal
      i (key i + 2)
    have hvp : canonicalTriangleVertices n triangleCoord i (key i + 1) = vp := by
      apply triangleCoord.injective
      simp [vp, p, canonicalTriangleVertices,
        GoodChords.triangleVertices, ChordCrossing.triangleSide]
    have hvq : canonicalTriangleVertices n triangleCoord i (key i + 2) = vq := by
      apply triangleCoord.injective
      simp [vq, q, canonicalTriangleVertices,
        GoodChords.triangleVertices, ChordCrossing.triangleSide]
    rw [hvp, hcycle,
      CycleBoundary.cycleBoundary_selection
        (by omega : 0 < 3 * n) used base
        (by rw [GoodChords.card_selectedVertices]; exact even_two_mul _) vp] at hbp
    rw [hvq, hcycle,
      CycleBoundary.cycleBoundary_selection
        (by omega : 0 < 3 * n) used base
        (by rw [GoodChords.card_selectedVertices]; exact even_two_mul _) vq] at hbq
    have htri := triangleBoundary_chord_endpoints_ne
      ((canonicalDirectedTriangle n triangleCoord i).restriction S)
      (hnondeg i).1 (hnondeg i).2
    change triangleBoundary ((canonicalDirectedTriangle n triangleCoord i).restriction S)
        (key i + 1) ≠
      triangleBoundary ((canonicalDirectedTriangle n triangleCoord i).restriction S)
        (key i + 2) at htri
    have halt : CycleBoundary.alternatingBoundary used base vp ≠
        CycleBoundary.alternatingBoundary used base vq := by
      intro heq
      apply htri
      linarith
    exact alternatingSign_ne_of_boundary_ne triangleCoord key base p q halt
  have hall : ChordCrossing.AllSelectedCrossingDegreesEven
      (GoodChords.endpointCyclicOrder triangleCoord key) :=
    (ChordCrossing.all_even_iff_compatibleAlternatingBase _ false).mpr hcompat
  have hgood : key ∈ GoodChords.goodSelections triangleCoord :=
    (GoodChords.mem_goodSelections_iff_allSelectedCrossingDegreesEven
      triangleCoord key).mpr hall
  rw [canonicalGoodChordKeys_eq_goodSelections]
  exact hgood

/-- Pointwise identification of the integer prefix boundary with the Boolean
alternating sign on the compressed endpoint order. -/
theorem alternatingBoundary_selectedEndpoint {n : ℕ}
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (key : Fin n → Fin 3) (base : Bool)
    (p : ChordCrossing.Endpoint (Fin n)) :
    CycleBoundary.alternatingBoundary
        (GoodChords.selectedVertices triangleCoord key) base
        (GoodChords.selectedEndpoint triangleCoord key p) =
      if ChordCrossing.alternatingSign
          (GoodChords.endpointCyclicOrder triangleCoord key) base p
        then -1 else 1 := by
  classical
  let used := GoodChords.selectedVertices triangleCoord key
  have hp : GoodChords.selectedEndpoint triangleCoord key p ∈ used :=
    (GoodChords.mem_selectedVertices triangleCoord key _).2 ⟨p, rfl⟩
  rw [CycleBoundary.alternatingBoundary, if_pos hp]
  rw [prefixCount_selectedEndpoint]
  unfold ChordCrossing.alternatingSign
  let r := (GoodChords.endpointCyclicOrder triangleCoord key p).val
  change (if (r + 1) % 2 = CycleBoundary.boolNat base then (-1 : ℤ) else 1) =
    if (if r % 2 = 0 then base else !base) then -1 else 1
  cases base <;> by_cases hr : r % 2 = 0 <;>
    simp [CycleBoundary.boolNat, hr] <;> omega

/-- Choose the local directed-triangle orientation that cancels the prescribed
cycle boundary at the successor endpoint. -/
noncomputable def localIsBase {n : ℕ}
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (key : Fin n → Fin 3) (base : Bool) (i : Fin n) : Bool :=
  decide (CycleBoundary.alternatingBoundary
    (GoodChords.selectedVertices triangleCoord key) base
    (GoodChords.selectedEndpoint triangleCoord key (i, 0)) = 1)

noncomputable def localRestriction {n : ℕ}
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (key : Fin n → Fin 3) (base : Bool) (i : Fin n) : Finset (Fin 3) :=
  OrientedRestriction.orientedRestriction (key i)
    (localIsBase triangleCoord key base i)

/-- If the key is good, each constructed local restriction has boundary the
negative of the prescribed alternating cycle boundary at all three vertices. -/
theorem localRestriction_boundary {n : ℕ}
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (key : Fin n → Fin 3) (base : Bool)
    (hall : ChordCrossing.AllSelectedCrossingDegreesEven
      (GoodChords.endpointCyclicOrder triangleCoord key))
    (i : Fin n) (j : Fin 3) :
    triangleBoundary (localRestriction triangleCoord key base i) j =
      -CycleBoundary.alternatingBoundary
        (GoodChords.selectedVertices triangleCoord key) base
        (GoodChords.triangleVertices triangleCoord i j) := by
  classical
  let ord := GoodChords.endpointCyclicOrder triangleCoord key
  let p : ChordCrossing.Endpoint (Fin n) := (i, 0)
  let q : ChordCrossing.Endpoint (Fin n) := (i, 1)
  have hcompat : ChordCrossing.CompatibleAlternatingBase ord base :=
    (ChordCrossing.all_even_iff_compatibleAlternatingBase ord base).mp hall
  have hpq := hcompat i
  have hp := alternatingBoundary_selectedEndpoint triangleCoord key base p
  have hq := alternatingBoundary_selectedEndpoint triangleCoord key base q
  have hvp : GoodChords.selectedEndpoint triangleCoord key p =
      GoodChords.triangleVertices triangleCoord i (triSucc (key i)) := by
    apply triangleCoord.injective
    simp only [p, GoodChords.triangleCoord_selectedEndpoint,
      GoodChords.triangleVertices, Equiv.apply_symm_apply, Prod.mk.injEq,
      true_and, Fin.isValue]
    rfl
  have hvq : GoodChords.selectedEndpoint triangleCoord key q =
      GoodChords.triangleVertices triangleCoord i (triPred (key i)) := by
    apply triangleCoord.injective
    simp only [q, GoodChords.triangleCoord_selectedEndpoint,
      GoodChords.triangleVertices, Equiv.apply_symm_apply, Prod.mk.injEq,
      true_and, Fin.isValue]
    rfl
  rw [hvp] at hp
  rw [hvq] at hq
  rcases SurvivorChords.fin3_eq_self_or_succ_or_pred (key i) j with h | h | h
  · subst j
    have hnot : GoodChords.triangleVertices triangleCoord i (key i) ∉
        GoodChords.selectedVertices triangleCoord key := by
      rw [mem_selectedVertices_iff_coord_ne_key]
      simp
    simp [localRestriction, CycleBoundary.alternatingBoundary, hnot]
  · subst j
    rw [localRestriction,
      OrientedRestriction.triangleBoundary_orientedRestriction_succ]
    rw [hp]
    unfold localIsBase
    cases hs : ChordCrossing.alternatingSign ord base p <;>
      simp_all [ord, p]
  · subst j
    rw [localRestriction,
      OrientedRestriction.triangleBoundary_orientedRestriction_pred]
    rw [hq]
    unfold localIsBase
    cases hs : ChordCrossing.alternatingSign ord base p <;>
      cases ht : ChordCrossing.alternatingSign ord base q <;>
      simp_all [ord, p, q]

/-- The coefficient layer and the prefix-parity layer use the same canonical
predecessor. -/
theorem canonicalCyclePred_eq_finCyclePred {n : ℕ} (hn : 0 < n) :
    canonicalCyclePred n =
      CycleBoundary.finCyclePred (by omega : 0 < 3 * n) := by
  ext v
  let : NeZero (3 * n) := ⟨by omega⟩
  simp [canonicalCyclePred, CycleBoundary.finCyclePred]

/-- Assemble a global occurrence selection from its prefix-parity cycle part
and the uniquely compatible local triangle orientations. -/
noncomputable def survivorFor {n : ℕ}
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (key : Fin n → Fin 3) (base : Bool) :
    Finset (CanonicalOccurrence n) := by
  classical
  exact Finset.univ.filter fun a ↦ match a with
      | .inl v => v ∈ CycleBoundary.selection
          (GoodChords.selectedVertices triangleCoord key) base
      | .inr ij => ij.2 ∈ localRestriction triangleCoord key base ij.1

@[simp] theorem mem_survivorFor_cycle {n : ℕ}
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (key : Fin n → Fin 3) (base : Bool) (v : Fin (3 * n)) :
    Sum.inl v ∈ survivorFor triangleCoord key base ↔
      v ∈ CycleBoundary.selection
        (GoodChords.selectedVertices triangleCoord key) base := by
  classical
  simp [survivorFor]

@[simp] theorem mem_survivorFor_triangle {n : ℕ}
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (key : Fin n → Fin 3) (base : Bool) (i : Fin n) (j : Fin 3) :
    Sum.inr (i, j) ∈ survivorFor triangleCoord key base ↔
      j ∈ localRestriction triangleCoord key base i := by
  classical
  simp [survivorFor]

@[simp] theorem cycleRestriction_survivorFor {n : ℕ}
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (key : Fin n → Fin 3) (base : Bool) :
    cycleRestriction (survivorFor triangleCoord key base) =
      CycleBoundary.selection
        (GoodChords.selectedVertices triangleCoord key) base := by
  classical
  ext v
  simp

@[simp] theorem canonicalCycleRestriction_survivorFor {n : ℕ}
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (key : Fin n → Fin 3) (base : Bool) :
    canonicalCycleRestriction n (survivorFor triangleCoord key base) =
      CycleBoundary.selection
        (GoodChords.selectedVertices triangleCoord key) base := by
  classical
  ext v
  simp

@[simp] theorem triangleRestriction_survivorFor {n : ℕ}
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (key : Fin n → Fin 3) (base : Bool) (i : Fin n) :
    (canonicalDirectedTriangle n triangleCoord i).restriction
        (survivorFor triangleCoord key base) =
      localRestriction triangleCoord key base i := by
  classical
  ext j
  simp [DirectedTriangle.mem_restriction, canonicalDirectedTriangle]

/-- The assembled occurrence set is balanced whenever the underlying chord
key has all selected crossing degrees even. -/
theorem survivorFor_balanced {n : ℕ} (hn : 0 < n)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (key : Fin n → Fin 3) (base : Bool)
    (hall : ChordCrossing.AllSelectedCrossingDegreesEven
      (GoodChords.endpointCyclicOrder triangleCoord key)) :
    (canonicalIndexedArcs n triangleCoord).Balanced
      (survivorFor triangleCoord key base) := by
  apply canonical_balanced_of_boundary n triangleCoord
  intro v
  let i := (triangleCoord v).1
  let j := (triangleCoord v).2
  have hv : v = GoodChords.triangleVertices triangleCoord i j := by
    apply triangleCoord.injective
    simp [i, j, GoodChords.triangleVertices]
  rw [canonicalCyclePred_eq_finCyclePred hn,
    canonicalCycleRestriction_survivorFor,
    CycleBoundary.cycleBoundary_selection
      (by omega : 0 < 3 * n)
      (GoodChords.selectedVertices triangleCoord key) base
      (by rw [GoodChords.card_selectedVertices]; exact even_two_mul _),
    triangleRestriction_survivorFor]
  change CycleBoundary.alternatingBoundary
      (GoodChords.selectedVertices triangleCoord key) base v +
    triangleBoundary (localRestriction triangleCoord key base i) j = 0
  rw [hv, localRestriction_boundary triangleCoord key base hall i j]
  ring

/-- Every good chord key and either base bit produce a canonical survivor with
that exact chord key. -/
theorem survivorFor_mem_and_key {n : ℕ} (hn : 0 < n)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    {key : Fin n → Fin 3}
    (hkey : key ∈ canonicalGoodChordKeys n triangleCoord) (base : Bool) :
    survivorFor triangleCoord key base ∈ canonicalSurvivors n triangleCoord ∧
      canonicalChordKey n triangleCoord (survivorFor triangleCoord key base) = key := by
  classical
  have hall : ChordCrossing.AllSelectedCrossingDegreesEven
      (GoodChords.endpointCyclicOrder triangleCoord key) := by
    rw [canonicalGoodChordKeys_eq_goodSelections] at hkey
    exact (GoodChords.mem_goodSelections_iff_allSelectedCrossingDegreesEven
      triangleCoord key).mp hkey
  have hbal := survivorFor_balanced hn triangleCoord key base hall
  have hdeg : canonicalDegenerateIndices n triangleCoord
      (survivorFor triangleCoord key base) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i
    rw [mem_canonicalDegenerateIndices, triangleRestriction_survivorFor]
    push Not
    exact ⟨Finset.nonempty_iff_ne_empty.mpr
        (OrientedRestriction.orientedRestriction_ne_empty _ _),
      OrientedRestriction.orientedRestriction_ne_univ _ _⟩
  constructor
  · exact (mem_canonicalSurvivors n triangleCoord _).2 ⟨hbal, hdeg⟩
  · funext i
    change SurvivorChords.unorientedChordKey
      ((canonicalDirectedTriangle n triangleCoord i).restriction
        (survivorFor triangleCoord key base)) = key i
    rw [triangleRestriction_survivorFor]
    exact OrientedRestriction.unorientedChordKey_orientedRestriction _ _

/-- Every survivor in the fibre of a good key is one of the two explicitly
constructed base orientations. -/
theorem survivor_eq_survivorFor {n : ℕ} (hn : 0 < n)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    {key : Fin n → Fin 3}
    (hgood : key ∈ canonicalGoodChordKeys n triangleCoord)
    {S : Finset (CanonicalOccurrence n)}
    (hS : S ∈ canonicalSurvivors n triangleCoord)
    (hkey : canonicalChordKey n triangleCoord S = key) :
    ∃ base : Bool, S = survivorFor triangleCoord key base := by
  classical
  have hall : ChordCrossing.AllSelectedCrossingDegreesEven
      (GoodChords.endpointCyclicOrder triangleCoord key) := by
    have hg := hgood
    rw [canonicalGoodChordKeys_eq_goodSelections] at hg
    exact (GoodChords.mem_goodSelections_iff_allSelectedCrossingDegreesEven
      triangleCoord key).mp hg
  obtain ⟨base, hcycle0⟩ :=
    survivor_cycleRestriction_eq_selection hn triangleCoord hS
  have hcycle : cycleRestriction S = CycleBoundary.selection
      (GoodChords.selectedVertices triangleCoord key) base := by
    simpa [hkey] using hcycle0
  have hbal := (mem_canonicalSurvivors n triangleCoord S).mp hS |>.1
  have hnondeg : ∀ i : Fin n,
      (canonicalDirectedTriangle n triangleCoord i).restriction S ≠ ∅ ∧
        (canonicalDirectedTriangle n triangleCoord i).restriction S ≠ Finset.univ := by
    intro i
    have hdeg := (mem_canonicalSurvivors n triangleCoord S).mp hS |>.2
    have hi : i ∉ canonicalDegenerateIndices n triangleCoord S := by
      rw [hdeg]
      simp
    rw [mem_canonicalDegenerateIndices] at hi
    push Not at hi
    exact ⟨hi.1.ne_empty, hi.2⟩
  have hrestr : ∀ i : Fin n,
      (canonicalDirectedTriangle n triangleCoord i).restriction S =
        localRestriction triangleCoord key base i := by
    intro i
    let R := (canonicalDirectedTriangle n triangleCoord i).restriction S
    have hRkey : SurvivorChords.unorientedChordKey R = key i := by
      change canonicalChordKey n triangleCoord S i = key i
      exact congrFun hkey i
    have hb := cycleBoundary_add_triangleBoundary_eq_zero hn triangleCoord hbal
      i (triSucc (key i))
    have hv : canonicalTriangleVertices n triangleCoord i (triSucc (key i)) =
        GoodChords.triangleVertices triangleCoord i (triSucc (key i)) := rfl
    rw [hv, hcycle,
      CycleBoundary.cycleBoundary_selection
        (by omega : 0 < 3 * n)
        (GoodChords.selectedVertices triangleCoord key) base
        (by rw [GoodChords.card_selectedVertices]; exact even_two_mul _)] at hb
    have hlocal := localRestriction_boundary triangleCoord key base hall
      i (triSucc (key i))
    rw [localRestriction,
      OrientedRestriction.triangleBoundary_orientedRestriction_succ] at hlocal
    apply OrientedRestriction.eq_orientedRestriction_of_key_of_boundary_succ
      R (key i) (localIsBase triangleCoord key base i)
      (hnondeg i).1 (hnondeg i).2 hRkey
    linarith
  refine ⟨base, ?_⟩
  ext a
  cases a with
  | inl v =>
      rw [← mem_cycleRestriction, hcycle]
      simp
  | inr ij =>
      rcases ij with ⟨i, j⟩
      change (canonicalDirectedTriangle n triangleCoord i).arc j ∈ S ↔ _
      rw [← (canonicalDirectedTriangle n triangleCoord i).mem_restriction,
        hrestr i]
      simp

/-- The two explicitly constructed global orientations are distinct when the
canonical cycle is nonempty. -/
theorem survivorFor_false_ne_true {n : ℕ} (hn : 0 < n)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (key : Fin n → Fin 3) :
    survivorFor triangleCoord key false ≠ survivorFor triangleCoord key true := by
  classical
  intro h
  let used := GoodChords.selectedVertices triangleCoord key
  have hc := congrArg cycleRestriction h
  have hsel : CycleBoundary.selection used false =
      CycleBoundary.selection used true := by
    simpa [used] using hc
  have hcomp := CycleBoundary.selection_not_base used false
  simp only [Bool.not_false] at hcomp
  rw [hcomp] at hsel
  let v : Fin (3 * n) := ⟨0, by omega⟩
  have hm := congrArg (fun C : Finset (Fin (3 * n)) ↦ v ∈ C) hsel
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hm
  tauto

/-- Every good chord key has exactly its two global alternating survivor
orientations. -/
theorem canonicalChordKey_fibre_card_eq_two {n : ℕ} (hn : 0 < n)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3)
    (key : Fin n → Fin 3)
    (hgood : key ∈ canonicalGoodChordKeys n triangleCoord) :
    ((canonicalSurvivors n triangleCoord).filter fun S ↦
      canonicalChordKey n triangleCoord S = key).card = 2 := by
  classical
  have hfiber :
      (canonicalSurvivors n triangleCoord).filter (fun S ↦
          canonicalChordKey n triangleCoord S = key) =
        {survivorFor triangleCoord key false,
          survivorFor triangleCoord key true} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hS, hkey⟩
      obtain ⟨base, hbase⟩ :=
        survivor_eq_survivorFor hn triangleCoord hgood hS hkey
      cases base
      · exact Or.inl hbase
      · exact Or.inr hbase
    · rintro (rfl | rfl)
      · exact survivorFor_mem_and_key hn triangleCoord hgood false
      · exact survivorFor_mem_and_key hn triangleCoord hgood true
  rw [hfiber, Finset.card_pair (survivorFor_false_ne_true hn triangleCoord key)]

/-- The concrete canonical central coefficient is nonzero for every positive
number of triangles. -/
theorem canonicalCoeff_ne_zero_pos {n : ℕ} (hn : 0 < n)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3) :
    MvPolynomial.coeff (canonicalIndexedArcs n triangleCoord).centralExponent
      (canonicalIndexedArcs n triangleCoord).polynomial ≠ 0 := by
  apply canonicalCoeff_ne_zero_of_goodChord_fibres hn triangleCoord
  · intro S hS
    exact canonicalChordKey_mem_good hn triangleCoord hS
  · intro key hkey
    exact canonicalChordKey_fibre_card_eq_two hn triangleCoord key hkey

/-- Final all-`n` canonical coefficient theorem, including the empty base
case. -/
theorem canonicalCoeff_ne_zero (n : ℕ)
    (triangleCoord : Fin (3 * n) ≃ Fin n × Fin 3) :
    MvPolynomial.coeff (canonicalIndexedArcs n triangleCoord).centralExponent
      (canonicalIndexedArcs n triangleCoord).polynomial ≠ 0 := by
  by_cases hn : n = 0
  · subst n
    exact canonicalCoeff_ne_zero_zero triangleCoord
  · exact canonicalCoeff_ne_zero_pos (Nat.pos_of_ne_zero hn) triangleCoord

end SurvivorFibres

/-! ### Upstream module `ErdosProblems/Erdos842.lean` -/

/-!
# Erdős Problem 842

Fleischner and Stiebitz proved that a graph obtained from `n` vertex-disjoint triangles by
adding all edges of an edge-disjoint Hamiltonian cycle is three-colorable.  The formal proof uses
Petrov's parity reconstruction of their Alon--Tarsi argument: a distinguished coefficient of the
indexed graph polynomial is congruent to two modulo four and is therefore nonzero.  The
Combinatorial Nullstellensatz then supplies a proper coloring with the three values `0`, `1`, and
`2`.
-/

/-- **Erdős Problem 842 (Fleischner--Stiebitz).**

If `G` is the exact union of `n` vertex-disjoint triangles and an edge-disjoint Hamiltonian cycle
on their `3n` vertices, then the chromatic number of `G` is at most three.
-/
theorem erdos_842 {V : Type*} (G : SimpleGraph V) {n : ℕ}
    (hG : IsCyclePlusTriangles G n) :
    G.chromaticNumber ≤ 3 := by
  apply hG.chromaticNumber_le_of_canonical_centralCoeff_ne_zero
  intro triangleCoord _hdisjoint
  exact SurvivorFibres.canonicalCoeff_ne_zero n triangleCoord

#print axioms erdos_842
-- 'Erdos842.erdos_842' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos842
