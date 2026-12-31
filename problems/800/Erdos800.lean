import Mathlib

namespace Erdos800

/-
# Erdős Problem 800

If $G$ is a graph on $n$ vertices which has no two adjacent vertices of degree $\geq 3$ then
\[R(G)\ll n,\]
where the implied constant is absolute.

This is **true**, as Alon proved. `erdos_800` gives an absolute constant $C$ such that $R(G) \leq
Cn$ for every such graph $G$ on $n$ vertices, where $R(G)$ is the diagonal two-colour Ramsey number.

Formalised by Tyler Wildberger and Anugya Sood in `TWildberger/jsp-000657-erdos800`
(`Erdos800/Embedding.lean`); the 4 modules forming its import closure are flattened here in
dependency order, with the `module` and `public` keywords removed. No mathematical content is
changed.

Declarations that `erdos_800` does not depend on have been removed.
-/
/-! ### Upstream module `Erdos800/Basic.lean` -/

/-!
# Basic Ramsey Definitions, Equivalence Lemmas, and Partial Graph Copies

Core definitions (`IsEdgeColouring`, `graphRamsey`, `diagonalGraphRamsey`, `multicolourRamsey`)
adapted standalone over stock Mathlib from
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/EdgeColouring.lean` and
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean` (commit
`eba4bb653e77d345ced35adab1a25d20ca460701`), equivalence of `diagonalGraphRamsey G` and
`multicolourRamsey G 2`, the `n = 0` empty-graph base case, and a non-dependent `PartialCopy`
extension API used throughout the 3-stage embedding proof.
-/

/-- The two-colour Ramsey number `graphRamsey G H` is the minimum `n : ℕ` such that every
2-colouring `(C, Cᶜ)` of the complete graph on `Fin n` contains a copy of `G` in `C` or a copy of
`H` in `Cᶜ`. -/
noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

/-- The diagonal two-colour graph Ramsey number `R(G) = R(G, G)`. -/
noncomputable def diagonalGraphRamsey {α : Type*} [Fintype α] (G : SimpleGraph α) : ℕ :=
  graphRamsey G G

/-- Upper-bound criterion for `diagonalGraphRamsey G`. -/
lemma diagonalGraphRamsey_le_of_forall {V : Type*} [Fintype V]
    (G : SimpleGraph V) (N : ℕ)
    (hN : ∀ C : SimpleGraph (Fin N), G.IsContained C ∨ G.IsContained Cᶜ) :
    diagonalGraphRamsey G ≤ N :=
  Nat.sInf_le hN

/-- When `V` has `0` vertices, `diagonalGraphRamsey G = 0`. -/
lemma diagonalGraphRamsey_eq_zero_of_card_eq_zero {V : Type*} [Fintype V]
    (G : SimpleGraph V) (h0 : Fintype.card V = 0) :
    diagonalGraphRamsey G = 0 := by
  have : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
  apply Nat.eq_zero_of_le_zero
  apply diagonalGraphRamsey_le_of_forall G 0
  intro C
  exact Or.inl SimpleGraph.IsContained.of_isEmpty

/-!
### Non-Dependent Partial Copies (`PartialCopy`)
-/

/-- A partial copy of `G` in `Γ` defined on `dom : Finset V`, represented by a total map
`toFun : V → W` that is injective and adjacency-preserving on `dom`. -/
structure PartialCopy {V W : Type*} [DecidableEq V]
    (G : SimpleGraph V) (Γ : SimpleGraph W) (dom : Finset V) where
  toFun : V → W
  injOn : Set.InjOn toFun (dom : Set V)
  adj_preserve : ∀ ⦃u v : V⦄, u ∈ dom → v ∈ dom → G.Adj u v → Γ.Adj (toFun u) (toFun v)

namespace PartialCopy

variable {V W : Type*} [DecidableEq V] {G : SimpleGraph V} {Γ : SimpleGraph W}

/-- The empty partial copy on `∅ : Finset V` given any default target vertex `w₀ : W`. -/
def empty (G : SimpleGraph V) (Γ : SimpleGraph W) (w₀ : W) : PartialCopy G Γ ∅ where
  toFun _ := w₀
  injOn := by simp [Set.InjOn]
  adj_preserve := by simp

/-- Reindex the domain along a `Finset` equality `dom = dom'` while keeping `toFun` definitionally
unchanged. -/
def castDom {dom dom' : Finset V} (heq : dom = dom') (p : PartialCopy G Γ dom) :
    PartialCopy G Γ dom' where
  toFun := p.toFun
  injOn := heq ▸ p.injOn
  adj_preserve := heq ▸ p.adj_preserve

@[simp]
lemma castDom_toFun {dom dom' : Finset V} (heq : dom = dom') (p : PartialCopy G Γ dom) :
    (p.castDom heq).toFun = p.toFun :=
  rfl

/-- Extend `p : PartialCopy G Γ dom` by mapping a fresh vertex `u ∉ dom` to `y : W`, provided `y`
is distinct from `p.toFun v` for all `v ∈ dom` and adjacent in `Γ` to `p.toFun v` for every
`v ∈ dom` with `G.Adj u v`. -/
def insertVertex [DecidableEq W] {dom : Finset V} (p : PartialCopy G Γ dom)
    {u : V} (hu : u ∉ dom) (y : W)
    (hfresh : ∀ v ∈ dom, y ≠ p.toFun v)
    (hadj : ∀ v ∈ dom, G.Adj u v → Γ.Adj y (p.toFun v)) :
    PartialCopy G Γ (insert u dom) where
  toFun := Function.update p.toFun u y
  injOn := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exfalso
      rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hb hu)] at hab
      exact hfresh b hb hab
    · exfalso
      rw [Function.update_of_ne (ne_of_mem_of_not_mem ha hu), Function.update_self] at hab
      exact hfresh a ha hab.symm
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem ha hu),
          Function.update_of_ne (ne_of_mem_of_not_mem hb hu)] at hab
      exact p.injOn ha hb hab
  adj_preserve := by
    intro a b ha hb hedge
    simp only [Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact (G.ne_of_adj hedge rfl).elim
    · rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hb hu)]
      exact hadj b hb hedge
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem ha hu), Function.update_self]
      exact (hadj a ha hedge.symm).symm
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem ha hu),
          Function.update_of_ne (ne_of_mem_of_not_mem hb hu)]
      exact p.adj_preserve ha hb hedge

@[simp]
lemma insertVertex_apply_self [DecidableEq W] {dom : Finset V} (p : PartialCopy G Γ dom)
    {u : V} (hu : u ∉ dom) (y : W)
    (hfresh : ∀ v ∈ dom, y ≠ p.toFun v)
    (hadj : ∀ v ∈ dom, G.Adj u v → Γ.Adj y (p.toFun v)) :
    (p.insertVertex hu y hfresh hadj).toFun u = y := by
  simp [insertVertex]

lemma insertVertex_apply_of_mem [DecidableEq W] {dom : Finset V} (p : PartialCopy G Γ dom)
    {u : V} (hu : u ∉ dom) (y : W)
    (hfresh : ∀ v ∈ dom, y ≠ p.toFun v)
    (hadj : ∀ v ∈ dom, G.Adj u v → Γ.Adj y (p.toFun v))
    {v : V} (hv : v ∈ dom) :
    (p.insertVertex hu y hfresh hadj).toFun v = p.toFun v := by
  simp [insertVertex, Function.update_of_ne (ne_of_mem_of_not_mem hv hu)]

/-- Convert a full-domain `PartialCopy G Γ Finset.univ` into `G.IsContained Γ`. -/
lemma toIsContained [Fintype V] (p : PartialCopy G Γ Finset.univ) : G.IsContained Γ := by
  refine ⟨SimpleGraph.Hom.toCopy ⟨p.toFun, ?_⟩ ?_⟩
  · intro u v huv
    exact p.adj_preserve (Finset.mem_univ u) (Finset.mem_univ v) huv
  · intro u v huv
    exact p.injOn (Finset.mem_coe.mpr (Finset.mem_univ u))
      (Finset.mem_coe.mpr (Finset.mem_univ v)) huv

end PartialCopy

/-! ### Upstream module `Erdos800/Coloring.lean` -/

/-!
# Fixed-`H` 3-Colouring, Golden Embedding, Density Peeling, and Bridge-Degree Bounds

This module establishes four purely deterministic graph-theoretic ingredients for Erdős Problem #800:
1. **Component-Free Fixed-`H` 3-Colouring (`exists_three_coloring_erdos800`):** Every simple graph `G`
   with no two adjacent vertices of degree `≥ 3` admits a proper 3-colouring `c : V → Fin 3` such
   that every vertex of colour `1` or `2` (`c v ≠ 0`) has total degree `G.degree v ≤ 2` in `G`.
2. **Golden Embedding Lemma (`isContained_of_bounded_compl_deg`):** If `W ⊆ Fin N` has size
   `≥ 2 * k + n` and every `x ∈ W` has at most `k` non-neighbours inside `W` in `Γ`, then `G ⊑ Γ`.
3. **Sparse-Subset Corollary & Potential-Function Peeling (`twelve_mul_internalDegSum_gt_sq`,
   `exists_subset_min_internalDeg`):** If `¬ G.IsContained Γᶜ` and `W.card ≥ 6 * n` (`n ≥ 1`), then
   `12 * internalDegSum Γ W > W.card ^ 2`, and peeling low-internal-degree vertices produces
   `A₁ ⊆ W` with `12 * A₁.card > W.card` and `∀ x ∈ A₁, 24 * internalDeg Γ A₁ x > W.card`.
4. **Bridge-Graph Degree Sum (`sum_bridgeDeg_le_two_mul_card`):** On colour class `V₁ = {c = 0}`,
   the auxiliary 2-path bridge relation `bridgeAdj G c` has degree sum `≤ 2 * Fintype.card V`.
-/

/-!
### 1. Component-Free Fixed-`H` 3-Colouring
-/

private lemma exists_three_coloring_on_subset {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (m : ℕ) (S H : Finset V),
      (S \ H).card = m →
      H ⊆ S →
      (∀ u ∈ H, ∀ v ∈ H, ¬ G.Adj u v) →
      (∀ w ∈ S \ H, ((G.neighborFinset w) ∩ S).card ≤ 2) →
      ∃ c : V → Fin 3,
        (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v) ∧
        (∀ u ∈ H, c u = 0) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S H hm hHS hind hdeg
    rcases (S \ H).eq_empty_or_nonempty with hempty | hne
    · refine ⟨fun _ => 0, ?_, fun _ _ => rfl⟩
      intro u hu v hv huv
      have hSH : S ⊆ H := Finset.sdiff_eq_empty_iff_subset.mp hempty
      exact (hind u (hSH hu) v (hSH hv) huv).elim
    · by_cases hleaf : ∃ w ∈ S \ H, ((G.neighborFinset w) ∩ (S \ H)).card ≤ 1
      · obtain ⟨w, hwSH, hw1⟩ := hleaf
        have hwS : w ∈ S := (Finset.mem_sdiff.mp hwSH).1
        have hwH : w ∉ H := (Finset.mem_sdiff.mp hwSH).2
        let S' : Finset V := S.erase w
        have hS'diff : S' \ H = (S \ H).erase w := by
          ext x
          simp [S', Finset.mem_sdiff, Finset.mem_erase, and_assoc]
        have hm' : (S' \ H).card < m := by
          rw [hS'diff, Finset.card_erase_of_mem hwSH, hm]
          have hpos : 0 < (S \ H).card := Finset.Nonempty.card_pos hne
          omega
        have hHS' : H ⊆ S' := by
          intro u hu
          exact Finset.mem_erase.mpr ⟨fun h => hwH (h ▸ hu), hHS hu⟩
        have hdeg' : ∀ u ∈ S' \ H, ((G.neighborFinset u) ∩ S').card ≤ 2 := by
          intro u hu
          have huSH : u ∈ S \ H := by
            rw [hS'diff] at hu
            exact Finset.mem_of_mem_erase hu
          refine le_trans (Finset.card_le_card ?_) (hdeg u huSH)
          exact Finset.inter_subset_inter_left (Finset.erase_subset w S)
        obtain ⟨c, hc_prop, hc_H⟩ := ih (S' \ H).card hm' S' H rfl hHS' hind hdeg'
        let usedCols : Finset (Fin 3) := ((G.neighborFinset w) ∩ (S \ H)).image c
        have hused_le : usedCols.card ≤ 1 :=
          le_trans Finset.card_image_le hw1
        let availCols : Finset (Fin 3) := ({1, 2} : Finset (Fin 3)) \ usedCols
        have havail_pos : 0 < availCols.card := by
          dsimp [availCols]
          have h12 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
          have hsub := Finset.card_sdiff_add_card_inter ({1, 2} : Finset (Fin 3)) usedCols
          have hinter : (({1, 2} : Finset (Fin 3)) ∩ usedCols).card ≤ usedCols.card :=
            Finset.card_le_card Finset.inter_subset_right
          omega
        obtain ⟨col, hcol⟩ := Finset.card_pos.mp havail_pos
        have hcol_in : col ∈ ({1, 2} : Finset (Fin 3)) := (Finset.mem_sdiff.mp hcol).1
        have hcol_not_used : col ∉ usedCols := (Finset.mem_sdiff.mp hcol).2
        have hcol_ne_zero : col ≠ 0 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hcol_in
          rcases hcol_in with rfl | rfl <;> decide
        refine ⟨Function.update c w col, ?_, ?_⟩
        · intro u hu v hv huv
          by_cases huw : u = w
          · subst huw
            have hvw : v ≠ u := fun h => G.ne_of_adj huv h.symm
            rw [Function.update_self, Function.update_of_ne hvw]
            by_cases hvH : v ∈ H
            · rw [hc_H v hvH]
              exact hcol_ne_zero
            · intro hceq
              apply hcol_not_used
              refine Finset.mem_image.mpr ⟨v, ?_, hceq.symm⟩
              exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u v).mpr huv,
                Finset.mem_sdiff.mpr ⟨hv, hvH⟩⟩
          · by_cases hvw : v = w
            · subst hvw
              rw [Function.update_of_ne huw, Function.update_self]
              by_cases huH : u ∈ H
              · rw [hc_H u huH]
                exact hcol_ne_zero.symm
              · intro hceq
                apply hcol_not_used
                refine Finset.mem_image.mpr ⟨u, ?_, hceq⟩
                exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G v u).mpr huv.symm,
                  Finset.mem_sdiff.mpr ⟨hu, huH⟩⟩
            · rw [Function.update_of_ne huw, Function.update_of_ne hvw]
              exact hc_prop u (Finset.mem_erase.mpr ⟨huw, hu⟩)
                v (Finset.mem_erase.mpr ⟨hvw, hv⟩) huv
        · intro u hu
          have huw : u ≠ w := fun h => hwH (h ▸ hu)
          rw [Function.update_of_ne huw]
          exact hc_H u hu
      · push Not at hleaf
        obtain ⟨w₀, hw₀SH⟩ := hne
        have hw₀S : w₀ ∈ S := (Finset.mem_sdiff.mp hw₀SH).1
        have hw₀H : w₀ ∉ H := (Finset.mem_sdiff.mp hw₀SH).2
        have h_ge2 : 2 ≤ ((G.neighborFinset w₀) ∩ (S \ H)).card := hleaf w₀ hw₀SH
        have h_le2 : ((G.neighborFinset w₀) ∩ S).card ≤ 2 := hdeg w₀ hw₀SH
        have h_sub : (G.neighborFinset w₀) ∩ (S \ H) ⊆ (G.neighborFinset w₀) ∩ S :=
          Finset.inter_subset_inter_left Finset.sdiff_subset
        have h_eq : (G.neighborFinset w₀) ∩ (S \ H) = (G.neighborFinset w₀) ∩ S :=
          Finset.eq_of_subset_of_card_le h_sub (le_trans h_le2 h_ge2)
        have h_no_H : ∀ u ∈ H, ¬ G.Adj w₀ u := by
          intro u hu hadj
          have hmemS : u ∈ (G.neighborFinset w₀) ∩ S :=
            Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G w₀ u).mpr hadj, hHS hu⟩
          rw [← h_eq] at hmemS
          exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hmemS).2).2 hu
        let H' : Finset V := insert w₀ H
        have hH'diff : S \ H' = (S \ H).erase w₀ := by
          ext x
          simp [H', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, and_left_comm]
        have hm' : (S \ H').card < m := by
          rw [hH'diff, Finset.card_erase_of_mem hw₀SH, hm]
          have hpos : 0 < (S \ H).card := Finset.Nonempty.card_pos ⟨w₀, hw₀SH⟩
          omega
        have hH'S : H' ⊆ S := Finset.insert_subset_iff.mpr ⟨hw₀S, hHS⟩
        have hind' : ∀ u ∈ H', ∀ v ∈ H', ¬ G.Adj u v := by
          intro u hu v hv
          simp only [H', Finset.mem_insert] at hu hv
          rcases hu with rfl | hu <;> rcases hv with rfl | hv
          · exact fun h => G.ne_of_adj h rfl
          · exact h_no_H v hv
          · exact fun h => h_no_H u hu h.symm
          · exact hind u hu v hv
        have hdeg' : ∀ w ∈ S \ H', ((G.neighborFinset w) ∩ S).card ≤ 2 := by
          intro w hw
          apply hdeg w
          rw [hH'diff] at hw
          exact Finset.mem_of_mem_erase hw
        obtain ⟨c, hc_prop, hc_H'⟩ := ih (S \ H').card hm' S H' rfl hH'S hind' hdeg'
        exact ⟨c, hc_prop, fun u hu => hc_H' u (Finset.mem_insert_of_mem hu)⟩

/-- **Component-Free 3-Colouring Lemma for Erdős #800 Graphs:**
Every finite simple graph `G` with no two adjacent vertices of degree `≥ 3` admits a proper
3-colouring `c : V → Fin 3` such that every vertex `w` with `c w ≠ 0` satisfies `G.degree w ≤ 2`. -/
theorem exists_three_coloring_erdos800 {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hno3 : ∀ u v, G.Adj u v → ¬(3 ≤ G.degree u ∧ 3 ≤ G.degree v)) :
    ∃ c : V → Fin 3,
      (∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v) ∧
      (∀ w : V, c w ≠ 0 → G.degree w ≤ 2) := by
  let H₀ : Finset V := Finset.univ.filter (fun v => 3 ≤ G.degree v)
  have hind : ∀ u ∈ H₀, ∀ v ∈ H₀, ¬ G.Adj u v := by
    intro u hu v hv hadj
    exact hno3 u v hadj ⟨(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2⟩
  have hdeg : ∀ w ∈ Finset.univ \ H₀, ((G.neighborFinset w) ∩ Finset.univ).card ≤ 2 := by
    intro w hw
    have hwnot : w ∉ H₀ := (Finset.mem_sdiff.mp hw).2
    simp only [H₀, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hwnot
    rw [Finset.inter_univ, SimpleGraph.card_neighborFinset_eq_degree]
    omega
  obtain ⟨c, hc_prop, hc_H₀⟩ :=
    exists_three_coloring_on_subset G (Finset.univ \ H₀).card Finset.univ H₀ rfl
      (Finset.subset_univ H₀) hind hdeg
  refine ⟨c, ?_, ?_⟩
  · intro u v huv
    exact hc_prop u (Finset.mem_univ u) v (Finset.mem_univ v) huv
  · intro w hcw
    by_contra hgt
    push Not at hgt
    have hwH₀ : w ∈ H₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩
    exact hcw (hc_H₀ w hwH₀)

/-!
### 2. Greedy Independent-Class Extension & Golden Embedding Lemma
-/

/-- Extend a `PartialCopy G Γ dom` mapping `dom` into `W` across an independent set `I` disjoint
from `dom`, provided each `u ∈ I` has at most `2` neighbours in `dom` and every `x ∈ W` has at most
`k` non-neighbours inside `W` in `Γ` (where `2 * k + (dom ∪ I).card ≤ W.card`). -/
lemma extend_independent_into_pool {V Wα : Type*} [DecidableEq V] [Fintype V] [DecidableEq Wα]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (Γ : SimpleGraph Wα) [DecidableRel Γ.Adj]
    (W : Finset Wα) (k : ℕ)
    (hcompl : ∀ x ∈ W, (W.filter (fun y => Γᶜ.Adj x y)).card ≤ k)
    {dom I : Finset V}
    (hdisj : Disjoint dom I)
    (hind : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)
    (hdeg2 : ∀ u ∈ I, ((G.neighborFinset u) ∩ dom).card ≤ 2)
    (hcap : 2 * k + (dom ∪ I).card ≤ W.card)
    (p : PartialCopy G Γ dom)
    (hpW : ∀ v ∈ dom, p.toFun v ∈ W) :
    ∃ p' : PartialCopy G Γ (dom ∪ I),
      (∀ v ∈ dom ∪ I, p'.toFun v ∈ W) ∧
      (∀ v ∈ dom, p'.toFun v = p.toFun v) := by
  have hstep :
      ∀ (J : Finset V), J ⊆ I →
        ∃ p' : PartialCopy G Γ (dom ∪ J),
          (∀ v ∈ dom ∪ J, p'.toFun v ∈ W) ∧
          (∀ v ∈ dom, p'.toFun v = p.toFun v) := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨p.castDom (by simp), ?_, fun _ _ => rfl⟩
      intro v hv
      simp only [Finset.union_empty] at hv
      exact hpW v hv
    | @insert u J huJ ih =>
      intro hJI
      have huI : u ∈ I := hJI (Finset.mem_insert_self u J)
      have hJsub : J ⊆ I := le_trans (Finset.subset_insert u J) hJI
      obtain ⟨pJ, hpJW, hpJdom⟩ := ih hJsub
      have hudom : u ∉ dom := Finset.disjoint_right.mp hdisj huI
      have hudomJ : u ∉ dom ∪ J := by
        simp [Finset.mem_union, hudom, huJ]
      let nbrs : Finset V := (G.neighborFinset u) ∩ dom
      have hnbrs_eq : (G.neighborFinset u) ∩ (dom ∪ J) = nbrs := by
        ext v
        simp only [nbrs, Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨huv, hvdom | hvJ⟩
          · exact ⟨huv, hvdom⟩
          · have hadj : G.Adj u v := (SimpleGraph.mem_neighborFinset G u v).mp huv
            exact (hind u huI v (hJsub hvJ) hadj).elim
        · rintro ⟨huv, hvdom⟩
          exact ⟨huv, Or.inl hvdom⟩
      have hnbrs_le2 : nbrs.card ≤ 2 := hdeg2 u huI
      let used : Finset Wα := (dom ∪ J).image pJ.toFun
      let badOf : V → Finset Wα := fun v => W.filter (fun y => Γᶜ.Adj (pJ.toFun v) y)
      let forbidden : Finset Wα := used ∪ nbrs.biUnion badOf
      have hused_card : used.card ≤ (dom ∪ J).card := Finset.card_image_le
      have hbad_card : (nbrs.biUnion badOf).card ≤ 2 * k := by
        have h1 : (nbrs.biUnion badOf).card ≤ ∑ v ∈ nbrs, (badOf v).card := Finset.card_biUnion_le
        have h2 : ∑ v ∈ nbrs, (badOf v).card ≤ nbrs.card * k := by
          calc ∑ v ∈ nbrs, (badOf v).card
              ≤ ∑ _v ∈ nbrs, k := by
                refine Finset.sum_le_sum fun v hv => ?_
                have hvdomJ : v ∈ dom ∪ J := Finset.mem_union_left J (Finset.mem_inter.mp hv).2
                exact hcompl (pJ.toFun v) (hpJW v hvdomJ)
            _ = nbrs.card * k := by simp
        have h3 : nbrs.card * k ≤ 2 * k := Nat.mul_le_mul_right k hnbrs_le2
        exact le_trans h1 (le_trans h2 h3)
      have hdomJ_lt : (dom ∪ J).card < (dom ∪ I).card := by
        apply Finset.card_lt_card
        refine ⟨Finset.union_subset_union_right hJsub, ?_⟩
        intro hrev
        exact hudomJ (hrev (Finset.mem_union_right dom huI))
      have hforb_lt : forbidden.card < W.card := by
        have h1 : forbidden.card ≤ used.card + (nbrs.biUnion badOf).card := Finset.card_union_le _ _
        omega
      have havail_pos : 0 < (W \ forbidden).card := by
        have hsub := Finset.card_sdiff_add_card_inter W forbidden
        have hinter : (W ∩ forbidden).card ≤ forbidden.card :=
          Finset.card_le_card Finset.inter_subset_right
        omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp havail_pos
      have hyW : y ∈ W := (Finset.mem_sdiff.mp hy).1
      have hy_not_forb : y ∉ forbidden := (Finset.mem_sdiff.mp hy).2
      have hy_not_used : y ∉ used := fun h => hy_not_forb (Finset.mem_union_left _ h)
      have hy_not_bad : y ∉ nbrs.biUnion badOf := fun h => hy_not_forb (Finset.mem_union_right _ h)
      have hfresh : ∀ v ∈ dom ∪ J, y ≠ pJ.toFun v := by
        intro v hv heq
        apply hy_not_used
        exact Finset.mem_image.mpr ⟨v, hv, heq.symm⟩
      have hadj : ∀ v ∈ dom ∪ J, G.Adj u v → Γ.Adj y (pJ.toFun v) := by
        intro v hv huv
        have hvnbr : v ∈ nbrs := by
          rw [← hnbrs_eq]
          exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u v).mpr huv, hv⟩
        have hnot_badv : y ∉ badOf v := fun h =>
          hy_not_bad (Finset.mem_biUnion.mpr ⟨v, hvnbr, h⟩)
        simp only [badOf, Finset.mem_filter, hyW, true_and, SimpleGraph.compl_adj] at hnot_badv
        push Not at hnot_badv
        exact (hnot_badv (hfresh v hv).symm).symm
      let pIns := pJ.insertVertex hudomJ y hfresh hadj
      have hdom_eq : insert u (dom ∪ J) = dom ∪ insert u J := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_union]
        tauto
      refine ⟨pIns.castDom hdom_eq, ?_, ?_⟩
      · intro v hv
        rw [← hdom_eq] at hv
        simp only [PartialCopy.castDom_toFun]
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · simp [pIns, hyW]
        · rw [PartialCopy.insertVertex_apply_of_mem _ _ _ _ _ hv']
          exact hpJW v hv'
      · intro v hv
        simp only [PartialCopy.castDom_toFun]
        have hv' : v ∈ dom ∪ J := Finset.mem_union_left J hv
        rw [PartialCopy.insertVertex_apply_of_mem _ _ _ _ _ hv']
        exact hpJdom v hv
  exact hstep I (Finset.Subset.refl I)

/-- **Golden Embedding Lemma:**
Let `G` be an `n`-vertex simple graph with no two adjacent vertices of degree `≥ 3`. If a subset
`W ⊆ Wα` of vertices in `Γ : SimpleGraph Wα` satisfies `2 * k + n ≤ W.card` and every `x ∈ W` has
at most `k` `Γᶜ`-neighbours in `W`, then `G.IsContained Γ`. -/
theorem isContained_of_bounded_compl_deg {V Wα : Type*} [DecidableEq V] [Fintype V] [DecidableEq Wα]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hno3 : ∀ u v, G.Adj u v → ¬(3 ≤ G.degree u ∧ 3 ≤ G.degree v))
    (Γ : SimpleGraph Wα) [DecidableRel Γ.Adj]
    (W : Finset Wα) (k : ℕ)
    (hWcard : 2 * k + Fintype.card V ≤ W.card)
    (hcompl : ∀ x ∈ W, (W.filter (fun y => Γᶜ.Adj x y)).card ≤ k) :
    G.IsContained Γ := by
  by_cases hn0 : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
    exact SimpleGraph.IsContained.of_isEmpty
  · have hWpos : 0 < W.card := by omega
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hWpos
    obtain ⟨c, hc_prop, hc_deg2⟩ := exists_three_coloring_erdos800 G hno3
    let V₁ : Finset V := Finset.univ.filter (fun v => c v = 0)
    let V₂ : Finset V := Finset.univ.filter (fun v => c v = 1)
    let V₃ : Finset V := Finset.univ.filter (fun v => c v = 2)
    have hindc : ∀ col : Fin 3,
        ∀ u ∈ Finset.univ.filter (fun v => c v = col),
        ∀ v ∈ Finset.univ.filter (fun v => c v = col), ¬ G.Adj u v := by
      intro col u hu v hv hadj
      have hcu : c u = col := (Finset.mem_filter.mp hu).2
      have hcv : c v = col := (Finset.mem_filter.mp hv).2
      exact hc_prop hadj (hcu.trans hcv.symm)
    -- Stage A: embed V₁ from ∅
    have hcap₁ : 2 * k + (∅ ∪ V₁).card ≤ W.card := by
      have : (∅ ∪ V₁).card ≤ Fintype.card V := Finset.card_le_univ _
      omega
    obtain ⟨p₁, hp₁W, _⟩ := extend_independent_into_pool G Γ W k hcompl
      (Finset.disjoint_empty_left V₁) (hindc 0)
      (fun u _ => by simp) hcap₁ (PartialCopy.empty G Γ w₀) (by simp)
    let p₁' : PartialCopy G Γ V₁ := p₁.castDom (Finset.empty_union V₁)
    have hp₁'W : ∀ v ∈ V₁, p₁'.toFun v ∈ W := fun v hv =>
      hp₁W v (Finset.mem_union_right ∅ hv)
    -- Stage B: embed V₂ on top of V₁
    have hdisj₁₂ : Disjoint V₁ V₂ := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have h1 : c v = 0 := (Finset.mem_filter.mp hv1).2
      have h2 : c v = 1 := (Finset.mem_filter.mp hv2).2
      have : (0 : Fin 3) = 1 := h1.symm.trans h2
      revert this; decide
    have hdeg₂ : ∀ u ∈ V₂, ((G.neighborFinset u) ∩ V₁).card ≤ 2 := by
      intro u hu
      have hcu : c u ≠ 0 := by
        rw [(Finset.mem_filter.mp hu).2]
        decide
      calc ((G.neighborFinset u) ∩ V₁).card
          ≤ (G.neighborFinset u).card := Finset.card_le_card Finset.inter_subset_left
        _ = G.degree u := SimpleGraph.card_neighborFinset_eq_degree G u
        _ ≤ 2 := hc_deg2 u hcu
    have hcap₂ : 2 * k + (V₁ ∪ V₂).card ≤ W.card := by
      have : (V₁ ∪ V₂).card ≤ Fintype.card V := Finset.card_le_univ _
      omega
    obtain ⟨p₂, hp₂W, _⟩ := extend_independent_into_pool G Γ W k hcompl
      hdisj₁₂ (hindc 1) hdeg₂ hcap₂ p₁' hp₁'W
    -- Stage C: embed V₃ on top of V₁ ∪ V₂
    have hdisj₁₂₃ : Disjoint (V₁ ∪ V₂) V₃ := by
      rw [Finset.disjoint_left]
      intro v hv12 hv3
      have h3 : c v = 2 := (Finset.mem_filter.mp hv3).2
      rcases Finset.mem_union.mp hv12 with hv1 | hv2
      · have h1 : c v = 0 := (Finset.mem_filter.mp hv1).2
        have : (0 : Fin 3) = 2 := h1.symm.trans h3
        revert this; decide
      · have h2 : c v = 1 := (Finset.mem_filter.mp hv2).2
        have : (1 : Fin 3) = 2 := h2.symm.trans h3
        revert this; decide
    have hdeg₃ : ∀ u ∈ V₃, ((G.neighborFinset u) ∩ (V₁ ∪ V₂)).card ≤ 2 := by
      intro u hu
      have hcu : c u ≠ 0 := by
        rw [(Finset.mem_filter.mp hu).2]
        decide
      calc ((G.neighborFinset u) ∩ (V₁ ∪ V₂)).card
          ≤ (G.neighborFinset u).card := Finset.card_le_card Finset.inter_subset_left
        _ = G.degree u := SimpleGraph.card_neighborFinset_eq_degree G u
        _ ≤ 2 := hc_deg2 u hcu
    have huniv : (V₁ ∪ V₂) ∪ V₃ = Finset.univ := by
      ext v
      simp only [V₁, V₂, V₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      have hval : (c v).val < 3 := (c v).isLt
      have h0 : c v = 0 ↔ (c v).val = 0 := Fin.ext_iff
      have h1 : c v = 1 ↔ (c v).val = 1 := Fin.ext_iff
      have h2 : c v = 2 ↔ (c v).val = 2 := Fin.ext_iff
      rw [h0, h1, h2]
      omega
    have hcap₃ : 2 * k + ((V₁ ∪ V₂) ∪ V₃).card ≤ W.card := by
      rw [huniv, Finset.card_univ]
      exact hWcard
    obtain ⟨p₃, _, _⟩ := extend_independent_into_pool G Γ W k hcompl
      hdisj₁₂₃ (hindc 2) hdeg₃ hcap₃ p₂ hp₂W
    exact (p₃.castDom huniv).toIsContained

/-!
### 3. Internal Degree Sum, Sparse-Subset Corollary, and Potential-Function Peeling
-/

/-- Number of `Γ`-neighbours of `x` inside `S`. -/
def internalDeg {α : Type*} [DecidableEq α] (Γ : SimpleGraph α) [DecidableRel Γ.Adj]
    (S : Finset α) (x : α) : ℕ :=
  (S.filter (fun y => Γ.Adj x y)).card

/-- Sum of `Γ`-internal degrees over `x ∈ S` (`= 2 * |E(Γ[S])|`). -/
def internalDegSum {α : Type*} [DecidableEq α] (Γ : SimpleGraph α) [DecidableRel Γ.Adj]
    (S : Finset α) : ℕ :=
  ∑ x ∈ S, internalDeg Γ S x

lemma internalDeg_le_card {α : Type*} [DecidableEq α] (Γ : SimpleGraph α) [DecidableRel Γ.Adj]
    (S : Finset α) (x : α) : internalDeg Γ S x ≤ S.card :=
  Finset.card_filter_le S _

lemma internalDegSum_le_sq {α : Type*} [DecidableEq α] (Γ : SimpleGraph α) [DecidableRel Γ.Adj]
    (S : Finset α) : internalDegSum Γ S ≤ S.card ^ 2 := by
  calc internalDegSum Γ S
      ≤ ∑ _x ∈ S, S.card := Finset.sum_le_sum (fun x _ => internalDeg_le_card Γ S x)
    _ = S.card * S.card := by simp
    _ = S.card ^ 2 := (sq S.card).symm

/-- Deleting `x₀ ∈ S` reduces `internalDegSum Γ S` by `2 * internalDeg Γ S x₀`. -/
lemma internalDegSum_erase {α : Type*} [DecidableEq α] (Γ : SimpleGraph α) [DecidableRel Γ.Adj]
    (S : Finset α) {x₀ : α} (hx₀ : x₀ ∈ S) :
    internalDegSum Γ S = internalDegSum Γ (S.erase x₀) + 2 * internalDeg Γ S x₀ := by
  unfold internalDegSum
  rw [← Finset.add_sum_erase S _ hx₀]
  have hpoint : ∀ x ∈ S.erase x₀,
      internalDeg Γ S x = internalDeg Γ (S.erase x₀) x + (if Γ.Adj x₀ x then 1 else 0) := by
    intro x hx
    unfold internalDeg
    by_cases hadj : Γ.Adj x₀ x
    · simp only [hadj, ↓reduceIte]
      have hsplit : S.filter (fun y => Γ.Adj x y) =
          insert x₀ ((S.erase x₀).filter (fun y => Γ.Adj x y)) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨hyS, hxy⟩
          by_cases hy0 : y = x₀
          · exact Or.inl hy0
          · exact Or.inr ⟨⟨hy0, hyS⟩, hxy⟩
        · rintro (rfl | ⟨⟨_, hyS⟩, hxy⟩)
          · exact ⟨hx₀, hadj.symm⟩
          · exact ⟨hyS, hxy⟩
      rw [hsplit, Finset.card_insert_of_notMem]
      simp [Finset.mem_filter, Finset.mem_erase]
    · simp only [hadj, ↓reduceIte, add_zero]
      congr 1
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hyS, hxy⟩
        refine ⟨⟨?_, hyS⟩, hxy⟩
        rintro rfl
        exact hadj hxy.symm
      · rintro ⟨⟨_, hyS⟩, hxy⟩
        exact ⟨hyS, hxy⟩
  rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib]
  have hsum_ind : (∑ x ∈ S.erase x₀, if Γ.Adj x₀ x then 1 else 0) = internalDeg Γ S x₀ := by
    rw [← Finset.card_filter]
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, hyS⟩, hadj⟩
      exact ⟨hyS, hadj⟩
    · rintro ⟨hyS, hadj⟩
      refine ⟨⟨?_, hyS⟩, hadj⟩
      rintro rfl
      exact Γ.ne_of_adj hadj rfl
  rw [hsum_ind]
  omega

/-- **Sparse-Subset Corollary:**
If `1 ≤ Fintype.card V`, `¬ G.IsContained Γᶜ`, and `6 * Fintype.card V ≤ W.card`, then
`W.card ^ 2 < 12 * internalDegSum Γ W`. -/
theorem twelve_mul_internalDegSum_gt_sq {V Wα : Type*} [DecidableEq V] [Fintype V] [DecidableEq Wα]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hno3 : ∀ u v, G.Adj u v → ¬(3 ≤ G.degree u ∧ 3 ≤ G.degree v))
    (hn1 : 1 ≤ Fintype.card V)
    (Γ : SimpleGraph Wα) [DecidableRel Γ.Adj]
    (hnot : ¬ G.IsContained Γᶜ)
    (W : Finset Wα)
    (hW6 : 6 * Fintype.card V ≤ W.card) :
    W.card ^ 2 < 12 * internalDegSum Γ W := by
  classical
  let M : ℕ := W.card
  let k : ℕ := M / 6
  have hnk : Fintype.card V ≤ k := by
    dsimp [k, M]
    omega
  let W' : Finset Wα := W.filter (fun x => internalDeg Γ W x ≤ k)
  have hW'lt : W'.card < 2 * k + Fintype.card V := by
    by_contra hge
    push Not at hge
    apply hnot
    refine isContained_of_bounded_compl_deg G hno3 Γᶜ W' k hge ?_
    intro x hx
    have hx_le : internalDeg Γ W x ≤ k := (Finset.mem_filter.mp hx).2
    refine le_trans (Finset.card_le_card ?_) hx_le
    intro y hy
    simp only [Finset.mem_filter] at hy ⊢
    exact ⟨(Finset.mem_filter.mp hy.1).1, by simpa [compl_compl] using hy.2⟩
  let Wgood : Finset Wα := W \ W'
  have hpart : Wgood.card + W'.card = M :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ W)
  have h2Wgood : M < 2 * Wgood.card := by
    dsimp [k] at hW'lt hnk
    omega
  have h6k1 : M < 6 * (k + 1) := by
    dsimp [k]
    omega
  have hsum_ge : Wgood.card * (k + 1) ≤ internalDegSum Γ W := by
    unfold internalDegSum
    calc Wgood.card * (k + 1)
        = ∑ _x ∈ Wgood, (k + 1) := by simp
      _ ≤ ∑ x ∈ Wgood, internalDeg Γ W x := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hxnot : x ∉ W' := (Finset.mem_sdiff.mp hx).2
          have hxW : x ∈ W := (Finset.mem_sdiff.mp hx).1
          simp only [W', Finset.mem_filter, hxW, true_and, not_le] at hxnot
          exact hxnot
      _ ≤ ∑ x ∈ W, internalDeg Γ W x :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.zero_le _)
  have hprod : M ^ 2 < (2 * Wgood.card) * (6 * (k + 1)) := by
    have hle : (M + 1) * (M + 1) ≤ (2 * Wgood.card) * (6 * (k + 1)) :=
      Nat.mul_le_mul h2Wgood h6k1
    nlinarith
  have h12 : (2 * Wgood.card) * (6 * (k + 1)) = 12 * (Wgood.card * (k + 1)) := by ring
  calc W.card ^ 2
      < (2 * Wgood.card) * (6 * (k + 1)) := hprod
    _ = 12 * (Wgood.card * (k + 1)) := h12
    _ ≤ 12 * internalDegSum Γ W := Nat.mul_le_mul_left 12 hsum_ge

/-- **Potential-Function Minimum-Internal-Degree Peeling:**
From any finite vertex set `U` satisfying `U.card ^ 2 < 12 * internalDegSum Γ U`, iterative
deletion of vertices with `24 * internalDeg Γ S x ≤ U.card` extracts a subset `A₁ ⊆ U` with
`U.card < 12 * A₁.card` and `∀ x ∈ A₁, U.card < 24 * internalDeg Γ A₁ x`. -/
theorem exists_subset_min_internalDeg {α : Type*} [DecidableEq α]
    (Γ : SimpleGraph α) [DecidableRel Γ.Adj]
    (U : Finset α)
    (hdense : U.card ^ 2 < 12 * internalDegSum Γ U) :
    ∃ A₁ : Finset α,
      A₁ ⊆ U ∧
      U.card < 12 * A₁.card ∧
      ∀ x ∈ A₁, U.card < 24 * internalDeg Γ A₁ x := by
  let M : ℕ := U.card
  have hrec :
      ∀ (m : ℕ) (S : Finset α),
        S.card = m →
        S ⊆ U →
        M ^ 2 < 12 * internalDegSum Γ S + M * (M - S.card) →
        ∃ A₁ : Finset α,
          A₁ ⊆ U ∧
          M < 12 * A₁.card ∧
          ∀ x ∈ A₁, M < 24 * internalDeg Γ A₁ x := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro S hSm hSU hpot
      by_cases hbad : ∃ x₀ ∈ S, 24 * internalDeg Γ S x₀ ≤ M
      · obtain ⟨x₀, hx₀S, hx₀deg⟩ := hbad
        let S' : Finset α := S.erase x₀
        have hScard_le : S.card ≤ M := Finset.card_le_card hSU
        have hScard_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨x₀, hx₀S⟩
        have hS'card : S'.card = S.card - 1 := Finset.card_erase_of_mem hx₀S
        have hm' : S'.card < m := by omega
        have hS'U : S' ⊆ U := le_trans (Finset.erase_subset x₀ S) hSU
        have herase := internalDegSum_erase Γ S hx₀S
        have hpot' : M ^ 2 < 12 * internalDegSum Γ S' + M * (M - S'.card) := by
          have hsub : M - S'.card = (M - S.card) + 1 := by omega
          rw [hsub]
          have hmul : M * ((M - S.card) + 1) = M * (M - S.card) + M := by ring
          rw [hmul]
          calc M ^ 2
              < 12 * internalDegSum Γ S + M * (M - S.card) := hpot
            _ = 12 * internalDegSum Γ S' + 24 * internalDeg Γ S x₀ + M * (M - S.card) := by
                rw [herase]; ring
            _ ≤ 12 * internalDegSum Γ S' + M + M * (M - S.card) := by omega
            _ = 12 * internalDegSum Γ S' + (M * (M - S.card) + M) := by ring
        exact ih S'.card hm' S' rfl hS'U hpot'
      · push Not at hbad
        refine ⟨S, hSU, ?_, hbad⟩
        have hScard_le : S.card ≤ M := Finset.card_le_card hSU
        have hD_le : internalDegSum Γ S ≤ S.card ^ 2 := internalDegSum_le_sq Γ S
        have h1 : M * S.card < 12 * S.card ^ 2 := by
          have hident : M ^ 2 = M * (M - S.card) + M * S.card := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hScard_le, sq]
          nlinarith
        have hSpos : 0 < S.card := by
          by_contra h0
          have hs0 : S.card = 0 := by omega
          rw [hs0] at h1
          simp at h1
        nlinarith
  exact hrec U.card U rfl (Finset.Subset.refl U) (by simpa [M] using hdense)

/-!
### 4. Auxiliary 2-Path Bridge Relation on `V₁ = {c = 0}`
-/

/-- Two distinct colour-`0` vertices `u₁, u₂` are `bridgeAdj` if they share a common neighbour `z`
with `c z ≠ 0` in `G`. -/
def bridgeAdj {V : Type*} (G : SimpleGraph V) (c : V → Fin 3) (u₁ u₂ : V) : Prop :=
  c u₁ = 0 ∧ c u₂ = 0 ∧ u₁ ≠ u₂ ∧ ∃ z : V, c z ≠ 0 ∧ G.Adj z u₁ ∧ G.Adj z u₂

lemma bridgeAdj_symm {V : Type*} (G : SimpleGraph V) (c : V → Fin 3) {u₁ u₂ : V}
    (h : bridgeAdj G c u₁ u₂) : bridgeAdj G c u₂ u₁ := by
  rcases h with ⟨h1, h2, hne, z, hz, hzu1, hzu2⟩
  exact ⟨h2, h1, hne.symm, z, hz, hzu2, hzu1⟩

/-- Number of `bridgeAdj`-neighbours of `u` inside `V₁ = Finset.univ.filter (fun v => c v = 0)`. -/
noncomputable def bridgeDeg {V : Type*} [Fintype V]
    (G : SimpleGraph V) (c : V → Fin 3) (u : V) : ℕ := by
  classical
  exact ((Finset.univ.filter (fun v => c v = 0)).filter (fun v => bridgeAdj G c u v)).card

/-- Because every vertex `z` with `c z ≠ 0` has `G.degree z ≤ 2`, each such `z` contributes at most
`2` ordered pairs `(u₁, u₂)` to `bridgeAdj`, so `∑ u ∈ V₁, bridgeDeg G c u ≤ 2 * Fintype.card V`. -/
theorem sum_bridgeDeg_le_two_mul_card {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → Fin 3)
    (hc_deg2 : ∀ w : V, c w ≠ 0 → G.degree w ≤ 2) :
    (∑ u ∈ Finset.univ.filter (fun v => c v = 0), bridgeDeg G c u) ≤ 2 * Fintype.card V := by
  classical
  let V₁ : Finset V := Finset.univ.filter (fun v => c v = 0)
  let L : Finset V := Finset.univ.filter (fun z => c z ≠ 0)
  let P : Finset (V × V) := (V₁ ×ˢ V₁).filter (fun p => bridgeAdj G c p.1 p.2)
  have hsum_eq : (∑ u ∈ V₁, bridgeDeg G c u) = P.card := by
    have hcardP : P.card = ∑ u ∈ V₁, (V₁.filter (fun v => bridgeAdj G c u v)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    rw [hcardP]
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold bridgeDeg
    congr 1
  let pairsOf : V → Finset (V × V) := fun z => ((G.neighborFinset z) ∩ V₁).offDiag
  have hP_sub : P ⊆ L.biUnion pairsOf := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_product] at hp
    rcases hp with ⟨⟨hp1, hp2⟩, _, _, hne, z, hz, hzp1, hzp2⟩
    refine Finset.mem_biUnion.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩, ?_⟩
    refine Finset.mem_offDiag.mpr ⟨?_, ?_, hne⟩
    · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z p.1).mpr hzp1, hp1⟩
    · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z p.2).mpr hzp2, hp2⟩
  have hpairs_le2 : ∀ z ∈ L, (pairsOf z).card ≤ 2 := by
    intro z hz
    have hcz : c z ≠ 0 := (Finset.mem_filter.mp hz).2
    have hcard_le2 : ((G.neighborFinset z) ∩ V₁).card ≤ 2 := by
      calc ((G.neighborFinset z) ∩ V₁).card
          ≤ (G.neighborFinset z).card := Finset.card_le_card Finset.inter_subset_left
        _ = G.degree z := SimpleGraph.card_neighborFinset_eq_degree G z
        _ ≤ 2 := hc_deg2 z hcz
    dsimp [pairsOf]
    rw [Finset.offDiag_card]
    have hcases : ((G.neighborFinset z) ∩ V₁).card = 0 ∨
        ((G.neighborFinset z) ∩ V₁).card = 1 ∨
        ((G.neighborFinset z) ∩ V₁).card = 2 := by omega
    rcases hcases with h | h | h <;> simp [h]
  rw [hsum_eq]
  calc P.card
      ≤ (L.biUnion pairsOf).card := Finset.card_le_card hP_sub
    _ ≤ ∑ z ∈ L, (pairsOf z).card := Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ L, 2 := Finset.sum_le_sum hpairs_le2
    _ = L.card * 2 := by simp
    _ ≤ Fintype.card V * 2 := Nat.mul_le_mul_right 2 (Finset.card_le_univ L)
    _ = 2 * Fintype.card V := Nat.mul_comm _ _

/-! ### Upstream module `Erdos800/DependentRandomChoice.lean` -/

/-!
# Majority Colour Selection and Multi-Scale Dependent Random Choice (`C₀ = 524288`)

Given `1 ≤ n`, `N = 524288 * n`, and any 2-colouring `(R, Rᶜ)` of `K_N` (`Fin N`), this module:
1. Selects the majority colour `Γ ∈ {R, Rᶜ}` with `N ^ 2 ≤ 4 * ∑ x, Γ.degree x` and extracts the
   high-degree vertex pool `Vstar` (`N ≤ 8 * Vstar.card` and `∀ x ∈ Vstar, N ≤ 8 * Γ.degree x`).
2. Proves the discrete Cauchy–Schwarz inequality and a single Dependent Random Choice + Markov
   pruning step (`step_drc`) with zero probability-space overhead.
3. Combines `step_drc` (`Q₀ = 1 → Q₁ = 1000`), the Sparse-Subset Corollary, potential-function
   peeling (`A''₁ → A₁`), and iterated `step_drc` (`Q_k = 96 ^ k`) to construct the complete
   multi-scale nested chain `Ã : ℕ → Finset (Fin N)` inside `A₁` (assuming `¬ G.IsContained Γᶜ`).
-/

/-!
### 1. Discrete Cauchy–Schwarz on `Finset`
-/

/-- Discrete Cauchy–Schwarz inequality over `ℕ`: `(∑ x ∈ s, f x) ^ 2 ≤ s.card * ∑ x ∈ s, (f x) ^ 2`. -/
lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ x ∈ s, f x) ^ 2 ≤ s.card * ∑ x ∈ s, (f x) ^ 2 := by
  have hnonneg :
      (0 : ℤ) ≤ ∑ x ∈ s, ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexpand :
      (∑ x ∈ s, ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2) =
        2 * (s.card : ℤ) * (∑ x ∈ s, (f x : ℤ) ^ 2) - 2 * (∑ x ∈ s, (f x : ℤ)) ^ 2 := by
    have hinner : ∀ x ∈ s,
        (∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2) =
          (s.card : ℤ) * (f x : ℤ) ^ 2 + (∑ y ∈ s, (f y : ℤ) ^ 2) -
            2 * (f x : ℤ) * (∑ y ∈ s, (f y : ℤ)) := by
      intro x _
      have hsub : ∀ y ∈ s,
          ((f x : ℤ) - (f y : ℤ)) ^ 2 =
            (f x : ℤ) ^ 2 + (f y : ℤ) ^ 2 - 2 * (f x : ℤ) * (f y : ℤ) := by
        intro y _; ring
      rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      simp [Finset.mul_sum]
    rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp only [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmul :
        (∑ x ∈ s, 2 * (f x : ℤ) * (∑ y ∈ s, (f y : ℤ))) =
          2 * (∑ x ∈ s, (f x : ℤ)) ^ 2 := by
      calc (∑ x ∈ s, 2 * (f x : ℤ) * (∑ y ∈ s, (f y : ℤ)))
          = ∑ x ∈ s, (2 * ∑ y ∈ s, (f y : ℤ)) * (f x : ℤ) := by
              refine Finset.sum_congr rfl fun x _ => by ring
        _ = (2 * ∑ y ∈ s, (f y : ℤ)) * (∑ x ∈ s, (f x : ℤ)) := (Finset.mul_sum _ _ _).symm
        _ = 2 * (∑ x ∈ s, (f x : ℤ)) ^ 2 := by ring
    rw [hmul]
    ring
  rw [hexpand] at hnonneg
  zify
  linarith

/-!
### 2. Majority Colour and High-Degree Vertex Pool `Vstar`
-/

/-- In any 2-colouring `(R, Rᶜ)` of `Fin N` with `2 ≤ N`, either `R` or `Rᶜ` has degree sum at least
`N ^ 2 / 4`, yielding a high-degree vertex pool `Vstar` with `N ≤ 8 * Vstar.card` and
`∀ x ∈ Vstar, N ≤ 8 * Γ.degree x`. -/
lemma exists_majority_color_high_degree_pool {N : ℕ} (hN2 : 2 ≤ N)
    (R : SimpleGraph (Fin N)) :
    ∃ (Γ : SimpleGraph (Fin N)) (_ : DecidableRel Γ.Adj) (Vstar : Finset (Fin N)),
      (Γ = R ∨ Γ = Rᶜ) ∧
      N ≤ 8 * Vstar.card ∧
      ∀ x ∈ Vstar, N ≤ 8 * Γ.degree x := by
  classical
  have hpoint : ∀ x : Fin N, R.degree x + Rᶜ.degree x = N - 1 := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hdisj : Disjoint (R.neighborFinset x) (Rᶜ.neighborFinset x) := by
      rw [Finset.disjoint_left]
      intro y hyR hyRc
      rw [SimpleGraph.mem_neighborFinset] at hyR hyRc
      exact (SimpleGraph.compl_adj R x y |>.mp hyRc).2 hyR
    have hunion : R.neighborFinset x ∪ Rᶜ.neighborFinset x = Finset.univ.erase x := by
      ext y
      simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, Finset.mem_erase,
        Finset.mem_univ, and_true, SimpleGraph.compl_adj]
      constructor
      · rintro (hxy | ⟨hne, _⟩)
        · exact (R.ne_of_adj hxy).symm
        · exact hne.symm
      · intro hyx
        by_cases hxy : R.Adj x y
        · exact Or.inl hxy
        · exact Or.inr ⟨hyx.symm, hxy⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ, Fintype.card_fin]
  have hsum : (∑ x : Fin N, R.degree x) + (∑ x : Fin N, Rᶜ.degree x) = N * (N - 1) := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun x _ => hpoint x)]
    simp
  have hmaj : N ^ 2 ≤ 4 * (∑ x : Fin N, R.degree x) ∨ N ^ 2 ≤ 4 * (∑ x : Fin N, Rᶜ.degree x) := by
    by_contra hboth
    push Not at hboth
    have h2N : N ^ 2 ≤ 2 * (N * (N - 1)) := by
      rcases Nat.exists_eq_add_of_le hN2 with ⟨m, rfl⟩
      have hsub : 2 + m - 1 = m + 1 := by omega
      rw [hsub]
      nlinarith
    omega
  have extractPool : ∀ (Γ : SimpleGraph (Fin N)) [DecidableRel Γ.Adj],
      N ^ 2 ≤ 4 * (∑ x : Fin N, Γ.degree x) →
      ∃ Vstar : Finset (Fin N), N ≤ 8 * Vstar.card ∧ ∀ x ∈ Vstar, N ≤ 8 * Γ.degree x := by
    intro Γ _ hdegsum
    let Vstar : Finset (Fin N) := Finset.univ.filter (fun x => N ≤ 8 * Γ.degree x)
    refine ⟨Vstar, ?_, fun x hx => (Finset.mem_filter.mp hx).2⟩
    let Vlow : Finset (Fin N) := Finset.univ \ Vstar
    have hsplit : (∑ x : Fin N, 8 * Γ.degree x) =
        (∑ x ∈ Vstar, 8 * Γ.degree x) + (∑ x ∈ Vlow, 8 * Γ.degree x) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff]
      congr 1
      exact (Finset.union_sdiff_of_subset (Finset.subset_univ Vstar)).symm
    have hhigh : (∑ x ∈ Vstar, 8 * Γ.degree x) ≤ Vstar.card * (8 * N) := by
      calc (∑ x ∈ Vstar, 8 * Γ.degree x)
          ≤ ∑ _x ∈ Vstar, 8 * N := by
              refine Finset.sum_le_sum fun x _ => Nat.mul_le_mul_left 8 ?_
              exact le_trans (Γ.degree_lt_card_verts x).le (by simp)
        _ = Vstar.card * (8 * N) := by simp
    have hlow : (∑ x ∈ Vlow, 8 * Γ.degree x) ≤ Vlow.card * N := by
      calc (∑ x ∈ Vlow, 8 * Γ.degree x)
          ≤ ∑ _x ∈ Vlow, N := by
              refine Finset.sum_le_sum fun x hx => ?_
              have hxnot : x ∉ Vstar := (Finset.mem_sdiff.mp hx).2
              simp only [Vstar, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hxnot
              exact hxnot.le
        _ = Vlow.card * N := by simp
    have hcards : Vlow.card + Vstar.card = N := by
      simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Vstar)
    have h8sum : 2 * N ^ 2 ≤ ∑ x : Fin N, 8 * Γ.degree x := by
      rw [← Finset.mul_sum]
      nlinarith
    nlinarith
  rcases hmaj with hR | hRc
  · obtain ⟨Vstar, h1, h2⟩ := extractPool R hR
    exact ⟨R, inferInstance, Vstar, Or.inl rfl, h1, h2⟩
  · obtain ⟨Vstar, h1, h2⟩ := extractPool Rᶜ hRc
    exact ⟨Rᶜ, inferInstance, Vstar, Or.inr rfl, h1, h2⟩

/-!
### 3. Single Dependent Random Choice + Markov Pruning Step (`step_drc`)
-/

/-- Two vertices `x, y : Fin N` form a `Bad` pair in `Γ` at threshold `n` if they have fewer than
`n` common neighbours in `Γ`. -/
def isBad {N : ℕ} (Γ : SimpleGraph (Fin N)) [DecidableRel Γ.Adj] (n : ℕ) (x y : Fin N) : Prop :=
  ((Γ.neighborFinset x) ∩ (Γ.neighborFinset y)).card < n

instance instDecidableIsBad {N : ℕ} (Γ : SimpleGraph (Fin N)) [DecidableRel Γ.Adj]
    (n : ℕ) (x y : Fin N) : Decidable (isBad Γ n x y) := by
  unfold isBad
  infer_instance

/-- Ordered count of `isBad Γ n` pairs inside `U`. -/
def badPairs {N : ℕ} (Γ : SimpleGraph (Fin N)) [DecidableRel Γ.Adj]
    (n : ℕ) (U : Finset (Fin N)) : ℕ :=
  ∑ x ∈ U, (U.filter (fun y => isBad Γ n x y)).card

lemma badPairs_le_sq {N : ℕ} (Γ : SimpleGraph (Fin N)) [DecidableRel Γ.Adj]
    (n : ℕ) (U : Finset (Fin N)) :
    badPairs Γ n U ≤ U.card ^ 2 := by
  unfold badPairs
  calc (∑ x ∈ U, (U.filter (fun y => isBad Γ n x y)).card)
      ≤ ∑ _x ∈ U, U.card := Finset.sum_le_sum (fun x _ => Finset.card_filter_le U _)
    _ = U.card * U.card := by simp
    _ = U.card ^ 2 := (sq U.card).symm

lemma badPairs_mono {N : ℕ} (Γ : SimpleGraph (Fin N)) [DecidableRel Γ.Adj]
    (n : ℕ) {U₁ U₂ : Finset (Fin N)} (hsub : U₁ ⊆ U₂) :
    badPairs Γ n U₁ ≤ badPairs Γ n U₂ := by
  unfold badPairs
  calc (∑ x ∈ U₁, (U₁.filter (fun y => isBad Γ n x y)).card)
      ≤ ∑ x ∈ U₁, (U₂.filter (fun y => isBad Γ n x y)).card := by
          refine Finset.sum_le_sum fun x _ => Finset.card_le_card ?_
          exact Finset.filter_subset_filter _ hsub
    _ ≤ ∑ x ∈ U₂, (U₂.filter (fun y => isBad Γ n x y)).card :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

/-- **Single DRC + Markov Pruning Step:**
Given `U ⊆ Fin N` nonempty with `∀ x ∈ U, N ≤ 8 * Γ.degree x` and `Q₀ * badPairs Γ n U ≤ U.card ^ 2`,
for any `1 ≤ Q₁` satisfying `512 * Q₁ * n ≤ Q₀ * N` (`1 ≤ Q₀`, `0 < N`), there exists a cleaned
common-neighbourhood subset `Uclean ⊆ U` with `U.card ≤ 24 * Uclean.card`,
`Q₁ * badPairs Γ n Uclean ≤ Uclean.card ^ 2`, and bounded `isBad`-degree `≤ Uclean.card / Q₁`
for every `x ∈ Uclean`. -/
theorem step_drc {N n : ℕ} (hNpos : 0 < N)
    (Γ : SimpleGraph (Fin N)) [DecidableRel Γ.Adj]
    {U : Finset (Fin N)} (hUne : U.Nonempty)
    (hdegU : ∀ x ∈ U, N ≤ 8 * Γ.degree x)
    {Q₀ Q₁ : ℕ} (hQ₀ : 1 ≤ Q₀) (_hQ₁ : 1 ≤ Q₁)
    (hbadU : Q₀ * badPairs Γ n U ≤ U.card ^ 2)
    (hscale : 512 * Q₁ * n ≤ Q₀ * N) :
    ∃ Uclean : Finset (Fin N),
      Uclean ⊆ U ∧
      Uclean.Nonempty ∧
      U.card ≤ 24 * Uclean.card ∧
      Q₁ * badPairs Γ n Uclean ≤ Uclean.card ^ 2 ∧
      ∀ x ∈ Uclean, Q₁ * (Uclean.filter (fun y => isBad Γ n x y)).card ≤ Uclean.card := by
  let Uz : Fin N → Finset (Fin N) := fun z => U.filter (fun x => Γ.Adj z x)
  -- (a) First moment: N * U.card ≤ 8 * ∑ z, (Uz z).card
  have hsum1 : (∑ z : Fin N, (Uz z).card) = ∑ x ∈ U, Γ.degree x := by
    have hpoint : ∀ z : Fin N, (Uz z).card = ∑ x ∈ U, (if Γ.Adj z x then 1 else 0) := by
      intro z
      dsimp [Uz]
      rw [Finset.card_filter]
    rw [Finset.sum_congr rfl (fun z _ => hpoint z), Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones]
    rw [← Finset.sum_filter]
    congr 1
    ext z
    simp [SimpleGraph.mem_neighborFinset, Γ.adj_comm]
  have hmom1 : N * U.card ≤ 8 * ∑ z : Fin N, (Uz z).card := by
    rw [hsum1, Finset.mul_sum]
    calc N * U.card
        = ∑ _x ∈ U, N := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ U, 8 * Γ.degree x := Finset.sum_le_sum hdegU
  -- (b) Second moment via Cauchy-Schwarz: N * U.card ^ 2 ≤ 64 * ∑ z, (Uz z).card ^ 2
  have hmom2 : N * U.card ^ 2 ≤ 64 * ∑ z : Fin N, (Uz z).card ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin N)) (fun z => (Uz z).card)
    simp only [Finset.card_univ, Fintype.card_fin] at hcs
    have hsq1 : (N * U.card) ^ 2 ≤ (8 * ∑ z : Fin N, (Uz z).card) ^ 2 :=
      Nat.pow_le_pow_left hmom1 2
    have hcomb : N * (N * U.card ^ 2) ≤ N * (64 * ∑ z : Fin N, (Uz z).card ^ 2) := by
      nlinarith
    exact Nat.le_of_mul_le_mul_left hcomb hNpos
  -- (c) Bad-pair sum: ∑ z, badPairs Γ n (Uz z) ≤ n * badPairs Γ n U
  have hbadsum : (∑ z : Fin N, badPairs Γ n (Uz z)) ≤ n * badPairs Γ n U := by
    have hexp : ∀ z : Fin N,
        badPairs Γ n (Uz z) =
          ∑ x ∈ U, ∑ y ∈ U, (if Γ.Adj z x ∧ Γ.Adj z y ∧ isBad Γ n x y then 1 else 0) := by
      intro z
      unfold badPairs
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with hzx
      · rw [← Finset.card_filter]
        congr 1
        ext y
        simp [Uz, hzx, and_assoc]
      · symm
        refine Finset.sum_eq_zero fun y _ => ?_
        simp [hzx]
    rw [Finset.sum_congr rfl (fun z _ => hexp z), Finset.sum_comm]
    have hswap :
        (∑ x ∈ U, ∑ z : Fin N, ∑ y ∈ U,
            (if Γ.Adj z x ∧ Γ.Adj z y ∧ isBad Γ n x y then 1 else 0)) =
          ∑ x ∈ U, ∑ y ∈ U, ∑ z : Fin N,
            (if Γ.Adj z x ∧ Γ.Adj z y ∧ isBad Γ n x y then 1 else 0) :=
      Finset.sum_congr rfl fun x _ => Finset.sum_comm
    rw [hswap]
    have hinner_le : ∀ x ∈ U, ∀ y ∈ U,
        (∑ z : Fin N, (if Γ.Adj z x ∧ Γ.Adj z y ∧ isBad Γ n x y then 1 else 0)) ≤
          if isBad Γ n x y then n else 0 := by
      intro x _ y _
      by_cases hxy : isBad Γ n x y
      · simp only [hxy, ↓reduceIte]
        have hcnt :
            (∑ z : Fin N, (if Γ.Adj z x ∧ Γ.Adj z y ∧ True then 1 else 0)) =
              ((Γ.neighborFinset x) ∩ (Γ.neighborFinset y)).card := by
          rw [← Finset.card_filter]
          congr 1
          ext z
          simp [SimpleGraph.mem_neighborFinset, Γ.adj_comm]
        rw [hcnt]
        exact (hxy : _ < n).le
      · simp [hxy]
    calc (∑ x ∈ U, ∑ y ∈ U, ∑ z : Fin N,
            (if Γ.Adj z x ∧ Γ.Adj z y ∧ isBad Γ n x y then 1 else 0))
        ≤ ∑ x ∈ U, ∑ y ∈ U, (if isBad Γ n x y then n else 0) :=
          Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hinner_le x hx y hy
      _ = n * badPairs Γ n U := by
          unfold badPairs
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          have : (∑ y ∈ U, if isBad Γ n x y then n else 0) =
              ∑ _y ∈ U.filter (fun y => isBad Γ n x y), n :=
            (Finset.sum_filter _ _).symm
          rw [this, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  -- (d) Averaging: find z₀ with U.card ≤ 12 * (Uz z₀).card and 4 * Q₁ * badPairs ≤ (Uz z₀).card ^ 2
  have hexists_z : ∃ z₀ : Fin N,
      U.card ≤ 12 * (Uz z₀).card ∧ 4 * Q₁ * badPairs Γ n (Uz z₀) ≤ (Uz z₀).card ^ 2 := by
    by_contra hnone
    push Not at hnone
    have hpoint_lt : ∀ z ∈ (Finset.univ : Finset (Fin N)),
        144 * (Uz z).card ^ 2 < U.card ^ 2 + 576 * Q₁ * badPairs Γ n (Uz z) := by
      intro z _
      by_cases h12 : U.card ≤ 12 * (Uz z).card
      · have hlt := hnone z h12
        nlinarith
      · push Not at h12
        nlinarith
    have huniv_ne : (Finset.univ : Finset (Fin N)).Nonempty := by
      have : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
      exact Finset.univ_nonempty
    have hsum_lt := Finset.sum_lt_sum_of_nonempty huniv_ne hpoint_lt
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at hsum_lt
    have hQbad : Q₀ * (∑ z : Fin N, badPairs Γ n (Uz z)) ≤ n * U.card ^ 2 := by
      calc Q₀ * (∑ z : Fin N, badPairs Γ n (Uz z))
          ≤ Q₀ * (n * badPairs Γ n U) := Nat.mul_le_mul_left Q₀ hbadsum
        _ = n * (Q₀ * badPairs Γ n U) := by ring
        _ ≤ n * U.card ^ 2 := Nat.mul_le_mul_left n hbadU
    have hmul_lt :
        64 * Q₀ * (144 * ∑ z : Fin N, (Uz z).card ^ 2) <
          64 * Q₀ * (N * U.card ^ 2 + 576 * Q₁ * ∑ z : Fin N, badPairs Γ n (Uz z)) :=
      Nat.mul_lt_mul_of_pos_left hsum_lt (by omega)
    have hlower :
        144 * Q₀ * (N * U.card ^ 2) ≤ 64 * Q₀ * (144 * ∑ z : Fin N, (Uz z).card ^ 2) := by
      calc 144 * Q₀ * (N * U.card ^ 2)
          ≤ 144 * Q₀ * (64 * ∑ z : Fin N, (Uz z).card ^ 2) :=
            Nat.mul_le_mul_left (144 * Q₀) hmom2
        _ = 64 * Q₀ * (144 * ∑ z : Fin N, (Uz z).card ^ 2) := by ring
    have hupper :
        64 * Q₀ * (N * U.card ^ 2 + 576 * Q₁ * ∑ z : Fin N, badPairs Γ n (Uz z)) ≤
          64 * Q₀ * (N * U.card ^ 2) + 80 * (Q₀ * N) * U.card ^ 2 := by
      have h1 : 36864 * Q₁ * (Q₀ * ∑ z : Fin N, badPairs Γ n (Uz z)) ≤
          36864 * Q₁ * (n * U.card ^ 2) :=
        Nat.mul_le_mul_left _ hQbad
      have h2 : 80 * (512 * Q₁ * n) * U.card ^ 2 ≤ 80 * (Q₀ * N) * U.card ^ 2 :=
        Nat.mul_le_mul_right (U.card ^ 2) (Nat.mul_le_mul_left 80 hscale)
      nlinarith
    nlinarith
  obtain ⟨z₀, hz₀card, hz₀bad⟩ := hexists_z
  -- (e) Markov pruning of U' = Uz z₀
  let U' : Finset (Fin N) := Uz z₀
  have hU'card12 : U.card ≤ 12 * U'.card := hz₀card
  have hU'sub : U' ⊆ U := Finset.filter_subset _ U
  have hU'pos : 1 ≤ U'.card := by
    have : 1 ≤ U.card := Finset.Nonempty.card_pos hUne
    omega
  let Uclean : Finset (Fin N) :=
    U'.filter (fun x => 2 * Q₁ * (U'.filter (fun y => isBad Γ n x y)).card ≤ U'.card)
  let Ubad : Finset (Fin N) := U' \ Uclean
  have hpart : Ubad.card + Uclean.card = U'.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ U')
  have hUbad_mul : Ubad.card * U'.card ≤ 2 * Q₁ * badPairs Γ n U' := by
    calc Ubad.card * U'.card
        = ∑ _x ∈ Ubad, U'.card := by simp
      _ ≤ ∑ x ∈ Ubad, 2 * Q₁ * (U'.filter (fun y => isBad Γ n x y)).card := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hxnot : x ∉ Uclean := (Finset.mem_sdiff.mp hx).2
          have hxU' : x ∈ U' := (Finset.mem_sdiff.mp hx).1
          simp only [Uclean, Finset.mem_filter, hxU', true_and, not_le] at hxnot
          exact hxnot.le
      _ ≤ ∑ x ∈ U', 2 * Q₁ * (U'.filter (fun y => isBad Γ n x y)).card :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.zero_le _)
      _ = 2 * Q₁ * badPairs Γ n U' := by
          unfold badPairs
          rw [Finset.mul_sum]
  have h2Uclean : U'.card ≤ 2 * Uclean.card := by
    have : 2 * Ubad.card * U'.card ≤ U'.card * U'.card := by
      calc 2 * Ubad.card * U'.card
          = 2 * (Ubad.card * U'.card) := by ring
        _ ≤ 2 * (2 * Q₁ * badPairs Γ n U') := Nat.mul_le_mul_left 2 hUbad_mul
        _ = 4 * Q₁ * badPairs Γ n U' := by ring
        _ ≤ U'.card ^ 2 := hz₀bad
        _ = U'.card * U'.card := sq U'.card
    have h2bad : 2 * Ubad.card ≤ U'.card := Nat.le_of_mul_le_mul_right this hU'pos
    omega
  have h24 : U.card ≤ 24 * Uclean.card := by omega
  have hUclean_ne : Uclean.Nonempty := by
    apply Finset.card_pos.mp
    have : 1 ≤ U.card := Finset.Nonempty.card_pos hUne
    omega
  refine ⟨Uclean, le_trans (Finset.filter_subset _ U') hU'sub, hUclean_ne, h24, ?_, ?_⟩
  · have hmono : badPairs Γ n Uclean ≤ badPairs Γ n U' :=
      badPairs_mono Γ n (Finset.filter_subset _ U')
    have hz₀bad' : 4 * Q₁ * badPairs Γ n U' ≤ U'.card ^ 2 := hz₀bad
    nlinarith
  · intro x hx
    have hx_le : 2 * Q₁ * (U'.filter (fun y => isBad Γ n x y)).card ≤ U'.card :=
      (Finset.mem_filter.mp hx).2
    have hsub_deg : (Uclean.filter (fun y => isBad Γ n x y)).card ≤
        (U'.filter (fun y => isBad Γ n x y)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ U'))
    nlinarith

/-!
### 4. Multi-Scale Nested DRC Hierarchy (`A₁` and `Ã : ℕ → Finset (Fin N)`)
-/

/-- Complete multi-scale DRC structure in `Γ` for `N = 524288 * n` (`n ≥ 1`, `¬ G.IsContained Γᶜ`). -/
structure DRCHierarchy {N : ℕ} (Γ : SimpleGraph (Fin N)) [DecidableRel Γ.Adj] (n : ℕ) where
  M : ℕ
  A₁ : Finset (Fin N)
  chain : ℕ → Finset (Fin N)
  hM_lower : 2730 * n ≤ M
  hA₁_lower : 227 * n ≤ A₁.card
  hA₁_deg : ∀ x ∈ A₁, n ≤ Γ.degree x
  hA₁_internal : ∀ x ∈ A₁, M < 24 * internalDeg Γ A₁ x
  hA₁_bad : ∀ x ∈ A₁, 1000 * (A₁.filter (fun y => isBad Γ n x y)).card ≤ M
  hchain_zero : chain 0 = A₁
  hchain_anti : ∀ k : ℕ, chain (k + 1) ⊆ chain k
  hchain_size : ∀ k : ℕ, A₁.card ≤ 24 ^ k * (chain k).card
  hchain_bad : ∀ k : ℕ, 1 ≤ k →
    ∀ x ∈ chain k, 96 ^ k * ((chain k).filter (fun y => isBad Γ n x y)).card ≤ (chain k).card

lemma DRCHierarchy.chain_subset_A₁ {N : ℕ} {Γ : SimpleGraph (Fin N)} [DecidableRel Γ.Adj]
    {n : ℕ} (H : DRCHierarchy Γ n) : ∀ k : ℕ, H.chain k ⊆ H.A₁ := by
  intro k
  induction k with
  | zero => rw [H.hchain_zero]
  | succ k ih => exact le_trans (H.hchain_anti k) ih

lemma DRCHierarchy.eight_mul_le_pow_card {N : ℕ} {Γ : SimpleGraph (Fin N)} [DecidableRel Γ.Adj]
    {n : ℕ} (H : DRCHierarchy Γ n) {k : ℕ} (hk : 1 ≤ k) :
    8 * n ≤ 24 ^ (k - 1) * (H.chain k).card := by
  have h1 : 24 * (8 * n) ≤ 24 ^ k * (H.chain k).card := by
    calc 24 * (8 * n) = 192 * n := by ring
      _ ≤ 227 * n := by omega
      _ ≤ H.A₁.card := H.hA₁_lower
      _ ≤ 24 ^ k * (H.chain k).card := H.hchain_size k
  have hpow : 24 ^ k = 24 * 24 ^ (k - 1) := by
    rcases Nat.exists_eq_add_of_le hk with ⟨m, rfl⟩
    simp only [Nat.add_sub_cancel_left]
    rw [pow_add, pow_one]
  rw [hpow, mul_assoc] at h1
  exact Nat.le_of_mul_le_mul_left h1 (by omega)

structure ChainState {N : ℕ} (Γ : SimpleGraph (Fin N)) [DecidableRel Γ.Adj]
    (n : ℕ) (A₁ : Finset (Fin N)) (k : ℕ) where
  U : Finset (Fin N)
  hsub : U ⊆ A₁
  hne : U.Nonempty
  hsize : A₁.card ≤ 24 ^ k * U.card
  hbadPairs : 96 ^ k * badPairs Γ n U ≤ U.card ^ 2
  hbadDeg : 1 ≤ k → ∀ x ∈ U, 96 ^ k * (U.filter (fun y => isBad Γ n x y)).card ≤ U.card

/-- Build a `DRCHierarchy Γ n` whenever `1 ≤ n`, `N = 524288 * n`, `Vstar` is the high-degree pool
in `Γ`, and `¬ G.IsContained Γᶜ`. -/
noncomputable def buildDRCHierarchy {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hno3 : ∀ u v, G.Adj u v → ¬(3 ≤ G.degree u ∧ 3 ≤ G.degree v))
    {N n : ℕ} (hn : 1 ≤ n) (hcardV : Fintype.card V = n) (hN : N = 524288 * n)
    (Γ : SimpleGraph (Fin N)) [DecidableRel Γ.Adj]
    (Vstar : Finset (Fin N))
    (hVstar_card : N ≤ 8 * Vstar.card)
    (hVstar_deg : ∀ x ∈ Vstar, N ≤ 8 * Γ.degree x)
    (hnot : ¬ G.IsContained Γᶜ) :
    DRCHierarchy Γ n := by
  have hNpos : 0 < N := by omega
  have hVstar_ne : Vstar.Nonempty := by
    apply Finset.card_pos.mp
    omega
  -- Step 1: Initial DRC step (Q₀ = 1 → Q₁ = 1000) from Vstar to A1pp
  have hstep0 := step_drc (n := n) hNpos Γ hVstar_ne hVstar_deg (Q₀ := 1) (Q₁ := 1000)
    (by omega) (by omega)
    (by simpa using badPairs_le_sq Γ n Vstar)
    (by omega)
  let A1pp : Finset (Fin N) := Classical.choose hstep0
  have hA1pp_spec := Classical.choose_spec hstep0
  have hA1pp_sub : A1pp ⊆ Vstar := hA1pp_spec.1
  have hA1pp_24 : Vstar.card ≤ 24 * A1pp.card := hA1pp_spec.2.2.1
  have hA1pp_bad : ∀ x ∈ A1pp, 1000 * (A1pp.filter (fun y => isBad Γ n x y)).card ≤ A1pp.card :=
    hA1pp_spec.2.2.2.2
  have hM_lower : 2730 * n ≤ A1pp.card := by
    have : 524288 * n ≤ 192 * A1pp.card := by omega
    omega
  -- Step 2: Sparse-Subset Corollary + Potential-Function Peeling (A1pp → A₁)
  have hdense : A1pp.card ^ 2 < 12 * internalDegSum Γ A1pp := by
    apply twelve_mul_internalDegSum_gt_sq G hno3 (by omega) Γ hnot A1pp
    omega
  have hpeel := exists_subset_min_internalDeg Γ A1pp hdense
  let A₁ : Finset (Fin N) := Classical.choose hpeel
  have hA₁_spec := Classical.choose_spec hpeel
  have hA₁_sub : A₁ ⊆ A1pp := hA₁_spec.1
  have hA₁_12 : A1pp.card < 12 * A₁.card := hA₁_spec.2.1
  have hA₁_int : ∀ x ∈ A₁, A1pp.card < 24 * internalDeg Γ A₁ x := hA₁_spec.2.2
  have hA₁_lower : 227 * n ≤ A₁.card := by omega
  have hA₁_ne : A₁.Nonempty := Finset.card_pos.mp (by omega)
  have hA₁_deg8 : ∀ x ∈ A₁, N ≤ 8 * Γ.degree x := fun x hx =>
    hVstar_deg x (hA1pp_sub (hA₁_sub hx))
  have hA₁_deg : ∀ x ∈ A₁, n ≤ Γ.degree x := by
    intro x hx
    have := hA₁_deg8 x hx
    omega
  have hA₁_bad : ∀ x ∈ A₁, 1000 * (A₁.filter (fun y => isBad Γ n x y)).card ≤ A1pp.card := by
    intro x hx
    have hsubf : (A₁.filter (fun y => isBad Γ n x y)).card ≤
        (A1pp.filter (fun y => isBad Γ n x y)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ hA₁_sub)
    exact le_trans (Nat.mul_le_mul_left 1000 hsubf) (hA1pp_bad x (hA₁_sub hx))
  -- Step 3: Iterated nested DRC chain Ã : ℕ → Finset (Fin N) starting at Ã 0 = A₁
  let nextStep : ∀ (k : ℕ) (prev : ChainState Γ n A₁ k),
      ∃ Uclean : Finset (Fin N),
        Uclean ⊆ prev.U ∧
        Uclean.Nonempty ∧
        prev.U.card ≤ 24 * Uclean.card ∧
        96 ^ (k + 1) * badPairs Γ n Uclean ≤ Uclean.card ^ 2 ∧
        ∀ x ∈ Uclean, 96 ^ (k + 1) * (Uclean.filter (fun y => isBad Γ n x y)).card ≤ Uclean.card :=
    fun k prev =>
      step_drc (n := n) hNpos Γ prev.hne
        (fun x hx => hA₁_deg8 x (prev.hsub hx))
        (Q₀ := 96 ^ k) (Q₁ := 96 ^ (k + 1))
        (Nat.one_le_pow k 96 (by omega))
        (Nat.one_le_pow (k + 1) 96 (by omega))
        prev.hbadPairs
        (by
          have hpow : 96 ^ (k + 1) = 96 ^ k * 96 := pow_succ 96 k
          have h49 : 512 * 96 * n ≤ N := by omega
          calc 512 * 96 ^ (k + 1) * n
              = 96 ^ k * (512 * 96 * n) := by rw [hpow]; ring
            _ ≤ 96 ^ k * N := Nat.mul_le_mul_left (96 ^ k) h49)
  let state : ∀ k : ℕ, ChainState Γ n A₁ k :=
    Nat.rec
      (motive := ChainState Γ n A₁)
      { U := A₁
        hsub := Finset.Subset.refl A₁
        hne := hA₁_ne
        hsize := by simp
        hbadPairs := by simpa using badPairs_le_sq Γ n A₁
        hbadDeg := fun hk => (Nat.not_succ_le_zero 0 hk).elim }
      (fun k prev =>
        let hstep := nextStep k prev
        let Unext := Classical.choose hstep
        let hspec := Classical.choose_spec hstep
        { U := Unext
          hsub := le_trans hspec.1 prev.hsub
          hne := hspec.2.1
          hsize := by
            calc A₁.card
                ≤ 24 ^ k * prev.U.card := prev.hsize
              _ ≤ 24 ^ k * (24 * Unext.card) := Nat.mul_le_mul_left (24 ^ k) hspec.2.2.1
              _ = 24 ^ (k + 1) * Unext.card := by rw [pow_succ]; ring
          hbadPairs := hspec.2.2.2.1
          hbadDeg := fun _ => hspec.2.2.2.2 })
  refine
    { M := A1pp.card
      A₁ := A₁
      chain := fun k => (state k).U
      hM_lower := hM_lower
      hA₁_lower := hA₁_lower
      hA₁_deg := hA₁_deg
      hA₁_internal := hA₁_int
      hA₁_bad := hA₁_bad
      hchain_zero := rfl
      hchain_anti := fun k => (Classical.choose_spec (nextStep k (state k))).1
      hchain_size := fun k => (state k).hsize
      hchain_bad := fun k hk => (state k).hbadDeg hk }

/-! ### Upstream module `Erdos800/Embedding.lean` -/

/-!
# Three-Stage Multi-Scale Embedding and Proof of Erdős Problem #800

Given `G : SimpleGraph V` on `n ≥ 1` vertices with no two adjacent vertices of degree `≥ 3`, its
fixed-`H` proper 3-colouring `c : V → Fin 3` (`∀ w, c w ≠ 0 → G.degree w ≤ 2`), and a multi-scale
`DRCHierarchy Γ n` on `Fin N` (`N = 524288 * n`), this module embeds `G` into `Γ` in three stages:
1. **Stage 1 (`stage1_embed_V1`):** Top-down multi-scale placement of `V₁ = {c = 0}` across the
   degree levels `S k = {u ∈ V₁ | 24 ^ (k - 1) ≤ bridgeDeg G c u}` into the nested DRC chain
   `H.chain k ⊆ H.A₁`, guaranteeing that every `bridgeAdj`-linked pair in `V₁` maps to a
   non-`isBad` pair (`≥ n` common neighbours in `Γ`).
2. **Stage 2 (`stage2_embed_V2prime`):** Greedy placement of
   `V₂' = {v ∈ V₂ | |N_G(v) ∩ V₁| ≤ 1}` into `H.A₁`, preserving `Γ`-adjacency to `V₁` via
   `H.hA₁_internal` (`24 * internalDeg Γ H.A₁ x > H.M`) while avoiding `isBad` pairs with all
   2-path partners through `V₃` (`1000 * badDeg_{H.A₁} ≤ H.M`).
3. **Stage 3 (`stage3_embed_rest`):** Greedy completion of the independent degree-`≤ 2` remainder
   `V₂_bridge ∪ V₃` into `Fin N` using common-neighbourhood pools of size `≥ n`.

Finally, `alon_1994_explicit`, `erdos_800`, and `erdos_800_multicolour_two` assemble the `n = 0`
base case and the `n ≥ 1` dichotomy (`G ⊑ Γᶜ` vs `G ⊑ Γ`).
-/

lemma isBad_symm {N : ℕ} (Γ : SimpleGraph (Fin N)) [DecidableRel Γ.Adj] (n : ℕ) (x y : Fin N) :
    isBad Γ n x y ↔ isBad Γ n y x := by
  unfold isBad
  rw [Finset.inter_comm]

private lemma lt_pow_24 : ∀ m : ℕ, m < 24 ^ m
  | 0 => by simp
  | m + 1 => by
      have ih := lt_pow_24 m
      have hpos : 1 ≤ 24 ^ m := Nat.one_le_pow m 24 (by omega)
      rw [pow_succ]
      omega

private lemma four_mul_pow_24_le_pow_96 : ∀ k : ℕ, 1 ≤ k → 4 * 24 ^ k ≤ 96 ^ k
  | 0, hk => (by omega : False).elim
  | 1, _ => by norm_num
  | k + 2, _ => by
      have ih := four_mul_pow_24_le_pow_96 (k + 1) (by omega)
      calc 4 * 24 ^ (k + 2)
          = 24 * (4 * 24 ^ (k + 1)) := by rw [pow_succ]; ring
        _ ≤ 96 * (4 * 24 ^ (k + 1)) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ 96 * 96 ^ (k + 1) := Nat.mul_le_mul_left 96 ih
        _ = 96 ^ (k + 2) := by rw [pow_succ]; ring

/-!
### Stage 1: Top-Down Multi-Scale Placement of `V₁` into `H.A₁`
-/

theorem stage1_embed_V1 {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {N n : ℕ} (hn : 1 ≤ n) (hcardV : Fintype.card V = n) (hN : N = 524288 * n)
    (c : V → Fin 3)
    (hc_prop : ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v)
    (hc_deg2 : ∀ w : V, c w ≠ 0 → G.degree w ≤ 2)
    (Γ : SimpleGraph (Fin N)) [DecidableRel Γ.Adj]
    (H : DRCHierarchy Γ n) :
    let V₁ : Finset V := Finset.univ.filter (fun v => c v = 0)
    ∃ p₁ : PartialCopy G Γ V₁,
      (∀ u ∈ V₁, p₁.toFun u ∈ H.A₁) ∧
      (∀ u₁ ∈ V₁, ∀ u₂ ∈ V₁, bridgeAdj G c u₁ u₂ →
        ¬ isBad Γ n (p₁.toFun u₁) (p₁.toFun u₂)) := by
  intro V₁
  classical
  have hNpos : 0 < N := by omega
  let w₀ : Fin N := ⟨0, hNpos⟩
  let S : ℕ → Finset V := fun k => V₁.filter (fun u => 24 ^ (k - 1) ≤ bridgeDeg G c u)
  have hS_sub_V₁ : ∀ k : ℕ, S k ⊆ V₁ := fun _ => Finset.filter_subset _ V₁
  have hS_anti : ∀ k : ℕ, 1 ≤ k → S (k + 1) ⊆ S k := by
    intro k hk u hu
    simp only [S, Finset.mem_filter] at hu ⊢
    refine ⟨hu.1, le_trans ?_ hu.2⟩
    have hpow : 24 ^ (k - 1) ≤ 24 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using hpow
  have hsum_bdeg : (∑ u ∈ V₁, bridgeDeg G c u) ≤ 2 * n := by
    rw [← hcardV]
    exact sum_bridgeDeg_le_two_mul_card G c hc_deg2
  have hS_cap : ∀ k : ℕ, 1 ≤ k → 4 * (S k).card ≤ (H.chain k).card := by
    intro k hk
    have hmarkov : 24 ^ (k - 1) * (S k).card ≤ 2 * n := by
      calc 24 ^ (k - 1) * (S k).card
          = ∑ _u ∈ S k, 24 ^ (k - 1) := by simp [Nat.mul_comm]
        _ ≤ ∑ u ∈ S k, bridgeDeg G c u :=
            Finset.sum_le_sum (fun u hu => (Finset.mem_filter.mp hu).2)
        _ ≤ ∑ u ∈ V₁, bridgeDeg G c u :=
            Finset.sum_le_sum_of_subset_of_nonneg (hS_sub_V₁ k) (fun _ _ _ => Nat.zero_le _)
        _ ≤ 2 * n := hsum_bdeg
    have hchain8 := H.eight_mul_le_pow_card hk
    have hmul : 24 ^ (k - 1) * (4 * (S k).card) ≤ 24 ^ (k - 1) * (H.chain k).card := by
      nlinarith
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pos_of_ne_zero (by positivity))
  -- Cutoff K = 2 * n + 2 where S K = ∅
  let K : ℕ := 2 * n + 2
  have hSK_empty : S K = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    have hge : 24 ^ (2 * n + 1) ≤ bridgeDeg G c u := by
      simpa [S, K] using (Finset.mem_filter.mp hu).2
    have hle : bridgeDeg G c u ≤ 2 * n := by
      have huV₁ : u ∈ V₁ := (Finset.mem_filter.mp hu).1
      calc bridgeDeg G c u
          ≤ ∑ w ∈ V₁, bridgeDeg G c w :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) huV₁
        _ ≤ 2 * n := hsum_bdeg
    have hlt := lt_pow_24 (2 * n + 1)
    omega
  -- Single downward layer step: given embedding of S (k + 1) into H.chain k, extend to S k
  have hlayer_step :
      ∀ (k : ℕ), 1 ≤ k →
        ∀ f : V → Fin N,
          Set.InjOn f (S (k + 1) : Set V) →
          (∀ u ∈ S (k + 1), f u ∈ H.chain k) →
          (∀ u₁ ∈ S (k + 1), ∀ u₂ ∈ S (k + 1), bridgeAdj G c u₁ u₂ → ¬ isBad Γ n (f u₁) (f u₂)) →
          ∃ f' : V → Fin N,
            Set.InjOn f' (S k : Set V) ∧
            (∀ u ∈ S k, f' u ∈ H.chain k) ∧
            (∀ u₁ ∈ S k, ∀ u₂ ∈ S k, bridgeAdj G c u₁ u₂ → ¬ isBad Γ n (f' u₁) (f' u₂)) := by
    intro k hk f hinj hmem hgood
    let Layer : Finset V := S k \ S (k + 1)
    have hLayer_ext :
        ∀ (J : Finset V), J ⊆ Layer →
          ∃ fJ : V → Fin N,
            Set.InjOn fJ ((S (k + 1) ∪ J : Finset V) : Set V) ∧
            (∀ u ∈ S (k + 1) ∪ J, fJ u ∈ H.chain k) ∧
            (∀ u₁ ∈ S (k + 1) ∪ J, ∀ u₂ ∈ S (k + 1) ∪ J,
              bridgeAdj G c u₁ u₂ → ¬ isBad Γ n (fJ u₁) (fJ u₂)) := by
      intro J
      induction J using Finset.induction_on with
      | empty =>
          intro _
          refine ⟨f, ?_, ?_, ?_⟩
          · simpa using hinj
          · intro u hu; exact hmem u (by simpa using hu)
          · intro u₁ hu₁ u₂ hu₂; exact hgood u₁ (by simpa using hu₁) u₂ (by simpa using hu₂)
      | @insert u J huJ ih =>
          intro hJLayer
          have huLayer : u ∈ Layer := hJLayer (Finset.mem_insert_self u J)
          have hJsub : J ⊆ Layer := le_trans (Finset.subset_insert u J) hJLayer
          obtain ⟨fJ, hJinj, hJmem, hJgood⟩ := ih hJsub
          let dom : Finset V := S (k + 1) ∪ J
          have hu_in_Sk : u ∈ S k := (Finset.mem_sdiff.mp huLayer).1
          have hu_not_Sk1 : u ∉ S (k + 1) := (Finset.mem_sdiff.mp huLayer).2
          have hu_not_dom : u ∉ dom := by
            simp [dom, Finset.mem_union, hu_not_Sk1, huJ]
          have hdom_sub_Sk : insert u dom ⊆ S k := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact hu_in_Sk
            · rcases Finset.mem_union.mp hw' with hw1 | hw2
              · exact hS_anti k hk hw1
              · exact (Finset.mem_sdiff.mp (hJsub hw2)).1
          have hdom_card : dom.card + 1 ≤ (S k).card := by
            have := Finset.card_le_card hdom_sub_Sk
            rwa [Finset.card_insert_of_notMem hu_not_dom] at this
          -- bridgeDeg G c u < 24 ^ k since u ∉ S (k + 1)
          have hbdeg_lt : bridgeDeg G c u < 24 ^ k := by
            have huV₁ : u ∈ V₁ := hS_sub_V₁ k hu_in_Sk
            by_contra hge
            push Not at hge
            apply hu_not_Sk1
            refine Finset.mem_filter.mpr ⟨huV₁, ?_⟩
            simpa using hge
          let bnbrs : Finset V := dom.filter (fun v => bridgeAdj G c u v)
          have hbnbrs_le : bnbrs.card ≤ 24 ^ k := by
            have hsub_b : bnbrs ⊆ V₁.filter (fun v => bridgeAdj G c u v) := by
              intro v hv
              have hvdom : v ∈ dom := (Finset.mem_filter.mp hv).1
              have hbv : bridgeAdj G c u v := (Finset.mem_filter.mp hv).2
              exact Finset.mem_filter.mpr
                ⟨hS_sub_V₁ k (hdom_sub_Sk (Finset.mem_insert_of_mem hvdom)), hbv⟩
            have hcard_b : (V₁.filter (fun v => bridgeAdj G c u v)).card = bridgeDeg G c u := by
              unfold bridgeDeg
              congr 1
            exact le_trans (Finset.card_le_card hsub_b) (by omega)
          let used : Finset (Fin N) := dom.image fJ
          let badOf : V → Finset (Fin N) :=
            fun v => (H.chain k).filter (fun y => isBad Γ n (fJ v) y)
          let forb : Finset (Fin N) := used ∪ bnbrs.biUnion badOf
          have hused_le : used.card ≤ dom.card := Finset.card_image_le
          have hbad_sum : 96 ^ k * (bnbrs.biUnion badOf).card ≤ 24 ^ k * (H.chain k).card := by
            calc 96 ^ k * (bnbrs.biUnion badOf).card
                ≤ 96 ^ k * ∑ v ∈ bnbrs, (badOf v).card :=
                  Nat.mul_le_mul_left _ Finset.card_biUnion_le
              _ = ∑ v ∈ bnbrs, 96 ^ k * (badOf v).card := Finset.mul_sum _ _ _
              _ ≤ ∑ _v ∈ bnbrs, (H.chain k).card := by
                  refine Finset.sum_le_sum fun v hv => ?_
                  have hvdom : v ∈ dom := (Finset.mem_filter.mp hv).1
                  exact H.hchain_bad k hk (fJ v) (hJmem v hvdom)
              _ = bnbrs.card * (H.chain k).card := by simp
              _ ≤ 24 ^ k * (H.chain k).card :=
                  Nat.mul_le_mul_right _ hbnbrs_le
          have hforb_lt : forb.card < (H.chain k).card := by
            have hcap_k := hS_cap k hk
            have h4used : 4 * (used.card + 1) ≤ (H.chain k).card := by omega
            have hpow96_pos : 1 ≤ 96 ^ k := Nat.one_le_pow k 96 (by omega)
            have h4pow : 4 * 24 ^ k ≤ 96 ^ k := four_mul_pow_24_le_pow_96 k hk
            have hunion : forb.card ≤ used.card + (bnbrs.biUnion badOf).card :=
              Finset.card_union_le _ _
            have h1 : 4 * (96 ^ k * (used.card + 1)) ≤ 96 ^ k * (H.chain k).card := by nlinarith
            have h2 : 4 * (96 ^ k * (bnbrs.biUnion badOf).card) ≤ 96 ^ k * (H.chain k).card := by
              calc 4 * (96 ^ k * (bnbrs.biUnion badOf).card)
                  ≤ 4 * (24 ^ k * (H.chain k).card) := Nat.mul_le_mul_left 4 hbad_sum
                _ = (4 * 24 ^ k) * (H.chain k).card := by ring
                _ ≤ 96 ^ k * (H.chain k).card := Nat.mul_le_mul_right _ h4pow
            nlinarith
          have havail_pos : 0 < ((H.chain k) \ forb).card := by
            have hsub := Finset.card_sdiff_add_card_inter (H.chain k) forb
            have hinter : ((H.chain k) ∩ forb).card ≤ forb.card :=
              Finset.card_le_card Finset.inter_subset_right
            omega
          obtain ⟨y, hy⟩ := Finset.card_pos.mp havail_pos
          have hy_in : y ∈ H.chain k := (Finset.mem_sdiff.mp hy).1
          have hy_not_forb : y ∉ forb := (Finset.mem_sdiff.mp hy).2
          have hy_not_used : y ∉ used := fun h => hy_not_forb (Finset.mem_union_left _ h)
          have hy_not_bad : y ∉ bnbrs.biUnion badOf :=
            fun h => hy_not_forb (Finset.mem_union_right _ h)
          have hdom_eq : S (k + 1) ∪ insert u J = insert u dom := by
            ext x
            simp only [dom, Finset.mem_union, Finset.mem_insert]
            tauto
          refine ⟨Function.update fJ u y, ?_, ?_, ?_⟩
          · rw [hdom_eq]
            intro a ha b hb hab
            simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
            rcases ha with rfl | ha <;> rcases hb with rfl | hb
            · rfl
            · exfalso
              rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hb hu_not_dom)] at hab
              exact hy_not_used (Finset.mem_image.mpr ⟨b, hb, hab.symm⟩)
            · exfalso
              rw [Function.update_of_ne (ne_of_mem_of_not_mem ha hu_not_dom), Function.update_self] at hab
              exact hy_not_used (Finset.mem_image.mpr ⟨a, ha, hab⟩)
            · rw [Function.update_of_ne (ne_of_mem_of_not_mem ha hu_not_dom),
                  Function.update_of_ne (ne_of_mem_of_not_mem hb hu_not_dom)] at hab
              exact hJinj ha hb hab
          · intro w hw
            rw [hdom_eq] at hw
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · simp [hy_in]
            · rw [Function.update_of_ne (ne_of_mem_of_not_mem hw' hu_not_dom)]
              exact hJmem w hw'
          · intro u₁ hu₁ u₂ hu₂ hbr
            rw [hdom_eq] at hu₁ hu₂
            rcases Finset.mem_insert.mp hu₁ with rfl | hu₁' <;>
              rcases Finset.mem_insert.mp hu₂ with rfl | hu₂'
            · exact (hbr.2.2.1 rfl).elim
            · rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hu₂' hu_not_dom)]
              rw [isBad_symm]
              intro hbad
              apply hy_not_bad
              refine Finset.mem_biUnion.mpr ⟨u₂, Finset.mem_filter.mpr ⟨hu₂', hbr⟩, ?_⟩
              exact Finset.mem_filter.mpr ⟨hy_in, hbad⟩
            · rw [Function.update_of_ne (ne_of_mem_of_not_mem hu₁' hu_not_dom), Function.update_self]
              intro hbad
              apply hy_not_bad
              refine Finset.mem_biUnion.mpr
                ⟨u₁, Finset.mem_filter.mpr ⟨hu₁', bridgeAdj_symm G c hbr⟩, ?_⟩
              exact Finset.mem_filter.mpr ⟨hy_in, hbad⟩
            · rw [Function.update_of_ne (ne_of_mem_of_not_mem hu₁' hu_not_dom),
                  Function.update_of_ne (ne_of_mem_of_not_mem hu₂' hu_not_dom)]
              exact hJgood u₁ hu₁' u₂ hu₂' hbr
    obtain ⟨fL, hfLinj, hfLmem, hfLgood⟩ := hLayer_ext Layer (Finset.Subset.refl Layer)
    have hunion : S (k + 1) ∪ Layer = S k :=
      Finset.union_sdiff_of_subset (hS_anti k hk)
    rw [hunion] at hfLinj hfLmem hfLgood
    exact ⟨fL, hfLinj, hfLmem, hfLgood⟩
  -- Downward induction from m = K - 1 down to 0 (k = K - m)
  have hdown :
      ∀ m : ℕ, m ≤ K - 1 →
        ∃ f : V → Fin N,
          Set.InjOn f (S (K - m) : Set V) ∧
          (∀ u ∈ S (K - m), f u ∈ H.chain (K - m)) ∧
          (∀ u₁ ∈ S (K - m), ∀ u₂ ∈ S (K - m),
            bridgeAdj G c u₁ u₂ → ¬ isBad Γ n (f u₁) (f u₂)) := by
    intro m
    induction m with
    | zero =>
        intro _
        refine ⟨fun _ => w₀, ?_, ?_, ?_⟩
        · simp [hSK_empty, Set.InjOn]
        · simp [hSK_empty]
        · simp [hSK_empty]
    | succ m ih =>
        intro hm
        obtain ⟨f, hfinj, hfmem, hfgood⟩ := ih (by omega)
        have hk : 1 ≤ K - (m + 1) := by dsimp [K] at hm ⊢; omega
        have hsucc : K - m = (K - (m + 1)) + 1 := by omega
        rw [hsucc] at hfinj hfmem hfgood
        have hfmem' : ∀ u ∈ S ((K - (m + 1)) + 1), f u ∈ H.chain (K - (m + 1)) := fun u hu =>
          H.hchain_anti (K - (m + 1)) (hfmem u hu)
        exact hlayer_step (K - (m + 1)) hk f hfinj hfmem' hfgood
  have hK1 : K - (K - 1) = 1 := by dsimp [K]; omega
  obtain ⟨f₁, hf₁inj, hf₁mem, hf₁good⟩ := hdown (K - 1) (le_refl _)
  rw [hK1] at hf₁inj hf₁mem hf₁good
  -- Extend f₁ from S 1 to all of V₁ = S 1 ∪ (V₁ \ S 1) inside H.A₁
  have hf₁A₁ : ∀ u ∈ S 1, f₁ u ∈ H.A₁ := fun u hu =>
    H.chain_subset_A₁ 1 (hf₁mem u hu)
  let Rest₁ : Finset V := V₁ \ S 1
  have hrest_ext :
      ∀ (J : Finset V), J ⊆ Rest₁ →
        ∃ fJ : V → Fin N,
          Set.InjOn fJ ((S 1 ∪ J : Finset V) : Set V) ∧
          (∀ u ∈ S 1 ∪ J, fJ u ∈ H.A₁) ∧
          (∀ u ∈ S 1, fJ u = f₁ u) := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
        intro _
        refine ⟨f₁, by simpa using hf₁inj, ?_, fun _ _ => rfl⟩
        intro u hu; exact hf₁A₁ u (by simpa using hu)
    | @insert u J huJ ih =>
        intro hJRest
        have huRest : u ∈ Rest₁ := hJRest (Finset.mem_insert_self u J)
        have hJsub : J ⊆ Rest₁ := le_trans (Finset.subset_insert u J) hJRest
        obtain ⟨fJ, hJinj, hJA₁, hJeq⟩ := ih hJsub
        have hu_not_S1 : u ∉ S 1 := (Finset.mem_sdiff.mp huRest).2
        have hu_not_dom : u ∉ S 1 ∪ J := by simp [Finset.mem_union, hu_not_S1, huJ]
        have hdom_lt : (S 1 ∪ J).card < H.A₁.card := by
          have h1 : (S 1 ∪ J).card < n := by
            rw [← hcardV]
            calc (S 1 ∪ J).card
                < (insert u (S 1 ∪ J)).card := by rw [Finset.card_insert_of_notMem hu_not_dom]; omega
              _ ≤ Finset.univ.card := Finset.card_le_univ _
          have := H.hA₁_lower
          omega
        let used : Finset (Fin N) := (S 1 ∪ J).image fJ
        have hused_lt : used.card < H.A₁.card := lt_of_le_of_lt Finset.card_image_le hdom_lt
        have havail : 0 < (H.A₁ \ used).card := by
          have hsub := Finset.card_sdiff_add_card_inter H.A₁ used
          have hinter : (H.A₁ ∩ used).card ≤ used.card :=
            Finset.card_le_card Finset.inter_subset_right
          omega
        obtain ⟨y, hy⟩ := Finset.card_pos.mp havail
        have hyA₁ : y ∈ H.A₁ := (Finset.mem_sdiff.mp hy).1
        have hy_not_used : y ∉ used := (Finset.mem_sdiff.mp hy).2
        have hdom_eq : S 1 ∪ insert u J = insert u (S 1 ∪ J) := by
          ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
        refine ⟨Function.update fJ u y, ?_, ?_, ?_⟩
        · rw [hdom_eq]
          intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · rfl
          · exfalso
            rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hb hu_not_dom)] at hab
            exact hy_not_used (Finset.mem_image.mpr ⟨b, hb, hab.symm⟩)
          · exfalso
            rw [Function.update_of_ne (ne_of_mem_of_not_mem ha hu_not_dom), Function.update_self] at hab
            exact hy_not_used (Finset.mem_image.mpr ⟨a, ha, hab⟩)
          · rw [Function.update_of_ne (ne_of_mem_of_not_mem ha hu_not_dom),
                Function.update_of_ne (ne_of_mem_of_not_mem hb hu_not_dom)] at hab
            exact hJinj ha hb hab
        · intro w hw
          rw [hdom_eq] at hw
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · simp [hyA₁]
          · rw [Function.update_of_ne (ne_of_mem_of_not_mem hw' hu_not_dom)]
            exact hJA₁ w hw'
        · intro w hw
          have hne : w ≠ u := fun h => hu_not_S1 (h ▸ hw)
          simp [Function.update_of_ne hne, hJeq w hw]
  obtain ⟨fV₁, hfV₁inj, hfV₁A₁, hfV₁eq⟩ := hrest_ext Rest₁ (Finset.Subset.refl Rest₁)
  have hunion₁ : S 1 ∪ Rest₁ = V₁ := Finset.union_sdiff_of_subset (hS_sub_V₁ 1)
  rw [hunion₁] at hfV₁inj hfV₁A₁
  have hindV₁ : ∀ ⦃u v : V⦄, u ∈ V₁ → v ∈ V₁ → G.Adj u v → Γ.Adj (fV₁ u) (fV₁ v) := by
    intro u v hu hv hadj
    have hcu : c u = 0 := (Finset.mem_filter.mp hu).2
    have hcv : c v = 0 := (Finset.mem_filter.mp hv).2
    exact (hc_prop hadj (hcu.trans hcv.symm)).elim
  refine ⟨⟨fV₁, hfV₁inj, hindV₁⟩, hfV₁A₁, ?_⟩
  intro u₁ hu₁ u₂ hu₂ hbr
  dsimp only
  have hu₁S1 : u₁ ∈ S 1 := by
    refine Finset.mem_filter.mpr ⟨hu₁, ?_⟩
    simp only [Nat.sub_self, pow_zero]
    unfold bridgeDeg
    refine Finset.card_pos.mpr ⟨u₂, Finset.mem_filter.mpr ⟨?_, hbr⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u₂, (Finset.mem_filter.mp hu₂).2⟩
  have hu₂S1 : u₂ ∈ S 1 := by
    refine Finset.mem_filter.mpr ⟨hu₂, ?_⟩
    simp only [Nat.sub_self, pow_zero]
    unfold bridgeDeg
    refine Finset.card_pos.mpr ⟨u₁, Finset.mem_filter.mpr ⟨?_, bridgeAdj_symm G c hbr⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, (Finset.mem_filter.mp hu₁).2⟩
  rw [hfV₁eq u₁ hu₁S1, hfV₁eq u₂ hu₂S1]
  exact hf₁good u₁ hu₁S1 u₂ hu₂S1 hbr

/-!
### Stage 2: Greedy Placement of `V₂'` into `H.A₁`
-/

theorem stage2_embed_V2prime {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {N n : ℕ} (hn : 1 ≤ n) (hcardV : Fintype.card V = n)
    (c : V → Fin 3)
    (hc_prop : ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v)
    (hc_deg2 : ∀ w : V, c w ≠ 0 → G.degree w ≤ 2)
    (Γ : SimpleGraph (Fin N)) [DecidableRel Γ.Adj]
    (H : DRCHierarchy Γ n)
    (p₁ : PartialCopy G Γ (Finset.univ.filter (fun v => c v = 0)))
    (hp₁A₁ : ∀ u ∈ Finset.univ.filter (fun v => c v = 0), p₁.toFun u ∈ H.A₁)
    (hp₁good : ∀ u₁ ∈ Finset.univ.filter (fun v => c v = 0),
      ∀ u₂ ∈ Finset.univ.filter (fun v => c v = 0),
      bridgeAdj G c u₁ u₂ → ¬ isBad Γ n (p₁.toFun u₁) (p₁.toFun u₂)) :
    let V₁ : Finset V := Finset.univ.filter (fun v => c v = 0)
    let V₂ : Finset V := Finset.univ.filter (fun v => c v = 1)
    let V₂' : Finset V := V₂.filter (fun v => ((G.neighborFinset v) ∩ V₁).card ≤ 1)
    let V₂_bridge : Finset V := V₂.filter (fun v => 2 ≤ ((G.neighborFinset v) ∩ V₁).card)
    let V₃ : Finset V := Finset.univ.filter (fun v => c v = 2)
    ∃ p₂ : PartialCopy G Γ (V₁ ∪ V₂'),
      (∀ u ∈ V₁ ∪ V₂', p₂.toFun u ∈ H.A₁) ∧
      (∀ z ∈ V₂_bridge ∪ V₃,
        ∀ u₁ ∈ (G.neighborFinset z) ∩ (V₁ ∪ V₂'),
        ∀ u₂ ∈ (G.neighborFinset z) ∩ (V₁ ∪ V₂'),
        u₁ ≠ u₂ → ¬ isBad Γ n (p₂.toFun u₁) (p₂.toFun u₂)) := by
  intro V₁ V₂ V₂' V₂_bridge V₃
  have hstep :
      ∀ (J : Finset V), J ⊆ V₂' →
        ∃ pJ : PartialCopy G Γ (V₁ ∪ J),
          (∀ u ∈ V₁ ∪ J, pJ.toFun u ∈ H.A₁) ∧
          (∀ z ∈ V₂_bridge ∪ V₃,
            ∀ u₁ ∈ (G.neighborFinset z) ∩ (V₁ ∪ J),
            ∀ u₂ ∈ (G.neighborFinset z) ∩ (V₁ ∪ J),
            u₁ ≠ u₂ → ¬ isBad Γ n (pJ.toFun u₁) (pJ.toFun u₂)) := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
        intro _
        refine ⟨p₁.castDom (Finset.union_empty V₁).symm, ?_, ?_⟩
        · intro u hu
          rw [Finset.union_empty] at hu
          exact hp₁A₁ u hu
        · intro z hz u₁ hu₁ u₂ hu₂ hne
          simp only [Finset.union_empty, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hu₁ hu₂
          have hcz : c z ≠ 0 := by
            rcases Finset.mem_union.mp hz with hz2 | hz3
            · have : c z = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hz2).1).2
              rw [this]; decide
            · have : c z = 2 := (Finset.mem_filter.mp hz3).2
              rw [this]; decide
          have hcu₁ : c u₁ = 0 := (Finset.mem_filter.mp hu₁.2).2
          have hcu₂ : c u₂ = 0 := (Finset.mem_filter.mp hu₂.2).2
          exact hp₁good u₁ hu₁.2 u₂ hu₂.2 ⟨hcu₁, hcu₂, hne, z, hcz, hu₁.1, hu₂.1⟩
    | @insert v J hvJ ih =>
        intro hJV₂'
        have hvV₂' : v ∈ V₂' := hJV₂' (Finset.mem_insert_self v J)
        have hJsub : J ⊆ V₂' := le_trans (Finset.subset_insert v J) hJV₂'
        obtain ⟨pJ, hpJA₁, hpJready⟩ := ih hJsub
        let dom : Finset V := V₁ ∪ J
        have hvV₂ : v ∈ V₂ := (Finset.mem_filter.mp hvV₂').1
        have hcv : c v = 1 := (Finset.mem_filter.mp hvV₂).2
        have hv_not_V₁ : v ∉ V₁ := by
          intro h; have := (Finset.mem_filter.mp h).2; rw [hcv] at this; revert this; decide
        have hv_not_dom : v ∉ dom := by
          simp [dom, Finset.mem_union, hv_not_V₁, hvJ]
        -- v has no neighbours in J ⊆ V₂' ⊆ V₂
        have hv_no_J : ∀ w ∈ J, ¬ G.Adj v w := by
          intro w hw hadj
          have hcw : c w = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (hJsub hw)).1).2
          exact hc_prop hadj (hcv.trans hcw.symm)
        -- Direct neighbours of v in dom lie in V₁ and have size ≤ 1
        let N₁ : Finset V := (G.neighborFinset v) ∩ V₁
        have hN₁_le1 : N₁.card ≤ 1 := (Finset.mem_filter.mp hvV₂').2
        -- Construct candidate pool Cand ⊆ H.A₁ with H.M < 24 * Cand.card
        have hCand_exists :
            ∃ Cand : Finset (Fin N),
              Cand ⊆ H.A₁ ∧
              H.M < 24 * Cand.card ∧
              (∀ y ∈ Cand, ∀ u ∈ dom, G.Adj v u → Γ.Adj y (pJ.toFun u)) := by
          rcases N₁.eq_empty_or_nonempty with hN₁empty | ⟨u₀, hu₀⟩
          · refine ⟨H.A₁, Finset.Subset.refl H.A₁, ?_, ?_⟩
            · have hA₁ne : H.A₁.Nonempty := Finset.card_pos.mp (by have := H.hA₁_lower; omega)
              obtain ⟨x₀, hx₀⟩ := hA₁ne
              have hint := H.hA₁_internal x₀ hx₀
              have hle := internalDeg_le_card Γ H.A₁ x₀
              omega
            · intro y _ u hu hadj
              rcases Finset.mem_union.mp hu with huV₁ | huJ
              · exfalso
                have : u ∈ N₁ := Finset.mem_inter.mpr
                  ⟨(SimpleGraph.mem_neighborFinset G v u).mpr hadj, huV₁⟩
                rw [hN₁empty] at this
                exact Finset.notMem_empty u this
              · exact (hv_no_J u huJ hadj).elim
          · have hN₁_eq : N₁ = {u₀} := by
              apply Finset.eq_singleton_iff_unique_mem.mpr
              refine ⟨hu₀, fun w hw => ?_⟩
              by_contra hne
              have h2 : ({w, u₀} : Finset V) ⊆ N₁ := by
                intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact hw
                · rw [Finset.mem_singleton.mp hx']; exact hu₀
              have hcard2 : ({w, u₀} : Finset V).card = 2 := Finset.card_pair hne
              have := Finset.card_le_card h2
              omega
            have hu₀dom : u₀ ∈ dom := Finset.mem_union_left J (Finset.mem_inter.mp hu₀).2
            let Cand : Finset (Fin N) := H.A₁.filter (fun y => Γ.Adj (pJ.toFun u₀) y)
            refine ⟨Cand, Finset.filter_subset _ H.A₁, ?_, ?_⟩
            · exact H.hA₁_internal (pJ.toFun u₀) (hpJA₁ u₀ hu₀dom)
            · intro y hy u hu hadj
              rcases Finset.mem_union.mp hu with huV₁ | huJ
              · have huN₁ : u ∈ N₁ := Finset.mem_inter.mpr
                  ⟨(SimpleGraph.mem_neighborFinset G v u).mpr hadj, huV₁⟩
                rw [hN₁_eq, Finset.mem_singleton] at huN₁
                subst huN₁
                exact ((Finset.mem_filter.mp hy).2).symm
              · exact (hv_no_J u huJ hadj).elim
        obtain ⟨Cand, hCand_sub, hCand_size, hCand_adj⟩ := hCand_exists
        -- Link partners of v through V₂_bridge ∪ V₃ (only V₃ can be adjacent to v ∈ V₂)
        let W₃ : Finset V := (G.neighborFinset v) ∩ V₃
        have hW₃_le2 : W₃.card ≤ 2 := by
          have hcv0 : c v ≠ 0 := by rw [hcv]; decide
          calc W₃.card
              ≤ (G.neighborFinset v).card := Finset.card_le_card Finset.inter_subset_left
            _ = G.degree v := SimpleGraph.card_neighborFinset_eq_degree G v
            _ ≤ 2 := hc_deg2 v hcv0
        let linkNbrs : Finset V := W₃.biUnion (fun z => (G.neighborFinset z) ∩ dom)
        have hlink_le2 : linkNbrs.card ≤ 2 := by
          have hper_z : ∀ z ∈ W₃, ((G.neighborFinset z) ∩ dom).card ≤ 1 := by
            intro z hz
            have hzV₃ : z ∈ V₃ := (Finset.mem_inter.mp hz).2
            have hcz0 : c z ≠ 0 := by rw [(Finset.mem_filter.mp hzV₃).2]; decide
            have hdegz : (G.neighborFinset z).card ≤ 2 := by
              rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hc_deg2 z hcz0
            have hv_in_nz : v ∈ G.neighborFinset z := by
              have := (Finset.mem_inter.mp hz).1
              rw [SimpleGraph.mem_neighborFinset] at this ⊢
              exact this.symm
            have hsub_er : (G.neighborFinset z) ∩ dom ⊆ (G.neighborFinset z).erase v := by
              intro u hu
              refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_inter.mp hu).1⟩
              rintro rfl
              exact hv_not_dom (Finset.mem_inter.mp hu).2
            have her := Finset.card_erase_of_mem hv_in_nz
            have hle := Finset.card_le_card hsub_er
            omega
          calc linkNbrs.card
              ≤ ∑ z ∈ W₃, ((G.neighborFinset z) ∩ dom).card := Finset.card_biUnion_le
            _ ≤ ∑ _z ∈ W₃, 1 := Finset.sum_le_sum hper_z
            _ = W₃.card := by simp
            _ ≤ 2 := hW₃_le2
        let used : Finset (Fin N) := dom.image pJ.toFun
        let badOf : V → Finset (Fin N) :=
          fun u => H.A₁.filter (fun y => isBad Γ n (pJ.toFun u) y)
        let forb : Finset (Fin N) := used ∪ linkNbrs.biUnion badOf
        have hdom_lt_n : dom.card < n := by
          rw [← hcardV]
          calc dom.card
              < (insert v dom).card := by rw [Finset.card_insert_of_notMem hv_not_dom]; omega
            _ ≤ Finset.univ.card := Finset.card_le_univ _
        have hbad_1000 : 1000 * (linkNbrs.biUnion badOf).card ≤ 2 * H.M := by
          calc 1000 * (linkNbrs.biUnion badOf).card
              ≤ 1000 * ∑ u ∈ linkNbrs, (badOf u).card :=
                Nat.mul_le_mul_left 1000 Finset.card_biUnion_le
            _ = ∑ u ∈ linkNbrs, 1000 * (badOf u).card := Finset.mul_sum _ _ _
            _ ≤ ∑ _u ∈ linkNbrs, H.M := by
                refine Finset.sum_le_sum fun u hu => ?_
                obtain ⟨z, _, huz⟩ := Finset.mem_biUnion.mp hu
                have hudom : u ∈ dom := (Finset.mem_inter.mp huz).2
                exact H.hA₁_bad (pJ.toFun u) (hpJA₁ u hudom)
            _ = linkNbrs.card * H.M := by simp
            _ ≤ 2 * H.M := Nat.mul_le_mul_right H.M hlink_le2
        have hforb_lt : forb.card < Cand.card := by
          have hunion : forb.card ≤ used.card + (linkNbrs.biUnion badOf).card :=
            Finset.card_union_le _ _
          have hused_le : used.card ≤ dom.card := Finset.card_image_le
          have hM_low := H.hM_lower
          nlinarith
        have havail_pos : 0 < (Cand \ forb).card := by
          have hsub := Finset.card_sdiff_add_card_inter Cand forb
          have hinter : (Cand ∩ forb).card ≤ forb.card :=
            Finset.card_le_card Finset.inter_subset_right
          omega
        obtain ⟨y, hy⟩ := Finset.card_pos.mp havail_pos
        have hyCand : y ∈ Cand := (Finset.mem_sdiff.mp hy).1
        have hyA₁ : y ∈ H.A₁ := hCand_sub hyCand
        have hy_not_forb : y ∉ forb := (Finset.mem_sdiff.mp hy).2
        have hy_not_used : y ∉ used := fun h => hy_not_forb (Finset.mem_union_left _ h)
        have hy_not_bad : y ∉ linkNbrs.biUnion badOf :=
          fun h => hy_not_forb (Finset.mem_union_right _ h)
        have hfresh : ∀ u ∈ dom, y ≠ pJ.toFun u := by
          intro u hu heq
          exact hy_not_used (Finset.mem_image.mpr ⟨u, hu, heq.symm⟩)
        have hadj : ∀ u ∈ dom, G.Adj v u → Γ.Adj y (pJ.toFun u) :=
          hCand_adj y hyCand
        let pIns := pJ.insertVertex hv_not_dom y hfresh hadj
        have hdom_eq : insert v dom = V₁ ∪ insert v J := by
          ext x; simp only [dom, Finset.mem_insert, Finset.mem_union]; tauto
        refine ⟨pIns.castDom hdom_eq, ?_, ?_⟩
        · intro u hu
          rw [← hdom_eq] at hu
          simp only [PartialCopy.castDom_toFun]
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · simp [pIns, hyA₁]
          · rw [PartialCopy.insertVertex_apply_of_mem _ _ _ _ _ hu']
            exact hpJA₁ u hu'
        · intro z hz u₁ hu₁ u₂ hu₂ hne
          rw [← hdom_eq] at hu₁ hu₂
          simp only [PartialCopy.castDom_toFun]
          have hz_not_adj_v_of_bridge : z ∈ V₂_bridge → ¬ G.Adj z v := by
            intro hzb hadjz
            have hcz : c z = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hzb).1).2
            exact hc_prop hadjz (hcz.trans hcv.symm)
          have hlink_mem : ∀ u ∈ dom, G.Adj z v → G.Adj z u → u ∈ linkNbrs := by
            intro u hudom hzv hzu
            have hzV₃ : z ∈ V₃ := by
              rcases Finset.mem_union.mp hz with hzb | hz3
              · exact (hz_not_adj_v_of_bridge hzb hzv).elim
              · exact hz3
            have hzW₃ : z ∈ W₃ := Finset.mem_inter.mpr
              ⟨(SimpleGraph.mem_neighborFinset G v z).mpr hzv.symm, hzV₃⟩
            exact Finset.mem_biUnion.mpr ⟨z, hzW₃,
              Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z u).mpr hzu, hudom⟩⟩
          have hu₁n : G.Adj z u₁ := (SimpleGraph.mem_neighborFinset G z u₁).mp (Finset.mem_inter.mp hu₁).1
          have hu₂n : G.Adj z u₂ := (SimpleGraph.mem_neighborFinset G z u₂).mp (Finset.mem_inter.mp hu₂).1
          rcases Finset.mem_insert.mp (Finset.mem_inter.mp hu₁).2 with rfl | hu₁' <;>
            rcases Finset.mem_insert.mp (Finset.mem_inter.mp hu₂).2 with rfl | hu₂'
          · exact (hne rfl).elim
          · simp only [pIns, PartialCopy.insertVertex_apply_self,
              PartialCopy.insertVertex_apply_of_mem _ _ _ _ _ hu₂']
            rw [isBad_symm]
            intro hbad
            apply hy_not_bad
            exact Finset.mem_biUnion.mpr
              ⟨u₂, hlink_mem u₂ hu₂' hu₁n hu₂n, Finset.mem_filter.mpr ⟨hyA₁, hbad⟩⟩
          · simp only [pIns, PartialCopy.insertVertex_apply_self,
              PartialCopy.insertVertex_apply_of_mem _ _ _ _ _ hu₁']
            intro hbad
            apply hy_not_bad
            exact Finset.mem_biUnion.mpr
              ⟨u₁, hlink_mem u₁ hu₁' hu₂n hu₁n, Finset.mem_filter.mpr ⟨hyA₁, hbad⟩⟩
          · simp only [pIns, PartialCopy.insertVertex_apply_of_mem _ _ _ _ _ hu₁',
              PartialCopy.insertVertex_apply_of_mem _ _ _ _ _ hu₂']
            exact hpJready z hz
              u₁ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu₁).1, hu₁'⟩)
              u₂ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu₂).1, hu₂'⟩)
              hne
  exact hstep V₂' (Finset.Subset.refl V₂')

/-!
### Stage 3: Greedy Completion of `V₂_bridge ∪ V₃` into `Fin N`
-/

theorem stage3_embed_rest {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {N n : ℕ} (_hn : 1 ≤ n) (hcardV : Fintype.card V = n) (hN : N = 524288 * n)
    (c : V → Fin 3)
    (hc_prop : ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v)
    (hc_deg2 : ∀ w : V, c w ≠ 0 → G.degree w ≤ 2)
    (Γ : SimpleGraph (Fin N)) [DecidableRel Γ.Adj]
    (H : DRCHierarchy Γ n)
    (p₂ : PartialCopy G Γ
      ((Finset.univ.filter (fun v => c v = 0)) ∪
        ((Finset.univ.filter (fun v => c v = 1)).filter
          (fun v => ((G.neighborFinset v) ∩ (Finset.univ.filter (fun w => c w = 0))).card ≤ 1))))
    (hp₂A₁ : ∀ u ∈ (Finset.univ.filter (fun v => c v = 0)) ∪
        ((Finset.univ.filter (fun v => c v = 1)).filter
          (fun v => ((G.neighborFinset v) ∩ (Finset.univ.filter (fun w => c w = 0))).card ≤ 1)),
      p₂.toFun u ∈ H.A₁)
    (hp₂ready : ∀ z ∈ ((Finset.univ.filter (fun v => c v = 1)).filter
          (fun v => 2 ≤ ((G.neighborFinset v) ∩ (Finset.univ.filter (fun w => c w = 0))).card)) ∪
          (Finset.univ.filter (fun v => c v = 2)),
      ∀ u₁ ∈ (G.neighborFinset z) ∩ ((Finset.univ.filter (fun v => c v = 0)) ∪
          ((Finset.univ.filter (fun v => c v = 1)).filter
            (fun v => ((G.neighborFinset v) ∩ (Finset.univ.filter (fun w => c w = 0))).card ≤ 1))),
      ∀ u₂ ∈ (G.neighborFinset z) ∩ ((Finset.univ.filter (fun v => c v = 0)) ∪
          ((Finset.univ.filter (fun v => c v = 1)).filter
            (fun v => ((G.neighborFinset v) ∩ (Finset.univ.filter (fun w => c w = 0))).card ≤ 1))),
      u₁ ≠ u₂ → ¬ isBad Γ n (p₂.toFun u₁) (p₂.toFun u₂)) :
    G.IsContained Γ := by
  let V₁ : Finset V := Finset.univ.filter (fun v => c v = 0)
  let V₂ : Finset V := Finset.univ.filter (fun v => c v = 1)
  let V₂' : Finset V := V₂.filter (fun v => ((G.neighborFinset v) ∩ V₁).card ≤ 1)
  let V₂_bridge : Finset V := V₂.filter (fun v => 2 ≤ ((G.neighborFinset v) ∩ V₁).card)
  let V₃ : Finset V := Finset.univ.filter (fun v => c v = 2)
  let base : Finset V := V₁ ∪ V₂'
  let R₃ : Finset V := V₂_bridge ∪ V₃
  -- Every vertex in V₂_bridge has all its G-neighbours inside V₁
  have hbridge_nbrs : ∀ z ∈ V₂_bridge, G.neighborFinset z ⊆ V₁ := by
    intro z hz
    have hzV₂ : z ∈ V₂ := (Finset.mem_filter.mp hz).1
    have hcz0 : c z ≠ 0 := by rw [(Finset.mem_filter.mp hzV₂).2]; decide
    have hge2 : 2 ≤ ((G.neighborFinset z) ∩ V₁).card := (Finset.mem_filter.mp hz).2
    have hle2 : (G.neighborFinset z).card ≤ 2 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hc_deg2 z hcz0
    have heq : (G.neighborFinset z) ∩ V₁ = G.neighborFinset z :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (le_trans hle2 hge2)
    rw [← heq]
    exact Finset.inter_subset_right
  -- R₃ is an independent set in G
  have hindR₃ : ∀ z₁ ∈ R₃, ∀ z₂ ∈ R₃, ¬ G.Adj z₁ z₂ := by
    intro z₁ hz₁ z₂ hz₂ hadj
    rcases Finset.mem_union.mp hz₁ with hb₁ | h3₁ <;>
      rcases Finset.mem_union.mp hz₂ with hb₂ | h3₂
    · have c1 : c z₁ = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hb₁).1).2
      have c2 : c z₂ = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hb₂).1).2
      exact hc_prop hadj (c1.trans c2.symm)
    · have hz₂V₁ : z₂ ∈ V₁ := hbridge_nbrs z₁ hb₁
        ((SimpleGraph.mem_neighborFinset G z₁ z₂).mpr hadj)
      have c0 : c z₂ = 0 := (Finset.mem_filter.mp hz₂V₁).2
      have c2 : c z₂ = 2 := (Finset.mem_filter.mp h3₂).2
      have : (0 : Fin 3) = 2 := c0.symm.trans c2
      revert this; decide
    · have hz₁V₁ : z₁ ∈ V₁ := hbridge_nbrs z₂ hb₂
        ((SimpleGraph.mem_neighborFinset G z₂ z₁).mpr hadj.symm)
      have c0 : c z₁ = 0 := (Finset.mem_filter.mp hz₁V₁).2
      have c2 : c z₁ = 2 := (Finset.mem_filter.mp h3₁).2
      have : (0 : Fin 3) = 2 := c0.symm.trans c2
      revert this; decide
    · have c1 : c z₁ = 2 := (Finset.mem_filter.mp h3₁).2
      have c2 : c z₂ = 2 := (Finset.mem_filter.mp h3₂).2
      exact hc_prop hadj (c1.trans c2.symm)
  have hdisj_base_R₃ : Disjoint base R₃ := by
    rw [Finset.disjoint_left]
    intro v hvbase hvR₃
    rcases Finset.mem_union.mp hvbase with hv1 | hv2' <;>
      rcases Finset.mem_union.mp hvR₃ with hvb | hv3
    · have c0 : c v = 0 := (Finset.mem_filter.mp hv1).2
      have c1 : c v = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hvb).1).2
      have : (0 : Fin 3) = 1 := c0.symm.trans c1
      revert this; decide
    · have c0 : c v = 0 := (Finset.mem_filter.mp hv1).2
      have c2 : c v = 2 := (Finset.mem_filter.mp hv3).2
      have : (0 : Fin 3) = 2 := c0.symm.trans c2
      revert this; decide
    · have hle1 : ((G.neighborFinset v) ∩ V₁).card ≤ 1 := (Finset.mem_filter.mp hv2').2
      have hge2 : 2 ≤ ((G.neighborFinset v) ∩ V₁).card := (Finset.mem_filter.mp hvb).2
      omega
    · have c1 : c v = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv2').1).2
      have c2 : c v = 2 := (Finset.mem_filter.mp hv3).2
      have : (1 : Fin 3) = 2 := c1.symm.trans c2
      revert this; decide
  have hstep :
      ∀ (K : Finset V), K ⊆ R₃ →
        ∃ pK : PartialCopy G Γ (base ∪ K),
          ∀ u ∈ base, pK.toFun u = p₂.toFun u := by
    intro K
    induction K using Finset.induction_on with
    | empty =>
        intro _
        exact ⟨p₂.castDom (Finset.union_empty base).symm, fun _ _ => rfl⟩
    | @insert z K hzK ih =>
        intro hKR₃
        have hzR₃ : z ∈ R₃ := hKR₃ (Finset.mem_insert_self z K)
        have hKsub : K ⊆ R₃ := le_trans (Finset.subset_insert z K) hKR₃
        obtain ⟨pK, hpKeq⟩ := ih hKsub
        have hz_not_base : z ∉ base := Finset.disjoint_right.mp hdisj_base_R₃ hzR₃
        have hz_not_dom : z ∉ base ∪ K := by simp [Finset.mem_union, hz_not_base, hzK]
        let T : Finset V := (G.neighborFinset z) ∩ base
        have hcz0 : c z ≠ 0 := by
          rcases Finset.mem_union.mp hzR₃ with hzb | hz3
          · rw [(Finset.mem_filter.mp (Finset.mem_filter.mp hzb).1).2]; decide
          · rw [(Finset.mem_filter.mp hz3).2]; decide
        have hT_le2 : T.card ≤ 2 := by
          calc T.card
              ≤ (G.neighborFinset z).card := Finset.card_le_card Finset.inter_subset_left
            _ = G.degree z := SimpleGraph.card_neighborFinset_eq_degree G z
            _ ≤ 2 := hc_deg2 z hcz0
        -- Build candidate Pool ⊆ Finset.univ with n ≤ Pool.card
        have hPool_exists :
            ∃ Pool : Finset (Fin N),
              n ≤ Pool.card ∧
              (∀ y ∈ Pool, ∀ u ∈ T, Γ.Adj y (p₂.toFun u)) := by
          rcases T.eq_empty_or_nonempty with hT0 | ⟨u₁, hu₁⟩
          · refine ⟨Finset.univ, ?_, ?_⟩
            · simp only [Finset.card_univ, Fintype.card_fin]; omega
            · intro y _ u hu; rw [hT0] at hu; exact (Finset.notMem_empty u hu).elim
          · rcases (T.erase u₁).eq_empty_or_nonempty with hT1 | ⟨u₂, hu₂⟩
            · refine ⟨Γ.neighborFinset (p₂.toFun u₁), ?_, ?_⟩
              · rw [SimpleGraph.card_neighborFinset_eq_degree]
                exact H.hA₁_deg (p₂.toFun u₁) (hp₂A₁ u₁ (Finset.mem_inter.mp hu₁).2)
              · intro y hy u hu
                by_cases huu₁ : u = u₁
                · subst huu₁
                  exact ((SimpleGraph.mem_neighborFinset Γ (p₂.toFun u) y).mp hy).symm
                · exfalso
                  have : u ∈ T.erase u₁ := Finset.mem_erase.mpr ⟨huu₁, hu⟩
                  rw [hT1] at this
                  exact Finset.notMem_empty u this
            · have hu₂ne : u₂ ≠ u₁ := (Finset.mem_erase.mp hu₂).1
              have hu₂T : u₂ ∈ T := (Finset.mem_erase.mp hu₂).2
              let Pool : Finset (Fin N) :=
                (Γ.neighborFinset (p₂.toFun u₁)) ∩ (Γ.neighborFinset (p₂.toFun u₂))
              refine ⟨Pool, ?_, ?_⟩
              · have hnotbad := hp₂ready z hzR₃ u₁ hu₁ u₂ hu₂T hu₂ne.symm
                unfold isBad at hnotbad
                dsimp [Pool]
                omega
              · intro y hy u hu
                by_cases huu₁ : u = u₁
                · subst huu₁
                  exact ((SimpleGraph.mem_neighborFinset Γ (p₂.toFun u) y).mp
                    (Finset.mem_inter.mp hy).1).symm
                · by_cases huu₂ : u = u₂
                  · subst huu₂
                    exact ((SimpleGraph.mem_neighborFinset Γ (p₂.toFun u) y).mp
                      (Finset.mem_inter.mp hy).2).symm
                  · exfalso
                    have hmem2 : u ∈ (T.erase u₁).erase u₂ :=
                      Finset.mem_erase.mpr ⟨huu₂, Finset.mem_erase.mpr ⟨huu₁, hu⟩⟩
                    have hpos2 : 1 ≤ ((T.erase u₁).erase u₂).card :=
                      Finset.card_pos.mpr ⟨u, hmem2⟩
                    have hc1 := Finset.card_erase_of_mem hu₁
                    have hc2 := Finset.card_erase_of_mem hu₂
                    omega
        obtain ⟨Pool, hPool_card, hPool_adj⟩ := hPool_exists
        let used : Finset (Fin N) := (base ∪ K).image pK.toFun
        have hdom_lt_n : (base ∪ K).card < n := by
          rw [← hcardV]
          calc (base ∪ K).card
              < (insert z (base ∪ K)).card := by rw [Finset.card_insert_of_notMem hz_not_dom]; omega
            _ ≤ Finset.univ.card := Finset.card_le_univ _
        have hused_lt : used.card < Pool.card :=
          lt_of_le_of_lt Finset.card_image_le (lt_of_lt_of_le hdom_lt_n hPool_card)
        have havail : 0 < (Pool \ used).card := by
          have hsub := Finset.card_sdiff_add_card_inter Pool used
          have hinter : (Pool ∩ used).card ≤ used.card :=
            Finset.card_le_card Finset.inter_subset_right
          omega
        obtain ⟨y, hy⟩ := Finset.card_pos.mp havail
        have hyPool : y ∈ Pool := (Finset.mem_sdiff.mp hy).1
        have hy_not_used : y ∉ used := (Finset.mem_sdiff.mp hy).2
        have hfresh : ∀ u ∈ base ∪ K, y ≠ pK.toFun u := by
          intro u hu heq
          exact hy_not_used (Finset.mem_image.mpr ⟨u, hu, heq.symm⟩)
        have hadj : ∀ u ∈ base ∪ K, G.Adj z u → Γ.Adj y (pK.toFun u) := by
          intro u hu hadj
          rcases Finset.mem_union.mp hu with hubase | huK
          · rw [hpKeq u hubase]
            exact hPool_adj y hyPool u
              (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z u).mpr hadj, hubase⟩)
          · exact (hindR₃ z hzR₃ u (hKsub huK) hadj).elim
        let pIns := pK.insertVertex hz_not_dom y hfresh hadj
        have hdom_eq : insert z (base ∪ K) = base ∪ insert z K := by
          ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto
        refine ⟨pIns.castDom hdom_eq, ?_⟩
        intro u hubase
        simp only [PartialCopy.castDom_toFun]
        have hu' : u ∈ base ∪ K := Finset.mem_union_left K hubase
        rw [PartialCopy.insertVertex_apply_of_mem _ _ _ _ _ hu']
        exact hpKeq u hubase
  obtain ⟨pFull, _⟩ := hstep R₃ (Finset.Subset.refl R₃)
  have huniv : base ∪ R₃ = Finset.univ := by
    ext v
    simp only [base, R₃, V₁, V₂', V₂_bridge, V₂, V₃, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    have hval : (c v).val < 3 := (c v).isLt
    have h0 : c v = 0 ↔ (c v).val = 0 := Fin.ext_iff
    have h1 : c v = 1 ↔ (c v).val = 1 := Fin.ext_iff
    have h2 : c v = 2 ↔ (c v).val = 2 := Fin.ext_iff
    rw [h0, h1, h2]
    omega
  exact (pFull.castDom huniv).toIsContained

/-!
### Main Assembly: Quantitative Explicit Linear Bound (`C = 524288`) & Erdős Problem #800
-/

/-- **Quantitative Explicit-Constant Linear Ramsey Bound (`R(G) ≤ 524288 * n`):**
Every `n`-vertex simple graph `G` with no two adjacent vertices of degree `≥ 3` satisfies
`diagonalGraphRamsey G ≤ 524288 * n` (where `524288 = 2 ^ 19` is derived by this formalization's
quantitative implementation of Alon's 1994 method). -/
theorem alon_1994_explicit :
    ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n →
      (∀ u v, G.Adj u v → ¬(3 ≤ G.degree u ∧ 3 ≤ G.degree v)) →
      diagonalGraphRamsey G ≤ 524288 * n := by
  intro n V _ G _ hcardV hno3
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [diagonalGraphRamsey_eq_zero_of_card_eq_zero G hcardV]
  · have hn1 : 1 ≤ n := hn_pos
    let N : ℕ := 524288 * n
    apply diagonalGraphRamsey_le_of_forall G N
    intro R
    have hN2 : 2 ≤ N := by dsimp [N]; omega
    obtain ⟨Γ, _, Vstar, hΓchoice, hVstar_card, hVstar_deg⟩ :=
      exists_majority_color_high_degree_pool hN2 R
    have hdichot : G.IsContained Γ ∨ G.IsContained Γᶜ := by
      by_cases hcompl : G.IsContained Γᶜ
      · exact Or.inr hcompl
      · left
        let H : DRCHierarchy Γ n :=
          buildDRCHierarchy G hno3 hn1 hcardV rfl Γ Vstar hVstar_card hVstar_deg hcompl
        obtain ⟨c, hc_prop, hc_deg2⟩ := exists_three_coloring_erdos800 G hno3
        obtain ⟨p₁, hp₁A₁, hp₁good⟩ :=
          stage1_embed_V1 G hn1 hcardV rfl c hc_prop hc_deg2 Γ H
        obtain ⟨p₂, hp₂A₁, hp₂ready⟩ :=
          stage2_embed_V2prime G hn1 hcardV c hc_prop hc_deg2 Γ H p₁ hp₁A₁ hp₁good
        exact stage3_embed_rest G hn1 hcardV rfl c hc_prop hc_deg2 Γ H p₂ hp₂A₁ hp₂ready
    rcases hΓchoice with rfl | rfl
    · exact hdichot
    · rcases hdichot with h1 | h2
      · exact Or.inr h1
      · rw [compl_compl] at h2
        exact Or.inl h2

/-- **Erdős Problem #800 (Burr–Erdős 1975 / Alon 1994):**
There exists an absolute constant `C > 0` such that every `n`-vertex simple graph `G` with no two
adjacent vertices of degree `≥ 3` satisfies `(diagonalGraphRamsey G : ℝ) ≤ C * n`. -/
theorem erdos_800 :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n →
      (∀ u v, G.Adj u v → ¬(3 ≤ G.degree u ∧ 3 ≤ G.degree v)) →
      (diagonalGraphRamsey G : ℝ) ≤ C * n := by
  refine ⟨(524288 : ℝ), by norm_num, ?_⟩
  intro n V _ G _ hcardV hno3
  have hnat := alon_1994_explicit n V G hcardV hno3
  exact_mod_cast hnat

#print axioms erdos_800
-- 'Erdos800.erdos_800' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos800
