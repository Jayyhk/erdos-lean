import Mathlib

namespace Erdos720

/-
# Erdős Problem 720

Let $\hat{R}(G)$ denote the size Ramsey number, the minimal number of edges $m$ such that there is a
graph $H$ with $m$ edges such that in any $2$-colouring of the edges of $H$ there is a monochromatic
copy of $G$.

Is it true that, if $P_n$ is the path of length $n$, then
\[\hat{R}(P_n)/n\to \infty\]
and
\[\hat{R}(P_n)/n^2 \to 0?\]
Is it true that, if $C_n$ is the cycle with $n$ edges, then
\[\hat{R}(C_n) =o(n^2)?\]

Beck showed that $\hat{R}(P_n) \ll n$ and $\hat{R}(C_n) \ll n$, so the answer to the first question
is **no** and to the other two **yes**: `erdos_720` proves that $\hat{R}(P_n)/n \not\to \infty$,
that $\hat{R}(P_n)/n^2 \to 0$ and $\hat{R}(C_n)/n^2 \to 0$, and explicit linear bounds for large
$n$.

Formalised in `plby/lean-proofs` (`src/latest/ErdosProblems/Erdos720.lean`), with Codex and GPT-5.6
Sol as formal authors; the 23 modules forming its import closure are flattened here in dependency
order, with the upstream trust-base print lines and trailing `alias` removed. No mathematical
content is changed.
-/
/-! ### Upstream module `Util/Ramsey.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Finite Ramsey theory utilities

This file contains the finite two-color Ramsey definitions and elementary bounds shared by
multiple developments.
-/

open _root_.Finset

noncomputable section

section
open _root_.SimpleGraph

open _root_.SimpleGraph in
theorem _root_.SimpleGraph.IndepSetFree.comap {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β} {n : ℕ}
    (f : H ↪g G) : G.IndepSetFree n → H.IndepSetFree n := by
  intro h
  rw [← cliqueFree_compl] at h ⊢
  exact CliqueFree.comap
    (((Embedding.complEquiv (G := H) (H := G)).toFun f).isContained) h

open _root_.SimpleGraph in
def _root_.SimpleGraph.Iso.compl {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (e : G ≃g H) : Gᶜ ≃g Hᶜ where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro v w
    by_cases hvw : v = w
    · subst hvw
      simp
    · simpa [compl_adj, hvw, e.injective.ne_iff] using
        not_congr (e.map_adj_iff (v := v) (w := w))

open _root_.SimpleGraph in
theorem _root_.SimpleGraph.Iso.cliqueFree_iff {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β} {n : ℕ}
    (e : G ≃g H) : G.CliqueFree n ↔ H.CliqueFree n := by
  constructor
  · intro h
    exact CliqueFree.comap e.symm.toEmbedding.isContained h
  · intro h
    exact CliqueFree.comap e.toEmbedding.isContained h

open _root_.SimpleGraph in
theorem _root_.SimpleGraph.Iso.indepSetFree_iff {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β} {n : ℕ}
    (e : G ≃g H) : G.IndepSetFree n ↔ H.IndepSetFree n := by
  simpa [indepSetFree_compl] using
    (Iso.cliqueFree_iff (n := n) (e := Iso.compl e))

end

namespace Ramsey

/--
The Ramsey property on `n` vertices: every finite simple graph on `n` vertices contains
either a `k`-clique or an independent set of size `l`.
-/
def RamseyProperty (k l n : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ G.IndepSetFree l)

lemma ramseyProperty_of_card {k l n : ℕ} {α : Type*} [Fintype α]
    (hcard : Fintype.card α = n) (hprop : RamseyProperty k l n) :
    ∀ G : SimpleGraph α, ¬ (G.CliqueFree k ∧ G.IndepSetFree l) := by
  intro G hbad
  let H : SimpleGraph (Fin n) := G.overFin hcard
  let e : G ≃g H := SimpleGraph.overFinIso (G := G) hcard
  have hcf : H.CliqueFree k := hbad.1.comap e.symm.toEmbedding.isContained
  have hcfCompl : Hᶜ.CliqueFree l := by
    have hGCompl : Gᶜ.CliqueFree l := by
      simpa [SimpleGraph.cliqueFree_compl] using hbad.2
    exact hGCompl.comap
      (((SimpleGraph.Embedding.complEquiv (G := H) (H := G)).toFun e.symm.toEmbedding).isContained)
  have hif : H.IndepSetFree l := by
    simpa [SimpleGraph.cliqueFree_compl] using hcfCompl
  exact hprop H ⟨hcf, hif⟩

lemma ramseyProperty_mono {k l n m : ℕ} (hnm : n ≤ m) :
    RamseyProperty k l n → RamseyProperty k l m := by
  intro h G hbad
  let f : Fin n ↪ Fin m := Fin.castLEEmb hnm
  have hcf : (G.comap f).CliqueFree k :=
    hbad.1.comap (SimpleGraph.Embedding.comap f G).isContained
  have hif : (G.comap f).IndepSetFree l :=
    SimpleGraph.IndepSetFree.comap (SimpleGraph.Embedding.comap f G) hbad.2
  exact h (G.comap f) ⟨hcf, hif⟩

/-- Finite Ramsey's theorem, packaged as the existence of a size satisfying `RamseyProperty`. -/
theorem ramseyProperty_exists (k l : ℕ) : ∃ n, RamseyProperty k l n := by
  revert l
  induction k with
  | zero =>
      intro l
      refine ⟨0, ?_⟩
      intro G hbad
      simpa using hbad.1
  | succ k ih =>
      intro l
      induction l with
      | zero =>
          refine ⟨0, ?_⟩
          intro G hbad
          exact hbad.2 ∅ (by simp [SimpleGraph.isNIndepSet_iff])
      | succ l ihl =>
          rcases ih (l + 1) with ⟨m, hm⟩
          rcases ihl with ⟨n, hn⟩
          refine ⟨m + n + 1, ?_⟩
          intro G hbad
          classical
          let v : Fin (m + n + 1) := 0
          by_cases hdeg : m ≤ G.degree v
          · let H : SimpleGraph (G.neighborSet v) := G.induce (G.neighborSet v)
            have hprop : RamseyProperty k (l + 1) (G.degree v) := ramseyProperty_mono hdeg hm
            have hcf : H.CliqueFree k := by
              intro t ht
              let t' : Finset (Fin (m + n + 1)) :=
                Finset.map ⟨Subtype.val, Subtype.val_injective⟩ t
              have htInd :
                  (((⊤ : SimpleGraph.Subgraph G).induce (G.neighborSet v)).coe).IsNClique k t := by
                rw [← SimpleGraph.induce_eq_coe_induce_top]
                exact ht
              have ht' : G.IsNClique k t' := by
                simpa [H, t'] using
                  (SimpleGraph.IsNClique.of_induce
                    (S := (⊤ : SimpleGraph.Subgraph G)) (F := G.neighborSet v) (cc := htInd))
              have hvt : ∀ b ∈ t', G.Adj v b := by
                intro b hb
                rcases Finset.mem_map.mp hb with ⟨x, hx, rfl⟩
                exact x.property
              exact hbad.1 _ (ht'.insert hvt)
            have hif : H.IndepSetFree (l + 1) := by
              exact SimpleGraph.IndepSetFree.comap
                (SimpleGraph.Embedding.induce (G := G) (s := G.neighborSet v)) hbad.2
            exact ramseyProperty_of_card (G.card_neighborSet_eq_degree v) hprop H ⟨hcf, hif⟩
          · let H : SimpleGraph (Gᶜ.neighborSet v) := G.induce (Gᶜ.neighborSet v)
            have hcompdeg : n ≤ Gᶜ.degree v := by
              rw [G.degree_compl (v := v), Fintype.card_fin]
              omega
            have hprop : RamseyProperty (k + 1) l (Gᶜ.degree v) :=
              ramseyProperty_mono hcompdeg hn
            have hcf : H.CliqueFree (k + 1) := by
              exact hbad.1.comap
                (SimpleGraph.Embedding.induce (G := G) (s := Gᶜ.neighborSet v)).isContained
            have hif : H.IndepSetFree l := by
              intro t ht
              let t' : Finset (Fin (m + n + 1)) :=
                Finset.map ⟨Subtype.val, Subtype.val_injective⟩ t
              have htInd :
                  (((⊤ : SimpleGraph.Subgraph G).induce
                    (Gᶜ.neighborSet v)).coe).IsNIndepSet l t := by
                rw [← SimpleGraph.induce_eq_coe_induce_top]
                exact ht
              have ht' : G.IsNIndepSet l t' := by
                simpa [H, t'] using
                  (SimpleGraph.isNIndepSet_induce
                    (G := G) (F := Gᶜ.neighborSet v) (s := t) (n := l)).1 htInd
              have ht'compl : Gᶜ.IsNClique l t' := by
                simpa using ht'
              have hvt : ∀ b ∈ t', Gᶜ.Adj v b := by
                intro b hb
                rcases Finset.mem_map.mp hb with ⟨x, hx, rfl⟩
                exact x.property
              have ht'' : G.IsNIndepSet (l + 1) (insert v t') := by
                simpa using ht'compl.insert hvt
              exact hbad.2 _ ht''
            exact ramseyProperty_of_card (Gᶜ.card_neighborSet_eq_degree v) hprop H ⟨hcf, hif⟩

/-- The off-diagonal Ramsey number `R(k, l)`. -/
def ramseyNumber (k l : ℕ) : ℕ :=
  by
    classical
    exact Nat.find (ramseyProperty_exists k l)

lemma ramseyNumber_spec (k l : ℕ) : RamseyProperty k l (ramseyNumber k l) :=
  by
    classical
    exact Nat.find_spec (ramseyProperty_exists k l)

lemma ramseyProperty_one_left (l : ℕ) : RamseyProperty 1 l 1 := by
  intro G hbad
  simpa [SimpleGraph.cliqueFree_one] using hbad.1

lemma ramseyProperty_mono_vertices {k l n m : ℕ} (hnm : n ≤ m) :
    RamseyProperty k l n → RamseyProperty k l m := by
  intro h G hbad
  let f : Fin n ↪ Fin m := Fin.castLEEmb hnm
  have hcf : (G.comap f).CliqueFree k :=
    hbad.1.comap (SimpleGraph.Embedding.comap f G).isContained
  have hif : (G.comap f).IndepSetFree l :=
    SimpleGraph.IndepSetFree.comap (SimpleGraph.Embedding.comap f G) hbad.2
  exact h (G.comap f) ⟨hcf, hif⟩

lemma ramseyNumber_le_of_property {k l n : ℕ} (hn : RamseyProperty k l n) :
    ramseyNumber k l ≤ n := by
  classical
  exact Nat.find_min' (ramseyProperty_exists k l) hn

lemma ramseyProperty_of_ramseyNumber_le {k l n : ℕ} (hn : ramseyNumber k l ≤ n) :
    RamseyProperty k l n :=
  ramseyProperty_mono_vertices hn (ramseyNumber_spec k l)

lemma ramseyProperty_zero_right (k : ℕ) : RamseyProperty k 0 0 := by
  intro G hbad
  have hnil : G.IsNIndepSet 0 (∅ : Finset (Fin 0)) := by
    simp [SimpleGraph.isNIndepSet_iff]
  exact hbad.2 _ hnil

lemma ramseyNumber_zero_right (k : ℕ) : ramseyNumber k 0 = 0 := by
  exact le_antisymm (ramseyNumber_le_of_property (ramseyProperty_zero_right k)) (Nat.zero_le _)

lemma ramseyNumber_pos {u m : ℕ} (hu : 1 ≤ u) (hm : 1 ≤ m) : 0 < ramseyNumber u m := by
  by_contra hpos
  have hz : ramseyNumber u m = 0 := Nat.eq_zero_of_not_pos hpos
  have hprop : RamseyProperty u m 0 := by
    simpa [hz] using ramseyNumber_spec u m
  let G : SimpleGraph (Fin 0) := ⊥
  have hcf : G.CliqueFree u := by
    have hcard : Fintype.card (Fin 0) < u := by
      simpa [Fintype.card_fin] using (Nat.succ_le_iff.mp hu)
    exact SimpleGraph.cliqueFree_of_card_lt (G := G) hcard
  have hif : G.IndepSetFree m := by
    rw [← SimpleGraph.cliqueFree_compl]
    have hcard : Fintype.card (Fin 0) < m := by
      simpa [Fintype.card_fin] using (Nat.succ_le_iff.mp hm)
    exact SimpleGraph.cliqueFree_of_card_lt (G := Gᶜ) hcard
  exact hprop G ⟨hcf, hif⟩

lemma ramseyProperty_one_right (k : ℕ) : RamseyProperty k 1 1 := by
  intro G hbad
  have hs : G.IsNIndepSet 1 (Finset.univ : Finset (Fin 1)) := by
    refine ⟨?_, by simp⟩
    simp [SimpleGraph.isIndepSet_iff]
  exact hbad.2 _ hs

lemma ramseyProperty_succ_succ_of_sum {k l m n : ℕ}
    (hm : RamseyProperty k (l + 1) m)
    (hn : RamseyProperty (k + 1) l n)
    (hpos : 0 < m + n) :
    RamseyProperty (k + 1) (l + 1) (m + n) := by
  intro G hbad
  classical
  let v : Fin (m + n) := ⟨0, hpos⟩
  by_cases hdeg : m ≤ G.degree v
  · let H : SimpleGraph (G.neighborSet v) := G.induce (G.neighborSet v)
    have hprop : RamseyProperty k (l + 1) (G.degree v) := ramseyProperty_mono hdeg hm
    have hcf : H.CliqueFree k := by
      intro t ht
      let t' : Finset (Fin (m + n)) := Finset.map ⟨Subtype.val, Subtype.val_injective⟩ t
      have htInd :
          (((⊤ : SimpleGraph.Subgraph G).induce (G.neighborSet v)).coe).IsNClique k t := by
        rw [← SimpleGraph.induce_eq_coe_induce_top]
        exact ht
      have ht' : G.IsNClique k t' := by
        simpa [H, t'] using
          (SimpleGraph.IsNClique.of_induce
            (S := (⊤ : SimpleGraph.Subgraph G)) (F := G.neighborSet v) (cc := htInd))
      have hvt : ∀ b ∈ t', G.Adj v b := by
        intro b hb
        rcases Finset.mem_map.mp hb with ⟨x, hx, rfl⟩
        exact x.property
      exact hbad.1 _ (ht'.insert hvt)
    have hif : H.IndepSetFree (l + 1) := by
      exact SimpleGraph.IndepSetFree.comap
        (SimpleGraph.Embedding.induce (G := G) (s := G.neighborSet v)) hbad.2
    exact ramseyProperty_of_card (G.card_neighborSet_eq_degree v) hprop H ⟨hcf, hif⟩
  · let H : SimpleGraph (Gᶜ.neighborSet v) := G.induce (Gᶜ.neighborSet v)
    have hcompdeg : n ≤ Gᶜ.degree v := by
      rw [G.degree_compl (v := v), Fintype.card_fin]
      omega
    have hprop : RamseyProperty (k + 1) l (Gᶜ.degree v) := ramseyProperty_mono hcompdeg hn
    have hcf : H.CliqueFree (k + 1) := by
      exact hbad.1.comap
        (SimpleGraph.Embedding.induce (G := G) (s := Gᶜ.neighborSet v)).isContained
    have hif : H.IndepSetFree l := by
      intro t ht
      let t' : Finset (Fin (m + n)) := Finset.map ⟨Subtype.val, Subtype.val_injective⟩ t
      have htInd :
          (((⊤ : SimpleGraph.Subgraph G).induce
            (Gᶜ.neighborSet v)).coe).IsNIndepSet l t := by
        rw [← SimpleGraph.induce_eq_coe_induce_top]
        exact ht
      have ht' : G.IsNIndepSet l t' := by
        simpa [H, t'] using
          (SimpleGraph.isNIndepSet_induce
            (G := G) (F := Gᶜ.neighborSet v) (s := t) (n := l)).1 htInd
      have ht'compl : Gᶜ.IsNClique l t' := by
        simpa using ht'
      have hvt : ∀ b ∈ t', Gᶜ.Adj v b := by
        intro b hb
        rcases Finset.mem_map.mp hb with ⟨x, hx, rfl⟩
        exact x.property
      have ht'' : G.IsNIndepSet (l + 1) (insert v t') := by
        simpa using ht'compl.insert hvt
      exact hbad.2 _ ht''
    exact ramseyProperty_of_card (Gᶜ.card_neighborSet_eq_degree v) hprop H ⟨hcf, hif⟩

lemma ramseyNumber_recurrence (u m : ℕ) (hu : 1 ≤ u) :
    ramseyNumber (u + 1) (m + 1) ≤ ramseyNumber u (m + 1) + ramseyNumber (u + 1) m := by
  apply ramseyNumber_le_of_property
  have hpos : 0 < ramseyNumber u (m + 1) + ramseyNumber (u + 1) m := by
    exact Nat.add_pos_left (ramseyNumber_pos hu (by omega)) _
  exact ramseyProperty_succ_succ_of_sum
    (ramseyNumber_spec u (m + 1))
    (ramseyNumber_spec (u + 1) m)
    hpos

lemma ramseyNumber_le_choose (u : ℕ) :
    ∀ m, ramseyNumber (u + 1) m ≤ Nat.choose (u + m - 1) u := by
  induction u with
  | zero =>
      intro m
      cases m with
      | zero =>
          simp [ramseyNumber_zero_right]
      | succ m =>
          have hle : ramseyNumber 1 (m + 1) ≤ 1 := by
            exact ramseyNumber_le_of_property (ramseyProperty_one_left (m + 1))
          simpa using hle
  | succ u ihu =>
      intro m
      induction m with
      | zero =>
          rw [ramseyNumber_zero_right]
          simp
      | succ m ihm =>
          have hrec : ramseyNumber (u + 2) (m + 1) ≤
              ramseyNumber (u + 1) (m + 1) + ramseyNumber (u + 2) m := by
            exact ramseyNumber_recurrence (u + 1) m (by omega)
          have hleft : ramseyNumber (u + 1) (m + 1) ≤ Nat.choose (u + m) u := by
            simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ihu (m + 1)
          have hright : ramseyNumber (u + 2) m ≤ Nat.choose (u + m) (u + 1) := by
            simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ihm
          calc
            ramseyNumber (u + 2) (m + 1)
                ≤ ramseyNumber (u + 1) (m + 1) + ramseyNumber (u + 2) m := hrec
            _ ≤ Nat.choose (u + m) u + Nat.choose (u + m) (u + 1) := by
              exact Nat.add_le_add hleft hright
            _ = Nat.choose (u + m + 1) (u + 1) := by
              rw [Nat.choose_succ_succ' (u + m) u]
            _ = Nat.choose (u + 1 + (m + 1) - 1) (u + 1) := by
              simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

end Ramsey

end
end

/-! ### Upstream module `ErdosProblems/Erdos720/Foundation.lean` -/

section
/-! Foundational size-Ramsey definitions for Erdős Problem 720. -/

open _root_.Finset
open scoped _root_.SimpleGraph

noncomputable section

section

open _root_.SimpleGraph

/-- A host graph arrows a target graph if every red/blue edge-colouring
of the host contains a monochromatic copy of the target. -/
def Arrows {V W : Type*} (H : SimpleGraph V) (F : SimpleGraph W) : Prop :=
  ∀ R : SimpleGraph V, R ≤ H → F ⊑ R ∨ F ⊑ H \ R

/-- There is a finite host with exactly `m` edges which arrows `F`. -/
def IsSizeRamseyWitness {W : Type*} (F : SimpleGraph W) (m : ℕ) : Prop :=
  ∃ N : ℕ, ∃ H : SimpleGraph (Fin N), Nat.card H.edgeSet = m ∧ Arrows H F

lemma exists_sizeRamseyWitness {W : Type*} [Finite W] (F : SimpleGraph W) :
    ∃ m, IsSizeRamseyWitness F m := by
  classical
  let := Fintype.ofFinite W
  let k := Fintype.card W
  let N := Ramsey.ramseyNumber k k
  let H : SimpleGraph (Fin N) := ⊤
  have hFtop : F ⊑ (⊤ : SimpleGraph (Fin k)) := by
    let e : W ≃ Fin k := Fintype.equivFin W
    refine ⟨⟨⟨e, ?_⟩, e.injective⟩⟩
    intro a b hab
    simpa using hab.ne
  refine ⟨Nat.card H.edgeSet, N, H, rfl, ?_⟩
  intro R hRH
  have hRamsey : ¬ (R.CliqueFree k ∧ R.IndepSetFree k) :=
    Ramsey.ramseyNumber_spec k k R
  rcases not_and_or.mp hRamsey with hClique | hIndep
  · left
    have htop : (⊤ : SimpleGraph (Fin k)) ⊑ R := by
      rw [SimpleGraph.cliqueFree_iff] at hClique
      exact not_isEmpty_iff.mp hClique
    exact hFtop.trans htop
  · right
    have htop : (⊤ : SimpleGraph (Fin k)) ⊑ Rᶜ := by
      rw [← SimpleGraph.cliqueFree_compl, SimpleGraph.cliqueFree_iff] at hIndep
      exact not_isEmpty_iff.mp hIndep
    have hF : F ⊑ Rᶜ := hFtop.trans htop
    simpa [H] using hF

/-- The size Ramsey number of a finite simple graph. -/
def sizeRamsey {W : Type*} [Fintype W] (F : SimpleGraph W) : ℕ :=
  by
    classical
    exact Nat.find (exists_sizeRamseyWitness F)

lemma sizeRamsey_spec {W : Type*} [Fintype W] (F : SimpleGraph W) :
    IsSizeRamseyWitness F (sizeRamsey F) := by
  classical
  exact Nat.find_spec (exists_sizeRamseyWitness F)

lemma sizeRamsey_le_of_witness {W : Type*} [Fintype W] {F : SimpleGraph W} {m : ℕ}
    (h : IsSizeRamseyWitness F m) : sizeRamsey F ≤ m := by
  classical
  exact Nat.find_min' (exists_sizeRamseyWitness F) h

end

end
end

/-! ### Upstream module `ErdosProblems/Erdos720/Extend.lean` -/

section
section

open _root_.Finset _root_.SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The (open) graph neighborhood of a finite vertex set. -/
noncomputable def setNeighbors (G : SimpleGraph V) (X : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun v => ∃ x ∈ X, G.Adj x v

omit [DecidableEq V] in
@[simp] lemma mem_setNeighbors {G : SimpleGraph V} {X : Finset V} {v : V} :
    v ∈ setNeighbors G X ↔ ∃ x ∈ X, G.Adj x v := by
  classical
  simp [setNeighbors]

omit [DecidableEq V] in
@[simp] lemma setNeighbors_empty (G : SimpleGraph V) :
    setNeighbors G ∅ = ∅ := by
  classical
  simp [setNeighbors]

lemma setNeighbors_union (G : SimpleGraph V) (X Y : Finset V) :
    setNeighbors G (X ∪ Y) = setNeighbors G X ∪ setNeighbors G Y := by
  classical
  ext v
  simp [mem_setNeighbors]
  aesop

omit [DecidableEq V] in
lemma setNeighbors_mono {G : SimpleGraph V} {X Y : Finset V} (hXY : X ⊆ Y) :
    setNeighbors G X ⊆ setNeighbors G Y := by
  intro v hv
  rcases mem_setNeighbors.mp hv with ⟨x, hx, hxv⟩
  exact mem_setNeighbors.mpr ⟨x, hXY hx, hxv⟩

/-- Neighbors not yet occupied by a partial tree embedding. -/
noncomputable def outsideNeighbors (G : SimpleGraph V) (used X : Finset V) : Finset V :=
  setNeighbors G X \ used

lemma outsideNeighbors_union (G : SimpleGraph V) (used X Y : Finset V) :
    outsideNeighbors G used (X ∪ Y) =
      outsideNeighbors G used X ∪ outsideNeighbors G used Y := by
  ext v
  simp [outsideNeighbors, setNeighbors_union]
  aesop

lemma outsideNeighbors_inter_subset (G : SimpleGraph V) (used X Y : Finset V) :
    outsideNeighbors G used (X ∩ Y) ⊆
      outsideNeighbors G used X ∩ outsideNeighbors G used Y := by
  intro v hv
  simp only [outsideNeighbors, mem_sdiff, mem_inter] at hv ⊢
  exact ⟨⟨setNeighbors_mono inter_subset_left hv.1, hv.2⟩,
    setNeighbors_mono inter_subset_right hv.1, hv.2⟩

lemma outsideNeighbors_card_submodular (G : SimpleGraph V) (used X Y : Finset V) :
    (outsideNeighbors G used (X ∩ Y)).card +
        (outsideNeighbors G used (X ∪ Y)).card ≤
      (outsideNeighbors G used X).card + (outsideNeighbors G used Y).card := by
  let A := outsideNeighbors G used X
  let B := outsideNeighbors G used Y
  have hi : outsideNeighbors G used (X ∩ Y) ⊆ A ∩ B :=
    outsideNeighbors_inter_subset G used X Y
  have hu : outsideNeighbors G used (X ∪ Y) = A ∪ B :=
    outsideNeighbors_union G used X Y
  calc
    (outsideNeighbors G used (X ∩ Y)).card +
          (outsideNeighbors G used (X ∪ Y)).card
        ≤ (A ∩ B).card + (A ∪ B).card := by
            rw [hu]
            exact Nat.add_le_add_right (card_le_card hi) _
    _ = A.card + B.card := by
          rw [add_comm, card_union_add_card_inter]

/-- A partial bounded-degree tree embedding satisfying the Friedman--Pippenger
extendability inequalities.  `deg` records the degrees already used in the
partial tree. -/
structure ExtendableState (G : SimpleGraph V) (d m : ℕ) where
  used : Finset V
  deg : V → ℕ
  deg_off : ∀ ⦃v⦄, v ∉ used → deg v = 0
  deg_le : ∀ v, deg v ≤ d
  balance : ∀ X : Finset V, X.card ≤ 2 * m →
    d * X.card ≤ (outsideNeighbors G used X).card + ∑ x ∈ X, deg x

namespace ExtendableState

variable {G : SimpleGraph V} {d m : ℕ}

def Critical (S : ExtendableState G d m) (X : Finset V) : Prop :=
  X.card ≤ 2 * m ∧
    d * X.card = (outsideNeighbors G S.used X).card + ∑ x ∈ X, S.deg x

lemma critical_empty (S : ExtendableState G d m) : S.Critical ∅ := by
  simp [Critical, outsideNeighbors]

lemma sum_deg_le (S : ExtendableState G d m) (X : Finset V) :
    (∑ x ∈ X, S.deg x) ≤ d * X.card := by
  calc
    (∑ x ∈ X, S.deg x) ≤ ∑ _x ∈ X, d :=
      Finset.sum_le_sum fun x _ => S.deg_le x
    _ = d * X.card := by simp [Nat.mul_comm]

lemma critical_card_le_of_large_expansion (S : ExtendableState G d m)
    (hlarge : ∀ X : Finset V, m < X.card → X.card ≤ 2 * m →
      d * X.card + S.used.card + 1 ≤ (setNeighbors G X).card)
    {X : Finset V} (hX : S.Critical X) : X.card ≤ m := by
  by_contra hnot
  have hmX : m < X.card := Nat.lt_of_not_ge hnot
  have hNX : (setNeighbors G X).card ≤
      (outsideNeighbors G S.used X).card + S.used.card := by
    calc
      (setNeighbors G X).card ≤
          (outsideNeighbors G S.used X ∪ S.used).card := by
            apply card_le_card
            intro v hv
            by_cases hvu : v ∈ S.used
            · exact mem_union_right _ hvu
            · exact mem_union_left _ (mem_sdiff.mpr ⟨hv, hvu⟩)
      _ ≤ (outsideNeighbors G S.used X).card + S.used.card := card_union_le _ _
  have hext : (outsideNeighbors G S.used X).card ≤ d * X.card := by
    calc
      (outsideNeighbors G S.used X).card
          ≤ (outsideNeighbors G S.used X).card + ∑ x ∈ X, S.deg x := Nat.le_add_right _ _
      _ = d * X.card := hX.2.symm
  have := hlarge X hmX hX.1
  omega

omit [Fintype V] in
lemma degreeSum_modular (f : V → ℕ) (X Y : Finset V) :
    (∑ x ∈ X ∩ Y, f x) + (∑ x ∈ X ∪ Y, f x) =
      (∑ x ∈ X, f x) + ∑ x ∈ Y, f x := by
  classical
  induction X using Finset.induction_on with
  | empty => simp
  | @insert a X ha ih =>
      by_cases hay : a ∈ Y
      · simp [ha, hay, ih, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      · simp [ha, hay, ih, Nat.add_left_comm, Nat.add_comm]

lemma critical_union (S : ExtendableState G d m)
    (hlarge : ∀ X : Finset V, m < X.card → X.card ≤ 2 * m →
      d * X.card + S.used.card + 1 ≤ (setNeighbors G X).card)
    {X Y : Finset V} (hX : S.Critical X) (hY : S.Critical Y) :
    S.Critical (X ∪ Y) := by
  have hXm : X.card ≤ m := S.critical_card_le_of_large_expansion hlarge hX
  have hYm : Y.card ≤ m := S.critical_card_le_of_large_expansion hlarge hY
  have hUcard : (X ∪ Y).card ≤ 2 * m := by
    calc (X ∪ Y).card ≤ X.card + Y.card := card_union_le _ _
         _ ≤ m + m := Nat.add_le_add hXm hYm
         _ = 2 * m := by omega
  have hIcard : (X ∩ Y).card ≤ 2 * m :=
    (card_le_card inter_subset_left).trans (hX.1)
  have hbalI := S.balance (X ∩ Y) hIcard
  have hbalU := S.balance (X ∪ Y) hUcard
  have hsub := outsideNeighbors_card_submodular G S.used X Y
  have hcardmod := card_union_add_card_inter X Y
  have hdegmod := degreeSum_modular S.deg X Y
  have hmulmod :
      d * (X ∪ Y).card + d * (X ∩ Y).card = d * X.card + d * Y.card := by
    rw [← Nat.mul_add, ← Nat.mul_add, hcardmod]
  have htotal :
      ((outsideNeighbors G S.used (X ∩ Y)).card + ∑ x ∈ X ∩ Y, S.deg x) +
          ((outsideNeighbors G S.used (X ∪ Y)).card + ∑ x ∈ X ∪ Y, S.deg x) ≤
        ((outsideNeighbors G S.used X).card + ∑ x ∈ X, S.deg x) +
          ((outsideNeighbors G S.used Y).card + ∑ x ∈ Y, S.deg x) := by
    omega
  refine ⟨hUcard, Nat.le_antisymm hbalU ?_⟩
  have hxEq := hX.2
  have hyEq := hY.2
  omega

lemma critical_biUnion (S : ExtendableState G d m)
    (hlarge : ∀ X : Finset V, m < X.card → X.card ≤ 2 * m →
      d * X.card + S.used.card + 1 ≤ (setNeighbors G X).card)
    {ι : Type*} (I : Finset ι) (X : ι → Finset V)
    (hcrit : ∀ i ∈ I, S.Critical (X i)) :
    S.Critical (I.biUnion X) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using S.critical_empty
  | @insert i I hi ih =>
      rw [Finset.biUnion_insert]
      exact S.critical_union hlarge (hcrit i (mem_insert_self _ _))
        (ih fun j hj => hcrit j (mem_insert_of_mem hj))

def addLeafDeg (S : ExtendableState G d m) (s y : V) : V → ℕ :=
  fun v => S.deg v + (if v = s then 1 else 0) + (if v = y then 1 else 0)

lemma sum_addLeafDeg (S : ExtendableState G d m) (s y : V) (X : Finset V) :
    (∑ x ∈ X, S.addLeafDeg s y x) =
      (∑ x ∈ X, S.deg x) + (if s ∈ X then 1 else 0) + (if y ∈ X then 1 else 0) := by
  simp only [addLeafDeg, sum_add_distrib]
  simp [eq_comm]

lemma outsideNeighbors_insert_used (S : ExtendableState G d m) (y : V) (X : Finset V) :
    outsideNeighbors G (insert y S.used) X = (outsideNeighbors G S.used X).erase y := by
  simp [outsideNeighbors, sdiff_insert]

lemma card_outside_insert (S : ExtendableState G d m) (y : V) (X : Finset V) :
    (outsideNeighbors G (insert y S.used) X).card +
        (if y ∈ outsideNeighbors G S.used X then 1 else 0) =
      (outsideNeighbors G S.used X).card := by
  rw [S.outsideNeighbors_insert_used]
  by_cases hy : y ∈ outsideNeighbors G S.used X
  · rw [if_pos hy, card_erase_of_mem hy]
    have := card_pos.mpr ⟨y, hy⟩
    omega
  · simp [hy]

/-- The critical-set extension lemma. -/
lemma exists_add_leaf (S : ExtendableState G d m)
    (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hlarge : ∀ X : Finset V, m < X.card → X.card ≤ 2 * m →
      d * X.card + S.used.card + 1 ≤ (setNeighbors G X).card)
    {s : V} (hs : s ∈ S.used) (hdeg : S.deg s < d) :
    ∃ y : V, y ∉ S.used ∧ G.Adj s y ∧
      ∃ S' : ExtendableState G d m,
        S'.used = insert y S.used ∧ S'.deg = S.addLeafDeg s y := by
  classical
  let Y := Finset.univ.filter (G.Adj s) \ S.used
  have hYcard : d - S.deg s ≤ Y.card := by
    have hb := S.balance {s} (by simp; omega)
    have hsum : (∑ x ∈ ({s} : Finset V), S.deg x) = S.deg s := by simp
    have hout : outsideNeighbors G S.used {s} = Y := by
      ext v
      simp [outsideNeighbors, setNeighbors, Y]
    rw [hsum, hout] at hb
    simp at hb
    omega
  have hYnonempty : Y.Nonempty := by
    have : 1 ≤ d - S.deg s := by omega
    exact card_pos.mp (lt_of_lt_of_le this hYcard)
  let badFamily : Finset (Finset V) :=
    Finset.univ.filter fun X => S.Critical X ∧ s ∉ X
  let Xstar : Finset V := badFamily.biUnion id
  have hstarcrit : S.Critical Xstar := by
    apply S.critical_biUnion hlarge
    intro X hX
    exact (by simpa [badFamily] using hX : S.Critical X ∧ s ∉ X).1
  have hstarsmall : Xstar.card ≤ m :=
    S.critical_card_le_of_large_expansion hlarge hstarcrit
  have hsnotstar : s ∉ Xstar := by
    simp only [Xstar, mem_biUnion]
    rintro ⟨X, hX, hsX⟩
    exact (by simpa [badFamily] using hX : S.Critical X ∧ s ∉ X).2 hsX
  have hnotcover : ¬(Y ⊆ setNeighbors G Xstar) := by
    intro hcover
    have houtEq : outsideNeighbors G S.used (insert s Xstar) =
        outsideNeighbors G S.used Xstar := by
      ext v
      rw [show insert s Xstar = {s} ∪ Xstar by simp,
        outsideNeighbors_union]
      constructor
      · intro hv
        rcases mem_union.mp hv with hv | hv
        · have hvY : v ∈ Y := by
            simpa [outsideNeighbors, setNeighbors, Y] using hv
          have hvY' := mem_sdiff.mp hvY
          have hvN := hcover hvY
          exact mem_sdiff.mpr ⟨hvN, hvY'.2⟩
        · exact hv
      · exact mem_union_right _
    have hcard : (insert s Xstar).card ≤ 2 * m := by
      rw [card_insert_of_notMem hsnotstar]
      omega
    have hbal := S.balance (insert s Xstar) hcard
    have hsumInsert : (∑ x ∈ insert s Xstar, S.deg x) =
        S.deg s + ∑ x ∈ Xstar, S.deg x := by
      rw [sum_insert hsnotstar]
    rw [card_insert_of_notMem hsnotstar, houtEq, hsumInsert] at hbal
    rw [Nat.mul_add] at hbal
    simp at hbal
    have hcritEq := hstarcrit.2
    omega
  have hex : ∃ y ∈ Y, y ∉ setNeighbors G Xstar := by
    simpa [Finset.not_subset] using hnotcover
  obtain ⟨y, hyY, hynstar⟩ := hex
  have hyY' := mem_sdiff.mp hyY
  have hyused : y ∉ S.used := hyY'.2
  have hadj : G.Adj s y := by simpa [Y] using hyY'.1
  have hys : y ≠ s := hadj.ne.symm
  let deg' := S.addLeafDeg s y
  have hdegOff : ∀ ⦃v⦄, v ∉ insert y S.used → deg' v = 0 := by
    intro v hv
    have hvu : v ∉ S.used := fun h => hv (mem_insert_of_mem h)
    have hvs : v ≠ s := fun h => hv (h ▸ mem_insert_of_mem hs)
    have hvy : v ≠ y := by
      intro h
      subst v
      exact hv (mem_insert_self y _)
    simp [deg', addLeafDeg, S.deg_off hvu, hvs, hvy]
  have hdegLe : ∀ v, deg' v ≤ d := by
    intro v
    by_cases hvs : v = s
    · subst v
      simp [deg', addLeafDeg, hys.symm]
      omega
    · by_cases hvy : v = y
      · subst v
        have hydeg : S.deg y = 0 := S.deg_off hyused
        simpa [deg', addLeafDeg, hydeg, hys] using hd
      · simpa [deg', addLeafDeg, hvs, hvy] using S.deg_le v
  have hbalance : ∀ X : Finset V, X.card ≤ 2 * m →
      d * X.card ≤ (outsideNeighbors G (insert y S.used) X).card +
        ∑ x ∈ X, deg' x := by
    intro X hXcard
    have hold := S.balance X hXcard
    have hcardEq := S.card_outside_insert y X
    dsimp [deg']
    rw [S.sum_addLeafDeg]
    by_cases hyN : y ∈ outsideNeighbors G S.used X
    · have hyNX : y ∈ setNeighbors G X := (mem_sdiff.mp hyN).1
      by_cases hyX : y ∈ X
      · simp [hyN, hyX] at hcardEq ⊢
        omega
      · by_cases hsX : s ∈ X
        · simp [hyN, hsX, hyX] at hcardEq ⊢
          omega
        · have hnotcrit : ¬S.Critical X := by
            intro hc
            have hmemBad : X ∈ badFamily := by simp [badFamily, hc, hsX]
            have hsub : X ⊆ Xstar := by
              intro v hv
              exact mem_biUnion.mpr ⟨X, hmemBad, hv⟩
            exact hynstar (setNeighbors_mono hsub hyNX)
          have hstrict : d * X.card <
              (outsideNeighbors G S.used X).card + ∑ x ∈ X, S.deg x := by
            exact lt_of_le_of_ne hold fun heq => hnotcrit ⟨hXcard, heq⟩
          simp [hyN, hsX, hyX] at hcardEq ⊢
          omega
    · simp [hyN] at hcardEq
      omega
  let S' : ExtendableState G d m :=
    { used := insert y S.used
      deg := deg'
      deg_off := hdegOff
      deg_le := hdegLe
      balance := hbalance }
  exact ⟨y, hyused, hadj, S', rfl, rfl⟩

end ExtendableState

end

end

/-! ### Upstream module `ErdosProblems/Erdos720/Fan.lean` -/

section
section

open _root_.Finset _root_.SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace ExtendableState

variable {G : SimpleGraph V} {M : ℕ}

lemma singleton_state (root : V)
    (_hM : 1 ≤ M)
    (hexp : ∀ X : Finset V, X.card ≤ 2 * M →
      4 * X.card ≤ (setNeighbors G X).card) :
    ∃ S : ExtendableState G 3 M,
      S.used = {root} ∧ S.deg = fun _ => 0 := by
  classical
  have hbalance : ∀ X : Finset V, X.card ≤ 2 * M →
      3 * X.card ≤ (outsideNeighbors G {root} X).card + ∑ _x ∈ X, 0 := by
    intro X hX
    simp only [sum_const_zero, add_zero]
    by_cases hzero : X = ∅
    · subst X
      simp [outsideNeighbors]
    · have hpos : 1 ≤ X.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hzero)
      have hN := hexp X hX
      have hcover : (setNeighbors G X).card ≤
          (outsideNeighbors G {root} X).card + 1 := by
        calc
          (setNeighbors G X).card ≤
              (outsideNeighbors G {root} X ∪ {root}).card := by
                apply card_le_card
                intro v hv
                by_cases hvr : v = root
                · subst v
                  exact mem_union_right _ (mem_singleton_self root)
                · exact mem_union_left _ (mem_sdiff.mpr ⟨hv, by simpa using hvr⟩)
          _ ≤ (outsideNeighbors G {root} X).card + ({root} : Finset V).card := card_union_le _ _
          _ = (outsideNeighbors G {root} X).card + 1 := by simp
      omega
  let S : ExtendableState G 3 M :=
    { used := {root}
      deg := fun _ => 0
      deg_off := by simp
      deg_le := by simp
      balance := hbalance }
  exact ⟨S, rfl, rfl⟩

/-- The data obtained by replacing every vertex of a frontier by two fresh
children. -/
structure FrontierExpansion (S S' : ExtendableState G 3 M) (L : Finset V) where
  children : Finset V
  used_eq : S'.used = S.used ∪ children
  fresh : Disjoint children S.used
  card_children : children.card = 2 * L.card
  parent : ∀ ⦃y⦄, y ∈ children → ∃ s ∈ L, G.Adj s y
  child_deg : ∀ ⦃y⦄, y ∈ children → S'.deg y = 1
  preserve : ∀ ⦃v⦄, v ∈ S.used → v ∉ L → S'.deg v = S.deg v

lemma large_expansion_for_state
    (hexp : ∀ X : Finset V, X.card ≤ 2 * M →
      4 * X.card ≤ (setNeighbors G X).card)
    (S : ExtendableState G 3 M) (hused : S.used.card < M) :
    ∀ X : Finset V, M < X.card → X.card ≤ 2 * M →
      3 * X.card + S.used.card + 1 ≤ (setNeighbors G X).card := by
  intro X hMX hX
  have h := hexp X hX
  omega

/-- One full binary branching step, performed sequentially so that the
extendability invariant is preserved. -/
lemma expand_frontier
    (hexp : ∀ X : Finset V, X.card ≤ 2 * M →
      4 * X.card ≤ (setNeighbors G X).card)
    (hM : 1 ≤ M) (S : ExtendableState G 3 M) (L : Finset V)
    (hcap : S.used.card + 2 * L.card ≤ M)
    (hLused : L ⊆ S.used)
    (hLdeg : ∀ v ∈ L, S.deg v ≤ 1) :
    ∃ S' : ExtendableState G 3 M, Nonempty (FrontierExpansion S S' L) := by
  classical
  induction L using Finset.induction_on generalizing S with
  | empty =>
      refine ⟨S, ⟨{
        children := ∅
        used_eq := by simp
        fresh := by simp
        card_children := by simp
        parent := ?_
        child_deg := ?_
        preserve := ?_ }⟩⟩
      · simp
      · simp
      · simp
  | @insert s L hsL ih =>
      have hsused : s ∈ S.used := hLused (mem_insert_self s L)
      have hsdeg : S.deg s < 3 := by
        have := hLdeg s (mem_insert_self s L)
        omega
      have hused0 : S.used.card < M := by
        rw [card_insert_of_notMem hsL] at hcap
        omega
      obtain ⟨y₁, hy₁fresh, hsy₁, S₁, hS₁used, hS₁deg⟩ :=
        S.exists_add_leaf hM (by omega)
          (large_expansion_for_state hexp S hused0) hsused hsdeg
      have hS₁card : S₁.used.card = S.used.card + 1 := by
        rw [hS₁used, card_insert_of_notMem hy₁fresh]
      have hsS₁ : s ∈ S₁.used := hS₁used.symm ▸ mem_insert_of_mem hsused
      have hsy₁ne : s ≠ y₁ := by
        intro h
        subst y₁
        exact hy₁fresh hsused
      have hsdeg₁ : S₁.deg s < 3 := by
        rw [hS₁deg]
        simp [addLeafDeg, hsy₁ne]
        have := hLdeg s (mem_insert_self s L)
        omega
      have hused1 : S₁.used.card < M := by
        rw [hS₁card]
        rw [card_insert_of_notMem hsL] at hcap
        omega
      obtain ⟨y₂, hy₂fresh, hsy₂, S₂, hS₂used, hS₂deg⟩ :=
        S₁.exists_add_leaf hM (by omega)
          (large_expansion_for_state hexp S₁ hused1) hsS₁ hsdeg₁
      have hy₁S₁ : y₁ ∈ S₁.used := hS₁used.symm ▸ mem_insert_self y₁ _
      have hy₁ne₂ : y₁ ≠ y₂ := by
        intro h
        subst y₂
        exact hy₂fresh hy₁S₁
      have hS₂card : S₂.used.card = S.used.card + 2 := by
        rw [hS₂used, card_insert_of_notMem hy₂fresh, hS₁card]
      have hLS₂ : L ⊆ S₂.used := by
        intro v hv
        rw [hS₂used, hS₁used]
        exact mem_insert_of_mem (mem_insert_of_mem (hLused (mem_insert_of_mem hv)))
      have hLdeg₂ : ∀ v ∈ L, S₂.deg v ≤ 1 := by
        intro v hv
        have hvs : v ≠ s := fun h => hsL (h ▸ hv)
        have hvy₁ : v ≠ y₁ := by
          intro h
          subst v
          exact hy₁fresh (hLused (mem_insert_of_mem hv))
        have hvS₁ : v ∈ S₁.used := hS₁used.symm ▸
          mem_insert_of_mem (hLused (mem_insert_of_mem hv))
        have hvy₂ : v ≠ y₂ := by
          intro h
          subst v
          exact hy₂fresh hvS₁
        rw [hS₂deg]
        simp only [addLeafDeg, hvs, hvy₂, if_false, add_zero]
        rw [hS₁deg]
        simp only [addLeafDeg, hvs, hvy₁, if_false, add_zero]
        exact hLdeg v (mem_insert_of_mem hv)
      have hcap₂ : S₂.used.card + 2 * L.card ≤ M := by
        rw [hS₂card]
        have hcap' := hcap
        rw [card_insert_of_notMem hsL] at hcap'
        omega
      obtain ⟨S₃, ⟨R⟩⟩ := ih S₂ hcap₂ hLS₂ hLdeg₂
      let C := insert y₁ (insert y₂ R.children)
      have hy₁notR : y₁ ∉ R.children := by
        intro hy
        have hy₁S₂ : y₁ ∈ S₂.used := hS₂used.symm ▸ mem_insert_of_mem hy₁S₁
        exact (Finset.disjoint_left.mp R.fresh) hy hy₁S₂
      have hy₂S₂ : y₂ ∈ S₂.used := hS₂used.symm ▸ mem_insert_self y₂ _
      have hy₂notR : y₂ ∉ R.children := by
        intro hy
        exact (Finset.disjoint_left.mp R.fresh) hy hy₂S₂
      have hCcard : C.card = 2 * (insert s L).card := by
        simp [C, hy₁notR, hy₂notR, hy₁ne₂, hsL, R.card_children]
        omega
      have husedEq : S₃.used = S.used ∪ C := by
        rw [R.used_eq, hS₂used, hS₁used]
        ext v
        simp [C]
        aesop
      have hCfresh : Disjoint C S.used := by
        rw [Finset.disjoint_left]
        intro v hvC hvS
        simp only [C, mem_insert] at hvC
        rcases hvC with rfl | rfl | hvR
        · exact hy₁fresh hvS
        · exact hy₂fresh (hS₁used.symm ▸ mem_insert_of_mem hvS)
        · exact (Finset.disjoint_left.mp R.fresh) hvR
            (hS₂used.symm ▸ mem_insert_of_mem
              (hS₁used.symm ▸ mem_insert_of_mem hvS))
      refine ⟨S₃, ⟨{
          children := C
          used_eq := husedEq
          fresh := hCfresh
          card_children := hCcard
          parent := ?_
          child_deg := ?_
          preserve := ?_ }⟩⟩
      · intro y hyC
        simp only [C, mem_insert] at hyC
        rcases hyC with hy | hy | hyR
        · subst y
          exact ⟨s, mem_insert_self _ _, hsy₁⟩
        · subst y
          exact ⟨s, mem_insert_self _ _, hsy₂⟩
        · obtain ⟨p, hpL, hpy⟩ := R.parent hyR
          exact ⟨p, mem_insert_of_mem hpL, hpy⟩
      · intro y hyC
        simp only [C, mem_insert] at hyC
        rcases hyC with hy | hy | hyR
        · subst y
          have hy₁S₂ : y₁ ∈ S₂.used := hS₂used.symm ▸ mem_insert_of_mem hy₁S₁
          have hy₁notL : y₁ ∉ L := fun h => hy₁fresh (hLused (mem_insert_of_mem h))
          have hpres := R.preserve hy₁S₂ hy₁notL
          have hy₁off : S.deg y₁ = 0 := S.deg_off hy₁fresh
          have hy₁degS₁ : S₁.deg y₁ = 1 := by
            rw [hS₁deg]
            simp [addLeafDeg, hsy₁ne.symm, hy₁off]
          rw [hpres, hS₂deg]
          simp [addLeafDeg, hsy₁ne.symm, hy₁ne₂, hy₁degS₁]
        · subst y
          have hy₂notL : y₂ ∉ L := fun h => hy₂fresh
            (hS₁used.symm ▸ mem_insert_of_mem (hLused (mem_insert_of_mem h)))
          have hpres := R.preserve hy₂S₂ hy₂notL
          rw [hpres, hS₂deg]
          have hy₂off : S₁.deg y₂ = 0 := S₁.deg_off hy₂fresh
          have hsy₂ne : s ≠ y₂ := by
            intro h
            subst y₂
            exact hy₂fresh hsS₁
          simp [addLeafDeg, hsy₂ne.symm, hy₂off]
        · exact R.child_deg hyR
      · intro v hvS hvnot
        have hvnL : v ∉ L := fun h => hvnot (mem_insert_of_mem h)
        have hvns : v ≠ s := fun h => hvnot (h ▸ mem_insert_self s L)
        have hvny₁ : v ≠ y₁ := by
          intro h
          subst v
          exact hy₁fresh hvS
        have hvS₁ : v ∈ S₁.used := hS₁used.symm ▸ mem_insert_of_mem hvS
        have hvny₂ : v ≠ y₂ := by
          intro h
          subst v
          exact hy₂fresh hvS₁
        have hvS₂ : v ∈ S₂.used := hS₂used.symm ▸ mem_insert_of_mem hvS₁
        rw [R.preserve hvS₂ hvnL, hS₂deg]
        simp only [addLeafDeg, hvns, hvny₂, if_false, add_zero]
        rw [hS₁deg]
        simp [addLeafDeg, hvns, hvny₁]

/-- A simple path of exactly `length` edges, all of whose vertices lie in
`support`, with specified endpoints. -/
def ExactPathIn (G : SimpleGraph V) (support base : Finset V)
    (root : V) (length : ℕ) (last : V) : Prop :=
  ∃ l : List V, l.Nodup ∧ l.IsChain G.Adj ∧ l.length = length + 1 ∧
    l.head? = some root ∧ l.getLast? = some last ∧
    (∀ x ∈ l, x ∈ support) ∧ (∀ x ∈ l, x = root ∨ x ∉ base)

omit [Fintype V] [DecidableEq V] in
lemma exactPathIn_zero {support : Finset V} {root : V} (hr : root ∈ support) :
    ExactPathIn G support support root 0 root := by
  refine ⟨[root], by simp, by simp, by simp, by simp, by simp, ?_, by simp⟩
  simp only [List.mem_singleton]
  intro x hx
  simpa [hx] using hr

omit [Fintype V] [DecidableEq V] in
lemma ExactPathIn.mono {U W base : Finset V} {root last : V} {length : ℕ}
    (h : ExactPathIn G U base root length last) (hUW : U ⊆ W) :
    ExactPathIn G W base root length last := by
  rcases h with ⟨l, hnd, hch, hlen, hhead, hlast, hsub, hfresh⟩
  exact ⟨l, hnd, hch, hlen, hhead, hlast,
    fun x hx => hUW (hsub x hx), hfresh⟩

omit [Fintype V] [DecidableEq V] in
lemma ExactPathIn.snoc {U W base : Finset V} {root last y : V} {length : ℕ}
    (h : ExactPathIn G U base root length last) (hUW : U ⊆ W) (hbaseU : base ⊆ U)
    (hyU : y ∉ U) (hyW : y ∈ W) (hxy : G.Adj last y) :
    ExactPathIn G W base root (length + 1) y := by
  rcases h with ⟨l, hnd, hch, hlen, hhead, hlast, hsub, hfresh⟩
  have hlne : l ≠ [] := by
    intro hz
    simp [hz] at hhead
  have hlastval : l.getLast hlne = last := by
    have := hlast
    rw [List.getLast?_eq_getLast_of_ne_nil hlne] at this
    simpa using Option.some.inj this
  have hynmem : y ∉ l := by
    intro hy
    exact hyU (hsub y hy)
  have hnd' : (l ++ [y]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst b
    exact fun h => hynmem (h ▸ ha)
  refine ⟨l ++ [y], hnd',
    ?_, by simp [hlen], ?_, by simp, ?_, ?_⟩
  · apply List.isChain_append.mpr
    refine ⟨hch, by simp, ?_⟩
    intro a ha b hb
    simp only [hlast, Option.mem_def, Option.some.injEq] at ha
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    subst a
    subst b
    exact hxy
  · simp [List.head?_append, hhead]
  · intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hUW (hsub x hx)
    · exact hyW
  · intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hfresh x hx
    · exact Or.inr fun hy => hyU (hbaseU hy)

omit [Fintype V] [DecidableEq V] in
lemma ExactPathIn.end_eq_start {U base : Finset V} {root last : V}
    (h : ExactPathIn G U base root 0 last) : last = root := by
  rcases h with ⟨l, -, -, hlen, hhead, hlast, -, -⟩
  have : l.length = 1 := by omega
  cases l with
  | nil => simp at this
  | cons a l =>
      cases l with
      | nil =>
          simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hhead hlast
          exact hlast.symm.trans hhead
      | cons b l => simp at this

/-- A complete binary fan of a specified height, rooted at an already used
vertex of an extendable state. -/
structure BinaryFan (S S' : ExtendableState G 3 M) (root : V) (height : ℕ) where
  leaves : Finset V
  used_card : S'.used.card = S.used.card + (2 ^ (height + 1) - 2)
  used_mono : S.used ⊆ S'.used
  card_leaves : leaves.card = 2 ^ height
  leaves_used : leaves ⊆ S'.used
  leaf_deg : ∀ ⦃v⦄, v ∈ leaves → S'.deg v ≤ 1
  paths : ∀ ⦃v⦄, v ∈ leaves → ExactPathIn G S'.used S.used root height v
  leaf_old : ∀ ⦃v⦄, v ∈ leaves → v ∈ S.used → height = 0 ∧ v = root
  preserve : ∀ ⦃v⦄, v ∈ S.used → v ≠ root → S'.deg v = S.deg v

lemma binary_fan
    (hexp : ∀ X : Finset V, X.card ≤ 2 * M →
      4 * X.card ≤ (setNeighbors G X).card)
    (hM : 1 ≤ M) (S : ExtendableState G 3 M) (root : V) (height : ℕ)
    (hcap : S.used.card + (2 ^ (height + 1) - 2) ≤ M)
    (hroot : root ∈ S.used) (hrootdeg : S.deg root ≤ 1) :
    ∃ S' : ExtendableState G 3 M, Nonempty (BinaryFan S S' root height) := by
  classical
  induction height generalizing S with
  | zero =>
      refine ⟨S, ⟨{
        leaves := {root}
        used_card := by simp
        used_mono := Subset.rfl
        card_leaves := by simp
        leaves_used := by simpa using hroot
        leaf_deg := by simpa using hrootdeg
        paths := by
          intro v hv
          have : v = root := by simpa using hv
          subst v
          simpa using exactPathIn_zero (G := G) hroot
        leaf_old := by simp
        preserve := by simp }⟩⟩
  | succ height ih =>
      have hcap0 : S.used.card + (2 ^ (height + 1) - 2) ≤ M := by
        have hpowmono : 2 ^ (height + 1) ≤ 2 ^ (height + 2) := by
          rw [show height + 2 = (height + 1) + 1 by omega, pow_succ]
          have hp : 0 < 2 ^ (height + 1) := pow_pos (by omega) _
          omega
        calc
          S.used.card + (2 ^ (height + 1) - 2)
              ≤ S.used.card + (2 ^ (height + 2) - 2) := by
                exact Nat.add_le_add_left (Nat.sub_le_sub_right hpowmono 2) _
          _ = S.used.card + (2 ^ (height.succ + 1) - 2) := by congr 2
          _ ≤ M := hcap
      obtain ⟨T, ⟨F⟩⟩ := ih S hcap0 hroot hrootdeg
      have hfrontCap : T.used.card + 2 * F.leaves.card ≤ M := by
        rw [F.used_card, F.card_leaves]
        have hpow1 : 2 ^ (height + 1) = 2 * 2 ^ height := by
          rw [pow_succ]
          omega
        have hpow2 : 2 ^ (height + 2) = 4 * 2 ^ height := by
          rw [show height + 2 = (height + 1) + 1 by omega, pow_succ, hpow1]
          omega
        rw [show height.succ + 1 = height + 2 by omega] at hcap
        rw [hpow2] at hcap
        rw [hpow1]
        have hp : 1 ≤ 2 ^ height := one_le_pow₀ (by omega)
        omega
      obtain ⟨T', ⟨E⟩⟩ := expand_frontier hexp hM T F.leaves
        hfrontCap F.leaves_used F.leaf_deg
      have hTsub : T.used ⊆ T'.used := by
        rw [E.used_eq]
        exact subset_union_left
      have hSsub : S.used ⊆ T'.used := fun _ hv => hTsub (F.used_mono hv)
      have husedCard : T'.used.card =
          S.used.card + (2 ^ (height.succ + 1) - 2) := by
        rw [E.used_eq, card_union_of_disjoint E.fresh.symm,
          E.card_children, F.card_leaves, F.used_card]
        have hpow1 : 2 ^ (height + 1) = 2 * 2 ^ height := by
          rw [pow_succ]
          omega
        have hpow2 : 2 ^ (height + 2) = 4 * 2 ^ height := by
          rw [show height + 2 = (height + 1) + 1 by omega, pow_succ, hpow1]
          omega
        rw [show height.succ + 1 = height + 2 by omega, hpow1, hpow2]
        have hp : 1 ≤ 2 ^ height := one_le_pow₀ (by omega)
        omega
      refine ⟨T', ⟨{
        leaves := E.children
        used_card := husedCard
        used_mono := hSsub
        card_leaves := by
          rw [E.card_children, F.card_leaves, pow_succ]
          omega
        leaves_used := by
          rw [E.used_eq]
          exact subset_union_right
        leaf_deg := fun _ hv => Nat.le_of_eq (E.child_deg hv)
        paths := ?_
        leaf_old := ?_
        preserve := ?_ }⟩⟩
      · intro y hy
        obtain ⟨p, hp, hpy⟩ := E.parent hy
        have hpPath := F.paths hp
        have hyT : y ∉ T.used := fun hyT => (Finset.disjoint_left.mp E.fresh) hy hyT
        have hyT' : y ∈ T'.used := E.used_eq.symm ▸ mem_union_right _ hy
        exact hpPath.snoc hTsub F.used_mono hyT hyT' hpy
      · intro y hy hyS
        exact ((Finset.disjoint_left.mp E.fresh) hy (F.used_mono hyS)).elim
      · intro v hvS hvroot
        have hvT : v ∈ T.used := F.used_mono hvS
        have hvnotleaf : v ∉ F.leaves := by
          intro hvleaf
          exact hvroot (F.leaf_old hvleaf hvS).2
        rw [E.preserve hvT hvnotleaf, F.preserve hvS hvroot]

/-- A fresh path grown from a used root while maintaining extendability. -/
structure PathExtension (S S' : ExtendableState G 3 M) (root : V) (length : ℕ) where
  endpoint : V
  used_card : S'.used.card = S.used.card + length
  used_mono : S.used ⊆ S'.used
  endpoint_used : endpoint ∈ S'.used
  endpoint_deg : S'.deg endpoint ≤ 1
  path : ExactPathIn G S'.used S.used root length endpoint
  endpoint_old : endpoint ∈ S.used → length = 0 ∧ endpoint = root
  root_deg : S'.deg root = S.deg root + if 0 < length then 1 else 0
  preserve : ∀ ⦃v⦄, v ∈ S.used → v ≠ root → S'.deg v = S.deg v

lemma extend_path
    (hexp : ∀ X : Finset V, X.card ≤ 2 * M →
      4 * X.card ≤ (setNeighbors G X).card)
    (hM : 1 ≤ M) (S : ExtendableState G 3 M) (root : V) (length : ℕ)
    (hcap : S.used.card + length ≤ M)
    (hroot : root ∈ S.used) (hrootdeg : S.deg root ≤ 1) :
    ∃ S' : ExtendableState G 3 M, Nonempty (PathExtension S S' root length) := by
  classical
  induction length generalizing S with
  | zero =>
      refine ⟨S, ⟨{
        endpoint := root
        used_card := by simp
        used_mono := Subset.rfl
        endpoint_used := hroot
        endpoint_deg := hrootdeg
        path := by simpa using exactPathIn_zero (G := G) hroot
        endpoint_old := by simp
        root_deg := by simp
        preserve := by simp }⟩⟩
  | succ length ih =>
      have hcap0 : S.used.card + length ≤ M := by omega
      obtain ⟨T, ⟨P⟩⟩ := ih S hcap0 hroot hrootdeg
      have hTlt : T.used.card < M := by
        rw [P.used_card]
        omega
      have hendlt : T.deg P.endpoint < 3 := P.endpoint_deg.trans_lt (by omega)
      obtain ⟨y, hyfresh, hendy, T', hT'used, hT'deg⟩ :=
        T.exists_add_leaf hM (by omega)
          (large_expansion_for_state hexp T hTlt) P.endpoint_used hendlt
      have husedCard : T'.used.card = S.used.card + length.succ := by
        rw [hT'used, card_insert_of_notMem hyfresh, P.used_card]
        omega
      have hTsub : T.used ⊆ T'.used := by
        rw [hT'used]
        exact subset_insert _ _
      have hSsub : S.used ⊆ T'.used := fun _ hv => hTsub (P.used_mono hv)
      have hyused : y ∈ T'.used := hT'used.symm ▸ mem_insert_self y _
      have hydeg : T'.deg y ≤ 1 := by
        have hyoff : T.deg y = 0 := T.deg_off hyfresh
        have hyne : y ≠ P.endpoint := by
          intro heq
          subst y
          exact hyfresh P.endpoint_used
        rw [hT'deg]
        simp [addLeafDeg, hyoff, hyne]
      have hpath : ExactPathIn G T'.used S.used root length.succ y := by
        simpa [Nat.succ_eq_add_one] using
          P.path.snoc hTsub P.used_mono hyfresh hyused hendy
      have hrootEq : T'.deg root =
          S.deg root + if 0 < length.succ then 1 else 0 := by
        rw [hT'deg]
        by_cases hzero : length = 0
        · subst length
          have hend : P.endpoint = root := P.path.end_eq_start
          have hrooty : root ≠ y := by
            intro heq
            subst y
            exact hyfresh (P.used_mono hroot)
          rw [hend]
          simp [addLeafDeg, P.root_deg, hrooty]
        · have hne : P.endpoint ≠ root := by
            intro heq
            have hold : P.endpoint ∈ S.used := heq.symm ▸ hroot
            exact hzero (P.endpoint_old hold).1
          have hrooty : root ≠ y := by
            intro heq
            subst y
            exact hyfresh (P.used_mono hroot)
          simp [addLeafDeg, hne.symm, hrooty, P.root_deg,
            Nat.pos_of_ne_zero hzero]
      have hpres : ∀ ⦃v⦄, v ∈ S.used → v ≠ root → T'.deg v = S.deg v := by
        intro v hvS hvroot
        have hvT : v ∈ T.used := P.used_mono hvS
        have hvend : v ≠ P.endpoint := by
          intro heq
          have hold : P.endpoint ∈ S.used := heq ▸ hvS
          exact hvroot (heq.trans (P.endpoint_old hold).2)
        have hvy : v ≠ y := by
          intro heq
          subst y
          exact hyfresh hvT
        rw [hT'deg]
        simp [addLeafDeg, hvend, hvy, P.preserve hvS hvroot]
      refine ⟨T', ⟨{
        endpoint := y
        used_card := husedCard
        used_mono := hSsub
        endpoint_used := hyused
        endpoint_deg := hydeg
        path := hpath
        endpoint_old := fun hyS => (hyfresh (P.used_mono hyS)).elim
        root_deg := hrootEq
        preserve := hpres }⟩⟩

end ExtendableState

end

end

/-! ### Upstream module `ErdosProblems/Erdos720/Connector.lean` -/

section
section

open _root_.Finset _root_.SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

open ExtendableState

/-- The three internally separated path systems furnished by two binary fans
joined by a central path. -/
structure RobustConnector (G : SimpleGraph V) (height q : ℕ) where
  leftLeaves : Finset V
  rightLeaves : Finset V
  rootLeft : V
  rootRight : V
  core : Finset V
  leftBase : Finset V
  support : Finset V
  core_subset_leftBase : core ⊆ leftBase
  leftBase_subset_support : leftBase ⊆ support
  card_left : leftLeaves.card = 2 ^ height
  card_right : rightLeaves.card = 2 ^ height
  leftLeaves_subset : leftLeaves ⊆ leftBase
  rightLeaves_subset : rightLeaves ⊆ support
  disjoint_leaves : Disjoint leftLeaves rightLeaves
  centerPath : ExactPathIn G core {rootLeft} rootLeft q rootRight
  leftPaths : ∀ ⦃a⦄, a ∈ leftLeaves →
    ExactPathIn G leftBase core rootLeft height a
  rightPaths : ∀ ⦃b⦄, b ∈ rightLeaves →
    ExactPathIn G support leftBase rootRight height b

omit [DecidableEq V] in
lemma robust_connector (G : SimpleGraph V) (M height q : ℕ) (root : V)
    (hM : 1 ≤ M) (hh : 0 < height) (hq : 0 < q)
    (hcap : 1 + q + 2 * (2 ^ (height + 1) - 2) ≤ M)
    (hexp : ∀ X : Finset V, X.card ≤ 2 * M →
      4 * X.card ≤ (setNeighbors G X).card) :
    Nonempty (RobustConnector G height q) := by
  classical
  obtain ⟨S₀, hS₀used, hS₀deg⟩ :=
    ExtendableState.singleton_state (G := G) root hM hexp
  have hpathCap : S₀.used.card + q ≤ M := by
    rw [hS₀used]
    simp
    omega
  have hrootUsed : root ∈ S₀.used := by simp [hS₀used]
  have hrootDeg : S₀.deg root ≤ 1 := by rw [hS₀deg]; simp
  obtain ⟨S₁, ⟨P⟩⟩ := ExtendableState.extend_path hexp hM S₀ root q
    hpathCap hrootUsed hrootDeg
  have hrootRightNe : P.endpoint ≠ root := by
    intro heq
    have hold : P.endpoint ∈ S₀.used := heq.symm ▸ hrootUsed
    exact (Nat.ne_of_gt hq) (P.endpoint_old hold).1
  have hrootDeg₁ : S₁.deg root ≤ 1 := by
    rw [P.root_deg, hS₀deg]
    simp [hq]
  have hleftCap : S₁.used.card + (2 ^ (height + 1) - 2) ≤ M := by
    rw [P.used_card, hS₀used]
    simp
    omega
  have hrootS₁ : root ∈ S₁.used := P.used_mono hrootUsed
  obtain ⟨S₂, ⟨L⟩⟩ := ExtendableState.binary_fan hexp hM S₁ root height
    hleftCap hrootS₁ hrootDeg₁
  have hrightCap : S₂.used.card + (2 ^ (height + 1) - 2) ≤ M := by
    rw [L.used_card, P.used_card, hS₀used]
    simp
    omega
  have hrightS₁ : P.endpoint ∈ S₁.used := P.endpoint_used
  have hrightS₂ : P.endpoint ∈ S₂.used := L.used_mono hrightS₁
  have hrightDeg₂ : S₂.deg P.endpoint ≤ 1 := by
    rw [L.preserve hrightS₁ hrootRightNe]
    exact P.endpoint_deg
  obtain ⟨S₃, ⟨R⟩⟩ := ExtendableState.binary_fan hexp hM S₂ P.endpoint height
    hrightCap hrightS₂ hrightDeg₂
  have hS₁S₂ : S₁.used ⊆ S₂.used := L.used_mono
  have hS₂S₃ : S₂.used ⊆ S₃.used := R.used_mono
  have hS₁S₃ : S₁.used ⊆ S₃.used := fun _ hv => hS₂S₃ (hS₁S₂ hv)
  have hLsubS₃ : L.leaves ⊆ S₃.used := fun _ hv => hS₂S₃ (L.leaves_used hv)
  have hdisj : Disjoint L.leaves R.leaves := by
    rw [Finset.disjoint_left]
    intro a haL haR
    have haS₂ : a ∈ S₂.used := L.leaves_used haL
    exact (Nat.ne_of_gt hh) (R.leaf_old haR haS₂).1
  refine ⟨{
    leftLeaves := L.leaves
    rightLeaves := R.leaves
    rootLeft := root
    rootRight := P.endpoint
    core := S₁.used
    leftBase := S₂.used
    support := S₃.used
    core_subset_leftBase := hS₁S₂
    leftBase_subset_support := hS₂S₃
    card_left := L.card_leaves
    card_right := R.card_leaves
    leftLeaves_subset := L.leaves_used
    rightLeaves_subset := R.leaves_used
    disjoint_leaves := hdisj
    centerPath := by simpa [hS₀used] using P.path
    leftPaths := fun _ ha => L.paths ha
    rightPaths := fun _ hb => R.paths hb }⟩

end

end

/-! ### Upstream module `ErdosProblems/Erdos720/Prune.lean` -/

section
section

open _root_.Finset _root_.SimpleGraph

variable {V : Type*}

noncomputable def subtypeFinset {Z : Finset V} (S : Finset {v // v ∈ Z}) : Finset V :=
  S.map ⟨Subtype.val, Subtype.val_injective⟩

@[simp] lemma mem_subtypeFinset {Z : Finset V} {S : Finset {v // v ∈ Z}} {v : V} :
    v ∈ subtypeFinset S ↔ ∃ h : v ∈ Z, (⟨v, h⟩ : {v // v ∈ Z}) ∈ S := by
  classical
  simp [subtypeFinset]

lemma card_subtypeFinset {Z : Finset V} (S : Finset {v // v ∈ Z}) :
    (subtypeFinset S).card = S.card := by
  classical
  simp [subtypeFinset]

lemma subtypeFinset_subset {Z : Finset V} (S : Finset {v // v ∈ Z}) :
    subtypeFinset S ⊆ Z := by
  intro v hv
  simpa using (mem_subtypeFinset.mp hv).choose

variable [Fintype V] [DecidableEq V]

lemma induced_neighbors_map {G : SimpleGraph V} {Z : Finset V}
    (S : Finset {v // v ∈ Z}) :
    subtypeFinset (setNeighbors (G.induce (↑Z : Set V)) S) =
      setNeighbors G (subtypeFinset S) ∩ Z := by
  classical
  ext v
  constructor
  · intro hv
    obtain ⟨hvZ, hvN⟩ := mem_subtypeFinset.mp hv
    obtain ⟨x, hxS, hxv⟩ := mem_setNeighbors.mp hvN
    apply mem_inter.mpr
    refine ⟨mem_setNeighbors.mpr ?_, hvZ⟩
    exact ⟨x.1, mem_subtypeFinset.mpr ⟨x.2, hxS⟩, hxv⟩
  · intro hv
    obtain ⟨hvN, hvZ⟩ := mem_inter.mp hv
    obtain ⟨x, hxS, hxv⟩ := mem_setNeighbors.mp hvN
    obtain ⟨hxZ, hxSub⟩ := mem_subtypeFinset.mp hxS
    apply mem_subtypeFinset.mpr
    refine ⟨hvZ, mem_setNeighbors.mpr ?_⟩
    exact ⟨⟨x, hxZ⟩, hxSub, hxv⟩

lemma card_induced_neighbors {G : SimpleGraph V} {Z : Finset V}
    (S : Finset {v // v ∈ Z}) :
    (setNeighbors (G.induce (↑Z : Set V)) S).card =
      (setNeighbors G (subtypeFinset S) ∩ Z).card := by
  rw [← induced_neighbors_map S, card_subtypeFinset]

/-- Deleting one maximal poorly expanding set leaves a large induced
4-expander.  The constants are chosen for the later double-binary-tree
connector. -/
lemma prune_bipartite_no_hole (G : SimpleGraph V) (X Y : Finset V) (m : ℕ)
    (hm : 1 ≤ m) (hXY : Disjoint X Y) (hcover : X ∪ Y = univ)
    (hXcard : X.card = 128 * m) (hYcard : Y.card = 128 * m)
    (hnoHole : ∀ A B : Finset V, A ⊆ X → B ⊆ Y →
      A.card = m → B.card = m → ∃ a ∈ A, ∃ b ∈ B, G.Adj a b) :
    ∃ Z : Finset V, 118 * m ≤ Z.card ∧ Nonempty {v // v ∈ Z} ∧
      ∀ S : Finset {v // v ∈ Z}, S.card ≤ 18 * m →
        4 * S.card ≤ (setNeighbors (G.induce (↑Z : Set V)) S).card := by
  classical
  let candidates : Finset (Finset V) := Finset.univ.filter fun W =>
    W = ∅ ∨ (W.card ≤ 20 * m ∧ (setNeighbors G W).card < 4 * W.card)
  have hempty : ∅ ∈ candidates := by simp [candidates]
  let sizes : Finset ℕ := candidates.image Finset.card
  have hsizes : sizes.Nonempty := ⟨0, by
    exact mem_image.mpr ⟨∅, hempty, by simp⟩⟩
  let q := sizes.max' hsizes
  have hqmem : q ∈ sizes := max'_mem _ _
  obtain ⟨W, hWcand, hWcard⟩ := mem_image.mp hqmem
  have hmax : ∀ U ∈ candidates, U.card ≤ W.card := by
    intro U hU
    have hUc : U.card ∈ sizes := mem_image.mpr ⟨U, hU, rfl⟩
    rw [hWcard]
    exact le_max' sizes U.card hUc
  have hWdescr : W = ∅ ∨
      (W.card ≤ 20 * m ∧ (setNeighbors G W).card < 4 * W.card) := by
    simpa [candidates] using hWcand
  have hWsmall : W.card < 2 * m := by
    rcases hWdescr with rfl | hbad
    · simpa using (show 0 < 2 * m by omega)
    · by_contra hnot
      have htwo : 2 * m ≤ W.card := Nat.le_of_not_gt hnot
      have hWXUY : W = (W ∩ X) ∪ (W ∩ Y) := by
        ext v
        constructor
        · intro hvW
          have hvcover : v ∈ X ∪ Y := hcover.symm ▸ mem_univ v
          rcases mem_union.mp hvcover with hvX | hvY
          · exact mem_union_left _ (mem_inter.mpr ⟨hvW, hvX⟩)
          · exact mem_union_right _ (mem_inter.mpr ⟨hvW, hvY⟩)
        · intro hv
          rcases mem_union.mp hv with hv | hv
          · exact (mem_inter.mp hv).1
          · exact (mem_inter.mp hv).1
      have hparts : W.card = (W ∩ X).card + (W ∩ Y).card := by
        calc
          W.card = ((W ∩ X) ∪ (W ∩ Y)).card := congrArg card hWXUY
          _ = (W ∩ X).card + (W ∩ Y).card :=
            card_union_of_disjoint (hXY.mono inter_subset_right inter_subset_right)
      have hside : m ≤ (W ∩ X).card ∨ m ≤ (W ∩ Y).card := by omega
      have hN80 : (setNeighbors G W).card < 80 * m := by omega
      rcases hside with hside | hside
      · obtain ⟨A, hA, hAcard⟩ := exists_subset_card_eq hside
        have htarget : m ≤ (Y \ setNeighbors G W).card := by
          rw [Finset.card_sdiff]
          have hinter : (setNeighbors G W ∩ Y).card ≤ (setNeighbors G W).card :=
            card_le_card inter_subset_left
          rw [hYcard]
          omega
        obtain ⟨B, hB, hBcard⟩ := exists_subset_card_eq htarget
        obtain ⟨a, ha, b, hb, hab⟩ := hnoHole A B
          (hA.trans inter_subset_right) (hB.trans sdiff_subset) hAcard hBcard
        have haW : a ∈ W := inter_subset_left (hA ha)
        have hbnot : b ∉ setNeighbors G W := (mem_sdiff.mp (hB hb)).2
        exact hbnot (mem_setNeighbors.mpr ⟨a, haW, hab⟩)
      · obtain ⟨B, hB, hBcard⟩ := exists_subset_card_eq hside
        have htarget : m ≤ (X \ setNeighbors G W).card := by
          rw [Finset.card_sdiff]
          have hinter : (setNeighbors G W ∩ X).card ≤ (setNeighbors G W).card :=
            card_le_card inter_subset_left
          rw [hXcard]
          omega
        obtain ⟨A, hA, hAcard⟩ := exists_subset_card_eq htarget
        obtain ⟨a, ha, b, hb, hab⟩ := hnoHole A B
          (hA.trans sdiff_subset) (hB.trans inter_subset_right) hAcard hBcard
        have hbW : b ∈ W := inter_subset_left (hB hb)
        have hanot : a ∉ setNeighbors G W := (mem_sdiff.mp (hA ha)).2
        exact hanot (mem_setNeighbors.mpr ⟨b, hbW, (G.adj_comm _ _).mp hab⟩)
  have hNW : (setNeighbors G W).card ≤ 4 * W.card := by
    rcases hWdescr with rfl | hbad
    · simp
    · exact Nat.le_of_lt hbad.2
  let Z := univ \ (W ∪ setNeighbors G W)
  have hremoved : (W ∪ setNeighbors G W).card < 10 * m := by
    calc
      (W ∪ setNeighbors G W).card
          ≤ W.card + (setNeighbors G W).card := card_union_le _ _
      _ ≤ W.card + 4 * W.card := Nat.add_le_add_left hNW _
      _ < 10 * m := by omega
  have hVcard : Fintype.card V = 256 * m := by
    rw [← card_univ, ← hcover, card_union_of_disjoint hXY, hXcard, hYcard]
    omega
  have hZcard : 118 * m ≤ Z.card := by
    rw [show Z = univ \ (W ∪ setNeighbors G W) by rfl,
      card_sdiff_of_subset (subset_univ _), card_univ, hVcard]
    omega
  have hZnonempty : Nonempty {v // v ∈ Z} := by
    have : 0 < Z.card := by omega
    obtain ⟨z, hz⟩ := card_pos.mp this
    exact ⟨⟨z, hz⟩⟩
  refine ⟨Z, hZcard, hZnonempty, ?_⟩
  intro S hScard
  rw [card_induced_neighbors]
  let U := subtypeFinset S
  have hUcard : U.card = S.card := card_subtypeFinset S
  by_contra hfail
  have hbadrem : (setNeighbors G U ∩ Z).card < 4 * U.card := by
    have hraw : (setNeighbors G (subtypeFinset S) ∩ Z).card < 4 * S.card := by
      omega
    simpa [U, hUcard] using hraw
  have hUW : Disjoint U W := by
    rw [Finset.disjoint_left]
    intro v hvU hvW
    have hvZ := subtypeFinset_subset S hvU
    exact (mem_sdiff.mp hvZ).2 (mem_union_left _ hvW)
  let T := W ∪ U
  have hTcard : T.card = W.card + U.card := by
    rw [show T = W ∪ U by rfl, card_union_of_disjoint hUW.symm]
  have hTsmall : T.card ≤ 20 * m := by
    rw [hTcard, hUcard]
    omega
  have hNsub : setNeighbors G T ⊆
      setNeighbors G W ∪ (setNeighbors G U ∩ Z) := by
    intro v hv
    rw [show T = W ∪ U by rfl, setNeighbors_union] at hv
    rcases mem_union.mp hv with hvW | hvU
    · exact mem_union_left _ hvW
    · by_cases hvZ : v ∈ Z
      · exact mem_union_right _ (mem_inter.mpr ⟨hvU, hvZ⟩)
      · have hvRemoved : v ∈ W ∪ setNeighbors G W := by
          have : v ∈ (univ \ Z) := mem_sdiff.mpr ⟨mem_univ _, hvZ⟩
          simpa [Z] using this
        rcases mem_union.mp hvRemoved with hvWin | hvNW
        · exfalso
          obtain ⟨u, hu, huv⟩ := mem_setNeighbors.mp hvU
          have huZ := subtypeFinset_subset S hu
          exact (mem_sdiff.mp huZ).2 (mem_union_right _
            (mem_setNeighbors.mpr ⟨v, hvWin, (G.adj_comm _ _).mp huv⟩))
        · exact mem_union_left _ hvNW
  have hTbad : (setNeighbors G T).card < 4 * T.card := by
    have hc := card_le_card hNsub
    have hu := card_union_le (setNeighbors G W) (setNeighbors G U ∩ Z)
    rw [hTcard]
    omega
  have hTcand : T ∈ candidates := by
    exact mem_filter.mpr ⟨mem_univ _, Or.inr ⟨hTsmall, hTbad⟩⟩
  have hUpos : 0 < U.card := by
    by_contra hzero
    have : U = ∅ := card_eq_zero.mp (Nat.eq_zero_of_not_pos hzero)
    rw [this, setNeighbors_empty, empty_inter] at hbadrem
    simp at hbadrem
  have hlarger : W.card < T.card := by rw [hTcard]; omega
  exact (not_lt_of_ge (hmax T hTcand)) hlarger

end

end

/-! ### Upstream module `ErdosProblems/Erdos720/Join.lean` -/

section
section

open _root_.Finset _root_.SimpleGraph
open ExtendableState

variable {V : Type*}

/-- A simple path represented by a vertex list, with specified endpoints and
exactly the specified number of edges. -/
def ExactSimplePath (G : SimpleGraph V) (first : V) (length : ℕ) (last : V) : Prop :=
  ∃ l : List V, l.Nodup ∧ l.IsChain G.Adj ∧ l.length = length + 1 ∧
    l.head? = some first ∧ l.getLast? = some last

lemma isChain_append_tail {α : Type*} {R : α → α → Prop}
    {l r : List α} {x : α} (hl : l.IsChain R) (hr : r.IsChain R)
    (hlast : l.getLast? = some x) (hrhead : r.head? = some x) :
    (l ++ r.tail).IsChain R := by
  obtain ⟨rs, rfl⟩ := List.head?_eq_some_iff.mp hrhead
  rw [List.isChain_append]
  refine ⟨hl, hr.tail, ?_⟩
  intro a ha b hb
  have ha' : a = x := (by simpa [hlast] using ha : x = a).symm
  subst a
  exact (List.isChain_cons.mp hr).1 b hb

lemma isChain_reverse_append_tail {α : Type*} {R : α → α → Prop}
    (hsymm : Std.Symm R) {l r : List α} {x : α}
    (hl : l.IsChain R) (hr : r.IsChain R)
    (hlhead : l.head? = some x) (hrhead : r.head? = some x) :
    (l.reverse ++ r.tail).IsChain R := by
  have hrev : l.reverse.IsChain R := by
    rw [List.isChain_reverse]
    exact hl.imp fun _ _ hab => hsymm.symm _ _ hab
  apply isChain_append_tail hrev hr
  · simpa only [List.getLast?_reverse] using hlhead
  · exact hrhead

lemma RobustConnector.exactSimplePath {height q : ℕ} (C : RobustConnector G height q)
    (hh : 0 < height) (hq : 0 < q) {a b : V}
    (ha : a ∈ C.leftLeaves) (hb : b ∈ C.rightLeaves) :
    ExactSimplePath G a (2 * height + q) b := by
  classical
  rcases C.leftPaths ha with
    ⟨l, hlnd, hlch, hllen, hlhead, hllast, hlsub, hlfresh⟩
  rcases C.centerPath with
    ⟨c, hcnd, hcch, hclen, hchead, hclast, hcsub, hcfresh⟩
  rcases C.rightPaths hb with
    ⟨r, hrnd, hrch, hrlen, hrhead, hrlast, hrsub, hrfresh⟩
  have hchain₁ : (l.reverse ++ c.tail).IsChain G.Adj :=
    isChain_reverse_append_tail ⟨fun _ _ h => (G.adj_comm _ _).mp h⟩
      hlch hcch hlhead hchead
  have hcne : c.length ≠ 1 := by omega
  have hctailLast : c.tail.getLast? = some C.rootRight := by
    rw [List.getLast?_tail, if_neg hcne, hclast]
  have hchain₁Last : (l.reverse ++ c.tail).getLast? = some C.rootRight := by
    rw [List.getLast?_append, hctailLast]
    rfl
  have hchain : ((l.reverse ++ c.tail) ++ r.tail).IsChain G.Adj :=
    isChain_append_tail hchain₁ hrch hchain₁Last hrhead
  have hcroot : C.rootLeft ∉ c.tail := by
    obtain ⟨cs, rfl⟩ := List.head?_eq_some_iff.mp hchead
    exact (List.nodup_cons.mp hcnd).1
  have hrroot : C.rootRight ∉ r.tail := by
    obtain ⟨rs, rfl⟩ := List.head?_eq_some_iff.mp hrhead
    exact (List.nodup_cons.mp hrnd).1
  have hsep₁ : ∀ x ∈ l.reverse, ∀ y ∈ c.tail, x ≠ y := by
    intro x hxl y hyc hxy
    subst y
    have hxl' : x ∈ l := List.mem_reverse.mp hxl
    have hxc : x ∈ c := by
      obtain ⟨cs, rfl⟩ := List.head?_eq_some_iff.mp hchead
      exact List.mem_cons_of_mem _ hyc
    have hxcore : x ∈ C.core := hcsub x hxc
    rcases hlfresh x hxl' with hxroot | hxout
    · exact hcroot (hxroot ▸ hyc)
    · exact hxout hxcore
  have hnd₁ : (l.reverse ++ c.tail).Nodup := by
    rw [List.nodup_append]
    exact ⟨List.nodup_reverse.mpr hlnd, hcnd.tail, hsep₁⟩
  have hsep₂ : ∀ x ∈ l.reverse ++ c.tail, ∀ y ∈ r.tail, x ≠ y := by
    intro x hx y hyr hxy
    subst y
    have hxr : x ∈ r := by
      obtain ⟨rs, rfl⟩ := List.head?_eq_some_iff.mp hrhead
      exact List.mem_cons_of_mem _ hyr
    rcases hrfresh x hxr with hxroot | hxout
    · exact hrroot (hxroot ▸ hyr)
    · apply hxout
      rcases List.mem_append.mp hx with hxl | hxc
      · exact hlsub x (List.mem_reverse.mp hxl)
      · exact C.core_subset_leftBase (hcsub x (by
          obtain ⟨cs, rfl⟩ := List.head?_eq_some_iff.mp hchead
          exact List.mem_cons_of_mem _ hxc))
  have hnd : ((l.reverse ++ c.tail) ++ r.tail).Nodup := by
    rw [List.nodup_append]
    exact ⟨hnd₁, hrnd.tail, hsep₂⟩
  have hrne : r.length ≠ 1 := by omega
  have hrtailLast : r.tail.getLast? = some b := by
    rw [List.getLast?_tail, if_neg hrne, hrlast]
  refine ⟨(l.reverse ++ c.tail) ++ r.tail, hnd, hchain, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_reverse, List.length_tail]
    omega
  · rw [List.head?_append, List.head?_append, List.head?_reverse, hllast]
    rfl
  · rw [List.getLast?_append, hrtailLast]
    rfl

lemma ExactSimplePath.cycleGraph_isContained {n : ℕ} (hn : 2 < n)
    {a b : V} (P : ExactSimplePath G a (n - 1) b) (hab : G.Adj a b) :
    cycleGraph n ⊑ G := by
  rcases P with ⟨l, hlnd, hlch, hllen, hlhead, hllast⟩
  obtain ⟨ls, rfl⟩ := List.head?_eq_some_iff.mp hlhead
  let hne : a :: ls ≠ [] := List.cons_ne_nil _ _
  have hlast : (a :: ls).getLast hne = b := by
    have h := hllast
    rw [List.getLast?_eq_getLast_of_ne_nil hne] at h
    exact Option.some.inj h
  let w₀ := Walk.ofSupport (G := G) (a :: ls) hne hlch
  let w : G.Walk a b := w₀.copy rfl hlast
  have hwsupport : w.support = a :: ls := by
    change (w₀.copy rfl hlast).support = a :: ls
    rw [Walk.support_copy]
    exact Walk.support_ofSupport hne hlch
  have hwpath : w.IsPath := by
    rw [Walk.isPath_def, hwsupport]
    exact hlnd
  have hwlen : w.length = n - 1 := by
    change (w₀.copy rfl hlast).length = n - 1
    rw [Walk.length_copy]
    change (Walk.ofSupport (G := G) (a :: ls) hne hlch).length = n - 1
    rw [Walk.length_ofSupport, hllen]
    omega
  have hclose : s(a, b) ∉ w.edges := by
    intro he
    have hone := hwpath.length_eq_one_of_mem_edges he
    rw [hwlen] at hone
    omega
  let c : G.Walk b b := Walk.cons hab.symm w
  have hcycle : c.IsCycle := by
    change (Walk.cons hab.symm w).IsCycle
    rw [Walk.cons_isCycle_iff]
    exact ⟨hwpath, by simpa [Sym2.eq_swap] using hclose⟩
  apply (cycleGraph_isContained_iff hn).2
  refine ⟨b, c, hcycle, ?_⟩
  change (Walk.cons hab.symm w).length = n
  simp [hwlen]
  omega

end

end

/-! ### Upstream module `ErdosProblems/Erdos720/CycleCore.lean` -/

section
section

open _root_.Finset _root_.SimpleGraph

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

noncomputable def sumLeftPart : Finset (A ⊕ B) :=
  Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩

noncomputable def sumRightPart : Finset (A ⊕ B) :=
  Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩

omit [Fintype B] [DecidableEq A] [DecidableEq B] in
@[simp] lemma mem_sumLeftPart {v : A ⊕ B} :
    v ∈ (sumLeftPart : Finset (A ⊕ B)) ↔ ∃ a, v = Sum.inl a := by
  classical
  simp [sumLeftPart, eq_comm]

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
@[simp] lemma mem_sumRightPart {v : A ⊕ B} :
    v ∈ (sumRightPart : Finset (A ⊕ B)) ↔ ∃ b, v = Sum.inr b := by
  classical
  simp [sumRightPart, eq_comm]

omit [DecidableEq A] [DecidableEq B] in
lemma sumParts_disjoint :
    Disjoint (sumLeftPart : Finset (A ⊕ B)) sumRightPart := by
  classical
  rw [Finset.disjoint_left]
  rintro (_ | _) <;> simp

lemma sumParts_cover :
    (sumLeftPart : Finset (A ⊕ B)) ∪ sumRightPart = univ := by
  classical
  ext (_ | _) <;> simp

omit [Fintype B] [DecidableEq A] [DecidableEq B] in
@[simp] lemma card_sumLeftPart :
    (sumLeftPart : Finset (A ⊕ B)).card = Fintype.card A := by
  classical
  simp [sumLeftPart]

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
@[simp] lemma card_sumRightPart :
    (sumRightPart : Finset (A ⊕ B)).card = Fintype.card B := by
  classical
  simp [sumRightPart]

lemma exists_bipartite_connector (m height q : ℕ) (hm : 1 ≤ m)
    (hh : 0 < height) (hq : 0 < q)
    (hcap : 1 + q + 2 * (2 ^ (height + 1) - 2) ≤ 9 * m)
    (G : SimpleGraph (Fin (128 * m) ⊕ Fin (128 * m)))
    (hnoHole : ∀ X Y : Finset (Fin (128 * m) ⊕ Fin (128 * m)),
      X ⊆ sumLeftPart → Y ⊆ sumRightPart → X.card = m → Y.card = m →
      ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y) :
    ∃ Z : Finset (Fin (128 * m) ⊕ Fin (128 * m)),
      Nonempty (RobustConnector (G.induce (↑Z : Set _)) height q) := by
  classical
  obtain ⟨Z, hZcard, hZnonempty, hZexp⟩ :=
    prune_bipartite_no_hole G sumLeftPart sumRightPart m hm
      sumParts_disjoint sumParts_cover (by simp) (by simp) hnoHole
  obtain ⟨root⟩ := hZnonempty
  refine ⟨Z, robust_connector (G.induce (↑Z : Set _)) (9 * m) height q root
    (by omega) hh hq hcap ?_⟩
  intro S hS
  exact hZexp S (by omega)

lemma ExactSimplePath.odd_end_flip {V : Type*}
    {G : SimpleGraph V} (X : Finset V)
    (hflip : ∀ ⦃u v⦄, G.Adj u v → (u ∈ X ↔ v ∉ X))
    (k : ℕ) {a b : V} (P : ExactSimplePath G a (2 * k + 1) b) :
    (a ∈ X ↔ b ∉ X) := by
  induction k generalizing a b with
  | zero =>
      rcases P with ⟨l, hnd, hch, hlen, hhead, hlast⟩
      obtain ⟨ls, rfl⟩ := List.head?_eq_some_iff.mp hhead
      cases ls with
      | nil => simp at hlen
      | cons x xs =>
          cases xs with
          | nil =>
              have hxb : x = b := by simpa using hlast
              subst x
              have hab : G.Adj a b := (List.isChain_cons.mp hch).1 b (by simp)
              exact hflip hab
          | cons y ys => simp at hlen
  | succ k ih =>
      rcases P with ⟨l, hnd, hch, hlen, hhead, hlast⟩
      obtain ⟨ls, rfl⟩ := List.head?_eq_some_iff.mp hhead
      cases ls with
      | nil => simp at hlen
      | cons x xs =>
          cases xs with
          | nil => simp at hlen
          | cons y ys =>
              have htail : ExactSimplePath G y (2 * k + 1) b := by
                refine ⟨y :: ys, hnd.tail.tail, hch.tail.tail, ?_, by simp, ?_⟩
                · simp only [List.length_cons] at hlen ⊢
                  omega
                · simpa using hlast
              have hay : a ∈ X ↔ y ∈ X := by
                have hax : a ∈ X ↔ x ∉ X :=
                  hflip ((List.isChain_cons.mp hch).1 x (by simp))
                have hxy : x ∈ X ↔ y ∉ X :=
                  hflip ((List.isChain_cons.mp hch.tail).1 y (by simp))
                tauto
              exact hay.trans (ih htail)

omit [Fintype B] [DecidableEq A] [DecidableEq B] in
lemma bipartite_adj_flip
    {G : SimpleGraph (A ⊕ B)} (hG : G ≤ completeBipartiteGraph A B)
    {u v : A ⊕ B} (huv : G.Adj u v) :
    (u ∈ (sumLeftPart : Finset (A ⊕ B)) ↔
      v ∉ (sumLeftPart : Finset (A ⊕ B))) := by
  have h := hG huv
  rcases u with u | u <;> rcases v with v | v <;> simp_all [completeBipartiteGraph]

omit [DecidableEq A] [DecidableEq B] in
lemma not_mem_sumLeftPart_iff {v : A ⊕ B} :
    v ∉ (sumLeftPart : Finset (A ⊕ B)) ↔ v ∈ sumRightPart := by
  rcases v with v | v <;> simp

lemma bipartite_connector_closes (m height q k : ℕ) (hm : 1 ≤ m)
    (hh : 0 < height) (hq : 0 < q) (hleaves : m ≤ 2 ^ height)
    (hodd : 2 * height + q = 2 * k + 1)
    (hcap : 1 + q + 2 * (2 ^ (height + 1) - 2) ≤ 9 * m)
    (G : SimpleGraph (Fin (128 * m) ⊕ Fin (128 * m)))
    (hG : G ≤ completeBipartiteGraph (Fin (128 * m)) (Fin (128 * m)))
    (hnoHole : ∀ X Y : Finset (Fin (128 * m) ⊕ Fin (128 * m)),
      X ⊆ sumLeftPart → Y ⊆ sumRightPart → X.card = m → Y.card = m →
      ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y) :
    cycleGraph (2 * height + q + 1) ⊑ G := by
  classical
  obtain ⟨Z, ⟨C⟩⟩ := exists_bipartite_connector m height q hm hh hq hcap G hnoHole
  let XL : Finset {v // v ∈ Z} := univ.filter fun v => v.1 ∈
    (sumLeftPart : Finset (Fin (128 * m) ⊕ Fin (128 * m)))
  have hflipZ : ∀ ⦃u v : {v // v ∈ Z}⦄,
      (G.induce (↑Z : Set _)).Adj u v → (u ∈ XL ↔ v ∉ XL) := by
    intro u v huv
    have h := bipartite_adj_flip hG huv
    simpa [XL] using h
  have hopposite : ∀ ⦃a b⦄, a ∈ C.leftLeaves → b ∈ C.rightLeaves →
      (a ∈ XL ↔ b ∉ XL) := by
    intro a b ha hb
    have P := C.exactSimplePath hh hq ha hb
    rw [hodd] at P
    exact P.odd_end_flip XL hflipZ k
  have hleftCard : m ≤ C.leftLeaves.card := by rw [C.card_left]; exact hleaves
  have hrightCard : m ≤ C.rightLeaves.card := by rw [C.card_right]; exact hleaves
  obtain ⟨a₀, ha₀⟩ := card_pos.mp (lt_of_lt_of_le (by omega) hleftCard)
  obtain ⟨b₀, hb₀⟩ := card_pos.mp (lt_of_lt_of_le (by omega) hrightCard)
  by_cases haSide : a₀ ∈ XL
  · have hleftSide : C.leftLeaves ⊆ XL := by
      intro a ha
      have haopp := hopposite ha hb₀
      have ha₀opp := hopposite ha₀ hb₀
      tauto
    have hrightSide : ∀ ⦃b⦄, b ∈ C.rightLeaves → b ∉ XL := by
      intro b hb
      exact (hopposite ha₀ hb).mp haSide
    obtain ⟨LA, hLA, hLAcard⟩ := exists_subset_card_eq hleftCard
    obtain ⟨RB, hRB, hRBcard⟩ := exists_subset_card_eq hrightCard
    have hLAleft : subtypeFinset LA ⊆
        (sumLeftPart : Finset (Fin (128 * m) ⊕ Fin (128 * m))) := by
      intro v hv
      obtain ⟨hvZ, hvLA⟩ := mem_subtypeFinset.mp hv
      have hvXL := hleftSide (hLA hvLA)
      simpa [XL] using hvXL
    have hRBright : subtypeFinset RB ⊆
        (sumRightPart : Finset (Fin (128 * m) ⊕ Fin (128 * m))) := by
      intro v hv
      obtain ⟨hvZ, hvRB⟩ := mem_subtypeFinset.mp hv
      exact not_mem_sumLeftPart_iff.mp (by
        simpa [XL] using hrightSide (hRB hvRB))
    obtain ⟨a, ha, b, hb, hab⟩ := hnoHole (subtypeFinset LA) (subtypeFinset RB)
      hLAleft hRBright (by simpa [card_subtypeFinset] using hLAcard)
      (by simpa [card_subtypeFinset] using hRBcard)
    obtain ⟨haZ, haLA⟩ := mem_subtypeFinset.mp ha
    obtain ⟨hbZ, hbRB⟩ := mem_subtypeFinset.mp hb
    have P : ExactSimplePath (G.induce (↑Z : Set _)) ⟨a, haZ⟩
        ((2 * height + q + 1) - 1) ⟨b, hbZ⟩ := by
      simpa using C.exactSimplePath hh hq (hLA haLA) (hRB hbRB)
    have hcycle := P.cycleGraph_isContained (n := 2 * height + q + 1) (by omega)
      (show (G.induce (↑Z : Set _)).Adj ⟨a, haZ⟩ ⟨b, hbZ⟩ from hab)
    exact hcycle.trans (Embedding.induce (G := G) (↑Z : Set _)).isContained
  · have hleftSide : ∀ ⦃a⦄, a ∈ C.leftLeaves → a ∉ XL := by
      intro a ha haXL
      have haopp := hopposite ha hb₀
      have ha₀opp := hopposite ha₀ hb₀
      tauto
    have hrightSide : C.rightLeaves ⊆ XL := by
      intro b hb
      have hbopp := hopposite ha₀ hb
      tauto
    obtain ⟨LA, hLA, hLAcard⟩ := exists_subset_card_eq hleftCard
    obtain ⟨RB, hRB, hRBcard⟩ := exists_subset_card_eq hrightCard
    have hRBleft : subtypeFinset RB ⊆
        (sumLeftPart : Finset (Fin (128 * m) ⊕ Fin (128 * m))) := by
      intro v hv
      obtain ⟨hvZ, hvRB⟩ := mem_subtypeFinset.mp hv
      simpa [XL] using hrightSide (hRB hvRB)
    have hLAright : subtypeFinset LA ⊆
        (sumRightPart : Finset (Fin (128 * m) ⊕ Fin (128 * m))) := by
      intro v hv
      obtain ⟨hvZ, hvLA⟩ := mem_subtypeFinset.mp hv
      apply not_mem_sumLeftPart_iff.mp
      simpa [XL] using hleftSide (hLA hvLA)
    obtain ⟨b, hb, a, ha, hba⟩ := hnoHole (subtypeFinset RB) (subtypeFinset LA)
      hRBleft hLAright (by simpa [card_subtypeFinset] using hRBcard)
      (by simpa [card_subtypeFinset] using hLAcard)
    obtain ⟨hbZ, hbRB⟩ := mem_subtypeFinset.mp hb
    obtain ⟨haZ, haLA⟩ := mem_subtypeFinset.mp ha
    have P : ExactSimplePath (G.induce (↑Z : Set _)) ⟨a, haZ⟩
        ((2 * height + q + 1) - 1) ⟨b, hbZ⟩ := by
      simpa using C.exactSimplePath hh hq (hLA haLA) (hRB hbRB)
    have hcycle := P.cycleGraph_isContained (n := 2 * height + q + 1) (by omega)
      (show (G.induce (↑Z : Set _)).Adj ⟨a, haZ⟩ ⟨b, hbZ⟩ from hba.symm)
    exact hcycle.trans (Embedding.induce (G := G) (↑Z : Set _)).isContained

lemma exists_common_external_vertex {V W : Type*}
    [Fintype W]
    (m : ℕ) (hm : 1 ≤ m) (hW : Fintype.card W = 2 * m - 1)
    (L R : Finset V) (hL : m ≤ L.card) (hR : m ≤ R.card)
    (E : V → W → Prop)
    (hnoL : ∀ A : Finset V, A ⊆ L → A.card = m →
      ∀ B : Finset W, B.card = m → ∃ a ∈ A, ∃ b ∈ B, E a b)
    (hnoR : ∀ A : Finset V, A ⊆ R → A.card = m →
      ∀ B : Finset W, B.card = m → ∃ a ∈ A, ∃ b ∈ B, E a b) :
    ∃ l ∈ L, ∃ r ∈ R, ∃ z : W, E l z ∧ E r z := by
  classical
  let NL : Finset W := univ.filter fun z => ∃ l ∈ L, E l z
  let NR : Finset W := univ.filter fun z => ∃ r ∈ R, E r z
  have hNL : m ≤ NL.card := by
    by_contra hbad
    have hcomp : m ≤ (univ \ NL).card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, hW]
      omega
    obtain ⟨A, hA, hAcard⟩ := exists_subset_card_eq hL
    obtain ⟨B, hB, hBcard⟩ := exists_subset_card_eq hcomp
    obtain ⟨a, ha, z, hz, haz⟩ := hnoL A hA hAcard B hBcard
    have hzcomp := hB hz
    exact (mem_sdiff.mp hzcomp).2
      (mem_filter.mpr ⟨mem_univ z, a, hA ha, haz⟩)
  have hNR : m ≤ NR.card := by
    by_contra hbad
    have hcomp : m ≤ (univ \ NR).card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, hW]
      omega
    obtain ⟨A, hA, hAcard⟩ := exists_subset_card_eq hR
    obtain ⟨B, hB, hBcard⟩ := exists_subset_card_eq hcomp
    obtain ⟨a, ha, z, hz, haz⟩ := hnoR A hA hAcard B hBcard
    have hzcomp := hB hz
    exact (mem_sdiff.mp hzcomp).2
      (mem_filter.mpr ⟨mem_univ z, a, hA ha, haz⟩)
  have hinter : (NL ∩ NR).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hempty
    have hcardInter : (NL ∩ NR).card = 0 := by simp [hempty]
    have hunion : (NL ∪ NR).card ≤ Fintype.card W := by
      simpa using card_le_card (subset_univ (NL ∪ NR))
    have hadd := card_union_add_card_inter NL NR
    rw [hcardInter, add_zero] at hadd
    rw [hW] at hunion
    omega
  obtain ⟨z, hz⟩ := hinter
  obtain ⟨hzNL, hzNR⟩ := mem_inter.mp hz
  obtain ⟨l, hl, hlz⟩ := (mem_filter.mp hzNL).2
  obtain ⟨r, hr, hrz⟩ := (mem_filter.mp hzNR).2
  exact ⟨l, hl, r, hr, z, hlz, hrz⟩

end

end

/-! ### Upstream module `ErdosProblems/Erdos720/OddCycle.lean` -/

section
section

open _root_.Finset _root_.SimpleGraph

lemma tripartite_connector_two_edge_closes (m height q : ℕ) (hm : 1 ≤ m)
    (hh : 0 < height) (hq : 0 < q) (hleaves : m ≤ 2 ^ height)
    (hcap : 1 + q + 2 * (2 ^ (height + 1) - 2) ≤ 9 * m)
    (R : SimpleGraph
      ((Fin (128 * m) ⊕ Fin (128 * m)) ⊕ Fin (2 * m - 1)))
    (hXY : ∀ X Y : Finset (Fin (128 * m) ⊕ Fin (128 * m)),
      X ⊆ sumLeftPart → Y ⊆ sumRightPart → X.card = m → Y.card = m →
      ∃ x ∈ X, ∃ y ∈ Y, R.Adj (Sum.inl x) (Sum.inl y))
    (hVW : ∀ X : Finset (Fin (128 * m) ⊕ Fin (128 * m)), X.card = m →
      ∀ W : Finset (Fin (2 * m - 1)), W.card = m →
      ∃ x ∈ X, ∃ z ∈ W, R.Adj (Sum.inl x) (Sum.inr z)) :
    cycleGraph (2 * height + q + 2) ⊑ R := by
  classical
  let K := completeBipartiteGraph (Fin (128 * m)) (Fin (128 * m))
  let G := (R.comap (fun v => Sum.inl v)) ⊓ K
  have hnoHole : ∀ X Y : Finset (Fin (128 * m) ⊕ Fin (128 * m)),
      X ⊆ sumLeftPart → Y ⊆ sumRightPart → X.card = m → Y.card = m →
      ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y := by
    intro X Y hX hY hXcard hYcard
    obtain ⟨x, hx, y, hy, hxy⟩ := hXY X Y hX hY hXcard hYcard
    refine ⟨x, hx, y, hy, ?_⟩
    refine ⟨hxy, ?_⟩
    obtain ⟨x', rfl⟩ := mem_sumLeftPart.mp (hX hx)
    obtain ⟨y', rfl⟩ := mem_sumRightPart.mp (hY hy)
    simp [K]
  obtain ⟨Z, ⟨C⟩⟩ := exists_bipartite_connector m height q hm hh hq hcap G hnoHole
  let E : {v // v ∈ Z} → Fin (2 * m - 1) → Prop :=
    fun v z => R.Adj (Sum.inl v.1) (Sum.inr z)
  let : DecidableRel E := fun _ _ => Classical.propDecidable _
  have hleftCard : m ≤ C.leftLeaves.card := by rw [C.card_left]; exact hleaves
  have hrightCard : m ≤ C.rightLeaves.card := by rw [C.card_right]; exact hleaves
  have hnoL : ∀ A : Finset {v // v ∈ Z}, A ⊆ C.leftLeaves → A.card = m →
      ∀ B : Finset (Fin (2 * m - 1)), B.card = m →
      ∃ a ∈ A, ∃ z ∈ B, E a z := by
    intro A hA hAcard B hBcard
    obtain ⟨a, ha, z, hz, haz⟩ := hVW (subtypeFinset A)
      (by simpa [card_subtypeFinset] using hAcard) B hBcard
    obtain ⟨haZ, haA⟩ := mem_subtypeFinset.mp ha
    exact ⟨⟨a, haZ⟩, haA, z, hz, haz⟩
  have hnoR : ∀ A : Finset {v // v ∈ Z}, A ⊆ C.rightLeaves → A.card = m →
      ∀ B : Finset (Fin (2 * m - 1)), B.card = m →
      ∃ a ∈ A, ∃ z ∈ B, E a z := by
    intro A hA hAcard B hBcard
    obtain ⟨a, ha, z, hz, haz⟩ := hVW (subtypeFinset A)
      (by simpa [card_subtypeFinset] using hAcard) B hBcard
    obtain ⟨haZ, haA⟩ := mem_subtypeFinset.mp ha
    exact ⟨⟨a, haZ⟩, haA, z, hz, haz⟩
  obtain ⟨a, ha, b, hb, z, haz, hbz⟩ :=
    exists_common_external_vertex m hm (by simp) C.leftLeaves C.rightLeaves
      hleftCard hrightCard E hnoL hnoR
  rcases C.exactSimplePath hh hq ha hb with
    ⟨l, hlnd, hlch, hllen, hlhead, hllast⟩
  let f : {v // v ∈ Z} →
      ((Fin (128 * m) ⊕ Fin (128 * m)) ⊕ Fin (2 * m - 1)) :=
    fun v => Sum.inl v.1
  have hfinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    exact Sum.inl.inj hxy
  have hmapnd : (l.map f).Nodup := hlnd.map hfinj
  have hmapch : (l.map f).IsChain R.Adj := by
    rw [List.isChain_map]
    apply hlch.imp
    intro u v huv
    exact huv.1
  have hzfresh : Sum.inr z ∉ l.map f := by simp [f]
  have hnd : (l.map f ++ [Sum.inr z]).Nodup := by
    rw [List.nodup_append]
    simp [hmapnd]
  have hch : (l.map f ++ [Sum.inr z]).IsChain R.Adj := by
    rw [List.isChain_append]
    refine ⟨hmapch, by simp, ?_⟩
    intro x hx y hy
    have hy' : y = Sum.inr z := (by simpa using hy : Sum.inr z = y).symm
    subst y
    have hx' : x = f b :=
      (by simpa [List.getLast?_map, hllast] using hx : f b = x).symm
    subst x
    exact hbz
  have P : ExactSimplePath R (f a) ((2 * height + q + 2) - 1) (Sum.inr z) := by
    refine ⟨l.map f ++ [Sum.inr z], hnd, hch, ?_, ?_, ?_⟩
    · simp [hllen]
    · simp [List.head?_map, hlhead, f]
    · simp
  apply P.cycleGraph_isContained (n := 2 * height + q + 2) (by omega)
  exact haz

end

end

/-! ### Upstream module `ErdosProblems/Erdos720/Tripartite.lean` -/

section
section

open _root_.Finset _root_.SimpleGraph

lemma tripartite_noHole_cycle (m height n : ℕ) (hm : 1 ≤ m)
    (hn : 3 ≤ n) (hnm : n ≤ m) (hh : 0 < height)
    (hpowLo : m ≤ 2 ^ height) (hpowHi : 2 ^ height ≤ 2 * m)
    (hgap : 2 * height + 2 < n)
    (R : SimpleGraph
      ((Fin (128 * m) ⊕ Fin (128 * m)) ⊕ Fin (2 * m - 1)))
    (hnoHole : ∀ X Y : Finset
        ((Fin (128 * m) ⊕ Fin (128 * m)) ⊕ Fin (2 * m - 1)),
      Disjoint X Y → X.card = m → Y.card = m →
      ∃ x ∈ X, ∃ y ∈ Y, R.Adj x y) :
    cycleGraph n ⊑ R := by
  classical
  let e : (Fin (128 * m) ⊕ Fin (128 * m)) ↪
      ((Fin (128 * m) ⊕ Fin (128 * m)) ⊕ Fin (2 * m - 1)) :=
    Function.Embedding.inl
  have hpowSucc : 2 ^ (height + 1) ≤ 4 * m := by
    rw [pow_succ]
    omega
  rcases Nat.even_or_odd n with heven | hodd
  · obtain ⟨t, ht⟩ := heven
    let q := n - 1 - 2 * height
    have hq : 0 < q := by omega
    have hcap : 1 + q + 2 * (2 ^ (height + 1) - 2) ≤ 9 * m := by
      dsimp [q]
      omega
    let K := completeBipartiteGraph (Fin (128 * m)) (Fin (128 * m))
    let G := (R.comap (fun v => Sum.inl v)) ⊓ K
    have hG : G ≤ K := inf_le_right
    have hredHole : ∀ X Y : Finset (Fin (128 * m) ⊕ Fin (128 * m)),
        X ⊆ sumLeftPart → Y ⊆ sumRightPart → X.card = m → Y.card = m →
        ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y := by
      intro X Y hX hY hXcard hYcard
      have hXY : Disjoint X Y := sumParts_disjoint.mono hX hY
      obtain ⟨x, hx, y, hy, hxy⟩ := hnoHole (X.map e) (Y.map e)
        ((Finset.disjoint_map e).2 hXY) (by simpa using hXcard) (by simpa using hYcard)
      rcases Finset.mem_map.mp hx with ⟨x', hx', hxeq⟩
      rcases Finset.mem_map.mp hy with ⟨y', hy', hyeq⟩
      subst x
      subst y
      refine ⟨x', hx', y', hy', hxy, ?_⟩
      obtain ⟨u, rfl⟩ := mem_sumLeftPart.mp (hX hx')
      obtain ⟨v, rfl⟩ := mem_sumRightPart.mp (hY hy')
      simp [K]
    have hcycleG := bipartite_connector_closes m height q (t - 1) hm hh hq hpowLo
      (by dsimp [q]; omega) hcap G hG hredHole
    have hcycleG' : cycleGraph n ⊑ G := by
      have heq : 2 * height + q + 1 = n := by dsimp [q]; omega
      rw [heq] at hcycleG
      exact hcycleG
    have htoComap : G ⊑ R.comap (fun v => Sum.inl v) :=
      IsContained.of_le inf_le_left
    have htoR : R.comap (fun v => Sum.inl v) ⊑ R :=
      (Embedding.comap e R).isContained
    exact hcycleG'.trans (htoComap.trans htoR)
  · obtain ⟨t, ht⟩ := hodd
    let q := n - 2 - 2 * height
    have hq : 0 < q := by omega
    have hcap : 1 + q + 2 * (2 ^ (height + 1) - 2) ≤ 9 * m := by
      dsimp [q]
      omega
    have hXY : ∀ X Y : Finset (Fin (128 * m) ⊕ Fin (128 * m)),
        X ⊆ sumLeftPart → Y ⊆ sumRightPart → X.card = m → Y.card = m →
        ∃ x ∈ X, ∃ y ∈ Y, R.Adj (Sum.inl x) (Sum.inl y) := by
      intro X Y hX hY hXcard hYcard
      have hdisj : Disjoint X Y := sumParts_disjoint.mono hX hY
      obtain ⟨x, hx, y, hy, hxy⟩ := hnoHole (X.map e) (Y.map e)
        ((Finset.disjoint_map e).2 hdisj) (by simpa using hXcard) (by simpa using hYcard)
      rcases Finset.mem_map.mp hx with ⟨x', hx', hxeq⟩
      rcases Finset.mem_map.mp hy with ⟨y', hy', hyeq⟩
      subst x
      subst y
      exact ⟨x', hx', y', hy', hxy⟩
    have hVW : ∀ X : Finset (Fin (128 * m) ⊕ Fin (128 * m)), X.card = m →
        ∀ W : Finset (Fin (2 * m - 1)), W.card = m →
        ∃ x ∈ X, ∃ z ∈ W, R.Adj (Sum.inl x) (Sum.inr z) := by
      intro X hXcard W hWcard
      obtain ⟨x, hx, z, hz, hxz⟩ := hnoHole (X.map e)
        (W.map Function.Embedding.inr) (Finset.disjoint_map_inl_map_inr X W)
        (by simpa using hXcard) (by simpa using hWcard)
      rcases Finset.mem_map.mp hx with ⟨x', hx', hxeq⟩
      rcases Finset.mem_map.mp hz with ⟨z', hz', hzeq⟩
      subst x
      subst z
      exact ⟨x', hx', z', hz', hxz⟩
    have hcycle := tripartite_connector_two_edge_closes m height q hm hh hq hpowLo
      hcap R hXY hVW
    have heq : 2 * height + q + 2 = n := by dsimp [q]; omega
    rw [heq] at hcycle
    exact hcycle

lemma tripartite_cycle_or_hole (m height n : ℕ) (hm : 1 ≤ m)
    (hn : 3 ≤ n) (hnm : n ≤ m) (hh : 0 < height)
    (hpowLo : m ≤ 2 ^ height) (hpowHi : 2 ^ height ≤ 2 * m)
    (hgap : 2 * height + 2 < n)
    (R : SimpleGraph
      ((Fin (128 * m) ⊕ Fin (128 * m)) ⊕ Fin (2 * m - 1))) :
    cycleGraph n ⊑ R ∨
      ∃ X Y : Finset
          ((Fin (128 * m) ⊕ Fin (128 * m)) ⊕ Fin (2 * m - 1)),
        Disjoint X Y ∧ X.card = m ∧ Y.card = m ∧
          ∀ x ∈ X, ∀ y ∈ Y, ¬ R.Adj x y := by
  classical
  by_cases hnoHole : ∀ X Y : Finset
      ((Fin (128 * m) ⊕ Fin (128 * m)) ⊕ Fin (2 * m - 1)),
      Disjoint X Y → X.card = m → Y.card = m →
      ∃ x ∈ X, ∃ y ∈ Y, R.Adj x y
  · exact Or.inl (tripartite_noHole_cycle m height n hm hn hnm hh hpowLo hpowHi
      hgap R hnoHole)
  · right
    push Not at hnoHole
    obtain ⟨X, Y, hdisj, hXcard, hYcard, hnone⟩ := hnoHole
    exact ⟨X, Y, hdisj, hXcard, hYcard, hnone⟩

end

end

/-! ### Upstream module `ErdosProblems/Erdos720/Arithmetic.lean` -/

section
section

lemma linear_le_pow_two (C t : ℕ) (hC : 1 ≤ C) (ht : 16 * C ≤ t) :
    C * (4 * t + 3) ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base =>
      calc
        C * (4 * (16 * C) + 3) ≤ 2 * (8 * C) ^ 2 + 1 := by nlinarith
        _ ≤ 2 ^ (2 * (8 * C)) := Nat.two_mul_sq_add_one_le_two_pow_two_mul _
        _ = 2 ^ (16 * C) := by congr 1; omega
  | succ t ht ih =>
      calc
        C * (4 * (t + 1) + 3) ≤ 2 * (C * (4 * t + 3)) := by nlinarith
        _ ≤ 2 * 2 ^ t := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (t + 1) := by rw [pow_succ]; omega

lemma mul_le_two_pow_quarter {C n : ℕ} (hC : 1 ≤ C)
    (hn : 64 * C ≤ n) : C * n ≤ 2 ^ (n / 4) := by
  have ht : 16 * C ≤ n / 4 := by omega
  calc
    C * n ≤ C * (4 * (n / 4) + 3) := by
      apply Nat.mul_le_mul_left
      omega
    _ ≤ 2 ^ (n / 4) := linear_le_pow_two C (n / 4) hC ht

lemma clog_mul_le_quarter {c n : ℕ} (hc : c ≤ 258) (hn : 16512 ≤ n) :
    Nat.clog 2 (c * n) ≤ n / 4 := by
  apply Nat.clog_le_of_le_pow
  calc
    c * n ≤ 258 * n := Nat.mul_le_mul_right n hc
    _ ≤ 2 ^ (n / 4) := mul_le_two_pow_quarter (C := 258) (by omega) (by omega)

lemma pow_clog_two_bounds {m : ℕ} (hm : 2 ≤ m) :
    m ≤ 2 ^ Nat.clog 2 m ∧ 2 ^ Nat.clog 2 m ≤ 2 * m := by
  have hlo : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by omega) m
  have hh : 0 < Nat.clog 2 m := Nat.clog_pos (by omega) (by omega)
  have hpred : 2 ^ (Nat.clog 2 m).pred < m :=
    Nat.pow_pred_clog_lt_self (by omega) (by omega)
  have hsucc : (Nat.clog 2 m).pred + 1 = Nat.clog 2 m := by
    simpa [Nat.succ_eq_add_one] using Nat.succ_pred_eq_of_pos hh
  refine ⟨hlo, ?_⟩
  rw [← hsucc, pow_succ]
  omega

lemma clog_height_data {c n : ℕ} (hcpos : 1 ≤ c) (hc : c ≤ 258)
    (hn : 16512 ≤ n) :
    let m := c * n
    let height := Nat.clog 2 m
    1 ≤ m ∧ n ≤ m ∧ 0 < height ∧
      m ≤ 2 ^ height ∧ 2 ^ height ≤ 2 * m ∧ 2 * height + 2 < n := by
  dsimp
  have hm : 2 ≤ c * n := by nlinarith
  have hb := pow_clog_two_bounds hm
  have hheight := clog_mul_le_quarter hc hn
  have hh : 0 < Nat.clog 2 (c * n) := Nat.clog_pos (by omega) (by nlinarith)
  refine ⟨by omega, by nlinarith, hh, hb.1, hb.2, ?_⟩
  omega

lemma clog_height_data_between {m n : ℕ} (hn : 16512 ≤ n)
    (hnm : n ≤ m) (hmn : m ≤ 258 * n) :
    let height := Nat.clog 2 m
    1 ≤ m ∧ n ≤ m ∧ 0 < height ∧
      m ≤ 2 ^ height ∧ 2 ^ height ≤ 2 * m ∧ 2 * height + 2 < n := by
  dsimp
  have hm : 2 ≤ m := by omega
  have hb := pow_clog_two_bounds hm
  have hheight : Nat.clog 2 m ≤ n / 4 := by
    apply Nat.clog_le_of_le_pow
    exact hmn.trans (mul_le_two_pow_quarter (C := 258) (by omega) (by omega))
  have hh : 0 < Nat.clog 2 m := Nat.clog_pos (by omega) (by omega)
  refine ⟨by omega, hnm, hh, hb.1, hb.2, ?_⟩
  omega

lemma clog_height_data_linear {C m n : ℕ} (hC : 1 ≤ C)
    (hn : 64 * C ≤ n) (hnm : n ≤ m) (hmn : m ≤ C * n) :
    let height := Nat.clog 2 m
    1 ≤ m ∧ n ≤ m ∧ 0 < height ∧
      m ≤ 2 ^ height ∧ 2 ^ height ≤ 2 * m ∧ 2 * height + 2 < n := by
  dsimp
  have hm : 2 ≤ m := by omega
  have hb := pow_clog_two_bounds hm
  have hheight : Nat.clog 2 m ≤ n / 4 := by
    apply Nat.clog_le_of_le_pow
    exact hmn.trans (mul_le_two_pow_quarter hC hn)
  have hh : 0 < Nat.clog 2 m := Nat.clog_pos (by omega) (by omega)
  refine ⟨by omega, hnm, hh, hb.1, hb.2, ?_⟩
  omega

end

end

/-! ### Upstream module `ErdosProblems/Erdos720/OneCycle.lean` -/

section
section

open _root_.Finset _root_.SimpleGraph

/-- The canonical three-part vertex type used by the cycle-or-hole lemma. -/
abbrev TripType (m : ℕ) :=
  ((Fin (128 * m) ⊕ Fin (128 * m)) ⊕ Fin (2 * m - 1))

@[simp] lemma card_tripType (m : ℕ) (hm : 1 ≤ m) :
    Fintype.card (TripType m) = 258 * m - 1 := by
  simp [TripType]
  omega

/-- With the logarithmic height chosen canonically, every colouring on the
tripartite template either contains the required cycle or has a prescribed
empty bipartite hole. -/
lemma one_cycle_or_hole {m n : ℕ} (hn : 16512 ≤ n)
    (hnm : n ≤ m) (hmn : m ≤ 258 * n) (R : SimpleGraph (TripType m)) :
    cycleGraph n ⊑ R ∨
      ∃ X Y : Finset (TripType m),
        Disjoint X Y ∧ X.card = m ∧ Y.card = m ∧
          ∀ x ∈ X, ∀ y ∈ Y, ¬ R.Adj x y := by
  have hd := clog_height_data_between hn hnm hmn
  exact tripartite_cycle_or_hole m (Nat.clog 2 m) n hd.1 (by omega)
    hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 R

lemma one_cycle_or_hole_linear {C m n : ℕ} (hC : 1 ≤ C)
    (hn : 64 * C ≤ n) (hnm : n ≤ m) (hmn : m ≤ C * n)
    (R : SimpleGraph (TripType m)) :
    cycleGraph n ⊑ R ∨
      ∃ X Y : Finset (TripType m),
        Disjoint X Y ∧ X.card = m ∧ Y.card = m ∧
          ∀ x ∈ X, ∀ y ∈ Y, ¬ R.Adj x y := by
  have hd := clog_height_data_linear hC hn hnm hmn
  exact tripartite_cycle_or_hole m (Nat.clog 2 m) n hd.1 (by omega)
    hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 R

end

end

/-! ### Upstream module `ErdosProblems/Erdos720/PartiteCycle.lean` -/

section
section

open _root_.Finset _root_.SimpleGraph

/-- A form of the tripartite cycle lemma exposing exactly the two cross-part
no-hole hypotheses used by the connector construction. -/
lemma tripartite_partite_cycle (m height n : ℕ) (hm : 1 ≤ m)
    (hn : 3 ≤ n) (hnm : n ≤ m) (hh : 0 < height)
    (hpowLo : m ≤ 2 ^ height) (hpowHi : 2 ^ height ≤ 2 * m)
    (hgap : 2 * height + 2 < n)
    (R : SimpleGraph (TripType m))
    (hXY : ∀ X Y : Finset (Fin (128 * m) ⊕ Fin (128 * m)),
      X ⊆ sumLeftPart → Y ⊆ sumRightPart → X.card = m → Y.card = m →
      ∃ x ∈ X, ∃ y ∈ Y, R.Adj (Sum.inl x) (Sum.inl y))
    (hVW : ∀ X : Finset (Fin (128 * m) ⊕ Fin (128 * m)), X.card = m →
      ∀ W : Finset (Fin (2 * m - 1)), W.card = m →
      ∃ x ∈ X, ∃ z ∈ W, R.Adj (Sum.inl x) (Sum.inr z)) :
    cycleGraph n ⊑ R := by
  classical
  have hpowSucc : 2 ^ (height + 1) ≤ 4 * m := by
    rw [pow_succ]
    omega
  rcases Nat.even_or_odd n with heven | hodd
  · obtain ⟨t, ht⟩ := heven
    let q := n - 1 - 2 * height
    have hq : 0 < q := by omega
    have hcap : 1 + q + 2 * (2 ^ (height + 1) - 2) ≤ 9 * m := by
      dsimp [q]
      omega
    let K := completeBipartiteGraph (Fin (128 * m)) (Fin (128 * m))
    let G := (R.comap (fun v => Sum.inl v)) ⊓ K
    have hG : G ≤ K := inf_le_right
    have hredHole : ∀ X Y : Finset (Fin (128 * m) ⊕ Fin (128 * m)),
        X ⊆ sumLeftPart → Y ⊆ sumRightPart → X.card = m → Y.card = m →
        ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y := by
      intro X Y hX hY hXcard hYcard
      obtain ⟨x, hx, y, hy, hxy⟩ := hXY X Y hX hY hXcard hYcard
      refine ⟨x, hx, y, hy, hxy, ?_⟩
      obtain ⟨u, rfl⟩ := mem_sumLeftPart.mp (hX hx)
      obtain ⟨v, rfl⟩ := mem_sumRightPart.mp (hY hy)
      simp [K]
    have hcycleG := bipartite_connector_closes m height q (t - 1) hm hh hq hpowLo
      (by dsimp [q]; omega) hcap G hG hredHole
    have hcycleG' : cycleGraph n ⊑ G := by
      have heq : 2 * height + q + 1 = n := by dsimp [q]; omega
      rw [heq] at hcycleG
      exact hcycleG
    have htoComap : G ⊑ R.comap (fun v => Sum.inl v) :=
      IsContained.of_le inf_le_left
    have htoR : R.comap (fun v => Sum.inl v) ⊑ R :=
      (Embedding.comap Function.Embedding.inl R).isContained
    exact hcycleG'.trans (htoComap.trans htoR)
  · obtain ⟨t, ht⟩ := hodd
    let q := n - 2 - 2 * height
    have hq : 0 < q := by omega
    have hcap : 1 + q + 2 * (2 ^ (height + 1) - 2) ≤ 9 * m := by
      dsimp [q]
      omega
    have hcycle := tripartite_connector_two_edge_closes m height q hm hh hq hpowLo
      hcap R hXY hVW
    have heq : 2 * height + q + 2 = n := by dsimp [q]; omega
    rw [heq] at hcycle
    exact hcycle

end

end

/-! ### Upstream module `ErdosProblems/Erdos720/TripEmbedding.lean` -/

section
section

open _root_.Finset

/-- Embed the canonical tripartite type into three pairwise disjoint finite
vertex sets of the corresponding sizes. -/
def tripartiteEmbedding {V : Type*} {m : ℕ} {L M W : Finset V}
    (eL : Fin (128 * m) ≃ L) (eM : Fin (128 * m) ≃ M)
    (eW : Fin (2 * m - 1) ≃ W)
    (hLM : Disjoint L M) (hLW : Disjoint L W) (hMW : Disjoint M W) :
    TripType m ↪ V where
  toFun
    | Sum.inl (Sum.inl x) => (eL x).1
    | Sum.inl (Sum.inr y) => (eM y).1
    | Sum.inr z => (eW z).1
  inj' := by
    intro x y hxy
    rcases x with (x | x) | x <;> rcases y with (y | y) | y
    · congr 2
      apply eL.injective
      exact Subtype.ext hxy
    · exfalso
      change (eL x).1 = (eM y).1 at hxy
      exact (Finset.disjoint_left.1 hLM (eL x).2) (hxy ▸ (eM y).2)
    · exfalso
      change (eL x).1 = (eW y).1 at hxy
      exact (Finset.disjoint_left.1 hLW (eL x).2) (hxy ▸ (eW y).2)
    · exfalso
      change (eM x).1 = (eL y).1 at hxy
      exact (Finset.disjoint_left.1 hLM (eL y).2) (hxy.symm ▸ (eM x).2)
    · congr 2
      apply eM.injective
      exact Subtype.ext hxy
    · exfalso
      change (eM x).1 = (eW y).1 at hxy
      exact (Finset.disjoint_left.1 hMW (eM x).2) (hxy ▸ (eW y).2)
    · exfalso
      change (eW x).1 = (eL y).1 at hxy
      exact (Finset.disjoint_left.1 hLW (eL y).2) (hxy.symm ▸ (eW x).2)
    · exfalso
      change (eW x).1 = (eM y).1 at hxy
      exact (Finset.disjoint_left.1 hMW (eM y).2) (hxy.symm ▸ (eW x).2)
    · congr 2
      apply eW.injective
      exact Subtype.ext hxy

@[simp] lemma tripartiteEmbedding_left {V : Type*} {m : ℕ} {L M W : Finset V}
    (eL : Fin (128 * m) ≃ L) (eM : Fin (128 * m) ≃ M)
    (eW : Fin (2 * m - 1) ≃ W) (hLM : Disjoint L M)
    (hLW : Disjoint L W) (hMW : Disjoint M W) (x : Fin (128 * m)) :
    tripartiteEmbedding eL eM eW hLM hLW hMW (Sum.inl (Sum.inl x)) = (eL x).1 := rfl

@[simp] lemma tripartiteEmbedding_right {V : Type*} {m : ℕ} {L M W : Finset V}
    (eL : Fin (128 * m) ≃ L) (eM : Fin (128 * m) ≃ M)
    (eW : Fin (2 * m - 1) ≃ W) (hLM : Disjoint L M)
    (hLW : Disjoint L W) (hMW : Disjoint M W) (x : Fin (128 * m)) :
    tripartiteEmbedding eL eM eW hLM hLW hMW (Sum.inl (Sum.inr x)) = (eM x).1 := rfl

@[simp] lemma tripartiteEmbedding_external {V : Type*} {m : ℕ} {L M W : Finset V}
    (eL : Fin (128 * m) ≃ L) (eM : Fin (128 * m) ≃ M)
    (eW : Fin (2 * m - 1) ≃ W) (hLM : Disjoint L M)
    (hLW : Disjoint L W) (hMW : Disjoint M W) (x : Fin (2 * m - 1)) :
    tripartiteEmbedding eL eM eW hLM hLW hMW (Sum.inr x) = (eW x).1 := rfl

end

end

/-! ### Upstream module `ErdosProblems/Erdos720/CycleRamsey.lean` -/

section
section

open _root_.Finset _root_.SimpleGraph

def innerHoleSize (n : ℕ) : ℕ := 128 * n
def outerHoleSize (n : ℕ) : ℕ := 258 * innerHoleSize n - 1
abbrev CycleTemplate (n : ℕ) := TripType (outerHoleSize n)

/-- A graph on the explicit linear-size cycle template arrows `C_n` as soon
as it has no empty `n`-by-`n` bipartite hole. -/
lemma cycleTemplate_arrows_of_noHole {n : ℕ} (hn : 2113536 ≤ n)
    (H : SimpleGraph (CycleTemplate n))
    (hH : ∀ X Y : Finset (CycleTemplate n), X.card = n → Y.card = n →
      Disjoint X Y → ∃ x ∈ X, ∃ y ∈ Y, H.Adj x y) :
    Arrows H (cycleGraph n) := by
  classical
  intro R hRH
  by_cases hred : cycleGraph n ⊑ R
  · exact Or.inl hred
  right
  have houter := one_cycle_or_hole_linear (C := 33024) (m := outerHoleSize n)
    (n := n) (by omega) (by omega) (by dsimp [outerHoleSize, innerHoleSize]; omega)
    (by dsimp [outerHoleSize, innerHoleSize]; omega) R
  rcases houter with hcycle | ⟨A, B, hAB, hAcard, hBcard, hredAB⟩
  · exact (hred hcycle).elim
  let eA : TripType (innerHoleSize n) ≃ A := Fintype.equivOfCardEq (by
    calc
      Fintype.card (TripType (innerHoleSize n)) = 258 * innerHoleSize n - 1 :=
        card_tripType _ (by dsimp [innerHoleSize]; omega)
      _ = A.card := by simpa [outerHoleSize] using hAcard.symm
      _ = Fintype.card A := (Fintype.card_coe A).symm)
  let RA : SimpleGraph (TripType (innerHoleSize n)) :=
    (R.induce (↑A : Set (CycleTemplate n))).comap eA
  have hinner := one_cycle_or_hole_linear (C := 128) (m := innerHoleSize n)
    (n := n) (by omega) (by omega) (by dsimp [innerHoleSize]; omega)
    (by dsimp [innerHoleSize]; omega) RA
  rcases hinner with hcycle | ⟨C, D, hCD, hCcard, hDcard, hredCD⟩
  · have htoR : RA ⊑ R :=
      (Embedding.comap eA.toEmbedding (R.induce (↑A : Set (CycleTemplate n)))).isContained |>.trans
        (Embedding.induce (↑A : Set (CycleTemplate n))).isContained
    exact (hred (hcycle.trans htoR)).elim
  let aemb : TripType (innerHoleSize n) ↪ CycleTemplate n :=
    eA.toEmbedding.trans (Function.Embedding.subtype _)
  let L : Finset (CycleTemplate n) := C.map aemb
  let M : Finset (CycleTemplate n) := D.map aemb
  have hLM : Disjoint L M := by
    exact (Finset.disjoint_map aemb).2 hCD
  have hLcard : L.card = 128 * n := by
    change (C.map aemb).card = 128 * n
    rw [Finset.card_map]
    simpa [innerHoleSize] using hCcard
  have hMcard : M.card = 128 * n := by
    change (D.map aemb).card = 128 * n
    rw [Finset.card_map]
    simpa [innerHoleSize] using hDcard
  have hLA : L ⊆ A := by
    intro z hz
    rcases Finset.mem_map.mp hz with ⟨x, hx, rfl⟩
    exact (eA x).2
  have hMA : M ⊆ A := by
    intro z hz
    rcases Finset.mem_map.mp hz with ⟨x, hx, rfl⟩
    exact (eA x).2
  have hredLM : ∀ x ∈ L, ∀ y ∈ M, ¬ R.Adj x y := by
    intro x hx y hy
    rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
    rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
    simpa [RA, aemb] using hredCD x' hx' y' hy'
  obtain ⟨W, hWB, hWcard⟩ := Finset.exists_subset_card_eq
    (s := B) (n := 2 * n - 1) (by rw [hBcard]; dsimp [outerHoleSize, innerHoleSize]; omega)
  have hLW : Disjoint L W := hAB.mono hLA hWB
  have hMW : Disjoint M W := hAB.mono hMA hWB
  let eL : Fin (128 * n) ≃ L := Fintype.equivOfCardEq (by simp [hLcard])
  let eM : Fin (128 * n) ≃ M := Fintype.equivOfCardEq (by simp [hMcard])
  let eW : Fin (2 * n - 1) ≃ W := Fintype.equivOfCardEq (by simp [hWcard])
  let f : TripType n ↪ CycleTemplate n :=
    tripartiteEmbedding eL eM eW hLM hLW hMW
  let Blue : SimpleGraph (TripType n) := (H \ R).comap f
  have hd := clog_height_data_linear (C := 1) (m := n) (n := n)
    (by omega) (by omega) le_rfl (by omega)
  have hXY : ∀ X Y : Finset (Fin (128 * n) ⊕ Fin (128 * n)),
      X ⊆ sumLeftPart → Y ⊆ sumRightPart → X.card = n → Y.card = n →
      ∃ x ∈ X, ∃ y ∈ Y, Blue.Adj (Sum.inl x) (Sum.inl y) := by
    intro X Y hX hY hXcard hYcard
    let g : (Fin (128 * n) ⊕ Fin (128 * n)) ↪ CycleTemplate n :=
      Function.Embedding.inl.trans f
    have hdisj : Disjoint (X.map g) (Y.map g) :=
      (Finset.disjoint_map g).2 (sumParts_disjoint.mono hX hY)
    obtain ⟨xv, hxv, yv, hyv, hHxy⟩ := hH (X.map g) (Y.map g)
      (by simpa using hXcard) (by simpa using hYcard) hdisj
    rcases Finset.mem_map.mp hxv with ⟨x, hx, rfl⟩
    rcases Finset.mem_map.mp hyv with ⟨y, hy, rfl⟩
    have hxpart := hX hx
    have hypart := hY hy
    obtain ⟨u, rfl⟩ := mem_sumLeftPart.mp hxpart
    obtain ⟨v, rfl⟩ := mem_sumRightPart.mp hypart
    refine ⟨Sum.inl u, hx, Sum.inr v, hy, ?_⟩
    have hnR : ¬ R.Adj (g (Sum.inl u)) (g (Sum.inr v)) :=
      hredLM (eL u).1 (eL u).2 (eM v).1 (eM v).2
    simpa [Blue, g, f] using And.intro hHxy hnR
  have hVW : ∀ X : Finset (Fin (128 * n) ⊕ Fin (128 * n)), X.card = n →
      ∀ Z : Finset (Fin (2 * n - 1)), Z.card = n →
      ∃ x ∈ X, ∃ z ∈ Z, Blue.Adj (Sum.inl x) (Sum.inr z) := by
    intro X hXcard Z hZcard
    let gV : (Fin (128 * n) ⊕ Fin (128 * n)) ↪ CycleTemplate n :=
      Function.Embedding.inl.trans f
    let gW : Fin (2 * n - 1) ↪ CycleTemplate n :=
      Function.Embedding.inr.trans f
    have hdisj : Disjoint (X.map gV) (Z.map gW) := by
      have h0 := (Finset.disjoint_map f).2 (Finset.disjoint_map_inl_map_inr X Z)
      simpa [gV, gW, Finset.map_map] using h0
    obtain ⟨xv, hxv, zv, hzv, hHxz⟩ := hH (X.map gV) (Z.map gW)
      (by simpa using hXcard) (by simpa using hZcard) hdisj
    rcases Finset.mem_map.mp hxv with ⟨x, hx, rfl⟩
    rcases Finset.mem_map.mp hzv with ⟨z, hz, rfl⟩
    refine ⟨x, hx, z, hz, ?_⟩
    have hxA : gV x ∈ A := by
      rcases x with u | v
      · exact hLA (eL u).2
      · exact hMA (eM v).2
    have hzB : gW z ∈ B := hWB (eW z).2
    have hnR : ¬ R.Adj (gV x) (gW z) := hredAB _ hxA _ hzB
    simpa [Blue, gV, gW, f] using And.intro hHxz hnR
  have hblue : cycleGraph n ⊑ Blue :=
    tripartite_partite_cycle n (Nat.clog 2 n) n hd.1 (by omega) hd.2.1
      hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 Blue hXY hVW
  exact hblue.trans (Embedding.comap f (H \ R)).isContained

end

end

/-! ### Upstream module `ErdosProblems/Erdos720/DFS.lean` -/

section
open _root_.Finset
open scoped _root_.SimpleGraph

noncomputable section

section

open _root_.SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The invariant of the usual depth-first-search stack. -/
def DFSInvariant (G : SimpleGraph V) (U : Finset V) (s : List V) (D : Finset V) : Prop :=
  s.Nodup ∧
  s.IsChain G.Adj ∧
  Disjoint U s.toFinset ∧
  Disjoint U D ∧
  Disjoint s.toFinset D ∧
  U ∪ s.toFinset ∪ D = univ ∧
  ∀ d ∈ D, ∀ u ∈ U, ¬ G.Adj d u

lemma dfsInvariant_initial (G : SimpleGraph V) :
    DFSInvariant G univ [] ∅ := by
  simp [DFSInvariant]

lemma dfsInvariant_push {G : SimpleGraph V} {U : Finset V} {s : List V} {D : Finset V}
    (h : DFSInvariant G U s D) {v : V} (hvU : v ∈ U)
    (hvchain : ∀ a, s.head? = some a → G.Adj v a) :
    DFSInvariant G (U.erase v) (v :: s) D := by
  rcases h with ⟨hsnodup, hschain, hUs, hUD, hsD, hcover, hno⟩
  have hvnotS : v ∉ s.toFinset := fun hvS ↦ Finset.disjoint_left.mp hUs hvU hvS
  have hvnotD : v ∉ D := fun hvD ↦ Finset.disjoint_left.mp hUD hvU hvD
  refine ⟨hsnodup.cons (by simpa using hvnotS), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases s with
    | nil => simp
    | cons a s =>
        simpa using ⟨hvchain a rfl, hschain⟩
  · rw [List.toFinset_cons]
    exact Finset.disjoint_left.mpr fun x hxU hxS ↦ by
      have hxne : x ≠ v := (Finset.mem_erase.mp hxU).1
      rcases Finset.mem_insert.mp hxS with rfl | hxS
      · exact hxne rfl
      · exact Finset.disjoint_left.mp hUs (Finset.mem_of_mem_erase hxU) hxS
  · exact hUD.mono_left (Finset.erase_subset _ _)
  · rw [List.toFinset_cons]
    exact Finset.disjoint_insert_left.mpr ⟨hvnotD, hsD⟩
  · rw [Finset.ext_iff] at hcover ⊢
    intro x
    specialize hcover x
    simp only [List.toFinset_cons, mem_union, mem_erase, mem_insert, mem_univ,
      iff_true] at hcover ⊢
    tauto
  · intro d hd u hu
    exact hno d hd u (Finset.mem_of_mem_erase hu)

lemma dfsInvariant_pop {G : SimpleGraph V} {U : Finset V} {a : V} {s : List V}
    {D : Finset V} (h : DFSInvariant G U (a :: s) D)
    (haU : ∀ u ∈ U, ¬ G.Adj a u) :
    DFSInvariant G U s (insert a D) := by
  rcases h with ⟨hasnodup, hchain, hUs, hUD, hsD, hcover, hno⟩
  have haD : a ∉ D := by
    have haS : a ∈ (a :: s).toFinset := by simp
    exact fun haD ↦ Finset.disjoint_left.mp hsD haS haD
  have haU' : a ∉ U := by
    have haS : a ∈ (a :: s).toFinset := by simp
    exact fun haUmem ↦ Finset.disjoint_left.mp hUs haUmem haS
  have haS : a ∉ s.toFinset := by
    simpa using (List.nodup_cons.mp hasnodup).1
  refine ⟨hasnodup.of_cons, hchain.of_cons, ?_, ?_, ?_, ?_, ?_⟩
  · exact hUs.mono_right (by simp)
  · exact Finset.disjoint_insert_right.mpr ⟨haU', hUD⟩
  · exact Finset.disjoint_insert_right.mpr ⟨haS,
      hsD.mono_left (by simp)⟩
  · rw [Finset.ext_iff] at hcover ⊢
    intro x
    specialize hcover x
    simp only [mem_union, List.toFinset_cons, mem_insert, mem_univ, iff_true]
      at hcover ⊢
    tauto
  · intro d hd u hu
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact haU u hu
    · exact hno d hd u hu

lemma dfsInvariant_card {G : SimpleGraph V} {U : Finset V} {s : List V} {D : Finset V}
    (h : DFSInvariant G U s D) :
    U.card + s.length + D.card = Fintype.card V := by
  rcases h with ⟨hsnodup, -, hUs, hUD, hsD, hcover, -⟩
  calc
    U.card + s.length + D.card = U.card + s.toFinset.card + D.card := by
      rw [List.toFinset_card_of_nodup hsnodup]
    _ = (U ∪ s.toFinset ∪ D).card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hUD, hsD⟩),
        Finset.card_union_of_disjoint hUs]
    _ = Fintype.card V := by simp [hcover]

omit [Fintype V] [DecidableEq V] in
lemma pathGraph_isContained_of_list {G : SimpleGraph V} {l : List V} {k : ℕ}
    (hk : 0 < k) (hl : k ≤ l.length) (hnodup : l.Nodup) (hchain : l.IsChain G.Adj) :
    pathGraph k ⊑ G := by
  let t := l.take k
  have htlen : t.length = k := by simp [t, hl]
  have htne : t ≠ [] := by
    intro h
    have : t.length = 0 := by simp [h]
    omega
  have htchain : t.IsChain G.Adj := hchain.take k
  let p := SimpleGraph.Walk.ofSupport t htne htchain
  have hp : p.IsPath := by
    have htnd : t.Nodup := by
      exact hnodup.take
    apply (SimpleGraph.Walk.isPath_def p).2
    simpa [p] using htnd
  have hcontain := hp.isContained_pathGraph
  have hplen : p.length + 1 = k := by
    dsimp [p]
    rw [SimpleGraph.Walk.length_ofSupport, htlen]
    omega
  rw [hplen] at hcontain
  exact hcontain

lemma dfs_exists_finished_card (G : SimpleGraph V) (t : ℕ)
    (htV : t ≤ Fintype.card V) :
    ∃ U s D, DFSInvariant G U s D ∧ D.card = t := by
  classical
  let score (D : Finset V) (s : List V) := D.card * (Fintype.card V + 1) + s.length
  let bound := Fintype.card V * (Fintype.card V + 1) + Fintype.card V
  let Q : Finset ℕ := (Finset.range (bound + 1)).filter fun q ↦
    ∃ U s D, DFSInvariant G U s D ∧ D.card ≤ t ∧ q = score D s
  have hzeroQ : 0 ∈ Q := by
    simp only [Q, Finset.mem_filter, Finset.mem_range]
    refine ⟨by simp [bound], univ, [], ∅, dfsInvariant_initial G, by simp, ?_⟩
    simp [score]
  have hQne : Q.Nonempty := ⟨0, hzeroQ⟩
  let q := Q.max' hQne
  have hqQ : q ∈ Q := Finset.max'_mem Q hQne
  obtain ⟨U, s, D, hinv, hDt, hqscore⟩ := (Finset.mem_filter.mp hqQ).2
  refine ⟨U, s, D, hinv, ?_⟩
  apply le_antisymm hDt
  by_contra hnot
  have hDlt : D.card < t := by omega
  have hscore_le_bound (U' : Finset V) (s' : List V) (D' : Finset V)
      (hinv' : DFSInvariant G U' s' D') : score D' s' ≤ bound := by
    have hDcard : D'.card ≤ Fintype.card V := Finset.card_le_univ D'
    have hscard : s'.length ≤ Fintype.card V :=
      (List.Nodup.length_le_card hinv'.1).trans_eq (Finset.card_univ)
    dsimp [score, bound]
    exact (Nat.add_le_add
      (Nat.mul_le_mul_right (Fintype.card V + 1) hDcard) hscard)
  have hmax (q' : ℕ) (hq' : q' ∈ Q) : q' ≤ q := Finset.le_max' Q q' hq'
  cases hs : s with
  | nil =>
      have hUne : U.Nonempty := by
        by_contra hUempty
        have hUeq : U = ∅ := not_nonempty_iff_eq_empty.mp hUempty
        have hcard := dfsInvariant_card hinv
        simp [hs, hUeq] at hcard
        omega
      obtain ⟨v, hvU⟩ := hUne
      have hinv' : DFSInvariant G (U.erase v) [v] D := by
        simpa [hs] using dfsInvariant_push hinv hvU (by simp [hs])
      let q' := score D [v]
      have hq'Q : q' ∈ Q := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hscore_le_bound _ _ _ hinv')),
          U.erase v, [v], D, hinv', hDt, rfl⟩
      have hlt : q < q' := by simp [q', score, hs, hqscore]
      exact (not_lt_of_ge (hmax q' hq'Q)) hlt
  | cons a s' =>
      by_cases hex : ∃ v ∈ U, G.Adj a v
      · obtain ⟨v, hvU, hav⟩ := hex
        have hinv' : DFSInvariant G (U.erase v) (v :: a :: s') D := by
          simpa [hs] using dfsInvariant_push hinv hvU (by
            intro b hb
            have hab : a = b := by simpa [hs] using hb
            subst b
            exact hav.symm)
        let q' := score D (v :: a :: s')
        have hq'Q : q' ∈ Q := by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hscore_le_bound _ _ _ hinv')),
            U.erase v, v :: a :: s', D, hinv', hDt, rfl⟩
        have hlt : q < q' := by simp [q', score, hs, hqscore]
        exact (not_lt_of_ge (hmax q' hq'Q)) hlt
      · have haU : ∀ u ∈ U, ¬ G.Adj a u := by
          intro u hu hau
          exact hex ⟨u, hu, hau⟩
        have hinv' : DFSInvariant G U s' (insert a D) := by
          simpa [hs] using dfsInvariant_pop (G := G) (U := U) (a := a) (s := s')
            (D := D) (by simpa [hs] using hinv) haU
        have haD : a ∉ D := by
          have hdisj := hinv.2.2.2.2.1
          exact fun ha ↦ Finset.disjoint_left.mp hdisj (by simp [hs]) ha
        have hcardD' : (insert a D).card ≤ t := by
          rw [Finset.card_insert_of_notMem haD]
          omega
        let q' := score (insert a D) s'
        have hq'Q : q' ∈ Q := by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hscore_le_bound _ _ _ hinv')),
            U, s', insert a D, hinv', hcardD', rfl⟩
        have hVpos : 0 < Fintype.card V := lt_of_lt_of_le (by omega) htV
        have hlt : q < q' := by
          have hq_eq : q = D.card * (Fintype.card V + 1) + (s'.length + 1) := by
            simpa [hs, score] using hqscore
          dsimp [q', score]
          rw [Finset.card_insert_of_notMem haD]
          rw [hq_eq]
          simp only [Nat.add_mul, one_mul]
          omega
        exact (not_lt_of_ge (hmax q' hq'Q)) hlt

omit [DecidableEq V] in
/-- A graph without a `k`-vertex path has two prescribed large anticomplete sets. -/
lemma exists_anticomplete_sets_of_path_free (G : SimpleGraph V) (t k : ℕ) (hk : 0 < k)
    (hsize : 2 * t + k ≤ Fintype.card V + 1)
    (hno : ¬ pathGraph k ⊑ G) :
    ∃ A B : Finset V, A.card = t ∧ B.card = t ∧ Disjoint A B ∧
      ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
  classical
  have htV : t ≤ Fintype.card V := by omega
  obtain ⟨U, s, D, hinv, hDcard⟩ := dfs_exists_finished_card G t htV
  have hslt : s.length < k := by
    by_contra h
    exact hno (pathGraph_isContained_of_list hk (not_lt.mp h) hinv.1 hinv.2.1)
  have hcard := dfsInvariant_card hinv
  have htU : t ≤ U.card := by omega
  obtain ⟨B, hBU, hBcard⟩ := Finset.exists_subset_card_eq (s := U) htU
  refine ⟨D, B, hDcard, hBcard, ?_, ?_⟩
  · exact hinv.2.2.2.1.symm.mono_right hBU
  · intro a ha b hb
    exact hinv.2.2.2.2.2.2 a ha b (hBU hb)

end

end
end

/-! ### Upstream module `ErdosProblems/Erdos720/Random.lean` -/

section
open _root_.Filter _root_.Finset
open _root_.MeasureTheory _root_.ProbabilityTheory unitInterval
open scoped _root_.SimpleGraph _root_.Topology _root_.ENNReal

noncomputable section

section

open _root_.SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma setBernoulli_superset_finset {ι : Type*} [Finite ι]
    (u : Set ι) (p : I) (t : Finset ι) (ht : (↑t : Set ι) ⊆ u) :
    setBer(u, p) {s : Set ι | (↑t : Set ι) ⊆ s} = toNNReal p ^ t.card := by
  classical
  let := Fintype.ofFinite ι
  rw [setBernoulli_apply', Measure.infinitePi_eq_pi]
  have hpre :
      ((fun q : ι → Prop => {i | q i}) ⁻¹' {s : Set ι | (↑t : Set ι) ⊆ s}) =
        ((↑t : Set ι).pi fun _ => ({True} : Set Prop)) := by
    ext q
    simp [Set.subset_def]
  rw [hpre, Measure.pi_pi_finset, Finset.prod_eq_pow_card]
  intro i hi
  have hiu : i ∈ u := ht hi
  simp only [hiu, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply,
    Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply]
  rw [Set.indicator_of_notMem]
  · simp
  · simp

lemma setBernoulli_disjoint_finset {ι : Type*} [Finite ι]
    (u : Set ι) (p : I) (t : Finset ι) (ht : (↑t : Set ι) ⊆ u) :
    setBer(u, p) {s : Set ι | Disjoint (↑t : Set ι) s} =
      toNNReal (σ p) ^ t.card := by
  classical
  let := Fintype.ofFinite ι
  rw [setBernoulli_apply', Measure.infinitePi_eq_pi]
  have hpre :
      ((fun q : ι → Prop => {i | q i}) ⁻¹' {s : Set ι |
        Disjoint (↑t : Set ι) s}) =
        ((↑t : Set ι).pi fun _ => ({False} : Set Prop)) := by
    ext q
    simp [Set.disjoint_left]
  rw [hpre, Measure.pi_pi_finset, Finset.prod_eq_pow_card]
  intro i hi
  have hiu : i ∈ u := ht hi
  simp only [hiu, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply,
    Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply]
  rw [Set.indicator_of_notMem]
  · simp
  · simp

noncomputable def pairEdgeFinset {α : Type*} [DecidableEq α] (s : Finset α) :
    Finset (Sym2 α) :=
  ((⊤ : SimpleGraph {x // x ∈ (↑s : Set α)}).edgeFinset).map
    (Function.Embedding.subtype (fun x => x ∈ (↑s : Set α))).sym2Map

lemma pairEdgeFinset_card {α : Type*} [DecidableEq α] (s : Finset α) :
    (pairEdgeFinset s).card = Nat.choose s.card 2 := by
  classical
  calc
    (pairEdgeFinset s).card
        = ((⊤ : SimpleGraph {x // x ∈ (↑s : Set α)}).edgeFinset).card := by
          exact Finset.card_map _
    _ = Nat.choose (Fintype.card {x // x ∈ (↑s : Set α)}) 2 :=
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two
    _ = Nat.choose s.card 2 := by simp

lemma mem_pairEdgeFinset_iff {α : Type*} [Finite α] [DecidableEq α]
    (s : Finset α) {e : Sym2 α} :
    e ∈ pairEdgeFinset s ↔ e ∈ s.sym2 ∧ ¬ e.IsDiag := by
  classical
  let := Fintype.ofFinite α
  have hmap := SimpleGraph.map_edgeFinset_induce
    (G := (⊤ : SimpleGraph α)) (s := (↑s : Set α))
  have hind : SimpleGraph.induce (↑s : Set α) (⊤ : SimpleGraph α) =
      (⊤ : SimpleGraph {x // x ∈ (↑s : Set α)}) := by
    ext a b
    simp [SimpleGraph.induce]
  have hmem := Finset.ext_iff.mp hmap e
  simpa [and_comm, pairEdgeFinset, hind, SimpleGraph.mem_edgeFinset,
    Finset.mem_inter, Finset.mk_mem_sym2_iff] using hmem

lemma pairEdgeFinset_subset_diagCompl {α : Type*} [Finite α] [DecidableEq α]
    (s : Finset α) :
    (↑(pairEdgeFinset s) : Set (Sym2 α)) ⊆ Sym2.diagSetᶜ := by
  classical
  let := Fintype.ofFinite α
  intro e he
  simpa [Set.compl_ofPred] using (mem_pairEdgeFinset_iff s).1 he |>.2

def crossEdgeFinset (A B : Finset V) : Finset (Sym2 V) :=
  (A ×ˢ B).image fun ab ↦ s(ab.1, ab.2)

omit [Fintype V] in
lemma mem_crossEdgeFinset_iff {A B : Finset V} {e : Sym2 V} :
    e ∈ crossEdgeFinset A B ↔ ∃ a ∈ A, ∃ b ∈ B, e = s(a, b) := by
  constructor
  · intro he
    rcases Finset.mem_image.mp he with ⟨⟨a, b⟩, hab, heq⟩
    exact ⟨a, (Finset.mem_product.mp hab).1, b, (Finset.mem_product.mp hab).2, heq.symm⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩

omit [Fintype V] in
lemma crossEdgeFinset_card {A B : Finset V} (hAB : Disjoint A B) :
    (crossEdgeFinset A B).card = A.card * B.card := by
  classical
  rw [crossEdgeFinset, Finset.card_image_of_injOn]
  · exact Finset.card_product A B
  · intro x hx y hy hxy
    rcases Finset.mem_product.mp hx with ⟨hxA, hxB⟩
    rcases Finset.mem_product.mp hy with ⟨hyA, hyB⟩
    rcases Sym2.eq_iff.mp hxy with h | h
    · exact Prod.ext h.1 h.2
    · exfalso
      exact Finset.disjoint_left.mp hAB hxA (h.1 ▸ hyB)

omit [Fintype V] in
lemma crossEdgeFinset_subset_diagCompl {A B : Finset V} (hAB : Disjoint A B) :
    (↑(crossEdgeFinset A B) : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := by
  intro e he
  rcases mem_crossEdgeFinset_iff.mp he with ⟨a, ha, b, hb, rfl⟩
  have hab : a ≠ b := fun h ↦ Finset.disjoint_left.mp hAB ha (h ▸ hb)
  simpa using hab

def holePairs (N k : ℕ) : Finset (Finset (Fin N) × Finset (Fin N)) :=
  ((univ.powersetCard k) ×ˢ (univ.powersetCard k)).filter fun AB ↦ Disjoint AB.1 AB.2

lemma mem_holePairs_iff {N k : ℕ} {A B : Finset (Fin N)} :
    (A, B) ∈ holePairs N k ↔ A.card = k ∧ B.card = k ∧ Disjoint A B := by
  simp [holePairs, and_assoc]

def holeCount (N k : ℕ) (ω : Set (Sym2 (Fin N))) : ℕ := by
  classical
  exact ((holePairs N k).filter fun AB : Finset (Fin N) × Finset (Fin N) ↦
    Disjoint (↑(crossEdgeFinset AB.1 AB.2) : Set (Sym2 (Fin N))) ω).card

lemma holeCount_eq_zero_iff (N k : ℕ) (ω : Set (Sym2 (Fin N))) :
    holeCount N k ω = 0 ↔
      ∀ A B : Finset (Fin N), A.card = k → B.card = k → Disjoint A B →
        ∃ a ∈ A, ∃ b ∈ B, s(a, b) ∈ ω := by
  classical
  rw [holeCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h A B hA hB hAB
    have hn := h (mem_holePairs_iff.mpr ⟨hA, hB, hAB⟩)
    rw [Set.not_disjoint_iff] at hn
    obtain ⟨e, hecross, heω⟩ := hn
    rcases mem_crossEdgeFinset_iff.mp hecross with ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, heω⟩
  · intro h AB hAB
    rcases AB with ⟨A, B⟩
    rcases mem_holePairs_iff.mp hAB with ⟨hA, hB, hdisj⟩
    obtain ⟨a, ha, b, hb, he⟩ := h A B hA hB hdisj
    exact Set.not_disjoint_iff.mpr ⟨s(a, b), mem_crossEdgeFinset_iff.mpr ⟨a, ha, b, hb, rfl⟩, he⟩

lemma hole_event_measure (N k : ℕ) (p : I) (A B : Finset (Fin N))
    (hA : A.card = k) (hB : B.card = k) (hAB : Disjoint A B) :
    setBer((Sym2.diagSetᶜ : Set (Sym2 (Fin N))), p)
      {ω : Set (Sym2 (Fin N)) |
        Disjoint (↑(crossEdgeFinset A B) : Set (Sym2 (Fin N))) ω} =
      (toNNReal (σ p) : ℝ≥0∞) ^ (k * k) := by
  rw [setBernoulli_disjoint_finset
    (u := (Sym2.diagSetᶜ : Set (Sym2 (Fin N)))) (p := p)
    (t := crossEdgeFinset A B) (crossEdgeFinset_subset_diagCompl hAB)]
  rw [crossEdgeFinset_card hAB, hA, hB]

lemma holeCount_lintegral_le (N k : ℕ) (p : I) :
    ∫⁻ ω, (holeCount N k ω : ℝ≥0∞) ∂
      setBer((Sym2.diagSetᶜ : Set (Sym2 (Fin N))), p) ≤
        ((Nat.choose N k : ℝ≥0∞) ^ 2) *
          (toNNReal (σ p) : ℝ≥0∞) ^ (k * k) := by
  classical
  let P := holePairs N k
  have hcount : ∀ ω : Set (Sym2 (Fin N)),
      (holeCount N k ω : ℝ≥0∞) =
        ∑ AB ∈ P, if Disjoint (↑(crossEdgeFinset AB.1 AB.2) : Set (Sym2 (Fin N))) ω
          then 1 else 0 := by
    intro ω
    simp [holeCount, P]
  calc
    ∫⁻ ω, (holeCount N k ω : ℝ≥0∞) ∂
        setBer((Sym2.diagSetᶜ : Set (Sym2 (Fin N))), p) =
      ∫⁻ ω, ∑ AB ∈ P,
          if Disjoint (↑(crossEdgeFinset AB.1 AB.2) : Set (Sym2 (Fin N))) ω
          then (1 : ℝ≥0∞) else 0 ∂
        setBer((Sym2.diagSetᶜ : Set (Sym2 (Fin N))), p) := by
          apply lintegral_congr
          exact hcount
    _ = ∑ AB ∈ P, ∫⁻ ω,
          if Disjoint (↑(crossEdgeFinset AB.1 AB.2) : Set (Sym2 (Fin N))) ω
          then (1 : ℝ≥0∞) else 0 ∂
        setBer((Sym2.diagSetᶜ : Set (Sym2 (Fin N))), p) := by
          simp_rw [MeasureTheory.lintegral_finsetSum _ (fun _ _ ↦ measurable_of_countable _)]
    _ = ∑ AB ∈ P,
          setBer((Sym2.diagSetᶜ : Set (Sym2 (Fin N))), p)
            {ω : Set (Sym2 (Fin N)) |
              Disjoint (↑(crossEdgeFinset AB.1 AB.2) : Set (Sym2 (Fin N))) ω} := by
          apply Finset.sum_congr rfl
          intro AB hAB
          have hm : MeasurableSet {ω : Set (Sym2 (Fin N)) |
              Disjoint (↑(crossEdgeFinset AB.1 AB.2) : Set (Sym2 (Fin N))) ω} :=
            (Set.to_countable _).measurableSet
          simpa [Set.indicator, hm] using
            (MeasureTheory.lintegral_indicator_one
              (μ := setBer((Sym2.diagSetᶜ : Set (Sym2 (Fin N))), p)) hm)
    _ = ∑ _AB ∈ P, (toNNReal (σ p) : ℝ≥0∞) ^ (k * k) := by
          apply Finset.sum_congr rfl
          intro AB hAB
          rcases AB with ⟨A, B⟩
          rcases mem_holePairs_iff.mp hAB with ⟨hA, hB, hd⟩
          exact hole_event_measure N k p A B hA hB hd
    _ = (P.card : ℝ≥0∞) * (toNNReal (σ p) : ℝ≥0∞) ^ (k * k) := by simp
    _ ≤ ((Nat.choose N k : ℝ≥0∞) ^ 2) *
          (toNNReal (σ p) : ℝ≥0∞) ^ (k * k) := by
      gcongr
      have hP : P.card ≤ (Nat.choose N k) ^ 2 := by
        calc
          P.card ≤ (univ.powersetCard k ×ˢ univ.powersetCard k :
              Finset (Finset (Fin N) × Finset (Fin N))).card := by
                exact Finset.card_filter_le _ _
          _ = (Nat.choose N k) ^ 2 := by simp [pow_two]
      exact_mod_cast hP

def randomEdgeCount (N : ℕ) (ω : Set (Sym2 (Fin N))) : ℕ := by
  classical
  exact ((pairEdgeFinset (univ : Finset (Fin N))).filter fun e ↦ e ∈ ω).card

lemma randomEdgeCount_lintegral_eq (N : ℕ) (p : I) :
    ∫⁻ ω, (randomEdgeCount N ω : ℝ≥0∞) ∂
      setBer((Sym2.diagSetᶜ : Set (Sym2 (Fin N))), p) =
        (Nat.choose N 2 : ℝ≥0∞) * (toNNReal p : ℝ≥0∞) := by
  classical
  let E := pairEdgeFinset (univ : Finset (Fin N))
  have hcount : ∀ ω : Set (Sym2 (Fin N)),
      (randomEdgeCount N ω : ℝ≥0∞) =
        ∑ e ∈ E, if e ∈ ω then 1 else 0 := by
    intro ω
    simp [randomEdgeCount, E]
  calc
    ∫⁻ ω, (randomEdgeCount N ω : ℝ≥0∞) ∂
        setBer((Sym2.diagSetᶜ : Set (Sym2 (Fin N))), p) =
      ∫⁻ ω, ∑ e ∈ E, if e ∈ ω then (1 : ℝ≥0∞) else 0 ∂
        setBer((Sym2.diagSetᶜ : Set (Sym2 (Fin N))), p) := by
          apply lintegral_congr
          exact hcount
    _ = ∑ e ∈ E, ∫⁻ ω, if e ∈ ω then (1 : ℝ≥0∞) else 0 ∂
        setBer((Sym2.diagSetᶜ : Set (Sym2 (Fin N))), p) := by
          simp_rw [MeasureTheory.lintegral_finsetSum _ (fun _ _ ↦ measurable_of_countable _)]
    _ = ∑ _e ∈ E, (toNNReal p : ℝ≥0∞) := by
          apply Finset.sum_congr rfl
          intro e he
          have heU : e ∈ (Sym2.diagSetᶜ : Set (Sym2 (Fin N))) :=
            pairEdgeFinset_subset_diagCompl _ he
          have hm : MeasurableSet {ω : Set (Sym2 (Fin N)) | e ∈ ω} :=
            (Set.to_countable _).measurableSet
          calc
            ∫⁻ ω, (if e ∈ ω then (1 : ℝ≥0∞) else 0) ∂
                setBer((Sym2.diagSetᶜ : Set (Sym2 (Fin N))), p) =
              setBer((Sym2.diagSetᶜ : Set (Sym2 (Fin N))), p)
                {ω : Set (Sym2 (Fin N)) | e ∈ ω} := by
                  simpa [Set.indicator, hm] using
                    (MeasureTheory.lintegral_indicator_one
                      (μ := setBer((Sym2.diagSetᶜ : Set (Sym2 (Fin N))), p)) hm)
            _ = (toNNReal p : ℝ≥0∞) := by
              simpa using setBernoulli_superset_finset
                (u := (Sym2.diagSetᶜ : Set (Sym2 (Fin N)))) (p := p) (t := {e})
                (by simpa using heU)
    _ = (E.card : ℝ≥0∞) * (toNNReal p : ℝ≥0∞) := by simp
    _ = (Nat.choose N 2 : ℝ≥0∞) * (toNNReal p : ℝ≥0∞) := by
      simp [E, pairEdgeFinset_card]

lemma randomEdgeCount_eq_card_edgeSet (N : ℕ) (ω : Set (Sym2 (Fin N))) :
    randomEdgeCount N ω = Nat.card (SimpleGraph.fromEdgeSet ω).edgeSet := by
  classical
  let := Fintype.ofFinite (SimpleGraph.fromEdgeSet ω).edgeSet
  have hcard : Nat.card (SimpleGraph.fromEdgeSet ω).edgeSet =
      (SimpleGraph.fromEdgeSet ω).edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
  rw [hcard]
  apply congrArg Finset.card
  ext e
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet]
  simp [mem_pairEdgeFinset_iff, and_comm]

end

end
end

/-! ### Upstream module `ErdosProblems/Erdos720/Analytic.lean` -/

section
open _root_.Filter _root_.Finset
open _root_.MeasureTheory _root_.ProbabilityTheory unitInterval
open scoped _root_.SimpleGraph _root_.Topology _root_.ENNReal

noncomputable section

section

lemma markov_quarter {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ℝ≥0∞} {N : ℝ≥0∞}
    (hX : AEMeasurable X μ)
    (hEX : ∫⁻ ω, X ω ∂μ ≤ N / 8) :
    μ {ω | N / 2 < X ω} ≤ (1 / 4 : ℝ≥0∞) := by
  by_cases hN0 : N = 0
  · subst hN0
    have hint : ∫⁻ ω, X ω ∂μ = 0 := by
      simpa using le_antisymm hEX (by simp)
    have hX0 : X =ᵐ[μ] 0 := (lintegral_eq_zero_iff' hX).1 hint
    have hnull : μ {ω | 0 < X ω} = 0 := by
      simpa [pos_iff_ne_zero] using (MeasureTheory.ae_iff.mp hX0)
    have hnull' : μ {ω | 0 / 2 < X ω} = 0 := by
      simpa using hnull
    rw [hnull']
    simp
  · by_cases hNtop : N = ∞
    · subst hNtop
      have hhalf : (∞ : ℝ≥0∞) / 2 = ∞ := by
        simpa using (ENNReal.top_div_coe : (∞ : ℝ≥0∞) / (2 : ℕ) = ∞)
      have hempty : {ω | (∞ : ℝ≥0∞) / 2 < X ω} = ∅ := by
        ext ω
        rw [hhalf]
        simp
      rw [hempty]
      simp
    · have hhalf_ne_zero : N / 2 ≠ 0 := by
        exact ENNReal.div_ne_zero.2 ⟨hN0, by simp⟩
      have hhalf_ne_top : N / 2 ≠ ∞ := ENNReal.div_ne_top hNtop (by simp)
      have hmarkov : μ {ω | N / 2 ≤ X ω} ≤ (∫⁻ ω, X ω ∂μ) / (N / 2) :=
        meas_ge_le_lintegral_div hX hhalf_ne_zero hhalf_ne_top
      have hsubset : {ω | N / 2 < X ω} ⊆ {ω | N / 2 ≤ X ω} := by
        intro ω hω
        simpa only [Set.mem_ofPred_eq] using hω.le
      refine (measure_mono hsubset).trans ?_
      refine hmarkov.trans ?_
      calc
        (∫⁻ ω, X ω ∂μ) / (N / 2) ≤ (N / 8) / (N / 2) :=
          ENNReal.div_le_div_right hEX _
        _ = (1 / 4 : ℝ≥0∞) := by
          calc
            (N / 8) / (N / 2) = ((1 / 8 : ℝ≥0∞) / (1 / 2 : ℝ≥0∞)) := by
              simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
                (ENNReal.mul_div_mul_left
                  (a := (1 / 8 : ℝ≥0∞)) (b := (1 / 2 : ℝ≥0∞)) (c := N) hN0 hNtop)
            _ = (1 / 4 : ℝ≥0∞) := by
              rw [ENNReal.div_eq_inv_mul]
              simp
              simpa [mul_comm] using
                (show ((8 : ℝ≥0∞)⁻¹ * 2) = (1 / 4 : ℝ≥0∞) by
                  rw [← ENNReal.div_eq_inv_mul]
                  simpa using congrArg (fun x : NNReal => (x : ℝ≥0∞))
                    (show ((2 : NNReal) / 8) = (1 / 4 : NNReal) by norm_num))

lemma positive_nat_markov {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Y : Ω → ℕ}
    (hY : AEMeasurable (fun ω => (Y ω : ℝ≥0∞)) μ)
    (hEY : ∫⁻ ω, (Y ω : ℝ≥0∞) ∂μ < 1 / 4) :
    μ {ω | 0 < Y ω} < (1 / 4 : ℝ≥0∞) := by
  have hle : μ {ω | 0 < Y ω} ≤ ∫⁻ ω, (Y ω : ℝ≥0∞) ∂μ := by
    refine MeasureTheory.meas_le_lintegral₀ hY ?_
    intro ω hω
    exact_mod_cast Nat.succ_le_iff.2 hω
  exact lt_of_le_of_lt hle hEY

lemma measure_union_lt_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {A B : Set Ω} (hA : μ A ≤ (1 / 4 : ℝ≥0∞)) (hB : μ B < (1 / 4 : ℝ≥0∞)) :
    μ (A ∪ B) < 1 := by
  calc
    μ (A ∪ B) ≤ μ A + μ B := measure_union_le _ _
    _ ≤ (1 / 4 : ℝ≥0∞) + μ B := by gcongr
    _ < (1 / 4 : ℝ≥0∞) + 1 / 4 := by
          exact ENNReal.add_lt_add_left (by simp) hB
    _ < 1 := by
          have htr :
              (((1 / 4 : ℝ≥0∞) + 1 / 4).toReal) < (1 : ℝ≥0∞).toReal := by
            norm_num [ENNReal.toReal_add]
          exact (ENNReal.toReal_lt_toReal (by simp) (by simp)).1 htr

lemma hole_real_bound (k : ℕ) (hk : 16 ≤ k) :
    (Nat.choose (7 * k) k : ℝ) ^ 2 *
        (1 - (16 : ℝ) / k) ^ (k * k) < 1 / 4 := by
  have hkpos : 0 < k := by omega
  have hbase_nonneg : 0 ≤ 1 - (16 : ℝ) / k := by
    rw [sub_nonneg, div_le_one (by exact_mod_cast hkpos : (0 : ℝ) < k)]
    exact_mod_cast hk
  have hblock : (1 - (16 : ℝ) / k) ^ k ≤ Real.exp (-16) := by
    exact Real.one_sub_div_pow_le_exp_neg (by exact_mod_cast hk)
  have hexp : Real.exp (-16) < (1 / 2 : ℝ) ^ 16 := by
    have h1 : Real.exp (-1) < (1 / 2 : ℝ) := Real.exp_neg_one_lt_half
    have hp := pow_lt_pow_left₀ h1 (Real.exp_pos (-1)).le (by norm_num : 16 ≠ 0)
    rw [← Real.exp_nat_mul] at hp
    norm_num at hp ⊢
    exact hp
  have hhole : (1 - (16 : ℝ) / k) ^ (k * k) < ((1 / 2 : ℝ) ^ 16) ^ k := by
    rw [pow_mul]
    exact pow_lt_pow_left₀ (lt_of_le_of_lt hblock hexp)
      (pow_nonneg hbase_nonneg k) hkpos.ne'
  have hchooseNat : Nat.choose (7 * k) k ≤ 2 ^ (7 * k) := Nat.choose_le_two_pow _ _
  have hchoose : (Nat.choose (7 * k) k : ℝ) ≤ (128 : ℝ) ^ k := by
    have hc : (Nat.choose (7 * k) k : ℝ) ≤ ((2 ^ (7 * k) : ℕ) : ℝ) := by
      exact_mod_cast hchooseNat
    calc
      (Nat.choose (7 * k) k : ℝ) ≤ ((2 ^ (7 * k) : ℕ) : ℝ) := hc
      _ = (128 : ℝ) ^ k := by norm_num [pow_mul]
  have hchoose_sq : (Nat.choose (7 * k) k : ℝ) ^ 2 ≤ (16384 : ℝ) ^ k := by
    calc
      (Nat.choose (7 * k) k : ℝ) ^ 2 ≤ ((128 : ℝ) ^ k) ^ 2 := by
        gcongr
      _ = (16384 : ℝ) ^ k := by
        rw [pow_two, ← mul_pow]
        norm_num
  calc
    (Nat.choose (7 * k) k : ℝ) ^ 2 * (1 - (16 : ℝ) / k) ^ (k * k)
        < (16384 : ℝ) ^ k * (((1 / 2 : ℝ) ^ 16) ^ k) := by
          exact lt_of_le_of_lt
            (mul_le_mul_of_nonneg_right hchoose_sq (pow_nonneg hbase_nonneg _))
            (mul_lt_mul_of_pos_left hhole (pow_pos (by norm_num) _))
    _ = (1 / 4 : ℝ) ^ k := by
      rw [← mul_pow]
      norm_num
    _ ≤ 1 / 4 := by
      exact pow_le_of_le_one (by norm_num) (by norm_num) (by omega)

/-- The sparse no-hole graph used in both Ramsey arguments. -/
lemma exists_sparse_noHole_graph (k : ℕ) (hk : 16 ≤ k) :
    ∃ H : SimpleGraph (Fin (7 * k)),
      Nat.card H.edgeSet ≤ 3136 * k ∧
      ∀ A B : Finset (Fin (7 * k)), A.card = k → B.card = k → Disjoint A B →
        ∃ a ∈ A, ∃ b ∈ B, H.Adj a b := by
  classical
  have hkpos : 0 < k := by omega
  let p : I := ⟨(16 : ℝ) / k, by positivity, by
    rw [div_le_one (by exact_mod_cast hkpos : (0 : ℝ) < k)]
    exact_mod_cast hk⟩
  let μ : Measure (Set (Sym2 (Fin (7 * k)))) :=
    setBer((Sym2.diagSetᶜ : Set (Sym2 (Fin (7 * k)))), p)
  have hp_real : ((toNNReal p : NNReal) : ℝ) = (16 : ℝ) / k := by
    simp [p]
  have hs_real : ((toNNReal (σ p) : NNReal) : ℝ) = 1 - (16 : ℝ) / k := by
    have hsum : ((toNNReal (σ p) : NNReal) : ℝ) + (16 : ℝ) / k = 1 := by
      simp [p]
    linarith
  have hedge_real :
      (Nat.choose (7 * k) 2 : ℝ) * ((16 : ℝ) / k) ≤ (784 * k : ℕ) := by
    have hcNat : Nat.choose (7 * k) 2 ≤ (7 * k) ^ 2 := Nat.choose_le_pow _ _
    have hc : (Nat.choose (7 * k) 2 : ℝ) ≤ ((7 * k : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast hcNat
    calc
      (Nat.choose (7 * k) 2 : ℝ) * ((16 : ℝ) / k)
          ≤ (((7 * k : ℕ) : ℝ) ^ 2) * ((16 : ℝ) / k) := by
            gcongr
      _ = (784 * k : ℕ) := by
        norm_num [Nat.cast_mul]
        field_simp
        ring
  have hEX :
      ∫⁻ ω, (randomEdgeCount (7 * k) ω : ℝ≥0∞) ∂μ ≤
        (6272 * k : ℕ) / 8 := by
    rw [show μ = setBer((Sym2.diagSetᶜ : Set (Sym2 (Fin (7 * k)))), p) from rfl,
      randomEdgeCount_lintegral_eq]
    have hp_enn : ((toNNReal p : NNReal) : ℝ≥0∞) =
        ENNReal.ofReal ((16 : ℝ) / k) := by
      rw [ENNReal.coe_nnreal_eq]
      simp [hp_real]
    rw [← ENNReal.ofReal_natCast, hp_enn,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (Nat.choose (7 * k) 2 : ℝ))]
    have hright : ENNReal.ofReal ((784 * k : ℕ) : ℝ) =
        ((6272 * k : ℕ) : ℝ≥0∞) / 8 := by
      rw [Nat.cast_mul]
      norm_num only [Nat.cast_ofNat]
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 784)]
      norm_num only [ENNReal.ofReal_ofNat, Nat.cast_ofNat, ENNReal.ofReal_natCast]
      have hcast : ((6272 * k : ℕ) : ℝ≥0∞) =
          (6272 : ℝ≥0∞) * (k : ℝ≥0∞) := by exact_mod_cast (Nat.cast_mul 6272 k)
      rw [hcast]
      change (784 : ℝ≥0∞) * (k : ℝ≥0∞) =
        ((6272 : ℝ≥0∞) * (k : ℝ≥0∞)) / 8
      have hc : (784 : ℝ≥0∞) = 6272 * (8 : ℝ≥0∞)⁻¹ := by
        have hnn : (784 : NNReal) = 6272 * (8 : NNReal)⁻¹ := by norm_num
        simpa using congrArg (fun x : NNReal ↦ (x : ℝ≥0∞)) hnn
      rw [div_eq_mul_inv]
      calc
        (784 : ℝ≥0∞) * k = k * 784 := mul_comm _ _
        _ = k * (6272 * (8 : ℝ≥0∞)⁻¹) := by rw [hc]
        _ = 6272 * k * (8 : ℝ≥0∞)⁻¹ := by ac_rfl
    rw [← hright]
    exact ENNReal.ofReal_le_ofReal hedge_real
  have hEY :
      ∫⁻ ω, (holeCount (7 * k) k ω : ℝ≥0∞) ∂μ < 1 / 4 := by
    refine lt_of_le_of_lt (by simpa [μ] using holeCount_lintegral_le (7 * k) k p) ?_
    have hs_enn : ((toNNReal (σ p) : NNReal) : ℝ≥0∞) =
        ENNReal.ofReal (1 - (16 : ℝ) / k) := by
      rw [ENNReal.coe_nnreal_eq]
      simp [hs_real]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity) 2,
      hs_enn, ← ENNReal.ofReal_pow (by
        rw [sub_nonneg, div_le_one (by exact_mod_cast hkpos : (0 : ℝ) < k)]
        exact_mod_cast hk) (k * k),
      ← ENNReal.ofReal_mul (sq_nonneg (Nat.choose (7 * k) k : ℝ))]
    have hbound := (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1 / 4)).2
      (hole_real_bound k hk)
    simpa using hbound
  have hEdgeMeas : AEMeasurable
      (fun ω ↦ (randomEdgeCount (7 * k) ω : ℝ≥0∞)) μ :=
    (measurable_of_countable _).aemeasurable
  have hHoleMeas : AEMeasurable
      (fun ω ↦ (holeCount (7 * k) k ω : ℝ≥0∞)) μ :=
    (measurable_of_countable _).aemeasurable
  let BadEdge : Set (Set (Sym2 (Fin (7 * k)))) :=
    {ω | ((6272 * k : ℕ) : ℝ≥0∞) / 2 < randomEdgeCount (7 * k) ω}
  let BadHole : Set (Set (Sym2 (Fin (7 * k)))) :=
    {ω | 0 < holeCount (7 * k) k ω}
  have hBadEdge : μ BadEdge ≤ (1 / 4 : ℝ≥0∞) := by
    simpa [BadEdge] using markov_quarter μ hEdgeMeas hEX
  have hBadHole : μ BadHole < (1 / 4 : ℝ≥0∞) := by
    simpa [BadHole] using positive_nat_markov μ hHoleMeas hEY
  have hUnionLt : μ (BadEdge ∪ BadHole) < 1 :=
    measure_union_lt_one μ hBadEdge hBadHole
  have hUnionMeas : MeasurableSet (BadEdge ∪ BadHole) :=
    (Set.to_countable _).measurableSet
  let Good : Set (Set (Sym2 (Fin (7 * k)))) := (BadEdge ∪ BadHole)ᶜ
  have hGood_ne_zero : μ Good ≠ 0 := by
    intro hzero
    have hsum : μ (BadEdge ∪ BadHole) + μ Good = 1 := by
      simpa [μ, Good] using (measure_add_measure_compl (μ := μ) hUnionMeas)
    rw [hzero, add_zero] at hsum
    exact (not_lt_of_ge hsum.ge) hUnionLt
  obtain ⟨ω, hω⟩ := MeasureTheory.nonempty_of_measure_ne_zero hGood_ne_zero
  have hωnot : ω ∉ BadEdge ∪ BadHole := by simpa [Good] using hω
  have hedge_enn : (randomEdgeCount (7 * k) ω : ℝ≥0∞) ≤
      ((3136 * k : ℕ) : ℝ≥0∞) := by
    have hle : (randomEdgeCount (7 * k) ω : ℝ≥0∞) ≤
        ((6272 * k : ℕ) : ℝ≥0∞) / 2 := by
      exact le_of_not_gt (fun h ↦ hωnot (Or.inl h))
    convert hle using 1
    have hcast1 : ((3136 * k : ℕ) : ℝ≥0∞) =
        (3136 : ℝ≥0∞) * (k : ℝ≥0∞) := by exact_mod_cast (Nat.cast_mul 3136 k)
    have hcast2 : ((6272 * k : ℕ) : ℝ≥0∞) =
        (6272 : ℝ≥0∞) * (k : ℝ≥0∞) := by exact_mod_cast (Nat.cast_mul 6272 k)
    rw [hcast1, hcast2]
    change (3136 : ℝ≥0∞) * (k : ℝ≥0∞) =
      ((6272 : ℝ≥0∞) * (k : ℝ≥0∞)) / 2
    have hc : (3136 : ℝ≥0∞) = 6272 * (2 : ℝ≥0∞)⁻¹ := by
      have hnn : (3136 : NNReal) = 6272 * (2 : NNReal)⁻¹ := by norm_num
      simpa using congrArg (fun x : NNReal ↦ (x : ℝ≥0∞)) hnn
    rw [div_eq_mul_inv]
    calc
      (3136 : ℝ≥0∞) * k = k * 3136 := mul_comm _ _
      _ = k * (6272 * (2 : ℝ≥0∞)⁻¹) := by rw [hc]
      _ = 6272 * k * (2 : ℝ≥0∞)⁻¹ := by ac_rfl
  have hedge_nat : randomEdgeCount (7 * k) ω ≤ 3136 * k := by exact_mod_cast hedge_enn
  have hhole_zero : holeCount (7 * k) k ω = 0 := by
    exact Nat.eq_zero_of_not_pos (fun h ↦ hωnot (Or.inr h))
  let H : SimpleGraph (Fin (7 * k)) := SimpleGraph.fromEdgeSet ω
  refine ⟨H, ?_, ?_⟩
  · simpa [H, randomEdgeCount_eq_card_edgeSet] using hedge_nat
  · intro A B hA hB hAB
    obtain ⟨a, ha, b, hb, he⟩ :=
      (holeCount_eq_zero_iff (7 * k) k ω).1 hhole_zero A B hA hB hAB
    have hne : a ≠ b := by
      simpa using crossEdgeFinset_subset_diagCompl hAB
        (mem_crossEdgeFinset_iff.mpr ⟨a, ha, b, hb, rfl⟩)
    exact ⟨a, ha, b, hb, by simpa [H, SimpleGraph.fromEdgeSet_adj] using And.intro he hne⟩

end

end
end

/-! ### Upstream module `ErdosProblems/Erdos720/GeneralAnalytic.lean` -/

section
open _root_.Filter _root_.Finset
open _root_.MeasureTheory _root_.ProbabilityTheory unitInterval
open scoped _root_.SimpleGraph _root_.Topology _root_.ENNReal

noncomputable section

section

open _root_.SimpleGraph

lemma hole_real_bound_linear (C N k : ℕ) (hC : 1 ≤ C)
    (hk : 2 * C + 2 ≤ k) (hN : N ≤ C * k) :
    (Nat.choose N k : ℝ) ^ 2 *
        (1 - ((2 * C + 2 : ℕ) : ℝ) / k) ^ (k * k) < 1 / 4 := by
  have hkpos : 0 < k := by omega
  have hAk : 2 * C + 2 ≤ k := hk
  have hbase_nonneg : 0 ≤ 1 - ((2 * C + 2 : ℕ) : ℝ) / k := by
    rw [sub_nonneg, div_le_one (by exact_mod_cast hkpos : (0 : ℝ) < k)]
    exact_mod_cast hAk
  have hblock :
      (1 - ((2 * C + 2 : ℕ) : ℝ) / k) ^ k ≤
        Real.exp (-((2 * C + 2 : ℕ) : ℝ)) := by
    exact Real.one_sub_div_pow_le_exp_neg (by exact_mod_cast hAk)
  have hApos : 0 < 2 * C + 2 := by omega
  have hexp : Real.exp (-((2 * C + 2 : ℕ) : ℝ)) <
      (1 / 2 : ℝ) ^ (2 * C + 2) := by
    have h1 : Real.exp (-1) < (1 / 2 : ℝ) := Real.exp_neg_one_lt_half
    have hp := pow_lt_pow_left₀ h1 (Real.exp_pos (-1)).le hApos.ne'
    rw [← Real.exp_nat_mul] at hp
    have heq : -((2 * C + 2 : ℕ) : ℝ) =
        ((2 * C + 2 : ℕ) : ℝ) * (-1) := by ring
    rw [heq]
    exact hp
  have hhole :
      (1 - ((2 * C + 2 : ℕ) : ℝ) / k) ^ (k * k) <
        (((1 / 2 : ℝ) ^ (2 * C + 2)) ^ k) := by
    rw [pow_mul]
    exact pow_lt_pow_left₀ (lt_of_le_of_lt hblock hexp)
      (pow_nonneg hbase_nonneg k) hkpos.ne'
  have hchooseNat : Nat.choose N k ≤ 2 ^ (C * k) := by
    exact (Nat.choose_le_two_pow N k).trans (Nat.pow_le_pow_right (by omega) hN)
  have hchoose : (Nat.choose N k : ℝ) ≤ (2 : ℝ) ^ (C * k) := by
    exact_mod_cast hchooseNat
  have hchoose_sq : (Nat.choose N k : ℝ) ^ 2 ≤
      ((2 : ℝ) ^ (2 * C)) ^ k := by
    calc
      (Nat.choose N k : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (C * k)) ^ 2 := by gcongr
      _ = ((2 : ℝ) ^ (2 * C)) ^ k := by
        simp only [← pow_mul]
        congr 1
        ac_rfl
  have hbase : (2 : ℝ) ^ (2 * C) * (1 / 2 : ℝ) ^ (2 * C + 2) = 1 / 4 := by
    rw [pow_add, one_div, inv_pow]
    have hpne : (2 : ℝ) ^ (2 * C) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [← mul_assoc, mul_inv_cancel₀ hpne]
    norm_num
  calc
    (Nat.choose N k : ℝ) ^ 2 *
          (1 - ((2 * C + 2 : ℕ) : ℝ) / k) ^ (k * k)
        < ((2 : ℝ) ^ (2 * C)) ^ k *
            (((1 / 2 : ℝ) ^ (2 * C + 2)) ^ k) := by
          exact lt_of_le_of_lt
            (mul_le_mul_of_nonneg_right hchoose_sq (pow_nonneg hbase_nonneg _))
            (mul_lt_mul_of_pos_left hhole (pow_pos (by positivity) _))
    _ = (1 / 4 : ℝ) ^ k := by rw [← mul_pow, hbase]
    _ ≤ 1 / 4 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)

/-- A parameterized first-moment construction of a sparse graph with no
empty `k`-by-`k` bipartite hole. -/
lemma exists_sparse_noHole_graph_linear (C N k : ℕ) (hC : 1 ≤ C)
    (hk : 2 * C + 2 ≤ k) (hN : N ≤ C * k) :
    ∃ H : SimpleGraph (Fin N),
      Nat.card H.edgeSet ≤ 4 * ((2 * C + 2) * C * C) * k ∧
      ∀ X Y : Finset (Fin N), X.card = k → Y.card = k → Disjoint X Y →
        ∃ x ∈ X, ∃ y ∈ Y, H.Adj x y := by
  classical
  have hkpos : 0 < k := by omega
  let p : I := ⟨((2 * C + 2 : ℕ) : ℝ) / k, by positivity, by
    rw [div_le_one (by exact_mod_cast hkpos : (0 : ℝ) < k)]
    exact_mod_cast hk⟩
  let μ : Measure (Set (Sym2 (Fin N))) :=
    setBer((Sym2.diagSetᶜ : Set (Sym2 (Fin N))), p)
  have hp_real : ((toNNReal p : NNReal) : ℝ) = ((2 * C + 2 : ℕ) : ℝ) / k := by
    simp [p]
  have hs_real : ((toNNReal (σ p) : NNReal) : ℝ) =
      1 - ((2 * C + 2 : ℕ) : ℝ) / k := by
    have hsum : ((toNNReal (σ p) : NNReal) : ℝ) +
        ((2 * C + 2 : ℕ) : ℝ) / k = 1 := by
      simp [p]
    linarith
  let E : ℕ := (2 * C + 2) * C * C * k
  have hedge_real :
      (Nat.choose N 2 : ℝ) * (((2 * C + 2 : ℕ) : ℝ) / k) ≤ E := by
    have hcNat : Nat.choose N 2 ≤ N ^ 2 := Nat.choose_le_pow _ _
    have hc : (Nat.choose N 2 : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hcNat
    have hNr : (N : ℝ) ≤ C * k := by exact_mod_cast hN
    calc
      (Nat.choose N 2 : ℝ) * (((2 * C + 2 : ℕ) : ℝ) / k)
          ≤ (N : ℝ) ^ 2 * (((2 * C + 2 : ℕ) : ℝ) / k) := by
            gcongr
      _ ≤ ((C : ℝ) * k) ^ 2 * (((2 * C + 2 : ℕ) : ℝ) / k) := by
            gcongr
      _ = E := by
        dsimp [E]
        push_cast
        field_simp [show (k : ℝ) ≠ 0 by exact_mod_cast hkpos.ne']
  have hEX0 :
      ∫⁻ ω, (randomEdgeCount N ω : ℝ≥0∞) ∂μ ≤ (E : ℝ≥0∞) := by
    rw [show μ = setBer((Sym2.diagSetᶜ : Set (Sym2 (Fin N))), p) from rfl,
      randomEdgeCount_lintegral_eq]
    have hp_enn : ((toNNReal p : NNReal) : ℝ≥0∞) =
        ENNReal.ofReal (((2 * C + 2 : ℕ) : ℝ) / k) := by
      rw [ENNReal.coe_nnreal_eq]
      simp [hp_real]
    rw [← ENNReal.ofReal_natCast, hp_enn,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (Nat.choose N 2 : ℝ))]
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hedge_real
  have hscale8 : (8 : ℝ≥0∞) * (E : ℝ≥0∞) / 8 = (E : ℝ≥0∞) := by
    rw [div_eq_mul_inv]
    have hc : (8 : ℝ≥0∞) * (8 : ℝ≥0∞)⁻¹ = 1 := by
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    calc
      (8 : ℝ≥0∞) * E * (8 : ℝ≥0∞)⁻¹ = E * (8 * (8 : ℝ≥0∞)⁻¹) := by ac_rfl
      _ = E := by rw [hc, mul_one]
  have hEX :
      ∫⁻ ω, (randomEdgeCount N ω : ℝ≥0∞) ∂μ ≤
        ((8 : ℝ≥0∞) * (E : ℝ≥0∞)) / 8 := by
    rwa [hscale8]
  have hEY :
      ∫⁻ ω, (holeCount N k ω : ℝ≥0∞) ∂μ < 1 / 4 := by
    refine lt_of_le_of_lt (by simpa [μ] using holeCount_lintegral_le N k p) ?_
    have hs_enn : ((toNNReal (σ p) : NNReal) : ℝ≥0∞) =
        ENNReal.ofReal (1 - ((2 * C + 2 : ℕ) : ℝ) / k) := by
      rw [ENNReal.coe_nnreal_eq]
      simp [hs_real]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity) 2,
      hs_enn, ← ENNReal.ofReal_pow (by
        rw [sub_nonneg, div_le_one (by exact_mod_cast hkpos : (0 : ℝ) < k)]
        exact_mod_cast hk) (k * k),
      ← ENNReal.ofReal_mul (sq_nonneg (Nat.choose N k : ℝ))]
    have hbound := (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1 / 4)).2
      (hole_real_bound_linear C N k hC hk hN)
    simpa using hbound
  have hEdgeMeas : AEMeasurable
      (fun ω ↦ (randomEdgeCount N ω : ℝ≥0∞)) μ :=
    (measurable_of_countable _).aemeasurable
  have hHoleMeas : AEMeasurable
      (fun ω ↦ (holeCount N k ω : ℝ≥0∞)) μ :=
    (measurable_of_countable _).aemeasurable
  let BadEdge : Set (Set (Sym2 (Fin N))) :=
    {ω | ((8 : ℝ≥0∞) * (E : ℝ≥0∞)) / 2 < randomEdgeCount N ω}
  let BadHole : Set (Set (Sym2 (Fin N))) := {ω | 0 < holeCount N k ω}
  have hBadEdge : μ BadEdge ≤ (1 / 4 : ℝ≥0∞) := by
    simpa [BadEdge] using markov_quarter μ hEdgeMeas hEX
  have hBadHole : μ BadHole < (1 / 4 : ℝ≥0∞) := by
    simpa [BadHole] using positive_nat_markov μ hHoleMeas hEY
  have hUnionLt : μ (BadEdge ∪ BadHole) < 1 :=
    measure_union_lt_one μ hBadEdge hBadHole
  have hUnionMeas : MeasurableSet (BadEdge ∪ BadHole) :=
    (Set.to_countable _).measurableSet
  let Good : Set (Set (Sym2 (Fin N))) := (BadEdge ∪ BadHole)ᶜ
  have hGood_ne_zero : μ Good ≠ 0 := by
    intro hzero
    have hsum : μ (BadEdge ∪ BadHole) + μ Good = 1 := by
      simpa [μ, Good] using (measure_add_measure_compl (μ := μ) hUnionMeas)
    rw [hzero, add_zero] at hsum
    exact (not_lt_of_ge hsum.ge) hUnionLt
  obtain ⟨ω, hω⟩ := MeasureTheory.nonempty_of_measure_ne_zero hGood_ne_zero
  have hωnot : ω ∉ BadEdge ∪ BadHole := by simpa [Good] using hω
  have hscale2 : (8 : ℝ≥0∞) * (E : ℝ≥0∞) / 2 =
      (4 : ℝ≥0∞) * (E : ℝ≥0∞) := by
    rw [div_eq_mul_inv]
    have hc : (8 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 4 := by
      have hc2 : (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 1 :=
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
      calc
        (8 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ =
            ((4 : ℝ≥0∞) * 2) * (2 : ℝ≥0∞)⁻¹ := by norm_num
        _ = 4 * ((2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹) := by rw [mul_assoc]
        _ = 4 := by rw [hc2, mul_one]
    calc
      (8 : ℝ≥0∞) * E * (2 : ℝ≥0∞)⁻¹ = E * (8 * (2 : ℝ≥0∞)⁻¹) := by ac_rfl
      _ = 4 * E := by rw [hc]; ac_rfl
  have hedge_enn : (randomEdgeCount N ω : ℝ≥0∞) ≤
      ((4 * E : ℕ) : ℝ≥0∞) := by
    have hle : (randomEdgeCount N ω : ℝ≥0∞) ≤
        ((8 : ℝ≥0∞) * (E : ℝ≥0∞)) / 2 :=
      le_of_not_gt (fun h ↦ hωnot (Or.inl h))
    rw [hscale2] at hle
    exact_mod_cast hle
  have hedge_nat : randomEdgeCount N ω ≤ 4 * E := by exact_mod_cast hedge_enn
  have hhole_zero : holeCount N k ω = 0 :=
    Nat.eq_zero_of_not_pos (fun h ↦ hωnot (Or.inr h))
  let H : SimpleGraph (Fin N) := SimpleGraph.fromEdgeSet ω
  refine ⟨H, ?_, ?_⟩
  · simpa [H, E, randomEdgeCount_eq_card_edgeSet, mul_assoc] using hedge_nat
  · intro X Y hX hY hXY
    obtain ⟨x, hx, y, hy, he⟩ :=
      (holeCount_eq_zero_iff N k ω).1 hhole_zero X Y hX hY hXY
    have hne : x ≠ y := by
      simpa using crossEdgeFinset_subset_diagCompl hXY
        (mem_crossEdgeFinset_iff.mpr ⟨x, hx, y, hy, rfl⟩)
    exact ⟨x, hx, y, hy, by simpa [H, SimpleGraph.fromEdgeSet_adj] using And.intro he hne⟩

end

end
end

/-! ### Upstream module `ErdosProblems/Erdos720/CycleHost.lean` -/

section
section

open _root_.Finset _root_.SimpleGraph

def cycleVertexConstant : ℕ := 8520192
def cycleRamseyEdgeConstant : ℕ :=
  4 * ((2 * cycleVertexConstant + 2) * cycleVertexConstant * cycleVertexConstant)

lemma card_cycleTemplate_le (n : ℕ) :
    Fintype.card (CycleTemplate n) ≤ cycleVertexConstant * n := by
  cases n with
  | zero => simp [CycleTemplate, TripType, outerHoleSize, innerHoleSize]
  | succ n =>
      dsimp [CycleTemplate]
      rw [card_tripType]
      · dsimp [outerHoleSize, innerHoleSize, cycleVertexConstant]
        omega
      · dsimp [outerHoleSize, innerHoleSize]
        omega

/-- For all sufficiently large `n`, there is a linearly sparse finite graph
which arrows the actual cycle graph `C_n`. -/
lemma exists_linear_cycle_ramsey_host (n : ℕ)
    (hn : 2 * cycleVertexConstant + 2 ≤ n) :
    ∃ H : SimpleGraph (Fin (Fintype.card (CycleTemplate n))),
      Nat.card H.edgeSet ≤ cycleRamseyEdgeConstant * n ∧
      Arrows H (cycleGraph n) := by
  classical
  have hnDet : 2113536 ≤ n := by
    dsimp [cycleVertexConstant] at hn
    omega
  obtain ⟨H, hEdges, hNoHole⟩ := exists_sparse_noHole_graph_linear
    cycleVertexConstant (Fintype.card (CycleTemplate n)) n (by
      dsimp [cycleVertexConstant]
      omega) hn (card_cycleTemplate_le n)
  let e : CycleTemplate n ≃ Fin (Fintype.card (CycleTemplate n)) :=
    Fintype.equivFin (CycleTemplate n)
  let HT : SimpleGraph (CycleTemplate n) := H.comap e
  have hHTNoHole : ∀ X Y : Finset (CycleTemplate n), X.card = n → Y.card = n →
      Disjoint X Y → ∃ x ∈ X, ∃ y ∈ Y, HT.Adj x y := by
    intro X Y hX hY hXY
    obtain ⟨xv, hxv, yv, hyv, hxy⟩ := hNoHole (X.map e.toEmbedding)
      (Y.map e.toEmbedding) (by simpa using hX) (by simpa using hY)
      ((Finset.disjoint_map e.toEmbedding).2 hXY)
    rcases Finset.mem_map.mp hxv with ⟨x, hx, rfl⟩
    rcases Finset.mem_map.mp hyv with ⟨y, hy, rfl⟩
    exact ⟨x, hx, y, hy, by simpa [HT] using hxy⟩
  have hTemplateArrows : Arrows HT (cycleGraph n) :=
    cycleTemplate_arrows_of_noHole hnDet HT hHTNoHole
  refine ⟨H, ?_, ?_⟩
  · simpa [cycleRamseyEdgeConstant, mul_assoc] using hEdges
  · intro R hRH
    let RT : SimpleGraph (CycleTemplate n) := R.comap e
    have hRT : RT ≤ HT := by
      intro x y hxy
      exact hRH hxy
    rcases hTemplateArrows RT hRT with hred | hblue
    · left
      exact hred.trans (Embedding.comap e.toEmbedding R).isContained
    · right
      have heq : HT \ RT = (H \ R).comap e := by
        ext x y
        simp [HT, RT]
      rw [heq] at hblue
      exact hblue.trans (Embedding.comap e.toEmbedding (H \ R)).isContained

end

end

/-! ### Upstream module `ErdosProblems/Erdos720/PathHost.lean` -/

section
open _root_.Finset
open scoped _root_.SimpleGraph

noncomputable section

section

open _root_.SimpleGraph

lemma two_crossing_subsets {V : Type*} [DecidableEq V]
    (k : ℕ) (U W A D : Finset V)
    (hUW : Disjoint U W) (hU : U.card = 3 * k) (hW : W.card = 3 * k)
    (hAD : Disjoint A D) (hA : A.card = (5 * k) / 2) (hD : D.card = (5 * k) / 2)
    (hAsub : A ⊆ U ∪ W) (hDsub : D ⊆ U ∪ W) :
    (∃ X Y : Finset V, X ⊆ A ∩ U ∧ Y ⊆ D ∩ W ∧ X.card = k ∧ Y.card = k) ∨
    (∃ X Y : Finset V, X ⊆ A ∩ W ∧ Y ⊆ D ∩ U ∧ X.card = k ∧ Y.card = k) := by
  classical
  have hAU_AW : Disjoint (A ∩ U) (A ∩ W) := by
    rw [Finset.disjoint_left]
    intro x hxU hxW
    exact Finset.disjoint_left.mp hUW (Finset.mem_inter.mp hxU).2 (Finset.mem_inter.mp hxW).2
  have hDU_DW : Disjoint (D ∩ U) (D ∩ W) := by
    rw [Finset.disjoint_left]
    intro x hxU hxW
    exact Finset.disjoint_left.mp hUW (Finset.mem_inter.mp hxU).2 (Finset.mem_inter.mp hxW).2
  have hAunion : (A ∩ U) ∪ (A ∩ W) = A := by
    ext x
    simp only [mem_union, mem_inter]
    constructor
    · tauto
    · intro hx
      have := hAsub hx
      simp only [mem_union] at this
      tauto
  have hDunion : (D ∩ U) ∪ (D ∩ W) = D := by
    ext x
    simp only [mem_union, mem_inter]
    constructor
    · tauto
    · intro hx
      have := hDsub hx
      simp only [mem_union] at this
      tauto
  have hAcard : (A ∩ U).card + (A ∩ W).card = (5 * k) / 2 := by
    rw [← Finset.card_union_of_disjoint hAU_AW, hAunion, hA]
  have hDcard : (D ∩ U).card + (D ∩ W).card = (5 * k) / 2 := by
    rw [← Finset.card_union_of_disjoint hDU_DW, hDunion, hD]
  have hcapU : (A ∩ U).card + (D ∩ U).card ≤ 3 * k := by
    have hd : Disjoint (A ∩ U) (D ∩ U) :=
      Finset.disjoint_left.mpr fun x hxA hxD ↦
        Finset.disjoint_left.mp hAD (Finset.mem_inter.mp hxA).1 (Finset.mem_inter.mp hxD).1
    rw [← Finset.card_union_of_disjoint hd, ← hU]
    exact Finset.card_le_card (by intro x hx; simp only [mem_union, mem_inter] at hx; tauto)
  have hcapW : (A ∩ W).card + (D ∩ W).card ≤ 3 * k := by
    have hd : Disjoint (A ∩ W) (D ∩ W) :=
      Finset.disjoint_left.mpr fun x hxA hxD ↦
        Finset.disjoint_left.mp hAD (Finset.mem_inter.mp hxA).1 (Finset.mem_inter.mp hxD).1
    rw [← Finset.card_union_of_disjoint hd, ← hW]
    exact Finset.card_le_card (by intro x hx; simp only [mem_union, mem_inter] at hx; tauto)
  by_cases hAU : k ≤ (A ∩ U).card
  · by_cases hDW : k ≤ (D ∩ W).card
    · left
      obtain ⟨X, hX, hXcard⟩ := Finset.exists_subset_card_eq (s := A ∩ U) hAU
      obtain ⟨Y, hY, hYcard⟩ := Finset.exists_subset_card_eq (s := D ∩ W) hDW
      exact ⟨X, Y, hX, hY, hXcard, hYcard⟩
    · have hDU : k ≤ (D ∩ U).card := by
        by_contra h
        omega
      have hAW : k ≤ (A ∩ W).card := by
        by_contra h
        omega
      right
      obtain ⟨X, hX, hXcard⟩ := Finset.exists_subset_card_eq (s := A ∩ W) hAW
      obtain ⟨Y, hY, hYcard⟩ := Finset.exists_subset_card_eq (s := D ∩ U) hDU
      exact ⟨X, Y, hX, hY, hXcard, hYcard⟩
  · by_cases hDU : k ≤ (D ∩ U).card
    · have hAW : k ≤ (A ∩ W).card := by
        by_contra h
        omega
      right
      obtain ⟨X, hX, hXcard⟩ := Finset.exists_subset_card_eq (s := A ∩ W) hAW
      obtain ⟨Y, hY, hYcard⟩ := Finset.exists_subset_card_eq (s := D ∩ U) hDU
      exact ⟨X, Y, hX, hY, hXcard, hYcard⟩
    · have hDW : k ≤ (D ∩ W).card := by
        by_contra h
        omega
      have hAW : k ≤ (A ∩ W).card := by
        by_contra h
        omega
      exfalso
      omega

lemma sparse_noHole_arrows_path (k : ℕ) (hk : 16 ≤ k) :
    ∃ H : SimpleGraph (Fin (7 * k)), Nat.card H.edgeSet ≤ 3136 * k ∧
      Arrows H (pathGraph k) := by
  classical
  obtain ⟨H, hHedges, hhole⟩ := exists_sparse_noHole_graph k hk
  refine ⟨H, hHedges, ?_⟩
  intro R hRH
  by_cases hRpath : pathGraph k ⊑ R
  · exact Or.inl hRpath
  by_cases hBpath : pathGraph k ⊑ H \ R
  · exact Or.inr hBpath
  exfalso
  have hkpos : 0 < k := by omega
  obtain ⟨U, W, hUcard, hWcard, hUW, hred⟩ :=
    exists_anticomplete_sets_of_path_free R (3 * k) k hkpos (by simp; omega) hRpath
  let T : Set (Fin (7 * k)) := ↑(U ∪ W)
  let B : SimpleGraph T := (H \ R).induce T
  have hBfree : ¬ pathGraph k ⊑ B := by
    intro hpath
    exact hBpath (hpath.trans (SimpleGraph.Embedding.induce (G := H \ R) T).isContained)
  have hcardT : Fintype.card T = 6 * k := by
    simp [T, Finset.card_union_of_disjoint hUW, hUcard, hWcard]
    omega
  have hsepSize : 2 * ((5 * k) / 2) + k ≤ Fintype.card T + 1 := by
    rw [hcardT]
    omega
  obtain ⟨A₀, D₀, hA₀card, hD₀card, hA₀D₀, hblue₀⟩ :=
    exists_anticomplete_sets_of_path_free B ((5 * k) / 2) k hkpos hsepSize hBfree
  let valEmb : T ↪ Fin (7 * k) := ⟨Subtype.val, Subtype.val_injective⟩
  let A := A₀.map valEmb
  let D := D₀.map valEmb
  have hAcard : A.card = (5 * k) / 2 := by simp [A, hA₀card]
  have hDcard : D.card = (5 * k) / 2 := by simp [D, hD₀card]
  have hAD : Disjoint A D := by
    simp only [A, D, Finset.disjoint_map]
    exact hA₀D₀
  have hAsub : A ⊆ U ∪ W := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨x, hxA, rfl⟩
    exact x.property
  have hDsub : D ⊆ U ∪ W := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨x, hxD, rfl⟩
    exact x.property
  have hblue : ∀ a ∈ A, ∀ d ∈ D, ¬ (H \ R).Adj a d := by
    intro a ha d hd
    rcases Finset.mem_map.mp ha with ⟨a₀, ha₀, rfl⟩
    rcases Finset.mem_map.mp hd with ⟨d₀, hd₀, rfl⟩
    simpa [B, SimpleGraph.induce, valEmb] using hblue₀ a₀ ha₀ d₀ hd₀
  rcases two_crossing_subsets k U W A D hUW hUcard hWcard hAD hAcard hDcard hAsub hDsub with
    ⟨X, Y, hX, hY, hXcard, hYcard⟩ | ⟨X, Y, hX, hY, hXcard, hYcard⟩
  · obtain ⟨x, hx, y, hy, hHxy⟩ := hhole X Y hXcard hYcard (by
      exact hUW.mono (hX.trans Finset.inter_subset_right) (hY.trans Finset.inter_subset_right))
    have hxmem := Finset.mem_inter.mp (hX hx)
    have hymem := Finset.mem_inter.mp (hY hy)
    have hxA : x ∈ A := hxmem.1
    have hyD : y ∈ D := hymem.1
    have hnR : ¬ R.Adj x y := hred x hxmem.2 y hymem.2
    have hnB : ¬ (H \ R).Adj x y := hblue x hxA y hyD
    exact hnB ((SimpleGraph.sdiff_adj H R x y).2 ⟨hHxy, hnR⟩)
  · obtain ⟨x, hx, y, hy, hHxy⟩ := hhole X Y hXcard hYcard (by
      exact hUW.symm.mono (hX.trans Finset.inter_subset_right) (hY.trans Finset.inter_subset_right))
    have hxmem := Finset.mem_inter.mp (hX hx)
    have hymem := Finset.mem_inter.mp (hY hy)
    have hxA : x ∈ A := hxmem.1
    have hyD : y ∈ D := hymem.1
    have hnR : ¬ R.Adj x y := fun hxy ↦ hred y hymem.2 x hxmem.2 hxy.symm
    have hnB : ¬ (H \ R).Adj x y := hblue x hxA y hyD
    exact hnB ((SimpleGraph.sdiff_adj H R x y).2 ⟨hHxy, hnR⟩)

lemma sizeRamsey_path_le (k : ℕ) (hk : 16 ≤ k) :
    sizeRamsey (pathGraph k) ≤ 3136 * k := by
  obtain ⟨H, hE, hA⟩ := sparse_noHole_arrows_path k hk
  exact (sizeRamsey_le_of_witness
    ⟨7 * k, H, rfl, hA⟩).trans hE

end

end
end

/-! ### Upstream module `ErdosProblems/Erdos720/Asymptotic.lean` -/

section
open _root_.Filter _root_.Topology
open scoped _root_.SimpleGraph

noncomputable section

section

open _root_.SimpleGraph

lemma sizeRamsey_cycle_le (n : ℕ) (hn : 2 * cycleVertexConstant + 2 ≤ n) :
    sizeRamsey (cycleGraph n) ≤ cycleRamseyEdgeConstant * n := by
  obtain ⟨H, hE, hA⟩ := exists_linear_cycle_ramsey_host n hn
  exact (sizeRamsey_le_of_witness
    ⟨Fintype.card (CycleTemplate n), H, rfl, hA⟩).trans hE

lemma tendsto_zero_of_eventually_linear (a : ℕ → ℕ) (C : ℕ)
    (hlin : ∀ᶠ n in atTop, a n ≤ C * n) :
    Tendsto (fun n : ℕ ↦ (a n : ℝ) / (n : ℝ) ^ 2) atTop (nhds 0) := by
  apply squeeze_zero'
  · exact Filter.Eventually.of_forall fun n ↦ div_nonneg (by positivity) (sq_nonneg _)
  · filter_upwards [hlin, eventually_gt_atTop 0] with n hn hnpos
    have hnreal : (0 : ℝ) < n := by exact_mod_cast hnpos
    have hcast : (a n : ℝ) ≤ (C * n : ℕ) := by exact_mod_cast hn
    calc
      (a n : ℝ) / (n : ℝ) ^ 2 ≤ (C * n : ℕ) / (n : ℝ) ^ 2 := by
        exact div_le_div_of_nonneg_right hcast (sq_nonneg _)
      _ = (C : ℝ) / n := by
        push_cast
        field_simp
  · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

lemma not_tendsto_atTop_of_eventually_linear (a : ℕ → ℕ) (C : ℕ)
    (hlin : ∀ᶠ n in atTop, a n ≤ C * n) :
    ¬ Tendsto (fun n : ℕ ↦ (a n : ℝ) / (n : ℝ)) atTop atTop := by
  intro htop
  have hlower : ∀ᶠ n : ℕ in atTop,
      (C : ℝ) + 1 ≤ (a n : ℝ) / (n : ℝ) := (tendsto_atTop.1 htop) _
  have hupper : ∀ᶠ n : ℕ in atTop,
      (a n : ℝ) / (n : ℝ) ≤ C := by
    filter_upwards [hlin, eventually_gt_atTop 0] with n hn hnpos
    have hnreal : (0 : ℝ) < n := by exact_mod_cast hnpos
    apply (div_le_iff₀ hnreal).2
    exact_mod_cast hn
  obtain ⟨n, hlo, hup⟩ := (hlower.and hupper).exists
  linarith

lemma eventually_path_linear :
    ∀ᶠ n : ℕ in atTop, sizeRamsey (pathGraph (n + 1)) ≤ 6272 * n := by
  filter_upwards [eventually_ge_atTop 16] with n hn
  calc
    sizeRamsey (pathGraph (n + 1)) ≤ 3136 * (n + 1) :=
      sizeRamsey_path_le (n + 1) (by omega)
    _ ≤ 6272 * n := by omega

lemma eventually_cycle_linear :
    ∀ᶠ n : ℕ in atTop,
      sizeRamsey (cycleGraph n) ≤ cycleRamseyEdgeConstant * n := by
  filter_upwards [eventually_ge_atTop (2 * cycleVertexConstant + 2)] with n hn
  exact sizeRamsey_cycle_le n hn

/-- The first proposed assertion in Problem 720 is false: the normalized path
size-Ramsey numbers do not tend to infinity. -/
theorem path_sizeRamsey_ratio_not_tendsto_atTop :
    ¬ Tendsto (fun n : ℕ ↦ (sizeRamsey (pathGraph (n + 1)) : ℝ) / n)
      atTop atTop :=
  not_tendsto_atTop_of_eventually_linear _ 6272 eventually_path_linear

/-- The second proposed path assertion is true. -/
theorem path_sizeRamsey_div_sq_tendsto_zero :
    Tendsto (fun n : ℕ ↦
      (sizeRamsey (pathGraph (n + 1)) : ℝ) / (n : ℝ) ^ 2)
      atTop (nhds 0) :=
  tendsto_zero_of_eventually_linear _ 6272 eventually_path_linear

/-- The cycle assertion is true; indeed the proof establishes a linear bound. -/
theorem cycle_sizeRamsey_div_sq_tendsto_zero :
    Tendsto (fun n : ℕ ↦ (sizeRamsey (cycleGraph n) : ℝ) / (n : ℝ) ^ 2)
      atTop (nhds 0) :=
  tendsto_zero_of_eventually_linear _ cycleRamseyEdgeConstant eventually_cycle_linear

end

end
end

/-! ### Upstream module `ErdosProblems/Erdos720.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
This is a Lean formalization of a solution to Erdős Problem 720.
https://www.erdosproblems.com/forum/thread/720

Informal authors:
- József Beck

Formal authors:
- Codex
- GPT-5.6 Sol

URLs:
- https://github.com/plby/lean-proofs/blob/main/ErdosProblems/Erdos720.md
-/

open _root_.Filter _root_.Topology
open scoped _root_.SimpleGraph

noncomputable section

section

open _root_.SimpleGraph

/-!
# Erdős Problem 720

This file exposes the completed formal resolution.  The imported development
defines the size-Ramsey number from first principles, proves explicit eventual
linear bounds for paths and cycles, and derives the three asymptotic answers:
the proposed divergence for paths is false, while both quadratic ratios tend
to zero.
-/

/-- Formal resolution of Erdős Problem 720, together with the stronger
eventual linear bounds supplied by the sparse no-hole constructions. -/
theorem erdos_720 :
    (¬ Tendsto (fun n : ℕ ↦
      (sizeRamsey (pathGraph (n + 1)) : ℝ) / n) atTop atTop) ∧
    Tendsto (fun n : ℕ ↦
      (sizeRamsey (pathGraph (n + 1)) : ℝ) / (n : ℝ) ^ 2)
      atTop (nhds 0) ∧
    Tendsto (fun n : ℕ ↦ (sizeRamsey (cycleGraph n) : ℝ) / (n : ℝ) ^ 2)
      atTop (nhds 0) ∧
    (∀ᶠ n : ℕ in atTop, sizeRamsey (pathGraph (n + 1)) ≤ 6272 * n) ∧
    (∀ᶠ n : ℕ in atTop,
      sizeRamsey (cycleGraph n) ≤ cycleRamseyEdgeConstant * n) := by
  exact ⟨path_sizeRamsey_ratio_not_tendsto_atTop,
    path_sizeRamsey_div_sq_tendsto_zero,
    cycle_sizeRamsey_div_sq_tendsto_zero,
    eventually_path_linear,
    eventually_cycle_linear⟩

end

end
end

#print axioms erdos_720
-- 'Erdos720.erdos_720' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos720
