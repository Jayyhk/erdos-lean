import Mathlib

namespace Erdos944

/-
# Erdős Problem 944

Let $k\geq 4$ and $r\geq 1$. Must there exist a graph $G$ with chromatic number $k$ such that every
vertex is critical, yet every critical set of edges has size $>r$?

The answer is **yes**. `erdos_944` proves it for all $k\geq 4$ and $r\geq 1$.

Formalised by Mira Leung in `miraleung/formal-conjectures-proofs` (`erdos-944/Solution.lean`); the 6
modules forming its import closure are flattened here in dependency order, with the `module` and
`public` keywords removed. No mathematical content is changed.

Declarations that `erdos_944` does not depend on have been removed.
-/
/-! ### Upstream module `Erdos944/Defs.lean` -/

section
variable {V : Type*} {G : SimpleGraph V}

open _root_.SimpleGraph in
/-- A set of edges is critical if deleting them reduces the chromatic number. -/
def _root_.SimpleGraph.IsCriticalEdges (G : SimpleGraph V) (edges : Set (Sym2 V)) : Prop :=
  (G.deleteEdges edges).chromaticNumber < G.chromaticNumber

open _root_.SimpleGraph in
/-- A set of vertices is critical if deleting them reduces the chromatic number. -/
def _root_.SimpleGraph.Subgraph.IsCriticalVerts (verts : Set V) (G' : G.Subgraph) : Prop :=
  (G'.deleteVerts verts).coe.chromaticNumber < G'.coe.chromaticNumber

open _root_.SimpleGraph in
/-- A vertex is critical if deleting it reduces the chromatic number. -/
def _root_.SimpleGraph.Subgraph.IsCriticalVertex (v : V) (G' : G.Subgraph) : Prop := G'.IsCriticalVerts {v}

open _root_.SimpleGraph in
/--
A graph `G` is `k`-critical (or vertex-critical) if its chromatic number is `k`,
and deleting any single vertex reduces the chromatic number.
-/
def _root_.SimpleGraph.IsCritical (G : SimpleGraph V) (k : ℕ) : Prop :=
  G.chromaticNumber = k ∧ ∀ v, (⊤ : G.Subgraph).IsCriticalVertex v

end

section

universe u
variable {V : Type u}

open _root_.SimpleGraph in
/--
The predicate that graph `G` with chromatic number `k` is such that every vertex is critical, yet
every critical set of edges has size `> r`.
-/
def _root_.SimpleGraph.IsErdos944 (G : SimpleGraph V) (k r : ℕ) : Prop :=
  G.IsCritical k ∧
    (∀ (edges : Set (Sym2 V)), G.IsCriticalEdges edges → r < edges.ncard)

end

/-! ### Upstream module `Erdos944/Ws42Common.lean` -/

section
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

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-!
# Shared bridge lemmas for Erdős Problem 944 (WS42)
-/

namespace WS42Common

open _root_.SimpleGraph

/-- Definitionally equal to `Erdos944.SimpleGraph.IsErdos944`. -/
def IsErdos944Prop {V : Type*} (G : SimpleGraph V) (k r : ℕ) : Prop :=
  G.IsCritical k ∧ ∀ (edges : Set (Sym2 V)), G.IsCriticalEdges edges → r < edges.ncard

/-- Graph isomorphisms preserve chromatic number. -/
lemma chromaticNumber_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.chromaticNumber = H.chromaticNumber := by
  have hcol : ∀ n : ℕ, G.Colorable n ↔ H.Colorable n := fun n =>
    ⟨fun ⟨c⟩ => ⟨c.comp e.symm.toHom⟩, fun ⟨c⟩ => ⟨c.comp e.toHom⟩⟩
  have hset : Set.ofPred G.Colorable = Set.ofPred H.Colorable := Set.ext hcol
  simp only [SimpleGraph.chromaticNumber, hset]

/-- Predicate stating that an unordered pair is monochromatic under `c`. -/
def IsMono {V α : Type*} (c : V → α) : Sym2 V → Prop :=
  Sym2.lift ⟨fun x y => c x = c y, fun _ _ => propext eq_comm⟩

instance instDecidableIsMono {V α : Type*} [DecidableEq α] (c : V → α) (e : Sym2 V) :
    Decidable (IsMono c e) :=
  Quot.recOnSubsingleton e fun p => inferInstanceAs (Decidable (c p.1 = c p.2))

/-- The finite set of monochromatic edges of `G` under `c`. -/
def badEdges {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → α) : Finset (Sym2 V) :=
  Finset.univ.filter fun e => e ∈ G.edgeSet ∧ IsMono c e

lemma mem_badEdges_mk {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → α) {x y : V} :
    s(x, y) ∈ badEdges G c ↔ G.Adj x y ∧ c x = c y := by
  rw [badEdges, Finset.mem_filter]
  simp [IsMono]

/-- Main reduction from punctured `(k-1)`-colorings and monochromatic edge lower bounds
to `IsErdos944Prop G k r`. -/
theorem isErdos944Prop_of_punctured_and_badEdges
    {V : Type 0} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k r : ℕ) (hk : 1 ≤ k) (_hr : 1 ≤ r)
    (hpunct : ∀ v : V, ∃ c : V → Fin (k - 1),
      ∀ x y : V, x ≠ v → y ≠ v → G.Adj x y → c x ≠ c y)
    (hbad : ∀ c : V → Fin (k - 1), r < (badEdges G c).card) :
    IsErdos944Prop G k r := by
  have hnot_del : ∀ edges : Set (Sym2 V), edges.ncard ≤ r →
      ¬ (G.deleteEdges edges).Colorable (k - 1) := by
    intro edges hed ⟨col⟩
    have hsub : (badEdges G col : Set (Sym2 V)) ⊆ edges := by
      intro e he
      rw [Finset.mem_coe, badEdges, Finset.mem_filter] at he
      rcases he with ⟨_, hadj, hmono⟩
      induction e using Sym2.ind with
      | _ x y =>
        by_contra hne
        have hadj' : (G.deleteEdges edges).Adj x y := by
          rw [SimpleGraph.deleteEdges_adj]
          exact ⟨hadj, hne⟩
        exact col.valid hadj' hmono
    have hle : (badEdges G col).card ≤ edges.ncard := by
      have hfin : edges.Finite := Set.toFinite edges
      simpa [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub hfin
    have hlt := hbad col
    omega
  have hnot_km1 : ¬ G.Colorable (k - 1) := by
    have h0 := hnot_del ∅ (by simp)
    simpa [SimpleGraph.deleteEdges_empty] using h0
  have hneV : Nonempty V := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact hnot_km1 ⟨Coloring.mk (fun v => False.elim (IsEmpty.false v))
      (fun {v} => False.elim (IsEmpty.false v))⟩
  have hcol_k : G.Colorable k := by
    obtain ⟨v0⟩ := hneV
    obtain ⟨c, hc⟩ := hpunct v0
    refine ⟨Coloring.mk (fun u => if h : u = v0 then ⟨k - 1, by omega⟩
      else ⟨(c u).1, by omega⟩) ?_⟩
    intro x y hxy
    by_cases hx : x = v0
    · subst hx
      have hy : y ≠ x := hxy.ne.symm
      simp only [↓reduceDIte, hy]
      intro heq
      have hval := congrArg Fin.val heq
      dsimp at hval
      omega
    · by_cases hy : y = v0
      · subst hy
        simp only [hx, ↓reduceDIte]
        intro heq
        have hval := congrArg Fin.val heq
        dsimp at hval
        omega
      · simp only [hx, hy, ↓reduceDIte]
        intro heq
        exact hc x y hx hy hxy (Fin.ext (by simpa using congrArg Fin.val heq))
  have hchi : G.chromaticNumber = k := by
    apply le_antisymm
    · exact G.chromaticNumber_le_iff_colorable.mpr hcol_k
    · have hlt : ∀ m : ℕ, m < G.chromaticNumber ↔ ¬ G.Colorable m := fun m => by
        rw [← G.chromaticNumber_le_iff_colorable, not_le]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simpa [ENat.add_one_le_iff] using (hlt m).mpr hnot_km1
  refine ⟨⟨hchi, ?_⟩, ?_⟩
  · intro v
    change ((⊤ : G.Subgraph).deleteVerts {v}).coe.chromaticNumber <
      (⊤ : G.Subgraph).coe.chromaticNumber
    have htop : (⊤ : G.Subgraph).coe.chromaticNumber = k :=
      (chromaticNumber_eq_of_iso (SimpleGraph.Subgraph.topIso (G := G))).trans hchi
    rw [htop]
    obtain ⟨c, hc⟩ := hpunct v
    have hcolv : ((⊤ : G.Subgraph).deleteVerts {v}).coe.Colorable (k - 1) := by
      refine ⟨Coloring.mk (fun u => c u.1) ?_⟩
      intro x y hxy
      have hx : x.1 ≠ v := by
        intro hxv
        have hmem := x.2
        simp [SimpleGraph.Subgraph.deleteVerts, hxv] at hmem
      have hy : y.1 ≠ v := by
        intro hyv
        have hmem := y.2
        simp [SimpleGraph.Subgraph.deleteVerts, hyv] at hmem
      exact hc x.1 y.1 hx hy hxy.2.2
    have hle : ((⊤ : G.Subgraph).deleteVerts {v}).coe.chromaticNumber ≤ (k - 1 : ℕ) :=
      SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcolv
    exact lt_of_le_of_lt hle (by exact_mod_cast (show k - 1 < k by omega))
  · intro edges hcrit
    by_contra hle
    push Not at hle
    have hlt : (G.deleteEdges edges).chromaticNumber < k := hchi ▸ hcrit
    have hle' : (G.deleteEdges edges).chromaticNumber ≤ (k - 1 : ℕ) := by
      cases hval : (G.deleteEdges edges).chromaticNumber with
      | top => rw [hval] at hlt; simp at hlt
      | coe m =>
        rw [hval] at hlt
        have hm : m < k := by exact_mod_cast hlt
        exact_mod_cast (show m ≤ k - 1 by omega)
    exact hnot_del edges hle (SimpleGraph.chromaticNumber_le_iff_colorable.mp hle')

/-- Transport `IsErdos944Prop` from `Type 0` to any universe `Type u` via `ULift`. -/
theorem isErdos944Prop_ulift.{u} {V : Type 0} {G : SimpleGraph V} {k r : ℕ}
    (h : IsErdos944Prop G k r) :
    ∃ (W : Type u) (H : SimpleGraph W), IsErdos944Prop H k r := by
  let H : SimpleGraph (ULift.{u} V) := G.comap ULift.down
  let e : H ≃g G :=
    { toEquiv := Equiv.ulift
      map_rel_iff' := Iff.rfl }
  refine ⟨ULift.{u} V, H, ?_, ?_⟩
  · refine ⟨(chromaticNumber_eq_of_iso e).trans h.1.1, ?_⟩
    intro v
    change ((⊤ : H.Subgraph).deleteVerts {v}).coe.chromaticNumber <
      (⊤ : H.Subgraph).coe.chromaticNumber
    have htopH : (⊤ : H.Subgraph).coe.chromaticNumber =
        (⊤ : G.Subgraph).coe.chromaticNumber := by
      rw [chromaticNumber_eq_of_iso (SimpleGraph.Subgraph.topIso (G := H)),
          chromaticNumber_eq_of_iso (SimpleGraph.Subgraph.topIso (G := G)),
          chromaticNumber_eq_of_iso e]
    have hdel : ((⊤ : H.Subgraph).deleteVerts {v}).coe ≃g
        ((⊤ : G.Subgraph).deleteVerts {v.down}).coe :=
      { toFun := fun x => ⟨x.1.down, by
          have hx := x.2
          simp only [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top,
            Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and] at hx ⊢
          intro hEq; exact hx (ULift.ext hEq)⟩
        invFun := fun y => ⟨ULift.up y.1, by
          have hy := y.2
          simp only [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top,
            Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and] at hy ⊢
          intro hEq; exact hy (congrArg ULift.down hEq)⟩
        left_inv := fun ⟨⟨_⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl
        map_rel_iff' := by
          intro x y
          simp [SimpleGraph.Subgraph.deleteVerts, H] }
    rw [htopH, chromaticNumber_eq_of_iso hdel]
    exact h.1.2 v.down
  · intro edges hcrit
    let f : Sym2 (ULift.{u} V) → Sym2 V := Sym2.map ULift.down
    have hf_inj : Function.Injective f := Sym2.map.injective ULift.down_injective
    let edges' : Set (Sym2 V) := f '' edges
    have hdel_iso : H.deleteEdges edges ≃g G.deleteEdges edges' :=
      { toEquiv := Equiv.ulift
        map_rel_iff' := by
          intro x y
          simp only [SimpleGraph.deleteEdges_adj, H, SimpleGraph.comap_adj, Equiv.ulift_apply]
          constructor
          · rintro ⟨hadj, hnot⟩
            refine ⟨hadj, ?_⟩
            intro hmem
            exact hnot ⟨s(x, y), hmem, rfl⟩
          · rintro ⟨hadj, hnot⟩
            refine ⟨hadj, ?_⟩
            intro hmem
            apply hnot
            rcases hmem with ⟨e0, he0, heq⟩
            have h1 : f s(x, y) = s(x.down, y.down) := rfl
            have : e0 = s(x, y) := hf_inj (heq.trans h1.symm)
            exact this ▸ he0 }
    have hcrit' : G.IsCriticalEdges edges' := by
      unfold SimpleGraph.IsCriticalEdges at hcrit ⊢
      rw [← chromaticNumber_eq_of_iso hdel_iso, ← chromaticNumber_eq_of_iso e]
      exact hcrit
    have hlt := h.2 edges' hcrit'
    have hcard : edges'.ncard = edges.ncard := Set.ncard_image_of_injective edges hf_inj
    exact hcard ▸ hlt

/-- The character deficit `D_K(s) = max(0, n - 3 * min([Ks]_n, n - [Ks]_n))`. -/
def deficit (n : ℕ) (K : ℤ) (s : ZMod n) : ℕ :=
  let x : ℕ := ((K * (s.val : ℤ)) % (n : ℤ)).toNat
  n - 3 * min x (n - x)

/-- Arithmetic data satisfying the four conditions of Theorem 2.1 for `k = 4`. -/
structure CyclicData (r : ℕ) where
  t : ℕ
  ht : r ≤ t
  n : ℕ
  hn_pos : 0 < n
  hn_mod3 : n % 3 = 1
  hq_dvd : (3 * t + 1) ∣ n
  hq_lt : 3 * t + 1 < n
  a : Fin (3 * t + 1) → (ZMod n)ˣ
  a_distinct : ∀ i j : Fin (3 * t + 1), i ≠ j →
    (a i : ZMod n) ≠ (a j : ZMod n) ∧ (a i : ZMod n) ≠ -(a j : ZMod n)
  S : Finset (ZMod n)
  S_symm : ∀ s ∈ S, -s ∈ S
  S_no_zero : (0 : ZMod n) ∉ S
  S_no_inv : ∀ s ∈ S, s + s ≠ 0
  S_has_a : ∀ i : Fin (3 * t + 1), (a i : ZMod n) ∈ S
  cond_i : ∀ i : Fin (3 * t + 1), ∀ s ∈ S,
    let u := ((((a i)⁻¹ : (ZMod n)ˣ) : ZMod n) * s).val
    u = 1 ∨ u = n - 1 ∨ (0 < u ∧ u < n ∧ u % 3 = 2)
  cond_ii : ∀ i j : Fin (3 * t + 1), i ≠ j →
    ∀ ℓ : ℕ, 4 ≤ ℓ → ℓ ≤ 3 * t + 1 → ℓ % 3 = 1 →
      (((ℓ : ZMod n) * (a i : ZMod n) * (((a j)⁻¹ : (ZMod n)ˣ) : ZMod n)).val) % 3 = 2
  cond_iii : ∀ s ∈ S, 0 < s.val → 2 * s.val < n →
    ∃ w : Fin r → Fin 3 → ZMod n,
      (∀ m k, w m k ∈ S) ∧
      (∀ m, w m 0 + w m 1 + w m 2 = s) ∧
      (∀ m k, w m k ≠ s ∧ w m k ≠ -s) ∧
      (∀ m1 m2, m1 ≠ m2 → ∀ k1 k2, w m1 k1 ≠ w m2 k2 ∧ w m1 k1 ≠ -(w m2 k2))
  cond_iv : ∀ K : ℤ,
    (∑ s ∈ S.filter (fun s => 0 < s.val ∧ 2 * s.val < n), deficit n K s) ≤ r →
      ∃ i : Fin (3 * t + 1), 0 < deficit n K (a i : ZMod n)

end WS42Common

end

/-! ### Upstream module `Erdos944/Ws42K4Graph.lean` -/

section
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

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-! # WS42 Part A: k = 4 Cyclic Graph Construction Criterion -/

namespace WS42K4Graph

open _root_.SimpleGraph WS42Common

/-! ## Section 1: Cyclic Graph Definition -/

/-- A forward chord edge of type `i` inside a `q`-step gap starting at `x`. -/
def isChord {r : ℕ} (D : CyclicData r) (u v : ZMod D.n) : Prop :=
  ∃ (i : Fin (3 * D.t + 1)) (x : ZMod D.n) (j ℓ : Fin (3 * D.t + 2)),
    x.val % (3 * D.t + 1) = i.val ∧
    4 ≤ ℓ.val ∧ ℓ.val % 3 = 1 ∧ j.val + ℓ.val ≤ 3 * D.t + 1 ∧
    u = x + (j.val : ZMod D.n) * (D.a i : ZMod D.n) ∧
    v = x + ((j.val + ℓ.val : ℕ) : ZMod D.n) * (D.a i : ZMod D.n)

instance instDecidableIsChord {r : ℕ} (D : CyclicData r) (u v : ZMod D.n) :
    Decidable (isChord D u v) := by
  haveI : NeZero D.n := ⟨Nat.ne_of_gt D.hn_pos⟩
  unfold isChord
  infer_instance

/-- Adjacency relation for the cyclic `(4, r)`-graph built from `D`. -/
def cyclicAdj {r : ℕ} (D : CyclicData r) (u v : ZMod D.n) : Prop :=
  (v - u) ∈ D.S ∨ isChord D u v ∨ isChord D v u

instance instDecidableCyclicAdj {r : ℕ} (D : CyclicData r) :
    DecidableRel (cyclicAdj D) := fun u v => by
  unfold cyclicAdj
  infer_instance

lemma isChord_ne {r : ℕ} (D : CyclicData r) {u v : ZMod D.n}
    (h : isChord D u v) : u ≠ v := by
  have : NeZero D.n := ⟨Nat.ne_of_gt D.hn_pos⟩
  rcases h with ⟨i, x, j, ℓ, _, hℓ4, _, _, hu, hv⟩
  intro heq
  have hdiff : v - u = (ℓ.val : ZMod D.n) * (D.a i : ZMod D.n) := by
    rw [hu, hv, Nat.cast_add]; ring
  rw [heq, sub_self] at hdiff
  have hmul : (ℓ.val : ZMod D.n) = 0 := by
    have h0 := congrArg (· * (((D.a i)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n)) hdiff.symm
    rw [mul_assoc, Units.mul_inv, mul_one, zero_mul] at h0
    exact h0
  have hval : (ℓ.val : ZMod D.n).val = 0 := by rw [hmul]; simp
  have hlt : ℓ.val < D.n := lt_of_le_of_lt (by omega : ℓ.val ≤ 3 * D.t + 1) D.hq_lt
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at hval
  omega

/-- The simple graph `G` on `ZMod D.n` defined by `D`. -/
def cyclicGraph {r : ℕ} (D : CyclicData r) : SimpleGraph (ZMod D.n) where
  Adj := cyclicAdj D
  symm := ⟨fun u v h => by
    rcases h with hS | hC | hC
    · left
      have heq : u - v = -(v - u) := by ring
      rw [heq]
      exact D.S_symm _ hS
    · exact Or.inr (Or.inr hC)
    · exact Or.inr (Or.inl hC)⟩
  loopless := ⟨fun u h => by
    rcases h with hS | hC | hC
    · rw [sub_self] at hS
      exact D.S_no_zero hS
    · exact isChord_ne D hC rfl
    · exact isChord_ne D hC rfl⟩

instance instDecidableRelCyclicGraph {r : ℕ} (D : CyclicData r) :
    DecidableRel (cyclicGraph D).Adj :=
  instDecidableCyclicAdj D

/-! ## Section 2: Punctured 3-Colorings -/

/-- Punctured 3-coloring associated to deleting vertex `v`. -/
def puncturedColor {r : ℕ} (D : CyclicData r) (v : ZMod D.n) (u : ZMod D.n) : Fin 3 :=
  let i : Fin (3 * D.t + 1) := ⟨v.val % (3 * D.t + 1), Nat.mod_lt _ (by omega)⟩
  ⟨((((D.a i)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) * (u - v)).val % 3, Nat.mod_lt _ (by omega)⟩

private lemma mod_eq_sub_of_ge {a b : ℕ} (hge : b ≤ a) (hlt : a < b + b) :
    a % b = a - b := by
  have heq : a = (a - b) + b := by omega
  conv_lhs => rw [heq]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma mod3_ne_of_add_mod_n {n y d : ℕ} (hn3 : n % 3 = 1)
    (hy : y < n) (hd : d < n) (hd3 : d % 3 = 2) :
    y % 3 ≠ ((y + d) % n) % 3 := by
  by_cases hlt : y + d < n
  · rw [Nat.mod_eq_of_lt hlt]
    omega
  · have hmod : (y + d) % n = y + d - n := mod_eq_sub_of_ge (by omega) (by omega)
    rw [hmod]
    omega

private lemma val_castHom_eq_mod {n q : ℕ} [NeZero n] [NeZero q] (hdvd : q ∣ n) (z : ZMod n) :
    (ZMod.castHom hdvd (ZMod q) z).val = z.val % q := by
  have h1 : ZMod.castHom hdvd (ZMod q) z = (z.val : ZMod q) := by
    calc
      ZMod.castHom hdvd (ZMod q) z = ZMod.castHom hdvd (ZMod q) (z.val : ZMod n) := by
        rw [ZMod.natCast_zmod_val]
      _ = (z.val : ZMod q) := by simp
  rw [h1, ZMod.val_natCast]

private lemma puncturedColor_chord {r : ℕ} (D : CyclicData r) (v u w : ZMod D.n)
    (_hu : u ≠ v) (hw : w ≠ v) (hC : isChord D u w) :
    puncturedColor D v u ≠ puncturedColor D v w := by
  have : NeZero D.n := ⟨Nat.ne_of_gt D.hn_pos⟩
  let q : ℕ := 3 * D.t + 1
  have : NeZero q := ⟨by omega⟩
  let iv : Fin q := ⟨v.val % q, Nat.mod_lt _ (by omega)⟩
  rcases hC with ⟨i, x, j, ℓ, hxmod, hℓ4, hℓ3, hjℓ, hu_eq, hw_eq⟩
  intro hcol
  have hval_eq :
      ((((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) * (u - v)).val % 3 =
      ((((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) * (w - v)).val % 3 := by
    simpa [puncturedColor, iv, q] using congrArg Fin.val hcol
  by_cases hi : i = iv
  · subst hi
    let φ : ZMod D.n →+* ZMod q := ZMod.castHom D.hq_dvd (ZMod q)
    have hφx : φ x = φ v := by
      apply ZMod.val_injective q
      rw [val_castHom_eq_mod D.hq_dvd x, val_castHom_eq_mod D.hq_dvd v]
      exact hxmod
    have hφxv : φ (x - v) = 0 := by rw [map_sub, hφx, sub_self]
    set yx : ℕ := ((((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) * (x - v)).val with hyx_def
    have hyx_mod : yx % q = 0 := by
      rw [hyx_def, ← val_castHom_eq_mod D.hq_dvd]
      change (φ ((((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) * (x - v))).val = 0
      rw [map_mul, hφxv, mul_zero, ZMod.val_zero]
    have hyx_lt : yx < D.n := ZMod.val_lt _
    have hyx_dvd : q ∣ yx := Nat.dvd_of_mod_eq_zero hyx_mod
    have hyx_add_le : yx + q ≤ D.n := by
      rcases hyx_dvd with ⟨a, ha⟩
      rcases D.hq_dvd with ⟨b, hb⟩
      have hb' : D.n = q * b := hb
      have hab : a < b := by nlinarith
      have hmul : q * (a + 1) ≤ q * b := Nat.mul_le_mul_left q hab
      linarith
    have hinv_l : (((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) * (D.a iv : ZMod D.n) = 1 :=
      Units.inv_mul (D.a iv)
    have hu_norm : (((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) * (u - v) =
        ((yx + j.val : ℕ) : ZMod D.n) := by
      rw [hu_eq, Nat.cast_add, hyx_def, ZMod.natCast_zmod_val]
      calc
        (((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) *
            (x + (j.val : ZMod D.n) * (D.a iv : ZMod D.n) - v)
            = (((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) * (x - v) +
              (j.val : ZMod D.n) *
              ((((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) * (D.a iv : ZMod D.n)) := by ring
        _ = (((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) * (x - v) + (j.val : ZMod D.n) := by
              rw [hinv_l, mul_one]
    have hw_norm : (((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) * (w - v) =
        ((yx + j.val + ℓ.val : ℕ) : ZMod D.n) := by
      rw [hw_eq, hyx_def]
      push_cast
      rw [ZMod.natCast_zmod_val]
      calc
        (((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) *
            (x + ((j.val : ZMod D.n) + (ℓ.val : ZMod D.n)) * (D.a iv : ZMod D.n) - v)
            = (((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) * (x - v) +
              ((j.val : ZMod D.n) + (ℓ.val : ZMod D.n)) *
              ((((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) * (D.a iv : ZMod D.n)) := by ring
        _ = (((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) * (x - v) +
              (j.val : ZMod D.n) + (ℓ.val : ZMod D.n) := by
              rw [hinv_l, mul_one]; ring
    have hlt_u : yx + j.val < D.n := by omega
    have hlt_w : yx + j.val + ℓ.val < D.n := by
      by_contra hge
      have heq_n : yx + j.val + ℓ.val = D.n := by omega
      have hw0 : (((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) * (w - v) = 0 := by
        rw [hw_norm, heq_n, ZMod.natCast_self]
      have hwv0 : w - v = 0 := by
        have h1 := congrArg ((D.a iv : ZMod D.n) * ·) hw0
        simpa [← mul_assoc, Units.mul_inv] using h1
      exact hw (sub_eq_zero.mp hwv0)
    rw [hu_norm, hw_norm, ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt hlt_u, Nat.mod_eq_of_lt hlt_w] at hval_eq
    omega
  · set yu : ZMod D.n := (((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) * (u - v)
    set d : ZMod D.n := (ℓ.val : ZMod D.n) * (D.a i : ZMod D.n) *
      (((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n)
    have hw_eq' : (((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) * (w - v) = yu + d := by
      simp only [yu, d, hu_eq, hw_eq, Nat.cast_add]
      ring
    have hd3 : d.val % 3 = 2 :=
      D.cond_ii i iv hi ℓ.val hℓ4 (by omega) hℓ3
    have hneq := mod3_ne_of_add_mod_n D.hn_mod3 (ZMod.val_lt yu) (ZMod.val_lt d) hd3
    rw [hw_eq', ZMod.val_add] at hval_eq
    exact hneq hval_eq

/-- Every punctured graph `G - v` is properly 3-colored by `puncturedColor D v`. -/
lemma puncturedColor_valid {r : ℕ} (D : CyclicData r) (v : ZMod D.n) :
    ∀ u w : ZMod D.n, u ≠ v → w ≠ v → (cyclicGraph D).Adj u w →
      puncturedColor D v u ≠ puncturedColor D v w := by
  have : NeZero D.n := ⟨Nat.ne_of_gt D.hn_pos⟩
  intro u w hu hw hadj
  rcases hadj with hS | hC | hC
  · let q : ℕ := 3 * D.t + 1
    let iv : Fin q := ⟨v.val % q, Nat.mod_lt _ (by omega)⟩
    set yu : ZMod D.n := (((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) * (u - v)
    set yw : ZMod D.n := (((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) * (w - v)
    set d : ZMod D.n := (((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) * (w - u)
    have hyw : yw = yu + d := by simp only [yu, yw, d]; ring
    have hyu_ne0 : yu ≠ 0 := by
      intro h0
      have h1 := congrArg ((D.a iv : ZMod D.n) * ·) h0
      have huv0 : u - v = 0 := by simpa [yu, ← mul_assoc, Units.mul_inv] using h1
      exact hu (sub_eq_zero.mp huv0)
    have hyw_ne0 : yw ≠ 0 := by
      intro h0
      have h1 := congrArg ((D.a iv : ZMod D.n) * ·) h0
      have hwv0 : w - v = 0 := by simpa [yw, ← mul_assoc, Units.mul_inv] using h1
      exact hw (sub_eq_zero.mp hwv0)
    have hyu_pos : 0 < yu.val := Nat.pos_of_ne_zero (fun h => hyu_ne0 ((ZMod.val_eq_zero yu).mp h))
    have hyw_pos : 0 < yw.val := Nat.pos_of_ne_zero (fun h => hyw_ne0 ((ZMod.val_eq_zero yw).mp h))
    have hyu_lt : yu.val < D.n := ZMod.val_lt yu
    have hci := D.cond_i iv (w - u) hS
    intro hcol
    have hval_eq : yu.val % 3 = yw.val % 3 := by
      simpa [puncturedColor, iv, q, yu, yw] using congrArg Fin.val hcol
    rw [hyw, ZMod.val_add] at hval_eq hyw_pos
    rcases hci with hd1 | hdn1 | ⟨_, hdlt, hd3⟩
    · change d.val = 1 at hd1
      rw [hd1] at hval_eq hyw_pos
      by_cases hlt : yu.val + 1 < D.n
      · rw [Nat.mod_eq_of_lt hlt] at hval_eq; omega
      · have heq : yu.val + 1 = D.n := by omega
        rw [heq, Nat.mod_self] at hyw_pos; omega
    · change d.val = D.n - 1 at hdn1
      rw [hdn1] at hval_eq hyw_pos
      by_cases h1 : yu.val = 1
      · have heq : yu.val + (D.n - 1) = D.n := by omega
        rw [heq, Nat.mod_self] at hyw_pos; omega
      · have hmod : (yu.val + (D.n - 1)) % D.n = yu.val - 1 := by
          rw [mod_eq_sub_of_ge (by omega) (by omega)]
          omega
        rw [hmod] at hval_eq; omega
    · exact mod3_ne_of_add_mod_n D.hn_mod3 hyu_lt hdlt hd3 hval_eq
  · exact puncturedColor_chord D v u w hu hw hC
  · exact (puncturedColor_chord D v w u hw hu hC).symm

/-! ## Section 3: Pure-ℤ Height Character and Deficit Bound -/

/-- Canonical half-set `J = {s ∈ S : 0 < s < n / 2}` of direction pairs. -/
def Jset {r : ℕ} (D : CyclicData r) : Finset (ZMod D.n) :=
  D.S.filter (fun s => 0 < s.val ∧ 2 * s.val < D.n)

/-- Canonical representative in `Jset D` for any `s ∈ D.S`. -/
def jRep {r : ℕ} (D : CyclicData r) (s : ZMod D.n) : ZMod D.n :=
  if 2 * s.val < D.n then s else -s

private lemma jRep_mem_Jset {r : ℕ} (D : CyclicData r) {s : ZMod D.n} (hs : s ∈ D.S) :
    jRep D s ∈ Jset D := by
  have : NeZero D.n := ⟨Nat.ne_of_gt D.hn_pos⟩
  have hs0 : s ≠ 0 := fun h => D.S_no_zero (h ▸ hs)
  have : NeZero s := ⟨hs0⟩
  have hs_pos : 0 < s.val := Nat.pos_of_ne_zero (fun h => hs0 ((ZMod.val_eq_zero s).mp h))
  have hs_lt : s.val < D.n := ZMod.val_lt s
  have h2ne : 2 * s.val ≠ D.n := by
    intro h2
    have hadd : (s + s).val = 0 := by
      rw [ZMod.val_add, show s.val + s.val = D.n by omega, Nat.mod_self]
    exact D.S_no_inv s hs ((ZMod.val_eq_zero (s + s)).mp hadd)
  unfold jRep Jset
  rw [Finset.mem_filter]
  split_ifs with hlt
  · exact ⟨hs, hs_pos, hlt⟩
  · have hneg_val : (-s).val = D.n - s.val := ZMod.val_neg_of_ne_zero s
    refine ⟨D.S_symm s hs, ?_, ?_⟩ <;> omega

private lemma jRep_eq_iff {r : ℕ} (D : CyclicData r) {s1 s2 : ZMod D.n} :
    jRep D s1 = jRep D s2 → s1 = s2 ∨ s1 = -s2 := by
  unfold jRep
  split_ifs with h1 h2 h2 <;> intro h
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inr (by rw [← neg_neg s1, h])
  · exact Or.inl (neg_inj.mp h)

/-- Vertices `v` whose `s`-edge `(v, v + s)` is monochromatic under `c`. -/
def badDirSet {n : ℕ} [NeZero n] (c : ZMod n → Fin 3) (s : ZMod n) : Finset (ZMod n) :=
  Finset.univ.filter (fun v => c v = c (v + s))

/-- Number of bad edges in direction `s`. -/
def badDirCount {n : ℕ} [NeZero n] (c : ZMod n → Fin 3) (s : ZMod n) : ℕ :=
  (badDirSet c s).card

private lemma badDirCount_neg {n : ℕ} [NeZero n] (c : ZMod n → Fin 3) (s : ZMod n) :
    badDirCount c (-s) = badDirCount c s := by
  unfold badDirCount badDirSet
  refine Finset.card_bij (fun v _ => v + (-s)) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    simpa [add_assoc, neg_add_cancel] using hv.symm
  · intro v1 _ v2 _ h
    exact add_right_cancel h
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨w + s, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [add_assoc, add_neg_cancel] using hw.symm

private lemma badDirCount_jRep {r : ℕ} (D : CyclicData r) [NeZero D.n]
    (c : ZMod D.n → Fin 3) (s : ZMod D.n) :
    badDirCount c (jRep D s) = badDirCount c s := by
  unfold jRep
  split_ifs
  · rfl
  · exact badDirCount_neg c s

private lemma sum_badDirCount_Jset_le {r : ℕ} (D : CyclicData r) [NeZero D.n]
    (c : ZMod D.n → Fin 3) :
    ∑ s ∈ Jset D, badDirCount c s ≤ (badEdges (cyclicGraph D) c).card := by
  let dirEdges : ZMod D.n → Finset (Sym2 (ZMod D.n)) :=
    fun s => (badDirSet c s).image (fun v => s(v, v + s))
  have hcard : ∀ s ∈ Jset D, (dirEdges s).card = badDirCount c s := by
    intro s hs
    have hsS : s ∈ D.S := (Finset.mem_filter.mp hs).1
    refine Finset.card_image_of_injOn ?_
    intro v1 _ v2 _ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · exfalso
      have hss : s + s = 0 := by
        have : v2 + (s + s) = v2 + 0 := by
          calc
            v2 + (s + s) = (v2 + s) + s := (add_assoc _ _ _).symm
            _ = v1 + s := by rw [← h1]
            _ = v2 := h2
            _ = v2 + 0 := (add_zero _).symm
        exact add_left_cancel this
      exact D.S_no_inv s hsS hss
  have hdisj : (Jset D : Set (ZMod D.n)).PairwiseDisjoint dirEdges := by
    intro s1 hs1 s2 hs2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨v1, _, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨v2, _, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1
      exact hne (add_left_cancel h2).symm
    · have hs12 : s1 = -s2 := by
        have hsum0 : v2 + (s2 + s1) = v2 + 0 := by
          rw [← add_assoc, h2, ← h1, add_zero]
        exact eq_neg_of_add_eq_zero_right (add_left_cancel hsum0)
      rcases Finset.mem_filter.mp hs1 with ⟨_, _, hlt1⟩
      rcases Finset.mem_filter.mp hs2 with ⟨_, hpos2, hlt2⟩
      have hs2_ne0 : s2 ≠ 0 := fun h => by subst h; simp at hpos2
      have : NeZero s2 := ⟨hs2_ne0⟩
      have hneg_val : (-s2).val = D.n - s2.val := ZMod.val_neg_of_ne_zero s2
      rw [hs12, hneg_val] at hlt1
      omega
  have hsub : (Jset D).biUnion dirEdges ⊆ badEdges (cyclicGraph D) c := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨s, hs, hmem⟩
    have hsS : s ∈ D.S := (Finset.mem_filter.mp hs).1
    rcases Finset.mem_image.mp hmem with ⟨v, hv, rfl⟩
    rw [mem_badEdges_mk]
    refine ⟨Or.inl (by simpa using hsS), (Finset.mem_filter.mp hv).2⟩
  calc
    ∑ s ∈ Jset D, badDirCount c s = ∑ s ∈ Jset D, (dirEdges s).card := by
      refine Finset.sum_congr rfl fun s hs => (hcard s hs).symm
    _ = ((Jset D).biUnion dirEdges).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (badEdges (cyclicGraph D) c).card := Finset.card_le_card hsub

private lemma exists_proper_unit {r : ℕ} (D : CyclicData r) [NeZero D.n] (c : ZMod D.n → Fin 3)
    (hbad : (badEdges (cyclicGraph D) c).card ≤ r) :
    ∃ i0 : Fin (3 * D.t + 1), ∀ v : ZMod D.n, c v ≠ c (v + (D.a i0 : ZMod D.n)) := by
  by_contra hnone
  push Not at hnone
  let f : Fin (3 * D.t + 1) → ZMod D.n := fun i => jRep D (D.a i : ZMod D.n)
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    rcases jRep_eq_iff D hij with h1 | h2
    · exact (D.a_distinct i j hne).1 h1
    · exact (D.a_distinct i j hne).2 h2
  have hf_sub : Finset.univ.image f ⊆ Jset D := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
    exact jRep_mem_Jset D (D.S_has_a i)
  have hge1 : ∀ i : Fin (3 * D.t + 1), 1 ≤ badDirCount c (f i) := by
    intro i
    rw [badDirCount_jRep]
    rcases hnone i with ⟨v, hv⟩
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
  have hsum : 3 * D.t + 1 ≤ ∑ s ∈ Jset D, badDirCount c s := by
    calc
      3 * D.t + 1 = ∑ _i : Fin (3 * D.t + 1), (1 : ℕ) := by simp
      _ ≤ ∑ i : Fin (3 * D.t + 1), badDirCount c (f i) :=
        Finset.sum_le_sum fun i _ => hge1 i
      _ = ∑ s ∈ Finset.univ.image f, badDirCount c s :=
        (Finset.sum_image (fun i _ j _ h => hf_inj h)).symm
      _ ≤ ∑ s ∈ Jset D, badDirCount c s :=
        Finset.sum_le_sum_of_subset hf_sub
  have hle := (sum_badDirCount_Jset_le D c).trans hbad
  have ht := D.ht
  omega

/-- Signed step increment `σ(x, y) ∈ {-1, 1}` for distinct colors `x, y ∈ Fin 3`. -/
def σ (x y : Fin 3) : ℤ :=
  if (y.val + 3 - x.val) % 3 = 1 then 1 else -1

private lemma σ_eq_one_or_neg_one (x y : Fin 3) : σ x y = 1 ∨ σ x y = -1 := by
  decide +revert

private lemma σ_mod3 {x y : Fin 3} (h : x ≠ y) :
    (σ x y + (x.val : ℤ) - (y.val : ℤ)) % 3 = 0 := by
  decide +revert

private lemma σ_square {c0 c1 c2 c3 : Fin 3}
    (h01 : c0 ≠ c1) (h12 : c1 ≠ c2) (h32 : c3 ≠ c2) (h03 : c0 ≠ c3) :
    σ c0 c1 + σ c1 c2 = σ c0 c3 + σ c3 c2 := by
  decide +revert

/-- Height along a proper unit `a0`. -/
def unitHeight {n : ℕ} (c : ZMod n → Fin 3) (a0 : ZMod n) (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range k, σ (c ((j : ZMod n) * a0)) (c (((j + 1 : ℕ) : ZMod n) * a0))

private lemma unitHeight_succ {n : ℕ} (c : ZMod n → Fin 3) (a0 : ZMod n) (k : ℕ) :
    unitHeight c a0 (k + 1) =
      unitHeight c a0 k + σ (c ((k : ZMod n) * a0)) (c (((k + 1 : ℕ) : ZMod n) * a0)) := by
  unfold unitHeight
  rw [Finset.sum_range_succ]

private lemma unitHeight_mod3 {n : ℕ} (c : ZMod n → Fin 3) (a0 : ZMod n)
    (hprop : ∀ v : ZMod n, c v ≠ c (v + a0)) (k : ℕ) :
    (unitHeight c a0 k + ((c 0).val : ℤ) - ((c ((k : ZMod n) * a0)).val : ℤ)) % 3 = 0 := by
  induction k with
  | zero => simp [unitHeight]
  | succ k ih =>
    rw [unitHeight_succ]
    have hne : c ((k : ZMod n) * a0) ≠ c (((k + 1 : ℕ) : ZMod n) * a0) := by
      have heq : (((k + 1 : ℕ) : ZMod n) * a0) = (k : ZMod n) * a0 + a0 := by
        rw [Nat.cast_add, Nat.cast_one]; ring
      rw [heq]
      exact hprop _
    have hs := σ_mod3 hne
    omega

private lemma unitHeight_mod2 {n : ℕ} (c : ZMod n → Fin 3) (a0 : ZMod n) (k : ℕ) :
    (unitHeight c a0 k - (k : ℤ)) % 2 = 0 := by
  induction k with
  | zero => simp [unitHeight]
  | succ k ih =>
    rw [unitHeight_succ]
    have h1 := σ_eq_one_or_neg_one (c ((k : ZMod n) * a0)) (c (((k + 1 : ℕ) : ZMod n) * a0))
    omega

private lemma sum_step_shift {n : ℕ} (c : ZMod n → Fin 3) (a0 : ZMod n) (m : ℕ) :
    ∑ k ∈ Finset.range n,
      σ (c (((k + m : ℕ) : ZMod n) * a0)) (c (((k + m + 1 : ℕ) : ZMod n) * a0)) =
    unitHeight c a0 n := by
  induction m with
  | zero => simp [unitHeight]
  | succ m ih =>
    rw [← ih]
    let g : ℕ → ℤ := fun j =>
      σ (c ((j : ZMod n) * a0)) (c (((j + 1 : ℕ) : ZMod n) * a0))
    have hper : ∀ j, g (j + n) = g j := by
      intro j
      dsimp only [g]
      have h1 : ((j + n : ℕ) : ZMod n) = (j : ZMod n) := by
        rw [Nat.cast_add, ZMod.natCast_self, add_zero]
      have h2 : ((j + n + 1 : ℕ) : ZMod n) = ((j + 1 : ℕ) : ZMod n) := by
        rw [show j + n + 1 = (j + 1) + n by omega, Nat.cast_add, ZMod.natCast_self, add_zero]
      rw [h1, h2]
    change ∑ k ∈ Finset.range n, g (k + (m + 1)) = ∑ k ∈ Finset.range n, g (k + m)
    have h1 : ∑ k ∈ Finset.range (n + 1), g (k + m) =
        (∑ k ∈ Finset.range n, g (k + m)) + g (n + m) := Finset.sum_range_succ _ n
    have h2 : ∑ k ∈ Finset.range (n + 1), g (k + m) =
        (∑ k ∈ Finset.range n, g (k + 1 + m)) + g (0 + m) := Finset.sum_range_succ' _ n
    have h3 : g (n + m) = g (0 + m) := by
      rw [Nat.add_comm n m, Nat.zero_add, hper m]
    have h4 : ∑ k ∈ Finset.range n, g (k + (m + 1)) =
        ∑ k ∈ Finset.range n, g (k + 1 + m) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show k + (m + 1) = k + 1 + m by omega]
    linarith

private lemma sum_unitHeight_diff {n : ℕ} (c : ZMod n → Fin 3) (a0 : ZMod n) (m : ℕ) :
    ∑ k ∈ Finset.range n, (unitHeight c a0 (k + m) - unitHeight c a0 k) =
      (m : ℤ) * unitHeight c a0 n := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : ∀ k, unitHeight c a0 (k + (m + 1)) - unitHeight c a0 k =
        (unitHeight c a0 (k + m) - unitHeight c a0 k) +
        σ (c (((k + m : ℕ) : ZMod n) * a0)) (c (((k + m + 1 : ℕ) : ZMod n) * a0)) := by
      intro k
      rw [show k + (m + 1) = (k + m) + 1 by omega, unitHeight_succ]
      ring
    simp_rw [hstep, Finset.sum_add_distrib, ih, sum_step_shift]
    push_cast
    ring

/-- The integer character `K` extracted from a proper unit `a0`. -/
def heightChar {n : ℕ} [NeZero n] (c : ZMod n → Fin 3) (a0 : (ZMod n)ˣ) : ℤ :=
  let K0 : ℤ := (unitHeight c (a0 : ZMod n) n - 3 * (n : ℤ)) / 6
  ((((K0 : ZMod n) * ((a0⁻¹ : (ZMod n)ˣ) : ZMod n)).val : ℕ) : ℤ)

/-- For any wholly proper direction `u`, the total step sum satisfies the `6n` congruence. -/
private lemma proper_dir_congr {n : ℕ} [NeZero n] (c : ZMod n → Fin 3)
    (a0 : (ZMod n)ˣ) (ha0 : ∀ v : ZMod n, c v ≠ c (v + (a0 : ZMod n)))
    (u : ZMod n) (hu : ∀ v : ZMod n, c v ≠ c (v + u)) :
    (6 * (n : ℤ)) ∣
      ((∑ v : ZMod n, σ (c v) (c (v + u))) -
        (3 * (n : ℤ) + 6 * heightChar c a0 * (u.val : ℤ))) := by
  set K0 : ℤ := (unitHeight c (a0 : ZMod n) n - 3 * (n : ℤ)) / 6
  have hh3 : unitHeight c (a0 : ZMod n) n % 3 = 0 := by
    have h := unitHeight_mod3 c (a0 : ZMod n) ha0 n
    simpa [ZMod.natCast_self] using h
  have hh2 : (unitHeight c (a0 : ZMod n) n - (n : ℤ)) % 2 = 0 :=
    unitHeight_mod2 c (a0 : ZMod n) n
  have hh_eq : unitHeight c (a0 : ZMod n) n = 3 * (n : ℤ) + 6 * K0 := by
    dsimp [K0]; omega
  set m : ℕ := ((((a0⁻¹ : (ZMod n)ˣ) : ZMod n) * u).val) with hm_def
  have hma0 : (m : ZMod n) * (a0 : ZMod n) = u := by
    rw [hm_def, ZMod.natCast_zmod_val]
    calc
      (((a0⁻¹ : (ZMod n)ˣ) : ZMod n) * u) * (a0 : ZMod n)
          = u * ((((a0⁻¹ : (ZMod n)ˣ) : ZMod n) * (a0 : ZMod n))) := by ring
      _ = u := by rw [Units.inv_mul, mul_one]
  let f : ℕ → ℤ := fun k =>
    (unitHeight c (a0 : ZMod n) (k + m) - unitHeight c (a0 : ZMod n) k) -
      σ (c ((k : ZMod n) * (a0 : ZMod n))) (c ((k : ZMod n) * (a0 : ZMod n) + u))
  have hf_const : ∀ k : ℕ, f k = f 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← ih]
      dsimp only [f]
      rw [show k + 1 + m = (k + m) + 1 by omega, unitHeight_succ, unitHeight_succ]
      set v0 : ZMod n := (k : ZMod n) * (a0 : ZMod n)
      set v1 : ZMod n := ((k + 1 : ℕ) : ZMod n) * (a0 : ZMod n)
      set v2 : ZMod n := ((k + m + 1 : ℕ) : ZMod n) * (a0 : ZMod n)
      set v3 : ZMod n := ((k + m : ℕ) : ZMod n) * (a0 : ZMod n)
      have hv1 : v1 = v0 + (a0 : ZMod n) := by
        simp only [v0, v1, Nat.cast_add, Nat.cast_one]; ring
      have hv3 : v3 = v0 + u := by
        simp only [v0, v3, Nat.cast_add, ← hma0]; ring
      have hv2_a : v2 = v1 + u := by
        simp only [v1, v2, Nat.cast_add, Nat.cast_one, ← hma0]; ring
      have hv2_b : v2 = v3 + (a0 : ZMod n) := by
        simp only [v2, v3, Nat.cast_add, Nat.cast_one]; ring
      have hsq := σ_square
        (hv1 ▸ ha0 v0)
        (hv2_a ▸ hu v1)
        (hv2_b ▸ ha0 v3)
        (hv3 ▸ hu v0)
      rw [← hv3, ← hv2_a]
      linarith
  set Du : ℤ := f 0
  have hDu_eq : Du = unitHeight c (a0 : ZMod n) m - σ (c 0) (c u) := by
    simp [Du, f, unitHeight]
  have hDu3 : Du % 3 = 0 := by
    rw [hDu_eq]
    have h1 := unitHeight_mod3 c (a0 : ZMod n) ha0 m
    rw [hma0] at h1
    have h2 := σ_mod3 (show c 0 ≠ c u by simpa using hu 0)
    omega
  have hDu2 : (Du - ((m : ℤ) - 1)) % 2 = 0 := by
    rw [hDu_eq]
    have h1 := unitHeight_mod2 c (a0 : ZMod n) m
    have h2 := σ_eq_one_or_neg_one (c 0) (c u)
    omega
  have h6dvd : (6 : ℤ) ∣ (3 * (m : ℤ) - Du - 3) := by
    omega
  have hsum_eq : ∑ v : ZMod n, σ (c v) (c (v + u)) =
      (m : ℤ) * unitHeight c (a0 : ZMod n) n - (n : ℤ) * Du := by
    have hbij : ∑ v : ZMod n, σ (c v) (c (v + u)) =
        ∑ k ∈ Finset.range n,
          σ (c ((k : ZMod n) * (a0 : ZMod n))) (c ((k : ZMod n) * (a0 : ZMod n) + u)) := by
      symm
      refine Finset.sum_bij (fun k _ => (k : ZMod n) * (a0 : ZMod n)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro k1 hk1 k2 hk2 heq
        have h1 : (k1 : ZMod n) = (k2 : ZMod n) := by
          have hmul := congrArg (· * (((a0⁻¹ : (ZMod n)ˣ) : ZMod n))) heq
          simpa [mul_assoc, Units.mul_inv] using hmul
        have hv1 := congrArg ZMod.val h1
        rw [ZMod.val_natCast, ZMod.val_natCast,
          Nat.mod_eq_of_lt (Finset.mem_range.mp hk1),
          Nat.mod_eq_of_lt (Finset.mem_range.mp hk2)] at hv1
        exact hv1
      · intro v _
        let k : ℕ := (v * (((a0⁻¹ : (ZMod n)ˣ) : ZMod n))).val
        refine ⟨k, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
        rw [ZMod.natCast_zmod_val, mul_assoc, Units.inv_mul, mul_one]
      · intro _ _; rfl
    rw [hbij]
    have hterm : ∀ k ∈ Finset.range n,
        σ (c ((k : ZMod n) * (a0 : ZMod n))) (c ((k : ZMod n) * (a0 : ZMod n) + u)) =
          (unitHeight c (a0 : ZMod n) (k + m) - unitHeight c (a0 : ZMod n) k) - Du := by
      intro k _
      have hfk : f k = Du := hf_const k
      dsimp only [f] at hfk
      linarith
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, sum_unitHeight_diff,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hKm : ((n : ℤ)) ∣ (heightChar c a0 * (u.val : ℤ) - (m : ℤ) * K0) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [heightChar, ZMod.natCast_zmod_val]
    have h1 : (K0 : ZMod n) * (((a0⁻¹ : (ZMod n)ˣ) : ZMod n)) * u =
        (m : ZMod n) * (K0 : ZMod n) := by
      rw [hm_def, ZMod.natCast_zmod_val]
      ring
    simpa [K0, sub_eq_zero] using h1
  rcases h6dvd with ⟨q1, hq1⟩
  rcases hKm with ⟨q2, hq2⟩
  refine ⟨q1 - q2, ?_⟩
  rw [hsum_eq, hh_eq]
  linear_combination (n : ℤ) * hq1 - 6 * hq2

/-- Total increment of a 3-step word `(u1, u2, u3)` starting at `v`. -/
def word3Inc {n : ℕ} (c : ZMod n → Fin 3) (u1 u2 u3 : ZMod n) (v : ZMod n) : ℤ :=
  σ (c v) (c (v + u1)) +
  σ (c (v + u1)) (c (v + u1 + u2)) +
  σ (c (v + u1 + u2)) (c (v + u1 + u2 + u3))

private lemma word3Inc_props {n : ℕ} (c : ZMod n → Fin 3) (u1 u2 u3 s : ZMod n)
    (hsum : u1 + u2 + u3 = s)
    (hu1 : ∀ v, c v ≠ c (v + u1))
    (hu2 : ∀ v, c v ≠ c (v + u2))
    (hu3 : ∀ v, c v ≠ c (v + u3)) (v : ZMod n) :
    (word3Inc c u1 u2 u3 v = 3 ∨ word3Inc c u1 u2 u3 v = 1 ∨
      word3Inc c u1 u2 u3 v = -1 ∨ word3Inc c u1 u2 u3 v = -3) ∧
    (word3Inc c u1 u2 u3 v + ((c v).val : ℤ) - ((c (v + s)).val : ℤ)) % 3 = 0 ∧
    (c v ≠ c (v + s) → |word3Inc c u1 u2 u3 v| ≤ 1) := by
  have h1 := σ_eq_one_or_neg_one (c v) (c (v + u1))
  have h2 := σ_eq_one_or_neg_one (c (v + u1)) (c (v + u1 + u2))
  have h3 := σ_eq_one_or_neg_one (c (v + u1 + u2)) (c (v + u1 + u2 + u3))
  have hm1 := σ_mod3 (hu1 v)
  have hm2 := σ_mod3 (hu2 (v + u1))
  have hm3 := σ_mod3 (hu3 (v + u1 + u2))
  have hv_end : v + u1 + u2 + u3 = v + s := by rw [← hsum]; ring
  rw [hv_end] at hm3
  have hvals : word3Inc c u1 u2 u3 v = 3 ∨ word3Inc c u1 u2 u3 v = 1 ∨
      word3Inc c u1 u2 u3 v = -1 ∨ word3Inc c u1 u2 u3 v = -3 := by
    unfold word3Inc
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> omega
  have hmod : (word3Inc c u1 u2 u3 v + ((c v).val : ℤ) - ((c (v + s)).val : ℤ)) % 3 = 0 := by
    unfold word3Inc
    rw [hv_end]
    omega
  refine ⟨hvals, hmod, ?_⟩
  intro hne
  have hne_val : (c v).val ≠ (c (v + s)).val := fun h => hne (Fin.ext h)
  have hlt1 : (c v).val < 3 := (c v).isLt
  have hlt2 : (c (v + s)).val < 3 := (c (v + s)).isLt
  rcases hvals with h | h | h | h
  · rw [h] at hmod; omega
  · rw [h]; norm_num
  · rw [h]; norm_num
  · rw [h] at hmod; omega

private lemma word3_sum_congr {n : ℕ} [NeZero n] (c : ZMod n → Fin 3)
    (a0 : (ZMod n)ˣ) (ha0 : ∀ v : ZMod n, c v ≠ c (v + (a0 : ZMod n)))
    (u1 u2 u3 s : ZMod n) (hsum : u1 + u2 + u3 = s)
    (hu1 : ∀ v, c v ≠ c (v + u1))
    (hu2 : ∀ v, c v ≠ c (v + u2))
    (hu3 : ∀ v, c v ≠ c (v + u3)) :
    (6 * (n : ℤ)) ∣
      ((∑ v : ZMod n, word3Inc c u1 u2 u3 v) -
        (3 * (n : ℤ) + 6 * heightChar c a0 * (s.val : ℤ))) := by
  have h1 := proper_dir_congr c a0 ha0 u1 hu1
  have h2 := proper_dir_congr c a0 ha0 u2 hu2
  have h3 := proper_dir_congr c a0 ha0 u3 hu3
  have hshift2 : ∑ v : ZMod n, σ (c (v + u1)) (c (v + u1 + u2)) =
      ∑ v : ZMod n, σ (c v) (c (v + u2)) :=
    Equiv.sum_comp (Equiv.addRight u1) (fun v => σ (c v) (c (v + u2)))
  have hshift3 : ∑ v : ZMod n, σ (c (v + u1 + u2)) (c (v + u1 + u2 + u3)) =
      ∑ v : ZMod n, σ (c v) (c (v + u3)) := by
    have heq : (fun v : ZMod n => σ (c (v + u1 + u2)) (c (v + u1 + u2 + u3))) =
        (fun v : ZMod n => σ (c (v + (u1 + u2))) (c (v + (u1 + u2) + u3))) := by
      funext v; simp [add_assoc]
    rw [heq]
    exact Equiv.sum_comp (Equiv.addRight (u1 + u2)) (fun v => σ (c v) (c (v + u3)))
  have htot : ∑ v : ZMod n, word3Inc c u1 u2 u3 v =
      (∑ v : ZMod n, σ (c v) (c (v + u1))) +
      (∑ v : ZMod n, σ (c v) (c (v + u2))) +
      (∑ v : ZMod n, σ (c v) (c (v + u3))) := by
    simp only [word3Inc, Finset.sum_add_distrib, hshift2, hshift3]
  have hs_dvd : (n : ℤ) ∣
      (((u1.val : ℤ) + (u2.val : ℤ) + (u3.val : ℤ)) - (s.val : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [ZMod.natCast_zmod_val, hsum, sub_self]
  rcases h1 with ⟨q1, hq1⟩
  rcases h2 with ⟨q2, hq2⟩
  rcases h3 with ⟨q3, hq3⟩
  rcases hs_dvd with ⟨q4, hq4⟩
  refine ⟨q1 + q2 + q3 + 1 + heightChar c a0 * q4, ?_⟩
  rw [htot]
  linear_combination hq1 + hq2 + hq3 + 6 * heightChar c a0 * hq4

private lemma exists_proper_word3_Jset {r : ℕ} (D : CyclicData r) [NeZero D.n]
    (c : ZMod D.n → Fin 3) (hbad : (badEdges (cyclicGraph D) c).card ≤ r)
    {s : ZMod D.n} (hs : s ∈ Jset D) :
    ∃ u1 u2 u3 : ZMod D.n, u1 + u2 + u3 = s ∧
      (∀ v, c v ≠ c (v + u1)) ∧ (∀ v, c v ≠ c (v + u2)) ∧
      (∀ v, c v ≠ c (v + u3)) := by
  by_cases hprop : ∀ v : ZMod D.n, c v ≠ c (v + s)
  · have hneg : ∀ v : ZMod D.n, c v ≠ c (v + (-s)) := by
      intro v heq
      exact hprop (v + (-s)) (by simpa [add_assoc] using heq.symm)
    exact ⟨s, s, -s, by ring, hprop, hprop, hneg⟩
  · push Not at hprop
    rcases Finset.mem_filter.mp hs with ⟨hsS, hs_pos, hs_half⟩
    rcases D.cond_iii s hsS hs_pos hs_half with ⟨w, hwS, hw_sum, hw_ne, hw_disj⟩
    by_contra hnone
    push Not at hnone
    have hbad_word : ∀ m : Fin r, ∃ k : Fin 3, 1 ≤ badDirCount c (w m k) := by
      intro m
      by_contra hall
      push Not at hall
      have h0 : ∀ k : Fin 3, ∀ v, c v ≠ c (v + w m k) := by
        intro k v hv
        have hpos : 1 ≤ badDirCount c (w m k) :=
          Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
        have := hall k
        omega
      rcases hnone (w m 0) (w m 1) (w m 2) (hw_sum m) (h0 0) (h0 1) with ⟨v, hv⟩
      exact h0 2 v hv
    choose km hkm using hbad_word
    let f : Fin r → ZMod D.n := fun m => jRep D (w m (km m))
    have hf_inj : Function.Injective f := by
      intro m1 m2 heq
      by_contra hne
      rcases jRep_eq_iff D heq with h1 | h2
      · exact (hw_disj m1 m2 hne (km m1) (km m2)).1 h1
      · exact (hw_disj m1 m2 hne (km m1) (km m2)).2 h2
    have hf_sub : Finset.univ.image f ⊆ Jset D := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
      exact jRep_mem_Jset D (hwS m (km m))
    have hs_notin : s ∉ Finset.univ.image f := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨m, _, heq⟩
      have hrep_s : jRep D s = s := by simp [jRep, hs_half]
      rw [← hrep_s] at heq
      rcases jRep_eq_iff D heq with h1 | h2
      · exact (hw_ne m (km m)).1 h1
      · exact (hw_ne m (km m)).2 h2
    have hsub_ins : insert s (Finset.univ.image f) ⊆ Jset D :=
      Finset.insert_subset_iff.mpr ⟨hs, hf_sub⟩
    have hs_ge1 : 1 ≤ badDirCount c s := by
      rcases hprop with ⟨v, hv⟩
      exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
    have hsum : r + 1 ≤ ∑ x ∈ Jset D, badDirCount c x := by
      calc
        r + 1 = 1 + ∑ _m : Fin r, (1 : ℕ) := by simp; omega
        _ ≤ badDirCount c s + ∑ m : Fin r, badDirCount c (f m) := by
          refine Nat.add_le_add hs_ge1 (Finset.sum_le_sum fun m _ => ?_)
          rw [badDirCount_jRep]
          exact hkm m
        _ = badDirCount c s + ∑ x ∈ Finset.univ.image f, badDirCount c x := by
          rw [Finset.sum_image (fun m1 _ m2 _ h => hf_inj h)]
        _ = ∑ x ∈ insert s (Finset.univ.image f), badDirCount c x :=
          (Finset.sum_insert hs_notin).symm
        _ ≤ ∑ x ∈ Jset D, badDirCount c x :=
          Finset.sum_le_sum_of_subset hsub_ins
    have hle := (sum_badDirCount_Jset_le D c).trans hbad
    omega

private lemma exists_proper_word3 {r : ℕ} (D : CyclicData r) [NeZero D.n]
    (c : ZMod D.n → Fin 3) (hbad : (badEdges (cyclicGraph D) c).card ≤ r)
    {s : ZMod D.n} (hs : s ∈ D.S) :
    ∃ u1 u2 u3 : ZMod D.n, u1 + u2 + u3 = s ∧
      (∀ v, c v ≠ c (v + u1)) ∧ (∀ v, c v ≠ c (v + u2)) ∧
      (∀ v, c v ≠ c (v + u3)) := by
  by_cases hJ : s ∈ Jset D
  · exact exists_proper_word3_Jset D c hbad hJ
  · have hnegJ : -s ∈ Jset D := by
      have hrep := jRep_mem_Jset D hs
      unfold jRep at hrep
      split_ifs at hrep with hlt
      · exfalso
        have hs0 : s ≠ 0 := fun h => D.S_no_zero (h ▸ hs)
        have hs_pos : 0 < s.val := Nat.pos_of_ne_zero (fun h => hs0 ((ZMod.val_eq_zero s).mp h))
        exact hJ (Finset.mem_filter.mpr ⟨hs, hs_pos, hlt⟩)
      · exact hrep
    rcases exists_proper_word3_Jset D c hbad hnegJ with ⟨u1, u2, u3, hsum, hu1, hu2, hu3⟩
    have hneg_prop : ∀ u : ZMod D.n,
        (∀ v, c v ≠ c (v + u)) → (∀ v, c v ≠ c (v + (-u))) := by
      intro u hu v heq
      exact hu (v + (-u)) (by simpa [add_assoc] using heq.symm)
    exact ⟨-u1, -u2, -u3, by rw [show -u1 + -u2 + -u3 = -(u1 + u2 + u3) by ring, hsum, neg_neg],
      hneg_prop u1 hu1, hneg_prop u2 hu2, hneg_prop u3 hu3⟩

private lemma abs_ge_of_congr_6n {n : ℕ} (hn : 0 < n) (K : ℤ) (s : ZMod n) (S : ℤ)
    (hdvd : (6 * (n : ℤ)) ∣ (S - (3 * (n : ℤ) + 6 * K * (s.val : ℤ)))) :
    let x : ℕ := ((K * (s.val : ℤ)) % (n : ℤ)).toNat
    3 * (n : ℤ) - 6 * ((min x (n - x) : ℕ) : ℤ) ≤ |S| := by
  intro x
  have hn_pos : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr hn
  have hmod_nonneg : 0 ≤ (K * (s.val : ℤ)) % (n : ℤ) := Int.emod_nonneg _ (ne_of_gt hn_pos)
  have hmod_lt : (K * (s.val : ℤ)) % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos _ hn_pos
  have hx_cast : (x : ℤ) = (K * (s.val : ℤ)) % (n : ℤ) := Int.toNat_of_nonneg hmod_nonneg
  have hx_lt : x < n := by omega
  have hdiv_mod : K * (s.val : ℤ) =
      (n : ℤ) * ((K * (s.val : ℤ)) / (n : ℤ)) + (x : ℤ) := by
    rw [hx_cast]
    have h := Int.emod_add_mul_ediv (K * (s.val : ℤ)) (n : ℤ)
    linarith
  rcases hdvd with ⟨q0, hq0⟩
  set q : ℤ := q0 + (K * (s.val : ℤ)) / (n : ℤ)
  have hS : S = 3 * (n : ℤ) + 6 * (x : ℤ) + 6 * (n : ℤ) * q := by
    linear_combination hq0 + 6 * hdiv_mod
  by_cases hq_ge : 0 ≤ q
  · have h1 : 3 * (n : ℤ) ≤ S := by nlinarith
    have h2 : S ≤ |S| := le_abs_self S
    have h3 : (0 : ℤ) ≤ ((min x (n - x) : ℕ) : ℤ) := Nat.cast_nonneg _
    omega
  · by_cases hq_eq : q = -1
    · rw [hq_eq] at hS
      by_cases hhalf : 2 * x ≤ n
      · have hmin : min x (n - x) = x := min_eq_left (by omega)
        rw [hmin]
        have hneg : -S ≤ |S| := neg_le_abs S
        omega
      · have hmin : min x (n - x) = n - x := min_eq_right (by omega)
        rw [hmin]
        have hpos : S ≤ |S| := le_abs_self S
        omega
    · have hq_le : q ≤ -2 := by omega
      have h1 : S ≤ -(3 * (n : ℤ)) := by nlinarith
      have h2 : -S ≤ |S| := neg_le_abs S
      have h3 : (0 : ℤ) ≤ ((min x (n - x) : ℕ) : ℤ) := Nat.cast_nonneg _
      omega

private lemma abs_word3_sum_le {n : ℕ} [NeZero n] (c : ZMod n → Fin 3)
    (u1 u2 u3 s : ZMod n) (hsum : u1 + u2 + u3 = s)
    (hu1 : ∀ v, c v ≠ c (v + u1))
    (hu2 : ∀ v, c v ≠ c (v + u2))
    (hu3 : ∀ v, c v ≠ c (v + u3)) :
    |∑ v : ZMod n, word3Inc c u1 u2 u3 v| ≤ (n : ℤ) + 2 * (badDirCount c s : ℤ) := by
  have hpt : ∀ v : ZMod n,
      |word3Inc c u1 u2 u3 v| ≤ if c v = c (v + s) then (3 : ℤ) else 1 := by
    intro v
    rcases word3Inc_props c u1 u2 u3 s hsum hu1 hu2 hu3 v with ⟨hvals, _, hne⟩
    split_ifs with heq
    · rcases hvals with h | h | h | h <;> simp [h]
    · exact hne heq
  calc
    |∑ v : ZMod n, word3Inc c u1 u2 u3 v|
        ≤ ∑ v : ZMod n, |word3Inc c u1 u2 u3 v| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v : ZMod n, (if c v = c (v + s) then (3 : ℤ) else 1) :=
        Finset.sum_le_sum fun v _ => hpt v
    _ = ∑ v : ZMod n, ((1 : ℤ) + if c v = c (v + s) then (2 : ℤ) else 0) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs <;> ring
    _ = (n : ℤ) + 2 * (badDirCount c s : ℤ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
          nsmul_eq_mul, mul_one, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul]
        unfold badDirCount badDirSet
        ring

private lemma deficit_le_badDirCount {r : ℕ} (D : CyclicData r) [NeZero D.n]
    (c : ZMod D.n → Fin 3) (hbad : (badEdges (cyclicGraph D) c).card ≤ r)
    (a0 : (ZMod D.n)ˣ) (ha0 : ∀ v : ZMod D.n, c v ≠ c (v + (a0 : ZMod D.n)))
    {s : ZMod D.n} (hs : s ∈ D.S) :
    deficit D.n (heightChar c a0) s ≤ badDirCount c s := by
  rcases exists_proper_word3 D c hbad hs with ⟨u1, u2, u3, hsum, hu1, hu2, hu3⟩
  have hcongr := word3_sum_congr c a0 ha0 u1 u2 u3 s hsum hu1 hu2 hu3
  have hlo := abs_ge_of_congr_6n D.hn_pos (heightChar c a0) s _ hcongr
  have hhi := abs_word3_sum_le c u1 u2 u3 s hsum hu1 hu2 hu3
  unfold deficit
  dsimp only at hlo ⊢
  set x : ℕ := ((heightChar c a0 * (s.val : ℤ)) % (D.n : ℤ)).toNat
  by_cases hle : 3 * min x (D.n - x) ≤ D.n
  · omega
  · have : D.n - 3 * min x (D.n - x) = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hle)
    omega

/-! ## Section 4: Andrásfai Winding Bound (Lemma 2.3) -/

/-- Adjacency of the Andrásfai-like graph `B_t` on `Fin (3 * t + 2)`. -/
def btAdj (t : ℕ) (i j : Fin (3 * t + 2)) : Prop :=
  (i.val < j.val ∧ (j.val - i.val) % 3 = 1) ∨
  (j.val < i.val ∧ (i.val - j.val) % 3 = 1)

instance instDecidableBtAdj (t : ℕ) : DecidableRel (btAdj t) := fun i j => by
  unfold btAdj
  infer_instance

/-- The graph `B_t` on `Fin (3 * t + 2)`. -/
def btGraph (t : ℕ) : SimpleGraph (Fin (3 * t + 2)) where
  Adj := btAdj t
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega⟩

instance instDecidableRelBtGraph (t : ℕ) : DecidableRel (btGraph t).Adj :=
  instDecidableBtAdj t

/-- Cyclic successor on `Fin (3 * t + 2)`. -/
def cycNext (t : ℕ) (k : Fin (3 * t + 2)) : Fin (3 * t + 2) :=
  ⟨(k.val + 1) % (3 * t + 2), Nat.mod_lt _ (by omega)⟩

/-- Cyclic shift by `d` on `Fin (3 * t + 2)`. -/
def cycShift (t : ℕ) (d : ℕ) (k : Fin (3 * t + 2)) : Fin (3 * t + 2) :=
  ⟨(k.val + d) % (3 * t + 2), Nat.mod_lt _ (by omega)⟩

private lemma mod_add_mod_eq (a b c N : ℕ) :
    ((a + b) % N + c) % N = (a + (b + c)) % N := by
  rw [Nat.mod_add_mod, Nat.add_assoc]

private lemma cycShift_add (t a b : ℕ) (k : Fin (3 * t + 2)) :
    cycShift t a (cycShift t b k) = cycShift t (b + a) k := by
  ext
  exact mod_add_mod_eq k.val b a (3 * t + 2)

private lemma cycShift_succ (t d : ℕ) (k : Fin (3 * t + 2)) :
    cycNext t (cycShift t d k) = cycShift t (d + 1) k :=
  cycShift_add t 1 d k

private lemma cycNext_adj (t : ℕ) (k : Fin (3 * t + 2)) :
    (btGraph t).Adj k (cycNext t k) := by
  change btAdj t k (cycNext t k)
  simp only [btAdj, cycNext]
  by_cases h : k.val + 1 < 3 * t + 2
  · left
    rw [Nat.mod_eq_of_lt h]
    omega
  · right
    have hk : k.val = 3 * t + 1 := by omega
    rw [show k.val + 1 = 3 * t + 2 by omega, Nat.mod_self]
    omega

private lemma btAdj_cycShift (t d : ℕ) (i j : Fin (3 * t + 2)) :
    (btGraph t).Adj (cycShift t d i) (cycShift t d j) ↔ (btGraph t).Adj i j := by
  let N := 3 * t + 2
  have h1 : ∀ a b : Fin N, ∀ s : ℕ,
      (btGraph t).Adj a b → (btGraph t).Adj (cycShift t s a) (cycShift t s b) := by
    intro a b s hab
    let r := s % N
    have hshift : ∀ x : Fin N, (cycShift t s x).val = (x.val + r) % N := by
      intro x
      simp only [cycShift, r, N, Nat.add_mod, Nat.mod_mod]
    have hstep : ∀ x y : Fin N, x.val < y.val → (y.val - x.val) % 3 = 1 →
        btAdj t (cycShift t s x) (cycShift t s y) := by
      intro x y hlt hmod
      unfold btAdj
      rw [hshift x, hshift y]
      have hr : r < N := Nat.mod_lt _ (by omega)
      by_cases h1 : x.val + r < N
      · by_cases h2 : y.val + r < N
        · left
          rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
          omega
        · right
          rw [Nat.mod_eq_of_lt h1, mod_eq_sub_of_ge (by omega) (by omega)]
          omega
      · left
        rw [mod_eq_sub_of_ge (by omega) (by omega), mod_eq_sub_of_ge (by omega) (by omega)]
        omega
    rcases hab with ⟨hlt, hmod⟩ | ⟨hlt, hmod⟩
    · exact hstep a b hlt hmod
    · exact (hstep b a hlt hmod).symm
  have hinv : ∀ x : Fin N, cycShift t (N - d % N) (cycShift t d x) = x := by
    intro x
    ext
    simp only [cycShift, N]
    have hd : d % N ≤ N := le_of_lt (Nat.mod_lt _ (by omega))
    have hmod : (x.val + d) % N + (N - d % N) ≡ x.val [MOD N] := by
      calc
        (x.val + d) % N + (N - d % N) ≡ (x.val + d) + (N - d % N) [MOD N] :=
          Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
        _ ≡ (x.val + d % N) + (N - d % N) [MOD N] :=
          Nat.ModEq.add_right _ (Nat.ModEq.add_left _ (Nat.mod_modEq _ _).symm)
        _ = x.val + N := by omega
        _ ≡ x.val [MOD N] := by simp [Nat.ModEq]
    rw [hmod, Nat.mod_eq_of_lt x.isLt]
  constructor
  · intro h
    have hback := h1 _ _ (N - d % N) h
    rwa [hinv i, hinv j] at hback
  · exact h1 i j d

private lemma cycShift_bijective (t d : ℕ) : Function.Bijective (cycShift t d) := by
  let N := 3 * t + 2
  have hinv : ∀ x : Fin N, cycShift t (N - d % N) (cycShift t d x) = x := by
    intro x
    ext
    simp only [cycShift, N]
    have hd : d % N ≤ N := le_of_lt (Nat.mod_lt _ (by omega))
    have hmod : (x.val + d) % N + (N - d % N) ≡ x.val [MOD N] := by
      calc
        (x.val + d) % N + (N - d % N) ≡ (x.val + d) + (N - d % N) [MOD N] :=
          Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
        _ ≡ (x.val + d % N) + (N - d % N) [MOD N] :=
          Nat.ModEq.add_right _ (Nat.ModEq.add_left _ (Nat.mod_modEq _ _).symm)
        _ = x.val + N := by omega
        _ ≡ x.val [MOD N] := by simp [Nat.ModEq]
    rw [hmod, Nat.mod_eq_of_lt x.isLt]
  refine ⟨Function.LeftInverse.injective hinv, ?_⟩
  exact (Finite.injective_iff_bijective.mp (Function.LeftInverse.injective hinv)).2

/-- Maximal valid step increment from color `x` to color `y`. -/
def maxInc (x y : Fin 3) : ℤ :=
  if x = y then 3 else if (y.val + 3 - x.val) % 3 = 1 then 1 else -1

private lemma maxInc_ge_neg_one (x y : Fin 3) : -1 ≤ maxInc x y := by
  decide +revert

private lemma maxInc_pair_ne {x y : Fin 3} (h : x ≠ y) :
    maxInc x y + maxInc y x = 0 := by
  decide +revert

private lemma maxInc_le_one_of_ne {x y : Fin 3} (h : x ≠ y) :
    maxInc x y ≤ 1 := by
  decide +revert

private lemma maxInc_mod3 (x y : Fin 3) :
    (maxInc x y + (x.val : ℤ) - (y.val : ℤ)) % 3 = 0 := by
  decide +revert

private lemma maxInc_window {c0 c1 c2 c3 c4 : Fin 3}
    (h01 : c0 = c1) (h12 : c1 ≠ c2) (h23 : c2 ≠ c3) (h34 : c3 ≠ c4) :
    maxInc c0 c1 + maxInc c1 c2 + maxInc c2 c3 + maxInc c3 c4 ≤ maxInc c0 c4 + 3 := by
  decide +revert

/-- Cyclic sum of maximal increments around `Fin (3 * t + 2)`. -/
def cycleSum (t : ℕ) (col : Fin (3 * t + 2) → Fin 3) : ℤ :=
  ∑ j : Fin (3 * t + 2), maxInc (col j) (col (cycNext t j))

private lemma cycleSum_cycShift (t d : ℕ) (col : Fin (3 * t + 2) → Fin 3) :
    cycleSum t (col ∘ cycShift t d) = cycleSum t col := by
  unfold cycleSum
  have h1 : ∀ j : Fin (3 * t + 2),
      maxInc (col (cycShift t d j)) (col (cycShift t d (cycNext t j))) =
      maxInc (col (cycShift t d j)) (col (cycNext t (cycShift t d j))) := by
    intro j
    congr 2
    change cycShift t d (cycShift t 1 j) = cycShift t 1 (cycShift t d j)
    rw [cycShift_add, cycShift_add, Nat.add_comm 1 d]
  simp only [Function.comp_apply, h1]
  exact Fintype.sum_bijective (cycShift t d) (cycShift_bijective t d) _ _ (fun _ => rfl)

private lemma badEdges_card_cycShift (t d : ℕ) (col : Fin (3 * t + 2) → Fin 3) :
    (badEdges (btGraph t) (col ∘ cycShift t d)).card = (badEdges (btGraph t) col).card := by
  refine Finset.card_bij (fun e _ => Sym2.map (cycShift t d) e) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | _ i j =>
      rw [mem_badEdges_mk] at he
      change s(cycShift t d i, cycShift t d j) ∈ badEdges (btGraph t) col
      rw [mem_badEdges_mk, btAdj_cycShift]
      exact he
  · intro e1 _ e2 _ h
    exact Sym2.map.injective (cycShift_bijective t d).1 h
  · intro e he
    let f := Equiv.ofBijective (cycShift t d) (cycShift_bijective t d)
    have hf : ∀ x, cycShift t d (f.symm x) = x := fun x => f.apply_symm_apply x
    refine ⟨Sym2.map f.symm e, ?_, ?_⟩
    · induction e using Sym2.ind with
      | _ i j =>
        rw [mem_badEdges_mk] at he
        change s(f.symm i, f.symm j) ∈ badEdges (btGraph t) (col ∘ cycShift t d)
        rw [mem_badEdges_mk, ← btAdj_cycShift t d]
        simpa [Function.comp_apply, hf] using he
    · induction e using Sym2.ind with
      | _ i j =>
        change s(cycShift t d (f.symm i), cycShift t d (f.symm j)) = s(i, j)
        rw [hf, hf]

/-- Deletion embedding `B_t ↪ B_{t+1}` omitting vertices `1, 2, 3`. -/
def btEmb (t : ℕ) (k : Fin (3 * t + 2)) : Fin (3 * (t + 1) + 2) :=
  if k.val = 0 then ⟨0, by omega⟩ else ⟨k.val + 3, by omega⟩

private lemma btEmb_injective (t : ℕ) : Function.Injective (btEmb t) := by
  intro a b h
  unfold btEmb at h
  split_ifs at h with ha hb hb
  · exact Fin.ext (by omega)
  · have := congrArg Fin.val h; dsimp at this; omega
  · have := congrArg Fin.val h; dsimp at this; omega
  · have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)

private lemma btEmb_adj (t : ℕ) {a b : Fin (3 * t + 2)}
    (hab : (btGraph t).Adj a b) : (btGraph (t + 1)).Adj (btEmb t a) (btEmb t b) := by
  change btAdj (t + 1) (btEmb t a) (btEmb t b)
  unfold btAdj btEmb
  rcases hab with ⟨hlt, hmod⟩ | ⟨hlt, hmod⟩
  · split_ifs with ha hb hb
    · omega
    · left; dsimp; omega
    · omega
    · left; dsimp; omega
  · split_ifs with ha hb hb
    · omega
    · omega
    · right; dsimp; omega
    · right; dsimp; omega

private lemma btEmb_ne_one (t : ℕ) (k : Fin (3 * t + 2)) :
    btEmb t k ≠ ⟨1, by omega⟩ := by
  unfold btEmb
  split_ifs
  · intro h; have hv : (0 : ℕ) = 1 := congrArg Fin.val h; omega
  · intro h; have hv : k.val + 3 = 1 := congrArg Fin.val h; omega

private lemma cycleSum_mod3 (t : ℕ) (col : Fin (3 * t + 2) → Fin 3) :
    cycleSum t col % 3 = 0 := by
  unfold cycleSum
  have hzero : (∑ j : Fin (3 * t + 2),
      (((col j).val : ℤ) - ((col (cycNext t j)).val : ℤ))) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hbij : ∑ j : Fin (3 * t + 2), ((col (cycNext t j)).val : ℤ) =
        ∑ j : Fin (3 * t + 2), ((col j).val : ℤ) := by
      have hnext_eq : cycNext t = cycShift t 1 := by funext x; rfl
      rw [hnext_eq]
      exact Fintype.sum_bijective (cycShift t 1) (cycShift_bijective t 1) _ _ (fun _ => rfl)
    linarith
  have hdvd : (3 : ℤ) ∣ ∑ j : Fin (3 * t + 2),
      (maxInc (col j) (col (cycNext t j)) +
        (((col j).val : ℤ) - ((col (cycNext t j)).val : ℤ))) := by
    refine Finset.dvd_sum fun j _ => ?_
    have h := maxInc_mod3 (col j) (col (cycNext t j))
    omega
  rw [Finset.sum_add_distrib, hzero, add_zero] at hdvd
  omega

/-- Key induction in Lemma 2.3: at most `t` bad `B_t` edges imply `cycleSum t col ≤ 3 * t`. -/
private lemma cycleSum_le (t : ℕ) :
    ∀ col : Fin (3 * t + 2) → Fin 3,
      (badEdges (btGraph t) col).card ≤ t → cycleSum t col ≤ 3 * (t : ℤ) := by
  induction t with
  | zero =>
    intro col hbad
    have hne : col ⟨0, by omega⟩ ≠ col ⟨1, by omega⟩ := by
      intro heq
      have hmem : s(⟨0, by omega⟩, ⟨1, by omega⟩) ∈ badEdges (btGraph 0) col := by
        rw [mem_badEdges_mk]
        exact ⟨Or.inl ⟨by change (0 : ℕ) < 1; omega,
          by change (1 - 0) % 3 = 1; omega⟩, heq⟩
      have hpos := Finset.card_pos.mpr ⟨_, hmem⟩
      omega
    have hsum : cycleSum 0 col =
        maxInc (col ⟨0, by omega⟩) (col ⟨1, by omega⟩) +
        maxInc (col ⟨1, by omega⟩) (col ⟨0, by omega⟩) := by
      simp [cycleSum, Fin.sum_univ_two, cycNext]
    rw [hsum, maxInc_pair_ne hne]
    omega
  | succ t ih =>
    intro col hbad
    let N := 3 * (t + 1) + 2
    let B : Finset (Fin N) := Finset.univ.filter (fun k => col k = col (cycNext (t + 1) k))
    by_cases hB : B = ∅
    · have hall : ∀ j : Fin N, col j ≠ col (cycNext (t + 1) j) := by
        intro j heq
        have hmem : j ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩
        rw [hB] at hmem
        exact Finset.notMem_empty j hmem
      have hle : cycleSum (t + 1) col ≤ (N : ℤ) := by
        calc
          cycleSum (t + 1) col ≤ ∑ _j : Fin N, (1 : ℤ) :=
            Finset.sum_le_sum fun j _ => maxInc_le_one_of_ne (hall j)
          _ = (N : ℤ) := by simp
      have hmod := cycleSum_mod3 (t + 1) col
      omega
    · have hB_ne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB
      have hB_le : B.card ≤ t + 1 := by
        let f : Fin N → Sym2 (Fin N) := fun k => s(k, cycNext (t + 1) k)
        have hf_inj : Function.Injective f := by
          intro k1 k2 heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact h1
          · exfalso
            have hv1 := congrArg Fin.val h1
            have hv2 := congrArg Fin.val h2
            simp only [cycNext] at hv1 hv2
            have hstep : ∀ x : Fin N, (x.val + 1) % N =
                if x.val + 1 < N then x.val + 1 else 0 := by
              intro x
              split_ifs with hlt
              · exact Nat.mod_eq_of_lt hlt
              · rw [show x.val + 1 = N by omega, Nat.mod_self]
            have s1 := hstep k1
            have s2 := hstep k2
            rw [s1] at hv2
            rw [s2] at hv1
            split_ifs at hv1 hv2 <;> omega
        have hsub : B.image f ⊆ badEdges (btGraph (t + 1)) col := by
          intro e he
          rcases Finset.mem_image.mp he with ⟨k, hk, rfl⟩
          rw [mem_badEdges_mk]
          exact ⟨cycNext_adj (t + 1) k, (Finset.mem_filter.mp hk).2⟩
        calc
          B.card = (B.image f).card := (Finset.card_image_of_injective B hf_inj).symm
          _ ≤ (badEdges (btGraph (t + 1)) col).card := Finset.card_le_card hsub
          _ ≤ t + 1 := hbad
      -- Pigeonhole: find a bad cycle edge followed by 3 proper cycle edges.
      have hwin : ∃ k ∈ B,
          cycShift (t + 1) 1 k ∉ B ∧
          cycShift (t + 1) 2 k ∉ B ∧
          cycShift (t + 1) 3 k ∉ B := by
        by_contra hnone
        push Not at hnone
        have hcov : (Finset.univ : Finset (Fin N)) ⊆
            B.biUnion (fun k => {k, cycShift (t + 1) 1 k, cycShift (t + 1) 2 k}) := by
          intro x _
          rcases hB_ne with ⟨b0, hb0⟩
          have hex : ∃ d : ℕ, ∃ k ∈ B, cycShift (t + 1) d k = x := by
            refine ⟨(x.val + N - b0.val) % N, b0, hb0, ?_⟩
            ext
            simp only [cycShift, N]
            have h1 : b0.val + (x.val + N - b0.val) % N ≡ x.val [MOD N] := by
              calc
                b0.val + (x.val + N - b0.val) % N
                    ≡ b0.val + (x.val + N - b0.val) [MOD N] :=
                      Nat.ModEq.add_left _ (Nat.mod_modEq _ _)
                _ = x.val + N := by omega
                _ ≡ x.val [MOD N] := by simp [Nat.ModEq]
            rw [h1, Nat.mod_eq_of_lt x.isLt]
          classical
          set d0 := Nat.find hex with hd0_def
          rcases Nat.find_spec hex with ⟨k, hkB, hkx⟩
          rw [← hd0_def] at hkx
          have hd0_le : d0 ≤ 2 := by
            by_contra hgt
            have hnext : cycShift (t + 1) 1 k ∈ B ∨ cycShift (t + 1) 2 k ∈ B ∨
                cycShift (t + 1) 3 k ∈ B := by
              by_cases h1 : cycShift (t + 1) 1 k ∈ B
              · exact Or.inl h1
              · by_cases h2 : cycShift (t + 1) 2 k ∈ B
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr (hnone k hkB h1 h2))
            rcases hnext with h1 | h2 | h3
            · exact Nat.find_min hex (show d0 - 1 < Nat.find hex by omega)
                ⟨cycShift (t + 1) 1 k, h1, by
                  rw [cycShift_add, show 1 + (d0 - 1) = d0 by omega]; exact hkx⟩
            · exact Nat.find_min hex (show d0 - 2 < Nat.find hex by omega)
                ⟨cycShift (t + 1) 2 k, h2, by
                  rw [cycShift_add, show 2 + (d0 - 2) = d0 by omega]; exact hkx⟩
            · exact Nat.find_min hex (show d0 - 3 < Nat.find hex by omega)
                ⟨cycShift (t + 1) 3 k, h3, by
                  rw [cycShift_add, show 3 + (d0 - 3) = d0 by omega]; exact hkx⟩
          refine Finset.mem_biUnion.mpr ⟨k, hkB, ?_⟩
          have hd0_cases : d0 = 0 ∨ d0 = 1 ∨ d0 = 2 := by omega
          rcases hd0_cases with h0 | h1 | h2
          · rw [h0] at hkx
            have hkx0 : k = x := by
              rw [← hkx]
              ext
              dsimp [cycShift]
              exact (Nat.mod_eq_of_lt k.isLt).symm
            simp [hkx0]
          · rw [h1] at hkx; simp [hkx]
          · rw [h2] at hkx; simp [hkx]
        have hcard_le : N ≤ 3 * B.card := by
          calc
            N = (Finset.univ : Finset (Fin N)).card := by simp
            _ ≤ (B.biUnion (fun k => {k, cycShift (t + 1) 1 k, cycShift (t + 1) 2 k})).card :=
              Finset.card_le_card hcov
            _ ≤ ∑ k ∈ B,
                  ({k, cycShift (t + 1) 1 k, cycShift (t + 1) 2 k} : Finset (Fin N)).card :=
              Finset.card_biUnion_le
            _ ≤ ∑ _k ∈ B, 3 := Finset.sum_le_sum fun _ _ => by
              calc
                ({_, _, _} : Finset (Fin N)).card ≤ ({_, _} : Finset (Fin N)).card + 1 :=
                  Finset.card_insert_le _ _
                _ ≤ ({_} : Finset (Fin N)).card + 1 + 1 :=
                  Nat.add_le_add_right (Finset.card_insert_le _ _) 1
                _ = 3 := by simp
            _ = 3 * B.card := by simp [Nat.mul_comm]
        omega
      rcases hwin with ⟨k0, hk0B, hk1, hk2, hk3⟩
      -- Rotate so `k0` sits at `0`.
      let col' : Fin N → Fin 3 := col ∘ cycShift (t + 1) k0.val
      have hbad' : (badEdges (btGraph (t + 1)) col').card ≤ t + 1 := by
        rwa [badEdges_card_cycShift]
      have hsum' : cycleSum (t + 1) col' = cycleSum (t + 1) col :=
        cycleSum_cycShift (t + 1) k0.val col
      have hshift0 : ∀ a : ℕ, (ha : a < N) →
          cycShift (t + 1) k0.val ⟨a, ha⟩ = cycShift (t + 1) a k0 := by
        intro a ha
        ext
        simp only [cycShift, N]
        congr 1; omega
      have h01 : col' ⟨0, by omega⟩ = col' ⟨1, by omega⟩ := by
        have h := (Finset.mem_filter.mp hk0B).2
        simp only [col', Function.comp_apply, hshift0 0 (by omega), hshift0 1 (by omega)]
        have h0 : cycShift (t + 1) 0 k0 = k0 := by
          ext; dsimp [cycShift]; exact Nat.mod_eq_of_lt k0.isLt
        have h1 : cycShift (t + 1) 1 k0 = cycNext (t + 1) k0 := rfl
        rw [h0, h1]
        exact h
      have hnotB : ∀ a : ℕ, (ha : a < N) → (ha1 : a + 1 < N) →
          cycShift (t + 1) a k0 ∉ B → col' ⟨a, ha⟩ ≠ col' ⟨a + 1, ha1⟩ := by
        intro a ha ha1 hnot heq
        apply hnot
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [col', Function.comp_apply, hshift0 a ha, hshift0 (a + 1) ha1] at heq
        rwa [cycShift_succ]
      have h12 : col' ⟨1, by omega⟩ ≠ col' ⟨2, by omega⟩ :=
        hnotB 1 (by omega) (by omega) hk1
      have h23 : col' ⟨2, by omega⟩ ≠ col' ⟨3, by omega⟩ :=
        hnotB 2 (by omega) (by omega) hk2
      have h34 : col' ⟨3, by omega⟩ ≠ col' ⟨4, by omega⟩ :=
        hnotB 3 (by omega) (by omega) hk3
      -- Apply IH to `col' ∘ btEmb t`.
      let col'' : Fin (3 * t + 2) → Fin 3 := col' ∘ btEmb t
      have hbad'' : (badEdges (btGraph t) col'').card ≤ t := by
        let g : Sym2 (Fin (3 * t + 2)) → Sym2 (Fin N) := Sym2.map (btEmb t)
        have hg_inj : Function.Injective g := Sym2.map.injective (btEmb_injective t)
        have hsub : (badEdges (btGraph t) col'').image g ⊆ badEdges (btGraph (t + 1)) col' := by
          intro e he
          rcases Finset.mem_image.mp he with ⟨e0, he0, rfl⟩
          induction e0 using Sym2.ind with
          | _ a b =>
            rw [mem_badEdges_mk] at he0
            change s(btEmb t a, btEmb t b) ∈ badEdges (btGraph (t + 1)) col'
            rw [mem_badEdges_mk]
            exact ⟨btEmb_adj t he0.1, he0.2⟩
        have h01_mem : s(⟨0, by omega⟩, ⟨1, by omega⟩) ∈
            badEdges (btGraph (t + 1)) col' := by
          rw [mem_badEdges_mk]
          exact ⟨Or.inl ⟨by change (0 : ℕ) < 1; omega,
            by change (1 - 0) % 3 = 1; omega⟩, h01⟩
        have h01_notin : s(⟨0, by omega⟩, ⟨1, by omega⟩) ∉
            (badEdges (btGraph t) col'').image g := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨e0, _, heq⟩
          induction e0 using Sym2.ind with
          | _ a b =>
            change s(btEmb t a, btEmb t b) = s(⟨0, by omega⟩, ⟨1, by omega⟩) at heq
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, h⟩ | ⟨h, _⟩
            · exact btEmb_ne_one t b h
            · exact btEmb_ne_one t a h
        have hcard_ins : (badEdges (btGraph t) col'').card + 1 ≤
            (badEdges (btGraph (t + 1)) col').card := by
          calc
            (badEdges (btGraph t) col'').card + 1
                = ((badEdges (btGraph t) col'').image g).card + 1 := by
                  rw [Finset.card_image_of_injective _ hg_inj]
            _ = (insert s(⟨0, by omega⟩, ⟨1, by omega⟩)
                  ((badEdges (btGraph t) col'').image g)).card :=
                  (Finset.card_insert_of_notMem h01_notin).symm
            _ ≤ (badEdges (btGraph (t + 1)) col').card :=
                  Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨h01_mem, hsub⟩)
        omega
      have hIH : cycleSum t col'' ≤ 3 * (t : ℤ) := ih col'' hbad''
      -- Compare `cycleSum (t + 1) col'` with `cycleSum t col''`.
      have hdiff : cycleSum (t + 1) col' - cycleSum t col'' =
          (maxInc (col' ⟨0, by omega⟩) (col' ⟨1, by omega⟩) +
           maxInc (col' ⟨1, by omega⟩) (col' ⟨2, by omega⟩) +
           maxInc (col' ⟨2, by omega⟩) (col' ⟨3, by omega⟩) +
           maxInc (col' ⟨3, by omega⟩) (col' ⟨4, by omega⟩)) -
          maxInc (col' ⟨0, by omega⟩) (col' ⟨4, by omega⟩) := by
        unfold cycleSum
        let S0 : Finset (Fin N) :=
          {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}
        have hsplit1 : ∑ j : Fin N, maxInc (col' j) (col' (cycNext (t + 1) j)) =
            (∑ j ∈ S0, maxInc (col' j) (col' (cycNext (t + 1) j))) +
            (∑ j ∈ Finset.univ \ S0, maxInc (col' j) (col' (cycNext (t + 1) j))) := by
          rw [← Finset.sum_sdiff (Finset.subset_univ S0)]
          ring
        have hsplit2 : ∑ j : Fin (3 * t + 2), maxInc (col'' j) (col'' (cycNext t j)) =
            maxInc (col'' ⟨0, by omega⟩) (col'' (cycNext t ⟨0, by omega⟩)) +
            ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩,
              maxInc (col'' j) (col'' (cycNext t j)) :=
          (Finset.add_sum_erase Finset.univ
            (fun j => maxInc (col'' j) (col'' (cycNext t j))) (Finset.mem_univ _)).symm
        have hrest : ∑ j ∈ Finset.univ \ S0, maxInc (col' j) (col' (cycNext (t + 1) j)) =
            ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩,
              maxInc (col'' j) (col'' (cycNext t j)) := by
          symm
          refine Finset.sum_bij (fun j _ => btEmb t j) ?_ ?_ ?_ ?_
          · intro j hj
            have hj0 : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S0,
              Finset.mem_insert, Finset.mem_singleton, btEmb, hj0, ↓reduceIte]
            rintro (h | h | h | h)
            · have hv : j.val + 3 = 0 := congrArg Fin.val h; omega
            · have hv : j.val + 3 = 1 := congrArg Fin.val h; omega
            · have hv : j.val + 3 = 2 := congrArg Fin.val h; omega
            · have hv : j.val + 3 = 3 := congrArg Fin.val h; omega
          · intro a _ b _ h; exact btEmb_injective t h
          · intro y hy
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S0,
              Finset.mem_insert, Finset.mem_singleton] at hy
            have hy4 : 4 ≤ y.val := by
              by_contra hlt
              apply hy
              have : y.val = 0 ∨ y.val = 1 ∨ y.val = 2 ∨ y.val = 3 := by omega
              rcases this with h | h | h | h
              · exact Or.inl (Fin.ext h)
              · exact Or.inr (Or.inl (Fin.ext h))
              · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
              · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
            refine ⟨⟨y.val - 3, by omega⟩, ?_, ?_⟩
            · simp only [Finset.mem_erase, Finset.mem_univ, and_true]
              intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
            · unfold btEmb; split_ifs with h0
              · dsimp at h0; omega
              · ext; dsimp; omega
          · intro j hj
            have hj0 : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
            have hnext_eq : btEmb t (cycNext t j) = cycNext (t + 1) (btEmb t j) := by
              apply Fin.ext
              unfold btEmb
              rw [ite_eq_right hj0]
              split_ifs with h0
              · simp only [cycNext, Fin.val_mk] at h0 ⊢
                have hj_last : j.val = 3 * t + 1 := by
                  by_contra hne
                  have hlt : j.val + 1 < 3 * t + 2 := by omega
                  rw [Nat.mod_eq_of_lt hlt] at h0
                  omega
                rw [show j.val + 3 + 1 = N by omega, Nat.mod_self]
              · simp only [cycNext, Fin.val_mk] at h0 ⊢
                have hlt : j.val + 1 < 3 * t + 2 := by
                  by_contra hge
                  have heq : j.val + 1 = 3 * t + 2 := by omega
                  rw [heq, Nat.mod_self] at h0
                  exact h0 rfl
                rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (show j.val + 3 + 1 < N by omega)]
            simp only [col'', Function.comp_apply, hnext_eq]
        have hS0 : ∑ j ∈ S0, maxInc (col' j) (col' (cycNext (t + 1) j)) =
            maxInc (col' ⟨0, by omega⟩) (col' ⟨1, by omega⟩) +
            maxInc (col' ⟨1, by omega⟩) (col' ⟨2, by omega⟩) +
            maxInc (col' ⟨2, by omega⟩) (col' ⟨3, by omega⟩) +
            maxInc (col' ⟨3, by omega⟩) (col' ⟨4, by omega⟩) := by
          have h01' : (⟨0, by omega⟩ : Fin N) ∉
              ({⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin N)) := by
            simp [Fin.ext_iff]
          have h12' : (⟨1, by omega⟩ : Fin N) ∉
              ({⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin N)) := by
            simp [Fin.ext_iff]
          have h23' : (⟨2, by omega⟩ : Fin N) ∉ ({⟨3, by omega⟩} : Finset (Fin N)) := by
            simp [Fin.ext_iff]
          dsimp only [S0]
          rw [Finset.sum_insert h01', Finset.sum_insert h12', Finset.sum_insert h23',
            Finset.sum_singleton]
          have hn0 : cycNext (t + 1) ⟨0, by omega⟩ = ⟨1, by omega⟩ := by ext; simp [cycNext]
          have hn1 : cycNext (t + 1) ⟨1, by omega⟩ = ⟨2, by omega⟩ := by ext; simp [cycNext]
          have hn2 : cycNext (t + 1) ⟨2, by omega⟩ = ⟨3, by omega⟩ := by
            ext; simp only [cycNext, Fin.val_mk]; exact Nat.mod_eq_of_lt (by omega)
          have hn3 : cycNext (t + 1) ⟨3, by omega⟩ = ⟨4, by omega⟩ := by
            ext; simp only [cycNext, Fin.val_mk]; exact Nat.mod_eq_of_lt (by omega)
          rw [hn0, hn1, hn2, hn3]
          ring
        have h0_new : maxInc (col'' ⟨0, by omega⟩) (col'' (cycNext t ⟨0, by omega⟩)) =
            maxInc (col' ⟨0, by omega⟩) (col' ⟨4, by omega⟩) := by
          have he0 : btEmb t ⟨0, by omega⟩ = ⟨0, by omega⟩ := by simp [btEmb]
          have he1 : btEmb t (cycNext t ⟨0, by omega⟩) = ⟨4, by omega⟩ := by
            ext
            simp only [btEmb, cycNext, Nat.zero_add,
              Nat.mod_eq_of_lt (show 1 < 3 * t + 2 by omega)]
            simp
          simp only [col'', Function.comp_apply, he0, he1]
        rw [hsplit1, hsplit2, hrest, hS0, h0_new]
        ring
      have hw := maxInc_window h01 h12 h23 h34
      rw [← hsum']
      push_cast
      linarith

/-- Lemma 2.3 (Andrásfai winding bound) for path increments along `0, ..., 3 * t + 1`. -/
private lemma winding_bound (t : ℕ) (col : Fin (3 * t + 2) → Fin 3)
    (hbad : (badEdges (btGraph t) col).card ≤ t)
    (inc : Fin (3 * t + 1) → ℤ)
    (hinc : ∀ j : Fin (3 * t + 1),
      (inc j = 3 ∨ inc j = 1 ∨ inc j = -1 ∨ inc j = -3) ∧
      (inc j + ((col j.castSucc).val : ℤ) - ((col j.succ).val : ℤ)) % 3 = 0 ∧
      (col j.castSucc ≠ col j.succ → |inc j| ≤ 1)) :
    |∑ j : Fin (3 * t + 1), inc j| ≤ (3 * t + 1 : ℤ) := by
  have hupper : ∀ (col' : Fin (3 * t + 2) → Fin 3) (inc' : Fin (3 * t + 1) → ℤ),
      (badEdges (btGraph t) col').card ≤ t →
      (∀ j : Fin (3 * t + 1),
        (inc' j = 3 ∨ inc' j = 1 ∨ inc' j = -1 ∨ inc' j = -3) ∧
        (inc' j + ((col' j.castSucc).val : ℤ) - ((col' j.succ).val : ℤ)) % 3 = 0 ∧
        (col' j.castSucc ≠ col' j.succ → |inc' j| ≤ 1)) →
      ∑ j : Fin (3 * t + 1), inc' j ≤ (3 * t + 1 : ℤ) := by
    intro col' inc' hbad' hinc'
    have hpt : ∀ j : Fin (3 * t + 1),
        inc' j ≤ maxInc (col' j.castSucc) (col' j.succ) := by
      intro j
      rcases hinc' j with ⟨hvals, hmod, hne⟩
      by_cases heq : col' j.castSucc = col' j.succ
      · rw [heq]; unfold maxInc; simp; rcases hvals with h | h | h | h <;> omega
      · have habs := hne heq
        have hlt1 : (col' j.castSucc).val < 3 := (col' j.castSucc).isLt
        have hlt2 : (col' j.succ).val < 3 := (col' j.succ).isLt
        unfold maxInc
        rw [ite_eq_right heq]
        split_ifs with h1 <;> rcases hvals with h | h | h | h <;> omega
    have hsplit : cycleSum t col' =
        (∑ j : Fin (3 * t + 1), maxInc (col' j.castSucc) (col' j.succ)) +
        maxInc (col' ⟨3 * t + 1, by omega⟩) (col' ⟨0, by omega⟩) := by
      unfold cycleSum
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hnext : cycNext t j.castSucc = j.succ := by
          ext; simp [cycNext, Nat.mod_eq_of_lt (show j.val + 1 < 3 * t + 2 by omega)]
        rw [hnext]
      · have hlast : Fin.last (3 * t + 1) = ⟨3 * t + 1, by omega⟩ := rfl
        have hnext : cycNext t ⟨3 * t + 1, by omega⟩ = ⟨0, by omega⟩ := by
          ext; simp [cycNext]
        rw [hlast, hnext]
    have hcyc := cycleSum_le t col' hbad'
    have hclose := maxInc_ge_neg_one (col' ⟨3 * t + 1, by omega⟩) (col' ⟨0, by omega⟩)
    have hsum_le : ∑ j : Fin (3 * t + 1), inc' j ≤
        ∑ j : Fin (3 * t + 1), maxInc (col' j.castSucc) (col' j.succ) :=
      Finset.sum_le_sum fun j _ => hpt j
    linarith
  rw [abs_le]
  refine ⟨?_, hupper col inc hbad hinc⟩
  -- Reverse the path and negate increments for the lower bound.
  let rev : Fin (3 * t + 2) → Fin (3 * t + 2) := fun k => ⟨3 * t + 1 - k.val, by omega⟩
  have hrev_inv : ∀ k, rev (rev k) = k := by intro k; ext; dsimp [rev]; omega
  have hrev_adj : ∀ a b, (btGraph t).Adj (rev a) (rev b) ↔ (btGraph t).Adj a b := by
    intro a b
    change btAdj t (rev a) (rev b) ↔ btAdj t a b
    unfold btAdj rev
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · right; dsimp at h1 h2; omega
    · left; dsimp at h1 h2; omega
    · right; dsimp; omega
    · left; dsimp; omega
  let colRev : Fin (3 * t + 2) → Fin 3 := col ∘ rev
  have hbadRev : (badEdges (btGraph t) colRev).card ≤ t := by
    have hcard : (badEdges (btGraph t) colRev).card = (badEdges (btGraph t) col).card := by
      refine Finset.card_bij (fun e _ => Sym2.map rev e) ?_ ?_ ?_
      · intro e he
        induction e using Sym2.ind with
        | _ a b =>
          rw [mem_badEdges_mk] at he
          change s(rev a, rev b) ∈ badEdges (btGraph t) col
          rw [mem_badEdges_mk, hrev_adj]
          exact he
      · intro e1 _ e2 _ h
        exact Sym2.map.injective (Function.LeftInverse.injective hrev_inv) h
      · intro e he
        refine ⟨Sym2.map rev e, ?_, ?_⟩
        · induction e using Sym2.ind with
          | _ a b =>
            rw [mem_badEdges_mk] at he
            change s(rev a, rev b) ∈ badEdges (btGraph t) colRev
            rw [mem_badEdges_mk, ← hrev_adj]
            simpa [colRev, Function.comp_apply, hrev_inv] using he
        · induction e using Sym2.ind with
          | _ a b => change s(rev (rev a), rev (rev b)) = s(a, b); simp [hrev_inv]
    omega
  let revJ : Fin (3 * t + 1) → Fin (3 * t + 1) := fun j => ⟨3 * t - j.val, by omega⟩
  have hrevJ_inv : ∀ j, revJ (revJ j) = j := by intro j; ext; dsimp [revJ]; omega
  let incRev : Fin (3 * t + 1) → ℤ := fun j => -inc (revJ j)
  have hincRev : ∀ j : Fin (3 * t + 1),
      (incRev j = 3 ∨ incRev j = 1 ∨ incRev j = -1 ∨ incRev j = -3) ∧
      (incRev j + ((colRev j.castSucc).val : ℤ) - ((colRev j.succ).val : ℤ)) % 3 = 0 ∧
      (colRev j.castSucc ≠ colRev j.succ → |incRev j| ≤ 1) := by
    intro j
    have he1 : rev j.castSucc = (revJ j).succ := by ext; dsimp [rev, revJ]; omega
    have he2 : rev j.succ = (revJ j).castSucc := by ext; dsimp [rev, revJ]; omega
    rcases hinc (revJ j) with ⟨hvals, hmod, hne⟩
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [incRev]; rcases hvals with h | h | h | h <;> omega
    · simp only [incRev, colRev, Function.comp_apply, he1, he2]; omega
    · intro h
      simp only [incRev, abs_neg]
      apply hne
      intro heq
      apply h
      simp only [colRev, Function.comp_apply, he1, he2, heq]
  have hup := hupper colRev incRev hbadRev hincRev
  have hsum_rev : ∑ j : Fin (3 * t + 1), incRev j = -(∑ j : Fin (3 * t + 1), inc j) := by
    simp only [incRev, Finset.sum_neg_distrib]
    congr 1
    exact Fintype.sum_bijective revJ
      ⟨Function.LeftInverse.injective hrevJ_inv,
        (Finite.injective_iff_bijective.mp (Function.LeftInverse.injective hrevJ_inv)).2⟩
      _ _ (fun _ => rfl)
  linarith

/-! ## Section 5: Gap Partition and Main Theorem -/

/-- Vertex `k` of the `m`-th `q`-step gap along direction `D.a i`. -/
def gapVert {r : ℕ} (D : CyclicData r) (i : Fin (3 * D.t + 1))
    (m : Fin (D.n / (3 * D.t + 1))) (k : Fin (3 * D.t + 2)) : ZMod D.n :=
  (((i.val + m.val * (3 * D.t + 1)) : ℕ) : ZMod D.n) +
    (k.val : ZMod D.n) * (D.a i : ZMod D.n)

private lemma gapVert_injective {r : ℕ} (D : CyclicData r) (i : Fin (3 * D.t + 1))
    (m : Fin (D.n / (3 * D.t + 1))) : Function.Injective (gapVert D i m) := by
  have : NeZero D.n := ⟨Nat.ne_of_gt D.hn_pos⟩
  intro k1 k2 heq
  unfold gapVert at heq
  have h1 : (k1.val : ZMod D.n) * (D.a i : ZMod D.n) =
      (k2.val : ZMod D.n) * (D.a i : ZMod D.n) := add_left_cancel heq
  have h2 : (k1.val : ZMod D.n) = (k2.val : ZMod D.n) := by
    have hmul := congrArg (· * (((D.a i)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n)) h1
    simpa [mul_assoc, Units.mul_inv] using hmul
  have hv := congrArg ZMod.val h2
  have hk1 : k1.val < D.n := lt_of_le_of_lt (by omega : k1.val ≤ 3 * D.t + 1) D.hq_lt
  have hk2 : k2.val < D.n := lt_of_le_of_lt (by omega : k2.val ≤ 3 * D.t + 1) D.hq_lt
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hk1, Nat.mod_eq_of_lt hk2] at hv
  exact Fin.ext hv

private lemma gapVert_adj {r : ℕ} (D : CyclicData r) (i : Fin (3 * D.t + 1))
    (m : Fin (D.n / (3 * D.t + 1))) {k1 k2 : Fin (3 * D.t + 2)}
    (hadj : (btGraph D.t).Adj k1 k2) :
    (cyclicGraph D).Adj (gapVert D i m k1) (gapVert D i m k2) := by
  have : NeZero D.n := ⟨Nat.ne_of_gt D.hn_pos⟩
  let q := 3 * D.t + 1
  have hMq : (D.n / q) * q = D.n := Nat.div_mul_cancel D.hq_dvd
  let x : ZMod D.n := ((i.val + m.val * q : ℕ) : ZMod D.n)
  have hx_lt : i.val + m.val * q < D.n := by
    have hm : m.val + 1 ≤ D.n / q := m.isLt
    have hmul : (m.val + 1) * q ≤ (D.n / q) * q := Nat.mul_le_mul_right q hm
    have hi : i.val < q := i.isLt
    nlinarith
  have hx_mod : x.val % q = i.val := by
    dsimp only [x]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx_lt, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt i.isLt]
  have hfwd : ∀ a b : Fin (3 * D.t + 2), a.val < b.val → (b.val - a.val) % 3 = 1 →
      (cyclicGraph D).Adj (gapVert D i m a) (gapVert D i m b) := by
    intro a b hlt hmod
    by_cases h1 : b.val - a.val = 1
    · left
      have hdiff : gapVert D i m b - gapVert D i m a = (D.a i : ZMod D.n) := by
        unfold gapVert
        have hb : b.val = a.val + 1 := by omega
        rw [hb]
        push_cast
        ring
      rw [hdiff]
      exact D.S_has_a i
    · right; left
      refine ⟨i, x, a, ⟨b.val - a.val, by omega⟩, hx_mod, by dsimp; omega, hmod,
        by dsimp; omega, rfl, ?_⟩
      unfold gapVert
      dsimp only [x, q]
      congr 2
      congr 1
      omega
  rcases hadj with ⟨hlt, hmod⟩ | ⟨hlt, hmod⟩
  · exact hfwd k1 k2 hlt hmod
  · exact (cyclicGraph D).symm.symm _ _ (hfwd k2 k1 hlt hmod)

private lemma gap_partition_bijective {r : ℕ} (D : CyclicData r) (i : Fin (3 * D.t + 1)) :
    Function.Bijective
      (fun p : Fin (D.n / (3 * D.t + 1)) × Fin (3 * D.t + 1) =>
        gapVert D i p.1 p.2.castSucc) := by
  have : NeZero D.n := ⟨Nat.ne_of_gt D.hn_pos⟩
  let q := 3 * D.t + 1
  have : NeZero q := ⟨by omega⟩
  have hMq : (D.n / q) * q = D.n := Nat.div_mul_cancel D.hq_dvd
  have hinj : Function.Injective
      (fun p : Fin (D.n / q) × Fin q => gapVert D i p.1 p.2.castSucc) := by
    intro ⟨m1, j1⟩ ⟨m2, j2⟩ heq
    dsimp only [gapVert] at heq
    let φ : ZMod D.n →+* ZMod q := ZMod.castHom D.hq_dvd (ZMod q)
    have hφ := congrArg φ heq
    have hφx : ∀ m : Fin (D.n / q),
        φ (((i.val + m.val * q : ℕ) : ZMod D.n)) = (i.val : ZMod q) := by
      intro m
      rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
    rw [map_add, map_add, map_mul, map_mul, hφx m1, hφx m2, map_natCast, map_natCast] at hφ
    have hj_mul : (j1.val : ZMod q) * φ (D.a i : ZMod D.n) =
        (j2.val : ZMod q) * φ (D.a i : ZMod D.n) := by
      simpa only [Fin.val_castSucc] using add_left_cancel hφ
    have hφinv : φ (D.a i : ZMod D.n) * φ (((D.a i)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hj_eq : (j1.val : ZMod q) = (j2.val : ZMod q) := by
      have hmul := congrArg (· * φ (((D.a i)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n)) hj_mul
      simpa [mul_assoc, hφinv] using hmul
    have hjv := congrArg ZMod.val hj_eq
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt j1.isLt, Nat.mod_eq_of_lt j2.isLt] at hjv
    have hj : j1 = j2 := Fin.ext hjv
    subst hj
    have hx_eq : ((i.val + m1.val * q : ℕ) : ZMod D.n) =
        ((i.val + m2.val * q : ℕ) : ZMod D.n) := add_right_cancel heq
    have hxv := congrArg ZMod.val hx_eq
    have hlt : ∀ m : Fin (D.n / q), i.val + m.val * q < D.n := by
      intro m
      have hm : m.val + 1 ≤ D.n / q := m.isLt
      have hmul : (m.val + 1) * q ≤ (D.n / q) * q := Nat.mul_le_mul_right q hm
      have hi : i.val < q := i.isLt
      nlinarith
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (hlt m1), Nat.mod_eq_of_lt (hlt m2)] at hxv
    have hm : m1 = m2 :=
      Fin.ext (Nat.eq_of_mul_eq_mul_right (show 0 < q by omega) (Nat.add_left_cancel hxv))
    subst hm
    rfl
  refine ⟨hinj, ?_⟩
  have hcard : Fintype.card (Fin (D.n / q) × Fin q) = Fintype.card (ZMod D.n) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ZMod.card, hMq]
  exact ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩).2

/-- Every 3-coloring of `cyclicGraph D` has strictly more than `r` monochromatic edges. -/
lemma badEdges_gt_r {r : ℕ} (D : CyclicData r) [NeZero D.n] (c : ZMod D.n → Fin 3) :
    r < (badEdges (cyclicGraph D) c).card := by
  by_contra hle
  push Not at hle
  rcases exists_proper_unit D c hle with ⟨i0, hi0⟩
  set K : ℤ := heightChar c (D.a i0)
  have hF_le : ∑ s ∈ Jset D, deficit D.n K s ≤ r := by
    calc
      ∑ s ∈ Jset D, deficit D.n K s ≤ ∑ s ∈ Jset D, badDirCount c s :=
        Finset.sum_le_sum fun s hs =>
          deficit_le_badDirCount D c hle (D.a i0) hi0 (Finset.mem_filter.mp hs).1
      _ ≤ (badEdges (cyclicGraph D) c).card := sum_badDirCount_Jset_le D c
      _ ≤ r := hle
  rcases D.cond_iv K hF_le with ⟨i, hdef_pos⟩
  rcases exists_proper_word3 D c hle (D.S_has_a i) with ⟨u1, u2, u3, hsum, hu1, hu2, hu3⟩
  have hcongr := word3_sum_congr c (D.a i0) hi0 u1 u2 u3 (D.a i : ZMod D.n) hsum hu1 hu2 hu3
  have hlo := abs_ge_of_congr_6n D.hn_pos K (D.a i : ZMod D.n) _ hcongr
  have hgt_n : (D.n : ℤ) < |∑ v : ZMod D.n, word3Inc c u1 u2 u3 v| := by
    unfold deficit at hdef_pos
    dsimp only at hdef_pos hlo
    set x : ℕ := ((K * ((D.a i : ZMod D.n).val : ℤ)) % (D.n : ℤ)).toNat
    omega
  -- Upper bound via partitioning `ZMod D.n` into `D.n / q` gaps and Lemma 2.3.
  let q := 3 * D.t + 1
  let M := D.n / q
  have hMq : M * q = D.n := Nat.div_mul_cancel D.hq_dvd
  have hgap_bound : ∀ m : Fin M,
      |∑ j : Fin q, word3Inc c u1 u2 u3 (gapVert D i m j.castSucc)| ≤ (q : ℤ) := by
    intro m
    let colm : Fin (3 * D.t + 2) → Fin 3 := c ∘ gapVert D i m
    have hbadm : (badEdges (btGraph D.t) colm).card ≤ D.t := by
      let g : Sym2 (Fin (3 * D.t + 2)) → Sym2 (ZMod D.n) := Sym2.map (gapVert D i m)
      have hg_inj : Function.Injective g := Sym2.map.injective (gapVert_injective D i m)
      have hsub : (badEdges (btGraph D.t) colm).image g ⊆ badEdges (cyclicGraph D) c := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨e0, he0, rfl⟩
        induction e0 using Sym2.ind with
        | _ a b =>
          rw [mem_badEdges_mk] at he0
          change s(gapVert D i m a, gapVert D i m b) ∈ badEdges (cyclicGraph D) c
          rw [mem_badEdges_mk]
          exact ⟨gapVert_adj D i m he0.1, he0.2⟩
      calc
        (badEdges (btGraph D.t) colm).card
            = ((badEdges (btGraph D.t) colm).image g).card :=
              (Finset.card_image_of_injective _ hg_inj).symm
        _ ≤ (badEdges (cyclicGraph D) c).card := Finset.card_le_card hsub
        _ ≤ r := hle
        _ ≤ D.t := D.ht
    have hincm : ∀ j : Fin q,
        let δ := word3Inc c u1 u2 u3 (gapVert D i m j.castSucc)
        (δ = 3 ∨ δ = 1 ∨ δ = -1 ∨ δ = -3) ∧
        (δ + ((colm j.castSucc).val : ℤ) - ((colm j.succ).val : ℤ)) % 3 = 0 ∧
        (colm j.castSucc ≠ colm j.succ → |δ| ≤ 1) := by
      intro j
      have hsucc : gapVert D i m j.succ = gapVert D i m j.castSucc + (D.a i : ZMod D.n) := by
        unfold gapVert
        simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
        ring
      simpa only [colm, Function.comp_apply, hsucc] using
        word3Inc_props c u1 u2 u3 (D.a i : ZMod D.n) hsum hu1 hu2 hu3 (gapVert D i m j.castSucc)
    exact winding_bound D.t colm hbadm _ hincm
  have hsum_part : ∑ v : ZMod D.n, word3Inc c u1 u2 u3 v =
      ∑ m : Fin M, ∑ j : Fin q, word3Inc c u1 u2 u3 (gapVert D i m j.castSucc) := by
    rw [← Fintype.sum_prod_type']
    symm
    exact Fintype.sum_bijective _ (gap_partition_bijective D i) _ _ (fun _ => rfl)
  have hle_n : |∑ v : ZMod D.n, word3Inc c u1 u2 u3 v| ≤ (D.n : ℤ) := by
    rw [hsum_part]
    calc
      |∑ m : Fin M, ∑ j : Fin q, word3Inc c u1 u2 u3 (gapVert D i m j.castSucc)|
          ≤ ∑ m : Fin M, |∑ j : Fin q, word3Inc c u1 u2 u3 (gapVert D i m j.castSucc)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m : Fin M, (q : ℤ) := Finset.sum_le_sum fun m _ => hgap_bound m
      _ = (D.n : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact_mod_cast hMq
  omega

/-- Theorem 2.1: any `CyclicData r` (with `1 ≤ r`) produces a `(4, r)`-graph. -/
theorem erdos944_k4_of_cyclicData (r : ℕ) (hr : 1 ≤ r) (D : WS42Common.CyclicData r) :
    ∃ (V : Type 0) (G : SimpleGraph V), WS42Common.IsErdos944Prop G 4 r := by
  have : NeZero D.n := ⟨Nat.ne_of_gt D.hn_pos⟩
  refine ⟨ZMod D.n, cyclicGraph D, ?_⟩
  exact isErdos944Prop_of_punctured_and_badEdges (cyclicGraph D) 4 r (by omega) hr
    (fun v => ⟨puncturedColor D v, puncturedColor_valid D v⟩)
    (fun c => badEdges_gt_r D c)

end WS42K4Graph

end

/-! ### Upstream module `Erdos944/Ws42K4Arith.lean` -/

section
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

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-! # WS42 Part B: k = 4 Arithmetic Parameter, CRT Rigidity, and Word Construction -/

namespace WS42K4Arith

/-! ## Section 1: Finite CRT, Partial Fractions, and Modular Helpers -/

/-- Finite Chinese Remainder Theorem with arbitrary lower bound. -/
lemma exists_crt_gt {k : ℕ} (m b : Fin k → ℕ) (hm_pos : ∀ i, 0 < m i)
    (hm_cop : ∀ i j, i ≠ j → Nat.Coprime (m i) (m j)) (B : ℕ) :
    ∃ x : ℕ, B < x ∧ ∀ i, x ≡ b i [MOD m i] := by
  induction k with
  | zero =>
    exact ⟨B + 1, by omega, fun i => Fin.elim0 i⟩
  | succ k ih =>
    have hpos' : ∀ i : Fin k, 0 < m i.castSucc := fun i => hm_pos i.castSucc
    have hcop' : ∀ i j : Fin k, i ≠ j → Nat.Coprime (m i.castSucc) (m j.castSucc) :=
      fun i j hij => hm_cop _ _ (fun h => hij (Fin.castSucc_injective k h))
    obtain ⟨y, _, hy⟩ := ih (fun i => m i.castSucc) (fun i => b i.castSucc) hpos' hcop'
    let P : ℕ := ∏ i : Fin k, m i.castSucc
    have hP_pos : 0 < P := Finset.prod_pos (fun i _ => hpos' i)
    have hcop_P : Nat.Coprime P (m (Fin.last k)) := by
      refine Nat.Coprime.prod_left fun i _ => ?_
      exact hm_cop i.castSucc (Fin.last k) (Fin.castSucc_ne_last i)
    let cr := Nat.chineseRemainder hcop_P y (b (Fin.last k))
    have hPM_pos : 0 < P * m (Fin.last k) := Nat.mul_pos hP_pos (hm_pos (Fin.last k))
    let x : ℕ := cr.1 + (B + 1) * (P * m (Fin.last k))
    refine ⟨x, ?_, ?_⟩
    · have : B + 1 ≤ (B + 1) * (P * m (Fin.last k)) := Nat.le_mul_of_pos_right _ hPM_pos
      omega
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · have h1 : x ≡ cr.1 [MOD m (Fin.last k)] := by
          dsimp only [x]
          rw [Nat.ModEq, Nat.add_mod,
            show (B + 1) * (P * m (Fin.last k)) = (B + 1) * P * m (Fin.last k) by ring,
            Nat.mul_mod_left, add_zero, Nat.mod_mod]
        exact h1.trans cr.2.2
      · intro j
        have hdvd : m j.castSucc ∣ P :=
          Finset.dvd_prod_of_mem (fun i : Fin k => m i.castSucc) (Finset.mem_univ j)
        have h1 : x ≡ cr.1 [MOD P] := by
          dsimp only [x]
          rw [Nat.ModEq, Nat.add_mod,
            show (B + 1) * (P * m (Fin.last k)) = (B + 1) * m (Fin.last k) * P by ring,
            Nat.mul_mod_left, add_zero, Nat.mod_mod]
        exact ((h1.trans cr.2.1).of_dvd hdvd).trans (hy j)

/-- Partial-fraction decomposition modulo `ℤ` for pairwise coprime positive moduli. -/
lemma exists_partial_fraction_mod_int {k : ℕ} (m : Fin k → ℕ) (hm_pos : ∀ i, 0 < m i)
    (hm_cop : ∀ i j, i ≠ j → Nat.Coprime (m i) (m j)) (p : ℤ) :
    ∃ (w : Fin k → ℤ) (z : ℤ),
      (p : ℚ) / (∏ i, (m i : ℚ)) = (z : ℚ) + ∑ i, (w i : ℚ) / (m i : ℚ) := by
  induction k generalizing p with
  | zero =>
    exact ⟨Fin.elim0, p, by simp⟩
  | succ k ih =>
    have hpos' : ∀ i : Fin k, 0 < m i.castSucc := fun i => hm_pos i.castSucc
    have hcop' : ∀ i j : Fin k, i ≠ j → Nat.Coprime (m i.castSucc) (m j.castSucc) :=
      fun i j hij => hm_cop _ _ (fun h => hij (Fin.castSucc_injective k h))
    let P : ℕ := ∏ i : Fin k, m i.castSucc
    have hP_pos : 0 < P := Finset.prod_pos (fun i _ => hpos' i)
    have hlast_pos : 0 < m (Fin.last k) := hm_pos (Fin.last k)
    have hcop_P : Nat.Coprime P (m (Fin.last k)) := by
      refine Nat.Coprime.prod_left fun i _ => ?_
      exact hm_cop i.castSucc (Fin.last k) (Fin.castSucc_ne_last i)
    have hbez : (P : ℤ) * Nat.gcdA P (m (Fin.last k)) +
        (m (Fin.last k) : ℤ) * Nat.gcdB P (m (Fin.last k)) = 1 := by
      have h := Nat.gcd_eq_gcd_ab P (m (Fin.last k))
      rw [hcop_P.gcd_eq_one] at h
      push_cast at h
      linarith
    have hbezQ : (P : ℚ) * (Nat.gcdA P (m (Fin.last k)) : ℚ) +
        (m (Fin.last k) : ℚ) * (Nat.gcdB P (m (Fin.last k)) : ℚ) = 1 := by
      exact_mod_cast hbez
    let p1 : ℤ := p * Nat.gcdB P (m (Fin.last k))
    let wlast : ℤ := p * Nat.gcdA P (m (Fin.last k))
    obtain ⟨w', z', hw'⟩ := ih (fun i => m i.castSucc) hpos' hcop' p1
    refine ⟨Fin.snoc w' wlast, z', ?_⟩
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hPQ : (∏ i : Fin k, (m i.castSucc : ℚ)) = (P : ℚ) := by
      dsimp only [P]
      push_cast
      rfl
    have hPne : (P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hLne : (m (Fin.last k) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hPQ] at hw' ⊢
    have hsplit : (p : ℚ) / ((P : ℚ) * (m (Fin.last k) : ℚ)) =
        (p1 : ℚ) / (P : ℚ) + (wlast : ℚ) / (m (Fin.last k) : ℚ) := by
      dsimp only [p1, wlast]
      push_cast
      field_simp [hPne, hLne]
      linear_combination (p : ℚ) * hbezQ.symm
    rw [hsplit, hw']
    ring

/-- Integer difference lemma: if `a - b ∈ ℤ` and `|a - b| < 1`, then `a = b`. -/
lemma eq_of_sub_eq_int_of_abs_lt_one {a b : ℚ} {k : ℤ} (hsub : a - b = (k : ℚ))
    (habs : |a - b| < 1) : a = b := by
  have hk : |(k : ℚ)| < 1 := by rwa [← hsub]
  have hk0 : k = 0 := by
    have h1 : (-1 : ℚ) < (k : ℚ) := (abs_lt.mp hk).1
    have h2 : (k : ℚ) < 1 := (abs_lt.mp hk).2
    have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
    have h2' : k < (1 : ℤ) := by exact_mod_cast h2
    omega
  rw [hk0, Int.cast_zero] at hsub
  linarith

/-- Product of `(a : ZMod m)` with its inverse equals `1` when `Coprime a m`. -/
lemma zmod_mul_inv_of_coprime {a m : ℕ} [NeZero m] (hcop : Nat.Coprime a m) :
    (a : ZMod m) * (a : ZMod m)⁻¹ = 1 := by
  rw [ZMod.mul_inv_eq_gcd, ZMod.val_natCast, ← Nat.gcd_rec, Nat.gcd_comm,
    hcop.gcd_eq_one, Nat.cast_one]

/-- Modular inverse in `ℕ` when `Coprime a m` and `0 < m`. -/
lemma exists_nat_mul_modEq_one {a m : ℕ} (hm : 0 < m) (hcop : Nat.Coprime a m) :
    ∃ inv : ℕ, a * inv ≡ 1 [MOD m] := by
  have : NeZero m := ⟨by omega⟩
  refine ⟨((a : ZMod m)⁻¹).val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, zmod_mul_inv_of_coprime hcop]

/-- Divisibility from coprime moduli. -/
lemma modEq_mul_of_coprime {a b m1 m2 : ℕ} (hcop : Nat.Coprime m1 m2)
    (h1 : a ≡ b [MOD m1]) (h2 : a ≡ b [MOD m2]) : a ≡ b [MOD m1 * m2] :=
  (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩

/-- Product congruence from pairwise coprime moduli. -/
lemma modEq_prod_of_pairwise_coprime {k : ℕ} {m : Fin k → ℕ} {a b : ℕ}
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (m i) (m j)) (h : ∀ i, a ≡ b [MOD m i]) :
    a ≡ b [MOD ∏ i, m i] := by
  induction k with
  | zero => exact Nat.modEq_one
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    have hcop' : ∀ i j : Fin k, i ≠ j → Nat.Coprime (m i.castSucc) (m j.castSucc) :=
      fun i j hij => hcop _ _ (fun heq => hij (Fin.castSucc_injective k heq))
    have h1 := ih hcop' (fun i => h i.castSucc)
    have hcopP : Nat.Coprime (∏ i : Fin k, m i.castSucc) (m (Fin.last k)) :=
      Nat.Coprime.prod_left fun i _ => hcop i.castSucc (Fin.last k) (Fin.castSucc_ne_last i)
    exact modEq_mul_of_coprime hcopP h1 (h (Fin.last k))

/-- Coprimality from residue `1` modulo `m`. -/
lemma coprime_of_mod_eq_one {a m : ℕ} (h : a % m = 1) : Nat.Coprime a m := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, h, Nat.gcd_one_left]

/-! ## Section 2: Recursive Parameter Construction (Paper Section 3, Lemma 3.1 & 3.2) -/

/-- Recursive prefix of length `m` for the parameters `(κ_j, d_j)`. -/
structure ParamPrefix (q : ℕ) (m : ℕ) where
  κ : Fin m → ℕ
  d : Fin m → ℕ
  hκ_ge : ∀ i, 6 ≤ κ i
  hκ_mod3 : ∀ i, κ i % 3 = 0
  hκ_modM5 : ∀ i, κ i ≡ 1 [MOD (150 * q - 5)]
  hd_def : ∀ i, d i = 30 * q * (κ i - 1) + 1
  hgrow : ∀ i : Fin m,
    10 * q * (if h : 0 < i.1 then 5 * d ⟨i.1 - 1, by omega⟩ else 1) < 5 * d i
  hcompat : ∀ i j : Fin m, i < j → κ i * d j ≡ 1 [MOD d i]

namespace ParamPrefix

lemma hd_pos {q m : ℕ} (P : ParamPrefix q m) (i : Fin m) : 0 < P.d i := by
  have := P.hd_def i; omega

lemma hd_ge {q m : ℕ} (hq : 4 ≤ q) (P : ParamPrefix q m) (i : Fin m) : 601 ≤ P.d i := by
  have h1 := P.hd_def i
  have h2 := P.hκ_ge i
  have h3 : 30 * 4 * 5 ≤ 30 * q * (P.κ i - 1) := by
    have : 5 ≤ P.κ i - 1 := by omega
    have : 30 * 4 ≤ 30 * q := by omega
    nlinarith
  omega

lemma hd_mod15 {q m : ℕ} (P : ParamPrefix q m) (i : Fin m) : P.d i % 15 = 1 := by
  have h := P.hd_def i
  have : P.d i = 15 * (2 * q * (P.κ i - 1)) + 1 := by rw [h]; ring
  omega

lemma hd_mod3 {q m : ℕ} (P : ParamPrefix q m) (i : Fin m) : P.d i % 3 = 1 := by
  have := P.hd_mod15 i; omega

lemma hd_mod5 {q m : ℕ} (P : ParamPrefix q m) (i : Fin m) : P.d i % 5 = 1 := by
  have := P.hd_mod15 i; omega

lemma hκ_mod5 {q m : ℕ} (P : ParamPrefix q m) (i : Fin m) : P.κ i % 5 = 1 := by
  have h5 : 5 ∣ (150 * q - 5) := ⟨30 * q - 1, by omega⟩
  have h := (P.hκ_modM5 i).of_dvd h5
  simpa [Nat.ModEq] using h

lemma hκ_mod15 {q m : ℕ} (P : ParamPrefix q m) (i : Fin m) : P.κ i % 15 = 6 := by
  have h3 := P.hκ_mod3 i
  have h5 := P.hκ_mod5 i
  omega

lemma hd_coprime_D {q m : ℕ} (P : ParamPrefix q m) (i : Fin m) :
    Nat.Coprime (P.d i) (30 * q) := by
  rw [P.hd_def i, Nat.coprime_comm]
  simp

lemma hd_coprime_3 {q m : ℕ} (P : ParamPrefix q m) (i : Fin m) :
    Nat.Coprime (P.d i) 3 :=
  coprime_of_mod_eq_one (P.hd_mod3 i)

lemma hd_coprime_5 {q m : ℕ} (P : ParamPrefix q m) (i : Fin m) :
    Nat.Coprime (P.d i) 5 :=
  coprime_of_mod_eq_one (P.hd_mod5 i)

lemma hd_coprime_q {q m : ℕ} (P : ParamPrefix q m) (i : Fin m) :
    Nat.Coprime (P.d i) q :=
  (P.hd_coprime_D i).coprime_dvd_right ⟨30, by ring⟩

lemma hd_modEq_M5 {q m : ℕ} (hq : 4 ≤ q) (P : ParamPrefix q m) (i : Fin m) :
    P.d i ≡ 1 [MOD (150 * q - 5)] := by
  have hκ := P.hκ_modM5 i
  have h1 : 1 ≤ P.κ i := by have := P.hκ_ge i; omega
  have hlt : 1 < 150 * q - 5 := by omega
  rw [Nat.ModEq, Nat.mod_eq_of_lt hlt] at hκ
  have hdiv := Nat.div_add_mod (P.κ i) (150 * q - 5)
  rw [hκ] at hdiv
  have hsub : P.κ i - 1 = (150 * q - 5) * (P.κ i / (150 * q - 5)) := by omega
  have hd := P.hd_def i
  rw [hsub] at hd
  rw [hd, Nat.ModEq]
  have : 30 * q * ((150 * q - 5) * (P.κ i / (150 * q - 5))) + 1 =
      (150 * q - 5) * (30 * q * (P.κ i / (150 * q - 5))) + 1 := by ring
  rw [this, Nat.mul_add_mod]

lemma hd_coprime_M5 {q m : ℕ} (hq : 4 ≤ q) (P : ParamPrefix q m) (i : Fin m) :
    Nat.Coprime (P.d i) (150 * q - 5) := by
  have h := P.hd_modEq_M5 hq i
  have hgt : 1 < 150 * q - 5 := by omega
  rw [Nat.ModEq, Nat.mod_eq_of_lt hgt] at h
  exact coprime_of_mod_eq_one h

lemma hκ_coprime_d {q m : ℕ} (hq : 4 ≤ q) (P : ParamPrefix q m) (i : Fin m) :
    Nat.Coprime (P.κ i) (P.d i) := by
  have hκ := P.hκ_modM5 i
  have hdvd5 : (30 * q - 1) ∣ (150 * q - 5) := ⟨5, by omega⟩
  have hκD1 : P.κ i ≡ 1 [MOD (30 * q - 1)] := hκ.of_dvd hdvd5
  have hd := P.hd_def i
  have hge := P.hκ_ge i
  have hmul : 30 * q * (P.κ i - 1) + 30 * q = 30 * q * P.κ i := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
  have hsum : P.d i + (30 * q - 1) = 30 * q * P.κ i := by
    rw [hd]; omega
  refine Nat.coprime_of_dvd' fun p hp hpκ hpd => ?_
  have hpD1 : p ∣ (30 * q - 1) := by
    have hpprod : p ∣ 30 * q * P.κ i := dvd_mul_of_dvd_right hpκ _
    rw [← hsum] at hpprod
    exact (Nat.dvd_add_right hpd).mp hpprod
  have h1 : P.κ i ≡ 1 [MOD p] := hκD1.of_dvd hpD1
  have h0 : P.κ i ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpκ
  have h01 : 0 ≡ 1 [MOD p] := h0.symm.trans h1
  rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt hp.one_lt] at h01
  omega

lemma hd_pairwise_coprime {q m : ℕ} (P : ParamPrefix q m) :
    ∀ i j : Fin m, i ≠ j → Nat.Coprime (P.d i) (P.d j) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · have hgt : j < i := lt_of_le_of_ne (le_of_not_gt hlt) hij.symm
    exact (this j i hij.symm hgt).symm
  have hc := P.hcompat i j hlt
  refine Nat.coprime_of_dvd' fun p hp hpi hpj => ?_
  have h1 : P.κ i * P.d j ≡ 1 [MOD p] := hc.of_dvd hpi
  have h0 : P.κ i * P.d j ≡ 0 [MOD p] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hpj _)
  have h01 : 0 ≡ 1 [MOD p] := h0.symm.trans h1
  rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt hp.one_lt] at h01
  omega

lemma ha_lt_of_lt {q m : ℕ} (hq : 4 ≤ q) (P : ParamPrefix q m) {i j : Fin m} (hij : i < j) :
    10 * q * (5 * P.d i) < 5 * P.d j := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hij
  induction k generalizing j with
  | zero =>
    have hgt := P.hgrow j
    have hjpos : 0 < j.1 := by omega
    rw [dite_eq_left hjpos] at hgt
    have heq : (⟨j.1 - 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
    rwa [heq] at hgt
  | succ k ih =>
    let j' : Fin m := ⟨j.1 - 1, by omega⟩
    have hj' : i < j' := by show i.1 < j.1 - 1; omega
    have h1 := ih hj' (by show j'.1 = i.1 + k + 1; dsimp [j']; omega)
    have hgt := P.hgrow j
    have hjpos : 0 < j.1 := by omega
    rw [dite_eq_left hjpos] at hgt
    have hstep : 5 * P.d j' < 5 * P.d j := by
      have : 1 ≤ 10 * q := by omega
      have hgt' : 10 * q * (5 * P.d j') < 5 * P.d j := hgt
      have hpos : 0 < 5 * P.d j' := by have := P.hd_pos j'; omega
      nlinarith
    exact lt_trans h1 hstep

/-- Extending a parameter prefix by one step using CRT. -/
lemma extend {q m : ℕ} (hq : 4 ≤ q) (P : ParamPrefix q m) : Nonempty (ParamPrefix q (m + 1)) := by
  let M5 : ℕ := 150 * q - 5
  let moduli : Fin (m + 2) → ℕ := fun idx =>
    if h0 : idx.1 = 0 then 3
    else if h1 : idx.1 = 1 then M5
    else P.d ⟨idx.1 - 2, by omega⟩
  have hmod_pos : ∀ idx, 0 < moduli idx := by
    intro idx
    dsimp only [moduli]
    split_ifs
    · omega
    · dsimp only [M5]; omega
    · exact P.hd_pos _
  have hcop_3_M5 : Nat.Coprime 3 M5 := by
    rw [Nat.coprime_comm]
    exact coprime_of_mod_eq_one (by dsimp only [M5]; omega)
  have hmod_cop : ∀ i j, i ≠ j → Nat.Coprime (moduli i) (moduli j) := by
    intro i j hij
    dsimp only [moduli]
    split_ifs with hi0 hj0 hj1 hi1 hj0' hj1' hi1' hj0''
    · exact absurd (Fin.ext (by omega)) hij
    · exact hcop_3_M5
    · exact (P.hd_coprime_3 _).symm
    · exact hcop_3_M5.symm
    · exact absurd (Fin.ext (by omega)) hij
    · exact (P.hd_coprime_M5 hq _).symm
    · exact P.hd_coprime_3 _
    · exact P.hd_coprime_M5 hq _
    · exact P.hd_pairwise_coprime _ _ (fun heq => hij (Fin.ext (by
        have := congrArg Fin.val heq; dsimp at this; omega)))
  let target : Fin (m + 2) → ℕ := fun idx =>
    if h0 : idx.1 = 0 then 0
    else if h1 : idx.1 = 1 then 1
    else
      let i : Fin m := ⟨idx.1 - 2, by omega⟩
      have : NeZero (P.d i) := ⟨by have := P.hd_pos i; omega⟩
      let inv : ZMod (P.d i) := ((P.κ i * (30 * q) : ℕ) : ZMod (P.d i))⁻¹
      (inv * ((1 + P.κ i * (30 * q - 1) : ℕ) : ZMod (P.d i))).val
  let prevA : ℕ := if h : 0 < m then 5 * P.d ⟨m - 1, by omega⟩ else 1
  let B : ℕ := 6 + 10 * q * prevA
  obtain ⟨κnew, hκnew_gt, hκnew_crt⟩ := exists_crt_gt moduli target hmod_pos hmod_cop B
  let dnew : ℕ := 30 * q * (κnew - 1) + 1
  refine ⟨{
    κ := Fin.snoc P.κ κnew
    d := Fin.snoc P.d dnew
    hκ_ge := fun i => Fin.lastCases (by simp only [Fin.snoc_last]; omega)
      (fun j => by simpa only [Fin.snoc_castSucc] using P.hκ_ge j) i
    hκ_mod3 := fun i => Fin.lastCases (by
      simp only [Fin.snoc_last]
      have h := hκnew_crt ⟨0, by omega⟩
      simpa only [moduli, target, ↓reduceDIte, Nat.ModEq] using h)
      (fun j => by simpa only [Fin.snoc_castSucc] using P.hκ_mod3 j) i
    hκ_modM5 := fun i => Fin.lastCases (by
      simp only [Fin.snoc_last]
      have h := hκnew_crt ⟨1, by omega⟩
      simpa only [moduli, target, show (1 : ℕ) ≠ 0 by omega, ↓reduceDIte] using h)
      (fun j => by simpa only [Fin.snoc_castSucc] using P.hκ_modM5 j) i
    hd_def := fun i => Fin.lastCases (by simp only [Fin.snoc_last]; rfl)
      (fun j => by simpa only [Fin.snoc_castSucc] using P.hd_def j) i
    hgrow := fun i => Fin.lastCases (by
      simp only [Fin.snoc_last, Fin.val_last]
      have hsub : (if h : 0 < m then
          5 * Fin.snoc (α := fun _ => ℕ) P.d dnew (⟨m - 1, by omega⟩ : Fin (m + 1)) else 1) =
          prevA := by
        dsimp only [prevA]
        by_cases hm : 0 < m
        · simp only [hm, ↓reduceDIte]
          have hcast : (⟨m - 1, by omega⟩ : Fin (m + 1)) =
              (⟨m - 1, by omega⟩ : Fin m).castSucc := Fin.ext rfl
          rw [hcast, Fin.snoc_castSucc]
        · simp only [hm, ↓reduceDIte]
      rw [hsub]
      dsimp only [dnew]
      have h1 : 10 * q * prevA + 5 ≤ κnew - 1 := by dsimp only [B] at hκnew_gt; omega
      have h2 : 1 ≤ 30 * q := by omega
      nlinarith)
      (fun j => by
        simp only [Fin.snoc_castSucc]
        have h := P.hgrow j
        by_cases hj : 0 < j.1
        · simp only [Fin.val_castSucc, hj, ↓reduceDIte] at h ⊢
          have hcast : (⟨j.1 - 1, by omega⟩ : Fin (m + 1)) =
              (⟨j.1 - 1, by omega⟩ : Fin m).castSucc := Fin.ext rfl
          rw [hcast, Fin.snoc_castSucc]
          exact h
        · simpa only [Fin.val_castSucc, hj, ↓reduceDIte] using h) i
    hcompat := fun i j => by
      refine Fin.lastCases ?_ ?_ j
      · intro hij'
        have hi_lt : i.1 < m := hij'
        let i' : Fin m := ⟨i.1, hi_lt⟩
        have hi_eq : i = i'.castSucc := Fin.ext rfl
        rw [hi_eq]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have hcrt := hκnew_crt ⟨i'.1 + 2, by omega⟩
        have hmod_eq : moduli ⟨i'.1 + 2, by omega⟩ = P.d i' := by
          dsimp only [moduli]
          have hne0 : i'.1 + 2 ≠ 0 := by omega
          have hne1 : i'.1 + 2 ≠ 1 := by omega
          simp only [hne0, hne1, ↓reduceDIte]
          rfl
        have htar_eq : target ⟨i'.1 + 2, by omega⟩ =
            (((P.κ i' * (30 * q) : ℕ) : ZMod (P.d i'))⁻¹ *
              ((1 + P.κ i' * (30 * q - 1) : ℕ) : ZMod (P.d i'))).val := by
          dsimp only [target]
          have hne0 : i'.1 + 2 ≠ 0 := by omega
          have hne1 : i'.1 + 2 ≠ 1 := by omega
          simp only [hne0, hne1, ↓reduceDIte]
          have hfin : (⟨i'.1 + 2 - 2, by omega⟩ : Fin m) = i' := Fin.ext (by dsimp; omega)
          simp only [hfin]
        rw [hmod_eq, htar_eq] at hcrt
        have : NeZero (P.d i') := ⟨by have := P.hd_pos i'; omega⟩
        rw [← ZMod.natCast_eq_natCast_iff] at hcrt ⊢
        rw [ZMod.natCast_zmod_val] at hcrt
        have hcop_prod : Nat.Coprime (P.κ i' * (30 * q)) (P.d i') :=
          Nat.Coprime.mul_left (P.hκ_coprime_d hq i') (P.hd_coprime_D i').symm
        have hmul_inv : ((P.κ i' * (30 * q) : ℕ) : ZMod (P.d i')) *
            ((P.κ i' * (30 * q) : ℕ) : ZMod (P.d i'))⁻¹ = 1 :=
          zmod_mul_inv_of_coprime hcop_prod
        have hκ_ge1 : 1 ≤ κnew := by omega
        have hd_cast : (dnew : ZMod (P.d i')) =
            ((30 * q : ℕ) : ZMod (P.d i')) * ((κnew : ZMod (P.d i')) - 1) + 1 := by
          dsimp only [dnew]
          push_cast [Nat.cast_sub hκ_ge1]
          rfl
        have hD_ge1 : 1 ≤ 30 * q := by omega
        push_cast
        rw [hd_cast]
        calc
          (P.κ i' : ZMod (P.d i')) *
              (((30 * q : ℕ) : ZMod (P.d i')) * ((κnew : ZMod (P.d i')) - 1) + 1)
            = ((P.κ i' * (30 * q) : ℕ) : ZMod (P.d i')) * (κnew : ZMod (P.d i')) -
              (P.κ i' : ZMod (P.d i')) * ((30 * q - 1 : ℕ) : ZMod (P.d i')) := by
                push_cast [Nat.cast_sub hD_ge1]; ring
          _ = ((P.κ i' * (30 * q) : ℕ) : ZMod (P.d i')) *
              (((P.κ i' * (30 * q) : ℕ) : ZMod (P.d i'))⁻¹ *
                ((1 + P.κ i' * (30 * q - 1) : ℕ) : ZMod (P.d i'))) -
              (P.κ i' : ZMod (P.d i')) * ((30 * q - 1 : ℕ) : ZMod (P.d i')) := by rw [hcrt]
          _ = ((1 + P.κ i' * (30 * q - 1) : ℕ) : ZMod (P.d i')) -
              (P.κ i' : ZMod (P.d i')) * ((30 * q - 1 : ℕ) : ZMod (P.d i')) := by
                rw [← mul_assoc, hmul_inv, one_mul]
          _ = 1 := by push_cast; ring
      · intro j' hij'
        have hi_lt : i.1 < m := lt_trans hij' j'.2
        let i' : Fin m := ⟨i.1, hi_lt⟩
        have hi_eq : i = i'.castSucc := Fin.ext rfl
        rw [hi_eq]
        simp only [Fin.snoc_castSucc]
        exact P.hcompat i' j' hij'
  }⟩

/-- Existence of a parameter prefix of any length `m`. -/
lemma exists_prefix (q : ℕ) (hq : 4 ≤ q) (m : ℕ) : Nonempty (ParamPrefix q m) := by
  induction m with
  | zero =>
    exact ⟨{
      κ := Fin.elim0
      d := Fin.elim0
      hκ_ge := fun i => Fin.elim0 i
      hκ_mod3 := fun i => Fin.elim0 i
      hκ_modM5 := fun i => Fin.elim0 i
      hd_def := fun i => Fin.elim0 i
      hgrow := fun i => Fin.elim0 i
      hcompat := fun i => Fin.elim0 i
    }⟩
  | succ m ih =>
    rcases ih with ⟨P⟩
    exact P.extend hq

end ParamPrefix

/-- Complete arithmetic parameter bundle for Section 3. -/
structure Params (r : ℕ) where
  hr : 1 ≤ r
  t : ℕ
  ht : r ≤ t
  hcop_q_15 : Nat.Coprime (3 * t + 1) 15
  pref : ParamPrefix (3 * t + 1) (3 * t)
  n : ℕ
  hn_mod3 : n % 3 = 1
  hn_dvd_q : (3 * t + 1) ∣ n
  hn_mod5 : n % 5 = 4
  hn_compat : ∀ j : Fin (3 * t), pref.κ j * n + 1 ≡ 0 [MOD pref.d j]
  hn_gt : 1000 * (r + 1) * (3 * t + 1) * (3 * (5 * ∏ j : Fin (3 * t), pref.d j)) ^ 2 < n

namespace Params

def Pprod {r : ℕ} (P : Params r) : ℕ := 5 * ∏ j : Fin (3 * P.t), P.pref.d j
def L {r : ℕ} (P : Params r) : ℕ := 3 * P.Pprod
def aPos {r : ℕ} (P : Params r) (j : Fin (3 * P.t)) : ℕ := 5 * P.pref.d j

def aNat {r : ℕ} (P : Params r) (i : Fin (3 * P.t + 1)) : ℕ :=
  if h : i.1 = 0 then 1 else P.aPos ⟨i.1 - 1, by omega⟩

lemma hq_ge {r : ℕ} (P : Params r) : 4 ≤ 3 * P.t + 1 := by
  have := P.hr; have := P.ht; omega

lemma hPprod_pos {r : ℕ} (P : Params r) : 0 < P.Pprod := by
  dsimp only [Pprod]
  have : 0 < ∏ j : Fin (3 * P.t), P.pref.d j := Finset.prod_pos fun j _ => P.pref.hd_pos j
  omega

lemma hL_pos {r : ℕ} (P : Params r) : 0 < P.L := by
  dsimp only [L]; have := P.hPprod_pos; omega

lemma hL_ge {r : ℕ} (P : Params r) : 15 ≤ P.L := by
  dsimp only [L, Pprod]
  have : 1 ≤ ∏ j : Fin (3 * P.t), P.pref.d j := Finset.prod_pos fun j _ => P.pref.hd_pos j
  omega

lemma hn_gt_L {r : ℕ} (P : Params r) : 1000 * (r + 1) * (3 * P.t + 1) * P.L ^ 2 < P.n := P.hn_gt

lemma hd_dvd_Pprod {r : ℕ} (P : Params r) (j : Fin (3 * P.t)) : P.pref.d j ∣ P.Pprod :=
  dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun k => P.pref.d k) (Finset.mem_univ j)) 5

lemma haPos_dvd_Pprod {r : ℕ} (P : Params r) (j : Fin (3 * P.t)) : P.aPos j ∣ P.Pprod :=
  mul_dvd_mul_left 5 (Finset.dvd_prod_of_mem (fun k => P.pref.d k) (Finset.mem_univ j))

lemma haPos_dvd_L {r : ℕ} (P : Params r) (j : Fin (3 * P.t)) : P.aPos j ∣ P.L :=
  dvd_mul_of_dvd_right (P.haPos_dvd_Pprod j) 3

lemma haPos_le_Pprod {r : ℕ} (P : Params r) (j : Fin (3 * P.t)) : P.aPos j ≤ P.Pprod :=
  Nat.le_of_dvd P.hPprod_pos (P.haPos_dvd_Pprod j)

lemma haNat_le_Pprod {r : ℕ} (P : Params r) (i : Fin (3 * P.t + 1)) : P.aNat i ≤ P.Pprod := by
  dsimp only [aNat]
  split_ifs
  · have := P.hPprod_pos; omega
  · exact P.haPos_le_Pprod _

lemma haPos_ge {r : ℕ} (P : Params r) (j : Fin (3 * P.t)) : 3005 ≤ P.aPos j := by
  dsimp only [aPos]; have := P.pref.hd_ge P.hq_ge j; omega

lemma haPos_mod3 {r : ℕ} (P : Params r) (j : Fin (3 * P.t)) : P.aPos j % 3 = 2 := by
  dsimp only [aPos]; have := P.pref.hd_mod3 j; omega

lemma hκ_lt_aPos {r : ℕ} (P : Params r) (j : Fin (3 * P.t)) :
    4 * (3 * P.t + 1) * P.pref.κ j < P.aPos j := by
  dsimp only [aPos]
  have hd := P.pref.hd_def j
  have hκ := P.pref.hκ_ge j
  have hq := P.hq_ge
  have h1 : 150 * (3 * P.t + 1) * (P.pref.κ j - 1) + 5 = 5 * P.pref.d j := by rw [hd]; ring
  have h2 : 4 * P.pref.κ j ≤ 150 * (P.pref.κ j - 1) := by omega
  nlinarith

lemma hn_pos {r : ℕ} (P : Params r) : 0 < P.n := by
  have := P.hn_gt; omega

instance instNeZeroN {r : ℕ} (P : Params r) : NeZero P.n := ⟨by have := P.hn_pos; omega⟩

lemma hq_lt_n {r : ℕ} (P : Params r) : 3 * P.t + 1 < P.n := by
  have hgt := P.hn_gt_L
  have hL := P.hL_ge
  have hL2 : 1 ≤ P.L ^ 2 := by nlinarith
  have h1 : 1000 * (r + 1) * (3 * P.t + 1) ≤ 1000 * (r + 1) * (3 * P.t + 1) * P.L ^ 2 :=
    Nat.le_mul_of_pos_right _ (by omega)
  have h2 : 3 * P.t + 1 ≤ 1000 * (r + 1) * (3 * P.t + 1) := by nlinarith
  omega

lemma hcompat_aPos {r : ℕ} (P : Params r) (j : Fin (3 * P.t)) :
    P.aPos j ∣ (P.pref.κ j * P.n + 1) := by
  dsimp only [aPos]
  have h5 : P.pref.κ j * P.n + 1 ≡ 0 [MOD 5] := by
    have hκ5 := P.pref.hκ_mod5 j
    have hn5 := P.hn_mod5
    rw [Nat.ModEq, Nat.add_mod, Nat.mul_mod, hκ5, hn5]
  have hd : P.pref.κ j * P.n + 1 ≡ 0 [MOD P.pref.d j] := P.hn_compat j
  exact Nat.modEq_zero_iff_dvd.mp (modEq_mul_of_coprime (P.pref.hd_coprime_5 j).symm h5 hd)

lemma haPos_coprime_n {r : ℕ} (P : Params r) (j : Fin (3 * P.t)) :
    Nat.Coprime (P.aPos j) P.n := by
  have hdvd := P.hcompat_aPos j
  refine Nat.coprime_of_dvd' fun p hp hpa hpn => ?_
  have hp1 : p ∣ P.pref.κ j * P.n + 1 := dvd_trans hpa hdvd
  have hp2 : p ∣ P.pref.κ j * P.n := dvd_mul_of_dvd_right hpn _
  have hp3 : p ∣ 1 := (Nat.dvd_add_right hp2).mp hp1
  exact absurd (Nat.le_of_dvd (by omega) hp3) (by have := hp.two_le; omega)

lemma haNat_coprime_n {r : ℕ} (P : Params r) (i : Fin (3 * P.t + 1)) :
    Nat.Coprime (P.aNat i) P.n := by
  dsimp only [aNat]
  split_ifs
  · exact Nat.coprime_one_left _
  · exact P.haPos_coprime_n _

/-- Unit in `(ZMod P.n)ˣ` corresponding to `a_i`. -/
def aUnit {r : ℕ} (P : Params r) (i : Fin (3 * P.t + 1)) : (ZMod P.n)ˣ :=
  ZMod.unitOfCoprime (P.aNat i) (P.haNat_coprime_n i)

lemma aUnit_coe {r : ℕ} (P : Params r) (i : Fin (3 * P.t + 1)) :
    ((P.aUnit i : (ZMod P.n)ˣ) : ZMod P.n) = (P.aNat i : ZMod P.n) :=
  ZMod.coe_unitOfCoprime _ _

lemma aUnit_inv_mul_self {r : ℕ} (P : Params r) (i : Fin (3 * P.t + 1)) :
    ((((P.aUnit i)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n)) * (P.aNat i : ZMod P.n) = 1 := by
  rw [← P.aUnit_coe i, ← Units.val_mul, inv_mul_cancel, Units.val_one]

/-- The coordinate `e_j(s) = (κ_j * s) % a_j` (Section 4). -/
def e {r : ℕ} (P : Params r) (j : Fin (3 * P.t)) (s : ℕ) : ℕ :=
  (P.pref.κ j * s) % P.aPos j

lemma e_lt {r : ℕ} (P : Params r) (j : Fin (3 * P.t)) (s : ℕ) : P.e j s < P.aPos j :=
  Nat.mod_lt _ (by have := P.haPos_ge j; omega)

/-- Equation (25): exact formula for `[(a_j)⁻¹ * s]_n` when `0 < s < n`. -/
lemma inv_aPos_mul_val {r : ℕ} (P : Params r) (j : Fin (3 * P.t)) {s : ℕ}
    (_hs0 : 0 < s) (hsn : s < P.n) :
    P.aPos j ∣ (s + P.e j s * P.n) ∧
      ((((P.aUnit ⟨j.1 + 1, by omega⟩)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) * (s : ZMod P.n)).val =
        (s + P.e j s * P.n) / P.aPos j := by
  have hdvd : P.aPos j ∣ (s + P.e j s * P.n) := by
    have h1 : P.e j s ≡ P.pref.κ j * s [MOD P.aPos j] := Nat.mod_modEq _ _
    have h2 : s + P.e j s * P.n ≡ s + P.pref.κ j * s * P.n [MOD P.aPos j] :=
      Nat.ModEq.add_left s (h1.mul_right P.n)
    have h3 : s + P.pref.κ j * s * P.n = s * (P.pref.κ j * P.n + 1) := by ring
    have h4 : P.aPos j ∣ s * (P.pref.κ j * P.n + 1) := dvd_mul_of_dvd_right (P.hcompat_aPos j) s
    exact Nat.modEq_zero_iff_dvd.mp (h2.trans (by rw [h3]; exact Nat.modEq_zero_iff_dvd.mpr h4))
  refine ⟨hdvd, ?_⟩
  let v : ℕ := (s + P.e j s * P.n) / P.aPos j
  have hv_mul : P.aPos j * v = s + P.e j s * P.n := Nat.mul_div_cancel' hdvd
  have hv_lt : v < P.n := by
    have he : P.e j s + 1 ≤ P.aPos j := P.e_lt j s
    have hmul : P.aPos j * v < P.aPos j * P.n := by
      rw [hv_mul]
      have : P.e j s * P.n + P.n ≤ P.aPos j * P.n := by
        rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right P.n he
      omega
    exact Nat.lt_of_mul_lt_mul_left hmul
  have ha_eq : P.aNat ⟨j.1 + 1, by omega⟩ = P.aPos j := by
    dsimp only [aNat]
    have hne : j.1 + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceDIte]
    rfl
  have hzmod : ((((P.aUnit ⟨j.1 + 1, by omega⟩)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) * (s : ZMod P.n)) =
      (v : ZMod P.n) := by
    have hcast : ((P.aPos j : ZMod P.n) * (v : ZMod P.n)) = (s : ZMod P.n) := by
      have h1 : ((P.aPos j * v : ℕ) : ZMod P.n) = ((s + P.e j s * P.n : ℕ) : ZMod P.n) := by
        rw [hv_mul]
      push_cast at h1
      simpa using h1
    calc
      ((((P.aUnit ⟨j.1 + 1, by omega⟩)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) * (s : ZMod P.n))
        = ((((P.aUnit ⟨j.1 + 1, by omega⟩)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) *
            ((P.aPos j : ZMod P.n) * (v : ZMod P.n))) := by rw [← hcast]
      _ = (((((P.aUnit ⟨j.1 + 1, by omega⟩)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) *
            (P.aNat ⟨j.1 + 1, by omega⟩ : ZMod P.n))) * (v : ZMod P.n) := by
              rw [ha_eq, mul_assoc]
      _ = (v : ZMod P.n) := by rw [P.aUnit_inv_mul_self, one_mul]
  rw [hzmod, ZMod.val_natCast, Nat.mod_eq_of_lt hv_lt]

/-- Lemma 3.2: Short compatible ratios `0 < [a_i * a_j⁻¹]_n < n / q` and `≡ 2 (mod 3)`. -/
lemma ratio_short_and_mod3 {r : ℕ} (P : Params r) (i j : Fin (3 * P.t + 1)) (hij : i ≠ j) :
    let u := ((P.aUnit i : ZMod P.n) * (((P.aUnit j)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n)).val
    0 < u ∧ (3 * P.t + 1) * u < P.n ∧ u % 3 = 2 := by
  have hq := P.hq_ge
  have hL := P.hL_ge
  have hgt := P.hn_gt_L
  have hPprod_lt_L : P.Pprod < P.L := by dsimp only [L]; have := P.hPprod_pos; omega
  have hPprod_le_L2 : P.Pprod ≤ P.L ^ 2 := by
    have : P.L ≤ P.L * P.L := Nat.le_mul_of_pos_right P.L P.hL_pos
    rw [sq]; omega
  have h4qa : 4 * (3 * P.t + 1) * P.aNat i < P.n := by
    have h1 : P.aNat i ≤ P.L ^ 2 := le_trans (P.haNat_le_Pprod i) hPprod_le_L2
    have h2 : 4 * (3 * P.t + 1) * P.aNat i ≤ 4 * (3 * P.t + 1) * P.L ^ 2 :=
      Nat.mul_le_mul_left _ h1
    have h3 : 4 ≤ 1000 * (r + 1) := by omega
    have h4 : 4 * (3 * P.t + 1) * P.L ^ 2 ≤ 1000 * (r + 1) * (3 * P.t + 1) * P.L ^ 2 := by
      have := Nat.mul_le_mul_right ((3 * P.t + 1) * P.L ^ 2) h3
      simpa [mul_assoc] using this
    omega
  have ha_lt_n : P.aNat i < P.n := by
    have : P.aNat i ≤ 4 * (3 * P.t + 1) * P.aNat i :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  have ha_pos : 0 < P.aNat i := by
    dsimp only [aNat]
    split_ifs with hi0
    · omega
    · have := P.haPos_ge ⟨i.1 - 1, by omega⟩; omega
  by_cases hj0 : j.1 = 0
  · have hi_ne0 : i.1 ≠ 0 := fun h => hij (Fin.ext (by omega))
    let i' : Fin (3 * P.t) := ⟨i.1 - 1, by omega⟩
    have ha_j : P.aNat j = 1 := by simp [aNat, hj0]
    have hinv_j : (((P.aUnit j)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) = 1 := by
      have h2 := P.aUnit_inv_mul_self j
      rw [ha_j, Nat.cast_one, mul_one] at h2
      exact h2
    have ha_i : P.aNat i = P.aPos i' := by simp [aNat, hi_ne0, i']
    have hval : ((P.aUnit i : ZMod P.n) * (((P.aUnit j)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n)).val =
        P.aPos i' := by
      rw [hinv_j, mul_one, P.aUnit_coe, ha_i, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by rw [← ha_i]; exact ha_lt_n)]
    dsimp only
    rw [hval]
    refine ⟨by have := P.haPos_ge i'; omega, ?_, P.haPos_mod3 i'⟩
    rw [← ha_i]
    have : (3 * P.t + 1) * P.aNat i ≤ 4 * (3 * P.t + 1) * P.aNat i :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · let j' : Fin (3 * P.t) := ⟨j.1 - 1, by omega⟩
    have hj_mk : j = ⟨j'.1 + 1, by omega⟩ := Fin.ext (by dsimp [j']; omega)
    have hcomm : ((P.aUnit i : ZMod P.n) * (((P.aUnit j)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n)).val =
        ((((P.aUnit ⟨j'.1 + 1, by omega⟩)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) *
          (P.aNat i : ZMod P.n)).val := by
      rw [mul_comm, P.aUnit_coe, ← hj_mk]
    obtain ⟨hdvd, hval⟩ := P.inv_aPos_mul_val j' ha_pos ha_lt_n
    dsimp only
    rw [hcomm, hval]
    let ℓ : ℕ := P.e j' (P.aNat i)
    let R : ℕ := (P.aNat i + ℓ * P.n) / P.aPos j'
    have hR_mul : P.aPos j' * R = P.aNat i + ℓ * P.n := Nat.mul_div_cancel' hdvd
    have hR_pos : 0 < R := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at hR_mul
      omega
    have hkey : 4 * (3 * P.t + 1) * ℓ < P.aPos j' ∧ (P.aNat i + ℓ) % 3 = 1 := by
      by_cases hi0 : i.1 = 0
      · have hai : P.aNat i = 1 := by simp [aNat, hi0]
        have hℓ_eq : ℓ = P.pref.κ j' := by
          dsimp only [ℓ, e]
          rw [hai, mul_one, Nat.mod_eq_of_lt]
          have h1 := P.hκ_lt_aPos j'
          have h2 : P.pref.κ j' ≤ 4 * (3 * P.t + 1) * P.pref.κ j' :=
            Nat.le_mul_of_pos_left _ (by omega)
          omega
        rw [hai, hℓ_eq]
        refine ⟨P.hκ_lt_aPos j', ?_⟩
        have := P.pref.hκ_mod3 j'
        omega
      · let i' : Fin (3 * P.t) := ⟨i.1 - 1, by omega⟩
        have hai : P.aNat i = P.aPos i' := by simp [aNat, hi0, i']
        have hne' : i' ≠ j' := fun h => hij (Fin.ext (by
          have := congrArg Fin.val h; dsimp [i', j'] at this; omega))
        rcases lt_or_gt_of_ne hne' with hlt | hgt'
        · let M : ℕ := 150 * (3 * P.t + 1)
          have ha_i_def : P.aPos i' = M * (P.pref.κ i' - 1) + 5 := by
            have := P.pref.hd_def i'; dsimp only [aPos, M]; rw [this]; ring
          have ha_j_def : P.aPos j' = M * (P.pref.κ j' - 1) + 5 := by
            have := P.pref.hd_def j'; dsimp only [aPos, M]; rw [this]; ring
          have hκi_ge : 1 ≤ P.pref.κ i' := by have := P.pref.hκ_ge i'; omega
          have hκj_ge : 1 ≤ P.pref.κ j' := by have := P.pref.hκ_ge j'; omega
          let rem : ℕ := (P.pref.κ i' - 1) * (M - 5) + 5 * P.pref.κ j'
          have hdecomp : P.pref.κ j' * P.aPos i' = (P.pref.κ i' - 1) * P.aPos j' + rem := by
            have hM_ge : 5 ≤ M := by dsimp [M]; omega
            zify [hκi_ge, hκj_ge, hM_ge] at ha_i_def ha_j_def ⊢
            dsimp only [rem]
            zify [hκi_ge, hM_ge]
            rw [ha_i_def, ha_j_def]
            ring
          have hM_rem : M * rem = 5 * P.aPos j' + (M - 5) * P.aPos i' := by
            have hM_ge : 5 ≤ M := by dsimp [M]; omega
            zify [hκi_ge, hκj_ge, hM_ge] at ha_i_def ha_j_def ⊢
            dsimp only [rem]
            zify [hκi_ge, hM_ge]
            rw [ha_i_def, ha_j_def]
            ring
          have hgrow_ij : 10 * (3 * P.t + 1) * P.aPos i' < P.aPos j' :=
            P.pref.ha_lt_of_lt hq hlt
          have hrem_bound : 4 * (3 * P.t + 1) * rem < P.aPos j' := by
            have hle1 : (M - 5) * P.aPos i' ≤ M * P.aPos i' :=
              Nat.mul_le_mul_right _ (Nat.sub_le M 5)
            have hle2 : 10 * (4 * (3 * P.t + 1) * (M * rem)) ≤
                200 * (3 * P.t + 1) * P.aPos j' + 40 * (3 * P.t + 1) * M * P.aPos i' := by
              rw [hM_rem]
              have hmul := Nat.mul_le_mul_left (40 * (3 * P.t + 1)) hle1
              linarith
            have hlt3 : 40 * (3 * P.t + 1) * M * P.aPos i' < 4 * M * P.aPos j' := by
              have hM_pos : 0 < 4 * M := by dsimp [M]; omega
              have hmul := Nat.mul_lt_mul_of_pos_left hgrow_ij hM_pos
              have hl : 4 * M * (10 * (3 * P.t + 1) * P.aPos i') =
                  40 * (3 * P.t + 1) * M * P.aPos i' := by ring
              linarith
            have hlt4 : 200 * (3 * P.t + 1) * P.aPos j' + 4 * M * P.aPos j' <
                10 * M * P.aPos j' := by
              have ha_posj : 0 < P.aPos j' := by have := P.haPos_ge j'; omega
              have hc : 200 * (3 * P.t + 1) + 4 * M < 10 * M := by dsimp [M]; omega
              have hmul := Nat.mul_lt_mul_of_pos_right hc ha_posj
              linarith
            have h2 : 10 * M * (4 * (3 * P.t + 1) * rem) < 10 * M * P.aPos j' := by
              have heq : 10 * M * (4 * (3 * P.t + 1) * rem) =
                  10 * (4 * (3 * P.t + 1) * (M * rem)) := by ring
              linarith
            exact Nat.lt_of_mul_lt_mul_left h2
          have hrem_lt : rem < P.aPos j' := by
            have : rem ≤ 4 * (3 * P.t + 1) * rem := Nat.le_mul_of_pos_left _ (by omega)
            omega
          have hℓ_eq : ℓ = rem := by
            dsimp only [ℓ, e]
            rw [hai, hdecomp, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
          rw [hai, hℓ_eq]
          refine ⟨hrem_bound, ?_⟩
          have h1 := P.haPos_mod3 i'
          have h2 := P.haPos_mod3 j'
          have h3 := P.pref.hκ_mod3 i'
          have h4 := P.pref.hκ_mod3 j'
          have hmod : (P.pref.κ j' * P.aPos i') % 3 =
              ((P.pref.κ i' - 1) * P.aPos j' + rem) % 3 :=
            congrArg (· % 3) hdecomp
          have hκi_sub : (P.pref.κ i' - 1) % 3 = 2 := by omega
          have hL3 : (P.pref.κ j' * P.aPos i') % 3 = 0 := by rw [Nat.mul_mod, h4, h1]
          have hR3 : ((P.pref.κ i' - 1) * P.aPos j' + rem) % 3 = (1 + rem % 3) % 3 := by
            rw [Nat.add_mod, Nat.mul_mod, hκi_sub, h2]
          rw [hL3, hR3] at hmod
          omega
        · have hc := P.pref.hcompat j' i' hgt'
          have hc5 : P.pref.κ j' * P.aPos i' ≡ 5 [MOD P.aPos j'] := by
            dsimp only [aPos]
            have hmul := hc.mul_left' 5
            simpa [mul_left_comm, mul_assoc] using hmul
          have h5_lt : 5 < P.aPos j' := by have := P.haPos_ge j'; omega
          have hℓ_eq : ℓ = 5 := by
            dsimp only [ℓ, e]
            rw [hai]
            rw [Nat.ModEq, Nat.mod_eq_of_lt h5_lt] at hc5
            exact hc5
          rw [hai, hℓ_eq]
          refine ⟨?_, ?_⟩
          · have hd := P.pref.hd_def j'
            have hκ := P.pref.hκ_ge j'
            have h1 : P.aPos j' = 150 * (3 * P.t + 1) * (P.pref.κ j' - 1) + 5 := by
              dsimp [aPos]; rw [hd]; ring
            have h2 : 5 ≤ P.pref.κ j' - 1 := by omega
            have h3 : 150 * (3 * P.t + 1) * 5 ≤ 150 * (3 * P.t + 1) * (P.pref.κ j' - 1) :=
              Nat.mul_le_mul_left _ h2
            omega
          · have := P.haPos_mod3 i'; omega
    refine ⟨hR_pos, ?_, ?_⟩
    · have hmul : 4 * (3 * P.t + 1) * (P.aPos j' * R) < 4 * P.aPos j' * P.n := by
        rw [hR_mul]
        have h1 : 4 * (3 * P.t + 1) * ℓ * P.n < P.aPos j' * P.n :=
          Nat.mul_lt_mul_of_pos_right hkey.1 P.hn_pos
        have ha_ge1 : 1 ≤ P.aPos j' := by have := P.haPos_ge j'; omega
        have h2 : P.n ≤ P.aPos j' * P.n := Nat.le_mul_of_pos_left P.n ha_ge1
        linarith
      have hmul' : 4 * P.aPos j' * ((3 * P.t + 1) * R) < 4 * P.aPos j' * P.n := by linarith
      exact Nat.lt_of_mul_lt_mul_left hmul'
    · have hmod := congrArg (· % 3) hR_mul
      have hL3 : (P.aPos j' * R) % 3 = (2 * (R % 3)) % 3 := by
        rw [Nat.mul_mod, P.haPos_mod3 j']
      have hR3 : (P.aNat i + ℓ * P.n) % 3 = (P.aNat i + ℓ) % 3 := by
        rw [Nat.add_mod, Nat.mul_mod, P.hn_mod3, mul_one, Nat.mod_mod, ← Nat.add_mod]
      rw [hL3, hR3, hkey.2] at hmod
      change R % 3 = 2
      omega

/-- Existence of the full parameter bundle for any `r ≥ 1`. -/
lemma exists_params (r : ℕ) (hr : 1 ≤ r) : Nonempty (Params r) := by
  let t : ℕ := if 5 ∣ (3 * r + 1) then r + 1 else r
  have ht : r ≤ t := by dsimp [t]; split_ifs <;> omega
  let q : ℕ := 3 * t + 1
  have hq_ge : 4 ≤ q := by omega
  have hq_mod3 : q % 3 = 1 := by omega
  have hq_ndvd5 : ¬ 5 ∣ q := by
    dsimp only [q, t]
    split_ifs with h5
    · rcases h5 with ⟨c, hc⟩; omega
    · exact h5
  have hcop_q_3 : Nat.Coprime q 3 := coprime_of_mod_eq_one hq_mod3
  have hcop_q_5 : Nat.Coprime q 5 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr hq_ndvd5).symm
  have hcop_q_15 : Nat.Coprime q 15 := Nat.Coprime.mul_right hcop_q_3 hcop_q_5
  obtain ⟨pref⟩ := ParamPrefix.exists_prefix q hq_ge (3 * t)
  let Pprod : ℕ := 5 * ∏ j : Fin (3 * t), pref.d j
  let L : ℕ := 3 * Pprod
  let moduli : Fin (3 * t + 3) → ℕ := fun idx =>
    if h0 : idx.1 = 0 then 3
    else if h1 : idx.1 = 1 then q
    else if h2 : idx.1 = 2 then 5
    else pref.d ⟨idx.1 - 3, by omega⟩
  have hmod_pos : ∀ idx, 0 < moduli idx := by
    intro idx
    dsimp only [moduli]
    split_ifs
    · omega
    · omega
    · omega
    · exact pref.hd_pos _
  have hcop35 : Nat.Coprime 3 5 := by decide
  have hmod_cop : ∀ i j, i ≠ j → Nat.Coprime (moduli i) (moduli j) := by
    intro i j hij
    dsimp only [moduli]
    split_ifs with hi0 hj0 hj1 hj2 hi1 hj0' hj1' hj2' hi2 hj0'' hj1''
    · exact absurd (Fin.ext (by omega)) hij
    · exact hcop_q_3.symm
    · exact hcop35
    · exact (pref.hd_coprime_3 _).symm
    · exact hcop_q_3
    · exact absurd (Fin.ext (by omega)) hij
    · exact hcop_q_5
    · exact (pref.hd_coprime_q _).symm
    · exact hcop35.symm
    · exact hcop_q_5.symm
    · exact absurd (Fin.ext (by omega)) hij
    · exact (pref.hd_coprime_5 _).symm
    · exact pref.hd_coprime_3 _
    · exact pref.hd_coprime_q _
    · exact pref.hd_coprime_5 _
    · exact pref.hd_pairwise_coprime _ _ (fun heq => hij (Fin.ext (by
        have := congrArg Fin.val heq; dsimp at this; omega)))
  let target : Fin (3 * t + 3) → ℕ := fun idx =>
    if h0 : idx.1 = 0 then 1
    else if h1 : idx.1 = 1 then 0
    else if h2 : idx.1 = 2 then 4
    else
      let j : Fin (3 * t) := ⟨idx.1 - 3, by omega⟩
      have : NeZero (pref.d j) := ⟨by have := pref.hd_pos j; omega⟩
      (-((pref.κ j : ZMod (pref.d j))⁻¹)).val
  let B : ℕ := 1000 * (r + 1) * q * L ^ 2
  obtain ⟨n, hn_gt, hn_crt⟩ := exists_crt_gt moduli target hmod_pos hmod_cop B
  refine ⟨{
    hr := hr
    t := t
    ht := ht
    hcop_q_15 := hcop_q_15
    pref := pref
    n := n
    hn_mod3 := by
      have h := hn_crt ⟨0, by omega⟩
      simpa only [moduli, target, ↓reduceDIte, Nat.ModEq] using h
    hn_dvd_q := by
      have h := hn_crt ⟨1, by omega⟩
      have hne0 : (1 : ℕ) ≠ 0 := by omega
      simp only [moduli, target, hne0, ↓reduceDIte] at h
      exact Nat.modEq_zero_iff_dvd.mp h
    hn_mod5 := by
      have h := hn_crt ⟨2, by omega⟩
      have hne0 : (2 : ℕ) ≠ 0 := by omega
      have hne1 : (2 : ℕ) ≠ 1 := by omega
      simpa only [moduli, target, hne0, hne1, ↓reduceDIte, Nat.ModEq] using h
    hn_compat := fun j => by
      have h := hn_crt ⟨j.1 + 3, by omega⟩
      have hne0 : j.1 + 3 ≠ 0 := by omega
      have hne1 : j.1 + 3 ≠ 1 := by omega
      have hne2 : j.1 + 3 ≠ 2 := by omega
      have hmod_eq : moduli ⟨j.1 + 3, by omega⟩ = pref.d j := by
        dsimp only [moduli]
        simp only [hne0, hne1, hne2, ↓reduceDIte]
        rfl
      have htar_eq : target ⟨j.1 + 3, by omega⟩ = (-((pref.κ j : ZMod (pref.d j))⁻¹)).val := by
        dsimp only [target]
        simp only [hne0, hne1, hne2, ↓reduceDIte]
        have hfin : (⟨j.1 + 3 - 3, by omega⟩ : Fin (3 * t)) = j := Fin.ext (by dsimp; omega)
        simp only [hfin]
      rw [hmod_eq, htar_eq] at h
      have : NeZero (pref.d j) := ⟨by have := pref.hd_pos j; omega⟩
      rw [← ZMod.natCast_eq_natCast_iff] at h ⊢
      rw [ZMod.natCast_zmod_val] at h
      push_cast
      rw [h, mul_neg, zmod_mul_inv_of_coprime (pref.hκ_coprime_d hq_ge j), neg_add_cancel]
    hn_gt := hn_gt
  }⟩

/-! ## Section 3: Core `S` and Generic Classes `R` (Paper Section 4) -/

/-- The base allowed set `N_n` of residues modulo `n`. -/
def inN {r : ℕ} (P : Params r) (u : ZMod P.n) : Prop :=
  u.val = 1 ∨ u.val = P.n - 1 ∨ (0 < u.val ∧ u.val % 3 = 2)

instance instDecidableInN {r : ℕ} (P : Params r) (u : ZMod P.n) : Decidable (P.inN u) := by
  unfold inN; infer_instance

lemma inN_neg {r : ℕ} (P : Params r) {u : ZMod P.n} (hu : P.inN u) : P.inN (-u) := by
  have : NeZero P.n := ⟨by have := P.hn_pos; omega⟩
  have hlt := ZMod.val_lt u
  have hn3 := P.hn_mod3
  have hn_gt : 3 < P.n := by have := P.hq_lt_n; have := P.hq_ge; omega
  have hneg_val : ∀ (x : ZMod P.n), 0 < x.val → (-x).val = P.n - x.val := by
    intro x hx
    rw [ZMod.neg_val]
    have hne : x ≠ 0 := by intro h0; subst h0; simp at hx
    simp [hne]
  rcases hu with h1 | h2 | ⟨hpos, hmod⟩
  · right; left; rw [hneg_val u (by omega), h1]
  · left; rw [hneg_val u (by omega), h2]; omega
  · right; right; rw [hneg_val u hpos]; omega

/-- The core direction set `S` (equation 24). -/
def S {r : ℕ} (P : Params r) : Finset (ZMod P.n) :=
  Finset.univ.filter fun s =>
    (∀ i : Fin (3 * P.t + 1), P.inN ((((P.aUnit i)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) * s)) ∧
      s + s ≠ 0

lemma S_symm {r : ℕ} (P : Params r) : ∀ s ∈ P.S, -s ∈ P.S := by
  intro s hs
  rw [S, Finset.mem_filter] at hs ⊢
  refine ⟨Finset.mem_univ _, fun i => ?_, ?_⟩
  · rw [mul_neg]; exact P.inN_neg (hs.2.1 i)
  · intro h
    apply hs.2.2
    have : -(s + s) = 0 := by rwa [neg_add]
    exact neg_eq_zero.mp this

lemma S_no_zero {r : ℕ} (P : Params r) : (0 : ZMod P.n) ∉ P.S := by
  rw [S, Finset.mem_filter]
  rintro ⟨_, _, hne⟩
  exact hne (add_zero 0)

lemma S_no_inv {r : ℕ} (P : Params r) : ∀ s ∈ P.S, s + s ≠ 0 := by
  intro s hs
  rw [S, Finset.mem_filter] at hs
  exact hs.2.2

lemma S_has_a {r : ℕ} (P : Params r) : ∀ i : Fin (3 * P.t + 1), (P.aUnit i : ZMod P.n) ∈ P.S := by
  intro i
  have : NeZero P.n := ⟨by have := P.hn_pos; omega⟩
  rw [S, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun j => ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij
      left
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have hn_gt1 : 1 < P.n := by have := P.hq_lt_n; have := P.hq_ge; omega
      have : Fact (1 < P.n) := ⟨hn_gt1⟩
      exact ZMod.val_one P.n
    · have h := P.ratio_short_and_mod3 i j hij
      rw [mul_comm]
      exact Or.inr (Or.inr ⟨h.1, h.2.2⟩)
  · intro h
    have h2 : (2 : ZMod P.n) * (P.aUnit i : ZMod P.n) = 0 := by
      rw [two_mul]; exact h
    have h20 : (2 : ZMod P.n) = 0 := by
      have h' := congrArg (· * (((P.aUnit i)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n)) h2
      simp only [zero_mul, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at h'
      exact h'
    have hdvd : P.n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 P.n).mp (by simpa using h20)
    have hle : P.n ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    have := P.hq_lt_n; have := P.hq_ge; omega

lemma a_distinct {r : ℕ} (P : Params r) :
    ∀ i j : Fin (3 * P.t + 1), i ≠ j →
      (P.aUnit i : ZMod P.n) ≠ (P.aUnit j : ZMod P.n) ∧
      (P.aUnit i : ZMod P.n) ≠ -(P.aUnit j : ZMod P.n) := by
  intro i j hij
  have : NeZero P.n := ⟨by have := P.hn_pos; omega⟩
  have hn_gt1 : 1 < P.n := by have := P.hq_lt_n; have := P.hq_ge; omega
  have : Fact (1 < P.n) := ⟨hn_gt1⟩
  have h := P.ratio_short_and_mod3 i j hij
  constructor
  · intro heq
    have h1 : (P.aUnit i : ZMod P.n) * (((P.aUnit j)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) = 1 := by
      rw [heq, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hv := h.2.2
    rw [h1, ZMod.val_one] at hv
    omega
  · intro heq
    have h1 : (P.aUnit i : ZMod P.n) * (((P.aUnit j)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) = -1 := by
      rw [heq, neg_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hv := h.2.2
    rw [h1, ZMod.neg_val, ite_eq_right (by intro h0; exact one_ne_zero h0), ZMod.val_one] at hv
    have := P.hn_mod3
    omega

lemma cond_i {r : ℕ} (P : Params r) :
    ∀ i : Fin (3 * P.t + 1), ∀ s ∈ P.S,
      let u := ((((P.aUnit i)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) * s).val
      u = 1 ∨ u = P.n - 1 ∨ (0 < u ∧ u < P.n ∧ u % 3 = 2) := by
  intro i s hs
  have : NeZero P.n := ⟨by have := P.hn_pos; omega⟩
  rw [S, Finset.mem_filter] at hs
  rcases hs.2.1 i with h1 | h2 | ⟨hpos, hmod⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr ⟨hpos, ZMod.val_lt _, hmod⟩)

lemma cond_ii {r : ℕ} (P : Params r) :
    ∀ i j : Fin (3 * P.t + 1), i ≠ j →
      ∀ ℓ : ℕ, 4 ≤ ℓ → ℓ ≤ 3 * P.t + 1 → ℓ % 3 = 1 →
        (((ℓ : ZMod P.n) * (P.aUnit i : ZMod P.n) *
          (((P.aUnit j)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n)).val) % 3 = 2 := by
  intro i j hij ℓ _ hℓle hℓmod
  have : NeZero P.n := ⟨by have := P.hn_pos; omega⟩
  have h := P.ratio_short_and_mod3 i j hij
  set u := ((P.aUnit i : ZMod P.n) * (((P.aUnit j)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n)).val
  have hu_lt : ℓ * u < P.n := lt_of_le_of_lt (Nat.mul_le_mul_right u hℓle) h.2.1
  have hmul : (ℓ : ZMod P.n) * (P.aUnit i : ZMod P.n) *
      (((P.aUnit j)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) = ((ℓ * u : ℕ) : ZMod P.n) := by
    rw [mul_assoc, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [hmul, ZMod.val_natCast, Nat.mod_eq_of_lt hu_lt, Nat.mul_mod, hℓmod, h.2.2]

/-- Generic residue condition (equation 26). -/
def IsGeneric {r : ℕ} (P : Params r) (s : ℕ) : Prop :=
  s % 3 = 2 ∧ ∀ j : Fin (3 * P.t), P.e j s % 3 = 2

lemma isGeneric_of_modEq {r : ℕ} (P : Params r) {s1 s2 : ℕ} (hmod : s1 ≡ s2 [MOD P.L]) :
    P.IsGeneric s1 ↔ P.IsGeneric s2 := by
  have h3 : s1 ≡ s2 [MOD 3] := hmod.of_dvd ⟨P.Pprod, rfl⟩
  have he : ∀ j : Fin (3 * P.t), P.e j s1 = P.e j s2 := by
    intro j
    have ha : s1 ≡ s2 [MOD P.aPos j] := hmod.of_dvd (P.haPos_dvd_L j)
    exact ha.mul_left (P.pref.κ j)
  constructor <;> rintro ⟨h, hj⟩ <;> refine ⟨?_, fun j => ?_⟩
  · rw [← h3]; exact h
  · rw [← he j]; exact hj j
  · rw [h3]; exact h
  · rw [he j]; exact hj j

lemma mem_S_of_isGeneric {r : ℕ} (P : Params r) {s : ℕ} (hs0 : 0 < s) (hsn : s < P.n)
    (hgen : P.IsGeneric s) (hnoinv : (s : ZMod P.n) + (s : ZMod P.n) ≠ 0) :
    (s : ZMod P.n) ∈ P.S := by
  have : NeZero P.n := ⟨by have := P.hn_pos; omega⟩
  rw [S, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun i => ?_, hnoinv⟩
  by_cases hi0 : i.1 = 0
  · have ha_i : P.aNat i = 1 := by simp [aNat, hi0]
    have hinv : (((P.aUnit i)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) = 1 := by
      have h2 := P.aUnit_inv_mul_self i
      rw [ha_i, Nat.cast_one, mul_one] at h2
      exact h2
    rw [hinv, one_mul]
    right; right
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hsn]
    exact ⟨hs0, hgen.1⟩
  · let j : Fin (3 * P.t) := ⟨i.1 - 1, by omega⟩
    have hi_mk : i = ⟨j.1 + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
    rw [hi_mk]
    obtain ⟨hdvd, hval⟩ := P.inv_aPos_mul_val j hs0 hsn
    right; right
    rw [hval]
    set v := (s + P.e j s * P.n) / P.aPos j
    have hv_mul : P.aPos j * v = s + P.e j s * P.n := Nat.mul_div_cancel' hdvd
    have hv_pos : 0 < v := by
      by_contra h0
      have : v = 0 := by omega
      rw [this, mul_zero] at hv_mul
      omega
    have hv_mod : v % 3 = 2 := by
      have hm := congrArg (· % 3) hv_mul
      have hL3 : (P.aPos j * v) % 3 = (2 * (v % 3)) % 3 := by
        rw [Nat.mul_mod, P.haPos_mod3 j]
      have hR3 : (s + P.e j s * P.n) % 3 = 1 := by
        rw [Nat.add_mod, Nat.mul_mod, hgen.1, hgen.2 j, P.hn_mod3]
      rw [hL3, hR3] at hm
      omega
    exact ⟨hv_pos, hv_mod⟩

/-- Helper CRT on the `3 * t + 2` pairwise coprime moduli `{3, 5, d_0, ..., d_{3t-1}}`. -/
lemma exists_crt_L {r : ℕ} (P : Params r) (r3 r5 : ℕ) (E : Fin (3 * P.t) → ℕ)
    (hE5 : ∀ j, E j % 5 = r5 % 5) (hElt : ∀ j, E j < P.aPos j) :
    ∃ s : ℕ, s < P.L ∧ s % 3 = r3 % 3 ∧ s % 5 = r5 % 5 ∧ ∀ j, P.e j s = E j := by
  let moduli : Fin (3 * P.t + 2) → ℕ := fun idx =>
    if h0 : idx.1 = 0 then 3
    else if h1 : idx.1 = 1 then 5
    else P.pref.d ⟨idx.1 - 2, by omega⟩
  have hmod_pos : ∀ idx, 0 < moduli idx := by
    intro idx; dsimp only [moduli]
    split_ifs
    · omega
    · omega
    · exact P.pref.hd_pos _
  have hcop35 : Nat.Coprime 3 5 := by decide
  have hmod_cop : ∀ i j, i ≠ j → Nat.Coprime (moduli i) (moduli j) := by
    intro i j hij; dsimp only [moduli]
    split_ifs with hi0 hj0 hj1 hi1 hj0' hj1' hi1' hj0''
    · exact absurd (Fin.ext (by omega)) hij
    · exact hcop35
    · exact (P.pref.hd_coprime_3 _).symm
    · exact hcop35.symm
    · exact absurd (Fin.ext (by omega)) hij
    · exact (P.pref.hd_coprime_5 _).symm
    · exact P.pref.hd_coprime_3 _
    · exact P.pref.hd_coprime_5 _
    · exact P.pref.hd_pairwise_coprime _ _ (fun heq => hij (Fin.ext (by
        have := congrArg Fin.val heq; dsimp at this; omega)))
  let target : Fin (3 * P.t + 2) → ℕ := fun idx =>
    if h0 : idx.1 = 0 then r3
    else if h1 : idx.1 = 1 then r5
    else
      let j : Fin (3 * P.t) := ⟨idx.1 - 2, by omega⟩
      have : NeZero (P.pref.d j) := ⟨by have := P.pref.hd_pos j; omega⟩
      (((P.pref.κ j : ZMod (P.pref.d j))⁻¹) * (E j : ZMod (P.pref.d j))).val
  obtain ⟨s0, _, hs0⟩ := exists_crt_gt moduli target hmod_pos hmod_cop 0
  let s : ℕ := s0 % P.L
  have hs_modL : s ≡ s0 [MOD P.L] := Nat.mod_modEq s0 P.L
  have h5_dvd_L : 5 ∣ P.L := ⟨3 * ∏ k : Fin (3 * P.t), P.pref.d k, by dsimp [L, Pprod]; ring⟩
  have hs5_eq : s ≡ r5 [MOD 5] := by
    have h1 := hs0 ⟨1, by omega⟩
    have hne0 : (1 : ℕ) ≠ 0 := by omega
    simp only [moduli, target, hne0, ↓reduceDIte] at h1
    exact (hs_modL.of_dvd h5_dvd_L).trans h1
  refine ⟨s, Nat.mod_lt _ P.hL_pos, ?_, hs5_eq, ?_⟩
  · have h1 := hs0 ⟨0, by omega⟩
    simp only [moduli, target, ↓reduceDIte] at h1
    exact (hs_modL.of_dvd ⟨P.Pprod, rfl⟩).trans h1
  · intro j
    have hκs5 : P.pref.κ j * s ≡ E j [MOD 5] := by
      rw [Nat.ModEq, Nat.mul_mod, P.pref.hκ_mod5 j, one_mul, Nat.mod_mod, hs5_eq, hE5 j]
    have hds : s ≡ target ⟨j.1 + 2, by omega⟩ [MOD P.pref.d j] := by
      have h1 := hs0 ⟨j.1 + 2, by omega⟩
      have hne0 : j.1 + 2 ≠ 0 := by omega
      have hne1 : j.1 + 2 ≠ 1 := by omega
      have hm : moduli ⟨j.1 + 2, by omega⟩ = P.pref.d j := by
        dsimp only [moduli]; simp only [hne0, hne1, ↓reduceDIte]
        rfl
      rw [hm] at h1
      exact (hs_modL.of_dvd (dvd_mul_of_dvd_right (P.hd_dvd_Pprod j) 3)).trans h1
    have hκsd : P.pref.κ j * s ≡ E j [MOD P.pref.d j] := by
      have : NeZero (P.pref.d j) := ⟨by have := P.pref.hd_pos j; omega⟩
      have htar : target ⟨j.1 + 2, by omega⟩ =
          (((P.pref.κ j : ZMod (P.pref.d j))⁻¹) * (E j : ZMod (P.pref.d j))).val := by
        dsimp only [target]
        have hne0 : j.1 + 2 ≠ 0 := by omega
        have hne1 : j.1 + 2 ≠ 1 := by omega
        simp only [hne0, hne1, ↓reduceDIte]
        have hfin : (⟨j.1 + 2 - 2, by omega⟩ : Fin (3 * P.t)) = j := Fin.ext (by dsimp; omega)
        simp only [hfin]
      rw [htar] at hds
      rw [← ZMod.natCast_eq_natCast_iff] at hds ⊢
      rw [ZMod.natCast_zmod_val] at hds
      push_cast
      rw [hds, ← mul_assoc, zmod_mul_inv_of_coprime (P.pref.hκ_coprime_d P.hq_ge j), one_mul]
    have hκsa : P.pref.κ j * s ≡ E j [MOD P.aPos j] :=
      modEq_mul_of_coprime (P.pref.hd_coprime_5 j).symm hκs5 hκsd
    dsimp only [e]
    rw [Nat.ModEq, Nat.mod_eq_of_lt (hElt j)] at hκsa
    exact hκsa

/-- Block size `m_j = (d_j - 1) / 3`. -/
def mBlock {r : ℕ} (P : Params r) (j : Fin (3 * P.t)) : ℕ := (P.pref.d j - 1) / 3

lemma h3_mBlock {r : ℕ} (P : Params r) (j : Fin (3 * P.t)) :
    3 * P.mBlock j + 1 = P.pref.d j := by
  have := P.pref.hd_mod3 j
  have := P.pref.hd_pos j
  dsimp only [mBlock]; omega

lemma hmBlock_pos {r : ℕ} (P : Params r) (j : Fin (3 * P.t)) : 1 ≤ P.mBlock j := by
  have := P.pref.hd_ge P.hq_ge j
  dsimp only [mBlock]; omega

/-- 5-block CRT parameterization of generic residues (equations 27-28). -/
lemma exists_generic_block {r : ℕ} (P : Params r) (h : Fin 5) (y : Fin (3 * P.t) → ℕ)
    (hy : ∀ j, y j ≤ if h.1 = 0 then P.mBlock j else P.mBlock j - 1) :
    ∃ s : ℕ, s < P.L ∧ P.IsGeneric s ∧ s % 3 = 2 ∧ s % 5 = (2 + 3 * h.1) % 5 ∧
      ∀ j, P.e j s = 2 + 3 * h.1 + 15 * y j := by
  let E : Fin (3 * P.t) → ℕ := fun j => 2 + 3 * h.1 + 15 * y j
  have hE5 : ∀ j, E j % 5 = (2 + 3 * h.1) % 5 := fun j => by dsimp only [E]; omega
  have hElt : ∀ j, E j < P.aPos j := fun j => by
    have h3m := P.h3_mBlock j
    have hyj := hy j
    have hh := h.2
    have hmpos := P.hmBlock_pos j
    dsimp only [E, aPos]
    split_ifs at hyj with hh0
    · rw [hh0]; omega
    · omega
  obtain ⟨s, hsL, hs3, hs5, hse⟩ := P.exists_crt_L 2 (2 + 3 * h.1) E hE5 hElt
  refine ⟨s, hsL, ⟨by omega, fun j => by rw [hse j]; dsimp only [E]; omega⟩, by omega, hs5, hse⟩

/-! ## Section 4: Rational Fractional-Part & Deficit Helpers + Exact Character Rigidity (Sec 5) -/

/-- Congruence modulo `ℤ` in `ℚ`: `x - y ∈ ℤ`. -/
def ModOne (x y : ℚ) : Prop := ∃ k : ℤ, x - y = (k : ℚ)

lemma modOne_refl (x : ℚ) : ModOne x x := ⟨0, by simp⟩

lemma modOne_symm {x y : ℚ} (h : ModOne x y) : ModOne y x := by
  rcases h with ⟨k, hk⟩; exact ⟨-k, by push_cast; linarith⟩

lemma modOne_trans {x y z : ℚ} (h1 : ModOne x y) (h2 : ModOne y z) : ModOne x z := by
  rcases h1 with ⟨k1, hk1⟩; rcases h2 with ⟨k2, hk2⟩
  exact ⟨k1 + k2, by push_cast; linarith⟩

lemma modOne_add {x1 y1 x2 y2 : ℚ} (h1 : ModOne x1 y1) (h2 : ModOne x2 y2) :
    ModOne (x1 + x2) (y1 + y2) := by
  rcases h1 with ⟨k1, hk1⟩; rcases h2 with ⟨k2, hk2⟩
  exact ⟨k1 + k2, by push_cast; linarith⟩

lemma modOne_sub {x1 y1 x2 y2 : ℚ} (h1 : ModOne x1 y1) (h2 : ModOne x2 y2) :
    ModOne (x1 - x2) (y1 - y2) := by
  rcases h1 with ⟨k1, hk1⟩; rcases h2 with ⟨k2, hk2⟩
  exact ⟨k1 - k2, by push_cast; linarith⟩

lemma modOne_intCast (k : ℤ) : ModOne (k : ℚ) 0 := ⟨k, by simp⟩

lemma modOne_fract (x : ℚ) : ModOne x (Int.fract x) :=
  ⟨⌊x⌋, by unfold Int.fract; ring⟩

lemma fract_eq_of_modOne {x y : ℚ} (h : ModOne x y) : Int.fract x = Int.fract y := by
  rcases h with ⟨k, hk⟩
  have hx : x = y + (k : ℚ) := by linarith
  rw [hx, Int.fract_add_intCast]

lemma modOne_div_of_dvd {a b : ℤ} {m : ℕ} (hm : 0 < m) (hdvd : (m : ℤ) ∣ (a - b)) :
    ModOne ((a : ℚ) / (m : ℚ)) ((b : ℚ) / (m : ℚ)) := by
  rcases hdvd with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  have hne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hne]
  exact_mod_cast hq

lemma modOne_sum {ι : Type*} (s : Finset ι) (f g : ι → ℚ)
    (h : ∀ i ∈ s, ModOne (f i) (g i)) : ModOne (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact modOne_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma fract_sub_eq_of_Icc {x y d : ℚ} (hmod : ModOne (x - y) d)
    (hx1 : (1 / 3 : ℚ) ≤ Int.fract x) (hx2 : Int.fract x ≤ 2 / 3)
    (hy1 : (1 / 3 : ℚ) ≤ Int.fract y) (hy2 : Int.fract y ≤ 2 / 3)
    (hd : |d| < 1 / 2) : Int.fract x - Int.fract y = d := by
  have h1 : ModOne (Int.fract x - Int.fract y) (x - y) :=
    modOne_sub (modOne_symm (modOne_fract x)) (modOne_symm (modOne_fract y))
  rcases modOne_trans h1 hmod with ⟨k, hk⟩
  have habs : |(Int.fract x - Int.fract y) - d| < 1 := by
    have hxy : |Int.fract x - Int.fract y| ≤ 1 / 3 := by
      rw [abs_le]; constructor <;> linarith
    calc |(Int.fract x - Int.fract y) - d|
        ≤ |Int.fract x - Int.fract y| + |d| := abs_sub _ _
      _ < 1 / 3 + 1 / 2 := by linarith
      _ < 1 := by norm_num
  exact eq_of_sub_eq_int_of_abs_lt_one hk habs

lemma fract_div_nat_eq (z : ℤ) {n : ℕ} (hn : 0 < n) :
    Int.fract ((z : ℚ) / (n : ℚ)) = (((z % (n : ℤ)).toNat : ℕ) : ℚ) / (n : ℚ) := by
  have hne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hmod_nonneg : 0 ≤ z % (n : ℤ) := Int.emod_nonneg z (by omega)
  have hmod_lt : z % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos z hpos
  have htoNat : ((z % (n : ℤ)).toNat : ℤ) = z % (n : ℤ) := Int.toNat_of_nonneg hmod_nonneg
  have hdiv : z = (n : ℤ) * (z / (n : ℤ)) + ((z % (n : ℤ)).toNat : ℤ) := by
    rw [htoNat]
    exact (Int.mul_ediv_add_emod z (n : ℤ)).symm
  have hdivQ : (z : ℚ) = (n : ℚ) * ((z / (n : ℤ) : ℤ) : ℚ) +
      (((z % (n : ℤ)).toNat : ℕ) : ℚ) := by
    have h := congrArg (Int.cast (R := ℚ)) hdiv
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using h
  have hq : (z : ℚ) / (n : ℚ) =
      (((z % (n : ℤ)).toNat : ℕ) : ℚ) / (n : ℚ) + ((z / (n : ℤ) : ℤ) : ℚ) := by
    field_simp [hne]
    linarith
  rw [hq, Int.fract_add_intCast, Int.fract_eq_self]
  constructor
  · positivity
  · rw [div_lt_one (by exact_mod_cast hn)]
    have : ((z % (n : ℤ)).toNat : ℤ) < (n : ℤ) := by omega
    exact_mod_cast this

lemma deficit_neg_s {n : ℕ} (hn : 0 < n) (K : ℤ) (s : ZMod n) :
    WS42Common.deficit n K (-s) = WS42Common.deficit n K s := by
  have : NeZero n := ⟨by omega⟩
  by_cases hs : s = 0
  · subst hs; simp
  · have hs_pos : 0 < s.val := Nat.pos_of_ne_zero fun h0 => hs ((ZMod.val_eq_zero s).mp h0)
    have hs_lt : s.val < n := ZMod.val_lt s
    have hneg_val : (-s).val = n - s.val := by rw [ZMod.neg_val, ite_eq_right hs]
    dsimp only [WS42Common.deficit]
    rw [hneg_val]
    set x : ℤ := (K * (s.val : ℤ)) % (n : ℤ)
    have hx_nn : 0 ≤ x := Int.emod_nonneg _ (by omega)
    have hx_lt : x < (n : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hsub : (K * ((n - s.val : ℕ) : ℤ)) % (n : ℤ) = (-x) % (n : ℤ) := by
      rw [Nat.cast_sub (le_of_lt hs_lt)]
      have heq : K * ((n : ℤ) - (s.val : ℤ)) = K * (n : ℤ) + -(K * (s.val : ℤ)) := by ring
      rw [heq, Int.add_emod, Int.mul_emod_left, zero_add, Int.emod_emod]
      have h1 : (-(K * (s.val : ℤ))) % (n : ℤ) = (-x) % (n : ℤ) := by
        have hdiv := Int.mul_ediv_add_emod (K * (s.val : ℤ)) (n : ℤ)
        have h2 : -(K * (s.val : ℤ)) = (n : ℤ) * (-(K * (s.val : ℤ) / (n : ℤ))) + (-x) := by
          dsimp only [x]; linarith
        rw [h2, Int.mul_add_emod_self_left]
      exact h1
    rw [hsub]
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hmod_neg : (-x) % (n : ℤ) = (n : ℤ) - x := by
        have h1 : (-x) % (n : ℤ) = ((n : ℤ) - x) % (n : ℤ) := by
          have : (n : ℤ) - x = (n : ℤ) * 1 + (-x) := by ring
          rw [this, Int.mul_add_emod_self_left]
        rw [h1, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hmod_neg]
      have h1 : ((n : ℤ) - x).toNat = n - x.toNat := by omega
      rw [h1]
      have h2 : n - (n - x.toNat) = x.toNat := by omega
      rw [h2, min_comm]

lemma deficit_eq_one_of_mul_modEq {n : ℕ} (hn : 1 < n) (hn3 : n % 3 = 1) (K : ℤ) (s : ZMod n)
    (h : K * (s.val : ℤ) ≡ (((n - 1) / 3 : ℕ) : ℤ) [ZMOD n] ∨
         K * (s.val : ℤ) ≡ -(((n - 1) / 3 : ℕ) : ℤ) [ZMOD n]) :
    WS42Common.deficit n K s = 1 := by
  dsimp only [WS42Common.deficit]
  set m : ℕ := (n - 1) / 3
  have h3m : 3 * m + 1 = n := by omega
  have hm_pos : 0 < m := by omega
  rcases h with h1 | h2
  · have hm_mod : ((m : ℤ)) % (n : ℤ) = (m : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
    rw [Int.ModEq, hm_mod] at h1
    rw [h1, Int.toNat_natCast]
    have hmin : min m (n - m) = m := min_eq_left (by omega)
    rw [hmin]; omega
  · have hmod_neg : (-((m : ℤ))) % (n : ℤ) = ((n - m : ℕ) : ℤ) := by
      have h1 : (-((m : ℤ))) % (n : ℤ) = ((n : ℤ) - (m : ℤ)) % (n : ℤ) := by
        have : (n : ℤ) - (m : ℤ) = (n : ℤ) * 1 + (-((m : ℤ))) := by ring
        rw [this, Int.mul_add_emod_self_left]
      rw [h1, Int.emod_eq_of_lt (by omega) (by omega), Nat.cast_sub (by omega)]
    rw [Int.ModEq, hmod_neg] at h2
    rw [h2, Int.toNat_natCast]
    have hmin : min (n - m) (n - (n - m)) = m := by omega
    rw [hmin]; omega

lemma modOne_mul_mod_div (a : ℤ) (s m : ℕ) (hm : 0 < m) :
    ModOne ((a : ℚ) * (s : ℚ) / (m : ℚ)) ((a : ℚ) * ((s % m : ℕ) : ℚ) / (m : ℚ)) := by
  refine ⟨a * ((s / m : ℕ) : ℤ), ?_⟩
  have hdiv : (s : ℚ) = (m : ℚ) * ((s / m : ℕ) : ℚ) + ((s % m : ℕ) : ℚ) := by
    exact_mod_cast (Nat.div_add_mod s m).symm
  have hne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hdiv, Int.cast_mul, Int.cast_natCast]
  field_simp [hne]
  ring

/-- Partial-fraction decomposition of `(p : ℚ) / (P.L : ℚ)` into `3, 5, d_j` terms. -/
lemma partial_fraction_L {r : ℕ} (P : Params r) (p : ℤ) :
    ∃ (u v : ℤ) (w c : Fin (3 * P.t) → ℤ) (z0 : ℤ),
      (p : ℚ) / (P.L : ℚ) =
        (z0 : ℚ) + (u : ℚ) / 3 + (v : ℚ) / 5 + ∑ j, (w j : ℚ) / (P.pref.d j : ℚ) ∧
      (∀ j, (P.pref.d j : ℤ) ∣ (c j * (P.pref.κ j : ℤ) - w j)) ∧
      (∀ s : ℕ, ModOne (((p : ℚ) / (P.L : ℚ)) * (s : ℚ))
        ((u : ℚ) * ((s % 3 : ℕ) : ℚ) / 3 + (v : ℚ) * ((s % 5 : ℕ) : ℚ) / 5 +
          ∑ j, (c j : ℚ) * (P.e j s : ℚ) / (P.pref.d j : ℚ))) := by
  let moduli : Fin (3 * P.t + 2) → ℕ := fun idx =>
    if h0 : idx.1 = 0 then 3
    else if h1 : idx.1 = 1 then 5
    else P.pref.d ⟨idx.1 - 2, by omega⟩
  have hmod_pos : ∀ idx, 0 < moduli idx := by
    intro idx; dsimp only [moduli]; split_ifs <;> first | omega | exact P.pref.hd_pos _
  have hcop35 : Nat.Coprime 3 5 := by decide
  have hmod_cop : ∀ i j, i ≠ j → Nat.Coprime (moduli i) (moduli j) := by
    intro i j hij; dsimp only [moduli]
    split_ifs with hi0 hj0 hj1 hi1 hj0' hj1' hi1' hj0''
    · exact absurd (Fin.ext (by omega)) hij
    · exact hcop35
    · exact (P.pref.hd_coprime_3 _).symm
    · exact hcop35.symm
    · exact absurd (Fin.ext (by omega)) hij
    · exact (P.pref.hd_coprime_5 _).symm
    · exact P.pref.hd_coprime_3 _
    · exact P.pref.hd_coprime_5 _
    · exact P.pref.hd_pairwise_coprime _ _ (fun heq => hij (Fin.ext (by
        have := congrArg Fin.val heq; dsimp at this; omega)))
  have hprod : (∏ idx : Fin (3 * P.t + 2), (moduli idx : ℚ)) = (P.L : ℚ) := by
    have hnat : (∏ idx : Fin (3 * P.t + 2), moduli idx) = P.L := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      have h0 : moduli 0 = 3 := rfl
      have h1 : moduli (Fin.succ 0) = 5 := rfl
      have hrest :
          (∏ j : Fin (3 * P.t), moduli j.succ.succ) = ∏ j : Fin (3 * P.t), P.pref.d j := by
        refine Finset.prod_congr rfl fun j _ => ?_
        dsimp only [moduli, Fin.succ]
        have hne0 : j.1 + 1 + 1 ≠ 0 := by omega
        have hne1 : j.1 + 1 + 1 ≠ 1 := by omega
        simp only [hne0, hne1, ↓reduceDIte]
        rfl
      rw [h0, h1, hrest]
      rfl
    rw [← hnat]; push_cast; rfl
  obtain ⟨W, z0, hW⟩ := exists_partial_fraction_mod_int moduli hmod_pos hmod_cop p
  rw [hprod] at hW
  let u : ℤ := W 0
  let v : ℤ := W (Fin.succ 0)
  let w : Fin (3 * P.t) → ℤ := fun j => W j.succ.succ
  have hsumW : (∑ idx : Fin (3 * P.t + 2), (W idx : ℚ) / (moduli idx : ℚ)) =
      (u : ℚ) / 3 + (v : ℚ) / 5 + ∑ j : Fin (3 * P.t), (w j : ℚ) / (P.pref.d j : ℚ) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have h0 : (moduli 0 : ℚ) = 3 := by norm_num [moduli]
    have h1 : (moduli (Fin.succ 0) : ℚ) = 5 := by norm_num [moduli]
    have hrest : (∑ j : Fin (3 * P.t), (W j.succ.succ : ℚ) / (moduli j.succ.succ : ℚ)) =
        ∑ j : Fin (3 * P.t), (w j : ℚ) / (P.pref.d j : ℚ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [moduli, w, Fin.succ]
      have hne0 : j.1 + 1 + 1 ≠ 0 := by omega
      have hne1 : j.1 + 1 + 1 ≠ 1 := by omega
      simp only [hne0, hne1, ↓reduceDIte]
      rfl
    rw [h0, h1, hrest]; ring
  rw [hsumW] at hW
  have hinv : ∀ j : Fin (3 * P.t), ∃ inv : ℕ, P.pref.κ j * inv ≡ 1 [MOD P.pref.d j] :=
    fun j => exists_nat_mul_modEq_one (P.pref.hd_pos j) (P.pref.hκ_coprime_d P.hq_ge j)
  choose κinv hκinv using hinv
  let c : Fin (3 * P.t) → ℤ := fun j => w j * (κinv j : ℤ)
  have hcdvd : ∀ j, (P.pref.d j : ℤ) ∣ (c j * (P.pref.κ j : ℤ) - w j) := by
    intro j
    have h1 : P.pref.κ j * κinv j ≡ 1 [MOD P.pref.d j] := hκinv j
    have h2 : (P.pref.d j : ℤ) ∣ ((P.pref.κ j : ℤ) * (κinv j : ℤ) - 1) := by
      rw [← Int.modEq_iff_dvd]
      have h1' := Int.natCast_modEq_iff.mpr h1
      simpa using h1'.symm
    rcases h2 with ⟨q0, hq0⟩
    refine ⟨w j * q0, ?_⟩
    dsimp only [c]
    have : w j * (κinv j : ℤ) * (P.pref.κ j : ℤ) - w j =
        w j * ((P.pref.κ j : ℤ) * (κinv j : ℤ) - 1) := by ring
    rw [this, hq0]; ring
  refine ⟨u, v, w, c, z0, by linarith, hcdvd, ?_⟩
  intro s
  have hexp : ((p : ℚ) / (P.L : ℚ)) * (s : ℚ) =
      ((z0 * (s : ℤ) : ℤ) : ℚ) + (u : ℚ) * (s : ℚ) / 3 + (v : ℚ) * (s : ℚ) / 5 +
      ∑ j : Fin (3 * P.t), (w j * (s : ℤ) : ℚ) / (P.pref.d j : ℚ) := by
    rw [hW]
    simp only [add_mul, Finset.sum_mul, div_mul_eq_mul_div]
    push_cast
    ring
  rw [hexp]
  have hz0 : ModOne ((z0 * (s : ℤ) : ℤ) : ℚ) 0 := modOne_intCast _
  have hu3 : ModOne ((u : ℚ) * (s : ℚ) / 3) ((u : ℚ) * ((s % 3 : ℕ) : ℚ) / 3) := by
    simpa using modOne_mul_mod_div u s 3 (by omega)
  have hv5 : ModOne ((v : ℚ) * (s : ℚ) / 5) ((v : ℚ) * ((s % 5 : ℕ) : ℚ) / 5) := by
    simpa using modOne_mul_mod_div v s 5 (by omega)
  have hsum : ModOne (∑ j : Fin (3 * P.t), (w j * (s : ℤ) : ℚ) / (P.pref.d j : ℚ))
      (∑ j : Fin (3 * P.t), (c j : ℚ) * (P.e j s : ℚ) / (P.pref.d j : ℚ)) := by
    refine modOne_sum Finset.univ _ _ fun j _ => ?_
    have he_mod : (P.pref.d j : ℤ) ∣ ((P.e j s : ℤ) - (P.pref.κ j : ℤ) * (s : ℤ)) := by
      have h1 : P.e j s ≡ P.pref.κ j * s [MOD P.aPos j] := Nat.mod_modEq _ _
      have h2 : P.e j s ≡ P.pref.κ j * s [MOD P.pref.d j] := h1.of_dvd ⟨5, by dsimp [aPos]; ring⟩
      rw [← Int.modEq_iff_dvd]
      exact (Int.natCast_modEq_iff.mpr h2).symm
    rcases he_mod with ⟨q1, hq1⟩
    rcases hcdvd j with ⟨q2, hq2⟩
    have hdvd : (P.pref.d j : ℤ) ∣ (w j * (s : ℤ) - c j * (P.e j s : ℤ)) := by
      refine ⟨-(c j * q1 + (s : ℤ) * q2), ?_⟩
      have h1 : (P.e j s : ℤ) = (P.pref.κ j : ℤ) * (s : ℤ) + (P.pref.d j : ℤ) * q1 := by linarith
      have h2 : c j * (P.pref.κ j : ℤ) = w j + (P.pref.d j : ℤ) * q2 := by linarith
      rw [h1]
      calc w j * (s : ℤ) - c j * ((P.pref.κ j : ℤ) * (s : ℤ) + (P.pref.d j : ℤ) * q1)
          = (w j - c j * (P.pref.κ j : ℤ)) * (s : ℤ) - c j * (P.pref.d j : ℤ) * q1 := by ring
        _ = (P.pref.d j : ℤ) * -(c j * q1 + (s : ℤ) * q2) := by rw [h2]; ring
    simpa [mul_div_assoc] using modOne_div_of_dvd (P.pref.hd_pos j) hdvd
  have htot := modOne_add (modOne_add (modOne_add hz0 hu3) hv5) hsum
  simpa only [zero_add] using htot

/-- Block formula modulo `1` when `j0` is the sole active coordinate with
`d_{j0} ∣ 15 c_{j0} - 1`. -/
lemma rigidity_one_active_block_mod {r : ℕ} (P : Params r) (p u v : ℤ)
    (c : Fin (3 * P.t) → ℤ) (j0 : Fin (3 * P.t))
    (hdecomp : ∀ s : ℕ, ModOne (((p : ℚ) / (P.L : ℚ)) * (s : ℚ))
      ((u : ℚ) * ((s % 3 : ℕ) : ℚ) / 3 + (v : ℚ) * ((s % 5 : ℕ) : ℚ) / 5 +
        ∑ j, (c j : ℚ) * (P.e j s : ℚ) / (P.pref.d j : ℚ)))
    (hactive : (P.pref.d j0 : ℤ) ∣ (15 * c j0 - 1))
    (hzero : ∀ i : Fin (3 * P.t), i ≠ j0 → (P.pref.d i : ℤ) ∣ c i)
    (h : Fin 5) (y0 s : ℕ) (hs3 : s % 3 = 2) (hs5 : s % 5 = (2 + 3 * h.1) % 5)
    (hse : P.e j0 s = 2 + 3 * h.1 + 15 * y0) :
    ModOne (((p : ℚ) / (P.L : ℚ)) * (s : ℚ))
      ((2 * (u : ℚ)) / 3 + ((3 * v - 1 : ℤ) : ℚ) * ((2 + 3 * h.1 : ℕ) : ℚ) / 15 +
        ((2 + 3 * h.1 : ℕ) : ℚ) / (15 * (P.pref.d j0 : ℚ)) + (y0 : ℚ) / (P.pref.d j0 : ℚ)) := by
  have hd_pos : 0 < P.pref.d j0 := P.pref.hd_pos j0
  have hd_mod15 : P.pref.d j0 % 15 = 1 := P.pref.hd_mod15 j0
  have hdQ_ne : (P.pref.d j0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let c0 : ℤ := (1 - (P.pref.d j0 : ℤ)) / 15
  have hc0_mul : 15 * c0 = 1 - (P.pref.d j0 : ℤ) := by dsimp only [c0]; omega
  have hc_mod : (P.pref.d j0 : ℤ) ∣ (c j0 - c0) := by
    have h15 : (P.pref.d j0 : ℤ) ∣ 15 * (c j0 - c0) := by
      rcases hactive with ⟨q0, hq0⟩
      exact ⟨q0 + 1, by linarith⟩
    have hcop15 : IsCoprime (P.pref.d j0 : ℤ) 15 :=
      (Nat.Coprime.mul_right (P.pref.hd_coprime_3 j0) (P.pref.hd_coprime_5 j0)).isCoprime
    exact hcop15.dvd_of_dvd_mul_left h15
  have hsum_single : ModOne (∑ i : Fin (3 * P.t), (c i : ℚ) * (P.e i s : ℚ) / (P.pref.d i : ℚ))
      ((c j0 : ℚ) * (P.e j0 s : ℚ) / (P.pref.d j0 : ℚ)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
    have hrest0 : ModOne (∑ i ∈ Finset.univ.erase j0,
        (c i : ℚ) * (P.e i s : ℚ) / (P.pref.d i : ℚ)) 0 := by
      rw [show (0 : ℚ) = ∑ _i ∈ Finset.univ.erase j0, (0 : ℚ) by simp]
      refine modOne_sum _ _ _ fun i hi => ?_
      rcases hzero i (Finset.mem_erase.mp hi).1 with ⟨qi, hqi⟩
      refine ⟨qi * (P.e i s : ℤ), ?_⟩
      have hdi_ne : (P.pref.d i : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by have := P.pref.hd_pos i; omega)
      have hqiQ : (c i : ℚ) = (P.pref.d i : ℚ) * (qi : ℚ) := by exact_mod_cast hqi
      rw [hqiQ]; field_simp [hdi_ne]; push_cast; ring
    simpa only [add_zero] using modOne_add (modOne_refl _) hrest0
  have h3eq : (u : ℚ) * ((s % 3 : ℕ) : ℚ) / 3 = (2 * (u : ℚ)) / 3 := by
    rw [hs3]; push_cast; ring
  have h5mod : ModOne ((v : ℚ) * ((s % 5 : ℕ) : ℚ) / 5)
      ((v : ℚ) * ((2 + 3 * h.1 : ℕ) : ℚ) / 5) := by
    rw [hs5]
    exact modOne_symm (by simpa using modOne_mul_mod_div v (2 + 3 * h.1) 5 (by omega))
  have hc0_step : ModOne ((c j0 : ℚ) * (P.e j0 s : ℚ) / (P.pref.d j0 : ℚ))
      ((c0 : ℚ) * (P.e j0 s : ℚ) / (P.pref.d j0 : ℚ)) := by
    rcases hc_mod with ⟨qc, hqc⟩
    refine ⟨qc * (P.e j0 s : ℤ), ?_⟩
    have hqcQ : (c j0 : ℚ) - (c0 : ℚ) = (P.pref.d j0 : ℚ) * (qc : ℚ) := by exact_mod_cast hqc
    field_simp [hdQ_ne]; push_cast
    linear_combination (P.e j0 s : ℚ) * hqcQ
  have hc0_alg : ModOne ((c0 : ℚ) * (P.e j0 s : ℚ) / (P.pref.d j0 : ℚ))
      (-((2 + 3 * h.1 : ℕ) : ℚ) / 15 + ((2 + 3 * h.1 : ℕ) : ℚ) / (15 * (P.pref.d j0 : ℚ)) +
        (y0 : ℚ) / (P.pref.d j0 : ℚ)) := by
    rw [hse]
    refine ⟨-(y0 : ℤ), ?_⟩
    have hc0Q : (15 : ℚ) * (c0 : ℚ) = 1 - (P.pref.d j0 : ℚ) := by exact_mod_cast hc0_mul
    push_cast; field_simp [hdQ_ne]
    linear_combination ((2 + 3 * (h.1 : ℚ)) + 15 * (y0 : ℚ)) * hc0Q
  have hcomb := modOne_trans (hdecomp s)
    (modOne_add (modOne_add (by rw [h3eq]; exact modOne_refl _) h5mod)
      (modOne_trans hsum_single (modOne_trans hc0_step hc0_alg)))
  refine modOne_trans hcomb ⟨0, ?_⟩
  push_cast; ring

/-- Deduce `u ≡ 1 [3]`, `v ≡ 2 [5]`, and `-2/(3a) ≤ β ≤ 1/a` in the single-active case. -/
lemma rigidity_one_active_uv_bounds {r : ℕ} (P : Params r) (p : ℤ) (β : ℚ)
    (u v : ℤ) (c : Fin (3 * P.t) → ℤ) (j0 : Fin (3 * P.t))
    (hdecomp : ∀ s : ℕ, ModOne (((p : ℚ) / (P.L : ℚ)) * (s : ℚ))
      ((u : ℚ) * ((s % 3 : ℕ) : ℚ) / 3 + (v : ℚ) * ((s % 5 : ℕ) : ℚ) / 5 +
        ∑ j, (c j : ℚ) * (P.e j s : ℚ) / (P.pref.d j : ℚ)))
    (hB : ∀ s : ℕ, P.IsGeneric s →
      let f := Int.fract (((p : ℚ) / (P.L : ℚ)) * (s : ℚ))
      (1 / 3 : ℚ) ≤ f ∧ f ≤ 2 / 3 ∧ (1 / 3 : ℚ) ≤ f + β ∧ f + β ≤ 2 / 3)
    (hactive : (P.pref.d j0 : ℤ) ∣ (15 * c j0 - 1))
    (hzero : ∀ i : Fin (3 * P.t), i ≠ j0 → (P.pref.d i : ℤ) ∣ c i) :
    ∃ (qu qv : ℤ), u = 3 * qu + 1 ∧ v = 5 * qv + 2 ∧
      -(2 : ℚ) / (3 * (P.aPos j0 : ℚ)) ≤ β ∧ β ≤ 1 / (P.aPos j0 : ℚ) := by
  have hblock := P.rigidity_one_active_block_mod p u v c j0 hdecomp hactive hzero
  set d : ℕ := P.pref.d j0
  set m : ℕ := P.mBlock j0
  have hd_ge : 601 ≤ d := P.pref.hd_ge P.hq_ge j0
  have h3m : 3 * m + 1 = d := P.h3_mBlock j0
  have hdQ_pos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
  have hdQ_ne : (d : ℚ) ≠ 0 := ne_of_gt hdQ_pos
  have hex_hy : ∀ (h : Fin 5) (y0 : ℕ), y0 ≤ (if h.1 = 0 then m else m - 1) →
      ∃ s : ℕ, P.IsGeneric s ∧ s % 3 = 2 ∧ s % 5 = (2 + 3 * h.1) % 5 ∧
        P.e j0 s = 2 + 3 * h.1 + 15 * y0 := by
    intro h y0 hy0
    let y : Fin (3 * P.t) → ℕ := Function.update (fun _ => 0) j0 y0
    have hy : ∀ j, y j ≤ if h.1 = 0 then P.mBlock j else P.mBlock j - 1 := by
      intro j; dsimp only [y]
      by_cases hjj : j = j0
      · subst hjj; rw [Function.update_self]; exact hy0
      · rw [Function.update_of_ne hjj]; exact Nat.zero_le _
    obtain ⟨s, _, hgen, hs3, hs5, hse⟩ := P.exists_generic_block h y hy
    refine ⟨s, hgen, hs3, hs5, ?_⟩
    have := hse j0; dsimp only [y] at this; rw [Function.update_self] at this; exact this
  have htele : ∀ (h : Fin 5) (y0 : ℕ) (_hy0 : y0 ≤ if h.1 = 0 then m else m - 1)
      (s0 sy : ℕ), P.IsGeneric s0 → P.IsGeneric sy →
      s0 % 3 = 2 → s0 % 5 = (2 + 3 * h.1) % 5 → P.e j0 s0 = 2 + 3 * h.1 →
      sy % 3 = 2 → sy % 5 = (2 + 3 * h.1) % 5 → P.e j0 sy = 2 + 3 * h.1 + 15 * y0 →
      Int.fract (((p : ℚ) / (P.L : ℚ)) * (sy : ℚ)) =
        Int.fract (((p : ℚ) / (P.L : ℚ)) * (s0 : ℚ)) + (y0 : ℚ) / (d : ℚ) := by
    intro h y0
    induction y0 with
    | zero =>
      intro _ s0 sy _ _ hs03 hs05 hs0e hsy3 hsy5 hsye
      have h1 := hblock h 0 s0 hs03 hs05 (by simpa using hs0e)
      have h2 := hblock h 0 sy hsy3 hsy5 (by simpa using hsye)
      have heq := fract_eq_of_modOne (modOne_trans h2 (modOne_symm h1))
      simp [heq]
    | succ k ih =>
      intro hk s0 sy hgs0 hgsy hs03 hs05 hs0e hsy3 hsy5 hsye
      have hk_le : k ≤ if h.1 = 0 then m else m - 1 := by omega
      obtain ⟨sk, hgsk, hsk3, hsk5, hske⟩ := hex_hy h k hk_le
      have hih := ih hk_le s0 sk hgs0 hgsk hs03 hs05 hs0e hsk3 hsk5 hske
      have hmod_step : ModOne (((p : ℚ) / (P.L : ℚ)) * (sy : ℚ) -
          ((p : ℚ) / (P.L : ℚ)) * (sk : ℚ)) (1 / (d : ℚ)) := by
        refine modOne_trans (modOne_sub (hblock h (k + 1) sy hsy3 hsy5 hsye)
          (hblock h k sk hsk3 hsk5 hske)) ⟨0, ?_⟩
        push_cast; field_simp [hdQ_ne]; ring
      have hd_small : |(1 : ℚ) / (d : ℚ)| < 1 / 2 := by
        rw [abs_of_pos (by positivity), div_lt_div_iff₀ hdQ_pos (by norm_num)]
        have : (2 : ℚ) < (d : ℚ) := by exact_mod_cast (show 2 < d by omega)
        linarith
      have hstep := fract_sub_eq_of_Icc hmod_step (hB sy hgsy).1 (hB sy hgsy).2.1
        (hB sk hgsk).1 (hB sk hgsk).2.1 hd_small
      push_cast; rw [add_div]; linarith
  obtain ⟨s0, hgs0, hs03, hs05, hs0e⟩ := hex_hy 0 0 (by simp)
  obtain ⟨sm, hgsm, hsm3, hsm5, hsme⟩ := hex_hy 0 m (by simp)
  obtain ⟨s1, hgs1, hs13, hs15, hs1e⟩ := hex_hy 1 0 (by simp)
  obtain ⟨s1m, hgs1m, hs1m3, hs1m5, hs1me⟩ := hex_hy 1 (m - 1) (by simp)
  have hm_eq : (m : ℚ) / (d : ℚ) = 1 / 3 - 1 / (3 * (d : ℚ)) := by
    have h3mQ : (3 : ℚ) * (m : ℚ) + 1 = (d : ℚ) := by exact_mod_cast h3m
    field_simp [hdQ_ne]; linarith
  have hm1_eq : ((m - 1 : ℕ) : ℚ) / (d : ℚ) = 1 / 3 - 4 / (3 * (d : ℚ)) := by
    have h3mQ : (3 : ℚ) * ((m - 1 : ℕ) : ℚ) + 4 = (d : ℚ) := by
      exact_mod_cast (show 3 * (m - 1) + 4 = d by omega)
    field_simp [hdQ_ne]; linarith
  set P0 := Int.fract (((p : ℚ) / (P.L : ℚ)) * (s0 : ℚ))
  set P1 := Int.fract (((p : ℚ) / (P.L : ℚ)) * (s1 : ℚ))
  have htele0 := htele 0 m (by simp) s0 sm hgs0 hgsm hs03 hs05 (by simpa using hs0e) hsm3 hsm5 hsme
  have htele1 := htele 1 (m - 1) (by simp) s1 s1m hgs1 hgs1m hs13 hs15 (by simpa using hs1e)
    hs1m3 hs1m5 hs1me
  have hP0_lo : (1 / 3 : ℚ) ≤ P0 := (hB s0 hgs0).1
  have hP0_hi : P0 ≤ 1 / 3 + 1 / (3 * (d : ℚ)) := by
    have := (hB sm hgsm).2.1; linarith
  have hP1_lo : (1 / 3 : ℚ) ≤ P1 := (hB s1 hgs1).1
  have hP1_hi : P1 ≤ 1 / 3 + 4 / (3 * (d : ℚ)) := by
    have := (hB s1m hgs1m).2.1; linarith
  have hdiff_mod : ModOne (P1 - P0) (((3 * v - 1 : ℤ) : ℚ) / 5 + 1 / (5 * (d : ℚ))) := by
    have h3 := modOne_sub
      (modOne_trans (modOne_symm (modOne_fract _)) (hblock 1 0 s1 hs13 hs15 hs1e))
      (modOne_trans (modOne_symm (modOne_fract _)) (hblock 0 0 s0 hs03 hs05 hs0e))
    refine modOne_trans h3 ⟨0, ?_⟩
    simp only [Fin.val_one, Fin.val_zero]; push_cast; field_simp [hdQ_ne]; ring
  have hv_mod5 : (5 : ℤ) ∣ (3 * v - 1) := by
    set r5 : ℤ := (3 * v - 1) % 5
    have hr5_nn : 0 ≤ r5 := Int.emod_nonneg _ (by omega)
    have hr5_lt : r5 < 5 := Int.emod_lt_of_pos _ (by omega)
    have hdiv5 : (5 : ℤ) ∣ ((3 * v - 1) - r5) := by
      have := Int.mul_ediv_add_emod (3 * v - 1) 5
      exact ⟨(3 * v - 1) / 5, by dsimp [r5]; linarith⟩
    rcases modOne_trans hdiff_mod
      (modOne_add (modOne_div_of_dvd (m := 5) (by omega) hdiv5) (modOne_refl _)) with ⟨k5, hk5⟩
    have h1d_pos : (0 : ℚ) < 1 / (3 * (d : ℚ)) := by positivity
    have h4d_eq : (4 : ℚ) / (3 * (d : ℚ)) = 4 * (1 / (3 * (d : ℚ))) := by ring
    have hPdiff : |P1 - P0| ≤ 4 / (3 * (d : ℚ)) := by
      rw [abs_le]; constructor <;> linarith
    have h15d_pos : (0 : ℚ) < 1 / (5 * (d : ℚ)) := by positivity
    have hbound : |(r5 : ℚ) / 5 + (k5 : ℚ)| ≤ 4 / (3 * (d : ℚ)) + 1 / (5 * (d : ℚ)) := by
      have htri : |(r5 : ℚ) / 5 + (k5 : ℚ)| = |(P1 - P0) - 1 / (5 * (d : ℚ))| := by
        congr 1; linarith
      rw [htri]
      calc |(P1 - P0) - 1 / (5 * (d : ℚ))|
          ≤ |P1 - P0| + |1 / (5 * (d : ℚ))| := abs_sub _ _
        _ ≤ 4 / (3 * (d : ℚ)) + 1 / (5 * (d : ℚ)) := by rw [abs_of_pos h15d_pos]; linarith
    have hsmall : (4 : ℚ) / (3 * (d : ℚ)) + 1 / (5 * (d : ℚ)) < 1 / 5 := by
      have hdQ : (601 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd_ge
      rw [div_add_div _ _ (by positivity) (by positivity),
          div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hlt5 : |(r5 : ℚ) + 5 * (k5 : ℚ)| < 1 := by
      have h1 : |(r5 : ℚ) / 5 + (k5 : ℚ)| < 1 / 5 := lt_of_le_of_lt hbound hsmall
      have h2 : |(r5 : ℚ) + 5 * (k5 : ℚ)| = 5 * |(r5 : ℚ) / 5 + (k5 : ℚ)| := by
        rw [show (5 : ℚ) = |(5 : ℚ)| by norm_num, ← abs_mul]; congr 1; ring
      linarith
    have hzero5 : r5 + 5 * k5 = 0 := by
      have h1' : (-1 : ℤ) < r5 + 5 * k5 := by
        exact_mod_cast (show (-1 : ℚ) < ((r5 + 5 * k5 : ℤ) : ℚ) by
          push_cast; exact (abs_lt.mp hlt5).1)
      have h2' : r5 + 5 * k5 < (1 : ℤ) := by
        exact_mod_cast (show ((r5 + 5 * k5 : ℤ) : ℚ) < 1 by
          push_cast; exact (abs_lt.mp hlt5).2)
      omega
    exact Int.dvd_of_emod_eq_zero (by omega : r5 = 0)
  obtain ⟨qv, hqv⟩ : ∃ qv : ℤ, v = 5 * qv + 2 := by
    rcases hv_mod5 with ⟨qv, hqv⟩; exact ⟨(v - 2) / 5, by omega⟩
  have hP0_mod : ModOne (((p : ℚ) / (P.L : ℚ)) * (s0 : ℚ))
      ((2 * (u : ℚ)) / 3 + 2 / 3 + 2 / (15 * (d : ℚ))) := by
    refine modOne_trans (hblock 0 0 s0 hs03 hs05 hs0e) ⟨2 * qv, ?_⟩
    simp only [Fin.val_zero, hqv]; push_cast; field_simp [hdQ_ne]; ring
  obtain ⟨qu, hqu⟩ : ∃ qu : ℤ, u = 3 * qu + 1 := by
    set r3 : ℤ := u % 3
    have hr3_nn : 0 ≤ r3 := Int.emod_nonneg u (by omega)
    have hr3_lt : r3 < 3 := Int.emod_lt_of_pos u (by omega)
    have hqu0 : u = 3 * (u / 3) + r3 := (Int.mul_ediv_add_emod u 3).symm
    have hP0_r3 : P0 = Int.fract ((2 * (r3 : ℚ)) / 3 + 2 / 3 + 2 / (15 * (d : ℚ))) := by
      refine fract_eq_of_modOne (modOne_trans hP0_mod ⟨2 * (u / 3), ?_⟩)
      have hquQ : (u : ℚ) = 3 * ((u / 3 : ℤ) : ℚ) + (r3 : ℚ) := by
        have h := congrArg (Int.cast (R := ℚ)) hqu0
        simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] using h
      rw [hquQ, Int.cast_mul, Int.cast_ofNat]; ring
    have h2_small : (2 : ℚ) / (15 * (d : ℚ)) < 1 / 3 := by
      have hdQ : (601 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd_ge
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h2_pos : (0 : ℚ) < 2 / (15 * (d : ℚ)) := by positivity
    have hr3_eq : r3 = 1 := by
      have hcases : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · rw [h0, Int.cast_zero] at hP0_r3
        have hfr : Int.fract (2 * (0 : ℚ) / 3 + 2 / 3 + 2 / (15 * (d : ℚ))) =
            2 / 3 + 2 / (15 * (d : ℚ)) := by
          rw [show 2 * (0 : ℚ) / 3 + 2 / 3 + 2 / (15 * (d : ℚ)) =
            2 / 3 + 2 / (15 * (d : ℚ)) by ring, Int.fract_eq_self]
          constructor <;> linarith
        rw [hfr] at hP0_r3; linarith [(hB s0 hgs0).2.1]
      · exact h1
      · rw [h2] at hP0_r3
        have hfr : Int.fract (2 * ((2 : ℤ) : ℚ) / 3 + 2 / 3 + 2 / (15 * (d : ℚ))) =
            2 / (15 * (d : ℚ)) := by
          have : 2 * ((2 : ℤ) : ℚ) / 3 + 2 / 3 + 2 / (15 * (d : ℚ)) =
              2 / (15 * (d : ℚ)) + ((2 : ℤ) : ℚ) := by push_cast; ring
          rw [this, Int.fract_add_intCast, Int.fract_eq_self]; constructor <;> linarith
        rw [hfr] at hP0_r3; linarith [hP0_lo]
    exact ⟨u / 3, by omega⟩
  have haQ : (P.aPos j0 : ℚ) = 5 * (d : ℚ) := by dsimp only [aPos, d]; push_cast; ring
  have haQ_ne : (P.aPos j0 : ℚ) ≠ 0 := by rw [haQ]; positivity
  have hP0_val : P0 = 1 / 3 + 2 / (3 * (P.aPos j0 : ℚ)) := by
    have h1 : P0 = Int.fract (1 / 3 + 2 / (3 * (P.aPos j0 : ℚ))) := by
      refine fract_eq_of_modOne (modOne_trans hP0_mod ⟨2 * qu + 1, ?_⟩)
      have hquQ : (u : ℚ) = 3 * (qu : ℚ) + 1 := by exact_mod_cast hqu
      rw [hquQ, haQ]; push_cast; field_simp [hdQ_ne]; ring
    rw [h1, Int.fract_eq_self]
    have ha_ge : (3005 : ℚ) ≤ (P.aPos j0 : ℚ) := by exact_mod_cast P.haPos_ge j0
    constructor
    · positivity
    · rw [show (1 / 3 : ℚ) + 2 / (3 * (P.aPos j0 : ℚ)) =
          ((P.aPos j0 : ℚ) + 2) / (3 * (P.aPos j0 : ℚ)) by field_simp [haQ_ne],
          div_lt_one (by positivity)]
      linarith
  have hPm_val : Int.fract (((p : ℚ) / (P.L : ℚ)) * (sm : ℚ)) =
      2 / 3 - 1 / (P.aPos j0 : ℚ) := by
    change Int.fract (((p : ℚ) / (P.L : ℚ)) * (sm : ℚ)) = P0 + (m : ℚ) / (d : ℚ) at htele0
    rw [htele0, hP0_val, hm_eq, haQ]; field_simp [hdQ_ne]; ring
  refine ⟨qu, qv, hqu, hqv, ?_, ?_⟩
  · have := (hB s0 hgs0).2.2.1; change (1 / 3 : ℚ) ≤ P0 + β at this; rw [neg_div]; linarith
  · have := (hB sm hgsm).2.2.2; linarith

/-- Case of one active coordinate with positive step `δ_j = 1 / d_j` (Lemma 5.1, Case 2). -/
lemma rigidity_one_active_pos {r : ℕ} (P : Params r) (K p : ℤ) (β : ℚ)
    (u v : ℤ) (w c : Fin (3 * P.t) → ℤ) (z0 : ℤ) (j0 : Fin (3 * P.t))
    (hK : (K : ℚ) = ((p : ℚ) / (P.L : ℚ)) * (P.n : ℚ) + β)
    (hW : (p : ℚ) / (P.L : ℚ) =
      (z0 : ℚ) + (u : ℚ) / 3 + (v : ℚ) / 5 + ∑ j, (w j : ℚ) / (P.pref.d j : ℚ))
    (hcdvd : ∀ j, (P.pref.d j : ℤ) ∣ (c j * (P.pref.κ j : ℤ) - w j))
    (hdecomp : ∀ s : ℕ, ModOne (((p : ℚ) / (P.L : ℚ)) * (s : ℚ))
      ((u : ℚ) * ((s % 3 : ℕ) : ℚ) / 3 + (v : ℚ) * ((s % 5 : ℕ) : ℚ) / 5 +
        ∑ j, (c j : ℚ) * (P.e j s : ℚ) / (P.pref.d j : ℚ)))
    (hB : ∀ s : ℕ, P.IsGeneric s →
      let f := Int.fract (((p : ℚ) / (P.L : ℚ)) * (s : ℚ))
      (1 / 3 : ℚ) ≤ f ∧ f ≤ 2 / 3 ∧ (1 / 3 : ℚ) ≤ f + β ∧ f + β ≤ 2 / 3)
    (hactive : (P.pref.d j0 : ℤ) ∣ (15 * c j0 - 1))
    (hzero : ∀ i : Fin (3 * P.t), i ≠ j0 → (P.pref.d i : ℤ) ∣ c i) :
    K * ((P.aUnit ⟨j0.1 + 1, by omega⟩ : ZMod P.n).val : ℤ) ≡
      -(((P.n - 1) / 3 : ℕ) : ℤ) [ZMOD P.n] := by
  obtain ⟨qu, qv, hqu, hqv, hβ_lo, hβ_hi⟩ :=
    P.rigidity_one_active_uv_bounds p β u v c j0 hdecomp hB hactive hzero
  set d : ℕ := P.pref.d j0
  set a : ℕ := P.aPos j0
  have hd_pos : 0 < d := P.pref.hd_pos j0
  have hd_mod15 : d % 15 = 1 := P.pref.hd_mod15 j0
  have ha_eq : a = 5 * d := rfl
  have hdQ_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have haQ_pos : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (show 0 < a by omega)
  have haQ_ne : (a : ℚ) ≠ 0 := ne_of_gt haQ_pos
  let c0 : ℤ := (1 - (d : ℤ)) / 15
  have hc0_mul : 15 * c0 = 1 - (d : ℤ) := by dsimp only [c0]; omega
  have hc_mod : (d : ℤ) ∣ (c j0 - c0) := by
    have h15 : (d : ℤ) ∣ 15 * (c j0 - c0) := by
      rcases hactive with ⟨q0, hq0⟩; exact ⟨q0 + 1, by linarith⟩
    have hcop15 : IsCoprime (d : ℤ) 15 :=
      (Nat.Coprime.mul_right (P.pref.hd_coprime_3 j0) (P.pref.hd_coprime_5 j0)).isCoprime
    exact hcop15.dvd_of_dvd_mul_left h15
  have hα_mod : ModOne ((p : ℚ) / (P.L : ℚ)) (1 / 3 + (P.pref.κ j0 : ℚ) / (3 * (a : ℚ))) := by
    have hw_zero : ∀ i : Fin (3 * P.t), i ≠ j0 → (P.pref.d i : ℤ) ∣ w i := by
      intro i hi
      rcases hzero i hi with ⟨qi, hqi⟩
      rcases hcdvd i with ⟨q2, hq2⟩
      exact ⟨qi * (P.pref.κ i : ℤ) - q2, by rw [hqi] at hq2; linarith⟩
    have hsum_w : ModOne (∑ i : Fin (3 * P.t), (w i : ℚ) / (P.pref.d i : ℚ))
        ((w j0 : ℚ) / (d : ℚ)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
      have hrest0 : ModOne (∑ i ∈ Finset.univ.erase j0, (w i : ℚ) / (P.pref.d i : ℚ)) 0 := by
        rw [show (0 : ℚ) = ∑ _i ∈ Finset.univ.erase j0, (0 : ℚ) by simp]
        refine modOne_sum _ _ _ fun i hi => ?_
        rcases hw_zero i (Finset.mem_erase.mp hi).1 with ⟨qi, hqi⟩
        refine ⟨qi, ?_⟩
        have hdi_ne : (P.pref.d i : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by have := P.pref.hd_pos i; omega)
        have hqiQ : (w i : ℚ) = (P.pref.d i : ℚ) * (qi : ℚ) := by exact_mod_cast hqi
        rw [hqiQ]; field_simp [hdi_ne]; ring
      simpa only [add_zero] using modOne_add (modOne_refl _) hrest0
    have hw_j0 : (d : ℤ) ∣ (w j0 - c0 * (P.pref.κ j0 : ℤ)) := by
      rcases hcdvd j0 with ⟨q1, hq1⟩
      rcases hc_mod with ⟨q2, hq2⟩
      change c j0 * (P.pref.κ j0 : ℤ) - w j0 = (d : ℤ) * q1 at hq1
      exact ⟨q2 * (P.pref.κ j0 : ℤ) - q1, by linear_combination (P.pref.κ j0 : ℤ) * hq2 - hq1⟩
    have hw_mod : ModOne ((w j0 : ℚ) / (d : ℚ)) ((c0 : ℚ) * (P.pref.κ j0 : ℚ) / (d : ℚ)) := by
      simpa [mul_div_assoc] using modOne_div_of_dvd hd_pos hw_j0
    have hκ15 : (15 : ℤ) ∣ ((P.pref.κ j0 : ℤ) - 6) := by
      have := P.pref.hκ_mod15 j0
      exact ⟨((P.pref.κ j0 : ℤ) - 6) / 15, by omega⟩
    rcases hκ15 with ⟨qκ, hqκ⟩
    have hstep1 : ModOne ((p : ℚ) / (P.L : ℚ))
        ((u : ℚ) / 3 + (v : ℚ) / 5 + (c0 : ℚ) * (P.pref.κ j0 : ℚ) / (d : ℚ)) := by
      rw [hW]
      have h3 := modOne_add (modOne_add (modOne_intCast z0)
        (modOne_refl ((u : ℚ) / 3 + (v : ℚ) / 5))) (modOne_trans hsum_w hw_mod)
      simpa only [zero_add, add_assoc] using h3
    refine modOne_trans hstep1 ⟨qu + qv - qκ, ?_⟩
    have hquQ : (u : ℚ) = 3 * (qu : ℚ) + 1 := by exact_mod_cast hqu
    have hqvQ : (v : ℚ) = 5 * (qv : ℚ) + 2 := by exact_mod_cast hqv
    have hc0Q : (15 : ℚ) * (c0 : ℚ) = 1 - (d : ℚ) := by exact_mod_cast hc0_mul
    have hκQ : (P.pref.κ j0 : ℚ) - 6 = 15 * (qκ : ℚ) := by exact_mod_cast hqκ
    have haQ : (a : ℚ) = 5 * (d : ℚ) := by exact_mod_cast ha_eq
    rw [hquQ, hqvQ, haQ]; push_cast; field_simp [hdQ_ne]
    linear_combination (P.pref.κ j0 : ℚ) * hc0Q - (d : ℚ) * hκQ
  rcases hα_mod with ⟨Mint, hMint⟩
  have hα_eq : (p : ℚ) / (P.L : ℚ) = (Mint : ℚ) + 1 / 3 + (P.pref.κ j0 : ℚ) / (3 * (a : ℚ)) := by
    linarith
  have hdvd_3a : (3 * a) ∣ ((a + P.pref.κ j0) * P.n + 1) := by
    have ha_dvd : a ∣ ((a + P.pref.κ j0) * P.n + 1) := by
      rw [show (a + P.pref.κ j0) * P.n + 1 = a * P.n + (P.pref.κ j0 * P.n + 1) by ring]
      exact dvd_add (dvd_mul_right a P.n) (P.hcompat_aPos j0)
    have h3_dvd : 3 ∣ ((a + P.pref.κ j0) * P.n + 1) := by
      have h1 := P.haPos_mod3 j0
      have h2 := P.pref.hκ_mod3 j0
      have h3 := P.hn_mod3
      have hadd : (a + P.pref.κ j0) % 3 = 2 := by omega
      have hmul : ((a + P.pref.κ j0) * P.n) % 3 = 2 := by rw [Nat.mul_mod, hadd, h3]
      exact Nat.dvd_of_mod_eq_zero (by omega)
    have hcop3a : Nat.Coprime 3 a := by
      have ha3 := P.haPos_mod3 j0
      exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr (by omega)
    exact hcop3a.mul_dvd_of_dvd_of_dvd h3_dvd ha_dvd
  rcases hdvd_3a with ⟨Qnat, hQnat⟩
  have hβ_sub : β - 1 / (3 * (a : ℚ)) = ((K - Mint * (P.n : ℤ) - (Qnat : ℤ) : ℤ) : ℚ) := by
    have hQ : ((a : ℚ) + (P.pref.κ j0 : ℚ)) * (P.n : ℚ) + 1 = 3 * (a : ℚ) * (Qnat : ℚ) := by
      exact_mod_cast hQnat
    rw [hα_eq] at hK; push_cast; field_simp [haQ_ne] at hK ⊢
    linear_combination -hK - hQ
  have hβ_abs : |β - 1 / (3 * (a : ℚ))| < 1 := by
    have haQ : (3005 : ℚ) ≤ (a : ℚ) := by exact_mod_cast P.haPos_ge j0
    rw [abs_lt]; constructor
    · have h1 : -(1 : ℚ) < -(1 : ℚ) / (a : ℚ) := by
        rw [neg_div, neg_lt_neg_iff, div_lt_one haQ_pos]; linarith
      have h2 : -(1 : ℚ) / (a : ℚ) = -(2 : ℚ) / (3 * (a : ℚ)) - 1 / (3 * (a : ℚ)) := by
        field_simp [haQ_ne]; ring
      linarith
    · have h1 : (2 : ℚ) / (3 * (a : ℚ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
      have h2 : (1 : ℚ) / (a : ℚ) - 1 / (3 * (a : ℚ)) = 2 / (3 * (a : ℚ)) := by
        field_simp [haQ_ne]; ring
      linarith
  have hβ_eq : β = 1 / (3 * (a : ℚ)) := eq_of_sub_eq_int_of_abs_lt_one hβ_sub hβ_abs
  have h3Ka : (3 : ℤ) * (a : ℤ) * K =
      (3 * (a : ℤ) * Mint + (a : ℤ) + (P.pref.κ j0 : ℤ)) * (P.n : ℤ) + 1 := by
    have hQ : (3 : ℚ) * (a : ℚ) * (K : ℚ) =
        (3 * (a : ℚ) * (Mint : ℚ) + (a : ℚ) + (P.pref.κ j0 : ℚ)) * (P.n : ℚ) + 1 := by
      rw [hK, hα_eq, hβ_eq]; field_simp [haQ_ne]
    exact_mod_cast hQ
  have ha_val : (P.aUnit ⟨j0.1 + 1, by omega⟩ : ZMod P.n).val = a := by
    rw [P.aUnit_coe]
    have haNat_eq : P.aNat ⟨j0.1 + 1, by omega⟩ = a := by
      dsimp only [aNat]; simp only [Nat.succ_ne_zero, ↓reduceDIte]; rfl
    rw [haNat_eq, ZMod.val_natCast, Nat.mod_eq_of_lt]
    have h1 := P.haPos_le_Pprod j0
    have h2 : P.Pprod < P.L := by dsimp only [L]; have := P.hPprod_pos; omega
    have h3 : P.L ≤ P.L ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ P.hL_pos
    have hgt := P.hn_gt_L
    have h4 : P.L ^ 2 ≤ 1000 * (r + 1) * (3 * P.t + 1) * P.L ^ 2 :=
      Nat.le_mul_of_pos_left _ (by have := P.hq_ge; positivity)
    omega
  rw [ha_val]
  set mn : ℕ := (P.n - 1) / 3
  have h3mn : 3 * mn + 1 = P.n := by have := P.hn_mod3; have := P.hn_pos; omega
  have h3_dvd : (P.n : ℤ) ∣ (3 * (K * (a : ℤ) + (mn : ℤ))) := by
    refine ⟨3 * (a : ℤ) * Mint + (a : ℤ) + (P.pref.κ j0 : ℤ) + 1, ?_⟩
    have h3mnZ : (3 : ℤ) * (mn : ℤ) + 1 = (P.n : ℤ) := by exact_mod_cast h3mn
    linarith
  have hcop_n3 : IsCoprime (P.n : ℤ) 3 := (coprime_of_mod_eq_one P.hn_mod3).isCoprime
  rcases hcop_n3.dvd_of_dvd_mul_left h3_dvd with ⟨qfin, hqfin⟩
  rw [Int.modEq_iff_dvd]
  exact ⟨-qfin, by linarith⟩

/-- Width bound on the `h = 0` product box: each centered step `z_j ∈ {-1, 0, 1}` and
at most one `z_j` is nonzero (Lemma 5.1, equation 32). -/
lemma rigidity_width_bounds {r : ℕ} (P : Params r) (p u v : ℤ) (c : Fin (3 * P.t) → ℤ)
    (hdecomp : ∀ s : ℕ, ModOne (((p : ℚ) / (P.L : ℚ)) * (s : ℚ))
      ((u : ℚ) * ((s % 3 : ℕ) : ℚ) / 3 + (v : ℚ) * ((s % 5 : ℕ) : ℚ) / 5 +
        ∑ j, (c j : ℚ) * (P.e j s : ℚ) / (P.pref.d j : ℚ)))
    (hB : ∀ s : ℕ, P.IsGeneric s →
      (1 / 3 : ℚ) ≤ Int.fract (((p : ℚ) / (P.L : ℚ)) * (s : ℚ)) ∧
      Int.fract (((p : ℚ) / (P.L : ℚ)) * (s : ℚ)) ≤ 2 / 3) :
    ∃ z : Fin (3 * P.t) → ℤ,
      (∀ j, (P.pref.d j : ℤ) ∣ (15 * c j - z j)) ∧
      (∀ j, z j = -1 ∨ z j = 0 ∨ z j = 1) ∧
      (∀ i j, z i ≠ 0 → z j ≠ 0 → i = j) := by
  let z : Fin (3 * P.t) → ℤ := fun j =>
    let rj := (15 * c j) % (P.pref.d j : ℤ)
    if 2 * rj < (P.pref.d j : ℤ) then rj else rj - (P.pref.d j : ℤ)
  have hz_dvd : ∀ j, (P.pref.d j : ℤ) ∣ (15 * c j - z j) := by
    intro j
    have h1 : (P.pref.d j : ℤ) ∣ (15 * c j - (15 * c j) % (P.pref.d j : ℤ)) :=
      ⟨(15 * c j) / (P.pref.d j : ℤ), by
        have := Int.mul_ediv_add_emod (15 * c j) (P.pref.d j : ℤ); linarith⟩
    dsimp only [z]
    split_ifs
    · exact h1
    · rcases h1 with ⟨q1, hq1⟩; exact ⟨q1 + 1, by linarith⟩
  have hz_small : ∀ j, |(z j : ℚ) / (P.pref.d j : ℚ)| < 1 / 2 := by
    intro j
    have hd_pos : 0 < P.pref.d j := P.pref.hd_pos j
    have hd_odd : P.pref.d j % 2 = 1 := by
      have h1 := P.pref.hd_def j
      have h2 : 30 * (3 * P.t + 1) * (P.pref.κ j - 1) =
          2 * (15 * (3 * P.t + 1) * (P.pref.κ j - 1)) := by ring
      omega
    have hr_nn : 0 ≤ (15 * c j) % (P.pref.d j : ℤ) := Int.emod_nonneg _ (by omega)
    have hr_lt : (15 * c j) % (P.pref.d j : ℤ) < (P.pref.d j : ℤ) :=
      Int.emod_lt_of_pos _ (by omega)
    have h2z : 2 * |z j| < (P.pref.d j : ℤ) := by
      dsimp only [z]
      split_ifs with hlt
      · rw [abs_of_nonneg hr_nn]; exact hlt
      · rw [abs_of_neg (by omega)]; omega
    have h2zQ : 2 * |(z j : ℚ)| < (P.pref.d j : ℚ) := by
      have : |(z j : ℚ)| = ((|z j| : ℤ) : ℚ) := by push_cast; rfl
      rw [this]; exact_mod_cast h2z
    have hdQ : (0 : ℚ) < (P.pref.d j : ℚ) := by exact_mod_cast hd_pos
    rw [abs_div, abs_of_pos hdQ, div_lt_div_iff₀ hdQ (by norm_num)]
    linarith
  obtain ⟨s0, _, hgs0, hs03, hs05, hs0e⟩ := P.exists_generic_block 0 (fun _ => 0) (fun _ => by simp)
  have haff : ∀ (N : ℕ) (y : Fin (3 * P.t) → ℕ), (∑ j, y j = N) → (∀ j, y j ≤ P.mBlock j) →
      ∀ s : ℕ, P.IsGeneric s → s % 3 = 2 → s % 5 = 2 →
      (∀ j, P.e j s = 2 + 15 * y j) →
      Int.fract (((p : ℚ) / (P.L : ℚ)) * (s : ℚ)) =
        Int.fract (((p : ℚ) / (P.L : ℚ)) * (s0 : ℚ)) +
        ∑ j : Fin (3 * P.t), (y j : ℚ) * (z j : ℚ) / (P.pref.d j : ℚ) := by
    intro N
    induction N with
    | zero =>
      intro y hsum _ s _ hs3 hs5 hse
      have hy0 : ∀ j, y j = 0 := fun j =>
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j)).trans (le_of_eq hsum))
      have hmod : ModOne (((p : ℚ) / (P.L : ℚ)) * (s : ℚ))
          (((p : ℚ) / (P.L : ℚ)) * (s0 : ℚ)) := by
        refine modOne_trans (hdecomp s) (modOne_trans ?_ (modOne_symm (hdecomp s0)))
        have h3 : s % 3 = s0 % 3 := by omega
        have h5 : s % 5 = s0 % 5 := by simp only [Fin.val_zero, mul_zero, add_zero] at hs05; omega
        have he : ∀ j, P.e j s = P.e j s0 := fun j => by rw [hse j, hs0e j, hy0 j]; simp
        simp only [h3, h5, he]; exact modOne_refl _
      rw [fract_eq_of_modOne hmod]; simp [hy0]
    | succ N ih =>
      intro y hsum hy_le s hgs hs3 hs5 hse
      have hex : ∃ j0 : Fin (3 * P.t), 0 < y j0 := by
        by_contra hall
        push Not at hall
        have : ∑ j : Fin (3 * P.t), y j = 0 :=
          Finset.sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (hall j)
        omega
      rcases hex with ⟨j0, hj0⟩
      let y' : Fin (3 * P.t) → ℕ := Function.update y j0 (y j0 - 1)
      have hy'_le : ∀ j, y' j ≤ P.mBlock j := by
        intro j; dsimp only [y']
        by_cases hjj : j = j0
        · subst hjj; rw [Function.update_self]; have := hy_le j; omega
        · rw [Function.update_of_ne hjj]; exact hy_le j
      have hy'_sum : ∑ j, y' j = N := by
        have h1 : ∑ j, y j = y j0 + ∑ j ∈ Finset.univ.erase j0, y j :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ j0)).symm
        have h2 : ∑ j, y' j = y' j0 + ∑ j ∈ Finset.univ.erase j0, y' j :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ j0)).symm
        have h3 : ∑ j ∈ Finset.univ.erase j0, y' j = ∑ j ∈ Finset.univ.erase j0, y j :=
          Finset.sum_congr rfl fun j hj => by
            dsimp only [y']; rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
        have h4 : y' j0 = y j0 - 1 := Function.update_self _ _ _
        omega
      obtain ⟨s', _, hgs', hs'3, hs'5, hs'e⟩ := P.exists_generic_block 0 y' (by simpa using hy'_le)
      have hih := ih y' hy'_sum hy'_le s' hgs' hs'3 (by simpa using hs'5) (by simpa using hs'e)
      have hstep_mod : ModOne (((p : ℚ) / (P.L : ℚ)) * (s : ℚ) -
          ((p : ℚ) / (P.L : ℚ)) * (s' : ℚ)) ((z j0 : ℚ) / (P.pref.d j0 : ℚ)) := by
        have hsub1 := modOne_sub (hdecomp s) (hdecomp s')
        have h3eq : s % 3 = s' % 3 := by omega
        have h5eq : s % 5 = s' % 5 := by simp at hs'5; omega
        have hdiff_sum : (∑ j : Fin (3 * P.t), (c j : ℚ) * (P.e j s : ℚ) / (P.pref.d j : ℚ)) -
            (∑ j : Fin (3 * P.t), (c j : ℚ) * (P.e j s' : ℚ) / (P.pref.d j : ℚ)) =
            (15 * (c j0 : ℚ)) / (P.pref.d j0 : ℚ) := by
          rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
          have hzero_rest : ∑ j ∈ Finset.univ.erase j0,
              ((c j : ℚ) * (P.e j s : ℚ) / (P.pref.d j : ℚ) -
               (c j : ℚ) * (P.e j s' : ℚ) / (P.pref.d j : ℚ)) = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hne := (Finset.mem_erase.mp hj).1
            have heq : P.e j s = P.e j s' := by rw [hse j, hs'e j]; simp [y', hne]
            rw [heq, sub_self]
          rw [hzero_rest, add_zero, hse j0, hs'e j0]
          simp only [Fin.val_zero, mul_zero, add_zero, y', Function.update_self]
          have hsub_y : (y j0 : ℚ) - ((y j0 - 1 : ℕ) : ℚ) = 1 := by
            rw [Nat.cast_sub hj0]; push_cast; ring
          push_cast
          have hlin : (c j0 : ℚ) * (2 + 15 * (y j0 : ℚ)) / (P.pref.d j0 : ℚ) -
              (c j0 : ℚ) * (2 + 15 * ((y j0 - 1 : ℕ) : ℚ)) / (P.pref.d j0 : ℚ) =
              15 * (c j0 : ℚ) * ((y j0 : ℚ) - ((y j0 - 1 : ℕ) : ℚ)) / (P.pref.d j0 : ℚ) := by ring
          rw [hlin, hsub_y, mul_one]
        have hstep_c : ModOne (((p : ℚ) / (P.L : ℚ)) * (s : ℚ) -
            ((p : ℚ) / (P.L : ℚ)) * (s' : ℚ)) ((15 * (c j0 : ℚ)) / (P.pref.d j0 : ℚ)) := by
          refine modOne_trans hsub1 ⟨0, ?_⟩
          rw [h3eq, h5eq]
          have hcancel : ((u : ℚ) * ↑(s' % 3) / 3 + (v : ℚ) * ↑(s' % 5) / 5 +
              ∑ j, (c j : ℚ) * ↑(P.e j s) / ↑(P.pref.d j)) -
              ((u : ℚ) * ↑(s' % 3) / 3 + (v : ℚ) * ↑(s' % 5) / 5 +
              ∑ j, (c j : ℚ) * ↑(P.e j s') / ↑(P.pref.d j)) =
              (∑ j, (c j : ℚ) * ↑(P.e j s) / ↑(P.pref.d j)) -
              (∑ j, (c j : ℚ) * ↑(P.e j s') / ↑(P.pref.d j)) := by ring
          rw [hcancel, hdiff_sum]; simp
        exact modOne_trans hstep_c
          (by simpa using modOne_div_of_dvd (P.pref.hd_pos j0) (hz_dvd j0))
      have hstep := fract_sub_eq_of_Icc hstep_mod (hB s hgs).1 (hB s hgs).2
        (hB s' hgs').1 (hB s' hgs').2 (hz_small j0)
      have hsum_step : (∑ j : Fin (3 * P.t), (y j : ℚ) * (z j : ℚ) / (P.pref.d j : ℚ)) =
          (∑ j : Fin (3 * P.t), (y' j : ℚ) * (z j : ℚ) / (P.pref.d j : ℚ)) +
          (z j0 : ℚ) / (P.pref.d j0 : ℚ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
        have hrest : ∑ j ∈ Finset.univ.erase j0, (y' j : ℚ) * (z j : ℚ) / (P.pref.d j : ℚ) =
            ∑ j ∈ Finset.univ.erase j0, (y j : ℚ) * (z j : ℚ) / (P.pref.d j : ℚ) :=
          Finset.sum_congr rfl fun j hj => by
            dsimp only [y']; rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
        rw [hrest]
        have hy'j : (y' j0 : ℚ) = (y j0 : ℚ) - 1 := by
          simp only [y', Function.update_self, Nat.cast_sub hj0, Nat.cast_one]
        rw [hy'j]; ring
      linarith
  let ymax : Fin (3 * P.t) → ℕ := fun j => if 0 ≤ z j then P.mBlock j else 0
  let ymin : Fin (3 * P.t) → ℕ := fun j => if 0 ≤ z j then 0 else P.mBlock j
  have hymax_le : ∀ j, ymax j ≤ P.mBlock j := fun j => by dsimp [ymax]; split_ifs <;> omega
  have hymin_le : ∀ j, ymin j ≤ P.mBlock j := fun j => by dsimp [ymin]; split_ifs <;> omega
  obtain ⟨smax, _, hgsmax, hsmax3, hsmax5, hsmaxe⟩ :=
    P.exists_generic_block 0 ymax (by simpa using hymax_le)
  obtain ⟨smin, _, hgsmin, hsmin3, hsmin5, hsmine⟩ :=
    P.exists_generic_block 0 ymin (by simpa using hymin_le)
  have haff_max := haff (∑ j, ymax j) ymax rfl hymax_le smax hgsmax hsmax3
    (by simpa using hsmax5) (by simpa using hsmaxe)
  have haff_min := haff (∑ j, ymin j) ymin rfl hymin_le smin hgsmin hsmin3
    (by simpa using hsmin5) (by simpa using hsmine)
  have hwidth :
      (∑ j : Fin (3 * P.t), (P.mBlock j : ℚ) * |(z j : ℚ)| / (P.pref.d j : ℚ)) ≤ 1 / 3 := by
    have hdiff : (∑ j : Fin (3 * P.t), (P.mBlock j : ℚ) * |(z j : ℚ)| / (P.pref.d j : ℚ)) =
        (∑ j : Fin (3 * P.t), (ymax j : ℚ) * (z j : ℚ) / (P.pref.d j : ℚ)) -
        (∑ j : Fin (3 * P.t), (ymin j : ℚ) * (z j : ℚ) / (P.pref.d j : ℚ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [ymax, ymin]
      split_ifs with h0
      · rw [abs_of_nonneg (by exact_mod_cast h0)]; simp
      · rw [abs_of_neg (by exact_mod_cast (lt_of_not_ge h0))]; simp; ring
    rw [hdiff]; linarith [(hB smax hgsmax).2, (hB smin hgsmin).1]
  have hterm_nn : ∀ j : Fin (3 * P.t),
      0 ≤ (P.mBlock j : ℚ) * |(z j : ℚ)| / (P.pref.d j : ℚ) := fun j => by positivity
  have hz_tri : ∀ j : Fin (3 * P.t), z j = -1 ∨ z j = 0 ∨ z j = 1 := by
    intro j
    by_contra hnot
    have hge2Z : (2 : ℤ) ≤ |z j| := by
      rcases le_or_gt 0 (z j) with hnn | hneg
      · rw [abs_of_nonneg hnn]; omega
      · rw [abs_of_neg hneg]; omega
    have hge2 : (2 : ℚ) ≤ |(z j : ℚ)| := by
      have : (2 : ℚ) ≤ ((|z j| : ℤ) : ℚ) := by exact_mod_cast hge2Z
      simpa using this
    have hsingle : (P.mBlock j : ℚ) * |(z j : ℚ)| / (P.pref.d j : ℚ) ≤ 1 / 3 :=
      (Finset.single_le_sum (fun i _ => hterm_nn i) (Finset.mem_univ j)).trans hwidth
    have h3m : (3 : ℚ) * (P.mBlock j : ℚ) + 1 = (P.pref.d j : ℚ) := by
      exact_mod_cast P.h3_mBlock j
    have hdQ : (601 : ℚ) ≤ (P.pref.d j : ℚ) := by exact_mod_cast P.pref.hd_ge P.hq_ge j
    have h2 : (P.mBlock j : ℚ) * 2 / (P.pref.d j : ℚ) ≤
        (P.mBlock j : ℚ) * |(z j : ℚ)| / (P.pref.d j : ℚ) := by gcongr
    have h3 : (P.mBlock j : ℚ) * 2 ≤ (P.pref.d j : ℚ) / 3 := by
      have : (P.mBlock j : ℚ) * 2 / (P.pref.d j : ℚ) ≤ 1 / 3 := le_trans h2 hsingle
      rw [div_le_div_iff₀ (by linarith) (by norm_num)] at this; linarith
    linarith
  refine ⟨z, hz_dvd, hz_tri, ?_⟩
  intro i j hi hj
  by_contra hij
  have habs_one : ∀ k : Fin (3 * P.t), z k ≠ 0 → |(z k : ℚ)| = 1 := by
    intro k hk
    rcases hz_tri k with h1 | h0 | h2
    · rw [h1]; norm_num
    · exact absurd h0 hk
    · rw [h2]; norm_num
  have hpair : (P.mBlock i : ℚ) / (P.pref.d i : ℚ) + (P.mBlock j : ℚ) / (P.pref.d j : ℚ) ≤
      1 / 3 := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({i, j} : Finset (Fin (3 * P.t)))) (fun k _ _ => hterm_nn k)
    rw [Finset.sum_pair hij, habs_one i hi, habs_one j hj, mul_one, mul_one] at hle
    exact le_trans hle hwidth
  have hm_gt : ∀ k : Fin (3 * P.t), (1 / 4 : ℚ) < (P.mBlock k : ℚ) / (P.pref.d k : ℚ) := by
    intro k
    have h3m : (3 : ℚ) * (P.mBlock k : ℚ) + 1 = (P.pref.d k : ℚ) := by
      exact_mod_cast P.h3_mBlock k
    have hdQ : (601 : ℚ) ≤ (P.pref.d k : ℚ) := by exact_mod_cast P.pref.hd_ge P.hq_ge k
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  linarith [hm_gt i, hm_gt j]

/-- Case 1 of Lemma 5.1: no active coordinate forces `K ≡ ± (n - 1) / 3 [ZMOD n]`. -/
lemma rigidity_no_active {r : ℕ} (P : Params r) (K p : ℤ) (β : ℚ)
    (u v : ℤ) (w c : Fin (3 * P.t) → ℤ) (z0 : ℤ)
    (hK : (K : ℚ) = ((p : ℚ) / (P.L : ℚ)) * (P.n : ℚ) + β)
    (hW : (p : ℚ) / (P.L : ℚ) =
      (z0 : ℚ) + (u : ℚ) / 3 + (v : ℚ) / 5 + ∑ j, (w j : ℚ) / (P.pref.d j : ℚ))
    (hcdvd : ∀ j, (P.pref.d j : ℤ) ∣ (c j * (P.pref.κ j : ℤ) - w j))
    (hdecomp : ∀ s : ℕ, ModOne (((p : ℚ) / (P.L : ℚ)) * (s : ℚ))
      ((u : ℚ) * ((s % 3 : ℕ) : ℚ) / 3 + (v : ℚ) * ((s % 5 : ℕ) : ℚ) / 5 +
        ∑ j, (c j : ℚ) * (P.e j s : ℚ) / (P.pref.d j : ℚ)))
    (hB : ∀ s : ℕ, P.IsGeneric s →
      let f := Int.fract (((p : ℚ) / (P.L : ℚ)) * (s : ℚ))
      (1 / 3 : ℚ) ≤ f ∧ f ≤ 2 / 3 ∧ (1 / 3 : ℚ) ≤ f + β ∧ f + β ≤ 2 / 3)
    (hc_all : ∀ j, (P.pref.d j : ℤ) ∣ c j) :
    K * ((P.aUnit ⟨0, by omega⟩ : ZMod P.n).val : ℤ) ≡ (((P.n - 1) / 3 : ℕ) : ℤ) [ZMOD P.n] ∨
    K * ((P.aUnit ⟨0, by omega⟩ : ZMod P.n).val : ℤ) ≡ -(((P.n - 1) / 3 : ℕ) : ℤ) [ZMOD P.n] := by
  have hw_all : ∀ j, (P.pref.d j : ℤ) ∣ w j := fun j => by
    rcases hc_all j with ⟨qj, hqj⟩
    rcases hcdvd j with ⟨q2, hq2⟩
    exact ⟨qj * (P.pref.κ j : ℤ) - q2, by rw [hqj] at hq2; linarith⟩
  have hα_uv : ModOne ((p : ℚ) / (P.L : ℚ)) ((u : ℚ) / 3 + (v : ℚ) / 5) := by
    rw [hW]
    have hsum0 : ModOne (∑ j : Fin (3 * P.t), (w j : ℚ) / (P.pref.d j : ℚ)) 0 := by
      rw [show (0 : ℚ) = ∑ _j : Fin (3 * P.t), (0 : ℚ) by simp]
      refine modOne_sum _ _ _ fun j _ => ?_
      rcases hw_all j with ⟨qj, hqj⟩
      refine ⟨qj, ?_⟩
      have hdj_ne : (P.pref.d j : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by have := P.pref.hd_pos j; omega)
      have hqjQ : (w j : ℚ) = (P.pref.d j : ℚ) * (qj : ℚ) := by exact_mod_cast hqj
      rw [hqjQ]; field_simp [hdj_ne]; ring
    simpa only [zero_add, add_zero, add_assoc] using
      modOne_add (modOne_add (modOne_intCast z0) (modOne_refl ((u : ℚ) / 3 + (v : ℚ) / 5))) hsum0
  have hsum_c0 : ∀ s : ℕ,
      ModOne (∑ j : Fin (3 * P.t), (c j : ℚ) * (P.e j s : ℚ) / (P.pref.d j : ℚ)) 0 := by
    intro s
    rw [show (0 : ℚ) = ∑ _j : Fin (3 * P.t), (0 : ℚ) by simp]
    refine modOne_sum _ _ _ fun j _ => ?_
    rcases hc_all j with ⟨qj, hqj⟩
    refine ⟨qj * (P.e j s : ℤ), ?_⟩
    have hdj_ne : (P.pref.d j : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := P.pref.hd_pos j; omega)
    have hqjQ : (c j : ℚ) = (P.pref.d j : ℚ) * (qj : ℚ) := by exact_mod_cast hqj
    rw [hqjQ]; field_simp [hdj_ne]; push_cast; ring
  obtain ⟨s0, _, hgs0, hs03, hs05, _⟩ := P.exists_generic_block 0 (fun _ => 0) (fun _ => by simp)
  have hv5 : (5 : ℤ) ∣ v := by
    by_contra hndvd
    have hvr_ne : v % 5 ≠ 0 := fun h0 => hndvd (Int.dvd_of_emod_eq_zero h0)
    set q5v : ℤ := v / 5
    have hv_div : v = 5 * q5v + v % 5 := (Int.mul_ediv_add_emod v 5).symm
    have hex_h : ∃ h1 : Fin 5, (5 : ℤ) ∣ (v * ((2 + 3 * h1.1 : ℕ) : ℤ) - (v * 2 + 2)) := by
      have hmod : v % 5 = 1 ∨ v % 5 = 2 ∨ v % 5 = 3 ∨ v % 5 = 4 := by
        have := Int.emod_nonneg v (by omega : (5 : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos v (by omega : (0 : ℤ) < 5)
        omega
      rcases hmod with h1 | h2 | h3 | h4
      · refine ⟨⟨4, by omega⟩, ⟨12 * q5v + 2, ?_⟩⟩; rw [hv_div, h1]; push_cast; ring
      · refine ⟨⟨2, by omega⟩, ⟨6 * q5v + 2, ?_⟩⟩; rw [hv_div, h2]; push_cast; ring
      · refine ⟨⟨3, by omega⟩, ⟨9 * q5v + 5, ?_⟩⟩; rw [hv_div, h3]; push_cast; ring
      · refine ⟨⟨1, by omega⟩, ⟨3 * q5v + 2, ?_⟩⟩; rw [hv_div, h4]; push_cast; ring
    rcases hex_h with ⟨h1, hh1⟩
    obtain ⟨s1, _, hgs1, hs13, hs15, _⟩ :=
      P.exists_generic_block h1 (fun _ => 0) (fun _ => by simp)
    have hf0_mod : ModOne (((p : ℚ) / (P.L : ℚ)) * (s0 : ℚ))
        ((u : ℚ) * 2 / 3 + (v : ℚ) * 2 / 5) := by
      refine modOne_trans (hdecomp s0) ?_
      have h5 : (s0 % 5 : ℕ) = 2 := by simpa using hs05
      rw [hs03, h5]; push_cast
      simpa only [add_zero] using modOne_add (modOne_refl _) (hsum_c0 s0)
    have hf1_mod : ModOne (((p : ℚ) / (P.L : ℚ)) * (s1 : ℚ))
        ((u : ℚ) * 2 / 3 + (v : ℚ) * 2 / 5 + 2 / 5) := by
      have h5_1 : ModOne ((v : ℚ) * ((s1 % 5 : ℕ) : ℚ) / 5)
          ((v : ℚ) * ((2 + 3 * h1.1 : ℕ) : ℚ) / 5) := by
        rw [hs15]
        exact modOne_symm (by simpa using modOne_mul_mod_div v (2 + 3 * h1.1) 5 (by omega))
      have h5_2 : ModOne ((v : ℚ) * ((2 + 3 * h1.1 : ℕ) : ℚ) / 5)
          ((v : ℚ) * 2 / 5 + 2 / 5) := by
        refine modOne_trans
          (by simpa [mul_div_assoc] using modOne_div_of_dvd (m := 5) (by omega) hh1)
          ⟨0, ?_⟩
        push_cast; ring
      have hstep := modOne_trans (hdecomp s1) (by
        rw [hs13]; push_cast
        simpa only [add_zero] using
          modOne_add (modOne_add (modOne_refl _) (modOne_trans h5_1 h5_2)) (hsum_c0 s1))
      refine modOne_trans hstep ⟨0, ?_⟩; ring
    set f0 := Int.fract (((p : ℚ) / (P.L : ℚ)) * (s0 : ℚ))
    set f1 := Int.fract (((p : ℚ) / (P.L : ℚ)) * (s1 : ℚ))
    have hf1_eq : f1 = Int.fract (f0 + 2 / 5) := by
      refine fract_eq_of_modOne (modOne_trans hf1_mod ?_)
      exact modOne_add (modOne_trans (modOne_symm hf0_mod) (modOne_fract _)) (modOne_refl (2 / 5))
    have hf0_1 := (hB s0 hgs0).1
    have hf0_2 := (hB s0 hgs0).2.1
    have hf1_1 := (hB s1 hgs1).1
    have hf1_2 := (hB s1 hgs1).2.1
    by_cases hlt1 : f0 + 2 / 5 < 1
    · have : Int.fract (f0 + 2 / 5) = f0 + 2 / 5 := by
        rw [Int.fract_eq_self]; constructor <;> linarith
      linarith
    · have : Int.fract (f0 + 2 / 5) = f0 + 2 / 5 - 1 := by
        have heq : f0 + 2 / 5 = (f0 + 2 / 5 - 1) + ((1 : ℤ) : ℚ) := by push_cast; ring
        conv_lhs => rw [heq]
        rw [Int.fract_add_intCast, Int.fract_eq_self]; constructor <;> linarith
      linarith
  rcases hv5 with ⟨qv, hqv⟩
  have hα_u : ModOne ((p : ℚ) / (P.L : ℚ)) ((u : ℚ) / 3) :=
    modOne_trans hα_uv ⟨qv, by
      have hqvQ : (v : ℚ) = 5 * (qv : ℚ) := by exact_mod_cast hqv
      rw [hqvQ]; ring⟩
  rcases hα_u with ⟨Mint, hMint⟩
  have hα_eq : (p : ℚ) / (P.L : ℚ) = (Mint : ℚ) + (u : ℚ) / 3 := by linarith
  have hf0_u : Int.fract (((p : ℚ) / (P.L : ℚ)) * (s0 : ℚ)) = Int.fract (2 * (u : ℚ) / 3) := by
    refine fract_eq_of_modOne ?_
    rw [hα_eq, add_mul]
    have h1 : ModOne ((Mint : ℚ) * (s0 : ℚ)) 0 := ⟨Mint * (s0 : ℤ), by push_cast; ring⟩
    have h2 : ModOne ((u : ℚ) / 3 * (s0 : ℚ)) (2 * (u : ℚ) / 3) := by
      have hm := modOne_mul_mod_div u s0 3 (by omega)
      rw [hs03] at hm
      refine modOne_trans ⟨0, by ring⟩ (modOne_trans hm ⟨0, by push_cast; ring⟩)
    simpa only [zero_add] using modOne_add h1 h2
  set r3 : ℤ := u % 3
  have hu_eq : u = 3 * (u / 3) + r3 := (Int.mul_ediv_add_emod u 3).symm
  have hr3_cases : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 := by
    have := Int.emod_nonneg u (by omega : (3 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos u (by omega : (0 : ℤ) < 3)
    omega
  have ha0_val : (P.aUnit ⟨0, by omega⟩ : ZMod P.n).val = 1 := by
    rw [P.aUnit_coe]
    have : P.aNat ⟨0, by omega⟩ = 1 := by simp [aNat]
    rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := P.hq_lt_n; have := P.hq_ge; omega)]
  set mn : ℕ := (P.n - 1) / 3
  have h3mn : 3 * mn + 1 = P.n := by have := P.hn_mod3; have := P.hn_pos; omega
  have h3mnQ : (3 : ℚ) * (mn : ℚ) + 1 = (P.n : ℚ) := by exact_mod_cast h3mn
  rw [ha0_val, Nat.cast_one, mul_one]
  rcases hr3_cases with h0 | h1 | h2
  · have hf0_0 : Int.fract (2 * (u : ℚ) / 3) = 0 := by
      have : 2 * (u : ℚ) / 3 = ((2 * (u / 3) : ℤ) : ℚ) := by
        have hu0 : (u : ℚ) = 3 * ((u / 3 : ℤ) : ℚ) := by
          have h := congrArg (Int.cast (R := ℚ)) (show u = 3 * (u / 3) by omega)
          simpa only [Int.cast_mul, Int.cast_ofNat] using h
        rw [hu0]; push_cast; ring
      rw [this, Int.fract_intCast]
    linarith [(hB s0 hgs0).1, hf0_u, hf0_0]
  · have hf0_23 : Int.fract (2 * (u : ℚ) / 3) = 2 / 3 := by
      have : 2 * (u : ℚ) / 3 = (2 / 3 : ℚ) + ((2 * (u / 3) : ℤ) : ℚ) := by
        have hu1 : (u : ℚ) = 3 * ((u / 3 : ℤ) : ℚ) + 1 := by
          have h := congrArg (Int.cast (R := ℚ)) (show u = 3 * (u / 3) + 1 by omega)
          simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one] using h
        rw [hu1]; push_cast; ring
      rw [this, Int.fract_add_intCast, Int.fract_eq_self]; norm_num
    have hβ_le0 : β ≤ 0 := by linarith [(hB s0 hgs0).2.2.2, hf0_u, hf0_23]
    have hβ_ge : -(1 / 3 : ℚ) ≤ β := by linarith [(hB s0 hgs0).2.2.1, hf0_u, hf0_23]
    have hK_eq : (K : ℚ) = (((Mint + u / 3) * (P.n : ℤ) + (mn : ℤ) : ℤ) : ℚ) + (1 / 3 + β) := by
      have huQ : (u : ℚ) = 3 * ((u / 3 : ℤ) : ℚ) + 1 := by
        have h := congrArg (Int.cast (R := ℚ)) (show u = 3 * (u / 3) + 1 by omega)
        simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one] using h
      rw [hK, hα_eq, huQ]; push_cast
      linear_combination -(1 / 3 : ℚ) * h3mnQ
    have hβ_val : β = -(1 / 3 : ℚ) := by
      have hsub : (1 / 3 + β) - 0 =
          ((K - ((Mint + u / 3) * (P.n : ℤ) + (mn : ℤ)) : ℤ) : ℚ) := by
        push_cast at hK_eq ⊢; linarith [hK_eq]
      have habs : |(1 / 3 + β) - 0| < 1 := by rw [sub_zero, abs_lt]; constructor <;> linarith
      linarith [eq_of_sub_eq_int_of_abs_lt_one hsub habs]
    left
    rw [hβ_val] at hK_eq
    have hKZ : K = (Mint + u / 3) * (P.n : ℤ) + (mn : ℤ) := by
      exact_mod_cast (show (K : ℚ) = (((Mint + u / 3) * (P.n : ℤ) + (mn : ℤ) : ℤ) : ℚ) by
        linarith [hK_eq])
    rw [Int.modEq_iff_dvd]; exact ⟨-(Mint + u / 3), by linarith⟩
  · have hf0_13 : Int.fract (2 * (u : ℚ) / 3) = 1 / 3 := by
      have : 2 * (u : ℚ) / 3 = (1 / 3 : ℚ) + ((2 * (u / 3) + 1 : ℤ) : ℚ) := by
        have hu2 : (u : ℚ) = 3 * ((u / 3 : ℤ) : ℚ) + 2 := by
          have h := congrArg (Int.cast (R := ℚ)) (show u = 3 * (u / 3) + 2 by omega)
          simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] using h
        rw [hu2]; push_cast; ring
      rw [this, Int.fract_add_intCast, Int.fract_eq_self]; norm_num
    have hβ_ge0 : 0 ≤ β := by linarith [(hB s0 hgs0).2.2.1, hf0_u, hf0_13]
    have hβ_le : β ≤ 1 / 3 := by linarith [(hB s0 hgs0).2.2.2, hf0_u, hf0_13]
    have hK_eq :
        (K : ℚ) = (((Mint + u / 3 + 1) * (P.n : ℤ) - (mn : ℤ) : ℤ) : ℚ) + (β - 1 / 3) := by
      have huQ : (u : ℚ) = 3 * ((u / 3 : ℤ) : ℚ) + 2 := by
        have h := congrArg (Int.cast (R := ℚ)) (show u = 3 * (u / 3) + 2 by omega)
        simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] using h
      rw [hK, hα_eq, huQ]; push_cast
      linear_combination (1 / 3 : ℚ) * h3mnQ
    have hβ_val : β = 1 / 3 := by
      have hsub : (β - 1 / 3) - 0 =
          ((K - ((Mint + u / 3 + 1) * (P.n : ℤ) - (mn : ℤ)) : ℤ) : ℚ) := by
        push_cast at hK_eq ⊢; linarith [hK_eq]
      have habs : |(β - 1 / 3) - 0| < 1 := by rw [sub_zero, abs_lt]; constructor <;> linarith
      linarith [eq_of_sub_eq_int_of_abs_lt_one hsub habs]
    right
    rw [hβ_val] at hK_eq
    have hKZ : K = (Mint + u / 3 + 1) * (P.n : ℤ) - (mn : ℤ) := by
      exact_mod_cast (show (K : ℚ) = (((Mint + u / 3 + 1) * (P.n : ℤ) - (mn : ℤ) : ℤ) : ℚ) by
        linarith [hK_eq])
    rw [Int.modEq_iff_dvd]; exact ⟨-(Mint + u / 3 + 1), by linarith⟩

/-- Lemma 5.1: Exact rigidity of the periodic part. -/
lemma exact_character_rigidity {r : ℕ} (P : Params r) (K p : ℤ) (β : ℚ)
    (hK : (K : ℚ) = ((p : ℚ) / (P.L : ℚ)) * (P.n : ℚ) + β)
    (hB : ∀ s : ℕ, P.IsGeneric s →
      let f := Int.fract (((p : ℚ) / (P.L : ℚ)) * (s : ℚ))
      (1 / 3 : ℚ) ≤ f ∧ f ≤ 2 / 3 ∧ (1 / 3 : ℚ) ≤ f + β ∧ f + β ≤ 2 / 3) :
    ∃ i : Fin (3 * P.t + 1),
      K * ((P.aUnit i : ZMod P.n).val : ℤ) ≡ (((P.n - 1) / 3 : ℕ) : ℤ) [ZMOD P.n] ∨
      K * ((P.aUnit i : ZMod P.n).val : ℤ) ≡ -(((P.n - 1) / 3 : ℕ) : ℤ) [ZMOD P.n] := by
  obtain ⟨u, v, w, c, z0, hW, hcdvd, hdecomp⟩ := P.partial_fraction_L p
  obtain ⟨z, hz_dvd, hz_tri, hz_unique⟩ :=
    P.rigidity_width_bounds p u v c hdecomp (fun s hgs => ⟨(hB s hgs).1, (hB s hgs).2.1⟩)
  have hdvd_c_of_z0 : ∀ i : Fin (3 * P.t), z i = 0 → (P.pref.d i : ℤ) ∣ c i := by
    intro i hzi
    have h15 : (P.pref.d i : ℤ) ∣ 15 * c i := by have := hz_dvd i; rwa [hzi, sub_zero] at this
    have hcop15 : IsCoprime (P.pref.d i : ℤ) 15 :=
      (Nat.Coprime.mul_right (P.pref.hd_coprime_3 i) (P.pref.hd_coprime_5 i)).isCoprime
    exact hcop15.dvd_of_dvd_mul_left h15
  by_cases hall0 : ∀ j : Fin (3 * P.t), z j = 0
  · exact ⟨⟨0, by omega⟩, P.rigidity_no_active K p β u v w c z0 hK hW hcdvd hdecomp hB
      (fun j => hdvd_c_of_z0 j (hall0 j))⟩
  · push Not at hall0
    rcases hall0 with ⟨j0, hj0_ne⟩
    have hzero_other : ∀ i : Fin (3 * P.t), i ≠ j0 → (P.pref.d i : ℤ) ∣ c i := by
      intro i hi
      by_cases hzi : z i = 0
      · exact hdvd_c_of_z0 i hzi
      · exact absurd (hz_unique i j0 hzi hj0_ne) hi
    refine ⟨⟨j0.1 + 1, by omega⟩, ?_⟩
    rcases hz_tri j0 with hzm1 | hz0 | hz1
    · left
      have hK_neg : ((-K : ℤ) : ℚ) = (((-p : ℤ) : ℚ) / (P.L : ℚ)) * (P.n : ℚ) + (-β) := by
        push_cast; rw [neg_div, neg_mul]; linarith
      have hW_neg : ((-p : ℤ) : ℚ) / (P.L : ℚ) =
          ((-z0 : ℤ) : ℚ) + ((-u : ℤ) : ℚ) / 3 + ((-v : ℤ) : ℚ) / 5 +
          ∑ j, ((-w j : ℤ) : ℚ) / (P.pref.d j : ℚ) := by
        push_cast; simp only [neg_div, Finset.sum_neg_distrib]; linarith
      have hcdvd_neg : ∀ j, (P.pref.d j : ℤ) ∣ ((-c j) * (P.pref.κ j : ℤ) - (-w j)) := fun j => by
        rcases hcdvd j with ⟨qj, hqj⟩; exact ⟨-qj, by linarith⟩
      have hdecomp_neg : ∀ s : ℕ, ModOne ((((-p : ℤ) : ℚ) / (P.L : ℚ)) * (s : ℚ))
          (((-u : ℤ) : ℚ) * ((s % 3 : ℕ) : ℚ) / 3 + ((-v : ℤ) : ℚ) * ((s % 5 : ℕ) : ℚ) / 5 +
            ∑ j, ((-c j : ℤ) : ℚ) * (P.e j s : ℚ) / (P.pref.d j : ℚ)) := by
        intro s; rcases hdecomp s with ⟨ks, hks⟩
        refine ⟨-ks, ?_⟩; push_cast; simp only [neg_div, neg_mul, Finset.sum_neg_distrib]; linarith
      have hB_neg : ∀ s : ℕ, P.IsGeneric s →
          let f := Int.fract ((((-p : ℤ) : ℚ) / (P.L : ℚ)) * (s : ℚ))
          (1 / 3 : ℚ) ≤ f ∧ f ≤ 2 / 3 ∧ (1 / 3 : ℚ) ≤ f + (-β) ∧ f + (-β) ≤ 2 / 3 := by
        intro s hgs
        have hBs := hB s hgs
        have hpos : Int.fract (((p : ℚ) / (P.L : ℚ)) * (s : ℚ)) ≠ 0 := by linarith [hBs.1]
        have hneg_eq : Int.fract ((((-p : ℤ) : ℚ) / (P.L : ℚ)) * (s : ℚ)) =
            1 - Int.fract (((p : ℚ) / (P.L : ℚ)) * (s : ℚ)) := by
          rw [show (((-p : ℤ) : ℚ) / (P.L : ℚ)) * (s : ℚ) = -(((p : ℚ) / (P.L : ℚ)) * (s : ℚ)) by
            push_cast; ring, Int.fract_neg hpos]
        dsimp only; rw [hneg_eq]
        exact ⟨by linarith [hBs.2.1], by linarith [hBs.1],
               by linarith [hBs.2.2.2], by linarith [hBs.2.2.1]⟩
      have hact_neg : (P.pref.d j0 : ℤ) ∣ (15 * (-c j0) - 1) := by
        rcases hz_dvd j0 with ⟨qj, hqj⟩; rw [hzm1] at hqj; exact ⟨-qj, by linarith⟩
      have hres := P.rigidity_one_active_pos (-K) (-p) (-β) (-u) (-v) (fun j => -w j)
        (fun j => -c j) (-z0) j0 hK_neg hW_neg hcdvd_neg hdecomp_neg hB_neg hact_neg
        (fun i hi => dvd_neg.mpr (hzero_other i hi))
      rw [Int.modEq_iff_dvd] at hres ⊢
      rcases hres with ⟨qfin, hqfin⟩; exact ⟨-qfin, by linarith⟩
    · exact absurd hz0 hj0_ne
    · right
      have hact : (P.pref.d j0 : ℤ) ∣ (15 * c j0 - 1) := by have := hz_dvd j0; rwa [hz1] at this
      exact P.rigidity_one_active_pos K p β u v w c z0 j0 hK hW hcdvd hdecomp hB hact hzero_other

/-! ## Section 5: Finite Rounding & Condition (iv) (Paper Section 6, Proposition 6.1) -/

/-- Step 1–3 of Proposition 6.1: uniform band on `S` and periodic/slope split `K = (p/L)n + β`
with `|β| < 1 / 2`. -/
lemma cond_iv_band_and_beta {r : ℕ} (P : Params r) (K : ℤ)
    (hsum : (∑ s ∈ P.S.filter (fun s => 0 < s.val ∧ 2 * s.val < P.n),
      WS42Common.deficit P.n K s) ≤ r) :
    ∃ (p : ℤ) (β : ℚ),
      (K : ℚ) = ((p : ℚ) / (P.L : ℚ)) * (P.n : ℚ) + β ∧
      |β| < 1 / 2 ∧
      (∀ s : ℕ, 0 < s → s < P.n → (s : ZMod P.n) ∈ P.S →
        1 / 3 - (r : ℚ) / (3 * (P.n : ℚ)) ≤ Int.fract ((K : ℚ) * (s : ℚ) / (P.n : ℚ)) ∧
        Int.fract ((K : ℚ) * (s : ℚ) / (P.n : ℚ)) ≤ 2 / 3 + (r : ℚ) / (3 * (P.n : ℚ))) := by
  have hdef_le : ∀ s ∈ P.S, WS42Common.deficit P.n K s ≤ r := by
    intro s hs
    have hs0 : s ≠ 0 := fun h0 => P.S_no_zero (h0 ▸ hs)
    have hs_pos : 0 < s.val := Nat.pos_of_ne_zero fun h0 => hs0 ((ZMod.val_eq_zero s).mp h0)
    have hs_lt : s.val < P.n := ZMod.val_lt s
    have hnoinv : 2 * s.val ≠ P.n := by
      intro h2
      apply P.S_no_inv s hs
      have hcast : ((2 * s.val : ℕ) : ZMod P.n) = (P.n : ZMod P.n) := by rw [h2]
      push_cast at hcast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_self, two_mul] at hcast
      exact hcast
    by_cases hlt : 2 * s.val < P.n
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨hs, hs_pos, hlt⟩)).trans hsum
    · have hneg_mem : -s ∈ P.S.filter (fun s => 0 < s.val ∧ 2 * s.val < P.n) := by
        rw [Finset.mem_filter]
        have hneg_val : (-s).val = P.n - s.val := by rw [ZMod.neg_val, ite_eq_right hs0]
        exact ⟨P.S_symm s hs, by omega, by omega⟩
      rw [← deficit_neg_s P.hn_pos K s]
      exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hneg_mem).trans hsum
  set ε : ℚ := (r : ℚ) / (3 * (P.n : ℚ))
  have hnQ_pos : (0 : ℚ) < (P.n : ℚ) := by exact_mod_cast P.hn_pos
  have hLQ_pos : (0 : ℚ) < (P.L : ℚ) := by exact_mod_cast P.hL_pos
  have hS_band : ∀ s : ℕ, 0 < s → s < P.n → (s : ZMod P.n) ∈ P.S →
      1 / 3 - ε ≤ Int.fract ((K : ℚ) * (s : ℚ) / (P.n : ℚ)) ∧
      Int.fract ((K : ℚ) * (s : ℚ) / (P.n : ℚ)) ≤ 2 / 3 + ε := by
    intro s _ hsn hsS
    have hdef := hdef_le (s : ZMod P.n) hsS
    have hval : ((s : ZMod P.n).val) = s := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hsn]
    dsimp only [WS42Common.deficit] at hdef; rw [hval] at hdef
    set x : ℕ := ((K * (s : ℤ)) % (P.n : ℤ)).toNat
    have hx_lt : x < P.n := by
      have := Int.emod_lt_of_pos (K * (s : ℤ)) (by omega : (0 : ℤ) < P.n)
      have := Int.emod_nonneg (K * (s : ℤ)) (by omega : (P.n : ℤ) ≠ 0)
      omega
    have hfr : Int.fract ((K : ℚ) * (s : ℚ) / (P.n : ℚ)) = (x : ℚ) / (P.n : ℚ) := by
      rw [show (K : ℚ) * (s : ℚ) / (P.n : ℚ) = ((K * (s : ℤ) : ℤ) : ℚ) / (P.n : ℚ) by
        push_cast; rfl, fract_div_nat_eq (K * (s : ℤ)) P.hn_pos]
    rw [hfr]
    have h3min : P.n ≤ 3 * min x (P.n - x) + r := by omega
    have h3xQ : (P.n : ℚ) ≤ 3 * (x : ℚ) + (r : ℚ) := by
      have : min x (P.n - x) ≤ x := min_le_left _ _
      exact_mod_cast (show P.n ≤ 3 * x + r by omega)
    have h3nxQ : 3 * (x : ℚ) ≤ 2 * (P.n : ℚ) + (r : ℚ) := by
      have : min x (P.n - x) ≤ P.n - x := min_le_right _ _
      exact_mod_cast (show 3 * x ≤ 2 * P.n + r by omega)
    dsimp only [ε]; constructor
    · rw [show (1 / 3 : ℚ) - (r : ℚ) / (3 * (P.n : ℚ)) = ((P.n : ℚ) - (r : ℚ)) / (3 * (P.n : ℚ)) by
        field_simp [ne_of_gt hnQ_pos]]
      rw [div_le_div_iff₀ (by positivity) hnQ_pos]; nlinarith
    · rw [show (2 / 3 : ℚ) + (r : ℚ) / (3 * (P.n : ℚ)) =
        (2 * (P.n : ℚ) + (r : ℚ)) / (3 * (P.n : ℚ)) by field_simp [ne_of_gt hnQ_pos]]
      rw [div_le_div_iff₀ hnQ_pos (by positivity)]; nlinarith
  have hgt := P.hn_gt_L
  have hq_ge := P.hq_ge
  have hL_ge := P.hL_ge
  have h4r_6L_lt_n : 4 * r + 6 * P.L < P.n := by
    have h1 : P.L ≤ P.L ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ P.hL_pos
    have ha : 4 * P.L ≤ (3 * P.t + 1) * P.L ^ 2 := Nat.mul_le_mul hq_ge h1
    have h2 : 1000 * (r + 1) * (4 * P.L) ≤ 1000 * (r + 1) * ((3 * P.t + 1) * P.L ^ 2) :=
      Nat.mul_le_mul_left _ ha
    have h2' : 4000 * (r + 1) * P.L ≤ 1000 * (r + 1) * (3 * P.t + 1) * P.L ^ 2 := by linarith
    nlinarith
  have h2L_lt_n : 2 * P.L < P.n := by omega
  obtain ⟨ρa, hρaL, hρag, _, hρa5, _⟩ := P.exists_generic_block 0 (fun _ => 0) (fun _ => by simp)
  obtain ⟨ρb, hρbL, hρbg, _, hρb5, _⟩ := P.exists_generic_block 1 (fun _ => 0) (fun _ => by simp)
  have hex_ρ0 : ∃ ρ0 : ℕ, 0 < ρ0 ∧ ρ0 < P.L ∧ P.IsGeneric ρ0 ∧ ρ0 % 5 ≠ (P.n / 2) % 5 := by
    by_cases h5 : ρa % 5 ≠ (P.n / 2) % 5
    · exact ⟨ρa, by have := hρag.1; omega, hρaL, hρag, h5⟩
    · refine ⟨ρb, by have := hρbg.1; omega, hρbL, hρbg, ?_⟩
      simp only [Fin.val_zero, mul_zero, add_zero, Fin.val_one] at hρa5 hρb5; omega
  rcases hex_ρ0 with ⟨ρ0, hρ0_pos, hρ0_lt, hρ0_gen, hρ0_no5⟩
  have hρ0_inS : ∀ k : ℕ, ρ0 + k * P.L < P.n → ((ρ0 + k * P.L : ℕ) : ZMod P.n) ∈ P.S := by
    intro k hklt
    have hgen : P.IsGeneric (ρ0 + k * P.L) :=
      (P.isGeneric_of_modEq (by
        rw [Nat.ModEq, Nat.add_mod, Nat.mul_mod_left, add_zero, Nat.mod_mod])).mpr hρ0_gen
    refine P.mem_S_of_isGeneric (by omega) hklt hgen ?_
    intro hinv
    have h2 : 2 * (ρ0 + k * P.L) = P.n := by
      have hcast : ((2 * (ρ0 + k * P.L) : ℕ) : ZMod P.n) = 0 := by simpa [two_mul] using hinv
      rcases (ZMod.natCast_eq_zero_iff _ _).mp hcast with ⟨c, hc⟩
      have hc1 : c = 1 := by nlinarith
      subst hc1; omega
    have h5L : 5 ∣ P.L := ⟨3 * ∏ j : Fin (3 * P.t), P.pref.d j, by dsimp [L, Pprod]; ring⟩
    rcases h5L with ⟨q5, hq5⟩
    have hmod5 : (ρ0 + k * P.L) % 5 = ρ0 % 5 := by
      rw [hq5, show k * (5 * q5) = 5 * (k * q5) by ring, Nat.add_mul_mod_self_left]
    omega
  let N : ℕ := (P.n - 1 - ρ0) / P.L
  have hN_lt : ρ0 + N * P.L < P.n := by
    have h1 : N * P.L ≤ P.n - 1 - ρ0 := Nat.div_mul_le_self (P.n - 1 - ρ0) P.L
    omega
  have hN_ge : P.n ≤ (N + 2) * P.L := by
    have h1 : P.L * N + (P.n - 1 - ρ0) % P.L = P.n - 1 - ρ0 := Nat.div_add_mod (P.n - 1 - ρ0) P.L
    have h2 : (P.n - 1 - ρ0) % P.L < P.L := Nat.mod_lt (P.n - 1 - ρ0) P.hL_pos
    have h3 : (N + 2) * P.L = P.L * N + 2 * P.L := by ring
    omega
  set w : ℚ := 1 / 3 + 2 * ε
  have hw_lt : w < 1 / 2 := by
    dsimp only [w, ε]
    have : 4 * (r : ℚ) < (P.n : ℚ) := by exact_mod_cast (by omega : 4 * r < P.n)
    rw [show (1 / 3 : ℚ) + 2 * ((r : ℚ) / (3 * (P.n : ℚ))) =
        ((P.n : ℚ) + 2 * (r : ℚ)) / (3 * (P.n : ℚ)) by field_simp [ne_of_gt hnQ_pos]]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  let p : ℤ := ⌊(K : ℚ) * (P.L : ℚ) / (P.n : ℚ) + 1 / 2⌋
  let δ : ℚ := (K : ℚ) * (P.L : ℚ) / (P.n : ℚ) - (p : ℚ)
  have hδ_le : |δ| ≤ 1 / 2 := by
    have h1 := Int.floor_le ((K : ℚ) * (P.L : ℚ) / (P.n : ℚ) + 1 / 2)
    have h2 := Int.lt_floor_add_one ((K : ℚ) * (P.L : ℚ) / (P.n : ℚ) + 1 / 2)
    rw [abs_le]; dsimp only [δ, p] at h1 h2 ⊢; constructor <;> linarith
  have hprog_step : ∀ k : ℕ, k ≤ N →
      Int.fract ((K : ℚ) * ((ρ0 + k * P.L : ℕ) : ℚ) / (P.n : ℚ)) =
        Int.fract ((K : ℚ) * (ρ0 : ℚ) / (P.n : ℚ)) + (k : ℚ) * δ := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk_le : k ≤ N := by omega
      have hlt_k : ρ0 + k * P.L < P.n := by
        have := Nat.mul_le_mul_right P.L hk_le; omega
      have hlt_k1 : ρ0 + (k + 1) * P.L < P.n := by
        have := Nat.mul_le_mul_right P.L hk; omega
      have hb_k := hS_band (ρ0 + k * P.L) (by omega) hlt_k (hρ0_inS k hlt_k)
      have hb_k1 := hS_band (ρ0 + (k + 1) * P.L) (by omega) hlt_k1 (hρ0_inS (k + 1) hlt_k1)
      set fk := Int.fract ((K : ℚ) * ((ρ0 + k * P.L : ℕ) : ℚ) / (P.n : ℚ))
      set fk1 := Int.fract ((K : ℚ) * ((ρ0 + (k + 1) * P.L : ℕ) : ℚ) / (P.n : ℚ))
      have hdiff_mod : ModOne (fk1 - fk) δ := by
        have h1 := modOne_sub
          (modOne_symm (modOne_fract ((K : ℚ) * ((ρ0 + (k + 1) * P.L : ℕ) : ℚ) / (P.n : ℚ))))
          (modOne_symm (modOne_fract ((K : ℚ) * ((ρ0 + k * P.L : ℕ) : ℚ) / (P.n : ℚ))))
        refine modOne_trans h1 ⟨p, ?_⟩
        dsimp only [δ]; push_cast; ring
      rcases hdiff_mod with ⟨kint, hkint⟩
      have habs : |(fk1 - fk) - δ| < 1 := by
        have hfw : |fk1 - fk| ≤ w := by
          rw [abs_le]; dsimp only [w]; constructor <;> linarith [hb_k.1, hb_k.2, hb_k1.1, hb_k1.2]
        calc |(fk1 - fk) - δ| ≤ |fk1 - fk| + |δ| := abs_sub _ _
          _ ≤ w + 1 / 2 := by linarith
          _ < 1 := by linarith
      have hstep : fk1 - fk = δ := eq_of_sub_eq_int_of_abs_lt_one hkint habs
      have hih : fk = Int.fract ((K : ℚ) * (ρ0 : ℚ) / (P.n : ℚ)) + (k : ℚ) * δ := ih hk_le
      change fk1 = Int.fract ((K : ℚ) * (ρ0 : ℚ) / (P.n : ℚ)) + ((k + 1 : ℕ) : ℚ) * δ
      rw [Nat.cast_add, Nat.cast_one]
      linarith
  let β : ℚ := (P.n : ℚ) * δ / (P.L : ℚ)
  refine ⟨p, β, ?_, ?_, hS_band⟩
  · dsimp only [β, δ]; field_simp [ne_of_gt hLQ_pos, ne_of_gt hnQ_pos]; ring
  · have hb0 := hS_band ρ0 hρ0_pos (by omega) (by simpa using hρ0_inS 0 (by omega))
    have hbN := hS_band (ρ0 + N * P.L) (by omega) hN_lt (hρ0_inS N hN_lt)
    have htele := hprog_step N le_rfl
    have hNδ : (N : ℚ) * |δ| ≤ w := by
      have h1 : |(N : ℚ) * δ| ≤ w := by
        rw [show (N : ℚ) * δ = Int.fract ((K : ℚ) * ((ρ0 + N * P.L : ℕ) : ℚ) / (P.n : ℚ)) -
            Int.fract ((K : ℚ) * (ρ0 : ℚ) / (P.n : ℚ)) by linarith]
        rw [abs_le]; dsimp only [w]; constructor <;> linarith [hb0.1, hb0.2, hbN.1, hbN.2]
      rwa [abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ (N : ℚ))] at h1
    have hNL_ge : (P.n : ℚ) - 2 * (P.L : ℚ) ≤ (N : ℚ) * (P.L : ℚ) := by
      have : (P.n : ℚ) ≤ ((N + 2 : ℕ) : ℚ) * (P.L : ℚ) := by exact_mod_cast hN_ge
      push_cast at this; linarith
    have hβ_abs : |β| = (P.n : ℚ) * |δ| / (P.L : ℚ) := by
      dsimp only [β]; rw [abs_div, abs_mul, abs_of_pos hnQ_pos, abs_of_pos hLQ_pos]
    have hmul : ((P.n : ℚ) - 2 * (P.L : ℚ)) * |β| ≤ (P.n : ℚ) * w := by
      have h1 : ((P.n : ℚ) - 2 * (P.L : ℚ)) * |β| ≤ (N : ℚ) * (P.L : ℚ) * |β| :=
        mul_le_mul_of_nonneg_right hNL_ge (abs_nonneg β)
      have h2 : (N : ℚ) * (P.L : ℚ) * |β| = (P.n : ℚ) * ((N : ℚ) * |δ|) := by
        rw [hβ_abs]; field_simp [ne_of_gt hLQ_pos]
      have h3 : (P.n : ℚ) * ((N : ℚ) * |δ|) ≤ (P.n : ℚ) * w :=
        mul_le_mul_of_nonneg_left hNδ (le_of_lt hnQ_pos)
      linarith
    have hpos_den : (0 : ℚ) < (P.n : ℚ) - 2 * (P.L : ℚ) := by
      have : 2 * (P.L : ℚ) < (P.n : ℚ) := by exact_mod_cast h2L_lt_n
      linarith
    have hnw : 2 * ((P.n : ℚ) * w) < (P.n : ℚ) - 2 * (P.L : ℚ) := by
      have h1 : (P.n : ℚ) * w = (P.n : ℚ) / 3 + 2 * (r : ℚ) / 3 := by
        dsimp only [w, ε]; field_simp [ne_of_gt hnQ_pos]
      have h2 : 4 * (r : ℚ) + 6 * (P.L : ℚ) < (P.n : ℚ) := by exact_mod_cast h4r_6L_lt_n
      linarith
    nlinarith

/-- Grid snapping on the `1 / L` grid (equation 40): since `3 ∣ L`, any grid point within
`< 1 / L` of `[1/3, 2/3]` lies inside `[1/3, 2/3]`. -/
lemma cond_iv_grid_snap {r : ℕ} (P : Params r) (z : ℤ) (Δ : ℚ)
    (hmod : ModOne Δ ((z : ℚ) / (P.L : ℚ)))
    (hlo : 1 / 3 - 1 / (P.L : ℚ) < Δ) (hhi : Δ < 2 / 3 + 1 / (P.L : ℚ)) :
    (1 / 3 : ℚ) ≤ Int.fract ((z : ℚ) / (P.L : ℚ)) ∧
    Int.fract ((z : ℚ) / (P.L : ℚ)) ≤ 2 / 3 := by
  have hLpos := P.hL_pos
  have hLQ_pos : (0 : ℚ) < (P.L : ℚ) := by exact_mod_cast hLpos
  have hPpos : (0 : ℚ) < (P.Pprod : ℚ) := by exact_mod_cast P.hPprod_pos
  set m : ℕ := (z % (P.L : ℤ)).toNat
  have hfr : Int.fract ((z : ℚ) / (P.L : ℚ)) = (m : ℚ) / (P.L : ℚ) :=
    fract_div_nat_eq z hLpos
  rw [hfr]
  have hm_lt : m < P.L := by
    have := Int.emod_lt_of_pos z (by omega : (0 : ℤ) < P.L)
    have := Int.emod_nonneg z (by omega : (P.L : ℤ) ≠ 0)
    omega
  have hΔ_01 : 0 < Δ ∧ Δ < 1 := by
    have hLQ : (15 : ℚ) ≤ (P.L : ℚ) := by exact_mod_cast P.hL_ge
    have h1L : (1 : ℚ) / (P.L : ℚ) < 1 / 3 := by
      rw [div_lt_div_iff₀ hLQ_pos (by norm_num)]; linarith
    constructor <;> linarith
  have hΔ_eq : Δ = (m : ℚ) / (P.L : ℚ) := by
    have hm1 : ModOne Δ ((m : ℚ) / (P.L : ℚ)) := by
      rw [← hfr]; exact modOne_trans hmod (modOne_fract _)
    rcases hm1 with ⟨k, hk⟩
    have habs : |Δ - (m : ℚ) / (P.L : ℚ)| < 1 := by
      have hm0 : (0 : ℚ) ≤ (m : ℚ) / (P.L : ℚ) := by positivity
      have hm1' : (m : ℚ) / (P.L : ℚ) < 1 := by
        rw [div_lt_one hLQ_pos]; exact_mod_cast hm_lt
      rw [abs_lt]; constructor <;> linarith
    exact eq_of_sub_eq_int_of_abs_lt_one hk habs
  rw [hΔ_eq] at hlo hhi
  have hL3P : (P.L : ℚ) = 3 * (P.Pprod : ℚ) := by dsimp only [L]; push_cast; rfl
  have hm_gt : (P.Pprod : ℚ) - 1 < (m : ℚ) := by
    rw [div_sub_div _ _ (by norm_num) (ne_of_gt hLQ_pos),
        div_lt_div_iff₀ (by positivity) hLQ_pos] at hlo
    nlinarith
  have hm_lt2 : (m : ℚ) < 2 * (P.Pprod : ℚ) + 1 := by
    rw [div_add_div _ _ (by norm_num) (ne_of_gt hLQ_pos),
        div_lt_div_iff₀ hLQ_pos (by positivity)] at hhi
    nlinarith
  have hm_lo_nat : P.Pprod ≤ m := by
    have : (P.Pprod : ℤ) - 1 < (m : ℤ) := by
      exact_mod_cast (show ((P.Pprod : ℤ) - 1 : ℚ) < (m : ℚ) by push_cast; linarith)
    omega
  have hm_hi_nat : m ≤ 2 * P.Pprod := by
    have : m < 2 * P.Pprod + 1 := by
      exact_mod_cast (show (m : ℚ) < ((2 * P.Pprod + 1 : ℕ) : ℚ) by push_cast; linarith)
    omega
  constructor
  · rw [hL3P, div_le_div_iff₀ (by norm_num) (by positivity)]
    have : (P.Pprod : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm_lo_nat
    linarith
  · rw [hL3P, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (m : ℚ) ≤ 2 * (P.Pprod : ℚ) := by exact_mod_cast hm_hi_nat
    linarith

/-- Step 4 of Proposition 6.1: snap every generic residue class onto `[1/3, 2/3]` for both
`α ρ` and `α ρ + β`. -/
lemma cond_iv_exact_band {r : ℕ} (P : Params r) (K p : ℤ) (β : ℚ)
    (hK_eq : (K : ℚ) = ((p : ℚ) / (P.L : ℚ)) * (P.n : ℚ) + β)
    (hβ_lt_half : |β| < 1 / 2)
    (hS_band : ∀ s : ℕ, 0 < s → s < P.n → (s : ZMod P.n) ∈ P.S →
      1 / 3 - (r : ℚ) / (3 * (P.n : ℚ)) ≤ Int.fract ((K : ℚ) * (s : ℚ) / (P.n : ℚ)) ∧
      Int.fract ((K : ℚ) * (s : ℚ) / (P.n : ℚ)) ≤ 2 / 3 + (r : ℚ) / (3 * (P.n : ℚ))) :
    ∀ ρ : ℕ, P.IsGeneric ρ →
      let f := Int.fract (((p : ℚ) / (P.L : ℚ)) * (ρ : ℚ))
      (1 / 3 : ℚ) ≤ f ∧ f ≤ 2 / 3 ∧ (1 / 3 : ℚ) ≤ f + β ∧ f + β ≤ 2 / 3 := by
  have hnQ_pos : (0 : ℚ) < (P.n : ℚ) := by exact_mod_cast P.hn_pos
  have hLQ_pos : (0 : ℚ) < (P.L : ℚ) := by exact_mod_cast P.hL_pos
  have hgrid_ineq : 2 * r * P.L + 3 * P.L ^ 2 < 6 * P.n := by
    have hgt := P.hn_gt_L
    have hq_ge := P.hq_ge
    have h1 : (r + 1) * P.L ^ 2 ≤ 1000 * (r + 1) * (3 * P.t + 1) * P.L ^ 2 := by
      have ha : 1 ≤ 1000 * (3 * P.t + 1) := by omega
      have hb := Nat.le_mul_of_pos_left ((r + 1) * P.L ^ 2) ha
      linarith
    have h2 : r * P.L ≤ r * P.L ^ 2 :=
      Nat.mul_le_mul_left r (by rw [sq]; exact Nat.le_mul_of_pos_right _ P.hL_pos)
    nlinarith
  have h2L_lt_n : 2 * P.L < P.n := by
    have hL_ge := P.hL_ge; nlinarith
  have herr_small : (r : ℚ) / (3 * (P.n : ℚ)) + (P.L : ℚ) / (2 * (P.n : ℚ)) < 1 / (P.L : ℚ) := by
    have hQ : 2 * (r : ℚ) * (P.L : ℚ) + 3 * (P.L : ℚ) ^ 2 < 6 * (P.n : ℚ) := by
      exact_mod_cast hgrid_ineq
    rw [div_add_div _ _ (by positivity) (by positivity),
        div_lt_div_iff₀ (by positivity) hLQ_pos]
    nlinarith
  intro ρ hρgen
  set ρ' : ℕ := ρ % P.L
  have hρ'_lt : ρ' < P.L := Nat.mod_lt ρ P.hL_pos
  have hρ'_gen : P.IsGeneric ρ' := (P.isGeneric_of_modEq (Nat.mod_modEq ρ P.L)).mpr hρgen
  have hρ'_pos : 0 < ρ' := by have := hρ'_gen.1; omega
  have hα_same : Int.fract (((p : ℚ) / (P.L : ℚ)) * (ρ : ℚ)) =
      Int.fract (((p : ℚ) / (P.L : ℚ)) * (ρ' : ℚ)) := by
    refine fract_eq_of_modOne ⟨p * ((ρ / P.L : ℕ) : ℤ), ?_⟩
    have hdiv : (ρ : ℚ) - (ρ' : ℚ) = (P.L : ℚ) * ((ρ / P.L : ℕ) : ℚ) := by
      have h := congrArg (Nat.cast (R := ℚ)) (Nat.div_add_mod ρ P.L)
      simp only [Nat.cast_add, Nat.cast_mul] at h
      change (P.L : ℚ) * ((ρ / P.L : ℕ) : ℚ) + (ρ' : ℚ) = (ρ : ℚ) at h
      linarith
    rw [Int.cast_mul, Int.cast_natCast]
    field_simp [ne_of_gt hLQ_pos]
    linear_combination (p : ℚ) * hdiv
  have hs1_inS : (ρ' : ZMod P.n) ∈ P.S := by
    refine P.mem_S_of_isGeneric hρ'_pos (by omega) hρ'_gen ?_
    intro hinv
    have hcast : ((2 * ρ' : ℕ) : ZMod P.n) = 0 := by simpa [two_mul] using hinv
    have hle := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp hcast)
    omega
  have hb1 := hS_band ρ' hρ'_pos (by omega) hs1_inS
  let Δ1 : ℚ := Int.fract ((K : ℚ) * (ρ' : ℚ) / (P.n : ℚ)) - β * (ρ' : ℚ) / (P.n : ℚ)
  have hΔ1_mod : ModOne Δ1 (((p * (ρ' : ℤ) : ℤ) : ℚ) / (P.L : ℚ)) := by
    refine modOne_trans (modOne_sub (modOne_symm (modOne_fract _)) (modOne_refl _)) ⟨0, ?_⟩
    rw [hK_eq]; push_cast; field_simp [ne_of_gt hnQ_pos, ne_of_gt hLQ_pos]; ring
  have hβ1_small : |β * (ρ' : ℚ) / (P.n : ℚ)| < (P.L : ℚ) / (2 * (P.n : ℚ)) := by
    have hρQ_pos : (0 : ℚ) < (ρ' : ℚ) := by exact_mod_cast hρ'_pos
    rw [abs_div, abs_mul, abs_of_pos hnQ_pos, abs_of_pos hρQ_pos]
    have hρQ : (ρ' : ℚ) < (P.L : ℚ) := by exact_mod_cast hρ'_lt
    have h1 : |β| * (ρ' : ℚ) < (1 / 2) * (P.L : ℚ) := by nlinarith [abs_nonneg β]
    rw [div_lt_div_iff₀ hnQ_pos (by positivity)]; nlinarith
  have hf0_band : (1 / 3 : ℚ) ≤ Int.fract (((p : ℚ) / (P.L : ℚ)) * (ρ' : ℚ)) ∧
      Int.fract (((p : ℚ) / (P.L : ℚ)) * (ρ' : ℚ)) ≤ 2 / 3 := by
    have hsnap := P.cond_iv_grid_snap (p * (ρ' : ℤ)) Δ1 hΔ1_mod
      (by dsimp only [Δ1]; linarith [(abs_lt.mp hβ1_small).2, hb1.1, herr_small])
      (by dsimp only [Δ1]; linarith [(abs_lt.mp hβ1_small).1, hb1.2, herr_small])
    have heq : (((p * (ρ' : ℤ) : ℤ) : ℚ) / (P.L : ℚ)) = ((p : ℚ) / (P.L : ℚ)) * (ρ' : ℚ) := by
      push_cast; ring
    rwa [heq] at hsnap
  let klast : ℕ := (P.n - 1 - ρ') / P.L
  let s2 : ℕ := ρ' + klast * P.L
  have hs2_lt : s2 < P.n := by
    have h1 : klast * P.L ≤ P.n - 1 - ρ' := Nat.div_mul_le_self (P.n - 1 - ρ') P.L
    dsimp only [s2]; omega
  have hs2_ge : P.n - P.L ≤ s2 := by
    have h1 : P.L * klast + (P.n - 1 - ρ') % P.L = P.n - 1 - ρ' :=
      Nat.div_add_mod (P.n - 1 - ρ') P.L
    have h2 : (P.n - 1 - ρ') % P.L < P.L := Nat.mod_lt (P.n - 1 - ρ') P.hL_pos
    have h3 : klast * P.L = P.L * klast := mul_comm _ _
    dsimp only [s2]; omega
  have hs2_gen : P.IsGeneric s2 :=
    (P.isGeneric_of_modEq (by
      dsimp only [s2]
      rw [Nat.ModEq, Nat.add_mod, Nat.mul_mod_left, add_zero, Nat.mod_mod])).mpr hρ'_gen
  have hs2_inS : (s2 : ZMod P.n) ∈ P.S := by
    refine P.mem_S_of_isGeneric (by omega) hs2_lt hs2_gen ?_
    intro hinv
    have hcast : ((2 * s2 : ℕ) : ZMod P.n) = 0 := by simpa [two_mul] using hinv
    rcases (ZMod.natCast_eq_zero_iff _ _).mp hcast with ⟨c, hc⟩
    have : 2 * s2 > P.n := by omega
    have : 2 * s2 < 2 * P.n := by omega
    rcases (show c = 0 ∨ c = 1 ∨ 2 ≤ c by omega) with rfl | rfl | hc2 <;> nlinarith
  have hb2 := hS_band s2 (by omega) hs2_lt hs2_inS
  let Δ2 : ℚ := Int.fract ((K : ℚ) * (s2 : ℚ) / (P.n : ℚ)) +
    β * ((P.n - s2 : ℕ) : ℚ) / (P.n : ℚ)
  let z2 : ℤ := p * (ρ' : ℤ) + K * (P.L : ℤ) - p * (P.n : ℤ)
  have hΔ2_mod : ModOne Δ2 ((z2 : ℚ) / (P.L : ℚ)) := by
    refine modOne_trans (modOne_add (modOne_symm (modOne_fract _)) (modOne_refl _))
      ⟨p * (klast : ℤ), ?_⟩
    have hs2Q : (s2 : ℚ) = (ρ' : ℚ) + (klast : ℚ) * (P.L : ℚ) := by
      dsimp only [s2]; push_cast; ring
    have hsubQ : ((P.n - s2 : ℕ) : ℚ) = (P.n : ℚ) - (s2 : ℚ) := Nat.cast_sub (le_of_lt hs2_lt)
    dsimp only [z2]; rw [hsubQ, hs2Q]; push_cast; rw [hK_eq]
    field_simp [ne_of_gt hnQ_pos, ne_of_gt hLQ_pos]; ring
  have hβ2_small : |β * ((P.n - s2 : ℕ) : ℚ) / (P.n : ℚ)| < (P.L : ℚ) / (2 * (P.n : ℚ)) := by
    have hpos_sub : (0 : ℚ) < ((P.n - s2 : ℕ) : ℚ) := by
      exact_mod_cast (show 0 < P.n - s2 by omega)
    have hle_sub : ((P.n - s2 : ℕ) : ℚ) ≤ (P.L : ℚ) := by
      exact_mod_cast (show P.n - s2 ≤ P.L by omega)
    rw [abs_div, abs_mul, abs_of_pos hnQ_pos, abs_of_pos hpos_sub]
    have h1 : |β| * ((P.n - s2 : ℕ) : ℚ) < (1 / 2) * (P.L : ℚ) := by nlinarith [abs_nonneg β]
    rw [div_lt_div_iff₀ hnQ_pos (by positivity)]; nlinarith
  have hf1_band : (1 / 3 : ℚ) ≤ Int.fract (((p : ℚ) / (P.L : ℚ)) * (ρ' : ℚ) + β) ∧
      Int.fract (((p : ℚ) / (P.L : ℚ)) * (ρ' : ℚ) + β) ≤ 2 / 3 := by
    have hsnap := P.cond_iv_grid_snap z2 Δ2 hΔ2_mod
      (by dsimp only [Δ2]; linarith [(abs_lt.mp hβ2_small).1, hb2.1, herr_small])
      (by dsimp only [Δ2]; linarith [(abs_lt.mp hβ2_small).2, hb2.2, herr_small])
    have heq : (z2 : ℚ) / (P.L : ℚ) = ((p : ℚ) / (P.L : ℚ)) * (ρ' : ℚ) + β := by
      dsimp only [z2]; push_cast; rw [hK_eq]; field_simp [ne_of_gt hLQ_pos]; ring
    rwa [heq] at hsnap
  have hdiff_eq : Int.fract (((p : ℚ) / (P.L : ℚ)) * (ρ' : ℚ) + β) -
      Int.fract (((p : ℚ) / (P.L : ℚ)) * (ρ' : ℚ)) = β :=
    fract_sub_eq_of_Icc ⟨0, by ring⟩ hf1_band.1 hf1_band.2 hf0_band.1 hf0_band.2 hβ_lt_half
  dsimp only; rw [hα_same]
  exact ⟨hf0_band.1, hf0_band.2, by linarith [hf1_band.1], by linarith [hf1_band.2]⟩

/-- Proposition 6.1: Finite deficits force exact rigidity, hence `cond_iv`. -/
lemma cond_iv {r : ℕ} (P : Params r) (K : ℤ)
    (hsum : (∑ s ∈ P.S.filter (fun s => 0 < s.val ∧ 2 * s.val < P.n),
      WS42Common.deficit P.n K s) ≤ r) :
    ∃ i : Fin (3 * P.t + 1), 0 < WS42Common.deficit P.n K (P.aUnit i : ZMod P.n) := by
  obtain ⟨p, β, hK_eq, hβ_lt_half, hS_band⟩ := P.cond_iv_band_and_beta K hsum
  have hB := P.cond_iv_exact_band K p β hK_eq hβ_lt_half hS_band
  obtain ⟨i, hi⟩ := P.exact_character_rigidity K p β hK_eq hB
  refine ⟨i, ?_⟩
  have hn_gt1 : 1 < P.n := by have := P.hq_lt_n; have := P.hq_ge; omega
  have hdef1 := deficit_eq_one_of_mul_modEq hn_gt1 P.hn_mod3 K (P.aUnit i : ZMod P.n) hi
  omega

/-! ## Section 6: Disjoint 3-Step Words & Final Assembly (Paper Section 7, Lemma 7.1) -/

/-- Properties of the target sum `M_j` in equation (42)-(43) of Section 7. -/
private lemma word_crt_M_props {r : ℕ} (P : Params r) (z : ZMod P.n) (hz : z ∈ P.S)
    (hz0 : 0 < z.val) (hz_half : 2 * z.val < P.n) (j : Fin (3 * P.t)) :
    let c : ℕ := if z.val = 1 then 2 else 1
    let W : ℕ := z.val + c * P.n
    let M : ℕ :=
      if z.val = 1 then P.aPos j + P.pref.κ j - 2
      else if z.val = P.aPos j then 2 * P.aPos j - 1
      else P.aPos j + P.e j z.val - 1
    P.aPos j < M ∧ M < 2 * P.aPos j ∧ M % 3 = 0 ∧
      M % 5 = (z.val + 5 - c) % 5 ∧ M ≡ P.pref.κ j * W [MOD P.aPos j] := by
  have hq := P.hq_ge
  have hL := P.hL_ge
  have hgt := P.hn_gt_L
  have ha_ge := P.haPos_ge j
  have ha_mod3 := P.haPos_mod3 j
  have ha_pos : 0 < P.aPos j := by omega
  have ha_mod5 : P.aPos j % 5 = 0 := by dsimp only [aPos]; omega
  have hκ_ge := P.pref.hκ_ge j
  have hκ_mod3 := P.pref.hκ_mod3 j
  have hκ_mod5 := P.pref.hκ_mod5 j
  have hκ_lt : P.pref.κ j < P.aPos j := by
    have h1 := P.hκ_lt_aPos j
    have h2 : P.pref.κ j ≤ 4 * (3 * P.t + 1) * P.pref.κ j :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  have ha_half : 2 * P.aPos j < P.n := by
    have h1 : P.aPos j ≤ P.Pprod := P.haPos_le_Pprod j
    have h2 : P.Pprod < P.L := by dsimp only [L]; have := P.hPprod_pos; omega
    have h3 : P.L ≤ P.L ^ 2 := by nlinarith
    have h4 : 2 * P.L ^ 2 ≤ 1000 * (r + 1) * (3 * P.t + 1) * P.L ^ 2 := by
      have hc : 2 ≤ 1000 * (r + 1) * (3 * P.t + 1) := by nlinarith
      exact Nat.mul_le_mul_right (P.L ^ 2) hc
    omega
  have hcompat_zmod : ((P.pref.κ j * P.n + 1 : ℕ) : ZMod (P.aPos j)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (P.hcompat_aPos j)
  have hz_lt : z.val < P.n := ZMod.val_lt z
  have hz_cases : z.val = 1 ∨ z.val % 3 = 2 := by
    have h0 := P.cond_i ⟨0, by omega⟩ z hz
    have ha0 : P.aNat ⟨0, by omega⟩ = 1 := by simp [aNat]
    have hinv0 : (((P.aUnit ⟨0, by omega⟩)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) = 1 := by
      have h2 := P.aUnit_inv_mul_self ⟨0, by omega⟩
      rw [ha0, Nat.cast_one, mul_one] at h2
      exact h2
    dsimp only at h0
    rw [hinv0, one_mul] at h0
    rcases h0 with h1 | h2 | ⟨_, _, hmod⟩
    · exact Or.inl h1
    · omega
    · exact Or.inr hmod
  dsimp only
  split_ifs with hz1 hza
  · have hM_lt : P.aPos j + P.pref.κ j - 2 < 2 * P.aPos j := by omega
    refine ⟨by omega, hM_lt, by omega, by omega, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff]
    apply add_right_cancel (b := (2 : ZMod (P.aPos j)))
    have hL_eq : ((P.aPos j + P.pref.κ j - 2 : ℕ) : ZMod (P.aPos j)) + 2 =
        ((P.aPos j + P.pref.κ j : ℕ) : ZMod (P.aPos j)) := by
      have h := congrArg (Nat.cast (R := ZMod (P.aPos j)))
        (show P.aPos j + P.pref.κ j - 2 + 2 = P.aPos j + P.pref.κ j by omega)
      simpa only [Nat.cast_add, Nat.cast_ofNat] using h
    have hR_eq : ((P.pref.κ j * (z.val + 2 * P.n) : ℕ) : ZMod (P.aPos j)) + 2 =
        ((P.pref.κ j + 2 * (P.pref.κ j * P.n + 1) : ℕ) : ZMod (P.aPos j)) := by
      have h := congrArg (Nat.cast (R := ZMod (P.aPos j)))
        (show P.pref.κ j * (z.val + 2 * P.n) + 2 =
          P.pref.κ j + 2 * (P.pref.κ j * P.n + 1) by rw [hz1]; ring)
      simpa only [Nat.cast_add, Nat.cast_ofNat] using h
    rw [hL_eq, hR_eq]
    push_cast
    rw [ZMod.natCast_self, zero_add]
    have h0 : ((P.pref.κ j : ZMod (P.aPos j)) * (P.n : ZMod (P.aPos j)) + 1) = 0 := by
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hcompat_zmod
    rw [h0, mul_zero, add_zero]
  · refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff]
    apply add_right_cancel (b := (1 : ZMod (P.aPos j)))
    have hL_eq : ((2 * P.aPos j - 1 : ℕ) : ZMod (P.aPos j)) + 1 =
        ((2 * P.aPos j : ℕ) : ZMod (P.aPos j)) := by
      have h := congrArg (Nat.cast (R := ZMod (P.aPos j)))
        (show 2 * P.aPos j - 1 + 1 = 2 * P.aPos j by omega)
      simpa only [Nat.cast_add, Nat.cast_one] using h
    have hR_eq : ((P.pref.κ j * (z.val + 1 * P.n) : ℕ) : ZMod (P.aPos j)) + 1 =
        ((P.pref.κ j * P.aPos j + (P.pref.κ j * P.n + 1) : ℕ) : ZMod (P.aPos j)) := by
      have h := congrArg (Nat.cast (R := ZMod (P.aPos j)))
        (show P.pref.κ j * (z.val + 1 * P.n) + 1 =
          P.pref.κ j * P.aPos j + (P.pref.κ j * P.n + 1) by rw [hza]; ring)
      simpa only [Nat.cast_add, Nat.cast_one] using h
    rw [hL_eq, hR_eq]
    push_cast
    rw [ZMod.natCast_self, mul_zero, mul_zero, zero_add]
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hcompat_zmod.symm
  · have hz_mod3 : z.val % 3 = 2 := hz_cases.resolve_left hz1
    let idx : Fin (3 * P.t + 1) := ⟨j.1 + 1, by omega⟩
    have ha_idx : P.aNat idx = P.aPos j := by
      dsimp only [aNat, idx]
      have hne : j.1 + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceDIte]; rfl
    have hu_cond := P.cond_i idx z hz
    set u := ((((P.aUnit idx)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) * z).val
    have hu_ne1 : u ≠ 1 := by
      intro hu1
      have h1 : (((P.aUnit idx)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) * z = 1 := by
        rw [← ZMod.natCast_zmod_val ((((P.aUnit idx)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) * z)]
        change (u : ZMod P.n) = 1
        rw [hu1, Nat.cast_one]
      have hz_eq : z = (P.aPos j : ZMod P.n) := by
        calc
          z = (P.aUnit idx : ZMod P.n) *
              ((((P.aUnit idx)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) * z) := by
                rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
          _ = (P.aUnit idx : ZMod P.n) := by rw [h1, mul_one]
          _ = (P.aPos j : ZMod P.n) := by rw [P.aUnit_coe, ha_idx]
      have hval : z.val = P.aPos j := by
        rw [hz_eq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      exact hza hval
    have hu_ne_neg1 : u ≠ P.n - 1 := by
      intro hu_neg
      have h1 : (((P.aUnit idx)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) * z = -1 := by
        have hcast : ((P.n - 1 : ℕ) : ZMod P.n) = -1 := by
          rw [Nat.cast_sub (by have := P.hn_pos; omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
        rw [← ZMod.natCast_zmod_val ((((P.aUnit idx)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) * z)]
        change (u : ZMod P.n) = -1
        rw [hu_neg, hcast]
      have hz_eq : z = -(P.aPos j : ZMod P.n) := by
        calc
          z = (P.aUnit idx : ZMod P.n) *
              ((((P.aUnit idx)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) * z) := by
                rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
          _ = -(P.aUnit idx : ZMod P.n) := by rw [h1, mul_neg_one]
          _ = -(P.aPos j : ZMod P.n) := by rw [P.aUnit_coe, ha_idx]
      have ha_ne0 : (P.aPos j : ZMod P.n) ≠ 0 := by
        intro h0
        have := Nat.le_of_dvd ha_pos ((ZMod.natCast_eq_zero_iff _ _).mp h0)
        omega
      have hval : z.val = P.n - P.aPos j := by
        rw [hz_eq, ZMod.neg_val, ite_eq_right ha_ne0, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      omega
    have hu_mod3 : u % 3 = 2 := by
      rcases hu_cond with h1 | h2 | ⟨_, _, hmod⟩
      · exact absurd h1 hu_ne1
      · exact absurd h2 hu_ne_neg1
      · exact hmod
    obtain ⟨hdvd, hval⟩ := P.inv_aPos_mul_val j hz0 hz_lt
    rw [ZMod.natCast_zmod_val] at hval
    have hu_eq : u = (z.val + P.e j z.val * P.n) / P.aPos j := hval
    have hmul : P.aPos j * u = z.val + P.e j z.val * P.n := by
      rw [hu_eq]; exact Nat.mul_div_cancel' hdvd
    have he_mod3 : P.e j z.val % 3 = 2 := by
      have hm := congrArg (· % 3) hmul
      have hL3 : (P.aPos j * u) % 3 = 1 := by rw [Nat.mul_mod, ha_mod3, hu_mod3]
      have hR3 : (z.val + P.e j z.val * P.n) % 3 = (2 + P.e j z.val % 3) % 3 := by
        rw [Nat.add_mod, Nat.mul_mod, hz_mod3, P.hn_mod3, mul_one, Nat.mod_mod]
      rw [hL3, hR3] at hm
      omega
    have he_lt := P.e_lt j z.val
    have he_mod5 : P.e j z.val % 5 = z.val % 5 := by
      have h1 : P.e j z.val ≡ P.pref.κ j * z.val [MOD P.aPos j] := Nat.mod_modEq _ _
      have h2 : P.e j z.val ≡ P.pref.κ j * z.val [MOD 5] :=
        h1.of_dvd ⟨P.pref.d j, rfl⟩
      rw [Nat.ModEq, Nat.mul_mod, hκ_mod5, one_mul, Nat.mod_mod] at h2
      exact h2
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff]
    apply add_right_cancel (b := (1 : ZMod (P.aPos j)))
    have hL_eq : ((P.aPos j + P.e j z.val - 1 : ℕ) : ZMod (P.aPos j)) + 1 =
        ((P.aPos j + P.e j z.val : ℕ) : ZMod (P.aPos j)) := by
      have h := congrArg (Nat.cast (R := ZMod (P.aPos j)))
        (show P.aPos j + P.e j z.val - 1 + 1 = P.aPos j + P.e j z.val by omega)
      simpa only [Nat.cast_add, Nat.cast_one] using h
    have hR_eq : ((P.pref.κ j * (z.val + 1 * P.n) : ℕ) : ZMod (P.aPos j)) + 1 =
        ((P.pref.κ j * z.val + (P.pref.κ j * P.n + 1) : ℕ) : ZMod (P.aPos j)) := by
      have h := congrArg (Nat.cast (R := ZMod (P.aPos j)))
        (show P.pref.κ j * (z.val + 1 * P.n) + 1 =
          P.pref.κ j * z.val + (P.pref.κ j * P.n + 1) by ring)
      simpa only [Nat.cast_add, Nat.cast_one] using h
    have he_zmod : (P.e j z.val : ZMod (P.aPos j)) =
        ((P.pref.κ j * z.val : ℕ) : ZMod (P.aPos j)) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_modEq _ _)
    rw [hL_eq, hR_eq]
    push_cast
    rw [ZMod.natCast_self, zero_add]
    have h0 : ((P.pref.κ j : ZMod (P.aPos j)) * (P.n : ZMod (P.aPos j)) + 1) = 0 := by
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hcompat_zmod
    rw [h0, add_zero]
    simpa [Nat.cast_mul] using he_zmod

/-- CRT construction of generic residue classes `ρ₁, ρ₃ (mod L)` with `2ρ₁ + ρ₃ ≡ W [MOD L]`. -/
private lemma word_crt_classes {r : ℕ} (P : Params r) (z : ZMod P.n) (hz : z ∈ P.S)
    (hz0 : 0 < z.val) (hz_half : 2 * z.val < P.n) :
    ∃ (W ρ1 ρ3 : ℕ), P.n < W ∧ W ≤ 2 * P.n + 1 ∧ (W : ZMod P.n) = z ∧
      ρ1 < P.L ∧ ρ3 < P.L ∧ P.IsGeneric ρ1 ∧ P.IsGeneric ρ3 ∧
      ρ1 + ρ1 + ρ3 ≡ W [MOD P.L] := by
  let c : ℕ := if z.val = 1 then 2 else 1
  let W : ℕ := z.val + c * P.n
  have hz_cases : z.val = 1 ∨ z.val % 3 = 2 := by
    have h0 := P.cond_i ⟨0, by omega⟩ z hz
    have ha0 : P.aNat ⟨0, by omega⟩ = 1 := by simp [aNat]
    have hinv0 : (((P.aUnit ⟨0, by omega⟩)⁻¹ : (ZMod P.n)ˣ) : ZMod P.n) = 1 := by
      have h2 := P.aUnit_inv_mul_self ⟨0, by omega⟩
      rw [ha0, Nat.cast_one, mul_one] at h2
      exact h2
    dsimp only at h0
    rw [hinv0, one_mul] at h0
    rcases h0 with h1 | h2 | ⟨_, _, hmod⟩
    · exact Or.inl h1
    · omega
    · exact Or.inr hmod
  have hW_gt : P.n < W := by dsimp only [W, c]; split_ifs <;> omega
  have hW_le : W ≤ 2 * P.n + 1 := by dsimp only [W, c]; split_ifs <;> omega
  have hW_cast : (W : ZMod P.n) = z := by
    dsimp only [W]
    push_cast
    rw [ZMod.natCast_self, mul_zero, add_zero, ZMod.natCast_zmod_val]
  have hW_mod3 : W % 3 = 0 := by
    have hn3 := P.hn_mod3
    dsimp only [W, c]
    split_ifs with hz1
    · rw [hz1]; omega
    · have := hz_cases.resolve_left hz1; omega
  let M : Fin (3 * P.t) → ℕ := fun j =>
    if z.val = 1 then P.aPos j + P.pref.κ j - 2
    else if z.val = P.aPos j then 2 * P.aPos j - 1
    else P.aPos j + P.e j z.val - 1
  have hM : ∀ j, P.aPos j < M j ∧ M j < 2 * P.aPos j ∧ M j % 3 = 0 ∧
      M j % 5 = (z.val + 5 - c) % 5 ∧ M j ≡ P.pref.κ j * W [MOD P.aPos j] :=
    fun j => P.word_crt_M_props z hz hz0 hz_half j
  let E1 : Fin (3 * P.t) → ℕ := fun j => 2 + 15 * ((M j / 3 - 2) / 15)
  let E3 : Fin (3 * P.t) → ℕ := fun j => M j - 2 * E1 j
  have hE_props : ∀ j, E1 j < P.aPos j ∧ E3 j < P.aPos j ∧
      E1 j % 3 = 2 ∧ E3 j % 3 = 2 ∧ E1 j % 5 = 2 ∧
      E3 j % 5 = (z.val + 6 - c) % 5 ∧ 2 * E1 j + E3 j = M j := by
    intro j
    obtain ⟨hM_gt, hM_lt, hM3, hM5, _⟩ := hM j
    have ha_ge := P.haPos_ge j
    set m := M j / 3
    have h3m : M j = 3 * m := by omega
    set qm := (m - 2) / 15
    set bm := (m - 2) % 15
    have hbm_lt : bm < 15 := Nat.mod_lt _ (by omega)
    have hm_eq : m = 2 + 15 * qm + bm := by
      have hdiv := Nat.div_add_mod (m - 2) 15
      omega
    have hE1_eq : E1 j = 2 + 15 * qm := rfl
    have hE3_eq : E3 j = E1 j + 3 * bm := by
      dsimp only [E3]; omega
    have hsum : 2 * E1 j + E3 j = M j := by omega
    have hE1_lt : E1 j < P.aPos j := by omega
    have hE3_lt : E3 j < P.aPos j := by omega
    have hc_le : c ≤ 2 := by dsimp only [c]; split_ifs <;> omega
    refine ⟨hE1_lt, hE3_lt, by omega, by omega, by omega, by omega, hsum⟩
  obtain ⟨ρ1, hρ1_lt, hρ1_3, hρ1_5, hρ1_e⟩ := P.exists_crt_L 2 2 E1
    (fun j => (hE_props j).2.2.2.2.1) (fun j => (hE_props j).1)
  obtain ⟨ρ3, hρ3_lt, hρ3_3, hρ3_5, hρ3_e⟩ := P.exists_crt_L 2 (z.val + 6 - c) E3
    (fun j => (hE_props j).2.2.2.2.2.1) (fun j => (hE_props j).2.1)
  have hρ1_gen : P.IsGeneric ρ1 :=
    ⟨by omega, fun j => by rw [hρ1_e j]; exact (hE_props j).2.2.1⟩
  have hρ3_gen : P.IsGeneric ρ3 :=
    ⟨by omega, fun j => by rw [hρ3_e j]; exact (hE_props j).2.2.2.1⟩
  have hmod3 : ρ1 + ρ1 + ρ3 ≡ W [MOD 3] := by
    rw [Nat.ModEq]; omega
  have hmod5 : ρ1 + ρ1 + ρ3 ≡ W [MOD 5] := by
    have hn5 := P.hn_mod5
    rw [Nat.ModEq]
    dsimp only [W, c] at hρ3_5 ⊢
    split_ifs at hρ3_5 ⊢ <;> omega
  have hmod_d : ∀ j : Fin (3 * P.t), ρ1 + ρ1 + ρ3 ≡ W [MOD P.pref.d j] := by
    intro j
    have h1 : P.pref.κ j * ρ1 ≡ E1 j [MOD P.aPos j] := by
      rw [← hρ1_e j]; exact (Nat.mod_modEq _ _).symm
    have h3 : P.pref.κ j * ρ3 ≡ E3 j [MOD P.aPos j] := by
      rw [← hρ3_e j]; exact (Nat.mod_modEq _ _).symm
    have hsum_a : P.pref.κ j * (ρ1 + ρ1 + ρ3) ≡ P.pref.κ j * W [MOD P.aPos j] := by
      have hl : P.pref.κ j * (ρ1 + ρ1 + ρ3) =
          P.pref.κ j * ρ1 + P.pref.κ j * ρ1 + P.pref.κ j * ρ3 := by ring
      rw [hl]
      have hadd := (h1.add h1).add h3
      have hEsum : E1 j + E1 j + E3 j = M j := by
        have := (hE_props j).2.2.2.2.2.2; omega
      rw [hEsum] at hadd
      exact hadd.trans (hM j).2.2.2.2
    have hsum_d : P.pref.κ j * (ρ1 + ρ1 + ρ3) ≡ P.pref.κ j * W [MOD P.pref.d j] :=
      hsum_a.of_dvd ⟨5, by dsimp [aPos]; ring⟩
    exact Nat.ModEq.cancel_left_of_coprime (P.pref.hκ_coprime_d P.hq_ge j).symm hsum_d
  have hmod_prod : ρ1 + ρ1 + ρ3 ≡ W [MOD ∏ j : Fin (3 * P.t), P.pref.d j] :=
    modEq_prod_of_pairwise_coprime P.pref.hd_pairwise_coprime hmod_d
  have hcop5_prod : Nat.Coprime 5 (∏ j : Fin (3 * P.t), P.pref.d j) :=
    Nat.Coprime.prod_right fun j _ => (P.pref.hd_coprime_5 j).symm
  have hmod_Pprod : ρ1 + ρ1 + ρ3 ≡ W [MOD P.Pprod] :=
    modEq_mul_of_coprime hcop5_prod hmod5 hmod_prod
  have hcop3_Pprod : Nat.Coprime 3 P.Pprod :=
    Nat.Coprime.mul_right (by decide)
      (Nat.Coprime.prod_right fun j _ => (P.pref.hd_coprime_3 j).symm)
  have hmod_L : ρ1 + ρ1 + ρ3 ≡ W [MOD P.L] :=
    modEq_mul_of_coprime hcop3_Pprod hmod3 hmod_Pprod
  exact ⟨W, ρ1, ρ3, hW_gt, hW_le, hW_cast, hρ1_lt, hρ3_lt, hρ1_gen, hρ3_gen, hmod_L⟩

/-- Lemma 7.1: Any `z ∈ J` admits a 3-step word in `S` avoiding any forbidden set of size
`≤ 6 * r + 2`. -/
lemma exists_word_avoiding {r : ℕ} (P : Params r) (z : ZMod P.n) (hz : z ∈ P.S)
    (hz0 : 0 < z.val) (hz_half : 2 * z.val < P.n)
    (F : Finset (ZMod P.n)) (hF : F.card ≤ 6 * r + 2) :
    ∃ s1 s2 s3 : ZMod P.n,
      s1 ∈ P.S ∧ s2 ∈ P.S ∧ s3 ∈ P.S ∧
      s1 + s2 + s3 = z ∧ s1 ∉ F ∧ s2 ∉ F ∧ s3 ∉ F := by
  obtain ⟨W, ρ1, ρ3, hW_gt, hW_le, hW_cast, hρ1_lt, _, hρ1_gen, hρ3_gen, hmod_L⟩ :=
    P.word_crt_classes z hz hz0 hz_half
  have hq := P.hq_ge
  have hL := P.hL_ge
  have hgt := P.hn_gt_L
  have hspan_bound : 24 * ((12 * r + 8) * P.L + 1) < P.n := by
    have h1 : 4 * 15 * P.L ≤ (3 * P.t + 1) * P.L ^ 2 := by
      have hL15 : 15 * P.L ≤ P.L ^ 2 := by nlinarith
      nlinarith
    have h2 : 60000 * (r + 1) * P.L ≤ 1000 * (r + 1) * (3 * P.t + 1) * P.L ^ 2 := by
      have := Nat.mul_le_mul_left (1000 * (r + 1)) h1
      linarith
    have h3 : 24 * (12 * r + 8) * P.L + 24 ≤ 60000 * (r + 1) * P.L := by nlinarith
    linarith
  let lo : ℕ := W / 3 - P.n / 24
  let k0 : ℕ := lo / P.L + 1
  let cand : Fin (12 * r + 7) → ℕ := fun k => ρ1 + (k0 + k.1) * P.L
  have hcand_bounds : ∀ k : Fin (12 * r + 7),
      W / 3 - P.n / 24 < cand k ∧ cand k < W / 3 := by
    intro k
    have hk_lt := k.2
    have hlo_lt : lo < k0 * P.L := by
      have hdiv := Nat.div_add_mod lo P.L
      have hmod := Nat.mod_lt lo P.hL_pos
      dsimp only [k0]
      nlinarith
    have hk0_le : k0 * P.L ≤ lo + P.L := by
      have hdiv := Nat.div_mul_le_self lo P.L
      dsimp only [k0]
      nlinarith
    have hcand_ge : k0 * P.L ≤ cand k := by
      dsimp only [cand]
      have : k0 * P.L ≤ (k0 + k.1) * P.L := Nat.mul_le_mul_right P.L (Nat.le_add_right k0 k.1)
      omega
    have hcand_lt : cand k < lo + (12 * r + 8) * P.L := by
      dsimp only [cand]
      have hk_le : k.1 * P.L ≤ (12 * r + 6) * P.L :=
        Nat.mul_le_mul_right P.L (by omega)
      nlinarith
    have hspan_lt : (12 * r + 8) * P.L < P.n / 24 := by omega
    refine ⟨by omega, ?_⟩
    have : P.n / 24 ≤ W / 3 := by omega
    dsimp only [lo] at hcand_lt
    omega
  have hcand_mod : ∀ k, cand k ≡ ρ1 [MOD P.L] := fun k => by
    dsimp only [cand]
    rw [Nat.ModEq, Nat.add_mod, Nat.mul_mod_left, add_zero, Nat.mod_mod]
  let F' : Finset (ZMod P.n) := insert ((P.n / 2 : ℕ) : ZMod P.n) F
  have hF'_card : F'.card ≤ 6 * r + 3 := by
    have := Finset.card_insert_le ((P.n / 2 : ℕ) : ZMod P.n) F
    dsimp only [F']
    omega
  let f1 : Fin (12 * r + 7) → ZMod P.n := fun k => (cand k : ZMod P.n)
  have hf1_inj : Function.Injective f1 := by
    intro k1 k2 heq
    have h1 := (hcand_bounds k1).2
    have h2 := (hcand_bounds k2).2
    have hval := congrArg ZMod.val heq
    dsimp only [f1] at hval
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
    have hk_eq : k1.1 = k2.1 := by
      dsimp only [cand] at hval
      have hmul : (k0 + k1.1) * P.L = (k0 + k2.1) * P.L := by omega
      have hadd := Nat.eq_of_mul_eq_mul_right P.hL_pos hmul
      omega
    exact Fin.ext hk_eq
  have hex_k1 : ∃ k1 : Fin (12 * r + 7), f1 k1 ∉ F' := by
    by_contra hnone
    push Not at hnone
    have hsub : Finset.univ.image f1 ⊆ F' := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      exact hnone k
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hf1_inj, Finset.card_fin] at hcard
    omega
  obtain ⟨k1, hk1⟩ := hex_k1
  let f2 : Fin (12 * r + 7) → ZMod P.n := fun k => z - f1 k1 - f1 k
  have hf2_inj : Function.Injective f2 := by
    intro a b hab
    dsimp only [f2] at hab
    have : f1 a = f1 b := by linear_combination -hab
    exact hf1_inj this
  have hex_k2 : ∃ k2 : Fin (12 * r + 7), f1 k2 ∉ F' ∧ f2 k2 ∉ F' := by
    let bad1 := Finset.univ.filter (fun k : Fin (12 * r + 7) => f1 k ∈ F')
    let bad2 := Finset.univ.filter (fun k : Fin (12 * r + 7) => f2 k ∈ F')
    have hcard1 : bad1.card ≤ F'.card := by
      have hsub : bad1.image f1 ⊆ F' := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
        exact (Finset.mem_filter.mp hk).2
      simpa [Finset.card_image_of_injective _ hf1_inj] using Finset.card_le_card hsub
    have hcard2 : bad2.card ≤ F'.card := by
      have hsub : bad2.image f2 ⊆ F' := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
        exact (Finset.mem_filter.mp hk).2
      simpa [Finset.card_image_of_injective _ hf2_inj] using Finset.card_le_card hsub
    have hunion : (bad1 ∪ bad2).card < (Finset.univ : Finset (Fin (12 * r + 7))).card := by
      have hu := Finset.card_union_le bad1 bad2
      rw [Finset.card_fin]
      omega
    obtain ⟨k2, _, hk2_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion
    refine ⟨k2, ?_, ?_⟩
    · intro h1
      exact hk2_not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
    · intro h2
      exact hk2_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
  obtain ⟨k2, hk2_1, hk2_2⟩ := hex_k2
  have hno_inv : ∀ x : ℕ, 0 < x → x < P.n → (x : ZMod P.n) ∉ F' →
      (x : ZMod P.n) + (x : ZMod P.n) ≠ 0 := by
    intro x hx0 hxn hxF hinv
    have hcast : ((2 * x : ℕ) : ZMod P.n) = 0 := by simpa [two_mul] using hinv
    rcases (ZMod.natCast_eq_zero_iff _ _).mp hcast with ⟨c, hc⟩
    have hc1 : c = 1 := by
      rcases (show c = 0 ∨ c = 1 ∨ 2 ≤ c by omega) with rfl | rfl | hc2 <;> nlinarith
    have hx_half : x = P.n / 2 := by subst hc1; omega
    exact hxF (by rw [hx_half]; exact Finset.mem_insert_self _ _)
  let s1Nat : ℕ := cand k1
  let s2Nat : ℕ := cand k2
  let s3Nat : ℕ := W - s1Nat - s2Nat
  have hb1 := hcand_bounds k1
  have hb2 := hcand_bounds k2
  have hs1_pos : 0 < s1Nat := by omega
  have hs1_lt : s1Nat < P.n := by omega
  have hs2_pos : 0 < s2Nat := by omega
  have hs2_lt : s2Nat < P.n := by omega
  have hs3_pos : 0 < s3Nat := by dsimp only [s3Nat]; omega
  have hs3_lt : s3Nat < P.n := by dsimp only [s3Nat]; omega
  have hsum_nat : s1Nat + s2Nat + s3Nat = W := by dsimp only [s3Nat]; omega
  have hs3_cast : (s3Nat : ZMod P.n) = f2 k2 := by
    have h1 : (s1Nat : ZMod P.n) + (s2Nat : ZMod P.n) + (s3Nat : ZMod P.n) = z := by
      rw [← Nat.cast_add, ← Nat.cast_add, hsum_nat, hW_cast]
    dsimp only [f2, f1]
    linear_combination h1
  have hs1_inS : (s1Nat : ZMod P.n) ∈ P.S :=
    P.mem_S_of_isGeneric hs1_pos hs1_lt ((P.isGeneric_of_modEq (hcand_mod k1)).mpr hρ1_gen)
      (hno_inv s1Nat hs1_pos hs1_lt hk1)
  have hs2_inS : (s2Nat : ZMod P.n) ∈ P.S :=
    P.mem_S_of_isGeneric hs2_pos hs2_lt ((P.isGeneric_of_modEq (hcand_mod k2)).mpr hρ1_gen)
      (hno_inv s2Nat hs2_pos hs2_lt hk2_1)
  have hs3_mod : s3Nat ≡ ρ3 [MOD P.L] := by
    have h1 : s1Nat + s2Nat + s3Nat ≡ ρ1 + ρ1 + ρ3 [MOD P.L] := by
      rw [hsum_nat]; exact hmod_L.symm
    have h2 : s1Nat + s2Nat + ρ3 ≡ ρ1 + ρ1 + ρ3 [MOD P.L] :=
      ((hcand_mod k1).add (hcand_mod k2)).add_right ρ3
    exact Nat.ModEq.add_left_cancel' (s1Nat + s2Nat) (h1.trans h2.symm)
  have hs3_notF' : (s3Nat : ZMod P.n) ∉ F' := by rwa [hs3_cast]
  have hs3_inS : (s3Nat : ZMod P.n) ∈ P.S :=
    P.mem_S_of_isGeneric hs3_pos hs3_lt ((P.isGeneric_of_modEq hs3_mod).mpr hρ3_gen)
      (hno_inv s3Nat hs3_pos hs3_lt hs3_notF')
  refine ⟨(s1Nat : ZMod P.n), (s2Nat : ZMod P.n), (s3Nat : ZMod P.n),
    hs1_inS, hs2_inS, hs3_inS, ?_, ?_, ?_, ?_⟩
  · rw [← Nat.cast_add, ← Nat.cast_add, hsum_nat, hW_cast]
  · exact fun h => hk1 (Finset.mem_insert_of_mem h)
  · exact fun h => hk2_1 (Finset.mem_insert_of_mem h)
  · exact fun h => hs3_notF' (Finset.mem_insert_of_mem h)

/-- Condition (iii): `r` pairwise sign-disjoint 3-step words in `S` summing to `s`. -/
lemma cond_iii {r : ℕ} (P : Params r) :
    ∀ s ∈ P.S, 0 < s.val → 2 * s.val < P.n →
      ∃ w : Fin r → Fin 3 → ZMod P.n,
        (∀ m k, w m k ∈ P.S) ∧
        (∀ m, w m 0 + w m 1 + w m 2 = s) ∧
        (∀ m k, w m k ≠ s ∧ w m k ≠ -s) ∧
        (∀ m1 m2, m1 ≠ m2 → ∀ k1 k2, w m1 k1 ≠ w m2 k2 ∧ w m1 k1 ≠ -(w m2 k2)) := by
  intro s hs hs0 hs_half
  suffices h : ∀ m : ℕ, m ≤ r →
      ∃ w : Fin m → Fin 3 → ZMod P.n,
        (∀ i k, w i k ∈ P.S) ∧
        (∀ i, w i 0 + w i 1 + w i 2 = s) ∧
        (∀ i k, w i k ≠ s ∧ w i k ≠ -s) ∧
        (∀ i1 i2, i1 ≠ i2 → ∀ k1 k2, w i1 k1 ≠ w i2 k2 ∧ w i1 k1 ≠ -(w i2 k2)) from
    h r le_rfl
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro hm
    obtain ⟨w, hwS, hwSum, hwNe, hwDisj⟩ := ih (by omega)
    let F : Finset (ZMod P.n) :=
      ({s, -s} : Finset (ZMod P.n)) ∪
        Finset.univ.biUnion (fun i : Fin m =>
          Finset.univ.biUnion (fun k : Fin 3 => ({w i k, -(w i k)} : Finset (ZMod P.n))))
    have hF_card : F.card ≤ 6 * r + 2 := by
      have h1 := Finset.card_union_le ({s, -s} : Finset (ZMod P.n))
        (Finset.univ.biUnion (fun i : Fin m =>
          Finset.univ.biUnion (fun k : Fin 3 => ({w i k, -(w i k)} : Finset (ZMod P.n)))))
      have hpair : ({s, -s} : Finset (ZMod P.n)).card ≤ 2 := Finset.card_le_two
      have hbi : (Finset.univ.biUnion (fun i : Fin m =>
          Finset.univ.biUnion (fun k : Fin 3 =>
            ({w i k, -(w i k)} : Finset (ZMod P.n))))).card ≤ 6 * m := by
        calc
          _ ≤ ∑ i : Fin m, (Finset.univ.biUnion (fun k : Fin 3 =>
                ({w i k, -(w i k)} : Finset (ZMod P.n)))).card := Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin m, 6 := by
                refine Finset.sum_le_sum fun i _ => ?_
                calc
                  _ ≤ ∑ k : Fin 3, ({w i k, -(w i k)} : Finset (ZMod P.n)).card :=
                        Finset.card_biUnion_le
                  _ ≤ ∑ _k : Fin 3, 2 := Finset.sum_le_sum fun k _ => Finset.card_le_two
                  _ = 6 := by simp
          _ = 6 * m := by simp [mul_comm]
      dsimp only [F]
      omega
    obtain ⟨s1, s2, s3, hs1S, hs2S, hs3S, hsum, hs1F, hs2F, hs3F⟩ :=
      P.exists_word_avoiding s hs hs0 hs_half F hF_card
    let row : Fin 3 → ZMod P.n := fun k =>
      if k.1 = 0 then s1 else if k.1 = 1 then s2 else s3
    have hrowS : ∀ k, row k ∈ P.S := by
      intro k; fin_cases k <;> simp [row, hs1S, hs2S, hs3S]
    have hrowF : ∀ k, row k ∉ F := by
      intro k; fin_cases k <;> simp [row, hs1F, hs2F, hs3F]
    let w' : Fin (m + 1) → Fin 3 → ZMod P.n := fun i =>
      if hi : i.1 < m then w ⟨i.1, hi⟩ else row
    refine ⟨w', ?_, ?_, ?_, ?_⟩
    · intro i k
      dsimp only [w']
      split_ifs with hi
      · exact hwS ⟨i.1, hi⟩ k
      · exact hrowS k
    · intro i
      dsimp only [w']
      split_ifs with hi
      · exact hwSum ⟨i.1, hi⟩
      · simpa [row] using hsum
    · intro i k
      dsimp only [w']
      split_ifs with hi
      · exact hwNe ⟨i.1, hi⟩ k
      · have hnot := hrowF k
        refine ⟨fun heq => hnot ?_, fun heq => hnot ?_⟩
        · exact Finset.mem_union_left _ (by simp [heq])
        · exact Finset.mem_union_left _ (by simp [heq])
    · intro i1 i2 hij k1 k2
      dsimp only [w']
      split_ifs with h1 h2 h3
      · exact hwDisj ⟨i1.1, h1⟩ ⟨i2.1, h2⟩
          (fun heq => hij (Fin.ext (by simpa using congrArg Fin.val heq))) k1 k2
      · have hnot := hrowF k2
        have hmem1 : w ⟨i1.1, h1⟩ k1 ∈ F :=
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨i1.1, h1⟩, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨k1, Finset.mem_univ _, by simp⟩⟩)
        have hmem2 : -(w ⟨i1.1, h1⟩ k1) ∈ F :=
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨i1.1, h1⟩, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨k1, Finset.mem_univ _, by simp⟩⟩)
        refine ⟨fun heq => hnot (heq ▸ hmem1), fun heq => hnot ?_⟩
        have : row k2 = -(w ⟨i1.1, h1⟩ k1) := by rw [heq, neg_neg]
        rwa [this]
      · have hnot := hrowF k1
        have hmem1 : w ⟨i2.1, h3⟩ k2 ∈ F :=
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨i2.1, h3⟩, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨k2, Finset.mem_univ _, by simp⟩⟩)
        have hmem2 : -(w ⟨i2.1, h3⟩ k2) ∈ F :=
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨i2.1, h3⟩, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨k2, Finset.mem_univ _, by simp⟩⟩)
        exact ⟨fun heq => hnot (heq ▸ hmem1), fun heq => hnot (heq ▸ hmem2)⟩
      · exact absurd (Fin.ext (by omega)) hij

end Params

/-- Main Theorem of Part B: For every `r ≥ 1`, there exists cyclic arithmetic data
satisfying all four conditions of Theorem 2.1 for `k = 4`. -/
theorem exists_cyclicData (r : ℕ) (hr : 1 ≤ r) : Nonempty (WS42Common.CyclicData r) := by
  obtain ⟨P⟩ := Params.exists_params r hr
  exact ⟨{
    t := P.t
    ht := P.ht
    n := P.n
    hn_pos := P.hn_pos
    hn_mod3 := P.hn_mod3
    hq_dvd := P.hn_dvd_q
    hq_lt := P.hq_lt_n
    a := P.aUnit
    a_distinct := P.a_distinct
    S := P.S
    S_symm := P.S_symm
    S_no_zero := P.S_no_zero
    S_no_inv := P.S_no_inv
    S_has_a := P.S_has_a
    cond_i := P.cond_i
    cond_ii := P.cond_ii
    cond_iii := P.cond_iii
    cond_iv := P.cond_iv
  }⟩

end WS42K4Arith

end

/-! ### Upstream module `Erdos944/Ws42KGe5.lean` -/

section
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

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-! # WS42 Part C: Higher-Color (k ≥ 5) Circulant Graph Construction -/

namespace WS42KGe5

open _root_.SimpleGraph

/-! ## Section 1: Parameters, Cyclic Distance, and Circulant Graph -/

/-- Period length `n_{k,m}` of the Jensen-type coloring. -/
def periodL (k m : ℕ) : ℕ :=
  if k % 2 = 1 then (k - 1) * m else 2 * (k - 1) * m

/-- Number of vertices `N = q * L + 1` of the circulant graph `G_{k,m,q}`. -/
def orderN (k m q : ℕ) : ℕ :=
  q * periodL k m + 1

/-- Parameter `m` chosen large enough for `k ≥ 5` and `r ≥ 1`. -/
def mParam (k r : ℕ) : ℕ :=
  if k = 5 then 18 * r + 20 else 18 * r + 3

/-- Parameter `q = 24 * r + 12` (a multiple of `4`). -/
def qParam (r : ℕ) : ℕ :=
  24 * r + 12

lemma periodL_odd {k m : ℕ} (h : k % 2 = 1) : periodL k m = (k - 1) * m := by
  simp [periodL, h]

lemma periodL_even {k m : ℕ} (h : k % 2 = 0) : periodL k m = 2 * (k - 1) * m := by
  simp [periodL, h]

lemma periodL_pos {k m : ℕ} (hk : 5 ≤ k) (hm : 1 ≤ m) : 0 < periodL k m := by
  have hk1 : 4 ≤ k - 1 := by omega
  unfold periodL
  split_ifs <;> nlinarith

lemma two_mul_m_dvd_periodL {k m : ℕ} : 2 * m ∣ periodL k m := by
  unfold periodL
  split_ifs with h
  · refine ⟨(k - 1) / 2, ?_⟩
    have : 2 * ((k - 1) / 2) = k - 1 := by omega
    nlinarith
  · refine ⟨k - 1, ?_⟩
    ring

lemma periodL_even_nat {k m : ℕ} : periodL k m % 2 = 0 := by
  obtain ⟨t, ht⟩ := two_mul_m_dvd_periodL (k := k) (m := m)
  rw [ht]
  have : 2 * m * t = 2 * (m * t) := by ring
  omega

lemma two_mul_m_lt_periodL {k m : ℕ} (hk : 5 ≤ k) (hm : 1 ≤ m) :
    2 * m < periodL k m := by
  have hk1 : 4 ≤ k - 1 := by omega
  unfold periodL
  split_ifs <;> nlinarith

lemma orderN_pos (k m q : ℕ) : 0 < orderN k m q := by
  unfold orderN; omega

/-- Cyclic distance on `ZMod N`. -/
def dN (N : ℕ) (u v : ZMod N) : ℕ :=
  min (v - u).val (u - v).val

lemma dN_comm (N : ℕ) (u v : ZMod N) : dN N u v = dN N v u :=
  min_comm _ _

lemma dN_self (N : ℕ) (u : ZMod N) : dN N u u = 0 := by
  simp [dN]

lemma dN_add_right (N : ℕ) (u v a : ZMod N) : dN N (u + a) (v + a) = dN N u v := by
  simp [dN]

lemma dN_sub_left (N : ℕ) (a u v : ZMod N) : dN N (a - u) (a - v) = dN N u v := by
  have h1 : (a - v) - (a - u) = u - v := by ring
  have h2 : (a - u) - (a - v) = v - u := by ring
  simp [dN, h1, h2, min_comm]

lemma zmod_neg_val {N : ℕ} [NeZero N] (x : ZMod N) (hx : x ≠ 0) :
    (-x).val = N - x.val := by
  have hlt : x.val < N := ZMod.val_lt x
  have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun h0 => hx ((ZMod.val_eq_zero x).mp h0))
  have hsub : ((-x : ZMod N) : ZMod N) = ((N - x.val : ℕ) : ZMod N) := by
    rw [Nat.cast_sub (le_of_lt hlt), ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
  rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

lemma dN_natCast_of_le {N : ℕ} [NeZero N] {a b : ℕ} (hab : a ≤ b) (hdiff : b - a ≤ N / 2) :
    dN N (a : ZMod N) (b : ZMod N) = b - a := by
  have hlt : b - a < N := by
    have hN := NeZero.pos N
    omega
  have hba : ((b : ZMod N) - (a : ZMod N)).val = b - a := by
    have : (b : ZMod N) - (a : ZMod N) = ((b - a : ℕ) : ZMod N) := by
      rw [Nat.cast_sub hab]
    rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  unfold dN
  rw [hba]
  by_cases h0 : b - a = 0
  · have : a = b := by omega
    subst this; simp
  · have hne : (b : ZMod N) - (a : ZMod N) ≠ 0 := by
      intro heq
      have := congrArg ZMod.val heq
      rw [hba, ZMod.val_zero] at this
      exact h0 this
    have hab' : ((a : ZMod N) - (b : ZMod N)).val = N - (b - a) := by
      have : (a : ZMod N) - (b : ZMod N) = -((b : ZMod N) - (a : ZMod N)) := by ring
      rw [this, zmod_neg_val _ hne, hba]
    rw [hab']
    omega

lemma dN_natCast_eq_min {N : ℕ} [NeZero N] {a b : ℕ} (hab : a < b) (hb : b < N) :
    dN N (a : ZMod N) (b : ZMod N) = min (b - a) (N - (b - a)) := by
  have hlt : b - a < N := by omega
  have hba : ((b : ZMod N) - (a : ZMod N)).val = b - a := by
    rw [← Nat.cast_sub (le_of_lt hab), ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hne : (b : ZMod N) - (a : ZMod N) ≠ 0 := by
    intro heq
    have := congrArg ZMod.val heq
    rw [hba, ZMod.val_zero] at this
    omega
  have hab' : ((a : ZMod N) - (b : ZMod N)).val = N - (b - a) := by
    have : (a : ZMod N) - (b : ZMod N) = -((b : ZMod N) - (a : ZMod N)) := by ring
    rw [this, zmod_neg_val _ hne, hba]
  unfold dN
  rw [hba, hab']

/-- Distance set `D_1`: odd distances `< 2 * m`. -/
def InD1 (m d : ℕ) : Prop :=
  d < 2 * m ∧ d % 2 = 1

/-- Distance set `D_2`: shifted intervals by multiples of `L`. -/
def InD2 (k m q d : ℕ) : Prop :=
  ∃ q' < q / 2,
    if k % 2 = 1 then
      2 * m + q' * periodL k m ≤ d ∧ d ≤ (k - 3) * m + 1 + q' * periodL k m
    else
      2 * m + q' * periodL k m ≤ d ∧ d ≤ (k - 4) * m + 2 + q' * periodL k m

/-- Distance set `D_3`: additional shifted intervals for even `k`. -/
def InD3 (k m q d : ℕ) : Prop :=
  k % 2 = 0 ∧ ∃ q' < q / 2,
    (k + 2) * m - 1 + q' * periodL k m ≤ d ∧ d ≤ (2 * k - 4) * m + 1 + q' * periodL k m

/-- Combined circulant distance set `D = D_1 ∪ D_2 ∪ D_3`. -/
def InD (k m q d : ℕ) : Prop :=
  InD1 m d ∨ InD2 k m q d ∨ InD3 k m q d

instance (m d : ℕ) : Decidable (InD1 m d) := by unfold InD1; infer_instance
instance (k m q d : ℕ) : Decidable (InD2 k m q d) := by unfold InD2; infer_instance
instance (k m q d : ℕ) : Decidable (InD3 k m q d) := by unfold InD3; infer_instance
instance (k m q d : ℕ) : Decidable (InD k m q d) := by unfold InD; infer_instance

lemma not_inD_zero {k m q : ℕ} (hk : 5 ≤ k) (hm : 1 ≤ m) : ¬ InD k m q 0 := by
  rintro (⟨_, hodd⟩ | ⟨q', _, h⟩ | ⟨_, q', _, h1, _⟩)
  · omega
  · split_ifs at h <;> omega
  · have : 7 ≤ (k + 2) * m := by nlinarith
    omega

/-- The circulant graph `G_{k,m,q}` on `ZMod (orderN k m q)`. -/
def circGraph (k m q : ℕ) (hk : 5 ≤ k) (hm : 1 ≤ m) :
    SimpleGraph (ZMod (orderN k m q)) where
  Adj u v := InD k m q (dN (orderN k m q) u v)
  symm := ⟨fun _ _ h => by rwa [dN_comm]⟩
  loopless := ⟨fun u h => by rw [dN_self] at h; exact not_inD_zero hk hm h⟩

instance (k m q : ℕ) (hk : 5 ≤ k) (hm : 1 ≤ m) :
    DecidableRel (circGraph k m q hk hm).Adj := fun u v =>
  inferInstanceAs (Decidable (InD k m q (dN (orderN k m q) u v)))

instance instNeZeroOrderN (k m q : ℕ) : NeZero (orderN k m q) :=
  ⟨Nat.ne_of_gt (orderN_pos k m q)⟩

/-- Reflection-translation automorphism `x ↦ a - x` of `circGraph`. -/
def reflectIso (k m q : ℕ) (hk : 5 ≤ k) (hm : 1 ≤ m) (a : ZMod (orderN k m q)) :
    circGraph k m q hk hm ≃g circGraph k m q hk hm where
  toEquiv := Equiv.subLeft a
  map_rel_iff' := by
    intro u v
    simp [circGraph, dN_sub_left]

lemma card_badEdges_comp_iso {V : Type*} [Fintype V] [DecidableEq V] {α : Type*} [DecidableEq α]
    {G : SimpleGraph V} [DecidableRel G.Adj] (e : G ≃g G) (c : V → α) :
    (WS42Common.badEdges G (c ∘ e)).card = (WS42Common.badEdges G c).card := by
  apply Finset.card_bij (fun x _ => Sym2.map e x)
  · intro x hx
    induction x using Sym2.ind with
    | _ u v =>
      rw [WS42Common.mem_badEdges_mk] at hx
      change s(e u, e v) ∈ WS42Common.badEdges G c
      rw [WS42Common.mem_badEdges_mk]
      exact ⟨e.map_rel_iff.mpr hx.1, hx.2⟩
  · intro x _ y _ hxy
    exact Sym2.map.injective e.injective hxy
  · intro y hy
    induction y using Sym2.ind with
    | _ u v =>
      rw [WS42Common.mem_badEdges_mk] at hy
      refine ⟨s(e.symm u, e.symm v), ?_, ?_⟩
      · rw [WS42Common.mem_badEdges_mk]
        exact ⟨e.symm.map_rel_iff.mpr hy.1, by simp [hy.2]⟩
      · change s(e (e.symm u), e (e.symm v)) = s(u, v)
        simp

/-! ## Section 2: Punctured `(k - 1)`-Colorability (Lemma 4.2 / Appendix A) -/

/-- Unified Jensen `(k - 1)`-coloring of `G_{k,m,q} - 0` for all `k ≥ 5`. -/
def jensenColor (k m q : ℕ) (hk : 5 ≤ k) (x : ZMod (orderN k m q)) : Fin (k - 1) :=
  let r0 := (x.val - 1) % periodL k m
  let row := r0 / (2 * m)
  let p := r0 % 2
  ⟨(2 * row + p) % (k - 1), Nat.mod_lt _ (by omega)⟩

/-- Clean existential decomposition of `x.val` for `x ≠ 0`. -/
lemma decomp_val_sub_one {k m q : ℕ} (hk : 5 ≤ k) (hm : 1 ≤ m)
    {x : ZMod (orderN k m q)} (hx : x ≠ 0) :
    ∃ qx row f p : ℕ,
      x.val = qx * periodL k m + 2 * m * row + f + p + 1 ∧
      (jensenColor k m q hk x).val = (2 * row + p) % (k - 1) ∧
      qx < q ∧ f % 2 = 0 ∧ f ≤ 2 * m - 2 ∧ p < 2 ∧
      (k % 2 = 1 → row < (k - 1) / 2) ∧ (k % 2 = 0 → row < k - 1) := by
  set L := periodL k m
  have hLpos : 0 < L := periodL_pos hk hm
  have hxpos : 0 < x.val := Nat.pos_of_ne_zero (fun h0 => hx ((ZMod.val_eq_zero x).mp h0))
  have hxlt : x.val < q * L + 1 := ZMod.val_lt x
  set qx := (x.val - 1) / L
  set r0 := (x.val - 1) % L
  set row := r0 / (2 * m)
  set rem := r0 % (2 * m)
  set p := r0 % 2
  set f := rem - p
  have hdiv1 : qx * L + r0 = x.val - 1 := by
    have := Nat.div_add_mod (x.val - 1) L
    rw [mul_comm] at this
    exact this
  have hr0_lt : r0 < L := Nat.mod_lt _ hLpos
  have h2m_pos : 0 < 2 * m := by omega
  have hdiv2 : 2 * m * row + rem = r0 := Nat.div_add_mod r0 (2 * m)
  have hrem_lt : rem < 2 * m := Nat.mod_lt _ h2m_pos
  have hp_eq : rem % 2 = p := Nat.mod_mod_of_dvd r0 ⟨m, rfl⟩
  have hqx_lt : qx < q := by
    rw [Nat.div_lt_iff_lt_mul hLpos]
    omega
  refine ⟨qx, row, f, p, ?_, rfl, hqx_lt, ?_, ?_, Nat.mod_lt _ (by omega), ?_, ?_⟩
  · omega
  · omega
  · omega
  · intro hodd
    have hL : L = 2 * m * ((k - 1) / 2) := by
      have h1 : L = (k - 1) * m := periodL_odd hodd
      have h2 : 2 * ((k - 1) / 2) = k - 1 := by omega
      nlinarith
    rw [Nat.div_lt_iff_lt_mul h2m_pos]
    nlinarith
  · intro heven
    have hL : L = 2 * m * (k - 1) := by
      have h1 : L = 2 * (k - 1) * m := periodL_even heven
      linarith
    rw [Nat.div_lt_iff_lt_mul h2m_pos]
    nlinarith

lemma jensenColor_proper_odd {k m q : ℕ} (hk : 5 ≤ k) (hm : 2 ≤ m) (hodd : k % 2 = 1)
    {x y : ZMod (orderN k m q)} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x.val < y.val)
    (hcol : jensenColor k m q hk x = jensenColor k m q hk y) :
    ¬ InD k m q (dN (orderN k m q) x y) := by
  have hm1 : 1 ≤ m := by omega
  have hL : periodL k m = (k - 1) * m := periodL_odd hodd
  have hLeven : periodL k m % 2 = 0 := periodL_even_nat
  have h2m_lt_L : 2 * m < periodL k m := two_mul_m_lt_periodL hk hm1
  have hL2m : (k - 3) * m + 2 * m = periodL k m := by
    rw [hL]
    have : (k - 3) + 2 = k - 1 := by omega
    nlinarith
  obtain ⟨qx, rowx, fx, px, hx_eq, hcx, hqx, hfx_ev, hfx_le, hpx, hrx_odd, _⟩ :=
    decomp_val_sub_one hk hm1 hx
  obtain ⟨qy, rowy, fy, py, hy_eq, hcy, hqy, hfy_ev, hfy_le, hpy, hry_odd, _⟩ :=
    decomp_val_sub_one hk hm1 hy
  have hrx : rowx < (k - 1) / 2 := hrx_odd hodd
  have hry : rowy < (k - 1) / 2 := hry_odd hodd
  have hval : (2 * rowx + px) % (k - 1) = (2 * rowy + py) % (k - 1) := by
    rw [← hcx, ← hcy, hcol]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
  have hrow_eq : rowx = rowy := by omega
  have hp_eq : px = py := by omega
  subst hrow_eq; subst hp_eq
  have hy_lt : y.val < orderN k m q := ZMod.val_lt y
  have hdN : dN (orderN k m q) x y = min (y.val - x.val) (orderN k m q - (y.val - x.val)) := by
    have := dN_natCast_eq_min (N := orderN k m q) hxy hy_lt
    simpa [ZMod.natCast_zmod_val] using this
  rw [hdN]
  intro hinD
  have hqx_le_qy : qx ≤ qy := by
    by_contra hlt
    push Not at hlt
    have : (qy + 1) * periodL k m ≤ qx * periodL k m :=
      Nat.mul_le_mul_right (periodL k m) hlt
    have : (qy + 1) * periodL k m = qy * periodL k m + periodL k m := by ring
    omega
  set t := qy - qx
  have htL : t * periodL k m + qx * periodL k m = qy * periodL k m := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hqx_le_qy]
  have hdiff_eq : (y.val - x.val) + fx = t * periodL k m + fy := by omega
  by_cases hmin : y.val - x.val ≤ orderN k m q - (y.val - x.val)
  · rw [min_eq_left hmin] at hinD
    rcases hinD with ⟨_, hodd_d⟩ | ⟨q', _, hd2⟩ | ⟨heven, _⟩
    · have : (t * periodL k m) % 2 = 0 := by
        rw [Nat.mul_mod, hLeven]; simp
      omega
    · simp only [hodd, ↓reduceIte] at hd2
      by_cases htq : t ≤ q'
      · have : t * periodL k m ≤ q' * periodL k m := Nat.mul_le_mul_right _ htq
        omega
      · have : (q' + 1) * periodL k m ≤ t * periodL k m := Nat.mul_le_mul_right _ (by omega)
        have : (q' + 1) * periodL k m = q' * periodL k m + periodL k m := by ring
        omega
    · omega
  · rw [min_eq_right (le_of_not_ge hmin)] at hinD
    set d := orderN k m q - (y.val - x.val)
    set s := q - qy + qx
    have hs1 : 1 ≤ s := by omega
    have hsL : s * periodL k m + qy * periodL k m = q * periodL k m + qx * periodL k m := by
      have : s + qy = q + qx := by omega
      nlinarith only [this]
    have hN_eq : orderN k m q = q * periodL k m + 1 := rfl
    have hd_eq : d + fy = s * periodL k m + 1 + fx := by omega
    have hgeL : periodL k m ≤ s * periodL k m := by
      simpa using Nat.mul_le_mul_right (periodL k m) hs1
    rcases hinD with ⟨hlt2m, _⟩ | ⟨q', _, hd2⟩ | ⟨heven, _⟩
    · have : 2 * m ≤ (k - 3) * m := by
        have : 2 ≤ k - 3 := by omega
        nlinarith only [this]
      omega
    · simp only [hodd, ↓reduceIte] at hd2
      by_cases hsq : s ≤ q'
      · have : s * periodL k m ≤ q' * periodL k m := Nat.mul_le_mul_right _ hsq
        omega
      · have : (q' + 1) * periodL k m ≤ s * periodL k m := Nat.mul_le_mul_right _ (by omega)
        have : (q' + 1) * periodL k m = q' * periodL k m + periodL k m := by ring
        omega
    · omega

private lemma int_emod_add_left (a b : ℤ) : (b + a) % b = a % b := by
  rw [add_comm]
  exact Int.add_emod_right a b

/-- Helper for even `k`: row/parity relation when `(2*rowx + px) ≡ (2*rowy + py) (mod 2*s+1)`. -/
private lemma even_color_row_rel {s rowx rowy px py : ℕ}
    (hrx : rowx < 2 * s + 1) (hry : rowy < 2 * s + 1) (hpx : px < 2) (hpy : py < 2)
    (hmod : (2 * rowx + px) % (2 * s + 1) = (2 * rowy + py) % (2 * s + 1)) :
    (rowx = rowy ∧ px = py) ∨
    (px = 0 ∧ py = 1 ∧ (rowy = rowx + s ∨ rowx = rowy + s + 1)) ∨
    (px = 1 ∧ py = 0 ∧ (rowy = rowx + s + 1 ∨ rowx = rowy + s)) := by
  have h1 : (2 * rowx + px) / (2 * s + 1) = 0 ∨ (2 * rowx + px) / (2 * s + 1) = 1 := by
    have hlt : (2 * rowx + px) / (2 * s + 1) < 2 := Nat.div_lt_of_lt_mul (by omega)
    generalize (2 * rowx + px) / (2 * s + 1) = qx at hlt ⊢
    omega
  have h2 : (2 * rowy + py) / (2 * s + 1) = 0 ∨ (2 * rowy + py) / (2 * s + 1) = 1 := by
    have hlt : (2 * rowy + py) / (2 * s + 1) < 2 := Nat.div_lt_of_lt_mul (by omega)
    generalize (2 * rowy + py) / (2 * s + 1) = qy at hlt ⊢
    omega
  have hdx := Nat.div_add_mod (2 * rowx + px) (2 * s + 1)
  have hdy := Nat.div_add_mod (2 * rowy + py) (2 * s + 1)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    rw [h1] at hdx <;> rw [h2] at hdy <;> omega

/-- Helper for even `k`: ruling out `InD2` and `InD3` from `d % L`. -/
private lemma even_not_inD23 {k m q d : ℕ} (hk : 6 ≤ k) (hm : 2 ≤ m) (heven : k % 2 = 0)
    (hdm :
      ((d : ℤ) % (periodL k m : ℤ) ≤ 2 * (m : ℤ) - 1) ∨
      ((2 * (k : ℤ) - 4) * (m : ℤ) + 2 ≤ (d : ℤ) % (periodL k m : ℤ)) ∨
      (((k : ℤ) - 4) * (m : ℤ) + 3 ≤ (d : ℤ) % (periodL k m : ℤ) ∧
        (d : ℤ) % (periodL k m : ℤ) ≤ ((k : ℤ) + 2) * (m : ℤ) - 2)) :
    ¬ InD2 k m q d ∧ ¬ InD3 k m q d := by
  have hL : periodL k m = 2 * (k - 1) * m := periodL_even heven
  have hL_int : (periodL k m : ℤ) = (2 * (k : ℤ) - 2) * (m : ℤ) := by
    rw [hL, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast; ring
  have hLpos : 0 < (periodL k m : ℤ) := by nlinarith only [hL_int, hk, hm]
  have mod_sub : ∀ (q' : ℕ), q' * periodL k m ≤ d → d - q' * periodL k m < periodL k m →
      (d : ℤ) % (periodL k m : ℤ) = (d : ℤ) - (q' : ℤ) * (periodL k m : ℤ) := by
    intro q' hle hlt
    have h1 : (d : ℤ) = ((d - q' * periodL k m : ℕ) : ℤ) + (q' : ℤ) * (periodL k m : ℤ) := by
      omega
    rw [h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  constructor
  · rintro ⟨q', _, hd2⟩
    simp only [show k % 2 ≠ 1 by omega, ↓reduceIte] at hd2
    have hsub_lt : d - q' * periodL k m < periodL k m := by
      have : (k - 4) * m + 2 < 2 * (k - 1) * m := by
        have hk4 : k - 4 < k - 1 := by omega
        nlinarith only [hk4, hm]
      omega
    have hmod := mod_sub q' (by omega) hsub_lt
    have hk4z : ((k - 4 : ℕ) : ℤ) = (k : ℤ) - 4 := by omega
    have hlo : 2 * (m : ℤ) ≤ (d : ℤ) % (periodL k m : ℤ) := by omega
    have hhi : (d : ℤ) % (periodL k m : ℤ) ≤ ((k : ℤ) - 4) * (m : ℤ) + 2 := by
      have : (d : ℤ) ≤ ((k - 4 : ℕ) : ℤ) * (m : ℤ) + 2 + (q' : ℤ) * (periodL k m : ℤ) := by
        exact_mod_cast hd2.2
      nlinarith only [this, hk4z, hmod]
    rcases hdm with h1 | h2 | ⟨h3, _⟩
    · nlinarith only [h1, hlo]
    · nlinarith only [h2, hhi, hk, hm]
    · nlinarith only [h3, hhi]
  · rintro ⟨_, q', _, hd3_lo, hd3_hi⟩
    have h2k4 : (2 * k - 4) * m + 1 < 2 * (k - 1) * m := by
      have : 2 * k - 4 + 2 = 2 * (k - 1) := by omega
      nlinarith only [this, hm]
    have hge : q' * periodL k m ≤ d := by
      have : 1 ≤ (k + 2) * m := by nlinarith only [hk, hm]
      omega
    have hmod := mod_sub q' hge (by omega)
    have h2k4z : ((2 * k - 4 : ℕ) : ℤ) = 2 * (k : ℤ) - 4 := by omega
    have hlo : ((k : ℤ) + 2) * (m : ℤ) - 1 ≤ (d : ℤ) % (periodL k m : ℤ) := by
      have h1 : 1 ≤ (k + 2) * m := by nlinarith only [hk, hm]
      have h2 : (((k + 2) * m - 1 : ℕ) : ℤ) = ((k : ℤ) + 2) * (m : ℤ) - 1 := by
        rw [Nat.cast_sub h1]; push_cast; ring
      have h3 : (((k + 2) * m - 1 : ℕ) : ℤ) + (q' : ℤ) * (periodL k m : ℤ) ≤ (d : ℤ) := by
        exact_mod_cast hd3_lo
      linarith only [h2, h3, hmod]
    have hhi : (d : ℤ) % (periodL k m : ℤ) ≤ (2 * (k : ℤ) - 4) * (m : ℤ) + 1 := by
      have : (d : ℤ) ≤ ((2 * k - 4 : ℕ) : ℤ) * (m : ℤ) + 1 + (q' : ℤ) * (periodL k m : ℤ) := by
        exact_mod_cast hd3_hi
      nlinarith only [this, h2k4z, hmod]
    rcases hdm with h1 | h2 | ⟨_, h3⟩
    · nlinarith only [h1, hlo, hk, hm]
    · nlinarith only [h2, hhi]
    · nlinarith only [h3, hlo]

lemma jensenColor_proper_even {k m q : ℕ} (hk : 5 ≤ k) (hm : 2 ≤ m) (heven : k % 2 = 0)
    {x y : ZMod (orderN k m q)} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x.val < y.val)
    (hcol : jensenColor k m q hk x = jensenColor k m q hk y) :
    ¬ InD k m q (dN (orderN k m q) x y) := by
  have hk6 : 6 ≤ k := by omega
  have hm1 : 1 ≤ m := by omega
  have hL : periodL k m = 2 * (k - 1) * m := periodL_even heven
  have hLpos : 0 < periodL k m := periodL_pos hk hm1
  have hLeven : (periodL k m : ℤ) % 2 = 0 := by exact_mod_cast periodL_even_nat (k := k) (m := m)
  obtain ⟨qx, rowx, fx, px, hx_eq, hcx, hqx, hfx_ev, hfx_le, hpx, _, hrx_ev⟩ :=
    decomp_val_sub_one hk hm1 hx
  obtain ⟨qy, rowy, fy, py, hy_eq, hcy, hqy, hfy_ev, hfy_le, hpy, _, hry_ev⟩ :=
    decomp_val_sub_one hk hm1 hy
  set s := (k - 2) / 2
  have hk_eq : k - 1 = 2 * s + 1 := by omega
  have hrow_rel := even_color_row_rel (s := s)
    (hk_eq ▸ hrx_ev heven) (hk_eq ▸ hry_ev heven) hpx hpy
    (by rw [← hk_eq, ← hcx, ← hcy, hcol])
  set Δ : ℤ := (y.val : ℤ) - (x.val : ℤ)
  have hL_int : (periodL k m : ℤ) = (2 * (k : ℤ) - 2) * (m : ℤ) := by
    rw [hL, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast; ring
  have h2ms : (2 : ℤ) * (m : ℤ) * (s : ℤ) = ((k : ℤ) - 2) * (m : ℤ) := by
    have : (2 : ℤ) * (s : ℤ) = (k : ℤ) - 2 := by omega
    nlinarith only [this]
  have hΔ_eq : Δ = ((qy : ℤ) - (qx : ℤ)) * (periodL k m : ℤ) +
      2 * (m : ℤ) * ((rowy : ℤ) - (rowx : ℤ)) + ((py : ℤ) - (px : ℤ)) +
      ((fy : ℤ) - (fx : ℤ)) := by
    have hx' : (x.val : ℤ) = (qx : ℤ) * (periodL k m : ℤ) + 2 * (m : ℤ) * (rowx : ℤ) +
        (fx : ℤ) + (px : ℤ) + 1 := by exact_mod_cast hx_eq
    have hy' : (y.val : ℤ) = (qy : ℤ) * (periodL k m : ℤ) + 2 * (m : ℤ) * (rowy : ℤ) +
        (fy : ℤ) + (py : ℤ) + 1 := by exact_mod_cast hy_eq
    linarith only [hx', hy']
  have hkz : (6 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk6
  have hmz : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hfz : -(2 * (m : ℤ) - 2) ≤ (fy : ℤ) - (fx : ℤ) ∧ (fy : ℤ) - (fx : ℤ) ≤ 2 * (m : ℤ) - 2 := by
    omega
  have hΔ_upper : Δ ≤ ((q : ℤ) - 1) * (periodL k m : ℤ) +
      (k : ℤ) * (m : ℤ) - 1 + (2 * (m : ℤ) - 2) := by
    have hqL : ((qy : ℤ) - (qx : ℤ)) * (periodL k m : ℤ) ≤
        ((q : ℤ) - 1) * (periodL k m : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    have hterm : 2 * (m : ℤ) * ((rowy : ℤ) - (rowx : ℤ)) + ((py : ℤ) - (px : ℤ)) ≤
        (k : ℤ) * (m : ℤ) - 1 := by
      rcases hrow_rel with ⟨rfl, rfl⟩ | ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, h3 | h3⟩
      · nlinarith only [hkz, hmz]
      · have hdiff : (rowy : ℤ) - (rowx : ℤ) = (s : ℤ) := by omega
        rw [hdiff, h1, h2]; norm_num; nlinarith only [h2ms, hmz]
      · have hdiff : (rowy : ℤ) - (rowx : ℤ) = -((s : ℤ) + 1) := by omega
        rw [hdiff, h1, h2]; norm_num; nlinarith only [h2ms, hkz, hmz]
      · have hdiff : (rowy : ℤ) - (rowx : ℤ) = (s : ℤ) + 1 := by omega
        rw [hdiff, h1, h2]; norm_num; nlinarith only [h2ms, hmz]
      · have hdiff : (rowy : ℤ) - (rowx : ℤ) = -(s : ℤ) := by omega
        rw [hdiff, h1, h2]; norm_num; nlinarith only [h2ms, hkz, hmz]
    linarith only [hΔ_eq, hqL, hterm, hfz.2]
  have hΔ_mod :
      ((Δ % (periodL k m : ℤ) ≤ 2 * (m : ℤ) - 2 ∧ Δ % 2 = 0) ∨
       ((2 * (k : ℤ) - 4) * (m : ℤ) + 2 ≤ Δ % (periodL k m : ℤ) ∧
         Δ % (periodL k m : ℤ) ≤ (periodL k m : ℤ) - 2) ∨
       (((k : ℤ) - 4) * (m : ℤ) + 3 ≤ Δ % (periodL k m : ℤ) ∧
         Δ % (periodL k m : ℤ) ≤ ((k : ℤ) + 2) * (m : ℤ) - 3)) := by
    have hΔm : Δ % (periodL k m : ℤ) =
        (2 * (m : ℤ) * ((rowy : ℤ) - (rowx : ℤ)) + ((py : ℤ) - (px : ℤ)) +
          ((fy : ℤ) - (fx : ℤ))) % (periodL k m : ℤ) := by
      rw [hΔ_eq, add_assoc, add_assoc, Int.add_comm, Int.add_mul_emod_self_right, ← add_assoc]
    rcases hrow_rel with ⟨hrr, hpp⟩ | ⟨hpx0, hpy1, h3 | h3⟩ | ⟨hpx1, hpy0, h3 | h3⟩
    · have hΔm' : Δ % (periodL k m : ℤ) = ((fy : ℤ) - (fx : ℤ)) % (periodL k m : ℤ) := by
        rw [hΔm, hrr, hpp]; simp
      have hΔ_ev : Δ % 2 = 0 := by
        have h1 : Δ = ((qy : ℤ) - (qx : ℤ)) * (periodL k m : ℤ) + ((fy : ℤ) - (fx : ℤ)) := by
          rw [hΔ_eq, hrr, hpp]; ring
        have hfx2 : (fx : ℤ) % 2 = 0 := by exact_mod_cast hfx_ev
        have hfy2 : (fy : ℤ) % 2 = 0 := by exact_mod_cast hfy_ev
        have hprod2 : (((qy : ℤ) - (qx : ℤ)) * (periodL k m : ℤ)) % 2 = 0 := by
          rw [Int.mul_emod, hLeven]; simp
        omega
      by_cases hfg : (fx : ℤ) ≤ (fy : ℤ)
      · left
        have hlt : (fy : ℤ) - (fx : ℤ) < (periodL k m : ℤ) := by
          nlinarith only [hL_int, hkz, hmz, hfz.2]
        rw [hΔm', Int.emod_eq_of_lt (by omega) hlt]
        exact ⟨hfz.2, hΔ_ev⟩
      · right; left
        have hge : 0 ≤ (periodL k m : ℤ) + ((fy : ℤ) - (fx : ℤ)) := by
          nlinarith only [hL_int, hkz, hmz, hfz.1]
        have heq : ((fy : ℤ) - (fx : ℤ)) % (periodL k m : ℤ) =
            (periodL k m : ℤ) + ((fy : ℤ) - (fx : ℤ)) := by
          rw [← int_emod_add_left, Int.emod_eq_of_lt hge (by omega)]
        rw [hΔm', heq]
        have hfg2 : (fy : ℤ) - (fx : ℤ) ≤ -2 := by omega
        constructor <;> nlinarith only [hL_int, hkz, hmz, hfz.1, hfg2]
    · right; right
      have hval' : 2 * (m : ℤ) * ((rowy : ℤ) - (rowx : ℤ)) + ((py : ℤ) - (px : ℤ)) +
          ((fy : ℤ) - (fx : ℤ)) = ((k : ℤ) - 2) * (m : ℤ) + 1 + ((fy : ℤ) - (fx : ℤ)) := by
        have hdiff : (rowy : ℤ) - (rowx : ℤ) = (s : ℤ) := by omega
        rw [hdiff, hpx0, hpy1]; norm_num; linarith only [h2ms]
      rw [hΔm, hval', Int.emod_eq_of_lt (by nlinarith only [hkz, hmz, hfz.1])
          (by nlinarith only [hL_int, hkz, hmz, hfz.2])]
      constructor <;> nlinarith only [hkz, hmz, hfz.1, hfz.2]
    · right; right
      have hval' : (periodL k m : ℤ) +
          (2 * (m : ℤ) * ((rowy : ℤ) - (rowx : ℤ)) + ((py : ℤ) - (px : ℤ)) +
            ((fy : ℤ) - (fx : ℤ))) = ((k : ℤ) - 2) * (m : ℤ) + 1 + ((fy : ℤ) - (fx : ℤ)) := by
        have hdiff : (rowy : ℤ) - (rowx : ℤ) = -((s : ℤ) + 1) := by omega
        rw [hdiff, hpx0, hpy1]; norm_num; linarith only [hL_int, h2ms]
      rw [hΔm, ← int_emod_add_left, hval',
        Int.emod_eq_of_lt (by nlinarith only [hkz, hmz, hfz.1])
          (by nlinarith only [hL_int, hkz, hmz, hfz.2])]
      constructor <;> nlinarith only [hkz, hmz, hfz.1, hfz.2]
    · right; right
      have hval' : 2 * (m : ℤ) * ((rowy : ℤ) - (rowx : ℤ)) + ((py : ℤ) - (px : ℤ)) +
          ((fy : ℤ) - (fx : ℤ)) = (k : ℤ) * (m : ℤ) - 1 + ((fy : ℤ) - (fx : ℤ)) := by
        have hdiff : (rowy : ℤ) - (rowx : ℤ) = (s : ℤ) + 1 := by omega
        rw [hdiff, hpx1, hpy0]; norm_num; linarith only [h2ms]
      rw [hΔm, hval', Int.emod_eq_of_lt (by nlinarith only [hkz, hmz, hfz.1])
          (by nlinarith only [hL_int, hkz, hmz, hfz.2])]
      constructor <;> nlinarith only [hkz, hmz, hfz.1, hfz.2]
    · right; right
      have hval' : (periodL k m : ℤ) +
          (2 * (m : ℤ) * ((rowy : ℤ) - (rowx : ℤ)) + ((py : ℤ) - (px : ℤ)) +
            ((fy : ℤ) - (fx : ℤ))) = (k : ℤ) * (m : ℤ) - 1 + ((fy : ℤ) - (fx : ℤ)) := by
        have hdiff : (rowy : ℤ) - (rowx : ℤ) = -(s : ℤ) := by omega
        rw [hdiff, hpx1, hpy0]; norm_num; linarith only [hL_int, h2ms]
      rw [hΔm, ← int_emod_add_left, hval',
        Int.emod_eq_of_lt (by nlinarith only [hkz, hmz, hfz.1])
          (by nlinarith only [hL_int, hkz, hmz, hfz.2])]
      constructor <;> nlinarith only [hkz, hmz, hfz.1, hfz.2]
  have hy_lt : y.val < orderN k m q := ZMod.val_lt y
  have hdN : dN (orderN k m q) x y = min (y.val - x.val) (orderN k m q - (y.val - x.val)) := by
    have := dN_natCast_eq_min (N := orderN k m q) hxy hy_lt
    simpa [ZMod.natCast_zmod_val] using this
  rw [hdN]
  intro hinD
  by_cases hmin : y.val - x.val ≤ orderN k m q - (y.val - x.val)
  · rw [min_eq_left hmin] at hinD
    have hΔ_nat : ((y.val - x.val : ℕ) : ℤ) = Δ := by omega
    have hbad := even_not_inD23 (q := q) (d := y.val - x.val) hk6 hm heven (by
      rw [hΔ_nat]
      rcases hΔ_mod with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩
      · left; omega
      · right; left; omega
      · right; right; exact ⟨by omega, by omega⟩)
    rcases hinD with ⟨hlt2m, hodd_d⟩ | hd2 | hd3
    · have hmod_eq : Δ % (periodL k m : ℤ) = Δ :=
        Int.emod_eq_of_lt (by omega) (by nlinarith only [hL_int, hkz, hmz, hlt2m, hΔ_nat])
      rcases hΔ_mod with ⟨_, hev⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · omega
      · nlinarith only [h1, hmod_eq, hkz, hmz, hlt2m, hΔ_nat]
      · nlinarith only [h1, hmod_eq, hkz, hmz, hlt2m, hΔ_nat]
    · exact hbad.1 hd2
    · exact hbad.2 hd3
  · rw [min_eq_right (le_of_not_ge hmin)] at hinD
    set d := orderN k m q - (y.val - x.val)
    have hd_int : (d : ℤ) = (q : ℤ) * (periodL k m : ℤ) + 1 - Δ := by
      have : orderN k m q = q * periodL k m + 1 := rfl
      omega
    have hd_ge2m : 2 * (m : ℤ) ≤ (d : ℤ) := by
      nlinarith only [hd_int, hΔ_upper, hL_int, hkz, hmz]
    have hd_mod_eq : (d : ℤ) % (periodL k m : ℤ) =
        (1 - Δ % (periodL k m : ℤ)) % (periodL k m : ℤ) := by
      have h1 : (d : ℤ) = (1 - Δ) + (q : ℤ) * (periodL k m : ℤ) := by linarith only [hd_int]
      rw [h1, Int.add_mul_emod_self_right]
      have h2 := Int.emod_add_mul_ediv Δ (periodL k m : ℤ)
      have h3 : 1 - Δ = (1 - Δ % (periodL k m : ℤ)) +
          (-(Δ / (periodL k m : ℤ))) * (periodL k m : ℤ) := by linarith only [h2]
      rw [h3, Int.add_mul_emod_self_right]
    have hd_in_good :
        ((d : ℤ) % (periodL k m : ℤ) ≤ 2 * (m : ℤ) - 1) ∨
        ((2 * (k : ℤ) - 4) * (m : ℤ) + 2 ≤ (d : ℤ) % (periodL k m : ℤ)) ∨
        (((k : ℤ) - 4) * (m : ℤ) + 3 ≤ (d : ℤ) % (periodL k m : ℤ) ∧
          (d : ℤ) % (periodL k m : ℤ) ≤ ((k : ℤ) + 2) * (m : ℤ) - 2) := by
      set r := Δ % (periodL k m : ℤ)
      have hr0 : 0 ≤ r := Int.emod_nonneg Δ (by omega)
      have hrL : r < (periodL k m : ℤ) := Int.emod_lt_of_pos Δ (by omega)
      rw [hd_mod_eq]
      rcases hΔ_mod with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · by_cases hr1 : r ≤ 1
        · left
          rw [Int.emod_eq_of_lt (by omega) (by nlinarith only [hL_int, hkz, hmz, hr0])]
          omega
        · right; left
          have heq : (1 - r) % (periodL k m : ℤ) = (periodL k m : ℤ) + (1 - r) := by
            rw [← int_emod_add_left,
              Int.emod_eq_of_lt (by nlinarith only [hL_int, hkz, hmz, h1]) (by omega)]
          rw [heq]; nlinarith only [hL_int, hkz, hmz, h1]
      · left
        have heq : (1 - r) % (periodL k m : ℤ) = (periodL k m : ℤ) + (1 - r) := by
          rw [← int_emod_add_left,
            Int.emod_eq_of_lt (by nlinarith only [hrL]) (by nlinarith only [h1, hkz, hmz])]
        rw [heq]; nlinarith only [hL_int, hkz, hmz, h1]
      · right; right
        have heq : (1 - r) % (periodL k m : ℤ) = (periodL k m : ℤ) + (1 - r) := by
          rw [← int_emod_add_left,
            Int.emod_eq_of_lt (by nlinarith only [hrL]) (by nlinarith only [h1, hkz, hmz])]
        rw [heq]
        constructor <;> nlinarith only [hL_int, hkz, hmz, h1, h2]
    have hbad := even_not_inD23 (q := q) (d := d) hk6 hm heven hd_in_good
    rcases hinD with ⟨hlt2m, _⟩ | hd2 | hd3
    · omega
    · exact hbad.1 hd2
    · exact hbad.2 hd3

/-- Lemma 4.2: Every vertex-deleted subgraph `G_{k,m,q} - v` is `(k - 1)`-colorable. -/
theorem circGraph_punctured_colorable {k m q : ℕ} (hk : 5 ≤ k) (hm : 2 ≤ m)
    (v : ZMod (orderN k m q)) :
    ∃ c : ZMod (orderN k m q) → Fin (k - 1),
      ∀ x y : ZMod (orderN k m q), x ≠ v → y ≠ v →
        (circGraph k m q hk (by omega)).Adj x y → c x ≠ c y := by
  refine ⟨fun x => jensenColor k m q hk (x - v), ?_⟩
  intro x y hx hy hadj hcol
  have hxv : x - v ≠ 0 := sub_ne_zero.mpr hx
  have hyv : y - v ≠ 0 := sub_ne_zero.mpr hy
  have hadj' : InD k m q (dN (orderN k m q) (x - v) (y - v)) := by
    have : dN (orderN k m q) (x - v) (y - v) = dN (orderN k m q) x y := by
      simpa [sub_eq_add_neg] using dN_add_right (orderN k m q) x y (-v)
    rw [this]; exact hadj
  have hne_val : (x - v).val ≠ (y - v).val := by
    intro heq
    have hxy : x - v = y - v := (ZMod.val_injective _ heq)
    rw [hxy, dN_self] at hadj'
    exact not_inD_zero hk (by omega) hadj'
  rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
  · rcases Nat.mod_two_eq_zero_or_one k with hev | hodd
    · exact jensenColor_proper_even hk hm hev hxv hyv hlt hcol hadj'
    · exact jensenColor_proper_odd hk hm hodd hxv hyv hlt hcol hadj'
  · rw [dN_comm] at hadj'
    rcases Nat.mod_two_eq_zero_or_one k with hev | hodd
    · exact jensenColor_proper_even hk hm hev hyv hxv hgt hcol.symm hadj'
    · exact jensenColor_proper_odd hk hm hodd hyv hxv hgt hcol.symm hadj'

/-! ## Section 3: Affected Vertices and Existence of a Clean `3L`-Block -/

/-- A vertex `v` is affected under `c` if it is incident to some monochromatic edge of `G`. -/
def affected {V α : Type*} (G : SimpleGraph V) (c : V → α) (v : V) : Prop :=
  ∃ w : V, G.Adj v w ∧ c v = c w

instance instDecidableAffected {V α : Type*} [Fintype V] [DecidableEq α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → α) (v : V) :
    Decidable (affected G c v) := by
  unfold affected; infer_instance

lemma affected_comp_iso {V α : Type*} {G : SimpleGraph V} (e : G ≃g G) (c : V → α) (v : V) :
    affected G (c ∘ e) v ↔ affected G c (e v) := by
  constructor
  · rintro ⟨w, hadj, hcol⟩
    exact ⟨e w, e.map_rel_iff.mpr hadj, hcol⟩
  · rintro ⟨w, hadj, hcol⟩
    refine ⟨e.symm w, ?_, ?_⟩
    · have h : G.Adj (e.symm (e v)) (e.symm w) := e.symm.map_rel_iff.mpr hadj
      simpa using h
    · change c (e v) = c (e (e.symm w))
      simpa using hcol

lemma card_affected_le_two_mul_badEdges {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → α) :
    (Finset.univ.filter (affected G c)).card ≤ 2 * (WS42Common.badEdges G c).card := by
  let ends : Sym2 V → Finset V :=
    Sym2.lift ⟨fun x y => ({x, y} : Finset V), fun _ _ => Finset.pair_comm _ _⟩
  have hsub : Finset.univ.filter (affected G c) ⊆ (WS42Common.badEdges G c).biUnion ends := by
    intro v hv
    rw [Finset.mem_filter] at hv
    rcases hv.2 with ⟨w, hadj, hcol⟩
    rw [Finset.mem_biUnion]
    refine ⟨s(v, w), ?_, ?_⟩
    · rw [WS42Common.mem_badEdges_mk]; exact ⟨hadj, hcol⟩
    · change v ∈ ({v, w} : Finset V); simp
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_biUnion_le (s := WS42Common.badEdges G c) (t := ends)
  have h3 : ∑ e ∈ WS42Common.badEdges G c, (ends e).card ≤
      ∑ _ ∈ WS42Common.badEdges G c, 2 := by
    apply Finset.sum_le_sum
    intro e _
    induction e using Sym2.ind with
    | _ x y =>
      change ({x, y} : Finset V).card ≤ 2
      exact Finset.card_le_two
  simp only [Finset.sum_const, smul_eq_mul] at h3
  omega

/-- Every window of length `(q / 4) * L = (6 * r + 3) * L` contains a clean `3 * L`-block. -/
lemma exists_clean_threeL_block {k r m : ℕ} (hk : 5 ≤ k) (hm : 1 ≤ m)
    {c : ZMod (orderN k m (qParam r)) → Fin (k - 1)}
    (hbad : (WS42Common.badEdges (circGraph k m (qParam r) hk hm) c).card ≤ r)
    (a : ZMod (orderN k m (qParam r))) :
    ∃ j < 2 * r + 1, ∀ t < 3 * periodL k m,
      ¬ affected (circGraph k m (qParam r) hk hm) c
          (a + ((j * (3 * periodL k m) + t : ℕ) : ZMod (orderN k m (qParam r)))) := by
  by_contra hall
  push Not at hall
  have hLpos : 0 < periodL k m := periodL_pos hk hm
  have hbound : ∀ (j : Fin (2 * r + 1)) (t : ℕ), t < 3 * periodL k m →
      j.val * (3 * periodL k m) + t < orderN k m (qParam r) := by
    intro j t ht
    have h1 : (j.val + 1) * (3 * periodL k m) ≤ (2 * r + 1) * (3 * periodL k m) :=
      Nat.mul_le_mul_right (3 * periodL k m) j.isLt
    have h2 : (2 * r + 1) * (3 * periodL k m) = (6 * r + 3) * periodL k m := by ring
    have h3 : (6 * r + 3) * periodL k m < (24 * r + 12) * periodL k m + 1 := by
      have : 6 * r + 3 ≤ 24 * r + 12 := by omega
      nlinarith only [this, hLpos]
    have h4 : j.val * (3 * periodL k m) + 3 * periodL k m =
        (j.val + 1) * (3 * periodL k m) := by ring
    change j.val * (3 * periodL k m) + t < (24 * r + 12) * periodL k m + 1
    omega
  choose t ht haff using fun (j : Fin (2 * r + 1)) => hall j.val j.isLt
  let f : Fin (2 * r + 1) → ZMod (orderN k m (qParam r)) :=
    fun j => a + ((j.val * (3 * periodL k m) + t j : ℕ) : ZMod (orderN k m (qParam r)))
  have hf_inj : Function.Injective f := by
    intro j1 j2 heq
    have hcast : ((j1.val * (3 * periodL k m) + t j1 : ℕ) : ZMod (orderN k m (qParam r))) =
        ((j2.val * (3 * periodL k m) + t j2 : ℕ) : ZMod (orderN k m (qParam r))) :=
      add_left_cancel heq
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (hbound j1 _ (ht j1)),
      Nat.mod_eq_of_lt (hbound j2 _ (ht j2))] at hval
    have hdiv := congrArg (· / (3 * periodL k m)) hval
    have h3L : 0 < 3 * periodL k m := by omega
    have hs1 : (j1.val * (3 * periodL k m) + t j1) / (3 * periodL k m) = j1.val := by
      rw [mul_comm j1.val (3 * periodL k m), Nat.mul_add_div h3L,
        Nat.div_eq_of_lt (ht j1), add_zero]
    have hs2 : (j2.val * (3 * periodL k m) + t j2) / (3 * periodL k m) = j2.val := by
      rw [mul_comm j2.val (3 * periodL k m), Nat.mul_add_div h3L,
        Nat.div_eq_of_lt (ht j2), add_zero]
    rw [hs1, hs2] at hdiv
    exact Fin.ext hdiv
  have hcard_img : (Finset.univ.image f).card = 2 * r + 1 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hsub : Finset.univ.image f ⊆
      Finset.univ.filter (affected (circGraph k m (qParam r) hk hm) c) := by
    intro v hv
    rw [Finset.mem_image] at hv
    rcases hv with ⟨j, _, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, haff j⟩
  have hle1 := Finset.card_le_card hsub
  have hle2 := card_affected_le_two_mul_badEdges (circGraph k m (qParam r) hk hm) c
  omega

/-! ## Section 4: Local Periodicity (Claim 4.4), Expected Color `φe`, and Subclaim B.1 -/

/-- Reusable paired-ring counting lemma: if any two distinct same-color points in
`Fin (2*s+1) × Fin 2` (`s ≥ 2`) have row difference in `{s, s + 1}`, every color
occurs **exactly twice**. -/
lemma pairedRing_count_eq_two {s : ℕ} (hs : 2 ≤ s)
    (f : Fin (2 * s + 1) × Fin 2 → Fin (2 * s + 1))
    (hsep : ∀ p1 p2 : Fin (2 * s + 1) × Fin 2, p1 ≠ p2 → p1.1.val ≤ p2.1.val →
      f p1 = f p2 → p2.1.val - p1.1.val = s ∨ p2.1.val - p1.1.val = s + 1)
    (γ : Fin (2 * s + 1)) :
    (Finset.univ.filter (fun p => f p = γ)).card = 2 := by
  have hle : ∀ c : Fin (2 * s + 1), (Finset.univ.filter (fun p => f p = c)).card ≤ 2 := by
    intro c
    by_contra hgt
    push Not at hgt
    have h2lt : 2 < (Finset.univ.filter (fun p => f p = c)).card := hgt
    rw [Finset.two_lt_card] at h2lt
    rcases h2lt with ⟨p1, hp1, p2, hp2, p3, hp3, h12, h13, h23⟩
    rw [Finset.mem_filter] at hp1 hp2 hp3
    have hgap : ∀ x y : Fin (2 * s + 1) × Fin 2, x ≠ y → f x = c → f y = c →
        (x.1.val < y.1.val ∧ (y.1.val - x.1.val = s ∨ y.1.val - x.1.val = s + 1)) ∨
        (y.1.val < x.1.val ∧ (x.1.val - y.1.val = s ∨ x.1.val - y.1.val = s + 1)) := by
      intro x y hxy hx hy
      rcases le_total x.1.val y.1.val with hle | hle
      · have h := hsep x y hxy hle (hx.trans hy.symm)
        left; exact ⟨by omega, h⟩
      · have h := hsep y x hxy.symm hle (hy.trans hx.symm)
        right; exact ⟨by omega, h⟩
    have g12 := hgap p1 p2 h12 hp1.2 hp2.2
    have g13 := hgap p1 p3 h13 hp1.2 hp3.2
    have g23 := hgap p2 p3 h23 hp2.2 hp3.2
    omega
  have hsum : ∑ c : Fin (2 * s + 1), (Finset.univ.filter (fun p => f p = c)).card =
      ∑ _ : Fin (2 * s + 1), 2 := by
    have hpart : ∑ c : Fin (2 * s + 1), (Finset.univ.filter (fun p => f p = c)).card =
        (Finset.univ : Finset (Fin (2 * s + 1) × Fin 2)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p; simp
      · intro a _ b _ hab
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hpa hpb
        rw [Finset.mem_filter] at hpa hpb
        exact hab (hpa.2.symm.trans hpb.2)
    rw [hpart, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hall := (Finset.sum_eq_sum_iff_of_le (fun c _ => hle c)).mp hsum
  exact hall γ (Finset.mem_univ γ)

/-- Adjacency of two natural-number indices at distance `≤ N / 2` in `circGraph`. -/
lemma circGraph_adj_nat {k m q : ℕ} (hk : 5 ≤ k) (hm : 1 ≤ m) {a b : ℕ}
    (hab : a ≤ b) (hdiff : b - a ≤ orderN k m q / 2) (hinD : InD k m q (b - a)) :
    (circGraph k m q hk hm).Adj (a : ZMod (orderN k m q)) (b : ZMod (orderN k m q)) := by
  change InD k m q (dN (orderN k m q) (a : ZMod (orderN k m q)) (b : ZMod (orderN k m q)))
  rwa [dN_natCast_of_le hab hdiff]

/-- Clean `[1, 3L]` implies distinct colors whenever `b - a ∈ D` and `b - a ≤ N / 2`. -/
lemma clean_ne_of_inD {k m q : ℕ} (hk : 5 ≤ k) (hm : 1 ≤ m)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q hk hm) c (t : ZMod (orderN k m q)))
    {a b : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ 3 * periodL k m)
    (hab : a ≤ b) (hdiff : b - a ≤ orderN k m q / 2) (hinD : InD k m q (b - a)) :
    c (a : ZMod (orderN k m q)) ≠ c (b : ZMod (orderN k m q)) := by
  intro hcol
  exact hclean a ha1 ha2 ⟨(b : ZMod (orderN k m q)), circGraph_adj_nat hk hm hab hdiff hinD, hcol⟩

/-- For `q ≥ 12`, `3 * L ≤ N / 2`. -/
lemma three_L_le_half_N {k m q : ℕ} (hq : 12 ≤ q) :
    3 * periodL k m ≤ orderN k m q / 2 := by
  unfold orderN
  have : 6 * periodL k m ≤ q * periodL k m := Nat.mul_le_mul_right _ (by omega)
  omega

/-- Claim 4.4(a) for odd `k`: every `L`-window in clean `[1, 3L]` has `m` vertices of each color. -/
lemma local_count_odd {k m q : ℕ} (hk : 5 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q) (hodd : k % 2 = 1)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q hk (by omega)) c (t : ZMod (orderN k m q)))
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i + periodL k m - 1 ≤ 3 * periodL k m) (γ : Fin (k - 1)) :
    ((Finset.Ico i (i + periodL k m)).filter
      (fun x : ℕ => c (x : ZMod (orderN k m q)) = γ)).card = m := by
  have hm1 : 1 ≤ m := by omega
  have hL : periodL k m = (k - 1) * m := periodL_odd hodd
  have hq2 : 0 < q / 2 := by omega
  let idx : Fin m × Fin (k - 1) → ℕ :=
    fun p => i + 2 * m * (p.2.val / 2) + 2 * p.1.val + p.2.val % 2
  have hidx_mem : ∀ p : Fin m × Fin (k - 1), idx p ∈ Finset.Ico i (i + periodL k m) := by
    intro ⟨l, t⟩
    rw [Finset.mem_Ico]
    have ht : t.val / 2 ≤ (k - 3) / 2 := by omega
    have h2 : 2 * ((k - 3) / 2) = k - 3 := by omega
    have hbd : 2 * m * (t.val / 2) + 2 * l.val + t.val % 2 < (k - 1) * m := by
      have : 2 * m * (t.val / 2) ≤ (k - 3) * m := by nlinarith only [ht, h2]
      have : (k - 3) * m + 2 * m = (k - 1) * m := by
        have : k - 3 + 2 = k - 1 := by omega
        nlinarith only [this]
      omega
    dsimp [idx]
    omega
  have hidx_inj : Function.Injective idx := by
    intro ⟨l1, t1⟩ ⟨l2, t2⟩ heq
    dsimp [idx] at heq
    have h1 : 2 * m * (t1.val / 2) + (2 * l1.val + t1.val % 2) =
        2 * m * (t2.val / 2) + (2 * l2.val + t2.val % 2) := by omega
    have hrem1 : 2 * l1.val + t1.val % 2 < 2 * m := by omega
    have hrem2 : 2 * l2.val + t2.val % 2 < 2 * m := by omega
    have hdiv := congrArg (· / (2 * m)) h1
    have h2m : 0 < 2 * m := by omega
    rw [Nat.mul_add_div h2m, Nat.mul_add_div h2m,
      Nat.div_eq_of_lt hrem1, Nat.div_eq_of_lt hrem2] at hdiv
    have hq_eq : t1.val / 2 = t2.val / 2 := by omega
    rw [hq_eq] at h1
    have hl_eq : l1.val = l2.val := by omega
    have hp_eq : t1.val % 2 = t2.val % 2 := by omega
    have ht_eq : t1.val = t2.val := by omega
    exact Prod.ext (Fin.ext hl_eq) (Fin.ext ht_eq)
  have hidx_surj : ∀ x ∈ Finset.Ico i (i + periodL k m), ∃ p, idx p = x := by
    intro x hx
    rw [Finset.mem_Ico] at hx
    set u := x - i
    have hu : u < (k - 1) * m := by omega
    set a := u / (2 * m)
    set rem := u % (2 * m)
    have h2m : 0 < 2 * m := by omega
    have hdiv : 2 * m * a + rem = u := Nat.div_add_mod u (2 * m)
    have hrem : rem < 2 * m := Nat.mod_lt u h2m
    have ha : a < (k - 1) / 2 := by
      have : 2 * ((k - 1) / 2) = k - 1 := by omega
      have hL2 : (k - 1) * m = 2 * m * ((k - 1) / 2) := by nlinarith only [this]
      rw [Nat.div_lt_iff_lt_mul h2m]; nlinarith only [hu, hL2]
    refine ⟨(⟨rem / 2, by omega⟩, ⟨2 * a + rem % 2, by omega⟩), ?_⟩
    dsimp [idx]
    have h1 : (2 * a + rem % 2) / 2 = a := by omega
    have h2 : (2 * a + rem % 2) % 2 = rem % 2 := by omega
    rw [h1, h2]
    omega
  -- For each `l : Fin m`, `t ↦ c (idx (l, t))` is injective on `Fin (k - 1)`.
  have hcol_inj : ∀ l : Fin m, Function.Injective (fun t : Fin (k - 1) =>
      c ((idx (l, t) : ℕ) : ZMod (orderN k m q))) := by
    intro l t1 t2 heq
    by_contra hne
    have hlt_or : t1.val < t2.val ∨ t2.val < t1.val :=
      Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h))
    have hpair : ∀ a b : Fin (k - 1), a.val < b.val →
        c ((idx (l, a) : ℕ) : ZMod (orderN k m q)) ≠
        c ((idx (l, b) : ℕ) : ZMod (orderN k m q)) := by
      intro a b hab
      have hma := Finset.mem_Ico.mp (hidx_mem (l, a))
      have hmb := Finset.mem_Ico.mp (hidx_mem (l, b))
      have hle_ab : idx (l, a) ≤ idx (l, b) := by
        dsimp [idx]
        have hq_le : a.val / 2 ≤ b.val / 2 := Nat.div_le_div_right (le_of_lt hab)
        by_cases hqeq : a.val / 2 = b.val / 2
        · rw [hqeq]; omega
        · have hq1 : a.val / 2 + 1 ≤ b.val / 2 := by omega
          have : 2 * m * (a.val / 2) + 2 * m ≤ 2 * m * (b.val / 2) := by
            nlinarith only [hq1, hm]
          omega
      have hdiff_le : idx (l, b) - idx (l, a) ≤ orderN k m q / 2 := by
        have := three_L_le_half_N (k := k) (m := m) hq
        omega
      have hinD : InD k m q (idx (l, b) - idx (l, a)) := by
        set da := b.val / 2 - a.val / 2
        have hda_hi : da ≤ (k - 3) / 2 := by omega
        have h2da : 2 * m * (b.val / 2) = 2 * m * (a.val / 2) + 2 * m * da := by
          have : a.val / 2 ≤ b.val / 2 := Nat.div_le_div_right (le_of_lt hab)
          have : a.val / 2 + da = b.val / 2 := by omega
          nlinarith only [this]
        have hdiff_val : idx (l, b) - idx (l, a) + a.val % 2 = 2 * m * da + b.val % 2 := by
          dsimp [idx] at hle_ab ⊢
          omega
        by_cases hda0 : da = 0
        · left
          have : idx (l, b) - idx (l, a) = 1 := by
            have : a.val / 2 = b.val / 2 := by omega
            dsimp [idx]; rw [this]; omega
          rw [this]; exact ⟨by omega, by omega⟩
        · by_cases hda1 : da = 1
          · rw [hda1, mul_one] at hdiff_val
            by_cases hp : a.val % 2 = 1 ∧ b.val % 2 = 0
            · left; refine ⟨?_, ?_⟩ <;> omega
            · right; left
              refine ⟨0, hq2, ?_⟩
              simp only [hodd, ↓reduceIte, zero_mul, add_zero]
              have : 2 * m ≤ (k - 3) * m := by
                have : 2 ≤ k - 3 := by omega
                nlinarith only [this]
              omega
          · right; left
            refine ⟨0, hq2, ?_⟩
            simp only [hodd, ↓reduceIte, zero_mul, add_zero]
            have hda2 : 2 ≤ da := by omega
            have h1 : 4 * m ≤ 2 * m * da := by nlinarith only [hda2]
            have h2 : 2 * ((k - 3) / 2) = k - 3 := by omega
            have h3 : 2 * m * da ≤ (k - 3) * m := by nlinarith only [hda_hi, h2]
            omega
      exact clean_ne_of_inD hk (by omega) hclean (by omega) (by omega) hle_ab hdiff_le hinD
    rcases hlt_or with hlt | hgt
    · exact hpair t1 t2 hlt heq
    · exact hpair t2 t1 hgt heq.symm
  -- Count via the bijection `Fin m × Fin (k - 1) ≃ Ico i (i + L)`:
  have hbij : ((Finset.Ico i (i + periodL k m)).filter
      (fun x : ℕ => c (x : ZMod (orderN k m q)) = γ)).card =
      ((Finset.univ : Finset (Fin m × Fin (k - 1))).filter
        (fun p => c ((idx p : ℕ) : ZMod (orderN k m q)) = γ)).card := by
    symm
    apply Finset.card_bij (fun p _ => idx p)
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨hidx_mem p, hp.2⟩
    · intro p1 _ p2 _ heq; exact hidx_inj heq
    · intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨p, rfl⟩ := hidx_surj x hx.1
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2⟩, rfl⟩
  rw [hbij]
  have hsum' : ((Finset.univ : Finset (Fin m × Fin (k - 1))).filter
      (fun p => c ((idx p : ℕ) : ZMod (orderN k m q)) = γ)).card =
      ∑ l : Fin m, ((Finset.univ : Finset (Fin (k - 1))).filter
        (fun t => c ((idx (l, t) : ℕ) : ZMod (orderN k m q)) = γ)).card := by
    simp only [Finset.card_filter, Fintype.sum_prod_type]
  rw [hsum']
  have heach : ∀ l : Fin m, ((Finset.univ : Finset (Fin (k - 1))).filter
      (fun t => c ((idx (l, t) : ℕ) : ZMod (orderN k m q)) = γ)).card = 1 := by
    intro l
    have hbij_l : Function.Bijective (fun t : Fin (k - 1) =>
        c ((idx (l, t) : ℕ) : ZMod (orderN k m q))) :=
      Finite.injective_iff_bijective.mp (hcol_inj l)
    obtain ⟨t0, ht0⟩ := hbij_l.2 γ
    have hfilt : (Finset.univ : Finset (Fin (k - 1))).filter
        (fun t => c ((idx (l, t) : ℕ) : ZMod (orderN k m q)) = γ) = {t0} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => hbij_l.1 (h.trans ht0.symm), fun h => h ▸ ht0⟩
    rw [hfilt, Finset.card_singleton]
  simp [heach]

/-- Claim 4.4(a) for even `k`: every `L`-window in clean `[1, 3L]` has `2*m` vertices per color. -/
lemma local_count_even {k m q : ℕ} (hk : 5 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q) (heven : k % 2 = 0)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q hk (by omega)) c (t : ZMod (orderN k m q)))
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i + periodL k m - 1 ≤ 3 * periodL k m) (γ : Fin (k - 1)) :
    ((Finset.Ico i (i + periodL k m)).filter
      (fun x : ℕ => c (x : ZMod (orderN k m q)) = γ)).card = 2 * m := by
  have hk6 : 6 ≤ k := by omega
  have hL : periodL k m = 2 * (k - 1) * m := periodL_even heven
  have hq2 : 0 < q / 2 := by omega
  set s := (k - 2) / 2
  have hk_eq : k - 1 = 2 * s + 1 := by omega
  have hs2 : 2 ≤ s := by omega
  let idx : Fin m × (Fin (2 * s + 1) × Fin 2) → ℕ :=
    fun p => i + 2 * m * p.2.1.val + 2 * p.1.val + p.2.2.val
  have hidx_mem : ∀ p, idx p ∈ Finset.Ico i (i + periodL k m) := by
    intro ⟨l, a, b⟩
    rw [Finset.mem_Ico]
    have ha : a.val ≤ 2 * s := by omega
    have hbd : 2 * m * a.val + 2 * l.val + b.val < 2 * (k - 1) * m := by
      have h1 : 2 * m * a.val ≤ 2 * m * (2 * s) := Nat.mul_le_mul_left _ ha
      have h2 : 2 * m * (2 * s) + 2 * m = 2 * (k - 1) * m := by
        have : 2 * s + 1 = k - 1 := by omega
        nlinarith only [this]
      omega
    dsimp [idx]; omega
  have hidx_inj : Function.Injective idx := by
    intro ⟨l1, a1, b1⟩ ⟨l2, a2, b2⟩ heq
    dsimp [idx] at heq
    have h1 : 2 * m * a1.val + (2 * l1.val + b1.val) =
        2 * m * a2.val + (2 * l2.val + b2.val) := by omega
    have hrem1 : 2 * l1.val + b1.val < 2 * m := by omega
    have hrem2 : 2 * l2.val + b2.val < 2 * m := by omega
    have h2m : 0 < 2 * m := by omega
    have hdiv := congrArg (· / (2 * m)) h1
    rw [Nat.mul_add_div h2m, Nat.mul_add_div h2m,
      Nat.div_eq_of_lt hrem1, Nat.div_eq_of_lt hrem2] at hdiv
    have ha_eq : a1.val = a2.val := by omega
    rw [ha_eq] at h1
    have hl_eq : l1.val = l2.val := by omega
    have hb_eq : b1.val = b2.val := by omega
    exact Prod.ext (Fin.ext hl_eq) (Prod.ext (Fin.ext ha_eq) (Fin.ext hb_eq))
  have hidx_surj : ∀ x ∈ Finset.Ico i (i + periodL k m), ∃ p, idx p = x := by
    intro x hx
    rw [Finset.mem_Ico] at hx
    set u := x - i
    have hu : u < 2 * (k - 1) * m := by omega
    set a := u / (2 * m)
    set rem := u % (2 * m)
    have h2m : 0 < 2 * m := by omega
    have hdiv : 2 * m * a + rem = u := Nat.div_add_mod u (2 * m)
    have hrem : rem < 2 * m := Nat.mod_lt u h2m
    have ha : a < 2 * s + 1 := by
      have : 2 * (k - 1) * m = (2 * s + 1) * (2 * m) := by
        rw [hk_eq]; ring
      rw [Nat.div_lt_iff_lt_mul h2m]; omega
    refine ⟨(⟨rem / 2, by omega⟩, (⟨a, ha⟩, ⟨rem % 2, by omega⟩)), ?_⟩
    dsimp [idx]; omega
  -- Apply `pairedRing_count_eq_two` to each `l : Fin m`:
  let γ' : Fin (2 * s + 1) := Fin.cast hk_eq γ
  have hring : ∀ l : Fin m,
      ((Finset.univ : Finset (Fin (2 * s + 1) × Fin 2)).filter
        (fun p => Fin.cast hk_eq (c ((idx (l, p) : ℕ) : ZMod (orderN k m q))) = γ')).card = 2 := by
    intro l
    apply pairedRing_count_eq_two hs2
    intro ⟨a1, b1⟩ ⟨a2, b2⟩ hne ha_le hcol
    dsimp at ha_le
    have hcol' : c ((idx (l, (a1, b1)) : ℕ) : ZMod (orderN k m q)) =
        c ((idx (l, (a2, b2)) : ℕ) : ZMod (orderN k m q)) := by
      simpa using congrArg (Fin.cast hk_eq.symm) hcol
    by_contra hnot
    dsimp at hnot
    push Not at hnot
    have hm1 := Finset.mem_Ico.mp (hidx_mem (l, (a1, b1)))
    have hm2 := Finset.mem_Ico.mp (hidx_mem (l, (a2, b2)))
    have hda : a2.val - a1.val = 0 ∨
        (1 ≤ a2.val - a1.val ∧ a2.val - a1.val ≤ s - 1) ∨
        (s + 2 ≤ a2.val - a1.val ∧ a2.val - a1.val ≤ 2 * s) := by omega
    have hhalf := three_L_le_half_N (k := k) (m := m) hq
    rcases hda with hda0 | ⟨hda1, hda2⟩ | ⟨hda1, hda2⟩
    · have haeq : a1 = a2 := Fin.ext (by omega)
      subst haeq
      have hbne : b1.val ≠ b2.val := fun h => hne (Prod.ext rfl (Fin.ext h))
      rcases Nat.lt_or_gt_of_ne hbne with hlt | hgt
      · have hd1 : idx (l, (a1, b2)) - idx (l, (a1, b1)) = 1 := by dsimp [idx]; omega
        have hinD : InD k m q (idx (l, (a1, b2)) - idx (l, (a1, b1))) := by
          left; rw [hd1]; exact ⟨by omega, by omega⟩
        exact clean_ne_of_inD hk (by omega) hclean (by omega) (by omega)
          (by dsimp [idx]; omega) (by omega) hinD hcol'
      · have hd1 : idx (l, (a1, b1)) - idx (l, (a1, b2)) = 1 := by dsimp [idx]; omega
        have hinD : InD k m q (idx (l, (a1, b1)) - idx (l, (a1, b2))) := by
          left; rw [hd1]; exact ⟨by omega, by omega⟩
        exact clean_ne_of_inD hk (by omega) hclean (by omega) (by omega)
          (by dsimp [idx]; omega) (by omega) hinD hcol'.symm
    · have hle_idx : idx (l, (a1, b1)) ≤ idx (l, (a2, b2)) := by
        dsimp [idx]
        have : a1.val + 1 ≤ a2.val := by omega
        have : 2 * m * a1.val + 2 * m ≤ 2 * m * a2.val := by nlinarith only [this, hm]
        omega
      set da := a2.val - a1.val
      have hdiff_eq : idx (l, (a2, b2)) - idx (l, (a1, b1)) + b1.val = 2 * m * da + b2.val := by
        dsimp [idx] at hle_idx ⊢
        have : a1.val + da = a2.val := by omega
        have : 2 * m * a1.val + 2 * m * da = 2 * m * a2.val := by nlinarith only [this]
        omega
      have hinD : InD k m q (idx (l, (a2, b2)) - idx (l, (a1, b1))) := by
        by_cases h1 : da = 1 ∧ b1.val = 1 ∧ b2.val = 0
        · rcases h1 with ⟨hda_1, hb1, hb2⟩
          rw [hda_1, mul_one, hb1, hb2] at hdiff_eq
          left; refine ⟨?_, ?_⟩ <;> omega
        · right; left
          refine ⟨0, hq2, ?_⟩
          simp only [show k % 2 ≠ 1 by omega, ↓reduceIte, zero_mul, add_zero]
          have hlo : 2 * m ≤ idx (l, (a2, b2)) - idx (l, (a1, b1)) := by
            by_cases hda_eq1 : da = 1
            · rw [hda_eq1, mul_one] at hdiff_eq; omega
            · have hda_ge2 : 2 ≤ da := by omega
              have : 4 * m ≤ 2 * m * da := by nlinarith only [hda_ge2]
              omega
          have hhi : idx (l, (a2, b2)) - idx (l, (a1, b1)) ≤ (k - 4) * m + 2 := by
            have : 2 * (s - 1) = k - 4 := by omega
            have : 2 * m * da ≤ (k - 4) * m := by nlinarith only [hda2, this]
            omega
          exact ⟨hlo, hhi⟩
      exact clean_ne_of_inD hk (by omega) hclean (by omega) (by omega)
        hle_idx (by omega) hinD hcol'
    · have hle_idx : idx (l, (a1, b1)) ≤ idx (l, (a2, b2)) := by
        dsimp [idx]
        have : a1.val + 1 ≤ a2.val := by omega
        have : 2 * m * a1.val + 2 * m ≤ 2 * m * a2.val := by nlinarith only [this, hm]
        omega
      set da := a2.val - a1.val
      have hdiff_eq : idx (l, (a2, b2)) - idx (l, (a1, b1)) + b1.val = 2 * m * da + b2.val := by
        dsimp [idx] at hle_idx ⊢
        have : a1.val + da = a2.val := by omega
        have : 2 * m * a1.val + 2 * m * da = 2 * m * a2.val := by nlinarith only [this]
        omega
      have hinD : InD k m q (idx (l, (a2, b2)) - idx (l, (a1, b1))) := by
        right; right
        refine ⟨heven, 0, hq2, ?_, ?_⟩
        · simp only [zero_mul, add_zero]
          have : 2 * (s + 2) = k + 2 := by omega
          have : (k + 2) * m ≤ 2 * m * da := by nlinarith only [hda1, this]
          omega
        · simp only [zero_mul, add_zero]
          have : 2 * (2 * s) = 2 * k - 4 := by omega
          have : 2 * m * da ≤ (2 * k - 4) * m := by nlinarith only [hda2, this]
          omega
      exact clean_ne_of_inD hk (by omega) hclean (by omega) (by omega)
        hle_idx (by omega) hinD hcol'
  have hbij : ((Finset.Ico i (i + periodL k m)).filter
      (fun x : ℕ => c (x : ZMod (orderN k m q)) = γ)).card =
      ((Finset.univ : Finset (Fin m × (Fin (2 * s + 1) × Fin 2))).filter
        (fun p => Fin.cast hk_eq (c ((idx p : ℕ) : ZMod (orderN k m q))) = γ')).card := by
    symm
    apply Finset.card_bij (fun p _ => idx p)
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      refine ⟨hidx_mem p, ?_⟩
      simpa [γ'] using congrArg (Fin.cast hk_eq.symm) hp.2
    · intro p1 _ p2 _ heq; exact hidx_inj heq
    · intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨p, rfl⟩ := hidx_surj x hx.1
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      simp [γ', hx.2]
  rw [hbij, Finset.card_filter, Fintype.sum_prod_type]
  have hsum_eq : ∑ l : Fin m, ∑ p : Fin (2 * s + 1) × Fin 2,
      (if Fin.cast hk_eq (c ((idx (l, p) : ℕ) : ZMod (orderN k m q))) = γ' then 1 else 0) =
      ∑ _ : Fin m, 2 := by
    apply Finset.sum_congr rfl
    intro l _
    rw [← Finset.card_filter]
    exact hring l
  rw [hsum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- Unified Claim 4.4(a): every `L`-window in clean `[1, 3L]` has `L / (k - 1)` of each color. -/
lemma local_count {k m q : ℕ} (hk : 5 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q hk (by omega)) c (t : ZMod (orderN k m q)))
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i + periodL k m - 1 ≤ 3 * periodL k m) (γ : Fin (k - 1)) :
    ((Finset.Ico i (i + periodL k m)).filter
      (fun x : ℕ => c (x : ZMod (orderN k m q)) = γ)).card = periodL k m / (k - 1) := by
  rcases Nat.mod_two_eq_zero_or_one k with hev | hodd
  · rw [local_count_even hk hm hq hev hclean hi1 hi2 γ, periodL_even hev]
    have : 2 * (k - 1) * m = (k - 1) * (2 * m) := by ring
    rw [this, Nat.mul_div_right _ (by omega)]
  · rw [local_count_odd hk hm hq hodd hclean hi1 hi2 γ, periodL_odd hodd]
    rw [Nat.mul_div_right _ (by omega)]

/-- Claim 4.4(b): `c` is `L`-periodic on the clean `3L`-block `[1, 3L]`. -/
lemma local_periodic {k m q : ℕ} (hk : 5 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q hk (by omega)) c (t : ZMod (orderN k m q)))
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * periodL k m) :
    c ((i + periodL k m : ℕ) : ZMod (orderN k m q)) = c (i : ZMod (orderN k m q)) := by
  have hLpos : 0 < periodL k m := periodL_pos hk (by omega)
  set γ := c (i : ZMod (orderN k m q))
  have hc1 := local_count hk hm hq hclean hi1 (by omega) γ
  have hc2 := local_count hk hm hq hclean (i := i + 1) (by omega) (by omega) γ
  have hI1 : Finset.Ico i (i + periodL k m) = insert i (Finset.Ico (i + 1) (i + periodL k m)) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hI2 : Finset.Ico (i + 1) (i + 1 + periodL k m) =
      insert (i + periodL k m) (Finset.Ico (i + 1) (i + periodL k m)) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hni1 : i ∉ Finset.Ico (i + 1) (i + periodL k m) := by simp
  rw [hI1, Finset.filter_insert, ite_eq_left rfl,
    Finset.card_insert_of_notMem (fun h => hni1 (Finset.mem_filter.mp h).1)] at hc1
  rw [hI2, Finset.filter_insert] at hc2
  by_contra hne
  rw [ite_eq_right hne] at hc2
  omega

/-- Expected periodic coloring `φ_e : ℤ → Fin (k - 1)` extended from `[1, L]`. -/
def phiE (k m q : ℕ) (c : ZMod (orderN k m q) → Fin (k - 1)) (z : ℤ) : Fin (k - 1) :=
  c (((1 + ((z - 1) % (periodL k m : ℤ)).toNat : ℕ) : ZMod (orderN k m q)))

lemma phiE_eq_of_emod_eq {k m q : ℕ} (c : ZMod (orderN k m q) → Fin (k - 1)) {x y : ℤ}
    (h : (x - y) % (periodL k m : ℤ) = 0) :
    phiE k m q c x = phiE k m q c y := by
  unfold phiE
  have hmod : (x - 1) % (periodL k m : ℤ) = (y - 1) % (periodL k m : ℤ) := by
    have : x - 1 = (y - 1) + (x - y) := by ring
    rw [this, Int.add_emod, h, add_zero, Int.emod_emod]
  rw [hmod]

lemma phiE_sub_L {k m q : ℕ} (c : ZMod (orderN k m q) → Fin (k - 1)) (z : ℤ) :
    phiE k m q c (z - periodL k m) = phiE k m q c z :=
  phiE_eq_of_emod_eq c (by simp)

lemma phiE_eq_c_of_clean {k m q : ℕ} (hk : 5 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q hk (by omega)) c (t : ZMod (orderN k m q)))
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 3 * periodL k m) :
    phiE k m q c (i : ℤ) = c (i : ZMod (orderN k m q)) := by
  have hLpos : 0 < periodL k m := periodL_pos hk (by omega)
  have hsub : ((i : ℤ) - 1) % (periodL k m : ℤ) = (((i - 1) % periodL k m : ℕ) : ℤ) := by
    have : (i : ℤ) - 1 = ((i - 1 : ℕ) : ℤ) := by omega
    rw [this]; exact_mod_cast rfl
  unfold phiE
  rw [hsub, Int.toNat_natCast]
  by_cases h1 : i ≤ periodL k m
  · have : (i - 1) % periodL k m = i - 1 := Nat.mod_eq_of_lt (by omega)
    rw [this, show 1 + (i - 1) = i by omega]
  · by_cases h2 : i ≤ 2 * periodL k m
    · have hmod : (i - 1) % periodL k m = i - 1 - periodL k m := by
        have h' : i - 1 = (i - 1 - periodL k m) + periodL k m := by omega
        conv_lhs => rw [h']
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, show 1 + (i - 1 - periodL k m) = i - periodL k m by omega]
      have := local_periodic hk hm hq hclean (i := i - periodL k m) (by omega) (by omega)
      rw [show i - periodL k m + periodL k m = i by omega] at this
      exact this.symm
    · have hmod : (i - 1) % periodL k m = i - 1 - 2 * periodL k m := by
        have h' : i - 1 = (i - 1 - 2 * periodL k m) + periodL k m * 2 := by omega
        conv_lhs => rw [h']
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, show 1 + (i - 1 - 2 * periodL k m) = i - 2 * periodL k m by omega]
      have hstep1 := local_periodic hk hm hq hclean (i := i - 2 * periodL k m) (by omega) (by omega)
      have hstep2 := local_periodic hk hm hq hclean (i := i - periodL k m) (by omega) (by omega)
      rw [show i - 2 * periodL k m + periodL k m = i - periodL k m by omega] at hstep1
      rw [show i - periodL k m + periodL k m = i by omega] at hstep2
      exact (hstep2.trans hstep1).symm

/-- Subclaim B.1 (for all `k ≥ 5`): if `(x - y) % L = d` with `d < L` and `InD k m q d`,
then `phiE x ≠ phiE y`. -/
lemma phiE_ne_of_inD {k m q : ℕ} (hk : 5 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q hk (by omega)) c (t : ZMod (orderN k m q)))
    {x y : ℤ} {d : ℕ} (hd_lt : d < periodL k m) (hinD : InD k m q d)
    (hmod : (x - y) % (periodL k m : ℤ) = (d : ℤ)) :
    phiE k m q c x ≠ phiE k m q c y := by
  have hLpos : 0 < periodL k m := periodL_pos hk (by omega)
  have hnn_x : 0 ≤ (x - 1) % (periodL k m : ℤ) :=
    Int.emod_nonneg (x - 1) (by omega : (periodL k m : ℤ) ≠ 0)
  have hlt_x : (x - 1) % (periodL k m : ℤ) < (periodL k m : ℤ) :=
    Int.emod_lt_of_pos (x - 1) (by omega : (0 : ℤ) < periodL k m)
  let rx : ℕ := ((x - 1) % (periodL k m : ℤ)).toNat
  have hrx_z : (rx : ℤ) = (x - 1) % (periodL k m : ℤ) := Int.toNat_of_nonneg hnn_x
  have hrx_lt : rx < periodL k m := by omega
  let i0 : ℕ := periodL k m + 1 + rx
  let j0 : ℕ := i0 - d
  have hmod_x : (x - (i0 : ℤ)) % (periodL k m : ℤ) = 0 := by
    have hdiv := Int.emod_add_mul_ediv (x - 1) (periodL k m : ℤ)
    have hdiff : x - (i0 : ℤ) = ((x - 1) / (periodL k m : ℤ) - 1) * (periodL k m : ℤ) := by
      have : (i0 : ℤ) = (periodL k m : ℤ) + 1 + (rx : ℤ) := by
        simp only [i0, Nat.cast_add, Nat.cast_one]
      linarith only [hrx_z, hdiv, this]
    rw [hdiff]; exact Int.mul_emod_left _ _
  have hi0_eq : phiE k m q c x = c (i0 : ZMod (orderN k m q)) := by
    rw [phiE_eq_of_emod_eq c hmod_x,
      phiE_eq_c_of_clean hk hm hq hclean (by dsimp [i0]; omega) (by dsimp [i0]; omega)]
  have hj0_eq : phiE k m q c y = c (j0 : ZMod (orderN k m q)) := by
    have hmod_y : (y - (j0 : ℤ)) % (periodL k m : ℤ) = 0 := by
      have hj0z : (j0 : ℤ) = (i0 : ℤ) - (d : ℤ) := by dsimp [j0, i0]; omega
      have hdecomp : y - (j0 : ℤ) = (x - (i0 : ℤ)) - ((x - y) - (d : ℤ)) := by linarith only [hj0z]
      rw [hdecomp, Int.sub_emod, hmod_x, zero_sub]
      have hxy : ((x - y) - (d : ℤ)) % (periodL k m : ℤ) = 0 := by
        rw [Int.sub_emod, hmod,
          Int.emod_eq_of_lt (Int.natCast_nonneg d) (Int.ofNat_lt.mpr hd_lt),
          sub_self, Int.zero_emod]
      rw [hxy]; simp
    rw [phiE_eq_of_emod_eq c hmod_y,
      phiE_eq_c_of_clean hk hm hq hclean (by dsimp [j0, i0]; omega) (by dsimp [j0, i0]; omega)]
  rw [hi0_eq, hj0_eq]
  have hhalf := three_L_le_half_N (k := k) (m := m) hq
  have hsub : i0 - j0 = d := by dsimp [j0, i0]; omega
  exact (clean_ne_of_inD hk (by omega) hclean (a := j0) (b := i0)
    (by dsimp [j0, i0]; omega) (by dsimp [j0, i0]; omega)
    (by dsimp [j0, i0]; omega) (by dsimp [j0, i0]; omega) (hsub ▸ hinD)).symm

/-- Every `L`-interval in `ℕ` has `L / (k - 1)` occurrences of each expected color `γ`. -/
lemma phiE_count_Ico {k m q : ℕ} (hk : 5 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q hk (by omega)) c (t : ZMod (orderN k m q)))
    (a : ℕ) (γ : Fin (k - 1)) :
    ((Finset.Ico a (a + periodL k m)).filter
      (fun x : ℕ => phiE k m q c (x : ℤ) = γ)).card =
      periodL k m / (k - 1) := by
  have hLpos : 0 < periodL k m := periodL_pos hk (by omega)
  let f : ℕ → ℕ := fun x => 1 + (((x : ℤ) - 1) % (periodL k m : ℤ)).toNat
  have hf_mem : ∀ x : ℕ, f x ∈ Finset.Ico 1 (1 + periodL k m) := by
    intro x
    rw [Finset.mem_Ico]
    have hnn := Int.emod_nonneg ((x : ℤ) - 1) (by omega : (periodL k m : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos ((x : ℤ) - 1) (by omega : (0 : ℤ) < periodL k m)
    have hto : ((((x : ℤ) - 1) % (periodL k m : ℤ)).toNat : ℤ) =
        ((x : ℤ) - 1) % (periodL k m : ℤ) := Int.toNat_of_nonneg hnn
    dsimp [f]; omega
  have hf_phi : ∀ x : ℕ, c ((f x : ℕ) : ZMod (orderN k m q)) = phiE k m q c (x : ℤ) :=
    fun _ => rfl
  have hcard : ((Finset.Ico a (a + periodL k m)).filter
      (fun x : ℕ => phiE k m q c (x : ℤ) = γ)).card =
      ((Finset.Ico 1 (1 + periodL k m)).filter
        (fun y : ℕ => c (y : ZMod (orderN k m q)) = γ)).card := by
    apply Finset.card_bij (fun x _ => f x)
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hf_mem x, by rw [hf_phi]; exact hx.2⟩
    · intro x1 hx1 x2 hx2 heq
      rw [Finset.mem_filter, Finset.mem_Ico] at hx1 hx2
      have h1 : (((x1 : ℤ) - 1) % (periodL k m : ℤ)) =
          (((x2 : ℤ) - 1) % (periodL k m : ℤ)) := by
        have hnn1 := Int.emod_nonneg ((x1 : ℤ) - 1) (by omega : (periodL k m : ℤ) ≠ 0)
        have hnn2 := Int.emod_nonneg ((x2 : ℤ) - 1) (by omega : (periodL k m : ℤ) ≠ 0)
        dsimp [f] at heq; omega
      have hdiv : (periodL k m : ℤ) ∣ ((x1 : ℤ) - (x2 : ℤ)) := by
        rw [Int.dvd_iff_emod_eq_zero]
        have : (x1 : ℤ) - (x2 : ℤ) = ((x1 : ℤ) - 1) - ((x2 : ℤ) - 1) := by ring
        rw [this, Int.sub_emod, h1]; simp
      obtain ⟨t, ht⟩ := hdiv
      have ht0 : t = 0 := by nlinarith only [ht, hx1.1.1, hx1.1.2, hx2.1.1, hx2.1.2, hLpos]
      rw [ht0, mul_zero] at ht
      omega
    · intro y hy
      rw [Finset.mem_filter, Finset.mem_Ico] at hy
      have hnn := Int.emod_nonneg ((y : ℤ) - (a : ℤ)) (by omega : (periodL k m : ℤ) ≠ 0)
      have hlt := Int.emod_lt_of_pos ((y : ℤ) - (a : ℤ)) (by omega : (0 : ℤ) < periodL k m)
      let r : ℕ := (((y : ℤ) - (a : ℤ)) % (periodL k m : ℤ)).toNat
      have hrz : (r : ℤ) = ((y : ℤ) - (a : ℤ)) % (periodL k m : ℤ) := Int.toNat_of_nonneg hnn
      have hr_lt : r < periodL k m := by omega
      refine ⟨a + r, ?_, ?_⟩
      · have hmod : ((a + r : ℕ) : ℤ) - (y : ℤ) =
            -(((y : ℤ) - (a : ℤ)) / (periodL k m : ℤ)) * (periodL k m : ℤ) := by
          have hd := Int.emod_add_mul_ediv ((y : ℤ) - (a : ℤ)) (periodL k m : ℤ)
          push_cast; linarith only [hrz, hd]
        have hphi_eq : phiE k m q c ((a + r : ℕ) : ℤ) = c (y : ZMod (orderN k m q)) := by
          have h1 : phiE k m q c ((a + r : ℕ) : ℤ) = phiE k m q c (y : ℤ) :=
            phiE_eq_of_emod_eq c (by rw [hmod]; exact Int.mul_emod_left _ _)
          rw [h1, phiE_eq_c_of_clean hk hm hq hclean hy.1.1 (by omega)]
        rw [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, by omega⟩, hphi_eq.trans hy.2⟩
      · have hmod : (((a + r : ℕ) : ℤ) - 1) % (periodL k m : ℤ) =
            ((y : ℤ) - 1) % (periodL k m : ℤ) := by
          have hd := Int.emod_add_mul_ediv ((y : ℤ) - (a : ℤ)) (periodL k m : ℤ)
          have h1 : ((a + r : ℕ) : ℤ) - 1 = ((y : ℤ) - 1) +
              (-(((y : ℤ) - (a : ℤ)) / (periodL k m : ℤ))) * (periodL k m : ℤ) := by
            push_cast; linarith only [hrz, hd]
          rw [h1, Int.add_mul_emod_self_right]
        dsimp [f]
        rw [← Nat.cast_add, hmod, Int.emod_eq_of_lt (by omega) (by omega)]
        omega
  rw [hcard]
  exact local_count hk hm hq hclean (le_refl 1) (by omega) γ

/-! ## Section 5: Two Color Options (Claim 4.8) -/

/-- Claim 4.8 for odd `k ≥ 5`: for `1 ≤ i ≤ (q / 4 + 1) * L`, `c i ∈ {φ_e i, φ_e (i - 1)}`. -/
lemma two_color_options_odd {k m q : ℕ} (hk : 5 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q) (hodd : k % 2 = 1)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q hk (by omega)) c (t : ZMod (orderN k m q)))
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ (q / 4 + 1) * periodL k m) :
    c (i : ZMod (orderN k m q)) = phiE k m q c (i : ℤ) ∨
      c (i : ZMod (orderN k m q)) = phiE k m q c ((i : ℤ) - 1) := by
  by_cases hle : i ≤ 3 * periodL k m
  · left; exact (phiE_eq_c_of_clean hk hm hq hclean hi1 hle).symm
  push Not at hle
  have hL : periodL k m = (k - 1) * m := periodL_odd hodd
  have hLpos : 0 < periodL k m := periodL_pos hk (by omega)
  have hq2 : 0 < q / 2 := by omega
  let i0 : ℕ := 2 * periodL k m + 1 + (i - 1) % periodL k m
  have hi0_lo : 2 * periodL k m + 1 ≤ i0 := by dsimp [i0]; omega
  have hi0_hi : i0 ≤ 3 * periodL k m := by
    have := Nat.mod_lt (i - 1) hLpos
    dsimp [i0]; omega
  have hdiv_i : periodL k m * ((i - 1) / periodL k m) + (i - 1) % periodL k m = i - 1 :=
    Nat.div_add_mod (i - 1) (periodL k m)
  let q' : ℕ := (i - 1) / periodL k m - 2
  have hq'_ge1 : 1 ≤ q' := by
    have : 3 * periodL k m ≤ i - 1 := by omega
    have hge3 : 3 ≤ (i - 1) / periodL k m := by
      rw [Nat.le_div_iff_mul_le hLpos]; omega
    dsimp [q']; omega
  have hq'_lt : q' < q / 2 := by
    have hle_div : (i - 1) / periodL k m ≤ q / 4 + 1 := by
      have : i - 1 < (q / 4 + 1) * periodL k m := by omega
      have := (Nat.div_lt_iff_lt_mul hLpos).mpr this
      omega
    dsimp [q']; omega
  have hi_eq : i = i0 + q' * periodL k m := by
    have hge3 : 3 ≤ (i - 1) / periodL k m := by
      rw [Nat.le_div_iff_mul_le hLpos]; omega
    have hmul : (q' + 2) * periodL k m = periodL k m * ((i - 1) / periodL k m) := by
      have : q' + 2 = (i - 1) / periodL k m := by dsimp [q']; omega
      rw [this, mul_comm]
    have hadd : (q' + 2) * periodL k m = q' * periodL k m + 2 * periodL k m := by ring
    dsimp [i0]; omega
  have hmod_i0 : ((i : ℤ) - (i0 : ℤ)) % (periodL k m : ℤ) = 0 := by
    have hsub : (i : ℤ) - (i0 : ℤ) = (q' : ℤ) * (periodL k m : ℤ) := by
      have : (i : ℤ) = (i0 : ℤ) + (q' : ℤ) * (periodL k m : ℤ) := by exact_mod_cast hi_eq
      linarith only [this]
    rw [hsub]; exact Int.mul_emod_left _ _
  have hmod_i0_sub : (((i : ℤ) - 1) - ((i0 - 1 : ℕ) : ℤ)) % (periodL k m : ℤ) = 0 := by
    have hsub : ((i : ℤ) - 1) - ((i0 - 1 : ℕ) : ℤ) = (i : ℤ) - (i0 : ℤ) := by omega
    rw [hsub]; exact hmod_i0
  have hkm_L : (k - 3) * m + 2 * m = periodL k m := by
    rw [hL, ← add_mul, show k - 3 + 2 = k - 1 by omega]
  let idx : Fin (k - 1) → ℕ := fun t => i0 - 2 * m * (t.val / 2) - t.val % 2
  have hidx_bounds : ∀ t : Fin (k - 1), periodL k m + 1 ≤ idx t ∧ idx t ≤ 3 * periodL k m := by
    intro t
    have ht : t.val / 2 ≤ (k - 3) / 2 := by omega
    have h2 : 2 * ((k - 3) / 2) = k - 3 := by omega
    have hle_t : 2 * m * (t.val / 2) ≤ (k - 3) * m := by nlinarith only [ht, h2]
    dsimp [idx]; omega
  -- `c ∘ idx` is injective because `idx` is a `(k - 1)`-clique inside clean `[1, 3L]`.
  have hinj : Function.Injective (fun t : Fin (k - 1) => c (idx t : ZMod (orderN k m q))) := by
    intro t1 t2 hcol
    by_contra hne
    have hlt_or : t1.val < t2.val ∨ t2.val < t1.val := Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h))
    have hclique : ∀ a b : Fin (k - 1), a.val < b.val →
        c (idx a : ZMod (orderN k m q)) ≠ c (idx b : ZMod (orderN k m q)) := by
      intro a b hab
      have ha_bd := hidx_bounds a
      have hb_bd := hidx_bounds b
      have hhalf := three_L_le_half_N (k := k) (m := m) hq
      have hba_le : idx b ≤ idx a := by
        dsimp [idx]
        by_cases hqeq : a.val / 2 = b.val / 2
        · rw [hqeq]; omega
        · have : a.val / 2 + 1 ≤ b.val / 2 := by omega
          have : 2 * m * (a.val / 2) + 2 * m ≤ 2 * m * (b.val / 2) := by nlinarith only [this, hm]
          omega
      have hinD : InD k m q (idx a - idx b) := by
        by_cases hqeq : a.val / 2 = b.val / 2
        · have hd1 : idx a - idx b = 1 := by
            dsimp [idx] at ha_bd hb_bd ⊢
            rw [hqeq] at ha_bd ⊢
            omega
          left; rw [hd1]; exact ⟨by omega, by omega⟩
        · set da := b.val / 2 - a.val / 2
          have hda1 : 1 ≤ da := by omega
          have hda2 : da ≤ (k - 3) / 2 := by omega
          have hmul : 2 * m * (a.val / 2) + 2 * m * da = 2 * m * (b.val / 2) := by
            have : a.val / 2 + da = b.val / 2 := by omega
            nlinarith only [this]
          have hdiff_eq : idx a - idx b + a.val % 2 = 2 * m * da + b.val % 2 := by
            have ha_sub : 2 * m * (a.val / 2) + a.val % 2 ≤ i0 := by
              have h1 : a.val / 2 ≤ (k - 3) / 2 := by omega
              have h2 : 2 * ((k - 3) / 2) = k - 3 := by omega
              have : 2 * m * (a.val / 2) ≤ (k - 3) * m := by nlinarith only [h1, h2]
              omega
            have hb_sub : 2 * m * (b.val / 2) + b.val % 2 ≤ i0 := by
              have h1 : b.val / 2 ≤ (k - 3) / 2 := by omega
              have h2 : 2 * ((k - 3) / 2) = k - 3 := by omega
              have : 2 * m * (b.val / 2) ≤ (k - 3) * m := by nlinarith only [h1, h2]
              omega
            dsimp [idx] at hba_le ⊢; omega
          by_cases h1 : da = 1 ∧ a.val % 2 = 1 ∧ b.val % 2 = 0
          · rcases h1 with ⟨hda_1, ha1, hb0⟩
            rw [hda_1, mul_one, ha1, hb0] at hdiff_eq
            left; exact ⟨by omega, by omega⟩
          · right; left
            refine ⟨0, hq2, ?_⟩
            simp only [hodd, ↓reduceIte, zero_mul, add_zero]
            have hlo : 2 * m ≤ idx a - idx b := by
              by_cases hda_eq1 : da = 1
              · rw [hda_eq1, mul_one] at hdiff_eq; omega
              · have hda_ge2 : 2 ≤ da := by omega
                have : 4 * m ≤ 2 * m * da := by nlinarith only [hda_ge2]
                omega
            have hhi : idx a - idx b ≤ (k - 3) * m + 1 := by
              have h2 : 2 * ((k - 3) / 2) = k - 3 := by omega
              have : 2 * m * da ≤ (k - 3) * m := by nlinarith only [hda2, h2]
              omega
            exact ⟨hlo, hhi⟩
      exact (clean_ne_of_inD hk (by omega) hclean (a := idx b) (b := idx a)
        (by omega) (by omega) hba_le (by omega) hinD).symm
    rcases hlt_or with hlt | hgt
    · exact hclique t1 t2 hlt hcol
    · exact hclique t2 t1 hgt hcol.symm
  have hsurj : Function.Surjective (fun t : Fin (k - 1) => c (idx t : ZMod (orderN k m q))) :=
    Finite.surjective_of_injective hinj
  obtain ⟨t, ht_col⟩ := hsurj (c (i : ZMod (orderN k m q)))
  dsimp only at ht_col
  have ht_lt2 : t.val < 2 := by
    by_contra hge2
    push Not at hge2
    have ht_bd := hidx_bounds t
    have hq_ge1 : 1 ≤ t.val / 2 := by omega
    have hq_le : t.val / 2 ≤ (k - 3) / 2 := by omega
    have hdiff_eq : i - idx t = q' * periodL k m + 2 * m * (t.val / 2) + t.val % 2 := by
      have : 2 * m * (t.val / 2) + t.val % 2 ≤ i0 := by
        have h2 : 2 * ((k - 3) / 2) = k - 3 := by omega
        have : 2 * m * (t.val / 2) ≤ (k - 3) * m := by nlinarith only [hq_le, h2]
        omega
      dsimp [idx]; omega
    have hdiff_half : i - idx t ≤ orderN k m q / 2 := by
      unfold orderN
      have h1 : (q / 4) * periodL k m ≤ (q / 2) * periodL k m :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : 2 * (q / 2) ≤ q := by omega
      have h3 : 2 * ((q / 2) * periodL k m) ≤ q * periodL k m := by
        have : 2 * ((q / 2) * periodL k m) = (2 * (q / 2)) * periodL k m := by ring
        rw [this]; exact Nat.mul_le_mul_right _ h2
      have h4 : i - idx t ≤ (q / 4) * periodL k m := by
        have : (q / 4 + 1) * periodL k m = (q / 4) * periodL k m + periodL k m := by ring
        omega
      omega
    have hinD : InD k m q (i - idx t) := by
      right; left
      refine ⟨q', hq'_lt, ?_⟩
      simp only [hodd, ↓reduceIte]
      have hlo : 2 * m + q' * periodL k m ≤ i - idx t := by
        have : 2 * m ≤ 2 * m * (t.val / 2) := by nlinarith only [hq_ge1]
        omega
      have hhi : i - idx t ≤ (k - 3) * m + 1 + q' * periodL k m := by
        have h2 : 2 * ((k - 3) / 2) = k - 3 := by omega
        have : 2 * m * (t.val / 2) ≤ (k - 3) * m := by nlinarith only [hq_le, h2]
        omega
      exact ⟨hlo, hhi⟩
    exact clean_ne_of_inD hk (by omega) hclean (a := idx t) (b := i)
      (by omega) (by omega) (by omega) hdiff_half hinD ht_col
  rcases (by omega : t.val = 0 ∨ t.val = 1) with ht0 | ht1
  · left
    have hidx0 : idx t = i0 := by dsimp [idx]; rw [ht0]; simp
    rw [← ht_col, hidx0, ← phiE_eq_c_of_clean hk hm hq hclean (by omega) hi0_hi]
    exact (phiE_eq_of_emod_eq c hmod_i0).symm
  · right
    have hidx1 : idx t = i0 - 1 := by dsimp [idx]; rw [ht1]; simp
    rw [← ht_col, hidx1, ← phiE_eq_c_of_clean hk hm hq hclean (by omega) (by omega)]
    exact (phiE_eq_of_emod_eq c hmod_i0_sub).symm

/-- Claim 4.8 for ALL even `k ≥ 6` (unified paired-ring proof from Section 8.2 of `paper_k4`). -/
lemma two_color_options_even {k m q : ℕ} (hk : 5 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q)
    (heven : k % 2 = 0)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q hk (by omega)) c (t : ZMod (orderN k m q)))
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ (q / 4 + 1) * periodL k m) :
    c (i : ZMod (orderN k m q)) = phiE k m q c (i : ℤ) ∨
      c (i : ZMod (orderN k m q)) = phiE k m q c ((i : ℤ) - 1) := by
  by_cases hle : i ≤ 3 * periodL k m
  · left; exact (phiE_eq_c_of_clean hk hm hq hclean hi1 hle).symm
  push Not at hle
  have hk6 : 6 ≤ k := by omega
  have hL : periodL k m = 2 * (k - 1) * m := periodL_even heven
  have hLpos : 0 < periodL k m := periodL_pos hk (by omega)
  have hq2 : 0 < q / 2 := by omega
  let s : ℕ := (k - 2) / 2
  have hk_eq : k - 1 = 2 * s + 1 := by dsimp [s]; omega
  have hs2 : 2 ≤ s := by dsimp [s]; omega
  let i0 : ℕ := 2 * periodL k m + 1 + (i - 1) % periodL k m
  have hi0_lo : 2 * periodL k m + 1 ≤ i0 := by dsimp [i0]; omega
  have hi0_hi : i0 ≤ 3 * periodL k m := by
    have := Nat.mod_lt (i - 1) hLpos
    dsimp [i0]; omega
  have hdiv_i : periodL k m * ((i - 1) / periodL k m) + (i - 1) % periodL k m = i - 1 :=
    Nat.div_add_mod (i - 1) (periodL k m)
  let q' : ℕ := (i - 1) / periodL k m - 2
  have hq'_lt : q' < q / 2 := by
    have hle_div : (i - 1) / periodL k m ≤ q / 4 + 1 := by
      have : i - 1 < (q / 4 + 1) * periodL k m := by omega
      have := (Nat.div_lt_iff_lt_mul hLpos).mpr this
      omega
    dsimp [q']; omega
  have hi_eq : i = i0 + q' * periodL k m := by
    have hge3 : 3 ≤ (i - 1) / periodL k m := by
      rw [Nat.le_div_iff_mul_le hLpos]; omega
    have hmul : (q' + 2) * periodL k m = periodL k m * ((i - 1) / periodL k m) := by
      have : q' + 2 = (i - 1) / periodL k m := by dsimp [q']; omega
      rw [this, mul_comm]
    have hadd : (q' + 2) * periodL k m = q' * periodL k m + 2 * periodL k m := by ring
    dsimp [i0]; omega
  have hmod_i0 : ((i : ℤ) - (i0 : ℤ)) % (periodL k m : ℤ) = 0 := by
    have hsub : (i : ℤ) - (i0 : ℤ) = (q' : ℤ) * (periodL k m : ℤ) := by
      have : (i : ℤ) = (i0 : ℤ) + (q' : ℤ) * (periodL k m : ℤ) := by exact_mod_cast hi_eq
      linarith only [this]
    rw [hsub]; exact Int.mul_emod_left _ _
  have hmod_i0_sub : (((i : ℤ) - 1) - ((i0 - 1 : ℕ) : ℤ)) % (periodL k m : ℤ) = 0 := by
    have hsub : ((i : ℤ) - 1) - ((i0 - 1 : ℕ) : ℤ) = (i : ℤ) - (i0 : ℤ) := by omega
    rw [hsub]; exact hmod_i0
  let idx : Fin (2 * s + 1) × Fin 2 → ℕ := fun p => i0 - 1 - 2 * m * p.1.val + p.2.val
  have hidx_bounds : ∀ p : Fin (2 * s + 1) × Fin 2,
      periodL k m + 1 ≤ idx p ∧ idx p ≤ 3 * periodL k m := by
    intro ⟨a, b⟩
    have ha : a.val ≤ k - 2 := by omega
    have hmul : 2 * m * a.val + 2 * m ≤ periodL k m := by
      rw [hL]
      have : a.val + 1 ≤ k - 1 := by omega
      have : 2 * m * (a.val + 1) ≤ 2 * m * (k - 1) := Nat.mul_le_mul_left _ this
      linarith only [this]
    dsimp [idx]; omega
  -- Paired-ring property on `idx`: same color implies `a2 - a1 ∈ {s, s + 1}`.
  let f : Fin (2 * s + 1) × Fin 2 → Fin (2 * s + 1) :=
    fun p => Fin.cast hk_eq (c (idx p : ZMod (orderN k m q)))
  have hpair : ∀ p1 p2 : Fin (2 * s + 1) × Fin 2, p1 ≠ p2 → p1.1.val ≤ p2.1.val →
      f p1 = f p2 → p2.1.val - p1.1.val = s ∨ p2.1.val - p1.1.val = s + 1 := by
    intro ⟨a1, b1⟩ ⟨a2, b2⟩ hne ha_le hcol
    dsimp at ha_le ⊢
    have hcol' : c (idx (a1, b1) : ZMod (orderN k m q)) =
        c (idx (a2, b2) : ZMod (orderN k m q)) := by
      simpa [f] using congrArg (Fin.cast hk_eq.symm) hcol
    by_contra hnot
    push Not at hnot
    have hb1 := hidx_bounds (a1, b1)
    have hb2 := hidx_bounds (a2, b2)
    have hhalf := three_L_le_half_N (k := k) (m := m) hq
    have hda : a2.val - a1.val = 0 ∨
        (1 ≤ a2.val - a1.val ∧ a2.val - a1.val ≤ s - 1) ∨
        (s + 2 ≤ a2.val - a1.val ∧ a2.val - a1.val ≤ 2 * s) := by omega
    rcases hda with hda0 | ⟨hda1, hda2⟩ | ⟨hda1, hda2⟩
    · have haeq : a1 = a2 := Fin.ext (by omega)
      subst haeq
      have hbne : b1.val ≠ b2.val := fun h => hne (Prod.ext rfl (Fin.ext h))
      rcases Nat.lt_or_gt_of_ne hbne with hlt | hgt
      · have hd1 : idx (a1, b2) - idx (a1, b1) = 1 := by dsimp [idx]; omega
        have hinD : InD k m q (idx (a1, b2) - idx (a1, b1)) := by
          left; rw [hd1]; exact ⟨by omega, by omega⟩
        exact clean_ne_of_inD hk (by omega) hclean (by omega) (by omega)
          (by dsimp [idx]; omega) (by omega) hinD hcol'
      · have hd1 : idx (a1, b1) - idx (a1, b2) = 1 := by dsimp [idx]; omega
        have hinD : InD k m q (idx (a1, b1) - idx (a1, b2)) := by
          left; rw [hd1]; exact ⟨by omega, by omega⟩
        exact clean_ne_of_inD hk (by omega) hclean (by omega) (by omega)
          (by dsimp [idx]; omega) (by omega) hinD hcol'.symm
    · set da := a2.val - a1.val
      have hsub_le : 2 * m * a2.val ≤ i0 - 1 := by
        have : 2 * m * a2.val ≤ periodL k m := by
          rw [hL]; have : a2.val ≤ k - 1 := by omega
          have := Nat.mul_le_mul_left (2 * m) this; linarith only [this]
        omega
      have hmul : 2 * m * a1.val + 2 * m * da = 2 * m * a2.val := by
        have : a1.val + da = a2.val := by omega
        nlinarith only [this]
      have hle_idx : idx (a2, b2) ≤ idx (a1, b1) := by
        have : 2 * m ≤ 2 * m * da := by nlinarith only [hda1]
        dsimp [idx]; omega
      have hdiff_eq : idx (a1, b1) - idx (a2, b2) + b2.val = 2 * m * da + b1.val := by
        dsimp [idx] at hle_idx ⊢; omega
      have hinD : InD k m q (idx (a1, b1) - idx (a2, b2)) := by
        by_cases h1 : da = 1 ∧ b1.val = 0 ∧ b2.val = 1
        · rcases h1 with ⟨hda_1, hb1_0, hb2_1⟩
          rw [hda_1, mul_one, hb1_0, hb2_1] at hdiff_eq
          left; exact ⟨by omega, by omega⟩
        · right; left
          refine ⟨0, hq2, ?_⟩
          simp only [show k % 2 ≠ 1 by omega, ↓reduceIte, zero_mul, add_zero]
          have hlo : 2 * m ≤ idx (a1, b1) - idx (a2, b2) := by
            by_cases hda_eq1 : da = 1
            · rw [hda_eq1, mul_one] at hdiff_eq; omega
            · have hda_ge2 : 2 ≤ da := by omega
              have : 4 * m ≤ 2 * m * da := by nlinarith only [hda_ge2]
              omega
          have hhi : idx (a1, b1) - idx (a2, b2) ≤ (k - 4) * m + 2 := by
            have : 2 * (s - 1) = k - 4 := by dsimp [s]; omega
            have : 2 * m * da ≤ (k - 4) * m := by nlinarith only [hda2, this]
            omega
          exact ⟨hlo, hhi⟩
      exact (clean_ne_of_inD hk (by omega) hclean (a := idx (a2, b2)) (b := idx (a1, b1))
        (by omega) (by omega) hle_idx (by omega) hinD).symm hcol'
    · set da := a2.val - a1.val
      have hsub_le : 2 * m * a2.val ≤ i0 - 1 := by
        have : 2 * m * a2.val ≤ periodL k m := by
          rw [hL]; have : a2.val ≤ k - 1 := by omega
          have := Nat.mul_le_mul_left (2 * m) this; linarith only [this]
        omega
      have hmul : 2 * m * a1.val + 2 * m * da = 2 * m * a2.val := by
        have : a1.val + da = a2.val := by omega
        nlinarith only [this]
      have hle_idx : idx (a2, b2) ≤ idx (a1, b1) := by
        have : 2 * m ≤ 2 * m * da := by nlinarith only [hda1]
        dsimp [idx]; omega
      have hdiff_eq : idx (a1, b1) - idx (a2, b2) + b2.val = 2 * m * da + b1.val := by
        dsimp [idx] at hle_idx ⊢; omega
      have hinD : InD k m q (idx (a1, b1) - idx (a2, b2)) := by
        right; right
        refine ⟨heven, 0, hq2, ?_, ?_⟩
        · simp only [zero_mul, add_zero]
          have : 2 * (s + 2) = k + 2 := by dsimp [s]; omega
          have : (k + 2) * m ≤ 2 * m * da := by nlinarith only [hda1, this]
          omega
        · simp only [zero_mul, add_zero]
          have : 2 * (2 * s) = 2 * k - 4 := by dsimp [s]; omega
          have : 2 * m * da ≤ (2 * k - 4) * m := by nlinarith only [hda2, this]
          omega
      exact (clean_ne_of_inD hk (by omega) hclean (a := idx (a2, b2)) (b := idx (a1, b1))
        (by omega) (by omega) hle_idx (by omega) hinD).symm hcol'
  -- Every color occurs exactly 2 times in `idx`, so `c i` occurs at two distinct pairs `p1 ≠ p2`.
  have hcnt2 := pairedRing_count_eq_two hs2 f hpair (Fin.cast hk_eq (c (i : ZMod (orderN k m q))))
  have h1lt : 1 < ((Finset.univ : Finset (Fin (2 * s + 1) × Fin 2)).filter
      (fun p => f p = Fin.cast hk_eq (c (i : ZMod (orderN k m q))))).card := by omega
  obtain ⟨p1, hp1, p2, hp2, hpne⟩ := Finset.one_lt_card.mp h1lt
  rw [Finset.mem_filter] at hp1 hp2
  -- Neither `p1` nor `p2` can be in rows `1..s-1` or `s+2..2s` (adjacent to `i` via `D2 ∪ D3`).
  have hrow_ok : ∀ p : Fin (2 * s + 1) × Fin 2,
      f p = Fin.cast hk_eq (c (i : ZMod (orderN k m q))) →
      p.1.val = 0 ∨ p.1.val = s ∨ p.1.val = s + 1 := by
    intro ⟨a, b⟩ hfp
    dsimp at hfp ⊢
    have hcol : c (idx (a, b) : ZMod (orderN k m q)) = c (i : ZMod (orderN k m q)) := by
      simpa [f] using congrArg (Fin.cast hk_eq.symm) hfp
    by_contra hnot
    push Not at hnot
    have hbd := hidx_bounds (a, b)
    have hsub_le : 2 * m * a.val ≤ i0 - 1 := by
      have : 2 * m * a.val ≤ periodL k m := by
        rw [hL]; have : a.val ≤ k - 1 := by omega
        have := Nat.mul_le_mul_left (2 * m) this; linarith only [this]
      omega
    have hdiff_eq : i - idx (a, b) + b.val = q' * periodL k m + 2 * m * a.val + 1 := by
      dsimp [idx]; omega
    have hdiff_half : i - idx (a, b) ≤ orderN k m q / 2 := by
      unfold orderN
      have h1 : (q / 4) * periodL k m ≤ (q / 2) * periodL k m :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : 2 * (q / 2) ≤ q := by omega
      have h3 : 2 * ((q / 2) * periodL k m) ≤ q * periodL k m := by
        have : 2 * ((q / 2) * periodL k m) = (2 * (q / 2)) * periodL k m := by ring
        rw [this]; exact Nat.mul_le_mul_right _ h2
      have h4 : i - idx (a, b) ≤ (q / 4) * periodL k m := by
        have : (q / 4 + 1) * periodL k m = (q / 4) * periodL k m + periodL k m := by ring
        omega
      omega
    have hinD : InD k m q (i - idx (a, b)) := by
      rcases (by omega : (1 ≤ a.val ∧ a.val ≤ s - 1) ∨ (s + 2 ≤ a.val ∧ a.val ≤ 2 * s)) with
        ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
      · right; left
        refine ⟨q', hq'_lt, ?_⟩
        simp only [show k % 2 ≠ 1 by omega, ↓reduceIte]
        have hlo : 2 * m + q' * periodL k m ≤ i - idx (a, b) := by
          have : 2 * m ≤ 2 * m * a.val := by nlinarith only [ha1]
          omega
        have hhi : i - idx (a, b) ≤ (k - 4) * m + 2 + q' * periodL k m := by
          have : 2 * (s - 1) = k - 4 := by dsimp [s]; omega
          have : 2 * m * a.val ≤ (k - 4) * m := by nlinarith only [ha2, this]
          omega
        exact ⟨hlo, hhi⟩
      · right; right
        refine ⟨heven, q', hq'_lt, ?_, ?_⟩
        · have : 2 * (s + 2) = k + 2 := by dsimp [s]; omega
          have : (k + 2) * m ≤ 2 * m * a.val := by nlinarith only [ha1, this]
          omega
        · have : 2 * (2 * s) = 2 * k - 4 := by dsimp [s]; omega
          have : 2 * m * a.val ≤ (2 * k - 4) * m := by nlinarith only [ha2, this]
          omega
    exact clean_ne_of_inD hk (by omega) hclean (a := idx (a, b)) (b := i)
      (by omega) (by omega) (by omega) hdiff_half hinD hcol
  -- At least one of `p1, p2` must have `a.val = 0`, because two distinct pairs in `{s, s + 1}`
  -- have `|a2 - a1| ≤ 1 < s`, contradicting `hpair`.
  have hex0 : ∃ p : Fin (2 * s + 1) × Fin 2,
      p.1.val = 0 ∧ f p = Fin.cast hk_eq (c (i : ZMod (orderN k m q))) := by
    rcases hrow_ok p1 hp1.2 with h1 | h1 | h1
    · exact ⟨p1, h1, hp1.2⟩
    · rcases hrow_ok p2 hp2.2 with h2 | h2 | h2
      · exact ⟨p2, h2, hp2.2⟩
      · exfalso
        have := hpair p1 p2 hpne (by omega) (hp1.2.trans hp2.2.symm)
        omega
      · exfalso
        have := hpair p1 p2 hpne (by omega) (hp1.2.trans hp2.2.symm)
        omega
    · rcases hrow_ok p2 hp2.2 with h2 | h2 | h2
      · exact ⟨p2, h2, hp2.2⟩
      · exfalso
        have := hpair p2 p1 hpne.symm (by omega) (hp2.2.trans hp1.2.symm)
        omega
      · exfalso
        have := hpair p1 p2 hpne (by omega) (hp1.2.trans hp2.2.symm)
        omega
  obtain ⟨⟨a, b⟩, ha0, hfp⟩ := hex0
  have hcol : c (idx (a, b) : ZMod (orderN k m q)) = c (i : ZMod (orderN k m q)) := by
    simpa [f] using congrArg (Fin.cast hk_eq.symm) hfp
  rcases (by omega : b.val = 0 ∨ b.val = 1) with hb0 | hb1
  · right
    have hidx_eq : idx (a, b) = i0 - 1 := by dsimp [idx]; rw [ha0, hb0]; simp
    rw [← hcol, hidx_eq, ← phiE_eq_c_of_clean hk hm hq hclean (by omega) (by omega)]
    exact (phiE_eq_of_emod_eq c hmod_i0_sub).symm
  · left
    have hidx_eq : idx (a, b) = i0 := by dsimp [idx]; rw [ha0, hb1]; omega
    rw [← hcol, hidx_eq, ← phiE_eq_c_of_clean hk hm hq hclean (by omega) hi0_hi]
    exact (phiE_eq_of_emod_eq c hmod_i0).symm

/-- Unified Claim 4.8: for all `k ≥ 5` and `1 ≤ i ≤ (q / 4 + 1) * L`,
`c i = phiE i ∨ c i = phiE (i - 1)`. -/
lemma two_color_options {k m q : ℕ} (hk : 5 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q hk (by omega)) c (t : ZMod (orderN k m q)))
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ (q / 4 + 1) * periodL k m) :
    c (i : ZMod (orderN k m q)) = phiE k m q c (i : ℤ) ∨
      c (i : ZMod (orderN k m q)) = phiE k m q c ((i : ℤ) - 1) := by
  rcases Nat.mod_two_eq_zero_or_one k with hev | hodd
  · exact two_color_options_even hk hm hq hev hclean hi1 hi2
  · exact two_color_options_odd hk hm hq hodd hclean hi1 hi2

/-! ## Section 6: Local Structure (Claim 4.6 for `k ≥ 6`) -/

/-- Helper: `2 * m ∈ D_2`, so `phiE (z + 2 * m) ≠ phiE z` for all `k ≥ 5` and `z : ℤ`. -/
lemma phiE_ne_add_two_m {k m q : ℕ} (hk : 5 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q hk (by omega)) c (t : ZMod (orderN k m q)))
    (z : ℤ) :
    phiE k m q c (z + 2 * (m : ℤ)) ≠ phiE k m q c z := by
  have h2m_lt : 2 * m < periodL k m := by
    unfold periodL
    split_ifs with h
    · have : 4 * m ≤ (k - 1) * m := Nat.mul_le_mul_right m (by omega)
      omega
    · have : 8 * m ≤ 2 * (k - 1) * m := Nat.mul_le_mul_right m (by omega)
      omega
  have hinD : InD k m q (2 * m) := by
    right; left
    refine ⟨0, by omega, ?_⟩
    split_ifs with h
    · simp only [zero_mul, add_zero]
      have : 2 * m ≤ (k - 3) * m := Nat.mul_le_mul_right m (by omega)
      omega
    · simp only [zero_mul, add_zero]
      have : 2 * m ≤ (k - 4) * m := Nat.mul_le_mul_right m (by omega)
      omega
  apply phiE_ne_of_inD hk hm hq hclean h2m_lt hinD
  have hsub : (z + 2 * (m : ℤ)) - z = ((2 * m : ℕ) : ℤ) := by push_cast; ring
  rw [hsub]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr h2m_lt)

/-- Claim 4.7 (Case 1): for odd `k ≥ 7`, every color class of `φ_e` is a block of `m`
consecutive same-parity vertices modulo `L`. -/
lemma odd_ge7_color_class_block {k m q : ℕ} (hk : 7 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q)
    (hodd : k % 2 = 1)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q (by omega) (by omega)) c (t : ZMod (orderN k m q)))
    (γ : Fin (k - 1)) :
    ∃ t : ℤ, ∀ z : ℤ, phiE k m q c z = γ ↔
      ∃ a : ℕ, a < m ∧ (z - (t + 2 * (a : ℤ))) % (periodL k m : ℤ) = 0 := by
  have hk5 : 5 ≤ k := by omega
  have hL : periodL k m = (k - 1) * m := periodL_odd hodd
  have hLpos : 0 < periodL k m := periodL_pos hk5 (by omega)
  have hLdiv : periodL k m / (k - 1) = m := by rw [hL, Nat.mul_div_right _ (by omega)]
  -- Pick some `j ∈ [1, 1 + L)` with `phiE j = γ`.
  have hcnt1 := phiE_count_Ico hk5 hm hq hclean 1 γ
  rw [hLdiv] at hcnt1
  have hne1 : ((Finset.Ico 1 (1 + periodL k m)).filter
      (fun x : ℕ => phiE k m q c (x : ℤ) = γ)).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨j, hj⟩ := hne1
  rw [Finset.mem_filter, Finset.mem_Ico] at hj
  -- Look at `S_γ` inside `Ico (j + 2 * m) (j + 2 * m + L)`.
  let Sγ := (Finset.Ico (j + 2 * m) (j + 2 * m + periodL k m)).filter
    (fun x : ℕ => phiE k m q c (x : ℤ) = γ)
  have hSγ_card : Sγ.card = m := by
    have := phiE_count_Ico hk5 hm hq hclean (j + 2 * m) γ
    rwa [hLdiv] at this
  have hSγ_ne : Sγ.Nonempty := Finset.card_pos.mp (by omega)
  -- Every `l ∈ Sγ` lies in `[j + L - 2 * m + 2, j + L + 2 * m)`.
  have hSγ_lo : ∀ l ∈ Sγ, j + periodL k m - 2 * m + 2 ≤ l := by
    intro l hl
    rw [Finset.mem_filter, Finset.mem_Ico] at hl
    by_contra hlt
    push Not at hlt
    set d := l - j
    have hd_lo : 2 * m ≤ d := by omega
    have hkm : (k - 3) * m + 2 * m = periodL k m := by
      rw [hL, ← add_mul, show k - 3 + 2 = k - 1 by omega]
    have hd_hi : d ≤ (k - 3) * m + 1 := by omega
    have hd_lt : d < periodL k m := by omega
    have hinD : InD k m q d := by
      right; left
      refine ⟨0, by omega, ?_⟩
      simp only [hodd, ↓reduceIte, zero_mul, add_zero]
      exact ⟨hd_lo, hd_hi⟩
    have hmod : ((l : ℤ) - (j : ℤ)) % (periodL k m : ℤ) = (d : ℤ) := by
      have : (l : ℤ) - (j : ℤ) = (d : ℤ) := by omega
      rw [this]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg d) (Int.ofNat_lt.mpr hd_lt)
    exact phiE_ne_of_inD hk5 hm hq hclean hd_lt hinD hmod (hl.2.trans hj.2.symm)
  -- Let `t0` be the minimum element of `Sγ`.
  let t0 := Sγ.min' hSγ_ne
  have ht0_mem : t0 ∈ Sγ := Finset.min'_mem Sγ hSγ_ne
  have ht0_phi : phiE k m q c (t0 : ℤ) = γ := (Finset.mem_filter.mp ht0_mem).2
  have ht0_lo : j + periodL k m - 2 * m + 2 ≤ t0 := hSγ_lo t0 ht0_mem
  -- Every `l ∈ Sγ` satisfies `l = t0 + 2 * a` for some `a < m`.
  let T := (Finset.range m).image (fun a : ℕ => t0 + 2 * a)
  have hSγ_sub : Sγ ⊆ T := by
    intro l hl
    have hl_ge : t0 ≤ l := Finset.min'_le Sγ l hl
    have hl_hi : l < j + 2 * m + periodL k m := (Finset.mem_Ico.mp (Finset.mem_filter.mp hl).1).2
    have hl_phi : phiE k m q c (l : ℤ) = γ := (Finset.mem_filter.mp hl).2
    set d := l - t0
    have hd_bd : d < 4 * m - 2 := by
      have h4m : 2 * m ≤ periodL k m := by
        rw [hL]; have : 6 * m ≤ (k - 1) * m := Nat.mul_le_mul_right m (by omega); omega
      omega
    have hd_lt_L : d < periodL k m := by
      rw [hL]
      have : 6 * m ≤ (k - 1) * m := Nat.mul_le_mul_right m (by omega)
      omega
    have hd_lt_2m : d < 2 * m := by
      by_contra hge
      push Not at hge
      have hhi : d ≤ (k - 3) * m + 1 := by
        have : 4 * m ≤ (k - 3) * m := Nat.mul_le_mul_right m (by omega)
        omega
      have hinD : InD k m q d := by
        right; left
        refine ⟨0, by omega, ?_⟩
        simp only [hodd, ↓reduceIte, zero_mul, add_zero]
        exact ⟨hge, hhi⟩
      have hmod : ((l : ℤ) - (t0 : ℤ)) % (periodL k m : ℤ) = (d : ℤ) := by
        have : (l : ℤ) - (t0 : ℤ) = (d : ℤ) := by omega
        rw [this]
        exact Int.emod_eq_of_lt (Int.natCast_nonneg d) (Int.ofNat_lt.mpr hd_lt_L)
      exact phiE_ne_of_inD hk5 hm hq hclean hd_lt_L hinD hmod (hl_phi.trans ht0_phi.symm)
    have hd_even : d % 2 = 0 := by
      by_contra hne
      have hodd_d : d % 2 = 1 := by omega
      have hinD : InD k m q d := Or.inl ⟨hd_lt_2m, hodd_d⟩
      have hmod : ((l : ℤ) - (t0 : ℤ)) % (periodL k m : ℤ) = (d : ℤ) := by
        have : (l : ℤ) - (t0 : ℤ) = (d : ℤ) := by omega
        rw [this]
        exact Int.emod_eq_of_lt (Int.natCast_nonneg d) (Int.ofNat_lt.mpr hd_lt_L)
      exact phiE_ne_of_inD hk5 hm hq hclean hd_lt_L hinD hmod (hl_phi.trans ht0_phi.symm)
    rw [Finset.mem_image]
    exact ⟨d / 2, Finset.mem_range.mpr (by omega), by omega⟩
  have hT_card : T.card = m := by
    rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  have hSγ_eq_T : Sγ = T := Finset.eq_of_subset_of_card_le hSγ_sub (by omega)
  refine ⟨(t0 : ℤ), fun z => ?_⟩
  constructor
  · intro hz
    have hnn := Int.emod_nonneg (z - ((j + 2 * m : ℕ) : ℤ)) (by omega : (periodL k m : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos (z - ((j + 2 * m : ℕ) : ℤ)) (by omega : (0 : ℤ) < periodL k m)
    let r : ℕ := ((z - ((j + 2 * m : ℕ) : ℤ)) % (periodL k m : ℤ)).toNat
    have hrz : (r : ℤ) = (z - ((j + 2 * m : ℕ) : ℤ)) % (periodL k m : ℤ) :=
      Int.toNat_of_nonneg hnn
    have hr_lt : r < periodL k m := by omega
    let w : ℕ := j + 2 * m + r
    have hmod_zw : (z - (w : ℤ)) % (periodL k m : ℤ) = 0 := by
      have hd := Int.emod_add_mul_ediv (z - ((j + 2 * m : ℕ) : ℤ)) (periodL k m : ℤ)
      have hw : (w : ℤ) = ((j + 2 * m : ℕ) : ℤ) + (r : ℤ) := Nat.cast_add (j + 2 * m) r
      have hdiff : z - (w : ℤ) =
          ((z - ((j + 2 * m : ℕ) : ℤ)) / (periodL k m : ℤ)) * (periodL k m : ℤ) := by
        linarith only [hd, hrz, hw]
      rw [hdiff]; exact Int.mul_emod_left _ _
    have hw_phi : phiE k m q c (w : ℤ) = γ := by
      rw [← phiE_eq_of_emod_eq c hmod_zw]; exact hz
    have hw_mem : w ∈ Sγ := by
      rw [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by dsimp [w]; omega, by dsimp [w]; omega⟩, hw_phi⟩
    rw [hSγ_eq_T, Finset.mem_image] at hw_mem
    obtain ⟨a, ha, hwa⟩ := hw_mem
    rw [Finset.mem_range] at ha
    refine ⟨a, ha, ?_⟩
    have hwa_z : (w : ℤ) = (t0 : ℤ) + 2 * (a : ℤ) := by exact_mod_cast hwa.symm
    rwa [← hwa_z]
  · rintro ⟨a, ha, hmod⟩
    have hmem : t0 + 2 * a ∈ Sγ := by
      rw [hSγ_eq_T, Finset.mem_image]
      exact ⟨a, Finset.mem_range.mpr ha, rfl⟩
    have hphi := (Finset.mem_filter.mp hmem).2
    have hcast : ((t0 + 2 * a : ℕ) : ℤ) = (t0 : ℤ) + 2 * (a : ℤ) := by push_cast; ring
    rw [phiE_eq_of_emod_eq c hmod, ← hcast]
    exact hphi

/-- Claim 4.6 for odd `k ≥ 7`. -/
lemma local_structure_odd_ge7 {k m q : ℕ} (hk : 7 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q)
    (hodd : k % 2 = 1)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q (by omega) (by omega)) c (t : ZMod (orderN k m q))) :
    ∃ tEven tOdd : ℤ, tEven % 2 = 0 ∧ tOdd % 2 = 1 ∧
      ∀ z : ℤ, (phiE k m q c z ≠ phiE k m q c (z - 2)) ↔
        ((z - tEven) % (2 * (m : ℤ)) = 0 ∨ (z - tOdd) % (2 * (m : ℤ)) = 0) := by
  have hk5 : 5 ≤ k := by omega
  have hL : periodL k m = (k - 1) * m := periodL_odd hodd
  -- Gap lemma: two distinct same-parity transition points are at distance `≥ 2 * m`.
  have hgap : ∀ x y : ℤ, x < y → (y - x) % 2 = 0 →
      phiE k m q c x ≠ phiE k m q c (x - 2) →
      phiE k m q c y ≠ phiE k m q c (y - 2) →
      2 * (m : ℤ) ≤ y - x := by
    intro x y hxy hpar hx hy
    by_contra hlt
    push Not at hlt
    obtain ⟨t, ht⟩ := odd_ge7_color_class_block hk hm hq hodd hclean (phiE k m q c x)
    obtain ⟨a, ha, hax⟩ := (ht x).mp rfl
    have ha0 : a = 0 := by
      by_contra hne
      have hpred : (x - 2 - (t + 2 * ((a - 1 : ℕ) : ℤ))) % (periodL k m : ℤ) = 0 := by
        have : x - 2 - (t + 2 * ((a - 1 : ℕ) : ℤ)) = x - (t + 2 * (a : ℤ)) := by omega
        rwa [this]
      exact hx ((ht (x - 2)).mpr ⟨a - 1, by omega, hpred⟩).symm
    subst ha0
    simp only [Nat.cast_zero, mul_zero, add_zero] at hax
    let b : ℕ := ((y - x) / 2).toNat
    have hb_ge1 : 1 ≤ b := by dsimp [b]; omega
    have hb_lt : b < m := by dsimp [b]; omega
    have h2b : 2 * (b : ℤ) = y - x := by dsimp [b]; omega
    have hy1 : phiE k m q c y = phiE k m q c x := by
      apply (ht y).mpr
      refine ⟨b, hb_lt, ?_⟩
      have : y - (t + 2 * (b : ℤ)) = x - t := by linarith only [h2b]
      rwa [this]
    have hy2 : phiE k m q c (y - 2) = phiE k m q c x := by
      apply (ht (y - 2)).mpr
      refine ⟨b - 1, by omega, ?_⟩
      have : y - 2 - (t + 2 * ((b - 1 : ℕ) : ℤ)) = x - t := by omega
      rwa [this]
    exact hy (hy1.trans hy2.symm)
  -- Helper: given any `p : ℤ`, there exists a transition point `t = p + 2 * u` with `1 ≤ u ≤ m`.
  have hex_step : ∀ p : ℤ, ∃ u : ℕ, 1 ≤ u ∧ u ≤ m ∧
      phiE k m q c (p + 2 * (u : ℤ)) ≠ phiE k m q c (p + 2 * (u : ℤ) - 2) := by
    intro p
    by_contra hall
    push Not at hall
    have hconst : ∀ u : ℕ, u ≤ m → phiE k m q c (p + 2 * (u : ℤ)) = phiE k m q c p := by
      intro u hu
      induction u with
      | zero => simp
      | succ u ih =>
        have hstep := hall (u + 1) (by omega) hu
        have hsub : p + 2 * ((u + 1 : ℕ) : ℤ) - 2 = p + 2 * (u : ℤ) := by push_cast; ring
        rw [hsub] at hstep
        exact hstep.trans (ih (by omega))
    have hm_eq := hconst m (le_refl m)
    exact phiE_ne_add_two_m hk5 hm hq hclean p hm_eq
  -- Stepping forward by `2 * m` preserves being a transition point.
  have hstep_fwd : ∀ t : ℤ,
      phiE k m q c t ≠ phiE k m q c (t - 2) →
      phiE k m q c (t + 2 * (m : ℤ)) ≠ phiE k m q c (t + 2 * (m : ℤ) - 2) := by
    intro t ht
    obtain ⟨u, hu1, hu2, htu⟩ := hex_step t
    have hge := hgap t (t + 2 * (u : ℤ)) (by omega) (by omega) ht htu
    have hum : u = m := by omega
    rwa [hum] at htu
  -- By `L`-periodicity (`L = ((k - 1) / 2) * (2 * m)`), `t + 2 * m * n` is always a transition.
  have hstep_all : ∀ t : ℤ,
      phiE k m q c t ≠ phiE k m q c (t - 2) →
      ∀ n : ℤ, phiE k m q c (t + 2 * (m : ℤ) * n) ≠ phiE k m q c (t + 2 * (m : ℤ) * n - 2) := by
    intro t ht
    have hnat : ∀ d : ℕ,
        phiE k m q c (t + 2 * (m : ℤ) * (d : ℤ)) ≠
          phiE k m q c (t + 2 * (m : ℤ) * (d : ℤ) - 2) := by
      intro d
      induction d with
      | zero => simpa using ht
      | succ d ih =>
        have h1 := hstep_fwd _ ih
        have h2 : t + 2 * (m : ℤ) * ((d + 1 : ℕ) : ℤ) =
            t + 2 * (m : ℤ) * (d : ℤ) + 2 * (m : ℤ) := by
          push_cast; ring
        rw [h2]; exact h1
    intro n
    let s := (k - 1) / 2
    have hs_pos : 0 < s := by dsimp [s]; omega
    have hL_eq : (periodL k m : ℤ) = 2 * (m : ℤ) * (s : ℤ) := by
      rw [hL]
      have : k - 1 = 2 * s := by dsimp [s]; omega
      rw [this]; push_cast; ring
    have hnn := Int.emod_nonneg n (by omega : (s : ℤ) ≠ 0)
    let d : ℕ := (n % (s : ℤ)).toNat
    have hdz : (d : ℤ) = n % (s : ℤ) := Int.toNat_of_nonneg hnn
    have hmod : ((t + 2 * (m : ℤ) * n) - (t + 2 * (m : ℤ) * (d : ℤ))) % (periodL k m : ℤ) = 0 := by
      have hd := Int.emod_add_mul_ediv n (s : ℤ)
      have hdiff : (t + 2 * (m : ℤ) * n) - (t + 2 * (m : ℤ) * (d : ℤ)) =
          (n / (s : ℤ)) * (periodL k m : ℤ) := by
        rw [hL_eq]; nlinarith only [hd, hdz]
      rw [hdiff]; exact Int.mul_emod_left _ _
    have hmod2 : ((t + 2 * (m : ℤ) * n - 2) - (t + 2 * (m : ℤ) * (d : ℤ) - 2)) %
        (periodL k m : ℤ) = 0 := by
      have : (t + 2 * (m : ℤ) * n - 2) - (t + 2 * (m : ℤ) * (d : ℤ) - 2) =
          (t + 2 * (m : ℤ) * n) - (t + 2 * (m : ℤ) * (d : ℤ)) := by ring
      rwa [this]
    rw [phiE_eq_of_emod_eq c hmod, phiE_eq_of_emod_eq c hmod2]
    exact hnat d
  obtain ⟨u0, _, _, ht0⟩ := hex_step 0
  obtain ⟨u1, _, _, ht1⟩ := hex_step 1
  let tEven : ℤ := 0 + 2 * (u0 : ℤ)
  let tOdd : ℤ := 1 + 2 * (u1 : ℤ)
  refine ⟨tEven, tOdd, by dsimp [tEven]; omega, by dsimp [tOdd]; omega, fun z => ?_⟩
  constructor
  · intro hz
    by_cases hpar : z % 2 = 0
    · left
      by_contra hne
      have hnn := Int.emod_nonneg (z - tEven) (by omega : 2 * (m : ℤ) ≠ 0)
      have hlt := Int.emod_lt_of_pos (z - tEven) (by omega : (0 : ℤ) < 2 * (m : ℤ))
      let qz := (z - tEven) / (2 * (m : ℤ))
      let rz := (z - tEven) % (2 * (m : ℤ))
      have hd := Int.emod_add_mul_ediv (z - tEven) (2 * (m : ℤ))
      let x := tEven + 2 * (m : ℤ) * qz
      have hzx : z - x = rz := by dsimp [x, qz, rz]; linarith only [hd]
      have hx_tr := hstep_all tEven ht0 qz
      have hpar_zx : (z - x) % 2 = 0 := by
        have h2q : (2 * (m : ℤ) * qz) % 2 = 0 := by rw [mul_assoc]; exact Int.mul_emod_right 2 _
        have : z - x = (z - tEven) - 2 * (m : ℤ) * qz := by dsimp [x]; ring
        rw [this, Int.sub_emod, h2q, sub_zero, Int.emod_emod]
        dsimp [tEven]; omega
      have hge := hgap x z (by omega) hpar_zx hx_tr hz
      omega
    · right
      by_contra hne
      have hnn := Int.emod_nonneg (z - tOdd) (by omega : 2 * (m : ℤ) ≠ 0)
      have hlt := Int.emod_lt_of_pos (z - tOdd) (by omega : (0 : ℤ) < 2 * (m : ℤ))
      let qz := (z - tOdd) / (2 * (m : ℤ))
      let rz := (z - tOdd) % (2 * (m : ℤ))
      have hd := Int.emod_add_mul_ediv (z - tOdd) (2 * (m : ℤ))
      let x := tOdd + 2 * (m : ℤ) * qz
      have hzx : z - x = rz := by dsimp [x, qz, rz]; linarith only [hd]
      have hx_tr := hstep_all tOdd ht1 qz
      have hpar_zx : (z - x) % 2 = 0 := by
        have h2q : (2 * (m : ℤ) * qz) % 2 = 0 := by rw [mul_assoc]; exact Int.mul_emod_right 2 _
        have : z - x = (z - tOdd) - 2 * (m : ℤ) * qz := by dsimp [x]; ring
        rw [this, Int.sub_emod, h2q, sub_zero, Int.emod_emod]
        dsimp [tOdd]; omega
      have hge := hgap x z (by omega) hpar_zx hx_tr hz
      omega
  · rintro (h0 | h1)
    · have hd := Int.emod_add_mul_ediv (z - tEven) (2 * (m : ℤ))
      have hz_eq : z = tEven + 2 * (m : ℤ) * ((z - tEven) / (2 * (m : ℤ))) := by
        linarith only [hd, h0]
      rw [hz_eq]
      exact hstep_all tEven ht0 _
    · have hd := Int.emod_add_mul_ediv (z - tOdd) (2 * (m : ℤ))
      have hz_eq : z = tOdd + 2 * (m : ℤ) * ((z - tOdd) / (2 * (m : ℤ))) := by
        linarith only [hd, h1]
      rw [hz_eq]
      exact hstep_all tOdd ht1 _

/-- Subclaim B.2 (Part 1) for ALL even `k ≥ 6`: in `Q_z = {z + 2*m*a + b}`, two distinct
same-color elements with `a1 ≤ a2` satisfy `a2 - a1 ∈ {s, s + 1}` where `s = (k - 2) / 2`. -/
lemma subclaim_B2_pair {k m q : ℕ} (hk : 6 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q) (heven : k % 2 = 0)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q (by omega) (by omega)) c (t : ZMod (orderN k m q)))
    (z : ℤ) {a1 a2 : Fin (k - 1)} {b1 b2 : Fin 2}
    (hne : (a1, b1) ≠ (a2, b2)) (hle : a1.val ≤ a2.val)
    (hcol : phiE k m q c (z + 2 * (m : ℤ) * (a1.val : ℤ) + (b1.val : ℤ)) =
      phiE k m q c (z + 2 * (m : ℤ) * (a2.val : ℤ) + (b2.val : ℤ))) :
    a2.val - a1.val = (k - 2) / 2 ∨ a2.val - a1.val = (k - 2) / 2 + 1 := by
  have hk5 : 5 ≤ k := by omega
  have hL : periodL k m = 2 * (k - 1) * m := periodL_even heven
  let s := (k - 2) / 2
  have hs2 : 2 ≤ s := by dsimp [s]; omega
  have hk_eq : k - 1 = 2 * s + 1 := by dsimp [s]; omega
  by_contra hnot
  push Not at hnot
  have hda : a2.val - a1.val = 0 ∨
      (1 ≤ a2.val - a1.val ∧ a2.val - a1.val ≤ s - 1) ∨
      (s + 2 ≤ a2.val - a1.val ∧ a2.val - a1.val ≤ 2 * s) := by omega
  rcases hda with hda0 | ⟨hda1, hda2⟩ | ⟨hda1, hda2⟩
  · have haeq : a1 = a2 := Fin.ext (by omega)
    subst haeq
    have hbne : b1.val ≠ b2.val := fun h => hne (Prod.ext rfl (Fin.ext h))
    have h1lt : 1 < periodL k m := by
      rw [hL]; have : 10 * m ≤ 2 * (k - 1) * m := Nat.mul_le_mul_right m (by omega); omega
    have hinD1 : InD k m q 1 := Or.inl ⟨by omega, by omega⟩
    rcases Nat.lt_or_gt_of_ne hbne with hlt | hgt
    · have hmod : ((z + 2 * (m : ℤ) * (a1.val : ℤ) + (b2.val : ℤ)) -
          (z + 2 * (m : ℤ) * (a1.val : ℤ) + (b1.val : ℤ))) % (periodL k m : ℤ) = (1 : ℤ) := by
        have : (z + 2 * (m : ℤ) * (a1.val : ℤ) + (b2.val : ℤ)) -
            (z + 2 * (m : ℤ) * (a1.val : ℤ) + (b1.val : ℤ)) = (1 : ℤ) := by omega
        rw [this]
        exact Int.emod_eq_of_lt (by omega) (Int.ofNat_lt.mpr h1lt)
      exact phiE_ne_of_inD hk5 hm hq hclean h1lt hinD1 hmod hcol.symm
    · have hmod : ((z + 2 * (m : ℤ) * (a1.val : ℤ) + (b1.val : ℤ)) -
          (z + 2 * (m : ℤ) * (a1.val : ℤ) + (b2.val : ℤ))) % (periodL k m : ℤ) = (1 : ℤ) := by
        have : (z + 2 * (m : ℤ) * (a1.val : ℤ) + (b1.val : ℤ)) -
            (z + 2 * (m : ℤ) * (a1.val : ℤ) + (b2.val : ℤ)) = (1 : ℤ) := by omega
        rw [this]
        exact Int.emod_eq_of_lt (by omega) (Int.ofNat_lt.mpr h1lt)
      exact phiE_ne_of_inD hk5 hm hq hclean h1lt hinD1 hmod hcol
  · set da := a2.val - a1.val
    let d : ℕ := 2 * m * da + b2.val - b1.val
    have h2m_le : 2 * m ≤ 2 * m * da := by nlinarith only [hda1]
    have hd_z : (z + 2 * (m : ℤ) * (a2.val : ℤ) + (b2.val : ℤ)) -
        (z + 2 * (m : ℤ) * (a1.val : ℤ) + (b1.val : ℤ)) = (d : ℤ) := by
      have ha_eq : (a2.val : ℤ) - (a1.val : ℤ) = (da : ℤ) := by omega
      have hge : b1.val ≤ 2 * m * da + b2.val := by omega
      have hdn : (d : ℤ) = ((2 * m * da : ℕ) : ℤ) + (b2.val : ℤ) - (b1.val : ℤ) := by
        rw [show d = 2 * m * da + b2.val - b1.val from rfl, Nat.cast_sub hge, Nat.cast_add]
      push_cast at hdn
      nlinarith only [ha_eq, hdn]
    have hd_hi : d ≤ (k - 4) * m + 1 := by
      have h2s : 2 * (s - 1) = k - 4 := by dsimp [s]; omega
      have : 2 * m * da ≤ (k - 4) * m := by nlinarith only [hda2, h2s]
      dsimp [d]; omega
    have hd_lt : d < periodL k m := by
      rw [hL]
      have : (k - 4) * m + 4 * m ≤ 2 * (k - 1) * m := by
        have : (k - 4) + 4 ≤ 2 * (k - 1) := by omega
        nlinarith only [this]
      omega
    have hinD : InD k m q d := by
      by_cases h1 : da = 1 ∧ b1.val = 1 ∧ b2.val = 0
      · rcases h1 with ⟨hda_1, hb1, hb2⟩
        have hd_val : d = 2 * m - 1 := by dsimp [d]; rw [hda_1, hb1, hb2]; omega
        left; rw [hd_val]; exact ⟨by omega, by omega⟩
      · right; left
        refine ⟨0, by omega, ?_⟩
        simp only [show k % 2 ≠ 1 by omega, ↓reduceIte, zero_mul, add_zero]
        have hlo : 2 * m ≤ d := by
          by_cases hda_eq1 : da = 1
          · dsimp [d]; rw [hda_eq1, mul_one]; omega
          · have hda_ge2 : 2 ≤ da := by omega
            have : 4 * m ≤ 2 * m * da := by nlinarith only [hda_ge2]
            dsimp [d]; omega
        exact ⟨hlo, by omega⟩
    have hmod : ((z + 2 * (m : ℤ) * (a2.val : ℤ) + (b2.val : ℤ)) -
        (z + 2 * (m : ℤ) * (a1.val : ℤ) + (b1.val : ℤ))) % (periodL k m : ℤ) = (d : ℤ) := by
      rw [hd_z]; exact Int.emod_eq_of_lt (Int.natCast_nonneg d) (Int.ofNat_lt.mpr hd_lt)
    exact phiE_ne_of_inD hk5 hm hq hclean hd_lt hinD hmod hcol.symm
  · set da := a2.val - a1.val
    let d : ℕ := 2 * m * da + b2.val - b1.val
    have h2m_le : 2 * m ≤ 2 * m * da := by nlinarith only [hda1]
    have hd_z : (z + 2 * (m : ℤ) * (a2.val : ℤ) + (b2.val : ℤ)) -
        (z + 2 * (m : ℤ) * (a1.val : ℤ) + (b1.val : ℤ)) = (d : ℤ) := by
      have ha_eq : (a2.val : ℤ) - (a1.val : ℤ) = (da : ℤ) := by omega
      have hge : b1.val ≤ 2 * m * da + b2.val := by omega
      have hdn : (d : ℤ) = ((2 * m * da : ℕ) : ℤ) + (b2.val : ℤ) - (b1.val : ℤ) := by
        rw [show d = 2 * m * da + b2.val - b1.val from rfl, Nat.cast_sub hge, Nat.cast_add]
      push_cast at hdn
      nlinarith only [ha_eq, hdn]
    have hd_lo : (k + 2) * m - 1 ≤ d := by
      have h2s : 2 * (s + 2) = k + 2 := by dsimp [s]; omega
      have : (k + 2) * m ≤ 2 * m * da := by nlinarith only [hda1, h2s]
      dsimp [d]; omega
    have hd_hi : d ≤ (2 * k - 4) * m + 1 := by
      have h2s : 2 * (2 * s) = 2 * k - 4 := by dsimp [s]; omega
      have : 2 * m * da ≤ (2 * k - 4) * m := by nlinarith only [hda2, h2s]
      dsimp [d]; omega
    have hd_lt : d < periodL k m := by
      rw [hL]
      have : (2 * k - 4) * m + 2 * m = 2 * (k - 1) * m := by
        have : 2 * k - 4 + 2 = 2 * (k - 1) := by omega
        nlinarith only [this]
      omega
    have hinD : InD k m q d := by
      right; right
      refine ⟨heven, 0, by omega, ?_, ?_⟩
      · simpa only [zero_mul, add_zero] using hd_lo
      · simpa only [zero_mul, add_zero] using hd_hi
    have hmod : ((z + 2 * (m : ℤ) * (a2.val : ℤ) + (b2.val : ℤ)) -
        (z + 2 * (m : ℤ) * (a1.val : ℤ) + (b1.val : ℤ))) % (periodL k m : ℤ) = (d : ℤ) := by
      rw [hd_z]; exact Int.emod_eq_of_lt (Int.natCast_nonneg d) (Int.ofNat_lt.mpr hd_lt)
    exact phiE_ne_of_inD hk5 hm hq hclean hd_lt hinD hmod hcol.symm

/-- Subclaim B.2 (Part 2) for ALL even `k ≥ 6`: every color appears exactly twice in `Q_z`. -/
lemma subclaim_B2_count {k m q : ℕ} (hk : 6 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q) (heven : k % 2 = 0)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q (by omega) (by omega)) c (t : ZMod (orderN k m q)))
    (z : ℤ) (γ : Fin (k - 1)) :
    ((Finset.univ : Finset (Fin (k - 1) × Fin 2)).filter
      (fun p => phiE k m q c (z + 2 * (m : ℤ) * (p.1.val : ℤ) + (p.2.val : ℤ)) = γ)).card =
      2 := by
  let s := (k - 2) / 2
  have hs2 : 2 ≤ s := by dsimp [s]; omega
  have hk_eq : k - 1 = 2 * s + 1 := by dsimp [s]; omega
  let f : Fin (2 * s + 1) × Fin 2 → Fin (2 * s + 1) := fun p =>
    Fin.cast hk_eq (phiE k m q c (z + 2 * (m : ℤ) * (p.1.val : ℤ) + (p.2.val : ℤ)))
  have hpair : ∀ p1 p2 : Fin (2 * s + 1) × Fin 2, p1 ≠ p2 → p1.1.val ≤ p2.1.val →
      f p1 = f p2 → p2.1.val - p1.1.val = s ∨ p2.1.val - p1.1.val = s + 1 := by
    intro ⟨a1, b1⟩ ⟨a2, b2⟩ hne hle hcol
    dsimp at hle ⊢
    have hcol' : phiE k m q c (z + 2 * (m : ℤ) * (a1.val : ℤ) + (b1.val : ℤ)) =
        phiE k m q c (z + 2 * (m : ℤ) * (a2.val : ℤ) + (b2.val : ℤ)) := by
      simpa [f] using congrArg (Fin.cast hk_eq.symm) hcol
    have hne' : (Fin.cast hk_eq.symm a1, b1) ≠ (Fin.cast hk_eq.symm a2, b2) := by
      intro h; apply hne
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Prod.ext (Fin.ext (by simpa using congrArg Fin.val h1)) h2
    exact subclaim_B2_pair hk hm hq heven hclean z hne' (by simpa using hle) (by simpa using hcol')
  have h2 := pairedRing_count_eq_two hs2 f hpair (Fin.cast hk_eq γ)
  trans ((Finset.univ : Finset (Fin (2 * s + 1) × Fin 2)).filter
      (fun p => f p = Fin.cast hk_eq γ)).card
  · apply Finset.card_bij (fun p _ => (Fin.cast hk_eq p.1, p.2))
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [f] using congrArg (Fin.cast hk_eq) hp.2
    · intro p1 _ p2 _ h
      have h1 := congrArg (fun q => q.1.val) h
      have h2' := congrArg Prod.snd h
      exact Prod.ext (Fin.ext (by simpa using h1)) h2'
    · intro ⟨a, b⟩ h
      rw [Finset.mem_filter] at h
      refine ⟨(Fin.cast hk_eq.symm a, b), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simpa [f] using congrArg (Fin.cast hk_eq.symm) h.2
      · ext <;> simp
  · exact h2

private lemma int_neg_emod_zero {a b : ℤ} (h : a % b = 0) : (-a) % b = 0 :=
  Int.dvd_iff_emod_eq_zero.mp (dvd_neg.mpr (Int.dvd_iff_emod_eq_zero.mpr h))

/-- Subclaim B.3 for ALL even `k ≥ 6`: `phiE i ∈ {phiE (i - 2), phiE (i + 2 * m - 2)}`. -/
lemma subclaim_B3 {k m q : ℕ} (hk : 6 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q) (heven : k % 2 = 0)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q (by omega) (by omega)) c (t : ZMod (orderN k m q)))
    (i : ℤ) :
    phiE k m q c i = phiE k m q c (i - 2) ∨
      phiE k m q c i = phiE k m q c (i + 2 * (m : ℤ) - 2) := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hne1, hne2⟩
  have hk5 : 5 ≤ k := by omega
  have hL : periodL k m = 2 * (k - 1) * m := periodL_even heven
  let s := (k - 2) / 2
  have hs2 : 2 ≤ s := by dsimp [s]; omega
  have hk_eq : k - 1 = 2 * s + 1 := by dsimp [s]; omega
  set γ := phiE k m q c i
  -- Step 1: Compare `Q_{i - 2}` and `Q_{i - 1}` to find `a0` in `R_{i - 2}` of color `γ`.
  let cntR : ℤ → ℕ := fun u =>
    ((Finset.univ : Finset (Fin (k - 1))).filter
      (fun a => phiE k m q c (u + 2 * (m : ℤ) * (a.val : ℤ)) = γ)).card
  have hsplit : ∀ u : ℤ, cntR u + cntR (u + 1) = 2 := by
    intro u
    have hq2 := subclaim_B2_count hk hm hq heven hclean u γ
    rw [← hq2, Finset.card_filter, Fintype.sum_prod_type]
    have hsum2 : ∀ a : Fin (k - 1),
        ∑ b : Fin 2,
          (if phiE k m q c (u + 2 * (m : ℤ) * (a.val : ℤ) + (b.val : ℤ)) = γ then 1 else 0) =
        (if phiE k m q c (u + 2 * (m : ℤ) * (a.val : ℤ)) = γ then 1 else 0) +
        (if phiE k m q c ((u + 1) + 2 * (m : ℤ) * (a.val : ℤ)) = γ then 1 else 0) := by
      intro a
      rw [Fin.sum_univ_two]
      have h0 : u + 2 * (m : ℤ) * (a.val : ℤ) + ((0 : Fin 2).val : ℤ) =
          u + 2 * (m : ℤ) * (a.val : ℤ) := by simp
      have h1 : u + 2 * (m : ℤ) * (a.val : ℤ) + ((1 : Fin 2).val : ℤ) =
          (u + 1) + 2 * (m : ℤ) * (a.val : ℤ) := by simp; ring
      rw [h0, h1]
    simp_rw [hsum2, Finset.sum_add_distrib, ← Finset.card_filter]
    rfl
  have hR_i : 1 ≤ cntR i := by
    apply Finset.card_pos.mpr
    refine ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simp [γ]
  have hR_im2 : 1 ≤ cntR (i - 2) := by
    have h1 := hsplit (i - 2)
    have h2 := hsplit (i - 1)
    have hrew1 : (i - 2) + 1 = i - 1 := by ring
    have hrew2 : (i - 1) + 1 = i := by ring
    rw [hrew1] at h1; rw [hrew2] at h2
    omega
  obtain ⟨a0, ha0⟩ := Finset.card_pos.mp hR_im2
  rw [Finset.mem_filter] at ha0
  let x : ℤ := (i - 2) + 2 * (m : ℤ) * (a0.val : ℤ)
  have hx_phi : phiE k m q c x = γ := ha0.2
  -- Step 2: Show `b0 := (k - 1 - a0) % (k - 1) ∈ {s, s + 1}`.
  let b0 : ℕ := if a0.val = 0 then 0 else k - 1 - a0.val
  have hb0_lt : b0 < k - 1 := by dsimp [b0]; split_ifs <;> omega
  have hmod_ix : (i - x) % (periodL k m : ℤ) =
      (2 + 2 * (m : ℤ) * (b0 : ℤ)) % (periodL k m : ℤ) := by
    dsimp [x, b0]
    split_ifs with ha0_0
    · rw [ha0_0]; simp
    · have hdiff : (i - (i - 2 + 2 * (m : ℤ) * (a0.val : ℤ))) -
          (2 + 2 * (m : ℤ) * ((k - 1 - a0.val : ℕ) : ℤ)) = -(periodL k m : ℤ) := by
        rw [hL]
        have : ((k - 1 - a0.val : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) - (a0.val : ℤ) := by omega
        rw [this]; push_cast; ring
      have : i - (i - 2 + 2 * (m : ℤ) * (a0.val : ℤ)) =
          (2 + 2 * (m : ℤ) * ((k - 1 - a0.val : ℕ) : ℤ)) + (-1) * (periodL k m : ℤ) := by
        linarith only [hdiff]
      rw [this, Int.add_mul_emod_self_right]
  have hb0_mid : b0 = s ∨ b0 = s + 1 := by
    by_contra hnot_b
    push Not at hnot_b
    by_cases hb0_0 : b0 = 0
    · have ha0_0 : a0.val = 0 := by dsimp [b0] at hb0_0; split_ifs at hb0_0 <;> omega
      have hx_eq : x = i - 2 := by dsimp [x]; rw [ha0_0]; simp
      exact hne1 (hx_eq ▸ hx_phi.symm)
    · by_cases hb0_last : b0 = 2 * s
      · have ha0_1 : a0.val = 1 := by dsimp [b0] at hb0_last; split_ifs at hb0_last <;> omega
        have hx_eq : x = i + 2 * (m : ℤ) - 2 := by dsimp [x]; rw [ha0_1]; push_cast; ring
        exact hne2 (hx_eq ▸ hx_phi.symm)
      · let d : ℕ := 2 + 2 * m * b0
        have hd_lt : d < periodL k m := by
          rw [hL]
          have : b0 + 1 ≤ k - 1 := by omega
          have : 2 * m * (b0 + 1) ≤ 2 * m * (k - 1) := Nat.mul_le_mul_left _ this
          dsimp [d]; linarith only [this, hm]
        have hmod_d : (i - x) % (periodL k m : ℤ) = (d : ℤ) := by
          rw [hmod_ix]
          have : 2 + 2 * (m : ℤ) * (b0 : ℤ) = (d : ℤ) := by dsimp [d]
          rw [this]
          exact Int.emod_eq_of_lt (Int.natCast_nonneg d) (Int.ofNat_lt.mpr hd_lt)
        have hinD : InD k m q d := by
          rcases (by omega : (1 ≤ b0 ∧ b0 ≤ s - 1) ∨ (s + 2 ≤ b0 ∧ b0 ≤ 2 * s - 1)) with
            ⟨h1, h2⟩ | ⟨h1, h2⟩
          · right; left
            refine ⟨0, by omega, ?_⟩
            simp only [show k % 2 ≠ 1 by omega, ↓reduceIte, zero_mul, add_zero]
            have hlo : 2 * m ≤ d := by
              have : 2 * m ≤ 2 * m * b0 := by nlinarith only [h1]
              dsimp [d]; omega
            have hhi : d ≤ (k - 4) * m + 2 := by
              have h2s : 2 * (s - 1) = k - 4 := by dsimp [s]; omega
              have : 2 * m * b0 ≤ (k - 4) * m := by nlinarith only [h2, h2s]
              dsimp [d]; omega
            exact ⟨hlo, hhi⟩
          · right; right
            refine ⟨heven, 0, by omega, ?_, ?_⟩
            · simp only [zero_mul, add_zero]
              have h2s : 2 * (s + 2) = k + 2 := by dsimp [s]; omega
              have : (k + 2) * m ≤ 2 * m * b0 := by nlinarith only [h1, h2s]
              dsimp [d]; omega
            · simp only [zero_mul, add_zero]
              have h2s : 2 * (2 * s - 1) = 2 * k - 6 := by dsimp [s]; omega
              have : 2 * m * b0 ≤ (2 * k - 6) * m := by nlinarith only [h2, h2s]
              have : (2 * k - 6) * m + 2 * m = (2 * k - 4) * m := by
                have : 2 * k - 6 + 2 = 2 * k - 4 := by omega
                nlinarith only [this]
              dsimp [d]; omega
        exact phiE_ne_of_inD hk5 hm hq hclean hd_lt hinD hmod_d hx_phi.symm
  -- Step 3: Find the other element `y = x + 2 * m * a1 + b1` of color `γ` in `Q_x`.
  have hQ_x := subclaim_B2_count hk hm hq heven hclean x γ
  have h1lt : 1 < ((Finset.univ : Finset (Fin (k - 1) × Fin 2)).filter
      (fun p => phiE k m q c (x + 2 * (m : ℤ) * (p.1.val : ℤ) + (p.2.val : ℤ)) = γ)).card := by
    omega
  obtain ⟨p1, hp1, p2, hp2, hpne⟩ := Finset.one_lt_card.mp h1lt
  rw [Finset.mem_filter] at hp1 hp2
  let p0 : Fin (k - 1) × Fin 2 := (⟨0, by omega⟩, ⟨0, by omega⟩)
  have hex_other : ∃ p : Fin (k - 1) × Fin 2, p ≠ p0 ∧
      phiE k m q c (x + 2 * (m : ℤ) * (p.1.val : ℤ) + (p.2.val : ℤ)) = γ := by
    by_cases h : p1 = p0
    · exact ⟨p2, fun h2 => hpne (h.trans h2.symm), hp2.2⟩
    · exact ⟨p1, h, hp1.2⟩
  obtain ⟨⟨a1, b1⟩, hp_ne0, hy_phi⟩ := hex_other
  have ha1_mid : a1.val = s ∨ a1.val = s + 1 := by
    have hpair := subclaim_B2_pair hk hm hq heven hclean x
      (a1 := ⟨0, by omega⟩) (b1 := ⟨0, by omega⟩)
      (a2 := a1) (b2 := b1) hp_ne0.symm (Nat.zero_le _) (by simpa [hx_phi] using hy_phi.symm)
    simpa [s] using hpair
  let y : ℤ := x + 2 * (m : ℤ) * (a1.val : ℤ) + (b1.val : ℤ)
  -- Step 4: Check all 6 combinations of `(b0 - a1) ∈ {-1, 0, 1}` and `b1 ∈ {0, 1}`!
  have hmod_iy : (i - y) % (periodL k m : ℤ) =
      (2 + 2 * (m : ℤ) * ((b0 : ℤ) - (a1.val : ℤ)) - (b1.val : ℤ)) % (periodL k m : ℤ) := by
    have hsub : i - y = (i - x) - (2 * (m : ℤ) * (a1.val : ℤ) + (b1.val : ℤ)) := by dsimp [y]; ring
    rw [hsub, Int.sub_emod, hmod_ix, ← Int.sub_emod]
    congr 1; ring
  have hdiff_cases : (b0 : ℤ) - (a1.val : ℤ) = 0 ∨
      (b0 : ℤ) - (a1.val : ℤ) = 1 ∨
      (b0 : ℤ) - (a1.val : ℤ) = -1 := by omega
  have hb1_cases : b1.val = 0 ∨ b1.val = 1 := by omega
  have hL_gt : 2 * m + 2 < periodL k m := by
    rw [hL]; have : 10 * m ≤ 2 * (k - 1) * m := Nat.mul_le_mul_right m (by omega); omega
  rcases hdiff_cases with hba0 | hba1 | hbam1
  · rcases hb1_cases with hb1_0 | hb1_1
    · -- `i - y ≡ 2 (mod L)` ⇒ `y ≡ i - 2 (mod L)`
      have hmod2 : (y - (i - 2)) % (periodL k m : ℤ) = 0 := by
        rw [hba0, hb1_0] at hmod_iy
        have hiy2 : (i - y) % (periodL k m : ℤ) = 2 := by
          simpa using hmod_iy.trans (Int.emod_eq_of_lt (by omega) (by omega))
        have : y - (i - 2) = -(i - y - 2) := by ring
        rw [this]
        apply int_neg_emod_zero
        have h2mod : (2 : ℤ) % (periodL k m : ℤ) = 2 :=
          Int.emod_eq_of_lt (by omega) (by omega)
        rw [Int.sub_emod, hiy2, h2mod, sub_self, Int.zero_emod]
      have := phiE_eq_of_emod_eq c hmod2
      exact hne1 (by rw [← this]; exact hy_phi.symm)
    · -- `i - y ≡ 1 (mod L)` ⇒ `1 ∈ D1`
      rw [hba0, hb1_1] at hmod_iy
      have hiy1 : (i - y) % (periodL k m : ℤ) = (1 : ℕ) := by
        simpa using hmod_iy.trans (Int.emod_eq_of_lt (by omega) (by omega))
      exact phiE_ne_of_inD hk5 hm hq hclean (by omega) (Or.inl ⟨by omega, by omega⟩) hiy1
        hy_phi.symm
  · -- `b0 - a1 = 1`: `i - y ≡ 2 * m + 2 - b1 ∈ {2 * m + 1, 2 * m + 2} ⊆ D2`
    let d : ℕ := 2 * m + 2 - b1.val
    have hd_lt : d < periodL k m := by dsimp [d]; omega
    have hinD : InD k m q d := by
      right; left
      refine ⟨0, by omega, ?_⟩
      simp only [show k % 2 ≠ 1 by omega, ↓reduceIte, zero_mul, add_zero]
      have : 2 * m ≤ (k - 4) * m := Nat.mul_le_mul_right m (by omega)
      dsimp [d]; omega
    have hiy : (i - y) % (periodL k m : ℤ) = (d : ℤ) := by
      rw [hba1] at hmod_iy
      have : 2 + 2 * (m : ℤ) * 1 - (b1.val : ℤ) = (d : ℤ) := by dsimp [d]; omega
      rw [this] at hmod_iy
      exact hmod_iy.trans (Int.emod_eq_of_lt (Int.natCast_nonneg d) (Int.ofNat_lt.mpr hd_lt))
    exact phiE_ne_of_inD hk5 hm hq hclean hd_lt hinD hiy hy_phi.symm
  · rcases hb1_cases with hb1_0 | hb1_1
    · -- `b0 - a1 = -1, b1 = 0`: `i - y ≡ 2 - 2 * m (mod L)` ⇒ `y ≡ i + 2 * m - 2 (mod L)`
      have hmod2 : (y - (i + 2 * (m : ℤ) - 2)) % (periodL k m : ℤ) = 0 := by
        rw [hbam1, hb1_0] at hmod_iy
        have : y - (i + 2 * (m : ℤ) - 2) = -((i - y) - (2 - 2 * (m : ℤ))) := by ring
        rw [this]
        apply int_neg_emod_zero
        rw [Int.sub_emod, hmod_iy]
        have hsimp : (2 + 2 * (m : ℤ) * -1 - ((0 : ℕ) : ℤ)) = 2 - 2 * (m : ℤ) := by push_cast; ring
        rw [hsimp, sub_self, Int.zero_emod]
      have := phiE_eq_of_emod_eq c hmod2
      exact hne2 (by rw [← this]; exact hy_phi.symm)
    · -- `b0 - a1 = -1, b1 = 1`: `i - y ≡ 1 - 2 * m (mod L)` ⇒ `y - i ≡ 2 * m - 1 ∈ D1`
      have hyi : (y - i) % (periodL k m : ℤ) = ((2 * m - 1 : ℕ) : ℤ) := by
        rw [hbam1, hb1_1] at hmod_iy
        have h1 : (y - i - ((2 * m - 1 : ℕ) : ℤ)) % (periodL k m : ℤ) = 0 := by
          have : y - i - ((2 * m - 1 : ℕ) : ℤ) = -((i - y) - (1 - 2 * (m : ℤ))) := by omega
          rw [this]
          apply int_neg_emod_zero
          rw [Int.sub_emod, hmod_iy]
          have hsimp : (2 + 2 * (m : ℤ) * -1 - ((1 : ℕ) : ℤ)) = 1 - 2 * (m : ℤ) := by
            push_cast; ring
          rw [hsimp, sub_self, Int.zero_emod]
        have h2 : y - i = ((2 * m - 1 : ℕ) : ℤ) + (y - i - ((2 * m - 1 : ℕ) : ℤ)) := by ring
        rw [h2, Int.add_emod, h1, add_zero, Int.emod_emod]
        exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
      exact phiE_ne_of_inD hk5 hm hq hclean (d := 2 * m - 1) (by omega)
        (Or.inl ⟨by omega, by omega⟩) hyi hy_phi

/-- Subclaim B.4 for ALL even `k ≥ 6`: transition points are `2 * m`-periodic. -/
lemma subclaim_B4 {k m q : ℕ} (hk : 6 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q) (heven : k % 2 = 0)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q (by omega) (by omega)) c (t : ZMod (orderN k m q)))
    {x y : ℤ} (hmod : (x - y) % (2 * (m : ℤ)) = 0) :
    (phiE k m q c x = phiE k m q c (x - 2)) ↔ (phiE k m q c y = phiE k m q c (y - 2)) := by
  have hk5 : 5 ≤ k := by omega
  have hL : periodL k m = 2 * (k - 1) * m := periodL_even heven
  -- One forward step: `phiE z ≠ phiE (z - 2) → phiE (z + 2 * m) ≠ phiE (z + 2 * m - 2)`.
  have hstep : ∀ z : ℤ,
      phiE k m q c z ≠ phiE k m q c (z - 2) →
      phiE k m q c (z + 2 * (m : ℤ)) ≠ phiE k m q c (z + 2 * (m : ℤ) - 2) := by
    intro z hne heq
    have hB3 := subclaim_B3 hk hm hq heven hclean z
    have h1 : phiE k m q c z = phiE k m q c (z + 2 * (m : ℤ) - 2) := hB3.resolve_left hne
    exact phiE_ne_add_two_m hk5 hm hq hclean z (heq.trans h1.symm)
  have hstep_nat : ∀ (d : ℕ) (z : ℤ),
      phiE k m q c z ≠ phiE k m q c (z - 2) →
      phiE k m q c (z + 2 * (m : ℤ) * (d : ℤ)) ≠
        phiE k m q c (z + 2 * (m : ℤ) * (d : ℤ) - 2) := by
    intro d
    induction d with
    | zero => intro z hz; simpa using hz
    | succ d ih =>
      intro z hz
      have h1 := hstep _ (ih z hz)
      have h2 : z + 2 * (m : ℤ) * ((d + 1 : ℕ) : ℤ) = z + 2 * (m : ℤ) * (d : ℤ) + 2 * (m : ℤ) := by
        push_cast; ring
      rw [h2]; exact h1
  -- For any `n : ℤ`, reduce `n` mod `(k - 1)` using `L = 2 * m * (k - 1)`!
  have hstep_int : ∀ (z n : ℤ),
      phiE k m q c z ≠ phiE k m q c (z - 2) →
      phiE k m q c (z + 2 * (m : ℤ) * n) ≠ phiE k m q c (z + 2 * (m : ℤ) * n - 2) := by
    intro z n hz
    have hnn := Int.emod_nonneg n (by omega : ((k - 1 : ℕ) : ℤ) ≠ 0)
    let d : ℕ := (n % ((k - 1 : ℕ) : ℤ)).toNat
    have hdz : (d : ℤ) = n % ((k - 1 : ℕ) : ℤ) := Int.toNat_of_nonneg hnn
    have hL_eq : (periodL k m : ℤ) = 2 * (m : ℤ) * ((k - 1 : ℕ) : ℤ) := by
      rw [hL]; push_cast; ring
    have hmod1 : ((z + 2 * (m : ℤ) * n) - (z + 2 * (m : ℤ) * (d : ℤ))) % (periodL k m : ℤ) = 0 := by
      have hd := Int.emod_add_mul_ediv n ((k - 1 : ℕ) : ℤ)
      have hdiff : (z + 2 * (m : ℤ) * n) - (z + 2 * (m : ℤ) * (d : ℤ)) =
          (n / ((k - 1 : ℕ) : ℤ)) * (periodL k m : ℤ) := by
        rw [hL_eq]; nlinarith only [hd, hdz]
      rw [hdiff]; exact Int.mul_emod_left _ _
    have hmod2 : ((z + 2 * (m : ℤ) * n - 2) - (z + 2 * (m : ℤ) * (d : ℤ) - 2)) %
        (periodL k m : ℤ) = 0 := by
      have : (z + 2 * (m : ℤ) * n - 2) - (z + 2 * (m : ℤ) * (d : ℤ) - 2) =
          (z + 2 * (m : ℤ) * n) - (z + 2 * (m : ℤ) * (d : ℤ)) := by ring
      rwa [this]
    rw [phiE_eq_of_emod_eq c hmod1, phiE_eq_of_emod_eq c hmod2]
    exact hstep_nat d z hz
  have hd := Int.emod_add_mul_ediv (x - y) (2 * (m : ℤ))
  have hxy : x = y + 2 * (m : ℤ) * ((x - y) / (2 * (m : ℤ))) := by linarith only [hd, hmod]
  have hyx : y = x + 2 * (m : ℤ) * (-((x - y) / (2 * (m : ℤ)))) := by linarith only [hd, hmod]
  constructor
  · intro hx; by_contra hy
    exact hstep_int y ((x - y) / (2 * (m : ℤ))) hy (hxy ▸ hx)
  · intro hy; by_contra hx
    exact hstep_int x (-((x - y) / (2 * (m : ℤ)))) hx (hyx ▸ hy)

/-- Subclaim B.5 for ALL even `k ≥ 6`: every ring `R_z = {z + 2 * m * a | a < k - 1}` is
rainbow (every color appears once). -/
lemma subclaim_B5_inj {k m q : ℕ} (hk : 6 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q) (heven : k % 2 = 0)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q (by omega) (by omega)) c (t : ZMod (orderN k m q)))
    (z : ℤ) :
    Function.Injective (fun a : Fin (k - 1) => phiE k m q c (z + 2 * (m : ℤ) * (a.val : ℤ))) := by
  have hk5 : 5 ≤ k := by omega
  have hL : periodL k m = 2 * (k - 1) * m := periodL_even heven
  let s := (k - 2) / 2
  have hk_eq : k - 1 = 2 * s + 1 := by dsimp [s]; omega
  intro a1 a2 hcol
  by_contra hne
  -- Reduce to `(x, y)` with `(y - x) % L = (k - 2) * m` and `phiE x = phiE y`.
  have hex_pair : ∃ x y : ℤ, (y - x) % (periodL k m : ℤ) = (((k - 2) * m : ℕ) : ℤ) ∧
      phiE k m q c x = phiE k m q c y := by
    have hlt_or : a1.val < a2.val ∨ a2.val < a1.val :=
      Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h))
    have hfrom : ∀ u v : Fin (k - 1), u.val < v.val →
        phiE k m q c (z + 2 * (m : ℤ) * (u.val : ℤ)) =
          phiE k m q c (z + 2 * (m : ℤ) * (v.val : ℤ)) →
        ∃ x y : ℤ, (y - x) % (periodL k m : ℤ) = (((k - 2) * m : ℕ) : ℤ) ∧
          phiE k m q c x = phiE k m q c y := by
      intro u v huv hcol_uv
      have hpair := subclaim_B2_pair hk hm hq heven hclean z
        (a1 := u) (b1 := ⟨0, by omega⟩) (a2 := v) (b2 := ⟨0, by omega⟩)
        (fun h => by have := congrArg (fun p => p.1.val) h; dsimp at this; omega)
        (by omega) (by simpa using hcol_uv)
      have hkm_lt : (k - 2) * m < periodL k m := by
        rw [hL]
        have : k - 2 < 2 * (k - 1) := by omega
        exact Nat.mul_lt_mul_of_pos_right this (by omega)
      rcases hpair with hs_eq | hs1_eq
      · refine ⟨z + 2 * (m : ℤ) * (u.val : ℤ), z + 2 * (m : ℤ) * (v.val : ℤ), ?_, hcol_uv⟩
        have hsub : (z + 2 * (m : ℤ) * (v.val : ℤ)) - (z + 2 * (m : ℤ) * (u.val : ℤ)) =
            (((k - 2) * m : ℕ) : ℤ) := by
          have h1 : (v.val : ℤ) - (u.val : ℤ) = (s : ℤ) := by dsimp [s]; omega
          have h2 : 2 * (s : ℤ) = ((k - 2 : ℕ) : ℤ) := by dsimp [s]; omega
          push_cast; nlinarith only [h1, h2]
        rw [hsub]
        exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hkm_lt)
      · refine ⟨z + 2 * (m : ℤ) * (v.val : ℤ), z + 2 * (m : ℤ) * (u.val : ℤ), ?_, hcol_uv.symm⟩
        have hsub : (z + 2 * (m : ℤ) * (u.val : ℤ)) - (z + 2 * (m : ℤ) * (v.val : ℤ)) =
            (((k - 2) * m : ℕ) : ℤ) + (-1) * (periodL k m : ℤ) := by
          rw [hL]
          have h1 : (v.val : ℤ) - (u.val : ℤ) = (s : ℤ) + 1 := by dsimp [s]; omega
          have h2 : 2 * (s : ℤ) = ((k - 2 : ℕ) : ℤ) := by dsimp [s]; omega
          have h3 : ((k - 2 : ℕ) : ℤ) + 2 + ((k - 2 : ℕ) : ℤ) = 2 * ((k - 1 : ℕ) : ℤ) := by omega
          push_cast; nlinarith only [h1, h2, h3]
        rw [hsub, Int.add_mul_emod_self_right]
        exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hkm_lt)
    rcases hlt_or with hlt | hgt
    · exact hfrom a1 a2 hlt hcol
    · exact hfrom a2 a1 hgt hcol.symm
  obtain ⟨x, y, hmod_yx, hxy_col⟩ := hex_pair
  set γ := phiE k m q c x
  -- Induction on `l : ℕ`: `phiE (x + 2 * l) = γ ∧ phiE (y + 2 * l) = γ`.
  have hind : ∀ l : ℕ, phiE k m q c (x + 2 * (l : ℤ)) = γ ∧ phiE k m q c (y + 2 * (l : ℤ)) = γ := by
    intro l
    induction l with
    | zero => simpa [γ] using hxy_col.symm
    | succ l ih =>
      let w : ℤ := y + 2 * (l : ℤ) + 2 - 2 * (m : ℤ)
      -- `(w - (x + 2 * l)) % L = (k - 4) * m + 2 ∈ D2`!
      let d : ℕ := (k - 4) * m + 2
      have hd_lt : d < periodL k m := by
        rw [hL]
        have : (k - 4) * m + 4 * m ≤ 2 * (k - 1) * m := by
          have : (k - 4) + 4 ≤ 2 * (k - 1) := by omega
          nlinarith only [this]
        dsimp [d]; omega
      have hinD : InD k m q d := by
        right; left
        refine ⟨0, by omega, ?_⟩
        simp only [show k % 2 ≠ 1 by omega, ↓reduceIte, zero_mul, add_zero]
        have : 2 * m ≤ (k - 4) * m := Nat.mul_le_mul_right m (by omega)
        dsimp [d]; omega
      have hmod_w : (w - (x + 2 * (l : ℤ))) % (periodL k m : ℤ) = (d : ℤ) := by
        have h1 : w - (x + 2 * (l : ℤ)) = (y - x) + (2 - 2 * (m : ℤ)) := by dsimp [w]; ring
        have hkm_lt : (k - 2) * m < periodL k m := by
          rw [hL]
          have : k - 2 < 2 * (k - 1) := by omega
          exact Nat.mul_lt_mul_of_pos_right this (by omega)
        have hkm_mod : (((k - 2) * m : ℕ) : ℤ) % (periodL k m : ℤ) = (((k - 2) * m : ℕ) : ℤ) :=
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hkm_lt)
        rw [h1, Int.add_emod, hmod_yx, ← hkm_mod, ← Int.add_emod]
        have h2 : (((k - 2) * m : ℕ) : ℤ) + (2 - 2 * (m : ℤ)) = (d : ℤ) := by
          dsimp [d]
          have : (k - 4) + 2 = k - 2 := by omega
          have : ((k - 4) * m : ℕ) + 2 * m = (k - 2) * m := by nlinarith only [this]
          omega
        rw [h2]
        exact Int.emod_eq_of_lt (Int.natCast_nonneg d) (Int.ofNat_lt.mpr hd_lt)
      have hw_ne : phiE k m q c w ≠ phiE k m q c (x + 2 * (l : ℤ)) :=
        phiE_ne_of_inD hk5 hm hq hclean hd_lt hinD hmod_w
      have hw_ne2 : phiE k m q c w ≠ phiE k m q c (w + 2 * (m : ℤ) - 2) := by
        have : w + 2 * (m : ℤ) - 2 = y + 2 * (l : ℤ) := by dsimp [w]; ring
        rw [this, ih.2, ← ih.1]
        exact hw_ne
      have hw_eq : phiE k m q c w = phiE k m q c (w - 2) :=
        (subclaim_B3 hk hm hq heven hclean w).resolve_right hw_ne2
      have hmod_wy : (w - (y + 2 * ((l + 1 : ℕ) : ℤ))) % (2 * (m : ℤ)) = 0 := by
        have : w - (y + 2 * ((l + 1 : ℕ) : ℤ)) = (-1) * (2 * (m : ℤ)) := by
          dsimp [w]; ring
        rw [this]; exact Int.mul_emod_left _ _
      have hmod_wx : (w - (x + 2 * ((l + 1 : ℕ) : ℤ))) % (2 * (m : ℤ)) = 0 := by
        have hdiv : (2 * (m : ℤ)) ∣ (y - x) := by
          have hd_yx := Int.emod_add_mul_ediv (y - x) (periodL k m : ℤ)
          rw [hmod_yx] at hd_yx
          refine ⟨(s : ℤ) + ((k - 1 : ℕ) : ℤ) * ((y - x) / (periodL k m : ℤ)), ?_⟩
          have hL_eq : (periodL k m : ℤ) = 2 * (m : ℤ) * ((k - 1 : ℕ) : ℤ) := by
            rw [hL]; push_cast; ring
          have h2s : 2 * (s : ℤ) = ((k - 2 : ℕ) : ℤ) := by dsimp [s]; omega
          have hkm_z : (((k - 2) * m : ℕ) : ℤ) = ((k - 2 : ℕ) : ℤ) * (m : ℤ) := by push_cast; ring
          have h1 : (periodL k m : ℤ) * ((y - x) / (periodL k m : ℤ)) =
              2 * (m : ℤ) * ((k - 1 : ℕ) : ℤ) * ((y - x) / (periodL k m : ℤ)) := by
            rw [hL_eq]
          nlinarith only [hd_yx, h2s, hkm_z, h1]
        obtain ⟨q_yx, hq_yx⟩ := hdiv
        have : w - (x + 2 * ((l + 1 : ℕ) : ℤ)) = (q_yx - 1) * (2 * (m : ℤ)) := by
          dsimp [w]; linarith only [hq_yx]
        rw [this]; exact Int.mul_emod_left _ _
      have hy_step := (subclaim_B4 hk hm hq heven hclean hmod_wy).mp hw_eq
      have hx_step := (subclaim_B4 hk hm hq heven hclean hmod_wx).mp hw_eq
      have hsub_x : x + 2 * ((l + 1 : ℕ) : ℤ) - 2 = x + 2 * (l : ℤ) := by push_cast; ring
      have hsub_y : y + 2 * ((l + 1 : ℕ) : ℤ) - 2 = y + 2 * (l : ℤ) := by push_cast; ring
      rw [hsub_x] at hx_step; rw [hsub_y] at hy_step
      exact ⟨hx_step.trans ih.1, hy_step.trans ih.2⟩
  have hm_eq := (hind m).1
  exact phiE_ne_add_two_m hk5 hm hq hclean x hm_eq

/-- Discrete intermediate value theorem for a `0/1`-step counter. -/
private lemma discrete_ivt {f : ℕ → ℕ} (hf0 : f 0 = 0) (hstep : ∀ n, f (n + 1) ≤ f n + 1)
    {N a : ℕ} (ha : a ≤ f N) : ∃ u ≤ N, f u = a := by
  induction N with
  | zero => exact ⟨0, le_refl 0, by omega⟩
  | succ N ih =>
    by_cases hle : a ≤ f N
    · obtain ⟨u, hu, hfu⟩ := ih hle
      exact ⟨u, by omega, hfu⟩
    · have := hstep N
      exact ⟨N + 1, le_refl _, by omega⟩

/-- Claim 4.6 for ALL even `k ≥ 6` (unified Appendix B). -/
lemma local_structure_even_ge6 {k m q : ℕ} (hk : 6 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q)
    (heven : k % 2 = 0)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q (by omega) (by omega)) c (t : ZMod (orderN k m q))) :
    ∃ tEven tOdd : ℤ, tEven % 2 = 0 ∧ tOdd % 2 = 1 ∧
      ∀ z : ℤ, (phiE k m q c z ≠ phiE k m q c (z - 2)) ↔
        ((z - tEven) % (2 * (m : ℤ)) = 0 ∨ (z - tOdd) % (2 * (m : ℤ)) = 0) := by
  have hk5 : 5 ≤ k := by omega
  have hL : periodL k m = 2 * (k - 1) * m := periodL_even heven
  -- For each parity `p : ℤ`, prove a unique `v0 < m` has `phiE` changing at `p + 2 * (v0 + 1)`.
  have huniq_par : ∀ p : ℤ, ∃ t : ℤ, t % 2 = p % 2 ∧
      ∀ z : ℤ, z % 2 = p % 2 →
        (phiE k m q c z ≠ phiE k m q c (z - 2) ↔ (z - t) % (2 * (m : ℤ)) = 0) := by
    intro p
    let countT : ℕ → ℕ := fun u =>
      ((Finset.range u).filter (fun v : ℕ =>
        phiE k m q c (p + 2 * ((v + 1 : ℕ) : ℤ)) ≠ phiE k m q c (p + 2 * (v : ℤ)))).card
    have hcount0 : countT 0 = 0 := by simp [countT]
    have hcount_succ : ∀ u : ℕ, countT (u + 1) = countT u +
        (if phiE k m q c (p + 2 * ((u + 1 : ℕ) : ℤ)) ≠ phiE k m q c (p + 2 * (u : ℤ))
          then 1 else 0) := by
      intro u
      dsimp [countT]
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [add_zero]
      · rw [Finset.card_insert_of_notMem (by simp)]
    -- Key shift identity: `phiE (p + 2*u + 2*m*j) = phiE (p + 2*m*(j + countT u))`.
    have hshift : ∀ (u : ℕ) (j : ℤ),
        phiE k m q c (p + 2 * (u : ℤ) + 2 * (m : ℤ) * j) =
          phiE k m q c (p + 2 * (m : ℤ) * (j + (countT u : ℤ))) := by
      intro u
      induction u with
      | zero => intro j; simp [hcount0]
      | succ u ih =>
        intro j
        have hmod_step : ((p + 2 * ((u + 1 : ℕ) : ℤ) + 2 * (m : ℤ) * j) -
            (p + 2 * ((u + 1 : ℕ) : ℤ))) % (2 * (m : ℤ)) = 0 := by
          have : (p + 2 * ((u + 1 : ℕ) : ℤ) + 2 * (m : ℤ) * j) -
              (p + 2 * ((u + 1 : ℕ) : ℤ)) = j * (2 * (m : ℤ)) := by ring
          rw [this]; exact Int.mul_emod_left _ _
        have hsub_u : p + 2 * ((u + 1 : ℕ) : ℤ) - 2 = p + 2 * (u : ℤ) := by push_cast; ring
        have hsub_uj : p + 2 * ((u + 1 : ℕ) : ℤ) + 2 * (m : ℤ) * j - 2 =
            p + 2 * (u : ℤ) + 2 * (m : ℤ) * j := by push_cast; ring
        by_cases hch : phiE k m q c (p + 2 * ((u + 1 : ℕ) : ℤ)) =
            phiE k m q c (p + 2 * (u : ℤ))
        · have hcnt : countT (u + 1) = countT u := by
            rw [hcount_succ, ite_eq_right (not_not.mpr hch), add_zero]
          have hB4 := (subclaim_B4 hk hm hq heven hclean hmod_step).mpr (by rwa [hsub_u])
          rw [hsub_uj] at hB4
          rw [hcnt, hB4, ih j]
        · have hcnt : countT (u + 1) = countT u + 1 := by
            rw [hcount_succ, ite_eq_left hch]
          have hB4 : phiE k m q c (p + 2 * ((u + 1 : ℕ) : ℤ) + 2 * (m : ℤ) * j) ≠
              phiE k m q c (p + 2 * ((u + 1 : ℕ) : ℤ) + 2 * (m : ℤ) * j - 2) := by
            intro heq
            have := (subclaim_B4 hk hm hq heven hclean hmod_step).mp heq
            rw [hsub_u] at this; exact hch this
          have hB3 := (subclaim_B3 hk hm hq heven hclean _).resolve_left hB4
          have hrew : p + 2 * ((u + 1 : ℕ) : ℤ) + 2 * (m : ℤ) * j + 2 * (m : ℤ) - 2 =
              p + 2 * (u : ℤ) + 2 * (m : ℤ) * (j + 1) := by push_cast; ring
          rw [hrew] at hB3
          rw [hB3, ih (j + 1), hcnt]
          congr 1; push_cast; ring
    -- Plug in `u = m, j = 0`: `phiE (p + 2*m) = phiE (p + 2*m*(countT m))`.
    have hm0 : phiE k m q c (p + 2 * (m : ℤ)) =
        phiE k m q c (p + 2 * (m : ℤ) * (countT m : ℤ)) := by
      have := hshift m 0
      simpa [add_comm] using this
    -- Reduce `countT m` mod `k - 1` using `subclaim_B5_inj`: `countT m % (k - 1) = 1`.
    have hcm_mod : countT m % (k - 1) = 1 := by
      let r1 : Fin (k - 1) := ⟨1, by omega⟩
      let r2 : Fin (k - 1) := ⟨countT m % (k - 1), Nat.mod_lt _ (by omega)⟩
      have hmod_r2 : ((p + 2 * (m : ℤ) * (countT m : ℤ)) -
          (p + 2 * (m : ℤ) * (r2.val : ℤ))) % (periodL k m : ℤ) = 0 := by
        have hdiv := Nat.div_add_mod (countT m) (k - 1)
        have hdiff : (p + 2 * (m : ℤ) * (countT m : ℤ)) -
            (p + 2 * (m : ℤ) * (r2.val : ℤ)) =
            ((countT m / (k - 1) : ℕ) : ℤ) * (periodL k m : ℤ) := by
          have hL_z : (periodL k m : ℤ) = 2 * ((k - 1 : ℕ) : ℤ) * (m : ℤ) := by
            rw [hL]; push_cast; ring
          have hdiv_z : ((k - 1 : ℕ) : ℤ) * ((countT m / (k - 1) : ℕ) : ℤ) +
              ((countT m % (k - 1) : ℕ) : ℤ) = (countT m : ℤ) := by exact_mod_cast hdiv
          have hr2 : (r2.val : ℤ) = ((countT m % (k - 1) : ℕ) : ℤ) := rfl
          rw [hL_z, hr2]
          nlinarith only [hdiv_z]
        rw [hdiff]; exact Int.mul_emod_left _ _
      have heq : phiE k m q c (p + 2 * (m : ℤ) * (r1.val : ℤ)) =
          phiE k m q c (p + 2 * (m : ℤ) * (r2.val : ℤ)) := by
        rw [← phiE_eq_of_emod_eq c hmod_r2]
        simpa [r1] using hm0
      have hfin := subclaim_B5_inj hk hm hq heven hclean p heq
      have hval := congrArg Fin.val hfin
      simpa [r1, r2] using hval.symm
    -- Show `countT m = 1`!
    have hcm_eq1 : countT m = 1 := by
      by_contra hne1
      have hge_k : k ≤ countT m := by
        have hdiv : countT m = (k - 1) * (countT m / (k - 1)) + countT m % (k - 1) :=
          (Nat.div_add_mod _ _).symm
        have hdiv_pos : 1 ≤ countT m / (k - 1) :=
          Nat.pos_of_ne_zero fun h0 => by
            rw [h0, mul_zero, zero_add, hcm_mod] at hdiv
            exact hne1 hdiv
        have : k - 1 ≤ (k - 1) * (countT m / (k - 1)) := Nat.le_mul_of_pos_right _ hdiv_pos
        omega
      have hsurj := Finite.surjective_of_injective (subclaim_B5_inj hk hm hq heven hclean p)
      obtain ⟨a0, ha0⟩ := hsurj (phiE k m q c (p + 1))
      dsimp only at ha0
      have ha0_pos : 1 ≤ a0.val := by
        by_contra h0
        have ha0_0 : a0.val = 0 := by omega
        rw [ha0_0] at ha0
        have h1lt : 1 < periodL k m := by
          rw [hL]; have : 10 * m ≤ 2 * (k - 1) * m := Nat.mul_le_mul_right m (by omega); omega
        have hmod1 : ((p + 1) - p) % (periodL k m : ℤ) = (1 : ℕ) := by
          have : (p + 1) - p = 1 := by ring
          rw [this]; exact Int.emod_eq_of_lt (by omega) (by omega)
        exact phiE_ne_of_inD hk5 hm hq hclean h1lt (Or.inl ⟨by omega, by omega⟩) hmod1
          (by simpa using ha0.symm)
      obtain ⟨u, hu_le, hcu⟩ := discrete_ivt hcount0
        (fun n => by rw [hcount_succ]; split_ifs <;> omega)
        (N := m) (a := a0.val) (by omega)
      have hu_pos : 1 ≤ u := by
        by_contra h0; have hu0 : u = 0 := by omega
        rw [hu0, hcount0] at hcu; omega
      have hphi_u : phiE k m q c (p + 2 * (u : ℤ)) = phiE k m q c (p + 1) := by
        have h1 := hshift u 0
        simp only [mul_zero, add_zero, zero_add] at h1
        rw [h1, hcu, ha0]
      let d : ℕ := 2 * u - 1
      have hd_lt : d < periodL k m := by
        rw [hL]; have : 10 * m ≤ 2 * (k - 1) * m := Nat.mul_le_mul_right m (by omega)
        dsimp [d]; omega
      have hinD : InD k m q d := Or.inl ⟨by dsimp [d]; omega, by dsimp [d]; omega⟩
      have hmod_d : ((p + 2 * (u : ℤ)) - (p + 1)) % (periodL k m : ℤ) = (d : ℤ) := by
        have : (p + 2 * (u : ℤ)) - (p + 1) = (d : ℤ) := by dsimp [d]; omega
        rw [this]; exact Int.emod_eq_of_lt (Int.natCast_nonneg d) (Int.ofNat_lt.mpr hd_lt)
      exact phiE_ne_of_inD hk5 hm hq hclean hd_lt hinD hmod_d hphi_u
    -- Extract the unique `v0 < m` from `countT m = 1`.
    obtain ⟨v0, hv0⟩ := Finset.card_eq_one.mp hcm_eq1
    have hv0_mem : v0 ∈ (Finset.range m).filter (fun v : ℕ =>
        phiE k m q c (p + 2 * ((v + 1 : ℕ) : ℤ)) ≠ phiE k m q c (p + 2 * (v : ℤ))) := by
      rw [hv0]; exact Finset.mem_singleton_self v0
    rw [Finset.mem_filter, Finset.mem_range] at hv0_mem
    let t : ℤ := p + 2 * ((v0 + 1 : ℕ) : ℤ)
    refine ⟨t, by dsimp [t]; omega, fun z hz_par => ?_⟩
    have hnn := Int.emod_nonneg (z - (p + 2)) (by omega : 2 * (m : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos (z - (p + 2)) (by omega : (0 : ℤ) < 2 * (m : ℤ))
    have hrem_even : ((z - (p + 2)) % (2 * (m : ℤ))) % 2 = 0 := by
      have hd := Int.emod_add_mul_ediv (z - (p + 2)) (2 * (m : ℤ))
      have h2q : (2 * (m : ℤ) * ((z - (p + 2)) / (2 * (m : ℤ)))) % 2 = 0 := by
        rw [mul_assoc]; exact Int.mul_emod_right 2 _
      have : (z - (p + 2)) % (2 * (m : ℤ)) =
          (z - (p + 2)) - 2 * (m : ℤ) * ((z - (p + 2)) / (2 * (m : ℤ))) := by linarith only [hd]
      rw [this, Int.sub_emod, h2q, sub_zero, Int.emod_emod]
      omega
    let v : ℕ := (((z - (p + 2)) % (2 * (m : ℤ))) / 2).toNat
    have hv_lt : v < m := by dsimp [v]; omega
    have h2v : 2 * (v : ℤ) = (z - (p + 2)) % (2 * (m : ℤ)) := by dsimp [v]; omega
    have hmod_zv : (z - (p + 2 * ((v + 1 : ℕ) : ℤ))) % (2 * (m : ℤ)) = 0 := by
      have hd := Int.emod_add_mul_ediv (z - (p + 2)) (2 * (m : ℤ))
      have hdiff : z - (p + 2 * ((v + 1 : ℕ) : ℤ)) =
          ((z - (p + 2)) / (2 * (m : ℤ))) * (2 * (m : ℤ)) := by
        push_cast; linarith only [hd, h2v]
      rw [hdiff]; exact Int.mul_emod_left _ _
    have hsub_v : p + 2 * ((v + 1 : ℕ) : ℤ) - 2 = p + 2 * (v : ℤ) := by push_cast; ring
    have hB4 := subclaim_B4 hk hm hq heven hclean hmod_zv
    rw [hsub_v] at hB4
    constructor
    · intro hne
      have hv_ne : phiE k m q c (p + 2 * ((v + 1 : ℕ) : ℤ)) ≠ phiE k m q c (p + 2 * (v : ℤ)) :=
        fun heq => hne (hB4.mpr heq)
      have hv_in : v ∈ (Finset.range m).filter (fun w : ℕ =>
          phiE k m q c (p + 2 * ((w + 1 : ℕ) : ℤ)) ≠ phiE k m q c (p + 2 * (w : ℤ))) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv_lt, hv_ne⟩
      rw [hv0, Finset.mem_singleton] at hv_in
      rw [hv_in] at hmod_zv
      exact hmod_zv
    · intro hzt
      have hv_eq : v = v0 := by
        have hdiff : ((p + 2 * ((v + 1 : ℕ) : ℤ)) - t) % (2 * (m : ℤ)) = 0 := by
          have : (p + 2 * ((v + 1 : ℕ) : ℤ)) - t =
              (z - t) - (z - (p + 2 * ((v + 1 : ℕ) : ℤ))) := by ring
          rw [this, Int.sub_emod, hzt, hmod_zv]; simp
        have h2diff : (p + 2 * ((v + 1 : ℕ) : ℤ)) - t = 2 * ((v : ℤ) - (v0 : ℤ)) := by
          dsimp [t]; ring
        rw [h2diff] at hdiff
        obtain ⟨q_v, hq_v⟩ := Int.dvd_iff_emod_eq_zero.mpr hdiff
        have hqv0 : q_v = 0 := by nlinarith only [hq_v, hv_lt, hv0_mem.1]
        rw [hqv0, mul_zero] at hq_v
        omega
      rw [hv_eq] at hB4
      intro heq
      exact hv0_mem.2 (hB4.mp heq)
  obtain ⟨tEven, htEven_par, hEven⟩ := huniq_par 0
  obtain ⟨tOdd, htOdd_par, hOdd⟩ := huniq_par 1
  refine ⟨tEven, tOdd, by simpa using htEven_par, by simpa using htOdd_par, fun z => ?_⟩
  by_cases hz : z % 2 = 0
  · rw [hEven z (by simpa using hz)]
    constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · exfalso
        have hd := Int.emod_add_mul_ediv (z - tOdd) (2 * (m : ℤ))
        have h2q : (2 * (m : ℤ) * ((z - tOdd) / (2 * (m : ℤ)))) % 2 = 0 := by
          rw [mul_assoc]; exact Int.mul_emod_right 2 _
        have hze : (z - tOdd) % 2 = 0 := by
          have : z - tOdd = 2 * (m : ℤ) * ((z - tOdd) / (2 * (m : ℤ))) := by linarith only [hd, h]
          rw [this]; exact h2q
        omega
  · have hz1 : z % 2 = 1 := by omega
    rw [hOdd z (by simpa using hz1)]
    constructor
    · exact Or.inr
    · rintro (h | h)
      · exfalso
        have hd := Int.emod_add_mul_ediv (z - tEven) (2 * (m : ℤ))
        have h2q : (2 * (m : ℤ) * ((z - tEven) / (2 * (m : ℤ)))) % 2 = 0 := by
          rw [mul_assoc]; exact Int.mul_emod_right 2 _
        have hze : (z - tEven) % 2 = 0 := by
          have : z - tEven = 2 * (m : ℤ) * ((z - tEven) / (2 * (m : ℤ))) := by linarith only [hd, h]
          rw [this]; exact h2q
        omega
      · exact h

/-- Unified Claim 4.6 (Local Structure) for all `k ≥ 6`. -/
lemma local_structure_ge6 {k m q : ℕ} (hk : 6 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q (by omega) (by omega)) c (t : ZMod (orderN k m q))) :
    ∃ tEven tOdd : ℤ, tEven % 2 = 0 ∧ tOdd % 2 = 1 ∧
      ∀ z : ℤ, (phiE k m q c z ≠ phiE k m q c (z - 2)) ↔
        ((z - tEven) % (2 * (m : ℤ)) = 0 ∨ (z - tOdd) % (2 * (m : ℤ)) = 0) := by
  rcases Nat.mod_two_eq_zero_or_one k with hev | hodd
  · exact local_structure_even_ge6 hk hm hq hev hclean
  · exact local_structure_odd_ge7 (by omega) hm hq hodd hclean

/-! ## Section 7: Claim 4.9 and Forward Agreement (Lemma 4.3) -/

/-- Any `Ico a (a + len)` contains at most `(len + 1) / 2` elements of a given parity `p`. -/
lemma card_Ico_parity_le (a len p : ℕ) :
    ((Finset.Ico a (a + len)).filter (fun x : ℕ => x % 2 = p)).card ≤ (len + 1) / 2 := by
  induction len using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp
    | 1 =>
      have hsub : (Finset.Ico a (a + 1)).filter (fun x : ℕ => x % 2 = p) ⊆ Finset.Ico a (a + 1) :=
        Finset.filter_subset _ _
      have := Finset.card_le_card hsub
      simp only [Nat.card_Ico, add_tsub_cancel_left] at this
      omega
    | n + 2 =>
      have hstep := ih n (by omega)
      have hIco : Finset.Ico a (a + (n + 2)) =
          insert (a + n + 1) (insert (a + n) (Finset.Ico a (a + n))) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.filter_insert, Finset.filter_insert]
      have hni1 : a + n + 1 ∉ (Finset.Ico a (a + n)).filter (fun x : ℕ => x % 2 = p) := by
        simp only [Finset.mem_filter, Finset.mem_Ico]; omega
      have hni0 : a + n ∉ (Finset.Ico a (a + n)).filter (fun x : ℕ => x % 2 = p) := by
        simp only [Finset.mem_filter, Finset.mem_Ico]; omega
      have hne_pair : a + n + 1 ≠ a + n := by omega
      by_cases h0 : (a + n) % 2 = p
      · have h1 : (a + n + 1) % 2 ≠ p := by omega
        rw [ite_eq_left h0, ite_eq_right h1, Finset.card_insert_of_notMem hni0]
        omega
      · rw [ite_eq_right h0]
        by_cases h1 : (a + n + 1) % 2 = p
        · rw [ite_eq_left h1, Finset.card_insert_of_notMem hni1]; omega
        · rw [ite_eq_right h1]; omega

/-- Core bipartite bad-edge bound for Claim 4.9: inside any `2 * m`-interval `Ico a (a + 2 * m)`,
the product of even and odd occurrences of color `γ` is at most `(badEdges G c).card`. -/
lemma prod_parity_le_badEdges {k m q : ℕ} (hk : 5 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q)
    {c : ZMod (orderN k m q) → Fin (k - 1)} (a : ℕ) (γ : Fin (k - 1)) :
    let S := (Finset.Ico a (a + 2 * m)).filter (fun x : ℕ => c (x : ZMod (orderN k m q)) = γ)
    (S.filter (fun x : ℕ => x % 2 = 0)).card * (S.filter (fun x : ℕ => x % 2 = 1)).card ≤
      (WS42Common.badEdges (circGraph k m q hk (by omega)) c).card := by
  intro S
  set Se := S.filter (fun x : ℕ => x % 2 = 0)
  set So := S.filter (fun x : ℕ => x % 2 = 1)
  have h2m_lt_half : 2 * m ≤ orderN k m q / 2 := by
    have hL := two_mul_m_lt_periodL hk (by omega : 1 ≤ m)
    have h3L := three_L_le_half_N (k := k) (m := m) hq
    omega
  have h2m_lt_N : 2 * m < orderN k m q := by
    have := orderN_pos k m q; omega
  have hinj_zmod : ∀ x y : ℕ, x ∈ Finset.Ico a (a + 2 * m) → y ∈ Finset.Ico a (a + 2 * m) →
      (x : ZMod (orderN k m q)) = (y : ZMod (orderN k m q)) → x = y := by
    intro x y hx hy heq
    rw [Finset.mem_Ico] at hx hy
    rcases le_total x y with hle | hle
    · have hsub : ((y - x : ℕ) : ZMod (orderN k m q)) = 0 := by
        rw [Nat.cast_sub hle, heq, sub_self]
      have hval := congrArg ZMod.val hsub
      rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
      omega
    · have hsub : ((x - y : ℕ) : ZMod (orderN k m q)) = 0 := by
        rw [Nat.cast_sub hle, heq, sub_self]
      have hval := congrArg ZMod.val hsub
      rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
      omega
  have hcard_prod : (Se ×ˢ So).card = Se.card * So.card := Finset.card_product Se So
  rw [← hcard_prod]
  let f : ℕ × ℕ → Sym2 (ZMod (orderN k m q)) :=
    fun p => s((p.1 : ZMod (orderN k m q)), (p.2 : ZMod (orderN k m q)))
  have hf_mem : ∀ p ∈ Se ×ˢ So,
      f p ∈ WS42Common.badEdges (circGraph k m q hk (by omega)) c := by
    intro ⟨x, y⟩ hp
    rw [Finset.mem_product] at hp
    have hxS := Finset.mem_filter.mp hp.1
    have hyS := Finset.mem_filter.mp hp.2
    have hxI := Finset.mem_filter.mp hxS.1
    have hyI := Finset.mem_filter.mp hyS.1
    have hxB := Finset.mem_Ico.mp hxI.1
    have hyB := Finset.mem_Ico.mp hyI.1
    dsimp [f]
    rw [WS42Common.mem_badEdges_mk]
    refine ⟨?_, hxI.2.trans hyI.2.symm⟩
    rcases le_total x y with hle | hle
    · exact circGraph_adj_nat hk (by omega) hle (by omega) (Or.inl ⟨by omega, by omega⟩)
    · exact (circGraph_adj_nat hk (by omega) hle (by omega) (Or.inl ⟨by omega, by omega⟩)).symm
  have hf_inj : Set.InjOn f ((Se ×ˢ So : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 hfeq
    rw [Finset.mem_coe, Finset.mem_product] at h1 h2
    have hx1 := Finset.mem_filter.mp h1.1
    have hy1 := Finset.mem_filter.mp h1.2
    have hx2 := Finset.mem_filter.mp h2.1
    have hy2 := Finset.mem_filter.mp h2.2
    have hx1I := (Finset.mem_filter.mp hx1.1).1
    have hy1I := (Finset.mem_filter.mp hy1.1).1
    have hx2I := (Finset.mem_filter.mp hx2.1).1
    have hy2I := (Finset.mem_filter.mp hy2.1).1
    dsimp [f] at hfeq
    rw [Sym2.eq_iff] at hfeq
    rcases hfeq with ⟨hx, hy⟩ | ⟨hxy, _⟩
    · exact Prod.ext (hinj_zmod x1 x2 hx1I hx2I hx) (hinj_zmod y1 y2 hy1I hy2I hy)
    · exfalso
      have := hinj_zmod x1 y2 hx1I hy2I hxy
      omega
  have hsub : (Se ×ˢ So).image f ⊆ WS42Common.badEdges (circGraph k m q hk (by omega)) c := by
    intro e he
    rw [Finset.mem_image] at he
    rcases he with ⟨p, hp, rfl⟩
    exact hf_mem p hp
  calc (Se ×ˢ So).card
      = ((Se ×ˢ So).image f).card := (Finset.card_image_of_injOn hf_inj).symm
    _ ≤ (WS42Common.badEdges (circGraph k m q hk (by omega)) c).card := Finset.card_le_card hsub

/-- Claim 4.9: If a color `γ` appears on both an even and an odd index inside `Ico a (a + 2 * m)`
and `(badEdges G c).card ≤ r`, then `γ` appears at most `2 * r` times in `Ico a (a + 2 * m)`. -/
lemma card_le_two_r_of_both_parities {k m q r : ℕ} (hk : 5 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hbad : (WS42Common.badEdges (circGraph k m q hk (by omega)) c).card ≤ r)
    {a : ℕ} {γ : Fin (k - 1)} {u v : ℕ}
    (hu : u ∈ Finset.Ico a (a + 2 * m)) (hv : v ∈ Finset.Ico a (a + 2 * m))
    (hcu : c (u : ZMod (orderN k m q)) = γ) (hcv : c (v : ZMod (orderN k m q)) = γ)
    (hpar : u % 2 ≠ v % 2) :
    ((Finset.Ico a (a + 2 * m)).filter
      (fun x : ℕ => c (x : ZMod (orderN k m q)) = γ)).card ≤ 2 * r := by
  set S := (Finset.Ico a (a + 2 * m)).filter (fun x : ℕ => c (x : ZMod (orderN k m q)) = γ)
  set Se := S.filter (fun x : ℕ => x % 2 = 0)
  set So := S.filter (fun x : ℕ => x % 2 = 1)
  have hprod := (prod_parity_le_badEdges hk hm hq a γ).trans hbad
  have hpart : S.card = Se.card + So.card := by
    have hdisj : Disjoint Se So := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      omega
    have hunion : Se ∪ So = S := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Se, So]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
        · exact Or.inl ⟨h, h0⟩
        · exact Or.inr ⟨h, h1⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have huS : u ∈ S := Finset.mem_filter.mpr ⟨hu, hcu⟩
  have hvS : v ∈ S := Finset.mem_filter.mpr ⟨hv, hcv⟩
  have hpos_e : 1 ≤ Se.card := by
    apply Finset.card_pos.mpr
    by_cases h : u % 2 = 0
    · exact ⟨u, Finset.mem_filter.mpr ⟨huS, h⟩⟩
    · exact ⟨v, Finset.mem_filter.mpr ⟨hvS, by omega⟩⟩
  have hpos_o : 1 ≤ So.card := by
    apply Finset.card_pos.mpr
    by_cases h : u % 2 = 1
    · exact ⟨u, Finset.mem_filter.mpr ⟨huS, h⟩⟩
    · exact ⟨v, Finset.mem_filter.mpr ⟨hvS, by omega⟩⟩
  change Se.card * So.card ≤ r at hprod
  have he_le : Se.card ≤ r := by nlinarith only [hprod, hpos_o]
  have ho_le : So.card ≤ r := by nlinarith only [hprod, hpos_e]
  omega

/-- No first deviation for `k ≥ 6` (Lemma 4.3 Case 1). -/
lemma no_first_deviation_ge6 {k r : ℕ} (hk : 6 ≤ k) (hr : 1 ≤ r)
    {c : ZMod (orderN k (mParam k r) (qParam r)) → Fin (k - 1)}
    (hbad : (WS42Common.badEdges (circGraph k (mParam k r) (qParam r) (by omega)
      (by unfold mParam; split_ifs <;> omega)) c).card ≤ r)
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k (mParam k r) →
      ¬ affected (circGraph k (mParam k r) (qParam r) (by omega)
        (by unfold mParam; split_ifs <;> omega)) c (t : ZMod (orderN k (mParam k r) (qParam r))))
    {i : ℕ} (hi_lo : 3 * periodL k (mParam k r) ≤ i)
    (hi_hi : i + 1 ≤ (qParam r / 4) * periodL k (mParam k r))
    (hi_ok : c (i : ZMod (orderN k (mParam k r) (qParam r))) =
      phiE k (mParam k r) (qParam r) c (i : ℤ))
    (hi_dev : c ((i + 1 : ℕ) : ZMod (orderN k (mParam k r) (qParam r))) ≠
      phiE k (mParam k r) (qParam r) c ((i + 1 : ℕ) : ℤ)) :
    False := by
  let m := mParam k r
  let q := qParam r
  change 3 * periodL k m ≤ i at hi_lo
  change i + 1 ≤ (q / 4) * periodL k m at hi_hi
  have hm_eq : m = 18 * r + 3 := by dsimp [m, mParam]; split_ifs <;> omega
  have hq_eq : q = 24 * r + 12 := rfl
  have hm2 : 2 ≤ m := by omega
  have hq12 : 12 ≤ q := by omega
  have hk5 : 5 ≤ k := by omega
  have h2m_lt_L : 2 * m < periodL k m := two_mul_m_lt_periodL hk5 (by omega)
  -- By Claim 4.8 at `i + 1`, `c (i + 1) = phiE i = c i =: γ`.
  have hopt_i1 := two_color_options hk5 hm2 hq12 hclean (i := i + 1) (by omega) (by
    have : (q / 4) * periodL k m ≤ (q / 4 + 1) * periodL k m := Nat.mul_le_mul_right _ (by omega)
    omega)
  have hsub_i1 : ((i + 1 : ℕ) : ℤ) - 1 = (i : ℤ) := by push_cast; ring
  rw [hsub_i1] at hopt_i1
  have hci1 : c ((i + 1 : ℕ) : ZMod (orderN k m q)) = phiE k m q c (i : ℤ) :=
    hopt_i1.resolve_left hi_dev
  set γ := phiE k m q c (i : ℤ)
  -- Apply Claim 4.6 (`local_structure_ge6`).
  obtain ⟨tEven, tOdd, htEven_p, htOdd_p, hloc⟩ := local_structure_ge6 hk hm2 hq12 hclean
  let tSame : ℤ := if i % 2 = 0 then tEven else tOdd
  let tOpp : ℤ := if i % 2 = 0 then tOdd else tEven
  have htSame_p : tSame % 2 = (i : ℤ) % 2 := by dsimp [tSame]; split_ifs <;> omega
  have htOpp_p : tOpp % 2 ≠ (i : ℤ) % 2 := by dsimp [tOpp]; split_ifs <;> omega
  have hloc' : ∀ z : ℤ, phiE k m q c z ≠ phiE k m q c (z - 2) ↔
      (z - tSame) % (2 * (m : ℤ)) = 0 ∨ (z - tOpp) % (2 * (m : ℤ)) = 0 := by
    intro z; rw [hloc z]; dsimp [tSame, tOpp]; split_ifs <;> tauto
  -- Define `t0 ∈ [i - 2 * m + 2, i]` with `t0 ≡ tSame (mod 2 * m)`.
  have hnn0 := Int.emod_nonneg ((i : ℤ) - tSame) (by omega : 2 * (m : ℤ) ≠ 0)
  have hlt0 := Int.emod_lt_of_pos ((i : ℤ) - tSame) (by omega : (0 : ℤ) < 2 * (m : ℤ))
  let r0 : ℕ := (((i : ℤ) - tSame) % (2 * (m : ℤ))).toNat
  have hr0_z : (r0 : ℤ) = ((i : ℤ) - tSame) % (2 * (m : ℤ)) := Int.toNat_of_nonneg hnn0
  have hr0_lt : r0 < 2 * m := by omega
  have hr0_even : r0 % 2 = 0 := by
    have hd := Int.emod_add_mul_ediv ((i : ℤ) - tSame) (2 * (m : ℤ))
    have h2q : (2 * (m : ℤ) * (((i : ℤ) - tSame) / (2 * (m : ℤ)))) % 2 = 0 := by
      rw [mul_assoc]; exact Int.mul_emod_right 2 _
    have hrem_e : (((i : ℤ) - tSame) % (2 * (m : ℤ))) % 2 = 0 := by
      have : ((i : ℤ) - tSame) % (2 * (m : ℤ)) =
          ((i : ℤ) - tSame) - 2 * (m : ℤ) * (((i : ℤ) - tSame) / (2 * (m : ℤ))) := by
        linarith only [hd]
      rw [this, Int.sub_emod, h2q, sub_zero, Int.emod_emod]; omega
    omega
  let t0 : ℕ := i - r0
  have ht0_ge1 : 1 ≤ t0 := by dsimp [t0]; omega
  have ht0_le_i : t0 ≤ i := by dsimp [t0]; omega
  have hi1_lt_end : i + 1 < t0 + 2 * m := by dsimp [t0]; omega
  have ht0_par : t0 % 2 = i % 2 := by dsimp [t0]; omega
  have ht0_mod : ((t0 : ℤ) - tSame) % (2 * (m : ℤ)) = 0 := by
    have hd := Int.emod_add_mul_ediv ((i : ℤ) - tSame) (2 * (m : ℤ))
    have hdiff : (t0 : ℤ) - tSame = (((i : ℤ) - tSame) / (2 * (m : ℤ))) * (2 * (m : ℤ)) := by
      have : (t0 : ℤ) = (i : ℤ) - (r0 : ℤ) := by dsimp [t0]; omega
      linarith only [hd, hr0_z, this]
    rw [hdiff]; exact Int.mul_emod_left _ _
  -- Define `t1 ∈ (t0, t0 + 2 * m)` with `t1 ≡ tOpp (mod 2 * m)`.
  have hnn1 := Int.emod_nonneg (tOpp - (t0 : ℤ)) (by omega : 2 * (m : ℤ) ≠ 0)
  have hlt1 := Int.emod_lt_of_pos (tOpp - (t0 : ℤ)) (by omega : (0 : ℤ) < 2 * (m : ℤ))
  let r1 : ℕ := ((tOpp - (t0 : ℤ)) % (2 * (m : ℤ))).toNat
  have hr1_z : (r1 : ℤ) = (tOpp - (t0 : ℤ)) % (2 * (m : ℤ)) := Int.toNat_of_nonneg hnn1
  have hr1_lt : r1 < 2 * m := by omega
  have hr1_odd : r1 % 2 = 1 := by
    have hd := Int.emod_add_mul_ediv (tOpp - (t0 : ℤ)) (2 * (m : ℤ))
    have h2q : (2 * (m : ℤ) * ((tOpp - (t0 : ℤ)) / (2 * (m : ℤ)))) % 2 = 0 := by
      rw [mul_assoc]; exact Int.mul_emod_right 2 _
    have hrem_o : ((tOpp - (t0 : ℤ)) % (2 * (m : ℤ))) % 2 = 1 := by
      have : (tOpp - (t0 : ℤ)) % (2 * (m : ℤ)) =
          (tOpp - (t0 : ℤ)) - 2 * (m : ℤ) * ((tOpp - (t0 : ℤ)) / (2 * (m : ℤ))) := by
        linarith only [hd]
      rw [this, Int.sub_emod, h2q, sub_zero, Int.emod_emod]; omega
    omega
  let t1 : ℕ := t0 + r1
  have ht0_lt_t1 : t0 < t1 := by dsimp [t1]; omega
  have ht1_lt_end : t1 < t0 + 2 * m := by dsimp [t1]; omega
  have ht1_par : t1 % 2 ≠ t0 % 2 := by dsimp [t1]; omega
  have ht1_mod : ((t1 : ℤ) - tOpp) % (2 * (m : ℤ)) = 0 := by
    have hd := Int.emod_add_mul_ediv (tOpp - (t0 : ℤ)) (2 * (m : ℤ))
    have hdiff : (t1 : ℤ) - tOpp = (-((tOpp - (t0 : ℤ)) / (2 * (m : ℤ)))) * (2 * (m : ℤ)) := by
      have : (t1 : ℤ) = (t0 : ℤ) + (r1 : ℤ) := Nat.cast_add t0 r1
      linarith only [hd, hr1_z, this]
    rw [hdiff]; exact Int.mul_emod_left _ _
  -- Helper: no integer `z` with `a < z < a + 2 * m` and `(a - base) % (2 * m) = 0` satisfies
  -- `(z - base) % (2 * m) = 0`.
  have hno_hit : ∀ (a z : ℕ) (base : ℤ), a < z → z < a + 2 * m →
      ((a : ℤ) - base) % (2 * (m : ℤ)) = 0 → ((z : ℤ) - base) % (2 * (m : ℤ)) ≠ 0 := by
    intro a z base haz hza ha0 hz0
    have hdiff : ((z : ℤ) - (a : ℤ)) % (2 * (m : ℤ)) = 0 := by
      have : (z : ℤ) - (a : ℤ) = ((z : ℤ) - base) - ((a : ℤ) - base) := by ring
      rw [this, Int.sub_emod, hz0, ha0]; simp
    have hlt_eq : ((z : ℤ) - (a : ℤ)) % (2 * (m : ℤ)) = (z : ℤ) - (a : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    omega
  -- Helper: opposite parity implies `% (2 * m) ≠ 0`.
  have hne_mod_of_par : ∀ (z : ℕ) (base : ℤ), (z : ℤ) % 2 ≠ base % 2 →
      ((z : ℤ) - base) % (2 * (m : ℤ)) ≠ 0 := by
    intro z base hpar h0
    have hd := Int.emod_add_mul_ediv ((z : ℤ) - base) (2 * (m : ℤ))
    have h2q : (2 * (m : ℤ) * (((z : ℤ) - base) / (2 * (m : ℤ)))) % 2 = 0 := by
      rw [mul_assoc]; exact Int.mul_emod_right 2 _
    have : ((z : ℤ) - base) % 2 = 0 := by
      have heq : (z : ℤ) - base = 2 * (m : ℤ) * (((z : ℤ) - base) / (2 * (m : ℤ))) := by
        linarith only [hd, h0]
      rw [heq]; exact h2q
    omega
  -- Constant `phiE` on same-parity elements of `[t0, t0 + 2 * m)`: all equal `phiE t0`.
  have hphi_same : ∀ u : ℕ, u < m →
      phiE k m q c ((t0 + 2 * u : ℕ) : ℤ) = phiE k m q c (t0 : ℤ) := by
    intro u hu
    induction u with
    | zero => simp
    | succ u ih =>
      have hne1 := hno_hit t0 (t0 + 2 * (u + 1)) tSame (by omega) (by omega) ht0_mod
      have hne2 := hne_mod_of_par (t0 + 2 * (u + 1)) tOpp (by omega)
      have hstep : phiE k m q c ((t0 + 2 * (u + 1) : ℕ) : ℤ) =
          phiE k m q c (((t0 + 2 * (u + 1) : ℕ) : ℤ) - 2) := by
        by_contra hne
        rcases (hloc' _).mp hne with h1 | h2
        · exact hne1 h1
        · exact hne2 h2
      have hrew : ((t0 + 2 * (u + 1) : ℕ) : ℤ) - 2 = ((t0 + 2 * u : ℕ) : ℤ) := by push_cast; ring
      rw [hrew] at hstep
      exact hstep.trans (ih (by omega))
  have hphi_t0_eq_γ : phiE k m q c (t0 : ℤ) = γ := by
    have h1 := hphi_same (r0 / 2) (by omega)
    have h2 : t0 + 2 * (r0 / 2) = i := by dsimp [t0]; omega
    rw [h2] at h1
    exact h1.symm
  have hphi_same' : ∀ z : ℕ, t0 ≤ z → z < t0 + 2 * m → z % 2 = t0 % 2 →
      phiE k m q c (z : ℤ) = γ := by
    intro z hz1 hz2 hzp
    have h1 := hphi_same ((z - t0) / 2) (by omega)
    have h2 : t0 + 2 * ((z - t0) / 2) = z := by omega
    rw [h2, hphi_t0_eq_γ] at h1
    exact h1
  -- Constant `phiE` on opposite-parity elements in `[t0, t1)`: all equal `c1 := phiE (t0 + 1)`.
  set c1 := phiE k m q c ((t0 + 1 : ℕ) : ℤ)
  have hphi_opp1 : ∀ z : ℕ, t0 < z → z < t1 → z % 2 ≠ t0 % 2 →
      phiE k m q c (z : ℤ) = c1 := by
    intro z hz1 hz2 hzp
    have hind : ∀ u : ℕ, t0 + 1 + 2 * u < t1 →
        phiE k m q c ((t0 + 1 + 2 * u : ℕ) : ℤ) = c1 := by
      intro u hu
      induction u with
      | zero => simp [c1]
      | succ u ih =>
        have hne1 := hne_mod_of_par (t0 + 1 + 2 * (u + 1)) tSame (by omega)
        have hne2 : (((t0 + 1 + 2 * (u + 1) : ℕ) : ℤ) - tOpp) % (2 * (m : ℤ)) ≠ 0 := by
          intro h0
          have hdiff : ((t1 : ℤ) - ((t0 + 1 + 2 * (u + 1) : ℕ) : ℤ)) % (2 * (m : ℤ)) = 0 := by
            have : (t1 : ℤ) - ((t0 + 1 + 2 * (u + 1) : ℕ) : ℤ) =
                ((t1 : ℤ) - tOpp) - (((t0 + 1 + 2 * (u + 1) : ℕ) : ℤ) - tOpp) := by ring
            rw [this, Int.sub_emod, ht1_mod, h0]; simp
          have hlt_eq : ((t1 : ℤ) - ((t0 + 1 + 2 * (u + 1) : ℕ) : ℤ)) % (2 * (m : ℤ)) =
              (t1 : ℤ) - ((t0 + 1 + 2 * (u + 1) : ℕ) : ℤ) :=
            Int.emod_eq_of_lt (by omega) (by omega)
          omega
        have hstep : phiE k m q c ((t0 + 1 + 2 * (u + 1) : ℕ) : ℤ) =
            phiE k m q c (((t0 + 1 + 2 * (u + 1) : ℕ) : ℤ) - 2) := by
          by_contra hne
          rcases (hloc' _).mp hne with h1 | h2
          · exact hne1 h1
          · exact hne2 h2
        have hrew : ((t0 + 1 + 2 * (u + 1) : ℕ) : ℤ) - 2 = ((t0 + 1 + 2 * u : ℕ) : ℤ) := by
          push_cast; ring
        rw [hrew] at hstep
        exact hstep.trans (ih (by omega))
    have h1 := hind ((z - (t0 + 1)) / 2) (by omega)
    have h2 : t0 + 1 + 2 * ((z - (t0 + 1)) / 2) = z := by omega
    rwa [h2] at h1
  -- Constant `phiE` on opposite-parity elements in `[t1, t0 + 2 * m)`: all equal `c2 := phiE t1`.
  set c2 := phiE k m q c (t1 : ℤ)
  have hphi_opp2 : ∀ z : ℕ, t1 ≤ z → z < t0 + 2 * m → z % 2 ≠ t0 % 2 →
      phiE k m q c (z : ℤ) = c2 := by
    intro z hz1 hz2 hzp
    have hind : ∀ u : ℕ, t1 + 2 * u < t0 + 2 * m →
        phiE k m q c ((t1 + 2 * u : ℕ) : ℤ) = c2 := by
      intro u hu
      induction u with
      | zero => simp [c2]
      | succ u ih =>
        have hne1 := hne_mod_of_par (t1 + 2 * (u + 1)) tSame (by omega)
        have hne2 := hno_hit t1 (t1 + 2 * (u + 1)) tOpp (by omega) (by omega) ht1_mod
        have hstep : phiE k m q c ((t1 + 2 * (u + 1) : ℕ) : ℤ) =
            phiE k m q c (((t1 + 2 * (u + 1) : ℕ) : ℤ) - 2) := by
          by_contra hne
          rcases (hloc' _).mp hne with h1 | h2
          · exact hne1 h1
          · exact hne2 h2
        have hrew : ((t1 + 2 * (u + 1) : ℕ) : ℤ) - 2 = ((t1 + 2 * u : ℕ) : ℤ) := by
          push_cast; ring
        rw [hrew] at hstep
        exact hstep.trans (ih (by omega))
    have h1 := hind ((z - t1) / 2) (by omega)
    have h2 : t1 + 2 * ((z - t1) / 2) = z := by omega
    rwa [h2] at h1
  -- Pick the larger of `T1 = Ico (t0 + 1) t1` and `T2 = Ico t1 (t0 + 2 * m)` (size `≥ m`).
  have hex_win : ∃ (u : ℕ) (c' : Fin (k - 1)),
      t0 ≤ u ∧ u + m ≤ t0 + 2 * m ∧
      ∀ z ∈ Finset.Ico u (u + m),
        c (z : ZMod (orderN k m q)) = γ ∨ c (z : ZMod (orderN k m q)) = c' := by
    have hbound_z : ∀ z : ℕ, z < t0 + 2 * m → z ≤ (q / 4 + 1) * periodL k m := by
      intro z hz
      have : (q / 4 + 1) * periodL k m = (q / 4) * periodL k m + periodL k m := by ring
      omega
    by_cases hbig : m ≤ t1 - (t0 + 1)
    · refine ⟨t0 + 1, c1, by omega, by omega, fun z hz => ?_⟩
      rw [Finset.mem_Ico] at hz
      have hopt := two_color_options hk5 hm2 hq12 hclean (i := z) (by omega)
        (hbound_z z (by omega))
      have hsub1 : (z : ℤ) - 1 = ((z - 1 : ℕ) : ℤ) := by omega
      rw [hsub1] at hopt
      by_cases hzp : z % 2 = t0 % 2
      · rcases hopt with h | h
        · left; rw [h, hphi_same' z (by omega) (by omega) hzp]
        · right; rw [h, hphi_opp1 (z - 1) (by omega) (by omega) (by omega)]
      · rcases hopt with h | h
        · right; rw [h, hphi_opp1 z (by omega) (by omega) hzp]
        · left; rw [h, hphi_same' (z - 1) (by omega) (by omega) (by omega)]
    · refine ⟨t1, c2, by omega, by omega, fun z hz => ?_⟩
      rw [Finset.mem_Ico] at hz
      have hopt := two_color_options hk5 hm2 hq12 hclean (i := z) (by omega)
        (hbound_z z (by omega))
      have hsub1 : (z : ℤ) - 1 = ((z - 1 : ℕ) : ℤ) := by omega
      rw [hsub1] at hopt
      by_cases hzp : z % 2 = t0 % 2
      · rcases hopt with h | h
        · left; rw [h, hphi_same' z (by omega) (by omega) hzp]
        · right; rw [h, hphi_opp2 (z - 1) (by omega) (by omega) (by omega)]
      · rcases hopt with h | h
        · right; rw [h, hphi_opp2 z (by omega) (by omega) hzp]
        · left; rw [h, hphi_same' (z - 1) (by omega) (by omega) (by omega)]
  obtain ⟨u, c', hu_lo, hu_hi, hu_col⟩ := hex_win
  -- Inside `W = Ico t0 (t0 + 2 * m)`, `γ` occurs at `i` and `i + 1`, so `≤ 2 * r` times.
  have hγ_le : ((Finset.Ico t0 (t0 + 2 * m)).filter
      (fun x : ℕ => c (x : ZMod (orderN k m q)) = γ)).card ≤ 2 * r :=
    card_le_two_r_of_both_parities hk5 hm2 hq12 hbad
      (Finset.mem_Ico.mpr ⟨ht0_le_i, by omega⟩)
      (Finset.mem_Ico.mpr ⟨by omega, hi1_lt_end⟩) hi_ok hci1 (by omega)
  -- Therefore inside `U = Ico u (u + m) ⊆ W`, `c'` occurs `≥ m - 2 * r` times.
  let U := Finset.Ico u (u + m)
  let Uγ := U.filter (fun x : ℕ => c (x : ZMod (orderN k m q)) = γ)
  let Uc := U.filter (fun x : ℕ => c (x : ZMod (orderN k m q)) = c')
  have hU_sub : U ⊆ Uγ ∪ Uc := by
    intro x hx
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hu_col x hx with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  have hU_card : U.card = m := by simp [U]
  have hUγ_le : Uγ.card ≤ 2 * r := by
    have hsub : Uγ ⊆ (Finset.Ico t0 (t0 + 2 * m)).filter
        (fun x : ℕ => c (x : ZMod (orderN k m q)) = γ) := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_Ico] at hx ⊢
      exact ⟨⟨by omega, by omega⟩, hx.2⟩
    exact (Finset.card_le_card hsub).trans hγ_le
  have hUc_ge : m - 2 * r ≤ Uc.card := by
    have h1 := Finset.card_le_card hU_sub
    have h2 := Finset.card_union_le Uγ Uc
    omega
  -- Since `m - 2 * r > (m + 1) / 2`, `Uc` contains both an even and an odd element!
  have hUc_even_pos : 0 < (Uc.filter (fun x : ℕ => x % 2 = 0)).card := by
    have hodd_le : (Uc.filter (fun x : ℕ => x % 2 = 1)).card ≤ (m + 1) / 2 := by
      have hsub : Uc.filter (fun x : ℕ => x % 2 = 1) ⊆ U.filter (fun x : ℕ => x % 2 = 1) := by
        intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨(Finset.mem_filter.mp hx.1).1, hx.2⟩
      exact (Finset.card_le_card hsub).trans (card_Ico_parity_le u m 1)
    have hpart : Uc.card = (Uc.filter (fun x : ℕ => x % 2 = 0)).card +
        (Uc.filter (fun x : ℕ => x % 2 = 1)).card := by
      have hdisj : Disjoint (Uc.filter (fun x : ℕ => x % 2 = 0))
          (Uc.filter (fun x : ℕ => x % 2 = 1)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        rw [Finset.mem_filter] at h1 h2; omega
      have hun : Uc.filter (fun x : ℕ => x % 2 = 0) ∪ Uc.filter (fun x : ℕ => x % 2 = 1) = Uc := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
          · exact Or.inl ⟨h, h0⟩
          · exact Or.inr ⟨h, h1⟩
      calc Uc.card
          = (Uc.filter (fun x : ℕ => x % 2 = 0) ∪ Uc.filter (fun x : ℕ => x % 2 = 1)).card := by
            rw [hun]
        _ = (Uc.filter (fun x : ℕ => x % 2 = 0)).card +
            (Uc.filter (fun x : ℕ => x % 2 = 1)).card := Finset.card_union_of_disjoint hdisj
    omega
  have hUc_odd_pos : 0 < (Uc.filter (fun x : ℕ => x % 2 = 1)).card := by
    have heven_le : (Uc.filter (fun x : ℕ => x % 2 = 0)).card ≤ (m + 1) / 2 := by
      have hsub : Uc.filter (fun x : ℕ => x % 2 = 0) ⊆ U.filter (fun x : ℕ => x % 2 = 0) := by
        intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨(Finset.mem_filter.mp hx.1).1, hx.2⟩
      exact (Finset.card_le_card hsub).trans (card_Ico_parity_le u m 0)
    have hpart : Uc.card = (Uc.filter (fun x : ℕ => x % 2 = 0)).card +
        (Uc.filter (fun x : ℕ => x % 2 = 1)).card := by
      have hdisj : Disjoint (Uc.filter (fun x : ℕ => x % 2 = 0))
          (Uc.filter (fun x : ℕ => x % 2 = 1)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        rw [Finset.mem_filter] at h1 h2; omega
      have hun : Uc.filter (fun x : ℕ => x % 2 = 0) ∪ Uc.filter (fun x : ℕ => x % 2 = 1) = Uc := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
          · exact Or.inl ⟨h, h0⟩
          · exact Or.inr ⟨h, h1⟩
      calc Uc.card
          = (Uc.filter (fun x : ℕ => x % 2 = 0) ∪ Uc.filter (fun x : ℕ => x % 2 = 1)).card := by
            rw [hun]
        _ = (Uc.filter (fun x : ℕ => x % 2 = 0)).card +
            (Uc.filter (fun x : ℕ => x % 2 = 1)).card := Finset.card_union_of_disjoint hdisj
    omega
  obtain ⟨xe, hxe⟩ := Finset.card_pos.mp hUc_even_pos
  obtain ⟨xo, hxo⟩ := Finset.card_pos.mp hUc_odd_pos
  rw [Finset.mem_filter] at hxe hxo
  have hxeU := Finset.mem_filter.mp hxe.1
  have hxoU := Finset.mem_filter.mp hxo.1
  have hxeB := Finset.mem_Ico.mp hxeU.1
  have hxoB := Finset.mem_Ico.mp hxoU.1
  -- Apply Claim 4.9 to `c'` on `W = Ico t0 (t0 + 2 * m)`: `Uc.card ≤ 2 * r`, contradiction!
  have hc'_le : ((Finset.Ico t0 (t0 + 2 * m)).filter
      (fun x : ℕ => c (x : ZMod (orderN k m q)) = c')).card ≤ 2 * r :=
    card_le_two_r_of_both_parities hk5 hm2 hq12 hbad
      (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hxeU.2 hxoU.2 (by omega)
  have hUc_le : Uc.card ≤ 2 * r := by
    have hsub : Uc ⊆ (Finset.Ico t0 (t0 + 2 * m)).filter
        (fun x : ℕ => c (x : ZMod (orderN k m q)) = c') := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_Ico] at hx ⊢
      exact ⟨⟨by omega, by omega⟩, hx.2⟩
    exact (Finset.card_le_card hsub).trans hc'_le
  omega

/-- No first deviation for `k = 5` (Lemma 4.3 Case 2). -/
lemma no_first_deviation_k5 {r : ℕ} (hr : 1 ≤ r)
    {c : ZMod (orderN 5 (mParam 5 r) (qParam r)) → Fin (5 - 1)}
    (hbad : (WS42Common.badEdges (circGraph 5 (mParam 5 r) (qParam r) (le_refl 5)
      (by unfold mParam; simp only [↓reduceIte]; omega)) c).card ≤ r)
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL 5 (mParam 5 r) →
      ¬ affected (circGraph 5 (mParam 5 r) (qParam r) (le_refl 5)
        (by unfold mParam; simp only [↓reduceIte]; omega)) c
        (t : ZMod (orderN 5 (mParam 5 r) (qParam r))))
    {i : ℕ} (hi_lo : 3 * periodL 5 (mParam 5 r) ≤ i)
    (hi_hi : i + 1 ≤ (qParam r / 4) * periodL 5 (mParam 5 r))
    (hmin : ∀ j : ℕ, 1 ≤ j → j ≤ i →
      c (j : ZMod (orderN 5 (mParam 5 r) (qParam r))) =
        phiE 5 (mParam 5 r) (qParam r) c (j : ℤ))
    (hi_dev : c ((i + 1 : ℕ) : ZMod (orderN 5 (mParam 5 r) (qParam r))) ≠
      phiE 5 (mParam 5 r) (qParam r) c ((i + 1 : ℕ) : ℤ)) :
    False := by
  let m := mParam 5 r
  let q := qParam r
  change 3 * periodL 5 m ≤ i at hi_lo
  change i + 1 ≤ (q / 4) * periodL 5 m at hi_hi
  have hm_eq : m = 18 * r + 20 := by dsimp [m, mParam]
  have hq_eq : q = 24 * r + 12 := rfl
  have hm2 : 2 ≤ m := by omega
  have hq12 : 12 ≤ q := by omega
  have hL : periodL 5 m = 4 * m := by simp [periodL]
  -- Step 1: Parity separation of `phiE` for `k = 5`: opposite-parity integers have distinct `phiE`.
  have hpar_sep : ∀ x y : ℤ, x % 2 ≠ y % 2 → phiE 5 m q c x ≠ phiE 5 m q c y := by
    intro x y hxy
    have hnn := Int.emod_nonneg (x - y) (by omega : (4 * m : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos (x - y) (by omega : (0 : ℤ) < 4 * m)
    let d : ℕ := ((x - y) % (4 * m : ℤ)).toNat
    have hdz : (d : ℤ) = (x - y) % (4 * m : ℤ) := Int.toNat_of_nonneg hnn
    have hd_lt : d < 4 * m := by omega
    have hd_odd : d % 2 = 1 := by
      have hd := Int.emod_add_mul_ediv (x - y) (4 * m : ℤ)
      have h4q : ((4 * m : ℤ) * ((x - y) / (4 * m : ℤ))) % 2 = 0 := by
        have : (4 * m : ℤ) * ((x - y) / (4 * m : ℤ)) = 2 * (2 * m * ((x - y) / (4 * m : ℤ))) := by
          ring
        rw [this]; exact Int.mul_emod_right 2 _
      have : ((x - y) % (4 * m : ℤ)) % 2 = 1 := by
        have heq : (x - y) % (4 * m : ℤ) = (x - y) - (4 * m : ℤ) * ((x - y) / (4 * m : ℤ)) := by
          linarith only [hd]
        rw [heq, Int.sub_emod, h4q, sub_zero, Int.emod_emod]; omega
      omega
    by_cases h2m : d < 2 * m
    · apply phiE_ne_of_inD (le_refl 5) hm2 hq12 hclean (d := d) (by omega)
        (Or.inl ⟨h2m, hd_odd⟩)
      rw [hL]; push_cast; exact hdz.symm
    · have hinv_lt : 4 * m - d < 2 * m := by omega
      have hinv_odd : (4 * m - d) % 2 = 1 := by omega
      have hyx : (y - x) % (periodL 5 m : ℤ) = ((4 * m - d : ℕ) : ℤ) := by
        have hd := Int.emod_add_mul_ediv (x - y) (4 * m : ℤ)
        have heq : y - x = ((4 * m - d : ℕ) : ℤ) +
            (-((x - y) / (4 * m : ℤ)) - 1) * (periodL 5 m : ℤ) := by
          rw [hL]
          have hsub : ((4 * m - d : ℕ) : ℤ) = 4 * (m : ℤ) - (d : ℤ) := by omega
          push_cast; linarith only [hd, hdz, hsub]
        rw [heq, Int.add_mul_emod_self_right]
        exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
      exact (phiE_ne_of_inD (le_refl 5) hm2 hq12 hclean (d := 4 * m - d) (by omega)
        (Or.inl ⟨hinv_lt, hinv_odd⟩) hyx).symm
  -- Identify the 4 pairwise distinct colors of `Fin 4`.
  set γ := phiE 5 m q c (i : ℤ)
  set γ2 := phiE 5 m q c ((i : ℤ) + 2 * (m : ℤ))
  set δ := phiE 5 m q c ((i : ℤ) - 1)
  set ε := phiE 5 m q c (((i : ℤ) - 1) + 2 * (m : ℤ))
  have hγ_ne_γ2 : γ ≠ γ2 := (phiE_ne_add_two_m (le_refl 5) hm2 hq12 hclean (i : ℤ)).symm
  have hδ_ne_ε : δ ≠ ε := (phiE_ne_add_two_m (le_refl 5) hm2 hq12 hclean ((i : ℤ) - 1)).symm
  have hγ_ne_δ : γ ≠ δ := hpar_sep _ _ (by omega)
  have hγ_ne_ε : γ ≠ ε := hpar_sep _ _ (by omega)
  have hγ2_ne_δ : γ2 ≠ δ := hpar_sep _ _ (by omega)
  have hγ2_ne_ε : γ2 ≠ ε := hpar_sep _ _ (by omega)
  have hall4 : ∀ x : Fin 4, x = γ ∨ x = γ2 ∨ x = δ ∨ x = ε := by
    intro x
    have hcard : ({γ, γ2, δ, ε} : Finset (Fin 4)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hγ_ne_γ2, hγ_ne_δ, hγ_ne_ε]),
        Finset.card_insert_of_notMem (by simp [hγ2_ne_δ, hγ2_ne_ε]),
        Finset.card_insert_of_notMem (by simp [hδ_ne_ε]),
        Finset.card_singleton]
    have huniv : ({γ, γ2, δ, ε} : Finset (Fin 4)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hcard)
    have hmem : x ∈ ({γ, γ2, δ, ε} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ x
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
  have hsame_par_col : ∀ z : ℤ, z % 2 = (i : ℤ) % 2 →
      phiE 5 m q c z = γ ∨ phiE 5 m q c z = γ2 := by
    intro z hz
    rcases hall4 (phiE 5 m q c z) with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso; exact hpar_sep z ((i : ℤ) - 1) (by omega) h
    · exfalso; exact hpar_sep z (((i : ℤ) - 1) + 2 * (m : ℤ)) (by omega) h
  have hopp_par_col : ∀ z : ℤ, z % 2 ≠ (i : ℤ) % 2 →
      phiE 5 m q c z = δ ∨ phiE 5 m q c z = ε := by
    intro z hz
    rcases hall4 (phiE 5 m q c z) with h | h | h | h
    · exfalso; exact hpar_sep z (i : ℤ) hz h
    · exfalso; exact hpar_sep z ((i : ℤ) + 2 * (m : ℤ)) (by omega) h
    · exact Or.inl h
    · exact Or.inr h
  -- Step 2: `c i = γ`, `c (i + 1) = γ`, `c (i - 1) = δ`.
  have hci : c (i : ZMod (orderN 5 m q)) = γ := hmin i (by omega) (le_refl i)
  have hcim1 : c ((i - 1 : ℕ) : ZMod (orderN 5 m q)) = δ := by
    have h1 := hmin (i - 1) (by omega) (by omega)
    have h2 : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
    rwa [h2] at h1
  have hopt_i1 := two_color_options (le_refl 5) hm2 hq12 hclean (i := i + 1) (by omega) (by
    have : (q / 4) * periodL 5 m ≤ (q / 4 + 1) * periodL 5 m := Nat.mul_le_mul_right _ (by omega)
    omega)
  have hsub_i1 : ((i + 1 : ℕ) : ℤ) - 1 = (i : ℤ) := by push_cast; ring
  rw [hsub_i1] at hopt_i1
  have hci1 : c ((i + 1 : ℕ) : ZMod (orderN 5 m q)) = γ := hopt_i1.resolve_left hi_dev
  -- Step 3: Intervals `SL = Ico (i - 2*m + 2) (i + 2)` and `SR = Ico (i - 1) (i + 2*m - 1)`.
  let SL := Finset.Ico (i - 2 * m + 2) (i + 2)
  let SR := Finset.Ico (i - 1) (i + 2 * m - 1)
  have hSL_len : i - 2 * m + 2 + 2 * m = i + 2 := by omega
  have hSR_len : i - 1 + 2 * m = i + 2 * m - 1 := by omega
  have hSL_γ_c : (SL.filter (fun x : ℕ => c (x : ZMod (orderN 5 m q)) = γ)).card ≤ 2 * r := by
    have := card_le_two_r_of_both_parities (le_refl 5) hm2 hq12 hbad
      (a := i - 2 * m + 2) (γ := γ) (u := i) (v := i + 1)
      (Finset.mem_Ico.mpr (by omega)) (Finset.mem_Ico.mpr (by omega)) hci hci1 (by omega)
    rwa [hSL_len] at this
  have hSR_γ_c : (SR.filter (fun x : ℕ => c (x : ZMod (orderN 5 m q)) = γ)).card ≤ 2 * r := by
    have := card_le_two_r_of_both_parities (le_refl 5) hm2 hq12 hbad
      (a := i - 1) (γ := γ) (u := i) (v := i + 1)
      (Finset.mem_Ico.mpr (by omega)) (Finset.mem_Ico.mpr (by omega)) hci hci1 (by omega)
    rwa [hSR_len] at this
  -- On `SL`, `phiE = γ` implies `x ≤ i`, so `c x = γ`.
  have hSL_γ_phi : (SL.filter (fun x : ℕ => phiE 5 m q c (x : ℤ) = γ)).card ≤ 2 * r := by
    have hsub : SL.filter (fun x : ℕ => phiE 5 m q c (x : ℤ) = γ) ⊆
        SL.filter (fun x : ℕ => c (x : ZMod (orderN 5 m q)) = γ) := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨hx.1, ?_⟩
      have hxB := Finset.mem_Ico.mp hx.1
      have hne_i1 : x ≠ i + 1 := by
        intro h; rw [h] at hx
        exact hpar_sep ((i + 1 : ℕ) : ℤ) (i : ℤ) (by omega) hx.2
      rw [hmin x (by omega) (by omega)]
      exact hx.2
    exact (Finset.card_le_card hsub).trans hSL_γ_c
  -- Step 4: Lower bound `Sγ := SR.filter (phiE = γ)` via `W4` of length `4 * m = L`.
  let W4 := Finset.Ico (i - 2 * m + 2) (i - 2 * m + 2 + periodL 5 m)
  have hW4_cnt : (W4.filter (fun x : ℕ => phiE 5 m q c (x : ℤ) = γ)).card = m := by
    have := phiE_count_Ico (le_refl 5) hm2 hq12 hclean (i - 2 * m + 2) γ
    rw [hL, show 4 * m / (5 - 1) = m by omega] at this
    exact this
  let extra : Finset ℕ := {i + 2 * m - 1, i + 2 * m, i + 2 * m + 1}
  have hextra_le : extra.card ≤ 3 := by
    calc extra.card ≤ ({i + 2 * m, i + 2 * m + 1} : Finset ℕ).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (({i + 2 * m + 1} : Finset ℕ).card + 1) + 1 := by
          gcongr; exact Finset.card_insert_le _ _
      _ = 3 := by simp
  let Sγ := SR.filter (fun x : ℕ => phiE 5 m q c (x : ℤ) = γ)
  have hW4_sub : W4.filter (fun x : ℕ => phiE 5 m q c (x : ℤ) = γ) ⊆
      SL.filter (fun x : ℕ => phiE 5 m q c (x : ℤ) = γ) ∪ Sγ ∪ extra := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_Ico] at hx
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h1 : x < i + 2
    · exact Or.inl (Or.inl ⟨Finset.mem_Ico.mpr ⟨hx.1.1, h1⟩, hx.2⟩)
    · by_cases h2 : x < i + 2 * m - 1
      · exact Or.inl (Or.inr ⟨Finset.mem_Ico.mpr ⟨by omega, h2⟩, hx.2⟩)
      · right
        have hx_hi : x < i + 2 * m + 2 := by omega
        simp only [extra, Finset.mem_insert, Finset.mem_singleton]
        omega
  have hSγ_ge : m - 2 * r - 3 ≤ Sγ.card := by
    have h1 := Finset.card_le_card hW4_sub
    have h2 := Finset.card_union_le
      (SL.filter (fun x : ℕ => phiE 5 m q c (x : ℤ) = γ) ∪ Sγ) extra
    have h3 := Finset.card_union_le
      (SL.filter (fun x : ℕ => phiE 5 m q c (x : ℤ) = γ)) Sγ
    omega
  -- Every `x ∈ Sγ` has `x % 2 = i % 2`, hence `x ≥ i`, hence `x - 1 ∈ SR`.
  have hSγ_par : ∀ x ∈ Sγ, x % 2 = i % 2 := by
    intro x hx
    have hphi := (Finset.mem_filter.mp hx).2
    by_contra hne
    exact hpar_sep (x : ℤ) (i : ℤ) (by omega) hphi
  -- Step 5: Bound `Sγ.filter (c = δ)` by `2 * r` (since `i - 1 ∈ SR` has `c (i - 1) = δ`).
  have hSγ_δ_le : (Sγ.filter (fun x : ℕ => c (x : ZMod (orderN 5 m q)) = δ)).card ≤ 2 * r := by
    by_cases hne : (Sγ.filter (fun x : ℕ => c (x : ZMod (orderN 5 m q)) = δ)).Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      rw [Finset.mem_filter] at hx0
      have hx0_SR := (Finset.mem_filter.mp hx0.1).1
      have hx0_par := hSγ_par x0 hx0.1
      have hSR_δ := card_le_two_r_of_both_parities (le_refl 5) hm2 hq12 hbad
        (a := i - 1) (γ := δ) (u := i - 1) (v := x0)
        (Finset.mem_Ico.mpr (by omega)) (by rwa [hSR_len]) hcim1 hx0.2 (by omega)
      rw [hSR_len] at hSR_δ
      have hsub : Sγ.filter (fun x : ℕ => c (x : ZMod (orderN 5 m q)) = δ) ⊆
          SR.filter (fun x : ℕ => c (x : ZMod (orderN 5 m q)) = δ) := by
        intro x hx; rw [Finset.mem_filter] at hx ⊢
        exact ⟨(Finset.mem_filter.mp hx.1).1, hx.2⟩
      exact (Finset.card_le_card hsub).trans hSR_δ
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  -- Step 6: `Sγε := Sγ.filter (c = ε)` has `≥ m - 6 * r - 3` elements.
  let Sγε := Sγ.filter (fun x : ℕ => c (x : ZMod (orderN 5 m q)) = ε)
  have hSR_bound : ∀ x ∈ SR, x ≤ (q / 4 + 1) * periodL 5 m := by
    intro x hx
    rw [Finset.mem_Ico] at hx
    have : (q / 4 + 1) * periodL 5 m = (q / 4) * periodL 5 m + periodL 5 m := by ring
    omega
  have hSγ_cover : Sγ ⊆ SR.filter (fun x : ℕ => c (x : ZMod (orderN 5 m q)) = γ) ∪
      Sγ.filter (fun x : ℕ => c (x : ZMod (orderN 5 m q)) = δ) ∪ Sγε := by
    intro x hx
    have hxSR := (Finset.mem_filter.mp hx).1
    have hxphi := (Finset.mem_filter.mp hx).2
    have hxpar := hSγ_par x hx
    have hxB := Finset.mem_Ico.mp hxSR
    have hopt := two_color_options (le_refl 5) hm2 hq12 hclean (i := x) (by omega)
      (hSR_bound x hxSR)
    rw [hxphi] at hopt
    rw [Finset.mem_union, Finset.mem_union]
    rcases hopt with h | h
    · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hxSR, h⟩))
    · rcases hopp_par_col ((x : ℤ) - 1) (by omega) with hδ | hε
      · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hx, h.trans hδ⟩))
      · exact Or.inr (Finset.mem_filter.mpr ⟨hx, h.trans hε⟩)
  have hSγε_ge : m - 6 * r - 3 ≤ Sγε.card := by
    have h1 := Finset.card_le_card hSγ_cover
    have h2 := Finset.card_union_le
      (SR.filter (fun x : ℕ => c (x : ZMod (orderN 5 m q)) = γ) ∪
        Sγ.filter (fun x : ℕ => c (x : ZMod (orderN 5 m q)) = δ)) Sγε
    have h3 := Finset.card_union_le
      (SR.filter (fun x : ℕ => c (x : ZMod (orderN 5 m q)) = γ))
      (Sγ.filter (fun x : ℕ => c (x : ZMod (orderN 5 m q)) = δ))
    omega
  -- Step 7: Inject `Sγε` via `x ↦ x - 1` into `Sε := SR.filter (phiE = ε)`.
  let Sε := SR.filter (fun x : ℕ => phiE 5 m q c (x : ℤ) = ε)
  have hSε_ge : m - 6 * r - 3 ≤ Sε.card := by
    have hsub : Sγε.image (fun x : ℕ => x - 1) ⊆ Sε := by
      intro y hy
      rw [Finset.mem_image] at hy
      rcases hy with ⟨x, hx, rfl⟩
      rw [Finset.mem_filter] at hx
      have hxSR := (Finset.mem_filter.mp hx.1).1
      have hxphi := (Finset.mem_filter.mp hx.1).2
      have hxpar := hSγ_par x hx.1
      have hxB := Finset.mem_Ico.mp hxSR
      have hx_ge_i : i ≤ x := by omega
      have hopt := two_color_options (le_refl 5) hm2 hq12 hclean (i := x) (by omega)
        (hSR_bound x hxSR)
      rw [hxphi, hx.2] at hopt
      have hxm1 : phiE 5 m q c ((x : ℤ) - 1) = ε := (hopt.resolve_left hγ_ne_ε.symm).symm
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      have : ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 := by omega
      rwa [this]
    have hinj : Set.InjOn (fun x : ℕ => x - 1) (Sγε : Set ℕ) := by
      intro x1 hx1 x2 hx2 heq
      dsimp only at heq
      rw [Finset.mem_coe] at hx1 hx2
      have hb1 := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx1).1).1
      have hb2 := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx2).1).1
      omega
    have hcard := Finset.card_image_of_injOn hinj
    have hle := Finset.card_le_card hsub
    omega
  -- Step 8: Since `Sγε.card > 2 * r` (parity `i % 2`), no opposite-parity `x ∈ SR` has `c x = ε`.
  have hno_opp_ε : ∀ x ∈ SR, x % 2 ≠ i % 2 → c (x : ZMod (orderN 5 m q)) ≠ ε := by
    intro x hx hxpar hcx
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < Sγε.card)
    rw [Finset.mem_filter] at hx0
    have hx0SR := (Finset.mem_filter.mp hx0.1).1
    have hx0par := hSγ_par x0 hx0.1
    have hSR_ε := card_le_two_r_of_both_parities (le_refl 5) hm2 hq12 hbad
      (a := i - 1) (γ := ε) (u := x0) (v := x)
      (by rwa [hSR_len]) (by rwa [hSR_len]) hx0.2 hcx (by omega)
    rw [hSR_len] at hSR_ε
    have hsub : Sγε ⊆ SR.filter (fun y : ℕ => c (y : ZMod (orderN 5 m q)) = ε) := by
      intro y hy; rw [Finset.mem_filter] at hy ⊢
      exact ⟨(Finset.mem_filter.mp hy.1).1, hy.2⟩
    have := (Finset.card_le_card hsub).trans hSR_ε
    omega
  -- Step 9: For every `x ∈ Sε`, `c x ≠ ε`, so `c x = phiE (x - 1) ∈ {γ, γ2}` and `x - 1 ∈ SR`.
  -- Hence `Sγ2 := SR.filter (phiE = γ2)` has `≥ m - 8 * r - 3` elements!
  let Sεγ2 := Sε.filter (fun x : ℕ => phiE 5 m q c ((x - 1 : ℕ) : ℤ) = γ2)
  have hSε_cover : Sε ⊆ SR.filter (fun x : ℕ => c (x : ZMod (orderN 5 m q)) = γ) ∪ Sεγ2 := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hxB := Finset.mem_Ico.mp hx.1
    have hxpar : x % 2 ≠ i % 2 := by
      intro h; exact hpar_sep (x : ℤ) (((i : ℤ) - 1) + 2 * (m : ℤ)) (by omega) hx.2
    have hcx_ne : c (x : ZMod (orderN 5 m q)) ≠ ε := hno_opp_ε x hx.1 hxpar
    have hopt := two_color_options (le_refl 5) hm2 hq12 hclean (i := x) (by omega)
      (hSR_bound x hx.1)
    rw [hx.2] at hopt
    have hcx_eq : c (x : ZMod (orderN 5 m q)) = phiE 5 m q c ((x : ℤ) - 1) :=
      hopt.resolve_left hcx_ne
    have hsub1 : ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 := by omega
    rw [Finset.mem_union]
    rcases hsame_par_col ((x : ℤ) - 1) (by omega) with hγ | hγ2
    · exact Or.inl (Finset.mem_filter.mpr ⟨hx.1, hcx_eq.trans hγ⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr hx, by rwa [hsub1]⟩)
  have hSεγ2_ge : m - 8 * r - 3 ≤ Sεγ2.card := by
    have h1 := Finset.card_le_card hSε_cover
    have h2 := Finset.card_union_le
      (SR.filter (fun x : ℕ => c (x : ZMod (orderN 5 m q)) = γ)) Sεγ2
    omega
  let Sγ2 := SR.filter (fun x : ℕ => phiE 5 m q c (x : ℤ) = γ2)
  have hSγ2_ge : m - 8 * r - 3 ≤ Sγ2.card := by
    have hsub : Sεγ2.image (fun x : ℕ => x - 1) ⊆ Sγ2 := by
      intro y hy
      rw [Finset.mem_image] at hy
      rcases hy with ⟨x, hx, rfl⟩
      rw [Finset.mem_filter] at hx
      have hx_ε := Finset.mem_filter.mp hx.1
      have hxB := Finset.mem_Ico.mp hx_ε.1
      have hx_ne_im1 : x ≠ i - 1 := by
        intro h; rw [h] at hx_ε
        have : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
        rw [this] at hx_ε
        exact hδ_ne_ε hx_ε.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hx.2⟩
    have hinj : Set.InjOn (fun x : ℕ => x - 1) (Sεγ2 : Set ℕ) := by
      intro x1 hx1 x2 hx2 heq
      dsimp only at heq
      rw [Finset.mem_coe] at hx1 hx2
      have hb1 := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx1).1).1
      have hb2 := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx2).1).1
      omega
    have hcard := Finset.card_image_of_injOn hinj
    have hle := Finset.card_le_card hsub
    omega
  -- Step 10: `Sγ` and `Sγ2` are disjoint subsets of `SR.filter (· % 2 = i % 2)` (size `≤ m`)!
  have hdisj : Disjoint Sγ Sγ2 := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact hγ_ne_γ2 ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hunion_sub : Sγ ∪ Sγ2 ⊆ SR.filter (fun x : ℕ => x % 2 = i % 2) := by
    intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with h1 | h2
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, hSγ_par x h1⟩
    · have h2f := Finset.mem_filter.mp h2
      refine Finset.mem_filter.mpr ⟨h2f.1, ?_⟩
      by_contra hne
      exact hpar_sep (x : ℤ) ((i : ℤ) + 2 * (m : ℤ)) (by omega) h2f.2
  have hpar_le : (SR.filter (fun x : ℕ => x % 2 = i % 2)).card ≤ m := by
    have := card_Ico_parity_le (i - 1) (2 * m) (i % 2)
    rw [hSR_len] at this
    change (SR.filter (fun x : ℕ => x % 2 = i % 2)).card ≤ (2 * m + 1) / 2 at this
    omega
  have hsum_le : Sγ.card + Sγ2.card ≤ m := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card hunion_sub).trans hpar_le
  omega

/-- Lemma 4.3 (Forward Agreement): if `[1, 3 * L]` is clean and `(badEdges G c).card ≤ r`,
then `c i = phiE i` for all `1 ≤ i ≤ (q / 4) * L`. -/
lemma forward_agreement {k r : ℕ} (hk : 5 ≤ k) (hr : 1 ≤ r)
    {c : ZMod (orderN k (mParam k r) (qParam r)) → Fin (k - 1)}
    (hbad : (WS42Common.badEdges (circGraph k (mParam k r) (qParam r) hk
      (by unfold mParam; split_ifs <;> omega)) c).card ≤ r)
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k (mParam k r) →
      ¬ affected (circGraph k (mParam k r) (qParam r) hk
        (by unfold mParam; split_ifs <;> omega)) c (t : ZMod (orderN k (mParam k r) (qParam r))))
    {idx : ℕ} (h1 : 1 ≤ idx) (h2 : idx ≤ (qParam r / 4) * periodL k (mParam k r)) :
    c (idx : ZMod (orderN k (mParam k r) (qParam r))) =
      phiE k (mParam k r) (qParam r) c (idx : ℤ) := by
  induction idx using Nat.strong_induction_on with
  | h n ih =>
    by_cases hle : n ≤ 3 * periodL k (mParam k r)
    · exact (phiE_eq_c_of_clean hk (by unfold mParam; split_ifs <;> omega)
        (by unfold qParam; omega) hclean h1 hle).symm
    · push Not at hle
      by_contra hdev
      have hLpos : 0 < periodL k (mParam k r) :=
        periodL_pos hk (by unfold mParam; split_ifs <;> omega)
      have hmin : ∀ j : ℕ, 1 ≤ j → j ≤ n - 1 →
          c (j : ZMod (orderN k (mParam k r) (qParam r))) =
            phiE k (mParam k r) (qParam r) c (j : ℤ) := fun j hj1 hj2 =>
        ih j (by omega) hj1 (by omega)
      have hn_eq : n - 1 + 1 = n := by omega
      by_cases hk5 : k = 5
      · subst hk5
        exact no_first_deviation_k5 hr hbad hclean (i := n - 1) (by omega) (by omega)
          hmin (by rwa [hn_eq])
      · have hk6 : 6 ≤ k := by omega
        exact no_first_deviation_ge6 hk6 hr hbad hclean (i := n - 1) (by omega) (by omega)
          (hmin (n - 1) (by omega) (le_refl _)) (by rwa [hn_eq])

/-! ## Section 8: Global Periodicity and Main Theorem (`erdos944_k_ge_5`) -/

/-- Any `(k - 1)`-coloring with `≤ r` monochromatic edges is globally `L`-periodic. -/
lemma global_periodic_of_le_r_badEdges {k r : ℕ} (hk : 5 ≤ k) (hr : 1 ≤ r)
    {c : ZMod (orderN k (mParam k r) (qParam r)) → Fin (k - 1)}
    (hbad : (WS42Common.badEdges (circGraph k (mParam k r) (qParam r) hk
      (by unfold mParam; split_ifs <;> omega)) c).card ≤ r)
    (v : ZMod (orderN k (mParam k r) (qParam r))) :
    c (v + (periodL k (mParam k r) : ZMod (orderN k (mParam k r) (qParam r)))) = c v := by
  let m := mParam k r
  let q := qParam r
  have hm1 : 1 ≤ m := by dsimp [m, mParam]; split_ifs <;> omega
  have hLpos : 0 < periodL k m := periodL_pos hk hm1
  obtain ⟨j, hj_lt, hj_clean⟩ := exists_clean_threeL_block hk hm1 hbad v
  let a : ZMod (orderN k m q) := v + (((j + 1) * (3 * periodL k m) : ℕ) : ZMod (orderN k m q))
  let e := reflectIso k m q hk hm1 a
  let c' := c ∘ e
  have hbad' : (WS42Common.badEdges (circGraph k m q hk hm1) c').card ≤ r := by
    rw [card_badEdges_comp_iso e c]; exact hbad
  have hclean' : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q hk hm1) c' (t : ZMod (orderN k m q)) := by
    intro t ht1 ht2
    rw [affected_comp_iso e c]
    have he_eq : e (t : ZMod (orderN k m q)) =
        v + ((j * (3 * periodL k m) + (3 * periodL k m - t) : ℕ) : ZMod (orderN k m q)) := by
      change a - (t : ZMod (orderN k m q)) = _
      dsimp [a]
      have hnat : j * (3 * periodL k m) + (3 * periodL k m - t) + t =
          (j + 1) * (3 * periodL k m) := by
        have : (j + 1) * (3 * periodL k m) = j * (3 * periodL k m) + 3 * periodL k m := by ring
        omega
      have hcast : (((j * (3 * periodL k m) + (3 * periodL k m - t) : ℕ) : ZMod (orderN k m q))) +
          (t : ZMod (orderN k m q)) =
          (((j + 1) * (3 * periodL k m) : ℕ) : ZMod (orderN k m q)) := by
        rw [← Nat.cast_add, hnat]
      linear_combination -hcast
    rw [he_eq]
    exact hj_clean (3 * periodL k m - t) (by omega)
  let xv : ℕ := (j + 1) * (3 * periodL k m)
  have hxv_hi : xv ≤ (q / 4) * periodL k m := by
    have hq4 : q / 4 = 6 * r + 3 := by dsimp [q, qParam]; omega
    rw [hq4]
    have h1 : (j + 1) * (3 * periodL k m) ≤ (2 * r + 1) * (3 * periodL k m) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (2 * r + 1) * (3 * periodL k m) = (6 * r + 3) * periodL k m := by ring
    dsimp [xv]; omega
  have hxv_lo : 3 * periodL k m ≤ xv := by
    have : 1 * (3 * periodL k m) ≤ (j + 1) * (3 * periodL k m) := Nat.mul_le_mul_right _ (by omega)
    dsimp [xv]; omega
  have h1 := forward_agreement hk hr hbad' hclean' (idx := xv) (by omega) hxv_hi
  have h2 := forward_agreement hk hr hbad' hclean' (idx := xv - periodL k m) (by omega)
    (by change xv - periodL k m ≤ (q / 4) * periodL k m; omega)
  have hphi_eq : phiE k m q c' ((xv - periodL k m : ℕ) : ℤ) = phiE k m q c' (xv : ℤ) := by
    have : ((xv - periodL k m : ℕ) : ℤ) = (xv : ℤ) - (periodL k m : ℤ) := by omega
    rw [this]; exact phiE_sub_L c' (xv : ℤ)
  have hc'_eq : c' ((xv - periodL k m : ℕ) : ZMod (orderN k m q)) =
      c' (xv : ZMod (orderN k m q)) := by
    rw [h2, hphi_eq, ← h1]
  have he1 : e (xv : ZMod (orderN k m q)) = v := by
    change a - (xv : ZMod (orderN k m q)) = v
    dsimp [a, xv]; ring
  have he2 : e ((xv - periodL k m : ℕ) : ZMod (orderN k m q)) =
      v + (periodL k m : ZMod (orderN k m q)) := by
    change a - ((xv - periodL k m : ℕ) : ZMod (orderN k m q)) =
      v + (periodL k m : ZMod (orderN k m q))
    rw [Nat.cast_sub (by omega)]
    dsimp [a, xv]; ring
  change c (e ((xv - periodL k m : ℕ) : ZMod (orderN k m q))) =
    c (e (xv : ZMod (orderN k m q))) at hc'_eq
  rwa [he1, he2] at hc'_eq

/-- Every `(k - 1)`-coloring of `circGraph k (mParam k r) (qParam r)` has `> r` bad edges. -/
theorem badEdges_gt_r {k r : ℕ} (hk : 5 ≤ k) (hr : 1 ≤ r)
    (c : ZMod (orderN k (mParam k r) (qParam r)) → Fin (k - 1)) :
    r < (WS42Common.badEdges (circGraph k (mParam k r) (qParam r) hk
      (by unfold mParam; split_ifs <;> omega)) c).card := by
  by_contra hle
  push Not at hle
  let m := mParam k r
  let q := qParam r
  have hm1 : 1 ≤ m := by dsimp [m, mParam]; split_ifs <;> omega
  have hLpos : 0 < periodL k m := periodL_pos hk hm1
  -- Global `L`-periodicity iterated `q` times gives `c (v - 1) = c v` for every vertex `v`.
  have hper := global_periodic_of_le_r_badEdges hk hr hle
  have hiter : ∀ (t : ℕ) (v : ZMod (orderN k m q)),
      c (v + ((t * periodL k m : ℕ) : ZMod (orderN k m q))) = c v := by
    intro t
    induction t with
    | zero => intro v; simp
    | succ t ih =>
      intro v
      have hcast : (((t + 1) * periodL k m : ℕ) : ZMod (orderN k m q)) =
          ((t * periodL k m : ℕ) : ZMod (orderN k m q)) +
            (periodL k m : ZMod (orderN k m q)) := by
        have : (t + 1) * periodL k m = t * periodL k m + periodL k m := by ring
        rw [this, Nat.cast_add]
      rw [hcast, ← add_assoc, hper, ih v]
  have hqL : ((q * periodL k m : ℕ) : ZMod (orderN k m q)) = -1 := by
    have hN : ((q * periodL k m + 1 : ℕ) : ZMod (orderN k m q)) = 0 :=
      ZMod.natCast_self (orderN k m q)
    rw [Nat.cast_add, Nat.cast_one] at hN
    exact eq_neg_of_add_eq_zero_left hN
  have hstep1 : ∀ v : ZMod (orderN k m q), c (v - 1) = c v := by
    intro v
    have := hiter q v
    rw [hqL, ← sub_eq_add_neg] at this
    exact this
  -- Pick a clean vertex `v` from `exists_clean_threeL_block`; its neighbor `v - 1` has color `c v`.
  obtain ⟨j, _, hj_clean⟩ := exists_clean_threeL_block hk hm1 hle 0
  let v : ZMod (orderN k m q) := 0 + ((j * (3 * periodL k m) + 0 : ℕ) : ZMod (orderN k m q))
  have hv_clean : ¬ affected (circGraph k m q hk hm1) c v := hj_clean 0 (by omega)
  have hadj : (circGraph k m q hk hm1).Adj v (v - 1) := by
    change InD k m q (dN (orderN k m q) v (v - 1))
    have hd1 : dN (orderN k m q) v (v - 1) = 1 := by
      have hsh := dN_add_right (orderN k m q) (0 : ZMod (orderN k m q)) (1 : ZMod (orderN k m q))
        (v - 1)
      have h0 : (0 : ZMod (orderN k m q)) + (v - 1) = v - 1 := by ring
      have h1 : (1 : ZMod (orderN k m q)) + (v - 1) = v := by ring
      rw [h0, h1] at hsh
      rw [dN_comm, hsh]
      have hhalf : 1 ≤ orderN k m q / 2 := by
        have : 2 ≤ orderN k m q := by
          unfold orderN; dsimp [q, qParam]; nlinarith only [hLpos]
        omega
      simpa using dN_natCast_of_le (N := orderN k m q) (a := 0) (b := 1) (by omega) (by omega)
    rw [hd1]
    left; exact ⟨by dsimp [m, mParam]; split_ifs <;> omega, by omega⟩
  exact hv_clean ⟨v - 1, hadj, (hstep1 v).symm⟩

/-- Main theorem (WS42 Part C): For all `k ≥ 5` and `r ≥ 1`, there exists a `k`-vertex-critical
graph on a `Type 0` vertex set whose critical edge sets all have cardinality strictly greater
than `r`. -/
theorem erdos944_k_ge_5 (k r : ℕ) (hk : 5 ≤ k) (hr : 1 ≤ r) :
    ∃ (V : Type 0) (G : SimpleGraph V), WS42Common.IsErdos944Prop G k r := by
  have hm2 : 2 ≤ mParam k r := by unfold mParam; split_ifs <;> omega
  refine ⟨ZMod (orderN k (mParam k r) (qParam r)),
    circGraph k (mParam k r) (qParam r) hk (by omega), ?_⟩
  apply WS42Common.isErdos944Prop_of_punctured_and_badEdges _ k r (by omega) hr
  · intro v
    exact circGraph_punctured_colorable hk hm2 v
  · intro c
    exact badEdges_gt_r hk hr c

end WS42KGe5

end

/-! ### Upstream module `Solution.lean` -/

section

universe u

theorem erdos_944 :
    ∀ k ≥ 4, ∀ r ≥ 1, ∃ (V : Type u) (G : SimpleGraph V), G.IsErdos944 k r := by
  intro k hk r hr
  by_cases h4 : k = 4
  · subst h4
    obtain ⟨D⟩ := WS42K4Arith.exists_cyclicData r hr
    obtain ⟨V, G, hG⟩ := WS42K4Graph.erdos944_k4_of_cyclicData r hr D
    exact WS42Common.isErdos944Prop_ulift hG
  · obtain ⟨V, G, hG⟩ := WS42KGe5.erdos944_k_ge_5 k r (by omega) hr
    exact WS42Common.isErdos944Prop_ulift hG

end

#print axioms erdos_944
-- 'Erdos944.erdos_944' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos944
