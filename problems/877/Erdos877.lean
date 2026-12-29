import Mathlib

namespace Erdos877

/-
# Erdős Problem 877

Let $f_m(n)$ count the number of maximal sum-free subsets $A\subseteq\{1,\ldots,n\}$ - that is,
there are no solutions to $a=b+c$ in $A$ and $A$ is maximal with this property. Estimate $f(n)$ - is
it true that $f_m(n)=o(2^{n/2})$?

The answer is **yes**, by Łuczak and Schoen: `erdos_877` shows that $f_m(n) = o(2^{n/2})$.

Formalised in `plby/lean-proofs` (`src/latest/ErdosProblems/Erdos877.lean`), with Codex and GPT-5.6
Sol as formal authors; the 43 modules forming its import closure are flattened here in dependency
order, with the upstream trust-base print lines and trailing `alias` removed. No mathematical
content is changed.

Declarations that `erdos_877` does not depend on have been removed.
-/
/-! ### Upstream module `ErdosProblems/Erdos877/Core.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

/-!
# Erdős Problem 877: finite definitions

This file defines sum-free subsets of the integer interval `[1, n]`, maximality
relative to a finite ambient set, the corresponding finite families and their
cardinalities.  It also records the elementary API used by the counting proof.

The definition of `SumFree` allows the two summands to coincide.
-/

open _root_.Finset

/-- The finite interval `{1, ..., n}`. -/
def interval (n : ℕ) : Finset ℕ :=
  Finset.Icc 1 n

@[simp] theorem mem_interval {n x : ℕ} :
    x ∈ interval n ↔ 1 ≤ x ∧ x ≤ n := by
  simp [interval]

@[simp] theorem interval_card (n : ℕ) :
    (interval n).card = n := by
  simp [interval]

/-- A finite set of natural numbers is sum-free when the sum of any two of its
members is not a member.  There is no distinctness condition on the summands. -/
def SumFree (A : Finset ℕ) : Prop :=
  ∀ ⦃b c : ℕ⦄, b ∈ A → c ∈ A → b + c ∉ A

noncomputable instance instDecidableSumFree (A : Finset ℕ) : Decidable (SumFree A) :=
  Classical.propDecidable _

/-- Sum-freeness is inherited by subsets. -/
protected theorem SumFree.mono {A B : Finset ℕ} (hA : SumFree A) (hBA : B ⊆ A) :
    SumFree B := by
  intro b c hb hc hbc
  exact hA (hBA hb) (hBA hc) (hBA hbc)

/-- Zero cannot belong to a sum-free set. -/
theorem SumFree.zero_not_mem {A : Finset ℕ} (hA : SumFree A) :
    0 ∉ A := by
  intro hzero
  exact (hA hzero hzero) (by simpa using hzero)

/-- `A` is a maximal sum-free subset of the ambient finite set `U`. -/
def MaximalSumFreeIn (U A : Finset ℕ) : Prop :=
  A ⊆ U ∧ SumFree A ∧
    ∀ B : Finset ℕ, B ⊆ U → SumFree B → A ⊆ B → A = B

noncomputable instance instDecidableMaximalSumFreeIn (U A : Finset ℕ) :
    Decidable (MaximalSumFreeIn U A) :=
  Classical.propDecidable _

theorem MaximalSumFreeIn.subset {U A : Finset ℕ} (hA : MaximalSumFreeIn U A) :
    A ⊆ U :=
  hA.1

theorem MaximalSumFreeIn.sumFree {U A : Finset ℕ} (hA : MaximalSumFreeIn U A) :
    SumFree A :=
  hA.2.1

theorem MaximalSumFreeIn.eq_of_subset {U A B : Finset ℕ}
    (hA : MaximalSumFreeIn U A) (hBU : B ⊆ U) (hB : SumFree B)
    (hAB : A ⊆ B) :
    A = B :=
  hA.2.2 B hBU hB hAB

/-- An element is addable to `A` when it is new and adjoining it preserves
sum-freeness. -/
def Addable (A : Finset ℕ) (x : ℕ) : Prop :=
  x ∉ A ∧ SumFree (insert x A)

noncomputable instance instDecidableAddable (A : Finset ℕ) (x : ℕ) :
    Decidable (Addable A x) :=
  Classical.propDecidable _

@[simp] theorem addable_iff {A : Finset ℕ} {x : ℕ} :
    Addable A x ↔ x ∉ A ∧ SumFree (insert x A) :=
  Iff.rfl

theorem Addable.not_mem {A : Finset ℕ} {x : ℕ} (hx : Addable A x) :
    x ∉ A :=
  hx.1

theorem Addable.sumFree_insert {A : Finset ℕ} {x : ℕ} (hx : Addable A x) :
    SumFree (insert x A) :=
  hx.2

theorem MaximalSumFreeIn.not_addable {U A : Finset ℕ}
    (hA : MaximalSumFreeIn U A) {x : ℕ} (hxU : x ∈ U) :
    ¬ Addable A x := by
  intro hx
  have heq : A = insert x A :=
    hA.eq_of_subset (insert_subset hxU hA.subset) hx.sumFree_insert (subset_insert x A)
  exact hx.not_mem (by rw [heq]; exact mem_insert_self x A)

/-- All sum-free subsets of `{1, ..., n}`. -/
noncomputable def sumFreeSets (n : ℕ) : Finset (Finset ℕ) :=
  (interval n).powerset.filter SumFree

/-- All maximal sum-free subsets of `{1, ..., n}`. -/
noncomputable def maximalSumFreeSets (n : ℕ) : Finset (Finset ℕ) :=
  (interval n).powerset.filter (MaximalSumFreeIn (interval n))

@[simp] theorem mem_sumFreeSets {n : ℕ} {A : Finset ℕ} :
    A ∈ sumFreeSets n ↔ A ⊆ interval n ∧ SumFree A := by
  classical
  simp [sumFreeSets]

@[simp] theorem mem_maximalSumFreeSets {n : ℕ} {A : Finset ℕ} :
    A ∈ maximalSumFreeSets n ↔ MaximalSumFreeIn (interval n) A := by
  classical
  constructor
  · intro hA
    exact (Finset.mem_filter.mp hA).2
  · intro hA
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA.subset, hA⟩

/-- The number `f(n)` of all sum-free subsets of `{1, ..., n}`. -/
noncomputable def sumFreeCount (n : ℕ) : ℕ :=
  (sumFreeSets n).card

/-- The number `f_m(n)` of maximal sum-free subsets of `{1, ..., n}`. -/
noncomputable def maximalSumFreeCount (n : ℕ) : ℕ :=
  (maximalSumFreeSets n).card

end

/-! ### Upstream module `ErdosProblems/Erdos877/EnumerationSupersaturation.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Elementary supersaturation for Schur triples

This file develops the finite counting lemma used by the enumeration
argument.  We count triples with two distinct summands; this is the
3-uniform part of the Schur hypergraph.
-/

namespace Enumeration

/-- Unordered representations `x + y = z` in `A`, oriented by `x < y`. -/
noncomputable def pairsAt (A : Finset ℕ) (z : ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter fun p ↦ p.1 < p.2 ∧ p.1 + p.2 = z

/-- All distinct-summand Schur triples, represented by their ordered-smallest
two entries. -/
noncomputable def schurPairs (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter fun p ↦ p.1 < p.2 ∧ p.1 + p.2 ∈ A

@[simp] theorem mem_pairsAt {A : Finset ℕ} {z : ℕ} {p : ℕ × ℕ} :
    p ∈ pairsAt A z ↔ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 ∧ p.1 + p.2 = z := by
  classical
  simp [pairsAt, and_assoc]

@[simp] theorem mem_schurPairs {A : Finset ℕ} {p : ℕ × ℕ} :
    p ∈ schurPairs A ↔
      p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 ∧ p.1 + p.2 ∈ A := by
  classical
  simp [schurPairs, and_assoc]

theorem pairsAt_subset_schurPairs {A : Finset ℕ} {z : ℕ} (hz : z ∈ A) :
    pairsAt A z ⊆ schurPairs A := by
  intro p hp
  rw [mem_pairsAt] at hp
  exact mem_schurPairs.mpr ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2 ▸ hz⟩

theorem pairsAt_disjoint {A : Finset ℕ} {z w : ℕ} (hzw : z ≠ w) :
    Disjoint (pairsAt A z) (pairsAt A w) := by
  rw [Finset.disjoint_left]
  intro p hpz hpw
  exact hzw ((mem_pairsAt.mp hpz).2.2.2.symm.trans (mem_pairsAt.mp hpw).2.2.2)

/-- Entries of `A` strictly below `z`. -/
noncomputable def below (A : Finset ℕ) (z : ℕ) : Finset ℕ :=
  A.filter (fun x ↦ x < z)

/-- Reflection in `z/2` of the entries of `A` below `z`. -/
noncomputable def reflectedBelow (A : Finset ℕ) (z : ℕ) : Finset ℕ :=
  (below A z).image (fun x ↦ z - x)

@[simp] theorem mem_below {A : Finset ℕ} {z x : ℕ} :
    x ∈ below A z ↔ x ∈ A ∧ x < z := by
  classical
  simp [below]

theorem card_reflectedBelow (A : Finset ℕ) (z : ℕ) :
    (reflectedBelow A z).card = (below A z).card := by
  classical
  rw [reflectedBelow, Finset.card_image_iff.mpr]
  intro x hx y hy hxy
  have hxz := (mem_below.mp hx).2.le
  have hyz := (mem_below.mp hy).2.le
  have hcancel : (z - y) + x = (z - y) + y := by
    calc
      (z - y) + x = (z - x) + x :=
        congrArg (fun t ↦ t + x) hxy.symm
      _ = z := Nat.sub_add_cancel hxz
      _ = (z - y) + y := (Nat.sub_add_cancel hyz).symm
  exact Nat.add_left_cancel hcancel

theorem below_subset_range_succ (A : Finset ℕ) (z : ℕ) :
    below A z ⊆ Finset.range (z + 1) := by
  intro x hx
  have hxz : x < z := (mem_below.mp hx).2
  exact Finset.mem_range.mpr (by omega : x < z + 1)

theorem reflectedBelow_subset_range_succ (A : Finset ℕ) (z : ℕ) :
    reflectedBelow A z ⊆ Finset.range (z + 1) := by
  classical
  intro x hx
  rw [reflectedBelow, Finset.mem_image] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact Finset.mem_range.mpr (by omega : z - y < z + 1)

/-- The intersection of a prefix with its reflection has the usual
inclusion--exclusion lower bound. -/
theorem two_mul_card_below_le_add_inter (A : Finset ℕ) (z : ℕ) :
    2 * (below A z).card ≤
      (z + 1) + (below A z ∩ reflectedBelow A z).card := by
  classical
  have hunion : (below A z ∪ reflectedBelow A z).card ≤ z + 1 := by
    simpa using Finset.card_le_card
      (Finset.union_subset (below_subset_range_succ A z)
        (reflectedBelow_subset_range_succ A z))
  have hinc := Finset.card_union_add_card_inter (below A z) (reflectedBelow A z)
  rw [card_reflectedBelow] at hinc
  omega

/-- Endpoints occurring in a family of pairs. -/
noncomputable def pairEndpoints (P : Finset (ℕ × ℕ)) : Finset ℕ :=
  P.biUnion fun p ↦ {p.1, p.2}

theorem card_pairEndpoints_le (P : Finset (ℕ × ℕ)) :
    (pairEndpoints P).card ≤ 2 * P.card := by
  classical
  calc
    (pairEndpoints P).card ≤ ∑ p ∈ P, ({p.1, p.2} : Finset ℕ).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ P, 2 := by
      apply Finset.sum_le_sum
      intro p hp
      exact (Finset.card_insert_le _ _).trans (by simp)
    _ = 2 * P.card := by simp [Nat.mul_comm]

/-- Every reflected-prefix point other than a possible midpoint is an
endpoint of one of the oriented representations of `z`. -/
theorem inter_subset_endpoints_union_midpoint (A : Finset ℕ) (z : ℕ) :
    below A z ∩ reflectedBelow A z ⊆
      pairEndpoints (pairsAt A z) ∪ {z / 2} := by
  classical
  intro x hx
  obtain ⟨hxA, hxz⟩ := mem_below.mp (Finset.mem_inter.mp hx).1
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).2
  have hydata := mem_below.mp hy
  by_cases hxy : x = y
  · rw [Finset.mem_union, Finset.mem_singleton]
    right
    subst x
    have : z = y + y := by omega
    omega
  · rw [Finset.mem_union]
    left
    rw [pairEndpoints, Finset.mem_biUnion]
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · refine ⟨(x, y), mem_pairsAt.mpr ⟨hxA, hydata.1, hlt, ?_⟩, by simp⟩
      omega
    · refine ⟨(y, x), mem_pairsAt.mpr ⟨hydata.1, hxA, hgt, ?_⟩, by simp⟩
      omega

/-- The elementary reflection estimate at a fixed target `z`. -/
theorem two_mul_card_below_le_add_pairsAt (A : Finset ℕ) (z : ℕ) :
    2 * (below A z).card ≤ (z + 1) + (2 * (pairsAt A z).card + 1) := by
  classical
  have hinter : (below A z ∩ reflectedBelow A z).card ≤
      2 * (pairsAt A z).card + 1 := by
    calc
      _ ≤ (pairEndpoints (pairsAt A z) ∪ {z / 2}).card :=
        Finset.card_le_card (inter_subset_endpoints_union_midpoint A z)
      _ ≤ (pairEndpoints (pairsAt A z)).card + ({z / 2} : Finset ℕ).card :=
        Finset.card_union_le _ _
      _ ≤ 2 * (pairsAt A z).card + 1 := by
        simpa using Nat.add_le_add (card_pairEndpoints_le (pairsAt A z))
          (le_refl 1)
  exact (two_mul_card_below_le_add_inter A z).trans
    (Nat.add_le_add_left hinter (z + 1))

/-! ## Passing from one target to a dense set -/

end Enumeration
end

/-! ### Upstream module `ErdosProblems/Erdos565/Hypergraph.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright 2026 The Lean-Proofs Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-!
# Elementary finite hypergraphs

This file supplies the set-system language used in the proof of the exponential
upper bound for induced Ramsey numbers.  A hypergraph is a `Finset` of `Finset`s;
in particular, parallel edges are deliberately excluded.  The definitions here
are finite and computable.  No choice of an ambient vertex set is stored: when a
finite universe is needed, it is supplied by a `Fintype` instance.
-/

namespace Erdos565

/-- A finite simple hypergraph on `V`. -/
abbrev Hypergraph (V : Type*) := Finset (Finset V)

namespace Hypergraph

variable {V W U : Type*}

section Basic

variable [DecidableEq V]

/-- The hypergraph obtained by retaining only edges contained in `X`. -/
def restrict (H : Hypergraph V) (X : Finset V) : Hypergraph V :=
  H.filter fun e => e ⊆ X

@[simp] theorem mem_restrict {H : Hypergraph V} {X e : Finset V} :
    e ∈ H.restrict X ↔ e ∈ H ∧ e ⊆ X := by
  simp [restrict]

theorem restrict_subset (H : Hypergraph V) (X : Finset V) : H.restrict X ⊆ H := by
  intro e he
  exact (mem_restrict.mp he).1

/-- The `k`-uniform layer of a hypergraph. -/
def layer (H : Hypergraph V) (k : ℕ) : Hypergraph V :=
  H.filter fun e => e.card = k

omit [DecidableEq V] in
@[simp] theorem mem_layer {H : Hypergraph V} {k : ℕ} {e : Finset V} :
    e ∈ H.layer k ↔ e ∈ H ∧ e.card = k := by
  simp [layer]

omit [DecidableEq V] in
theorem layer_subset (H : Hypergraph V) (k : ℕ) : H.layer k ⊆ H := by
  classical
  intro e he
  exact (mem_layer.mp he).1

/-- Every edge has exactly `k` vertices. -/
def IsUniform (H : Hypergraph V) (k : ℕ) : Prop :=
  ∀ e ∈ H, e.card = k

omit [DecidableEq V] in
theorem isUniform_iff_layer_eq (H : Hypergraph V) (k : ℕ) :
    H.IsUniform k ↔ H.layer k = H := by
  classical
  constructor
  · intro h
    apply Finset.Subset.antisymm (layer_subset H k)
    intro e he
    exact mem_layer.mpr ⟨he, h e he⟩
  · intro h e he
    have : e ∈ H.layer k := h.symm ▸ he
    exact (mem_layer.mp this).2

/-- Every edge has at most `k` vertices. -/
def IsBounded (H : Hypergraph V) (k : ℕ) : Prop :=
  ∀ e ∈ H, e.card ≤ k

/-- Number of edges containing `S`. -/
def degree (H : Hypergraph V) (S : Finset V) : ℕ :=
  (H.filter fun e => S ⊆ e).card

theorem degree_mono_left {H K : Hypergraph V} (hHK : H ⊆ K) (S : Finset V) :
    H.degree S ≤ K.degree S := by
  apply Finset.card_le_card
  intro e he
  obtain ⟨heH, hSe⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨hHK heH, hSe⟩

theorem degree_anti_right (H : Hypergraph V) {S T : Finset V} (hST : S ⊆ T) :
    H.degree T ≤ H.degree S := by
  apply Finset.card_le_card
  intro e he
  obtain ⟨heH, hTe⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨heH, hST.trans hTe⟩

end Basic

section Links

variable [DecidableEq V]

/-- The (non-strict) link at `S`: remove `S` from every edge containing it. -/
def link (H : Hypergraph V) (S : Finset V) : Hypergraph V :=
  (H.filter fun e => S ⊆ e).image fun e => e \ S

@[simp] theorem mem_link {H : Hypergraph V} {S t : Finset V} :
    t ∈ H.link S ↔ ∃ e ∈ H, S ⊆ e ∧ e \ S = t := by
  simp [link, and_assoc]

/-- The strict link omits the empty remainder, equivalently edges equal to `S`. -/
def strictLink (H : Hypergraph V) (S : Finset V) : Hypergraph V :=
  (H.link S).erase ∅

@[simp] theorem mem_strictLink {H : Hypergraph V} {S t : Finset V} :
    t ∈ H.strictLink S ↔ t ≠ ∅ ∧ ∃ e ∈ H, S ⊆ e ∧ e \ S = t := by
  simp [strictLink, and_left_comm]

theorem strictLink_subset_link (H : Hypergraph V) (S : Finset V) :
    H.strictLink S ⊆ H.link S := by
  exact Finset.erase_subset _ _

theorem link_edge_disjoint {H : Hypergraph V} {S t : Finset V} (ht : t ∈ H.link S) :
    Disjoint t S := by
  obtain ⟨e, he, hSe, rfl⟩ := mem_link.mp ht
  exact Finset.disjoint_sdiff.symm

end Links

section Closures

variable [Fintype V] [DecidableEq V]

/-- All vertex sets which contain an edge of `H`. -/
def upClosure (H : Hypergraph V) : Hypergraph V :=
  Finset.univ.powerset.filter fun S => ∃ e ∈ H, e ⊆ S

@[simp] theorem mem_upClosure {H : Hypergraph V} {S : Finset V} :
    S ∈ H.upClosure ↔ ∃ e ∈ H, e ⊆ S := by
  simp [upClosure]

end Closures

section CoverAndIndependence

variable [DecidableEq V]

/-- `C` covers `H` if every edge of `H` contains some member of `C`. -/
def Covers (C H : Hypergraph V) : Prop :=
  ∀ e ∈ H, ∃ c ∈ C, c ⊆ e

/-- A set is independent when it contains no edge. -/
def IsIndependent (H : Hypergraph V) (A : Finset V) : Prop :=
  ∀ e ∈ H, ¬ e ⊆ A

end CoverAndIndependence

section Weights

variable [DecidableEq V]

/-- Sum an arbitrary edge weight over a hypergraph. -/
def weight {R : Type*} [AddCommMonoid R] (H : Hypergraph V) (w : Finset V → R) : R :=
  ∑ e ∈ H, w e

omit [DecidableEq V] in
@[simp] theorem weight_empty {R : Type*} [AddCommMonoid R] (w : Finset V → R) :
    weight (∅ : Hypergraph V) w = 0 := by
  simp [weight]

theorem weight_union {R : Type*} [AddCommMonoid R] {H K : Hypergraph V}
    (hdis : Disjoint H K) (w : Finset V → R) :
    (H ∪ K).weight w = H.weight w + K.weight w := by
  simp [weight, Finset.sum_union hdis]

theorem weight_sdiff_add_weight_inter {R : Type*} [AddCommMonoid R]
    (H K : Hypergraph V) (w : Finset V → R) :
    (H \ K).weight w + (H ∩ K).weight w = H.weight w := by
  rw [← weight_union]
  · congr
    exact Finset.sdiff_union_inter H K
  · exact Finset.disjoint_sdiff_inter H K

omit [DecidableEq V] in
theorem weight_nonneg (H : Hypergraph V) {w : Finset V → ℝ}
    (hw : ∀ e ∈ H, 0 ≤ w e) : 0 ≤ H.weight w := by
  exact Finset.sum_nonneg hw

omit [DecidableEq V] in
theorem weight_mono {H K : Hypergraph V} (hHK : H ⊆ K) {w : Finset V → ℝ}
    (hw : ∀ e ∈ K, 0 ≤ w e) : H.weight w ≤ K.weight w := by
  exact Finset.sum_le_sum_of_subset_of_nonneg hHK (fun e heK _ => hw e heK)

/-- The standard `p`-weight `∑ₑ p ^ |e|`. -/
def pWeight (H : Hypergraph V) (p : ℝ) : ℝ :=
  H.weight fun e => p ^ e.card

omit [DecidableEq V] in
@[simp] theorem pWeight_empty (p : ℝ) : pWeight (∅ : Hypergraph V) p = 0 := by
  classical
  simp [pWeight]

omit [DecidableEq V] in
theorem pWeight_nonneg (H : Hypergraph V) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ H.pWeight p := by
  classical
  exact H.weight_nonneg fun e _ => pow_nonneg hp _

omit [DecidableEq V] in
theorem pWeight_mono {H K : Hypergraph V} (hHK : H ⊆ K) {p : ℝ} (hp : 0 ≤ p) :
    H.pWeight p ≤ K.pWeight p := by
  classical
  exact weight_mono hHK (fun e _ => pow_nonneg hp e.card)

omit [DecidableEq V] in
theorem pWeight_layer (H : Hypergraph V) (p : ℝ) (k : ℕ) :
    (H.layer k).pWeight p = (H.layer k).card * p ^ k := by
  classical
  rw [pWeight, weight]
  calc
    ∑ e ∈ H.layer k, p ^ e.card = ∑ _e ∈ H.layer k, p ^ k := by
      apply Finset.sum_congr rfl
      intro e he
      rw [(mem_layer.mp he).2]
    _ = (H.layer k).card * p ^ k := by simp

end Weights

end Hypergraph

end Erdos565

end

/-! ### Upstream module `ErdosProblems/Erdos877/SchurHypergraph.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# The finite Schur hypergraph

The vertex `v : Fin n` represents the positive integer `v + 1`.  The edges of
`schurHypergraph n` are the three-element sets `{x,y,z}` with distinct
summands and `x+y=z`.  This is the uniform part of the Schur equation; a
genuinely sum-free set is therefore an independent set in this hypergraph.
-/

namespace Enumeration

open Erdos565

/-- The positive integer represented by a vertex of the Schur hypergraph. -/
def vertexNat {n : ℕ} (v : Fin n) : ℕ := v.1 + 1

@[simp] theorem vertexNat_pos {n : ℕ} (v : Fin n) : 0 < vertexNat v := by
  simp [vertexNat]

theorem vertexNat_le {n : ℕ} (v : Fin n) : vertexNat v ≤ n := by
  simp only [vertexNat]
  omega

theorem vertexNat_injective {n : ℕ} : Function.Injective (@vertexNat n) := by
  intro v w h
  apply Fin.ext
  simp only [vertexNat] at h
  omega

/-- Encode the members of `A ∩ {1,...,n}` as vertices. -/
def verticesOf (n : ℕ) (A : Finset ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ vertexNat v ∈ A

@[simp] theorem mem_verticesOf {n : ℕ} {A : Finset ℕ} {v : Fin n} :
    v ∈ verticesOf n A ↔ vertexNat v ∈ A := by
  simp [verticesOf]

/-- Decode a set of vertices as positive integers. -/
def naturalsOf {n : ℕ} (I : Finset (Fin n)) : Finset ℕ :=
  I.image vertexNat

@[simp] theorem mem_naturalsOf {n : ℕ} {I : Finset (Fin n)} {x : ℕ} :
    x ∈ naturalsOf I ↔ ∃ v ∈ I, vertexNat v = x := by
  simp [naturalsOf]

theorem naturalsOf_subset_interval {n : ℕ} (I : Finset (Fin n)) :
    naturalsOf I ⊆ interval n := by
  intro x hx
  obtain ⟨v, hv, rfl⟩ := mem_naturalsOf.mp hx
  exact mem_interval.mpr ⟨vertexNat_pos v, vertexNat_le v⟩

@[simp] theorem verticesOf_naturalsOf {n : ℕ} (I : Finset (Fin n)) :
    verticesOf n (naturalsOf I) = I := by
  ext v
  simp only [mem_verticesOf, mem_naturalsOf]
  constructor
  · rintro ⟨w, hw, h⟩
    exact vertexNat_injective h ▸ hw
  · intro hv
    exact ⟨v, hv, rfl⟩

theorem naturalsOf_verticesOf {n : ℕ} {A : Finset ℕ}
    (hA : A ⊆ interval n) :
    naturalsOf (verticesOf n A) = A := by
  ext x
  constructor
  · rintro hx
    obtain ⟨v, hv, rfl⟩ := mem_naturalsOf.mp hx
    exact mem_verticesOf.mp hv
  · intro hx
    have hxi := mem_interval.mp (hA hx)
    let v : Fin n := ⟨x - 1, by omega⟩
    have hvx : vertexNat v = x := by
      simp only [vertexNat, v]
      omega
    exact mem_naturalsOf.mpr ⟨v, mem_verticesOf.mpr (hvx ▸ hx), hvx⟩

/-- Three distinct represented integers satisfying the Schur equation. -/
def IsSchurEdge {n : ℕ} (e : Finset (Fin n)) : Prop :=
  ∃ x ∈ e, ∃ y ∈ e, ∃ z ∈ e,
    x ≠ y ∧ vertexNat x + vertexNat y = vertexNat z

noncomputable instance {n : ℕ} (e : Finset (Fin n)) : Decidable (IsSchurEdge e) :=
  Classical.propDecidable _

/-- The `3`-uniform hypergraph of distinct-summand Schur triples in
`{1,...,n}`. -/
noncomputable def schurHypergraph (n : ℕ) : Erdos565.Hypergraph (Fin n) :=
  (Finset.univ.powersetCard 3).filter IsSchurEdge

@[simp] theorem mem_schurHypergraph {n : ℕ} {e : Finset (Fin n)} :
    e ∈ schurHypergraph n ↔ e.card = 3 ∧ IsSchurEdge e := by
  classical
  simp [schurHypergraph]

theorem schurHypergraph_isUniform (n : ℕ) :
    (schurHypergraph n).IsUniform 3 := by
  intro e he
  exact (mem_schurHypergraph.mp he).1

/-- The three witnesses of a Schur edge exhaust it. -/
theorem schurEdge_eq_triple {n : ℕ} {e : Finset (Fin n)} {x y z : Fin n}
    (hecard : e.card = 3) (hx : x ∈ e) (hy : y ∈ e) (hz : z ∈ e)
    (hxy : x ≠ y) (heq : vertexNat x + vertexNat y = vertexNat z) :
    e = {x, y, z} := by
  have hxz : x ≠ z := by
    intro h
    subst z
    have := vertexNat_pos y
    omega
  have hyz : y ≠ z := by
    intro h
    subst z
    have := vertexNat_pos x
    omega
  have hsub : ({x, y, z} : Finset (Fin n)) ⊆ e := by
    simp [Finset.insert_subset_iff, hx, hy, hz]
  exact (Finset.eq_of_subset_of_card_le hsub (by simp [hecard, hxy, hxz, hyz])).symm

/-- The edge canonically determined by an ordered integer pair. -/
def pairEdge (n : ℕ) (p : ℕ × ℕ) : Finset (Fin n) :=
  verticesOf n {p.1, p.2, p.1 + p.2}

theorem pairEdge_mem_restrict {n : ℕ} {I : Finset (Fin n)} {p : ℕ × ℕ}
    (hp : p ∈ schurPairs (naturalsOf I)) :
    pairEdge n p ∈ (schurHypergraph n).restrict I := by
  classical
  have hp' := mem_schurPairs.mp hp
  rcases hp' with ⟨hp1I, hp2I, hp12, hpSumI⟩
  obtain ⟨x, hxI, hx⟩ := mem_naturalsOf.mp hp1I
  obtain ⟨y, hyI, hy⟩ := mem_naturalsOf.mp hp2I
  obtain ⟨z, hzI, hz⟩ := mem_naturalsOf.mp hpSumI
  have hxyz : vertexNat x + vertexNat y = vertexNat z := by
    omega
  have hxy : x ≠ y := by
    intro h
    subst y
    rw [← hx, ← hy] at hp12
    omega
  have hxmem : x ∈ pairEdge n p := by
    rw [pairEdge, mem_verticesOf, hx]
    simp
  have hymem : y ∈ pairEdge n p := by
    rw [pairEdge, mem_verticesOf, hy]
    simp
  have hzmem : z ∈ pairEdge n p := by
    rw [pairEdge, mem_verticesOf, hz]
    simp
  have hxz : x ≠ z := by
    intro h
    have hv := congrArg vertexNat h
    have := vertexNat_pos y
    omega
  have hyz : y ≠ z := by
    intro h
    have hv := congrArg vertexNat h
    have := vertexNat_pos x
    omega
  have hcard : (pairEdge n p).card = 3 := by
    have heqset : pairEdge n p = {x, y, z} := by
      ext w
      simp only [pairEdge, mem_verticesOf, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hw
        rcases hw with hw | hw | hw
        · left
          exact vertexNat_injective (hw.trans hx.symm)
        · right; left
          exact vertexNat_injective (hw.trans hy.symm)
        · right; right
          exact vertexNat_injective (hw.trans hz.symm)
      · intro hw
        rcases hw with hw | hw | hw
        · exact hw ▸ Or.inl hx
        · exact hw ▸ Or.inr (Or.inl hy)
        · exact hw ▸ Or.inr (Or.inr hz)
    rw [heqset]
    simp [hxy, hxz, hyz]
  apply Erdos565.Hypergraph.mem_restrict.mpr
  refine ⟨mem_schurHypergraph.mpr ⟨hcard, ?_⟩, ?_⟩
  · exact ⟨x, hxmem, y, hymem, z, hzmem, hxy, hxyz⟩
  · intro w hw
    rw [pairEdge, mem_verticesOf] at hw
    have hw' : vertexNat w = p.1 ∨ vertexNat w = p.2 ∨
        vertexNat w = p.1 + p.2 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hw
    rcases hw' with hw | hw | hw
    · have hwx : w = x := vertexNat_injective (hw.trans hx.symm)
      exact hwx ▸ hxI
    · have hwy : w = y := vertexNat_injective (hw.trans hy.symm)
      exact hwy ▸ hyI
    · have hwz : w = z := vertexNat_injective (hw.trans hz.symm)
      exact hwz ▸ hzI

theorem pairEdge_surjOn_restrict (n : ℕ) (I : Finset (Fin n)) :
    Set.SurjOn (pairEdge n) (schurPairs (naturalsOf I))
      ((schurHypergraph n).restrict I) := by
  intro e he
  have heH := (Erdos565.Hypergraph.mem_restrict.mp he).1
  obtain ⟨x, hx, y, hy, z, hz, hxy, heq⟩ := (mem_schurHypergraph.mp heH).2
  have hecard := (mem_schurHypergraph.mp heH).1
  have heqtriple := schurEdge_eq_triple hecard hx hy hz hxy heq
  have heI := (Erdos565.Hypergraph.mem_restrict.mp he).2
  have hxI : x ∈ I := heI hx
  have hyI : y ∈ I := heI hy
  have hzI : z ∈ I := heI hz
  by_cases hlt : vertexNat x < vertexNat y
  · refine ⟨(vertexNat x, vertexNat y), ?_, ?_⟩
    · exact mem_schurPairs.mpr
        ⟨mem_naturalsOf.mpr ⟨x, hxI, rfl⟩,
          mem_naturalsOf.mpr ⟨y, hyI, rfl⟩, hlt,
          heq ▸ mem_naturalsOf.mpr ⟨z, hzI, rfl⟩⟩
    · rw [pairEdge, heq]
      calc
        verticesOf n {vertexNat x, vertexNat y, vertexNat z} =
            verticesOf n (naturalsOf ({x, y, z} : Finset (Fin n))) := by
              congr 1
              ext a
              simp [naturalsOf]
        _ = {x, y, z} := verticesOf_naturalsOf _
        _ = e := heqtriple.symm
  · have hgt : vertexNat y < vertexNat x := by
      have hne : vertexNat x ≠ vertexNat y := fun h ↦ hxy (vertexNat_injective h)
      omega
    refine ⟨(vertexNat y, vertexNat x), ?_, ?_⟩
    · exact mem_schurPairs.mpr
        ⟨mem_naturalsOf.mpr ⟨y, hyI, rfl⟩,
          mem_naturalsOf.mpr ⟨x, hxI, rfl⟩, hgt,
          (by rw [Nat.add_comm, heq]; exact mem_naturalsOf.mpr ⟨z, hzI, rfl⟩)⟩
    · rw [pairEdge, Nat.add_comm, heq]
      calc
        verticesOf n {vertexNat y, vertexNat x, vertexNat z} =
            verticesOf n (naturalsOf ({x, y, z} : Finset (Fin n))) := by
              congr 1
              ext a
              simp [naturalsOf, or_left_comm]
        _ = {x, y, z} := verticesOf_naturalsOf _
        _ = e := heqtriple.symm

/-- Distinct-summand Schur pairs cover all edges in a restriction. -/
theorem card_schurHypergraph_restrict_le_card_schurPairs
    (n : ℕ) (I : Finset (Fin n)) :
    ((schurHypergraph n).restrict I).card ≤
      (schurPairs (naturalsOf I)).card := by
  classical
  exact Finset.card_le_card_of_surjOn (pairEdge n)
    (pairEdge_surjOn_restrict n I)

theorem pairEdge_injOn_schurPairs (n : ℕ) (I : Finset (Fin n)) :
    Set.InjOn (pairEdge n) (schurPairs (naturalsOf I)) := by
  intro p hp q hq hpq
  have hp' := mem_schurPairs.mp hp
  have hq' := mem_schurPairs.mp hq
  have hp1pos : 0 < p.1 :=
    (mem_interval.mp (naturalsOf_subset_interval I hp'.1)).1
  have hp2pos : 0 < p.2 :=
    (mem_interval.mp (naturalsOf_subset_interval I hp'.2.1)).1
  have hq1pos : 0 < q.1 :=
    (mem_interval.mp (naturalsOf_subset_interval I hq'.1)).1
  have hq2pos : 0 < q.2 :=
    (mem_interval.mp (naturalsOf_subset_interval I hq'.2.1)).1
  have hpSub : ({p.1, p.2, p.1 + p.2} : Finset ℕ) ⊆ interval n := by
    intro a ha
    have ha' : a = p.1 ∨ a = p.2 ∨ a = p.1 + p.2 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using ha
    rcases ha' with rfl | rfl | rfl
    · exact naturalsOf_subset_interval I hp'.1
    · exact naturalsOf_subset_interval I hp'.2.1
    · exact naturalsOf_subset_interval I hp'.2.2.2
  have hqSub : ({q.1, q.2, q.1 + q.2} : Finset ℕ) ⊆ interval n := by
    intro a ha
    have ha' : a = q.1 ∨ a = q.2 ∨ a = q.1 + q.2 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using ha
    rcases ha' with rfl | rfl | rfl
    · exact naturalsOf_subset_interval I hq'.1
    · exact naturalsOf_subset_interval I hq'.2.1
    · exact naturalsOf_subset_interval I hq'.2.2.2
  have hsets : ({p.1, p.2, p.1 + p.2} : Finset ℕ) =
      {q.1, q.2, q.1 + q.2} := by
    calc
      _ = naturalsOf (pairEdge n p) := (naturalsOf_verticesOf hpSub).symm
      _ = naturalsOf (pairEdge n q) := congrArg naturalsOf hpq
      _ = _ := naturalsOf_verticesOf hqSub
  have hpSumMem : p.1 + p.2 = q.1 ∨ p.1 + p.2 = q.2 ∨
      p.1 + p.2 = q.1 + q.2 := by
    have : p.1 + p.2 ∈ ({q.1, q.2, q.1 + q.2} : Finset ℕ) := by
      rw [← hsets]
      simp
    simpa only [Finset.mem_insert, Finset.mem_singleton] using this
  have hqSumMem : q.1 + q.2 = p.1 ∨ q.1 + q.2 = p.2 ∨
      q.1 + q.2 = p.1 + p.2 := by
    have : q.1 + q.2 ∈ ({p.1, p.2, p.1 + p.2} : Finset ℕ) := by
      rw [hsets]
      simp
    simpa only [Finset.mem_insert, Finset.mem_singleton] using this
  have hsum : p.1 + p.2 = q.1 + q.2 := by
    rcases hpSumMem with h | h | h <;>
      rcases hqSumMem with h' | h' | h' <;> omega
  have hp1Mem : p.1 = q.1 ∨ p.1 = q.2 ∨ p.1 = q.1 + q.2 := by
    have : p.1 ∈ ({q.1, q.2, q.1 + q.2} : Finset ℕ) := by
      rw [← hsets]
      simp
    simpa only [Finset.mem_insert, Finset.mem_singleton] using this
  have hp2Mem : p.2 = q.1 ∨ p.2 = q.2 ∨ p.2 = q.1 + q.2 := by
    have : p.2 ∈ ({q.1, q.2, q.1 + q.2} : Finset ℕ) := by
      rw [← hsets]
      simp
    simpa only [Finset.mem_insert, Finset.mem_singleton] using this
  have hfirst : p.1 = q.1 := by
    rcases hp1Mem with h | h | h <;>
      rcases hp2Mem with h' | h' | h' <;> omega
  apply Prod.ext
  · exact hfirst
  · omega

/-- The oriented pair parametrization is in fact a bijection. -/
theorem card_schurPairs_eq_card_schurHypergraph_restrict
    (n : ℕ) (I : Finset (Fin n)) :
    (schurPairs (naturalsOf I)).card =
      ((schurHypergraph n).restrict I).card := by
  apply Nat.le_antisymm
  · exact Finset.card_le_card_of_injOn (pairEdge n)
      (fun _ hp ↦ pairEdge_mem_restrict hp) (pairEdge_injOn_schurPairs n I)
  · exact card_schurHypergraph_restrict_le_card_schurPairs n I

/-- The at most three arithmetic values which can complete a prescribed pair
of vertices to a Schur triple. -/
def completionCandidates {n : ℕ} (a b : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun w ↦
    vertexNat w ∈
      ({vertexNat a + vertexNat b, vertexNat a - vertexNat b,
        vertexNat b - vertexNat a} : Finset ℕ)

@[simp] theorem mem_completionCandidates {n : ℕ} {a b w : Fin n} :
    w ∈ completionCandidates a b ↔
      vertexNat w = vertexNat a + vertexNat b ∨
      vertexNat w = vertexNat a - vertexNat b ∨
      vertexNat w = vertexNat b - vertexNat a := by
  simp [completionCandidates]

theorem card_completionCandidates_le_three {n : ℕ} (a b : Fin n) :
    (completionCandidates a b).card ≤ 3 := by
  classical
  have himage : (completionCandidates a b).image vertexNat ⊆
      ({vertexNat a + vertexNat b, vertexNat a - vertexNat b,
        vertexNat b - vertexNat a} : Finset ℕ) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact (Finset.mem_filter.mp hw).2
  calc
    (completionCandidates a b).card =
        ((completionCandidates a b).image vertexNat).card :=
      (Finset.card_image_iff.mpr vertexNat_injective.injOn).symm
    _ ≤ ({vertexNat a + vertexNat b, vertexNat a - vertexNat b,
          vertexNat b - vertexNat a} : Finset ℕ).card :=
      Finset.card_le_card himage
    _ ≤ 3 := by
      have h₁ := Finset.card_insert_le (vertexNat a + vertexNat b)
        ({vertexNat a - vertexNat b, vertexNat b - vertexNat a} : Finset ℕ)
      have h₂ := Finset.card_insert_le (vertexNat a - vertexNat b)
        ({vertexNat b - vertexNat a} : Finset ℕ)
      simp only [Finset.card_singleton] at h₁ h₂
      omega

theorem schurHypergraph_degree_pair_le_three {n : ℕ} {a b : Fin n}
    (hab : a ≠ b) :
    (schurHypergraph n).degree {a, b} ≤ 3 := by
  classical
  have hedgeSubset :
      (schurHypergraph n).filter (fun e ↦ ({a, b} : Finset (Fin n)) ⊆ e) ⊆
        (completionCandidates a b).image (fun w ↦ insert w {a, b}) := by
    intro e he
    have heH := (Finset.mem_filter.mp he).1
    have habE := (Finset.mem_filter.mp he).2
    have hecard := (mem_schurHypergraph.mp heH).1
    have hdiff : (e \ {a, b}).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hesub : e ⊆ {a, b} := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have := Finset.card_le_card hesub
      simp [hecard, hab] at this
    obtain ⟨w, hw⟩ := hdiff
    have hwE : w ∈ e := (Finset.mem_sdiff.mp hw).1
    have hwab : w ∉ ({a, b} : Finset (Fin n)) := (Finset.mem_sdiff.mp hw).2
    have hwneA : w ≠ a := by
      intro h
      apply hwab
      simp [h]
    have hwneB : w ≠ b := by
      intro h
      apply hwab
      simp [h]
    have hinsertSub : insert w {a, b} ⊆ e := by
      simpa [Finset.insert_subset_iff, hwE] using habE
    have hinsertCard : ({w, a, b} : Finset (Fin n)).card = 3 := by
      simp [hab, hwneA, hwneB]
    have hcardle : e.card ≤ ({w, a, b} : Finset (Fin n)).card := by
      rw [hecard, hinsertCard]
    have heq : e = insert w {a, b} :=
      (Finset.eq_of_subset_of_card_le hinsertSub hcardle).symm
    obtain ⟨x, hx, y, hy, z, hz, hxy, hsum⟩ := (mem_schurHypergraph.mp heH).2
    have hx' : x ∈ insert w {a, b} := heq ▸ hx
    have hy' : y ∈ insert w {a, b} := heq ▸ hy
    have hz' : z ∈ insert w {a, b} := heq ▸ hz
    have hxv : vertexNat x = vertexNat w ∨ vertexNat x = vertexNat a ∨
        vertexNat x = vertexNat b := by
      have h : x = w ∨ x = a ∨ x = b := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hx'
      rcases h with h | h | h
      · exact Or.inl (congrArg vertexNat h)
      · exact Or.inr (Or.inl (congrArg vertexNat h))
      · exact Or.inr (Or.inr (congrArg vertexNat h))
    have hyv : vertexNat y = vertexNat w ∨ vertexNat y = vertexNat a ∨
        vertexNat y = vertexNat b := by
      have h : y = w ∨ y = a ∨ y = b := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hy'
      rcases h with h | h | h
      · exact Or.inl (congrArg vertexNat h)
      · exact Or.inr (Or.inl (congrArg vertexNat h))
      · exact Or.inr (Or.inr (congrArg vertexNat h))
    have hzv : vertexNat z = vertexNat w ∨ vertexNat z = vertexNat a ∨
        vertexNat z = vertexNat b := by
      have h : z = w ∨ z = a ∨ z = b := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hz'
      rcases h with h | h | h
      · exact Or.inl (congrArg vertexNat h)
      · exact Or.inr (Or.inl (congrArg vertexNat h))
      · exact Or.inr (Or.inr (congrArg vertexNat h))
    have hxyv : vertexNat x ≠ vertexNat y := by
      intro h
      exact hxy (vertexNat_injective h)
    have hwpos := vertexNat_pos w
    have hap := vertexNat_pos a
    have hbp := vertexNat_pos b
    have hwcand : w ∈ completionCandidates a b := by
      rw [mem_completionCandidates]
      rcases hxv with h | h | h <;>
        rcases hyv with h' | h' | h' <;>
          rcases hzv with h'' | h'' | h'' <;> omega
    exact Finset.mem_image.mpr ⟨w, hwcand, heq.symm⟩
  rw [Erdos565.Hypergraph.degree]
  calc
    _ ≤ ((completionCandidates a b).image (fun w ↦ insert w {a, b})).card :=
      Finset.card_le_card hedgeSubset
    _ ≤ (completionCandidates a b).card := Finset.card_image_le
    _ ≤ 3 := card_completionCandidates_le_three a b

/-- Every set of at least two vertices has uniformly bounded codegree.  The
constant `6` is the convenient bound consumed by the container estimate (the
proof actually gives `3`). -/
theorem schurHypergraph_degree_le_six (n : ℕ) (c : Finset (Fin n))
    (hc : 2 ≤ c.card) :
    (schurHypergraph n).degree c ≤ 6 := by
  have hc' : 1 < c.card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hc'
  calc
    (schurHypergraph n).degree c ≤ (schurHypergraph n).degree {a, b} :=
      Erdos565.Hypergraph.degree_anti_right (schurHypergraph n) (by
        intro x hx
        have hx' : x = a ∨ x = b := by
          simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
        rcases hx' with rfl | rfl
        · exact ha
        · exact hb)
    _ ≤ 3 := schurHypergraph_degree_pair_le_three hab
    _ ≤ 6 := by omega

/-- A sum-free subset of the interval encodes to an independent vertex set. -/
theorem sumFree_independent_verticesOf {n : ℕ} {A : Finset ℕ}
    (hA : SumFree A) :
    (schurHypergraph n).IsIndependent (verticesOf n A) := by
  intro e he heA
  obtain ⟨x, hx, y, hy, z, hz, hxy, heq⟩ := (mem_schurHypergraph.mp he).2
  have hxA : vertexNat x ∈ A := mem_verticesOf.mp (heA hx)
  have hyA : vertexNat y ∈ A := mem_verticesOf.mp (heA hy)
  have hzA : vertexNat z ∈ A := mem_verticesOf.mp (heA hz)
  exact hA hxA hyA (heq ▸ hzA)

end Enumeration
end

/-! ### Upstream module `ErdosProblems/Erdos565/FiniteAnalysis.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Finite analytic inequalities for Erdős problem 565

This file collects the elementary finite inequalities used by the container
and Janson parts of the induced-Ramsey argument.  In particular, all weighted
sums below are honest `Finset` sums; no measure-theoretic or asymptotic
machinery is hidden in the statements.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos565/ContainerFuel.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright 2026 The Lean-Proofs Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-!
# Fuel for finite container algorithms

Container algorithms repeatedly replace a hypergraph by one whose generated
up-set is strictly larger.  This file packages the elementary termination
argument independently of the particular choice of the next round.

The main theorem, `terminal_run_upClosure`, applies to an arbitrary state type.
The state need not itself be finite: it is enough to attach a hypergraph on a
fixed finite vertex type to every state.  Since an up-set is a subfamily of the
`2 ^ |V|` subsets of `V`, no execution can make more than that many strict
increases without reaching a terminal state.
-/

namespace Erdos565
namespace ContainerFuel

/-- Run `next` until `terminal` becomes true, or until the supplied fuel is
exhausted.  A terminal state is fixed rather than updated. -/
def run {State : Type*} (terminal : State → Prop) [DecidablePred terminal]
    (next : State → State) : ℕ → State → State
  | 0, state => state
  | fuel + 1, state =>
      if terminal state then state else run terminal next fuel (next state)

@[simp] theorem run_zero {State : Type*} (terminal : State → Prop)
    [DecidablePred terminal] (next : State → State) (state : State) :
    run terminal next 0 state = state := rfl

@[simp] theorem run_succ_of_terminal {State : Type*} (terminal : State → Prop)
    [DecidablePred terminal] (next : State → State) {fuel : ℕ} {state : State}
    (hstate : terminal state) :
    run terminal next (fuel + 1) state = state := by
  simp [run, hstate]

@[simp] theorem run_succ_of_not_terminal {State : Type*} (terminal : State → Prop)
    [DecidablePred terminal] (next : State → State) {fuel : ℕ} {state : State}
    (hstate : ¬ terminal state) :
    run terminal next (fuel + 1) state = run terminal next fuel (next state) := by
  simp [run, hstate]

/-- If the final state of a run of length `fuel` is still nonterminal, then a
natural-valued rank which strictly increases at every nonterminal step has
increased by at least `fuel`.

This formulation is useful because it neither assumes that the state space is
finite nor records an execution trace. -/
theorem rank_add_fuel_le_of_not_terminal_run {State : Type*}
    (terminal : State → Prop) [DecidablePred terminal] (next : State → State)
    (rank : State → ℕ)
    (rank_strict : ∀ state, ¬ terminal state → rank state < rank (next state)) :
    ∀ {fuel : ℕ} {state : State},
      ¬ terminal (run terminal next fuel state) →
        rank state + fuel ≤ rank (run terminal next fuel state) := by
  intro fuel
  induction fuel with
  | zero =>
      intro state _
      simp
  | succ fuel ih =>
      intro state hfinal
      by_cases hstate : terminal state
      · rw [run_succ_of_terminal terminal next hstate] at hfinal
        exact False.elim (hfinal hstate)
      · rw [run_succ_of_not_terminal terminal next hstate] at hfinal ⊢
        have hstep := rank_strict state hstate
        have htail := ih hfinal
        omega

/-- A strictly increasing bounded natural rank forces `run` to terminate after
`bound + 1` rounds.  The extra one makes the statement independent of the
initial rank (which may be zero). -/
theorem terminal_run_of_strict_bounded_rank {State : Type*}
    (terminal : State → Prop) [DecidablePred terminal] (next : State → State)
    (rank : State → ℕ) (bound : ℕ)
    (rank_le : ∀ state, rank state ≤ bound)
    (rank_strict : ∀ state, ¬ terminal state → rank state < rank (next state))
    (state : State) : terminal (run terminal next (bound + 1) state) := by
  by_contra hfinal
  have hgrowth := rank_add_fuel_le_of_not_terminal_run terminal next rank
    rank_strict hfinal
  have hbound := rank_le (run terminal next (bound + 1) state)
  omega

end ContainerFuel
end Erdos565

end

/-! ### Upstream module `ErdosProblems/Erdos565/ContainerInvariants.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright 2026 The Lean-Proofs Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-!
# Structural invariants for the Campos--Samotij update

The deterministic container algorithm repeatedly replaces a finite family
`H` by

`(H \ F.upClosure) ∪ F`.

Thus all old edges containing a new edge are deleted before the new family is
inserted.  This file proves the finite structural facts used by the algorithm:
the generated up-set grows, antichains and input-independence are preserved,
and the link of a uniform layer has the expected rank.  No quantitative weight
assumption is used here.
-/

namespace Erdos565
namespace Hypergraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- No two edges of `H` properly contain one another. -/
def IsAntichain (H : Hypergraph V) : Prop :=
  ∀ ⦃A⦄, A ∈ H → ∀ ⦃B⦄, B ∈ H → A ⊆ B → A = B

/-- The vertices which are not forbidden by a singleton edge. -/
def containerVertices (H : Hypergraph V) : Finset V :=
  Finset.univ.filter fun v => ({v} : Finset V) ∉ H

/-- The layer consisting of edges with at least two vertices. -/
def aboveOne (H : Hypergraph V) : Hypergraph V :=
  H.filter fun e => 2 ≤ e.card

/-- Delete all old edges containing a member of `F`, then insert `F`. -/
def update (H F : Hypergraph V) : Hypergraph V :=
  (H \ F.upClosure) ∪ F

@[simp] theorem mem_containerVertices {H : Hypergraph V} {v : V} :
    v ∈ H.containerVertices ↔ ({v} : Finset V) ∉ H := by
  simp [containerVertices]

omit [DecidableEq V] [Fintype V] in
@[simp] theorem mem_aboveOne {H : Hypergraph V} {e : Finset V} :
    e ∈ H.aboveOne ↔ e ∈ H ∧ 2 ≤ e.card := by
  simp [aboveOne]

@[simp] theorem mem_update {H F : Hypergraph V} {e : Finset V} :
    e ∈ H.update F ↔ (e ∈ H ∧ e ∉ F.upClosure) ∨ e ∈ F := by
  simp [update]

/-- Filter presentation used by the executable container state machine. -/
theorem update_eq_filter_union (H F : Hypergraph V) :
    H.update F = (H.filter fun E => ¬ ∃ A ∈ F, A ⊆ E) ∪ F := by
  ext E
  simp [update]

/-! ## Uniform layers and links -/

omit [Fintype V] in
theorem link_layer_isUniform (H : Hypergraph V) (a : ℕ) (L : Finset V) :
    (H.layer a).link L |>.IsUniform (a - L.card) := by
  intro F hF
  obtain ⟨E, hE, hLE, rfl⟩ := mem_link.mp hF
  rw [Finset.card_sdiff_of_subset hLE, (mem_layer.mp hE).2]

omit [DecidableEq V] [Fintype V] in
theorem seed_card_lt_layer {H : Hypergraph V} {a : ℕ} {L : Finset V}
    (hext : ∃ E ∈ H.layer a, L ⊆ E) (hLnot : L ∉ H) : L.card < a := by
  classical
  obtain ⟨E, hE, hLE⟩ := hext
  have hproper : L ⊂ E := Finset.ssubset_iff_subset_ne.mpr ⟨hLE, by
    intro hEq
    exact hLnot (hEq ▸ (mem_layer.mp hE).1)⟩
  simpa [(mem_layer.mp hE).2] using Finset.card_lt_card hproper

omit [Fintype V] in
/-- Links compose by taking the union of disjoint seeds.  This is the exact
identity used in the maximal-seed proof for a positive update. -/
theorem link_link_of_disjoint [Finite V] (H : Hypergraph V) {A B : Finset V}
    (hAB : Disjoint A B) :
    (H.link A).link B = H.link (A ∪ B) := by
  classical
  let := Fintype.ofFinite V
  ext t
  constructor
  · intro ht
    obtain ⟨g, hg, hBg, hgt⟩ := mem_link.mp ht
    obtain ⟨e, he, hAe, heg⟩ := mem_link.mp hg
    refine mem_link.mpr ⟨e, he, ?_, ?_⟩
    · exact Finset.union_subset hAe (hBg.trans (heg ▸ Finset.sdiff_subset))
    · subst g
      simpa only [sdiff_sdiff, Finset.sup_eq_union] using hgt
  · intro ht
    obtain ⟨e, he, hABe, het⟩ := mem_link.mp ht
    have hAe : A ⊆ e := Finset.subset_union_left.trans hABe
    have hBe : B ⊆ e := Finset.subset_union_right.trans hABe
    have hBdiff : B ⊆ e \ A := by
      intro x hxB
      exact Finset.mem_sdiff.mpr
        ⟨hBe hxB, fun hxA => (Finset.disjoint_left.mp hAB) hxA hxB⟩
    refine mem_link.mpr ⟨e \ A, mem_link.mpr ⟨e, he, hAe, rfl⟩, hBdiff, ?_⟩
    simpa only [sdiff_sdiff, Finset.sup_eq_union] using het

omit [Fintype V] in
theorem link_singleton_of_subset {E L : Finset V} (hLE : L ⊆ E) :
    (({E} : Hypergraph V).link L) = {E \ L} := by
  ext t
  simp only [mem_link, Finset.mem_singleton]
  constructor
  · rintro ⟨D, rfl, _, rfl⟩
    rfl
  · rintro rfl
    exact ⟨E, rfl, hLE, rfl⟩

omit [Fintype V] in
theorem link_singleton_of_not_subset {E L : Finset V} (hLE : ¬ L ⊆ E) :
    (({E} : Hypergraph V).link L) = ∅ := by
  ext t
  simp [mem_link, hLE]

end Hypergraph
end Erdos565

end

/-! ### Upstream module `ErdosProblems/Erdos565/ContainerWeight.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright 2026 The Lean-Proofs Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-!
# Weight bookkeeping for the finite container algorithm

This file contains the quantitative, but still purely finite, part of the
Campos--Samotij container algorithm.  It is deliberately independent of the
recursive implementation of the algorithm: the latter can instantiate the
lemmas below with its successive antichains.
-/

namespace Erdos565
namespace ContainerWeight

variable {V : Type*} [Fintype V] [DecidableEq V]

open Hypergraph

omit [Fintype V] in
/-- Deleting a fixed subset is injective on the sets which contain it. -/
theorem sdiff_injective_on_supersets (L : Finset V) :
    Set.InjOn (fun E : Finset V => E \ L) {E | L ⊆ E} := by
  intro A hLA B hLB h
  rw [Set.mem_ofPred_eq] at hLA hLB
  change A \ L = B \ L at h
  calc
    A = L ∪ (A \ L) := (Finset.union_sdiff_of_subset hLA).symm
    _ = L ∪ (B \ L) := congrArg (fun X => L ∪ X) h
    _ = B := Finset.union_sdiff_of_subset hLB

omit [Fintype V] in
/-- Taking a link does not identify two edges containing the seed. -/
theorem card_link_eq_degree [Finite V] (H : Hypergraph V) (L : Finset V) :
    (H.link L).card = H.degree L := by
  classical
  let := Fintype.ofFinite V
  rw [link, degree]
  exact Finset.card_image_iff.mpr fun A hA B hB h =>
    sdiff_injective_on_supersets L (Finset.mem_filter.mp hA).2
      (Finset.mem_filter.mp hB).2 h

omit [Fintype V] in
/-- A link of an `a`-uniform layer is `(a-|L|)`-uniform. -/
theorem link_layer_edge_card {H : Hypergraph V} {a : ℕ} {L F : Finset V}
    (hF : F ∈ (H.layer a).link L) : F.card = a - L.card := by
  obtain ⟨E, hE, hLE, rfl⟩ := mem_link.mp hF
  rw [Finset.card_sdiff_of_subset hLE, (mem_layer.mp hE).2]

omit [Fintype V] in
/-- If the seed is smaller than the uniformity, the link has no empty edge. -/
theorem empty_not_mem_link_layer_of_card_lt [Finite V] {H : Hypergraph V} {a : ℕ}
    {L : Finset V} (hLa : L.card < a) : ∅ ∉ (H.layer a).link L := by
  classical
  let := Fintype.ofFinite V
  intro h
  have hc : (0 : ℕ) = a - L.card := by
    simpa using link_layer_edge_card h
  omega

omit [Fintype V] in
/-- On a uniform layer and below the top rank, strict and ordinary links agree. -/
theorem strictLink_layer_eq_link_of_card_lt [Finite V] {H : Hypergraph V} {a : ℕ}
    {L : Finset V} (hLa : L.card < a) :
    (H.layer a).strictLink L = (H.layer a).link L := by
  classical
  let := Fintype.ofFinite V
  simp [strictLink, empty_not_mem_link_layer_of_card_lt hLa]

omit [Fintype V] in
/-- Exact `p`-weight of a strict link in a uniform layer. -/
theorem pWeight_strictLink_layer [Finite V] {H : Hypergraph V} {a : ℕ}
    {L : Finset V} (hLa : L.card < a) (p : ℝ) :
    ((H.layer a).strictLink L).pWeight p =
      (H.layer a).degree L * p ^ (a - L.card) := by
  classical
  let := Fintype.ofFinite V
  rw [strictLink_layer_eq_link_of_card_lt hLa, pWeight, weight]
  calc
    ∑ F ∈ (H.layer a).link L, p ^ F.card =
        ∑ _F ∈ (H.layer a).link L, p ^ (a - L.card) := by
      apply Finset.sum_congr rfl
      intro F hF
      rw [link_layer_edge_card hF]
    _ = ((H.layer a).link L).card * p ^ (a - L.card) := by simp
    _ = (H.layer a).degree L * p ^ (a - L.card) := by
      rw [card_link_eq_degree]

omit [Fintype V] in
/-- The strict-link weight, restored by the weight of the seed, equals the
weight of all layer edges containing the seed. -/
theorem seed_mul_pWeight_strictLink_layer [Finite V] {H : Hypergraph V} {a : ℕ}
    {L : Finset V} (hLa : L.card < a) (p : ℝ) :
    p ^ L.card * ((H.layer a).strictLink L).pWeight p =
      (H.layer a).degree L * p ^ a := by
  classical
  let := Fintype.ofFinite V
  rw [pWeight_strictLink_layer hLa]
  calc
    p ^ L.card * ((H.layer a).degree L * p ^ (a - L.card)) =
        (H.layer a).degree L * (p ^ L.card * p ^ (a - L.card)) := by ring
    _ = (H.layer a).degree L * p ^ (L.card + (a - L.card)) := by rw [pow_add]
    _ = (H.layer a).degree L * p ^ a := by congr 2; omega

/-- Incidence double counting for one uniform layer. -/
theorem sum_singleton_degree_layer (H : Hypergraph V) (a : ℕ) :
    ∑ v : V, (H.layer a).degree {v} = a * (H.layer a).card := by
  classical
  calc
    ∑ v : V, (H.layer a).degree {v} =
        ∑ v : V, ∑ E ∈ H.layer a, if v ∈ E then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      rw [degree, Finset.card_eq_sum_ones, ← Finset.sum_filter]
      congr 1
      ext E
      simp
    _ = ∑ E ∈ H.layer a, ∑ v : V, if v ∈ E then 1 else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ E ∈ H.layer a, E.card := by
      apply Finset.sum_congr rfl
      intro E _
      simp
    _ = ∑ _E ∈ H.layer a, a := by
      apply Finset.sum_congr rfl
      intro E hE
      rw [(mem_layer.mp hE).2]
    _ = a * (H.layer a).card := by simp [mul_comm]

/-- Weighted incidence double counting for one uniform layer.  This is the
identity used to find a seed when the stopping test fails. -/
theorem sum_singleton_strictLink_pWeight_layer (H : Hypergraph V) (a : ℕ)
    (ha : 2 ≤ a) (p : ℝ) :
    ∑ v : V, p * ((H.layer a).strictLink {v}).pWeight p =
      (a : ℝ) * (H.layer a).pWeight p := by
  calc
    ∑ v : V, p * ((H.layer a).strictLink {v}).pWeight p =
        ∑ v : V, ((H.layer a).degree {v} : ℝ) * p ^ a := by
      apply Finset.sum_congr rfl
      intro v _
      simpa using seed_mul_pWeight_strictLink_layer
        (H := H) (L := {v}) (a := a) (by simp; omega) p
    _ = ((∑ v : V, (H.layer a).degree {v} : ℕ) : ℝ) * p ^ a := by
      simp [Finset.sum_mul]
    _ = ((a * (H.layer a).card : ℕ) : ℝ) * p ^ a := by
      rw [sum_singleton_degree_layer]
    _ = (a : ℝ) * (H.layer a).pWeight p := by
      rw [pWeight_layer]
      push_cast
      ring

/-- The old edges which strictly contain a fixed seed. -/
def strictSupersets (H : Hypergraph V) (L : Finset V) : Hypergraph V :=
  H.filter fun E => L ⊂ E

omit [Fintype V] in
@[simp] theorem mem_strictSupersets {H : Hypergraph V} {L E : Finset V} :
    E ∈ strictSupersets H L ↔ E ∈ H ∧ L ⊂ E := by
  simp [strictSupersets]

omit [Fintype V] in
theorem union_seed_mem_strictSupersets_of_mem_strictLink [Finite V]
    {H : Hypergraph V} {L F : Finset V} (hF : F ∈ H.strictLink L) :
    L ∪ F ∈ strictSupersets H L := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨hne, E, hEH, hLE, hdiff⟩ := mem_strictLink.mp hF
  have hEq : L ∪ F = E := by
    rw [← hdiff]
    exact Finset.union_sdiff_of_subset hLE
  rw [hEq, mem_strictSupersets]
  refine ⟨hEH, Finset.ssubset_iff_subset_ne.mpr ⟨hLE, ?_⟩⟩
  intro hEqLE
  have : E \ L = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr
    (hEqLE ▸ Finset.Subset.rfl)
  exact hne (hdiff ▸ this)

omit [Fintype V] in
theorem union_seed_injective_on_strictLink (H : Hypergraph V) (L : Finset V) :
    Set.InjOn (fun F : Finset V => L ∪ F) {F | F ∈ H.strictLink L} := by
  intro F hF G hG hEq
  have hFd : Disjoint F L :=
    link_edge_disjoint (H := H) (S := L) (strictLink_subset_link H L hF)
  have hGd : Disjoint G L :=
    link_edge_disjoint (H := H) (S := L) (strictLink_subset_link H L hG)
  have h := congrArg (fun X : Finset V => X \ L) hEq
  have hdiff : F \ L = G \ L := by simpa [Finset.union_sdiff_left] using h
  calc
    F = F \ L := (Finset.sdiff_eq_self_of_disjoint hFd).symm
    _ = G \ L := hdiff
    _ = G := Finset.sdiff_eq_self_of_disjoint hGd

omit [Fintype V] in
theorem exists_strictLink_union_seed_eq_of_mem_strictSupersets [Finite V]
    {H : Hypergraph V} {L E : Finset V} (hE : E ∈ strictSupersets H L) :
    ∃ F ∈ H.strictLink L, L ∪ F = E := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨hEH, hLE⟩ := mem_strictSupersets.mp hE
  refine ⟨E \ L, ?_, Finset.union_sdiff_of_subset hLE.1⟩
  rw [mem_strictLink]
  refine ⟨Finset.nonempty_iff_ne_empty.mp
      (Finset.sdiff_nonempty.mpr (fun hEL => hLE.2 hEL)),
    E, hEH, hLE.1, rfl⟩

omit [Fintype V] in
/-- Restoring the seed restores exactly the original edge weight.  This is
the basic identity behind all charging estimates in the algorithm. -/
theorem seed_mul_pWeight_strictLink [Finite V] (H : Hypergraph V) (L : Finset V) (p : ℝ) :
    p ^ L.card * (H.strictLink L).pWeight p =
      (strictSupersets H L).pWeight p := by
  classical
  let := Fintype.ofFinite V
  rw [pWeight, pWeight, weight, weight, Finset.mul_sum]
  refine Finset.sum_bij (fun F _ => L ∪ F) ?_ ?_ ?_ ?_
  · intro F hF
    exact union_seed_mem_strictSupersets_of_mem_strictLink hF
  · intro F hF G hG hEq
    exact union_seed_injective_on_strictLink H L hF hG hEq
  · intro E hE
    obtain ⟨F, hF, hEq⟩ :=
      exists_strictLink_union_seed_eq_of_mem_strictSupersets hE
    exact ⟨F, hF, hEq⟩
  · intro F hF
    have hdis : Disjoint L F :=
      (link_edge_disjoint (H := H) (S := L)
        (strictLink_subset_link H L hF)).symm
    rw [Finset.card_union_of_disjoint hdis, pow_add]

/-- Edges of rank strictly below `s`. -/
def belowRank (H : Hypergraph V) (s : ℕ) : Hypergraph V :=
  H.filter fun E => E.card < s

omit [DecidableEq V] [Fintype V] in
@[simp] theorem mem_belowRank {H : Hypergraph V} {s : ℕ} {E : Finset V} :
    E ∈ belowRank H s ↔ E ∈ H ∧ E.card < s := by
  simp [belowRank]

/-- Edges with at least two vertices. -/
def aboveOne (H : Hypergraph V) : Hypergraph V :=
  H.filter fun E => 2 ≤ E.card

omit [DecidableEq V] [Fintype V] in
@[simp] theorem mem_aboveOne {H : Hypergraph V} {E : Finset V} :
    E ∈ aboveOne H ↔ E ∈ H ∧ 2 ≤ E.card := by
  simp [aboveOne]

/-- Vertices which are not forbidden by a singleton edge. -/
def availableVertices (H : Hypergraph V) : Finset V :=
  Finset.univ.filter fun v => ({v} : Finset V) ∉ H

omit [Fintype V] in
/-- `p`-weight is subadditive under union. -/
theorem pWeight_union_le (H K : Hypergraph V) {p : ℝ} (hp : 0 ≤ p) :
    (H ∪ K).pWeight p ≤ H.pWeight p + K.pWeight p := by
  have hEq : H ∪ K = H ∪ (K \ H) := by
    ext E
    simp
  have hdis : Disjoint H (K \ H) := by
    rw [Finset.disjoint_left]
    intro E hEH hEK
    exact (Finset.mem_sdiff.mp hEK).2 hEH
  rw [hEq, pWeight, weight_union hdis]
  exact add_le_add_right
    (pWeight_mono (H := K \ H) (K := K) Finset.sdiff_subset (p := p) hp) _

omit [Fintype V] in
/-- Union bound for a finite union of hypergraphs. -/
theorem pWeight_biUnion_le [Finite V] {A : Type*}
    (S : Finset A) (K : A → Hypergraph V) {p : ℝ} (hp : 0 ≤ p) :
    Hypergraph.pWeight (S.biUnion K) p ≤ ∑ a ∈ S, (K a).pWeight p := by
  classical
  let := Fintype.ofFinite V
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact (pWeight_union_le (K a) (S.biUnion K) hp).trans
        (add_le_add le_rfl ih)

omit [Fintype V] in
/-- Every strict link in the below-rank family occurs in the strict link of
one of its uniform layers. -/
theorem strictLink_belowRank_subset_biUnion_layers [Finite V] (H : Hypergraph V)
    (L : Finset V) (s : ℕ) :
    (belowRank H s).strictLink L ⊆
      (Finset.range s).biUnion (fun a => (H.layer a).strictLink L) := by
  classical
  let := Fintype.ofFinite V
  intro F hF
  obtain ⟨hne, E, hE, hLE, hdiff⟩ := mem_strictLink.mp hF
  obtain ⟨hEH, hEs⟩ := mem_belowRank.mp hE
  rw [Finset.mem_biUnion]
  refine ⟨E.card, Finset.mem_range.mpr hEs, ?_⟩
  exact mem_strictLink.mpr
    ⟨hne, E, mem_layer.mpr ⟨hEH, rfl⟩, hLE, hdiff⟩

omit [Fintype V] in
/-- Low link bounds on the uniform layers sum to a low link bound on all
edges below the top rank. -/
theorem pWeight_strictLink_belowRank_le_sum_layers [Finite V]
    (H : Hypergraph V) (L : Finset V) (s : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    ((belowRank H s).strictLink L).pWeight p ≤
      ∑ a ∈ Finset.range s, ((H.layer a).strictLink L).pWeight p := by
  classical
  let := Fintype.ofFinite V
  calc
    ((belowRank H s).strictLink L).pWeight p ≤
        Hypergraph.pWeight ((Finset.range s).biUnion
          (fun a => (H.layer a).strictLink L)) p :=
      pWeight_mono (strictLink_belowRank_subset_biUnion_layers H L s) hp
    _ ≤ ∑ a ∈ Finset.range s, ((H.layer a).strictLink L).pWeight p :=
      pWeight_biUnion_le _ _ hp

/-- Summing `s` bounds of size `1/(2s)` gives `1/2`. -/
theorem sum_range_le_half {s : ℕ} (hs : 0 < s) {f : ℕ → ℝ}
    (hf : ∀ a ∈ Finset.range s, f a ≤ 1 / (2 * (s : ℝ))) :
    ∑ a ∈ Finset.range s, f a ≤ 1 / 2 := by
  calc
    ∑ a ∈ Finset.range s, f a ≤
        ∑ _a ∈ Finset.range s, 1 / (2 * (s : ℝ)) :=
      Finset.sum_le_sum hf
    _ = (s : ℝ) * (1 / (2 * (s : ℝ))) := by simp
    _ = 1 / 2 := by
      have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
      have hden : (2 : ℝ) * s ≠ 0 := mul_ne_zero (by norm_num) hs0
      rw [mul_one_div]
      rw [div_eq_iff hden]
      ring

omit [Fintype V] in
/-- The form of the low-link invariant consumed by the charging argument. -/
theorem pWeight_strictLink_belowRank_le_half [Finite V]
    (H : Hypergraph V) (L : Finset V) {s : ℕ} (hs : 0 < s)
    {p : ℝ} (hp : 0 ≤ p)
    (hlayer : ∀ a ∈ Finset.range s,
      ((H.layer a).strictLink L).pWeight p ≤ 1 / (2 * (s : ℝ))) :
    ((belowRank H s).strictLink L).pWeight p ≤ 1 / 2 := by
  classical
  let := Fintype.ofFinite V
  exact (pWeight_strictLink_belowRank_le_sum_layers H L s hp).trans
    (sum_range_le_half hs hlayer)

/-- Old edges removed by inserting one of the replacement edges. -/
def removedBy (H C : Hypergraph V) : Hypergraph V :=
  H.filter fun E => ∃ F ∈ C, F ⊆ E

omit [Fintype V] in
@[simp] theorem mem_removedBy {H C : Hypergraph V} {E : Finset V} :
    E ∈ removedBy H C ↔ E ∈ H ∧ ∃ F ∈ C, F ⊆ E := by
  simp [removedBy]

omit [Fintype V] in
/-- Removed edges are covered by the strict supersets of replacement edges,
provided no replacement edge was already old. -/
theorem removedBy_subset_biUnion_strictSupersets [Finite V] {H C : Hypergraph V}
    (hout : ∀ F ∈ C, F ∉ H) :
    removedBy H C ⊆ C.biUnion (strictSupersets H) := by
  classical
  let := Fintype.ofFinite V
  intro E hE
  obtain ⟨hEH, F, hFC, hFE⟩ := mem_removedBy.mp hE
  rw [Finset.mem_biUnion]
  refine ⟨F, hFC, mem_strictSupersets.mpr ⟨hEH, ?_⟩⟩
  exact Finset.ssubset_iff_subset_ne.mpr ⟨hFE, fun h => hout F hFC (h ▸ hEH)⟩

omit [Fintype V] in
/-- Charging inequality: charge each removed old edge to a replacement edge
which it contains. -/
theorem pWeight_removedBy_le_sum_seed_links [Finite V] {H C : Hypergraph V}
    {p : ℝ} (hp : 0 ≤ p) (hout : ∀ F ∈ C, F ∉ H) :
    (removedBy H C).pWeight p ≤
      ∑ F ∈ C, p ^ F.card * (H.strictLink F).pWeight p := by
  classical
  let := Fintype.ofFinite V
  calc
    (removedBy H C).pWeight p ≤
        Hypergraph.pWeight (C.biUnion (strictSupersets H)) p :=
      pWeight_mono (removedBy_subset_biUnion_strictSupersets hout) hp
    _ ≤ ∑ F ∈ C, (strictSupersets H F).pWeight p :=
      pWeight_biUnion_le _ _ hp
    _ = ∑ F ∈ C, p ^ F.card * (H.strictLink F).pWeight p := by
      apply Finset.sum_congr rfl
      intro F _
      rw [seed_mul_pWeight_strictLink]

omit [Fintype V] in
/-- If every replacement edge has a low old link, at most half of the
replacement weight is lost by deletion. -/
theorem pWeight_removedBy_le_half_mul [Finite V] {H C : Hypergraph V}
    {p : ℝ} (hp : 0 ≤ p) (hout : ∀ F ∈ C, F ∉ H)
    (hlow : ∀ F ∈ C, (H.strictLink F).pWeight p ≤ 1 / 2) :
    (removedBy H C).pWeight p ≤ (1 / 2 : ℝ) * C.pWeight p := by
  classical
  let := Fintype.ofFinite V
  calc
    (removedBy H C).pWeight p ≤
        ∑ F ∈ C, p ^ F.card * (H.strictLink F).pWeight p :=
      pWeight_removedBy_le_sum_seed_links hp hout
    _ ≤ ∑ F ∈ C, p ^ F.card * (1 / 2 : ℝ) := by
      exact Finset.sum_le_sum fun F hF =>
        mul_le_mul_of_nonneg_left (hlow F hF) (pow_nonneg hp _)
    _ = (1 / 2 : ℝ) * C.pWeight p := by
      rw [pWeight, weight, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro F _
      ring

omit [Fintype V] in
/-- Weight decomposition after deleting a subfamily. -/
theorem pWeight_sdiff_add {H D : Hypergraph V} (hDH : D ⊆ H) (p : ℝ) :
    (H \ D).pWeight p + D.pWeight p = H.pWeight p := by
  have hinter : H ∩ D = D := by
    exact Finset.inter_eq_right.mpr hDH
  simpa [pWeight, hinter] using
    (weight_sdiff_add_weight_inter H D (fun E : Finset V => p ^ E.card))

omit [Fintype V] in
/-- Abstract gain inequality: all retained old edges and all inserted edges
are present in the next family. -/
theorem pWeight_retained_inserted_le [Finite V] {H D C K : Hypergraph V}
    {p : ℝ} (hp : 0 ≤ p) (hDH : D ⊆ H)
    (hkeep : H \ D ⊆ K) (hinsert : C ⊆ K)
    (hdis : Disjoint (H \ D) C) :
    H.pWeight p + C.pWeight p - D.pWeight p ≤ K.pWeight p := by
  classical
  let := Fintype.ofFinite V
  have hunion : (H \ D) ∪ C ⊆ K := by
    intro E hE
    rcases Finset.mem_union.mp hE with hE | hE
    · exact hkeep hE
    · exact hinsert hE
  have hmono := pWeight_mono hunion hp
  rw [pWeight, weight_union hdis] at hmono
  change (H \ D).pWeight p + C.pWeight p ≤ K.pWeight p at hmono
  have hdecomp := pWeight_sdiff_add hDH p
  nlinarith

omit [Fintype V] in
/-- One accepting step gains at least `1/(8s)` in below-rank weight once
the replacement has weight at least `1/(4s)` and at most half of it is
charged to deleted edges. -/
theorem accepting_step_gain [Finite V] {H D C K : Hypergraph V} {s : ℕ}
    (hs : 0 < s) {p : ℝ} (hp : 0 ≤ p) (hDH : D ⊆ H)
    (hkeep : H \ D ⊆ K) (hinsert : C ⊆ K)
    (hdis : Disjoint (H \ D) C)
    (hremoved : D.pWeight p ≤ (1 / 2 : ℝ) * C.pWeight p)
    (hreplacement : 1 / (4 * (s : ℝ)) ≤ C.pWeight p) :
    H.pWeight p + 1 / (8 * (s : ℝ)) ≤ K.pWeight p := by
  classical
  let := Fintype.ofFinite V
  have hbase := pWeight_retained_inserted_le hp hDH hkeep hinsert hdis
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hfour : (0 : ℝ) < 4 * s := mul_pos (by norm_num) hsR
  have height : (0 : ℝ) < 8 * s := mul_pos (by norm_num) hsR
  have hhalf : (1 / 2 : ℝ) * (1 / (4 * (s : ℝ))) =
      1 / (8 * (s : ℝ)) := by
    rw [one_div_mul_one_div]
    congr 1
    ring
  nlinarith [mul_le_mul_of_nonneg_left hreplacement (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- Vertices which do occur as singleton edges. -/
def forbiddenVertices (H : Hypergraph V) : Finset V :=
  Finset.univ.filter fun v => ({v} : Finset V) ∈ H

@[simp] theorem mem_forbiddenVertices {H : Hypergraph V} {v : V} :
    v ∈ forbiddenVertices H ↔ ({v} : Finset V) ∈ H := by
  simp [forbiddenVertices]

/-- The singleton layer is the image of the forbidden vertices. -/
theorem layer_one_eq_image_forbiddenVertices (H : Hypergraph V) :
    H.layer 1 = (forbiddenVertices H).image fun v => ({v} : Finset V) := by
  ext E
  constructor
  · intro hE
    obtain ⟨hEH, hcard⟩ := mem_layer.mp hE
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
    rw [Finset.mem_image]
    exact ⟨v, mem_forbiddenVertices.mpr hEH, rfl⟩
  · intro hE
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hE
    exact mem_layer.mpr ⟨mem_forbiddenVertices.mp hv, by simp⟩

theorem card_layer_one_eq_forbiddenVertices (H : Hypergraph V) :
    (H.layer 1).card = (forbiddenVertices H).card := by
  rw [layer_one_eq_image_forbiddenVertices]
  apply Finset.card_image_iff.mpr
  intro v _ w _ h
  simpa using h

/-- Available and forbidden vertices partition the ambient finite type. -/
theorem card_forbidden_add_available (H : Hypergraph V) :
    (forbiddenVertices H).card + (availableVertices H).card = Fintype.card V := by
  simpa [forbiddenVertices, availableVertices] using
    (Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset V)) (p := fun v => ({v} : Finset V) ∈ H))

/-- Exact weight of the terminal singleton layer. -/
theorem pWeight_layer_one (H : Hypergraph V) (p : ℝ) :
    (H.layer 1).pWeight p = p * (forbiddenVertices H).card := by
  rw [pWeight_layer, card_layer_one_eq_forbiddenVertices]
  simp
  ring

omit [Fintype V] in
/-- A hypergraph with no empty edge is the disjoint union of its singleton
layer and its edges of size at least two. -/
theorem layer_one_union_aboveOne [Finite V] {H : Hypergraph V}
    (hne : ∀ E ∈ H, E.Nonempty) :
    H.layer 1 ∪ aboveOne H = H := by
  classical
  let := Fintype.ofFinite V
  ext E
  constructor
  · intro hE
    rcases Finset.mem_union.mp hE with hE | hE
    · exact (mem_layer.mp hE).1
    · exact (mem_aboveOne.mp hE).1
  · intro hEH
    have hpos : 0 < E.card := Finset.card_pos.mpr (hne E hEH)
    by_cases hcard : E.card = 1
    · exact Finset.mem_union_left _ (mem_layer.mpr ⟨hEH, hcard⟩)
    · exact Finset.mem_union_right _ (mem_aboveOne.mpr ⟨hEH, by omega⟩)

omit [DecidableEq V] [Fintype V] in
theorem disjoint_layer_one_aboveOne [Finite V] (H : Hypergraph V) :
    Disjoint (H.layer 1) (aboveOne H) := by
  classical
  let := Fintype.ofFinite V
  rw [Finset.disjoint_left]
  intro E hE1 hE2
  have hcard1 := (mem_layer.mp hE1).2
  have hcard2 := (mem_aboveOne.mp hE2).2
  omega

/-- Terminal total-weight estimate.  The singleton layer contributes exactly
`p` times the number of forbidden vertices, while the stopping inequality
bounds all remaining edges by `p` times the number of available vertices. -/
theorem terminal_pWeight_le (H : Hypergraph V) {p : ℝ} (hp : 0 ≤ p)
    (hne : ∀ E ∈ H, E.Nonempty)
    (hstop : (aboveOne H).pWeight p ≤
      p * (availableVertices H).card) :
    H.pWeight p ≤ p * Fintype.card V := by
  have hdecomp : H.pWeight p =
      (H.layer 1).pWeight p + (aboveOne H).pWeight p := by
    calc
      H.pWeight p = (H.layer 1 ∪ aboveOne H).pWeight p := by
        rw [layer_one_union_aboveOne hne]
      _ = (H.layer 1).pWeight p + (aboveOne H).pWeight p := by
        simpa only [pWeight] using
          (weight_union (disjoint_layer_one_aboveOne H)
            (fun E : Finset V => p ^ E.card))
  have hsingle := pWeight_layer_one H p
  have hcard := card_forbidden_add_available H
  have hcardR : ((forbiddenVertices H).card : ℝ) +
      (availableVertices H).card = Fintype.card V := by exact_mod_cast hcard
  rw [hdecomp, hsingle]
  nlinarith

end ContainerWeight
end Erdos565

end

/-! ### Upstream module `ErdosProblems/Erdos565/ContainerSelector.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright 2026 The Lean-Proofs Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-!
# The canonical selector in the finite hypergraph container algorithm

This file formalizes the choice made at a nonterminal state.  The stop test is
exactly

`wₚ(H^{>1}) ≤ p |C(H)|`,

where `C(H)` is the set of vertices not forbidden by a singleton edge.  When
the test fails, weighted incidence double counting produces a legal heavy
singleton seed.  Finite minimization then chooses the least possible layer and
an inclusion-maximal heavy seed in that layer.
-/

namespace Erdos565
namespace ContainerSelector

open Hypergraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Layers in which the algorithm searches for a seed. -/
def activeLayers (s : ℕ) : Finset ℕ := Finset.Icc 2 s

/-- The exact link weight used by the Campos--Samotij algorithm. -/
def linkWeight (p : ℝ) (H : Hypergraph V) (a : ℕ) (L : Finset V) : ℝ :=
  ((H.layer a).link L).pWeight p

/-- The exact threshold for a legal seed. -/
noncomputable def threshold (s : ℕ) : ℝ := 1 / (4 * (s : ℝ))

/-- The algorithm stops when the non-singleton part has sufficiently small
weight compared with the available container vertices. -/
def Stop (p : ℝ) (H : Hypergraph V) : Prop :=
  H.aboveOne.pWeight p ≤ p * H.containerVertices.card

/-- A heavy layer/seed pair with all structural facts needed to perform one
update. -/
structure Candidate (H : Hypergraph V) (p : ℝ) (s : ℕ) where
  layerIndex : ℕ
  seed : Finset V
  two_le_layer : 2 ≤ layerIndex
  layer_le_rank : layerIndex ≤ s
  seed_nonempty : seed.Nonempty
  seed_not_edge : seed ∉ H
  extension : ∃ E ∈ H.layer layerIndex, seed ⊆ E
  heavy : threshold s ≤ linkWeight p H layerIndex seed

/-- The least-layer, inclusion-maximal candidate used by the deterministic
algorithm. -/
structure Choice (H : Hypergraph V) (p : ℝ) (s : ℕ) extends Candidate H p s where
  lower_layer : ∀ b, 2 ≤ b → b < layerIndex → ∀ K : Finset V,
    K.Nonempty → K ∉ H → (∃ E ∈ H.layer b, K ⊆ E) →
      linkWeight p H b K < threshold s
  maximal_seed : ∀ K : Finset V, seed ⊂ K → K ∉ H →
    (∃ E ∈ H.layer layerIndex, K ⊆ E) →
      linkWeight p H layerIndex K < threshold s

omit [Fintype V] in
/-- Finite minimization in the layer followed by maximum seed cardinality
produces a least-layer, inclusion-maximal heavy seed. -/
theorem exists_choice_of_candidate [Finite V] {H : Hypergraph V} {p : ℝ} {s : ℕ}
    (hex : Nonempty (Candidate H p s)) : Nonempty (Choice H p s) := by
  classical
  let := Fintype.ofFinite V
  let P : ℕ → Prop := fun a => ∃ c : Candidate H p s, c.layerIndex = a
  have hP : ∃ a, P a := by
    obtain ⟨c⟩ := hex
    exact ⟨c.layerIndex, c, rfl⟩
  let a := Nat.find hP
  obtain ⟨c₀, hc₀a⟩ := Nat.find_spec hP
  let seeds : Finset (Finset V) :=
    Finset.univ.filter fun L => ∃ c : Candidate H p s,
      c.layerIndex = a ∧ c.seed = L
  have hseeds : seeds.Nonempty := by
    refine ⟨c₀.seed, ?_⟩
    simp only [seeds, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨c₀, hc₀a, rfl⟩
  obtain ⟨L, hLseed, hLmax⟩ := Finset.exists_max_image seeds Finset.card hseeds
  have hLcand : ∃ c : Candidate H p s,
      c.layerIndex = a ∧ c.seed = L := by
    simpa only [seeds, Finset.mem_filter, Finset.mem_univ, true_and] using hLseed
  obtain ⟨c, hca, hcL⟩ := hLcand
  refine ⟨{
    toCandidate := c
    lower_layer := ?_
    maximal_seed := ?_ }⟩
  · intro b hb2 hba K hKnon hKnot hKext
    by_contra hnotlt
    have hheavy : threshold s ≤ linkWeight p H b K := le_of_not_gt hnotlt
    let d : Candidate H p s := {
      layerIndex := b
      seed := K
      two_le_layer := hb2
      layer_le_rank := (Nat.le_of_lt hba).trans c.layer_le_rank
      seed_nonempty := hKnon
      seed_not_edge := hKnot
      extension := hKext
      heavy := hheavy }
    have hmin₀ := Nat.find_min' hP ⟨d, rfl⟩
    have hmin : c.layerIndex ≤ b := by simpa [a, hca] using hmin₀
    omega
  · intro K hcK hKnot hKext
    by_contra hnotlt
    have hheavy : threshold s ≤ linkWeight p H c.layerIndex K := le_of_not_gt hnotlt
    let d : Candidate H p s := {
      layerIndex := c.layerIndex
      seed := K
      two_le_layer := c.two_le_layer
      layer_le_rank := c.layer_le_rank
      seed_nonempty := c.seed_nonempty.mono hcK.1
      seed_not_edge := hKnot
      extension := hKext
      heavy := hheavy }
    have hKseed : K ∈ seeds := by
      simp only [seeds, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨d, hca, rfl⟩
    have hcardleL : K.card ≤ L.card := hLmax K hKseed
    have hcardle : K.card ≤ c.seed.card := by simpa [hcL] using hcardleL
    have hcardlt := Finset.card_lt_card hcK
    omega

@[simp] theorem mem_activeLayers {s a : ℕ} :
    a ∈ activeLayers s ↔ 2 ≤ a ∧ a ≤ s := by
  simp [activeLayers]

theorem activeLayers_subset_range_succ (s : ℕ) :
    activeLayers s ⊆ Finset.range (s + 1) := by
  intro a ha
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_activeLayers.mp ha).2)

theorem card_activeLayers_le_succ (s : ℕ) :
    (activeLayers s).card ≤ s + 1 := by
  exact (Finset.card_le_card (activeLayers_subset_range_succ s)) |>.trans_eq
    (by simp)

omit [Fintype V] in
/-- Every non-singleton edge of a rank-`s` family belongs to one of the active
uniform layers. -/
theorem aboveOne_subset_biUnion_layers [Finite V] {H : Hypergraph V} {s : ℕ}
    (hbounded : H.IsBounded s) :
    H.aboveOne ⊆ (activeLayers s).biUnion H.layer := by
  classical
  let := Fintype.ofFinite V
  intro E hE
  obtain ⟨hEH, htwo⟩ := mem_aboveOne.mp hE
  rw [Finset.mem_biUnion]
  exact ⟨E.card, mem_activeLayers.mpr ⟨htwo, hbounded E hEH⟩,
    mem_layer.mpr ⟨hEH, rfl⟩⟩

/-- A vertex outside the current container cannot occur in an active-layer
edge of an antichain. -/
theorem strictLink_layer_eq_empty_of_not_mem_container {H : Hypergraph V}
    (hanti : H.IsAntichain) {a : ℕ} (ha : 2 ≤ a) {v : V}
    (hv : v ∉ H.containerVertices) :
    (H.layer a).strictLink {v} = ∅ := by
  ext F
  simp only [Finset.notMem_empty, iff_false]
  intro hF
  obtain ⟨_, E, hE, hvE, -⟩ := mem_strictLink.mp hF
  have hsv : ({v} : Finset V) ∈ H := by
    simpa [containerVertices] using hv
  have hEq : ({v} : Finset V) = E := hanti hsv (mem_layer.mp hE).1 hvE
  have hcard : E.card = 1 := by simp [← hEq]
  have haEq : E.card = a := (mem_layer.mp hE).2
  omega

theorem linkWeight_eq_zero_of_not_mem_container {H : Hypergraph V}
    (hanti : H.IsAntichain) {p : ℝ} {s a : ℕ} (ha : a ∈ activeLayers s)
    {v : V} (hv : v ∉ H.containerVertices) :
    linkWeight p H a {v} = 0 := by
  have hcard : ({v} : Finset V).card < a := by
    simp only [Finset.card_singleton]
    exact (mem_activeLayers.mp ha).1
  rw [linkWeight, ← ContainerWeight.strictLink_layer_eq_link_of_card_lt hcard,
    strictLink_layer_eq_empty_of_not_mem_container hanti (mem_activeLayers.mp ha).1 hv]
  exact pWeight_empty p

omit [DecidableEq V] [Fintype V] in
theorem aboveOne_pWeight_le_sum_layers [Finite V] {H : Hypergraph V} {s : ℕ}
    (hbounded : H.IsBounded s) {p : ℝ} (hp : 0 ≤ p) :
    H.aboveOne.pWeight p ≤
      ∑ a ∈ activeLayers s, (H.layer a).pWeight p := by
  classical
  let := Fintype.ofFinite V
  calc
    H.aboveOne.pWeight p ≤
        Hypergraph.pWeight ((activeLayers s).biUnion H.layer) p :=
      pWeight_mono (aboveOne_subset_biUnion_layers hbounded) hp
    _ ≤ ∑ a ∈ activeLayers s, (H.layer a).pWeight p :=
      ContainerWeight.pWeight_biUnion_le _ _ hp

omit [DecidableEq V] [Fintype V] in
theorem sum_layers_le_weighted_sum (H : Hypergraph V) (s : ℕ) {p : ℝ}
    (hp : 0 ≤ p) :
    ∑ a ∈ activeLayers s, (H.layer a).pWeight p ≤
      ∑ a ∈ activeLayers s, (a : ℝ) * (H.layer a).pWeight p := by
  classical
  apply Finset.sum_le_sum
  intro a ha
  have hnonneg := (H.layer a).pWeight_nonneg hp
  have haR : (1 : ℝ) ≤ a := by
    exact_mod_cast (show 1 ≤ a from (mem_activeLayers.mp ha).1.trans' (by omega))
  nlinarith

theorem weighted_sum_eq_incidence (H : Hypergraph V) (s : ℕ) (p : ℝ) :
    ∑ a ∈ activeLayers s, (a : ℝ) * (H.layer a).pWeight p =
      ∑ v : V, p * ∑ a ∈ activeLayers s, linkWeight p H a {v} := by
  calc
    ∑ a ∈ activeLayers s, (a : ℝ) * (H.layer a).pWeight p =
        ∑ a ∈ activeLayers s, ∑ v : V, p * linkWeight p H a {v} := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [← ContainerWeight.sum_singleton_strictLink_pWeight_layer H a
        (mem_activeLayers.mp ha).1 p]
      apply Finset.sum_congr rfl
      intro v _
      have hcard : ({v} : Finset V).card < a := by
        simp only [Finset.card_singleton]
        exact (mem_activeLayers.mp ha).1
      rw [ContainerWeight.strictLink_layer_eq_link_of_card_lt hcard]
      rfl
    _ = ∑ v : V, ∑ a ∈ activeLayers s, p * linkWeight p H a {v} := by
      rw [Finset.sum_comm]
    _ = ∑ v : V, p * ∑ a ∈ activeLayers s, linkWeight p H a {v} := by
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.mul_sum]

theorem incidence_eq_container_sum {H : Hypergraph V} (hanti : H.IsAntichain)
    (s : ℕ) (p : ℝ) :
    (∑ v : V, p * ∑ a ∈ activeLayers s, linkWeight p H a {v}) =
      ∑ v ∈ H.containerVertices,
        p * ∑ a ∈ activeLayers s, linkWeight p H a {v} := by
  symm
  apply Finset.sum_subset (Finset.subset_univ H.containerVertices)
  intro v _ hv
  have hzero : ∀ a ∈ activeLayers s, linkWeight p H a {v} = 0 :=
    fun a ha => linkWeight_eq_zero_of_not_mem_container hanti ha hv
  have hsum : ∑ a ∈ activeLayers s, linkWeight p H a {v} = 0 := by
    exact Finset.sum_eq_zero hzero
  rw [hsum, mul_zero]

theorem card_activeLayers_cast_div_le_one {s : ℕ} (hs : 0 < s) :
    ((activeLayers s).card : ℝ) * (1 / ((s : ℝ) + 1)) ≤ 1 := by
  have hcard := card_activeLayers_le_succ s
  have hcast : ((activeLayers s).card : ℝ) ≤ (s : ℝ) + 1 := by
    exact_mod_cast hcard
  have hpos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  calc
    ((activeLayers s).card : ℝ) * (1 / ((s : ℝ) + 1)) ≤
        ((s : ℝ) + 1) * (1 / ((s : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right hcast (by positivity)
    _ = 1 := by simp [one_div, hpos.ne']

theorem threshold_le_succ_recip {s : ℕ} (hs : 0 < s) :
    threshold s ≤ 1 / ((s : ℝ) + 1) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hsOne : (1 : ℝ) ≤ s := by exact_mod_cast hs
  rw [threshold]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

/-- Failure of the exact stopping test produces a legal heavy singleton seed.

The proof preserves the quantitative argument: total weighted singleton-link
incidence dominates `wₚ(H^{>1})`; vertices outside the container contribute
zero; averaging first over container vertices and then over at most `s + 1`
active layers gives a link heavier than `1/(s+1)`, hence heavier than the
required `1/(4s)` threshold. -/
theorem exists_candidate_of_not_stop {H : Hypergraph V} {p : ℝ} {s : ℕ}
    (hs : 0 < s) (hp : 0 < p) (hanti : H.IsAntichain)
    (hbounded : H.IsBounded s) (hstop : ¬ Stop p H) :
    Nonempty (Candidate H p s) := by
  classical
  have hfailed : p * (H.containerVertices.card : ℝ) < H.aboveOne.pWeight p := by
    simpa [Stop] using lt_of_not_ge hstop
  have htotal : p * (H.containerVertices.card : ℝ) <
      ∑ v ∈ H.containerVertices,
        p * ∑ a ∈ activeLayers s, linkWeight p H a {v} := by
    calc
      p * (H.containerVertices.card : ℝ) < H.aboveOne.pWeight p := hfailed
      _ ≤ ∑ a ∈ activeLayers s, (H.layer a).pWeight p :=
        aboveOne_pWeight_le_sum_layers hbounded hp.le
      _ ≤ ∑ a ∈ activeLayers s, (a : ℝ) * (H.layer a).pWeight p :=
        sum_layers_le_weighted_sum H s hp.le
      _ = ∑ v : V, p * ∑ a ∈ activeLayers s, linkWeight p H a {v} :=
        weighted_sum_eq_incidence H s p
      _ = ∑ v ∈ H.containerVertices,
          p * ∑ a ∈ activeLayers s, linkWeight p H a {v} :=
        incidence_eq_container_sum hanti s p
  have havg : (H.containerVertices.card : ℝ) <
      ∑ v ∈ H.containerVertices,
        ∑ a ∈ activeLayers s, linkWeight p H a {v} := by
    rw [← Finset.mul_sum] at htotal
    nlinarith
  have hvsum : ∃ v ∈ H.containerVertices,
      1 < ∑ a ∈ activeLayers s, linkWeight p H a {v} := by
    have : (∑ _v ∈ H.containerVertices, (1 : ℝ)) <
        ∑ v ∈ H.containerVertices,
          ∑ a ∈ activeLayers s, linkWeight p H a {v} := by
      simpa using havg
    exact Finset.exists_lt_of_sum_lt this
  obtain ⟨v, hvC, hvsum⟩ := hvsum
  have hbenchmark :
      ∑ _a ∈ activeLayers s, (1 / ((s : ℝ) + 1)) <
        ∑ a ∈ activeLayers s, linkWeight p H a {v} := by
    have hconst : ∑ _a ∈ activeLayers s, (1 / ((s : ℝ) + 1)) ≤ 1 := by
      simpa using card_activeLayers_cast_div_le_one hs
    exact hconst.trans_lt hvsum
  obtain ⟨a, ha, haheavy⟩ := Finset.exists_lt_of_sum_lt hbenchmark
  have hlinkpos : 0 < linkWeight p H a {v} := by
    have : (0 : ℝ) < 1 / ((s : ℝ) + 1) := by positivity
    exact this.trans haheavy
  have hlinknonempty : ((H.layer a).link {v}).Nonempty := by
    by_contra hempty
    have heq : (H.layer a).link {v} = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
    rw [linkWeight, heq, pWeight_empty] at hlinkpos
    exact lt_irrefl 0 hlinkpos
  obtain ⟨F, hF⟩ := hlinknonempty
  obtain ⟨E, hE, hvE, -⟩ := mem_link.mp hF
  refine ⟨{
    layerIndex := a
    seed := {v}
    two_le_layer := (mem_activeLayers.mp ha).1
    layer_le_rank := (mem_activeLayers.mp ha).2
    seed_nonempty := by simp
    seed_not_edge := mem_containerVertices.mp hvC
    extension := ⟨E, hE, hvE⟩
    heavy := (threshold_le_succ_recip hs).trans haheavy.le }⟩

theorem exists_choice_of_not_stop {H : Hypergraph V} {p : ℝ} {s : ℕ}
    (hs : 0 < s) (hp : 0 < p) (hanti : H.IsAntichain)
    (hbounded : H.IsBounded s) (hstop : ¬ Stop p H) :
    Nonempty (Choice H p s) :=
  exists_choice_of_candidate
    (exists_candidate_of_not_stop hs hp hanti hbounded hstop)

/-- A canonical family-dependent selector.  Its output depends only on `H`,
not on the independent set whose membership determines the branch. -/
structure Selector (p : ℝ) (s : ℕ) where
  choose : ∀ H : Hypergraph V, H.IsAntichain → H.IsBounded s → ¬ Stop p H →
    Choice H p s

noncomputable def canonicalSelector (p : ℝ) (s : ℕ) (hs : 0 < s) (hp : 0 < p) :
    Selector (V := V) p s where
  choose _ hanti hbounded hstop :=
    Classical.choice (exists_choice_of_not_stop hs hp hanti hbounded hstop)

/-! ## Preservation of the low-link invariant -/

/-- Every proper lower-rank nonempty seed has small link weight. -/
def LowLinks (H : Hypergraph V) (p : ℝ) (s : ℕ) : Prop :=
  ∀ a, a < s → ∀ L : Finset V, L.Nonempty → L.card < a →
    linkWeight p H a L ≤ 1 / (2 * (s : ℝ))

/-- Every layer of an update is contained in the union of the corresponding
old and inserted layers. -/
theorem layer_update_subset_union (H C : Hypergraph V) (a : ℕ) :
    (H.update C).layer a ⊆ H.layer a ∪ C.layer a := by
  intro E hE
  obtain ⟨hEup, hcard⟩ := mem_layer.mp hE
  rcases mem_update.mp hEup with hEold | hEC
  · exact Finset.mem_union_left _ (mem_layer.mpr ⟨hEold.1, hcard⟩)
  · exact Finset.mem_union_right _ (mem_layer.mpr ⟨hEC, hcard⟩)

theorem link_layer_update_subset_union (H C : Hypergraph V) (a : ℕ)
    (L : Finset V) :
    ((H.update C).layer a).link L ⊆
      (H.layer a).link L ∪ (C.layer a).link L := by
  intro F hF
  obtain ⟨E, hE, hLE, hdiff⟩ := mem_link.mp hF
  rcases layer_update_subset_union H C a hE |> Finset.mem_union.mp with hEH | hEC
  · exact Finset.mem_union_left _ (mem_link.mpr ⟨E, hEH, hLE, hdiff⟩)
  · exact Finset.mem_union_right _ (mem_link.mpr ⟨E, hEC, hLE, hdiff⟩)

theorem linkWeight_update_le_add (H C : Hypergraph V) (a : ℕ) (L : Finset V)
    {p : ℝ} (hp : 0 ≤ p) :
    linkWeight p (H.update C) a L ≤
      linkWeight p H a L + linkWeight p C a L := by
  calc
    linkWeight p (H.update C) a L ≤
        Hypergraph.pWeight ((H.layer a).link L ∪ (C.layer a).link L) p :=
      pWeight_mono (link_layer_update_subset_union H C a L) hp
    _ ≤ linkWeight p H a L + linkWeight p C a L :=
      ContainerWeight.pWeight_union_le _ _ hp

omit [DecidableEq V] [Fintype V] in
theorem layer_eq_empty_of_uniform_of_ne {C : Hypergraph V} {u a : ℕ}
    (hC : C.IsUniform u) (hau : a ≠ u) : C.layer a = ∅ := by
  classical
  ext E
  simp only [mem_layer, Finset.notMem_empty, iff_false]
  rintro ⟨hEC, hcard⟩
  exact hau (hcard ▸ hC E hEC)

omit [Fintype V] in
theorem linkWeight_layer_eq_zero_of_uniform_of_ne [Finite V] {C : Hypergraph V} {u a : ℕ}
    (hC : C.IsUniform u) (hau : a ≠ u) (p : ℝ) (L : Finset V) :
    linkWeight p C a L = 0 := by
  classical
  let := Fintype.ofFinite V
  rw [linkWeight, layer_eq_empty_of_uniform_of_ne hC hau]
  have hlink : (∅ : Hypergraph V).link L = ∅ := by
    ext E
    simp [Hypergraph.link]
  rw [hlink, pWeight_empty]

theorem linkWeight_update_le_old_of_uniform_of_ne {H C : Hypergraph V}
    {u a : ℕ} (hC : C.IsUniform u) (hau : a ≠ u) {p : ℝ}
    (hp : 0 ≤ p) (L : Finset V) :
    linkWeight p (H.update C) a L ≤ linkWeight p H a L := by
  have h := linkWeight_update_le_add H C a L hp
  rw [linkWeight_layer_eq_zero_of_uniform_of_ne hC hau p L, add_zero] at h
  exact h

omit [Fintype V] in
theorem Choice.old_link_lt_threshold {H : Hypergraph V} {p : ℝ} {s : ℕ}
    (choice : Choice H p s) (hanti : H.IsAntichain) (hs : 0 < s)
    {b : ℕ} (hb : b < choice.layerIndex) {K : Finset V}
    (hK : K.Nonempty) (hKb : K.card < b) :
    linkWeight p H b K < threshold s := by
  have hb2 : 2 ≤ b := by
    have hKpos : 0 < K.card := Finset.card_pos.mpr hK
    omega
  by_cases hlink : ((H.layer b).link K).Nonempty
  · obtain ⟨F, hF⟩ := hlink
    obtain ⟨E, hE, hKE, -⟩ := mem_link.mp hF
    have hne : K ≠ E := by
      intro hEq
      have hcardE : E.card = b := (mem_layer.mp hE).2
      subst E
      omega
    have hproper : K ⊂ E := Finset.ssubset_iff_subset_ne.mpr ⟨hKE, hne⟩
    have hKnot : K ∉ H := by
      intro hKH
      exact hne (hanti hKH (mem_layer.mp hE).1 hKE)
    exact choice.lower_layer b hb2 hb K hK hKnot ⟨E, hE, hKE⟩
  · have heq : (H.layer b).link K = ∅ := Finset.not_nonempty_iff_eq_empty.mp hlink
    rw [linkWeight, heq, pWeight_empty]
    rw [threshold]
    positivity

omit [DecidableEq V] [Fintype V] in
/-- The singleton rejection family is uniform of rank equal to the seed size. -/
theorem singleton_isUniform (L : Finset V) :
    ({L} : Hypergraph V).IsUniform L.card := by
  intro E hE
  have hEq : E = L := Finset.mem_singleton.mp hE
  subst E
  rfl

omit [Fintype V] in
/-- Link weight inside a singleton replacement is at most `p` below its
uniform rank. -/
theorem linkWeight_singleton_le_p [Finite V] {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {L K : Finset V} (hKcard : K.card < L.card) :
    linkWeight p ({L} : Hypergraph V) L.card K ≤ p := by
  classical
  let := Fintype.ofFinite V
  have hlayer : ({L} : Hypergraph V).layer L.card = {L} :=
    (isUniform_iff_layer_eq ({L} : Hypergraph V) L.card).mp (singleton_isUniform L)
  by_cases hKL : K ⊆ L
  · rw [linkWeight, hlayer, link_singleton_of_subset hKL, pWeight, weight]
    simp only [Finset.sum_singleton]
    rw [Finset.card_sdiff_of_subset hKL]
    have hone : 1 ≤ L.card - K.card := by omega
    simpa using (pow_le_pow_of_le_one hp hp1 hone)
  · rw [linkWeight, hlayer, link_singleton_of_not_subset hKL, pWeight_empty]
    exact hp

theorem two_threshold_eq {s : ℕ} :
    threshold s + threshold s = 1 / (2 * (s : ℝ)) := by
  rw [threshold]
  ring

/-- Rejecting the selected seed preserves all low-link bounds. -/
theorem lowLinks_update_reject {H : Hypergraph V} {p : ℝ} {s : ℕ}
    (hs : 0 < s) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hpThreshold : p ≤ threshold s)
    (hanti : H.IsAntichain) (hlow : LowLinks H p s) (choice : Choice H p s) :
    LowLinks (H.update ({choice.seed} : Hypergraph V)) p s := by
  intro b hbs K hK hKb
  let u := choice.seed.card
  have hCu : ({choice.seed} : Hypergraph V).IsUniform u := singleton_isUniform choice.seed
  have hseedlt : choice.seed.card < choice.layerIndex :=
    seed_card_lt_layer choice.extension choice.seed_not_edge
  by_cases hbu : b = u
  · subst b
    have hold : linkWeight p H u K < threshold s :=
      choice.old_link_lt_threshold hanti hs hseedlt hK hKb
    have hnew : linkWeight p ({choice.seed} : Hypergraph V) u K ≤ threshold s :=
      (linkWeight_singleton_le_p hp hp1 hKb).trans hpThreshold
    have hup := linkWeight_update_le_add H ({choice.seed} : Hypergraph V) u K hp
    have hstrict :
        linkWeight p (H.update ({choice.seed} : Hypergraph V)) u K <
          1 / (2 * (s : ℝ)) := by
      calc
        linkWeight p (H.update ({choice.seed} : Hypergraph V)) u K ≤
            linkWeight p H u K + linkWeight p ({choice.seed} : Hypergraph V) u K := hup
        _ < threshold s + threshold s := add_lt_add_of_lt_of_le hold hnew
        _ = 1 / (2 * (s : ℝ)) := two_threshold_eq
    exact hstrict.le
  · exact (linkWeight_update_le_old_of_uniform_of_ne hCu hbu hp K).trans
      (hlow b hbs K hK hKb)

omit [Fintype V] in
/-- The accepting replacement has the expected lower uniform rank. -/
theorem acceptReplacement_isUniform [Finite V] {H : Hypergraph V} {p : ℝ} {s : ℕ}
    (choice : Choice H p s) :
    ((H.layer choice.layerIndex).link choice.seed).IsUniform
      (choice.layerIndex - choice.seed.card) := by
  classical
  let := Fintype.ofFinite V
  exact
    link_layer_isUniform H choice.layerIndex choice.seed

omit [Fintype V] in
/-- Maximality of the chosen seed controls every lower link inside the
accepting replacement. -/
theorem Choice.accept_link_lt_threshold [Finite V] {H : Hypergraph V} {p : ℝ} {s : ℕ}
    (choice : Choice H p s) (hanti : H.IsAntichain) (hs : 0 < s)
    {K : Finset V} (hK : K.Nonempty)
    (hKcard : K.card < choice.layerIndex - choice.seed.card) :
    linkWeight p ((H.layer choice.layerIndex).link choice.seed)
      (choice.layerIndex - choice.seed.card) K < threshold s := by
  classical
  let := Fintype.ofFinite V
  let C := (H.layer choice.layerIndex).link choice.seed
  let u := choice.layerIndex - choice.seed.card
  have hCu : C.IsUniform u := acceptReplacement_isUniform choice
  have hlayer : C.layer u = C := (isUniform_iff_layer_eq C u).mp hCu
  change linkWeight p C u K < threshold s
  by_cases hlink : (C.layer u).link K |>.Nonempty
  · obtain ⟨F, hF⟩ := hlink
    obtain ⟨G, hG, hKG, -⟩ := mem_link.mp hF
    have hGC : G ∈ C := hlayer ▸ hG
    obtain ⟨E, hE, hseedE, hdiff⟩ := mem_link.mp hGC
    have hGdis : Disjoint G choice.seed := link_edge_disjoint hGC
    have hdis : Disjoint choice.seed K := by
      rw [Finset.disjoint_left]
      intro x hxseed hxK
      exact (Finset.disjoint_left.mp hGdis) (hKG hxK) hxseed
    have hseedUnion : choice.seed ⊂ choice.seed ∪ K := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, ?_⟩
      intro heq
      have hKsub : K ⊆ choice.seed := by
        intro x hxK
        exact heq ▸ Finset.mem_union_right choice.seed hxK
      obtain ⟨x, hxK⟩ := hK
      exact (Finset.disjoint_left.mp hdis) (hKsub hxK) hxK
    have hUnionE : choice.seed ∪ K ⊆ E := by
      apply Finset.union_subset hseedE
      exact hKG.trans (hdiff ▸ Finset.sdiff_subset)
    have hseedle : choice.seed.card ≤ choice.layerIndex := by
      exact (seed_card_lt_layer choice.extension choice.seed_not_edge).le
    have hUnionCard : (choice.seed ∪ K).card < choice.layerIndex := by
      rw [Finset.card_union_of_disjoint hdis]
      omega
    have hUnionNe : choice.seed ∪ K ≠ E := by
      intro heq
      have hEcard : E.card = choice.layerIndex := (mem_layer.mp hE).2
      rw [heq, hEcard] at hUnionCard
      exact (lt_irrefl _ hUnionCard)
    have hUnionNot : choice.seed ∪ K ∉ H := by
      intro hmem
      exact hUnionNe (hanti hmem (mem_layer.mp hE).1 hUnionE)
    have hmax := choice.maximal_seed (choice.seed ∪ K) hseedUnion hUnionNot
      ⟨E, hE, hUnionE⟩
    rw [linkWeight, hlayer]
    change (((H.layer choice.layerIndex).link choice.seed).link K).pWeight p < threshold s
    rw [link_link_of_disjoint (H.layer choice.layerIndex) hdis]
    exact hmax
  · have heq : (C.layer u).link K = ∅ := Finset.not_nonempty_iff_eq_empty.mp hlink
    rw [linkWeight, heq, pWeight_empty]
    rw [threshold]
    positivity

/-- Accepting the selected seed preserves all low-link bounds. -/
theorem lowLinks_update_accept {H : Hypergraph V} {p : ℝ} {s : ℕ}
    (hs : 0 < s) (hp : 0 ≤ p) (hanti : H.IsAntichain)
    (hlow : LowLinks H p s) (choice : Choice H p s) :
    LowLinks
      (H.update ((H.layer choice.layerIndex).link choice.seed)) p s := by
  intro b hbs K hK hKb
  let C := (H.layer choice.layerIndex).link choice.seed
  let u := choice.layerIndex - choice.seed.card
  have hCu : C.IsUniform u := acceptReplacement_isUniform choice
  have hseedlt : choice.seed.card < choice.layerIndex :=
    seed_card_lt_layer choice.extension choice.seed_not_edge
  have hult : u < choice.layerIndex := by
    dsimp [u]
    have hpos : 0 < choice.seed.card := Finset.card_pos.mpr choice.seed_nonempty
    omega
  by_cases hbu : b = u
  · subst b
    have hold : linkWeight p H u K < threshold s :=
      choice.old_link_lt_threshold hanti hs hult hK hKb
    have hnew : linkWeight p C u K < threshold s := by
      exact choice.accept_link_lt_threshold hanti hs hK hKb
    have hup := linkWeight_update_le_add H C u K hp
    have hstrict :
        linkWeight p (H.update ((H.layer choice.layerIndex).link choice.seed)) u K <
          1 / (2 * (s : ℝ)) := by
      calc
        linkWeight p (H.update ((H.layer choice.layerIndex).link choice.seed)) u K =
            linkWeight p (H.update C) u K := rfl
        _ ≤ linkWeight p H u K + linkWeight p C u K := hup
        _ < threshold s + threshold s := add_lt_add hold hnew
        _ = 1 / (2 * (s : ℝ)) := two_threshold_eq
    exact hstrict.le
  · exact (linkWeight_update_le_old_of_uniform_of_ne hCu hbu hp K).trans
      (hlow b hbs K hK hKb)

end ContainerSelector
end Erdos565

end

/-! ### Upstream module `ErdosProblems/Erdos565/Janson.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Weighted Janson parameters for finite hypergraphs

This file contains the deterministic algebra surrounding the Janson parameter used in the
proof of Erdős Problem 565.  An `EdgeWeight H` is represented by a nonnegative function on all
finite vertex sets; only its values on the edges of `H` are observed.  This representation makes
extension by zero to a larger hypergraph completely explicit.

The convention at radius `R = 0` is part of the definition: every hypergraph is
`(p, 0)`-Janson.
-/

namespace Erdos565
namespace Hypergraph

/-! ## Linearity of mass and degree -/

/-! ## Scaling and elementary estimates for `Lambda` -/

/-! ## Extension by zero -/

/-! ## Closure properties of the Janson predicate -/

end Hypergraph
end Erdos565

end

/-! ### Upstream module `ErdosProblems/Erdos565/JansonContainer.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Turning finite covers into non-Janson containers

This file is the deterministic analytic bridge in the Campos--Samotij
container argument.  Its input is an *ordinary finite cover* `C` of a
hypergraph `H`.  If the members of `C` have at least two vertices, then every
edge measure on `H` satisfies

`mass H nu ^ 2 <= pWeight C p * Lambda H p nu`.

Consequently, a cover of `p`-weight at most `R` proves that `H` is not
`(p,R)`-Janson.  The last theorem packages this implication so that the finite
cover theorem can be supplied as a theorem-valued parameter; no container
statement is postulated.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos565/ContainerA.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The finite update kernel for the Campos--Samotij container algorithm

This file isolates the purely finite part of the container algorithm used in
the proof of Erdős problem 565.  A hypergraph is represented by a finite
family of finite subsets.  The central operation replaces every old edge
containing one of a family of new, smaller edges by that family.  We prove
that this operation preserves antichains and input-independence and strictly
increases the generated up-set.  The latter is the termination argument for
the algorithm.

The quantitative link-weight argument is layered on top of this kernel later;
the lemmas here deliberately have no analytic hypotheses.
-/

namespace Erdos565
namespace ContainerA

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite hypergraph on `V`.  This is definitionally the representation
used by `Erdos565.Hypergraph`. -/
abbrev Family (V : Type*) [DecidableEq V] := Hypergraph V

/-- No two distinct edges of the family contain one another. -/
def IsAntichain (H : Family V) : Prop :=
  ∀ ⦃A⦄, A ∈ H → ∀ ⦃B⦄, B ∈ H → A ⊆ B → A = B

/-- Every edge has the prescribed cardinality. -/
def IsUniform (H : Family V) (s : ℕ) : Prop :=
  ∀ ⦃E⦄, E ∈ H → E.card = s

/-- Every edge is nonempty. -/
def HasNonemptyEdges (H : Family V) : Prop :=
  ∀ ⦃E⦄, E ∈ H → E.Nonempty

/-- Every edge has size at most `s`. -/
def IsRankAtMost (H : Family V) (s : ℕ) : Prop :=
  ∀ ⦃E⦄, E ∈ H → E.card ≤ s

/-- The family of all vertex sets which contain an edge of `H`. -/
def upClosure (H : Family V) : Family V :=
  Finset.univ.filter fun A ↦ ∃ E ∈ H, E ⊆ A

/-- The cardinality of the generated up-set.  This is the termination rank. -/
def upRank (H : Family V) : ℕ := (upClosure H).card

/-- The edges of cardinality exactly `a`. -/
def layer (H : Family V) (a : ℕ) : Family V :=
  H.filter fun E ↦ E.card = a

/-- The edges with at least two vertices. -/
def aboveOne (H : Family V) : Family V :=
  H.filter fun E ↦ 2 ≤ E.card

/-- The link at `L`, with `L` removed from each edge that contains it. -/
def link (H : Family V) (L : Finset V) : Family V :=
  (H.filter fun E ↦ L ⊆ E).image fun E ↦ E \ L

/-- A set is independent when it contains no edge of the hypergraph. -/
def Independent (H : Family V) (I : Finset V) : Prop :=
  ∀ ⦃E⦄, E ∈ H → ¬ E ⊆ I

/-- The vertices not forbidden by a singleton edge. -/
def containerVertices (H : Family V) : Finset V :=
  Finset.univ.filter fun v ↦ ({v} : Finset V) ∉ H

/-- `C` covers `H` if every edge of `H` contains an edge of `C`. -/
def Covers (C H : Family V) : Prop :=
  ∀ ⦃E⦄, E ∈ H → ∃ F ∈ C, F ⊆ E

/-- Delete all old edges lying above `F`, then insert `F`. -/
def update (H F : Family V) : Family V :=
  (H.filter fun E ↦ ¬ ∃ A ∈ F, A ⊆ E) ∪ F

/-- Bridge to the shared structural update API. -/
theorem update_eq_hypergraph_update (H F : Family V) :
    update H F = Hypergraph.update H F := by
  exact (Hypergraph.update_eq_filter_union H F).symm

@[simp] theorem mem_upClosure {H : Family V} {A : Finset V} :
    A ∈ upClosure H ↔ ∃ E ∈ H, E ⊆ A := by
  simp [upClosure]

omit [Fintype V] in
@[simp] theorem mem_layer {H : Family V} {a : ℕ} {E : Finset V} :
    E ∈ layer H a ↔ E ∈ H ∧ E.card = a := by
  simp [layer]

omit [Fintype V] in
@[simp] theorem mem_aboveOne {H : Family V} {E : Finset V} :
    E ∈ aboveOne H ↔ E ∈ H ∧ 2 ≤ E.card := by
  simp [aboveOne]

@[simp] theorem mem_containerVertices {H : Family V} {v : V} :
    v ∈ containerVertices H ↔ ({v} : Finset V) ∉ H := by
  simp [containerVertices]

omit [Fintype V] in
theorem mem_link {H : Family V} {L F : Finset V} :
    F ∈ link H L ↔ ∃ E ∈ H, L ⊆ E ∧ E \ L = F := by
  simp only [link, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨E, ⟨hEH, hLE⟩, rfl⟩
    exact ⟨E, hEH, hLE, rfl⟩
  · rintro ⟨E, hEH, hLE, hdiff⟩
    exact ⟨E, ⟨hEH, hLE⟩, hdiff⟩

omit [Fintype V] in
@[simp] theorem mem_update [Finite V] {H F : Family V} {E : Finset V} :
    E ∈ update H F ↔
      (E ∈ H ∧ ¬ ∃ A ∈ F, A ⊆ E) ∨ E ∈ F := by
  classical
  let := Fintype.ofFinite V
  simp [update]

omit [Fintype V] in
theorem IsUniform.isAntichain {H : Family V} {s : ℕ}
    (hH : IsUniform H s) : IsAntichain H := by
  intro A hAH B hBH hAB
  exact Finset.eq_of_subset_of_card_le hAB (by simp [hH hAH, hH hBH])

theorem upClosure_update_superset (H F : Family V) :
    upClosure H ⊆ upClosure (update H F) := by
  intro A hA
  rw [mem_upClosure] at hA ⊢
  obtain ⟨E, hEH, hEA⟩ := hA
  by_cases hdel : ∃ B ∈ F, B ⊆ E
  · obtain ⟨B, hBF, hBE⟩ := hdel
    exact ⟨B, (mem_update.mpr (Or.inr hBF)), hBE.trans hEA⟩
  · exact ⟨E, mem_update.mpr (Or.inl ⟨hEH, hdel⟩), hEA⟩

theorem replacement_mem_upClosure_update {H F : Family V} {A : Finset V}
    (hAF : A ∈ F) : A ∈ upClosure (update H F) := by
  rw [mem_upClosure]
  exact ⟨A, mem_update.mpr (Or.inr hAF), Finset.Subset.rfl⟩

theorem upClosure_update_ssubset {H F : Family V}
    (hF : ∃ A ∈ F, A ∉ upClosure H) :
    upClosure H ⊂ upClosure (update H F) := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨upClosure_update_superset H F, ?_⟩
  obtain ⟨A, hAF, hAold⟩ := hF
  intro heq
  exact hAold (heq ▸ replacement_mem_upClosure_update hAF)

theorem upRank_update_lt {H F : Family V}
    (hF : ∃ A ∈ F, A ∉ upClosure H) :
    upRank H < upRank (update H F) := by
  exact Finset.card_lt_card (upClosure_update_ssubset hF)

theorem upRank_le_univ (H : Family V) : upRank H ≤ Fintype.card (Finset V) := by
  exact Finset.card_le_card (Finset.subset_univ _)

theorem upRank_le_two_pow (H : Family V) : upRank H ≤ 2 ^ Fintype.card V := by
  simpa [Fintype.card_finset] using upRank_le_univ H

/-- A proper subset of an edge of an antichain cannot contain another edge
of that antichain. -/
theorem proper_subset_not_mem_upClosure {H : Family V} (hH : IsAntichain H)
    {A E : Finset V} (hEH : E ∈ H) (hAE : A ⊂ E) : A ∉ upClosure H := by
  intro hA
  obtain ⟨D, hDH, hDA⟩ := mem_upClosure.mp hA
  have hDE : D ⊆ E := hDA.trans hAE.1
  have hDEeq : D = E := hH hDH hEH hDE
  exact hAE.2 (hDEeq ▸ hDA)

theorem update_isAntichain {H F : Family V}
    (hH : IsAntichain H) (hF : IsAntichain F)
    (houtside : ∀ ⦃A⦄, A ∈ F → A ∉ upClosure H) :
    IsAntichain (update H F) := by
  intro A hA B hB hAB
  rw [mem_update] at hA hB
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · exact hH hA.1 hB.1 hAB
  · exfalso
    exact (houtside hB) (mem_upClosure.mpr ⟨A, hA.1, hAB⟩)
  · exfalso
    exact hB.2 ⟨A, hA, hAB⟩
  · exact hF hA hB hAB

omit [Fintype V] in
theorem update_hasNonemptyEdges [Finite V] {H F : Family V}
    (hH : HasNonemptyEdges H) (hF : HasNonemptyEdges F) :
    HasNonemptyEdges (update H F) := by
  classical
  let := Fintype.ofFinite V
  intro E hE
  rw [mem_update] at hE
  exact hE.elim (fun h ↦ hH h.1) (fun h ↦ hF h)

omit [Fintype V] in
theorem update_isRankAtMost [Finite V] {H F : Family V} {s : ℕ}
    (hH : IsRankAtMost H s) (hF : IsRankAtMost F s) :
    IsRankAtMost (update H F) s := by
  classical
  let := Fintype.ofFinite V
  intro E hE
  rw [mem_update] at hE
  exact hE.elim (fun h ↦ hH h.1) (fun h ↦ hF h)

omit [Fintype V] in
theorem Independent.mono_family {H K : Family V} {I : Finset V}
    (hI : Independent K I) (hHK : H ⊆ K) : Independent H I := by
  intro E hEH
  exact hI (hHK hEH)

omit [Fintype V] in
theorem independent_update [Finite V] {H F : Family V} {I : Finset V}
    (hH : Independent H I) (hF : Independent F I) :
    Independent (update H F) I := by
  classical
  let := Fintype.ofFinite V
  intro E hE
  rw [mem_update] at hE
  exact hE.elim (fun h ↦ hH h.1) (fun h ↦ hF h)

omit [Fintype V] in
theorem independent_singleton_family {L I : Finset V} (hLI : ¬ L ⊆ I) :
    Independent ({L} : Family V) I := by
  intro E hE
  simp only [Finset.mem_singleton] at hE
  subst E
  exact hLI

omit [Fintype V] in
theorem independent_link_of_seed_subset [Finite V] {H : Family V} {I L : Finset V}
    (hI : Independent H I) (hLI : L ⊆ I) :
    Independent (link H L) I := by
  classical
  let := Fintype.ofFinite V
  intro F hF hFI
  obtain ⟨E, hEH, hLE, rfl⟩ := mem_link.mp hF
  apply hI hEH
  intro x hxE
  by_cases hxL : x ∈ L
  · exact hLI hxL
  · exact hFI (Finset.mem_sdiff.mpr ⟨hxE, hxL⟩)

theorem independent_implies_subset_container {H : Family V} {I : Finset V}
    (hI : Independent H I) : I ⊆ containerVertices H := by
  intro v hvI
  rw [mem_containerVertices]
  intro hsv
  exact hI hsv (by simpa using hvI)

theorem aboveOne_subset_container {H : Family V} (hH : IsAntichain H) :
    ∀ ⦃E⦄, E ∈ aboveOne H → E ⊆ containerVertices H := by
  intro E hE v hvE
  obtain ⟨hEH, hEcard⟩ := mem_aboveOne.mp hE
  rw [mem_containerVertices]
  intro hsv
  have heq : ({v} : Finset V) = E := hH hsv hEH (by simpa using hvE)
  have : E.card = 1 := by simp [← heq]
  omega

theorem cover_aboveOne_of_upClosure {H₀ H : Family V}
    (hup : upClosure H₀ ⊆ upClosure H) (hne : HasNonemptyEdges H) :
    Covers (aboveOne H)
      (H₀.filter fun E ↦ E ⊆ containerVertices H) := by
  intro E hE
  have hEH₀ : E ∈ H₀ := (Finset.mem_filter.mp hE).1
  have hEC : E ⊆ containerVertices H := (Finset.mem_filter.mp hE).2
  have hEup₀ : E ∈ upClosure H₀ := mem_upClosure.mpr ⟨E, hEH₀, Finset.Subset.rfl⟩
  obtain ⟨L, hLH, hLE⟩ := mem_upClosure.mp (hup hEup₀)
  have hLcard : 2 ≤ L.card := by
    have hpos : 0 < L.card := Finset.card_pos.mpr (hne hLH)
    have hneone : L.card ≠ 1 := by
      intro hcard
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
      have hvE : v ∈ E := hLE (by simp)
      exact (mem_containerVertices.mp (hEC hvE)) hLH
    omega
  exact ⟨L, mem_aboveOne.mpr ⟨hLH, hLcard⟩, hLE⟩

omit [Fintype V] in
theorem link_layer_isUniform [Finite V] (H : Family V) (a : ℕ) (L : Finset V) :
    IsUniform (link (layer H a) L) (a - L.card) := by
  classical
  let := Fintype.ofFinite V
  intro F hF
  obtain ⟨E, hE, hLE, rfl⟩ := mem_link.mp hF
  rw [Finset.card_sdiff_of_subset hLE, (mem_layer.mp hE).2]

omit [Fintype V] in
theorem link_layer_isAntichain [Finite V] (H : Family V) (a : ℕ) (L : Finset V) :
    IsAntichain (link (layer H a) L) := by
  classical
  let := Fintype.ofFinite V
  exact
    (link_layer_isUniform H a L).isAntichain

omit [Fintype V] in
theorem link_layer_hasNonemptyEdges [Finite V] {H : Family V} {a : ℕ} {L : Finset V}
    (hLnot : L ∉ H) : HasNonemptyEdges (link (layer H a) L) := by
  classical
  let := Fintype.ofFinite V
  intro F hF
  obtain ⟨E, hE, hLE, hEF⟩ := mem_link.mp hF
  subst F
  rw [Finset.sdiff_nonempty]
  intro hEL
  have hEq : E = L := Finset.Subset.antisymm hEL hLE
  exact hLnot (hEq ▸ (mem_layer.mp hE).1)

omit [Fintype V] in
theorem link_layer_edges_proper_old [Finite V] {H : Family V} {a : ℕ} {L F : Finset V}
    (hL : L.Nonempty) (hF : F ∈ link (layer H a) L) :
    ∃ E ∈ H, F ⊂ E := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨E, hE, hLE, rfl⟩ := mem_link.mp hF
  refine ⟨E, (mem_layer.mp hE).1, Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.sdiff_subset, ?_⟩⟩
  intro hEq
  obtain ⟨v, hvL⟩ := hL
  have hvE : v ∈ E := hLE hvL
  have hvDiff : v ∈ E \ L := hEq.symm ▸ hvE
  exact (Finset.mem_sdiff.mp hvDiff).2 hvL

theorem link_layer_outside_upClosure {H : Family V} {a : ℕ} {L : Finset V}
    (hH : IsAntichain H) (hL : L.Nonempty) :
    ∀ ⦃F⦄, F ∈ link (layer H a) L → F ∉ upClosure H := by
  intro F hF
  obtain ⟨E, hEH, hFE⟩ := link_layer_edges_proper_old hL hF
  exact proper_subset_not_mem_upClosure hH hEH hFE

theorem seed_outside_upClosure {H : Family V} {a : ℕ} {L : Finset V}
    (hH : IsAntichain H) (hLnot : L ∉ H)
    (hext : ∃ E ∈ layer H a, L ⊆ E) : L ∉ upClosure H := by
  obtain ⟨E, hE, hLE⟩ := hext
  have hne : L ≠ E := by
    intro hEq
    exact hLnot (hEq ▸ (mem_layer.mp hE).1)
  exact proper_subset_not_mem_upClosure hH (mem_layer.mp hE).1
    (Finset.ssubset_iff_subset_ne.mpr ⟨hLE, hne⟩)

omit [Fintype V] in
theorem seed_rank_lt [Finite V] {H : Family V} {a : ℕ} {L : Finset V}
    (hext : ∃ E ∈ layer H a, L ⊆ E) (hLnot : L ∉ H) : L.card < a := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨E, hE, hLE⟩ := hext
  have hproper : L ⊂ E := Finset.ssubset_iff_subset_ne.mpr ⟨hLE, by
    intro hEq
    exact hLnot (hEq ▸ (mem_layer.mp hE).1)⟩
  simpa [(mem_layer.mp hE).2] using Finset.card_lt_card hproper

/-- The two branches of a container-algorithm round. -/
inductive Branch where
  | accept
  | reject
  deriving DecidableEq

/-- A state records the current antichain and the accumulated fingerprint. -/
structure State (V : Type*) [DecidableEq V] where
  family : Family V
  fingerprint : Finset V
  acceptCount : ℕ

/-- The replacement family selected at a round. -/
def replacement (H : Family V) (a : ℕ) (L : Finset V) : Branch → Family V
  | .accept => link (layer H a) L
  | .reject => {L}

omit [Fintype V] in
theorem replacement_isAntichain [Finite V] {H : Family V} {a : ℕ} {L : Finset V}
    (_ : IsAntichain H) (b : Branch) :
    IsAntichain (replacement H a L b) := by
  classical
  let := Fintype.ofFinite V
  cases b with
  | accept => exact link_layer_isAntichain H a L
  | reject =>
      intro A hA B hB _
      simp only [replacement, Finset.mem_singleton] at hA hB
      subst A
      exact hB.symm

omit [Fintype V] in
theorem replacement_hasNonemptyEdges [Finite V] {H : Family V} {a : ℕ} {L : Finset V}
    (hL : L.Nonempty) (hLnot : L ∉ H) (b : Branch) :
    HasNonemptyEdges (replacement H a L b) := by
  classical
  let := Fintype.ofFinite V
  cases b with
  | accept => exact link_layer_hasNonemptyEdges hLnot
  | reject =>
      intro A hA
      simp only [replacement, Finset.mem_singleton] at hA
      simpa [hA] using hL

theorem replacement_outside_upClosure {H : Family V} {a : ℕ} {L : Finset V}
    (hH : IsAntichain H) (hL : L.Nonempty) (hLnot : L ∉ H)
    (hext : ∃ E ∈ layer H a, L ⊆ E) (b : Branch) :
    ∀ ⦃F⦄, F ∈ replacement H a L b → F ∉ upClosure H := by
  cases b with
  | accept => exact link_layer_outside_upClosure hH hL
  | reject =>
      intro F hF
      simp only [replacement, Finset.mem_singleton] at hF
      subst F
      exact seed_outside_upClosure hH hLnot hext

omit [Fintype V] in
theorem replacement_nonempty [Finite V] {H : Family V} {a : ℕ} {L : Finset V}
    (_ : L ∉ H) (hext : ∃ E ∈ layer H a, L ⊆ E) (b : Branch) :
    (replacement H a L b).Nonempty := by
  classical
  let := Fintype.ofFinite V
  cases b with
  | reject => simp [replacement]
  | accept =>
      obtain ⟨E, hE, hLE⟩ := hext
      refine ⟨E \ L, ?_⟩
      exact mem_link.mpr ⟨E, hE, hLE, rfl⟩

omit [Fintype V] in
theorem replacement_isRankAtMost [Finite V] {H : Family V} {a s : ℕ} {L : Finset V}
    (has : a ≤ s) (hLnot : L ∉ H)
    (hext : ∃ E ∈ layer H a, L ⊆ E) (b : Branch) :
    IsRankAtMost (replacement H a L b) s := by
  classical
  let := Fintype.ofFinite V
  cases b with
  | accept =>
      intro F hF
      rw [link_layer_isUniform H a L hF]
      exact (Nat.sub_le a L.card).trans has
  | reject =>
      intro F hF
      simp only [replacement, Finset.mem_singleton] at hF
      subst F
      exact (seed_rank_lt hext hLnot).le.trans has

/-- One explicit state update. -/
def State.next (st : State V) (a : ℕ) (L : Finset V) (b : Branch) : State V where
  family := update st.family (replacement st.family a L b)
  fingerprint := match b with
    | .accept => st.fingerprint ∪ L
    | .reject => st.fingerprint
  acceptCount := match b with
    | .accept => st.acceptCount + 1
    | .reject => st.acceptCount

/-- The combinatorial information attached to a nonterminal round.  The
weight threshold is used only to prove `extension`; all structural invariants
below need no real arithmetic. -/
structure Round (st : State V) (I : Finset V) (s : ℕ) where
  layerIndex : ℕ
  seed : Finset V
  branch : Branch
  two_le_layer : 2 ≤ layerIndex
  layer_le_rank : layerIndex ≤ s
  seed_nonempty : seed.Nonempty
  seed_not_edge : seed ∉ st.family
  extension : ∃ E ∈ layer st.family layerIndex, seed ⊆ E
  branch_spec : branch = .accept ↔ seed ⊆ I

/-- The layer and seed are selected from the current family alone; the input
`I` decides only whether the round is accepted. -/
structure SeedChoice (H : Family V) (s : ℕ) where
  layerIndex : ℕ
  seed : Finset V
  two_le_layer : 2 ≤ layerIndex
  layer_le_rank : layerIndex ≤ s
  seed_nonempty : seed.Nonempty
  seed_not_edge : seed ∉ H
  extension : ∃ E ∈ layer H layerIndex, seed ⊆ E

def linkWeight (p : ℝ) (H : Family V) (a : ℕ) (L : Finset V) : ℝ :=
  (Hypergraph.layer H a).link L |>.pWeight p

noncomputable def linkThreshold (s : ℕ) : ℝ := 1 / (4 * (s : ℝ))

/-- A layer/seed pair meeting the algorithm's link-weight threshold. -/
structure Candidate (H : Family V) (p : ℝ) (s : ℕ) extends SeedChoice H s where
  heavy : linkThreshold s ≤ linkWeight p H layerIndex seed

/-- A candidate with least layer and inclusion-maximal seed within that
layer.  Maximality is encoded in the precise numerical form used by the
low-link induction. -/
structure AlgorithmChoice (H : Family V) (p : ℝ) (s : ℕ)
    extends Candidate H p s where
  lower_layer : ∀ b, 2 ≤ b → b < layerIndex → ∀ K : Finset V,
    K.Nonempty → K ∉ H → (∃ E ∈ layer H b, K ⊆ E) →
      linkWeight p H b K < linkThreshold s
  maximal_seed : ∀ K : Finset V, seed ⊂ K → K ∉ H →
    (∃ E ∈ layer H layerIndex, K ⊆ E) →
      linkWeight p H layerIndex K < linkThreshold s

/-- Bridge the shared canonical-selector choice into the state-machine API. -/
def AlgorithmChoice.ofShared {H : Family V} {p : ℝ} {s : ℕ}
    (choice : ContainerSelector.Choice H p s) : AlgorithmChoice H p s where
  layerIndex := choice.layerIndex
  seed := choice.seed
  two_le_layer := choice.two_le_layer
  layer_le_rank := choice.layer_le_rank
  seed_nonempty := choice.seed_nonempty
  seed_not_edge := choice.seed_not_edge
  extension := choice.extension
  heavy := by
    simpa [linkThreshold, ContainerSelector.threshold, linkWeight,
      ContainerSelector.linkWeight] using choice.heavy
  lower_layer := by
    intro b hb hba K hK hKnot hKext
    simpa [linkThreshold, ContainerSelector.threshold, linkWeight,
      ContainerSelector.linkWeight] using
      choice.lower_layer b hb hba K hK hKnot hKext
  maximal_seed := by
    intro K hK hKnot hKext
    simpa [linkThreshold, ContainerSelector.threshold, linkWeight,
      ContainerSelector.linkWeight] using choice.maximal_seed K hK hKnot hKext

def branchFor (I L : Finset V) : Branch :=
  if L ⊆ I then .accept else .reject

omit [Fintype V] in
@[simp] theorem branchFor_eq_accept_iff {I L : Finset V} :
    branchFor I L = .accept ↔ L ⊆ I := by
  simp [branchFor]

def SeedChoice.toRound {H : Family V} {s : ℕ} (choice : SeedChoice H s)
    (st : State V) (hfamily : st.family = H) (I : Finset V) : Round st I s where
  layerIndex := choice.layerIndex
  seed := choice.seed
  branch := branchFor I choice.seed
  two_le_layer := choice.two_le_layer
  layer_le_rank := choice.layer_le_rank
  seed_nonempty := choice.seed_nonempty
  seed_not_edge := hfamily ▸ choice.seed_not_edge
  extension := hfamily ▸ choice.extension
  branch_spec := branchFor_eq_accept_iff

/-- State invariants maintained throughout the execution on input `I`. -/
structure Invariant (H₀ : Family V) (I : Finset V) (s : ℕ) (st : State V) : Prop where
  family_antichain : IsAntichain st.family
  family_nonempty : HasNonemptyEdges st.family
  family_bounded : IsRankAtMost st.family s
  fingerprint_subset : st.fingerprint ⊆ I
  fingerprint_card_le : st.fingerprint.card ≤ s * st.acceptCount
  input_independent : Independent st.family I
  initial_upClosure : upClosure H₀ ⊆ upClosure st.family

/-- Initial state for the algorithm. -/
def initialState (H : Family V) : State V where
  family := H
  fingerprint := ∅
  acceptCount := 0

theorem initial_invariant {H : Family V} {I : Finset V} {s : ℕ}
    (hs : 0 < s) (huniform : IsUniform H s) (hI : Independent H I) :
    Invariant H I s (initialState H) := by
  refine ⟨huniform.isAntichain, ?_, ?_, by simp [initialState], by simp [initialState], hI,
    Finset.Subset.rfl⟩
  · intro E hE
    exact Finset.card_pos.mp (by simpa [huniform hE] using hs)
  · intro E hE
    exact (huniform hE).le

theorem Invariant.input_subset_container {H₀ : Family V} {I : Finset V}
    {s : ℕ} {st : State V} (hinv : Invariant H₀ I s st) :
    I ⊆ containerVertices st.family :=
  independent_implies_subset_container hinv.input_independent

theorem Invariant.output_cover {H₀ : Family V} {I : Finset V}
    {s : ℕ} {st : State V} (hinv : Invariant H₀ I s st) :
    Covers (aboveOne st.family)
      (H₀.filter fun E ↦ E ⊆ containerVertices st.family) :=
  cover_aboveOne_of_upClosure hinv.initial_upClosure hinv.family_nonempty

theorem Invariant.cover_edges_in_container {H₀ : Family V} {I : Finset V}
    {s : ℕ} {st : State V} (hinv : Invariant H₀ I s st) :
    ∀ ⦃E⦄, E ∈ aboveOne st.family → E ⊆ containerVertices st.family :=
  aboveOne_subset_container hinv.family_antichain

theorem Round.next_rank_gt {st : State V} {I : Finset V} {s : ℕ}
    (hinv : Invariant H₀ I s st) (rd : Round st I s) :
    upRank st.family <
      upRank (st.next rd.layerIndex rd.seed rd.branch).family := by
  apply upRank_update_lt
  obtain ⟨F, hF⟩ := replacement_nonempty rd.seed_not_edge rd.extension rd.branch
  exact ⟨F, hF,
    replacement_outside_upClosure hinv.family_antichain rd.seed_nonempty
      rd.seed_not_edge rd.extension rd.branch hF⟩

omit [Fintype V] in
theorem fingerprint_subset_next_of_accept {st : State V} {a : ℕ} {L I : Finset V}
    (hS : st.fingerprint ⊆ I) (hL : L ⊆ I) :
    (st.next a L .accept).fingerprint ⊆ I := by
  intro v hv
  simp only [State.next, Finset.mem_union] at hv
  exact hv.elim (fun h ↦ hS h) (fun h ↦ hL h)

omit [Fintype V] in
theorem fingerprint_mono_next (st : State V) (a : ℕ) (L : Finset V) (b : Branch) :
    st.fingerprint ⊆ (st.next a L b).fingerprint := by
  cases b <;> simp [State.next]

omit [Fintype V] in
theorem independent_next_accept [Finite V] {st : State V} {a : ℕ} {L I : Finset V}
    (hI : Independent st.family I) (hLI : L ⊆ I) :
    Independent (st.next a L .accept).family I := by
  classical
  let := Fintype.ofFinite V
  apply independent_update hI
  apply independent_link_of_seed_subset
    (hI.mono_family (by intro E hE; exact (mem_layer.mp hE).1)) hLI

omit [Fintype V] in
theorem independent_next_reject [Finite V] {st : State V} {a : ℕ} {L I : Finset V}
    (hI : Independent st.family I) (hLI : ¬ L ⊆ I) :
    Independent (st.next a L .reject).family I := by
  classical
  let := Fintype.ofFinite V
  exact independent_update hI (independent_singleton_family hLI)

theorem Round.next_invariant {st : State V} {I : Finset V} {s : ℕ}
    (hinv : Invariant H₀ I s st) (rd : Round st I s) :
    Invariant H₀ I s (st.next rd.layerIndex rd.seed rd.branch) := by
  have hout := replacement_outside_upClosure hinv.family_antichain rd.seed_nonempty
    rd.seed_not_edge rd.extension rd.branch
  have hrepanti := replacement_isAntichain (a := rd.layerIndex) (L := rd.seed)
    hinv.family_antichain rd.branch
  have hrepnonempty := replacement_hasNonemptyEdges (a := rd.layerIndex)
    rd.seed_nonempty rd.seed_not_edge rd.branch
  have hrepbounded := replacement_isRankAtMost rd.layer_le_rank rd.seed_not_edge
    rd.extension rd.branch
  refine ⟨update_isAntichain hinv.family_antichain hrepanti hout,
    update_hasNonemptyEdges hinv.family_nonempty hrepnonempty,
    update_isRankAtMost hinv.family_bounded hrepbounded, ?_, ?_, ?_,
    hinv.initial_upClosure.trans (upClosure_update_superset _ _)⟩
  · cases hb : rd.branch with
    | accept =>
        exact fingerprint_subset_next_of_accept hinv.fingerprint_subset
          (rd.branch_spec.mp hb)
    | reject => simpa [State.next, hb] using hinv.fingerprint_subset
  · cases hb : rd.branch with
    | accept =>
        have hseed : rd.seed.card ≤ s :=
          (seed_rank_lt rd.extension rd.seed_not_edge).le.trans rd.layer_le_rank
        have hunion : (st.fingerprint ∪ rd.seed).card ≤
            st.fingerprint.card + rd.seed.card :=
          Finset.card_union_le st.fingerprint rd.seed
        simp only [State.next]
        calc
          (st.fingerprint ∪ rd.seed).card ≤
              st.fingerprint.card + rd.seed.card := hunion
          _ ≤ s * st.acceptCount + s := Nat.add_le_add hinv.fingerprint_card_le hseed
          _ = s * (st.acceptCount + 1) := by rw [Nat.mul_add]; simp
    | reject => simpa [State.next, hb] using hinv.fingerprint_card_le
  · cases hb : rd.branch with
    | accept =>
        exact independent_next_accept hinv.input_independent (rd.branch_spec.mp hb)
    | reject =>
        apply independent_next_reject hinv.input_independent
        intro hseed
        have : rd.branch = .accept := rd.branch_spec.mpr hseed
        simp [hb] at this

/-- A deterministic choice of a legal round at every nonterminal state. -/
structure Oracle (I : Finset V) (s : ℕ) where
  terminal : State V → Prop
  decision : ∀ st, Decidable (terminal st)
  choose : ∀ st, ¬ terminal st → Round st I s

/-- A canonical selector: terminality and the chosen `(layer, seed)` depend
only on the current family, never on the input independent set or the current
fingerprint. -/
structure Selector (s : ℕ) where
  terminal : Family V → Prop
  decision : ∀ H, Decidable (terminal H)
  choose : ∀ H, ¬ terminal H → SeedChoice H s

/-- Terminality for the concrete weighted algorithm.  The two defensive
disjuncts make the selector total on arbitrary families; on states satisfying
`Invariant` they are impossible, so this is exactly the stopping inequality. -/
def algorithmTerminal (p : ℝ) (s : ℕ) (H : Family V) : Prop :=
  ContainerSelector.Stop p H ∨ ¬ IsAntichain H ∨ ¬ IsRankAtMost H s

noncomputable instance algorithmTerminalDecidable (p : ℝ) (s : ℕ) (H : Family V) :
    Decidable (algorithmTerminal p s H) := Classical.propDecidable _

/-- The shared least-layer, maximal-seed choice at a concrete nonterminal
family. -/
noncomputable def selectedSharedChoice (p : ℝ) (s : ℕ) (hs : 0 < s)
    (hp : 0 < p)
    (H : Family V) (hterminal : ¬ algorithmTerminal p s H) :
    ContainerSelector.Choice H p s := by
  have hstop : ¬ ContainerSelector.Stop p H := fun h => hterminal (Or.inl h)
  have hanti : IsAntichain H := by
    by_contra h
    exact hterminal (Or.inr (Or.inl h))
  have hbounded : IsRankAtMost H s := by
    by_contra h
    exact hterminal (Or.inr (Or.inr h))
  exact (ContainerSelector.canonicalSelector (V := V) p s hs hp).choose H
    hanti hbounded hstop

/-- The same choice transported to the local state-machine structures. -/
noncomputable def selectedChoice (p : ℝ) (s : ℕ) (hs : 0 < s) (hp : 0 < p)
    (H : Family V) (hterminal : ¬ algorithmTerminal p s H) :
    AlgorithmChoice H p s :=
  AlgorithmChoice.ofShared (selectedSharedChoice p s hs hp H hterminal)

/-- The concrete deterministic selector.  Its layer and seed depend only on
the current family; the independent input is consulted later only to choose
the accept/reject branch. -/
noncomputable def algorithmSelector (p : ℝ) (s : ℕ) (hs : 0 < s) (hp : 0 < p) :
    Selector (V := V) s where
  terminal := algorithmTerminal p s
  decision := fun H => algorithmTerminalDecidable p s H
  choose H h := (selectedChoice p s hs hp H h).toSeedChoice

theorem algorithmTerminal_iff_stop_of_invariant {H₀ : Family V} {I : Finset V}
    {s : ℕ} {st : State V} (hinv : Invariant H₀ I s st) (p : ℝ) :
    algorithmTerminal p s st.family ↔ ContainerSelector.Stop p st.family := by
  simp [algorithmTerminal, hinv.family_antichain, hinv.family_bounded]

def Selector.toOracle {s : ℕ} (selector : Selector (V := V) s)
    (I : Finset V) : Oracle I s where
  terminal st := selector.terminal st.family
  decision st := selector.decision st.family
  choose st h := (selector.choose st.family h).toRound st rfl I

/-- Apply the oracle's chosen round, fixing terminal states. -/
def Oracle.next {I : Finset V} {s : ℕ} (O : Oracle I s) (st : State V) : State V :=
  letI : Decidable (O.terminal st) := O.decision st
  if h : O.terminal st then st
  else
    let rd := O.choose st h
    st.next rd.layerIndex rd.seed rd.branch

omit [Fintype V] in
theorem Oracle.next_eq_of_terminal {I : Finset V} {s : ℕ} (O : Oracle I s)
    {st : State V} (hst : O.terminal st) : O.next st = st := by
  simp [Oracle.next, hst]

omit [Fintype V] in
theorem Oracle.next_eq_round_of_not_terminal {I : Finset V} {s : ℕ}
    (O : Oracle I s) {st : State V} (hst : ¬ O.terminal st) :
    O.next st =
      st.next (O.choose st hst).layerIndex (O.choose st hst).seed
        (O.choose st hst).branch := by
  simp [Oracle.next, hst]

theorem Oracle.next_invariant {I : Finset V} {s : ℕ} (O : Oracle I s)
    {H₀ : Family V} {st : State V} (hinv : Invariant H₀ I s st) :
    Invariant H₀ I s (O.next st) := by
  by_cases hst : O.terminal st
  · rwa [O.next_eq_of_terminal hst]
  · rw [O.next_eq_round_of_not_terminal hst]
    exact (O.choose st hst).next_invariant hinv

theorem Oracle.invariant_run {I : Finset V} {s : ℕ} (O : Oracle I s)
    {H₀ : Family V} {st : State V} (hinv : Invariant H₀ I s st) :
    ∀ fuel, Invariant H₀ I s
      (@ContainerFuel.run (State V) O.terminal O.decision O.next fuel st) := by
  let : DecidablePred O.terminal := O.decision
  intro fuel
  induction fuel generalizing st with
  | zero => simpa using hinv
  | succ fuel ih =>
      by_cases hst : O.terminal st
      · rw [ContainerFuel.run_succ_of_terminal O.terminal O.next hst]
        exact hinv
      · rw [ContainerFuel.run_succ_of_not_terminal O.terminal O.next hst]
        exact ih (O.next_invariant hinv)

/-! ## Quantitative invariants for the concrete selector -/

omit [Fintype V] in
/-- An `s`-uniform initial family has no lower layers, hence satisfies the
low-link invariant. -/
theorem lowLinks_initial {H : Family V} {p : ℝ} {s : ℕ} (hs : 0 < s)
    (huniform : IsUniform H s) : ContainerSelector.LowLinks H p s := by
  intro a has L hL hLa
  have hlayer : Hypergraph.layer H a = ∅ := by
    ext E
    simp only [Hypergraph.mem_layer, Finset.notMem_empty, iff_false]
    rintro ⟨hEH, hcard⟩
    have := huniform hEH
    omega
  rw [ContainerSelector.linkWeight, hlayer]
  have hlink : Hypergraph.link (∅ : Hypergraph V) L = ∅ := by
    ext E
    simp [Hypergraph.link]
  rw [hlink, Hypergraph.pWeight_empty]
  positivity

omit [Fintype V] in
/-- A strict link of an `a`-uniform layer is empty unless the seed has
cardinality strictly below `a`. -/
theorem strictLink_layer_eq_empty_of_not_card_lt (H : Family V) (a : ℕ)
    (L : Finset V) (hLa : ¬ L.card < a) :
    (Hypergraph.layer H a).strictLink L = ∅ := by
  ext F
  simp only [Finset.notMem_empty, iff_false]
  intro hF
  obtain ⟨hne, E, hE, hLE, hdiff⟩ := Hypergraph.mem_strictLink.mp hF
  have hproper : L ⊂ E := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hLE, ?_⟩
    intro hEq
    have : E \ L = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr
      (hEq ▸ Finset.Subset.rfl)
    exact hne (hdiff ▸ this)
  have hcard := Finset.card_lt_card hproper
  have hEa : E.card = a := (Hypergraph.mem_layer.mp hE).2
  omega

omit [Fintype V] in
/-- Summing the layerwise low-link invariant gives the half-weight bound
needed by the deletion charging argument. -/
theorem lowLinks_strictBelow_le_half [Finite V] {H : Family V} {p : ℝ} {s : ℕ}
    (hs : 0 < s) (hp : 0 ≤ p) (hlow : ContainerSelector.LowLinks H p s)
    {L : Finset V} (hL : L.Nonempty) :
    ((ContainerWeight.belowRank H s).strictLink L).pWeight p ≤ 1 / 2 := by
  classical
  let := Fintype.ofFinite V
  apply ContainerWeight.pWeight_strictLink_belowRank_le_half H L hs hp
  intro a ha
  have has : a < s := Finset.mem_range.mp ha
  by_cases hLa : L.card < a
  · rw [ContainerWeight.strictLink_layer_eq_link_of_card_lt hLa]
    exact hlow a has L hL hLa
  · rw [strictLink_layer_eq_empty_of_not_card_lt H a L hLa,
      Hypergraph.pWeight_empty]
    positivity

omit [Fintype V] in
/-- Every inserted edge has rank strictly below the selected layer. -/
theorem replacement_card_lt_layer [Finite V] {H : Family V} {p : ℝ} {s : ℕ}
    (choice : AlgorithmChoice H p s) (b : Branch) {E : Finset V}
    (hE : E ∈ replacement H choice.layerIndex choice.seed b) :
    E.card < choice.layerIndex := by
  classical
  let := Fintype.ofFinite V
  cases b with
  | accept =>
      rw [link_layer_isUniform H choice.layerIndex choice.seed hE]
      have hpos : 0 < choice.seed.card := Finset.card_pos.mpr choice.seed_nonempty
      have hseedlt : choice.seed.card < choice.layerIndex :=
        seed_rank_lt choice.extension choice.seed_not_edge
      omega
  | reject =>
      simp only [replacement, Finset.mem_singleton] at hE
      subst E
      exact seed_rank_lt choice.extension choice.seed_not_edge

omit [Fintype V] in
/-- The below-rank weight inequality for one concrete round.  Rejecting a
seed is nondecreasing; accepting it gains at least `1/(8s)`. -/
theorem below_step_gain [Finite V] {H : Family V} {p : ℝ} {s : ℕ}
    (hs : 0 < s) (hp : 0 ≤ p) (hanti : IsAntichain H)
    (hlow : ContainerSelector.LowLinks H p s)
    (choice : ContainerSelector.Choice H p s) (b : Branch) :
    (ContainerWeight.belowRank H s).pWeight p +
        (if b = .accept then 1 / (8 * (s : ℝ)) else 0) ≤
      (ContainerWeight.belowRank
        (update H (replacement H choice.layerIndex choice.seed b)) s).pWeight p := by
  classical
  let := Fintype.ofFinite V
  let localChoice : AlgorithmChoice H p s := AlgorithmChoice.ofShared choice
  let C : Family V := replacement H choice.layerIndex choice.seed b
  let HB : Family V := ContainerWeight.belowRank H s
  let D : Family V := ContainerWeight.removedBy HB C
  let K : Family V := ContainerWeight.belowRank (update H C) s
  have houtside : ∀ F ∈ C, F ∉ upClosure H := by
    intro F hF
    exact replacement_outside_upClosure hanti localChoice.seed_nonempty
      localChoice.seed_not_edge localChoice.extension b hF
  have hCcard : ∀ F ∈ C, F.card < s := by
    intro F hF
    exact (replacement_card_lt_layer localChoice b hF).trans_le choice.layer_le_rank
  have hDH : D ⊆ HB := by
    intro E hE
    exact (ContainerWeight.mem_removedBy.mp hE).1
  have hkeep : HB \ D ⊆ K := by
    intro E hE
    obtain ⟨hEHB, hEnD⟩ := Finset.mem_sdiff.mp hE
    obtain ⟨hEH, hEcard⟩ := ContainerWeight.mem_belowRank.mp hEHB
    have hnorem : ¬ ∃ F ∈ C, F ⊆ E := by
      intro hex
      exact hEnD (ContainerWeight.mem_removedBy.mpr ⟨hEHB, hex⟩)
    exact ContainerWeight.mem_belowRank.mpr
      ⟨mem_update.mpr (Or.inl ⟨hEH, hnorem⟩), hEcard⟩
  have hinsert : C ⊆ K := by
    intro F hF
    exact ContainerWeight.mem_belowRank.mpr
      ⟨mem_update.mpr (Or.inr hF), hCcard F hF⟩
  have hdis : Disjoint (HB \ D) C := by
    rw [Finset.disjoint_left]
    intro F hFold hFC
    have hFH : F ∈ H :=
      (ContainerWeight.mem_belowRank.mp (Finset.mem_sdiff.mp hFold).1).1
    exact (houtside F hFC) (mem_upClosure.mpr ⟨F, hFH, Finset.Subset.rfl⟩)
  have hout : ∀ F ∈ C, F ∉ HB := by
    intro F hFC hFHB
    have hFH := (ContainerWeight.mem_belowRank.mp hFHB).1
    exact (houtside F hFC) (mem_upClosure.mpr ⟨F, hFH, Finset.Subset.rfl⟩)
  have hremoved : D.pWeight p ≤ (1 / 2 : ℝ) * C.pWeight p := by
    apply ContainerWeight.pWeight_removedBy_le_half_mul hp hout
    intro F hFC
    exact lowLinks_strictBelow_le_half hs hp hlow
      (replacement_hasNonemptyEdges localChoice.seed_nonempty
        localChoice.seed_not_edge b hFC)
  have hbase : HB.pWeight p + C.pWeight p - D.pWeight p ≤ K.pWeight p :=
    ContainerWeight.pWeight_retained_inserted_le hp hDH hkeep hinsert hdis
  cases b with
  | reject =>
      rw [if_neg (by decide : Branch.reject ≠ Branch.accept)]
      have hCnonneg : 0 ≤ C.pWeight p := Hypergraph.pWeight_nonneg C hp
      nlinarith
  | accept =>
      rw [if_pos rfl]
      apply ContainerWeight.accepting_step_gain hs hp hDH hkeep hinsert hdis hremoved
      simpa [C, replacement, ContainerSelector.threshold,
        ContainerSelector.linkWeight, link, layer, Hypergraph.link,
        Hypergraph.layer] using choice.heavy

theorem p_le_one_of_le_container_bound {p : ℝ} {s : ℕ} (hs : 0 < s)
    (hpmax : p ≤ 1 / (8 * (s : ℝ) ^ 2)) : p ≤ 1 := by
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hden : (1 : ℝ) ≤ 8 * (s : ℝ) ^ 2 := by nlinarith [sq_nonneg (s : ℝ)]
  calc
    p ≤ 1 / (8 * (s : ℝ) ^ 2) := hpmax
    _ ≤ 1 / 1 := one_div_le_one_div_of_le (by norm_num) hden
    _ = 1 := by norm_num

theorem p_le_threshold_of_le_container_bound {p : ℝ} {s : ℕ} (hs : 0 < s)
    (hpmax : p ≤ 1 / (8 * (s : ℝ) ^ 2)) :
    p ≤ ContainerSelector.threshold s := by
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hpos : (0 : ℝ) < 4 * s := by positivity
  have hden : (4 : ℝ) * s ≤ 8 * s ^ 2 := by nlinarith [sq_nonneg ((s : ℝ) - 1)]
  calc
    p ≤ 1 / (8 * (s : ℝ) ^ 2) := hpmax
    _ ≤ 1 / (4 * (s : ℝ)) := one_div_le_one_div_of_le hpos hden
    _ = ContainerSelector.threshold s := by rw [ContainerSelector.threshold]

/-- One executable step of the concrete algorithm. -/
noncomputable def algorithmStep (p : ℝ) (s : ℕ) (hs : 0 < s) (hp : 0 < p)
    (I : Finset V) (st : State V) : State V :=
  if h : algorithmTerminal p s st.family then st
  else
    let choice := selectedSharedChoice p s hs hp st.family h
    st.next choice.layerIndex choice.seed (branchFor I choice.seed)

theorem algorithmStep_eq_self {p : ℝ} {s : ℕ} {hs : 0 < s} {hp : 0 < p}
    {I : Finset V} {st : State V} (h : algorithmTerminal p s st.family) :
    algorithmStep p s hs hp I st = st := by
  simp [algorithmStep, h]

theorem algorithmStep_eq_next {p : ℝ} {s : ℕ} {hs : 0 < s} {hp : 0 < p}
    {I : Finset V} {st : State V} (h : ¬ algorithmTerminal p s st.family) :
    algorithmStep p s hs hp I st =
      st.next (selectedSharedChoice p s hs hp st.family h).layerIndex
        (selectedSharedChoice p s hs hp st.family h).seed
        (branchFor I (selectedSharedChoice p s hs hp st.family h).seed) := by
    simp [algorithmStep, h]

/-- The executable presentation of a round is exactly the next-state map of
the canonical selector.  This identification is important: the quantitative
run below uses `algorithmStep`, while fingerprint consistency is most
naturally proved for the input-independent `Selector` interface. -/
theorem algorithmStep_eq_algorithmSelector_next (p : ℝ) (s : ℕ)
    (hs : 0 < s) (hp : 0 < p) (I : Finset V) (st : State V) :
    algorithmStep p s hs hp I st =
      ((algorithmSelector (V := V) p s hs hp).toOracle I).next st := by
  by_cases hterminal : algorithmTerminal p s st.family
  · simp [algorithmStep, Oracle.next, Selector.toOracle, algorithmSelector,
      selectedChoice, AlgorithmChoice.ofShared, SeedChoice.toRound, hterminal]
  · simp [algorithmStep, Oracle.next, Selector.toOracle, algorithmSelector,
      selectedChoice, AlgorithmChoice.ofShared, SeedChoice.toRound, hterminal]

/-- Structural, low-link, and accumulated-gain invariants packaged together. -/
structure QuantInvariant (H₀ : Family V) (I : Finset V) (p : ℝ) (s : ℕ)
    (st : State V) : Prop extends Invariant H₀ I s st where
  lowLinks : ContainerSelector.LowLinks st.family p s
  accepting_gain :
    (st.acceptCount : ℝ) * (1 / (8 * (s : ℝ))) ≤
      (ContainerWeight.belowRank st.family s).pWeight p

theorem initial_quantInvariant {H : Family V} {I : Finset V} {p : ℝ} {s : ℕ}
    (hs : 0 < s) (huniform : IsUniform H s) (hI : Independent H I) :
    QuantInvariant H I p s (initialState H) := by
  refine ⟨initial_invariant hs huniform hI, lowLinks_initial hs huniform, ?_⟩
  have hbelow : ContainerWeight.belowRank H s = ∅ := by
    ext E
    simp only [ContainerWeight.mem_belowRank, Finset.notMem_empty, iff_false]
    rintro ⟨hEH, hcard⟩
    have := huniform hEH
    omega
  simp [initialState, hbelow]

theorem algorithmStep_quantInvariant {H₀ : Family V} {I : Finset V}
    {p : ℝ} {s : ℕ} (hs : 0 < s) (hp : 0 < p)
    (hpmax : p ≤ 1 / (8 * (s : ℝ) ^ 2)) {st : State V}
    (hinv : QuantInvariant H₀ I p s st) :
    QuantInvariant H₀ I p s (algorithmStep p s hs hp I st) := by
  by_cases hterm : algorithmTerminal p s st.family
  · rwa [algorithmStep_eq_self hterm]
  · let choice := selectedSharedChoice p s hs hp st.family hterm
    let b := branchFor I choice.seed
    rw [algorithmStep_eq_next hterm]
    change QuantInvariant H₀ I p s (st.next choice.layerIndex choice.seed b)
    have hbase : Invariant H₀ I s (st.next choice.layerIndex choice.seed b) := by
      exact ((AlgorithmChoice.ofShared choice).toSeedChoice.toRound st rfl I).next_invariant
        hinv.toInvariant
    have hlow : ContainerSelector.LowLinks
        (st.next choice.layerIndex choice.seed b).family p s := by
      cases hb : b with
      | reject =>
          have h := ContainerSelector.lowLinks_update_reject hs hp.le
            (p_le_one_of_le_container_bound hs hpmax)
            (p_le_threshold_of_le_container_bound hs hpmax)
            hinv.family_antichain hinv.lowLinks choice
          simpa [State.next, b, hb, replacement, update_eq_hypergraph_update,
            link, layer, Hypergraph.link, Hypergraph.layer] using h
      | accept =>
          have h := ContainerSelector.lowLinks_update_accept hs hp.le
            hinv.family_antichain hinv.lowLinks choice
          simpa [State.next, b, hb, replacement, update_eq_hypergraph_update,
            link, layer, Hypergraph.link, Hypergraph.layer] using h
    refine ⟨hbase, hlow, ?_⟩
    have hstep := below_step_gain hs hp.le hinv.family_antichain hinv.lowLinks choice b
    cases hb : b with
    | reject =>
        have hstep' : (ContainerWeight.belowRank st.family s).pWeight p ≤
            (ContainerWeight.belowRank
              (update st.family
                (replacement st.family choice.layerIndex choice.seed b)) s).pWeight p := by
          simpa [hb] using hstep
        rw [hb] at hstep'
        simpa [State.next, b, hb] using hinv.accepting_gain.trans hstep'
    | accept =>
        have hstep' : (ContainerWeight.belowRank st.family s).pWeight p +
              1 / (8 * (s : ℝ)) ≤
            (ContainerWeight.belowRank
              (update st.family
                (replacement st.family choice.layerIndex choice.seed b)) s).pWeight p := by
          simpa [hb] using hstep
        rw [hb] at hstep'
        simp only [State.next, Nat.cast_add, Nat.cast_one]
        calc
          ((st.acceptCount : ℝ) + 1) * (1 / (8 * (s : ℝ))) =
              (st.acceptCount : ℝ) * (1 / (8 * (s : ℝ))) +
                1 / (8 * (s : ℝ)) := by ring
          _ ≤ (ContainerWeight.belowRank st.family s).pWeight p +
                1 / (8 * (s : ℝ)) :=
            add_le_add hinv.accepting_gain le_rfl
          _ ≤ _ := hstep'

/-- Quantitatively valid states, used as the terminating state space. -/
abbrev QuantState (H₀ : Family V) (I : Finset V) (p : ℝ) (s : ℕ) :=
  {st : State V // QuantInvariant H₀ I p s st}

noncomputable def quantNext {H₀ : Family V} {I : Finset V} {p : ℝ} {s : ℕ}
    (hs : 0 < s) (hp : 0 < p) (hpmax : p ≤ 1 / (8 * (s : ℝ) ^ 2))
    (x : QuantState H₀ I p s) : QuantState H₀ I p s :=
  ⟨algorithmStep p s hs hp I x.1, algorithmStep_quantInvariant hs hp hpmax x.2⟩

def quantTerminal {H₀ : Family V} {I : Finset V} {p : ℝ} {s : ℕ}
    (x : QuantState H₀ I p s) : Prop :=
  algorithmTerminal p s x.1.family

noncomputable def quantTerminalDecision {H₀ : Family V} {I : Finset V}
    {p : ℝ} {s : ℕ} (x : QuantState H₀ I p s) :
    Decidable (quantTerminal x) := Classical.propDecidable _

theorem algorithmStep_rank_gt {H₀ : Family V} {I : Finset V}
    {p : ℝ} {s : ℕ} {hs : 0 < s} {hp : 0 < p} {st : State V}
    (hinv : QuantInvariant H₀ I p s st)
    (hterm : ¬ algorithmTerminal p s st.family) :
    upRank st.family < upRank (algorithmStep p s hs hp I st).family := by
  rw [algorithmStep_eq_next hterm]
  exact ((AlgorithmChoice.ofShared
    (selectedSharedChoice p s hs hp st.family hterm)).toSeedChoice.toRound st rfl I).next_rank_gt
      hinv.toInvariant

theorem quantRun_terminal {H₀ : Family V} {I : Finset V} {p : ℝ} {s : ℕ}
    (hs : 0 < s) (hp : 0 < p) (hpmax : p ≤ 1 / (8 * (s : ℝ) ^ 2))
    (x : QuantState H₀ I p s) :
    quantTerminal
      (@ContainerFuel.run (QuantState H₀ I p s) quantTerminal quantTerminalDecision
        (quantNext hs hp hpmax) (2 ^ Fintype.card V + 1) x) := by
  let : DecidablePred (@quantTerminal V _ _ H₀ I p s) := quantTerminalDecision
  apply ContainerFuel.terminal_run_of_strict_bounded_rank quantTerminal
    (quantNext hs hp hpmax) (fun y ↦ upRank y.1.family) (2 ^ Fintype.card V)
  · intro y
    exact upRank_le_two_pow y.1.family
  · intro y hy
    exact algorithmStep_rank_gt y.2 hy

noncomputable def finalQuantState (H : Family V) (I : Finset V) (p : ℝ) (s : ℕ)
    (hs : 0 < s) (hp : 0 < p) (hpmax : p ≤ 1 / (8 * (s : ℝ) ^ 2))
    (huniform : IsUniform H s) (hI : Independent H I) : QuantState H I p s :=
  @ContainerFuel.run (QuantState H I p s) quantTerminal quantTerminalDecision
    (quantNext hs hp hpmax) (2 ^ Fintype.card V + 1)
    ⟨initialState H, initial_quantInvariant hs huniform hI⟩

/-- The ordinary-state run of the canonical selector, with the uniform fuel
used throughout the finite container theorem. -/
noncomputable def algorithmRun (H : Family V) (I : Finset V) (p : ℝ) (s : ℕ)
    (hs : 0 < s) (hp : 0 < p) : State V :=
  let O := (algorithmSelector (V := V) p s hs hp).toOracle I
  @ContainerFuel.run (State V) O.terminal O.decision O.next
    (2 ^ Fintype.card V + 1) (initialState H)

/-- Forgetting the quantitative invariant from a quantitative execution gives
exactly the canonical selector execution. -/
theorem quantRun_val_eq_algorithmRunAux {H : Family V} {I : Finset V}
    {p : ℝ} {s : ℕ} (hs : 0 < s) (hp : 0 < p)
    (hpmax : p ≤ 1 / (8 * (s : ℝ) ^ 2)) :
    ∀ (fuel : ℕ) (x : QuantState H I p s),
      (@ContainerFuel.run (QuantState H I p s) quantTerminal
          quantTerminalDecision (quantNext hs hp hpmax) fuel x).1 =
        @ContainerFuel.run (State V)
          ((algorithmSelector (V := V) p s hs hp).toOracle I).terminal
          ((algorithmSelector (V := V) p s hs hp).toOracle I).decision
          ((algorithmSelector (V := V) p s hs hp).toOracle I).next fuel x.1 := by
  let : DecidablePred (@quantTerminal V _ _ H I p s) := quantTerminalDecision
  intro fuel
  induction fuel with
  | zero =>
      intro x
      rfl
  | succ fuel ih =>
      intro x
      let O := (algorithmSelector (V := V) p s hs hp).toOracle I
      let : DecidablePred O.terminal := O.decision
      by_cases hterminal : quantTerminal x
      · rw [ContainerFuel.run_succ_of_terminal quantTerminal
          (quantNext hs hp hpmax) hterminal]
        rw [ContainerFuel.run_succ_of_terminal O.terminal O.next hterminal]
      · rw [ContainerFuel.run_succ_of_not_terminal quantTerminal
          (quantNext hs hp hpmax) hterminal]
        rw [ContainerFuel.run_succ_of_not_terminal O.terminal O.next hterminal]
        rw [ih]
        apply congrArg (fun st : State V =>
          @ContainerFuel.run (State V) O.terminal O.decision O.next fuel st)
        exact algorithmStep_eq_algorithmSelector_next p s hs hp I x.1

/-- The final quantitative state projects to `algorithmRun`. -/
theorem finalQuantState_val_eq_algorithmRun (H : Family V) (I : Finset V)
    (p : ℝ) (s : ℕ) (hs : 0 < s) (hp : 0 < p)
    (hpmax : p ≤ 1 / (8 * (s : ℝ) ^ 2))
    (huniform : IsUniform H s) (hI : Independent H I) :
    (finalQuantState H I p s hs hp hpmax huniform hI).1 =
      algorithmRun H I p s hs hp := by
  simpa [finalQuantState, algorithmRun] using
    quantRun_val_eq_algorithmRunAux (V := V) hs hp hpmax
      (2 ^ Fintype.card V + 1)
      (⟨initialState H, initial_quantInvariant hs huniform hI⟩ : QuantState H I p s)

theorem finalQuantState_terminal (H : Family V) (I : Finset V) (p : ℝ) (s : ℕ)
    (hs : 0 < s) (hp : 0 < p) (hpmax : p ≤ 1 / (8 * (s : ℝ) ^ 2))
    (huniform : IsUniform H s) (hI : Independent H I) :
    algorithmTerminal p s (finalQuantState H I p s hs hp hpmax huniform hI).1.family := by
  exact quantRun_terminal hs hp hpmax
    (⟨initialState H, initial_quantInvariant hs huniform hI⟩ : QuantState H I p s)

theorem QuantInvariant.fingerprint_card_bound {H₀ : Family V} {I : Finset V}
    {p : ℝ} {s : ℕ} {st : State V} (hinv : QuantInvariant H₀ I p s st)
    (hs : 0 < s) (hp : 0 ≤ p) (hstop : ContainerSelector.Stop p st.family) :
    (st.fingerprint.card : ℝ) ≤
      8 * (s : ℝ) ^ 2 * p * Fintype.card V := by
  have htotal : st.family.pWeight p ≤ p * Fintype.card V :=
    ContainerWeight.terminal_pWeight_le st.family hp hinv.family_nonempty hstop
  have hbelow : (ContainerWeight.belowRank st.family s).pWeight p ≤
      st.family.pWeight p := by
    exact Hypergraph.pWeight_mono (by
      intro E hE
      exact (ContainerWeight.mem_belowRank.mp hE).1) hp
  have hgain : (st.acceptCount : ℝ) * (1 / (8 * (s : ℝ))) ≤
      p * Fintype.card V := hinv.accepting_gain.trans (hbelow.trans htotal)
  have hden : (0 : ℝ) < 8 * s := by positivity
  have hgain' : (st.acceptCount : ℝ) / (8 * (s : ℝ)) ≤
      p * Fintype.card V := by
    simpa [div_eq_mul_inv] using hgain
  have hacc : (st.acceptCount : ℝ) ≤
      8 * (s : ℝ) * (p * Fintype.card V) := by
    have := (div_le_iff₀ hden).mp hgain'
    nlinarith
  have hfpNat := hinv.fingerprint_card_le
  have hfp : (st.fingerprint.card : ℝ) ≤
      (s : ℝ) * st.acceptCount := by exact_mod_cast hfpNat
  calc
    (st.fingerprint.card : ℝ) ≤ (s : ℝ) * st.acceptCount := hfp
    _ ≤ (s : ℝ) * (8 * (s : ℝ) * (p * Fintype.card V)) :=
      mul_le_mul_of_nonneg_left hacc (by positivity)
    _ = 8 * (s : ℝ) ^ 2 * p * Fintype.card V := by ring

/-- Rich deterministic output of the finite Campos--Samotij algorithm. -/
structure FiniteContainerOutput (H : Family V) (I : Finset V) (p : ℝ) (s : ℕ) where
  fingerprint : Finset V
  container : Finset V
  cover : Family V
  fingerprint_subset : fingerprint ⊆ I
  input_subset : I ⊆ container
  fingerprint_card : (fingerprint.card : ℝ) ≤
    8 * (s : ℝ) ^ 2 * p * Fintype.card V
  covers : cover.Covers (H.restrict container)
  edge_card : ∀ c ∈ cover, 2 ≤ c.card
  cover_supported : ∀ c ∈ cover, c ⊆ container
  weight_le : cover.pWeight p ≤ p * container.card

/-- The complete finite container theorem, with its exact `8s²pn` fingerprint
bound and a cover of the induced hypergraph on the returned container. -/
noncomputable def finiteContainer (H : Family V) (s : ℕ) (p : ℝ)
    (hs : 0 < s) (hp : 0 < p) (hpmax : p ≤ 1 / (8 * (s : ℝ) ^ 2))
    (huniform : IsUniform H s) (I : Finset V) (hI : Independent H I) :
    FiniteContainerOutput H I p s := by
  let out := finalQuantState H I p s hs hp hpmax huniform hI
  have hterm := finalQuantState_terminal H I p s hs hp hpmax huniform hI
  have hstop : ContainerSelector.Stop p out.1.family :=
    (algorithmTerminal_iff_stop_of_invariant out.2.toInvariant p).mp hterm
  refine {
    fingerprint := out.1.fingerprint
    container := containerVertices out.1.family
    cover := aboveOne out.1.family
    fingerprint_subset := out.2.fingerprint_subset
    input_subset := out.2.input_subset_container
    fingerprint_card := out.2.fingerprint_card_bound hs hp.le hstop
    covers := ?_
    edge_card := ?_
    cover_supported := ?_
    weight_le := ?_ }
  · simpa [Hypergraph.Covers, Covers, Hypergraph.restrict, aboveOne,
      Hypergraph.aboveOne, containerVertices, Hypergraph.containerVertices] using
      out.2.output_cover
  · intro c hc
    exact (mem_aboveOne.mp hc).2
  · intro c hc
    exact out.2.cover_edges_in_container hc
  · simpa [ContainerSelector.Stop, aboveOne, Hypergraph.aboveOne,
      containerVertices, Hypergraph.containerVertices] using hstop

end ContainerA
end Erdos565

end

/-! ### Upstream module `ErdosProblems/Erdos565/ContainerConsistency.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright 2026 The Lean-Proofs Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-!
# Fingerprint consistency for the container algorithm

The Campos--Samotij container map is obtained from a deterministic selector.
The selector chooses the next layer and seed from the current hypergraph; the
input independent set decides only whether that seed is accepted.  This file
formalizes the standard first-differing-answer argument: two executions with
the same final fingerprint have identical answer histories and identical
final states.  Consequently their final container is a function of the
fingerprint alone.

No weight estimate occurs here.  The only quantitative input needed later is
the separate fact that every final fingerprint is contained in its input.
-/

namespace Erdos565
namespace ContainerA

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The observable result of a deterministic selector execution.  Recording
the branch list makes the usual "same fingerprint implies same transcript"
claim literal. -/
structure Execution (V : Type*) [DecidableEq V] where
  finalState : State V
  branches : List Branch

namespace Selector

/-- Execute a canonical selector for at most `fuel` rounds and record all
branches taken before termination. -/
def execute {s : ℕ} (selector : Selector (V := V) s) (I : Finset V) :
    ℕ → State V → Execution V
  | 0, state => ⟨state, []⟩
  | fuel + 1, state =>
      letI : Decidable (selector.terminal state.family) :=
        selector.decision state.family
      if hterminal : selector.terminal state.family then
        ⟨state, []⟩
      else
        let choice := selector.choose state.family hterminal
        let branch := branchFor I choice.seed
        let tail := execute selector I fuel
          (state.next choice.layerIndex choice.seed branch)
        ⟨tail.finalState, branch :: tail.branches⟩

omit [Fintype V] in
@[simp] theorem execute_succ_of_terminal {s : ℕ}
    (selector : Selector (V := V) s) (I : Finset V) {fuel : ℕ}
    {state : State V} (hterminal : selector.terminal state.family) :
    execute selector I (fuel + 1) state = ⟨state, []⟩ := by
  simp [execute, hterminal]

omit [Fintype V] in
theorem execute_succ_of_not_terminal {s : ℕ}
    (selector : Selector (V := V) s) (I : Finset V) {fuel : ℕ}
    {state : State V} (hterminal : ¬ selector.terminal state.family) :
    execute selector I (fuel + 1) state =
      let choice := selector.choose state.family hterminal
      let branch := branchFor I choice.seed
      let tail := execute selector I fuel
        (state.next choice.layerIndex choice.seed branch)
      ⟨tail.finalState, branch :: tail.branches⟩ := by
  simp [execute, hterminal]

omit [Fintype V] in
/-- The current fingerprint is contained in the final fingerprint of every
finite execution. -/
theorem fingerprint_subset_execute [Finite V] {s : ℕ}
    (selector : Selector (V := V) s) (I : Finset V) :
    ∀ fuel state,
      state.fingerprint ⊆ (execute selector I fuel state).finalState.fingerprint := by
  classical
  let := Fintype.ofFinite V
  intro fuel
  induction fuel with
  | zero =>
      intro state
      exact Finset.Subset.rfl
  | succ fuel ih =>
      intro state
      by_cases hterminal : selector.terminal state.family
      · rw [execute_succ_of_terminal selector I hterminal]
      · rw [execute_succ_of_not_terminal selector I hterminal]
        exact (fingerprint_mono_next state _ _ _).trans (ih _)

omit [Fintype V] in
theorem toOracle_next_eq_direct {s : ℕ}
    (selector : Selector (V := V) s) (I : Finset V) {state : State V}
    (hterminal : ¬ selector.terminal state.family) :
    (selector.toOracle I).next state =
      let choice := selector.choose state.family hterminal
      state.next choice.layerIndex choice.seed (branchFor I choice.seed) := by
  rw [(selector.toOracle I).next_eq_round_of_not_terminal hterminal]
  rfl

omit [Fintype V] in
/-- The state component of `execute` is exactly the existing oracle/fuel
execution from `ContainerA`. -/
theorem execute_finalState_eq_run [Finite V] {s : ℕ}
    (selector : Selector (V := V) s) (I : Finset V) :
    ∀ fuel state,
      (execute selector I fuel state).finalState =
        @ContainerFuel.run (State V) (selector.toOracle I).terminal
          (selector.toOracle I).decision (selector.toOracle I).next fuel state := by
  classical
  let := Fintype.ofFinite V
  intro fuel
  induction fuel with
  | zero =>
      intro state
      rfl
  | succ fuel ih =>
      intro state
      by_cases hterminal : selector.terminal state.family
      · rw [execute_succ_of_terminal selector I hterminal]
        rw [ContainerFuel.run_succ_of_terminal]
        exact hterminal
      · rw [execute_succ_of_not_terminal selector I hterminal]
        rw [ContainerFuel.run_succ_of_not_terminal]
        · rw [toOracle_next_eq_direct selector I hterminal]
          apply ih
        · exact hterminal

omit [Fintype V] in
/-- Equal final fingerprints force equality of the entire canonical
execution, provided (as guaranteed by the algorithm invariant) each final
fingerprint is contained in the corresponding input.

The proof compares the first branch.  If one input accepts the common seed
and the other rejects it, the seed lies in the first final fingerprint by
monotonicity.  Equality of final fingerprints and containment in the second
input then force the second branch to accept as well, a contradiction. -/
theorem execute_eq_of_final_fingerprint_eq [Finite V] {s : ℕ}
    (selector : Selector (V := V) s) (I J : Finset V) :
    ∀ fuel state,
      let outI := execute selector I fuel state
      let outJ := execute selector J fuel state
      outI.finalState.fingerprint ⊆ I →
      outJ.finalState.fingerprint ⊆ J →
      outI.finalState.fingerprint = outJ.finalState.fingerprint →
      outI = outJ := by
  classical
  let := Fintype.ofFinite V
  intro fuel
  induction fuel with
  | zero =>
      intro state
      dsimp only
      intro _ _ _
      rfl
  | succ fuel ih =>
      intro state
      dsimp only
      intro hsubI hsubJ hfp
      by_cases hterminal : selector.terminal state.family
      · simp [execute, hterminal]
      · let choice := selector.choose state.family hterminal
        by_cases hseedI : choice.seed ⊆ I
        · by_cases hseedJ : choice.seed ⊆ J
          · rw [execute_succ_of_not_terminal selector I hterminal] at hsubI hfp ⊢
            rw [execute_succ_of_not_terminal selector J hterminal] at hsubJ hfp ⊢
            simp only [choice, branchFor, hseedI, hseedJ, ↓reduceIte]
              at hsubI hsubJ hfp ⊢
            exact congrArg
              (fun tail : Execution V =>
                Execution.mk tail.finalState (Branch.accept :: tail.branches))
              (ih _ hsubI hsubJ hfp)
          · exfalso
            rw [execute_succ_of_not_terminal selector I hterminal] at hsubI hfp
            rw [execute_succ_of_not_terminal selector J hterminal] at hsubJ hfp
            simp only [choice, branchFor, hseedI, hseedJ, ↓reduceIte] at hsubI hsubJ hfp
            apply hseedJ
            intro v hv
            apply hsubJ
            rw [← hfp]
            apply fingerprint_subset_execute selector I fuel
            simp only [State.next]
            exact Finset.mem_union_right _ hv
        · by_cases hseedJ : choice.seed ⊆ J
          · exfalso
            rw [execute_succ_of_not_terminal selector I hterminal] at hsubI hfp
            rw [execute_succ_of_not_terminal selector J hterminal] at hsubJ hfp
            simp only [choice, branchFor, hseedI, hseedJ, ↓reduceIte] at hsubI hsubJ hfp
            apply hseedI
            intro v hv
            apply hsubI
            rw [hfp]
            apply fingerprint_subset_execute selector J fuel
            simp only [State.next]
            exact Finset.mem_union_right _ hv
          · rw [execute_succ_of_not_terminal selector I hterminal] at hsubI hfp ⊢
            rw [execute_succ_of_not_terminal selector J hterminal] at hsubJ hfp ⊢
            simp only [choice, branchFor, hseedI, hseedJ, ↓reduceIte]
              at hsubI hsubJ hfp ⊢
            exact congrArg
              (fun tail : Execution V =>
                Execution.mk tail.finalState (Branch.reject :: tail.branches))
              (ih _ hsubI hsubJ hfp)

omit [Fintype V] in
/-- State-level form of fingerprint consistency, phrased with the established
`ContainerFuel.run`/`Oracle.next` API. -/
theorem run_eq_of_final_fingerprint_eq [Finite V] {s : ℕ}
    (selector : Selector (V := V) s) (I J : Finset V) (fuel : ℕ)
    (state : State V)
    (hsubI :
      (@ContainerFuel.run (State V) (selector.toOracle I).terminal
        (selector.toOracle I).decision (selector.toOracle I).next fuel state).fingerprint ⊆ I)
    (hsubJ :
      (@ContainerFuel.run (State V) (selector.toOracle J).terminal
        (selector.toOracle J).decision (selector.toOracle J).next fuel state).fingerprint ⊆ J)
    (hfp :
      (@ContainerFuel.run (State V) (selector.toOracle I).terminal
        (selector.toOracle I).decision (selector.toOracle I).next fuel state).fingerprint =
      (@ContainerFuel.run (State V) (selector.toOracle J).terminal
        (selector.toOracle J).decision (selector.toOracle J).next fuel state).fingerprint) :
    @ContainerFuel.run (State V) (selector.toOracle I).terminal
        (selector.toOracle I).decision (selector.toOracle I).next fuel state =
      @ContainerFuel.run (State V) (selector.toOracle J).terminal
        (selector.toOracle J).decision (selector.toOracle J).next fuel state := by
  classical
  let := Fintype.ofFinite V
  rw [← execute_finalState_eq_run selector I fuel state] at hsubI
  rw [← execute_finalState_eq_run selector J fuel state] at hsubJ
  rw [← execute_finalState_eq_run selector I fuel state,
    ← execute_finalState_eq_run selector J fuel state] at hfp ⊢
  exact congrArg Execution.finalState
    (execute_eq_of_final_fingerprint_eq selector I J fuel state hsubI hsubJ hfp)

/-- The form normally used by the container construction: invariant
preservation supplies the two fingerprint-containment hypotheses. -/
theorem run_eq_of_final_fingerprint_eq_of_invariant {s : ℕ}
    (selector : Selector (V := V) s) {H₀ : Family V} (I J : Finset V)
    (fuel : ℕ) (state : State V)
    (hinvI : Invariant H₀ I s state) (hinvJ : Invariant H₀ J s state)
    (hfp :
      (@ContainerFuel.run (State V) (selector.toOracle I).terminal
        (selector.toOracle I).decision (selector.toOracle I).next fuel state).fingerprint =
      (@ContainerFuel.run (State V) (selector.toOracle J).terminal
        (selector.toOracle J).decision (selector.toOracle J).next fuel state).fingerprint) :
    @ContainerFuel.run (State V) (selector.toOracle I).terminal
        (selector.toOracle I).decision (selector.toOracle I).next fuel state =
      @ContainerFuel.run (State V) (selector.toOracle J).terminal
        (selector.toOracle J).decision (selector.toOracle J).next fuel state := by
  exact run_eq_of_final_fingerprint_eq selector I J fuel state
    ((selector.toOracle I).invariant_run hinvI fuel).fingerprint_subset
    ((selector.toOracle J).invariant_run hinvJ fuel).fingerprint_subset hfp

/-! ## The fingerprint-indexed output map -/

/-- The uniform fuel used by the finite container execution. -/
def fullFuel (V : Type*) [Fintype V] : ℕ := 2 ^ Fintype.card V + 1

/-- The final state produced from an initial hypergraph and an input set. -/
def finalState {s : ℕ} (selector : Selector (V := V) s)
    (H : Family V) (I : Finset V) : State V :=
  @ContainerFuel.run (State V) (selector.toOracle I).terminal
    (selector.toOracle I).decision (selector.toOracle I).next
    (fullFuel V) (initialState H)

/-- The fingerprint returned by the full execution. -/
def fingerprint {s : ℕ} (selector : Selector (V := V) s)
    (H : Family V) (I : Finset V) : Finset V :=
  (selector.finalState H I).fingerprint

/-- The vertex container returned by the full execution. -/
def container {s : ℕ} (selector : Selector (V := V) s)
    (H : Family V) (I : Finset V) : Finset V :=
  containerVertices (selector.finalState H I).family

/-- Full-fuel specialization: two independent inputs with the same returned
fingerprint have exactly the same final state. -/
theorem finalState_eq_of_fingerprint_eq {s : ℕ}
    (selector : Selector (V := V) s) (H : Family V) (I J : Finset V)
    (hs : 0 < s) (huniform : IsUniform H s)
    (hI : Independent H I) (hJ : Independent H J)
    (hfp : selector.fingerprint H I = selector.fingerprint H J) :
    selector.finalState H I = selector.finalState H J := by
  apply run_eq_of_final_fingerprint_eq_of_invariant selector I J
    (fullFuel V) (initialState H)
  · exact initial_invariant hs huniform hI
  · exact initial_invariant hs huniform hJ
  · exact hfp

/-- Thus the concrete returned vertex container depends only on the returned
fingerprint. -/
theorem container_eq_of_fingerprint_eq {s : ℕ}
    (selector : Selector (V := V) s) (H : Family V) (I J : Finset V)
    (hs : 0 < s) (huniform : IsUniform H s)
    (hI : Independent H I) (hJ : Independent H J)
    (hfp : selector.fingerprint H I = selector.fingerprint H J) :
    selector.container H I = selector.container H J := by
  exact congrArg (fun state : State V => containerVertices state.family)
    (selector.finalState_eq_of_fingerprint_eq H I J hs huniform hI hJ hfp)

/-- Choose an input realizing `S` as a fingerprint when one exists.  The
fallback is irrelevant on the range of `fingerprint`. -/
noncomputable def representative {s : ℕ} (selector : Selector (V := V) s)
    (H : Family V) (S : Finset V) : Finset V :=
  letI : Decidable
      (∃ I : Finset V, Independent H I ∧ selector.fingerprint H I = S) :=
    Classical.propDecidable _
  if h : ∃ I : Finset V, Independent H I ∧ selector.fingerprint H I = S then
    Classical.choose h
  else ∅

theorem representative_spec {s : ℕ} (selector : Selector (V := V) s)
    (H : Family V) (S : Finset V)
    (h : ∃ I : Finset V, Independent H I ∧ selector.fingerprint H I = S) :
    Independent H (selector.representative H S) ∧
      selector.fingerprint H (selector.representative H S) = S := by
  rw [representative, dif_pos h]
  exact Classical.choose_spec h

/-- The paper's map `ψ`: assign a vertex container to every possible
fingerprint by running on a canonical representative. -/
noncomputable def containerMap {s : ℕ} (selector : Selector (V := V) s)
    (H : Family V) (S : Finset V) : Finset V :=
  selector.container H (selector.representative H S)

/-- On every independent input, `containerMap` evaluated at the returned
fingerprint is exactly the container of that input.  This is the well-defined
output-map statement needed by the Campos--Samotij theorem. -/
theorem containerMap_fingerprint {s : ℕ}
    (selector : Selector (V := V) s) (H : Family V) (I : Finset V)
    (hs : 0 < s) (huniform : IsUniform H s) (hI : Independent H I) :
    selector.containerMap H (selector.fingerprint H I) = selector.container H I := by
  have hex : ∃ J : Finset V,
      Independent H J ∧ selector.fingerprint H J = selector.fingerprint H I :=
    ⟨I, hI, rfl⟩
  have hrep := selector.representative_spec H (selector.fingerprint H I) hex
  exact selector.container_eq_of_fingerprint_eq H
    (selector.representative H (selector.fingerprint H I)) I hs huniform hrep.1 hI hrep.2

/-! ## Concrete Campos--Samotij selector -/

/-- The underlying state of `finalQuantState`, used to construct
`finiteContainer`, is the full-fuel selector state used above. -/
theorem finalQuantState_state_eq_selector_finalState
    (H : Family V) (I : Finset V) (p : ℝ) (s : ℕ)
    (hs : 0 < s) (hp : 0 < p) (hpmax : p ≤ 1 / (8 * (s : ℝ) ^ 2))
    (huniform : IsUniform H s) (hI : Independent H I) :
    (finalQuantState H I p s hs hp hpmax huniform hI).1 =
      (algorithmSelector (V := V) p s hs hp).finalState H I := by
  calc
    (finalQuantState H I p s hs hp hpmax huniform hI).1 =
        algorithmRun H I p s hs hp :=
      finalQuantState_val_eq_algorithmRun H I p s hs hp hpmax huniform hI
    _ = (algorithmSelector (V := V) p s hs hp).finalState H I := by
      rfl

/-- The fingerprint field exposed by `finiteContainer` is exactly the
canonical selector fingerprint. -/
theorem finiteContainer_fingerprint_eq_selector_fingerprint
    (H : Family V) (I : Finset V) (p : ℝ) (s : ℕ)
    (hs : 0 < s) (hp : 0 < p) (hpmax : p ≤ 1 / (8 * (s : ℝ) ^ 2))
    (huniform : IsUniform H s) (hI : Independent H I) :
    (finiteContainer H s p hs hp hpmax huniform I hI).fingerprint =
      (algorithmSelector (V := V) p s hs hp).fingerprint H I := by
  change (finalQuantState H I p s hs hp hpmax huniform hI).1.fingerprint =
    ((algorithmSelector (V := V) p s hs hp).finalState H I).fingerprint
  exact congrArg State.fingerprint
    (finalQuantState_state_eq_selector_finalState
      H I p s hs hp hpmax huniform hI)

/-- The container field exposed by `finiteContainer` is exactly the selector
container. -/
theorem finiteContainer_container_eq_selector_container
    (H : Family V) (I : Finset V) (p : ℝ) (s : ℕ)
    (hs : 0 < s) (hp : 0 < p) (hpmax : p ≤ 1 / (8 * (s : ℝ) ^ 2))
    (huniform : IsUniform H s) (hI : Independent H I) :
    (finiteContainer H s p hs hp hpmax huniform I hI).container =
      (algorithmSelector (V := V) p s hs hp).container H I := by
  change containerVertices
      (finalQuantState H I p s hs hp hpmax huniform hI).1.family =
    containerVertices
      ((algorithmSelector (V := V) p s hs hp).finalState H I).family
  exact congrArg (fun state : State V => containerVertices state.family)
    (finalQuantState_state_eq_selector_finalState
      H I p s hs hp hpmax huniform hI)

/-- The representative-based output map specializes directly to the
canonical weighted selector used in the Campos--Samotij algorithm. -/
theorem algorithmSelector_containerMap_fingerprint
    (p : ℝ) (s : ℕ) (hs : 0 < s) (hp : 0 < p)
    (H : Family V) (I : Finset V) (huniform : IsUniform H s)
    (hI : Independent H I) :
    (algorithmSelector (V := V) p s hs hp).containerMap H
        ((algorithmSelector (V := V) p s hs hp).fingerprint H I) =
      (algorithmSelector (V := V) p s hs hp).container H I := by
  exact (algorithmSelector (V := V) p s hs hp).containerMap_fingerprint
    H I hs huniform hI

/-- Direct `finiteContainer` form of the paper's `ψ ∘ φ` identity.  The
representative-based map evaluated at the record's exposed fingerprint is its
exposed vertex container. -/
theorem algorithmSelector_containerMap_finiteContainer_fingerprint
    (H : Family V) (I : Finset V) (p : ℝ) (s : ℕ)
    (hs : 0 < s) (hp : 0 < p) (hpmax : p ≤ 1 / (8 * (s : ℝ) ^ 2))
    (huniform : IsUniform H s) (hI : Independent H I) :
    (algorithmSelector (V := V) p s hs hp).containerMap H
        (finiteContainer H s p hs hp hpmax huniform I hI).fingerprint =
      (finiteContainer H s p hs hp hpmax huniform I hI).container := by
  let selector := algorithmSelector (V := V) p s hs hp
  calc
    selector.containerMap H
        (finiteContainer H s p hs hp hpmax huniform I hI).fingerprint =
        selector.containerMap H (selector.fingerprint H I) := by
      rw [finiteContainer_fingerprint_eq_selector_fingerprint
        H I p s hs hp hpmax huniform hI]
    _ = selector.container H I :=
      algorithmSelector_containerMap_fingerprint
        p s hs hp H I huniform hI
    _ = (finiteContainer H s p hs hp hpmax huniform I hI).container :=
      (finiteContainer_container_eq_selector_container
        H I p s hs hp hpmax huniform hI).symm

end Selector
end ContainerA
end Erdos565

end

/-! ### Upstream module `ErdosProblems/Erdos565/BinomialBounds.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Binomial and subset-counting bounds for Erdős problem 565

The container argument repeatedly chooses a fingerprint having at most a
small fraction of the ambient vertices.  This file records the required
finite counting statements.  In particular, `floorFingerprintCount_le`
keeps the cutoff as the literal natural-number floor `n / d`; there is no
suppressed integrality convention.

The exponential estimate is deliberately division-free at its interface.
Its constant `8` (rather than an asymptotically optimal constant) absorbs
both `Real.exp 1 < 3` and the possible final incomplete block in `n / d`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos565/SpecialContainer.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The specialised non-Janson container assembly

This file formalises the finite, deterministic assembly in Theorem 5.4 of
Aragão--Campos--Dahia--Filipe--Marciano.  The probabilistic decomposition and the
Janson-container step are exposed as hypotheses of `assemble`; the theorem here
proves that these two fingerprint maps really give one finite family of
containers, proves its cardinality bound, and proves the bad-set covering
conclusion.  In particular, no choice function or unproved declaration is hidden
in the construction.

The paper writes `(2 / q)^(3 q n)` for the final analytic estimate.  The exact
finite bound proved here is the product of the two partial binomial sums.  It is
the form used before applying the (separate) real-valued binomial estimate and
avoids all floor/ceiling ambiguity.
-/

namespace Erdos565
namespace SpecialContainer

/-! ## Projection and adjoining the extension vertex -/

/-! ## Exact finite fingerprint counts -/

/-! ## Parameters and output of the specialised theorem -/

/-! ## Deterministic assembly theorem -/

end SpecialContainer
end Erdos565

end

/-! ### Upstream module `ErdosProblems/Erdos565/ConditionalDecomposition.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# A finite conditional-probability fingerprint decomposition

This file contains the finite probability calculation used in Section 4 of the proof of
Erdős Problem 565.  A hypergraph is represented by a finite family of finite sets.  The
probability space is the binomial random subset of a fixed finite ground set `U`.

The cover below deliberately contains only **nonempty** sets.  This is the correction needed
in the strict conditional-probability conclusion: the empty set always has conditional
probability one.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos565/ProjectionFibers.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright 2026 The Lean-Proofs Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-!
# Cardinal estimates for projections with small fibres

The auxiliary hypergraphs in the proof of Erdős problem 565 use a projection
from two labelled copies of a finite vertex set to the original vertex set.
Every fibre of that projection has at most two points.  This file isolates the
finite cardinal arithmetic needed for that construction.

All primary statements are local to a finite set `X`.  Thus they can also be
used when the ambient types are infinite.  The final section specializes them
to the canonical two-layer set
`(Y₀ × {0}) ∪ (Y₁ × {1})`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos565/Pullback.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Pulling Janson weights back through finite projections

The projection of a hypergraph along a vertex map is `Hypergraph.map`.  Different source edges
can have the same projected edge, so pulling a weight back by plain composition would multiply
its mass.  We instead divide the weight of a projected edge equally among all source edges in
its fibre.

When the projection is injective on every source edge, weighted degrees split fibrewise.  The
sum of their squares can consequently only decrease.  This gives the deterministic pullback
principle for the Janson property used in the proof of Erdős Problem 565.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos565/BoundedDegree.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# A bounded one-degree Janson witness

This file repairs the small compactness gap in the bounded one-degree argument used in the
proof of Erdős problem 565.  The admissible set of strict Janson witnesses is open, so an
energy-minimising witness need not exist.  We instead take the infimum of the one-degree
energies and use a uniform contraction to contradict its defining property.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos565/FiniteExpectation.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Finite conditional expectations

The probabilistic part of the proof of Erdős problem 565 only uses finite
sample spaces.  This file records the required calculus directly as weighted
`Finset` sums, without introducing a measure space.

The weights are allowed to be unnormalised.  Conditioning on `given` divides
by the mass of `outcomes ∩ given`; hypotheses asserting that this mass is
positive are therefore kept explicit.  This is convenient for the binomial
random-subset distribution, where positivity is witnessed by one admissible
sample.
-/

namespace Erdos565
namespace FiniteExpectation

/-! ## Positivity of conditioning -/

/-! ## Linearity -/

/-! ## Indicators and unbiased reweighting -/

/-! ## Order and Jensen -/

/-! ## Interchanging expectation and degree sums -/

end FiniteExpectation
end Erdos565

end

/-! ### Upstream module `ErdosProblems/Erdos76/FiniteLocalLemma.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright 2026 The Lean-Proofs Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

     http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-!
# A finite symmetric Lovasz local lemma

This file gives a measure-theory-free local lemma for an explicitly finite
probability space.  It is intended for finite product experiments in nibble
arguments, where independence outside a dependency neighbourhood is most
conveniently expressed as a factorisation of finite sums.
-/

namespace Erdos76
namespace FiniteLocalLemma

noncomputable section

attribute [local instance] Classical.propDecidable

end

end FiniteLocalLemma
end Erdos76

end

/-! ### Upstream module `ErdosProblems/Erdos76/Core.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright 2026 The Lean-Proofs Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-! Finite packing definitions for Erdős Problem 76. -/

namespace Erdos76

noncomputable section

attribute [local instance] Classical.propDecidable

end

end Erdos76

end

/-! ### Upstream module `ErdosProblems/Erdos76/Fractional.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright 2026 The Lean-Proofs Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-!
# Fractional triangle packings for Erdős Problem 76

This file deliberately works with an arbitrary feasible weight rather than an
LP maximum.  Both ingredients used in the resolution have stronger and more
convenient existential forms:

* Gruslys--Letzter construct red and blue feasible weights of the required
  combined size;
* Haxell--Rödl rounds every feasible weight with a uniform `o(n²)` loss.

This avoids putting real linear-programming duality in the trusted interface.
-/

namespace Erdos76

noncomputable section

attribute [local instance] Classical.propDecidable

end

end Erdos76

end

/-! ### Upstream module `ErdosProblems/Erdos76/WeightedHypergraph.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright 2026 The Lean-Proofs Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-!
# Finite weighted hypergraphs for the Kahn rounding step

Edges are indexed by a finite type rather than stored as a set.  This permits
parallel indexed edges, which is convenient when local fractional packings are
averaged before equal supports are collected.  All mathematical content is in
the finite support map.
-/

namespace Erdos76

noncomputable section

attribute [local instance] Classical.propDecidable

end

end Erdos76

end

/-! ### Upstream module `ErdosProblems/Erdos76/Kahn.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright 2026 The Lean-Proofs Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-!
# The weighted nibble for finite uniform hypergraphs

This file develops the finite probabilistic theorem used to round the averaged
fractional triangle packing.  The elementary incidence identities are kept
separate from the probabilistic nibble.
-/

namespace Erdos76

noncomputable section

attribute [local instance] Classical.propDecidable

namespace FiniteHypergraph

/-! ## Removing parallel indexed edges

Kahn's theorem is conventionally stated for a family of distinct finite
supports.  The construction used for Erdős 76 naturally produces parallel
indexed copies, so we collect their weights before applying the nibble.
-/

/-! ## The rank-one case -/

/-! ## One alteration round -/

end FiniteHypergraph

/-! ## Finite Bernoulli sampling

The nibble is developed over the explicit finite sample space `U.powerset`.
This keeps all expectations as finite sums and avoids measure-theoretic
side-conditions in the combinatorial part of the proof.
-/

namespace FiniteHypergraph

/-! ## Unweighted degree parameters

These are the integer parameters in the Pippenger--Spencer form of the
nibble.  They deliberately count indexed edges, so parallel copies created
by discretizing a real fractional matching are retained.
-/

/-! ## Deterministic residual-degree bookkeeping -/

end FiniteHypergraph

/-! ## The unweighted and weighted multiplicative nibble statements

The maximum-degree form below is the precise unweighted theorem used by the
integer-copy reduction.  The lower threshold on `D` is essential: this is an
asymptotic theorem with the uniformity fixed.
-/

/-! ## Reduction to the multiplicative nibble theorem

The probabilistic heart is most naturally stated with a relative loss.  The
additive form used by Erdős 76 is an immediate consequence of incidence
double-counting.
-/

end

end Erdos76

end

/-! ### Upstream module `ErdosProblems/Erdos76/FiniteBernoulliLocality.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright 2026 The Lean-Proofs Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

     http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-!
# Local events in a finite Bernoulli product space

This file supplies the product-space bridge for `FiniteLocalLemma`.  An event
on finite subsets depends on a coordinate set when changing all other
coordinates preserves the event.  Events on disjoint coordinate sets have
exactly factorising Bernoulli mass.  Consequently, a graph containing every
overlap of coordinate supports is a dependency graph in the sense required by
the finite local lemma.
-/

namespace Erdos76
namespace FiniteNibble

noncomputable section

attribute [local instance] Classical.propDecidable

end

end FiniteNibble
end Erdos76

end

/-! ### Upstream module `ErdosProblems/Erdos565/BernoulliSubsets.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Finite Bernoulli random subsets

This file provides the elementary product-probability identities used in the
container argument for Erdős problem 565.  Everything is an explicit finite
sum over a powerset.  In particular, no measure-theoretic independence is
hidden in the statements below.
-/

namespace Erdos565
namespace BernoulliSubsets

noncomputable section

attribute [local instance] Classical.propDecidable

end

end BernoulliSubsets
end Erdos565

end

/-! ### Upstream module `ErdosProblems/Erdos565/RandomRestriction.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Deterministic algebra for the random restriction argument

This file isolates the algebra in Claims 7.10--7.13 of the proof of the
exponential induced-Ramsey bound.  No probability space is needed here: a
random restriction is represented by an arbitrary nonnegative weight which is
pointwise bounded by a scalar multiple of the original weight.
-/

namespace Erdos565
namespace Hypergraph

/-! ## Pointwise domination -/

/-! ## Inverse-probability random restriction -/

/-! ## The numerical estimate in Claim 7.13 -/

end Hypergraph
end Erdos565

end

/-! ### Upstream module `ErdosProblems/Erdos565/JensenContradiction.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The final finite Jensen contradiction

This file isolates the last purely analytic step in the proof of the
specialised container theorem.  A finite probability distribution cannot
simultaneously have small expected Janson energy, large squared expected
mass, and the pointwise inequality forced by failure of Jansonness.

The second part records the numerical square-root estimate used immediately
before that contradiction.  Keeping these facts separate from the
hypergraph definitions makes explicit that this stage uses only finite sums
and elementary real algebra.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos565/SpecialContainerBridge.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Shared bridges for the specialised non-Janson container theorem

This file supplies the mathematical stages consumed by
`SpecialContainer.assemble`.  In particular, the first-stage cover below is
canonical: it is a function of the fingerprint and not of the independent set
from which that fingerprint was selected.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos565/SpecialLocalization.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Fixed-container localisation for the specialised container theorem

This file proves the Section 7 localisation step of
Aragão--Campos--Dahia--Filipe--Marciano.  The statement is deliberately
separated from the fingerprint assembly: it starts with one non-Janson
container for the uniformised conditional cover and produces the large
subcontainer on which the projected copy hypergraph is non-Janson.

The proof uses only finite sums.  In particular, the bounded-one-degree
witness is the infimum/near-minimiser construction in `BoundedDegree`, and
all conditional expectations are the explicit weighted `Finset` sums from
`FiniteExpectation`.
-/

namespace Erdos565
namespace SpecialLocalization

/-! ### Canonical residual lifts and their conditional probabilities -/

/-! ### Adjoined measures and support transport -/

/-! ### The fixed-container localisation theorem -/

end SpecialLocalization
end Erdos565

end

/-! ### Upstream module `ErdosProblems/Erdos565/SpecialContainerTheorem.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The specialised non-Janson container theorem

This module combines the canonical conditional fingerprint, the finite
Campos--Samotij container algorithm, and the fixed-container localisation
theorem.  Shared projection and parameter bridges live in
`SpecialContainerBridge`, keeping the dependency on `SpecialLocalization`
acyclic.
-/

namespace Erdos565
namespace SpecialContainerTheorem

variable {V U : Type*}

section CanonicalContainer

variable [Fintype V] [DecidableEq V]

/-- The deterministic Campos--Samotij container indexed only by its
fingerprint.  The representative construction and its consistency theorem
are in `ContainerConsistency`. -/
noncomputable def canonicalContainer (H : Hypergraph V) (s : ℕ) (t : ℝ)
    (hs : 0 < s) (ht : 0 < t) (S : Finset V) : Finset V :=
  (ContainerA.algorithmSelector (V := V) t s hs ht).containerMap H S

/-- The canonical representative is independent even off the range of the
fingerprint map: in that case it is empty, and positive uniformity excludes
an empty hyperedge. -/
theorem canonicalRepresentative_independent
    (H : Hypergraph V) (s : ℕ) (t : ℝ)
    (hs : 0 < s) (ht : 0 < t)
    (hH : Hypergraph.IsUniform H s) (S : Finset V) :
    Hypergraph.IsIndependent H
      ((ContainerA.algorithmSelector (V := V) t s hs ht).representative H S) := by
  let selector := ContainerA.algorithmSelector (V := V) t s hs ht
  classical
  by_cases hS : ∃ I : Finset V,
      ContainerA.Independent H I ∧ selector.fingerprint H I = S
  · have hrep := selector.representative_spec H S hS
    exact hrep.1
  · have hrep : selector.representative H S = ∅ := by
      simp [ContainerA.Selector.representative, hS]
    rw [hrep]
    intro E hEH hEempty
    have hE : E = ∅ := Finset.subset_empty.mp hEempty
    have hcard := hH E hEH
    rw [hE] at hcard
    simp at hcard
    omega

/-- The rich finite-container output agrees with the fingerprint-indexed
canonical map on the fingerprint that it returns. -/
theorem finiteContainer_canonicalContainer
    (H : Hypergraph V) (s : ℕ) (t : ℝ)
    (hs : 0 < s) (ht : 0 < t)
    (htmax : t ≤ 1 / (8 * (s : ℝ) ^ 2))
    (hH : Hypergraph.IsUniform H s) (I : Finset V)
    (hI : Hypergraph.IsIndependent H I) :
    canonicalContainer H s t hs ht
        (ContainerA.finiteContainer H s t hs ht htmax hH I hI).fingerprint =
      (ContainerA.finiteContainer H s t hs ht htmax hH I hI).container := by
  unfold canonicalContainer
  exact ContainerA.Selector.algorithmSelector_containerMap_finiteContainer_fingerprint
    H I t s hs ht htmax hH hI

end CanonicalContainer

end SpecialContainerTheorem
end Erdos565

end

/-! ### Upstream module `ErdosProblems/Erdos877/EnumerationContainer.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

/-!
# Containers for the distinct Schur hypergraph

This file instantiates the finite Campos--Samotij container algorithm from
`Erdos565` with the three-uniform hypergraph whose edges are the triples of
distinct elements of `[1,n]` satisfying `x + y = z`.  The repeated-summand
relations `x + x = 2x` are deliberately omitted here: every sum-free set is
still independent in this smaller hypergraph, and the elementary
supersaturation argument used later counts distinct-summand triples.
-/

namespace Enumeration

open Erdos565
section FiniteContainer

variable {n : ℕ} {p : ℝ}

/-- The rich finite output of the container algorithm for the Schur
hypergraph. -/
noncomputable def schurContainerOutput (I : Finset (Fin n))
    (hp : 0 < p) (hpmax : p ≤ 1 / 72)
    (hI : (schurHypergraph n).IsIndependent I) :
    ContainerA.FiniteContainerOutput (schurHypergraph n) I p 3 :=
  ContainerA.finiteContainer (schurHypergraph n) 3 p (by omega) hp (by
    norm_num at hpmax ⊢
    exact hpmax) (schurHypergraph_isUniform n) I hI

/-- The specialized fingerprint estimate `8 * 3^2 * p * n = 72pn`. -/
theorem schurContainer_fingerprint_card (I : Finset (Fin n))
    (hp : 0 < p) (hpmax : p ≤ 1 / 72)
    (hI : (schurHypergraph n).IsIndependent I) :
    ((schurContainerOutput I hp hpmax hI).fingerprint.card : ℝ) ≤
      72 * p * n := by
  have h := (schurContainerOutput I hp hpmax hI).fingerprint_card
  norm_num at h ⊢
  simpa only [mul_assoc] using h

/-- The residual cover returned by the algorithm has rank at most three.
This is an invariant of the finite update kernel; it is not a field of the
public output record, so we expose it here. -/
theorem schurContainer_cover_card_le_three (I : Finset (Fin n))
    (hp : 0 < p) (hpmax : p ≤ 1 / 72)
    (hI : (schurHypergraph n).IsIndependent I) :
    ∀ c ∈ (schurContainerOutput I hp hpmax hI).cover, c.card ≤ 3 := by
  intro c hc
  change c ∈ ContainerA.aboveOne
      (ContainerA.finalQuantState (schurHypergraph n) I p 3 (by omega) hp
        (by norm_num at hpmax ⊢; exact hpmax)
        (schurHypergraph_isUniform n) hI).1.family at hc
  exact (ContainerA.finalQuantState (schurHypergraph n) I p 3 (by omega) hp
    (by norm_num at hpmax ⊢; exact hpmax)
    (schurHypergraph_isUniform n) hI).2.family_bounded
      (ContainerA.mem_aboveOne.mp hc).1

end FiniteContainer

section CoverCounting

variable {V : Type*}

/-- A cover with codegree at most `D` covers at most `D` edges per cover
member.  This elementary union bound is the bridge between the weighted
container output and the Schur-edge count. -/
theorem card_le_cover_card_mul_of_degree_le
    {H C : Erdos565.Hypergraph V} {D : ℕ} [DecidableEq V]
    (hcover : ContainerA.Covers C H)
    (hdegree : ∀ c ∈ C, H.degree c ≤ D) :
    H.card ≤ C.card * D := by
  let fibers : Finset V → Erdos565.Hypergraph V :=
    fun c ↦ H.filter fun e ↦ c ⊆ e
  have hsub : H ⊆ C.biUnion fibers := by
    intro e he
    obtain ⟨c, hcC, hce⟩ := hcover he
    exact Finset.mem_biUnion.mpr
      ⟨c, hcC, Finset.mem_filter.mpr ⟨he, hce⟩⟩
  calc
    H.card ≤ (C.biUnion fibers).card := Finset.card_le_card hsub
    _ ≤ ∑ c ∈ C, (fibers c).card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ C, D := by
      apply Finset.sum_le_sum
      intro c hc
      exact hdegree c hc
    _ = C.card * D := by simp

/-- If every cover member has size between two and three, its `p`-weight
controls its cardinality from below by `p^3 |C|`. -/
theorem cover_card_mul_cube_le_pWeight
    {C : Erdos565.Hypergraph V} {p : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hlo : ∀ c ∈ C, 2 ≤ c.card)
    (hhi : ∀ c ∈ C, c.card ≤ 3) :
    (C.card : ℝ) * p ^ 3 ≤ C.pWeight p := by
  classical
  rw [Erdos565.Hypergraph.pWeight, Erdos565.Hypergraph.weight]
  calc
    (C.card : ℝ) * p ^ 3 = ∑ _c ∈ C, p ^ 3 := by simp
    _ ≤ ∑ c ∈ C, p ^ c.card := by
      apply Finset.sum_le_sum
      intro c hc
      have hcard : c.card = 2 ∨ c.card = 3 := by
        have := hlo c hc
        have := hhi c hc
        omega
      rcases hcard with hcard | hcard
      · rw [hcard]
        nlinarith [mul_nonneg hp (mul_nonneg hp (sub_nonneg.mpr hp1))]
      · rw [hcard]

/-- Quantitative consequence of a rank-three weighted cover whose members
have codegree at most `D`.  The division-free form is convenient downstream.
-/
theorem sq_mul_card_le_of_weighted_cover
    {H C : Erdos565.Hypergraph V} {X : Finset V} {p : ℝ} {D : ℕ}
    [DecidableEq V]
    (hp : 0 < p) (hp1 : p ≤ 1)
    (hcover : ContainerA.Covers C H)
    (hlo : ∀ c ∈ C, 2 ≤ c.card)
    (hhi : ∀ c ∈ C, c.card ≤ 3)
    (hweight : C.pWeight p ≤ p * X.card)
    (hdegree : ∀ c ∈ C, H.degree c ≤ D) :
    p ^ 2 * (H.card : ℝ) ≤ D * (X.card : ℝ) := by
  have hCweight : (C.card : ℝ) * p ^ 3 ≤ p * X.card :=
    (cover_card_mul_cube_le_pWeight hp.le hp1 hlo hhi).trans hweight
  have hC : p ^ 2 * (C.card : ℝ) ≤ X.card := by
    apply le_of_mul_le_mul_left _ hp
    calc
      p * (p ^ 2 * (C.card : ℝ)) = (C.card : ℝ) * p ^ 3 := by ring
      _ ≤ p * X.card := hCweight
  have hHCnat : H.card ≤ C.card * D :=
    card_le_cover_card_mul_of_degree_le hcover hdegree
  have hHC : (H.card : ℝ) ≤ (C.card : ℝ) * D := by
    exact_mod_cast hHCnat
  calc
    p ^ 2 * (H.card : ℝ) ≤ p ^ 2 * ((C.card : ℝ) * D) :=
      mul_le_mul_of_nonneg_left hHC (sq_nonneg p)
    _ = D * (p ^ 2 * (C.card : ℝ)) := by ring
    _ ≤ D * (X.card : ℝ) :=
      mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg D)

end CoverCounting

section SpecializedEdgeBound

variable {n : ℕ} {p : ℝ}

/-- The division-free Schur-edge estimate furnished by a finite container.
The local codegree hypothesis is discharged by the Schur-hypergraph
codegree lemma in the final public specialization. -/
theorem schurContainer_edge_bound_of_degree
    (I : Finset (Fin n)) (hp : 0 < p) (hp1 : p ≤ 1)
    (hpmax : p ≤ 1 / 72)
    (hI : (schurHypergraph n).IsIndependent I)
    (hdegree : ∀ c : Finset (Fin n), 2 ≤ c.card →
      (schurHypergraph n).degree c ≤ 6) :
    p ^ 2 * (((schurHypergraph n).restrict
      (schurContainerOutput I hp hpmax hI).container).card : ℝ) ≤
      6 * ((schurContainerOutput I hp hpmax hI).container.card : ℝ) := by
  let out := schurContainerOutput I hp hpmax hI
  apply sq_mul_card_le_of_weighted_cover hp hp1 out.covers out.edge_card
    (schurContainer_cover_card_le_three I hp hpmax hI) out.weight_le
  intro c hc
  exact (Erdos565.Hypergraph.degree_mono_left
      (Erdos565.Hypergraph.restrict_subset (schurHypergraph n) out.container) c).trans
    (hdegree c (out.edge_card c hc))

end SpecializedEdgeBound

section Canonical

variable {n : ℕ} {p : ℝ}

/-- The deterministic container indexed only by its fingerprint. -/
noncomputable def schurCanonicalContainer (hp : 0 < p) (S : Finset (Fin n)) :
    Finset (Fin n) :=
  Erdos565.SpecialContainerTheorem.canonicalContainer
    (schurHypergraph n) 3 p (by omega) hp S

/-- Canonical representative attached to a putative fingerprint. -/
noncomputable def schurCanonicalRepresentative (hp : 0 < p)
    (S : Finset (Fin n)) : Finset (Fin n) :=
  (ContainerA.algorithmSelector (V := Fin n) p 3 (by omega) hp).representative
    (schurHypergraph n) S

theorem schurCanonicalRepresentative_independent (hp : 0 < p)
    (S : Finset (Fin n)) :
    (schurHypergraph n).IsIndependent (schurCanonicalRepresentative hp S) := by
  exact Erdos565.SpecialContainerTheorem.canonicalRepresentative_independent
    (schurHypergraph n) 3 p (by omega) hp (schurHypergraph_isUniform n) S

/-- Rich container output run on the canonical representative of `S`. -/
noncomputable def schurCanonicalOutput (hp : 0 < p) (hpmax : p ≤ 1 / 72)
    (S : Finset (Fin n)) :
    ContainerA.FiniteContainerOutput (schurHypergraph n)
      (schurCanonicalRepresentative hp S) p 3 :=
  schurContainerOutput (schurCanonicalRepresentative hp S) hp hpmax
    (schurCanonicalRepresentative_independent hp S)

theorem schurCanonicalOutput_container (hp : 0 < p) (hpmax : p ≤ 1 / 72)
    (S : Finset (Fin n)) :
    (schurCanonicalOutput hp hpmax S).container =
      schurCanonicalContainer hp S := by
  let I := schurCanonicalRepresentative hp S
  let hI : (schurHypergraph n).IsIndependent I :=
    schurCanonicalRepresentative_independent hp S
  change (schurContainerOutput I hp hpmax hI).container = _
  calc
    (schurContainerOutput I hp hpmax hI).container =
        (ContainerA.algorithmSelector (V := Fin n) p 3 (by omega) hp).container
          (schurHypergraph n) I := by
      exact ContainerA.Selector.finiteContainer_container_eq_selector_container
        (schurHypergraph n) I p 3 (by omega) hp
        (by norm_num at hpmax ⊢; exact hpmax)
        (schurHypergraph_isUniform n) hI
    _ = schurCanonicalContainer hp S := rfl

/-- Every canonical container obeys the same Schur-edge estimate. -/
theorem schurCanonicalContainer_edge_bound_of_degree
    (hp : 0 < p) (hp1 : p ≤ 1) (hpmax : p ≤ 1 / 72)
    (S : Finset (Fin n))
    (hdegree : ∀ c : Finset (Fin n), 2 ≤ c.card →
      (schurHypergraph n).degree c ≤ 6) :
    p ^ 2 * (((schurHypergraph n).restrict
      (schurCanonicalContainer hp S)).card : ℝ) ≤
      6 * ((schurCanonicalContainer hp S).card : ℝ) := by
  let I := schurCanonicalRepresentative hp S
  let hI : (schurHypergraph n).IsIndependent I :=
    schurCanonicalRepresentative_independent hp S
  have h := schurContainer_edge_bound_of_degree I hp hp1 hpmax hI hdegree
  have hout : (schurContainerOutput I hp hpmax hI).container =
      schurCanonicalContainer hp S := by
    change (schurCanonicalOutput hp hpmax S).container = _
    exact schurCanonicalOutput_container hp hpmax S
  rw [hout] at h
  exact h

/-- Every canonical Schur container has only `O(n)` distinct Schur triples;
the division-free bound is uniform in the fingerprint. -/
theorem schurCanonicalContainer_edge_bound
    (hp : 0 < p) (hp1 : p ≤ 1) (hpmax : p ≤ 1 / 72)
    (S : Finset (Fin n)) :
    p ^ 2 * (((schurHypergraph n).restrict
      (schurCanonicalContainer hp S)).card : ℝ) ≤
      6 * ((schurCanonicalContainer hp S).card : ℝ) :=
  schurCanonicalContainer_edge_bound_of_degree hp hp1 hpmax S
    (schurHypergraph_degree_le_six n)

/-- A sum-free subset of `[1,n]` is covered by a canonical Schur container
whose fingerprint is contained in the input and has size at most `72pn`. -/
theorem exists_schurCanonicalContainer {A : Finset ℕ}
    (hAU : A ⊆ interval n) (hA : SumFree A)
    (hp : 0 < p) (hpmax : p ≤ 1 / 72) :
    ∃ S : Finset (Fin n),
      S ⊆ verticesOf n A ∧
      (S.card : ℝ) ≤ 72 * p * n ∧
      A ⊆ naturalsOf (schurCanonicalContainer hp S) := by
  let I := verticesOf n A
  let hI : (schurHypergraph n).IsIndependent I :=
    sumFree_independent_verticesOf (n := n) hA
  let out := schurContainerOutput I hp hpmax hI
  refine ⟨out.fingerprint, out.fingerprint_subset, ?_, ?_⟩
  · exact schurContainer_fingerprint_card I hp hpmax hI
  · rw [← naturalsOf_verticesOf hAU]
    unfold naturalsOf
    apply Finset.image_mono
    have hout : schurCanonicalContainer hp out.fingerprint = out.container := by
      exact Erdos565.SpecialContainerTheorem.finiteContainer_canonicalContainer
        (schurHypergraph n) 3 p (by omega) hp
        (by norm_num at hpmax ⊢; exact hpmax)
        (schurHypergraph_isUniform n) I hI
    rw [hout]
    exact out.input_subset

end Canonical

end Enumeration
end

/-! ### Upstream module `ErdosProblems/Erdos877/EnumerationFingerprints.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Counting small fingerprints for Erdős Problem 877

The container argument uses fingerprints whose cardinality is at most
`72 * p * n`, with `p = 1 / (72 * R * K)`, `R = 2^K`, and `K = 40`.
This file records a generic weighted-binomial count and a deliberately coarse
but fully explicit specialization showing that all such fingerprints contribute
at most `2 ^ (n / 2^32)` choices.
-/

/-- The fixed depth used in the explicit fingerprint estimate. -/
def fingerprintK : ℕ := 40

/-- The scale `R = 2^K` used in the explicit fingerprint estimate. -/
def fingerprintR : ℕ := 2 ^ fingerprintK

/-- The denominator `R * K` of the fingerprint cardinality cutoff. -/
def fingerprintDenom : ℕ := fingerprintR * fingerprintK

/-- The container parameter `p = 1 / (72 * R * K)`. -/
noncomputable def fingerprintP : ℝ :=
  1 / (72 * (fingerprintR : ℝ) * fingerprintK)

/-- Subsets of `L` whose cardinality is at most `r`. -/
def smallSubsets {α : Type*} [DecidableEq α] (L : Finset α) (r : ℕ) :
    Finset (Finset α) :=
  L.powerset.filter fun S => S.card ≤ r

@[simp] theorem mem_smallSubsets {α : Type*} [DecidableEq α]
    {L S : Finset α} {r : ℕ} :
    S ∈ smallSubsets L r ↔ S ⊆ L ∧ S.card ≤ r := by
  simp [smallSubsets]

/-- Generic weighted-binomial estimate for subsets of a finite type with
cardinality at most `r`. -/
theorem card_smallSubsets_mul_pow_le {α : Type*} [Fintype α] [DecidableEq α]
    (r : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (smallSubsets (Finset.univ : Finset α) r).card * x ^ r ≤
      (1 + x) ^ Fintype.card α := by
  let F := smallSubsets (Finset.univ : Finset α) r
  calc
    (F.card : ℝ) * x ^ r = ∑ _S ∈ F, x ^ r := by simp
    _ ≤ ∑ S ∈ F, x ^ S.card := by
      apply Finset.sum_le_sum
      intro S hS
      exact pow_le_pow_of_le_one hx0 hx1 (mem_smallSubsets.mp hS).2
    _ ≤ ∑ S ∈ (Finset.univ : Finset α).powerset, x ^ S.card := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.filter_subset _ _
      · intro S hS hSF
        positivity
    _ = (1 + x) ^ Fintype.card α := by
      simpa [add_comm] using
        (Finset.sum_pow_mul_eq_add_pow x 1 (Finset.univ : Finset α))

/-- The family of all fingerprints on `Fin n` satisfying the real cutoff from
the container construction. -/
noncomputable def realCutoffFingerprints (n : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powerset.filter fun S =>
    (S.card : ℝ) ≤ 72 * fingerprintP * n

@[simp] theorem mem_realCutoffFingerprints {n : ℕ} {S : Finset (Fin n)} :
    S ∈ realCutoffFingerprints n ↔ (S.card : ℝ) ≤ 72 * fingerprintP * n := by
  classical
  simp [realCutoffFingerprints]

/-- The displayed real cutoff is exactly strong enough to imply the natural
cutoff `card ≤ n / (R*K)`. -/
theorem card_le_div_fingerprintDenom {n : ℕ} {S : Finset (Fin n)}
    (hS : (S.card : ℝ) ≤ 72 * fingerprintP * n) :
    S.card ≤ n / fingerprintDenom := by
  have hcutoff : 72 * fingerprintP * (n : ℝ) =
      (n : ℝ) / fingerprintDenom := by
    simp [fingerprintP, fingerprintDenom, fingerprintR, fingerprintK]
    ring
  rw [hcutoff] at hS
  have hDpos : (0 : ℝ) < fingerprintDenom := by
    norm_num [fingerprintDenom, fingerprintR, fingerprintK]
  have hmul : (S.card : ℝ) * fingerprintDenom ≤ n :=
    (le_div_iff₀ hDpos).mp hS
  apply (Nat.le_div_iff_mul_le (by
    norm_num [fingerprintDenom, fingerprintR, fingerprintK] : 0 < fingerprintDenom)).2
  exact_mod_cast hmul

private theorem one_add_inv_two_pow_pow_le (n : ℕ) :
    (1 + (1 / (2 : ℝ) ^ 64)) ^ n ≤
      (2 : ℝ) ^ (2 * (n / 2 ^ 40 + 1)) := by
  let q := n / 2 ^ 40
  have hmod : n % 2 ^ 40 < 2 ^ 40 := Nat.mod_lt _ (by positivity)
  have hdecomp : n % 2 ^ 40 + 2 ^ 40 * (n / 2 ^ 40) = n :=
    Nat.mod_add_div n (2 ^ 40)
  have hnqNat : n ≤ 2 ^ 40 * (q + 1) := by
    dsimp [q]
    omega
  have hnqReal : (n : ℝ) * (1 / (2 : ℝ) ^ 64) ≤ (q : ℝ) + 1 := by
    have hcast : (n : ℝ) ≤ (2 ^ 40 : ℕ) * (q + 1) := by
      exact_mod_cast hnqNat
    norm_num at hcast ⊢
    linarith
  have hbase : 1 + (1 / (2 : ℝ) ^ 64) ≤ Real.exp (1 / (2 : ℝ) ^ 64) := by
    nlinarith [Real.add_one_le_exp (1 / (2 : ℝ) ^ 64)]
  calc
    (1 + (1 / (2 : ℝ) ^ 64)) ^ n ≤
        Real.exp (1 / (2 : ℝ) ^ 64) ^ n :=
      pow_le_pow_left₀ (by positivity) hbase n
    _ = Real.exp ((n : ℝ) * (1 / (2 : ℝ) ^ 64)) := by
      rw [Real.exp_nat_mul]
    _ ≤ Real.exp (q + 1) := Real.exp_le_exp.mpr hnqReal
    _ = Real.exp 1 ^ (q + 1) := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
    _ ≤ (4 : ℝ) ^ (q + 1) :=
      pow_le_pow_left₀ (by positivity)
        (Real.exp_one_lt_three.le.trans (by norm_num)) _
    _ = (2 : ℝ) ^ (2 * (n / 2 ^ 40 + 1)) := by
      dsimp [q]
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
      exact (pow_mul (2 : ℝ) 2 (n / 2 ^ 40 + 1)).symm

/-- The lower Boolean-lattice layer at the fingerprint denominator has at most
`2 ^ (n / 2^32)` elements.  The estimate holds for every `n`, hence in
particular eventually. -/
theorem card_subsetsUpTo_div_fingerprintDenom_le (n : ℕ) :
    (smallSubsets (Finset.univ : Finset (Fin n)) (n / fingerprintDenom)).card ≤
      2 ^ (n / 2 ^ 32) := by
  classical
  let r := n / fingerprintDenom
  let q := n / 2 ^ 40
  by_cases hn : fingerprintDenom ≤ n
  · have hweighted := card_smallSubsets_mul_pow_le (α := Fin n) r
      (x := (1 / (2 : ℝ) ^ 64)) (by positivity) (by norm_num)
    have hweighted' :
        ((smallSubsets (Finset.univ : Finset (Fin n)) r).card : ℝ) *
            (1 / (2 : ℝ) ^ 64) ^ r ≤
          (1 + (1 / (2 : ℝ) ^ 64)) ^ n := by
      simpa using hweighted
    have hxpos : 0 < (1 / (2 : ℝ) ^ 64) ^ r := by positivity
    have hcancel :
        ((smallSubsets (Finset.univ : Finset (Fin n)) r).card : ℝ) ≤
          ((2 : ℝ) ^ 64) ^ r * (1 + (1 / (2 : ℝ) ^ 64)) ^ n := by
      have hdiv := (le_div_iff₀ hxpos).2 hweighted'
      calc
        ((smallSubsets (Finset.univ : Finset (Fin n)) r).card : ℝ) ≤
            (1 + (1 / (2 : ℝ) ^ 64)) ^ n /
              (1 / (2 : ℝ) ^ 64) ^ r := hdiv
        _ = ((2 : ℝ) ^ 64) ^ r * (1 + (1 / (2 : ℝ) ^ 64)) ^ n := by
          field_simp
          rw [← mul_pow]
          norm_num
    have hsmall := one_add_inv_two_pow_pow_le n
    have hreal :
        ((smallSubsets (Finset.univ : Finset (Fin n)) r).card : ℝ) ≤
          (2 : ℝ) ^ (64 * r + 2 * (q + 1)) := by
      calc
        ((smallSubsets (Finset.univ : Finset (Fin n)) r).card : ℝ) ≤
            ((2 : ℝ) ^ 64) ^ r * (1 + (1 / (2 : ℝ) ^ 64)) ^ n := hcancel
        _ ≤ ((2 : ℝ) ^ 64) ^ r * (2 : ℝ) ^ (2 * (n / 2 ^ 40 + 1)) :=
          mul_le_mul_of_nonneg_left hsmall (by positivity)
        _ = (2 : ℝ) ^ (64 * r + 2 * (q + 1)) := by
          dsimp [q]
          rw [← pow_mul, ← pow_add]
    have hrq : r ≤ q := by
      have hMD : 2 ^ 40 ≤ fingerprintDenom := by
        norm_num [fingerprintDenom, fingerprintR, fingerprintK]
      have hrD : r * fingerprintDenom ≤ n := by
        simpa [r] using Nat.div_mul_le_self n fingerprintDenom
      apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ 40)).2
      exact (Nat.mul_le_mul_left r hMD).trans hrD
    have hq40 : 40 ≤ q := by
      apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ 40)).2
      simpa [q, fingerprintDenom, fingerprintR, fingerprintK, mul_comm] using hn
    have hqTarget : 256 * q ≤ n / 2 ^ 32 := by
      have hqeq : q = (n / 2 ^ 32) / 256 := by
        dsimp [q]
        symm
        rw [Nat.div_div_eq_div_mul]
      rw [hqeq, mul_comm]
      exact Nat.div_mul_le_self (n / 2 ^ 32) 256
    have hexponent : 64 * r + 2 * (q + 1) ≤ n / 2 ^ 32 := by
      have : 64 * r + 2 * (q + 1) ≤ 256 * q := by omega
      exact this.trans hqTarget
    have hreal' :
        ((smallSubsets (Finset.univ : Finset (Fin n)) r).card : ℝ) ≤
          (2 : ℝ) ^ (n / 2 ^ 32) :=
      hreal.trans (pow_le_pow_right₀ (by norm_num) hexponent)
    exact_mod_cast hreal'
  · have hnlt : n < fingerprintDenom := Nat.lt_of_not_ge hn
    have hr0 : n / fingerprintDenom = 0 := Nat.div_eq_of_lt hnlt
    have hfamily : smallSubsets (Finset.univ : Finset (Fin n)) 0 = {∅} := by
      ext S
      simp [smallSubsets]
    rw [hr0, hfamily]
    exact Nat.one_le_two_pow

/-- The real-cutoff fingerprint family is contained in the preceding lower
layer, and therefore satisfies the same explicit estimate. -/
theorem card_realCutoffFingerprints_le (n : ℕ) :
    (realCutoffFingerprints n).card ≤ 2 ^ (n / 2 ^ 32) := by
  classical
  calc
    (realCutoffFingerprints n).card ≤
        (smallSubsets (Finset.univ : Finset (Fin n)) (n / fingerprintDenom)).card := by
      apply Finset.card_le_card
      intro S hS
      rw [mem_smallSubsets]
      exact ⟨Finset.subset_univ _, card_le_div_fingerprintDenom
        (mem_realCutoffFingerprints.mp hS)⟩
    _ ≤ 2 ^ (n / 2 ^ 32) := card_subsetsUpTo_div_fingerprintDenom_le n

end

/-! ### Upstream module `ErdosProblems/Erdos877/EnumerationSupersaturationAlt.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# A rank-form supersaturation bound for Schur triples

This is an independent aggregation of the reflection estimate proved in
`EnumerationSupersaturation`.  If `A \subseteq {1, ..., n}`, put
`d = 2 |A| - n` and `r = \lfloor d/2\rfloor`.  We prove the completely finite
inequality

`r^2 \le 2 e(A) + 3 r`,

where `e(A)` is the number of unordered Schur triples with distinct summands.
Consequently `e(A) = o(n^2)` forces `|A| \le n/2 + o(n)`.  The loss of the
diagonal triples `x+x=2x` is absorbed by the additive `2r` term.
-/

namespace EnumerationAlt

open Enumeration

/-- Entries of `A` strictly above `z`. -/
noncomputable def above (A : Finset ℕ) (z : ℕ) : Finset ℕ :=
  A.filter (fun x ↦ z < x)

@[simp] theorem mem_above {A : Finset ℕ} {z x : ℕ} :
    x ∈ above A z ↔ x ∈ A ∧ z < x := by
  classical
  simp [above]

/-- The increasing enumeration of a finite set. -/
noncomputable def entry (A : Finset ℕ) : Fin A.card → ℕ :=
  A.orderEmbOfFin rfl

@[simp] theorem entry_mem (A : Finset ℕ) (i : Fin A.card) :
    entry A i ∈ A := by
  simp [entry]

theorem entry_strictMono (A : Finset ℕ) : StrictMono (entry A) :=
  (A.orderEmbOfFin rfl).strictMono

/-- Exactly `i` entries precede the entry of rank `i`. -/
theorem card_below_entry (A : Finset ℕ) (i : Fin A.card) :
    (below A (entry A i)).card = i := by
  classical
  let f : Fin A.card ↪ ℕ := (A.orderEmbOfFin rfl).toEmbedding
  have hset : below A (entry A i) =
      (Finset.Iio i).map f := by
    ext x
    simp only [mem_below, Finset.mem_map, Finset.mem_Iio]
    constructor
    · rintro ⟨hxA, hxi⟩
      obtain ⟨j, rfl⟩ := by
        have : x ∈ Set.range (A.orderEmbOfFin rfl) := by
          simpa [Finset.range_orderEmbOfFin] using hxA
        exact this
      refine ⟨j, ?_, rfl⟩
      exact (entry_strictMono A).lt_iff_lt.mp hxi
    · rintro ⟨j, hji, rfl⟩
      exact ⟨entry_mem A j, (entry_strictMono A hji)⟩
  rw [hset, Finset.card_map]
  simp

/-- Exactly the remaining `|A|-i-1` entries follow the entry of rank `i`. -/
theorem card_above_entry (A : Finset ℕ) (i : Fin A.card) :
    (above A (entry A i)).card = A.card - i - 1 := by
  classical
  let f : Fin A.card ↪ ℕ := (A.orderEmbOfFin rfl).toEmbedding
  have hset : above A (entry A i) =
      (Finset.Ioi i).map f := by
    ext x
    simp only [mem_above, Finset.mem_map, Finset.mem_Ioi]
    constructor
    · rintro ⟨hxA, hix⟩
      obtain ⟨j, rfl⟩ := by
        have : x ∈ Set.range (A.orderEmbOfFin rfl) := by
          simpa [Finset.range_orderEmbOfFin] using hxA
        exact this
      refine ⟨j, ?_, rfl⟩
      exact (entry_strictMono A).lt_iff_lt.mp hix
    · rintro ⟨j, hij, rfl⟩
      exact ⟨entry_mem A j, (entry_strictMono A hij)⟩
  rw [hset, Finset.card_map, Fin.card_Ioi]
  omega

/-- The rank-`i` entry cannot be too far to the right in `[1,n]`. -/
theorem entry_add_card_le (A : Finset ℕ) (n : ℕ) (hA : A ⊆ interval n)
    (i : Fin A.card) :
    A.card + entry A i ≤ n + i + 1 := by
  classical
  have habove : above A (entry A i) ⊆ Finset.Ioc (entry A i) n := by
    intro x hx
    have hx' := mem_above.mp hx
    exact Finset.mem_Ioc.mpr ⟨hx'.2, (mem_interval.mp (hA hx'.1)).2⟩
  have hcard := Finset.card_le_card habove
  rw [card_above_entry] at hcard
  have hie : (i : ℕ) < A.card := i.isLt
  have hzin : entry A i ≤ n := (mem_interval.mp (hA (entry_mem A i))).2
  simp only [Nat.card_Ioc] at hcard
  omega

/-- Pointwise rank form of the reflection estimate. -/
theorem rank_le_add_pairsAt (A : Finset ℕ) (n : ℕ) (hA : A ⊆ interval n)
    (i : Fin A.card) :
    A.card + i ≤ n + 2 * (pairsAt A (entry A i)).card + 3 := by
  have hreflect := two_mul_card_below_le_add_pairsAt A (entry A i)
  rw [card_below_entry] at hreflect
  have hentry := entry_add_card_le A n hA i
  omega

/-- Half of the excess of `A` over `n/2`. -/
def halfExcess (A : Finset ℕ) (n : ℕ) : ℕ :=
  (2 * A.card - n) / 2

/-- The last `halfExcess A n` ranks in the increasing enumeration of `A`. -/
noncomputable def tailRanks (A : Finset ℕ) (n : ℕ) : Finset (Fin A.card) :=
  Finset.univ.filter fun i ↦ A.card - halfExcess A n ≤ i

@[simp] theorem mem_tailRanks {A : Finset ℕ} {n : ℕ} {i : Fin A.card} :
    i ∈ tailRanks A n ↔ A.card - halfExcess A n ≤ i := by
  classical
  simp [tailRanks]

theorem halfExcess_le_card (A : Finset ℕ) (n : ℕ) :
    halfExcess A n ≤ A.card := by
  unfold halfExcess
  omega

/-- There are exactly `halfExcess A n` selected tail ranks. -/
theorem card_tailRanks (A : Finset ℕ) (n : ℕ) :
    (tailRanks A n).card = halfExcess A n := by
  classical
  by_cases hr : halfExcess A n = 0
  · simp [tailRanks, hr]
  · have hrpos : 0 < halfExcess A n := Nat.pos_of_ne_zero hr
    have hrle := halfExcess_le_card A n
    let j : Fin A.card := ⟨A.card - halfExcess A n, by omega⟩
    have htail : tailRanks A n = Finset.Ici j := by
      ext i
      rw [mem_tailRanks, Finset.mem_Ici]
      change A.card - halfExcess A n ≤ i.val ↔
        A.card - halfExcess A n ≤ i.val
      rfl
    rw [htail, Fin.card_Ici]
    simp [j]
    omega

/-- Every selected tail rank supports linearly many Schur pairs. -/
theorem halfExcess_le_pairsAt_of_mem_tailRanks
    (A : Finset ℕ) (n : ℕ) (hA : A ⊆ interval n)
    (i : Fin A.card) (hi : i ∈ tailRanks A n) :
    halfExcess A n ≤ 2 * (pairsAt A (entry A i)).card + 3 := by
  have hirank := mem_tailRanks.mp hi
  have hpoint := rank_le_add_pairsAt A n hA i
  unfold halfExcess at hirank ⊢
  omega

/-- The Schur-pair fibers over the selected ranks are pairwise disjoint. -/
theorem pairwiseDisjoint_pairsAt_entry (A : Finset ℕ) (n : ℕ) :
    ((tailRanks A n : Finset (Fin A.card)) : Set (Fin A.card)).PairwiseDisjoint
      (fun i ↦ pairsAt A (entry A i)) := by
  intro i hi j hj hij
  apply pairsAt_disjoint
  exact (entry_strictMono A).injective.ne hij

/-- The union of the selected fibers is contained in all Schur pairs. -/
theorem biUnion_pairsAt_entry_subset_schurPairs (A : Finset ℕ) (n : ℕ) :
    (tailRanks A n).biUnion (fun i ↦ pairsAt A (entry A i)) ⊆ schurPairs A := by
  classical
  intro p hp
  obtain ⟨i, hi, hp⟩ := Finset.mem_biUnion.mp hp
  exact pairsAt_subset_schurPairs (entry_mem A i) hp

/-- Summing the disjoint target fibers never exceeds the total Schur-pair
count. -/
theorem sum_card_pairsAt_entry_le (A : Finset ℕ) (n : ℕ) :
    ∑ i ∈ tailRanks A n, (pairsAt A (entry A i)).card ≤ (schurPairs A).card := by
  classical
  calc
    ∑ i ∈ tailRanks A n, (pairsAt A (entry A i)).card =
        ((tailRanks A n).biUnion (fun i ↦ pairsAt A (entry A i))).card := by
      symm
      exact Finset.card_biUnion (pairwiseDisjoint_pairsAt_entry A n)
    _ ≤ (schurPairs A).card :=
      Finset.card_le_card (biUnion_pairsAt_entry_subset_schurPairs A n)

/-- **Finite Schur supersaturation.**  For `A ⊆ {1,...,n}`, let
`r = ⌊(2|A|-n)/2⌋`.  Then the number `e(A)` of distinct-summand,
unordered Schur pairs satisfies `r² ≤ 2 e(A) + 3r`.

This is the parametric near-half estimate needed by the container argument.
In particular it remains effective when the excess density is as small as
`2⁻³⁵`; no fixed coarse density threshold is built into the statement. -/
theorem halfExcess_sq_le_schurPairs (A : Finset ℕ) (n : ℕ)
    (hA : A ⊆ interval n) :
    halfExcess A n * halfExcess A n ≤
      2 * (schurPairs A).card + 3 * halfExcess A n := by
  classical
  let r := halfExcess A n
  let T := tailRanks A n
  have hpoint : ∀ i ∈ T, r ≤ 2 * (pairsAt A (entry A i)).card + 3 := by
    intro i hi
    exact halfExcess_le_pairsAt_of_mem_tailRanks A n hA i hi
  have hsum : ∑ i ∈ T, r ≤
      ∑ i ∈ T, (2 * (pairsAt A (entry A i)).card + 3) := by
    exact Finset.sum_le_sum fun i hi ↦ hpoint i hi
  have hTcard : T.card = r := by
    exact card_tailRanks A n
  have hfibers : ∑ i ∈ T, (pairsAt A (entry A i)).card ≤
      (schurPairs A).card := by
    exact sum_card_pairsAt_entry_le A n
  have hsum' : r * r ≤
      2 * (∑ i ∈ T, (pairsAt A (entry A i)).card) + 3 * r := by
    simpa [Finset.sum_add_distrib, Finset.mul_sum, hTcard, Nat.mul_comm,
      Nat.mul_left_comm, Nat.mul_assoc] using hsum
  exact hsum'.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hfibers) (3 * r))

/-- Any explicit lower bound `q` for the half-excess yields an explicit
quadratic lower bound, with only the harmless linear error `3n`. -/
theorem sq_le_two_mul_schurPairs_add_three_mul_n_of_le_halfExcess
    (A : Finset ℕ) (n q : ℕ) (hA : A ⊆ interval n)
    (hq : q ≤ halfExcess A n) :
    q * q ≤ 2 * (schurPairs A).card + 3 * n := by
  have hcard : A.card ≤ n := by
    simpa using Finset.card_le_card hA
  calc
    q * q ≤ halfExcess A n * halfExcess A n := Nat.mul_le_mul hq hq
    _ ≤ 2 * (schurPairs A).card + 3 * halfExcess A n :=
      halfExcess_sq_le_schurPairs A n hA
    _ ≤ 2 * (schurPairs A).card + 3 * n := by
      exact Nat.add_le_add_left
        (Nat.mul_le_mul_left 3 ((halfExcess_le_card A n).trans hcard)) _

/-- The concrete density threshold used in the Erdős 877 argument implies
a concrete lower bound for the half-excess. -/
theorem fixedDensity_halfExcess_lowerBound (A : Finset ℕ) (n : ℕ)
    (h : ((2 : ℕ) ^ 34 + 1) * n ≤ (2 : ℕ) ^ 35 * A.card) :
    n / (2 : ℕ) ^ 35 - 1 ≤ halfExcess A n := by
  unfold halfExcess
  norm_num [pow_succ] at h ⊢
  omega

/-- At the `2⁻³⁵` excess-density threshold, the distinct Schur triples
already satisfy a uniform quadratic lower bound (up to a linear error). -/
theorem fixedDensity_sq_le_schurPairs (A : Finset ℕ) (n : ℕ)
    (hA : A ⊆ interval n)
    (h : ((2 : ℕ) ^ 34 + 1) * n ≤ (2 : ℕ) ^ 35 * A.card) :
    (n / (2 : ℕ) ^ 35 - 1) * (n / (2 : ℕ) ^ 35 - 1) ≤
      2 * (schurPairs A).card + 3 * n := by
  exact sq_le_two_mul_schurPairs_add_three_mul_n_of_le_halfExcess A n _ hA
    (fixedDensity_halfExcess_lowerBound A n h)

end EnumerationAlt
end

/-! ### Upstream module `ErdosProblems/Erdos877/EnumerationArithmetic.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
namespace Enumeration

/-- The reciprocal of the fixed container parameter, recorded integrally. -/
def fingerprintScale : ℕ := 72 * fingerprintR * fingerprintK

theorem fingerprintScale_pos : 0 < fingerprintScale := by
  norm_num [fingerprintScale, fingerprintR, fingerprintK]

theorem fingerprintP_eq_inv_scale :
    fingerprintP = ((fingerprintScale : ℕ) : ℝ)⁻¹ := by
  simp only [fingerprintP, fingerprintScale, one_div]
  norm_num

/-- Clearing the fixed positive denominator in the container edge bound. -/
theorem edge_bound_to_nat {e m : ℕ}
    (h : fingerprintP ^ 2 * (e : ℝ) ≤ 6 * (m : ℝ)) :
    e ≤ 6 * m * fingerprintScale ^ 2 := by
  have hs : 0 < ((fingerprintScale : ℕ) : ℝ) := by
    exact_mod_cast fingerprintScale_pos
  have hdiv :
      (e : ℝ) / ((fingerprintScale : ℕ) : ℝ) ^ 2 ≤ 6 * (m : ℝ) := by
    rw [fingerprintP_eq_inv_scale] at h
    convert h using 1
    all_goals field_simp
  have hmul := (div_le_iff₀ (sq_pos_of_pos hs)).mp hdiv
  exact_mod_cast hmul

/-- The integral coefficient controlling the supersaturation error. -/
def enumerationLinearConstant : ℕ := 12 * fingerprintScale ^ 2 + 3

theorem enumerationLinearConstant_pos : 0 < enumerationLinearConstant := by
  simp [enumerationLinearConstant]

theorem schur_linear_bound {e m n : ℕ}
    (hm : m ≤ n)
    (hedge : fingerprintP ^ 2 * (e : ℝ) ≤ 6 * (m : ℝ)) :
    2 * e + 3 * n ≤ enumerationLinearConstant * n := by
  have he : e ≤ 6 * m * fingerprintScale ^ 2 := edge_bound_to_nat hedge
  calc
    2 * e + 3 * n ≤ 2 * (6 * m * fingerprintScale ^ 2) + 3 * n := by omega
    _ ≤ 2 * (6 * n * fingerprintScale ^ 2) + 3 * n := by
      gcongr
    _ = enumerationLinearConstant * n := by
      simp only [enumerationLinearConstant]
      ring

theorem square_floor_sub_one_eventually (d K n : ℕ)
    (hd : 1 ≤ d) (hK : 1 ≤ K) (hn : 4 * K * d * d ≤ n) :
    K * n < (n / d - 1) * (n / d - 1) := by
  let t := n / d
  let q := t - 1
  have hnlt : n < d * (t + 1) := by
    calc
      n < n / d * d + d := Nat.lt_div_mul_add hd
      _ = d * (t + 1) := by simp [t]; ring
  have ht : 2 * K * d + 1 ≤ t := by
    nlinarith
  have hq : 2 * K * d ≤ q := by
    dsimp [q]
    omega
  have hq2 : 2 ≤ q := by nlinarith
  have htq : t = q + 1 := by
    dsimp [q]
    omega
  have hnq : n < d * (q + 2) := by
    rw [htq] at hnlt
    simpa [add_assoc] using hnlt
  have hleft : K * n < K * (d * (q + 2)) := by
    nlinarith
  have hright : K * (d * (q + 2)) ≤ q * q := by
    nlinarith
  simpa [q, t] using hleft.trans_le hright

theorem card_le_half_add_small_of_fixedDensity_failure {m n : ℕ}
    (h : ¬ (((2 : ℕ) ^ 34 + 1) * n ≤ (2 : ℕ) ^ 35 * m)) :
    m ≤ n / 2 + n / 2 ^ 32 := by
  norm_num [pow_succ] at h ⊢
  omega

end Enumeration

end

/-! ### Upstream module `ErdosProblems/Erdos877/Enumeration.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Enumeration of sum-free subsets

This file combines the finite Schur-hypergraph container, supersaturation,
and fingerprint count.  Its final theorem is the explicit eventual
`2^(1/2+o(1))` upper bound needed in the resolution of Erdős Problem 877.
-/

open _root_.Filter
namespace Enumeration

theorem fingerprintP_pos : 0 < fingerprintP := by
  norm_num [fingerprintP, fingerprintR, fingerprintK]

theorem fingerprintP_le_one : fingerprintP ≤ 1 := by
  norm_num [fingerprintP, fingerprintR, fingerprintK]

theorem fingerprintP_le_one_div_72 : fingerprintP ≤ 1 / 72 := by
  norm_num [fingerprintP, fingerprintR, fingerprintK]

@[simp] theorem card_naturalsOf {n : ℕ} (I : Finset (Fin n)) :
    (naturalsOf I).card = I.card := by
  exact Finset.card_image_iff.mpr vertexNat_injective.injOn

/-- A completely explicit threshold beyond which the quadratic
supersaturation term dominates the linear container edge bound. -/
def enumerationCutoff : ℕ :=
  4 * enumerationLinearConstant * (2 ^ 35) * (2 ^ 35)

/-- Uniformly in the fingerprint, every canonical container is eventually
within `2⁻³² n` of the half-size barrier. -/
theorem schurCanonicalContainer_card_le (n : ℕ) (hn : enumerationCutoff ≤ n)
    (S : Finset (Fin n)) :
    (schurCanonicalContainer (n := n) fingerprintP_pos S).card ≤
      n / 2 + n / 2 ^ 32 := by
  let C := schurCanonicalContainer (n := n) fingerprintP_pos S
  let A := naturalsOf C
  have hCcard : C.card ≤ n := by
    calc
      C.card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_le_card (Finset.subset_univ C)
      _ = n := by simp
  have hnotDense :
      ¬ (((2 : ℕ) ^ 34 + 1) * n ≤ (2 : ℕ) ^ 35 * C.card) := by
    intro hdense
    have hAinterval : A ⊆ interval n := naturalsOf_subset_interval C
    have hdenseA :
        ((2 : ℕ) ^ 34 + 1) * n ≤ (2 : ℕ) ^ 35 * A.card := by
      simpa [A] using hdense
    have hsup := Erdos877.EnumerationAlt.fixedDensity_sq_le_schurPairs
      A n hAinterval hdenseA
    have hedgeC := schurCanonicalContainer_edge_bound
      fingerprintP_pos fingerprintP_le_one fingerprintP_le_one_div_72 S
    have hedgePairs :
        fingerprintP ^ 2 * ((schurPairs A).card : ℝ) ≤ 6 * (C.card : ℝ) := by
      change fingerprintP ^ 2 *
        ((schurPairs (naturalsOf C)).card : ℝ) ≤ 6 * (C.card : ℝ)
      rw [card_schurPairs_eq_card_schurHypergraph_restrict n C]
      exact hedgeC
    have hlinear :
        2 * (schurPairs A).card + 3 * n ≤ enumerationLinearConstant * n :=
      schur_linear_bound hCcard hedgePairs
    have hsquare :
        enumerationLinearConstant * n <
          (n / (2 : ℕ) ^ 35 - 1) * (n / (2 : ℕ) ^ 35 - 1) := by
      apply square_floor_sub_one_eventually
      · norm_num
      · exact enumerationLinearConstant_pos
      · exact hn
    omega
  have hsmall := card_le_half_add_small_of_fixedDensity_failure hnotDense
  simpa [C] using hsmall

/-- The explicit finite union of Boolean lattices supplied by the canonical
containers. -/
noncomputable def sumFreeContainerCover (n : ℕ) : Finset (Finset ℕ) :=
  (realCutoffFingerprints n).biUnion fun S ↦
    (naturalsOf (schurCanonicalContainer (n := n) fingerprintP_pos S)).powerset

theorem sumFreeSets_subset_containerCover (n : ℕ) :
    sumFreeSets n ⊆ sumFreeContainerCover n := by
  classical
  intro A hA
  have hAdata := mem_sumFreeSets.mp hA
  obtain ⟨S, hSA, hScard, hAC⟩ :=
    exists_schurCanonicalContainer hAdata.1 hAdata.2
      fingerprintP_pos fingerprintP_le_one_div_72
  rw [sumFreeContainerCover, Finset.mem_biUnion]
  refine ⟨S, mem_realCutoffFingerprints.mpr hScard, ?_⟩
  exact Finset.mem_powerset.mpr hAC

/-- Counting a finite union of Boolean lattices when all canonical
containers have cardinality at most `M`. -/
theorem sumFreeCount_le_fingerprints_mul_pow (n M : ℕ)
    (hsmall : ∀ S ∈ realCutoffFingerprints n,
      (schurCanonicalContainer (n := n) fingerprintP_pos S).card ≤ M) :
    sumFreeCount n ≤ (realCutoffFingerprints n).card * 2 ^ M := by
  classical
  calc
    sumFreeCount n = (sumFreeSets n).card := rfl
    _ ≤ (sumFreeContainerCover n).card :=
      Finset.card_le_card (sumFreeSets_subset_containerCover n)
    _ ≤ ∑ S ∈ realCutoffFingerprints n,
        ((naturalsOf (schurCanonicalContainer (n := n)
          fingerprintP_pos S)).powerset).card := by
      exact Finset.card_biUnion_le
    _ ≤ ∑ _S ∈ realCutoffFingerprints n, 2 ^ M := by
      apply Finset.sum_le_sum
      intro S hS
      rw [Finset.card_powerset, card_naturalsOf]
      exact pow_le_pow_right' (by omega : (1 : ℕ) ≤ 2) (hsmall S hS)
    _ = (realCutoffFingerprints n).card * 2 ^ M := by simp

/-- Explicit finite form of the eventual Cameron--Erdős upper bound. -/
theorem sumFreeCount_le_pow (n : ℕ) (hn : enumerationCutoff ≤ n) :
    sumFreeCount n ≤ 2 ^ (n / 2 + n / 2 ^ 30) := by
  let M := n / 2 + n / 2 ^ 32
  have hcontainers : ∀ S ∈ realCutoffFingerprints n,
      (schurCanonicalContainer (n := n) fingerprintP_pos S).card ≤ M := by
    intro S hS
    exact schurCanonicalContainer_card_le n hn S
  have hcount := sumFreeCount_le_fingerprints_mul_pow n M hcontainers
  have hfingerprints := card_realCutoffFingerprints_le n
  have hexponent : n / 2 ^ 32 + M ≤ n / 2 + n / 2 ^ 30 := by
    dsimp [M]
    omega
  calc
    sumFreeCount n ≤ (realCutoffFingerprints n).card * 2 ^ M := hcount
    _ ≤ 2 ^ (n / 2 ^ 32) * 2 ^ M :=
      Nat.mul_le_mul_right (2 ^ M) hfingerprints
    _ = 2 ^ (n / 2 ^ 32 + M) := by
      simpa only using (pow_add 2 (n / 2 ^ 32) M).symm
    _ ≤ 2 ^ (n / 2 + n / 2 ^ 30) :=
      pow_le_pow_right' (by omega : (1 : ℕ) ≤ 2) hexponent

/-- All sum-free subsets of `[1,n]` are eventually bounded by
`2^(n/2+n/2³⁰)`. -/
theorem eventually_sumFreeCount_le_pow :
    ∀ᶠ n : ℕ in atTop,
      sumFreeCount n ≤ 2 ^ (n / 2 + n / 2 ^ 30) := by
  filter_upwards [eventually_ge_atTop enumerationCutoff] with n hn
  exact sumFreeCount_le_pow n hn

end Enumeration
end

/-! ### Upstream module `ErdosProblems/Erdos877/Deletion.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

/-!
# Erdős 877: maximality witnesses and good deletions

This file contains the finite incidence argument used in the Łuczak--Schoen
count.  A point omitted from a maximal sum-free set is blocked by a fixed
ordered pair of elements of the set.  Consequently, after deleting `B`, every
newly addable point is either in `B` or has a chosen pair hit by `B`.

The last part is deliberately phrased as elementary finite sums.  In
particular, no probability space is needed for the fixed-proportion good
deletion estimate.
-/

/-- An ordered pair in `A` witnessing why `i` cannot be adjoined to `A`.

The second alternative is the natural-number version of `i = a - b`.  In the
last alternative the ordered pair repeats the single element `2 * i`.
-/
def IsWitness (A : Finset ℕ) (i : ℕ) (w : ℕ × ℕ) : Prop :=
  w.1 ∈ A ∧ w.2 ∈ A ∧
    (i = w.1 + w.2 ∨ i + w.2 = w.1 ∨ (2 * i = w.1 ∧ w.1 = w.2))

/-- Maximality supplies a blocking ordered pair for every omitted ambient
point. -/
theorem exists_isWitness_of_maximal {U A : Finset ℕ}
    (hA : MaximalSumFreeIn U A) {i : ℕ} (hiU : i ∈ U) (hiA : i ∉ A)
    (hi0 : 0 < i) :
    ∃ w : ℕ × ℕ, IsWitness A i w := by
  have hnfree : ¬ SumFree (insert i A) := by
    intro hfree
    exact hA.not_addable hiU ⟨hiA, hfree⟩
  unfold SumFree at hnfree
  push Not at hnfree
  obtain ⟨b, c, hb, hc, hsum⟩ := hnfree
  rcases Finset.mem_insert.mp hb with hbi | hbA
  · subst b
    rcases Finset.mem_insert.mp hc with hci | hcA
    · subst c
      have htwo : 2 * i ∈ A := by
        rcases Finset.mem_insert.mp hsum with hii | htwo
        · omega
        · simpa [two_mul] using htwo
      exact ⟨(2 * i, 2 * i), htwo, htwo, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    · rcases Finset.mem_insert.mp hsum with hii | hsumA
      · have hc0 : c = 0 := by omega
        subst c
        exact (hA.sumFree.zero_not_mem hcA).elim
      · exact ⟨(i + c, c), hsumA, hcA, Or.inr (Or.inl rfl)⟩
  · rcases Finset.mem_insert.mp hc with hci | hcA
    · subst c
      rcases Finset.mem_insert.mp hsum with hii | hsumA
      · have hb0 : b = 0 := by omega
        subst b
        exact (hA.sumFree.zero_not_mem hbA).elim
      · exact ⟨(b + i, b), hsumA, hbA, Or.inr (Or.inl (by omega))⟩
    · have hnotA : b + c ∉ A := hA.sumFree hbA hcA
      have hei : b + c = i := by
        rcases Finset.mem_insert.mp hsum with hei | hmem
        · exact hei
        · exact (hnotA hmem).elim
      exact ⟨(b, c), hbA, hcA, Or.inl hei.symm⟩

/-- A globally chosen witness.  Outside `interval n \ A` its value is irrelevant. -/
noncomputable def chosenWitness (n : ℕ) (A : Finset ℕ)
    (hA : MaximalSumFreeIn (interval n) A)
    (i : ℕ) : ℕ × ℕ := by
  classical
  by_cases hi : i ∈ interval n ∧ i ∉ A
  · exact Classical.choose
      (exists_isWitness_of_maximal hA hi.1 hi.2 (by
        have := (mem_interval.mp hi.1).1
        omega))
  · exact (0, 0)

theorem chosenWitness_spec {n : ℕ} {A : Finset ℕ}
    (hA : MaximalSumFreeIn (interval n) A)
    {i : ℕ} (hiU : i ∈ interval n) (hiA : i ∉ A) :
    IsWitness A i (chosenWitness n A hA i) := by
  classical
  rw [chosenWitness]
  split
  · exact Classical.choose_spec (exists_isWitness_of_maximal hA hiU hiA
      (by
        have := (mem_interval.mp hiU).1
        omega))
  · rename_i h
    exact (h ⟨hiU, hiA⟩).elim

/-- Ambient points outside `A` whose chosen pair is hit by `B`. -/
noncomputable def hitSet (n : ℕ) (A : Finset ℕ)
    (hA : MaximalSumFreeIn (interval n) A)
    (B : Finset ℕ) : Finset ℕ :=
  (interval n \ A).filter fun i ↦
    (chosenWitness n A hA i).1 ∈ B ∨ (chosenWitness n A hA i).2 ∈ B

/-- The number of omitted ambient points whose chosen pair is hit by `B`. -/
noncomputable def hitCount (n : ℕ) (A : Finset ℕ)
    (hA : MaximalSumFreeIn (interval n) A)
    (B : Finset ℕ) : ℕ :=
  (hitSet n A hA B).card

/-- The finite set of ambient points that can be newly adjoined to `S`. -/
noncomputable def addableSet (U S : Finset ℕ) : Finset ℕ :=
  U.filter (Addable S)

@[simp] theorem mem_addableSet {U S : Finset ℕ} {x : ℕ} :
    x ∈ addableSet U S ↔ x ∈ U ∧ Addable S x := by
  classical
  simp [addableSet]

/-- If the selected witness pair survives a deletion, the omitted point is
still not addable. -/
theorem not_addable_of_witness_survives {A B : Finset ℕ} {i : ℕ × ℕ}
    {x : ℕ} (hw : IsWitness A x i) (hi1 : i.1 ∉ B) (hi2 : i.2 ∉ B) :
    ¬ Addable (A \ B) x := by
  intro hx
  have hi1s : i.1 ∈ A \ B := Finset.mem_sdiff.mpr ⟨hw.1, hi1⟩
  have hi2s : i.2 ∈ A \ B := Finset.mem_sdiff.mpr ⟨hw.2.1, hi2⟩
  rcases hw.2.2 with hsum | hdiff | hdouble
  · exact hx.sumFree_insert
      (Finset.mem_insert_of_mem hi1s) (Finset.mem_insert_of_mem hi2s)
      (by simp [hsum])
  · exact hx.sumFree_insert
      (Finset.mem_insert_self x (A \ B)) (Finset.mem_insert_of_mem hi2s)
      (by simpa [hdiff] using Finset.mem_insert_of_mem hi1s)
  · exact hx.sumFree_insert
      (Finset.mem_insert_self x (A \ B)) (Finset.mem_insert_self x (A \ B))
      (by
        have hxx : x + x = i.1 := by omega
        rw [hxx]
        exact Finset.mem_insert_of_mem hi1s)

/-- Every addable point after deleting `B` is either a deleted point or an
omitted point whose fixed witness was hit. -/
theorem addableSet_subset_union_hitSet {n : ℕ} {A B : Finset ℕ}
    (hA : MaximalSumFreeIn (interval n) A) :
    addableSet (interval n) (A \ B) ⊆ B ∪ hitSet n A hA B := by
  classical
  intro x hx
  have hxdata := mem_addableSet.mp hx
  by_cases hxA : x ∈ A
  · have hxB : x ∈ B := by
      by_contra hxB
      exact hxdata.2.not_mem (Finset.mem_sdiff.mpr ⟨hxA, hxB⟩)
    exact Finset.mem_union_left _ hxB
  · apply Finset.mem_union_right
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_sdiff.mpr ⟨hxdata.1, hxA⟩, ?_⟩
    by_contra hhit
    push Not at hhit
    exact not_addable_of_witness_survives
      (chosenWitness_spec hA hxdata.1 hxA) hhit.1 hhit.2 hxdata.2

/-- Deterministic deletion bound: addable points are controlled by deleted
points and selected witnesses hit by the deletion. -/
theorem addable_card_le_card_add_hitCount {n : ℕ} {A B : Finset ℕ}
    (hA : MaximalSumFreeIn (interval n) A) :
    (addableSet (interval n) (A \ B)).card ≤ B.card + hitCount n A hA B := by
  classical
  calc
    (addableSet (interval n) (A \ B)).card ≤ (B ∪ hitSet n A hA B).card :=
      Finset.card_le_card (addableSet_subset_union_hitSet hA)
    _ ≤ B.card + (hitSet n A hA B).card := Finset.card_union_le _ _
    _ = B.card + hitCount n A hA B := rfl

/-! ## Incidence counting on a uniform layer -/

/-- The uniform layer of `k`-element deletions. -/
def kSubsets (A : Finset ℕ) (k : ℕ) : Finset (Finset ℕ) :=
  A.powersetCard k

@[simp] theorem mem_kSubsets {A B : Finset ℕ} {k : ℕ} :
    B ∈ kSubsets A k ↔ B ⊆ A ∧ B.card = k := by
  simp [kSubsets]

@[simp] theorem card_kSubsets (A : Finset ℕ) (k : ℕ) :
    (kSubsets A k).card = A.card.choose k := by
  simp [kSubsets, Finset.card_powersetCard]

/-- The exact number of members of a uniform layer containing one fixed
element. -/
theorem card_kSubsets_filter_mem {A : Finset ℕ} {a k : ℕ}
    (ha : a ∈ A) (hk : 1 ≤ k) :
    ((kSubsets A k).filter fun B ↦ a ∈ B).card =
      (A.card - 1).choose (k - 1) := by
  classical
  have h := Finset.card_filter_powersetCard_subset ({a} : Finset ℕ) A k
    (by simpa using ha) (by simpa using hk)
  simpa [kSubsets, Finset.singleton_subset_iff] using h

/-- Boolean-sum form of `card_kSubsets_filter_mem`. -/
theorem sum_kSubsets_indicator_mem {A : Finset ℕ} {a k : ℕ}
    (ha : a ∈ A) (hk : 1 ≤ k) :
    (∑ B ∈ kSubsets A k, if a ∈ B then 1 else 0) =
      (A.card - 1).choose (k - 1) := by
  classical
  rw [Finset.sum_boole]
  exact card_kSubsets_filter_mem ha hk

/-- Finite incidence double count: each omitted point has two selected
coordinates, and each coordinate lies in exactly `choose (m-1) (k-1)`
members of the uniform layer. -/
theorem sum_hitCount_le {n k : ℕ} {A : Finset ℕ}
    (hA : MaximalSumFreeIn (interval n) A) (hk : 1 ≤ k) :
    (∑ B ∈ kSubsets A k, hitCount n A hA B) ≤
      2 * (n - A.card) * (A.card - 1).choose (k - 1) := by
  classical
  let D := (A.card - 1).choose (k - 1)
  have hcoord1 (i : ℕ) (hi : i ∈ interval n \ A) :
      (∑ B ∈ kSubsets A k,
        if (chosenWitness n A hA i).1 ∈ B then 1 else 0) = D := by
    have hi' := Finset.mem_sdiff.mp hi
    have hw := chosenWitness_spec hA hi'.1 hi'.2
    simpa [D] using sum_kSubsets_indicator_mem hw.1 hk
  have hcoord2 (i : ℕ) (hi : i ∈ interval n \ A) :
      (∑ B ∈ kSubsets A k,
        if (chosenWitness n A hA i).2 ∈ B then 1 else 0) = D := by
    have hi' := Finset.mem_sdiff.mp hi
    have hw := chosenWitness_spec hA hi'.1 hi'.2
    simpa [D] using sum_kSubsets_indicator_mem hw.2.1 hk
  calc
    (∑ B ∈ kSubsets A k, hitCount n A hA B) =
        ∑ B ∈ kSubsets A k, ∑ i ∈ interval n \ A,
          if (chosenWitness n A hA i).1 ∈ B ∨
              (chosenWitness n A hA i).2 ∈ B then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro B hB
      rw [hitCount, hitSet, Finset.card_filter]
    _ = ∑ i ∈ interval n \ A, ∑ B ∈ kSubsets A k,
          if (chosenWitness n A hA i).1 ∈ B ∨
              (chosenWitness n A hA i).2 ∈ B then 1 else 0 := by
      rw [Finset.sum_comm]
    _ ≤ ∑ i ∈ interval n \ A,
          ((∑ B ∈ kSubsets A k,
              if (chosenWitness n A hA i).1 ∈ B then 1 else 0) +
           (∑ B ∈ kSubsets A k,
              if (chosenWitness n A hA i).2 ∈ B then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro B hB
      by_cases h1 : (chosenWitness n A hA i).1 ∈ B <;>
        by_cases h2 : (chosenWitness n A hA i).2 ∈ B <;> simp [h1, h2]
    _ = ∑ i ∈ interval n \ A, (D + D) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hcoord1 i hi, hcoord2 i hi]
    _ = (interval n \ A).card * (D + D) := by simp
    _ = 2 * (n - A.card) * (A.card - 1).choose (k - 1) := by
      rw [Finset.card_sdiff_of_subset hA.subset, interval_card]
      simp only [D]
      ring

/-- The elementary adjacent-binomial identity in the orientation used by the
incidence calculation. -/
theorem choose_pred_mul {m k : ℕ} (hk : 1 ≤ k) :
    (m - 1).choose (k - 1) * m = m.choose k * k := by
  have h := Nat.choose_mul (n := m) (k := k) (s := 1) hk
  simpa [Nat.choose_one_right, mul_comm] using h.symm

/-- Sum of the deterministic addable bounds over a uniform layer. -/
theorem sum_addable_card_le {n k : ℕ} {A : Finset ℕ}
    (hA : MaximalSumFreeIn (interval n) A) (hk : 1 ≤ k) :
    (∑ B ∈ kSubsets A k, (addableSet (interval n) (A \ B)).card) ≤
      A.card.choose k * k +
        2 * (n - A.card) * (A.card - 1).choose (k - 1) := by
  calc
    (∑ B ∈ kSubsets A k, (addableSet (interval n) (A \ B)).card) ≤
        ∑ B ∈ kSubsets A k, (B.card + hitCount n A hA B) := by
      apply Finset.sum_le_sum
      intro B hB
      exact addable_card_le_card_add_hitCount hA
    _ = (∑ B ∈ kSubsets A k, B.card) +
        ∑ B ∈ kSubsets A k, hitCount n A hA B := by
      rw [Finset.sum_add_distrib]
    _ = A.card.choose k * k +
        ∑ B ∈ kSubsets A k, hitCount n A hA B := by
      congr 1
      calc
        (∑ B ∈ kSubsets A k, B.card) =
            ∑ _B ∈ kSubsets A k, k := by
          apply Finset.sum_congr rfl
          intro B hB
          exact (mem_kSubsets.mp hB).2
        _ = (kSubsets A k).card * k := by simp
        _ = A.card.choose k * k := by rw [card_kSubsets]
    _ ≤ A.card.choose k * k +
        2 * (n - A.card) * (A.card - 1).choose (k - 1) :=
      Nat.add_le_add_left (sum_hitCount_le hA hk) _

/-- Cross-multiplied expectation bound.  If `q*k ≤ |A|`, then the
average number of addable points is at most `(2*n-|A|)/q`. -/
theorem q_mul_sum_addable_card_le {n k q : ℕ} {A : Finset ℕ}
    (hA : MaximalSumFreeIn (interval n) A) (hk : 1 ≤ k)
    (hm : 0 < A.card) (hqk : q * k ≤ A.card) :
    q * (∑ B ∈ kSubsets A k,
      (addableSet (interval n) (A \ B)).card) ≤
      A.card.choose k * (2 * n - A.card) := by
  let m := A.card
  let C := m.choose k
  let D := (m - 1).choose (k - 1)
  let r := n - m
  have hmn : m ≤ n := by
    simpa [m] using (Finset.card_le_card hA.subset).trans_eq (interval_card n)
  have hrm : r + m = n := by
    simp only [r]
    omega
  have hCD : D * m = C * k := by
    simpa [C, D, m] using choose_pred_mul (m := m) hk
  have hqCk : q * C * k ≤ C * m := by
    have := Nat.mul_le_mul_left C hqk
    simpa [m, mul_assoc, mul_left_comm, mul_comm] using this
  have hqDm : q * D * m ≤ C * m := by
    calc
      q * D * m = q * (D * m) := by ring
      _ = q * (C * k) := by rw [hCD]
      _ = q * C * k := by ring
      _ ≤ C * m := hqCk
  have harith : q * (C * k + 2 * r * D) ≤ C * (m + 2 * r) := by
    apply Nat.le_of_mul_le_mul_right (c := m) _ hm
    calc
      q * (C * k + 2 * r * D) * m =
          (q * C * k) * m + 2 * r * (q * D * m) := by ring
      _ ≤ (C * m) * m + 2 * r * (C * m) :=
        Nat.add_le_add (Nat.mul_le_mul_right m hqCk)
          (Nat.mul_le_mul_left (2 * r) hqDm)
      _ = C * (m + 2 * r) * m := by ring
  calc
    q * (∑ B ∈ kSubsets A k,
        (addableSet (interval n) (A \ B)).card) ≤
        q * (C * k + 2 * r * D) := by
      apply Nat.mul_le_mul_left
      simpa [C, D, m, r] using sum_addable_card_le hA hk
    _ ≤ C * (m + 2 * r) := harith
    _ = A.card.choose k * (2 * n - A.card) := by
      simp only [C, m, r]
      congr 1
      omega

/-! ## A fixed positive proportion of good deletions -/

/-- The fixed integer denominator used by the counting proof. -/
def deletionDenom : ℕ := 2 ^ 21

/-! The generic form below also records the denominator `2^23` appearing in
the published normalization and in the detailed write-up. -/

/-- Deletion size for an arbitrary positive integer denominator. -/
def deletionSizeWith (q : ℕ) (A : Finset ℕ) : ℕ := A.card / q

/-- Good uniform deletions for an arbitrary denominator. -/
noncomputable def goodDeletionsWith (q n : ℕ) (A : Finset ℕ) : Finset (Finset ℕ) :=
  (kSubsets A (deletionSizeWith q A)).filter fun B ↦
    q * (addableSet (interval n) (A \ B)).card ≤ 2 * n

/-- Generic fixed-proportion good-deletion lemma.  A density lower bound
`n ≤ d|A|` yields a proportion `1/(2d)`. -/
theorem goodDeletionsWith_card_lower {n q d : ℕ} {A : Finset ℕ}
    (hA : MaximalSumFreeIn (interval n) A) (hq : 0 < q)
    (hdense : n ≤ d * A.card) (hlarge : q ≤ A.card) :
    A.card.choose (deletionSizeWith q A) / (2 * d) ≤
      (goodDeletionsWith q n A).card := by
  classical
  let k := deletionSizeWith q A
  let F := kSubsets A k
  let good := goodDeletionsWith q n A
  let bad := F.filter fun B ↦
    2 * n < q * (addableSet (interval n) (A \ B)).card
  let C := A.card.choose k
  have hk : 1 ≤ k := by
    change 1 ≤ A.card / q
    rw [Nat.le_div_iff_mul_le hq]
    simpa [mul_comm] using hlarge
  have hm : 0 < A.card := lt_of_lt_of_le hq hlarge
  have hqk : q * k ≤ A.card := by
    simpa [k, deletionSizeWith, mul_comm] using Nat.mul_div_le A.card q
  have htotal : q *
      (∑ B ∈ F, (addableSet (interval n) (A \ B)).card) ≤
      C * (2 * n - A.card) := by
    simpa [F, C] using q_mul_sum_addable_card_le hA hk hm hqk
  have hgood : good = F.filter fun B ↦
      q * (addableSet (interval n) (A \ B)).card ≤ 2 * n := by
    rfl
  have hpart : good.card + bad.card = C := by
    have hdisj : Disjoint good bad := by
      rw [Finset.disjoint_left]
      intro B hBg hBb
      rw [hgood] at hBg
      have hg := (Finset.mem_filter.mp hBg).2
      have hb := (Finset.mem_filter.mp hBb).2
      omega
    have hunion : good ∪ bad = F := by
      ext B
      simp only [Finset.mem_union, hgood, good, bad, Finset.mem_filter]
      constructor
      · rintro (⟨hBF, _⟩ | ⟨hBF, _⟩) <;> exact hBF
      · intro hBF
        refine Or.imp (⟨hBF, ·⟩) (⟨hBF, ·⟩) (le_or_gt
          (q * (addableSet (interval n) (A \ B)).card) (2 * n))
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion, card_kSubsets] at hc
    simpa [F, C, add_comm] using hc.symm
  by_cases hbad0 : bad = ∅
  · have hgoodC : good.card = C := by simp [hbad0] at hpart; omega
    rw [hgoodC]
    exact Nat.div_le_self C (2 * d)
  · have hbadne : bad.Nonempty := Finset.nonempty_iff_ne_empty.mpr hbad0
    have hbadlt : 2 * n * bad.card <
        q * ∑ B ∈ bad, (addableSet (interval n) (A \ B)).card := by
      calc
        2 * n * bad.card = ∑ _B ∈ bad, 2 * n := by simp [mul_comm]
        _ < ∑ B ∈ bad,
            q * (addableSet (interval n) (A \ B)).card := by
          apply Finset.sum_lt_sum_of_nonempty hbadne
          intro B hB
          exact (Finset.mem_filter.mp hB).2
        _ = q * ∑ B ∈ bad,
            (addableSet (interval n) (A \ B)).card := by
          rw [Finset.mul_sum]
    have hbadF : bad ⊆ F := Finset.filter_subset _ _
    have hbadTotal : q * ∑ B ∈ bad,
          (addableSet (interval n) (A \ B)).card ≤
        q * ∑ B ∈ F,
          (addableSet (interval n) (A \ B)).card := by
      exact Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset hbadF)
    have hmain : 2 * n * bad.card < C * (2 * n - A.card) :=
      hbadlt.trans_le (hbadTotal.trans htotal)
    have hm2n : A.card ≤ 2 * n := by
      have := (Finset.card_le_card hA.subset).trans_eq (interval_card n)
      omega
    have hsplit1 : 2 * n * C = 2 * n * bad.card + 2 * n * good.card := by
      rw [← Nat.mul_add, add_comm bad.card good.card, hpart]
    have hsplit2 : C * (2 * n - A.card) + C * A.card = 2 * n * C := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hm2n]
      ring
    have hCg : C * A.card < 2 * n * good.card := by omega
    have hnd : 2 * n * good.card ≤ (2 * d) * A.card * good.card := by
      have h := Nat.mul_le_mul_right (2 * good.card) hdense
      nlinarith
    have hcancel : C < (2 * d) * good.card := by
      apply Nat.lt_of_mul_lt_mul_right (a := A.card)
      calc
        C * A.card < 2 * n * good.card := hCg
        _ ≤ (2 * d) * A.card * good.card := hnd
        _ = ((2 * d) * good.card) * A.card := by ring
    have hdiv : C / (2 * d) ≤ good.card :=
      Nat.div_le_of_le_mul (Nat.le_of_lt hcancel)
    simpa [good, C] using hdiv

end

/-! ### Upstream module `ErdosProblems/Erdos877/Binomial.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
section

variable {α : Type*}

/-- The family of subsets of `L` having cardinality at most `r`. -/
def subsetsUpTo [DecidableEq α] (L : Finset α) (r : ℕ) : Finset (Finset α) :=
  L.powerset.filter fun A => A.card ≤ r

@[simp]
theorem mem_subsetsUpTo [DecidableEq α] {L A : Finset α} {r : ℕ} :
    A ∈ subsetsUpTo L r ↔ A ⊆ L ∧ A.card ≤ r := by
  simp [subsetsUpTo]

/-- Exact cardinality of a lower layer of the Boolean lattice. -/
theorem card_subsetsUpTo_eq_sum_choose [DecidableEq α] (L : Finset α) (r : ℕ) :
    (subsetsUpTo L r).card = ∑ i ∈ Finset.range (r + 1), L.card.choose i := by
  classical
  rw [show subsetsUpTo L r =
      Finset.biUnion (Finset.range (r + 1)) (fun i ↦ L.powersetCard i) by
        ext A
        simp only [mem_subsetsUpTo, Finset.mem_biUnion, Finset.mem_range,
          Finset.mem_powersetCard]
        constructor
        · rintro ⟨hAL, hAr⟩
          exact ⟨A.card, Nat.lt_succ_of_le hAr, hAL, rfl⟩
        · rintro ⟨i, hi, hAL, hAi⟩
          exact ⟨hAL, hAi.symm ▸ Nat.le_of_lt_succ hi⟩,
    Finset.card_biUnion]
  · simp [Finset.card_powersetCard]
  · intro i hi j hj hij
    exact Finset.disjoint_left.mpr fun A hAi hAj ↦ hij <| by
      have hiA := (Finset.mem_powersetCard.mp hAi).2
      have hjA := (Finset.mem_powersetCard.mp hAj).2
      omega

/-- A weighted lower-layer estimate. Multiplying by `x^r` lets every set in
the lower layer be compared with its natural binomial weight. -/
theorem card_subsetsUpTo_mul_pow_le [DecidableEq α] (L : Finset α) (r : ℕ)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ((subsetsUpTo L r).card : ℝ) * x ^ r ≤ (1 + x) ^ L.card := by
  calc
    ((subsetsUpTo L r).card : ℝ) * x ^ r =
        ∑ A ∈ subsetsUpTo L r, x ^ r := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ A ∈ subsetsUpTo L r, x ^ A.card := by
      apply Finset.sum_le_sum
      intro A hA
      exact pow_le_pow_of_le_one hx0 hx1 (mem_subsetsUpTo.mp hA).2
    _ ≤ ∑ A ∈ L.powerset, x ^ A.card := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro A hA
        exact Finset.mem_powerset.mpr (mem_subsetsUpTo.mp hA).1
      · intro A hA hnot
        positivity
    _ = (1 + x) ^ L.card := by
      simpa [add_comm] using Finset.sum_pow_mul_eq_add_pow x 1 L

/-- The sum of the first `n/10` binomial coefficients, after multiplication
by `(1/8)^(n/10)`, is at most `(9/8)^n`. -/
theorem partialChooseSum_div_ten_mul_eighth_pow_le (n : ℕ) :
    ((∑ i ∈ Finset.range (n / 10 + 1), n.choose i : ℕ) : ℝ) *
        (1 / 8 : ℝ) ^ (n / 10) ≤ (9 / 8 : ℝ) ^ n := by
  let L : Finset (Fin n) := Finset.univ
  have h := card_subsetsUpTo_mul_pow_le L (n / 10)
    (x := (1 / 8 : ℝ)) (by norm_num) (by norm_num)
  have hbase : (1 : ℝ) + 1 / 8 = 9 / 8 := by norm_num
  rw [hbase] at h
  simpa [L, card_subsetsUpTo_eq_sum_choose] using h

/-- A concrete entropy-free estimate for the small binomial tail. The base
`7/5` is strictly smaller than `sqrt 2`. -/
theorem partialChooseSum_div_ten_le_seven_fifths_pow (n : ℕ) :
    ((∑ i ∈ Finset.range (n / 10 + 1), n.choose i : ℕ) : ℝ) ≤
        (7 / 5 : ℝ) ^ n := by
  let S : ℝ := ((∑ i ∈ Finset.range (n / 10 + 1), n.choose i : ℕ) : ℝ)
  have hweighted : S * (1 / 8 : ℝ) ^ (n / 10) ≤ (9 / 8 : ℝ) ^ n := by
    simpa [S] using partialChooseSum_div_ten_mul_eighth_pow_le n
  have hspos : 0 < (1 / 8 : ℝ) ^ (n / 10) := by positivity
  have hcancel : S ≤ (8 : ℝ) ^ (n / 10) * (9 / 8 : ℝ) ^ n := by
    calc
      S ≤ (9 / 8 : ℝ) ^ n / (1 / 8 : ℝ) ^ (n / 10) :=
        (le_div_iff₀ hspos).2 hweighted
      _ = (8 : ℝ) ^ (n / 10) * (9 / 8 : ℝ) ^ n := by
        have hinv : ((1 / 8 : ℝ) ^ (n / 10))⁻¹ = 8 ^ (n / 10) := by
          rw [← inv_pow]
          norm_num
        rw [div_eq_mul_inv, hinv, mul_comm]
  have hbase : (8 : ℝ) ≤ (56 / 45 : ℝ) ^ 10 := by norm_num
  have hpow : (8 : ℝ) ^ (n / 10) ≤ (56 / 45 : ℝ) ^ n := by
    calc
      (8 : ℝ) ^ (n / 10) ≤ ((56 / 45 : ℝ) ^ 10) ^ (n / 10) :=
        pow_le_pow_left₀ (by positivity) hbase _
      _ = (56 / 45 : ℝ) ^ (10 * (n / 10)) := by rw [pow_mul]
      _ ≤ (56 / 45 : ℝ) ^ n := by
        apply pow_le_pow_right₀ (by norm_num)
        simpa [mul_comm] using Nat.div_mul_le_self n 10
  calc
    S ≤ (8 : ℝ) ^ (n / 10) * (9 / 8 : ℝ) ^ n := hcancel
    _ ≤ (56 / 45 : ℝ) ^ n * (9 / 8 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = (7 / 5 : ℝ) ^ n := by rw [← mul_pow]; norm_num

/-- Boolean-lattice form of the concrete small-tail estimate. -/
theorem card_subsetsUpTo_div_ten_le_seven_fifths_pow [DecidableEq α]
    (L : Finset α) :
    ((subsetsUpTo L (L.card / 10)).card : ℝ) ≤ (7 / 5 : ℝ) ^ L.card := by
  rw [card_subsetsUpTo_eq_sum_choose]
  exact partialChooseSum_div_ten_le_seven_fifths_pow L.card

/-- The explicit base in the preceding estimate is below the benchmark base. -/
theorem seven_fifths_lt_sqrt_two : (7 / 5 : ℝ) < Real.sqrt 2 := by
  have hsqrt : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hsquare : (Real.sqrt 2) ^ 2 = (2 : ℝ) := by norm_num
  nlinarith

/-- A convenient fixed-denominator lower bound for a binomial slice.  This is
the direct consequence of Mathlib's factorial lower bound for `choose`; it is
within one unit of the sharper base `D` bound. -/
theorem pred_pow_div_le_choose (m D : ℕ) (hD : 1 ≤ D) :
    (D - 1) ^ (m / D) ≤ m.choose (m / D) := by
  let k := m / D
  have hkD : k * D ≤ m := by
    simpa [k] using Nat.div_mul_le_self m D
  have hDk : D * k ≤ m := by simpa [mul_comm] using hkD
  have hsum : (D - 1) * k + k ≤ m := by
    calc
      (D - 1) * k + k = ((D - 1) + 1) * k := by rw [add_mul, one_mul]
      _ = D * k := by rw [Nat.sub_add_cancel hD]
      _ ≤ m := hDk
  have hnum : (D - 1) * k ≤ m + 1 - k := by
    apply Nat.le_sub_of_add_le
    exact hsum.trans (Nat.le_succ m)
  have hpowNat : ((D - 1) * k) ^ k ≤ (m + 1 - k) ^ k :=
    Nat.pow_le_pow_left hnum k
  have hfac : k.factorial ≤ k ^ k := Nat.factorial_le_pow k
  have hmulfac : (D - 1) ^ k * k.factorial ≤ (m + 1 - k) ^ k := by
    calc
      (D - 1) ^ k * k.factorial ≤ (D - 1) ^ k * k ^ k :=
        Nat.mul_le_mul_left _ hfac
      _ = ((D - 1) * k) ^ k := by rw [mul_pow]
      _ ≤ (m + 1 - k) ^ k := hpowNat
  have hraw : (((m + 1 - k : ℕ) ^ k : ℚ) / k.factorial) ≤ m.choose k :=
    Nat.pow_le_choose k m
  have hleft : ((D - 1 : ℕ) ^ k : ℚ) ≤
      (((m + 1 - k : ℕ) ^ k : ℚ) / k.factorial) := by
    apply (le_div_iff₀ (by positivity : (0 : ℚ) < k.factorial)).2
    exact_mod_cast hmulfac
  have hq : ((D - 1 : ℕ) ^ k : ℚ) ≤ m.choose k := hleft.trans hraw
  exact_mod_cast hq

end

end

/-! ### Upstream module `ErdosProblems/Erdos877/DoubleCount.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

/-!
# Erdős 877: the finite double count

This file packages the purely finite part of the Łuczak--Schoen argument. A
good deletion of a large maximal sum-free set produces a sum-free core. For a
fixed core, the deleted part is a subset of the points addable to that core;
moreover, the deleted part determines the original maximal set. Thus the
number of pairs is bounded by the number of sum-free cores times a power of
two.

The abundance of good deletions is proved separately in `Deletion.lean`.
-/

open _root_.Finset

/-- Ambient points which can be adjoined individually to a sum-free core. -/
noncomputable def extensionCandidates (U S : Finset ℕ) : Finset ℕ :=
  U.filter (Addable S)

@[simp] theorem mem_extensionCandidates {U S : Finset ℕ} {x : ℕ} :
    x ∈ extensionCandidates U S ↔ x ∈ U ∧ Addable S x := by
  classical
  simp [extensionCandidates]

/-- Maximal sum-free sets in `[1,n]` whose size is at least `n / 10`. -/
noncomputable def largeMaximalSumFreeSets (n : ℕ) : Finset (Finset ℕ) :=
  (maximalSumFreeSets n).filter fun A ↦ n ≤ 10 * A.card

@[simp] theorem mem_largeMaximalSumFreeSets {n : ℕ} {A : Finset ℕ} :
    A ∈ largeMaximalSumFreeSets n ↔
      MaximalSumFreeIn (interval n) A ∧ n ≤ 10 * A.card := by
  classical
  simp [largeMaximalSumFreeSets]

/-- Deletions of the prescribed size whose core has at most
`2n / deletionDenominator` individually addable points. -/
noncomputable def countingGoodDeletions (n : ℕ) (A : Finset ℕ) : Finset (Finset ℕ) :=
  (A.powersetCard (A.card / (deletionDenom + 1))).filter fun B ↦
    (deletionDenom + 1) * (extensionCandidates (interval n) (A \ B)).card ≤ 2 * n

@[simp] theorem mem_countingGoodDeletions {n : ℕ} {A B : Finset ℕ} :
    B ∈ countingGoodDeletions n A ↔
      B ⊆ A ∧ B.card = A.card / (deletionDenom + 1) ∧
        (deletionDenom + 1) *
          (extensionCandidates (interval n) (A \ B)).card ≤ 2 * n := by
  classical
  simp [countingGoodDeletions, and_assoc]

theorem countingGoodDeletions_eq (n : ℕ) (A : Finset ℕ) :
    countingGoodDeletions n A =
      goodDeletionsWith (deletionDenom + 1) n A := by
  rfl

/-- The finite incidence set of a large maximal set and one of its good
deletions. -/
noncomputable def goodDeletionPairs (n : ℕ) :
    Finset (Finset ℕ × Finset ℕ) :=
  ((largeMaximalSumFreeSets n).product (interval n).powerset).filter fun p ↦
    p.2 ∈ countingGoodDeletions n p.1

@[simp] theorem mem_goodDeletionPairs {n : ℕ} {A B : Finset ℕ} :
    (A, B) ∈ goodDeletionPairs n ↔
      A ∈ largeMaximalSumFreeSets n ∧ B ∈ countingGoodDeletions n A := by
  classical
  constructor
  · intro h
    have hp := Finset.mem_filter.mp h
    exact ⟨(Finset.mem_product.mp hp.1).1, hp.2⟩
  · rintro ⟨hA, hB⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨hA, ?_⟩, hB⟩
    exact Finset.mem_powerset.mpr
      ((mem_countingGoodDeletions.mp hB).1.trans
        (mem_largeMaximalSumFreeSets.mp hA).1.subset)

/-- The core left by a deletion pair. -/
def deletionCore (p : Finset ℕ × Finset ℕ) : Finset ℕ :=
  p.1 \ p.2

theorem deletionCore_mem_sumFreeSets {n : ℕ} {p : Finset ℕ × Finset ℕ}
    (hp : p ∈ goodDeletionPairs n) :
    deletionCore p ∈ sumFreeSets n := by
  rcases p with ⟨A, B⟩
  rw [mem_goodDeletionPairs] at hp
  have hmax := (mem_largeMaximalSumFreeSets.mp hp.1).1
  exact mem_sumFreeSets.mpr
    ⟨(sdiff_subset.trans hmax.subset), hmax.sumFree.mono sdiff_subset⟩

/-- In a good pair, every deleted point is individually addable to the core. -/
theorem deletion_subset_extensionCandidates {n : ℕ} {A B : Finset ℕ}
    (hp : (A, B) ∈ goodDeletionPairs n) :
    B ⊆ extensionCandidates (interval n) (A \ B) := by
  intro b hb
  rw [mem_extensionCandidates]
  rw [mem_goodDeletionPairs] at hp
  have hmax := (mem_largeMaximalSumFreeSets.mp hp.1).1
  have hBA := (mem_countingGoodDeletions.mp hp.2).1
  refine ⟨hmax.subset (hBA hb), ?_⟩
  refine ⟨?_, hmax.sumFree.mono ?_⟩
  · simp [hb]
  · exact insert_subset (hBA hb) sdiff_subset

/-- Within one core fiber, the deleted set determines the original maximal
set: `A = (A \ B) ∪ B`. -/
theorem snd_injective_on_coreFiber (n : ℕ) (S : Finset ℕ) :
    Set.InjOn Prod.snd
      (↑({p ∈ goodDeletionPairs n | deletionCore p = S}) :
        Set (Finset ℕ × Finset ℕ)) := by
  intro p hp q hq hsnd
  rcases p with ⟨A, B⟩
  rcases q with ⟨C, D⟩
  simp only at hsnd
  subst D
  have hpPair : (A, B) ∈ goodDeletionPairs n := (Finset.mem_filter.mp hp).1
  have hqPair : (C, B) ∈ goodDeletionPairs n := (Finset.mem_filter.mp hq).1
  have hpCore : A \ B = S := (Finset.mem_filter.mp hp).2
  have hqCore : C \ B = S := (Finset.mem_filter.mp hq).2
  have hBA : B ⊆ A :=
    (mem_countingGoodDeletions.mp (mem_goodDeletionPairs.mp hpPair).2).1
  have hBC : B ⊆ C :=
    (mem_countingGoodDeletions.mp (mem_goodDeletionPairs.mp hqPair).2).1
  apply Prod.ext
  · rw [← Finset.sdiff_union_of_subset hBA, ← Finset.sdiff_union_of_subset hBC,
      hpCore, hqCore]
  · rfl

/-- Exact lower count: if every large maximal set has at least `L` good
deletions, then there are at least `L` times as many good pairs. -/
theorem mul_card_large_le_card_goodDeletionPairs {n L : ℕ}
    (hgood : ∀ A ∈ largeMaximalSumFreeSets n,
      L ≤ (countingGoodDeletions n A).card) :
    L * (largeMaximalSumFreeSets n).card ≤ (goodDeletionPairs n).card := by
  classical
  have hmaps : Set.MapsTo Prod.fst
      (↑(goodDeletionPairs n) : Set (Finset ℕ × Finset ℕ))
      (↑(largeMaximalSumFreeSets n) : Set (Finset ℕ)) := by
    intro p hp
    rcases p with ⟨A, B⟩
    exact (mem_goodDeletionPairs.mp hp).1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  calc
    L * (largeMaximalSumFreeSets n).card =
        ∑ A ∈ largeMaximalSumFreeSets n, L := by
          simp [mul_comm]
    _ ≤ ∑ A ∈ largeMaximalSumFreeSets n,
        #({p ∈ goodDeletionPairs n | p.1 = A}) := by
      apply Finset.sum_le_sum
      intro A hA
      refine (hgood A hA).trans_eq ?_
      apply Finset.card_bij (fun B _ ↦ (A, B))
      · intro B hB
        simp only [Finset.mem_filter, and_true]
        exact mem_goodDeletionPairs.mpr ⟨hA, hB⟩
      · intro B₁ hB₁ B₂ hB₂ heq
        exact Prod.mk.inj heq |>.2
      · intro p hp
        rcases p with ⟨C, B⟩
        have hC : C = A := (Finset.mem_filter.mp hp).2
        subst C
        exact ⟨B, (mem_goodDeletionPairs.mp (Finset.mem_filter.mp hp).1).2, rfl⟩

/-- Exact upper count: if every good core has at most `r` addable points,
then the good-pair incidence set has size at most `f(n) 2^r`. -/
theorem card_goodDeletionPairs_le_sumFreeCount_mul_pow {n r : ℕ}
    (hext : ∀ p ∈ goodDeletionPairs n,
      (extensionCandidates (interval n) (deletionCore p)).card ≤ r) :
    (goodDeletionPairs n).card ≤ sumFreeCount n * 2 ^ r := by
  classical
  have hmaps : Set.MapsTo deletionCore
      (↑(goodDeletionPairs n) : Set (Finset ℕ × Finset ℕ))
      (↑(sumFreeSets n) : Set (Finset ℕ)) := by
    intro p hp
    exact deletionCore_mem_sumFreeSets hp
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  calc
    ∑ S ∈ sumFreeSets n, #({p ∈ goodDeletionPairs n | deletionCore p = S})
        ≤ ∑ S ∈ sumFreeSets n, 2 ^ r := by
      apply Finset.sum_le_sum
      intro S hS
      let fiber := {p ∈ goodDeletionPairs n | deletionCore p = S}
      let target := (extensionCandidates (interval n) S).powerset
      by_cases hf : fiber.Nonempty
      · have hcard : fiber.card ≤ target.card := by
          apply Finset.card_le_card_of_injOn Prod.snd
          · intro p hp
            have hpPair : p ∈ goodDeletionPairs n := (Finset.mem_filter.mp hp).1
            have hpCore : deletionCore p = S := (Finset.mem_filter.mp hp).2
            apply Finset.mem_powerset.mpr
            rw [← hpCore]
            simpa only [deletionCore] using
              deletion_subset_extensionCandidates
                (A := p.1) (B := p.2) (by simpa using hpPair)
          · simpa only [fiber] using snd_injective_on_coreFiber n S
        obtain ⟨p, hp⟩ := hf
        have hpPair : p ∈ goodDeletionPairs n := (Finset.mem_filter.mp hp).1
        have hpCore : deletionCore p = S := (Finset.mem_filter.mp hp).2
        calc
          #({p ∈ goodDeletionPairs n | deletionCore p = S}) = fiber.card := rfl
          _ ≤ target.card := hcard
          _ = 2 ^ (extensionCandidates (interval n) S).card :=
            Finset.card_powerset _
          _ ≤ 2 ^ r := pow_le_pow_right' (by norm_num : (1 : ℕ) ≤ 2) (by
            simpa only [← hpCore] using hext p hpPair)
      · have hempty : fiber = ∅ := Finset.not_nonempty_iff_eq_empty.mp hf
        simp [fiber, hempty]
    _ = sumFreeCount n * 2 ^ r := by
      simp [sumFreeCount]

/-- The combined finite double-counting inequality. -/
theorem double_count_large_maximal {n L r : ℕ}
    (hgood : ∀ A ∈ largeMaximalSumFreeSets n,
      L ≤ (countingGoodDeletions n A).card)
    (hext : ∀ p ∈ goodDeletionPairs n,
      (extensionCandidates (interval n) (deletionCore p)).card ≤ r) :
    L * (largeMaximalSumFreeSets n).card ≤ sumFreeCount n * 2 ^ r :=
  (mul_card_large_le_card_goodDeletionPairs hgood).trans
    (card_goodDeletionPairs_le_sumFreeCount_mul_pow hext)

/-- The concrete finite inequality obtained from the good-deletion lemma.
The left factor grows like
`(2^21)^(n / (10 * (2^21 + 1)))`, while a fixed core has at most
`2^(2n / (2^21 + 1))` possible deleted parts. -/
theorem concrete_large_double_count (n : ℕ)
    (hn : 10 * (deletionDenom + 1) ≤ n) :
    (deletionDenom ^ (n / (10 * (deletionDenom + 1))) / 20) *
        (largeMaximalSumFreeSets n).card ≤
      sumFreeCount n * 2 ^ ((2 * n) / (deletionDenom + 1)) := by
  apply double_count_large_maximal
  · intro A hA
    have hdata := mem_largeMaximalSumFreeSets.mp hA
    have hqA : deletionDenom + 1 ≤ A.card := by
      have hten : 10 * (deletionDenom + 1) ≤ 10 * A.card := hn.trans hdata.2
      omega
    have hfrac : n / (10 * (deletionDenom + 1)) ≤
        A.card / (deletionDenom + 1) := by
      calc
        n / (10 * (deletionDenom + 1)) ≤
            (10 * A.card) / (10 * (deletionDenom + 1)) :=
          Nat.div_le_div_right hdata.2
        _ = A.card / (deletionDenom + 1) := by
          simpa [mul_comm] using
            (Nat.mul_div_mul_left A.card (deletionDenom + 1)
              (by norm_num : 0 < 10))
    have hbase : 1 ≤ deletionDenom := by
      norm_num [deletionDenom]
    have hpow :
        deletionDenom ^ (n / (10 * (deletionDenom + 1))) ≤
          deletionDenom ^ (A.card / (deletionDenom + 1)) :=
      pow_le_pow_right' hbase hfrac
    have hchoose :
        deletionDenom ^ (A.card / (deletionDenom + 1)) ≤
          A.card.choose (A.card / (deletionDenom + 1)) := by
      simpa using pred_pow_div_le_choose A.card (deletionDenom + 1)
        (by omega : 1 ≤ deletionDenom + 1)
    calc
      deletionDenom ^ (n / (10 * (deletionDenom + 1))) / 20 ≤
          A.card.choose (A.card / (deletionDenom + 1)) / 20 :=
        Nat.div_le_div_right (hpow.trans hchoose)
      _ ≤ (goodDeletionsWith (deletionDenom + 1) n A).card := by
        simpa [deletionSizeWith] using
          goodDeletionsWith_card_lower (q := deletionDenom + 1) (d := 10)
            hdata.1 (by omega : 0 < deletionDenom + 1) hdata.2 hqA
      _ = (countingGoodDeletions n A).card := by
        rw [countingGoodDeletions_eq n A]
  · intro p hp
    rcases p with ⟨A, B⟩
    have hgood := (mem_countingGoodDeletions.mp
      (mem_goodDeletionPairs.mp hp).2).2.2
    apply (Nat.le_div_iff_mul_le (by omega : 0 < deletionDenom + 1)).2
    simpa [deletionCore, mul_comm] using hgood

/-- Power-of-two form of `concrete_large_double_count`.  Dividing by `20`
costs at most five binary digits. -/
theorem concrete_large_double_count_pow (n : ℕ)
    (hn : 10 * (deletionDenom + 1) ≤ n) :
    2 ^ (21 * (n / (10 * (deletionDenom + 1))) - 5) *
        (largeMaximalSumFreeSets n).card ≤
      sumFreeCount n * 2 ^ ((2 * n) / (deletionDenom + 1)) := by
  let e := n / (10 * (deletionDenom + 1))
  have he : 1 ≤ e := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 10 * (deletionDenom + 1))]
    simpa [e] using hn
  have hfive : 5 ≤ 21 * e := by omega
  have hfactor : 2 ^ (21 * e - 5) ≤ deletionDenom ^ e / 20 := by
    apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 20)).2
    calc
      2 ^ (21 * e - 5) * 20 ≤ 2 ^ (21 * e - 5) * 32 := by
        exact Nat.mul_le_mul_left _ (by norm_num : 20 ≤ 32)
      _ = 2 ^ (21 * e) := by
        rw [show 32 = 2 ^ 5 by norm_num, ← pow_add]
        congr 1
        omega
      _ = deletionDenom ^ e := by
        simp [deletionDenom, pow_mul]
  calc
    2 ^ (21 * (n / (10 * (deletionDenom + 1))) - 5) *
        (largeMaximalSumFreeSets n).card =
        2 ^ (21 * e - 5) * (largeMaximalSumFreeSets n).card := by rfl
    _ ≤ (deletionDenom ^ e / 20) *
        (largeMaximalSumFreeSets n).card :=
      Nat.mul_le_mul_right _ hfactor
    _ ≤ sumFreeCount n * 2 ^ ((2 * n) / (deletionDenom + 1)) := by
      simpa [e] using concrete_large_double_count n hn

/-- A ready-to-use upper bound after inserting any power-of-two estimate for
the number of all sum-free cores and cancelling the deletion gain. -/
theorem large_card_le_pow_of_sumFreeCount_le (n s : ℕ)
    (hn : 10 * (deletionDenom + 1) ≤ n)
    (hsf : sumFreeCount n ≤ 2 ^ s)
    (hbudget :
      21 * (n / (10 * (deletionDenom + 1))) - 5 ≤
        s + (2 * n) / (deletionDenom + 1)) :
    (largeMaximalSumFreeSets n).card ≤
      2 ^ (s + (2 * n) / (deletionDenom + 1) -
        (21 * (n / (10 * (deletionDenom + 1))) - 5)) := by
  let a := 21 * (n / (10 * (deletionDenom + 1))) - 5
  let b := s + (2 * n) / (deletionDenom + 1)
  have hdc : 2 ^ a * (largeMaximalSumFreeSets n).card ≤ 2 ^ b := by
    calc
      2 ^ a * (largeMaximalSumFreeSets n).card ≤
          sumFreeCount n * 2 ^ ((2 * n) / (deletionDenom + 1)) := by
        simpa [a] using concrete_large_double_count_pow n hn
      _ ≤ 2 ^ s * 2 ^ ((2 * n) / (deletionDenom + 1)) :=
        Nat.mul_le_mul_right _ hsf
      _ = 2 ^ b := by simp [b, pow_add]
  have hb : a ≤ b := by simpa [a, b] using hbudget
  have hfactored :
      2 ^ a * (largeMaximalSumFreeSets n).card ≤ 2 ^ a * 2 ^ (b - a) := by
    simpa [← pow_add, Nat.add_sub_of_le hb] using hdc
  exact Nat.le_of_mul_le_mul_left hfactored (by positivity)

end

/-! ### Upstream module `ErdosProblems/Erdos877/Asymptotic.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Analytic estimates for Erdős Problem 877

This file isolates the elementary asymptotic step used after the combinatorial
counting argument.  Any eventual exponential bound with base strictly smaller
than `√2` is little-o of `2 ^ (n / 2)`.
-/

open _root_.Filter
/-- The benchmark appearing in Erdős Problem 877, written using real powers. -/
noncomputable def benchmark (n : ℕ) : ℝ := Real.rpow 2 ((n : ℝ) / 2)

/-- The real-power benchmark `2 ^ (n / 2)` is exactly `(√2) ^ n`. -/
@[simp] theorem benchmark_eq_sqrt_pow (n : ℕ) :
    benchmark n = (Real.sqrt 2) ^ n := by
  simpa only [benchmark, Real.rpow_eq_pow, Real.rpow_natCast] using
    (Real.rpow_div_two_eq_sqrt (x := (2 : ℝ)) (n : ℝ) (by norm_num))

/-- An eventual exponential upper bound with base below `√2` is little-o of
the Erdős 877 benchmark. -/
theorem isLittleO_benchmark_of_eventually_norm_le_pow
    {f : ℕ → ℝ} {a : ℝ} (ha0 : 0 ≤ a) (ha : a < Real.sqrt 2)
    (hf : ∀ᶠ n in atTop, ‖f n‖ ≤ a ^ n) :
    f =o[atTop] benchmark := by
  have hfO : f =O[atTop] (fun n : ℕ ↦ a ^ n) := by
    apply Asymptotics.IsBigO.of_bound'
    filter_upwards [hf] with n hn
    simpa only [norm_pow, Real.norm_eq_abs, abs_of_nonneg ha0] using hn
  exact hfO.trans_isLittleO
    ((isLittleO_pow_pow_of_lt_left ha0 ha).congr' EventuallyEq.rfl
      (Eventually.of_forall fun n ↦ (benchmark_eq_sqrt_pow n).symm))

end

/-! ### Upstream module `ErdosProblems/Erdos877/Resolution.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

/-!
# Erdős 877: the final counting argument

This file combines the enumeration of all sum-free cores with the
Łuczak--Schoen deletion double count.  Small maximal sum-free sets are counted
directly by a lower Boolean-lattice layer.  Large maximal sum-free sets gain
more binary digits from their many good deletions than are lost when the
deleted elements are reconstructed.
-/

open _root_.Filter _root_.Finset
/-- Maximal sum-free subsets of `[1,n]` having cardinality less than `n / 10`
in the division-free form convenient for partitioning the finite family. -/
noncomputable def smallMaximalSumFreeSets (n : ℕ) : Finset (Finset ℕ) :=
  (maximalSumFreeSets n).filter fun A ↦ 10 * A.card < n

@[simp] theorem mem_smallMaximalSumFreeSets {n : ℕ} {A : Finset ℕ} :
    A ∈ smallMaximalSumFreeSets n ↔
      MaximalSumFreeIn (interval n) A ∧ 10 * A.card < n := by
  classical
  simp [smallMaximalSumFreeSets]

/-- The small and large subfamilies partition all maximal sum-free sets. -/
theorem small_union_large (n : ℕ) :
    smallMaximalSumFreeSets n ∪ largeMaximalSumFreeSets n =
      maximalSumFreeSets n := by
  classical
  ext A
  simp only [Finset.mem_union, mem_smallMaximalSumFreeSets,
    mem_largeMaximalSumFreeSets, mem_maximalSumFreeSets]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h
    rcases lt_or_ge (10 * A.card) n with hs | hl
    · exact Or.inl ⟨h, hs⟩
    · exact Or.inr ⟨h, hl⟩

theorem disjoint_small_large (n : ℕ) :
    Disjoint (smallMaximalSumFreeSets n) (largeMaximalSumFreeSets n) := by
  classical
  rw [Finset.disjoint_left]
  intro A hsmall hlarge
  have hs := (mem_smallMaximalSumFreeSets.mp hsmall).2
  have hl := (mem_largeMaximalSumFreeSets.mp hlarge).2
  omega

/-- Exact decomposition of the maximal sum-free count. -/
theorem maximalSumFreeCount_eq_small_add_large (n : ℕ) :
    maximalSumFreeCount n =
      (smallMaximalSumFreeSets n).card + (largeMaximalSumFreeSets n).card := by
  rw [← Finset.card_union_of_disjoint (disjoint_small_large n),
    small_union_large]
  rfl

theorem smallMaximalSumFreeSets_subset_subsetsUpTo (n : ℕ) :
    smallMaximalSumFreeSets n ⊆ subsetsUpTo (interval n) (n / 10) := by
  intro A hA
  have h := mem_smallMaximalSumFreeSets.mp hA
  rw [mem_subsetsUpTo]
  refine ⟨h.1.subset, ?_⟩
  omega

/-- The small maximal sets contribute at most `(7/5)^n`. -/
theorem smallMaximalSumFreeSets_card_le_seven_fifths_pow (n : ℕ) :
    ((smallMaximalSumFreeSets n).card : ℝ) ≤ (7 / 5 : ℝ) ^ n := by
  calc
    ((smallMaximalSumFreeSets n).card : ℝ) ≤
        ((subsetsUpTo (interval n) (n / 10)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card
        (smallMaximalSumFreeSets_subset_subsetsUpTo n)
    _ = ((subsetsUpTo (interval n) ((interval n).card / 10)).card : ℝ) := by
      rw [interval_card]
    _ ≤ (7 / 5 : ℝ) ^ (interval n).card :=
      card_subsetsUpTo_div_ten_le_seven_fifths_pow (interval n)
    _ = (7 / 5 : ℝ) ^ n := by rw [interval_card]

/-- The direct lower-layer estimate already makes the small-set contribution
little-o of the Erdős benchmark. -/
theorem smallMaximalSumFreeSets_isLittleO :
    (fun n : ℕ ↦ ((smallMaximalSumFreeSets n).card : ℝ)) =o[atTop] benchmark := by
  apply isLittleO_benchmark_of_eventually_norm_le_pow
    (a := (7 / 5 : ℝ)) (by norm_num) seven_fifths_lt_sqrt_two
  exact Eventually.of_forall fun n ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact smallMaximalSumFreeSets_card_le_seven_fifths_pow n

/-- The numerical saving left by the deletion double count after paying the
explicit `2^(n/2+n/2^30)` core-enumeration cost. -/
theorem deletion_exponent_le (n : ℕ)
    (hn : 2 ^ 33 ≤ n) :
    n / 2 + n / 2 ^ 30 + (2 * n) / (deletionDenom + 1) -
        (21 * (n / (10 * (deletionDenom + 1))) - 5) ≤
      n / 2 - n / 2 ^ 26 := by
  norm_num [deletionDenom] at hn ⊢
  omega

/-- The exponent subtracted in the finite cancellation is indeed available. -/
theorem deletion_exponent_budget (n : ℕ)
    (hn : 2 ^ 33 ≤ n) :
    21 * (n / (10 * (deletionDenom + 1))) - 5 ≤
      n / 2 + n / 2 ^ 30 + (2 * n) / (deletionDenom + 1) := by
  norm_num [deletionDenom] at hn ⊢
  omega

/-- Once the all-sum-free enumeration estimate is available, the large
maximal family has a fixed exponential saving over `2^(n/2)`. -/
theorem largeMaximalSumFreeSets_card_le_pow (n : ℕ)
    (hn : 2 ^ 33 ≤ n)
    (hsf : sumFreeCount n ≤ 2 ^ (n / 2 + n / 2 ^ 30)) :
    (largeMaximalSumFreeSets n).card ≤ 2 ^ (n / 2 - n / 2 ^ 26) := by
  have hnDelete : 10 * (deletionDenom + 1) ≤ n := by
    norm_num [deletionDenom] at hn ⊢
    omega
  exact (large_card_le_pow_of_sumFreeCount_le n
    (n / 2 + n / 2 ^ 30) hnDelete hsf (deletion_exponent_budget n hn)).trans
      (pow_le_pow_right' (by norm_num : (1 : ℕ) ≤ 2)
        (deletion_exponent_le n hn))

/-- A fixed real base which is still below `sqrt 2`, but comfortably absorbs
the rounding in the integer exponent used for the large family. -/
noncomputable def largeBase : ℝ :=
  Real.rpow 2 ((1 / 2 : ℝ) - 1 / 2 ^ 27)

theorem largeBase_nonneg : 0 ≤ largeBase := by
  exact Real.rpow_nonneg (by norm_num) _

theorem largeBase_lt_sqrt_two : largeBase < Real.sqrt 2 := by
  rw [largeBase, Real.sqrt_eq_rpow]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)

/-- The natural-number power obtained from the double count is bounded by a
power of the fixed real base. -/
theorem cast_pow_deletion_exponent_le_largeBase_pow (n : ℕ)
    (hn : 2 ^ 33 ≤ n) :
    (((2 : ℕ) ^ (n / 2 - n / 2 ^ 26) : ℕ) : ℝ) ≤ largeBase ^ n := by
  have hcross :
      2 ^ 27 * (n / 2 - n / 2 ^ 26) ≤ (2 ^ 26 - 1) * n := by
    norm_num at hn ⊢
    omega
  have hcrossReal :
      (2 ^ 27 : ℝ) * ((n / 2 - n / 2 ^ 26 : ℕ) : ℝ) ≤
        (2 ^ 26 - 1 : ℝ) * (n : ℝ) := by
    norm_num at hcross ⊢
    exact_mod_cast hcross
  have hexponent :
      ((n / 2 - n / 2 ^ 26 : ℕ) : ℝ) ≤
        ((1 / 2 : ℝ) - 1 / 2 ^ 27) * (n : ℝ) := by
    norm_num at hcrossReal ⊢
    nlinarith
  calc
    (((2 : ℕ) ^ (n / 2 - n / 2 ^ 26) : ℕ) : ℝ) =
        (2 : ℝ) ^ (n / 2 - n / 2 ^ 26) := by norm_cast
    _ = Real.rpow 2 ((n / 2 - n / 2 ^ 26 : ℕ) : ℝ) := by
      exact (Real.rpow_natCast 2 (n / 2 - n / 2 ^ 26)).symm
    _ ≤ Real.rpow 2 (((1 / 2 : ℝ) - 1 / 2 ^ 27) * (n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexponent
    _ = largeBase ^ n := by
      rw [largeBase]
      exact (Real.rpow_mul (x := (2 : ℝ)) (by norm_num)
        ((1 / 2 : ℝ) - 1 / 2 ^ 27) (n : ℝ)).trans
          (Real.rpow_natCast _ n)

/-- Eventual real-power bound for the large maximal family. -/
theorem eventually_norm_largeMaximalSumFreeSets_card_le_pow :
    ∀ᶠ n : ℕ in atTop,
      ‖((largeMaximalSumFreeSets n).card : ℝ)‖ ≤ largeBase ^ n := by
  filter_upwards [Enumeration.eventually_sumFreeCount_le_pow,
    eventually_ge_atTop (2 ^ 33)] with n hsf hn
  have hlarge := largeMaximalSumFreeSets_card_le_pow n hn hsf
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    ((largeMaximalSumFreeSets n).card : ℝ) ≤
        (((2 : ℕ) ^ (n / 2 - n / 2 ^ 26) : ℕ) : ℝ) := by
      exact_mod_cast hlarge
    _ ≤ largeBase ^ n := cast_pow_deletion_exponent_le_largeBase_pow n hn

/-- The large-set contribution is little-o of `2^(n/2)`. -/
theorem largeMaximalSumFreeSets_isLittleO :
    (fun n : ℕ ↦ ((largeMaximalSumFreeSets n).card : ℝ)) =o[atTop] benchmark :=
  isLittleO_benchmark_of_eventually_norm_le_pow largeBase_nonneg
    largeBase_lt_sqrt_two eventually_norm_largeMaximalSumFreeSets_card_le_pow

/-- The resolved asymptotic estimate for the number of maximal sum-free
subsets of `[1,n]`. -/
theorem maximalSumFreeCount_isLittleO :
    (fun n : ℕ ↦ (maximalSumFreeCount n : ℝ)) =o[atTop] benchmark := by
  have h := smallMaximalSumFreeSets_isLittleO.add
    largeMaximalSumFreeSets_isLittleO
  apply h.congr'
  · exact Eventually.of_forall fun n ↦ by
      change ((smallMaximalSumFreeSets n).card : ℝ) +
          ((largeMaximalSumFreeSets n).card : ℝ) =
        (maximalSumFreeCount n : ℝ)
      exact_mod_cast (maximalSumFreeCount_eq_small_add_large n).symm
  · exact EventuallyEq.rfl

end

/-! ### Upstream module `ErdosProblems/Erdos877.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/- Original license: Apache 2.0. Note: This file has been modified. -/
/-
This is a Lean formalization of a solution to Erdős Problem 877.
https://www.erdosproblems.com/forum/thread/877

Informal authors:
- József Balogh
- Hong Liu
- Maryam Sharifzadeh
- Andrew Treglown

Formal authors:
- Codex
- GPT-5.6 Sol

URLs:
- https://github.com/plby/lean-proofs/blob/main/ErdosProblems/Erdos877.md
-/
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

/-!
# Erdős Problem 877

For `n : ℕ`, let `f_m(n)` be the number of maximal sum-free subsets of
`{1, ..., n}`.  Here a finite set `A` is sum-free when there are no
`a, b, c ∈ A` satisfying `a = b + c`; the summands are allowed to coincide.
Maximality is relative to `{1, ..., n}` and is with respect to inclusion.

The definitions are `Erdos877.SumFree`, `Erdos877.MaximalSumFreeIn`, and
`Erdos877.maximalSumFreeCount`.  The theorem `erdos_877` formalizes the
affirmative answer to the question in the problem:

`f_m(n) = o(2^(n/2))`.

The stronger theorem `erdos_877_exponential_bound` records the fixed
exponential saving proved along the way.  Its exponent
`Erdos877.resolutionExponent` is explicitly defined and is strictly less
than `1 / 2`.
-/

open _root_.Filter
/-- Erdős Problem 877: the number of maximal sum-free subsets of
`{1, ..., n}` is little-o of `2^(n/2)`. -/
theorem erdos_877 :
    (fun n : ℕ ↦ (maximalSumFreeCount n : ℝ)) =o[atTop]
      (fun n : ℕ ↦ Real.rpow 2 ((n : ℝ) / 2)) := by
  change (fun n : ℕ ↦ (maximalSumFreeCount n : ℝ)) =o[atTop] benchmark
  exact maximalSumFreeCount_isLittleO

end

#print axioms erdos_877
-- 'Erdos877.erdos_877' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos877
