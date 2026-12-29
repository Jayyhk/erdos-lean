import Mathlib
set_option linter.flexible false
set_option linter.style.longLine false
set_option linter.style.setOption false

namespace Erdos900

/-
# Erdős Problem 900

There is a function $f:(1/2,\infty)\to \mathbb{R}$ such that $f(c)\to 0$ as $c\to 1/2$ and $f(c)\to
1$ as $c\to \infty$ and every random graph with $n$ vertices and $cn$ edges has (with high
probability) a path of length at least $f(c)n$.

This was proved by Ajtai, Komlós and Szemerédi: `erdos_900` gives such an $f$, with $0 < f(c) < 1$
for all $c > 1/2$.

Formalised in `plby/lean-proofs` (`src/latest/ErdosProblems/Erdos900.lean`), with Codex and GPT-5.6
Sol as formal authors; the 37 modules forming its import closure are flattened here in dependency
order, with the upstream trust-base print lines and trailing `alias` removed. No mathematical
content is changed.

Declarations that `erdos_900` does not depend on have been removed.
-/
universe u v w

/-! ### Upstream module `ErdosProblems/Erdos88/Fourier.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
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

/-!
# Erdős Problem 88: finite Fourier tools

This file supplies the characteristic-function bookkeeping for the finite
probability spaces used in the Kwan--Sah--Sauermann--Sawhney argument.  A
finite expectation is normalized counting measure.  In particular, the
lemmas below do not rely on a choice of an ambient measure space.
-/

namespace Erdos88
namespace Fourier

/-- Expectation with respect to the uniform probability measure on a
nonempty finite type. -/
noncomputable def finExpectation (Ω : Type u) [Fintype Ω] [Nonempty Ω]
    {E : Type v} [DivisionRing E] (f : Ω → E) : E :=
  (∑ ω, f ω) / (Fintype.card Ω : E)

/-- A Rademacher sign encoded by a Boolean. -/
def rademacherSign (b : Bool) : ℝ := if b then 1 else -1

lemma sum_bool_exp_rademacher (a : ℝ) :
    (∑ b : Bool, Complex.exp ((a * rademacherSign b : ℝ) * Complex.I)) =
      2 * Real.cos a := by
  simp [rademacherSign, Complex.exp_ofReal_mul_I]
  ring

/-- Exact characteristic-function factorization for a linear form of
independent Rademacher signs. -/
lemma sum_exp_rademacher_linear {I : Type u} [Fintype I] [DecidableEq I]
    (a : I → ℝ) :
    (∑ ξ : I → Bool,
        Complex.exp ((((∑ i, a i * rademacherSign (ξ i) : ℝ)) : ℂ) * Complex.I)) =
      (2 : ℂ) ^ Fintype.card I * ∏ i, (Real.cos (a i) : ℂ) := by
  calc
    (∑ ξ : I → Bool,
        Complex.exp ((((∑ i, a i * rademacherSign (ξ i) : ℝ)) : ℂ) * Complex.I)) =
        ∑ ξ : I → Bool, ∏ i,
          Complex.exp ((a i * rademacherSign (ξ i) : ℝ) * Complex.I) := by
            apply Finset.sum_congr rfl
            intro ξ _
            rw [← Complex.exp_sum Finset.univ]
            congr 1
            have hcast :
                (((∑ i, a i * rademacherSign (ξ i) : ℝ)) : ℂ) =
                  ∑ i, ((a i * rademacherSign (ξ i) : ℝ) : ℂ) := by
              push_cast
              rfl
            rw [hcast]
            simpa using
              (Finset.sum_mul (Finset.univ : Finset I)
                (fun i ↦ ((a i * rademacherSign (ξ i) : ℝ) : ℂ)) Complex.I)
    _ = ∏ i, ∑ b : Bool,
          Complex.exp ((a i * rademacherSign b : ℝ) * Complex.I) := by
            rw [Fintype.prod_sum]
    _ = ∏ i, (2 : ℂ) * Real.cos (a i) := by
            apply Finset.prod_congr rfl
            intro i _
            exact_mod_cast sum_bool_exp_rademacher (a i)
    _ = (2 : ℂ) ^ Fintype.card I * ∏ i, (Real.cos (a i) : ℂ) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

/-- Hamming weight of a Boolean vector. -/
def boolWeight {I : Type u} [Fintype I] [DecidableEq I] (x : I → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ x i).card

/-- The Boolean slice of vectors of a prescribed Hamming weight. -/
def BoolSlice (I : Type u) [Fintype I] [DecidableEq I] (s : ℕ) :=
  {x : I → Bool // boolWeight x = s}

noncomputable instance {I : Type u} [Fintype I] [DecidableEq I] (s : ℕ) :
    Fintype (BoolSlice I s) := by
  letI : Fintype (I → Bool) := Pi.instFintype
  exact Fintype.ofInjective Subtype.val Subtype.val_injective

/-- Boolean functions are equivalent to their true-coordinate finsets. -/
def boolFunEquivFinset (I : Type u) [Fintype I] [DecidableEq I] :
    (I → Bool) ≃ Finset I where
  toFun x := Finset.univ.filter fun i ↦ x i
  invFun S := fun i ↦ decide (i ∈ S)
  left_inv x := by
    funext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases x i <;> simp
  right_inv S := by
    ext i
    simp

/-- A Boolean slice is equivalent to the finsets of the same cardinality. -/
def boolSliceEquivFinsetLen
    (I : Type u) [Fintype I] [DecidableEq I] (s : ℕ) :
    BoolSlice I s ≃ {S : Finset I // S.card = s} :=
  (boolFunEquivFinset I).subtypeEquiv fun _ ↦ Iff.rfl

/-! A canonical assignment model for the slice recurrence. -/

end Fourier
end Erdos88

end

/-! ### Upstream module `ErdosProblems/Erdos900/AdaptiveTree.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Adaptive exposure trees

A full binary query tree chooses one of the remaining coordinates, reads its
Boolean value, and then continues in the branch selected by that value.  The
chronological answer word is a bijective, Hamming-weight-preserving change of
coordinates on the Boolean cube.  This is the finite symmetry behind adaptive
exposure of a uniform fixed-cardinality random set.
-/

noncomputable section

/-- A query plan for `n` still-unread Boolean coordinates.  At a node the
coordinate `pivot` is read and removed; the remaining plan may depend on the
answer. -/
inductive AdaptiveTree : ℕ → Type
  | nil : AdaptiveTree 0
  | node {n : ℕ} (pivot : Fin (n + 1))
      (next : Bool → AdaptiveTree n) : AdaptiveTree (n + 1)

namespace AdaptiveTree

/-- Apply a branch-dependent equivalence to the second member of a pair. -/
def branchEquiv {α β : Type*} (e : Bool → α ≃ β) :
    Bool × α ≃ Bool × β where
  toFun z := ⟨z.1, e z.1 z.2⟩
  invFun z := ⟨z.1, (e z.1).symm z.2⟩
  left_inv z := by cases z; simp
  right_inv z := by cases z; simp

/-- The answer word produced by an adaptive tree, as an equivalence of
Boolean cubes.  The first output coordinate is the answer at the root. -/
def answerEquiv : {n : ℕ} → AdaptiveTree n →
    (Fin n → Bool) ≃ (Fin n → Bool)
  | 0, nil => Equiv.refl _
  | _ + 1, node pivot next =>
      (Fin.insertNthEquiv (fun _ : Fin (_ + 1) ↦ Bool) pivot).symm |>.trans
        (branchEquiv fun b ↦ answerEquiv (next b)) |>.trans
        (Fin.consEquiv (fun _ : Fin (_ + 1) ↦ Bool))

@[simp] theorem answerEquiv_nil :
    answerEquiv AdaptiveTree.nil = Equiv.refl (Fin 0 → Bool) := rfl

@[simp] theorem answerEquiv_node_zero {n : ℕ} (pivot : Fin (n + 1))
    (next : Bool → AdaptiveTree n) (x : Fin (n + 1) → Bool) :
    answerEquiv (.node pivot next) x 0 = x pivot := by
  simp [answerEquiv, branchEquiv]

@[simp] theorem answerEquiv_node_tail {n : ℕ} (pivot : Fin (n + 1))
    (next : Bool → AdaptiveTree n) (x : Fin (n + 1) → Bool) (i : Fin n) :
    answerEquiv (.node pivot next) x i.succ =
      answerEquiv (next (x pivot)) (Fin.removeNth pivot x) i := by
  simp [answerEquiv, branchEquiv]

/-- A sum over `Fin (n+1)` splits at an arbitrary coordinate. -/
theorem sum_indicator_removeNth {n : ℕ} (pivot : Fin (n + 1))
    (x : Fin (n + 1) → Bool) :
    (∑ i, if x i then 1 else 0) =
      (if x pivot then 1 else 0) +
        ∑ i, if Fin.removeNth pivot x i then 1 else 0 := by
  rw [Fin.sum_univ_succAbove]
  rfl

/-- The Boolean-slice Hamming weight is the corresponding indicator sum. -/
theorem boolWeight_eq_sum {n : ℕ} (x : Fin n → Bool) :
    Erdos88.Fourier.boolWeight x = ∑ i, if x i then 1 else 0 := by
  classical
  rw [Erdos88.Fourier.boolWeight, Finset.card_eq_sum_ones]
  simp only [Finset.sum_filter]

/-- Adaptive exposure merely reorders the input bits, even though the order
may depend on bits already read.  In particular it preserves Hamming weight. -/
theorem boolWeight_answerEquiv : {n : ℕ} → (T : AdaptiveTree n) →
    ∀ x, Erdos88.Fourier.boolWeight (answerEquiv T x) =
      Erdos88.Fourier.boolWeight x
  | 0, nil, x => by
      simp [boolWeight_eq_sum]
  | _ + 1, node pivot next, x => by
      rw [boolWeight_eq_sum, boolWeight_eq_sum]
      rw [Fin.sum_univ_succ]
      simp only [answerEquiv_node_zero, answerEquiv_node_tail]
      rw [← boolWeight_eq_sum
        (answerEquiv (next (x pivot)) (Fin.removeNth pivot x))]
      rw [boolWeight_answerEquiv (next (x pivot))]
      rw [boolWeight_eq_sum]
      exact (sum_indicator_removeNth pivot x).symm

/-- Restrict the adaptive cube equivalence to a fixed Hamming-weight slice. -/
def sliceEquiv (T : AdaptiveTree n) (m : ℕ) :
    Erdos88.Fourier.BoolSlice (Fin n) m ≃
      Erdos88.Fourier.BoolSlice (Fin n) m where
  toFun x := ⟨answerEquiv T x.1, by simpa [boolWeight_answerEquiv T x.1] using x.2⟩
  invFun x := ⟨(answerEquiv T).symm x.1, by
    have h := boolWeight_answerEquiv T ((answerEquiv T).symm x.1)
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm.trans x.2⟩
  left_inv x := by
    apply Subtype.ext
    exact (answerEquiv T).symm_apply_apply x.1
  right_inv x := by
    apply Subtype.ext
    exact (answerEquiv T).apply_symm_apply x.1

@[simp] theorem sliceEquiv_val (T : AdaptiveTree n) (m : ℕ)
    (x : Erdos88.Fourier.BoolSlice (Fin n) m) :
    (sliceEquiv T m x).1 = answerEquiv T x.1 := rfl

end AdaptiveTree
end
end

/-! ### Upstream module `ErdosProblems/Erdos900/AdaptiveDFS.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# The adaptive depth-first-search exposure

This file gives the executable finite search used for Erdős Problem 900.  A
state consists of processed, unseen, and stack vertices.  Silent moves start a
new component or pop a vertex whose possible edges to unseen vertices have all
been exposed.  A genuine move exposes one still-unread top-to-unseen edge.
Once DFS has finished, arbitrary remaining coordinates are exposed; this
makes the query plan a full adaptive tree and hence a permutation of the
Boolean cube.
-/

open scoped _root_.SimpleGraph

noncomputable section

/-- The possible (non-loop) edges on `Fin n`. -/
abbrev Edge (n : ℕ) := ↥((⊤ : SimpleGraph (Fin n)).edgeFinset)

instance (n : ℕ) : DecidableEq (Edge n) := Classical.decEq _

@[simp] theorem card_edge (n : ℕ) : Fintype.card (Edge n) = n.choose 2 := by
  rw [Fintype.card_coe]
  simpa using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)

/-- A proof-free DFS state.  `positiveDFS` counts only positive queries made
before the arbitrary post-DFS completion of the exposure order. -/
structure DFSState (n : ℕ) where
  done : Finset (Fin n)
  unseen : Finset (Fin n)
  stack : List (Fin n)
  roots : Finset (Fin n)
  positiveDFS : ℕ
  fallback : Bool
  deriving DecidableEq

/-- Initial state: every vertex is unseen. -/
def DFSState.initial (n : ℕ) : DFSState n where
  done := ∅
  unseen := Finset.univ
  stack := []
  roots := ∅
  positiveDFS := 0
  fallback := false

/-- Start a new DFS component at `u`. -/
def DFSState.start {n : ℕ} (st : DFSState n) (u : Fin n) : DFSState n :=
  { st with
    unseen := st.unseen.erase u
    stack := [u]
    roots := insert u st.roots }

/-- Pop the exhausted top `x` from the stack. -/
def DFSState.pop {n : ℕ} (st : DFSState n) (x : Fin n)
    (xs : List (Fin n)) : DFSState n :=
  { st with done := insert x st.done, stack := xs }

def DFSState.silentMeasure {n : ℕ} (st : DFSState n) : ℕ :=
  2 * st.unseen.card + st.stack.length

theorem DFSState.silentMeasure_start_choose_lt {n : ℕ} (st : DFSState n)
    (hU : st.unseen.Nonempty) :
    (st.start hU.choose).silentMeasure < st.silentMeasure := by
  have hu : hU.choose ∈ st.unseen := hU.choose_spec
  have hpos : 0 < st.unseen.card := Finset.card_pos.mpr hU
  simp only [DFSState.silentMeasure, DFSState.start,
    Finset.card_erase_of_mem hu, List.length_cons, List.length_nil]
  omega

theorem DFSState.silentMeasure_pop_lt {n : ℕ} (st : DFSState n)
    (x : Fin n) (xs : List (Fin n)) (hs : st.stack = x :: xs) :
    (st.pop x xs).silentMeasure < st.silentMeasure := by
  have hlen := congrArg List.length hs
  simp only [List.length_cons] at hlen
  simp only [DFSState.silentMeasure, DFSState.pop]
  omega

/-- Still-unread coordinate/unseen-vertex pairs representing an edge from the
top of the current stack. -/
def DFSState.queryPairs {n r : ℕ} (available : Fin r → Edge n)
    (st : DFSState n) : Finset (Fin r × Fin n) := by
  classical
  match st.stack with
  | [] => exact ∅
  | x :: _ =>
      exact (Finset.univ ×ˢ st.unseen).filter fun z ↦
        (available z.1).1 = s(x, z.2)

/-- The bookkeeping invariants of the proof-free DFS state.  The last two
fields say that every processed--unseen edge and every edge between two roots
has already disappeared from the availability enumeration. -/
structure DFSState.WellFormed {n r : ℕ} (available : Fin r → Edge n)
    (st : DFSState n) : Prop where
  stack_nodup : st.stack.Nodup
  disjoint_done_unseen : Disjoint st.done st.unseen
  disjoint_done_stack : Disjoint st.done st.stack.toFinset
  disjoint_unseen_stack : Disjoint st.unseen st.stack.toFinset
  card_partition : st.done.card + st.unseen.card + st.stack.length = n
  roots_subset : st.roots ⊆ st.done ∪ st.stack.toFinset
  card_account : st.done.card + st.stack.length =
    st.positiveDFS + st.roots.card
  noAvailable_done_unseen : ∀ i d, d ∈ st.done → ∀ u, u ∈ st.unseen →
    (available i).1 ≠ s(d, u)
  noAvailable_roots : ∀ i x, x ∈ st.roots → ∀ y, y ∈ st.roots → x ≠ y →
    (available i).1 ≠ s(x, y)
  fallback_complete : st.fallback = true →
    st.done.card = n ∧ st.unseen = ∅ ∧ st.stack = []

theorem DFSState.wellFormed_initial (n r : ℕ) (available : Fin r → Edge n) :
    (DFSState.initial n).WellFormed available := by
  constructor <;> simp [DFSState.initial]

theorem DFSState.WellFormed.start {n r : ℕ} {available : Fin r → Edge n}
    {st : DFSState n} (h : st.WellFormed available) {root : Fin n}
    (hu : root ∈ st.unseen) (hstack : st.stack = []) :
    (st.start root).WellFormed available := by
  have huDone : root ∉ st.done := fun hud ↦
    Finset.disjoint_left.mp h.disjoint_done_unseen hud hu
  have huRoots : root ∉ st.roots := by
    intro hur
    have := h.roots_subset hur
    have : root ∈ st.done := by
      simpa only [hstack, List.toFinset_nil, Finset.union_empty] using this
    exact huDone this
  constructor
  · simp [DFSState.start]
  · exact h.disjoint_done_unseen.mono_right (Finset.erase_subset _ _)
  · simp [DFSState.start, huDone]
  · simp [DFSState.start]
  · have herase := Finset.card_erase_of_mem hu
    change st.done.card + (st.unseen.erase root).card + [root].length = n
    rw [herase]
    simp only [List.length_cons, List.length_nil]
    have hc := h.card_partition
    simp only [hstack, List.length_nil, add_zero] at hc
    have hpos : 0 < st.unseen.card := Finset.card_pos.mpr ⟨root, hu⟩
    omega
  · intro z hz
    simp only [DFSState.start, Finset.mem_insert] at hz
    rcases hz with rfl | hz
    · simp [DFSState.start]
    · have hz' := h.roots_subset hz
      simp [hstack] at hz'
      simp [DFSState.start, hz']
  · have hrootCard := Finset.card_insert_of_notMem huRoots
    change st.done.card + [root].length =
      st.positiveDFS + (insert root st.roots).card
    rw [hrootCard]
    simp only [List.length_cons, List.length_nil]
    have hc := h.card_account
    simp only [hstack, List.length_nil, add_zero] at hc
    omega
  · intro i d hd v hv
    exact h.noAvailable_done_unseen i d hd v (Finset.mem_of_mem_erase hv)
  · intro i x hx y hy hxy
    simp only [DFSState.start, Finset.mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact (hxy rfl).elim
    · have hyDone : y ∈ st.done := by
        have := h.roots_subset hy
        simpa [hstack] using this
      simpa [Sym2.eq_swap] using
        h.noAvailable_done_unseen i y hyDone _ hu
    · have hxDone : x ∈ st.done := by
        have := h.roots_subset hx
        simpa [hstack] using this
      exact h.noAvailable_done_unseen i x hxDone _ hu
    · exact h.noAvailable_roots i x hx y hy hxy
  · intro hfb
    have hold : st.fallback = true := by simpa [DFSState.start] using hfb
    have hempty := (h.fallback_complete hold).2.1
    rw [hempty] at hu
    simp at hu

theorem DFSState.WellFormed.pop {n r : ℕ} {available : Fin r → Edge n}
    {st : DFSState n} (h : st.WellFormed available) {x : Fin n}
    {xs : List (Fin n)} (hstack : st.stack = x :: xs)
    (hready : ¬(st.queryPairs available).Nonempty) :
    (st.pop x xs).WellFormed available := by
  have hxStack : x ∈ st.stack.toFinset := by simp [hstack]
  have hxDone : x ∉ st.done := fun hxd ↦
    Finset.disjoint_left.mp h.disjoint_done_stack hxd hxStack
  have hxUnseen : x ∉ st.unseen := fun hxu ↦
    Finset.disjoint_left.mp h.disjoint_unseen_stack hxu hxStack
  have hxsSub : xs.toFinset ⊆ st.stack.toFinset := by
    intro z hz
    simp [hstack, hz]
  have hn : (x :: xs).Nodup := by simpa [hstack] using h.stack_nodup
  have hxTailNot : x ∉ xs.toFinset := by simpa using (List.nodup_cons.mp hn).1
  constructor
  · simpa [DFSState.pop] using hn.tail
  · rw [Finset.disjoint_left]
    intro z hzD hzU
    simp only [DFSState.pop, Finset.mem_insert] at hzD
    rcases hzD with rfl | hzD
    · exact hxUnseen hzU
    · exact Finset.disjoint_left.mp h.disjoint_done_unseen hzD hzU
  · rw [Finset.disjoint_left]
    intro z hzD hzS
    simp only [DFSState.pop, Finset.mem_insert] at hzD
    rcases hzD with rfl | hzD
    · exact hxTailNot (by simpa [DFSState.pop] using hzS)
    · exact Finset.disjoint_left.mp h.disjoint_done_stack hzD (hxsSub hzS)
  · exact h.disjoint_unseen_stack.mono_right hxsSub
  · have hdone := Finset.card_insert_of_notMem hxDone
    have hlen := congrArg List.length hstack
    simp only [List.length_cons] at hlen
    simp only [DFSState.pop, hdone]
    have hc := h.card_partition
    omega
  · intro z hz
    have hz' := h.roots_subset hz
    simp only [hstack, List.toFinset_cons, Finset.mem_union,
      Finset.mem_insert] at hz' ⊢
    rcases hz' with hz' | rfl | hz'
    · exact .inl (Finset.mem_insert_of_mem hz')
    · exact .inl (Finset.mem_insert_self _ _)
    · exact .inr hz'
  · have hdone := Finset.card_insert_of_notMem hxDone
    have hlen := congrArg List.length hstack
    simp only [List.length_cons] at hlen
    simp only [DFSState.pop, hdone]
    have hc := h.card_account
    omega
  · intro i d hd u hu
    simp only [DFSState.pop, Finset.mem_insert] at hd
    rcases hd with rfl | hd
    · intro heq
      have hu' : u ∈ st.unseen := by simpa [DFSState.pop] using hu
      apply hready
      refine ⟨(i, u), ?_⟩
      simp [DFSState.queryPairs, hstack, hu', heq]
    · exact h.noAvailable_done_unseen i d hd u (by simpa [DFSState.pop] using hu)
  · exact h.noAvailable_roots
  · intro hfb
    have hold : st.fallback = true := by simpa [DFSState.pop] using hfb
    have hc := h.fallback_complete hold
    have hlen := congrArg List.length hstack
    simp [hc.2.2] at hlen

/-- Perform all silent moves, stopping exactly when a genuine query is ready
or every vertex has been processed.  The measure gives weight two to an
unseen vertex: starting a component changes one unseen vertex into one stack
vertex, while a pop deletes one stack vertex. -/
def DFSState.normalize {n r : ℕ} (available : Fin r → Edge n)
    (st : DFSState n) : DFSState n := by
  classical
  if (st.queryPairs available).Nonempty then exact st
  else
    match hs : st.stack with
    | [] =>
        if hU : st.unseen.Nonempty then
          let u := hU.choose
          let st' : DFSState n := st.start u
          exact st'.normalize available
        else exact st
    | x :: xs =>
        let st' : DFSState n := st.pop x xs
        exact st'.normalize available
termination_by st.silentMeasure
decreasing_by
  · exact st.silentMeasure_start_choose_lt hU
  · exact st.silentMeasure_pop_lt x xs hs

theorem DFSState.WellFormed.normalize {n r : ℕ} {available : Fin r → Edge n}
    {st : DFSState n} (h : st.WellFormed available) :
    (st.normalize available).WellFormed available := by
  rw [DFSState.normalize]
  split
  next hquery => exact h
  next hquery =>
    split
    next hs =>
      split
      next hU =>
        apply DFSState.WellFormed.normalize (h.start hU.choose_spec hs)
      next _hU => exact h
    next x xs hs =>
      apply DFSState.WellFormed.normalize (h.pop hs hquery)
termination_by st.silentMeasure
decreasing_by
  · exact DFSState.silentMeasure_start_choose_lt _ _
  · apply DFSState.silentMeasure_pop_lt
    assumption

/-- Normalization stops only at a genuine edge query or at the completed DFS
state. -/
theorem DFSState.normalize_ready_or_complete {n r : ℕ}
    {available : Fin r → Edge n} {st : DFSState n}
    (h : st.WellFormed available) :
    ((st.normalize available).queryPairs available).Nonempty ∨
      (st.normalize available).done.card = n ∧
      (st.normalize available).unseen = ∅ ∧
      (st.normalize available).stack = [] := by
  rw [DFSState.normalize]
  split
  next hquery => exact .inl hquery
  next hquery =>
    split
    next hs =>
      split
      next hU =>
        exact DFSState.normalize_ready_or_complete (h.start hU.choose_spec hs)
      next hU =>
        right
        have hempty : st.unseen = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
        have hc := h.card_partition
        simp only [hs, hempty, Finset.card_empty, List.length_nil, add_zero] at hc
        exact ⟨hc, hempty, hs⟩
    next x xs hs =>
      exact DFSState.normalize_ready_or_complete (h.pop hs hquery)
termination_by st.silentMeasure
decreasing_by
  · exact DFSState.silentMeasure_start_choose_lt _ _
  · apply DFSState.silentMeasure_pop_lt
    assumption

theorem DFSState.WellFormed.reindex {n r q : ℕ}
    {available : Fin r → Edge n} {st : DFSState n}
    (h : st.WellFormed available) (f : Fin q → Fin r) :
    st.WellFormed (fun i ↦ available (f i)) := by
  exact
    { h with
      noAvailable_done_unseen := fun i ↦ h.noAvailable_done_unseen (f i)
      noAvailable_roots := fun i ↦ h.noAvailable_roots (f i) }

/-- Coordinate and target vertex of the next genuine DFS query, if one
exists. -/
def DFSState.target {n r : ℕ} (available : Fin r → Edge n)
    (st : DFSState n) : Option (Fin r × Fin n) := by
  classical
  let t := st.normalize available
  if h : (t.queryPairs available).Nonempty then exact some h.choose else exact none

/-- Index of the next query.  A DFS candidate is used when available;
otherwise coordinate `0` begins or continues the arbitrary completion. -/
def DFSState.pivot {n r : ℕ} (available : Fin (r + 1) → Edge n)
    (st : DFSState n) : Fin (r + 1) :=
  match st.target available with
  | some z => z.1
  | none => 0

def DFSState.accept {n : ℕ} (st : DFSState n) (u : Fin n) : DFSState n :=
  { st with
    unseen := st.unseen.erase u
    stack := u :: st.stack
    positiveDFS := st.positiveDFS + 1 }

def DFSState.finish {n : ℕ} (st : DFSState n) : DFSState n :=
  { st with fallback := true }

/-- Update the normalized state after reading the selected bit. -/
def DFSState.advance {n r : ℕ} (available : Fin (r + 1) → Edge n)
    (st : DFSState n) (b : Bool) : DFSState n := by
  classical
  let t := st.normalize available
  match st.target available with
  | none => exact t.finish
  | some z =>
      if b then exact t.accept z.2 else exact t

/-- Delete the selected coordinate from an availability enumeration. -/
def removeAvailable {n r : ℕ} (available : Fin (r + 1) → Edge n)
    (pivot : Fin (r + 1)) : Fin r → Edge n :=
  fun i ↦ available (pivot.succAbove i)

theorem DFSState.WellFormed.removeAvailable {n r : ℕ}
    {available : Fin (r + 1) → Edge n} {st : DFSState n}
    (h : st.WellFormed available) (p : Fin (r + 1)) :
    st.WellFormed (removeAvailable available p) :=
  h.reindex p.succAbove

theorem DFSState.target_some_mem {n r : ℕ} {available : Fin r → Edge n}
    {st : DFSState n} {z : Fin r × Fin n} (hz : st.target available = some z) :
    z ∈ (st.normalize available).queryPairs available := by
  classical
  change (if h : ((st.normalize available).queryPairs available).Nonempty then
    some h.choose else none) = some z at hz
  by_cases h : ((st.normalize available).queryPairs available).Nonempty
  · rw [dif_pos h] at hz
    have := Option.some.inj hz
    subst z
    exact h.choose_spec
  · rw [dif_neg h] at hz
    simp at hz

theorem DFSState.target_none_iff {n r : ℕ} {available : Fin r → Edge n}
    {st : DFSState n} :
    st.target available = none ↔
      ¬((st.normalize available).queryPairs available).Nonempty := by
  classical
  change (if h : ((st.normalize available).queryPairs available).Nonempty then
    some h.choose else none) = none ↔ _
  by_cases h : ((st.normalize available).queryPairs available).Nonempty <;>
    simp [h]

theorem DFSState.queryPairs_target_mem {n r : ℕ} {available : Fin r → Edge n}
    {st : DFSState n} {z : Fin r × Fin n}
    (hz : z ∈ st.queryPairs available) : z.2 ∈ st.unseen := by
  classical
  cases hs : st.stack with
  | nil => simp [DFSState.queryPairs, hs] at hz
  | cons x xs =>
      have hz' : z.2 ∈ st.unseen ∧ (available z.1).1 = s(x, z.2) := by
        simpa [DFSState.queryPairs, hs] using hz
      exact hz'.1

theorem DFSState.WellFormed.accept {n r : ℕ} {available : Fin r → Edge n}
    {st : DFSState n} (h : st.WellFormed available) {u : Fin n}
    (hu : u ∈ st.unseen) : (st.accept u).WellFormed available := by
  have huDone : u ∉ st.done := fun hud ↦
    Finset.disjoint_left.mp h.disjoint_done_unseen hud hu
  have huStack : u ∉ st.stack.toFinset := fun hus ↦
    Finset.disjoint_left.mp h.disjoint_unseen_stack hu hus
  have huRoots : u ∉ st.roots := by
    intro hur
    rcases Finset.mem_union.mp (h.roots_subset hur) with hud | hus
    · exact huDone hud
    · exact huStack hus
  have huList : u ∉ st.stack := by simpa using huStack
  constructor
  · simpa [DFSState.accept] using h.stack_nodup.cons huList
  · exact h.disjoint_done_unseen.mono_right (Finset.erase_subset _ _)
  · rw [Finset.disjoint_left]
    intro d hd hz
    simp only [DFSState.accept, List.toFinset_cons, Finset.mem_insert] at hz
    rcases hz with rfl | hz
    · exact huDone hd
    · exact Finset.disjoint_left.mp h.disjoint_done_stack hd hz
  · rw [Finset.disjoint_left]
    intro v hv hz
    simp only [DFSState.accept, List.toFinset_cons, Finset.mem_insert] at hz
    rcases hz with rfl | hz
    · exact Finset.notMem_erase _ _ hv
    · exact Finset.disjoint_left.mp h.disjoint_unseen_stack
        (Finset.mem_of_mem_erase hv) hz
  · have herase := Finset.card_erase_of_mem hu
    have hpos : 0 < st.unseen.card := Finset.card_pos.mpr ⟨u, hu⟩
    change st.done.card + (st.unseen.erase u).card + (u :: st.stack).length = n
    rw [herase]
    simp only [List.length_cons]
    have hc := h.card_partition
    omega
  · intro z hz
    have hz' := h.roots_subset hz
    simp only [DFSState.accept, List.toFinset_cons, Finset.mem_union,
      Finset.mem_insert] at hz' ⊢
    rcases hz' with hz' | hz'
    · exact .inl hz'
    · exact .inr (.inr hz')
  · simp only [DFSState.accept, List.length_cons]
    have hc := h.card_account
    omega
  · intro i d hd v hv
    exact h.noAvailable_done_unseen i d hd v (Finset.mem_of_mem_erase hv)
  · exact h.noAvailable_roots
  · intro hfb
    have hold : st.fallback = true := by simpa [DFSState.accept] using hfb
    have hc := h.fallback_complete hold
    rw [hc.2.1] at hu
    simp at hu

theorem DFSState.WellFormed.finish {n r : ℕ} {available : Fin r → Edge n}
    {st : DFSState n} (h : st.WellFormed available)
    (hc : st.done.card = n ∧ st.unseen = ∅ ∧ st.stack = []) :
    st.finish.WellFormed available := by
  exact { h with fallback_complete := fun _ ↦ hc }

theorem DFSState.WellFormed.advance {n r : ℕ}
    {available : Fin (r + 1) → Edge n} {st : DFSState n}
    (h : st.WellFormed available) (b : Bool) :
    (st.advance available b).WellFormed
      (Erdos900.removeAvailable available (st.pivot available)) := by
  classical
  let t := st.normalize available
  have ht : t.WellFormed available := h.normalize
  cases hz : st.target available with
  | none =>
      have hnot := DFSState.target_none_iff.mp hz
      have hc := st.normalize_ready_or_complete h
      have hcomplete := hc.resolve_left hnot
      have hf := ht.finish hcomplete
      simpa [DFSState.advance, t, hz] using
        hf.removeAvailable (st.pivot available)
  | some z =>
      have hzmem := DFSState.target_some_mem hz
      have hu : z.2 ∈ t.unseen := DFSState.queryPairs_target_mem hzmem
      have hp : st.pivot available = z.1 := by simp [DFSState.pivot, hz]
      cases b
      · simpa [DFSState.advance, t, hz, hp] using ht.removeAvailable z.1
      · simpa [DFSState.advance, t, hz, hp] using
          (ht.accept hu).removeAvailable z.1

/-- Turn a non-loop unordered pair into an edge-coordinate. -/
def edgeOfNe {n : ℕ} (u v : Fin n) (h : u ≠ v) : Edge n :=
  ⟨s(u, v), by simpa [SimpleGraph.mem_edgeFinset] using h⟩

/-- The simple graph encoded by Boolean values on the possible edges. -/
def graphFromBits {n : ℕ} (G : Edge n → Bool) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet
    {e | ∃ h : e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset,
      G ⟨e, h⟩ = true}

theorem graphFromBits_adj_iff {n : ℕ} (G : Edge n → Bool)
    {u v : Fin n} (h : u ≠ v) :
    (graphFromBits G).Adj u v ↔ G (edgeOfNe u v h) = true := by
  rw [← SimpleGraph.mem_edgeSet]
  simp only [graphFromBits, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨he, hb⟩, _⟩
    simpa [edgeOfNe] using hb
  · intro hb
    refine ⟨⟨(edgeOfNe u v h).2, ?_⟩, ?_⟩
    · simpa [edgeOfNe] using hb
    · simpa using h

/-- The current stack is an actual graph path (possibly empty). -/
def DFSState.Realized {n : ℕ} (G : Edge n → Bool) (st : DFSState n) : Prop :=
  List.IsChain (graphFromBits G).Adj st.stack

theorem DFSState.realized_initial {n : ℕ} (G : Edge n → Bool) :
    (DFSState.initial n).Realized G := by
  simp [DFSState.Realized, DFSState.initial]

theorem DFSState.Realized.start {n : ℕ} {G : Edge n → Bool}
    {st : DFSState n} (u : Fin n) :
    (st.start u).Realized G := by
  simp [DFSState.Realized, DFSState.start]

theorem DFSState.Realized.pop {n : ℕ} {G : Edge n → Bool}
    {st : DFSState n} (h : st.Realized G) {x : Fin n} {xs : List (Fin n)}
    (hs : st.stack = x :: xs) : (st.pop x xs).Realized G := by
  have hc : List.IsChain (graphFromBits G).Adj (x :: xs) := by
    simpa [DFSState.Realized, hs] using h
  simpa [DFSState.Realized, DFSState.pop] using hc.tail

theorem DFSState.Realized.finish {n : ℕ} {G : Edge n → Bool}
    {st : DFSState n} (h : st.Realized G) : st.finish.Realized G := by
  simpa [DFSState.Realized, DFSState.finish] using h

theorem DFSState.Realized.normalize {n r : ℕ} {G : Edge n → Bool}
    {available : Fin r → Edge n} {st : DFSState n} (h : st.Realized G) :
    (st.normalize available).Realized G := by
  rw [DFSState.normalize]
  split
  next _hquery => exact h
  next _hquery =>
    split
    next hs =>
      split
      next hU =>
        apply DFSState.Realized.normalize (DFSState.Realized.start hU.choose)
      next _hU => exact h
    next x xs hs =>
      apply DFSState.Realized.normalize (h.pop hs)
termination_by st.silentMeasure
decreasing_by
  · exact DFSState.silentMeasure_start_choose_lt _ _
  · apply DFSState.silentMeasure_pop_lt
    assumption

theorem DFSState.normalize_positiveDFS {n r : ℕ} (available : Fin r → Edge n)
    (st : DFSState n) :
    (st.normalize available).positiveDFS = st.positiveDFS := by
  rw [DFSState.normalize]
  split
  next _ => rfl
  next _ =>
    split
    next _hs =>
      split
      next hU => exact DFSState.normalize_positiveDFS available (st.start hU.choose)
      next _ => rfl
    next x xs _hs => exact DFSState.normalize_positiveDFS available (st.pop x xs)
termination_by st.silentMeasure
decreasing_by
  · exact DFSState.silentMeasure_start_choose_lt _ _
  · apply DFSState.silentMeasure_pop_lt
    assumption

theorem DFSState.normalize_fallback {n r : ℕ} (available : Fin r → Edge n)
    (st : DFSState n) :
    (st.normalize available).fallback = st.fallback := by
  rw [DFSState.normalize]
  split
  next _ => rfl
  next _ =>
    split
    next _hs =>
      split
      next hU => exact DFSState.normalize_fallback available (st.start hU.choose)
      next _ => rfl
    next x xs _hs => exact DFSState.normalize_fallback available (st.pop x xs)
termination_by st.silentMeasure
decreasing_by
  · exact DFSState.silentMeasure_start_choose_lt _ _
  · apply DFSState.silentMeasure_pop_lt
    assumption

theorem DFSState.queryPairs_stack {n r : ℕ} {available : Fin r → Edge n}
    {st : DFSState n} {z : Fin r × Fin n}
    (hz : z ∈ st.queryPairs available) :
    ∃ x xs, st.stack = x :: xs ∧ (available z.1).1 = s(x, z.2) := by
  classical
  cases hs : st.stack with
  | nil => simp [DFSState.queryPairs, hs] at hz
  | cons x xs =>
      refine ⟨x, xs, by simp, ?_⟩
      have hz' : z.2 ∈ st.unseen ∧ (available z.1).1 = s(x, z.2) := by
        simpa [DFSState.queryPairs, hs] using hz
      exact hz'.2

theorem DFSState.Realized.advance {n r : ℕ} {G : Edge n → Bool}
    {available : Fin (r + 1) → Edge n} {st : DFSState n}
    (h : st.Realized G) (b : Bool)
    (hbit : b = G (available (st.pivot available))) :
    (st.advance available b).Realized G := by
  classical
  let t := st.normalize available
  have ht : t.Realized G := h.normalize
  cases hz : st.target available with
  | none => simpa [DFSState.advance, t, hz] using ht.finish
  | some z =>
      have hzmem := DFSState.target_some_mem hz
      obtain ⟨x, xs, hstack, hedge⟩ := DFSState.queryPairs_stack hzmem
      have hp : st.pivot available = z.1 := by simp [DFSState.pivot, hz]
      cases hb : b
      · simpa [DFSState.advance, t, hz, hb, DFSState.accept] using ht
      · have hG : G (available z.1) = true := by simpa [hb, hp] using hbit.symm
        have hne : x ≠ z.2 := by
          intro hxu
          subst x
          have hmem := (available z.1).2
          rw [hedge] at hmem
          simp at hmem
        have hadj : (graphFromBits G).Adj z.2 x := by
          apply SimpleGraph.Adj.symm
          apply (graphFromBits_adj_iff G hne).2
          have hecoord : edgeOfNe x z.2 hne = available z.1 := by
            apply Subtype.ext
            exact hedge.symm
          simpa [hecoord] using hG
        have hchain : List.IsChain (graphFromBits G).Adj (z.2 :: t.stack) := by
          change t.stack = x :: xs at hstack
          have ht' : List.IsChain (graphFromBits G).Adj (x :: xs) := by
            change List.IsChain (graphFromBits G).Adj t.stack at ht
            rwa [hstack] at ht
          rw [hstack]
          exact .cons_cons hadj ht'
        simpa [DFSState.advance, t, hz, hb, DFSState.accept,
          DFSState.Realized] using hchain

theorem DFSState.advance_positiveDFS_le {n r : ℕ}
    (available : Fin (r + 1) → Edge n) (st : DFSState n) (b : Bool) :
    (st.advance available b).positiveDFS ≤
      st.positiveDFS + (if b then 1 else 0) := by
  classical
  cases hz : st.target available with
  | none => simp [DFSState.advance, hz, DFSState.finish,
      DFSState.normalize_positiveDFS]
  | some z =>
      cases b <;> simp [DFSState.advance, hz, DFSState.accept,
        DFSState.normalize_positiveDFS]

theorem DFSState.advance_fallback_false_positiveDFS {n r : ℕ}
    (available : Fin (r + 1) → Edge n) (st : DFSState n) (b : Bool)
    (hfalse : (st.advance available b).fallback = false) :
    (st.advance available b).positiveDFS =
      st.positiveDFS + (if b then 1 else 0) := by
  classical
  cases hz : st.target available with
  | none => simp [DFSState.advance, hz, DFSState.finish] at hfalse
  | some z =>
      cases b <;> simp [DFSState.advance, hz, DFSState.accept,
        DFSState.normalize_positiveDFS]

theorem DFSState.fallback_le_advance {n r : ℕ}
    (available : Fin (r + 1) → Edge n) (st : DFSState n) (b : Bool) :
    st.fallback = true → (st.advance available b).fallback = true := by
  intro htrue
  classical
  have hn : (st.normalize available).fallback = true := by
    rw [DFSState.normalize_fallback, htrue]
  cases hz : st.target available with
  | none => simp [DFSState.advance, hz, DFSState.finish]
  | some z =>
      cases b <;> simpa [DFSState.advance, hz, DFSState.accept] using hn

/-- The full adaptive exposure tree generated by DFS. -/
def dfsTree {n : ℕ} : {r : ℕ} → (Fin r → Edge n) → DFSState n → AdaptiveTree r
  | 0, _available, _state => .nil
  | _ + 1, available, state =>
      let p := state.pivot available
      .node p fun b ↦
        dfsTree (removeAvailable available p) (state.advance available b)

/-- Data remaining after the first `q` adaptive queries. -/
structure DFSRunResult (n r q : ℕ) where
  available : Fin (r - q) → Edge n
  state : DFSState n
  bits : Fin (r - q) → Bool
  trueCount : ℕ

/-- Execute the first `q` queries of the adaptive DFS exposure. -/
def dfsRun {n : ℕ} : {r q : ℕ} → q ≤ r →
    (Fin r → Edge n) → DFSState n → (Fin r → Bool) → DFSRunResult n r q
  | r, 0, _h, available, state, bits =>
      ⟨available, state, bits, 0⟩
  | 0, q + 1, h, _available, _state, _bits => by omega
  | r + 1, q + 1, h, available, state, bits =>
      let p := state.pivot available
      let b := bits p
      let tailAvailable := removeAvailable available p
      let tailState := state.advance available b
      let tailBits := Fin.removeNth p bits
      let R := dfsRun (Nat.le_of_succ_le_succ h) tailAvailable tailState tailBits
      ⟨fun i ↦ R.available (Fin.cast (by omega) i), R.state,
        fun i ↦ R.bits (Fin.cast (by omega) i),
        (if b then 1 else 0) + R.trueCount⟩

/-- Number of `true` bits among the first `q` coordinates, with harmless
truncation if `q` exceeds the word length. -/
def prefixWeight : {r : ℕ} → (Fin r → Bool) → ℕ → ℕ
  | 0, _w, _q => 0
  | _r + 1, _w, 0 => 0
  | _ + 1, w, q + 1 => (if w 0 then 1 else 0) + prefixWeight (Fin.tail w) q

@[simp] theorem prefixWeight_zero {r : ℕ} (w : Fin r → Bool) :
    prefixWeight w 0 = 0 := by
  cases r <;> rfl

/-- `prefixWeight` is the indicator sum over coordinates whose index is
strictly smaller than the requested prefix length. -/
theorem prefixWeight_eq_sum {r : ℕ} (w : Fin r → Bool) (q : ℕ) :
    prefixWeight w q =
      ∑ i, if i.val < q then (if w i then 1 else 0) else 0 := by
  induction r generalizing q with
  | zero => simp [prefixWeight]
  | succ r ih =>
      cases q with
      | zero => simp [prefixWeight]
      | succ q =>
          rw [Fin.sum_univ_succ]
          simp only [prefixWeight, Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte]
          rw [ih (Fin.tail w) q]
          congr 1
          apply Finset.sum_congr rfl
          intro i hi
          simp [Fin.tail]
          rfl

theorem dfsRun_wellFormed {n r q : ℕ} (hq : q ≤ r)
    {available : Fin r → Edge n} {state : DFSState n} {bits : Fin r → Bool}
    (h : state.WellFormed available) :
    (dfsRun hq available state bits).state.WellFormed
      (dfsRun hq available state bits).available := by
  induction q generalizing r available state bits with
  | zero => simpa [dfsRun] using h
  | succ q ih =>
      cases r with
      | zero => omega
      | succ r =>
          simp only [dfsRun]
          have hi := ih (Nat.le_of_succ_le_succ hq)
            (bits := Fin.removeNth (state.pivot available) bits)
            (h.advance (bits (state.pivot available)))
          exact hi.reindex (fun i ↦ Fin.cast (by omega) i)

theorem dfsRun_realized {n r q : ℕ} (hq : q ≤ r)
    {available : Fin r → Edge n} {state : DFSState n} {bits : Fin r → Bool}
    {G : Edge n → Bool} (hreal : state.Realized G)
    (hbits : ∀ i, bits i = G (available i)) :
    (dfsRun hq available state bits).state.Realized G := by
  induction q generalizing r available state bits with
  | zero => simpa [dfsRun] using hreal
  | succ q ih =>
      cases r with
      | zero => omega
      | succ r =>
          simp only [dfsRun]
          let p := state.pivot available
          let b := bits p
          have hstep : (state.advance available b).Realized G :=
            hreal.advance b (hbits p)
          apply ih (Nat.le_of_succ_le_succ hq) hstep
          intro i
          exact hbits (p.succAbove i)

theorem dfsRun_available_injective {n r q : ℕ} (hq : q ≤ r)
    {available : Fin r → Edge n} {state : DFSState n} {bits : Fin r → Bool}
    (hinj : Function.Injective available) :
    Function.Injective (dfsRun hq available state bits).available := by
  induction q generalizing r available state bits with
  | zero => simpa [dfsRun] using hinj
  | succ q ih =>
      cases r with
      | zero => omega
      | succ r =>
          simp only [dfsRun]
          have hi := ih (Nat.le_of_succ_le_succ hq)
            (available := removeAvailable available (state.pivot available))
            (state := state.advance available (bits (state.pivot available)))
            (bits := Fin.removeNth (state.pivot available) bits)
            (hinj.comp (Fin.succAbove_right_injective
              (p := state.pivot available)))
          exact hi.comp (Fin.cast_injective _)

theorem dfsRun_trueCount {n r q : ℕ} (hq : q ≤ r)
    (available : Fin r → Edge n) (state : DFSState n) (bits : Fin r → Bool) :
    (dfsRun hq available state bits).trueCount =
      prefixWeight (AdaptiveTree.answerEquiv (dfsTree available state) bits) q := by
  induction q generalizing r available state bits with
  | zero => simp [dfsRun]
  | succ q ih =>
      cases r with
      | zero => omega
      | succ r =>
          simp only [dfsRun, dfsTree, prefixWeight,
            AdaptiveTree.answerEquiv_node_zero]
          rw [ih (Nat.le_of_succ_le_succ hq)]
          congr 1

theorem dfsRun_positiveDFS_le {n r q : ℕ} (hq : q ≤ r)
    (available : Fin r → Edge n) (state : DFSState n) (bits : Fin r → Bool) :
    (dfsRun hq available state bits).state.positiveDFS ≤
      state.positiveDFS + (dfsRun hq available state bits).trueCount := by
  induction q generalizing r available state bits with
  | zero => simp [dfsRun]
  | succ q ih =>
      cases r with
      | zero => omega
      | succ r =>
          simp only [dfsRun]
          have htail := ih (Nat.le_of_succ_le_succ hq)
            (removeAvailable available (state.pivot available))
            (state.advance available (bits (state.pivot available)))
            (Fin.removeNth (state.pivot available) bits)
          have hstep := state.advance_positiveDFS_le available
            (bits (state.pivot available))
          omega

theorem dfsRun_fallback_true {n r q : ℕ} (hq : q ≤ r)
    (available : Fin r → Edge n) (state : DFSState n) (bits : Fin r → Bool)
    (htrue : state.fallback = true) :
    (dfsRun hq available state bits).state.fallback = true := by
  induction q generalizing r available state bits with
  | zero => simpa [dfsRun] using htrue
  | succ q ih =>
      cases r with
      | zero => omega
      | succ r =>
          simp only [dfsRun]
          apply ih (Nat.le_of_succ_le_succ hq)
          exact state.fallback_le_advance available
            (bits (state.pivot available)) htrue

theorem dfsRun_positiveDFS_eq_of_fallback_false {n r q : ℕ} (hq : q ≤ r)
    (available : Fin r → Edge n) (state : DFSState n) (bits : Fin r → Bool)
    (hfalse : (dfsRun hq available state bits).state.fallback = false) :
    (dfsRun hq available state bits).state.positiveDFS =
      state.positiveDFS + (dfsRun hq available state bits).trueCount := by
  induction q generalizing r available state bits with
  | zero => simp [dfsRun]
  | succ q ih =>
      cases r with
      | zero => omega
      | succ r =>
          simp only [dfsRun] at hfalse ⊢
          let p := state.pivot available
          let b := bits p
          let tailAvailable := removeAvailable available p
          let tailState := state.advance available b
          let tailBits := Fin.removeNth p bits
          have htailFalse : tailState.fallback = false := by
            by_contra hnot
            have htrue : tailState.fallback = true := by
              cases h : tailState.fallback <;> simp_all
            have := dfsRun_fallback_true (Nat.le_of_succ_le_succ hq)
              tailAvailable tailState tailBits htrue
            rw [hfalse] at this
            contradiction
          have htail := ih (Nat.le_of_succ_le_succ hq)
            tailAvailable tailState tailBits hfalse
          have hstep := state.advance_fallback_false_positiveDFS available b htailFalse
          rw [htail, hstep]
          simp only [p, b, tailAvailable, tailState, tailBits, Nat.add_assoc]

theorem exists_path_with_support_of_chain {V : Type*} {G : SimpleGraph V}
    {l : List V} (hne : l ≠ []) (hchain : List.IsChain G.Adj l)
    (hnodup : l.Nodup) :
    ∃ u v, ∃ p : G.Walk u v, p.support = l ∧ p.IsPath := by
  cases l with
  | nil => exact (hne rfl).elim
  | cons x xs =>
      cases xs with
      | nil => exact ⟨x, x, .nil, by simp, .nil⟩
      | cons y ys =>
          have hxy : G.Adj x y := hchain.rel
          have htailChain : List.IsChain G.Adj (y :: ys) := hchain.tail
          have htailNodup : (y :: ys).Nodup := hnodup.tail
          obtain ⟨u, v, p, hpSupport, hpPath⟩ :=
            exists_path_with_support_of_chain (l := y :: ys) (by simp)
              htailChain htailNodup
          have hu : u = y := by
            have hphead : p.support.head? = some u := by
              cases p <;> rfl
            have hshead := congrArg List.head? hpSupport
            rw [hphead] at hshead
            exact Option.some.inj hshead
          subst u
          refine ⟨x, v, p.cons hxy, ?_, ?_⟩
          · simp [hpSupport]
          · apply hpPath.cons
            have hxnot : x ∉ y :: ys := (List.nodup_cons.mp hnodup).1
            simpa [hpSupport] using hxnot
termination_by l.length

/-- A realized, duplicate-free DFS stack is a contained path on exactly its
number of vertices. -/
theorem DFSState.pathGraph_stack_length_isContained {n : ℕ}
    {G : Edge n → Bool} {st : DFSState n} (hreal : st.Realized G)
    (hnodup : st.stack.Nodup) :
    SimpleGraph.pathGraph st.stack.length ⊑ graphFromBits G := by
  by_cases hempty : st.stack = []
  · have hz : (⊥ : SimpleGraph (Fin 0)) ⊑ graphFromBits G :=
      ⟨SimpleGraph.Copy.bot .ofIsEmpty⟩
    have hpg : SimpleGraph.pathGraph 0 = (⊥ : SimpleGraph (Fin 0)) := by
      ext u
      exact Fin.elim0 u
    have hlen0 : st.stack.length = 0 := by simp [hempty]
    rw [hlen0, hpg]
    exact hz
  · obtain ⟨u, v, p, hpSupport, hpPath⟩ :=
      exists_path_with_support_of_chain hempty hreal hnodup
    have hc := hpPath.isContained_pathGraph
    have hlen : p.length + 1 = st.stack.length := by
      rw [← p.length_support, hpSupport]
    rw [hlen] at hc
    exact hc

/-- Initial vertices embed a shorter path into a longer path. -/
def pathInitialCopy {k l : ℕ} (hkl : k ≤ l) :
    (SimpleGraph.pathGraph k).Copy (SimpleGraph.pathGraph l) :=
  ⟨⟨Fin.castLE hkl, by
      intro i j hij
      rw [SimpleGraph.pathGraph_adj] at hij ⊢
      rcases hij with hij | hij
      · left; simpa using hij
      · right; simpa using hij⟩,
    Fin.castLE_injective hkl⟩

theorem DFSState.stack_length_lt_of_path_free {n k : ℕ}
    {G : Edge n → Bool} {st : DFSState n}
    (hwf : st.stack.Nodup) (hreal : st.Realized G)
    (hfree : ¬SimpleGraph.pathGraph k ⊑ graphFromBits G) :
    st.stack.length < k := by
  by_contra hnot
  have hkle : k ≤ st.stack.length := Nat.not_lt.mp hnot
  apply hfree
  have hs := st.pathGraph_stack_length_isContained hreal hwf
  exact ⟨hs.some.comp (pathInitialCopy hkle)⟩

/-- Counting already-exposed clique edges. -/
theorem choose_card_add_available_le {n r : ℕ} (R : Finset (Fin n))
    (available : Fin r → Edge n) (hinj : Function.Injective available)
    (hno : ∀ i x, x ∈ R → ∀ y, y ∈ R → x ≠ y →
      (available i).1 ≠ s(x, y)) :
    R.card.choose 2 + r ≤ n.choose 2 := by
  classical
  let f : ↥R ↪ Fin n := Function.Embedding.subtype _
  let K : SimpleGraph (Fin n) := (⊤ : SimpleGraph ↥R).map f
  let A : Finset (Sym2 (Fin n)) := K.edgeFinset
  let B : Finset (Sym2 (Fin n)) := Finset.univ.image fun i ↦ (available i).1
  have hcardA : A.card = R.card.choose 2 := by
    calc
      A.card = (⊤ : SimpleGraph ↥R).edgeFinset.card := by
        simp [A, K]
      _ = (Fintype.card ↥R).choose 2 :=
        SimpleGraph.card_edgeFinset_top_eq_card_choose_two
      _ = R.card.choose 2 := by rw [Fintype.card_coe]
  have hcardB : B.card = r := by
    change (Finset.univ.image fun i ↦ (available i).1).card = r
    rw [Finset.card_image_of_injective _
      (fun _ _ h ↦ hinj (Subtype.ext h))]
    simp
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro e heA heB
    obtain ⟨i, _hi, hie⟩ := Finset.mem_image.mp heB
    subst e
    have heA' : (available i).1 ∈
        ((⊤ : SimpleGraph ↥R).edgeFinset.map f.sym2Map) := by
      simpa [A, K, SimpleGraph.edgeFinset_map] using heA
    obtain ⟨e, he, hmap⟩ := Finset.mem_map.mp heA'
    induction e using Sym2.inductionOn with
    | _ x y =>
        have hxy : x ≠ y := by
          intro h
          subst y
          exact (⊤ : SimpleGraph ↥R).not_isDiag_of_mem_edgeFinset he rfl
        apply hno i x.1 x.2 y.1 y.2 (Subtype.val_injective.ne hxy)
        simpa [f] using hmap.symm
  have hsubset : A ∪ B ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset := by
    intro e he
    rcases Finset.mem_union.mp he with heA | heB
    · exact SimpleGraph.edgeFinset_mono le_top heA
    · obtain ⟨i, _hi, rfl⟩ := Finset.mem_image.mp heB
      exact (available i).2
  have hcardUnion : (A ∪ B).card = A.card + B.card :=
    Finset.card_union_of_disjoint hdisj
  calc
    R.card.choose 2 + r = A.card + B.card := by rw [hcardA, hcardB]
    _ = (A ∪ B).card := hcardUnion.symm
    _ ≤ ((⊤ : SimpleGraph (Fin n)).edgeFinset).card := Finset.card_le_card hsubset
    _ = n.choose 2 := by
      simpa using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)

/-- Counting already-exposed edges between two disjoint vertex sets. -/
theorem card_mul_add_available_le {n r : ℕ} (D U : Finset (Fin n))
    (hDU : Disjoint D U) (available : Fin r → Edge n)
    (hinj : Function.Injective available)
    (hno : ∀ i d, d ∈ D → ∀ u, u ∈ U →
      (available i).1 ≠ s(d, u)) :
    D.card * U.card + r ≤ n.choose 2 := by
  classical
  let cross : ↥D × ↥U → Edge n := fun z ↦
    edgeOfNe z.1 z.2 (by
      intro h
      exact Finset.disjoint_left.mp hDU z.1.2 (h ▸ z.2.2))
  have hcross : Function.Injective cross := by
    rintro ⟨d, u⟩ ⟨d', u'⟩ h
    have he : s(d.1, u.1) = s(d'.1, u'.1) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp he with hstraight | hswap
    · apply Prod.ext <;> apply Subtype.ext
      · exact hstraight.1
      · exact hstraight.2
    · exfalso
      exact Finset.disjoint_left.mp hDU d.2 (hswap.1 ▸ u'.2)
  let A : Finset (Edge n) := Finset.univ.image cross
  let B : Finset (Edge n) := Finset.univ.image available
  have hcardA : A.card = D.card * U.card := by
    change (Finset.univ.image cross).card = D.card * U.card
    rw [Finset.card_image_of_injective _ hcross]
    simp
  have hcardB : B.card = r := by
    change (Finset.univ.image available).card = r
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro e heA heB
    obtain ⟨⟨d, u⟩, _hdu, hde⟩ := Finset.mem_image.mp heA
    obtain ⟨i, _hi, hie⟩ := Finset.mem_image.mp heB
    have heq : cross (d, u) = available i := hde.trans hie.symm
    apply hno i d.1 d.2 u.1 u.2
    simpa [cross, edgeOfNe] using (congrArg Subtype.val heq).symm
  have hsubset : A ∪ B ⊆ (Finset.univ : Finset (Edge n)) :=
    Finset.subset_univ _
  have hcardUnion : (A ∪ B).card = A.card + B.card :=
    Finset.card_union_of_disjoint hdisj
  calc
    D.card * U.card + r = A.card + B.card := by rw [hcardA, hcardB]
    _ = (A ∪ B).card := hcardUnion.symm
    _ ≤ (Finset.univ : Finset (Edge n)).card := Finset.card_le_card hsubset
    _ = n.choose 2 := by simpa only [Finset.card_univ] using card_edge n

/-- Canonical enumeration of the possible graph edges. -/
def edgeEquiv (n : ℕ) : Fin (n.choose 2) ≃ Edge n :=
  (((⊤ : SimpleGraph (Fin n)).edgeFinset.equivFinOfCardEq
    (by simpa using
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n))).symm)

def edgeEnumeration (n : ℕ) : Fin (n.choose 2) → Edge n := edgeEquiv n

theorem edgeEnumeration_bijective (n : ℕ) :
    Function.Bijective (edgeEnumeration n) := by
  exact (edgeEquiv n).bijective

/-- The canonical adaptive DFS tree on graphs with vertex set `Fin n`. -/
def canonicalDFSTree (n : ℕ) : AdaptiveTree (n.choose 2) :=
  dfsTree (edgeEnumeration n) (DFSState.initial n)

/-- Interpret the canonical Boolean edge word as a graph. -/
def canonicalGraph (n : ℕ) (bits : Fin (n.choose 2) → Bool) :
    SimpleGraph (Fin n) :=
  graphFromBits fun e ↦ bits ((edgeEquiv n).symm e)

/-- The deterministic information delivered by the first `q` adaptive DFS
queries, under the hypothesis that the graph contains no `k`-vertex path.

The two final alternatives are the two possible DFS regimes.  In the
`fallback` regime DFS has already completed, so every discovered non-root
vertex was paid for by a positive answer.  Otherwise the usual DFS accounting
identity and the exposed `done`--`unseen` cut bound are available. -/
theorem canonicalDFS_certificate {n q k : ℕ} (hq : q ≤ n.choose 2)
    (bits : Fin (n.choose 2) → Bool)
    (hfree : ¬SimpleGraph.pathGraph k ⊑ canonicalGraph n bits) :
    let R := dfsRun hq (edgeEnumeration n) (DFSState.initial n) bits
    let X := prefixWeight
      (AdaptiveTree.answerEquiv (canonicalDFSTree n) bits) q
    R.state.roots.card.choose 2 ≤ q ∧
      R.state.stack.length < k ∧
      ((R.state.fallback = true ∧
          n ≤ X + R.state.roots.card) ∨
        (R.state.fallback = false ∧
          R.state.done.card + R.state.stack.length =
            X + R.state.roots.card ∧
          R.state.done.card + R.state.unseen.card +
              R.state.stack.length = n ∧
          R.state.done.card * R.state.unseen.card ≤ q)) := by
  dsimp only
  let R := dfsRun hq (edgeEnumeration n) (DFSState.initial n) bits
  have hwf : R.state.WellFormed R.available :=
    dfsRun_wellFormed hq
      (DFSState.wellFormed_initial n (n.choose 2) (edgeEnumeration n))
  have hinj : Function.Injective R.available :=
    dfsRun_available_injective hq (edgeEnumeration_bijective n).1
  have hreal : R.state.Realized
      (fun e ↦ bits ((edgeEquiv n).symm e)) := by
    apply dfsRun_realized hq
      (DFSState.realized_initial (fun e ↦ bits ((edgeEquiv n).symm e)))
    intro i
    simp [edgeEnumeration]
  have hrootRaw := choose_card_add_available_le R.state.roots R.available
    hinj hwf.noAvailable_roots
  have havailCard : n.choose 2 - q + q = n.choose 2 :=
    Nat.sub_add_cancel hq
  have hroot : R.state.roots.card.choose 2 ≤ q := by
    omega
  have hstack : R.state.stack.length < k := by
    apply R.state.stack_length_lt_of_path_free hwf.stack_nodup hreal
    simpa [canonicalGraph] using hfree
  refine ⟨hroot, hstack, ?_⟩
  have hX : R.trueCount = prefixWeight
      (AdaptiveTree.answerEquiv (canonicalDFSTree n) bits) q := by
    simpa [R, canonicalDFSTree] using
      dfsRun_trueCount hq (edgeEnumeration n) (DFSState.initial n) bits
  cases hf : R.state.fallback with
  | false =>
      right
      refine ⟨rfl, ?_, hwf.card_partition, ?_⟩
      · have hpos := dfsRun_positiveDFS_eq_of_fallback_false hq
          (edgeEnumeration n) (DFSState.initial n) bits hf
        change R.state.positiveDFS =
          (DFSState.initial n).positiveDFS + R.trueCount at hpos
        calc
          R.state.done.card + R.state.stack.length =
              R.state.positiveDFS + R.state.roots.card := hwf.card_account
          _ = R.trueCount + R.state.roots.card := by
            rw [hpos]
            simp [DFSState.initial]
          _ = prefixWeight
                (AdaptiveTree.answerEquiv (canonicalDFSTree n) bits) q +
              R.state.roots.card := by rw [hX]
      · have hcrossRaw := card_mul_add_available_le R.state.done
          R.state.unseen hwf.disjoint_done_unseen R.available hinj
          hwf.noAvailable_done_unseen
        have hcross : R.state.done.card * R.state.unseen.card ≤ q := by
          omega
        simpa [R] using hcross
  | true =>
      left
      refine ⟨rfl, ?_⟩
      obtain ⟨hdone, hunseen, hstackEmpty⟩ := hwf.fallback_complete hf
      have hpos := dfsRun_positiveDFS_le hq
        (edgeEnumeration n) (DFSState.initial n) bits
      change R.state.positiveDFS ≤
        (DFSState.initial n).positiveDFS + R.trueCount at hpos
      have hacc := hwf.card_account
      rw [hdone, hstackEmpty] at hacc
      simp only [List.length_nil, Nat.add_zero] at hacc
      have hgoal : n ≤ prefixWeight
          (AdaptiveTree.answerEquiv (canonicalDFSTree n) bits) q +
            R.state.roots.card := by
        simp only [DFSState.initial, Nat.zero_add] at hpos
        omega
      simpa [R] using hgoal

/-- A purely numerical corollary of the DFS certificate.  If the number of
positive answers in the adaptive prefix lies in `[lo,hi]`, the root set is
forced below `rootCap`, and the displayed rectangle has more than `q`
edges, then the graph has a `k`-vertex path.  This is the interface used by
the concentration argument. -/
theorem canonicalGraph_hasPath_of_prefix_window
    {n q k lo hi rootCap : ℕ} (hq : q ≤ n.choose 2)
    (hroot : ∀ r : ℕ, r.choose 2 ≤ q → r ≤ rootCap)
    (hfallback : hi + rootCap < n)
    (hrectangle : q < (lo - (k - 1)) * (n - hi - rootCap))
    (bits : Fin (n.choose 2) → Bool)
    (hlo : lo ≤ prefixWeight
      (AdaptiveTree.answerEquiv (canonicalDFSTree n) bits) q)
    (hhi : prefixWeight
      (AdaptiveTree.answerEquiv (canonicalDFSTree n) bits) q ≤ hi) :
    SimpleGraph.pathGraph k ⊑ canonicalGraph n bits := by
  by_contra hfree
  let R := dfsRun hq (edgeEnumeration n) (DFSState.initial n) bits
  let X := prefixWeight
    (AdaptiveTree.answerEquiv (canonicalDFSTree n) bits) q
  have hcert := canonicalDFS_certificate hq bits hfree
  change R.state.roots.card.choose 2 ≤ q ∧
      R.state.stack.length < k ∧
      ((R.state.fallback = true ∧ n ≤ X + R.state.roots.card) ∨
        (R.state.fallback = false ∧
          R.state.done.card + R.state.stack.length =
            X + R.state.roots.card ∧
          R.state.done.card + R.state.unseen.card +
              R.state.stack.length = n ∧
          R.state.done.card * R.state.unseen.card ≤ q)) at hcert
  obtain ⟨hrootChoose, hstack, hcase⟩ := hcert
  change lo ≤ X at hlo
  change X ≤ hi at hhi
  have hrootCap : R.state.roots.card ≤ rootCap := hroot _ hrootChoose
  rcases hcase with hdone | hrunning
  · rcases hdone with ⟨hf, hcomplete⟩
    have : n ≤ hi + rootCap := by omega
    omega
  · rcases hrunning with ⟨hf, haccount, hpartition, hcross⟩
    have hstackLe : R.state.stack.length ≤ k - 1 := by omega
    have hdoneLower : lo - (k - 1) ≤ R.state.done.card := by
      omega
    have hunseenLower : n - hi - rootCap ≤ R.state.unseen.card := by
      omega
    have hmul : (lo - (k - 1)) * (n - hi - rootCap) ≤
        R.state.done.card * R.state.unseen.card :=
      Nat.mul_le_mul hdoneLower hunseenLower
    have hleq := hmul.trans hcross
    omega

end
end

/-! ### Upstream module `ErdosProblems/Erdos636/Pairing.lean` -/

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
# Pairing bounded integer coefficients

A bounded integer population with large centered variance contains many
vertex-disjoint pairs of unequal coefficients.  The quantitative conclusion
is stated without division:

`eta * |S| ≤ 8 * B² * |M|`.

Every pair in `M` has coefficient difference between `1` and `2 * B`.
-/

namespace Erdos636.Pairing

noncomputable section

attribute [local instance] Classical.propDecidable

end

end Erdos636.Pairing

end

/-! ### Upstream module `ErdosProblems/Erdos636/PairEmbeddingAdapter.lean` -/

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
# From unordered matchings to Fourier pair embeddings

The matching lemma used for Erdős problem 636 naturally returns a finite set
of unordered pairs.  The slice Fourier argument instead takes an embedding of
an indexed family of oriented pairs.  This file supplies the lossless adapter:
the index type is the subtype of edges belonging to the matching, and
`Sym2.out` gives each edge an arbitrary but fixed orientation.
-/

namespace Erdos636.PairEmbeddingAdapter

noncomputable section

attribute [local instance] Classical.propDecidable

end

end Erdos636.PairEmbeddingAdapter

end

/-! ### Upstream module `ErdosProblems/Erdos88/Esseen.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
Copyright 2026 The Formal Conjectures Authors.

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
# Erdős Problem 88: Esseen smoothing inequalities

This file formalizes Theorem 4.7 and Lemmas 6.1--6.3 of
Kwan--Sah--Sauermann--Sawhney.  We use the same explicit smoothing kernel as
the paper.  Its frequency-side form is the triangle

`1_[−1,1] * 1_[−1,1]`,

and its physical-side form is `4 * sinc x ^ 2`.  The former is supported on
`[−2,2]`; the latter is nonnegative, is at least one on `[−1,1]`, and is
bounded by `min 4 (4/x²)`, hence by `8/(1+x²)`.

The statements are made for probability measures on `ℝ`.  A random
variable is used by applying them to its push-forward law.  Thus the results
cover both the finite Boolean-cube variables occurring in the graph proof and
the continuous Gaussian comparison variables.
-/

open _root_.Complex _root_.MeasureTheory _root_.Set
namespace Erdos88
namespace Esseen

noncomputable section

/-! ## Finite uniform laws -/

/-- The probability of a closed interval of radius `eps` about `x`. -/
def smallBall (mu : Measure ℝ) (eps x : ℝ) : ℝ :=
  mu.real (Icc (x - eps) (x + eps))

lemma smallBall_le_one (mu : Measure ℝ) [IsProbabilityMeasure mu]
    (eps x : ℝ) : smallBall mu eps x ≤ 1 := by
  exact measureReal_le_one

lemma smallBall_mono_radius (mu : Measure ℝ) [IsFiniteMeasure mu]
    {eps eps' : ℝ} (heps : eps ≤ eps') (x : ℝ) :
    smallBall mu eps x ≤ smallBall mu eps' x := by
  apply measureReal_mono
  · intro y hy
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · finiteness

/-! ### The cell summation behind the relative Esseen inequalities -/

/-! ### The non-uniform cell decomposition for KSSS Lemma 6.2 -/

/-! ### Continuous densities and the local ratio hypothesis for Lemma 6.3 -/

/-! ### The spatial minorant for the reverse Esseen inequality -/

/-! ### The spatial summation and Fourier comparison for KSSS Lemma 6.3 -/

end

end Esseen
end Erdos88

end

/-! ### Upstream module `ErdosProblems/Erdos636/AntiConcentration.lean` -/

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
# Balanced fixed-slice anti-concentration

This file packages the analytic input used in the proof of Erdős problem 636.
A bounded integer coefficient population with linear centered variance first
produces linearly many disjoint unequal pairs, by `Pairing`.  The adapter in
`PairEmbeddingAdapter` turns that matching into the pair embedding expected by
the fixed-slice Fourier estimate.  Esseen's inequality then gives an explicit
point-mass bound of order `1 / sqrt |I|`.

The file deliberately does not import `ErdosProblems.Erdos636`: the main
problem file may therefore import this package without an import cycle.
-/

namespace Erdos636.AntiConcentration

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## Integer-population wrapper -/

end

end Erdos636.AntiConcentration

end

/-! ### Upstream module `ErdosProblems/Erdos88/Concentration.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Finite concentration inequalities for Erdős Problem 88

The results in this file use explicit counting measure.  The main theorem is
the exponential-moment form of McDiarmid's inequality on a finite Boolean
cube, followed by its optimized one-sided Azuma--Hoeffding tail bound.
-/

namespace Erdos88
namespace Concentration

section UniformFinite

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

noncomputable def uniformExpectation (X : Ω → ℝ) : ℝ :=
  (∑ ω, X ω) / Fintype.card Ω

noncomputable def uniformProbability (P : Ω → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter P).card : ℝ) / Fintype.card Ω

lemma uniformProbability_le_one (P : Ω → Prop) :
    uniformProbability P ≤ 1 := by
  classical
  rw [uniformProbability, div_le_one (by exact_mod_cast Fintype.card_pos)]
  exact_mod_cast Finset.card_le_card (Finset.filter_subset P Finset.univ)

lemma uniformProbability_mono {P Q : Ω → Prop}
    (hPQ : ∀ ω, P ω → Q ω) :
    uniformProbability P ≤ uniformProbability Q := by
  classical
  rw [uniformProbability, uniformProbability,
    div_le_div_iff_of_pos_right (by exact_mod_cast Fintype.card_pos :
      (0 : ℝ) < Fintype.card Ω)]
  exact_mod_cast Finset.card_le_card (by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact hPQ ω hω)

omit [Nonempty Ω] in
/-- Counting form of Markov's inequality. -/
lemma counting_markov (g : Ω → ℝ) (c : ℝ) (_hc : 0 < c)
    (hg : ∀ ω, 0 ≤ g ω) :
    ((Finset.univ.filter fun ω => g ω ≥ c).card : ℝ) * c ≤ ∑ ω, g ω := by
  have h := Finset.sum_le_sum fun x (_hx : x ∈ Finset.univ) =>
    show g x ≥ if g x ≥ c then c else 0 by split_ifs <;> linarith [hg x]
  simpa [Finset.sum_ite] using h

end UniformFinite

end Concentration
end Erdos88

/-! ## Conditional Hoeffding bridge

This measure-theoretic lemma is independent of the finite-cube implementation
above.  It converts the bounded, conditionally centered increments of a Doob
martingale into the exact hypothesis expected by Mathlib's Azuma--Hoeffding
theorem. -/

open _root_.MeasureTheory _root_.Real
section
variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsFiniteMeasure μ] {Y : Ω → ℝ} {a : ℝ}

open _root_.ProbabilityTheory in
/-- A bounded, conditionally centered increment is conditionally
sub-Gaussian. -/
lemma _root_.ProbabilityTheory.hasCondSubgaussianMGF_of_abs_le_of_condExp_eq_zero
    (hm : m ≤ mΩ) (hY : Measurable Y)
    (ha : 0 ≤ a) (hbound : ∀ᵐ ω ∂μ, |Y ω| ≤ a)
    (hmean : μ[Y | m] =ᵐ[μ] 0) :
    HasCondSubgaussianMGF m hm Y ((Real.toNNReal a) ^ 2) μ := by
  have hYint : Integrable Y μ :=
    Integrable.of_bound hY.aestronglyMeasurable a (by
      filter_upwards [hbound] with ω hω
      simpa [Real.norm_eq_abs] using hω)
  have hmean_trim : μ[Y | m] =ᵐ[μ.trim hm] 0 :=
    StronglyMeasurable.ae_eq_trim_of_stronglyMeasurable hm
      stronglyMeasurable_condExp (by fun_prop) hmean
  have hkernel_mean := condExp_ae_eq_trim_integral_condExpKernel hm hYint
  have hkernel_bound : ∀ᵐ ω' ∂μ.trim hm,
      ∀ᵐ ω ∂condExpKernel μ m ω', |Y ω| ≤ a := by
    apply Measure.ae_ae_of_ae_comp
    rw [condExpKernel_comp_trim]
    exact hbound
  change Kernel.HasSubgaussianMGF Y ((Real.toNNReal a) ^ 2)
    (condExpKernel μ m) (μ.trim hm)
  refine ⟨?_, ?_⟩
  · rw [condExpKernel_comp_trim]
    intro t
    exact integrable_exp_mul_of_mem_Icc hY.aemeasurable (by
      filter_upwards [hbound] with ω hω
      exact ⟨(abs_le.mp hω).1, (abs_le.mp hω).2⟩)
  · filter_upwards [hkernel_bound, hkernel_mean, hmean_trim] with ω' hb hm' hm0
    have hprob : IsProbabilityMeasure (condExpKernel μ m ω') := by infer_instance
    have hsg : HasSubgaussianMGF Y ((‖a - (-a)‖₊ / 2) ^ 2)
        (condExpKernel μ m ω') :=
      hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
        hY.aemeasurable
        (by
          filter_upwards [hb] with ω hω
          exact ⟨(abs_le.mp hω).1, (abs_le.mp hω).2⟩)
        (hm'.symm.trans hm0)
    have hc : ((‖a - (-a)‖₊ / 2) ^ 2) = (Real.toNNReal a) ^ 2 := by
      rw [sub_neg_eq_add, Real.nnnorm_of_nonneg (add_nonneg ha ha)]
      rw [Real.toNNReal_of_nonneg ha]
      congr 1
      apply NNReal.eq
      simp
    exact hc ▸ hsg.mgf_le

end

end

/-! ### Upstream module `ErdosProblems/Erdos636/CollisionCounting.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
Copyright 2026 The Formal Conjectures Authors.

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
# Collision counting on finite probability spaces

This file records the elementary first-moment argument used in the
profile-selection part of the proof of Erdős Problem 636.  The basic object
is the number of events from a finite family which occur at a point of a
finite uniform probability space.  Its uniform expectation is the sum of
the individual probabilities.  Markov's inequality then simultaneously
controls collision edges and the number of bad indices.
-/

namespace Erdos636
namespace CollisionCounting

variable {Omega : Type*} [Fintype Omega] [Nonempty Omega]

section Collisions

variable {iota kappa : Type*} [LinearOrder iota] [DecidableEq kappa]

/-- The possible (unordered) edges among the indices in `I`, represented by
the increasing orientation. -/
def possibleEdges (I : Finset iota) : Finset (iota × iota) :=
  I.offDiag.filter fun ij ↦ ij.1 < ij.2

end Collisions

end CollisionCounting
end Erdos636

end

/-! ### Upstream module `ErdosProblems/Erdos1028.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
This is a Lean formalization of a solution to Erdős Problem 1028.
https://www.erdosproblems.com/forum/thread/1028

Informal authors:
- Paul Erdős
- Joel Spencer
- ChatGPT

Statement authors:
- Aristotle

Formal authors:
- Aristotle
- Boris Alexeev

URLs:
- https://github.com/plby/lean-proofs/blob/main/ErdosProblems/Erdos1028.md
-/
/-
We have formalized the definition of H(n) and proved that H(n) = Θ(n^(3/2)).
This involved proving Hoeffding's inequality for Rademacher sums, a Paley-Zygmund
consequence for the first absolute moment of Rademacher sums, and relating
bilinear forms to rectangle sums and induced sums.
The main results are `thm_upper` giving the upper bound O(n^(3/2)) and
`thm_lower` giving the lower bound Ω(n^(3/2)), combined in `erdos_1028`.
-/

namespace Erdos1028

attribute [local instance] Classical.propDecidable Classical.decEq

set_option maxHeartbeats 20000000
-- Large generated probability and finite-set proofs exceed the default heartbeat limit.

open _root_.Nat _root_.Real _root_.ENNReal
open _root_.MeasureTheory _root_.ProbabilityTheory
def IsRademacher {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) : Prop :=
  Measurable X ∧ P {ω | X ω = 1} = (1 : ℝ≥0∞) / 2 ∧ P {ω | X ω = -1} = (1 : ℝ≥0∞) / 2

/-
The moment generating function of a Rademacher variable is bounded by $\exp(t^2/2)$.
-/
lemma abs_pow_le_one_add_abs_pow_four (x : ℝ) (k : ℕ) (hk : k ≤ 4) :
    |x|^k ≤ 1 + |x|^4 := by
      interval_cases k <;> norm_num
      · by_cases hx : |x| ≤ 1
        · exact le_add_of_le_of_nonneg hx ( by positivity )
        · nlinarith [ sq_nonneg ( |x|^2 - 1 ) ]
      · cases abs_cases x <;> push_cast [ * ] <;> nlinarith [ sq_nonneg ( x^2 - 1 ) ]
      · nlinarith [ sq_nonneg ( |x|^2 - 1 ), abs_nonneg x ]

/-
If X is measurable and has a finite fourth moment, then its k-th moment is finite for all k <= 4.
-/
lemma integrable_pow_of_integrable_pow_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX_meas : AEStronglyMeasurable X P) (hX4 : Integrable (fun ω => (X ω) ^ 4) P) (k : ℕ) (hk : k ≤ 4) :
    Integrable (fun ω => (X ω) ^ k) P := by
      interval_cases k <;> norm_num at *
      · refine MeasureTheory.Integrable.mono' (g := fun ω => 1 + |X ω ^ 4|) ?_ ?_ ?_
        exacts [ by exact MeasureTheory.Integrable.add ( MeasureTheory.integrable_const _ ) ( hX4.norm ), hX_meas, Filter.Eventually.of_forall fun ω => by simpa using abs_pow_le_one_add_abs_pow_four ( X ω ) 1 ( by norm_num ) ]
      · refine MeasureTheory.Integrable.mono' (g := fun ω => X ω ^ 4 + 1) ?_ ?_ ?_
        exacts [ by exact MeasureTheory.Integrable.add hX4 ( MeasureTheory.integrable_const _ ), by exact hX_meas.pow 2, Filter.Eventually.of_forall fun ω => by simpa using by nlinarith [ sq_nonneg ( X ω ^ 2 - 1 ) ] ]
      · refine MeasureTheory.Integrable.mono' (g := fun ω => X ω ^ 4 + 1) ?_ ?_ ?_
        exacts [ hX4.add ( MeasureTheory.integrable_const _ ), hX_meas.pow 3, Filter.Eventually.of_forall fun ω => abs_le.mpr ⟨ by nlinarith only [ sq_nonneg ( X ω ^ 2 - 1 ), sq_nonneg ( X ω ^ 2 ) ], by nlinarith only [ sq_nonneg ( X ω ^ 2 - 1 ), sq_nonneg ( X ω ^ 2 ) ] ⟩ ]
      · exact hX4

/-
If X and Y are independent, Y has mean 0, then E[X^3 Y] = 0.
-/
lemma expectation_pow_three_mul_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ}
    (h_indep : IndepFun X Y P)
    (hX_meas : AEStronglyMeasurable X P)
    (hY_meas : AEStronglyMeasurable Y P)
    (hY_mean_zero : ∫ ω, Y ω ∂P = 0) :
    ∫ ω, (X ω)^3 * Y ω ∂P = 0 := by
      have h_indep_X3Y : ∫ ω, X ω ^ 3 * Y ω ∂P = (∫ ω, X ω ^ 3 ∂P) * (∫ ω, Y ω ∂P) := by
        apply_rules [ IndepFun.integral_mul_eq_mul_integral ]
        · exact h_indep.comp ( measurable_id.pow_const 3 ) measurable_id
        · exact hX_meas.pow 3
      aesop

/-
If X and Y are independent, then E[X^2 Y^2] = E[X^2] E[Y^2].
-/
lemma expectation_sq_mul_sq_eq_mul_expectation_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ}
    (h_indep : IndepFun X Y P)
    (hX_meas : AEStronglyMeasurable X P)
    (hY_meas : AEStronglyMeasurable Y P) :
    ∫ ω, (X ω)^2 * (Y ω)^2 ∂P = (∫ ω, (X ω)^2 ∂P) * (∫ ω, (Y ω)^2 ∂P) := by
      apply_rules [ ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral ]
      · exact h_indep.comp ( measurable_id'.pow_const 2 ) ( measurable_id'.pow_const 2 )
      · convert hX_meas.mul hX_meas using 1
        ext ω
        simp [pow_two]
      · convert hY_meas.mul hY_meas using 1
        ext ω
        simp [pow_two]

/-
Properties of Rademacher variables: integrability and moments.
-/
end Erdos1028

end

/-! ### Upstream module `ErdosProblems/Erdos88/Invariance.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0 mathlib v4.33.0 -/

/-!
# The quadratic Lindeberg replacement estimate

This file formalizes the degree-two instance of the
Mossel--O'Donnell--Oleszkiewicz invariance estimate used in Section 11 of
Kwan--Sah--Sauermann--Sawhney.  Pair coefficients are stored only once: the
entry `pair i j` is used when `i < j`.  Thus `influence q i` is exactly the
sum of the squares of the coefficients of the multilinear monomials which
contain `i`.
-/

open _root_.MeasureTheory _root_.ProbabilityTheory

namespace Erdos88
namespace Invariance

namespace QuadraticCoeffs

/-! ## Coordinate decomposition -/
end QuadraticCoeffs

/-- The standard real Gaussian law. -/
noncomputable abbrev standardGaussian : Measure ℝ := gaussianReal 0 1

/-- Product measure of `n` independent standard Gaussians. -/
noncomputable def gaussianProductMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ ↦ standardGaussian

noncomputable instance (n : ℕ) : IsProbabilityMeasure (gaussianProductMeasure n) := by
  dsimp [gaussianProductMeasure]
  infer_instance

/-! ## Finite and product Rademacher expectations -/
lemma uniformOfFintype_toMeasure_eq_uniformOn_univ
    (A : Type*) [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] :
    (PMF.uniformOfFintype A).toMeasure =
      ProbabilityTheory.uniformOn (Set.univ : Set A) := by
  apply Measure.ext_of_singleton
  intro a
  rw [PMF.toMeasure_uniformOfFintype_apply {a} (measurableSet_singleton a)]
  simp [ProbabilityTheory.uniformOn_univ]

/-! ## The hybrid replacement chain -/
/-- Fourth moment of an independent centered increment.  This is the
algebraic induction step behind the degree-one `2→4` estimate. -/
lemma integral_add_pow_four_centered
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : AEStronglyMeasurable X P) (hY : AEStronglyMeasurable Y P)
    (hX4 : Integrable (fun ω ↦ X ω ^ 4) P)
    (hY4 : Integrable (fun ω ↦ Y ω ^ 4) P) {v w : ℝ}
    (hY1 : ∫ ω, Y ω ∂P = 0) (hY2 : ∫ ω, Y ω ^ 2 ∂P = v)
    (hY3 : ∫ ω, Y ω ^ 3 ∂P = 0) (hY4m : ∫ ω, Y ω ^ 4 ∂P = w) :
    ∫ ω, (X ω + Y ω) ^ 4 ∂P =
      (∫ ω, X ω ^ 4 ∂P) + 6 * v * (∫ ω, X ω ^ 2 ∂P) + w := by
  have h31 : Integrable (fun ω ↦ X ω ^ 3 * Y ω) P := by
    refine Integrable.mono' (hX4.add hY4) (hX.pow 3 |>.mul hY) ?_
    exact Filter.Eventually.of_forall fun ω ↦ by
      simp only [Pi.add_apply]
      have hp : 0 ≤ (X ω - Y ω) ^ 2 *
          (2 * X ω ^ 2 + (X ω + Y ω) ^ 2) := by positivity
      have hm : 0 ≤ (X ω + Y ω) ^ 2 *
          (2 * X ω ^ 2 + (X ω - Y ω) ^ 2) := by positivity
      exact abs_le.mpr ⟨by
        nlinarith [hp, hm, sq_nonneg (X ω ^ 2), sq_nonneg (Y ω ^ 2)], by
        nlinarith [hp, hm, sq_nonneg (X ω ^ 2), sq_nonneg (Y ω ^ 2)]⟩
  have h22 : Integrable (fun ω ↦ X ω ^ 2 * Y ω ^ 2) P := by
    refine Integrable.mono' (hX4.add hY4) (hX.pow 2 |>.mul (hY.pow 2)) ?_
    exact Filter.Eventually.of_forall fun ω ↦ by
      simp only [Pi.add_apply]
      exact abs_le.mpr ⟨by
        nlinarith [sq_nonneg (X ω ^ 2), sq_nonneg (Y ω ^ 2),
          sq_nonneg (X ω * Y ω)], by
        nlinarith [sq_nonneg (X ω ^ 2 - Y ω ^ 2)]⟩
  have h13 : Integrable (fun ω ↦ X ω * Y ω ^ 3) P := by
    refine Integrable.mono' (hX4.add hY4) (hX.mul (hY.pow 3)) ?_
    exact Filter.Eventually.of_forall fun ω ↦ by
      simp only [Pi.add_apply]
      have hp : 0 ≤ (Y ω - X ω) ^ 2 *
          (2 * Y ω ^ 2 + (Y ω + X ω) ^ 2) := by positivity
      have hm : 0 ≤ (Y ω + X ω) ^ 2 *
          (2 * Y ω ^ 2 + (Y ω - X ω) ^ 2) := by positivity
      exact abs_le.mpr ⟨by
        nlinarith [hp, hm, sq_nonneg (X ω ^ 2), sq_nonneg (Y ω ^ 2)], by
        nlinarith [hp, hm, sq_nonneg (X ω ^ 2), sq_nonneg (Y ω ^ 2)]⟩
  have hexpand :
      ∫ ω, (X ω + Y ω) ^ 4 ∂P =
        (∫ ω, X ω ^ 4 ∂P) + 4 * (∫ ω, X ω ^ 3 * Y ω ∂P) +
          6 * (∫ ω, X ω ^ 2 * Y ω ^ 2 ∂P) +
          4 * (∫ ω, X ω * Y ω ^ 3 ∂P) + ∫ ω, Y ω ^ 4 ∂P := by
    have hi1 : (∫ ω, X ω ^ 4 + 4 * (X ω ^ 3 * Y ω) ∂P) =
        (∫ ω, X ω ^ 4 ∂P) + ∫ ω, 4 * (X ω ^ 3 * Y ω) ∂P := by
      simpa only [Pi.add_apply] using integral_add hX4 (h31.const_mul 4)
    have hi2 :
        (∫ ω, (X ω ^ 4 + 4 * (X ω ^ 3 * Y ω)) +
          6 * (X ω ^ 2 * Y ω ^ 2) ∂P) =
        (∫ ω, X ω ^ 4 + 4 * (X ω ^ 3 * Y ω) ∂P) +
          ∫ ω, 6 * (X ω ^ 2 * Y ω ^ 2) ∂P := by
      simpa only [Pi.add_apply] using
        integral_add (hX4.add (h31.const_mul 4)) (h22.const_mul 6)
    have hi3 :
        (∫ ω, ((X ω ^ 4 + 4 * (X ω ^ 3 * Y ω)) +
          6 * (X ω ^ 2 * Y ω ^ 2)) + 4 * (X ω * Y ω ^ 3) ∂P) =
        (∫ ω, (X ω ^ 4 + 4 * (X ω ^ 3 * Y ω)) +
          6 * (X ω ^ 2 * Y ω ^ 2) ∂P) +
          ∫ ω, 4 * (X ω * Y ω ^ 3) ∂P := by
      simpa only [Pi.add_apply] using
        integral_add ((hX4.add (h31.const_mul 4)).add (h22.const_mul 6))
          (h13.const_mul 4)
    have hi4 :
        (∫ ω, (((X ω ^ 4 + 4 * (X ω ^ 3 * Y ω)) +
          6 * (X ω ^ 2 * Y ω ^ 2)) + 4 * (X ω * Y ω ^ 3)) + Y ω ^ 4 ∂P) =
        (∫ ω, ((X ω ^ 4 + 4 * (X ω ^ 3 * Y ω)) +
          6 * (X ω ^ 2 * Y ω ^ 2)) + 4 * (X ω * Y ω ^ 3) ∂P) +
          ∫ ω, Y ω ^ 4 ∂P := by
      simpa only [Pi.add_apply] using
        integral_add (((hX4.add (h31.const_mul 4)).add (h22.const_mul 6)).add
          (h13.const_mul 4)) hY4
    calc
      (∫ ω, (X ω + Y ω) ^ 4 ∂P) =
          ∫ ω, (((X ω ^ 4 + 4 * (X ω ^ 3 * Y ω)) +
            6 * (X ω ^ 2 * Y ω ^ 2)) + 4 * (X ω * Y ω ^ 3)) +
            Y ω ^ 4 ∂P := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun ω ↦ by ring
      _ = _ := by
        rw [hi4, hi3, hi2, hi1, integral_const_mul, integral_const_mul,
          integral_const_mul]
  rw [hexpand]
  have h31z := Erdos1028.expectation_pow_three_mul_eq_zero hXY hX hY hY1
  have h13z : ∫ ω, X ω * Y ω ^ 3 ∂P = 0 := by
    have hind : IndepFun X (fun ω ↦ Y ω ^ 3) P :=
      hXY.comp measurable_id (measurable_id.pow_const 3)
    have hfac := hind.integral_mul_eq_mul_integral hX (hY.pow 3)
    have hfac' : (∫ ω, X ω * Y ω ^ 3 ∂P) =
        (∫ ω, X ω ∂P) * ∫ ω, Y ω ^ 3 ∂P := by
      simpa only [Pi.mul_apply] using hfac
    rw [hfac', hY3, mul_zero]
  have h22f := Erdos1028.expectation_sq_mul_sq_eq_mul_expectation_sq hXY hX hY
  rw [h31z, h13z, h22f, hY2, hY4m]
  ring

/-- Exact second moment after adjoining an independent centered increment. -/
lemma integral_add_sq_centered
    {Omega : Type*} [MeasurableSpace Omega] {P : Measure Omega} [IsProbabilityMeasure P]
    {X Y : Omega → ℝ} (hXY : IndepFun X Y P)
    (hX : AEStronglyMeasurable X P) (hY : AEStronglyMeasurable Y P)
    (hX4 : Integrable (fun w ↦ X w ^ 4) P)
    (hY4 : Integrable (fun w ↦ Y w ^ 4) P) {v : ℝ}
    (hY1 : ∫ w, Y w ∂P = 0) (hY2 : ∫ w, Y w ^ 2 ∂P = v) :
    ∫ w, (X w + Y w) ^ 2 ∂P = (∫ w, X w ^ 2 ∂P) + v := by
  have hX2 := Erdos1028.integrable_pow_of_integrable_pow_four hX hX4 2 (by norm_num)
  have hY2i := Erdos1028.integrable_pow_of_integrable_pow_four hY hY4 2 (by norm_num)
  have hXYi : Integrable (fun w ↦ X w * Y w) P := by
    refine Integrable.mono' (hX2.add hY2i) (hX.mul hY) ?_
    exact Filter.Eventually.of_forall fun w ↦ by
      simp only [Pi.add_apply]
      have h := two_mul_le_add_sq |X w| |Y w|
      have hx : |X w| ^ 2 = X w ^ 2 := sq_abs _
      have hy : |Y w| ^ 2 = Y w ^ 2 := sq_abs _
      rw [hx, hy] at h
      calc
        ‖X w * Y w‖ = |X w| * |Y w| := by
          rw [Real.norm_eq_abs, abs_mul]
        _ ≤ X w ^ 2 + Y w ^ 2 := by
          nlinarith [h, abs_nonneg (X w), abs_nonneg (Y w)]
  have hfac0 := hXY.integral_mul_eq_mul_integral hX hY
  have hfac : (∫ w, X w * Y w ∂P) = (∫ w, X w ∂P) * ∫ w, Y w ∂P := by
    simpa only [Pi.mul_apply] using hfac0
  have hi1 : (∫ w, X w ^ 2 + 2 * (X w * Y w) ∂P) =
      (∫ w, X w ^ 2 ∂P) + ∫ w, 2 * (X w * Y w) ∂P := by
    simpa only [Pi.add_apply] using integral_add hX2 (hXYi.const_mul 2)
  have hi2 : (∫ w, (X w ^ 2 + 2 * (X w * Y w)) + Y w ^ 2 ∂P) =
      (∫ w, X w ^ 2 + 2 * (X w * Y w) ∂P) + ∫ w, Y w ^ 2 ∂P := by
    simpa only [Pi.add_apply] using integral_add (hX2.add (hXYi.const_mul 2)) hY2i
  calc
    (∫ w, (X w + Y w) ^ 2 ∂P) =
        ∫ w, (X w ^ 2 + 2 * (X w * Y w)) + Y w ^ 2 ∂P := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun w ↦ by ring
    _ = _ := by
      rw [hi2, hi1, integral_const_mul, hfac, hY1, mul_zero, mul_zero, hY2]
      ring

/-- First four moment assumptions used for one coordinate in a mixed
Rademacher/Gaussian linear form. -/
structure HasReplacementMoments
    {Omega : Type*} [MeasurableSpace Omega]
    (P : Measure Omega) (X : Omega → ℝ) (variance : ℝ) : Prop where
  measurable : Measurable X
  integrable_fourth : Integrable (fun w ↦ X w ^ 4) P
  first : ∫ w, X w ∂P = 0
  second : ∫ w, X w ^ 2 ∂P = variance
  third : ∫ w, X w ^ 3 ∂P = 0
  fourth_le : ∫ w, X w ^ 4 ∂P ≤ 3 * variance ^ 2

lemma integrable_add_pow_four
    {Omega : Type*} [MeasurableSpace Omega] {P : Measure Omega} {X Y : Omega → ℝ}
    (hX : AEStronglyMeasurable X P) (hY : AEStronglyMeasurable Y P)
    (hX4 : Integrable (fun w ↦ X w ^ 4) P)
    (hY4 : Integrable (fun w ↦ Y w ^ 4) P) :
    Integrable (fun w ↦ (X w + Y w) ^ 4) P := by
  refine Integrable.mono' ((hX4.add hY4).const_mul 8) ((hX.add hY).pow 4) ?_
  exact Filter.Eventually.of_forall fun w ↦ by
    simp only [Pi.add_apply, Real.norm_eq_abs]
    have hab : |X w + Y w| ≤ |X w| + |Y w| := abs_add_le _ _
    have hpow : |X w + Y w| ^ 4 ≤ (|X w| + |Y w|) ^ 4 := by
      exact pow_le_pow_left₀ (abs_nonneg _) hab 4
    have hpoly : (|X w| + |Y w|) ^ 4 ≤
        8 * (|X w| ^ 4 + |Y w| ^ 4) := by
      have hp : 0 ≤ (|X w| - |Y w|) ^ 2 *
          ((|X w| - |Y w|) ^ 2 + 6 * (|X w| + |Y w|) ^ 2) := by positivity
      nlinarith
    have hXabs : |X w| ^ 4 = X w ^ 4 := by
      rw [← abs_pow, abs_of_nonneg] ; positivity
    have hYabs : |Y w| ^ 4 = Y w ^ 4 := by
      rw [← abs_pow, abs_of_nonneg] ; positivity
    rw [abs_pow]
    calc
      |X w + Y w| ^ 4 ≤ 8 * (|X w| ^ 4 + |Y w| ^ 4) := hpow.trans hpoly
      _ = 8 * (X w ^ 4 + Y w ^ 4) := by rw [hXabs, hYabs]

lemma HasReplacementMoments.const_mul
    {Omega : Type*} [MeasurableSpace Omega] {P : Measure Omega} {X : Omega → ℝ}
    {v : ℝ} (hX : HasReplacementMoments P X v) (a : ℝ) :
    HasReplacementMoments P (fun w ↦ a * X w) (a ^ 2 * v) where
  measurable := hX.measurable.const_mul _
  integrable_fourth := by
    convert hX.integrable_fourth.const_mul (a ^ 4) using 1 ; funext w ; ring
  first := by rw [integral_const_mul, hX.first, mul_zero]
  second := by
    simp_rw [show ∀ w, (a * X w) ^ 2 = a ^ 2 * X w ^ 2 by intro; ring]
    rw [integral_const_mul, hX.second]
  third := by
    simp_rw [show ∀ w, (a * X w) ^ 3 = a ^ 3 * X w ^ 3 by intro; ring]
    rw [integral_const_mul, hX.third, mul_zero]
  fourth_le := by
    simp_rw [show ∀ w, (a * X w) ^ 4 = a ^ 4 * X w ^ 4 by intro; ring]
    rw [integral_const_mul]
    calc
      a ^ 4 * (∫ w, X w ^ 4 ∂P) ≤ a ^ 4 * (3 * v ^ 2) :=
        mul_le_mul_of_nonneg_left hX.fourth_le (by positivity)
      _ = 3 * (a ^ 2 * v) ^ 2 := by ring

/-- Sharp `2 -> 4` estimate for an affine linear form in independent
coordinates whose first four moments are Gaussian-dominated. -/
theorem affineLinear_fourthMoment_le
    {Omega I : Type*} [MeasurableSpace Omega] [Finite I]
    {P : Measure Omega} [IsProbabilityMeasure P] (xi : I → Omega → ℝ)
    (hindep : iIndepFun xi P) (hmom : ∀ i, HasReplacementMoments P (xi i) 1)
    (b : ℝ) (a : I → ℝ) (s : Finset I) :
    ∫ w, (b + ∑ i ∈ s, a i * xi i w) ^ 4 ∂P ≤
      3 * (b ^ 2 + ∑ i ∈ s, a i ^ 2) ^ 2 := by
  classical
  let : Fintype I := Fintype.ofFinite I
  have hall : ∀ u : Finset I,
      Integrable (fun w ↦ (b + ∑ i ∈ u, a i * xi i w) ^ 4) P ∧
      (∫ w, (b + ∑ i ∈ u, a i * xi i w) ^ 2 ∂P) =
        b ^ 2 + ∑ i ∈ u, a i ^ 2 ∧
      (∫ w, (b + ∑ i ∈ u, a i * xi i w) ^ 4 ∂P) ≤
        3 * (b ^ 2 + ∑ i ∈ u, a i ^ 2) ^ 2 := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
        constructor
        · simp
        constructor <;> simp
        nlinarith [sq_nonneg (b ^ 2)]
    | @insert i u hi ihu =>
        let X : Omega → ℝ := fun w ↦ b + ∑ j ∈ u, a j * xi j w
        let Y : Omega → ℝ := fun w ↦ a i * xi i w
        have hscaled : iIndepFun (fun j w ↦ a j * xi j w) P := by
          simpa [Function.comp_def] using
            hindep.comp (fun j x ↦ a j * x) (fun _ ↦ by fun_prop)
        have hscaled_meas : ∀ j, Measurable (fun w ↦ a j * xi j w) :=
          fun j ↦ (hmom j).measurable.const_mul _
        have hbase := hscaled.indepFun_finsetSum_of_notMem hscaled_meas hi
        have hXY : IndepFun X Y P := by
          have hc := hbase.comp
            (show Measurable (fun x : ℝ ↦ b + x) by fun_prop)
            (show Measurable (fun x : ℝ ↦ x) by fun_prop)
          simpa only [X, Y, Function.comp_def, Pi.add_apply, Finset.sum_apply] using hc
        have hXm : AEStronglyMeasurable X P := by
          exact (measurable_const.add
            (Finset.measurable_sum u fun j _ ↦ hscaled_meas j)).aestronglyMeasurable
        have hYm : AEStronglyMeasurable Y P :=
          ((hmom i).measurable.const_mul _).aestronglyMeasurable
        have hYi : HasReplacementMoments P Y (a i ^ 2) := by
          simpa [Y] using (hmom i).const_mul (a i)
        rcases ihu with ⟨hX4, hX2, hX4le⟩
        have hXY4 : Integrable (fun w ↦ (X w + Y w) ^ 4) P :=
          integrable_add_pow_four hXm hYm hX4 hYi.integrable_fourth
        have hsecond : ∫ w, (X w + Y w) ^ 2 ∂P =
            (b ^ 2 + ∑ j ∈ u, a j ^ 2) + a i ^ 2 := by
          rw [integral_add_sq_centered hXY hXm hYm hX4 hYi.integrable_fourth
            hYi.first hYi.second, hX2]
        have hfourth_eq : ∫ w, (X w + Y w) ^ 4 ∂P =
            (∫ w, X w ^ 4 ∂P) +
              6 * a i ^ 2 * (∫ w, X w ^ 2 ∂P) + ∫ w, Y w ^ 4 ∂P := by
          exact integral_add_pow_four_centered hXY hXm hYm hX4 hYi.integrable_fourth
            hYi.first hYi.second hYi.third rfl
        have hfourth : ∫ w, (X w + Y w) ^ 4 ∂P ≤
            3 * ((b ^ 2 + ∑ j ∈ u, a j ^ 2) + a i ^ 2) ^ 2 := by
          rw [hfourth_eq, hX2]
          calc
            (∫ w, X w ^ 4 ∂P) + 6 * a i ^ 2 *
                (b ^ 2 + ∑ j ∈ u, a j ^ 2) + ∫ w, Y w ^ 4 ∂P ≤
              3 * (b ^ 2 + ∑ j ∈ u, a j ^ 2) ^ 2 +
                6 * a i ^ 2 * (b ^ 2 + ∑ j ∈ u, a j ^ 2) +
                3 * (a i ^ 2) ^ 2 := by
              gcongr
              · exact hYi.fourth_le
            _ = 3 * ((b ^ 2 + ∑ j ∈ u, a j ^ 2) + a i ^ 2) ^ 2 := by ring
        constructor
        · simpa [X, Y, Finset.sum_insert hi, add_assoc, add_left_comm, add_comm] using hXY4
        constructor
        · simpa [X, Y, Finset.sum_insert hi, add_assoc, add_left_comm, add_comm] using hsecond
        · simpa [X, Y, Finset.sum_insert hi, add_assoc, add_left_comm, add_comm] using hfourth
  exact (hall s).2.2

end Invariance
end Erdos88

end

/-! ### Upstream module `Util/Ramsey.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Finite Ramsey theory utilities

This file contains the finite two-color Ramsey definitions and elementary bounds shared by
multiple developments.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos202.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
This is a Lean formalization of a solution to Erdős Problem 202.
https://www.erdosproblems.com/forum/thread/202

Informal authors:
- GPT-5.4 Pro
- Boon Suan Ho

Formal authors:
- Claude
- Pawan Sasanka Ammanamanchi

URLs:
- https://www.erdosproblems.com/forum/thread/202#post-6456
- https://boonsuan.github.io/erdos202.pdf
- https://github.com/Shashi456/erdos-formalizations/blob/main/Erdos/P202/Proof.lean
- https://raw.githubusercontent.com/Shashi456/erdos-formalizations/refs/heads/main/Erdos/P202/Proof.lean
-/
/-
**STANDALONE FLAT BUNDLE** of Erdős Problem #202.

Generated from the modular files under `Erdos/P202` and intended as
a one-file proof snapshot: one `import Mathlib`, no project-local imports.

Trust boundary, verified at the bottom with `#print axioms`:
  Mathlib/Lean core only (`propext`, `Classical.choice`, `Quot.sound`).
-/

set_option autoImplicit false

/-! =============================================================
    Section from: Erdos/P202/P202Basic.lean
    ============================================================= -/

/-
Erdős Problem 202 — Statement layer.

Defines residue classes, admissible families, the extremal function `f(N)`,
the BFV scale `L(α, N) = exp(α · sqrt(log N · log log N))`, and the sharp
asymptotic predicate `HasErdos202Asymptotic`.

Reference: PDF in `docs/`. BFV (de la Bretèche–Ford–Vandehey) for the
unconditional bounds; spread-core variant for the matching upper bound
`f(N) = N · L(-(1+o(1)), N)`. This file formalizes the sharp asymptotic
for Erdős Problem 202 (PDF Theorem 1.1).  The integral / partial-summation
corollary about Erdős Problem 1190 (PDF Corollary 1.2) is formalized as
`Erdos202.erdos1190_main` in `Erdos/P1190/Proof.lean`.
-/

namespace Erdos202

/-! ## §1 Residue classes and admissibility -/

/-! ## §2 The BFV scale -/

/-! ## §3 The sharp asymptotic -/

/-! ## §4 The non-coprime gcd criterion (foundational lemma) -/

end Erdos202

/-! =============================================================
    Section from: Erdos/P202/P202Arithmetic.lean
    ============================================================= -/

/-
Erdős Problem 202 — Arithmetic layer.

Project-local definitions of `omega`, `rad`, `h(n) = ∏ p^{vₚ(n)} factors`,
and the exact prime-power block `exactBlock C q = ∏_{p ∈ C} p^{vₚ(q)}`.

All built on top of `Nat.factorization` to avoid drift between
`Nat.primeFactorsList`, `padicValNat`, and `multiplicity`.
-/

namespace Erdos202

/-! ## Basic API -/

end Erdos202

/-! =============================================================
    Section from: Erdos/P202/SpreadDefs.lean
    ============================================================= -/

/-
Erdős Problem 202 — Spread / dense-core layer, definitions.

Bare definitions only: `UniformFamily`, `SpreadFamily`,
`PairwiseDisjointMembers`. Split out from `SpreadCore.lean` so the
ParkPham layer can use these definitions without importing the
spread-disjointness theorem (which would create an import cycle with
`SpreadCore.lean` and the ParkPham proof).
-/

/-! =============================================================
    Section from: Erdos/P202/ParkPham/BooleanFamilies.lean
    ============================================================= -/

/-
Erdős Problem 202 — Park–Pham layer, Stage 1.

Finite Boolean families, upper closures, increasing predicate, minimal
members, and the `ell(U)` complexity bound used by the Park–Pham
expectation-threshold theorem.

All definitions live over a finite ground universe `X : Finset α`. We
avoid any general measure theory; subsets of `X` are represented as
`Finset α` filtered by `S ⊆ X`.
-/

/-! =============================================================
    Section from: Erdos/P202/ParkPham/ProductMeasure.lean
    ============================================================= -/

/-
Erdős Problem 202 — Park–Pham layer, Stage 2.

Finite Bernoulli product measure on subsets of a finite universe `X`,
expressed as a finite sum (no `MeasureTheory`). Used by the expectation-
threshold theorem and the random-partition argument downstream.
-/

namespace Erdos202
namespace ParkPham

/-! ## Marginal at a fixed subset

If `U = upClosureIn X {T₀}` (the upper closure of a single set), then
`muP X U p = p^|T₀|`. This is the "probability that random subset at
density `p` contains `T₀`" identity used by the random-partition argument.
-/

/-! ## Conditioning on one coordinate -/

end ParkPham
end Erdos202

/-! =============================================================
    Section from: Erdos/P202/ParkPham/Smallness.lean
    ============================================================= -/

/-
Erdős Problem 202 — Park–Pham layer, Stage 3.

The `p`-small predicate underlying the Kahn–Kalai expectation threshold:
a family `U` is `p`-small if some "cover" `G` (a finite family whose
upper closure contains `U`) has total `p`-weight at most `1/2`.

`qSmallUpper X U q` asserts that `U` is NOT `p`-small for any `p > q`,
i.e. the threshold lies in `[0, q]`. This is the form consumed by the
Park–Pham theorem in `Threshold.lean`.
-/

/-! =============================================================
    Section from: Erdos/P202/ParkPham/Fragments.lean
    ============================================================= -/

/-
Erdos Problem 202 — Park–Pham layer, fragment infrastructure.

This file starts the source-aligned formalization of the Park--Pham /
Kahn--Kalai expectation-threshold proof.  The "simple proof" route of
Park--Vondrak works with fragments

  F(H, W) = {S \ W | S in H}

and their inclusion-minimal members, then splits those minimal fragments into
large and small parts at a cardinality cutoff.  The deep probabilistic cost
lemma is not proved here; this file only provides the finite set-system
bookkeeping needed to state it cleanly.
-/

/-! =============================================================
    Section from: Erdos/P202/ParkPham/Cost.lean
    ============================================================= -/

/-
Erdos Problem 202 — Park–Pham layer, finite cover cost.

The Park--Pham/Park--Vondrak proofs use the cost of a family: the minimum
`p`-weight of a cover.  The existing `pSmall` predicate only needs existence
of a cover of weight at most `1/2`; this file packages the corresponding
finite minimum over covers supported on the ground set `X`.
-/

/-! =============================================================
    Section from: Erdos/P202/ParkPham/FragmentCost.lean
    ============================================================= -/

/-
Erdos Problem 202 — Park–Pham layer, fragment cost bookkeeping.

This file connects the fragment infrastructure to the finite cover-cost API.
The key local step in the Park--Vondrak proof is that minimal fragments split
into small and large parts, and cost subadditivity gives

  cost(H) <= cost(S_m(F*(H,W))) + cost(L_m(F*(H,W))).

No probabilistic estimate is used here.
-/

/-! =============================================================
    Section from: Erdos/P202/ParkPham/FragmentIteration.lean
    ============================================================= -/

/-
Erdos Problem 202 — Park–Pham layer, fragment iteration bookkeeping.

This file packages the deterministic Park--Vondrak iteration skeleton.  It
does not prove the probabilistic large-fragment estimate; it only proves that
if the accumulated large-fragment cost losses are strictly smaller than the
initial cover cost, then the final cutoff-`1` small-fragment step forces an
original generator to be contained in the union of the exposed sets.
-/

/-! =============================================================
    Section from: Erdos/P202/ParkPham/Threshold.lean
    ============================================================= -/

/-
Erdős Problem 202 — Park–Pham layer, Stage 4.

# Status

This file formalizes the Park–Pham / Kahn–Kalai expectation-threshold package
used by the spread-disjointness layer.  The finite Boolean-family reductions,
fragment-cost iteration, and scalar snoc budget schedule are all proved in
`ParkPham/`; the exported theorem below has no project-level assumption
dependency.

# Classical content

The Kahn–Kalai expectation-threshold conjecture, proved by Jinyoung Park
and Huy Tuan Pham in 2022 (arXiv:2203.17207), states roughly:

  For every increasing family `U` on a finite ground set `X`, the actual
  threshold `p_c(U)` differs from the expectation threshold `q(U)` by at
  most a logarithmic factor:
        `p_c(U) ≤ C · q(U) · log(ℓ(U))`
  for an absolute constant `C` and a complexity parameter
  `ℓ(U) := max(2, max cardinality of minimal members of U)`.

In the finite form below we phrase the conclusion as: if `q` is an upper
bound on the expectation threshold (in the sense of `qSmallUpper`), then
at density `p = C · q · log(ℓ(U))` the product measure `muP X U p` is at
least `1/2`.

# Shape decision

The deep input is stated as an existential package at the exact threshold
`p = C_KK q log ell`, in the genuinely subcritical case `p < 1`.
The endpoint case `p = 1` is elementary and is proved below, using
`muP_one_of_nonempty_increasing`.  The "any larger `p`" downstream interface is
then derived using the finite density-monotonicity theorem `muP_mono_density`.

# Formalization status

The final scalar schedule uses constant block length `64` and power-of-two
cutoffs of length `Nat.log 2 m + 1`, reducing the recursive snoc budget to the
finite geometric bound `∑ (1/16)^(2^j) < 1/4`.
-/

/-! =============================================================
    Section from: Erdos/P202/ParkPham/ParkPhamTheorem.lean
    ============================================================= -/

/-
Erdős Problem 202 — Park–Pham layer, Stage 5.

Consequences of the Park–Pham threshold theorem for spread families:

1. `pSmall_mono_density`: `pSmall` decreases monotonically as `p` decreases.
2. `qSmallUpper_of_not_pSmall`: lifting `¬ pSmall at p₀` to
   `qSmallUpper X U p₀`.
3. `not_pSmall_of_spread`: the counting argument showing that the upper
   closure of a `κ`-spread family is not `p`-small at `p = κ⁻¹`. **Proved.**
4. `mu_at_partition_density_ge_half`: chains (3), (2), and
   `park_pham_threshold` to get `muP ≥ 1/2` at density `1/(2r)` when
   `κ ≥ Csp · r · log(ek)`. **Proved against the threshold package.**
-/

namespace Erdos202
namespace ParkPham

/-! ## Counting argument: spread families are not small -/

/-! ## Main consequence: muP ≥ 1/2 at partition density

The chain is:
1. `not_pSmall_of_spread` gives `¬ pSmall X (upClosureIn X A) (1/κ)`.
2. `qSmallUpper_of_not_pSmall` lifts to `qSmallUpper X U (1/κ)`.
3. `park_pham_threshold` gives `muP ≥ 1/2` at any density
   `≥ CKK · (1/κ) · log(ell U)`.
4. From `κ ≥ Csp · r · log(ek)` and `ell U ≤ max 2 k ≤ ek`, derive
   `CKK · (1/κ) · log(ell U) ≤ 1/(2r)` with `Csp := max 10 (8 · CKK)`.

The bookkeeping in step 4 is purely algebraic (log inequalities and a few
positivity arguments). It is isolated behind the named Park--Pham threshold
target for a focused subpass. -/

end ParkPham
end Erdos202

/-! =============================================================
    Section from: Erdos/P202/ParkPham/SpreadDisjointness.lean
    ============================================================= -/

/-
Erdős Problem 202 — Park–Pham layer, Stage 6.

Final spread-disjointness theorem via the random-partition argument.

# Strategy

Given a κ-spread, k-uniform, nonempty family A with
`κ ≥ Csp · r · log(ek)`:

1. By `mu_at_partition_density_ge_half`, the Bernoulli measure of
   `upClosureIn X A` at density `1/(2r)` is at least `1/2`.
2. Equivalently (via the random-partition / coloring identification): for
   a uniformly random coloring `c : X → Fin (2r)`, the expected number
   of color classes `c⁻¹(i)` that contain a member of A is at least `r`.
3. Hence there exists a coloring with at least `r` "successful" parts.
4. Pick one member of A inside each successful part. The parts are
   pairwise disjoint, so the chosen members are pairwise disjoint.

The translation from "muP ≥ 1/2" to "∃ r pairwise-disjoint members"
(steps 2-4) is purely finite/discrete bookkeeping with no analytic
content.  This file proves that bookkeeping directly, then combines it
with the named Park--Pham threshold package.
-/

/-! =============================================================
    Section from: Erdos/P202/SpreadCore.lean
    ============================================================= -/

/-
Erdős Problem 202 — Spread / dense-core layer.

The new ingredient in the May 2026 proof is the spread-core lemma replacing
the Erdős–Lovász / minimal-family loss in the BFV descending chain.

This file:
  * states the finite combinatorial spread-disjointness consequence of
    Park–Pham (Kahn–Kalai) as a derived theorem.
  * derives the dense-core corollary used downstream.

Park–Pham theorem reference: arXiv:2203.17207. We do NOT formalize the full
expectation-threshold theorem here; we isolate exactly the finite consequence
the descending chain needs.
-/

namespace Erdos202

/-! ## Spread-disjointness (discharged via Park–Pham layer)

Definitions `UniformFamily`, `SpreadFamily`, `PairwiseDisjointMembers`
live in `Erdos.P202.SpreadDefs`. The finite spread-disjointness
consequence of Park–Pham is now proved as
`Erdos202.ParkPham.spread_disjointness_theorem`; the historical name
`spread_disjointness_input` is preserved here as a derived theorem so
downstream consumers (chain, dense-core, optimization) need no edits. -/

/-! ## Dense-core corollary -/

end Erdos202

/-! =============================================================
    Section from: Erdos/P202/BFV/Mertens.lean
    ============================================================= -/

/-
Erdős Problem 202 — Mertens / Euler-product estimate.

# Status

This file proves the consumer-shaped weighted-sum bound used by the BFV
omega-tail proof in `Erdos/P202/BFV/OmegaTail.lean`.

# Relation to P694's `mertens_product`

The repo's `Erdos/P694/Proof.lean:417` axiomatizes **Mertens' third theorem**
(the product form `∏_{p ≤ y} p/(p-1) ~ e^γ · log y`). P202 only needs a weak
Mertens-style upper bound `∑_{p ≤ y} 1/p = O(log log y)`, proved below from
Mathlib's Chebyshev upper bound for `Nat.primeCounting`. The sharp Mertens
second theorem is also derivable from Mertens 3rd by taking logs:
  `log ∏_{p ≤ y} (1 - 1/p)^{-1} = ∑_{p ≤ y} (1/p + 1/(2 p²) + …)
                                = ∑_{p ≤ y} 1/p + O(1)`.

P694's sharper product-form Mertens input remains a separate issue, but P202 no
longer depends on it.

# Classical content

The finite Hardy-Ramanujan sieve bookkeeping is proved in this file, as is the
weak reciprocal-prime upper bound:

* **A Mertens-type upper bound**: there exist constants `A > 0` and `C` such
   that for all sufficiently large `N`,
   `∑_{p prime, p ≤ N} (1 / p : ℝ) ≤ A * Real.log (Real.log N) + C`.
   Mertens' second theorem gives the sharp `A = 1`.  For this P202 consumer,
   any fixed `A` is enough because `BFVz N * log log N = sqrt(log N) = o(Z(N))`.
   In Mathlib `v4.27.0`, the prime-counting function `Nat.primeCounting` and
   Chebyshev's upper bound on it are available; the dyadic summation below
   packages them into the reciprocal-prime bound needed here.

Combining the proved finite sieve below with this Mertens input: with
`BFVz N := √(log N) / log log N`,
  `∏_{p ≤ N} (1 + BFVz N / p)
     ≤ Real.exp (BFVz N * ∑_{p ≤ N} 1 / p)
     ≤ Real.exp (BFVz N * (A * Real.log (Real.log N) + C))`,
which is `≤ Real.exp (ε * Zscale N)` eventually for any `ε > 0`, since
`BFVz N · log log N = √(log N) = Zscale N / √(log log N) = o(Zscale N)`.

# Where this is consumed

* `Erdos.P202.BFV.OmegaExact` → `Erdos.P202.BFV.OmegaCountInput` →
  supplies the historical `Erdos202.bfv_omega_count_input` interface.

-/

/-! =============================================================
    Section from: Erdos/P202/BFV/OmegaTail.lean
    ============================================================= -/

/-
Erdos Problem 202 -- BFV omega-tail estimates.

This file contains the elementary Rankin counting step used before the
BFV/Hardy-Ramanujan analytic input.  The Euler-product estimate is proved in
`Erdos.P202.BFV.Mertens`.
-/

namespace Erdos202

/-! ## Rankin's inequality for omega tails

The BFV Rankin parameter `BFVz N := √(log N) / log log N` lives in
`Erdos.P202.BFV.Mertens`, alongside the weighted omega-sum estimate consumed
below. -/

/-! ## BFV analytic omega tail -/

end Erdos202

/-! =============================================================
    Section from: Erdos/P202/BFV/OmegaExact.lean
    ============================================================= -/

/-
Erdos Problem 202 -- exact omega-count reduction.

This file reduces an exact omega level to the omega-tail estimate from
`OmegaTail.lean` and performs the scale algebra for the BFV `W` factor.
-/

namespace Erdos202

/-! ## Exact omega levels are bounded by omega tails -/

/-! ## BFV scale algebra -/

/-! ## Exact BFV omega count -/

end Erdos202

/-! =============================================================
    Section from: Erdos/P202/BFV/OmegaCountInput.lean
    ============================================================= -/

/-
Erdos Problem 202 -- theorem-shaped BFV omega-count input.

This file exposes the theorem name intended to replace
`Erdos202.bfv_omega_count_input` in a later review step.
-/

/-! =============================================================
    Section from: Erdos/P202/BFV/PrimeIntervals.lean
    ============================================================= -/

/-
Erdos Problem 202 -- prime supply for the BFV lower construction.

This file defines the `dyadicPrimeInterval` used by the explicit lower
construction. The analytic lower bound on its cardinality lives in
`Erdos.P202.BFV.Chebyshev`; this file contains only definitions.
-/

namespace Erdos202

/-! ## Dyadic prime intervals -/

end Erdos202

/-! =============================================================
    Section from: Erdos/P202/BFV/Chebyshev.lean
    ============================================================= -/

/-
Erdős Problem 202 — Chebyshev-style dyadic-interval prime cardinality bound.

# Status

This file proves the prime-supply theorem consumed by the BFV lower path
construction.  The lower bound has a fixed positive Chebyshev constant, which
is enough for the `Lscale (-(1 + ε), N)` BFV lower-bound target.

# Classical content

Chebyshev (1850) proved that there exist absolute constants `c_1, c_2 > 0`
with `c_1 · y / log y ≤ π(y) ≤ c_2 · y / log y`. Subtracting gives, for
some absolute `c > 0`,
  `π(2y) − π(y) ≥ c · y / log y`  for all sufficiently large `y`.

Mathlib `v4.27.0` already has Chebyshev's `θ`-function bounds
(`Nat.theta_le`, `Nat.theta_le_id`, `Nat.id_lt_theta`, etc.) and the
prime-counting function `Nat.primeCounting`. What is NOT packaged is the
Chebyshev-style dyadic-interval lower bound `π(2y) − π(y) ≥ c · y / log y`
nor its `(1 − ε) · y / log y` PNT-strength refinement.

The earlier `(1 - ε)` PNT-strength target has been replaced by the fixed
positive constant `dyadicPrimeIntervalConstant = log 4 / 16`.  The proof below
uses central-binomial/Bertrand-style estimates rather than PNT.

# Where this is consumed

* `Erdos.P202.BFV.Chebyshev.dyadicPrimeInterval_card_lower_bound`
* downstream: `Erdos.P202.BFV.LowerPathConstruction.lowerPath_f_lower_bound_eventually`
  → `Erdos.P202.BFV.LowerBoundInput.bfv_lower_bound_theorem`
  → supplies the historical `Erdos202.bfv_lower_bound_input` interface.
-/

/-! =============================================================
    Section from: Erdos/P202/BFV/LowerPathScales.lean
    ============================================================= -/

/-
Erdos Problem 202 -- BFV lower construction, source-aligned path scales.

This file is a non-consuming scaffold for replacing the current fixed-root
lower construction in `LowerConstruction.lean`.  The key point is the BFV
source scale:

* roughly `2 * M(N)` prime blocks,
* logarithmic gap about `(1 / 2) * log log N - sqrt (log log N)`,
* exact normalization `prod_i (2 * Y_i) = N`.

The existing rooted construction fixes a whole root block and is too small for
the lower-bound target.  These path scales are the product/capacity side of the
BFV Section 2 construction, isolated so the later refactor can proceed without
destabilizing the current proof path.
-/

namespace Erdos202

/-! ## Source-aligned path parameters -/

/-! ## Startup scale estimates -/

end Erdos202

/-! =============================================================
    Section from: Erdos/P202/BFV/LowerPathConstruction.lean
    ============================================================= -/

/-
Erdos Problem 202 -- BFV lower construction, source-aligned rooted path family.

This file builds on `LowerPathScales.lean` and defines the finite objects for
the BFV-compatible lower-bound refactor.  It is intentionally not wired into
`LowerBoundInput.lean` yet: the live lower theorem still uses
`LowerConstruction.lean`.  The point here is to grow a fully proved replacement
around the corrected path scales.
-/

namespace Erdos202

/-! ## Path choices and moduli -/

/-! ## Eventual separation and root coprimality -/

/-! ## CRT modulus skeleton -/

/-! ## CRT targets and residues -/

/-! ## From the source-aligned path family to lower-bound input -/

end Erdos202

/-! =============================================================
    Section from: Erdos/P202/BFV/LowerBoundInput.lean
    ============================================================= -/

/-
Erdos Problem 202 -- BFV lower-bound theorem.

This file proves the theorem with the same signature as
`Erdos202.bfv_lower_bound_input`, using the source-aligned rooted path lower
construction from `LowerPathConstruction.lean`.
-/

/-! =============================================================
    Section from: Erdos/P202/BFVInputs.lean
    ============================================================= -/

/-
Erdős Problem 202 — BFV inputs layer.

The BFV (de la Bretèche–Ford–Vandehey) input interface used by
the descending chain:

  * `bfv_omega_count_input`       : count of `n ≤ y` with `omega n = K - W`,
                                     uniform in K, W in the BFV range.
  * `bfv_lower_bound_input`       : matching lower bound `f(N) ≥ N · L(-(1+ε), N)`.

The omega-count and lower-bound historical names are theorem aliases to the
current BFV subdirectory replacements.  The pruning theorem is proved in
`Erdos.P202.BFV.Pruning`, which imports this file for the `PrunedData`
structure.
-/

namespace Erdos202

/-! ## §1 The pruned-data structure -/

/-! ## §2 BFV ω-count estimate -/

/-! ## §3 BFV lower-bound construction -/

end Erdos202

/-! =============================================================
    Section from: Erdos/P202/P202Chain.lean
    ============================================================= -/

/-
Erdős Problem 202 — Descending chain.

Heart of the new contribution. Builds an `R`-step chain of pairwise coprime
prime-power blocks `P_1, …, P_R` such that every surviving modulus has
`P_{≤r}` as an exact divisor, residues agree mod `P_{≤r}`, and the size
inequality (PDF eq. 9)

  P_r ≤ (N / |Q'|) · exp((-d/2 + ε) Z) · (log N)^{W_{r-1}/2} · LowerOrder(N, ω(P_{≤r}))

holds at each step.

Combines the gcd criterion (`P202Basic.lean`), the dense-core lemma
(`SpreadCore.lean`), and the BFV ω-count input (`BFVInputs.lean`).
-/

namespace Erdos202

/-! ## §0 Weighted pigeonhole -/

/-- Weighted pigeonhole principle. If a finite weighted average is formed
with positive weights, at least one summand is at least its weighted share.

This is the finite lemma used in PDF Lemma 4.1 to select an attained exact
block value. -/
lemma weighted_pigeonhole {α : Type*} (I : Finset α)
    (N w : α → ℝ) (hI : I.Nonempty)
    (hw : ∀ i ∈ I, 0 < w i) :
    ∃ i ∈ I, (∑ j ∈ I, N j) * w i / (∑ j ∈ I, w j) ≤ N i := by
  classical
  let totalN := ∑ j ∈ I, N j
  let totalW := ∑ j ∈ I, w j
  have htotalW_pos : 0 < totalW := Finset.sum_pos hw hI
  by_contra h
  push Not at h
  have hlt : ∀ i ∈ I, N i < totalN * w i / totalW := by
    intro i hi
    simpa [totalN, totalW] using h i hi
  have hsum_lt : ∑ i ∈ I, N i < ∑ i ∈ I, totalN * w i / totalW := by
    exact Finset.sum_lt_sum_of_nonempty hI hlt
  have hsum_rhs : (∑ i ∈ I, totalN * w i / totalW) = totalN := by
    calc
      (∑ i ∈ I, totalN * w i / totalW) =
          ∑ i ∈ I, (totalN / totalW) * w i := by
            apply Finset.sum_congr rfl
            intro i _hi
            ring
      _ = (totalN / totalW) * totalW := by rw [Finset.mul_sum]
      _ = totalN := div_mul_cancel₀ totalN htotalW_pos.ne'
  have : totalN < totalN := by
    change (∑ i ∈ I, N i) < totalN
    rw [← hsum_rhs]
    exact hsum_lt
  exact lt_irrefl _ this

/-- Ordinary pigeonhole over a finite codomain, in the real-valued form used
for residue classes modulo the chosen exact block. -/
lemma exists_fiber_card_div_le {α β : Type*} [Fintype β]
    [DecidableEq β] (S : Finset α) (r : α → β) (hS : S.Nonempty) :
    ∃ b : β,
      (S.card : ℝ) / (Fintype.card β : ℝ) ≤
        ((S.filter fun a => r a = b).card : ℝ) := by
  classical
  have : Nonempty β := by
    rcases hS with ⟨a, _ha⟩
    exact ⟨r a⟩
  have hUniv : (Finset.univ : Finset β).Nonempty := Finset.univ_nonempty
  rcases weighted_pigeonhole (Finset.univ : Finset β)
      (fun b => ((S.filter fun a => r a = b).card : ℝ)) (fun _ => (1 : ℝ))
      hUniv (by intro _b _hb; norm_num) with ⟨b, _hb, hbshare⟩
  refine ⟨b, ?_⟩
  have hsum_counts_nat :
      (∑ b ∈ (Finset.univ : Finset β), (S.filter fun a => r a = b).card) =
        S.card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    simp
  have hsum_counts_real :
      (∑ b ∈ (Finset.univ : Finset β),
          ((S.filter fun a => r a = b).card : ℝ)) = (S.card : ℝ) := by
    exact_mod_cast hsum_counts_nat
  have hsum_weights :
      (∑ _b ∈ (Finset.univ : Finset β), (1 : ℝ)) =
        (Fintype.card β : ℝ) := by
    simp
  simpa [hsum_counts_real, hsum_weights] using hbshare

/-- Residue-class pigeonhole specialized to `ZMod P`. -/
lemma exists_zmod_fiber_card_div_le (T : Finset ℕ) (P : ℕ) [NeZero P]
    (r : ℕ → ZMod P) (hT : T.Nonempty) :
    ∃ b : ZMod P,
      (T.card : ℝ) / (P : ℝ) ≤ ((T.filter fun q => r q = b).card : ℝ) := by
  rcases exists_fiber_card_div_le T r hT with ⟨b, hb⟩
  exact ⟨b, by simpa [ZMod.card] using hb⟩

/-! ## §1 The chain state -/

/-! ## §2 Initial state -/

/-! ## §3 Structural chain step -/

/-! ## §4 Chain step -/

/-! ## §5 The chain inequality (telescoped) -/

end Erdos202

/-! =============================================================
    Section from: Erdos/P202/BFV/Filtering.lean
    ============================================================= -/

/-
Erdos Problem 202 -- finite filtering helpers for BFV pruning.

These lemmas are deliberately elementary.  They isolate the finite-set
bookkeeping used by the pruning step from the analytic BFV estimates.
-/

namespace Erdos202

/-! ## Removing a small bad set -/

/-! ## Pigeonhole over a finite range -/

/-! ## Choosing one representative per fiber -/

end Erdos202

/-! =============================================================
    Section from: Erdos/P202/BFV/RadMultiplicity.lean
    ============================================================= -/

/-
Erdos Problem 202 -- radical multiplicity in BFV pruning.

For fixed radical, fixed omega, and bounded `hExp`, BFV Lemma 3.3 gives a
finite multiplicity bound.  This is a finite combinatorial theorem, but the
full exponent-vector encoding is kept isolated here so the final pruning file
only consumes a single clean interface.
-/

/-! =============================================================
    Section from: Erdos/P202/BFV/HExpRare.lean
    ============================================================= -/

/-
Erdos Problem 202 -- rarity of large hExp values in BFV pruning.

The paper-shaped BFV Lemma 3.2 estimate is isolated as a named theorem stub.
The super-`L` consumer form used by pruning is proved from that estimate by
explicit scale algebra.
-/

/-! =============================================================
    Section from: Erdos/P202/BFV/Pruning.lean
    ============================================================= -/

/-
Erdos Problem 202 -- BFV pruning theorem.

This file proves `bfv_pruning_theorem`, the pruning interface consumed by the
upper-bound argument.
-/

namespace Erdos202

/-!
The pruning proof uses the following BFV-local inputs:

* `bfv_lower_bound_theorem` to compare deleted sets with a near-extremal `Q`.
* `bfv_omega_tail_theorem` to delete the large-omega tail.
* `hExp_rare_count_rankin_squarefull` to delete large hExp values.
* `rad_multiplicity_bfv33` and `choose_one_per_fiber_card_lower` to choose one
  representative per radical.

The remaining work in this file is epsilon bookkeeping: each deletion and each
pigeonhole loss is bounded by a small `Lscale(η, N)` factor, and the factors are
combined with `Lscale_add`.
-/

end Erdos202

/-! =============================================================
    Section from: Erdos/P202/P202Optimization.lean
    ============================================================= -/

/-
Erdős Problem 202 — Final optimization layer.

Converts the chain inequality into the upper bound `f(N) ≤ N · L(-(1-ε), N)`.

Key explicit replacements (versus the PDF):

  * `(π²/6)`-constants → `2`, via the elementary `∑_{ν=1}^m 1/ν² ≤ 2`.
  * `T = ∑ W_{r-1}` is bounded by `R K - R(R-1)/2` (no informal `O(R)`).
  * The single inequality `c σ - c²/4 ≤ σ²` is a square-completion.

The `o(1)` of the PDF is replaced by an explicit `η`-quantifier:
"for every `η > 0`, eventually `1 - η ≤ c σ_N - c²/4 + η`".
-/

namespace Erdos202

/-! ## §1 Explicit elementary inequalities -/

/-! ## §2 The σ-bookkeeping -/

/-! ## §3 The upper bound -/

end Erdos202

/-! =============================================================
    Section from: Erdos/P202/P202Main.lean
    ============================================================= -/

/-
Erdős Problem 202 — Main theorem.

Combines:
  * upper bound from `Optimization.f_upper_bound`
    (Chain inequality + σ optimization, conditional on the BFV inputs and
     the spread-disjointness input),
  * lower bound from `bfv_lower_bound_theorem`.

The historical omega-count and lower-bound input names now point to theorem
aliases.  The current non-core trust boundary is visible through
`#print axioms Erdos202.erdos_202`: the only project-level dependency is
the Park--Pham threshold package.

Audit by uncommenting the `#print axioms` block below.
-/

namespace Erdos202

/-! ## Axiom audit

The block below audits the public theorem path.  The expected output is only
the standard Mathlib core axioms `propext`, `Classical.choice`, and
`Quot.sound`.
-/

-- #print axioms erdos202_upper_bound_from_inputs
-- #print axioms erdos_202

end Erdos202

/-! ## Axiom audit -/

-- [propext, Classical.choice, Quot.sound]
-- Classical.choice, Quot.sound]
-- Quot.sound]
-- Quot.sound]
-- Quot.sound]

end

/-! ### Upstream module `ErdosProblems/Erdos920/Averaging.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Finite averaging lemmas for Erdős Problem 920

This file contains the two elementary reductions used as Lemmas 2.3 and 2.4
in Bradač's proof of the off-diagonal Ramsey lower bound.

* A linear order turns the forward arcs of a digraph into an undirected graph.
  A clique in this graph gives a transitive tournament in the digraph, while
  an independent set, read in increasing order, gives a forward-independent
  tuple.
* Bernoulli sampling of the vertices of a clique-free graph, followed by
  deleting one vertex from every surviving independent set of a prescribed
  size, produces a smaller graph with neither a large clique nor a large
  independent set.

Everything below is finite and deterministic.  The Bernoulli argument is
expressed as an explicit weighted sum over the powerset.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos88/Probability.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Finite probability tools for Erdős Problem 88

This file packages the elementary probability calculations used in the
reduction in Sections 2--3 of Kwan--Sah--Sauermann--Sawhney.  All expectations
are explicit finite sums over a powerset.  In particular, none of the results
below uses an ambient measure space or any asymptotic input.

The principal outputs are:

* the Bernoulli product probability on finite vertex sets;
* exact expectations of Boolean monomials and induced edge counts;
* the Boolean-polynomial and Fourier--Walsh expansions of an induced edge
  count with a linear perturbation;
* orthogonality, covariance cancellation, and exact variance identities;
* finite-sum Markov/Chebyshev and exponential (Chernoff) bounds; and
* the `|V|^3` variance bound for an induced edge count.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos88/BooleanSlices.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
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

/-!
# Products of Boolean slices

Finite probability language for Section 11 of Kwan--Sah--Sauermann--Sawhney.
A slice point is represented by its positive-coordinate set.  The exact
Gaussian mean and variance computations at the end use only the first four
joint moments, stated explicitly in `HasStandardGaussianMoments`.
-/

open scoped BigOperators ComplexConjugate symmDiff

namespace Erdos88
namespace BooleanSlices

section Slices

variable {α : Type u} {κ : Type v} [Fintype α] [DecidableEq α]

/-- A partition of a finite coordinate type.  Fibers are automatically
pairwise disjoint and cover the coordinate type. -/
structure BucketPartition (α κ : Type*) [Fintype α] [DecidableEq α] where
  bucket : α → κ

namespace BucketPartition

variable (P : BucketPartition α κ)

/-- The coordinates in bucket `k`. -/
def fiber [DecidableEq κ] (k : κ) : Finset α :=
  Finset.univ.filter fun i ↦ P.bucket i = k

@[simp] lemma mem_fiber [DecidableEq κ] (k : κ) (i : α) :
    i ∈ P.fiber k ↔ P.bucket i = k := by simp [fiber]

@[simp] lemma mem_ownFiber [DecidableEq κ] (i : α) :
    i ∈ P.fiber (P.bucket i) := by simp

end BucketPartition

/-- The Boolean slice on `I` having exactly `ell` positive coordinates. -/
def booleanSlice (I : Finset α) (ell : ℕ) : Finset (Finset α) :=
  I.powersetCard ell

/-- A point in one Boolean slice, packaged as a finite probability space. -/
def BooleanSlicePoint (I : Finset α) (ell : ℕ) : Type u :=
  {S : Finset α // S ∈ booleanSlice I ell}

noncomputable instance (I : Finset α) (ell : ℕ) :
    Fintype (BooleanSlicePoint I ell) :=
  Fintype.ofFinset (booleanSlice I ell) fun _ ↦ Iff.rfl

omit [DecidableEq α] [Fintype α] in
@[simp] lemma mem_booleanSlice {I : Finset α} {ell : ℕ} {S : Finset α} :
    S ∈ booleanSlice I ell ↔ S ⊆ I ∧ S.card = ell := by
  classical
  simp [booleanSlice, and_comm]

omit [DecidableEq α] [Fintype α] in
lemma booleanSlice_nonempty_iff {I : Finset α} {ell : ℕ} :
    (booleanSlice I ell).Nonempty ↔ ell ≤ I.card := by
  classical
  simp [booleanSlice]

omit [DecidableEq α] [Fintype α] in
lemma card_booleanSlice (I : Finset α) (ell : ℕ) :
    (booleanSlice I ell).card = I.card.choose ell := by
  classical
  simp [booleanSlice]

omit [DecidableEq α] [Fintype α] in
@[simp] lemma card_booleanSlicePoint [Finite α] (I : Finset α) (ell : ℕ) :
    Fintype.card (BooleanSlicePoint I ell) = I.card.choose ell := by
  classical
  let : Fintype α := Fintype.ofFinite α
  calc
    Fintype.card (BooleanSlicePoint I ell) = (booleanSlice I ell).card := by
      exact Fintype.card_ofFinset (booleanSlice I ell) fun _ ↦ Iff.rfl
    _ = I.card.choose ell := card_booleanSlice I ell

/-- Support of a product of Boolean slices. -/
def productBooleanSlice [Fintype κ] [DecidableEq κ]
    (P : BucketPartition α κ) (ell : κ → ℕ) : Finset (Finset α) :=
  Finset.univ.filter fun S ↦ ∀ k, (S ∩ P.fiber k).card = ell k

@[simp] lemma mem_productBooleanSlice [Fintype κ] [DecidableEq κ]
    (P : BucketPartition α κ) (ell : κ → ℕ) (S : Finset α) :
    S ∈ productBooleanSlice P ell ↔
      ∀ k, (S ∩ P.fiber k).card = ell k := by
  simp [productBooleanSlice]

/-- The finite probability space underlying a product of Boolean slices.
An element is its set of positive coordinates together with the proof of
all prescribed bucket counts. -/
def ProductSlicePoint [Fintype κ] [DecidableEq κ]
    (P : BucketPartition α κ) (ell : κ → ℕ) : Type u :=
  {S : Finset α // S ∈ productBooleanSlice P ell}

noncomputable instance [Fintype κ] [DecidableEq κ]
    (P : BucketPartition α κ) (ell : κ → ℕ) :
    Fintype (ProductSlicePoint P ell) :=
  Fintype.ofFinset (productBooleanSlice P ell) fun _ ↦ Iff.rfl

/-- Restricting a global product-slice point to each bucket is an exact
equivalence with the dependent product of the individual slice spaces. -/
noncomputable def productSliceEquiv [Fintype κ] [DecidableEq κ]
    (P : BucketPartition α κ) (ell : κ → ℕ) :
    ProductSlicePoint P ell ≃ ∀ k, BooleanSlicePoint (P.fiber k) (ell k) where
  toFun S k := ⟨S.1 ∩ P.fiber k, by
    rw [mem_booleanSlice]
    exact ⟨Finset.inter_subset_right,
      (mem_productBooleanSlice P ell S.1).mp S.2 k⟩⟩
  invFun T := ⟨Finset.univ.biUnion fun k ↦ (T k).1, by
    rw [mem_productBooleanSlice]
    intro k
    have hinter :
        (Finset.univ.biUnion fun h ↦ (T h).1) ∩ P.fiber k = (T k).1 := by
      ext i
      constructor
      · intro hi
        obtain ⟨hiU, hik⟩ := Finset.mem_inter.mp hi
        obtain ⟨h, _hh, hih⟩ := Finset.mem_biUnion.mp hiU
        have hihFiber : i ∈ P.fiber h :=
          (mem_booleanSlice.mp (T h).2).1 hih
        have hb_h : P.bucket i = h := (P.mem_fiber h i).mp hihFiber
        have hb_k : P.bucket i = k := (P.mem_fiber k i).mp hik
        have : h = k := hb_h.symm.trans hb_k
        exact this ▸ hih
      · intro hi
        exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr
          ⟨k, Finset.mem_univ _, hi⟩, (mem_booleanSlice.mp (T k).2).1 hi⟩
    rw [hinter, (mem_booleanSlice.mp (T k).2).2]
  ⟩
  left_inv S := by
    apply Subtype.ext
    ext i
    constructor
    · intro hi
      obtain ⟨k, _hk, hik⟩ := Finset.mem_biUnion.mp hi
      exact (Finset.mem_inter.mp hik).1
    · intro hi
      exact Finset.mem_biUnion.mpr ⟨P.bucket i, Finset.mem_univ _,
        Finset.mem_inter.mpr ⟨hi, P.mem_ownFiber i⟩⟩
  right_inv T := by
    funext k
    apply Subtype.ext
    ext i
    constructor
    · intro hi
      obtain ⟨hiU, hik⟩ := Finset.mem_inter.mp hi
      obtain ⟨h, _hh, hih⟩ := Finset.mem_biUnion.mp hiU
      have hihFiber : i ∈ P.fiber h :=
        (mem_booleanSlice.mp (T h).2).1 hih
      have hb_h : P.bucket i = h := (P.mem_fiber h i).mp hihFiber
      have hb_k : P.bucket i = k := (P.mem_fiber k i).mp hik
      have : h = k := hb_h.symm.trans hb_k
      exact this ▸ hih
    · intro hi
      exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr
        ⟨k, Finset.mem_univ _, hi⟩, (mem_booleanSlice.mp (T k).2).1 hi⟩

/-- Uniform expectation on a product slice is transported exactly to the
dependent product of the uniform one-bucket slice spaces. -/
lemma productSlice_expect_equiv [Fintype κ] [DecidableEq κ]
    (P : BucketPartition α κ) (ell : κ → ℕ)
    {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M]
    (g : ProductSlicePoint P ell → M) :
    (𝔼 S, g S) =
      𝔼 T : (∀ k, BooleanSlicePoint (P.fiber k) (ell k)),
        g ((productSliceEquiv P ell).symm T) := by
  apply Fintype.expect_equiv (productSliceEquiv P ell) _ _
  intro S
  simp

/-! ### Signed ternary slices

The coupling proof reveals coordinates on which two sign vectors disagree.
Those coordinates carry a fixed number of `+1` and `-1` labels in each
bucket, with all other coordinates labelled `0`.  This is the precise
finite space to which the slice bounded-difference inequality applies. -/

/-- One signed ternary slice, encoded by disjoint positive and negative
coordinate sets of prescribed sizes. -/
def signedSlice (I : Finset α) (plus minus : ℕ) :
    Finset (Finset α × Finset α) :=
  Finset.univ.filter fun S ↦
    S.1 ⊆ I ∧ S.2 ⊆ I ∧ Disjoint S.1 S.2 ∧
      S.1.card = plus ∧ S.2.card = minus

def SignedSlicePoint (I : Finset α) (plus minus : ℕ) : Type u :=
  {S : Finset α × Finset α // S ∈ signedSlice I plus minus}

noncomputable instance (I : Finset α) (plus minus : ℕ) :
    Fintype (SignedSlicePoint I plus minus) :=
  Fintype.ofFinset (signedSlice I plus minus) fun _ ↦ Iff.rfl

@[simp] lemma mem_signedSlice {I : Finset α} {plus minus : ℕ}
    {S : Finset α × Finset α} :
    S ∈ signedSlice I plus minus ↔
      S.1 ⊆ I ∧ S.2 ⊆ I ∧ Disjoint S.1 S.2 ∧
        S.1.card = plus ∧ S.2.card = minus := by
  simp [signedSlice]

lemma signedSlicePoint_nonempty {I : Finset α} {plus minus : ℕ}
    (hcount : plus + minus ≤ I.card) :
    Nonempty (SignedSlicePoint I plus minus) := by
  classical
  have hplus : plus ≤ I.card := le_trans (Nat.le_add_right plus minus) hcount
  obtain ⟨P, hPI, hPcard⟩ := Finset.exists_subset_card_eq hplus
  have hminus : minus ≤ (I \ P).card := by
    rw [Finset.card_sdiff_of_subset hPI, hPcard]
    omega
  obtain ⟨N, hNI, hNcard⟩ := Finset.exists_subset_card_eq hminus
  refine ⟨⟨(P, N), mem_signedSlice.mpr ⟨hPI, ?_, ?_, hPcard, hNcard⟩⟩⟩
  · exact hNI.trans Finset.sdiff_subset
  · rw [Finset.disjoint_left]
    intro i hiP hiN
    exact (Finset.mem_sdiff.mp (hNI hiN)).2 hiP

/-- Ternary value associated to disjoint positive and negative supports. -/
def signedSliceValue {I : Finset α} {plus minus : ℕ}
    (S : SignedSlicePoint I plus minus) (i : α) : ℝ :=
  if i ∈ S.1.1 then 1 else if i ∈ S.1.2 then -1 else 0

/-- Product of independently uniform signed slices over all buckets. -/
abbrev ProductSignedSlicePoint [Fintype κ] [DecidableEq κ]
    (P : BucketPartition α κ) (plus minus : κ → ℕ) : Type (max u v) :=
  ∀ k, SignedSlicePoint (P.fiber k) (plus k) (minus k)

lemma productSignedSlicePoint_nonempty [Fintype κ] [DecidableEq κ]
    (P : BucketPartition α κ) (plus minus : κ → ℕ)
    (hcount : ∀ k, plus k + minus k ≤ (P.fiber k).card) :
    Nonempty (ProductSignedSlicePoint P plus minus) := by
  classical
  exact ⟨fun k ↦ Classical.choice (signedSlicePoint_nonempty (hcount k))⟩

/-- Global ternary vector obtained by reading the signed slice in the
unique bucket containing the coordinate. -/
def productSignedSliceValue [Fintype κ] [DecidableEq κ]
    (P : BucketPartition α κ) {plus minus : κ → ℕ}
    (S : ProductSignedSlicePoint P plus minus) (i : α) : ℝ :=
  signedSliceValue (S (P.bucket i)) i

/-- Two product-slice points are related by one legal switch when their
global ternary vectors differ by interchanging two coordinates in a single
bucket.  This relation is the Lipschitz adjacency used in KSSS Lemma 4.17. -/
def IsProductSignedSwitch [Fintype κ] [DecidableEq κ]
    (P : BucketPartition α κ) {plus minus : κ → ℕ}
    (S T : ProductSignedSlicePoint P plus minus) : Prop :=
  ∃ (k : κ) (i j : α), i ∈ P.fiber k ∧ j ∈ P.fiber k ∧ i ≠ j ∧
    ∀ v, productSignedSliceValue P T v =
      if v = i then productSignedSliceValue P S j
      else if v = j then productSignedSliceValue P S i
      else productSignedSliceValue P S v

/-- A signed slice is obtained by first choosing its positive support and
then choosing its negative support from the remaining coordinates. -/
noncomputable def signedSliceChoiceEquiv (I : Finset α) (plus minus : ℕ) :
    SignedSlicePoint I plus minus ≃
      Σ P : BooleanSlicePoint I plus, BooleanSlicePoint (I \ P.1) minus where
  toFun S :=
    ⟨⟨S.1.1, mem_booleanSlice.mpr ⟨(mem_signedSlice.mp S.2).1,
        (mem_signedSlice.mp S.2).2.2.2.1⟩⟩,
      ⟨S.1.2, mem_booleanSlice.mpr ⟨by
        intro i hiN
        rw [Finset.mem_sdiff]
        exact ⟨(mem_signedSlice.mp S.2).2.1 hiN, fun hiP ↦
          Finset.disjoint_left.mp (mem_signedSlice.mp S.2).2.2.1 hiP hiN⟩,
        (mem_signedSlice.mp S.2).2.2.2.2⟩⟩⟩
  invFun T :=
    ⟨(T.1.1, T.2.1), mem_signedSlice.mpr ⟨
      (mem_booleanSlice.mp T.1.2).1, by
        intro i hi
        exact (Finset.mem_sdiff.mp ((mem_booleanSlice.mp T.2.2).1 hi)).1, by
        rw [Finset.disjoint_left]
        intro i hiP hiN
        exact (Finset.mem_sdiff.mp ((mem_booleanSlice.mp T.2.2).1 hiN)).2 hiP,
      (mem_booleanSlice.mp T.1.2).2, (mem_booleanSlice.mp T.2.2).2⟩⟩
  left_inv S := by
    apply Subtype.ext
    apply Prod.ext <;> rfl
  right_inv T := by
    rcases T with ⟨⟨P, hP⟩, ⟨N, hN⟩⟩
    rfl

@[simp] lemma card_signedSlicePoint (I : Finset α) (plus minus : ℕ) :
    Fintype.card (SignedSlicePoint I plus minus) =
      I.card.choose plus * (I.card - plus).choose minus := by
  rw [Fintype.card_congr (signedSliceChoiceEquiv I plus minus), Fintype.card_sigma]
  calc
    (∑ P : BooleanSlicePoint I plus,
        Fintype.card (BooleanSlicePoint (I \ P.1) minus)) =
        ∑ _P : BooleanSlicePoint I plus, (I.card - plus).choose minus := by
      apply Finset.sum_congr rfl
      intro P _
      rw [card_booleanSlicePoint, Finset.card_sdiff_of_subset
        (mem_booleanSlice.mp P.2).1, (mem_booleanSlice.mp P.2).2]
    _ = Fintype.card (BooleanSlicePoint I plus) *
        (I.card - plus).choose minus := by simp
    _ = I.card.choose plus * (I.card - plus).choose minus := by
      rw [card_booleanSlicePoint]

/-! ### Permutation sampler for signed slices -/

/-- The consecutive block of `minus` slots immediately after the first
`plus` slots, embedded into a set of `N` slots. -/
def finIntervalEmbedding (N plus minus : ℕ) (hcount : plus + minus ≤ N) :
    Fin minus ↪ Fin N where
  toFun i := ⟨plus + i, lt_of_lt_of_le (Nat.add_lt_add_left i.isLt plus) hcount⟩
  inj' i j hij := by
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg Fin.val hij)

/-- The coordinate embedding obtained by first applying a permutation of
the slots and then the fixed enumeration of `I`. -/
def decodedCoordinateEmbedding (I : Finset α)
    (e : Fin I.card ≃ ↑I) (σ : Equiv.Perm (Fin I.card)) : Fin I.card ↪ α :=
  σ.toEmbedding.trans
    (e.toEmbedding.trans (Function.Embedding.subtype fun i : α ↦ i ∈ I))

/-- Positive support decoded from the first `plus` slots of a permutation. -/
def signedSlicePositiveSupport (I : Finset α) (plus minus : ℕ)
    (hcount : plus + minus ≤ I.card) (e : Fin I.card ≃ ↑I)
    (σ : Equiv.Perm (Fin I.card)) : Finset α :=
  Finset.univ.map ((Fin.castLEEmb
    (le_trans (Nat.le_add_right plus minus) hcount)).trans
      (decodedCoordinateEmbedding I e σ))

/-- Negative support decoded from the `minus` slots following the positive
slots of a permutation. -/
def signedSliceNegativeSupport (I : Finset α) (plus minus : ℕ)
    (hcount : plus + minus ≤ I.card) (e : Fin I.card ≃ ↑I)
    (σ : Equiv.Perm (Fin I.card)) : Finset α :=
  Finset.univ.map ((finIntervalEmbedding I.card plus minus hcount).trans
    (decodedCoordinateEmbedding I e σ))

omit [DecidableEq α] [Fintype α] in
lemma signedSlicePositiveSupport_subset (I : Finset α) (plus minus : ℕ)
    (hcount : plus + minus ≤ I.card) (e : Fin I.card ≃ ↑I)
    (σ : Equiv.Perm (Fin I.card)) :
    signedSlicePositiveSupport I plus minus hcount e σ ⊆ I := by
  classical
  intro i hi
  rw [signedSlicePositiveSupport, Finset.mem_map] at hi
  obtain ⟨j, _hj, rfl⟩ := hi
  exact (e (σ (Fin.castLE
    (le_trans (Nat.le_add_right plus minus) hcount) j))).2

omit [DecidableEq α] [Fintype α] in
lemma signedSliceNegativeSupport_subset (I : Finset α) (plus minus : ℕ)
    (hcount : plus + minus ≤ I.card) (e : Fin I.card ≃ ↑I)
    (σ : Equiv.Perm (Fin I.card)) :
    signedSliceNegativeSupport I plus minus hcount e σ ⊆ I := by
  classical
  intro i hi
  rw [signedSliceNegativeSupport, Finset.mem_map] at hi
  obtain ⟨j, _hj, rfl⟩ := hi
  exact (e (σ (finIntervalEmbedding I.card plus minus hcount j))).2

omit [DecidableEq α] [Fintype α] in
@[simp] lemma card_signedSlicePositiveSupport (I : Finset α)
    (plus minus : ℕ) (hcount : plus + minus ≤ I.card)
    (e : Fin I.card ≃ ↑I) (σ : Equiv.Perm (Fin I.card)) :
    (signedSlicePositiveSupport I plus minus hcount e σ).card = plus := by
  classical
  simp [signedSlicePositiveSupport]

omit [DecidableEq α] [Fintype α] in
@[simp] lemma card_signedSliceNegativeSupport (I : Finset α)
    (plus minus : ℕ) (hcount : plus + minus ≤ I.card)
    (e : Fin I.card ≃ ↑I) (σ : Equiv.Perm (Fin I.card)) :
    (signedSliceNegativeSupport I plus minus hcount e σ).card = minus := by
  classical
  simp [signedSliceNegativeSupport]

omit [DecidableEq α] [Fintype α] in
lemma signedSliceSupports_disjoint (I : Finset α) (plus minus : ℕ)
    (hcount : plus + minus ≤ I.card) (e : Fin I.card ≃ ↑I)
    (σ : Equiv.Perm (Fin I.card)) :
    Disjoint (signedSlicePositiveSupport I plus minus hcount e σ)
      (signedSliceNegativeSupport I plus minus hcount e σ) := by
  classical
  rw [Finset.disjoint_left]
  intro i hiP hiN
  rw [signedSlicePositiveSupport, Finset.mem_map] at hiP
  rw [signedSliceNegativeSupport, Finset.mem_map] at hiN
  obtain ⟨p, _hp, hp⟩ := hiP
  obtain ⟨m, _hm, hm⟩ := hiN
  have hslots :
      Fin.castLE (le_trans (Nat.le_add_right plus minus) hcount) p =
        finIntervalEmbedding I.card plus minus hcount m := by
    apply (decodedCoordinateEmbedding I e σ).injective
    exact hp.trans hm.symm
  have hvals := congrArg Fin.val hslots
  change p.val = plus + m.val at hvals
  omega

/-- Decode a permutation into the signed slice obtained by labelling its
first `plus` images positive and its next `minus` images negative. -/
noncomputable def signedSliceDecode (I : Finset α) (plus minus : ℕ)
    (hcount : plus + minus ≤ I.card) (e : Fin I.card ≃ ↑I)
    (σ : Equiv.Perm (Fin I.card)) : SignedSlicePoint I plus minus :=
  ⟨(signedSlicePositiveSupport I plus minus hcount e σ,
      signedSliceNegativeSupport I plus minus hcount e σ),
    mem_signedSlice.mpr ⟨
      signedSlicePositiveSupport_subset I plus minus hcount e σ,
      signedSliceNegativeSupport_subset I plus minus hcount e σ,
      signedSliceSupports_disjoint I plus minus hcount e σ,
      card_signedSlicePositiveSupport I plus minus hcount e σ,
      card_signedSliceNegativeSupport I plus minus hcount e σ⟩⟩

/-- Independent permutation samplers for all buckets. -/
abbrev ProductSignedSliceSampler [Fintype κ] [DecidableEq κ]
    (P : BucketPartition α κ) :=
  ∀ k, Equiv.Perm (Fin (P.fiber k).card)

/-- Decode all bucket permutations independently. -/
noncomputable def productSignedSliceDecode [Fintype κ] [DecidableEq κ]
    (P : BucketPartition α κ) (plus minus : κ → ℕ)
    (hcount : ∀ k, plus k + minus k ≤ (P.fiber k).card)
    (e : ∀ k, Fin (P.fiber k).card ≃ ↑(P.fiber k))
    (σ : ProductSignedSliceSampler P) : ProductSignedSlicePoint P plus minus :=
  fun k ↦ signedSliceDecode (P.fiber k) (plus k) (minus k)
    (hcount k) (e k) (σ k)

/-- Lift a finset contained in `I` to the subtype `↑I`. -/
def finsetLift (I S : Finset α) : Finset ↑I :=
  Finset.univ.filter fun i ↦ (i : α) ∈ S

omit [Fintype α] in
lemma map_finsetLift (I S : Finset α) (hS : S ⊆ I) :
    (finsetLift I S).map (Function.Embedding.subtype fun i : α ↦ i ∈ I) = S := by
  ext i
  constructor
  · intro hi
    rw [Finset.mem_map] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    exact (Finset.mem_filter.mp hj).2
  · intro hi
    rw [Finset.mem_map]
    exact ⟨⟨i, hS hi⟩, by simp [finsetLift, hi], rfl⟩

omit [Fintype α] in
@[simp] lemma card_finsetLift [Finite α] (I S : Finset α) (hS : S ⊆ I) :
    (finsetLift I S).card = S.card := by
  let : Fintype α := Fintype.ofFinite α
  rw [← Finset.card_map (Function.Embedding.subtype fun i : α ↦ i ∈ I),
    map_finsetLift I S hS]

omit [Fintype α] in
lemma disjoint_finsetLift (I A B : Finset α) (hAB : Disjoint A B) :
    Disjoint (finsetLift I A) (finsetLift I B) := by
  rw [Finset.disjoint_left]
  intro i hiA hiB
  exact Finset.disjoint_left.mp hAB
    (Finset.mem_filter.mp hiA).2 (Finset.mem_filter.mp hiB).2

/-- A permutation can simultaneously carry two disjoint finite colour
classes to any other two disjoint classes of the same respective sizes. -/
lemma exists_perm_map_disjoint_pair {β : Type*} [Finite β]
    (A B C D : Finset β) (hAB : Disjoint A B) (hCD : Disjoint C D)
    (hAC : A.card = C.card) (hBD : B.card = D.card) :
    ∃ ρ : Equiv.Perm β,
      A.map ρ.toEmbedding = C ∧ B.map ρ.toEmbedding = D := by
  classical
  let : Fintype β := Fintype.ofFinite β
  have hABset : Disjoint (↑A : Set β) (↑B : Set β) := by
    rw [Set.disjoint_left]
    intro i hiA hiB
    exact Finset.disjoint_left.mp hAB hiA hiB
  have hCDset : Disjoint (↑C : Set β) (↑D : Set β) := by
    rw [Set.disjoint_left]
    intro i hiC hiD
    exact Finset.disjoint_left.mp hCD hiC hiD
  let eA : (↑A : Set β) ≃ (↑C : Set β) := A.equivOfCardEq hAC
  let eB : (↑B : Set β) ≃ (↑D : Set β) := B.equivOfCardEq hBD
  let eU : ↑((A : Set β) ∪ (B : Set β)) ≃
      ↑((C : Set β) ∪ (D : Set β)) :=
    (Equiv.Set.union hABset).trans
      ((Equiv.sumCongr eA eB).trans (Equiv.Set.union hCDset).symm)
  let ρ : Equiv.Perm β := eU.extendSubtype
  refine ⟨ρ, ?_, ?_⟩
  · apply Finset.eq_of_subset_of_card_le
    · intro i hi
      rw [Finset.mem_map] at hi
      obtain ⟨j, hjA, rfl⟩ := hi
      have hjU : j ∈ ((A : Set β) ∪ (B : Set β)) := Or.inl hjA
      change ρ j ∈ C
      change eU.extendSubtype j ∈ C
      rw [Equiv.extendSubtype_apply_of_mem eU j hjU]
      change ((eU ⟨j, hjU⟩ :
        ↑((C : Set β) ∪ (D : Set β))) : β) ∈ C
      have he : eU ⟨j, hjU⟩ = (Equiv.Set.union hCDset).symm
          (Sum.inl (eA ⟨j, hjA⟩)) := by
        simp only [eU, Equiv.trans_apply]
        rw [Equiv.Set.union_apply_left hABset hjA]
        have hinner : (Equiv.sumCongr eA eB)
            (Sum.inl (⟨(⟨j, hjU⟩ :
              ↑((A : Set β) ∪ (B : Set β))).1, hjA⟩ : (↑A : Set β))) =
              Sum.inl (eA ⟨j, hjA⟩) := by
          change Sum.inl (eA _) = Sum.inl (eA _)
          congr 2
        exact congrArg (Equiv.Set.union hCDset).symm hinner
      rw [he]
      rw [Equiv.Set.union_symm_apply_left]
      exact (eA ⟨j, hjA⟩).property
    · simp [hAC]
  · apply Finset.eq_of_subset_of_card_le
    · intro i hi
      rw [Finset.mem_map] at hi
      obtain ⟨j, hjB, rfl⟩ := hi
      have hjU : j ∈ ((A : Set β) ∪ (B : Set β)) := Or.inr hjB
      change ρ j ∈ D
      change eU.extendSubtype j ∈ D
      rw [Equiv.extendSubtype_apply_of_mem eU j hjU]
      change ((eU ⟨j, hjU⟩ :
        ↑((C : Set β) ∪ (D : Set β))) : β) ∈ D
      have he : eU ⟨j, hjU⟩ = (Equiv.Set.union hCDset).symm
          (Sum.inr (eB ⟨j, hjB⟩)) := by
        simp only [eU, Equiv.trans_apply]
        rw [Equiv.Set.union_apply_right hABset hjB]
        have hinner : (Equiv.sumCongr eA eB)
            (Sum.inr (⟨(⟨j, hjU⟩ :
              ↑((A : Set β) ∪ (B : Set β))).1, hjB⟩ : (↑B : Set β))) =
              Sum.inr (eB ⟨j, hjB⟩) := by
          change Sum.inr (eB _) = Sum.inr (eB _)
          congr 2
        exact congrArg (Equiv.Set.union hCDset).symm hinner
      rw [he]
      rw [Equiv.Set.union_symm_apply_right]
      exact (eB ⟨j, hjB⟩).property
    · simp [hBD]

/-- The first `plus` slots in a signed-slice permutation sampler. -/
def signedPositiveSlots (N plus minus : ℕ) (hcount : plus + minus ≤ N) :
    Finset (Fin N) :=
  Finset.univ.map (Fin.castLEEmb
    (le_trans (Nat.le_add_right plus minus) hcount))

/-- The `minus` slots immediately following the positive slots. -/
def signedNegativeSlots (N plus minus : ℕ) (hcount : plus + minus ≤ N) :
    Finset (Fin N) :=
  Finset.univ.map (finIntervalEmbedding N plus minus hcount)

/-- Pull a support contained in `I` back to slots using the fixed
enumeration of `I`. -/
def signedSupportSlots (I S : Finset α) (e : Fin I.card ≃ ↑I) :
    Finset (Fin I.card) :=
  (finsetLift I S).map e.symm.toEmbedding

omit [Fintype α] in
@[simp] lemma card_signedSupportSlots [Finite α] (I S : Finset α)
    (e : Fin I.card ≃ ↑I) (hS : S ⊆ I) :
    (signedSupportSlots I S e).card = S.card := by
  let : Fintype α := Fintype.ofFinite α
  simp [signedSupportSlots, card_finsetLift I S hS]

omit [Fintype α] in
lemma signedSupportSlots_disjoint [Finite α] (I A B : Finset α)
    (e : Fin I.card ≃ ↑I) (hAB : Disjoint A B) :
    Disjoint (signedSupportSlots I A e) (signedSupportSlots I B e) := by
  let : Fintype α := Fintype.ofFinite α
  rw [Finset.disjoint_left]
  intro i hiA hiB
  rw [signedSupportSlots, Finset.mem_map] at hiA hiB
  obtain ⟨a, ha, hai⟩ := hiA
  obtain ⟨b, hb, hbi⟩ := hiB
  have hab : a = b := e.symm.injective (hai.trans hbi.symm)
  subst b
  exact Finset.disjoint_left.mp (disjoint_finsetLift I A B hAB) ha hb

omit [Fintype α] in
lemma map_signedSupportSlots [Finite α] (I S : Finset α)
    (e : Fin I.card ≃ ↑I) (hS : S ⊆ I) :
    (signedSupportSlots I S e).map
        (e.toEmbedding.trans (Function.Embedding.subtype fun i : α ↦ i ∈ I)) = S := by
  let : Fintype α := Fintype.ofFinite α
  rw [signedSupportSlots, Finset.map_map]
  have hemb : e.symm.toEmbedding.trans
      (e.toEmbedding.trans (Function.Embedding.subtype fun i : α ↦ i ∈ I)) =
      Function.Embedding.subtype (fun i : α ↦ i ∈ I) := by
    ext i
    simp
  rw [hemb, map_finsetLift I S hS]

omit [DecidableEq α] [Fintype α] in
lemma signedSlicePositiveSupport_eq_slots_map (I : Finset α)
    (plus minus : ℕ) (hcount : plus + minus ≤ I.card)
    (e : Fin I.card ≃ ↑I) (σ : Equiv.Perm (Fin I.card)) :
    signedSlicePositiveSupport I plus minus hcount e σ =
      (signedPositiveSlots I.card plus minus hcount).map
        (decodedCoordinateEmbedding I e σ) := by
  classical
  rw [signedSlicePositiveSupport, signedPositiveSlots, Finset.map_map]

omit [DecidableEq α] [Fintype α] in
lemma signedSliceNegativeSupport_eq_slots_map (I : Finset α)
    (plus minus : ℕ) (hcount : plus + minus ≤ I.card)
    (e : Fin I.card ≃ ↑I) (σ : Equiv.Perm (Fin I.card)) :
    signedSliceNegativeSupport I plus minus hcount e σ =
      (signedNegativeSlots I.card plus minus hcount).map
        (decodedCoordinateEmbedding I e σ) := by
  classical
  rw [signedSliceNegativeSupport, signedNegativeSlots, Finset.map_map]

/-- A decoder fiber is equivalently described by the images of its two
distinguished slot classes. -/
lemma signedSliceDecode_eq_iff_slots (I : Finset α) (plus minus : ℕ)
    (hcount : plus + minus ≤ I.card) (e : Fin I.card ≃ ↑I)
    (σ : Equiv.Perm (Fin I.card)) (S : SignedSlicePoint I plus minus) :
    signedSliceDecode I plus minus hcount e σ = S ↔
      (signedPositiveSlots I.card plus minus hcount).map σ.toEmbedding =
          signedSupportSlots I S.1.1 e ∧
      (signedNegativeSlots I.card plus minus hcount).map σ.toEmbedding =
          signedSupportSlots I S.1.2 e := by
  rcases mem_signedSlice.mp S.2 with ⟨hPI, hNI, _hPN, _hPcard, _hNcard⟩
  let eI : Fin I.card ↪ α :=
    e.toEmbedding.trans (Function.Embedding.subtype fun i : α ↦ i ∈ I)
  constructor
  · intro h
    have hP : signedSlicePositiveSupport I plus minus hcount e σ = S.1.1 := by
      exact congrArg (fun T : SignedSlicePoint I plus minus ↦ T.1.1) h
    have hN : signedSliceNegativeSupport I plus minus hcount e σ = S.1.2 := by
      exact congrArg (fun T : SignedSlicePoint I plus minus ↦ T.1.2) h
    constructor
    · apply Finset.map_injective eI
      calc
        ((signedPositiveSlots I.card plus minus hcount).map σ.toEmbedding).map eI =
            signedSlicePositiveSupport I plus minus hcount e σ := by
          rw [Finset.map_map, signedSlicePositiveSupport_eq_slots_map]
          rfl
        _ = S.1.1 := hP
        _ = (signedSupportSlots I S.1.1 e).map eI :=
          (map_signedSupportSlots I S.1.1 e hPI).symm
    · apply Finset.map_injective eI
      calc
        ((signedNegativeSlots I.card plus minus hcount).map σ.toEmbedding).map eI =
            signedSliceNegativeSupport I plus minus hcount e σ := by
          rw [Finset.map_map, signedSliceNegativeSupport_eq_slots_map]
          rfl
        _ = S.1.2 := hN
        _ = (signedSupportSlots I S.1.2 e).map eI :=
          (map_signedSupportSlots I S.1.2 e hNI).symm
  · rintro ⟨hP, hN⟩
    apply Subtype.ext
    apply Prod.ext
    · change signedSlicePositiveSupport I plus minus hcount e σ = S.1.1
      rw [signedSlicePositiveSupport_eq_slots_map]
      change (signedPositiveSlots I.card plus minus hcount).map
        (σ.toEmbedding.trans eI) = S.1.1
      rw [← Finset.map_map, hP]
      exact map_signedSupportSlots I S.1.1 e hPI
    · change signedSliceNegativeSupport I plus minus hcount e σ = S.1.2
      rw [signedSliceNegativeSupport_eq_slots_map]
      change (signedNegativeSlots I.card plus minus hcount).map
        (σ.toEmbedding.trans eI) = S.1.2
      rw [← Finset.map_map, hN]
      exact map_signedSupportSlots I S.1.2 e hNI

/-- All fibers of the signed-slice permutation decoder have equal
cardinality.  Left multiplication by a suitable two-colour orbit
permutation gives the explicit equivalence of fibers. -/
lemma card_signedSliceDecode_fiber_eq (I : Finset α) (plus minus : ℕ)
    (hcount : plus + minus ≤ I.card) (e : Fin I.card ≃ ↑I)
    (S T : SignedSlicePoint I plus minus) :
    Nat.card {σ : Equiv.Perm (Fin I.card) //
        signedSliceDecode I plus minus hcount e σ = S} =
      Nat.card {σ : Equiv.Perm (Fin I.card) //
        signedSliceDecode I plus minus hcount e σ = T} := by
  classical
  rcases mem_signedSlice.mp S.2 with ⟨hSPI, hSNI, hSPN, hSPcard, hSNcard⟩
  rcases mem_signedSlice.mp T.2 with ⟨hTPI, hTNI, hTPN, hTPcard, hTNcard⟩
  let SP := signedSupportSlots I S.1.1 e
  let SN := signedSupportSlots I S.1.2 e
  let TP := signedSupportSlots I T.1.1 e
  let TN := signedSupportSlots I T.1.2 e
  have hSdisj : Disjoint SP SN := signedSupportSlots_disjoint I S.1.1 S.1.2 e hSPN
  have hTdisj : Disjoint TP TN := signedSupportSlots_disjoint I T.1.1 T.1.2 e hTPN
  have hPcard : SP.card = TP.card := by
    simp [SP, TP, card_signedSupportSlots I S.1.1 e hSPI,
      card_signedSupportSlots I T.1.1 e hTPI, hSPcard, hTPcard]
  have hNcard : SN.card = TN.card := by
    simp [SN, TN, card_signedSupportSlots I S.1.2 e hSNI,
      card_signedSupportSlots I T.1.2 e hTNI, hSNcard, hTNcard]
  obtain ⟨ρ, hρP, hρN⟩ :=
    exists_perm_map_disjoint_pair SP SN TP TN hSdisj hTdisj hPcard hNcard
  have hρP_inv : TP.map ρ.symm.toEmbedding = SP := by
    rw [← hρP, Finset.map_map]
    simp
  have hρN_inv : TN.map ρ.symm.toEmbedding = SN := by
    rw [← hρN, Finset.map_map]
    simp
  let E : {σ : Equiv.Perm (Fin I.card) //
        signedSliceDecode I plus minus hcount e σ = S} ≃
      {σ : Equiv.Perm (Fin I.card) //
        signedSliceDecode I plus minus hcount e σ = T} := {
    toFun := fun σ ↦ ⟨ρ * σ.1, by
      apply (signedSliceDecode_eq_iff_slots I plus minus hcount e _ T).2
      have hσ := (signedSliceDecode_eq_iff_slots I plus minus hcount e σ.1 S).1 σ.2
      constructor
      · calc
          (signedPositiveSlots I.card plus minus hcount).map
              (ρ * σ.1).toEmbedding =
              ((signedPositiveSlots I.card plus minus hcount).map
                σ.1.toEmbedding).map ρ.toEmbedding := by
                rw [Finset.map_map]
                rfl
          _ = SP.map ρ.toEmbedding := by rw [hσ.1]
          _ = TP := hρP
      · calc
          (signedNegativeSlots I.card plus minus hcount).map
              (ρ * σ.1).toEmbedding =
              ((signedNegativeSlots I.card plus minus hcount).map
                σ.1.toEmbedding).map ρ.toEmbedding := by
                rw [Finset.map_map]
                rfl
          _ = SN.map ρ.toEmbedding := by rw [hσ.2]
          _ = TN := hρN⟩
    invFun := fun τ ↦ ⟨ρ⁻¹ * τ.1, by
      apply (signedSliceDecode_eq_iff_slots I plus minus hcount e _ S).2
      have hτ := (signedSliceDecode_eq_iff_slots I plus minus hcount e τ.1 T).1 τ.2
      constructor
      · calc
          (signedPositiveSlots I.card plus minus hcount).map
              (ρ⁻¹ * τ.1).toEmbedding =
              ((signedPositiveSlots I.card plus minus hcount).map
                τ.1.toEmbedding).map ρ.symm.toEmbedding := by
                rw [Finset.map_map]
                rfl
          _ = TP.map ρ.symm.toEmbedding := by rw [hτ.1]
          _ = SP := hρP_inv
      · calc
          (signedNegativeSlots I.card plus minus hcount).map
              (ρ⁻¹ * τ.1).toEmbedding =
              ((signedNegativeSlots I.card plus minus hcount).map
                τ.1.toEmbedding).map ρ.symm.toEmbedding := by
                rw [Finset.map_map]
                rfl
          _ = TN.map ρ.symm.toEmbedding := by rw [hτ.2]
          _ = SN := hρN_inv⟩
    left_inv := by
      intro σ
      apply Subtype.ext
      simp
    right_inv := by
      intro τ
      apply Subtype.ext
      simp
  }
  exact Nat.card_congr E

/-- Every finite type is the disjoint union of the fibers of a map. -/
def totalEquivSigmaFiber {A B : Type*} (f : A → B) :
    A ≃ Σ b, {a : A // f a = b} where
  toFun a := ⟨f a, a, rfl⟩
  invFun a := a.2.1
  left_inv _ := rfl
  right_inv a := by
    rcases a with ⟨b, a, ha⟩
    subst b
    rfl

/-- Exact cardinality of every fiber of the signed-slice decoder. -/
lemma card_signedSliceDecode_fiber (I : Finset α) (plus minus : ℕ)
    (hcount : plus + minus ≤ I.card) (e : Fin I.card ≃ ↑I)
    (S : SignedSlicePoint I plus minus) :
    Nat.card {σ : Equiv.Perm (Fin I.card) //
        signedSliceDecode I plus minus hcount e σ = S} =
      plus.factorial * minus.factorial *
        (I.card - plus - minus).factorial := by
  classical
  let d := signedSliceDecode I plus minus hcount e
  let c := Nat.card {σ : Equiv.Perm (Fin I.card) // d σ = S}
  have htotal : Nat.card (Equiv.Perm (Fin I.card)) =
      Nat.card (SignedSlicePoint I plus minus) * c := by
    calc
      Nat.card (Equiv.Perm (Fin I.card)) =
          Nat.card (Σ T : SignedSlicePoint I plus minus,
            {σ : Equiv.Perm (Fin I.card) // d σ = T}) :=
        Nat.card_congr (totalEquivSigmaFiber d)
      _ = ∑ T : SignedSlicePoint I plus minus,
          Nat.card {σ : Equiv.Perm (Fin I.card) // d σ = T} :=
        Nat.card_sigma
      _ = ∑ _T : SignedSlicePoint I plus minus, c := by
        apply Finset.sum_congr rfl
        intro T _
        exact card_signedSliceDecode_fiber_eq I plus minus hcount e T S
      _ = Nat.card (SignedSlicePoint I plus minus) * c := by
        rw [Nat.card_eq_fintype_card]
        simp
  have hplus : plus ≤ I.card :=
    le_trans (Nat.le_add_right plus minus) hcount
  have hminus : minus ≤ I.card - plus := by omega
  let factor := plus.factorial * minus.factorial *
    (I.card - plus - minus).factorial
  have hfactorial : Nat.card (SignedSlicePoint I plus minus) * factor =
      I.card.factorial := by
    rw [Nat.card_eq_fintype_card, card_signedSlicePoint]
    dsimp [factor]
    calc
      (I.card.choose plus * (I.card - plus).choose minus) *
          (plus.factorial * minus.factorial *
            (I.card - plus - minus).factorial) =
          (I.card.choose plus * plus.factorial) *
            ((I.card - plus).choose minus * minus.factorial *
              (I.card - plus - minus).factorial) := by ring
      _ = (I.card.choose plus * plus.factorial) *
          (I.card - plus).factorial := by
        rw [Nat.choose_mul_factorial_mul_factorial hminus]
      _ = I.card.factorial := by
        exact Nat.choose_mul_factorial_mul_factorial hplus
  have hperm : Nat.card (Equiv.Perm (Fin I.card)) = I.card.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have hspos : 0 < Nat.card (SignedSlicePoint I plus minus) := by
    rw [Nat.card_eq_fintype_card]
    let : Nonempty (SignedSlicePoint I plus minus) :=
      signedSlicePoint_nonempty hcount
    exact Fintype.card_pos
  change c = factor
  apply Nat.eq_of_mul_eq_mul_left hspos
  calc
    Nat.card (SignedSlicePoint I plus minus) * c =
        Nat.card (Equiv.Perm (Fin I.card)) := htotal.symm
    _ = I.card.factorial := hperm
    _ = Nat.card (SignedSlicePoint I plus minus) * factor := hfactorial.symm

/-- A finite map with fibers of cardinality `c` pushes counting measure
forward to `c` times counting measure. -/
lemma sum_comp_eq_card_fiber_mul_sum {A B : Type*} [Fintype A] [Fintype B]
    (d : A → B) (c : ℕ)
    (hcard : ∀ b, Nat.card {a : A // d a = b} = c)
    (g : B → ℝ) :
    ∑ a, g (d a) = (c : ℝ) * ∑ b, g b := by
  classical
  calc
    ∑ a, g (d a) =
        ∑ b : B, ∑ a ∈ (Finset.univ : Finset A) with d a = b, g b :=
      (Finset.sum_fiberwise' Finset.univ d g).symm
    _ = ∑ b : B, (c : ℝ) * g b := by
      apply Finset.sum_congr rfl
      intro b _
      have hfilter : ((Finset.univ : Finset A).filter fun a ↦ d a = b).card = c := by
        rw [← hcard b, Nat.card_eq_fintype_card]
        simp [Fintype.card_subtype]
      simp [hfilter]
    _ = (c : ℝ) * ∑ b : B, g b := by rw [Finset.mul_sum]

/-- A product-decoder fiber is the dependent product of its one-bucket
fibers. -/
noncomputable def productSignedSliceDecodeFiberEquiv [Fintype κ]
    [DecidableEq κ] (P : BucketPartition α κ) (plus minus : κ → ℕ)
    (hcount : ∀ k, plus k + minus k ≤ (P.fiber k).card)
    (e : ∀ k, Fin (P.fiber k).card ≃ ↑(P.fiber k))
    (S : ProductSignedSlicePoint P plus minus) :
    {σ : ProductSignedSliceSampler P //
      productSignedSliceDecode P plus minus hcount e σ = S} ≃
      ∀ k, {τ : Equiv.Perm (Fin (P.fiber k).card) //
        signedSliceDecode (P.fiber k) (plus k) (minus k)
          (hcount k) (e k) τ = S k} where
  toFun σ k := ⟨σ.1 k, by
    have hk := congrArg (fun T : ProductSignedSlicePoint P plus minus ↦ T k) σ.2
    simpa [productSignedSliceDecode] using hk⟩
  invFun τ := ⟨fun k ↦ (τ k).1, by
    funext k
    exact (τ k).2⟩
  left_inv σ := by
    apply Subtype.ext
    funext k
    rfl
  right_inv τ := by
    funext k
    apply Subtype.ext
    rfl

/-- The common fiber factor of the product signed-slice decoder. -/
def productSignedSliceFiberFactor [Fintype κ] [DecidableEq κ]
    (P : BucketPartition α κ) (plus minus : κ → ℕ) : ℕ :=
  ∏ k, (plus k).factorial * (minus k).factorial *
    ((P.fiber k).card - plus k - minus k).factorial

lemma productSignedSliceFiberFactor_pos [Fintype κ] [DecidableEq κ]
    (P : BucketPartition α κ) (plus minus : κ → ℕ) :
    0 < productSignedSliceFiberFactor P plus minus := by
  apply Finset.prod_pos
  intro k _
  positivity

/-- Exact common fiber cardinality for the product decoder. -/
lemma card_productSignedSliceDecode_fiber [Fintype κ] [DecidableEq κ]
    (P : BucketPartition α κ) (plus minus : κ → ℕ)
    (hcount : ∀ k, plus k + minus k ≤ (P.fiber k).card)
    (e : ∀ k, Fin (P.fiber k).card ≃ ↑(P.fiber k))
    (S : ProductSignedSlicePoint P plus minus) :
    Nat.card {σ : ProductSignedSliceSampler P //
      productSignedSliceDecode P plus minus hcount e σ = S} =
        productSignedSliceFiberFactor P plus minus := by
  rw [Nat.card_congr
    (productSignedSliceDecodeFiberEquiv P plus minus hcount e S), Nat.card_pi]
  apply Finset.prod_congr rfl
  intro k _
  exact card_signedSliceDecode_fiber (P.fiber k) (plus k) (minus k)
    (hcount k) (e k) (S k)

/-- Normalizing a positive constant-fiber pushforward preserves uniform
expectation exactly. -/
lemma uniformExpectation_comp_of_card_fiber {A B : Type*}
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (d : A → B) (c : ℕ) (hc : 0 < c)
    (hcard : ∀ b, Nat.card {a : A // d a = b} = c)
    (g : B → ℝ) :
    Concentration.uniformExpectation (fun a ↦ g (d a)) =
      Concentration.uniformExpectation g := by
  classical
  have hsum := sum_comp_eq_card_fiber_mul_sum d c hcard g
  have hden : (Fintype.card A : ℝ) = c * Fintype.card B := by
    simpa using sum_comp_eq_card_fiber_mul_sum d c hcard (fun _ ↦ (1 : ℝ))
  rw [Concentration.uniformExpectation, Concentration.uniformExpectation, hsum, hden]
  exact mul_div_mul_left _ _ (by exact_mod_cast hc.ne')

/-- The analogous constant-fiber identity for uniform event probability. -/
lemma uniformProbability_comp_of_card_fiber {A B : Type*}
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (d : A → B) (c : ℕ) (hc : 0 < c)
    (hcard : ∀ b, Nat.card {a : A // d a = b} = c)
    (Q : B → Prop) :
    Concentration.uniformProbability (fun a ↦ Q (d a)) =
      Concentration.uniformProbability Q := by
  classical
  have hden : (Fintype.card A : ℝ) = c * Fintype.card B := by
    simpa using sum_comp_eq_card_fiber_mul_sum d c hcard (fun _ ↦ (1 : ℝ))
  have hnum :
      (((Finset.univ : Finset A).filter fun a ↦ Q (d a)).card : ℝ) =
        c * (((Finset.univ : Finset B).filter Q).card : ℝ) := by
    simpa using sum_comp_eq_card_fiber_mul_sum d c hcard
      (fun b ↦ if Q b then (1 : ℝ) else 0)
  rw [Concentration.uniformProbability, Concentration.uniformProbability, hnum, hden]
  exact mul_div_mul_left _ _ (by exact_mod_cast hc.ne')

/-- Exact uniform-law identification for the product sampler. -/
lemma uniformExpectation_productSignedSliceDecode [Fintype κ] [DecidableEq κ]
    (P : BucketPartition α κ) (plus minus : κ → ℕ)
    (hcount : ∀ k, plus k + minus k ≤ (P.fiber k).card)
    (e : ∀ k, Fin (P.fiber k).card ≃ ↑(P.fiber k))
    (g : ProductSignedSlicePoint P plus minus → ℝ) :
    Concentration.uniformExpectation
        (fun σ ↦ g (productSignedSliceDecode P plus minus hcount e σ)) =
      Concentration.uniformExpectation g := by
  classical
  let : Nonempty (ProductSignedSlicePoint P plus minus) :=
    productSignedSlicePoint_nonempty P plus minus hcount
  exact uniformExpectation_comp_of_card_fiber
    (productSignedSliceDecode P plus minus hcount e)
    (productSignedSliceFiberFactor P plus minus)
    (productSignedSliceFiberFactor_pos P plus minus)
    (card_productSignedSliceDecode_fiber P plus minus hcount e) g

lemma uniformProbability_productSignedSliceDecode [Fintype κ] [DecidableEq κ]
    (P : BucketPartition α κ) (plus minus : κ → ℕ)
    (hcount : ∀ k, plus k + minus k ≤ (P.fiber k).card)
    (e : ∀ k, Fin (P.fiber k).card ≃ ↑(P.fiber k))
    (Q : ProductSignedSlicePoint P plus minus → Prop) :
    Concentration.uniformProbability
        (fun σ ↦ Q (productSignedSliceDecode P plus minus hcount e σ)) =
      Concentration.uniformProbability Q := by
  classical
  let : Nonempty (ProductSignedSlicePoint P plus minus) :=
    productSignedSlicePoint_nonempty P plus minus hcount
  exact uniformProbability_comp_of_card_fiber
    (productSignedSliceDecode P plus minus hcount e)
    (productSignedSliceFiberFactor P plus minus)
    (productSignedSliceFiberFactor_pos P plus minus)
    (card_productSignedSliceDecode_fiber P plus minus hcount e) Q

end Slices
end BooleanSlices
end Erdos88

end

/-! ### Upstream module `ErdosProblems/Erdos88/PermutationConcentration.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

open _root_.MeasureTheory _root_.Real

namespace Erdos88
namespace FiniteSliceConcentration

variable {β : Type*} [Fintype β] [Nonempty β]

/-- Hoeffding's lemma for the uniform distribution on a finite type, in the
unnormalized sum form used by the recursive permutation sampler. -/
lemma finite_uniform_centered_exp_le (g : β → ℝ) (a lam : ℝ)
    (ha : 0 ≤ a) (hpair : ∀ x y, |g x - g y| ≤ a) :
    ∑ x, Real.exp (lam *
        (Concentration.uniformExpectation g - g x)) ≤
      Fintype.card β * Real.exp (a ^ 2 * lam ^ 2 / 2) := by
  let : MeasurableSpace β := ⊤
  let p : PMF β := PMF.uniformOfFintype β
  let μ : Measure β := p.toMeasure
  let m : ℝ := Concentration.uniformExpectation g
  let X : β → ℝ := fun x => m - g x
  have hcard : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  have hmean : ∫ x, g x ∂μ = m := by
    calc
      ∫ x, g x ∂μ = ∑ x, (p x).toReal • g x := by
        simpa [μ] using PMF.integral_eq_sum p g
      _ = ∑ x, (Fintype.card β : ℝ)⁻¹ * g x := by
        apply Finset.sum_congr rfl
        intro x _
        simp [p, ENNReal.toReal_inv]
      _ = (∑ x, g x) / Fintype.card β := by
        rw [← Finset.mul_sum]
        rw [div_eq_mul_inv]
        ring
      _ = m := by rfl
  have hXmean : ∫ x, X x ∂μ = 0 := by
    simp only [X]
    rw [integral_sub (integrable_const _) (by fun_prop), integral_const, hmean]
    simp [μ]
  have hm_lower : ∀ x, g x - a ≤ m := by
    intro x
    dsimp [m, Concentration.uniformExpectation]
    apply (le_div_iff₀ hcard).2
    have hs : ∑ y : β, (g x - a) ≤ ∑ y : β, g y := by
      apply Finset.sum_le_sum
      intro y _
      have := hpair x y
      rw [abs_le] at this
      linarith
    calc
      (g x - a) * Fintype.card β = ∑ _y : β, (g x - a) := by
        simp
        ring
      _ ≤ ∑ y : β, g y := hs
  have hm_upper : ∀ x, m ≤ g x + a := by
    intro x
    dsimp [m, Concentration.uniformExpectation]
    apply (div_le_iff₀ hcard).2
    have hs : ∑ y : β, g y ≤ ∑ y : β, (g x + a) := by
      apply Finset.sum_le_sum
      intro y _
      have := hpair y x
      rw [abs_le] at this
      linarith
    calc
      ∑ y : β, g y ≤ ∑ _y : β, (g x + a) := hs
      _ = (g x + a) * Fintype.card β := by
        simp
        ring
  have hbound : ∀ x, X x ∈ Set.Icc (-a) a := by
    intro x
    exact ⟨by dsimp [X]; linarith [hm_lower x],
      by dsimp [X]; linarith [hm_upper x]⟩
  have hsg : ProbabilityTheory.HasSubgaussianMGF X
      ((‖a - (-a)‖₊ / 2) ^ 2) μ :=
    ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (by fun_prop) (Filter.Eventually.of_forall hbound) hXmean
  have hparam : ((‖a - (-a)‖₊ / 2) ^ 2) = (Real.toNNReal a) ^ 2 := by
    rw [sub_neg_eq_add, Real.nnnorm_of_nonneg (add_nonneg ha ha)]
    rw [Real.toNNReal_of_nonneg ha]
    congr 1
    apply NNReal.eq
    simp
  have hmgf := hsg.mgf_le lam
  have hmgf_integral :
      ∫ x, Real.exp (lam * X x) ∂μ ≤
        Real.exp (a ^ 2 * lam ^ 2 / 2) := by
    rw [ProbabilityTheory.mgf] at hmgf
    rw [hparam] at hmgf
    simpa [ha] using hmgf
  have hint :
      ∫ x, Real.exp (lam * X x) ∂μ =
        (∑ x, Real.exp (lam * X x)) / Fintype.card β := by
    calc
      ∫ x, Real.exp (lam * X x) ∂μ =
          ∑ x, (p x).toReal • Real.exp (lam * X x) := by
        simpa [μ] using PMF.integral_eq_sum p (fun x => Real.exp (lam * X x))
      _ = ∑ x, (Fintype.card β : ℝ)⁻¹ * Real.exp (lam * X x) := by
        apply Finset.sum_congr rfl
        intro x _
        simp [p, ENNReal.toReal_inv]
      _ = (∑ x, Real.exp (lam * X x)) / Fintype.card β := by
        rw [← Finset.mul_sum]
        rw [div_eq_mul_inv]
        ring
  have hmgf' :
      (∑ x, Real.exp (lam * (m - g x))) / Fintype.card β ≤
        Real.exp (a ^ 2 * lam ^ 2 / 2) := by
    rw [← hint]
    exact hmgf_integral
  simpa [m, mul_comm] using (div_le_iff₀ hcard).1 hmgf'

lemma sum_perm_decompose {N : ℕ} (g : Equiv.Perm (Fin (N + 1)) → ℝ) :
    ∑ σ, g σ = ∑ p : Fin (N + 1), ∑ e : Equiv.Perm (Fin N),
      g (Equiv.Perm.decomposeFin.symm (p, e)) := by
  rw [Finset.univ_perm_fin_succ, Finset.sum_map]
  rw [Fintype.sum_prod_type]
  rfl

/-- The `p`-branch of the standard decomposition of a permutation of
`Fin (N+1)`. -/
def permBranchEquiv {N : ℕ} (p : Fin (N + 1)) :
    Equiv.Perm (Fin N) ≃
      {σ : Equiv.Perm (Fin (N + 1)) // σ 0 = p} where
  toFun e := ⟨Equiv.Perm.decomposeFin.symm (p, e), by simp⟩
  invFun σ := (Equiv.Perm.decomposeFin σ.1).2
  left_inv e := by
    have h := Equiv.Perm.decomposeFin.apply_symm_apply (p, e)
    exact congr_arg Prod.snd h
  right_inv σ := by
    apply Subtype.ext
    apply Equiv.Perm.decomposeFin.injective
    rw [Equiv.Perm.decomposeFin.apply_symm_apply]
    have hfirst : σ.1 0 = (Equiv.Perm.decomposeFin σ.1).1 := by
      calc
        σ.1 0 = (Equiv.Perm.decomposeFin.symm
            (Equiv.Perm.decomposeFin σ.1)) 0 :=
          (congrArg (fun τ : Equiv.Perm (Fin (N + 1)) => τ 0)
            (Equiv.Perm.decomposeFin.symm_apply_apply σ.1)).symm
        _ = (Equiv.Perm.decomposeFin σ.1).1 :=
          Equiv.Perm.decomposeFin_symm_apply_zero _ _
    apply Prod.ext
    · exact σ.2.symm.trans hfirst
    · rfl

/-- Left multiplication by `(p q)` identifies the `p` and `q` branches. -/
def permBranchLeftSwapEquiv {N : ℕ} (p q : Fin (N + 1)) :
    {σ : Equiv.Perm (Fin (N + 1)) // σ 0 = p} ≃
      {σ : Equiv.Perm (Fin (N + 1)) // σ 0 = q} where
  toFun σ := ⟨Equiv.swap p q * σ.1, by
    simp [Equiv.Perm.mul_apply, σ.2]⟩
  invFun σ := ⟨Equiv.swap p q * σ.1, by
    simp [Equiv.Perm.mul_apply, σ.2]⟩
  left_inv σ := by
    apply Subtype.ext
    simp
  right_inv σ := by
    apply Subtype.ext
    simp

/-- The tail-permutation coupling between two possible first choices. -/
def permBranchSwapEquiv {N : ℕ} (p q : Fin (N + 1)) :
    Equiv.Perm (Fin N) ≃ Equiv.Perm (Fin N) :=
  (permBranchEquiv p).trans
    ((permBranchLeftSwapEquiv p q).trans (permBranchEquiv q).symm)

lemma permBranchSwapEquiv_spec {N : ℕ} (p q : Fin (N + 1))
    (e : Equiv.Perm (Fin N)) :
    Equiv.Perm.decomposeFin.symm (q, permBranchSwapEquiv p q e) =
      Equiv.swap p q * Equiv.Perm.decomposeFin.symm (p, e) := by
  change ((permBranchEquiv q)
      ((permBranchEquiv q).symm
        ((permBranchLeftSwapEquiv p q) ((permBranchEquiv p) e)))).1 =
    (permBranchLeftSwapEquiv p q (permBranchEquiv p e)).1
  rw [Equiv.apply_symm_apply]

/-- Switching two possible first images couples their conditional branches;
hence a switch-Lipschitz statistic has branch means at distance at most `a`. -/
lemma permBranchExpectation_diff_le {N : ℕ}
    (F : Equiv.Perm (Fin (N + 1)) → ℝ) (a : ℝ)
    (_ha : 0 ≤ a)
    (hswitch : ∀ (σ : Equiv.Perm (Fin (N + 1))) p q,
      |F σ - F (Equiv.swap p q * σ)| ≤ a)
    (p q : Fin (N + 1)) :
    |Concentration.uniformExpectation
          (fun e : Equiv.Perm (Fin N) =>
            F (Equiv.Perm.decomposeFin.symm (p, e))) -
      Concentration.uniformExpectation
          (fun e : Equiv.Perm (Fin N) =>
            F (Equiv.Perm.decomposeFin.symm (q, e)))| ≤ a := by
  classical
  let c : ℝ := Fintype.card (Equiv.Perm (Fin N))
  have hc : 0 < c := by
    dsimp [c]
    exact_mod_cast Fintype.card_pos
  rw [Concentration.uniformExpectation, Concentration.uniformExpectation,
    ← sub_div]
  rw [← (permBranchSwapEquiv p q).sum_comp
    (fun e : Equiv.Perm (Fin N) =>
      F (Equiv.Perm.decomposeFin.symm (q, e)))]
  rw [← Finset.sum_sub_distrib, abs_div]
  calc
    |∑ e : Equiv.Perm (Fin N),
        (F (Equiv.Perm.decomposeFin.symm (p, e)) -
          F (Equiv.Perm.decomposeFin.symm
            (q, permBranchSwapEquiv p q e)))| / |c| ≤
        (∑ e : Equiv.Perm (Fin N),
          |F (Equiv.Perm.decomposeFin.symm (p, e)) -
            F (Equiv.Perm.decomposeFin.symm
              (q, permBranchSwapEquiv p q e))|) / |c| := by
      gcongr
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (∑ _e : Equiv.Perm (Fin N), a) / |c| := by
      gcongr with e
      rw [permBranchSwapEquiv_spec]
      exact hswitch _ p q
    _ = a := by
      rw [abs_of_pos hc]
      simp [c, hc.ne']

/-- A transposition of two tail images in a fixed branch is a transposition
of the corresponding two full images. -/
lemma decomposeFin_tail_swap {N : ℕ} (p : Fin (N + 1))
    (u v : Fin N) (e : Equiv.Perm (Fin N)) :
    Equiv.Perm.decomposeFin.symm (p, Equiv.swap u v * e) =
      Equiv.swap (Equiv.swap 0 p u.succ) (Equiv.swap 0 p v.succ) *
        Equiv.Perm.decomposeFin.symm (p, e) := by
  let ι : Fin N → Fin (N + 1) := fun x => Equiv.swap 0 p x.succ
  have hι : Function.Injective ι := by
    intro x y hxy
    exact Fin.succ_injective N ((Equiv.swap 0 p).injective hxy)
  have hιp (x : Fin N) : ι x ≠ p := by
    intro hx
    have hx' : x.succ = 0 := (Equiv.swap 0 p).injective (by
      simpa [ι] using hx)
    exact Fin.succ_ne_zero x hx'
  ext i
  refine Fin.cases ?_ (fun x => ?_) i
  · simp only [Equiv.Perm.decomposeFin_symm_apply_zero,
      Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (hιp u).symm (hιp v).symm]
  · simp only [Equiv.Perm.decomposeFin_symm_apply_succ,
      Equiv.Perm.mul_apply]
    by_cases hxu : e x = u
    · simp [hxu]
    by_cases hxv : e x = v
    · simp [hxv]
    · have hιu : ι (e x) ≠ ι u := fun h => hxu (hι h)
      have hιv : ι (e x) ≠ ι v := fun h => hxv (hι h)
      rw [Equiv.swap_apply_of_ne_of_ne hxu hxv]
      rw [Equiv.swap_apply_of_ne_of_ne hιu hιv]

/-- A recursive certificate for the first `L` exposure steps of a uniform
permutation. At a successor step every conditional branch has a certificate,
and any two branch conditional means are at distance at most `a`. -/
noncomputable def PermRevealBounded :
    (N L : ℕ) → (Equiv.Perm (Fin N) → ℝ) → ℝ → Prop
  | _N, 0, F, _ => ∀ σ τ, F σ = F τ
  | 0, _ + 1, _, _ => False
  | N + 1, L + 1, F, a =>
      (∀ p : Fin (N + 1),
        PermRevealBounded N L
          (fun e => F (Equiv.Perm.decomposeFin.symm (p, e))) a) ∧
      (∀ p q : Fin (N + 1),
        |Concentration.uniformExpectation
              (fun e : Equiv.Perm (Fin N) =>
                F (Equiv.Perm.decomposeFin.symm (p, e))) -
          Concentration.uniformExpectation
              (fun e : Equiv.Perm (Fin N) =>
                F (Equiv.Perm.decomposeFin.symm (q, e)))| ≤ a)

/-- Prefix-dependence together with left-transposition Lipschitzness produces
the recursive reveal certificate. -/
theorem permRevealBounded_of_prefix_of_switch :
    ∀ {L N : ℕ} (hLN : L ≤ N) (F : Equiv.Perm (Fin N) → ℝ) (a : ℝ),
      (∀ σ τ, (∀ i : Fin L,
          σ (Fin.castLE hLN i) = τ (Fin.castLE hLN i)) → F σ = F τ) →
      (∀ σ p q, |F σ - F (Equiv.swap p q * σ)| ≤ a) →
      PermRevealBounded N L F a := by
  intro L
  induction L with
  | zero =>
      intro N hLN F a hprefix hswitch
      simp only [PermRevealBounded]
      intro σ τ
      exact hprefix σ τ (fun i => Fin.elim0 i)
  | succ L ih =>
      intro N hLN F a hprefix hswitch
      cases N with
      | zero => omega
      | succ N =>
          change (∀ p : Fin (N + 1),
              PermRevealBounded N L
                (fun e => F (Equiv.Perm.decomposeFin.symm (p, e))) a) ∧ _
          constructor
          · intro p
            apply ih (Nat.le_of_succ_le_succ hLN)
            · intro e₁ e₂ he
              apply hprefix
              intro i
              refine Fin.cases ?_ (fun j => ?_) i
              · have hcast : Fin.castLE hLN (0 : Fin (L + 1)) =
                    (0 : Fin (N + 1)) := by apply Fin.ext; rfl
                rw [hcast]
                simp
              · have hcast : Fin.castLE hLN (Fin.succ j) =
                    Fin.succ (Fin.castLE (Nat.le_of_succ_le_succ hLN) j) := by
                  apply Fin.ext
                  rfl
                rw [hcast]
                simp only [Equiv.Perm.decomposeFin_symm_apply_succ]
                rw [he j]
            · intro e u v
              rw [decomposeFin_tail_swap]
              exact hswitch _ _ _
          · exact permBranchExpectation_diff_le F a
              (le_trans (abs_nonneg _) (hswitch 1 0 0)) hswitch

/-- Exact exponential-moment Azuma bound for a certified `L`-step uniform
permutation reveal. -/
theorem permReveal_exp_moment_bound :
    ∀ (L N : ℕ) (F : Equiv.Perm (Fin N) → ℝ) (a lam : ℝ),
      0 ≤ a → PermRevealBounded N L F a →
      ∑ σ, Real.exp (lam * (Concentration.uniformExpectation F - F σ)) ≤
        Fintype.card (Equiv.Perm (Fin N)) *
          Real.exp ((L : ℝ) * a ^ 2 * lam ^ 2 / 2) := by
  intro L
  induction L with
  | zero =>
      intro N F a lam ha hcert
      classical
      simp only [PermRevealBounded] at hcert
      let σ₀ : Equiv.Perm (Fin N) := 1
      have hconst : ∀ σ, F σ = F σ₀ := fun σ => hcert σ σ₀
      have hmean : Concentration.uniformExpectation F = F σ₀ := by
        rw [Concentration.uniformExpectation]
        simp_rw [hconst]
        simp
      simp [hmean, hconst]
  | succ L ih =>
      intro N F a lam ha hcert
      cases N with
      | zero => simp [PermRevealBounded] at hcert
      | succ N =>
          classical
          rcases hcert with ⟨htail, hbranch⟩
          let B : Fin (N + 1) → ℝ := fun p =>
            Concentration.uniformExpectation
              (fun e : Equiv.Perm (Fin N) =>
                F (Equiv.Perm.decomposeFin.symm (p, e)))
          have hglobal : Concentration.uniformExpectation B =
              Concentration.uniformExpectation F := by
            rw [Concentration.uniformExpectation, Concentration.uniformExpectation]
            rw [show (∑ p, B p) =
                (∑ σ : Equiv.Perm (Fin (N + 1)), F σ) /
                  Fintype.card (Equiv.Perm (Fin N)) by
              simp_rw [B, Concentration.uniformExpectation]
              rw [← Finset.sum_div]
              congr 1
              exact (sum_perm_decompose F).symm]
            simp only [Fintype.card_fin, Fintype.card_perm]
            rw [Nat.factorial_succ]
            push_cast
            field_simp
          have houter :
              ∑ p : Fin (N + 1),
                  Real.exp (lam * (Concentration.uniformExpectation F - B p)) ≤
                Fintype.card (Fin (N + 1)) *
                  Real.exp (a ^ 2 * lam ^ 2 / 2) := by
            rw [← hglobal]
            exact finite_uniform_centered_exp_le B a lam ha hbranch
          have hinner (p : Fin (N + 1)) :
              ∑ e : Equiv.Perm (Fin N),
                  Real.exp (lam * (B p -
                    F (Equiv.Perm.decomposeFin.symm (p, e)))) ≤
                Fintype.card (Equiv.Perm (Fin N)) *
                  Real.exp ((L : ℝ) * a ^ 2 * lam ^ 2 / 2) := by
            exact ih N _ a lam ha (htail p)
          rw [sum_perm_decompose]
          calc
            ∑ p : Fin (N + 1), ∑ e : Equiv.Perm (Fin N),
                Real.exp (lam * (Concentration.uniformExpectation F -
                  F (Equiv.Perm.decomposeFin.symm (p, e)))) =
                ∑ p : Fin (N + 1),
                  (Real.exp (lam *
                    (Concentration.uniformExpectation F - B p)) *
                  ∑ e : Equiv.Perm (Fin N),
                    Real.exp (lam * (B p -
                      F (Equiv.Perm.decomposeFin.symm (p, e))))) := by
              apply Finset.sum_congr rfl
              intro p _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro e _
              rw [← Real.exp_add]
              congr 1
              ring
            _ ≤ ∑ p : Fin (N + 1),
                (Real.exp (lam *
                    (Concentration.uniformExpectation F - B p)) *
                  (Fintype.card (Equiv.Perm (Fin N)) *
                    Real.exp ((L : ℝ) * a ^ 2 * lam ^ 2 / 2))) := by
              apply Finset.sum_le_sum
              intro p _
              exact mul_le_mul_of_nonneg_left (hinner p) (Real.exp_nonneg _)
            _ = (Fintype.card (Equiv.Perm (Fin N)) *
                  Real.exp ((L : ℝ) * a ^ 2 * lam ^ 2 / 2)) *
                ∑ p : Fin (N + 1),
                  Real.exp (lam *
                    (Concentration.uniformExpectation F - B p)) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro p _
              ring
            _ ≤ (Fintype.card (Equiv.Perm (Fin N)) *
                  Real.exp ((L : ℝ) * a ^ 2 * lam ^ 2 / 2)) *
                (Fintype.card (Fin (N + 1)) *
                  Real.exp (a ^ 2 * lam ^ 2 / 2)) :=
              mul_le_mul_of_nonneg_left houter (by positivity)
            _ = Fintype.card (Equiv.Perm (Fin (N + 1))) *
                Real.exp (((L + 1 : ℕ) : ℝ) * a ^ 2 * lam ^ 2 / 2) := by
              simp only [Fintype.card_perm, Fintype.card_fin, Nat.factorial_succ]
              push_cast
              calc
                ((N.factorial : ℝ) *
                    Real.exp ((L : ℝ) * a ^ 2 * lam ^ 2 / 2)) *
                    (((N : ℝ) + 1) *
                      Real.exp (a ^ 2 * lam ^ 2 / 2)) =
                    (((N : ℝ) + 1) * (N.factorial : ℝ)) *
                      (Real.exp ((L : ℝ) * a ^ 2 * lam ^ 2 / 2) *
                        Real.exp (a ^ 2 * lam ^ 2 / 2)) := by ring
                _ = (((N : ℝ) + 1) * (N.factorial : ℝ)) *
                      Real.exp ((L : ℝ) * a ^ 2 * lam ^ 2 / 2 +
                        a ^ 2 * lam ^ 2 / 2) := by
                    rw [Real.exp_add]
                _ = (((N : ℝ) + 1) * (N.factorial : ℝ)) *
                      Real.exp (((L : ℝ) + 1) * a ^ 2 * lam ^ 2 / 2) := by
                    congr 1
                    ring_nf

end FiniteSliceConcentration
end Erdos88

end

/-! ### Upstream module `ErdosProblems/Erdos88/ProductPermutationConcentration.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

namespace Erdos88
namespace FiniteSliceConcentration

/-- Uniform averaging preserves a pointwise absolute-difference bound. -/
lemma abs_uniformExpectation_sub_uniformExpectation_le
    {β : Type*} [Fintype β] [Nonempty β]
    (f g : β → ℝ) (a : ℝ) (_ha : 0 ≤ a)
    (h : ∀ x, |f x - g x| ≤ a) :
    |Concentration.uniformExpectation f -
        Concentration.uniformExpectation g| ≤ a := by
  have hc : (0 : ℝ) < Fintype.card β := by
    exact_mod_cast Fintype.card_pos
  rw [Concentration.uniformExpectation, Concentration.uniformExpectation,
    ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hc]
  calc
    |∑ x : β, (f x - g x)| / Fintype.card β ≤
        (∑ x : β, |f x - g x|) / Fintype.card β := by
      gcongr
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (∑ _x : β, a) / Fintype.card β := by
      gcongr with x
      exact h x
    _ = a := by
      simp

/-- Separate the first coordinate of a dependent finite tuple when summing. -/
lemma sum_finTuple_cons {K : ℕ} {Ω : Fin (K + 1) → Type*}
    [∀ k, Fintype (Ω k)] (g : (∀ k, Ω k) → ℝ) :
    ∑ x, g x = ∑ x₀ : Ω 0, ∑ x : ∀ k : Fin K, Ω k.succ,
      g (Fin.cons x₀ x) := by
  rw [← (Fin.consEquiv Ω).sum_comp g]
  rw [Fintype.sum_prod_type]
  rfl

/-- Uniform expectation on a finite dependent tuple is iterated uniform
expectation after separating the first coordinate. -/
lemma uniformExpectation_finTuple_cons {K : ℕ}
    {Ω : Fin (K + 1) → Type*} [∀ k, Fintype (Ω k)]
    [∀ k, Nonempty (Ω k)] (g : (∀ k, Ω k) → ℝ) :
    Concentration.uniformExpectation g =
    Concentration.uniformExpectation (fun x : ∀ k : Fin K, Ω k.succ =>
        Concentration.uniformExpectation (fun x₀ : Ω 0 =>
          g (Fin.cons x₀ x))) := by
  simp only [Concentration.uniformExpectation]
  rw [sum_finTuple_cons, Finset.sum_comm]
  rw [Fintype.card_pi, Fintype.card_pi, Fin.prod_univ_succ]
  push_cast
  calc
    (∑ x : ∀ k : Fin K, Ω k.succ,
        ∑ x₀ : Ω 0, g (Fin.cons x₀ x)) /
          ((Fintype.card (Ω 0) : ℝ) *
            (∏ k : Fin K, (Fintype.card (Ω k.succ) : ℝ))) =
        ((∑ x : ∀ k : Fin K, Ω k.succ,
            ∑ x₀ : Ω 0, g (Fin.cons x₀ x)) /
              Fintype.card (Ω 0)) /
            (∏ k : Fin K, (Fintype.card (Ω k.succ) : ℝ)) := by
      rw [div_div]
    _ = (∑ x : ∀ k : Fin K, Ω k.succ,
          (∑ x₀ : Ω 0, g (Fin.cons x₀ x)) /
            Fintype.card (Ω 0)) /
        (∏ k : Fin K, (Fintype.card (Ω k.succ) : ℝ)) := by
      rw [Finset.sum_div]

/-- A tuple of independent permutations, one for each bucket. -/
abbrev PermutationProduct {K : ℕ} (N : Fin K → ℕ) :=
  ∀ k, Equiv.Perm (Fin (N k))

/-- A statistic on a product of permutations only uses the first `L k`
images in bucket `k`. -/
def PermutationProductPrefixDependent {K : ℕ}
    {N L : Fin K → ℕ} (hLN : ∀ k, L k ≤ N k)
    (F : PermutationProduct N → ℝ) : Prop :=
  ∀ σ τ, (∀ k (i : Fin (L k)),
    σ k (Fin.castLE (hLN k) i) = τ k (Fin.castLE (hLN k) i)) →
      F σ = F τ

/-- Changing one bucket permutation by a left transposition changes the
statistic by at most `a`.  The explicit second tuple avoids dependent
`Function.update` casts. -/
def PermutationProductSwitchLipschitz {K : ℕ} {N : Fin K → ℕ}
    (F : PermutationProduct N → ℝ) (a : ℝ) : Prop :=
  ∀ σ τ (k : Fin K) (p q : Fin (N k)),
    τ k = Equiv.swap p q * σ k →
    (∀ j, j ≠ k → τ j = σ j) →
    |F σ - F τ| ≤ a

/-- Exact exponential-moment tensorization for independent permutation
buckets.  Bucket `k` exposes its first `L k` images, so the total variance
proxy is `(∑ k, L k) * a²`. -/
theorem permutationProduct_exp_moment_bound :
    ∀ (K : ℕ) (N L : Fin K → ℕ) (hLN : ∀ k, L k ≤ N k)
      (F : PermutationProduct N → ℝ) (a lam : ℝ),
      0 ≤ a →
      PermutationProductPrefixDependent hLN F →
      PermutationProductSwitchLipschitz F a →
      ∑ σ, Real.exp (lam *
          (Concentration.uniformExpectation F - F σ)) ≤
        Fintype.card (PermutationProduct N) *
          Real.exp ((∑ k, (L k : ℝ)) * a ^ 2 * lam ^ 2 / 2) := by
  intro K
  induction K with
  | zero =>
      intro N L hLN F a lam ha hprefix hswitch
      let σ₀ : PermutationProduct N := fun k => Fin.elim0 k
      have hconst : ∀ σ, F σ = F σ₀ := by
        intro σ
        apply hprefix
        intro k
        exact Fin.elim0 k
      have hmean : Concentration.uniformExpectation F = F σ₀ := by
        rw [Concentration.uniformExpectation]
        simp_rw [hconst]
        simp
      simp [hmean, hconst]
  | succ K ih =>
      intro N L hLN F a lam ha hprefix hswitch
      let Ntail : Fin K → ℕ := fun k => N k.succ
      let Ltail : Fin K → ℕ := fun k => L k.succ
      let B : PermutationProduct Ntail → ℝ := fun τ =>
        Concentration.uniformExpectation (fun σ₀ : Equiv.Perm (Fin (N 0)) =>
          F (Fin.cons σ₀ τ))
      have hmean : Concentration.uniformExpectation F =
          Concentration.uniformExpectation B := by
        simpa only [B, Ntail] using uniformExpectation_finTuple_cons F
      have hBprefix : PermutationProductPrefixDependent
          (fun k => hLN k.succ) B := by
        intro σ τ hστ
        apply congrArg (fun f : Equiv.Perm (Fin (N 0)) → ℝ =>
          Concentration.uniformExpectation f)
        funext σ₀
        apply hprefix
        intro k
        refine Fin.cases ?_ (fun j => ?_) k
        · intro i
          rfl
        · intro i
          simpa [Ntail, Ltail] using hστ j i
      have hBswitch : PermutationProductSwitchLipschitz B a := by
        intro σ τ k p q hk hsame
        apply abs_uniformExpectation_sub_uniformExpectation_le _ _ a ha
        intro σ₀
        apply hswitch (Fin.cons σ₀ σ) (Fin.cons σ₀ τ) k.succ p q
        · simpa [Ntail] using hk
        · intro j hj
          cases j using Fin.cases with
          | zero => rfl
          | succ i =>
              simp only [Fin.cons_succ]
              exact hsame i (fun hik => hj (congrArg Fin.succ hik))
      have houter :
          ∑ τ, Real.exp (lam *
              (Concentration.uniformExpectation B - B τ)) ≤
            Fintype.card (PermutationProduct Ntail) *
              Real.exp ((∑ k, (Ltail k : ℝ)) * a ^ 2 * lam ^ 2 / 2) := by
        exact ih Ntail Ltail (fun k => hLN k.succ) B a lam ha
          hBprefix hBswitch
      have hinner (τ : PermutationProduct Ntail) :
          ∑ σ₀ : Equiv.Perm (Fin (N 0)),
              Real.exp (lam * (B τ - F (Fin.cons σ₀ τ))) ≤
            Fintype.card (Equiv.Perm (Fin (N 0))) *
              Real.exp ((L 0 : ℝ) * a ^ 2 * lam ^ 2 / 2) := by
        apply permReveal_exp_moment_bound (L 0) (N 0)
          (fun σ₀ => F (Fin.cons σ₀ τ)) a lam ha
        apply permRevealBounded_of_prefix_of_switch (hLN 0)
        · intro σ ρ hσρ
          apply hprefix
          intro k
          refine Fin.cases ?_ (fun j => ?_) k
          · intro i
            simpa using hσρ i
          · intro i
            rfl
        · intro σ p q
          apply hswitch (Fin.cons σ τ)
            (Fin.cons (Equiv.swap p q * σ) τ) 0 p q
          · rfl
          · intro j hj
            cases j using Fin.cases with
            | zero => exact (hj rfl).elim
            | succ i => rfl
      rw [sum_finTuple_cons, Finset.sum_comm, hmean]
      calc
        ∑ τ : PermutationProduct Ntail,
            ∑ σ₀ : Equiv.Perm (Fin (N 0)),
              Real.exp (lam *
                (Concentration.uniformExpectation B -
                  F (Fin.cons σ₀ τ))) =
            ∑ τ : PermutationProduct Ntail,
              (Real.exp (lam *
                  (Concentration.uniformExpectation B - B τ)) *
                ∑ σ₀ : Equiv.Perm (Fin (N 0)),
                  Real.exp (lam * (B τ - F (Fin.cons σ₀ τ)))) := by
          apply Finset.sum_congr rfl
          intro τ _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro σ₀ _
          rw [← Real.exp_add]
          congr 1
          ring
        _ ≤ ∑ τ : PermutationProduct Ntail,
              (Real.exp (lam *
                  (Concentration.uniformExpectation B - B τ)) *
                (Fintype.card (Equiv.Perm (Fin (N 0))) *
                  Real.exp ((L 0 : ℝ) * a ^ 2 * lam ^ 2 / 2))) := by
          apply Finset.sum_le_sum
          intro τ _
          exact mul_le_mul_of_nonneg_left (hinner τ) (Real.exp_nonneg _)
        _ = (Fintype.card (Equiv.Perm (Fin (N 0))) *
                Real.exp ((L 0 : ℝ) * a ^ 2 * lam ^ 2 / 2)) *
              ∑ τ : PermutationProduct Ntail,
                Real.exp (lam *
                  (Concentration.uniformExpectation B - B τ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro τ _
          ring
        _ ≤ (Fintype.card (Equiv.Perm (Fin (N 0))) *
                Real.exp ((L 0 : ℝ) * a ^ 2 * lam ^ 2 / 2)) *
              (Fintype.card (PermutationProduct Ntail) *
                Real.exp ((∑ k, (Ltail k : ℝ)) * a ^ 2 * lam ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left houter (by positivity)
        _ = Fintype.card (PermutationProduct N) *
              Real.exp ((∑ k, (L k : ℝ)) * a ^ 2 * lam ^ 2 / 2) := by
          simp only [PermutationProduct, Fintype.card_pi, Fin.prod_univ_succ,
            Fin.sum_univ_succ, Ntail, Ltail]
          push_cast
          calc
            ((Fintype.card (Equiv.Perm (Fin (N 0))) : ℝ) *
                Real.exp ((L 0 : ℝ) * a ^ 2 * lam ^ 2 / 2)) *
                ((∏ k : Fin K,
                    (Fintype.card (Equiv.Perm (Fin (N k.succ))) : ℝ)) *
                  Real.exp ((∑ k : Fin K, (L k.succ : ℝ)) *
                    a ^ 2 * lam ^ 2 / 2)) =
                ((Fintype.card (Equiv.Perm (Fin (N 0))) : ℝ) *
                  ∏ k : Fin K,
                    (Fintype.card (Equiv.Perm (Fin (N k.succ))) : ℝ)) *
                  (Real.exp ((L 0 : ℝ) * a ^ 2 * lam ^ 2 / 2) *
                    Real.exp ((∑ k : Fin K, (L k.succ : ℝ)) *
                      a ^ 2 * lam ^ 2 / 2)) := by ring
            _ = ((Fintype.card (Equiv.Perm (Fin (N 0))) : ℝ) *
                  ∏ k : Fin K,
                    (Fintype.card (Equiv.Perm (Fin (N k.succ))) : ℝ)) *
                Real.exp ((L 0 : ℝ) * a ^ 2 * lam ^ 2 / 2 +
                  (∑ k : Fin K, (L k.succ : ℝ)) *
                    a ^ 2 * lam ^ 2 / 2) := by
              rw [Real.exp_add]
            _ = ((Fintype.card (Equiv.Perm (Fin (N 0))) : ℝ) *
                  ∏ k : Fin K,
                    (Fintype.card (Equiv.Perm (Fin (N k.succ))) : ℝ)) *
                Real.exp (((L 0 : ℝ) +
                  ∑ k : Fin K, (L k.succ : ℝ)) *
                    a ^ 2 * lam ^ 2 / 2) := by
              congr 1
              ring_nf

/-- One-sided lower-tail bound for a prefix statistic on a product of
independent permutation buckets. -/
theorem permutationProduct_lower_tail {K : ℕ} {N L : Fin K → ℕ}
    (hLN : ∀ k, L k ≤ N k) (F : PermutationProduct N → ℝ) (a t : ℝ)
    (hL : 0 < ∑ k, L k) (ha : 0 < a) (ht : 0 ≤ t)
    (hprefix : PermutationProductPrefixDependent hLN F)
    (hswitch : PermutationProductSwitchLipschitz F a) :
    ((Finset.univ.filter fun σ =>
        t ≤ Concentration.uniformExpectation F - F σ).card : ℝ) ≤
      Fintype.card (PermutationProduct N) *
        Real.exp (-t ^ 2 / (2 * (∑ k, L k) * a ^ 2)) := by
  classical
  let V : ℝ := (∑ k, L k : ℕ) * a ^ 2
  let lam : ℝ := t / V
  have hV : 0 < V := by
    dsimp [V]
    positivity
  have hlam : 0 ≤ lam := div_nonneg ht hV.le
  have hmom := permutationProduct_exp_moment_bound K N L hLN F a lam
    ha.le hprefix hswitch
  let A : Finset (PermutationProduct N) := Finset.univ.filter fun σ =>
    t ≤ Concentration.uniformExpectation F - F σ
  have hsub : A ⊆ Finset.univ.filter (fun σ =>
      Real.exp (lam * t) ≤ Real.exp (lam *
        (Concentration.uniformExpectation F - F σ))) := by
    intro σ hσ
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hσ hlam)
  have hcard : (A.card : ℝ) ≤
      ((Finset.univ.filter (fun σ =>
        Real.exp (lam * t) ≤ Real.exp (lam *
          (Concentration.uniformExpectation F - F σ)))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hmarkov : (A.card : ℝ) * Real.exp (lam * t) ≤
      ∑ σ, Real.exp (lam *
        (Concentration.uniformExpectation F - F σ)) := by
    refine le_trans (mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)) ?_
    exact Concentration.counting_markov
      (Ω := PermutationProduct N)
      (fun σ => Real.exp (lam *
        (Concentration.uniformExpectation F - F σ)))
      (Real.exp (lam * t)) (Real.exp_pos _) (fun _ => Real.exp_nonneg _)
  have hcombined : (A.card : ℝ) * Real.exp (lam * t) ≤
      Fintype.card (PermutationProduct N) *
        Real.exp (V * lam ^ 2 / 2) := by
    exact hmarkov.trans (by simpa [V] using hmom)
  change (A.card : ℝ) ≤ _
  calc
    (A.card : ℝ) ≤
        (Fintype.card (PermutationProduct N) *
          Real.exp (V * lam ^ 2 / 2)) / Real.exp (lam * t) :=
      (le_div_iff₀ (Real.exp_pos (lam * t))).2 hcombined
    _ = Fintype.card (PermutationProduct N) *
        Real.exp (-t ^ 2 / (2 * (∑ k, L k) * a ^ 2)) := by
      rw [mul_div_assoc]
      rw [← Real.exp_sub]
      congr 1
      dsimp [lam, V]
      field_simp
      ring_nf

/-- Two-sided Azuma--Hoeffding bound on a product of independent uniform
permutation buckets. -/
theorem permutationProduct_two_sided_tail {K : ℕ} {N L : Fin K → ℕ}
    (hLN : ∀ k, L k ≤ N k) (F : PermutationProduct N → ℝ) (a t : ℝ)
    (hL : 0 < ∑ k, L k) (ha : 0 < a) (ht : 0 ≤ t)
    (hprefix : PermutationProductPrefixDependent hLN F)
    (hswitch : PermutationProductSwitchLipschitz F a) :
    ((Finset.univ.filter fun σ =>
        t ≤ |F σ - Concentration.uniformExpectation F|).card : ℝ) ≤
      2 * Fintype.card (PermutationProduct N) *
        Real.exp (-t ^ 2 / (2 * (∑ k, L k) * a ^ 2)) := by
  classical
  let G : PermutationProduct N → ℝ := fun σ => -F σ
  have hGprefix : PermutationProductPrefixDependent hLN G := by
    intro σ τ h
    simp only [G]
    rw [hprefix σ τ h]
  have hGswitch : PermutationProductSwitchLipschitz G a := by
    intro σ τ k p q hk hsame
    calc
      |G σ - G τ| = |-(F σ - F τ)| := by
        congr 1
        simp only [G]
        ring
      _ = |F σ - F τ| := abs_neg _
      _ ≤ a := hswitch σ τ k p q hk hsame
  have hGmean : Concentration.uniformExpectation G =
      -Concentration.uniformExpectation F := by
    simp only [G, Concentration.uniformExpectation, Finset.sum_neg_distrib]
    ring
  let A : Finset (PermutationProduct N) := Finset.univ.filter fun σ =>
    t ≤ Concentration.uniformExpectation F - F σ
  let B : Finset (PermutationProduct N) := Finset.univ.filter fun σ =>
    t ≤ F σ - Concentration.uniformExpectation F
  have hA : (A.card : ℝ) ≤ Fintype.card (PermutationProduct N) *
      Real.exp (-t ^ 2 / (2 * (∑ k, L k) * a ^ 2)) := by
    simpa [A] using permutationProduct_lower_tail hLN F a t hL ha ht
      hprefix hswitch
  have hB : (B.card : ℝ) ≤ Fintype.card (PermutationProduct N) *
      Real.exp (-t ^ 2 / (2 * (∑ k, L k) * a ^ 2)) := by
    have h := permutationProduct_lower_tail hLN G a t hL ha ht
      hGprefix hGswitch
    have hset :
        Finset.univ.filter (fun σ =>
          t ≤ Concentration.uniformExpectation G - G σ) = B := by
      ext σ
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hGmean]
      simp only [G]
      constructor <;> intro hσ <;> linarith
    rw [← hset]
    exact h
  have hsubset :
      Finset.univ.filter (fun σ =>
        t ≤ |F σ - Concentration.uniformExpectation F|) ⊆ A ∪ B := by
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    rw [le_abs] at hσ
    rw [Finset.mem_union]
    rcases hσ with hσ | hσ
    · right
      simpa [B] using hσ
    · left
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      linarith
  calc
    ((Finset.univ.filter fun σ =>
        t ≤ |F σ - Concentration.uniformExpectation F|).card : ℝ) ≤
        ((A ∪ B).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsubset
    _ ≤ (A.card : ℝ) + B.card := by
      exact_mod_cast Finset.card_union_le A B
    _ ≤ 2 * Fintype.card (PermutationProduct N) *
        Real.exp (-t ^ 2 / (2 * (∑ k, L k) * a ^ 2)) := by
      linarith

/-- Probability-normalized form of the two-sided product-permutation tail. -/
theorem permutationProduct_two_sided_probability {K : ℕ}
    {N L : Fin K → ℕ} (hLN : ∀ k, L k ≤ N k)
    (F : PermutationProduct N → ℝ) (a t : ℝ)
    (hL : 0 < ∑ k, L k) (ha : 0 < a) (ht : 0 ≤ t)
    (hprefix : PermutationProductPrefixDependent hLN F)
    (hswitch : PermutationProductSwitchLipschitz F a) :
    Concentration.uniformProbability (fun σ =>
        t ≤ |F σ - Concentration.uniformExpectation F|) ≤
      2 * Real.exp (-t ^ 2 / (2 * (∑ k, L k) * a ^ 2)) := by
  have hcard : (0 : ℝ) < Fintype.card (PermutationProduct N) := by
    exact_mod_cast Fintype.card_pos
  rw [Concentration.uniformProbability]
  apply (div_le_iff₀ hcard).2
  calc
    ((Finset.univ.filter fun σ =>
        t ≤ |F σ - Concentration.uniformExpectation F|).card : ℝ) ≤
        2 * Fintype.card (PermutationProduct N) *
          Real.exp (-t ^ 2 / (2 * (∑ k, L k) * a ^ 2)) :=
      permutationProduct_two_sided_tail hLN F a t hL ha ht hprefix hswitch
    _ = (2 * Real.exp (-t ^ 2 / (2 * (∑ k, L k) * a ^ 2))) *
        Fintype.card (PermutationProduct N) := by
      ring

end FiniteSliceConcentration
end Erdos88

end

/-! ### Upstream module `ErdosProblems/Erdos88/SignedSliceConcentration.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

namespace Erdos88
namespace BooleanSlices

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The signed-slice decoder only depends on the first `plus + minus`
images of its input permutation. -/
lemma signedSliceDecode_eq_of_prefix (I : Finset α) (plus minus : ℕ)
    (hcount : plus + minus ≤ I.card) (e : Fin I.card ≃ ↑I)
    (σ τ : Equiv.Perm (Fin I.card))
    (hστ : ∀ i : Fin (plus + minus),
      σ (Fin.castLE hcount i) = τ (Fin.castLE hcount i)) :
    signedSliceDecode I plus minus hcount e σ =
      signedSliceDecode I plus minus hcount e τ := by
  apply Subtype.ext
  apply Prod.ext
  · simp only [signedSliceDecode]
    unfold signedSlicePositiveSupport
    congr 1
    ext i
    change (e (σ (Fin.castLE
      (le_trans (Nat.le_add_right plus minus) hcount) i)) : ↑I).1 =
      (e (τ (Fin.castLE
        (le_trans (Nat.le_add_right plus minus) hcount) i)) : ↑I).1
    apply congrArg Subtype.val
    apply congrArg e
    simpa using hστ (Fin.castLE (Nat.le_add_right plus minus) i)
  · simp only [signedSliceDecode]
    unfold signedSliceNegativeSupport
    congr 1
    ext i
    let j : Fin (plus + minus) :=
      ⟨plus + i, Nat.add_lt_add_left i.isLt plus⟩
    change (e (σ (finIntervalEmbedding I.card plus minus hcount i)) : ↑I).1 =
      (e (τ (finIntervalEmbedding I.card plus minus hcount i)) : ↑I).1
    apply congrArg Subtype.val
    apply congrArg e
    have hfi : finIntervalEmbedding I.card plus minus hcount i =
        Fin.castLE hcount j := by
      apply Fin.ext
      rfl
    rw [hfi]
    exact hστ j

omit [Fintype α] in
/-- Decoding after a left transposition of permutation images transposes the
corresponding two actual coordinates. -/
lemma decodedCoordinateEmbedding_left_swap (I : Finset α)
    (e : Fin I.card ≃ ↑I) (σ : Equiv.Perm (Fin I.card))
    (p q r : Fin I.card) :
    decodedCoordinateEmbedding I e (Equiv.swap p q * σ) r =
      Equiv.swap (e p).1 (e q).1 (decodedCoordinateEmbedding I e σ r) := by
  have he : Function.Injective (fun z : Fin I.card => (e z).1) := by
    intro x y hxy
    apply e.injective
    apply Subtype.ext
    exact hxy
  change (e ((Equiv.swap p q * σ) r)).1 =
    Equiv.swap (e p).1 (e q).1 (e (σ r)).1
  rw [Equiv.Perm.mul_apply]
  exact he.map_swap p q (σ r)

omit [Fintype α] in
lemma signedSlicePositiveSupport_left_swap [Finite α] (I : Finset α)
    (plus minus : ℕ) (hcount : plus + minus ≤ I.card)
    (e : Fin I.card ≃ ↑I) (σ : Equiv.Perm (Fin I.card))
    (p q : Fin I.card) :
    signedSlicePositiveSupport I plus minus hcount e
        (Equiv.swap p q * σ) =
      (signedSlicePositiveSupport I plus minus hcount e σ).map
        (Equiv.swap (e p).1 (e q).1).toEmbedding := by
  let : Fintype α := Fintype.ofFinite α
  unfold signedSlicePositiveSupport
  rw [Finset.map_map]
  congr 1
  ext r
  exact decodedCoordinateEmbedding_left_swap I e σ p q _

omit [Fintype α] in
lemma signedSliceNegativeSupport_left_swap [Finite α] (I : Finset α)
    (plus minus : ℕ) (hcount : plus + minus ≤ I.card)
    (e : Fin I.card ≃ ↑I) (σ : Equiv.Perm (Fin I.card))
    (p q : Fin I.card) :
    signedSliceNegativeSupport I plus minus hcount e
        (Equiv.swap p q * σ) =
      (signedSliceNegativeSupport I plus minus hcount e σ).map
        (Equiv.swap (e p).1 (e q).1).toEmbedding := by
  let : Fintype α := Fintype.ofFinite α
  unfold signedSliceNegativeSupport
  rw [Finset.map_map]
  congr 1
  ext r
  exact decodedCoordinateEmbedding_left_swap I e σ p q _

/-- A left transposition in the sampler swaps the two corresponding ternary
coordinates in the decoded signed-slice value. -/
lemma signedSliceValue_decode_left_swap (I : Finset α)
    (plus minus : ℕ) (hcount : plus + minus ≤ I.card)
    (e : Fin I.card ≃ ↑I) (σ : Equiv.Perm (Fin I.card))
    (p q : Fin I.card) (v : α) :
    signedSliceValue
        (signedSliceDecode I plus minus hcount e (Equiv.swap p q * σ)) v =
      signedSliceValue (signedSliceDecode I plus minus hcount e σ)
        (Equiv.swap (e p).1 (e q).1 v) := by
  simp only [signedSliceValue, signedSliceDecode]
  simp [signedSlicePositiveSupport_left_swap,
    signedSliceNegativeSupport_left_swap] ; rfl

variable {κ : Type*}

/-- The product decoder only depends on the prescribed positive and negative
prefix in every bucket permutation. -/
lemma productSignedSliceDecode_eq_of_prefix [Fintype κ] [DecidableEq κ]
    (P : BucketPartition α κ) (plus minus : κ → ℕ)
    (hcount : ∀ k, plus k + minus k ≤ (P.fiber k).card)
    (e : ∀ k, Fin (P.fiber k).card ≃ ↑(P.fiber k))
    (σ τ : ProductSignedSliceSampler P)
    (hστ : ∀ k (i : Fin (plus k + minus k)),
      σ k (Fin.castLE (hcount k) i) =
        τ k (Fin.castLE (hcount k) i)) :
    productSignedSliceDecode P plus minus hcount e σ =
      productSignedSliceDecode P plus minus hcount e τ := by
  funext k
  exact signedSliceDecode_eq_of_prefix (P.fiber k) (plus k) (minus k)
    (hcount k) (e k) (σ k) (τ k) (hστ k)

/-- Left-transposing one bucket permutation either leaves the decoded point
unchanged or gives exactly one product signed switch. -/
lemma productSignedSliceDecode_left_swap [Fintype κ] [DecidableEq κ]
    (P : BucketPartition α κ) (plus minus : κ → ℕ)
    (hcount : ∀ k, plus k + minus k ≤ (P.fiber k).card)
    (e : ∀ k, Fin (P.fiber k).card ≃ ↑(P.fiber k))
    (σ τ : ProductSignedSliceSampler P) (k : κ)
    (p q : Fin (P.fiber k).card)
    (hk : τ k = Equiv.swap p q * σ k)
    (hsame : ∀ j, j ≠ k → τ j = σ j) :
    productSignedSliceDecode P plus minus hcount e τ =
        productSignedSliceDecode P plus minus hcount e σ ∨
      IsProductSignedSwitch P
        (productSignedSliceDecode P plus minus hcount e σ)
        (productSignedSliceDecode P plus minus hcount e τ) := by
  classical
  by_cases hpq : p = q
  · left
    apply congrArg (productSignedSliceDecode P plus minus hcount e)
    funext j
    by_cases hj : j = k
    · subst j
      rw [hpq, Equiv.swap_self] at hk
      exact hk.trans (by ext x; rfl)
    · exact hsame j hj
  · right
    let i : α := (e k p).1
    let j : α := (e k q).1
    have hi : i ∈ P.fiber k := (e k p).2
    have hj : j ∈ P.fiber k := (e k q).2
    have hij : i ≠ j := by
      intro hij
      apply hpq
      apply (e k).injective
      apply Subtype.ext
      exact hij
    have hbi : P.bucket i = k := (P.mem_fiber k i).mp hi
    have hbj : P.bucket j = k := (P.mem_fiber k j).mp hj
    have hbp : P.bucket (e k p).1 = k := (P.mem_fiber k _).mp (e k p).2
    have hbq : P.bucket (e k q).1 = k := (P.mem_fiber k _).mp (e k q).2
    refine ⟨k, i, j, hi, hj, hij, ?_⟩
    intro v
    by_cases hvk : P.bucket v = k
    · simp only [productSignedSliceValue, productSignedSliceDecode]
      rw [hvk, hk]
      rw [signedSliceValue_decode_left_swap]
      by_cases hvi : v = i
      · subst v
        rw [hbq]
        simp [i, j]
      · by_cases hvj : v = j
        · subst v
          rw [hbp]
          simp [i, j, hij.symm]
        · rw [Equiv.swap_apply_of_ne_of_ne hvi hvj]
          simp [i, j, hvi, hvj]
    · have hvi : v ≠ i := by
        intro h
        apply hvk
        calc
          P.bucket v = P.bucket i := congrArg P.bucket h
          _ = k := hbi
      have hvj : v ≠ j := by
        intro h
        apply hvk
        calc
          P.bucket v = P.bucket j := congrArg P.bucket h
          _ = k := hbj
      simp only [productSignedSliceValue, productSignedSliceDecode]
      rw [hsame (P.bucket v) hvk]
      simp [hvi, hvj]

/-! ### Linear--quadratic functions on signed slices -/

end BooleanSlices
end Erdos88

end

/-! ### Upstream module `ErdosProblems/Erdos636/Hypergeometric.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Fixed-size sampling concentration for Erdős Problem 636

This file supplies the small adapter missing from the concentration library
developed for Erdős Problem 88.  The sampler in
`Erdos88.BooleanSlices.productSignedSliceDecode` is a product of independent
uniform permutations.  Its fibers all have the same cardinality, so pushing
the product-permutation Azuma--Hoeffding inequality through the decoder gives
the corresponding inequality for uniform fixed-cardinality slices.

Taking `minus = 0` gives ordinary uniform subsets of prescribed size.  Using
several buckets gives the independent fixed-size choices that occur when the
two sides of a switching construction are ordered separately.
-/

namespace Erdos636
namespace Hypergeometric

open Erdos88
open Erdos88.BooleanSlices
open Erdos88.FiniteSliceConcentration

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A two-sided bounded-difference inequality on a product of independent
uniform signed slices.  Bucket `k` contains exactly `plus k` coordinates
labelled `+1` and `minus k` coordinates labelled `-1`.  A legal switch
interchanges two labels in one bucket.

For an ordinary uniform `s`-subset, use one bucket and take `plus = s` and
`minus = 0`; the variance proxy in the conclusion is then `s * a^2`. -/
theorem productSignedSlice_two_sided_probability {K : ℕ}
    (P : BucketPartition α (Fin K)) (plus minus : Fin K → ℕ)
    (hcount : ∀ k, plus k + minus k ≤ (P.fiber k).card)
    (e : ∀ k, Fin (P.fiber k).card ≃ ↑(P.fiber k))
    (g : ProductSignedSlicePoint P plus minus → ℝ) (a t : ℝ)
    (hL : 0 < Finset.univ.sum (fun k : Fin K => plus k + minus k))
    (ha : 0 < a) (ht : 0 ≤ t)
    (hswitch : ∀ S T, IsProductSignedSwitch P S T →
      |g S - g T| ≤ a) :
    Erdos88.Concentration.uniformProbability (fun S =>
        t ≤ |g S - Erdos88.Concentration.uniformExpectation g|) ≤
      2 * Real.exp
        (-t ^ 2 / (2 * (Finset.univ.sum
          (fun k : Fin K => plus k + minus k)) * a ^ 2)) := by
  let F : ProductSignedSliceSampler P → ℝ := fun σ =>
    g (productSignedSliceDecode P plus minus hcount e σ)
  have hprefix : PermutationProductPrefixDependent hcount F := by
    intro σ τ hστ
    apply congrArg g
    exact productSignedSliceDecode_eq_of_prefix
      P plus minus hcount e σ τ hστ
  have hsamplerSwitch : PermutationProductSwitchLipschitz F a := by
    intro σ τ k p q hk hsame
    rcases productSignedSliceDecode_left_swap
        P plus minus hcount e σ τ k p q hk hsame with heq | hrel
    · simp only [F, heq, sub_self, abs_zero]
      exact ha.le
    · exact hswitch _ _ hrel
  have htail := permutationProduct_two_sided_probability
    hcount F a t hL ha ht hprefix hsamplerSwitch
  have hmean : Erdos88.Concentration.uniformExpectation F =
      Erdos88.Concentration.uniformExpectation g := by
    exact uniformExpectation_productSignedSliceDecode
      P plus minus hcount e g
  rw [hmean] at htail
  rw [← uniformProbability_productSignedSliceDecode
    P plus minus hcount e
      (fun S => t ≤ |g S - Erdos88.Concentration.uniformExpectation g|)]
  exact htail

end Hypergeometric
end Erdos636

end

/-! ### Upstream module `ErdosProblems/Erdos88/Foundations.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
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

/-!
# Erdős Problem 88: foundational definitions

This file fixes the exact finite-graph predicates and elementary bookkeeping
used by the formalization of Erdős Problem 88.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos88/FiniteES.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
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

/-!
# The finite Erdős--Szemerédi density argument

This file contains the finite graph-combinatorial core of the 1972
Erdős--Szemerédi density theorem.  The proof follows the explicit
neighbourhood-pattern argument recorded in `tex/88.tex`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos88/Richness.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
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

/-!
# Rich induced subgraphs in Ramsey graphs

This file formalizes Definition 4.3 of
Kwan--Sah--Sauermann--Sawhney and elementary finite tools used in their
proof of Lemma 4.4.  All cardinal inequalities are stated over `ℝ`; this
keeps the real parameters and the rounding in the published statement
visible.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos636/SliceMoments.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
Copyright 2026 The Formal Conjectures Authors.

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
# Exact moments of uniform fixed-cardinality subsets

This file supplies the elementary expectation identities used when the
Kwan--Sudakov argument samples a prescribed number of vertices from one or
more disjoint buckets.  They are proved by finite double counting.  Thus the
results apply directly to the finite uniform spaces in
`Erdos88.BooleanSlices`, without any appeal to independence inside a slice.
-/

open scoped BigOperators

namespace Erdos636
namespace SliceMoments

open Erdos88.BooleanSlices

section OneBucket

variable {V : Type u} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- The subtype of fixed-cardinality subsets is inhabited precisely in the
range in which it is used as a finite uniform probability space. -/
lemma nonempty_booleanSlicePoint (I : Finset V) (ell : ℕ)
    (hell : ell ≤ I.card) : Nonempty (BooleanSlicePoint I ell) := by
  classical
  obtain ⟨S, hS⟩ := booleanSlice_nonempty_iff.mpr hell
  exact ⟨⟨S, hS⟩⟩

omit [DecidableEq V] [Fintype V] in
/-- Double-counting form of the first moment on a fixed-cardinality layer.
Every coordinate of `I` belongs to exactly
`choose (|I| - 1) (ell - 1)` members of `I.powersetCard ell`. -/
lemma sum_sum_powersetCard (I : Finset V) (ell : ℕ) (a : V → ℝ)
    (hellPos : 1 ≤ ell) :
    ∑ S ∈ I.powersetCard ell, ∑ i ∈ S, a i =
      (I.card - 1).choose (ell - 1) * ∑ i ∈ I, a i := by
  classical
  calc
    ∑ S ∈ I.powersetCard ell, ∑ i ∈ S, a i =
        ∑ S ∈ I.powersetCard ell, ∑ i ∈ I, if i ∈ S then a i else 0 := by
      apply Finset.sum_congr rfl
      intro S hS
      have hSI : S ⊆ I := (Finset.mem_powersetCard.mp hS).1
      apply Finset.sum_subset_zero_on_sdiff hSI
      · intro i hi
        simp only [Finset.mem_sdiff] at hi
        simp [hi.2]
      · intro i hi
        simp [hi]
    _ = ∑ i ∈ I, ∑ S ∈ I.powersetCard ell, if i ∈ S then a i else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ i ∈ I, ((I.card - 1).choose (ell - 1) : ℝ) * a i := by
      apply Finset.sum_congr rfl
      intro i hiI
      have hcount := Finset.card_filter_powersetCard_subset
        ({i} : Finset V) I ell (by simpa using hiI) (by simpa using hellPos)
      rw [Finset.sum_ite]
      simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      congr 1
      simpa using hcount
    _ = (I.card - 1).choose (ell - 1) * ∑ i ∈ I, a i := by
      rw [Finset.mul_sum]

omit [DecidableEq V] [Fintype V] in
/-- Exact mean of a linear statistic on a uniform `ell`-subset of `I`. -/
theorem expectation_sum_booleanSlicePoint [Finite V] (I : Finset V) (ell : ℕ)
    (a : V → ℝ) (hell : ell ≤ I.card) (hI : I.Nonempty) :
    (𝔼 S : BooleanSlicePoint I ell, ∑ i ∈ S.1, a i) =
      (ell : ℝ) / I.card * ∑ i ∈ I, a i := by
  classical
  let : Fintype V := Fintype.ofFinite V
  by_cases hellZero : ell = 0
  · subst ell
    simp only [Nat.cast_zero, zero_div, zero_mul]
    change Finset.univ.expect (fun S : BooleanSlicePoint I 0 ↦
      ∑ i ∈ S.1, a i) = 0
    apply Finset.expect_eq_zero
    intro S _hS
    have hcard : S.1.card = 0 := (mem_booleanSlice.mp S.2).2
    rw [Finset.card_eq_zero.mp hcard]
    simp
  have hellPos : 1 ≤ ell := Nat.one_le_iff_ne_zero.mpr hellZero
  have hcardPos : 0 < I.card := Finset.card_pos.mpr hI
  have hchoosePos : 0 < I.card.choose ell := Nat.choose_pos hell
  have hsum :
      (∑ S : BooleanSlicePoint I ell, ∑ i ∈ S.1, a i) =
        ((I.card - 1).choose (ell - 1) : ℝ) * ∑ i ∈ I, a i := by
    calc
      (∑ S : BooleanSlicePoint I ell, ∑ i ∈ S.1, a i) =
          ∑ S ∈ booleanSlice I ell, ∑ i ∈ S, a i := by
        symm
        exact Finset.sum_subtype (booleanSlice I ell) (fun _ ↦ Iff.rfl)
          (fun S ↦ ∑ i ∈ S, a i)
      _ = _ := sum_sum_powersetCard I ell a hellPos
  have hchoose :
      I.card.choose ell * ell =
        I.card * (I.card - 1).choose (ell - 1) := by
    simpa using (Nat.choose_mul (n := I.card) (k := ell) (s := 1) hellPos)
  rw [Fintype.expect_eq_sum_div_card, card_booleanSlicePoint, hsum]
  field_simp [Nat.ne_of_gt hcardPos, Nat.ne_of_gt hchoosePos]
  have hchooseReal :
      (I.card.choose ell : ℝ) * ell =
        I.card * ((I.card - 1).choose (ell - 1) : ℝ) := by
    exact_mod_cast hchoose
  calc
    ((I.card - 1).choose (ell - 1) : ℝ) * (∑ i ∈ I, a i) * I.card =
        (∑ i ∈ I, a i) *
          (I.card * ((I.card - 1).choose (ell - 1) : ℝ)) := by ring
    _ = (∑ i ∈ I, a i) * ((I.card.choose ell : ℝ) * ell) := by
      rw [hchooseReal]
    _ = (∑ i ∈ I, a i) * (I.card.choose ell : ℝ) * ell := by ring

end OneBucket

end SliceMoments
end Erdos636

end

/-! ### Upstream module `ErdosProblems/Erdos636/AugmentationPartial.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
Copyright 2026 The Formal Conjectures Authors.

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
# Partial exposure in the Kwan--Sudakov augmentation

This file isolates the finite probabilistic content of Claim 4.8 in the
Kwan--Sudakov proof.  There are two layers.

* `exists_partialExposure_of_probability_bounds` is the exact simultaneous
  selection argument.  It combines a union bound for persistence of all
  pairwise diversity events with two first-moment degree counts and the
  collision-graph first moment.
* `slice_collision_probability_le_of_l1_equal_sum` discharges the collision
  hypothesis from the graph-theoretic assumptions actually furnished by the
  structural lemma: bounded integral incidence vectors, equal total degree,
  and linear pairwise `ℓ¹` distance.

All probabilities are normalized cardinalities of finite types.  No
independence assumption is used in the simultaneous-selection theorem.
-/

namespace Erdos636
namespace AugmentationPartial

noncomputable section

/-! ## Linear statistics on fixed-size slices -/

section ProductLinear

open Erdos88.BooleanSlices

variable {alpha : Type u} [Fintype alpha] [DecidableEq alpha]
variable {kappa : Type v} [Fintype kappa] [DecidableEq kappa]

/-- A real linear statistic on a product of signed fixed-size slices.  An
ordinary uniform subset is the one-bucket specialization with no negative
coordinates. -/
noncomputable def productLinear (P : BucketPartition alpha kappa)
    {plus minus : kappa → ℕ} (a : alpha → ℝ)
    (S : ProductSignedSlicePoint P plus minus) : ℝ :=
  ∑ x, a x * productSignedSliceValue P S x

lemma abs_productSignedSliceValue_le_one (P : BucketPartition alpha kappa)
    {plus minus : kappa → ℕ} (S : ProductSignedSlicePoint P plus minus)
    (x : alpha) : |productSignedSliceValue P S x| ≤ 1 := by
  simp only [productSignedSliceValue, signedSliceValue]
  split_ifs <;> norm_num

/-- A legal exchange in one bucket changes a bounded linear statistic by at
most `4B`.  The constant `4` covers ternary signed slices; the ordinary
zero-negative slice has the sharper constant `2`, but this uniform version
is sufficient for every partial-exposure tail. -/
lemma abs_productLinear_sub_le (P : BucketPartition alpha kappa)
    {plus minus : kappa → ℕ} (a : alpha → ℝ) (B : ℝ)
    (hB : ∀ x, |a x| ≤ B)
    (S T : ProductSignedSlicePoint P plus minus)
    (hST : IsProductSignedSwitch P S T) :
    |productLinear P a S - productLinear P a T| ≤ 4 * B := by
  obtain ⟨k, i, j, _hi, _hj, hij, hswap⟩ := hST
  let zS : alpha → ℝ := productSignedSliceValue P S
  let zT : alpha → ℝ := productSignedSliceValue P T
  have hsum : productLinear P a T - productLinear P a S =
      (a i - a j) * (zS j - zS i) := by
    rw [productLinear, productLinear, ← Finset.sum_sub_distrib]
    calc
      ∑ x, (a x * zT x - a x * zS x) =
          ∑ x ∈ ({i, j} : Finset alpha),
            (a x * zT x - a x * zS x) := by
        symm
        apply Finset.sum_subset (by simp)
        intro x _hx hxnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxnot
        have hx := hswap x
        simp only [hxnot.1, hxnot.2, if_false] at hx
        change a x * productSignedSliceValue P T x -
          a x * productSignedSliceValue P S x = 0
        rw [hx]
        ring
      _ = (a i - a j) * (zS j - zS i) := by
        have hi := hswap i
        have hj := hswap j
        simp only [if_pos, hij, hij.symm, if_false] at hi hj
        dsimp only [zT, zS]
        rw [Finset.sum_insert (by simpa using hij), Finset.sum_singleton]
        rw [hi, hj]
        ring
  rw [abs_sub_comm, hsum, abs_mul]
  have haij : |a i - a j| ≤ 2 * B := by
    calc
      |a i - a j| ≤ |a i| + |a j| := abs_sub _ _
      _ ≤ B + B := add_le_add (hB i) (hB j)
      _ = 2 * B := by ring
  have hz : |zS j - zS i| ≤ 2 := by
    calc
      |zS j - zS i| ≤ |zS j| + |zS i| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add
        (abs_productSignedSliceValue_le_one P S j)
        (abs_productSignedSliceValue_le_one P S i)
      _ = 2 := by norm_num
  nlinarith [abs_nonneg (a i - a j), abs_nonneg (zS j - zS i)]

/-- Hypergeometric concentration for a bounded linear statistic, with all
constants explicit.  This is the direct input for the diversity-persistence
and degree-good parts of the partial exposure. -/
theorem productLinear_two_sided_probability {K : ℕ}
    (P : BucketPartition alpha (Fin K)) (plus minus : Fin K → ℕ)
    (hcount : ∀ k, plus k + minus k ≤ (P.fiber k).card)
    (e : ∀ k, Fin (P.fiber k).card ≃ ↑(P.fiber k))
    (a : alpha → ℝ) (B t : ℝ)
    (hL : 0 < Finset.univ.sum (fun k : Fin K ↦ plus k + minus k))
    (hBpos : 0 < B) (ht : 0 ≤ t) (hbounded : ∀ x, |a x| ≤ B) :
    Erdos88.Concentration.uniformProbability
      (fun S : ProductSignedSlicePoint P plus minus ↦
        t ≤ |productLinear (plus := plus) (minus := minus) P a S -
          Erdos88.Concentration.uniformExpectation
            (productLinear (plus := plus) (minus := minus) P a)|) ≤
      2 * Real.exp
        (-t ^ 2 / (2 * (Finset.univ.sum
          (fun k : Fin K ↦ plus k + minus k)) * (4 * B) ^ 2)) := by
  apply Hypergeometric.productSignedSlice_two_sided_probability
    P plus minus hcount e (productLinear P a) (4 * B) t hL (by positivity) ht
  intro S T hST
  exact abs_productLinear_sub_le P a B hbounded S T hST

end ProductLinear

/-! ## Finite simultaneous selection -/

/-! ## Exact simultaneous partial-exposure selector -/

/-! ## Anti-concentration from incidence-vector diversity -/

end

end AugmentationPartial
end Erdos636

end

/-! ### Upstream module `ErdosProblems/Erdos636/NestedUniform.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
Copyright 2026 The Formal Conjectures Authors.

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
# Nested uniform fixed-size samples

Choose `D₁` uniformly among the `2d`-subsets of a finite set `U`, and,
conditional on `D₁`, choose `D` uniformly among the `d`-subsets of `D₁`.
This file proves by exact fiber counting that the marginal distribution of
`D` is uniform among the `d`-subsets of `U`.

The feasibility assumption is `2 * d ≤ U.card`.  It ensures that the outer
layer is nonempty.  Every inner layer is nonempty automatically, since its
ambient set has cardinality `2 * d`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos636/SetDiversity.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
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

/-!
# The finite set-diversity lemma for Erdős Problem 636

This file formalizes the deterministic incidence argument in Kwan--Sudakov's
set-diversity lemma.  The paper's diversity quantity is the support on which
the two neighbourhood multiplicities differ; this is `supportDiff`.  We also
record the multiplicity-sensitive `incidenceDiffMass`, the corresponding
`ℓ¹` mass.  For vertex sets of uniformly bounded order the two quantities
are comparable by explicit constants.

The richness input is deliberately presented as the abstract predicate
`CorrectedRichWithBound`.  It records exactly the corrected (arXiv v4)
exceptional-vertex conclusion needed here and is independent of how a later
assembly obtains the numerical bound.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos636/SlicePersistence.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
Copyright 2026 The Formal Conjectures Authors.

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
# Persistence and collision bounds on a uniform graph slice

This file supplies the graph-facing probability estimates used in the first
random exposure of Kwan--Sudakov.  A sample is represented by
`Fourier.BoolSlice V ell`; `sampleFinset` is its uniformly distributed
`ell`-element vertex set.

The persistence theorem is a one-bucket specialization of the checked
permutation bounded-differences inequality.  The collision theorem turns a
linear support difference into an `l1` coefficient bound and then applies
the checked balanced-slice anti-concentration theorem.  The signed population
sum is exposed explicitly: the small-sum and large-sum cases are therefore
available to the structural argument without an omitted variance hypothesis.
-/

namespace Erdos636
namespace SlicePersistence

open Erdos88
open Erdos88.Concentration
open Erdos88.Fourier

noncomputable section

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The vertex set encoded by a Boolean-slice point. -/
def sampleFinset (ell : ℕ) (omega : BoolSlice V ell) : Finset V :=
  boolFunEquivFinset V omega.1

@[simp] lemma mem_sampleFinset {ell : ℕ} {omega : BoolSlice V ell} {x : V} :
    x ∈ sampleFinset ell omega ↔ omega.1 x := by
  simp [sampleFinset, boolFunEquivFinset]

@[simp] lemma card_sampleFinset (ell : ℕ) (omega : BoolSlice V ell) :
    (sampleFinset ell omega).card = ell := by
  exact omega.2

/-- Uniform expectations are invariant under a finite equivalence. -/
lemma uniformExpectation_equiv {A : Type u} {B : Type v}
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (e : A ≃ B) (f : B → ℝ) :
    uniformExpectation (fun a ↦ f (e a)) = uniformExpectation f := by
  unfold uniformExpectation
  rw [Fintype.card_congr e]
  congr 1
  exact e.sum_comp f

open Classical in
/-- Event probability is the expectation of its indicator. -/
lemma uniformProbability_eq_indicatorExpectation {A : Type u}
    [Fintype A] [Nonempty A] (P : A → Prop) :
    uniformProbability P =
      uniformExpectation (fun a ↦ if P a then (1 : ℝ) else 0) := by
  classical
  unfold uniformProbability uniformExpectation
  congr 1
  rw [Finset.sum_ite]
  simp

/-- Uniform event probabilities are invariant under a finite equivalence. -/
lemma uniformProbability_equiv {A : Type u} {B : Type v}
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (e : A ≃ B) (P : B → Prop) :
    uniformProbability (fun a ↦ P (e a)) = uniformProbability P := by
  classical
  rw [uniformProbability_eq_indicatorExpectation,
    uniformProbability_eq_indicatorExpectation]
  exact uniformExpectation_equiv e (fun b ↦ if P b then (1 : ℝ) else 0)

/-- The constant one-bucket partition. -/
def oneBucket (V : Type u) [Fintype V] [DecidableEq V] :
    BooleanSlices.BucketPartition V (Fin 1) where
  bucket := fun _ ↦ 0

@[simp] lemma oneBucket_fiber (V : Type u) [Fintype V] [DecidableEq V]
    (k : Fin 1) : (oneBucket V).fiber k = Finset.univ := by
  have hk : k = 0 := Subsingleton.elim _ _
  subst k
  ext x
  simp [oneBucket, BooleanSlices.BucketPartition.fiber]

/-- A one-bucket signed slice with no negative coordinates is exactly a
Boolean slice.  Keeping this equivalence explicit permits concentration and
Fourier anti-concentration to be used on the same sample space. -/
def boolSliceEquivOneBucketSigned (ell : ℕ) (_hell : ell ≤ Fintype.card V) :
    BoolSlice V ell ≃
      BooleanSlices.ProductSignedSlicePoint (oneBucket V)
        (fun _ ↦ ell) (fun _ ↦ 0) where
  toFun omega := fun k ↦
    ⟨(sampleFinset ell omega, ∅), by
      rw [BooleanSlices.mem_signedSlice]
      refine ⟨?_, ?_, ?_, card_sampleFinset ell omega, rfl⟩
      · rw [oneBucket_fiber]
        exact Finset.subset_univ _
      · exact Finset.empty_subset _
      · change Disjoint (sampleFinset ell omega) ∅
        exact Finset.disjoint_empty_right (sampleFinset ell omega)
      ⟩
  invFun S :=
    ⟨fun x ↦ decide (x ∈ (S 0).1.1), by
      change (Finset.univ.filter fun x ↦ decide (x ∈ (S 0).1.1)).card = ell
      have hset : (Finset.univ.filter fun x ↦ decide (x ∈ (S 0).1.1)) =
          (S 0).1.1 := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      rw [hset]
      exact (BooleanSlices.mem_signedSlice.mp (S 0).2).2.2.2.1⟩
  left_inv omega := by
    apply Subtype.ext
    funext x
    cases h : omega.1 x <;> simp [sampleFinset, boolFunEquivFinset, h]
  right_inv S := by
    funext k
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    apply Subtype.ext
    apply Prod.ext
    · ext x
      simp only [sampleFinset, boolFunEquivFinset, Equiv.coe_fn_mk,
        Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    · have hzero : (S 0).1.2.card = 0 :=
        (BooleanSlices.mem_signedSlice.mp (S 0).2).2.2.2.2
      exact (Finset.card_eq_zero.mp hzero).symm

/-- The finset presentation of `BoolSlice`, with its ambient-subset proof. -/
def boolSliceEquivBooleanSlicePoint (ell : ℕ) :
    BoolSlice V ell ≃
      BooleanSlices.BooleanSlicePoint (Finset.univ : Finset V) ell :=
  (boolSliceEquivFinsetLen V ell).trans
    { toFun := fun S ↦ ⟨S.1, by
        rw [BooleanSlices.mem_booleanSlice]
        exact ⟨Finset.subset_univ _, S.2⟩⟩
      invFun := fun S ↦ ⟨S.1, (BooleanSlices.mem_booleanSlice.mp S.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-! ## One-bucket bounded differences -/

/-! ## The same tail on `Fourier.BoolSlice` -/

/-! ## A finite family of persistence tests -/

end

end SlicePersistence
end Erdos636

end

/-! ### Upstream module `ErdosProblems/Erdos636/CommonNeighborhood.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Counting bad ordered tuples

This file isolates the counting induction used in the common-neighbourhood
lemma for Erdős problem 636. `Good q x` says that the ordered `q`-tuple `x`
has a sufficiently large common neighbourhood. The only graph-theoretic
input needed by the induction is that every good prefix has at most `r`
extensions which cease to be good.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos636/Sunflower.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# A finite sunflower bound

This file proves the classical elementary Erdős--Rado sunflower bound.  The
form used here is deliberately phrased for finite families of finite sets, so
that it can be used directly in the structural part of Problem 636.
-/

namespace Erdos636

variable {α : Type*} [DecidableEq α]

/-- A finite family is a sunflower with core `C` when every two distinct
members have intersection exactly `C`. -/
def IsSunflower (𝒜 : Finset (Finset α)) (C : Finset α) : Prop :=
  ∀ ⦃A⦄, A ∈ 𝒜 → ∀ ⦃B⦄, B ∈ 𝒜 → A ≠ B → A ∩ B = C

end Erdos636

end

/-! ### Upstream module `ErdosProblems/Erdos636/Turan.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# A coarse Turán bound for independent sets

The maximal-independent-set covering argument gives an independent set `S` whose closed
neighbourhoods cover the graph.  Since every closed neighbourhood has at most `maxDegree + 1`
vertices, this proves `|V| ≤ |S| (maxDegree + 1)`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos636/HypergraphThinning.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
Copyright 2026 The Formal Conjectures Authors.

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
# Finite hypergraph thinning for Erdős Problem 636

This file packages the purely finite part of the Kwan--Sudakov structural
argument.  A uniform family is first thinned to one fibre of a finite
colouring (in the application, the colour is the triple of degree sums into
`W⁻`, `W⁺`, and `U₀`).  The elementary sunflower lemma is then applied and
the common core is deleted.  Deleting the core is injective, produces a
uniform matching of nonempty petals, and preserves differences of all
additive scores.  Finally a generic conflict graph and the coarse Turán
bound retain a large pairwise-compatible subfamily.

All estimates are exact natural-number inequalities.  In particular, the
main theorem at the end exposes every loss: the number of colours, the
sunflower factorial/power loss, and the conflict-degree factor `b + 1`.
-/

namespace Erdos636

noncomputable section

variable {α : Type u} [DecidableEq α]

/-! ## A quantitative finite fibre -/

/-! ## Deleting the core of a sunflower -/

/-- In a sunflower with at least two members, the core lies in every
member.  The cardinality hypothesis is essential for the one-member case. -/
theorem IsSunflower.core_subset_of_two_le_card
    {𝒜 : Finset (Finset α)} {C A : Finset α}
    (hsun : IsSunflower 𝒜 C) (hcard : 2 ≤ 𝒜.card) (hA : A ∈ 𝒜) :
    C ⊆ A := by
  obtain ⟨B, hB, hBA⟩ := Finset.exists_mem_ne (by omega : 1 < 𝒜.card) A
  rw [← hsun hB hA hBA]
  exact Finset.inter_subset_right

/-! ## Additive scores and removal of the core -/

/-- An additive score of a finite vertex set.  The three degree sums in the
structural argument are instances of this definition. -/
def finsetScore {M : Type w} [AddCommMonoid M]
    (weight : α → M) (A : Finset α) : M :=
  ∑ a ∈ A, weight a

theorem finsetScore_sdiff_add_core
    {M : Type w} [AddCommMonoid M] (weight : α → M)
    {C A : Finset α} (hCA : C ⊆ A) :
    finsetScore weight (A \ C) + finsetScore weight C =
      finsetScore weight A := by
  exact Finset.sum_sdiff hCA

/-- Equal additive scores on two sunflower edges remain equal after the
common core is removed. -/
theorem IsSunflower.finsetScore_sdiff_eq_of_eq
    {M : Type w} [AddCancelCommMonoid M] (weight : α → M)
    {𝒜 : Finset (Finset α)} {C A B : Finset α}
    (hsun : IsSunflower 𝒜 C) (hcard : 2 ≤ 𝒜.card)
    (hA : A ∈ 𝒜) (hB : B ∈ 𝒜)
    (hscore : finsetScore weight A = finsetScore weight B) :
    finsetScore weight (A \ C) = finsetScore weight (B \ C) := by
  apply add_right_cancel (b := finsetScore weight C)
  rw [finsetScore_sdiff_add_core weight
      (hsun.core_subset_of_two_le_card hcard hA),
    finsetScore_sdiff_add_core weight
      (hsun.core_subset_of_two_le_card hcard hB), hscore]

/-- Removing the common core preserves differences of additive scores. -/
theorem IsSunflower.finsetScore_sub_eq_sdiff_sub
    {M : Type w} [AddCommGroup M] (weight : α → M)
    {𝒜 : Finset (Finset α)} {C A B : Finset α}
    (hsun : IsSunflower 𝒜 C) (hcard : 2 ≤ 𝒜.card)
    (hA : A ∈ 𝒜) (hB : B ∈ 𝒜) :
    finsetScore weight A - finsetScore weight B =
      finsetScore weight (A \ C) - finsetScore weight (B \ C) := by
  have hscoreA := finsetScore_sdiff_add_core weight
    (hsun.core_subset_of_two_le_card hcard hA)
  have hscoreB := finsetScore_sdiff_add_core weight
    (hsun.core_subset_of_two_le_card hcard hB)
  rw [← hscoreA, ← hscoreB]
  abel

/-! ## Fibre followed by sunflower -/

/-! ## Generic low-conflict graph and Turán thinning -/

end

end Erdos636

end

/-! ### Upstream module `ErdosProblems/Erdos636/RichnessBridge.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
Copyright 2026 The Formal Conjectures Authors.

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
# The richness input for Erdős Problem 636

This file translates the three-parameter richness predicate proved in
`Erdos88.ksssLemma44` into the corrected two-parameter predicate used by
Kwan--Sudakov.  The latter uses strict exceptional-degree inequalities;
consequently it follows from the former at the same exceptional threshold.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos636/Structural.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
Copyright 2026 The Formal Conjectures Authors.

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
# The structural interface for Erdős Problem 636

This file fixes the exact finite object passed from the rich-graph argument
to the augmentation and switching arguments.  Neighbourhood unions are
counted with multiplicity: this is the formulation for which deleting the
core of a sunflower preserves all degree differences.

The final theorem in this file is the deterministic diversity thinning step.
Starting from a disjoint uniform family whose members have large common
neighbourhoods, corrected richness and a Turán argument produce a large
subfamily whose pairwise incidence-difference mass is large.
-/

namespace Erdos636

noncomputable section

/-! ## The polynomial family of persistence tests -/

/-! ## Deterministic completion of the structural package -/

end

end Erdos636

end

/-! ### Upstream module `ErdosProblems/Erdos636/AugmentationGraphPartial.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
Copyright 2026 The Formal Conjectures Authors.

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
# The graph partial exposure in the Kwan--Sudakov augmentation

This file instantiates the finite partial-exposure selector with the
incidence vectors of a uniform matching.  The random object is an outer
`2 n_D`-subset `D₁` of the structural reservoir `U₀`.  The good event keeps
two disjoint matching subfamilies of prescribed size, retains pairwise
incidence diversity in one of them, controls degree deviations in both,
and bounds the collision graph of the other.

The event itself is independent of the later switching time.  Thus the
same outer deletion can be averaged over, fixed once, and then used at all
times of the switching path.
-/

namespace Erdos636
namespace AugmentationGraphPartial

open Erdos88.Concentration
open Erdos88.Fourier

noncomputable section

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ## Outer-slice decoding -/

/-! ## Deterministic family selection and extraction -/

/-! ## Incidence-vector identities -/

/-- A real coefficient sum on the selected coordinates of a Boolean slice. -/
def sliceSum {I : Type*} [Fintype I] [DecidableEq I]
    (ell : ℕ) (a : I → ℝ) (omega : BoolSlice I ell) : ℝ :=
  ∑ i ∈ SlicePersistence.sampleFinset ell omega, a i

section OneBucketLinear

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Exact first moment of a coefficient sum on a Boolean slice. -/
theorem uniformExpectation_sliceSum [Nonempty I]
    (ell : ℕ) (hell : ell ≤ Fintype.card I) (a : I → ℝ)
    [Nonempty (BoolSlice I ell)] :
    uniformExpectation (sliceSum ell a) =
      (ell : ℝ) / Fintype.card I * ∑ i, a i := by
  let E := SlicePersistence.boolSliceEquivBooleanSlicePoint
    (V := I) ell
  let f : Erdos88.BooleanSlices.BooleanSlicePoint
      (Finset.univ : Finset I) ell → ℝ := fun D ↦ ∑ i ∈ D.1, a i
  let : Nonempty
      (Erdos88.BooleanSlices.BooleanSlicePoint
        (Finset.univ : Finset I) ell) :=
    SliceMoments.nonempty_booleanSlicePoint Finset.univ ell (by simpa using hell)
  have hpoint (omega : BoolSlice I ell) : sliceSum ell a omega = f (E omega) := by
    rfl
  have hmean : uniformExpectation (sliceSum ell a) = uniformExpectation f := by
    have hfun : sliceSum ell a = fun omega ↦ f (E omega) := by
      funext omega
      exact hpoint omega
    rw [hfun]
    exact SlicePersistence.uniformExpectation_equiv E f
  have h := SliceMoments.expectation_sum_booleanSlicePoint
    (Finset.univ : Finset I) ell a (by simpa using hell)
      (Finset.univ_nonempty : (Finset.univ : Finset I).Nonempty)
  rw [Fintype.expect_eq_sum_div_card] at h
  rw [hmean]
  simpa [f, uniformExpectation] using h

/-- The one-bucket signed statistic is the ordinary sum over the selected
Boolean-slice coordinates. -/
lemma productLinear_boolSliceEquivOneBucketSigned
    (ell : ℕ) (hell : ell ≤ Fintype.card I) (a : I → ℝ)
    (omega : BoolSlice I ell) :
    AugmentationPartial.productLinear (SlicePersistence.oneBucket I) a
        (SlicePersistence.boolSliceEquivOneBucketSigned ell hell omega) =
      sliceSum ell a omega := by
  classical
  simp only [AugmentationPartial.productLinear, sliceSum]
  have hvalue (i : I) :
      Erdos88.BooleanSlices.productSignedSliceValue
          (SlicePersistence.oneBucket I)
          (SlicePersistence.boolSliceEquivOneBucketSigned ell hell omega) i =
        if i ∈ SlicePersistence.sampleFinset ell omega then 1 else 0 := by
    change (if i ∈ SlicePersistence.sampleFinset ell omega then 1
      else if i ∈ (∅ : Finset I) then -1 else 0) =
        if i ∈ SlicePersistence.sampleFinset ell omega then 1 else 0
    simp
  calc
    (∑ i, a i * Erdos88.BooleanSlices.productSignedSliceValue
        (SlicePersistence.oneBucket I)
        (SlicePersistence.boolSliceEquivOneBucketSigned ell hell omega) i) =
        ∑ i, if i ∈ SlicePersistence.sampleFinset ell omega then a i else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hvalue]
      split_ifs <;> ring
    _ = ∑ i ∈ SlicePersistence.sampleFinset ell omega, a i := by
      rw [← Finset.sum_filter]
      apply Finset.sum_congr
      · ext i
        simp
      · simp

/-- Two-sided bounded-difference concentration for a bounded coefficient
sum on an ordinary uniform fixed-cardinality slice. -/
theorem boolSlice_sum_two_sided_probability
    (ell : ℕ) (hell : ell ≤ Fintype.card I) (hellPos : 0 < ell)
    (a : I → ℝ) (B t : ℝ) (hB : 0 < B) (ht : 0 ≤ t)
    (hbounded : ∀ i, |a i| ≤ B) [Nonempty (BoolSlice I ell)] :
    uniformProbability (fun omega : BoolSlice I ell ↦
        t ≤ |sliceSum ell a omega - uniformExpectation (sliceSum ell a)|) ≤
      2 * Real.exp (-t ^ 2 / (2 * ell * (4 * B) ^ 2)) := by
  classical
  let P := SlicePersistence.oneBucket I
  let plus : Fin 1 → ℕ := fun _ ↦ ell
  let minus : Fin 1 → ℕ := fun _ ↦ 0
  let E := SlicePersistence.boolSliceEquivOneBucketSigned
    (V := I) ell hell
  let : Nonempty
      (Erdos88.BooleanSlices.ProductSignedSlicePoint P plus minus) :=
    ⟨E (Classical.choice (inferInstance : Nonempty (BoolSlice I ell)))⟩
  let e : ∀ k : Fin 1, Fin (P.fiber k).card ≃ ↑(P.fiber k) :=
    fun k ↦ by
      simpa only [Fintype.card_coe] using
        (Fintype.equivFin ↑(P.fiber k)).symm
  have hcount : ∀ k, plus k + minus k ≤ (P.fiber k).card := by
    intro k
    simpa [P, plus, minus, SlicePersistence.oneBucket_fiber] using hell
  have htail := AugmentationPartial.productLinear_two_sided_probability
    P plus minus hcount e a B t (by simpa [plus, minus] using hellPos)
      hB ht hbounded
  have hstat (omega : BoolSlice I ell) :
      AugmentationPartial.productLinear (plus := plus) (minus := minus)
          P a (E omega) =
        sliceSum ell a omega := by
    simpa [P, E] using
      productLinear_boolSliceEquivOneBucketSigned ell hell a omega
  have hmean : uniformExpectation
      (AugmentationPartial.productLinear (plus := plus) (minus := minus) P a) =
        uniformExpectation (sliceSum ell a) := by
    rw [← SlicePersistence.uniformExpectation_equiv E
      (AugmentationPartial.productLinear (plus := plus) (minus := minus) P a)]
    apply congrArg uniformExpectation
    funext omega
    exact hstat omega
  let Q := fun S : Erdos88.BooleanSlices.ProductSignedSlicePoint P plus minus ↦
    t ≤ |AugmentationPartial.productLinear (plus := plus) (minus := minus)
        P a S -
      uniformExpectation (sliceSum ell a)|
  have hprob : uniformProbability (fun omega : BoolSlice I ell ↦
      t ≤ |sliceSum ell a omega - uniformExpectation (sliceSum ell a)|) =
      uniformProbability Q := by
    have hevent : (fun omega : BoolSlice I ell ↦
        t ≤ |sliceSum ell a omega - uniformExpectation (sliceSum ell a)|) =
        fun omega ↦ Q (E omega) := by
      funext omega
      simp only [Q, hstat]
    rw [hevent]
    exact SlicePersistence.uniformProbability_equiv E Q
  rw [hprob]
  rw [hmean] at htail
  simpa [Q, plus, minus] using htail

end OneBucketLinear

/-! ## Graph instantiation of Claim 4.8 -/

end

end AugmentationGraphPartial
end Erdos636

end

/-! ### Upstream module `ErdosProblems/Erdos900/Probability.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Fixed-slice probability for the adaptive DFS exposure

This file connects the deterministic DFS certificate to the existing
bounded-difference inequality for a uniform Boolean slice.  No independence
claim is made about the adaptive answers: the weight-preserving equivalence
of `AdaptiveTree.lean` transports the uniform slice exactly.
-/

noncomputable section

section

open Erdos88.Concentration
open Erdos88.Fourier

/-- A fixed-cardinality Boolean slice is nonempty whenever its requested
weight is at most the number of coordinates. -/
theorem boolSliceNonempty {I : Type*} [Fintype I] [DecidableEq I]
    {m : ℕ} (hm : m ≤ Fintype.card I) : Nonempty (BoolSlice I m) := by
  classical
  obtain ⟨S, _hS, hcard⟩ := Finset.exists_subset_card_eq
    (show m ≤ (Finset.univ : Finset I).card by simpa using hm)
  refine ⟨⟨fun i ↦ decide (i ∈ S), ?_⟩⟩
  simpa [Erdos88.Fourier.boolWeight] using hcard

/-- Coefficients selecting the first `q` coordinates. -/
def prefixCoefficients {r : ℕ} (q : ℕ) : Fin r → ℝ :=
  fun i ↦ if i.val < q then 1 else 0

/-- The slice linear statistic with prefix coefficients is the real cast of
`prefixWeight`. -/
theorem sliceSum_prefixCoefficients {r m q : ℕ} (omega : BoolSlice (Fin r) m) :
    Erdos636.AugmentationGraphPartial.sliceSum m (prefixCoefficients q) omega =
      (prefixWeight omega.1 q : ℝ) := by
  classical
  calc
    Erdos636.AugmentationGraphPartial.sliceSum m
        (prefixCoefficients q) omega =
        ∑ i, if omega.1 i then prefixCoefficients q i else 0 := by
      simp only [Erdos636.AugmentationGraphPartial.sliceSum,
        Erdos636.SlicePersistence.sampleFinset]
      conv_rhs => rw [← Finset.sum_filter]
      congr 1
    _ = ∑ i, if i.val < q then (if omega.1 i then 1 else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hiq : i.val < q <;> by_cases hb : omega.1 i <;>
        simp [prefixCoefficients, hiq, hb]
    _ = (prefixWeight omega.1 q : ℝ) := by
      rw [prefixWeight_eq_sum]
      push_cast
      rfl

theorem prefixWeight_true {r q : ℕ} :
    prefixWeight (fun _ : Fin r ↦ true) q = min q r := by
  induction r generalizing q with
  | zero => simp [prefixWeight]
  | succ r ih =>
      cases q with
      | zero => simp [prefixWeight]
      | succ q =>
          simp only [prefixWeight, if_true]
          rw [show Fin.tail (fun _ : Fin (r + 1) ↦ true) =
            (fun _ : Fin r ↦ true) by rfl, ih]
          omega

theorem sum_prefixCoefficients {r q : ℕ} :
    (∑ i : Fin r, prefixCoefficients q i) = ((min q r : ℕ) : ℝ) := by
  have h := prefixWeight_eq_sum (fun _ : Fin r ↦ true) q
  rw [prefixWeight_true] at h
  simp only [if_true] at h
  change (∑ i : Fin r, if i.val < q then (1 : ℝ) else 0) = _
  exact_mod_cast h.symm

/-- Complementation for the normalized counting probability. -/
theorem uniformProbability_not {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (P : Ω → Prop) :
    uniformProbability (fun omega ↦ ¬P omega) =
      1 - uniformProbability P := by
  classical
  simp only [uniformProbability]
  have hcard : (Finset.univ.filter fun omega : Ω ↦ ¬P omega).card +
      (Finset.univ.filter P).card = Fintype.card Ω := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext omega
      by_cases h : P omega <;> simp [h]
    · rw [Finset.disjoint_left]
      intro omega hnot hyes
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot hyes
      exact hnot hyes
  have hcardPos : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hcardReal :
      ((Finset.univ.filter fun omega : Ω ↦ ¬P omega).card : ℝ) +
        (Finset.univ.filter P).card = Fintype.card Ω := by
    exact_mod_cast hcard
  apply (div_eq_iff hcardPos.ne').2
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hcardPos.ne']
  apply eq_sub_iff_add_eq.mpr
  convert hcardReal using 1
  congr 1
  all_goals
    norm_cast
    apply congrArg Finset.card
    ext omega
    simp

/-- Two-sided concentration of the adaptive prefix count.  This is an exact
fixed-slice statement, obtained by transporting through `sliceEquiv`. -/
theorem adaptivePrefix_two_sided_probability {n m q : ℕ}
    (hm : m ≤ n.choose 2) (hmpos : 0 < m) (t : ℝ) (ht : 0 ≤ t)
    [Nonempty (BoolSlice (Fin (n.choose 2)) m)] :
    uniformProbability (fun omega : BoolSlice (Fin (n.choose 2)) m ↦
      t ≤ |(prefixWeight
          (AdaptiveTree.answerEquiv (canonicalDFSTree n) omega.1) q : ℝ) -
        (m : ℝ) / (n.choose 2 : ℝ) * (min q (n.choose 2) : ℕ)|) ≤
      2 * Real.exp (-t ^ 2 / (32 * m)) := by
  let : Nonempty (Fin (n.choose 2)) :=
    Fin.pos_iff_nonempty.mp (lt_of_lt_of_le hmpos hm)
  let E := (canonicalDFSTree n).sliceEquiv m
  let a : Fin (n.choose 2) → ℝ := prefixCoefficients q
  let center : ℝ :=
    (m : ℝ) / (n.choose 2 : ℝ) * ((min q (n.choose 2) : ℕ) : ℝ)
  let P : BoolSlice (Fin (n.choose 2)) m → Prop := fun omega ↦
    t ≤ |Erdos636.AugmentationGraphPartial.sliceSum m a omega - center|
  have hbounded : ∀ i, |a i| ≤ (1 : ℝ) := by
    intro i
    by_cases hi : i.val < q <;> simp [a, prefixCoefficients, hi]
  have hraw : uniformProbability P ≤
      2 * Real.exp (-t ^ 2 / (32 * m)) := by
    have h :=
      Erdos636.AugmentationGraphPartial.boolSlice_sum_two_sided_probability
        m (by simpa using hm) hmpos a 1 t (by norm_num) ht hbounded
    rw [Erdos636.AugmentationGraphPartial.uniformExpectation_sliceSum
        m (by simpa using hm) a] at h
    rw [show (∑ i : Fin (n.choose 2), a i) =
        ((min q (n.choose 2) : ℕ) : ℝ) from sum_prefixCoefficients] at h
    have h' : uniformProbability P ≤
        2 * Real.exp (-t ^ 2 / (2 * (m : ℝ) * (4 : ℝ) ^ 2)) := by
      simpa [P, center] using h
    convert h' using 1
    all_goals ring_nf
  calc
    uniformProbability (fun omega : BoolSlice (Fin (n.choose 2)) m ↦
        t ≤ |(prefixWeight
            (AdaptiveTree.answerEquiv (canonicalDFSTree n) omega.1) q : ℝ) -
          (m : ℝ) / (n.choose 2 : ℝ) *
            (min q (n.choose 2) : ℕ)|) =
        uniformProbability (fun omega ↦ P (E omega)) := by
          apply congrArg uniformProbability
          funext omega
          simp only [P, E, center]
          rw [sliceSum_prefixCoefficients]
          rw [AdaptiveTree.sliceEquiv_val]
    _ = uniformProbability P :=
      Erdos636.SlicePersistence.uniformProbability_equiv E P
    _ ≤ 2 * Real.exp (-t ^ 2 / (32 * m)) := hraw

end

end
end

/-! ### Upstream module `ErdosProblems/Erdos900.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
This is a Lean formalization of a solution to Erdős Problem 900.
https://www.erdosproblems.com/forum/thread/900

Informal authors:
- Miklós Ajtai
- János Komlós
- Endre Szemerédi

Formal authors:
- Codex
- GPT-5.6 Sol

URLs:
- https://github.com/plby/lean-proofs/blob/main/ErdosProblems/Erdos900.md
-/

/-!
# Erdős Problem 900

Ajtai--Komlós--Szemerédi's theorem that every supercritical uniform random
graph has, with high probability, a path of positive linear length.  The
accompanying reconstruction and formalization guide is `tex/900.tex`.
-/

open _root_.Filter _root_.Set
open scoped BigOperators _root_.SimpleGraph _root_.Topology

noncomputable section

/-- Densities above the phase transition `1/2`. -/
abbrev Density := Set.Ioi (1 / 2 : ℝ)

/-- The right-hand filter at the excluded endpoint `1/2`. -/
def densityAtHalf : Filter Density :=
  Filter.comap ((↑) : Density → ℝ) (𝓝[>] (1 / 2 : ℝ))

/-- A graph on `Fin n` contains a simple path with at least `a*n` edges.

The path with `k+1` vertices has `k` edges, so the ceiling makes this exactly
the usual real-valued lower bound on path length. -/
def HasLongPath (n : ℕ) (a : ℝ) (G : SimpleGraph (Fin n)) : Prop :=
  SimpleGraph.pathGraph (⌈a * n⌉₊ + 1) ⊑ G

theorem HasLongPath.mono {n : ℕ} {a b : ℝ} {G : SimpleGraph (Fin n)}
    (hab : a ≤ b) (h : HasLongPath n b G) : HasLongPath n a G := by
  have hceil : ⌈a * n⌉₊ + 1 ≤ ⌈b * n⌉₊ + 1 := by
    gcongr
  exact ⟨h.some.comp (pathInitialCopy hceil)⟩

/-- The integer number of edges prescribed by density `c`. -/
def edgeBudget (c : ℝ) (n : ℕ) : ℕ := ⌊c * n⌋₊

/-- Exact success probability in the uniform `floor(c*n)`-edge model.

The Boolean coordinates are indexed by the canonical enumeration of the
`n.choose 2` possible edges.  The infeasible small-`n` case has probability
zero; for every fixed `c` it disappears eventually. -/
def fixedPathProbability (c a : ℝ) (n : ℕ) : ℝ := by
  classical
  let m := edgeBudget c n
  if h : m ≤ n.choose 2 then
    letI : Nonempty (Erdos88.Fourier.BoolSlice (Fin (n.choose 2)) m) :=
      boolSliceNonempty (by simpa using h)
    exact Erdos88.Concentration.uniformProbability
      (fun omega : Erdos88.Fourier.BoolSlice (Fin (n.choose 2)) m ↦
        HasLongPath n a (canonicalGraph n omega.1))
  else
    exact 0

/-- "With high probability" for a fixed density and path fraction. -/
def WHP (c a : ℝ) : Prop :=
  Tendsto (fixedPathProbability c a) atTop (𝓝 1)

theorem fixedPathProbability_le_one (c a : ℝ) (n : ℕ) :
    fixedPathProbability c a n ≤ 1 := by
  classical
  by_cases h : edgeBudget c n ≤ n.choose 2
  · let : Nonempty (Erdos88.Fourier.BoolSlice
        (Fin (n.choose 2)) (edgeBudget c n)) :=
      boolSliceNonempty (by simpa using h)
    simpa [fixedPathProbability, h] using
      (Erdos88.Concentration.uniformProbability_le_one
        (fun omega : Erdos88.Fourier.BoolSlice
            (Fin (n.choose 2)) (edgeBudget c n) ↦
          HasLongPath n a (canonicalGraph n omega.1)))
  · simp [fixedPathProbability, h]

theorem fixedPathProbability_mono_fraction {c a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    fixedPathProbability c b n ≤ fixedPathProbability c a n := by
  classical
  by_cases h : edgeBudget c n ≤ n.choose 2
  · let : Nonempty (Erdos88.Fourier.BoolSlice
        (Fin (n.choose 2)) (edgeBudget c n)) :=
      boolSliceNonempty (by simpa using h)
    simp only [fixedPathProbability, h, dite_true]
    apply Erdos88.Concentration.uniformProbability_mono
    intro omega hpath
    exact hpath.mono hab
  · simp [fixedPathProbability, h]

theorem WHP.mono_fraction {c a b : ℝ} (h : WHP c b) (hab : a ≤ b) : WHP c a := by
  have hlo : ∀ n, fixedPathProbability c b n ≤ fixedPathProbability c a n :=
    fixedPathProbability_mono_fraction hab
  have hhi : ∀ n, fixedPathProbability c a n ≤ 1 :=
    fixedPathProbability_le_one c a
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    h tendsto_const_nhds hlo hhi

/-! ## The adaptive-DFS asymptotic lemma -/

private def queryBudget (A : ℝ) (n : ℕ) : ℕ :=
  ⌊A * (n : ℝ) ^ 2⌋₊

private def lowerWindow (L : ℝ) (n : ℕ) : ℕ := ⌈L * n⌉₊
private def upperWindow (U : ℝ) (n : ℕ) : ℕ := ⌊U * n⌋₊
private def rootCap (s : ℝ) (n : ℕ) : ℕ := ⌈s * n⌉₊ + 1

private theorem floorLinear_ratio_tendsto {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ ↦ (⌊a * (n : ℝ)⌋₊ : ℝ) / n)
      atTop (𝓝 a) := by
  simpa [Function.comp_def] using
    (tendsto_nat_floor_mul_div_atTop ha).comp
      (tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop)

private theorem ceilLinear_ratio_tendsto {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ ↦ (⌈a * (n : ℝ)⌉₊ : ℝ) / n)
      atTop (𝓝 a) := by
  simpa [Function.comp_def] using
    (tendsto_nat_ceil_mul_div_atTop ha).comp
      (tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop)

private theorem floorQuadratic_ratio_tendsto {A : ℝ} (hA : 0 ≤ A) :
    Tendsto (fun n : ℕ ↦ (queryBudget A n : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 A) := by
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hn2 : Tendsto (fun n : ℕ ↦ (n : ℝ) * n) atTop atTop :=
    hn.atTop_mul_atTop₀ hn
  simpa [queryBudget, pow_two, Function.comp_def] using
    (tendsto_nat_floor_mul_div_atTop hA).comp hn2

private theorem chooseTwo_ratio_tendsto :
    Tendsto (fun n : ℕ ↦ (n.choose 2 : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have hlim :=
    ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)).sub
      tendsto_one_div_atTop_nhds_zero_nat).div_const 2
  have hlim' : Tendsto (fun n : ℕ ↦ (1 - 1 / (n : ℝ)) / 2)
      atTop (𝓝 (1 / 2 : ℝ)) := by simpa using hlim
  apply hlim'.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Nat.cast_choose_two]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp

private theorem choose_root_le_rootCap {A s : ℝ}
    (hA : 0 ≤ A) (hs : 0 ≤ s) (hroot : 2 * A < s ^ 2)
    (n r : ℕ) (hr : r.choose 2 ≤ queryBudget A n) :
    r ≤ rootCap s n := by
  by_cases hn : n = 0
  · subst n
    simp only [queryBudget, Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0),
      mul_zero, Nat.floor_zero, rootCap, Nat.ceil_zero, zero_add] at hr ⊢
    have hz : r.choose 2 = 0 := by omega
    have hlt : r < 2 := Nat.choose_eq_zero_iff.mp hz
    omega
  by_contra hle
  have hrcap : rootCap s n < r := Nat.lt_of_not_ge hle
  have hceil : s * (n : ℝ) ≤ (⌈s * (n : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have hrCast : ((rootCap s n : ℕ) : ℝ) < r := by exact_mod_cast hrcap
  have hsn0 : 0 ≤ s * (n : ℝ) := mul_nonneg hs (Nat.cast_nonneg n)
  have hsnr : s * (n : ℝ) < (r : ℝ) := by
    simp only [rootCap, Nat.cast_add, Nat.cast_one] at hrCast
    linarith
  have hsnrm1 : s * (n : ℝ) < (r : ℝ) - 1 := by
    simp only [rootCap, Nat.cast_add, Nat.cast_one] at hrCast
    linarith
  have hmul : (s * (n : ℝ)) * (s * (n : ℝ)) <
      (r : ℝ) * ((r : ℝ) - 1) := by
    nlinarith [mul_pos (sub_pos.mpr hsnr) (sub_pos.mpr hsnrm1)]
  have hrReal : (r.choose 2 : ℝ) ≤ (queryBudget A n : ℝ) := by
    exact_mod_cast hr
  rw [Nat.cast_choose_two] at hrReal
  have hqReal : (queryBudget A n : ℝ) ≤ A * (n : ℝ) ^ 2 := by
    exact Nat.floor_le (mul_nonneg hA (sq_nonneg _))
  have hnpos : (0 : ℝ) < n := by positivity
  nlinarith [mul_pos (sub_pos.mpr hroot) (sq_pos_of_pos hnpos)]

/-- The analytic/probabilistic engine.  Its hypotheses are the strict
inequalities left by the DFS counting certificate after normalization. -/
theorem WHP_of_DFS_parameters {c A s D L U : ℝ}
    (hc : 0 < c) (hA : 0 < A) (hAhalf : A < 1 / 2)
    (hs : 0 < s) (hroot : 2 * A < s ^ 2)
    (hD : 0 ≤ D) (hDL : D < L) (hLM : L < 2 * c * A)
    (hMU : 2 * c * A < U) (hUs : U + s < 1)
    (hrectangle : A < (L - D) * (1 - U - s)) :
    WHP c D := by
  let m : ℕ → ℕ := edgeBudget c
  let q : ℕ → ℕ := queryBudget A
  let lo : ℕ → ℕ := lowerWindow L
  let hi : ℕ → ℕ := upperWindow U
  let roots : ℕ → ℕ := rootCap s
  let km : ℕ → ℕ := fun n ↦ ⌈D * (n : ℝ)⌉₊
  let N : ℕ → ℕ := fun n ↦ n.choose 2
  let center : ℕ → ℝ := fun n ↦
    (m n : ℝ) / (N n : ℝ) * (min (q n) (N n) : ℕ)
  have hL0 : 0 ≤ L := le_trans hD hDL.le
  have hM0 : 0 < 2 * c * A := by positivity
  have hU0 : 0 ≤ U := (hM0.trans hMU).le
  have hmLim : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 c) := by
    simpa [m, edgeBudget] using floorLinear_ratio_tendsto hc.le
  have hqLim : Tendsto (fun n : ℕ ↦ (q n : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 A) := by
    simpa [q] using floorQuadratic_ratio_tendsto hA.le
  have hloLim : Tendsto (fun n : ℕ ↦ (lo n : ℝ) / n)
      atTop (𝓝 L) := by
    simpa [lo, lowerWindow] using ceilLinear_ratio_tendsto hL0
  have hhiLim : Tendsto (fun n : ℕ ↦ (hi n : ℝ) / n)
      atTop (𝓝 U) := by
    simpa [hi, upperWindow] using floorLinear_ratio_tendsto hU0
  have hkmLim : Tendsto (fun n : ℕ ↦ (km n : ℝ) / n)
      atTop (𝓝 D) := by
    simpa [km] using ceilLinear_ratio_tendsto hD
  have hrootsLim : Tendsto (fun n : ℕ ↦ (roots n : ℝ) / n)
      atTop (𝓝 s) := by
    have h := (ceilLinear_ratio_tendsto hs.le).add
      (tendsto_one_div_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ ↦ (1 : ℝ) / n) atTop (𝓝 0))
    have h' : Tendsto
        (fun n : ℕ ↦ (⌈s * (n : ℝ)⌉₊ : ℝ) / n + 1 / n)
        atTop (𝓝 s) := by simpa using h
    apply h'.congr'
    filter_upwards [] with n
    simp [roots, rootCap, add_div]
  have hNLim : Tendsto (fun n : ℕ ↦ (N n : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa [N] using chooseTwo_ratio_tendsto
  have hqN : ∀ᶠ n : ℕ in atTop, q n ≤ N n := by
    have hlt := hqLim.eventually_lt hNLim hAhalf
    filter_upwards [hlt, eventually_ge_atTop 1] with n hnratio hn
    have hnpos : (0 : ℝ) < n := by positivity
    have hcast : (q n : ℝ) < N n := by
      exact (div_lt_div_iff_of_pos_right (sq_pos_of_pos hnpos)).mp hnratio
    exact (Nat.cast_lt.mp hcast).le
  have hkmlo : ∀ᶠ n : ℕ in atTop, km n ≤ lo n := by
    have hlt := hkmLim.eventually_lt hloLim hDL
    filter_upwards [hlt, eventually_ge_atTop 1] with n hnratio hn
    have hnpos : (0 : ℝ) < n := by positivity
    have hcast : (km n : ℝ) < lo n :=
      (div_lt_div_iff_of_pos_right hnpos).mp hnratio
    exact (Nat.cast_lt.mp hcast).le
  have hsumLim : Tendsto (fun n : ℕ ↦ ((hi n + roots n : ℕ) : ℝ) / n)
      atTop (𝓝 (U + s)) := by
    have h := hhiLim.add hrootsLim
    apply h.congr'
    filter_upwards [] with n
    simp [add_div]
  have hsumN : ∀ᶠ n : ℕ in atTop, hi n + roots n < n := by
    have hlt := hsumLim.eventually_lt tendsto_const_nhds hUs
    filter_upwards [hlt, eventually_ge_atTop 1] with n hnratio hn
    have hnpos : (0 : ℝ) < n := by positivity
    have hcast : ((hi n + roots n : ℕ) : ℝ) < n := by
      have := (div_lt_iff₀ hnpos).mp hnratio
      simpa using this
    exact Nat.cast_lt.mp hcast
  have hleftLim : Tendsto
      (fun n : ℕ ↦ ((lo n - km n : ℕ) : ℝ) / n)
      atTop (𝓝 (L - D)) := by
    have h := hloLim.sub hkmLim
    apply h.congr'
    filter_upwards [hkmlo] with n hn
    rw [Nat.cast_sub hn, sub_div]
  have hrightLim : Tendsto
      (fun n : ℕ ↦ ((n - hi n - roots n : ℕ) : ℝ) / n)
      atTop (𝓝 (1 - U - s)) := by
    have h := (tendsto_const_nhds :
      Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)).sub hsumLim
    have h' : Tendsto (fun n : ℕ ↦ 1 - ((hi n + roots n : ℕ) : ℝ) / n)
        atTop (𝓝 (1 - U - s)) := by
      convert h using 1
      all_goals ring_nf
    apply h'.congr'
    filter_upwards [hsumN, eventually_ge_atTop 1] with n hsum hn
    have hle : hi n + roots n ≤ n := hsum.le
    rw [Nat.sub_sub, Nat.cast_sub hle]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have hproductLim : Tendsto
      (fun n : ℕ ↦
        (((lo n - km n) * (n - hi n - roots n) : ℕ) : ℝ) /
          (n : ℝ) ^ 2)
      atTop (𝓝 ((L - D) * (1 - U - s))) := by
    have h := hleftLim.mul hrightLim
    apply h.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  have hrectN : ∀ᶠ n : ℕ in atTop,
      q n < (lo n - km n) * (n - hi n - roots n) := by
    have hlt := hqLim.eventually_lt hproductLim hrectangle
    filter_upwards [hlt, eventually_ge_atTop 1] with n hnratio hn
    have hnpos : (0 : ℝ) < n := by positivity
    have hcast : (q n : ℝ) <
        ((lo n - km n) * (n - hi n - roots n) : ℕ) :=
      (div_lt_div_iff_of_pos_right (sq_pos_of_pos hnpos)).mp hnratio
    exact Nat.cast_lt.mp hcast
  have hcenterLim : Tendsto (fun n : ℕ ↦ center n / n)
      atTop (𝓝 (2 * c * A)) := by
    have hraw' : Tendsto
        (fun n : ℕ ↦ ((m n : ℝ) / n) *
          ((q n : ℝ) / (n : ℝ) ^ 2) /
          ((N n : ℝ) / (n : ℝ) ^ 2))
        atTop (𝓝 (c * A / (1 / 2 : ℝ))) :=
      (hmLim.mul hqLim).div hNLim (by norm_num)
    have hraw'' : Tendsto
        (fun n : ℕ ↦ ((m n : ℝ) / n) *
          ((q n : ℝ) / (n : ℝ) ^ 2) /
          ((N n : ℝ) / (n : ℝ) ^ 2))
        atTop (𝓝 (2 * c * A)) := by
      convert hraw' using 1
      all_goals ring_nf
    apply hraw''.congr'
    filter_upwards [hqN, eventually_ge_atTop 2] with n hqn hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hNpos : (0 : ℝ) < N n := by
      dsimp [N]
      rw [Nat.cast_pos]
      exact Nat.choose_pos hn
    simp only [center, min_eq_left hqn]
    field_simp
  let tau : ℝ := min (2 * c * A - L) (U - 2 * c * A) / 2
  have htau : 0 < tau := by
    dsimp [tau]
    positivity
  have hlower : L + tau < 2 * c * A := by
    have hmin := min_le_left (2 * c * A - L) (U - 2 * c * A)
    dsimp [tau]
    nlinarith
  have hupper : 2 * c * A < U - tau := by
    have hmin := min_le_right (2 * c * A - L) (U - 2 * c * A)
    dsimp [tau]
    nlinarith
  have hcenterWindow : ∀ᶠ n : ℕ in atTop,
      (L + tau) * n < center n ∧ center n < (U - tau) * n := by
    have hlo' := hcenterLim.eventually_const_lt hlower
    have hhi' := hcenterLim.eventually_lt_const hupper
    filter_upwards [hlo', hhi', eventually_ge_atTop 1] with n hlo' hhi' hn
    have hnpos : (0 : ℝ) < n := by positivity
    constructor
    · exact (lt_div_iff₀ hnpos).mp (by simpa [mul_comm] using hlo')
    · exact (div_lt_iff₀ hnpos).mp (by simpa [mul_comm] using hhi')
  have hmPos : ∀ᶠ n : ℕ in atTop, 0 < m n := by
    have h := hmLim.eventually_const_lt hc
    filter_upwards [h, eventually_ge_atTop 1] with n hratio hn
    have hnpos : (0 : ℝ) < n := by positivity
    have : (0 : ℝ) < m n := by
      rcases (div_pos_iff.mp hratio) with hpos | hneg
      · exact hpos.1
      · exact (not_lt_of_ge (Nat.cast_nonneg n) hneg.2).elim
    exact_mod_cast this
  have hmUpper : ∀ᶠ n : ℕ in atTop,
      (m n : ℝ) < (c + 1) * n := by
    have h := hmLim.eventually_lt_const (lt_add_one c)
    filter_upwards [h, eventually_ge_atTop 1] with n hratio hn
    have hnpos : (0 : ℝ) < n := by positivity
    exact (div_lt_iff₀ hnpos).mp (by simpa [mul_comm] using hratio)
  have hmN : ∀ᶠ n : ℕ in atTop, m n ≤ N n := by
    have hNquarter := hNLim.eventually_const_lt (by norm_num : (1 / 4 : ℝ) < 1 / 2)
    have hlarge : ∀ᶠ n : ℕ in atTop, 4 * (c + 1) < (n : ℝ) :=
      (tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop) (eventually_gt_atTop _)
    filter_upwards [hmUpper, hNquarter, hlarge, eventually_ge_atTop 2]
      with n hmup hNq hnlarge hn
    have hnpos : (0 : ℝ) < n := by positivity
    have hNlower : (n : ℝ) ^ 2 / 4 < N n := by
      have := (lt_div_iff₀ (sq_pos_of_pos hnpos)).mp hNq
      nlinarith
    have hmreal : (m n : ℝ) < N n := by
      nlinarith
    exact (Nat.cast_lt.mp hmreal).le
  let rate : ℕ → ℝ := fun n ↦
    (tau * (n : ℝ)) ^ 2 / (32 * (m n : ℝ))
  let tail : ℕ → ℝ := fun n ↦ 2 * Real.exp (-rate n)
  have hcoefficient : Tendsto
      (fun n : ℕ ↦ tau ^ 2 / (32 * ((m n : ℝ) / n))) atTop
      (𝓝 (tau ^ 2 / (32 * c))) := by
    exact tendsto_const_nhds.div
      (tendsto_const_nhds.mul hmLim) (by positivity)
  have hcoefficientPos : 0 < tau ^ 2 / (32 * c) := by positivity
  have hrate : Tendsto rate atTop atTop := by
    have hraw :=
      (tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop).atTop_mul_pos
          hcoefficientPos hcoefficient
    apply hraw.congr'
    filter_upwards [hmPos, eventually_ge_atTop 1] with n hmpos hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hm0 : (m n : ℝ) ≠ 0 := by positivity
    simp only [rate]
    field_simp
  have htail : Tendsto tail atTop (𝓝 0) := by
    have hexp := Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp hrate)
    have hmul := (tendsto_const_nhds :
      Tendsto (fun _ : ℕ ↦ (2 : ℝ)) atTop (𝓝 2)).mul hexp
    simpa [tail] using hmul
  have hlowerProbability : ∀ᶠ n : ℕ in atTop,
      1 - tail n ≤ fixedPathProbability c D n := by
    filter_upwards [hqN, hkmlo, hsumN, hrectN, hcenterWindow,
      hmPos, hmN, eventually_ge_atTop 2]
      with n hqn hkmn hsum hrect hwindow hmpos hmn hn
    let : Nonempty (Erdos88.Fourier.BoolSlice (Fin (N n)) (m n)) :=
      boolSliceNonempty (by simpa using hmn)
    let X : Erdos88.Fourier.BoolSlice (Fin (N n)) (m n) → ℕ :=
      fun omega ↦ prefixWeight
        (AdaptiveTree.answerEquiv (canonicalDFSTree n) omega.1) (q n)
    let Good : Erdos88.Fourier.BoolSlice (Fin (N n)) (m n) → Prop :=
      fun omega ↦ HasLongPath n D (canonicalGraph n omega.1)
    let Bad : Erdos88.Fourier.BoolSlice (Fin (N n)) (m n) → Prop :=
      fun omega ↦ tau * n ≤ |(X omega : ℝ) - center n|
    have hpathOfWindow (omega : Erdos88.Fourier.BoolSlice (Fin (N n)) (m n))
        (hw : lo n ≤ X omega ∧ X omega ≤ hi n) : Good omega := by
      have hp := canonicalGraph_hasPath_of_prefix_window
        (n := n) (q := q n) (k := km n + 1)
        (lo := lo n) (hi := hi n) (rootCap := roots n)
        (by simpa [N] using hqn)
        (fun r hr ↦ choose_root_le_rootCap hA.le hs.le hroot n r hr)
        hsum (by simpa using hrect) omega.1 hw.1 hw.2
      simpa [Good, HasLongPath, km] using hp
    have hfailureBad : ∀ omega, ¬Good omega → Bad omega := by
      intro omega hfailure
      have hnotWindow : ¬(lo n ≤ X omega ∧ X omega ≤ hi n) := by
        intro hw
        exact hfailure (hpathOfWindow omega hw)
      by_cases hloX : lo n ≤ X omega
      · have hhiX : hi n < X omega := by omega
        have hfloor : U * (n : ℝ) < (⌊U * (n : ℝ)⌋₊ : ℝ) + 1 :=
          Nat.lt_floor_add_one (U * (n : ℝ))
        have hXreal : U * (n : ℝ) < (X omega : ℝ) := by
          have hsucc : ⌊U * (n : ℝ)⌋₊ + 1 ≤ X omega := by
            dsimp [hi, upperWindow] at hhiX
            omega
          have hsuccCast : (⌊U * (n : ℝ)⌋₊ : ℝ) + 1 ≤ X omega := by
            exact_mod_cast hsucc
          linarith
        have habs : |(X omega : ℝ) - center n| =
            (X omega : ℝ) - center n := abs_of_nonneg (by
              nlinarith [hwindow.2])
        dsimp [Bad]
        rw [habs]
        nlinarith [hwindow.2]
      · have hXlo : X omega < lo n := Nat.lt_of_not_ge hloX
        have hcast : (X omega : ℝ) + 1 ≤ lo n := by exact_mod_cast hXlo
        have hceil : ((lo n : ℕ) : ℝ) < L * (n : ℝ) + 1 := by
          dsimp [lo, lowerWindow]
          exact Nat.ceil_lt_add_one (mul_nonneg hL0 (Nat.cast_nonneg n))
        have hXreal : (X omega : ℝ) < L * (n : ℝ) := by linarith
        have habs : |(X omega : ℝ) - center n| =
            center n - (X omega : ℝ) := by
          rw [abs_of_nonpos]
          · ring
          · nlinarith [hwindow.1]
        dsimp [Bad]
        rw [habs]
        nlinarith [hwindow.1]
    have hconc : Erdos88.Concentration.uniformProbability Bad ≤ tail n := by
      have h := adaptivePrefix_two_sided_probability
        (n := n) (m := m n) (q := q n) (by simpa [N] using hmn)
        hmpos (tau * n) (by positivity)
      have h' : Erdos88.Concentration.uniformProbability Bad ≤
          2 * Real.exp (-(tau * n) ^ 2 / (32 * (m n : ℝ))) := by
        simpa [Bad, X, center, N] using h
      change Erdos88.Concentration.uniformProbability Bad ≤
        2 * Real.exp (-((tau * n) ^ 2 / (32 * (m n : ℝ))))
      convert h' using 1
      all_goals ring_nf
    have hfailProb :
        Erdos88.Concentration.uniformProbability (fun omega ↦ ¬Good omega) ≤
          Erdos88.Concentration.uniformProbability Bad :=
      Erdos88.Concentration.uniformProbability_mono hfailureBad
    have hgoodLower : 1 - tail n ≤
        Erdos88.Concentration.uniformProbability Good := by
      rw [uniformProbability_not] at hfailProb
      nlinarith
    simpa [fixedPathProbability, m, N, Good, hmn] using hgoodLower
  have hupperProbability : ∀ᶠ n : ℕ in atTop,
      fixedPathProbability c D n ≤ 1 :=
    Filter.Eventually.of_forall (fixedPathProbability_le_one c D)
  have hlowerLimit : Tendsto (fun n : ℕ ↦ 1 - tail n) atTop (𝓝 1) := by
    convert (tendsto_const_nhds :
      Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)).sub htail using 1
    all_goals ring_nf
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlowerLimit
    tendsto_const_nhds hlowerProbability hupperProbability

/-- Every density strictly above `1/2` admits some positive certified path
fraction. -/
theorem exists_positive_WHP (c : ℝ) (hc : 1 / 2 < c) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ WHP c d := by
  let B : ℝ := (2 * c + 3) / 4
  let C : ℝ := (6 * c - 1) / 8
  let s : ℝ := (B - 1) / (16 * B * (C + 1))
  let A : ℝ := s ^ 2 / 4
  let M : ℝ := 2 * c * A
  let d : ℝ := (M - A) / 4
  let L : ℝ := (M + A) / 2
  let U : ℝ := (3 * M - A) / 2
  have hc0 : 0 < c := by linarith
  have hB : 1 < B := by
    dsimp [B]
    linarith
  have hC : 0 < C := by
    dsimp [C]
    linarith
  have hs : 0 < s := by
    dsimp [s]
    positivity
  have hsC : C * s < 1 / 16 := by
    dsimp [s]
    rw [show C * ((B - 1) / (16 * B * (C + 1))) =
      C * (B - 1) / (16 * B * (C + 1)) by ring]
    rw [div_lt_iff₀ (by positivity : 0 < 16 * B * (C + 1))]
    nlinarith
  have hsSmall : s < 1 / 16 := by
    dsimp [s]
    rw [div_lt_iff₀ (by positivity : 0 < 16 * B * (C + 1))]
    nlinarith [mul_pos (sub_pos.mpr hB) hC]
  have hA : 0 < A := by dsimp [A]; positivity
  have hAhalf : A < 1 / 2 := by
    dsimp [A]
    nlinarith [sq_nonneg (s - 1 / 16)]
  have hroot : 2 * A < s ^ 2 := by
    dsimp [A]
    nlinarith [sq_pos_of_pos hs]
  have hM : M = 2 * c * A := rfl
  have hd : 0 < d := by
    dsimp [d, M]
    nlinarith [mul_pos (sub_pos.mpr (by linarith : 1 < 2 * c)) hA]
  have hUformula : U = C * s ^ 2 := by
    dsimp [U, M, A, C]
    ring
  have hUs : U + s < 1 := by
    rw [hUformula]
    have hUsmall : C * s ^ 2 < s / 16 := by
      nlinarith [mul_pos hs (sub_pos.mpr hsC)]
    nlinarith
  have hd1 : d < 1 := by
    have hdU : d < U := by
      dsimp [d, U, M]
      nlinarith [mul_pos hc0 hA]
    nlinarith
  have hdL : d < L := by
    dsimp [d, L, M]
    nlinarith [mul_pos hc0 hA]
  have hLM : L < 2 * c * A := by
    dsimp [L, M]
    nlinarith [mul_pos (sub_pos.mpr (by linarith : 1 < 2 * c)) hA]
  have hMU : 2 * c * A < U := by
    dsimp [U, M]
    nlinarith [mul_pos (sub_pos.mpr (by linarith : 1 < 2 * c)) hA]
  have hBformula : L - d = B * A := by
    dsimp [L, d, M, B]
    ring
  have hmargin : 1 < B * (1 - U - s) := by
    have hratio : s < (B - 1) / B := by
      dsimp [s]
      rw [div_lt_div_iff₀ (by positivity : 0 < 16 * B * (C + 1))
        (by positivity : 0 < B)]
      nlinarith [mul_pos (sub_pos.mpr hB) hC]
    have hUsmall : U + s < (B - 1) / B := by
      rw [hUformula]
      have hquad : C * s ^ 2 < s / 16 := by
        nlinarith [mul_pos hs (sub_pos.mpr hsC)]
      have hscaled : 17 * s / 16 < (B - 1) / B := by
        dsimp [s]
        rw [show 17 * ((B - 1) / (16 * B * (C + 1))) / 16 =
          17 * (B - 1) / (16 * (16 * B * (C + 1))) by
            field_simp]
        rw [div_lt_div_iff₀
          (by positivity : 0 < 16 * (16 * B * (C + 1)))
          (by positivity : 0 < B)]
        have hfac : 0 < (B - 1) * B := by positivity
        have hgap : 0 < 256 * (C + 1) - 17 := by nlinarith
        nlinarith [mul_pos hfac hgap]
      nlinarith
    have hmul := mul_lt_mul_of_pos_left hUsmall (by positivity : 0 < B)
    have hmul' : B * (U + s) < B - 1 := by
      calc
        B * (U + s) < B * ((B - 1) / B) := hmul
        _ = B - 1 := by field_simp
    nlinarith
  have hrect : A < (L - d) * (1 - U - s) := by
    rw [hBformula]
    nlinarith [mul_pos hA (sub_pos.mpr hmargin)]
  refine ⟨d, hd, hd1, ?_⟩
  exact WHP_of_DFS_parameters hc0 hA hAhalf hs hroot hd.le hdL hLM hMU
    hUs hrect

theorem WHP_zero (c : ℝ) (hc : 1 / 2 < c) : WHP c 0 := by
  obtain ⟨d, hd, hd1, hwhp⟩ := exists_positive_WHP c hc
  exact hwhp.mono_fraction hd.le

/-- Uniformly for all sufficiently large densities, the certified path
fraction is at least `1 - eps`. -/
theorem dense_WHP (eps : ℝ) (heps : 0 < eps) (heps1 : eps < 1) :
    ∃ C : ℝ, ∀ c : ℝ, C ≤ c → WHP c (1 - eps) := by
  let D : ℝ := 1 - eps
  let s : ℝ := eps / 8
  let M : ℝ := 1 - eps / 2
  let L : ℝ := 1 - 3 * eps / 4
  let U : ℝ := 1 - eps / 4
  let C : ℝ := max 1 (65 * M / eps ^ 2)
  refine ⟨C, ?_⟩
  intro c hc
  let A : ℝ := M / (2 * c)
  have hM : 0 < M := by dsimp [M]; linarith
  have hM1 : M < 1 := by dsimp [M]; linarith
  have hC1 : 1 ≤ C := le_max_left _ _
  have hc1 : 1 ≤ c := hC1.trans hc
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc1
  have hCbig : 65 * M / eps ^ 2 ≤ C := le_max_right _ _
  have hcbig : 65 * M / eps ^ 2 ≤ c := hCbig.trans hc
  have hA : 0 < A := by dsimp [A]; positivity
  have hAhalf : A < 1 / 2 := by
    dsimp [A]
    rw [div_lt_iff₀ (by positivity : 0 < 2 * c)]
    nlinarith
  have hs : 0 < s := by dsimp [s]; positivity
  have hroot : 2 * A < s ^ 2 := by
    have heps2 : 0 < eps ^ 2 := sq_pos_of_pos heps
    have hscaled := (div_le_iff₀ heps2).mp hcbig
    dsimp [A, s]
    rw [show 2 * (M / (2 * c)) = M / c by field_simp]
    rw [div_lt_iff₀ hc0]
    nlinarith
  have hD : 0 ≤ D := by dsimp [D]; linarith
  have hDL : D < L := by dsimp [D, L]; linarith
  have hmean : 2 * c * A = M := by
    dsimp [A]
    field_simp
  have hLM : L < 2 * c * A := by rw [hmean]; dsimp [L, M]; linarith
  have hMU : 2 * c * A < U := by rw [hmean]; dsimp [M, U]; linarith
  have hUs : U + s < 1 := by dsimp [U, s]; linarith
  have hrectValue : (L - D) * (1 - U - s) = eps ^ 2 / 32 := by
    dsimp [L, D, U, s]
    ring
  have hrect : A < (L - D) * (1 - U - s) := by
    rw [hrectValue]
    have heps2 : 0 < eps ^ 2 := sq_pos_of_pos heps
    have hscaled := (div_le_iff₀ heps2).mp hcbig
    dsimp [A]
    rw [div_lt_iff₀ (by positivity : 0 < 2 * c)]
    nlinarith
  exact WHP_of_DFS_parameters hc0 hA hAhalf hs hroot hD hDL hLM hMU
    hUs hrect

/-! ## Assemble one function with both endpoint limits -/

def denseFraction (k : ℕ) : ℝ := 1 - 1 / ((k : ℝ) + 2)

theorem denseFraction_lt_one (k : ℕ) : denseFraction k < 1 := by
  unfold denseFraction
  have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
  linarith

private theorem exists_denseThreshold (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ (k : ℝ) ≤ C ∧
      ∀ c : ℝ, C ≤ c → WHP c (denseFraction k) := by
  let eps : ℝ := 1 / ((k : ℝ) + 2)
  have heps : 0 < eps := by dsimp [eps]; positivity
  have heps1 : eps < 1 := by
    dsimp [eps]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    rw [div_lt_one (by linarith : (0 : ℝ) < (k : ℝ) + 2)]
    linarith
  obtain ⟨C, hC⟩ := dense_WHP eps heps heps1
  let T : ℝ := max (k : ℝ) (max 1 C)
  refine ⟨T, ?_, ?_, ?_⟩
  · exact (le_max_left 1 C).trans (le_max_right (k : ℝ) (max 1 C))
  · exact le_max_left _ _
  · intro c hc
    have hTC : C ≤ T := (le_max_right 1 C).trans
      (le_max_right (k : ℝ) (max 1 C))
    simpa [denseFraction, eps] using hC c (hTC.trans hc)

noncomputable def denseThreshold (k : ℕ) : ℝ :=
  Classical.choose (exists_denseThreshold k)

theorem denseThreshold_one_le (k : ℕ) : 1 ≤ denseThreshold k :=
  (Classical.choose_spec (exists_denseThreshold k)).1

theorem denseThreshold_WHP (k : ℕ) (c : ℝ)
    (hc : denseThreshold k ≤ c) : WHP c (denseFraction k) :=
  (Classical.choose_spec (exists_denseThreshold k)).2.2 c hc

noncomputable def denseLevel (c : Density) : ℕ :=
  Nat.findGreatest (fun k ↦ denseThreshold k ≤ (c : ℝ)) ⌊(c : ℝ)⌋₊

noncomputable def densePart (c : Density) : ℝ :=
  if denseThreshold (denseLevel c) ≤ (c : ℝ) then
    denseFraction (denseLevel c) else 0

theorem densePart_lt_one (c : Density) : densePart c < 1 := by
  classical
  simp only [densePart]
  split_ifs
  · exact denseFraction_lt_one _
  · norm_num

theorem densePart_WHP (c : Density) : WHP (c : ℝ) (densePart c) := by
  classical
  simp only [densePart]
  split_ifs with h
  · exact denseThreshold_WHP _ _ h
  · exact WHP_zero c c.property

private theorem coe_density_tendsto_atTop :
    Tendsto ((↑) : Density → ℝ) atTop atTop := by
  change Filter.map ((↑) : Density → ℝ) atTop ≤ atTop
  rw [Filter.map_val_Ioi_atTop]

theorem denseLevel_tendsto_atTop : Tendsto denseLevel atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro K
  have hcoe := coe_density_tendsto_atTop
  have hevT : ∀ᶠ c : Density in atTop, denseThreshold K ≤ (c : ℝ) :=
    hcoe (eventually_ge_atTop (denseThreshold K))
  have hevK : ∀ᶠ c : Density in atTop, (K : ℝ) ≤ (c : ℝ) :=
    hcoe (eventually_ge_atTop (K : ℝ))
  filter_upwards [hevT, hevK] with c hcT hcK
  apply Nat.le_findGreatest
  · exact Nat.le_floor hcK
  · exact hcT

theorem densePart_tendsto_one : Tendsto densePart atTop (𝓝 1) := by
  have hlevel := denseLevel_tendsto_atTop
  have hlevelSucc : Tendsto (fun c : Density ↦ denseLevel c + 1) atTop atTop :=
    Filter.tendsto_atTop_mono (fun c ↦ Nat.le_add_right _ 1) hlevel
  have honeDiv : Tendsto
      (fun c : Density ↦ 1 / (((denseLevel c : ℕ) : ℝ) + 2))
      atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hlevelSucc
    apply h.congr'
    filter_upwards [] with c
    norm_num [Nat.cast_add]
    ring
  have hfraction : Tendsto (fun c : Density ↦ denseFraction (denseLevel c))
      atTop (𝓝 1) := by
    simpa [denseFraction] using
      (tendsto_const_nhds : Tendsto (fun _ : Density ↦ (1 : ℝ)) atTop (𝓝 1)).sub
        honeDiv
  have hcoe := coe_density_tendsto_atTop
  have heasible : ∀ᶠ c : Density in atTop,
      denseThreshold (denseLevel c) ≤ (c : ℝ) := by
    have hev0 : ∀ᶠ c : Density in atTop, denseThreshold 0 ≤ (c : ℝ) :=
      hcoe (eventually_ge_atTop (denseThreshold 0))
    filter_upwards [hev0] with c hc0
    have hzeroFloor : 0 ≤ ⌊(c : ℝ)⌋₊ := Nat.zero_le _
    have hspec : denseThreshold (denseLevel c) ≤ (c : ℝ) := by
      change denseThreshold
        (Nat.findGreatest (fun k ↦ denseThreshold k ≤ (c : ℝ)) ⌊(c : ℝ)⌋₊) ≤ (c : ℝ)
      exact Nat.findGreatest_spec
        (P := fun k ↦ denseThreshold k ≤ (c : ℝ))
        (m := 0) (n := ⌊(c : ℝ)⌋₊) hzeroFloor hc0
    exact hspec
  apply hfraction.congr'
  filter_upwards [heasible] with c hc
  simp [densePart, hc]

noncomputable def baseFraction (c : Density) : ℝ :=
  Classical.choose (exists_positive_WHP (c : ℝ) c.property)

theorem baseFraction_pos (c : Density) : 0 < baseFraction c :=
  (Classical.choose_spec (exists_positive_WHP (c : ℝ) c.property)).1

theorem baseFraction_lt_one (c : Density) : baseFraction c < 1 :=
  (Classical.choose_spec (exists_positive_WHP (c : ℝ) c.property)).2.1

theorem baseFraction_WHP (c : Density) : WHP (c : ℝ) (baseFraction c) :=
  (Classical.choose_spec (exists_positive_WHP (c : ℝ) c.property)).2.2

noncomputable def smallPart (c : Density) : ℝ :=
  min (baseFraction c) ((c : ℝ) - 1 / 2)

theorem smallPart_pos (c : Density) : 0 < smallPart c := by
  exact lt_min (baseFraction_pos c) (sub_pos.mpr c.property)

theorem smallPart_lt_one (c : Density) : smallPart c < 1 :=
  (min_le_left _ _).trans_lt (baseFraction_lt_one c)

theorem smallPart_WHP (c : Density) : WHP (c : ℝ) (smallPart c) :=
  (baseFraction_WHP c).mono_fraction (min_le_left _ _)

noncomputable def erdos900Fraction (c : Density) : ℝ :=
  max (smallPart c) (densePart c)

theorem erdos900Fraction_pos (c : Density) : 0 < erdos900Fraction c :=
  (smallPart_pos c).trans_le (le_max_left _ _)

theorem erdos900Fraction_lt_one (c : Density) : erdos900Fraction c < 1 := by
  unfold erdos900Fraction
  rw [max_lt_iff]
  exact ⟨smallPart_lt_one c, densePart_lt_one c⟩

theorem erdos900Fraction_WHP (c : Density) :
    WHP (c : ℝ) (erdos900Fraction c) := by
  unfold erdos900Fraction
  rcases le_total (smallPart c) (densePart c) with h | h
  · rw [max_eq_right h]
    exact densePart_WHP c
  · rw [max_eq_left h]
    exact smallPart_WHP c

theorem erdos900Fraction_tendsto_atTop :
    Tendsto erdos900Fraction atTop (𝓝 1) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    densePart_tendsto_one tendsto_const_nhds
    (fun c ↦ le_max_right (smallPart c) (densePart c))
    (fun c ↦ (erdos900Fraction_lt_one c).le)

private theorem coe_density_tendsto_atHalf :
    Tendsto ((↑) : Density → ℝ) densityAtHalf (𝓝 (1 / 2 : ℝ)) := by
  unfold densityAtHalf
  change Filter.map ((↑) : Density → ℝ)
      (Filter.comap ((↑) : Density → ℝ) (𝓝[>] (1 / 2 : ℝ))) ≤
    𝓝 (1 / 2 : ℝ)
  exact Filter.map_comap_le.trans nhdsWithin_le_nhds

theorem erdos900Fraction_tendsto_atHalf :
    Tendsto erdos900Fraction densityAtHalf (𝓝 0) := by
  have hnear : ∀ᶠ c : Density in densityAtHalf, (c : ℝ) < 1 := by
    unfold densityAtHalf
    refine mem_of_superset
      (Filter.preimage_mem_comap
        (Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 1))) ?_
    intro c hc
    exact hc.2
  have hdenseZero : ∀ᶠ c : Density in densityAtHalf, densePart c = 0 := by
    filter_upwards [hnear] with c hc
    simp only [densePart]
    rw [if_neg]
    exact not_le.mpr (hc.trans_le (denseThreshold_one_le _))
  have heqSmall : ∀ᶠ c : Density in densityAtHalf,
      erdos900Fraction c = smallPart c := by
    filter_upwards [hdenseZero] with c hc
    simp [erdos900Fraction, hc, (smallPart_pos c).le]
  have hcoe := coe_density_tendsto_atHalf
  have hdiff : Tendsto (fun c : Density ↦ (c : ℝ) - 1 / 2)
      densityAtHalf (𝓝 0) := by
    simpa using hcoe.sub
      (tendsto_const_nhds : Tendsto (fun _ : Density ↦ (1 / 2 : ℝ))
        densityAtHalf (𝓝 (1 / 2 : ℝ)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : Density ↦ (0 : ℝ))
      densityAtHalf (𝓝 0)) hdiff
  · exact Eventually.of_forall fun c ↦ (erdos900Fraction_pos c).le
  · filter_upwards [heqSmall] with c hc
    rw [hc]
    exact min_le_right _ _

/-- Erdős Problem 900, in the exact uniform `floor(c*n)`-edge model.

The value `f c` is strictly between zero and one, approaches zero as the
density approaches the critical value `1/2` from above, approaches one as the
density tends to infinity, and is a valid asymptotic lower bound for the
number of edges in a simple path, divided by `n`. -/
theorem erdos_900 :
    ∃ f : Density → ℝ,
      (∀ c, 0 < f c ∧ f c < 1) ∧
      Tendsto f densityAtHalf (𝓝 0) ∧
      Tendsto f atTop (𝓝 1) ∧
      ∀ c : Density, WHP (c : ℝ) (f c) := by
  exact ⟨erdos900Fraction,
    fun c ↦ ⟨erdos900Fraction_pos c, erdos900Fraction_lt_one c⟩,
    erdos900Fraction_tendsto_atHalf,
    erdos900Fraction_tendsto_atTop,
    erdos900Fraction_WHP⟩

end
end

#print axioms erdos_900
-- 'Erdos900.erdos_900' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos900
