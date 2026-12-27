import Mathlib

namespace Erdos1027

/-
# Erdős Problem 1027

Let $c>0$, and let $n$ be sufficiently large depending on $c$. Suppose that $\mathcal{F}$ is a
family of at most $c2^n$ many finite sets of size $n$. Let $X=\cup_{A\in \mathcal{F}}A$.

Must there exist $\gg_c 2^{\lvert X\rvert}$ many sets $B\subset X$ which intersect every set in
$\mathcal{F}$, yet contain none of them?

The answer is **yes**, by Koishi Chan: `erdos_1027` gives, for every $c > 0$, a $\delta > 0$ such
that once $n$ is large at least $\delta 2^{\lvert X\rvert}$ sets $B \subseteq X$ meet every set in
$\mathcal{F}$ and contain none of them.

Formalised in `plby/lean-proofs` (`src/latest/ErdosProblems/Erdos1027.lean`), with Codex and GPT-5.6
Sol as formal authors; the 17 modules forming its import closure are flattened here in dependency
order, with the upstream trust-base print lines and trailing `alias` removed. No mathematical
content is changed.

Declarations that `erdos_1027` does not depend on have been removed.
-/
universe u

/-! ### Upstream module `ErdosProblems/Erdos1027/Basic.lean` -/

/-!
The finite decision-tree/counting argument in the solution of Erdős problem 1027.

The non-uniform property-B theorem is deliberately exposed as the hypothesis
`beckFixedBudget`.  Everything after that input is finite combinatorics.
-/

namespace Tree

attribute [local instance] Classical.propDecidable

abbrev Hypergraph (α : Type*) := Finset (Finset α)

/-- A set which meets, but does not contain, every edge. -/
def GoodSet {α : Type*} [DecidableEq α] (F : Hypergraph α) (B : Finset α) : Prop :=
  ∀ A ∈ F, (A ∩ B).Nonempty ∧ ¬ A ⊆ B

/-- Equivalently, a Boolean colouring with no monochromatic edge. -/
def ProperColoring {α : Type*} [DecidableEq α]
    (F : Hypergraph α) (red : Finset α) : Prop :=
  ∀ A ∈ F, (A ∩ red).Nonempty ∧ (A \ red).Nonempty

lemma goodSet_iff_properColoring {α : Type*} [DecidableEq α]
    (F : Hypergraph α) (B : Finset α) :
    GoodSet F B ↔ ProperColoring F B := by
  simp only [GoodSet, ProperColoring]
  constructor
  · intro h A hA
    obtain ⟨hmeet, hnot⟩ := h A hA
    refine ⟨hmeet, ?_⟩
    simpa [Finset.nonempty_iff_ne_empty, Finset.sdiff_eq_empty_iff_subset] using hnot
  · intro h A hA
    obtain ⟨hmeet, hmiss⟩ := h A hA
    refine ⟨hmeet, ?_⟩
    simpa [Finset.nonempty_iff_ne_empty, Finset.sdiff_eq_empty_iff_subset] using hmiss

/-- A partial red/blue colouring.  Validity relative to an ambient set is separate. -/
structure Partial (α : Type*) [DecidableEq α] where
  red : Finset α
  blue : Finset α

namespace Partial

variable {α : Type*} [DecidableEq α]

def Valid (X : Finset α) (p : Partial α) : Prop :=
  Disjoint p.red p.blue ∧ p.red ∪ p.blue ⊆ X

def colored (p : Partial α) : Finset α := p.red ∪ p.blue

def uncolored (X : Finset α) (p : Partial α) : Finset α := X \ p.colored

def child (p : Partial α) (v : α) (b : Bool) : Partial α :=
  if b then ⟨insert v p.red, p.blue⟩ else ⟨p.red, insert v p.blue⟩

@[simp] lemma child_red_true (p : Partial α) (v : α) : (p.child v true).red = insert v p.red := rfl
@[simp] lemma child_blue_true (p : Partial α) (v : α) : (p.child v true).blue = p.blue := rfl
@[simp] lemma child_red_false (p : Partial α) (v : α) : (p.child v false).red = p.red := rfl
@[simp] lemma child_blue_false (p : Partial α) (v : α) :
    (p.child v false).blue = insert v p.blue := rfl

lemma valid_child {X : Finset α} {p : Partial α} {v : α} (hp : p.Valid X)
    (hv : v ∈ p.uncolored X) (b : Bool) : (p.child v b).Valid X := by
  rcases hp with ⟨hdis, hsub⟩
  have hvX : v ∈ X := (Finset.mem_sdiff.mp hv).1
  have hvred : v ∉ p.red := by
    intro h
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ h)
  have hvblue : v ∉ p.blue := by
    intro h
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _ h)
  cases b
  · constructor
    · change Disjoint p.red (insert v p.blue)
      rw [Finset.disjoint_insert_right]
      exact ⟨hvred, hdis⟩
    · change p.red ∪ insert v p.blue ⊆ X
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hsub (Finset.mem_union_left _ hx)
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hvX
        · exact hsub (Finset.mem_union_right _ hx)
  · constructor
    · change Disjoint (insert v p.red) p.blue
      rw [Finset.disjoint_insert_left]
      exact ⟨hvblue, hdis⟩
    · change insert v p.red ∪ p.blue ⊆ X
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hvX
        · exact hsub (Finset.mem_union_left _ hx)
      · exact hsub (Finset.mem_union_right _ hx)

lemma uncolored_child {X : Finset α} {p : Partial α} {v : α}
    (_hv : v ∈ p.uncolored X) (b : Bool) :
    (p.child v b).uncolored X = p.uncolored X \ {v} := by
  ext x
  cases b <;> simp [uncolored, colored, child, and_left_comm, and_comm]

lemma card_uncolored_child {X : Finset α} {p : Partial α} {v : α}
    (hv : v ∈ p.uncolored X) (b : Bool) :
    ((p.child v b).uncolored X).card + 1 = (p.uncolored X).card := by
  rw [uncolored_child hv]
  have hsub : {v} ⊆ p.uncolored X := by simpa using hv
  simpa using Finset.card_sdiff_add_card_eq_card hsub

end Partial

variable {α : Type*} [DecidableEq α]

/-- An edge is live when it has not yet received both colours. -/
def Live (p : Partial α) (A : Finset α) : Prop :=
  Disjoint A p.red ∨ Disjoint A p.blue

/-- Contribution of completions which make an edge entirely the chosen colour. -/
def monoScore (forbidden chosen A : Finset α) : ℕ :=
  if Disjoint A forbidden then 2 ^ (A ∩ chosen).card else 0

/-- Twice the scaled weight from the writeup.  This normalization is integral.
Initially every edge has score `2`; a nonempty live coloured edge with `k`
coloured vertices has score `2^k`; a dead edge has score zero. -/
def edgeScore (p : Partial α) (A : Finset α) : ℕ :=
  monoScore p.blue p.red A + monoScore p.red p.blue A

def totalScore (F : Hypergraph α) (p : Partial α) : ℕ :=
  ∑ A ∈ F, edgeScore p A

def vertexLoad (F : Hypergraph α) (p : Partial α) (v : α) : ℕ :=
  (F.filter fun A => v ∈ A).sup (edgeScore p)

@[simp] lemma edgeScore_empty (A : Finset α) :
    edgeScore (Partial.mk ∅ ∅) A = 2 := by
  simp [edgeScore, monoScore]

@[simp] lemma totalScore_empty (F : Hypergraph α) :
    totalScore F (Partial.mk ∅ ∅) = 2 * F.card := by
  simp [totalScore, Nat.mul_comm]

lemma monoScore_branch (forbidden chosen A : Finset α) {v : α}
    (_hvf : v ∉ forbidden) (hvc : v ∉ chosen) :
    monoScore forbidden (insert v chosen) A + monoScore (insert v forbidden) chosen A =
      2 * monoScore forbidden chosen A := by
  by_cases hvA : v ∈ A
  · by_cases hd : Disjoint A forbidden
    · have hinter : A ∩ insert v chosen = insert v (A ∩ chosen) := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert]
        aesop
      have hnot : v ∉ A ∩ chosen := by simp [hvc]
      have hd' : ¬ Disjoint A (insert v forbidden) := by
        intro h
        exact (Finset.disjoint_left.mp h) hvA (Finset.mem_insert_self v forbidden)
      simp only [monoScore]
      rw [if_pos hd, if_neg hd', if_pos hd, Nat.add_zero]
      rw [hinter, Finset.card_insert_of_notMem hnot, pow_succ]
      omega
    · have hd' : ¬ Disjoint A (insert v forbidden) := by
        exact fun h => hd (h.mono_right (Finset.subset_insert v forbidden))
      simp [monoScore, hd, hd']
  · have hinter : A ∩ insert v chosen = A ∩ chosen := by ext x; simp; aesop
    have hdis : Disjoint A (insert v forbidden) ↔ Disjoint A forbidden := by simp [hvA]
    simp only [monoScore, hinter, hdis]
    split <;> omega

/-- Exact one-step averaging, in integral form. -/
lemma edgeScore_branch {p : Partial α} {A : Finset α} {v : α}
    (hv : v ∉ p.colored) :
    edgeScore (p.child v false) A + edgeScore (p.child v true) A =
      2 * edgeScore p A := by
  have hvr : v ∉ p.red := fun h => hv (Finset.mem_union_left _ h)
  have hvb : v ∉ p.blue := fun h => hv (Finset.mem_union_right _ h)
  have hblue := monoScore_branch p.blue p.red A hvb hvr
  have hred := monoScore_branch p.red p.blue A hvr hvb
  rw [edgeScore, edgeScore, edgeScore]
  simp only [Partial.child_red_false, Partial.child_blue_false,
    Partial.child_red_true, Partial.child_blue_true]
  omega

lemma totalScore_branch {F : Hypergraph α} {p : Partial α} {v : α}
    (hv : v ∉ p.colored) :
    totalScore F (p.child v false) + totalScore F (p.child v true) =
      2 * totalScore F p := by
  simp only [totalScore, ← Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => edgeScore_branch hv

/-- A deterministic minimizer of a natural-valued load over a finite set. -/
noncomputable def selectMin (U : Finset α) (load : α → ℕ) : Option α :=
  if hU : U.Nonempty then some (Classical.choose (Finset.exists_min_image U load hU)) else none

omit [DecidableEq α] in
lemma selectMin_eq_none_iff (U : Finset α) (load : α → ℕ) :
    selectMin U load = none ↔ U = ∅ := by
  simp [selectMin, Finset.not_nonempty_iff_eq_empty]

omit [DecidableEq α] in
lemma selectMin_mem {U : Finset α} {load : α → ℕ} {v : α}
    (hv : selectMin U load = some v) : v ∈ U := by
  simp only [selectMin] at hv
  split at hv
  · have heq : Classical.choose (Finset.exists_min_image U load ‹U.Nonempty›) = v :=
      Option.some.inj hv
    simpa only [heq] using
      (Classical.choose_spec (Finset.exists_min_image U load ‹U.Nonempty›)).1
  · simp at hv

omit [DecidableEq α] in
lemma selectMin_minimal {U : Finset α} {load : α → ℕ} {v : α}
    (hv : selectMin U load = some v) : ∀ x ∈ U, load v ≤ load x := by
  simp only [selectMin] at hv
  split at hv
  · have heq : Classical.choose (Finset.exists_min_image U load ‹U.Nonempty›) = v :=
      Option.some.inj hv
    intro x hx
    simpa only [heq] using
      (Classical.choose_spec (Finset.exists_min_image U load ‹U.Nonempty›)).2 x hx
  · simp at hv

def Failed (threshold : ℕ) (F : Hypergraph α) (p : Partial α) : Prop :=
  threshold < totalScore F p

def Repairable (r : ℕ) (X : Finset α) (F : Hypergraph α) (p : Partial α) : Prop :=
  ∃ A ∈ F, Live p A ∧ (A ∩ p.uncolored X).card ≤ r

inductive DTree (α : Type*) [DecidableEq α] where
  | leaf (p : Partial α)
  | node (p : Partial α) (v : α) (zero one : DTree α)

namespace DTree

def leaves : DTree α → List (Partial α)
  | leaf p => [p]
  | node _ _ t₀ t₁ => t₀.leaves ++ t₁.leaves

def leafSum (g : Partial α → ℕ) : DTree α → ℕ
  | leaf p => g p
  | node _ _ t₀ t₁ => t₀.leafSum g + t₁.leafSum g

lemma mem_leaves_leaf (p q : Partial α) : q ∈ (leaf p : DTree α).leaves ↔ q = p := by simp [leaves]

lemma mem_leaves_node (p : Partial α) (v : α) (t₀ t₁ : DTree α) (q : Partial α) :
    q ∈ (node p v t₀ t₁).leaves ↔ q ∈ t₀.leaves ∨ q ∈ t₁.leaves := by simp [leaves]

end DTree

/-- The adaptive tree, with the tests in the order failure, repairability,
completion.  The fuel is only a structurally recursive presentation; at the
root it is the number of uncoloured vertices. -/
noncomputable def build (threshold r : ℕ) (X : Finset α) (F : Hypergraph α) :
    ℕ → Partial α → DTree α
  | 0, p => .leaf p
  | fuel + 1, p =>
      if Failed threshold F p then .leaf p
      else if Repairable r X F p then .leaf p
      else
        match selectMin (p.uncolored X) (vertexLoad F p) with
        | none => .leaf p
        | some v => .node p v
            (build threshold r X F fuel (p.child v false))
            (build threshold r X F fuel (p.child v true))

def weightedScore (X : Finset α) (F : Hypergraph α) (t : DTree α) : ℕ :=
  t.leafSum fun p => 2 ^ (p.uncolored X).card * totalScore F p

def leafMass (X : Finset α) (P : Partial α → Prop) [DecidablePred P]
    (t : DTree α) : ℕ :=
  t.leafSum fun p => if P p then 2 ^ (p.uncolored X).card else 0

def allMass (X : Finset α) (t : DTree α) : ℕ :=
  t.leafSum fun p => 2 ^ (p.uncolored X).card

def Refines (p q : Partial α) : Prop := p.red ⊆ q.red ∧ p.blue ⊆ q.blue

def Extends (p : Partial α) (B : Finset α) : Prop := p.red ⊆ B ∧ Disjoint p.blue B

@[refl] lemma Refines.refl (p : Partial α) : Refines p p := ⟨fun _ => id, fun _ => id⟩

lemma Refines.trans {p q s : Partial α} (hpq : Refines p q) (hqs : Refines q s) :
    Refines p s := ⟨hpq.1.trans hqs.1, hpq.2.trans hqs.2⟩

lemma refines_child (p : Partial α) (v : α) (b : Bool) : Refines p (p.child v b) := by
  cases b <;> simp [Refines, Partial.child]

lemma leaf_refines_root (threshold r : ℕ) (X : Finset α) (F : Hypergraph α)
    (fuel : ℕ) (p q : Partial α)
    (hq : q ∈ (build threshold r X F fuel p).leaves) : Refines p q := by
  induction fuel generalizing p with
  | zero =>
      have hqp : q = p := by simpa [build, DTree.leaves] using hq
      rw [hqp]
  | succ fuel ih =>
      rw [build] at hq
      split at hq
      · have hqp : q = p := by simpa [DTree.leaves] using hq
        rw [hqp]
      · split at hq
        · have hqp : q = p := by simpa [DTree.leaves] using hq
          rw [hqp]
        · generalize hs : selectMin (p.uncolored X) (vertexLoad F p) = o at hq
          cases o with
          | none =>
              have hqp : q = p := by simpa [DTree.leaves] using hq
              rw [hqp]
          | some v =>
              simp only [DTree.mem_leaves_node] at hq
              rcases hq with hq | hq
              · exact (refines_child p v false).trans (ih _ hq)
              · exact (refines_child p v true).trans (ih _ hq)

lemma leaf_valid (threshold r : ℕ) (X : Finset α) (F : Hypergraph α)
    (fuel : ℕ) (p q : Partial α) (hp : p.Valid X)
    (hq : q ∈ (build threshold r X F fuel p).leaves) : q.Valid X := by
  induction fuel generalizing p with
  | zero =>
      have hqp : q = p := by simpa [build, DTree.leaves] using hq
      simpa [hqp] using hp
  | succ fuel ih =>
      rw [build] at hq
      split at hq
      · have hqp : q = p := by simpa [DTree.leaves] using hq
        simpa [hqp] using hp
      · split at hq
        · have hqp : q = p := by simpa [DTree.leaves] using hq
          simpa [hqp] using hp
        · generalize hs : selectMin (p.uncolored X) (vertexLoad F p) = o at hq
          cases o with
          | none =>
              have hqp : q = p := by simpa [DTree.leaves] using hq
              simpa [hqp] using hp
          | some v =>
              have hvU : v ∈ p.uncolored X := selectMin_mem hs
              simp only [DTree.mem_leaves_node] at hq
              rcases hq with hq | hq
              · exact ih _ (p.valid_child hp hvU false) hq
              · exact ih _ (p.valid_child hp hvU true) hq

lemma extends_of_refines {p q : Partial α} {B : Finset α}
    (hpq : Refines p q) (hq : Extends q B) : Extends p B := by
  refine ⟨hpq.1.trans hq.1, ?_⟩
  exact hq.2.mono_left hpq.2

/-- Two distinct leaves describe incompatible cylinder sets of total colourings. -/
lemma compatible_leaves_eq (threshold r : ℕ) (X : Finset α) (F : Hypergraph α)
    (fuel : ℕ) (p q₀ q₁ : Partial α) (B : Finset α)
    (hq₀ : q₀ ∈ (build threshold r X F fuel p).leaves)
    (hq₁ : q₁ ∈ (build threshold r X F fuel p).leaves)
    (hB₀ : Extends q₀ B) (hB₁ : Extends q₁ B) : q₀ = q₁ := by
  induction fuel generalizing p with
  | zero =>
      simp only [build, DTree.mem_leaves_leaf] at hq₀ hq₁
      exact hq₀.trans hq₁.symm
  | succ fuel ih =>
      rw [build] at hq₀ hq₁
      split at hq₀
      · rw [if_pos ‹Failed threshold F p›] at hq₁
        simp only [DTree.mem_leaves_leaf] at hq₀ hq₁
        exact hq₀.trans hq₁.symm
      · rw [if_neg ‹¬ Failed threshold F p›] at hq₁
        split at hq₀
        · rw [if_pos ‹Repairable r X F p›] at hq₁
          simp only [DTree.mem_leaves_leaf] at hq₀ hq₁
          exact hq₀.trans hq₁.symm
        · rw [if_neg ‹¬ Repairable r X F p›] at hq₁
          generalize hs : selectMin (p.uncolored X) (vertexLoad F p) = o at hq₀ hq₁
          cases o with
          | none =>
              simp only [DTree.mem_leaves_leaf] at hq₀ hq₁
              exact hq₀.trans hq₁.symm
          | some v =>
              simp only [DTree.mem_leaves_node] at hq₀ hq₁
              rcases hq₀ with hq₀ | hq₀ <;> rcases hq₁ with hq₁ | hq₁
              · exact ih _ hq₀ hq₁
              · have href₀ := leaf_refines_root threshold r X F fuel
                    (p.child v false) q₀ hq₀
                have href₁ := leaf_refines_root threshold r X F fuel
                    (p.child v true) q₁ hq₁
                have hb0 := (extends_of_refines href₀ hB₀).2
                have hb1 := (extends_of_refines href₁ hB₁).1
                have hvnot : v ∉ B := by
                  exact fun hv => Finset.disjoint_left.mp hb0
                    (by simp [Partial.child]) hv
                exact False.elim (hvnot (hb1 (by simp [Partial.child])))
              · have href₀ := leaf_refines_root threshold r X F fuel
                    (p.child v true) q₀ hq₀
                have href₁ := leaf_refines_root threshold r X F fuel
                    (p.child v false) q₁ hq₁
                have hb0 := (extends_of_refines href₀ hB₀).1
                have hb1 := (extends_of_refines href₁ hB₁).2
                have hvnot : v ∉ B := by
                  exact fun hv => Finset.disjoint_left.mp hb1
                    (by simp [Partial.child]) hv
                exact False.elim (hvnot (hb0 (by simp [Partial.child])))
              · exact ih _ hq₀ hq₁

lemma terminal_leaf (threshold r : ℕ) (X : Finset α) (F : Hypergraph α)
    (p q : Partial α) (hp : p.Valid X)
    (hq : q ∈ (build threshold r X F (p.uncolored X).card p).leaves) :
    Failed threshold F q ∨ Repairable r X F q ∨ q.uncolored X = ∅ := by
  generalize hu : (p.uncolored X).card = fuel at hq
  induction fuel generalizing p with
  | zero =>
      have hU : p.uncolored X = ∅ := Finset.card_eq_zero.mp hu
      have hqp : q = p := by simpa [build, DTree.leaves] using hq
      rw [hqp]
      exact Or.inr (Or.inr hU)
  | succ fuel ih =>
      rw [build] at hq
      split at hq
      · have hqp : q = p := by simpa [DTree.leaves] using hq
        rw [hqp]
        exact Or.inl ‹Failed threshold F p›
      · split at hq
        · have hqp : q = p := by simpa [DTree.leaves] using hq
          rw [hqp]
          exact Or.inr (Or.inl ‹Repairable r X F p›)
        · generalize hs : selectMin (p.uncolored X) (vertexLoad F p) = o at hq
          cases o with
          | none =>
              have hqp : q = p := by simpa [DTree.leaves] using hq
              rw [hqp]
              exact Or.inr (Or.inr
                ((selectMin_eq_none_iff (p.uncolored X) (vertexLoad F p)).mp hs))
          | some v =>
              have hvU : v ∈ p.uncolored X := selectMin_mem hs
              have hc0 := p.card_uncolored_child hvU false
              have hc1 := p.card_uncolored_child hvU true
              simp only [DTree.mem_leaves_node] at hq
              rcases hq with hq | hq
              · apply ih (p := p.child v false) (p.valid_child hp hvU false) ?_ hq
                omega
              · apply ih (p := p.child v true) (p.valid_child hp hvU true) ?_ hq
                omega

/-- Every non-root leaf remembers an actual minimum-load branch at its parent. -/
lemma leaf_eq_root_or_has_parent (threshold r : ℕ) (X : Finset α) (F : Hypergraph α)
    (fuel : ℕ) (p q : Partial α)
    (hq : q ∈ (build threshold r X F fuel p).leaves) :
    q = p ∨ ∃ parent v b,
      selectMin (parent.uncolored X) (vertexLoad F parent) = some v ∧
      ¬ Failed threshold F parent ∧ ¬ Repairable r X F parent ∧
      q = parent.child v b := by
  induction fuel generalizing p with
  | zero => left; simpa [build, DTree.leaves] using hq
  | succ fuel ih =>
      rw [build] at hq
      split at hq
      · left; simpa [DTree.leaves] using hq
      · split at hq
        · left; simpa [DTree.leaves] using hq
        · generalize hs : selectMin (p.uncolored X) (vertexLoad F p) = o at hq
          cases o with
          | none => left; simpa [DTree.leaves] using hq
          | some v =>
              simp only [DTree.mem_leaves_node] at hq
              rcases hq with hq | hq
              · rcases ih (p := p.child v false) hq with heq | hparent
                · right; exact ⟨p, v, false, hs, ‹¬ Failed threshold F p›,
                    ‹¬ Repairable r X F p›, heq⟩
                · exact Or.inr hparent
              · rcases ih (p := p.child v true) hq with heq | hparent
                · right; exact ⟨p, v, true, hs, ‹¬ Failed threshold F p›,
                    ‹¬ Repairable r X F p›, heq⟩
                · exact Or.inr hparent

lemma weightedScore_build (threshold r : ℕ) (X : Finset α) (F : Hypergraph α)
    (fuel : ℕ) (p : Partial α) (hp : p.Valid X) :
    weightedScore X F (build threshold r X F fuel p) =
      2 ^ (p.uncolored X).card * totalScore F p := by
  induction fuel generalizing p with
  | zero => simp [build, weightedScore, DTree.leafSum]
  | succ fuel ih =>
      rw [build]
      split
      · simp [weightedScore, DTree.leafSum]
      · split
        · simp [weightedScore, DTree.leafSum]
        · generalize hs : selectMin (p.uncolored X) (vertexLoad F p) = o
          cases o with
          | none => simp [weightedScore, DTree.leafSum]
          | some v =>
              have hvU : v ∈ p.uncolored X := selectMin_mem hs
              have hvcol : v ∉ p.colored := (Finset.mem_sdiff.mp hvU).2
              have hvalid0 := p.valid_child hp hvU false
              have hvalid1 := p.valid_child hp hvU true
              change weightedScore X F
                    (build threshold r X F fuel (p.child v false)) +
                  weightedScore X F
                    (build threshold r X F fuel (p.child v true)) = _
              rw [ih _ hvalid0, ih _ hvalid1]
              have hu0 := p.card_uncolored_child hvU false
              have hu1 := p.card_uncolored_child hvU true
              have hscores := totalScore_branch (F := F) (p := p) hvcol
              rw [show ((p.child v false).uncolored X).card =
                (p.uncolored X).card - 1 by omega]
              rw [show ((p.child v true).uncolored X).card =
                (p.uncolored X).card - 1 by omega]
              have hu : 0 < (p.uncolored X).card := Finset.card_pos.mpr ⟨v, hvU⟩
              have hpow : 2 ^ (p.uncolored X).card =
                  2 * 2 ^ ((p.uncolored X).card - 1) := by
                calc
                  2 ^ (p.uncolored X).card =
                      2 ^ (((p.uncolored X).card - 1) + 1) := by
                        congr 1; omega
                  _ = 2 ^ ((p.uncolored X).card - 1) * 2 := by rw [pow_succ]
                  _ = 2 * 2 ^ ((p.uncolored X).card - 1) := by ring
              calc
                2 ^ ((p.uncolored X).card - 1) * totalScore F (p.child v false) +
                    2 ^ ((p.uncolored X).card - 1) * totalScore F (p.child v true) =
                    2 ^ ((p.uncolored X).card - 1) *
                      (totalScore F (p.child v false) +
                        totalScore F (p.child v true)) := by ring
                _ = 2 ^ ((p.uncolored X).card - 1) * (2 * totalScore F p) := by
                  rw [hscores]
                _ = 2 ^ (p.uncolored X).card * totalScore F p := by
                  rw [hpow]
                  ring

lemma allMass_build (threshold r : ℕ) (X : Finset α) (F : Hypergraph α)
    (fuel : ℕ) (p : Partial α) (hp : p.Valid X) :
    allMass X (build threshold r X F fuel p) = 2 ^ (p.uncolored X).card := by
  induction fuel generalizing p with
  | zero => simp [build, allMass, DTree.leafSum]
  | succ fuel ih =>
      rw [build]
      split
      · simp [allMass, DTree.leafSum]
      · split
        · simp [allMass, DTree.leafSum]
        · generalize hs : selectMin (p.uncolored X) (vertexLoad F p) = o
          cases o with
          | none => simp [allMass, DTree.leafSum]
          | some v =>
              have hvU : v ∈ p.uncolored X := selectMin_mem hs
              have hvalid0 := p.valid_child hp hvU false
              have hvalid1 := p.valid_child hp hvU true
              change allMass X (build threshold r X F fuel (p.child v false)) +
                  allMass X (build threshold r X F fuel (p.child v true)) = _
              rw [ih _ hvalid0, ih _ hvalid1]
              have hu0 := p.card_uncolored_child hvU false
              have hu1 := p.card_uncolored_child hvU true
              have hu : 0 < (p.uncolored X).card := Finset.card_pos.mpr ⟨v, hvU⟩
              rw [show ((p.child v false).uncolored X).card =
                (p.uncolored X).card - 1 by omega]
              rw [show ((p.child v true).uncolored X).card =
                (p.uncolored X).card - 1 by omega]
              have hpow : 2 ^ (p.uncolored X).card =
                  2 * 2 ^ ((p.uncolored X).card - 1) := by
                calc
                  2 ^ (p.uncolored X).card =
                      2 ^ (((p.uncolored X).card - 1) + 1) := by
                        congr 1; omega
                  _ = 2 ^ ((p.uncolored X).card - 1) * 2 := by rw [pow_succ]
                  _ = 2 * 2 ^ ((p.uncolored X).card - 1) := by ring
              rw [hpow]
              ring

lemma leafMass_add_compl (X : Finset α) (P : Partial α → Prop) [DecidablePred P]
    (t : DTree α) : leafMass X P t + leafMass X (fun p => ¬ P p) t = allMass X t := by
  induction t with
  | leaf p =>
      by_cases hP : P p <;> simp [leafMass, allMass, DTree.leafSum, hP]
  | node p v t₀ t₁ ih₀ ih₁ =>
      change (leafMass X P t₀ + leafMass X P t₁) +
          (leafMass X (fun p => ¬ P p) t₀ + leafMass X (fun p => ¬ P p) t₁) =
        allMass X t₀ + allMass X t₁
      omega

lemma threshold_mul_leafMass_failed_le (threshold : ℕ) (X : Finset α)
    (F : Hypergraph α) (t : DTree α) :
    threshold * leafMass X (Failed threshold F) t ≤ weightedScore X F t := by
  induction t with
  | leaf p =>
      change threshold * (if Failed threshold F p then
          2 ^ (p.uncolored X).card else 0) ≤
        2 ^ (p.uncolored X).card * totalScore F p
      by_cases hfail : Failed threshold F p
      · rw [if_pos hfail]
        simpa [Nat.mul_comm] using
          Nat.mul_le_mul_left (2 ^ (p.uncolored X).card)
            (Nat.le_of_lt (show threshold < totalScore F p from hfail))
      · rw [if_neg hfail]
        simp
  | node p v t₀ t₁ ih₀ ih₁ =>
      change threshold * (leafMass X (Failed threshold F) t₀ +
          leafMass X (Failed threshold F) t₁) ≤
        weightedScore X F t₀ + weightedScore X F t₁
      rw [Nat.mul_add]
      exact Nat.add_le_add ih₀ ih₁

/-- The failed leaves account for at most half of all full extensions. -/
lemma failed_mass_at_most_half (C n r : ℕ) (hC : 0 < C) (X : Finset α)
    (F : Hypergraph α) (hcard : F.card ≤ C * 2 ^ n) :
    2 * leafMass X (Failed (4 * C * 2 ^ n) F)
        (build (4 * C * 2 ^ n) r X F X.card (Partial.mk ∅ ∅)) ≤ 2 ^ X.card := by
  let t := build (4 * C * 2 ^ n) r X F X.card (Partial.mk ∅ ∅)
  have hvalid : (Partial.mk (α := α) ∅ ∅).Valid X := by simp [Partial.Valid]
  have hw := threshold_mul_leafMass_failed_le (4 * C * 2 ^ n) X F t
  rw [weightedScore_build _ _ _ _ _ _ hvalid, totalScore_empty] at hw
  simp only [Partial.uncolored, Partial.colored, Finset.empty_union,
    Finset.sdiff_empty] at hw
  have hroot : 2 * F.card ≤ 2 * (C * 2 ^ n) := Nat.mul_le_mul_left 2 hcard
  have hmul : (2 * (C * 2 ^ n)) *
      (2 * leafMass X (Failed (4 * C * 2 ^ n) F) t) ≤
      (2 * (C * 2 ^ n)) * 2 ^ X.card := by
    calc
      _ = (4 * C * 2 ^ n) * leafMass X (Failed (4 * C * 2 ^ n) F) t := by ring
      _ ≤ 2 ^ X.card * (2 * F.card) := hw
      _ ≤ 2 ^ X.card * (2 * (C * 2 ^ n)) := Nat.mul_le_mul_left _ hroot
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

lemma leaves_build_nodup (threshold r : ℕ) (X : Finset α) (F : Hypergraph α)
    (fuel : ℕ) (p : Partial α) (hp : p.Valid X) :
    (build threshold r X F fuel p).leaves.Nodup := by
  induction fuel generalizing p with
  | zero => simp [build, DTree.leaves]
  | succ fuel ih =>
      rw [build]
      split
      · simp [DTree.leaves]
      · split
        · simp [DTree.leaves]
        · generalize hs : selectMin (p.uncolored X) (vertexLoad F p) = o
          cases o with
          | none => simp [DTree.leaves]
          | some v =>
              have hvU : v ∈ p.uncolored X := selectMin_mem hs
              rw [DTree.leaves, List.nodup_append]
              refine ⟨ih _ (p.valid_child hp hvU false),
                ih _ (p.valid_child hp hvU true), ?_⟩
              intro q hq0 q' hq1 heq
              subst q'
              have href0 := leaf_refines_root threshold r X F fuel
                (p.child v false) q hq0
              have href1 := leaf_refines_root threshold r X F fuel
                (p.child v true) q hq1
              have hqvalid := leaf_valid threshold r X F fuel (p.child v false) q
                (p.valid_child hp hvU false) hq0
              have hvred : v ∈ q.red := href1.1 (by simp [Partial.child])
              have hvblue : v ∈ q.blue := href0.2 (by simp [Partial.child])
              exact Finset.disjoint_left.mp hqvalid.1 hvred hvblue

def leafCount (P : Partial α → Prop) [DecidablePred P] (t : DTree α) : ℕ :=
  (t.leaves.filter P).length

lemma leafMass_le_pow_mul_leafCount (X : Finset α) (P : Partial α → Prop)
    [DecidablePred P] (K : ℕ) (t : DTree α)
    (hbound : ∀ p ∈ t.leaves, P p → (p.uncolored X).card ≤ K) :
    leafMass X P t ≤ 2 ^ K * leafCount P t := by
  induction t with
  | leaf p =>
      by_cases hP : P p
      · simpa [leafMass, leafCount, DTree.leafSum, DTree.leaves, hP] using
          Nat.pow_le_pow_right (by omega : 0 < 2) (hbound p (by simp [DTree.leaves]) hP)
      · simp [leafMass, leafCount, DTree.leafSum, DTree.leaves, hP]
  | node p v t₀ t₁ ih₀ ih₁ =>
      have h₀ := ih₀ fun q hq hP =>
        hbound q (List.mem_append_left t₁.leaves hq) hP
      have h₁ := ih₁ fun q hq hP =>
        hbound q (List.mem_append_right t₀.leaves hq) hP
      simpa [leafMass, leafCount, DTree.leafSum, DTree.leaves, Nat.mul_add] using
        Nat.add_le_add h₀ h₁

noncomputable def residual (X : Finset α) (F : Hypergraph α) (p : Partial α) : Hypergraph α :=
  (F.filter (Live p)).image fun A => A ∩ p.uncolored X

def scaledWeight (n : ℕ) (H : Hypergraph α) : ℕ :=
  ∑ E ∈ H, 2 ^ (n - E.card)

lemma card_colored_add_uncolored {X A : Finset α} {p : Partial α}
    (hA : A ⊆ X) :
    (A ∩ p.colored).card + (A ∩ p.uncolored X).card = A.card := by
  have heq : A ∩ p.uncolored X = A \ (A ∩ p.colored) := by
    ext x
    simp [Partial.uncolored]
    aesop
  rw [heq, add_comm]
  exact Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left)

lemma edgeScore_lower_of_live {X A : Finset α} {p : Partial α}
    (_hA : A ⊆ X) (hlive : Live p A) :
    2 ^ (A ∩ p.colored).card ≤ edgeScore p A := by
  rcases hlive with hred | hblue
  · have heq : A ∩ p.colored = A ∩ p.blue := by
      ext x
      simp only [Finset.mem_inter, and_congr_right_iff]
      intro hxA
      simp only [Partial.colored, Finset.mem_union]
      constructor
      · rintro (hxred | hxblue)
        · exact (Finset.disjoint_left.mp hred hxA hxred).elim
        · exact hxblue
      · exact Or.inr
    rw [heq]
    simp [edgeScore, monoScore, hred]
  · have heq : A ∩ p.colored = A ∩ p.red := by
      ext x
      simp only [Finset.mem_inter, and_congr_right_iff]
      intro hxA
      simp only [Partial.colored, Finset.mem_union]
      constructor
      · rintro (hxred | hxblue)
        · exact hxred
        · exact (Finset.disjoint_left.mp hblue hxA hxblue).elim
      · exact Or.inl
    rw [heq]
    simp [edgeScore, monoScore, hblue]

lemma residual_term_le_edgeScore {n : ℕ} {X A : Finset α} {p : Partial α}
    (hA : A ⊆ X) (hcard : A.card = n) (hlive : Live p A) :
    2 ^ (n - (A ∩ p.uncolored X).card) ≤ edgeScore p A := by
  have hpartition := card_colored_add_uncolored (p := p) hA
  have hexp : n - (A ∩ p.uncolored X).card = (A ∩ p.colored).card := by omega
  rw [hexp]
  exact edgeScore_lower_of_live hA hlive

lemma monoScore_le_colored (p : Partial α) (A : Finset α) :
    monoScore p.blue p.red A ≤ 2 ^ (A ∩ p.colored).card := by
  simp only [monoScore]
  split
  · exact Nat.pow_le_pow_right (by omega : 0 < 2) (Finset.card_le_card <| by
      intro x hx
      rw [Finset.mem_inter] at hx ⊢
      exact ⟨hx.1, Finset.mem_union_left _ hx.2⟩)
  · simp

lemma edgeScore_upper (p : Partial α) (A : Finset α) :
    edgeScore p A ≤ 2 * 2 ^ (A ∩ p.colored).card := by
  have hred := monoScore_le_colored p A
  have hblue : monoScore p.red p.blue A ≤ 2 ^ (A ∩ p.colored).card := by
    simp only [monoScore]
    split
    · exact Nat.pow_le_pow_right (by omega : 0 < 2) (Finset.card_le_card <| by
        intro x hx
        rw [Finset.mem_inter] at hx ⊢
        exact ⟨hx.1, Finset.mem_union_right _ hx.2⟩)
    · simp
  simp only [edgeScore]
  omega

lemma heavy_edge_residual_card_le {n r : ℕ} (hn : r + 2 ≤ n)
    {X A : Finset α} {p : Partial α} (hA : A ⊆ X) (hcard : A.card = n)
    (hheavy : 2 ^ (n - r - 1) ≤ edgeScore p A) :
    (A ∩ p.uncolored X).card ≤ r + 2 := by
  have hu := edgeScore_upper p A
  have hpows : 2 ^ (n - r - 1) ≤ 2 ^ ((A ∩ p.colored).card + 1) := by
    calc
      _ ≤ edgeScore p A := hheavy
      _ ≤ 2 * 2 ^ (A ∩ p.colored).card := hu
      _ = _ := by rw [pow_succ]; omega
  have hexp : n - r - 1 ≤ (A ∩ p.colored).card + 1 := by
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpows
  have hpartition := card_colored_add_uncolored (p := p) hA
  omega

omit [DecidableEq α] in
lemma sum_image_le_sum_of_nonneg {β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → β) (g : β → ℕ) (h : α → ℕ)
    (hle : ∀ a ∈ s, g (f a) ≤ h a) :
    ∑ b ∈ s.image f, g b ≤ ∑ a ∈ s, h a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.image_insert]
      by_cases hfa : f a ∈ s.image f
      · rw [Finset.insert_eq_of_mem hfa, Finset.sum_insert ha]
        exact (ih fun x hx => hle x (Finset.mem_insert_of_mem hx)).trans
          (Nat.le_add_left _ _)
      · rw [Finset.sum_insert hfa, Finset.sum_insert ha]
        exact Nat.add_le_add (hle a (by simp)) (ih fun x hx => hle x (by simp [hx]))

lemma scaledWeight_residual_le_totalScore {n : ℕ} {X : Finset α} {F : Hypergraph α}
    {p : Partial α} (hedges : ∀ A ∈ F, A ⊆ X ∧ A.card = n) :
    scaledWeight n (residual X F p) ≤ totalScore F p := by
  let liveF := F.filter (Live p)
  have himage :
      (∑ E ∈ liveF.image (fun A => A ∩ p.uncolored X), 2 ^ (n - E.card)) ≤
      ∑ A ∈ liveF, edgeScore p A := by
    exact sum_image_le_sum_of_nonneg (α := Finset α) (β := Finset α)
      liveF (fun A => A ∩ p.uncolored X)
      (fun E => 2 ^ (n - E.card)) (edgeScore p) fun A hA => by
        have hm := Finset.mem_filter.mp hA
        exact residual_term_le_edgeScore (hedges A hm.1).1 (hedges A hm.1).2 hm.2
  exact himage.trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset (Live p) F) (fun _ _ _ => Nat.zero_le _))

/-- The fixed-budget non-uniform property-B input, in the scaled integral form
used by the tree proof. -/
def BeckFixedBudget (C n r : ℕ) : Prop :=
  ∀ (H : Hypergraph α),
    (∀ E ∈ H, r ≤ E.card) →
    scaledWeight n H ≤ 4 * C * 2 ^ n →
    ∃ R : Finset α, ProperColoring H R

lemma live_parent_of_live_child (p : Partial α) (A : Finset α) (v : α) (b : Bool)
    (h : Live (p.child v b) A) : Live p A := by
  cases b <;> rcases h with h | h
  · left; exact h
  · right; exact h.mono_right (Finset.subset_insert v p.blue)
  · left; exact h.mono_right (Finset.subset_insert v p.red)
  · right; exact h

lemma parent_edge_uncolored_le_child_add_one {X A : Finset α} {p : Partial α} {v : α}
    (hv : v ∈ p.uncolored X) (b : Bool) :
    (A ∩ p.uncolored X).card ≤ (A ∩ (p.child v b).uncolored X).card + 1 := by
  rw [p.uncolored_child hv]
  rw [← Finset.inter_sdiff_assoc, Finset.sdiff_singleton_eq_erase]
  by_cases hvA : v ∈ A ∩ p.uncolored X
  · exact (Finset.card_erase_add_one hvA).symm.le
  · simp [Finset.erase_eq_of_notMem hvA]

end Tree

/-! ### Upstream module `ErdosProblems/Erdos1027/Tree.lean` -/

namespace Tree

attribute [local instance] Classical.propDecidable

variable {α : Type*} [DecidableEq α]

lemma residual_min_at_leaf {C n r : ℕ} (hn : r + 2 ≤ n)
    {X : Finset α} {F : Hypergraph α}
    (hedges : ∀ A ∈ F, A ⊆ X ∧ A.card = n)
    {q : Partial α}
    (hq : q ∈ (build (4 * C * 2 ^ n) r X F X.card (Partial.mk ∅ ∅)).leaves) :
    ∀ E ∈ residual X F q, r ≤ E.card := by
  intro E hE
  rw [residual] at hE
  rcases Finset.mem_image.mp hE with ⟨A, hAlive, rfl⟩
  have hAF := (Finset.mem_filter.mp hAlive).1
  have hlive := (Finset.mem_filter.mp hAlive).2
  rcases leaf_eq_root_or_has_parent (4 * C * 2 ^ n) r X F X.card
      (Partial.mk ∅ ∅) q hq with hroot | ⟨parent, v, b, hsel, hnf, hnr, hchild⟩
  · subst q
    have hAX := (hedges A hAF).1
    have heq : A ∩ (Partial.mk (α := α) ∅ ∅).uncolored X = A := by
      ext x
      simp only [Finset.mem_inter, and_iff_left_iff_imp]
      intro hx
      simpa only [Partial.uncolored, Partial.colored, Finset.empty_union,
        Finset.sdiff_empty] using hAX hx
    rw [heq, (hedges A hAF).2]
    omega
  · subst q
    have hvU : v ∈ parent.uncolored X := selectMin_mem hsel
    have hliveParent := live_parent_of_live_child parent A v b hlive
    have hgt : r < (A ∩ parent.uncolored X).card := by
      by_contra hle
      exact hnr ⟨A, hAF, hliveParent, by omega⟩
    have hdrop := parent_edge_uncolored_le_child_add_one (A := A) hvU b
    omega

lemma completion_from_residual {X : Finset α} {F : Hypergraph α} {p : Partial α}
    (hp : p.Valid X) (_hedges : ∀ A ∈ F, A ⊆ X)
    {R : Finset α} (hR : ProperColoring (residual X F p) R) :
    ∃ B : Finset α, B ⊆ X ∧ Extends p B ∧ ProperColoring F B := by
  let U := p.uncolored X
  let B := p.red ∪ (R ∩ U)
  have hblueU : Disjoint p.blue U := by
    rw [Finset.disjoint_left]
    intro x hxb hxu
    exact (Finset.mem_sdiff.mp hxu).2 (Finset.mem_union_right _ hxb)
  have hext : Extends p B := by
    constructor
    · exact Finset.subset_union_left
    · rw [Finset.disjoint_left]
      intro x hxb hxB
      rcases Finset.mem_union.mp hxB with hxr | hxRU
      · exact Finset.disjoint_left.mp hp.1 hxr hxb
      · exact Finset.disjoint_left.mp hblueU hxb (Finset.mem_inter.mp hxRU).2
  have hBsub : B ⊆ X := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxred | hxRU
    · exact hp.2 (Finset.mem_union_left _ hxred)
    · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hxRU).2).1
  refine ⟨B, hBsub, hext, ?_⟩
  intro A hAF
  by_cases hlive : Live p A
  · have hmem : A ∩ U ∈ residual X F p := by
      exact Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨hAF, hlive⟩, rfl⟩
    obtain ⟨hred, hblue⟩ := hR (A ∩ U) hmem
    constructor
    · obtain ⟨x, hx⟩ := hred
      have ⟨hxAU, hxR⟩ := Finset.mem_inter.mp hx
      have ⟨hxA, hxU⟩ := Finset.mem_inter.mp hxAU
      refine ⟨x, Finset.mem_inter.mpr ⟨hxA, ?_⟩⟩
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hxR, hxU⟩))
    · obtain ⟨x, hx⟩ := hblue
      have ⟨hxAU, hxR⟩ := Finset.mem_sdiff.mp hx
      have ⟨hxA, hxU⟩ := Finset.mem_inter.mp hxAU
      refine ⟨x, Finset.mem_sdiff.mpr ⟨hxA, ?_⟩⟩
      intro hxB
      rcases Finset.mem_union.mp hxB with hxr | hxRU
      · exact (Finset.mem_sdiff.mp hxU).2 (Finset.mem_union_left _ hxr)
      · exact hxR (Finset.mem_inter.mp hxRU).1
  · simp only [Live, not_or] at hlive
    rcases Finset.not_disjoint_iff.mp hlive.1 with ⟨xr, hxAr, hxred⟩
    rcases Finset.not_disjoint_iff.mp hlive.2 with ⟨xb, hxAb, hxblue⟩
    constructor
    · refine ⟨xr, Finset.mem_inter.mpr ⟨hxAr, ?_⟩⟩
      exact Finset.mem_union_left _ hxred
    · refine ⟨xb, Finset.mem_sdiff.mpr ⟨hxAb, ?_⟩⟩
      intro hxB
      rcases Finset.mem_union.mp hxB with hxred' | hxRU
      · exact Finset.disjoint_left.mp hp.1 hxred' hxblue
      · exact Finset.disjoint_left.mp hblueU hxblue (Finset.mem_inter.mp hxRU).2

lemma nonfailed_leaf_has_proper_extension {C n r : ℕ} (hn : r + 2 ≤ n)
    {X : Finset α} {F : Hypergraph α}
    (hedges : ∀ A ∈ F, A ⊆ X ∧ A.card = n)
    (beckFixedBudget : BeckFixedBudget (α := α) C n r)
    {q : Partial α}
    (hq : q ∈ (build (4 * C * 2 ^ n) r X F X.card (Partial.mk ∅ ∅)).leaves)
    (hnf : ¬ Failed (4 * C * 2 ^ n) F q) :
    ∃ B : Finset α, B ⊆ X ∧ Extends q B ∧ ProperColoring F B := by
  have hmin := residual_min_at_leaf hn hedges hq
  have hweight : scaledWeight n (residual X F q) ≤ 4 * C * 2 ^ n := by
    exact (scaledWeight_residual_le_totalScore hedges).trans (by
      simpa [Failed] using Nat.le_of_not_gt hnf)
  obtain ⟨R, hR⟩ := beckFixedBudget (residual X F q) hmin hweight
  have hqvalid : q.Valid X := leaf_valid (4 * C * 2 ^ n) r X F X.card
    (Partial.mk ∅ ∅) q (by simp [Partial.Valid]) hq
  exact completion_from_residual hqvalid (fun A hA => (hedges A hA).1) hR

def heavyEdges (n r : ℕ) (F : Hypergraph α) (p : Partial α) : Hypergraph α :=
  F.filter fun A => 2 ^ (n - r - 1) ≤ edgeScore p A

lemma repairable_child_heavy_cover {n r : ℕ} (hn : r + 2 ≤ n)
    {X : Finset α} {F : Hypergraph α}
    (hedges : ∀ A ∈ F, A ⊆ X ∧ A.card = n)
    {parent : Partial α} {v : α} {b : Bool}
    (hsel : selectMin (parent.uncolored X) (vertexLoad F parent) = some v)
    (hnr : ¬ Repairable r X F parent)
    (hrep : Repairable r X F (parent.child v b)) :
    (parent.child v b).uncolored X ⊆
      (heavyEdges n r F parent).biUnion (fun A => A ∩ parent.uncolored X) := by
  obtain ⟨A, hAF, hliveChild, huChild⟩ := hrep
  have hvU : v ∈ parent.uncolored X := selectMin_mem hsel
  have hliveParent := live_parent_of_live_child parent A v b hliveChild
  have huParentGt : r < (A ∩ parent.uncolored X).card := by
    by_contra hle
    exact hnr ⟨A, hAF, hliveParent, by omega⟩
  have hdrop := parent_edge_uncolored_le_child_add_one (A := A) hvU b
  have huParent : (A ∩ parent.uncolored X).card = r + 1 := by omega
  have huChildEq : (A ∩ (parent.child v b).uncolored X).card = r := by omega
  have hvA : v ∈ A := by
    by_contra hvA
    have heq : A ∩ (parent.child v b).uncolored X = A ∩ parent.uncolored X := by
      rw [parent.uncolored_child hvU]
      ext x
      simp
      aesop
    rw [heq] at huChildEq
    omega
  have hpartition := card_colored_add_uncolored (p := parent) (hedges A hAF).1
  have hk : (A ∩ parent.colored).card = n - r - 1 := by
    rw [(hedges A hAF).2] at hpartition
    omega
  have hheavyA : 2 ^ (n - r - 1) ≤ edgeScore parent A := by
    rw [← hk]
    exact edgeScore_lower_of_live (hedges A hAF).1 hliveParent
  have hloadv : 2 ^ (n - r - 1) ≤ vertexLoad F parent v := by
    exact hheavyA.trans (Finset.le_sup (f := edgeScore parent)
      (Finset.mem_filter.mpr ⟨hAF, hvA⟩))
  intro x hx
  have hxParent : x ∈ parent.uncolored X := by
    exact Finset.mem_of_subset (by
      rw [parent.uncolored_child hvU]
      exact Finset.sdiff_subset) hx
  have hloadx : 2 ^ (n - r - 1) ≤ vertexLoad F parent x :=
    hloadv.trans (selectMin_minimal hsel x hxParent)
  have hpos : 0 < 2 ^ (n - r - 1) := by positivity
  rw [vertexLoad, Finset.le_sup_iff hpos] at hloadx
  obtain ⟨E, hEfilter, hheavyE⟩ := hloadx
  have hEF : E ∈ F := (Finset.mem_filter.mp hEfilter).1
  have hxE : x ∈ E := (Finset.mem_filter.mp hEfilter).2
  exact Finset.mem_biUnion.mpr ⟨E,
    Finset.mem_filter.mpr ⟨hEF, hheavyE⟩,
    Finset.mem_inter.mpr ⟨hxE, hxParent⟩⟩

lemma heavyEdges_card_le {C n r : ℕ} (hn : r + 2 ≤ n)
    {F : Hypergraph α} {p : Partial α}
    (hscore : totalScore F p ≤ 4 * C * 2 ^ n) :
    (heavyEdges n r F p).card ≤ C * 2 ^ (r + 3) := by
  let H := heavyEdges n r F p
  have hsumLower : 2 ^ (n - r - 1) * H.card ≤ ∑ A ∈ H, edgeScore p A := by
    simpa [Nat.nsmul_eq_mul, mul_comm] using
      (Finset.card_nsmul_le_sum H (edgeScore p) (2 ^ (n - r - 1))
        (fun A hA => (Finset.mem_filter.mp hA).2))
  have hsumUpper : (∑ A ∈ H, edgeScore p A) ≤ totalScore F p := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => Nat.zero_le _)
  have hfactor : 4 * C * 2 ^ n =
      2 ^ (n - r - 1) * (C * 2 ^ (r + 3)) := by
    have hnSplit : n = (n - r - 1) + (r + 1) := by omega
    have hpowN : 2 ^ n = 2 ^ (n - r - 1) * 2 ^ (r + 1) := by
      calc
        2 ^ n = 2 ^ ((n - r - 1) + (r + 1)) := by congr 1
        _ = _ := by rw [pow_add]
    have hpowR : 2 ^ (r + 3) = 2 ^ (r + 1) * 4 := by
      calc
        2 ^ (r + 3) = 2 ^ ((r + 1) + 2) := by congr 1
        _ = _ := by rw [pow_add]; norm_num
    rw [hpowN, hpowR]
    ring
  have hmul : 2 ^ (n - r - 1) * H.card ≤
      2 ^ (n - r - 1) * (C * 2 ^ (r + 3)) := by
    rw [← hfactor]
    exact hsumLower.trans (hsumUpper.trans hscore)
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-- Koishi Chan's minimum-load argument. -/
lemma bounded_uncolored_leaf {C n r : ℕ} (hn : r + 2 ≤ n)
    {X : Finset α} {F : Hypergraph α}
    (hedges : ∀ A ∈ F, A ⊆ X ∧ A.card = n)
    {q : Partial α}
    (hq : q ∈ (build (4 * C * 2 ^ n) r X F X.card (Partial.mk ∅ ∅)).leaves)
    (hnf : ¬ Failed (4 * C * 2 ^ n) F q) :
    (q.uncolored X).card ≤ C * 2 ^ (r + 3) * (r + 2) := by
  have hvalid0 : (Partial.mk (α := α) ∅ ∅).Valid X := by simp [Partial.Valid]
  have hq' : q ∈ (build (4 * C * 2 ^ n) r X F
      ((Partial.mk (α := α) ∅ ∅).uncolored X).card (Partial.mk ∅ ∅)).leaves := by
    simpa [Partial.uncolored, Partial.colored] using hq
  have hterminal := terminal_leaf (4 * C * 2 ^ n) r X F
    (Partial.mk ∅ ∅) q hvalid0 hq'
  rcases hterminal with hfailed | hrep | hcomplete
  · exact False.elim (hnf hfailed)
  · rcases leaf_eq_root_or_has_parent (4 * C * 2 ^ n) r X F X.card
      (Partial.mk ∅ ∅) q hq with hroot | ⟨parent, v, b, hsel, hparentNF, hparentNR, hchild⟩
    · subst q
      obtain ⟨A, hAF, hlive, hsmall⟩ := hrep
      have heq : A ∩ (Partial.mk (α := α) ∅ ∅).uncolored X = A := by
        ext x
        simp only [Finset.mem_inter, and_iff_left_iff_imp]
        intro hx
        simpa only [Partial.uncolored, Partial.colored, Finset.empty_union,
          Finset.sdiff_empty] using (hedges A hAF).1 hx
      rw [heq, (hedges A hAF).2] at hsmall
      omega
    · subst q
      have hcover := repairable_child_heavy_cover hn hedges hsel hparentNR hrep
      have hparentScore : totalScore F parent ≤ 4 * C * 2 ^ n := by
        simpa [Failed] using Nat.le_of_not_gt hparentNF
      have hHcard := heavyEdges_card_le hn hparentScore
      have hrescard : ∀ A ∈ heavyEdges n r F parent,
          (A ∩ parent.uncolored X).card ≤ r + 2 := by
        intro A hA
        exact heavy_edge_residual_card_le hn (hedges A (Finset.mem_filter.mp hA).1).1
          (hedges A (Finset.mem_filter.mp hA).1).2 (Finset.mem_filter.mp hA).2
      calc
        ((parent.child v b).uncolored X).card ≤
            ((heavyEdges n r F parent).biUnion
              (fun A => A ∩ parent.uncolored X)).card := Finset.card_le_card hcover
        _ ≤ (heavyEdges n r F parent).card * (r + 2) := by
          apply Finset.card_biUnion_le_card_mul
          exact hrescard
        _ ≤ (C * 2 ^ (r + 3)) * (r + 2) := Nat.mul_le_mul_right _ hHcard
        _ = C * 2 ^ (r + 3) * (r + 2) := rfl
  · rw [hcomplete]
    exact Nat.zero_le _

noncomputable def goodSets (X : Finset α) (F : Hypergraph α) : Finset (Finset α) :=
  X.powerset.filter (GoodSet F)

lemma mem_goodSets {X B : Finset α} {F : Hypergraph α} :
    B ∈ goodSets X F ↔ B ⊆ X ∧ GoodSet F B := by
  simp [goodSets]

lemma good_leaf_count_le_goodSets {C n r : ℕ} (hn : r + 2 ≤ n)
    {X : Finset α} {F : Hypergraph α}
    (hedges : ∀ A ∈ F, A ⊆ X ∧ A.card = n)
    (beckFixedBudget : BeckFixedBudget (α := α) C n r) :
    leafCount (fun q => ¬ Failed (4 * C * 2 ^ n) F q)
        (build (4 * C * 2 ^ n) r X F X.card (Partial.mk ∅ ∅)) ≤
      (goodSets X F).card := by
  let t := build (4 * C * 2 ^ n) r X F X.card (Partial.mk ∅ ∅)
  let G : Finset (Partial α) :=
    (t.leaves.filter (fun q => ¬ Failed (4 * C * 2 ^ n) F q)).toFinset
  have hnodup : t.leaves.Nodup := leaves_build_nodup _ _ _ _ _ _ (by simp [Partial.Valid])
  have hGcard : G.card = leafCount (fun q => ¬ Failed (4 * C * 2 ^ n) F q) t := by
    simpa [G, leafCount] using
      List.toFinset_card_of_nodup
        (hnodup.filter (fun q => ¬ Failed (4 * C * 2 ^ n) F q))
  have hex : ∀ q ∈ G, ∃ B : Finset α,
      B ∈ goodSets X F ∧ Extends q B := by
    intro q hq
    have hqBoth : q ∈ t.leaves ∧ ¬ Failed (4 * C * 2 ^ n) F q := by
      simpa [G] using hq
    have hqList : q ∈ t.leaves := hqBoth.1
    have hqNF : ¬ Failed (4 * C * 2 ^ n) F q := hqBoth.2
    obtain ⟨B, hBX, hext, hproper⟩ :=
      nonfailed_leaf_has_proper_extension hn hedges beckFixedBudget hqList hqNF
    exact ⟨B, mem_goodSets.mpr ⟨hBX, (goodSet_iff_properColoring F B).mpr hproper⟩, hext⟩
  let pick (q : Partial α) : Finset α :=
    if hq : q ∈ G then Classical.choose (hex q hq) else ∅
  have hpickGood (q : Partial α) (hq : q ∈ G) : pick q ∈ goodSets X F := by
    simpa only [pick, dif_pos hq] using (Classical.choose_spec (hex q hq)).1
  have hpickExt (q : Partial α) (hq : q ∈ G) : Extends q (pick q) := by
    simpa only [pick, dif_pos hq] using (Classical.choose_spec (hex q hq)).2
  rw [← hGcard]
  refine Finset.card_le_card_of_injOn pick (fun q hq => hpickGood q hq) ?_
  intro q₀ hq₀ q₁ hq₁ heq
  have hq₀Both : q₀ ∈ t.leaves ∧ ¬ Failed (4 * C * 2 ^ n) F q₀ := by
    simpa [G] using hq₀
  have hq₁Both : q₁ ∈ t.leaves ∧ ¬ Failed (4 * C * 2 ^ n) F q₁ := by
    simpa [G] using hq₁
  exact compatible_leaves_eq (4 * C * 2 ^ n) r X F X.card
    (Partial.mk ∅ ∅) q₀ q₁ (pick q₀) hq₀Both.1 hq₁Both.1
    (hpickExt q₀ hq₀) (by simpa [heq] using hpickExt q₁ hq₁)

/-- Integer-budget resolution on a finite ambient set. -/
theorem natBudgetResolutionLinear (C n r : ℕ) (hC : 0 < C) (hn : r + 2 ≤ n)
    (X : Finset α) (F : Hypergraph α)
    (hedges : ∀ A ∈ F, A ⊆ X ∧ A.card = n)
    (hcard : F.card ≤ C * 2 ^ n)
    (beckFixedBudget : BeckFixedBudget (α := α) C n r) :
    2 ^ X.card ≤
      2 ^ (C * 2 ^ (r + 3) * (r + 2) + 1) * (goodSets X F).card := by
  let threshold := 4 * C * 2 ^ n
  let t := build threshold r X F X.card (Partial.mk ∅ ∅)
  let P : Partial α → Prop := fun q => Failed threshold F q
  let K := C * 2 ^ (r + 3) * (r + 2)
  have hfailed : 2 * leafMass X P t ≤ 2 ^ X.card := by
    simpa [threshold, t, P] using failed_mass_at_most_half C n r hC X F hcard
  have hvalid : (Partial.mk (α := α) ∅ ∅).Valid X := by simp [Partial.Valid]
  have hall : allMass X t = 2 ^ X.card := by
    simpa [t, threshold, Partial.uncolored, Partial.colored] using
      allMass_build threshold r X F X.card (Partial.mk ∅ ∅) hvalid
  have hsplit : leafMass X P t + leafMass X (fun q => ¬ P q) t = 2 ^ X.card := by
    rw [leafMass_add_compl, hall]
  have hgoodMass : 2 ^ X.card ≤ 2 * leafMass X (fun q => ¬ P q) t := by omega
  have hmassCount : leafMass X (fun q => ¬ P q) t ≤
      2 ^ K * leafCount (fun q => ¬ P q) t := by
    apply leafMass_le_pow_mul_leafCount
    intro q hq hqNF
    exact bounded_uncolored_leaf hn hedges (by simpa [t, threshold] using hq)
      (by simpa [P, threshold] using hqNF)
  have hcount : leafCount (fun q => ¬ P q) t ≤ (goodSets X F).card := by
    simpa [P, t, threshold] using good_leaf_count_le_goodSets hn hedges beckFixedBudget
  calc
    2 ^ X.card ≤ 2 * leafMass X (fun q => ¬ P q) t := hgoodMass
    _ ≤ 2 * (2 ^ K * leafCount (fun q => ¬ P q) t) := Nat.mul_le_mul_left 2 hmassCount
    _ ≤ 2 * (2 ^ K * (goodSets X F).card) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hcount)
    _ = 2 ^ (K + 1) * (goodSets X F).card := by rw [pow_succ]; ring
    _ = 2 ^ (C * 2 ^ (r + 3) * (r + 2) + 1) * (goodSets X F).card := rfl

section Transport

variable {γ : Type u} [DecidableEq γ]

/-- Restrict a finite set to the finite subtype carried by `X`. -/
def restrictSet (X A : Finset γ) : Finset {x // x ∈ X} :=
  X.attach.filter fun x => x.1 ∈ A

@[simp] lemma mem_restrictSet {X A : Finset γ} {x : {x // x ∈ X}} :
    x ∈ restrictSet X A ↔ x.1 ∈ A := by
  simp [restrictSet]

lemma image_restrictSet {X A : Finset γ} (hA : A ⊆ X) :
    (restrictSet X A).image Subtype.val = A := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    exact (mem_restrictSet.mp hy)
  · intro hx
    exact Finset.mem_image.mpr ⟨⟨x, hA hx⟩, mem_restrictSet.mpr hx, rfl⟩

lemma card_restrictSet {X A : Finset γ} (hA : A ⊆ X) :
    (restrictSet X A).card = A.card := by
  calc
    (restrictSet X A).card =
        ((restrictSet X A).image (@Subtype.val γ (fun x => x ∈ X))).card :=
      (Finset.card_image_of_injective
        (f := @Subtype.val γ (fun x => x ∈ X)) (restrictSet X A)
        Subtype.val_injective).symm
    _ = A.card := congrArg Finset.card (image_restrictSet hA)

lemma restrictSet_injective_on {X : Finset γ} :
    Set.InjOn (restrictSet X) {A : Finset γ | A ⊆ X} := by
  intro A hA B hB heq
  have := congrArg (Finset.image Subtype.val) heq
  simpa [image_restrictSet hA, image_restrictSet hB] using this

def restrictHypergraph (X : Finset γ) (F : Hypergraph γ) :
    Hypergraph {x // x ∈ X} := F.image (restrictSet X)

lemma card_restrictHypergraph {X : Finset γ} {F : Hypergraph γ}
    (hedges : ∀ A ∈ F, A ⊆ X) :
    (restrictHypergraph X F).card = F.card := by
  apply Finset.card_image_of_injOn
  intro A hA B hB heq
  exact restrictSet_injective_on (hedges A hA) (hedges B hB) heq

def liftBack {X : Finset γ} (B : Finset {x // x ∈ X}) : Finset γ :=
  B.image Subtype.val

lemma liftBack_subset {X : Finset γ} (B : Finset {x // x ∈ X}) : liftBack B ⊆ X := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
  exact y.2

lemma liftBack_injective {X : Finset γ} : Function.Injective (@liftBack γ _ X) := by
  intro B₀ B₁ heq
  ext x
  constructor <;> intro hx
  · have hm : x.1 ∈ liftBack B₀ := Finset.mem_image.mpr ⟨x, hx, rfl⟩
    rw [heq] at hm
    rcases Finset.mem_image.mp hm with ⟨y, hy, hval⟩
    simpa [Subtype.ext hval] using hy
  · have hm : x.1 ∈ liftBack B₁ := Finset.mem_image.mpr ⟨x, hx, rfl⟩
    rw [← heq] at hm
    rcases Finset.mem_image.mp hm with ⟨y, hy, hval⟩
    simpa [Subtype.ext hval] using hy

lemma properColoring_liftBack {X : Finset γ} {F : Hypergraph γ}
    (_hedges : ∀ A ∈ F, A ⊆ X) {B : Finset {x // x ∈ X}}
    (hB : ProperColoring (restrictHypergraph X F) B) :
    ProperColoring F (liftBack B) := by
  intro A hAF
  have hmem : restrictSet X A ∈ restrictHypergraph X F :=
    Finset.mem_image.mpr ⟨A, hAF, rfl⟩
  obtain ⟨hred, hblue⟩ := hB (restrictSet X A) hmem
  constructor
  · rcases hred with ⟨x, hx⟩
    have hx' := Finset.mem_inter.mp hx
    refine ⟨x.1, Finset.mem_inter.mpr ⟨mem_restrictSet.mp hx'.1, ?_⟩⟩
    exact Finset.mem_image.mpr ⟨x, hx'.2, rfl⟩
  · rcases hblue with ⟨x, hx⟩
    have hx' := Finset.mem_sdiff.mp hx
    refine ⟨x.1, Finset.mem_sdiff.mpr ⟨mem_restrictSet.mp hx'.1, ?_⟩⟩
    intro hxImage
    rcases Finset.mem_image.mp hxImage with ⟨y, hyB, hxy⟩
    exact hx'.2 (by simpa [Subtype.ext hxy] using hyB)

lemma goodSets_restrict_card_le {X : Finset γ} {F : Hypergraph γ}
    (hedges : ∀ A ∈ F, A ⊆ X) :
    (goodSets (Finset.univ : Finset {x // x ∈ X}) (restrictHypergraph X F)).card ≤
      (goodSets X F).card := by
  refine Finset.card_le_card_of_injOn liftBack ?_ ?_
  · intro B hB
    have hgood : GoodSet (restrictHypergraph X F) B := by
      exact (Finset.mem_filter.mp hB).2
    have hproper := (goodSet_iff_properColoring _ _).mp hgood
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (liftBack_subset B),
      (goodSet_iff_properColoring _ _).mpr (properColoring_liftBack hedges hproper)⟩
  · exact liftBack_injective.injOn

/-- API expected from the Beck--Lu part: the same fixed budget works over
every finite vertex type. -/
def UniversalBeckFixedBudget (_ambient : Type u) (C n r : ℕ) : Prop :=
  ∀ (β : Type u) [Fintype β] [DecidableEq β], BeckFixedBudget (α := β) C n r

/-- Public integer-budget theorem.  The vertex type need not be finite or
ordered; all work is transported to the finite subtype of the ground set. -/
theorem NatBudgetResolution (C n r : ℕ) (hC : 0 < C) (hn : r + 2 ≤ n)
    (X : Finset γ) (F : Hypergraph γ)
    (hedges : ∀ A ∈ F, A ⊆ X ∧ A.card = n)
    (hcard : F.card ≤ C * 2 ^ n)
    (beckFixedBudget : UniversalBeckFixedBudget γ C n r) :
    2 ^ X.card ≤
      2 ^ (C * 2 ^ (r + 3) * (r + 2) + 1) * (goodSets X F).card := by
  let β := {x // x ∈ X}
  let F' : Hypergraph β := restrictHypergraph X F
  have hedges' : ∀ A ∈ F', A ⊆ (Finset.univ : Finset β) ∧ A.card = n := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨E, hEF, rfl⟩
    exact ⟨Finset.subset_univ _, (card_restrictSet (hedges E hEF).1).trans (hedges E hEF).2⟩
  have hcard' : F'.card ≤ C * 2 ^ n := by
    rw [show F'.card = F.card from card_restrictHypergraph (fun A hA => (hedges A hA).1)]
    exact hcard
  have hbeck : BeckFixedBudget (α := β) C n r := beckFixedBudget β
  have hlinear := natBudgetResolutionLinear (α := β) C n r hC hn
    (Finset.univ : Finset β) F' hedges' hcard' hbeck
  have hgoodCard := goodSets_restrict_card_le (fun A hA => (hedges A hA).1)
  have hXcard : (Finset.univ : Finset β).card = X.card := by simp [β]
  rw [hXcard] at hlinear
  exact hlinear.trans (Nat.mul_le_mul_left _ hgoodCard)

end Transport

end Tree

/-! ### Upstream module `ErdosProblems/Erdos1027/GreedyCore.lean` -/

/-!
# The finite greedy recolouring kernel

This file isolates the deterministic part of the Duraj--Gutowski--Kozik
random-greedy recolouring.  Once the initial colouring and the random
priorities have been fixed, ties are broken by a linear order on the vertices.

The selected vertices form a transversal of all initially monochromatic
edges.  Moreover, every selected vertex has a *reason edge*: an initially
monochromatic edge on which it is the largest-priority vertex and the only
selected vertex.  The proof below is a finite greedy proof.  It repeatedly
chooses an unhit edge whose key-maximum is as small as possible, selects that
maximum, and removes the edges which it hits.

Empty initially monochromatic edges have to be excluded: no set can intersect
an empty edge.  In the application to Problem 1027 all edges have the same
positive cardinality.
-/

namespace GreedyCore

abbrev Hypergraph (α : Type*) [DecidableEq α] := Finset (Finset α)

/-- The priority key.  Its second coordinate breaks priority ties. -/
def key {α : Type*} (priority : α → ℕ) (v : α) : ℕ ×ₗ α :=
  toLex (priority v, v)

/-- `v` is the (unique) largest-key vertex of `E`. -/
def IsKeyMaximum {α : Type*} [LinearOrder α]
    (priority : α → ℕ) (E : Finset α) (v : α) : Prop :=
  v ∈ E ∧ ∀ w ∈ E, key priority w ≤ key priority v

/-- An edge is monochromatic in the initial Boolean colouring. -/
def InitiallyMonochromatic {α : Type*} [DecidableEq α]
    (initial : α → Bool) (E : Finset α) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, initial x = initial y

lemma key_injective {α : Type*} (priority : α → ℕ) :
    Function.Injective (key priority) := by
  intro x y h
  exact congrArg (fun q : ℕ ×ₗ α ↦ (ofLex q).2) h

/-- Every nonempty finite edge has a key-maximum. -/
lemma exists_keyMaximum {α : Type*} [LinearOrder α]
    (priority : α → ℕ) {E : Finset α} (hE : E.Nonempty) :
    ∃ v, IsKeyMaximum priority E v := by
  obtain ⟨v, hvE, hv⟩ := Finset.exists_max_image E (key priority) hE
  exact ⟨v, hvE, hv⟩

/-- All pairs consisting of an edge and its key-maximum.  The redundant
`biUnion` factor gives a finite ambient set of possible second coordinates. -/
private noncomputable def topPairs {α : Type*} [LinearOrder α]
    (priority : α → ℕ) (G : Hypergraph α) : Finset (Finset α × α) := by
  classical
  exact (G.product (G.biUnion id)).filter fun q ↦
    IsKeyMaximum priority q.1 q.2

private lemma mem_topPairs {α : Type*} [LinearOrder α]
    {priority : α → ℕ} {G : Hypergraph α} {E : Finset α} {v : α} :
    (E, v) ∈ topPairs priority G ↔ E ∈ G ∧ IsKeyMaximum priority E v := by
  classical
  constructor
  · intro h
    unfold topPairs at h
    obtain ⟨hprod, hmax⟩ := Finset.mem_filter.mp h
    exact ⟨(Finset.mem_product.mp hprod).1, hmax⟩
  · rintro ⟨hEG, hmax⟩
    unfold topPairs
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨hEG, ?_⟩, hmax⟩
    exact Finset.mem_biUnion.mpr ⟨E, hEG, hmax.1⟩

private lemma topPairs_nonempty {α : Type*} [LinearOrder α]
    (priority : α → ℕ) {G : Hypergraph α} (hG : G.Nonempty)
    (hne : ∀ E ∈ G, E.Nonempty) :
    (topPairs priority G).Nonempty := by
  obtain ⟨E, hEG⟩ := hG
  obtain ⟨v, hmax⟩ := exists_keyMaximum priority (hne E hEG)
  exact ⟨(E, v), mem_topPairs.mpr ⟨hEG, hmax⟩⟩

/-- The abstract finite greedy transversal lemma.

It is stated for an arbitrary family `G`; in the recolouring application `G`
is the subfamily of initially monochromatic edges. -/
theorem exists_greedyTransversal {α : Type*} [LinearOrder α]
    (G : Hypergraph α) (priority : α → ℕ)
    (hne : ∀ E ∈ G, E.Nonempty) :
    ∃ S : Finset α,
      (∀ v ∈ S, ∃ E ∈ G,
        IsKeyMaximum priority E v ∧ E ∩ S = {v}) ∧
      (∀ E ∈ G, (E ∩ S).Nonempty) := by
  classical
  generalize hn : G.card = n
  induction n using Nat.strong_induction_on generalizing G with
  | h n ih =>
      by_cases hG0 : G = ∅
      · subst G
        exact ⟨∅, by simp⟩
      · have hG : G.Nonempty := Finset.nonempty_iff_ne_empty.mpr hG0
        obtain ⟨q, hq, hqmin⟩ :=
          Finset.exists_min_image (topPairs priority G)
            (fun q ↦ key priority q.2) (topPairs_nonempty priority hG hne)
        rcases q with ⟨E₀, v⟩
        have hE₀ : E₀ ∈ G := (mem_topPairs.mp hq).1
        have hmax₀ : IsKeyMaximum priority E₀ v := (mem_topPairs.mp hq).2
        let G' : Hypergraph α := G.filter fun E ↦ v ∉ E
        have hG'sub : G' ⊆ G := Finset.filter_subset _ _
        have hG'ne : G' ≠ G := by
          intro heq
          have : E₀ ∈ G' := heq.symm ▸ hE₀
          exact (Finset.mem_filter.mp this).2 hmax₀.1
        have hG'ss : G' ⊂ G :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hG'sub, hG'ne⟩
        have hG'card : G'.card < n := by
          rw [← hn]
          exact Finset.card_lt_card hG'ss
        have hne' : ∀ E ∈ G', E.Nonempty := by
          intro E hE
          exact hne E (hG'sub hE)
        obtain ⟨S', hreason', hhit'⟩ := ih G'.card hG'card G' hne' rfl
        have hvS' : v ∉ S' := by
          intro hv
          obtain ⟨F, hFG', hmaxF, -⟩ := hreason' v hv
          exact (Finset.mem_filter.mp hFG').2 hmaxF.1
        have hE₀S' : Disjoint E₀ S' := by
          rw [Finset.disjoint_left]
          intro w hwE₀ hwS'
          obtain ⟨F, hFG', hmaxF, -⟩ := hreason' w hwS'
          have hFG : F ∈ G := hG'sub hFG'
          have hpairF : (F, w) ∈ topPairs priority G :=
            mem_topPairs.mpr ⟨hFG, hmaxF⟩
          have hvw : key priority v ≤ key priority w := hqmin (F, w) hpairF
          have hwv : key priority w ≤ key priority v := hmax₀.2 w hwE₀
          have hw_eq_v : w = v :=
            key_injective priority (le_antisymm hwv hvw)
          subst w
          exact hvS' hwS'
        refine ⟨insert v S', ?_, ?_⟩
        · intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hwS'
          · refine ⟨E₀, hE₀, hmax₀, ?_⟩
            ext x
            simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hxE₀, rfl | hxS'⟩
              · rfl
              · exact (Finset.disjoint_left.mp hE₀S' hxE₀ hxS').elim
            · rintro rfl
              exact ⟨hmax₀.1, Or.inl rfl⟩
          · obtain ⟨F, hFG', hmaxF, hFS'⟩ := hreason' w hwS'
            refine ⟨F, hG'sub hFG', hmaxF, ?_⟩
            have hvF : v ∉ F := (Finset.mem_filter.mp hFG').2
            rw [Finset.inter_insert_of_notMem hvF, hFS']
        · intro E hEG
          by_cases hvE : v ∈ E
          · exact ⟨v, Finset.mem_inter.mpr ⟨hvE, Finset.mem_insert_self _ _⟩⟩
          · have hEG' : E ∈ G' := Finset.mem_filter.mpr ⟨hEG, hvE⟩
            obtain ⟨w, hw⟩ := hhit' E hEG'
            exact ⟨w, Finset.mem_inter.mpr
              ⟨(Finset.mem_inter.mp hw).1,
                Finset.mem_insert_of_mem (Finset.mem_inter.mp hw).2⟩⟩

/-- The deterministic flip-set conclusion used in random-greedy recolouring.

Every selected vertex has an initially monochromatic reason edge on which it
is the key-maximum and the sole selected vertex, and every initially
monochromatic edge is hit. -/
theorem exists_flipSet {α : Type*} [LinearOrder α]
    (H : Hypergraph α) (initial : α → Bool) (priority : α → ℕ)
    (hne : ∀ E ∈ H, InitiallyMonochromatic initial E → E.Nonempty) :
    ∃ S : Finset α,
      (∀ v ∈ S, ∃ E ∈ H,
        InitiallyMonochromatic initial E ∧
        IsKeyMaximum priority E v ∧ E ∩ S = {v}) ∧
      (∀ E ∈ H, InitiallyMonochromatic initial E → (E ∩ S).Nonempty) := by
  classical
  let G : Hypergraph α := H.filter (InitiallyMonochromatic initial)
  have hneG : ∀ E ∈ G, E.Nonempty := by
    intro E hEG
    obtain ⟨hEH, hmono⟩ := Finset.mem_filter.mp hEG
    exact hne E hEH hmono
  obtain ⟨S, hreason, hhit⟩ := exists_greedyTransversal G priority hneG
  refine ⟨S, ?_, ?_⟩
  · intro v hv
    obtain ⟨E, hEG, hmax, hsingle⟩ := hreason v hv
    obtain ⟨hEH, hmono⟩ := Finset.mem_filter.mp hEG
    exact ⟨E, hEH, hmono, hmax, hsingle⟩
  · intro E hEH hmono
    exact hhit E (Finset.mem_filter.mpr ⟨hEH, hmono⟩)

end GreedyCore

/-! ### Upstream module `ErdosProblems/Erdos1027/FiniteExpect.lean` -/

/-!
# Elementary expectation lemmas for finite random colourings

All probabilities in this file are exact rational averages over `Finset.univ`.
This keeps the finite first-moment arguments used for Erdős Problem 1027
independent of measure theory.
-/

namespace FiniteExpect

open scoped BigOperators
/-- The rational-valued indicator of a proposition. -/
noncomputable def indicator (p : Prop) : ℚ :=
  @ite ℚ p (Classical.propDecidable p) 1 0

@[simp] lemma indicator_of_true {p : Prop} (hp : p) : indicator p = 1 := by
  simp [indicator, hp]

@[simp] lemma indicator_of_false {p : Prop} (hp : ¬p) : indicator p = 0 := by
  simp [indicator, hp]

lemma indicator_nonneg (p : Prop) : 0 ≤ indicator p := by
  by_cases hp : p <;> simp [indicator, hp]

/-- Summing indicators on a finite type counts the corresponding subtype. -/
lemma sum_indicator_eq_card_subtype {Ω : Type*} [Fintype Ω]
    (P : Ω → Prop) [Fintype {ω : Ω // P ω}] :
    (∑ ω : Ω, indicator (P ω)) = (Fintype.card {ω : Ω // P ω} : ℚ) := by
  classical
  rw [show (∑ ω : Ω, indicator (P ω)) =
      ((Finset.univ.filter P).card : ℚ) by simp [indicator]]
  exact_mod_cast (Fintype.card_subtype P).symm

/-- Pointwise finite union bound for rational indicators. -/
lemma indicator_biExists_le_sum {ι : Type*} (I : Finset ι) (P : ι → Prop) :
    indicator (∃ i ∈ I, P i) ≤ ∑ i ∈ I, indicator (P i) := by
  classical
  by_cases h : ∃ i ∈ I, P i
  · obtain ⟨i, hi, hPi⟩ := h
    have hone : (1 : ℚ) ≤ ∑ j ∈ I, indicator (P j) := by
      calc
        (1 : ℚ) = indicator (P i) := (indicator_of_true hPi).symm
        _ ≤ ∑ j ∈ I, indicator (P j) := by
          exact Finset.single_le_sum (fun j _ ↦ indicator_nonneg (P j)) hi
    rw [indicator_of_true ⟨i, hi, hPi⟩]
    exact hone
  · rw [indicator_of_false h]
    exact Finset.sum_nonneg fun i _ ↦ indicator_nonneg (P i)

/-- The finite union bound, written as an expectation over a uniform finite
sample space. -/
lemma expect_indicator_biExists_le_sum {Ω ι : Type*} [Fintype Ω]
    (I : Finset ι) (P : ι → Ω → Prop) :
    (𝔼 ω : Ω, indicator (∃ i ∈ I, P i ω)) ≤
      ∑ i ∈ I, 𝔼 ω : Ω, indicator (P i ω) := by
  classical
  calc
    (𝔼 ω : Ω, indicator (∃ i ∈ I, P i ω)) ≤
        𝔼 ω : Ω, ∑ i ∈ I, indicator (P i ω) :=
      Finset.expect_le_expect fun ω _ ↦ indicator_biExists_le_sum I (fun i ↦ P i ω)
    _ = ∑ i ∈ I, 𝔼 ω : Ω, indicator (P i ω) :=
      Finset.expect_sum_comm _ _ _

/-- Markov's inequality for a nonnegative rational random variable on a
uniform finite sample space. -/
lemma expect_indicator_le_of_pos {Ω : Type*} [Fintype Ω]
    (Z : Ω → ℚ) (a : ℚ) (ha : 0 < a) (hZ : ∀ ω, 0 ≤ Z ω) :
    (𝔼 ω : Ω, indicator (a ≤ Z ω)) ≤ (𝔼 ω : Ω, Z ω) / a := by
  classical
  calc
    (𝔼 ω : Ω, indicator (a ≤ Z ω)) ≤ 𝔼 ω : Ω, Z ω / a := by
      apply Finset.expect_le_expect
      intro ω _
      by_cases h : a ≤ Z ω
      · rw [indicator_of_true h]
        exact (le_div_iff₀ ha).2 (by simpa using h)
      · rw [indicator_of_false h]
        exact div_nonneg (hZ ω) ha.le
    _ = (𝔼 ω : Ω, Z ω) / a := (Finset.expect_div _ _ _).symm

/-! ## Products and restrictions of finite function spaces -/

/-! ## Exact sizes of discrete priority windows -/

/-! ## Prescribed values of a uniform random function -/

/-- The event that `f` agrees with `g` at every point of `E`. -/
def AgreesOn {α β : Type*} [DecidableEq α]
    (E : Finset α) (g f : α → β) : Prop :=
  ∀ x ∈ E, f x = g x

/-- Functions which agree with `g` on `E`. -/
def RestrictedExtensions {α β : Type*} [Fintype α] [DecidableEq α]
    (E : Finset α) (g : α → β) :=
  {f : α → β // AgreesOn E g f}

/-- A prescribed restriction leaves exactly the complement coordinates
free. -/
def restrictedExtensionsEquiv {α β : Type*} [Fintype α] [DecidableEq α]
    (E : Finset α) (g : α → β) :
    RestrictedExtensions E g ≃ ((x : ↥((Finset.univ : Finset α) \ E)) → β) where
  toFun f x := f.1 x
  invFun f := ⟨fun x ↦ if hx : x ∈ E then g x else f ⟨x, by simp [hx]⟩, by
    intro x hx
    simp [hx]⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ E
    · simp [hx, f.2 x hx]
    · simp [hx]
  right_inv f := by
    funext x
    have hx : (x : α) ∉ E := by
      have hmem : (x : α) ∈ (Finset.univ : Finset α) \ E := x.2
      exact (Finset.mem_sdiff.mp hmem).2
    simp [hx]

noncomputable instance restrictedExtensionsFintype
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (E : Finset α) (g : α → β) :
    Fintype (RestrictedExtensions E g) := by
  classical
  exact Fintype.ofEquiv ((x : ↥((Finset.univ : Finset α) \ E)) → β)
    (restrictedExtensionsEquiv E g).symm

lemma card_restrictedExtensions {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β]
    (E : Finset α) (g : α → β) :
    Fintype.card (RestrictedExtensions E g) =
      Fintype.card β ^ (Fintype.card α - E.card) := by
  rw [Fintype.card_congr (restrictedExtensionsEquiv E g)]
  simp

/-- A uniform random function agrees with prescribed values on `E` with
probability `|β| ^ (-|E|)`. -/
lemma expect_indicator_agreesOn {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [Nonempty β]
    (E : Finset α) (g : α → β) :
    (𝔼 f : α → β, indicator (AgreesOn E g f)) =
      1 / (Fintype.card β : ℚ) ^ E.card := by
  classical
  let : Fintype {f : α → β // AgreesOn E g f} :=
    restrictedExtensionsFintype E g
  rw [Fintype.expect_eq_sum_div_card]
  rw [sum_indicator_eq_card_subtype (fun f : α → β ↦ AgreesOn E g f)]
  change (Fintype.card (RestrictedExtensions E g) : ℚ) /
      (Fintype.card (α → β) : ℚ) = _
  rw [card_restrictedExtensions E g]
  simp only [Fintype.card_fun, Nat.cast_pow]
  have hβ : (Fintype.card β : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  apply (div_eq_div_iff (pow_ne_zero _ hβ) (pow_ne_zero _ hβ)).2
  rw [one_mul, ← pow_add, Nat.sub_add_cancel E.card_le_univ]

/-! ## Exact probabilities for fair Boolean colourings -/

/-- The event that a colouring is constant on `E`. -/
def IsMonochromatic {α : Type*} [DecidableEq α]
    (E : Finset α) (χ : α → Bool) : Prop :=
  ∃ b : Bool, ∀ x ∈ E, χ x = b

instance isMonochromaticDecidable {α : Type*} [DecidableEq α]
    (E : Finset α) (χ : α → Bool) : Decidable (IsMonochromatic E χ) := by
  unfold IsMonochromatic
  infer_instance

/-- Colourings which give one specified colour to all vertices in `E`. -/
def ConstantColorings {α : Type*} [Fintype α] [DecidableEq α]
    (E : Finset α) (b : Bool) :=
  {χ : α → Bool // ∀ x ∈ E, χ x = b}

/-- A colouring fixed on `E` is freely specified on the complement of `E`. -/
noncomputable def constantColoringsEquiv
    {α : Type*} [Fintype α] [DecidableEq α]
    (E : Finset α) (b : Bool) :
    ConstantColorings E b ≃ ((x : ↥((Finset.univ : Finset α) \ E)) → Bool) where
  toFun χ x := χ.1 x
  invFun f := ⟨fun x ↦ if hx : x ∈ E then b else f ⟨x, by simp [hx]⟩, by
    intro x hx
    simp [hx]⟩
  left_inv χ := by
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ E
    · simp [hx, χ.2 x hx]
    · simp [hx]
  right_inv f := by
    funext x
    have hx : (x : α) ∉ E := by
      have hmem : (x : α) ∈ (Finset.univ : Finset α) \ E := x.2
      exact (Finset.mem_sdiff.mp hmem).2
    simp [hx]

noncomputable instance constantColoringsFintype
    {α : Type*} [Fintype α] [DecidableEq α]
    (E : Finset α) (b : Bool) :
    Fintype (ConstantColorings E b) :=
  Fintype.ofEquiv ((x : ↥((Finset.univ : Finset α) \ E)) → Bool)
    (constantColoringsEquiv E b).symm

lemma card_constantColorings
    {α : Type*} [Fintype α] [DecidableEq α]
    (E : Finset α) (b : Bool) :
    Fintype.card (ConstantColorings E b) =
      2 ^ (Fintype.card α - E.card) := by
  rw [Fintype.card_congr (constantColoringsEquiv E b)]
  simp

/-- A monochromatic colouring with its colour recorded. -/
def MonochromaticWitness {α : Type*} [Fintype α] [DecidableEq α]
    (E : Finset α) :=
  Σ b : Bool, ConstantColorings E b

noncomputable instance monochromaticWitnessFintype
    {α : Type*} [Fintype α] [DecidableEq α] (E : Finset α) :
    Fintype (MonochromaticWitness E) := by
  classical
  unfold MonochromaticWitness
  infer_instance

lemma card_monochromaticWitness
    {α : Type*} [Fintype α] [DecidableEq α]
    (E : Finset α) :
    Fintype.card (MonochromaticWitness E) =
      2 ^ (Fintype.card α - E.card + 1) := by
  simp only [MonochromaticWitness, Fintype.card_sigma, card_constantColorings]
  norm_num [pow_succ, Nat.mul_comm]

/-- On a nonempty edge, the monochromatic colour is unique. -/
noncomputable def monochromaticWitnessEquiv
    {α : Type*} [Fintype α] [DecidableEq α]
    (E : Finset α) (hE : E.Nonempty) :
    MonochromaticWitness E ≃ {χ : α → Bool // IsMonochromatic E χ} := by
  classical
  let x₀ : α := hE.choose
  have hx₀ : x₀ ∈ E := hE.choose_spec
  refine
    { toFun := fun w ↦ ⟨w.2.1, ⟨w.1, w.2.2⟩⟩
      invFun := fun χ ↦ ⟨χ.1 x₀, ⟨χ.1, ?_⟩⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro x hx
    obtain ⟨b, hb⟩ := χ.2
    exact (hb x hx).trans (hb x₀ hx₀).symm
  · rintro ⟨b, χ⟩
    have hb : χ.1 x₀ = b := χ.2 x₀ hx₀
    refine Sigma.ext hb ?_
    refine (Subtype.heq_iff_coe_eq ?_).2 rfl
    intro f
    simp only [hb]
  · intro χ
    apply Subtype.ext
    rfl

lemma card_monochromaticColorings
    {α : Type*} [Fintype α] [DecidableEq α]
    (E : Finset α) (hE : E.Nonempty) :
    Fintype.card {χ : α → Bool // IsMonochromatic E χ} =
      2 ^ (Fintype.card α - E.card + 1) := by
  rw [← Fintype.card_congr (monochromaticWitnessEquiv E hE)]
  exact card_monochromaticWitness E

/-- A fixed nonempty set of vertices is monochromatic under a fair Boolean
colouring with probability exactly `2 / 2 ^ E.card`, equivalently
`2 ^ (1 - E.card)` with an integer exponent. -/
lemma expect_indicator_isMonochromatic
    {α : Type*} [Fintype α] [DecidableEq α]
    (E : Finset α) (hE : E.Nonempty) :
    (𝔼 χ : α → Bool, indicator (IsMonochromatic E χ)) =
      2 / (2 : ℚ) ^ E.card := by
  classical
  rw [Fintype.expect_eq_sum_div_card]
  rw [sum_indicator_eq_card_subtype
    (fun χ : α → Bool ↦ IsMonochromatic E χ)]
  rw [card_monochromaticColorings E hE]
  simp only [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  apply (div_eq_div_iff (by positivity) (by positivity)).2
  rw [← pow_add, ← pow_succ']
  congr 1
  have hle := E.card_le_univ
  omega

end FiniteExpect

/-! ### Upstream module `ErdosProblems/Erdos1027/DGKPriorities.lean` -/

section
/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex, Boris Alexeev
-/

/-!
# A finite priority space for the DGK recolouring argument

The continuous presentation of the Duraj--Gutowski--Kozik argument gives every
vertex an independent fair initial colour and an independent uniform priority
in `[0,1]`.  This file replaces that space by a genuinely finite one.  A label
is a pair in `Bool × Fin N`, and an outcome assigns one label independently to
every vertex.

If an edge has size `j`, we require `j ∣ N`.  Its high interval consists of
the final `d * (N / j)` priority values.  It consequently has density exactly
`d / j`; the complementary low interval has density `1 - d / j`.  The main
count proves, on the common global sample space, the exact analogue

`Pr(edge is initially monochromatic and all its priorities are low)
  = 2^(1-j) * (1-d/j)^j`.

Priorities can tie in `Fin N`.  For algorithms which require a total order we
order the pair `(priority value, vertex)`, so the given linear order on the
vertices supplies a deterministic tie-break.
-/

open scoped BigOperators

namespace DGKPriorities

open _root_.Finset
open Erdos1027.FiniteExpect

/-- One independent initial colour and finite priority for each vertex. -/
abbrev Outcome (V : Type*) (N : ℕ) := V → Bool × Fin N

/-- The initial Boolean colour of a vertex. -/
def colour {V : Type*} {N : ℕ} (w : Outcome V N) (v : V) : Bool :=
  (w v).1

/-- The finite priority of a vertex. -/
def priority {V : Type*} {N : ℕ} (w : Outcome V N) (v : V) : Fin N :=
  (w v).2

/-- Number of priority values in the high interval for parameters `d,j`. -/
def highCount (N d j : ℕ) : ℕ := d * (N / j)

/-- The first value in the final (high) priority interval. -/
def cutoff (N d j : ℕ) : ℕ := N - highCount N d j

/-- A priority is low when it lies strictly below the cutoff. -/
def IsLow (N d j : ℕ) (p : Fin N) : Prop :=
  p.val < cutoff N d j

/-- A priority is high when it lies in the final interval. -/
def IsHigh (N d j : ℕ) (p : Fin N) : Prop :=
  cutoff N d j ≤ p.val

instance (N d j : ℕ) (p : Fin N) : Decidable (IsLow N d j p) := by
  unfold IsLow
  infer_instance

instance (N d j : ℕ) (p : Fin N) : Decidable (IsHigh N d j p) := by
  unfold IsHigh
  infer_instance

/-- The low priority interval as a finset. -/
def lowValues (N d j : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (IsLow N d j)

/-- The high priority interval as a finset. -/
def highValues (N d j : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (IsHigh N d j)

lemma highCount_le (N d j : ℕ) (hdj : d ≤ j) : highCount N d j ≤ N := by
  unfold highCount
  by_cases hj : j = 0
  · subst j
    simp
  · calc
      d * (N / j) ≤ j * (N / j) := Nat.mul_le_mul_right _ hdj
      _ ≤ N := Nat.mul_div_le N j

lemma cutoff_le (N d j : ℕ) : cutoff N d j ≤ N := by
  simp [cutoff]

@[simp] lemma card_lowValues (N d j : ℕ) :
    (lowValues N d j).card = cutoff N d j := by
  change ((Finset.univ : Finset (Fin N)).filter
    (fun p ↦ p.val < cutoff N d j)).card = cutoff N d j
  rw [Fin.card_filter_val_lt]
  exact Nat.min_eq_right (cutoff_le N d j)

@[simp] lemma card_highValues (N d j : ℕ) (hdj : d ≤ j) :
    (highValues N d j).card = highCount N d j := by
  have hcompl : highValues N d j = (lowValues N d j)ᶜ := by
    ext p
    simp [highValues, lowValues, IsHigh, IsLow]
  rw [hcompl, card_compl, card_lowValues]
  simpa [cutoff] using Nat.sub_sub_self (highCount_le N d j hdj)

lemma not_low_iff_high {N d j : ℕ} (p : Fin N) : ¬ IsLow N d j p ↔ IsHigh N d j p := by
  simp [IsLow, IsHigh]

/-! ## Deterministic tie-breaking -/

/-! ## A reusable exact cylinder count -/

/-- A finite sum of rational indicators is the cardinality of the
corresponding filter.  Keeping the decidability instance as an explicit type
class parameter avoids any dependence on which proposition decider is in
scope at a use site. -/
lemma sum_indicator_eq_card_filter {A : Type*} [Fintype A]
    (P : A → Prop) [DecidablePred P] :
    (∑ x : A, indicator (P x)) = ((Finset.univ.filter P).card : ℚ) := by
  classical
  induction (Finset.univ : Finset A) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      by_cases h : P a
      · simp only [Finset.sum_insert ha, indicator_of_true h, ih]
        have hfilter : (insert a s).filter P = insert a (s.filter P) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hx | hx, hPx⟩
            · exact Or.inl hx
            · exact Or.inr ⟨hx, hPx⟩
          · rintro (hx | ⟨hxs, hPx⟩)
            · subst x
              exact ⟨Or.inl rfl, h⟩
            · exact ⟨Or.inr hxs, hPx⟩
        have hnot : a ∉ s.filter P := by
          exact fun ha' ↦ ha (Finset.mem_filter.1 ha').1
        rw [hfilter, Finset.card_insert_of_notMem hnot]
        rw [Nat.cast_add, Nat.cast_one]
        exact add_comm (1 : ℚ) _
      · simp only [Finset.sum_insert ha, indicator_of_false h, zero_add, ih]
        have hfilter : (insert a s).filter P = s.filter P := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hx | hx, hPx⟩
            · subst x
              exact False.elim (h hPx)
            · exact ⟨hx, hPx⟩
          · rintro ⟨hxs, hPx⟩
            exact ⟨Or.inr hxs, hPx⟩
        rw [hfilter]

/-- On a uniform product space, requiring the coordinates in `s` to lie in
`t` has probability `(card t / card A) ^ card s`.  The assertion is stated as
an exact rational expectation, and importantly `s` may be a proper subset of
the global vertex type `V`. -/
lemma expect_indicator_all_mem {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [Nonempty A] (s : Finset V) (t : Finset A) :
    (𝔼 w : V → A, indicator (∀ v ∈ s, w v ∈ t)) =
      ((t.card : ℚ) / Fintype.card A) ^ s.card := by
  classical
  rw [Fintype.expect_eq_sum_div_card]
  have hfilter :
      (Finset.univ.filter fun w : V → A ↦ ∀ v ∈ s, w v ∈ t) =
        Fintype.piFinset (fun v ↦ if v ∈ s then t else Finset.univ) := by
    ext w
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hw v
      by_cases hv : v ∈ s
      · simp [hv, hw v hv]
      · simp [hv]
    · intro hw v hv
      simpa [hv] using hw v
  have hsum :
      (∑ w : V → A, indicator (∀ v ∈ s, w v ∈ t)) =
        ((Fintype.piFinset (fun v ↦ if v ∈ s then t else Finset.univ)).card : ℚ) := by
    rw [← hfilter]
    exact sum_indicator_eq_card_filter (fun w : V → A ↦ ∀ v ∈ s, w v ∈ t)
  rw [hsum, Fintype.card_piFinset]
  simp only [Nat.cast_prod, apply_ite Finset.card, card_univ, Fintype.card_fun]
  rw [show ((∏ v : V, (if v ∈ s then t.card else Fintype.card A : ℕ)) : ℚ) =
      ∏ v : V, (if v ∈ s then (t.card : ℚ) else Fintype.card A) by norm_cast]
  rw [show ((Fintype.card A ^ Fintype.card V : ℕ) : ℚ) =
      ∏ _v : V, (Fintype.card A : ℚ) by simp]
  rw [← Finset.prod_div_distrib]
  simp only [ite_div, div_self (by exact_mod_cast Fintype.card_ne_zero :
    (Fintype.card A : ℚ) ≠ 0)]
  rw [Fintype.prod_ite_mem]
  exact Finset.prod_const ((t.card : ℚ) / Fintype.card A)

/-! ## Exact high and low probabilities -/

/-! ## Initially monochromatic low-priority edges -/

/-- A fixed edge is initially monochromatic in the colour `b`. -/
def Monochromatic {V : Type*} {N : ℕ} (w : Outcome V N)
    (e : Finset V) (b : Bool) : Prop :=
  ∀ v ∈ e, colour w v = b

/-- A fixed edge is initially monochromatic, in either colour. -/
def InitiallyMonochromatic {V : Type*} {N : ℕ} (w : Outcome V N)
    (e : Finset V) : Prop :=
  ∃ b : Bool, Monochromatic w e b

/-- Every priority on the edge lies below its `d/j` high interval. -/
def AllLow {V : Type*} {N : ℕ} (d j : ℕ) (w : Outcome V N)
    (e : Finset V) : Prop :=
  ∀ v ∈ e, IsLow N d j (priority w v)

/-- The allowed label set for one prescribed monochromatic colour. -/
def lowLabels (N d j : ℕ) (b : Bool) : Finset (Bool × Fin N) :=
  {b} ×ˢ lowValues N d j

@[simp] lemma card_lowLabels (N d j : ℕ) (b : Bool) :
    (lowLabels N d j b).card = cutoff N d j := by
  simp [lowLabels]

lemma monochromatic_and_allLow_iff_all_mem {V : Type*} {N d j : ℕ}
    (w : Outcome V N) (e : Finset V) (b : Bool) :
    Monochromatic w e b ∧ AllLow d j w e ↔
      ∀ v ∈ e, w v ∈ lowLabels N d j b := by
  constructor
  · rintro ⟨hmono, hlow⟩ v hv
    change w v ∈ ({b} : Finset Bool) ×ˢ lowValues N d j
    apply Finset.mem_product.2
    refine ⟨?_, ?_⟩
    · simpa [colour] using hmono v hv
    · apply Finset.mem_filter.2
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [priority] using hlow v hv
  · intro hall
    constructor
    · intro v hv
      have hmem := hall v hv
      change w v ∈ ({b} : Finset Bool) ×ˢ lowValues N d j at hmem
      have h := Finset.mem_product.1 hmem
      simpa [colour] using h.1
    · intro v hv
      have hmem := hall v hv
      change w v ∈ ({b} : Finset Bool) ×ˢ lowValues N d j at hmem
      have h := Finset.mem_product.1 hmem
      have hp := (Finset.mem_filter.1 h.2).2
      simpa [priority] using hp

/-- Exact probability for one prescribed colour. -/
theorem expect_indicator_monochromatic_and_allLow {V : Type*} [Fintype V]
    [DecidableEq V] {N d j : ℕ} (hN : 0 < N) (hdj : d ≤ j) (hdiv : j ∣ N)
    (e : Finset V) (hecard : e.card = j) (b : Bool) :
    (𝔼 w : Outcome V N, indicator (Monochromatic w e b ∧ AllLow d j w e)) =
      ((1 : ℚ) / 2 * (1 - (d : ℚ) / j)) ^ j := by
  classical
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  rw [show (𝔼 w : Outcome V N, indicator (Monochromatic w e b ∧ AllLow d j w e)) =
      (𝔼 w : Outcome V N, indicator (∀ v ∈ e, w v ∈ lowLabels N d j b)) by
        apply Finset.expect_congr rfl
        intro w _
        rw [monochromatic_and_allLow_iff_all_mem]]
  rw [expect_indicator_all_mem, card_lowLabels, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin, hecard]
  have hj : 0 < j := Nat.pos_of_dvd_of_pos hdiv hN
  have hhigh := highCount_le N d j hdj
  rw [cutoff, Nat.cast_sub hhigh, highCount, Nat.cast_mul, Nat.cast_div_charZero hdiv]
  congr 1
  field_simp [show (N : ℚ) ≠ 0 by exact_mod_cast hN.ne',
    show (j : ℚ) ≠ 0 by exact_mod_cast hj.ne']
  push_cast
  ring

/-- Exact DGK edge probability on the common global finite sample space. -/
theorem expect_indicator_initiallyMonochromatic_and_allLow
    {V : Type*} [Fintype V] [DecidableEq V]
    {N d j : ℕ} (hN : 0 < N) (hdj : d ≤ j) (hdiv : j ∣ N)
    (e : Finset V) (hecard : e.card = j) (he : e.Nonempty) :
    (𝔼 w : Outcome V N,
        indicator (InitiallyMonochromatic w e ∧ AllLow d j w e)) =
      (2 : ℚ) ^ (1 - (j : ℤ)) * (1 - (d : ℚ) / j) ^ j := by
  classical
  have hpoint : ∀ w : Outcome V N,
      indicator (InitiallyMonochromatic w e ∧ AllLow d j w e) =
        indicator (Monochromatic w e false ∧ AllLow d j w e) +
          indicator (Monochromatic w e true ∧ AllLow d j w e) := by
    intro w
    let P : Bool → Prop := fun b ↦ Monochromatic w e b ∧ AllLow d j w e
    have hdisjoint : ¬ (P false ∧ P true) := by
      rintro ⟨hfalse, htrue⟩
      obtain ⟨v, hv⟩ := he
      have h0 := hfalse.1 v hv
      have h1 := htrue.1 v hv
      simp_all
    have horiginal :
        InitiallyMonochromatic w e ∧ AllLow d j w e ↔ P false ∨ P true := by
      constructor
      · rintro ⟨⟨b, hb⟩, hlow⟩
        cases b
        · exact Or.inl ⟨hb, hlow⟩
        · exact Or.inr ⟨hb, hlow⟩
      · rintro (h | h)
        · exact ⟨⟨false, h.1⟩, h.2⟩
        · exact ⟨⟨true, h.1⟩, h.2⟩
    rw [show indicator (InitiallyMonochromatic w e ∧ AllLow d j w e) =
        indicator (P false ∨ P true) by rw [propext horiginal]]
    change indicator (P false ∨ P true) = indicator (P false) + indicator (P true)
    by_cases h0 : P false <;> by_cases h1 : P true <;>
      simp [indicator, h0, h1] at hdisjoint ⊢
  simp_rw [hpoint]
  rw [Finset.expect_add_distrib,
    expect_indicator_monochromatic_and_allLow hN hdj hdiv e hecard false,
    expect_indicator_monochromatic_and_allLow hN hdj hdiv e hecard true]
  let x : ℚ := 1 - (d : ℚ) / j
  change ((1 : ℚ) / 2 * x) ^ j + ((1 : ℚ) / 2 * x) ^ j =
    (2 : ℚ) ^ (1 - (j : ℤ)) * x ^ j
  rw [← two_mul]
  rw [mul_pow, zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one, zpow_natCast]
  rw [div_pow, one_pow]
  ring

end DGKPriorities

end

/-! ### Upstream module `ErdosProblems/Erdos1027/DGKOutcome.lean` -/

/-!
# Deterministic outcomes for the finite DGK experiment

This file joins the finite colour--priority outcomes of `DGKPriorities` to
the abstract greedy kernel of `GreedyCore`.  For a hypergraph with no empty
edge, every outcome determines a (noncomputably chosen) flip set.  The
certificate returned by `GreedyCore.exists_flipSet` records both that every
initially monochromatic edge is hit and that every flipped vertex has a
private reason edge on which it has maximum lexicographic priority.

The last theorem is the structural input to the fixed-edge estimate.  If an
edge finishes in colour `b`, then each vertex whose initial colour is
opposite to `b` has a reason edge meeting the final edge only at that vertex.
On the event that there is no light initially monochromatic edge, the reason
vertex lies in the high priority interval belonging to the size of its
reason edge.
-/

namespace DGKOutcome

abbrev Hypergraph (V : Type*) [DecidableEq V] := Finset (Finset V)

/-! ## The common finite sample space -/

/-- One independently chosen colour--priority label. -/
abbrev Label (N : ℕ) := Bool × Fin N

/-- A label at every vertex. -/
abbrev Outcome (V : Type*) (N : ℕ) := V → Label N

/-- The initial colour coordinate of an outcome. -/
abbrev initial {V : Type*} {N : ℕ} (w : Outcome V N) : V → Bool :=
  DGKPriorities.colour w

/-- The finite priority coordinate, regarded as a natural number for the
lexicographic order used by `GreedyCore`. -/
def priorityNat {V : Type*} {N : ℕ} (w : Outcome V N) (v : V) : ℕ :=
  (DGKPriorities.priority w v).val

/-- The product of all edge sizes is a common denominator for the priority
windows `d / |E|`. -/
def commonDenominator {V : Type*} [DecidableEq V] (H : Hypergraph V) : ℕ :=
  ∏ E ∈ H, E.card

lemma commonDenominator_pos {V : Type*} [DecidableEq V]
    {H : Hypergraph V} (hne : ∀ E ∈ H, E.Nonempty) :
    0 < commonDenominator H := by
  unfold commonDenominator
  apply Finset.prod_pos
  intro E hE
  exact Finset.card_pos.mpr (hne E hE)

lemma card_dvd_commonDenominator {V : Type*} [DecidableEq V]
    {H : Hypergraph V} {E : Finset V} (hE : E ∈ H) :
    E.card ∣ commonDenominator H := by
  unfold commonDenominator
  exact Finset.dvd_prod_of_mem (fun F : Finset V ↦ F.card) hE

/-! ## Matching the two formulations of initial monochromaticity -/

lemma initiallyMonochromatic_iff_greedy {V : Type*} [DecidableEq V]
    {N : ℕ} (w : Outcome V N) (E : Finset V) :
    DGKPriorities.InitiallyMonochromatic w E ↔
      GreedyCore.InitiallyMonochromatic (initial w) E := by
  constructor
  · rintro ⟨b, hb⟩ x hx y hy
    exact (hb x hx).trans (hb y hy).symm
  · intro h
    by_cases hE : E.Nonempty
    · obtain ⟨v, hv⟩ := hE
      exact ⟨initial w v, fun x hx ↦ h x hx v hv⟩
    · refine ⟨false, ?_⟩
      intro x hx
      exact (hE ⟨x, hx⟩).elim

/-! ## The chosen greedy flip set -/

/-- The certificate supplied by the abstract greedy kernel. -/
def Certificate {V : Type*} [LinearOrder V] {N : ℕ}
    (H : Hypergraph V) (w : Outcome V N) (S : Finset V) : Prop :=
  (∀ v ∈ S, ∃ E ∈ H,
      GreedyCore.InitiallyMonochromatic (initial w) E ∧
      GreedyCore.IsKeyMaximum (priorityNat w) E v ∧
      E ∩ S = {v}) ∧
    (∀ E ∈ H, GreedyCore.InitiallyMonochromatic (initial w) E →
      (E ∩ S).Nonempty)

private theorem exists_certifiedFlipSet
    {V : Type*} [LinearOrder V] {N : ℕ}
    (H : Hypergraph V) (w : Outcome V N)
    (hne : ∀ E ∈ H, E.Nonempty) :
    ∃ S : Finset V, Certificate H w S := by
  simpa only [Certificate] using
    (GreedyCore.exists_flipSet H (initial w) (priorityNat w)
      (fun E hEH _hmono ↦ hne E hEH))

/-- The flip set attached to an outcome.  Only the existence and certificate
matter; choosing a canonical implementation is unnecessary for the counting
argument. -/
noncomputable def flipSet {V : Type*} [LinearOrder V] {N : ℕ}
    (H : Hypergraph V) (w : Outcome V N)
    (hne : ∀ E ∈ H, E.Nonempty) : Finset V :=
  Classical.choose (exists_certifiedFlipSet H w hne)

theorem flipSet_certificate {V : Type*} [LinearOrder V] {N : ℕ}
    (H : Hypergraph V) (w : Outcome V N)
    (hne : ∀ E ∈ H, E.Nonempty) :
    Certificate H w (flipSet H w hne) :=
  Classical.choose_spec (exists_certifiedFlipSet H w hne)

/-- Flip precisely the vertices in the chosen set. -/
noncomputable def finalColour {V : Type*} [LinearOrder V] {N : ℕ}
    (H : Hypergraph V) (w : Outcome V N)
    (hne : ∀ E ∈ H, E.Nonempty) (v : V) : Bool :=
  if v ∈ flipSet H w hne then !(initial w v) else initial w v

@[simp] lemma finalColour_eq_not_initial_of_mem
    {V : Type*} [LinearOrder V] {N : ℕ}
    (H : Hypergraph V) (w : Outcome V N)
    (hne : ∀ E ∈ H, E.Nonempty) {v : V}
    (hv : v ∈ flipSet H w hne) :
    finalColour H w hne v = !(initial w v) := by
  simp [finalColour, hv]

@[simp] lemma finalColour_eq_initial_of_not_mem
    {V : Type*} [LinearOrder V] {N : ℕ}
    (H : Hypergraph V) (w : Outcome V N)
    (hne : ∀ E ∈ H, E.Nonempty) {v : V}
    (hv : v ∉ flipSet H w hne) :
    finalColour H w hne v = initial w v := by
  simp [finalColour, hv]

theorem initiallyMonochromatic_inter_flipSet_nonempty
    {V : Type*} [LinearOrder V] {N : ℕ}
    {H : Hypergraph V} {w : Outcome V N}
    (hne : ∀ E ∈ H, E.Nonempty) {E : Finset V}
    (hEH : E ∈ H) (hmono : DGKPriorities.InitiallyMonochromatic w E) :
    (E ∩ flipSet H w hne).Nonempty := by
  exact (flipSet_certificate H w hne).2 E hEH
    ((initiallyMonochromatic_iff_greedy w E).mp hmono)

/-- An initially monochromatic edge does not finish in the same colour in
which it started.  It may finish monochromatic in the opposite colour; those
are exactly the bad final edges controlled by the fixed-edge estimate. -/
theorem initiallyMonochromatic_not_finish_initialColour
    {V : Type*} [LinearOrder V] {N : ℕ}
    {H : Hypergraph V} {w : Outcome V N}
    (hne : ∀ E ∈ H, E.Nonempty) {E : Finset V} {b : Bool}
    (hEH : E ∈ H) (hinitial : ∀ v ∈ E, initial w v = b) :
    ¬(∀ v ∈ E, finalColour H w hne v = b) := by
  intro hfinal
  have hmono : DGKPriorities.InitiallyMonochromatic w E := ⟨b, hinitial⟩
  obtain ⟨v, hv⟩ :=
    initiallyMonochromatic_inter_flipSet_nonempty hne hEH hmono
  have hvE : v ∈ E := (Finset.mem_inter.mp hv).1
  have hvS : v ∈ flipSet H w hne := (Finset.mem_inter.mp hv).2
  apply Bool.not_ne_self b
  calc
    (!b) = (!(initial w v)) :=
      congrArg (fun c : Bool ↦ !c) (hinitial v hvE).symm
    _ = finalColour H w hne v :=
      (finalColour_eq_not_initial_of_mem H w hne hvS).symm
    _ = b := hfinal v hvE

/-! ## Threat edges on the no-light event -/

/-- No initially monochromatic edge is entirely below its high priority
window. -/
def NoLight {V : Type*} [DecidableEq V] {N : ℕ}
    (H : Hypergraph V) (w : Outcome V N) (d : ℕ) : Prop :=
  ∀ E ∈ H, DGKPriorities.InitiallyMonochromatic w E →
    ∃ v ∈ E,
      DGKPriorities.IsHigh N d E.card (DGKPriorities.priority w v)

lemma high_of_priority_le {N d j : ℕ} {p q : Fin N}
    (hpq : p.val ≤ q.val) (hp : DGKPriorities.IsHigh N d j p) :
    DGKPriorities.IsHigh N d j q := by
  unfold DGKPriorities.IsHigh at *
  omega

lemma keyMaximum_priorityNat
    {V : Type*} [LinearOrder V] {N : ℕ} {w : Outcome V N}
    {E : Finset V} {v u : V}
    (hmax : GreedyCore.IsKeyMaximum (priorityNat w) E v)
    (huE : u ∈ E) :
    (DGKPriorities.priority w u).val ≤
      (DGKPriorities.priority w v).val := by
  have hkey := hmax.2 u huE
  have hfst := Prod.Lex.monotone_fst _ _ hkey
  simpa [GreedyCore.key, priorityNat] using hfst

lemma keyMaximum_isHigh_of_noLight
    {V : Type*} [LinearOrder V] {N d : ℕ}
    {H : Hypergraph V} {w : Outcome V N} (hNoLight : NoLight H w d)
    {F : Finset V} {v : V} (hFH : F ∈ H)
    (hFmono : DGKPriorities.InitiallyMonochromatic w F)
    (hmax : GreedyCore.IsKeyMaximum (priorityNat w) F v) :
    DGKPriorities.IsHigh N d F.card (DGKPriorities.priority w v) := by
  obtain ⟨u, huF, huHigh⟩ := hNoLight F hFH hFmono
  exact high_of_priority_le (keyMaximum_priorityNat hmax huF) huHigh

lemma reasonEdge_inter_finalMono_eq_singleton
    {V : Type*} [LinearOrder V] {N : ℕ}
    {H : Hypergraph V} {w : Outcome V N}
    (hne : ∀ E ∈ H, E.Nonempty)
    {E F : Finset V} {v : V} {b : Bool}
    (hfinal : ∀ x ∈ E, finalColour H w hne x = b)
    (hvE : v ∈ E) (hvopp : initial w v ≠ b)
    (hFmono : GreedyCore.InitiallyMonochromatic (initial w) F)
    (hmax : GreedyCore.IsKeyMaximum (priorityNat w) F v)
    (hFflip : F ∩ flipSet H w hne = {v}) :
    F ∩ E = {v} := by
  apply Finset.Subset.antisymm
  · intro u hu
    have huF : u ∈ F := (Finset.mem_inter.mp hu).1
    have huE : u ∈ E := (Finset.mem_inter.mp hu).2
    by_contra huv
    have huS : u ∉ flipSet H w hne := by
      intro huS
      have : u ∈ ({v} : Finset V) := by
        rw [← hFflip]
        exact Finset.mem_inter.mpr ⟨huF, huS⟩
      exact huv (by simpa using this)
    have huvcolour : initial w u = initial w v :=
      hFmono u huF v hmax.1
    have huinitial : initial w u = b :=
      (finalColour_eq_initial_of_not_mem H w hne huS).symm.trans
        (hfinal u huE)
    exact hvopp (huvcolour.symm.trans huinitial)
  · intro u hu
    have huv : u = v := by simpa using hu
    subst u
    exact Finset.mem_inter.mpr ⟨hmax.1, hvE⟩

/-- Every opposite-initial vertex of a final monochromatic edge has a private
high-priority threat edge. -/
theorem opposite_vertex_has_high_threat
    {V : Type*} [LinearOrder V] {N d : ℕ}
    {H : Hypergraph V} {w : Outcome V N}
    (hne : ∀ E ∈ H, E.Nonempty) (hNoLight : NoLight H w d)
    {E : Finset V} {b : Bool} {v : V}
    (hfinal : ∀ x ∈ E, finalColour H w hne x = b)
    (hvE : v ∈ E) (hvopp : initial w v ≠ b) :
    v ∈ flipSet H w hne ∧
      ∃ F ∈ H,
        DGKPriorities.InitiallyMonochromatic w F ∧
        (∀ x ∈ F, initial w x = !b) ∧
        GreedyCore.IsKeyMaximum (priorityNat w) F v ∧
        F ∩ flipSet H w hne = {v} ∧
        F ∩ E = {v} ∧
        DGKPriorities.IsHigh N d F.card (DGKPriorities.priority w v) := by
  have hvS : v ∈ flipSet H w hne := by
    by_contra hvS
    exact hvopp ((finalColour_eq_initial_of_not_mem H w hne hvS).symm.trans
      (hfinal v hvE))
  refine ⟨hvS, ?_⟩
  obtain ⟨F, hFH, hFmono, hmax, hFflip⟩ :=
    (flipSet_certificate H w hne).1 v hvS
  have hFmono' : DGKPriorities.InitiallyMonochromatic w F :=
    (initiallyMonochromatic_iff_greedy w F).mpr hFmono
  have hvnot : initial w v = !b := Bool.eq_not_of_ne hvopp
  have hFopp : ∀ x ∈ F, initial w x = !b := by
    intro x hx
    exact (hFmono x hx v hmax.1).trans hvnot
  have hFE : F ∩ E = {v} :=
    reasonEdge_inter_finalMono_eq_singleton hne hfinal hvE hvopp
      hFmono hmax hFflip
  have hvHigh :
      DGKPriorities.IsHigh N d F.card (DGKPriorities.priority w v) :=
    keyMaximum_isHigh_of_noLight hNoLight hFH hFmono' hmax
  exact ⟨F, hFH, hFmono', hFopp, hmax, hFflip, hFE, hvHigh⟩

end DGKOutcome

/-! ### Upstream module `ErdosProblems/Erdos1027/DGKWeight.lean` -/

/-!
# Dyadic-weight bridges for the DGK argument

The decision-tree part of the proof uses the integral numerator
`Tree.scaledWeight n H`.  The probabilistic argument naturally uses
`\sum E \in H, 2 ^ (-|E|)`.  Importantly, the bridge below is an inequality
and therefore does not require the edges to have cardinality at most `n`:
when `n < |E|`, the truncated natural subtraction in `scaledWeight` merely
replaces the Boolean-weight summand by a larger one.
-/

namespace DGKWeight

abbrev Hypergraph (α : Type*) := Tree.Hypergraph α

/-- The usual Boolean weight, with exact rational values. -/
def booleanWeightQ {α : Type*} [DecidableEq α] (H : Hypergraph α) : ℚ :=
  ∑ E ∈ H, (2 : ℚ) ^ (-(E.card : ℤ))

/-- The usual Boolean weight, regarded as a real number. -/
noncomputable def booleanWeightR {α : Type*} [DecidableEq α] (H : Hypergraph α) : ℝ :=
  ∑ E ∈ H, (2 : ℝ) ^ (-(E.card : ℤ))

/-- The doubled weight `q(H) = \sum_E 2^(1-|E|)` used by DGK. -/
def qWeightQ {α : Type*} [DecidableEq α] (H : Hypergraph α) : ℚ :=
  2 * booleanWeightQ H

/-- The real-valued version of the doubled DGK weight. -/
noncomputable def qWeightR {α : Type*} [DecidableEq α] (H : Hypergraph α) : ℝ :=
  2 * booleanWeightR H

/-- A Boolean-weight summand is bounded by its truncated common-denominator
counterpart.  This is the key fact that removes any `E.card ≤ n` hypothesis. -/
lemma booleanTermQ_le_scaledTerm (n k : ℕ) :
    (2 : ℚ) ^ (-(k : ℤ)) ≤
      ((2 ^ (n - k) : ℕ) : ℚ) / (2 : ℚ) ^ n := by
  rw [zpow_neg, zpow_natCast]
  by_cases hk : k ≤ n
  · rw [show ((2 ^ (n - k) : ℕ) : ℚ) = (2 : ℚ) ^ (n - k) by norm_cast]
    have hpow : (2 : ℚ) ^ n = (2 : ℚ) ^ (n - k) * (2 : ℚ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk]
    rw [hpow]
    apply le_of_eq
    field_simp
  · have hnk : n ≤ k := Nat.le_of_lt (Nat.lt_of_not_ge hk)
    rw [Nat.sub_eq_zero_of_le hnk]
    norm_num only [pow_zero, Nat.cast_one, one_div]
    simpa only [one_div] using
      (one_div_le_one_div_of_le (by positivity : (0 : ℚ) < (2 : ℚ) ^ n)
        (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hnk))

/-- Real analogue of `booleanTermQ_le_scaledTerm`. -/
lemma booleanTermR_le_scaledTerm (n k : ℕ) :
    (2 : ℝ) ^ (-(k : ℤ)) ≤
      ((2 ^ (n - k) : ℕ) : ℝ) / (2 : ℝ) ^ n := by
  rw [zpow_neg, zpow_natCast]
  by_cases hk : k ≤ n
  · rw [show ((2 ^ (n - k) : ℕ) : ℝ) = (2 : ℝ) ^ (n - k) by norm_cast]
    have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - k) * (2 : ℝ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk]
    rw [hpow]
    apply le_of_eq
    field_simp
  · have hnk : n ≤ k := Nat.le_of_lt (Nat.lt_of_not_ge hk)
    rw [Nat.sub_eq_zero_of_le hnk]
    norm_num only [pow_zero, Nat.cast_one, one_div]
    simpa only [one_div] using
      (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hnk))

/-- The rational Boolean weight is at most the normalized integral weight,
without any upper bound on edge sizes. -/
lemma booleanWeightQ_le_scaledWeight_div {α : Type*} [DecidableEq α]
    (n : ℕ) (H : Hypergraph α) :
    booleanWeightQ H ≤ (Tree.scaledWeight n H : ℚ) / (2 : ℚ) ^ n := by
  rw [booleanWeightQ, Tree.scaledWeight, Nat.cast_sum, Finset.sum_div]
  exact Finset.sum_le_sum fun E hE ↦ booleanTermQ_le_scaledTerm n E.card

/-- The corresponding real-valued normalized-weight bound. -/
lemma booleanWeightR_le_scaledWeight_div {α : Type*} [DecidableEq α]
    (n : ℕ) (H : Hypergraph α) :
    booleanWeightR H ≤ (Tree.scaledWeight n H : ℝ) / (2 : ℝ) ^ n := by
  rw [booleanWeightR, Tree.scaledWeight, Nat.cast_sum, Finset.sum_div]
  exact Finset.sum_le_sum fun E hE ↦ booleanTermR_le_scaledTerm n E.card

lemma booleanWeightR_nonneg {α : Type*} [DecidableEq α] (H : Hypergraph α) :
    0 ≤ booleanWeightR H := by
  exact Finset.sum_nonneg fun _ _ ↦ zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _

/-- An integral scaled-weight budget controls the exact rational Boolean
weight even for edges larger than the scale `n`. -/
lemma booleanWeightQ_le_of_scaledWeight_le {α : Type*} [DecidableEq α]
    {D n : ℕ} {H : Hypergraph α}
    (hweight : Tree.scaledWeight n H ≤ D * 2 ^ n) :
    booleanWeightQ H ≤ D := by
  refine (booleanWeightQ_le_scaledWeight_div n H).trans ?_
  apply (div_le_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ n)).2
  exact_mod_cast hweight

/-- Real version of `booleanWeightQ_le_of_scaledWeight_le`. -/
lemma booleanWeightR_le_of_scaledWeight_le {α : Type*} [DecidableEq α]
    {D n : ℕ} {H : Hypergraph α}
    (hweight : Tree.scaledWeight n H ≤ D * 2 ^ n) :
    booleanWeightR H ≤ D := by
  refine (booleanWeightR_le_scaledWeight_div n H).trans ?_
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).2
  exact_mod_cast hweight

/-- A scaled budget `D` gives DGK doubled rational weight at most `2D`. -/
lemma qWeightQ_le_two_mul_of_scaledWeight_le {α : Type*} [DecidableEq α]
    {D n : ℕ} {H : Hypergraph α}
    (hweight : Tree.scaledWeight n H ≤ D * 2 ^ n) :
    qWeightQ H ≤ 2 * D := by
  exact mul_le_mul_of_nonneg_left
    (booleanWeightQ_le_of_scaledWeight_le hweight) (by norm_num)

/-- A scaled budget `D` gives DGK doubled real weight at most `2D`. -/
lemma qWeightR_le_two_mul_of_scaledWeight_le {α : Type*} [DecidableEq α]
    {D n : ℕ} {H : Hypergraph α}
    (hweight : Tree.scaledWeight n H ≤ D * 2 ^ n) :
    qWeightR H ≤ 2 * D := by
  exact mul_le_mul_of_nonneg_left
    (booleanWeightR_le_of_scaledWeight_le hweight) (by norm_num)

lemma qWeightR_nonneg {α : Type*} [DecidableEq α] (H : Hypergraph α) :
    0 ≤ qWeightR H :=
  mul_nonneg (by norm_num) (booleanWeightR_nonneg H)

end DGKWeight

/-! ### Upstream module `ErdosProblems/Erdos1027/FiniteExposure.lean` -/

/-!
# Exposing the coordinates on a finite edge

This file records the elementary finite product-space decomposition used by
the fixed-edge part of the Duraj--Gutowski--Kozik argument.  A function on a
finite vertex type is uniquely determined by its restriction to a finset
`edge` and its restriction to the complement of `edge`.  Consequently, a
sum, a cardinality, or a uniform expectation over all global functions can
be evaluated by first exposing the outside restriction and then summing over
the inside restriction.

The results are deliberately independent of the particular random variables
used in Erdős Problem 1027.  In particular, `card_event_eq_sum_fiber` and
`expect_event_indicator_eq_expect_fiber` can be used for any event on a finite
function space.
-/

namespace FiniteExposure

open scoped BigOperators
/-- Assignments on the coordinates belonging to `edge`. -/
abbrev InsideAssignment {V A : Type*} (edge : Finset V) := (v : ↥edge) → A

/-- Assignments on the coordinates outside `edge`. -/
abbrev OutsideAssignment {V A : Type*} [Fintype V] [DecidableEq V]
    (edge : Finset V) :=
  (v : ↥((Finset.univ : Finset V) \ edge)) → A

/-- Glue an outside assignment and an inside assignment into a global one. -/
def glue {V A : Type*} [Fintype V] [DecidableEq V] (edge : Finset V)
    (outside : OutsideAssignment (A := A) edge)
    (inside : InsideAssignment (A := A) edge) : V → A :=
  fun v ↦ if hv : v ∈ edge then inside ⟨v, hv⟩ else outside ⟨v, by simp [hv]⟩

@[simp] lemma glue_apply_of_mem {V A : Type*} [Fintype V] [DecidableEq V]
    {edge : Finset V} (outside : OutsideAssignment (A := A) edge)
    (inside : InsideAssignment (A := A) edge) {v : V} (hv : v ∈ edge) :
    glue edge outside inside v = inside ⟨v, hv⟩ := by
  simp [glue, hv]

@[simp] lemma glue_apply_of_not_mem {V A : Type*} [Fintype V] [DecidableEq V]
    {edge : Finset V} (outside : OutsideAssignment (A := A) edge)
    (inside : InsideAssignment (A := A) edge) {v : V} (hv : v ∉ edge) :
    glue edge outside inside v = outside ⟨v, by simp [hv]⟩ := by
  simp [glue, hv]

/-- The restriction/gluing equivalence, ordered with the exposed outside
coordinates first. -/
def exposureEquiv {V A : Type*} [Fintype V] [DecidableEq V]
    (edge : Finset V) :
    (V → A) ≃ OutsideAssignment (A := A) edge × InsideAssignment (A := A) edge where
  toFun f := ⟨fun v ↦ f v, fun v ↦ f v⟩
  invFun p := glue edge p.1 p.2
  left_inv f := by
    funext v
    by_cases hv : v ∈ edge <;> simp [glue, hv]
  right_inv p := by
    apply Prod.ext
    · funext v
      have hv : (v : V) ∉ edge := by
        exact (Finset.mem_sdiff.mp v.2).2
      simp [glue, hv]
    · funext v
      simp [glue, v.2]

@[simp] lemma exposureEquiv_apply {V A : Type*} [Fintype V] [DecidableEq V]
    (edge : Finset V) (f : V → A) :
    exposureEquiv edge f = (⟨fun v ↦ f v, fun v ↦ f v⟩ :
      OutsideAssignment (A := A) edge × InsideAssignment (A := A) edge) :=
  rfl

@[simp] lemma exposureEquiv_symm_apply {V A : Type*} [Fintype V] [DecidableEq V]
    (edge : Finset V)
    (p : OutsideAssignment (A := A) edge × InsideAssignment (A := A) edge) :
    (exposureEquiv edge).symm p = glue edge p.1 p.2 :=
  rfl

/-- Gluing the two restrictions of a global assignment recovers that
assignment. -/
@[simp] lemma glue_restrictions {V A : Type*} [Fintype V] [DecidableEq V]
    (edge : Finset V) (f : V → A) :
    glue edge (fun v : ↥((Finset.univ : Finset V) \ edge) ↦ f v)
      (fun v : ↥edge ↦ f v) = f := by
  funext v
  by_cases hv : v ∈ edge <;> simp [glue, hv]

/-- Uniform expectation also decomposes into an outside expectation followed
by an inside expectation. -/
lemma expect_eq_expect_outside_inside {V A M : Type*}
    [Fintype V] [DecidableEq V] [Fintype A]
    [AddCommMonoid M] [Module ℚ≥0 M]
    (edge : Finset V) (weight : (V → A) → M) :
    (𝔼 f : V → A, weight f) =
      𝔼 outside : OutsideAssignment (A := A) edge,
        𝔼 inside : InsideAssignment (A := A) edge,
          weight (glue edge outside inside) := by
  calc
    (𝔼 f : V → A, weight f) =
        𝔼 p : OutsideAssignment (A := A) edge × InsideAssignment (A := A) edge,
          weight ((exposureEquiv edge).symm p) := by
      apply Finset.expect_equiv (exposureEquiv edge)
      · simp
      · intro f _
        simp
    _ = 𝔼 outside : OutsideAssignment (A := A) edge,
          𝔼 inside : InsideAssignment (A := A) edge,
            weight (glue edge outside inside) := by
      simpa using (Finset.expect_product
        (Finset.univ : Finset (OutsideAssignment (A := A) edge))
        (Finset.univ : Finset (InsideAssignment (A := A) edge))
        (fun p ↦ weight ((exposureEquiv edge).symm p)))

/-- Indicator-event specialization of `expect_eq_expect_outside_inside`. -/
lemma expect_event_indicator_eq_expect_fiber {V A : Type*}
    [Fintype V] [DecidableEq V] [Fintype A]
    (edge : Finset V) (event : (V → A) → Prop) [DecidablePred event] :
    (𝔼 f : V → A, (if event f then 1 else 0 : ℚ)) =
      𝔼 outside : OutsideAssignment (A := A) edge,
        𝔼 inside : InsideAssignment (A := A) edge,
          (if event (glue edge outside inside) then 1 else 0 : ℚ) := by
  classical
  exact expect_eq_expect_outside_inside edge
    (fun f ↦ (if event f then 1 else 0 : ℚ))

end FiniteExposure

/-! ### Upstream module `ErdosProblems/Erdos1027/DGKThreatLoad.lean` -/

/-!
# Threat loads after exposing a fixed edge

This file contains the severity calculation in the fixed-edge part of the
Duraj--Gutowski--Kozik argument.  Fix an edge `edge` which is supposed to
finish in colour `target`, and expose the initial colours outside `edge`.
A threat to `v ∈ edge` is an edge meeting `edge` exactly in `v` whose other
vertices all have colour `!target`.  An endangered vertex is assigned a
threat of minimum cardinality; this cardinality is its severity and its
penalty is `d / severity`.

Two estimates are kept separate.

* Pointwise, the chosen threats are distinct.  Consequently the total
  penalty is at most `d` times the target-almost-monochromatic mass, for
  every completion of the colours on `edge`.
* On average over the exposed outside colours, the total penalty is at most
  `q(H) d / r` when every edge has cardinality at least `r`.  The extra
  factor `1/r` comes from directly summing the possible threat edges; it
  does not follow from the coarser pointwise estimate.
-/

namespace DGKThreatLoad

open scoped BigOperators
attribute [local instance] Classical.propDecidable

abbrev Hypergraph (V : Type*) := DGKWeight.Hypergraph V

/-! ## Structural and exposed threats -/

/-- A global colouring makes `F` a possible threat to `v` of the focused
edge: `F` meets the focused edge only at `v`, and every other vertex of `F`
has the colour opposite to the desired final colour. -/
def PotentialThreat {V : Type*} [DecidableEq V]
    (H : Hypergraph V) (colour : V → Bool) (edge : Finset V)
    (target : Bool) (v : V) (F : Finset V) : Prop :=
  F ∈ H ∧ F ∩ edge = {v} ∧
    ∀ u ∈ F, u ≠ v → colour u = !target

/-- The exposed outside Boolean coordinates. -/
abbrev OutsideColouring {V : Type*} [Fintype V] [DecidableEq V]
    (edge : Finset V) :=
  FiniteExposure.OutsideAssignment (A := Bool) edge

/-- Complete exposed outside colours by the target colour on the focused
edge.  The particular completion is immaterial to all threat predicates. -/
def exposedColour {V : Type*} [Fintype V] [DecidableEq V]
    (edge : Finset V) (outside : OutsideColouring edge)
    (target : Bool) : V → Bool :=
  FiniteExposure.glue edge outside (fun _ ↦ target)

/-- The outside-exposed version of `PotentialThreat`. -/
def OutsideThreat {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (edge : Finset V) (target : Bool)
    (outside : OutsideColouring edge) (v : V) (F : Finset V) : Prop :=
  PotentialThreat H (exposedColour edge outside target) edge target v F

lemma potentialThreat_glue_iff_outsideThreat
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (edge : Finset V) (target : Bool)
    (outside : OutsideColouring edge)
    (inside : FiniteExposure.InsideAssignment (A := Bool) edge)
    (v : V) (F : Finset V) :
    PotentialThreat H (FiniteExposure.glue edge outside inside)
        edge target v F ↔
      OutsideThreat H edge target outside v F := by
  constructor
  · rintro ⟨hFH, hinter, hcolour⟩
    refine ⟨hFH, hinter, ?_⟩
    intro u huF huv
    have huEdge : u ∉ edge := by
      intro hue
      have hu : u ∈ F ∩ edge := Finset.mem_inter.mpr ⟨huF, hue⟩
      rw [hinter] at hu
      exact huv (Finset.mem_singleton.mp hu)
    have hsame :
        FiniteExposure.glue edge outside inside u =
          exposedColour edge outside target u := by
      rw [FiniteExposure.glue_apply_of_not_mem outside inside huEdge]
      rw [exposedColour,
        FiniteExposure.glue_apply_of_not_mem outside (fun _ ↦ target) huEdge]
    rw [← hsame]
    exact hcolour u huF huv
  · rintro ⟨hFH, hinter, hcolour⟩
    refine ⟨hFH, hinter, ?_⟩
    intro u huF huv
    have huEdge : u ∉ edge := by
      intro hue
      have hu : u ∈ F ∩ edge := Finset.mem_inter.mpr ⟨huF, hue⟩
      rw [hinter] at hu
      exact huv (Finset.mem_singleton.mp hu)
    have hsame :
        FiniteExposure.glue edge outside inside u =
          exposedColour edge outside target u := by
      rw [FiniteExposure.glue_apply_of_not_mem outside inside huEdge]
      rw [exposedColour,
        FiniteExposure.glue_apply_of_not_mem outside (fun _ ↦ target) huEdge]
    rw [hsame]
    exact hcolour u huF huv

/-! ## Penalty and the pointwise almost-mass bound -/

/-- The target-specific almost-monochromatic event obtained by deleting
`v`.  Unlike the usual two-colour event, the surviving colour is fixed to
be `!target`. -/
def TargetAlmostAt {V : Type*} [DecidableEq V]
    (colour : V → Bool) (target : Bool) (F : Finset V) (v : V) : Prop :=
  v ∈ F ∧ ∀ u ∈ F, u ≠ v → colour u = !target

/-- Size-normalized target-almost-monochromatic mass. -/
noncomputable def targetAlmostMass {V : Type*} [DecidableEq V]
    (H : Hypergraph V) (colour : V → Bool) (target : Bool) : ℝ :=
  ∑ F ∈ H, ∑ v ∈ F,
    if TargetAlmostAt colour target F v then (F.card : ℝ)⁻¹ else 0

/-- Sum all possible structural threat contributions for a global colour. -/
noncomputable def globalThreatLoad {V : Type*} [DecidableEq V]
    (H : Hypergraph V) (colour : V → Bool) (edge : Finset V)
    (target : Bool) (d : ℕ) : ℝ :=
  ∑ v ∈ edge, ∑ F ∈ H,
    if PotentialThreat H colour edge target v F then
      (d : ℝ) / F.card else 0

/-- The same load expressed purely in terms of the exposed outside colour. -/
noncomputable def outsideThreatLoad
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (edge : Finset V) (target : Bool)
    (outside : OutsideColouring edge) (d : ℕ) : ℝ :=
  globalThreatLoad H (exposedColour edge outside target) edge target d

lemma potentialThreat_implies_targetAlmostAt
    {V : Type*} [DecidableEq V]
    {H : Hypergraph V} {colour : V → Bool} {edge F : Finset V}
    {target : Bool} {v : V}
    (h : PotentialThreat H colour edge target v F) :
    TargetAlmostAt colour target F v := by
  refine ⟨?_, h.2.2⟩
  have hv : v ∈ F ∩ edge := by rw [h.2.1]; simp
  exact (Finset.mem_inter.mp hv).1

/-- Pointwise threat load is bounded by the target-almost-monochromatic
mass.  A threat edge can meet the focused edge at only one vertex. -/
lemma globalThreatLoad_le_mul_targetAlmostMass
    {V : Type*} [DecidableEq V]
    (H : Hypergraph V) (colour : V → Bool) (edge : Finset V)
    (target : Bool) (d : ℕ) :
    globalThreatLoad H colour edge target d ≤
      d * targetAlmostMass H colour target := by
  classical
  unfold globalThreatLoad targetAlmostMass
  rw [Finset.sum_comm]
  calc
    (∑ F ∈ H, ∑ v ∈ edge,
        if PotentialThreat H colour edge target v F then
          (d : ℝ) / F.card else 0) ≤
        ∑ F ∈ H, (d : ℝ) *
          (∑ v ∈ F,
            if TargetAlmostAt colour target F v then
              (F.card : ℝ)⁻¹ else 0) := by
      apply Finset.sum_le_sum
      intro F hFH
      by_cases hex : ∃ v ∈ edge, PotentialThreat H colour edge target v F
      · obtain ⟨v, hvEdge, hv⟩ := hex
        have hleft :
            (∑ w ∈ edge,
                if PotentialThreat H colour edge target w F then
                  (d : ℝ) / F.card else 0) =
              (d : ℝ) / F.card := by
          rw [Finset.sum_eq_single v]
          · simp [hv]
          · intro w hwEdge hwv
            have hn : ¬PotentialThreat H colour edge target w F := by
              intro hw
              apply hwv
              have hs : ({w} : Finset V) = {v} := hw.2.1.symm.trans hv.2.1
              simpa using hs
            simp [hn]
          · exact fun hvnot ↦ (hvnot hvEdge).elim
        rw [hleft]
        have hvF : v ∈ F := (potentialThreat_implies_targetAlmostAt hv).1
        have hterm :
            (F.card : ℝ)⁻¹ ≤
              ∑ w ∈ F,
                if TargetAlmostAt colour target F w then
                  (F.card : ℝ)⁻¹ else 0 := by
          calc
            (F.card : ℝ)⁻¹ =
                if TargetAlmostAt colour target F v then
                  (F.card : ℝ)⁻¹ else 0 := by
              simp [potentialThreat_implies_targetAlmostAt hv]
            _ ≤ ∑ w ∈ F,
                if TargetAlmostAt colour target F w then
                  (F.card : ℝ)⁻¹ else 0 := by
              apply Finset.single_le_sum
                (s := F)
                (f := fun w ↦
                  if TargetAlmostAt colour target F w then
                    (F.card : ℝ)⁻¹ else 0)
                (fun w hwF ↦ ?_) hvF
              split_ifs <;> positivity
        calc
          (d : ℝ) / F.card = (d : ℝ) * (F.card : ℝ)⁻¹ := by
            rw [div_eq_mul_inv]
          _ ≤ (d : ℝ) *
              (∑ w ∈ F,
                if TargetAlmostAt colour target F w then
                  (F.card : ℝ)⁻¹ else 0) :=
            mul_le_mul_of_nonneg_left hterm (by positivity)
      · have hzero :
            (∑ v ∈ edge,
              if PotentialThreat H colour edge target v F then
                (d : ℝ) / F.card else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro v hvEdge
          simp only [ite_eq_right_iff]
          exact fun h ↦ (hex ⟨v, hvEdge, h⟩).elim
        rw [hzero]
        positivity
    _ = (d : ℝ) * ∑ F ∈ H,
        ∑ v ∈ F,
          if TargetAlmostAt colour target F v then
            (F.card : ℝ)⁻¹ else 0 := by
      rw [Finset.mul_sum]

lemma globalThreatLoad_glue_eq_outsideThreatLoad
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (edge : Finset V) (target : Bool)
    (outside : OutsideColouring edge)
    (inside : FiniteExposure.InsideAssignment (A := Bool) edge)
    (d : ℕ) :
    globalThreatLoad H (FiniteExposure.glue edge outside inside)
        edge target d = outsideThreatLoad H edge target outside d := by
  classical
  unfold globalThreatLoad outsideThreatLoad
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.sum_congr rfl
  intro F hF
  have hiff :=
    potentialThreat_glue_iff_outsideThreat H edge target outside inside v F
  by_cases h : PotentialThreat H (FiniteExposure.glue edge outside inside)
      edge target v F
  · have hout := hiff.mp h
    change PotentialThreat H (exposedColour edge outside target)
      edge target v F at hout
    simp only [if_pos h, if_pos hout]
  · have hout : ¬ OutsideThreat H edge target outside v F :=
      fun ht ↦ h (hiff.mpr ht)
    change ¬ PotentialThreat H (exposedColour edge outside target)
      edge target v F at hout
    simp only [if_neg h, if_neg hout]

/-! ## Direct expectation bound -/

open Erdos1027.FiniteExpect

private lemma expect_indicator_prescribed_erase
    {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset V) (v : V) (hv : v ∈ F) (target : Bool) :
    (𝔼 colour : V → Bool,
        (indicator (∀ u ∈ F, u ≠ v → colour u = !target) : ℝ)) =
      1 / (2 : ℝ) ^ (F.card - 1) := by
  let g : V → Bool := fun _ ↦ !target
  have hevent (colour : V → Bool) :
      (∀ u ∈ F, u ≠ v → colour u = !target) ↔
        AgreesOn (F.erase v) g colour := by
    simp only [AgreesOn, Finset.mem_erase, g]
    aesop
  calc
    (𝔼 colour : V → Bool,
        (indicator (∀ u ∈ F, u ≠ v → colour u = !target) : ℝ)) =
        𝔼 colour : V → Bool,
          (indicator (AgreesOn (F.erase v) g colour) : ℝ) := by
            apply Finset.expect_congr rfl
            intro colour _
            rw [propext (hevent colour)]
    _ = ((𝔼 colour : V → Bool,
          indicator (AgreesOn (F.erase v) g colour) : ℚ) : ℝ) := by
            exact (algebraMap.coe_expect (N := ℝ) Finset.univ
              (fun colour : V → Bool ↦
                indicator (AgreesOn (F.erase v) g colour))).symm
    _ = (1 / (2 : ℚ) ^ (F.erase v).card : ℚ) := by
            rw [expect_indicator_agreesOn]
            norm_num [Fintype.card_bool]
    _ = 1 / (2 : ℝ) ^ (F.card - 1) := by
            rw [Finset.card_erase_of_mem hv]
            norm_num [Fintype.card_bool]

private lemma expect_single_threat_term
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (edge F : Finset V) (target : Bool) (d : ℕ)
    (v : V) (hF : F ∈ H) (hv : F ∩ edge = {v}) :
    (𝔼 colour : V → Bool,
        if PotentialThreat H colour edge target v F then
          (d : ℝ) / F.card else 0) =
      (1 / (2 : ℝ) ^ (F.card - 1)) * ((d : ℝ) / F.card) := by
  have hvF : v ∈ F := by
    have : v ∈ F ∩ edge := by rw [hv]; simp
    exact (Finset.mem_inter.mp this).1
  have hiff (colour : V → Bool) :
      PotentialThreat H colour edge target v F ↔
        ∀ u ∈ F, u ≠ v → colour u = !target := by
    simp [PotentialThreat, hF, hv]
  calc
    (𝔼 colour : V → Bool,
        if PotentialThreat H colour edge target v F then
          (d : ℝ) / F.card else 0) =
        𝔼 colour : V → Bool,
          (indicator (∀ u ∈ F, u ≠ v → colour u = !target) : ℝ) *
            ((d : ℝ) / F.card) := by
              apply Finset.expect_congr rfl
              intro colour _
              by_cases h : PotentialThreat H colour edge target v F
              · have hp := (hiff colour).mp h
                rw [if_pos h, indicator_of_true hp]
                norm_num
              · have hp : ¬(∀ u ∈ F, u ≠ v → colour u = !target) :=
                  fun hp ↦ h ((hiff colour).mpr hp)
                rw [if_neg h, indicator_of_false hp]
                norm_num
    _ = (𝔼 colour : V → Bool,
          (indicator (∀ u ∈ F, u ≠ v → colour u = !target) : ℝ)) *
            ((d : ℝ) / F.card) := by
              exact (Finset.expect_mul Finset.univ
                (fun colour : V → Bool ↦
                  (indicator
                    (∀ u ∈ F, u ≠ v → colour u = !target) : ℝ))
                ((d : ℝ) / F.card)).symm
    _ = (1 / (2 : ℝ) ^ (F.card - 1)) * ((d : ℝ) / F.card) := by
              rw [expect_indicator_prescribed_erase F v hvF target]

private lemma qWeightR_eq_sum_invTwoPow_sub_one
    {V : Type*} [DecidableEq V] (H : Hypergraph V)
    (hnonempty : ∀ F ∈ H, 0 < F.card) :
    DGKWeight.qWeightR H =
      ∑ F ∈ H, 1 / (2 : ℝ) ^ (F.card - 1) := by
  classical
  unfold DGKWeight.qWeightR DGKWeight.booleanWeightR
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro F hF
  rw [zpow_neg, zpow_natCast]
  have hpos := hnonempty F hF
  have hcard : F.card = (F.card - 1) + 1 := by omega
  rw [hcard, pow_succ]
  field_simp
  congr 1

/-- Expected global possible-threat load.  The `1/r` is obtained before
summing over threat edges, from `d / |F| ≤ d / r`. -/
theorem expect_globalThreatLoad_le
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (edge : Finset V) (target : Bool) (d r : ℕ)
    (hr : 0 < r) (hmin : ∀ F ∈ H, r ≤ F.card) :
    (𝔼 colour : V → Bool, globalThreatLoad H colour edge target d) ≤
      DGKWeight.qWeightR H * (d : ℝ) / r := by
  classical
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  unfold globalThreatLoad
  rw [Finset.expect_sum_comm]
  simp_rw [Finset.expect_sum_comm]
  rw [Finset.sum_comm]
  calc
    (∑ F ∈ H, ∑ v ∈ edge,
        𝔼 colour : V → Bool,
          if PotentialThreat H colour edge target v F then
            (d : ℝ) / F.card else 0) ≤
        ∑ F ∈ H,
          (1 / (2 : ℝ) ^ (F.card - 1)) * ((d : ℝ) / F.card) := by
      apply Finset.sum_le_sum
      intro F hF
      by_cases hex : ∃ v ∈ edge, F ∩ edge = {v}
      · obtain ⟨v, hvEdge, hv⟩ := hex
        rw [Finset.sum_eq_single v]
        · exact (expect_single_threat_term H edge F target d v hF hv).le
        · intro w hwEdge hwv
          have hn : ∀ colour : V → Bool,
              ¬PotentialThreat H colour edge target w F := by
            intro colour hw
            apply hwv
            have hs : ({w} : Finset V) = {v} := hw.2.1.symm.trans hv
            simpa using hs
          simp only [hn, if_false]
          simp
        · exact fun hvnot ↦ (hvnot hvEdge).elim
      · have hz : ∀ v ∈ edge, ∀ colour : V → Bool,
            ¬PotentialThreat H colour edge target v F := by
          intro v hvEdge colour ht
          exact hex ⟨v, hvEdge, ht.2.1⟩
        have hzero :
            (∑ v ∈ edge,
              𝔼 colour : V → Bool,
                if PotentialThreat H colour edge target v F then
                  (d : ℝ) / F.card else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro v hvEdge
          simp [hz v hvEdge]
        rw [hzero]
        positivity
    _ ≤ ∑ F ∈ H,
          (1 / (2 : ℝ) ^ (F.card - 1)) * ((d : ℝ) / r) := by
      apply Finset.sum_le_sum
      intro F hF
      have hFR : (0 : ℝ) < F.card :=
        hrR.trans_le (by exact_mod_cast hmin F hF)
      have hdiv : (d : ℝ) / F.card ≤ (d : ℝ) / r :=
        div_le_div_of_nonneg_left (by positivity) hrR
          (by exact_mod_cast hmin F hF)
      exact mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ = DGKWeight.qWeightR H * (d : ℝ) / r := by
      rw [← Finset.sum_mul,
        ← qWeightR_eq_sum_invTwoPow_sub_one H
          (fun F hF ↦ lt_of_lt_of_le hr (hmin F hF))]
      ring

lemma expect_outsideThreatLoad_eq_expect_globalThreatLoad
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (edge : Finset V) (target : Bool) (d : ℕ) :
    (𝔼 outside : OutsideColouring edge,
        outsideThreatLoad H edge target outside d) =
      𝔼 colour : V → Bool,
        globalThreatLoad H colour edge target d := by
  rw [FiniteExposure.expect_eq_expect_outside_inside edge
    (fun colour : V → Bool ↦ globalThreatLoad H colour edge target d)]
  apply Finset.expect_congr rfl
  intro outside _
  calc
    outsideThreatLoad H edge target outside d =
        𝔼 _inside : FiniteExposure.InsideAssignment (A := Bool) edge,
          outsideThreatLoad H edge target outside d := by simp
    _ = 𝔼 inside : FiniteExposure.InsideAssignment (A := Bool) edge,
          globalThreatLoad H (FiniteExposure.glue edge outside inside)
            edge target d := by
      apply Finset.expect_congr rfl
      intro inside _
      exact (globalThreatLoad_glue_eq_outsideThreatLoad
        H edge target outside inside d).symm

/-! ## Outside colour-priority labels

The conditional fixed-edge count exposes labels `Bool × Fin N`, rather than
colours alone.  The penalty ignores the priority coordinate.  The following
equivalence and wrappers record that averaging a colour-only statistic over
the label space gives exactly the same answer as averaging it over colours.
-/

end DGKThreatLoad

/-! ### Upstream module `ErdosProblems/Erdos1027/DGKCounts.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Finite counting lemmas for the DGK argument

This file contains the cardinality calculations which sit between the
deterministic threat structure and the analytic fixed-edge estimate in the
Duraj--Gutowski--Kozik proof.  Everything is done on finite uniform sample
spaces.

The main calculation is `expect_indicator_conditionalThreat`.  After all
data outside a fixed edge have been exposed, let `high v` be the set of
priority values which permit an initially opposite-coloured vertex `v` to
be flipped.  At each vertex the allowed labels are

* the target colour with an arbitrary priority, or
* the opposite colour with priority in `high v`.

The initially-all-target-colour assignments are impossible for a final
monochromatic edge and are removed.  The resulting conditional probability
is exactly

`2^(-|e|) * (prod v in e (1 + |high v| / N) - 1)`.
-/

open scoped BigOperators

namespace DGKCounts

open Erdos1027.FiniteExpect

/-! ## Pointwise events and elementary finite bounds -/

/-! ## Almost-monochromatic Boolean colourings -/

/-! ## The conditional product count for a fixed edge -/

/-- Labels on the fixed edge: an initial colour and a discrete priority. -/
abbrev EdgeLabels {V : Type*} (edge : Finset V) (N : ℕ) :=
  (v : ↥edge) → Bool × Fin N

/-- At vertex `v`, either use the target colour with arbitrary priority or
the opposite colour with a priority in `high v`. -/
def targetOrExceptionalLabels {V : Type*} {N : ℕ} (target : Bool)
    (high : V → Finset (Fin N)) (v : V) : Finset (Bool × Fin N) :=
  ({target} ×ˢ (Finset.univ : Finset (Fin N))) ∪
    ({!target} ×ˢ high v)

/-- Assignments satisfying the target-or-exceptional condition at every
vertex of the fixed edge. -/
def targetOrExceptionalAssignments {V : Type*} [DecidableEq V]
    (edge : Finset V) (N : ℕ) (target : Bool)
    (high : V → Finset (Fin N)) : Finset (EdgeLabels edge N) :=
  Fintype.piFinset fun v : ↥edge ↦ targetOrExceptionalLabels target high v

/-- Assignments initially of the target colour everywhere, with arbitrary
priorities. -/
def allTargetAssignments {V : Type*} [DecidableEq V]
    (edge : Finset V) (N : ℕ) (target : Bool) : Finset (EdgeLabels edge N) :=
  Fintype.piFinset fun _v : ↥edge ↦
    ({target} ×ˢ (Finset.univ : Finset (Fin N)))

/-- Conditional threat assignments: all vertices satisfy the local
target-or-exceptional condition, but the edge was not initially all in the
target colour. -/
def conditionalThreatAssignments {V : Type*} [DecidableEq V]
    (edge : Finset V) (N : ℕ) (target : Bool)
    (high : V → Finset (Fin N)) : Finset (EdgeLabels edge N) :=
  targetOrExceptionalAssignments edge N target high \
    allTargetAssignments edge N target

@[simp] lemma card_targetOrExceptionalLabels {V : Type*} {N : ℕ}
    (target : Bool) (high : V → Finset (Fin N)) (v : V) :
    (targetOrExceptionalLabels target high v).card = N + (high v).card := by
  rw [targetOrExceptionalLabels, Finset.card_union_of_disjoint]
  · simp
  · rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, and_true] at hq₁
    simp only [Finset.mem_product, Finset.mem_singleton] at hq₂
    have := hq₁.symm.trans hq₂.1
    cases target <;> simp at this

lemma allTargetAssignments_subset_targetOrExceptionalAssignments
    {V : Type*} [DecidableEq V] (edge : Finset V) (N : ℕ) (target : Bool)
    (high : V → Finset (Fin N)) :
    allTargetAssignments edge N target ⊆
      targetOrExceptionalAssignments edge N target high := by
  intro assignment ha
  rw [allTargetAssignments, Fintype.mem_piFinset] at ha
  rw [targetOrExceptionalAssignments, Fintype.mem_piFinset]
  intro v
  exact Finset.mem_union_left _ (ha v)

@[simp] lemma card_allTargetAssignments {V : Type*} [DecidableEq V]
    (edge : Finset V) (N : ℕ) (target : Bool) :
    (allTargetAssignments edge N target).card = N ^ edge.card := by
  rw [allTargetAssignments, Fintype.card_piFinset]
  simp

/-- Exact, division-free form of the conditional fixed-edge count. -/
theorem card_conditionalThreatAssignments {V : Type*} [DecidableEq V]
    (edge : Finset V) (N : ℕ) (target : Bool)
    (high : V → Finset (Fin N)) :
    (conditionalThreatAssignments edge N target high).card =
      (∏ v : ↥edge, (N + (high v).card)) - N ^ edge.card := by
  rw [conditionalThreatAssignments,
    Finset.card_sdiff_of_subset (allTargetAssignments_subset_targetOrExceptionalAssignments
      edge N target high)]
  rw [targetOrExceptionalAssignments, Fintype.card_piFinset,
    card_allTargetAssignments]
  simp only [card_targetOrExceptionalLabels]

/-- Membership form of the conditional threat event. -/
lemma mem_conditionalThreatAssignments_iff {V : Type*} [DecidableEq V]
    {edge : Finset V} {N : ℕ} {target : Bool}
    {high : V → Finset (Fin N)} {assignment : EdgeLabels edge N} :
    assignment ∈ conditionalThreatAssignments edge N target high ↔
      (∀ v : ↥edge, assignment v ∈ targetOrExceptionalLabels target high v) ∧
      ¬(∀ v, (assignment v).1 = target) := by
  simp only [conditionalThreatAssignments, Finset.mem_sdiff,
    targetOrExceptionalAssignments, allTargetAssignments,
    Fintype.mem_piFinset, Finset.mem_product, Finset.mem_singleton,
    Finset.mem_univ, and_true]

/-- Exact normalized conditional fixed-edge probability. -/
theorem expect_indicator_conditionalThreat {V : Type*} [DecidableEq V]
    (edge : Finset V) {N : ℕ} (hN : 0 < N) (target : Bool)
    (high : V → Finset (Fin N)) :
    (𝔼 assignment : EdgeLabels edge N,
      indicator (assignment ∈ conditionalThreatAssignments edge N target high)) =
      ((1 : ℚ) / 2) ^ edge.card *
        ((∏ v : ↥edge, (1 + ((high v).card : ℚ) / N)) - 1) := by
  classical
  rw [Fintype.expect_eq_sum_div_card]
  rw [show (∑ assignment : EdgeLabels edge N,
      indicator (assignment ∈ conditionalThreatAssignments edge N target high)) =
        ((conditionalThreatAssignments edge N target high).card : ℚ) by
      rw [sum_indicator_eq_card_subtype]
      exact_mod_cast (Fintype.card_subtype
        (fun assignment : EdgeLabels edge N ↦
          assignment ∈ conditionalThreatAssignments edge N target high)).trans (by simp)]
  rw [card_conditionalThreatAssignments]
  simp only [Fintype.card_pi, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  have hNQ : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have hprod :
      (∏ v : ↥edge, ((N : ℚ) + ((high v).card : ℚ))) =
        (N : ℚ) ^ edge.card *
          ∏ v : ↥edge, (1 + ((high v).card : ℚ) / N) := by
    calc
      (∏ v : ↥edge, ((N : ℚ) + ((high v).card : ℚ))) =
          ∏ v : ↥edge, (N : ℚ) *
            (1 + ((high v).card : ℚ) / N) := by
              apply Finset.prod_congr rfl
              intro v hv
              field_simp
      _ = (∏ _v : ↥edge, (N : ℚ)) *
          ∏ v : ↥edge, (1 + ((high v).card : ℚ) / N) := by
            rw [Finset.prod_mul_distrib]
      _ = (N : ℚ) ^ edge.card *
          ∏ v : ↥edge, (1 + ((high v).card : ℚ) / N) := by simp
  rw [Nat.cast_sub]
  · push_cast
    rw [hprod]
    simp only [div_pow, one_pow]
    field_simp
    ring
  · calc
      N ^ edge.card = ∏ _v : ↥edge, N := by simp
      _ ≤ ∏ v : ↥edge, (N + (high v).card) := by
        exact Finset.prod_le_prod' fun v _ ↦ Nat.le_add_right _ _

/-- Probability bound for an arbitrary exposed fixed-edge fiber.  This is
the direct interface used by the recolouring argument: the only input is the
deterministic implication from the actual final-edge event to the local
target-or-exceptional event. -/
theorem expect_indicator_event_le_conditionalThreat
    {V : Type*} [DecidableEq V]
    (edge : Finset V) {N : ℕ} (hN : 0 < N) (target : Bool)
    (high : V → Finset (Fin N)) (event : EdgeLabels edge N → Prop)
    (hevent : ∀ assignment, event assignment →
      assignment ∈ conditionalThreatAssignments edge N target high) :
    (𝔼 assignment : EdgeLabels edge N, indicator (event assignment)) ≤
      ((1 : ℚ) / 2) ^ edge.card *
        ((∏ v : ↥edge, (1 + ((high v).card : ℚ) / N)) - 1) := by
  classical
  rw [← expect_indicator_conditionalThreat edge hN target high]
  apply Finset.expect_le_expect
  intro assignment _
  by_cases h : event assignment
  · rw [indicator_of_true h,
      indicator_of_true (hevent assignment h)]
  · rw [indicator_of_false h]
    exact indicator_nonneg _

end DGKCounts

end

/-! ### Upstream module `ErdosProblems/Erdos1027/DGKFixedEdge.lean` -/

/-!
# The fixed-edge estimate in the DGK argument

This file isolates the finite calculation used after exposing the initial
colours outside one fixed edge in the Duraj--Gutowski--Kozik random-greedy
argument.  There are no measure-theoretic assumptions hidden in the result:
`outsideWeight` is the mass of an exposed outside configuration and
`redGood` is the conditional mass of the event that the fixed edge finishes
red while the two global good events hold.

For a fixed outside configuration, let `penalty v` be `d / j` when `v` is
endangered with severity `j`, and zero otherwise.  Independence of the
initial colour and priority of each vertex gives

`redGood ≤ 2⁻ˢ (∏ v in e, (1 + penalty v) - 1)`.

The subtraction of one is the excluded initially-all-red colouring.  The
product is at most `exp X`, where `X` is the sum of the penalties.  On the
good event `X ≤ M`, and `exp X - 1 ≤ X exp M`.  Averaging and the standard
severity-class estimate `E X ≤ q*d/r` gives the claimed bound

`P(e finishes red, good) ≤ 2⁻ˢ exp(M) q*d/r`.

The lemmas below also formalize the two elementary combinatorial steps which
produce the severity-class estimate: severity vertices inject into their
certifying threat edges, and rank-wise bounds sum with cost `d/j`.
-/

namespace DGKFixedEdge

/-- The real number denoted informally by `2⁻ⁿ`. -/
noncomputable def invTwoPow (n : ℕ) : ℝ := ((2 : ℝ)⁻¹) ^ n

lemma invTwoPow_nonneg (n : ℕ) : 0 ≤ invTwoPow n := by
  unfold invTwoPow
  exact pow_nonneg (inv_nonneg.mpr (by positivity)) n

/-- For `x ≥ 0`, the exponential excess is bounded by its tangent bound
at the right endpoint: `exp x - 1 ≤ x * exp M` whenever `x ≤ M`. -/
lemma exp_sub_one_le_mul_exp_of_nonneg_of_le {x M : ℝ}
    (hx : 0 ≤ x) (hxM : x ≤ M) :
    Real.exp x - 1 ≤ x * Real.exp M := by
  have hneg := Real.add_one_le_exp (-x)
  have hmul := mul_le_mul_of_nonneg_left hneg (Real.exp_pos x).le
  have hcancel : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]
    simp
  have hlocal : Real.exp x - 1 ≤ x * Real.exp x := by
    rw [hcancel] at hmul
    nlinarith
  have hexp : Real.exp x ≤ Real.exp M := Real.exp_le_exp.mpr hxM
  exact hlocal.trans (mul_le_mul_of_nonneg_left hexp hx)

/-- The pointwise product/exponential estimate used for one exposed outside
configuration. -/
lemma prod_one_add_sub_one_le_exp_cap_mul_sum
    {V : Type*} (edge : Finset V) (penalty : V → ℝ) {M : ℝ}
    (hpenalty : ∀ v ∈ edge, 0 ≤ penalty v)
    (hcap : ∑ v ∈ edge, penalty v ≤ M) :
    (∏ v ∈ edge, (1 + penalty v)) - 1 ≤
      Real.exp M * ∑ v ∈ edge, penalty v := by
  let X : ℝ := ∑ v ∈ edge, penalty v
  have hX : 0 ≤ X := Finset.sum_nonneg fun v hv ↦ hpenalty v hv
  have hprod :
      ∏ v ∈ edge, (1 + penalty v) ≤ Real.exp X := by
    calc
      ∏ v ∈ edge, (1 + penalty v) ≤
          ∏ v ∈ edge, Real.exp (penalty v) := by
        exact Finset.prod_le_prod
          (fun v hv ↦ add_nonneg zero_le_one (hpenalty v hv))
          (fun v _ ↦ (add_comm 1 (penalty v)).le.trans
            (Real.add_one_le_exp (penalty v)))
      _ = Real.exp X := by
        simpa only [X] using (Real.exp_sum edge penalty).symm
  calc
    (∏ v ∈ edge, (1 + penalty v)) - 1 ≤ Real.exp X - 1 := sub_le_sub_right hprod 1
    _ ≤ X * Real.exp M :=
      exp_sub_one_le_mul_exp_of_nonneg_of_le hX hcap
    _ = Real.exp M * ∑ v ∈ edge, penalty v := by
      simp only [X]
      ring

/-! ## Threat certificates and severity classes -/

/-! ## Fixed-edge probability estimates -/

/-! ## Uniform finite-probability-space interfaces

The Beck development uses Mathlib's `𝔼` notation on the finite type of DGK
trials.  The following two wrappers are the forms intended for direct use
there.  In particular, no conversion to an explicitly weighted `Finset` is
needed at the call site. -/

end DGKFixedEdge

/-! ### Upstream module `ErdosProblems/Erdos1027/DGKFiber.lean` -/

/-!
# Conditional and averaged fixed-edge fiber estimates

This file packages the exact product count in `DGKCounts` in the form used
after all coordinates outside a fixed edge have been exposed.  The caller
only has to prove that its actual final-edge event is contained in the
coordinatewise target-or-exceptional event.  The exceptional priority
density at a vertex may be bounded by an arbitrary nonnegative penalty.

If the sum of those penalties is at most `M`, the conditional probability is
at most

`2 ^ (-|edge|) * exp M * (sum of the penalties)`.

The last theorem averages this pointwise fiber estimate over the exposed
outside coordinates.  The module is deliberately independent of the
particular recolouring algorithm: `DGKPropertyB` supplies the deterministic
fiber inclusion and the threat-load estimates.
-/

namespace DGKFiber

open scoped BigOperators
open Erdos1027.FiniteExpect

/-- Conditional fixed-edge estimate on one exposed fiber.

`high v` is the set of exceptional priority labels at `v`.  The hypothesis
`hdensity` allows those exact rational densities to be enlarged to the real
penalties used by the analytic part of the DGK proof. -/
theorem conditional_indicator_le_exp_penalty
    {V : Type*} [DecidableEq V]
    (edge : Finset V) {N : ℕ} (hN : 0 < N) (target : Bool)
    (high : V → Finset (Fin N)) (penalty : V → ℝ) (M : ℝ)
    (event : Erdos1027.DGKCounts.EdgeLabels edge N → Prop)
    (hevent : ∀ assignment, event assignment →
      assignment ∈ Erdos1027.DGKCounts.conditionalThreatAssignments
        edge N target high)
    (hdensity : ∀ v : ↥edge,
      ((high v).card : ℝ) / N ≤ penalty v)
    (hpenalty : ∀ v : ↥edge, 0 ≤ penalty v)
    (hcap : ∑ v ∈ edge, penalty v ≤ M) :
    (((𝔼 assignment : Erdos1027.DGKCounts.EdgeLabels edge N,
        indicator (event assignment)) : ℚ) : ℝ) ≤
      Erdos1027.DGKFixedEdge.invTwoPow edge.card * Real.exp M *
        ∑ v ∈ edge, penalty v := by
  classical
  have hcountQ :=
    Erdos1027.DGKCounts.expect_indicator_event_le_conditionalThreat
      edge hN target high event hevent
  have hcountR :
      (((𝔼 assignment : Erdos1027.DGKCounts.EdgeLabels edge N,
          indicator (event assignment)) : ℚ) : ℝ) ≤
        (((((1 : ℚ) / 2) ^ edge.card) *
          ((∏ v : ↥edge,
              (1 + ((high v).card : ℚ) / N)) - 1) : ℚ) : ℝ) := by
    exact (Rat.cast_le (K := ℝ)).2 hcountQ
  have hcastProduct :
      (((((1 : ℚ) / 2) ^ edge.card) *
          ((∏ v : ↥edge,
              (1 + ((high v).card : ℚ) / N)) - 1) : ℚ) : ℝ) =
        Erdos1027.DGKFixedEdge.invTwoPow edge.card *
          ((∏ v : ↥edge,
              (1 + ((high v).card : ℝ) / N)) - 1) := by
    norm_num [Erdos1027.DGKFixedEdge.invTwoPow]
  rw [hcastProduct] at hcountR
  have hprod :
      (∏ v : ↥edge, (1 + ((high v).card : ℝ) / N)) ≤
        ∏ v : ↥edge, (1 + penalty v) := by
    apply Finset.prod_le_prod
    · intro v hv
      positivity
    · intro v hv
      simpa [add_comm] using add_le_add_left (hdensity v) 1
  have hproductBound :
      Erdos1027.DGKFixedEdge.invTwoPow edge.card *
          ((∏ v : ↥edge,
              (1 + ((high v).card : ℝ) / N)) - 1) ≤
        Erdos1027.DGKFixedEdge.invTwoPow edge.card *
          ((∏ v : ↥edge, (1 + penalty v)) - 1) := by
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hprod 1)
      (Erdos1027.DGKFixedEdge.invTwoPow_nonneg _)
  have hexponential :
      (∏ v : ↥edge, (1 + penalty v)) - 1 ≤
        Real.exp M * ∑ v ∈ edge, penalty v := by
    rw [Finset.prod_coe_sort edge (fun v ↦ 1 + penalty v)]
    exact Erdos1027.DGKFixedEdge.prod_one_add_sub_one_le_exp_cap_mul_sum
      edge penalty (fun v hv ↦ hpenalty ⟨v, hv⟩) hcap
  calc
    (((𝔼 assignment : Erdos1027.DGKCounts.EdgeLabels edge N,
        indicator (event assignment)) : ℚ) : ℝ) ≤
        Erdos1027.DGKFixedEdge.invTwoPow edge.card *
          ((∏ v : ↥edge,
              (1 + ((high v).card : ℝ) / N)) - 1) := hcountR
    _ ≤ Erdos1027.DGKFixedEdge.invTwoPow edge.card *
          ((∏ v : ↥edge, (1 + penalty v)) - 1) := hproductBound
    _ ≤ Erdos1027.DGKFixedEdge.invTwoPow edge.card *
          (Real.exp M * ∑ v ∈ edge, penalty v) :=
      mul_le_mul_of_nonneg_left hexponential
        (Erdos1027.DGKFixedEdge.invTwoPow_nonneg _)
    _ = Erdos1027.DGKFixedEdge.invTwoPow edge.card * Real.exp M *
          ∑ v ∈ edge, penalty v := by ring

/-- The conditional estimate stated for an actual global event after one
outside assignment has been exposed. -/
theorem exposed_fiber_indicator_le_exp_penalty
    {V : Type*} [Fintype V] [DecidableEq V]
    (edge : Finset V) {N : ℕ} (hN : 0 < N) (target : Bool)
    (outside : Erdos1027.FiniteExposure.OutsideAssignment
      (A := Bool × Fin N) edge)
    (high : V → Finset (Fin N)) (penalty : V → ℝ) (M : ℝ)
    (event : (V → Bool × Fin N) → Prop)
    (hevent : ∀ inside,
      event (Erdos1027.FiniteExposure.glue edge outside inside) →
        inside ∈ Erdos1027.DGKCounts.conditionalThreatAssignments
          edge N target high)
    (hdensity : ∀ v : ↥edge,
      ((high v).card : ℝ) / N ≤ penalty v)
    (hpenalty : ∀ v : ↥edge, 0 ≤ penalty v)
    (hcap : ∑ v ∈ edge, penalty v ≤ M) :
    (((𝔼 inside : Erdos1027.FiniteExposure.InsideAssignment
          (A := Bool × Fin N) edge,
        indicator (event
          (Erdos1027.FiniteExposure.glue edge outside inside))) : ℚ) : ℝ) ≤
      Erdos1027.DGKFixedEdge.invTwoPow edge.card * Real.exp M *
        ∑ v ∈ edge, penalty v := by
  classical
  exact conditional_indicator_le_exp_penalty edge hN target high penalty M
    (fun inside ↦ event
      (Erdos1027.FiniteExposure.glue edge outside inside))
    hevent hdensity hpenalty hcap

/-- Average a conditional fixed-edge estimate over all exposed outside
assignments.  This is the tower-property step needed after
`exposed_fiber_indicator_le_exp_penalty`.

The hypothesis `hfiber` may come directly from that theorem, while
`hexpectedPenalty` is the separate expected threat-load estimate. -/
theorem global_indicator_le_of_exposed_fiber_penalty
    {V : Type*} [Fintype V] [DecidableEq V]
    (edge : Finset V) {N : ℕ}
    (event : (V → Bool × Fin N) → Prop)
    (penaltySum : Erdos1027.FiniteExposure.OutsideAssignment
      (A := Bool × Fin N) edge → ℝ)
    (M expectedPenaltyBound : ℝ)
    (hfiber : ∀ outside,
      (((𝔼 inside : Erdos1027.FiniteExposure.InsideAssignment
            (A := Bool × Fin N) edge,
          indicator (event
            (Erdos1027.FiniteExposure.glue edge outside inside))) : ℚ) : ℝ) ≤
        Erdos1027.DGKFixedEdge.invTwoPow edge.card * Real.exp M *
          penaltySum outside)
    (hexpectedPenalty :
      (𝔼 outside : Erdos1027.FiniteExposure.OutsideAssignment
        (A := Bool × Fin N) edge, penaltySum outside) ≤
          expectedPenaltyBound) :
    (((𝔼 w : V → Bool × Fin N, indicator (event w)) : ℚ) : ℝ) ≤
      Erdos1027.DGKFixedEdge.invTwoPow edge.card * Real.exp M *
        expectedPenaltyBound := by
  classical
  let C : ℝ :=
    Erdos1027.DGKFixedEdge.invTwoPow edge.card * Real.exp M
  have hC : 0 ≤ C :=
    mul_nonneg (Erdos1027.DGKFixedEdge.invTwoPow_nonneg _)
      (Real.exp_pos _).le
  calc
    (((𝔼 w : V → Bool × Fin N, indicator (event w)) : ℚ) : ℝ) =
        𝔼 outside : Erdos1027.FiniteExposure.OutsideAssignment
            (A := Bool × Fin N) edge,
          (((𝔼 inside : Erdos1027.FiniteExposure.InsideAssignment
              (A := Bool × Fin N) edge,
            indicator (event
              (Erdos1027.FiniteExposure.glue edge outside inside))) : ℚ) : ℝ) := by
      simp only [indicator]
      rw [Erdos1027.FiniteExposure.expect_event_indicator_eq_expect_fiber]
      exact algebraMap.coe_expect
        (M := ℚ) (N := ℝ) Finset.univ
        (fun outside : Erdos1027.FiniteExposure.OutsideAssignment
            (A := Bool × Fin N) edge ↦
          (𝔼 inside : Erdos1027.FiniteExposure.InsideAssignment
              (A := Bool × Fin N) edge,
            (if event
              (Erdos1027.FiniteExposure.glue edge outside inside)
             then 1 else 0 : ℚ)))
    _ ≤ 𝔼 outside : Erdos1027.FiniteExposure.OutsideAssignment
            (A := Bool × Fin N) edge,
          C * penaltySum outside := by
      apply Finset.expect_le_expect
      intro outside _
      simpa [C, mul_assoc] using hfiber outside
    _ = C * (𝔼 outside : Erdos1027.FiniteExposure.OutsideAssignment
            (A := Bool × Fin N) edge, penaltySum outside) := by
      exact (Finset.mul_expect Finset.univ penaltySum C).symm
    _ ≤ C * expectedPenaltyBound :=
      mul_le_mul_of_nonneg_left hexpectedPenalty hC
    _ = Erdos1027.DGKFixedEdge.invTwoPow edge.card * Real.exp M *
          expectedPenaltyBound := by rfl

end DGKFiber

/-! ### Upstream module `ErdosProblems/Erdos1027/DGKAnalytic.lean` -/

/-!
# Elementary analytic estimates for the DGK argument

This file collects the small, wholly finite estimates used by the
Duraj--Gutowski--Kozik part of the proof of Erdős Problem 1027.  Keeping these
lemmas independent of the hypergraph development makes both their hypotheses
and their use in finite probability spaces explicit.
-/

namespace DGKAnalytic

/-! ## Markov's inequality on a finite set -/

/-! ## Finite products and exponentials -/

/-- A monotone variant useful when an exponential's argument is bounded by an
explicit natural-number cap. -/
lemma exp_le_three_pow_of_le_natCast {x : ℝ} {n : ℕ} (hx : x ≤ n) :
    Real.exp x ≤ (3 : ℝ) ^ n := by
  refine (Real.exp_le_exp.mpr hx).trans ?_
  rw [show (n : ℝ) = (n : ℝ) * 1 by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le n

/-! ## A rational finite-decay estimate -/

/-- The real version of the elementary decay estimate
`(1 - d / j)^j ≤ 1 / (d + 1)` for `d ≤ j`.

The degenerate case `j = 0` is separated.  Otherwise `1 - d/j` is
nonnegative, it is at most `exp (-d/j)`, and raising this inequality to the
`j`-th power gives `exp (-d)`.  Finally `1 + d ≤ exp d`. -/
lemma one_sub_div_pow_le_inv_add_one_real (d j : ℕ) (hdj : d ≤ j) :
    (1 - (d : ℝ) / j) ^ j ≤ 1 / ((d : ℝ) + 1) := by
  by_cases hj : j = 0
  · subst j
    have hd : d = 0 := Nat.eq_zero_of_le_zero hdj
    subst d
    norm_num
  · have hjpos : (0 : ℝ) < j := by positivity
    have hratio : (0 : ℝ) ≤ (d : ℝ) / j := by positivity
    have hratio_le : (d : ℝ) / j ≤ 1 := by
      rw [div_le_one hjpos]
      exact_mod_cast hdj
    have hbase : 0 ≤ 1 - (d : ℝ) / j := sub_nonneg.mpr hratio_le
    have hbase_exp : 1 - (d : ℝ) / j ≤ Real.exp (-((d : ℝ) / j)) := by
      simpa [sub_eq_add_neg, add_comm] using
        Real.add_one_le_exp (-((d : ℝ) / j))
    have hpow :
        (1 - (d : ℝ) / j) ^ j ≤ (Real.exp (-((d : ℝ) / j))) ^ j :=
      pow_le_pow_left₀ hbase hbase_exp j
    have hexp_pow :
        (Real.exp (-((d : ℝ) / j))) ^ j = Real.exp (-(d : ℝ)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
    have hden_exp : (d : ℝ) + 1 ≤ Real.exp (d : ℝ) :=
      Real.add_one_le_exp (d : ℝ)
    have hdenpos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hinv : Real.exp (-(d : ℝ)) ≤ 1 / ((d : ℝ) + 1) := by
      rw [Real.exp_neg, one_div]
      exact (inv_le_inv₀ (Real.exp_pos _) hdenpos).mpr hden_exp
    exact hpow.trans (hexp_pow.le.trans hinv)

/-- Rational form of the same estimate.  This avoids introducing real-valued
probabilities in finite rational calculations. -/
lemma one_sub_div_pow_le_inv_add_one_rat (d j : ℕ) (hdj : d ≤ j) :
    (1 - (d : ℚ) / j) ^ j ≤ 1 / ((d : ℚ) + 1) := by
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact one_sub_div_pow_le_inv_add_one_real d j hdj

end DGKAnalytic

/-! ### Upstream module `ErdosProblems/Erdos1027/DGKBadEvents.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# The two elementary DGK bad events

This file gives concrete finite-probability estimates for the first two bad
events in the Duraj--Gutowski--Kozik recolouring argument.

* `hasLightEdge_lt_one_over_128` is the union bound for an initially
  monochromatic edge all of whose priorities miss its high window.
* `almostPairMass_bad_le_one_eighth` is the Markov estimate for the
  size-normalized number of pairs `(e,v)` for which `e.erase v` is initially
  monochromatic.

The second statistic is defined directly on the common finite
colour--priority outcome space.  Its expectation is proved exactly equal to
twice the doubled Boolean weight `q(H)`; no independence or probability
claim is left implicit.
-/

open scoped BigOperators

namespace DGKBadEvents

open Erdos1027.FiniteExpect

abbrev Hypergraph (V : Type*) := Finset (Finset V)

/-! ## The light-edge event -/

/-- A light edge is initially monochromatic and all its priorities lie below
the high interval of density `d / |e|`. -/
def LightEdge {V : Type*} {N : ℕ} (d : ℕ)
    (w : DGKPriorities.Outcome V N) (e : Finset V) : Prop :=
  DGKPriorities.InitiallyMonochromatic w e ∧
    DGKPriorities.AllLow d e.card w e

/-- Some edge of `H` is light. -/
def HasLightEdge {V : Type*} {N : ℕ} (H : Hypergraph V) (d : ℕ)
    (w : DGKPriorities.Outcome V N) : Prop :=
  ∃ e ∈ H, LightEdge d w e

/-- The probability of one light edge is its doubled Boolean-weight summand
divided by at least `d+1`. -/
lemma expect_indicator_lightEdge_le
    {V : Type*} [Fintype V] [DecidableEq V]
    {N d : ℕ} (hN : 0 < N) (e : Finset V)
    (hdiv : e.card ∣ N) (hdcard : d ≤ e.card) :
    (𝔼 w : DGKPriorities.Outcome V N, indicator (LightEdge d w e)) ≤
      (2 : ℚ) ^ (1 - (e.card : ℤ)) / ((d : ℚ) + 1) := by
  classical
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hecard : 0 < e.card := Nat.pos_of_dvd_of_pos hdiv hN
  have he : e.Nonempty := Finset.card_pos.mp hecard
  rw [show (𝔼 w : DGKPriorities.Outcome V N, indicator (LightEdge d w e)) =
      (2 : ℚ) ^ (1 - (e.card : ℤ)) *
        (1 - (d : ℚ) / e.card) ^ e.card by
    simpa [LightEdge] using
      DGKPriorities.expect_indicator_initiallyMonochromatic_and_allLow
        hN hdcard hdiv e rfl he]
  simpa [div_eq_mul_inv, one_div] using
    mul_le_mul_of_nonneg_left
      (DGKAnalytic.one_sub_div_pow_le_inv_add_one_rat d e.card hdcard)
      (zpow_nonneg (by norm_num : (0 : ℚ) ≤ 2) _)

private lemma two_zpow_neg_eq_zpow_one_sub (k : ℕ) :
    2 * (2 : ℚ) ^ (-(k : ℤ)) = (2 : ℚ) ^ (1 - (k : ℤ)) := by
  rw [zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one]
  rw [zpow_neg]
  ring

/-- General rational union bound for light edges. -/
theorem expect_indicator_hasLightEdge_le
    {V : Type*} [Fintype V] [DecidableEq V]
    {N d : ℕ} (H : Hypergraph V) (hN : 0 < N)
    (hdiv : ∀ e ∈ H, e.card ∣ N) (hmin : ∀ e ∈ H, d ≤ e.card) :
    (𝔼 w : DGKPriorities.Outcome V N, indicator (HasLightEdge H d w)) ≤
      DGKWeight.qWeightQ H / ((d : ℚ) + 1) := by
  classical
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  calc
    (𝔼 w : DGKPriorities.Outcome V N, indicator (HasLightEdge H d w)) ≤
        ∑ e ∈ H,
          𝔼 w : DGKPriorities.Outcome V N, indicator (LightEdge d w e) := by
      simpa [HasLightEdge] using
        expect_indicator_biExists_le_sum H (fun e w ↦ LightEdge d w e)
    _ ≤ ∑ e ∈ H,
        (2 : ℚ) ^ (1 - (e.card : ℤ)) / ((d : ℚ) + 1) := by
      exact Finset.sum_le_sum fun e he ↦
        expect_indicator_lightEdge_le hN e (hdiv e he) (hmin e he)
    _ = DGKWeight.qWeightQ H / ((d : ℚ) + 1) := by
      rw [← Finset.sum_div]
      congr 1
      unfold DGKWeight.qWeightQ DGKWeight.booleanWeightQ
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      exact (two_zpow_neg_eq_zpow_one_sub e.card).symm

private lemma Q_div_128Q_add_one_lt_one_over_128 (Q : ℕ) (hQ : 0 < Q) :
    (Q : ℚ) / ((128 * Q : ℕ) + 1) < (1 : ℚ) / 128 := by
  have hden : (0 : ℚ) < ((128 * Q : ℕ) + 1) := by positivity
  rw [div_lt_iff₀ hden]
  norm_num [div_eq_mul_inv]
  linarith

/-- For the standard choice `d = 128 Q`, the first bad event has probability
strictly below `1/128`, hence in particular below `1/64`. -/
theorem hasLightEdge_lt_one_over_128
    {V : Type*} [Fintype V] [DecidableEq V]
    {N Q : ℕ} (H : Hypergraph V) (hN : 0 < N) (hQ : 0 < Q)
    (hdiv : ∀ e ∈ H, e.card ∣ N)
    (hmin : ∀ e ∈ H, 128 * Q ≤ e.card)
    (hq : DGKWeight.qWeightQ H ≤ Q) :
    (𝔼 w : DGKPriorities.Outcome V N,
        indicator (HasLightEdge H (128 * Q) w)) < (1 : ℚ) / 128 := by
  calc
    (𝔼 w : DGKPriorities.Outcome V N,
        indicator (HasLightEdge H (128 * Q) w)) ≤
        DGKWeight.qWeightQ H / (((128 * Q : ℕ) : ℚ) + 1) :=
      expect_indicator_hasLightEdge_le H hN hdiv hmin
    _ ≤ (Q : ℚ) / (((128 * Q : ℕ) : ℚ) + 1) := by
      exact div_le_div_of_nonneg_right hq (by positivity)
    _ < (1 : ℚ) / 128 := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
        Q_div_128Q_add_one_lt_one_over_128 Q hQ

/-! ## Marginalizing away the priorities -/

/-- The Boolean colouring contained in a colour--priority outcome. -/
def initialColour {V : Type*} {N : ℕ}
    (w : DGKPriorities.Outcome V N) : V → Bool :=
  fun v ↦ DGKPriorities.colour w v

/-- A statistic depending only on the initial colours has the same
expectation on the colour--priority product space as on fair Boolean
colourings. -/
theorem expect_colourStatistic
    {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ} (hN : 0 < N)
    (f : (V → Bool) → ℚ) :
    (𝔼 w : DGKPriorities.Outcome V N, f (initialColour w)) =
      𝔼 χ : V → Bool, f χ := by
  classical
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  let e := Equiv.arrowProdEquivProdArrow V
    (fun _ : V ↦ Bool) (fun _ : V ↦ Fin N)
  calc
    (𝔼 w : DGKPriorities.Outcome V N, f (initialColour w)) =
        𝔼 p : (V → Bool) × (V → Fin N), f p.1 := by
          apply Fintype.expect_equiv e
          intro w
          rfl
    _ = 𝔼 χ : V → Bool, 𝔼 _priority : V → Fin N, f χ := by
          simpa only [Finset.univ_product_univ] using
            (Finset.expect_product
              (Finset.univ : Finset (V → Bool))
              (Finset.univ : Finset (V → Fin N))
              (fun p : (V → Bool) × (V → Fin N) ↦ f p.1))
    _ = 𝔼 χ : V → Bool, f χ := by simp

/-! ## Almost-monochromatic pairs -/

/-- Deleting the distinguished vertex makes the rest of the edge
monochromatic in the initial colouring. -/
def AlmostMonoAt {V : Type*} [DecidableEq V]
    (χ : V → Bool) (e : Finset V) (v : V) : Prop :=
  IsMonochromatic (e.erase v) χ

/-- The size-normalized number of almost-monochromatic pairs `(e,v)`, with
exact rational values. -/
noncomputable def almostPairMassQ {V : Type*} [DecidableEq V]
    (H : Hypergraph V) (χ : V → Bool) : ℚ :=
  ∑ e ∈ H, ∑ v ∈ e,
    indicator (AlmostMonoAt χ e v) / (e.card : ℚ)

lemma almostPairMassQ_nonneg {V : Type*} [DecidableEq V]
    (H : Hypergraph V) (χ : V → Bool) :
    0 ≤ almostPairMassQ H χ := by
  unfold almostPairMassQ
  exact Finset.sum_nonneg fun e _ ↦ Finset.sum_nonneg fun v _ ↦
    div_nonneg (indicator_nonneg _) (by positivity)

/-- Exact one-pair expectation. -/
lemma expect_indicator_almostMonoAt
    {V : Type*} [Fintype V] [DecidableEq V]
    (e : Finset V) {v : V} (hv : v ∈ e) (he : 2 ≤ e.card) :
    (𝔼 χ : V → Bool, indicator (AlmostMonoAt χ e v)) =
      2 / (2 : ℚ) ^ (e.card - 1) := by
  have herase : (e.erase v).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hv]
    omega
  simpa [AlmostMonoAt, Finset.card_erase_of_mem hv] using
    (expect_indicator_isMonochromatic (e.erase v) herase)

private lemma four_mul_zpow_neg_eq_two_div_pow_pred (j : ℕ) (hj : 1 ≤ j) :
    4 * (2 : ℚ) ^ (-(j : ℤ)) = 2 / (2 : ℚ) ^ (j - 1) := by
  rw [zpow_neg, zpow_natCast]
  rw [show j = (j - 1) + 1 by omega, pow_succ]
  field_simp
  rw [show j - 1 + 1 - 1 = j - 1 by omega]
  norm_num
  ring

/-- The exact first-moment identity behind the second DGK bad event.

The right side is twice `q(H)`: for a `j`-edge, each of its `j` possible
distinguished vertices has probability `2^(2-j)`, and the statistic gives
each pair weight `1/j`. -/
theorem expect_almostPairMassQ
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (hmin : ∀ e ∈ H, 2 ≤ e.card) :
    (𝔼 χ : V → Bool, almostPairMassQ H χ) =
      2 * DGKWeight.qWeightQ H := by
  classical
  unfold almostPairMassQ
  rw [Finset.expect_sum_comm]
  simp_rw [Finset.expect_sum_comm]
  calc
    (∑ e ∈ H, ∑ v ∈ e,
        𝔼 χ : V → Bool,
          indicator (AlmostMonoAt χ e v) / (e.card : ℚ)) =
        ∑ e ∈ H, 2 / (2 : ℚ) ^ (e.card - 1) := by
      apply Finset.sum_congr rfl
      intro e heH
      have hepos : (e.card : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le (by omega) (hmin e heH)))
      calc
        (∑ v ∈ e,
            𝔼 χ : V → Bool,
              indicator (AlmostMonoAt χ e v) / (e.card : ℚ)) =
            ∑ v ∈ e,
              (𝔼 χ : V → Bool,
                indicator (AlmostMonoAt χ e v)) / (e.card : ℚ) := by
                  apply Finset.sum_congr rfl
                  intro v hv
                  rw [Finset.expect_div]
        _ = ∑ _v ∈ e,
              (2 / (2 : ℚ) ^ (e.card - 1)) / (e.card : ℚ) := by
                apply Finset.sum_congr rfl
                intro v hv
                rw [expect_indicator_almostMonoAt e hv (hmin e heH)]
        _ = 2 / (2 : ℚ) ^ (e.card - 1) := by
              simp only [Finset.sum_const, nsmul_eq_mul]
              field_simp [hepos]
    _ = 2 * DGKWeight.qWeightQ H := by
      calc
        (∑ e ∈ H, 2 / (2 : ℚ) ^ (e.card - 1)) =
            ∑ e ∈ H, 4 * (2 : ℚ) ^ (-(e.card : ℤ)) := by
          apply Finset.sum_congr rfl
          intro e heH
          have hecard := hmin e heH
          exact (four_mul_zpow_neg_eq_two_div_pow_pred e.card
            (by omega : 1 ≤ e.card)).symm
        _ = 4 * DGKWeight.booleanWeightQ H := by
          unfold DGKWeight.booleanWeightQ
          rw [Finset.mul_sum]
        _ = 2 * DGKWeight.qWeightQ H := by
          unfold DGKWeight.qWeightQ
          ring

/-- The same statistic evaluated on the initial-colour coordinate of a full
DGK outcome. -/
noncomputable def outcomeAlmostPairMassQ {V : Type*} [DecidableEq V] {N : ℕ}
    (H : Hypergraph V) (w : DGKPriorities.Outcome V N) : ℚ :=
  almostPairMassQ H (initialColour w)

lemma outcomeAlmostPairMassQ_nonneg {V : Type*} [DecidableEq V] {N : ℕ}
    (H : Hypergraph V) (w : DGKPriorities.Outcome V N) :
    0 ≤ outcomeAlmostPairMassQ H w :=
  almostPairMassQ_nonneg H (initialColour w)

/-- Exact expectation on the full finite colour--priority sample space. -/
theorem expect_outcomeAlmostPairMassQ
    {V : Type*} [Fintype V] [DecidableEq V]
    {N : ℕ} (hN : 0 < N) (H : Hypergraph V)
    (hmin : ∀ e ∈ H, 2 ≤ e.card) :
    (𝔼 w : DGKPriorities.Outcome V N, outcomeAlmostPairMassQ H w) =
      2 * DGKWeight.qWeightQ H := by
  unfold outcomeAlmostPairMassQ
  rw [expect_colourStatistic hN (almostPairMassQ H)]
  exact expect_almostPairMassQ H hmin

/-- Generic rational Markov estimate for the almost-pair mass. -/
theorem expect_indicator_outcomeAlmostPairMassQ_ge_le
    {V : Type*} [Fintype V] [DecidableEq V]
    {N : ℕ} (hN : 0 < N) (H : Hypergraph V)
    (hmin : ∀ e ∈ H, 2 ≤ e.card) {a : ℚ} (ha : 0 < a) :
    (𝔼 w : DGKPriorities.Outcome V N,
        indicator (a ≤ outcomeAlmostPairMassQ H w)) ≤
      (2 * DGKWeight.qWeightQ H) / a := by
  calc
    (𝔼 w : DGKPriorities.Outcome V N,
        indicator (a ≤ outcomeAlmostPairMassQ H w)) ≤
        (𝔼 w : DGKPriorities.Outcome V N,
          outcomeAlmostPairMassQ H w) / a :=
      expect_indicator_le_of_pos (outcomeAlmostPairMassQ H) a ha
        (outcomeAlmostPairMassQ_nonneg H)
    _ = (2 * DGKWeight.qWeightQ H) / a := by
      rw [expect_outcomeAlmostPairMassQ hN H hmin]

/-- At cutoff `16Q`, the concrete almost-pair bad event has probability at
most `1/8`. -/
theorem almostPairMass_bad_le_one_eighth
    {V : Type*} [Fintype V] [DecidableEq V]
    {N Q : ℕ} (H : Hypergraph V) (hN : 0 < N) (hQ : 0 < Q)
    (hmin : ∀ e ∈ H, 2 ≤ e.card)
    (hq : DGKWeight.qWeightQ H ≤ Q) :
    (𝔼 w : DGKPriorities.Outcome V N,
        indicator (((16 * Q : ℕ) : ℚ) ≤ outcomeAlmostPairMassQ H w)) ≤
      (1 : ℚ) / 8 := by
  calc
    (𝔼 w : DGKPriorities.Outcome V N,
        indicator (((16 * Q : ℕ) : ℚ) ≤ outcomeAlmostPairMassQ H w)) ≤
        (2 * DGKWeight.qWeightQ H) / (16 * Q : ℕ) :=
      expect_indicator_outcomeAlmostPairMassQ_ge_le hN H hmin (by positivity)
    _ ≤ (2 * (Q : ℚ)) / (16 * Q : ℕ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hq (by norm_num)
    _ = (1 : ℚ) / 8 := by
      have hQr : (Q : ℚ) ≠ 0 := by positivity
      field_simp [hQr]
      push_cast
      ring

end DGKBadEvents

end

/-! ### Upstream module `ErdosProblems/Erdos1027/DGKUnion.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Global finite-probability bookkeeping for the DGK argument

The fixed-edge part of the Duraj--Gutowski--Kozik proof is local.  This file
contains the remaining global bookkeeping:

* a union bound for initially monochromatic edges whose priorities are all
  below their edge-dependent high window;
* the Markov estimate for the almost-monochromatic mass;
* the union over the two final colours and all edges;
* the elementary numerical comparison which makes the sum of the three bad
  probabilities strictly smaller than one; and
* extraction of an outcome whose final Boolean colouring is proper.

Everything is phrased on finite uniform sample spaces.  The Markov and
fixed-edge interfaces are deliberately abstract, so this module does not
depend on the implementation of `almostMass` or of the greedy algorithm.
-/

open scoped BigOperators

namespace DGKUnion

open Erdos1027.FiniteExpect

attribute [local instance] Classical.propDecidable

abbrev Hypergraph (V : Type*) := Finset (Finset V)

/-! ## Real indicators and finite union/Markov bounds -/

/-- The real-valued indicator of a proposition. -/
noncomputable def realIndicator (P : Prop) : ℝ := if P then 1 else 0

@[simp] lemma realIndicator_of_true {P : Prop} (hP : P) :
    realIndicator P = 1 := by
  simp [realIndicator, hP]

@[simp] lemma realIndicator_of_false {P : Prop} (hP : ¬P) :
    realIndicator P = 0 := by
  simp [realIndicator, hP]

lemma realIndicator_nonneg (P : Prop) : 0 ≤ realIndicator P := by
  unfold realIndicator
  split <;> norm_num

lemma realIndicator_eq_ratCast_indicator (P : Prop) :
    realIndicator P = (indicator P : ℝ) := by
  by_cases hP : P <;> simp [realIndicator, indicator, hP]

lemma expect_realIndicator_eq_ratCast_expect_indicator
    {Ω : Type*} [Fintype Ω] (P : Ω → Prop) :
    (𝔼 ω : Ω, realIndicator (P ω)) =
      (((𝔼 ω : Ω, indicator (P ω)) : ℚ) : ℝ) := by
  classical
  simp_rw [realIndicator_eq_ratCast_indicator]
  exact (algebraMap.coe_expect (N := ℝ) Finset.univ
    (fun ω : Ω ↦ indicator (P ω))).symm

/-- Pointwise union bound for a finite family of real indicators. -/
lemma realIndicator_biExists_le_sum {ι : Type*} (I : Finset ι) (P : ι → Prop) :
    realIndicator (∃ i ∈ I, P i) ≤ ∑ i ∈ I, realIndicator (P i) := by
  classical
  by_cases h : ∃ i ∈ I, P i
  · obtain ⟨i, hi, hPi⟩ := h
    have hExists : ∃ i ∈ I, P i := ⟨i, hi, hPi⟩
    have hone : (1 : ℝ) ≤ ∑ j ∈ I, realIndicator (P j) := by
      calc
        (1 : ℝ) = realIndicator (P i) := (realIndicator_of_true hPi).symm
        _ ≤ ∑ j ∈ I, realIndicator (P j) := by
          exact Finset.single_le_sum
            (fun j _ ↦ realIndicator_nonneg (P j)) hi
    rw [realIndicator_of_true hExists]
    exact hone
  · rw [realIndicator_of_false h]
    exact Finset.sum_nonneg fun i _ ↦ realIndicator_nonneg (P i)

/-- The finite union bound on a uniform finite sample space. -/
lemma expect_realIndicator_biExists_le_sum {Ω ι : Type*} [Fintype Ω]
    (I : Finset ι) (P : ι → Ω → Prop) :
    (𝔼 ω : Ω, realIndicator (∃ i ∈ I, P i ω)) ≤
      ∑ i ∈ I, 𝔼 ω : Ω, realIndicator (P i ω) := by
  classical
  calc
    (𝔼 ω : Ω, realIndicator (∃ i ∈ I, P i ω)) ≤
        𝔼 ω : Ω, ∑ i ∈ I, realIndicator (P i ω) :=
      Finset.expect_le_expect fun ω _ ↦
        realIndicator_biExists_le_sum I (fun i ↦ P i ω)
    _ = ∑ i ∈ I, 𝔼 ω : Ω, realIndicator (P i ω) :=
      Finset.expect_sum_comm _ _ _

/-! ## Light edges -/

/-- A light edge is initially monochromatic and all its priorities lie below
the high interval of density `d / |e|`. -/
def LightEdge {V : Type*} {N : ℕ} (d : ℕ)
    (w : DGKPriorities.Outcome V N) (e : Finset V) : Prop :=
  DGKPriorities.InitiallyMonochromatic w e ∧
    DGKPriorities.AllLow d e.card w e

/-- Some edge of `H` is light. -/
def HasLightEdge {V : Type*} {N : ℕ} (H : Hypergraph V) (d : ℕ)
    (w : DGKPriorities.Outcome V N) : Prop :=
  ∃ e ∈ H, LightEdge d w e

/-! ## The almost-monochromatic-mass Markov estimate -/

/-! ## Union over final colours and edges -/

/-- The final colouring is monochromatic on `e` in the prescribed colour. -/
def FinalMonoInColour {V Ω : Type*} (finalColour : Ω → V → Bool)
    (b : Bool) (e : Finset V) (ω : Ω) : Prop :=
  ∀ v ∈ e, finalColour ω v = b

/-- Some edge finishes monochromatic, in one of the two colours. -/
def HasFinalMonochromaticEdge {V Ω : Type*} (H : Hypergraph V)
    (finalColour : Ω → V → Bool) (ω : Ω) : Prop :=
  ∃ b : Bool, ∃ e ∈ H, FinalMonoInColour finalColour b e ω

/-! ## The numerical endgame -/

/-- The natural-number cutoff inequality used by DGK implies that the final
monochromatic-edge error is below `1/16`. -/
lemma final_error_lt_one_sixteenth
    {Q d M r : ℕ} (hr : Q ^ 2 * d * 3 ^ M * 16 < r) :
    ((Q : ℝ) ^ 2 * d * 3 ^ M) / r < (1 : ℝ) / 16 := by
  have hrpos : (0 : ℝ) < r := by
    exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hr)
  rw [div_lt_div_iff₀ hrpos (by norm_num : (0 : ℝ) < 16)]
  norm_num
  exact_mod_cast hr

/-! ## Extraction of a good outcome -/

/-- If a bad event has probability strictly below one on a nonempty finite
uniform sample space, some outcome avoids it. -/
theorem exists_not_bad_of_expect_lt_one
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (Bad : Ω → Prop)
    (hbad : (𝔼 ω : Ω, realIndicator (Bad ω)) < 1) :
    ∃ ω : Ω, ¬ Bad ω := by
  classical
  by_contra h
  push Not at h
  have hone : (𝔼 ω : Ω, realIndicator (Bad ω)) = 1 := by
    simp [realIndicator, h]
  linarith

/-- A Boolean colouring is proper when every edge contains two vertices of
different colours. -/
def ProperBooleanColouring {V : Type*} (H : Hypergraph V) (χ : V → Bool) : Prop :=
  ∀ e ∈ H, ∃ x ∈ e, ∃ y ∈ e, χ x ≠ χ y

lemma properBooleanColouring_of_not_hasFinalMonochromaticEdge
    {V Ω : Type*}
    (H : Hypergraph V) (finalColour : Ω → V → Bool) (ω : Ω)
    (hω : ¬HasFinalMonochromaticEdge H finalColour ω) :
    ProperBooleanColouring H (finalColour ω) := by
  classical
  intro e he
  have hene : e.Nonempty := by
    by_contra hempty
    apply hω
    refine ⟨false, e, he, ?_⟩
    simp [FinalMonoInColour, Finset.not_nonempty_iff_eq_empty.mp hempty]
  obtain ⟨x, hxe⟩ := hene
  by_contra hdiff
  push Not at hdiff
  apply hω
  refine ⟨finalColour ω x, e, he, ?_⟩
  intro y hye
  exact hdiff y hye x hxe

/-- The final extraction step: a probability below one for the event that
some edge finishes monochromatic produces a proper Boolean colouring. -/
theorem exists_properColouring_of_finalMono_expect_lt_one
    {V Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (H : Hypergraph V) (finalColour : Ω → V → Bool)
    (hbad :
      (𝔼 ω : Ω, realIndicator (HasFinalMonochromaticEdge H finalColour ω)) < 1) :
    ∃ ω : Ω, ProperBooleanColouring H (finalColour ω) := by
  classical
  obtain ⟨ω, hω⟩ :=
    exists_not_bad_of_expect_lt_one
      (HasFinalMonochromaticEdge H finalColour) hbad
  exact ⟨ω, properBooleanColouring_of_not_hasFinalMonochromaticEdge
    H finalColour ω hω⟩

end DGKUnion

end

/-! ### Upstream module `ErdosProblems/Erdos1027/DGKPropertyB.lean` -/

/-!
# The corrected fixed-budget Property-B theorem

This file assembles the finite random-greedy argument of
Duraj--Gutowski--Kozik.  Its exported theorem is the fixed-budget input used
by the decision-tree proof of Erdős problem 1027.
-/

namespace DGKPropertyB

open scoped BigOperators
/-- The size of the top priority window in the DGK argument. -/
def priorityWindow (Q : ℕ) : ℕ := 128 * Q

/-- The Markov cutoff for the almost-monochromatic mass. -/
def almostMonoCutoff (Q : ℕ) : ℕ := 16 * Q

/-- The deterministic cap on the sum of exceptional priority densities. -/
def exponentCutoff (Q : ℕ) : ℕ :=
  priorityWindow Q * almostMonoCutoff Q

/-- A deliberately generous threshold which makes the three error terms
strictly smaller than one. -/
def dgkThreshold (Q : ℕ) : ℕ :=
  max (priorityWindow Q)
    (32 * Q ^ 2 * priorityWindow Q * 3 ^ exponentCutoff Q) + 1

abbrev Hypergraph (V : Type*) := Tree.Hypergraph V

lemma priorityWindow_lt_threshold (Q : ℕ) :
    priorityWindow Q < dgkThreshold Q := by
  simp [priorityWindow, dgkThreshold]

lemma threshold_error_bound (Q : ℕ) :
    Q ^ 2 * priorityWindow Q * 3 ^ exponentCutoff Q * 16 <
      dgkThreshold Q := by
  have h :
      Q ^ 2 * priorityWindow Q * 3 ^ exponentCutoff Q * 16 ≤
        32 * Q ^ 2 * priorityWindow Q * 3 ^ exponentCutoff Q := by
    nlinarith [Nat.zero_le (Q ^ 2 * priorityWindow Q * 3 ^ exponentCutoff Q)]
  exact h.trans_lt (by simp [dgkThreshold])

section Assembly

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {N : ℕ}

abbrev Outcome (V : Type*) (N : ℕ) := DGKOutcome.Outcome V N

/-- Project an exposed colour--priority assignment to its colour part. -/
def outsideColour {e : Finset V}
    (outside : FiniteExposure.OutsideAssignment (A := Bool × Fin N) e) :
    DGKThreatLoad.OutsideColouring e := fun v ↦ (outside v).1

/-- Project an inside assignment to its colour part. -/
def insideColour {e : Finset V}
    (inside : FiniteExposure.InsideAssignment (A := Bool × Fin N) e) :
    FiniteExposure.InsideAssignment (A := Bool) e := fun v ↦ (inside v).1

lemma initial_glue {e : Finset V}
    (outside : FiniteExposure.OutsideAssignment (A := Bool × Fin N) e)
    (inside : FiniteExposure.InsideAssignment (A := Bool × Fin N) e) :
    DGKOutcome.initial (FiniteExposure.glue e outside inside) =
      FiniteExposure.glue e (outsideColour outside) (insideColour inside) := by
  funext v
  by_cases hv : v ∈ e <;>
    simp [DGKOutcome.initial, DGKPriorities.colour, outsideColour, insideColour, hv]

/-- The possible threat edges visible from the exposed outside colours. -/
noncomputable def threatEdges (H : Hypergraph V) (e : Finset V) (target : Bool)
    (outside : DGKThreatLoad.OutsideColouring e) (v : V) : Hypergraph V :=
  by
    classical
    exact H.filter fun F ↦
      DGKThreatLoad.OutsideThreat H e target outside v F

/-- All exceptional priority values supplied by visible threat edges.  A
union is used rather than choosing one threat; the union bound on its
cardinality is exactly the focused threat load. -/
noncomputable def highUnion (H : Hypergraph V) (e : Finset V) (target : Bool)
    (outside : DGKThreatLoad.OutsideColouring e) (N d : ℕ) (v : V) :
    Finset (Fin N) :=
  (threatEdges H e target outside v).biUnion fun F ↦
    DGKPriorities.highValues N d F.card

/-- Sum of the priority-window densities at one focused vertex. -/
noncomputable def unionPenalty (H : Hypergraph V) (e : Finset V)
    (target : Bool) (outside : DGKThreatLoad.OutsideColouring e)
    (d : ℕ) (v : V) : ℝ := by
  classical
  exact ∑ F ∈ H,
    if DGKThreatLoad.OutsideThreat H e target outside v F then
      (d : ℝ) / F.card else 0

lemma unionPenalty_nonneg (H : Hypergraph V) (e : Finset V)
    (target : Bool) (outside : DGKThreatLoad.OutsideColouring e)
    (d : ℕ) (v : V) :
    0 ≤ unionPenalty H e target outside d v := by
  classical
  unfold unionPenalty
  exact Finset.sum_nonneg fun F _ ↦ by split_ifs <;> positivity

lemma card_highValues_div
    {N d j : ℕ} (hN : 0 < N) (hdj : d ≤ j) (hdiv : j ∣ N) :
    ((DGKPriorities.highValues N d j).card : ℝ) / N = (d : ℝ) / j := by
  rw [DGKPriorities.card_highValues N d j hdj, DGKPriorities.highCount]
  have hj : 0 < j := Nat.pos_of_dvd_of_pos hdiv hN
  obtain ⟨q, rfl⟩ := hdiv
  simp [hj.ne']
  have hqNat : 0 < q := Nat.pos_of_mul_pos_left hN
  have hq : (q : ℝ) ≠ 0 := by
    exact_mod_cast hqNat.ne'
  field_simp [hq]

/-- The density of the union of exceptional windows is at most the sum of
their densities. -/
lemma highUnion_density_le
    (H : Hypergraph V) (e : Finset V) (target : Bool)
    (outside : DGKThreatLoad.OutsideColouring e)
    {N d : ℕ} (hN : 0 < N)
    (hdiv : ∀ F ∈ H, F.card ∣ N)
    (hmin : ∀ F ∈ H, d ≤ F.card) (v : V) :
    ((highUnion H e target outside N d v).card : ℝ) / N ≤
      unionPenalty H e target outside d v := by
  classical
  have hcard :
      (highUnion H e target outside N d v).card ≤
        ∑ F ∈ threatEdges H e target outside v,
          (DGKPriorities.highValues N d F.card).card := by
    exact Finset.card_biUnion_le
  calc
    ((highUnion H e target outside N d v).card : ℝ) / N ≤
        ((∑ F ∈ threatEdges H e target outside v,
          (DGKPriorities.highValues N d F.card).card : ℕ) : ℝ) / N := by
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = ∑ F ∈ threatEdges H e target outside v,
          ((DGKPriorities.highValues N d F.card).card : ℝ) / N := by
      push_cast
      rw [Finset.sum_div]
    _ = ∑ F ∈ threatEdges H e target outside v,
          (d : ℝ) / F.card := by
      apply Finset.sum_congr rfl
      intro F hF
      have hFH := (Finset.mem_filter.mp hF).1
      exact card_highValues_div hN (hmin F hFH) (hdiv F hFH)
    _ = unionPenalty H e target outside d v := by
      unfold unionPenalty threatEdges
      rw [Finset.sum_filter]

lemma sum_unionPenalty_eq_outsideThreatLoad
    (H : Hypergraph V) (e : Finset V) (target : Bool)
    (outside : DGKThreatLoad.OutsideColouring e) (d : ℕ) :
    (∑ v ∈ e, unionPenalty H e target outside d v) =
      DGKThreatLoad.outsideThreatLoad H e target outside d := by
  rfl

omit [Fintype V] in
/-- The complement of the light-edge event is the deterministic `NoLight`
condition required by the greedy certificate. -/
lemma noLight_of_not_hasLightEdge
    {H : Hypergraph V} {w : Outcome V N} {d : ℕ}
    (h : ¬ DGKUnion.HasLightEdge H d w) : DGKOutcome.NoLight H w d := by
  classical
  intro F hFH hmono
  by_contra hhigh
  push Not at hhigh
  apply h
  refine ⟨F, hFH, hmono, ?_⟩
  intro v hv
  by_contra hlow
  exact hhigh v hv ((DGKPriorities.not_low_iff_high _).mp hlow)

omit [Fintype V] in
/-- The target-specific pair mass is bounded by the ordinary
almost-monochromatic pair mass used in the Markov event. -/
lemma targetAlmostMass_le_outcomeAlmostPairMass
    (H : Hypergraph V) (w : Outcome V N) (target : Bool) :
    DGKThreatLoad.targetAlmostMass H (DGKOutcome.initial w) target ≤
      (DGKBadEvents.outcomeAlmostPairMassQ H w : ℝ) := by
  classical
  unfold DGKThreatLoad.targetAlmostMass
  unfold DGKBadEvents.outcomeAlmostPairMassQ DGKBadEvents.almostPairMassQ
  push_cast
  apply Finset.sum_le_sum
  intro F hFH
  apply Finset.sum_le_sum
  intro v hvF
  by_cases ht : DGKThreatLoad.TargetAlmostAt
      (DGKOutcome.initial w) target F v
  · have ha : DGKBadEvents.AlmostMonoAt
        (DGKOutcome.initial w) F v := by
      refine ⟨!target, ?_⟩
      intro u hu
      have hue := Finset.mem_erase.mp hu
      exact ht.2 u hue.2 hue.1
    change DGKBadEvents.AlmostMonoAt
      (DGKBadEvents.initialColour w) F v at ha
    simp [ht, ha, FiniteExpect.indicator, one_div]
  · simp only [ht, if_false]
    have hind : (0 : ℚ) ≤ FiniteExpect.indicator
        (DGKBadEvents.AlmostMonoAt (DGKBadEvents.initialColour w) F v) :=
      FiniteExpect.indicator_nonneg _
    exact div_nonneg (by exact_mod_cast hind) (Nat.cast_nonneg _)

/-- The event estimated in the fixed-edge calculation: a prescribed edge
finishes in `target`, while neither of the two global preliminary bad events
occurs. -/
def ControlledFinal (H : Hypergraph V) (hne : ∀ F ∈ H, F.Nonempty)
    (Q d : ℕ) (target : Bool) (edge : Finset V) (w : Outcome V N) : Prop :=
  DGKUnion.FinalMonoInColour (fun w ↦ DGKOutcome.finalColour H w hne)
      target edge w ∧
    ¬ DGKUnion.HasLightEdge H d w ∧
    DGKBadEvents.outcomeAlmostPairMassQ H w < (16 * Q : ℕ)

omit [Fintype V] in
lemma controlledFinal_not_all_target
    {H : Hypergraph V} {hne : ∀ F ∈ H, F.Nonempty}
    {Q d : ℕ} {target : Bool} {edge : Finset V} (heH : edge ∈ H)
    {w : Outcome V N} (h : ControlledFinal H hne Q d target edge w) :
    ¬ (∀ v ∈ edge, DGKOutcome.initial w v = target) := by
  intro hinitial
  exact DGKOutcome.initiallyMonochromatic_not_finish_initialColour
    hne heH hinitial h.1

/-- The deterministic greedy certificate puts every controlled fixed-edge
outcome in the target-or-exceptional cylinder counted by `DGKCounts`. -/
lemma controlledFinal_fiber_subset
    {H : Hypergraph V} {hne : ∀ F ∈ H, F.Nonempty}
    {Q d : ℕ} {target : Bool} {edge : Finset V} (heH : edge ∈ H)
    (outside : FiniteExposure.OutsideAssignment (A := Bool × Fin N) edge)
    (inside : FiniteExposure.InsideAssignment (A := Bool × Fin N) edge)
    (h : ControlledFinal H hne Q d target edge
      (FiniteExposure.glue edge outside inside)) :
    inside ∈ DGKCounts.conditionalThreatAssignments edge N target
      (highUnion H edge target (outsideColour outside) N d) := by
  classical
  let w : Outcome V N := FiniteExposure.glue edge outside inside
  have hNoLight : DGKOutcome.NoLight H w d :=
    noLight_of_not_hasLightEdge h.2.1
  rw [DGKCounts.mem_conditionalThreatAssignments_iff]
  constructor
  · intro v
    by_cases hvtarget : DGKOutcome.initial w v = target
    · have hfirst : (inside v).1 = target := by
        simpa [w, DGKOutcome.initial, DGKPriorities.colour,
          FiniteExposure.glue_apply_of_mem, v.2] using hvtarget
      apply Finset.mem_union_left
      exact Finset.mem_product.mpr ⟨by simpa using hfirst, Finset.mem_univ _⟩
    · obtain ⟨hvS, F, hFH, hFmono, hFopp, hmax, hFflip,
          hFedge, hvHigh⟩ :=
        DGKOutcome.opposite_vertex_has_high_threat hne hNoLight h.1 v.2 hvtarget
      have hout : DGKThreatLoad.OutsideThreat H edge target
          (outsideColour outside) v F := by
        refine ⟨hFH, hFedge, ?_⟩
        intro u huF huv
        have huEdge : u ∉ edge := by
          intro hue
          have hu : u ∈ F ∩ edge := Finset.mem_inter.mpr ⟨huF, hue⟩
          rw [hFedge] at hu
          exact huv (Finset.mem_singleton.mp hu)
        have hcolour := hFopp u huF
        rw [DGKThreatLoad.exposedColour,
          FiniteExposure.glue_apply_of_not_mem
            (outsideColour outside) (fun _ ↦ target) huEdge]
        simpa [w, DGKOutcome.initial, DGKPriorities.colour, outsideColour,
          FiniteExposure.glue_apply_of_not_mem outside inside huEdge] using hcolour
      have hFmem : F ∈ threatEdges H edge target (outsideColour outside) v :=
        Finset.mem_filter.mpr ⟨hFH, hout⟩
      have hpHigh : (inside v).2 ∈ DGKPriorities.highValues N d F.card := by
        have : DGKPriorities.priority w v = (inside v).2 := by
          simp [w, DGKPriorities.priority, FiniteExposure.glue_apply_of_mem,
            v.2]
        simpa [DGKPriorities.highValues, this] using hvHigh
      have hpUnion : (inside v).2 ∈
          highUnion H edge target (outsideColour outside) N d v := by
        exact Finset.mem_biUnion.mpr ⟨F, hFmem, hpHigh⟩
      have hfirst : (inside v).1 = !target := by
        have hopp : DGKOutcome.initial w v = !target :=
          Bool.eq_not_of_ne hvtarget
        simpa [w, DGKOutcome.initial, DGKPriorities.colour,
          FiniteExposure.glue_apply_of_mem, v.2] using hopp
      apply Finset.mem_union_right
      exact Finset.mem_product.mpr ⟨by simpa using hfirst, hpUnion⟩
  · intro hall
    apply controlledFinal_not_all_target heH h
    intro v hv
    have hvall := hall ⟨v, hv⟩
    simpa [w, DGKOutcome.initial, DGKPriorities.colour,
      FiniteExposure.glue_apply_of_mem, hv] using hvall

/-- Marginalizing independent priorities does not change the expectation of
a real statistic which only sees the colour coordinates. -/
lemma expect_colourStatisticR
    {U : Type*} [Fintype U] [DecidableEq U] {N : ℕ} (hN : 0 < N)
    (f : (U → Bool) → ℝ) :
    (𝔼 w : DGKPriorities.Outcome U N,
      f (fun u ↦ DGKPriorities.colour w u)) =
      𝔼 colour : U → Bool, f colour := by
  classical
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  let e := Equiv.arrowProdEquivProdArrow U
    (fun _ : U ↦ Bool) (fun _ : U ↦ Fin N)
  calc
    (𝔼 w : DGKPriorities.Outcome U N,
        f (fun u ↦ DGKPriorities.colour w u)) =
        𝔼 p : (U → Bool) × (U → Fin N), f p.1 := by
      apply Fintype.expect_equiv e
      intro w
      rfl
    _ = 𝔼 colour : U → Bool,
          𝔼 _priority : U → Fin N, f colour := by
      simpa only [Finset.univ_product_univ] using
        (Finset.expect_product
          (Finset.univ : Finset (U → Bool))
          (Finset.univ : Finset (U → Fin N))
          (fun p : (U → Bool) × (U → Fin N) ↦ f p.1))
    _ = 𝔼 colour : U → Bool, f colour := by simp

/-- Expected sum of the exceptional-window union-bound penalties. -/
lemma expect_unionPenalty_le
    (H : Hypergraph V) (edge : Finset V) (target : Bool)
    {N d r : ℕ} (hN : 0 < N) (hr : 0 < r)
    (hmin : ∀ F ∈ H, r ≤ F.card) :
    (𝔼 outside : FiniteExposure.OutsideAssignment
        (A := Bool × Fin N) edge,
      ∑ v ∈ edge,
        unionPenalty H edge target (outsideColour outside) d v) ≤
      DGKWeight.qWeightR H * (d : ℝ) / r := by
  let f : DGKThreatLoad.OutsideColouring edge → ℝ :=
    fun outside ↦ ∑ v ∈ edge, unionPenalty H edge target outside d v
  calc
    (𝔼 outside : FiniteExposure.OutsideAssignment
        (A := Bool × Fin N) edge,
      ∑ v ∈ edge,
        unionPenalty H edge target (outsideColour outside) d v) =
        𝔼 outside : DGKThreatLoad.OutsideColouring edge, f outside := by
      change (𝔼 outside :
          (u : ↑((Finset.univ : Finset V) \ edge)) → Bool × Fin N,
          f (fun u ↦ (outside u).1)) =
        𝔼 outside : (u : ↑((Finset.univ : Finset V) \ edge)) → Bool,
          f outside
      exact expect_colourStatisticR (U :=
        ↑((Finset.univ : Finset V) \ edge)) hN f
    _ = 𝔼 outside : DGKThreatLoad.OutsideColouring edge,
          DGKThreatLoad.outsideThreatLoad H edge target outside d := by
      apply Finset.expect_congr rfl
      intro outside _
      exact sum_unionPenalty_eq_outsideThreatLoad H edge target outside d
    _ ≤ DGKWeight.qWeightR H * (d : ℝ) / r := by
      rw [DGKThreatLoad.expect_outsideThreatLoad_eq_expect_globalThreatLoad]
      exact DGKThreatLoad.expect_globalThreatLoad_le H edge target d r hr hmin

/-- Conditional estimate for a fixed exposed outside assignment. -/
lemma controlledFinal_fiber_bound
    {H : Hypergraph V} {hne : ∀ F ∈ H, F.Nonempty}
    {Q : ℕ} {edge : Finset V} (heH : edge ∈ H) (target : Bool)
    {N r : ℕ} (hN : 0 < N)
    (hdiv : ∀ F ∈ H, F.card ∣ N)
    (hmin : ∀ F ∈ H, r ≤ F.card)
    (hdr : priorityWindow Q ≤ r)
    (outside : FiniteExposure.OutsideAssignment
      (A := Bool × Fin N) edge) :
    ((((𝔼 inside : FiniteExposure.InsideAssignment
        (A := Bool × Fin N) edge,
      FiniteExpect.indicator
        (ControlledFinal H hne Q (priorityWindow Q) target edge
          (FiniteExposure.glue edge outside inside))) : ℚ)) : ℝ) ≤
      DGKFixedEdge.invTwoPow edge.card * Real.exp (exponentCutoff Q) *
        ∑ v ∈ edge,
          unionPenalty H edge target (outsideColour outside)
            (priorityWindow Q) v := by
  classical
  let event : Outcome V N → Prop :=
    ControlledFinal H hne Q (priorityWindow Q) target edge
  by_cases hex : ∃ inside : FiniteExposure.InsideAssignment
      (A := Bool × Fin N) edge,
      event (FiniteExposure.glue edge outside inside)
  · obtain ⟨inside₀, hins₀⟩ := hex
    let w₀ : Outcome V N := FiniteExposure.glue edge outside inside₀
    have htargetMass :
        DGKThreatLoad.targetAlmostMass H (DGKOutcome.initial w₀) target ≤
          (DGKBadEvents.outcomeAlmostPairMassQ H w₀ : ℝ) :=
      targetAlmostMass_le_outcomeAlmostPairMass H w₀ target
    have hmass :
        (DGKBadEvents.outcomeAlmostPairMassQ H w₀ : ℝ) ≤
          (16 * Q : ℕ) := by
      exact_mod_cast (le_of_lt hins₀.2.2)
    have hload :
        (∑ v ∈ edge,
          unionPenalty H edge target (outsideColour outside)
            (priorityWindow Q) v) ≤
          (priorityWindow Q : ℝ) *
            DGKThreatLoad.targetAlmostMass H (DGKOutcome.initial w₀) target := by
      calc
        (∑ v ∈ edge,
            unionPenalty H edge target (outsideColour outside)
              (priorityWindow Q) v) =
            DGKThreatLoad.outsideThreatLoad H edge target
              (outsideColour outside) (priorityWindow Q) :=
          sum_unionPenalty_eq_outsideThreatLoad H edge target
            (outsideColour outside) (priorityWindow Q)
        _ = DGKThreatLoad.globalThreatLoad H (DGKOutcome.initial w₀)
              edge target (priorityWindow Q) := by
          rw [initial_glue outside inside₀]
          exact (DGKThreatLoad.globalThreatLoad_glue_eq_outsideThreatLoad
            H edge target (outsideColour outside) (insideColour inside₀)
              (priorityWindow Q)).symm
        _ ≤ (priorityWindow Q : ℝ) *
              DGKThreatLoad.targetAlmostMass H (DGKOutcome.initial w₀) target :=
          DGKThreatLoad.globalThreatLoad_le_mul_targetAlmostMass
            H (DGKOutcome.initial w₀) edge target (priorityWindow Q)
    have hcap :
        (∑ v ∈ edge,
          unionPenalty H edge target (outsideColour outside)
            (priorityWindow Q) v) ≤ exponentCutoff Q := by
      calc
        _ ≤ (priorityWindow Q : ℝ) *
              DGKThreatLoad.targetAlmostMass H (DGKOutcome.initial w₀) target := hload
        _ ≤ (priorityWindow Q : ℝ) * (16 * Q : ℕ) :=
          mul_le_mul_of_nonneg_left (htargetMass.trans hmass) (by positivity)
        _ = exponentCutoff Q := by
          norm_num [exponentCutoff, almostMonoCutoff]
    exact DGKFiber.exposed_fiber_indicator_le_exp_penalty
      edge hN target outside
      (highUnion H edge target (outsideColour outside) N (priorityWindow Q))
      (unionPenalty H edge target (outsideColour outside) (priorityWindow Q))
      (exponentCutoff Q) event
      (fun inside h ↦ controlledFinal_fiber_subset heH outside inside h)
      (fun v ↦ highUnion_density_le H edge target (outsideColour outside)
        hN hdiv (fun F hF ↦ hdr.trans (hmin F hF)) v)
      (fun v ↦ unionPenalty_nonneg H edge target (outsideColour outside)
        (priorityWindow Q) v) hcap
  · have hz :
        (𝔼 inside : FiniteExposure.InsideAssignment
          (A := Bool × Fin N) edge,
          FiniteExpect.indicator
            (event (FiniteExposure.glue edge outside inside))) = 0 := by
      apply Finset.expect_eq_zero
      intro inside _
      have hn : ¬ event (FiniteExposure.glue edge outside inside) := by
        intro hi
        exact hex ⟨inside, hi⟩
      simp [FiniteExpect.indicator, hn]
    rw [hz]
    rw [Rat.cast_zero]
    exact mul_nonneg
      (mul_nonneg (DGKFixedEdge.invTwoPow_nonneg _)
        (Real.exp_pos _).le)
      (Finset.sum_nonneg fun v _ ↦
        unionPenalty_nonneg H edge target (outsideColour outside)
          (priorityWindow Q) v)

lemma expect_realIndicator_eq_cast_indicator
    {O : Type*} [Fintype O] (P : O → Prop) :
    (𝔼 x : O, DGKUnion.realIndicator (P x)) =
      (((𝔼 x : O, FiniteExpect.indicator (P x)) : ℚ) : ℝ) :=
  DGKUnion.expect_realIndicator_eq_ratCast_expect_indicator P

/-- The exposed-fiber estimate averaged over the outside coordinates. -/
lemma controlledFinal_expect_le
    {H : Hypergraph V} {hne : ∀ F ∈ H, F.Nonempty}
    {Q : ℕ} {edge : Finset V} (heH : edge ∈ H) (target : Bool)
    {N r : ℕ} (hN : 0 < N)
    (hdiv : ∀ F ∈ H, F.card ∣ N)
    (hr : 0 < r) (hmin : ∀ F ∈ H, r ≤ F.card)
    (hdr : priorityWindow Q ≤ r) :
    (𝔼 w : Outcome V N,
      DGKUnion.realIndicator
        (ControlledFinal H hne Q (priorityWindow Q) target edge w)) ≤
      DGKFixedEdge.invTwoPow edge.card * Real.exp (exponentCutoff Q) *
        (DGKWeight.qWeightR H * (priorityWindow Q : ℝ) / r) := by
  classical
  let event : Outcome V N → Prop :=
    ControlledFinal H hne Q (priorityWindow Q) target edge
  rw [expect_realIndicator_eq_cast_indicator]
  exact DGKFiber.global_indicator_le_of_exposed_fiber_penalty
    edge event
    (fun outside ↦ ∑ v ∈ edge,
      unionPenalty H edge target (outsideColour outside)
        (priorityWindow Q) v)
    (exponentCutoff Q)
    (DGKWeight.qWeightR H * (priorityWindow Q : ℝ) / r)
    (fun outside ↦
      controlledFinal_fiber_bound heH target hN hdiv hmin hdr outside)
    (expect_unionPenalty_le H edge target hN hr hmin)

/-- Some edge has a controlled final monochromatic colour. -/
def HasControlledFinal (H : Hypergraph V)
    (hne : ∀ F ∈ H, F.Nonempty) (Q d : ℕ) (w : Outcome V N) : Prop :=
  ∃ target : Bool, ∃ edge ∈ H, ControlledFinal H hne Q d target edge w

private lemma invTwoPow_eq_zpow_neg (k : ℕ) :
    DGKFixedEdge.invTwoPow k = (2 : ℝ) ^ (-(k : ℤ)) := by
  rw [DGKFixedEdge.invTwoPow, zpow_neg, zpow_natCast, inv_pow]

/-- Union of the controlled fixed-edge estimates over both colours and all
edges. -/
lemma hasControlledFinal_expect_le
    {H : Hypergraph V} {hne : ∀ F ∈ H, F.Nonempty}
    {Q N r : ℕ} (hN : 0 < N)
    (hdiv : ∀ F ∈ H, F.card ∣ N)
    (hr : 0 < r) (hmin : ∀ F ∈ H, r ≤ F.card)
    (hdr : priorityWindow Q ≤ r) :
    (𝔼 w : Outcome V N,
      DGKUnion.realIndicator
        (HasControlledFinal H hne Q (priorityWindow Q) w)) ≤
      DGKWeight.qWeightR H * Real.exp (exponentCutoff Q) *
        (DGKWeight.qWeightR H * (priorityWindow Q : ℝ) / r) := by
  classical
  calc
    (𝔼 w : Outcome V N,
        DGKUnion.realIndicator
          (HasControlledFinal H hne Q (priorityWindow Q) w)) ≤
        ∑ target : Bool, ∑ edge ∈ H,
          𝔼 w : Outcome V N,
            DGKUnion.realIndicator
              (ControlledFinal H hne Q (priorityWindow Q) target edge w) := by
      simpa [HasControlledFinal] using
        (DGKUnion.expect_realIndicator_biExists_le_sum
          (Finset.univ : Finset Bool)
          (fun target w ↦ ∃ edge ∈ H,
            ControlledFinal H hne Q (priorityWindow Q) target edge w)).trans
          (Finset.sum_le_sum fun target _ ↦
            DGKUnion.expect_realIndicator_biExists_le_sum H
              (fun edge w ↦
                ControlledFinal H hne Q (priorityWindow Q) target edge w))
    _ ≤ ∑ target : Bool, ∑ edge ∈ H,
          DGKFixedEdge.invTwoPow edge.card * Real.exp (exponentCutoff Q) *
            (DGKWeight.qWeightR H * (priorityWindow Q : ℝ) / r) := by
      apply Finset.sum_le_sum
      intro target _
      apply Finset.sum_le_sum
      intro edge he
      exact controlledFinal_expect_le he target hN hdiv hr hmin hdr
    _ = DGKWeight.qWeightR H * Real.exp (exponentCutoff Q) *
          (DGKWeight.qWeightR H * (priorityWindow Q : ℝ) / r) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool,
        nsmul_eq_mul, Nat.cast_ofNat]
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      rw [DGKWeight.qWeightR, DGKWeight.booleanWeightR]
      simp_rw [invTwoPow_eq_zpow_neg]
      ring

omit [Fintype V] in
/-- Pointwise decomposition of a final monochromatic edge into the two
preliminary bad events or the controlled fixed-edge event. -/
lemma finalBad_indicator_le_three
    {H : Hypergraph V} {hne : ∀ F ∈ H, F.Nonempty}
    (Q : ℕ) (w : Outcome V N) :
    DGKUnion.realIndicator
        (DGKUnion.HasFinalMonochromaticEdge H
          (fun w ↦ DGKOutcome.finalColour H w hne) w) ≤
      DGKUnion.realIndicator
        (DGKUnion.HasLightEdge H (priorityWindow Q) w) +
      DGKUnion.realIndicator
        ((((16 * Q : ℕ) : ℚ) ≤
          DGKBadEvents.outcomeAlmostPairMassQ H w)) +
      DGKUnion.realIndicator
        (HasControlledFinal H hne Q (priorityWindow Q) w) := by
  classical
  by_cases hbad : DGKUnion.HasFinalMonochromaticEdge H
      (fun w ↦ DGKOutcome.finalColour H w hne) w
  · have hbad' := hbad
    obtain ⟨target, edge, heH, hfinal⟩ := hbad
    by_cases hlight : DGKUnion.HasLightEdge H (priorityWindow Q) w
    · simp only [DGKUnion.realIndicator, if_pos hbad', if_pos hlight]
      split_ifs <;> norm_num
    · by_cases hmass : (((16 * Q : ℕ) : ℚ) ≤
          DGKBadEvents.outcomeAlmostPairMassQ H w)
      · simp only [DGKUnion.realIndicator, if_pos hbad', if_neg hlight,
          if_pos hmass]
        split_ifs <;> norm_num
      · have hcontrolled : HasControlledFinal H hne Q (priorityWindow Q) w :=
          ⟨target, edge, heH, hfinal, hlight, lt_of_not_ge hmass⟩
        simp only [DGKUnion.realIndicator, if_pos hbad', if_neg hlight,
          if_neg hmass, if_pos hcontrolled]
        norm_num
  · simp only [DGKUnion.realIndicator, if_neg hbad]
    split_ifs <;> norm_num

omit [Fintype V] in
/-- Convert a proper Boolean colouring to the red-set formulation used by
the decision-tree development. -/
lemma treeProperColoring_of_boolean [Finite V]
    {H : Hypergraph V} {colour : V → Bool}
    (h : DGKUnion.ProperBooleanColouring H colour) :
    ∃ R : Finset V, Tree.ProperColoring H R := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let R : Finset V := Finset.univ.filter fun v ↦ colour v = true
  refine ⟨R, ?_⟩
  intro edge heH
  obtain ⟨x, hx, y, hy, hxy⟩ := h edge heH
  cases hcx : colour x <;> cases hcy : colour y
  · exact (hxy (hcx.trans hcy.symm)).elim
  · constructor
    · exact ⟨y, Finset.mem_inter.mpr ⟨hy, by simp [R, hcy]⟩⟩
    · exact ⟨x, Finset.mem_sdiff.mpr ⟨hx, by simp [R, hcx]⟩⟩
  · constructor
    · exact ⟨x, Finset.mem_inter.mpr ⟨hx, by simp [R, hcx]⟩⟩
    · exact ⟨y, Finset.mem_sdiff.mpr ⟨hy, by simp [R, hcy]⟩⟩
  · exact (hxy (hcx.trans hcy.symm)).elim

omit [Fintype V] in
/-- The finite DGK experiment produces a proper colouring under the scaled
fixed-budget hypotheses. -/
theorem fixedBudget [Finite V]
    (C n : ℕ) (hC : 0 < C) :
    Tree.BeckFixedBudget (C := C) (n := n) (r := dgkThreshold (8 * C))
      (α := V) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  intro H hmin hweight
  let Q : ℕ := 8 * C
  let r : ℕ := dgkThreshold Q
  let d : ℕ := priorityWindow Q
  let M : ℕ := exponentCutoff Q
  let N : ℕ := DGKOutcome.commonDenominator H
  have hQ : 0 < Q := by simp [Q, hC]
  have hr : 0 < r := by simp [r, dgkThreshold]
  have hdrlt : d < r := by
    exact priorityWindow_lt_threshold Q
  have hdr : d ≤ r := by
    exact hdrlt.le
  have hne : ∀ F ∈ H, F.Nonempty := by
    intro F hF
    exact Finset.card_pos.mp (hr.trans_le (hmin F hF))
  have hN : 0 < N := DGKOutcome.commonDenominator_pos hne
  let : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hdiv : ∀ F ∈ H, F.card ∣ N := by
    intro F hF
    exact DGKOutcome.card_dvd_commonDenominator hF
  have hminD : ∀ F ∈ H, d ≤ F.card := by
    intro F hF
    exact hdr.trans (hmin F hF)
  have hminTwo : ∀ F ∈ H, 2 ≤ F.card := by
    intro F hF
    have : 2 ≤ r := by
      have hdpos : 0 < d := by simp [d, priorityWindow, hQ]
      omega
    exact this.trans (hmin F hF)
  have hqQ : DGKWeight.qWeightQ H ≤ Q := by
    have h := DGKWeight.qWeightQ_le_two_mul_of_scaledWeight_le hweight
    calc
      DGKWeight.qWeightQ H ≤ 2 * ((4 * C : ℕ) : ℚ) := h
      _ = Q := by norm_num [Q]; ring
  have hqR : DGKWeight.qWeightR H ≤ Q := by
    have h := DGKWeight.qWeightR_le_two_mul_of_scaledWeight_le hweight
    calc
      DGKWeight.qWeightR H ≤ 2 * ((4 * C : ℕ) : ℝ) := h
      _ = Q := by norm_num [Q]; ring
  have hlightQ :
      (𝔼 w : Outcome V N,
        FiniteExpect.indicator (DGKUnion.HasLightEdge H d w)) <
        (1 : ℚ) / 128 := by
    simpa [d, priorityWindow, DGKUnion.HasLightEdge, DGKUnion.LightEdge,
      DGKBadEvents.HasLightEdge, DGKBadEvents.LightEdge] using
      (DGKBadEvents.hasLightEdge_lt_one_over_128 H hN hQ hdiv hminD hqQ)
  have hlightR :
      (𝔼 w : Outcome V N,
        DGKUnion.realIndicator (DGKUnion.HasLightEdge H d w)) <
        (1 : ℝ) / 128 := by
    rw [expect_realIndicator_eq_cast_indicator]
    simpa using (Rat.cast_lt (K := ℝ)).2 hlightQ
  have hmassQ :
      (𝔼 w : Outcome V N,
        FiniteExpect.indicator
          ((((16 * Q : ℕ) : ℚ) ≤
            DGKBadEvents.outcomeAlmostPairMassQ H w))) ≤
        (1 : ℚ) / 8 :=
    DGKBadEvents.almostPairMass_bad_le_one_eighth
      H hN hQ hminTwo hqQ
  have hmassR :
      (𝔼 w : Outcome V N,
        DGKUnion.realIndicator
          ((((16 * Q : ℕ) : ℚ) ≤
            DGKBadEvents.outcomeAlmostPairMassQ H w))) ≤
        (1 : ℝ) / 8 := by
    rw [expect_realIndicator_eq_cast_indicator]
    simpa using (Rat.cast_le (K := ℝ)).2 hmassQ
  have hcontrolledBound :=
    hasControlledFinal_expect_le (V := V) (H := H) (hne := hne)
      (Q := Q) (N := N) (r := r) hN hdiv hr hmin hdr
  have hExp : Real.exp M ≤ (3 : ℝ) ^ M := by
    exact DGKAnalytic.exp_le_three_pow_of_le_natCast (by simp)
  have hcontrolledNumeric :
      DGKWeight.qWeightR H * Real.exp M *
          (DGKWeight.qWeightR H * (d : ℝ) / r) <
        (1 : ℝ) / 16 := by
    have hrR : (0 : ℝ) < r := by exact_mod_cast hr
    have hfirst :
        DGKWeight.qWeightR H * Real.exp M ≤
          (Q : ℝ) * (3 : ℝ) ^ M :=
      mul_le_mul hqR hExp (Real.exp_pos _).le (by positivity)
    have hsecond :
        DGKWeight.qWeightR H * (d : ℝ) / r ≤
          (Q : ℝ) * (d : ℝ) / r := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hqR (by positivity)) hrR.le
    calc
      DGKWeight.qWeightR H * Real.exp M *
          (DGKWeight.qWeightR H * (d : ℝ) / r) ≤
          (Q : ℝ) * (3 : ℝ) ^ M *
            ((Q : ℝ) * (d : ℝ) / r) := by
        exact mul_le_mul hfirst hsecond
          (div_nonneg
            (mul_nonneg (DGKWeight.qWeightR_nonneg H) (by positivity)) hrR.le)
          (mul_nonneg (by positivity) (pow_nonneg (by norm_num) _))
      _ = ((Q : ℝ) ^ 2 * d * 3 ^ M) / r := by ring
      _ < (1 : ℝ) / 16 := by
        apply DGKUnion.final_error_lt_one_sixteenth
        simpa [r, d, M] using threshold_error_bound Q
  have hcontrolledR :
      (𝔼 w : Outcome V N,
        DGKUnion.realIndicator (HasControlledFinal H hne Q d w)) <
        (1 : ℝ) / 16 := by
    exact lt_of_le_of_lt (by simpa [d, M] using hcontrolledBound)
      hcontrolledNumeric
  let final : Outcome V N → V → Bool :=
    fun w ↦ DGKOutcome.finalColour H w hne
  have hbad :
      (𝔼 w : Outcome V N,
        DGKUnion.realIndicator
          (DGKUnion.HasFinalMonochromaticEdge H final w)) < 1 := by
    calc
      (𝔼 w : Outcome V N,
          DGKUnion.realIndicator
            (DGKUnion.HasFinalMonochromaticEdge H final w)) ≤
          𝔼 w : Outcome V N,
            (DGKUnion.realIndicator (DGKUnion.HasLightEdge H d w) +
              DGKUnion.realIndicator
                ((((16 * Q : ℕ) : ℚ) ≤
                  DGKBadEvents.outcomeAlmostPairMassQ H w)) +
              DGKUnion.realIndicator (HasControlledFinal H hne Q d w)) := by
        apply Finset.expect_le_expect
        intro w _
        simpa [final, d] using finalBad_indicator_le_three (H := H)
          (hne := hne) Q w
      _ = (𝔼 w : Outcome V N,
            DGKUnion.realIndicator (DGKUnion.HasLightEdge H d w)) +
          (𝔼 w : Outcome V N,
            DGKUnion.realIndicator
              ((((16 * Q : ℕ) : ℚ) ≤
                DGKBadEvents.outcomeAlmostPairMassQ H w))) +
          (𝔼 w : Outcome V N,
            DGKUnion.realIndicator (HasControlledFinal H hne Q d w)) := by
        rw [Finset.expect_add_distrib, Finset.expect_add_distrib]
      _ < 1 := by linarith
  obtain ⟨w, hw⟩ :=
    DGKUnion.exists_properColouring_of_finalMono_expect_lt_one H final hbad
  exact treeProperColoring_of_boolean hw

/-- Uniform-in-the-finite-vertex-type form consumed by the decision-tree
proof. -/
theorem universalBeckFixedBudget (ambient : Type u) (C n : ℕ) (hC : 0 < C) :
    Tree.UniversalBeckFixedBudget ambient C n (dgkThreshold (8 * C)) := by
  intro V hFV hDec
  let : LinearOrder V := (Fintype.equivFin V).linearOrder
  let : DecidableEq V := hDec
  exact fixedBudget (V := V) C n hC

end Assembly

end DGKPropertyB

/-! ### Upstream module `ErdosProblems/Erdos1027.lean` -/

abbrev Hypergraph (α : Type*) [DecidableEq α] := Finset (Finset α)

/-- The vertices which occur in at least one edge. -/
def groundSet {α : Type*} [DecidableEq α] (𝓕 : Hypergraph α) : Finset α :=
  𝓕.biUnion id

/-- All edges of `𝓕` have cardinality `n`. -/
def IsUniform {α : Type*} [DecidableEq α] (𝓕 : Hypergraph α) (n : ℕ) : Prop :=
  ∀ A ∈ 𝓕, A.card = n

/-- The finset of all subsets of the ground set which meet, but do not contain,
every edge. -/
noncomputable def goodSets {α : Type*} [DecidableEq α]
    (𝓕 : Hypergraph α) : Finset (Finset α) := by
  classical
  exact (groundSet 𝓕).powerset.filter fun B ↦
    ∀ A ∈ 𝓕, (A ∩ B).Nonempty ∧ ¬A ⊆ B

lemma mem_groundSet {α : Type*} [DecidableEq α] {𝓕 : Hypergraph α} {x : α} :
    x ∈ groundSet 𝓕 ↔ ∃ A ∈ 𝓕, x ∈ A := by
  simp [groundSet]

lemma edge_subset_groundSet {α : Type*} [DecidableEq α]
    {𝓕 : Hypergraph α} {A : Finset α} (hA : A ∈ 𝓕) :
    A ⊆ groundSet 𝓕 := by
  intro x hx
  exact mem_groundSet.mpr ⟨A, hA, hx⟩

/-- Division-free natural-number form of the quantitative assertion. -/
def NatBudgetResolution : Prop :=
  ∀ C : ℕ, 0 < C →
    ∃ K : ℕ, 0 < K ∧ ∃ N : ℕ,
      ∀ (n : ℕ), N ≤ n →
      ∀ (α : Type u) [DecidableEq α] (𝓕 : Hypergraph α),
        IsUniform 𝓕 n → 𝓕.card ≤ C * 2 ^ n →
          2 ^ (groundSet 𝓕).card ≤ K * (goodSets 𝓕).card

/-- Literal interpretation of `≫_c 2^|X|` in Erdős Problem 1027. -/
def RealBudgetResolution : Prop :=
  ∀ c : ℝ, 0 < c →
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
      ∀ (n : ℕ), N ≤ n →
      ∀ (α : Type u) [DecidableEq α] (𝓕 : Hypergraph α),
        IsUniform 𝓕 n →
          (𝓕.card : ℝ) ≤ c * (2 : ℝ) ^ n →
            δ * (2 : ℝ) ^ (groundSet 𝓕).card ≤ (goodSets 𝓕).card

lemma natCeil_pos_of_pos {c : ℝ} (hc : 0 < c) : 0 < ⌈c⌉₊ := by
  exact Nat.ceil_pos.mpr hc

lemma card_le_natCeil_mul_pow_of_cast_le {m n : ℕ} {c : ℝ}
    (hc : (m : ℝ) ≤ c * (2 : ℝ) ^ n) :
    m ≤ ⌈c⌉₊ * 2 ^ n := by
  exact_mod_cast hc.trans
    (mul_le_mul_of_nonneg_right (Nat.le_ceil c) (by positivity : 0 ≤ (2 : ℝ) ^ n))

lemma inv_mul_pow_le_card_of_mul_card_ge {K g x : ℕ} (hK : 0 < K)
    (h : 2 ^ x ≤ K * g) :
    (1 / (K : ℝ)) * (2 : ℝ) ^ x ≤ g := by
  have hR : ((2 ^ x : ℕ) : ℝ) ≤ (K : ℝ) * (g : ℝ) := by
    exact_mod_cast h
  rw [one_div]
  calc
    (K : ℝ)⁻¹ * (2 : ℝ) ^ x = (K : ℝ)⁻¹ * ((2 ^ x : ℕ) : ℝ) := by norm_num
    _ ≤ (K : ℝ)⁻¹ * ((K : ℝ) * (g : ℝ)) :=
      mul_le_mul_of_nonneg_left hR (by positivity)
    _ = (g : ℝ) := by field_simp

theorem realBudgetResolution_of_natBudgetResolution
    (h : NatBudgetResolution.{u}) : RealBudgetResolution.{u} := by
  intro c hc
  obtain ⟨K, hK, N, hN⟩ := h ⌈c⌉₊ (natCeil_pos_of_pos hc)
  refine ⟨1 / (K : ℝ), by positivity, N, ?_⟩
  intro n hn α _ 𝓕 huniform hcard
  apply inv_mul_pow_le_card_of_mul_card_ge hK
  exact hN n hn α 𝓕 huniform (card_le_natCeil_mul_pow_of_cast_le hcard)

/-! The final quantitative argument is assembled below from the decision-tree
theorem and the fixed-budget non-uniform Property-B theorem. -/

lemma goodSets_eq_treeGoodSets {alpha : Type*} [DecidableEq alpha]
    (F : Hypergraph alpha) :
    goodSets F = Tree.goodSets (groundSet F) F := by
  classical
  ext B
  simp [goodSets, Tree.goodSets, Tree.GoodSet]

/-- The public natural-number form follows formally from a uniform
fixed-budget Property-B input.  The latter is supplied below by the corrected
Duraj--Gutowski--Kozik random-greedy argument. -/
theorem natBudgetResolution_of_universalBeck
    (hbeck : ∀ C : ℕ, 0 < C → ∃ r : ℕ, ∀ n : ℕ,
      ∀ ambient : Type u, Tree.UniversalBeckFixedBudget ambient C n r) :
    NatBudgetResolution.{u} := by
  intro C hC
  obtain ⟨r, hr⟩ := hbeck C hC
  let K : ℕ := 2 ^ (C * 2 ^ (r + 3) * (r + 2) + 1)
  refine ⟨K, by positivity, r + 2, ?_⟩
  intro n hn alpha _ F huniform hcard
  have hedges : ∀ A ∈ F, A ⊆ groundSet F ∧ A.card = n := by
    intro A hA
    exact ⟨edge_subset_groundSet hA, huniform A hA⟩
  rw [goodSets_eq_treeGoodSets]
  simpa [K] using
    (Tree.NatBudgetResolution C n r hC hn (groundSet F) F hedges hcard (hr n alpha))

/-- Erdős Problem 1027, in a division-free natural-number formulation. -/
theorem erdos_1027_nat : NatBudgetResolution.{u} := by
  apply natBudgetResolution_of_universalBeck
  intro C hC
  refine ⟨DGKPropertyB.dgkThreshold (8 * C), ?_⟩
  intro n ambient
  exact DGKPropertyB.universalBeckFixedBudget ambient C n hC

/-- Affirmative resolution of Erdős Problem 1027: for every positive real
budget `c`, a positive proportion (depending only on `c`) of all subsets of
the ground set meet every edge without containing an edge, once the common
edge size is sufficiently large. -/
theorem erdos_1027 : (∀ c : ℝ, 0 < c →
  ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ (n : ℕ), N ≤ n →
    ∀ (α : Type u) [DecidableEq α] (𝓕 : Erdos1027.Hypergraph α),
      Erdos1027.IsUniform 𝓕 n →
        (𝓕.card : ℝ) ≤ c * (2 : ℝ) ^ n →
          δ * (2 : ℝ) ^ (Erdos1027.groundSet 𝓕).card ≤ (Erdos1027.goodSets 𝓕).card) :=
  realBudgetResolution_of_natBudgetResolution erdos_1027_nat

#print axioms erdos_1027
-- 'Erdos1027.erdos_1027' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos1027
