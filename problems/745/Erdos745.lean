import Mathlib

namespace Erdos745

/-
# Erdős Problem 745

Describe the size of the second largest component of the random graph on $n$ vertices, where each
edge is included independently with probability $1/n$.

`erdos_745` treats the literal parameter $p = 1/n$, the critical point of the random graph, and
shows that there the second largest component has order $n^{2/3}$ in probability: for every
$\epsilon > 0$ there are $0 < c < C$ such that, for all large $n$, it has between $c n^{2/3}$ and $C
n^{2/3}$ vertices with probability at least $1 - \epsilon$. This differs from the $\ll \log n$
answer recorded on the site, which (Komlós, Sulyok and Szemerédi) holds in the supercritical regime
$p = \lambda/n$ with $\lambda > 1$, not at $p = 1/n$.

Formalised in `plby/lean-proofs` (`src/latest/ErdosProblems/Erdos745.lean`); the 50 modules forming
its import closure are flattened here in dependency order, with the upstream trust-base print lines
and trailing `alias` removed. No mathematical content is changed.

Declarations that `erdos_745` does not depend on have been removed.
-/
/-! ### Upstream module `ErdosProblems/Erdos745/Core.lean` -/

section
/-!
# Erdős Problem 745: exact model and component statistics

The problem page asks about `G(n, 1 / n)`.  That is the centre of the critical
window, not the supercritical model `G(n, λ / n)`, `λ > 1`, treated by
Komlós--Sulyok--Szemerédi.  At the literal parameter the second-largest
component has order `n ^ (2 / 3)` in probability (Aldous's critical random
graph theorem), so the logarithmic assertion printed on the problem page is
false.

This file uses Mathlib's exact binomial random-graph measure and fixes the
component statistic and asymptotic statements needed for the literal problem.
-/

open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory
/-- The exact edge probability `1 / n`, with the irrelevant empty graph case
set to probability zero. -/
noncomputable def criticalEdgeProbability (n : ℕ) : unitInterval :=
  if hn : n = 0 then 0 else
    ⟨(1 : ℝ) / n, unitInterval.div_mem (by positivity) (Nat.cast_nonneg n)
      (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn))⟩

@[simp] theorem criticalEdgeProbability_zero : criticalEdgeProbability 0 = 0 := by
  simp [criticalEdgeProbability]

@[simp] theorem coe_criticalEdgeProbability {n : ℕ} (hn : n ≠ 0) :
    (criticalEdgeProbability n : ℝ) = 1 / n := by
  simp [criticalEdgeProbability, hn]

/-- The law of the literal random graph in Problem 745. -/
noncomputable def criticalRandomGraph (n : ℕ) : Measure (SimpleGraph (Fin n)) :=
  SimpleGraph.binomialRandom (Fin n) (criticalEdgeProbability n)

instance (n : ℕ) : IsProbabilityMeasure (criticalRandomGraph n) := by
  unfold criticalRandomGraph
  infer_instance

/-- The multiset of orders of the connected components of a finite graph. -/
noncomputable def componentOrders {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Multiset ℕ := by
  classical
  exact (Finset.univ : Finset G.ConnectedComponent).val.map fun C ↦ C.supp.ncard

/-- Component orders sorted in decreasing order. -/
noncomputable def rankedComponentOrders {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : List ℕ :=
  (componentOrders G).sort (· ≥ ·)

/-- The order of the second-largest component, with value zero if fewer than
two components exist.  Ties are retained because the list contains one entry
per connected component. -/
noncomputable def secondLargestComponentOrder {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  (rankedComponentOrders G).getD 1 0

/-- The exact probability of a graph event in the critical model. -/
noncomputable def criticalProbability (n : ℕ)
    (P : SimpleGraph (Fin n) → Prop) : ℝ :=
  (criticalRandomGraph n).real {G | P G}

theorem criticalProbability_mono {n : ℕ}
    {P Q : SimpleGraph (Fin n) → Prop} (h : ∀ G, P G → Q G) :
    criticalProbability n P ≤ criticalProbability n Q := by
  apply measureReal_mono (h₂ := by finiteness)
  intro G hG
  exact h G hG

/-- Every event is measurable because the labelled graph sample space is
finite and `edgeSet` is a measurable embedding. -/
theorem measurableSet_graphEvent {n : ℕ} (s : Set (SimpleGraph (Fin n))) :
    MeasurableSet s := by
  rw [← SimpleGraph.measurableEmbedding_edgeSet.measurableSet_image]
  exact (Set.toFinite (SimpleGraph.edgeSet '' s)).measurableSet

/-- The two-event Bonferroni lower bound in the exact critical model. -/
theorem criticalProbability_inter_ge (n : ℕ)
    (P Q : SimpleGraph (Fin n) → Prop) :
    criticalProbability n P + criticalProbability n Q - 1 ≤
      criticalProbability n (fun G ↦ P G ∧ Q G) := by
  let s : Set (SimpleGraph (Fin n)) := {G | P G}
  let t : Set (SimpleGraph (Fin n)) := {G | Q G}
  have ht : MeasurableSet t := measurableSet_graphEvent t
  have hadd := measureReal_union_add_inter (μ := criticalRandomGraph n)
    (s := s) (t := t) ht
  have hle : (criticalRandomGraph n).real (s ∪ t) ≤ 1 := measureReal_le_one
  change (criticalRandomGraph n).real s + (criticalRandomGraph n).real t - 1 ≤
    (criticalRandomGraph n).real (s ∩ t)
  linarith

/-- `Xₙ = Θ_P(aₙ)`: for every error tolerance there are fixed positive lower
and upper constants trapping `Xₙ / aₙ` with asymptotic probability at least
`1 - ε`. -/
def IsThetaInProbability (X : (n : ℕ) → SimpleGraph (Fin n) → ℝ)
    (a : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c C : ℝ, 0 < c ∧ c < C ∧
    ∀ᶠ n : ℕ in atTop,
      1 - ε ≤ criticalProbability n (fun G ↦ c * a n ≤ X n G ∧ X n G ≤ C * a n)

/-- The deterministic critical scale. -/
noncomputable def criticalScale (n : ℕ) : ℝ :=
  (n : ℝ) ^ (2 / 3 : ℝ)

/-- Real-valued second-largest component order. -/
noncomputable def secondOrder (n : ℕ) (G : SimpleGraph (Fin n)) : ℝ :=
  secondLargestComponentOrder G

/-- Lower tightness away from zero at the critical scale. -/
def CriticalLowerTightness : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n : ℕ in atTop,
      1 - ε ≤ criticalProbability n (fun G ↦ c * criticalScale n ≤ secondOrder n G)

/-- Upper tightness at the critical scale. -/
def CriticalUpperTightness : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ n : ℕ in atTop,
      1 - ε ≤ criticalProbability n (fun G ↦ secondOrder n G ≤ C * criticalScale n)

/-- The two one-sided critical estimates assemble into `Θ_P(n^(2/3))`. -/
theorem criticalSecondLargestScaling_of_tightness
    (hlower : CriticalLowerTightness) (hupper : CriticalUpperTightness) :
    IsThetaInProbability secondOrder criticalScale := by
  intro ε hε
  obtain ⟨c, hc, hcprob⟩ := hlower (ε / 2) (by positivity)
  obtain ⟨C, hC, hCprob⟩ := hupper (ε / 2) (by positivity)
  let c' := min c (C / 2)
  have hc' : 0 < c' := lt_min hc (by positivity)
  have hc'C : c' < C :=
    (min_le_right c (C / 2)).trans_lt (by linarith)
  refine ⟨c', C, hc', hc'C, ?_⟩
  filter_upwards [hcprob, hCprob] with n hnLower hnUpper
  let A : SimpleGraph (Fin n) → Prop :=
    fun G ↦ c' * criticalScale n ≤ secondOrder n G
  let B : SimpleGraph (Fin n) → Prop :=
    fun G ↦ secondOrder n G ≤ C * criticalScale n
  have hscale : 0 ≤ criticalScale n := by
    unfold criticalScale
    positivity
  have hmono :
      criticalProbability n (fun G ↦ c * criticalScale n ≤ secondOrder n G) ≤
        criticalProbability n A := by
    apply criticalProbability_mono
    intro G hG
    exact (mul_le_mul_of_nonneg_right (min_le_left c (C / 2)) hscale).trans hG
  have hA : 1 - ε / 2 ≤ criticalProbability n A := hnLower.trans hmono
  have hAB := criticalProbability_inter_ge n A B
  change 1 - ε ≤ criticalProbability n (fun G ↦ A G ∧ B G)
  have hB : 1 - ε / 2 ≤ criticalProbability n B := hnUpper
  linarith

/-- The literal resolution statement: the second-largest component at
`p = 1 / n` has critical order `n^(2/3)`. -/
def CriticalSecondLargestScaling : Prop :=
  IsThetaInProbability secondOrder criticalScale

end

/-! ### Upstream module `ErdosProblems/Erdos745/Model.lean` -/

section
/-!
# The parameterized Erdős--Rényi model for Problem 745

Clipping makes the measure defined at every natural index.  The theorem
`eventually_edgeProbability_eq` proves that the edge probability is exactly
`lam / n` at all sufficiently large indices for every nonnegative fixed `lam`.
-/

open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory
/-- The edge probability `lam/n`, clipped only at inadmissible early indices. -/
noncomputable def edgeProbability (lam : ℝ) (n : ℕ) : unitInterval :=
  ⟨max 0 (min 1 (lam / n)), le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩

theorem coe_edgeProbability {lam : ℝ} {n : ℕ}
    (hlam : 0 ≤ lam) (hn : 0 < n) (hlamn : lam ≤ n) :
    (edgeProbability lam n : ℝ) = lam / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  change max 0 (min 1 (lam / n)) = lam / n
  rw [min_eq_right ((div_le_one hnR).mpr hlamn),
    max_eq_right (div_nonneg hlam hnR.le)]

@[simp] theorem edgeProbability_one (n : ℕ) :
    edgeProbability 1 n = criticalEdgeProbability n := by
  by_cases hn : n = 0
  · subst n
    apply Subtype.ext
    simp [edgeProbability]
  · apply Subtype.ext
    rw [coe_edgeProbability zero_le_one (Nat.pos_of_ne_zero hn)
      (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)),
      coe_criticalEdgeProbability hn]

/-- The exact independent-edge random graph with fixed density parameter `lam`. -/
noncomputable def randomGraph (lam : ℝ) (n : ℕ) : Measure (SimpleGraph (Fin n)) :=
  SimpleGraph.binomialRandom (Fin n) (edgeProbability lam n)

instance (lam : ℝ) (n : ℕ) : IsProbabilityMeasure (randomGraph lam n) := by
  unfold randomGraph
  infer_instance

@[simp] theorem randomGraph_one (n : ℕ) :
    randomGraph 1 n = criticalRandomGraph n := by
  simp [randomGraph, criticalRandomGraph]

/-- Real probability of a graph event at density parameter `lam`. -/
noncomputable def probability (lam : ℝ) (n : ℕ)
    (P : SimpleGraph (Fin n) → Prop) : ℝ :=
  (randomGraph lam n).real {G | P G}

@[simp] theorem probability_one (n : ℕ) (P : SimpleGraph (Fin n) → Prop) :
    probability 1 n P = criticalProbability n P := by
  simp [probability, criticalProbability]

@[simp] theorem probability_true (lam : ℝ) (n : ℕ) :
    probability lam n (fun _ ↦ True) = 1 := by
  simp [probability, measureReal_def]

@[simp] theorem probability_false (lam : ℝ) (n : ℕ) :
    probability lam n (fun _ ↦ False) = 0 := by
  simp [probability]

theorem probability_nonneg (lam : ℝ) (n : ℕ)
    (P : SimpleGraph (Fin n) → Prop) : 0 ≤ probability lam n P :=
  measureReal_nonneg

theorem probability_le_one (lam : ℝ) (n : ℕ)
    (P : SimpleGraph (Fin n) → Prop) : probability lam n P ≤ 1 :=
  measureReal_le_one

theorem probability_mono {lam : ℝ} {n : ℕ}
    {P Q : SimpleGraph (Fin n) → Prop} (h : ∀ G, P G → Q G) :
    probability lam n P ≤ probability lam n Q := by
  apply measureReal_mono (h₂ := by finiteness)
  intro G hG
  exact h G hG

theorem probability_not (lam : ℝ) (n : ℕ)
    (P : SimpleGraph (Fin n) → Prop) :
    probability lam n (fun G ↦ ¬ P G) = 1 - probability lam n P := by
  change (randomGraph lam n).real ({G | P G}ᶜ) = _
  rw [measureReal_compl (measurableSet_graphEvent _)]
  simp [probability]

end

/-! ### Upstream module `ErdosProblems/Erdos745/Components.lean` -/

/-!
# Component orders and counting witnesses

These finite statements connect the ranked second component to counts of
components above a threshold, including ties.
-/

section

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem pairwise_rankedComponentOrders (G : SimpleGraph V) :
    (rankedComponentOrders G).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort _ _

/-- Number of components whose orders are at least `k`. -/
noncomputable def largeComponentCount (G : SimpleGraph V) (k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun C : G.ConnectedComponent ↦ k ≤ C.supp.ncard).card

theorem largeComponentCount_eq_filter_length (G : SimpleGraph V) (k : ℕ) :
    largeComponentCount G k =
      ((rankedComponentOrders G).filter (k ≤ ·)).length := by
  classical
  change largeComponentCount G k =
    (Multiset.filter (k ≤ ·) (rankedComponentOrders G : Multiset ℕ)).card
  rw [show (rankedComponentOrders G : Multiset ℕ) = componentOrders G from
    Multiset.sort_eq _ _]
  simp only [componentOrders, Multiset.filter_map, Multiset.card_map]
  rfl

private theorem second_getD_ge_iff_filter_length (L : List ℕ)
    (hL : L.Pairwise (· ≥ ·)) {k : ℕ} (hk : 0 < k) :
    k ≤ L.getD 1 0 ↔ 2 ≤ (L.filter (k ≤ ·)).length := by
  cases L with
  | nil => simp; omega
  | cons a L =>
    cases L with
    | nil =>
      simp only [List.getD_cons_succ, List.getD_nil, List.filter_cons,
        List.filter_nil]
      split <;> simp <;> omega
    | cons b L =>
      have hab : b ≤ a := (List.pairwise_cons.mp hL).1 b (by simp)
      have hbL : ∀ c ∈ L, c ≤ b :=
        (List.pairwise_cons.mp (List.pairwise_cons.mp hL).2).1
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      by_cases hkb : k ≤ b
      · have hka : k ≤ a := hkb.trans hab
        simp [hkb, hka]
      · have hfilter : L.filter (k ≤ ·) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro c hc
          simpa using
            (Nat.not_le.mpr (lt_of_le_of_lt (hbL c hc) (Nat.lt_of_not_ge hkb)))
        simp only [List.filter_cons, hkb, decide_false, Bool.false_eq_true,
          ↓reduceIte, hfilter]
        by_cases hka : k ≤ a <;> simp [hka]

/-- Two distinct components of order at least `k` are exactly the witness
needed for the second-largest order to be at least `k`. -/
theorem le_secondLargestComponentOrder_iff_count (G : SimpleGraph V)
    {k : ℕ} (hk : 0 < k) :
    k ≤ secondLargestComponentOrder G ↔ 2 ≤ largeComponentCount G k := by
  rw [largeComponentCount_eq_filter_length]
  exact second_getD_ge_iff_filter_length _ (pairwise_rankedComponentOrders G) hk

theorem le_secondLargestComponentOrder_iff_exists (G : SimpleGraph V)
    {k : ℕ} (hk : 0 < k) :
    k ≤ secondLargestComponentOrder G ↔
      ∃ C D : G.ConnectedComponent,
        C ≠ D ∧ k ≤ C.supp.ncard ∧ k ≤ D.supp.ncard := by
  classical
  rw [le_secondLargestComponentOrder_iff_count G hk, largeComponentCount]
  change 1 < _ ↔ _
  rw [Finset.one_lt_card]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨C, hC, D, hD, hCD⟩
    exact ⟨C, D, hCD, hC, hD⟩
  · rintro ⟨C, D, hCD, hC, hD⟩
    exact ⟨C, hC, D, hD, hCD⟩

end

/-! ### Upstream module `ErdosProblems/Erdos745/Moments.lean` -/

section
/-!
# Finite first and second moments in the exact graph law
-/

open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory
noncomputable section

attribute [local instance] Classical.propDecidable

local instance (n : ℕ) : MeasurableSingletonClass (SimpleGraph (Fin n)) :=
  ⟨fun G ↦ measurableSet_graphEvent {G}⟩

/-- The probability of an individual labelled graph. -/
def atomWeight (lam : ℝ) (n : ℕ) (G : SimpleGraph (Fin n)) : ℝ :=
  (randomGraph lam n).real {G}

theorem atomWeight_nonneg (lam : ℝ) (n : ℕ) (G : SimpleGraph (Fin n)) :
    0 ≤ atomWeight lam n G := measureReal_nonneg

@[simp] theorem sum_atomWeight (lam : ℝ) (n : ℕ) :
    ∑ G : SimpleGraph (Fin n), atomWeight lam n G = 1 := by
  simp [atomWeight]

theorem probability_eq_sum (lam : ℝ) (n : ℕ)
    (P : SimpleGraph (Fin n) → Prop) :
    probability lam n P =
      ∑ G : SimpleGraph (Fin n), if P G then atomWeight lam n G else 0 := by
  classical
  rw [← Finset.sum_filter]
  simp [probability, atomWeight]

/-- Expectation as a finite sum of atom weights. -/
def expectation (lam : ℝ) (n : ℕ) (X : SimpleGraph (Fin n) → ℝ) : ℝ :=
  ∑ G, atomWeight lam n G * X G

@[simp] theorem expectation_const (lam : ℝ) (n : ℕ) (a : ℝ) :
    expectation lam n (fun _ ↦ a) = a := by
  simp [expectation, ← Finset.sum_mul]

theorem expectation_add (lam : ℝ) (n : ℕ)
    (X Y : SimpleGraph (Fin n) → ℝ) :
    expectation lam n (fun G ↦ X G + Y G) =
      expectation lam n X + expectation lam n Y := by
  simp [expectation, mul_add, Finset.sum_add_distrib]

theorem expectation_sub (lam : ℝ) (n : ℕ)
    (X Y : SimpleGraph (Fin n) → ℝ) :
    expectation lam n (fun G ↦ X G - Y G) =
      expectation lam n X - expectation lam n Y := by
  simp [expectation, mul_sub, Finset.sum_sub_distrib]

theorem expectation_mul_const (lam : ℝ) (n : ℕ)
    (X : SimpleGraph (Fin n) → ℝ) (a : ℝ) :
    expectation lam n (fun G ↦ X G * a) = expectation lam n X * a := by
  simp [expectation, ← mul_assoc, Finset.sum_mul]

theorem expectation_const_mul (lam : ℝ) (n : ℕ)
    (a : ℝ) (X : SimpleGraph (Fin n) → ℝ) :
    expectation lam n (fun G ↦ a * X G) = a * expectation lam n X := by
  simp_rw [mul_comm a, expectation_mul_const]

theorem expectation_indicator (lam : ℝ) (n : ℕ)
    (P : SimpleGraph (Fin n) → Prop) :
    expectation lam n (fun G ↦ if P G then 1 else 0) = probability lam n P := by
  classical
  rw [probability_eq_sum]
  unfold expectation
  apply Finset.sum_congr rfl
  intro G _
  split <;> simp_all

/-- Disjoint decomposition of an event by the value of a finite-valued statistic. -/
theorem probability_sum_fibers {ι : Type*}
    (lam : ℝ) (n : ℕ) (s : Finset ι) (f : SimpleGraph (Fin n) → ι)
    (R : SimpleGraph (Fin n) → Prop) :
    probability lam n (fun G ↦ f G ∈ s ∧ R G) =
      ∑ i ∈ s, probability lam n (fun G ↦ f G = i ∧ R G) := by
  simp only [probability_eq_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro G _
  by_cases hR : R G
  · simp only [hR, and_true]
    rw [Finset.sum_ite_eq]
  · simp [hR]

theorem expectation_finset_sum {ι : Type*} (lam : ℝ) (n : ℕ)
    (s : Finset ι) (X : ι → SimpleGraph (Fin n) → ℝ) :
    expectation lam n (fun G ↦ ∑ i ∈ s, X i G) =
      ∑ i ∈ s, expectation lam n (X i) := by
  simp only [expectation, Finset.mul_sum]
  exact Finset.sum_comm

/-- First moment of a finite count of events. -/
theorem expectation_card_filter {ι : Type*} (lam : ℝ) (n : ℕ)
    (s : Finset ι) (P : ι → SimpleGraph (Fin n) → Prop) :
    expectation lam n (fun G ↦ ((s.filter fun i ↦ P i G).card : ℝ)) =
      ∑ i ∈ s, probability lam n (P i) := by
  have hcount : (fun G ↦ ((s.filter fun i ↦ P i G).card : ℝ)) =
      (fun G ↦ ∑ i ∈ s, if P i G then (1 : ℝ) else 0) := by
    funext G
    rw [← Finset.sum_filter]
    simp
  rw [hcount, expectation_finset_sum]
  simp only [expectation_indicator]

/-- An exact factorial-second-moment identity indexed by distinct witnesses. -/
theorem expectation_card_filter_factorial {ι : Type*} (lam : ℝ) (n : ℕ)
    (s : Finset ι) (P : ι → SimpleGraph (Fin n) → Prop) :
    expectation lam n (fun G ↦
      ((s.filter fun i ↦ P i G).card : ℝ) *
        (((s.filter fun i ↦ P i G).card : ℝ) - 1)) =
      ∑ ij ∈ s.offDiag, probability lam n (fun G ↦ P ij.1 G ∧ P ij.2 G) := by
  have hcount : (fun G ↦ ((s.filter fun i ↦ P i G).card : ℝ) *
        (((s.filter fun i ↦ P i G).card : ℝ) - 1)) =
      (fun G ↦ ((s.offDiag.filter fun ij ↦ P ij.1 G ∧ P ij.2 G).card : ℝ)) := by
    funext G
    have hsets : s.offDiag.filter (fun ij ↦ P ij.1 G ∧ P ij.2 G) =
        (s.filter fun i ↦ P i G).offDiag := by
      ext ij
      simp only [Finset.mem_filter, Finset.mem_offDiag]
      tauto
    rw [hsets, Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
    ring
  rw [hcount]
  convert expectation_card_filter lam n s.offDiag
    (fun ij G ↦ P ij.1 G ∧ P ij.2 G) using 1
  congr 1
  funext G
  congr 1
  congr 1
  ext ij
  simp only [Finset.mem_filter]

/-- Finite Markov inequality, stated without division. -/
theorem threshold_mul_probability_le_expectation {lam t : ℝ} {n : ℕ}
    {X : SimpleGraph (Fin n) → ℝ} (hX : ∀ G, 0 ≤ X G) :
    t * probability lam n (fun G ↦ t ≤ X G) ≤ expectation lam n X := by
  classical
  rw [probability_eq_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro G _
  by_cases hG : t ≤ X G
  · simp only [hG, ↓reduceIte]
    nlinarith [atomWeight_nonneg lam n G]
  · simp only [hG, ↓reduceIte, mul_zero]
    exact mul_nonneg (atomWeight_nonneg _ _ _) (hX G)

/-- Finite Markov inequality. -/
theorem probability_ge_le_expectation_div {lam t : ℝ} {n : ℕ}
    {X : SimpleGraph (Fin n) → ℝ} (ht : 0 < t) (hX : ∀ G, 0 ≤ X G) :
    probability lam n (fun G ↦ t ≤ X G) ≤ expectation lam n X / t := by
  rw [le_div_iff₀ ht]
  simpa [mul_comm] using threshold_mul_probability_le_expectation hX (t := t)

/-- Variance in the finite labelled-graph probability space. -/
def variance (lam : ℝ) (n : ℕ) (X : SimpleGraph (Fin n) → ℝ) : ℝ :=
  expectation lam n (fun G ↦ (X G - expectation lam n X) ^ 2)

theorem variance_eq_second_moment_sub (lam : ℝ) (n : ℕ)
    (X : SimpleGraph (Fin n) → ℝ) :
    variance lam n X = expectation lam n (fun G ↦ X G ^ 2) -
      expectation lam n X ^ 2 := by
  unfold variance
  have hexp : (fun G ↦ (X G - expectation lam n X) ^ 2) =
      (fun G ↦ X G ^ 2 - 2 * expectation lam n X * X G +
        expectation lam n X ^ 2) := by
    funext G
    ring
  rw [hexp, expectation_add, expectation_sub, expectation_const_mul,
    expectation_const]
  ring

/-- Chebyshev's inequality for the event that a real variable is at most one. -/
theorem probability_le_one_le_variance {lam : ℝ} {n : ℕ}
    (X : SimpleGraph (Fin n) → ℝ) (hmean : 1 < expectation lam n X) :
    probability lam n (fun G ↦ X G ≤ 1) ≤
      variance lam n X / (expectation lam n X - 1) ^ 2 := by
  have hthreshold : 0 < (expectation lam n X - 1) ^ 2 := by positivity
  calc
    probability lam n (fun G ↦ X G ≤ 1) ≤
        probability lam n (fun G ↦
          (expectation lam n X - 1) ^ 2 ≤
            (X G - expectation lam n X) ^ 2) := by
      apply probability_mono
      intro G hG
      have hdiff : 0 ≤ 1 - X G := by linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hmean.le) hdiff,
        sq_nonneg (1 - X G)]
    _ ≤ variance lam n X / (expectation lam n X - 1) ^ 2 :=
      probability_ge_le_expectation_div hthreshold (fun G ↦ sq_nonneg _)

/-- A factorial-second-moment bound gives a quantitative probability of
having at least two objects.  No independence assumption is hidden here. -/
theorem probability_count_lt_two_le {lam : ℝ} {n : ℕ}
    (X : SimpleGraph (Fin n) → ℕ)
    (hmean : 1 < expectation lam n (fun G ↦ (X G : ℝ)))
    (hfactor : expectation lam n (fun G ↦ (X G : ℝ) * ((X G : ℝ) - 1)) ≤
      expectation lam n (fun G ↦ (X G : ℝ)) ^ 2) :
    probability lam n (fun G ↦ X G < 2) ≤
      expectation lam n (fun G ↦ (X G : ℝ)) /
        (expectation lam n (fun G ↦ (X G : ℝ)) - 1) ^ 2 := by
  have hvar : variance lam n (fun G ↦ (X G : ℝ)) ≤
      expectation lam n (fun G ↦ (X G : ℝ)) := by
    have hpoint : (fun G ↦ (X G : ℝ) * ((X G : ℝ) - 1)) =
        (fun G ↦ (X G : ℝ) ^ 2 - (X G : ℝ)) := by
      funext G
      ring
    rw [hpoint, expectation_sub] at hfactor
    rw [variance_eq_second_moment_sub]
    linarith
  calc
    probability lam n (fun G ↦ X G < 2) =
        probability lam n (fun G ↦ (X G : ℝ) ≤ 1) := by
      congr 1
      funext G
      apply propext
      norm_cast
      omega
    _ ≤ variance lam n (fun G ↦ (X G : ℝ)) /
        (expectation lam n (fun G ↦ (X G : ℝ)) - 1) ^ 2 :=
      probability_le_one_le_variance _ hmean
    _ ≤ _ := div_le_div_of_nonneg_right hvar (sq_nonneg _)

end

end

/-! ### Upstream module `ErdosProblems/Erdos745/PairRatio.lean` -/

/-!
# The exact disjoint-set correction in component second moments

At criticality the correction is at most one.  This is a finite inequality,
not an asymptotic independence assertion.
-/

/-- Probability that a uniformly chosen `l`-set avoids a fixed `k`-set,
written as a product of successive sampling factors. -/
noncomputable def disjointSetRatio (n k l : ℕ) : ℝ :=
  ∏ j ∈ Finset.range l, ((n - k - j : ℕ) : ℝ) / (n - j : ℕ)

theorem disjointSetRatio_eq_choose_ratio (n k l : ℕ) :
    disjointSetRatio n k l = ((n - k).choose l : ℝ) / (n.choose l : ℝ) := by
  rw [disjointSetRatio, Finset.prod_div_distrib]
  simp only [← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  exact mul_div_mul_left _ _ (by positivity : (l.factorial : ℝ) ≠ 0)

theorem disjointSetRatio_le_power {n k l : ℕ}
    (hn : 0 < n) (hkl : k + l ≤ n) :
    disjointSetRatio n k l ≤ (1 - (k : ℝ) / n) ^ l := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hk : k ≤ n := by omega
  have hbase : 0 ≤ 1 - (k : ℝ) / n := by
    rw [sub_nonneg, div_le_one hnR]
    exact_mod_cast hk
  calc
    disjointSetRatio n k l ≤
        ∏ _j ∈ Finset.range l, (1 - (k : ℝ) / n) := by
      apply Finset.prod_le_prod
      · intro j _
        positivity
      · intro j hj
        have hjl : j < l := Finset.mem_range.mp hj
        have hjnk : j ≤ n - k := by omega
        have hjn : j ≤ n := by omega
        have hden : (0 : ℝ) < (n : ℝ) - j := by
          have hjnR : (j : ℝ) < n := by exact_mod_cast (show j < n by omega)
          linarith
        rw [Nat.cast_sub hjnk, Nat.cast_sub hk, Nat.cast_sub hjn]
        have hdiv : (k : ℝ) / n ≤ (k : ℝ) / ((n : ℝ) - j) := by
          apply div_le_div_of_nonneg_left (Nat.cast_nonneg k) hden
          linarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg j]
        calc
          ((n : ℝ) - k - j) / ((n : ℝ) - j) =
              1 - (k : ℝ) / ((n : ℝ) - j) := by field_simp; ring
          _ ≤ 1 - (k : ℝ) / n := sub_le_sub_left hdiv 1
    _ = (1 - (k : ℝ) / n) ^ l := by simp

theorem one_sub_div_le_critical_power {n : ℕ} (hn : 0 < n) (k : ℕ) :
    1 - (k : ℝ) / n ≤ (1 - 1 / (n : ℝ)) ^ k := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hdiv : (1 : ℝ) / n ≤ 1 := by
    exact (div_le_one (by positivity)).mpr hnR
  have h := one_add_mul_le_pow (a := -(1 / (n : ℝ))) (by linarith) k
  simpa [sub_eq_add_neg, div_eq_mul_inv] using h

/-- The loss from choosing disjoint vertex sets cancels at least all of the
positive dependence from the common absent cut edges at `p = 1/n`. -/
theorem disjointSetRatio_le_critical_power {n k l : ℕ}
    (hn : 0 < n) (hkl : k + l ≤ n) :
    disjointSetRatio n k l ≤ (1 - 1 / (n : ℝ)) ^ (k * l) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hk : (k : ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
  have hbase : 0 ≤ 1 - (k : ℝ) / n := by
    rw [sub_nonneg, div_le_one hnR]
    exact hk
  calc
    disjointSetRatio n k l ≤ (1 - (k : ℝ) / n) ^ l :=
      disjointSetRatio_le_power hn hkl
    _ ≤ ((1 - 1 / (n : ℝ)) ^ k) ^ l :=
      pow_le_pow_left₀ hbase (one_sub_div_le_critical_power hn k) l
    _ = _ := (pow_mul _ _ _).symm

/-- The critical correction in a form that also covers impossible disjoint sizes. -/
theorem critical_choose_pair_bound {n k l : ℕ} (hn : 2 ≤ n) (hk : k ≤ n) :
    ((n - k).choose l : ℝ) ≤ (n.choose l : ℝ) * (1 - 1 / (n : ℝ)) ^ (k * l) := by
  have hnR : (1 : ℝ) < n := by exact_mod_cast hn
  have hq : 0 ≤ 1 - 1 / (n : ℝ) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    exact hnR.le
  by_cases hkl : k + l ≤ n
  · have hl : l ≤ n := by omega
    have hchoose : (0 : ℝ) < n.choose l := by exact_mod_cast Nat.choose_pos hl
    have h := disjointSetRatio_le_critical_power (by omega : 0 < n) hkl
    rw [disjointSetRatio_eq_choose_ratio, div_le_iff₀ hchoose] at h
    simpa only [mul_comm] using h
  · have hlt : n - k < l := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq _)

/-! ### Upstream module `ErdosProblems/Erdos746/Model.lean` -/

/-!
# The uniform fixed-edge random-graph model

This file gives an exact finite model of `G(n, m)`.  A sample is an
`m`-element subset of the edge type of the complete graph on `Fin n`; its
probability is the corresponding finite count divided by the total number of
samples.  We also give the deterministic part of the usual random-order
coupling: revealing a prefix of one ordering of all edges produces nested
graphs, so every increasing graph property (in particular Hamiltonicity) is
preserved as more edges are revealed.
-/

namespace Erdos746

noncomputable section

/-- The set of all possible (non-loop) edges on `Fin n`. -/
def completeEdgeSet (n : ℕ) : Set (Sym2 (Fin n)) :=
  (⊤ : SimpleGraph (Fin n)).edgeSet

/-- The finite type of possible edges on `Fin n`, presented as the subtype of
the complete graph's edge finset. -/
abbrev Edge (n : ℕ) := (⊤ : SimpleGraph (Fin n)).edgeFinset

/-- The number of possible edges on `n` labelled vertices. -/
def edgeCount (n : ℕ) : ℕ := n.choose 2

/-- The inclusion of the edge type into unordered pairs of vertices. -/
def edgeEmbedding (n : ℕ) : Edge n ↪ Sym2 (Fin n) :=
  Function.Embedding.subtype
    (fun e => e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset)

/-- The complete graph on `Fin n` has exactly `n.choose 2` possible edges. -/
@[simp]
theorem card_edge (n : ℕ) : Fintype.card (Edge n) = edgeCount n := by
  change Fintype.card ↥((⊤ : SimpleGraph (Fin n)).edgeFinset) = edgeCount n
  rw [Fintype.card_coe, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  simp [edgeCount]

/-- Turn a finite set of possible edges into the corresponding simple graph. -/
def graphOfEdges {n : ℕ} (s : Finset (Edge n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (s.map (edgeEmbedding n) : Set (Sym2 (Fin n)))

theorem coe_map_edgeEmbedding_subset_complete {n : ℕ} (s : Finset (Edge n)) :
    (s.map (edgeEmbedding n) : Set (Sym2 (Fin n))) ⊆ completeEdgeSet n := by
  intro e he
  simp only [Finset.mem_coe, Finset.mem_map] at he
  obtain ⟨e, _he, rfl⟩ := he
  exact SimpleGraph.mem_edgeFinset.mp e.property

theorem map_edgeEmbedding_disjoint_diag {n : ℕ} (s : Finset (Edge n)) :
    Disjoint (s.map (edgeEmbedding n) : Set (Sym2 (Fin n))) Sym2.diagSet := by
  rw [Set.disjoint_left]
  intro e hes hediag
  have hecomplete := coe_map_edgeEmbedding_subset_complete s hes
  have hnondiag : e ∉ Sym2.diagSet := by
    simpa [completeEdgeSet, SimpleGraph.edgeSet_top] using hecomplete
  exact hnondiag hediag

/-- No edge is lost when a set of elements of `Edge n` is converted to a
simple graph. -/
@[simp]
theorem edgeSet_graphOfEdges {n : ℕ} (s : Finset (Edge n)) :
    (graphOfEdges s).edgeSet = (s.map (edgeEmbedding n) : Set (Sym2 (Fin n))) := by
  rw [graphOfEdges, SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left]
  exact map_edgeEmbedding_disjoint_diag s

@[simp]
theorem ncard_edgeSet_graphOfEdges {n : ℕ} (s : Finset (Edge n)) :
    (graphOfEdges s).edgeSet.ncard = s.card := by
  rw [edgeSet_graphOfEdges, Set.ncard_coe_finset, Finset.card_map]

theorem graphOfEdges_mono {n : ℕ} {s t : Finset (Edge n)} (hst : s ⊆ t) :
    graphOfEdges s ≤ graphOfEdges t := by
  rw [← SimpleGraph.edgeSet_subset_edgeSet]
  simp only [edgeSet_graphOfEdges, Finset.coe_subset]
  exact Finset.map_subset_map.mpr hst

/-! ## Deterministic random-order coupling interface -/

end

end Erdos746

/-! ### Upstream module `ErdosProblems/Erdos746/BinomialBounds.lean` -/

/-!
# Finite binomial tail bounds for Erdős 746

This file keeps the probabilistic estimates used by the random-graph
argument entirely finite.  `binomialTerm a q i` is the mass of the `i`th
layer in a binomial experiment with `a` trials and success parameter `q`.
The main estimates are proved by multiplying every tail term by an
exponential weight and applying the finite binomial theorem.
-/

namespace Erdos746

noncomputable section

/-! ## Exponential-moment bounds -/

end

end Erdos746

/-! ### Upstream module `ErdosProblems/Erdos746/BernoulliFinset.lean` -/

/-!
# Bernoulli product probability on a finite powerset

This file develops the elementary finite probability space in which every
element of a finite set `U` is selected independently with probability `p`.
All probabilities are explicit finite sums, so no measurability hypotheses
are needed.
-/

namespace Erdos746.BernoulliFinset

noncomputable section

variable {α : Type*} [DecidableEq α]

/-- Bernoulli weight of `A` relative to the finite universe `U`.  The intended
sample space is `U.powerset`; outside that sample space the value is merely a
convenient total extension. -/
def weight (U : Finset α) (p : ℝ) (A : Finset α) : ℝ :=
  p ^ A.card * (1 - p) ^ (U.card - A.card)

/-- Mass of an event in the finite Bernoulli subset space. -/
def eventMass (U : Finset α) (p : ℝ) (event : Finset α → Prop) : ℝ := by
  classical
  exact ∑ A ∈ U.powerset.filter event, weight U p A

/-- On subsets of `U`, the power formula for `weight` agrees with the usual
coordinatewise Bernoulli product. -/
theorem weight_eq_prod {U A : Finset α} (hA : A ⊆ U) (p : ℝ) :
    weight U p A =
      (∏ _i ∈ A, p) * ∏ _i ∈ U \ A, (1 - p) := by
  rw [weight, Finset.prod_const, Finset.prod_const]
  congr 2
  rw [Finset.card_sdiff]
  simp [Finset.inter_eq_left.mpr hA]

omit [DecidableEq α] in
/-- The Bernoulli weights have total mass one. -/
@[simp] theorem sum_weight_powerset (U : Finset α) (p : ℝ) :
    (∑ A ∈ U.powerset, weight U p A) = 1 := by
  classical
  calc
    (∑ A ∈ U.powerset, weight U p A) =
        ∑ A ∈ U.powerset,
          (∏ _i ∈ A, p) * ∏ _i ∈ U \ A, (1 - p) := by
            apply Finset.sum_congr rfl
            intro A hA
            exact weight_eq_prod (Finset.mem_powerset.mp hA) p
    _ = ∏ _i ∈ U, (p + (1 - p)) := by
      rw [Finset.prod_add]
    _ = 1 := by simp

omit [DecidableEq α] in
@[simp] theorem eventMass_true (U : Finset α) (p : ℝ) :
    eventMass U p (fun _ => True) = 1 := by
  classical
  simp [eventMass]

omit [DecidableEq α] in
/-- Every atom has nonnegative mass when `p ∈ [0,1]`. -/
theorem weight_nonneg {U A : Finset α} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ weight U p A := by
  classical
  exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _)

omit [DecidableEq α] in
/-- The union bound for two events. -/
theorem eventMass_or_le (U : Finset α) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (event₁ event₂ : Finset α → Prop) :
    eventMass U p (fun A => event₁ A ∨ event₂ A) ≤
      eventMass U p event₁ + eventMass U p event₂ := by
  classical
  unfold eventMass
  simp_rw [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro A hAU
  by_cases h₁ : event₁ A <;> by_cases h₂ : event₂ A
  · simp [h₁, h₂, weight_nonneg hp0 hp1]
  · simp [h₁, h₂]
  · simp [h₁, h₂]
  · simp only [h₁, h₂, false_or, if_false]
    norm_num

private theorem cylinder_summand {U S T A : Finset α} (hAU : A ⊆ U)
    (hSU : S ⊆ U) (p : ℝ) :
    ((∏ i ∈ A, if i ∈ T then 0 else p) *
        ∏ i ∈ U \ A, if i ∈ S then 0 else (1 - p)) =
      if S ⊆ A ∧ Disjoint T A then weight U p A else 0 := by
  classical
  by_cases hC : S ⊆ A ∧ Disjoint T A
  · rw [if_pos hC]
    have hleft : (∏ i ∈ A, if i ∈ T then 0 else p) = ∏ _i ∈ A, p := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [if_neg]
      exact fun hiT => Finset.disjoint_left.mp hC.2 hiT hi
    have hright :
        (∏ i ∈ U \ A, if i ∈ S then 0 else (1 - p)) =
          ∏ _i ∈ U \ A, (1 - p) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [if_neg]
      exact fun hiS => (Finset.mem_sdiff.mp hi).2 (hC.1 hiS)
    rw [hleft, hright, ← weight_eq_prod hAU p]
  · rw [if_neg hC]
    by_cases hSA : S ⊆ A
    · have hnotD : ¬ Disjoint T A := fun hD => hC ⟨hSA, hD⟩
      obtain ⟨i, hiT, hiA⟩ := Finset.not_disjoint_iff.mp hnotD
      have hprod : (∏ j ∈ A, if j ∈ T then (0 : ℝ) else p) = 0 := by
        apply Finset.prod_eq_zero hiA
        exact if_pos hiT
      rw [hprod, zero_mul]
    · obtain ⟨i, hiS, hiA⟩ := Finset.not_subset.mp hSA
      have hiUA : i ∈ U \ A := Finset.mem_sdiff.mpr ⟨hSU hiS, hiA⟩
      have hprod :
          (∏ j ∈ U \ A, if j ∈ S then (0 : ℝ) else (1 - p)) = 0 := by
        apply Finset.prod_eq_zero hiUA
        exact if_pos hiS
      rw [hprod, mul_zero]

/-- The coordinate product whose `prod_add` expansion selects exactly the
subsets containing `S` and avoiding `T`. -/
private theorem cylinder_coordinate_product {U S T : Finset α}
    (hSU : S ⊆ U) (hTU : T ⊆ U) (hST : Disjoint S T) (p : ℝ) :
    (∏ i ∈ U,
        ((if i ∈ T then 0 else p) +
          if i ∈ S then 0 else (1 - p))) =
      p ^ S.card * (1 - p) ^ T.card := by
  classical
  have hpoint : ∀ i ∈ U,
      ((if i ∈ T then 0 else p) +
          if i ∈ S then 0 else (1 - p)) =
        if i ∈ S then p else if i ∈ T then (1 - p) else 1 := by
    intro i hi
    by_cases hiS : i ∈ S
    · have hiT : i ∉ T := fun hiT => Finset.disjoint_left.mp hST hiS hiT
      simp [hiS, hiT]
    · by_cases hiT : i ∈ T <;> simp [hiS, hiT]
  have hrepl :
      (∏ i ∈ U,
          ((if i ∈ T then 0 else p) +
            if i ∈ S then 0 else (1 - p))) =
        ∏ i ∈ U, if i ∈ S then p else if i ∈ T then (1 - p) else 1 := by
    apply Finset.prod_congr rfl
    intro i hi
    exact hpoint i hi
  rw [hrepl]
  rw [Finset.prod_ite]
  have hfilterS : U.filter (fun i => i ∈ S) = S := by
    ext i
    simp [hSU]
  rw [hfilterS, Finset.prod_const]
  have hfilterT : U.filter (fun i => i ∉ S ∧ i ∈ T) = T := by
    ext i
    constructor
    · simp only [Finset.mem_filter]
      exact fun hi => hi.2.2
    · intro hiT
      simp only [Finset.mem_filter]
      exact ⟨hTU hiT, fun hiS => Finset.disjoint_left.mp hST hiS hiT, hiT⟩
  rw [Finset.prod_ite]
  simp only [Finset.filter_filter]
  rw [hfilterT, Finset.prod_const]
  simp

omit [DecidableEq α] in
/-- Exact cylinder probability: every coordinate of `S` is selected, every
coordinate of the disjoint set `T` is absent, and all other coordinates are
free. -/
theorem eventMass_contains_disjoint {U S T : Finset α}
    (hSU : S ⊆ U) (hTU : T ⊆ U) (hST : Disjoint S T) (p : ℝ) :
    eventMass U p (fun A => S ⊆ A ∧ Disjoint T A) =
      p ^ S.card * (1 - p) ^ T.card := by
  classical
  unfold eventMass
  rw [Finset.sum_filter]
  rw [← cylinder_coordinate_product hSU hTU hST p]
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro A hA
  by_cases hC : S ⊆ A ∧ Disjoint T A
  · simpa [hC] using
      (cylinder_summand (T := T) (Finset.mem_powerset.mp hA) hSU p).symm
  · simpa [hC] using
      (cylinder_summand (T := T) (Finset.mem_powerset.mp hA) hSU p).symm

/-- Bernoulli atom weights factor over two disjoint coordinate blocks. -/
theorem weight_union_of_disjoint {U V A B : Finset α} (hUV : Disjoint U V)
    (hAU : A ⊆ U) (hBV : B ⊆ V) (p : ℝ) :
    weight (U ∪ V) p (A ∪ B) = weight U p A * weight V p B := by
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    exact Finset.disjoint_left.mp hUV (hAU hiA) (hBV hiB)
  have hAc : A.card ≤ U.card := Finset.card_le_card hAU
  have hBc : B.card ≤ V.card := Finset.card_le_card hBV
  have hsub :
      U.card + V.card - (A.card + B.card) =
        (U.card - A.card) + (V.card - B.card) := by omega
  simp only [weight, Finset.card_union_of_disjoint hUV,
    Finset.card_union_of_disjoint hAB, hsub, pow_add]
  ring

private theorem subset_eq_inter_union_inter {U V C : Finset α}
    (hC : C ⊆ U ∪ V) : C ∩ U ∪ C ∩ V = C := by
  ext i
  constructor
  · simp only [Finset.mem_union, Finset.mem_inter]
    exact fun h => h.elim And.left And.left
  · intro hiC
    have hiUV := hC hiC
    simp only [Finset.mem_union, Finset.mem_inter] at hiUV ⊢
    exact hiUV.elim (fun hiU => Or.inl ⟨hiC, hiU⟩)
      (fun hiV => Or.inr ⟨hiC, hiV⟩)

/-- Reindexing a powerset of a disjoint union by the pair of its blockwise
intersections. -/
theorem sum_powerset_union_of_disjoint {M : Type*} [AddCommMonoid M]
    {U V : Finset α} (hUV : Disjoint U V) (f : Finset α → Finset α → M) :
    (∑ C ∈ (U ∪ V).powerset, f (C ∩ U) (C ∩ V)) =
      ∑ A ∈ U.powerset, ∑ B ∈ V.powerset, f A B := by
  classical
  suffices hsum :
      (∑ C ∈ (U ∪ V).powerset, f (C ∩ U) (C ∩ V)) =
        ∑ z ∈ U.powerset ×ˢ V.powerset, f z.1 z.2 by
    rw [Finset.sum_product] at hsum
    exact hsum
  apply Finset.sum_bij
      (fun C _ => (C ∩ U, C ∩ V))
  · intro C hC
    have hsub := Finset.mem_powerset.mp hC
    simp only [Finset.mem_product, Finset.mem_powerset]
    constructor
    · intro i hi
      exact (Finset.mem_inter.mp hi).2
    · intro i hi
      exact (Finset.mem_inter.mp hi).2
  · intro C₁ hC₁ C₂ hC₂ heq
    apply Finset.ext
    intro i
    have hrec₁ := subset_eq_inter_union_inter (Finset.mem_powerset.mp hC₁)
    have hrec₂ := subset_eq_inter_union_inter (Finset.mem_powerset.mp hC₂)
    have hfst : C₁ ∩ U = C₂ ∩ U := congrArg Prod.fst heq
    have hsnd : C₁ ∩ V = C₂ ∩ V := congrArg Prod.snd heq
    rw [← hrec₁, ← hrec₂, hfst, hsnd]
  · rintro ⟨A, B⟩ hAB
    simp only [Finset.mem_product, Finset.mem_powerset] at hAB
    refine ⟨A ∪ B, ?_, ?_⟩
    · rw [Finset.mem_powerset]
      intro i hi
      rcases Finset.mem_union.mp hi with hiA | hiB
      · exact Finset.mem_union_left _ (hAB.1 hiA)
      · exact Finset.mem_union_right _ (hAB.2 hiB)
    · apply Prod.ext
      · ext i
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hiA | hiB, hiU⟩
          · exact hiA
          · exact False.elim (Finset.disjoint_left.mp hUV hiU (hAB.2 hiB))
        · exact fun hiA => ⟨Or.inl hiA, hAB.1 hiA⟩
      · ext i
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hiA | hiB, hiV⟩
          · exact False.elim (Finset.disjoint_left.mp hUV (hAB.1 hiA) hiV)
          · exact hiB
        · exact fun hiB => ⟨Or.inr hiB, hAB.2 hiB⟩
  · intro C hC
    rfl

/-- Restricting an atom to two disjoint coordinate blocks factors its
weight. -/
theorem weight_inter_factor {U V C : Finset α} (hUV : Disjoint U V)
    (hC : C ⊆ U ∪ V) (p : ℝ) :
    weight (U ∪ V) p C =
      weight U p (C ∩ U) * weight V p (C ∩ V) := by
  calc
    weight (U ∪ V) p C =
        weight (U ∪ V) p (C ∩ U ∪ C ∩ V) := by
          rw [subset_eq_inter_union_inter hC]
    _ = weight U p (C ∩ U) * weight V p (C ∩ V) :=
      weight_union_of_disjoint hUV
        (fun _ hi => (Finset.mem_inter.mp hi).2)
        (fun _ hi => (Finset.mem_inter.mp hi).2) p

/-- Arbitrary events depending separately on two disjoint coordinate blocks
are independent. -/
theorem eventMass_inter_factor {U V : Finset α} (hUV : Disjoint U V)
    (p : ℝ) (eventU eventV : Finset α → Prop) :
    eventMass (U ∪ V) p
        (fun C => eventU (C ∩ U) ∧ eventV (C ∩ V)) =
      eventMass U p eventU * eventMass V p eventV := by
  classical
  unfold eventMass
  simp_rw [Finset.sum_filter]
  trans ∑ C ∈ (U ∪ V).powerset,
        (if eventU (C ∩ U) then weight U p (C ∩ U) else 0) *
          (if eventV (C ∩ V) then weight V p (C ∩ V) else 0)
  · apply Finset.sum_congr rfl
    intro C hC
    have hweight := weight_inter_factor hUV (Finset.mem_powerset.mp hC) p
    by_cases hEU : eventU (C ∩ U) <;>
      by_cases hEV : eventV (C ∩ V) <;> simp [hEU, hEV, hweight]
  · trans ∑ A ∈ U.powerset, ∑ B ∈ V.powerset,
        (if eventU A then weight U p A else 0) *
          (if eventV B then weight V p B else 0)
    · exact sum_powerset_union_of_disjoint (M := ℝ) hUV
        (fun A B =>
          (if eventU A then weight U p A else 0) *
            (if eventV B then weight V p B else 0))
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro A hA
    rw [Finset.mul_sum]

/-- An event depending only on the coordinates in `V` has the same mass in
any larger Bernoulli universe `U`.  This is the main adapter from local
coordinate calculations to graph events with many irrelevant edges. -/
theorem eventMass_restrict {U V : Finset α} (hVU : V ⊆ U) (p : ℝ)
    (event : Finset α → Prop) :
    eventMass U p (fun A => event (A ∩ V)) = eventMass V p event := by
  classical
  have hdis : Disjoint V (U \ V) := by
    rw [Finset.disjoint_left]
    intro x hxV hxUV
    exact (Finset.mem_sdiff.mp hxUV).2 hxV
  calc
    eventMass U p (fun A => event (A ∩ V)) =
        eventMass (V ∪ (U \ V)) p (fun A => event (A ∩ V)) := by
          rw [Finset.union_sdiff_of_subset hVU]
    _ = eventMass (V ∪ (U \ V)) p
          (fun A => event (A ∩ V) ∧ True) := by simp
    _ = eventMass V p event * eventMass (U \ V) p (fun _ => True) :=
      eventMass_inter_factor hdis p event (fun _ => True)
    _ = eventMass V p event := by simp

end

end Erdos746.BernoulliFinset

/-! ### Upstream module `ErdosProblems/Erdos745/EdgeLaw.lean` -/

section
/-!
# Finite edge coordinates for the exact random-graph measure

This adapter reuses the finite Bernoulli calculations from Erdős 746 and
proves that they compute the same probabilities as Mathlib's graph measure.
-/

open _root_.MeasureTheory _root_.ProbabilityTheory
noncomputable section

attribute [local instance] Classical.propDecidable

/-- The possible edges on the labelled vertex set. -/
abbrev Edge (n : ℕ) : Type := Erdos746.Edge n

/-- A graph's edge set in the finite coordinate type of possible edges. -/
def edgeCoordinates {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Edge n) :=
  Finset.univ.filter fun e ↦ e.val ∈ G.edgeSet

@[simp] theorem mem_edgeCoordinates {n : ℕ} (G : SimpleGraph (Fin n))
    (e : Edge n) : e ∈ edgeCoordinates G ↔ e.val ∈ G.edgeSet := by
  simp [edgeCoordinates]

theorem graphOfEdges_injective {n : ℕ} :
    Function.Injective (Erdos746.graphOfEdges : Finset (Edge n) → SimpleGraph (Fin n)) := by
  intro A B hAB
  have h := congrArg SimpleGraph.edgeSet hAB
  simpa only [Erdos746.edgeSet_graphOfEdges, Finset.coe_inj, Finset.map_inj] using h

@[simp] theorem graphOfEdges_edgeCoordinates {n : ℕ} (G : SimpleGraph (Fin n)) :
    Erdos746.graphOfEdges (edgeCoordinates G) = G := by
  apply SimpleGraph.edgeSet_injective
  rw [Erdos746.edgeSet_graphOfEdges]
  ext e
  simp only [Finset.mem_coe, Finset.mem_map, mem_edgeCoordinates]
  constructor
  · rintro ⟨e', he', rfl⟩
    exact he'
  · intro he
    have heTop : e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset := by
      apply SimpleGraph.mem_edgeFinset.mpr
      exact SimpleGraph.edgeSet_mono le_top he
    exact ⟨⟨e, heTop⟩, he, rfl⟩

@[simp] theorem edgeCoordinates_graphOfEdges {n : ℕ} (A : Finset (Edge n)) :
    edgeCoordinates (Erdos746.graphOfEdges A) = A := by
  apply graphOfEdges_injective
  exact graphOfEdges_edgeCoordinates _

/-- The finite edge-coordinate presentation is a bijection, not a change of model. -/
def graphEdgeEquiv (n : ℕ) : Finset (Edge n) ≃ SimpleGraph (Fin n) where
  toFun := Erdos746.graphOfEdges
  invFun := edgeCoordinates
  left_inv := edgeCoordinates_graphOfEdges
  right_inv := graphOfEdges_edgeCoordinates

theorem atomWeight_graphOfEdges (lam : ℝ) (n : ℕ) (A : Finset (Edge n)) :
    atomWeight lam n (Erdos746.graphOfEdges A) =
      Erdos746.BernoulliFinset.weight Finset.univ (edgeProbability lam n : ℝ) A := by
  rw [atomWeight, measureReal_def, randomGraph, SimpleGraph.binomialRandom_singleton,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow]
  have hcard : (Finset.univ : Finset (Edge n)).card = n.choose 2 := by
    rw [Finset.card_univ]
    exact Erdos746.card_edge n
  rw [Erdos746.BernoulliFinset.weight, hcard]
  simp

/-- Equality of all event probabilities in the measure and finite-sum presentations. -/
theorem probability_eq_edgeEventMass (lam : ℝ) (n : ℕ)
    (P : SimpleGraph (Fin n) → Prop) :
    probability lam n P =
      Erdos746.BernoulliFinset.eventMass Finset.univ (edgeProbability lam n : ℝ)
        (fun A ↦ P (Erdos746.graphOfEdges A)) := by
  rw [probability_eq_sum]
  have hsum := (graphEdgeEquiv n).sum_comp
    (fun G ↦ if P G then atomWeight lam n G else 0)
  rw [← hsum]
  unfold Erdos746.BernoulliFinset.eventMass
  rw [Finset.sum_filter]
  have hpowerset : (Finset.univ : Finset (Edge n)).powerset = Finset.univ := by
    ext A
    simp only [Finset.mem_powerset, Finset.mem_univ, iff_true]
    exact Finset.subset_univ A
  rw [hpowerset]
  apply Finset.sum_congr rfl
  intro A _
  change (if P (Erdos746.graphOfEdges A) then
      atomWeight lam n (Erdos746.graphOfEdges A) else 0) = _
  rw [atomWeight_graphOfEdges]

/-- Exact probability of prescribing arbitrary disjoint present and absent
edge sets.  Every unprescribed edge remains free. -/
theorem probability_edge_cylinder (lam : ℝ) (n : ℕ)
    (S T : Finset (Edge n)) (hST : Disjoint S T) :
    probability lam n (fun G ↦ S ⊆ edgeCoordinates G ∧
      Disjoint T (edgeCoordinates G)) =
        (edgeProbability lam n : ℝ) ^ S.card *
          (1 - (edgeProbability lam n : ℝ)) ^ T.card := by
  rw [probability_eq_edgeEventMass]
  simp only [edgeCoordinates_graphOfEdges]
  exact Erdos746.BernoulliFinset.eventMass_contains_disjoint
    (Finset.subset_univ S) (Finset.subset_univ T) hST _

/-- The common absent edges are the exact correction to multiplication of
two compatible edge-cylinder probabilities. -/
theorem probability_edge_cylinder_pair (lam : ℝ) (n : ℕ)
    (A B C D : Finset (Edge n)) (hAC : Disjoint A C)
    (hAB : Disjoint A B) (hAD : Disjoint A D)
    (hCB : Disjoint C B) (hCD : Disjoint C D) :
    probability lam n (fun G ↦
      (A ⊆ edgeCoordinates G ∧ Disjoint B (edgeCoordinates G)) ∧
      (C ⊆ edgeCoordinates G ∧ Disjoint D (edgeCoordinates G))) *
        (1 - (edgeProbability lam n : ℝ)) ^ (B ∩ D).card =
      probability lam n (fun G ↦ A ⊆ edgeCoordinates G ∧ Disjoint B (edgeCoordinates G)) *
        probability lam n (fun G ↦ C ⊆ edgeCoordinates G ∧ Disjoint D (edgeCoordinates G)) := by
  have hevent : (fun G ↦
      (A ⊆ edgeCoordinates G ∧ Disjoint B (edgeCoordinates G)) ∧
      (C ⊆ edgeCoordinates G ∧ Disjoint D (edgeCoordinates G))) =
      (fun G ↦ A ∪ C ⊆ edgeCoordinates G ∧ Disjoint (B ∪ D) (edgeCoordinates G)) := by
    funext G
    apply propext
    simp only [Finset.union_subset_iff, Finset.disjoint_union_left]
    tauto
  have hdis : Disjoint (A ∪ C) (B ∪ D) := by
    simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
    exact ⟨⟨hAB, hCB⟩, ⟨hAD, hCD⟩⟩
  rw [hevent, probability_edge_cylinder _ _ _ _ hdis,
    probability_edge_cylinder _ _ _ _ hAB, probability_edge_cylinder _ _ _ _ hCD,
    Finset.card_union_of_disjoint hAC, mul_assoc, ← pow_add,
    Finset.card_union_add_card_inter, pow_add, pow_add]
  ring

end

end

/-! ### Upstream module `ErdosProblems/Erdos745/TreeComponents.lean` -/

/-!
# Tree components as components and as vertex-set events
-/

noncomputable section

attribute [local instance] Classical.propDecidable

variable {V : Type*}

/-- No edge leaves the vertex set. -/
def IsClosedVertexSet (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S

theorem reachable_mem_of_closed {G : SimpleGraph V} {S : Finset V}
    (hS : IsClosedVertexSet G S) {u v : V} (hu : u ∈ S)
    (huv : G.Reachable u v) : v ∈ S := by
  obtain ⟨p⟩ := huv
  induction p with
  | nil => exact hu
  | @cons u w v huw p ih =>
      exact ih (hS u hu w huw)

/-- The finite vertex set is exactly one connected component. -/
def IsComponentSet (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ C : G.ConnectedComponent, C.supp = (S : Set V)

theorem componentSets_disjoint_of_ne {G : SimpleGraph V} {S U : Finset V}
    (hS : IsComponentSet G S) (hU : IsComponentSet G U) (hne : S ≠ U) : Disjoint S U := by
  obtain ⟨C, hC⟩ := hS
  obtain ⟨D, hD⟩ := hU
  have hCD : C ≠ D := by
    intro h
    subst D
    exact hne (Finset.coe_injective (hC.symm.trans hD))
  rw [← Finset.disjoint_coe, ← hC, ← hD]
  exact G.pairwise_disjoint_supp_connectedComponent hCD

theorem isComponentSet_iff_connected_closed (G : SimpleGraph V) (S : Finset V) :
    IsComponentSet G S ↔ (G.induce (S : Set V)).Connected ∧ IsClosedVertexSet G S := by
  constructor
  · rintro ⟨C, hC⟩
    constructor
    · have hconn := SimpleGraph.ConnectedComponent.connected_toSimpleGraph C
      change (G.induce C.supp).Connected at hconn
      rw [hC] at hconn
      exact hconn
    · intro u hu v huv
      have huC : u ∈ C.supp := by simpa only [hC, Finset.mem_coe] using hu
      have hvC := C.mem_supp_of_adj_mem_supp huC huv
      simpa only [hC, Finset.mem_coe] using hvC
  · rintro ⟨hconn, hclosed⟩
    obtain ⟨v⟩ := hconn.nonempty
    refine ⟨G.connectedComponentMk v.val, ?_⟩
    ext u
    constructor
    · intro hu
      exact reachable_mem_of_closed hclosed v.property
        ((G.connectedComponentMk v.val).reachable_of_mem_supp
          SimpleGraph.ConnectedComponent.connectedComponentMk_mem hu)
    · intro hu
      have hreach := (hconn.preconnected ⟨u, hu⟩ v).map
        (SimpleGraph.Embedding.induce (S : Set V)).toHom
      exact SimpleGraph.ConnectedComponent.sound hreach

/-- A vertex-set event specifying an isolated tree component. -/
def IsTreeComponentSet (G : SimpleGraph V) (S : Finset V) : Prop :=
  IsComponentSet G S ∧ (G.induce (S : Set V)).IsTree

theorem isTreeComponentSet_iff (G : SimpleGraph V) (S : Finset V) :
    IsTreeComponentSet G S ↔
      (G.induce (S : Set V)).IsTree ∧ IsClosedVertexSet G S := by
  rw [IsTreeComponentSet, isComponentSet_iff_connected_closed]
  constructor
  · rintro ⟨⟨_, hclosed⟩, htree⟩
    exact ⟨htree, hclosed⟩
  · rintro ⟨htree, hclosed⟩
    exact ⟨⟨htree.connected, hclosed⟩, htree⟩

variable [Fintype V] [DecidableEq V]

/-- Number of tree components whose orders belong to the finite window `I`. -/
def treeComponentCount (G : SimpleGraph V) (I : Finset ℕ) : ℕ :=
  (Finset.univ.filter fun C : G.ConnectedComponent ↦
    C.toSimpleGraph.IsTree ∧ C.supp.ncard ∈ I).card

theorem treeComponentCount_le_largeComponentCount (G : SimpleGraph V)
    (I : Finset ℕ) {k : ℕ} (hI : ∀ j ∈ I, k ≤ j) :
    treeComponentCount G I ≤ largeComponentCount G k := by
  apply Finset.card_le_card
  intro C hC
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
  exact hI _ hC.2

theorem le_secondLargestComponentOrder_of_two_trees (G : SimpleGraph V)
    (I : Finset ℕ) {k : ℕ} (hk : 0 < k) (hI : ∀ j ∈ I, k ≤ j)
    (hcount : 2 ≤ treeComponentCount G I) :
    k ≤ secondLargestComponentOrder G := by
  rw [le_secondLargestComponentOrder_iff_count G hk]
  exact hcount.trans (treeComponentCount_le_largeComponentCount G I hI)

theorem component_support_toFinset_injective (G : SimpleGraph V) :
    Function.Injective (fun C : G.ConnectedComponent ↦ C.supp.toFinset) := by
  intro C D hCD
  apply SimpleGraph.ConnectedComponent.supp_injective
  have h := congrArg (fun S : Finset V ↦ (S : Set V)) hCD
  simpa using h

/-- Exact conversion from quotient components to a finite sum over vertex sets. -/
theorem treeComponentCount_eq_vertexSet_count (G : SimpleGraph V) (I : Finset ℕ) :
    treeComponentCount G I =
      ((Finset.univ : Finset V).powerset.filter fun S ↦
        S.card ∈ I ∧ IsTreeComponentSet G S).card := by
  let Cset := (Finset.univ : Finset G.ConnectedComponent).filter fun C ↦
    C.toSimpleGraph.IsTree ∧ C.supp.ncard ∈ I
  have himage : Cset.image (fun C ↦ C.supp.toFinset) =
      (Finset.univ : Finset V).powerset.filter (fun S ↦
        S.card ∈ I ∧ IsTreeComponentSet G S) := by
    ext S
    constructor
    · intro hS
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hS
      have hC' : C.toSimpleGraph.IsTree ∧ C.supp.ncard ∈ I := by
        simpa only [Cset, Finset.mem_filter, Finset.mem_univ, true_and] using hC
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      refine ⟨?_, ⟨C, by simp⟩, ?_⟩
      · simpa only [← Set.ncard_eq_toFinset_card'] using hC'.2
      · rw [Set.coe_toFinset]
        exact hC'.1
    · intro hS
      obtain ⟨_, hsize, ⟨C, hC⟩, htree⟩ := Finset.mem_filter.mp hS
      have heq : C.supp.toFinset = S := by
        apply Finset.coe_injective
        simpa using hC
      refine Finset.mem_image.mpr ⟨C, ?_, heq⟩
      simp only [Cset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · change (G.induce C.supp).IsTree
        rw [hC]
        exact htree
      · simpa only [hC, Set.ncard_coe_finset] using hsize
  rw [← himage, Finset.card_image_of_injective _ (component_support_toFinset_injective G)]
  rfl

theorem treeComponentCount_singleton_eq (G : SimpleGraph V) (k : ℕ) :
    treeComponentCount G {k} =
      ((Finset.univ.powersetCard k).filter (IsTreeComponentSet G)).card := by
  rw [treeComponentCount_eq_vertexSet_count]
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton,
    Finset.mem_powersetCard]
  tauto

end

/-! ### Upstream module `ErdosProblems/Erdos745/Prufer.lean` -/

/-!
# Prüfer decoding for labelled trees

The decoder is defined on an ambient ordered finite type.  Removing a label
from the active vertex set leaves it isolated in the ambient graph, so the
recursive construction does not change its vertex type.
-/

namespace Prufer

noncomputable section

variable {V : Type*}

attribute [local instance] Classical.propDecidable

/-- All endpoints of graph edges belong to the active label set. -/
def SupportedOn (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ ⦃u v⦄, G.Adj u v → u ∈ S ∧ v ∈ S

theorem degree_eq_zero_of_supported [Fintype V] {G : SimpleGraph V} {S : Finset V}
    (hG : SupportedOn G S) {v : V} (hv : v ∉ S) : G.degree v = 0 := by
  classical
  rw [SimpleGraph.degree_eq_zero_iff_notMem_support]
  rintro ⟨w, hvw⟩
  exact hv (hG hvw).1

/-- The complete graph on the active labels, with all other labels isolated. -/
def completeOn (S : Finset V) : SimpleGraph V where
  Adj u v := u ∈ S ∧ v ∈ S ∧ u ≠ v
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2.2 rfl⟩

theorem completeOn_supported (S : Finset V) : SupportedOn (completeOn S) S := by
  intro u v h
  exact ⟨h.1, h.2.1⟩

theorem completeOn_pair (a b : V) :
    completeOn {a, b} = SimpleGraph.edge a b := by
  ext u v
  simp only [completeOn, SimpleGraph.edge_adj, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hu | hu, hv | hv, huv⟩
    · exact False.elim (huv (hu.trans hv.symm))
    · exact ⟨Or.inl ⟨hu, hv⟩, huv⟩
    · exact ⟨Or.inr ⟨hu, hv⟩, huv⟩
    · exact False.elim (huv (hu.trans hv.symm))
  · rintro ⟨⟨hu, hv⟩ | ⟨hu, hv⟩, huv⟩
    · exact ⟨Or.inl hu, Or.inr hv, huv⟩
    · exact ⟨Or.inr hu, Or.inl hv, huv⟩

theorem isAcyclic_edge (a b : V) : (SimpleGraph.edge a b).IsAcyclic := by
  by_cases hab : a = b
  · subst b
    simp
  · have hreach : ¬ (⊥ : SimpleGraph V).Reachable a b := by
      simpa only [SimpleGraph.reachable_bot] using hab
    simpa using SimpleGraph.IsAcyclic.sup_edge_of_not_reachable hreach
      (SimpleGraph.isAcyclic_bot (V := V))

theorem completeOn_acyclic {S : Finset V} (hS : S.card = 2) :
    (completeOn S).IsAcyclic := by
  obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp hS
  rw [completeOn_pair]
  exact isAcyclic_edge a b

/-- Labels still available but absent from the remaining Prüfer word. -/
def missingLabels (S : Finset V) (L : List V) : Finset V := S \ L.toFinset

theorem missingLabels_nonempty {S : Finset V} {L : List V}
    (hlen : L.length < S.card) : (missingLabels S L).Nonempty := by
  by_contra h
  have hempty : missingLabels S L = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
  have hsub : S ⊆ L.toFinset := Finset.sdiff_eq_empty_iff_subset.mp hempty
  have hcard := (Finset.card_le_card hsub).trans L.toFinset_card_le
  omega

variable [LinearOrder V]

def missingLabel (S : Finset V) (L : List V) (h : (missingLabels S L).Nonempty) : V :=
  (missingLabels S L).min' h

theorem missingLabel_mem {S : Finset V} {L : List V}
    (h : (missingLabels S L).Nonempty) : missingLabel S L h ∈ S :=
  (Finset.mem_sdiff.mp ((missingLabels S L).min'_mem h)).1

theorem missingLabel_not_mem {S : Finset V} {L : List V}
    (h : (missingLabels S L).Nonempty) : missingLabel S L h ∉ L := by
  have hnot := (Finset.mem_sdiff.mp ((missingLabels S L).min'_mem h)).2
  simpa only [missingLabel, List.mem_toFinset] using hnot

/-- The standard Prüfer decoder.  Invalid inputs are totalized by the empty
graph; all counting theorems will impose the exact length and membership conditions. -/
def decode (S : Finset V) : List V → SimpleGraph V
  | [] => completeOn S
  | a :: L =>
      if h : (missingLabels S (a :: L)).Nonempty then
        let v := missingLabel S (a :: L) h
        decode (S.erase v) L ⊔ SimpleGraph.edge v a
      else ⊥

theorem decode_supported (S : Finset V) (L : List V)
    (hL : ∀ v ∈ L, v ∈ S) : SupportedOn (decode S L) S := by
  induction L generalizing S with
  | nil => exact completeOn_supported S
  | cons a L ih =>
    unfold decode
    split_ifs with hm
    · let v := missingLabel S (a :: L) hm
      have hvS : v ∈ S := missingLabel_mem hm
      have hvL : v ∉ a :: L := missingLabel_not_mem hm
      have htail : ∀ u ∈ L, u ∈ S.erase v := by
        intro u hu
        exact Finset.mem_erase.mpr
          ⟨fun huv ↦ hvL (by simp [← huv, hu]), hL u (by simp [hu])⟩
      have hsup := ih (S.erase v) htail
      intro u w huw
      rcases huw with huw | huw
      · exact ⟨Finset.mem_of_mem_erase (hsup huw).1,
          Finset.mem_of_mem_erase (hsup huw).2⟩
      · rw [SimpleGraph.edge_adj] at huw
        have haS : a ∈ S := hL a (by simp)
        rcases huw.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hvS, haS⟩
        · exact ⟨haS, hvS⟩
    · intro u w huw
      exact False.elim huw

theorem decode_acyclic [Finite V] (S : Finset V) (L : List V)
    (hlen : S.card = L.length + 2) (hL : ∀ v ∈ L, v ∈ S) :
    (decode S L).IsAcyclic := by
  let := Fintype.ofFinite V
  induction L generalizing S with
  | nil => exact completeOn_acyclic (by simpa using hlen)
  | cons a L ih =>
    have hm : (missingLabels S (a :: L)).Nonempty :=
      missingLabels_nonempty (by simp only [List.length_cons] at hlen ⊢; omega)
    let v := missingLabel S (a :: L) hm
    have hvS : v ∈ S := missingLabel_mem hm
    have hvL : v ∉ a :: L := missingLabel_not_mem hm
    have hva : v ≠ a := fun h ↦ hvL (by simp [h])
    have htail : ∀ u ∈ L, u ∈ S.erase v := by
      intro u hu
      exact Finset.mem_erase.mpr
        ⟨fun huv ↦ hvL (by simp [← huv, hu]), hL u (by simp [hu])⟩
    have hsize : (S.erase v).card = L.length + 2 := by
      rw [Finset.card_erase_of_mem hvS]
      simp only [List.length_cons] at hlen
      omega
    have hacyc := ih (S.erase v) hsize htail
    have hzero : (decode (S.erase v) L).degree v = 0 :=
      degree_eq_zero_of_supported (decode_supported _ _ htail) (Finset.notMem_erase _ _)
    have hreach : ¬ (decode (S.erase v) L).Reachable v a :=
      SimpleGraph.not_reachable_of_left_degree_zero hva hzero
    rw [decode, dif_pos hm]
    exact hacyc.sup_edge_of_not_reachable hreach

/-- Ambient reachability between all active labels. -/
def ConnectedOn (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, G.Reachable u v

theorem decode_connectedOn (S : Finset V) (L : List V)
    (hlen : S.card = L.length + 2) (hL : ∀ v ∈ L, v ∈ S) :
    ConnectedOn (decode S L) S := by
  induction L generalizing S with
  | nil =>
    intro u hu v hv
    by_cases huv : u = v
    · subst v
      exact .rfl
    · exact (show (completeOn S).Adj u v from ⟨hu, hv, huv⟩).reachable
  | cons a L ih =>
    have hm : (missingLabels S (a :: L)).Nonempty :=
      missingLabels_nonempty (by simp only [List.length_cons] at hlen ⊢; omega)
    let w := missingLabel S (a :: L) hm
    have hwS : w ∈ S := missingLabel_mem hm
    have hwL : w ∉ a :: L := missingLabel_not_mem hm
    have hwa : w ≠ a := fun h ↦ hwL (by simp [h])
    have haS : a ∈ S := hL a (by simp)
    have htail : ∀ u ∈ L, u ∈ S.erase w := by
      intro u hu
      exact Finset.mem_erase.mpr
        ⟨fun huw ↦ hwL (by simp [← huw, hu]), hL u (by simp [hu])⟩
    have hsize : (S.erase w).card = L.length + 2 := by
      rw [Finset.card_erase_of_mem hwS]
      simp only [List.length_cons] at hlen
      omega
    have hc := ih (S.erase w) hsize htail
    have ha : a ∈ S.erase w := Finset.mem_erase.mpr ⟨hwa.symm, haS⟩
    rw [decode, dif_pos hm]
    have hedge : (decode (S.erase w) L ⊔ SimpleGraph.edge w a).Reachable w a := by
      apply SimpleGraph.Adj.reachable
      apply Or.inr
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hwa⟩
    intro u hu v hv
    by_cases huw : u = w
    · subst u
      by_cases hvw : v = w
      · subst v
        exact .rfl
      · exact hedge.trans ((hc a ha v (Finset.mem_erase.mpr ⟨hvw, hv⟩)).mono le_sup_left)
    · have hu' : u ∈ S.erase w := Finset.mem_erase.mpr ⟨huw, hu⟩
      by_cases hvw : v = w
      · subst v
        exact ((hc u hu' a ha).mono le_sup_left).trans hedge.symm
      · exact (hc u hu' v (Finset.mem_erase.mpr ⟨hvw, hv⟩)).mono le_sup_left

omit [LinearOrder V] in
theorem walk_support_subset {G : SimpleGraph V} {S : Finset V}
    (hG : SupportedOn G S) {u v : V} (p : G.Walk u v) (hu : u ∈ S) :
    ∀ w ∈ p.support, w ∈ S := by
  induction p with
  | nil => simpa using hu
  | @cons u w v huw p ih =>
    intro x hx
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hu
    · exact ih (hG huw).2 x hx

omit [LinearOrder V] in
theorem connected_induce_of_supported {G : SimpleGraph V} {S : Finset V}
    (hG : SupportedOn G S) (hc : ConnectedOn G S) (hne : S.Nonempty) :
    (G.induce (S : Set V)).Connected := by
  let : Nonempty (S : Set V) := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  refine ⟨?_⟩
  intro u v
  obtain ⟨p⟩ := hc u.val u.property v.val v.property
  exact ⟨p.induce (S : Set V) (walk_support_subset hG p u.property)⟩

/-- A valid Prüfer word always decodes to a tree on precisely the active labels. -/
theorem decode_isTree_induce [Finite V] (S : Finset V) (L : List V)
    (hlen : S.card = L.length + 2) (hL : ∀ v ∈ L, v ∈ S) :
    ((decode S L).induce (S : Set V)).IsTree := by
  refine ⟨connected_induce_of_supported (decode_supported S L hL)
    (decode_connectedOn S L hlen hL) ?_, (decode_acyclic S L hlen hL).induce _⟩
  exact Finset.card_pos.mp (by omega)

section

variable [Fintype V]
omit [LinearOrder V]

theorem neighborFinset_completeOn {S : Finset V} {u : V} (hu : u ∈ S) :
    (completeOn S).neighborFinset u = S.erase u := by
  ext v
  rw [SimpleGraph.mem_neighborFinset]
  change (u ∈ S ∧ v ∈ S ∧ u ≠ v) ↔ v ∈ S.erase u
  simp [hu, ne_comm, and_comm]

theorem degree_completeOn {S : Finset V} {u : V} (hu : u ∈ S) :
    (completeOn S).degree u = S.card - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_completeOn hu]
  exact Finset.card_erase_of_mem hu

theorem neighborFinset_edge (a b u : V) (hab : a ≠ b) :
    (SimpleGraph.edge a b).neighborFinset u =
      if u = a then {b} else if u = b then {a} else ∅ := by
  ext v
  by_cases hua : u = a <;> by_cases hub : u = b <;>
    simp [SimpleGraph.mem_neighborFinset, SimpleGraph.edge_adj, hua, hub, hab,
      eq_comm] <;> aesop

theorem degree_edge (a b u : V) (hab : a ≠ b) :
    (SimpleGraph.edge a b).degree u =
      if u = a then 1 else if u = b then 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_edge a b u hab]
  split_ifs <;> simp

theorem degree_sup_edge_of_isolated (G : SimpleGraph V) (a b u : V)
    (ha : G.degree a = 0) :
    (G ⊔ SimpleGraph.edge a b).degree u =
      G.degree u + (SimpleGraph.edge a b).degree u := by
  have hiso (v : V) : ¬G.Adj a v := by
    intro hav
    have hp : 0 < G.degree a := (G.degree_pos_iff_exists_adj a).mpr ⟨v, hav⟩
    omega
  have hdis : Disjoint (G.neighborFinset u) ((SimpleGraph.edge a b).neighborFinset u) := by
    rw [Finset.disjoint_left]
    intro v hGu he
    rw [SimpleGraph.mem_neighborFinset] at hGu he
    rw [SimpleGraph.edge_adj] at he
    rcases he.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hiso _ hGu
    · exact hiso _ hGu.symm
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_sup,
    Finset.card_union_of_disjoint hdis]
  simp only [SimpleGraph.card_neighborFinset_eq_degree]

end

theorem degree_decode [Fintype V] (S : Finset V) (L : List V)
    (hlen : S.card = L.length + 2) (hL : ∀ v ∈ L, v ∈ S)
    {u : V} (hu : u ∈ S) :
    (decode S L).degree u = L.count u + 1 := by
  induction L generalizing S with
  | nil =>
    rw [decode, degree_completeOn hu]
    simp only [List.length_nil] at hlen
    simp [hlen]
  | cons a L ih =>
    have hm : (missingLabels S (a :: L)).Nonempty :=
      missingLabels_nonempty (by simp only [List.length_cons] at hlen ⊢; omega)
    let v := missingLabel S (a :: L) hm
    have hvS : v ∈ S := missingLabel_mem hm
    have hvL : v ∉ a :: L := missingLabel_not_mem hm
    have hva : v ≠ a := fun h ↦ hvL (by simp [h])
    have htail : ∀ w ∈ L, w ∈ S.erase v := by
      intro w hw
      exact Finset.mem_erase.mpr
        ⟨fun hwv ↦ hvL (by simp [← hwv, hw]), hL w (by simp [hw])⟩
    have hsize : (S.erase v).card = L.length + 2 := by
      rw [Finset.card_erase_of_mem hvS]
      simp only [List.length_cons] at hlen
      omega
    have hzero : (decode (S.erase v) L).degree v = 0 :=
      degree_eq_zero_of_supported (decode_supported _ _ htail) (Finset.notMem_erase _ _)
    rw [decode, dif_pos hm]
    dsimp only
    have hadd := degree_sup_edge_of_isolated (decode (S.erase v) L) v a u hzero
    have hsum : (decode (S.erase v) L).degree u + (SimpleGraph.edge v a).degree u =
        (a :: L).count u + 1 := by
      rw [degree_edge v a u hva]
      by_cases huv : u = v
      · subst u
        rw [hzero]
        rw [List.count_eq_zero.mpr hvL]
        simp
      · rw [if_neg huv, ih (S.erase v) hsize htail (Finset.mem_erase.mpr ⟨huv, hu⟩)]
        by_cases hua : u = a
        · subst u
          simp
        · simp [hua, Ne.symm hua]
    simpa only [← SimpleGraph.card_neighborSet_eq_degree,
      Fintype.card_eq_nat_card] using hadd.trans hsum

/-- The missing letters are precisely the leaves of the decoded tree. -/
theorem missingLabels_eq_leaves [Finite V] (S : Finset V) (L : List V)
    (hlen : S.card = L.length + 2) (hL : ∀ v ∈ L, v ∈ S) :
    missingLabels S L = S.filter (fun u ↦ Nat.card ((decode S L).neighborSet u) = 1) := by
  let := Fintype.ofFinite V
  ext u
  by_cases hu : u ∈ S
  · have hd := degree_decode S L hlen hL hu
    rw [← SimpleGraph.card_neighborSet_eq_degree, Fintype.card_eq_nat_card] at hd
    simp only [missingLabels, Finset.mem_sdiff, List.mem_toFinset,
      Finset.mem_filter, hu, true_and]
    rw [hd]
    constructor
    · intro h
      rw [List.count_eq_zero.mpr h]
    · intro h
      exact List.count_eq_zero.mp (by omega)
  · simp [missingLabels, hu]

theorem decode_adj_leaf_iff (S : Finset V) (a : V) (L : List V)
    (hm : (missingLabels S (a :: L)).Nonempty) (hL : ∀ v ∈ a :: L, v ∈ S)
    (u : V) :
    (decode S (a :: L)).Adj (missingLabel S (a :: L) hm) u ↔ u = a := by
  let v := missingLabel S (a :: L) hm
  have hvL : v ∉ a :: L := missingLabel_not_mem hm
  have hva : v ≠ a := fun h ↦ hvL (by simp [h])
  have htail : ∀ w ∈ L, w ∈ S.erase v := by
    intro w hw
    exact Finset.mem_erase.mpr
      ⟨fun hwv ↦ hvL (by simp [← hwv, hw]), hL w (by simp [hw])⟩
  have hnot : ¬ (decode (S.erase v) L).Adj v u := by
    intro h
    exact (Finset.notMem_erase v S) (decode_supported _ _ htail h).1
  rw [decode, dif_pos hm]
  change (decode (S.erase v) L).Adj v u ∨ (SimpleGraph.edge v a).Adj v u ↔ u = a
  simp only [hnot, false_or, SimpleGraph.edge_adj]
  constructor
  · rintro ⟨h | h, _⟩
    · exact h.2
    · exact (hva h.1).elim
  · rintro rfl
    exact ⟨Or.inl ⟨trivial, rfl⟩, hva⟩

/-- Adding the same isolated leaf is injective on graphs supported away from it. -/
theorem sup_edge_left_cancel {S : Finset V} {v a : V} {G H : SimpleGraph V}
    (hG : SupportedOn G (S.erase v)) (hH : SupportedOn H (S.erase v))
    (heq : G ⊔ SimpleGraph.edge v a = H ⊔ SimpleGraph.edge v a) : G = H := by
  ext u w
  have hnotG : G.Adj u w → ¬ (SimpleGraph.edge v a).Adj u w := by
    intro huw he
    have hu := (Finset.mem_erase.mp (hG huw).1).1
    have hw := (Finset.mem_erase.mp (hG huw).2).1
    rw [SimpleGraph.edge_adj] at he
    rcases he.1 with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact hu rfl
    · exact hw rfl
  have hnotH : H.Adj u w → ¬ (SimpleGraph.edge v a).Adj u w := by
    intro huw he
    have hu := (Finset.mem_erase.mp (hH huw).1).1
    have hw := (Finset.mem_erase.mp (hH huw).2).1
    rw [SimpleGraph.edge_adj] at he
    rcases he.1 with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact hu rfl
    · exact hw rfl
  have he : G.Adj u w ∨ (SimpleGraph.edge v a).Adj u w ↔
      H.Adj u w ∨ (SimpleGraph.edge v a).Adj u w := by
    exact congrArg (fun J : SimpleGraph V ↦ J.Adj u w) heq |>.to_iff
  tauto

/-- The standard Prüfer decoder is injective on valid words. -/
theorem decode_injective [Finite V] (S : Finset V) (L M : List V)
    (hLlen : S.card = L.length + 2) (hMlen : S.card = M.length + 2)
    (hL : ∀ v ∈ L, v ∈ S) (hM : ∀ v ∈ M, v ∈ S)
    (heq : decode S L = decode S M) : L = M := by
  induction L generalizing S M with
  | nil =>
    have : M.length = 0 := by simp only [List.length_nil] at hLlen; omega
    exact (List.length_eq_zero_iff.mp this).symm
  | cons a L ih =>
    cases M with
    | nil => simp only [List.length_cons, List.length_nil] at hLlen hMlen; omega
    | cons b M =>
      have hmL : (missingLabels S (a :: L)).Nonempty :=
        missingLabels_nonempty (by simp only [List.length_cons] at hLlen ⊢; omega)
      have hmM : (missingLabels S (b :: M)).Nonempty :=
        missingLabels_nonempty (by simp only [List.length_cons] at hMlen ⊢; omega)
      have hmiss : missingLabels S (a :: L) = missingLabels S (b :: M) := by
        rw [missingLabels_eq_leaves S (a :: L) hLlen hL,
          missingLabels_eq_leaves S (b :: M) hMlen hM, heq]
      let v := missingLabel S (a :: L) hmL
      have hvM : v = missingLabel S (b :: M) hmM := by
        dsimp [v, missingLabel]
        congr 1
      have hab : a = b := by
        have ha : (decode S (a :: L)).Adj v a :=
          (decode_adj_leaf_iff S a L hmL hL a).mpr rfl
        rw [heq, hvM] at ha
        exact (decode_adj_leaf_iff S b M hmM hM a).mp ha
      subst b
      have hvS : v ∈ S := missingLabel_mem hmL
      have hvL : v ∉ a :: L := missingLabel_not_mem hmL
      have hvM' : v ∉ a :: M := by rw [hvM]; exact missingLabel_not_mem hmM
      have htailL : ∀ w ∈ L, w ∈ S.erase v := by
        intro w hw
        exact Finset.mem_erase.mpr
          ⟨fun hwv ↦ hvL (by simp [← hwv, hw]), hL w (by simp [hw])⟩
      have htailM : ∀ w ∈ M, w ∈ S.erase v := by
        intro w hw
        exact Finset.mem_erase.mpr
          ⟨fun hwv ↦ hvM' (by simp [← hwv, hw]), hM w (by simp [hw])⟩
      have heq' : decode (S.erase v) L = decode (S.erase v) M := by
        apply sup_edge_left_cancel (a := a)
          (decode_supported _ _ htailL) (decode_supported _ _ htailM)
        rw [decode, dif_pos hmL, decode, dif_pos hmM] at heq
        simpa only [← hvM] using heq
      have hsizeL : (S.erase v).card = L.length + 2 := by
        rw [Finset.card_erase_of_mem hvS]
        simp only [List.length_cons] at hLlen
        omega
      have hsizeM : (S.erase v).card = M.length + 2 := by
        rw [Finset.card_erase_of_mem hvS]
        simp only [List.length_cons] at hMlen
        omega
      exact congrArg (List.cons a) (ih (S.erase v) M hsizeL hsizeM htailL htailM heq')

/-- A function-valued Prüfer word, decoded as a graph on all `n` labels. -/
def decodeWord {n : ℕ} (f : Fin (n - 2) → Fin n) : SimpleGraph (Fin n) :=
  decode Finset.univ (List.ofFn f)

theorem decodeWord_isTree {n : ℕ} (hn : 2 ≤ n) (f : Fin (n - 2) → Fin n) :
    (decodeWord f).IsTree := by
  have h := decode_isTree_induce (Finset.univ : Finset (Fin n)) (List.ofFn f)
    (by simp; omega) (by simp)
  rw [Finset.coe_univ] at h
  exact (SimpleGraph.induceUnivIso (decodeWord f)).isTree_iff.mp h

theorem decodeWord_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (decodeWord : (Fin (n - 2) → Fin n) → SimpleGraph (Fin n)) := by
  intro f g hfg
  apply List.ofFn_injective
  exact decode_injective Finset.univ (List.ofFn f) (List.ofFn g)
    (by simp; omega) (by simp; omega) (by simp) (by simp) hfg

/-- The tree-counting lower bound furnished by the injective Prüfer construction.
Surjectivity is not needed for the critical lower-tail argument. -/
theorem pow_le_card_trees {n : ℕ} (hn : 2 ≤ n) :
    n ^ (n - 2) ≤ Fintype.card {G : SimpleGraph (Fin n) // G.IsTree} := by
  let f : (Fin (n - 2) → Fin n) → {G : SimpleGraph (Fin n) // G.IsTree} :=
    fun w ↦ ⟨decodeWord w, decodeWord_isTree hn w⟩
  have hf : Function.Injective f := fun w z hwz ↦
    decodeWord_injective hn (congrArg Subtype.val hwz)
  simpa using Fintype.card_le_of_injective f hf

end

end Prufer

/-! ### Upstream module `ErdosProblems/Erdos745/TreeCounting.lean` -/

/-!
# Labelled-tree counting estimates

The Prüfer injection supplies the sharp lower bound.  A parent-function
encoding supplies an upper bound with a harmless polynomial factor.  These
two bounds suffice for the logarithmic and critical-order conclusions.
-/

noncomputable section

attribute [local instance] Classical.propDecidable

variable {V : Type*}

variable [Fintype V]

/-- The number of labelled trees on `k` vertices, including the empty case. -/
def labelledTreeCount (k : ℕ) : ℕ :=
  Nat.card {G : SimpleGraph (Fin k) // G.IsTree}

theorem labelledTreeCount_lower {k : ℕ} (hk : 2 ≤ k) :
    k ^ (k - 2) ≤ labelledTreeCount k := by
  simpa only [labelledTreeCount, Fintype.card_eq_nat_card] using Prufer.pow_le_card_trees hk

/-- Relabelling preserves the finite set of trees. -/
def treeEquiv {W : Type*} (e : V ≃ W) :
    {G : SimpleGraph V // G.IsTree} ≃ {H : SimpleGraph W // H.IsTree} :=
  e.simpleGraph.subtypeEquiv (fun G ↦ (SimpleGraph.Iso.comap e.symm G).isTree_iff.symm)

theorem card_trees_eq_labelledTreeCount :
    Fintype.card {G : SimpleGraph V // G.IsTree} = labelledTreeCount (Fintype.card V) := by
  rw [Fintype.card_eq_nat_card, labelledTreeCount]
  exact Nat.card_congr (treeEquiv (Fintype.equivFin V))

end

/-! ### Upstream module `ErdosProblems/Erdos745/ComponentLaw.lean` -/

/-!
# Exact probabilities of prescribed components

Every edge incident to a prescribed component is fixed, while edges on its
complement are free.  This file identifies those events with finite Bernoulli
cylinders in the exact random-graph model.
-/

noncomputable section

attribute [local instance] Classical.propDecidable

theorem edge_exists_pair {n : ℕ} (e : Edge n) :
    ∃ u v : Fin n, e.val = s(u, v) := by
  obtain ⟨⟨u, v⟩, h⟩ := Sym2.mk_surjective e.val
  exact ⟨u, v, h.symm⟩

theorem card_edgeCoordinates {n : ℕ} (G : SimpleGraph (Fin n)) :
    (edgeCoordinates G).card = G.edgeSet.ncard := by
  rw [← Erdos746.ncard_edgeSet_graphOfEdges, graphOfEdges_edgeCoordinates]

/-- Extend a graph on a finite vertex set by isolated vertices. -/
def extendGraph {n : ℕ} (S : Finset (Fin n)) (H : SimpleGraph S) : SimpleGraph (Fin n) :=
  H.map (Function.Embedding.subtype (· ∈ S))

theorem extendGraph_adj {n : ℕ} (S : Finset (Fin n)) (H : SimpleGraph S)
    (u v : Fin n) :
    (extendGraph S H).Adj u v ↔ ∃ hu : u ∈ S, ∃ hv : v ∈ S, H.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  rw [extendGraph, SimpleGraph.map_adj]
  constructor
  · rintro ⟨u', v', h, rfl, rfl⟩
    exact ⟨u'.property, v'.property, h⟩
  · rintro ⟨hu, hv, h⟩
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩, h, rfl, rfl⟩

theorem ncard_edgeSet_extendGraph {n : ℕ} (S : Finset (Fin n)) (H : SimpleGraph S) :
    (extendGraph S H).edgeSet.ncard = H.edgeSet.ncard := by
  rw [extendGraph, SimpleGraph.edgeSet_map]
  exact Set.ncard_image_of_injective _ (Function.Embedding.sym2Map _).injective

/-- All possible edges internal to a vertex set. -/
def internalEdges {n : ℕ} (S : Finset (Fin n)) : Finset (Edge n) :=
  edgeCoordinates (extendGraph S ⊤)

theorem mem_internalEdges_pair {n : ℕ} (S : Finset (Fin n)) (e : Edge n)
    {u v : Fin n} (he : e.val = s(u, v)) :
    e ∈ internalEdges S ↔ u ∈ S ∧ v ∈ S := by
  have huv : u ≠ v := by
    have h := e.property
    rw [SimpleGraph.mem_edgeFinset, he, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at h
    exact h
  rw [internalEdges, mem_edgeCoordinates, he, SimpleGraph.mem_edgeSet, extendGraph_adj]
  simp only [SimpleGraph.top_adj, ne_eq, Subtype.mk.injEq, huv, not_false_eq_true,
    exists_prop, and_true]

theorem card_internalEdges {n : ℕ} (S : Finset (Fin n)) :
    (internalEdges S).card = S.card.choose 2 := by
  rw [internalEdges, card_edgeCoordinates, ncard_edgeSet_extendGraph]
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_coe]

/-- All possible edges with at least one endpoint in `S`. -/
def incidentEdges {n : ℕ} (S : Finset (Fin n)) : Finset (Edge n) :=
  Finset.univ \ internalEdges Sᶜ

theorem mem_incidentEdges_pair {n : ℕ} (S : Finset (Fin n)) (e : Edge n)
    {u v : Fin n} (he : e.val = s(u, v)) :
    e ∈ incidentEdges S ↔ u ∈ S ∨ v ∈ S := by
  simp only [incidentEdges, Finset.mem_sdiff, Finset.mem_univ, true_and,
    mem_internalEdges_pair Sᶜ e he, Finset.mem_compl]
  tauto

theorem card_incidentEdges {n : ℕ} (S : Finset (Fin n)) :
    (incidentEdges S).card = n.choose 2 - (n - S.card).choose 2 := by
  rw [incidentEdges, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Erdos746.card_edge, card_internalEdges, Finset.card_compl]
  simp only [Erdos746.edgeCount, Fintype.card_fin]

theorem edgeCoordinates_extend_subset_incident {n : ℕ} (S : Finset (Fin n))
    (H : SimpleGraph S) : edgeCoordinates (extendGraph S H) ⊆ incidentEdges S := by
  intro e he
  obtain ⟨u, v, huv⟩ := edge_exists_pair e
  rw [mem_incidentEdges_pair S e huv]
  rw [mem_edgeCoordinates, huv, SimpleGraph.mem_edgeSet, extendGraph_adj] at he
  exact Or.inl he.choose

/-- Prescribe the graph on `S` and require all its cut edges to be absent. -/
def HasIsolatedInducedGraph {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (H : SimpleGraph S) : Prop :=
  G.induce (S : Set (Fin n)) = H ∧ IsClosedVertexSet G S

theorem hasIsolatedInducedGraph_iff_cylinder {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (H : SimpleGraph S) :
    HasIsolatedInducedGraph G S H ↔
      edgeCoordinates (extendGraph S H) ⊆ edgeCoordinates G ∧
      Disjoint (incidentEdges S \ edgeCoordinates (extendGraph S H)) (edgeCoordinates G) := by
  constructor
  · rintro ⟨hH, hclosed⟩
    constructor
    · intro e he
      obtain ⟨u, v, huv⟩ := edge_exists_pair e
      rw [mem_edgeCoordinates, huv, SimpleGraph.mem_edgeSet, extendGraph_adj] at he
      obtain ⟨hu, hv, hadj⟩ := he
      rw [mem_edgeCoordinates, huv, SimpleGraph.mem_edgeSet]
      have hi : (G.induce (S : Set (Fin n))).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hH ▸ hadj
      exact hi
    · rw [Finset.disjoint_left]
      intro e he hGe
      obtain ⟨hinc, hnot⟩ := Finset.mem_sdiff.mp he
      obtain ⟨u, v, huv⟩ := edge_exists_pair e
      rw [mem_incidentEdges_pair S e huv] at hinc
      rw [mem_edgeCoordinates, huv, SimpleGraph.mem_edgeSet] at hGe
      have hu : u ∈ S := hinc.elim id (fun hv ↦ hclosed v hv u hGe.symm)
      have hv : v ∈ S := hclosed u hu v hGe
      apply hnot
      rw [mem_edgeCoordinates, huv, SimpleGraph.mem_edgeSet, extendGraph_adj]
      refine ⟨hu, hv, ?_⟩
      have hi : (G.induce (S : Set (Fin n))).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hGe
      exact hH ▸ hi
  · rintro ⟨hpres, habsent⟩
    have hadj (u v : Fin n) (huv : u ≠ v) (hinc : u ∈ S ∨ v ∈ S) :
        G.Adj u v ↔ (extendGraph S H).Adj u v := by
      let e : Edge n := ⟨s(u, v), by simpa using huv⟩
      have he : e ∈ incidentEdges S := (mem_incidentEdges_pair S e rfl).mpr hinc
      have hmem : e ∈ edgeCoordinates G ↔ e ∈ edgeCoordinates (extendGraph S H) := by
        constructor
        · intro hG
          by_contra hnot
          exact Finset.disjoint_left.mp habsent (Finset.mem_sdiff.mpr ⟨he, hnot⟩) hG
        · exact fun h ↦ hpres h
      simpa only [mem_edgeCoordinates, e, SimpleGraph.mem_edgeSet] using hmem
    constructor
    · ext u v
      by_cases huv : u.val = v.val
      · have : u = v := Subtype.ext huv
        subst v
        simp
      · change G.Adj u.val v.val ↔ H.Adj u v
        rw [hadj _ _ huv (Or.inl u.property), extendGraph_adj]
        constructor
        · rintro ⟨_, _, h⟩
          exact h
        · exact fun h ↦ ⟨u.property, v.property, h⟩
    · intro u hu v huv
      have he := (hadj u v huv.ne (Or.inl hu)).mp huv
      rw [extendGraph_adj] at he
      exact he.choose_spec.choose

theorem probability_hasIsolatedInducedGraph (lam : ℝ) (n : ℕ)
    (S : Finset (Fin n)) (H : SimpleGraph S) :
    probability lam n (fun G ↦ HasIsolatedInducedGraph G S H) =
      (edgeProbability lam n : ℝ) ^ H.edgeSet.ncard *
        (1 - (edgeProbability lam n : ℝ)) ^
          (n.choose 2 - (n - S.card).choose 2 - H.edgeSet.ncard) := by
  have hP : (fun G ↦ HasIsolatedInducedGraph G S H) =
      (fun G ↦ edgeCoordinates (extendGraph S H) ⊆ edgeCoordinates G ∧
        Disjoint (incidentEdges S \ edgeCoordinates (extendGraph S H)) (edgeCoordinates G)) := by
    funext G
    exact propext (hasIsolatedInducedGraph_iff_cylinder G S H)
  rw [hP, probability_edge_cylinder _ _ _ _ disjoint_sdiff_self_right]
  rw [Finset.card_sdiff_of_subset (edgeCoordinates_extend_subset_incident S H),
    card_edgeCoordinates, ncard_edgeSet_extendGraph, card_incidentEdges]

/-- Every tree shape has the same number of present edges. -/
theorem tree_edge_ncard {V : Type*} [Fintype V] {H : SimpleGraph V} (hH : H.IsTree) :
    H.edgeSet.ncard = Fintype.card V - 1 := by
  have h := hH.card_edgeFinset
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  omega

/-- The common mass of any one tree shape on a prescribed `k`-set. -/
def treeShapeWeight (lam : ℝ) (n k : ℕ) : ℝ :=
  (edgeProbability lam n : ℝ) ^ (k - 1) *
    (1 - (edgeProbability lam n : ℝ)) ^
      (n.choose 2 - (n - k).choose 2 - (k - 1))

theorem probability_hasIsolatedTree (lam : ℝ) (n : ℕ) (S : Finset (Fin n))
    (H : SimpleGraph S) (hH : H.IsTree) :
    probability lam n (fun G ↦ HasIsolatedInducedGraph G S H) =
      treeShapeWeight lam n S.card := by
  rw [probability_hasIsolatedInducedGraph, tree_edge_ncard hH, Fintype.card_coe]
  rfl

theorem probability_isTreeComponentSet_eq_sum (lam : ℝ) (n : ℕ)
    (S : Finset (Fin n)) :
    probability lam n (fun G ↦ IsTreeComponentSet G S) =
      ∑ H ∈ (Finset.univ : Finset (SimpleGraph S)).filter SimpleGraph.IsTree,
        probability lam n (fun G ↦ HasIsolatedInducedGraph G S H) := by
  let T := (Finset.univ : Finset (SimpleGraph S)).filter SimpleGraph.IsTree
  have hsum := probability_sum_fibers lam n T
    (fun G ↦ G.induce (S : Set (Fin n))) (fun G ↦ IsClosedVertexSet G S)
  have hevent : (fun G ↦ IsTreeComponentSet G S) =
      (fun G ↦ G.induce (S : Set (Fin n)) ∈ T ∧ IsClosedVertexSet G S) := by
    funext G
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, isTreeComponentSet_iff]
  rw [hevent]
  exact hsum

theorem sum_treeShapeWeight (lam : ℝ) (n : ℕ) (S : Finset (Fin n)) :
    (∑ _H ∈ (Finset.univ : Finset (SimpleGraph S)).filter SimpleGraph.IsTree,
      treeShapeWeight lam n S.card) =
      (labelledTreeCount S.card : ℝ) * treeShapeWeight lam n S.card := by
  rw [Finset.sum_const, nsmul_eq_mul]
  apply congrArg (fun m : ℕ ↦ (m : ℝ) * treeShapeWeight lam n S.card)
  calc
    _ = Fintype.card {H : SimpleGraph S // H.IsTree} := by
      rw [Fintype.card_subtype]
    _ = labelledTreeCount S.card := by
      have hcard := card_trees_eq_labelledTreeCount (V := S)
      rw [Fintype.card_eq_nat_card, Fintype.card_coe] at hcard
      rw [Fintype.card_eq_nat_card]
      exact hcard

/-- Probability that one prescribed vertex set is a tree component. -/
theorem probability_isTreeComponentSet (lam : ℝ) (n : ℕ) (S : Finset (Fin n)) :
    probability lam n (fun G ↦ IsTreeComponentSet G S) =
      (labelledTreeCount S.card : ℝ) * (edgeProbability lam n : ℝ) ^ (S.card - 1) *
        (1 - (edgeProbability lam n : ℝ)) ^
          (n.choose 2 - (n - S.card).choose 2 - (S.card - 1)) := by
  rw [probability_isTreeComponentSet_eq_sum]
  calc
    _ = ∑ _H ∈ (Finset.univ : Finset (SimpleGraph S)).filter SimpleGraph.IsTree,
        treeShapeWeight lam n S.card := by
      apply Finset.sum_congr rfl
      intro H hH
      exact probability_hasIsolatedTree lam n S H (Finset.mem_filter.mp hH).2
    _ = _ := by rw [sum_treeShapeWeight, treeShapeWeight, mul_assoc]

end

/-! ### Upstream module `ErdosProblems/Erdos746/NeighborhoodCount.lean` -/

/-!
# Fixed-set external-neighbour counting

This file supplies the exact finite counting lemma used in the expansion
union bound.  If `S` and `U` are disjoint vertex sets, then the `|S||U|`
edges between them are all forbidden whenever the external neighbourhood of
`S` is contained in the complement of `U`.  Consequently, in the uniform
`m`-edge model the number of such samples is exactly a binomial coefficient
from the remaining edge set.
-/

namespace Erdos746

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## Generic fixed-layer counting -/

/-! ## The complete cut between two disjoint vertex sets -/

/-- The edge joining an ordered pair from two disjoint vertex sets.  The
disjointness makes the pair non-diagonal, so it is an element of `Edge n`. -/
def edgeBetween {n : ℕ} {S U : Finset (Fin n)} (hSU : Disjoint S U)
    (q : ↑(S ×ˢ U)) : Edge n := by
  have hq := Finset.mem_product.mp q.2
  have hne : q.1.1 ≠ q.1.2 := by
    intro heq
    exact (Finset.disjoint_left.mp hSU hq.1) (heq ▸ hq.2)
  refine ⟨s(q.1.1, q.1.2), ?_⟩
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
    SimpleGraph.top_adj]
  exact hne

theorem edgeBetween_injective {n : ℕ} {S U : Finset (Fin n)}
    (hSU : Disjoint S U) : Function.Injective (edgeBetween hSU) := by
  intro q r hqr
  have hval : s(q.1.1, q.1.2) = s(r.1.1, r.1.2) :=
    congrArg Subtype.val hqr
  rw [Sym2.eq_iff] at hval
  rcases hval with hval | hswap
  · apply Subtype.ext
    exact Prod.ext hval.1 hval.2
  · have hq := Finset.mem_product.mp q.2
    have hr := Finset.mem_product.mp r.2
    exact False.elim ((Finset.disjoint_left.mp hSU hq.1) (hswap.1 ▸ hr.2))

/-- The finite set of all edges between `S` and `U`. -/
def crossingEdges {n : ℕ} (S U : Finset (Fin n)) (hSU : Disjoint S U) :
    Finset (Edge n) :=
  (Finset.univ : Finset ↑(S ×ˢ U)).image (edgeBetween hSU)

/-- A complete cut has the expected product cardinality. -/
@[simp]
theorem card_crossingEdges {n : ℕ} (S U : Finset (Fin n))
    (hSU : Disjoint S U) :
    (crossingEdges S U hSU).card = S.card * U.card := by
  rw [crossingEdges, Finset.card_image_of_injective _
    (edgeBetween_injective hSU), Finset.card_univ, Fintype.card_coe,
    Finset.card_product]

/-- Membership in the cut edge set is exactly representation by a pair with
one endpoint in each side. -/
theorem mem_crossingEdges_iff {n : ℕ} {S U : Finset (Fin n)}
    (hSU : Disjoint S U) (e : Edge n) :
    e ∈ crossingEdges S U hSU ↔
      ∃ a ∈ S, ∃ b ∈ U, (e : Sym2 (Fin n)) = s(a, b) := by
  constructor
  · intro he
    rw [crossingEdges, Finset.mem_image] at he
    obtain ⟨q, -, rfl⟩ := he
    have hq := Finset.mem_product.mp q.2
    exact ⟨q.1.1, hq.1, q.1.2, hq.2, rfl⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    rw [crossingEdges, Finset.mem_image]
    let q : ↑(S ×ˢ U) := ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩⟩
    refine ⟨q, Finset.mem_univ _, ?_⟩
    apply Subtype.ext
    exact hab.symm

/-! ## Union bound for a fixed bad set -/

end

end Erdos746

/-! ### Upstream module `ErdosProblems/Erdos745/ComponentPair.lean` -/

/-!
# The exact two-component correction

For disjoint vertex sets the only coordinates shared by their component
events are the absent edges between them.  The formula is proved without
division and therefore remains valid even at boundary edge probabilities.
-/

noncomputable section

attribute [local instance] Classical.propDecidable

theorem extendEdges_disjoint_incident {n : ℕ} {S U : Finset (Fin n)}
    (hSU : Disjoint S U) (H : SimpleGraph S) :
    Disjoint (edgeCoordinates (extendGraph S H)) (incidentEdges U) := by
  rw [Finset.disjoint_left]
  intro e he hinc
  obtain ⟨u, v, huv⟩ := edge_exists_pair e
  rw [mem_edgeCoordinates, huv, SimpleGraph.mem_edgeSet, extendGraph_adj] at he
  obtain ⟨hu, hv, _⟩ := he
  rw [mem_incidentEdges_pair U e huv] at hinc
  rcases hinc with huU | hvU
  · exact Finset.disjoint_left.mp hSU hu huU
  · exact Finset.disjoint_left.mp hSU hv hvU

theorem incidentEdges_inter {n : ℕ} {S U : Finset (Fin n)} (hSU : Disjoint S U) :
    incidentEdges S ∩ incidentEdges U = Erdos746.crossingEdges S U hSU := by
  ext e
  rw [Finset.mem_inter, Erdos746.mem_crossingEdges_iff]
  constructor
  · rintro ⟨heS, heU⟩
    obtain ⟨u, v, huv⟩ := edge_exists_pair e
    rw [mem_incidentEdges_pair S e huv] at heS
    rw [mem_incidentEdges_pair U e huv] at heU
    rcases heS with huS | hvS <;> rcases heU with huU | hvU
    · exact False.elim (Finset.disjoint_left.mp hSU huS huU)
    · exact ⟨u, huS, v, hvU, huv⟩
    · exact ⟨v, hvS, u, huU, huv.trans (Sym2.eq_swap)⟩
    · exact False.elim (Finset.disjoint_left.mp hSU hvS hvU)
  · rintro ⟨u, hu, v, hv, huv⟩
    rw [mem_incidentEdges_pair S e huv, mem_incidentEdges_pair U e huv]
    exact ⟨Or.inl hu, Or.inr hv⟩

/-- The edges prescribed absent by an isolated induced-graph event. -/
def componentAbsentEdges {n : ℕ} (S : Finset (Fin n)) (H : SimpleGraph S) : Finset (Edge n) :=
  incidentEdges S \ edgeCoordinates (extendGraph S H)

theorem componentAbsentEdges_inter {n : ℕ} {S U : Finset (Fin n)}
    (hSU : Disjoint S U) (H : SimpleGraph S) (J : SimpleGraph U) :
    componentAbsentEdges S H ∩ componentAbsentEdges U J = incidentEdges S ∩ incidentEdges U := by
  ext e
  simp only [componentAbsentEdges, Finset.mem_inter, Finset.mem_sdiff]
  constructor
  · exact fun h ↦ ⟨h.1.1, h.2.1⟩
  · rintro ⟨hS, hU⟩
    exact ⟨⟨hS, fun he ↦ Finset.disjoint_left.mp (extendEdges_disjoint_incident hSU H) he hU⟩,
      ⟨hU, fun he ↦ Finset.disjoint_left.mp (extendEdges_disjoint_incident hSU.symm J) he hS⟩⟩

theorem card_componentAbsentEdges_inter {n : ℕ} {S U : Finset (Fin n)}
    (hSU : Disjoint S U) (H : SimpleGraph S) (J : SimpleGraph U) :
    (componentAbsentEdges S H ∩ componentAbsentEdges U J).card = S.card * U.card := by
  rw [componentAbsentEdges_inter hSU, incidentEdges_inter hSU, Erdos746.card_crossingEdges]

/-- Exact multiplication law for two prescribed disjoint components. -/
theorem probability_hasIsolatedInducedGraph_pair (lam : ℝ) (n : ℕ)
    {S U : Finset (Fin n)} (hSU : Disjoint S U)
    (H : SimpleGraph S) (J : SimpleGraph U) :
    probability lam n (fun G ↦ HasIsolatedInducedGraph G S H ∧ HasIsolatedInducedGraph G U J) *
        (1 - (edgeProbability lam n : ℝ)) ^ (S.card * U.card) =
      probability lam n (fun G ↦ HasIsolatedInducedGraph G S H) *
        probability lam n (fun G ↦ HasIsolatedInducedGraph G U J) := by
  have hS := extendEdges_disjoint_incident hSU H
  have hU := extendEdges_disjoint_incident hSU.symm J
  have hpres := hS.mono_right (edgeCoordinates_extend_subset_incident U J)
  have h := probability_edge_cylinder_pair lam n
    (edgeCoordinates (extendGraph S H)) (componentAbsentEdges S H)
    (edgeCoordinates (extendGraph U J)) (componentAbsentEdges U J)
    hpres disjoint_sdiff_self_right (hS.mono_right Finset.sdiff_subset)
    (hU.mono_right Finset.sdiff_subset) disjoint_sdiff_self_right
  rw [card_componentAbsentEdges_inter hSU H J] at h
  simpa only [componentAbsentEdges, ← hasIsolatedInducedGraph_iff_cylinder] using h

theorem probability_two_treeComponents_eq_sum (lam : ℝ) (n : ℕ)
    (S U : Finset (Fin n)) :
    probability lam n (fun G ↦ IsTreeComponentSet G S ∧ IsTreeComponentSet G U) =
      ∑ H ∈ (Finset.univ : Finset (SimpleGraph S)).filter SimpleGraph.IsTree,
        ∑ J ∈ (Finset.univ : Finset (SimpleGraph U)).filter SimpleGraph.IsTree,
          probability lam n (fun G ↦ HasIsolatedInducedGraph G S H ∧
            HasIsolatedInducedGraph G U J) := by
  let TS := (Finset.univ : Finset (SimpleGraph S)).filter SimpleGraph.IsTree
  let TU := (Finset.univ : Finset (SimpleGraph U)).filter SimpleGraph.IsTree
  let f := fun G : SimpleGraph (Fin n) ↦
    (G.induce (S : Set (Fin n)), G.induce (U : Set (Fin n)))
  let R := fun G : SimpleGraph (Fin n) ↦ IsClosedVertexSet G S ∧ IsClosedVertexSet G U
  have hsum := probability_sum_fibers lam n (TS ×ˢ TU) f R
  have hevent : (fun G ↦ IsTreeComponentSet G S ∧ IsTreeComponentSet G U) =
      (fun G ↦ f G ∈ TS ×ˢ TU ∧ R G) := by
    funext G
    apply propext
    simp only [f, R, TS, TU, Finset.mem_product, Finset.mem_filter,
      Finset.mem_univ, true_and, isTreeComponentSet_iff]
    tauto
  rw [hevent, hsum, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro H _
  apply Finset.sum_congr rfl
  intro J _
  congr 1
  funext G
  apply propext
  simp only [f, R, HasIsolatedInducedGraph, Prod.mk.injEq]
  tauto

/-- Exact correction for two disjoint tree-component events. -/
theorem probability_two_treeComponents_mul (lam : ℝ) (n : ℕ)
    {S U : Finset (Fin n)} (hSU : Disjoint S U) :
    probability lam n (fun G ↦ IsTreeComponentSet G S ∧ IsTreeComponentSet G U) *
        (1 - (edgeProbability lam n : ℝ)) ^ (S.card * U.card) =
      probability lam n (fun G ↦ IsTreeComponentSet G S) *
        probability lam n (fun G ↦ IsTreeComponentSet G U) := by
  rw [probability_two_treeComponents_eq_sum, Finset.sum_mul]
  simp_rw [Finset.sum_mul, probability_hasIsolatedInducedGraph_pair lam n hSU]
  rw [← Finset.sum_mul_sum, ← probability_isTreeComponentSet_eq_sum,
    ← probability_isTreeComponentSet_eq_sum]

theorem probability_two_treeComponents_div (lam : ℝ) (n : ℕ)
    {S U : Finset (Fin n)} (hSU : Disjoint S U)
    (hq : 1 - (edgeProbability lam n : ℝ) ≠ 0) :
    probability lam n (fun G ↦ IsTreeComponentSet G S ∧ IsTreeComponentSet G U) =
      (probability lam n (fun G ↦ IsTreeComponentSet G S) *
        probability lam n (fun G ↦ IsTreeComponentSet G U)) /
          (1 - (edgeProbability lam n : ℝ)) ^ (S.card * U.card) := by
  exact (eq_div_iff (pow_ne_zero _ hq)).mpr (probability_two_treeComponents_mul lam n hSU)

theorem probability_two_treeComponents_eq_zero (lam : ℝ) (n : ℕ)
    {S U : Finset (Fin n)} (hne : S ≠ U) (hSU : ¬Disjoint S U) :
    probability lam n (fun G ↦ IsTreeComponentSet G S ∧ IsTreeComponentSet G U) = 0 := by
  have hevent : (fun G ↦ IsTreeComponentSet G S ∧ IsTreeComponentSet G U) =
      (fun _ ↦ False) := by
    funext G
    apply propext
    constructor
    · rintro ⟨hS, hU⟩
      exact hSU (componentSets_disjoint_of_ne hS.1 hU.1 hne)
    · exact False.elim
  rw [hevent, probability_false]

end

/-! ### Upstream module `ErdosProblems/Erdos745/VertexSetSums.lean` -/

/-! # Finite size-window and disjoint-set sums -/

noncomputable section

attribute [local instance] Classical.propDecidable

/-- All vertex sets whose cardinality belongs to a prescribed finite window. -/
def vertexWindow (n : ℕ) (I : Finset ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.powerset.filter fun S ↦ S.card ∈ I

theorem sum_vertexWindow (n : ℕ) (I : Finset ℕ) (f : Finset (Fin n) → ℝ) :
    ∑ S ∈ vertexWindow n I, f S =
      ∑ k ∈ I, ∑ S ∈ Finset.univ.powersetCard k, f S := by
  simpa only [vertexWindow, Finset.powersetCard_eq_filter] using
    (Finset.sum_fiberwise_eq_sum_filter Finset.univ.powerset I Finset.card f).symm

theorem treeComponentCount_eq_window {n : ℕ} (G : SimpleGraph (Fin n)) (I : Finset ℕ) :
    treeComponentCount G I = ((vertexWindow n I).filter (IsTreeComponentSet G)).card := by
  rw [treeComponentCount_eq_vertexSet_count]
  congr 1
  ext S
  simp only [vertexWindow, Finset.mem_filter]
  tauto

theorem filter_powersetCard_disjoint {n : ℕ} (S : Finset (Fin n)) (l : ℕ) :
    (Finset.univ.powersetCard l).filter (Disjoint S) = Sᶜ.powersetCard l := by
  ext U
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  have hsub : U ⊆ Sᶜ ↔ Disjoint S U := by
    rw [Finset.disjoint_left]
    simp only [Finset.subset_iff, Finset.mem_compl]
    aesop
  rw [hsub, and_comm]

theorem card_powersetCard_disjoint {n : ℕ} (S : Finset (Fin n)) (l : ℕ) :
    ((Finset.univ.powersetCard l).filter (Disjoint S)).card = (n - S.card).choose l := by
  rw [filter_powersetCard_disjoint, Finset.card_powersetCard, Finset.card_compl,
    Fintype.card_fin]

theorem sum_offDiag_eq {α : Type*} [DecidableEq α] (s : Finset α) (f : α × α → ℝ) :
    ∑ x ∈ s.offDiag, f x = ∑ u ∈ s, ∑ v ∈ s, if u ≠ v then f (u, v) else 0 := by
  have heq : s.offDiag = (s ×ˢ s).filter (fun x ↦ x.1 ≠ x.2) := by
    ext x
    simp only [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_product]
    tauto
  rw [heq, Finset.sum_filter, Finset.sum_product]

end

/-! ### Upstream module `ErdosProblems/Erdos745/TreeMoments.lean` -/

/-!
# Exact tree-component moments
-/

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Exact mean number of tree components of a specified order. -/
def treeMean (lam : ℝ) (n k : ℕ) : ℝ :=
  (n.choose k : ℝ) * labelledTreeCount k * (edgeProbability lam n : ℝ) ^ (k - 1) *
    (1 - (edgeProbability lam n : ℝ)) ^ (n.choose 2 - (n - k).choose 2 - (k - 1))

/-- The probability mass of all tree shapes on one prescribed `k`-set. -/
def treeSetMass (lam : ℝ) (n k : ℕ) : ℝ :=
  (labelledTreeCount k : ℝ) * treeShapeWeight lam n k

theorem treeMean_eq_choose_mul (lam : ℝ) (n k : ℕ) :
    treeMean lam n k = (n.choose k : ℝ) * treeSetMass lam n k := by
  unfold treeMean treeSetMass treeShapeWeight
  ring

theorem probability_treeSetMass (lam : ℝ) (n : ℕ) (S : Finset (Fin n)) :
    probability lam n (fun G ↦ IsTreeComponentSet G S) = treeSetMass lam n S.card := by
  rw [probability_isTreeComponentSet, treeSetMass, treeShapeWeight, mul_assoc]

theorem treeSetMass_nonneg (lam : ℝ) (n k : ℕ) : 0 ≤ treeSetMass lam n k := by
  have hp := (edgeProbability lam n).property
  have hq : 0 ≤ 1 - (edgeProbability lam n : ℝ) := sub_nonneg.mpr hp.2
  unfold treeSetMass treeShapeWeight
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg hp.1 _) (pow_nonneg hq _))

theorem expectation_treeComponentCount_singleton (lam : ℝ) (n k : ℕ) :
    expectation lam n (fun G ↦ (treeComponentCount G {k} : ℝ)) = treeMean lam n k := by
  simp_rw [treeComponentCount_singleton_eq]
  rw [expectation_card_filter]
  have hterm (S : Finset (Fin n)) (hS : S ∈ Finset.univ.powersetCard k) :
      probability lam n (fun G ↦ IsTreeComponentSet G S) =
      (labelledTreeCount k : ℝ) * (edgeProbability lam n : ℝ) ^ (k - 1) *
        (1 - (edgeProbability lam n : ℝ)) ^
          (n.choose 2 - (n - k).choose 2 - (k - 1)) := by
    rw [probability_isTreeComponentSet, (Finset.mem_powersetCard.mp hS).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  unfold treeMean
  ring

theorem sum_treeComponentSet_probabilities (lam : ℝ) (n k : ℕ) :
    (∑ S ∈ Finset.univ.powersetCard k,
      probability lam n (fun G ↦ IsTreeComponentSet G S)) = treeMean lam n k := by
  rw [← expectation_treeComponentCount_singleton]
  simp_rw [treeComponentCount_singleton_eq]
  exact (expectation_card_filter lam n (Finset.univ.powersetCard k)
    (fun S G ↦ IsTreeComponentSet G S)).symm

theorem expectation_treeComponentCount (lam : ℝ) (n : ℕ) (I : Finset ℕ) :
    expectation lam n (fun G ↦ (treeComponentCount G I : ℝ)) = ∑ k ∈ I, treeMean lam n k := by
  simp_rw [treeComponentCount_eq_window]
  rw [expectation_card_filter, sum_vertexWindow]
  simp_rw [sum_treeComponentSet_probabilities]

theorem critical_absence_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < 1 - (edgeProbability 1 n : ℝ) := by
  rw [edgeProbability_one, coe_criticalEdgeProbability (by omega)]
  have hnR : (1 : ℝ) < n := by exact_mod_cast hn
  rw [sub_pos, div_lt_one (by positivity)]
  exact hnR

theorem critical_choose_pair_div_le {n k l : ℕ} (hn : 2 ≤ n) (hk : k ≤ n) :
    ((n - k).choose l : ℝ) / (1 - (edgeProbability 1 n : ℝ)) ^ (k * l) ≤ n.choose l := by
  rw [div_le_iff₀ (pow_pos (critical_absence_pos hn) _)]
  rw [edgeProbability_one, coe_criticalEdgeProbability (by omega)]
  exact critical_choose_pair_bound hn hk

theorem sum_distinct_treePairs_eq_disjoint (lam : ℝ) (n : ℕ)
    (S : Finset (Fin n)) (hS : S.Nonempty) (l : ℕ) :
    (∑ U ∈ Finset.univ.powersetCard l, if S ≠ U then
      probability lam n (fun G ↦ IsTreeComponentSet G S ∧ IsTreeComponentSet G U) else 0) =
    ∑ U ∈ (Finset.univ.powersetCard l).filter (Disjoint S),
      probability lam n (fun G ↦ IsTreeComponentSet G S ∧ IsTreeComponentSet G U) := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro U _
  by_cases hSU : Disjoint S U
  · have hne : S ≠ U := by
      intro h
      subst U
      obtain ⟨u, hu⟩ := hS
      exact Finset.disjoint_left.mp hSU hu hu
    rw [if_pos hne, if_pos hSU]
  · by_cases hne : S ≠ U
    · rw [if_pos hne, if_neg hSU, probability_two_treeComponents_eq_zero lam n hne hSU]
    · rw [if_neg hne, if_neg hSU]

/-- At criticality, summing over all possible disjoint partners of a fixed
component cancels the positive dependence of the shared absent cut. -/
theorem critical_treePair_row_le {n : ℕ} (hn : 2 ≤ n)
    (S : Finset (Fin n)) (hS : S.Nonempty) (l : ℕ) :
    (∑ U ∈ Finset.univ.powersetCard l, if S ≠ U then
      probability 1 n (fun G ↦ IsTreeComponentSet G S ∧ IsTreeComponentSet G U) else 0) ≤
      probability 1 n (fun G ↦ IsTreeComponentSet G S) * treeMean 1 n l := by
  rw [sum_distinct_treePairs_eq_disjoint 1 n S hS l]
  let pS := probability 1 n (fun G ↦ IsTreeComponentSet G S)
  let q := 1 - (edgeProbability 1 n : ℝ)
  have hq : 0 < q := critical_absence_pos hn
  have hterm (U : Finset (Fin n))
      (hU : U ∈ (Finset.univ.powersetCard l).filter (Disjoint S)) :
      probability 1 n (fun G ↦ IsTreeComponentSet G S ∧ IsTreeComponentSet G U) =
        pS * treeSetMass 1 n l / q ^ (S.card * l) := by
    obtain ⟨hcard, hSU⟩ := Finset.mem_filter.mp hU
    have hsize := (Finset.mem_powersetCard.mp hcard).2
    rw [probability_two_treeComponents_div 1 n hSU (ne_of_gt hq),
      probability_treeSetMass 1 n U, hsize]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    card_powersetCard_disjoint]
  have hk : S.card ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
  calc
    _ = (((n - S.card).choose l : ℝ) / q ^ (S.card * l)) *
        (pS * treeSetMass 1 n l) := by ring
    _ ≤ (n.choose l : ℝ) * (pS * treeSetMass 1 n l) :=
      mul_le_mul_of_nonneg_right (critical_choose_pair_div_le hn hk)
        (mul_nonneg (probability_nonneg _ _ _) (treeSetMass_nonneg _ _ _))
    _ = _ := by rw [treeMean_eq_choose_mul]; ring

theorem critical_treePair_window_row_le {n : ℕ} (hn : 2 ≤ n)
    (S : Finset (Fin n)) (hS : S.Nonempty) (I : Finset ℕ) :
    (∑ U ∈ vertexWindow n I, if S ≠ U then
      probability 1 n (fun G ↦ IsTreeComponentSet G S ∧ IsTreeComponentSet G U) else 0) ≤
      probability 1 n (fun G ↦ IsTreeComponentSet G S) * ∑ l ∈ I, treeMean 1 n l := by
  rw [sum_vertexWindow, Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ ↦ critical_treePair_row_le hn S hS l

/-- Finite-window critical factorial moment bound, with no asymptotic premise. -/
theorem critical_treeCount_factorial_le {n : ℕ} (hn : 2 ≤ n)
    (I : Finset ℕ) (hI : ∀ k ∈ I, 0 < k) :
    expectation 1 n (fun G ↦ (treeComponentCount G I : ℝ) *
      ((treeComponentCount G I : ℝ) - 1)) ≤ (∑ k ∈ I, treeMean 1 n k) ^ 2 := by
  simp_rw [treeComponentCount_eq_window]
  rw [expectation_card_filter_factorial, sum_offDiag_eq]
  calc
    _ ≤ ∑ S ∈ vertexWindow n I,
        probability 1 n (fun G ↦ IsTreeComponentSet G S) * ∑ k ∈ I, treeMean 1 n k := by
      apply Finset.sum_le_sum
      intro S hS
      have hpos : 0 < S.card := hI _ (Finset.mem_filter.mp hS).2
      exact critical_treePair_window_row_le hn S (Finset.card_pos.mp hpos) I
    _ = (∑ S ∈ vertexWindow n I, probability 1 n (fun G ↦ IsTreeComponentSet G S)) *
        (∑ k ∈ I, treeMean 1 n k) := (Finset.sum_mul ..).symm
    _ = _ := by
      rw [sum_vertexWindow]
      simp_rw [sum_treeComponentSet_probabilities]
      ring

/-- A finite critical graph has two window-sized tree components except with
the explicit second-moment error. -/
theorem critical_treeCount_lt_two_le {n : ℕ} (hn : 2 ≤ n)
    (I : Finset ℕ) (hI : ∀ k ∈ I, 0 < k) (hm : 1 < ∑ k ∈ I, treeMean 1 n k) :
    probability 1 n (fun G ↦ treeComponentCount G I < 2) ≤
      (∑ k ∈ I, treeMean 1 n k) / ((∑ k ∈ I, treeMean 1 n k) - 1) ^ 2 := by
  have hm' : 1 < expectation 1 n (fun G ↦ (treeComponentCount G I : ℝ)) := by
    rw [expectation_treeComponentCount]
    exact hm
  have hf : expectation 1 n (fun G ↦ (treeComponentCount G I : ℝ) *
      ((treeComponentCount G I : ℝ) - 1)) ≤
      expectation 1 n (fun G ↦ (treeComponentCount G I : ℝ)) ^ 2 := by
    rw [expectation_treeComponentCount]
    exact critical_treeCount_factorial_le hn I hI
  simpa only [expectation_treeComponentCount] using
    probability_count_lt_two_le (fun G ↦ treeComponentCount G I) hm' hf

theorem critical_secondLargest_lt_le {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    (I : Finset ℕ) (hI : ∀ j ∈ I, k ≤ j) (hm : 1 < ∑ j ∈ I, treeMean 1 n j) :
    probability 1 n (fun G ↦ secondLargestComponentOrder G < k) ≤
      (∑ j ∈ I, treeMean 1 n j) / ((∑ j ∈ I, treeMean 1 n j) - 1) ^ 2 := by
  calc
    _ ≤ probability 1 n (fun G ↦ treeComponentCount G I < 2) := by
      apply probability_mono
      intro G hG
      by_contra h
      have hlarge := le_secondLargestComponentOrder_of_two_trees G I hk hI (by omega)
      omega
    _ ≤ _ := critical_treeCount_lt_two_le hn I (fun j hj ↦ hk.trans_le (hI j hj)) hm

theorem second_moment_ratio_le {m : ℝ} (hm : 2 ≤ m) : m / (m - 1) ^ 2 ≤ 4 / m := by
  have hm0 : 0 < m := by linarith
  have hm1 : 0 < m - 1 := by linarith
  rw [div_le_div_iff₀ (sq_pos_of_pos hm1) hm0]
  nlinarith [sq_nonneg (m - 2)]

/-- Explicit lower probability bound for the second-largest critical component. -/
theorem critical_secondLargest_ge_probability {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    (I : Finset ℕ) (hI : ∀ j ∈ I, k ≤ j) (hm : 2 ≤ ∑ j ∈ I, treeMean 1 n j) :
    1 - 4 / (∑ j ∈ I, treeMean 1 n j) ≤
      probability 1 n (fun G ↦ k ≤ secondLargestComponentOrder G) := by
  have hfail := (critical_secondLargest_lt_le hn hk I hI (by linarith)).trans
    (second_moment_ratio_le hm)
  have hnot := probability_not 1 n (fun G ↦ k ≤ secondLargestComponentOrder G)
  simp only [not_le] at hnot
  rw [hnot] at hfail
  linarith

end

/-! ### Upstream module `ErdosProblems/Erdos745/MeanBounds.lean` -/

/-!
# Explicit estimates for critical tree-component means

Only coarse constants are needed.  The quadratic logarithm error and an upper
Stirling bound retain the square-root factor required at the critical scale.
-/

theorem log_one_sub_lower {x : ℝ} (hx : 0 ≤ x) (hxhalf : x ≤ 1 / 2) :
    -x - 2 * x ^ 2 ≤ Real.log (1 - x) := by
  have hxlt : |x| < 1 := by rw [abs_of_nonneg hx]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hxlt 1
  norm_num only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_one, div_one,
    abs_of_nonneg hx] at h
  have hden : 0 < 1 - x := by linarith
  have hfrac : x ^ 2 / (1 - x) ≤ 2 * x ^ 2 := by
    rw [div_le_iff₀ hden]
    have hmul := mul_le_mul_of_nonneg_left hxhalf (sq_nonneg x)
    nlinarith
  have hlow := (abs_le.mp (h.trans hfrac)).1
  linarith

theorem exp_neg_quadratic_le_one_sub {x : ℝ} (hx : 0 ≤ x) (hxhalf : x ≤ 1 / 2) :
    Real.exp (-x - 2 * x ^ 2) ≤ 1 - x := by
  calc
    _ ≤ Real.exp (Real.log (1 - x)) := Real.exp_le_exp.mpr (log_one_sub_lower hx hxhalf)
    _ = _ := Real.exp_log (by linarith)

/-- Upper Stirling bound with a fixed explicit constant. -/
theorem factorial_le_exp_sqrt {k : ℕ} (hk : 0 < k) :
    (k.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k := by
  have hseq : Stirling.stirlingSeq k ≤ Real.exp 1 / Real.sqrt 2 := by
    have h := Stirling.stirlingSeq'_antitone (Nat.zero_le (k - 1))
    simpa only [Function.comp_apply, Nat.succ_eq_add_one, Nat.zero_add,
      Nat.sub_add_cancel hk, Stirling.stirlingSeq_one] using h
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Stirling.stirlingSeq, div_le_iff₀ (by positivity)] at hseq
  calc
    _ ≤ (Real.exp 1 / Real.sqrt 2) *
        (Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k) := hseq
    _ = _ := by
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
      field_simp

theorem sum_range_cast_eq (k : ℕ) :
    (∑ i ∈ Finset.range k, (i : ℝ)) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_range_cast_sq_le (k : ℕ) :
    (∑ i ∈ Finset.range k, (i : ℝ) ^ 2) ≤ (k : ℝ) ^ 3 := by
  calc
    _ ≤ ∑ _i ∈ Finset.range k, (k : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      apply pow_le_pow_left₀ (Nat.cast_nonneg i)
      exact_mod_cast (Finset.mem_range.mp hi).le
    _ = _ := by simp; ring

/-- The product left after extracting `n^k` from the falling factorial. -/
noncomputable def fallingProduct (n k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, (1 - (i : ℝ) / n)

theorem fallingProduct_lower {n k : ℕ} (hn : 0 < n) (hk : 2 * k ≤ n) :
    Real.exp (-(k : ℝ) * ((k : ℝ) - 1) / (2 * n) - 2 * (k : ℝ) ^ 3 / (n : ℝ) ^ 2) ≤
      fallingProduct n k := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hcoord (i : ℕ) (hi : i ∈ Finset.range k) : (i : ℝ) / n ≤ 1 / 2 := by
    rw [div_le_iff₀ hnR]
    have hik : (i : ℝ) ≤ k := by exact_mod_cast (Finset.mem_range.mp hi).le
    have hkn : (2 : ℝ) * k ≤ n := by exact_mod_cast hk
    linarith
  have hsum : -(k : ℝ) * ((k : ℝ) - 1) / (2 * n) -
      2 * (k : ℝ) ^ 3 / (n : ℝ) ^ 2 ≤
      ∑ i ∈ Finset.range k, (-(i : ℝ) / n - 2 * ((i : ℝ) / n) ^ 2) := by
    have heq : (∑ i ∈ Finset.range k, (-(i : ℝ) / n - 2 * ((i : ℝ) / n) ^ 2)) =
        -(∑ i ∈ Finset.range k, (i : ℝ)) / n -
          2 * (∑ i ∈ Finset.range k, (i : ℝ) ^ 2) / (n : ℝ) ^ 2 := by
      simp only [Finset.sum_sub_distrib, neg_div, Finset.sum_neg_distrib,
        div_pow, ← Finset.mul_sum, ← Finset.sum_div]
      ring
    rw [heq, sum_range_cast_eq, neg_div, div_div]
    have hdiv := div_le_div_of_nonneg_right (sum_range_cast_sq_le k) (sq_nonneg (n : ℝ))
    linear_combination 2 * hdiv
  calc
    _ ≤ Real.exp (∑ i ∈ Finset.range k, (-(i : ℝ) / n - 2 * ((i : ℝ) / n) ^ 2)) :=
      Real.exp_le_exp.mpr hsum
    _ = ∏ i ∈ Finset.range k, Real.exp (-(i : ℝ) / n - 2 * ((i : ℝ) / n) ^ 2) :=
      Real.exp_sum _ _
    _ ≤ fallingProduct n k := by
      apply Finset.prod_le_prod
      · intro i _
        exact (Real.exp_pos _).le
      · intro i hi
        simpa only [neg_div] using
          exp_neg_quadratic_le_one_sub (div_nonneg (Nat.cast_nonneg i) hnR.le) (hcoord i hi)

theorem descFactorial_eq_fallingProduct {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    (n.descFactorial k : ℝ) = (n : ℝ) ^ k * fallingProduct n k := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  calc
    _ = ∏ i ∈ Finset.range k, (n : ℝ) * (1 - (i : ℝ) / n) := by
      apply Finset.prod_congr rfl
      intro i hi
      have hin : i ≤ n := (Finset.mem_range.mp hi).le.trans hk
      rw [Nat.cast_sub hin]
      field_simp
    _ = _ := by rw [Finset.prod_mul_distrib]; simp only [Finset.prod_const,
        Finset.card_range, fallingProduct]

theorem choose_eq_fallingProduct {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    (n.choose k : ℝ) = (n : ℝ) ^ k * fallingProduct n k / k.factorial := by
  apply (eq_div_iff (by positivity : (k.factorial : ℝ) ≠ 0)).mpr
  rw [← descFactorial_eq_fallingProduct hn hk, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, mul_comm]

theorem choose_two_difference {n k : ℕ} (hk : k ≤ n) :
    n.choose 2 - (n - k).choose 2 = k * (n - k) + k.choose 2 := by
  have hsum : n.choose 2 = (n - k).choose 2 + k * (n - k) + k.choose 2 := by
    have hr : (n.choose 2 : ℝ) = ((n - k).choose 2 : ℝ) +
        (k : ℝ) * (n - k : ℕ) + (k.choose 2 : ℝ) := by
      rw [Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_sub hk]
      ring
    exact_mod_cast hr
  omega

theorem tree_absent_count_cast {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    ((n.choose 2 - (n - k).choose 2 - (k - 1) : ℕ) : ℝ) =
      (k : ℝ) * n - (k : ℝ) * ((k : ℝ) + 3) / 2 + 1 := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hsmall : k - 1 ≤ k.choose 2 := by
    have hr : ((k - 1 : ℕ) : ℝ) ≤ (k.choose 2 : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_choose_two]
      nlinarith
    exact_mod_cast hr
  rw [choose_two_difference hkn, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul,
    Nat.cast_sub hkn, Nat.cast_choose_two, Nat.cast_sub (by omega), Nat.cast_one]
  ring

theorem tree_absent_count_le_mul {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    ((n.choose 2 - (n - k).choose 2 - (k - 1) : ℕ) : ℝ) ≤ (k : ℝ) * n := by
  rw [tree_absent_count_cast hk hkn]
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

theorem critical_absence_power_lower {n : ℕ} (hn : 2 ≤ n) (b : ℕ) :
    Real.exp (-(b : ℝ) / n - 2 * (b : ℝ) / (n : ℝ) ^ 2) ≤ (1 - 1 / (n : ℝ)) ^ b := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hhalf : (1 : ℝ) / n ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)]
    linarith
  have h := pow_le_pow_left₀ (Real.exp_pos _).le
    (exp_neg_quadratic_le_one_sub (by positivity : (0 : ℝ) ≤ 1 / n) hhalf) b
  rw [← Real.exp_nat_mul] at h
  convert h using 1
  · congr 1
  · ring_nf

theorem critical_product_lower {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (hkn : 2 * k ≤ n) :
    Real.exp (-(k : ℝ) - 2 * (k : ℝ) / n - 2 * (k : ℝ) ^ 3 / (n : ℝ) ^ 2) ≤
      fallingProduct n k * (1 - 1 / (n : ℝ)) ^
        (n.choose 2 - (n - k).choose 2 - (k - 1)) := by
  let b := n.choose 2 - (n - k).choose 2 - (k - 1)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkn' : k ≤ n := by omega
  have hb : (b : ℝ) ≤ (k : ℝ) * n := tree_absent_count_le_mul hk hkn'
  have hbdiv : (b : ℝ) / (n : ℝ) ^ 2 ≤ (k : ℝ) / n := by
    calc
      _ ≤ ((k : ℝ) * n) / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right hb (sq_nonneg _)
      _ = _ := by field_simp
  have hpositive : 0 ≤ (2 * (k : ℝ) - 1) / n := div_nonneg (by linarith) hnR.le
  have hexp : -(k : ℝ) - 2 * (k : ℝ) / n - 2 * (k : ℝ) ^ 3 / (n : ℝ) ^ 2 ≤
      (-(k : ℝ) * ((k : ℝ) - 1) / (2 * n) - 2 * (k : ℝ) ^ 3 / (n : ℝ) ^ 2) +
        (-(b : ℝ) / n - 2 * (b : ℝ) / (n : ℝ) ^ 2) := by
    have heq : (-(k : ℝ) * ((k : ℝ) - 1) / (2 * n) - 2 * (k : ℝ) ^ 3 / (n : ℝ) ^ 2) +
        (-(b : ℝ) / n - 2 * (b : ℝ) / (n : ℝ) ^ 2) =
        -(k : ℝ) + (2 * (k : ℝ) - 1) / n - 2 * (k : ℝ) ^ 3 / (n : ℝ) ^ 2 -
          2 * (b : ℝ) / (n : ℝ) ^ 2 := by
      have hbcast : (b : ℝ) = (k : ℝ) * n - (k : ℝ) * ((k : ℝ) + 3) / 2 + 1 :=
        tree_absent_count_cast hk hkn'
      rw [hbcast]
      field_simp
      ring
    rw [heq]
    linear_combination 2 * hbdiv + hpositive
  have hfall := fallingProduct_lower (by omega : 0 < n) hkn
  calc
    _ ≤ Real.exp ((-(k : ℝ) * ((k : ℝ) - 1) / (2 * n) -
        2 * (k : ℝ) ^ 3 / (n : ℝ) ^ 2) + (-(b : ℝ) / n - 2 * (b : ℝ) / (n : ℝ) ^ 2)) :=
      Real.exp_le_exp.mpr hexp
    _ ≤ _ := by
      rw [Real.exp_add]
      exact mul_le_mul hfall (critical_absence_power_lower hn b)
        (Real.exp_pos _).le ((Real.exp_pos _).le.trans hfall)

theorem critical_treeMean_eq_product {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hkn : k ≤ n) :
    treeMean 1 n k = (n : ℝ) * labelledTreeCount k / k.factorial *
      (fallingProduct n k * (1 - 1 / (n : ℝ)) ^
        (n.choose 2 - (n - k).choose 2 - (k - 1))) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hpow : (n : ℝ) ^ k * (1 / (n : ℝ)) ^ (k - 1) = n := by
    conv_lhs => arg 1; rw [← Nat.sub_add_cancel hk, pow_succ]
    rw [one_div_pow]
    field_simp
  rw [treeMean, edgeProbability_one, coe_criticalEdgeProbability (by omega),
    choose_eq_fallingProduct hn hkn]
  calc
    _ = ((n : ℝ) ^ k * (1 / (n : ℝ)) ^ (k - 1)) * labelledTreeCount k / k.factorial *
        (fallingProduct n k * (1 - 1 / (n : ℝ)) ^
          (n.choose 2 - (n - k).choose 2 - (k - 1))) := by ring
    _ = _ := by rw [hpow]

theorem critical_prefactor_identity {k : ℕ} (hk : 2 ≤ k) (n d : ℝ) :
    (n * (k : ℝ) ^ (k - 2) /
      (Real.exp 1 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k)) * Real.exp (-(k : ℝ) - d) =
      n / (Real.exp 1 * (k : ℝ) ^ 2 * Real.sqrt k) * Real.exp (-d) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hsqrt : Real.sqrt (k : ℝ) ≠ 0 := by positivity
  have hexp : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
    simpa only [mul_one] using Real.exp_nat_mul 1 k
  have hpow : (k : ℝ) ^ k = (k : ℝ) ^ (k - 2) * (k : ℝ) ^ 2 := by
    calc
      _ = (k : ℝ) ^ (k - 2 + 2) := by rw [Nat.sub_add_cancel hk]
      _ = _ := pow_add _ _ _
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, hexp, div_pow, hpow]
  field_simp

/-- Explicit critical tree mean lower bound before choosing a scaling window. -/
theorem critical_treeMean_lower {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (hkn : 2 * k ≤ n) :
    (n : ℝ) / (Real.exp 1 * (k : ℝ) ^ 2 * Real.sqrt k) *
        Real.exp (-2 * (k : ℝ) / n - 2 * (k : ℝ) ^ 3 / (n : ℝ) ^ 2) ≤ treeMean 1 n k := by
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hcount : (k : ℝ) ^ (k - 2) ≤ labelledTreeCount k := by
    exact_mod_cast labelledTreeCount_lower hk
  let d := 2 * (k : ℝ) / n + 2 * (k : ℝ) ^ 3 / (n : ℝ) ^ 2
  have hprod := critical_product_lower hn hk hkn
  calc
    _ = (n : ℝ) / (Real.exp 1 * (k : ℝ) ^ 2 * Real.sqrt k) * Real.exp (-d) := by
      congr 2
      ring
    _ = ((n : ℝ) * (k : ℝ) ^ (k - 2) /
        (Real.exp 1 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k)) *
          Real.exp (-(k : ℝ) - d) := (critical_prefactor_identity hk n d).symm
    _ ≤ ((n : ℝ) * (k : ℝ) ^ (k - 2) / k.factorial) * Real.exp (-(k : ℝ) - d) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (factorial_le_exp_sqrt (by omega))) (Real.exp_pos _).le
    _ ≤ ((n : ℝ) * labelledTreeCount k / k.factorial) * Real.exp (-(k : ℝ) - d) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcount hnR) (by positivity))
        (Real.exp_pos _).le
    _ ≤ ((n : ℝ) * labelledTreeCount k / k.factorial) *
        (fallingProduct n k * (1 - 1 / (n : ℝ)) ^
          (n.choose 2 - (n - k).choose 2 - (k - 1))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have he : -(k : ℝ) - d =
          -(k : ℝ) - 2 * (k : ℝ) / n - 2 * (k : ℝ) ^ 3 / (n : ℝ) ^ 2 := by
        dsimp [d]
        ring
      rw [he]
      exact hprod
    _ = _ := (critical_treeMean_eq_product (by omega) (by omega) (by omega)).symm

theorem critical_treeMean_lower_constant {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hkn : 2 * k ≤ n) (hscale : (k : ℝ) ^ 3 ≤ 8 * (n : ℝ) ^ 2) :
    Real.exp (-19) * (n : ℝ) / ((k : ℝ) ^ 2 * Real.sqrt k) ≤ treeMean 1 n k := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hdiv : (k : ℝ) / n ≤ 1 := by
    rw [div_le_one hnR]
    exact_mod_cast (show k ≤ n by omega)
  have hdiv3 : (k : ℝ) ^ 3 / (n : ℝ) ^ 2 ≤ 8 :=
    (div_le_iff₀ (sq_pos_of_pos hnR)).mpr hscale
  calc
    _ = (n : ℝ) / (Real.exp 1 * (k : ℝ) ^ 2 * Real.sqrt k) * Real.exp (-18) := by
      have h : Real.exp (-19) = Real.exp (-18) / Real.exp 1 := by
        rw [← Real.exp_sub]
        norm_num
      rw [h]
      ring
    _ ≤ (n : ℝ) / (Real.exp 1 * (k : ℝ) ^ 2 * Real.sqrt k) *
        Real.exp (-2 * (k : ℝ) / n - 2 * (k : ℝ) ^ 3 / (n : ℝ) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      linear_combination 2 * hdiv + 2 * hdiv3
    _ ≤ _ := critical_treeMean_lower hn hk hkn

/-! ### Upstream module `ErdosProblems/Erdos745/CriticalLower.lean` -/

section
/-! # Critical lower tightness from tree-component windows -/

open _root_.Filter
theorem criticalScale_nonneg (n : ℕ) : 0 ≤ criticalScale n := by
  unfold criticalScale
  positivity

theorem criticalScale_cube (n : ℕ) : criticalScale n ^ 3 = (n : ℝ) ^ 2 := by
  rw [criticalScale, ← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  norm_num

theorem criticalScale_tendsto : Tendsto criticalScale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
    tendsto_natCast_atTop_atTop

theorem four_mul_criticalScale_le {n : ℕ} (hn : 64 ≤ n) :
    4 * criticalScale n ≤ n := by
  apply (pow_le_pow_iff_left₀ (mul_nonneg (by norm_num) (criticalScale_nonneg n))
    (Nat.cast_nonneg n) (by decide : (3 : ℕ) ≠ 0)).mp
  rw [mul_pow, criticalScale_cube]
  have hnR : (64 : ℝ) ≤ n := by exact_mod_cast hn
  norm_num only [show (4 : ℝ) ^ 3 = 64 by norm_num]
  calc
    64 * (n : ℝ) ^ 2 ≤ (n : ℝ) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hnR (sq_nonneg _)
    _ = _ := by ring

theorem critical_window_mean_bound {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hmn : 4 * m ≤ n) (hscale : (2 * (m : ℝ)) ^ 3 ≤ 8 * (n : ℝ) ^ 2) :
    Real.exp (-19) * (n : ℝ) / (4 * Real.sqrt 2 * (m : ℝ) * Real.sqrt m) ≤
      ∑ k ∈ Finset.Icc m (2 * m), treeMean 1 n k := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hsqrt : Real.sqrt (m : ℝ) ≠ 0 := by positivity
  let a := Real.exp (-19) * (n : ℝ) /
    ((2 * (m : ℝ)) ^ 2 * Real.sqrt (2 * (m : ℝ)))
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hterm (k : ℕ) (hk : k ∈ Finset.Icc m (2 * m)) : a ≤ treeMean 1 n k := by
    obtain ⟨hkm, hk2m⟩ := Finset.mem_Icc.mp hk
    have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hk2mR : (k : ℝ) ≤ 2 * m := by exact_mod_cast hk2m
    have hden : (k : ℝ) ^ 2 * Real.sqrt k ≤
        (2 * (m : ℝ)) ^ 2 * Real.sqrt (2 * (m : ℝ)) := by
      exact mul_le_mul (pow_le_pow_left₀ hkR.le hk2mR 2) (Real.sqrt_le_sqrt hk2mR)
        (Real.sqrt_nonneg _) (sq_nonneg _)
    calc
      a ≤ Real.exp (-19) * (n : ℝ) / ((k : ℝ) ^ 2 * Real.sqrt k) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ ≤ treeMean 1 n k := critical_treeMean_lower_constant hn (by omega) (by omega)
        ((pow_le_pow_left₀ hkR.le hk2mR 3).trans hscale)
  have hcard : (Finset.Icc m (2 * m)).card = m + 1 := by
    rw [Nat.card_Icc]
    omega
  calc
    _ = (m : ℝ) * a := by
      dsimp [a]
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp
      ring
    _ ≤ ((m + 1 : ℕ) : ℝ) * a := mul_le_mul_of_nonneg_right (by norm_cast; omega) ha
    _ = ∑ _k ∈ Finset.Icc m (2 * m), a := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
    _ ≤ _ := Finset.sum_le_sum hterm

theorem scaled_root_cube_bound {n m : ℕ} {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hm : (m : ℝ) ≤ c * criticalScale n) :
    (m : ℝ) * Real.sqrt m ≤ c * n := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hc3 : c ^ 3 ≤ c ^ 2 := by nlinarith [sq_nonneg c]
  have hcube : (m : ℝ) ^ 3 ≤ c ^ 2 * (n : ℝ) ^ 2 := by
    calc
      _ ≤ (c * criticalScale n) ^ 3 := pow_le_pow_left₀ hm0 hm 3
      _ = c ^ 3 * (n : ℝ) ^ 2 := by rw [mul_pow, criticalScale_cube]
      _ ≤ _ := mul_le_mul_of_nonneg_right hc3 (sq_nonneg _)
  apply (pow_le_pow_iff_left₀ (by positivity : 0 ≤ (m : ℝ) * Real.sqrt m)
    (by positivity : 0 ≤ c * (n : ℝ)) (by decide : (2 : ℕ) ≠ 0)).mp
  rw [mul_pow, Real.sq_sqrt hm0, mul_pow]
  nlinarith only [hcube]

theorem critical_window_mean_scaled {n m : ℕ} {c : ℝ} (hn : 64 ≤ n) (hm : 2 ≤ m)
    (hc : 0 < c) (hc1 : c ≤ 1) (hmc : (m : ℝ) ≤ c * criticalScale n) :
    Real.exp (-19) / (4 * Real.sqrt 2 * c) ≤
      ∑ k ∈ Finset.Icc m (2 * m), treeMean 1 n k := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hmScale : (m : ℝ) ≤ criticalScale n := hmc.trans
    ((mul_le_mul_of_nonneg_right hc1 (criticalScale_nonneg n)).trans_eq (one_mul _))
  have hmn : 4 * m ≤ n := by
    have h := (mul_le_mul_of_nonneg_left hmScale (by norm_num : (0 : ℝ) ≤ 4)).trans
      (four_mul_criticalScale_le hn)
    exact_mod_cast h
  have hscale : (2 * (m : ℝ)) ^ 3 ≤ 8 * (n : ℝ) ^ 2 := by
    calc
      _ ≤ (2 * criticalScale n) ^ 3 := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hmScale (by norm_num)) 3
      _ = _ := by rw [mul_pow, criticalScale_cube]; norm_num
  have hroot := scaled_root_cube_bound hc hc1 hmc
  calc
    _ = Real.exp (-19) * (n : ℝ) / (4 * Real.sqrt 2 * (c * n)) := by
      field_simp
    _ ≤ Real.exp (-19) * (n : ℝ) / (4 * Real.sqrt 2 * ((m : ℝ) * Real.sqrt m)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hroot (by positivity))
    _ ≤ _ := by
      rw [← mul_assoc]
      exact critical_window_mean_bound (by omega) hm hmn hscale

/-- The second-largest critical component is bounded away from zero on the
`n^(2/3)` scale, with the full epsilon-dependent probability quantifiers. -/
theorem critical_lower_tightness : CriticalLowerTightness := by
  intro ε hε
  let g : ℝ := Real.exp (-19) / (4 * Real.sqrt 2)
  have hg : 0 < g := by dsimp [g]; positivity
  let c : ℝ := min 1 (min (g / 4) (ε * g / 8))
  have hc : 0 < c := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcg : c ≤ g / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hcε : c ≤ ε * g / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hmean4 : 4 ≤ g / c := by
    rw [le_div_iff₀ hc]
    linarith
  have herror : 4 * c / g ≤ ε := by
    rw [div_le_iff₀ hg]
    nlinarith
  refine ⟨c / 2, by positivity, ?_⟩
  have ht : Tendsto (fun n ↦ c * criticalScale n) atTop atTop :=
    Tendsto.const_mul_atTop hc criticalScale_tendsto
  filter_upwards [eventually_ge_atTop (64 : ℕ), ht.eventually (eventually_ge_atTop (2 : ℝ))]
    with n hn hcn
  let m := ⌊c * criticalScale n⌋₊
  have hnonneg : 0 ≤ c * criticalScale n := mul_nonneg hc.le (criticalScale_nonneg n)
  have hm : 2 ≤ m := (Nat.le_floor_iff hnonneg).mpr hcn
  have hmc : (m : ℝ) ≤ c * criticalScale n := Nat.floor_le hnonneg
  have hmlower : c / 2 * criticalScale n ≤ (m : ℝ) := by
    have h := Nat.lt_floor_add_one (c * criticalScale n)
    change c * criticalScale n < (m : ℝ) + 1 at h
    nlinarith
  have hwindow : g / c ≤ ∑ k ∈ Finset.Icc m (2 * m), treeMean 1 n k := by
    simpa only [g, div_div] using critical_window_mean_scaled hn hm hc hc1 hmc
  have hw2 : 2 ≤ ∑ k ∈ Finset.Icc m (2 * m), treeMean 1 n k :=
    (by norm_num : (2 : ℝ) ≤ 4).trans (hmean4.trans hwindow)
  have hfail : 4 / (∑ k ∈ Finset.Icc m (2 * m), treeMean 1 n k) ≤ ε := by
    calc
      _ ≤ 4 / (g / c) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hwindow
      _ = 4 * c / g := by field_simp
      _ ≤ _ := herror
  have hprob := critical_secondLargest_ge_probability (by omega : 2 ≤ n) (by omega : 0 < m)
    (Finset.Icc m (2 * m)) (fun k hk ↦ (Finset.mem_Icc.mp hk).1) hw2
  have hmono : probability 1 n (fun G ↦ m ≤ secondLargestComponentOrder G) ≤
      criticalProbability n (fun G ↦ c / 2 * criticalScale n ≤ secondOrder n G) := by
    rw [← probability_one]
    apply probability_mono
    intro G hG
    have hGR : (m : ℝ) ≤ secondOrder n G := by
      unfold secondOrder
      exact_mod_cast hG
    exact hmlower.trans hGR
  exact (show 1 - ε ≤ 1 - 4 / (∑ k ∈ Finset.Icc m (2 * m), treeMean 1 n k) by linarith).trans
    (hprob.trans hmono)

end

/-! ### Upstream module `ErdosProblems/Erdos745/EdgeIndependence.lean` -/

/-!
# Independence of disjoint edge-coordinate blocks

This extends the cylinder formulas to arbitrary events using only a specified
set of coordinates. It will isolate a first path edge from its continuation.
-/

noncomputable section

attribute [local instance] Classical.propDecidable

theorem eventMass_disjoint_blocks {α : Type*} [Fintype α] [DecidableEq α]
    (p : ℝ) (S T : Finset α) (hST : Disjoint S T) (P Q : Finset α → Prop)
    (hP : ∀ A, P A ↔ P (A ∩ S)) (hQ : ∀ A, Q A ↔ Q (A ∩ T)) :
    Erdos746.BernoulliFinset.eventMass Finset.univ p (fun A ↦ P A ∧ Q A) =
      Erdos746.BernoulliFinset.eventMass Finset.univ p P *
        Erdos746.BernoulliFinset.eventMass Finset.univ p Q := by
  open Erdos746.BernoulliFinset in
  have h := eventMass_restrict (Finset.subset_univ (S ∪ T)) p
    (fun A ↦ P (A ∩ S) ∧ Q (A ∩ T))
  have hS (A : Finset α) : (A ∩ (S ∪ T)) ∩ S = A ∩ S := by
    rw [Finset.inter_assoc, Finset.inter_eq_right.mpr Finset.subset_union_left]
  have hT (A : Finset α) : (A ∩ (S ∪ T)) ∩ T = A ∩ T := by
    rw [Finset.inter_assoc, Finset.inter_eq_right.mpr Finset.subset_union_right]
  simp only [hS, hT] at h
  rw [Erdos746.BernoulliFinset.eventMass_inter_factor hST p P Q] at h
  rw [← Erdos746.BernoulliFinset.eventMass_restrict (Finset.subset_univ S) p P,
    ← Erdos746.BernoulliFinset.eventMass_restrict (Finset.subset_univ T) p Q] at h
  simpa only [← hP, ← hQ] using h

/-- The event is determined by its indicated finite edge block. -/
def EdgeLocal {n : ℕ} (S : Finset (Edge n)) (P : SimpleGraph (Fin n) → Prop) : Prop :=
  ∀ A, P (Erdos746.graphOfEdges A) ↔ P (Erdos746.graphOfEdges (A ∩ S))

theorem probability_disjoint_blocks (lam : ℝ) (n : ℕ)
    (S T : Finset (Edge n)) (hST : Disjoint S T)
    (P Q : SimpleGraph (Fin n) → Prop) (hP : EdgeLocal S P) (hQ : EdgeLocal T Q) :
    probability lam n (fun G ↦ P G ∧ Q G) = probability lam n P * probability lam n Q := by
  simp only [probability_eq_edgeEventMass]
  exact eventMass_disjoint_blocks _ S T hST _ _ hP hQ

/-- A single possible edge, with its proof of distinct endpoints. -/
def pairEdge {n : ℕ} (u v : Fin n) (huv : u ≠ v) : Edge n :=
  ⟨s(u, v), by simpa using huv⟩

theorem pairEdge_mem_coordinates {n : ℕ} (u v : Fin n) (huv : u ≠ v)
    (G : SimpleGraph (Fin n)) : pairEdge u v huv ∈ edgeCoordinates G ↔ G.Adj u v := by
  simp only [mem_edgeCoordinates, pairEdge, SimpleGraph.mem_edgeSet]

theorem pairEdge_mem_graphOfEdges {n : ℕ} (u v : Fin n) (huv : u ≠ v)
    (A : Finset (Edge n)) : (Erdos746.graphOfEdges A).Adj u v ↔ pairEdge u v huv ∈ A := by
  rw [← pairEdge_mem_coordinates u v huv, edgeCoordinates_graphOfEdges]

theorem edgeLocal_adj {n : ℕ} (u v : Fin n) (huv : u ≠ v) :
    EdgeLocal {pairEdge u v huv} (fun G ↦ G.Adj u v) := by
  intro A
  simp only [pairEdge_mem_graphOfEdges u v huv, Finset.mem_inter, Finset.mem_singleton,
    and_true]

theorem probability_adj (lam : ℝ) (n : ℕ) (u v : Fin n) (huv : u ≠ v) :
    probability lam n (fun G ↦ G.Adj u v) = (edgeProbability lam n : ℝ) := by
  have h := probability_edge_cylinder lam n {pairEdge u v huv} ∅ (by simp)
  simpa only [Finset.singleton_subset_iff, pairEdge_mem_coordinates,
    Finset.disjoint_empty_left, and_true, Finset.card_singleton, Finset.card_empty,
    pow_one, pow_zero, mul_one] using h

theorem internalEdge_restriction_adj {n : ℕ} (S : Finset (Fin n))
    (A : Finset (Edge n)) {u v : Fin n} (hu : u ∈ S) (hv : v ∈ S) :
    (Erdos746.graphOfEdges A).Adj u v ↔
      (Erdos746.graphOfEdges (A ∩ internalEdges S)).Adj u v := by
  by_cases huv : u = v
  · subst v
    simp
  · simp only [pairEdge_mem_graphOfEdges u v huv, Finset.mem_inter,
      mem_internalEdges_pair S (pairEdge u v huv) rfl, hu, hv, and_true]

theorem pairEdge_disjoint_internal_erase {n : ℕ} (S : Finset (Fin n))
    (r u : Fin n) (hru : r ≠ u) :
    Disjoint {pairEdge r u hru} (internalEdges (S.erase r)) := by
  rw [Finset.disjoint_singleton_left, mem_internalEdges_pair _ _ rfl]
  simp

end

/-! ### Upstream module `ErdosProblems/Erdos745/FinitePaths.lean` -/

/-!
# Recursive finite simple paths and their edge locality

Removing the first vertex on every recursive step records simplicity exactly.
The conversion from Mathlib's simple walks is proved, not assumed.
-/

noncomputable section

attribute [local instance] Classical.propDecidable

/-- A length-`h` simple path from `r` to `v`, using only vertices of `S`. -/
def VertexPath {n : ℕ} (G : SimpleGraph (Fin n)) :
    Finset (Fin n) → Fin n → Fin n → ℕ → Prop
  | S, r, v, 0 => r ∈ S ∧ r = v
  | S, r, v, h + 1 => r ∈ S ∧ ∃ u ∈ S.erase r,
      G.Adj r u ∧ VertexPath G (S.erase r) u v h

/-- A simple path with a prescribed start and length, and any endpoint. -/
def VertexPathFrom {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (r : Fin n) (h : ℕ) : Prop := ∃ v, VertexPath G S r v h

theorem vertexPath_mono_local {n : ℕ} {G H : SimpleGraph (Fin n)}
    (h : ℕ) {S : Finset (Fin n)} {r v : Fin n}
    (hGH : ∀ u ∈ S, ∀ w ∈ S, G.Adj u w → H.Adj u w)
    (hp : VertexPath G S r v h) : VertexPath H S r v h := by
  induction h generalizing S r with
  | zero => exact hp
  | succ h ih =>
    obtain ⟨hr, u, hu, hru, ht⟩ := hp
    refine ⟨hr, u, hu, hGH r hr u (Finset.mem_of_mem_erase hu) hru, ?_⟩
    exact ih (fun x hx y hy ↦ hGH x (Finset.mem_of_mem_erase hx)
      y (Finset.mem_of_mem_erase hy)) ht

theorem vertexPath_mono {n h : ℕ} {G H : SimpleGraph (Fin n)}
    (hGH : G ≤ H) {S : Finset (Fin n)} {r v : Fin n}
    (hp : VertexPath G S r v h) : VertexPath H S r v h :=
  vertexPath_mono_local h (fun _ _ _ _ hadj ↦ hGH hadj) hp

theorem vertexPath_congr {n h : ℕ} {G H : SimpleGraph (Fin n)}
    {S : Finset (Fin n)} {r v : Fin n}
    (hGH : ∀ u ∈ S, ∀ w ∈ S, G.Adj u w ↔ H.Adj u w) :
    VertexPath G S r v h ↔ VertexPath H S r v h :=
  ⟨vertexPath_mono_local h (fun u hu w hw ↦ (hGH u hu w hw).mp),
    vertexPath_mono_local h (fun u hu w hw ↦ (hGH u hu w hw).mpr)⟩

theorem vertexPath_edgeLocal {n h : ℕ} (S : Finset (Fin n)) (r v : Fin n) :
    EdgeLocal (internalEdges S) (fun G ↦ VertexPath G S r v h) := by
  intro A
  exact vertexPath_congr (fun _ hu _ hv ↦ internalEdge_restriction_adj S A hu hv)

theorem vertexPathFrom_edgeLocal {n h : ℕ} (S : Finset (Fin n)) (r : Fin n) :
    EdgeLocal (internalEdges S) (fun G ↦ VertexPathFrom G S r h) := by
  intro A
  exact exists_congr (fun v ↦ vertexPath_edgeLocal S r v A)

theorem vertexPathFrom_mono {n h : ℕ} {G H : SimpleGraph (Fin n)}
    (hGH : G ≤ H) {S : Finset (Fin n)} {r : Fin n}
    (hp : VertexPathFrom G S r h) : VertexPathFrom H S r h := by
  obtain ⟨v, hv⟩ := hp
  exact ⟨v, vertexPath_mono hGH hv⟩

theorem vertexPathFrom_succ {n h : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (r : Fin n) :
    VertexPathFrom G S r (h + 1) ↔ r ∈ S ∧
      ∃ u ∈ S.erase r, G.Adj r u ∧ VertexPathFrom G (S.erase r) u h := by
  constructor
  · rintro ⟨v, hr, u, hu, hru, ht⟩
    exact ⟨hr, u, hu, hru, v, ht⟩
  · rintro ⟨hr, u, hu, hru, v, ht⟩
    exact ⟨v, hr, u, hu, hru, ht⟩

theorem probability_vertexPath_branch (lam : ℝ) (n h : ℕ) (S : Finset (Fin n))
    (r u v : Fin n) (hru : r ≠ u) :
    probability lam n (fun G ↦ G.Adj r u ∧ VertexPath G (S.erase r) u v h) =
      (edgeProbability lam n : ℝ) *
        probability lam n (fun G ↦ VertexPath G (S.erase r) u v h) := by
  rw [probability_disjoint_blocks lam n {pairEdge r u hru} (internalEdges (S.erase r))
    (pairEdge_disjoint_internal_erase S r u hru) _ _ (edgeLocal_adj r u hru)
    (vertexPath_edgeLocal _ _ _), probability_adj lam n r u hru]

theorem probability_vertexPathFrom_branch (lam : ℝ) (n h : ℕ) (S : Finset (Fin n))
    (r u : Fin n) (hru : r ≠ u) :
    probability lam n (fun G ↦ G.Adj r u ∧ VertexPathFrom G (S.erase r) u h) =
      (edgeProbability lam n : ℝ) *
        probability lam n (fun G ↦ VertexPathFrom G (S.erase r) u h) := by
  rw [probability_disjoint_blocks lam n {pairEdge r u hru} (internalEdges (S.erase r))
    (pairEdge_disjoint_internal_erase S r u hru) _ _ (edgeLocal_adj r u hru)
    (vertexPathFrom_edgeLocal _ _), probability_adj lam n r u hru]

theorem vertexPath_of_walk {n : ℕ} {G : SimpleGraph (Fin n)} {r v : Fin n}
    (p : G.Walk r v) (hp : p.IsPath) (S : Finset (Fin n))
    (hS : ∀ x ∈ p.support, x ∈ S) : VertexPath G S r v p.length := by
  induction p generalizing S with
  | @nil u => exact ⟨hS u (by simp), rfl⟩
  | @cons r u v hru p ih =>
    have ht := (SimpleGraph.Walk.cons_isPath_iff hru p).mp hp
    have htail : ∀ x ∈ p.support, x ∈ S.erase r := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨?_, hS x (by simp [hx])⟩
      intro hxr
      exact ht.2 (hxr ▸ hx)
    exact ⟨hS r (by simp), u, htail u p.start_mem_support, hru, ih ht.1 _ htail⟩

end

/-! ### Upstream module `ErdosProblems/Erdos745/Harris.lean` -/

/-!
# Harris correlation for the finite independent-edge graph law

Mathlib's FKG theorem is applied to the exact finite Bernoulli weights.
The weight is modular, so the lattice hypothesis holds with equality.
-/

noncomputable section

attribute [local instance] Classical.propDecidable

namespace FiniteHarris

open Erdos746.BernoulliFinset

variable {α : Type*} [Fintype α]

theorem powerset_univ : (Finset.univ : Finset α).powerset = Finset.univ := by
  ext A
  simp only [Finset.mem_powerset, Finset.mem_univ, iff_true]
  exact Finset.subset_univ A

theorem weight_modular [DecidableEq α] (p : ℝ) (A B : Finset α) :
    weight Finset.univ p A * weight Finset.univ p B =
      weight Finset.univ p (A ∩ B) * weight Finset.univ p (A ∪ B) := by
  have hcard := Finset.card_union_add_card_inter A B
  have hA := Finset.card_le_univ A
  have hB := Finset.card_le_univ B
  have hI := Finset.card_le_univ (A ∩ B)
  have hU := Finset.card_le_univ (A ∪ B)
  have hpres : A.card + B.card = (A ∩ B).card + (A ∪ B).card := by omega
  have habs : (Fintype.card α - A.card) + (Fintype.card α - B.card) =
      (Fintype.card α - (A ∩ B).card) + (Fintype.card α - (A ∪ B).card) := by omega
  simp only [weight, Finset.card_univ]
  calc
    _ = p ^ (A.card + B.card) *
        (1 - p) ^ ((Fintype.card α - A.card) + (Fintype.card α - B.card)) := by
      rw [pow_add, pow_add]
      ring
    _ = p ^ ((A ∩ B).card + (A ∪ B).card) *
        (1 - p) ^ ((Fintype.card α - (A ∩ B).card) + (Fintype.card α - (A ∪ B).card)) := by
      rw [hpres, habs]
    _ = _ := by rw [pow_add, pow_add]; ring

theorem sum_weight_univ (p : ℝ) :
    (∑ A : Finset α, weight Finset.univ p A) = 1 := by
  simpa only [powerset_univ] using sum_weight_powerset (Finset.univ : Finset α) p

/-- A lower event is preserved when present coordinates are removed. -/
def LowerEvent (P : Finset α → Prop) : Prop := ∀ ⦃A B⦄, A ⊆ B → P B → P A

theorem eventMass_lower_inter {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (P Q : Finset α → Prop) (hP : LowerEvent P) (hQ : LowerEvent Q) :
    eventMass Finset.univ p P * eventMass Finset.univ p Q ≤
      eventMass Finset.univ p (fun A ↦ P A ∧ Q A) := by
  let w := fun A : Finset α ↦ weight Finset.univ p A
  let f := fun A : Finset α ↦ if P A then w A else 0
  let g := fun A : Finset α ↦ if Q A then w A else 0
  let t := fun A : Finset α ↦ if P A ∧ Q A then w A else 0
  have hw : 0 ≤ w := fun _ ↦ weight_nonneg hp hp1
  have hf : 0 ≤ f := by
    intro A
    dsimp [f]
    split_ifs
    · exact hw A
    · exact le_rfl
  have hg : 0 ≤ g := by
    intro A
    dsimp [g]
    split_ifs
    · exact hw A
    · exact le_rfl
  have ht : 0 ≤ t := by
    intro A
    dsimp [t]
    split_ifs
    · exact hw A
    · exact le_rfl
  have hmod : ∀ A B, f A * g B ≤ t (A ⊓ B) * w (A ⊔ B) := by
    intro A B
    by_cases hPA : P A
    · by_cases hQB : Q B
      · have hPI : P (A ∩ B) := hP Finset.inter_subset_left hPA
        have hQI : Q (A ∩ B) := hQ Finset.inter_subset_right hQB
        change (if P A then w A else 0) * (if Q B then w B else 0) ≤
          (if P (A ∩ B) ∧ Q (A ∩ B) then w (A ∩ B) else 0) * w (A ∪ B)
        rw [if_pos hPA, if_pos hQB, if_pos ⟨hPI, hQI⟩]
        exact le_of_eq (weight_modular p A B)
      · change f A * (if Q B then w B else 0) ≤ _
        rw [if_neg hQB, mul_zero]
        exact mul_nonneg (ht _) (hw _)
    · change (if P A then w A else 0) * g B ≤ _
      rw [if_neg hPA, zero_mul]
      exact mul_nonneg (ht _) (hw _)
  have h := four_functions_theorem_univ f g t w hf hg ht hw hmod
  have htSum : (∑ A, t A) = eventMass Finset.univ p (fun A ↦ P A ∧ Q A) := by
    simp only [t, w, eventMass, powerset_univ, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro A _
    by_cases hA : P A ∧ Q A <;> simp only [hA, if_false]
  rw [htSum, show (∑ A, w A) = 1 from sum_weight_univ p, mul_one] at h
  simpa only [f, g, w, eventMass, powerset_univ, Finset.sum_filter] using h

end FiniteHarris

/-- Decreasing graph events positively correlate in the exact `G(n,p)` law. -/
theorem probability_lower_inter (lam : ℝ) (n : ℕ)
    (P Q : SimpleGraph (Fin n) → Prop)
    (hP : ∀ ⦃G H⦄, G ≤ H → P H → P G)
    (hQ : ∀ ⦃G H⦄, G ≤ H → Q H → Q G) :
    probability lam n P * probability lam n Q ≤ probability lam n (fun G ↦ P G ∧ Q G) := by
  rw [probability_eq_edgeEventMass, probability_eq_edgeEventMass, probability_eq_edgeEventMass]
  apply FiniteHarris.eventMass_lower_inter (edgeProbability lam n).property.1
    (edgeProbability lam n).property.2
  · intro A B hAB hB
    exact hP (Erdos746.graphOfEdges_mono hAB) hB
  · intro A B hAB hB
    exact hQ (Erdos746.graphOfEdges_mono hAB) hB

theorem probability_lower_forall {ι : Type*}
    (lam : ℝ) (n : ℕ) (I : Finset ι) (P : ι → SimpleGraph (Fin n) → Prop)
    (hP : ∀ i ∈ I, ∀ ⦃G H⦄, G ≤ H → P i H → P i G) :
    (∏ i ∈ I, probability lam n (P i)) ≤ probability lam n (fun G ↦ ∀ i ∈ I, P i G) := by
  induction I using Finset.induction with
  | empty => simp
  | @insert i I hi ih =>
    have hI := ih (fun j hj ↦ hP j (Finset.mem_insert_of_mem hj))
    have hiLower := hP i (Finset.mem_insert_self _ _)
    have hILower : ∀ ⦃G H⦄, G ≤ H → (∀ j ∈ I, P j H) → ∀ j ∈ I, P j G := by
      intro G H hGH hAll j hj
      exact hP j (Finset.mem_insert_of_mem hj) hGH (hAll j hj)
    rw [Finset.prod_insert hi]
    have hevent : (fun G ↦ ∀ j ∈ insert i I, P j G) =
        (fun G ↦ P i G ∧ ∀ j ∈ I, P j G) := by
      funext G
      simp only [Finset.forall_mem_insert]
    rw [hevent]
    exact (mul_le_mul_of_nonneg_left hI (probability_nonneg _ _ _)).trans
      (probability_lower_inter lam n _ _ hiLower hILower)

end

/-! ### Upstream module `ErdosProblems/Erdos745/PathHeightBound.lean` -/

/-!
# The critical binomial path-height recurrence

These are finite analytic inequalities, uniform in the graph order.
-/

noncomputable section

/-- Survival-height upper bound for an `n`-ary Bernoulli branching tree. -/
def pathHeightBound (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | h + 1 => 1 - (1 - pathHeightBound n h / n) ^ n

theorem pathHeightBound_mem {n : ℕ} (hn : 2 ≤ n) (h : ℕ) :
    0 ≤ pathHeightBound n h ∧ pathHeightBound n h ≤ 1 := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  induction h with
  | zero => simp [pathHeightBound]
  | succ h ih =>
    have hdiv : pathHeightBound n h / n ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact ih.2.trans hnR
    have hbase : 0 ≤ 1 - pathHeightBound n h / n := sub_nonneg.mpr hdiv
    have hbase1 : 1 - pathHeightBound n h / n ≤ 1 := by
      have hnonneg := div_nonneg ih.1 (show (0 : ℝ) ≤ n by positivity)
      linarith
    have hp := pow_le_one₀ hbase hbase1 (n := n)
    have hp0 := pow_nonneg hbase n
    rw [pathHeightBound]
    constructor <;> linarith

theorem one_sub_pow_second_lower (m : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - ((m : ℝ) + 2) * x + (((m : ℝ) + 2) * ((m : ℝ) + 1) / 2) *
      x ^ 2 * (1 - x) ^ m ≤ (1 - x) ^ (m + 2) := by
  have hq : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have hq1 : 1 - x ≤ 1 := by linarith
  induction m with
  | zero => norm_num; nlinarith
  | succ m ih =>
    have hA := mul_le_mul_of_nonneg_left ih hq
    have hB := mul_le_mul_of_nonneg_left (pow_le_one₀ hq hq1 (n := m + 1))
      (show 0 ≤ ((m : ℝ) + 2) * x ^ 2 by positivity)
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ]
    simp only [Nat.cast_add, Nat.cast_one, pow_succ] at hA hB ⊢
    linear_combination hA + hB

theorem one_sub_pow_second_lower' {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - (n : ℝ) * x + ((n : ℝ) * ((n : ℝ) - 1) / 2) *
      x ^ 2 * (1 - x) ^ (n - 2) ≤ (1 - x) ^ n := by
  have h := one_sub_pow_second_lower (n - 2) hx hx1
  rw [Nat.sub_add_cancel hn, Nat.cast_sub hn, Nat.cast_ofNat] at h
  convert h using 1; ring

theorem critical_absence_power_uniform {n : ℕ} (hn : 2 ≤ n) :
    Real.exp (-2) ≤ (1 - 1 / (n : ℝ)) ^ (n - 2) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hb : ((n - 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 2
  have hdiv : ((n - 2 : ℕ) : ℝ) / n ≤ 1 := (div_le_one (by positivity)).mpr hb
  have hdiv2 : ((n - 2 : ℕ) : ℝ) / (n : ℝ) ^ 2 ≤ 1 / 2 := by
    calc
      _ ≤ (n : ℝ) / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right hb (sq_nonneg _)
      _ = 1 / (n : ℝ) := by field_simp
      _ ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  calc
    _ ≤ Real.exp (-((n - 2 : ℕ) : ℝ) / n - 2 * ((n - 2 : ℕ) : ℝ) / (n : ℝ) ^ 2) := by
      apply Real.exp_le_exp.mpr
      linear_combination hdiv + 2 * hdiv2
    _ ≤ _ := critical_absence_power_lower hn (n - 2)

/-- A fixed positive quadratic loss in the critical height recursion. -/
def pathHeightDecay : ℝ := Real.exp (-2) / 4

theorem pathHeightDecay_pos : 0 < pathHeightDecay := by unfold pathHeightDecay; positivity

theorem pathHeightDecay_le_one : pathHeightDecay ≤ 1 := by
  have h : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  unfold pathHeightDecay
  linarith

theorem critical_binomial_quadratic {n : ℕ} (hn : 2 ≤ n) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    1 - (1 - r / n) ^ n ≤ r - pathHeightDecay * r ^ 2 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hx : 0 ≤ r / n := div_nonneg hr (by positivity)
  have hx1 : r / n ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  let C := ((n : ℝ) - 1) / (2 * n)
  have hC : 1 / 4 ≤ C := by
    dsimp [C]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hpow : Real.exp (-2) ≤ (1 - r / n) ^ (n - 2) := by
    apply (critical_absence_power_uniform hn).trans
    apply pow_le_pow_left₀
    · have h : (1 : ℝ) / n ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      linarith
    · exact sub_le_sub_left (div_le_div_of_nonneg_right hr1 (by positivity)) 1
  have hcorr : pathHeightDecay * r ^ 2 ≤ C * r ^ 2 * (1 - r / n) ^ (n - 2) := by
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_right hC (sq_nonneg r)) hpow
      (Real.exp_pos _).le (mul_nonneg (by linarith : 0 ≤ C) (sq_nonneg r))
    unfold pathHeightDecay
    linear_combination hmul
  have hbin := one_sub_pow_second_lower' hn hx hx1
  have heq : 1 - (n : ℝ) * (r / n) + ((n : ℝ) * ((n : ℝ) - 1) / 2) *
      (r / n) ^ 2 * (1 - r / n) ^ (n - 2) =
      1 - r + C * r ^ 2 * (1 - r / n) ^ (n - 2) := by
    dsimp [C]
    field_simp
  rw [heq] at hbin
  linarith

theorem pathHeightBound_quadratic {n : ℕ} (hn : 2 ≤ n) (h : ℕ) :
    pathHeightBound n (h + 1) ≤ pathHeightBound n h - pathHeightDecay * pathHeightBound n h ^ 2 :=
  critical_binomial_quadratic hn (pathHeightBound_mem hn h).1 (pathHeightBound_mem hn h).2

theorem pathHeightBound_le_reciprocal {n : ℕ} (hn : 2 ≤ n) (h : ℕ) :
    pathHeightBound n h ≤ 1 / (1 + pathHeightDecay * h) := by
  have ha := pathHeightDecay_pos
  induction h with
  | zero => simp [pathHeightBound]
  | succ h ih =>
    let q := pathHeightBound n h
    let r := pathHeightBound n (h + 1)
    have hq : 0 ≤ q := (pathHeightBound_mem hn h).1
    have hr : 0 ≤ r := (pathHeightBound_mem hn (h + 1)).1
    have hqr : r ≤ q - pathHeightDecay * q ^ 2 := pathHeightBound_quadratic hn h
    have hrq : r ≤ q := by nlinarith [mul_nonneg ha.le (sq_nonneg q)]
    have hden : 0 < 1 + pathHeightDecay * (h : ℝ) := by positivity
    by_cases hr0 : r = 0
    · change r ≤ _
      rw [hr0]
      positivity
    · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      have hqpos : 0 < q := hrpos.trans_le hrq
      have hinv : 1 / q + pathHeightDecay ≤ 1 / r := by
        apply (le_div_iff₀ hrpos).mpr
        apply (mul_le_mul_iff_left₀ hqpos).mp
        have hcancel : ((1 / q + pathHeightDecay) * r) * q =
            r + pathHeightDecay * r * q := by field_simp
        rw [hcancel, one_mul]
        have hprod := mul_le_mul_of_nonneg_left hrq
          (mul_nonneg ha.le hq)
        nlinarith
      have hprev : 1 + pathHeightDecay * (h : ℝ) ≤ 1 / q := by
        apply (le_div_iff₀ hqpos).mpr
        have hi := (le_div_iff₀ hden).mp ih
        change q * (1 + pathHeightDecay * (h : ℝ)) ≤ 1 at hi
        simpa only [mul_comm] using hi
      change r ≤ _
      apply (le_div_iff₀ (by positivity : 0 < 1 + pathHeightDecay * ((h + 1 : ℕ) : ℝ))).mpr
      have hstep : 1 + pathHeightDecay * ((h + 1 : ℕ) : ℝ) ≤ 1 / r := by
        push_cast
        linarith
      have := (le_div_iff₀ hrpos).mp hstep
      simpa only [mul_comm] using this

/-- Uniform inverse-height decay, with an explicit absolute constant. -/
theorem pathHeightBound_le {n : ℕ} (hn : 2 ≤ n) (h : ℕ) :
    pathHeightBound n h ≤ (1 / pathHeightDecay) / ((h : ℝ) + 1) := by
  apply (pathHeightBound_le_reciprocal hn h).trans
  have ha := pathHeightDecay_pos
  have ha1 := pathHeightDecay_le_one
  rw [div_div]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

end

/-! ### Upstream module `ErdosProblems/Erdos745/ProbabilityBounds.lean` -/

/-! # Finite union bounds for the exact graph law -/

noncomputable section

theorem probability_or_le (lam : ℝ) (n : ℕ) (P Q : SimpleGraph (Fin n) → Prop) :
    probability lam n (fun G ↦ P G ∨ Q G) ≤ probability lam n P + probability lam n Q := by
  simp only [probability_eq_edgeEventMass]
  exact Erdos746.BernoulliFinset.eventMass_or_le _ (edgeProbability lam n).property.1
    (edgeProbability lam n).property.2 _ _

theorem probability_exists_finset_le {ι : Type*} (lam : ℝ) (n : ℕ)
    (I : Finset ι) (P : ι → SimpleGraph (Fin n) → Prop) :
    probability lam n (fun G ↦ ∃ i ∈ I, P i G) ≤ ∑ i ∈ I, probability lam n (P i) := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | @insert i I hi ih =>
    simp only [Finset.exists_mem_insert, Finset.sum_insert hi]
    exact (probability_or_le lam n _ _).trans (add_le_add le_rfl ih)

end

/-! ### Upstream module `ErdosProblems/Erdos745/PathProbability.lean` -/

/-! # Uniform critical simple-path probability estimates -/

noncomputable section

attribute [local instance] Classical.propDecidable

theorem probability_vertexPathFrom_le {n : ℕ} (hn : 2 ≤ n) (h : ℕ)
    (S : Finset (Fin n)) (r : Fin n) :
    probability 1 n (fun G ↦ VertexPathFrom G S r h) ≤ pathHeightBound n h := by
  have hn0 : n ≠ 0 := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  induction h generalizing S r with
  | zero => exact probability_le_one _ _ _
  | succ h ih =>
    let B := fun u (G : SimpleGraph (Fin n)) ↦ G.Adj r u ∧ VertexPathFrom G (S.erase r) u h
    have hb (u : Fin n) (hu : u ∈ S.erase r) :
        probability 1 n (B u) ≤ pathHeightBound n h / n := by
      have hru : r ≠ u := (Finset.ne_of_mem_erase hu).symm
      change probability 1 n (fun G ↦ G.Adj r u ∧ VertexPathFrom G (S.erase r) u h) ≤ _
      rw [probability_vertexPathFrom_branch _ _ _ _ _ _ hru, edgeProbability_one,
        coe_criticalEdgeProbability hn0]
      have hi := mul_le_mul_of_nonneg_left (ih (S.erase r) u)
        (by positivity : (0 : ℝ) ≤ 1 / n)
      simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one, one_mul] using hi
    have harris := probability_lower_forall 1 n (S.erase r) (fun u G ↦ ¬ B u G)
      (by
        intro u _ G H hGH hH hG
        exact hH ⟨hGH hG.1, vertexPathFrom_mono hGH hG.2⟩)
    have hno : probability 1 n (fun G ↦ ∀ u ∈ S.erase r, ¬ B u G) ≤
        probability 1 n (fun G ↦ ¬ VertexPathFrom G S r (h + 1)) := by
      apply probability_mono
      intro G hG hp
      obtain ⟨_, u, hu, hru, ht⟩ := (vertexPathFrom_succ G S r).mp hp
      exact hG u hu ⟨hru, ht⟩
    have hq := pathHeightBound_mem hn h
    have hbase : 0 ≤ 1 - pathHeightBound n h / n := by
      have hd : pathHeightBound n h / n ≤ 1 :=
        (div_le_one (by positivity)).mpr (hq.2.trans hnR)
      linarith
    have hbase1 : 1 - pathHeightBound n h / n ≤ 1 := by
      have hd : 0 ≤ pathHeightBound n h / n := div_nonneg hq.1 (by positivity)
      linarith
    have hprod : (1 - pathHeightBound n h / n) ^ (S.erase r).card ≤
        ∏ u ∈ S.erase r, probability 1 n (fun G ↦ ¬ B u G) := by
      rw [← Finset.prod_const]
      apply Finset.prod_le_prod (fun _ _ ↦ hbase)
      intro u hu
      rw [probability_not]
      linarith [hb u hu]
    have hcard : (S.erase r).card ≤ n := by simpa using Finset.card_le_univ (S.erase r)
    have hpow := pow_le_pow_of_le_one hbase hbase1 hcard
    have htotal := hpow.trans (hprod.trans (harris.trans hno))
    rw [probability_not] at htotal
    change probability 1 n (fun G ↦ VertexPathFrom G S r (h + 1)) ≤
      1 - (1 - pathHeightBound n h / n) ^ n
    linarith

theorem probability_vertexPathFrom_le_inverse {n : ℕ} (hn : 2 ≤ n) (h : ℕ)
    (S : Finset (Fin n)) (r : Fin n) :
    probability 1 n (fun G ↦ VertexPathFrom G S r h) ≤
      (1 / pathHeightDecay) / ((h : ℝ) + 1) :=
  (probability_vertexPathFrom_le hn h S r).trans (pathHeightBound_le hn h)

theorem probability_const (lam : ℝ) (n : ℕ) (P : Prop) :
    probability lam n (fun _ ↦ P) = if P then 1 else 0 := by
  by_cases hP : P <;> simp [hP]

/-- The expected number of possible endpoints at a fixed simple-path length
is at most one at criticality. Multiple paths to the same endpoint cause no issue. -/
theorem sum_probability_vertexPath_le {n : ℕ} (hn : 0 < n) (h : ℕ)
    (S : Finset (Fin n)) (r : Fin n) :
    (∑ v : Fin n, probability 1 n (fun G ↦ VertexPath G S r v h)) ≤ 1 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  induction h generalizing S r with
  | zero =>
    by_cases hr : r ∈ S
    · simp only [VertexPath, hr, true_and, probability_const]
      rw [Finset.sum_eq_single r]
      · simp
      · intro v _ hvr
        exact if_neg hvr.symm
      · simp
    · simp [VertexPath, hr]
  | succ h ih =>
    have hrow (v : Fin n) :
        probability 1 n (fun G ↦ VertexPath G S r v (h + 1)) ≤
          ∑ u ∈ S.erase r, (1 / (n : ℝ)) *
            probability 1 n (fun G ↦ VertexPath G (S.erase r) u v h) := by
      calc
        _ ≤ probability 1 n (fun G ↦ ∃ u ∈ S.erase r,
            G.Adj r u ∧ VertexPath G (S.erase r) u v h) :=
          probability_mono (fun _ hp ↦ hp.2)
        _ ≤ ∑ u ∈ S.erase r, probability 1 n
            (fun G ↦ G.Adj r u ∧ VertexPath G (S.erase r) u v h) :=
          probability_exists_finset_le _ _ _ _
        _ = _ := by
          apply Finset.sum_congr rfl
          intro u hu
          rw [probability_vertexPath_branch _ _ _ _ _ _ _
            (Finset.ne_of_mem_erase hu).symm, edgeProbability_one,
            coe_criticalEdgeProbability hn.ne']
    calc
      _ ≤ ∑ v : Fin n, ∑ u ∈ S.erase r, (1 / (n : ℝ)) *
          probability 1 n (fun G ↦ VertexPath G (S.erase r) u v h) :=
        Finset.sum_le_sum (fun v _ ↦ hrow v)
      _ = ∑ u ∈ S.erase r, (1 / (n : ℝ)) *
          ∑ v : Fin n, probability 1 n (fun G ↦ VertexPath G (S.erase r) u v h) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ ≤ ∑ _u ∈ S.erase r, (1 / (n : ℝ)) * 1 := by
        exact Finset.sum_le_sum (fun u _ ↦ mul_le_mul_of_nonneg_left (ih _ u) (by positivity))
      _ = ((S.erase r).card : ℝ) / n := by simp [div_eq_mul_inv]
      _ ≤ 1 := by
        rw [div_le_one hnR]
        exact_mod_cast (show (S.erase r).card ≤ n by simpa using Finset.card_le_univ (S.erase r))

/-- Vertices reached by a simple path of length strictly below `h`. -/
def shortPathCount {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (r : Fin n) (h : ℕ) : ℕ :=
  (Finset.univ.filter fun v ↦ ∃ j ∈ Finset.range h, VertexPath G S r v j).card

theorem expectation_shortPathCount_le {n : ℕ} (hn : 0 < n) (h : ℕ)
    (S : Finset (Fin n)) (r : Fin n) :
    expectation 1 n (fun G ↦ (shortPathCount G S r h : ℝ)) ≤ h := by
  have hcount : expectation 1 n (fun G ↦ (shortPathCount G S r h : ℝ)) =
      ∑ v : Fin n, probability 1 n (fun G ↦ ∃ j ∈ Finset.range h, VertexPath G S r v j) := by
    convert! expectation_card_filter 1 n Finset.univ
      (fun v G ↦ ∃ j ∈ Finset.range h, VertexPath G S r v j) using 1
    congr 1
    funext G
    unfold shortPathCount
    congr 2
    ext v
    simp only [Finset.mem_filter]
  rw [hcount]
  calc
    _ ≤ ∑ v : Fin n, ∑ j ∈ Finset.range h,
        probability 1 n (fun G ↦ VertexPath G S r v j) :=
      Finset.sum_le_sum (fun v _ ↦ probability_exists_finset_le _ _ _ _)
    _ = ∑ j ∈ Finset.range h, ∑ v : Fin n,
        probability 1 n (fun G ↦ VertexPath G S r v j) := Finset.sum_comm
    _ ≤ ∑ _j ∈ Finset.range h, (1 : ℝ) :=
      Finset.sum_le_sum (fun j _ ↦ sum_probability_vertexPath_le hn j S r)
    _ = _ := by simp

end

/-! ### Upstream module `ErdosProblems/Erdos745/ComponentUpper.lean` -/

/-!
# Finite critical component upper bounds

A component is either visible at height `h` or fits in the short-path ball.
A second first-moment argument counts vertices in large components.
-/

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The size of the connected component containing a specified vertex. -/
def rootComponentOrder {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) : ℕ :=
  (G.connectedComponentMk r).supp.ncard

theorem rootComponentOrder_le_shortPathCount {n h : ℕ} (G : SimpleGraph (Fin n))
    (r : Fin n) (hno : ¬ VertexPathFrom G Finset.univ r h) :
    rootComponentOrder G r ≤ shortPathCount G Finset.univ r h := by
  unfold rootComponentOrder shortPathCount
  rw [Set.ncard_eq_toFinset_card']
  apply Finset.card_le_card
  intro v hv
  have hvr : v ∈ (G.connectedComponentMk r).supp := Set.mem_toFinset.mp hv
  obtain ⟨p, hp⟩ := ((G.connectedComponentMk r).reachable_of_mem_supp
    SimpleGraph.ConnectedComponent.connectedComponentMk_mem hvr).exists_isPath
  have hlen : p.length < h := by
    by_contra hnot
    have hhp : h ≤ p.length := by omega
    have hpath := vertexPath_of_walk (p.take h) (hp.take h) Finset.univ
      (fun _ _ ↦ Finset.mem_univ _)
    rw [SimpleGraph.Walk.take_length, inf_eq_left.mpr hhp] at hpath
    exact hno ⟨_, hpath⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.length, Finset.mem_range.mpr hlen,
    vertexPath_of_walk p hp Finset.univ (fun _ _ ↦ Finset.mem_univ _)⟩

theorem probability_rootComponentOrder_le {n : ℕ} (hn : 2 ≤ n)
    (r : Fin n) {k : ℕ} (hk : 0 < k) (h : ℕ) :
    probability 1 n (fun G ↦ k ≤ rootComponentOrder G r) ≤
      (1 / pathHeightDecay) / ((h : ℝ) + 1) + (h : ℝ) / k := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hsubset : probability 1 n (fun G ↦ k ≤ rootComponentOrder G r) ≤
      probability 1 n (fun G ↦ VertexPathFrom G Finset.univ r h ∨
        (k : ℝ) ≤ (shortPathCount G Finset.univ r h : ℝ)) := by
    apply probability_mono
    intro G hG
    by_cases hp : VertexPathFrom G Finset.univ r h
    · exact Or.inl hp
    · right
      exact_mod_cast hG.trans (rootComponentOrder_le_shortPathCount G r hp)
  have hmarkov : probability 1 n
      (fun G ↦ (k : ℝ) ≤ (shortPathCount G Finset.univ r h : ℝ)) ≤ (h : ℝ) / k := by
    apply (probability_ge_le_expectation_div hkR (fun _ ↦ Nat.cast_nonneg _)).trans
    exact div_le_div_of_nonneg_right
      (expectation_shortPathCount_le (by omega) h Finset.univ r) hkR.le
  exact hsubset.trans ((probability_or_le 1 n _ _).trans
    (add_le_add (probability_vertexPathFrom_le_inverse hn h Finset.univ r) hmarkov))

/-- Number of vertices in components whose order is at least `k`. -/
def largeComponentVertexCount {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun r ↦ k ≤ rootComponentOrder G r).card

theorem componentOrder_le_largeComponentVertexCount {n k : ℕ} (G : SimpleGraph (Fin n))
    (C : G.ConnectedComponent) (hC : k ≤ C.supp.ncard) :
    C.supp.ncard ≤ largeComponentVertexCount G k := by
  unfold largeComponentVertexCount
  rw [Set.ncard_eq_toFinset_card']
  apply Finset.card_le_card
  intro r hr
  have heq := (C.mem_supp_iff r).mp (Set.mem_toFinset.mp hr)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  simpa only [rootComponentOrder, heq] using hC

theorem le_largeComponentVertexCount_of_le_second {n k : ℕ}
    (G : SimpleGraph (Fin n)) (hk : 0 < k) (hG : k ≤ secondLargestComponentOrder G) :
    k ≤ largeComponentVertexCount G k := by
  obtain ⟨C, D, _, hC, _⟩ := (le_secondLargestComponentOrder_iff_exists G hk).mp hG
  exact hC.trans (componentOrder_le_largeComponentVertexCount G C hC)

theorem expectation_largeComponentVertexCount_le {n : ℕ} (hn : 2 ≤ n)
    {k : ℕ} (hk : 0 < k) (h : ℕ) :
    expectation 1 n (fun G ↦ (largeComponentVertexCount G k : ℝ)) ≤
      (n : ℝ) * ((1 / pathHeightDecay) / ((h : ℝ) + 1) + (h : ℝ) / k) := by
  have hcount : expectation 1 n (fun G ↦ (largeComponentVertexCount G k : ℝ)) =
      ∑ r : Fin n, probability 1 n (fun G ↦ k ≤ rootComponentOrder G r) := by
    convert! expectation_card_filter 1 n Finset.univ
      (fun r G ↦ k ≤ rootComponentOrder G r) using 1
    congr 1
    funext G
    unfold largeComponentVertexCount
    congr 2
    ext r
    simp only [Finset.mem_filter]
  rw [hcount]
  calc
    _ ≤ ∑ _r : Fin n, ((1 / pathHeightDecay) / ((h : ℝ) + 1) + (h : ℝ) / k) :=
      Finset.sum_le_sum (fun r _ ↦ probability_rootComponentOrder_le hn r hk h)
    _ = _ := by simp; ring

/-- A finite two-parameter tail bound, valid before any asymptotic limit. -/
theorem critical_secondLargest_tail {n : ℕ} (hn : 2 ≤ n) {k : ℕ} (hk : 0 < k)
    (h : ℕ) :
    probability 1 n (fun G ↦ k ≤ secondLargestComponentOrder G) ≤
      (n : ℝ) / k * ((1 / pathHeightDecay) / ((h : ℝ) + 1) + (h : ℝ) / k) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  calc
    _ ≤ probability 1 n (fun G ↦ (k : ℝ) ≤ (largeComponentVertexCount G k : ℝ)) := by
      apply probability_mono
      intro G hG
      exact_mod_cast le_largeComponentVertexCount_of_le_second G hk hG
    _ ≤ expectation 1 n (fun G ↦ (largeComponentVertexCount G k : ℝ)) / k :=
      probability_ge_le_expectation_div hkR (fun _ ↦ Nat.cast_nonneg _)
    _ ≤ ((n : ℝ) * ((1 / pathHeightDecay) / ((h : ℝ) + 1) + (h : ℝ) / k)) / k :=
      div_le_div_of_nonneg_right (expectation_largeComponentVertexCount_le hn hk h) hkR.le
    _ = _ := by ring

end

/-! ### Upstream module `ErdosProblems/Erdos745/CriticalUpper.lean` -/

section
/-! # Critical upper tightness and the two-sided critical order theorem -/

open _root_.Filter
theorem criticalScale_pos {n : ℕ} (hn : 0 < n) : 0 < criticalScale n := by
  unfold criticalScale
  positivity

theorem criticalScale_mul_sqrt (n : ℕ) :
    criticalScale n * Real.sqrt (criticalScale n) = n := by
  have hs := criticalScale_nonneg n
  have hb := Real.sqrt_nonneg (criticalScale n)
  have heq : (criticalScale n * Real.sqrt (criticalScale n)) ^ 2 = (n : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hs]
    convert criticalScale_cube n using 1; ring
  nlinarith [Nat.cast_nonneg (α := ℝ) n, mul_nonneg hs hb]

theorem critical_tail_scale_bound {n k h : ℕ} (hn : 0 < n) {C : ℝ} (hC : 1 ≤ C)
    (hk : C * criticalScale n ≤ (k : ℝ))
    (hh : (h : ℝ) ≤ Real.sqrt (criticalScale n))
    (hh1 : Real.sqrt (criticalScale n) ≤ (h : ℝ) + 1) :
    (n : ℝ) / k * ((1 / pathHeightDecay) / ((h : ℝ) + 1) + (h : ℝ) / k) ≤
      (1 / pathHeightDecay + 1) / C := by
  let s := criticalScale n
  let b := Real.sqrt s
  let D := 1 / pathHeightDecay
  have hs : 0 < s := criticalScale_pos hn
  have hb : 0 < b := Real.sqrt_pos.mpr hs
  have hD : 0 < D := one_div_pos.mpr pathHeightDecay_pos
  have hC0 : 0 < C := by linarith
  have hCs : 0 < C * s := mul_pos hC0 hs
  have hsk : s ≤ (k : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hC hs.le
    change C * s ≤ (k : ℝ) at hk
    nlinarith
  have hk0 : (0 : ℝ) < k := hs.trans_le hsk
  have hb2 : b ^ 2 = s := Real.sq_sqrt hs.le
  have hnb : (n : ℝ) = s * b := (criticalScale_mul_sqrt n).symm
  have hfirst : D / ((h : ℝ) + 1) ≤ D / b :=
    div_le_div_of_nonneg_left hD.le hb hh1
  have hsecond : (h : ℝ) / k ≤ 1 / b := by
    apply (div_le_div_of_nonneg_right hh hk0.le).trans
    apply (div_le_div_iff₀ hk0 hb).mpr
    nlinarith
  have hleft : (n : ℝ) / k ≤ (n : ℝ) / (C * s) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hCs hk
  change (n : ℝ) / k * (D / ((h : ℝ) + 1) + (h : ℝ) / k) ≤ (D + 1) / C
  calc
    _ ≤ (n : ℝ) / (C * s) * (D / b + 1 / b) :=
      mul_le_mul hleft (add_le_add hfirst hsecond)
        (by positivity) (by positivity)
    _ = (D + 1) / C := by
      rw [hnb]
      field_simp

theorem critical_upper_tightness : CriticalUpperTightness := by
  intro ε hε
  let C := max 1 ((1 / pathHeightDecay + 1) / ε)
  have hC : 1 ≤ C := le_max_left _ _
  have hC0 : 0 < C := by linarith
  have herror : (1 / pathHeightDecay + 1) / C ≤ ε := by
    rw [div_le_iff₀ hC0]
    have h := le_max_right 1 ((1 / pathHeightDecay + 1) / ε)
    change (1 / pathHeightDecay + 1) / ε ≤ C at h
    have := (div_le_iff₀ hε).mp h
    linarith
  refine ⟨C, hC0, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : 0 < n := by omega
  let k : ℕ := ⌈C * criticalScale n⌉₊
  let h : ℕ := ⌊Real.sqrt (criticalScale n)⌋₊
  have hk : C * criticalScale n ≤ (k : ℝ) := Nat.le_ceil _
  have hk0 : 0 < k := by
    have hprod := mul_pos hC0 (criticalScale_pos hn0)
    have : (0 : ℝ) < k := hprod.trans_le hk
    exact_mod_cast this
  have hh : (h : ℝ) ≤ Real.sqrt (criticalScale n) := Nat.floor_le (Real.sqrt_nonneg _)
  have hh1 : Real.sqrt (criticalScale n) ≤ (h : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have htail := (critical_secondLargest_tail hn hk0 h).trans
    ((critical_tail_scale_bound hn0 hC hk hh hh1).trans herror)
  have hbad : probability 1 n (fun G ↦ ¬ secondOrder n G ≤ C * criticalScale n) ≤ ε := by
    apply (probability_mono (fun G hG ↦ ?_)).trans htail
    apply Nat.ceil_le.mpr
    change C * criticalScale n ≤ (secondLargestComponentOrder G : ℝ)
    exact (lt_of_not_ge hG).le
  rw [probability_not, probability_one] at hbad
  linarith

/-- At exactly `p = 1/n`, the second-largest component has order `n^(2/3)`
in probability, with positive constants chosen for each error tolerance. -/
theorem critical_secondLargest_scaling : CriticalSecondLargestScaling :=
  criticalSecondLargestScaling_of_tightness critical_lower_tightness critical_upper_tightness

end

/-! ### Upstream module `ErdosProblems/Erdos745/BernoulliUnion.lean` -/

/-! # Exact superposition of two finite Bernoulli edge sets -/

/-! ### Upstream module `ErdosProblems/Erdos745/JointMoments.lean` -/

/-! # Finite moments in the independent two-stage Bernoulli coupling -/

/-! ### Upstream module `ErdosProblems/Erdos745/FixedTreeMean.lean` -/

/-! # Fixed-order tree-component density limits -/

/-! ### Upstream module `ErdosProblems/Erdos745/ComponentCountUpper.lean` -/

/-!
# Spanning-tree upper bounds for arbitrary components

Unlike the exact isolated-tree law, these estimates allow additional internal
edges. Only the cut is required to be absent.
-/

/-! ### Upstream module `ErdosProblems/Erdos745/NonTreeComponents.lean` -/

/-! # Fixed-order non-tree component estimates -/

/-! ### Upstream module `ErdosProblems/Erdos745/FixedComponentMean.lean` -/

/-! # Fixed-order component density limits, including non-trees -/

/-! ### Upstream module `ErdosProblems/Erdos745/ComponentExponential.lean` -/

/-! # Exponential component-count estimates in the supercritical model -/

/-! ### Upstream module `ErdosProblems/Erdos745/SmallMassSeries.lean` -/

/-! # Continuity of the supercritical small-component mass series -/

/-! ### Upstream module `ErdosProblems/Erdos745/SmallComponentVertices.lean` -/

/-! # Vertex accounting for the small-component mass -/

/-! ### Upstream module `ErdosProblems/Erdos745/SprinklingCoupling.lean` -/

/-! # Exact graph marginals and small-vertex loss under sprinkling -/

/-! ### Upstream module `ErdosProblems/Erdos745/SprinklingGeometry.lean` -/

/-! # Deterministic component geometry for sprinkling -/

/-! ### Upstream module `ErdosProblems/Erdos745/SprinklingCut.lean` -/

/-! # The finite conditional sprinkling cut bound -/

/-! ### Upstream module `ErdosProblems/Erdos745/SprinklingBound.lean` -/

/-! # Finite macroscopic-component failure bound from sprinkling -/

/-! ### Upstream module `ErdosProblems/Erdos745/IntermediateComponents.lean` -/

/-! # Absence of intermediate component sizes above the KSS threshold -/

/-! ### Upstream module `ErdosProblems/Erdos745/SupercriticalAssembly.lean` -/

/-!
# Assembly of the supercritical logarithmic bound

The intermediate-size exclusion is unconditional. This file records the
remaining macroscopic-uniqueness proof obligation precisely; the final KSS
theorem must discharge it and may not export it as an assumption.
-/

/-! ### Upstream module `ErdosProblems/Erdos745/MacroscopicUniqueness.lean` -/

/-! # Supercritical macroscopic uniqueness and the KSS logarithmic theorem -/

/-! ### Upstream module `ErdosProblems/Erdos745/LogarithmicScale.lean` -/

/-! # Integer logarithmic scales and their elementary limits -/

/-! ### Upstream module `ErdosProblems/Erdos745/LogarithmicMean.lean` -/

/-! # Diverging tree-component means below the logarithmic threshold -/

/-! ### Upstream module `ErdosProblems/Erdos745/TreeSecondMoment.lean` -/

/-! # Tree-component second moments at an arbitrary edge density -/

/-! ### Upstream module `ErdosProblems/Erdos745/LogarithmicLower.lean` -/

/-! # Unconditional logarithmic lower bound for every positive noncritical density -/

/-! ### Upstream module `ErdosProblems/Erdos745/SubcriticalUpper.lean` -/

/-! # Subcritical susceptibility and logarithmic upper bounds -/

/-! ### Upstream module `ErdosProblems/Erdos745/Noncritical.lean` -/

/-!
# The exact logarithmic scale throughout the noncritical regime

Every parameter is fixed while the vertex count tends to infinity. The
theorems require no supplied random-graph estimates or moment assumptions.
-/

/-! ### Upstream module `ErdosProblems/Erdos745.lean` -/

/-!
# Erdős Problem 745

For every fixed positive `λ ≠ 1`, the second-largest component has logarithmic
size, with leading coefficient `(λ - 1 - log λ)⁻¹`. At `λ = 1`, its size is
`Θ_P(n^(2/3))`. The critical constants depend on the probability tolerance;
the noncritical logarithmic constants are fixed as `n` tends to infinity.
-/

/-- The critical conclusion with all probability and eventuality quantifiers
explicit: the constants may depend on the error tolerance, but not on `n`. -/
theorem erdos745_critical :
    ∀ ε : ℝ, 0 < ε → ∃ c C : ℝ, 0 < c ∧ c < C ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        1 - ε ≤ criticalProbability n (fun G ↦
          c * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (secondLargestComponentOrder G : ℝ) ∧
          (secondLargestComponentOrder G : ℝ) ≤ C * (n : ℝ) ^ (2 / 3 : ℝ)) := by
  intro ε hε
  obtain ⟨c, C, hc, hcC, hprob⟩ := critical_secondLargest_scaling ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hprob
  exact ⟨c, C, hc, hcC, N, hN⟩

/-- At the literal parameter in Erdős Problem 745, the second-largest
component has order `n ^ (2 / 3)` in probability. -/
theorem erdos_745 :
    ∀ ε : ℝ, 0 < ε → ∃ c C : ℝ, 0 < c ∧ c < C ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        1 - ε ≤ criticalProbability n (fun G ↦
          c * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (secondLargestComponentOrder G : ℝ) ∧
          (secondLargestComponentOrder G : ℝ) ≤ C * (n : ℝ) ^ (2 / 3 : ℝ)) :=
  erdos745_critical

#print axioms erdos_745
-- 'Erdos745.erdos_745' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos745
