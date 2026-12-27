import Mathlib

namespace Erdos581

/-
# Erdős Problem 581

Let $f(m)$ be the maximal $k$ such that a triangle-free graph on $m$ edges must contain a bipartite
graph with $k$ edges. Determine $f(m)$.

This was resolved by Alon: `erdos_581` proves $\frac{m}{2} + c_1 m^{4/5} \leq f(m) \leq \frac{m}{2}
+ c_2 m^{4/5}$ for all $m$, with explicit constants $c_1, c_2 > 0$.

Formalised in `plby/lean-proofs` (`src/latest/ErdosProblems/Erdos581.lean`), with Codex and GPT-5.6
Sol as formal authors; the 13 modules forming its import closure are flattened here in dependency
order, with the upstream trust-base print lines and trailing `alias` removed. No mathematical
content is changed.
-/
universe u v

/-! ### Upstream module `ErdosProblems/Erdos581/Basic.lean` -/

section
/-!
# Erdős Problem 581: exact extremal definitions

This file fixes the literal finite-graph meaning of the function in Problem 581
and records the equivalence between bipartite subgraphs and cuts.
-/

open _root_.Finset _root_.Set
open scoped _root_.ENNReal

section

/-- `Guarantees m k` says that every finite triangle-free simple graph with
exactly `m` edges contains a bipartite subgraph with at least `k` edges. -/
def Guarantees (m k : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.CliqueFree 3 → G.edgeSet.ncard = m →
      ∃ H : SimpleGraph V,
        H ≤ G ∧ H.IsBipartite ∧ k ≤ H.edgeSet.ncard

/-- The exact extremal function in Erdős Problem 581. -/
noncomputable def f (m : ℕ) : ℕ :=
  open scoped Classical in
  Nat.findGreatest (Guarantees m) m

lemma ncard_edgeSet_completeBipartiteGraph (a b : ℕ) :
    (completeBipartiteGraph (Fin a) (Fin b)).edgeSet.ncard = a * b := by
  rw [← Nat.cast_inj (R := ℕ∞)]
  rw [Set.Finite.cast_ncard_eq (Set.toFinite _)]
  simp [SimpleGraph.encard_edgeSet_completeBipartiteGraph]

lemma isBipartite_cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (hG : G.IsBipartite) : G.CliqueFree 3 :=
  hG.cliqueFree (by omega)

lemma completeBipartiteGraph_isBipartite (a b : ℕ) :
    (completeBipartiteGraph (Fin a) (Fin b)).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) ?_⟩
  rintro (u | u) (v | v) huv <;> simp_all

lemma guarantees_le_edges {m k : ℕ} (h : Guarantees m k) : k ≤ m := by
  let G := completeBipartiteGraph (Fin 1) (Fin m)
  have hbip : G.IsBipartite := by
    simpa [G] using completeBipartiteGraph_isBipartite 1 m
  obtain ⟨H, hHG, -, hk⟩ := h (Fin 1 ⊕ Fin m) G (isBipartite_cliqueFree_three hbip) (by
    simpa [G] using ncard_edgeSet_completeBipartiteGraph 1 m)
  have hsub : H.edgeSet ⊆ G.edgeSet := SimpleGraph.edgeSet_mono hHG
  have hcard : H.edgeSet.ncard ≤ m := by
    simpa [G, ncard_edgeSet_completeBipartiteGraph] using Set.ncard_le_ncard hsub
  exact hk.trans hcard

lemma guarantees_zero (m : ℕ) : Guarantees m 0 := by
  intro V _ G _ _
  refine ⟨⊥, bot_le, ?_, by simp⟩
  exact ⟨SimpleGraph.Coloring.mk (fun _ ↦ 0) (by simp)⟩

lemma le_f_of_guarantees {m k : ℕ} (h : Guarantees m k) : k ≤ f m := by
  classical
  unfold f
  exact Nat.le_findGreatest (guarantees_le_edges h) h

lemma f_spec (m : ℕ) : Guarantees m (f m) := by
  classical
  unfold f
  exact Nat.findGreatest_spec (Nat.zero_le m) (guarantees_zero m)

lemma f_le (m : ℕ) : f m ≤ m := by
  exact guarantees_le_edges (f_spec m)

/-- The spanning subgraph of `G` consisting of the edges crossing `s`. -/
def cutGraph {V : Type*} (G : SimpleGraph V) (s : Set V) : SimpleGraph V :=
  G.between s sᶜ

lemma cutGraph_le {V : Type*} (G : SimpleGraph V) (s : Set V) :
    cutGraph G s ≤ G :=
  SimpleGraph.between_le

lemma cutGraph_isBipartite {V : Type*} (G : SimpleGraph V) (s : Set V) :
    (cutGraph G s).IsBipartite := by
  exact G.between_isBipartite disjoint_compl_right

@[simp] lemma cutGraph_adj {V : Type*} (G : SimpleGraph V) (s : Set V) (u v : V) :
    (cutGraph G s).Adj u v ↔ G.Adj u v ∧ ((u ∈ s) ≠ (v ∈ s)) := by
  rw [cutGraph, SimpleGraph.between_adj]
  simp only [Set.mem_compl_iff]
  tauto

/-- Every bipartite subgraph of `G` is contained in one of the spanning cut
graphs of `G`. -/
lemma bipartite_le_cutGraph {V : Type*} {G H : SimpleGraph V}
    (hHG : H ≤ G) (hH : H.IsBipartite) :
    ∃ s : Set V, H ≤ cutGraph G s := by
  obtain ⟨s, t, hst⟩ := hH.exists_isBipartiteWith
  refine ⟨s, fun u v huv ↦ ?_⟩
  rw [cutGraph_adj]
  refine ⟨hHG huv, ?_⟩
  obtain huv' | huv' := hst.mem_of_adj huv
  · exact fun heq ↦ (hst.disjoint.subset_compl_left huv'.2) (heq.mp huv'.1)
  · exact fun heq ↦ (hst.disjoint.subset_compl_left huv'.1) (heq.mpr huv'.2)

/-- Cardinal form of `bipartite_le_cutGraph`. -/
lemma ncard_le_cutGraph_of_bipartite {V : Type*} [Finite V]
    {G H : SimpleGraph V} (hHG : H ≤ G) (hH : H.IsBipartite) :
    ∃ s : Set V, H.edgeSet.ncard ≤ (cutGraph G s).edgeSet.ncard := by
  obtain ⟨s, hs⟩ := bipartite_le_cutGraph hHG hH
  exact ⟨s, Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hs)⟩

/-- A real lower bound for the size of a cut gives the same lower bound for a
bipartite subgraph. -/
lemma exists_bipartite_of_exists_cut {V : Type*} [Finite V]
    (G : SimpleGraph V) (x : ℝ)
    (h : ∃ s : Set V, x ≤ ((cutGraph G s).edgeSet.ncard : ℝ)) :
    ∃ H : SimpleGraph V,
      H ≤ G ∧ H.IsBipartite ∧ x ≤ (H.edgeSet.ncard : ℝ) := by
  obtain ⟨s, hs⟩ := h
  exact ⟨cutGraph G s, cutGraph_le G s, cutGraph_isBipartite G s, hs⟩

end

end

/-! ### Upstream module `ErdosProblems/Erdos581/StableNumerics.lean` -/

section
/-!
# Numerical lemmas for the stable-vertex cut argument
-/

open _root_.Finset

section

/-- The mass of the middle layer of `2*r` independent fair bits. -/
noncomputable def centralProb (r : ℕ) : ℝ :=
  (Nat.centralBinom r : ℝ) / (4 : ℝ) ^ r

@[simp] lemma centralProb_zero : centralProb 0 = 1 := by
  simp [centralProb, Nat.centralBinom_zero]

lemma centralProb_pos (r : ℕ) : 0 < centralProb r := by
  unfold centralProb
  apply div_pos
  · exact_mod_cast Nat.centralBinom_pos r
  · positivity

lemma centralProb_succ (r : ℕ) :
    centralProb (r + 1) = centralProb r * (2 * (r : ℝ) + 1) / (2 * (r : ℝ) + 2) := by
  have hrec : ((r + 1 : ℕ) : ℝ) * (Nat.centralBinom (r + 1) : ℝ) =
      (2 * (2 * r + 1) * Nat.centralBinom r : ℕ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ r
  rw [centralProb, centralProb, pow_succ]
  norm_num at hrec ⊢
  field_simp
  nlinarith

lemma centralProb_le_half {r : ℕ} (hr : 1 ≤ r) : centralProb r ≤ 1 / 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  induction k with
  | zero => norm_num [centralProb, Nat.centralBinom]
  | succ k ih =>
      rw [show 1 + (k + 1) = (1 + k) + 1 by omega, centralProb_succ]
      have hp := centralProb_pos (1 + k)
      have hratio : (2 * ((1 + k : ℕ) : ℝ) + 1) /
          (2 * ((1 + k : ℕ) : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        norm_num
      calc
        centralProb (1 + k) * (2 * ((1 + k : ℕ) : ℝ) + 1) /
              (2 * ((1 + k : ℕ) : ℝ) + 2)
            = centralProb (1 + k) *
                ((2 * ((1 + k : ℕ) : ℝ) + 1) /
                  (2 * ((1 + k : ℕ) : ℝ) + 2)) := by ring
        _ ≤ centralProb (1 + k) * 1 := by gcongr
        _ ≤ 1 / 2 := by simpa [Nat.add_comm] using ih

private lemma centralProb_sq_lower : ∀ r : ℕ, 1 ≤ r →
    1 ≤ 4 * (r : ℝ) * (centralProb r) ^ 2 := by
  intro r hr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  induction k with
  | zero => norm_num [centralProb, Nat.centralBinom]
  | succ k ih =>
      let r : ℕ := 1 + k
      have hrpos : (0 : ℝ) < r := by positivity
      have hden : (0 : ℝ) < 2 * r + 2 := by positivity
      have hpoly : 4 * (r : ℝ) * (r + 1) ≤ (2 * r + 1) ^ 2 := by
        nlinarith
      have hratio : 1 ≤ ((r + 1 : ℕ) : ℝ) / r *
          ((2 * (r : ℝ) + 1) / (2 * (r : ℝ) + 2)) ^ 2 := by
        field_simp
        push_cast at hpoly ⊢
        nlinarith
      have ih' : 1 ≤ 4 * (r : ℝ) * centralProb r ^ 2 := by
        simpa [r, Nat.add_comm] using ih (by omega)
      have hnonneg : 0 ≤ 4 * (r : ℝ) * centralProb r ^ 2 := by positivity
      rw [show 1 + (k + 1) = r + 1 by dsimp [r]; omega, centralProb_succ]
      have hid :
          4 * (((r + 1 : ℕ) : ℝ)) *
              (centralProb r * (2 * (r : ℝ) + 1) / (2 * (r : ℝ) + 2)) ^ 2 =
            (4 * (r : ℝ) * centralProb r ^ 2) *
              ((((r + 1 : ℕ) : ℝ) / r) *
                ((2 * (r : ℝ) + 1) / (2 * (r : ℝ) + 2)) ^ 2) := by
        field_simp
      rw [hid]
      exact one_le_mul_of_one_le_of_one_le ih' hratio

/-- Elementary middle-binomial lower bound, with deliberately loose constant. -/
theorem one_div_two_sqrt_le_centralProb {r : ℕ} (hr : 1 ≤ r) :
    1 / (2 * Real.sqrt r) ≤ centralProb r := by
  have hspos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hr)
  have hsquare : (Real.sqrt (r : ℝ)) ^ 2 = r := by
    rw [sq, Real.mul_self_sqrt]
    positivity
  have hcp := centralProb_pos r
  have hsq := centralProb_sq_lower r hr
  have hrewrite :
      (2 * Real.sqrt (r : ℝ) * centralProb r) ^ 2 =
        4 * (r : ℝ) * centralProb r ^ 2 := by
    rw [mul_pow, mul_pow, hsquare]
    ring
  rw [← hrewrite] at hsq
  have hone : 1 ≤ 2 * Real.sqrt (r : ℝ) * centralProb r := by
    have hnonneg : 0 ≤ 2 * Real.sqrt (r : ℝ) * centralProb r := by positivity
    nlinarith
  rw [div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt (r : ℝ))]
  simpa [mul_comm, mul_left_comm, mul_assoc] using hone

/-- The pivotal probability attached to a vertex of degree `d`. -/
noncomputable def degreeInfluence (d : ℕ) : ℝ :=
  centralProb (d / 2)

lemma degreeInfluence_pos {d : ℕ} (_hd : 1 ≤ d) : 0 < degreeInfluence d := by
  exact centralProb_pos _

lemma degreeInfluence_le_half {d : ℕ} (hd : 2 ≤ d) : degreeInfluence d ≤ 1 / 2 := by
  apply centralProb_le_half
  omega

/-- The form used after incidence double counting. -/
lemma sqrt_degree_le_two_mul_degreeInfluence {d : ℕ} (hd : 1 ≤ d) :
    Real.sqrt d ≤ 2 * d * degreeInfluence d := by
  by_cases h1 : d = 1
  · subst d
    norm_num [degreeInfluence, centralProb, Nat.centralBinom]
  · have hr : 1 ≤ d / 2 := by omega
    have hmid := one_div_two_sqrt_le_centralProb hr
    have hrd : (d / 2 : ℕ) ≤ d := Nat.div_le_self _ _
    have hsqrt_le : Real.sqrt (d / 2 : ℕ) ≤ Real.sqrt d := by
      exact Real.sqrt_le_sqrt (by exact_mod_cast hrd)
    have hsqrtd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
    have hsqrtr : 0 < Real.sqrt ((d / 2 : ℕ) : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hr)
    have hweak : 1 / (2 * Real.sqrt (d : ℝ)) ≤ degreeInfluence d := by
      have hden : 2 * Real.sqrt ((d / 2 : ℕ) : ℝ) ≤ 2 * Real.sqrt (d : ℝ) := by
        gcongr
      have hinv : 1 / (2 * Real.sqrt (d : ℝ)) ≤
          1 / (2 * Real.sqrt ((d / 2 : ℕ) : ℝ)) := by
        exact one_div_le_one_div_of_le (by positivity) hden
      exact hinv.trans (by simpa [degreeInfluence] using hmid)
    rw [div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt (d : ℝ))] at hweak
    have hsquare : (Real.sqrt (d : ℝ)) ^ 2 = d := by
      rw [sq, Real.mul_self_sqrt]
      positivity
    nlinarith

end

end

/-! ### Upstream module `ErdosProblems/Erdos581/StableCut.lean` -/

section
/-!
# The stable/active recoloring lemma

The proof is expressed as finite averaging.  There is no measure-theoretic or
asymptotic input in this file.
-/

open _root_.Finset _root_.Set
open scoped BigOperators

section

section LocalProbabilities

variable {α : Type*} [Fintype α]

private def stableSame (A : Finset α) : Prop :=
  Fintype.card α + 1 < 2 * A.card

private def stableDifferent (A : Finset α) : Prop :=
  Fintype.card α + 1 < 2 * (A.card + 1)

private instance (A : Finset α) : Decidable (stableSame A) := by
  unfold stableSame
  infer_instance

private instance (A : Finset α) : Decidable (stableDifferent A) := by
  unfold stableDifferent
  infer_instance

private noncomputable def sameStableProb : ℝ :=
  𝔼 A : Finset α, if stableSame A then 1 else 0

private noncomputable def differentStableProb : ℝ :=
  𝔼 A : Finset α, if stableDifferent A then 1 else 0

private lemma expect_indicator (P : Finset α → Prop) [DecidablePred P] :
    (𝔼 A : Finset α, if P A then (1 : ℝ) else 0) =
      ((univ.filter P).card : ℝ) / Fintype.card (Finset α) := by
  rw [Fintype.expect_eq_sum_div_card]
  congr 1
  simp

private lemma expect_card_eq (r : ℕ) :
    (𝔼 A : Finset α, if A.card = r then (1 : ℝ) else 0) =
      ((Fintype.card α).choose r : ℝ) / (2 : ℝ) ^ Fintype.card α := by
  classical
  rw [expect_indicator]
  rw [univ_filter_card_eq, card_powersetCard, card_univ, Fintype.card_finset]
  norm_cast

private lemma stable_indicator_sub (A : Finset α) :
    (if stableDifferent A then (1 : ℝ) else 0) -
        (if stableSame A then 1 else 0) =
      if A.card = (Fintype.card α + 1) / 2 then 1 else 0 := by
  have hcard := A.card_le_univ
  by_cases hd : stableDifferent A <;> by_cases hs : stableSame A
    <;> simp [hd, hs]
    <;> unfold stableDifferent at hd
    <;> unfold stableSame at hs
    <;> omega

private lemma choose_odd_middle (r : ℕ) :
    2 * (2 * r + 1).choose (r + 1) = Nat.centralBinom (r + 1) := by
  rw [Nat.centralBinom_eq_two_mul_choose]
  have hsym : (2 * r + 1).choose r = (2 * r + 1).choose (r + 1) := by
    exact (Nat.choose_symm_half r).symm
  calc
    2 * (2 * r + 1).choose (r + 1) =
        (2 * r + 1).choose r + (2 * r + 1).choose (r + 1) := by omega
    _ = ((2 * r + 1) + 1).choose (r + 1) :=
      (Nat.choose_succ_succ' (2 * r + 1) r).symm
    _ = (2 * (r + 1)).choose (r + 1) := by
      congr 1

private lemma pivotal_probability :
    differentStableProb (α := α) - sameStableProb (α := α) =
      degreeInfluence (Fintype.card α + 1) := by
  rw [differentStableProb, sameStableProb, ← Finset.expect_sub_distrib]
  simp_rw [stable_indicator_sub]
  rw [expect_card_eq]
  obtain ⟨r, hn | hn⟩ := Nat.even_or_odd' (Fintype.card α)
  · rw [hn]
    rw [show (2 * r + 1) / 2 = r by omega]
    rw [degreeInfluence, show (2 * r + 1) / 2 = r by omega,
      centralProb, Nat.centralBinom_eq_two_mul_choose]
    congr 1
    norm_num [pow_mul]
  · rw [hn]
    rw [show (2 * r + 1 + 1) / 2 = r + 1 by omega]
    rw [degreeInfluence, show (2 * r + 1 + 1) / 2 = r + 1 by omega,
      centralProb]
    have hchoose := choose_odd_middle r
    have hchooseR : (Nat.centralBinom (r + 1) : ℝ) =
        2 * ((2 * r + 1).choose (r + 1) : ℝ) := by
      exact_mod_cast hchoose.symm
    rw [hchooseR]
    norm_num [pow_succ, pow_mul]
    ring

private lemma differentStableProb_nonneg :
    0 ≤ differentStableProb (α := α) := by
  unfold differentStableProb
  rw [Fintype.expect_eq_sum_div_card]
  apply div_nonneg
  · exact sum_nonneg fun A _ ↦ by split_ifs <;> norm_num
  · positivity

private lemma sameStableProb_nonneg :
    0 ≤ sameStableProb (α := α) := by
  unfold sameStableProb
  rw [Fintype.expect_eq_sum_div_card]
  apply div_nonneg
  · exact sum_nonneg fun A _ ↦ by split_ifs <;> norm_num
  · positivity

private lemma differentStableProb_le_one :
    differentStableProb (α := α) ≤ 1 := by
  unfold differentStableProb
  rw [Fintype.expect_eq_sum_div_card]
  rw [div_le_one (by positivity : (0 : ℝ) < Fintype.card (Finset α))]
  have hle : (∑ A : Finset α, if stableDifferent A then (1 : ℝ) else 0) ≤
      ∑ _A : Finset α, (1 : ℝ) := by
    gcongr with A
    split_ifs <;> norm_num
  simpa using hle

private lemma differentStableProb_ge_half :
    (1 : ℝ) / 2 ≤ differentStableProb (α := α) := by
  classical
  let e : Finset α ≃ Finset α :=
    { toFun := (·ᶜ)
      invFun := (·ᶜ)
      left_inv := compl_compl
      right_inv := compl_compl }
  let I : Finset α → ℝ := fun A ↦ if stableDifferent A then 1 else 0
  have hcomp : (𝔼 A : Finset α, I (Aᶜ)) = 𝔼 A : Finset α, I A := by
    exact Fintype.expect_equiv e (fun A ↦ I (Aᶜ)) I (fun _ ↦ rfl)
  have hpoint : ∀ A : Finset α, (1 : ℝ) ≤ I A + I (Aᶜ) := by
    intro A
    have hcard := A.card_le_univ
    have hc : (Aᶜ).card = Fintype.card α - A.card := Finset.card_compl A
    have hstable : stableDifferent A ∨ stableDifferent (Aᶜ) := by
      unfold stableDifferent
      rw [hc]
      omega
    change (1 : ℝ) ≤
      (if stableDifferent A then 1 else 0) +
        (if stableDifferent (Aᶜ) then 1 else 0)
    rcases hstable with h | h
    · simp only [h, if_true]
      split_ifs <;> norm_num
    · simp only [h, if_true]
      split_ifs <;> norm_num
  have havg : Finset.expect univ (fun _A : Finset α ↦ (1 : ℝ)) ≤
      Finset.expect univ (fun A : Finset α ↦ I A + I (Aᶜ)) := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
    apply div_le_div_of_nonneg_right
    · exact sum_le_sum fun A _ ↦ hpoint A
    · positivity
  rw [Fintype.expect_const, Finset.expect_add_distrib, hcomp] at havg
  simpa [differentStableProb, I] using (show (1 : ℝ) / 2 ≤
      𝔼 A : Finset α, I A by linarith)

/-- The local product gain used at the two ends of an edge. -/
private lemma local_product_gain {β : Type*} [Fintype β] :
    (1 : ℝ) / 4 *
        (differentStableProb (α := α) * differentStableProb (α := β) -
          sameStableProb (α := α) * sameStableProb (α := β)) ≥
      (degreeInfluence (Fintype.card α + 1) +
          degreeInfluence (Fintype.card β + 1)) / 16 := by
  let ca := degreeInfluence (Fintype.card α + 1)
  let cb := degreeInfluence (Fintype.card β + 1)
  have ha := pivotal_probability (α := α)
  have hb := pivotal_probability (α := β)
  have hpa := differentStableProb_ge_half (α := α)
  have hpb := differentStableProb_ge_half (α := β)
  by_cases hα : IsEmpty α
  · let : IsEmpty α := hα
    have hcardα : Fintype.card α = 0 := Fintype.card_eq_zero
    have hca_one : ca = 1 := by
      simp [ca, degreeInfluence, centralProb]
    have hsameα := sameStableProb_nonneg (α := α)
    have hdiffα := differentStableProb_le_one (α := α)
    have hsameβ := sameStableProb_nonneg (α := β)
    have hdiffβ := differentStableProb_le_one (α := β)
    have hcb_le : cb ≤ 1 := by
      dsimp [cb] at *
      linarith
    dsimp [ca, cb] at *
    nlinarith
  · have hcardα : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr (not_isEmpty_iff.mp hα)
    by_cases hβ : IsEmpty β
    · let : IsEmpty β := hβ
      have hcardβ : Fintype.card β = 0 := Fintype.card_eq_zero
      have hcb_one : cb = 1 := by
        simp [cb, degreeInfluence, centralProb]
      have hsameα := sameStableProb_nonneg (α := α)
      have hdiffα := differentStableProb_le_one (α := α)
      have hsameβ := sameStableProb_nonneg (α := β)
      have hdiffβ := differentStableProb_le_one (α := β)
      have hca_le : ca ≤ 1 := by
        dsimp [ca]
        linarith
      dsimp [ca, cb] at *
      nlinarith
    · have hcardβ : 1 ≤ Fintype.card β := Fintype.card_pos_iff.mpr (not_isEmpty_iff.mp hβ)
      have hca : ca ≤ 1 / 2 := by
        apply degreeInfluence_le_half
        omega
      have hcb : cb ≤ 1 / 2 := by
        apply degreeInfluence_le_half
        omega
      have hprod : ca * cb ≤ (ca + cb) / 4 := by
        have hcap := degreeInfluence_pos (d := Fintype.card α + 1) (by omega)
        have hcbp := degreeInfluence_pos (d := Fintype.card β + 1) (by omega)
        nlinarith
      have hca0 := degreeInfluence_pos (d := Fintype.card α + 1) (by omega)
      have hcb0 := degreeInfluence_pos (d := Fintype.card β + 1) (by omega)
      have hleft : (1 : ℝ) / 2 * cb ≤ differentStableProb (α := α) * cb := by
        exact mul_le_mul_of_nonneg_right hpa hcb0.le
      have hright : (1 : ℝ) / 2 * ca ≤ differentStableProb (α := β) * ca := by
        exact mul_le_mul_of_nonneg_right hpb hca0.le
      dsimp [ca, cb] at *
      nlinarith

section IndependentRestrictions

variable {V : Type*} [Fintype V] [DecidableEq V]

private def coloringSplitEquiv (s t : Finset V) (hst : Disjoint s t) :
    (V → Bool) ≃
      (s → Bool) × (t → Bool) × ({x : V // x ∉ s ∧ x ∉ t} → Bool) where
  toFun σ := (fun x ↦ σ x, fun x ↦ σ x, fun x ↦ σ x)
  invFun p x := if hs : x ∈ s then p.1 ⟨x, hs⟩
    else if ht : x ∈ t then p.2.1 ⟨x, ht⟩ else p.2.2 ⟨x, hs, ht⟩
  left_inv σ := by
    funext x
    by_cases hs : x ∈ s <;> simp [hs]
  right_inv p := by
    apply Prod.ext
    · funext x
      simp [x.property]
    · apply Prod.ext
      · funext x
        have hns : (x : V) ∉ s := by
          intro hs
          exact Finset.disjoint_left.mp hst hs x.property
        simp [hns, x.property]
      · funext x
        simp [x.property.1, x.property.2]

/-- Uniform Boolean colorings have independent restrictions to disjoint
finite vertex sets. -/
private lemma expect_restrictions_mul (s t : Finset V) (hst : Disjoint s t)
    (f : (s → Bool) → ℝ) (g : (t → Bool) → ℝ) :
    (𝔼 σ : V → Bool, f (fun x ↦ σ x) * g (fun x ↦ σ x)) =
      (𝔼 a : s → Bool, f a) * (𝔼 b : t → Bool, g b) := by
  let R := {x : V // x ∉ s ∧ x ∉ t}
  let e := coloringSplitEquiv s t hst
  rw [Fintype.expect_equiv e
    (fun σ : V → Bool ↦ f (fun x ↦ σ x) * g (fun x ↦ σ x))
    (fun p : (s → Bool) × (t → Bool) × (R → Bool) ↦ f p.1 * g p.2.1)
    (fun _ ↦ rfl)]
  calc
    (𝔼 p : (s → Bool) × (t → Bool) × (R → Bool), f p.1 * g p.2.1) =
        𝔼 a : s → Bool, 𝔼 q : (t → Bool) × (R → Bool), f a * g q.1 := by
          simpa only [univ_product_univ] using
            (Finset.expect_product (univ : Finset (s → Bool))
              (univ : Finset ((t → Bool) × (R → Bool)))
              (fun p ↦ f p.1 * g p.2.1))
    _ = 𝔼 a : s → Bool, 𝔼 b : t → Bool, f a * g b := by
      congr 1
      funext a
      calc
        (𝔼 q : (t → Bool) × (R → Bool), f a * g q.1) =
            𝔼 b : t → Bool, 𝔼 _r : R → Bool, f a * g b := by
              simpa only [univ_product_univ] using
                (Finset.expect_product (univ : Finset (t → Bool))
                  (univ : Finset (R → Bool)) (fun q ↦ f a * g q.1))
        _ = 𝔼 b : t → Bool, f a * g b := by simp
    _ = (𝔼 a : s → Bool, f a) * (𝔼 b : t → Bool, g b) :=
      (Fintype.expect_mul_expect f g).symm

end IndependentRestrictions

section PointedColorings

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- A coloring of a pointed finite type is its color at the point together
with the set of all other points having the opposite color. -/
private def relativeColoringEquiv (u : U) :
    (U → Bool) ≃ Bool × Finset {x : U // x ≠ u} where
  toFun σ := (σ u,
    (univ : Finset {x : U // x ≠ u}).filter
      (fun x : {x : U // x ≠ u} ↦ σ x.1 ≠ σ u))
  invFun p x := if h : x = u then p.1
    else if (⟨x, h⟩ : {x : U // x ≠ u}) ∈ p.2 then !p.1 else p.1
  left_inv σ := by
    funext x
    by_cases hxu : x = u
    · simp [hxu]
    · by_cases hx : σ x = σ u
      · simp [hxu, hx]
      · simp only [hxu, ↓reduceDIte]
        have hmem : (⟨x, hxu⟩ : {x : U // x ≠ u}) ∈
            (univ : Finset {x : U // x ≠ u}).filter
              (fun y : {x : U // x ≠ u} ↦ σ y.1 ≠ σ u) := by
          simp [hx]
        rw [if_pos hmem]
        cases h1 : σ x <;> cases h2 : σ u <;> simp_all
  right_inv p := by
    apply Prod.ext
    · simp
    · ext x
      by_cases hx : x ∈ p.2
      · have hne : (x : U) ≠ u := x.property
        simp [hne, hx]
      · have hne : (x : U) ≠ u := x.property
        simp [hne, hx]

/-- Fixing the color at the distinguished point costs exactly a factor of
two and is independent of any predicate of the relative-color finset. -/
private lemma relative_fixed_expect (u : U) (c : Bool)
    (P : Finset {x : U // x ≠ u} → Prop) [DecidablePred P] :
    (𝔼 σ : U → Bool,
        if σ u = c ∧ P (relativeColoringEquiv u σ).2 then (1 : ℝ) else 0) =
      (1 : ℝ) / 2 * (𝔼 A : Finset {x : U // x ≠ u}, if P A then 1 else 0) := by
  let e := relativeColoringEquiv u
  rw [Fintype.expect_equiv e
    (fun σ : U → Bool ↦
      if σ u = c ∧ P (relativeColoringEquiv u σ).2 then (1 : ℝ) else 0)
    (fun p : Bool × Finset {x : U // x ≠ u} ↦
      if p.1 = c ∧ P p.2 then (1 : ℝ) else 0)
    (fun _ ↦ rfl)]
  rw [show (𝔼 p : Bool × Finset {x : U // x ≠ u},
      if p.1 = c ∧ P p.2 then (1 : ℝ) else 0) =
        𝔼 b : Bool, 𝔼 A : Finset {x : U // x ≠ u},
          if b = c ∧ P A then (1 : ℝ) else 0 by
    simpa only [univ_product_univ] using
      (Finset.expect_product (univ : Finset Bool)
        (univ : Finset (Finset {x : U // x ≠ u}))
        (fun p ↦ if p.1 = c ∧ P p.2 then (1 : ℝ) else 0))]
  rw [Fintype.expect_eq_sum_div_card]
  cases c <;> simp [Fintype.expect_eq_sum_div_card]
    <;> ring

end PointedColorings

section GraphBlocks

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The endpoint block for the oriented edge `u-v`: the endpoint `u` and all
its neighbors except `v`. -/
private def edgeBlock (u v : V) : Finset V :=
  insert u (G.neighborFinset u \ {v})

private def edgePoint (u v : V) : edgeBlock G u v :=
  ⟨u, mem_insert_self _ _⟩

private lemma card_edgeBlock {u v : V} (huv : G.Adj u v) :
    #(edgeBlock G u v) = G.degree u := by
  rw [edgeBlock, card_insert_of_notMem]
  · rw [card_sdiff_of_subset]
    · have hdeg : 0 < G.degree u := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
      rw [Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree]
      omega
    · simpa [SimpleGraph.mem_neighborFinset] using huv
  · simp [SimpleGraph.mem_neighborFinset]

private lemma card_other_edgeBlock {u v : V} (huv : G.Adj u v) :
    Fintype.card {x : edgeBlock G u v // x ≠ edgePoint G u v} + 1 =
      G.degree u := by
  have hcompl := Fintype.card_subtype_compl
    (fun x : edgeBlock G u v ↦ x = edgePoint G u v)
  have hpos : 0 < Fintype.card (edgeBlock G u v) :=
    Fintype.card_pos_iff.mpr ⟨edgePoint G u v⟩
  have hpoint : Fintype.card
      {x : edgeBlock G u v // x = edgePoint G u v} = 1 := by simp
  rw [hpoint] at hcompl
  change Fintype.card
      {x : edgeBlock G u v // ¬x = edgePoint G u v} + 1 = G.degree u
  rw [hcompl, Fintype.card_coe, card_edgeBlock G huv]
  have hdeg : 0 < G.degree u := by
    rw [← card_edgeBlock G huv]
    exact card_pos.mpr ⟨u, mem_insert_self _ _⟩
  omega

private lemma edgeBlock_disjoint {u v : V} (huv : G.Adj u v)
    (htri : G.CliqueFree 3) :
    Disjoint (edgeBlock G u v) (edgeBlock G v u) := by
  rw [Finset.disjoint_left]
  intro x hxu hxv
  simp only [edgeBlock, Finset.mem_insert, Finset.mem_sdiff,
    SimpleGraph.mem_neighborFinset, Finset.mem_singleton] at hxu hxv
  rcases hxu with rfl | ⟨hux, hne_v⟩
  · rcases hxv with huv' | ⟨hvu, hne_u⟩
    · exact huv.ne huv'
    · exact hne_u rfl
  · rcases hxv with rfl | ⟨hvx, hne_u⟩
    · exact hne_v rfl
    · exact htri {u, v, x} (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨huv, hux, hvx⟩)

private lemma card_relative_edgeBlock {u v : V} (_huv : G.Adj u v)
    (σ : V → Bool) :
    #((relativeColoringEquiv (edgePoint G u v)
        (fun x : edgeBlock G u v ↦ σ x)).2) =
      #((G.neighborFinset u \ {v}).filter fun x ↦ σ x ≠ σ u) := by
  let A := (relativeColoringEquiv (edgePoint G u v)
    (fun x : edgeBlock G u v ↦ σ x)).2
  let B := (G.neighborFinset u \ {v}).filter fun x ↦ σ x ≠ σ u
  apply Finset.card_bij (fun x _ ↦ (x.1.1 : V))
  · intro x hx
    have hxcolor : σ x.1.1 ≠ σ u := by
      simpa [A, relativeColoringEquiv, edgePoint] using
        (Finset.mem_filter.mp hx).2
    have hxbase : x.1.1 ∈ G.neighborFinset u \ {v} := by
      rcases Finset.mem_insert.mp x.1.2 with hxu | hxu
      · exfalso
        apply x.2
        apply Subtype.ext
        exact hxu
      · exact hxu
    exact Finset.mem_filter.mpr ⟨hxbase, hxcolor⟩
  · intro x₁ _ x₂ _ h
    apply Subtype.ext
    apply Subtype.ext
    exact h
  · intro b hb
    have hbbase := (Finset.mem_filter.mp hb).1
    have hbcolor := (Finset.mem_filter.mp hb).2
    have hbparts := Finset.mem_sdiff.mp hbbase
    have hbAdj : G.Adj u b := (G.mem_neighborFinset u b).mp hbparts.1
    let xb : edgeBlock G u v := ⟨b, Finset.mem_insert_of_mem hbbase⟩
    have hxb : xb ≠ edgePoint G u v := by
      intro h
      have hbu : b = u := by simpa [xb, edgePoint] using congrArg Subtype.val h
      exact hbAdj.ne hbu.symm
    refine ⟨⟨xb, hxb⟩, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa [A, relativeColoringEquiv, xb, edgePoint] using hbcolor⟩

/-- A vertex is stable when strictly more than half of its incident edges
cross the initial coloring. -/
private def vertexStable (σ : V → Bool) (u : V) : Prop :=
  G.degree u < 2 * #((G.neighborFinset u).filter fun x ↦ σ x ≠ σ u)

private def blockStableSame (u v : V) (a : edgeBlock G u v → Bool) : Prop :=
  stableSame ((relativeColoringEquiv (edgePoint G u v) a).2)

private def blockStableDifferent (u v : V) (a : edgeBlock G u v → Bool) : Prop :=
  stableDifferent ((relativeColoringEquiv (edgePoint G u v) a).2)

private instance (σ : V → Bool) (u : V) : Decidable (vertexStable G σ u) := by
  unfold vertexStable
  infer_instance

private instance (u v : V) (a : edgeBlock G u v → Bool) :
    Decidable (blockStableSame G u v a) := by
  unfold blockStableSame
  infer_instance

private instance (u v : V) (a : edgeBlock G u v → Bool) :
    Decidable (blockStableDifferent G u v a) := by
  unfold blockStableDifferent
  infer_instance

private lemma vertexStable_iff_block_same {u v : V} (huv : G.Adj u v)
    (σ : V → Bool) (hsame : σ u = σ v) :
    vertexStable G σ u ↔
      blockStableSame G u v (fun x : edgeBlock G u v ↦ σ x) := by
  have hv : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
  have hcount :
      #((G.neighborFinset u).filter fun x ↦ σ x ≠ σ u) =
        #((G.neighborFinset u \ {v}).filter fun x ↦ σ x ≠ σ u) := by
    rw [Finset.sdiff_singleton_eq_erase]
    conv_lhs => rw [← Finset.insert_erase hv]
    rw [Finset.filter_insert]
    have hvnot : ¬σ v ≠ σ u := by simpa using hsame.symm
    rw [if_neg hvnot]
  unfold vertexStable blockStableSame stableSame
  rw [hcount, ← card_relative_edgeBlock G huv, card_other_edgeBlock G huv]

private lemma vertexStable_iff_block_different {u v : V} (huv : G.Adj u v)
    (σ : V → Bool) (hdiff : σ u ≠ σ v) :
    vertexStable G σ u ↔
      blockStableDifferent G u v (fun x : edgeBlock G u v ↦ σ x) := by
  have hv : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
  have hcount :
      #((G.neighborFinset u).filter fun x ↦ σ x ≠ σ u) =
        #((G.neighborFinset u \ {v}).filter fun x ↦ σ x ≠ σ u) + 1 := by
    rw [Finset.sdiff_singleton_eq_erase]
    conv_lhs => rw [← Finset.insert_erase hv]
    have hvcolor : σ v ≠ σ u := fun h ↦ hdiff h.symm
    rw [Finset.filter_insert, if_pos hvcolor]
    rw [Finset.card_insert_of_notMem (by
      intro hm
      exact (Finset.mem_erase.mp (Finset.mem_filter.mp hm).1).1 rfl)]
  unfold vertexStable blockStableDifferent stableDifferent
  rw [hcount, ← card_relative_edgeBlock G huv, card_other_edgeBlock G huv]

private lemma block_fixed_same_expect {u v : V} (c : Bool) :
    (𝔼 a : edgeBlock G u v → Bool,
      if a (edgePoint G u v) = c ∧ blockStableSame G u v a
        then (1 : ℝ) else 0) =
      (1 : ℝ) / 2 *
        sameStableProb
          (α := {x : edgeBlock G u v // x ≠ edgePoint G u v}) := by
  unfold blockStableSame sameStableProb
  exact relative_fixed_expect (edgePoint G u v) c
    (stableSame (α := {x : edgeBlock G u v // x ≠ edgePoint G u v}))

private lemma block_fixed_different_expect {u v : V} (c : Bool) :
    (𝔼 a : edgeBlock G u v → Bool,
      if a (edgePoint G u v) = c ∧ blockStableDifferent G u v a
        then (1 : ℝ) else 0) =
      (1 : ℝ) / 2 *
        differentStableProb
          (α := {x : edgeBlock G u v // x ≠ edgePoint G u v}) := by
  unfold blockStableDifferent differentStableProb
  exact relative_fixed_expect (edgePoint G u v) c
    (stableDifferent (α := {x : edgeBlock G u v // x ≠ edgePoint G u v}))

private lemma expect_both_stable_same {u v : V} (huv : G.Adj u v)
    (htri : G.CliqueFree 3) :
    (𝔼 σ : V → Bool,
      if vertexStable G σ u ∧ vertexStable G σ v ∧ σ u = σ v
        then (1 : ℝ) else 0) =
      sameStableProb
          (α := {x : edgeBlock G u v // x ≠ edgePoint G u v}) *
        sameStableProb
          (α := {x : edgeBlock G v u // x ≠ edgePoint G v u}) / 2 := by
  let U := edgeBlock G u v
  let W := edgeBlock G v u
  have hdisj : Disjoint U W := edgeBlock_disjoint G huv htri
  have hpoint : ∀ σ : V → Bool,
      (if vertexStable G σ u ∧ vertexStable G σ v ∧ σ u = σ v
        then (1 : ℝ) else 0) =
      ∑ c : Bool,
        (if σ u = c ∧ blockStableSame G u v (fun x : U ↦ σ x)
          then (1 : ℝ) else 0) *
        (if σ v = c ∧ blockStableSame G v u (fun x : W ↦ σ x)
          then (1 : ℝ) else 0) := by
    intro σ
    by_cases hs : σ u = σ v
    · have hu := vertexStable_iff_block_same G huv σ hs
      have hv := vertexStable_iff_block_same G huv.symm σ hs.symm
      by_cases hu' : blockStableSame G u v (fun x : U ↦ σ x) <;>
      by_cases hv' : blockStableSame G v u (fun x : W ↦ σ x) <;>
      cases hcu : σ u <;> cases hcv : σ v <;> simp_all <;> aesop
    · cases hcu : σ u <;> cases hcv : σ v <;> simp_all
  rw [show (𝔼 σ : V → Bool,
      if vertexStable G σ u ∧ vertexStable G σ v ∧ σ u = σ v
        then (1 : ℝ) else 0) =
      𝔼 σ : V → Bool, ∑ c : Bool,
        (if σ u = c ∧ blockStableSame G u v (fun x : U ↦ σ x)
          then (1 : ℝ) else 0) *
        (if σ v = c ∧ blockStableSame G v u (fun x : W ↦ σ x)
          then (1 : ℝ) else 0) by congr 1; funext σ; exact hpoint σ]
  rw [show (𝔼 σ : V → Bool, ∑ c : Bool,
      (if σ u = c ∧ blockStableSame G u v (fun x : U ↦ σ x)
        then (1 : ℝ) else 0) *
      (if σ v = c ∧ blockStableSame G v u (fun x : W ↦ σ x)
        then (1 : ℝ) else 0)) =
      ∑ c : Bool, 𝔼 σ : V → Bool,
        (if σ u = c ∧ blockStableSame G u v (fun x : U ↦ σ x)
          then (1 : ℝ) else 0) *
        (if σ v = c ∧ blockStableSame G v u (fun x : W ↦ σ x)
          then (1 : ℝ) else 0) by
    simpa using (Finset.expect_sum_comm (univ : Finset (V → Bool))
      (univ : Finset Bool) (fun σ c ↦
        (if σ u = c ∧ blockStableSame G u v (fun x : U ↦ σ x)
          then (1 : ℝ) else 0) *
        (if σ v = c ∧ blockStableSame G v u (fun x : W ↦ σ x)
          then (1 : ℝ) else 0)))]
  have hind (c : Bool) :
      (𝔼 σ : V → Bool,
        (if σ u = c ∧ blockStableSame G u v (fun x : U ↦ σ x)
          then (1 : ℝ) else 0) *
        (if σ v = c ∧ blockStableSame G v u (fun x : W ↦ σ x)
          then (1 : ℝ) else 0)) =
      (𝔼 a : U → Bool,
        if a (edgePoint G u v) = c ∧ blockStableSame G u v a
          then (1 : ℝ) else 0) *
      (𝔼 b : W → Bool,
        if b (edgePoint G v u) = c ∧ blockStableSame G v u b
          then (1 : ℝ) else 0) := by
    convert (expect_restrictions_mul U W hdisj
        (fun a : U → Bool ↦
          if a (edgePoint G u v) = c ∧ blockStableSame G u v a
            then (1 : ℝ) else 0)
        (fun b : W → Bool ↦
          if b (edgePoint G v u) = c ∧ blockStableSame G v u b
            then (1 : ℝ) else 0)) using 1
    rfl
  simp_rw [hind]
  dsimp only [U, W]
  simp_rw [block_fixed_same_expect]
  simp
  ring

private lemma expect_both_stable_different {u v : V} (huv : G.Adj u v)
    (htri : G.CliqueFree 3) :
    (𝔼 σ : V → Bool,
      if vertexStable G σ u ∧ vertexStable G σ v ∧ σ u ≠ σ v
        then (1 : ℝ) else 0) =
      differentStableProb
          (α := {x : edgeBlock G u v // x ≠ edgePoint G u v}) *
        differentStableProb
          (α := {x : edgeBlock G v u // x ≠ edgePoint G v u}) / 2 := by
  let U := edgeBlock G u v
  let W := edgeBlock G v u
  have hdisj : Disjoint U W := edgeBlock_disjoint G huv htri
  have hpoint : ∀ σ : V → Bool,
      (if vertexStable G σ u ∧ vertexStable G σ v ∧ σ u ≠ σ v
        then (1 : ℝ) else 0) =
      ∑ c : Bool,
        (if σ u = c ∧ blockStableDifferent G u v (fun x : U ↦ σ x)
          then (1 : ℝ) else 0) *
        (if σ v = !c ∧ blockStableDifferent G v u (fun x : W ↦ σ x)
          then (1 : ℝ) else 0) := by
    intro σ
    by_cases hd : σ u ≠ σ v
    · have hu := vertexStable_iff_block_different G huv σ hd
      have hv := vertexStable_iff_block_different G huv.symm σ
        (fun h ↦ hd h.symm)
      by_cases hu' : blockStableDifferent G u v (fun x : U ↦ σ x) <;>
      by_cases hv' : blockStableDifferent G v u (fun x : W ↦ σ x) <;>
      cases hcu : σ u <;> cases hcv : σ v <;> simp_all <;> aesop
    · cases hcu : σ u <;> cases hcv : σ v <;> simp_all
  rw [show (𝔼 σ : V → Bool,
      if vertexStable G σ u ∧ vertexStable G σ v ∧ σ u ≠ σ v
        then (1 : ℝ) else 0) =
      𝔼 σ : V → Bool, ∑ c : Bool,
        (if σ u = c ∧ blockStableDifferent G u v (fun x : U ↦ σ x)
          then (1 : ℝ) else 0) *
        (if σ v = !c ∧ blockStableDifferent G v u (fun x : W ↦ σ x)
          then (1 : ℝ) else 0) by congr 1; funext σ; exact hpoint σ]
  rw [show (𝔼 σ : V → Bool, ∑ c : Bool,
      (if σ u = c ∧ blockStableDifferent G u v (fun x : U ↦ σ x)
        then (1 : ℝ) else 0) *
      (if σ v = !c ∧ blockStableDifferent G v u (fun x : W ↦ σ x)
        then (1 : ℝ) else 0)) =
      ∑ c : Bool, 𝔼 σ : V → Bool,
        (if σ u = c ∧ blockStableDifferent G u v (fun x : U ↦ σ x)
          then (1 : ℝ) else 0) *
        (if σ v = !c ∧ blockStableDifferent G v u (fun x : W ↦ σ x)
          then (1 : ℝ) else 0) by
    simpa using (Finset.expect_sum_comm (univ : Finset (V → Bool))
      (univ : Finset Bool) (fun σ c ↦
        (if σ u = c ∧ blockStableDifferent G u v (fun x : U ↦ σ x)
          then (1 : ℝ) else 0) *
        (if σ v = !c ∧ blockStableDifferent G v u (fun x : W ↦ σ x)
          then (1 : ℝ) else 0)))]
  have hind (c : Bool) :
      (𝔼 σ : V → Bool,
        (if σ u = c ∧ blockStableDifferent G u v (fun x : U ↦ σ x)
          then (1 : ℝ) else 0) *
        (if σ v = !c ∧ blockStableDifferent G v u (fun x : W ↦ σ x)
          then (1 : ℝ) else 0)) =
      (𝔼 a : U → Bool,
        if a (edgePoint G u v) = c ∧ blockStableDifferent G u v a
          then (1 : ℝ) else 0) *
      (𝔼 b : W → Bool,
        if b (edgePoint G v u) = !c ∧ blockStableDifferent G v u b
          then (1 : ℝ) else 0) := by
    convert (expect_restrictions_mul U W hdisj
        (fun a : U → Bool ↦
          if a (edgePoint G u v) = c ∧ blockStableDifferent G u v a
            then (1 : ℝ) else 0)
        (fun b : W → Bool ↦
          if b (edgePoint G v u) = !c ∧ blockStableDifferent G v u b
            then (1 : ℝ) else 0)) using 1
    rfl
  simp_rw [hind]
  dsimp only [U, W]
  simp_rw [block_fixed_different_expect]
  simp
  ring

private lemma expect_coloring_coord_eq (u : V) (c : Bool) :
    (𝔼 σ : V → Bool, if σ u = c then (1 : ℝ) else 0) = 1 / 2 := by
  have h := relative_fixed_expect u c (fun _ : Finset {x : V // x ≠ u} ↦ True)
  simpa using h

private lemma expect_coloring_coord_ne (u : V) (c : Bool) :
    (𝔼 σ : V → Bool, if σ u ≠ c then (1 : ℝ) else 0) = 1 / 2 := by
  cases c
  · simpa using expect_coloring_coord_eq (V := V) u true
  · simpa using expect_coloring_coord_eq (V := V) u false

private lemma expect_coloring_pair_ne {u v : V} (hne : u ≠ v) :
    (𝔼 σ : V → Bool, if σ u ≠ σ v then (1 : ℝ) else 0) = 1 / 2 := by
  let U : Finset V := {u}
  let W : Finset V := {v}
  have hdisj : Disjoint U W := by
    simp [U, W, hne]
  have hpoint : ∀ σ : V → Bool,
      (if σ u ≠ σ v then (1 : ℝ) else 0) =
        ∑ c : Bool, (if σ u = c then (1 : ℝ) else 0) *
          (if σ v = !c then (1 : ℝ) else 0) := by
    intro σ
    cases hu : σ u <;> cases hv : σ v <;> simp_all
  rw [show (𝔼 σ : V → Bool, if σ u ≠ σ v then (1 : ℝ) else 0) =
      𝔼 σ : V → Bool,
        ∑ c : Bool, (if σ u = c then (1 : ℝ) else 0) *
          (if σ v = !c then (1 : ℝ) else 0) by
    congr 1
    funext σ
    exact hpoint σ]
  rw [show (𝔼 σ : V → Bool,
      ∑ c : Bool, (if σ u = c then (1 : ℝ) else 0) *
        (if σ v = !c then (1 : ℝ) else 0)) =
      ∑ c : Bool, 𝔼 σ : V → Bool,
        (if σ u = c then (1 : ℝ) else 0) *
          (if σ v = !c then (1 : ℝ) else 0) by
    simpa using (Finset.expect_sum_comm (univ : Finset (V → Bool))
      (univ : Finset Bool) (fun σ c ↦
        (if σ u = c then (1 : ℝ) else 0) *
          (if σ v = !c then (1 : ℝ) else 0)))]
  have hind (c : Bool) :
      (𝔼 σ : V → Bool, (if σ u = c then (1 : ℝ) else 0) *
        (if σ v = !c then (1 : ℝ) else 0)) =
      (𝔼 a : U → Bool, if a ⟨u, by simp [U]⟩ = c then (1 : ℝ) else 0) *
      (𝔼 b : W → Bool, if b ⟨v, by simp [W]⟩ = !c then (1 : ℝ) else 0) := by
    convert (expect_restrictions_mul U W hdisj
      (fun a : U → Bool ↦ if a ⟨u, by simp [U]⟩ = c then (1 : ℝ) else 0)
      (fun b : W → Bool ↦ if b ⟨v, by simp [W]⟩ = !c then (1 : ℝ) else 0)) using 1
  simp_rw [hind]
  have hU (c : Bool) :
      (𝔼 a : U → Bool, if a ⟨u, by simp [U]⟩ = c then (1 : ℝ) else 0) =
        1 / 2 := expect_coloring_coord_eq (V := U) ⟨u, by simp [U]⟩ c
  have hW (c : Bool) :
      (𝔼 b : W → Bool, if b ⟨v, by simp [W]⟩ = c then (1 : ℝ) else 0) =
        1 / 2 := expect_coloring_coord_eq (V := W) ⟨v, by simp [W]⟩ c
  simp_rw [hU, hW]
  simp

private def recolor (σ τ : V → Bool) (u : V) : Bool :=
  if vertexStable G σ u then σ u else τ u

private lemma expect_recolored_edge {u v : V} (hne : u ≠ v) (σ : V → Bool) :
    (𝔼 τ : V → Bool,
      if recolor G σ τ u ≠ recolor G σ τ v then (1 : ℝ) else 0) =
      1 / 2 + 1 / 2 *
        ((if vertexStable G σ u ∧ vertexStable G σ v ∧ σ u ≠ σ v
            then (1 : ℝ) else 0) -
          (if vertexStable G σ u ∧ vertexStable G σ v ∧ σ u = σ v
            then (1 : ℝ) else 0)) := by
  by_cases hu : vertexStable G σ u <;> by_cases hv : vertexStable G σ v
  · by_cases hc : σ u = σ v
    · norm_num [recolor, hu, hv, hc]
    · norm_num [recolor, hu, hv, hc]
  · simpa [recolor, hu, hv, ne_comm] using
      expect_coloring_coord_ne (V := V) v (σ u)
  · simpa [recolor, hu, hv] using expect_coloring_coord_ne (V := V) u (σ v)
  · simpa [recolor, hu, hv] using expect_coloring_pair_ne (V := V) hne

private lemma expect_recolored_edge_gain {u v : V} (huv : G.Adj u v)
    (htri : G.CliqueFree 3) :
    (1 : ℝ) / 2 +
        (degreeInfluence (G.degree u) + degreeInfluence (G.degree v)) / 16 ≤
      𝔼 σ : V → Bool, 𝔼 τ : V → Bool,
        if recolor G σ τ u ≠ recolor G σ τ v then (1 : ℝ) else 0 := by
  let α := {x : edgeBlock G u v // x ≠ edgePoint G u v}
  let β := {x : edgeBlock G v u // x ≠ edgePoint G v u}
  let D : (V → Bool) → ℝ := fun σ ↦
    if vertexStable G σ u ∧ vertexStable G σ v ∧ σ u ≠ σ v then 1 else 0
  let S : (V → Bool) → ℝ := fun σ ↦
    if vertexStable G σ u ∧ vertexStable G σ v ∧ σ u = σ v then 1 else 0
  have hinner : (𝔼 σ : V → Bool, 𝔼 τ : V → Bool,
      if recolor G σ τ u ≠ recolor G σ τ v then (1 : ℝ) else 0) =
      Finset.expect univ
        (fun σ : V → Bool ↦ (1 : ℝ) / 2 + 1 / 2 * (D σ - S σ)) := by
    congr 1
    funext σ
    simpa [D, S] using expect_recolored_edge G huv.ne σ
  have havg : Finset.expect univ
      (fun σ : V → Bool ↦ (1 : ℝ) / 2 + 1 / 2 * (D σ - S σ)) =
      1 / 2 + 1 / 2 *
        ((𝔼 σ : V → Bool, D σ) - (𝔼 σ : V → Bool, S σ)) := by
    calc
      Finset.expect univ
          (fun σ : V → Bool ↦ (1 : ℝ) / 2 + 1 / 2 * (D σ - S σ)) =
          (𝔼 _σ : V → Bool, (1 : ℝ) / 2) +
            Finset.expect univ (fun σ : V → Bool ↦ 1 / 2 * (D σ - S σ)) :=
        Finset.expect_add_distrib univ _ _
      _ = 1 / 2 + 1 / 2 *
          Finset.expect univ (fun σ : V → Bool ↦ D σ - S σ) := by
        rw [Fintype.expect_const]
        congr 1
        exact (Finset.mul_expect univ (fun σ ↦ D σ - S σ) (1 / 2)).symm
      _ = 1 / 2 + 1 / 2 *
          ((𝔼 σ : V → Bool, D σ) - (𝔼 σ : V → Bool, S σ)) := by
        rw [Finset.expect_sub_distrib]
  have hD : (𝔼 σ : V → Bool, D σ) =
      differentStableProb (α := α) * differentStableProb (α := β) / 2 := by
    simpa [D, α, β] using expect_both_stable_different G huv htri
  have hS : (𝔼 σ : V → Bool, S σ) =
      sameStableProb (α := α) * sameStableProb (α := β) / 2 := by
    simpa [S, α, β] using expect_both_stable_same G huv htri
  rw [hinner, havg, hD, hS]
  have hlocal := local_product_gain (α := α) (β := β)
  have hα := card_other_edgeBlock G huv
  have hβ := card_other_edgeBlock G huv.symm
  dsimp only [α, β] at hα hβ hlocal
  rw [hα, hβ] at hlocal
  calc
    (1 : ℝ) / 2 +
        (degreeInfluence (G.degree u) + degreeInfluence (G.degree v)) / 16 ≤
      1 / 2 + 1 / 4 *
        (differentStableProb (α := α) * differentStableProb (α := β) -
          sameStableProb (α := α) * sameStableProb (α := β)) :=
      by simpa [add_comm] using add_le_add_left hlocal (1 / 2)
    _ = 1 / 2 + 1 / 2 *
        (differentStableProb (α := α) * differentStableProb (α := β) / 2 -
          sameStableProb (α := α) * sameStableProb (α := β) / 2) := by ring

private def colorSet (c : V → Bool) : Set V :=
  {v | c v = true}

private def crosses (c : V → Bool) : Sym2 V → Prop :=
  Sym2.lift ⟨fun u v ↦ c u ≠ c v, fun _ _ ↦ propext ne_comm⟩

private noncomputable instance (c : V → Bool) (e : Sym2 V) :
    Decidable (crosses c e) := Classical.propDecidable _

private noncomputable def cutSize (c : V → Bool) : ℝ :=
  ((cutGraph G (colorSet c)).edgeSet.ncard : ℝ)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma cutGraph_adj_color (c : V → Bool) (u v : V) :
    (cutGraph G (colorSet c)).Adj u v ↔ G.Adj u v ∧ c u ≠ c v := by
  rw [cutGraph_adj]
  unfold colorSet
  cases hu : c u <;> cases hv : c v <;> simp_all

omit [DecidableEq V] in
private lemma cutSize_eq_sum (c : V → Bool) :
    cutSize G c =
      ∑ e ∈ G.edgeFinset, if crosses c e then (1 : ℝ) else 0 := by
  classical
  have hedge : (cutGraph G (colorSet c)).edgeFinset =
      G.edgeFinset.filter (crosses c) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ u v =>
      rw [Finset.mem_filter]
      simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        crosses, Sym2.lift_mk] using
        cutGraph_adj_color G c u v
  unfold cutSize
  rw [Set.ncard_eq_toFinset_card']
  change (((cutGraph G (colorSet c)).edgeFinset.card : ℕ) : ℝ) = _
  rw [hedge, Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro e _he
  by_cases h : crosses c e <;> simp [h]

private noncomputable def edgeWeight (a : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦ a u + a v, fun u v ↦ by simp [add_comm]⟩

private lemma sum_dart_fst_fiber (a : V → ℝ) (v : V) :
    (∑ d : {d : G.Dart // d.fst = v}, a d.val.fst) =
      (G.degree v : ℝ) * a v := by
  calc
    (∑ d : {d : G.Dart // d.fst = v}, a d.val.fst) =
        ∑ _d : {d : G.Dart // d.fst = v}, a v := by
      apply Finset.sum_congr rfl
      intro d _hd
      rw [d.property]
    _ = (Fintype.card {d : G.Dart // d.fst = v} : ℝ) * a v := by
      rw [Finset.sum_const]
      simp [nsmul_eq_mul]
    _ = (G.degree v : ℝ) * a v := by
      congr 1
      norm_cast
      rw [Fintype.card_subtype]
      change #{d : G.Dart | d.fst = v} = G.degree v
      exact G.dart_fst_fiber_card_eq_degree v

omit [DecidableEq V] in
private lemma sum_darts_eq_vertex (a : V → ℝ) :
    (∑ d : G.Dart, a d.fst) = ∑ v, (G.degree v : ℝ) * a v := by
  classical
  rw [← Fintype.sum_fiberwise (fun d : G.Dart ↦ d.fst) (fun d ↦ a d.fst)]
  apply Finset.sum_congr rfl
  intro v _hv
  exact sum_dart_fst_fiber G a v

private lemma sum_dart_edge_fiber (a : V → ℝ) (e : Sym2 V)
    (he : e ∈ G.edgeFinset) :
    (∑ d ∈ (Finset.univ : Finset G.Dart) with d.edge = e, a d.fst) =
      edgeWeight a e := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    have huv : G.Adj u v := by
      simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he
    let d : G.Dart := ⟨(u, v), huv⟩
    change (∑ d' ∈ (Finset.univ : Finset G.Dart) with d'.edge = d.edge,
      a d'.fst) = _
    rw [show (Finset.univ.filter fun d' : G.Dart ↦ d'.edge = d.edge) =
        {d, d.symm} by exact d.edge_fiber]
    rw [Finset.sum_insert (by simpa using d.symm_ne.symm), Finset.sum_singleton]
    simp [d, edgeWeight]

omit [DecidableEq V] in
private lemma weighted_handshake (a : V → ℝ) :
    (∑ e ∈ G.edgeFinset, edgeWeight a e) =
      ∑ v, (G.degree v : ℝ) * a v := by
  classical
  calc
    (∑ e ∈ G.edgeFinset, edgeWeight a e) =
        ∑ e ∈ G.edgeFinset,
          ∑ d ∈ (Finset.univ : Finset G.Dart) with d.edge = e, a d.fst := by
      apply Finset.sum_congr rfl
      intro e he
      exact (sum_dart_edge_fiber G a e he).symm
    _ = ∑ d : G.Dart, a d.fst := by
      exact Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset G.Dart)) (t := G.edgeFinset)
        (g := SimpleGraph.Dart.edge)
        (fun d _hd ↦ by
          rw [SimpleGraph.mem_edgeFinset]
          exact d.edge_mem)
        (fun d ↦ a d.fst)
    _ = ∑ v, (G.degree v : ℝ) * a v := sum_darts_eq_vertex G a

private lemma exists_ge_expect {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℝ) : ∃ ω, (𝔼 x : Ω, f x) ≤ f ω := by
  by_contra h
  push Not at h
  have hsum : (∑ ω : Ω, f ω) < ∑ _ω : Ω, (𝔼 x : Ω, f x) := by
    apply Finset.sum_lt_sum
    · intro ω _hω
      exact (h ω).le
    · exact ⟨Classical.choice (inferInstance : Nonempty Ω), Finset.mem_univ _, h _⟩
  rw [Finset.sum_const, nsmul_eq_mul, ← Fintype.card_mul_expect f] at hsum
  exact (lt_irrefl _ hsum)

private lemma expected_cut_ge (htri : G.CliqueFree 3) :
    (∑ e ∈ G.edgeFinset,
        ((1 : ℝ) / 2 + edgeWeight (fun v ↦ degreeInfluence (G.degree v)) e / 16)) ≤
      (𝔼 σ : V → Bool, 𝔼 τ : V → Bool, cutSize G (recolor G σ τ)) := by
  simp_rw [cutSize_eq_sum]
  calc
    (∑ e ∈ G.edgeFinset,
        ((1 : ℝ) / 2 + edgeWeight (fun v ↦ degreeInfluence (G.degree v)) e / 16)) ≤
        ∑ e ∈ G.edgeFinset, 𝔼 σ : V → Bool, 𝔼 τ : V → Bool,
          if crosses (recolor G σ τ) e then (1 : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro e he
      induction e using Sym2.inductionOn with
      | _ u v =>
        have huv : G.Adj u v := by
          simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he
        have hrhs :
            (𝔼 σ : V → Bool, 𝔼 τ : V → Bool,
              if crosses (recolor G σ τ) s(u, v) then (1 : ℝ) else 0) =
            (𝔼 σ : V → Bool, 𝔼 τ : V → Bool,
              if recolor G σ τ u ≠ recolor G σ τ v then (1 : ℝ) else 0) := by
          apply Finset.expect_congr rfl
          intro σ _hσ
          apply Finset.expect_congr rfl
          intro τ _hτ
          by_cases h : recolor G σ τ u ≠ recolor G σ τ v <;>
            simp [crosses, h]
        rw [hrhs]
        simpa only [edgeWeight, Sym2.lift_mk] using
          expect_recolored_edge_gain G huv htri
    _ = 𝔼 σ : V → Bool, ∑ e ∈ G.edgeFinset, 𝔼 τ : V → Bool,
          if crosses (recolor G σ τ) e then (1 : ℝ) else 0 := by
      exact (Finset.expect_sum_comm (univ : Finset (V → Bool)) G.edgeFinset
        (fun σ e ↦ 𝔼 τ : V → Bool,
          if crosses (recolor G σ τ) e then (1 : ℝ) else 0)).symm
    _ = 𝔼 σ : V → Bool, 𝔼 τ : V → Bool,
          ∑ e ∈ G.edgeFinset,
            if crosses (recolor G σ τ) e then (1 : ℝ) else 0 := by
      apply Finset.expect_congr rfl
      intro σ _hσ
      exact (Finset.expect_sum_comm (univ : Finset (V → Bool)) G.edgeFinset
        (fun τ e ↦ if crosses (recolor G σ τ) e then (1 : ℝ) else 0)).symm

omit [DecidableEq V] in
private lemma sum_edge_gain_eq :
    (∑ e ∈ G.edgeFinset,
        ((1 : ℝ) / 2 + edgeWeight (fun v ↦ degreeInfluence (G.degree v)) e / 16)) =
      (G.edgeFinset.card : ℝ) / 2 +
        (∑ v, (G.degree v : ℝ) * degreeInfluence (G.degree v)) / 16 := by
  have hw := weighted_handshake G (fun v ↦ degreeInfluence (G.degree v))
  calc
    (∑ e ∈ G.edgeFinset,
        ((1 : ℝ) / 2 + edgeWeight (fun v ↦ degreeInfluence (G.degree v)) e / 16)) =
        (∑ _e ∈ G.edgeFinset, (1 : ℝ) / 2) +
          (∑ e ∈ G.edgeFinset,
            edgeWeight (fun v ↦ degreeInfluence (G.degree v)) e) / 16 := by
      rw [Finset.sum_add_distrib, Finset.sum_div]
    _ = (G.edgeFinset.card : ℝ) / 2 +
        (∑ v, (G.degree v : ℝ) * degreeInfluence (G.degree v)) / 16 := by
      rw [hw]
      simp [nsmul_eq_mul]
      ring

omit [DecidableEq V] in
private lemma exists_recolored_cut_ge (htri : G.CliqueFree 3) :
    ∃ σ τ : V → Bool,
      (∑ e ∈ G.edgeFinset,
          ((1 : ℝ) / 2 + edgeWeight (fun v ↦ degreeInfluence (G.degree v)) e / 16)) ≤
        cutSize G (recolor G σ τ) := by
  classical
  have havg := expected_cut_ge G htri
  obtain ⟨σ, hσ⟩ := exists_ge_expect
    (fun σ : V → Bool ↦ 𝔼 τ : V → Bool, cutSize G (recolor G σ τ))
  obtain ⟨τ, hτ⟩ := exists_ge_expect
    (fun τ : V → Bool ↦ cutSize G (recolor G σ τ))
  exact ⟨σ, τ, havg.trans (hσ.trans hτ)⟩

omit [DecidableEq V] in
/-- A triangle-free graph has a cut whose surplus is bounded below by the
sum of the stable-vertex influences. -/
theorem exists_cut_degreeInfluence (htri : G.CliqueFree 3) :
    ∃ s : Set V,
      (G.edgeFinset.card : ℝ) / 2 +
          (∑ v, (G.degree v : ℝ) * degreeInfluence (G.degree v)) / 16 ≤
        ((cutGraph G s).edgeSet.ncard : ℝ) := by
  obtain ⟨σ, τ, hcut⟩ := exists_recolored_cut_ge G htri
  refine ⟨colorSet (recolor G σ τ), ?_⟩
  rw [← sum_edge_gain_eq G]
  simpa only [cutSize] using hcut

omit [DecidableEq V] in
/-- The degree-sum form of Alon's stable-vertex cut lemma. -/
theorem exists_cut_sqrtDegree (htri : G.CliqueFree 3) :
    ∃ s : Set V,
      (G.edgeFinset.card : ℝ) / 2 +
          (∑ v, Real.sqrt (G.degree v : ℝ)) / 32 ≤
        ((cutGraph G s).edgeSet.ncard : ℝ) := by
  obtain ⟨s, hs⟩ := exists_cut_degreeInfluence G htri
  refine ⟨s, ?_⟩
  apply le_trans ?_ hs
  have hpoint : ∀ v : V,
      Real.sqrt (G.degree v : ℝ) ≤
        2 * (G.degree v : ℝ) * degreeInfluence (G.degree v) := by
    intro v
    by_cases hd : G.degree v = 0
    · simp [hd]
    · exact sqrt_degree_le_two_mul_degreeInfluence (Nat.one_le_iff_ne_zero.mpr hd)
  have hsum : (∑ v, Real.sqrt (G.degree v : ℝ)) ≤
      ∑ v, 2 * (G.degree v : ℝ) * degreeInfluence (G.degree v) :=
    Finset.sum_le_sum fun v _hv ↦ hpoint v
  have hsum' : (∑ v, Real.sqrt (G.degree v : ℝ)) ≤
      2 * ∑ v, (G.degree v : ℝ) * degreeInfluence (G.degree v) := by
    apply hsum.trans_eq
    symm
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _hv
    ring
  have hnonneg : 0 ≤
      ∑ v, (G.degree v : ℝ) * degreeInfluence (G.degree v) := by
    apply Finset.sum_nonneg
    intro v _hv
    exact mul_nonneg (by positivity) (le_of_lt (centralProb_pos _))
  nlinarith

/-! ## Extending a cut from an induced vertex set -/

/-- The ambient edges which lie inside `T` and cross the partial cut `A`. -/
noncomputable def partialCutEdges (T A : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦
    e.toFinset ⊆ T ∧ crosses (fun v ↦ decide (v ∈ A)) e

private def extendColor (T A : Finset V) (tau : V → Bool) (v : V) : Bool :=
  if v ∈ T then decide (v ∈ A) else tau v

private lemma expect_extendColor_edge {T A : Finset V} {u v : V}
    (hne : u ≠ v) :
    (𝔼 tau : V → Bool,
      if extendColor T A tau u ≠ extendColor T A tau v then (1 : ℝ) else 0) =
      if u ∈ T ∧ v ∈ T then
        (if (u ∈ A) ≠ (v ∈ A) then (1 : ℝ) else 0)
      else 1 / 2 := by
  by_cases huT : u ∈ T <;> by_cases hvT : v ∈ T
  · simp [extendColor, huT, hvT]
  · simpa [extendColor, huT, hvT, ne_comm] using
      (expect_coloring_coord_ne (V := V) v (decide (u ∈ A)))
  · simpa [extendColor, huT, hvT, ne_comm] using
      (expect_coloring_coord_ne (V := V) u (decide (v ∈ A)))
  · simpa [extendColor, huT, hvT] using
      (expect_coloring_pair_ne (V := V) hne)

private lemma expect_extended_cut (T A : Finset V) :
    (𝔼 tau : V → Bool, cutSize G (extendColor T A tau)) =
      (partialCutEdges G T A).card +
        ((G.edgeFinset.card : ℝ) -
          ((G.induce (T : Set V)).edgeFinset.card : ℝ)) / 2 := by
  classical
  simp_rw [cutSize_eq_sum]
  rw [show
      (𝔼 tau : V → Bool,
        ∑ e ∈ G.edgeFinset,
          if crosses (extendColor T A tau) e then (1 : ℝ) else 0) =
        ∑ e ∈ G.edgeFinset, 𝔼 tau : V → Bool,
          if crosses (extendColor T A tau) e then (1 : ℝ) else 0 by
    exact Finset.expect_sum_comm (univ : Finset (V → Bool)) G.edgeFinset
      (fun tau e ↦ if crosses (extendColor T A tau) e then (1 : ℝ) else 0)]
  have hedge (e : Sym2 V) (he : e ∈ G.edgeFinset) :
      (𝔼 tau : V → Bool,
        if crosses (extendColor T A tau) e then (1 : ℝ) else 0) =
      (if e.toFinset ⊆ T then
        (if crosses (fun v ↦ decide (v ∈ A)) e then (1 : ℝ) else 0)
      else 1 / 2) := by
    induction e using Sym2.inductionOn with
    | _ u v =>
      have huv : G.Adj u v := by
        simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he
      have h := expect_extendColor_edge (V := V) (T := T) (A := A) huv.ne
      have hlhs :
          (𝔼 tau : V → Bool,
            if crosses (extendColor T A tau) s(u, v) then (1 : ℝ) else 0) =
          (𝔼 tau : V → Bool,
            if extendColor T A tau u ≠ extendColor T A tau v then (1 : ℝ) else 0) := by
        apply Finset.expect_congr rfl
        intro tau _htau
        by_cases heq : extendColor T A tau u = extendColor T A tau v <;>
          simp [crosses, heq]
      rw [hlhs]
      by_cases huT : u ∈ T <;> by_cases hvT : v ∈ T
      · have hsub : (s(u, v)).toFinset ⊆ T := by
          rw [Sym2.toFinset_mk_eq]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact huT
          · exact hvT
        simpa [crosses, hsub, huT, hvT] using h
      · have hsub : ¬(s(u, v)).toFinset ⊆ T := by
          intro hs
          apply hvT
          apply hs
          rw [Sym2.toFinset_mk_eq]
          simp
        simpa [crosses, hsub, huT, hvT] using h
      · have hsub : ¬(s(u, v)).toFinset ⊆ T := by
          intro hs
          apply huT
          apply hs
          rw [Sym2.toFinset_mk_eq]
          simp
        simpa [crosses, hsub, huT, hvT] using h
      · have hsub : ¬(s(u, v)).toFinset ⊆ T := by
          intro hs
          apply huT
          apply hs
          rw [Sym2.toFinset_mk_eq]
          simp
        simpa [crosses, hsub, huT, hvT] using h
  rw [show
      (∑ e ∈ G.edgeFinset, 𝔼 tau : V → Bool,
        if crosses (extendColor T A tau) e then (1 : ℝ) else 0) =
      ∑ e ∈ G.edgeFinset,
        if e.toFinset ⊆ T then
          (if crosses (fun v ↦ decide (v ∈ A)) e then (1 : ℝ) else 0)
        else 1 / 2 by
    apply Finset.sum_congr rfl
    intro e he
    exact hedge e he]
  have hpoint (e : Sym2 V) :
      (if e.toFinset ⊆ T then
          (if crosses (fun v ↦ decide (v ∈ A)) e then (1 : ℝ) else 0)
        else 1 / 2) =
      (if e.toFinset ⊆ T ∧ crosses (fun v ↦ decide (v ∈ A)) e
        then (1 : ℝ) else 0) +
      (if e.toFinset ⊆ T then 0 else (1 : ℝ) / 2) := by
    by_cases hi : e.toFinset ⊆ T <;>
      by_cases hc : crosses (fun v ↦ decide (v ∈ A)) e <;> simp [hi, hc]
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib]
  have hpartial :
      (∑ e ∈ G.edgeFinset,
        if e.toFinset ⊆ T ∧ crosses (fun v ↦ decide (v ∈ A)) e
          then (1 : ℝ) else 0) = (partialCutEdges G T A).card := by
    simp [partialCutEdges]
  rw [hpartial]
  have hinternal :
      #{e ∈ G.edgeFinset | e.toFinset ⊆ T} =
        #(G.induce (T : Set V)).edgeFinset :=
    G.card_filter_edgeFinset_toFinset_subset T
  have houtside :
      (∑ e ∈ G.edgeFinset, if e.toFinset ⊆ T then (0 : ℝ) else 1 / 2) =
        ((G.edgeFinset.card : ℝ) -
          ((G.induce (T : Set V)).edgeFinset.card : ℝ)) / 2 := by
    have hfilterNot :
        (∑ e ∈ G.edgeFinset, if ¬e.toFinset ⊆ T then (1 : ℝ) else 0) =
          ((G.edgeFinset.filter fun e ↦ ¬e.toFinset ⊆ T).card : ℝ) := by
      simpa using
        (Finset.sum_boole (R := ℝ)
          (fun e ↦ ¬e.toFinset ⊆ T) G.edgeFinset)
    calc
      (∑ e ∈ G.edgeFinset, if e.toFinset ⊆ T then (0 : ℝ) else 1 / 2) =
          (∑ e ∈ G.edgeFinset, if ¬e.toFinset ⊆ T then (1 : ℝ) else 0) / 2 := by
            rw [Finset.sum_div]
            apply Finset.sum_congr rfl
            intro e _he
            by_cases hi : e.toFinset ⊆ T <;> simp [hi]
      _ = ((G.edgeFinset.filter fun e ↦ ¬e.toFinset ⊆ T).card : ℝ) / 2 := by
            rw [hfilterNot]
      _ = ((G.edgeFinset.card : ℝ) -
          ((G.induce (T : Set V)).edgeFinset.card : ℝ)) / 2 := by
            rw [Finset.filter_not,
              Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
              Nat.cast_sub (Finset.card_filter_le _ _), hinternal]
  rw [houtside]

/-- A cut of the graph induced by `T` extends to the whole graph without
losing any of its surplus over one half.  `A` records the chosen side of the
partial cut. -/
theorem exists_cut_extending_finset (T A : Finset V) :
    ∃ s : Set V,
      (G.edgeFinset.card : ℝ) / 2 + (partialCutEdges G T A).card -
          ((G.induce (T : Set V)).edgeFinset.card : ℝ) / 2 ≤
        ((cutGraph G s).edgeSet.ncard : ℝ) := by
  obtain ⟨tau, htau⟩ := exists_ge_expect
    (fun tau : V → Bool ↦ cutSize G (extendColor T A tau))
  refine ⟨colorSet (extendColor T A tau), ?_⟩
  rw [expect_extended_cut G T A] at htau
  simpa only [cutSize] using (show
    (G.edgeFinset.card : ℝ) / 2 + (partialCutEdges G T A).card -
        ((G.induce (T : Set V)).edgeFinset.card : ℝ) / 2 ≤
      cutSize G (extendColor T A tau) by
    nlinarith [htau])

/-- The image in the ambient vertex type of a finset of vertices of an
induced graph. -/
noncomputable def liftInducedFinset (T : Finset V) (A : Finset T) : Finset V :=
  A.map (Function.Embedding.subtype (fun v ↦ v ∈ (T : Set V)))

/-- The edge finset of a cut inside an induced graph, with classical
decidability made explicit. -/
noncomputable def inducedCutEdges (T : Finset V) (A : Finset T) :
    Finset (Sym2 T) :=
  open scoped Classical in
  (cutGraph (G.induce (T : Set V)) (A : Set T)).edgeSet.toFinset

private lemma card_inducedCutEdges_eq_partial (T : Finset V) (A : Finset T) :
    (inducedCutEdges G T A).card =
      (partialCutEdges G T (liftInducedFinset T A)).card := by
  classical
  let emb := (Function.Embedding.subtype
    (fun v ↦ v ∈ (T : Set V))).sym2Map
  apply Finset.card_bij (fun w _hw ↦ emb w)
  · intro w hw
    induction w using Sym2.inductionOn with
    | _ a b =>
      have hw' : (G.induce (T : Set V)).Adj a b ∧
          ((a ∈ (A : Set T)) ≠ (b ∈ (A : Set T))) := by
        simpa [inducedCutEdges, cutGraph_adj, SimpleGraph.mem_edgeSet] using hw
      have hsub : ({(a : V), (b : V)} : Finset V) ⊆ T := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact a.property
        · exact b.property
      have hne : ((a : V) ∈ liftInducedFinset T A) ≠
          ((b : V) ∈ liftInducedFinset T A) := by
        simpa [liftInducedFinset] using hw'.2
      simpa [emb, partialCutEdges, crosses, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet, Sym2.toFinset_mk_eq, hsub] using
        (show G.Adj (a : V) (b : V) ∧
          (((a : V) ∈ liftInducedFinset T A) ≠
            ((b : V) ∈ liftInducedFinset T A)) from ⟨hw'.1, hne⟩)
  · intro w₁ _hw₁ w₂ _hw₂ heq
    exact emb.injective heq
  · intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      have h' : G.Adj u v ∧ (s(u, v)).toFinset ⊆ T ∧
        ((u ∈ liftInducedFinset T A) ≠ (v ∈ liftInducedFinset T A)) := by
        simpa [partialCutEdges, crosses, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet] using he
      have huT : u ∈ T := h'.2.1 (by
        rw [Sym2.toFinset_mk_eq]
        simp)
      have hvT : v ∈ T := h'.2.1 (by
        rw [Sym2.toFinset_mk_eq]
        simp)
      let a : T := ⟨u, huT⟩
      let b : T := ⟨v, hvT⟩
      have hneAB : (a ∈ A) ≠ (b ∈ A) := by
        intro hab
        apply h'.2.2
        have hua : (∃ x : u ∈ T, (⟨u, x⟩ : T) ∈ A) ↔ a ∈ A := by
          constructor
          · rintro ⟨x, hx⟩
            simpa [a] using hx
          · intro hx
            exact ⟨huT, by simpa [a] using hx⟩
        have hvb : (∃ x : v ∈ T, (⟨v, x⟩ : T) ∈ A) ↔ b ∈ A := by
          constructor
          · rintro ⟨x, hx⟩
            simpa [b] using hx
          · intro hx
            exact ⟨hvT, by simpa [b] using hx⟩
        apply propext
        simpa [liftInducedFinset] using
          (hua.trans ((Iff.of_eq hab).trans hvb.symm))
      refine ⟨s(a, b), ?_, ?_⟩
      · simp [inducedCutEdges, cutGraph_adj, SimpleGraph.mem_edgeSet,
          a, b, h'.1, hneAB]
      · simp [emb, a, b]

omit [DecidableEq V] in
/-- Graph-valued form of `exists_cut_extending_finset`: a cut of the graph
induced by `T` extends to the ambient graph with the same surplus over half
of the induced edge count. -/
theorem exists_cut_extending_induced (T : Finset V) (A : Finset T) :
    ∃ s : Set V,
      (G.edgeFinset.card : ℝ) / 2 +
          ((inducedCutEdges G T A).card : ℝ) -
          ((G.induce (T : Set V)).edgeFinset.card : ℝ) / 2 ≤
        ((cutGraph G s).edgeSet.ncard : ℝ) := by
  classical
  obtain ⟨s, hs⟩ := exists_cut_extending_finset G T (liftInducedFinset T A)
  refine ⟨s, ?_⟩
  rw [card_inducedCutEdges_eq_partial G T A]
  exact hs

end GraphBlocks

end LocalProbabilities

end

end

/-! ### Upstream module `ErdosProblems/Erdos581/Peeling.lean` -/

section
/-!
# Erdős 581: the low-degree peeling dichotomy

This file packages the deterministic part of the lower-bound argument.  For
a positive integer `D`, either a graph has a nonempty induced subgraph of
minimum degree at least `D`, or the degree square-root sum is at least
`|E| / sqrt D`.  The proof is the usual vertex peeling, expressed as strong
induction on the remaining finite vertex set.
-/

open _root_.Finset
open scoped BigOperators

section

/-- Degree of a vertex into a finite set. -/
def degreeIn {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) : ℕ :=
  (S.filter fun w ↦ G.Adj v w).card

theorem degree_induce_finset {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : S) :
    (G.induce (S : Set V)).degree x = degreeIn G S x := by
  classical
  unfold SimpleGraph.degree SimpleGraph.neighborFinset degreeIn
  rw [Set.toFinset_card, ← Fintype.card_coe]
  apply Fintype.card_congr
  exact
    { toFun := fun y ↦ ⟨y.1.1, Finset.mem_filter.mpr ⟨y.1.2, y.2⟩⟩
      invFun := fun y ↦
        ⟨⟨y.1, (Finset.mem_filter.mp y.2).1⟩, (Finset.mem_filter.mp y.2).2⟩
      left_inv := fun y ↦ by ext; rfl
      right_inv := fun y ↦ by ext; rfl }

private noncomputable def eraseInduceIso {V : Type u} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {x : V} (hx : x ∈ S) :
    (G.induce (S : Set V)).induce ({(⟨x, hx⟩ : S)}ᶜ) ≃g
      G.induce ((S.erase x : Finset V) : Set V) where
  toEquiv :=
    { toFun := fun y ↦ ⟨y.1.1, by
        have hyS : y.1.1 ∈ S := y.1.2
        have hyx : y.1.1 ≠ x := by
          intro h
          apply y.2
          simpa [Set.mem_singleton_iff, Subtype.ext_iff] using h
        exact Finset.mem_erase.mpr ⟨hyx, hyS⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, (Finset.mem_erase.mp y.2).2⟩, by
        have hyx : y.1 ≠ x := (Finset.mem_erase.mp y.2).1
        simpa [Set.mem_singleton_iff, Subtype.ext_iff] using hyx⟩
      left_inv := fun y ↦ by ext; rfl
      right_inv := fun y ↦ by ext; rfl }
  map_rel_iff' := by
    intro a b
    rfl

/-- Every nonempty induced set has a vertex of internal degree at most `d`. -/
private def IsDegenerateAtMost {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : Prop :=
  ∀ S : Finset V, S.Nonempty → ∃ x ∈ S, degreeIn G S x ≤ d

private theorem degreeIn_le_degree {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) :
    degreeIn G S v ≤ G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_le_card (by
    intro w hw
    have hw' := (Finset.mem_filter.mp hw).2
    simpa using hw')

private noncomputable def induceUnivIso {V : Type u} [Fintype V]
    (G : SimpleGraph V) :
    G.induce ((Finset.univ : Finset V) : Set V) ≃g G where
  toEquiv :=
    { toFun := fun v ↦ v.1
      invFun := fun v ↦ ⟨v, by simp⟩
      left_inv := fun v ↦ by ext; rfl
      right_inv := fun v ↦ rfl }
  map_rel_iff' := by intro a b; rfl

/-- The weighted peeling estimate on an arbitrary remaining vertex set. -/
private theorem induced_edges_div_sqrt_le_sum_sqrt_degree
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (hD : 0 < D)
    (hdeg : IsDegenerateAtMost G (D - 1)) (S : Finset V) :
    ((#(G.induce (S : Set V)).edgeFinset : ℕ) : ℝ) / Real.sqrt D ≤
      ∑ v ∈ S, Real.sqrt (G.degree v : ℝ) := by
  classical
  exact Finset.strongInduction
    (p := fun S : Finset V ↦
      ((#(G.induce (S : Set V)).edgeFinset : ℕ) : ℝ) / Real.sqrt D ≤
        ∑ v ∈ S, Real.sqrt (G.degree v : ℝ))
    (fun S ih ↦ by
      by_cases hS : S.Nonempty
      · obtain ⟨x, hxS, hxdeg⟩ := hdeg S hS
        let K := G.induce (S : Set V)
        let xs : S := ⟨x, hxS⟩
        have hdegree : K.degree xs ≤ D - 1 := by
          change (G.induce (S : Set V)).degree xs ≤ D - 1
          rw [degree_induce_finset]
          exact hxdeg
        have hdegree_lt : K.degree xs < D := by omega
        have hdel :
            #(K.induce ({xs}ᶜ : Set S)).edgeFinset =
              #K.edgeFinset - K.degree xs := by
          rw [SimpleGraph.card_edgeFinset_induce_compl_singleton,
            SimpleGraph.card_edgeFinset_deleteIncidenceSet]
        have hiso :
            #(K.induce ({xs}ᶜ : Set S)).edgeFinset =
              #(G.induce ((S.erase x : Finset V) : Set V)).edgeFinset := by
          exact (eraseInduceIso G S hxS).card_edgeFinset_eq
        have hrest := ih (S.erase x) (Finset.erase_ssubset hxS)
        have hdegree_edges : K.degree xs ≤ #K.edgeFinset :=
          K.degree_le_card_edgeFinset xs
        have hsplit :
            #K.edgeFinset =
              #(G.induce ((S.erase x : Finset V) : Set V)).edgeFinset + K.degree xs := by
          rw [← hiso, hdel, Nat.sub_add_cancel hdegree_edges]
        have hsqrtD : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hD)
        have hlocal :
            (K.degree xs : ℝ) / Real.sqrt D ≤
              Real.sqrt (G.degree x : ℝ) := by
          have hKD : (K.degree xs : ℝ) ≤ D := by exact_mod_cast hdegree_lt.le
          have hsqrtKD : Real.sqrt (K.degree xs : ℝ) ≤ Real.sqrt (D : ℝ) :=
            Real.sqrt_le_sqrt hKD
          have hsqK : Real.sqrt (K.degree xs : ℝ) ^ 2 = K.degree xs :=
            Real.sq_sqrt (by positivity)
          have hmul : (K.degree xs : ℝ) ≤
              Real.sqrt (K.degree xs : ℝ) * Real.sqrt (D : ℝ) := by
            nlinarith [Real.sqrt_nonneg (K.degree xs : ℝ)]
          have hdiv : (K.degree xs : ℝ) / Real.sqrt D ≤
              Real.sqrt (K.degree xs : ℝ) :=
            (div_le_iff₀ hsqrtD).2 (by simpa [mul_comm] using hmul)
          have hdegreeG : K.degree xs ≤ G.degree x := by
            rw [degree_induce_finset]
            exact degreeIn_le_degree G S x
          exact hdiv.trans (Real.sqrt_le_sqrt (by exact_mod_cast hdegreeG))
        have hrest' :
            ((#(G.induce ((S.erase x : Finset V) : Set V)).edgeFinset : ℕ) : ℝ) /
                Real.sqrt D ≤
              ∑ v ∈ S.erase x, Real.sqrt (G.degree v : ℝ) := hrest
        change ((#K.edgeFinset : ℕ) : ℝ) / Real.sqrt D ≤
          ∑ v ∈ S, Real.sqrt (G.degree v : ℝ)
        rw [hsplit, Nat.cast_add, add_div]
        rw [← Finset.sum_erase_add _ _ hxS]
        exact add_le_add hrest' hlocal
      · simp only [Finset.not_nonempty_iff_eq_empty] at hS
        subst S
        have hempty :
            (G.induce (((∅ : Finset V) : Set V))).edgeFinset = ∅ := by
          ext e
          induction e using Sym2.ind with
          | _ a b => simp
        rw [hempty]
        simp) S

/-- For a positive threshold `D`, either there is a nonempty induced
minimum-degree-`D` core, or the degree square-root sum pays for all edges at
rate `1 / sqrt D`. -/
theorem core_or_sum_sqrt_degree
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (hD : 0 < D) :
    (∃ S : Finset V, S.Nonempty ∧
      ∀ v ∈ S, D ≤ degreeIn G S v) ∨
    ((#G.edgeFinset : ℕ) : ℝ) / Real.sqrt D ≤
      ∑ v, Real.sqrt (G.degree v : ℝ) := by
  classical
  by_cases hcore : ∃ S : Finset V, S.Nonempty ∧
      ∀ v ∈ S, D ≤ degreeIn G S v
  · exact Or.inl hcore
  · right
    have hdeg : IsDegenerateAtMost G (D - 1) := by
      intro S hS
      push Not at hcore
      obtain ⟨v, hvS, hv⟩ := hcore S hS
      exact ⟨v, hvS, by omega⟩
    have h := induced_edges_div_sqrt_le_sum_sqrt_degree G D hD hdeg Finset.univ
    rw [(induceUnivIso G).card_edgeFinset_eq] at h
    simpa using h

end

end

/-! ### Upstream module `ErdosProblems/Erdos127/BalancedCut.lean` -/

section
open scoped _root_.Sym2
open _root_.Finset

section
open _root_.SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

open _root_.SimpleGraph in
/-- The edges of `G` crossing the vertex cut given by `S`. -/
def _root_.SimpleGraph.cutEdgeFinset (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦
    e ∈ Sym2.fromRel (r := fun u v : V ↦ (u ∈ S) ≠ (v ∈ S)) ⟨fun _ _ ↦ ne_comm.mp⟩

@[simp] lemma _root_.SimpleGraph.mem_cutEdgeFinset_mk (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (u v : V) :
    s(u, v) ∈ G.cutEdgeFinset S ↔ G.Adj u v ∧ ((u ∈ S) ≠ (v ∈ S)) := by
  simp [cutEdgeFinset]

open _root_.SimpleGraph in
lemma _root_.SimpleGraph.edgeFinset_between_compl_eq_cutEdgeFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    (G.between (S : Set V) (S : Set V)ᶜ).edgeFinset = G.cutEdgeFinset S := by
  ext e
  induction e using Sym2.inductionOn with
  | _ u v =>
      simp only [mem_edgeFinset, mem_edgeSet, between_adj, mem_coe, Set.mem_compl_iff,
        mem_cutEdgeFinset_mk]
      tauto

open _root_.SimpleGraph in
omit [Fintype V] [DecidableEq V] in
lemma _root_.SimpleGraph.between_compl_isBipartite (G : SimpleGraph V) (S : Finset V) :
    (G.between (S : Set V) (S : Set V)ᶜ).IsBipartite :=
  G.between_isBipartite disjoint_compl_right

open _root_.SimpleGraph in
private def _root_.SimpleGraph.colorCrosses {q : ℕ} (c : V → Fin q) (A : Finset (Fin q))
    (e : Sym2 V) : Prop :=
  e ∈ Sym2.fromRel (r := fun u v : V ↦ (c u ∈ A) ≠ (c v ∈ A))
    ⟨fun _ _ ↦ ne_comm.mp⟩

omit [Fintype V] [DecidableEq V] in
@[simp] private lemma _root_.SimpleGraph.colorCrosses_mk {q : ℕ} (c : V → Fin q)
    (A : Finset (Fin q)) (u v : V) :
    colorCrosses c A s(u, v) ↔ ((c u ∈ A) ≠ (c v ∈ A)) := by
  simp [colorCrosses]

open _root_.SimpleGraph in
private instance _root_.SimpleGraph.colorCrosses_decidablePred {q : ℕ} (c : V → Fin q)
    (A : Finset (Fin q)) : DecidablePred (colorCrosses c A) := fun e ↦ by
  unfold colorCrosses
  infer_instance

open _root_.SimpleGraph in
private lemma _root_.SimpleGraph.card_powersetCard_filter_mem_notMem {q k : ℕ} (hk : 1 ≤ k)
    {a b : Fin q} (hab : a ≠ b) :
    #((Finset.univ.powersetCard k).filter fun A : Finset (Fin q) ↦ a ∈ A ∧ b ∉ A) =
      (q - 2).choose (k - 1) := by
  have hab' : a ∈ (Finset.univ.erase b : Finset (Fin q)) := by simp [hab]
  have hsingle : ({a} : Finset (Fin q)) ⊆ Finset.univ.erase b := by simpa
  have hcard_single : #({a} : Finset (Fin q)) ≤ k := by simpa using hk
  have heq :
      ((Finset.univ.powersetCard k).filter fun A : Finset (Fin q) ↦ a ∈ A ∧ b ∉ A) =
        (((Finset.univ.erase b).powersetCard k).filter fun A ↦ ({a} : Finset (Fin q)) ⊆ A) := by
    ext A
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, singleton_subset_iff]
    constructor
    · rintro ⟨hcard, ha, hb⟩
      refine ⟨⟨?_, hcard⟩, ha⟩
      intro x hx
      simp only [mem_erase, mem_univ, and_true]
      rintro rfl
      exact hb hx
    · rintro ⟨⟨hsub, hcard⟩, ha⟩
      refine ⟨hcard, ha, ?_⟩
      intro hb
      have := hsub hb
      simp at this
  rw [heq, Finset.card_filter_powersetCard_subset _ _ _ hsingle hcard_single]
  simp [Nat.sub_sub]

open _root_.SimpleGraph in
private lemma _root_.SimpleGraph.card_powersetCard_filter_separates {q k : ℕ} (hk : 1 ≤ k)
    {a b : Fin q} (hab : a ≠ b) :
    #((Finset.univ.powersetCard k).filter fun A : Finset (Fin q) ↦
        (a ∈ A) ≠ (b ∈ A)) = 2 * (q - 2).choose (k - 1) := by
  let L := (Finset.univ.powersetCard k).filter fun A : Finset (Fin q) ↦ a ∈ A ∧ b ∉ A
  let R := (Finset.univ.powersetCard k).filter fun A : Finset (Fin q) ↦ b ∈ A ∧ a ∉ A
  have hsep :
      ((Finset.univ.powersetCard k).filter fun A : Finset (Fin q) ↦
          (a ∈ A) ≠ (b ∈ A)) = L ∪ R := by
    ext A
    simp only [mem_filter, mem_powersetCard_univ, mem_union, L, R]
    tauto
  have hdisj : Disjoint L R := by
    simp only [Finset.disjoint_left, mem_filter, mem_powersetCard_univ, L, R]
    aesop
  rw [hsep, card_union_of_disjoint hdisj,
    card_powersetCard_filter_mem_notMem hk hab,
    card_powersetCard_filter_mem_notMem hk hab.symm]
  omega

open _root_.SimpleGraph in
omit [DecidableEq V] in
private lemma _root_.SimpleGraph.sum_balanced_colorCuts {G : SimpleGraph V} [DecidableRel G.Adj]
    {q k : ℕ} (hk : 1 ≤ k) (c : G.Coloring (Fin q)) :
    ∑ A ∈ (Finset.univ.powersetCard k),
        #(G.edgeFinset.filter (colorCrosses c A)) =
      (2 * (q - 2).choose (k - 1)) * #G.edgeFinset := by
  classical
  calc
    ∑ A ∈ (Finset.univ.powersetCard k),
        #(G.edgeFinset.filter (colorCrosses c A)) =
        ∑ A ∈ (Finset.univ.powersetCard k), ∑ e ∈ G.edgeFinset,
          if colorCrosses c A e then 1 else 0 := by
            apply sum_congr rfl
            intro A hA
            exact (Finset.sum_boole (colorCrosses c A) G.edgeFinset).symm
    _ = ∑ e ∈ G.edgeFinset, ∑ A ∈ (Finset.univ.powersetCard k),
          if colorCrosses c A e then 1 else 0 := by
            rw [Finset.sum_comm]
    _ = ∑ e ∈ G.edgeFinset, (2 * (q - 2).choose (k - 1)) := by
          apply sum_congr rfl
          intro e he
          induction e using Sym2.inductionOn with
          | _ u v =>
              have huv : c u ≠ c v := c.valid (by simpa using he)
              rw [← card_filter]
              exact card_powersetCard_filter_separates hk huv
    _ = (2 * (q - 2).choose (k - 1)) * #G.edgeFinset := by simp [mul_comm]

open _root_.SimpleGraph in
private lemma _root_.SimpleGraph.central_choose_step (n : ℕ) (hn : 1 ≤ n) :
    (2 * n).choose n = 2 * (2 * n - 1).choose (n - 1) := by
  have hrec :
      (2 * n).choose n =
        (2 * n - 1).choose (n - 1) + (2 * n - 1).choose n := by
    have htop : 2 * n - 1 + 1 = 2 * n := by omega
    have hidx : n - 1 + 1 = n := by omega
    simpa only [htop, hidx] using Nat.choose_succ_succ' (2 * n - 1) (n - 1)
  have hsym : (2 * n - 1).choose (n - 1) = (2 * n - 1).choose n := by
    exact Nat.choose_symm_of_eq_add (by omega)
  omega

open _root_.SimpleGraph in
private lemma _root_.SimpleGraph.odd_middle_step_le (n : ℕ) (hn : 1 ≤ n) :
    (2 * n - 1).choose (n - 1) ≤ 2 * (2 * n - 2).choose (n - 1) := by
  by_cases hn1 : n = 1
  · subst n
    norm_num
  have hn2 : 2 ≤ n := by omega
  have hrec :
      (2 * n - 1).choose (n - 1) =
        (2 * n - 2).choose (n - 2) + (2 * n - 2).choose (n - 1) := by
    have htop : 2 * n - 2 + 1 = 2 * n - 1 := by omega
    have hidx : n - 2 + 1 = n - 1 := by omega
    simpa only [htop, hidx] using Nat.choose_succ_succ' (2 * n - 2) (n - 2)
  have hmono :
      (2 * n - 2).choose (n - 2) ≤ (2 * n - 2).choose (n - 1) := by
    have hlt : n - 2 < (2 * n - 2) / 2 := by omega
    have h := Nat.choose_le_succ_of_lt_half_left hlt
    simpa only [show n - 2 + 1 = n - 1 by omega] using h
  omega

open _root_.SimpleGraph in
private lemma _root_.SimpleGraph.balanced_choose_ineq {q : ℕ} (hq : 2 ≤ q) :
    (q + 1) * q.choose (q / 2) ≤
      2 * q * (2 * (q - 2).choose (q / 2 - 1)) := by
  rcases q.even_or_odd' with ⟨n, hqeven | hqodd⟩
  · subst q
    have hn : 1 ≤ n := by omega
    have hdiv : 2 * n / 2 = n := by omega
    rw [hdiv, central_choose_step n hn]
    have hratio := Nat.choose_mul_succ_eq (2 * n - 2) (n - 1)
    have hsub : 2 * n - 2 + 1 - (n - 1) = n := by omega
    have htop : 2 * n - 2 + 1 = 2 * n - 1 := by omega
    rw [hsub, htop] at hratio
    apply Nat.le_of_mul_le_mul_left ?_ hn
    calc
      n * ((2 * n + 1) * (2 * (2 * n - 1).choose (n - 1))) =
          2 * (2 * n + 1) * ((2 * n - 1).choose (n - 1) * n) := by ring
      _ = 2 * (2 * n + 1) * ((2 * n - 2).choose (n - 1) * (2 * n - 1)) := by
            rw [← hratio]
      _ ≤ n * (2 * (2 * n) * (2 * (2 * n - 2).choose (n - 1))) := by
            have hsquare :
                (2 * n + 1) * (2 * n - 1) ≤ (2 * n) * (2 * n) := by
              calc
                (2 * n + 1) * (2 * n - 1) =
                    ((2 * n - 1) + 2) * (2 * n - 1) := by congr 1; omega
                _ ≤ ((2 * n - 1) + 1) * ((2 * n - 1) + 1) := by nlinarith
                _ = (2 * n) * (2 * n) := by congr 1 <;> omega
            have hpoly : 2 * (2 * n + 1) * (2 * n - 1) ≤ 8 * n * n := by
              have h := Nat.mul_le_mul_left 2 hsquare
              convert h using 1 <;> ring
            have hmul := Nat.mul_le_mul_right ((2 * n - 2).choose (n - 1)) hpoly
            convert hmul using 1 <;> ring
  · subst q
    have hn : 1 ≤ n := by omega
    have hdiv : (2 * n + 1) / 2 = n := by omega
    rw [hdiv]
    have hcentral := central_choose_step n hn
    have hratio := Nat.choose_mul_succ_eq (2 * n) n
    have hsub : 2 * n + 1 - n = n + 1 := by omega
    rw [hsub] at hratio
    calc
      (2 * n + 1 + 1) * (2 * n + 1).choose n =
          2 * ((2 * n + 1).choose n * (n + 1)) := by ring
      _ = 2 * ((2 * n).choose n * (2 * n + 1)) := by rw [← hratio]
      _ = 2 * ((2 * (2 * n - 1).choose (n - 1)) * (2 * n + 1)) := by
            rw [hcentral]
      _ ≤ 2 * (2 * n + 1) * (2 * (2 * n + 1 - 2).choose (n - 1)) := by
            apply Eq.le
            rw [show 2 * n + 1 - 2 = 2 * n - 1 by omega]
            ring

open _root_.SimpleGraph in
/-- A proper coloring by at least two colors has a vertex cut containing at least
`(q + 1) / (2q)` of all edges, stated without division.  Surjectivity is included
to match the usual formulation but is not needed for the estimate. -/
theorem _root_.SimpleGraph.exists_cutEdgeFinset_mul_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    {q : ℕ} (hq : 2 ≤ q) (c : G.Coloring (Fin q))
    (_hc : Function.Surjective c) :
    ∃ S : Finset V,
      (q + 1) * #G.edgeFinset ≤ 2 * q * #(G.cutEdgeFinset S) := by
  classical
  let k := q / 2
  let F := (Finset.univ : Finset (Fin q)).powersetCard k
  have hk : 1 ≤ k := by simp only [k]; omega
  have hkq : k ≤ q := by simp only [k]; omega
  have hF : F.Nonempty := by
    apply Finset.powersetCard_nonempty.mpr
    simpa only [card_univ, Fintype.card_fin] using hkq
  have hcoeff := Nat.mul_le_mul_right (#G.edgeFinset) (balanced_choose_ineq hq)
  have hsum := sum_balanced_colorCuts (G := G) hk c
  have htotal :
      #F * ((q + 1) * #G.edgeFinset) ≤
        2 * q * ∑ A ∈ F, #(G.edgeFinset.filter (colorCrosses c A)) := by
    simp only [F, card_powersetCard, card_univ, Fintype.card_fin]
    rw [hsum]
    convert hcoeff using 1 <;> ring
  have havg :
      (∑ A ∈ F, (q + 1) * #G.edgeFinset) ≤
        ∑ A ∈ F, 2 * q * #(G.edgeFinset.filter (colorCrosses c A)) := by
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    exact htotal
  obtain ⟨A, hAF, hA⟩ := Finset.exists_le_of_sum_le hF havg
  let S : Finset V := Finset.univ.filter fun v ↦ c v ∈ A
  have hcut :
      G.cutEdgeFinset S = G.edgeFinset.filter (colorCrosses c A) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ u v => simp [cutEdgeFinset, colorCrosses, S]
  refine ⟨S, ?_⟩
  rw [hcut]
  exact hA

open _root_.SimpleGraph in
/-- Graph-valued form of `exists_cutEdgeFinset_mul_bound`: the selected edges are the
standard bipartite `between S Sᶜ` subgraph of `G`. -/
theorem _root_.SimpleGraph.exists_bipartite_cut_mul_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    {q : ℕ} (hq : 2 ≤ q) (c : G.Coloring (Fin q))
    (hc : Function.Surjective c) :
    ∃ S : Finset V,
      G.between (S : Set V) (S : Set V)ᶜ ≤ G ∧
      (G.between (S : Set V) (S : Set V)ᶜ).IsBipartite ∧
      (q + 1) * #G.edgeFinset ≤
        2 * q * #(G.between (S : Set V) (S : Set V)ᶜ).edgeFinset := by
  obtain ⟨S, hS⟩ := exists_cutEdgeFinset_mul_bound hq c hc
  refine ⟨S, G.between_le, G.between_compl_isBipartite S, ?_⟩
  rw [edgeFinset_between_compl_eq_cutEdgeFinset]
  exact hS

end

end

/-! ### Upstream module `ErdosProblems/Erdos581/DenseCore.lean` -/

section
/-!
# Erdős 581: the dense minimum-degree core

The sampler in this file is completely finite.  From a triangle-free graph
of minimum degree at least `D`, sample `ceil (4M/D)` vertices with
replacement.  Vertices having a sampled neighbour span, for some outcome,
at least three fifths of all edges.  Their first sampled neighbour is a
proper color.  Balanced aggregation of those colors and the induced-cut
extension theorem then produce a cut with a surplus proportional to `D^2`.
-/

open _root_.Finset _root_.Set
open scoped BigOperators

section

/-! ## Counting functions with pointwise restrictions -/

private def AllowedFunctions {alpha : Type u} {beta : alpha → Type v}
    (allowed : ∀ x, Finset (beta x)) :=
  {f : ∀ x, beta x // ∀ x, f x ∈ allowed x}

private def allowedFunctionsEquiv {alpha : Type u} {beta : alpha → Type v}
    (allowed : ∀ x, Finset (beta x)) :
    AllowedFunctions allowed ≃ ∀ x, ↑(allowed x) where
  toFun f x := ⟨f.1 x, f.2 x⟩
  invFun f := ⟨fun x ↦ (f x).1, fun x ↦ (f x).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma card_filter_pointwise_mem {alpha : Type u} {beta : alpha → Type v}
    [Fintype alpha] [Fintype (∀ x, beta x)]
    [∀ x, DecidableEq (beta x)]
    (allowed : ∀ x, Finset (beta x)) :
    ((Finset.univ : Finset (∀ x, beta x)).filter
      (fun f ↦ ∀ x, f x ∈ allowed x)).card = ∏ x, (allowed x).card := by
  classical
  let e : {f : ∀ x, beta x // ∀ x, f x ∈ allowed x} ≃
      ∀ x, ↑(allowed x) :=
    { toFun := fun f x ↦ ⟨f.1 x, f.2 x⟩
      invFun := fun f ↦ ⟨fun x ↦ (f x).1, fun x ↦ (f x).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  calc
    ((Finset.univ : Finset (∀ x, beta x)).filter
        (fun f ↦ ∀ x, f x ∈ allowed x)).card =
        Fintype.card {f : ∀ x, beta x // ∀ x, f x ∈ allowed x} := by
          rw [Fintype.card_subtype]
    _ = Fintype.card (∀ x, ↑(allowed x)) := Fintype.card_congr e
    _ = ∏ x, (allowed x).card := by simp

/-! ## The avoidance inequality -/

private lemma five_mul_sub_pow_le_pow {M d r : ℕ}
    (hr : 0 < r) (hdM : d ≤ M) (hrd : 4 * M ≤ r * d) :
    5 * (M - d) ^ r ≤ M ^ r := by
  let a := M - d
  have had : a + d = M := Nat.sub_add_cancel hdM
  have haM : a ≤ M := Nat.sub_le _ _
  have hfour : 4 * a ≤ r * d := (Nat.mul_le_mul_left 4 haM).trans hrd
  have hrform : r - 1 + 1 = r := by omega
  have hpow : a ^ r = a ^ (r - 1) * a := by
    conv_lhs => rw [← hrform, pow_succ]
  have hmul : 4 * a ^ r ≤ r * a ^ (r - 1) * d := by
    rw [hpow]
    have h := Nat.mul_le_mul_right (a ^ (r - 1)) hfour
    nlinarith
  have hbern : a ^ r + r * a ^ (r - 1) * d ≤ (a + d) ^ r := by
    exact pow_add_mul_le_add_pow (R := ℕ) (by omega) (by omega) r
  rw [had] at hbern
  nlinarith

section Sampling

variable {W : Type u} [Fintype W] [DecidableEq W]
  (K : SimpleGraph W) [DecidableRel K.Adj]

/-- Number of samples in the dense-core argument. -/
def sampleCount (D : ℕ) : ℕ :=
  4 * Fintype.card W ⌈/⌉ D

/-- A vertex is covered when one of the sampled vertices is adjacent to it. -/
def IsCovered {r : ℕ} (omega : Fin r → W) (v : W) : Prop :=
  ∃ i, K.Adj (omega i) v

private noncomputable instance {r : ℕ} (omega : Fin r → W) (v : W) :
    Decidable (IsCovered K omega v) := Classical.propDecidable _

/-- The finset of covered vertices. -/
noncomputable def coveredVertices {r : ℕ} (omega : Fin r → W) : Finset W :=
  Finset.univ.filter (IsCovered K omega)

/-- Edges having both endpoints covered. -/
noncomputable def coveredEdges {r : ℕ} (omega : Fin r → W) :
    Finset (Sym2 W) :=
  K.edgeFinset.filter fun e ↦ e.toFinset ⊆ coveredVertices K omega

omit [DecidableEq W] in
private lemma card_not_neighbor (v : W) :
    ((Finset.univ : Finset W).filter fun z ↦ ¬K.Adj z v).card =
      Fintype.card W - K.degree v := by
  classical
  have heq : ((Finset.univ : Finset W).filter fun z ↦ ¬K.Adj z v) =
      Finset.univ \ K.neighborFinset v := by
    ext z
    simp [SimpleGraph.mem_neighborFinset, K.adj_comm]
  rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, SimpleGraph.card_neighborFinset_eq_degree]

omit [DecidableEq W] in
private lemma card_avoiding_samples (v : W) (r : ℕ) :
    ((Finset.univ : Finset (Fin r → W)).filter
      (fun omega ↦ ∀ i, ¬K.Adj (omega i) v)).card =
      (Fintype.card W - K.degree v) ^ r := by
  classical
  let allowed : Fin r → Finset W := fun _ ↦
    (Finset.univ : Finset W).filter fun z ↦ ¬K.Adj z v
  calc
    ((Finset.univ : Finset (Fin r → W)).filter
        (fun omega ↦ ∀ i, ¬K.Adj (omega i) v)).card =
        ((Finset.univ : Finset (Fin r → W)).filter
          (fun omega ↦ ∀ i, omega i ∈ allowed i)).card := by
            congr 1
            ext omega
            simp [allowed]
    _ = ∏ i, (allowed i).card := by
      simpa only [allowed] using card_filter_pointwise_mem allowed
    _ = (Fintype.card W - K.degree v) ^ r := by
      simp [allowed, card_not_neighbor K v]

omit [DecidableEq W] in
private lemma card_uncovered_samples_le
    {D : ℕ} (hD : 0 < D) (hW : Nonempty W)
    (hmin : ∀ v, D ≤ K.degree v) (v : W) :
    5 * ((Finset.univ : Finset (Fin (sampleCount (W := W) D) → W)).filter
      (fun omega ↦ ¬IsCovered K omega v)).card ≤
      Fintype.card (Fin (sampleCount (W := W) D) → W) := by
  classical
  let M := Fintype.card W
  let r := sampleCount (W := W) D
  have hM : 0 < M := Fintype.card_pos_iff.mpr hW
  have hdegM : K.degree v ≤ M := by
    exact (K.degree_lt_card_verts v).le
  have hrD : 4 * M ≤ r * D := by
    have h : 4 * M ≤ D • (4 * M ⌈/⌉ D) := le_smul_ceilDiv hD
    simpa [r, sampleCount, M, nsmul_eq_mul, mul_comm] using h
  have hr : 0 < r := by
    by_contra hz
    have hr0 : r = 0 := Nat.eq_zero_of_not_pos hz
    rw [hr0, zero_mul] at hrD
    omega
  have hpow := five_mul_sub_pow_le_pow hr hdegM
    ((Nat.mul_le_mul_left r (hmin v)).trans' hrD)
  have hfilter :
      ((Finset.univ : Finset (Fin r → W)).filter
        (fun omega ↦ ¬IsCovered K omega v)).card =
        (M - K.degree v) ^ r := by
    calc
      ((Finset.univ : Finset (Fin r → W)).filter
          (fun omega ↦ ¬IsCovered K omega v)).card =
          ((Finset.univ : Finset (Fin r → W)).filter
            (fun omega ↦ ∀ i, ¬K.Adj (omega i) v)).card := by
              congr 1
              ext omega
              simp [IsCovered]
      _ = (M - K.degree v) ^ r := by
        rw [card_avoiding_samples K v r]
  rw [show sampleCount (W := W) D = r by rfl, hfilter]
  simpa [Fintype.card_fun, Fintype.card_fin, M] using hpow

private lemma three_mul_card_samples_le_five_mul_edge_covered
    {D : ℕ} (hD : 0 < D) (hW : Nonempty W)
    (hmin : ∀ v, D ≤ K.degree v) (e : Sym2 W) :
    3 * Fintype.card (Fin (sampleCount (W := W) D) → W) ≤
      5 * ((Finset.univ : Finset (Fin (sampleCount (W := W) D) → W)).filter
        (fun omega ↦ e.toFinset ⊆ coveredVertices K omega)).card := by
  classical
  induction e using Sym2.inductionOn with
  | _ u v =>
      let Ω : Finset (Fin (sampleCount (W := W) D) → W) := Finset.univ
      let Bu := Ω.filter fun omega ↦ ¬IsCovered K omega u
      let Bv := Ω.filter fun omega ↦ ¬IsCovered K omega v
      let Good := Ω.filter fun omega ↦
        IsCovered K omega u ∧ IsCovered K omega v
      have hBu : 5 * Bu.card ≤ Fintype.card
          (Fin (sampleCount (W := W) D) → W) := by
        simpa [Bu, Ω] using card_uncovered_samples_le K hD hW hmin u
      have hBv : 5 * Bv.card ≤ Fintype.card
          (Fin (sampleCount (W := W) D) → W) := by
        simpa [Bv, Ω] using card_uncovered_samples_le K hD hW hmin v
      have hbad : 5 * (Bu ∪ Bv).card ≤
          2 * Fintype.card (Fin (sampleCount (W := W) D) → W) := by
        have hunion := Finset.card_union_le Bu Bv
        omega
      have hpart : Good.card + (Bu ∪ Bv).card =
          Fintype.card (Fin (sampleCount (W := W) D) → W) := by
        have h := Finset.card_filter_add_card_filter_not
          (s := Ω) (fun omega ↦ IsCovered K omega u ∧ IsCovered K omega v)
        simpa only [Good, Bu, Bv, Ω, not_and_or, Finset.filter_or,
          Finset.card_univ] using h
      have hgood : 3 * Fintype.card
          (Fin (sampleCount (W := W) D) → W) ≤ 5 * Good.card := by
        omega
      simpa [Good, Ω, Sym2.toFinset_mk_eq, coveredVertices,
        Finset.insert_subset_iff] using hgood

/-- Some sampling outcome covers at least three fifths of all edges. -/
theorem exists_many_covered_edges
    {D : ℕ} (hD : 0 < D) (hW : Nonempty W)
    (hmin : ∀ v, D ≤ K.degree v) :
    ∃ omega : Fin (sampleCount (W := W) D) → W,
      3 * K.edgeFinset.card ≤ 5 * (coveredEdges K omega).card := by
  classical
  let Ω : Finset (Fin (sampleCount (W := W) D) → W) := Finset.univ
  let T := Fintype.card (Fin (sampleCount (W := W) D) → W)
  have hdouble :
      (∑ e ∈ K.edgeFinset,
        ((Ω.filter fun omega ↦
          e.toFinset ⊆ coveredVertices K omega).card)) =
        ∑ omega ∈ Ω, (coveredEdges K omega).card := by
    calc
      (∑ e ∈ K.edgeFinset,
          ((Ω.filter fun omega ↦
            e.toFinset ⊆ coveredVertices K omega).card)) =
          ∑ e ∈ K.edgeFinset, ∑ omega ∈ Ω,
            if e.toFinset ⊆ coveredVertices K omega then 1 else 0 := by
              apply Finset.sum_congr rfl
              intro e _he
              exact Finset.sum_boole _ _ |>.symm
      _ = ∑ omega ∈ Ω, ∑ e ∈ K.edgeFinset,
          if e.toFinset ⊆ coveredVertices K omega then 1 else 0 := by
            rw [Finset.sum_comm]
      _ = ∑ omega ∈ Ω, (coveredEdges K omega).card := by
            apply Finset.sum_congr rfl
            intro omega _homega
            simp only [coveredEdges]
            exact Finset.sum_boole _ _
  have hedgeSum :
      (∑ e ∈ K.edgeFinset, 3 * T) ≤
        ∑ e ∈ K.edgeFinset,
          5 * ((Ω.filter fun omega ↦
            e.toFinset ⊆ coveredVertices K omega).card) := by
    apply Finset.sum_le_sum
    intro e he
    simpa [Ω, T] using
      three_mul_card_samples_le_five_mul_edge_covered K hD hW hmin e
  have hsum :
      (∑ omega ∈ Ω, 3 * K.edgeFinset.card) ≤
        ∑ omega ∈ Ω, 5 * (coveredEdges K omega).card := by
    calc
      (∑ omega ∈ Ω, 3 * K.edgeFinset.card) =
          T * (3 * K.edgeFinset.card) := by simp [Ω, T]
      _ = K.edgeFinset.card * (3 * T) := by ring
      _ = ∑ e ∈ K.edgeFinset, 3 * T := by simp
      _ ≤ ∑ e ∈ K.edgeFinset,
          5 * ((Ω.filter fun omega ↦
            e.toFinset ⊆ coveredVertices K omega).card) := hedgeSum
      _ = 5 * (∑ e ∈ K.edgeFinset,
          ((Ω.filter fun omega ↦
            e.toFinset ⊆ coveredVertices K omega).card)) := by
              simp [Finset.mul_sum]
      _ = 5 * (∑ omega ∈ Ω, (coveredEdges K omega).card) := by rw [hdouble]
      _ = ∑ omega ∈ Ω, 5 * (coveredEdges K omega).card := by
            simp [Finset.mul_sum]
  have hΩ : Ω.Nonempty := by simp [Ω]
  obtain ⟨omega, _homega, homega⟩ :=
    Finset.exists_le_of_sum_le hΩ hsum
  exact ⟨omega, homega⟩

omit [DecidableEq W] in
lemma sampleCount_mul_le (D : ℕ) (hD : 0 < D)
    (hDM : D ≤ Fintype.card W) :
    sampleCount (W := W) D * D ≤ 5 * Fintype.card W := by
  rw [sampleCount, Nat.ceilDiv_eq_add_pred_div]
  have hdiv := Nat.div_mul_le_self
    (4 * Fintype.card W + D - 1) D
  omega

omit [DecidableEq W] in
lemma minDegree_mul_card_le_twice_edges (D : ℕ)
    (hmin : ∀ v, D ≤ K.degree v) :
    D * Fintype.card W ≤ 2 * K.edgeFinset.card := by
  calc
    D * Fintype.card W = ∑ _v : W, D := by simp [mul_comm]
    _ ≤ ∑ v : W, K.degree v := by
      exact Finset.sum_le_sum fun v _hv ↦ hmin v
    _ = 2 * K.edgeFinset.card := K.sum_degrees_eq_twice_card_edges

private noncomputable def coveredIndex {r : ℕ} (omega : Fin r → W)
    (v : ↑(coveredVertices K omega)) : Fin r :=
  Classical.choose (by
    have hv : IsCovered K omega v.1 := by
      simpa [coveredVertices] using v.2
    exact hv)

omit [DecidableEq W] [DecidableRel K.Adj] in
private lemma coveredIndex_adj {r : ℕ} (omega : Fin r → W)
    (v : ↑(coveredVertices K omega)) :
    K.Adj (omega (coveredIndex K omega v)) v.1 := by
  exact Classical.choose_spec (by
    have hv : IsCovered K omega v.1 := by
      simpa [coveredVertices] using v.2
    exact hv)

/-- Covered vertices are properly colored by a chosen sampled neighbor. -/
noncomputable def coveredColoring {r : ℕ} (omega : Fin r → W)
    (htri : K.CliqueFree 3) :
    (K.induce (↑(coveredVertices K omega) : Set W)).Coloring (Fin r) :=
  SimpleGraph.Coloring.mk (coveredIndex K omega) (by
    intro u v huv heq
    have hu := coveredIndex_adj K omega u
    have hv := coveredIndex_adj K omega v
    rw [heq] at hu
    have hind := K.isIndepSet_neighborSet_of_triangleFree htri
      (omega (coveredIndex K omega v))
    exact hind hu hv (by
      intro huvEq
      have huvEq' : u = v := Subtype.ext huvEq
      subst v
      simp at huv) (by simpa using huv))

lemma card_coveredEdges {r : ℕ} (omega : Fin r → W) :
    (coveredEdges K omega).card =
      (K.induce (↑(coveredVertices K omega) : Set W)).edgeFinset.card := by
  exact K.card_filter_edgeFinset_toFinset_subset (coveredVertices K omega)

private theorem exists_balanced_cut_compressed
    {X : Type*} [Fintype X] [DecidableEq X]
    (H : SimpleGraph X) [DecidableRel H.Adj]
    {r : ℕ} (c : H.Coloring (Fin r)) (hedge : H.edgeFinset.Nonempty) :
    ∃ q : ℕ, ∃ A : Finset X,
      2 ≤ q ∧ q ≤ r ∧
        (q + 1) * H.edgeFinset.card ≤
          2 * q * (H.cutEdgeFinset A).card := by
  classical
  let C : Finset (Fin r) := Finset.univ.image c
  let q := Fintype.card C
  let eC : C ≃ Fin q := Fintype.equivFin C
  let c' : H.Coloring (Fin q) := SimpleGraph.Coloring.mk
    (fun v ↦ eC ⟨c v, by simp [C]⟩) (by
      intro u v huv heq
      have hsub : (⟨c u, by simp [C]⟩ : C) = ⟨c v, by simp [C]⟩ :=
        eC.injective heq
      exact c.valid huv (congr_arg Subtype.val hsub))
  have hc' : Function.Surjective c' := by
    intro j
    let z : C := eC.symm j
    obtain ⟨v, _hv, hvz⟩ := Finset.mem_image.mp z.property
    refine ⟨v, ?_⟩
    change eC ⟨c v, _⟩ = j
    have hz : (⟨c v, by simp [C]⟩ : C) = z := Subtype.ext hvz
    rw [hz]
    exact eC.apply_symm_apply j
  have hqle : q ≤ r := by
    calc
      q = C.card := by simp [q]
      _ ≤ (Finset.univ : Finset (Fin r)).card := by
        exact Finset.card_le_card (Finset.subset_univ C)
      _ = r := by simp
  have hq : 2 ≤ q := by
    obtain ⟨e, he⟩ := hedge
    induction e using Sym2.inductionOn with
    | _ u v =>
        have huv : H.Adj u v := by
          simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he
        have hne := c.valid huv
        have hsub : ({c u, c v} : Finset (Fin r)) ⊆ C := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> simp [C]
        calc
          2 = ({c u, c v} : Finset (Fin r)).card := by simp [hne]
          _ ≤ C.card := Finset.card_le_card hsub
          _ = q := by simp [q]
  obtain ⟨A, hA⟩ := SimpleGraph.exists_cutEdgeFinset_mul_bound hq c' hc'
  exact ⟨q, A, hq, hqle, hA⟩

omit [DecidableEq W] in
/-- A triangle-free graph of minimum degree at least `D` has a cut whose
surplus over half the edges is at least `D^2 / 200`. -/
theorem exists_cut_denseCore {D : ℕ} (hD : 0 < D) (hW : Nonempty W)
    (htri : K.CliqueFree 3) (hmin : ∀ v, D ≤ K.degree v) :
    ∃ s : Set W,
      (K.edgeFinset.card : ℝ) / 2 + (D : ℝ) ^ 2 / 200 ≤
        ((cutGraph K s).edgeSet.ncard : ℝ) := by
  classical
  let M := Fintype.card W
  let r := sampleCount (W := W) D
  obtain ⟨omega, hcovered⟩ := exists_many_covered_edges K hD hW hmin
  let T := coveredVertices K omega
  let H := K.induce (↑T : Set W)
  let c : H.Coloring (Fin r) := coveredColoring K omega htri
  have hM : 0 < M := Fintype.card_pos_iff.mpr hW
  have hDM : D ≤ M := by
    let v : W := Classical.choice hW
    have hdlt : K.degree v < M := K.degree_lt_card_verts v
    exact (hmin v).trans hdlt.le
  have hhand : D * M ≤ 2 * K.edgeFinset.card := by
    simpa [M] using minDegree_mul_card_le_twice_edges K D hmin
  have hedge : 0 < K.edgeFinset.card := by
    have hprod : 0 < D * M := Nat.mul_pos hD hM
    omega
  have hHcard : H.edgeFinset.card = (coveredEdges K omega).card := by
    simpa [H, T] using (card_coveredEdges K omega).symm
  have hHedge : H.edgeFinset.Nonempty := by
    apply Finset.card_pos.mp
    rw [hHcard]
    omega
  obtain ⟨q, A, hq, hqr, hbalanced⟩ :=
    exists_balanced_cut_compressed H c hHedge
  have hrD : r * D ≤ 5 * M := by
    simpa [r, M] using sampleCount_mul_le (W := W) D hD hDM
  have hcovered' : 3 * K.edgeFinset.card ≤ 5 * H.edgeFinset.card := by
    rwa [hHcard]
  have hcutEq : inducedCutEdges K T A = H.cutEdgeFinset A := by
    ext e
    induction e using Sym2.inductionOn with
    | _ u v =>
        simp [inducedCutEdges, H, cutGraph_adj,
          SimpleGraph.mem_cutEdgeFinset_mk]
  obtain ⟨s, hs⟩ := exists_cut_extending_induced K T A
  have hcoveredR : 3 * (K.edgeFinset.card : ℝ) ≤
      5 * (H.edgeFinset.card : ℝ) := by exact_mod_cast hcovered'
  have hhandR : (D : ℝ) * (M : ℝ) ≤
      2 * (K.edgeFinset.card : ℝ) := by exact_mod_cast hhand
  have hrDR : (r : ℝ) * (D : ℝ) ≤ 5 * (M : ℝ) := by
    exact_mod_cast hrD
  have hqrR : (q : ℝ) ≤ (r : ℝ) := by exact_mod_cast hqr
  have hbalancedR : ((q + 1) : ℝ) * (H.edgeFinset.card : ℝ) ≤
      2 * (q : ℝ) * (H.cutEdgeFinset A).card := by
    exact_mod_cast hbalanced
  have hqR : 0 < (q : ℝ) := by positivity
  have hQD : (q : ℝ) * (D : ℝ) ≤ 5 * (M : ℝ) := by
    calc
      (q : ℝ) * (D : ℝ) ≤ (r : ℝ) * (D : ℝ) := by
        exact mul_le_mul_of_nonneg_right hqrR (by positivity)
      _ ≤ 5 * (M : ℝ) := hrDR
  have hDME : 3 * (D : ℝ) * (M : ℝ) ≤
      10 * (H.edgeFinset.card : ℝ) := by
    nlinarith
  have hQDDM : 3 * (q : ℝ) * (D : ℝ) ^ 2 ≤
      15 * (D : ℝ) * (M : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hQD
      (show 0 ≤ 3 * (D : ℝ) by positivity)
    nlinarith
  have hQDDE : 3 * (q : ℝ) * (D : ℝ) ^ 2 ≤
      50 * (H.edgeFinset.card : ℝ) := by
    nlinarith
  have hbalanceRearranged : (H.edgeFinset.card : ℝ) ≤
      (q : ℝ) * (2 * (H.cutEdgeFinset A).card - H.edgeFinset.card) := by
    nlinarith
  have hQsurplus : 0 ≤
      (q : ℝ) * (2 * (H.cutEdgeFinset A).card - H.edgeFinset.card) :=
    (Nat.cast_nonneg _).trans hbalanceRearranged
  have hcancel : (q : ℝ) * (D : ℝ) ^ 2 ≤
      (q : ℝ) * (100 *
        (2 * (H.cutEdgeFinset A).card - H.edgeFinset.card)) := by
    nlinarith
  have hsurplus : (D : ℝ) ^ 2 / 200 ≤
      (H.cutEdgeFinset A).card - (H.edgeFinset.card : ℝ) / 2 := by
    have hcancel' : (D : ℝ) ^ 2 ≤
        100 * (2 * (H.cutEdgeFinset A).card - H.edgeFinset.card) := by
      nlinarith [hcancel]
    nlinarith
  refine ⟨s, ?_⟩
  rw [hcutEq] at hs
  nlinarith

end Sampling

end

end

/-! ### Upstream module `ErdosProblems/Erdos581/LowerBound.lean` -/

section
/-!
# Erdős 581: the uniform lower bound

This file combines the stable-cut estimate, the peeling dichotomy, and the
dense-core sampler at the threshold `floor (m^(2/5))`.
-/

open _root_.Finset _root_.Set
open scoped BigOperators

section

private lemma sqrt_rpow_two_fifths (m : ℕ) :
    Real.sqrt ((m : ℝ) ^ ((2 : ℝ) / 5)) =
      (m : ℝ) ^ ((1 : ℝ) / 5) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg m)]
  congr 1
  norm_num

private lemma rpow_four_fifths_mul_one_fifth {m : ℕ} (hm : 0 < m) :
    (m : ℝ) ^ ((4 : ℝ) / 5) * (m : ℝ) ^ ((1 : ℝ) / 5) = m := by
  rw [← Real.rpow_add (by positivity : (0 : ℝ) < m)]
  norm_num

private lemma div_sqrt_rpow_two_fifths {m : ℕ} (hm : 0 < m) :
    (m : ℝ) / Real.sqrt ((m : ℝ) ^ ((2 : ℝ) / 5)) =
      (m : ℝ) ^ ((4 : ℝ) / 5) := by
  rw [sqrt_rpow_two_fifths]
  have hpos : 0 < (m : ℝ) ^ ((1 : ℝ) / 5) := Real.rpow_pos_of_pos (by positivity) _
  rw [div_eq_iff hpos.ne']
  simpa [mul_comm] using (rpow_four_fifths_mul_one_fifth (m := m) hm).symm

private lemma rpow_two_fifths_sq (m : ℕ) :
    ((m : ℝ) ^ ((2 : ℝ) / 5)) ^ 2 =
      (m : ℝ) ^ ((4 : ℝ) / 5) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
  norm_num

private lemma floor_two_fifths_pos {m : ℕ} (hm : 0 < m) :
    0 < ⌊(m : ℝ) ^ ((2 : ℝ) / 5)⌋₊ := by
  have hx : (1 : ℝ) ≤ (m : ℝ) ^ ((2 : ℝ) / 5) := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact Real.one_le_rpow hm1 (by norm_num)
  have hfloor : 1 ≤ ⌊(m : ℝ) ^ ((2 : ℝ) / 5)⌋₊ :=
    (Nat.le_floor_iff' (R := ℝ) one_ne_zero).2 (by simpa using hx)
  omega

private lemma floor_two_fifths_le {m : ℕ} :
    (⌊(m : ℝ) ^ ((2 : ℝ) / 5)⌋₊ : ℝ) ≤
      (m : ℝ) ^ ((2 : ℝ) / 5) := by
  exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg m) _)

private lemma floor_sq_bonus {m : ℕ} (hm : 0 < m) :
    ((m : ℝ) ^ ((4 : ℝ) / 5)) / 1024 ≤
      (⌊(m : ℝ) ^ ((2 : ℝ) / 5)⌋₊ : ℝ) ^ 2 / 200 := by
  let x : ℝ := (m : ℝ) ^ ((2 : ℝ) / 5)
  let D : ℕ := ⌊x⌋₊
  have hx1 : 1 ≤ x := by
    dsimp [x]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact Real.one_le_rpow hm1 (by norm_num)
  have hD1 : (1 : ℝ) ≤ D := by
    exact_mod_cast floor_two_fifths_pos hm
  have hxfloor : x < (D : ℝ) + 1 := Nat.lt_floor_add_one x
  have hxpow : x ^ 2 = (m : ℝ) ^ ((4 : ℝ) / 5) := by
    simpa [x] using rpow_two_fifths_sq m
  rw [← hxpow]
  by_cases hx2 : x < 2
  · have hxnonneg : 0 ≤ x := le_trans (by norm_num) hx1
    have hxsq : x ^ 2 < 4 := by nlinarith
    have hDsq : 1 ≤ (D : ℝ) ^ 2 := by nlinarith
    nlinarith
  · have hx2' : 2 ≤ x := le_of_not_gt hx2
    have hhalf : x / 2 ≤ (D : ℝ) := by nlinarith
    have hxnonneg : 0 ≤ x := hx2'.trans' (by norm_num)
    have hDnonneg : 0 ≤ (D : ℝ) := by positivity
    nlinarith [sq_nonneg (x / 2 - (D : ℝ))]

private theorem exists_cut_extending_induced_set
    {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) (A : Set T) :
    ∃ s : Set V,
      (G.edgeFinset.card : ℝ) / 2 +
          ((cutGraph (G.induce (T : Set V)) A).edgeSet.ncard : ℝ) -
          ((G.induce (T : Set V)).edgeFinset.card : ℝ) / 2 ≤
        ((cutGraph G s).edgeSet.ncard : ℝ) := by
  classical
  let Af : Finset T := Finset.univ.filter fun v ↦ v ∈ A
  have hAf : (Af : Set T) = A := by
    ext v
    simp [Af]
  obtain ⟨s, hs⟩ := exists_cut_extending_induced G T Af
  refine ⟨s, ?_⟩
  have hcard : (cutGraph (G.induce (T : Set V)) A).edgeSet.ncard =
      (cutGraph (G.induce (T : Set V)) A).edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hfin : inducedCutEdges G T Af =
      (cutGraph (G.induce (T : Set V)) A).edgeFinset := by
    ext e
    induction e using Sym2.inductionOn with
    | _ u v =>
        simp [inducedCutEdges, hAf, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet]
  rw [hfin] at hs
  rw [hcard]
  exact hs

/-- Uniform graph-level lower bound, with an explicit absolute constant. -/
theorem exists_cut_lower
    {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (htri : G.CliqueFree 3) :
    ∃ s : Set V,
      (G.edgeFinset.card : ℝ) / 2 +
          (G.edgeFinset.card : ℝ) ^ ((4 : ℝ) / 5) / 1024 ≤
        ((cutGraph G s).edgeSet.ncard : ℝ) := by
  classical
  let m := G.edgeFinset.card
  by_cases hm0 : m = 0
  · refine ⟨∅, ?_⟩
    simp [m, hm0, Real.zero_rpow (by norm_num : (4 : ℝ) / 5 ≠ 0)]
  have hm : 0 < m := Nat.pos_of_ne_zero hm0
  let D : ℕ := ⌊(m : ℝ) ^ ((2 : ℝ) / 5)⌋₊
  have hD : 0 < D := by simpa [D] using floor_two_fifths_pos hm
  rcases core_or_sum_sqrt_degree G D hD with hcore | hpeel
  · obtain ⟨T, hT, hmin⟩ := hcore
    let K := G.induce (T : Set V)
    have htriK : K.CliqueFree 3 := by
      rw [SimpleGraph.cliqueFree_induce_iff]
      exact htri.cliqueFreeOn
    have hminK : ∀ v, D ≤ K.degree v := by
      intro v
      rw [degree_induce_finset]
      exact hmin v.1 v.2
    obtain ⟨A, hA⟩ := exists_cut_denseCore K hD hT.to_subtype htriK hminK
    obtain ⟨s, hs⟩ := exists_cut_extending_induced_set G T A
    refine ⟨s, ?_⟩
    have hbonus := floor_sq_bonus hm
    change (m : ℝ) / 2 + (m : ℝ) ^ ((4 : ℝ) / 5) / 1024 ≤ _
    change ((K.edgeFinset.card : ℝ) / 2 + (D : ℝ) ^ 2 / 200 ≤
      ((cutGraph K A).edgeSet.ncard : ℝ)) at hA
    change (m : ℝ) / 2 + ((cutGraph K A).edgeSet.ncard : ℝ) -
      (K.edgeFinset.card : ℝ) / 2 ≤ _ at hs
    simpa [D, m] using (le_trans (by nlinarith [hA, hbonus]) hs)
  · obtain ⟨s, hs⟩ := exists_cut_sqrtDegree G htri
    refine ⟨s, ?_⟩
    have hDle : (D : ℝ) ≤ (m : ℝ) ^ ((2 : ℝ) / 5) := by
      simpa [D] using floor_two_fifths_le (m := m)
    have hsqrtle : Real.sqrt (D : ℝ) ≤
        Real.sqrt ((m : ℝ) ^ ((2 : ℝ) / 5)) := Real.sqrt_le_sqrt hDle
    have hsqrtD : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hD)
    have hdiv : (m : ℝ) /
          Real.sqrt ((m : ℝ) ^ ((2 : ℝ) / 5)) ≤
        (m : ℝ) / Real.sqrt D := by
      exact div_le_div_of_nonneg_left (by positivity) hsqrtD hsqrtle
    have hpowSum : (m : ℝ) ^ ((4 : ℝ) / 5) ≤
        ∑ v, Real.sqrt (G.degree v : ℝ) := by
      calc
        (m : ℝ) ^ ((4 : ℝ) / 5) =
            (m : ℝ) / Real.sqrt ((m : ℝ) ^ ((2 : ℝ) / 5)) :=
              (div_sqrt_rpow_two_fifths hm).symm
        _ ≤ (m : ℝ) / Real.sqrt D := hdiv
        _ ≤ ∑ v, Real.sqrt (G.degree v : ℝ) := by simpa [m] using hpeel
    change (m : ℝ) / 2 + (m : ℝ) ^ ((4 : ℝ) / 5) / 1024 ≤ _
    change (m : ℝ) / 2 + (∑ v, Real.sqrt (G.degree v : ℝ)) / 32 ≤ _ at hs
    nlinarith [Real.rpow_nonneg (Nat.cast_nonneg m) ((4 : ℝ) / 5)]

/-- The lower half of the resolution of Erdős 581. -/
theorem lower_bound (m : ℕ) :
    (m : ℝ) / 2 + (m : ℝ) ^ ((4 : ℝ) / 5) / 1024 ≤ (f m : ℝ) := by
  classical
  let x : ℝ := (m : ℝ) / 2 + (m : ℝ) ^ ((4 : ℝ) / 5) / 1024
  let k : ℕ := ⌈x⌉₊
  have hguarantees : Guarantees m k := by
    intro V _ G htri hmG
    let : DecidableEq V := Classical.decEq V
    let : DecidableRel G.Adj := Classical.decRel _
    obtain ⟨s, hs⟩ := exists_cut_lower G htri
    have hmcard : G.edgeFinset.card = m := by
      calc
        G.edgeFinset.card = G.edgeSet.ncard := by
          rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
        _ = m := hmG
    refine ⟨cutGraph G s, cutGraph_le G s, cutGraph_isBipartite G s, ?_⟩
    exact (Nat.ceil_le (α := ℝ)).2 (by simpa [x, hmcard] using hs)
  have hkf : k ≤ f m := le_f_of_guarantees hguarantees
  calc
    (m : ℝ) / 2 + (m : ℝ) ^ ((4 : ℝ) / 5) / 1024 = x := rfl
    _ ≤ (k : ℝ) := Nat.le_ceil x
    _ ≤ (f m : ℝ) := by exact_mod_cast hkf

end

end

/-! ### Upstream module `ErdosProblems/Erdos581/UpperBlock.lean` -/

section
/-!
# Erdős 581: the finite-field block for the upper bound

This is Kopparty's characteristic-two Cayley graph.  The analytic Fourier
estimate is developed separately; this file proves the exact cardinalities
and triangle-freeness of the block.
-/

open _root_.Finset _root_.Set
open scoped BigOperators _root_.Matrix

namespace UpperBlock

noncomputable section

abbrev F (t : ℕ) := GaloisField 2 (t + 1)

local instance (t : ℕ) : Fintype (F t) := Fintype.ofFinite _
local instance (t : ℕ) : DecidableEq (F t) := Classical.decEq _

def q (t : ℕ) : ℕ := 2 ^ (t + 1)

lemma card_F (t : ℕ) : Fintype.card (F t) = q t := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card (p := 2) (n := t + 1) (by omega)]
  rfl

def tr (t : ℕ) : F t →ₗ[ZMod 2] ZMod 2 := Algebra.trace (ZMod 2) (F t)

lemma zmod_two_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  have hlt : z.val < 2 := ZMod.val_lt z
  have hz : z.val = 0 ∨ z.val = 1 :=
    Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : z.val ≤ 1)
  rcases hz with hz | hz
  · left
    rw [← ZMod.val_eq_zero]
    exact hz
  · right
    apply ZMod.val_injective
    simpa only [ZMod.val_one 2] using hz

lemma exists_trace_one (t : ℕ) : ∃ b : F t, tr t b = 1 := by
  have htr := (traceForm_nondegenerate (ZMod 2) (F t)).1 (1 : F t)
  simp_rw [Algebra.traceForm_apply] at htr
  obtain ⟨b, hb⟩ : ∃ b : F t, tr t (1 * b) ≠ 0 := by
    by_contra h
    push Not at h
    exact one_ne_zero (htr h)
  refine ⟨b, ?_⟩
  have hne : tr t b ≠ 0 := by simpa [tr] using hb
  exact (zmod_two_eq_zero_or_one (tr t b)).resolve_left hne

def traceOneFinset (t : ℕ) : Finset (F t) := Finset.univ.filter fun x ↦ tr t x = 1
def traceZeroFinset (t : ℕ) : Finset (F t) := Finset.univ.filter fun x ↦ tr t x = 0
abbrev traceOne (t : ℕ) := ↥(traceOneFinset t)
abbrev traceZero (t : ℕ) := ↥(traceZeroFinset t)

private noncomputable def traceZeroEquivTraceOne (t : ℕ) :
    traceZero t ≃ traceOne t := by
  let b : F t := Classical.choose (exists_trace_one t)
  have hb : tr t b = 1 := Classical.choose_spec (exists_trace_one t)
  refine
    { toFun := fun x ↦ ⟨x.1 + b, by simpa [traceOneFinset, traceZeroFinset,
          map_add, hb] using x.2⟩
      invFun := fun x ↦ ⟨x.1 + b, by
        have hx : tr t x.1 = 1 := by simpa [traceOneFinset] using x.2
        simp only [traceZeroFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [map_add, hx, hb, CharTwo.add_self_eq_zero]⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        simp only [add_assoc]
        rw [show b + b = 0 by exact CharTwo.add_self_eq_zero b, add_zero]
      right_inv := fun x ↦ by
        apply Subtype.ext
        simp only [add_assoc]
        rw [show b + b = 0 by exact CharTwo.add_self_eq_zero b, add_zero] }

lemma two_mul_card_traceOne (t : ℕ) :
    2 * Fintype.card (traceOne t) = q t := by
  let T : Finset (F t) := traceOneFinset t
  let Z : Finset (F t) := traceZeroFinset t
  have hTZ : T.card = Z.card := by
    have hT : T.card = Fintype.card (traceOne t) := by simp [T]
    have hZ : Z.card = Fintype.card (traceZero t) := by simp [Z]
    rw [hT, hZ, Fintype.card_congr (traceZeroEquivTraceOne t)]
  have hunion : T ∪ Z = Finset.univ := by
    ext x
    simp only [T, Z, traceOneFinset, traceZeroFinset, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro
      trivial
    · intro
      exact (zmod_two_eq_zero_or_one (tr t x)).symm
  have hdisj : Disjoint T Z := by
    simp only [Finset.disjoint_left, T, Z, traceOneFinset, traceZeroFinset,
      Finset.mem_filter, Finset.mem_univ, true_and]
    intro x hx1 hx0
    exact zero_ne_one (hx0.symm.trans hx1)
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, card_F] at hcard
  have hT : T.card = Fintype.card (traceOne t) := by simp [T]
  rw [← hT]
  omega

lemma traceOne_ne_zero {t : ℕ} (x : traceOne t) : x.1 ≠ 0 := by
  intro hx
  have hxmem := x.2
  have : tr t x.1 = 1 := by simpa [traceOneFinset] using hxmem
  rw [hx, map_zero] at this
  exact zero_ne_one this

abbrev V (t : ℕ) := Fin 3 → F t

def generator {t : ℕ} (p : traceOne t × (F t)ˣ) : V t :=
  ![p.1.1 * p.2.1, p.1.1 * p.2.1 ^ 2, p.1.1 * p.2.1 ^ 3]

lemma generator_injective {t : ℕ} : Function.Injective (generator (t := t)) := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  have h1 : x.1 * y.1 = x'.1 * y'.1 := congr_fun h 0
  have h2 : x.1 * y.1 ^ 2 = x'.1 * y'.1 ^ 2 := congr_fun h 1
  have hx : x.1 ≠ 0 := traceOne_ne_zero x
  have hx' : x'.1 ≠ 0 := traceOne_ne_zero x'
  have hy : y.1 ≠ 0 := Units.ne_zero y
  have hy' : y'.1 ≠ 0 := Units.ne_zero y'
  have heqY : y.1 = y'.1 := by
    calc
      y.1 = (x.1 * y.1 ^ 2) / (x.1 * y.1) := by field_simp
      _ = (x'.1 * y'.1 ^ 2) / (x'.1 * y'.1) := by rw [h1, h2]
      _ = y'.1 := by field_simp
  have heqX : x.1 = x'.1 := by
    rw [heqY] at h1
    exact mul_right_cancel₀ hy' h1
  congr
  · exact Subtype.ext heqX
  · exact Units.ext heqY

def generators (t : ℕ) : Finset (V t) :=
  Finset.univ.image generator

lemma card_generators (t : ℕ) :
    (generators t).card = Fintype.card (traceOne t) * (q t - 1) := by
  rw [generators, Finset.card_image_of_injective _ generator_injective]
  rw [Finset.card_univ, Fintype.card_prod]
  have hu : Fintype.card (F t)ˣ = q t - 1 := by
    rw [Fintype.card_units]
    simp [card_F]
  rw [hu]

lemma zero_notMem_generators (t : ℕ) : (0 : V t) ∉ generators t := by
  intro h
  obtain ⟨p, _hp, hp0⟩ := Finset.mem_image.mp h
  have hcoord := congr_fun hp0 0
  simp only [generator, Matrix.cons_val_zero, Pi.zero_apply] at hcoord
  exact mul_ne_zero (traceOne_ne_zero p.1) (Units.ne_zero p.2) hcoord

private lemma generator_sum_ne_zero {t : ℕ}
    (p₁ p₂ p₃ : traceOne t × (F t)ˣ) :
    generator p₁ + generator p₂ + generator p₃ ≠ 0 := by
  intro hsum
  let x₁ : F t := p₁.1.1
  let x₂ : F t := p₂.1.1
  let x₃ : F t := p₃.1.1
  let y₁ : F t := p₁.2.1
  let y₂ : F t := p₂.2.1
  let y₃ : F t := p₃.2.1
  have hx₁ : x₁ ≠ 0 := traceOne_ne_zero p₁.1
  have hx₂ : x₂ ≠ 0 := traceOne_ne_zero p₂.1
  have hx₃ : x₃ ≠ 0 := traceOne_ne_zero p₃.1
  have hy₁ : y₁ ≠ 0 := Units.ne_zero p₁.2
  have hy₂ : y₂ ≠ 0 := Units.ne_zero p₂.2
  have hy₃ : y₃ ≠ 0 := Units.ne_zero p₃.2
  have e1 : x₁ * y₁ + x₂ * y₂ + x₃ * y₃ = 0 := congr_fun hsum 0
  have e2 : x₁ * y₁ ^ 2 + x₂ * y₂ ^ 2 + x₃ * y₃ ^ 2 = 0 := congr_fun hsum 1
  have e3 : x₁ * y₁ ^ 3 + x₂ * y₂ ^ 3 + x₃ * y₃ ^ 3 = 0 := congr_fun hsum 2
  change x₁ * y₁ + x₂ * y₂ + x₃ * y₃ = 0 at e1
  change x₁ * y₁ ^ 2 + x₂ * y₂ ^ 2 + x₃ * y₃ ^ 2 = 0 at e2
  change x₁ * y₁ ^ 3 + x₂ * y₂ ^ 3 + x₃ * y₃ ^ 3 = 0 at e3
  by_cases h12 : y₁ = y₂
  · by_cases h13 : y₁ = y₃
    · have hX : x₁ + x₂ + x₃ = 0 := by
        rw [← h12, ← h13] at e1
        apply mul_right_cancel₀ hy₁
        simpa [add_mul] using e1
      have ht := congr_arg (tr t) hX
      have hx1tr : tr t x₁ = 1 := by simpa [x₁, traceOneFinset] using p₁.1.2
      have hx2tr : tr t x₂ = 1 := by simpa [x₂, traceOneFinset] using p₂.1.2
      have hx3tr : tr t x₃ = 1 := by simpa [x₃, traceOneFinset] using p₃.1.2
      simp only [map_add, map_zero, hx1tr, hx2tr, hx3tr] at ht
      have hone : (1 : ZMod 2) + 1 = 0 := CharTwo.add_self_eq_zero 1
      rw [hone, zero_add] at ht
      exact one_ne_zero ht
    · have hfac : x₃ * y₃ * (y₃ - y₁) = 0 := by
        rw [← h12] at e1 e2
        linear_combination e2 - y₁ * e1
      exact mul_ne_zero (mul_ne_zero hx₃ hy₃) (sub_ne_zero.mpr (Ne.symm h13)) hfac
  · by_cases h13 : y₁ = y₃
    · have hfac : x₂ * y₂ * (y₂ - y₁) = 0 := by
        rw [← h13] at e1 e2
        linear_combination e2 - y₁ * e1
      exact mul_ne_zero (mul_ne_zero hx₂ hy₂) (sub_ne_zero.mpr (Ne.symm h12)) hfac
    · by_cases h23 : y₂ = y₃
      · have hfac : x₁ * y₁ * (y₁ - y₂) = 0 := by
          rw [← h23] at e1 e2
          linear_combination e2 - y₂ * e1
        exact mul_ne_zero (mul_ne_zero hx₁ hy₁) (sub_ne_zero.mpr h12) hfac
      · have hfac : x₁ * y₁ * (y₁ - y₂) * (y₁ - y₃) = 0 := by
          linear_combination e3 - (y₂ + y₃) * e2 + (y₂ * y₃) * e1
        exact mul_ne_zero
          (mul_ne_zero (mul_ne_zero hx₁ hy₁) (sub_ne_zero.mpr h12))
          (sub_ne_zero.mpr h13) hfac

lemma generators_sum_free {t : ℕ} {s₁ s₂ s₃ : V t}
    (h₁ : s₁ ∈ generators t) (h₂ : s₂ ∈ generators t)
    (h₃ : s₃ ∈ generators t) : s₁ + s₂ + s₃ ≠ 0 := by
  obtain ⟨p₁, -, rfl⟩ := Finset.mem_image.mp h₁
  obtain ⟨p₂, -, rfl⟩ := Finset.mem_image.mp h₂
  obtain ⟨p₃, -, rfl⟩ := Finset.mem_image.mp h₃
  exact generator_sum_ne_zero p₁ p₂ p₃

def graph (t : ℕ) : SimpleGraph (V t) where
  Adj u v := u + v ∈ generators t
  symm := ⟨by intro u v h; simpa [add_comm] using h⟩
  loopless := by
    refine ⟨fun u h ↦ zero_notMem_generators t ?_⟩
    simpa [show u + u = 0 by funext i; exact CharTwo.add_self_eq_zero (u i)] using h

local instance graphAdjDecidable (t : ℕ) : DecidableRel (graph t).Adj :=
  fun _ _ ↦ Finset.decidableMem _ _

lemma graph_adj {t : ℕ} (u v : V t) :
    (graph t).Adj u v ↔ u + v ∈ generators t := Iff.rfl

lemma graph_triangleFree (t : ℕ) : (graph t).CliqueFree 3 := by
  intro s hs
  obtain ⟨u, v, w, huv, huw, hvw, _hs⟩ := SimpleGraph.is3Clique_iff.mp hs
  have hwu : (graph t).Adj w u := ((graph t).adj_comm u w).mp huw
  have hsum := generators_sum_free (graph_adj u v |>.mp huv)
    (graph_adj v w |>.mp hvw)
    (graph_adj w u |>.mp hwu)
  apply hsum
  funext i
  simp only [Pi.add_apply, Pi.zero_apply]
  linear_combination CharTwo.add_self_eq_zero (u i) +
    CharTwo.add_self_eq_zero (v i) + CharTwo.add_self_eq_zero (w i)

end

end UpperBlock

end

/-! ### Upstream module `ErdosProblems/Erdos581/FourierCut.lean` -/

section
/-!
# Erdős 581: a finite Fourier cut bound

The lemma in this file is an elementary Rayleigh-quotient argument, proved
directly from the orthogonal character basis of a finite abelian group.
-/

open _root_.Finset _root_.Set _root_.Function _root_.RCLike
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace

section

noncomputable section

private lemma wInner_sum_left {ι κ : Type*} [Fintype ι]
    (s : Finset κ) (F : κ → ι → ℂ) (g : ι → ℂ) :
    ⟪∑ k ∈ s, F k, g⟫ₙ_[ℂ] = ∑ k ∈ s, ⟪F k, g⟫ₙ_[ℂ] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha, ih, RCLike.wInner_add_left]

private lemma wInner_sum_right {ι κ : Type*} [Fintype ι]
    (s : Finset κ) (F : κ → ι → ℂ) (g : ι → ℂ) :
    ⟪g, ∑ k ∈ s, F k⟫ₙ_[ℂ] = ∑ k ∈ s, ⟪g, F k⟫ₙ_[ℂ] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha, ih, RCLike.wInner_add_right]

/-- If a complex linear operator is diagonal with nonnegative real entries
in the finite character basis, then its quadratic form is nonnegative. -/
theorem characterEigenbasis_quadratic_nonneg
    {G : Type*} [AddCommGroup G] [Fintype G]
    (A : (G → ℂ) →ₗ[ℂ] (G → ℂ)) (μ : AddChar G ℂ → ℝ)
    (heig : ∀ ψ : AddChar G ℂ, A ψ = (μ ψ : ℂ) • (ψ : G → ℂ))
    (hμ : ∀ ψ, 0 ≤ μ ψ) (f : G → ℂ) :
    0 ≤ (⟪f, A f⟫ₙ_[ℂ]).re := by
  classical
  let B := AddChar.complexBasis G
  let c : AddChar G ℂ → ℂ := fun ψ ↦ B.repr f ψ
  have hf : (∑ ψ, c ψ • (ψ : G → ℂ)) = f := by
    simpa [B, c, AddChar.complexBasis_apply] using B.sum_repr f
  have hAf : A f = ∑ ψ, (c ψ * (μ ψ : ℂ)) • (ψ : G → ℂ) := by
    rw [← hf, map_sum]
    refine Finset.sum_congr rfl ?_
    intro ψ _
    rw [LinearMap.map_smul, heig]
    ext x
    simp [Pi.smul_apply, mul_assoc]
  have hquad : ⟪f, A f⟫ₙ_[ℂ] =
      ∑ ψ, (starRingEnd ℂ) (c ψ) * c ψ * (μ ψ : ℂ) := by
    rw [hAf, ← hf]
    rw [show ⟪∑ ψ, c ψ • (ψ : G → ℂ),
        ∑ φ, (c φ * (μ φ : ℂ)) • (φ : G → ℂ)⟫ₙ_[ℂ] =
        ∑ ψ, ⟪c ψ • (ψ : G → ℂ),
          ∑ φ, (c φ * (μ φ : ℂ)) • (φ : G → ℂ)⟫ₙ_[ℂ] by
      simpa using wInner_sum_left Finset.univ
        (fun ψ ↦ c ψ • (ψ : G → ℂ))
        (∑ φ, (c φ * (μ φ : ℂ)) • (φ : G → ℂ))]
    simp_rw [show ∀ ψ : AddChar G ℂ,
        ⟪c ψ • (ψ : G → ℂ),
          ∑ φ, (c φ * (μ φ : ℂ)) • (φ : G → ℂ)⟫ₙ_[ℂ] =
        ∑ φ, ⟪c ψ • (ψ : G → ℂ),
          (c φ * (μ φ : ℂ)) • (φ : G → ℂ)⟫ₙ_[ℂ] by
      intro ψ
      simpa using wInner_sum_right Finset.univ
        (fun φ ↦ (c φ * (μ φ : ℂ)) • (φ : G → ℂ))
        (c ψ • (ψ : G → ℂ))]
    simp_rw [RCLike.wInner_smul_left, RCLike.wInner_smul_right,
      AddChar.wInner_cWeight_eq_boole]
    simp [mul_assoc]
  rw [hquad, Complex.re_sum]
  refine Finset.sum_nonneg fun ψ _ ↦ ?_
  rw [← Complex.normSq_eq_conj_mul_self]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  exact mul_nonneg (Complex.normSq_nonneg _) (hμ ψ)

/-- The adjacency-sum operator of a finite simple graph. -/
def adjacencyOperator {G : Type*} [Fintype G] [DecidableEq G]
    (X : SimpleGraph G) [DecidableRel X.Adj] :
    (G → ℂ) →ₗ[ℂ] (G → ℂ) where
  toFun f x := ∑ y ∈ X.neighborFinset x, f y
  map_add' f g := by
    ext x
    simp [Finset.sum_add_distrib]
  map_smul' c f := by
    ext x
    simp [Finset.mul_sum]

@[simp] lemma adjacencyOperator_apply {G : Type*} [Fintype G]
    [DecidableEq G] (X : SimpleGraph G) [DecidableRel X.Adj]
    (f : G → ℂ) (x : G) :
    adjacencyOperator X f x = ∑ y ∈ X.neighborFinset x, f y := rfl

private noncomputable def signFunction {G : Type*} (s : Set G) : G → ℂ := by
  classical
  exact fun x ↦ if x ∈ s then 1 else -1

private lemma signFunction_mul {G : Type*} (s : Set G) (x y : G) :
    signFunction s x * signFunction s y =
      if (x ∈ s) ≠ (y ∈ s) then -1 else 1 := by
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;> simp [signFunction, hx, hy]

private lemma adjacency_quadratic_eq
    {G : Type*} [Fintype G] [DecidableEq G]
    (X : SimpleGraph G) [DecidableRel X.Adj] (s : Set G) :
    (∑ x, signFunction s x * adjacencyOperator X (signFunction s) x) =
      (((2 * X.edgeFinset.card : ℤ) -
        4 * (cutGraph X s).edgeSet.ncard : ℤ) : ℂ) := by
  classical
  let P : Finset (G × G) := Finset.univ.filter fun p ↦ X.Adj p.1 p.2
  let C : Finset (G × G) := P.filter fun p ↦ (p.1 ∈ s) ≠ (p.2 ∈ s)
  have hdouble :
      (∑ x, signFunction s x * adjacencyOperator X (signFunction s) x) =
        ∑ p ∈ P, signFunction s p.1 * signFunction s p.2 := by
    simp only [adjacencyOperator_apply, Finset.mul_sum]
    calc
      (∑ x, ∑ i ∈ X.neighborFinset x, signFunction s x * signFunction s i) =
          ∑ x, ∑ i, if X.Adj x i then
            signFunction s x * signFunction s i else 0 := by
              refine Finset.sum_congr rfl ?_
              intro x _
              rw [← Finset.sum_filter]
              congr 1
              ext i
              simp
      _ = ∑ p : G × G, if X.Adj p.1 p.2 then
            signFunction s p.1 * signFunction s p.2 else 0 := by
              rw [Fintype.sum_prod_type]
      _ = ∑ p ∈ P, signFunction s p.1 * signFunction s p.2 := by
              rw [Finset.sum_filter]
  have hPcard : P.card = 2 * X.edgeFinset.card := by
    simpa [P] using X.two_mul_card_edgeFinset.symm
  have hCcard : C.card = 2 * (cutGraph X s).edgeFinset.card := by
    have h := (cutGraph X s).two_mul_card_edgeFinset.symm
    simpa [C, P, Finset.filter_filter, cutGraph_adj, and_assoc, and_left_comm,
      and_comm] using h
  have hedgecard : (cutGraph X s).edgeFinset.card =
      (cutGraph X s).edgeSet.ncard := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hdouble]
  calc
    (∑ p ∈ P, signFunction s p.1 * signFunction s p.2) =
        ∑ p ∈ P, ((1 : ℂ) - 2 * if (p.1 ∈ s) ≠ (p.2 ∈ s) then 1 else 0) := by
          refine Finset.sum_congr rfl ?_
          intro p hp
          rw [signFunction_mul]
          by_cases hcross : (p.1 ∈ s) ≠ (p.2 ∈ s) <;>
            norm_num [hcross]
    _ = (P.card : ℂ) - 2 * (C.card : ℂ) := by
          rw [Finset.sum_sub_distrib]
          have hone : (∑ _p ∈ P, (1 : ℂ)) = P.card := by simp
          have hind :
              (∑ p ∈ P, (if (p.1 ∈ s) ≠ (p.2 ∈ s) then (1 : ℂ) else 0)) =
                C.card := by
                  rw [← Finset.sum_filter]
                  simp [C]
          rw [hone, ← Finset.mul_sum, hind]
    _ = (((2 * X.edgeFinset.card : ℤ) -
        4 * (cutGraph X s).edgeSet.ncard : ℤ) : ℂ) := by
          rw [hPcard, hCcard, hedgecard]
          push_cast
          ring

/-- Spectral Max-Cut inequality, in the character-diagonal form needed for
the characteristic-two Cayley blocks. -/
theorem cut_le_of_character_eigenvalues
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (X : SimpleGraph G) [DecidableRel X.Adj]
    (eigval : AddChar G ℂ → ℝ) (L : ℝ)
    (heig : ∀ ψ : AddChar G ℂ,
      adjacencyOperator X ψ = (eigval ψ : ℂ) • (ψ : G → ℂ))
    (hlower : ∀ ψ, -L ≤ eigval ψ) (s : Set G) :
    ((cutGraph X s).edgeSet.ncard : ℝ) ≤
      (X.edgeFinset.card : ℝ) / 2 + L * Fintype.card G / 4 := by
  classical
  let A : (G → ℂ) →ₗ[ℂ] (G → ℂ) :=
    adjacencyOperator X + (L : ℂ) • LinearMap.id
  let μ : AddChar G ℂ → ℝ := fun ψ ↦ eigval ψ + L
  have heigA : ∀ ψ : AddChar G ℂ,
      A ψ = (μ ψ : ℂ) • (ψ : G → ℂ) := by
    intro ψ
    ext x
    simp only [A, μ, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, Pi.add_apply, Pi.smul_apply]
    rw [congr_fun (heig ψ) x]
    simp only [Pi.smul_apply]
    push_cast
    ring
  have hμ : ∀ ψ, 0 ≤ μ ψ := by
    intro ψ
    dsimp [μ]
    linarith [hlower ψ]
  let z : G → ℂ := signFunction s
  have hpos : 0 ≤ (⟪z, A z⟫ₙ_[ℂ]).re :=
    characterEigenbasis_quadratic_nonneg A μ heigA hμ z
  have hsum :
      (∑ x, A z x * (starRingEnd ℂ) (z x)) =
        (((2 * X.edgeFinset.card : ℤ) -
          4 * (cutGraph X s).edgeSet.ncard : ℤ) : ℂ) +
            (L : ℂ) * Fintype.card G := by
    have hadj := adjacency_quadratic_eq X s
    change (∑ x, A z x * (starRingEnd ℂ) (z x)) = _
    calc
      (∑ x, A z x * (starRingEnd ℂ) (z x)) =
          (∑ x, signFunction s x *
            adjacencyOperator X (signFunction s) x) +
              ∑ _x : G, (L : ℂ) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl ?_
                intro x _
                by_cases hx : x ∈ s <;>
                  simp [A, z, signFunction, hx, mul_add, mul_comm]
      _ = (((2 * X.edgeFinset.card : ℤ) -
          4 * (cutGraph X s).edgeSet.ncard : ℤ) : ℂ) +
            (L : ℂ) * Fintype.card G := by
              rw [hadj]
              simp
              ring
  have hinner : (⟪z, A z⟫ₙ_[ℂ]).re =
      (Fintype.card G : ℝ)⁻¹ *
        ((2 * X.edgeFinset.card : ℝ) -
          4 * (cutGraph X s).edgeSet.ncard + L * Fintype.card G) := by
    rw [RCLike.wInner_cWeight_eq_expect, Fintype.expect_eq_sum_div_card]
    simp only [RCLike.inner_apply]
    rw [hsum]
    simp only [div_eq_inv_mul, Complex.mul_re, Complex.inv_re,
      Complex.natCast_re, Complex.natCast_im, Complex.add_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    norm_num
  rw [hinner] at hpos
  have hn : 0 < (Fintype.card G : ℝ) := by positivity
  have hmain : 0 ≤ (2 * X.edgeFinset.card : ℝ) -
      4 * (cutGraph X s).edgeSet.ncard + L * Fintype.card G := by
    exact nonneg_of_mul_nonneg_left (by simpa [mul_comm] using hpos) (inv_pos.mpr hn)
  nlinarith

end

end

end

/-! ### Upstream module `ErdosProblems/Erdos581/UpperSpectrum.lean` -/

section
/-!
# Erdős 581: spectrum of the characteristic-two block
-/

open _root_.Finset _root_.Set
open scoped BigOperators ComplexConjugate

namespace UpperBlock

noncomputable section

local instance (t : ℕ) : Fintype (F t) := Fintype.ofFinite _
local instance (t : ℕ) : DecidableEq (F t) := Classical.decEq _

lemma stdAddChar_two_zero : ZMod.stdAddChar (N := 2) 0 = (1 : ℂ) := by simp

lemma stdAddChar_two_one : ZMod.stdAddChar (N := 2) 1 = (-1 : ℂ) := by
  rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) by norm_num,
    ZMod.stdAddChar_coe]
  norm_num
  rw [show (2 : ℂ) * Real.pi * Complex.I / 2 = Real.pi * Complex.I by ring]
  exact Complex.exp_pi_mul_I

private def traceMulAddHom (t : ℕ) (z : F t) : F t →+ ZMod 2 where
  toFun x := tr t (x * z)
  map_zero' := by simp
  map_add' x y := by simp [add_mul]

def fieldChar (t : ℕ) (z : F t) : AddChar (F t) ℂ :=
  (ZMod.stdAddChar (N := 2)).compAddMonoidHom (traceMulAddHom t z)

@[simp] lemma fieldChar_apply (t : ℕ) (z x : F t) :
    fieldChar t z x = ZMod.stdAddChar (N := 2) (tr t (x * z)) := rfl

private lemma exists_trace_mul_ne_zero {t : ℕ} {z : F t} (hz : z ≠ 0) :
    ∃ x : F t, tr t (x * z) ≠ 0 := by
  have htr := (traceForm_nondegenerate (ZMod 2) (F t)).1 z
  simp_rw [Algebra.traceForm_apply] at htr
  by_contra h
  push Not at h
  apply hz
  apply htr
  intro x
  simpa [mul_comm, tr] using h x

private lemma fieldChar_ne_one {t : ℕ} {z : F t} (hz : z ≠ 0) :
    fieldChar t z ≠ 1 := by
  obtain ⟨x, hx⟩ := exists_trace_mul_ne_zero hz
  intro h
  have hpoint := DFunLike.congr_fun h x
  have htrace : tr t (x * z) = 1 :=
    (zmod_two_eq_zero_or_one _).resolve_left hx
  simp only [fieldChar_apply, htrace, stdAddChar_two_one] at hpoint
  norm_num at hpoint

lemma sum_fieldChar (t : ℕ) (z : F t) :
    ∑ x : F t, fieldChar t z x = if z = 0 then (q t : ℂ) else 0 := by
  classical
  by_cases hz : z = 0
  · subst z
    simp [fieldChar, traceMulAddHom, card_F]
  · rw [if_neg hz]
    exact AddChar.sum_eq_zero_of_ne_one (fieldChar_ne_one hz)

def traceOneCharSum (t : ℕ) (z : F t) : ℂ :=
  ∑ x : traceOne t, fieldChar t z x.1

private lemma sum_filter_traceOne (t : ℕ) (z : F t) :
    (∑ x : F t, if tr t x = 1 then fieldChar t z x else 0) =
      traceOneCharSum t z := by
  classical
  let T := traceOneFinset t
  calc
    (∑ x : F t, if tr t x = 1 then fieldChar t z x else 0) =
        ∑ x ∈ T, fieldChar t z x := by
          rw [← Finset.sum_filter]
          rfl
    _ = ∑ x : traceOne t, fieldChar t z x.1 := by
      apply Finset.sum_subtype T
      intro x
      simp [T, traceOneFinset]

private lemma fieldChar_add_one (t : ℕ) (z x : F t) :
    fieldChar t (z + 1) x = fieldChar t z x -
      2 * if tr t x = 1 then fieldChar t z x else 0 := by
  have harg : tr t (x * (z + 1)) = tr t (x * z) + tr t x := by
    simp [mul_add]
  rw [fieldChar_apply, harg, ZMod.stdAddChar.map_add_eq_mul]
  rcases zmod_two_eq_zero_or_one (tr t x) with hx | hx
  · simp [hx]
  · simp [hx, stdAddChar_two_one]
    ring

private lemma traceOneCharSum_zero_of_ne {t : ℕ} {z : F t}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) : traceOneCharSum t z = 0 := by
  have hzp : z + 1 ≠ 0 := by
    intro h
    have : z = 1 := by
      have := congrArg (fun w : F t ↦ w + 1) h
      simpa [add_assoc, CharTwo.add_self_eq_zero] using this
    exact hz1 this
  have hA := sum_fieldChar t z
  have hB := sum_fieldChar t (z + 1)
  rw [if_neg hz0] at hA
  rw [if_neg hzp] at hB
  have hrel : (∑ x : F t, fieldChar t (z + 1) x) =
      (∑ x : F t, fieldChar t z x) - 2 * traceOneCharSum t z := by
    simp_rw [fieldChar_add_one]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_filter_traceOne]
  rw [hA, hB] at hrel
  have hm : (2 : ℂ) * traceOneCharSum t z = 0 := by
    have hn : -((2 : ℂ) * traceOneCharSum t z) = 0 := by simpa using hrel.symm
    exact neg_eq_zero.mp hn
  exact (mul_eq_zero.mp hm).resolve_left (by norm_num)

lemma traceOneCharSum_eq (t : ℕ) (z : F t) :
    traceOneCharSum t z =
      if z = 0 then (Fintype.card (traceOne t) : ℂ)
      else if z = 1 then -(Fintype.card (traceOne t) : ℂ) else 0 := by
  classical
  by_cases hz0 : z = 0
  · subst z
    simp [traceOneCharSum, fieldChar, traceMulAddHom]
  · rw [if_neg hz0]
    by_cases hz1 : z = 1
    · subst z
      rw [if_pos rfl]
      simp only [traceOneCharSum, fieldChar_apply]
      have hx (x : traceOne t) : tr t (x.1 * (1 : F t)) = 1 := by
        simpa [traceOneFinset] using x.2
      simp_rw [hx, stdAddChar_two_one]
      simp
    · rw [if_neg hz1]
      exact traceOneCharSum_zero_of_ne hz0 hz1

def pairingAddHom (t : ℕ) (a : V t) : V t →+ ZMod 2 where
  toFun v := tr t (∑ i, a i * v i)
  map_zero' := by simp
  map_add' u v := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, map_add]

def chi (t : ℕ) (a : V t) : AddChar (V t) ℂ :=
  (ZMod.stdAddChar (N := 2)).compAddMonoidHom (pairingAddHom t a)

@[simp] lemma chi_apply (t : ℕ) (a v : V t) :
    chi t a v = ZMod.stdAddChar (N := 2) (tr t (∑ i, a i * v i)) := rfl

private lemma pairing_single (t : ℕ) (a : V t) (i : Fin 3) (x : F t) :
    tr t (∑ j, a j * (Pi.single i x : V t) j) = tr t (a i * x) := by
  classical
  congr 1
  simp [Pi.single_apply]

lemma chi_injective (t : ℕ) : Function.Injective (chi t) := by
  intro a b hab
  funext i
  have hzero : ∀ x : F t, tr t ((a i - b i) * x) = 0 := by
    intro x
    have hpoint := DFunLike.congr_fun hab (Pi.single i x : V t)
    simp only [chi_apply, pairing_single] at hpoint
    have heq : tr t (a i * x) = tr t (b i * x) :=
      ZMod.injective_stdAddChar hpoint
    rw [sub_mul, map_sub, heq, sub_self]
  have htr := (traceForm_nondegenerate (ZMod 2) (F t)).1 (a i - b i)
  simp_rw [Algebra.traceForm_apply] at htr
  have : a i - b i = 0 := htr hzero
  exact sub_eq_zero.mp this

lemma chi_surjective (t : ℕ) : Function.Surjective (chi t) := by
  have hcard : Fintype.card (V t) = Fintype.card (AddChar (V t) ℂ) :=
    AddChar.card_eq.symm
  exact (Fintype.bijective_iff_injective_and_card (chi t)).2
    ⟨chi_injective t, hcard⟩ |>.2

def cubicValue {t : ℕ} (a : V t) (y : F t) : F t :=
  a (0 : Fin 3) * y + a (1 : Fin 3) * y ^ 2 + a (2 : Fin 3) * y ^ 3

def cubicPolynomial {t : ℕ} (a : V t) : Polynomial (F t) :=
  Polynomial.C (a (2 : Fin 3)) * Polynomial.X ^ 3 +
    Polynomial.C (a (1 : Fin 3)) * Polynomial.X ^ 2 +
      Polynomial.C (a (0 : Fin 3)) * Polynomial.X + Polynomial.C 0

@[simp] lemma eval_cubicPolynomial {t : ℕ} (a : V t) (y : F t) :
    (cubicPolynomial a).eval y = cubicValue a y := by
  simp [cubicPolynomial, cubicValue]
  ring

private lemma cubicPolynomial_sub_one_ne_zero {t : ℕ} (a : V t) :
    cubicPolynomial a - Polynomial.C 1 ≠ 0 := by
  intro h
  have hc := congrArg (fun p : Polynomial (F t) ↦ p.coeff 0) h
  simp [cubicPolynomial] at hc

lemma card_units_cubicValue_eq_one_le_three {t : ℕ} (a : V t) :
    (Finset.univ.filter fun y : (F t)ˣ ↦ cubicValue a y.1 = 1).card ≤ 3 := by
  classical
  let Y : Finset (F t)ˣ :=
    Finset.univ.filter fun y : (F t)ˣ ↦ cubicValue a y.1 = 1
  let R : Finset (F t) := (cubicPolynomial a - Polynomial.C 1).roots.toFinset
  have himage : (Y.image fun y : (F t)ˣ ↦ (y.1 : F t)).card = Y.card := by
    rw [Finset.card_image_of_injective]
    intro x y h
    exact Units.ext h
  have hsub : Y.image (fun y : (F t)ˣ ↦ (y.1 : F t)) ⊆ R := by
    intro y hy
    obtain ⟨u, huY, rfl⟩ := Finset.mem_image.mp hy
    have hu : cubicValue a u.1 = 1 := by simpa [Y] using huY
    simp only [R, Multiset.mem_toFinset, Polynomial.mem_roots_sub_C']
    exact ⟨by
      intro heq
      exact cubicPolynomial_sub_one_ne_zero a (sub_eq_zero.mpr heq), by
        simpa using hu⟩
  have hR : R.card ≤ 3 := by
    calc
      R.card ≤ (cubicPolynomial a - Polynomial.C 1).roots.card := by
        exact Multiset.toFinset_card_le _
      _ ≤ (cubicPolynomial a - Polynomial.C 1).natDegree :=
        Polynomial.card_roots' _
      _ ≤ 3 := by
        apply (Polynomial.natDegree_sub_le _ _).trans
        apply max_le
        · simpa [cubicPolynomial] using
            (Polynomial.natDegree_cubic_le (a := a (2 : Fin 3))
              (b := a (1 : Fin 3)) (c := a (0 : Fin 3)) (d := (0 : F t)))
        · simp
  change Y.card ≤ 3
  rw [← himage]
  exact (Finset.card_le_card hsub).trans hR

lemma chi_generator {t : ℕ} (a : V t) (p : traceOne t × (F t)ˣ) :
    chi t a (generator p) = fieldChar t (cubicValue a p.2.1) p.1.1 := by
  simp only [chi_apply, fieldChar_apply, generator, cubicValue]
  congr 2
  simp [Fin.sum_univ_succ]
  ring

def eigenvalue (t : ℕ) (ψ : AddChar (V t) ℂ) : ℝ :=
  (∑ s ∈ generators t, ψ s).re

private lemma sum_generators_chi (t : ℕ) (a : V t) :
    ∑ s ∈ generators t, chi t a s =
      ∑ y : (F t)ˣ, traceOneCharSum t (cubicValue a y.1) := by
  classical
  rw [generators, Finset.sum_image]
  · rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    simp_rw [chi_generator]
    rfl
  · exact fun _ _ _ _ h ↦ generator_injective h

lemma eigenvalue_lower (t : ℕ) (ψ : AddChar (V t) ℂ) :
    -(3 * q t : ℝ) ≤ eigenvalue t ψ := by
  classical
  obtain ⟨a, rfl⟩ := chi_surjective t ψ
  rw [eigenvalue, sum_generators_chi, Complex.re_sum]
  let Y : Finset (F t)ˣ :=
    Finset.univ.filter fun y : (F t)ˣ ↦ cubicValue a y.1 = 1
  have hY : Y.card ≤ 3 := by
    simpa [Y] using card_units_cubicValue_eq_one_le_three a
  have hterm (y : (F t)ˣ) :
      -((Fintype.card (traceOne t) : ℝ) *
          if cubicValue a y.1 = 1 then 1 else 0) ≤
        (traceOneCharSum t (cubicValue a y.1)).re := by
    rw [traceOneCharSum_eq]
    by_cases h0 : cubicValue a y.1 = 0
    · simp [h0]
    · by_cases h1 : cubicValue a y.1 = 1
      · simp [h1]
      · simp [h0, h1]
  have hsum := Finset.sum_le_sum fun y (_hy : y ∈ (Finset.univ : Finset (F t)ˣ)) ↦ hterm y
  have hindicator :
      (∑ y : (F t)ˣ, (if cubicValue a y.1 = 1 then (1 : ℝ) else 0)) = Y.card := by
    simp [Y]
  have hleft :
      (∑ y : (F t)ˣ, -((Fintype.card (traceOne t) : ℝ) *
          if cubicValue a y.1 = 1 then 1 else 0)) =
        -(Fintype.card (traceOne t) : ℝ) * Y.card := by
    calc
      _ = ∑ y : (F t)ˣ, -(Fintype.card (traceOne t) : ℝ) *
          (if cubicValue a y.1 = 1 then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro y _
            ring
      _ = -(Fintype.card (traceOne t) : ℝ) *
          (∑ y : (F t)ˣ, (if cubicValue a y.1 = 1 then 1 else 0)) := by
            rw [Finset.mul_sum]
      _ = _ := by rw [hindicator]
  rw [hleft] at hsum
  have htwo : (2 : ℝ) * Fintype.card (traceOne t) = q t := by
    exact_mod_cast two_mul_card_traceOne t
  have hYreal : (Y.card : ℝ) ≤ 3 := by exact_mod_cast hY
  have hcardnonneg : 0 ≤ (Fintype.card (traceOne t) : ℝ) := by positivity
  calc
    -(3 * q t : ℝ) ≤ -(Fintype.card (traceOne t) : ℝ) * Y.card := by
      nlinarith
    _ ≤ ∑ y : (F t)ˣ, (traceOneCharSum t (cubicValue a y.1)).re := by
      simpa [mul_assoc] using hsum

private lemma addChar_apply_eq_one_or_neg_one {t : ℕ}
    (ψ : AddChar (V t) ℂ) (v : V t) : ψ v = 1 ∨ ψ v = -1 := by
  apply sq_eq_one_iff.mp
  rw [pow_two, ← ψ.map_add_eq_mul]
  rw [show v + v = 0 by
    funext i
    exact CharTwo.add_self_eq_zero (v i)]
  exact ψ.map_zero_eq_one

private lemma sum_generators_eq_ofReal_eigenvalue (t : ℕ)
    (ψ : AddChar (V t) ℂ) :
    ∑ s ∈ generators t, ψ s = (eigenvalue t ψ : ℂ) := by
  apply Complex.ext
  · rfl
  · simp only [Complex.ofReal_im, eigenvalue]
    rw [Complex.im_sum]
    apply Finset.sum_eq_zero
    intro s hs
    rcases addChar_apply_eq_one_or_neg_one ψ s with h | h <;> simp [h]

local instance graphAdjDecidable' (t : ℕ) : DecidableRel (graph t).Adj :=
  fun _ _ ↦ Finset.decidableMem _ _

private lemma neighborFinset_graph (t : ℕ) (v : V t) :
    (graph t).neighborFinset v = (generators t).image fun s ↦ v + s := by
  classical
  ext w
  simp only [SimpleGraph.mem_neighborFinset, graph_adj, Finset.mem_image]
  constructor
  · intro h
    refine ⟨v + w, h, ?_⟩
    funext i
    simp only [Pi.add_apply]
    linear_combination CharTwo.add_self_eq_zero (v i)
  · rintro ⟨s, hs, rfl⟩
    simpa [show v + (v + s) = s by
      funext i
      simp only [Pi.add_apply]
      linear_combination CharTwo.add_self_eq_zero (v i)] using hs

lemma adjacencyOperator_chi_eigen (t : ℕ) (ψ : AddChar (V t) ℂ) :
    adjacencyOperator (graph t) ψ =
      (eigenvalue t ψ : ℂ) • (ψ : V t → ℂ) := by
  ext v
  rw [adjacencyOperator_apply, neighborFinset_graph]
  rw [Finset.sum_image]
  · simp_rw [ψ.map_add_eq_mul]
    rw [← Finset.mul_sum, sum_generators_eq_ofReal_eigenvalue]
    simp [Pi.smul_apply, mul_comm]
  · intro x hx y hy hxy
    exact add_left_cancel hxy

lemma card_V (t : ℕ) : Fintype.card (V t) = q t ^ 3 := by
  simp [V, card_F]

lemma degree_graph (t : ℕ) (v : V t) :
    (graph t).degree v = Fintype.card (traceOne t) * (q t - 1) := by
  rw [SimpleGraph.degree, neighborFinset_graph, Finset.card_image_of_injective,
    card_generators]
  intro x y h
  exact add_left_cancel h

def blockEdges (t : ℕ) : ℕ := q t ^ 4 * (q t - 1) / 4

lemma card_edgeFinset_graph (t : ℕ) :
    (graph t).edgeFinset.card = blockEdges t := by
  have hhand := (graph t).sum_degrees_eq_twice_card_edges
  simp_rw [degree_graph] at hhand
  rw [Finset.sum_const, Finset.card_univ, card_V] at hhand
  simp only [nsmul_eq_mul] at hhand
  change q t ^ 3 * (Fintype.card (traceOne t) * (q t - 1)) =
    2 * (graph t).edgeFinset.card at hhand
  have htrace := two_mul_card_traceOne t
  have hprod : q t ^ 4 * (q t - 1) = 4 * (graph t).edgeFinset.card := by
    calc
      q t ^ 4 * (q t - 1) =
          2 * (q t ^ 3 * (Fintype.card (traceOne t) * (q t - 1))) := by
            rw [← htrace]
            ring
      _ = 2 * (2 * (graph t).edgeFinset.card) := by rw [hhand]
      _ = 4 * (graph t).edgeFinset.card := by ring
  rw [blockEdges, hprod]
  omega

lemma four_mul_blockEdges (t : ℕ) :
    4 * blockEdges t = q t ^ 4 * (q t - 1) := by
  rw [← card_edgeFinset_graph]
  have hhand := (graph t).sum_degrees_eq_twice_card_edges
  simp_rw [degree_graph] at hhand
  rw [Finset.sum_const, Finset.card_univ, card_V] at hhand
  simp only [nsmul_eq_mul] at hhand
  change q t ^ 3 * (Fintype.card (traceOne t) * (q t - 1)) =
    2 * (graph t).edgeFinset.card at hhand
  have htrace := two_mul_card_traceOne t
  calc
    4 * (graph t).edgeFinset.card =
        2 * (q t ^ 3 * (Fintype.card (traceOne t) * (q t - 1))) := by
          omega
    _ = q t ^ 4 * (q t - 1) := by
          rw [← htrace]
          ring

lemma q_succ (t : ℕ) : q (t + 1) = 2 * q t := by
  simp [q, pow_succ]
  ring

lemma two_le_q (t : ℕ) : 2 ≤ q t := by
  have hp : 0 < 2 ^ t := pow_pos (by omega) _
  simp [q, pow_succ]
  omega

lemma blockEdges_pos (t : ℕ) : 0 < blockEdges t := by
  have hq := two_le_q t
  have hfour := four_mul_blockEdges t
  have hpow : 0 < q t ^ 4 := pow_pos (by omega) _
  have hsub : 0 < q t - 1 := by omega
  have : 0 < q t ^ 4 * (q t - 1) := Nat.mul_pos hpow hsub
  omega

lemma blockEdges_ratio_lower (t : ℕ) :
    32 * blockEdges t ≤ blockEdges (t + 1) := by
  have hq := two_le_q t
  have hs := q_succ t
  have h0 := four_mul_blockEdges t
  have h1 := four_mul_blockEdges (t + 1)
  rw [hs] at h1
  have hb : 32 * (q t - 1) ≤ 16 * (2 * q t - 1) := by omega
  have hmul := Nat.mul_le_mul_left (q t ^ 4) hb
  nlinarith

lemma blockEdges_ratio_upper (t : ℕ) :
    blockEdges (t + 1) ≤ 48 * blockEdges t := by
  have hq := two_le_q t
  have hs := q_succ t
  have h0 := four_mul_blockEdges t
  have h1 := four_mul_blockEdges (t + 1)
  rw [hs] at h1
  have hb : 16 * (2 * q t - 1) ≤ 48 * (q t - 1) := by omega
  have hmul := Nat.mul_le_mul_left (q t ^ 4) hb
  nlinarith

theorem cut_graph_le_raw (t : ℕ) (s : Set (V t)) :
    ((cutGraph (graph t) s).edgeSet.ncard : ℝ) ≤
      ((graph t).edgeFinset.card : ℝ) / 2 +
        (3 * q t : ℝ) * Fintype.card (V t) / 4 := by
  apply cut_le_of_character_eigenvalues (graph t) (eigenvalue t) (3 * q t)
  · exact adjacencyOperator_chi_eigen t
  · exact eigenvalue_lower t

theorem cut_graph_le_q (t : ℕ) (s : Set (V t)) :
    ((cutGraph (graph t) s).edgeSet.ncard : ℝ) ≤
      (blockEdges t : ℝ) / 2 + 3 * (q t : ℝ) ^ 4 / 4 := by
  have h := cut_graph_le_raw t s
  rw [card_edgeFinset_graph, card_V] at h
  norm_num [Nat.cast_pow] at h ⊢
  nlinarith

end

end UpperBlock

end

/-! ### Upstream module `ErdosProblems/Erdos581/UpperPadding.lean` -/

section
/-!
# Erdős 581: exact-edge padding for the upper witness
-/

open _root_.Finset _root_.Set
open scoped BigOperators

section

noncomputable section

/-- A triangle-free graph with exactly `m` edges whose every cut has surplus
at most `B` over half its edges. -/
def HasUpperWitness (m : ℕ) (B : ℝ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    G.CliqueFree 3 ∧ G.edgeSet.ncard = m ∧
      ∀ s : Set V, ((cutGraph G s).edgeSet.ncard : ℝ) ≤ (m : ℝ) / 2 + B

private lemma ncard_edgeSet_sum
    {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).edgeSet.ncard = G.edgeSet.ncard + H.edgeSet.ncard := by
  calc
    (G ⊕g H).edgeSet.ncard = Nat.card (G ⊕g H).edgeSet := by simp
    _ = Nat.card (G.edgeSet ⊕ H.edgeSet) :=
      Nat.card_congr SimpleGraph.edgeSetSumEquiv
    _ = Nat.card G.edgeSet + Nat.card H.edgeSet := Nat.card_sum
    _ = G.edgeSet.ncard + H.edgeSet.ncard := by simp

private lemma cliqueFree_sum_three
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.CliqueFree 3) (hH : H.CliqueFree 3) :
    (G ⊕g H).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨u, v, w, huv, huw, hvw, hset⟩ := SimpleGraph.is3Clique_iff.mp hs
  cases u with
  | inl u =>
      cases v with
      | inl v =>
          cases w with
          | inl w =>
              apply hG {u, v, w}
              exact SimpleGraph.is3Clique_iff.mpr ⟨u, v, w, huv, huw, hvw, rfl⟩
          | inr w => simp at huw
      | inr v => simp at huv
  | inr u =>
      cases v with
      | inl v => simp at huv
      | inr v =>
          cases w with
          | inl w => simp at huw
          | inr w =>
              apply hH {u, v, w}
              exact SimpleGraph.is3Clique_iff.mpr ⟨u, v, w, huv, huw, hvw, rfl⟩

private lemma cutGraph_sum
    {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (s : Set (V ⊕ W)) :
    cutGraph (G ⊕g H) s =
      cutGraph G {v | Sum.inl v ∈ s} ⊕g cutGraph H {w | Sum.inr w ∈ s} := by
  ext (u | u) (v | v) <;> simp [cutGraph_adj]

lemma HasUpperWitness.add {m n : ℕ} {B C : ℝ}
    (hm : HasUpperWitness m B) (hn : HasUpperWitness n C) :
    HasUpperWitness (m + n) (B + C) := by
  classical
  rcases hm with ⟨V, iV, G, htriG, hedgeG, hcutG⟩
  rcases hn with ⟨W, iW, H, htriH, hedgeH, hcutH⟩
  let : Fintype V := iV
  let : Fintype W := iW
  refine ⟨V ⊕ W, inferInstance, G ⊕g H, cliqueFree_sum_three htriG htriH, ?_, ?_⟩
  · rw [ncard_edgeSet_sum, hedgeG, hedgeH]
  · intro s
    rw [cutGraph_sum, ncard_edgeSet_sum]
    have hL := hcutG {v | Sum.inl v ∈ s}
    have hR := hcutH {w | Sum.inr w ∈ s}
    push_cast
    linarith

lemma HasUpperWitness.nsmul {m : ℕ} {B : ℝ}
    (h : HasUpperWitness m B) (a : ℕ) :
    HasUpperWitness (a * m) (a * B) := by
  induction a with
  | zero =>
      refine ⟨Fin 0, inferInstance, ⊥, ?_, by simp, ?_⟩
      · intro s hs
        have hsempty : s = ∅ := by
          ext x
          exact Fin.elim0 x
        rw [hsempty] at hs
        simpa using hs.card_eq
      · intro s
        have hbot : cutGraph (⊥ : SimpleGraph (Fin 0)) s = ⊥ := by
          ext u v
          simp [cutGraph_adj]
        rw [hbot]
        simp
  | succ a ih =>
      simpa [Nat.succ_mul, Nat.cast_add, Nat.cast_mul, add_mul] using ih.add h

lemma matchingWitness (m : ℕ) : HasUpperWitness m ((m : ℝ) / 2) := by
  let G := completeBipartiteGraph (Fin 1) (Fin m)
  have hbip : G.IsBipartite := by
    simpa [G] using completeBipartiteGraph_isBipartite 1 m
  refine ⟨Fin 1 ⊕ Fin m, inferInstance, G,
    isBipartite_cliqueFree_three hbip, ?_, ?_⟩
  · simpa [G] using ncard_edgeSet_completeBipartiteGraph 1 m
  · intro s
    have hsub := SimpleGraph.edgeSet_mono (cutGraph_le G s)
    have hc := Set.ncard_le_ncard hsub
    have hedge : G.edgeSet.ncard = m := by
      simpa [G] using ncard_edgeSet_completeBipartiteGraph 1 m
    rw [hedge] at hc
    have hcr : ((cutGraph G s).edgeSet.ncard : ℝ) ≤ m := by exact_mod_cast hc
    norm_num
    linarith

lemma blockWitness (t : ℕ) :
    HasUpperWitness (UpperBlock.blockEdges t) (3 * (UpperBlock.q t : ℝ) ^ 4 / 4) := by
  let : Fintype (UpperBlock.F t) := Fintype.ofFinite _
  let : DecidableEq (UpperBlock.F t) := Classical.decEq _
  let : DecidableRel (UpperBlock.graph t).Adj := fun _ _ ↦ Finset.decidableMem _ _
  refine ⟨UpperBlock.V t, inferInstance, UpperBlock.graph t,
    UpperBlock.graph_triangleFree t, ?_, ?_⟩
  · rw [← UpperBlock.card_edgeFinset_graph]
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  · exact UpperBlock.cut_graph_le_q t

lemma HasUpperWitness.mono {m : ℕ} {B C : ℝ}
    (h : HasUpperWitness m B) (hBC : B ≤ C) : HasUpperWitness m C := by
  rcases h with ⟨V, iV, G, htri, hedge, hcut⟩
  refine ⟨V, iV, G, htri, hedge, ?_⟩
  intro s
  exact (hcut s).trans (by linarith)

/-- Greedy exact-edge padding below the next block scale.  The error is kept
in the algebraic form `64 q^4` until the final real-power conversion. -/
lemma paddingLevel (j : ℕ) : ∀ m < UpperBlock.blockEdges (j + 1),
    HasUpperWitness m (64 * (UpperBlock.q j : ℝ) ^ 4) := by
  induction j with
  | zero =>
      intro m hm
      let e := UpperBlock.blockEdges 0
      let a := m / e
      let r := m % e
      have he : e = 4 := by norm_num [e, UpperBlock.blockEdges, UpperBlock.q]
      have hq : UpperBlock.q 0 = 2 := by norm_num [UpperBlock.q]
      have hepos : 0 < e := by rw [he]; omega
      have hratio := UpperBlock.blockEdges_ratio_upper 0
      have hmlt : m < 48 * e := hm.trans_le hratio
      have ha : a < 48 := (Nat.div_lt_iff_lt_mul hepos).2 (by simpa [mul_comm] using hmlt)
      have hr : r < e := Nat.mod_lt m hepos
      have hw := (blockWitness 0).nsmul a |>.add (matchingWitness r)
      have hdecomp : a * e + r = m := by
        simpa [a, r, mul_comm] using (Nat.div_add_mod m e)
      rw [← hdecomp]
      apply hw.mono
      rw [hq, he] at *
      have harNat : a ≤ 47 := Nat.le_pred_of_lt ha
      have hrrNat : r ≤ 3 := Nat.le_pred_of_lt hr
      have har : (a : ℝ) ≤ (47 : ℝ) := by exact_mod_cast harNat
      have hrr : (r : ℝ) ≤ (3 : ℝ) := by exact_mod_cast hrrNat
      norm_num
      calc
        (a : ℝ) * 12 + (r : ℝ) / 2 ≤ 47 * 12 + 3 / 2 := by gcongr
        _ ≤ 1024 := by norm_num
  | succ j ih =>
      intro m hm
      let e := UpperBlock.blockEdges (j + 1)
      let a := m / e
      let r := m % e
      have hepos : 0 < e := UpperBlock.blockEdges_pos (j + 1)
      have hratio := UpperBlock.blockEdges_ratio_upper (j + 1)
      have hmlt : m < 48 * e := hm.trans_le hratio
      have ha : a < 48 := (Nat.div_lt_iff_lt_mul hepos).2 (by simpa [mul_comm] using hmlt)
      have hr : r < e := Nat.mod_lt m hepos
      have hrem : HasUpperWitness r (64 * (UpperBlock.q j : ℝ) ^ 4) := by
        exact ih r (by simpa [e, Nat.add_assoc] using hr)
      have hw := (blockWitness (j + 1)).nsmul a |>.add hrem
      have hdecomp : a * e + r = m := by
        simpa [a, r, mul_comm] using (Nat.div_add_mod m e)
      rw [← hdecomp]
      apply hw.mono
      have hq := UpperBlock.q_succ j
      have harNat : a ≤ 47 := Nat.le_pred_of_lt ha
      have har : (a : ℝ) ≤ (47 : ℝ) := by exact_mod_cast harNat
      rw [hq]
      norm_num [Nat.cast_mul, pow_succ]
      let Q : ℝ := (UpperBlock.q j : ℝ) ^ 4
      have hQ : 0 ≤ Q := by positivity
      have hmul : (a : ℝ) * Q ≤ 47 * Q := mul_le_mul_of_nonneg_right har hQ
      dsimp [Q] at hmul
      ring_nf at hmul ⊢
      nlinarith

private lemma blockEdges_linear_lower (t : ℕ) :
    4 * (t + 1) ≤ UpperBlock.blockEdges t := by
  induction t with
  | zero => norm_num [UpperBlock.blockEdges, UpperBlock.q]
  | succ t ih =>
      have hr := UpperBlock.blockEdges_ratio_lower t
      have hp := UpperBlock.blockEdges_pos t
      omega

def upperLevel (m : ℕ) : ℕ :=
  Nat.findGreatest (fun t ↦ UpperBlock.blockEdges t ≤ m) m

private lemma upperLevel_spec {m : ℕ} (hm : 4 ≤ m) :
    UpperBlock.blockEdges (upperLevel m) ≤ m := by
  apply Nat.findGreatest_spec (P := fun t ↦ UpperBlock.blockEdges t ≤ m) (Nat.zero_le m)
  norm_num [UpperBlock.blockEdges, UpperBlock.q]
  exact hm

private lemma upperLevel_next {m : ℕ} (hm : 4 ≤ m) :
    m < UpperBlock.blockEdges (upperLevel m + 1) := by
  by_cases hle : upperLevel m + 1 ≤ m
  · exact Nat.lt_of_not_ge (Nat.findGreatest_is_greatest
      (P := fun t ↦ UpperBlock.blockEdges t ≤ m) (Nat.lt_succ_self _) hle)
  · have hlev : upperLevel m ≤ m := Nat.findGreatest_le _
    have heq : upperLevel m = m := by omega
    rw [heq]
    have hlin := blockEdges_linear_lower (m + 1)
    omega

private lemma q_pow_five_le_eight_blockEdges (t : ℕ) :
    UpperBlock.q t ^ 5 ≤ 8 * UpperBlock.blockEdges t := by
  have hq := UpperBlock.two_le_q t
  have hfour := UpperBlock.four_mul_blockEdges t
  have hbase : UpperBlock.q t ≤ 2 * (UpperBlock.q t - 1) := by omega
  calc
    UpperBlock.q t ^ 5 = UpperBlock.q t ^ 4 * UpperBlock.q t := by ring
    _ ≤ UpperBlock.q t ^ 4 * (2 * (UpperBlock.q t - 1)) :=
      Nat.mul_le_mul_left _ hbase
    _ = 2 * (UpperBlock.q t ^ 4 * (UpperBlock.q t - 1)) := by ring
    _ = 8 * UpperBlock.blockEdges t := by rw [← hfour]; ring

private lemma pow_four_le_sixteen_rpow {q m : ℕ} (hq : 0 < q)
    (hqm : q ^ 5 ≤ 8 * m) :
    (q : ℝ) ^ 4 ≤ 16 * (m : ℝ) ^ ((4 : ℝ) / 5) := by
  have hqmR : (q : ℝ) ^ 5 ≤ 8 * (m : ℝ) := by exact_mod_cast hqm
  have hbase : (((q : ℝ) / 2) ^ 5) ≤ (m : ℝ) := by
    nlinarith
  have hroot := Real.rpow_le_rpow (by positivity : 0 ≤ ((q : ℝ) / 2) ^ 5)
    hbase (by norm_num : 0 ≤ (1 : ℝ) / 5)
  have hleft : ((((q : ℝ) / 2) ^ 5 : ℝ) ^ ((1 : ℝ) / 5)) = (q : ℝ) / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (q : ℝ) / 2)]
    norm_num
  rw [hleft] at hroot
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (q : ℝ) / 2) hroot 4
  have hright : (((m : ℝ) ^ ((1 : ℝ) / 5)) ^ 4) =
      (m : ℝ) ^ ((4 : ℝ) / 5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
    norm_num
  rw [hright] at hpow
  nlinarith

/-- Exact-edge upper witness with an explicit absolute constant. -/
theorem uniformUpperWitness (m : ℕ) :
    HasUpperWitness m (1024 * (m : ℝ) ^ ((4 : ℝ) / 5)) := by
  by_cases hm : m < 4
  · apply (matchingWitness m).mono
    by_cases hm0 : m = 0
    · subst m
      norm_num [Real.zero_rpow]
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hm0)
      have hrpow : (1 : ℝ) ≤ (m : ℝ) ^ ((4 : ℝ) / 5) :=
        Real.one_le_rpow hm1 (by norm_num)
      have hmR : (m : ℝ) ≤ 3 := by exact_mod_cast (Nat.le_pred_of_lt hm)
      nlinarith
  · have hm4 : 4 ≤ m := by omega
    let t := upperLevel m
    have hlow : UpperBlock.blockEdges t ≤ m := by simpa [t] using upperLevel_spec hm4
    have hnext : m < UpperBlock.blockEdges (t + 1) := by
      simpa [t] using upperLevel_next hm4
    have hw := paddingLevel t m hnext
    apply hw.mono
    have hq5 : UpperBlock.q t ^ 5 ≤ 8 * m :=
      (q_pow_five_le_eight_blockEdges t).trans (Nat.mul_le_mul_left 8 hlow)
    have hqpos : 0 < UpperBlock.q t := by
      have := UpperBlock.two_le_q t
      omega
    have hq4 := pow_four_le_sixteen_rpow hqpos hq5
    nlinarith

end

end

end

/-! ### Upstream module `ErdosProblems/Erdos581/UpperBound.lean` -/

section
/-!
# Erdős 581: the uniform upper bound
-/

section

/-- The upper half of the resolution of Erdős 581. -/
theorem upper_bound (m : ℕ) :
    (f m : ℝ) ≤ (m : ℝ) / 2 +
      1024 * (m : ℝ) ^ ((4 : ℝ) / 5) := by
  rcases uniformUpperWitness m with ⟨V, iV, G, htri, hedge, hcut⟩
  let : Fintype V := iV
  obtain ⟨H, hHG, hHbip, hfH⟩ := f_spec m V G htri hedge
  obtain ⟨s, hHcut⟩ := ncard_le_cutGraph_of_bipartite hHG hHbip
  have hfHR : (f m : ℝ) ≤ (H.edgeSet.ncard : ℝ) := by exact_mod_cast hfH
  have hHcutR : (H.edgeSet.ncard : ℝ) ≤
      ((cutGraph G s).edgeSet.ncard : ℝ) := by exact_mod_cast hHcut
  exact hfHR.trans (hHcutR.trans (hcut s))

end

end

/-! ### Upstream module `ErdosProblems/Erdos581.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
This is a Lean formalization of a solution to Erdős Problem 581.
https://www.erdosproblems.com/forum/thread/581

Informal authors:
- Noga Alon

Formal authors:
- Codex
- GPT-5.6 Sol

URLs:
- https://github.com/plby/lean-proofs/blob/main/ErdosProblems/Erdos581.md
-/

/-!
# Erdős Problem 581

For `m` edges, `f m` is the largest integer forced as the number of edges in
a bipartite subgraph of every finite triangle-free graph.  Alon's resolution
is `f(m) = m/2 + Θ(m^(4/5))`.  The theorem below gives explicit absolute
constants.
-/

section

/-- Complete resolution of Erdős Problem 581, with explicit constants. -/
theorem erdos_581 :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ m : ℕ,
        (m : ℝ) / 2 + c₁ * (m : ℝ) ^ ((4 : ℝ) / 5) ≤ (f m : ℝ) ∧
        (f m : ℝ) ≤ (m : ℝ) / 2 + c₂ * (m : ℝ) ^ ((4 : ℝ) / 5) := by
  refine ⟨1 / 1024, 1024, by norm_num, by norm_num, ?_⟩
  intro m
  constructor
  · simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using lower_bound m
  · exact upper_bound m

end

end

#print axioms erdos_581
-- 'Erdos581.erdos_581' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos581
