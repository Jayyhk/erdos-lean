import Mathlib

namespace Erdos1010

/-
# Erdős Problem 1010

Let $t<\lfloor n/2\rfloor$. Does every graph on $n$ vertices with $\lfloor n^2/4\rfloor+t$ edges
contain at least $t\lfloor n/2\rfloor$ triangles?

The answer is **yes**, proved independently by Lovász and Simonovits and by Nikiforov and
Khadzhiivanov: `erdos_1010` proves it for every finite graph.

Formalised in `plby/lean-proofs` (`src/latest/ErdosProblems/Erdos1010.lean`); the 23 modules forming
its import closure are flattened here in dependency order, with the upstream trust-base print lines
and trailing `alias` removed. No mathematical content is changed.
-/
/-! ### Upstream module `ErdosProblems/Erdos1010/Counting.lean` -/

section
/-!
Elementary incidence-counting helpers reused from `ErdosProblems.Erdos905`.
They are kept independent of that module's book theorem and its resource options.
-/

open _root_.SimpleGraph

namespace Counting

variable {V : Type*} [Fintype V]

noncomputable def triangleDegree
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : Sym2 V) : ℕ :=
  Sym2.lift
    ⟨fun u v => Fintype.card (G.commonNeighbors u v),
     fun u v => by simp [G.commonNeighbors_symm]⟩ e

/-- Evaluates `triangleDegree` at a concrete pair. -/
theorem triangleDegree_mk
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    triangleDegree G s(u, v) =
      Fintype.card (G.commonNeighbors u v) := by
  simp [triangleDegree, Sym2.lift_mk]
lemma degree_add_degree_le_card_add_commonNeighbors
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    G.degree u + G.degree v ≤
      Fintype.card V + Fintype.card (G.commonNeighbors u v) := by
  classical
  calc
    G.degree u + G.degree v
        = (G.neighborFinset u ∪ G.neighborFinset v).card +
            (G.neighborFinset u ∩ G.neighborFinset v).card := by
          change (G.neighborFinset u).card + (G.neighborFinset v).card =
            (G.neighborFinset u ∪ G.neighborFinset v).card +
              (G.neighborFinset u ∩ G.neighborFinset v).card
          exact (Finset.card_union_add_card_inter
            (G.neighborFinset u) (G.neighborFinset v)).symm
    _ ≤ Fintype.card V + (G.neighborFinset u ∩ G.neighborFinset v).card := by
          exact Nat.add_le_add_right (Finset.card_le_univ _) _
    _ = Fintype.card V + Fintype.card (G.commonNeighbors u v) := by
          congr 1
          exact (Fintype.card_of_finset'
            (G.neighborFinset u ∩ G.neighborFinset v)
            (fun x ↦ by
              simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset,
                SimpleGraph.commonNeighbors, Set.mem_inter_iff,
                SimpleGraph.mem_neighborSet])).symm
lemma sum_triangleDegree_eq_three_mul_cliqueFinset [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ e ∈ G.edgeFinset, triangleDegree G e = 3 * (G.cliqueFinset 3).card := by
  -- Count incidences `(edge of a triangle)` in two ways:
  -- once by summing the number of common neighbors of each edge,
  -- and once by observing that every triangle contributes exactly three edges.
  unfold triangleDegree
  rw [show G.cliqueFinset 3 =
    Finset.filter (fun T => G.IsNClique 3 T) Finset.univ by rfl]
  simp +decide only [Fintype.card_ofFinset]
  convert Finset.sum_congr rfl fun e he => ?_
  rotate_left
  · use fun e =>
      ∑ T ∈ Finset.filter (fun T => G.IsNClique 3 T) Finset.univ,
        if e ∈ Finset.image (fun p : V × V => s(p.1, p.2)) (Finset.offDiag T) then 1 else 0
  · rcases e with ⟨u, v⟩
    simp +decide only [commonNeighbors, Set.mem_inter_iff, mem_neighborSet, Sym2.lift_mk,
      Finset.mem_image, Finset.mem_offDiag, ne_eq, Sym2.eq, Prod.mk.eta, Sym2.rel_iff',
      Prod.swap_prod_mk, Prod.exists, Prod.mk.injEq, Finset.sum_boole, Nat.cast_id]
    refine Finset.card_bij (fun w _hw => {u, v, (w : V)}) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      have ha' : a ∈ G.neighborSet u ∩ G.neighborSet v :=
        (Finset.mem_filter.mp ha).2
      have hua : G.Adj u a :=
        (SimpleGraph.mem_neighborSet G u a).mp ha'.1
      have hva : G.Adj v a :=
        (SimpleGraph.mem_neighborSet G v a).mp ha'.2
      have huv : G.Adj u v := by
        simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he
      have huv_ne : u ≠ v := G.ne_of_adj huv
      have hua_ne : u ≠ a := G.ne_of_adj hua
      have hva_ne : v ≠ a := G.ne_of_adj hva
      have hnc : G.IsNClique 3 {u, v, a} := by
        refine ⟨?_, Finset.card_eq_three.mpr ⟨u, v, a, huv_ne, hua_ne, hva_ne, rfl⟩⟩
        rw [SimpleGraph.isClique_iff]
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with (rfl | rfl | rfl) <;> rcases hy with (rfl | rfl | rfl)
        · exact (hxy rfl).elim
        · exact huv
        · exact hua
        · simpa only [SimpleGraph.adj_comm] using huv
        · exact (hxy rfl).elim
        · exact hva
        · simpa only [SimpleGraph.adj_comm] using hua
        · simpa only [SimpleGraph.adj_comm] using hva
        · exact (hxy rfl).elim
      refine ⟨hnc, u, v, ?_, Or.inl ⟨rfl, rfl⟩⟩
      exact ⟨by simp, by simp, huv_ne⟩
    · intro a₁ ha₁ a₂ ha₂ h
      have ha₁' : a₁ ∈ G.neighborSet u ∩ G.neighborSet v :=
        (Finset.mem_filter.mp ha₁).2
      have hua₁ : G.Adj u a₁ :=
        (SimpleGraph.mem_neighborSet G u a₁).mp ha₁'.1
      have hva₁ : G.Adj v a₁ :=
        (SimpleGraph.mem_neighborSet G v a₁).mp ha₁'.2
      have hmem : a₁ ∈ ({u, v, a₂} : Finset V) := by
        rw [← h]
        simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with hmem | hmem | hmem
      · exact (G.ne_of_adj hua₁ hmem.symm).elim
      · exact (G.ne_of_adj hva₁ hmem.symm).elim
      · exact hmem
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      rcases hb with ⟨hb, p, q, ⟨hp, hq, hpq⟩, hpq_uv⟩
      obtain ⟨hu, hv, huv⟩ : u ∈ b ∧ v ∈ b ∧ u ≠ v := by
        rcases hpq_uv with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hp, hq, hpq⟩
        · exact ⟨hq, hp, Ne.symm hpq⟩
      have hv_erase : v ∈ b.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
      have hcard_rem : ((b.erase u).erase v).card = 1 := by
        rw [Finset.card_erase_of_mem hv_erase, Finset.card_erase_of_mem hu, hb.card_eq]
      have hrem_nonempty : ((b.erase u).erase v).Nonempty :=
        Finset.card_pos.mp (by rw [hcard_rem]; decide)
      obtain ⟨a, ha_rem⟩ := hrem_nonempty
      have ha_v : a ≠ v := (Finset.mem_erase.mp ha_rem).1
      have ha_erase_u : a ∈ b.erase u := (Finset.mem_erase.mp ha_rem).2
      have ha_u : a ≠ u := (Finset.mem_erase.mp ha_erase_u).1
      have ha : a ∈ b := (Finset.mem_erase.mp ha_erase_u).2
      have hua : G.Adj u a := hb.isClique hu ha ha_u.symm
      have hva : G.Adj v a := hb.isClique hv ha ha_v.symm
      have ha_domain :
          a ∈ Finset.filter (Membership.mem (G.neighborSet u ∩ G.neighborSet v))
            Finset.univ := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ a,
          Set.mem_inter ((SimpleGraph.mem_neighborSet G u a).mpr hua)
            ((SimpleGraph.mem_neighborSet G v a).mpr hva)⟩
      have hcard_triple : ({u, v, a} : Finset V).card = 3 :=
        Finset.card_eq_three.mpr ⟨u, v, a, huv, ha_u.symm, ha_v.symm, rfl⟩
      have hsubset : ({u, v, a} : Finset V) ⊆ b := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hu
        · exact hv
        · exact ha
      refine ⟨a, ha_domain, Finset.eq_of_subset_of_card_le hsubset ?_⟩
      rw [hb.card_eq, hcard_triple]
  · rw [Finset.sum_comm, Finset.sum_congr rfl]
    all_goals try rw [Finset.sum_const, smul_eq_mul, mul_comm]
    simp +decide only [isNClique_iff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_offDiag, ne_eq, Prod.exists, Finset.sum_boole, Nat.cast_id,
      and_imp]
    intro x hx hx'
    rw [Finset.card_eq_three] at hx'
    obtain ⟨a, b, c, hab, hbc, hac⟩ := hx'
    simp_all +decide only [Finset.coe_insert, Finset.coe_singleton, isClique_iff,
      isClique_insert, Set.pairwise_singleton, Set.mem_singleton_iff, ne_eq,
      not_false_eq_true, forall_const, forall_eq, true_and, Set.mem_insert_iff,
      forall_eq_or_imp, Finset.mem_insert, Finset.mem_singleton]
    rw [Finset.card_eq_three]
    use s(a, b), s(a, c), s(b, c)
    simp +decide only [ne_eq, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, and_false,
      Prod.swap_prod_mk, false_and, or_self, not_false_eq_true, and_self, and_true,
      Finset.ext_iff, Finset.mem_filter, mem_edgeFinset, Finset.mem_insert,
      Finset.mem_singleton, true_and, hac, hbc, hab]
    intro e
    constructor <;> intro he <;> rcases e with ⟨u, v⟩ <;>
      simp_all +decide only [mem_edgeSet, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
        Prod.swap_prod_mk]
    · grind
    · rcases he with
      ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        simp_all +decide only [adj_comm, true_and]
      exacts [⟨u, v, by aesop⟩, ⟨u, v, by aesop⟩, ⟨u, v, by aesop⟩,
        ⟨u, v, by aesop⟩, ⟨u, v, by aesop⟩, ⟨u, v, by aesop⟩]
lemma commonNeighbors_card_eq_triangleDegree_edge
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : Sym2 V) :
    (Finset.filter (fun y => y ∈ G.commonNeighbors e.out.1 e.out.2)
      (Finset.univ : Finset V)).card = triangleDegree G e := by
  classical
  convert triangleDegree_mk G (Quot.out e).1 (Quot.out e).2 using 1
  · convert rfl
    convert triangleDegree_mk G (Quot.out e).1 (Quot.out e).2 using 1
    rw [Fintype.card_of_subtype]
    aesop
  · exact congr_arg _ (by exact Eq.symm (Quot.out_eq e))
lemma edge_endpoint_degree_sum_eq_indicator_sum
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V] :
    ∑ e ∈ G.edgeFinset, (G.degree e.out.1 + G.degree e.out.2) =
      ∑ v : V, ∑ e ∈ G.edgeFinset, (if v ∈ e then G.degree v else 0) := by
  classical
  rw [Finset.sum_comm, Finset.sum_congr rfl]
  intro e he
  have h_edge_repr : e = s(e.out.1, e.out.2) := by
    exact Eq.symm (Quot.out_eq e)
  rw [h_edge_repr, Finset.sum_ite]
  rw [Finset.sum_eq_add (Quot.out e |>.1) (Quot.out e |>.2)] <;>
    simp +decide only [Sym2.mem_iff, not_or, Finset.sum_const_zero, add_zero, ne_eq]
  · rw [← h_edge_repr]
  · intro h
    rw [h_edge_repr] at he
    simp +decide [h] at he
  · rintro c hc ⟨hca, hcb⟩
    have hc' : c = (Quot.out e).1 ∨ c = (Quot.out e).2 := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hc
    rcases hc' with rfl | rfl
    · exact (hca rfl).elim
    · exact (hcb rfl).elim
  · intro ha
    exact (ha (by simp only [Finset.mem_filter, Finset.mem_univ, true_and, true_or])).elim
  · intro hb
    exact (hb (by simp only [Finset.mem_filter, Finset.mem_univ, true_and, or_true])).elim

lemma edge_endpoint_degree_sum_eq_neighbor_sum
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ e ∈ G.edgeFinset, (G.degree e.out.1 + G.degree e.out.2) =
      ∑ v : V, ∑ _ ∈ G.neighborFinset v, G.degree v := by
  classical
  rw [edge_endpoint_degree_sum_eq_indicator_sum]
  refine Finset.sum_congr rfl ?_
  intro v hv
  calc
    (∑ e ∈ G.edgeFinset, if v ∈ e then G.degree v else 0)
        = ∑ e ∈ G.edgeFinset.filter (fun e => v ∈ e), G.degree v := by
            rw [Finset.sum_filter]
    _ = ∑ e ∈ G.incidenceFinset v, G.degree v := by
          rw [SimpleGraph.incidenceFinset_eq_filter]
    _ = G.degree v * G.degree v := by
          rw [Finset.sum_const_nat (m := G.degree v) (f := fun _ => G.degree v)]
          · rw [SimpleGraph.card_incidenceFinset_eq_degree, mul_comm]
          · intro x hx
            rfl
    _ = ∑ u ∈ G.neighborFinset v, G.degree v := by
          rw [Finset.sum_const_nat (m := G.degree v) (f := fun _ => G.degree v)]
          · rw [SimpleGraph.degree, mul_comm]
          · intro x hx
            rfl

lemma edge_endpoint_degree_sum_eq_sum_sq
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ e ∈ G.edgeFinset, (G.degree e.out.1 + G.degree e.out.2) =
      ∑ v : V, G.degree v ^ 2 := by
  classical
  simp +decide [edge_endpoint_degree_sum_eq_neighbor_sum, pow_two]

end Counting

end

/-! ### Upstream module `ErdosProblems/Erdos1010/WeightedPairs.lean` -/

section
/-!
# Finite weighted-pair bounds for Erdős 1010

The weights are integers. Unordered pairs are two-element finite subsets,
and negative excesses contribute zero. All sums are finite.
-/

open _root_.Finset

section

variable {V : Type*}

/-- Total positive excess of unordered pairs over the threshold `k`. -/
def pairExcess (s : Finset V) (w : V → ℤ) (k : ℤ) : ℤ :=
  ∑ p ∈ s.powersetCard 2, max ((∑ v ∈ p, w v) - k) 0

lemma pairExcess_nonneg (s : Finset V) (w : V → ℤ) (k : ℤ) :
    0 ≤ pairExcess s w k := by
  exact sum_nonneg fun _ _ ↦ le_max_right _ _

lemma pairExcess_threshold_antitone (s : Finset V) (w : V → ℤ)
    {k l : ℤ} (hkl : k ≤ l) : pairExcess s w l ≤ pairExcess s w k := by
  exact sum_le_sum fun _ _ ↦ max_le_max (sub_le_sub_left hkl _) le_rfl

lemma pairExcess_eq_zero_of_card_lt (s : Finset V) (w : V → ℤ) (k : ℤ)
    (hs : s.card < 2) : pairExcess s w k = 0 := by
  unfold pairExcess
  rw [powersetCard_eq_empty.mpr hs, sum_empty]

lemma pairExcess_insert [DecidableEq V] (s : Finset V) (w : V → ℤ) (k : ℤ)
    {a : V} (ha : a ∉ s) :
    pairExcess (insert a s) w k = pairExcess s w k +
      ∑ b ∈ s, max (w a + w b - k) 0 := by
  have hsplit : (insert a s).powersetCard 2 =
      s.powersetCard 2 ∪ s.image (fun b ↦ ({a, b} : Finset V)) := by
    rw [powersetCard_succ_insert ha 1, powersetCard_one]
    simp only [map_eq_image, image_image, Function.comp_def,
      Function.Embedding.coeFn_mk]
  have hdis : Disjoint (s.powersetCard 2)
      (s.image (fun b ↦ ({a, b} : Finset V))) := by
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hq
    exact ha ((mem_powersetCard.mp hp).1 (by simp))
  unfold pairExcess
  rw [hsplit, sum_union hdis, sum_image]
  · congr 1
    apply sum_congr rfl
    intro b hb
    rw [sum_pair (ne_of_mem_of_not_mem hb ha).symm]
  · intro b hb c hc h
    have heq : ({a, b} : Finset V) = {a, c} := h
    have : b ∈ ({a, c} : Finset V) := heq ▸ (by simp : b ∈ ({a, b} : Finset V))
    exact mem_singleton.mp ((mem_insert.mp this).resolve_left
      (ne_of_mem_of_not_mem hb ha))

lemma pairExcess_eq_zero_of_pair_le (s : Finset V) (w : V → ℤ) (k : ℤ)
    (h : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → w a + w b ≤ k) :
    pairExcess s w k = 0 := by
  classical
  apply sum_eq_zero
  intro p hp
  obtain ⟨hp, hc⟩ := mem_powersetCard.mp hp
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hc
  have ha : a ∈ s := hp (by simp)
  have hb : b ∈ s := hp (by simp)
  simp only [sum_pair hab]
  exact max_eq_right (sub_nonpos.mpr (h a ha b hb hab))

/-- A pair of bounded weights has its excess bounded by its product. -/
lemma mul_pair_excess_le {x y k : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxk : x ≤ k) (hyk : y ≤ k) :
    k * max (x + y - k) 0 ≤ x * y := by
  by_cases h : x + y - k ≤ 0
  · rw [max_eq_right h, mul_zero]
    exact mul_nonneg hx hy
  · rw [max_eq_left (by omega)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hxk) (sub_nonneg.mpr hyk)]

/-- Positive pairs intersect when the total weight is at most `2*k+1`. -/
lemma positive_pairs_not_disjoint (s : Finset V) (w : V → ℤ) (k : ℤ)
    (hw : ∀ v ∈ s, 0 ≤ w v) (hs : ∑ v ∈ s, w v ≤ 2 * k + 1)
    {p q : Finset V} (hp : p ⊆ s) (hq : q ⊆ s)
    (hpw : k < ∑ v ∈ p, w v) (hqw : k < ∑ v ∈ q, w v) :
    ¬Disjoint p q := by
  classical
  intro hd
  have hsub : p ∪ q ⊆ s := union_subset hp hq
  have hsum := sum_le_sum_of_subset_of_nonneg hsub (fun v hv _ ↦ hw v hv)
  rw [sum_union hd] at hsum
  omega

lemma star_excess_bound (s : Finset V) (w : V → ℤ) (x k e : ℤ)
    (hk : 0 ≤ k) (he : 0 ≤ e) (hx : x ≤ k)
    (hw : ∀ b ∈ s, 0 ≤ w b ∧ w b ≤ k)
    (hs : x + ∑ b ∈ s, w b ≤ 2 * k + e) :
    (∑ b ∈ s, max (x + w b - k) 0) ≤ k + e := by
  let L := s.filter fun b ↦ k < x + w b
  have hL : L ⊆ s := filter_subset _ _
  have hsum : (∑ b ∈ s, max (x + w b - k) 0) =
      ∑ b ∈ L, (x + w b - k) := by
    calc
      _ = ∑ b ∈ L, max (x + w b - k) 0 := by
        symm
        apply sum_subset hL
        intro b hb hbL
        have : x + w b ≤ k := by simpa [L, hb] using hbL
        exact max_eq_right (by omega)
      _ = _ := sum_congr rfl fun b hb ↦ max_eq_left
        (by have := (mem_filter.mp hb).2; omega)
  rw [hsum]
  by_cases hn : 2 ≤ L.card
  · have hsub : (∑ b ∈ L, w b) ≤ ∑ b ∈ s, w b :=
      sum_le_sum_of_subset_of_nonneg hL fun b hb _ ↦ (hw b hb).1
    have hcalc : (∑ b ∈ L, (x + w b - k)) =
        (∑ b ∈ L, w b) + (L.card : ℤ) * (x - k) := by
      simp_rw [show ∀ b, x + w b - k = w b + (x - k) by intro b; ring]
      simp [sum_add_distrib, mul_comm]
      ring
    rw [hcalc]
    have hn' : (2 : ℤ) ≤ L.card := by exact_mod_cast hn
    have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hn')
      (sub_nonpos.mpr hx)
    nlinarith
  · have hn' : (L.card : ℤ) ≤ 1 := by exact_mod_cast (show L.card ≤ 1 by omega)
    calc
      _ ≤ ∑ _b ∈ L, k := sum_le_sum fun b hb ↦ by
        have := (hw b (hL hb)).2
        omega
      _ = (L.card : ℤ) * k := by simp [mul_comm]
      _ ≤ k := by nlinarith
      _ ≤ k + e := by omega

/-- Removing vertices that cannot occur in a positive pair preserves the excess. -/
lemma pairExcess_restrict (s t : Finset V) (w : V → ℤ) (k : ℤ)
    (ht : t ⊆ s)
    (h : ∀ a ∈ s, ∀ b ∈ s, a ∉ t → w a + w b ≤ k) :
    pairExcess s w k = pairExcess t w k := by
  classical
  symm
  apply sum_subset (powersetCard_mono ht)
  intro p hp hpt
  obtain ⟨hps, hc⟩ := mem_powersetCard.mp hp
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hc
  have ha : a ∈ s := hps (by simp)
  have hb : b ∈ s := hps (by simp)
  have ht' : ¬ (a ∈ t ∧ b ∈ t) := by
    simpa [mem_powersetCard, insert_subset_iff, singleton_subset_iff, hab] using hpt
  rw [sum_pair hab]
  apply max_eq_right
  by_cases hat : a ∈ t
  · have hbt : b ∉ t := fun hb ↦ ht' ⟨hat, hb⟩
    have := h b hb a ha hbt
    omega
  · exact sub_nonpos.mpr (h a ha b hb hat)

lemma pairExcess_triple [DecidableEq V] (w : V → ℤ) (k : ℤ) {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    pairExcess {a, b, c} w k = max (w a + w b - k) 0 +
      max (w a + w c - k) 0 + max (w b + w c - k) 0 := by
  rw [pairExcess_insert {b, c} w k (by simp [hab, hac]),
    pairExcess_insert {c} w k (by simp [hbc]),
    pairExcess_eq_zero_of_card_lt {c} w k (by simp)]
  simp only [sum_singleton, sum_pair hbc, zero_add]
  ring

/-- The common bound behind both weighted-pair estimates: `e = 0` or `e = 1`. -/
lemma pairExcess_bound (s : Finset V) (w : V → ℤ) (k e : ℤ)
    (hk : 0 ≤ k) (he : 0 ≤ e) (he1 : e ≤ 1)
    (hw : ∀ v ∈ s, 0 ≤ w v ∧ w v ≤ k)
    (hs : ∑ v ∈ s, w v ≤ 2 * k + e) :
    pairExcess s w k ≤ k + 2 * e := by
  classical
  by_cases hs0 : s.Nonempty
  · obtain ⟨a, ha, hmax⟩ := s.exists_max_image w hs0
    by_cases hstar : ∀ b ∈ s.erase a, ∀ c ∈ s.erase a, b ≠ c → w b + w c ≤ k
    · have hzero := pairExcess_eq_zero_of_pair_le (s.erase a) w k hstar
      have hsum : w a + ∑ b ∈ s.erase a, w b ≤ 2 * k + e := by
        rwa [← sum_erase_add _ _ ha, add_comm] at hs
      have hbound := star_excess_bound (s.erase a) w (w a) k e hk he (hw a ha).2
        (fun b hb ↦ hw b (mem_of_mem_erase hb)) hsum
      rw [← insert_erase ha, pairExcess_insert _ _ _ (notMem_erase _ _), hzero, zero_add]
      exact hbound.trans (by omega)
    · push Not at hstar
      obtain ⟨b, hb0, c, hc0, hbc, hpos⟩ := hstar
      have hb := mem_of_mem_erase hb0
      have hc := mem_of_mem_erase hc0
      have hab : a ≠ b := (ne_of_mem_erase hb0).symm
      have hac : a ≠ c := (ne_of_mem_erase hc0).symm
      have htri : ({a, b, c} : Finset V) ⊆ s := by
        simp [insert_subset_iff, ha, hb, hc]
      have hrestrict : pairExcess s w k = pairExcess {a, b, c} w k := by
        apply pairExcess_restrict s {a, b, c} w k htri
        intro d hd v hv hdout
        have hda : d ≠ a := by
          intro h
          exact hdout (by simp [h])
        have hdb : d ≠ b := by
          intro h
          exact hdout (by simp [h])
        have hdc : d ≠ c := by
          intro h
          exact hdout (by simp [h])
        have hfour : ({a, b, c, d} : Finset V) ⊆ s := by
          simp [insert_subset_iff, ha, hb, hc, hd]
        have hsum := sum_le_sum_of_subset_of_nonneg hfour
          (fun v hv _ ↦ (hw v hv).1)
        simp [hab, hac, hbc, hda.symm, hdb.symm, hdc.symm] at hsum
        have hvmax := hmax v hv
        omega
      rw [hrestrict, pairExcess_triple w k hab hac hbc]
      have hba := hmax b hb
      have hca := hmax c hc
      rw [max_eq_left (by omega : 0 ≤ w a + w b - k),
        max_eq_left (by omega : 0 ≤ w a + w c - k),
        max_eq_left (by omega : 0 ≤ w b + w c - k)]
      have hsum := sum_le_sum_of_subset_of_nonneg htri
        (fun v hv _ ↦ (hw v hv).1)
      simp [hab, hac, hbc] at hsum
      omega
  · have : s = ∅ := not_nonempty_iff_eq_empty.mp hs0
    subst s
    rw [pairExcess_eq_zero_of_card_lt ∅ w k (by simp)]
    omega

lemma pairExcess_le (s : Finset V) (w : V → ℤ) (k : ℤ)
    (hk : 0 ≤ k) (hw : ∀ v ∈ s, 0 ≤ w v ∧ w v ≤ k)
    (hs : ∑ v ∈ s, w v ≤ 2 * k) : pairExcess s w k ≤ k := by
  simpa using pairExcess_bound s w k 0 hk le_rfl (by omega) hw (by simpa using hs)

lemma pairExcess_le_add_two (s : Finset V) (w : V → ℤ) (k : ℤ)
    (hk : 0 ≤ k) (hw : ∀ v ∈ s, 0 ≤ w v ∧ w v ≤ k)
    (hs : ∑ v ∈ s, w v ≤ 2 * k + 1) : pairExcess s w k ≤ k + 2 := by
  simpa using pairExcess_bound s w k 1 hk (by omega) le_rfl hw hs

/-- The quadratic estimate for arbitrary total weight; no density hypothesis. -/
lemma pairExcess_quadratic_bound (s : Finset V) (w : V → ℤ) (k : ℤ)
    (hw : ∀ v ∈ s, 0 ≤ w v ∧ w v ≤ k) :
    2 * k * pairExcess s w k ≤ (∑ v ∈ s, w v) ^ 2 - ∑ v ∈ s, (w v) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pairExcess_eq_zero_of_card_lt ∅ w k (by simp)]
  | @insert a s ha ih =>
    have hwa := hw a (mem_insert_self _ _)
    have hws : ∀ v ∈ s, 0 ≤ w v ∧ w v ≤ k :=
      fun v hv ↦ hw v (mem_insert_of_mem hv)
    have hi := ih hws
    have hcross : k * (∑ v ∈ s, max (w a + w v - k) 0) ≤
        w a * ∑ v ∈ s, w v := by
      rw [mul_sum, mul_sum]
      exact sum_le_sum fun v hv ↦ mul_pair_excess_le hwa.1 (hws v hv).1
        hwa.2 (hws v hv).2
    rw [pairExcess_insert s w k ha, sum_insert ha, sum_insert ha]
    nlinarith

lemma pairExcess_two_sides_quadratic (A B : Finset V) (w : V → ℤ) (k D : ℤ)
    (hA : ∀ v ∈ A, 0 ≤ w v ∧ w v ≤ k)
    (hB : ∀ v ∈ B, 0 ≤ w v ∧ w v ≤ k)
    (hsA : ∑ v ∈ A, w v = D) (hsB : ∑ v ∈ B, w v = D) :
    k * (pairExcess A w k + pairExcess B w k) ≤ D * (D - 1) := by
  have hqa := pairExcess_quadratic_bound A w k hA
  have hqb := pairExcess_quadratic_bound B w k hB
  have hsqa : D ≤ ∑ v ∈ A, (w v) ^ 2 := by
    rw [← hsA]
    exact sum_le_sum fun v _ ↦ Int.le_self_sq (w v)
  have hsqb : D ≤ ∑ v ∈ B, (w v) ^ 2 := by
    rw [← hsB]
    exact sum_le_sum fun v _ ↦ Int.le_self_sq (w v)
  rw [hsA] at hqa
  rw [hsB] at hqb
  nlinarith

/-- If the hub has the threshold weight and all remaining weight fits below
the threshold, exactly the hub pairs contribute. -/
lemma pairExcess_hub [DecidableEq V] (s : Finset V) (w : V → ℤ) (k : ℤ) (u : V)
    (hu : u ∈ s) (hwu : w u = k) (hw : ∀ v ∈ s.erase u, 0 ≤ w v)
    (hs : ∑ v ∈ s.erase u, w v ≤ k) :
    pairExcess s w k = ∑ v ∈ s.erase u, w v := by
  have hz : pairExcess (s.erase u) w k = 0 := by
    apply pairExcess_eq_zero_of_pair_le
    intro a ha b hb hab
    have hsub : ({a, b} : Finset V) ⊆ s.erase u := by simp [insert_subset_iff, ha, hb]
    have hsum := sum_le_sum_of_subset_of_nonneg hsub (fun v hv _ ↦ hw v hv)
    rw [sum_pair hab] at hsum
    omega
  calc
    pairExcess s w k = pairExcess (insert u (s.erase u)) w k := by rw [insert_erase hu]
    _ = _ := by
      rw [pairExcess_insert _ _ _ (notMem_erase _ _), hz, zero_add]
      apply sum_congr rfl
      intro v hv
      rw [hwu]
      have heq : k + w v - k = w v := by ring
      rw [heq, max_eq_left (hw v hv)]

lemma pair_weight_le_total (s : Finset V) (w : V → ℤ)
    (hw : ∀ v ∈ s, 0 ≤ w v) {a b : V} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    w a + w b ≤ ∑ v ∈ s, w v := by
  classical
  have hsub : ({a, b} : Finset V) ⊆ s := by simp [insert_subset_iff, ha, hb]
  have hsum := sum_le_sum_of_subset_of_nonneg hsub (fun v hv _ ↦ hw v hv)
  rwa [sum_pair hab] at hsum

lemma pairExcess_hub_unit_weights [DecidableEq V] (s : Finset V) (w : V → ℤ) (k : ℤ) (u : V)
    (hu : u ∈ s) (hk : 2 ≤ k) (hwu : w u = k)
    (hw : ∀ v ∈ s.erase u, 0 ≤ w v ∧ w v ≤ 1) :
    pairExcess s w k = ∑ v ∈ s.erase u, w v := by
  have hz : pairExcess (s.erase u) w k = 0 := by
    apply pairExcess_eq_zero_of_pair_le
    intro a ha b hb hab
    have := hw a ha
    have := hw b hb
    omega
  calc
    pairExcess s w k = pairExcess (insert u (s.erase u)) w k := by rw [insert_erase hu]
    _ = _ := by
      rw [pairExcess_insert _ _ _ (notMem_erase _ _), hz, zero_add]
      apply sum_congr rfl
      intro v hv
      rw [hwu]
      have heq : k + w v - k = w v := by ring
      rw [heq, max_eq_left (hw v hv).1]

/-- A unit-weight star plus `h` residual units has at most `k-1` pair
excess at threshold `h+1`, provided a residual unit exists. -/
lemma pairExcess_unit_residual (s : Finset V) (e g : V → ℤ) (k h : ℤ)
    (he : ∀ v ∈ s, 0 ≤ e v ∧ e v ≤ 1) (hg : ∀ v ∈ s, 0 ≤ g v)
    (hes : ∑ v ∈ s, e v = k) (hgs : ∑ v ∈ s, g v = h)
    (hk : 1 ≤ k) (hh : 1 ≤ h) :
    pairExcess s (fun v ↦ e v + g v) (h + 1) ≤ k - 1 := by
  classical
  obtain ⟨u, hu, hgu⟩ : ∃ u ∈ s, 0 < g u := by
    by_contra! hn
    have hnon : (∑ v ∈ s, g v) ≤ 0 := sum_nonpos hn
    omega
  have hgerase : (∑ v ∈ s.erase u, g v) = h - g u := by
    have hs := sum_erase_add s g hu
    omega
  have hz : pairExcess (s.erase u) (fun v ↦ e v + g v) (h + 1) = 0 := by
    apply pairExcess_eq_zero_of_pair_le
    intro a ha b hb hab
    have hp := pair_weight_le_total (s.erase u) g (fun v hv ↦ hg v (mem_of_mem_erase hv)) ha hb hab
    rw [hgerase] at hp
    have hea := he a (mem_of_mem_erase ha)
    have heb := he b (mem_of_mem_erase hb)
    omega
  have hsplit : pairExcess s (fun v ↦ e v + g v) (h + 1) =
      ∑ v ∈ s.erase u, max (e u + g u + (e v + g v) - (h + 1)) 0 := by
    calc
      _ = pairExcess (insert u (s.erase u)) (fun v ↦ e v + g v) (h + 1) := by
        rw [insert_erase hu]
      _ = _ := by rw [pairExcess_insert _ _ _ (notMem_erase _ _), hz, zero_add]
  rw [hsplit]
  have heu := he u hu
  by_cases heuz : e u = 0
  · have hzero : (∑ v ∈ s.erase u, max (e u + g u + (e v + g v) - (h + 1)) 0) = 0 := by
      apply sum_eq_zero
      intro v hv
      have hp := pair_weight_le_total s g hg hu (mem_of_mem_erase hv) (ne_of_mem_erase hv).symm
      have hev := he v (mem_of_mem_erase hv)
      rw [hgs] at hp
      exact max_eq_right (by omega)
    rw [hzero]
    omega
  · have heu1 : e u = 1 := by omega
    have hbound : (∑ v ∈ s.erase u, max (e u + g u + (e v + g v) - (h + 1)) 0) ≤
        ∑ v ∈ s.erase u, e v := by
      apply sum_le_sum
      intro v hv
      have hp := pair_weight_le_total s g hg hu (mem_of_mem_erase hv) (ne_of_mem_erase hv).symm
      have hev := he v (mem_of_mem_erase hv)
      rw [hgs] at hp
      exact max_le (by omega) hev.1
    have hsum := sum_erase_add s e hu
    omega

lemma sum_truncated_pred_le (s : Finset V) (w : V → ℤ)
    (hw : ∀ v ∈ s, 0 ≤ w v) (hs : 1 ≤ ∑ v ∈ s, w v) :
    (∑ v ∈ s, max (w v - 1) 0) ≤ (∑ v ∈ s, w v) - 1 := by
  classical
  obtain ⟨u, hu, hwu⟩ : ∃ u ∈ s, 0 < w u := by
    by_contra! hn
    have hsum : (∑ v ∈ s, w v) ≤ 0 := sum_nonpos hn
    omega
  have hrest : (∑ v ∈ s.erase u, max (w v - 1) 0) ≤ ∑ v ∈ s.erase u, w v := by
    apply sum_le_sum
    intro v hv
    exact max_le (by omega) (hw v (mem_of_mem_erase hv))
  have hsum := sum_erase_add s (fun v ↦ max (w v - 1) 0) hu
  have htotal := sum_erase_add s w hu
  have heq : max (w u - 1) 0 = w u - 1 := max_eq_left (by omega)
  rw [heq] at hsum
  omega

lemma pairExcess_above_hub_le [DecidableEq V] (s : Finset V) (w : V → ℤ) (k h : ℤ) (u : V)
    (hu : u ∈ s) (hwu : w u = k) (hw : ∀ v ∈ s.erase u, 0 ≤ w v)
    (hs : ∑ v ∈ s.erase u, w v = h) (hh : 1 ≤ h) (hhk : h ≤ k + 1) :
    pairExcess s w (k + 1) ≤ h - 1 := by
  have hz : pairExcess (s.erase u) w (k + 1) = 0 := by
    apply pairExcess_eq_zero_of_pair_le
    intro a ha b hb hab
    have := pair_weight_le_total (s.erase u) w hw ha hb hab
    omega
  have hsplit : pairExcess s w (k + 1) = ∑ v ∈ s.erase u, max (w v - 1) 0 := by
    calc
      _ = pairExcess (insert u (s.erase u)) w (k + 1) := by rw [insert_erase hu]
      _ = _ := by
        rw [pairExcess_insert _ _ _ (notMem_erase _ _), hz, zero_add]
        apply sum_congr rfl
        intro v hv
        rw [hwu]
        congr 1
        ring
  rw [hsplit]
  have hbound := sum_truncated_pred_le (s.erase u) w hw (by omega)
  rwa [hs] at hbound

lemma pairExcess_restrict_of_ne (s t : Finset V) (w : V → ℤ) (k : ℤ)
    (ht : t ⊆ s)
    (h : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → a ∉ t → w a + w b ≤ k) :
    pairExcess s w k = pairExcess t w k := by
  classical
  symm
  apply sum_subset (powersetCard_mono ht)
  intro p hp hpt
  obtain ⟨hps, hc⟩ := mem_powersetCard.mp hp
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hc
  have ha : a ∈ s := hps (by simp)
  have hb : b ∈ s := hps (by simp)
  have ht' : ¬ (a ∈ t ∧ b ∈ t) := by
    simpa [mem_powersetCard, insert_subset_iff, singleton_subset_iff, hab] using hpt
  rw [sum_pair hab]
  apply max_eq_right
  by_cases hat : a ∈ t
  · have hbt : b ∉ t := fun hb ↦ ht' ⟨hat, hb⟩
    have := h b hb a ha hab.symm hbt
    omega
  · exact sub_nonpos.mpr (h a ha b hb hab hat)

lemma pairExcess_unit_residual_two_supports (s : Finset V) (e g : V → ℤ) (h : ℤ)
    (he : ∀ v ∈ s, 0 ≤ e v ∧ e v ≤ 1) (hg : ∀ v ∈ s, 0 ≤ g v)
    (hgs : ∑ v ∈ s, g v = h) (u v : V) (hu : u ∈ s) (hv : v ∈ s)
    (huv : u ≠ v) (hgu : 0 < g u) (hgv : 0 < g v) :
    pairExcess s (fun v ↦ e v + g v) (h + 1) ≤ 1 := by
  classical
  have havoid : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ c ∈ s, c ≠ a → c ≠ b →
      0 < g c → (e a + g a) + (e b + g b) ≤ h + 1 := by
    intro a ha b hb hab c hc hca hcb hgc
    have hp := pair_weight_le_total (s.erase c) g (fun w hw ↦ hg w (mem_of_mem_erase hw))
      (mem_erase.mpr ⟨hca.symm, ha⟩) (mem_erase.mpr ⟨hcb.symm, hb⟩) hab
    have hsum := sum_erase_add s g hc
    have hea := he a ha
    have heb := he b hb
    omega
  have ht : ({u, v} : Finset V) ⊆ s := by simp [insert_subset_iff, hu, hv]
  rw [pairExcess_restrict_of_ne s {u, v} _ (h + 1) ht (by
    intro a ha b hb hab hat
    have hau : a ≠ u := by intro h; exact hat (by simp [h])
    have hav : a ≠ v := by intro h; exact hat (by simp [h])
    by_cases hbu : b = u
    · exact havoid a ha b hb hab v hv hav.symm (by simpa [hbu] using huv.symm) hgv
    · exact havoid a ha b hb hab u hu hau.symm (Ne.symm hbu) hgu)]
  rw [pairExcess_insert {v} _ _ (by simp [huv]),
    pairExcess_eq_zero_of_card_lt {v} _ _ (by simp)]
  simp only [zero_add, sum_singleton]
  have hp := pair_weight_le_total s g hg hu hv huv
  have heu := he u hu
  have hev := he v hv
  exact max_le (by omega) (by omega)

lemma exists_positive_pair_of_ne_zero (s : Finset V) (w : V → ℤ) (k : ℤ)
    (h : pairExcess s w k ≠ 0) : ∃ p ∈ s.powersetCard 2, k < ∑ v ∈ p, w v := by
  by_contra! hn
  apply h
  apply sum_eq_zero
  intro p hp
  exact max_eq_right (sub_nonpos.mpr (hn p hp))

lemma pairExcess_eq_one_of_unique (s : Finset V) (w : V → ℤ) (k : ℤ) (U : Finset V)
    (hU : U ∈ s.powersetCard 2) (hwU : (∑ v ∈ U, w v) = k + 1)
    (hunique : ∀ p ∈ s.powersetCard 2, k < ∑ v ∈ p, w v → p = U) :
    pairExcess s w k = 1 := by
  unfold pairExcess
  rw [sum_eq_single U]
  · rw [hwU]
    omega
  · intro p hp hpU
    have hle : (∑ v ∈ p, w v) ≤ k := by
      by_contra! hpos
      exact hpU (hunique p hp hpos)
    exact max_eq_right (sub_nonpos.mpr hle)
  · exact fun h ↦ (h hU).elim

lemma star_excess_bound_center (s : Finset V) (w : V → ℤ) (x k : ℤ)
    (hx0 : 0 ≤ x) (hx : x ≤ k) (hw : ∀ b ∈ s, 0 ≤ w b ∧ w b ≤ k)
    (hs : x + ∑ b ∈ s, w b ≤ 2 * k) :
    (∑ b ∈ s, max (x + w b - k) 0) ≤ x := by
  let L := s.filter fun b ↦ k < x + w b
  have hL : L ⊆ s := filter_subset _ _
  have hsum : (∑ b ∈ s, max (x + w b - k) 0) = ∑ b ∈ L, (x + w b - k) := by
    calc
      _ = ∑ b ∈ L, max (x + w b - k) 0 := by
        symm
        apply sum_subset hL
        intro b hb hbL
        have : x + w b ≤ k := by simpa [L, hb] using hbL
        exact max_eq_right (by omega)
      _ = _ := sum_congr rfl fun b hb ↦ max_eq_left
        (by have := (mem_filter.mp hb).2; omega)
  rw [hsum]
  by_cases hn : 2 ≤ L.card
  · have hsub : (∑ b ∈ L, w b) ≤ ∑ b ∈ s, w b :=
      sum_le_sum_of_subset_of_nonneg hL fun b hb _ ↦ (hw b hb).1
    have hcalc : (∑ b ∈ L, (x + w b - k)) =
        (∑ b ∈ L, w b) + (L.card : ℤ) * (x - k) := by
      simp_rw [show ∀ b, x + w b - k = w b + (x - k) by intro b; ring]
      simp [sum_add_distrib, mul_comm]
      ring
    rw [hcalc]
    have hn' : (2 : ℤ) ≤ L.card := by exact_mod_cast hn
    have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hn') (sub_nonpos.mpr hx)
    nlinarith
  · have hn' : (L.card : ℤ) ≤ 1 := by exact_mod_cast (show L.card ≤ 1 by omega)
    calc
      _ ≤ ∑ _b ∈ L, x := sum_le_sum fun b hb ↦ by have := (hw b (hL hb)).2; omega
      _ = (L.card : ℤ) * x := by simp [mul_comm]
      _ ≤ x := by nlinarith

lemma pairExcess_star_le_center [DecidableEq V] (s : Finset V) (w : V → ℤ) (k : ℤ) (u : V)
    (hu : u ∈ s) (hw : ∀ v ∈ s, 0 ≤ w v ∧ w v ≤ k) (hs : ∑ v ∈ s, w v ≤ 2 * k)
    (hstar : ∀ a ∈ s.erase u, ∀ b ∈ s.erase u, a ≠ b → w a + w b ≤ k) :
    pairExcess s w k ≤ w u := by
  have hz := pairExcess_eq_zero_of_pair_le (s.erase u) w k hstar
  have hsum : w u + ∑ v ∈ s.erase u, w v ≤ 2 * k := by
    have := sum_erase_add s w hu
    omega
  have hbound := star_excess_bound_center (s.erase u) w (w u) k (hw u hu).1 (hw u hu).2
    (fun v hv ↦ hw v (mem_of_mem_erase hv)) hsum
  calc
    pairExcess s w k = pairExcess (insert u (s.erase u)) w k := by rw [insert_erase hu]
    _ ≤ w u := by rw [pairExcess_insert _ _ _ (notMem_erase _ _), hz, zero_add]; exact hbound

end

end

/-! ### Upstream module `ErdosProblems/Erdos1010/PairFamily.lean` -/

section
/-! # Incidence counts for families of unordered pairs -/

open _root_.Finset

section

variable {V : Type*} [DecidableEq V]

/-- The number of members of the finite family containing a given vertex. -/
def pairDegree (H : Finset (Finset V)) (v : V) : ℕ :=
  (H.filter (fun p ↦ v ∈ p)).card

/-- Sum of endpoint weights over a family of unordered pairs. -/
def pairCharge (H : Finset (Finset V)) (w : V → ℤ) : ℤ :=
  ∑ p ∈ H, ∑ v ∈ p, w v

lemma pairDegree_le_card (H : Finset (Finset V)) (v : V) :
    pairDegree H v ≤ H.card := card_le_card (filter_subset _ _)

lemma pairCharge_eq_sum_degree (s : Finset V) (H : Finset (Finset V))
    (w : V → ℤ) (hH : ∀ p ∈ H, p ⊆ s) :
    pairCharge H w = ∑ v ∈ s, (pairDegree H v : ℤ) * w v := by
  unfold pairCharge
  calc
    _ = ∑ p ∈ H, ∑ v ∈ s, if v ∈ p then w v else 0 := by
      apply sum_congr rfl
      intro p hp
      rw [← sum_filter]
      congr 1
      ext v
      simp only [mem_filter]
      exact ⟨fun hv ↦ ⟨hH p hp hv, hv⟩, fun hv ↦ hv.2⟩
    _ = ∑ v ∈ s, ∑ p ∈ H, if v ∈ p then w v else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro v hv
      rw [← sum_filter]
      simp [pairDegree]

omit [DecidableEq V] in
lemma pairCharge_le_baseline (s : Finset V) (H : Finset (Finset V))
    (w : V → ℤ) (k : ℤ) (hH : H ⊆ s.powersetCard 2) :
    pairCharge H w ≤ k * H.card + pairExcess s w k := by
  have hpoint : pairCharge H w ≤
      ∑ p ∈ H, (k + max ((∑ v ∈ p, w v) - k) 0) := by
    apply sum_le_sum
    intro p hp
    have := le_max_left ((∑ v ∈ p, w v) - k) 0
    omega
  have hsub : (∑ p ∈ H, max ((∑ v ∈ p, w v) - k) 0) ≤
      pairExcess s w k :=
    sum_le_sum_of_subset_of_nonneg hH (fun _ _ _ ↦ le_max_right _ _)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at hpoint
  nlinarith

omit [DecidableEq V] in
lemma pairCharge_add (H : Finset (Finset V)) (w z : V → ℤ) :
    pairCharge H (fun v ↦ w v + z v) = pairCharge H w + pairCharge H z := by
  simp [pairCharge, sum_add_distrib]

lemma pairCharge_single_weight (s : Finset V) (H : Finset (Finset V))
    (u : V) (c : ℤ) (hH : ∀ p ∈ H, p ⊆ s) :
    pairCharge H (fun v ↦ if v = u then c else 0) = (pairDegree H u : ℤ) * c := by
  by_cases hu : u ∈ s
  · rw [pairCharge_eq_sum_degree s H _ hH]
    simp [mul_ite, hu]
  · have hd : pairDegree H u = 0 := by
      apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      intro p hp hup
      exact hu (hH p hp hup)
    rw [hd, Nat.cast_zero, zero_mul]
    apply sum_eq_zero
    intro p hp
    apply sum_eq_zero
    intro v hv
    rw [if_neg]
    intro hvu
    subst v
    exact hu (hH p hp hv)

/-- A hub correction costs its incidence degree, not the total edge count. -/
lemma pairCharge_le_hub_baseline (s : Finset V) (H : Finset (Finset V))
    (w : V → ℤ) (k c : ℤ) (u : V) (hH : H ⊆ s.powersetCard 2) :
    pairCharge H w ≤ k * H.card + c * pairDegree H u +
      pairExcess s (fun v ↦ w v - if v = u then c else 0) k := by
  let z : V → ℤ := fun v ↦ w v - if v = u then c else 0
  have hsplit : pairCharge H w = pairCharge H z + (pairDegree H u : ℤ) * c := by
    rw [← pairCharge_single_weight s H u c (fun p hp ↦ (mem_powersetCard.mp (hH hp)).1),
      ← pairCharge_add]
    congr 1
    funext v
    simp [z]
  have hb := pairCharge_le_baseline s H z k hH
  rw [hsplit]
  dsimp [z] at hb ⊢
  nlinarith

end

end

/-! ### Upstream module `ErdosProblems/Erdos1010/GraphPairs.lean` -/

section
/-! # The unordered-pair representation of the edges of a simple graph -/

open _root_.Finset

section

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma mem_pair_clique_iff (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) :
    {a, b} ∈ G.cliqueFinset 2 ↔ G.Adj a b := by
  by_cases h : a = b
  · subst b
    simp [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
  · simp [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff, h]

lemma pairDegree_cliqueFinset (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    pairDegree (G.cliqueFinset 2) v = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  symm
  unfold pairDegree
  apply card_bij (fun w _ ↦ ({v, w} : Finset V))
  · intro w hw
    apply mem_filter.mpr
    exact ⟨(mem_pair_clique_iff G v w).mpr (G.mem_neighborFinset v w |>.mp hw), by simp⟩
  · intro w hw u hu h
    have hwv : w ≠ v := (G.mem_neighborFinset v w |>.mp hw).ne.symm
    have hp : w ∈ ({v, u} : Finset V) := by rw [← h]; simp
    simpa [hwv] using hp
  · intro p hp
    obtain ⟨hpc, hv⟩ := mem_filter.mp hp
    have hc := (G.mem_cliqueFinset_iff.mp hpc).card_eq
    have herase : (p.erase v).card = 1 := by rw [card_erase_of_mem hv, hc]
    obtain ⟨w, hw⟩ := card_eq_one.mp herase
    have hpw : p = {v, w} := by rw [← hw, insert_erase hv]
    refine ⟨w, ?_, hpw.symm⟩
    apply G.mem_neighborFinset v w |>.mpr
    apply (mem_pair_clique_iff G v w).mp
    rwa [← hpw]

lemma pairCharge_cliqueFinset_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℤ) : pairCharge (G.cliqueFinset 2) w = ∑ v, (G.degree v : ℤ) * w v := by
  rw [pairCharge_eq_sum_degree univ _ _ (fun _ _ ↦ subset_univ _)]
  simp only [pairDegree_cliqueFinset]

lemma card_cliqueFinset_two (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.cliqueFinset 2).card = G.edgeFinset.card := by
  have hsum := pairCharge_cliqueFinset_eq G (fun _ ↦ 1)
  have hleft : pairCharge (G.cliqueFinset 2) (fun _ ↦ (1 : ℤ)) =
      2 * (G.cliqueFinset 2).card := by
    unfold pairCharge
    calc
      _ = ∑ _ ∈ G.cliqueFinset 2, (2 : ℤ) := by
        apply sum_congr rfl
        intro p hp
        simp [(G.mem_cliqueFinset_iff.mp hp).card_eq]
      _ = _ := by simp [mul_comm]
  have hdegree : (∑ v, (G.degree v : ℤ)) = 2 * (G.edgeFinset.card : ℤ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [hleft] at hsum
  simp only [mul_one] at hsum
  have : ((G.cliqueFinset 2).card : ℤ) = G.edgeFinset.card := by omega
  exact_mod_cast this

omit [DecidableEq V] in
lemma graph_weighted_degree_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℤ) (k : ℤ) :
    (∑ v, (G.degree v : ℤ) * w v) ≤ k * G.edgeFinset.card + pairExcess univ w k := by
  classical
  rw [← pairCharge_cliqueFinset_eq G]
  have hsub : G.cliqueFinset 2 ⊆ (univ : Finset V).powersetCard 2 := by
    intro p hp
    exact mem_powersetCard.mpr ⟨subset_univ _, (G.mem_cliqueFinset_iff.mp hp).card_eq⟩
  simpa [card_cliqueFinset_two] using pairCharge_le_baseline univ (G.cliqueFinset 2) w k hsub

lemma indicator_pairExcess (s : Finset V) :
    pairExcess univ (fun v ↦ if v ∈ s then (1 : ℤ) else 0) 1 = s.card.choose 2 := by
  rw [pairExcess_restrict univ s _ 1 (subset_univ _) (by
    intro a ha b hb has
    simp only [if_neg has, zero_add]
    split_ifs <;> omega)]
  unfold pairExcess
  calc
    _ = ∑ _p ∈ s.powersetCard 2, (1 : ℤ) := by
      apply sum_congr rfl
      intro p hp
      obtain ⟨hps, hc⟩ := mem_powersetCard.mp hp
      have hs : (∑ v ∈ p, if v ∈ s then (1 : ℤ) else 0) = 2 := by
        simp only [sum_congr rfl (fun v hv ↦ if_pos (hps hv)), sum_const,
          nsmul_eq_mul, mul_one, hc, Nat.cast_ofNat]
      rw [hs]
      norm_num
    _ = _ := by simp [card_powersetCard]

omit [DecidableEq V] in
/-- A leaf set contributes at most one per edge, plus its internal pairs. -/
lemma degree_sum_subset_le_edges_add_pairs (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) : (∑ v ∈ s, (G.degree v : ℤ)) ≤
      G.edgeFinset.card + (s.card.choose 2 : ℤ) := by
  classical
  have h := graph_weighted_degree_le G (fun v ↦ if v ∈ s then (1 : ℤ) else 0) 1
  rw [indicator_pairExcess] at h
  simpa [mul_ite] using h

omit [DecidableEq V] in
lemma degree_sum_subset_le_twice_edges (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) : (∑ v ∈ s, (G.degree v : ℤ)) ≤ 2 * G.edgeFinset.card := by
  have h : (∑ v ∈ s, (G.degree v : ℤ)) ≤ ∑ v, (G.degree v : ℤ) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ Nat.cast_nonneg _)
  have hd : (∑ v, (G.degree v : ℤ)) = 2 * G.edgeFinset.card := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rwa [hd] at h

lemma graph_weighted_degree_hub_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℤ) (k c : ℤ) (u : V) :
    (∑ v, (G.degree v : ℤ) * w v) ≤ k * G.edgeFinset.card + c * G.degree u +
      pairExcess univ (fun v ↦ w v - if v = u then c else 0) k := by
  rw [← pairCharge_cliqueFinset_eq G]
  have hsub : G.cliqueFinset 2 ⊆ (univ : Finset V).powersetCard 2 := by
    intro p hp
    exact mem_powersetCard.mpr ⟨subset_univ _, (G.mem_cliqueFinset_iff.mp hp).card_eq⟩
  simpa [card_cliqueFinset_two, pairDegree_cliqueFinset] using
    pairCharge_le_hub_baseline univ (G.cliqueFinset 2) w k c u hsub

lemma graph_weighted_degree_hub_sum_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℤ) (k l h : ℤ) (u : V) (hu : w u = k)
    (hw : ∀ v, v ≠ u → 0 ≤ w v) (hs : ∑ v ∈ univ.erase u, w v = h) (hh : h ≤ l) :
    (∑ v, (G.degree v : ℤ) * w v) ≤ l * G.edgeFinset.card +
      (k - l) * G.degree u + h := by
  let z : V → ℤ := fun v ↦ w v - if v = u then k - l else 0
  have hz : z u = l := by simp [z, hu]
  have hrest : ∀ v ∈ univ.erase u, z v = w v := by
    intro v hv
    simp [z, ne_of_mem_erase hv]
  have hsz : ∑ v ∈ univ.erase u, z v = h := by
    simpa only [sum_congr rfl hrest] using hs
  have he := pairExcess_hub univ z l u (mem_univ _) hz
    (fun v hv ↦ by rw [hrest v hv]; exact hw v (ne_of_mem_erase hv)) (by omega)
  have hc := graph_weighted_degree_hub_le G w l (k - l) u
  change (∑ v, (G.degree v : ℤ) * w v) ≤ _ + pairExcess univ z l at hc
  rwa [he, hsz] at hc

lemma graph_weighted_degree_hub_unit_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℤ) (k l h : ℤ) (u : V) (hu : w u = k) (hl : 2 ≤ l)
    (hw : ∀ v, v ≠ u → 0 ≤ w v ∧ w v ≤ 1) (hs : ∑ v ∈ univ.erase u, w v = h) :
    (∑ v, (G.degree v : ℤ) * w v) ≤ l * G.edgeFinset.card +
      (k - l) * G.degree u + h := by
  let z : V → ℤ := fun v ↦ w v - if v = u then k - l else 0
  have hz : z u = l := by simp [z, hu]
  have hrest : ∀ v ∈ univ.erase u, z v = w v := by
    intro v hv
    simp [z, ne_of_mem_erase hv]
  have hsz : ∑ v ∈ univ.erase u, z v = h := by
    simpa only [sum_congr rfl hrest] using hs
  have he := pairExcess_hub_unit_weights univ z l u (mem_univ _) hl hz
    (fun v hv ↦ by rw [hrest v hv]; exact hw v (ne_of_mem_erase hv))
  have hc := graph_weighted_degree_hub_le G w l (k - l) u
  change (∑ v, (G.degree v : ℤ) * w v) ≤ _ + pairExcess univ z l at hc
  rwa [he, hsz] at hc

end

end

/-! ### Upstream module `ErdosProblems/Erdos1010/GraphCuts.lean` -/

section
/-! # Finite cuts and internal edge counts -/

open _root_.Finset

section

variable {V : Type*} [Fintype V] [DecidableEq V]

def internalPairs (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (Finset V) :=
  (G.cliqueFinset 2).filter fun p ↦ p ⊆ S

def crossingPairs (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (Finset V) :=
  (G.cliqueFinset 2).filter fun p ↦ (p ∩ S).card = 1

def cutSize (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  (crossingPairs G S).card

omit [Fintype V] in
lemma pair_inter_card (p S : Finset V) (hp : p.card = 2) :
    (p ∩ S).card = (if (p ∩ S).card = 1 then 1 else 0) + 2 * (if p ⊆ S then 1 else 0) := by
  have hle : (p ∩ S).card ≤ 2 := by simpa [hp] using card_le_card (inter_subset_left : p ∩ S ⊆ p)
  by_cases hsub : p ⊆ S
  · rw [inter_eq_left.mpr hsub, hp]
    simp [hsub]
  · have hne : (p ∩ S).card ≠ 2 := by
      intro hcard
      have heq : p ∩ S = p := eq_of_subset_of_card_le inter_subset_left (by omega)
      exact hsub (inter_eq_left.mp heq)
    split_ifs <;> omega

omit [Fintype V] in
lemma sum_indicator_pair (p S : Finset V) :
    (∑ v ∈ p, if v ∈ S then (1 : ℤ) else 0) = (p ∩ S).card := by
  rw [← sum_filter]
  have heq : p.filter (fun v ↦ v ∈ S) = p ∩ S := by ext v; simp
  rw [heq]
  simp

lemma cut_degree_sum (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (cutSize G S : ℤ) + 2 * (internalPairs G S).card = ∑ v ∈ S, (G.degree v : ℤ) := by
  have hcharge := pairCharge_cliqueFinset_eq G (fun v ↦ if v ∈ S then (1 : ℤ) else 0)
  have hleft : pairCharge (G.cliqueFinset 2) (fun v ↦ if v ∈ S then (1 : ℤ) else 0) =
      (cutSize G S : ℤ) + 2 * (internalPairs G S).card := by
    unfold pairCharge
    simp_rw [sum_indicator_pair]
    have hpoint : ∀ p ∈ G.cliqueFinset 2, ((p ∩ S).card : ℤ) =
        (if (p ∩ S).card = 1 then 1 else 0) + 2 * (if p ⊆ S then 1 else 0) := by
      intro p hp
      exact_mod_cast pair_inter_card p S (G.mem_cliqueFinset_iff.mp hp).card_eq
    rw [sum_congr rfl hpoint, sum_add_distrib, ← mul_sum]
    simp only [← sum_filter]
    simp [cutSize, crossingPairs, internalPairs]
  rw [hleft] at hcharge
  simpa [mul_ite] using hcharge

lemma pair_inter_compl_card (p S : Finset V) :
    (p ∩ S).card + (p ∩ Sᶜ).card = p.card := by
  have hdis : Disjoint (p ∩ S) (p ∩ Sᶜ) := by
    apply disjoint_left.mpr
    intro v hv hw
    exact (mem_compl.mp (mem_inter.mp hw).2) (mem_inter.mp hv).2
  rw [← card_union_of_disjoint hdis]
  congr 1
  ext v
  simp only [mem_union, mem_inter, mem_compl]
  tauto

lemma cutSize_compl (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    cutSize G Sᶜ = cutSize G S := by
  unfold cutSize crossingPairs
  congr 1
  apply filter_congr
  intro p hp
  have hc := (G.mem_cliqueFinset_iff.mp hp).card_eq
  have hsum := pair_inter_compl_card p S
  omega

lemma cut_partition_edges (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (internalPairs G S).card + (internalPairs G Sᶜ).card + cutSize G S = G.edgeFinset.card := by
  have hS := cut_degree_sum G S
  have hSc := cut_degree_sum G Sᶜ
  rw [cutSize_compl] at hSc
  have hsum : (∑ v ∈ S, (G.degree v : ℤ)) + (∑ v ∈ Sᶜ, (G.degree v : ℤ)) =
      2 * G.edgeFinset.card := by
    rw [sum_add_sum_compl]
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  omega

lemma card_cliques_induce_finset (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (n : ℕ) :
    ((G.induce (S : Set V)).cliqueFinset n).card =
      ((G.cliqueFinset n).filter fun p ↦ p ⊆ S).card := by
  let f : (S : Set V) ↪ V := Function.Embedding.subtype _
  apply card_bij (fun p _ ↦ p.map f)
  · intro p hp
    apply mem_filter.mpr
    constructor
    · apply G.mem_cliqueFinset_iff.mpr
      exact (SimpleGraph.isNClique_induce_iff (S : Set V) p n).mp
        ((G.induce (S : Set V)).mem_cliqueFinset_iff.mp hp)
    · intro v hv
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hv
      exact a.property
  · intro p hp q hq heq
    exact Finset.map_injective f heq
  · intro p hp
    obtain ⟨hpG, hpS⟩ := mem_filter.mp hp
    let q : Finset (S : Set V) := p.subtype fun v ↦ v ∈ S
    have hmap : q.map f = p := subtype_map_of_mem hpS
    refine ⟨q, ?_, hmap⟩
    apply (G.induce (S : Set V)).mem_cliqueFinset_iff.mpr
    apply (SimpleGraph.isNClique_induce_iff (S : Set V) q n).mpr
    rw [show q.map (Function.Embedding.subtype _) = p from hmap]
    exact G.mem_cliqueFinset_iff.mp hpG

lemma card_internalPairs (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (internalPairs G S).card = (G.induce (S : Set V)).edgeFinset.card := by
  rw [← card_cliqueFinset_two, card_cliques_induce_finset]
  rfl

def trianglesAt (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset (Finset V) :=
  (G.cliqueFinset 3).filter fun p ↦ v ∈ p

lemma card_internalPairs_neighbors (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (internalPairs G (G.neighborFinset v)).card = (trianglesAt G v).card := by
  apply card_bij (fun p _ ↦ insert v p)
  · intro p hp
    obtain ⟨hpG, hpN⟩ := mem_filter.mp hp
    apply mem_filter.mpr
    refine ⟨G.mem_cliqueFinset_iff.mpr ?_, mem_insert_self _ _⟩
    exact (G.mem_cliqueFinset_iff.mp hpG).insert
      (fun w hw ↦ G.mem_neighborFinset v w |>.mp (hpN hw))
  · intro p hp q hq heq
    have hvp : v ∉ p := by
      intro h
      exact (G.mem_neighborFinset v v |>.mp ((mem_filter.mp hp).2 h)).ne rfl
    have hvq : v ∉ q := by
      intro h
      exact (G.mem_neighborFinset v v |>.mp ((mem_filter.mp hq).2 h)).ne rfl
    have h := congrArg (fun p : Finset V ↦ p.erase v) heq
    simpa [hvp, hvq] using h
  · intro p hp
    obtain ⟨hpG, hvp⟩ := mem_filter.mp hp
    have ht := G.mem_cliqueFinset_iff.mp hpG
    refine ⟨p.erase v, mem_filter.mpr ⟨G.mem_cliqueFinset_iff.mpr ?_, ?_⟩, insert_erase hvp⟩
    · exact ht.erase_of_mem hvp
    · intro w hw
      apply G.mem_neighborFinset v w |>.mpr
      exact ht.isClique hvp (mem_of_mem_erase hw) (ne_of_mem_erase hw).symm

lemma sum_card_trianglesAt (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ v, (trianglesAt G v).card) = 3 * (G.cliqueFinset 3).card := by
  unfold trianglesAt
  simp_rw [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  calc
    _ = ∑ p ∈ G.cliqueFinset 3, p.card := by
      apply sum_congr rfl
      intro p hp
      simp
    _ = ∑ _p ∈ G.cliqueFinset 3, 3 := by
      apply sum_congr rfl
      intro p hp
      exact (G.mem_cliqueFinset_iff.mp hp).card_eq
    _ = _ := by simp [mul_comm]

lemma sum_neighbor_cuts (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ v, (cutSize G (G.neighborFinset v) : ℤ)) + 6 * (G.cliqueFinset 3).card =
      ∑ v, (G.degree v : ℤ) ^ 2 := by
  have h :=
    sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ ↦ cut_degree_sum G (G.neighborFinset v))
  simp only [card_internalPairs_neighbors, sum_add_distrib, ← mul_sum] at h
  have htri : (∑ v, ((trianglesAt G v).card : ℤ)) = 3 * (G.cliqueFinset 3).card := by
    exact_mod_cast sum_card_trianglesAt G
  rw [htri] at h
  have hdeg : (∑ v, ∑ u ∈ G.neighborFinset v, (G.degree u : ℤ)) = ∑ v, (G.degree v : ℤ) ^ 2 := by
    have heq : ∀ v, G.neighborFinset v = univ.filter (G.Adj v) := by
      intro v
      ext u
      simp
    simp_rw [heq, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro u hu
    simp_rw [G.adj_comm]
    rw [← sum_filter, ← heq]
    simp [SimpleGraph.card_neighborFinset_eq_degree, pow_two]
  rw [hdeg] at h
  nlinarith only [h]

def IsMaximumCut (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop :=
  ∀ T : Finset V, cutSize G T ≤ cutSize G S

def cutImbalance (S : Finset V) : ℕ := max S.card Sᶜ.card

lemma isMaximumCut_compl (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    IsMaximumCut G Sᶜ ↔ IsMaximumCut G S := by simp only [IsMaximumCut, cutSize_compl]

lemma cutImbalance_compl (S : Finset V) : cutImbalance Sᶜ = cutImbalance S := by
  simp [cutImbalance, max_comm]

lemma exists_min_imbalance_maximum_cut (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ S : Finset V, IsMaximumCut G S ∧ S.card ≤ Sᶜ.card ∧
      ∀ T : Finset V, IsMaximumCut G T → cutImbalance S ≤ cutImbalance T := by
  classical
  obtain ⟨S₀, hS₀, hmax⟩ := (univ : Finset (Finset V)).exists_max_image (cutSize G)
    ⟨∅, mem_univ _⟩
  have hS₀max : IsMaximumCut G S₀ := fun T ↦ hmax T (mem_univ _)
  let F := (univ : Finset (Finset V)).filter (IsMaximumCut G)
  have hF : F.Nonempty := ⟨S₀, mem_filter.mpr ⟨mem_univ _, hS₀max⟩⟩
  obtain ⟨S, hSF, hmin⟩ := F.exists_min_image cutImbalance hF
  have hSmax := (mem_filter.mp hSF).2
  have hSmin : ∀ T, IsMaximumCut G T → cutImbalance S ≤ cutImbalance T :=
    fun T hT ↦ hmin T (mem_filter.mpr ⟨mem_univ _, hT⟩)
  by_cases hcard : S.card ≤ Sᶜ.card
  · exact ⟨S, hSmax, hcard, hSmin⟩
  · refine ⟨Sᶜ, (isMaximumCut_compl G S).mpr hSmax, ?_, ?_⟩
    · simp only [compl_compl]
      omega
    · intro T hT
      rw [cutImbalance_compl]
      exact hSmin T hT

omit [Fintype V] in
lemma pair_eq_of_mem {p : Finset V} {v : V} (hp : p.card = 2) (hv : v ∈ p) :
    ∃ w, w ≠ v ∧ p = {v, w} := by
  have hc : (p.erase v).card = 1 := by rw [card_erase_of_mem hv, hp]
  obtain ⟨w, hw⟩ := card_eq_one.mp hc
  have hwm : w ∈ p.erase v := by rw [hw]; simp
  exact ⟨w, ne_of_mem_erase hwm, by rw [← hw, insert_erase hv]⟩

lemma internalPairs_insert (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (v : V) (_ : v ∉ S) :
    internalPairs G (insert v S) = internalPairs G S ∪
      (G.neighborFinset v ∩ S).image (fun w ↦ ({v, w} : Finset V)) := by
  ext p
  simp only [internalPairs, mem_filter, mem_union, mem_image]
  constructor
  · rintro ⟨hpG, hpS⟩
    by_cases hvp : v ∈ p
    · obtain ⟨w, hwv, hpw⟩ := pair_eq_of_mem (G.mem_cliqueFinset_iff.mp hpG).card_eq hvp
      have hwS : w ∈ S := (mem_insert.mp (hpS (by rw [hpw]; simp))).resolve_left hwv
      have hvw : G.Adj v w := (mem_pair_clique_iff G v w).mp (hpw ▸ hpG)
      exact Or.inr ⟨w, mem_inter.mpr ⟨(G.mem_neighborFinset v w).mpr hvw, hwS⟩, hpw.symm⟩
    · left
      refine ⟨hpG, fun w hw ↦ ?_⟩
      exact (mem_insert.mp (hpS hw)).resolve_left (fun h ↦ hvp (h ▸ hw))
  · rintro (⟨hpG, hpS⟩ | ⟨w, hw, rfl⟩)
    · exact ⟨hpG, hpS.trans (subset_insert _ _)⟩
    · have hwN := (mem_inter.mp hw).1
      have hwS := (mem_inter.mp hw).2
      exact ⟨(mem_pair_clique_iff G v w).mpr ((G.mem_neighborFinset v w).mp hwN), by simp [hwS]⟩

lemma card_internalPairs_insert (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (v : V) (hv : v ∉ S) :
    (internalPairs G (insert v S)).card =
      (internalPairs G S).card + (G.neighborFinset v ∩ S).card := by
  rw [internalPairs_insert G S v hv, card_union_of_disjoint]
  · rw [card_image_of_injOn]
    intro a ha b hb heq
    have han : a ≠ v := ne_of_mem_of_not_mem (mem_inter.mp ha).2 hv
    change ({v, a} : Finset V) = {v, b} at heq
    have ham : a ∈ ({v, b} : Finset V) := by rw [← heq]; simp
    simpa [han] using ham
  · apply disjoint_left.mpr
    intro p hp hi
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hi
    exact hv ((mem_filter.mp hp).2 (by simp))

lemma cutSize_insert_relation (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (v : V) (hv : v ∉ S) :
    (cutSize G (insert v S) : ℤ) + 2 * (G.neighborFinset v ∩ S).card =
      (cutSize G S : ℤ) + G.degree v := by
  have hnew := cut_degree_sum G (insert v S)
  have hold := cut_degree_sum G S
  rw [card_internalPairs_insert G S v hv, Nat.cast_add, sum_insert hv] at hnew
  linarith

lemma neighbor_partition (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) :
    (G.neighborFinset v ∩ S).card + (G.neighborFinset v ∩ Sᶜ).card = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact pair_inter_compl_card _ _

lemma maximum_cut_external_ge_internal (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hmax : IsMaximumCut G S) (v : V) (hv : v ∉ S) :
    (G.neighborFinset v ∩ Sᶜ).card ≤ (G.neighborFinset v ∩ S).card := by
  have hmove := cutSize_insert_relation G S v hv
  have hpart := neighbor_partition G S v
  have hm := hmax (insert v S)
  omega

lemma minimum_imbalance_insert_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hmax : IsMaximumCut G S)
    (hmin : ∀ T, IsMaximumCut G T → cutImbalance S ≤ cutImbalance T)
    (hcard : S.card + 2 ≤ Sᶜ.card) (v : V) (hv : v ∉ S) :
    cutSize G (insert v S) < cutSize G S := by
  have hnewpart := card_add_card_compl (insert v S)
  have hpart := card_add_card_compl S
  rw [card_insert_of_notMem hv] at hnewpart
  have hscore : cutImbalance (insert v S) < cutImbalance S := by
    unfold cutImbalance
    rw [card_insert_of_notMem hv]
    omega
  have hle := hmax (insert v S)
  by_contra! hn
  have heq : cutSize G (insert v S) = cutSize G S := by omega
  have hnewmax : IsMaximumCut G (insert v S) := fun T ↦ by rw [heq]; exact hmax T
  have hmin' := hmin (insert v S) hnewmax
  omega

lemma minimum_imbalance_external_gt_internal (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hmax : IsMaximumCut G S)
    (hmin : ∀ T, IsMaximumCut G T → cutImbalance S ≤ cutImbalance T)
    (hcard : S.card + 2 ≤ Sᶜ.card) (v : V) (hv : v ∉ S) :
    (G.neighborFinset v ∩ Sᶜ).card < (G.neighborFinset v ∩ S).card := by
  have hmove := cutSize_insert_relation G S v hv
  have hpart := neighbor_partition G S v
  have hm := minimum_imbalance_insert_lt G S hmax hmin hcard v hv
  omega

lemma maximum_cut_square_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hmax : IsMaximumCut G S) :
    (∑ v, (G.degree v : ℤ) ^ 2) ≤ (Fintype.card V : ℤ) * cutSize G S +
      6 * (G.cliqueFinset 3).card := by
  have h := sum_neighbor_cuts G
  have hle : (∑ v, (cutSize G (G.neighborFinset v) : ℤ)) ≤
      (Fintype.card V : ℤ) * cutSize G S := by
    calc
      _ ≤ ∑ _v : V, (cutSize G S : ℤ) := sum_le_sum fun v _ ↦ by
        exact_mod_cast hmax (G.neighborFinset v)
      _ = _ := by simp
  linarith

omit [DecidableEq V] in
lemma degree_square_lower_even (G : SimpleGraph V) [DecidableRel G.Adj] (r t : ℤ)
    (hn : (Fintype.card V : ℤ) = 2 * r) (hm : (G.edgeFinset.card : ℤ) = r ^ 2 + t) :
    2 * r ^ 3 + 4 * r * t ≤ ∑ v, (G.degree v : ℤ) ^ 2 := by
  have hsum : (∑ v, (G.degree v : ℤ)) = 2 * (r ^ 2 + t) := by
    have h : (∑ v, (G.degree v : ℤ)) = 2 * G.edgeFinset.card := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    rwa [hm] at h
  have hnon : 0 ≤ ∑ v, ((G.degree v : ℤ) - r) ^ 2 := sum_nonneg fun v _ ↦ sq_nonneg _
  have heq : (∑ v, ((G.degree v : ℤ) - r) ^ 2) =
      (∑ v, (G.degree v : ℤ) ^ 2) - 2 * r * (∑ v, (G.degree v : ℤ)) +
      (Fintype.card V : ℤ) * r ^ 2 := by
    have hpoint : ∀ v, ((G.degree v : ℤ) - r) ^ 2 =
        (G.degree v : ℤ) ^ 2 - (2 * r) * (G.degree v : ℤ) + r ^ 2 := by intro v; ring
    simp_rw [hpoint]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum]
    simp
  rw [heq, hsum, hn] at hnon
  nlinarith only [hnon]

lemma maximum_cut_defect_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (r t : ℤ) (hr : 0 < r)
    (hn : (Fintype.card V : ℤ) = 2 * r) (hm : (G.edgeFinset.card : ℤ) = r ^ 2 + t)
    (hmax : IsMaximumCut G S) (hT : ((G.cliqueFinset 3).card : ℤ) < r * t) :
    r ^ 2 - cutSize G S < t := by
  have hcut := maximum_cut_square_bound G S hmax
  have hsq := degree_square_lower_even G r t hn hm
  rw [hn] at hcut
  by_contra! hbad
  have hp := mul_nonneg (le_of_lt hr) (show 0 ≤ r ^ 2 - cutSize G S - t by omega)
  nlinarith

lemma cliques_induce_finset_map (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (n : ℕ) :
    ((G.induce (S : Set V)).cliqueFinset n).map
      ⟨Finset.map (Function.Embedding.subtype _), Finset.map_injective _⟩ =
      (G.cliqueFinset n).filter (fun p ↦ p ⊆ S) := by
  ext p
  constructor
  · intro hp
    obtain ⟨q, hq, rfl⟩ := mem_map.mp hp
    apply mem_filter.mpr
    constructor
    · apply G.mem_cliqueFinset_iff.mpr
      exact (SimpleGraph.isNClique_induce_iff (S : Set V) q n).mp
        ((G.induce (S : Set V)).mem_cliqueFinset_iff.mp hq)
    · intro v hv
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hv
      exact a.property
  · intro hp
    obtain ⟨hpG, hpS⟩ := mem_filter.mp hp
    let q : Finset (S : Set V) := p.subtype (fun v ↦ v ∈ S)
    have hmap : q.map (Function.Embedding.subtype _) = p := subtype_map_of_mem hpS
    apply mem_map.mpr
    refine ⟨q, ?_, hmap⟩
    apply (G.induce (S : Set V)).mem_cliqueFinset_iff.mpr
    apply (SimpleGraph.isNClique_induce_iff (S : Set V) q n).mpr
    rw [hmap]
    exact G.mem_cliqueFinset_iff.mp hpG

lemma pairCharge_internalPairs (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (w : V → ℤ) : pairCharge (internalPairs G S) w =
      ∑ v : (S : Set V), ((G.induce (S : Set V)).degree v : ℤ) * w v.val := by
  rw [← pairCharge_cliqueFinset_eq]
  unfold internalPairs
  rw [← cliques_induce_finset_map G S 2]
  simp [pairCharge]

end

end

/-! ### Upstream module `ErdosProblems/Erdos1010/Bipartite.lean` -/

section
/-! # Finite bipartite missing-edge bookkeeping

A bipartite edge is represented by its ordered pair of endpoints. The
ordering records the two sides, not an orientation of the original graph.
-/

open _root_.Finset

namespace Bipartite

variable {A B : Type*} [DecidableEq A] [DecidableEq B]

def leftDegree (M : Finset (A × B)) (a : A) : ℕ :=
  (M.filter fun e ↦ e.1 = a).card

def rightDegree (M : Finset (A × B)) (b : B) : ℕ :=
  (M.filter fun e ↦ e.2 = b).card

def eraseLeft (M : Finset (A × B)) (a : A) : Finset (A × B) :=
  M.filter fun e ↦ e.1 ≠ a

def transpose (M : Finset (A × B)) : Finset (B × A) :=
  M.map (Equiv.prodComm A B).toEmbedding

omit [DecidableEq A] [DecidableEq B] in
lemma card_transpose (M : Finset (A × B)) : (transpose M).card = M.card := by
  simp [transpose]

omit [DecidableEq A] in
lemma leftDegree_transpose (M : Finset (A × B)) (b : B) :
    leftDegree (transpose M) b = rightDegree M b := by
  simp [leftDegree, rightDegree, transpose, filter_map, Function.comp_def]
  rfl

omit [DecidableEq B] in
lemma rightDegree_transpose (M : Finset (A × B)) (a : A) :
    rightDegree (transpose M) a = leftDegree M a := by
  simp [leftDegree, rightDegree, transpose, filter_map, Function.comp_def]
  rfl

omit [DecidableEq B] in
lemma leftDegree_le_card (M : Finset (A × B)) (a : A) : leftDegree M a ≤ M.card :=
  card_le_card (filter_subset _ _)

omit [DecidableEq A] in
lemma rightDegree_le_card (M : Finset (A × B)) (b : B) : rightDegree M b ≤ M.card :=
  card_le_card (filter_subset _ _)

omit [DecidableEq B] in
lemma sum_leftDegree (M : Finset (A × B)) (s : Finset A) :
    (∑ a ∈ s, leftDegree M a) = (M.filter fun e ↦ e.1 ∈ s).card :=
  sum_card_fiberwise_eq_card_filter M s Prod.fst

omit [DecidableEq A] in
lemma sum_rightDegree (M : Finset (A × B)) (s : Finset B) :
    (∑ b ∈ s, rightDegree M b) = (M.filter fun e ↦ e.2 ∈ s).card :=
  sum_card_fiberwise_eq_card_filter M s Prod.snd

omit [DecidableEq B] in
lemma sum_leftDegree_univ [Fintype A] (M : Finset (A × B)) :
    ∑ a, leftDegree M a = M.card := by simp [sum_leftDegree]

omit [DecidableEq A] in
lemma sum_rightDegree_univ [Fintype B] (M : Finset (A × B)) :
    ∑ b, rightDegree M b = M.card := by simp [sum_rightDegree]

omit [DecidableEq B] in
lemma leftDegree_add_card_eraseLeft (M : Finset (A × B)) (a : A) :
    leftDegree M a + (eraseLeft M a).card = M.card :=
  card_filter_add_card_filter_not _

omit [DecidableEq B] in
lemma leftDegree_eraseLeft_self (M : Finset (A × B)) (a : A) :
    leftDegree (eraseLeft M a) a = 0 := by
  simp [leftDegree, eraseLeft, filter_filter]

omit [DecidableEq B] in
lemma leftDegree_eraseLeft_of_ne (M : Finset (A × B)) {a u : A} (h : a ≠ u) :
    leftDegree (eraseLeft M u) a = leftDegree M a := by
  unfold leftDegree eraseLeft
  congr 1
  ext e
  simp only [mem_filter]
  constructor
  · exact fun he ↦ ⟨he.1.1, he.2⟩
  · rintro ⟨he, hea⟩
    exact ⟨⟨he, fun heu ↦ h (hea.symm.trans heu)⟩, hea⟩

lemma rightDegree_eraseLeft (M : Finset (A × B)) (u : A) (b : B) :
    rightDegree M b = (if (u, b) ∈ M then 1 else 0) + rightDegree (eraseLeft M u) b := by
  have hsplit := card_filter_add_card_filter_not
    (s := M.filter fun e ↦ e.2 = b) (fun e ↦ e.1 = u)
  have hsingle : ((M.filter fun e ↦ e.2 = b).filter fun e ↦ e.1 = u) =
      if (u, b) ∈ M then {(u, b)} else ∅ := by
    ext e
    by_cases h : (u, b) ∈ M <;> simp [h, Prod.ext_iff] <;> aesop
  have hres : ((M.filter fun e ↦ e.2 = b).filter fun e ↦ e.1 ≠ u) =
      (eraseLeft M u).filter fun e ↦ e.2 = b := by
    ext e
    simp [eraseLeft, and_left_comm, and_comm]
  rw [hsingle, hres] at hsplit
  by_cases h : (u, b) ∈ M <;> simpa [rightDegree, h] using hsplit.symm

lemma degree_sums_le_card_add_cross (M : Finset (A × B)) (s : Finset A) (t : Finset B) :
    (∑ a ∈ s, leftDegree M a) + (∑ b ∈ t, rightDegree M b) ≤
      M.card + (M.filter fun e ↦ e.1 ∈ s ∧ e.2 ∈ t).card := by
  rw [sum_leftDegree, sum_rightDegree]
  have h := card_union_add_card_inter (M.filter fun e ↦ e.1 ∈ s)
    (M.filter fun e ↦ e.2 ∈ t)
  have hi : (M.filter fun e ↦ e.1 ∈ s) ∩ (M.filter fun e ↦ e.2 ∈ t) =
      M.filter fun e ↦ e.1 ∈ s ∧ e.2 ∈ t := by ext e; simp only [mem_inter, mem_filter]; tauto
  have hu : (M.filter fun e ↦ e.1 ∈ s) ∪ (M.filter fun e ↦ e.2 ∈ t) ⊆ M :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  rw [hi] at h
  have hc := card_le_card hu
  omega

lemma cross_card_le (M : Finset (A × B)) (s : Finset A) (t : Finset B) :
    (M.filter fun e ↦ e.1 ∈ s ∧ e.2 ∈ t).card ≤ s.card * t.card := by
  rw [← card_product]
  apply card_le_card
  intro e he
  exact mem_product.mpr (mem_filter.mp he).2

lemma degree_sums_le_card_add_product (M : Finset (A × B)) (s : Finset A) (t : Finset B) :
    (∑ a ∈ s, leftDegree M a) + (∑ b ∈ t, rightDegree M b) ≤ M.card + s.card * t.card :=
  (degree_sums_le_card_add_cross M s t).trans (Nat.add_le_add_left (cross_card_le M s t) _)

omit [DecidableEq B] in
lemma eraseLeft_eq_empty_of_star (M : Finset (A × B)) (u : A)
    (hu : leftDegree M u = M.card) : eraseLeft M u = ∅ := by
  apply card_eq_zero.mp
  have := leftDegree_add_card_eraseLeft M u
  omega

omit [DecidableEq B] in
lemma leftDegree_of_star (M : Finset (A × B)) (u a : A)
    (hu : leftDegree M u = M.card) : leftDegree M a = if a = u then M.card else 0 := by
  by_cases ha : a = u
  · simpa [ha] using hu
  · rw [if_neg ha, ← leftDegree_eraseLeft_of_ne M ha, eraseLeft_eq_empty_of_star M u hu]
    simp [leftDegree]

lemma rightDegree_of_star (M : Finset (A × B)) (u : A) (b : B)
    (hu : leftDegree M u = M.card) : rightDegree M b = if (u, b) ∈ M then 1 else 0 := by
  rw [rightDegree_eraseLeft M u b, eraseLeft_eq_empty_of_star M u hu]
  simp [rightDegree]

lemma card_right_neighbors [Fintype B] (M : Finset (A × B)) (u : A) :
    (univ.filter fun b ↦ (u, b) ∈ M).card = leftDegree M u := by
  unfold leftDegree
  apply card_bij (fun b _ ↦ (u, b))
  · intro b hb
    exact mem_filter.mpr ⟨(mem_filter.mp hb).2, rfl⟩
  · intro b hb c hc h
    exact Prod.mk.inj h |>.2
  · intro e he
    obtain ⟨he, heu⟩ := mem_filter.mp he
    refine ⟨e.2, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · simpa [← heu] using he
    · exact Prod.ext heu.symm rfl

lemma leftDegree_le_one_of_right_star (M : Finset (A × B)) (v : B)
    (hv : rightDegree M v = M.card) (a : A) : leftDegree M a ≤ 1 := by
  have ht : leftDegree (transpose M) v = (transpose M).card := by
    rwa [leftDegree_transpose, card_transpose]
  have hd := rightDegree_of_star (transpose M) v a ht
  rw [rightDegree_transpose] at hd
  split_ifs at hd <;> omega

lemma double_hubs_residual_star (M : Finset (A × B)) (u : A) (v : B)
    (h : leftDegree M u + rightDegree M v = M.card + 1) :
    (u, v) ∈ M ∧ rightDegree (eraseLeft M u) v = (eraseLeft M u).card := by
  have he := leftDegree_add_card_eraseLeft M u
  have hd := rightDegree_eraseLeft M u v
  have hle := rightDegree_le_card (eraseLeft M u) v
  by_cases huv : (u, v) ∈ M
  · simp only [if_pos huv] at hd
    exact ⟨huv, by omega⟩
  · simp only [if_neg huv] at hd
    omega

lemma double_hubs_left_le_one (M : Finset (A × B)) (u : A) (v : B)
    (h : leftDegree M u + rightDegree M v = M.card + 1) (a : A) (ha : a ≠ u) :
    leftDegree M a ≤ 1 := by
  rw [← leftDegree_eraseLeft_of_ne M ha]
  exact leftDegree_le_one_of_right_star (eraseLeft M u) v (double_hubs_residual_star M u v h).2 a

lemma double_hubs_right_le_one (M : Finset (A × B)) (u : A) (v : B)
    (h : leftDegree M u + rightDegree M v = M.card + 1) (b : B) (hb : b ≠ v) :
    rightDegree M b ≤ 1 := by
  have ht : leftDegree (transpose M) v + rightDegree (transpose M) u = (transpose M).card + 1 := by
    simpa [leftDegree_transpose, rightDegree_transpose, card_transpose, add_comm] using h
  simpa [leftDegree_transpose] using double_hubs_left_le_one (transpose M) v u ht b hb

lemma exists_max_degree [Finite A] [Finite B] (M : Finset (A × B)) (hM : M.Nonempty) :
    ∃ k : ℕ, 0 < k ∧ (∀ a, leftDegree M a ≤ k) ∧ (∀ b, rightDegree M b ≤ k) ∧
      ((∃ a, leftDegree M a = k) ∨ ∃ b, rightDegree M b = k) := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  obtain ⟨⟨a, b⟩, hab⟩ := hM
  let f : A ⊕ B → ℕ := Sum.elim (leftDegree M) (rightDegree M)
  obtain ⟨u, hu, hmax⟩ := (univ : Finset (A ⊕ B)).exists_max_image f
    ⟨Sum.inl a, mem_univ _⟩
  have hpos : 0 < leftDegree M a := by
    apply card_pos.mpr
    exact ⟨(a, b), mem_filter.mpr ⟨hab, rfl⟩⟩
  refine ⟨f u, lt_of_lt_of_le hpos (hmax (Sum.inl a) (mem_univ _)),
    (fun a ↦ hmax (Sum.inl a) (mem_univ _)),
    (fun b ↦ hmax (Sum.inr b) (mem_univ _)), ?_⟩
  cases u with
  | inl a => exact Or.inl ⟨a, rfl⟩
  | inr b => exact Or.inr ⟨b, rfl⟩

omit [DecidableEq B] in
lemma leftDegree_pos_of_mem (M : Finset (A × B)) {a : A} {b : B} (hab : (a, b) ∈ M) :
    0 < leftDegree M a := card_pos.mpr ⟨(a, b), mem_filter.mpr ⟨hab, rfl⟩⟩

omit [DecidableEq A] in
lemma rightDegree_pos_of_mem (M : Finset (A × B)) {a : A} {b : B} (hab : (a, b) ∈ M) :
    0 < rightDegree M b := card_pos.mpr ⟨(a, b), mem_filter.mpr ⟨hab, rfl⟩⟩

omit [DecidableEq B] in
lemma exists_two_right_neighbors [Finite B] (M : Finset (A × B)) (a : A)
    (ha : 2 ≤ leftDegree M a) : ∃ b c, b ≠ c ∧ (a, b) ∈ M ∧ (a, c) ∈ M := by
  classical
  let := Fintype.ofFinite B
  have hcard : 1 < (univ.filter fun b ↦ (a, b) ∈ M).card := by rw [card_right_neighbors]; omega
  obtain ⟨b, hb, c, hc, hbc⟩ := one_lt_card.mp hcard
  exact ⟨b, c, hbc, (mem_filter.mp hb).2, (mem_filter.mp hc).2⟩

lemma degree_sums_equality_cover (M : Finset (A × B)) (s : Finset A) (t : Finset B)
    (h : (∑ a ∈ s, leftDegree M a) + (∑ b ∈ t, rightDegree M b) =
      M.card + s.card * t.card) : ∀ e ∈ M, e.1 ∈ s ∨ e.2 ∈ t := by
  rw [sum_leftDegree, sum_rightDegree] at h
  let L := M.filter fun e ↦ e.1 ∈ s
  let R := M.filter fun e ↦ e.2 ∈ t
  have hsum := card_union_add_card_inter L R
  have hinter : L ∩ R ⊆ s ×ˢ t := by
    intro e he
    exact mem_product.mpr ⟨(mem_filter.mp (mem_inter.mp he).1).2,
      (mem_filter.mp (mem_inter.mp he).2).2⟩
  have hcross : (L ∩ R).card ≤ s.card * t.card := by
    simpa only [card_product] using card_le_card hinter
  have hsub : L ∪ R ⊆ M := union_subset (filter_subset _ _) (filter_subset _ _)
  have hcard : M.card ≤ (L ∪ R).card := by dsimp [L, R] at hsum hcross ⊢; omega
  have heq : L ∪ R = M := eq_of_subset_of_card_le hsub hcard
  intro e he
  rw [← heq] at he
  rcases mem_union.mp he with he | he
  · exact Or.inl (mem_filter.mp he).2
  · exact Or.inr (mem_filter.mp he).2

omit [DecidableEq B] in
lemma exists_right_neighbor_outside [Finite B] (M : Finset (A × B)) (a : A) (t : Finset B)
    (h : t.card < leftDegree M a) : ∃ b, (a, b) ∈ M ∧ b ∉ t := by
  classical
  let := Fintype.ofFinite B
  have hn : ¬ (univ.filter fun b ↦ (a, b) ∈ M) ⊆ t := by
    intro hsub
    have hc := card_le_card hsub
    rw [card_right_neighbors] at hc
    omega
  obtain ⟨b, hb, hbt⟩ := not_subset.mp hn
  exact ⟨b, (mem_filter.mp hb).2, hbt⟩

omit [DecidableEq B] in
lemma exists_edge_left_outside (M : Finset (A × B)) (s : Finset A)
    (h : (∑ a ∈ s, leftDegree M a) < M.card) : ∃ e ∈ M, e.1 ∉ s := by
  have hs := card_filter_add_card_filter_not (s := M) (fun e ↦ e.1 ∈ s)
  rw [← sum_leftDegree] at hs
  have hp : 0 < (M.filter fun e ↦ e.1 ∉ s).card := by omega
  obtain ⟨e, he⟩ := card_pos.mp hp
  exact ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2⟩

lemma card_left_neighbors [Fintype A] (M : Finset (A × B)) (b : B) :
    (univ.filter fun a ↦ (a, b) ∈ M).card = rightDegree M b := by
  unfold rightDegree
  apply card_bij (fun a _ ↦ (a, b))
  · intro a ha
    exact mem_filter.mpr ⟨(mem_filter.mp ha).2, rfl⟩
  · intro a ha c hc h
    exact Prod.mk.inj h |>.1
  · intro e he
    obtain ⟨he, heb⟩ := mem_filter.mp he
    refine ⟨e.1, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · simpa [← heb] using he
    · exact Prod.ext rfl heb.symm

end Bipartite

end

/-! ### Upstream module `ErdosProblems/Erdos1010/CutBipartite.lean` -/

section
/-! # The bipartite representation attached to a vertex cut -/

open _root_.Finset

section

open Bipartite

variable {V : Type*} [Fintype V] [DecidableEq V]

def missingDegree (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) : ℕ :=
  (S.filter fun w ↦ ¬G.Adj v w).card

def missingCross (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Finset (↥(S : Set V) × ↥((Sᶜ : Finset V) : Set V)) :=
  univ.filter fun e ↦ ¬G.Adj e.1.val e.2.val

def presentCross (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Finset (↥(S : Set V) × ↥((Sᶜ : Finset V) : Set V)) :=
  univ.filter fun e ↦ G.Adj e.1.val e.2.val

omit [DecidableEq V] [Fintype V] in
lemma card_filter_subtype (S : Finset V) (P : V → Prop) [DecidablePred P] :
    ((univ : Finset (S : Set V)).filter fun v ↦ P v.val).card = (S.filter P).card := by
  apply card_bij (fun v _ ↦ v.val)
  · intro v hv
    exact mem_filter.mpr ⟨v.property, (mem_filter.mp hv).2⟩
  · intro a ha b hb h
    exact Subtype.ext h
  · intro v hv
    obtain ⟨hvS, hvP⟩ := mem_filter.mp hv
    exact ⟨⟨v, hvS⟩, mem_filter.mpr ⟨mem_univ _, hvP⟩, rfl⟩

lemma card_neighbor_filter_subtype (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) :
    ((univ : Finset (S : Set V)).filter fun w ↦ G.Adj v w.val).card =
      (G.neighborFinset v ∩ S).card := by
  rw [card_filter_subtype]
  congr 1
  ext w
  simp [and_comm]

lemma degree_induce_finset (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : (S : Set V)) :
    (G.induce (S : Set V)).degree v = (G.neighborFinset v.val ∩ S).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : (G.induce (S : Set V)).neighborFinset v = univ.filter (fun w ↦ G.Adj v.val w.val) := by
    ext w
    simp
  rw [heq]
  exact card_neighbor_filter_subtype G S v.val

lemma leftDegree_missingCross (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : (S : Set V)) :
    leftDegree (missingCross G S) v = missingDegree G Sᶜ v.val := by
  rw [← card_right_neighbors]
  simp only [missingCross, mem_filter, mem_univ, true_and]
  exact card_filter_subtype Sᶜ (fun w ↦ ¬G.Adj v.val w)

lemma rightDegree_missingCross (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : ((Sᶜ : Finset V) : Set V)) :
    rightDegree (missingCross G S) v = missingDegree G S v.val := by
  rw [← card_left_neighbors]
  simp only [missingCross, mem_filter, mem_univ, true_and]
  simpa [missingDegree, G.adj_comm] using card_filter_subtype S (fun w ↦ ¬G.Adj w v.val)

lemma missingDegree_add_neighbors (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) : missingDegree G S v + (G.neighborFinset v ∩ S).card = S.card := by
  have h := card_filter_add_card_filter_not (s := S) (fun w ↦ G.Adj v w)
  have heq : S.filter (G.Adj v) = G.neighborFinset v ∩ S := by ext w; simp [and_comm]
  rw [heq] at h
  unfold missingDegree
  omega

lemma crossing_pair_representation (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {p : Finset V} (hp : p ∈ crossingPairs G S) :
    ∃ a b, a ∈ S ∧ b ∉ S ∧ G.Adj a b ∧ p = {a, b} := by
  obtain ⟨hpG, hpI⟩ := mem_filter.mp hp
  obtain ⟨a, ha⟩ := card_eq_one.mp hpI
  have ham : a ∈ p ∩ S := by rw [ha]; simp
  have hap := (mem_inter.mp ham).1
  have haS := (mem_inter.mp ham).2
  have hc := (G.mem_cliqueFinset_iff.mp hpG).card_eq
  obtain ⟨b, hba, hpair⟩ := pair_eq_of_mem hc hap
  have hbS : b ∉ S := by
    intro hb
    have hbp : b ∈ p := by rw [hpair]; simp
    have hbi : b ∈ p ∩ S := mem_inter.mpr ⟨hbp, hb⟩
    rw [ha] at hbi
    exact hba (mem_singleton.mp hbi)
  exact ⟨a, b, haS, hbS, (mem_pair_clique_iff G a b).mp (hpair ▸ hpG), hpair⟩

lemma card_presentCross (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (presentCross G S).card = cutSize G S := by
  apply card_bij (fun e _ ↦ ({e.1.val, e.2.val} : Finset V))
  · intro e he
    have hadj := (mem_filter.mp he).2
    have hleft : e.1.val ∈ S := e.1.property
    have hright : e.2.val ∉ S := mem_compl.mp e.2.property
    apply mem_filter.mpr
    refine ⟨(mem_pair_clique_iff G _ _).mpr hadj, ?_⟩
    have hi : ({e.1.val, e.2.val} : Finset V) ∩ S = {e.1.val} := by
      ext v
      simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hv⟩
        · rfl
        · exact (hright hv).elim
      · rintro rfl
        exact ⟨Or.inl rfl, hleft⟩
    rw [hi, card_singleton]
  · intro e he f hf h
    change ({e.1.val, e.2.val} : Finset V) = {f.1.val, f.2.val} at h
    have hleft : e.1.val = f.1.val := by
      have hem : e.1.val ∈ ({f.1.val, f.2.val} : Finset V) := by rw [← h]; simp
      rcases mem_insert.mp hem with h1 | h2
      · exact h1
      · have heq := mem_singleton.mp h2
        exact ((mem_compl.mp f.2.property) (heq ▸ e.1.property)).elim
    have hright : e.2.val = f.2.val := by
      have hem : e.2.val ∈ ({f.1.val, f.2.val} : Finset V) := by rw [← h]; simp
      rcases mem_insert.mp hem with h1 | h2
      · exact ((mem_compl.mp e.2.property) (h1.symm ▸ f.1.property)).elim
      · exact mem_singleton.mp h2
    exact Prod.ext (Subtype.ext hleft) (Subtype.ext hright)
  · intro p hp
    obtain ⟨a, b, ha, hb, hab, hp⟩ := crossing_pair_representation G S hp
    exact ⟨(⟨a, ha⟩, ⟨b, mem_compl.mpr hb⟩), mem_filter.mpr ⟨mem_univ _, hab⟩, hp.symm⟩

lemma cutSize_add_missingCross (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    cutSize G S + (missingCross G S).card = S.card * Sᶜ.card := by
  have h := card_filter_add_card_filter_not
    (s := (univ : Finset (↥(S : Set V) × ↥((Sᶜ : Finset V) : Set V))))
    (fun e ↦ G.Adj e.1.val e.2.val)
  change (presentCross G S).card + (missingCross G S).card = _ at h
  rw [card_presentCross] at h
  simpa [Finset.card_compl] using h

lemma maximum_cut_left_cap (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hmax : IsMaximumCut G S) (a : (S : Set V)) :
    (G.induce (S : Set V)).degree a + leftDegree (missingCross G S) a ≤ Sᶜ.card := by
  rw [degree_induce_finset, leftDegree_missingCross]
  have hlocal := maximum_cut_external_ge_internal G Sᶜ ((isMaximumCut_compl G S).mpr hmax)
    a.val (by simp)
  rw [compl_compl] at hlocal
  have hcount := missingDegree_add_neighbors G Sᶜ a.val
  omega

lemma maximum_cut_right_cap (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hmax : IsMaximumCut G S) (b : ((Sᶜ : Finset V) : Set V)) :
    (G.induce ((Sᶜ : Finset V) : Set V)).degree b + rightDegree (missingCross G S) b ≤ S.card := by
  rw [degree_induce_finset, rightDegree_missingCross]
  have hlocal := maximum_cut_external_ge_internal G S hmax b.val (mem_compl.mp b.property)
  have hcount := missingDegree_add_neighbors G S b.val
  omega

lemma minimum_imbalance_right_cap (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hmax : IsMaximumCut G S) (hmin : ∀ T, IsMaximumCut G T → cutImbalance S ≤ cutImbalance T)
    (hgap : S.card + 2 ≤ Sᶜ.card) (b : ((Sᶜ : Finset V) : Set V)) :
    (G.induce ((Sᶜ : Finset V) : Set V)).degree b + rightDegree (missingCross G S) b < S.card := by
  rw [degree_induce_finset, rightDegree_missingCross]
  have hlocal :=
    minimum_imbalance_external_gt_internal G S hmax hmin hgap b.val (mem_compl.mp b.property)
  have hcount := missingDegree_add_neighbors G S b.val
  omega

lemma cut_induced_edge_partition (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (G.induce (S : Set V)).edgeFinset.card +
      (G.induce ((Sᶜ : Finset V) : Set V)).edgeFinset.card + cutSize G S = G.edgeFinset.card := by
  have h := cut_partition_edges G S
  rwa [card_internalPairs, card_internalPairs] at h

end

end

/-! ### Upstream module `ErdosProblems/Erdos1010/ChargeArithmetic.lean` -/

section
/-! # Integer comparisons used in the sparse-cut estimates

Each lemma takes the raw combinatorial charge estimate explicitly. The
graph-theoretic hypotheses producing that estimate are proved separately.
-/

namespace ChargeArithmetic

lemma balanced_large {r D k q C : ℤ} (hk : 1 ≤ k) (hD : 2 * k + 1 ≤ D)
    (hr : D + 2 ≤ r) (hq : q ≤ r + D - 1)
    (hC : k * C ≤ k ^ 2 * q + D * (D - 1)) : C ≤ r * D := by
  let b := D - 2 * k - 1
  have hb : 0 ≤ b := by dsimp [b]; omega
  have hk0 : 0 ≤ k - 1 := by omega
  have hk2 : 0 ≤ 2 * k ^ 2 - 1 := by nlinarith
  have hpoly : 0 ≤ b ^ 2 * (k - 1) + b * (2 * k ^ 2 - 1) + k ^ 2 + k := by
    positivity
  have hslack : 0 ≤ (r - D - 2) * k * (D - k) := by
    have : 0 ≤ r - D - 2 := by omega
    have : 0 ≤ D - k := by omega
    positivity
  have hid : r * k * (D - k) - (D - 1) * (k ^ 2 + D) =
      b ^ 2 * (k - 1) + b * (2 * k ^ 2 - 1) + k ^ 2 + k +
        (r - D - 2) * k * (D - k) := by dsimp [b]; ring
  have hq' := mul_le_mul_of_nonneg_left hq (sq_nonneg k)
  have hbound : k * C ≤ k * (r * D) := by nlinarith
  exact (mul_le_mul_iff_right₀ (show 0 < k by omega)).mp hbound

lemma balanced_equal {r k q C : ℤ} (hk : 0 ≤ k) (hr : 2 * k + 2 ≤ r)
    (hq : q ≤ r + 2 * k - 1) (hC : C ≤ k * q + 2 * k) : C ≤ r * (2 * k) := by
  have hq' := mul_le_mul_of_nonneg_left hq hk
  have hslack := mul_nonneg hk (show 0 ≤ r - 2 * k - 1 by omega)
  nlinarith

lemma balanced_gap_single {r k q p C : ℤ} (hk : 2 ≤ k) (hr : 2 * k + 1 ≤ r)
    (hq : q ≤ r + 2 * k - 2) (hp : p ≤ r - k)
    (hC : C ≤ (k - 1) * q + p + (k - 1) + (2 * k - 1)) :
    C ≤ r * (2 * k - 1) := by
  have hq' := mul_le_mul_of_nonneg_left hq (show 0 ≤ k - 1 by omega)
  have hslack := mul_nonneg (show 0 ≤ k - 1 by omega)
    (show 0 ≤ r - 2 * k by omega)
  nlinarith

lemma balanced_gap_double_two {r q pA pB C : ℤ} (hq : q ≤ r + 2)
    (hpA : pA ≤ r - 2) (hpB : pB ≤ r - 2)
    (hC : C ≤ q + pA + pB + 2) : C ≤ r * 3 := by omega

lemma balanced_gap_double {r k q p C : ℤ} (hk : 3 ≤ k) (hr : 2 * k + 1 ≤ r)
    (hq : q ≤ r + 2 * k - 2) (hp : p ≤ 2 * (r - k))
    (hC : C ≤ 2 * q + (k - 2) * p + 2 * k - 2) :
    C ≤ r * (2 * k - 1) := by
  have hp' := mul_le_mul_of_nonneg_left hp (show 0 ≤ k - 2 by omega)
  have hpoly : 0 ≤ 2 * (k - 3) ^ 2 + 4 * (k - 3) + 1 := by positivity
  nlinarith

lemma balanced_dominant {r k h q C : ℤ} (hk : 1 ≤ k) (hh : 1 ≤ h)
    (hhk : h ≤ k - 2) (hr : k + h + 2 ≤ r) (hq : q ≤ r + k + h - 1)
    (hC : C ≤ (h + 1) * q + (k - h - 1) * (r - k) + h + k - 1) :
    C ≤ r * (k + h) := by
  have hq' := mul_le_mul_of_nonneg_left hq (show 0 ≤ h + 1 by omega)
  have hslack := mul_nonneg (show 0 ≤ h by omega)
    (show 0 ≤ r - k - h - 2 by omega)
  have hpoly := mul_nonneg (show 0 ≤ k - 1 by omega)
    (show 0 ≤ k - h - 2 by omega)
  nlinarith

lemma balanced_star_large {r D q p C : ℤ} (hD : 4 ≤ D)
    (hq : q ≤ r + D - 1) (hp : p ≤ r - D)
    (hC : C ≤ (D - 2) * p + 2 * q) : C ≤ r * D := by
  have hp' := mul_le_mul_of_nonneg_left hp (show 0 ≤ D - 2 by omega)
  have hpoly := mul_nonneg (show 0 ≤ D by omega) (show 0 ≤ D - 4 by omega)
  nlinarith

end ChargeArithmetic

end

/-! ### Upstream module `ErdosProblems/Erdos1010/SparseCharge.lean` -/

section
/-! # Charges from missing cross edges

`HA` and `HB` are the two internal graphs. `M` is the set of missing
cross edges. This module keeps the two vertex classes as separate types.
-/

open _root_.Finset

section

open Bipartite

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def cutCharge (HA : SimpleGraph A) (HB : SimpleGraph B)
    [DecidableRel HA.Adj] [DecidableRel HB.Adj] (M : Finset (A × B)) : ℤ :=
  (∑ a, (HA.degree a : ℤ) * leftDegree M a) +
    ∑ b, (HB.degree b : ℤ) * rightDegree M b

lemma cutCharge_transpose (HA : SimpleGraph A) (HB : SimpleGraph B)
    [DecidableRel HA.Adj] [DecidableRel HB.Adj] (M : Finset (A × B)) :
    cutCharge HB HA (transpose M) = cutCharge HA HB M := by
  simp only [cutCharge, leftDegree_transpose, rightDegree_transpose, add_comm]

lemma cutCharge_empty (HA : SimpleGraph A) (HB : SimpleGraph B)
    [DecidableRel HA.Adj] [DecidableRel HB.Adj] : cutCharge HA HB ∅ = 0 := by
  simp [cutCharge, leftDegree, rightDegree]

omit [DecidableEq B] [Fintype B] in
lemma missing_left_sum (M : Finset (A × B)) :
    (∑ a, (leftDegree M a : ℤ)) = M.card := by
  exact_mod_cast sum_leftDegree_univ M

omit [DecidableEq A] [Fintype A] in
lemma missing_right_sum (M : Finset (A × B)) :
    (∑ b, (rightDegree M b : ℤ)) = M.card := by
  exact_mod_cast sum_rightDegree_univ M

lemma cutCharge_le_pairExcess (HA : SimpleGraph A) (HB : SimpleGraph B)
    [DecidableRel HA.Adj] [DecidableRel HB.Adj] (M : Finset (A × B)) (k : ℤ) :
    cutCharge HA HB M ≤ k * (HA.edgeFinset.card + (HB.edgeFinset.card : ℤ)) +
      pairExcess univ (fun a ↦ (leftDegree M a : ℤ)) k +
      pairExcess univ (fun b ↦ (rightDegree M b : ℤ)) k := by
  have hA := graph_weighted_degree_le HA (fun a ↦ (leftDegree M a : ℤ)) k
  have hB := graph_weighted_degree_le HB (fun b ↦ (rightDegree M b : ℤ)) k
  unfold cutCharge
  linarith

lemma missing_pairExcess_quadratic (M : Finset (A × B)) (k : ℤ)
    (hA : ∀ a, (leftDegree M a : ℤ) ≤ k) (hB : ∀ b, (rightDegree M b : ℤ) ≤ k) :
    k * (pairExcess univ (fun a ↦ (leftDegree M a : ℤ)) k +
      pairExcess univ (fun b ↦ (rightDegree M b : ℤ)) k) ≤
      (M.card : ℤ) * (M.card - 1) := by
  have hqa := pairExcess_quadratic_bound univ (fun a ↦ (leftDegree M a : ℤ)) k
    (fun a _ ↦ ⟨Nat.cast_nonneg _, hA a⟩)
  have hqb := pairExcess_quadratic_bound univ (fun b ↦ (rightDegree M b : ℤ)) k
    (fun b _ ↦ ⟨Nat.cast_nonneg _, hB b⟩)
  have hsqa : (M.card : ℤ) ≤ ∑ a, (leftDegree M a : ℤ) ^ 2 := by
    rw [← missing_left_sum M]
    exact sum_le_sum fun a _ ↦ Int.le_self_sq _
  have hsqb : (M.card : ℤ) ≤ ∑ b, (rightDegree M b : ℤ) ^ 2 := by
    rw [← missing_right_sum M]
    exact sum_le_sum fun b _ ↦ Int.le_self_sq _
  rw [missing_left_sum] at hqa
  rw [missing_right_sum] at hqb
  nlinarith

lemma cutCharge_quadratic (HA : SimpleGraph A) (HB : SimpleGraph B)
    [DecidableRel HA.Adj] [DecidableRel HB.Adj] (M : Finset (A × B)) (k : ℤ)
    (hk : 0 ≤ k) (hA : ∀ a, (leftDegree M a : ℤ) ≤ k)
    (hB : ∀ b, (rightDegree M b : ℤ) ≤ k) :
    k * cutCharge HA HB M ≤ k ^ 2 * (HA.edgeFinset.card + (HB.edgeFinset.card : ℤ)) +
      (M.card : ℤ) * (M.card - 1) := by
  have hp := missing_pairExcess_quadratic M k hA hB
  have hc := mul_le_mul_of_nonneg_left (cutCharge_le_pairExcess HA HB M k) hk
  nlinarith

lemma cutCharge_pair_bound (HA : SimpleGraph A) (HB : SimpleGraph B)
    [DecidableRel HA.Adj] [DecidableRel HB.Adj] (M : Finset (A × B)) (k e : ℤ)
    (hk : 0 ≤ k) (he : 0 ≤ e) (he1 : e ≤ 1)
    (hA : ∀ a, (leftDegree M a : ℤ) ≤ k) (hB : ∀ b, (rightDegree M b : ℤ) ≤ k)
    (hD : (M.card : ℤ) ≤ 2 * k + e) :
    cutCharge HA HB M ≤ k * (HA.edgeFinset.card + (HB.edgeFinset.card : ℤ)) +
      2 * k + 4 * e := by
  have hpa := pairExcess_bound univ (fun a ↦ (leftDegree M a : ℤ)) k e hk he he1
    (fun a _ ↦ ⟨Nat.cast_nonneg _, hA a⟩) (by rwa [missing_left_sum])
  have hpb := pairExcess_bound univ (fun b ↦ (rightDegree M b : ℤ)) k e hk he he1
    (fun b _ ↦ ⟨Nat.cast_nonneg _, hB b⟩) (by rwa [missing_right_sum])
  have hc := cutCharge_le_pairExcess HA HB M k
  linarith

/-- The large-defect case of the balanced sparse-cut lemma. -/
lemma balanced_charge_large (HA : SimpleGraph A) (HB : SimpleGraph B)
    [DecidableRel HA.Adj] [DecidableRel HB.Adj] (M : Finset (A × B)) (r k : ℤ)
    (hk : 1 ≤ k) (hD : 2 * k + 1 ≤ M.card) (hr : (M.card : ℤ) + 2 ≤ r)
    (hq : HA.edgeFinset.card + (HB.edgeFinset.card : ℤ) ≤ r + M.card - 1)
    (hA : ∀ a, (leftDegree M a : ℤ) ≤ k) (hB : ∀ b, (rightDegree M b : ℤ) ≤ k) :
    cutCharge HA HB M ≤ r * M.card := by
  exact ChargeArithmetic.balanced_large hk hD hr hq
    (cutCharge_quadratic HA HB M k (by omega) hA hB)

/-- The twice-maximum-degree case of the balanced sparse-cut lemma. -/
lemma balanced_charge_equal (HA : SimpleGraph A) (HB : SimpleGraph B)
    [DecidableRel HA.Adj] [DecidableRel HB.Adj] (M : Finset (A × B)) (r k : ℤ)
    (hk : 0 ≤ k) (hD : (M.card : ℤ) = 2 * k) (hr : (M.card : ℤ) + 2 ≤ r)
    (hq : HA.edgeFinset.card + (HB.edgeFinset.card : ℤ) ≤ r + M.card - 1)
    (hA : ∀ a, (leftDegree M a : ℤ) ≤ k) (hB : ∀ b, (rightDegree M b : ℤ) ≤ k) :
    cutCharge HA HB M ≤ r * M.card := by
  have hc := cutCharge_pair_bound HA HB M k 0 hk le_rfl (by omega) hA hB (by omega)
  rw [hD] at hr hq ⊢
  apply ChargeArithmetic.balanced_equal hk hr hq
  simpa using hc

lemma cutCharge_star_eq (HA : SimpleGraph A) (HB : SimpleGraph B)
    [DecidableRel HA.Adj] [DecidableRel HB.Adj] (M : Finset (A × B)) (u : A)
    (hu : leftDegree M u = M.card) :
    cutCharge HA HB M = (M.card : ℤ) * HA.degree u +
      ∑ b ∈ univ.filter (fun b ↦ (u, b) ∈ M), (HB.degree b : ℤ) := by
  unfold cutCharge
  simp_rw [leftDegree_of_star M u _ hu, rightDegree_of_star M u _ hu]
  simp [Nat.cast_ite, sum_filter, mul_comm]

lemma cutCharge_star_le_edges_pairs (HA : SimpleGraph A) (HB : SimpleGraph B)
    [DecidableRel HA.Adj] [DecidableRel HB.Adj] (M : Finset (A × B)) (u : A)
    (hu : leftDegree M u = M.card) :
    cutCharge HA HB M ≤ (M.card : ℤ) * HA.degree u + HB.edgeFinset.card +
      (M.card.choose 2 : ℤ) := by
  rw [cutCharge_star_eq HA HB M u hu]
  have hb := degree_sum_subset_le_edges_add_pairs HB (univ.filter fun b ↦ (u, b) ∈ M)
  rw [card_right_neighbors, hu] at hb
  linarith

lemma cutCharge_star_le_twice_edges (HA : SimpleGraph A) (HB : SimpleGraph B)
    [DecidableRel HA.Adj] [DecidableRel HB.Adj] (M : Finset (A × B)) (u : A)
    (hu : leftDegree M u = M.card) :
    cutCharge HA HB M ≤ (M.card : ℤ) * HA.degree u + 2 * HB.edgeFinset.card := by
  rw [cutCharge_star_eq HA HB M u hu]
  have hb := degree_sum_subset_le_twice_edges HB (univ.filter fun b ↦ (u, b) ∈ M)
  linarith

/-- Every star missing-edge graph satisfies the balanced charge estimate. -/
lemma balanced_charge_star (HA : SimpleGraph A) (HB : SimpleGraph B)
    [DecidableRel HA.Adj] [DecidableRel HB.Adj] (M : Finset (A × B)) (u : A) (r : ℤ)
    (hu : leftDegree M u = M.card)
    (hcap : (HA.degree u : ℤ) + M.card ≤ r)
    (hq : HA.edgeFinset.card + (HB.edgeFinset.card : ℤ) ≤ r + M.card - 1) :
    cutCharge HA HB M ≤ r * M.card := by
  by_cases hzero : M.card = 0
  · have hM := card_eq_zero.mp hzero
    subst M
    simp [cutCharge_empty]
  have hp : (HA.degree u : ℤ) ≤ HA.edgeFinset.card := by
    exact_mod_cast HA.degree_le_card_edgeFinset u
  have hleaf := cutCharge_star_le_edges_pairs HA HB M u hu
  have hdouble := cutCharge_star_le_twice_edges HA HB M u hu
  by_cases hD : M.card < 4
  · interval_cases hdc : M.card <;> norm_num [hdc] at hleaf hdouble hcap hq ⊢ <;> omega
  · have hD' : (4 : ℤ) ≤ M.card := by exact_mod_cast (show 4 ≤ M.card by omega)
    apply ChargeArithmetic.balanced_star_large hD' hq (show (HA.degree u : ℤ) ≤ r - M.card by omega)
    nlinarith

lemma cutCharge_gap_single_bound (HA : SimpleGraph A) (HB : SimpleGraph B)
    [DecidableRel HA.Adj] [DecidableRel HB.Adj] (M : Finset (A × B)) (u : A) (k : ℤ)
    (hk : 2 ≤ k) (hu : (leftDegree M u : ℤ) = k) (hD : (M.card : ℤ) = 2 * k - 1)
    (hB : ∀ b, (rightDegree M b : ℤ) ≤ k - 1) :
    cutCharge HA HB M ≤ (k - 1) * (HA.edgeFinset.card + (HB.edgeFinset.card : ℤ)) +
      HA.degree u + 2 * k := by
  have hs : (∑ a ∈ univ.erase u, (leftDegree M a : ℤ)) = k - 1 := by
    have hsum := sum_erase_add (univ : Finset A) (fun a ↦ (leftDegree M a : ℤ)) (mem_univ u)
    rw [missing_left_sum, hu, hD] at hsum
    omega
  have hca := graph_weighted_degree_hub_sum_le HA (fun a ↦ (leftDegree M a : ℤ))
    k (k - 1) (k - 1) u hu (fun _ _ ↦ Nat.cast_nonneg _) hs le_rfl
  have hpb := pairExcess_le_add_two univ (fun b ↦ (rightDegree M b : ℤ)) (k - 1)
    (by omega) (fun b _ ↦ ⟨Nat.cast_nonneg _, hB b⟩) (by rw [missing_right_sum, hD]; omega)
  have hcb := graph_weighted_degree_le HB (fun b ↦ (rightDegree M b : ℤ)) (k - 1)
  unfold cutCharge
  nlinarith

/-- The one-sided maximum-degree case with `D = 2*k-1`. -/
lemma balanced_charge_gap_single (HA : SimpleGraph A) (HB : SimpleGraph B)
    [DecidableRel HA.Adj] [DecidableRel HB.Adj] (M : Finset (A × B)) (u : A) (r k : ℤ)
    (hk : 2 ≤ k) (hu : (leftDegree M u : ℤ) = k) (hD : (M.card : ℤ) = 2 * k - 1)
    (hr : (M.card : ℤ) + 2 ≤ r)
    (hq : HA.edgeFinset.card + (HB.edgeFinset.card : ℤ) ≤ r + M.card - 1)
    (hcap : (HA.degree u : ℤ) + k ≤ r) (hB : ∀ b, (rightDegree M b : ℤ) ≤ k - 1) :
    cutCharge HA HB M ≤ r * M.card := by
  have hc := cutCharge_gap_single_bound HA HB M u k hk hu hD hB
  rw [hD] at hr hq ⊢
  apply ChargeArithmetic.balanced_gap_single
    (q := HA.edgeFinset.card + (HB.edgeFinset.card : ℤ)) hk (by omega) (by linarith)
    (show (HA.degree u : ℤ) ≤ r - k by omega)
  linarith

omit [Fintype A] in
lemma missing_right_pairExcess_residual (M : Finset (A × B)) (u : A) (k h : ℤ)
    (hk : 1 ≤ k) (hh : 1 ≤ h) (hu : (leftDegree M u : ℤ) = k)
    (hD : (M.card : ℤ) = k + h) :
    pairExcess univ (fun b ↦ (rightDegree M b : ℤ)) (h + 1) ≤ k - 1 := by
  let e : B → ℤ := fun b ↦ if (u, b) ∈ M then 1 else 0
  let g : B → ℤ := fun b ↦ rightDegree (eraseLeft M u) b
  have he : ∀ b ∈ (univ : Finset B), 0 ≤ e b ∧ e b ≤ 1 := by
    intro b hb
    dsimp [e]
    split_ifs <;> omega
  have hes : (∑ b, e b) = k := by
    calc
      _ = ∑ _b ∈ univ.filter (fun b ↦ (u, b) ∈ M), (1 : ℤ) := by rw [sum_filter]
      _ = ((univ.filter fun b ↦ (u, b) ∈ M).card : ℤ) := by simp
      _ = k := by rw [card_right_neighbors, hu]
  have hgs : (∑ b, g b) = h := by
    dsimp [g]
    rw [missing_right_sum]
    have hd : (leftDegree M u : ℤ) + (eraseLeft M u).card = M.card := by
      exact_mod_cast leftDegree_add_card_eraseLeft M u
    omega
  have hz : (fun b ↦ e b + g b) = (fun b ↦ (rightDegree M b : ℤ)) := by
    funext b
    dsimp [e, g]
    have hd := rightDegree_eraseLeft M u b
    exact_mod_cast hd.symm
  have hp := pairExcess_unit_residual univ e g k h he (fun _ _ ↦ Nat.cast_nonneg _) hes hgs hk hh
  rwa [hz] at hp

lemma cutCharge_dominant_bound (HA : SimpleGraph A) (HB : SimpleGraph B)
    [DecidableRel HA.Adj] [DecidableRel HB.Adj] (M : Finset (A × B)) (u : A) (k h : ℤ)
    (hk : 1 ≤ k) (hh : 1 ≤ h) (hu : (leftDegree M u : ℤ) = k)
    (hD : (M.card : ℤ) = k + h) :
    cutCharge HA HB M ≤ (h + 1) * (HA.edgeFinset.card + (HB.edgeFinset.card : ℤ)) +
      (k - h - 1) * HA.degree u + h + k - 1 := by
  have hs : (∑ a ∈ univ.erase u, (leftDegree M a : ℤ)) = h := by
    have hsum := sum_erase_add (univ : Finset A) (fun a ↦ (leftDegree M a : ℤ)) (mem_univ u)
    rw [missing_left_sum, hu, hD] at hsum
    omega
  have hca := graph_weighted_degree_hub_sum_le HA (fun a ↦ (leftDegree M a : ℤ))
    k (h + 1) h u hu (fun _ _ ↦ Nat.cast_nonneg _) hs (by omega)
  have hpb := missing_right_pairExcess_residual M u k h hk hh hu hD
  have hcb := graph_weighted_degree_le HB (fun b ↦ (rightDegree M b : ℤ)) (h + 1)
  unfold cutCharge
  nlinarith

lemma balanced_charge_dominant (HA : SimpleGraph A) (HB : SimpleGraph B)
    [DecidableRel HA.Adj] [DecidableRel HB.Adj] (M : Finset (A × B)) (u : A) (r k h : ℤ)
    (hk : 1 ≤ k) (hh : 1 ≤ h) (hhk : h ≤ k - 2) (hu : (leftDegree M u : ℤ) = k)
    (hD : (M.card : ℤ) = k + h) (hr : (M.card : ℤ) + 2 ≤ r)
    (hq : HA.edgeFinset.card + (HB.edgeFinset.card : ℤ) ≤ r + M.card - 1)
    (hcap : (HA.degree u : ℤ) + k ≤ r) : cutCharge HA HB M ≤ r * M.card := by
  have hc := cutCharge_dominant_bound HA HB M u k h hk hh hu hD
  have hmul := mul_le_mul_of_nonneg_left (show (HA.degree u : ℤ) ≤ r - k by omega)
    (show 0 ≤ k - h - 1 by omega)
  rw [hD] at hr hq ⊢
  apply ChargeArithmetic.balanced_dominant
    (q := HA.edgeFinset.card + (HB.edgeFinset.card : ℤ)) hk hh hhk hr (by linarith)
  linarith

omit [DecidableEq B] [Fintype B] in
lemma missing_left_sum_erase (M : Finset (A × B)) (u : A) (k h : ℤ)
    (hu : (leftDegree M u : ℤ) = k) (hD : (M.card : ℤ) = k + h) :
    (∑ a ∈ univ.erase u, (leftDegree M a : ℤ)) = h := by
  have hs := sum_erase_add (univ : Finset A) (fun a ↦ (leftDegree M a : ℤ)) (mem_univ u)
  rw [missing_left_sum, hu, hD] at hs
  omega

omit [DecidableEq A] [Fintype A] in
lemma missing_right_sum_erase (M : Finset (A × B)) (v : B) (k h : ℤ)
    (hv : (rightDegree M v : ℤ) = k) (hD : (M.card : ℤ) = k + h) :
    (∑ b ∈ univ.erase v, (rightDegree M b : ℤ)) = h := by
  have hs := sum_erase_add (univ : Finset B) (fun b ↦ (rightDegree M b : ℤ)) (mem_univ v)
  rw [missing_right_sum, hv, hD] at hs
  omega

lemma cutCharge_double_bound (HA : SimpleGraph A) (HB : SimpleGraph B)
    [DecidableRel HA.Adj] [DecidableRel HB.Adj] (M : Finset (A × B)) (u : A) (v : B) (k : ℤ)
    (hu : (leftDegree M u : ℤ) = k) (hv : (rightDegree M v : ℤ) = k)
    (hD : (M.card : ℤ) = 2 * k - 1) :
    cutCharge HA HB M ≤ 2 * (HA.edgeFinset.card + (HB.edgeFinset.card : ℤ)) +
      (k - 2) * (HA.degree u + (HB.degree v : ℤ)) + 2 * k - 2 := by
  have hadd : leftDegree M u + rightDegree M v = M.card + 1 := by omega
  have hA : ∀ a, a ≠ u → 0 ≤ (leftDegree M a : ℤ) ∧ (leftDegree M a : ℤ) ≤ 1 := by
    intro a ha
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast double_hubs_left_le_one M u v hadd a ha⟩
  have hB : ∀ b, b ≠ v → 0 ≤ (rightDegree M b : ℤ) ∧ (rightDegree M b : ℤ) ≤ 1 := by
    intro b hb
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast double_hubs_right_le_one M u v hadd b hb⟩
  have hsa := missing_left_sum_erase M u k (k - 1) hu (by omega)
  have hsb := missing_right_sum_erase M v k (k - 1) hv (by omega)
  have hca := graph_weighted_degree_hub_unit_le HA (fun a ↦ (leftDegree M a : ℤ))
    k 2 (k - 1) u hu le_rfl hA hsa
  have hcb := graph_weighted_degree_hub_unit_le HB (fun b ↦ (rightDegree M b : ℤ))
    k 2 (k - 1) v hv le_rfl hB hsb
  unfold cutCharge
  nlinarith

lemma cutCharge_double_two_bound (HA : SimpleGraph A) (HB : SimpleGraph B)
    [DecidableRel HA.Adj] [DecidableRel HB.Adj] (M : Finset (A × B)) (u : A) (v : B)
    (hu : (leftDegree M u : ℤ) = 2) (hv : (rightDegree M v : ℤ) = 2)
    (hD : (M.card : ℤ) = 3) :
    cutCharge HA HB M ≤ HA.edgeFinset.card + (HB.edgeFinset.card : ℤ) +
      HA.degree u + HB.degree v + 2 := by
  have hsa := missing_left_sum_erase M u 2 1 hu (by omega)
  have hsb := missing_right_sum_erase M v 2 1 hv (by omega)
  have hca := graph_weighted_degree_hub_sum_le HA (fun a ↦ (leftDegree M a : ℤ))
    2 1 1 u hu (fun _ _ ↦ Nat.cast_nonneg _) hsa le_rfl
  have hcb := graph_weighted_degree_hub_sum_le HB (fun b ↦ (rightDegree M b : ℤ))
    2 1 1 v hv (fun _ _ ↦ Nat.cast_nonneg _) hsb le_rfl
  unfold cutCharge
  linarith

lemma balanced_charge_double (HA : SimpleGraph A) (HB : SimpleGraph B)
    [DecidableRel HA.Adj] [DecidableRel HB.Adj] (M : Finset (A × B)) (u : A) (v : B) (r k : ℤ)
    (hk : 2 ≤ k) (hu : (leftDegree M u : ℤ) = k) (hv : (rightDegree M v : ℤ) = k)
    (hD : (M.card : ℤ) = 2 * k - 1) (hr : (M.card : ℤ) + 2 ≤ r)
    (hq : HA.edgeFinset.card + (HB.edgeFinset.card : ℤ) ≤ r + M.card - 1)
    (hcapA : (HA.degree u : ℤ) + k ≤ r) (hcapB : (HB.degree v : ℤ) + k ≤ r) :
    cutCharge HA HB M ≤ r * M.card := by
  by_cases hk2 : k = 2
  · have hD3 : (M.card : ℤ) = 3 := by omega
    have hc := cutCharge_double_two_bound HA HB M u v (hu.trans hk2) (hv.trans hk2) hD3
    rw [hD3]
    exact ChargeArithmetic.balanced_gap_double_two (by linarith :
      HA.edgeFinset.card + (HB.edgeFinset.card : ℤ) ≤ r + 2)
      (by omega : (HA.degree u : ℤ) ≤ r - 2) (by omega : (HB.degree v : ℤ) ≤ r - 2) hc
  · have hc := cutCharge_double_bound HA HB M u v k hu hv hD
    rw [hD]
    exact ChargeArithmetic.balanced_gap_double (by omega) (by omega)
      (by linarith : HA.edgeFinset.card + (HB.edgeFinset.card : ℤ) ≤ r + 2 * k - 2)
      (by omega : (HA.degree u : ℤ) + HB.degree v ≤ 2 * (r - k)) hc

/-- Exhaustion of the balanced charge cases when a maximum hub lies on the left. -/
lemma balanced_charge_of_left_max (HA : SimpleGraph A) (HB : SimpleGraph B)
    [DecidableRel HA.Adj] [DecidableRel HB.Adj] (M : Finset (A × B)) (u : A) (r k : ℤ)
    (hk : 1 ≤ k) (hu : (leftDegree M u : ℤ) = k)
    (hA : ∀ a, (leftDegree M a : ℤ) ≤ k) (hB : ∀ b, (rightDegree M b : ℤ) ≤ k)
    (hr : (M.card : ℤ) + 2 ≤ r)
    (hq : HA.edgeFinset.card + (HB.edgeFinset.card : ℤ) ≤ r + M.card - 1)
    (hcapA : ∀ a, (HA.degree a : ℤ) + leftDegree M a ≤ r)
    (hcapB : ∀ b, (HB.degree b : ℤ) + rightDegree M b ≤ r) :
    cutCharge HA HB M ≤ r * M.card := by
  have hkD : k ≤ (M.card : ℤ) := by
    rw [← hu]
    exact_mod_cast leftDegree_le_card M u
  by_cases hstar : (M.card : ℤ) = k
  · have hus : leftDegree M u = M.card := by omega
    exact balanced_charge_star HA HB M u r hus (by simpa [← hus] using hcapA u) hq
  by_cases hlarge : 2 * k + 1 ≤ M.card
  · exact balanced_charge_large HA HB M r k hk hlarge hr hq hA hB
  by_cases hequal : (M.card : ℤ) = 2 * k
  · exact balanced_charge_equal HA HB M r k (by omega) hequal hr hq hA hB
  by_cases hgap : (M.card : ℤ) = 2 * k - 1
  · have hk2 : 2 ≤ k := by omega
    by_cases hv : ∃ v, (rightDegree M v : ℤ) = k
    · obtain ⟨v, hv⟩ := hv
      exact balanced_charge_double HA HB M u v r k hk2 hu hv hgap hr hq
        (by simpa [hu] using hcapA u) (by simpa [hv] using hcapB v)
    · have hB' : ∀ b, (rightDegree M b : ℤ) ≤ k - 1 := by
        intro b
        have hb := hB b
        have hn : (rightDegree M b : ℤ) ≠ k := fun h ↦ hv ⟨b, h⟩
        omega
      exact balanced_charge_gap_single HA HB M u r k hk2 hu hgap hr hq
        (by simpa [hu] using hcapA u) hB'
  · exact balanced_charge_dominant HA HB M u r k (M.card - k) hk (by omega) (by omega)
      hu (by omega) hr hq (by simpa [hu] using hcapA u)

/-- The full balanced sparse-cut charge lemma, without assumptions on class sizes. -/
theorem balanced_sparse_charge (HA : SimpleGraph A) (HB : SimpleGraph B)
    [DecidableRel HA.Adj] [DecidableRel HB.Adj] (M : Finset (A × B)) (r : ℤ)
    (hr : (M.card : ℤ) + 2 ≤ r)
    (hq : HA.edgeFinset.card + (HB.edgeFinset.card : ℤ) ≤ r + M.card - 1)
    (hcapA : ∀ a, (HA.degree a : ℤ) + leftDegree M a ≤ r)
    (hcapB : ∀ b, (HB.degree b : ℤ) + rightDegree M b ≤ r) :
    cutCharge HA HB M ≤ r * M.card := by
  by_cases hM : M.Nonempty
  · obtain ⟨k, hk, hA, hB, hmax⟩ := exists_max_degree M hM
    have hk' : (1 : ℤ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hA' : ∀ a, (leftDegree M a : ℤ) ≤ k := fun a ↦ by exact_mod_cast hA a
    have hB' : ∀ b, (rightDegree M b : ℤ) ≤ k := fun b ↦ by exact_mod_cast hB b
    rcases hmax with ⟨u, hu⟩ | ⟨v, hv⟩
    · exact balanced_charge_of_left_max HA HB M u r k hk' (by exact_mod_cast hu)
        hA' hB' hr hq hcapA hcapB
    · have h := balanced_charge_of_left_max HB HA (transpose M) v r k hk'
        (by simpa [leftDegree_transpose] using
          (show (rightDegree M v : ℤ) = k by exact_mod_cast hv))
        (fun b ↦ by simpa [leftDegree_transpose] using hB' b)
        (fun a ↦ by simpa [rightDegree_transpose] using hA' a)
        (by simpa [card_transpose] using hr)
        (by simpa [card_transpose, add_comm] using hq)
        (fun b ↦ by simpa [leftDegree_transpose] using hcapB b)
        (fun a ↦ by simpa [rightDegree_transpose] using hcapA a)
      simpa [cutCharge_transpose, card_transpose] using h
  · have hzero : M = ∅ := not_nonempty_iff_eq_empty.mp hM
    subst M
    simp [cutCharge_empty]

end

end

/-! ### Upstream module `ErdosProblems/Erdos1010/CrossTriangles.lean` -/

section
/-! # Counting triangles across a cut -/

open _root_.Finset

section

variable {V : Type*} [Fintype V] [DecidableEq V]

def crossTriangleIncidences (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Finset (Σ _p : Finset V, V) :=
  (internalPairs G S).sigma fun p ↦ Sᶜ.filter (fun v ↦ ∀ w ∈ p, G.Adj w v)

def twoSideTriangles (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (Finset V) :=
  (G.cliqueFinset 3).filter fun p ↦ (p ∩ S).card = 2

lemma cross_incidence_properties (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {i : Σ _p : Finset V, V} (hi : i ∈ crossTriangleIncidences G S) :
    G.IsNClique 3 (insert i.2 i.1) ∧ (insert i.2 i.1) ∩ S = i.1 ∧ i.2 ∉ S := by
  obtain ⟨hp, hv⟩ := mem_sigma.mp hi
  obtain ⟨hpG, hpS⟩ := mem_filter.mp hp
  obtain ⟨hvS, hvadj⟩ := mem_filter.mp hv
  have hvnot : i.2 ∉ S := mem_compl.mp hvS
  refine ⟨(G.mem_cliqueFinset_iff.mp hpG).insert (fun w hw ↦ (hvadj w hw).symm), ?_, hvnot⟩
  ext v
  simp only [mem_inter, mem_insert]
  constructor
  · rintro ⟨h | h, hv⟩
    · exact (hvnot (h ▸ hv)).elim
    · exact h
  · intro hv
    exact ⟨Or.inr hv, hpS hv⟩

lemma cross_incidence_support_injective (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Set.InjOn (fun i : Σ _p : Finset V, V ↦ insert i.2 i.1) (crossTriangleIncidences G S) := by
  intro i hi j hj heq
  change insert i.2 i.1 = insert j.2 j.1 at heq
  have hpi := cross_incidence_properties G S hi
  have hpj := cross_incidence_properties G S hj
  have hp : i.1 = j.1 := by rw [← hpi.2.1, ← hpj.2.1, heq]
  have hv : i.2 = j.2 := by
    have hmem : i.2 ∈ insert j.2 j.1 := by rw [← heq]; simp
    rcases mem_insert.mp hmem with hv | hv
    · exact hv
    · have hjS : j.1 ⊆ S := (mem_filter.mp (mem_sigma.mp hj).1).2
      exact (hpi.2.2 (hjS hv)).elim
  cases i
  cases j
  dsimp at hp hv
  subst_vars
  rfl

lemma card_cross_incidence_le (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (crossTriangleIncidences G S).card ≤ (twoSideTriangles G S).card := by
  calc
    _ = ((crossTriangleIncidences G S).image (fun i ↦ insert i.2 i.1)).card :=
      (card_image_of_injOn (cross_incidence_support_injective G S)).symm
    _ ≤ _ := by
      apply card_le_card
      intro p hp
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
      have h := cross_incidence_properties G S hi
      apply mem_filter.mpr
      refine ⟨G.mem_cliqueFinset_iff.mpr h.1, ?_⟩
      rw [h.2.1]
      exact (G.mem_cliqueFinset_iff.mp (mem_filter.mp (mem_sigma.mp hi).1).1).card_eq

lemma card_cross_incidences_add_le_triangles (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    (crossTriangleIncidences G S).card + (crossTriangleIncidences G Sᶜ).card ≤
      (G.cliqueFinset 3).card := by
  have hdis : Disjoint (twoSideTriangles G S) (twoSideTriangles G Sᶜ) := by
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨hpG, hpS⟩ := mem_filter.mp hp
    have hpSc := (mem_filter.mp hq).2
    have hc := (G.mem_cliqueFinset_iff.mp hpG).card_eq
    have hsum := pair_inter_compl_card p S
    omega
  have hsub : twoSideTriangles G S ∪ twoSideTriangles G Sᶜ ⊆ G.cliqueFinset 3 :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hdis] at hcard
  have hS := card_cross_incidence_le G S
  have hSc := card_cross_incidence_le G Sᶜ
  omega

lemma pair_common_neighbor_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (T p : Finset V) (hp : p.card = 2) :
    T.card ≤ (T.filter fun v ↦ ∀ w ∈ p, G.Adj w v).card + ∑ w ∈ p, missingDegree G T w := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hp
  let C := T.filter fun v ↦ G.Adj a v ∧ G.Adj b v
  let X := T.filter fun v ↦ ¬G.Adj a v
  let Y := T.filter fun v ↦ ¬G.Adj b v
  have hsub : T ⊆ C ∪ X ∪ Y := by
    intro v hv
    by_cases ha : G.Adj a v
    · by_cases hb : G.Adj b v
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hv, ha, hb⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hv, hb⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hv, ha⟩))
  have hc := card_le_card hsub
  have hu := card_union_le (C ∪ X) Y
  have hu' := card_union_le C X
  have hbound : T.card ≤ C.card + X.card + Y.card := by omega
  simpa [C, X, Y, missingDegree, sum_pair hab, add_assoc] using hbound

lemma cross_incidence_lower_bound (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (Sᶜ.card : ℤ) * (internalPairs G S).card ≤ (crossTriangleIncidences G S).card +
      pairCharge (internalPairs G S) (fun v ↦ (missingDegree G Sᶜ v : ℤ)) := by
  have hpoint : ∀ p ∈ internalPairs G S, (Sᶜ.card : ℤ) ≤
      ((Sᶜ.filter fun v ↦ ∀ w ∈ p, G.Adj w v).card : ℤ) + ∑ w ∈ p, (missingDegree G Sᶜ w : ℤ) := by
    intro p hp
    exact_mod_cast
      pair_common_neighbor_bound G Sᶜ p (G.mem_cliqueFinset_iff.mp (mem_filter.mp hp).1).card_eq
  have hsum := sum_le_sum hpoint
  have hi : ((crossTriangleIncidences G S).card : ℤ) =
      ∑ p ∈ internalPairs G S, ((Sᶜ.filter fun v ↦ ∀ w ∈ p, G.Adj w v).card : ℤ) := by
    unfold crossTriangleIncidences
    rw [card_sigma, Nat.cast_sum]
  rw [sum_add_distrib, ← hi] at hsum
  simpa [sum_const, pairCharge, mul_comm] using hsum

lemma cross_triangle_lower_bound (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (Sᶜ.card : ℤ) * (internalPairs G S).card + (S.card : ℤ) * (internalPairs G Sᶜ).card ≤
      (G.cliqueFinset 3).card +
        pairCharge (internalPairs G S) (fun v ↦ (missingDegree G Sᶜ v : ℤ)) +
      pairCharge (internalPairs G Sᶜ) (fun v ↦ (missingDegree G S v : ℤ)) := by
  have hS := cross_incidence_lower_bound G S
  have hSc := cross_incidence_lower_bound G Sᶜ
  rw [compl_compl] at hSc
  have hi : ((crossTriangleIncidences G S).card : ℤ) + (crossTriangleIncidences G Sᶜ).card ≤
      (G.cliqueFinset 3).card := by exact_mod_cast card_cross_incidences_add_le_triangles G S
  linarith

lemma cutCharge_missingCross (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    cutCharge (G.induce (S : Set V)) (G.induce ((Sᶜ : Finset V) : Set V)) (missingCross G S) =
      pairCharge (internalPairs G S) (fun v ↦ (missingDegree G Sᶜ v : ℤ)) +
      pairCharge (internalPairs G Sᶜ) (fun v ↦ (missingDegree G S v : ℤ)) := by
  rw [pairCharge_internalPairs, pairCharge_internalPairs]
  unfold cutCharge
  simp only [leftDegree_missingCross, rightDegree_missingCross]

lemma cross_triangle_lower_bound_induced (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (Sᶜ.card : ℤ) * (G.induce (S : Set V)).edgeFinset.card +
      (S.card : ℤ) * (G.induce ((Sᶜ : Finset V) : Set V)).edgeFinset.card ≤
      (G.cliqueFinset 3).card + cutCharge (G.induce (S : Set V))
        (G.induce ((Sᶜ : Finset V) : Set V)) (missingCross G S) := by
  rw [cutCharge_missingCross]
  have h := cross_triangle_lower_bound G S
  rw [card_internalPairs, card_internalPairs] at h
  linarith

end

end

/-! ### Upstream module `ErdosProblems/Erdos1010/UnbalancedArithmetic.lean` -/

section
/-! # Polynomial comparisons for unbalanced sparse cuts -/

namespace ChargeArithmetic

lemma affine_bound {r q r₀ q₀ a b c T W : ℤ} (hr : r₀ ≤ r) (hq : q ≤ r + q₀)
    (ha : 0 ≤ a) (hcoef : a + b ≤ T)
    (hbase : a * (r₀ + q₀) + b * r₀ + c ≤ T * r₀)
    (hW : W ≤ a * q + b * r + c) : W ≤ T * r := by
  have hq' := mul_le_mul_of_nonneg_left hq ha
  have hslack := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hcoef)
  nlinarith

lemma unbalanced_large_s2 {r s D k q W : ℤ} (hs : 2 ≤ s) (hk : 1 ≤ k)
    (hD : 2 * k + 1 ≤ D) (hr : D + s ^ 2 + 2 ≤ r) (hq : q ≤ r + D + s ^ 2 - 1)
    (hW : k * W ≤ k * (k + s) * q + D * (D - 1)) : W ≤ r * (D + s ^ 2) := by
  let S := s - 2
  let a := D - 2 * k - 1
  have hS : 0 ≤ S := by dsimp [S]; omega
  have ha : 0 ≤ a := by dsimp [a]; omega
  have hk0 : 0 ≤ k - 1 := by omega
  have hk2 : 0 ≤ 2 * k ^ 2 + 4 * k - 1 := by nlinarith
  have hcoef : k * (k + s) + 0 ≤ k * (D + s ^ 2) := by
    have : 0 ≤ D + s ^ 2 - k - s := by nlinarith
    have := mul_nonneg (show 0 ≤ k by omega) this
    nlinarith
  have hbase : k * (k + s) * ((D + s ^ 2 + 2) + (D + s ^ 2 - 1)) +
      0 * (D + s ^ 2 + 2) + D * (D - 1) ≤ k * (D + s ^ 2) * (D + s ^ 2 + 2) := by
    have hid : k * (D + s ^ 2) * (D + s ^ 2 + 2) -
        (k * (k + s) * ((D + s ^ 2 + 2) + (D + s ^ 2 - 1)) + D * (D - 1)) =
        k * S ^ 4 + 6 * k * S ^ 3 + 2 * k * (a + k + 8) * S ^ 2 +
        k * (6 * a + 4 * k + 21) * S + a ^ 2 * (k - 1) +
        a * (2 * k ^ 2 + 4 * k - 1) + k ^ 2 + 11 * k := by dsimp [S, a]; ring
    have hp : 0 ≤ k * S ^ 4 + 6 * k * S ^ 3 + 2 * k * (a + k + 8) * S ^ 2 +
        k * (6 * a + 4 * k + 21) * S + a ^ 2 * (k - 1) +
        a * (2 * k ^ 2 + 4 * k - 1) + k ^ 2 + 11 * k := by positivity
    nlinarith only [hid, hp]
  have hb := affine_bound hr (by linarith : q ≤ r + (D + s ^ 2 - 1))
    (show 0 ≤ k * (k + s) by positivity) hcoef hbase (by simpa using hW)
  have hb' : k * W ≤ k * (r * (D + s ^ 2)) := by nlinarith only [hb]
  exact (mul_le_mul_iff_right₀ (show 0 < k by omega)).mp hb'

lemma unbalanced_equal_s2 {r s k q W : ℤ} (hs : 2 ≤ s) (hk : 1 ≤ k)
    (hr : 2 * k + s ^ 2 + 2 ≤ r) (hq : q ≤ r + 2 * k + s ^ 2 - 1)
    (hW : W ≤ (k + s) * q + 2 * k) : W ≤ r * (2 * k + s ^ 2) := by
  let S := s - 2
  have hS : 0 ≤ S := by dsimp [S]; omega
  have hcoef : k + s + 0 ≤ 2 * k + s ^ 2 := by nlinarith
  have hbase : (k + s) * ((2 * k + s ^ 2 + 2) + (2 * k + s ^ 2 - 1)) +
      0 * (2 * k + s ^ 2 + 2) + 2 * k ≤ (2 * k + s ^ 2) * (2 * k + s ^ 2 + 2) := by
    have hid : (2 * k + s ^ 2) * (2 * k + s ^ 2 + 2) -
        ((k + s) * ((2 * k + s ^ 2 + 2) + (2 * k + s ^ 2 - 1)) + 2 * k) =
        S ^ 4 + 6 * S ^ 3 + 2 * (k + 7) * S ^ 2 + (4 * k + 15) * S + k + 6 := by
      dsimp [S]; ring
    have hp : 0 ≤ S ^ 4 + 6 * S ^ 3 + 2 * (k + 7) * S ^ 2 + (4 * k + 15) * S + k + 6 := by
      positivity
    nlinarith only [hid, hp]
  have hb := affine_bound hr (by linarith : q ≤ r + (2 * k + s ^ 2 - 1))
    (show 0 ≤ k + s by omega) hcoef hbase (by simpa using hW)
  nlinarith only [hb]

lemma unbalanced_gap_single_s2 {r s k q W : ℤ} (hs : 2 ≤ s) (hk : 2 ≤ k)
    (hr : 2 * k - 1 + s ^ 2 + 2 ≤ r) (hq : q ≤ r + (2 * k - 1) + s ^ 2 - 1)
    (hW : W ≤ (k - 1 + s) * q + r + s - k + 3 * k - 2) :
    W ≤ r * (2 * k - 1 + s ^ 2) := by
  let S := s - 2
  have hS : 0 ≤ S := by dsimp [S]; omega
  have hcoef : (k - 1 + s) + 1 ≤ 2 * k - 1 + s ^ 2 := by nlinarith
  have hbase : (k - 1 + s) * ((2 * k - 1 + s ^ 2 + 2) + (2 * k - 1 + s ^ 2 - 1)) +
      1 * (2 * k - 1 + s ^ 2 + 2) + (s - k + 3 * k - 2) ≤
      (2 * k - 1 + s ^ 2) * (2 * k - 1 + s ^ 2 + 2) := by
    have hid : (2 * k - 1 + s ^ 2) * (2 * k - 1 + s ^ 2 + 2) -
        ((k - 1 + s) * ((2 * k - 1 + s ^ 2 + 2) + (2 * k - 1 + s ^ 2 - 1)) +
        (2 * k - 1 + s ^ 2 + 2) + (s - k + 3 * k - 2)) =
        S ^ 4 + 6 * S ^ 3 + (2 * k + 13) * S ^ 2 + 4 * (k + 3) * S + k + 3 := by
      dsimp [S]; ring
    have hp : 0 ≤ S ^ 4 + 6 * S ^ 3 + (2 * k + 13) * S ^ 2 + 4 * (k + 3) * S + k + 3 := by
      positivity
    nlinarith only [hid, hp]
  have hb := affine_bound hr (by linarith : q ≤ r + (2 * k - 1 + s ^ 2 - 1))
    (show 0 ≤ k - 1 + s by omega) hcoef hbase (by linarith : W ≤
      (k - 1 + s) * q + 1 * r + (s - k + 3 * k - 2))
  nlinarith only [hb]

lemma unbalanced_gap_double_s2 {r s k q W : ℤ} (hs : 2 ≤ s) (hk : 3 ≤ k)
    (hr : 2 * k - 1 + s ^ 2 + 2 ≤ r) (hq : q ≤ r + (2 * k - 1) + s ^ 2 - 1)
    (hW : W ≤ (s + 2) * q + (k - 2) * (2 * r - 2 * k - 1) + 2 * k - 2) :
    W ≤ r * (2 * k - 1 + s ^ 2) := by
  let S := s - 2
  have hS : 0 ≤ S := by dsimp [S]; omega
  have hk3 : 0 ≤ k - 3 := by omega
  have hcoef : (s + 2) + 2 * (k - 2) ≤ 2 * k - 1 + s ^ 2 := by nlinarith
  have hbase : (s + 2) * ((2 * k - 1 + s ^ 2 + 2) + (2 * k - 1 + s ^ 2 - 1)) +
      2 * (k - 2) * (2 * k - 1 + s ^ 2 + 2) + ((k - 2) * (-2 * k - 1) + 2 * k - 2) ≤
      (2 * k - 1 + s ^ 2) * (2 * k - 1 + s ^ 2 + 2) := by
    have hid : (2 * k - 1 + s ^ 2) * (2 * k - 1 + s ^ 2 + 2) -
        ((s + 2) * ((2 * k - 1 + s ^ 2 + 2) + (2 * k - 1 + s ^ 2 - 1)) +
        2 * (k - 2) * (2 * k - 1 + s ^ 2 + 2) + ((k - 2) * (-2 * k - 1) + 2 * k - 2)) =
        S ^ 4 + 6 * S ^ 3 + 2 * (k + 6) * S ^ 2 + (4 * k + 9) * S +
        2 * (k - 3) ^ 2 + 5 * (k - 3) + 4 := by dsimp [S]; ring
    have hp : 0 ≤ S ^ 4 + 6 * S ^ 3 + 2 * (k + 6) * S ^ 2 + (4 * k + 9) * S +
        2 * (k - 3) ^ 2 + 5 * (k - 3) + 4 := by positivity
    nlinarith only [hid, hp]
  have hb := affine_bound hr (by linarith : q ≤ r + (2 * k - 1 + s ^ 2 - 1))
    (show 0 ≤ s + 2 by omega) hcoef hbase (by nlinarith only [hW] : W ≤
      (s + 2) * q + 2 * (k - 2) * r + ((k - 2) * (-2 * k - 1) + 2 * k - 2))
  nlinarith only [hb]

lemma unbalanced_gap_double_two_s2 {r s q W : ℤ} (hs : 2 ≤ s)
    (hr : 3 + s ^ 2 + 2 ≤ r) (hq : q ≤ r + 3 + s ^ 2 - 1)
    (hW : W ≤ (s + 1) * q + 2 * r - 3) : W ≤ r * (3 + s ^ 2) := by
  let S := s - 2
  have hS : 0 ≤ S := by dsimp [S]; omega
  have hcoef : (s + 1) + 2 ≤ 3 + s ^ 2 := by nlinarith
  have hbase : (s + 1) * ((3 + s ^ 2 + 2) + (3 + s ^ 2 - 1)) +
      2 * (3 + s ^ 2 + 2) + (-3) ≤ (3 + s ^ 2) * (3 + s ^ 2 + 2) := by
    have hid : (3 + s ^ 2) * (3 + s ^ 2 + 2) -
        ((s + 1) * ((3 + s ^ 2 + 2) + (3 + s ^ 2 - 1)) + 2 * (3 + s ^ 2 + 2) - 3) =
        S ^ 4 + 6 * S ^ 3 + 16 * S ^ 2 + 17 * S + 3 := by dsimp [S]; ring
    have hp : 0 ≤ S ^ 4 + 6 * S ^ 3 + 16 * S ^ 2 + 17 * S + 3 := by positivity
    nlinarith only [hid, hp]
  have hb := affine_bound hr (by linarith : q ≤ r + (3 + s ^ 2 - 1))
    (show 0 ≤ s + 1 by omega) hcoef hbase (by linarith : W ≤ (s + 1) * q + 2 * r + (-3))
  nlinarith only [hb]

lemma unbalanced_dominant_s2 {r s k h q W : ℤ} (hs : 2 ≤ s) (hh : 1 ≤ h)
    (hhk : h ≤ k - 2) (hr : k + h + s ^ 2 + 2 ≤ r) (hq : q ≤ r + k + h + s ^ 2 - 1)
    (hW : W ≤ (h + 1 + s) * q + (k - h - 1) * (r + s - k) + k + h - 1) :
    W ≤ r * (k + h + s ^ 2) := by
  let S := s - 2
  let b := k - h - 2
  have hS : 0 ≤ S := by dsimp [S]; omega
  have hb : 0 ≤ b := by dsimp [b]; omega
  have hbh : 0 ≤ b + h - 1 := by omega
  have hcoef : (h + 1 + s) + (k - h - 1) ≤ k + h + s ^ 2 := by nlinarith
  have hbase : (h + 1 + s) * ((k + h + s ^ 2 + 2) + (k + h + s ^ 2 - 1)) +
      (k - h - 1) * (k + h + s ^ 2 + 2) + ((k - h - 1) * (s - k) + k + h - 1) ≤
      (k + h + s ^ 2) * (k + h + s ^ 2 + 2) := by
    have hid : (k + h + s ^ 2) * (k + h + s ^ 2 + 2) -
        ((h + 1 + s) * ((k + h + s ^ 2 + 2) + (k + h + s ^ 2 - 1)) +
        (k - h - 1) * (k + h + s ^ 2 + 2) + ((k - h - 1) * (s - k) + k + h - 1)) =
        S ^ 4 + 6 * S ^ 3 + (b + 2 * h + 15) * S ^ 2 + (b + 4 * h + 14) * S + b * (b + h - 1) := by
      dsimp [S, b]; ring
    have hp : 0 ≤ S ^ 4 + 6 * S ^ 3 + (b + 2 * h + 15) * S ^ 2 +
        (b + 4 * h + 14) * S + b * (b + h - 1) := by positivity
    nlinarith only [hid, hp]
  have hbound := affine_bound hr (by linarith : q ≤ r + (k + h + s ^ 2 - 1))
    (show 0 ≤ h + 1 + s by omega) hcoef hbase (by nlinarith only [hW] : W ≤
      (h + 1 + s) * q + (k - h - 1) * r + ((k - h - 1) * (s - k) + k + h - 1))
  nlinarith only [hbound]

lemma unbalanced_large_s1 {r D k q W : ℤ} (hk : 1 ≤ k) (hD : 2 * k + 2 ≤ D)
    (hr : D + 3 ≤ r) (hq : q ≤ r + D)
    (hW : k * W ≤ k * (k + 1) * q + D * (D - 1)) : W ≤ r * (D + 1) := by
  let a := D - 2 * k - 2
  have ha : 0 ≤ a := by dsimp [a]; omega
  have hk0 : 0 ≤ k - 1 := by omega
  have hk2 : 0 ≤ 2 * k ^ 2 + 2 * k - 3 := by nlinarith
  have hk3 : 0 ≤ k ^ 2 + 2 * k - 2 := by nlinarith
  have hcoef : k * (k + 1) + 0 ≤ k * (D + 1) := by
    have := mul_nonneg (show 0 ≤ k by omega) (show 0 ≤ D - k by omega)
    nlinarith
  have hbase : k * (k + 1) * (D + 3 + D) + 0 * (D + 3) + D * (D - 1) ≤ k * (D + 1) * (D + 3) := by
    have hid : k * (D + 1) * (D + 3) - (k * (k + 1) * (D + 3 + D) + D * (D - 1)) =
        a ^ 2 * (k - 1) + a * (2 * k ^ 2 + 2 * k - 3) + (k ^ 2 + 2 * k - 2) := by dsimp [a]; ring
    have hp : 0 ≤ a ^ 2 * (k - 1) + a * (2 * k ^ 2 + 2 * k - 3) + (k ^ 2 + 2 * k - 2) := by
      positivity
    nlinarith only [hid, hp]
  have hb := affine_bound hr hq (show 0 ≤ k * (k + 1) by positivity) hcoef hbase (by simpa using hW)
  have hb' : k * W ≤ k * (r * (D + 1)) := by nlinarith only [hb]
  exact (mul_le_mul_iff_right₀ (show 0 < k by omega)).mp hb'

lemma unbalanced_star_right {r s D q p W : ℤ} (hs : 1 ≤ s) (hD : 0 ≤ D)
    (hr : D + s ^ 2 + 2 ≤ r) (hq : q ≤ r + D + s ^ 2 - 1) (hp : p ≤ r - s - 1 - D)
    (hW : W ≤ D * p + s * q) : W ≤ r * (D + s ^ 2) := by
  have hp' := mul_le_mul_of_nonneg_left hp hD
  have hq' := mul_le_mul_of_nonneg_left hq (show 0 ≤ s by omega)
  have hrs : 0 ≤ r - s - 1 := by nlinarith
  have hs0 : 0 ≤ s - 1 := by omega
  have hgap : 0 ≤ s * (s - 1) * (r - s - 1) + D ^ 2 + D := by positivity
  nlinarith

lemma unbalanced_star_left_large {r s D q p W : ℤ} (hs : 1 ≤ s)
    (hD : 2 * s + 2 ≤ D) (hr : D + s ^ 2 + 2 ≤ r)
    (hq : q ≤ r + D + s ^ 2 - 1) (hp : p ≤ r + s - D)
    (hW : W ≤ (s + 2) * q + (D - 2 * s - 2) * p) : W ≤ r * (D + s ^ 2) := by
  let h := D - 2 * s - 2
  let u := r - (D + s ^ 2) - 2
  have hh : 0 ≤ h := by dsimp [h]; omega
  have hu : 0 ≤ u := by dsimp [u]; omega
  have hs3 : 0 ≤ s ^ 3 - 1 := by nlinarith [sq_nonneg (s - 1)]
  have hs4 : 0 ≤ s ^ 4 - s := by
    have := mul_nonneg (show 0 ≤ s by omega) hs3
    nlinarith only [this]
  have hid : r * (D + s ^ 2) -
      ((s + 2) * (r + D + s ^ 2 - 1) + (D - 2 * s - 2) * (r + s - D)) =
      h ^ 2 + h * s * (s + 1) + (s ^ 4 - s) + 2 * (s ^ 3 - 1) +
      2 * s ^ 2 + u * (s ^ 2 + s) := by dsimp [h, u]; ring
  have hpoly : 0 ≤ h ^ 2 + h * s * (s + 1) + (s ^ 4 - s) + 2 * (s ^ 3 - 1) +
      2 * s ^ 2 + u * (s ^ 2 + s) := by positivity
  have hp' := mul_le_mul_of_nonneg_left hp (show 0 ≤ D - 2 * s - 2 by omega)
  have hq' := mul_le_mul_of_nonneg_left hq (show 0 ≤ s + 2 by omega)
  nlinarith only [hid, hpoly, hp', hq', hW]

lemma unbalanced_star_left_small_s3 {r s D q W : ℤ} (hs : 3 ≤ s) (hD : 1 ≤ D)
    (hr : D + s ^ 2 + 2 ≤ r) (hq : q ≤ r + D + s ^ 2 - 1)
    (hW : W ≤ (s + 2) * q) : W ≤ r * (D + s ^ 2) := by
  let S := s - 3
  let d := D - 1
  have hS : 0 ≤ S := by dsimp [S]; omega
  have hd : 0 ≤ d := by dsimp [d]; omega
  have hcoef : s + 2 + 0 ≤ D + s ^ 2 := by nlinarith
  have hbase : (s + 2) * ((D + s ^ 2 + 2) + (D + s ^ 2 - 1)) +
      0 * (D + s ^ 2 + 2) + 0 ≤ (D + s ^ 2) * (D + s ^ 2 + 2) := by
    have hid : (D + s ^ 2) * (D + s ^ 2 + 2) -
        (s + 2) * ((D + s ^ 2 + 2) + (D + s ^ 2 - 1)) =
        d ^ 2 + d * (2 * s ^ 2 - 2 * s) +
        S ^ 4 + 10 * S ^ 3 + 36 * S ^ 2 + 51 * S + 15 := by dsimp [d, S]; ring
    have hsc : 0 ≤ 2 * s ^ 2 - 2 * s := by nlinarith
    have hp : 0 ≤ d ^ 2 + d * (2 * s ^ 2 - 2 * s) +
        S ^ 4 + 10 * S ^ 3 + 36 * S ^ 2 + 51 * S + 15 := by positivity
    nlinarith only [hid, hp]
  have hb := affine_bound hr (by linarith : q ≤ r + (D + s ^ 2 - 1))
    (show 0 ≤ s + 2 by omega) hcoef hbase (by simpa using hW)
  nlinarith only [hb]

lemma unbalanced_star_left_small_s2 {r D q W : ℤ} (hD : 3 ≤ D)
    (hr : D + 6 ≤ r) (hq : q ≤ r + D + 3) (hW : W ≤ 4 * q) : W ≤ r * (D + 4) := by
  have hq' := mul_le_mul_of_nonneg_left hq (by omega : (0 : ℤ) ≤ 4)
  have hslack := mul_nonneg (show 0 ≤ D by omega) (show 0 ≤ r - D - 6 by omega)
  have hpoly : 0 ≤ (D - 3) ^ 2 + 8 * (D - 3) + 3 := by positivity
  nlinarith

lemma unbalanced_star_one {r s q W : ℤ} (hs : 1 ≤ s) (hr : s ^ 2 + 3 ≤ r)
    (hq : q ≤ r + s ^ 2) (hW : W ≤ r - s - 2 + s * q) : W ≤ r * (1 + s ^ 2) := by
  have hq' := mul_le_mul_of_nonneg_left hq (show 0 ≤ s by omega)
  have hrs : 0 ≤ r - s - 1 := by nlinarith
  have hs0 : 0 ≤ s - 1 := by omega
  have hgap : 0 ≤ s * (s - 1) * (r - s - 1) + 2 := by positivity
  nlinarith

lemma unbalanced_star_two {r s q W : ℤ} (hs : 1 ≤ s) (hr : s ^ 2 + 4 ≤ r)
    (hq : q ≤ r + s ^ 2 + 1) (hW : W ≤ (s + 1) * q + 1) : W ≤ r * (2 + s ^ 2) := by
  have hs0 : 0 ≤ s - 1 := by omega
  have hcoef : s + 1 + 0 ≤ 2 + s ^ 2 := by nlinarith
  have hbase : (s + 1) * ((s ^ 2 + 4) + (s ^ 2 + 1)) + 0 * (s ^ 2 + 4) + 1 ≤
      (2 + s ^ 2) * (s ^ 2 + 4) := by
    have hid : (2 + s ^ 2) * (s ^ 2 + 4) - ((s + 1) * ((s ^ 2 + 4) + (s ^ 2 + 1)) + 1) =
        (s - 1) * (s ^ 2 * (s - 1) + (3 * s - 2)) := by ring
    have hs3 : 0 ≤ 3 * s - 2 := by omega
    have hp : 0 ≤ (s - 1) * (s ^ 2 * (s - 1) + (3 * s - 2)) := by positivity
    nlinarith only [hid, hp]
  have hb := affine_bound hr (by linarith : q ≤ r + (s ^ 2 + 1))
    (show 0 ≤ s + 1 by omega) hcoef hbase (by simpa using hW)
  nlinarith only [hb]

lemma unbalanced_near_large_s1 {r k q W : ℤ} (hk : 1 ≤ k) (hr : 2 * k + 4 ≤ r)
    (hq : q ≤ r + 2 * k + 1) (hW : W ≤ (k + 1) * q + 2 * k + 4) :
    W ≤ r * (2 * k + 2) := by
  have hq' := mul_le_mul_of_nonneg_left hq (show 0 ≤ k + 1 by omega)
  have hslack := mul_nonneg (show 0 ≤ k + 1 by omega) (show 0 ≤ r - 2 * k - 4 by omega)
  nlinarith

lemma unbalanced_equal_s1 {r k q W : ℤ} (hk : 0 ≤ k) (hr : 2 * k + 3 ≤ r)
    (hq : q ≤ r + 2 * k) (hW : W ≤ (k + 1) * q + k) : W ≤ r * (2 * k + 1) := by
  have hq' := mul_le_mul_of_nonneg_left hq (show 0 ≤ k + 1 by omega)
  have hslack := mul_nonneg hk (show 0 ≤ r - 2 * k - 3 by omega)
  nlinarith

lemma unbalanced_gap_left_s1 {r k q W : ℤ} (hk : 1 ≤ k) (hr : 2 * k + 2 ≤ r)
    (hq : q ≤ r + 2 * k - 1) (hW : W ≤ k * q + 2 * k - 1) : W ≤ r * (2 * k) := by
  have hq' := mul_le_mul_of_nonneg_left hq (show 0 ≤ k by omega)
  have hslack := mul_nonneg (show 0 ≤ k by omega) (show 0 ≤ r - 2 * k - 2 by omega)
  nlinarith

lemma unbalanced_gap_right_s1 {r k q p W : ℤ} (hk : 2 ≤ k) (hr : 2 * k + 2 ≤ r)
    (hq : q ≤ r + 2 * k - 1) (hp : p ≤ r - k - 2)
    (hW : W ≤ k * q + p + 2 * k - 1) : W ≤ r * (2 * k) := by
  have hq' := mul_le_mul_of_nonneg_left hq (show 0 ≤ k by omega)
  have hslack := mul_nonneg (show 0 ≤ k - 1 by omega) (show 0 ≤ r - 2 * k - 2 by omega)
  nlinarith

lemma unbalanced_dominant_left_s1 {r k h q p W : ℤ} (hh : 1 ≤ h) (hhk : h + 3 ≤ k)
    (hr : k + h + 3 ≤ r) (hq : q ≤ r + k + h) (hp : p ≤ r + 1 - k)
    (hW : W ≤ (h + 2) * q + (k - h - 3) * p + k + h - 1) :
    W ≤ r * (k + h + 1) := by
  let b := k - h - 3
  have hb : 0 ≤ b := by dsimp [b]; omega
  have hp' := mul_le_mul_of_nonneg_left hp (show 0 ≤ k - h - 3 by omega)
  have hq' := mul_le_mul_of_nonneg_left hq (show 0 ≤ h + 2 by omega)
  have hslack := mul_nonneg (show 0 ≤ h + 2 by omega) (show 0 ≤ r - k - h - 3 by omega)
  have hid : r * (k + h + 1) - ((h + 2) * (r + k + h) +
      (k - h - 3) * (r + 1 - k) + k + h - 1) =
      b ^ 2 + b * h + b + h + 4 + (h + 2) * (r - k - h - 3) := by dsimp [b]; ring
  have hpoly : 0 ≤ b ^ 2 + b * h + b + h + 4 := by positivity
  nlinarith only [hid, hpoly, hslack, hp', hq', hW]

lemma unbalanced_dominant_right_s1 {r k h q p W : ℤ} (hh : 1 ≤ h) (hhk : h + 2 ≤ k)
    (hr : k + h + 3 ≤ r) (hq : q ≤ r + k + h) (hp : p ≤ r - k - 2)
    (hW : W ≤ (h + 1) * q + (k - h) * p + h) : W ≤ r * (k + h + 1) := by
  let b := k - h - 2
  have hb : 0 ≤ b := by dsimp [b]; omega
  have hp' := mul_le_mul_of_nonneg_left hp (show 0 ≤ k - h by omega)
  have hq' := mul_le_mul_of_nonneg_left hq (show 0 ≤ h + 1 by omega)
  have hslack := mul_nonneg (show 0 ≤ h by omega) (show 0 ≤ r - k - h - 3 by omega)
  have hid : r * (k + h + 1) - ((h + 1) * (r + k + h) + (k - h) * (r - k - 2) + h) =
      b ^ 2 + b * h + 5 * b + 2 * h + 6 + h * (r - k - h - 3) := by dsimp [b]; ring
  have hpoly : 0 ≤ b ^ 2 + b * h + 5 * b + 2 * h + 6 := by positivity
  nlinarith only [hid, hpoly, hslack, hp', hq', hW]

lemma unbalanced_dominant_edge_s1 {r k q W : ℤ} (hk : 1 ≤ k) (hr : 2 * k + 1 ≤ r)
    (hq : q ≤ r + 2 * k - 2) (hW : W ≤ k * q + k - 1) : W ≤ r * (2 * k - 1) := by
  have hq' := mul_le_mul_of_nonneg_left hq (show 0 ≤ k by omega)
  have hgap := mul_nonneg (show 0 ≤ k - 1 by omega) (show 0 ≤ r - 2 * k - 1 by omega)
  nlinarith

lemma unbalanced_double_s1 {r k q pA pB W : ℤ} (hk : 4 ≤ k) (hr : 2 * k + 2 ≤ r)
    (hq : q ≤ r + 2 * k - 1) (hpA : pA ≤ r + 1 - k) (hpB : pB ≤ r - k - 2)
    (hW : W ≤ 3 * q + (k - 4) * pA + (k - 2) * pB + 2 * k - 2) :
    W ≤ r * (2 * k) := by
  have hpa := mul_le_mul_of_nonneg_left hpA (show 0 ≤ k - 4 by omega)
  have hpb := mul_le_mul_of_nonneg_left hpB (show 0 ≤ k - 2 by omega)
  have hpoly : 0 ≤ 2 * (k - 4) ^ 2 + 9 * (k - 4) + 15 := by positivity
  nlinarith

end ChargeArithmetic

end

/-! ### Upstream module `ErdosProblems/Erdos1010/UnbalancedCharge.lean` -/

section
/-! # The charge correction for an unbalanced cut -/

open _root_.Finset

section

open Bipartite

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def unbalancedCharge (HA : SimpleGraph A) (HB : SimpleGraph B)
    [DecidableRel HA.Adj] [DecidableRel HB.Adj] (M : Finset (A × B)) (s : ℤ) : ℤ :=
  cutCharge HA HB M + s * (HB.edgeFinset.card - (HA.edgeFinset.card : ℤ))

lemma unbalancedCharge_le_add (HA : SimpleGraph A) (HB : SimpleGraph B)
    [DecidableRel HA.Adj] [DecidableRel HB.Adj] (M : Finset (A × B)) (s : ℤ) (hs : 0 ≤ s) :
    unbalancedCharge HA HB M s ≤ cutCharge HA HB M +
      s * (HA.edgeFinset.card + (HB.edgeFinset.card : ℤ)) := by
  unfold unbalancedCharge
  have := mul_nonneg hs (Nat.cast_nonneg (α := ℤ) HA.edgeFinset.card)
  nlinarith

lemma nonstar_charge_add_s2_of_left_max (HA : SimpleGraph A) (HB : SimpleGraph B)
    [DecidableRel HA.Adj] [DecidableRel HB.Adj] (M : Finset (A × B)) (u : A) (r s k : ℤ)
    (hs : 2 ≤ s) (hk : 1 ≤ k) (hu : (leftDegree M u : ℤ) = k) (hstar : k < M.card)
    (hA : ∀ a, (leftDegree M a : ℤ) ≤ k) (hB : ∀ b, (rightDegree M b : ℤ) ≤ k)
    (hr : (M.card : ℤ) + s ^ 2 + 2 ≤ r)
    (hq : HA.edgeFinset.card + (HB.edgeFinset.card : ℤ) ≤ r + M.card + s ^ 2 - 1)
    (hcapA : ∀ a, (HA.degree a : ℤ) + leftDegree M a ≤ r + s)
    (hcapAB : ∀ a b,
      (HA.degree a : ℤ) + leftDegree M a + HB.degree b + rightDegree M b ≤ 2 * r - 1) :
    cutCharge HA HB M + s * (HA.edgeFinset.card + (HB.edgeFinset.card : ℤ)) ≤
      r * (M.card + s ^ 2) := by
  let q : ℤ := HA.edgeFinset.card + (HB.edgeFinset.card : ℤ)
  let W := cutCharge HA HB M + s * q
  change W ≤ r * (M.card + s ^ 2)
  by_cases hlarge : 2 * k + 1 ≤ M.card
  · have hc := cutCharge_quadratic HA HB M k (by omega) hA hB
    apply ChargeArithmetic.unbalanced_large_s2 hs hk hlarge hr hq
    dsimp [W, q]
    nlinarith only [hc]
  by_cases hequal : (M.card : ℤ) = 2 * k
  · have hc := cutCharge_pair_bound HA HB M k 0 (by omega) le_rfl (by omega) hA hB (by omega)
    rw [hequal] at hr hq ⊢
    apply ChargeArithmetic.unbalanced_equal_s2 hs hk hr hq
    dsimp [W, q]
    nlinarith only [hc]
  by_cases hgap : (M.card : ℤ) = 2 * k - 1
  · have hk2 : 2 ≤ k := by omega
    by_cases hv : ∃ v, (rightDegree M v : ℤ) = k
    · obtain ⟨v, hv⟩ := hv
      have hp : (HA.degree u : ℤ) + HB.degree v ≤ 2 * r - 2 * k - 1 := by
        have := hcapAB u v
        omega
      by_cases hk_eq : k = 2
      · have hD3 : (M.card : ℤ) = 3 := by omega
        have hc := cutCharge_double_two_bound HA HB M u v (hu.trans hk_eq) (hv.trans hk_eq) hD3
        rw [hD3] at hr hq ⊢
        apply ChargeArithmetic.unbalanced_gap_double_two_s2 hs hr hq
        dsimp [W, q]
        nlinarith only [hc, hp, hk_eq]
      · have hc := cutCharge_double_bound HA HB M u v k hu hv hgap
        have hp' := mul_le_mul_of_nonneg_left hp (show 0 ≤ k - 2 by omega)
        rw [hgap] at hr hq ⊢
        apply ChargeArithmetic.unbalanced_gap_double_s2 hs (by omega) hr hq
        dsimp [W, q]
        nlinarith only [hc, hp']
    · have hB' : ∀ b, (rightDegree M b : ℤ) ≤ k - 1 := by
        intro b
        have := hB b
        have : (rightDegree M b : ℤ) ≠ k := fun h ↦ hv ⟨b, h⟩
        omega
      have hc := cutCharge_gap_single_bound HA HB M u k hk2 hu hgap hB'
      have hp := hcapA u
      rw [hgap] at hr hq ⊢
      apply ChargeArithmetic.unbalanced_gap_single_s2 hs hk2 hr hq
      dsimp [W, q]
      nlinarith only [hc, hp, hu, hk2]
  · let h : ℤ := M.card - k
    have hh : 1 ≤ h := by dsimp [h]; omega
    have hhk : h ≤ k - 2 := by dsimp [h]; omega
    have hD : (M.card : ℤ) = k + h := by dsimp [h]; ring
    have hc := cutCharge_dominant_bound HA HB M u k h hk hh hu hD
    have hp : (HA.degree u : ℤ) ≤ r + s - k := by have := hcapA u; omega
    have hp' := mul_le_mul_of_nonneg_left hp (show 0 ≤ k - h - 1 by omega)
    rw [hD] at hr hq ⊢
    apply ChargeArithmetic.unbalanced_dominant_s2 hs hh hhk
      (by linarith : k + h + s ^ 2 + 2 ≤ r)
      (by linarith : q ≤ r + k + h + s ^ 2 - 1)
    dsimp [W, q]
    nlinarith only [hc, hp']

/-- For nonstar missing-edge graphs, the stronger symmetric charge bound
suffices whenever the imbalance is at least two. -/
theorem nonstar_charge_add_s2 (HA : SimpleGraph A) (HB : SimpleGraph B)
    [DecidableRel HA.Adj] [DecidableRel HB.Adj] (M : Finset (A × B)) (r s : ℤ)
    (hs : 2 ≤ s) (hM : M.Nonempty)
    (hstarA : ∀ a, leftDegree M a < M.card) (hstarB : ∀ b, rightDegree M b < M.card)
    (hr : (M.card : ℤ) + s ^ 2 + 2 ≤ r)
    (hq : HA.edgeFinset.card + (HB.edgeFinset.card : ℤ) ≤ r + M.card + s ^ 2 - 1)
    (hcapA : ∀ a, (HA.degree a : ℤ) + leftDegree M a ≤ r + s)
    (hcapB : ∀ b, (HB.degree b : ℤ) + rightDegree M b ≤ r + s)
    (hcapAB : ∀ a b,
      (HA.degree a : ℤ) + leftDegree M a + HB.degree b + rightDegree M b ≤ 2 * r - 1) :
    cutCharge HA HB M + s * (HA.edgeFinset.card + (HB.edgeFinset.card : ℤ)) ≤
      r * (M.card + s ^ 2) := by
  obtain ⟨k, hk, hA, hB, hmax⟩ := exists_max_degree M hM
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hA' : ∀ a, (leftDegree M a : ℤ) ≤ k := fun a ↦ by exact_mod_cast hA a
  have hB' : ∀ b, (rightDegree M b : ℤ) ≤ k := fun b ↦ by exact_mod_cast hB b
  rcases hmax with ⟨u, hu⟩ | ⟨v, hv⟩
  · exact nonstar_charge_add_s2_of_left_max HA HB M u r s k hs hk'
      (by exact_mod_cast hu) (by have := hstarA u; omega) hA' hB' hr hq hcapA hcapAB
  · have h := nonstar_charge_add_s2_of_left_max HB HA (transpose M) v r s k hs hk'
      (by simpa [leftDegree_transpose] using (show (rightDegree M v : ℤ) = k by exact_mod_cast hv))
      (by rw [card_transpose]; have := hstarB v; omega)
      (fun b ↦ by simpa [leftDegree_transpose] using hB' b)
      (fun a ↦ by simpa [rightDegree_transpose] using hA' a)
      (by simpa [card_transpose] using hr)
      (by simpa [card_transpose, add_comm] using hq)
      (fun b ↦ by simpa [leftDegree_transpose] using hcapB b)
      (fun b a ↦ by
        simp only [leftDegree_transpose, rightDegree_transpose]
        have := hcapAB a b
        linarith)
    simpa [cutCharge_transpose, card_transpose, add_comm] using h

lemma unbalanced_charge_star_right (HA : SimpleGraph A) (HB : SimpleGraph B)
    [DecidableRel HA.Adj] [DecidableRel HB.Adj] (M : Finset (A × B)) (v : B) (r s : ℤ)
    (hs : 1 ≤ s) (hv : rightDegree M v = M.card)
    (hr : (M.card : ℤ) + s ^ 2 + 2 ≤ r)
    (hq : HA.edgeFinset.card + (HB.edgeFinset.card : ℤ) ≤ r + M.card + s ^ 2 - 1)
    (hcap : (HB.degree v : ℤ) + M.card ≤ r - s - 1) :
    unbalancedCharge HA HB M s ≤ r * (M.card + s ^ 2) := by
  have hv' : leftDegree (transpose M) v = (transpose M).card := by
    simpa [leftDegree_transpose, card_transpose] using hv
  have hc := cutCharge_star_le_twice_edges HB HA (transpose M) v hv'
  simp only [cutCharge_transpose, card_transpose] at hc
  have hx : 0 ≤ (s - 1) * (HA.edgeFinset.card : ℤ) :=
    mul_nonneg (by omega) (Nat.cast_nonneg _)
  apply ChargeArithmetic.unbalanced_star_right hs (Nat.cast_nonneg _) hr hq
    (show (HB.degree v : ℤ) ≤ r - s - 1 - M.card by omega)
  unfold unbalancedCharge
  nlinarith only [hc, hx]

lemma unbalanced_charge_star_left (HA : SimpleGraph A) (HB : SimpleGraph B)
    [DecidableRel HA.Adj] [DecidableRel HB.Adj] (M : Finset (A × B)) (u : A) (r s : ℤ)
    (hs : 1 ≤ s) (hu : leftDegree M u = M.card)
    (hr : (M.card : ℤ) + s ^ 2 + 2 ≤ r)
    (hq : HA.edgeFinset.card + (HB.edgeFinset.card : ℤ) ≤ r + M.card + s ^ 2 - 1)
    (hcapA : (HA.degree u : ℤ) + M.card ≤ r + s)
    (hcapB : ∀ b, (HB.degree b : ℤ) + rightDegree M b ≤ r - s - 1) :
    unbalancedCharge HA HB M s ≤ r * (M.card + s ^ 2) := by
  let q : ℤ := HA.edgeFinset.card + (HB.edgeFinset.card : ℤ)
  have hp : (HA.degree u : ℤ) ≤ HA.edgeFinset.card := by
    exact_mod_cast HA.degree_le_card_edgeFinset u
  have hp0 : (0 : ℤ) ≤ HA.degree u := Nat.cast_nonneg _
  have hc1 := cutCharge_star_le_edges_pairs HA HB M u hu
  have hc2 := cutCharge_star_le_twice_edges HA HB M u hu
  have hraw : unbalancedCharge HA HB M s ≤
      (s + 2) * q + (M.card - 2 * s - 2) * HA.degree u := by
    have hslack := mul_nonneg (show 0 ≤ 2 * s + 2 by omega) (sub_nonneg.mpr hp)
    dsimp [unbalancedCharge, q]
    nlinarith only [hc2, hslack]
  by_cases hlarge : 2 * s + 2 ≤ M.card
  · exact ChargeArithmetic.unbalanced_star_left_large hs hlarge hr hq
      (show (HA.degree u : ℤ) ≤ r + s - M.card by omega) hraw
  have hsmall : unbalancedCharge HA HB M s ≤ (s + 2) * q := by
    have hneg := mul_nonpos_of_nonpos_of_nonneg (show (M.card : ℤ) - 2 * s - 2 ≤ 0 by omega) hp0
    linarith
  by_cases hD0 : M.card = 0
  · have hM := card_eq_zero.mp hD0
    subst M
    simp only [card_empty, Nat.cast_zero, zero_add] at hr hq ⊢
    have hcut := unbalancedCharge_le_add HA HB ∅ s (by omega)
    rw [cutCharge_empty, zero_add] at hcut
    have hq' := mul_le_mul_of_nonneg_left hq (show 0 ≤ s by omega)
    have hrs : 0 ≤ r - s - 1 := by nlinarith
    have hgap : 0 ≤ s * (s - 1) * (r - s - 1) := by
      have : 0 ≤ s - 1 := by omega
      positivity
    nlinarith
  have hDpos : (1 : ℤ) ≤ M.card := by omega
  by_cases hD1 : M.card = 1
  · have hLcard : (univ.filter fun b ↦ (u, b) ∈ M).card = 1 := by
      rw [card_right_neighbors, hu, hD1]
    obtain ⟨b, hL⟩ := card_eq_one.mp hLcard
    have hb : (u, b) ∈ M := by
      have hmem : b ∈ univ.filter (fun b ↦ (u, b) ∈ M) := by rw [hL]; simp
      exact (mem_filter.mp hmem).2
    have hdeg : rightDegree M b = 1 := by rw [rightDegree_of_star M u b hu, if_pos hb]
    have hleaf := hcapB b
    have hC := cutCharge_star_eq HA HB M u hu
    rw [hL, sum_singleton, hD1] at hC
    norm_num at hC
    rw [hD1] at hr hq ⊢
    norm_num at hr hq ⊢
    apply ChargeArithmetic.unbalanced_star_one hs (by linarith)
      (by linarith : q ≤ r + s ^ 2)
    have hx := mul_nonneg (show 0 ≤ s - 1 by omega) (Nat.cast_nonneg (α := ℤ) HA.edgeFinset.card)
    dsimp [unbalancedCharge, q]
    rw [hdeg] at hleaf
    norm_num at hleaf
    nlinarith only [hC, hleaf, hp, hx]
  by_cases hD2 : M.card = 2
  · rw [hD2] at hr hq hc1 ⊢
    norm_num at hr hq hc1 ⊢
    apply ChargeArithmetic.unbalanced_star_two hs (by linarith)
      (by linarith : q ≤ r + s ^ 2 + 1)
    have hslack := mul_nonneg (show 0 ≤ 2 * s + 1 by omega) (sub_nonneg.mpr hp)
    have hneg := mul_nonneg (show 0 ≤ 2 * s - 1 by omega) hp0
    dsimp [unbalancedCharge, q]
    nlinarith only [hc1, hslack, hneg]
  by_cases hs3 : 3 ≤ s
  · exact ChargeArithmetic.unbalanced_star_left_small_s3 hs3 hDpos hr hq hsmall
  by_cases hs2 : s = 2
  · have hD3 : (3 : ℤ) ≤ M.card := by omega
    rw [hs2] at hr hq hsmall ⊢
    norm_num at hr hq hsmall ⊢
    exact ChargeArithmetic.unbalanced_star_left_small_s2 hD3 (by linarith)
      (by linarith : q ≤ r + M.card + 3) hsmall
  · have hs1 : s = 1 := by omega
    have hD3 : M.card = 3 := by omega
    rw [hs1, hD3] at hr hq ⊢
    rw [hD3] at hc1
    norm_num at hr hq hc1 ⊢
    unfold unbalancedCharge
    norm_num
    nlinarith only [hc1, hp, hr, hq]

lemma unbalanced_charge_empty (HA : SimpleGraph A) (HB : SimpleGraph B)
    [DecidableRel HA.Adj] [DecidableRel HB.Adj] (r s : ℤ) (hs : 1 ≤ s)
    (hr : s ^ 2 + 2 ≤ r)
    (hq : HA.edgeFinset.card + (HB.edgeFinset.card : ℤ) ≤ r + s ^ 2 - 1) :
    unbalancedCharge HA HB ∅ s ≤ r * s ^ 2 := by
  have hcut := unbalancedCharge_le_add HA HB ∅ s (by omega)
  rw [cutCharge_empty, zero_add] at hcut
  have hq' := mul_le_mul_of_nonneg_left hq (show 0 ≤ s by omega)
  have hrs : 0 ≤ r - s - 1 := by nlinarith
  have hgap : 0 ≤ s * (s - 1) * (r - s - 1) := by
    have : 0 ≤ s - 1 := by omega
    positivity
  nlinarith

/-- The complete unbalanced sparse-cut lemma for imbalance at least two. -/
theorem unbalanced_sparse_charge_s2 (HA : SimpleGraph A) (HB : SimpleGraph B)
    [DecidableRel HA.Adj] [DecidableRel HB.Adj] (M : Finset (A × B)) (r s : ℤ)
    (hs : 2 ≤ s) (hr : (M.card : ℤ) + s ^ 2 + 2 ≤ r)
    (hq : HA.edgeFinset.card + (HB.edgeFinset.card : ℤ) ≤ r + M.card + s ^ 2 - 1)
    (hcapA : ∀ a, (HA.degree a : ℤ) + leftDegree M a ≤ r + s)
    (hcapB : ∀ b, (HB.degree b : ℤ) + rightDegree M b ≤ r - s - 1) :
    unbalancedCharge HA HB M s ≤ r * (M.card + s ^ 2) := by
  by_cases hM : M.Nonempty
  · by_cases hstarA : ∃ u, leftDegree M u = M.card
    · obtain ⟨u, hu⟩ := hstarA
      exact unbalanced_charge_star_left HA HB M u r s (by omega) hu hr hq
        (by simpa [hu] using hcapA u) hcapB
    by_cases hstarB : ∃ v, rightDegree M v = M.card
    · obtain ⟨v, hv⟩ := hstarB
      exact unbalanced_charge_star_right HA HB M v r s (by omega) hv hr hq
        (by simpa [hv] using hcapB v)
    have hnA : ∀ a, leftDegree M a < M.card := by
      intro a
      have := leftDegree_le_card M a
      have : leftDegree M a ≠ M.card := fun h ↦ hstarA ⟨a, h⟩
      omega
    have hnB : ∀ b, rightDegree M b < M.card := by
      intro b
      have := rightDegree_le_card M b
      have : rightDegree M b ≠ M.card := fun h ↦ hstarB ⟨b, h⟩
      omega
    have h := nonstar_charge_add_s2 HA HB M r s hs hM hnA hnB hr hq hcapA
      (fun b ↦ by have := hcapB b; omega)
      (fun a b ↦ by have := hcapA a; have := hcapB b; omega)
    exact (unbalancedCharge_le_add HA HB M s (by omega)).trans h
  · have hzero : M = ∅ := not_nonempty_iff_eq_empty.mp hM
    subst M
    simp only [card_empty, Nat.cast_zero, zero_add, add_zero] at hr hq ⊢
    exact unbalanced_charge_empty HA HB r s (by omega) hr hq

end

end

/-! ### Upstream module `ErdosProblems/Erdos1010/MissingPairs.lean` -/

section
/-! # Coupled pair estimates for a missing-edge graph -/

open _root_.Finset

section

open Bipartite

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

omit [Fintype A] [Fintype B] in
lemma missing_right_pair_sum_le [Finite B] (M : Finset (A × B)) (u : A) (k h : ℤ)
    (hu : (leftDegree M u : ℤ) = k) (hD : (M.card : ℤ) = k + h)
    (b c : B) (hbc : b ≠ c) : (rightDegree M b : ℤ) + rightDegree M c ≤ h + 2 := by
  let := Fintype.ofFinite B
  have hres : ((eraseLeft M u).card : ℤ) = h := by
    have hcount : (leftDegree M u : ℤ) + (eraseLeft M u).card = M.card := by
      exact_mod_cast leftDegree_add_card_eraseLeft M u
    omega
  have hp := pair_weight_le_total univ (fun b ↦ (rightDegree (eraseLeft M u) b : ℤ))
    (fun _ _ ↦ Nat.cast_nonneg _) (mem_univ b) (mem_univ c) hbc
  rw [missing_right_sum, hres] at hp
  have hb := rightDegree_eraseLeft M u b
  have hc := rightDegree_eraseLeft M u c
  split_ifs at hb hc <;> omega

omit [Fintype A] in
lemma missing_right_pairExcess_zero (M : Finset (A × B)) (u : A) (k h : ℤ)
    (hu : (leftDegree M u : ℤ) = k) (hD : (M.card : ℤ) = k + h) :
    pairExcess univ (fun b ↦ (rightDegree M b : ℤ)) (h + 2) = 0 := by
  apply pairExcess_eq_zero_of_pair_le
  intro b hb c hc hbc
  exact missing_right_pair_sum_le M u k h hu hD b c hbc

omit [Fintype A] in
lemma missing_right_pairExcess_two_supports (M : Finset (A × B)) (u a : A) (k h : ℤ)
    (hu : (leftDegree M u : ℤ) = k) (hD : (M.card : ℤ) = k + h)
    (ha : a ≠ u) (hdeg : 2 ≤ leftDegree M a) :
    pairExcess univ (fun b ↦ (rightDegree M b : ℤ)) (h + 1) ≤ 1 := by
  let e : B → ℤ := fun b ↦ if (u, b) ∈ M then 1 else 0
  let g : B → ℤ := fun b ↦ rightDegree (eraseLeft M u) b
  have he : ∀ b ∈ (univ : Finset B), 0 ≤ e b ∧ e b ≤ 1 := by
    intro b hb
    dsimp [e]
    split_ifs <;> omega
  have hgs : (∑ b, g b) = h := by
    dsimp [g]
    rw [missing_right_sum]
    have hd : (leftDegree M u : ℤ) + (eraseLeft M u).card = M.card := by
      exact_mod_cast leftDegree_add_card_eraseLeft M u
    omega
  have hz : (fun b ↦ e b + g b) = (fun b ↦ (rightDegree M b : ℤ)) := by
    funext b
    dsimp [e, g]
    have hd := rightDegree_eraseLeft M u b
    exact_mod_cast hd.symm
  have hares : 2 ≤ leftDegree (eraseLeft M u) a := by rwa [leftDegree_eraseLeft_of_ne M ha]
  obtain ⟨b, c, hbc, hb, hc⟩ := exists_two_right_neighbors (eraseLeft M u) a hares
  have hgb : 0 < g b := by dsimp [g]; exact_mod_cast rightDegree_pos_of_mem _ hb
  have hgc : 0 < g c := by dsimp [g]; exact_mod_cast rightDegree_pos_of_mem _ hc
  have hp := pairExcess_unit_residual_two_supports univ e g h he (fun _ _ ↦ Nat.cast_nonneg _)
    hgs b c (mem_univ _) (mem_univ _) hbc hgb hgc
  rwa [hz] at hp

lemma missing_dominant_edge_pair_bound (M : Finset (A × B)) (u : A) (k : ℤ)
    (hk : 3 ≤ k) (hu : (leftDegree M u : ℤ) = k) (hD : (M.card : ℤ) = 2 * k - 2) :
    pairExcess univ (fun a ↦ (leftDegree M a : ℤ)) (k + 1) +
      pairExcess univ (fun b ↦ (rightDegree M b : ℤ)) (k - 1) ≤ k - 1 := by
  have hDeq : (M.card : ℤ) = k + (k - 2) := by omega
  by_cases hsmall : ∀ a, a ≠ u → (leftDegree M a : ℤ) ≤ 1
  · have hz : pairExcess univ (fun a ↦ (leftDegree M a : ℤ)) (k + 1) = 0 := by
      apply pairExcess_eq_zero_of_pair_le
      intro a ha b hb hab
      by_cases hau : a = u
      · have hbu : b ≠ u := by intro h; exact hab (hau.trans h.symm)
        have := hsmall b hbu
        rw [hau, hu]
        omega
      · by_cases hbu : b = u
        · have := hsmall a hau
          rw [hbu, hu]
          omega
        · have := hsmall a hau
          have := hsmall b hbu
          omega
    have hp := missing_right_pairExcess_residual M u k (k - 2) (by omega) (by omega) hu hDeq
    have heq : k - 2 + 1 = k - 1 := by ring
    rw [heq] at hp
    rwa [hz, zero_add]
  · push Not at hsmall
    obtain ⟨a, ha, hbig⟩ := hsmall
    have hsa := missing_left_sum_erase M u k (k - 2) hu hDeq
    have hpa := pairExcess_above_hub_le univ (fun a ↦ (leftDegree M a : ℤ)) k (k - 2)
      u (mem_univ _) hu (fun _ _ ↦ Nat.cast_nonneg _) hsa (by omega) (by omega)
    have hpb := missing_right_pairExcess_two_supports M u a k (k - 2) hu hDeq ha (by omega)
    have heq : k - 2 + 1 = k - 1 := by ring
    rw [heq] at hpb
    omega

end

end

/-! ### Upstream module `ErdosProblems/Erdos1010/AsymmetricPairs.lean` -/

section
/-! # Asymmetric pair rigidity at twice the maximum missing degree -/

open _root_.Finset

section

open Bipartite

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

omit [Fintype A] [Fintype B] in
lemma asymmetric_pair_rigidity (M : Finset (A × B)) (k : ℤ) (U : Finset A) (Z : Finset B)
    (hU : U.card = 2) (hZ : Z.card = 2) (hD : (M.card : ℤ) = 2 * k)
    (hUp : k + 2 < ∑ a ∈ U, (leftDegree M a : ℤ))
    (hZp : k < ∑ b ∈ Z, (rightDegree M b : ℤ)) :
    (∑ a ∈ U, (leftDegree M a : ℤ)) = k + 3 ∧
    (∑ b ∈ Z, (rightDegree M b : ℤ)) = k + 1 ∧
    (∀ e ∈ M, e.1 ∈ U ∨ e.2 ∈ Z) := by
  have hn := degree_sums_le_card_add_product M U Z
  rw [hU, hZ] at hn
  have hi : (∑ a ∈ U, (leftDegree M a : ℤ)) + (∑ b ∈ Z, (rightDegree M b : ℤ)) ≤ M.card + 4 := by
    exact_mod_cast hn
  have hleft : (∑ a ∈ U, (leftDegree M a : ℤ)) = k + 3 := by omega
  have hright : (∑ b ∈ Z, (rightDegree M b : ℤ)) = k + 1 := by omega
  refine ⟨hleft, hright, degree_sums_equality_cover M U Z ?_⟩
  have heq : (∑ a ∈ U, (leftDegree M a : ℤ)) + (∑ b ∈ Z, (rightDegree M b : ℤ)) =
      (M.card : ℤ) + (U.card : ℤ) * Z.card := by rw [hU, hZ]; norm_num; omega
  exact_mod_cast heq

omit [Fintype A] [Fintype B] in
lemma asymmetric_left_pair_unique [Finite B] (M : Finset (A × B)) (k : ℤ)
    (U : Finset A) (Z : Finset B)
    (hU : U.card = 2) (hZ : Z.card = 2) (hD : (M.card : ℤ) = 2 * k)
    (hA : ∀ a, (leftDegree M a : ℤ) ≤ k)
    (hUp : k + 2 < ∑ a ∈ U, (leftDegree M a : ℤ))
    (hZp : k < ∑ b ∈ Z, (rightDegree M b : ℤ)) :
    ∀ P : Finset A, P.card = 2 → k + 2 < ∑ a ∈ P, (leftDegree M a : ℤ) → P = U := by
  have hrig := asymmetric_pair_rigidity M k U Z hU hZ hD hUp hZp
  obtain ⟨u, v, huv, hUeq⟩ := card_eq_two.mp hU
  have hsum := hrig.1
  rw [hUeq, sum_pair huv] at hsum
  have hdu : 3 ≤ leftDegree M u := by have := hA v; omega
  have hdv : 3 ≤ leftDegree M v := by have := hA u; omega
  obtain ⟨b, hub, hbZ⟩ := exists_right_neighbor_outside M u Z (by omega)
  obtain ⟨c, hvc, hcZ⟩ := exists_right_neighbor_outside M v Z (by omega)
  intro P hP hPp
  have hcover := (asymmetric_pair_rigidity M k P Z hP hZ hD hPp hZp).2.2
  have huP : u ∈ P := (hcover (u, b) hub).resolve_right hbZ
  have hvP : v ∈ P := (hcover (v, c) hvc).resolve_right hcZ
  have hsub : U ⊆ P := by rw [hUeq]; simp [insert_subset_iff, huP, hvP]
  exact (eq_of_subset_of_card_le hsub (by omega)).symm

lemma asymmetric_pair_bound_large (M : Finset (A × B)) (k : ℤ) (hk : 4 ≤ k)
    (hD : (M.card : ℤ) = 2 * k) (hA : ∀ a, (leftDegree M a : ℤ) ≤ k)
    (hB : ∀ b, (rightDegree M b : ℤ) ≤ k) :
    pairExcess univ (fun a ↦ (leftDegree M a : ℤ)) (k + 2) +
      pairExcess univ (fun b ↦ (rightDegree M b : ℤ)) k ≤ k := by
  have hpa := pairExcess_le univ (fun a ↦ (leftDegree M a : ℤ)) k (by omega)
    (fun a _ ↦ ⟨Nat.cast_nonneg _, hA a⟩) (by rw [missing_left_sum, hD])
  have hpb := pairExcess_le univ (fun b ↦ (rightDegree M b : ℤ)) k (by omega)
    (fun b _ ↦ ⟨Nat.cast_nonneg _, hB b⟩) (by rw [missing_right_sum, hD])
  have hmono := pairExcess_threshold_antitone univ (fun a ↦ (leftDegree M a : ℤ))
    (show k ≤ k + 2 by omega)
  by_cases hzA : pairExcess univ (fun a ↦ (leftDegree M a : ℤ)) (k + 2) = 0
  · rw [hzA, zero_add]
    exact hpb
  by_cases hzB : pairExcess univ (fun b ↦ (rightDegree M b : ℤ)) k = 0
  · rw [hzB, add_zero]
    exact hmono.trans hpa
  obtain ⟨U, hUm, hUp⟩ :=
    exists_positive_pair_of_ne_zero univ (fun a ↦ (leftDegree M a : ℤ)) (k + 2) hzA
  obtain ⟨Z, hZm, hZp⟩ := exists_positive_pair_of_ne_zero univ (fun b ↦ (rightDegree M b : ℤ)) k hzB
  have hU := (mem_powersetCard.mp hUm).2
  have hZ := (mem_powersetCard.mp hZm).2
  have hrig := asymmetric_pair_rigidity M k U Z hU hZ hD hUp hZp
  have hPA : pairExcess univ (fun a ↦ (leftDegree M a : ℤ)) (k + 2) = 1 := by
    apply pairExcess_eq_one_of_unique univ _ (k + 2) U hUm (by linarith [hrig.1])
    intro P hPm hPp
    exact asymmetric_left_pair_unique M k U Z hU hZ hD hA hUp hZp P
      (mem_powersetCard.mp hPm).2 hPp
  have hlt : (∑ a ∈ U, leftDegree M a) < M.card := by
    have hsum : ((∑ a ∈ U, leftDegree M a : ℕ) : ℤ) = k + 3 := by simpa using hrig.1
    exact_mod_cast (show ((∑ a ∈ U, leftDegree M a : ℕ) : ℤ) < M.card by omega)
  obtain ⟨⟨a, w⟩, haw, haU⟩ := exists_edge_left_outside M U hlt
  have hBstrict : ∀ b, (rightDegree M b : ℤ) ≤ k - 1 := by
    intro b
    have hn := degree_sums_le_card_add_product M U {b}
    simp only [sum_singleton, card_singleton, mul_one, hU] at hn
    have hi : (∑ a ∈ U, (leftDegree M a : ℤ)) + rightDegree M b ≤ M.card + 2 := by exact_mod_cast hn
    have := hrig.1
    omega
  have hstar : ∀ b ∈ (univ : Finset B).erase w, ∀ c ∈ (univ : Finset B).erase w,
      b ≠ c → (rightDegree M b : ℤ) + rightDegree M c ≤ k := by
    intro b hb c hc hbc
    by_contra! hp
    have hPp : k < ∑ z ∈ ({b, c} : Finset B), (rightDegree M z : ℤ) := by rwa [sum_pair hbc]
    have hcover := (asymmetric_pair_rigidity M k U {b, c} hU (card_pair hbc) hD hUp hPp).2.2
    have hw : w ∈ ({b, c} : Finset B) := (hcover (a, w) haw).resolve_left haU
    rcases mem_insert.mp hw with h | h
    · exact (ne_of_mem_erase hb) h.symm
    · exact (ne_of_mem_erase hc) (mem_singleton.mp h).symm
  have hPB := pairExcess_star_le_center univ (fun b ↦ (rightDegree M b : ℤ)) k w (mem_univ _)
    (fun b _ ↦ ⟨Nat.cast_nonneg _, hB b⟩) (by rw [missing_right_sum, hD]) hstar
  rw [hPA]
  have := hBstrict w
  omega

lemma asymmetric_pair_bound_small (M : Finset (A × B)) (k : ℤ) (hk : 0 ≤ k) (hk2 : k ≤ 2)
    (hD : (M.card : ℤ) = 2 * k) (hA : ∀ a, (leftDegree M a : ℤ) ≤ k)
    (hB : ∀ b, (rightDegree M b : ℤ) ≤ k) :
    pairExcess univ (fun a ↦ (leftDegree M a : ℤ)) (k + 2) +
      pairExcess univ (fun b ↦ (rightDegree M b : ℤ)) k ≤ k := by
  have hz : pairExcess univ (fun a ↦ (leftDegree M a : ℤ)) (k + 2) = 0 := by
    apply pairExcess_eq_zero_of_pair_le
    intro a ha b hb hab
    have := hA a
    have := hA b
    omega
  rw [hz, zero_add]
  exact pairExcess_le univ (fun b ↦ (rightDegree M b : ℤ)) k hk
    (fun b _ ↦ ⟨Nat.cast_nonneg _, hB b⟩) (by rw [missing_right_sum, hD])

/-- A coarse alternate-baseline estimate handles the whole maximum-degree-three
exception without classifying its precise bipartite graph. -/
lemma asymmetric_three_coarse (M : Finset (A × B)) (hD : (M.card : ℤ) = 6)
    (hA : ∀ a, (leftDegree M a : ℤ) ≤ 3)
    (hpos : pairExcess univ (fun a ↦ (leftDegree M a : ℤ)) 5 ≠ 0) :
    pairExcess univ (fun a ↦ (leftDegree M a : ℤ)) 4 +
      pairExcess univ (fun b ↦ (rightDegree M b : ℤ)) 2 ≤ 9 := by
  obtain ⟨U, hUm, hUp⟩ := exists_positive_pair_of_ne_zero univ (fun a ↦ (leftDegree M a : ℤ)) 5 hpos
  have hU := (mem_powersetCard.mp hUm).2
  have hUsum_le : (∑ a ∈ U, (leftDegree M a : ℤ)) ≤ 6 := by
    calc
      _ ≤ ∑ _a ∈ U, (3 : ℤ) := sum_le_sum fun a _ ↦ hA a
      _ = 6 := by simp [hU]
  have hUsum : (∑ a ∈ U, (leftDegree M a : ℤ)) = 6 := by omega
  have hzero : ∀ a, a ∉ U → leftDegree M a = 0 := by
    intro a ha
    have hs := sum_le_sum_of_subset_of_nonneg (subset_univ (insert a U))
      (fun b _ _ ↦ Nat.cast_nonneg (α := ℤ) (leftDegree M b))
    rw [sum_insert ha, hUsum, missing_left_sum, hD] at hs
    omega
  have hB2 : ∀ b, (rightDegree M b : ℤ) ≤ 2 := by
    intro b
    have hn := degree_sums_le_card_add_product M U {b}
    simp only [sum_singleton, card_singleton, mul_one, hU] at hn
    have hi : (∑ a ∈ U, (leftDegree M a : ℤ)) + rightDegree M b ≤ M.card + 2 := by exact_mod_cast hn
    omega
  have hPA : pairExcess univ (fun a ↦ (leftDegree M a : ℤ)) 4 = 2 := by
    rw [pairExcess_restrict univ U _ 4 (subset_univ _) (by
      intro a ha b hb haU
      rw [hzero a haU, Nat.cast_zero, zero_add]
      exact (hA b).trans (by omega))]
    unfold pairExcess
    rw [← hU, powersetCard_self, sum_singleton, hUsum]
    norm_num
  have hPB := pairExcess_quadratic_bound univ (fun b ↦ (rightDegree M b : ℤ)) 2
    (fun b _ ↦ ⟨Nat.cast_nonneg _, hB2 b⟩)
  rw [missing_right_sum, hD] at hPB
  have hsq : (6 : ℤ) ≤ ∑ b, (rightDegree M b : ℤ) ^ 2 := by
    have hsum : (∑ b, (rightDegree M b : ℤ)) ≤ ∑ b, (rightDegree M b : ℤ) ^ 2 :=
      sum_le_sum fun b _ ↦ Int.le_self_sq _
    rwa [missing_right_sum, hD] at hsum
  rw [hPA]
  omega

end

end

/-! ### Upstream module `ErdosProblems/Erdos1010/ImbalanceOne.lean` -/

section
/-! # The imbalance-one charge cases -/

open _root_.Finset

section

open Bipartite

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

lemma unbalancedCharge_one_le_pairs (HA : SimpleGraph A) (HB : SimpleGraph B)
    [DecidableRel HA.Adj] [DecidableRel HB.Adj] (M : Finset (A × B)) (k : ℤ) :
    unbalancedCharge HA HB M 1 ≤ k * (HA.edgeFinset.card + (HB.edgeFinset.card : ℤ)) +
      pairExcess univ (fun a ↦ (leftDegree M a : ℤ)) (k + 1) +
      pairExcess univ (fun b ↦ (rightDegree M b : ℤ)) (k - 1) := by
  have hA := graph_weighted_degree_le HA (fun a ↦ (leftDegree M a : ℤ)) (k + 1)
  have hB := graph_weighted_degree_le HB (fun b ↦ (rightDegree M b : ℤ)) (k - 1)
  unfold unbalancedCharge cutCharge
  nlinarith

lemma charge_s1_large (HA : SimpleGraph A) (HB : SimpleGraph B)
    [DecidableRel HA.Adj] [DecidableRel HB.Adj] (M : Finset (A × B)) (r k : ℤ)
    (hk : 1 ≤ k) (hD : 2 * k + 2 ≤ M.card) (hr : (M.card : ℤ) + 3 ≤ r)
    (hq : HA.edgeFinset.card + (HB.edgeFinset.card : ℤ) ≤ r + M.card)
    (hA : ∀ a, (leftDegree M a : ℤ) ≤ k) (hB : ∀ b, (rightDegree M b : ℤ) ≤ k) :
    unbalancedCharge HA HB M 1 ≤ r * (M.card + 1) := by
  have hc := cutCharge_quadratic HA HB M k (by omega) hA hB
  have hw := mul_le_mul_of_nonneg_left (unbalancedCharge_le_add HA HB M 1 (by omega))
    (show 0 ≤ k by omega)
  apply ChargeArithmetic.unbalanced_large_s1 hk hD hr hq
  nlinarith only [hc, hw]

lemma charge_s1_near_large (HA : SimpleGraph A) (HB : SimpleGraph B)
    [DecidableRel HA.Adj] [DecidableRel HB.Adj] (M : Finset (A × B)) (r k : ℤ)
    (hk : 1 ≤ k) (hD : (M.card : ℤ) = 2 * k + 1) (hr : (M.card : ℤ) + 3 ≤ r)
    (hq : HA.edgeFinset.card + (HB.edgeFinset.card : ℤ) ≤ r + M.card)
    (hA : ∀ a, (leftDegree M a : ℤ) ≤ k) (hB : ∀ b, (rightDegree M b : ℤ) ≤ k) :
    unbalancedCharge HA HB M 1 ≤ r * (M.card + 1) := by
  have hc := cutCharge_pair_bound HA HB M k 1 (by omega) (by omega) le_rfl hA hB (by omega)
  have hw := unbalancedCharge_le_add HA HB M 1 (by omega)
  have heq : (M.card : ℤ) + 1 = 2 * k + 2 := by omega
  rw [heq]
  apply ChargeArithmetic.unbalanced_near_large_s1 hk (by omega)
    (by linarith : HA.edgeFinset.card + (HB.edgeFinset.card : ℤ) ≤ r + 2 * k + 1)
  nlinarith only [hc, hw]

lemma charge_s1_gap_left (HA : SimpleGraph A) (HB : SimpleGraph B)
    [DecidableRel HA.Adj] [DecidableRel HB.Adj] (M : Finset (A × B)) (u : A) (r k : ℤ)
    (hk : 2 ≤ k) (hu : (leftDegree M u : ℤ) = k) (hD : (M.card : ℤ) = 2 * k - 1)
    (hr : (M.card : ℤ) + 3 ≤ r)
    (hq : HA.edgeFinset.card + (HB.edgeFinset.card : ℤ) ≤ r + M.card)
    (hB : ∀ b, (rightDegree M b : ℤ) ≤ k - 1) :
    unbalancedCharge HA HB M 1 ≤ r * (M.card + 1) := by
  have hsum := missing_left_sum_erase M u k (k - 1) hu (by omega)
  have hpa := pairExcess_above_hub_le univ (fun a ↦ (leftDegree M a : ℤ)) k (k - 1) u
    (mem_univ _) hu (fun _ _ ↦ Nat.cast_nonneg _) hsum (by omega) (by omega)
  have hpb := pairExcess_le_add_two univ (fun b ↦ (rightDegree M b : ℤ)) (k - 1)
    (by omega) (fun b _ ↦ ⟨Nat.cast_nonneg _, hB b⟩) (by rw [missing_right_sum, hD]; omega)
  have hw := unbalancedCharge_one_le_pairs HA HB M k
  have heq : (M.card : ℤ) + 1 = 2 * k := by omega
  rw [heq]
  apply ChargeArithmetic.unbalanced_gap_left_s1 (by omega) (by omega)
    (by linarith : HA.edgeFinset.card + (HB.edgeFinset.card : ℤ) ≤ r + 2 * k - 1)
  linarith

lemma charge_s1_gap_right (HA : SimpleGraph A) (HB : SimpleGraph B)
    [DecidableRel HA.Adj] [DecidableRel HB.Adj] (M : Finset (A × B)) (v : B) (r k : ℤ)
    (hk : 2 ≤ k) (hv : (rightDegree M v : ℤ) = k) (hD : (M.card : ℤ) = 2 * k - 1)
    (hr : (M.card : ℤ) + 3 ≤ r)
    (hq : HA.edgeFinset.card + (HB.edgeFinset.card : ℤ) ≤ r + M.card)
    (hA : ∀ a, (leftDegree M a : ℤ) ≤ k) (hcap : (HB.degree v : ℤ) + k ≤ r - 2) :
    unbalancedCharge HA HB M 1 ≤ r * (M.card + 1) := by
  have hpa := pairExcess_le univ (fun a ↦ (leftDegree M a : ℤ)) k
    (by omega) (fun a _ ↦ ⟨Nat.cast_nonneg _, hA a⟩) (by rw [missing_left_sum, hD]; omega)
  have hmono := pairExcess_threshold_antitone univ (fun a ↦ (leftDegree M a : ℤ))
    (show k ≤ k + 1 by omega)
  have hca := graph_weighted_degree_le HA (fun a ↦ (leftDegree M a : ℤ)) (k + 1)
  have hsum := missing_right_sum_erase M v k (k - 1) hv (by omega)
  have hcb := graph_weighted_degree_hub_sum_le HB (fun b ↦ (rightDegree M b : ℤ))
    k (k - 1) (k - 1) v hv (fun _ _ ↦ Nat.cast_nonneg _) hsum le_rfl
  have heq : (M.card : ℤ) + 1 = 2 * k := by omega
  rw [heq]
  apply ChargeArithmetic.unbalanced_gap_right_s1 hk (by omega)
    (by linarith : HA.edgeFinset.card + (HB.edgeFinset.card : ℤ) ≤ r + 2 * k - 1)
    (show (HB.degree v : ℤ) ≤ r - k - 2 by omega)
  unfold unbalancedCharge cutCharge
  nlinarith

lemma charge_s1_dominant_left (HA : SimpleGraph A) (HB : SimpleGraph B)
    [DecidableRel HA.Adj] [DecidableRel HB.Adj] (M : Finset (A × B)) (u : A) (r k h : ℤ)
    (hh : 1 ≤ h) (hhk : h + 3 ≤ k) (hu : (leftDegree M u : ℤ) = k)
    (hD : (M.card : ℤ) = k + h) (hr : (M.card : ℤ) + 3 ≤ r)
    (hq : HA.edgeFinset.card + (HB.edgeFinset.card : ℤ) ≤ r + M.card)
    (hcap : (HA.degree u : ℤ) + k ≤ r + 1) :
    unbalancedCharge HA HB M 1 ≤ r * (M.card + 1) := by
  have hc := cutCharge_dominant_bound HA HB M u k h (by omega) hh hu hD
  have hp : (HA.degree u : ℤ) ≤ HA.edgeFinset.card := by
    exact_mod_cast HA.degree_le_card_edgeFinset u
  rw [hD]
  apply ChargeArithmetic.unbalanced_dominant_left_s1 hh hhk (by omega)
    (by linarith : HA.edgeFinset.card + (HB.edgeFinset.card : ℤ) ≤ r + k + h)
    (show (HA.degree u : ℤ) ≤ r + 1 - k by omega)
  unfold unbalancedCharge
  nlinarith only [hc, hp]

lemma charge_s1_dominant_right (HA : SimpleGraph A) (HB : SimpleGraph B)
    [DecidableRel HA.Adj] [DecidableRel HB.Adj] (M : Finset (A × B)) (v : B) (r k h : ℤ)
    (hh : 1 ≤ h) (hhk : h + 2 ≤ k) (hv : (rightDegree M v : ℤ) = k)
    (hD : (M.card : ℤ) = k + h) (hr : (M.card : ℤ) + 3 ≤ r)
    (hq : HA.edgeFinset.card + (HB.edgeFinset.card : ℤ) ≤ r + M.card)
    (hcap : (HB.degree v : ℤ) + k ≤ r - 2) :
    unbalancedCharge HA HB M 1 ≤ r * (M.card + 1) := by
  have hv' : (leftDegree (transpose M) v : ℤ) = k := by simpa [leftDegree_transpose] using hv
  have hpa :=
    missing_right_pairExcess_zero (transpose M) v k h hv' (by simpa [card_transpose] using hD)
  simp only [rightDegree_transpose] at hpa
  have hca := graph_weighted_degree_le HA (fun a ↦ (leftDegree M a : ℤ)) (h + 2)
  rw [hpa] at hca
  have hsum := missing_right_sum_erase M v k h hv hD
  have hcb := graph_weighted_degree_hub_sum_le HB (fun b ↦ (rightDegree M b : ℤ))
    k h h v hv (fun _ _ ↦ Nat.cast_nonneg _) hsum le_rfl
  rw [hD]
  apply ChargeArithmetic.unbalanced_dominant_right_s1 hh hhk (by omega)
    (by linarith : HA.edgeFinset.card + (HB.edgeFinset.card : ℤ) ≤ r + k + h)
    (show (HB.degree v : ℤ) ≤ r - k - 2 by omega)
  unfold unbalancedCharge cutCharge
  nlinarith

lemma charge_s1_dominant_edge (HA : SimpleGraph A) (HB : SimpleGraph B)
    [DecidableRel HA.Adj] [DecidableRel HB.Adj] (M : Finset (A × B)) (u : A) (r k : ℤ)
    (hk : 3 ≤ k) (hu : (leftDegree M u : ℤ) = k) (hD : (M.card : ℤ) = 2 * k - 2)
    (hr : (M.card : ℤ) + 3 ≤ r)
    (hq : HA.edgeFinset.card + (HB.edgeFinset.card : ℤ) ≤ r + M.card) :
    unbalancedCharge HA HB M 1 ≤ r * (M.card + 1) := by
  have hp := missing_dominant_edge_pair_bound M u k hk hu hD
  have hw := unbalancedCharge_one_le_pairs HA HB M k
  have heq : (M.card : ℤ) + 1 = 2 * k - 1 := by omega
  rw [heq]
  apply ChargeArithmetic.unbalanced_dominant_edge_s1 (by omega) (by omega)
    (by linarith : HA.edgeFinset.card + (HB.edgeFinset.card : ℤ) ≤ r + 2 * k - 2)
  linarith

lemma charge_s1_double (HA : SimpleGraph A) (HB : SimpleGraph B)
    [DecidableRel HA.Adj] [DecidableRel HB.Adj] (M : Finset (A × B)) (u : A) (v : B) (r k : ℤ)
    (hk : 2 ≤ k) (hu : (leftDegree M u : ℤ) = k) (hv : (rightDegree M v : ℤ) = k)
    (hD : (M.card : ℤ) = 2 * k - 1) (hr : (M.card : ℤ) + 3 ≤ r)
    (hq : HA.edgeFinset.card + (HB.edgeFinset.card : ℤ) ≤ r + M.card)
    (hcapA : (HA.degree u : ℤ) + k ≤ r + 1) (hcapB : (HB.degree v : ℤ) + k ≤ r - 2) :
    unbalancedCharge HA HB M 1 ≤ r * (M.card + 1) := by
  have hp : (HA.degree u : ℤ) ≤ HA.edgeFinset.card := by
    exact_mod_cast HA.degree_le_card_edgeFinset u
  have hx0 : (0 : ℤ) ≤ HA.edgeFinset.card := Nat.cast_nonneg _
  have heq : (M.card : ℤ) + 1 = 2 * k := by omega
  rw [heq]
  by_cases hk2 : k = 2
  · have hc := cutCharge_double_two_bound HA HB M u v (hu.trans hk2) (hv.trans hk2) (by omega)
    unfold unbalancedCharge
    nlinarith
  by_cases hk3 : k = 3
  · have hc := cutCharge_double_bound HA HB M u v k hu hv hD
    rw [hk3] at hc ⊢
    norm_num at hc ⊢
    unfold unbalancedCharge
    nlinarith
  · have hc := cutCharge_double_bound HA HB M u v k hu hv hD
    apply ChargeArithmetic.unbalanced_double_s1 (by omega) (by omega)
      (by linarith : HA.edgeFinset.card + (HB.edgeFinset.card : ℤ) ≤ r + 2 * k - 1)
      (show (HA.degree u : ℤ) ≤ r + 1 - k by omega)
      (show (HB.degree v : ℤ) ≤ r - k - 2 by omega)
    unfold unbalancedCharge
    nlinarith only [hc, hp]

lemma charge_s1_equal (HA : SimpleGraph A) (HB : SimpleGraph B)
    [DecidableRel HA.Adj] [DecidableRel HB.Adj] (M : Finset (A × B)) (r k : ℤ)
    (hk : 1 ≤ k) (hD : (M.card : ℤ) = 2 * k) (hr : (M.card : ℤ) + 3 ≤ r)
    (hq : HA.edgeFinset.card + (HB.edgeFinset.card : ℤ) ≤ r + M.card)
    (hA : ∀ a, (leftDegree M a : ℤ) ≤ k) (hB : ∀ b, (rightDegree M b : ℤ) ≤ k) :
    unbalancedCharge HA HB M 1 ≤ r * (M.card + 1) := by
  by_cases hk3 : k = 3
  · have hD6 : (M.card : ℤ) = 6 := by omega
    by_cases hz : pairExcess univ (fun a ↦ (leftDegree M a : ℤ)) 5 = 0
    · have hp := pairExcess_le univ (fun b ↦ (rightDegree M b : ℤ)) 3 (by omega)
        (fun b _ ↦ ⟨Nat.cast_nonneg _, by have := hB b; omega⟩)
        (by rw [missing_right_sum, hD6]; omega)
      have hw := unbalancedCharge_one_le_pairs HA HB M 4
      norm_num at hw
      rw [hz] at hw
      rw [hD6]
      norm_num
      apply ChargeArithmetic.unbalanced_equal_s1 (k := 3) (by omega) (by omega)
        (by linarith : HA.edgeFinset.card + (HB.edgeFinset.card : ℤ) ≤ r + 6)
      linarith
    · have hp := asymmetric_three_coarse M hD6 (fun a ↦ by have := hA a; omega) hz
      have hw := unbalancedCharge_one_le_pairs HA HB M 3
      norm_num at hw
      rw [hD6]
      norm_num
      nlinarith
  · have hp : pairExcess univ (fun a ↦ (leftDegree M a : ℤ)) (k + 2) +
        pairExcess univ (fun b ↦ (rightDegree M b : ℤ)) k ≤ k := by
      by_cases hk4 : 4 ≤ k
      · exact asymmetric_pair_bound_large M k hk4 hD hA hB
      · exact asymmetric_pair_bound_small M k (by omega) (by omega) hD hA hB
    have hw := unbalancedCharge_one_le_pairs HA HB M (k + 1)
    have heqA : k + 1 + 1 = k + 2 := by ring
    have heqB : k + 1 - 1 = k := by ring
    rw [heqA, heqB] at hw
    rw [hD]
    apply ChargeArithmetic.unbalanced_equal_s1 (by omega) (by omega)
      (by linarith : HA.edgeFinset.card + (HB.edgeFinset.card : ℤ) ≤ r + 2 * k)
    linarith

/-- The complete sparse-cut charge theorem at imbalance one. -/
theorem unbalanced_sparse_charge_s1 (HA : SimpleGraph A) (HB : SimpleGraph B)
    [DecidableRel HA.Adj] [DecidableRel HB.Adj] (M : Finset (A × B)) (r : ℤ)
    (hr : (M.card : ℤ) + 3 ≤ r)
    (hq : HA.edgeFinset.card + (HB.edgeFinset.card : ℤ) ≤ r + M.card)
    (hcapA : ∀ a, (HA.degree a : ℤ) + leftDegree M a ≤ r + 1)
    (hcapB : ∀ b, (HB.degree b : ℤ) + rightDegree M b ≤ r - 2) :
    unbalancedCharge HA HB M 1 ≤ r * (M.card + 1) := by
  by_cases hM : M.Nonempty
  · by_cases hstarA : ∃ u, leftDegree M u = M.card
    · obtain ⟨u, hu⟩ := hstarA
      have h := unbalanced_charge_star_left HA HB M u r 1 le_rfl hu
        (by norm_num; exact hr) (by norm_num; exact hq)
        (by simpa [hu] using hcapA u) (fun b ↦ by have := hcapB b; omega)
      simpa using h
    by_cases hstarB : ∃ v, rightDegree M v = M.card
    · obtain ⟨v, hv⟩ := hstarB
      have h := unbalanced_charge_star_right HA HB M v r 1 le_rfl hv
        (by norm_num; exact hr) (by norm_num; exact hq) (by have := hcapB v; omega)
      simpa using h
    obtain ⟨k, hk, hA, hB, hmax⟩ := exists_max_degree M hM
    have hk' : (1 : ℤ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hA' : ∀ a, (leftDegree M a : ℤ) ≤ k := fun a ↦ by exact_mod_cast hA a
    have hB' : ∀ b, (rightDegree M b : ℤ) ≤ k := fun b ↦ by exact_mod_cast hB b
    have hkD : (k : ℤ) < M.card := by
      rcases hmax with ⟨u, hu⟩ | ⟨v, hv⟩
      · have := leftDegree_le_card M u
        have : leftDegree M u ≠ M.card := fun h ↦ hstarA ⟨u, h⟩
        omega
      · have := rightDegree_le_card M v
        have : rightDegree M v ≠ M.card := fun h ↦ hstarB ⟨v, h⟩
        omega
    by_cases hlarge : 2 * (k : ℤ) + 2 ≤ M.card
    · exact charge_s1_large HA HB M r k hk' hlarge hr hq hA' hB'
    by_cases hnear : (M.card : ℤ) = 2 * k + 1
    · exact charge_s1_near_large HA HB M r k hk' hnear hr hq hA' hB'
    by_cases hequal : (M.card : ℤ) = 2 * k
    · exact charge_s1_equal HA HB M r k hk' hequal hr hq hA' hB'
    by_cases hgap : (M.card : ℤ) = 2 * k - 1
    · have hk2 : (2 : ℤ) ≤ k := by omega
      by_cases hu : ∃ u, leftDegree M u = k
      · obtain ⟨u, hu⟩ := hu
        have hu' : (leftDegree M u : ℤ) = k := by exact_mod_cast hu
        by_cases hv : ∃ v, rightDegree M v = k
        · obtain ⟨v, hv⟩ := hv
          have hv' : (rightDegree M v : ℤ) = k := by exact_mod_cast hv
          exact charge_s1_double HA HB M u v r k hk2 hu' hv' hgap hr hq
            (by simpa [hu] using hcapA u) (by simpa [hv] using hcapB v)
        · have hb : ∀ b, (rightDegree M b : ℤ) ≤ k - 1 := by
            intro b
            have := hB b
            have : rightDegree M b ≠ k := fun h ↦ hv ⟨b, h⟩
            omega
          exact charge_s1_gap_left HA HB M u r k hk2 hu' hgap hr hq hb
      · obtain ⟨v, hv⟩ := hmax.resolve_left hu
        exact charge_s1_gap_right HA HB M v r k hk2 (by exact_mod_cast hv) hgap hr hq hA'
          (by simpa [hv] using hcapB v)
    · let h : ℤ := M.card - k
      have hh : 1 ≤ h := by dsimp [h]; omega
      have hhk : h + 2 ≤ k := by dsimp [h]; omega
      have hD : (M.card : ℤ) = k + h := by dsimp [h]; ring
      by_cases hu : ∃ u, leftDegree M u = k
      · obtain ⟨u, hu⟩ := hu
        have hu' : (leftDegree M u : ℤ) = k := by exact_mod_cast hu
        by_cases hhk3 : h + 3 ≤ k
        · exact charge_s1_dominant_left HA HB M u r k h hh hhk3 hu' hD hr hq
            (by simpa [hu] using hcapA u)
        · have hD' : (M.card : ℤ) = 2 * k - 2 := by omega
          exact charge_s1_dominant_edge HA HB M u r k (by omega) hu' hD' hr hq
      · obtain ⟨v, hv⟩ := hmax.resolve_left hu
        exact charge_s1_dominant_right HA HB M v r k h hh hhk (by exact_mod_cast hv) hD hr hq
          (by simpa [hv] using hcapB v)
  · have hzero : M = ∅ := not_nonempty_iff_eq_empty.mp hM
    subst M
    simp only [card_empty, Nat.cast_zero, zero_add, add_zero] at hr hq ⊢
    simpa using unbalanced_charge_empty HA HB r 1 le_rfl (by norm_num; exact hr) (by simpa using hq)

/-- The full unbalanced sparse-cut charge inequality for every positive imbalance. -/
theorem unbalanced_sparse_charge (HA : SimpleGraph A) (HB : SimpleGraph B)
    [DecidableRel HA.Adj] [DecidableRel HB.Adj] (M : Finset (A × B)) (r s : ℤ)
    (hs : 1 ≤ s) (hr : (M.card : ℤ) + s ^ 2 + 2 ≤ r)
    (hq : HA.edgeFinset.card + (HB.edgeFinset.card : ℤ) ≤ r + M.card + s ^ 2 - 1)
    (hcapA : ∀ a, (HA.degree a : ℤ) + leftDegree M a ≤ r + s)
    (hcapB : ∀ b, (HB.degree b : ℤ) + rightDegree M b ≤ r - s - 1) :
    unbalancedCharge HA HB M s ≤ r * (M.card + s ^ 2) := by
  by_cases hs1 : s = 1
  · subst s
    norm_num at hr hq ⊢
    exact unbalanced_sparse_charge_s1 HA HB M r hr hq hcapA (fun b ↦ by have := hcapB b; omega)
  · exact unbalanced_sparse_charge_s2 HA HB M r s (by omega) hr hq hcapA hcapB

end

end

/-! ### Upstream module `ErdosProblems/Erdos1010/Even.lean` -/

section
/-! # The exact triangle supersaturation theorem for every even order -/

open _root_.Finset

section

open Bipartite

theorem even_triangles {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r t : ℕ}
    (hn : Fintype.card V = 2 * r) (ht : t < r)
    (hm : G.edgeFinset.card = r ^ 2 + t) : r * t ≤ (G.cliqueFinset 3).card := by
  classical
  by_contra! hT
  have hTz : ((G.cliqueFinset 3).card : ℤ) < (r : ℤ) * t := by exact_mod_cast hT
  have hnz : (Fintype.card V : ℤ) = 2 * r := by exact_mod_cast hn
  have hmz : (G.edgeFinset.card : ℤ) = (r : ℤ) ^ 2 + t := by exact_mod_cast hm
  have htz : (t : ℤ) < r := by exact_mod_cast ht
  have hrpos : (0 : ℤ) < r := by omega
  obtain ⟨S, hmax, hsmall, hmin⟩ := exists_min_imbalance_maximum_cut G
  let s : ℤ := (r : ℤ) - S.card
  let HA := G.induce (S : Set V)
  let HB := G.induce ((Sᶜ : Finset V) : Set V)
  let M := missingCross G S
  let D : ℤ := M.card
  let x : ℤ := HA.edgeFinset.card
  let y : ℤ := HB.edgeFinset.card
  let C : ℤ := cutCharge HA HB M
  have hpart := card_add_card_compl S
  have hs : 0 ≤ s := by dsimp [s]; omega
  have hAcard : (S.card : ℤ) = r - s := by dsimp [s]; ring
  have hBcard : (Sᶜ.card : ℤ) = r + s := by dsimp [s]; omega
  have hproduct : (cutSize G S : ℤ) + D = ((r : ℤ) - s) * (r + s) := by
    have h : (cutSize G S : ℤ) + (missingCross G S).card = (S.card : ℤ) * Sᶜ.card := by
      exact_mod_cast cutSize_add_missingCross G S
    rw [hAcard, hBcard] at h
    exact h
  have hdefect := maximum_cut_defect_lt G S r t hrpos hnz hmz hmax hTz
  have hR : s ^ 2 + D < t := by nlinarith only [hproduct, hdefect]
  have hrCharge : D + s ^ 2 + 2 ≤ r := by omega
  have hedge : x + y + cutSize G S = (r : ℤ) ^ 2 + t := by
    have h : ((G.induce (S : Set V)).edgeFinset.card : ℤ) +
        (G.induce ((Sᶜ : Finset V) : Set V)).edgeFinset.card + cutSize G S = G.edgeFinset.card := by
      exact_mod_cast cut_induced_edge_partition G S
    rw [hmz] at h
    exact h
  have hsum : x + y = (t : ℤ) + (s ^ 2 + D) := by nlinarith only [hedge, hproduct]
  have hsumMul := congrArg (fun z : ℤ ↦ (r : ℤ) * z) hsum
  have hq : x + y ≤ (r : ℤ) + D + s ^ 2 - 1 := by omega
  have hcross : ((r : ℤ) + s) * x + ((r : ℤ) - s) * y ≤ (G.cliqueFinset 3).card + C := by
    have h := cross_triangle_lower_bound_induced G S
    rw [hAcard, hBcard] at h
    exact h
  have hcapA : ∀ a, (HA.degree a : ℤ) + leftDegree M a ≤ (r : ℤ) + s := by
    intro a
    have h : ((G.induce (S : Set V)).degree a : ℤ) + leftDegree (missingCross G S) a ≤ Sᶜ.card := by
      exact_mod_cast maximum_cut_left_cap G S hmax a
    rw [hBcard] at h
    exact h
  by_cases hs0 : s = 0
  · have hcapB : ∀ b, (HB.degree b : ℤ) + rightDegree M b ≤ (r : ℤ) := by
      intro b
      have h : ((G.induce ((Sᶜ : Finset V) : Set V)).degree b : ℤ) +
          rightDegree (missingCross G S) b ≤ S.card := by
        exact_mod_cast maximum_cut_right_cap G S hmax b
      rw [hAcard, hs0] at h
      simpa using h
    have hc := balanced_sparse_charge HA HB M r (by simpa [hs0] using hrCharge)
      (by simpa [hs0] using hq) (fun a ↦ by simpa [hs0] using hcapA a) hcapB
    change C ≤ (r : ℤ) * D at hc
    rw [hs0] at hcross hsumMul
    nlinarith only [hcross, hsumMul, hc, hTz]
  · have hs1 : 1 ≤ s := by omega
    have hgap : S.card + 2 ≤ Sᶜ.card := by omega
    have hcapB : ∀ b, (HB.degree b : ℤ) + rightDegree M b ≤ (r : ℤ) - s - 1 := by
      intro b
      have h : ((G.induce ((Sᶜ : Finset V) : Set V)).degree b : ℤ) +
          rightDegree (missingCross G S) b < S.card := by
        exact_mod_cast minimum_imbalance_right_cap G S hmax hmin hgap b
      rw [hAcard] at h
      dsimp [HB, M]
      omega
    have hc := unbalanced_sparse_charge HA HB M r s hs1 hrCharge hq hcapA hcapB
    change C + s * (y - x) ≤ (r : ℤ) * (D + s ^ 2) at hc
    nlinarith only [hcross, hsumMul, hc, hTz]

end

end

/-! ### Upstream module `ErdosProblems/Erdos1010/LeafSupports.lean` -/

section
/-! # Two leaves with distinct supports in a sparse graph -/

open _root_.Finset

section

theorem exists_distinct_leaf_supports {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v, 1 ≤ G.degree v) (hedge : G.edgeFinset.card + 2 ≤ Fintype.card V) :
    ∃ u₁ u₂ w₁ w₂, G.degree u₁ = 1 ∧ G.degree u₂ = 1 ∧
      G.Adj u₁ w₁ ∧ G.Adj u₂ w₂ ∧ w₁ ≠ w₂ := by
  classical
  let L := (univ : Finset V).filter fun v ↦ G.degree v = 1
  have hsumL : (∑ v ∈ L, G.degree v) = L.card := by
    calc
      _ = ∑ _v ∈ L, 1 := sum_congr rfl fun v hv ↦ (mem_filter.mp hv).2
      _ = _ := by simp
  have hnonleaf : ∀ v ∈ Lᶜ, 2 ≤ G.degree v := by
    intro v hv
    have hn : G.degree v ≠ 1 := by simpa [L] using (mem_compl.mp hv)
    have := hmin v
    omega
  have hsumLc : 2 * Lᶜ.card ≤ ∑ v ∈ Lᶜ, G.degree v := by
    calc
      _ = ∑ _v ∈ Lᶜ, 2 := by simp [mul_comm]
      _ ≤ _ := sum_le_sum hnonleaf
  have hsum : (∑ v ∈ L, G.degree v) + (∑ v ∈ Lᶜ, G.degree v) = 2 * G.edgeFinset.card := by
    rw [sum_add_sum_compl]
    exact G.sum_degrees_eq_twice_card_edges
  have hcard := card_add_card_compl L
  have hL4 : 4 ≤ L.card := by omega
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < L.card by omega)
  have hdu := (mem_filter.mp hu).2
  obtain ⟨w, huw, hwuniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdu
  by_contra hnone
  have hcommon : ∀ z, G.degree z = 1 → ∀ v, G.Adj z v → v = w := by
    intro z hz v hzv
    by_contra hvw
    exact hnone ⟨u, z, w, v, hdu, hz, huw, hzv, Ne.symm hvw⟩
  have hLN : L ⊆ G.neighborFinset w := by
    intro z hz
    have hdz := (mem_filter.mp hz).2
    obtain ⟨v, hzv, hvuniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdz
    rw [hcommon z hdz v hzv] at hzv
    exact (G.mem_neighborFinset w z).mpr hzv.symm
  have hwL : w ∉ L := by
    intro hw
    exact ((G.mem_neighborFinset w w).mp (hLN hw)).ne rfl
  have hdw : L.card ≤ G.degree w := by
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using card_le_card hLN
  have hwLc : w ∈ Lᶜ := mem_compl.mpr hwL
  have hrest : 2 * (Lᶜ.erase w).card ≤ ∑ v ∈ Lᶜ.erase w, G.degree v := by
    calc
      _ = ∑ _v ∈ Lᶜ.erase w, 2 := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun v hv ↦ hnonleaf v (mem_of_mem_erase hv)
  have hrestsum := sum_erase_add Lᶜ (fun v ↦ G.degree v) hwLc
  have hrestcard := card_erase_of_mem hwLc
  omega

lemma adj_iff_eq_of_degree_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u w : V) (hu : G.degree u = 1) (huw : G.Adj u w)
    (v : V) : G.Adj u v ↔ v = w := by
  obtain ⟨z, huz, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hu
  have hwz := huniq w huw
  constructor
  · intro huv
    exact (huniq v huv).trans hwz.symm
  · rintro rfl
    exact huw

end

end

/-! ### Upstream module `ErdosProblems/Erdos1010/DenseCounting.lean` -/

section
/-! # Finite counting for the dense odd reduction -/

open _root_.Finset

section

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma edges_add_compl_edges (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeFinset.card + Gᶜ.edgeFinset.card = (Fintype.card V).choose 2 := by
  have hd : Disjoint G.edgeFinset Gᶜ.edgeFinset :=
    SimpleGraph.disjoint_edgeFinset.mpr disjoint_compl_right
  have hu : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      by_cases hab : G.Adj a b
      · simp [hab, hab.ne]
      · simp [hab, SimpleGraph.compl_adj]
  rw [← card_union_of_disjoint hd, hu]
  exact SimpleGraph.card_edgeFinset_top_eq_card_choose_two

lemma twice_choose_succ_two (D : ℕ) : 2 * (D + 1).choose 2 = D * (D + 1) := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [show D.succ + 1 = (D + 1).succ by omega, Nat.choose_succ_succ]
    simp only [Nat.choose_one_right]
    nlinarith

lemma choose_add_two (D : ℕ) : (D + 2).choose 2 = (D + 1).choose 2 + D + 1 := by
  rw [show D + 2 = (D + 1).succ by omega, Nat.choose_succ_succ]
  simp [Nat.choose_one_right, add_comm, add_left_comm, add_assoc]

def antiNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  (insert v (G.neighborFinset v))ᶜ

lemma mem_antiNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (v x : V) :
    x ∈ antiNeighbors G v ↔ x ≠ v ∧ ¬G.Adj v x := by
  simp [antiNeighbors]

lemma compl_neighborFinset (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    Gᶜ.neighborFinset v = antiNeighbors G v := by
  ext x
  simp [mem_antiNeighbors, SimpleGraph.compl_adj, ne_comm]

lemma card_antiNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (antiNeighbors G v).card = Fintype.card V - 1 - G.degree v := by
  rw [← compl_neighborFinset, SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.degree_compl]

lemma compl_antiNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (antiNeighbors G v)ᶜ = insert v (G.neighborFinset v) := by simp [antiNeighbors]

omit [DecidableEq V] in
lemma degree_induce_finset_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : (S : Set V)) : (G.induce (S : Set V)).degree v ≤ G.degree v.val := by
  classical
  rw [degree_induce_finset, ← SimpleGraph.card_neighborFinset_eq_degree]
  exact card_le_card inter_subset_left

omit [DecidableEq V] in
lemma saturated_induce_neighbors (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : (S : Set V)) (D : ℕ)
    (hcap : G.degree v.val ≤ D) (hd : (G.induce (S : Set V)).degree v = D) :
    G.degree v.val = D ∧ G.neighborFinset v.val ⊆ S := by
  classical
  have hle := degree_induce_finset_le G S v
  have hdeg : G.degree v.val = D := by omega
  refine ⟨hdeg, ?_⟩
  have heq : G.neighborFinset v.val ∩ S = G.neighborFinset v.val := by
    apply eq_of_subset_of_card_le inter_subset_left
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg, ← degree_induce_finset G S v, hd]
  exact inter_eq_left.mp heq

lemma rightDegree_presentCross (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : ((Sᶜ : Finset V) : Set V)) :
    Bipartite.rightDegree (presentCross G S) v = (G.neighborFinset v.val ∩ S).card := by
  rw [← Bipartite.card_left_neighbors]
  simp only [presentCross, mem_filter, mem_univ, true_and]
  simpa [G.adj_comm] using card_neighbor_filter_subtype G S v.val

lemma sum_external_neighbors (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (∑ v ∈ Sᶜ, (G.neighborFinset v ∩ S).card) = cutSize G S := by
  have h := Bipartite.sum_rightDegree_univ (presentCross G S)
  simp only [rightDegree_presentCross, card_presentCross] at h
  change (∑ v : (Sᶜ : Finset V), (G.neighborFinset v.val ∩ S).card) = cutSize G S at h
  exact
    (Finset.sum_coe_sort (s := Sᶜ) (f := fun v : V ↦ (G.neighborFinset v ∩ S).card)).symm.trans h

lemma selected_external_neighbors_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) (hT : T ⊆ Sᶜ) (D : ℕ) (hcap : ∀ v ∈ S, G.degree v ≤ D) :
    (∑ v ∈ T, (G.neighborFinset v ∩ S).card) + 2 * (internalPairs G S).card ≤ S.card * D := by
  have hcross : (∑ v ∈ T, (G.neighborFinset v ∩ S).card) ≤ cutSize G S := by
    rw [← sum_external_neighbors]
    exact sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ ↦ Nat.zero_le _)
  have hdeg : (∑ v ∈ S, G.degree v) ≤ S.card * D := by
    calc
      _ ≤ ∑ _v ∈ S, D := sum_le_sum hcap
      _ = _ := by simp
  have hcut := cut_degree_sum G S
  have hcutN : cutSize G S + 2 * (internalPairs G S).card = ∑ v ∈ S, G.degree v := by
    exact_mod_cast hcut
  omega

lemma leaf_complement_induce_anti (F : SimpleGraph V) [DecidableRel F.Adj]
    (S : Finset V) (D : ℕ) (hS : S.card = D + 2) (hcap : ∀ v, F.degree v ≤ D)
    (u w : (S : Set V)) (hu : (F.induce (S : Set V))ᶜ.degree u = 1)
    (huw : (F.induce (S : Set V))ᶜ.Adj u w) :
    F.degree u.val = D ∧ antiNeighbors F u.val = Sᶜ ∪ {w.val} := by
  let H := (F.induce (S : Set V))ᶜ
  have hcard : Fintype.card (S : Set V) = D + 2 := by simpa using hS
  have hdegH := SimpleGraph.degree_compl (G := F.induce (S : Set V)) (v := u)
  have hdegF : (F.induce (S : Set V)).degree u = D := by
    have hle := (degree_induce_finset_le F S u).trans (hcap u.val)
    rw [hcard] at hdegH
    omega
  obtain ⟨hdu, hNu⟩ := saturated_induce_neighbors F S u D (hcap u.val) hdegF
  refine ⟨hdu, ?_⟩
  ext x
  by_cases hxS : x ∈ S
  · let z : (S : Set V) := ⟨x, hxS⟩
    have hleaf := adj_iff_eq_of_degree_one H u w hu huw z
    have hiff : (u.val ≠ x ∧ ¬F.Adj u.val x) ↔ x = w.val := by
      simpa [H, z, SimpleGraph.compl_adj, SimpleGraph.induce_adj, Subtype.ext_iff] using hleaf
    simp only [mem_antiNeighbors, mem_union, mem_compl, mem_singleton, hxS,
      not_true_eq_false, false_or]
    simpa [ne_comm] using hiff
  · have hxu : x ≠ u.val := by intro h; exact hxS (h ▸ u.property)
    have hnot : ¬F.Adj u.val x := by
      intro h
      exact hxS (hNu ((F.mem_neighborFinset u.val x).mpr h))
    simp [mem_antiNeighbors, hxu, hnot, hxS]

lemma internalPairs_neighborhood_insert_two (F : SimpleGraph V) [DecidableRel F.Adj]
    (v w : V) (hwv : w ≠ v) (hvw : ¬F.Adj v w) :
    (internalPairs F (insert w (insert v (F.neighborFinset v)))).card =
      (internalPairs F (F.neighborFinset v)).card + F.degree v +
        (F.neighborFinset w ∩ F.neighborFinset v).card := by
  have hvN : v ∉ F.neighborFinset v := by simp
  have hwN : w ∉ insert v (F.neighborFinset v) := by simp [hwv, hvw]
  rw [card_internalPairs_insert F _ w hwN, card_internalPairs_insert F _ v hvN]
  have heq : F.neighborFinset w ∩ insert v (F.neighborFinset v) =
      F.neighborFinset w ∩ F.neighborFinset v := by
    ext x
    simp only [mem_inter, mem_insert, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨hwx, rfl | hvx⟩
      · exact (hvw hwx.symm).elim
      · exact ⟨hwx, hvx⟩
    · exact fun h ↦ ⟨h.1, Or.inr h.2⟩
  rw [heq, inter_self, SimpleGraph.card_neighborFinset_eq_degree]

lemma internalPairs_add_compl (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (internalPairs G S).card + (internalPairs Gᶜ S).card = S.card.choose 2 := by
  have hEdges : ((G.induce (S : Set V))ᶜ).edgeFinset = (Gᶜ.induce (S : Set V)).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        SimpleGraph.compl_adj, SimpleGraph.induce_adj]
      constructor
      · rintro ⟨hne, hnot⟩
        exact ⟨fun h ↦ hne (Subtype.ext h), hnot⟩
      · rintro ⟨hne, hnot⟩
        exact ⟨fun h ↦ hne (congrArg Subtype.val h), hnot⟩
  have h := edges_add_compl_edges (G.induce (S : Set V))
  rw [hEdges] at h
  have hcard : Fintype.card (S : Set V) = S.card := Fintype.card_coe S
  rw [hcard] at h
  rw [card_internalPairs, card_internalPairs]
  exact h

end

end

/-! ### Upstream module `ErdosProblems/Erdos1010/SparseAntineighborhood.lean` -/

section
/-! # A maximum-degree vertex with a sparse open antineighborhood -/

open _root_.Finset

section

theorem exists_sparse_antineighborhood {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (D : ℕ)
    (hn : Fintype.card V = 2 * D + 3) (hcap : ∀ x, F.degree x ≤ D)
    (v : V) (hv : F.degree v = D) :
    ∃ u, F.degree u = D ∧ (internalPairs F (antiNeighbors F u)).card ≤ (D + 1).choose 2 := by
  classical
  let A := F.neighborFinset v
  let B := antiNeighbors F v
  have hAcard : A.card = D := by simpa [A] using hv
  have hBcard : B.card = D + 2 := by rw [card_antiNeighbors, hn, hv]; omega
  by_cases hBsmall : (internalPairs F B).card ≤ (D + 1).choose 2
  · exact ⟨v, hv, hBsmall⟩
  let H := (F.induce (B : Set V))ᶜ
  have hBtype : Fintype.card (B : Set V) = D + 2 := by simpa using hBcard
  have hHmin : ∀ u, 1 ≤ H.degree u := by
    intro u
    have hle := (degree_induce_finset_le F B u).trans (hcap u.val)
    dsimp [H]
    rw [SimpleGraph.degree_compl]
    simp only [Fintype.card_coe, hBcard]
    omega
  have hHedge : H.edgeFinset.card + 2 ≤ Fintype.card (B : Set V) := by
    have hc := edges_add_compl_edges (F.induce (B : Set V))
    rw [hBtype, ← card_internalPairs, choose_add_two] at hc
    dsimp [H]
    simp only [Fintype.card_coe, hBcard]
    omega
  obtain ⟨u₁, u₂, w₁, w₂, hu₁, hu₂, hu₁w₁, hu₂w₂, hwne⟩ :=
    exists_distinct_leaf_supports H hHmin hHedge
  have hwne' : w₁.val ≠ w₂.val := fun h ↦ hwne (Subtype.ext h)
  have hw₁ : w₁.val ≠ v ∧ ¬F.Adj v w₁.val := (mem_antiNeighbors F v w₁.val).mp w₁.property
  have hw₂ : w₂.val ≠ v ∧ ¬F.Adj v w₂.val := (mem_antiNeighbors F v w₂.val).mp w₂.property
  have hu₁data := leaf_complement_induce_anti F B D hBcard hcap u₁ w₁ hu₁ hu₁w₁
  have hu₂data := leaf_complement_induce_anti F B D hBcard hcap u₂ w₂ hu₂ hu₂w₂
  have ha₁ : antiNeighbors F u₁.val = insert w₁.val (insert v A) := by
    rw [hu₁data.2]
    change (antiNeighbors F v)ᶜ ∪ {w₁.val} = insert w₁.val (insert v A)
    rw [compl_antiNeighbors, union_singleton]
  have ha₂ : antiNeighbors F u₂.val = insert w₂.val (insert v A) := by
    rw [hu₂data.2]
    change (antiNeighbors F v)ᶜ ∪ {w₂.val} = insert w₂.val (insert v A)
    rw [compl_antiNeighbors, union_singleton]
  have he₁ : (internalPairs F (antiNeighbors F u₁.val)).card =
      (internalPairs F A).card + D + (F.neighborFinset w₁.val ∩ A).card := by
    rw [ha₁]
    simpa [A, hv] using internalPairs_neighborhood_insert_two F v w₁.val hw₁.1 hw₁.2
  have he₂ : (internalPairs F (antiNeighbors F u₂.val)).card =
      (internalPairs F A).card + D + (F.neighborFinset w₂.val ∩ A).card := by
    rw [ha₂]
    simpa [A, hv] using internalPairs_neighborhood_insert_two F v w₂.val hw₂.1 hw₂.2
  have hT : ({v, w₁.val, w₂.val} : Finset V) ⊆ Aᶜ := by
    simp [insert_subset_iff, A, hw₁.2, hw₂.2]
  have hsel := selected_external_neighbors_bound F A {v, w₁.val, w₂.val} hT D (fun x _ ↦ hcap x)
  have hsum : (∑ x ∈ ({v, w₁.val, w₂.val} : Finset V), (F.neighborFinset x ∩ A).card) =
      D + (F.neighborFinset w₁.val ∩ A).card + (F.neighborFinset w₂.val ∩ A).card := by
    rw [sum_insert (by simp [hw₁.1.symm, hw₂.1.symm]), sum_pair hwne']
    simp [A, hv, add_assoc]
  rw [hsum, hAcard] at hsel
  have hchoose := twice_choose_succ_two D
  have htotal : (internalPairs F (antiNeighbors F u₁.val)).card +
      (internalPairs F (antiNeighbors F u₂.val)).card ≤ 2 * (D + 1).choose 2 := by
    nlinarith
  by_cases h₁ : (internalPairs F (antiNeighbors F u₁.val)).card ≤ (D + 1).choose 2
  · exact ⟨u₁.val, hu₁data.1, h₁⟩
  · exact ⟨u₂.val, hu₂data.1, by omega⟩

end

end

/-! ### Upstream module `ErdosProblems/Erdos1010/DenseOdd.lean` -/

section
/-! # A useful vertex in a dense odd-order graph -/

open _root_.Finset

section

theorem dense_odd_vertex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r t : ℕ}
    (hn : Fintype.card V = 2 * r + 1) (ht : t < r)
    (hm : G.edgeFinset.card = r * (r + 1) + t) (hmin : ∀ v, r + 1 ≤ G.degree v) :
    ∃ u, G.degree u = r + 1 ∧ r ≤ (trianglesAt G u).card := by
  classical
  have hr : 1 ≤ r := by omega
  let F := Gᶜ
  have hFcap : ∀ v, F.degree v ≤ r - 1 := by
    intro v
    dsimp [F]
    rw [SimpleGraph.degree_compl, hn]
    have := hmin v
    omega
  have hFedges : (F.edgeFinset.card : ℤ) = (r : ℤ) ^ 2 - t := by
    have hc := edges_add_compl_edges G
    rw [hn, hm] at hc
    have hcZ : ((r : ℤ) * (r + 1) + t) + F.edgeFinset.card = ((2 * r + 1).choose 2 : ℤ) := by
      exact_mod_cast hc
    have hchoose : 2 * ((2 * r + 1).choose 2 : ℤ) = (2 * (r : ℤ)) * (2 * r + 1) := by
      exact_mod_cast twice_choose_succ_two (2 * r)
    nlinarith only [hcZ, hchoose]
  have hex : ∃ v, F.degree v = r - 1 := by
    by_contra! hnone
    have hlow : ∀ v, (F.degree v : ℤ) ≤ (r : ℤ) - 2 := by
      intro v
      have := hFcap v
      have := hnone v
      omega
    have hsum : (∑ v, (F.degree v : ℤ)) = 2 * ((r : ℤ) ^ 2 - t) := by
      have h : (∑ v, (F.degree v : ℤ)) = 2 * F.edgeFinset.card := by
        exact_mod_cast F.sum_degrees_eq_twice_card_edges
      rwa [hFedges] at h
    have hbound : (∑ v, (F.degree v : ℤ)) ≤ (2 * (r : ℤ) + 1) * (r - 2) := by
      calc
        _ ≤ ∑ _v : V, ((r : ℤ) - 2) := sum_le_sum fun v _ ↦ hlow v
        _ = _ := by simp [hn]; ring
    have htZ : (t : ℤ) < r := by exact_mod_cast ht
    nlinarith
  obtain ⟨v, hv⟩ := hex
  obtain ⟨u, huF, huE⟩ := exists_sparse_antineighborhood F (r - 1) (by omega) hFcap v hv
  have huG : G.degree u = r + 1 := by
    have hd := SimpleGraph.degree_compl (G := G) (v := u)
    have hlt := G.degree_lt_card_verts u
    rw [hn] at hd hlt
    change Gᶜ.degree u = r - 1 at huF
    omega
  refine ⟨u, huG, ?_⟩
  have hanti : antiNeighbors F u = G.neighborFinset u := by
    ext x
    rw [mem_antiNeighbors, SimpleGraph.mem_neighborFinset]
    change (x ≠ u ∧ ¬(u ≠ x ∧ ¬G.Adj u x)) ↔ G.Adj u x
    constructor
    · intro h
      by_contra hg
      exact h.2 ⟨h.1.symm, hg⟩
    · intro hg
      exact ⟨hg.ne.symm, fun h ↦ h.2 hg⟩
  have hpred : r - 1 + 1 = r := by omega
  rw [hanti, hpred] at huE
  have hcomp := internalPairs_add_compl G (G.neighborFinset u)
  rw [SimpleGraph.card_neighborFinset_eq_degree, huG] at hcomp
  have hchoose : (r + 1).choose 2 = r + r.choose 2 := by
    rw [Nat.choose_succ_succ]
    simp
  rw [hchoose] at hcomp
  rw [← card_internalPairs_neighbors]
  change (internalPairs Gᶜ (G.neighborFinset u)).card ≤ r.choose 2 at huE
  omega

end

end

/-! ### Upstream module `ErdosProblems/Erdos1010/Deletion.lean` -/

section
/-! # Vertex deletion and edge trimming

The first three lemmas preserve the proved deletion infrastructure from the
original main file. The exact triangle partition strengthens that work.
-/

open _root_.Finset

section

lemma card_compl_singleton_subtype {V : Type*} [Fintype V] [DecidableEq V]
    (v : V) : Fintype.card {x : V // x ∈ ({v}ᶜ : Set V)} = Fintype.card V - 1 := by
  rw [Fintype.card_compl_set]
  simp

lemma card_induce_compl_singleton_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.induce ({v}ᶜ : Set V)).edgeFinset.card = G.edgeFinset.card - G.degree v := by
  rw [SimpleGraph.card_edgeFinset_induce_compl_singleton,
    SimpleGraph.card_edgeFinset_deleteIncidenceSet]

lemma card_induce_compl_singleton_triangles_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ((G.induce ({v}ᶜ : Set V)).cliqueFinset 3).card ≤ (G.cliqueFinset 3).card := by
  let s : Set V := ({v}ᶜ : Set V)
  let f : s ↪ V := Function.Embedding.subtype _
  have hmap : (G.induce s).map f ≤ G := by
    intro x y hxy
    rw [SimpleGraph.map_adj] at hxy
    rcases hxy with ⟨x', y', hxy', rfl, rfl⟩
    exact hxy'
  calc
    ((G.induce s).cliqueFinset 3).card =
        (((G.induce s).map f).cliqueFinset 3).card := by
          rw [SimpleGraph.cliqueFinset_map]
          · simp
          · norm_num
    _ ≤ (G.cliqueFinset 3).card :=
      Finset.card_le_card (SimpleGraph.cliqueFinset_mono
        (G := (G.induce s).map f) (H := G) hmap)

lemma card_induce_compl_singleton_triangles_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ((G.induce ({v}ᶜ : Set V)).cliqueFinset 3).card + (trianglesAt G v).card =
      (G.cliqueFinset 3).card := by
  have hcard' : ((G.induce ({v}ᶜ : Set V)).cliqueFinset 3).card =
      ((G.cliqueFinset 3).filter fun p ↦ v ∉ p).card := by
    let s : Set V := ({v}ᶜ : Set V)
    let f : s ↪ V := Function.Embedding.subtype _
    apply card_bij (fun p _ ↦ p.map f)
    · intro p hp
      apply mem_filter.mpr
      constructor
      · apply G.mem_cliqueFinset_iff.mpr
        exact (SimpleGraph.isNClique_induce_iff s p 3).mp
          ((G.induce s).mem_cliqueFinset_iff.mp hp)
      · intro hv
        obtain ⟨a, ha, hav⟩ := mem_map.mp hv
        have han : a.val ≠ v := by
          simpa only [s, Set.mem_compl_iff, Set.mem_singleton_iff] using a.property
        exact han hav
    · intro p hp q hq h
      exact Finset.map_injective f h
    · intro p hp
      obtain ⟨hpG, hpv⟩ := mem_filter.mp hp
      let q : Finset s := p.subtype (fun x ↦ x ∈ s)
      have hmap : q.map f = p := by
        apply subtype_map_of_mem
        intro x hx
        simp only [s, Set.mem_compl_iff, Set.mem_singleton_iff]
        intro hxv
        subst x
        exact hpv hx
      refine ⟨q, ?_, hmap⟩
      apply (G.induce s).mem_cliqueFinset_iff.mpr
      apply (SimpleGraph.isNClique_induce_iff s q 3).mpr
      rw [show q.map (Function.Embedding.subtype _) = p from hmap]
      exact G.mem_cliqueFinset_iff.mp hpG
  rw [hcard']
  have h := card_filter_add_card_filter_not (s := G.cliqueFinset 3) (fun p ↦ v ∈ p)
  unfold trianglesAt
  omega

lemma exists_subgraph_card_edges {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (hm : m ≤ G.edgeFinset.card) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.edgeSet.ncard = m := by
  classical
  obtain ⟨E, hEG, hEcard⟩ := exists_subset_card_eq hm
  let H := G.deleteEdges ((G.edgeFinset \ E : Finset (Sym2 V)) : Set (Sym2 V))
  have hHG : H ≤ G := G.deleteEdges_le _
  have hH : H.edgeFinset = E := by
    unfold H
    rw [SimpleGraph.edgeFinset_deleteEdges]
    exact Finset.sdiff_sdiff_eq_self hEG
  refine ⟨H, hHG, ?_⟩
  have : H.edgeSet.ncard = H.edgeFinset.card := by
    rw [← H.coe_edgeFinset]
    exact Set.ncard_coe_finset _
  rw [this, hH, hEcard]

end

end

/-! ### Upstream module `ErdosProblems/Erdos1010/Odd.lean` -/

section
/-! # The exact triangle supersaturation theorem for every odd order -/

open _root_.Finset

section

theorem odd_triangles {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r t : ℕ}
    (hn : Fintype.card V = 2 * r + 1) (ht : t < r)
    (hm : G.edgeFinset.card = r * (r + 1) + t) : r * t ≤ (G.cliqueFinset 3).card := by
  classical
  by_cases ht0 : t = 0
  · simp [ht0]
  have htpos : 1 ≤ t := by omega
  have hr : 1 ≤ r := by omega
  have hpoly : r * (r + 1) + t = r ^ 2 + r + t := by ring
  by_cases hlow : ∃ v, G.degree v ≤ r
  · obtain ⟨v, hv⟩ := hlow
    let H := G.induce ({v}ᶜ : Set V)
    have hnH : Fintype.card {x : V // x ∈ ({v}ᶜ : Set V)} = 2 * r := by
      rw [card_compl_singleton_subtype, hn]
      omega
    have hmH : H.edgeFinset.card = r ^ 2 + r + t - G.degree v := by
      rw [card_induce_compl_singleton_edges, hm, hpoly]
    have htri : (H.cliqueFinset 3).card ≤ (G.cliqueFinset 3).card :=
      card_induce_compl_singleton_triangles_le G v
    by_cases hvt : G.degree v ≤ t
    · have hcount : r ^ 2 + (r - 1) ≤ H.edgeFinset.card := by omega
      obtain ⟨K, hKH, hKcard⟩ := exists_subgraph_card_edges H (r ^ 2 + (r - 1)) hcount
      have hmK : K.edgeFinset.card = r ^ 2 + (r - 1) := by
        have hc : K.edgeSet.ncard = K.edgeFinset.card := by
          rw [← K.coe_edgeFinset]
          exact Set.ncard_coe_finset _
        omega
      calc
        r * t ≤ r * (r - 1) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ (K.cliqueFinset 3).card := even_triangles K hnH (by omega) hmK
        _ ≤ (H.cliqueFinset 3).card :=
          card_le_card (SimpleGraph.cliqueFinset_mono (G := K) (H := H) hKH)
        _ ≤ _ := htri
    · let k := r + t - G.degree v
      have htk : t ≤ k := by dsimp [k]; omega
      have hkr : k < r := by dsimp [k]; omega
      have hmH' : H.edgeFinset.card = r ^ 2 + k := by dsimp [k]; omega
      calc
        r * t ≤ r * k := Nat.mul_le_mul_left _ htk
        _ ≤ (H.cliqueFinset 3).card := even_triangles H hnH hkr hmH'
        _ ≤ _ := htri
  · have hmin : ∀ v, r + 1 ≤ G.degree v := by
      intro v
      have hnle : ¬G.degree v ≤ r := fun h ↦ hlow ⟨v, h⟩
      omega
    obtain ⟨u, hu, htu⟩ := dense_odd_vertex G hn ht hm hmin
    let H := G.induce ({u}ᶜ : Set V)
    have hnH : Fintype.card {x : V // x ∈ ({u}ᶜ : Set V)} = 2 * r := by
      rw [card_compl_singleton_subtype, hn]
      omega
    have hmH : H.edgeFinset.card = r ^ 2 + (t - 1) := by
      rw [card_induce_compl_singleton_edges, hm, hpoly, hu]
      omega
    have htri := even_triangles H hnH (show t - 1 < r by omega) hmH
    have hpart := card_induce_compl_singleton_triangles_add G u
    have hmul : r * (t - 1) + r = r * t := by
      calc
        _ = r * ((t - 1) + 1) := by ring
        _ = _ := by rw [Nat.sub_add_cancel htpos]
    change (H.cliqueFinset 3).card + (trianglesAt G u).card = (G.cliqueFinset 3).card at hpart
    omega

end

end

/-! ### Upstream module `ErdosProblems/Erdos1010.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Erdős Problem 1010

The detailed mathematical proof and the formalization plan are in
`tex/1010.tex`. The proof uses finite maximum-cut charge bounds for even
orders and a leaf-switching/deletion reduction for odd orders. The public
theorem `erdos_1010` is at the end of this file. Sound counting and arithmetic
from the earlier development are preserved below; the invalid Goodman-based
lower-bound inference is not used.
-/

open _root_.Finset

section

noncomputable section

/-! ## Finite-sum and vertex-deletion infrastructure -/

lemma int_sq_sum_le_card_mul_sum_sq {ι : Type*} [Fintype ι] (z : ι → ℤ) :
    (∑ i, z i) ^ 2 ≤ Fintype.card ι * ∑ i, (z i) ^ 2 := by
  simpa using (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := z))

/-! ## Goodman's three-vertex double count -/

/-- A mixed wedge consists of a centre, a neighbor in `G`, and a neighbor
of the centre in the complementary graph. -/
def mixedWedges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Σ _ : V, V × V) :=
  Finset.univ.sigma fun v ↦ G.neighborFinset v ×ˢ Gᶜ.neighborFinset v

/-- The unordered three-set supporting a mixed wedge. -/
def wedgeSupport {V : Type*} [DecidableEq V] (w : Σ _ : V, V × V) : Finset V :=
  insert w.1 (insert w.2.1 {w.2.2})

lemma card_mixedWedges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (mixedWedges G).card =
      ∑ v : V, G.degree v * (Fintype.card V - 1 - G.degree v) := by
  classical
  simp [mixedWedges, SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.degree_compl]

lemma wedgeSupport_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : Σ _ : V, V × V}
    (hw : w ∈ mixedWedges G) : (wedgeSupport w).card = 3 := by
  rcases w with ⟨v, u, z⟩
  simp only [mixedWedges, Finset.mem_sigma, Finset.mem_univ, true_and,
    Finset.mem_product, SimpleGraph.mem_neighborFinset] at hw
  have hwz : ¬G.Adj v z := (show v ≠ z ∧ ¬G.Adj v z by simpa using hw.2).2
  have hvu : v ≠ u := hw.1.ne
  have hvz : v ≠ z := hw.2.ne
  have huz : u ≠ z := by
    intro h
    subst z
    exact hwz hw.1
  simp [wedgeSupport, hvu, hvz, huz]

/-- The three-sets which are triangles in neither `G` nor its complement. -/
def mixedTriples {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset V) :=
  Finset.univ.powersetCard 3 \ (G.cliqueFinset 3 ∪ Gᶜ.cliqueFinset 3)

lemma wedgeSupport_mem_mixedTriples {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : Σ _ : V, V × V}
    (hw : w ∈ mixedWedges G) : wedgeSupport w ∈ mixedTriples G := by
  have hcard := wedgeSupport_card G hw
  rcases w with ⟨v, u, z⟩
  simp only [mixedWedges, Finset.mem_sigma, Finset.mem_univ, true_and,
    Finset.mem_product, SimpleGraph.mem_neighborFinset] at hw
  have hwz : ¬G.Adj v z := (show v ≠ z ∧ ¬G.Adj v z by simpa using hw.2).2
  rw [mixedTriples, Finset.mem_sdiff]
  constructor
  · simpa [Finset.mem_powersetCard] using hcard
  rw [Finset.mem_union, not_or]
  constructor
  · intro hcl
    have h := (SimpleGraph.mem_cliqueFinset_iff.mp hcl).isClique
    exact hwz (h (by simp [wedgeSupport]) (by simp [wedgeSupport]) (by
      exact hw.2.ne))
  · intro hcl
    have h := (SimpleGraph.mem_cliqueFinset_iff.mp hcl).isClique
    have hc := h (by simp [wedgeSupport]) (by simp [wedgeSupport]) hw.1.ne
    have hn : ¬G.Adj v u := (show v ≠ u ∧ ¬G.Adj v u by simpa using hc).2
    exact hn hw.1

def wedgesOver {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) :
    Finset (Σ _ : V, V × V) :=
  (mixedWedges G).filter fun w ↦ wedgeSupport w = s

private lemma support_eq_triple_iff {V : Type*} [DecidableEq V]
    {v u z a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    wedgeSupport ⟨v, u, z⟩ = {a, b, c} ↔
      (v = a ∧ u = b ∧ z = c) ∨ (v = a ∧ u = c ∧ z = b) ∨
      (v = b ∧ u = a ∧ z = c) ∨ (v = b ∧ u = c ∧ z = a) ∨
      (v = c ∧ u = a ∧ z = b) ∨ (v = c ∧ u = b ∧ z = a) := by
  constructor
  · intro h
    have hv : v = a ∨ v = b ∨ v = c := by
      have : v ∈ ({a, b, c} : Finset V) := by rw [← h]; simp [wedgeSupport]
      simpa using this
    have hu : u = a ∨ u = b ∨ u = c := by
      have : u ∈ ({a, b, c} : Finset V) := by rw [← h]; simp [wedgeSupport]
      simpa using this
    have hz : z = a ∨ z = b ∨ z = c := by
      have : z ∈ ({a, b, c} : Finset V) := by rw [← h]; simp [wedgeSupport]
      simpa using this
    have hcard : ({v, u, z} : Finset V).card = 3 := by
      change (wedgeSupport ⟨v, u, z⟩).card = 3
      rw [h]
      simp [hab, hac, hbc]
    have hvu : v ≠ u := by
      intro hvu
      subst u
      have hle : ({v, v, z} : Finset V).card ≤ 2 := by
        simpa using Finset.card_le_two (a := v) (b := z)
      omega
    have hvz : v ≠ z := by
      intro hvz
      subst z
      have hle : ({v, u, v} : Finset V).card ≤ 2 := by
        simpa using Finset.card_le_two (a := u) (b := v)
      omega
    have huz : u ≠ z := by
      intro huz
      subst z
      have hle : ({v, u, u} : Finset V).card ≤ 2 := by
        simpa using Finset.card_le_two (a := v) (b := u)
      omega
    rcases hv with rfl | rfl | rfl <;>
      rcases hu with rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl <;>
      simp_all [wedgeSupport]
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
      ext x <;> simp [wedgeSupport] <;> aesop

lemma card_wedgesOver_of_mem_mixedTriples {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {s : Finset V}
    (hs : s ∈ mixedTriples G) : (wedgesOver G s).card = 2 := by
  have hscard : s.card = 3 := by
    have hs' := hs
    rw [mixedTriples, Finset.mem_sdiff] at hs'
    simpa [Finset.mem_powersetCard] using hs'.1
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hscard
  have hba : b ≠ a := Ne.symm hab
  have hca : c ≠ a := Ne.symm hac
  have hcb : c ≠ b := Ne.symm hbc
  by_cases eab : G.Adj a b <;> by_cases eac : G.Adj a c <;>
      by_cases ebc : G.Adj b c
  · exfalso
    have hs' := hs
    rw [mixedTriples, Finset.mem_sdiff, Finset.mem_union, not_or] at hs'
    exact hs'.2.1 (by
      rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_triple_iff]
      exact ⟨eab, eac, ebc⟩)
  · have heq : wedgesOver G {a, b, c} = {⟨b, a, c⟩, ⟨c, a, b⟩} := by
      apply Finset.ext
      rintro ⟨v, u, z⟩
      simp only [wedgesOver, Finset.mem_filter, mixedWedges, Finset.mem_sigma,
        Finset.mem_univ, true_and, Finset.mem_product, SimpleGraph.mem_neighborFinset,
        Finset.mem_insert, Finset.mem_singleton, Sigma.mk.injEq]
      rw [support_eq_triple_iff hab hac hbc]
      constructor
      · rintro ⟨⟨hvu, hvz, hvnz⟩, hp⟩
        rcases hp with (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
          simp_all [SimpleGraph.adj_comm]
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
          simp_all [SimpleGraph.adj_comm]
    rw [heq]
    simp [hbc]
  · have heq : wedgesOver G {a, b, c} = {⟨a, b, c⟩, ⟨c, b, a⟩} := by
      apply Finset.ext
      rintro ⟨v, u, z⟩
      simp only [wedgesOver, Finset.mem_filter, mixedWedges, Finset.mem_sigma,
        Finset.mem_univ, true_and, Finset.mem_product, SimpleGraph.mem_neighborFinset,
        Finset.mem_insert, Finset.mem_singleton, Sigma.mk.injEq]
      rw [support_eq_triple_iff hab hac hbc]
      aesop (add simp [eab, eac, ebc, SimpleGraph.adj_comm])
    rw [heq]
    simp [hac]
  · have heq : wedgesOver G {a, b, c} = {⟨a, b, c⟩, ⟨b, a, c⟩} := by
      apply Finset.ext
      rintro ⟨v, u, z⟩
      simp only [wedgesOver, Finset.mem_filter, mixedWedges, Finset.mem_sigma,
        Finset.mem_univ, true_and, Finset.mem_product, SimpleGraph.mem_neighborFinset,
        Finset.mem_insert, Finset.mem_singleton, Sigma.mk.injEq]
      rw [support_eq_triple_iff hab hac hbc]
      aesop (add simp [eab, eac, ebc, SimpleGraph.adj_comm])
    rw [heq]
    simp [hab]
  · have heq : wedgesOver G {a, b, c} = {⟨a, c, b⟩, ⟨b, c, a⟩} := by
      apply Finset.ext
      rintro ⟨v, u, z⟩
      simp only [wedgesOver, Finset.mem_filter, mixedWedges, Finset.mem_sigma,
        Finset.mem_univ, true_and, Finset.mem_product, SimpleGraph.mem_neighborFinset,
        Finset.mem_insert, Finset.mem_singleton, Sigma.mk.injEq]
      rw [support_eq_triple_iff hab hac hbc]
      aesop (add simp [eab, eac, ebc, SimpleGraph.adj_comm])
    rw [heq]
    simp [hab]
  · have heq : wedgesOver G {a, b, c} = {⟨a, c, b⟩, ⟨c, a, b⟩} := by
      apply Finset.ext
      rintro ⟨v, u, z⟩
      simp only [wedgesOver, Finset.mem_filter, mixedWedges, Finset.mem_sigma,
        Finset.mem_univ, true_and, Finset.mem_product, SimpleGraph.mem_neighborFinset,
        Finset.mem_insert, Finset.mem_singleton, Sigma.mk.injEq]
      rw [support_eq_triple_iff hab hac hbc]
      aesop (add simp [eab, eac, ebc, SimpleGraph.adj_comm])
    rw [heq]
    simp [hac]
  · have heq : wedgesOver G {a, b, c} = {⟨b, c, a⟩, ⟨c, b, a⟩} := by
      apply Finset.ext
      rintro ⟨v, u, z⟩
      simp only [wedgesOver, Finset.mem_filter, mixedWedges, Finset.mem_sigma,
        Finset.mem_univ, true_and, Finset.mem_product, SimpleGraph.mem_neighborFinset,
        Finset.mem_insert, Finset.mem_singleton, Sigma.mk.injEq]
      rw [support_eq_triple_iff hab hac hbc]
      aesop (add simp [eab, eac, ebc, SimpleGraph.adj_comm])
    rw [heq]
    simp [hbc]
  · exfalso
    have hs' := hs
    rw [mixedTriples, Finset.mem_sdiff, Finset.mem_union, not_or] at hs'
    exact hs'.2.2 (by
      rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_triple_iff]
      simp [eab, eac, ebc, hab, hac, hbc])

lemma card_mixedWedges_eq_two_mul_mixedTriples {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (mixedWedges G).card = 2 * (mixedTriples G).card := by
  classical
  have hfiber : (mixedWedges G).card =
      ∑ s : Finset V, (wedgesOver G s).card := by
    simpa [wedgesOver] using
      (Finset.sum_fiberwise (mixedWedges G) wedgeSupport (fun _ ↦ (1 : ℕ))).symm
  rw [hfiber]
  calc
    ∑ s : Finset V, (wedgesOver G s).card =
        ∑ s : Finset V, if s ∈ mixedTriples G then 2 else 0 := by
          apply Finset.sum_congr rfl
          intro s hs
          by_cases hsm : s ∈ mixedTriples G
          · simp [hsm, card_wedgesOver_of_mem_mixedTriples G hsm]
          · have hz : wedgesOver G s = ∅ := by
              apply Finset.eq_empty_iff_forall_notMem.mpr
              intro w hw
              rw [wedgesOver, Finset.mem_filter] at hw
              exact hsm (hw.2 ▸ wedgeSupport_mem_mixedTriples G hw.1)
            simp [hsm, hz]
    _ = 2 * (mixedTriples G).card := by simp [mul_comm]

lemma cliqueFinset_disjoint_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Disjoint (G.cliqueFinset 3) (Gᶜ.cliqueFinset 3) := by
  rw [Finset.disjoint_left]
  intro s hsG hsC
  have hcard := (SimpleGraph.mem_cliqueFinset_iff.mp hsG).card_eq
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
  have hG := (SimpleGraph.mem_cliqueFinset_iff.mp hsG).isClique
  have hC := (SimpleGraph.mem_cliqueFinset_iff.mp hsC).isClique
  have eG : G.Adj a b := hG (by simp) (by simp) hab
  have eC : Gᶜ.Adj a b := hC (by simp) (by simp) hab
  exact ((SimpleGraph.compl_adj G a b).mp eC).2 eG

lemma card_mixedTriples_add_triangles {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (mixedTriples G).card + (G.cliqueFinset 3).card + (Gᶜ.cliqueFinset 3).card =
      (Fintype.card V).choose 3 := by
  classical
  let U := (Finset.univ : Finset V).powersetCard 3
  let C := G.cliqueFinset 3 ∪ Gᶜ.cliqueFinset 3
  have hsub : C ⊆ U := by
    intro s hs
    simp only [C, Finset.mem_union] at hs
    simp only [U, Finset.mem_powersetCard]
    rcases hs with hs | hs
    · simpa using (SimpleGraph.mem_cliqueFinset_iff.mp hs).card_eq
    · simpa using (SimpleGraph.mem_cliqueFinset_iff.mp hs).card_eq
  have hsplit := Finset.card_sdiff_add_card_eq_card hsub
  have hC : C.card = (G.cliqueFinset 3).card + (Gᶜ.cliqueFinset 3).card := by
    simp only [C]
    rw [Finset.card_union_of_disjoint (cliqueFinset_disjoint_compl G)]
  simp only [U, Finset.card_powersetCard] at hsplit
  simpa [mixedTriples, U, C, hC, add_assoc] using hsplit

lemma goodman_identity_nat {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ v : V, G.degree v * (Fintype.card V - 1 - G.degree v)) +
        2 * (G.cliqueFinset 3).card + 2 * (Gᶜ.cliqueFinset 3).card =
      2 * (Fintype.card V).choose 3 := by
  have hw := card_mixedWedges_eq_two_mul_mixedTriples G
  rw [card_mixedWedges G] at hw
  have ht := card_mixedTriples_add_triangles G
  omega

lemma six_mul_choose_three (n : ℕ) : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 3
  simpa [Nat.descFactorial, Nat.factorial, mul_comm, mul_left_comm, mul_assoc] using h.symm

lemma degree_square_triangle_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v : V, G.degree v ^ 2 ≤
      Fintype.card V * G.edgeFinset.card + 3 * (G.cliqueFinset 3).card := by
  classical
  calc
    ∑ v : V, G.degree v ^ 2 =
        ∑ e ∈ G.edgeFinset, (G.degree e.out.1 + G.degree e.out.2) :=
      (Counting.edge_endpoint_degree_sum_eq_sum_sq G).symm
    _ ≤ ∑ e ∈ G.edgeFinset,
        (Fintype.card V + Counting.triangleDegree G e) := by
      apply Finset.sum_le_sum
      intro e he
      have h := Counting.degree_add_degree_le_card_add_commonNeighbors
        G e.out.1 e.out.2
      have hc : Fintype.card (G.commonNeighbors e.out.1 e.out.2) =
          Counting.triangleDegree G e := by
        rw [← Counting.commonNeighbors_card_eq_triangleDegree_edge G e]
        exact Fintype.card_of_finset'
          (Finset.filter (fun y ↦ y ∈ G.commonNeighbors e.out.1 e.out.2)
            (Finset.univ : Finset V)) (by simp)
      omega
    _ = Fintype.card V * G.edgeFinset.card +
        3 * (G.cliqueFinset 3).card := by
      rw [Finset.sum_add_distrib,
        Counting.sum_triangleDegree_eq_three_mul_cliqueFinset]
      simp [mul_comm]

lemma even_gap_triangles {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r t : ℕ}
    (hr : 2 ≤ r) (ht : 1 ≤ t) (htr : t < r)
    (hn : Fintype.card V = 2 * r) (hm : G.edgeFinset.card = r ^ 2 + t)
    (hgap : ∀ v, G.degree v ≤ t + 1 ∨ r + t ≤ G.degree v) :
    r * t ≤ (G.cliqueFinset 3).card := by
  let y : V → ℤ := fun v ↦ (G.degree v : ℤ) - r
  let Q : ℤ := ∑ v : V, (y v) ^ 2
  let k : ℤ := r - t - 1
  have hsumdeg := G.sum_degrees_eq_twice_card_edges
  have hsumdegZ := congrArg (fun x : ℕ ↦ (x : ℤ)) hsumdeg
  push_cast at hsumdegZ
  have hsumy : ∑ v : V, y v = 2 * t := by
    simp only [y, Finset.sum_sub_distrib]
    simp [hn, hm] at hsumdegZ ⊢
    nlinarith
  have hpoint (v : V) : (t - k) * y v + k * t ≤ (y v) ^ 2 := by
    have hg := hgap v
    have hk : 0 ≤ k := by dsimp [k]; omega
    rcases hg with hlo | hhi
    · have hloZ : (G.degree v : ℤ) ≤ t + 1 := by exact_mod_cast hlo
      have h1 : y v + k ≤ 0 := by dsimp [y, k]; omega
      have h2 : y v - t ≤ 0 := by dsimp [y]; omega
      have hp : 0 ≤ (y v + k) * (y v - t) := mul_nonneg_of_nonpos_of_nonpos h1 h2
      nlinarith
    · have hhiZ : (r : ℤ) + t ≤ G.degree v := by exact_mod_cast hhi
      have h1 : 0 ≤ y v + k := by dsimp [y, k]; omega
      have h2 : 0 ≤ y v - t := by dsimp [y]; omega
      have hp : 0 ≤ (y v + k) * (y v - t) := mul_nonneg h1 h2
      nlinarith
  have hQraw := Finset.sum_le_sum (s := (Finset.univ : Finset V))
    (fun v _ ↦ hpoint v)
  simp only [Finset.sum_add_distrib] at hQraw
  rw [← Finset.mul_sum, hsumy] at hQraw
  have hQ : (r : ℤ) * t ≤ Q := by
    have hQraw : (t - k) * (2 * t) + (2 * r : ℤ) * (k * t) ≤ Q := by
      simpa [hn] using hQraw
    have hk : k = r - t - 1 := rfl
    have hfac1 : 0 ≤ (t : ℤ) := by positivity
    have hfac2 : 0 ≤ (r : ℤ) - 2 := by omega
    have hfac3 : 0 ≤ 2 * (r : ℤ) - 2 * t - 1 := by omega
    have hp : 0 ≤ (t : ℤ) * (r - 2) * (2 * r - 2 * t - 1) :=
      mul_nonneg (mul_nonneg hfac1 hfac2) hfac3
    nlinarith
  have hb := degree_square_triangle_bound G
  have hbZ : (∑ v : V, ((G.degree v : ℤ) ^ 2)) ≤
      (Fintype.card V : ℤ) * G.edgeFinset.card +
        3 * (G.cliqueFinset 3).card := by exact_mod_cast hb
  have hexpand : (∑ v : V, (G.degree v : ℤ) ^ 2) =
      Q + 2 * r * (∑ v : V, y v) + (2 * r : ℤ) * r ^ 2 := by
    calc
      _ = ∑ v : V, (y v ^ 2 + 2 * r * y v + r ^ 2) := by
        apply Finset.sum_congr rfl
        intro v hv
        dsimp [y]
        ring
      _ = _ := by simp [Q, hn, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hexpand, hsumy, hn, hm] at hbZ
  push_cast at hbZ
  have hgoalZ : (r : ℤ) * t ≤ ((G.cliqueFinset 3).card : ℤ) := by
    ring_nf at hbZ hQ ⊢
    linarith
  exact_mod_cast hgoalZ

lemma odd_gap_triangles {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r t : ℕ}
    (hr : 2 ≤ r) (ht : 1 ≤ t) (htr : t < r)
    (hn : Fintype.card V = 2 * r + 1)
    (hm : G.edgeFinset.card = r * (r + 1) + t)
    (hgap : ∀ v, G.degree v ≤ t ∨ r + t ≤ G.degree v) :
    r * t ≤ (G.cliqueFinset 3).card := by
  let y : V → ℤ := fun v ↦ (G.degree v : ℤ) - r
  let Q : ℤ := ∑ v : V, (y v) ^ 2
  let k : ℤ := r - t
  have hsumdeg := G.sum_degrees_eq_twice_card_edges
  have hsumdegZ := congrArg (fun x : ℕ ↦ (x : ℤ)) hsumdeg
  push_cast at hsumdegZ
  have hsumy : ∑ v : V, y v = r + 2 * t := by
    simp only [y, Finset.sum_sub_distrib]
    simp [hn, hm] at hsumdegZ ⊢
    nlinarith
  have hpoint (v : V) : (t - k) * y v + k * t ≤ (y v) ^ 2 := by
    have hg := hgap v
    rcases hg with hlo | hhi
    · have hloZ : (G.degree v : ℤ) ≤ t := by exact_mod_cast hlo
      have h1 : y v + k ≤ 0 := by dsimp [y, k]; omega
      have h2 : y v - t ≤ 0 := by dsimp [y]; omega
      have hp : 0 ≤ (y v + k) * (y v - t) := mul_nonneg_of_nonpos_of_nonpos h1 h2
      nlinarith
    · have hhiZ : (r : ℤ) + t ≤ G.degree v := by exact_mod_cast hhi
      have h1 : 0 ≤ y v + k := by dsimp [y, k]; omega
      have h2 : 0 ≤ y v - t := by dsimp [y]; omega
      have hp : 0 ≤ (y v + k) * (y v - t) := mul_nonneg h1 h2
      nlinarith
  have hQraw := Finset.sum_le_sum (s := (Finset.univ : Finset V))
    (fun v _ ↦ hpoint v)
  simp only [Finset.sum_add_distrib] at hQraw
  rw [← Finset.mul_sum, hsumy] at hQraw
  have hQ : (r : ℤ) * t + t + r ≤ Q := by
    have hQraw : (t - k) * (r + 2 * t) + (2 * r + 1 : ℤ) * (k * t) ≤ Q := by
      simpa [hn] using hQraw
    have hk : k = r - t := rfl
    let a : ℤ := r - t - 1
    have ha : 0 ≤ a := by dsimp [a]; omega
    have hf1 : 0 ≤ 2 * (t : ℤ) - 1 := by omega
    have hf2 : 0 ≤ 2 * (t : ℤ) ^ 2 + 2 * t - 3 := by
      nlinarith [sq_nonneg ((t : ℤ) - 1)]
    have hf3 : 0 ≤ 4 * (t : ℤ) ^ 2 - 2 * t - 2 := by
      nlinarith [sq_nonneg ((t : ℤ) - 1)]
    have hp1 : 0 ≤ a ^ 2 * (2 * (t : ℤ) - 1) := mul_nonneg (sq_nonneg a) hf1
    have hp2 : 0 ≤ a * (2 * (t : ℤ) ^ 2 + 2 * t - 3) := mul_nonneg ha hf2
    have hpoly : 0 ≤ a ^ 2 * (2 * (t : ℤ) - 1) +
        a * (2 * (t : ℤ) ^ 2 + 2 * t - 3) +
        (4 * (t : ℤ) ^ 2 - 2 * t - 2) := by linarith
    have haeq : (r : ℤ) = t + 1 + a := by dsimp [a]; ring
    have hlower : (r : ℤ) * t + t + r ≤
        (t - k) * (r + 2 * t) + (2 * r + 1) * (k * t) := by
      rw [hk]
      calc
        (r : ℤ) * t + t + r ≤
            (r : ℤ) * t + t + r +
              (a ^ 2 * (2 * (t : ℤ) - 1) +
                a * (2 * (t : ℤ) ^ 2 + 2 * t - 3) +
                (4 * (t : ℤ) ^ 2 - 2 * t - 2)) := by linarith
        _ = (t - (r - t)) * (r + 2 * t) + (2 * r + 1) * ((r - t) * t) := by
          rw [haeq]
          ring
    exact hlower.trans hQraw
  have hb := degree_square_triangle_bound G
  have hbZ : (∑ v : V, ((G.degree v : ℤ) ^ 2)) ≤
      (Fintype.card V : ℤ) * G.edgeFinset.card +
        3 * (G.cliqueFinset 3).card := by exact_mod_cast hb
  have hexpand : (∑ v : V, (G.degree v : ℤ) ^ 2) =
      Q + 2 * r * (∑ v : V, y v) + (2 * r + 1 : ℤ) * r ^ 2 := by
    calc
      _ = ∑ v : V, (y v ^ 2 + 2 * r * y v + r ^ 2) := by
        apply Finset.sum_congr rfl
        intro v hv
        dsimp [y]
        ring
      _ = _ := by simp [Q, hn, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hexpand, hsumy, hn, hm] at hbZ
  push_cast at hbZ
  have hgoalZ : (r : ℤ) * t ≤ ((G.cliqueFinset 3).card : ℤ) := by
    ring_nf at hbZ hQ ⊢
    linarith
  exact_mod_cast hgoalZ

/-! ## Pure arithmetic used by the four degree-gap cases -/

private lemma base_even_high_pos (b : ℤ) (hb : 0 ≤ b) :
    0 < 2 * b ^ 4 + 4 * b ^ 3 - 2 * b ^ 2 - 4 * b + 6 := by
  by_cases h0 : b = 0
  · subst b
    norm_num
  have hb1 : 1 ≤ b := by omega
  have hs : 0 ≤ b ^ 2 - 1 := by nlinarith [sq_nonneg b]
  have hprod : 0 ≤ (b ^ 2 + 2 * b) * (b ^ 2 - 1) :=
    mul_nonneg (by nlinarith [sq_nonneg b]) hs
  nlinarith

private lemma base_even_low_pos (b : ℤ) (hb : 0 ≤ b) :
    0 < 4 * b ^ 4 + 6 * b ^ 3 - 4 * b ^ 2 + 12 := by
  by_cases h0 : b = 0
  · subst b
    norm_num
  have hb1 : 1 ≤ b := by omega
  have hs : 0 ≤ b ^ 2 - 1 := by nlinarith [sq_nonneg b]
  have hprod : 0 ≤ 2 * b ^ 2 * (b ^ 2 - 1) :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg b)) hs
  have hcub : 0 ≤ b ^ 3 := by positivity
  nlinarith

lemma even_high_arithmetic {r t Q : ℤ} (hr : 2 ≤ r) (_ : 1 ≤ t)
    (htr : t < r) (hQ : 4 * t ^ 2 ≤ 2 * r * Q) :
    6 * r * t - 6 < 3 * Q + 2 * r ^ 3 - 6 * r ^ 2 + 4 * r + 6 * t := by
  let a := r - 1 - t
  let b := r - 2
  have ha : 0 ≤ a := by dsimp [a]; omega
  have hb : 0 ≤ b := by dsimp [b]; omega
  have hbase := base_even_high_pos b hb
  have hmul : 0 ≤ r := by omega
  have hscaled : 0 <
      r * (3 * Q + 2 * r ^ 3 - 6 * r ^ 2 + 4 * r + 6 * t -
        (6 * r * t - 6)) := by
    have hvar : 0 ≤ 2 * r * Q - 4 * t ^ 2 := by omega
    have haa : 0 ≤ a ^ 2 := sq_nonneg a
    have hab2 : 0 ≤ a * b ^ 2 := mul_nonneg ha (sq_nonneg b)
    have hab : 0 ≤ a * b := mul_nonneg ha hb
    dsimp [a, b] at hbase ⊢
    nlinarith
  nlinarith

lemma even_low_arithmetic {r t Q : ℤ} (hr : 2 ≤ r) (_ : 1 ≤ t)
    (htr : t < r)
    (hQ : (2 * r - 1) * (r - t - 1) ^ 2 + (r + t - 1) ^ 2 ≤
      (2 * r - 1) * Q) :
    6 * r * t - 6 < 3 * Q + 2 * r ^ 3 - 6 * r ^ 2 + 4 * r + 6 * t := by
  let a := r - 1 - t
  let b := r - 2
  have ha : 0 ≤ a := by dsimp [a]; omega
  have hb : 0 ≤ b := by dsimp [b]; omega
  have hbase := base_even_low_pos b hb
  have hden : 0 < 2 * r - 1 := by omega
  have hscaled : 0 <
      (2 * r - 1) * (3 * Q + 2 * r ^ 3 - 6 * r ^ 2 + 4 * r + 6 * t -
        (6 * r * t - 6)) := by
    have hvar : 0 ≤ (2 * r - 1) * Q -
        ((2 * r - 1) * (r - t - 1) ^ 2 + (r + t - 1) ^ 2) := by omega
    have haa : 0 ≤ a ^ 2 := sq_nonneg a
    have haab : 0 ≤ a ^ 2 * b := mul_nonneg haa hb
    have hab2 : 0 ≤ a * b ^ 2 := mul_nonneg ha (sq_nonneg b)
    have hab : 0 ≤ a * b := mul_nonneg ha hb
    dsimp [a, b] at hbase ⊢
    nlinarith
  nlinarith

lemma odd_high_arithmetic {r t Q : ℤ} (hr : 2 ≤ r) (_ : 1 ≤ t)
    (htr : t < r) (hQ : (r + 2 * t) ^ 2 ≤ (2 * r + 1) * Q) :
    6 * r * t - 6 < 3 * Q + 2 * r ^ 3 - 3 * r ^ 2 - 2 * r := by
  let a := r - 1 - t
  let b := r - 2
  have ha : 0 ≤ a := by dsimp [a]; omega
  have hb : 0 ≤ b := by dsimp [b]; omega
  have hden : 0 < 2 * r + 1 := by omega
  have hscaled : 0 <
      (2 * r + 1) * (3 * Q + 2 * r ^ 3 - 3 * r ^ 2 - 2 * r -
        (6 * r * t - 6)) := by
    have hvar : 0 ≤ (2 * r + 1) * Q - (r + 2 * t) ^ 2 := by omega
    have haa : 0 ≤ a ^ 2 := sq_nonneg a
    have hab2 : 0 ≤ a * b ^ 2 := mul_nonneg ha (sq_nonneg b)
    have hab : 0 ≤ a * b := mul_nonneg ha hb
    have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
    have hb3 : 0 ≤ b ^ 3 := by positivity
    have hb4 : 0 ≤ b ^ 4 := by positivity
    dsimp [a, b] at *
    nlinarith
  nlinarith

lemma odd_low_arithmetic {r t Q : ℤ} (hr : 2 ≤ r) (_ : 1 ≤ t)
    (htr : t < r)
    (hQ : 2 * r * (r - t) ^ 2 + (2 * r + t) ^ 2 ≤ 2 * r * Q) :
    6 * r * t - 6 < 3 * Q + 2 * r ^ 3 - 3 * r ^ 2 - 2 * r := by
  let a := r - 1 - t
  let b := r - 2
  have ha : 0 ≤ a := by dsimp [a]; omega
  have hb : 0 ≤ b := by dsimp [b]; omega
  have hden : 0 < 2 * r := by omega
  have hscaled : 0 <
      2 * r * (3 * Q + 2 * r ^ 3 - 3 * r ^ 2 - 2 * r -
        (6 * r * t - 6)) := by
    have hvar : 0 ≤ 2 * r * Q -
        (2 * r * (r - t) ^ 2 + (2 * r + t) ^ 2) := by omega
    have haa : 0 ≤ a ^ 2 := sq_nonneg a
    have haab : 0 ≤ a ^ 2 * b := mul_nonneg haa hb
    have hab2 : 0 ≤ a * b ^ 2 := mul_nonneg ha (sq_nonneg b)
    have hab : 0 ≤ a * b := mul_nonneg ha hb
    have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
    have hb3 : 0 ≤ b ^ 3 := by positivity
    have hb4 : 0 ≤ b ^ 4 := by positivity
    dsimp [a, b] at *
    nlinarith
  nlinarith

end

end

/-- **Erdős Problem 1010.** Every finite simple graph with
`⌊n²/4⌋ + t` edges, where `t < ⌊n/2⌋`, contains at least
`t * ⌊n/2⌋` unordered triangles. -/
theorem erdos_1010 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ}
    (ht : t < Fintype.card V / 2)
    (hE : G.edgeFinset.card = Fintype.card V ^ 2 / 4 + t) :
    t * (Fintype.card V / 2) ≤ (G.cliqueFinset 3).card := by
  let r := Fintype.card V / 2
  have htr : t < r := ht
  have hparity : Fintype.card V = 2 * r ∨ Fintype.card V = 2 * r + 1 := by
    dsimp [r]
    omega
  rcases hparity with hn | hn
  · have hsquare : Fintype.card V ^ 2 = 4 * r ^ 2 := by rw [hn]; ring
    have hbase : Fintype.card V ^ 2 / 4 = r ^ 2 := by rw [hsquare]; omega
    have hm : G.edgeFinset.card = r ^ 2 + t := by rwa [hbase] at hE
    have h := Erdos1010.even_triangles G hn htr hm
    simpa [r, Nat.mul_comm] using h
  · have hsquare : Fintype.card V ^ 2 = 4 * (r * (r + 1)) + 1 := by rw [hn]; ring
    have hbase : Fintype.card V ^ 2 / 4 = r * (r + 1) := by rw [hsquare]; omega
    have hm : G.edgeFinset.card = r * (r + 1) + t := by rwa [hbase] at hE
    have h := Erdos1010.odd_triangles G hn htr hm
    simpa [r, Nat.mul_comm] using h

end

#print axioms erdos_1010
-- 'Erdos1010.erdos_1010' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos1010
