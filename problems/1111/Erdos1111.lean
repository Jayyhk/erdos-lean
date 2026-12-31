import Mathlib

namespace Erdos1111

/-
# Erdős Problem 1111

If $G$ is a finite graph and $A,B$ are disjoint sets of vertices then we call $A,B$ anticomplete if
there are no edges between $A$ and $B$. If $t,c\geq 1$ then there exists $d\geq 1$ such that if
$\chi(G)\geq d$ and $\omega(G)<t$ then there are anticomplete sets $A,B$ with $\chi(A)\geq
\chi(B)\geq c$.

This is **false**, as Liu and Meng proved. `erdos_1111` shows that the statement does not hold for
all $t,c \geq 1$: the proof shows that no such $d$ exists for $t = 4$ and $c = 7$.

Formalised by Tokengrinder in `tokengr1nder/Erdos1111` (`Submission/Official.lean`); the 16 modules
forming its import closure are flattened here in dependency order, with the `module` and `public`
keywords removed. No mathematical content is changed.

Declarations that `erdos_1111` does not depend on have been removed.
-/
universe u v w

/-! ### Upstream module `Submission/Definitions.lean` -/

section
set_option warn.sorry true
/-!
# Erdős Problem 1111: formal statement

The threshold is quantified before the finite vertex type, so it is uniform over all finite
simple graphs.
-/

/-- No edge of `G` has one endpoint in `A` and the other in `B`. -/
def NoCrossEdges {V : Type*} (G : SimpleGraph V) (A B : Set V) : Prop :=
  ∀ ⦃a : V⦄, a ∈ A → ∀ ⦃b : V⦄, b ∈ B → ¬G.Adj a b

/-- `G` contains a disjoint anticomplete pair whose two induced graphs both require at least `c`
colours. -/
def HasPair {V : Type u} (G : SimpleGraph V) (c : ℕ) : Prop :=
  ∃ A B : Set V,
    Disjoint A B ∧ NoCrossEdges G A B ∧
      (c : ℕ∞) ≤ (G.induce A).chromaticNumber ∧
      (c : ℕ∞) ≤ (G.induce B).chromaticNumber

/-- Threshold `d` proves the assertion of Problem 1111 for parameters `t,c`. -/
def Works (t c d : ℕ) : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
    (d : ℕ∞) ≤ G.chromaticNumber → G.cliqueNum < t → HasPair G c

/-- The positive assertion in Erdős Problem 1111. -/
def Conjecture : Prop :=
  ∀ t c : ℕ, 1 ≤ t → 1 ≤ c → ∃ d : ℕ, 1 ≤ d ∧ Works.{u} t c d

/-- The clique-number hypothesis agrees with mathlib's `CliqueFree` predicate. -/
theorem cliqueNum_lt_iff_cliqueFree {V : Type*} [Finite V]
    (G : SimpleGraph V) (t : ℕ) :
    G.cliqueNum < t ↔ G.CliqueFree t := by
  constructor
  · intro h S hS
    have hle : t ≤ G.cliqueNum := by
      simpa [hS.card_eq] using hS.isClique.card_le_cliqueNum
    exact (Nat.not_le_of_lt h) hle
  · intro h
    by_contra hn
    have hle : t ≤ G.cliqueNum := Nat.not_lt.mp hn
    obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
    exact h.mono hle S hS

end

/-! ### Upstream module `Submission/LiuMengBasic.lean` -/

section
set_option warn.sorry true
/-!
# Ordered blocks for a counterexample to Erdős 1111

Adapted from Chenghua Liu and Boning Meng, arXiv:2611.24735v1, §§2–3.
We use a scale D with link threshold n/D and thin threshold n/D^12.
Only sets on which *all* pairs are weak need a sparsity estimate.
-/

namespace LiuMeng

abbrev Vtx (r n : ℕ) := Fin r × Fin n
abbrev Ed (r n : ℕ) := Vtx r n × Vtx r n

variable {r n : ℕ}

/-- Only the coordinate from the earlier to the later block is read. -/
def graph (s : Finset (Ed r n)) : SimpleGraph (Vtx r n) where
  Adj x y := (x.1 < y.1 ∧ (x,y) ∈ s) ∨ (y.1 < x.1 ∧ (y,x) ∈ s)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by intro x; simp⟩

def fiber (X : Finset (Vtx r n)) (i : Fin r) := X.filter fun x => x.1 = i

def arcs (X : Finset (Vtx r n)) := (X ×ˢ X).filter fun e => e.1.1 < e.2.1

def Ordered (D : Fin r → Fin r → ℝ) : Prop :=
  ∀ i j k l, i < j → k < l → (j < l ∨ (j = l ∧ k < i)) → D i j ^ 12 ≤ D k l

def Linked (D : Fin r → Fin r → ℝ) (s : Finset (Ed r n)) : Prop :=
  ∀ i j, i < j → ∀ U V : Finset (Vtx r n),
    (∀ x ∈ U, x.1 = i) → (∀ y ∈ V, y.1 = j) →
    (n : ℝ) ≤ U.card * D i j → (n : ℝ) ≤ V.card * D i j →
    ∃ x ∈ U, ∃ y ∈ V, (x,y) ∈ s

def Thin (D : Fin r → Fin r → ℝ) (X : Finset (Vtx r n)) : Prop :=
  ∀ i j, i < j → (fiber X i).card * D i j ^ 12 ≤ (n : ℝ) ∨
    (fiber X j).card * D i j ^ 12 ≤ (n : ℝ)

def Sparse (D : Fin r → Fin r → ℝ) (s : Finset (Ed r n)) : Prop :=
  ∀ X : Finset (Vtx r n), X.Nonempty → Thin D X → 2 * (arcs X ∩ s).card < 3 * X.card

end LiuMeng
end

/-! ### Upstream module `Submission/LiuMengHigh.lean` -/

section
set_option warn.sorry true
/-!
# Chromatic lower bound for the ordered blocks

Adapted from Chenghua Liu and Boning Meng, arXiv:2611.24735v1, §3.
Here we keep every vertex of every block. A color occurring most often in
one block cannot also occur most often in another when the number of colors
is smaller than the number of blocks.
-/

namespace LiuMeng

variable {r n : ℕ}

private theorem large_color_class {d : ℕ} [Nonempty (Fin d)]
    (f : Vtx r n → Fin d) (i : Fin r) :
    ∃ (c : Fin d) (U : Finset (Vtx r n)),
      (∀ x ∈ U, x.1 = i ∧ f x = c) ∧ n ≤ U.card * d := by
  let B := (Finset.univ : Finset (Fin n)).image (fun j => (i, j))
  have hb : B.card = n := by
    rw [Finset.card_image_of_injective _ (by intro a b he; exact (Prod.mk.inj he).2)]
    exact Finset.card_univ.trans (Fintype.card_fin n)
  let U (c : Fin d) := B.filter fun x => f x = c
  obtain ⟨c, _, hc⟩ := Finset.exists_max_image Finset.univ
    (fun c => (U c).card) Finset.univ_nonempty
  refine ⟨c, U c, ?_, ?_⟩
  · intro x hx
    obtain ⟨hxB, hfx⟩ := Finset.mem_filter.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxB
    exact ⟨rfl, hfx⟩
  · calc
      n = B.card := hb.symm
      _ = ∑ j, (U j).card := Finset.card_eq_sum_card_fiberwise
        (f := f) (fun _ _ => Finset.mem_univ _)
      _ ≤ ∑ _j : Fin d, (U c).card := Finset.sum_le_sum hc
      _ = (U c).card * d := by simp [Nat.mul_comm]

/-- Linking large sets across each pair of blocks forces at least `r` colors. -/
theorem high {D : Fin r → Fin r → ℝ} {s : Finset (Ed r n)}
    (hn : 0 < n) (hD : ∀ i j, (r : ℝ) ≤ D i j) (hL : Linked D s) :
    (r : ℕ∞) ≤ (graph s).chromaticNumber := by
  rw [SimpleGraph.le_chromaticNumber_iff_colorable]
  rintro d ⟨C⟩
  by_contra! hd
  let : Nonempty (Fin d) := ⟨C (⟨0, by omega⟩, ⟨0, hn⟩)⟩
  choose c U hU hsize using large_color_class (r := r) (n := n) (fun x => C x)
  have big (i j b : Fin r) : (n : ℝ) ≤ (U b).card * D i j := by
    have h : n ≤ (U b).card * r :=
      (hsize b).trans (Nat.mul_le_mul_left _ hd.le)
    exact le_trans (by exact_mod_cast h : (n : ℝ) ≤ (U b).card * (r : ℝ))
      (mul_le_mul_of_nonneg_left (hD i j) (Nat.cast_nonneg _))
  have sep (i j : Fin r) (hij : i < j) : c i ≠ c j := by
    obtain ⟨x, hx, y, hy, he⟩ := hL i j hij (U i) (U j)
      (fun z hz => (hU i z hz).1) (fun z hz => (hU j z hz).1)
      (big i j i) (big i j j)
    have hxy : (graph s).Adj x y :=
      Or.inl ⟨by rw [(hU i x hx).1, (hU j y hy).1]; exact hij, he⟩
    exact fun h => C.valid hxy ((hU i x hx).2.trans (h.trans (hU j y hy).2.symm))
  have inj : Function.Injective c := by
    intro i j h
    rcases lt_trichotomy i j with hlt | hEq | hgt
    · exact (sep i j hlt h).elim
    · exact hEq
    · exact (sep j i hgt h.symm).elim
  have h := Fintype.card_le_of_injective c inj
  rw [Fintype.card_fin, Fintype.card_fin] at h
  exact hd.not_ge h

end LiuMeng
end

/-! ### Upstream module `Submission/LiuMengWeights.lean` -/

section
set_option warn.sorry true
/-!
# Finite product weights for the Liu–Meng construction

We sum over all subsets of a finite type. The same product identity gives
normalization, the two containment events, and the exponential moment used
to bound the upper tail of an intersection size.
-/

namespace LiuMeng

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Weight of the outcome in which exactly the elements of `s` are chosen. -/
noncomputable def wt (p : α → ℝ) (s : Finset α) : ℝ :=
  ∏ i, if i ∈ s then p i else 1 - p i

theorem wt_nonneg {p : α → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (s : Finset α) : 0 ≤ wt p s := by
  apply Finset.prod_nonneg
  intro i _
  split
  · exact (hp i).1
  · exact sub_nonneg.mpr (hp i).2

private theorem sum_choices (f g : α → ℝ) :
    (∑ s : Finset α, ∏ i, if i ∈ s then f i else g i) = ∏ i, (f i + g i) := by
  rw [Fintype.prod_add]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.prod_mul_prod_compl s]
  congr 1
  · exact Finset.prod_ite_of_true (fun _ hi => hi) f g
  · exact Finset.prod_ite_of_false (fun _ hi => Finset.mem_compl.mp hi) f g

theorem sum_wt (p : α → ℝ) : (∑ s : Finset α, wt p s) = 1 := by
  unfold wt
  rw [sum_choices p (fun i => 1 - p i)]
  simp

/-- Multiply the weight by `x` at each chosen index of `T` and by `y` at
each unchosen one. Indices outside `T` contribute a factor of one. -/
theorem sum_wt_transform (p : α → ℝ) (T : Finset α) (x y : ℝ) :
    (∑ s : Finset α, wt p s * ∏ i ∈ T, if i ∈ s then x else y) =
      ∏ i ∈ T, (p i * x + (1 - p i) * y) := by
  let f (i : α) := if i ∈ T then p i * x else p i
  let g (i : α) := if i ∈ T then (1 - p i) * y else 1 - p i
  calc
    _ = ∑ s : Finset α, ∏ i, if i ∈ s then f i else g i := by
      apply Finset.sum_congr rfl
      intro s _
      unfold wt
      rw [← Finset.prod_ite_mem_eq T (fun i => if i ∈ s then x else y),
        ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hT : i ∈ T <;> by_cases hs : i ∈ s <;> simp [f, g, hT, hs]
    _ = ∏ i, (f i + g i) := sum_choices f g
    _ = _ := by
      rw [← Finset.prod_ite_mem_eq T (fun i => p i * x + (1 - p i) * y)]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hT : i ∈ T <;> simp [f, g, hT]

theorem sum_wt_miss {p : α → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (T : Finset α) :
    (∑ s : Finset α, if Disjoint T s then wt p s else 0) ≤ Real.exp (-(∑ i ∈ T, p i)) := by
  calc
    _ = ∑ s : Finset α, wt p s * ∏ i ∈ T, if i ∈ s then (0 : ℝ) else 1 := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : Disjoint T s
      · have hprod : (∏ i ∈ T, if i ∈ s then (0 : ℝ) else 1) = 1 :=
          Finset.prod_eq_one fun _ hi => ite_eq_right (Finset.disjoint_left.mp h hi)
        rw [ite_eq_left h, hprod, mul_one]
      · obtain ⟨i, hi, his⟩ := Finset.not_disjoint_iff.mp h
        have hprod : (∏ j ∈ T, if j ∈ s then (0 : ℝ) else 1) = 0 :=
          Finset.prod_eq_zero hi (ite_eq_left his)
        rw [ite_eq_right h, hprod, mul_zero]
    _ = ∏ i ∈ T, (1 - p i) := by rw [sum_wt_transform]; simp
    _ ≤ ∏ i ∈ T, Real.exp (-p i) :=
      Finset.prod_le_prod₀ (fun i _ => sub_nonneg.mpr (hp i).2)
        (fun i _ => Real.one_sub_le_exp_neg (p i))
    _ = _ := by rw [← Real.exp_sum, Finset.sum_neg_distrib]

theorem sum_wt_hit {p : α → ℝ} (_hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (T : Finset α) :
    (∑ s : Finset α, if T ⊆ s then wt p s else 0) = ∏ i ∈ T, p i := by
  calc
    _ = ∑ s : Finset α, wt p s * ∏ i ∈ T, if i ∈ s then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : T ⊆ s
      · have hprod : (∏ i ∈ T, if i ∈ s then (1 : ℝ) else 0) = 1 :=
          Finset.prod_eq_one fun _ hi => ite_eq_left (h hi)
        rw [ite_eq_left h, hprod, mul_one]
      · obtain ⟨i, hi, his⟩ := Finset.not_subset.mp h
        have hprod : (∏ j ∈ T, if j ∈ s then (1 : ℝ) else 0) = 0 :=
          Finset.prod_eq_zero hi (ite_eq_right his)
        rw [ite_eq_right h, hprod, mul_zero]
    _ = _ := by rw [sum_wt_transform]; simp

theorem sum_wt_tail {p : α → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (T : Finset α) (t : ℝ) (ht : 1 ≤ t) (q : ℕ) :
    (∑ s : Finset α, if q ≤ (T ∩ s).card then wt p s else 0) * t ^ q ≤
      Real.exp (t * (∑ i ∈ T, p i)) := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  calc
    _ ≤ ∑ s : Finset α, wt p s * ∏ i ∈ T, if i ∈ s then t else 1 := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro s _
      rw [Finset.prod_ite_mem T s (fun _ => t), Finset.prod_const]
      split
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht ‹_›) (wt_nonneg hp s)
      · rw [zero_mul]
        exact mul_nonneg (wt_nonneg hp s) (pow_nonneg ht0 _)
    _ = ∏ i ∈ T, (p i * t + (1 - p i) * 1) := sum_wt_transform p T t 1
    _ ≤ ∏ i ∈ T, (1 + t * p i) := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact add_nonneg (mul_nonneg (hp i).1 ht0)
          (mul_nonneg (sub_nonneg.mpr (hp i).2) zero_le_one)
      · intro i _
        rw [mul_one, mul_comm (p i), add_comm (1 : ℝ)]
        exact add_le_add_right (sub_le_self _ (hp i).1) _
    _ ≤ Real.exp (∑ i ∈ T, t * p i) :=
      Real.prod_one_add_le_exp_sum T (fun i => mul_nonneg ht0 (hp i).1)
    _ = _ := by rw [Finset.mul_sum]

end LiuMeng
end

/-! ### Upstream module `Submission/LiuMengClique.lean` -/

section
set_option warn.sorry true
/-!
# A clique estimate for the ordered block construction

Adapted from Chenghua Liu and Boning Meng, arXiv:2611.24735v1, §3.
For the disproof it suffices to exclude four-cliques. A fixed ordered
quadruple requires six distinct chosen coordinates. Their total weight
after summing over all quadruples is at most `(r*n)^4 * (M/n)^6`.
-/

namespace LiuMeng

open scoped Classical

variable {r n : ℕ}

private def positions : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter fun e => e.1 < e.2

private def oriented (x y : Vtx r n) : Ed r n :=
  if x.1 < y.1 then (x,y) else (y,x)

private def six (f : Fin 4 → Vtx r n) : Finset (Ed r n) :=
  positions.image fun e => oriented (f e.1) (f e.2)

private theorem six_card (f : Fin 4 → Vtx r n) (hf : Function.Injective f) :
    (six f).card = 6 := by
  unfold six
  rw [Finset.card_image_iff.mpr]
  · decide
  · intro e he g hg heq
    have h₁ : e.1 < e.2 := (Finset.mem_filter.mp he).2
    have h₂ : g.1 < g.2 := (Finset.mem_filter.mp hg).2
    change oriented (f e.1) (f e.2) = oriented (f g.1) (f g.2) at heq
    unfold oriented at heq
    split at heq <;> split at heq <;>
      simp only [Prod.mk.injEq, hf.eq_iff] at heq
    · exact Prod.ext heq.1 heq.2
    · exact (lt_asymm h₁ (by rw [heq.1, heq.2]; exact h₂)).elim
    · exact (lt_asymm h₁ (by rw [heq.1, heq.2]; exact h₂)).elim
    · exact Prod.ext heq.2 heq.1

private theorem six_of_clique {s : Finset (Ed r n)} (h : ¬(graph s).CliqueFree 4) :
    ∃ f : Fin 4 → Vtx r n, Function.Injective f ∧ six f ⊆ s := by
  let f := SimpleGraph.topEmbeddingOfNotCliqueFree h
  refine ⟨f, f.injective, ?_⟩
  intro e he
  obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.mp he
  have hlt : ij.1 < ij.2 := (Finset.mem_filter.mp hij).2
  have hadj : (graph s).Adj (f ij.1) (f ij.2) :=
    f.map_rel_iff.mpr (show (SimpleGraph.completeGraph (Fin 4)).Adj ij.1 ij.2 from hlt.ne)
  rcases hadj with ⟨hxy, hmem⟩ | ⟨hyx, hmem⟩
  · simpa only [oriented, ite_eq_left hxy] using hmem
  · simpa only [oriented, ite_eq_right (not_lt.mpr hyx.le)] using hmem

private theorem clique_arithmetic (M : ℝ) (hn : 0 < n)
    (hbig : 4 * (r : ℝ)^4 * M^6 ≤ (n : ℝ)^2) :
    ((r : ℝ) * n)^4 * (M / n)^6 ≤ 1 / 4 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  calc
    _ = ((r : ℝ)^4 * M^6) / (n : ℝ)^2 := by field_simp
    _ ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
      rw [mul_comm _ (4 : ℝ), ← mul_assoc]
      exact hbig

/-- A union bound over the ordered quadruples of vertices. -/
theorem clique_bound (p : Ed r n → ℝ) (M : ℝ) (hn : 0 < n) (hM : 1 ≤ M)
    (hp : ∀ e, p e ∈ Set.Icc (0 : ℝ) 1) (hmax : ∀ e, p e ≤ M / n)
    (hbig : 4 * (r : ℝ)^4 * M^6 ≤ (n : ℝ)^2) :
    (∑ s : Finset (Ed r n), if ¬(graph s).CliqueFree 4 then wt p s else 0) ≤ 1/4 := by
  let hit (f : Fin 4 → Vtx r n) (s : Finset (Ed r n)) :=
    if Function.Injective f ∧ six f ⊆ s then wt p s else 0
  have hnn (f : Fin 4 → Vtx r n) (s : Finset (Ed r n)) : 0 ≤ hit f s := by
    unfold hit
    split
    · exact wt_nonneg hp s
    · exact le_rfl
  have hfixed (f : Fin 4 → Vtx r n) :
      (∑ s : Finset (Ed r n), hit f s) ≤ (M / n)^6 := by
    by_cases hf : Function.Injective f
    · calc
        _ = ∏ e ∈ six f, p e := by simpa only [hit, hf, true_and] using sum_wt_hit hp (six f)
        _ ≤ ∏ _e ∈ six f, M / n := Finset.prod_le_prod₀
          (fun e _ => (hp e).1) (fun e _ => hmax e)
        _ = _ := by rw [Finset.prod_const, six_card f hf]
    · simp only [hit, hf, false_and, ite_false, Finset.sum_const_zero]
      exact pow_nonneg (div_nonneg (zero_le_one.trans hM) (Nat.cast_nonneg _)) _
  calc
    _ ≤ ∑ s : Finset (Ed r n), ∑ f : Fin 4 → Vtx r n, hit f s := by
      apply Finset.sum_le_sum
      intro s _
      split
      · obtain ⟨f, hf⟩ := six_of_clique ‹¬(graph s).CliqueFree 4›
        have h := Finset.single_le_sum (f := fun g => hit g s)
          (fun g _ => hnn g s) (Finset.mem_univ f)
        exact le_trans (le_of_eq (show hit f s = wt p s from ite_eq_left hf).symm) h
      · exact Finset.sum_nonneg fun f _ => hnn f s
    _ = ∑ f : Fin 4 → Vtx r n, ∑ s : Finset (Ed r n), hit f s := Finset.sum_comm
    _ ≤ ∑ _f : Fin 4 → Vtx r n, (M / n)^6 := Finset.sum_le_sum fun f _ => hfixed f
    _ = ((r : ℝ) * n)^4 * (M / n)^6 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun]
      simp [Vtx]
    _ ≤ 1 / 4 := clique_arithmetic M hn hbig

end LiuMeng
end

/-! ### Upstream module `Submission/Coloring.lean` -/

section
set_option warn.sorry true
/-! # Coloring finite vertex sets and extracting minimal obstructions -/

/-- An independent finite extension can be colored using the existing palette when each
new vertex sees fewer vertices of the old set than there are colors. -/
theorem colorable_induce_union_of_independent_degree_lt
    {V : Type u} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) (n : ℕ)
    (hB : G.IsIndepSet (B : Set V))
    (hA : (G.induce (A : Set V)).Colorable n)
    (hdegree : ∀ y ∈ B, (A.filter (G.Adj y)).card < n) :
    (G.induce ((A ∪ B : Finset V) : Set V)).Colorable n := by
  classical
  let C : (G.induce (A : Set V)).Coloring (Fin n) := hA.some
  let used (y : V) : Finset (Fin n) :=
    (A.filter (G.Adj y)).attach.image fun z =>
      C ⟨z.1, (Finset.mem_filter.mp z.2).1⟩
  have hused_mem (y x : V) (hx : x ∈ A) (hyx : G.Adj y x) :
      C ⟨x, hx⟩ ∈ used y := by
    apply Finset.mem_image.mpr
    refine ⟨⟨x, Finset.mem_filter.mpr ⟨hx, hyx⟩⟩, by simp, rfl⟩
  have hmissing (y : V) (hy : y ∈ B) : ∃ c : Fin n, c ∉ used y := by
    have hcard : (used y).card < Fintype.card (Fin n) := by
      calc
        (used y).card ≤ (A.filter (G.Adj y)).attach.card := Finset.card_image_le
        _ = (A.filter (G.Adj y)).card := Finset.card_attach
        _ < n := hdegree y hy
        _ = Fintype.card (Fin n) := by simp
    have hne := (Finset.card_lt_iff_ne_univ (used y)).mp hcard
    by_contra hnone
    apply hne
    ext c
    simp only [Finset.mem_univ, iff_true]
    by_contra hc
    exact hnone ⟨c, hc⟩
  let pick (y : {y : V // y ∈ B}) : Fin n := Classical.choose (hmissing y.1 y.2)
  have hpick (y : {y : V // y ∈ B}) : pick y ∉ used y.1 :=
    Classical.choose_spec (hmissing y.1 y.2)
  let colour : {x : V // x ∈ (A ∪ B : Finset V)} → Fin n := fun x =>
    if hx : x.1 ∈ A then C ⟨x.1, hx⟩
    else pick ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩
  refine ⟨SimpleGraph.Coloring.mk colour ?_⟩
  intro x y hxy
  by_cases hx : x.1 ∈ A
  · by_cases hy : y.1 ∈ A
    · simp only [colour, dite_eq_left hx, dite_eq_left hy]
      exact C.valid (show (G.induce (A : Set V)).Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ from hxy)
    · simp only [colour, dite_eq_left hx, dite_eq_right hy]
      intro heq
      apply hpick ⟨y.1, (Finset.mem_union.mp y.2).resolve_left hy⟩
      rw [← heq]
      exact hused_mem y.1 x.1 hx (G.adj_symm hxy)
  · by_cases hy : y.1 ∈ A
    · simp only [colour, dite_eq_right hx, dite_eq_left hy]
      intro heq
      apply hpick ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩
      rw [heq]
      exact hused_mem x.1 y.1 hy hxy
    · exact (hB ((Finset.mem_union.mp x.2).resolve_left hx)
        ((Finset.mem_union.mp y.2).resolve_left hy) (G.ne_of_adj hxy) hxy).elim

/-- Disjoint palettes color the union of two finite induced regions. -/
theorem colorable_induce_union_add
    {V : Type u} [DecidableEq V] (G : SimpleGraph V) (A B : Finset V) (m n : ℕ)
    (hA : (G.induce (A : Set V)).Colorable m)
    (hB : (G.induce (B : Set V)).Colorable n) :
    (G.induce ((A ∪ B : Finset V) : Set V)).Colorable (m + n) := by
  classical
  let CA : (G.induce (A : Set V)).Coloring (Fin m) := hA.some
  let CB : (G.induce (B : Set V)).Coloring (Fin n) := hB.some
  let colour (x : {x : V // x ∈ (A ∪ B : Finset V)}) : Sum (Fin m) (Fin n) :=
    if hx : x.1 ∈ A then Sum.inl (CA ⟨x.1, hx⟩)
    else Sum.inr (CB ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩)
  let D : (G.induce ((A ∪ B : Finset V) : Set V)).Coloring (Sum (Fin m) (Fin n)) :=
    SimpleGraph.Coloring.mk colour (by
      intro x y hxy
      by_cases hx : x.1 ∈ A
      · by_cases hy : y.1 ∈ A
        · simp only [colour, dite_eq_left hx, dite_eq_left hy, ne_eq, Sum.inl.injEq]
          exact CA.valid (show (G.induce (A : Set V)).Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ from hxy)
        · simp [colour, hx, hy]
      · by_cases hy : y.1 ∈ A
        · simp [colour, hx, hy]
        · simp only [colour, dite_eq_right hx, dite_eq_right hy, ne_eq, Sum.inr.injEq]
          exact CB.valid (show (G.induce (B : Set V)).Adj
            ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩
            ⟨y.1, (Finset.mem_union.mp y.2).resolve_left hy⟩ from hxy))
  simpa using D.colorable

theorem exists_minimum_core
    {V : Type u} [DecidableEq V] (G : SimpleGraph V) (U : Finset V) (c : ℕ)
    (hnot : ¬(G.induce (U : Set V)).Colorable c) :
    ∃ A : Finset V, A ⊆ U ∧ ¬(G.induce (A : Set V)).Colorable c ∧
      ∀ T : Finset V, T ⊆ U → ¬(G.induce (T : Set V)).Colorable c → A.card ≤ T.card := by
  classical
  let bad := U.powerset.filter fun A : Finset V => ¬(G.induce (A : Set V)).Colorable c
  have hbad : bad.Nonempty :=
    ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl U), hnot⟩⟩
  obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image bad Finset.card hbad
  have hAU : A ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
  have hAnot : ¬(G.induce (A : Set V)).Colorable c := (Finset.mem_filter.mp hA).2
  have hminimum (T : Finset V) (hTU : T ⊆ U)
      (hT : ¬(G.induce (T : Set V)).Colorable c) : A.card ≤ T.card :=
    hmin T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTU, hT⟩)
  exact ⟨A, hAU, hAnot, hminimum⟩

/-- To bound degrees inside the core, cardinality minimality is needed only
against induced subsets of that core. The palette-zero case is included. -/
theorem le_neighbor_card_of_restricted_minimum_cardinality_core
    {V : Type u} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (n : ℕ) (hnot : ¬(G.induce (A : Set V)).Colorable n)
    (hminimum : ∀ K : Finset V, K ⊆ A →
      ¬(G.induce (K : Set V)).Colorable n → A.card ≤ K.card)
    (v : V) (hv : v ∈ A) : n ≤ (A.filter (G.Adj v)).card := by
  classical
  have hdelete : (G.induce ((A.erase v : Finset V) : Set V)).Colorable n := by
    by_contra hbad
    have hle := hminimum (A.erase v) (Finset.erase_subset v A) hbad
    have hlt := Finset.card_erase_lt_of_mem hv
    omega
  have hcover : A.erase v ∪ {v} = A := by
    ext x
    by_cases hxv : x = v
    · subst x
      simp [hv]
    · simp [hxv]
  by_contra! hlt
  have hind : G.IsIndepSet (({v} : Finset V) : Set V) := by
    intro x hx y hy hne
    exact (hne ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)).elim
  have hcol := colorable_induce_union_of_independent_degree_lt G (A.erase v) {v} n
    hind hdelete (by
      intro y hy
      obtain rfl := Finset.mem_singleton.mp hy
      exact lt_of_le_of_lt (Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.erase_subset _ _))) hlt)
  rw [hcover] at hcol
  exact hnot hcol

end

/-! ### Upstream module `Submission/LiuMengCut.lean` -/

section
set_option warn.sorry true
/-!
# The ordered cut in the Liu–Meng construction

Based on Chenghua Liu and Boning Meng, *A disproof of the El-Zahar–Erdős
conjecture*, arXiv:2611.24735, Lemma 2. We use only the sparsity hypothesis
for sets on which every pair is weak. A set of chromatic number at least
seven must contain two strong block pairs in succession. Comparing the two
cuts of two such sets gives a link between them.
-/

namespace LiuMeng

variable {r n : ℕ}

private theorem degree_count_le (s : Finset (Ed r n)) (X : Finset (Vtx r n))
    [DecidableRel (graph s).Adj] :
    (∑ x ∈ X, (X.filter ((graph s).Adj x)).card) ≤ 2 * (arcs X ∩ s).card := by
  classical
  let F := arcs X ∩ s
  let E := (X ×ˢ X).filter fun e => (graph s).Adj e.1 e.2
  have heq : E.card = ∑ x ∈ X, (X.filter ((graph s).Adj x)).card := by
    simp only [E, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  have hsub : E ⊆ F ∪ F.image Prod.swap := by
    rintro ⟨x, y⟩ h
    obtain ⟨hxy, hadj⟩ := Finset.mem_filter.mp h
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    rcases hadj with ⟨hlt, hs⟩ | ⟨hlt, hs⟩
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨hxy, hlt⟩, hs⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(y, x), Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, hx⟩, hlt⟩, hs⟩, rfl⟩)
  rw [← heq, two_mul]
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))

private def StrongPair (D : Fin r → Fin r → ℝ) (X : Finset (Vtx r n)) (i j : Fin r) : Prop :=
  i < j ∧ (n : ℝ) < (fiber X i).card * D i j ^ 12 ∧
    (n : ℝ) < (fiber X j).card * D i j ^ 12

private theorem strong_of_not_thin {D : Fin r → Fin r → ℝ} {X : Finset (Vtx r n)}
    (h : ¬Thin D X) : ∃ i j, StrongPair D X i j := by
  unfold Thin at h
  push Not at h
  exact h

private theorem strong_mono {D : Fin r → Fin r → ℝ} {X Y : Finset (Vtx r n)}
    {i j : Fin r} (hXY : X ⊆ Y) (h : StrongPair D X i j) : StrongPair D Y i j := by
  have hle (k : Fin r) : ((fiber X k).card : ℝ) ≤ (fiber Y k).card :=
    Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hXY))
  have hp : 0 ≤ D i j ^ 12 := (show Even 12 from ⟨6, rfl⟩).pow_nonneg _
  exact ⟨h.1, h.2.1.trans_le (mul_le_mul_of_nonneg_right (hle i) hp),
    h.2.2.trans_le (mul_le_mul_of_nonneg_right (hle j) hp)⟩

private theorem colorable_of_thin {D : Fin r → Fin r → ℝ} {s : Finset (Ed r n)}
    (hS : Sparse D s) {X : Finset (Vtx r n)} (hX : Thin D X) :
    ((graph s).induce (X : Set _)).Colorable 3 := by
  classical
  by_contra hnot
  obtain ⟨Q, hQX, hQnot, hQmin⟩ :=
    exists_minimum_core (graph s) X 3 hnot
  have hQ : Q.Nonempty := by
    by_contra he
    apply hQnot
    rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.coe_empty]
    exact SimpleGraph.Colorable.of_isEmpty _
  have hthin : Thin D Q := by
    by_contra h
    obtain ⟨i, j, hij⟩ := strong_of_not_thin h
    obtain ⟨hlt, hi, hj⟩ := strong_mono hQX hij
    exact (hX i j hlt).elim (not_le.mpr hi) (not_le.mpr hj)
  have hdeg : ∀ v ∈ Q, 3 ≤ (Q.filter ((graph s).Adj v)).card :=
    le_neighbor_card_of_restricted_minimum_cardinality_core (graph s) Q 3 hQnot
      (fun T hT => hQmin T (hT.trans hQX))
  have hsum : 3 * Q.card ≤ ∑ v ∈ Q, (Q.filter ((graph s).Adj v)).card := by
    simpa [Nat.mul_comm] using Finset.sum_le_sum hdeg
  exact (not_le.mpr (hS Q hQ hthin)) (hsum.trans (degree_count_le s Q))

private theorem mem_block_of_large {X : Finset (Vtx r n)} {i : Fin r} {d : ℝ}
    (h : (n : ℝ) < (fiber X i).card * d) : ∃ x ∈ X, x.1 = i := by
  have hpos : 0 < (fiber X i).card := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.cast_zero, zero_mul] at h
    exact (not_lt.mpr (Nat.cast_nonneg n)) h
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  exact ⟨x, Finset.mem_filter.mp hx⟩

private theorem two_strong_pairs {D : Fin r → Fin r → ℝ} {s : Finset (Ed r n)}
    (hS : Sparse D s) (X : Finset (Vtx r n))
    (hX : ¬((graph s).induce (X : Set _)).Colorable 6) :
    ∃ i j k l, StrongPair D X i j ∧ j ≤ k ∧ StrongPair D X k l := by
  classical
  have hth : ¬Thin D X := fun h => hX ((colorable_of_thin hS h).mono (by decide))
  let P := Finset.univ.filter fun j => ∃ i, StrongPair D X i j
  have hP : P.Nonempty := by
    obtain ⟨i, j, hij⟩ := strong_of_not_thin hth
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hij⟩⟩
  let j := P.min' hP
  obtain ⟨i, hij⟩ := (Finset.mem_filter.mp (P.min'_mem hP)).2
  let L := X.filter fun x => x.1 < j
  have hL : Thin D L := by
    by_contra h
    obtain ⟨k, l, hkl⟩ := strong_of_not_thin h
    obtain ⟨x, hx, hxl⟩ := mem_block_of_large hkl.2.2
    have hlj : l < j := hxl ▸ (show x.1 < j from (Finset.mem_filter.mp hx).2)
    have hl : l ∈ P := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, k, strong_mono (Finset.filter_subset _ _) hkl⟩
    exact (not_le.mpr hlj) (P.min'_le _ hl)
  have hR : ¬Thin D (X \ L) := by
    intro h
    have hcol := colorable_induce_union_add (graph s) L (X \ L) 3 3
      (colorable_of_thin hS hL) (colorable_of_thin hS h)
    rw [Finset.union_sdiff_of_subset (show L ⊆ X from Finset.filter_subset _ _)] at hcol
    exact hX hcol
  obtain ⟨k, l, hkl⟩ := strong_of_not_thin hR
  obtain ⟨x, hx, hxk⟩ := mem_block_of_large hkl.2.1
  obtain ⟨hxX, hxL⟩ := Finset.mem_sdiff.mp hx
  have hjk : j ≤ k := le_of_not_gt fun hkj =>
    hxL (Finset.mem_filter.mpr ⟨hxX, hxk.symm ▸ hkj⟩)
  exact ⟨i, j, k, l, hij, hjk, strong_mono Finset.sdiff_subset hkl⟩

private theorem link_of_separated_pairs
    {D : Fin r → Fin r → ℝ} {s : Finset (Ed r n)} (hO : Ordered D) (hL : Linked D s)
    {A B : Finset (Vtx r n)} (hab : NoCrossEdges (graph s) (A : Set _) (B : Set _))
    {i j k l : Fin r} (hij : StrongPair D A i j) (hjk : j ≤ k) (hkl : StrongPair D B k l) :
    False := by
  have hik := hij.1.trans_le hjk
  have hjl := hjk.trans_lt hkl.1
  have hil := hik.trans hkl.1
  have hua : (n : ℝ) ≤ (fiber A i).card * D i l :=
    hij.2.1.le.trans (mul_le_mul_of_nonneg_left (hO i j i l hij.1 hil (.inl hjl))
      (Nat.cast_nonneg _))
  have hvb : (n : ℝ) ≤ (fiber B l).card * D i l :=
    hkl.2.2.le.trans (mul_le_mul_of_nonneg_left (hO k l i l hkl.1 hil (.inr ⟨rfl, hik⟩))
      (Nat.cast_nonneg _))
  obtain ⟨x, hx, y, hy, hxy⟩ := hL i l hil (fiber A i) (fiber B l)
    (fun _ h => (Finset.mem_filter.mp h).2) (fun _ h => (Finset.mem_filter.mp h).2) hua hvb
  obtain ⟨hxA, hxi⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyB, hyl⟩ := Finset.mem_filter.mp hy
  have hlt : x.1 < y.1 := by rw [hxi, hyl]; exact hil
  exact hab hxA hyB (Or.inl ⟨hlt, hxy⟩)

/-- In a graph satisfying the ordered block conditions of Liu and Meng,
every two induced subgraphs of chromatic number at least seven have a
cross edge, even if their vertex sets overlap. -/
theorem noPair_of_good {D : Fin r → Fin r → ℝ} {s : Finset (Ed r n)}
    (hO : Ordered D) (hL : Linked D s) (hS : Sparse D s) : ¬HasPair (graph s) 7 := by
  classical
  rintro ⟨A, B, _, hab, hA, hB⟩
  have high (X : Set (Vtx r n)) (h : (7 : ℕ∞) ≤ ((graph s).induce X).chromaticNumber) :
      ¬((graph s).induce (X.toFinset : Set _)).Colorable 6 := by
    rw [Set.coe_toFinset]
    intro hc
    have hle : (7 : ℕ∞) ≤ (6 : ℕ∞) := h.trans hc.chromaticNumber_le
    exact (by decide : ¬(7 : ℕ∞) ≤ (6 : ℕ∞)) hle
  obtain ⟨i, j, k, l, hij, hjk, hkl⟩ := two_strong_pairs hS A.toFinset (high A hA)
  obtain ⟨u, v, w, z, huv, hvw, hwz⟩ := two_strong_pairs hS B.toFinset (high B hB)
  have hab' : NoCrossEdges (graph s) (A.toFinset : Set _) (B.toFinset : Set _) := by
    simpa only [Set.coe_toFinset] using hab
  rcases le_total j v with hjv | hvj
  · exact link_of_separated_pairs hO hL hab' hij (hjv.trans hvw) hwz
  · have hba : NoCrossEdges (graph s) (B.toFinset : Set _) (A.toFinset : Set _) := by
      intro _ hb _ ha h
      exact hab' ha hb h.symm
    exact link_of_separated_pairs hO hL hba huv (hvj.trans hjk) hkl

end LiuMeng
end

/-! ### Upstream module `Submission/LiuMengLink.lean` -/

section
set_option warn.sorry true
/-!
# Linking the ordered blocks with high probability

Adapted from Chenghua Liu and Boning Meng, arXiv:2611.24735v1, §§2–3.
Any failed link produces an empty rectangle of large total edge probability.
We sum over all ordered pairs of vertex subsets, counting each rectangle
only once regardless of the blocks in which it occurs.
-/

namespace LiuMeng

open scoped Classical

variable {r n : ℕ}

private theorem rectangle_mass (D : Fin r → Fin r → ℝ) (p : Ed r n → ℝ)
    (hn : 0 < n) (hD : ∀ i j, 16 * (r : ℝ) ≤ D i j)
    (he : ∀ e, p e = D e.1.1 e.2.1 ^ 3 / n)
    (i j : Fin r) (U V : Finset (Vtx r n))
    (hU : ∀ x ∈ U, x.1 = i) (hV : ∀ y ∈ V, y.1 = j)
    (hu : (n : ℝ) ≤ U.card * D i j) (hv : (n : ℝ) ≤ V.card * D i j) :
    ((r * n : ℕ) : ℝ) * 16 ≤ ∑ e ∈ U ×ˢ V, p e := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd : 0 ≤ D i j := le_trans (by positivity) (hD i j)
  have hmass := mul_le_mul (mul_le_mul hu hv hn'.le (hn'.le.trans hu)) (hD i j)
    (by positivity) (mul_nonneg (hn'.le.trans hu) (hn'.le.trans hv))
  calc
    _ ≤ (U.card : ℝ) * V.card * (D i j ^ 3 / n) := by
      rw [← mul_div_assoc, le_div_iff₀ hn', Nat.cast_mul]
      convert hmass using 1 <;> ring
    _ = ∑ _e ∈ U ×ˢ V, D i j ^ 3 / n := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.cast_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e heUV
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp heUV
      rw [he, hU _ hx, hV _ hy]

private theorem count_rectangles (hr : 0 < r) (hn : 0 < n) :
    (∑ _ : Finset (Vtx r n) × Finset (Vtx r n),
      Real.exp (-(((r * n : ℕ) : ℝ) * 16))) ≤ 1 / 4 := by
  have hexp : 16 ≤ Real.exp 16 :=
    le_trans (by norm_num : (16 : ℝ) ≤ 16 + 1) (Real.add_one_le_exp 16)
  have hbase : 4 / Real.exp 16 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (Real.exp_pos 16) (by norm_num : (0 : ℝ) < 4), one_mul]
    norm_num
    exact hexp
  calc
    _ = (4 / Real.exp 16) ^ (r * n) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
        Fintype.card_finset, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, Real.exp_neg,
        Real.exp_nat_mul, ← div_eq_mul_inv, ← div_pow]
      norm_num
    _ ≤ 4 / Real.exp 16 := pow_le_of_le_one
      (div_nonneg (by norm_num) (Real.exp_pos _).le)
      (hbase.trans (by norm_num)) (Nat.mul_pos hr hn).ne'
    _ ≤ _ := hbase

/-- The total weight of outcomes missing a required link is at most a quarter. -/
theorem link_bound (D : Fin r → Fin r → ℝ) (p : Ed r n → ℝ)
    (hr : 0 < r) (hn : 0 < n) (hD : ∀ i j, 16 * (r : ℝ) ≤ D i j)
    (hp : ∀ e, p e ∈ Set.Icc (0 : ℝ) 1)
    (he : ∀ e, p e = D e.1.1 e.2.1 ^ 3 / n) :
    (∑ s : Finset (Ed r n), if ¬Linked D s then wt p s else 0) ≤ 1 / 4 := by
  let R := Finset (Vtx r n) × Finset (Vtx r n)
  let rect (b : R) := b.1 ×ˢ b.2
  let a : ℝ := ((r * n : ℕ) : ℝ) * 16
  let cost (b : R) (s : Finset (Ed r n)) : ℝ :=
    if a ≤ ∑ e ∈ rect b, p e then
      if Disjoint (rect b) s then wt p s else 0
    else 0
  have hnonneg (b : R) (s : Finset (Ed r n)) : 0 ≤ cost b s := by
    unfold cost
    split_ifs <;> first | exact wt_nonneg hp s | exact le_rfl
  calc
    _ ≤ ∑ s : Finset (Ed r n), ∑ b : R, cost b s := by
      apply Finset.sum_le_sum
      intro s _
      split
      · rename_i h
        unfold Linked at h
        push Not at h
        obtain ⟨i, j, _, U, V, hU, hV, hu, hv, hmiss⟩ := h
        have hd : Disjoint (U ×ˢ V) s := by
          apply Finset.disjoint_left.mpr
          intro e heUV
          obtain ⟨hx, hy⟩ := Finset.mem_product.mp heUV
          exact hmiss e.1 hx e.2 hy
        have hm := rectangle_mass D p hn hD he i j U V hU hV hu hv
        calc
          wt p s = cost (U,V) s := by simp only [cost, rect, a, ite_eq_left hm, ite_eq_left hd]
          _ ≤ _ := Finset.single_le_sum (fun b _ => hnonneg b s) (Finset.mem_univ (U,V))
      · exact Finset.sum_nonneg (fun b _ => hnonneg b s)
    _ = ∑ b : R, ∑ s : Finset (Ed r n), cost b s := Finset.sum_comm
    _ ≤ ∑ _b : R, Real.exp (-a) := by
      apply Finset.sum_le_sum
      intro b _
      by_cases hm : a ≤ ∑ e ∈ rect b, p e
      · simp only [cost, ite_eq_left hm]
        exact (sum_wt_miss hp (rect b)).trans (Real.exp_le_exp.mpr (neg_le_neg hm))
      · simp only [cost, ite_eq_right hm, Finset.sum_const_zero]
        exact (Real.exp_pos _).le
    _ ≤ _ := count_rectangles hr hn

end LiuMeng
end

/-! ### Upstream module `Submission/LiuMengParameters.lean` -/

section
set_option warn.sorry true
/-!
# Choosing the scales in the ordered block construction

Adapted from Chenghua Liu and Boning Meng, arXiv:2611.24735v1, §§2–3.
The pairs are ordered by increasing second index, breaking ties by decreasing
first index. At each step the scale is raised to the twelfth power. We choose
the common block size only after fixing all these scales.
-/

namespace LiuMeng

private def rank {r : ℕ} (i j : Fin r) : ℕ := j.val * r + (r - 1 - i.val)

private theorem rank_lt {r : ℕ} {i j k l : Fin r}
    (h : j < l ∨ (j = l ∧ k < i)) : rank i j < rank k l := by
  unfold rank
  rcases h with hjl | ⟨rfl, hki⟩
  · have hm := Nat.mul_le_mul_right r (show j.val + 1 ≤ l.val from hjl)
    rw [Nat.succ_mul] at hm
    omega
  · omega

/-- A choice satisfying the linking, sparsity and clique estimates at once. -/
theorem parameters (r : ℕ) (hr : 0 < r) :
    ∃ (n : ℕ) (M : ℝ) (D : Fin r → Fin r → ℝ),
      0 < n ∧ 1 ≤ M ∧ M ≤ n ∧ 4 * (r : ℝ)^4 * M^6 ≤ (n : ℝ)^2 ∧ Ordered D ∧
      (∀ i j, 16 * (r : ℝ) ≤ D i j) ∧
      (∀ i j, 64^2 * (r : ℝ)^8 ≤ D i j ^ 3) ∧
      (∀ i j, D i j ^ 3 ≤ M) := by
  let B := max (16 * (r : ℝ)) (64^2 * (r : ℝ)^8)
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hb : 1 ≤ B :=
    (one_le_mul_of_one_le_of_one_le (by norm_num : (1 : ℝ) ≤ 16) hr').trans (le_max_left _ _)
  let D (i j : Fin r) : ℝ := B ^ (12 ^ rank i j : ℕ)
  have hd (i j : Fin r) : B ≤ D i j :=
    le_self_pow₀ hb (pow_ne_zero _ (by decide : (12 : ℕ) ≠ 0))
  have hc (i j : Fin r) : B ≤ D i j ^ 3 :=
    (hd i j).trans (le_self_pow₀ (hb.trans (hd i j)) (by decide))
  have ho : Ordered D := by
    intro i j k l _ _ h
    unfold D
    rw [← pow_mul, ← pow_succ]
    exact pow_le_pow_right₀ hb (Nat.pow_le_pow_right (by decide) (rank_lt h))
  let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨b, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun b : Fin r × Fin r => D b.1 b.2 ^ 3) Finset.univ_nonempty
  let M := D b.1 b.2 ^ 3
  have hM : 1 ≤ M := hb.trans (hc _ _)
  obtain ⟨n, hn⟩ := exists_nat_ge (max M (4 * (r : ℝ)^4 * M^6))
  have hMn := (le_max_left _ _).trans hn
  have hn' : 1 ≤ (n : ℝ) := hM.trans hMn
  exact ⟨n, M, D, by exact_mod_cast hn', hM, hMn,
    ((le_max_right _ _).trans hn).trans (le_self_pow₀ hn' (by decide)), ho,
    fun i j => (le_max_left _ _).trans (hd i j), fun i j => (le_max_right _ _).trans (hc i j),
    fun i j => hmax (i, j) (Finset.mem_univ _)⟩

end LiuMeng
end

/-! ### Upstream module `Submission/LiuMengMean.lean` -/

section
set_option warn.sorry true
/-!
# A first moment bound for thin sets of vertices

Adapted from Chenghua Liu and Boning Meng, arXiv:2611.24735, Lemma 3.
For a thin set of size m, the smaller end of each block pair has size at
most both m and n/D^12. Cubing the proposed bound lets us use the first
bound twice and the second once.
-/

namespace LiuMeng

private theorem small_end_bound {t r n m D u : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hD : 1 ≤ D)
    (hbig : 64 ^ 2 * r ^ 8 ≤ D ^ 3) (hcube : t ^ 3 * m ^ 2 = (64 * r * n) ^ 2)
    (hu : 0 ≤ u) (hum : u ≤ m) (hus : u * D ^ 12 ≤ n) :
    t * r ^ 2 * D ^ 3 * u ≤ n := by
  have hd : 0 ≤ D := zero_le_one.trans hD
  apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) hn.le
  apply le_of_mul_le_mul_right _ (pow_pos hm 2)
  calc
    (t * r ^ 2 * D ^ 3 * u) ^ 3 * m ^ 2 =
        t ^ 3 * m ^ 2 * (r ^ 6 * D ^ 9 * u ^ 3) := by ring
    _ = (64 ^ 2 * r ^ 8) * (n ^ 2 * D ^ 9 * u ^ 3) := by rw [hcube]; ring
    _ ≤ D ^ 3 * (n ^ 2 * D ^ 9 * u ^ 3) :=
      mul_le_mul_of_nonneg_right hbig (by positivity)
    _ = n ^ 2 * (u * D ^ 12) * u ^ 2 := by ring
    _ ≤ n ^ 2 * n * m ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hus (sq_nonneg _))
        (pow_le_pow_left₀ hu hum 2) (sq_nonneg _) (by positivity)
    _ = n ^ 3 * m ^ 2 := by ring

private theorem pair_bound {t r n m D u v : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hD : 1 ≤ D)
    (hbig : 64 ^ 2 * r ^ 8 ≤ D ^ 3) (hcube : t ^ 3 * m ^ 2 = (64 * r * n) ^ 2)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hum : u ≤ m) (hvm : v ≤ m)
    (hs : u * D ^ 12 ≤ n ∨ v * D ^ 12 ≤ n) :
    t * r ^ 2 * (u * v * (D ^ 3 / n)) ≤ m := by
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hn]
  rcases hs with h | h
  · have hle := small_end_bound hn hm hD hbig hcube hu hum h
    calc
      _ = (t * r ^ 2 * D ^ 3 * u) * v := by ring
      _ ≤ n * m := mul_le_mul hle hvm hv hn.le
      _ = _ := mul_comm _ _
  · have hle := small_end_bound hn hm hD hbig hcube hv hvm h
    calc
      _ = (t * r ^ 2 * D ^ 3 * v) * u := by ring
      _ ≤ n * m := mul_le_mul hle hum hu hn.le
      _ = _ := mul_comm _ _

/-- The expected number of edges of a thin set is at most its size
divided by the parameter used in the exponential moment estimate. -/
theorem mean_le {r n : ℕ} (D : Fin r → Fin r → ℝ) (p : Ed r n → ℝ)
    (X : Finset (Vtx r n)) (t : ℝ) (hr : 0 < r) (hn : 0 < n)
    (hD : ∀ i j, 1 ≤ D i j) (hbig : ∀ i j, 64 ^ 2 * (r : ℝ) ^ 8 ≤ D i j ^ 3)
    (he : ∀ e, p e = D e.1.1 e.2.1 ^ 3 / n) (hne : X.Nonempty)
    (hthin : Thin D X) (_ht : 1 ≤ t) (hcube : t ^ 3 * (X.card : ℝ) ^ 2 =
        (64 * (r : ℝ) * n) ^ 2) :
    t * (∑ e ∈ arcs X, p e) ≤ X.card := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hm : 0 < (X.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hf (i : Fin r) : ((fiber X i).card : ℝ) ≤ X.card :=
    Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
  let block (e : Ed r n) : Fin r × Fin r := (e.1.1, e.2.1)
  have hpair (b : Fin r × Fin r) :
      t * (r : ℝ) ^ 2 * (∑ e ∈ arcs X with block e = b, p e) ≤ X.card := by
    obtain ⟨i, j⟩ := b
    by_cases hij : i < j
    · have hset : (arcs X).filter (fun e => block e = (i, j)) =
          fiber X i ×ˢ fiber X j := by
        ext ⟨x, y⟩
        simp only [arcs, fiber, block, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨hx, hy⟩, _⟩, hxi, hyj⟩
          exact ⟨⟨hx, hxi⟩, hy, hyj⟩
        · rintro ⟨⟨hx, hxi⟩, hy, hyj⟩
          exact ⟨⟨⟨hx, hy⟩, by rw [hxi, hyj]; exact hij⟩, hxi, hyj⟩
      have hconst : (∑ e ∈ arcs X with block e = (i, j), p e) =
          ∑ _e ∈ fiber X i ×ˢ fiber X j, D i j ^ 3 / n := by
        rw [hset]
        apply Finset.sum_congr rfl
        intro e he'
        obtain ⟨hx, hy⟩ := Finset.mem_product.mp he'
        have hxi : e.1.1 = i := (Finset.mem_filter.mp hx).2
        have hyj : e.2.1 = j := (Finset.mem_filter.mp hy).2
        rw [he, hxi, hyj]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.cast_mul]
      exact pair_bound hn' hm (hD i j) (hbig i j) hcube (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) (hf i) (hf j) (hthin i j hij)
    · have hempty : (arcs X).filter (fun e => block e = (i, j)) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro e he' heq
        have hlt : e.1.1 < e.2.1 := (Finset.mem_filter.mp he').2
        have h : e.1.1 = i ∧ e.2.1 = j := Prod.mk.inj heq
        rw [h.1, h.2] at hlt
        exact hij hlt
      rw [hempty, Finset.sum_empty, mul_zero]
      exact hm.le
  have htotal := Finset.sum_le_sum (s := Finset.univ) (fun b _ => hpair b)
  rw [← Finset.mul_sum, Finset.sum_fiberwise, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at htotal
  apply le_of_mul_le_mul_right _ (pow_pos hr' 2)
  calc
    _ = t * (r : ℝ) ^ 2 * (∑ e ∈ arcs X, p e) := by ring
    _ ≤ _ := htotal
    _ = _ := by ring

end LiuMeng
end

/-! ### Upstream module `Submission/LiuMengCounting.lean` -/

section
set_option warn.sorry true
/-!
# Finite bounds for the sparsity event

Based on Liu and Meng, arXiv:2611.24735v1, Lemma 3. We use an exponential
moment and a generating function for the size layers in the union bound.
-/

namespace LiuMeng

theorem exists_tilt {m N : ℝ} (hm : 0 < m) (hle : m ≤ N) :
    ∃ t : ℝ, 1 ≤ t ∧ t ^ 3 * m ^ 2 = (64 * N) ^ 2 := by
  have h : 1 ≤ 64 * N / m := (one_le_div hm).mpr (by linarith)
  let a := (64 * N / m) ^ 2
  have ha : 1 ≤ a := one_le_pow₀ h
  refine ⟨a ^ (((3 : ℕ) : ℝ)⁻¹), Real.one_le_rpow ha (by norm_num), ?_⟩
  rw [Real.rpow_inv_natCast_pow (n := 3) (zero_le_one.trans ha) (by decide)]
  dsimp [a]
  field_simp

private theorem exp_nat_le (m : ℕ) : Real.exp m ≤ 3 ^ m := by
  have h := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le m
  rwa [← Real.exp_nat_mul, mul_one] at h

/-- A tail threshold of at least 3m/2 pays for an entire cardinality layer. -/
theorem thin_tail {α : Type*} [Fintype α] [DecidableEq α]
    {p : α → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (T : Finset α) (m : ℕ) (hm : 0 < m) (N t : ℝ) (ht : 1 ≤ t)
    (hcube : t ^ 3 * (m : ℝ) ^ 2 = (64 * N) ^ 2)
    (hN : 0 < N) (hmean : t * (∑ i ∈ T, p i) ≤ m) :
    (∑ s : Finset α, if 3 * m ≤ 2 * (T ∩ s).card then wt p s else 0)
      ≤ (3 / 64 : ℝ) ^ m * ((m : ℝ) / N) ^ m := by
  let q := (3 * m + 1) / 2
  have he (s : Finset α) : 3 * m ≤ 2 * (T ∩ s).card ↔ q ≤ (T ∩ s).card := by
    dsimp [q]
    omega
  simp_rw [he]
  have ht0 := zero_lt_one.trans_le ht
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hc : t ^ 3 = (64 * N / m) ^ 2 := by
    rw [div_pow, eq_div_iff (by positivity)]
    exact hcube
  have hpow : (64 * N / m) ^ m ≤ t ^ q := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← pow_mul, mul_comm m 2, pow_mul, ← hc, ← pow_mul, ← pow_mul]
    exact pow_le_pow_right₀ ht (by dsimp [q]; omega)
  have htail := (sum_wt_tail hp T t ht q).trans
    ((Real.exp_le_exp.mpr hmean).trans (exp_nat_le m))
  apply le_of_mul_le_mul_right _ (pow_pos ht0 q)
  apply htail.trans
  calc
    (3 : ℝ) ^ m = (3 / 64 : ℝ) ^ m * ((m : ℝ) / N) ^ m * (64 * N / m) ^ m := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

end LiuMeng
end

/-! ### Upstream module `Submission/LiuMengLayers.lean` -/

section
set_option warn.sorry true
/-!
# Summing the sparse-set failure probabilities

Adapted from Chenghua Liu and Boning Meng, arXiv:2611.24735v1, §§2–3.
We bound the contribution of sets of cardinality `m` by evaluating the
subset generating function at `m / N`, where `N` is the number of vertices.
-/

namespace LiuMeng

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem subset_moment (m : ℕ) (hm : 0 < m) (hmN : m ≤ Fintype.card α) :
    (∑ X : Finset α, ((m : ℝ) / Fintype.card α) ^ X.card) ≤ 3 ^ m := by
  let z : ℝ := (m : ℝ) / Fintype.card α
  have hz : 0 ≤ z := by unfold z; positivity
  have hN : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (hm.trans_le hmN).ne'
  calc
    _ = ∏ _i : α, (z + 1) := by
      rw [Fintype.prod_add (fun _ : α => z) (fun _ => (1 : ℝ))]
      simp only [Finset.prod_const, one_pow, mul_one, z]
    _ = ∏ _i : α, (1 + z) := by simp only [add_comm z]
    _ ≤ Real.exp (∑ _i : α, z) :=
      Real.prod_one_add_le_exp_sum Finset.univ (fun _ => hz)
    _ = Real.exp ((m : ℝ) * 1) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      unfold z
      rw [mul_div_cancel₀ _ hN]
    _ ≤ 3 ^ m := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _

private theorem sum_geometric_fifth (N : ℕ) :
    (∑ k ∈ Finset.range N, (1 / 5 : ℝ) ^ (k + 1)) ≤ 1 / 4 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ']
    have hshift : (∑ k ∈ Finset.range N, (1 / 5 : ℝ) ^ (k + 1 + 1)) =
        (∑ k ∈ Finset.range N, (1 / 5 : ℝ) ^ (k + 1)) * (1 / 5) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => pow_succ _ _
    rw [hshift]
    linarith

/-- A size-by-size upper bound with vanishing empty term gives a uniform
quarter budget, including when the vertex type is empty. -/
theorem layer_budget (f : Finset α → ℝ) (hzero : f ∅ = 0)
    (hf : ∀ X : Finset α, X.Nonempty →
      f X ≤ (3 / 64 : ℝ) ^ X.card * ((X.card : ℝ) / Fintype.card α) ^ X.card) :
    (∑ X, f X) ≤ 1 / 4 := by
  let N := Fintype.card α
  let layer (m : ℕ) := ∑ X : Finset α with X.card = m, f X
  have hsum : (∑ X, f X) = ∑ m ∈ Finset.range (N + 1), layer m := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (g := Finset.card)
      (fun X _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ X))) f
  have h0 : layer 0 = 0 := by
    apply Finset.sum_eq_zero
    intro X hX
    rw [Finset.card_eq_zero.mp (Finset.mem_filter.mp hX).2, hzero]
  rw [hsum, Finset.sum_range_succ', h0, add_zero]
  refine le_trans (Finset.sum_le_sum ?_) (sum_geometric_fifth N)
  intro k hk
  let m := k + 1
  have hm : 0 < m := Nat.succ_pos _
  have hmN : m ≤ N := Finset.mem_range.mp hk
  let z : ℝ := (m : ℝ) / Fintype.card α
  have hz : 0 ≤ z := by unfold z; positivity
  calc
    layer m ≤ ∑ X : Finset α with X.card = m, (3 / 64 : ℝ) ^ m * z ^ X.card := by
      apply Finset.sum_le_sum
      intro X hX
      have heq : X.card = m := (Finset.mem_filter.mp hX).2
      have h := hf X (Finset.card_pos.mp (heq.symm ▸ hm))
      rw [heq] at h ⊢
      exact h
    _ ≤ ∑ X : Finset α, (3 / 64 : ℝ) ^ m * z ^ X.card := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro X _ _
      positivity
    _ = (3 / 64 : ℝ) ^ m * ∑ X : Finset α, z ^ X.card := (Finset.mul_sum _ _ _).symm
    _ ≤ (3 / 64 : ℝ) ^ m * 3 ^ m :=
      mul_le_mul_of_nonneg_left (subset_moment m hm hmN) (by positivity)
    _ ≤ (1 / 5 : ℝ) ^ m := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

end LiuMeng
end

/-! ### Upstream module `Submission/LiuMengSparse.lean` -/

section
set_option warn.sorry true
/-!
# Sparsity in the ordered block construction

Adapted from Chenghua Liu and Boning Meng, arXiv:2611.24735v1, Lemma 3.
For each nonempty thin set we use the first moment estimate to choose a
tail bound. Summing the bounds by cardinality controls all such sets at once.
-/

namespace LiuMeng

open scoped Classical

/-- The total weight of outcomes violating sparsity is at most a quarter. -/
theorem sparse_bound {r n : ℕ} (D : Fin r → Fin r → ℝ) (p : Ed r n → ℝ)
    (hr : 0 < r) (hn : 0 < n) (hD : ∀ i j, 1 ≤ D i j)
    (hbig : ∀ i j, 64 ^ 2 * (r : ℝ) ^ 8 ≤ D i j ^ 3)
    (hp : ∀ e, p e ∈ Set.Icc (0 : ℝ) 1)
    (he : ∀ e, p e = D e.1.1 e.2.1 ^ 3 / n) :
    (∑ s : Finset (Ed r n), if ¬Sparse D s then wt p s else 0) ≤ 1 / 4 := by
  let cost (X : Finset (Vtx r n)) (s : Finset (Ed r n)) :=
    if X.Nonempty ∧ Thin D X then
      if 3 * X.card ≤ 2 * (arcs X ∩ s).card then wt p s else 0
    else 0
  have hnonneg (X : Finset (Vtx r n)) (s : Finset (Ed r n)) : 0 ≤ cost X s := by
    unfold cost
    split_ifs <;> first | exact wt_nonneg hp s | exact le_rfl
  calc
    _ ≤ ∑ s : Finset (Ed r n), ∑ X : Finset (Vtx r n), cost X s := by
      apply Finset.sum_le_sum
      intro s _
      split
      · rename_i h
        unfold Sparse at h
        push Not at h
        obtain ⟨X, hX, hthin, hmany⟩ := h
        calc
          wt p s = cost X s := by
            simp only [cost, ite_eq_left (And.intro hX hthin), ite_eq_left hmany]
          _ ≤ _ := Finset.single_le_sum (fun Y _ => hnonneg Y s) (Finset.mem_univ X)
      · exact Finset.sum_nonneg (fun X _ => hnonneg X s)
    _ = ∑ X : Finset (Vtx r n), ∑ s : Finset (Ed r n), cost X s := Finset.sum_comm
    _ ≤ 1 / 4 := by
      apply layer_budget
      · simp [cost]
      intro X hX
      by_cases hthin : Thin D X
      · simp only [cost, ite_eq_left (And.intro hX hthin)]
        have hm := Finset.card_pos.mpr hX
        have hm' : 0 < (X.card : ℝ) := Nat.cast_pos.mpr hm
        have hle : (X.card : ℝ) ≤ Fintype.card (Vtx r n) :=
          Nat.cast_le.mpr (Finset.card_le_univ X)
        obtain ⟨t, ht, hcube⟩ := exists_tilt hm' hle
        have hc : t ^ 3 * (X.card : ℝ) ^ 2 = (64 * (r : ℝ) * n) ^ 2 := by
          simpa only [Vtx, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_assoc]
            using hcube
        exact thin_tail hp (arcs X) X.card hm _ t ht hcube (hm'.trans_le hle)
          (mean_le D p X t hr hn hD hbig he hX hthin ht hc)
      · simp only [cost, hthin, and_false, ite_false, Finset.sum_const_zero]
        positivity

end LiuMeng
end

/-! ### Upstream module `Submission/UniverseTransfer.lean` -/

section
set_option warn.sorry true
section

/-!
# Universe-polymorphic lower-bound transfer

An explicit finite counterexample normally lives in universe zero, while `Works.{u}` quantifies
over vertex types in an arbitrary universe. This file supplies the graph-isomorphism and
`ULift` transfer needed to use one checked counterexample in every universe.
-/

open _root_.Set

section Iso

variable {V : Type v} {W : Type w} {G : SimpleGraph V} {H : SimpleGraph W}

/-- NoCrossEdgesness is preserved when both vertex sets are mapped by a graph isomorphism. -/
theorem NoCrossEdges.image_iso (f : G ≃g H) {A B : Set V}
    (h : NoCrossEdges G A B) :
    NoCrossEdges H (f.toEquiv '' A) (f.toEquiv '' B) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  exact h ha hb (f.map_adj_iff.mp hab)

/-- A graph isomorphism maps every target pair to a target pair. -/
theorem HasPair.image_iso (f : G ≃g H) {c : ℕ} (h : HasPair G c) : HasPair H c := by
  rcases h with ⟨A, B, hdisj, hanti, hA, hB⟩
  refine ⟨f.toEquiv '' A, f.toEquiv '' B,
    Set.disjoint_image_of_injective f.injective hdisj, hanti.image_iso f, ?_, ?_⟩
  · rw [← SimpleGraph.chromaticNumber_congr (f.induce f.toEquiv.bijOn_image)]
    exact hA
  · rw [← SimpleGraph.chromaticNumber_congr (f.induce f.toEquiv.bijOn_image)]
    exact hB

/-- The target-pair predicate is invariant under graph isomorphism. -/
theorem hasPair_congr (f : G ≃g H) {c : ℕ} : HasPair G c ↔ HasPair H c :=
  ⟨HasPair.image_iso f, HasPair.image_iso f.symm⟩

end Iso

section ULift

variable {V : Type v}

/-- Pull a graph back along the canonical equivalence `ULift V ≃ V`. -/
abbrev graphULift (G : SimpleGraph V) : SimpleGraph (ULift.{u} V) :=
  G.comap Equiv.ulift

/-- The lifted graph is canonically isomorphic to the original graph. -/
abbrev graphULiftIso (G : SimpleGraph V) : graphULift.{u} G ≃g G :=
  SimpleGraph.Iso.comap Equiv.ulift G

/-- Lifting the vertex universe does not change chromatic number. -/
theorem chromaticNumber_graphULift (G : SimpleGraph V) :
    (graphULift.{u} G).chromaticNumber = G.chromaticNumber :=
  SimpleGraph.chromaticNumber_congr (graphULiftIso G)

/-- A lifted graph is the ordinary graph-map along the inverse `ULift` equivalence. -/
theorem graphULift_eq_map (G : SimpleGraph V) :
    graphULift.{u} G = G.map Equiv.ulift.symm.toEmbedding := by
  ext x y
  simp only [graphULift, SimpleGraph.comap_adj, SimpleGraph.map_adj]
  constructor
  · intro h
    exact ⟨x.down, y.down, h, by cases x; rfl, by cases y; rfl⟩
  · rintro ⟨a, b, hab, ha, hb⟩
    subst x
    subst y
    simpa using hab

/-- Clique-freeness (for a nonempty vertex type) is unchanged by universe lifting. -/
theorem cliqueFree_graphULift_iff [Nonempty V] (G : SimpleGraph V) (n : ℕ) :
    (graphULift.{u} G).CliqueFree n ↔ G.CliqueFree n := by
  rw [graphULift_eq_map]
  exact SimpleGraph.cliqueFree_map_iff

/-- The target-pair predicate is unchanged by universe lifting. -/
theorem hasPair_graphULift_iff (G : SimpleGraph V) (c : ℕ) :
    HasPair (graphULift.{u} G) c ↔ HasPair G c :=
  hasPair_congr (graphULiftIso G)

/-- A universe-zero counterexample refutes `Works` in every universe. -/
theorem not_works_of_counterexample_zero
    {V : Type} [Fintype V] [Nonempty V] {t c d : ℕ} (G : SimpleGraph V)
    (hchrom : (d : ℕ∞) ≤ G.chromaticNumber) (hclique : G.cliqueNum < t)
    (hpair : ¬HasPair G c) : ¬Works.{u} t c d := by
  intro hworks
  apply hpair
  apply (hasPair_graphULift_iff (G := G) c).mp
  apply hworks (ULift.{u} V) (graphULift G)
  · simpa only [chromaticNumber_graphULift] using hchrom
  · rw [cliqueNum_lt_iff_cliqueFree] at hclique ⊢
    exact (cliqueFree_graphULift_iff (G := G) t).mpr hclique

end ULift

end
end

/-! ### Upstream module `Submission/Disproof.lean` -/

section
set_option warn.sorry true
/-!
# Formalizing the Liu–Meng disproof of Erdős Problem 1111

Based on Chenghua Liu and Boning Meng, *A disproof of the El-Zahar–Erdős
conjecture*, arXiv:2611.24735v1, Theorem 1 and Lemmas 2–3.
We only need a fixed clique bound. Counting four-cliques directly lets
us keep all the vertices and dispense with the high-girth deletion step.
-/

namespace LiuMeng

/-- All three requirements hold simultaneously for at least one outcome. -/
theorem exists_good (r : ℕ) (hr : 0 < r) :
    ∃ (n : ℕ) (D : Fin r → Fin r → ℝ) (s : Finset (Ed r n)),
      0 < n ∧ (∀ i j, (r : ℝ) ≤ D i j) ∧ Ordered D ∧
      Linked D s ∧ Sparse D s ∧ (graph s).CliqueFree 4 := by
  classical
  obtain ⟨n, M, D, hn, hM, hMn, hlarge, hO, hD, hbig, hmax⟩ := parameters r hr
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hDR (i j : Fin r) : (r : ℝ) ≤ D i j := by linarith only [hr', hD i j]
  have hD1 (i j : Fin r) : 1 ≤ D i j := hr'.trans (hDR i j)
  let p (e : Ed r n) := D e.1.1 e.2.1 ^ 3 / n
  have hub (e : Ed r n) : p e ≤ M / n := div_le_div_of_nonneg_right (hmax _ _) hn'.le
  have hp (e : Ed r n) : p e ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (pow_nonneg (zero_le_one.trans (hD1 _ _)) _) hn'.le,
      (hub e).trans ((div_le_one hn').mpr hMn)⟩
  have hL := link_bound D p hr hn hD hp (fun _ => rfl)
  have hS := sparse_bound D p hr hn hD1 hbig hp (fun _ => rfl)
  have hK := clique_bound p M hn hM hp hub hlarge
  by_contra h
  have htotal : (∑ s : Finset (Ed r n), wt p s) ≤
      ∑ s : Finset (Ed r n), ((if ¬Linked D s then wt p s else 0) +
        (if ¬Sparse D s then wt p s else 0) +
        (if ¬(graph s).CliqueFree 4 then wt p s else 0)) := by
    refine Finset.sum_le_sum fun s _ => ?_
    have hw := wt_nonneg hp s
    have hbad : ¬(Linked D s ∧ Sparse D s ∧ (graph s).CliqueFree 4) :=
      fun hs => h ⟨n, D, s, hn, hDR, hO, hs⟩
    split_ifs <;> first | linarith only [hw] | exact (hbad (by tauto)).elim
  rw [sum_wt, Finset.sum_add_distrib, Finset.sum_add_distrib] at htotal
  linarith only [htotal, hL, hS, hK]

/-- For every positive threshold there is a finite four-clique-free graph
reaching it in which no two anticomplete sets both require seven colors. -/
theorem counterexample (d : ℕ) (hd : 1 ≤ d) :
    ∃ (n : ℕ) (s : Finset (Ed d n)), 0 < n ∧
      (d : ℕ∞) ≤ (graph s).chromaticNumber ∧ (graph s).CliqueFree 4 ∧
      ¬HasPair (graph s) 7 := by
  obtain ⟨n, D, s, hn, hD, hO, hL, hS, hK⟩ := exists_good d hd
  exact ⟨n, s, hn, high hn hD hL, hK, noPair_of_good hO hL hS⟩

end LiuMeng

/-- No positive threshold works at the fixed parameters (4, 7). -/
theorem not_works_four_seven (d : ℕ) (hd : 1 ≤ d) : ¬Works.{u} 4 7 d := by
  obtain ⟨n, s, hn, hchrom, hclique, hpair⟩ := LiuMeng.counterexample d hd
  let : Nonempty (LiuMeng.Vtx d n) := ⟨⟨⟨0, hd⟩, ⟨0, hn⟩⟩⟩
  exact not_works_of_counterexample_zero (LiuMeng.graph s) hchrom
    ((cliqueNum_lt_iff_cliqueFree _ _).mpr hclique) hpair

/-- The full assertion in Erdős Problem 1111 is false. -/
theorem not_conjecture : ¬Conjecture.{u} := by
  intro h
  obtain ⟨d, hd, hw⟩ := h 4 7 (by decide) (by decide)
  exact not_works_four_seven d hd hw

end

/-! ### Upstream module `Submission/Official.lean` -/

section
set_option warn.sorry true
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

/-- Two sets `A` and `B` of vertices of `G` are *anticomplete* if they are disjoint and `G` has
no edge between `A` and `B`. -/
def Anticomplete {V : Type*} (G : SimpleGraph V) (A B : Set V) : Prop :=
  Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

theorem erdos_1111 :
    ¬(∀ t c : ℕ, 1 ≤ t → 1 ≤ c → ∃ d : ℕ, 1 ≤ d ∧
      ∀ (V : Type*) [Finite V] (G : SimpleGraph V),
        (d : ℕ∞) ≤ G.chromaticNumber → G.CliqueFree t →
          ∃ A B : Set V, Anticomplete G A B ∧
            (c : ℕ∞) ≤ (G.induce A).chromaticNumber ∧
            (c : ℕ∞) ≤ (G.induce B).chromaticNumber) := by
  intro h
  refine not_conjecture (fun t c ht hc => ?_)
  obtain ⟨d, hd, hw⟩ := h t c ht hc
  refine ⟨d, hd, ?_⟩
  intro V _ G hχ hω
  obtain ⟨A, B, ⟨hdj, ha⟩, hA, hB⟩ := hw V G hχ ((cliqueNum_lt_iff_cliqueFree G t).mp hω)
  exact ⟨A, B, hdj, fun {a} h₁ {b} h₂ => ha a h₁ b h₂, hA, hB⟩

end

#print axioms erdos_1111
-- 'Erdos1111.erdos_1111' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos1111
