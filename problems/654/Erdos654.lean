import Mathlib

namespace Erdos654

/-
# Erdős Problem 654

Let $f(n)$ be such that, given any $x_1,\ldots,x_n\in \mathbb{R}^2$ with no four points on a circle,
there exists some $x_i$ with at least $f(n)$ many distinct distances to other $x_j$. Estimate $f(n)$
- in particular, is it true that
\[f(n)>(1-o(1))n?\]
Or at least
\[f(n) > (1/3+c)n\]
for some $c>0$, for all large $n$?

The answer to the first question is **no**, and to the second **yes**. `erdos_654` proves both.

Formalised by Xiru An in `dawncx0825/JSP000530-pinned-distances` (`lean/Solution.lean`); the 152
modules forming its import closure are flattened here in dependency order, with the `module` and
`public` keywords removed. The final theorem is named `erdos_654` (upstream `Erdos654.both`). The
$1/3+c$ bound comes from the Solved Conjectures project, which upstream includes. No mathematical
content is changed.

Declarations that `erdos_654` does not depend on have been removed.
-/
universe u

/-! ### Upstream module `Conjectures/ErdosPinnedDistances.lean` -/

/-! Finite counting and stability for Erdős's one-third pinned-distance problem. -/

namespace ErdosPinnedDistances

open _root_.Finset AffineSubspace
abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable section
def radii (P : Finset Plane) (x : Plane) := (P.erase x).image (dist x)

def pinnedCount (P : Finset Plane) (x : Plane) := (radii P x).card

def fiber (P : Finset Plane) (x : Plane) (r : ℝ) :=
  (P.erase x).filter (fun y => dist x y = r)

def NoThreeCollinear (P : Finset Plane) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → a ≠ c → b ≠ c →
    ¬ Collinear ℝ ({a, b, c} : Set Plane)

def NoFourCocircular (P : Finset Plane) : Prop :=
  ∀ (c : Plane) (r : ℝ), (P.filter (fun p => dist c p = r)).card ≤ 3

theorem sum_fiber_card (P : Finset Plane) (x : Plane) :
    ∑ r ∈ radii P x, (fiber P x r).card = (P.erase x).card :=
  (card_eq_sum_card_image (dist x) (P.erase x)).symm

/-- Sum a statistic once per base by first grouping bases by their distance. -/
private theorem group_by_radius (P : Finset Plane) (x : Plane) (f : ℝ → ℝ) :
    ∑ r ∈ radii P x, ((fiber P x r).card : ℝ) * f r =
      ∑ a ∈ P.erase x, f (dist x a) := by
  calc
    _ = ∑ r ∈ radii P x, ∑ a ∈ fiber P x r, f (dist x a) := by
      apply sum_congr rfl
      intro r _
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl (fun a ha => congrArg f (mem_filter.mp ha).2.symm)
    _ = _ := sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem (dist x) ha) _

def totalCount (P : Finset Plane) : ℝ := ∑ x ∈ P, (pinnedCount P x : ℝ)

def pairMass (P : Finset Plane) : ℝ := (P.card : ℝ) * (P.card - 1 : ℝ)

/-- Ordered pin–base pairs whose radius class does not have exactly three sites. -/
def exceptionalPairs (P : Finset Plane) : ℝ :=
  ∑ x ∈ P, ∑ a ∈ P.erase x, if (fiber P x (dist x a)).card = 3 then 0 else 1

private theorem erase_card_real {P : Finset Plane} {x : Plane} (hx : x ∈ P) :
    ((P.erase x).card : ℝ) = (P.card : ℝ) - 1 := by
  rw [card_erase_of_mem hx, Nat.cast_sub (card_pos.mpr ⟨x, hx⟩), Nat.cast_one]

theorem fiber_mass (P : Finset Plane) :
    ∑ x ∈ P, ∑ r ∈ radii P x, ((fiber P x r).card : ℝ) = pairMass P := by
  calc
    _ = ∑ x ∈ P, ((P.card : ℝ) - 1) := by
      apply sum_congr rfl
      intro x hx
      rw [← Nat.cast_sum, sum_fiber_card, erase_card_real hx]
    _ = _ := by simp [pairMass]; ring

theorem fiber_card_le_three {P : Finset Plane} (h : NoFourCocircular P) (x : Plane) (r : ℝ) :
    (fiber P x r).card ≤ 3 := by
  exact (card_le_card (filter_subset_filter _ (erase_subset x P))).trans (h x r)

theorem exceptionalPairs_le_of_noFour {P : Finset Plane} (h : NoFourCocircular P) :
    exceptionalPairs P ≤ 2 * (3 * totalCount P - pairMass P) := by
  unfold exceptionalPairs
  calc
    _ = ∑ x ∈ P, ∑ r ∈ radii P x, ((fiber P x r).card : ℝ) *
        (if (fiber P x r).card = 3 then 0 else 1) := by
      apply sum_congr rfl
      intro x _
      exact (group_by_radius P x (fun r => if (fiber P x r).card = 3 then 0 else 1)).symm
    _ ≤ ∑ x ∈ P, ∑ r ∈ radii P x, (6 - 2 * ((fiber P x r).card : ℝ)) := by
      gcongr with x hx r hr
      generalize ht : (fiber P x r).card = t
      have hle := ht ▸ fiber_card_le_three h x r
      interval_cases t <;> norm_num
    _ = _ := by
      simp_rw [sum_sub_distrib, ← mul_sum]
      simp only [sum_const, nsmul_eq_mul]
      rw [fiber_mass, ← sum_mul]
      change totalCount P * 6 - 2 * pairMass P = _
      ring

/-- Number of pin–radius classes of a specified size. -/
def classCount (P : Finset Plane) (j : ℕ) : ℝ :=
  ∑ x ∈ P, ∑ r ∈ radii P x, if (fiber P x r).card = j then 1 else 0

/-- The exact slack identity in the arbitrary-collinearity proof. -/
theorem noFour_slack_identity {P : Finset Plane} (h : NoFourCocircular P) :
    3 * totalCount P - pairMass P = 2 * classCount P 1 + classCount P 2 := by
  have oneSum : totalCount P = ∑ x ∈ P, ∑ _r ∈ radii P x, (1 : ℝ) := by
    simp [totalCount, pinnedCount]
  rw [oneSum, ← fiber_mass]
  unfold classCount
  simp_rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro r hr
  have hp : 0 < (fiber P x r).card := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hr
    exact card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩
  have hc := fiber_card_le_three h x r
  generalize (fiber P x r).card = t at *
  interval_cases t <;> norm_num

/-- The converse estimate uses only the partition of the other sites into radii. -/
theorem slack_le_exceptionalPairs (P : Finset Plane) :
    3 * totalCount P - pairMass P ≤ 2 * exceptionalPairs P := by
  have hmass := fiber_mass P
  have oneSum : totalCount P = ∑ x ∈ P, ∑ _r ∈ radii P x, (1 : ℝ) := by
    simp [totalCount, pinnedCount]
  rw [oneSum, ← hmass]
  unfold exceptionalPairs
  conv_rhs =>
    enter [2, 2, x]
    rw [← group_by_radius P x (fun r => if (fiber P x r).card = 3 then 0 else 1)]
  simp_rw [mul_sum, ← sum_sub_distrib]
  apply sum_le_sum fun x _ => sum_le_sum fun r hr => ?_
  have hp : 0 < (fiber P x r).card := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hr
    exact card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩
  split
  · rename_i he
    norm_num [he]
  · have : (1 : ℝ) ≤ (fiber P x r).card := by exact_mod_cast hp
    linarith

/-- Passing from the average to Erdős's single-pin conclusion preserves the same constant. -/
theorem large_pin_of_mean {P : Finset Plane} {c : ℝ}
    (h : c * (P.card : ℝ)^2 < totalCount P) :
    ∃ x ∈ P, c * P.card < pinnedCount P x := by
  by_contra! hf
  have hle := sum_le_sum hf
  simp only [sum_const, nsmul_eq_mul] at hle
  unfold totalCount at h
  nlinarith

end
end ErdosPinnedDistances

/-! ### Upstream module `Axes.lean` -/

section

/- A parity version of Feng et al., arXiv:2601.22401v3, Theorem 3.
   The two axes carry nonzero even and odd integers, respectively. -/
open _root_.Finset ErdosPinnedDistances
noncomputable section
namespace JSP530
def X (t : ℝ) : Plane := !₂[t,0]
def Y (t : ℝ) : Plane := !₂[0,t]
def progression (m k : ℕ) := (range m).image fun (i : ℕ) => (2 * (i : ℝ) + k)
def signed (S : Finset ℝ) := S ∪ S.image Neg.neg
def A (m : ℕ) := signed (progression m 2)
def B (m : ℕ) := signed (progression m 1)

lemma pos {m k : ℕ} (hk : 0 < k) {a : ℝ} (ha : a ∈ progression m k) : 0 < a := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  positivity

lemma progCard (m k : ℕ) : (progression m k).card = m := by
  unfold progression
  rw [card_image_of_injective, card_range]
  intro i j h
  dsimp at h
  exact_mod_cast (show (i : ℝ) = j by linarith)

lemma signedCard (m k : ℕ) (hk : 0 < k) : (signed (progression m k)).card = 2*m := by
  unfold signed
  rw [card_union_of_disjoint, card_image_of_injective _ neg_injective, progCard, two_mul]
  rw [disjoint_left]
  intro x hx hy
  obtain ⟨y,hpy,rfl⟩ := mem_image.mp hy
  linarith [pos hk hx, pos hk hpy]

lemma xParity {m : ℕ} {x : ℝ} (hx : x ∈ A m) : ∃ i : ℤ, x = 2*i := by
  rcases mem_union.mp hx with h | h
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact ⟨i+1, by push_cast; ring⟩
  · obtain ⟨x,hpx,rfl⟩ := mem_image.mp h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hpx
    exact ⟨-(i:ℤ)-1, by push_cast; ring⟩

lemma yParity {m : ℕ} {y : ℝ} (hy : y ∈ B m) : ∃ i : ℤ, y = 2*i+1 := by
  rcases mem_union.mp hy with h | h
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact ⟨i, by push_cast; rfl⟩
  · obtain ⟨y,hpy,rfl⟩ := mem_image.mp h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hpy
    exact ⟨-(i:ℤ)-1, by push_cast; ring⟩

lemma xInj : Function.Injective X := by
  intro x y h
  simpa [X] using congrArg (fun p : Plane => p 0) h

lemma yInj : Function.Injective Y := by
  intro x y h
  simpa [Y] using congrArg (fun p : Plane => p 1) h

lemma disj (m n : ℕ) : Disjoint ((A m).image X) ((B n).image Y) := by
  rw [disjoint_left]
  intro p hp hq
  obtain ⟨x,_,rfl⟩ := mem_image.mp hp
  obtain ⟨y,hy,h⟩ := mem_image.mp hq
  have hz : y = 0 := by simpa [X,Y] using congrArg (fun p : Plane => p 1) h
  obtain ⟨i,rfl⟩ := yParity hy
  have : 2*i+1 = 0 := by exact_mod_cast hz
  omega

lemma dx (p : Plane) (x : ℝ) :
    dist p (X x) ^ 2 = (p 0 - x)^2 + (p 1)^2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, X, Real.dist_eq]

lemma dy (p : Plane) (y : ℝ) :
    dist p (Y y) ^ 2 = (p 1 - y)^2 + (p 0)^2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Y, Real.dist_eq, add_comm]

lemma roots (S : Finset ℝ) (u v : ℝ) (h : ∀ x ∈ S, x^2 - 2*u*x + v = 0)
    (hs : 1 < S.card) : S.card ≤ 2 ∧ ∃ x ∈ S, ∃ y ∈ S, x*y = v := by
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp hs
  have step : ∀ z ∈ S, (x-z)*(x+z-2*u) = 0 := by
    intro z hz
    linarith [h x hx,h z hz]
  have eq := (mul_eq_zero.mp (step y hy)).resolve_left (sub_ne_zero.mpr hne)
  refine ⟨le_trans (card_le_card (t := {x,y}) ?_) card_le_two, x,hx,y,hy,?_⟩
  · intro z hz
    simp only [mem_insert, mem_singleton]
    rcases mul_eq_zero.mp (step z hz) with h'|h'
    · left; linarith
    · right; linarith
  · linear_combination x * eq - h x hx

lemma cap (m n : ℕ) : NoFourCocircular ((A m).image X ∪ (B n).image Y) := by
  intro p r
  let S := (A m).filter fun x => dist p (X x) = r
  let T := (B n).filter fun y => dist p (Y y) = r
  let v := (p 0)^2 + (p 1)^2 - r^2
  have sx := roots S (p 0) v (by
    intro x hx
    have h := dx p x
    rw [(mem_filter.mp hx).2] at h
    dsimp [v]
    linarith)
  have sy := roots T (p 1) v (by
    intro y hy
    have h := dy p y
    rw [(mem_filter.mp hy).2] at h
    dsimp [v]
    linarith)
  have sub : ((A m).image X ∪ (B n).image Y).filter (fun a => dist p a = r) ⊆ S.image X ∪ T.image Y := by
    intro a ha
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    rcases mem_union.mp ha with h|h
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact mem_union_left _ (mem_image_of_mem X (mem_filter.mpr ⟨hx,he⟩ : x ∈ S))
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact mem_union_right _ (mem_image_of_mem Y (mem_filter.mpr ⟨hy,he⟩ : y ∈ T))
  apply le_trans (card_le_card sub)
  apply le_trans (card_union_le _ _)
  apply le_trans (Nat.add_le_add card_image_le card_image_le)
  by_contra! bad
  have hs : 1 < S.card := by by_contra! h; have := (sy (by omega)).1; omega
  have ht : 1 < T.card := by have := (sx hs).1; omega
  obtain ⟨a,ha,b,hb,hab⟩ := (sx hs).2
  obtain ⟨c,hc,d,hd,hcd⟩ := (sy ht).2
  obtain ⟨i,rfl⟩ := xParity (mem_filter.mp ha).1
  obtain ⟨j,rfl⟩ := xParity (mem_filter.mp hb).1
  obtain ⟨k,rfl⟩ := yParity (mem_filter.mp hc).1
  obtain ⟨l,rfl⟩ := yParity (mem_filter.mp hd).1
  have he : 2*i*(2*j) = (2*k+1)*(2*l+1) := by exact_mod_cast hab.trans hcd.symm
  ring_nf at he
  omega

lemma cross (m k : ℕ) (f : ℝ → Plane) (p : Plane)
    (h : ∀ a, dist p (f (-a)) = dist p (f a)) :
    (((signed (progression m k)).image f).image (dist p)).card ≤ m := by
  rw [image_image]
  apply le_trans (b := ((progression m k).image (dist p ∘ f)).card)
  · apply card_le_card
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    rcases mem_union.mp hx with hx|hx
    · exact mem_image_of_mem _ hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨a,ha,(h a).symm⟩
  · exact card_image_le.trans (progCard m k).le

lemma pinBound {m : ℕ} {s t : Finset Plane} {p : Plane} (hp : p ∈ s)
    (ht : (t.image (dist p)).card ≤ m) :
    pinnedCount (s ∪ t) p < s.card + m := by
  unfold pinnedCount radii
  rw [erase_union_distrib, image_union]
  apply lt_of_le_of_lt (card_union_le _ _)
  have h := card_image_le (s := s.erase p) (f := dist p)
  have hh := (card_le_card (image_mono (f := dist p) (erase_subset p t))).trans ht
  rw [card_erase_of_mem hp] at h
  have := card_pos.mpr ⟨p,hp⟩
  omega

/-- A parity construction for every size with strict upper bound 3n/4. -/
theorem upper (n : ℕ) : ∃ P : Finset Plane, P.card = n ∧ NoFourCocircular P ∧
    ∀ p ∈ P, 4 * pinnedCount P p < 3*n := by
  let a := (n+1)/2
  let b := n/2
  let m := (a+1)/2
  let k := (b+1)/2
  obtain ⟨S,hS,hsc⟩ := exists_subset_card_eq (s := (A m).image X) (n := a) (by
    rw [card_image_of_injective _ xInj, A, signedCard m 2 (by decide)]
    omega)
  obtain ⟨T,hT,htc⟩ := exists_subset_card_eq (s := (B k).image Y) (n := b) (by
    rw [card_image_of_injective _ yInj, B, signedCard k 1 (by decide)]
    omega)
  refine ⟨S ∪ T, ?_, ?_, ?_⟩
  · rw [card_union_of_disjoint ((disj m k).mono hS hT)]
    omega
  · intro c r
    exact (card_le_card (filter_subset_filter _ (union_subset_union hS hT))).trans (cap m k c r)
  intro p hp
  rcases mem_union.mp hp with h|h
  · have hc : (T.image (dist p)).card ≤ k := by
      apply le_trans (card_le_card (image_mono (dist p) hT))
      obtain ⟨x,_,rfl⟩ := mem_image.mp (hS h)
      apply cross
      intro z
      apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
      rw [dy, dy]
      simp [X]
    have := pinBound h hc
    omega
  · have hc : (S.image (dist p)).card ≤ m := by
      apply le_trans (card_le_card (image_mono (dist p) hS))
      obtain ⟨y,_,rfl⟩ := mem_image.mp (hT h)
      apply cross
      intro z
      apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
      rw [dx, dx]
      simp [Y]
    rw [union_comm]
    have := pinBound h hc
    omega

end JSP530

end
end
/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullSampling.lean` -/

/-! Double-sampling estimates for conflict sets in a finite range decomposition. -/

namespace ErdosPinnedDistances
namespace HullSampling
open _root_.Finset
noncomputable section
open Classical

/-- Retaining an arbitrary certificate of at most seven members in a random half-sample
has probability at least four to the power minus seven. -/
theorem half_sample_certificate {α : Type*} (F D : Finset α) (m : ℕ)
    (hF : F.card = 2*m) (hm : 14 ≤ m) (hD : D ⊆ F) (hd : D.card ≤ 7) :
    (F.powersetCard m).card ≤ 4^7 * ((F.powersetCard m).filter (D ⊆ ·)).card := by
  classical
  let d := D.card
  have hdm : d ≤ m := by dsimp [d]; omega
  rw [card_filter_powersetCard_subset D F m hD hdm,card_powersetCard,hF]
  change (2*m).choose m ≤ 4^7 * (2*m-d).choose (m-d)
  have h1 := (2*m).descFactorial_le_pow d
  have h2 := m.pow_sub_le_descFactorial d
  have h3 : 2*m ≤ 4*(m+1-d) := by dsimp [d]; omega
  have h4 := Nat.pow_le_pow_left h3 d
  rw [mul_pow 4] at h4
  have h5 : (2*m).choose d ≤ 4^7 * m.choose d := by
    apply le_of_mul_le_mul_left (a := d.factorial) _ (Nat.factorial_pos d)
    rw [← Nat.descFactorial_eq_factorial_mul_choose,mul_left_comm,← Nat.descFactorial_eq_factorial_mul_choose]
    exact h1.trans (h4.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hd) h2))
  apply le_of_mul_le_mul_right (a := m.choose d) _ (Nat.choose_pos hdm)
  rw [Nat.choose_mul hdm]
  calc
    _ ≤ (4^7 * m.choose d) * (2*m-d).choose (m-d) := Nat.mul_le_mul_right _ h5
    _ = _ := by ac_rfl

/-- The binomial expansion bounds every conflict moment, with an explicit factorial constant. -/
theorem missed_conflict_moment (m k : ℕ) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    b^k*(1-b)^m ≤ (k.factorial : ℝ) / ((m:ℝ)+1)^k := by
  have hterm :
      b^k*(1-b)^m * (m+k).choose k ≤ (b+(1-b))^(m+k) := by
    rw [add_pow]
    have h := single_le_sum (s := range (m+k+1))
      (f := fun i => b^i*(1-b)^(m+k-i)*((m+k).choose i : ℝ))
      (fun _ _ => by positivity) (mem_range.mpr (by omega : k < m+k+1))
    simpa using h
  have hc := Nat.pow_le_choose (α := ℝ) k (m+k)
  rw [show m+k+1-k=m+1 by omega] at hc
  push_cast at hc
  apply (le_div_iff₀ (by positivity)).mpr
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ hf).mp hc) (by positivity : 0 ≤ b^k*(1-b)^m)
  have hterm' : b^k*(1-b)^m * (m+k).choose k ≤ 1 := by simpa using hterm
  calc
    _ ≤ _ := hh
    _ = (b^k*(1-b)^m * (m+k).choose k)*k.factorial := by ring
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hterm' hf.le

/-- Sampling without replacement can only decrease the miss probability relative to
independent draws. The identity is integral and also covers insufficient allowed sites. -/
theorem choose_miss_bound {a n : ℕ} (ha : a ≤ n) (m : ℕ) :
    a.choose m*n^m ≤ n.choose m*a^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases hma : a ≤ m
    · rw [Nat.choose_eq_zero_of_lt (by omega : a < m+1)]
      simp
    have ham : m ≤ a := by omega
    have hnm := ham.trans ha
    have hsub : (a-m)*n ≤ (n-m)*a := by
      rw [Nat.sub_mul,Nat.sub_mul]
      have hm := Nat.mul_le_mul_left m ha
      rw [mul_comm n a]
      omega
    apply le_of_mul_le_mul_right (a := m+1) _ (by omega)
    calc
      _ = (a.choose (m+1)*(m+1))*(n^m*n) := by rw [pow_succ]; ac_rfl
      _ = (a.choose m*n^m)*((a-m)*n) := by rw [Nat.choose_succ_right_eq]; ac_rfl
      _ ≤ (n.choose m*a^m)*((n-m)*a) := Nat.mul_le_mul ih hsub
      _ = (n.choose (m+1)*(m+1))*(a^m*a) := by rw [Nat.choose_succ_right_eq]; ac_rfl
      _ = _ := by rw [pow_succ]; ac_rfl

/-- Weighted persistence, averaged over all possible halves of a fixed sample. -/
theorem certificate_double_count {α δ : Type*} (F : Finset α) (m : ℕ) (hF : F.card = 2*m)
    (hm : 14 ≤ m) (pieces : Finset α → Finset δ) (conflict : δ → Finset α)
    (havoid : ∀ d ∈ pieces F, Disjoint F (conflict d))
    (hpersist : ∀ d ∈ pieces F, ∃ D ⊆ F, D.card ≤ 7 ∧
      ∀ R ∈ F.powersetCard m, D ⊆ R → d ∈ pieces R)
    (w : δ → ℝ) (hw : ∀ d, 0 ≤ w d) :
    ((F.powersetCard m).card : ℝ) * ∑ d ∈ pieces F, w d ≤
      4^7 * ∑ R ∈ F.powersetCard m, ∑ d ∈ (pieces R).filter (fun d => Disjoint F (conflict d)), w d := by
  classical
  let H := F.powersetCard m
  let survives (R : Finset α) (d : δ) : ℝ :=
    if d ∈ pieces R ∧ Disjoint F (conflict d) then w d else 0
  have hd (d : δ) (hd : d ∈ pieces F) :
      (H.card : ℝ)*w d ≤ 4^7 * ∑ R ∈ H, survives R d := by
    obtain ⟨D,hDF,hD,hp⟩ := hpersist d hd
    have hc : (H.card : ℝ) ≤ 4^7 * ((H.filter (D ⊆ ·)).card : ℝ) := by
      exact_mod_cast half_sample_certificate F D m hF hm hDF hD
    have hsum : ∑ R ∈ H.filter (D ⊆ ·), survives R d = ((H.filter (D ⊆ ·)).card : ℝ) * w d := by
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_congr rfl
      intro R hR
      obtain ⟨hR,hDR⟩ := mem_filter.mp hR
      simp [survives,hp R hR hDR,havoid d hd]
    calc
      _ ≤ (4^7*((H.filter (D ⊆ ·)).card : ℝ))*w d := mul_le_mul_of_nonneg_right hc (hw d)
      _ = 4^7 * ∑ R ∈ H.filter (D ⊆ ·), survives R d := by rw [hsum,mul_assoc]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => by
          dsimp [survives]; split <;> simp [hw]
  rw [mul_sum]
  calc
    _ ≤ ∑ d ∈ pieces F, 4^7 * ∑ R ∈ H, survives R d := sum_le_sum hd
    _ = 4^7 * ∑ R ∈ H, ∑ d ∈ pieces F, survives R d := by rw [← mul_sum,sum_comm]
    _ ≤ _ := by
      gcongr with R hR
      rw [← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg
      · intro d hd
        exact mem_filter.mpr (mem_filter.mp hd).2
      · intro d _ _
        exact hw d

end
end HullSampling
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullMoments.lean` -/

/-! The full and half sample conflict moments, with explicit finite-population constants. -/

namespace ErdosPinnedDistances
namespace HullSampling
open _root_.Finset
noncomputable section
open Classical

private theorem extension_count {α : Type*} (P R B : Finset α) (m : ℕ)
    (hR : R ⊆ P) (hB : B ⊆ P) (hd : Disjoint R B) (hm : R.card = m) :
    ((P.powersetCard (2*m)).filter (fun F => R ⊆ F ∧ Disjoint F B)).card =
      (P.card - m - B.card).choose m := by
  have hRB : R ⊆ P \ B := by
    intro x hx
    exact mem_sdiff.mpr ⟨hR hx,Finset.disjoint_left.mp hd hx⟩
  have he : (P.powersetCard (2*m)).filter (fun F => R ⊆ F ∧ Disjoint F B) =
      ((P \ B).powersetCard (2*m)).filter (R ⊆ ·) := by
    ext F
    simp only [mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨⟨hf,hc⟩,hr,hd⟩
      exact ⟨⟨fun x hx => mem_sdiff.mpr ⟨hf hx,Finset.disjoint_left.mp hd hx⟩,hc⟩,hr⟩
    · rintro ⟨⟨hf,hc⟩,hr⟩
      exact ⟨⟨fun _ hx => (mem_sdiff.mp (hf hx)).1,hc⟩,hr,
        Finset.disjoint_left.mpr (fun _ hx => (mem_sdiff.mp (hf hx)).2)⟩
  rw [he,card_filter_powersetCard_subset _ _ _ hRB (by omega),card_sdiff_of_subset hB,hm]
  congr 1 <;> omega

private theorem moment_extensions (n m b k : ℕ) (hm : 0 < m) (hmn : 2*m ≤ n) (hb : b ≤ n-m) :
    ((n-m-b).choose m : ℝ)*((b:ℝ)/n)^k ≤
      ((n-m).choose m : ℝ)*(k.factorial/((m:ℝ)+1)^k) := by
  have hn : 0 < n := by omega
  have hnm : 0 < n-m := by omega
  have hy := choose_miss_bound (a := n-m-b) (n := n-m) (Nat.sub_le _ _) m
  have hc : (((n-m-b).choose m : ℕ):ℝ)*((n-m:ℕ):ℝ)^m ≤
      (((n-m).choose m : ℕ):ℝ)*((n-m-b:ℕ):ℝ)^m := by exact_mod_cast hy
  have hnm' : 0 < ((n-m:ℕ):ℝ) := by exact_mod_cast hnm
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hratio : (((n-m-b:ℕ):ℝ) / ((n-m:ℕ):ℝ)) ≤ 1-(b:ℝ)/n := by
    rw [Nat.cast_sub hb, Nat.cast_sub (by omega : m ≤ n)]
    have hnm'' : 0 < (n:ℝ)-m := by rw [← Nat.cast_sub (by omega : m ≤ n)]; exact hnm'
    field_simp [hn'.ne',hnm''.ne']
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (Nat.cast_nonneg (α := ℝ) m)]
  have hmiss : (((n-m-b).choose m : ℕ):ℝ) ≤ ((n-m).choose m : ℝ)*(1-(b:ℝ)/n)^m := by
    calc
      _ ≤ ((n-m).choose m : ℝ)*(((n-m-b:ℕ):ℝ)/((n-m:ℕ):ℝ))^m := by
        rwa [div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos hnm' _)]
      _ ≤ _ := by gcongr
  have hfrac : (b:ℝ)/n ≤ 1 := by
    apply (div_le_one hn').mpr; exact_mod_cast (by omega : b ≤ n)
  calc
    _ ≤ (((n-m).choose m : ℝ)*(1-(b:ℝ)/n)^m)*((b:ℝ)/n)^k :=
      mul_le_mul_of_nonneg_right hmiss (by positivity)
    _ = ((n-m).choose m : ℝ)*(((b:ℝ)/n)^k*(1-(b:ℝ)/n)^m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (missed_conflict_moment m k (by positivity) hfrac) (by positivity)

/-- The total conflict moment over full samples is bounded by the total number of
pieces over half samples, after multiplying by their respective sampling denominators. -/
theorem full_sample_moment {α δ : Type*} (P : Finset α) (m k : ℕ) (hm : 14 ≤ m)
    (hn : 2*m ≤ P.card) (pieces : Finset α → Finset δ) (conflict : δ → Finset α)
    (hsubs : ∀ d, conflict d ⊆ P)
    (havoid : ∀ F ⊆ P, ∀ d ∈ pieces F, Disjoint F (conflict d))
    (hpersist : ∀ F ∈ P.powersetCard (2*m), ∀ d ∈ pieces F, ∃ D ⊆ F, D.card ≤ 7 ∧
      ∀ R ∈ F.powersetCard m, D ⊆ R → d ∈ pieces R) :
    (∑ F ∈ P.powersetCard (2*m), ∑ d ∈ pieces F, ((conflict d).card / (P.card : ℝ))^k) /
      (P.card.choose (2*m)) ≤
      (4^7*k.factorial / ((m:ℝ)+1)^k) *
      ((∑ R ∈ P.powersetCard m, ((pieces R).card : ℝ)) / P.card.choose m) := by
  let fs := P.powersetCard (2*m)
  let rs := P.powersetCard m
  let w (d : δ) := ((conflict d).card / (P.card : ℝ))^k
  let W (F R : Finset α) := ∑ d ∈ (pieces R).filter (fun d => Disjoint F (conflict d)), w d
  have hfp (F : Finset α) (hf : F ∈ fs) : F ⊆ P ∧ F.card = 2*m := mem_powersetCard.mp hf
  have hsub (F : Finset α) (hf : F ∈ fs) :
      F.powersetCard m = rs.filter (· ⊆ F) := by
    ext R
    simp only [rs,mem_filter,mem_powersetCard]
    exact ⟨fun ⟨hRF,hRm⟩ => ⟨⟨hRF.trans (hfp F hf).1,hRm⟩,hRF⟩,
      fun ⟨⟨_,hRm⟩,hRF⟩ => ⟨hRF,hRm⟩⟩
  have hcert (F : Finset α) (hf : F ∈ fs) :
      ((2*m).choose m : ℝ)*(∑ d ∈ pieces F,w d) ≤
        4^7 * ∑ R ∈ rs, if R ⊆ F then W F R else 0 := by
    have H := certificate_double_count F m (hfp F hf).2 hm pieces conflict
      (havoid F (hfp F hf).1) (hpersist F hf) w (fun d => by dsimp [w]; positivity)
    rw [card_powersetCard,(hfp F hf).2,hsub F hf,sum_filter] at H
    exact H
  have hhalf (R : Finset α) (hr : R ∈ rs) :
      ∑ F ∈ fs, (if R ⊆ F then W F R else 0) ≤
        ((P.card-m).choose m : ℝ)*(k.factorial/((m:ℝ)+1)^k)*(pieces R).card := by
    obtain ⟨hRP,hrm⟩ := mem_powersetCard.mp hr
    have hor (F : Finset α) : (if R ⊆ F then W F R else 0) =
        ∑ d ∈ pieces R, if R ⊆ F ∧ Disjoint F (conflict d) then w d else 0 := by
      by_cases hRF : R ⊆ F <;> simp [W,sum_filter,hRF]
    simp_rw [hor]
    rw [sum_comm]
    rw [← nsmul_eq_mul',← sum_const]
    apply sum_le_sum
    intro d hd
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have hd' := havoid R hRP d hd
    have hb : (conflict d).card ≤ P.card - m := by
      have hc := card_le_card (show conflict d ⊆ P \ R from fun x hx =>
        mem_sdiff.mpr ⟨hsubs d hx,Finset.disjoint_left.mp hd'.symm hx⟩)
      rwa [card_sdiff_of_subset hRP,hrm] at hc
    rw [show (fs.filter fun F => R ⊆ F ∧ Disjoint F (conflict d)).card = _ from
      extension_count P R (conflict d) m hRP (hsubs d) hd' hrm]
    exact moment_extensions _ _ _ _ (by omega) hn hb
  have hraw :
      ((2*m).choose m : ℝ)*(∑ F ∈ fs, ∑ d ∈ pieces F,w d) ≤
        4^7 * (((P.card-m).choose m : ℝ)*(k.factorial/((m:ℝ)+1)^k)*
          ∑ R ∈ rs, ((pieces R).card : ℝ)) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ F ∈ fs, 4^7 * ∑ R ∈ rs, if R ⊆ F then W F R else 0 := sum_le_sum hcert
      _ = 4^7 * ∑ R ∈ rs, ∑ F ∈ fs, if R ⊆ F then W F R else 0 := by rw [← mul_sum,sum_comm]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [mul_sum]
        exact sum_le_sum hhalf
  have heq : ((P.card.choose (2*m):ℕ):ℝ)*((2*m).choose m : ℝ) =
      (P.card.choose m : ℝ)*((P.card-m).choose m : ℝ) := by
    exact_mod_cast (by simpa [two_mul] using
      (Nat.choose_mul (n := P.card) (k := 2*m) (s := m) (by omega)))
  have hn₂ : (0:ℝ) < P.card.choose (2*m) := by exact_mod_cast Nat.choose_pos hn
  have hnm : (0:ℝ) < P.card.choose m := by exact_mod_cast Nat.choose_pos (by omega : m ≤ P.card)
  have hp : (0:ℝ) < (P.card-m).choose m := by exact_mod_cast Nat.choose_pos (by omega : m ≤ P.card-m)
  change (∑ F ∈ fs, ∑ d ∈ pieces F, w d) / _ ≤ _ * ((∑ R ∈ rs, ((pieces R).card : ℝ)) / _)
  rw [← mul_div_assoc,div_le_div_iff₀ hn₂ hnm]
  apply le_of_mul_le_mul_right (a := ((P.card-m).choose m : ℝ)) _ hp
  calc
    _ = (((2*m).choose m : ℝ)*(∑ F ∈ fs, ∑ d ∈ pieces F,w d))*(P.card.choose (2*m) : ℝ) := by
      rw [mul_assoc,← heq]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hraw hn₂.le).trans_eq (by ring)

end
end HullSampling
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullGeometry.lean` -/

/-! Farthest-site cells and a direct linear bound for their triple vertices. -/

namespace ErdosPinnedDistances
namespace HullSampling
open _root_.Finset _root_.Set
noncomputable section
open Classical

def farthestCell (P : Finset Plane) (u : Plane) : Set Plane :=
  {x | ∀ z ∈ P, dist x z ≤ dist x u}

def hullVertices (P : Finset Plane) : Finset Plane :=
  P.filter (· ∈ (convexHull ℝ (P : Set Plane)).extremePoints ℝ)

private theorem dist_sq (x y : Plane) :
    dist x y ^ 2 = (x 0-y 0)^2 + (x 1-y 1)^2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq]

private def powerDifference (u z x : Plane) :=
  2*x 0*(z 0-u 0) + 2*x 1*(z 1-u 1) - (z 0^2+z 1^2-u 0^2-u 1^2)

private theorem power_eq (u z x : Plane) :
    powerDifference u z x = dist x u ^ 2 - dist x z ^ 2 := by
  rw [dist_sq,dist_sq]; unfold powerDifference; ring

/-- Every farthest site, including a tied site, is an extreme point of the sample hull. -/
theorem farthest_mem_hullVertices {P : Finset Plane} {x u : Plane}
    (hu : u ∈ P) (hx : x ∈ farthestCell P u) : u ∈ hullVertices P := by
  apply mem_filter.mpr ⟨hu,?_⟩
  have hsub : convexHull ℝ (P : Set Plane) ⊆ Metric.closedBall x (dist x u) := by
    apply convexHull_min _ (convex_closedBall _ _)
    exact fun z hz => Metric.mem_closedBall.mpr (by rw [dist_comm]; exact hx z hz)
  apply inter_extremePoints_subset_extremePoints_of_subset hsub
  refine ⟨subset_convexHull ℝ _ hu,?_⟩
  rw [StrictConvexSpace.extremePoints_closedBall_eq_sphere]
  exact Metric.mem_sphere.mpr (dist_comm ..)

/-- If two farthest disks share a site, their centers are separated by the
perpendicular-bisector inequalities of each other site of contact. -/
private theorem shared_site_side {P : Finset Plane} {x y a b : Plane} (ha : a ∈ P)
    (hxa : dist x a = dist x b) (hy : y ∈ farthestCell P b) :
    0 ≤ (y 0-x 0)*(a 0-b 0) + (y 1-x 1)*(a 1-b 1) := by
  have hx : powerDifference b a x = 0 := by rw [power_eq,hxa,sub_self]
  have h : 0 ≤ powerDifference b a y := by rw [power_eq]; exact sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg (hy a ha) 2)
  unfold powerDifference at hx h
  nlinarith

/-- The sign of the height of the opposite side above the middle vertex. -/
def crossHeight (a b c : Plane) :=
  (c 0 - b 0)*(a 1-b 1) + (b 0 - a 0)*(c 1-b 1)

private theorem middle_vertical_order {P : Finset Plane} {x y a b c : Plane}
    (ha : a ∈ P) (hc : c ∈ P) (hab : a 0 < b 0) (hbc : b 0 < c 0)
    (hxa : dist x a = dist x b) (hxc : dist x c = dist x b) (hy : y ∈ farthestCell P b) :
    0 ≤ (y 1-x 1) * crossHeight a b c := by
  have hA := shared_site_side ha hxa hy
  have hC := shared_site_side hc hxc hy
  unfold crossHeight
  nlinarith only [mul_nonneg (sub_nonneg.mpr hbc.le) hA, mul_nonneg (sub_nonneg.mpr hab.le) hC]

structure MiddleContact (P : Finset Plane) (x b : Plane) (positive : Bool) : Prop where
  farthest : x ∈ farthestCell P b
  witnesses : ∃ a ∈ P, ∃ c ∈ P, a 0 < b 0 ∧ b 0 < c 0 ∧
    dist x a = dist x b ∧ dist x c = dist x b ∧
    (if positive then 0 < crossHeight a b c else crossHeight a b c < 0)

/-- A hull vertex receives at most one triple center from above and one from below
when charged the middle site in horizontal order. -/
theorem MiddleContact.unique {P : Finset Plane} {x y b : Plane} {s : Bool}
    (h : MiddleContact P x b s) (h' : MiddleContact P y b s) : x = y := by
  obtain ⟨a,ha,c,hc,hab,hbc,hxa,hxc,hsgn⟩ := h.witnesses
  obtain ⟨a',ha',c',hc',hab',hbc',hya,hyc,hsgn'⟩ := h'.witnesses
  have H := middle_vertical_order ha hc hab hbc hxa hxc h'.farthest
  have H' := middle_vertical_order ha' hc' hab' hbc' hya hyc h.farthest
  have h₁ : x 1 = y 1 := by
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsgn hsgn' <;>
      nlinarith [mul_nonneg_iff.mp H, mul_nonneg_iff.mp H']
  have L := shared_site_side ha hxa h'.farthest
  have R := shared_site_side hc hxc h'.farthest
  rw [h₁,sub_self,zero_mul,add_zero] at L R
  have h₀ : x 0 = y 0 := by
    rcases mul_nonneg_iff.mp L with L | L <;> rcases mul_nonneg_iff.mp R with R | R <;> linarith
  apply PiLp.ext
  intro i
  fin_cases i <;> assumption

private theorem crossHeight_ne {P : Finset Plane} {a b c x : Plane}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hab : a 0 < b 0) (hbc : b 0 < c 0)
    (hfar : x ∈ farthestCell P b) : crossHeight a b c ≠ 0 := by
  intro hz
  have hpos : 0 < c 0 - a 0 := by linarith
  have hseg : b ∈ openSegment ℝ a c := by
    refine ⟨(c 0-b 0)/(c 0-a 0),(b 0-a 0)/(c 0-a 0),
      div_pos (sub_pos.mpr hbc) hpos,div_pos (sub_pos.mpr hab) hpos,?_,?_⟩
    · field_simp; ring
    · apply PiLp.ext
      intro i
      simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      fin_cases i
      · dsimp; field_simp; ring
      · dsimp; field_simp; unfold crossHeight at hz; linarith
  have hex := (mem_filter.mp (farthest_mem_hullVertices hb hfar)).2
  have he := hex.2 (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hc) hseg
  exact hab.ne (congrArg (fun z : Plane => z 0) he)

def TripleCenter (P : Finset Plane) (x : Plane) : Prop :=
  ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
    x ∈ farthestCell P a ∧ x ∈ farthestCell P b ∧ x ∈ farthestCell P c

private theorem middle_contact_of_triple {P : Finset Plane} {x : Plane}
    (hproj : Set.InjOn (fun y : Plane => y 0) (P : Set Plane)) (hx : TripleCenter P x) :
    ∃ b ∈ hullVertices P, ∃ s : Bool, MiddleContact P x b s := by
  obtain ⟨a,ha,b,hb,c,hc,hab,hbc,hac,hA,hB,hC⟩ := hx
  have make (a b c : Plane) (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
      (hl : a 0 < b 0) (hr : b 0 < c 0) (hA : x ∈ farthestCell P a)
      (hB : x ∈ farthestCell P b) (hC : x ∈ farthestCell P c) :
      ∃ b ∈ hullVertices P, ∃ s : Bool, MiddleContact P x b s := by
    have h₁ := (hB _ ha).antisymm (hA _ hb)
    have h₂ := (hB _ hc).antisymm (hC _ hb)
    rcases (crossHeight_ne ha hb hc hl hr hB).lt_or_gt with hn | hp
    · exact ⟨b,farthest_mem_hullVertices hb hB,false,hB,a,ha,c,hc,hl,hr,h₁,h₂,hn⟩
    · exact ⟨b,farthest_mem_hullVertices hb hB,true,hB,a,ha,c,hc,hl,hr,h₁,h₂,hp⟩
  have ab := (hproj.ne ha hb hab).lt_or_gt
  have bc := (hproj.ne hb hc hbc).lt_or_gt
  have ac := (hproj.ne ha hc hac).lt_or_gt
  dsimp at ab bc ac
  rcases ab with ab | ba <;> rcases bc with bc | cb <;> rcases ac with ac | ca <;>
    first | exact make _ _ _ ha hb hc ab bc hA hB hC
          | exact make _ _ _ ha hc hb ac cb hA hC hB
          | exact make _ _ _ hb ha hc ba ac hB hA hC
          | exact make _ _ _ hb hc ha bc ca hB hC hA
          | exact make _ _ _ hc ha hb ca ab hC hA hB
          | exact make _ _ _ hc hb ha cb ba hC hB hA

/-- In a generic horizontal frame, each finite family of triple centers has at most
two centers per extreme site. This gives a direct planar count without an Euler formula. -/
theorem triple_centers_le (P V : Finset Plane)
    (hproj : Set.InjOn (fun y : Plane => y 0) (P : Set Plane))
    (hV : ∀ x ∈ V, TripleCenter P x) : V.card ≤ 2*(hullVertices P).card := by
  choose b hb s hs using (fun x : V => middle_contact_of_triple hproj (hV x x.property))
  let f : V → ((hullVertices P) × Bool) := fun x => (⟨b x,hb x⟩, s x)
  have hInj : Function.Injective f := by
    intro x y he
    have he₁ : b x = b y := congrArg (fun p : (hullVertices P) × Bool => (p.1 : Plane)) he
    have he₂ : s x = s y := congrArg Prod.snd he
    apply Subtype.ext
    exact (hs x).unique (he₁.symm ▸ he₂.symm ▸ hs y)
  simpa [mul_comm] using Fintype.card_le_of_injective f hInj

end
end HullSampling
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullSlabs.lean` -/

/-! Vertical pieces of an intersection of affine half-planes admit bounded defining sets. -/

namespace ErdosPinnedDistances
namespace HullSampling
open _root_.Finset _root_.Set
noncomputable section
open Classical

/-- A feasible finite system of affine inequalities in one real variable is defined
by at most one lower-bound inequality and one upper-bound inequality. -/
theorem interval_certificate {α : Type*} (S : Finset α) (a b : α → ℝ)
    {x₀ : ℝ} (hfeas : ∀ i ∈ S, 0 ≤ a i*x₀+b i) :
    ∃ D ⊆ S, D.card ≤ 2 ∧ ∀ x : ℝ,
      (∀ i ∈ D, 0 ≤ a i*x+b i) → ∀ i ∈ S, 0 ≤ a i*x+b i := by
  let takeLower (f g : α → ℝ) :
      ∃ D ⊆ S, D.card ≤ 1 ∧ ∀ x : ℝ,
        (∀ i ∈ D, 0 ≤ f i*x+g i) → ∀ i ∈ S, 0 < f i → 0 ≤ f i*x+g i := by
    let pos := S.filter fun i => 0 < f i
    by_cases h : pos.Nonempty
    · obtain ⟨i,hi,hmax⟩ := pos.exists_max_image (fun j => -g j / f j) h
      obtain ⟨hiS,hfi⟩ := mem_filter.mp hi
      refine ⟨{i},singleton_subset_iff.mpr hiS,by simp,?_⟩
      intro x hx j hj hfj
      have hh := hmax j (mem_filter.mpr ⟨hj,hfj⟩)
      have hb := hx i (mem_singleton_self _)
      have hm : -g i / f i ≤ x := (div_le_iff₀ hfi).mpr (by linarith)
      linarith [(div_le_iff₀ hfj).mp (hh.trans hm)]
    · exact ⟨∅,empty_subset _,by simp,fun _ _ i hi hfi =>
        False.elim (h ⟨i,mem_filter.mpr ⟨hi,hfi⟩⟩)⟩
  obtain ⟨L,hL,hl,hleft⟩ := takeLower a b
  obtain ⟨U,hU,hu,hright⟩ := takeLower (fun i => -a i) b
  refine ⟨L ∪ U,union_subset hL hU,(card_union_le L U).trans (by omega),?_⟩
  intro x hx i hi
  rcases lt_trichotomy (a i) 0 with hneg | hzero | hpos
  · have hu := hright (-x) (fun j hj => by simpa using hx j (mem_union_right _ hj))
      i hi (by simpa using hneg)
    simpa using hu
  · simpa [hzero] using hfeas i hi
  · exact hleft x (fun j hj => hx j (mem_union_left _ hj)) i hi hpos

structure AffineHeight where
  slope : ℝ
  intercept : ℝ

def AffineHeight.eval (f : AffineHeight) (x : ℝ) : ℝ := f.slope*x+f.intercept

def AffineHeight.sub (f g : AffineHeight) : AffineHeight :=
  ⟨f.slope-g.slope,f.intercept-g.intercept⟩

theorem AffineHeight.sub_eval (f g : AffineHeight) (x : ℝ) :
    (f.sub g).eval x = f.eval x - g.eval x := by
  unfold AffineHeight.sub AffineHeight.eval
  ring

/-- A continuous domain bounded by two candidate graph edges and the remaining half-planes. -/
def slab {α : Type*} (S : Finset α) (edge : α → AffineHeight) (lower : α → Bool)
    (l u : AffineHeight) : Set Plane :=
  {p | l.eval (p 0) ≤ p 1 ∧ p 1 ≤ u.eval (p 0) ∧ ∀ i ∈ S,
    if lower i then (edge i).eval (p 0) ≤ l.eval (p 0) else u.eval (p 0) ≤ (edge i).eval (p 0)}

/-- Once the top and bottom edges of a nonempty vertical piece are retained, at most
two further inequalities certify its entire horizontal interval, including its boundary. -/
theorem slab_certificate {α : Type*} (S : Finset α) (edge : α → AffineHeight)
    (lower : α → Bool) (l u : AffineHeight) (hne : (slab S edge lower l u).Nonempty) :
    ∃ D ⊆ S, D.card ≤ 2 ∧ ∀ R, D ⊆ R → R ⊆ S →
      slab R edge lower l u = slab S edge lower l u := by
  let cut (i : α) := if lower i then l.sub (edge i) else (edge i).sub u
  have hcut (i : α) (x : ℝ) : 0 ≤ (cut i).slope*x+(cut i).intercept ↔
      (if lower i then (edge i).eval x ≤ l.eval x else u.eval x ≤ (edge i).eval x) := by
    change 0 ≤ (cut i).eval x ↔ _
    by_cases h : lower i <;> simp [cut,h,AffineHeight.sub_eval]
  obtain ⟨p,hp⟩ := hne
  obtain ⟨D,hD,hd,hI⟩ := interval_certificate S (fun i => (cut i).slope)
    (fun i => (cut i).intercept) (fun i hi => (hcut i _).mpr (hp.2.2 i hi))
  refine ⟨D,hD,hd,?_⟩
  intro R hDR hRS
  ext q
  constructor
  · rintro ⟨hL,hU,h⟩
    exact ⟨hL,hU,fun j hj => (hcut j _).mp
      (hI (q 0) (fun i hi => (hcut i _).mpr (h i (hDR hi))) j hj)⟩
  · rintro ⟨hL,hU,h⟩
    exact ⟨hL,hU,fun i hi => h i (hRS hi)⟩

end
end HullSampling
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullPieces.lean` -/

/-! Clipped farthest-site vertical pieces, their conflict sets, coverage and deletion certificates. -/

namespace ErdosPinnedDistances
namespace HullSampling
open _root_.Finset _root_.Set
noncomputable section
open Classical

def bisectorHeight (u z : Plane) : AffineHeight :=
  ⟨-(z 0-u 0)/(z 1-u 1), (z 0^2+z 1^2-u 0^2-u 1^2)/(2*(z 1-u 1))⟩

private theorem sqdist (p z : Plane) :
    dist p z ^ 2 = (p 0-z 0)^2+(p 1-z 1)^2 := by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]; simp [Real.dist_eq]

theorem farther_iff {u z p : Plane} (hne : z 1 ≠ u 1) :
    dist p z ≤ dist p u ↔
      if u 1 < z 1 then (bisectorHeight u z).eval (p 0) ≤ p 1
      else p 1 ≤ (bisectorHeight u z).eval (p 0) := by
  rw [← pow_le_pow_iff_left₀ (a := dist p z) dist_nonneg dist_nonneg (by decide : 2 ≠ 0),
      sqdist,sqdist]
  have hn := sub_ne_zero.mpr hne
  have hid : 2*(z 1-u 1)*(bisectorHeight u z).eval (p 0) =
       z 0^2+z 1^2-u 0^2-u 1^2-2*(z 0-u 0)*p 0 := by
    unfold bisectorHeight AffineHeight.eval
    field_simp; ring
  split
  · rename_i h
    conv_rhs => rw [← mul_le_mul_iff_right₀ (a := 2*(z 1-u 1)) (by linarith),hid]
    constructor <;> intro hh <;> nlinarith only [hh]
  · rename_i h
    have hn' : 2*(z 1-u 1) < 0 := by rcases lt_or_gt_of_ne hne with hh | hh <;> linarith
    conv_rhs => rw [← mul_le_mul_iff_right₀ (a := -(2*(z 1-u 1))) (by linarith)]
    constructor <;> intro hh <;> nlinarith only [hh,hid]

def edgeIds (S : Finset Plane) (u : Plane) (lo : Bool) : Finset (Option Plane) :=
  insert none (((S.erase u).filter fun z => decide (u 1 < z 1) = lo).image some)

def edgeHeight (u : Plane) (frame : ℝ) : Option Plane → AffineHeight
  | none => ⟨0,frame⟩
  | some z => bisectorHeight u z

def pieceRegion (S : Finset Plane) (u : Plane) (K : ℝ) (i j : Option Plane) : Set Plane :=
  {p | -K ≤ (edgeHeight u (-K) i).eval (p 0) ∧ (edgeHeight u K j).eval (p 0) ≤ K ∧
    p ∈ slab (S.erase u) (bisectorHeight u) (fun z => decide (u 1 < z 1))
      (edgeHeight u (-K) i) (edgeHeight u K j)}

structure Piece where
  owner : Plane
  pins : Finset Plane

def realize (P S : Finset Plane) (K : ℝ) (u : Plane) (ij : Option Plane × Option Plane) : Piece :=
  ⟨u,P.filter (· ∈ pieceRegion S u K ij.1 ij.2)⟩

def piecesOf (P : Finset Plane) (K : ℝ) (S : Finset Plane) : Finset Piece :=
  (S.biUnion fun u =>
    ((edgeIds S u true ×ˢ edgeIds S u false).image (realize P S K u))).filter (fun d => d.pins.Nonempty)

def pieceConflicts (P : Finset Plane) (d : Piece) : Finset Plane :=
  P.filter fun z => ∃ p ∈ d.pins, dist p d.owner < dist p z

theorem piece_data {P S : Finset Plane} {K : ℝ} {d : Piece} (hd : d ∈ piecesOf P K S) :
    d.pins.Nonempty ∧ ∃ u ∈ S, ∃ i ∈ edgeIds S u true, ∃ j ∈ edgeIds S u false,
      realize P S K u (i,j) = d := by
  obtain ⟨h,hp⟩ := mem_filter.mp hd
  obtain ⟨u,hu,h⟩ := mem_biUnion.mp h
  obtain ⟨⟨i,j⟩,hij,he⟩ := mem_image.mp h
  exact ⟨hp,u,hu,i,(mem_product.mp hij).1,j,(mem_product.mp hij).2,he⟩

theorem mem_pieces_of {P S : Finset Plane} {K : ℝ} {u : Plane} {i j : Option Plane}
    (hu : u ∈ S) (hi : i ∈ edgeIds S u true) (hj : j ∈ edgeIds S u false)
    (hn : (realize P S K u (i,j)).pins.Nonempty) : realize P S K u (i,j) ∈ piecesOf P K S :=
  mem_filter.mpr ⟨mem_biUnion.mpr ⟨u,hu,mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩⟩,hn⟩

theorem piece_disjoint {P S : Finset Plane} {K : ℝ} (hproj : Set.InjOn (fun z : Plane => z 1) (S : Set Plane))
    {d : Piece} (hd : d ∈ piecesOf P K S) : Disjoint S (pieceConflicts P d) := by
  obtain ⟨_,u,hu,i,_,j,_,rfl⟩ := piece_data hd
  apply Finset.disjoint_left.mpr
  intro z hz hB
  obtain ⟨p,hp,hbeat⟩ := (mem_filter.mp hB).2
  obtain ⟨_,_,hL,hU,h⟩ := (mem_filter.mp hp).2
  change dist p u < dist p z at hbeat
  by_cases he : z = u
  · simp [he] at hbeat
  have hn := hproj.ne hz hu he
  have H := h z (mem_erase_of_ne_of_mem he hz)
  apply hbeat.not_ge
  apply (farther_iff hn).mpr
  by_cases hy : u 1 < z 1
  · simp [hy] at H ⊢
    exact H.trans hL
  · simp [hy] at H ⊢
    exact hU.trans H

private theorem edge_certificate {S : Finset Plane} {u : Plane} {lo : Bool} {i : Option Plane}
    (hi : i ∈ edgeIds S u lo) : ∃ D ⊆ S, D.card ≤ 1 ∧ ∀ R, D ⊆ R → i ∈ edgeIds R u lo := by
  cases i with
  | none => exact ⟨∅,empty_subset _,by simp,fun _ _ => mem_insert_self ..⟩
  | some z =>
    have hm : z ∈ S ∧ z ≠ u ∧ decide (u 1 < z 1) = lo := by
      simpa [edgeIds,and_comm,and_left_comm,and_assoc] using hi
    refine ⟨{z},singleton_subset_iff.mpr hm.1,by simp,?_⟩
    intro R hR
    simp [edgeIds,hm.2.1,hm.2.2,hR (mem_singleton_self _)]

/-- The farthest-site pieces used for the finite pins require at most five defining sites.
The two horizontal endpoint constraints are selected by the one-dimensional certificate. -/
theorem piece_certificate {P S : Finset Plane} {K : ℝ} {d : Piece} (hd : d ∈ piecesOf P K S) :
    ∃ D ⊆ S, D.card ≤ 5 ∧ ∀ R, D ⊆ R → R ⊆ S → d ∈ piecesOf P K R := by
  obtain ⟨hne,u,hu,i,hi,j,hj,he⟩ := piece_data hd
  subst d
  obtain ⟨p,hp⟩ := hne
  obtain ⟨_,_,hslab⟩ := (mem_filter.mp hp).2
  obtain ⟨D,hD,hd,hpersist⟩ := slab_certificate _ _ _ _ _ ⟨p,hslab⟩
  obtain ⟨I,hI,hi',hkeepI⟩ := edge_certificate hi
  obtain ⟨J,hJ,hj',hkeepJ⟩ := edge_certificate hj
  let E := insert u ((D ∪ I) ∪ J)
  have hs : D ⊆ S := hD.trans (erase_subset ..)
  refine ⟨E,insert_subset hu (union_subset (union_subset hs hI) hJ),?_,?_⟩
  · have h1 := card_union_le D I
    have h2 := card_union_le (D ∪ I) J
    dsimp [E]
    have h3 := card_insert_le u ((D ∪ I) ∪ J)
    omega
  intro R hER hRS
  have huR : u ∈ R := hER (mem_insert_self ..)
  have hdR : D ⊆ R.erase u := fun z hz =>
    mem_erase_of_ne_of_mem (mem_erase.mp (hD hz)).1 (hER (by simp [E,hz]))
  have hreg := hpersist (R.erase u) hdR (erase_subset_erase u hRS)
  have eq : realize P R K u (i,j) = realize P S K u (i,j) := by
    apply congrArg (Piece.mk u)
    change P.filter (· ∈ pieceRegion R u K i j) = P.filter (· ∈ pieceRegion S u K i j)
    apply filter_congr
    intro z _
    simp only [pieceRegion,Set.mem_ofPred_eq,hreg]
  rw [← eq]
  exact mem_pieces_of huR (hkeepI R fun z hz => hER (by simp [E,hz]))
    (hkeepJ R fun z hz => hER (by simp [E,hz])) (eq ▸ ⟨p,hp⟩)

/-- Every ambient pin inside the frame belongs to a vertical piece. -/
theorem pieces_cover (P S : Finset Plane) (K : ℝ)
    (hproj : Set.InjOn (fun z : Plane => z 1) (S : Set Plane)) (hs : S.Nonempty)
    {p : Plane} (hp : p ∈ P) (hlo : -K ≤ p 1) (hhi : p 1 ≤ K) :
    ∃ d ∈ piecesOf P K S, p ∈ d.pins := by
  obtain ⟨u,hu,huFar⟩ := S.exists_max_image (dist p) hs
  let L := edgeIds S u true
  let U := edgeIds S u false
  have hL : none ∈ L := mem_insert_self ..
  have hU : none ∈ U := mem_insert_self ..
  let lo (i : Option Plane) := (edgeHeight u (-K) i).eval (p 0)
  let hi (i : Option Plane) := (edgeHeight u K i).eval (p 0)
  obtain ⟨i,hiL,hmax⟩ := L.exists_max_image lo ⟨none,hL⟩
  obtain ⟨j,hjU,hmin⟩ := U.exists_min_image hi ⟨none,hU⟩
  have actual {z : Plane} (hz : z ∈ S.erase u) := (farther_iff (p := p)
    (hproj.ne (mem_of_mem_erase hz) hu (mem_erase.mp hz).1)).mp (huFar z (mem_of_mem_erase hz))
  have lo_ok (a : Option Plane) (ha : a ∈ L) : lo a ≤ p 1 := by
    cases a with
    | none => simpa [lo,edgeHeight,AffineHeight.eval] using hlo
    | some z =>
      have h : z ∈ S.erase u ∧ u 1 < z 1 := by simpa [L,edgeIds] using ha
      simpa [lo,edgeHeight,h.2] using actual h.1
  have hi_ok (a : Option Plane) (ha : a ∈ U) : p 1 ≤ hi a := by
    cases a with
    | none => simpa [hi,edgeHeight,AffineHeight.eval] using hhi
    | some z =>
      have h : z ∈ S.erase u ∧ ¬ u 1 < z 1 := by simpa [U,edgeIds] using ha
      simpa [hi,edgeHeight,h.2] using actual h.1
  have hpin : p ∈ (realize P S K u (i,j)).pins := by
    apply mem_filter.mpr ⟨hp,?_⟩
    refine ⟨by simpa [lo,edgeHeight,AffineHeight.eval] using hmax none hL,
      by simpa [hi,edgeHeight,AffineHeight.eval] using hmin none hU,
      lo_ok i hiL,hi_ok j hjU,?_⟩
    intro z hz
    by_cases h : u 1 < z 1
    · simp [h]
      exact hmax (some z) (by simp [L,edgeIds,h,(mem_erase.mp hz).1,(mem_erase.mp hz).2])
    · simp [h]
      exact hmin (some z) (by simp [U,edgeIds,le_of_not_gt h,(mem_erase.mp hz).1,(mem_erase.mp hz).2])
  exact ⟨_,mem_pieces_of hu hiL hjU ⟨p,hpin⟩,hpin⟩

end
end HullSampling
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullNeighbors.lean` -/

/-! Every pair of co-farthest sites belongs to a farthest triple. -/

namespace ErdosPinnedDistances
namespace HullSampling
open _root_.Set _root_.Finset EuclideanGeometry AffineSubspace
noncomputable section
open Classical

/-- Move along the pair's bisector toward the circumcenter of any third site.
The first contact with the remaining sites produces a triple center. -/
theorem farthest_pair_extends {S : Finset Plane} (hs : NoThreeCollinear S)
    (hn : 3 ≤ S.card) {u v x : Plane} (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v)
    (hx : x ∈ farthestCell S u) (hx' : x ∈ farthestCell S v) :
    ∃ y, TripleCenter S y ∧ y ∈ farthestCell S u ∧ y ∈ farthestCell S v := by
  let Q := (S.erase u).erase v
  have hv' := mem_erase_of_ne_of_mem hne.symm hv
  have hQ : Q.Nonempty := by
    apply card_pos.mp
    rw [show Q = _ from rfl,card_erase_of_mem hv',card_erase_of_mem hu]
    omega
  obtain ⟨w,hw⟩ := id hQ
  obtain ⟨hwv,hwu,hwS⟩ : w ≠ v ∧ w ≠ u ∧ w ∈ S := by simpa [Q,and_assoc] using hw
  have hNC := hs _ hu _ hv _ hwS hne hwu.symm hwv.symm
  let T : Affine.Simplex ℝ Plane 2 := ⟨![u,v,w],affineIndependent_iff_not_collinear_set.mpr hNC⟩
  let z := T.circumcenter
  have huz : dist z u = T.circumradius := T.dist_circumcenter_eq_circumradius' 0
  have hvz : dist z v = T.circumradius := T.dist_circumcenter_eq_circumradius' 1
  have hwz : dist z w = T.circumradius := T.dist_circumcenter_eq_circumradius' 2
  let f (p : Plane) := Q.sup' hQ (dist p)
  have hf : Continuous f := Continuous.finset_sup'_apply hQ fun _ _ => continuous_id.dist continuous_const
  have hbis (p : Plane) : p ∈ perpBisector u v ↔ dist p u = dist p v := mem_perpBisector_iff_dist_eq
  have hxB := (hbis x).mpr ((hx' u hu).antisymm (hx v hv))
  have hzB := (hbis z).mpr (huz.trans hvz.symm)
  have hxf : f x ≤ dist x u := sup'_le hQ _ (fun a ha => hx a (mem_of_mem_erase (mem_of_mem_erase ha)))
  have hzf : dist z u ≤ f z := by rw [huz,← hwz]; exact le_sup' (dist z) hw
  obtain ⟨y,hy,he⟩ := (perpBisector u v).convex.isPreconnected.intermediate_value₂
    hxB hzB hf.continuousOn (continuous_id.dist continuous_const).continuousOn hxf hzf
  obtain ⟨a,ha,hya⟩ := exists_mem_eq_sup' hQ (dist y)
  obtain ⟨hav,hau,haS⟩ : a ≠ v ∧ a ≠ u ∧ a ∈ S := by simpa [Q,and_assoc] using ha
  have huv := (hbis y).mp hy
  have hye : dist y a = dist y u := hya.symm.trans he
  have hF : y ∈ farthestCell S u := by
    intro b hb
    by_cases hu' : b = u
    · simp [hu']
    by_cases hv' : b = v
    · simpa [hv'] using huv.ge
    exact (le_sup' (dist y) (mem_erase_of_ne_of_mem hv' (mem_erase_of_ne_of_mem hu' hb))).trans he.le
  have hV : y ∈ farthestCell S v := fun b hb => (hF b hb).trans_eq huv
  exact ⟨y,⟨u,hu,v,hv,a,haS,hne,hav.symm,hau.symm,hF,hV,fun b hb => (hF b hb).trans_eq hye.symm⟩,
    hF,hV⟩

def coFarthestPairs (S : Finset Plane) : Finset (Plane × Plane) :=
  (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ∃ x, x ∈ farthestCell S p.1 ∧ x ∈ farthestCell S p.2)

/-- There are at most eighteen ordered co-farthest pairs per hull vertex. -/
theorem coFarthestPairs_card (S : Finset Plane) (hs : NoThreeCollinear S) (hc : NoFourCocircular S)
    (hn : 3 ≤ S.card) (hp : Set.InjOn (fun x : Plane => x 0) (S : Set Plane)) :
    (coFarthestPairs S).card ≤ 18 * (hullVertices S).card := by
  let A := coFarthestPairs S
  have ext (q : Plane × Plane) (hq : q ∈ A) :
      ∃ x, TripleCenter S x ∧ x ∈ farthestCell S q.1 ∧ x ∈ farthestCell S q.2 := by
    obtain ⟨hm,hne,x,h₁,h₂⟩ := mem_filter.mp hq
    exact farthest_pair_extends hs hn (mem_product.mp hm).1 (mem_product.mp hm).2 hne h₁ h₂
  let C (q : Plane × Plane) := if h : q ∈ A then (ext q h).choose else 0
  have hC (q : Plane × Plane) (hq : q ∈ A) :
      TripleCenter S (C q) ∧ C q ∈ farthestCell S q.1 ∧ C q ∈ farthestCell S q.2 := by
    simpa [C,hq] using (ext q hq).choose_spec
  let V := A.image C
  have hV := triple_centers_le S V hp (fun x hx => by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx; exact (hC q hq).1)
  have hnon : S.Nonempty := card_pos.mp (by omega)
  let row (x : Plane) := S.filter fun z => dist x z = S.sup' hnon (dist x)
  have hrow (x : Plane) : (row x).card ≤ 3 := hc x _
  have hmem {x z : Plane} (h : x ∈ farthestCell S z) (hz : z ∈ S) : z ∈ row x := by
    exact mem_filter.mpr ⟨hz,(le_sup' (dist x) hz).antisymm (sup'_le hnon _ h)⟩
  have hin (x : Plane) : A.filter (C · = x) ⊆ row x ×ˢ row x := by
    intro q hq
    obtain ⟨hA,he⟩ := mem_filter.mp hq
    rw [← he]
    obtain ⟨hm,_⟩ := mem_filter.mp hA
    exact mem_product.mpr ⟨hmem (hC q hA).2.1 (mem_product.mp hm).1,
      hmem (hC q hA).2.2 (mem_product.mp hm).2⟩
  calc
    A.card = ∑ x ∈ V, (A.filter (C · = x)).card := card_eq_sum_card_fiberwise (fun _ h => mem_image_of_mem _ h)
    _ ≤ ∑ _x ∈ V, 9 := sum_le_sum fun x _ => (Finset.card_le_card (hin x)).trans
      (by rw [card_product]; exact Nat.mul_le_mul (hrow x) (hrow x))
    _ ≤ _ := by simp; omega

end
end HullSampling
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullOverlay.lean` -/

/-! A linear bound on the overlay of two one-dimensional subdivisions with tied boundaries. -/

namespace ErdosPinnedDistances
namespace HullSampling
open _root_.Finset
noncomputable section
open Classical

def IntervalOn (X s : Finset ℝ) : Prop :=
  s ⊆ X ∧ ∀ a ∈ s, ∀ b ∈ s, ∀ x ∈ X, a ≤ x → x ≤ b → x ∈ s

/-- Charge every intersection to the later of its two left endpoints. A point with
multiplicity at most k accounts for at most k pairs for either owning interval. -/
theorem interval_overlay {α β : Type u} (X : Finset ℝ) (L : Finset α) (U : Finset β)
    (A : α → Finset ℝ) (B : β → Finset ℝ) (k : ℕ)
    (hA : ∀ i ∈ L, IntervalOn X (A i)) (hB : ∀ j ∈ U, IntervalOn X (B j))
    (hmA : ∀ x ∈ X, (L.filter (x ∈ A ·)).card ≤ k)
    (hmB : ∀ x ∈ X, (U.filter (x ∈ B ·)).card ≤ k) :
    ((L ×ˢ U).filter (fun p => ((A p.1) ∩ (B p.2)).Nonempty)).card ≤
      k*(L.card+U.card) := by
  let left (s : Finset ℝ) := if h : s.Nonempty then s.min' h else 0
  have left_mem {s : Finset ℝ} (hs : s.Nonempty) : left s ∈ s := by simpa [left,hs] using min'_mem s hs
  have left_le {s : Finset ℝ} {x : ℝ} (hx : x ∈ s) : left s ≤ x := by
    simp only [left,dite_eq_left (show s.Nonempty from ⟨x,hx⟩)]
    exact min'_le _ _ hx
  let S := (L ×ˢ U).filter (fun p => ((A p.1) ∩ (B p.2)).Nonempty)
  let Q := S.filter (fun p => left (B p.2) ≤ left (A p.1))
  let R := S \ Q
  have hQ (i : α) : Q.filter (fun p => p.1 = i) ⊆
      {i} ×ˢ U.filter (left (A i) ∈ B ·) := by
    rintro ⟨i',j⟩ hh
    obtain ⟨hQ,he⟩ := mem_filter.mp hh
    change i' = i at he
    subst i'
    obtain ⟨hS,hord⟩ := mem_filter.mp hQ
    obtain ⟨hLU,x,hx⟩ := mem_filter.mp hS
    obtain ⟨hi,hj⟩ := mem_product.mp hLU
    obtain ⟨hxA,hxB⟩ := mem_inter.mp hx
    have hl := left_mem (show (A i).Nonempty from ⟨_,hxA⟩)
    refine mem_product.mpr ⟨mem_singleton_self _,mem_filter.mpr ⟨hj,?_⟩⟩
    exact (hB j hj).2 _ (left_mem ⟨_,hxB⟩) _ hxB _ ((hA i hi).1 hl) hord (left_le hxA)
  have hR (j : β) : R.filter (fun p => p.2 = j) ⊆
      L.filter (left (B j) ∈ A ·) ×ˢ {j} := by
    rintro ⟨i,j'⟩ hh
    obtain ⟨hR,he⟩ := mem_filter.mp hh
    change j' = j at he
    subst j'
    obtain ⟨hS,hnot⟩ := mem_sdiff.mp hR
    have hord : left (A i) ≤ left (B j) :=
      le_of_not_ge (fun hh => hnot (mem_filter.mpr ⟨hS,hh⟩))
    obtain ⟨hLU,x,hx⟩ := mem_filter.mp hS
    obtain ⟨hi,hj⟩ := mem_product.mp hLU
    obtain ⟨hxA,hxB⟩ := mem_inter.mp hx
    have hl := left_mem (show (B j).Nonempty from ⟨_,hxB⟩)
    refine mem_product.mpr ⟨mem_filter.mpr ⟨hi,?_⟩,mem_singleton_self _⟩
    exact (hA i hi).2 _ (left_mem ⟨_,hxA⟩) _ hxA _ ((hB j hj).1 hl) hord (left_le hxB)
  have M {ι : Type u} (I : Finset ι) (W : ι → Finset ℝ) (hw : ∀ i ∈ I, IntervalOn X (W i))
      (hm : ∀ x ∈ X, (I.filter (x ∈ W ·)).card ≤ k) (x : ℝ) :
      (I.filter (x ∈ W ·)).card ≤ k := by
    by_cases hx : x ∈ X
    · exact hm x hx
    have he : I.filter (x ∈ W ·) = ∅ := eq_empty_iff_forall_notMem.mpr (fun i hi => by
      obtain ⟨hiI,hix⟩ := mem_filter.mp hi
      exact hx ((hw i hiI).1 hix))
    simp [he]
  have qbound : Q.card ≤ L.card*k := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := L)
      (fun p hp => (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1)]
    calc
      _ ≤ ∑ _i ∈ L, k := sum_le_sum fun i _ => (Finset.card_le_card (hQ i)).trans
        (by simpa using M U B hB hmB (left (A i)))
      _ = _ := by simp
  have rbound : R.card ≤ U.card*k := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := U)
      (fun p hp => (mem_product.mp (mem_filter.mp (mem_sdiff.mp hp).1).1).2)]
    calc
      _ ≤ ∑ _i ∈ U, k := sum_le_sum fun j _ => (Finset.card_le_card (hR j)).trans
        (by simpa using M L A hA hmA (left (B j)))
      _ = _ := by simp
  have htotal := card_sdiff_add_card_eq_card (filter_subset (fun p => left (B p.2) ≤ left (A p.1)) S)
  change R.card + Q.card = S.card at htotal
  change S.card ≤ _
  rw [← htotal,mul_add,mul_comm k L.card,mul_comm k U.card]
  omega

end
end HullSampling
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullActive.lean` -/

/-! Active lower and upper edges form interval families of multiplicity at most four. -/

namespace ErdosPinnedDistances
namespace HullSampling
open _root_.Finset _root_.Set
noncomputable section
open Classical

def abscissas (P S : Finset Plane) (u : Plane) : Finset ℝ :=
  (P.filter (· ∈ farthestCell S u)).image (fun p => p 0)

def score (u : Plane) (K : ℝ) (lo : Bool) (i : Option Plane) : AffineHeight :=
  if lo then edgeHeight u (-K) i else
    ⟨-(edgeHeight u K i).slope,-(edgeHeight u K i).intercept⟩

theorem score_upper (u : Plane) (K : ℝ) (i : Option Plane) (x : ℝ) :
    (score u K false i).eval x = -(edgeHeight u K i).eval x := by
  simp [score,AffineHeight.eval]; ring

def active (P S : Finset Plane) (u : Plane) (K : ℝ) (lo : Bool) (i : Option Plane) : Finset ℝ :=
  (abscissas P S u).filter fun x =>
    ∀ j ∈ edgeIds S u lo, (score u K lo j).eval x ≤ (score u K lo i).eval x

private theorem linear_between (f g : AffineHeight) {a b x : ℝ}
    (ha : f.eval a ≤ g.eval a) (hb : f.eval b ≤ g.eval b) (hl : a ≤ x) (hu : x ≤ b) :
    f.eval x ≤ g.eval x := by
  unfold AffineHeight.eval at *
  rcases le_total f.slope g.slope with hs | hs
  · nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hl)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hu)]

theorem active_interval (P S : Finset Plane) (u : Plane) (K : ℝ) (lo : Bool) (i : Option Plane) :
    IntervalOn (abscissas P S u) (active P S u K lo i) :=
  ⟨filter_subset ..,fun _ ha _ hb _ hx hl hu => mem_filter.mpr
    ⟨hx,fun j hj => linear_between _ _ ((mem_filter.mp ha).2 j hj) ((mem_filter.mp hb).2 j hj) hl hu⟩⟩

theorem some_edge {S : Finset Plane} {u z : Plane} {lo : Bool} :
    some z ∈ edgeIds S u lo ↔ z ∈ S.erase u ∧ decide (u 1 < z 1) = lo := by simp [edgeIds]

private def xy (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]

/-- Move the pin vertically to the extreme active edge at its abscissa. The owner stays
farthest, and all active site bounds become ties at this same point. -/
theorem active_contact {P S : Finset Plane} {u : Plane} {K x : ℝ} {lo : Bool} {i : Option Plane}
    (hframe : ∀ p ∈ P, -K ≤ p 1 ∧ p 1 ≤ K) (hu : u ∈ S)
    (hproj : Set.InjOn (fun p : Plane => p 1) (S : Set Plane))
    (hi : i ∈ edgeIds S u lo) (hx : x ∈ active P S u K lo i) :
    ∃ y ∈ farthestCell S u, ∀ z, some z ∈ edgeIds S u lo → x ∈ active P S u K lo (some z) →
      dist y u = dist y z := by
  obtain ⟨hxX,hmax⟩ := mem_filter.mp hx
  obtain ⟨p,hp,he⟩ := mem_image.mp hxX
  obtain ⟨hpP,hpF⟩ := mem_filter.mp hp
  subst x
  let f (i : Option Plane) := edgeHeight u (if lo then -K else K) i
  let h := (f i).eval (p 0)
  let y := xy (p 0) h
  have et (z : Plane) (hz : z ∈ S.erase u) := farther_iff (u := u) (p := p)
    (hproj.ne (mem_of_mem_erase hz) hu (mem_erase.mp hz).1)
  have orig (z : Plane) (hz : z ∈ S.erase u) := (et z hz).mp (hpF z (mem_of_mem_erase hz))
  have bound : if lo then h ≤ p 1 else p 1 ≤ h := by
    cases i with
    | none => cases lo <;> simp [h,f,edgeHeight,AffineHeight.eval,hframe p hpP]
    | some z =>
      obtain ⟨hz,hl⟩ := some_edge.mp hi
      have H := orig z hz
      cases lo
      · have hn : ¬ u 1 < z 1 := by simpa using hl
        simpa [h,f,hn,edgeHeight] using H
      · have hp : u 1 < z 1 := by simpa using hl
        simpa [h,f,hp,edgeHeight] using H
  have far : y ∈ farthestCell S u := by
    intro z hz
    by_cases he : z=u
    · simp [he]
    have hz' := mem_erase_of_ne_of_mem he hz
    apply (farther_iff (hproj.ne hz hu he)).mpr
    have ho := orig z hz'
    change (if u 1 < z 1 then (bisectorHeight u z).eval (p 0) ≤ h
      else h ≤ (bisectorHeight u z).eval (p 0))
    cases lo <;> by_cases hzlo : u 1 < z 1
    · simpa [hzlo] using (show (bisectorHeight u z).eval (p 0) ≤ h from
        (by simpa [hzlo] using ho : (bisectorHeight u z).eval (p 0) ≤ p 1).trans bound)
    · have hh := hmax (some z) (some_edge.mpr ⟨hz',by simp [hzlo]⟩)
      simpa [hzlo,h,f,score_upper,edgeHeight] using hh
    · have hh := hmax (some z) (some_edge.mpr ⟨hz',by simp [hzlo]⟩)
      simpa [hzlo,h,f,score,edgeHeight] using hh
    · simpa [hzlo] using (show h ≤ (bisectorHeight u z).eval (p 0) from bound.trans
        (by simpa [hzlo] using ho))
  refine ⟨y,far,?_⟩
  intro z hz hzx
  have H := (hmax _ hz).antisymm ((mem_filter.mp hzx).2 i hi)
  obtain ⟨hzS,hlo⟩ := some_edge.mp hz
  have H' : (bisectorHeight u z).eval (p 0) = h := by
    cases lo
    · simpa only [score_upper,neg_inj,edgeHeight,h,f, Bool.false_eq_true, ↓reduceIte] using H
    · exact H
  have hn := (hproj.ne (mem_of_mem_erase hzS) hu (mem_erase.mp hzS).1)
  have e : dist y z = dist y u := by
    apply (pow_left_inj₀ dist_nonneg dist_nonneg (by decide : 2 ≠ 0)).mp
    rw [EuclideanSpace.dist_sq_eq,EuclideanSpace.dist_sq_eq,Fin.sum_univ_two,Fin.sum_univ_two]
    simp only [Real.dist_eq,sq_abs]
    change (p 0-z 0)^2+(h-z 1)^2 = (p 0-u 0)^2+(h-u 1)^2
    unfold bisectorHeight AffineHeight.eval at H'
    field_simp [sub_ne_zero.mpr hn] at H'
    nlinarith only [H']
  exact e.symm

end
end HullSampling
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullComplexity.lean` -/

/-! A linear bound for the actual clipped farthest-site pieces on the ambient pins. -/

namespace ErdosPinnedDistances
namespace HullSampling
open _root_.Finset _root_.Set
noncomputable section
open Classical

def activeIds (P S : Finset Plane) (u : Plane) (K : ℝ) (lo : Bool) :=
  (edgeIds S u lo).filter fun i => (active P S u K lo i).Nonempty

theorem active_multiplicity {P S : Finset Plane} {u : Plane} {K x : ℝ} {lo : Bool}
    (hframe : ∀ p ∈ P, -K ≤ p 1 ∧ p 1 ≤ K) (hu : u ∈ S) (hc : NoFourCocircular S)
    (hy : Set.InjOn (fun p : Plane => p 1) (S : Set Plane)) :
    ((activeIds P S u K lo).filter (x ∈ active P S u K lo ·)).card ≤ 4 := by
  let H := (activeIds P S u K lo).filter (x ∈ active P S u K lo ·)
  by_cases h : H.Nonempty
  · obtain ⟨i,hi⟩ := h
    obtain ⟨hm,hx⟩ := mem_filter.mp hi
    obtain ⟨y,_,he⟩ := active_contact hframe hu hy (mem_filter.mp hm).1 hx
    let R := S.filter fun z => dist y z = dist y u
    have hs : H ⊆ insert none (R.image some) := by
      intro j hJ
      cases j with
      | none => exact mem_insert_self ..
      | some z =>
        obtain ⟨hm,hx⟩ := mem_filter.mp hJ
        have hz := (mem_filter.mp hm).1
        exact mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr
          ⟨mem_of_mem_erase (some_edge.mp hz).1,(he z hz hx).symm⟩))
    have hcard := (Finset.card_le_card hs).trans (card_insert_le ..)
    have hr : R.card ≤ 3 := hc y _
    have hi : (R.image some).card ≤ R.card := card_image_le
    exact hcard.trans (by omega)
  · change H.card ≤ 4
    simp [Finset.not_nonempty_iff_eq_empty.mp h]

def rivals (S : Finset Plane) (u : Plane) := S.filter fun z => (u,z) ∈ coFarthestPairs S

theorem activeIds_card {P S : Finset Plane} {u : Plane} {K : ℝ} {lo : Bool}
    (hframe : ∀ p ∈ P, -K ≤ p 1 ∧ p 1 ≤ K) (hu : u ∈ S)
    (hy : Set.InjOn (fun p : Plane => p 1) (S : Set Plane)) :
    (activeIds P S u K lo).card ≤ (rivals S u).card+1 := by
  have hs : activeIds P S u K lo ⊆ insert none ((rivals S u).image some) := by
    intro i hi
    cases i with
    | none => exact mem_insert_self ..
    | some z =>
      obtain ⟨hz,x,hx⟩ := mem_filter.mp hi
      obtain ⟨y,hyF,ht⟩ := active_contact hframe hu hy hz hx
      obtain ⟨hz',hzS⟩ := mem_erase.mp (some_edge.mp hz).1
      have he := ht z hz hx
      have hp : (u,z) ∈ coFarthestPairs S := mem_filter.mpr
        ⟨mem_product.mpr ⟨hu,hzS⟩,hz'.symm,y,hyF,fun d hd => (hyF d hd).trans_eq he⟩
      exact mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨hzS,hp⟩))
  exact (Finset.card_le_card hs).trans ((card_insert_le ..).trans (by
    exact Nat.add_le_add_right card_image_le 1))

private theorem matched {P S : Finset Plane} {u : Plane} {i j : Option Plane} {K : ℝ}
    (hS : S ⊆ P) (hu : u ∈ S) (hi : i ∈ edgeIds S u true) (hj : j ∈ edgeIds S u false)
    (hy : Set.InjOn (fun p : Plane => p 1) (S : Set Plane)) {p : Plane}
    (hp : p ∈ (realize P S K u (i,j)).pins) :
    u ∈ hullVertices S ∧ p 0 ∈ active P S u K true i ∧ p 0 ∈ active P S u K false j := by
  obtain ⟨hpP,hl₀,hu₀,_,_,hbound⟩ := mem_filter.mp hp
  have hd := mem_pieces_of hu hi hj ⟨p,hp⟩
  have hh : p ∈ farthestCell S u := by
    intro z hz
    by_contra! hbeat
    exact Finset.disjoint_left.mp (piece_disjoint hy hd) hz (mem_filter.mpr ⟨hS hz,p,hp,hbeat⟩)
  have hx : p 0 ∈ abscissas P S u := mem_image.mpr ⟨p,mem_filter.mpr ⟨hpP,hh⟩,rfl⟩
  refine ⟨farthest_mem_hullVertices hu hh,mem_filter.mpr ⟨hx,?_⟩,mem_filter.mpr ⟨hx,?_⟩⟩
  · intro t ht
    cases t with
    | none => simpa [score,edgeHeight,AffineHeight.eval] using hl₀
    | some z =>
      obtain ⟨hz,hl⟩ := some_edge.mp ht
      simpa [score,edgeHeight,hl] using hbound z hz
  · intro t ht
    cases t with
    | none => rw [score_upper,score_upper,neg_le_neg_iff]; simpa [edgeHeight,AffineHeight.eval] using hu₀
    | some z =>
      obtain ⟨hz,hl⟩ := some_edge.mp ht
      simpa [score_upper,edgeHeight,hl] using hbound z hz

/-- Every regular sample with a generic frame has at most 152 vertical pieces per hull vertex. -/
theorem piecesOf_card {P S : Finset Plane} {K : ℝ} (hS : S ⊆ P)
    (hframe : ∀ p ∈ P, -K ≤ p 1 ∧ p 1 ≤ K) (hs : NoThreeCollinear S)
    (hc : NoFourCocircular S) (hn : 3 ≤ S.card)
    (hx : Set.InjOn (fun p : Plane => p 0) (S : Set Plane))
    (hy : Set.InjOn (fun p : Plane => p 1) (S : Set Plane)) :
    (piecesOf P K S).card ≤ 152 * (hullVertices S).card := by
  let I (u : Plane) (b : Bool) := activeIds P S u K b
  let A (u : Plane) (b : Bool) := active P S u K b
  let Q (u : Plane) := ((I u true) ×ˢ (I u false)).filter
    (fun ij => ((A u true ij.1) ∩ (A u false ij.2)).Nonempty)
  let H := hullVertices S
  have hsub : piecesOf P K S ⊆ H.biUnion (fun u => (Q u).image (realize P S K u)) := by
    intro d hd
    obtain ⟨hne,u,hu,i,hi,j,hj,he⟩ := piece_data hd
    subst d
    obtain ⟨p,hp⟩ := hne
    obtain ⟨huH,h₁,h₂⟩ := matched hS hu hi hj hy hp
    refine mem_biUnion.mpr ⟨u,huH,mem_image.mpr ⟨(i,j),?_,rfl⟩⟩
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_filter.mpr ⟨hi,⟨_,h₁⟩⟩,mem_filter.mpr ⟨hj,⟨_,h₂⟩⟩⟩,_,mem_inter.mpr ⟨h₁,h₂⟩⟩
  have qcount (u : Plane) (hu : u ∈ H) : (Q u).card ≤ 8*((rivals S u).card+1) := by
    have huS := (mem_filter.mp hu).1
    have ho := interval_overlay (abscissas P S u) (I u true) (I u false) (A u true) (A u false)
      4 (fun i _ => active_interval ..) (fun i _ => active_interval ..)
      (fun x _ => active_multiplicity hframe huS hc hy) (fun x _ => active_multiplicity hframe huS hc hy)
    have h₁ := activeIds_card (lo := true) hframe huS hy
    have h₂ := activeIds_card (lo := false) hframe huS hy
    exact ho.trans (by dsimp [I]; omega)
  have rc : ∑ u ∈ H, (rivals S u).card ≤ (coFarthestPairs S).card := by
    have hr (u : Plane) : (rivals S u).card ≤ ((coFarthestPairs S).filter (fun q => q.1 = u)).card :=
      card_le_card_of_injOn (fun z => (u,z))
        (fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).2,rfl⟩)
        (fun _ _ _ _ he => congrArg Prod.snd he)
    refine (sum_le_sum fun u _ => hr u).trans ?_
    apply le_of_eq
    symm
    exact card_eq_sum_card_fiberwise (fun q hq => by
      obtain ⟨hm,_,o,ho,_⟩ := mem_filter.mp hq
      exact farthest_mem_hullVertices (mem_product.mp hm).1 ho)
  have cc := coFarthestPairs_card S hs hc hn hx
  calc
    _ ≤ _ := (Finset.card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ u ∈ H, 8*((rivals S u).card+1) :=
      sum_le_sum fun u hu => card_image_le.trans (qcount u hu)
    _ ≤ _ := by rw [← mul_sum,sum_add_distrib]; simp; dsimp [H] at *; omega

end
end HullSampling
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullEstimate.lean` -/

/-! The double-sampling conflict moments for the actual farthest-site cells. -/

namespace ErdosPinnedDistances
namespace HullSampling
open _root_.Finset _root_.Set
noncomputable section
open Classical

def regularPieces (P : Finset Plane) (K : ℝ) (S : Finset Plane) : Finset Piece :=
  if NoThreeCollinear S then piecesOf P K S else ∅

theorem noThree_subset {R S : Finset Plane} (h : NoThreeCollinear S) (hR : R ⊆ S) :
    NoThreeCollinear R :=
  fun a ha b hb c hc => h a (hR ha) b (hR hb) c (hR hc)

theorem noFour_subset {R S : Finset Plane} (h : NoFourCocircular S) (hR : R ⊆ S) :
    NoFourCocircular R := fun x r => (Finset.card_le_card (filter_subset_filter _ hR)).trans (h x r)

/-- Averaging k-th powers of the conflict fractions of full-sample pieces costs
at most 152·4⁷·k!/(m+1)^k times the expected half-sample hull size. -/
theorem farthest_sample_moment (P : Finset Plane) (K : ℝ) (hframe : ∀ p ∈ P, -K ≤ p 1 ∧ p 1 ≤ K)
    (hc : NoFourCocircular P) (hx : Set.InjOn (fun p : Plane => p 0) (P : Set Plane))
    (hy : Set.InjOn (fun p : Plane => p 1) (P : Set Plane)) (m k : ℕ)
    (hm : 14 ≤ m) (hn : 2*m ≤ P.card) :
    (∑ F ∈ P.powersetCard (2*m), ∑ d ∈ regularPieces P K F,
      ((pieceConflicts P d).card / (P.card : ℝ))^k) / (P.card.choose (2*m)) ≤
      (152*4^7*k.factorial / ((m:ℝ)+1)^k) *
        ((∑ R ∈ P.powersetCard m, ((hullVertices R).card : ℝ)) / P.card.choose m) := by
  have avoid (F : Finset Plane) (hF : F ⊆ P) (d : Piece) (hd : d ∈ regularPieces P K F) :
      Disjoint F (pieceConflicts P d) := by
    by_cases h : NoThreeCollinear F
    · exact piece_disjoint (hy.mono hF) (by simpa [regularPieces,h] using hd)
    · simp [regularPieces,h] at hd
  have cert (F : Finset Plane) (_ : F ∈ P.powersetCard (2*m)) (d : Piece)
      (hd : d ∈ regularPieces P K F) : ∃ D ⊆ F, D.card ≤ 7 ∧
        ∀ R ∈ F.powersetCard m, D ⊆ R → d ∈ regularPieces P K R := by
    by_cases h : NoThreeCollinear F
    · obtain ⟨D,hD,hDc,hkeep⟩ := piece_certificate (by simpa [regularPieces,h] using hd :
          d ∈ piecesOf P K F)
      refine ⟨D,hD,by omega,?_⟩
      intro R hR hDR
      have hr := (mem_powersetCard.mp hR).1
      simpa [regularPieces,noThree_subset h hr] using hkeep R hDR hr
    · simp [regularPieces,h] at hd
  have size (R : Finset Plane) (hR : R ∈ P.powersetCard m) :
      ((regularPieces P K R).card : ℝ) ≤ 152*((hullVertices R).card : ℝ) := by
    obtain ⟨hRP,hr⟩ := mem_powersetCard.mp hR
    by_cases h : NoThreeCollinear R
    · simp only [regularPieces,ite_eq_left h]
      exact_mod_cast piecesOf_card hRP hframe h (noFour_subset hc hRP) (by omega)
        (hx.mono hRP) (hy.mono hRP)
    · simp [regularPieces,h]
  have H := full_sample_moment P m k hm hn (regularPieces P K) (pieceConflicts P)
    (fun _ => filter_subset ..) avoid cert
  apply H.trans
  calc
    _ ≤ (4^7*k.factorial / ((m:ℝ)+1)^k) *
        ((∑ R ∈ P.powersetCard m, 152*((hullVertices R).card : ℝ)) / P.card.choose m) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact sum_le_sum size
    _ = _ := by rw [← mul_sum]; ring

end
end HullSampling
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullHolder.lean` -/

/-! Hölder and Jensen estimates in the exponents used by farthest-site sampling. -/

namespace ErdosPinnedDistances
namespace HullSampling
open _root_.Finset
noncomputable section

theorem fourth_moment_holder {ι : Type*} (S : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ i ∈ S, 0 ≤ b i) :
    ∑ i ∈ S, (a i)^(2/3:ℝ)*(b i)^(4/3:ℝ) ≤
      (∑ i ∈ S, a i)^(2/3:ℝ)*(∑ i ∈ S, (b i)^4)^(1/3:ℝ) := by
  have hpq : (3/2:ℝ).HolderConjugate 3 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg S (f := fun i => (a i)^(2/3:ℝ))
    (g := fun i => (b i)^(4/3:ℝ)) hpq
    (fun i hi => Real.rpow_nonneg (ha i hi) _) (fun i hi => Real.rpow_nonneg (hb i hi) _)
  have h₁ (i) (hi : i ∈ S) : ((a i)^(2/3:ℝ))^(3/2:ℝ) = a i := by
    rw [← Real.rpow_mul (ha i hi)]; norm_num
  have h₂ (i) (hi : i ∈ S) : ((b i)^(4/3:ℝ))^(3:ℝ) = (b i)^4 := by
    rw [← Real.rpow_mul (hb i hi)]; norm_num
  simpa only [sum_congr rfl h₁,sum_congr rfl h₂,show 1/(3/2:ℝ) = 2/3 by norm_num] using h

theorem average_cube_root {ι : Type*} (S : Finset ι) (hn : S.Nonempty) (f : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) :
    (∑ i ∈ S, (f i)^(1/3:ℝ)) / S.card ≤ ((∑ i ∈ S, f i) / S.card)^(1/3:ℝ) := by
  have hc : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr hn
  have h := (Real.concaveOn_rpow (p := (1/3:ℝ)) (by norm_num) (by norm_num)).le_map_sum
    (t := S) (w := fun _ => ((S.card:ℝ))⁻¹) (p := f)
    (fun _ _ => inv_nonneg.mpr hc.le) (by simp [hc.ne']) hf
  simpa only [smul_eq_mul,← mul_sum,div_eq_inv_mul] using h

/-- The limiting numerical inequality forces a uniform positive proportion. -/
theorem normalized_hull_fraction {C a : ℝ} (hC : 1 ≤ C) (ha : 0 ≤ a)
    (H : 1/8 ≤ C*(a^(1/3:ℝ)+a)) : (1/(16*C))^3 ≤ a := by
  have hpos : 0 < C := by linarith
  have hr : 0 < 1/(16*C) := by positivity
  have hr' : 1/(16*C) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  by_contra! h
  have hc : a^(1/3:ℝ) < 1/(16*C) := by
    have hh := Real.rpow_lt_rpow ha h (by norm_num : (0:ℝ) < 1/3)
    simpa only [← Real.rpow_natCast_mul hr.le, Nat.cast_ofNat,
      show (3:ℝ)*(1/3)=1 by norm_num,Real.rpow_one] using hh
  have hl : (1/(16*C))^3 ≤ 1/(16*C) := by
    calc
      _ = (1/(16*C))^2*(1/(16*C)) := by ring
      _ ≤ 1*(1/(16*C)) := mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ hr.le hr' 2).trans_eq (by norm_num)) hr.le
      _ = _ := one_mul _
  have hca := (h.trans_le hl)
  have h₁ := (lt_div_iff₀ (by positivity : 0 < 16*C)).mp hc
  have h₂ := (lt_div_iff₀ (by positivity : 0 < 16*C)).mp hca
  nlinarith

end
end HullSampling
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceQuadruples.lean` -/

/-! Counting the ordered quadruples in the first section of the pinned-distance proofs. -/

namespace ErdosPinnedDistances
open _root_.Finset
noncomputable section
open Classical

/-- Three distinct bases listing the entire radius class about the pin. -/
def GoodTriple (P : Finset Plane) (x a b c : Plane) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ fiber P x (dist x a) = {a,b,c}

theorem GoodTriple.swap_first {P : Finset Plane} {x a b c : Plane}
    (h : GoodTriple P x a b c) : GoodTriple P x b a c := by
  obtain ⟨hab,hac,hbc,hF⟩ := h
  have hb : b ∈ fiber P x (dist x a) := hF ▸ by simp
  have hd : dist x b = dist x a := (mem_filter.mp hb).2
  exact ⟨hab.symm, hbc, hac, by rw [hd,hF,insert_comm]⟩

theorem GoodTriple.swap_last {P : Finset Plane} {x a b c : Plane}
    (h : GoodTriple P x a b c) : GoodTriple P x a c b := by
  exact ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.trans (by rw [pair_comm])⟩

theorem GoodTriple.equal_distances {P : Finset Plane} {x a b c : Plane}
    (h : GoodTriple P x a b c) : dist x a = dist x b ∧ dist x a = dist x c := by
  have hb : b ∈ fiber P x (dist x a) := h.2.2.2 ▸ by simp
  have hc : c ∈ fiber P x (dist x a) := h.2.2.2 ▸ by simp
  exact ⟨(mem_filter.mp hb).2.symm, (mem_filter.mp hc).2.symm⟩

/-- Number of choices for the last base when the pin and the first two bases are fixed. -/
def completions (P : Finset Plane) (x a b : Plane) : ℕ :=
  (P.filter (GoodTriple P x a b)).card

theorem completions_eq (P : Finset Plane) (x a b : Plane) :
    completions P x a b =
      if (fiber P x (dist x a)).card = 3 ∧ a ∈ P.erase x ∧
        b ∈ (fiber P x (dist x a)).erase a then 1 else 0 := by
  let F := fiber P x (dist x a)
  have hmem (c : Plane) (hc : GoodTriple P x a b c) :
      a ∈ F ∧ b ∈ F ∧ c ∈ F := by
    change a ∈ fiber P x (dist x a) ∧ _ ∧ _
    dsimp [F]
    rw [hc.2.2.2]
    simp
  split
  · rename_i H
    obtain ⟨hcard, ha, hb⟩ := H
    have haF : a ∈ F := mem_filter.mpr ⟨ha, rfl⟩
    have he : ((F.erase a).erase b).card = 1 := by
      rw [card_erase_of_mem hb, card_erase_of_mem haF, show F.card = 3 from hcard]
    obtain ⟨c, hc⟩ := card_eq_one.mp he
    have hcm : c ∈ (F.erase a).erase b := hc ▸ mem_singleton_self _
    obtain ⟨hcb,hca,hcF⟩ := (by simpa only [mem_erase] using hcm : c ≠ b ∧ c ≠ a ∧ c ∈ F)
    have hF : F = {a,b,c} := by
      calc
        F = insert a (F.erase a) := (insert_erase haF).symm
        _ = insert a (insert b ((F.erase a).erase b)) := by rw [insert_erase hb]
        _ = _ := by rw [hc]
    apply card_eq_one.mpr
    refine ⟨c, ?_⟩
    ext d
    constructor
    · intro hd
      have hg := (mem_filter.mp hd).2
      have hdF := (hmem d hg).2.2
      have hd' : d ∈ (F.erase a).erase b := mem_erase.mpr ⟨hg.2.2.1.symm,
        mem_erase.mpr ⟨hg.2.1.symm, hdF⟩⟩
      rwa [hc] at hd'
    · intro hd
      obtain rfl := mem_singleton.mp hd
      exact mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hcF).1,
        (mem_erase.mp hb).1.symm, hca.symm, hcb.symm, hF⟩
  · rename_i H
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro c hc
    have hg := (mem_filter.mp hc).2
    obtain ⟨ha,hb,_⟩ := hmem c hg
    apply H
    refine ⟨?_, (mem_filter.mp ha).1, mem_erase.mpr ⟨hg.1.symm, hb⟩⟩
    rw [hg.2.2.2]
    simp [hg.1, hg.2.1, hg.2.2.1]

theorem pin_base_multiplicity (P : Finset Plane) (x a : Plane) :
    ∑ b ∈ P, completions P x a b =
      if a ∈ P.erase x ∧ (fiber P x (dist x a)).card = 3 then 2 else 0 := by
  let F := fiber P x (dist x a)
  simp_rw [completions_eq]
  split
  · rename_i H
    simp only [H.1, H.2, true_and, sum_boole]
    have hsub : F.erase a ⊆ P := fun b hb =>
      mem_of_mem_erase (mem_filter.mp (mem_of_mem_erase hb : b ∈ F)).1
    have hf : P.filter (fun b => b ∈ F.erase a) = F.erase a := by
      ext b; simp only [mem_filter]; exact and_iff_right_of_imp (fun hb => hsub hb)
    change (P.filter (fun b => b ∈ F.erase a)).card = 2
    rw [hf, card_erase_of_mem (show a ∈ F from mem_filter.mpr ⟨H.1, rfl⟩), H.2]
  · rename_i H
    apply sum_eq_zero
    intro b _
    rw [ite_eq_right]
    tauto

def quadrupleCount (P : Finset Plane) : ℝ :=
  ∑ x ∈ P, ∑ a ∈ P, ∑ b ∈ P, (completions P x a b : ℝ)

theorem quadrupleCount_eq (P : Finset Plane) :
    quadrupleCount P = 2 * (pairMass P - exceptionalPairs P) := by
  unfold quadrupleCount exceptionalPairs
  have hc (x a : Plane) : ∑ b ∈ P, (completions P x a b : ℝ) =
      ((if a ∈ P.erase x ∧ (fiber P x (dist x a)).card = 3 then 2 else 0 : ℕ) : ℝ) := by
    rw [← Nat.cast_sum, pin_base_multiplicity]
  simp_rw [hc]
  have perPin (x : Plane) : ∑ a ∈ P, (↑(if a ∈ P.erase x ∧
      (fiber P x (dist x a)).card = 3 then 2 else 0 : ℕ) : ℝ) =
      2 * (((P.erase x).card : ℝ) - ∑ a ∈ P.erase x,
        if (fiber P x (dist x a)).card = 3 then 0 else 1) := by
    rw [← sum_erase P (a := x) (show (↑(if x ∈ P.erase x ∧
      (fiber P x (dist x x)).card = 3 then 2 else 0 : ℕ) : ℝ) = 0 by simp)]
    rw [show ((P.erase x).card : ℝ) = ∑ _a ∈ P.erase x, (1 : ℝ) by simp,
      ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro a ha
    by_cases H : (fiber P x (dist x a)).card = 3 <;> simp [ha,H]
  simp_rw [perPin, ← mul_sum, sum_sub_distrib]
  congr 2
  rw [← fiber_mass]
  simp only [← Nat.cast_sum, sum_fiber_card]

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullTriangles.lean` -/

/-! Farther-than-sample good pin–base pairs supply complete triples in the conflict set. -/

namespace ErdosPinnedDistances
namespace HullSampling
open _root_.Finset
noncomputable section
open Classical

def tailSites (P S : Finset Plane) (x : Plane) :=
  P.filter (fun a => ∀ s ∈ S, dist x s < dist x a)

def badAt (P : Finset Plane) (x : Plane) : ℕ :=
  ∑ a ∈ P.erase x, if (fiber P x (dist x a)).card = 3 then 0 else 1

theorem bad_sum (P : Finset Plane) : (∑ x ∈ P, (badAt P x : ℝ)) = exceptionalPairs P := by
  unfold badAt exceptionalPairs
  push_cast
  apply sum_congr rfl fun x _ => sum_congr rfl fun a _ => ?_
  split <;> rfl

private theorem local_tail (P S : Finset Plane) {x : Plane} (hs : S.Nonempty)
    {B : Finset Plane} (hB : tailSites P S x ⊆ B) :
    (tailSites P S x).card ≤ badAt P x + ∑ a ∈ B, ∑ b ∈ B, (B.filter (GoodTriple P x a b)).card := by
  let T := tailSites P S x
  let eligible (a : Plane) := (fiber P x (dist x a)).card=3
  let G := T.filter eligible
  let E := T.filter fun a => ¬eligible a
  have hTP : T ⊆ P.erase x := by
    intro z hz
    obtain ⟨hzP,hzF⟩ := mem_filter.mp hz
    obtain ⟨w,hw⟩ := hs
    exact mem_erase_of_ne_of_mem (fun he => by
      have h := hzF w hw; rw [he,_root_.dist_self] at h; exact h.not_ge dist_nonneg) hzP
  have hE : E.card ≤ badAt P x := by
    have he : badAt P x = ((P.erase x).filter fun a => ¬eligible a).card := by
      rw [card_eq_sum_ones,sum_filter]
      unfold badAt eligible
      apply sum_congr rfl
      intro a _
      split <;> simp_all
    rw [he]; exact Finset.card_le_card (filter_subset_filter _ hTP)
  have hG (a : Plane) (ha : a ∈ G) : 1 ≤ ∑ b ∈ B, (B.filter (GoodTriple P x a b)).card := by
    obtain ⟨hat,hae⟩ := mem_filter.mp ha
    have hpos : 0 < ∑ b ∈ P, completions P x a b := by
      rw [pin_base_multiplicity,ite_eq_left ⟨hTP hat,hae⟩]; decide
    obtain ⟨b,hb,hb'⟩ := sum_pos_iff.mp hpos
    obtain ⟨c,hc⟩ := card_pos.mp hb'
    obtain ⟨hcP,hg⟩ := mem_filter.mp hc
    obtain ⟨hd₁,hd₂⟩ := GoodTriple.equal_distances hg
    have hmem {w : Plane} (hw : w ∈ P) (he : dist x a = dist x w) : w ∈ B :=
      hB (mem_filter.mpr ⟨hw,fun z hz => ((mem_filter.mp hat).2 z hz).trans_eq he⟩)
    change 0 < ∑ b ∈ B, (B.filter (GoodTriple P x a b)).card
    apply sum_pos_iff.mpr
    exact ⟨b,hmem hb hd₁,card_pos.mpr ⟨c,mem_filter.mpr ⟨hmem hcP hd₂,hg⟩⟩⟩
  have hg : G.card ≤ ∑ a ∈ B, ∑ b ∈ B, (B.filter (GoodTriple P x a b)).card := by
    calc
      _ = ∑ _a ∈ G, 1 := by simp
      _ ≤ ∑ a ∈ G, ∑ b ∈ B, (B.filter (GoodTriple P x a b)).card := sum_le_sum hG
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg ((filter_subset ..).trans hB) (fun _ _ _ => Nat.zero_le _)
  have hc := card_filter_add_card_filter_not (s := T) eligible
  change G.card+E.card=T.card at hc
  change T.card ≤ _
  omega

/-- Partition pins among their covering pieces. Every tail site and its two mates
are in that piece's conflict set. -/
theorem tail_partition (P S : Finset Plane) (K : ℝ) (hs : S.Nonempty)
    (hproj : Set.InjOn (fun p : Plane => p 1) (S : Set Plane))
    (hframe : ∀ p ∈ P, -K ≤ p 1 ∧ p 1 ≤ K) :
    ∃ Y : Piece → Finset Plane, (∀ d, Y d ⊆ P) ∧
      (∑ d ∈ piecesOf P K S, (Y d).card) = P.card ∧
      (∑ x ∈ P, (tailSites P S x).card) ≤ (∑ x ∈ P, badAt P x) +
        ∑ d ∈ piecesOf P K S, ∑ x ∈ Y d, ∑ a ∈ pieceConflicts P d, ∑ b ∈ pieceConflicts P d,
          ((pieceConflicts P d).filter (GoodTriple P x a b)).card := by
  let cover (x : Plane) (hx : x ∈ P) := pieces_cover P S K hproj hs hx (hframe _ hx).1 (hframe _ hx).2
  let assign (x : Plane) : Piece := if h : x ∈ P then (cover x h).choose else ⟨0,∅⟩
  have hcov (x : Plane) (hx : x ∈ P) : assign x ∈ piecesOf P K S ∧ x ∈ (assign x).pins := by
    simpa only [assign,dite_eq_left hx] using (cover x hx).choose_spec
  let Y (d : Piece) := P.filter (assign · = d)
  let W (d : Piece) (x : Plane) := ∑ a ∈ pieceConflicts P d, ∑ b ∈ pieceConflicts P d,
    ((pieceConflicts P d).filter (GoodTriple P x a b)).card
  refine ⟨Y,fun _ => filter_subset ..,(card_eq_sum_card_fiberwise (fun x hx => (hcov x hx).1)).symm,?_⟩
  have hlocal (x : Plane) (hx : x ∈ P) : (tailSites P S x).card ≤ badAt P x + W (assign x) x := by
    apply local_tail P S hs
    obtain ⟨_,u,hu,i,_,j,_,he⟩ := piece_data (hcov x hx).1
    intro a ha
    obtain ⟨haP,hfar⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨haP,x,(hcov x hx).2,by rw [← he]; exact hfar u hu⟩
  have hsum : (∑ x ∈ P, W (assign x) x) = ∑ d ∈ piecesOf P K S, ∑ x ∈ Y d, W d x := by
    symm
    calc
      _ = ∑ d ∈ piecesOf P K S, ∑ x ∈ Y d, W (assign x) x := by
        apply sum_congr rfl fun d _ => sum_congr rfl fun x hx => ?_
        rw [(mem_filter.mp hx).2]
      _ = _ := sum_fiberwise_of_maps_to (fun x hx => (hcov x hx).1) _
  exact (sum_le_sum hlocal).trans_eq (by rw [sum_add_distrib,hsum])

end
end HullSampling
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullLocal.lean` -/

/-! Normalized local-triangle counts control the farthest rank of each sampled hull. -/

namespace ErdosPinnedDistances
namespace HullSampling
open _root_.Finset
noncomputable section
open Classical

def LocalTriangleBound (P : Finset Plane) (C : ℝ) : Prop :=
  ∀ Y ⊆ P, ∀ B ⊆ P,
    ((∑ x ∈ Y, ∑ a ∈ B, ∑ b ∈ B, (B.filter (GoodTriple P x a b)).card : ℕ) : ℝ) ≤
      C*((Y.card : ℝ)^(2/3:ℝ)*(B.card:ℝ)^(4/3:ℝ) + (B.card:ℝ)^2 + (P.card:ℝ)^(17/9:ℝ))

def conflictMoment (P : Finset Plane) (K : ℝ) (k : ℕ) (S : Finset Plane) :=
  ∑ d ∈ regularPieces P K S, ((pieceConflicts P d).card/(P.card:ℝ))^k

def tailDensity (P S : Finset Plane) : ℝ :=
  ((∑ x ∈ P, (tailSites P S x).card : ℕ) : ℝ)/(P.card:ℝ)^2

private theorem scaled {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 0 < n) :
    (a^(2/3:ℝ)*b^(4/3:ℝ)+b^2+n^(17/9:ℝ))/n^2 =
      (a/n)^(2/3:ℝ)*(b/n)^(4/3:ℝ)+(b/n)^2+n^(-1/9:ℝ) := by
  rw [Real.div_rpow ha hn.le,Real.div_rpow hb hn.le,div_mul_div_comm,← Real.rpow_add hn,
    div_pow,show (2/3:ℝ)+4/3=2 by norm_num,Real.rpow_two,
    show (-1/9:ℝ) = 17/9-(2:ℕ) by norm_num,Real.rpow_sub_natCast hn.ne']
  ring

theorem local_tail_density (P S : Finset Plane) (K C : ℝ) (hn : 0 < P.card)
    (hS : S ⊆ P) (h3 : 3 ≤ S.card) (hreg : NoThreeCollinear S) (hc : NoFourCocircular P)
    (hframe : ∀ p ∈ P, -K ≤ p 1 ∧ p 1 ≤ K)
    (hx : Set.InjOn (fun p : Plane => p 0) (P : Set Plane))
    (hy : Set.InjOn (fun p : Plane => p 1) (P : Set Plane))
    (hC : 0 ≤ C) (hlocal : LocalTriangleBound P C) :
    tailDensity P S ≤ exceptionalPairs P/(P.card:ℝ)^2 +
      C*((conflictMoment P K 4 S)^(1/3:ℝ) + conflictMoment P K 2 S +
        152*S.card*(P.card:ℝ)^(-1/9:ℝ)) := by
  let D := piecesOf P K S
  let n := (P.card : ℝ)
  have hn' : 0 < n := by dsimp [n]; exact_mod_cast hn
  obtain ⟨Y,hYP,hY,ht⟩ := tail_partition P S K (card_pos.mp (by omega)) (hy.mono hS) hframe
  let a (d : Piece) := (Y d).card/n
  let b (d : Piece) := (pieceConflicts P d).card/n
  have ha (d : Piece) : 0 ≤ a d := by dsimp [a]; positivity
  have hb (d : Piece) : 0 ≤ b d := by dsimp [b]; positivity
  have hmass : ∑ d ∈ D, a d = 1 := by
    dsimp [a]; rw [← sum_div,div_eq_one_iff_eq hn'.ne']
    dsimp [D,n]
    exact_mod_cast hY
  have hhold := fourth_moment_holder D a b (fun d _ => ha d) (fun d _ => hb d)
  rw [hmass,Real.one_rpow,one_mul] at hhold
  have hsize : (D.card:ℝ) ≤ 152*S.card := by
    exact_mod_cast (piecesOf_card hS hframe hreg (noFour_subset hc hS) h3 (hx.mono hS) (hy.mono hS)).trans
      (Nat.mul_le_mul_left _ (show (hullVertices S).card ≤ S.card from Finset.card_le_card (filter_subset ..)))
  let W (d : Piece) : ℕ := ∑ x ∈ Y d, ∑ a ∈ pieceConflicts P d, ∑ b ∈ pieceConflicts P d,
    ((pieceConflicts P d).filter (GoodTriple P x a b)).card
  have bound (d : Piece) : (W d:ℝ)/n^2 ≤ C*((a d)^(2/3:ℝ)*(b d)^(4/3:ℝ) + (b d)^2 + n^(-1/9:ℝ)) := by
    have h := div_le_div_of_nonneg_right (hlocal (Y d) (hYP d) (pieceConflicts P d) (filter_subset ..))
      (sq_nonneg n)
    rw [mul_div_assoc,scaled (Nat.cast_nonneg _) (Nat.cast_nonneg _) hn'] at h
    exact h
  have hreal : tailDensity P S ≤ exceptionalPairs P/n^2 + ∑ d ∈ D, (W d:ℝ)/n^2 := by
    rw [← sum_div,← add_div,← bad_sum]
    apply div_le_div_of_nonneg_right _ (sq_nonneg n)
    exact_mod_cast ht
  have hsum := sum_le_sum (s := D) fun d _ => bound d
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at hsum
  have hm (k : ℕ) : conflictMoment P K k S = ∑ d ∈ D, (b d)^k := by
    simp [conflictMoment,regularPieces,hreg,D,b,n]
  rw [hm,hm]
  apply hreal.trans
  apply add_le_add_right
  apply hsum.trans
  apply mul_le_mul_of_nonneg_left _ hC
  exact add_le_add (add_le_add_left hhold _) (mul_le_mul_of_nonneg_right hsize (Real.rpow_nonneg hn'.le _))

end
end HullSampling
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullRanks.lean` -/

/-! Farthest ranks in uniform subsets, with an explicit lower bound in the presence of ties. -/

namespace ErdosPinnedDistances
namespace HullSampling
open _root_.Finset
noncomputable section
open Classical

/-- The top l ranks, breaking ties arbitrarily. -/
private theorem highest_sites {α : Type*} (P : Finset α) (f : α → ℝ) (l : ℕ) (hl : l ≤ P.card) :
    ∃ T ⊆ P, T.card=l ∧ ∀ a ∈ T, ∀ b ∈ P, b ∉ T → f b ≤ f a := by
  obtain ⟨T,hT,hmax⟩ := (P.powersetCard l).exists_max_image (fun U => ∑ z ∈ U, f z)
    (powersetCard_nonempty.mpr hl)
  obtain ⟨hTP,ht⟩ := mem_powersetCard.mp hT
  refine ⟨T,hTP,ht,?_⟩
  intro a ha b hb hbt
  let T' := insert b (T.erase a)
  have hba : b ∉ T.erase a := fun h => hbt (mem_of_mem_erase h)
  have ht' : T' ∈ P.powersetCard l := mem_powersetCard.mpr
    ⟨insert_subset hb ((erase_subset ..).trans hTP),by have hpos := card_pos.mpr (show T.Nonempty from ⟨a,ha⟩); rw [show T' = _ from rfl,card_insert_of_notMem hba,card_erase_of_mem ha]; omega⟩
  have H := hmax T' ht'
  dsimp [T'] at H
  rw [sum_insert hba] at H
  linarith [sum_erase_add T f ha]

private theorem many_missed_samples {α : Type*} [DecidableEq α] (P T : Finset α) (hT : T ⊆ P)
    (k : ℕ) (hk : 0 < k) (hsmall : 2*k*T.card ≤ P.card) (hn : 0 < P.card) :
    (P.powersetCard k).card ≤ 2*((P.powersetCard k).filter (fun S => Disjoint S T)).card := by
  let F := P.powersetCard k
  let H := F.filter fun S => ¬ Disjoint S T
  have hcover : H ⊆ T.biUnion (fun z => F.filter (z ∈ ·)) := by
    intro S hS
    obtain ⟨hSF,hd⟩ := mem_filter.mp hS
    obtain ⟨z,hzS,hzT⟩ := Finset.not_disjoint_iff.mp hd
    exact mem_biUnion.mpr ⟨z,hzT,mem_filter.mpr ⟨hSF,hzS⟩⟩
  have hrow (z : α) (hz : z ∈ T) : (F.filter (z ∈ ·)).card = (P.card-1).choose (k-1) := by
    have h := card_filter_powersetCard_subset {z} P k (singleton_subset_iff.mpr (hT hz))
      (by simp; omega)
    simpa [F] using h
  have hH : H.card ≤ T.card*((P.card-1).choose (k-1)) := by
    apply (Finset.card_le_card hcover).trans
    apply card_biUnion_le.trans
    simp [sum_congr rfl hrow]
  have hmult : P.card * (P.card-1).choose (k-1) = (P.card.choose k)*k := by
    simpa using (Nat.choose_mul (n := P.card) (k := k) (s := 1) hk).symm
  have h2 : 2*H.card ≤ P.card.choose k := by
    apply le_of_mul_le_mul_right (a := P.card) _ hn
    calc
      _ ≤ 2*(T.card*((P.card-1).choose (k-1)))*P.card := by gcongr
      _ = 2*T.card*(P.card*(P.card-1).choose (k-1)) := by ring
      _ = 2*k*T.card*(P.card.choose k) := by rw [hmult]; ring
      _ ≤ _ := by simpa [mul_comm] using Nat.mul_le_mul_right (P.card.choose k) hsmall
  have he := card_filter_add_card_filter_not (s := F) (fun S => Disjoint S T)
  change _ + H.card = F.card at he
  change F.card ≤ 2*(F.filter (fun S => Disjoint S T)).card
  have hfc : F.card = P.card.choose k := card_powersetCard ..
  omega

set_option maxHeartbeats 600000 in
/-- The expected number of ambient sites strictly beyond the farthest sampled radius is
at least (l-3)/2 when at most half the samples can see the top l sites. -/
theorem farthest_rank_lower (P : Finset Plane) (hc : NoFourCocircular P) (x : Plane)
    (k l : ℕ) (hk : 0 < k) (hl : 0 < l) (hlP : l ≤ P.card) (hsmall : 2*k*l ≤ P.card) :
    (l-3)*(P.powersetCard k).card ≤
      2*∑ S ∈ P.powersetCard k, (P.filter (fun z => ∀ s ∈ S, dist x s < dist x z)).card := by
  obtain ⟨T,hTP,hT,hord⟩ := highest_sites P (dist x) l hlP
  obtain ⟨c,hcT,hmin⟩ := T.exists_min_image (dist x) (card_pos.mp (by omega))
  let V := T.filter fun z => dist x c < dist x z
  let E := T.filter fun z => dist x z = dist x c
  have hE : E.card ≤ 3 := (Finset.card_le_card (filter_subset_filter _ hTP)).trans (hc x _)
  have hV : l-3 ≤ V.card := by
    have he : T.filter (fun z => ¬ dist x c < dist x z) = E := by
      apply filter_congr; intro z hz
      exact ⟨fun h => (le_of_not_gt h).antisymm (hmin _ hz),fun h => by simp [h]⟩
    have hc' := card_filter_add_card_filter_not (s := T) (fun z => dist x c < dist x z)
    rw [he] at hc'
    change V.card + E.card = _ at hc'
    omega
  let F := P.powersetCard k
  let H := F.filter (fun S => Disjoint S T)
  have hrow (S : Finset Plane) (hS : S ∈ H) :
      V.card ≤ (P.filter (fun z => ∀ s ∈ S, dist x s < dist x z)).card := by
    obtain ⟨hS,hd⟩ := mem_filter.mp hS
    apply Finset.card_le_card
    intro z hz
    obtain ⟨hzT,hz⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hTP hzT,fun s hs => (hord c hcT s ((mem_powersetCard.mp hS).1 hs)
      (Finset.disjoint_left.mp hd hs)).trans_lt hz⟩
  have hmiss := many_missed_samples P T hTP k hk (by rwa [hT]) (by omega)
  let counts (S : Finset Plane) := (P.filter (fun z => ∀ s ∈ S, dist x s < dist x z)).card
  change F.card ≤ 2*H.card at hmiss
  change ∀ S ∈ H, V.card ≤ counts S at hrow
  change (l-3)*F.card ≤ 2*∑ S ∈ F, counts S
  have hsum : H.card*V.card ≤ ∑ S ∈ H, counts S := by
    simpa using (sum_le_sum hrow : (∑ _S ∈ H, V.card) ≤ ∑ S ∈ H, counts S)
  have hsub : ∑ S ∈ H, counts S ≤ ∑ S ∈ F, counts S :=
    sum_le_sum_of_subset_of_nonneg (show H ⊆ F from filter_subset ..) (fun _ _ _ => Nat.zero_le _)
  calc
    _ ≤ V.card*(2*H.card) := Nat.mul_le_mul hV hmiss
    _ = 2*(H.card*V.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (hsum.trans hsub)

end
end HullSampling
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullRegular.lean` -/

/-! The fraction of nonregular uniform subsets is negligible for sparse carrier lines. -/

namespace ErdosPinnedDistances
namespace HullSampling
open _root_.Finset _root_.Set
noncomputable section
open Classical

/-- If no line has more than s sites, at most O(k³s/n) of the k-subsets have
a collinear triple. The precise finite bound keeps the falling factorial denominator. -/
theorem irregular_subsets (P : Finset Plane) (s k : ℕ) (hk : 3 ≤ k)
    (hs : ∀ a ∈ P, ∀ b ∈ P, a ≠ b →
      (P.filter (fun c => Collinear ℝ ({a,b,c} : Set Plane))).card ≤ s) :
    ((P.powersetCard k).filter (fun R => ¬NoThreeCollinear R)).card ≤
      P.card^2*s*(P.card-3).choose (k-3) := by
  let F := P.powersetCard k
  let C (a b : Plane) := (P.filter (fun c => Collinear ℝ ({a,b,c} : Set Plane)))
    |>.filter (fun c => a ≠ b ∧ a ≠ c ∧ b ≠ c)
  let U (a b c : Plane) := F.filter (fun R => ({a,b,c} : Finset Plane) ⊆ R)
  let V (a b : Plane) := (C a b).biUnion (U a b)
  have hbad : F.filter (fun R => ¬NoThreeCollinear R) ⊆ P.biUnion (fun a => P.biUnion (V a)) := by
    intro R hR
    obtain ⟨hR,hN⟩ := mem_filter.mp hR
    have hRP := (mem_powersetCard.mp hR).1
    unfold NoThreeCollinear at hN
    push Not at hN
    obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc,hline⟩ := hN
    refine mem_biUnion.mpr ⟨a,hRP ha,mem_biUnion.mpr ⟨b,hRP hb,mem_biUnion.mpr ⟨c,?_,?_⟩⟩⟩
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hRP hc,hline⟩,hab,hac,hbc⟩
    · exact mem_filter.mpr ⟨hR,insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))⟩
  have hC (a : Plane) (ha : a ∈ P) (b : Plane) (hb : b ∈ P) : (C a b).card ≤ s := by
    by_cases he : a = b
    · simp [C,he]
    · exact (Finset.card_le_card (filter_subset ..)).trans (hs a ha b hb he)
  have hV (a : Plane) (ha : a ∈ P) (b : Plane) (hb : b ∈ P) :
      (V a b).card ≤ s*(P.card-3).choose (k-3) := by
    have hU (c : Plane) (hc : c ∈ C a b) : (U a b c).card = (P.card-3).choose (k-3) := by
      obtain ⟨hmem,hab,hac,hbc⟩ := mem_filter.mp hc
      have hcP := (mem_filter.mp hmem).1
      have hcard : ({a,b,c} : Finset Plane).card = 3 := by simp [hab,hac,hbc]
      exact (card_filter_powersetCard_subset {a,b,c} P k
        (insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hcP))) (hcard ▸ hk)).trans (by rw [hcard])
    calc
      _ ≤ ∑ c ∈ C a b, (U a b c).card := card_biUnion_le
      _ = (C a b).card*(P.card-3).choose (k-3) := by rw [sum_congr rfl hU]; simp
      _ ≤ _ := Nat.mul_le_mul_right _ (hC a ha b hb)
  calc
    _ ≤ _ := (Finset.card_le_card hbad).trans card_biUnion_le
    _ ≤ ∑ a ∈ P, ∑ b ∈ P, (V a b).card := sum_le_sum fun _ _ => card_biUnion_le
    _ ≤ ∑ _a ∈ P, ∑ _b ∈ P, s*(P.card-3).choose (k-3) :=
      sum_le_sum fun a ha => sum_le_sum (hV a ha)
    _ = _ := by simp; ring

theorem irregular_fraction (P : Finset Plane) (s k : ℕ) (hk : 3 ≤ k) (hn : k ≤ P.card)
    (hs : ∀ a ∈ P, ∀ b ∈ P, a ≠ b →
      (P.filter (fun c => Collinear ℝ ({a,b,c} : Set Plane))).card ≤ s) :
    (((P.powersetCard k).filter (fun R => ¬NoThreeCollinear R)).card : ℝ) /
      (P.card.choose k) ≤
      ((P.card:ℝ)^2*s*(k.choose 3)) / P.card.choose 3 := by
  have h := irregular_subsets P s k hk hs
  have hc : ((P.card.choose k : ℕ) : ℝ) * k.choose 3 =
      (P.card.choose 3 : ℝ)*(P.card-3).choose (k-3) := by exact_mod_cast Nat.choose_mul hk
  have h₁ : (0:ℝ) < P.card.choose k := by exact_mod_cast Nat.choose_pos hn
  have h₂ : (0:ℝ) < P.card.choose 3 := by exact_mod_cast Nat.choose_pos (hk.trans hn)
  apply (div_le_div_iff₀ h₁ h₂).mpr
  have h' : (((P.powersetCard k).filter (fun R => ¬NoThreeCollinear R)).card : ℝ) ≤
      (P.card:ℝ)^2*s*(P.card-3).choose (k-3) := by exact_mod_cast h
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right h' h₂.le
    _ = _ := by linear_combination (-(P.card:ℝ)^2*s)*hc

end
end HullSampling
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullAverages.lean` -/

/-! A finite inequality relating the farthest-site rank, the local incidence bound,
and the expected number of hull vertices in a half sample. -/

namespace ErdosPinnedDistances
namespace HullSampling
open _root_.Finset
noncomputable section
open Classical

def sampleAverage (P : Finset Plane) (k : ℕ) (f : Finset Plane → ℝ) : ℝ :=
  (∑ S ∈ P.powersetCard k, f S)/P.card.choose k

private theorem average_const (P : Finset Plane) {k : ℕ} (hn : k ≤ P.card) (c : ℝ) :
    sampleAverage P k (fun _ => c) = c := by
  have h : (P.card.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  simp [sampleAverage,card_powersetCard,field,h]

private theorem average_add (P : Finset Plane) (k : ℕ) (f g : Finset Plane → ℝ) :
    sampleAverage P k (fun S => f S+g S) = sampleAverage P k f + sampleAverage P k g := by
  simp [sampleAverage,sum_add_distrib,add_div]

private theorem average_mul (P : Finset Plane) (k : ℕ) (c : ℝ) (f : Finset Plane → ℝ) :
    sampleAverage P k (fun S => c*f S) = c*sampleAverage P k f := by
  simp [sampleAverage,← mul_sum,mul_div_assoc]

private theorem average_mono (P : Finset Plane) (k : ℕ) {f g : Finset Plane → ℝ}
    (h : ∀ S ∈ P.powersetCard k, f S ≤ g S) : sampleAverage P k f ≤ sampleAverage P k g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

theorem average_tail_lower (P : Finset Plane) (hc : NoFourCocircular P) (k : ℕ)
    (hk : 0 < k) (hn : 16*k ≤ P.card) :
    1/(8*(k:ℝ)) ≤ sampleAverage P k (tailDensity P) := by
  let n := P.card
  let l := n/(2*k)
  have h2k : 0 < 2*k := by omega
  have hl8 : 8 ≤ l := (Nat.le_div_iff_mul_le h2k).mpr (by dsimp [n]; omega)
  have hlP : l ≤ P.card := Nat.div_le_self ..
  have hsmall : 2*k*l ≤ P.card := Nat.mul_div_le n (2*k)
  have hupper : n < 2*k*(l+1) := by
    have h := Nat.mod_add_div n (2*k)
    have hr := Nat.mod_lt n h2k
    dsimp [l]
    nlinarith
  have hbound : P.card ≤ 4*k*(l-3) := by
    have hh : l-3+3=l := by omega
    have hh' : 2*k*(l+1) ≤ 4*k*(l-3) := by nlinarith [Nat.mul_sub_left_distrib k l 3]
    exact hupper.le.trans hh'
  let F := P.powersetCard k
  let counts (S : Finset Plane) := ∑ x ∈ P, (tailSites P S x).card
  have ht (x : Plane) : (l-3)*F.card ≤ 2*∑ S ∈ F, (tailSites P S x).card :=
    farthest_rank_lower P hc x k l hk (by omega) hlP hsmall
  have hsum : P.card*((l-3)*F.card) ≤ 2*∑ S ∈ F, counts S := by
    have h := sum_le_sum (s := P) fun x _ => ht x
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum,sum_comm (s := P) (t := F),counts] using h
  have hfinal : P.card^2*F.card ≤ 8*k*∑ S ∈ F, counts S := by
    calc
      _ ≤ P.card*(4*k*(l-3))*F.card := by rw [pow_two]; gcongr
      _ = (4*k)*(P.card*((l-3)*F.card)) := by ring
      _ ≤ (4*k)*(2*∑ S ∈ F, counts S) := Nat.mul_le_mul_left _ hsum
      _ = _ := by ring
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hn' : (0:ℝ) < P.card := by exact_mod_cast (show 0 < P.card by omega)
  have hf : (0:ℝ) < P.card.choose k := by exact_mod_cast Nat.choose_pos (by omega : k ≤ P.card)
  unfold sampleAverage tailDensity
  rw [← sum_div,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have hf' : ((P.card:ℝ)^2)*((P.card.choose k):ℝ) ≤
      8*(k:ℝ)*∑ S ∈ F,(counts S:ℝ) := by
    rw [← card_powersetCard k P]; exact_mod_cast hfinal
  simpa [counts,F,mul_comm] using hf'

theorem average_tail_upper (P : Finset Plane) (K C : ℝ)
    (hc : NoFourCocircular P) (hframe : ∀ p ∈ P, -K ≤ p 1 ∧ p 1 ≤ K)
    (hx : Set.InjOn (fun p : Plane => p 0) (P : Set Plane))
    (hy : Set.InjOn (fun p : Plane => p 1) (P : Set Plane))
    (hC : 0 ≤ C) (hlocal : LocalTriangleBound P C) (k : ℕ) (hk : 3 ≤ k) (hn : k ≤ P.card) :
    sampleAverage P k (tailDensity P) ≤ exceptionalPairs P/(P.card:ℝ)^2 +
      C*((sampleAverage P k (conflictMoment P K 4))^(1/3:ℝ) +
        sampleAverage P k (conflictMoment P K 2) + 152*k*(P.card:ℝ)^(-1/9:ℝ)) +
      (((P.powersetCard k).filter (fun S => ¬NoThreeCollinear S)).card : ℝ)/P.card.choose k := by
  let e := exceptionalPairs P/(P.card:ℝ)^2
  let d := 152*(k:ℝ)*(P.card:ℝ)^(-1/9:ℝ)
  let b4 := conflictMoment P K 4
  let b2 := conflictMoment P K 2
  let bad (S : Finset Plane) : ℝ := if ¬NoThreeCollinear S then 1 else 0
  have h₄ (S : Finset Plane) : 0 ≤ b4 S := sum_nonneg fun _ _ => by positivity
  have h₂ (S : Finset Plane) : 0 ≤ b2 S := sum_nonneg fun _ _ => by positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have he : 0 ≤ e := by
    dsimp [e]; rw [← bad_sum]; positivity
  have hn' : 0 < P.card := by omega
  have hpoint (S : Finset Plane) (hS : S ∈ P.powersetCard k) :
      tailDensity P S ≤ e+C*((b4 S)^(1/3:ℝ)+b2 S+d)+bad S := by
    obtain ⟨hSP,hs⟩ := mem_powersetCard.mp hS
    by_cases hreg : NoThreeCollinear S
    · simpa [e,d,b4,b2,bad,hreg,hs] using local_tail_density P S K C hn' hSP (by omega) hreg
        hc hframe hx hy hC hlocal
    · have ht : tailDensity P S ≤ 1 := by
        have hh : ∑ x ∈ P, (tailSites P S x).card ≤ P.card^2 := by
          calc
            _ ≤ ∑ _x ∈ P, P.card := sum_le_sum fun _ _ => Finset.card_le_card (filter_subset ..)
            _ = _ := by simp [pow_two]
        apply (div_le_one (sq_pos_of_pos (Nat.cast_pos.mpr hn'))).mpr
        exact_mod_cast hh
      have hnon := mul_nonneg hC (add_nonneg (add_nonneg (Real.rpow_nonneg (h₄ S) (1/3:ℝ)) (h₂ S)) hd)
      simp [bad,hreg]
      linarith
  have H := average_mono P k hpoint
  simp only [average_add,average_const P hn,average_mul] at H
  have hj : sampleAverage P k (fun S => (b4 S)^(1/3:ℝ)) ≤ (sampleAverage P k b4)^(1/3:ℝ) := by
    simpa only [sampleAverage,card_powersetCard] using
      average_cube_root (P.powersetCard k) (powersetCard_nonempty.mpr hn) b4 (fun S _ => h₄ S)
  have hbad : sampleAverage P k bad =
      (((P.powersetCard k).filter (fun S => ¬NoThreeCollinear S)).card : ℝ)/P.card.choose k := by
    unfold sampleAverage bad
    rw [sum_boole]
  rw [hbad] at H
  apply H.trans
  gcongr

end
end HullSampling
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullIndependent.lean` -/

/-! Compare fixed-size uniform subsets to independent uniform sampled sites. -/

namespace ErdosPinnedDistances
namespace HullSampling
open _root_.Finset
noncomputable section
def sampleSites {m : ℕ} (x : Fin m → Plane) : Finset Plane := univ.image x

def independentAverage (P : Finset Plane) (m : ℕ) (f : (Fin m → Plane) → ℝ) : ℝ :=
  (∑ v : Fin m → P, f (fun i => (v i : Plane))) / (P.card:ℝ)^m

private theorem many_enumerations (P S : Finset Plane) {m : ℕ} (hS : S ⊆ P) (hs : S.card=m) :
    m.factorial ≤ (univ.filter (fun v : Fin m → P => sampleSites (fun i => (v i : Plane)) = S)).card := by
  let T := univ.filter (fun v : Fin m → P => sampleSites (fun i => (v i : Plane)) = S)
  let lift (e : Fin m ≃ S) (i : Fin m) : P := ⟨e i, hS (e i).property⟩
  have mem (e : Fin m ≃ S) : lift e ∈ T := by
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact (e i).property
    · intro hx
      obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
      exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
  let g (e : Fin m ≃ S) : T := ⟨lift e,mem e⟩
  have hinj : Function.Injective g := by
    intro e e' h
    apply Equiv.ext
    intro i
    apply Subtype.ext
    exact congrArg (fun q : T => (q.val i : Plane)) h
  have hc := Fintype.card_le_of_injective g hinj
  simpa only [Fintype.card_equiv (Finset.equivFinOfCardEq hs).symm,Fintype.card_fin,Fintype.card_coe,T] using hc

private theorem falling_fraction {n m : ℕ} (hm : 0 < m) (hn : 2*m^2 ≤ n) :
    (n:ℝ)^m ≤ 2*n.descFactorial m := by
  have hmn : m ≤ n := by nlinarith [Nat.le_mul_self m]
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hm' : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have hmn' : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have hd : ((n:ℝ)-m)^m ≤ n.descFactorial m := by
    have h : (n-m)^m ≤ n.descFactorial m := (Nat.pow_le_pow_left (by omega : n-m ≤ n+1-m) m).trans
      (n.pow_sub_le_descFactorial m)
    rw [← Nat.cast_sub hmn (R := ℝ)]
    exact_mod_cast h
  have he : -2 ≤ -((m:ℝ)/n) := by have hh := (div_le_one hn').mpr hmn'; linarith
  have hbern := one_add_mul_le_pow he m
  have hfrac : (1/2:ℝ) ≤ (1-(m:ℝ)/n)^m := by
    have H : (m:ℝ)*((m:ℝ)/n) ≤ 1/2 := by
      rw [← mul_div_assoc,div_le_div_iff₀ hn' (by norm_num)]
      exact_mod_cast (by nlinarith : m*m*2 ≤ 1*n)
    rw [← sub_eq_add_neg] at hbern
    linarith only [H,hbern]
  have hmul := mul_le_mul_of_nonneg_right hfrac (pow_nonneg hn'.le m)
  rw [← mul_pow,sub_mul,one_mul,div_mul_cancel₀ _ hn'.ne'] at hmul
  linarith only [hd,hmul]

/-- Every statistic depending on the unordered support of independent draws captures
at least half its uniform-without-replacement expectation when n ≥ 2m². -/
theorem half_average_independent (P : Finset Plane) (m : ℕ) (hm : 0 < m) (hn : 2*m^2 ≤ P.card)
    (f : Finset Plane → ℝ) (hf : ∀ S, 0 ≤ f S) :
    sampleAverage P m f / 2 ≤ independentAverage P m (fun x => f (sampleSites x)) := by
  let T := P.powersetCard m
  let support (v : Fin m → P) := sampleSites fun i => (v i : Plane)
  have hrow (S : Finset Plane) (hs : S ∈ T) : (m.factorial:ℝ)*f S ≤
      ∑ v ∈ univ.filter (support · = S), f (support v) := by
    have hmN := many_enumerations P S (mem_powersetCard.mp hs).1 (mem_powersetCard.mp hs).2
    have he : ∑ v ∈ univ.filter (support · = S), f (support v) =
        ((univ.filter (support · = S)).card:ℝ)*f S := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl (fun v hv => congrArg f (mem_filter.mp hv).2)
    rw [he]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmN) (hf S)
  have H : (m.factorial:ℝ)*(∑ S ∈ T, f S) ≤ ∑ v : Fin m → P, f (support v) := by
    rw [mul_sum]
    apply (sum_le_sum hrow).trans
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun v _ _ => hf _)
  have h1 := falling_fraction hm hn
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul] at h1
  have hmn : m ≤ P.card := by nlinarith [Nat.le_mul_self m]
  have hn' : (0:ℝ) < P.card := by exact_mod_cast (show 0 < P.card by omega)
  have hcf : (0:ℝ) < P.card.choose m := by exact_mod_cast Nat.choose_pos hmn
  unfold sampleAverage independentAverage
  rw [div_div,div_le_div_iff₀ (by positivity) (pow_pos hn' _)]
  have H' := mul_le_mul_of_nonneg_right H (show 0 ≤ (P.card.choose m:ℝ)*2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left h1 (sum_nonneg (s := T) fun S _ => hf S)
  change (∑ S ∈ T, f S)*(P.card:ℝ)^m ≤ (∑ v, f (support v))*_
  exact h2.trans (by convert H' using 1; ring)

end
end HullSampling
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullProportion.lean` -/

/-! A uniform positive hull fraction once the finite error terms are small. -/

namespace ErdosPinnedDistances
namespace HullSampling
open _root_.Finset
noncomputable section
open Classical

def hullFraction (P : Finset Plane) (m : ℕ) : ℝ :=
  sampleAverage P m (fun S => ((hullVertices S).card : ℝ)) / m

private def momentConstant : ℝ := 152*4^7*24

/-- The constant depends only on the uniform local triangle estimate. All dependence on
the ambient set is explicit in the error hypothesis. -/
theorem positive_hull_fraction (P : Finset Plane) (K C : ℝ)
    (hc : NoFourCocircular P) (hframe : ∀ p ∈ P, -K ≤ p 1 ∧ p 1 ≤ K)
    (hx : Set.InjOn (fun p : Plane => p 0) (P : Set Plane))
    (hy : Set.InjOn (fun p : Plane => p 1) (P : Set Plane))
    (hC : 1 ≤ C) (hlocal : LocalTriangleBound P C) (m : ℕ) (hm : 14 ≤ m) (hn : 32*m ≤ P.card)
    (herr : (m:ℝ)*(exceptionalPairs P/(P.card:ℝ)^2 + C*(152*(2*m)*(P.card:ℝ)^(-1/9:ℝ)) +
      (((P.powersetCard (2*m)).filter (fun S => ¬NoThreeCollinear S)).card : ℝ)/P.card.choose (2*m))
      ≤ 1/32) :
    (1/(64*C*(152*4^7*24)))^3 ≤ hullFraction P m := by
  let n := (P.card:ℝ)
  let a := hullFraction P m
  let H := sampleAverage P m (fun S => ((hullVertices S).card : ℝ))
  let b (k : ℕ) := sampleAverage P (2*m) (conflictMoment P K k)
  let D := momentConstant
  have hD : 1 ≤ D := by norm_num [D,momentConstant]
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hH : 0 ≤ H := div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have ha : 0 ≤ a := div_nonneg hH hm'.le
  have h₀ (k : ℕ) : 0 ≤ b k := div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _) (Nat.cast_nonneg _)
  have moment (k : ℕ) (hk : k.factorial ≤ 24) : b k ≤ D*H/(m:ℝ)^k := by
    apply (farthest_sample_moment P K hframe hc hx hy m k hm (by omega)).trans
    change (152*4^7*k.factorial / ((m:ℝ)+1)^k)*H ≤ _
    rw [div_mul_eq_mul_div]
    apply div_le_div₀ (by positivity) _ (pow_pos hm' _) (by gcongr; linarith)
    apply mul_le_mul_of_nonneg_right _ hH
    dsimp [D,momentConstant]; gcongr; exact_mod_cast hk
  have m₂ : (m:ℝ)*b 2 ≤ D*a := by
    have h := (le_div_iff₀ (pow_pos hm' _)).mp (moment 2 (by decide))
    change _ ≤ D*(H/m)
    rw [← mul_div_assoc,le_div_iff₀ hm']
    linarith
  have m₄ : (m:ℝ)*(b 4)^(1/3:ℝ) ≤ D*a^(1/3:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : 3≠0) (mul_nonneg (by linarith) (Real.rpow_nonneg ha _))
    have hp (x : ℝ) (hx : 0 ≤ x) : (x^(1/3:ℝ))^3 = x := by
      rw [← Real.rpow_mul_natCast hx]; norm_num
    rw [mul_pow,mul_pow,hp _ (h₀ 4),hp _ ha]
    have H₄ := (le_div_iff₀ (pow_pos hm' _)).mp (moment 4 (by decide))
    have hA : (m:ℝ)^3*b 4 ≤ D*a := by
      change _ ≤ D*(H/m)
      rw [← mul_div_assoc,le_div_iff₀ hm']
      nlinarith only [H₄]
    exact hA.trans (mul_le_mul_of_nonneg_right (by norm_num [D,momentConstant]) ha)
  have hlow := average_tail_lower P hc (2*m) (by omega) (by omega)
  have hhigh := average_tail_upper P K C hc hframe hx hy (by linarith) hlocal (2*m)
    (by omega) (by omega)
  have hh := hlow.trans hhigh
  change _ ≤ exceptionalPairs P/n^2 + C*((b 4)^(1/3:ℝ)+b 2+152*((2*m:ℕ):ℝ)*n^(-1/9:ℝ)) +
    (((P.powersetCard (2*m)).filter (fun S => ¬NoThreeCollinear S)).card : ℝ)/P.card.choose (2*m) at hh
  push_cast at hh
  have hh' := (div_le_iff₀ (by positivity)).mp hh
  have hmult := mul_le_mul_of_nonneg_left (add_le_add m₄ m₂) (show 0≤C by linarith)
  dsimp [n] at hh'
  have hl : 1/8 ≤ (4*C*D)*(a^(1/3:ℝ)+a) := by nlinarith only [hh',hmult,herr]
  have hCD : 1 ≤ 4*C*D := by nlinarith [mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hD)]
  have hpos := normalized_hull_fraction hCD ha hl
  convert hpos using 1
  congr 2
  dsimp [D,momentConstant]
  ring

end
end HullSampling
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullFrames.lean` -/

/-! A finite configuration can be put in a generic orthogonal frame without changing its
circle multiplicities, irregular-sample count, exceptional pairs, or sampled hull sizes. -/

namespace ErdosPinnedDistances
namespace HullSampling
open _root_.Finset _root_.Set
noncomputable section
open Classical

def turn (t : ℝ) : Plane ≃ₗᵢ[ℝ] Plane := by
  let r := Real.sqrt (1+t^2)
  have hpos : 0 < 1+t^2 := by positivity
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  have hr₂ : r^2=1+t^2 := Real.sq_sqrt hpos.le
  let f : Plane →ₗ[ℝ] Plane := {
    toFun := fun p => WithLp.toLp 2 ![(p 0+t*p 1)/r,(p 1-t*p 0)/r]
    map_add' := by
      intro a b
      apply PiLp.ext; intro i; fin_cases i <;>
        simp [PiLp.add_apply] <;> ring
    map_smul' := by
      intro c a
      apply PiLp.ext; intro i; fin_cases i <;>
        simp [PiLp.smul_apply,smul_eq_mul] <;> ring }
  let g : Plane →ₗᵢ[ℝ] Plane := { f with
    norm_map' := by
      intro p
      apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp
      rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Fin.sum_univ_two]
      simp [f,Real.norm_eq_abs]
      field_simp
      simp only [sq_abs,hr₂]
      ring }
  exact g.toLinearIsometryEquiv rfl

theorem turn_apply₀ (t : ℝ) (p : Plane) : turn t p 0=(p 0+t*p 1)/Real.sqrt (1+t^2) := rfl
theorem turn_apply₁ (t : ℝ) (p : Plane) : turn t p 1=(p 1-t*p 0)/Real.sqrt (1+t^2) := rfl

abbrev transform (e : Plane ≃ₗᵢ[ℝ] Plane) (P : Finset Plane) := P.map e.toEquiv.toEmbedding

theorem generic_frame (P : Finset Plane) : ∃ (e : Plane ≃ₗᵢ[ℝ] Plane) (K : ℝ),
    (∀ p ∈ transform e P, -K ≤ p 1 ∧ p 1 ≤ K) ∧
    Set.InjOn (fun p : Plane => p 0) (transform e P : Set Plane) ∧
    Set.InjOn (fun p : Plane => p 1) (transform e P : Set Plane) := by
  let T := (P ×ˢ P).biUnion (fun ab =>
    {-(ab.1 0-ab.2 0)/(ab.1 1-ab.2 1),(ab.1 1-ab.2 1)/(ab.1 0-ab.2 0)})
  obtain ⟨t,ht⟩ := T.exists_notMem
  let e := turn t
  let Q := transform e P
  let K := ∑ p ∈ Q, |p 1|
  have h (p q : Plane) (hp : p ∈ P) (hq : q ∈ P) :
      t ≠ -(p 0-q 0)/(p 1-q 1) ∧ t ≠ (p 1-q 1)/(p 0-q 0) := by
    have hh : ∀ u ∈ ({-(p 0-q 0)/(p 1-q 1),(p 1-q 1)/(p 0-q 0)} : Finset ℝ), u ∈ T :=
      fun _ hu => mem_biUnion.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,hu⟩
    exact ⟨fun he => ht (he ▸ hh _ (by simp)),fun he => ht (he ▸ hh _ (by simp))⟩
  have hs : Real.sqrt (1+t^2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  refine ⟨e,K,fun p hp => ?_,?_,?_⟩
  · have hx : |p 1| ≤ K := single_le_sum (f := fun q : Plane => |q 1|) (fun _ _ => abs_nonneg _) hp
    exact abs_le.mp hx
  · intro a ha b hb
    obtain ⟨p,hp,rfl⟩ := mem_map.mp ha
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hb
    intro he
    change (p 0+t*p 1)/Real.sqrt (1+t^2) = (q 0+t*q 1)/Real.sqrt (1+t^2) at he
    have H := (div_left_inj' hs).mp he
    have h₁ : p 1 = q 1 := by
      by_contra hne
      exact (h p q hp hq).1 ((eq_div_iff (sub_ne_zero.mpr hne)).mpr (by linarith))
    have h₀ : p 0 = q 0 := by rw [h₁] at H; linarith
    have hh : p=q := by apply PiLp.ext; intro i; fin_cases i <;> assumption
    rw [hh]
  · intro a ha b hb
    obtain ⟨p,hp,rfl⟩ := mem_map.mp ha
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hb
    intro he
    change (p 1-t*p 0)/Real.sqrt (1+t^2) = (q 1-t*q 0)/Real.sqrt (1+t^2) at he
    have H := (div_left_inj' hs).mp he
    have h₀ : p 0 = q 0 := by
      by_contra hne
      exact (h p q hp hq).2 ((eq_div_iff (sub_ne_zero.mpr hne)).mpr (by linarith))
    have h₁ : p 1 = q 1 := by rw [h₀] at H; linarith
    have hh : p=q := by apply PiLp.ext; intro i; fin_cases i <;> assumption
    rw [hh]

theorem transform_hull (e : Plane ≃ₗᵢ[ℝ] Plane) (P : Finset Plane) :
    hullVertices (transform e P) = transform e (hullVertices P) := by
  unfold hullVertices transform
  rw [filter_map]
  congr 1
  apply filter_congr
  intro x hx
  change e x ∈ (convexHull ℝ (P.map e.toEquiv.toEmbedding : Set Plane)).extremePoints ℝ ↔ _
  rw [coe_map]
  change e x ∈ (convexHull ℝ (e '' (P : Set Plane))).extremePoints ℝ ↔ _
  have h₁ : convexHull ℝ (e '' (P : Set Plane)) = e '' convexHull ℝ (P : Set Plane) :=
    (e.toLinearEquiv.toLinearMap.image_convexHull _).symm
  have h₂ : (e '' convexHull ℝ (P : Set Plane)).extremePoints ℝ = e '' (convexHull ℝ (P : Set Plane)).extremePoints ℝ :=
    (image_extremePoints e.toLinearEquiv _).symm
  rw [h₁,h₂]
  exact e.injective.mem_set_image

theorem transform_hull_fraction (e : Plane ≃ₗᵢ[ℝ] Plane) (P : Finset Plane) (m : ℕ) :
    hullFraction (transform e P) m = hullFraction P m := by
  simp only [hullFraction,sampleAverage,transform,powersetCard_map,sum_map,card_map]
  congr 2
  apply sum_congr rfl
  intro S _
  change ((hullVertices (transform e S)).card : ℝ) = _
  rw [transform_hull,card_map]

theorem transform_nofour (e : Plane ≃ₗᵢ[ℝ] Plane) {P : Finset Plane} (h : NoFourCocircular P) :
    NoFourCocircular (transform e P) := by
  rintro q r
  obtain ⟨u,rfl⟩ := e.surjective q
  simpa [transform,filter_map] using h u r

theorem transform_exceptional (e : Plane ≃ₗᵢ[ℝ] Plane) (P : Finset Plane) :
    exceptionalPairs (transform e P) = exceptionalPairs P := by
  have he (x : Plane) : (transform e P).erase (e x) = transform e (P.erase x) :=
    (Finset.map_erase e.toEquiv.toEmbedding P x).symm
  unfold exceptionalPairs
  rw [transform,sum_map]
  apply sum_congr rfl fun x _ => ?_
  change (∑ a ∈ (transform e P).erase (e x),
    if (fiber (transform e P) (e x) (dist (e x) a)).card = 3 then (0:ℝ) else 1) = _
  rw [he]
  unfold fiber
  rw [he]
  simp [transform,filter_map,-Finset.map_erase]

theorem transform_nothree (e : Plane ≃ₗᵢ[ℝ] Plane) (S : Finset Plane) :
    NoThreeCollinear (transform e S) ↔ NoThreeCollinear S := by
  have go (e : Plane ≃ₗᵢ[ℝ] Plane) (S : Finset Plane) (hs : NoThreeCollinear S) :
      NoThreeCollinear (transform e S) := by
    rintro _ ha _ hb _ hc
    obtain ⟨a,haS,rfl⟩ := mem_map.mp ha
    obtain ⟨b,hbS,rfl⟩ := mem_map.mp hb
    obtain ⟨c,hcS,rfl⟩ := mem_map.mp hc
    intro hab hac hbc
    have hand := hs a haS b hbS c hcS (fun h => hab (congrArg _ h)) (fun h => hac (congrArg _ h))
      (fun h => hbc (congrArg _ h))
    have hai := affineIndependent_iff_not_collinear_set.mpr hand
    have he := hai.map' e.toLinearEquiv.toAffineEquiv.toAffineMap e.injective
    apply affineIndependent_iff_not_collinear_set.mp
    convert he using 1
    funext i; fin_cases i <;> rfl
  constructor
  · intro h
    simpa [transform,map_map] using go e.symm (transform e S) h
  · exact go e S

theorem transform_irregular (e : Plane ≃ₗᵢ[ℝ] Plane) (P : Finset Plane) (m : ℕ) :
    (((transform e P).powersetCard m).filter (fun S => ¬NoThreeCollinear S)).card =
    ((P.powersetCard m).filter (fun S => ¬NoThreeCollinear S)).card := by
  rw [transform,powersetCard_map,filter_map,card_map]
  congr 1
  apply filter_congr
  intro S _
  exact not_congr (transform_nothree e S)

end
end HullSampling
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceIncidenceCrossing.lean` -/

/-!
# Crossing lemma for x-monotone arcs

Adapted from `hongjin-he/erdos-lean`, commit `efede9693a3192e324bc092e5510f16a2aff1804`,
under Apache License 2.0. The original modules are `ErdosLean/Erdos956Upper/Defs.lean`
(arc definitions), `Parts/ArcOrder.lean`, `Parts/PlanarBound.lean`, `Parts/SubsetAverage.lean`,
and `Parts/CrossingLemma.lean`. This copy combines those sections under one project namespace
and omits the unrelated convex-body definitions. The upstream license is included below.
-/

namespace ErdosPinnedDistances.Crossing

abbrev E := EuclideanSpace ℝ (Fin 2)
noncomputable section

def pt2 (x y : ℝ) : E := !₂[x, y]

@[simp] theorem pt2_zero (x y : ℝ) : pt2 x y 0 = x := rfl
@[simp] theorem pt2_one (x y : ℝ) : pt2 x y 1 = y := rfl

structure Arc where
  l : ℝ
  r : ℝ
  f : ℝ → ℝ

namespace Arc

/-- Well-formedness: `l < r` and `f` continuous on `[l, r]`. -/
def Valid (a : Arc) : Prop := a.l < a.r ∧ ContinuousOn a.f (Set.Icc a.l a.r)

/-- Left endpoint `(l, f l)`. -/
def left (a : Arc) : E := pt2 a.l (a.f a.l)

/-- Right endpoint `(r, f r)`. -/
def right (a : Arc) : E := pt2 a.r (a.f a.r)

/-- Two arcs cross if they share a point interior to both. -/
def Crosses (a b : Arc) : Prop :=
  ∃ x, x ∈ Set.Ioo a.l a.r ∧ x ∈ Set.Ioo b.l b.r ∧ a.f x = b.f x

/-- The point `z` is not an interior point of the arc. -/
def Avoids (a : Arc) (z : E) : Prop := ¬ (z 0 ∈ Set.Ioo a.l a.r ∧ z 1 = a.f (z 0))

/-- The arcs share an endpoint. -/
def ShareEnd (a b : Arc) : Prop :=
  a.left = b.left ∨ a.left = b.right ∨ a.right = b.left ∨ a.right = b.right

end Arc

/-- Ordered crossing pairs of distinct edges. -/
def crossAll {ι : Type*} (A : Finset ι) (arc : ι → Arc) : Finset (ι × ι) := by
  classical
  exact (A ×ˢ A).filter fun q => q.1 ≠ q.2 ∧ (arc q.1).Crosses (arc q.2)

/-- Ordered crossing pairs of edges sharing an endpoint. -/
def crossAdj {ι : Type*} (A : Finset ι) (arc : ι → Arc) : Finset (ι × ι) := by
  classical
  exact (crossAll A arc).filter fun q => (arc q.1).ShareEnd (arc q.2)

/-- Ordered crossing pairs of edges with four distinct endpoints. -/
def crossDisj {ι : Type*} (A : Finset ι) (arc : ι → Arc) : Finset (ι × ι) := by
  classical
  exact (crossAll A arc).filter fun q => ¬ (arc q.1).ShareEnd (arc q.2)

end
end ErdosPinnedDistances.Crossing

/-!
# Erdős #956 upper bound — P10: vertical order of non-crossing arcs

On the common open interval of two valid non-crossing arcs the sign of `a.f - b.f` is constant (intermediate value theorem).
-/

namespace ErdosPinnedDistances.Crossing

theorem Arc.lt_of_lt_of_not_crosses {a b : Arc} (ha : a.Valid) (hb : b.Valid)
    (hnc : ¬ a.Crosses b) {x y : ℝ} (hxa : x ∈ Set.Ioo a.l a.r) (hxb : x ∈ Set.Ioo b.l b.r)
    (hya : y ∈ Set.Ioo a.l a.r) (hyb : y ∈ Set.Ioo b.l b.r) (hlt : a.f x < b.f x) :
    a.f y < b.f y := by
  by_contra hge
  rw [not_lt] at hge
  have hsa : Set.uIcc x y ⊆ Set.Ioo a.l a.r := Set.OrdConnected.uIcc_subset inferInstance hxa hya
  have hsb : Set.uIcc x y ⊆ Set.Ioo b.l b.r := Set.OrdConnected.uIcc_subset inferInstance hxb hyb
  have hca : ContinuousOn a.f (Set.uIcc x y) :=
    ha.2.mono (hsa.trans Set.Ioo_subset_Icc_self)
  have hcb : ContinuousOn b.f (Set.uIcc x y) :=
    hb.2.mono (hsb.trans Set.Ioo_subset_Icc_self)
  have hc : ContinuousOn (fun t => b.f t - a.f t) (Set.uIcc x y) := hcb.sub hca
  have h0 : (0 : ℝ) ∈ Set.uIcc ((fun t => b.f t - a.f t) x) ((fun t => b.f t - a.f t) y) := by
    simp only
    rw [Set.mem_uIcc]
    right
    constructor <;> linarith
  obtain ⟨z, hz, hz0⟩ := intermediate_value_uIcc hc h0
  exact hnc ⟨z, hsa hz, hsb hz, by simp only at hz0; linarith⟩

end ErdosPinnedDistances.Crossing

/-!
# Erdős #956 upper bound — P11: non-crossing x-monotone drawings have at most 4v edges

Combinatorial replacement of Euler's formula (no Jordan curve theorem): at a vertex `u` with
right-going arcs ordered from bottom to top, every arc `b` that is not the topmost one has an
immediate upper neighbour `a` (its *successor*).  The *wedge* `(b, a)` is closed by the vertex `z`
of smallest abscissa in the closed region between `b` and `a` (to the right of `u`, up to the
first right end among `a`, `b`).  Nothing lies strictly between `b` and `a` to the left of `z`
(*adjacency*), and from this one shows that `b ↦ (z, [z = right end of a])` is injective.
Topmost arcs are determined by their left endpoint.  Hence `e ≤ 2v + v = 3v ≤ 4v`.
-/

namespace ErdosPinnedDistances.Crossing

open Metric _root_.Filter _root_.Topology

lemma pb_cwa_Ici {f : ℝ → ℝ} {l r p : ℝ} (hf : ContinuousOn f (Set.Icc l r)) (hlp : l ≤ p)
    (hpr : p < r) : ContinuousWithinAt f (Set.Ici p) p :=
  (hf p ⟨hlp, hpr.le⟩).mono_of_mem_nhdsWithin
    (Filter.mem_of_superset (Icc_mem_nhdsGE hpr) (Set.Icc_subset_Icc_left hlp))

lemma pb_cwa_Iic {f : ℝ → ℝ} {l r p : ℝ} (hf : ContinuousOn f (Set.Icc l r)) (hlp : l < p)
    (hpr : p ≤ r) : ContinuousWithinAt f (Set.Iic p) p :=
  (hf p ⟨hlp.le, hpr⟩).mono_of_mem_nhdsWithin
    (Filter.mem_of_superset (Icc_mem_nhdsLE hlp) (Set.Icc_subset_Icc_right hpr))

lemma pb_exists_right {g h : ℝ → ℝ} {p x : ℝ} (hg : ContinuousWithinAt g (Set.Ici p) p)
    (hh : ContinuousWithinAt h (Set.Ici p) p) (hlt : g p < h p) (hpx : p < x) :
    ∃ y, p < y ∧ y < x ∧ g y < h y := by
  have h1 : ∀ᶠ y in 𝓝[≥] p, g y < h y := Filter.Tendsto.eventually_lt hg hh hlt
  have h2 : ∀ᶠ y in 𝓝[>] p, g y < h y :=
    h1.filter_mono (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  have h3 : ∀ᶠ y in 𝓝[>] p, y ∈ Set.Ioo p x := Ioo_mem_nhdsGT hpx
  obtain ⟨y, hy, hy'⟩ := (h2.and h3).exists
  exact ⟨y, hy'.1, hy'.2, hy⟩

lemma pb_exists_left {g h : ℝ → ℝ} {q x : ℝ} (hg : ContinuousWithinAt g (Set.Iic q) q)
    (hh : ContinuousWithinAt h (Set.Iic q) q) (hlt : g q < h q) (hxq : x < q) :
    ∃ y, x < y ∧ y < q ∧ g y < h y := by
  have h1 : ∀ᶠ y in 𝓝[≤] q, g y < h y := Filter.Tendsto.eventually_lt hg hh hlt
  have h2 : ∀ᶠ y in 𝓝[<] q, g y < h y :=
    h1.filter_mono (nhdsWithin_mono _ Set.Iio_subset_Iic_self)
  have h3 : ∀ᶠ y in 𝓝[<] q, y ∈ Set.Ioo x q := Ioo_mem_nhdsLT hxq
  obtain ⟨y, hy, hy'⟩ := (h2.and h3).exists
  exact ⟨y, hy'.1, hy'.2, hy⟩

lemma pb_E_ext {z w : E} (h0 : z 0 = w 0) (h1 : z 1 = w 1) : z = w := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma pb_left_zero (a : Arc) : a.left 0 = a.l := rfl

theorem planar_bound {ι : Type*} (V : Finset E) (A : Finset ι) (arc : ι → Arc)
    (hvalid : ∀ i ∈ A, (arc i).Valid)
    (hend : ∀ i ∈ A, (arc i).left ∈ V ∧ (arc i).right ∈ V)
    (havoid : ∀ i ∈ A, ∀ z ∈ V, (arc i).Avoids z)
    (hsimple : ∀ i ∈ A, ∀ j ∈ A, (arc i).left = (arc j).left →
      (arc i).right = (arc j).right → i = j)
    (hnc : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ¬ (arc i).Crosses (arc j)) :
    A.card ≤ 4 * V.card := by
  classical
  -- order tools
  have ord : ∀ i ∈ A, ∀ j ∈ A, ∀ x y : ℝ, x ∈ Set.Ioo (arc i).l (arc i).r →
      x ∈ Set.Ioo (arc j).l (arc j).r → y ∈ Set.Ioo (arc i).l (arc i).r →
      y ∈ Set.Ioo (arc j).l (arc j).r → (arc i).f x < (arc j).f x → (arc i).f y < (arc j).f y := by
    intro i hi j hj x y hxi hxj hyi hyj hlt
    by_cases hij : i = j
    · subst hij; exact absurd hlt (lt_irrefl _)
    · exact Arc.lt_of_lt_of_not_crosses (hvalid i hi) (hvalid j hj) (hnc i hi j hj hij)
        hxi hxj hyi hyj hlt
  have sep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∀ x, x ∈ Set.Ioo (arc i).l (arc i).r →
      x ∈ Set.Ioo (arc j).l (arc j).r → (arc i).f x < (arc j).f x ∨ (arc j).f x < (arc i).f x := by
    intro i hi j hj hij x hxi hxj
    exact lt_or_gt_of_ne (fun h => hnc i hi j hj hij ⟨x, hxi, hxj, h⟩)
  have leq : ∀ i j, (arc i).left = (arc j).left →
      (arc i).l = (arc j).l ∧ (arc i).f (arc j).l = (arc j).f (arc j).l := by
    intro i j h
    have h0 : (arc i).l = (arc j).l := congrArg (fun p : E => p 0) h
    have h1 : (arc i).f (arc i).l = (arc j).f (arc j).l := congrArg (fun p : E => p 1) h
    refine ⟨h0, ?_⟩
    calc (arc i).f (arc j).l = (arc i).f (arc i).l := by rw [h0]
      _ = _ := h1
  -- a common abscissa just right of each vertex
  have hxs0 : ∀ u : E, ∃ x : ℝ, ∀ j ∈ A, (arc j).left = u → x ∈ Set.Ioo (arc j).l (arc j).r := by
    intro u
    by_cases hne : (A.filter fun j => (arc j).left = u).Nonempty
    · obtain ⟨j0, hj0, hmin⟩ := (A.filter fun j => (arc j).left = u).exists_min_image
        (fun j => (arc j).r) hne
      obtain ⟨hj0A, hj0u⟩ := Finset.mem_filter.1 hj0
      refine ⟨(u 0 + (arc j0).r) / 2, fun j hj hju => ?_⟩
      have hl : (arc j).l = u 0 := congrArg (fun p : E => p 0) hju
      have hl0 : (arc j0).l = u 0 := congrArg (fun p : E => p 0) hj0u
      have h1 := (hvalid j0 hj0A).1
      have h2 := (hvalid j hj).1
      have h3 : (arc j0).r ≤ (arc j).r := hmin j (Finset.mem_filter.2 ⟨hj, hju⟩)
      constructor <;> linarith
    · exact ⟨0, fun j hj hju => absurd ⟨j, Finset.mem_filter.2 ⟨hj, hju⟩⟩ hne⟩
  choose xs hxs using hxs0
  have hxsb : ∀ b ∈ A, xs (arc b).left ∈ Set.Ioo (arc b).l (arc b).r :=
    fun b hb => hxs _ b hb rfl
  -- `Up b j`: `j` starts at the left end of `b` and lies above `b`
  obtain ⟨Up, hUp⟩ : ∃ P : ι → ι → Prop, ∀ b j, P b j ↔ (j ∈ A ∧ (arc j).left = (arc b).left ∧
      (arc b).f (xs (arc b).left) < (arc j).f (xs (arc b).left)) := ⟨_, fun _ _ => Iff.rfl⟩
  -- the successor (immediate upper neighbour)
  have hsucc0 : ∀ b, ∃ a, (∃ j, Up b j) → Up b a ∧
      ∀ c, Up b c → (arc a).f (xs (arc b).left) ≤ (arc c).f (xs (arc b).left) := by
    intro b
    by_cases h : ∃ j, Up b j
    · obtain ⟨j, hj⟩ := h
      have hne : (A.filter (Up b)).Nonempty :=
        ⟨j, Finset.mem_filter.2 ⟨((hUp b j).1 hj).1, hj⟩⟩
      obtain ⟨a, ha, hmin⟩ := (A.filter (Up b)).exists_min_image
        (fun c => (arc c).f (xs (arc b).left)) hne
      exact ⟨a, fun _ => ⟨(Finset.mem_filter.1 ha).2,
        fun c hc => hmin c (Finset.mem_filter.2 ⟨((hUp b c).1 hc).1, hc⟩)⟩⟩
    · exact ⟨b, fun h' => absurd h' h⟩
  choose sc hsc using hsucc0
  have basic : ∀ b ∈ A, (∃ j, Up b j) →
      sc b ∈ A ∧ sc b ≠ b ∧ (arc (sc b)).l = (arc b).l ∧
      (arc (sc b)).f (arc b).l = (arc b).f (arc b).l ∧
      (arc b).l < (arc b).r ∧ (arc b).l < (arc (sc b)).r := by
    intro b hb hT
    obtain ⟨haA, hal, hlt⟩ := (hUp b (sc b)).1 (hsc b hT).1
    obtain ⟨h0, h1⟩ := leq _ _ hal
    refine ⟨haA, ?_, h0, h1, (hvalid b hb).1, ?_⟩
    · intro h; rw [h] at hlt; exact lt_irrefl _ hlt
    · rw [← h0]; exact (hvalid _ haA).1
  have hscleft : ∀ b, (∃ j, Up b j) → (arc (sc b)).left = (arc b).left :=
    fun b hT => ((hUp b (sc b)).1 (hsc b hT).1).2.1
  have hxsa : ∀ b, (∃ j, Up b j) → xs (arc b).left ∈ Set.Ioo (arc (sc b)).l (arc (sc b)).r :=
    fun b hT => hxs _ _ ((hUp b (sc b)).1 (hsc b hT).1).1 (hscleft b hT)
  have hxsab : ∀ b, (∃ j, Up b j) →
      (arc b).f (xs (arc b).left) < (arc (sc b)).f (xs (arc b).left) :=
    fun b hT => ((hUp b (sc b)).1 (hsc b hT).1).2.2
  -- `b` stays weakly below its successor
  have hbelow : ∀ b ∈ A, (∃ j, Up b j) → ∀ x, (arc b).l < x → x ≤ (arc b).r →
      x ≤ (arc (sc b)).r → (arc b).f x ≤ (arc (sc b)).f x := by
    intro b hb hT x h1 h2 h3
    obtain ⟨haA, -, hal, -, -, -⟩ := basic b hb hT
    by_contra hh
    rw [not_le] at hh
    obtain ⟨y, hy1, hy2, hy3⟩ := pb_exists_left
      (pb_cwa_Iic (hvalid _ haA).2 (by rw [hal]; exact h1) h3)
      (pb_cwa_Iic (hvalid b hb).2 h1 h2) hh h1
    have := ord b hb _ haA _ y (hxsb b hb) (hxsa b hT) ⟨hy1, by linarith⟩
      ⟨by linarith, by linarith⟩ (hxsab b hT)
    linarith
  -- the closing vertex of the wedge
  have hz0 : ∀ b, ∃ z : E, (b ∈ A ∧ ∃ j, Up b j) → z ∈ V ∧ (arc b).l < z 0 ∧
      z 0 ≤ (arc b).r ∧ z 0 ≤ (arc (sc b)).r ∧ (arc b).f (z 0) ≤ z 1 ∧
      z 1 ≤ (arc (sc b)).f (z 0) ∧
      ∀ w ∈ V, (arc b).l < w 0 → w 0 ≤ (arc b).r → w 0 ≤ (arc (sc b)).r →
        (arc b).f (w 0) ≤ w 1 → w 1 ≤ (arc (sc b)).f (w 0) → z 0 ≤ w 0 := by
    intro b
    by_cases hbT : b ∈ A ∧ ∃ j, Up b j
    · obtain ⟨hb, hT⟩ := hbT
      obtain ⟨haA, -, hal, -, hbl, hal'⟩ := basic b hb hT
      have hne : (V.filter (fun w : E => (arc b).l < w 0 ∧ w 0 ≤ (arc b).r ∧
          w 0 ≤ (arc (sc b)).r ∧ (arc b).f (w 0) ≤ w 1 ∧ w 1 ≤ (arc (sc b)).f (w 0))).Nonempty := by
        rcases le_total (arc b).r (arc (sc b)).r with hr | hr
        · refine ⟨(arc b).right, Finset.mem_filter.2 ⟨(hend b hb).2, hbl, le_rfl, hr, le_rfl, ?_⟩⟩
          exact hbelow b hb hT (arc b).r hbl le_rfl hr
        · refine ⟨(arc (sc b)).right,
            Finset.mem_filter.2 ⟨(hend _ haA).2, hal', hr, le_rfl, ?_, le_rfl⟩⟩
          exact hbelow b hb hT (arc (sc b)).r hal' hr le_rfl
      obtain ⟨z, hzR, hzmin⟩ := Finset.exists_min_image _ (fun w : E => w 0) hne
      obtain ⟨hzV, hz1, hz2, hz3, hz4, hz5⟩ := Finset.mem_filter.1 hzR
      exact ⟨z, fun _ => ⟨hzV, hz1, hz2, hz3, hz4, hz5,
        fun w hw h1 h2 h3 h4 h5 => hzmin w (Finset.mem_filter.2 ⟨hw, h1, h2, h3, h4, h5⟩)⟩⟩
    · exact ⟨0, fun h => absurd h hbT⟩
  choose z hz using hz0
  -- adjacency: nothing lies strictly between `b` and its successor left of `z b`
  have hadj : ∀ b ∈ A, (∃ j, Up b j) → ∀ c ∈ A, ∀ x, (arc b).l < x → x < z b 0 →
      x ∈ Set.Ioo (arc c).l (arc c).r → (arc b).f x < (arc c).f x →
      (arc c).f x < (arc (sc b)).f x → False := by
    intro b hb hT c hc x hbx hxz hxc h1 h2
    obtain ⟨haA, -, hal, haf, hbl, hal'⟩ := basic b hb hT
    obtain ⟨hzV, hz1, hz2, hz3, hz4, hz5, hzmin⟩ := hz b ⟨hb, hT⟩
    have hxb : x ∈ Set.Ioo (arc b).l (arc b).r := ⟨hbx, by linarith⟩
    have hxa : x ∈ Set.Ioo (arc (sc b)).l (arc (sc b)).r := ⟨by linarith, by linarith⟩
    have hcr := (hvalid c hc).1
    have hxc1 := hxc.1
    have hxc2 := hxc.2
    have hxb2 := hxb.2
    have hxa2 := hxa.2
    rcases lt_or_ge (arc b).l (arc c).l with hcl | hcl
    · have hA : (arc b).f (arc c).l ≤ (arc c).f (arc c).l := by
        by_contra hh
        rw [not_le] at hh
        obtain ⟨y, hy1, hy2, hy3⟩ := pb_exists_right (pb_cwa_Ici (hvalid c hc).2 le_rfl hcr)
          (pb_cwa_Ici (hvalid b hb).2 hcl.le (by linarith)) hh hxc1
        have := ord c hc b hb y x ⟨hy1, by linarith⟩ ⟨by linarith, by linarith⟩ hxc hxb hy3
        linarith
      have hB : (arc c).f (arc c).l ≤ (arc (sc b)).f (arc c).l := by
        by_contra hh
        rw [not_le] at hh
        obtain ⟨y, hy1, hy2, hy3⟩ := pb_exists_right
          (pb_cwa_Ici (hvalid _ haA).2 (by linarith) (by linarith))
          (pb_cwa_Ici (hvalid c hc).2 le_rfl hcr) hh hxc1
        have := ord _ haA c hc y x ⟨by linarith, by linarith⟩ ⟨hy1, by linarith⟩ hxa hxc hy3
        linarith
      have hm : z b 0 ≤ (arc c).l := hzmin (arc c).left (hend c hc).1 hcl
        (by rw [pb_left_zero]; linarith) (by rw [pb_left_zero]; linarith) hA hB
      linarith
    · have hcu : (arc b).l < (arc c).r := hbx.trans hxc2
      rcases lt_trichotomy ((arc c).f (arc b).l) ((arc b).f (arc b).l) with hlt | heq | hgt
      · obtain ⟨y, hy1, hy2, hy3⟩ := pb_exists_right (pb_cwa_Ici (hvalid c hc).2 hcl hcu)
          (pb_cwa_Ici (hvalid b hb).2 le_rfl hbl) hlt hbx
        have := ord c hc b hb y x ⟨by linarith, by linarith⟩ ⟨hy1, by linarith⟩ hxc hxb hy3
        linarith
      · rcases lt_or_eq_of_le hcl with hcl' | hcl'
        · exact havoid c hc _ (hend b hb).1 ⟨⟨hcl', hcu⟩, heq.symm⟩
        · have hcleft : (arc c).left = (arc b).left := by
            apply pb_E_ext hcl'
            show (arc c).f (arc c).l = (arc b).f (arc b).l
            rw [hcl']
            exact heq
          have hxsc := hxs _ c hc hcleft
          have hup : Up b c :=
            (hUp b c).2 ⟨hc, hcleft, ord b hb c hc x _ hxb hxc (hxsb b hb) hxsc h1⟩
          have hle := (hsc b hT).2 c hup
          have := ord c hc (sc b) haA x _ hxc hxa hxsc (hxsa b hT) h2
          linarith
      · have hgt' : (arc (sc b)).f (arc b).l < (arc c).f (arc b).l := by rw [haf]; exact hgt
        obtain ⟨y, hy1, hy2, hy3⟩ := pb_exists_right
          (pb_cwa_Ici (hvalid _ haA).2 hal.le hal') (pb_cwa_Ici (hvalid c hc).2 hcl hcu) hgt' hbx
        have := ord _ haA c hc y x ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hxa hxc hy3
        linarith
  -- an arc ending near `z b` cannot lie above `b` there (unless above the successor)
  have hLB : ∀ b ∈ A, (∃ j, Up b j) → ∀ c ∈ A, (arc c).l < z b 0 → z b 0 ≤ (arc c).r →
      (arc c).f (z b 0) < (arc (sc b)).f (z b 0) → ∀ y, (arc b).l < y → (arc c).l < y →
      y < z b 0 → (arc b).f y < (arc c).f y → False := by
    intro b hb hT c hc hcz hzc hlt y hby hcy hyz hbc
    obtain ⟨haA, -, hal, haf, hbl, hal'⟩ := basic b hb hT
    obtain ⟨hzV, hz1, hz2, hz3, hz4, hz5, hzmin⟩ := hz b ⟨hb, hT⟩
    obtain ⟨y', hy1, hy2, hy3⟩ := pb_exists_left (pb_cwa_Iic (hvalid c hc).2 hcz hzc)
      (pb_cwa_Iic (hvalid _ haA).2 (by linarith) hz3) hlt hyz
    have := ord b hb c hc y y' ⟨hby, by linarith⟩ ⟨hcy, by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ hbc
    exact hadj b hb hT c hc y' (by linarith) hy2 ⟨by linarith, by linarith⟩ this hy3
  have hLA : ∀ b ∈ A, (∃ j, Up b j) → ∀ c ∈ A, (arc c).l < z b 0 → z b 0 ≤ (arc c).r →
      (arc b).f (z b 0) < (arc c).f (z b 0) → ∀ y, (arc b).l < y → (arc c).l < y →
      y < z b 0 → (arc c).f y < (arc (sc b)).f y → False := by
    intro b hb hT c hc hcz hzc hlt y hby hcy hyz hca
    obtain ⟨haA, -, hal, haf, hbl, hal'⟩ := basic b hb hT
    obtain ⟨hzV, hz1, hz2, hz3, hz4, hz5, hzmin⟩ := hz b ⟨hb, hT⟩
    obtain ⟨y', hy1, hy2, hy3⟩ := pb_exists_left (pb_cwa_Iic (hvalid b hb).2 hz1 hz2)
      (pb_cwa_Iic (hvalid c hc).2 hcz hzc) hlt hyz
    have := ord c hc _ haA y y' ⟨hcy, by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hca
    exact hadj b hb hT c hc y' (by linarith) hy2 ⟨by linarith, by linarith⟩ hy3 this
  -- position of `z b`
  have hzA : ∀ b ∈ A, (∃ j, Up b j) → z b ≠ (arc (sc b)).right →
      z b 1 < (arc (sc b)).f (z b 0) := by
    intro b hb hT hne
    obtain ⟨haA, -, hal, haf, hbl, hal'⟩ := basic b hb hT
    obtain ⟨hzV, hz1, hz2, hz3, hz4, hz5, hzmin⟩ := hz b ⟨hb, hT⟩
    rcases lt_or_eq_of_le hz5 with h | h
    · exact h
    · exfalso
      rcases lt_or_eq_of_le hz3 with h' | h'
      · exact havoid _ haA _ hzV ⟨⟨by linarith, h'⟩, h⟩
      · apply hne
        apply pb_E_ext h'
        show z b 1 = (arc (sc b)).f (arc (sc b)).r
        rw [h, h']
  have hzB : ∀ b ∈ A, (∃ j, Up b j) → z b ≠ (arc b).right →
      (arc b).f (z b 0) < z b 1 := by
    intro b hb hT hne
    obtain ⟨hzV, hz1, hz2, hz3, hz4, hz5, hzmin⟩ := hz b ⟨hb, hT⟩
    rcases lt_or_eq_of_le hz4 with h | h
    · exact h
    · exfalso
      rcases lt_or_eq_of_le hz2 with h' | h'
      · exact havoid b hb _ hzV ⟨⟨hz1, h'⟩, h.symm⟩
      · apply hne
        apply pb_E_ext h'
        show z b 1 = (arc b).f (arc b).r
        rw [← h, h']
  have hzAB : ∀ b ∈ A, (∃ j, Up b j) → z b = (arc (sc b)).right → z b ≠ (arc b).right := by
    intro b hb hT h1 h2
    obtain ⟨haA, hne, -⟩ := basic b hb hT
    exact hne (hsimple _ haA b hb (hscleft b hT) (h1.symm.trans h2))
  -- counting
  have hcard := Finset.card_filter_add_card_filter_not (s := A) (fun b => ∃ j, Up b j)
  have hTc : (A.filter fun b => ∃ j, Up b j).card ≤ (V ×ˢ (Finset.univ : Finset Bool)).card := by
    apply Finset.card_le_card_of_injOn (fun b => (z b, decide (z b = (arc (sc b)).right)))
    · intro b hb
      obtain ⟨hbA, hT⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hb)
      exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨(hz b ⟨hbA, hT⟩).1, Finset.mem_univ _⟩)
    · intro b hb b' hb' heq
      obtain ⟨hbA, hT⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hb)
      obtain ⟨hbA', hT'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hb')
      simp only [Prod.mk.injEq] at heq
      obtain ⟨hzz, hdec⟩ := heq
      have hiff := decide_eq_decide.1 hdec
      obtain ⟨haA, -, hal, haf, hbl, hal'⟩ := basic b hbA hT
      obtain ⟨haA', -, hal2, haf2, hbl2, hal2'⟩ := basic b' hbA' hT'
      obtain ⟨hzV, hz1, hz2, hz3, hz4, hz5, -⟩ := hz b ⟨hbA, hT⟩
      obtain ⟨hzV', hz1', hz2', hz3', hz4', hz5', -⟩ := hz b' ⟨hbA', hT'⟩
      have e0 : z b' 0 = z b 0 := by rw [hzz]
      have e1 : z b' 1 = z b 1 := by rw [hzz]
      rw [e0, e1] at hz4' hz5'
      rw [e0] at hz1' hz2' hz3'
      by_cases hAr : z b = (arc (sc b)).right
      · have hAr' : z b' = (arc (sc b')).right := hiff.1 hAr
        have f0 : z b 0 = (arc (sc b)).r := congrArg (fun p : E => p 0) hAr
        have f1 : z b 1 = (arc (sc b)).f (arc (sc b)).r := congrArg (fun p : E => p 1) hAr
        have f0' : z b' 0 = (arc (sc b')).r := congrArg (fun p : E => p 0) hAr'
        have f1' : z b' 1 = (arc (sc b')).f (arc (sc b')).r := congrArg (fun p : E => p 1) hAr'
        rw [e0] at f0'
        rw [e1] at f1'
        have g1 : (arc (sc b)).f (z b 0) = z b 1 := by rw [f1, f0]
        have g1' : (arc (sc b')).f (z b 0) = z b 1 := by rw [f1', f0']
        have hB1 := hzB b hbA hT (hzAB b hbA hT hAr)
        have hB1' := hzB b' hbA' hT' (hzAB b' hbA' hT' hAr')
        rw [e0, e1] at hB1'
        have haa : sc b = sc b' := by
          by_contra hne
          have hyl : max (arc (sc b)).l (arc (sc b')).l < z b 0 := max_lt (by linarith) (by linarith)
          have hy1 : max (arc (sc b)).l (arc (sc b')).l < (max (arc (sc b)).l (arc (sc b')).l + z b 0) / 2 := by linarith
          have hy2 : (max (arc (sc b)).l (arc (sc b')).l + z b 0) / 2 < z b 0 := by linarith
          have ha1 := le_max_left (arc (sc b)).l (arc (sc b')).l
          have ha2 := le_max_right (arc (sc b)).l (arc (sc b')).l
          set y := (max (arc (sc b)).l (arc (sc b')).l + z b 0) / 2
          rcases sep _ haA _ haA' hne y ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            with h | h
          · refine hLA b' hbA' hT' (sc b) haA (by linarith) (by linarith) ?_ y (by linarith)
              (by linarith) (by linarith) h
            rw [e0]; linarith
          · exact hLA b hbA hT (sc b') haA' (by linarith) (by linarith) (by linarith) y
              (by linarith) (by linarith) (by linarith) h
        by_contra hne
        have hbb : (arc b').left = (arc b).left := by
          rw [← hscleft b' hT', ← hscleft b hT, haa]
        have hXb := hxsb b hbA
        have hXb' := hxs _ b' hbA' hbb
        rcases sep b hbA b' hbA' hne _ hXb hXb' with h | h
        · have hup : Up b b' := (hUp b b').2 ⟨hbA', hbb, h⟩
          have h1 := (hsc b hT).2 b' hup
          have h2 := hxsab b' hT'
          rw [hbb, ← haa] at h2
          linarith
        · have hup : Up b' b := (hUp b' b).2 ⟨hbA, hbb.symm, by rw [hbb]; exact h⟩
          have h1 := (hsc b' hT').2 b hup
          have h2 := hxsab b hT
          rw [hbb, ← haa] at h1
          linarith
      · have hAr' : z b' ≠ (arc (sc b')).right := fun h => hAr (hiff.2 h)
        have hA1 := hzA b hbA hT hAr
        have hA1' := hzA b' hbA' hT' hAr'
        rw [e0, e1] at hA1'
        by_contra hne
        have hyl : max (arc b).l (arc b').l < z b 0 := max_lt (by linarith) (by linarith)
        have hy1 : max (arc b).l (arc b').l < (max (arc b).l (arc b').l + z b 0) / 2 := by linarith
        have hy2 : (max (arc b).l (arc b').l + z b 0) / 2 < z b 0 := by linarith
        have ha1 := le_max_left (arc b).l (arc b').l
        have ha2 := le_max_right (arc b).l (arc b').l
        set y := (max (arc b).l (arc b').l + z b 0) / 2
        rcases sep b hbA b' hbA' hne y ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          with h | h
        · exact hLB b hbA hT b' hbA' (by linarith) (by linarith) (by linarith) y (by linarith)
            (by linarith) (by linarith) h
        · refine hLB b' hbA' hT' b hbA (by linarith) (by linarith) ?_ y (by linarith)
            (by linarith) (by linarith) h
          rw [e0]; linarith
  have hNc : (A.filter fun b => ¬ ∃ j, Up b j).card ≤ V.card := by
    apply Finset.card_le_card_of_injOn (fun b => (arc b).left)
    · intro b hb
      obtain ⟨hbA, -⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hb)
      exact Finset.mem_coe.2 (hend b hbA).1
    · intro b hb b' hb' heq
      obtain ⟨hbA, hT⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hb)
      obtain ⟨hbA', hT'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hb')
      have heq' : (arc b).left = (arc b').left := heq
      by_contra hne
      have hXb := hxsb b hbA
      have hXb' := hxs _ b' hbA' heq'.symm
      rcases sep b hbA b' hbA' hne _ hXb hXb' with h | h
      · exact hT ⟨b', (hUp b b').2 ⟨hbA', heq'.symm, h⟩⟩
      · exact hT' ⟨b, (hUp b' b).2 ⟨hbA, heq', by rw [← heq']; exact h⟩⟩
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool] at hTc
  omega

end ErdosPinnedDistances.Crossing

/-!
# Erdős #956 upper bound — P12: binomial subset averages

`∑_{T ⊆ S ⊆ V} p^{|S|} (1-p)^{|V|-|S|} = p^{|T|}` (`Finset.prod_add`).
-/

namespace ErdosPinnedDistances.Crossing

theorem sum_weight_subset {α : Type*} [DecidableEq α] (V T : Finset α) (hT : T ⊆ V) (p : ℝ) :
    ∑ S ∈ V.powerset, (if T ⊆ S then p ^ S.card * (1 - p) ^ (V.card - S.card) else 0) =
      p ^ T.card := by
  rw [← Finset.sum_filter]
  have hre : ∑ S ∈ V.powerset.filter (fun S => T ⊆ S), p ^ S.card * (1 - p) ^ (V.card - S.card)
      = ∑ U ∈ (V \ T).powerset,
          p ^ (T ∪ U).card * (1 - p) ^ (V.card - (T ∪ U).card) := by
    symm
    apply Finset.sum_nbij' (fun U => T ∪ U) (fun S => S \ T)
    · intro U hU
      simp only [Finset.mem_filter, Finset.mem_powerset] at hU ⊢
      exact ⟨Finset.union_subset hT (hU.trans Finset.sdiff_subset), Finset.subset_union_left⟩
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
      exact Finset.sdiff_subset_sdiff hS.1 le_rfl
    · intro U hU
      simp only [Finset.mem_powerset] at hU
      have hd : Disjoint T U := by
        rw [Finset.disjoint_iff_ne]
        intro a ha b hb hab
        subst hab
        have := hU hb
        simp [Finset.mem_sdiff] at this
        exact this.2 ha
      rw [Finset.union_sdiff_left, Finset.sdiff_eq_self_of_disjoint hd.symm]
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powerset] at hS
      exact Finset.union_sdiff_of_subset hS.2
    · intro U hU
      rfl
  rw [hre]
  have key : ∀ U ∈ (V \ T).powerset,
      p ^ (T ∪ U).card * (1 - p) ^ (V.card - (T ∪ U).card)
        = p ^ T.card * (p ^ U.card * (1 - p) ^ ((V \ T).card - U.card)) := by
    intro U hU
    rw [Finset.mem_powerset] at hU
    have hd : Disjoint T U := by
      rw [Finset.disjoint_iff_ne]
      intro a ha b hb hab
      subst hab
      have := hU hb
      simp [Finset.mem_sdiff] at this
      exact this.2 ha
    rw [Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset hT, pow_add]
    have : V.card - (T.card + U.card) = V.card - T.card - U.card := by omega
    rw [this]; ring
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, Finset.sum_pow_mul_eq_add_pow]
  simp

end ErdosPinnedDistances.Crossing

/-!
# Erdős #956 upper bound — P13: the crossing lemma

Székely's amplification: for every `S ⊆ V`, deleting one edge per crossing pair of the induced drawing and applying P11 gives `e_S ≤ 4|S| + cr_S/2`; averaging with weights `p^{|S|}(1-p)^{v-|S|}` gives `p²e ≤ 4pv + (p⁴·#crossDisj + p³·#crossAdj)/2`, and with `#crossAdj ≤ 4e`, `p ≤ 1/4` this yields the bound.
-/

namespace ErdosPinnedDistances.Crossing

lemma Arc.crosses_symm {a b : Arc} (h : a.Crosses b) : b.Crosses a := by
  obtain ⟨x, h1, h2, h3⟩ := h
  exact ⟨x, h2, h1, h3.symm⟩

lemma Arc.left_zero' (a : Arc) : a.left 0 = a.l := by simp [Arc.left]

lemma Arc.right_zero' (a : Arc) : a.right 0 = a.r := by simp [Arc.right]

lemma Arc.left_ne_right' {a : Arc} (ha : a.Valid) : a.left ≠ a.right := by
  intro h
  have h0 : a.left 0 = a.right 0 := by rw [h]
  rw [Arc.left_zero', Arc.right_zero'] at h0
  exact absurd h0 (ne_of_lt ha.1)

/-- Deleting one arc per crossing pair: `|B| ≤ 4|W| + cr(B)/2` (cr counts ordered pairs). -/
lemma crossing_amplify {ι : Type*} (W : Finset E) (arc : ι → Arc) (B : Finset ι)
    (hvalid : ∀ i ∈ B, (arc i).Valid)
    (hend : ∀ i ∈ B, (arc i).left ∈ W ∧ (arc i).right ∈ W)
    (havoid : ∀ i ∈ B, ∀ z ∈ W, (arc i).Avoids z)
    (hsimple : ∀ i ∈ B, ∀ j ∈ B, (arc i).left = (arc j).left →
      (arc i).right = (arc j).right → i = j) :
    (B.card : ℝ) ≤ 4 * W.card + (crossAll B arc).card / 2 := by
  classical
  induction B using Finset.strongInduction with
  | H B ih =>
  by_cases hnc : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → ¬ (arc i).Crosses (arc j)
  · have h := planar_bound W B arc hvalid hend havoid hsimple hnc
    have h' : (B.card : ℝ) ≤ 4 * W.card := by exact_mod_cast h
    have : (0:ℝ) ≤ (crossAll B arc).card / 2 := by positivity
    linarith
  · push Not at hnc
    obtain ⟨i, hi, j, hj, hij, hcr⟩ := hnc
    have hsub : B.erase i ⊂ B := Finset.erase_ssubset hi
    have hmem : ∀ k ∈ B.erase i, k ∈ B := fun k hk => Finset.mem_of_mem_erase hk
    have ih' := ih (B.erase i) hsub (fun k hk => hvalid k (hmem k hk))
      (fun k hk => hend k (hmem k hk))
      (fun k hk => havoid k (hmem k hk))
      (fun k hk l hl => hsimple k (hmem k hk) l (hmem l hl))
    have hcard : (B.erase i).card + 1 = B.card := Finset.card_erase_add_one hi
    have hcross : (crossAll (B.erase i) arc).card + 2 ≤ (crossAll B arc).card := by
      have hdisj : Disjoint (crossAll (B.erase i) arc) {(i, j), (j, i)} := by
        rw [Finset.disjoint_left]
        intro q hq hq2
        simp only [crossAll, Finset.mem_filter, Finset.mem_product] at hq
        rcases Finset.mem_insert.1 hq2 with h | h
        · subst h; exact (Finset.notMem_erase i B) hq.1.1
        · have h' := Finset.mem_singleton.1 h
          subst h'
          exact (Finset.notMem_erase i B) hq.1.2
      have hpair : ({(i, j), (j, i)} : Finset (ι × ι)).card = 2 := by
        apply Finset.card_pair
        intro h; exact hij (Prod.mk.inj h).1
      have hsubset : crossAll (B.erase i) arc ∪ {(i, j), (j, i)} ⊆ crossAll B arc := by
        intro q hq
        simp only [crossAll, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
          Finset.mem_insert, Finset.mem_singleton] at hq ⊢
        rcases hq with ⟨⟨h1, h2⟩, h3, h4⟩ | rfl | rfl
        · exact ⟨⟨hmem _ h1, hmem _ h2⟩, h3, h4⟩
        · exact ⟨⟨hi, hj⟩, hij, hcr⟩
        · exact ⟨⟨hj, hi⟩, hij.symm, Arc.crosses_symm hcr⟩
      have := Finset.card_le_card hsubset
      rw [Finset.card_union_of_disjoint hdisj, hpair] at this
      exact this
    have hcr' : ((crossAll (B.erase i) arc).card : ℝ) + 2 ≤ (crossAll B arc).card := by
      exact_mod_cast hcross
    have hc' : ((B.erase i).card : ℝ) + 1 = B.card := by exact_mod_cast hcard
    linarith

/-- Binomial averaging of a filtered count. -/
lemma weighted_filter_card {α : Type*} [DecidableEq E] (V : Finset E) (p : ℝ) (s : Finset α)
    (F : α → Finset E) (hF : ∀ a ∈ s, F a ⊆ V) :
    ∑ S ∈ V.powerset, p ^ S.card * (1 - p) ^ (V.card - S.card) *
        ((s.filter (fun a => F a ⊆ S)).card : ℝ) = ∑ a ∈ s, p ^ (F a).card := by
  calc ∑ S ∈ V.powerset, p ^ S.card * (1 - p) ^ (V.card - S.card) *
        ((s.filter (fun a => F a ⊆ S)).card : ℝ)
      = ∑ S ∈ V.powerset, ∑ a ∈ s,
          (if F a ⊆ S then p ^ S.card * (1 - p) ^ (V.card - S.card) else 0) := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.natCast_card_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> simp
    _ = ∑ a ∈ s, ∑ S ∈ V.powerset,
          (if F a ⊆ S then p ^ S.card * (1 - p) ^ (V.card - S.card) else 0) :=
        Finset.sum_comm
    _ = ∑ a ∈ s, p ^ (F a).card :=
        Finset.sum_congr rfl fun a ha => sum_weight_subset V (F a) (hF a ha) p

theorem crossing_lemma {ι : Type*} (V : Finset E) (A : Finset ι) (arc : ι → Arc)
    (hvalid : ∀ i ∈ A, (arc i).Valid)
    (hend : ∀ i ∈ A, (arc i).left ∈ V ∧ (arc i).right ∈ V)
    (havoid : ∀ i ∈ A, ∀ z ∈ V, (arc i).Avoids z)
    (hsimple : ∀ i ∈ A, ∀ j ∈ A, (arc i).left = (arc j).left →
      (arc i).right = (arc j).right → i = j)
    (hadj : (crossAdj A arc).card ≤ 4 * A.card) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 4) :
    (A.card : ℝ) ≤ 8 * V.card / p + p ^ 2 * (crossDisj A arc).card := by
  classical
  have hp1 : p ≤ 1 := by linarith
  set w : Finset E → ℝ := fun S => p ^ S.card * (1 - p) ^ (V.card - S.card) with hw_def
  have hw : ∀ S, 0 ≤ w S := fun S =>
    mul_nonneg (pow_nonneg hp0.le _) (pow_nonneg (by linarith) _)
  set T : ι → Finset E := fun i => {(arc i).left, (arc i).right} with hT_def
  set U : ι × ι → Finset E := fun q =>
    insert (arc q.1).left (insert (arc q.1).right {(arc q.2).left, (arc q.2).right}) with hU_def
  set AS : Finset E → Finset ι := fun S => A.filter (fun i => T i ⊆ S) with hAS_def
  -- per-subset bound
  have hS : ∀ S ∈ V.powerset,
      ((AS S).card : ℝ) ≤ 4 * S.card + (crossAll (AS S) arc).card / 2 := by
    intro S hS
    rw [Finset.mem_powerset] at hS
    have hmem : ∀ i ∈ AS S, i ∈ A ∧ T i ⊆ S := fun i hi => Finset.mem_filter.1 hi
    apply crossing_amplify S arc (AS S)
    · intro i hi; exact hvalid i (hmem i hi).1
    · intro i hi
      have h := (hmem i hi).2
      exact ⟨h (by simp [T]), h (by simp [T])⟩
    · intro i hi z hz; exact havoid i (hmem i hi).1 z (hS hz)
    · intro i hi j hj; exact hsimple i (hmem i hi).1 j (hmem j hj).1
  have hsum : ∑ S ∈ V.powerset, w S * (AS S).card ≤
      ∑ S ∈ V.powerset, w S * (4 * S.card + (crossAll (AS S) arc).card / 2) :=
    Finset.sum_le_sum fun S hS' => mul_le_mul_of_nonneg_left (hS S hS') (hw S)
  have hexp : ∑ S ∈ V.powerset, w S * (4 * S.card + (crossAll (AS S) arc).card / 2) =
      4 * ∑ S ∈ V.powerset, w S * S.card +
        (∑ S ∈ V.powerset, w S * (crossAll (AS S) arc).card) / 2 := by
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    ring
  -- left side
  have hL : ∑ S ∈ V.powerset, w S * (AS S).card = A.card * p ^ 2 := by
    have := weighted_filter_card V p A T (fun i hi => by
      intro x hx
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (hend i hi).1
      · exact (hend i hi).2)
    rw [this]
    rw [Finset.sum_congr rfl (g := fun _ => p ^ 2)]
    · simp
    · intro i hi
      simp only [T]
      rw [Finset.card_pair (Arc.left_ne_right' (hvalid i hi))]
  -- vertex term
  have hV : ∑ S ∈ V.powerset, w S * S.card = V.card * p := by
    have := weighted_filter_card V p V (fun z => {z}) (fun z hz => by simpa using hz)
    have hc : ∀ S ∈ V.powerset, (V.filter (fun z => ({z} : Finset E) ⊆ S)).card = S.card := by
      intro S hS
      rw [Finset.mem_powerset] at hS
      congr 1
      ext z
      simp only [Finset.mem_filter, Finset.singleton_subset_iff]
      exact ⟨fun h => h.2, fun h => ⟨hS h, h⟩⟩
    rw [Finset.sum_congr rfl (fun S hS => by rw [hc S hS])] at this
    rw [this]
    simp
  -- crossing term
  have hUV : ∀ q ∈ crossAll A arc, U q ⊆ V := by
    intro q hq
    simp only [crossAll, Finset.mem_filter, Finset.mem_product] at hq
    intro x hx
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact (hend _ hq.1.1).1
    · exact (hend _ hq.1.1).2
    · exact (hend _ hq.1.2).1
    · exact (hend _ hq.1.2).2
  have hC1 : ∀ S ∈ V.powerset, ((crossAll (AS S) arc).card : ℝ) ≤
      ((crossAll A arc).filter (fun q => U q ⊆ S)).card := by
    intro S _
    have hsub : crossAll (AS S) arc ⊆ (crossAll A arc).filter (fun q => U q ⊆ S) := by
      intro q hq
      simp only [crossAll, AS, Finset.mem_filter, Finset.mem_product] at hq ⊢
      obtain ⟨⟨⟨h1, h1'⟩, ⟨h2, h2'⟩⟩, h3, h4⟩ := hq
      refine ⟨⟨⟨h1, h2⟩, h3, h4⟩, ?_⟩
      intro x hx
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact h1' (by simp [T])
      · exact h1' (by simp [T])
      · exact h2' (by simp [T])
      · exact h2' (by simp [T])
    exact_mod_cast Finset.card_le_card hsub
  have hC : ∑ S ∈ V.powerset, w S * (crossAll (AS S) arc).card ≤
      ∑ q ∈ crossAll A arc, p ^ (U q).card := by
    rw [← weighted_filter_card V p (crossAll A arc) U hUV]
    exact Finset.sum_le_sum fun S hS' => mul_le_mul_of_nonneg_left (hC1 S hS') (hw S)
  -- cardinalities of `U`
  have hU3 : ∀ q ∈ crossAll A arc, 3 ≤ (U q).card := by
    intro q hq
    simp only [crossAll, Finset.mem_filter, Finset.mem_product] at hq
    obtain ⟨⟨h1, h2⟩, h3, _⟩ := hq
    set a := arc q.1
    set b := arc q.2
    have ha := hvalid _ h1
    have hb := hvalid _ h2
    have hab : a.left ≠ a.right := Arc.left_ne_right' ha
    have hbb : b.left ≠ b.right := Arc.left_ne_right' hb
    have hex : ∃ x, (x = b.left ∨ x = b.right) ∧ x ≠ a.left ∧ x ≠ a.right := by
      by_cases hl : b.left = a.left ∨ b.left = a.right
      · by_cases hr : b.right = a.left ∨ b.right = a.right
        · exfalso
          rcases hl with hl | hl <;> rcases hr with hr | hr
          · exact hbb (hl.trans hr.symm)
          · exact h3 (hsimple _ h1 _ h2 hl.symm hr.symm)
          · have e1 : b.left 0 = a.right 0 := by rw [hl]
            have e2 : b.right 0 = a.left 0 := by rw [hr]
            rw [Arc.left_zero', Arc.right_zero'] at e1 e2
            linarith [ha.1, hb.1]
          · exact hbb (hl.trans hr.symm)
        · push Not at hr
          exact ⟨b.right, Or.inr rfl, hr.1, hr.2⟩
      · push Not at hl
        exact ⟨b.left, Or.inl rfl, hl.1, hl.2⟩
    obtain ⟨x, hx, hxa, hxb⟩ := hex
    have hsubU : ({x, a.left, a.right} : Finset E) ⊆ U q := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      simp only [U, Finset.mem_insert, Finset.mem_singleton]
      rcases hy with rfl | rfl | rfl
      · rcases hx with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    have h3c : ({x, a.left, a.right} : Finset E).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hab]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hxa, hxb⟩
    rw [← h3c]
    exact Finset.card_le_card hsubU
  have hU4 : ∀ q ∈ crossAll A arc, ¬ (arc q.1).ShareEnd (arc q.2) → 4 ≤ (U q).card := by
    intro q hq hns
    simp only [crossAll, Finset.mem_filter, Finset.mem_product] at hq
    obtain ⟨⟨h1, h2⟩, _, _⟩ := hq
    simp only [Arc.ShareEnd, not_or] at hns
    obtain ⟨n1, n2, n3, n4⟩ := hns
    have hab : (arc q.1).left ≠ (arc q.1).right := Arc.left_ne_right' (hvalid _ h1)
    have hbb : (arc q.2).left ≠ (arc q.2).right := Arc.left_ne_right' (hvalid _ h2)
    simp only [U]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hbb]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨n3, n4⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hab, n1, n2⟩
  have hsplit : ∑ q ∈ crossAll A arc, p ^ (U q).card ≤
      p ^ 3 * (crossAdj A arc).card + p ^ 4 * (crossDisj A arc).card := by
    rw [← Finset.sum_filter_add_sum_filter_not (crossAll A arc)
      (fun q => (arc q.1).ShareEnd (arc q.2))]
    have e1 : (crossAll A arc).filter (fun q => (arc q.1).ShareEnd (arc q.2)) =
        crossAdj A arc := by
      unfold crossAdj; congr 1
    have e2 : (crossAll A arc).filter (fun q => ¬ (arc q.1).ShareEnd (arc q.2)) =
        crossDisj A arc := by
      unfold crossDisj; congr 1
    rw [e1, e2]
    gcongr
    · calc ∑ q ∈ crossAdj A arc, p ^ (U q).card ≤ ∑ q ∈ crossAdj A arc, p ^ 3 := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hq' : q ∈ crossAll A arc := by
              rw [← e1] at hq; exact (Finset.mem_filter.1 hq).1
            exact pow_le_pow_of_le_one hp0.le hp1 (hU3 q hq')
        _ = p ^ 3 * (crossAdj A arc).card := by simp [mul_comm]
    · calc ∑ q ∈ crossDisj A arc, p ^ (U q).card ≤ ∑ q ∈ crossDisj A arc, p ^ 4 := by
            refine Finset.sum_le_sum fun q hq => ?_
            rw [← e2] at hq
            obtain ⟨hq', hns⟩ := Finset.mem_filter.1 hq
            exact pow_le_pow_of_le_one hp0.le hp1 (hU4 q hq' hns)
        _ = p ^ 4 * (crossDisj A arc).card := by simp [mul_comm]
  -- final arithmetic
  have hadj' : ((crossAdj A arc).card : ℝ) ≤ 4 * A.card := by exact_mod_cast hadj
  set e : ℝ := (A.card : ℝ) with he
  set v : ℝ := (V.card : ℝ) with hv
  set Dj : ℝ := ((crossDisj A arc).card : ℝ) with hDj
  set Ad : ℝ := ((crossAdj A arc).card : ℝ) with hAd
  have hmain : e * p ^ 2 ≤ 4 * (v * p) + (p ^ 3 * Ad + p ^ 4 * Dj) / 2 := by
    have := hsum
    rw [hexp, hL, hV] at this
    linarith
  have he0 : 0 ≤ e := by positivity
  have hp3 : p ^ 3 * Ad ≤ p ^ 3 * (4 * e) :=
    mul_le_mul_of_nonneg_left hadj' (pow_nonneg hp0.le 3)
  have h2 : 2 * p ^ 3 * e ≤ p ^ 2 * e / 2 := by
    have : 0 ≤ p ^ 2 * e := by positivity
    nlinarith
  have key : p ^ 2 * e ≤ p ^ 2 * (8 * v / p + p ^ 2 * Dj) := by
    have hq : p ^ 2 * (8 * v / p) = 8 * p * v := by field_simp
    rw [mul_add, hq]
    nlinarith
  exact le_of_mul_le_mul_left key (by positivity)

end ErdosPinnedDistances.Crossing

/-

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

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

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceIncidenceLineDrawing.lean` -/

/-! Consecutive-site drawing for the incidence graph of ordinary nonvertical lines. -/

namespace ErdosPinnedDistances.LineDrawing
open _root_.Finset Crossing
noncomputable section
open Classical

abbrev Line := ℝ × ℝ
abbrev Edge := Σ _ : Line, ℝ

def value (l : Line) (x : ℝ) := l.1*x+l.2

def coordinates (P : Finset E) (l : Line) :=
  (P.filter fun z => z 1 = value l (z 0)).image fun z => z 0

private theorem point_eq {z : E} {l : Line} (h : z 1 = value l (z 0)) : pt2 (z 0) (value l (z 0)) = z :=
  PiLp.ext (by intro i; fin_cases i; exact rfl; exact h.symm)

theorem mem_coordinates {P : Finset E} {l : Line} {u : ℝ} :
    u ∈ coordinates P l ↔ pt2 u (value l u) ∈ P := by
  constructor
  · intro h; obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    rw [point_eq (mem_filter.mp hz).2]; exact (mem_filter.mp hz).1
  · intro h; exact mem_image.mpr ⟨_,mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem coordinates_card (P : Finset E) (l : Line) :
    (coordinates P l).card = (P.filter fun z => z 1 = value l (z 0)).card := by
  apply card_image_iff.mpr; intro z hz w hw h
  rw [← point_eq (mem_filter.mp hz).2,← point_eq (mem_filter.mp hw).2]
  change z 0 = w 0 at h; rw [h]

def rightOf (S : Finset ℝ) (u : ℝ) := S.filter (u < ·)
def eligible (S : Finset ℝ) := S.filter fun u => (rightOf S u).Nonempty
def successor (S : Finset ℝ) (u : ℝ) := if h : (rightOf S u).Nonempty then (rightOf S u).min' h else u
private theorem next_mem {S : Finset ℝ} {u : ℝ} (h : (rightOf S u).Nonempty) :
    successor S u ∈ S ∧ u < successor S u := by
  simpa only [successor,dite_eq_left h] using mem_filter.mp ((rightOf S u).min'_mem h)
private theorem next_le {S : Finset ℝ} {u v : ℝ} (hv : v ∈ S) (huv : u<v) : successor S u ≤ v := by
  have hv' : v ∈ rightOf S u := mem_filter.mpr ⟨hv,huv⟩
  simp only [successor,dite_eq_left (show (rightOf S u).Nonempty from ⟨v,hv'⟩)]
  exact min'_le _ _ hv'

private theorem card_le_eligible (S : Finset ℝ) : S.card ≤ (eligible S).card + 1 := by
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  · have hs : S ⊆ insert (S.max' h) (eligible S) := by
      intro u hu
      rcases (S.le_max' _ hu).eq_or_lt with he | hl
      · exact mem_insert.mpr (Or.inl he)
      · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hu,S.max' h,mem_filter.mpr ⟨S.max'_mem _,hl⟩⟩))
    exact (card_le_card hs).trans (card_insert_le ..)

def edges (P : Finset E) (L : Finset Line) : Finset Edge := L.sigma fun l => eligible (coordinates P l)

def arc (P : Finset E) (e : Edge) : Arc := ⟨e.2,successor (coordinates P e.1) e.2,value e.1⟩

theorem count_edges (P : Finset E) (L : Finset Line) :
    ∑ l ∈ L, (coordinates P l).card ≤ (edges P L).card + L.card := by
  calc
    _ ≤ ∑ l ∈ L, ((eligible (coordinates P l)).card+1) := sum_le_sum fun l _ => card_le_eligible _
    _ = _ := by simp [edges,card_sigma,sum_add_distrib]

private theorem edge_data {P : Finset E} {L : Finset Line} {e : Edge} (he : e ∈ edges P L) :
    e.1 ∈ L ∧ e.2 ∈ coordinates P e.1 ∧ successor (coordinates P e.1) e.2 ∈ coordinates P e.1 ∧
      e.2 < successor (coordinates P e.1) e.2 := by
  obtain ⟨h,h'⟩ := mem_sigma.mp he
  exact ⟨h,(mem_filter.mp h').1,next_mem (mem_filter.mp h').2⟩

private theorem line_unique {l m : Line} {x y : ℝ} (hx : value l x = value m x) (hy : value l y = value m y)
    (hxy : x ≠ y) : l = m := by
  unfold value at hx hy
  have H : (l.1-m.1)*(x-y) = 0 := by linear_combination hx-hy
  have hs := sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_right (sub_ne_zero.mpr hxy))
  exact Prod.ext hs (by rw [hs] at hx; linarith)

/-- Two open consecutive intervals on a fixed line can meet only if their edges agree. -/
private theorem edge_unique {P : Finset E} {L : Finset Line} {a b : Edge}
    (ha : a ∈ edges P L) (hb : b ∈ edges P L) (hl : a.1=b.1) {u : ℝ}
    (hu : u ∈ Set.Ioo (arc P a).l (arc P a).r) (hv : u ∈ Set.Ioo (arc P b).l (arc P b).r) : a=b := by
  obtain ⟨l,x⟩ := a; obtain ⟨m,y⟩ := b; dsimp at hl; subst m
  change x<u ∧ u<successor (coordinates P l) x at hu
  change y<u ∧ u<successor (coordinates P l) y at hv
  rcases lt_trichotomy x y with h | h | h
  · exact False.elim ((hv.1.trans hu.2).not_ge (next_le (edge_data hb).2.1 h))
  · subst y; rfl
  · exact False.elim ((hu.1.trans hv.2).not_ge (next_le (edge_data ha).2.1 h))

private theorem different_lines {P : Finset E} {L : Finset Line} {a b : Edge}
    (ha : a ∈ edges P L) (hb : b ∈ edges P L) (hne : a ≠ b) (h : (arc P a).Crosses (arc P b)) : a.1 ≠ b.1 := by
  obtain ⟨u,hu,hv,_⟩ := h; exact fun hl => hne (edge_unique ha hb hl hu hv)

private theorem no_adjacent_crossing (P : Finset E) (L : Finset Line) : crossAdj (edges P L) (arc P) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr; intro ab hab
  obtain ⟨hA,hs⟩ := mem_filter.mp hab
  simp only [crossAll,mem_filter] at hA
  obtain ⟨ha,hne,h⟩ := hA
  obtain ⟨u,hu,hv,he⟩ := h
  have hl := different_lines (mem_product.mp ha).1 (mem_product.mp ha).2 hne ⟨u,hu,hv,he⟩
  rcases hs with h | h | h | h
  all_goals
    have hx := congrArg (fun z : E => z 0) h
    have hy := congrArg (fun z : E => z 1) h
    simp only [Arc.left,Arc.right,pt2_zero,pt2_one] at hx hy
    rw [← hx] at hy
    exact hl (line_unique he hy (by first | exact hu.1.ne' | exact hu.2.ne))

private theorem crossings_bound (P : Finset E) (L : Finset Line) :
    (crossDisj (edges P L) (arc P)).card ≤ L.card^2 := by
  let A := edges P L
  let X := crossAll A (arc P)
  have get {ab : Edge × Edge} (h : ab ∈ X) : ab.1 ∈ A ∧ ab.2 ∈ A ∧ ab.1 ≠ ab.2 ∧ (arc P ab.1).Crosses (arc P ab.2) := by
    simp only [X,crossAll,mem_filter] at h
    obtain ⟨hm,hn,hc⟩ := h; exact ⟨(mem_product.mp hm).1,(mem_product.mp hm).2,hn,hc⟩
  calc
    _ ≤ X.card := card_le_card (filter_subset ..)
    _ ≤ (L ×ˢ L).card := by
      apply card_le_card_of_injOn (fun ab : Edge × Edge => (ab.1.1,ab.2.1))
      · intro ab h; exact mem_product.mpr ⟨(edge_data (get h).1).1,(edge_data (get h).2.1).1⟩
      · intro ab h cd h' he
        obtain ⟨ha,hb,hne,hc⟩ := get h
        obtain ⟨hd,hf,_,hc'⟩ := get h'
        obtain ⟨u,hu,hv,he₁⟩ := hc; obtain ⟨v,hu',hv',he₂⟩ := hc'
        have h₁ : ab.1.1 = cd.1.1 := congrArg Prod.fst he
        have h₂ : ab.2.1 = cd.2.1 := congrArg Prod.snd he
        change value cd.1.1 v = value cd.2.1 v at he₂
        rw [← h₁,← h₂] at he₂
        have huv : u=v := by
          by_contra hn
          exact different_lines ha hb hne ⟨u,hu,hv,he₁⟩ (line_unique he₁ he₂ hn)
        subst v
        exact Prod.ext (edge_unique ha hd h₁ hu hu') (edge_unique hb hf h₂ hv hv')
    _ = _ := by simp [pow_two]

/-- Crossing-lemma estimate with a free sampling probability. -/
theorem line_edges_bound (P : Finset E) (L : Finset Line) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1/4) :
    ((edges P L).card : ℝ) ≤ 8*P.card/p + p^2*(L.card:ℝ)^2 := by
  let A := edges P L
  apply (crossing_lemma P A (arc P) ?_ ?_ ?_ ?_ ?_ hp hp').trans
  · gcongr; exact_mod_cast crossings_bound P L
  · intro a ha; exact ⟨(edge_data ha).2.2.2,by unfold arc value; fun_prop⟩
  · intro a ha; exact ⟨mem_coordinates.mp (edge_data ha).2.1,mem_coordinates.mp (edge_data ha).2.2.1⟩
  · intro a ha z hz h
    obtain ⟨⟨h₁,h₂⟩,he⟩ := h
    have hz' : z 0 ∈ coordinates P a.1 := mem_coordinates.mpr ((point_eq he).symm ▸ hz)
    exact h₂.not_ge (next_le hz' h₁)
  · intro a ha b _ h₁ h₂
    have h₀ := congrArg (fun z : E => z 0) h₁
    have h₃ := congrArg (fun z : E => z 1) h₁
    have h₄ := congrArg (fun z : E => z 0) h₂
    have h₅ := congrArg (fun z : E => z 1) h₂
    simp only [Arc.left,Arc.right,pt2_zero,pt2_one] at h₀ h₃ h₄ h₅
    rw [← h₀] at h₃; rw [← h₄] at h₅
    have H := line_unique h₃ h₅ (edge_data ha).2.2.2.ne
    obtain ⟨l,x⟩ := a; obtain ⟨m,y⟩ := b
    change l=m at H; subst m; change x=y at h₀; subst y; rfl
  · rw [show crossAdj A (arc P) = ∅ from no_adjacent_crossing P L]; simp

end
end ErdosPinnedDistances.LineDrawing

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceGeometry.lean` -/

/-! Carrier lines in the arbitrary-collinearity proof and the circle obstruction in the
general-position proof. -/

namespace ErdosPinnedDistances
open _root_.Finset AffineSubspace EuclideanGeometry
noncomputable section
open Classical

private theorem three_on_circle {a b c : Plane} (h : ¬Collinear ℝ ({a,b,c} : Set Plane)) :
    ∃ o : Plane, dist o a = dist o b ∧ dist o a = dist o c := by
  let T : Affine.Simplex ℝ Plane 2 := ⟨![a,b,c], affineIndependent_iff_not_collinear_set.mpr h⟩
  have h0 : dist T.circumcenter a = T.circumradius := T.dist_circumcenter_eq_circumradius' 0
  have h1 : dist T.circumcenter b = T.circumradius := T.dist_circumcenter_eq_circumradius' 1
  have h2 : dist T.circumcenter c = T.circumradius := T.dist_circumcenter_eq_circumradius' 2
  exact ⟨_, h0.trans h1.symm, h0.trans h2.symm⟩

/-- Four distinct endpoints reflected in a common axis share a carrier line when no four
sites are cocircular. The circumcenter of any noncollinear triple would serve all four. -/
theorem reflected_pairs_collinear {P : Finset Plane} (h : NoFourCocircular P)
    {a b c d : Plane} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (axis : perpBisector a b = perpBisector c d) : Collinear ℝ ({a,b,c,d} : Set Plane) := by
  have h4 (o : Plane) (h₁ : dist o a = dist o b) (h₂ : dist o a = dist o c)
      (h₃ : dist o c = dist o d) : False := by
    have hs : ({a,b,c,d} : Finset Plane) ⊆ P.filter (fun z => dist o z = dist o a) := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact mem_filter.mpr ⟨ha,rfl⟩
      · exact mem_filter.mpr ⟨hb,h₁.symm⟩
      · exact mem_filter.mpr ⟨hc,h₂.symm⟩
      · exact mem_filter.mpr ⟨hd,(h₂.trans h₃).symm⟩
    have hcard := (card_le_card hs).trans (h o (dist o a))
    simp [hab,hac,had,hbc,hbd,hcd] at hcard
  have same (o : Plane) (h₁ : dist o a = dist o b) : dist o c = dist o d := by
    apply mem_perpBisector_iff_dist_eq.mp
    rw [← axis]; exact mem_perpBisector_iff_dist_eq.mpr h₁
  have hc' : Collinear ℝ ({a,b,c} : Set Plane) := by
    by_contra hn
    obtain ⟨o,h₁,h₂⟩ := three_on_circle hn
    exact h4 o h₁ h₂ (same o h₁)
  have hd' : Collinear ℝ ({a,b,d} : Set Plane) := by
    by_contra hn
    obtain ⟨o,h₁,h₂⟩ := three_on_circle hn
    have h₃ := same o h₁
    exact h4 o h₁ (h₂.trans h₃.symm) h₃
  have h' := (hc'.collinear_insert_iff_of_ne (p₁ := d) (by simp : a ∈ _) (by simp : b ∈ _) hab)
  have e₃ : ({d,a,b} : Set Plane) = {a,b,d} := by ext z; simp; tauto
  have e₄ : ({d,a,b,c} : Set Plane) = {a,b,c,d} := by ext z; simp; tauto
  rw [e₃,e₄] at h'
  exact h'.mpr hd'

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceIncidenceMultiplicity.lean` -/

/-! Reflected-pair multiplicities on the carriers and axes used in Appendices B and C. -/

namespace ErdosPinnedDistances
open _root_.Finset AffineSubspace EuclideanGeometry
noncomputable section
open Classical

private theorem axis_direction (a b : Plane) :
    (perpBisector a b).direction = (line[ℝ,a,b].direction)ᗮ := by
  rw [direction_perpBisector,direction_affineSpan,vectorSpan_pair_rev]

/-- Every pair reflected in one axis has the same carrier in a no-four-cocircular set. -/
theorem same_carrier_of_axis {P : Finset Plane} (hP : NoFourCocircular P)
    {a b c d : Plane} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P)
    (hab : a ≠ b) (hcd : c ≠ d) (haxis : perpBisector a b = perpBisector c d) :
    line[ℝ,a,b] = line[ℝ,c,d] := by
  have eqDir : line[ℝ,a,b].direction = line[ℝ,c,d].direction := by
    have h := congrArg AffineSubspace.direction haxis
    simp only [axis_direction] at h
    simpa using congrArg (fun S : Submodule ℝ Plane => Sᗮ) h
  have common {z : Plane} (hz : z ∈ ({a,b} : Set Plane)) (hz' : z ∈ ({c,d} : Set Plane)) :=
    (eq_iff_direction_eq_of_mem (subset_affineSpan ℝ _ hz) (subset_affineSpan ℝ _ hz')).mpr eqDir
  by_cases hac : a = c
  · exact common (z := a) (by simp) (by simp [hac])
  by_cases had : a = d
  · exact common (z := a) (by simp) (by simp [had])
  by_cases hbc : b = c
  · exact common (z := b) (by simp) (by simp [hbc])
  by_cases hbd : b = d
  · exact common (z := b) (by simp) (by simp [hbd])
  have h := reflected_pairs_collinear hP ha hb hc hd hab hac had hbc hbd hcd haxis
  exact (h.affineSpan_eq_of_ne (by simp : a ∈ _) (by simp : b ∈ _) hab).trans
    (h.affineSpan_eq_of_ne (by simp : c ∈ _) (by simp : d ∈ _) hcd).symm

/-- At any fixed pin, distinct parallel carriers cannot both contain reflected pairs. -/
theorem same_carrier_of_parallel_reflected {P : Finset Plane} (hP : NoFourCocircular P)
    {a b c d x : Plane} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P)
    (hab : a ≠ b) (hcd : c ≠ d) (hdir : line[ℝ,a,b].direction = line[ℝ,c,d].direction)
    (hx : dist x a = dist x b) (hx' : dist x c = dist x d) : line[ℝ,a,b] = line[ℝ,c,d] := by
  apply same_carrier_of_axis hP ha hb hc hd hab hcd
  apply (eq_iff_direction_eq_of_mem (mem_perpBisector_iff_dist_eq.mpr hx) (mem_perpBisector_iff_dist_eq.mpr hx')).mpr
  rw [axis_direction,axis_direction,hdir]

/-- Ordered pairs of distinct base sites reflected in one fixed axis. -/
def axisPairs (S : Finset Plane) (L : AffineSubspace ℝ Plane) :=
  S.offDiag.filter fun ab => perpBisector ab.1 ab.2 = L

private theorem unique_partner {a b c : Plane} (h : perpBisector a b = perpBisector a c) : b = c := by
  let mirror (L : AffineSubspace ℝ Plane) : Plane := if _ : Nonempty L then reflection L a else a
  have hm (z : Plane) : mirror (perpBisector a z) = z := by
    have hn : Nonempty (perpBisector a z) := inferInstance
    unfold mirror; split
    · exact reflection_perpBisector_left a z
    · contradiction
  exact (hm b).symm.trans ((congrArg mirror h).trans (hm c))

/-- The first endpoint determines the second endpoint among all pairs with fixed axis. -/
theorem axisPairs_fst_inj (S : Finset Plane) (L : AffineSubspace ℝ Plane) :
    Set.InjOn Prod.fst (axisPairs S L : Set (Plane × Plane)) := by
  intro z hz w hw he
  rcases z with ⟨a,b⟩; rcases w with ⟨c,d⟩; dsimp at he; subst c
  exact Prod.ext rfl (unique_partner ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm))

/-- An axis has at most as many ordered pairs as there are base sites on its carrier. -/
theorem axisPairs_card_le_carrier {P S : Finset Plane} (hP : NoFourCocircular P) (hSP : S ⊆ P)
    {L : AffineSubspace ℝ Plane} {a b : Plane} (hab : (a,b) ∈ axisPairs S L) :
    (axisPairs S L).card ≤ (S.filter fun z => z ∈ line[ℝ,a,b]).card := by
  obtain ⟨hab',haxis⟩ := mem_filter.mp hab
  obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hab'
  apply card_le_card_of_injOn Prod.fst _ (axisPairs_fst_inj S L)
  intro z hz
  obtain ⟨hz',he⟩ := mem_filter.mp hz
  obtain ⟨hc,hd,hcd⟩ := mem_offDiag.mp hz'
  have hline := same_carrier_of_axis hP (hSP ha) (hSP hb) (hSP hc) (hSP hd) hne hcd (haxis.trans he.symm)
  exact mem_filter.mpr ⟨hc,hline ▸ subset_affineSpan ℝ _ (by simp)⟩

/-- A fixed base pair in good triples can be completed at most once per incident pin. -/
theorem base_pair_completions_le_axis (P Y : Finset Plane) (a b : Plane) :
    ∑ x ∈ Y, completions P x a b ≤ (Y.filter fun x => x ∈ perpBisector a b).card := by
  rw [card_filter]
  apply sum_le_sum; intro x _; rw [completions_eq]
  split
  · rename_i H
    have h := (mem_filter.mp (mem_of_mem_erase H.2.2)).2
    simp [mem_perpBisector_iff_dist_eq,h]
  · exact Nat.zero_le _

/-- The ordered reflected pairs at a pin with carrier direction in a prescribed set. -/
def reflectedInDirections (S : Finset Plane) (x : Plane) (D : Finset (Submodule ℝ Plane)) :=
  S.offDiag.filter fun ab => dist x ab.1 = dist x ab.2 ∧ line[ℝ,ab.1,ab.2].direction ∈ D

private theorem one_direction_bound {P S : Finset Plane} (hP : NoFourCocircular P) (hSP : S ⊆ P)
    (x : Plane) (V : Submodule ℝ Plane) {s : ℕ} (hmax : ∀ a b : Plane, a ≠ b → (S.filter fun z => z ∈ line[ℝ,a,b]).card ≤ s) :
    (reflectedInDirections S x {V}).card ≤ s := by
  let Q := reflectedInDirections S x {V}
  rcases Q.eq_empty_or_nonempty with h | ⟨ab,hab⟩
  · change Q.card ≤ s; simp [h]
  obtain ⟨hab',hx,hdir⟩ := mem_filter.mp hab
  obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hab'
  let L := perpBisector ab.1 ab.2
  have H : Q ⊆ axisPairs S L := by
    intro cd hcd
    obtain ⟨hcd',hx',hdir'⟩ := mem_filter.mp hcd
    have hd : line[ℝ,cd.1,cd.2].direction = line[ℝ,ab.1,ab.2].direction :=
      (mem_singleton.mp hdir').trans (mem_singleton.mp hdir).symm
    exact mem_filter.mpr ⟨hcd',(eq_iff_direction_eq_of_mem (mem_perpBisector_iff_dist_eq.mpr hx')
      (mem_perpBisector_iff_dist_eq.mpr hx)).mpr (by rw [axis_direction,axis_direction,hd])⟩
  exact (card_le_card H).trans ((axisPairs_card_le_carrier hP hSP (H hab)).trans (hmax _ _ hne))

/-- Deleting `r` orientations costs at most `r · |Y| · s` ordered pin-pair incidences,
where `s` bounds the base sites on one line. This is the orientation-removal estimate
in Appendix C. -/
theorem removed_orientation_incidences {P S : Finset Plane} (hP : NoFourCocircular P) (hSP : S ⊆ P)
    (Y : Finset Plane) (D : Finset (Submodule ℝ Plane)) {s : ℕ}
    (hmax : ∀ a b : Plane, a ≠ b → (S.filter fun z => z ∈ line[ℝ,a,b]).card ≤ s) :
    ∑ x ∈ Y, (reflectedInDirections S x D).card ≤ Y.card*(D.card*s) := by
  have per (x : Plane) : (reflectedInDirections S x D).card ≤ D.card*s := by
    let Q := reflectedInDirections S x D
    have he : Q.card = ∑ V ∈ D, (reflectedInDirections S x {V}).card := by
      rw [card_eq_sum_card_fiberwise (f := fun ab : Plane × Plane => line[ℝ,ab.1,ab.2].direction)
        (t := D) (fun _ h => (mem_filter.mp h).2.2)]
      apply sum_congr rfl; intro V hV; congr 1; ext ab
      simp only [Q,reflectedInDirections,mem_filter,mem_singleton]; constructor
      · rintro ⟨⟨h,hx,_⟩,hdir⟩; exact ⟨h,hx,hdir⟩
      · rintro ⟨h,hx,hdir⟩; exact ⟨⟨h,hx,hdir ▸ hV⟩,hdir⟩
    calc
      _ = _ := he
      _ ≤ ∑ _V ∈ D, s := sum_le_sum fun V _ => one_direction_bound hP hSP x V hmax
      _ = _ := by simp
  calc
    _ ≤ ∑ _x ∈ Y, D.card*s := sum_le_sum fun x _ => per x
    _ = _ := by simp

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceIncidenceWeighted.lean` -/

/-! The local weighted point-line estimate in the arbitrary-collinearity proof. The
unweighted Szemerédi–Trotter estimate is an explicit hypothesis on the line family. -/

namespace ErdosPinnedDistances
open _root_.Finset
noncomputable section
open Classical

/-- Number of sites of `Y` incident to one line. -/
def lineOccupancy (Y : Finset Plane) (L : AffineSubspace ℝ Plane) := (Y.filter fun y => y ∈ L).card

/-- The unweighted incidence estimate on all subfamilies needed for a weighted bound. -/
def PointLineBound (C : ℝ) (Y : Finset Plane) (L : Finset (AffineSubspace ℝ Plane)) : Prop :=
  ∀ V ⊆ L, ∑ l ∈ V, (lineOccupancy Y l : ℝ) ≤ C*((Y.card : ℝ)^(2/3:ℝ)*(V.card : ℝ)^(2/3:ℝ) + Y.card + V.card)

private theorem holder_two_thirds {α : Type*} (S : Finset α) (f : α → ℝ) (hf : ∀ x ∈ S, 0 ≤ f x) :
    ∑ x ∈ S, (f x)^(2/3:ℝ) ≤ (∑ x ∈ S, f x)^(2/3:ℝ)*(S.card:ℝ)^(1/3:ℝ) := by
  have h₁ : (3/2:ℝ).HolderConjugate 3 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg S (f := fun x => (f x)^(2/3:ℝ)) (g := fun _ => (1:ℝ)) h₁
    (fun x hx => Real.rpow_nonneg (hf x hx) _) (fun _ _ => zero_le_one)
  have hpower (x) (hx : x ∈ S) : ((f x)^(2/3:ℝ))^(3/2:ℝ) = f x := by
    rw [← Real.rpow_mul (hf x hx)]; norm_num
  simpa [one_div,show (3/2:ℝ)⁻¹=2/3 by norm_num,sum_congr rfl hpower] using h

/-- A family with maximum weight `t` and total weight `W` has at most
`C(p^(2/3) W^(2/3) t^(1/3) + p t + W)` weighted incidences. -/
theorem weighted_line_incidence_bound (Y : Finset Plane) (L : Finset (AffineSubspace ℝ Plane))
    {C : ℝ} (hC : 0 ≤ C) (hST : PointLineBound C Y L) (w : AffineSubspace ℝ Plane → ℕ)
    {t : ℕ} (ht : ∀ l ∈ L, w l ≤ t) :
    ∑ l ∈ L, (w l:ℝ)*(lineOccupancy Y l:ℝ) ≤ C*((Y.card:ℝ)^(2/3:ℝ)*
      (∑ l ∈ L, (w l:ℝ))^(2/3:ℝ)*(t:ℝ)^(1/3:ℝ) + (Y.card:ℝ)*t + ∑ l ∈ L, (w l:ℝ)) := by
  let V (k : ℕ) := L.filter (fun l => k < w l)
  have layer (g : AffineSubspace ℝ Plane → ℝ) :
      ∑ k ∈ range t, ∑ l ∈ V k, g l = ∑ l ∈ L, (w l:ℝ)*g l := by
    simp only [V,sum_filter]; rw [sum_comm]; apply sum_congr rfl; intro l hl
    rw [← sum_filter]
    have eq : (range t).filter (· < w l) = range (w l) := by
      ext i; simp only [mem_filter,mem_range]; exact and_iff_right_of_imp (fun hw => hw.trans_le (ht l hl))
    simp [eq]
  have mass : ∑ k ∈ range t, ((V k).card:ℝ) = ∑ l ∈ L, (w l:ℝ) := by simpa using layer (fun _ => 1)
  have hH := holder_two_thirds (range t) (fun k => ((V k).card:ℝ)) (fun _ _ => by positivity)
  rw [mass,card_range] at hH
  have hPos : 0 ≤ (Y.card:ℝ)^(2/3:ℝ) := by positivity
  calc
    _ = ∑ k ∈ range t, ∑ l ∈ V k, (lineOccupancy Y l:ℝ) := (layer _).symm
    _ ≤ ∑ k ∈ range t, C*((Y.card:ℝ)^(2/3:ℝ)*((V k).card:ℝ)^(2/3:ℝ) + Y.card + (V k).card) :=
      sum_le_sum fun k _ => hST _ (filter_subset _ _)
    _ = C*((Y.card:ℝ)^(2/3:ℝ)*(∑ k ∈ range t, ((V k).card:ℝ)^(2/3:ℝ)) + (Y.card:ℝ)*t + ∑ l ∈ L, (w l:ℝ)) := by
      rw [← mul_sum]; simp only [sum_add_distrib,← mul_sum,mass,sum_const,card_range,nsmul_eq_mul]; ring
    _ ≤ _ := by rw [mul_assoc _ _ ((t:ℝ)^(1/3:ℝ))]; gcongr

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceIncidenceBands.lean` -/

/-! Ordered base pairs grouped by their geometric carrier and perpendicular bisector.
The finite inequalities are the local estimates used for three-base collisions. -/

namespace ErdosPinnedDistances
open _root_.Finset AffineSubspace EuclideanGeometry
noncomputable section
open Classical

def baseAxis (ab : Plane × Plane) := perpBisector ab.1 ab.2
def baseCarrier (ab : Plane × Plane) := line[ℝ,ab.1,ab.2]

private def axisWeight (D : Finset (Plane × Plane)) (l : AffineSubspace ℝ Plane) :=
  (D.filter (fun ab => baseAxis ab = l)).card

private theorem weight_bound {P S : Finset Plane} (hP : NoFourCocircular P) (hSP : S ⊆ P)
    {D : Finset (Plane × Plane)} (hD : D ⊆ S.offDiag) {t : ℕ}
    (hT : ∀ ab ∈ D, lineOccupancy S (baseCarrier ab) ≤ t) (l : AffineSubspace ℝ Plane) :
    axisWeight D l ≤ t := by
  let Q := D.filter (fun ab => baseAxis ab = l)
  have hsub : Q ⊆ axisPairs S l := fun _ h => mem_filter.mpr ⟨hD (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  rcases Q.eq_empty_or_nonempty with h | ⟨ab,hab⟩
  · change Q.card ≤ t; simp [h]
  · exact (card_le_card hsub).trans ((axisPairs_card_le_carrier hP hSP (hsub hab)).trans
      (hT ab (mem_filter.mp hab).1))

private theorem group_by_axis (Y : Finset Plane) (D : Finset (Plane × Plane)) :
    ∑ ab ∈ D, lineOccupancy Y (baseAxis ab) =
      ∑ L ∈ D.image baseAxis, axisWeight D L*lineOccupancy Y L := by
  rw [← sum_fiberwise_of_maps_to (t := D.image baseAxis) (g := baseAxis)
    (fun _ h => mem_image_of_mem _ h) (fun ab => lineOccupancy Y (baseAxis ab))]
  apply sum_congr rfl; intro l _
  calc
    _ = ∑ _ab ∈ D.filter (fun ab => baseAxis ab=l), lineOccupancy Y l :=
      sum_congr rfl fun ab ha => congrArg (lineOccupancy Y) (mem_filter.mp ha).2
    _ = _ := by simp [axisWeight]

/-- Counting by carriers bounds the total ordered-pair weight in a band of maximum
line occupancy `t` by `t²` times the number of its different carriers. -/
theorem carrier_band_weight {S : Finset Plane} {D : Finset (Plane × Plane)} (hD : D ⊆ S.offDiag)
    {t : ℕ} (ht : ∀ ab ∈ D, lineOccupancy S (baseCarrier ab) ≤ t) :
    D.card ≤ (D.image baseCarrier).card*t^2 := by
  rw [card_eq_sum_card_fiberwise (f := baseCarrier) (t := D.image baseCarrier) (fun ab h => mem_image_of_mem _ h)]
  calc
    _ ≤ ∑ _L ∈ D.image baseCarrier, t^2 := by
      apply sum_le_sum; intro l hl
      obtain ⟨ab,hab,rfl⟩ := mem_image.mp hl
      let C := S.filter fun x => x ∈ baseCarrier ab
      have hs : D.filter (fun cd => baseCarrier cd=baseCarrier ab) ⊆ C ×ˢ C := by
        intro cd hcd
        obtain ⟨hd,he⟩ := mem_filter.mp hcd
        obtain ⟨hc,hd',_⟩ := mem_offDiag.mp (hD hd)
        apply mem_product.mpr
        exact ⟨mem_filter.mpr ⟨hc,he ▸ subset_affineSpan ℝ _ (by simp)⟩,
          mem_filter.mpr ⟨hd',he ▸ subset_affineSpan ℝ _ (by simp)⟩⟩
      calc
        _ ≤ _ := card_le_card hs
        _ = C.card^2 := by rw [card_product,pow_two]
        _ ≤ t^2 := Nat.pow_le_pow_left (ht ab hab) _
    _ = _ := by simp

/-- Small carriers contribute at most their maximum occupancy times the total
incidences on their different axes. Restricting `D` to pairs on rich axes gives the
small-carrier term of Appendix C. -/
theorem small_carrier_incidence_bound {P S : Finset Plane} (hP : NoFourCocircular P) (hSP : S ⊆ P)
    (Y : Finset Plane) {D : Finset (Plane × Plane)} (hD : D ⊆ S.offDiag) {t : ℕ}
    (hT : ∀ ab ∈ D, lineOccupancy S (baseCarrier ab) ≤ t) :
    ∑ ab ∈ D, ∑ x ∈ Y, completions P x ab.1 ab.2 ≤ t*∑ l ∈ D.image baseAxis, lineOccupancy Y l := by
  calc
    _ ≤ ∑ ab ∈ D, lineOccupancy Y (baseAxis ab) := sum_le_sum fun _ _ => base_pair_completions_le_axis ..
    _ = _ := group_by_axis Y D
    _ ≤ _ := by rw [mul_sum]; exact sum_le_sum fun l _ => Nat.mul_le_mul_right _ (weight_bound hP hSP hD hT l)

/-- The three-base incidence bound for one carrier band, before substituting the
rich-line estimate for its total weight. The hypothesis is ordinary unweighted ST
on subsets of this particular family of perpendicular bisectors. -/
theorem carrier_band_triple_bound {P S : Finset Plane} (hP : NoFourCocircular P) (hSP : S ⊆ P)
    (Y : Finset Plane) {D : Finset (Plane × Plane)} (hD : D ⊆ S.offDiag) {t : ℕ}
    (hT : ∀ ab ∈ D, lineOccupancy S (baseCarrier ab) ≤ t) {C : ℝ} (hC : 0 ≤ C)
    (hST : PointLineBound C Y (D.image baseAxis)) :
    (∑ ab ∈ D, ∑ x ∈ Y, (completions P x ab.1 ab.2:ℝ)) ≤
      C*((Y.card:ℝ)^(2/3:ℝ)*(D.card:ℝ)^(2/3:ℝ)*(t:ℝ)^(1/3:ℝ) + (Y.card:ℝ)*t + D.card) := by
  have hmass : ∑ l ∈ D.image baseAxis, (axisWeight D l:ℝ) = D.card := by
    exact_mod_cast (card_eq_sum_card_fiberwise (f := baseAxis) (fun _ h => mem_image_of_mem _ h)).symm
  have h₁ : ∑ ab ∈ D, ∑ x ∈ Y, completions P x ab.1 ab.2 ≤ ∑ ab ∈ D, lineOccupancy Y (baseAxis ab) :=
    sum_le_sum fun _ _ => base_pair_completions_le_axis ..
  rw [group_by_axis] at h₁
  have h₂ := weighted_line_incidence_bound Y (D.image baseAxis) hC hST (axisWeight D)
    (fun l _ => weight_bound hP hSP hD hT l)
  rw [hmass] at h₂
  exact le_trans (by exact_mod_cast h₁) h₂

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceIncidenceST.lean` -/

/-! Szemerédi–Trotter for genuine affine lines in the Euclidean plane, proved from
the crossing lemma. Vertical lines are counted separately. -/

namespace ErdosPinnedDistances
open _root_.Finset AffineSubspace LineDrawing
noncomputable section
open Classical

private theorem graphs_incidence_bound (P : Finset Plane) (L : Finset LineDrawing.Line) :
    (∑ l ∈ L, ((ErdosPinnedDistances.LineDrawing.coordinates P l).card:ℝ)) ≤
      32*P.card + 9*(P.card:ℝ)^(2/3:ℝ)*(L.card:ℝ)^(2/3:ℝ) + L.card := by
  by_cases hP : P.card=0
  · have he := card_eq_zero.mp hP
    simp [he,ErdosPinnedDistances.LineDrawing.coordinates]
  by_cases hL : L.card=0
  · have he := card_eq_zero.mp hL
    simp [he]
  let a := (P.card:ℝ)^(1/3:ℝ)
  let b := (L.card:ℝ)^(2/3:ℝ)
  have hP' : 0 < (P.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hP
  have hL' : 0 < (L.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hL
  have ha : 0 < a := Real.rpow_pos_of_pos hP' _
  have hb : 0 < b := Real.rpow_pos_of_pos hL' _
  have ha₃ : a^3 = P.card := by rw [show a^3 = (P.card:ℝ)^((1/3:ℝ)*(3:ℕ)) from (Real.rpow_mul_natCast hP'.le _ _).symm]; norm_num
  have hb₃ : b^3 = (L.card:ℝ)^2 := by rw [show b^3 = (L.card:ℝ)^((2/3:ℝ)*(3:ℕ)) from (Real.rpow_mul_natCast hL'.le _ _).symm]; norm_num
  have ha₂ : a^2 = (P.card:ℝ)^(2/3:ℝ) := by
    rw [show a^2 = (P.card:ℝ)^((1/3:ℝ)*(2:ℕ)) from (Real.rpow_mul_natCast hP'.le _ _).symm]; norm_num
  let q := min (1/4:ℝ) (a/b)
  have hq : 0 < q := lt_min (by norm_num) (div_pos ha hb)
  have hqb : q*b ≤ a := (le_div_iff₀ hb).mp (min_le_right ..)
  have cr : q^2*(L.card:ℝ)^2 ≤ a^2*b := by
    rw [← hb₃,show q^2*b^3=(q*b)^2*b by ring]; gcongr
  have h₁ : 8*P.card/q ≤ 32*(P.card:ℝ)+8*a^2*b := by
    rcases le_total (1/4:ℝ) (a/b) with h | h
    · rw [show q=1/4 from min_eq_left h]; nlinarith [mul_pos (sq_pos_of_pos ha) hb]
    · rw [show q=a/b from min_eq_right h]
      have he : 8*P.card/(a/b) = 8*a^2*b := by rw [← ha₃]; field_simp
      rw [he]; linarith only [hP']
  have h₂ := line_edges_bound P L hq (min_le_left ..)
  have h₃ : (∑ l ∈ L, ((ErdosPinnedDistances.LineDrawing.coordinates P l).card:ℝ)) ≤ (edges P L).card + (L.card:ℝ) := by exact_mod_cast count_edges P L
  rw [← ha₂]; change _ ≤ 32*(P.card:ℝ)+9*a^2*b+L.card
  linarith only [h₃,h₂,h₁,cr]

private def Vertical (L : AffineSubspace ℝ Plane) := ∃ u : ℝ, ∀ z : Plane, z ∈ L ↔ z 0 = u
private def GraphOf (L : AffineSubspace ℝ Plane) (f : LineDrawing.Line) := ∀ z : Plane, z ∈ L ↔ z 1 = value f (z 0)

/-- A line determined by any two different sites has a vertical or slope-intercept equation. -/
private theorem vertical_or_graph (a b : Plane) (hne : a ≠ b) :
    Vertical line[ℝ,a,b] ∨ ∃ f, GraphOf line[ℝ,a,b] f := by
  have lineCoord (t : ℝ) (i : Fin 2) : AffineMap.lineMap a b t i = t*(b i-a i)+a i := by
    simp only [AffineMap.lineMap_apply_module',PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
  have two {v w : Plane} (h₀ : v 0=w 0) (h₁ : v 1=w 1) : v=w := PiLp.ext (by intro i; fin_cases i <;> assumption)
  by_cases hx : a 0 = b 0
  · have hy : b 1-a 1 ≠ 0 := by
      intro he; apply hne; apply PiLp.ext; intro i; fin_cases i; exact hx; exact (sub_eq_zero.mp he).symm
    left; refine ⟨a 0,?_⟩; intro z; rw [mem_affineSpan_pair_iff_exists_lineMap_eq]; constructor
    · rintro ⟨t,rfl⟩; rw [lineCoord,hx]; ring
    · intro hz; refine ⟨(z 1-a 1)/(b 1-a 1),two ?_ ?_⟩
      · simpa [lineCoord,hx] using (hz.trans hx).symm
      · rw [lineCoord]; field_simp; ring
  · have hd : b 0-a 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    let m := (b 1-a 1)/(b 0-a 0)
    right; refine ⟨(m,a 1-m*a 0),?_⟩; intro z
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]; constructor
    · rintro ⟨t,rfl⟩; simp only [value,lineCoord,m]; field_simp; ring
    · intro hz; refine ⟨(z 0-a 0)/(b 0-a 0),two ?_ ?_⟩
      · rw [lineCoord]; field_simp; ring
      · simp only [value,m] at hz; rw [lineCoord,hz]; field_simp; ring

/-- Every member of the finite family is the affine span of two distinct points. -/
def ProperLineFamily (L : Finset (AffineSubspace ℝ Plane)) : Prop :=
  ∀ l ∈ L, ∃ a b : Plane, a ≠ b ∧ l = line[ℝ,a,b]

/-- Ordinary unweighted point-line incidence bound, uniformly for all subfamilies. -/
theorem pointLineBound_of_proper (P : Finset Plane) (L : Finset (AffineSubspace ℝ Plane))
    (hL : ProperLineFamily L) : PointLineBound 40 P L := by
  intro U hU
  let V := U.filter Vertical
  let G := U.filter (fun l => ¬ Vertical l)
  have vert : ∑ l ∈ V, (lineOccupancy P l:ℝ) ≤ P.card := by
    have per (z : Plane) : (V.filter fun l => z ∈ l).card ≤ 1 := by
      apply card_le_one.mpr; intro l hl m hm
      obtain ⟨hl',hz⟩ := mem_filter.mp hl
      obtain ⟨hm',hz'⟩ := mem_filter.mp hm
      obtain ⟨u,hu⟩ := (mem_filter.mp hl').2
      obtain ⟨v,hv⟩ := (mem_filter.mp hm').2
      have he := ((hu z).mp hz).symm.trans ((hv z).mp hz')
      ext w; rw [hu,hv,he]
    have he : ∑ l ∈ V, lineOccupancy P l = ∑ z ∈ P, (V.filter fun l => z ∈ l).card := by
      simp only [lineOccupancy,card_filter]; rw [sum_comm]
    have h : ∑ l ∈ V, lineOccupancy P l ≤ P.card := by
      rw [he]; exact (sum_le_sum fun z _ => per z).trans_eq (by simp)
    exact_mod_cast h
  have existsGraph (l) (hl : l ∈ G) : ∃ f, GraphOf l f := by
    obtain ⟨a,b,hne,rfl⟩ := hL _ (hU (mem_filter.mp hl).1)
    exact (vertical_or_graph a b hne).resolve_left (mem_filter.mp hl).2
  let f (l) := if h : l ∈ G then Classical.choose (existsGraph l h) else (0,0)
  have hf (l) (hl : l ∈ G) : GraphOf l (f l) := by simpa [f,hl] using Classical.choose_spec (existsGraph l hl)
  have hinj : Set.InjOn f (G : Set _) := by
    intro l hl m hm h; ext z; rw [hf l hl z, hf m hm z,h]
  have eqG : ∑ l ∈ G, (lineOccupancy P l:ℝ) = ∑ g ∈ G.image f, ((ErdosPinnedDistances.LineDrawing.coordinates P g).card:ℝ) := by
    rw [sum_image hinj]; apply sum_congr rfl; intro l hl
    rw [coordinates_card]; simp only [lineOccupancy]; congr 2; ext z; simp [hf l hl z]
  have hcard : ((G.image f).card:ℝ) ≤ U.card := by exact_mod_cast card_image_le.trans (card_le_card (filter_subset _ U))
  have H := graphs_incidence_bound P (G.image f)
  have hGrid : (∑ l ∈ G, (lineOccupancy P l:ℝ)) ≤
      32*P.card + 9*(P.card:ℝ)^(2/3:ℝ)*(U.card:ℝ)^(2/3:ℝ) + U.card := by rw [eqG]; exact H.trans (by gcongr)
  have split : (∑ l ∈ V, (lineOccupancy P l:ℝ)) + ∑ l ∈ G, (lineOccupancy P l:ℝ) = ∑ l ∈ U, (lineOccupancy P l:ℝ) :=
    sum_filter_add_sum_filter_not U _ _
  have prod : 0 ≤ (P.card:ℝ)^(2/3:ℝ)*(U.card:ℝ)^(2/3:ℝ) := by positivity
  nlinarith only [vert,hGrid,split,prod,Nat.cast_nonneg (α := ℝ) P.card,Nat.cast_nonneg (α := ℝ) U.card]

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceIncidenceTriangles.lean` -/

/-! Local three-base counts and collisions at intersections of rich carriers. -/

namespace ErdosPinnedDistances
open _root_.Finset AffineSubspace EuclideanGeometry
noncomputable section
open Classical

/-- Ordered good quadruples whose pin belongs to `Y` and all three bases belong to `S`. -/
def localThreeBaseCount (P Y S : Finset Plane) : ℕ :=
  ∑ x ∈ Y, ∑ a ∈ S, ∑ b ∈ S, (S.filter (GoodTriple P x a b)).card

/-- Sites common to at least two of the specified carriers. -/
def sharedCarrierSites (S : Finset Plane) (L : Finset (AffineSubspace ℝ Plane)) :=
  S.filter fun z => ∃ q ∈ L.offDiag, z ∈ q.1 ∧ z ∈ q.2

theorem shared_carrier_sites_bound (S : Finset Plane) (L : Finset (AffineSubspace ℝ Plane))
    (hL : ProperLineFamily L) : (sharedCarrierSites S L).card ≤ L.card^2 := by
  let T := sharedCarrierSites S L
  have H (z) (hz : z ∈ T) : ∃ q ∈ L.offDiag, z ∈ q.1 ∧ z ∈ q.2 := (mem_filter.mp hz).2
  let tag (z : Plane) := if hz : z ∈ T then Classical.choose (H z hz) else (⊥,⊥)
  have tag_spec (z) (hz : z ∈ T) : tag z ∈ L.offDiag ∧ z ∈ (tag z).1 ∧ z ∈ (tag z).2 := by
    simpa [tag,hz] using Classical.choose_spec (H z hz)
  calc
    T.card ≤ L.offDiag.card := by
      apply card_le_card_of_injOn tag (fun z hz => (tag_spec z hz).1)
      intro z hz w hw ht
      obtain ⟨hs,ha,hb⟩ := tag_spec z hz
      obtain ⟨_,hc,hd⟩ := tag_spec w hw
      rw [← ht] at hc hd
      obtain ⟨hl,hm,hn⟩ := mem_offDiag.mp hs
      obtain ⟨a,b,_,he⟩ := hL _ hl
      obtain ⟨c,d,_,he'⟩ := hL _ hm
      rw [he] at ha hc; rw [he'] at hb hd
      by_contra hne
      exact hn (he.trans ((affineSpan_pair_eq_of_mem_of_mem_of_ne ha hc hne).symm.trans
        ((affineSpan_pair_eq_of_mem_of_mem_of_ne hb hd hne).trans he'.symm)))
    _ ≤ _ := by simp [offDiag_card,pow_two]

private theorem distinct_sides {P : Finset Plane} {x a b c : Plane} (h : GoodTriple P x a b c) :
    baseCarrier (a,b) ≠ baseCarrier (a,c) := by
  intro he
  have hcos : Cospherical ({a,b,c} : Set Plane) := by
    refine ⟨x,dist x a,?_⟩; intro z hz
    rcases hz with rfl | rfl | hz
    · exact dist_comm ..
    · rw [dist_comm]; exact h.equal_distances.1.symm
    · rw [Set.mem_singleton_iff.mp hz,dist_comm]; exact h.equal_distances.2.symm
  have hc : c ∈ baseCarrier (a,b) := by rw [he]; exact right_mem_affineSpan_pair ..
  have hcol := collinear_insert_of_mem_affineSpan_pair hc
  have hs : ({c,a,b} : Set Plane) = {a,b,c} := by ext z; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto
  exact affineIndependent_iff_not_collinear_set.mp (hcos.affineIndependent_of_ne h.1 h.2.1 h.2.2.1) (hs ▸ hcol)

/-- A triangle either has one of the two sides at its first base outside `L`, or its
first base lies on two distinct carriers from `L`. -/
private theorem triangle_carrier_alternative {P S : Finset Plane} {L : Finset (AffineSubspace ℝ Plane)}
    {x a b c : Plane} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (h : GoodTriple P x a b c) :
    (a,b) ∈ S.offDiag.filter (fun ab => baseCarrier ab ∉ L) ∨
    (a,c) ∈ S.offDiag.filter (fun ab => baseCarrier ab ∉ L) ∨ a ∈ sharedCarrierSites S L := by
  by_cases hab : baseCarrier (a,b) ∈ L
  · by_cases hac : baseCarrier (a,c) ∈ L
    · exact Or.inr (Or.inr (mem_filter.mpr ⟨ha,(baseCarrier (a,b),baseCarrier (a,c)),mem_offDiag.mpr ⟨hab,hac,distinct_sides h⟩,
        left_mem_affineSpan_pair ..,left_mem_affineSpan_pair ..⟩))
    · exact Or.inr (Or.inl (mem_filter.mpr ⟨mem_offDiag.mpr ⟨ha,hc,h.2.1⟩,hac⟩))
  · exact Or.inl (mem_filter.mpr ⟨mem_offDiag.mpr ⟨ha,hb,h.1⟩,hab⟩)

/-- The large-carrier term in the local three-base count is at most twice the number
of pins times the number of ordered pairs of large carriers. -/
theorem local_three_base_carrier_split (P Y S : Finset Plane) (hSP : S ⊆ P)
    (L : Finset (AffineSubspace ℝ Plane)) (hL : ProperLineFamily L) :
    localThreeBaseCount P Y S ≤ 2*(∑ ab ∈ S.offDiag.filter (fun ab => baseCarrier ab ∉ L),
      ∑ x ∈ Y, completions P x ab.1 ab.2) + 2*Y.card*L.card^2 := by
  let D := S.offDiag.filter (fun ab => baseCarrier ab ∉ L)
  let T := sharedCarrierSites S L
  let f (x a b c) : ℕ := if GoodTriple P x a b c then 1 else 0
  have comp (x a b) : ∑ c ∈ S, f x a b c ≤ completions P x a b := by
    rw [← card_filter]; exact card_le_card (filter_subset_filter _ hSP)
  have symmetry (x a b c) : f x a b c = f x a c b := by
    have H : GoodTriple P x a b c ↔ GoodTriple P x a c b := ⟨fun h => h.swap_last,fun h => h.swap_last⟩
    simp [f,H]
  have per (x a) (ha : a ∈ S) : (∑ b ∈ S, ∑ c ∈ S, f x a b c) ≤
      2*(∑ b ∈ S, if (a,b) ∈ D then completions P x a b else 0) + (if a ∈ T then 2 else 0) := by
    by_cases hT : a ∈ T
    · have hp : ∑ b ∈ S, ∑ c ∈ S, f x a b c ≤ 2 := by
        apply (sum_le_sum fun b _ => comp x a b).trans
        apply (sum_le_sum_of_subset (f := completions P x a) hSP).trans
        rw [pin_base_multiplicity]; split <;> omega
      simp only [hT,ite_true]; omega
    · let g (b c) := if (a,b) ∈ D then f x a b c else 0
      have step (b) (hb : b ∈ S) (c) (hc : c ∈ S) : f x a b c ≤ g b c + g c b := by
        by_cases H : GoodTriple P x a b c
        · rcases triangle_carrier_alternative (L := L) ha hb hc H with h | h | h
          · change (a,b) ∈ D at h; simp only [g,h,ite_true]; omega
          · change (a,c) ∈ D at h; rw [symmetry x a b c]; simp only [g,h,ite_true]; omega
          · exact False.elim (hT h)
        · simp [f,H]
      have hg (b) : ∑ c ∈ S, g b c ≤ (if (a,b) ∈ D then completions P x a b else 0) := by
        by_cases h : (a,b) ∈ D <;> simp [g,h,comp]
      calc
        _ ≤ ∑ b ∈ S, ∑ c ∈ S, (g b c + g c b) := sum_le_sum fun b hb => sum_le_sum fun c hc => step b hb c hc
        _ = 2*(∑ b ∈ S, ∑ c ∈ S, g b c) := by
          simp_rw [sum_add_distrib]; rw [sum_comm (f := fun b c => g c b)]; omega
        _ ≤ _ := by simp only [hT,ite_false,add_zero]; exact Nat.mul_le_mul_left 2 (sum_le_sum fun b _ => hg b)
  have hD : ∀ ab ∈ D, ab ∈ S ×ˢ S := fun ab h =>
    mem_product.mpr ⟨(mem_offDiag.mp (mem_filter.mp h).1).1,(mem_offDiag.mp (mem_filter.mp h).1).2.1⟩
  have perSum (x) : ∑ a ∈ S, ∑ b ∈ S, (if (a,b) ∈ D then completions P x a b else 0) =
      ∑ ab ∈ D, completions P x ab.1 ab.2 := by
    rw [← sum_product',← sum_filter]
    congr 1; ext z; simp only [mem_filter]; exact and_iff_right_of_imp (hD z)
  have hTsub : T ⊆ S := filter_subset ..
  have hshared : ∑ a ∈ S, (if a ∈ T then 2 else 0 : ℕ) = 2*T.card := by
    rw [← sum_filter]; simp [filter_mem_eq_inter,inter_eq_right.mpr hTsub,mul_comm]
  calc
    _ = ∑ x ∈ Y, ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, f x a b c := by simp only [localThreeBaseCount,f,card_filter]
    _ ≤ ∑ x ∈ Y, ∑ a ∈ S, (2*(∑ b ∈ S, if (a,b) ∈ D then completions P x a b else 0) + (if a ∈ T then 2 else 0)) :=
      sum_le_sum fun x _ => sum_le_sum fun a ha => per x a ha
    _ = 2*(∑ ab ∈ D, ∑ x ∈ Y, completions P x ab.1 ab.2) + 2*Y.card*T.card := by
      simp_rw [sum_add_distrib,← mul_sum,perSum,hshared]; rw [sum_comm (s := Y) (t := D)]; simp; ring
    _ ≤ _ := by gcongr; exact shared_carrier_sites_bound S L hL

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceIncidenceRichLines.lean` -/

/-! Rich-line estimates and the ordinary Szemerédi–Trotter bound on perpendicular bisectors. -/

namespace ErdosPinnedDistances
open _root_.Finset AffineSubspace EuclideanGeometry _root_.Module
noncomputable section
open Classical

private theorem axis_span_pair {a b : Plane} (hab : a ≠ b) :
    ∃ x y : Plane, x ≠ y ∧ perpBisector a b = line[ℝ,x,y] := by
  let L := perpBisector a b
  have : Fact (finrank ℝ Plane = 1+1) := ⟨by simp [Plane]⟩
  have hd : finrank ℝ L.direction = 1 := by
    rw [show L.direction = (ℝ ∙ (b -ᵥ a))ᗮ from direction_perpBisector ..]
    exact Submodule.finrank_orthogonal_span_singleton (n := 1) (vsub_ne_zero.mpr (Ne.symm hab))
  have hn : L.direction ≠ ⊥ := by intro he; rw [he,finrank_bot] at hd; contradiction
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨p,hp⟩ := perpBisector_nonempty (p₁ := a) (p₂ := b)
  have hne' : p ≠ v +ᵥ p := by
    intro he; apply hne; simpa [vadd_eq_add] using congrArg (fun q : Plane => q-p) he.symm
  have hp' : v +ᵥ p ∈ L := vadd_mem_of_mem_direction hv hp
  have hle : line[ℝ,p,v +ᵥ p] ≤ L := affineSpan_pair_le_of_mem_of_mem hp hp'
  refine ⟨p,v +ᵥ p,hne',Eq.symm (eq_of_direction_eq_of_nonempty_of_le ?_ ⟨p,left_mem_affineSpan_pair ..⟩ hle)⟩
  apply Submodule.eq_of_le_of_finrank_eq (direction_le hle)
  rw [direction_affineSpan,vectorSpan_pair,finrank_span_singleton (vsub_ne_zero.mpr hne'),hd]

theorem proper_base_axes {S : Finset Plane} {D : Finset (Plane × Plane)} (hD : D ⊆ S.offDiag) :
    ProperLineFamily (D.image baseAxis) := by
  intro l hl; obtain ⟨ab,hab,rfl⟩ := mem_image.mp hl
  exact axis_span_pair (mem_offDiag.mp (hD hab)).2.2

theorem proper_base_carriers {S : Finset Plane} {D : Finset (Plane × Plane)} (hD : D ⊆ S.offDiag) :
    ProperLineFamily (D.image baseCarrier) := by
  intro l hl; obtain ⟨ab,hab,rfl⟩ := mem_image.mp hl
  exact ⟨ab.1,ab.2,(mem_offDiag.mp (hD hab)).2.2,rfl⟩

/-- Unconditional weighted estimate for one carrier band in the local triangle argument. -/
theorem carrier_band_st {P S : Finset Plane} (hP : NoFourCocircular P) (hSP : S ⊆ P)
    (Y : Finset Plane) {D : Finset (Plane × Plane)} (hD : D ⊆ S.offDiag) {t : ℕ}
    (hT : ∀ ab ∈ D, lineOccupancy S (baseCarrier ab) ≤ t) :
    (∑ ab ∈ D, ∑ x ∈ Y, (completions P x ab.1 ab.2:ℝ)) ≤
      40*((Y.card:ℝ)^(2/3:ℝ)*(D.card:ℝ)^(2/3:ℝ)*(t:ℝ)^(1/3:ℝ) + (Y.card:ℝ)*t + D.card) :=
  carrier_band_triple_bound hP hSP Y hD hT (by norm_num) (pointLineBound_of_proper Y _ (proper_base_axes hD))

/-- Incidences with `k`-rich lines have size `O(n²/k²+n)` for `k≥80`.
Applying ST directly and using `k·|L| ≤ I` avoids an extra dyadic summation. -/
theorem rich_line_incidence_bound (P : Finset Plane) (L : Finset (AffineSubspace ℝ Plane))
    (hL : ProperLineFamily L) {k : ℕ} (hk : 80 ≤ k) (hr : ∀ l ∈ L, k ≤ lineOccupancy P l) :
    (∑ l ∈ L, (lineOccupancy P l:ℝ)) ≤ 160^3*((P.card:ℝ)^2/(k:ℝ)^2 + P.card) := by
  let I : ℝ := ∑ l ∈ L, (lineOccupancy P l:ℝ)
  let n : ℝ := P.card
  let m : ℝ := L.card
  let r : ℝ := k
  have hk' : 80 ≤ r := by dsimp [r]; exact_mod_cast hk
  have hr' : 0 < r := by linarith
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hI : 0 ≤ I := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hLr : r*m ≤ I := by
    have h := sum_le_sum (s := L) (f := fun _ => k) (g := lineOccupancy P) hr
    simp only [sum_const,nsmul_eq_mul] at h
    dsimp [I,m,r]; rw [mul_comm]; exact_mod_cast h
  have hST : I ≤ 40*(n^(2/3:ℝ)*m^(2/3:ℝ) + n + m) := pointLineBound_of_proper P L hL L (Subset.rfl)
  change I ≤ 160^3*(n^2/r^2+n)
  by_cases small : I ≤ 160*n
  · have hp : 0 ≤ n^2/r^2 := by positivity
    nlinarith only [small,hn,hp]
  · have h40 : 80*m ≤ I := (mul_le_mul_of_nonneg_right hk' hm).trans hLr
    have h₁ : I ≤ 160*(n^(2/3:ℝ)*m^(2/3:ℝ)) := by linarith
    have h₂ : I^3 ≤ (160*(n^(2/3:ℝ)*m^(2/3:ℝ)))^3 := pow_le_pow_left₀ hI h₁ _
    have pow₃ (x : ℝ) (hx : 0 ≤ x) : (x^(2/3:ℝ))^3 = x^2 := by
      rw [← Real.rpow_mul_natCast hx]; norm_num
    rw [mul_pow,mul_pow,pow₃ n hn,pow₃ m hm] at h₂
    have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hr'.le hm) hLr 2) (by positivity : 0 ≤ 160^3*n^2)
    have h₄ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg r)
    have hp : 0 < I^2 := sq_pos_of_pos (lt_of_le_of_lt (by positivity) (lt_of_not_ge small))
    have h₅ : (I*r^2)*I^2 ≤ (160^3*n^2)*I^2 := by nlinarith only [h₃,h₄]
    have h₆ : I ≤ 160^3*n^2/r^2 := (le_div_iff₀ (sq_pos_of_pos hr')).mpr ((le_of_mul_le_mul_right h₅ hp))
    rw [mul_div_assoc] at h₆; nlinarith only [h₆,hn]

/-- The corresponding cardinality bound on rich lines. -/
theorem rich_line_count_bound (P : Finset Plane) (L : Finset (AffineSubspace ℝ Plane))
    (hL : ProperLineFamily L) {k : ℕ} (hk : 80 ≤ k) (hr : ∀ l ∈ L, k ≤ lineOccupancy P l) :
    (L.card:ℝ) ≤ 160^3*((P.card:ℝ)^2/(k:ℝ)^3 + P.card/(k:ℝ)) := by
  have h := sum_le_sum (s := L) (f := fun _ => k) (g := lineOccupancy P) hr
  simp only [sum_const,nsmul_eq_mul] at h
  have h' : (L.card:ℝ)*k ≤ ∑ l ∈ L, (lineOccupancy P l:ℝ) := by exact_mod_cast h
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hh := h'.trans (rich_line_incidence_bound P L hL hk hr)
  apply (le_div_iff₀ hk').mpr hh |>.trans_eq
  field_simp

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceIncidenceDyadic.lean` -/

/-! Summing the finite carrier bands. Grouping consecutive powers of eight makes their
cube roots form an ordinary geometric progression. -/

namespace ErdosPinnedDistances
open _root_.Finset
noncomputable section
open Classical

def sideCount (P Y : Finset Plane) (D : Finset (Plane × Plane)) : ℝ :=
  ∑ ab ∈ D, ∑ x ∈ Y, (completions P x ab.1 ab.2:ℝ)

def lightPairs (S : Finset Plane) (t : ℕ) := S.offDiag.filter fun ab => lineOccupancy S (baseCarrier ab) < t

def carrierBand (S : Finset Plane) (t : ℕ) := S.offDiag.filter fun ab =>
  t ≤ lineOccupancy S (baseCarrier ab) ∧ lineOccupancy S (baseCarrier ab) < 8*t

/-- Coefficients of the decreasing and increasing terms of a band. -/
def bandLowTerm (p s : ℝ) := p^(2/3:ℝ)*s^(4/3:ℝ) + s^2
def bandHighTerm (p s : ℝ) := p^(2/3:ℝ)*s^(2/3:ℝ) + p + s

private theorem cube_rpow (x : ℝ) (hx : 0 ≤ x) : (x^3)^(2/3:ℝ) = x^2 := by
  rw [← Real.rpow_natCast_mul hx]; norm_num
private theorem square_rpow (x : ℝ) (hx : 0 ≤ x) : (x^2)^(2/3:ℝ) = x^(4/3:ℝ) := by
  rw [← Real.rpow_natCast_mul hx]; norm_num
private theorem cube_root (x : ℝ) (hx : 0 ≤ x) : (x^3)^(1/3:ℝ) = x := by
  rw [← Real.rpow_natCast_mul hx]; norm_num

private theorem band_card {S : Finset Plane} {u : ℕ} (hu : 8 ≤ u) :
    ((carrierBand S (u^3)).card:ℝ) ≤ 640^3*((S.card:ℝ)^2/(u:ℝ)^3 + S.card*(u:ℝ)^3) := by
  let D := carrierBand S (u^3)
  have hD : D ⊆ S.offDiag := filter_subset ..
  have hr (L) (hL : L ∈ D.image baseCarrier) : u^3 ≤ lineOccupancy S L := by
    obtain ⟨ab,h,rfl⟩ := mem_image.mp hL; exact (mem_filter.mp h).2.1
  have hlines := rich_line_count_bound S (D.image baseCarrier) (proper_base_carriers hD)
    (show 80 ≤ u^3 by have := Nat.pow_le_pow_left hu 3; omega) hr
  push_cast at hlines
  have hcard := carrier_band_weight hD (t := 8*u^3) (fun ab h => (mem_filter.mp h).2.2.le)
  have h' : (D.card:ℝ) ≤ ((D.image baseCarrier).card:ℝ)*(8*(u:ℝ)^3)^2 := by exact_mod_cast hcard
  have hu' : (0:ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  apply h'.trans ((mul_le_mul_of_nonneg_right hlines (sq_nonneg _)).trans_eq ?_)
  field_simp; ring

theorem carrier_band_decay_bound {P S : Finset Plane} (hP : NoFourCocircular P) (hSP : S ⊆ P)
    (Y : Finset Plane) {u : ℕ} (hu : 8 ≤ u) :
    sideCount P Y (carrierBand S (u^3)) ≤ 20000000000 *
      (bandLowTerm Y.card S.card/u + bandHighTerm Y.card S.card*(u:ℝ)^3) := by
  let p : ℝ := Y.card
  let s : ℝ := S.card
  let r : ℝ := u
  let D := carrierBand S (u^3)
  have hs : 0 ≤ s := Nat.cast_nonneg _
  have hp : 0 ≤ p := Nat.cast_nonneg _
  have hr₁ : 1 ≤ r := by dsimp [r]; exact_mod_cast (show 1 ≤ u by omega)
  have hr : 0 < r := by linarith
  have hD : D ⊆ S.offDiag := filter_subset ..
  have hT := carrier_band_st hP hSP Y hD (t := 8*u^3) (fun ab h => (mem_filter.mp h).2.2.le)
  change sideCount P Y D ≤ 40*(p^(2/3:ℝ)*(D.card:ℝ)^(2/3:ℝ)*((8*u^3:ℕ):ℝ)^(1/3:ℝ) + p*((8*u^3:ℕ):ℝ) + D.card) at hT
  push_cast at hT
  have hroot : (8*r^3)^(1/3:ℝ) = 2*r := by rw [show 8*r^3=(2*r)^3 by ring,cube_root _ (by positivity)]
  change sideCount P Y D ≤ 40*(p^(2/3:ℝ)*(D.card:ℝ)^(2/3:ℝ)*(8*r^3)^(1/3:ℝ) + p*(8*r^3) + D.card) at hT
  rw [hroot] at hT
  have hW : (D.card:ℝ) ≤ 640^3*(s^2/r^3+s*r^3) := band_card hu
  have hPow : (D.card:ℝ)^(2/3:ℝ) ≤ 640^2*(s^(4/3:ℝ)/r^2 + s^(2/3:ℝ)*r^2) := by
    calc
      _ ≤ (640^3*(s^2/r^3+s*r^3))^(2/3:ℝ) := Real.rpow_le_rpow (by positivity) hW (by norm_num)
      _ = 640^2*(s^2/r^3+s*r^3)^(2/3:ℝ) := by rw [Real.mul_rpow (by positivity) (by positivity),cube_rpow _ (by norm_num)]
      _ ≤ 640^2*((s^2/r^3)^(2/3:ℝ)+(s*r^3)^(2/3:ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num); exact Real.rpow_add_le_add_rpow (by positivity) (by positivity) (by norm_num) (by norm_num)
      _ = _ := by rw [Real.div_rpow (by positivity) (by positivity),Real.mul_rpow hs (by positivity),cube_rpow _ hr.le,square_rpow _ hs]
  have hW' : (D.card:ℝ) ≤ 640^3*(s^2/r+s*r^3) := by
    apply hW.trans; gcongr; exact le_self_pow₀ hr₁ (by decide)
  have hmix := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (Real.rpow_nonneg hp (2/3:ℝ))) (by positivity : 0 ≤ 2*r)
  have heq : p^(2/3:ℝ)*(640^2*(s^(4/3:ℝ)/r^2+s^(2/3:ℝ)*r^2))*(2*r) =
      2*640^2*(p^(2/3:ℝ)*s^(4/3:ℝ)/r + (p^(2/3:ℝ)*s^(2/3:ℝ))*r^3) := by field_simp
  rw [heq] at hmix
  change sideCount P Y D ≤ 20000000000*(bandLowTerm p s/r + bandHighTerm p s*r^3)
  unfold bandLowTerm bandHighTerm; rw [add_div];
  have hn₁ : 0 ≤ p^(2/3:ℝ)*s^(4/3:ℝ)/r := by positivity
  have hn₂ : 0 ≤ s^2/r := by positivity
  have hn₃ : 0 ≤ (p^(2/3:ℝ)*s^(2/3:ℝ))*r^3 := by positivity
  have hn₄ : 0 ≤ p*r^3 := by positivity
  have hn₅ : 0 ≤ s*r^3 := by positivity
  nlinarith only [hT,hW',hmix,hn₁,hn₂,hn₃,hn₄,hn₅]

/-- Uniform sum over small and intermediate carriers with maximum occupancy `(8·2^j)^3`. -/
theorem light_pair_bound {P S : Finset Plane} (hP : NoFourCocircular P) (hSP : S ⊆ P)
    (Y : Finset Plane) (j : ℕ) :
    sideCount P Y (lightPairs S ((8*2^j)^3)) ≤ 80000000000*(bandLowTerm Y.card S.card +
      bandHighTerm Y.card S.card*((8*2^j:ℕ):ℝ)^3) := by
  let A := bandLowTerm Y.card S.card
  let B := bandHighTerm Y.card S.card
  have hA : 0 ≤ A := by dsimp [A,bandLowTerm]; positivity
  have hB : 0 ≤ B := by dsimp [B,bandHighTerm]; positivity
  have inductionBound (i : ℕ) : sideCount P Y (lightPairs S ((8*2^i)^3)) ≤
      40000000000*(A*(2-1/((8*2^i:ℕ):ℝ))+B*((8*2^i:ℕ):ℝ)^3) := by
    induction i with
    | zero =>
      let D := lightPairs S 512
      have hD : D ⊆ S.offDiag := filter_subset ..
      have hW : (D.card:ℝ) ≤ (S.card:ℝ)^2 := by exact_mod_cast (card_le_card hD).trans (by simp [offDiag_card,pow_two] : S.offDiag.card ≤ S.card^2)
      have hPwr := Real.rpow_le_rpow (by positivity : 0 ≤ (D.card:ℝ)) hW (by norm_num : 0 ≤ (2/3:ℝ))
      rw [square_rpow _ (by positivity)] at hPwr
      have h := carrier_band_st hP hSP Y hD (t:=512) (fun ab ha => (mem_filter.mp ha).2.le)
      change sideCount P Y D ≤ 40*((Y.card:ℝ)^(2/3:ℝ)*(D.card:ℝ)^(2/3:ℝ)*(512:ℝ)^(1/3:ℝ) + (Y.card:ℝ)*512 + D.card) at h
      rw [show (512:ℝ)^(1/3:ℝ)=8 by convert cube_root 8 (by norm_num) using 2; norm_num] at h
      have hm := mul_le_mul_of_nonneg_left hPwr (Real.rpow_nonneg (Nat.cast_nonneg Y.card) (2/3:ℝ))
      change sideCount P Y D ≤ 40000000000*(A*(2-1/8)+B*8^3)
      dsimp only [A,B,bandLowTerm,bandHighTerm]; nlinarith only [h,hm,hW,
        show 0 ≤ (Y.card:ℝ)^(2/3:ℝ)*(S.card:ℝ)^(4/3:ℝ) by positivity,
        show 0 ≤ (Y.card:ℝ)^(2/3:ℝ)*(S.card:ℝ)^(2/3:ℝ) by positivity,
        Nat.cast_nonneg (α:=ℝ) Y.card,Nat.cast_nonneg (α:=ℝ) S.card,sq_nonneg (S.card:ℝ)]
    | succ i ih =>
      let u := 8*2^i
      have hu : 8 ≤ u := Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)
      have hu' : (0:ℝ) < u := by exact_mod_cast (show 0 < u by omega)
      have he : lightPairs S ((8*2^(i+1))^3) = lightPairs S (u^3) ∪ carrierBand S (u^3) := by
        have ee : (8*2^(i+1))^3 = 8*u^3 := by dsimp [u]; rw [pow_succ]; ring
        rw [ee]; ext ab; simp only [lightPairs,carrierBand,mem_union,mem_filter]
        by_cases h : ab ∈ S.offDiag <;> simp [h]; omega
      have hd : Disjoint (lightPairs S (u^3)) (carrierBand S (u^3)) := by
        apply disjoint_left.mpr; intro ab ha hb; exact (mem_filter.mp ha).2.not_ge (mem_filter.mp hb).2.1
      have hband := carrier_band_decay_bound hP hSP Y hu
      change sideCount P Y (carrierBand S (u^3)) ≤ 20000000000*(A/u + B*(u:ℝ)^3) at hband
      change sideCount P Y (lightPairs S (u^3)) ≤ 40000000000*(A*(2-1/(u:ℝ))+B*(u:ℝ)^3) at ih
      rw [he]; unfold sideCount at ih hband ⊢; rw [sum_union hd]
      have ee : (8*2^(i+1):ℕ) = 2*u := by dsimp [u]; rw [pow_succ]; ring
      rw [ee]; push_cast
      have hh : 1/(2*(u:ℝ)) = (1/(u:ℝ))/2 := by ring
      rw [hh]; simp only [div_eq_mul_inv] at ih hband ⊢; nlinarith only [ih,hband,mul_nonneg hB (pow_nonneg hu'.le 3)]
  have h := inductionBound j
  have hw : 0 ≤ 1/((8*2^j:ℕ):ℝ) := by positivity
  have hh : A*(2-1/((8*2^j:ℕ):ℝ)) ≤ 2*A := by nlinarith only [mul_nonneg hA hw]
  nlinarith only [h,hh,show 0 ≤ B*((8*2^j:ℕ):ℝ)^3 by positivity]

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceIncidenceLocal.lean` -/

/-! The local three-base estimate for arbitrary subsets of pins and bases of a planar
set with no four cocircular sites. -/

namespace ErdosPinnedDistances
open _root_.Finset
noncomputable section
open Classical

/-- Select the large-carrier cutoff on the scale `n^(5/9)`. -/
private theorem carrier_cutoff {n : ℝ} (hn : 1 ≤ n) : ∃ j : ℕ, let u : ℕ := 8*2^j
    n^(5/9:ℝ) ≤ (u:ℝ)^3 ∧ (u:ℝ)^3 ≤ 512*n^(5/9:ℝ) := by
  let r := n^(5/27:ℝ)
  have hr : 1 ≤ r := Real.one_le_rpow hn (by norm_num)
  obtain ⟨j,hl,hu⟩ := exists_nat_pow_near hr (by norm_num : (1:ℝ)<2)
  have h : r^3 = n^(5/9:ℝ) := by dsimp [r]; rw [← Real.rpow_mul_natCast (by positivity)]; norm_num
  have hx : r ≤ (8*2^j:ℕ) := by push_cast; rw [pow_succ] at hu; nlinarith only [hu,show 0 ≤ (2:ℝ)^j by positivity]
  have hy : ((8*2^j:ℕ):ℝ) ≤ 8*r := by push_cast; linarith only [hl]
  refine ⟨j,?_⟩; dsimp only; rw [← h]
  exact ⟨pow_le_pow_left₀ (le_trans zero_le_one hr) hx 3,
    (pow_le_pow_left₀ (by positivity) hy 3).trans_eq (by ring)⟩

private theorem large_line_card {n t m s : ℝ} (hn : 1 ≤ n) (hs : 0 ≤ s) (hsn : s ≤ n)
    (ht : n^(5/9:ℝ) ≤ t) (hL : m ≤ 160^3*(s^2/t^3+s/t)) : m ≤ 8192000*n^(4/9:ℝ) := by
  have hn' : 0 < n := by linarith
  have hr : 0 < n^(5/9:ℝ) := Real.rpow_pos_of_pos hn' _
  have h₁ : s^2/t^3 ≤ n^2/(n^(5/9:ℝ))^3 := by gcongr
  have h₂ : s/t ≤ n/n^(5/9:ℝ) := by gcongr
  have e₁ : n^2/(n^(5/9:ℝ))^3 = n^(1/3:ℝ) := by
    rw [← Real.rpow_mul_natCast hn'.le,← Real.rpow_natCast n 2,← Real.rpow_sub hn']; norm_num
  have e₂ : n/n^(5/9:ℝ) = n^(4/9:ℝ) := by
    nth_rw 1 [← Real.rpow_one n]; rw [← Real.rpow_sub hn']; norm_num
  rw [e₁] at h₁; rw [e₂] at h₂
  have h₃ : n^(1/3:ℝ) ≤ n^(4/9:ℝ) := Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  linarith

private theorem high_term_bound {p s n t : ℝ} (hn : 1 ≤ n) (hp : 0 ≤ p) (hs : 0 ≤ s)
    (hpn : p ≤ n) (hsn : s ≤ n) (ht : t ≤ 512*n^(5/9:ℝ)) :
    bandHighTerm p s*t ≤ 1536*n^(17/9:ℝ) := by
  have hn' : 0 ≤ n := le_trans zero_le_one hn
  have h₁ : p^(2/3:ℝ)*s^(2/3:ℝ) ≤ n^(4/3:ℝ) := by
    calc
      _ ≤ n^(2/3:ℝ)*n^(2/3:ℝ) := by gcongr
      _ = _ := by rw [← Real.rpow_add_of_nonneg hn' (by norm_num) (by norm_num)]; norm_num
  have h₂ : n ≤ n^(4/3:ℝ) := by simpa using Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (1:ℝ) ≤ 4/3)
  calc
    _ ≤ bandHighTerm p s*(512*n^(5/9:ℝ)) := mul_le_mul_of_nonneg_left ht (by unfold bandHighTerm; positivity)
    _ ≤ (3*n^(4/3:ℝ))*(512*n^(5/9:ℝ)) := by apply mul_le_mul_of_nonneg_right _ (by positivity); unfold bandHighTerm; linarith
    _ = 1536*(n^(4/3:ℝ)*n^(5/9:ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add_of_nonneg hn' (by norm_num) (by norm_num)]; norm_num

/-- The local three-base bound with an explicit absolute constant. -/
theorem local_three_base_bound_explicit (P Y S : Finset Plane) (hP : NoFourCocircular P)
    (hYP : Y ⊆ P) (hSP : S ⊆ P) :
    (localThreeBaseCount P Y S : ℝ) ≤ 1000000000000000*((Y.card:ℝ)^(2/3:ℝ)*(S.card:ℝ)^(4/3:ℝ) + (S.card:ℝ)^2 + (P.card:ℝ)^(17/9:ℝ)) := by
  rcases P.card.eq_zero_or_pos with hn | hn
  · have hY : Y = ∅ := subset_empty.mp (card_eq_zero.mp hn ▸ hYP)
    simp [hY,localThreeBaseCount]; positivity
  let n : ℝ := P.card
  have hn' : 1 ≤ n := by dsimp [n]; exact_mod_cast hn
  have hn₀ : 0 ≤ n := le_trans zero_le_one hn'
  obtain ⟨j,hlo,hhi⟩ := carrier_cutoff hn'
  let u := 8*2^j
  let t := u^3
  let A := bandLowTerm Y.card S.card
  let B := bandHighTerm Y.card S.card
  let L := (S.offDiag.image baseCarrier).filter (fun l => t ≤ lineOccupancy S l)
  have hL : ProperLineFamily L := fun l hl => proper_base_carriers (Subset.rfl : S.offDiag ⊆ S.offDiag) l (mem_filter.mp hl).1
  have hu : 8 ≤ u := Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)
  have h80 : 80 ≤ t := by have := Nat.pow_le_pow_left hu 3; change 80 ≤ u^3; omega
  have hcut : (S.offDiag.filter fun ab => baseCarrier ab ∉ L) = lightPairs S t := by
    ext ab; simp only [lightPairs,L,mem_filter,mem_image]; constructor
    · rintro ⟨ha,hh⟩; exact ⟨ha,lt_of_not_ge (fun he => hh ⟨⟨ab,ha,rfl⟩,he⟩)⟩
    · rintro ⟨ha,hh⟩; exact ⟨ha,fun he => hh.not_ge he.2⟩
  have hsplit := local_three_base_carrier_split P Y S hSP L hL
  rw [hcut] at hsplit
  have h₁ : (localThreeBaseCount P Y S:ℝ) ≤ 2*sideCount P Y (lightPairs S t) + 2*(Y.card:ℝ)*(L.card:ℝ)^2 := by
    unfold sideCount; exact_mod_cast hsplit
  have h₂ : sideCount P Y (lightPairs S t) ≤ 80000000000*(A+B*(u:ℝ)^3) := light_pair_bound hP hSP Y j
  have hsn : (S.card:ℝ) ≤ n := by dsimp [n]; exact_mod_cast card_le_card hSP
  have hpn : (Y.card:ℝ) ≤ n := by dsimp [n]; exact_mod_cast card_le_card hYP
  have h₃ : (L.card:ℝ) ≤ 8192000*n^(4/9:ℝ) := by
    apply large_line_card hn' (Nat.cast_nonneg S.card) hsn (t := (u:ℝ)^3) hlo
    exact_mod_cast rich_line_count_bound S L hL h80 (fun l hl => (mem_filter.mp hl).2)
  have h₄ : B*(u:ℝ)^3 ≤ 1536*n^(17/9:ℝ) := high_term_bound hn' (Nat.cast_nonneg Y.card) (Nat.cast_nonneg S.card) hpn hsn hhi
  have h₅ : 2*(Y.card:ℝ)*(L.card:ℝ)^2 ≤ 2*8192000^2*n^(17/9:ℝ) := by
    calc
      _ ≤ 2*n*(8192000*n^(4/9:ℝ))^2 := by gcongr
      _ = 2*8192000^2*(n*(n^(4/9:ℝ))^2) := by ring
      _ = _ := by
        rw [← Real.rpow_mul_natCast hn₀]; nth_rw 1 [← Real.rpow_one n]
        rw [← Real.rpow_add_of_nonneg hn₀ (by norm_num) (by norm_num)]; norm_num
  have hA : 0 ≤ A := by dsimp [A,bandLowTerm]; positivity
  change _ ≤ 1000000000000000*(A+n^(17/9:ℝ))
  linarith only [h₁,h₂,h₄,h₅,hA,Real.rpow_nonneg hn₀ (17/9)]

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullUniform.lean` -/

/-! Uniform positive hull density for every fixed large sample size in a sparse-line,
near-extremal sequence of sets with no four cocircular sites. -/

namespace ErdosPinnedDistances
namespace HullSampling
open _root_.Finset _root_.Filter
open scoped _root_.Topology
noncomputable section
open Classical

def triangleConstant : ℝ := 1000000000000000

theorem irregular_fraction_simple (P : Finset Plane) (s k : ℕ) (hk : 3 ≤ k) (hn : k ≤ P.card)
    (hsize : 4 ≤ P.card) (hs : ∀ a ∈ P, ∀ b ∈ P, a ≠ b →
      (P.filter (fun c => Collinear ℝ ({a,b,c} : Set Plane))).card ≤ s) :
    (((P.powersetCard k).filter (fun R => ¬NoThreeCollinear R)).card : ℝ) / P.card.choose k ≤
      (48 * k.choose 3)*((s:ℝ)/P.card) := by
  have h1 := Nat.pow_le_choose (α := ℝ) 3 P.card
  have h2 : P.card ≤ 2*(P.card+1-3) := by omega
  have h3 := Nat.pow_le_pow_left h2 3
  have h3' : (P.card:ℝ)^3 ≤ 8*(((P.card+1-3:ℕ):ℝ)^3) := by
    exact_mod_cast (by simpa [mul_pow] using h3)
  have h4 : (P.card:ℝ)^3 ≤ 48*P.card.choose 3 := by
    rw [show P.card+1-3 = P.card-2 by omega] at h3'
    norm_num at h1
    nlinarith only [h1,h3']
  have hcp : (0:ℝ) < P.card.choose 3 := by exact_mod_cast Nat.choose_pos (hk.trans hn)
  have hn' : (0:ℝ) < P.card := by exact_mod_cast (show 0<P.card by omega)
  apply (irregular_fraction P s k hk hn hs).trans
  rw [← mul_div_assoc,div_le_div_iff₀ hcp hn']
  nlinarith only [mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ (s:ℝ)*(k.choose 3))]

/-- Affine frame choices used in the farthest-site construction disappear from the
proportion statement. The conclusion also uses the proved local incidence estimate. -/
theorem finite_hull_fraction (P : Finset Plane) (hc : NoFourCocircular P) (m s : ℕ)
    (hm : 14 ≤ m) (hn : 32*m ≤ P.card)
    (hs : ∀ a ∈ P, ∀ b ∈ P, a ≠ b →
      (P.filter (fun c => Collinear ℝ ({a,b,c} : Set Plane))).card ≤ s)
    (herr : (m:ℝ)*(exceptionalPairs P/(P.card:ℝ)^2 + triangleConstant*(152*(2*m)*(P.card:ℝ)^(-1/9:ℝ)) +
      (48*(2*m).choose 3)*((s:ℝ)/P.card)) ≤ 1/32) :
    (1/(64*triangleConstant*(152*4^7*24)))^3 ≤ hullFraction P m := by
  obtain ⟨e,K,hframe,hx,hy⟩ := generic_frame P
  let Q := transform e P
  have hq : NoFourCocircular Q := transform_nofour e hc
  have hcard : Q.card = P.card := card_map ..
  have hloc : LocalTriangleBound Q triangleConstant :=
    fun Y hY B hB => local_three_base_bound_explicit Q Y B hq hY hB
  have hirr := irregular_fraction_simple P s (2*m) (by omega) (by omega) (by omega) hs
  rw [← transform_hull_fraction e]
  apply positive_hull_fraction Q K triangleConstant hq hframe hx hy (by norm_num [triangleConstant])
    hloc m hm (hcard ▸ hn)
  rw [hcard,transform_exceptional,transform_irregular]
  exact (mul_le_mul_of_nonneg_left (add_le_add_right hirr _) (Nat.cast_nonneg _)).trans herr

/-- Fixed sample size first, ambient cardinality tending to infinity second. The single
positive lower bound is uniform over every m ≥ 14 and every sequence satisfying the hypotheses. -/
theorem eventual_hull_fraction :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (P : ℕ → Finset Plane) (s : ℕ → ℕ),
      (∀ n, NoFourCocircular (P n)) →
      (∀ n, ∀ a ∈ P n, ∀ b ∈ P n, a ≠ b →
        ((P n).filter (fun c => Collinear ℝ ({a,b,c} : Set Plane))).card ≤ s n) →
      Tendsto (fun n => (P n).card) atTop atTop →
      Tendsto (fun n => exceptionalPairs (P n)/((P n).card:ℝ)^2) atTop (𝓝 0) →
      Tendsto (fun n => (s n:ℝ)/(P n).card) atTop (𝓝 0) →
      ∀ m : ℕ, 14 ≤ m → ∀ᶠ n in atTop, δ ≤ hullFraction (P n) m := by
  refine ⟨(1/(64*triangleConstant*(152*4^7*24)))^3,by norm_num [triangleConstant],?_⟩
  intro P s hc hs hn he hline m hm
  have hnR : Tendsto (fun n => ((P n).card:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have ht : Tendsto (fun n => ((P n).card:ℝ)^(-1/9:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_div] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/9)).comp hnR
  have he' := ((he.add ((ht.const_mul (152*(2*m:ℝ))).const_mul triangleConstant)).add
    (hline.const_mul (48*((2*m).choose 3:ℝ)))).const_mul (m:ℝ)
  simp only [mul_zero,add_zero] at he'
  filter_upwards [hn.eventually_ge_atTop (32*m), he'.eventually_le_const (by norm_num : (0:ℝ)<1/32)]
    with n hsize herr
  exact finite_hull_fraction (P n) (hc n) m (s n) hm hsize (hs n) herr

end
end HullSampling
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullSectors.lean` -/

/-! Eight supporting-normal sectors give eight coordinatewise chain orders on the hull. -/

namespace ErdosPinnedDistances
namespace HullSampling
open _root_.Finset _root_.Set
noncomputable section
open Classical

abbrev Vec := ℝ × ℝ

/-- Successive adjacent pairs of normals in an octagonal fan. -/
def sectorNormals : Fin 8 → Vec × Vec :=
  ![((1,0),(1,1)),((1,1),(0,1)),((0,1),(-1,1)),((-1,1),(-1,0)),
    ((-1,0),(-1,-1)),((-1,-1),(0,-1)),((0,-1),(1,-1)),((1,-1),(1,0))]

def project (v : Vec) (p : Plane) := v.1*p 0 + v.2*p 1

/-- The two rank coordinates defining the double sector use opposite signs on adjacent normals. -/
def sectorRanks (frame : Plane ≃ₗ[ℝ] Plane) (i : Fin 8) (p : Plane) : ℝ × ℝ :=
  (project (sectorNormals i).1 (frame p), -project (sectorNormals i).2 (frame p))

def sectorComparable (frame : Plane ≃ₗ[ℝ] Plane) (i : Fin 8) (p q : Plane) : Prop :=
  sectorRanks frame i p ≤ sectorRanks frame i q ∨ sectorRanks frame i q ≤ sectorRanks frame i p

private theorem octants (a b : ℝ) : ∃ (i : Fin 8) (r s : ℝ), 0 ≤ r ∧ 0 ≤ s ∧
    a = r*(sectorNormals i).1.1 + s*(sectorNormals i).2.1 ∧
    b = r*(sectorNormals i).1.2 + s*(sectorNormals i).2.2 := by
  rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
  · rcases le_or_gt b a with h | h
    · exact ⟨0,a-b,b,by linarith,hb,by norm_num [sectorNormals],by norm_num [sectorNormals]⟩
    · exact ⟨1,a,b-a,ha,by linarith,by norm_num [sectorNormals],by norm_num [sectorNormals]⟩
  · rcases le_or_gt (-b) a with h | h
    · exact ⟨7,-b,a+b,by linarith,by linarith,by norm_num [sectorNormals],by norm_num [sectorNormals]⟩
    · exact ⟨6,-a-b,a,by linarith,ha,by norm_num [sectorNormals],by norm_num [sectorNormals]⟩
  · rcases le_or_gt (-a) b with h | h
    · exact ⟨2,a+b,-a,by linarith,by linarith,by norm_num [sectorNormals],by norm_num [sectorNormals]⟩
    · exact ⟨3,b,-a-b,hb,by linarith,by norm_num [sectorNormals],by norm_num [sectorNormals]⟩
  · rcases le_or_gt a b with h | h
    · exact ⟨4,b-a,-b,by linarith,by linarith,by norm_num [sectorNormals],by norm_num [sectorNormals]⟩
    · exact ⟨5,-a,a-b,by linarith,by linarith,by norm_num [sectorNormals],by norm_num [sectorNormals]⟩

private theorem exposing_form (S : Finset Plane) {x : Plane} (hx : x ∈ hullVertices S) :
    ∃ f : Plane →L[ℝ] ℝ, ∀ y ∈ S, y ≠ x → f y < f x := by
  have he := (mem_filter.mp hx).2
  have h := (convex_convexHull ℝ (S : Set Plane)).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp he
  have hsub : (S.erase x : Set Plane) ⊆ convexHull ℝ (S : Set Plane) \ {x} := by
    intro y hy
    obtain ⟨hn,hs⟩ := mem_erase.mp hy
    exact ⟨subset_convexHull ℝ _ hs,hn⟩
  have hno : x ∉ convexHull ℝ (S.erase x : Set Plane) := fun hx => h.2 ((convexHull_mono hsub) hx)
  obtain ⟨f,t,hlo,hhi⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (S.erase x : Set Plane)) ((S.erase x).finite_toSet.isClosed_convexHull ℝ) hno
  exact ⟨f,fun y hy hne => (hlo y (subset_convexHull ℝ _ (mem_erase_of_ne_of_mem hne hy))).trans hhi⟩

private theorem form_coords (frame : Plane ≃ₗ[ℝ] Plane) (f : Plane →L[ℝ] ℝ) :
    ∃ a b : ℝ, ∀ x, f x = a*(frame x) 0+b*(frame x) 1 := by
  let g := f.toLinearMap.comp frame.symm.toLinearMap
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  refine ⟨g (e 0),g (e 1),?_⟩
  intro x
  have h := congrArg g (e.toBasis.sum_repr (frame x))
  simp only [Fin.sum_univ_two,map_add,map_smul,smul_eq_mul] at h
  change (frame x) 0*g (e 0)+(frame x) 1*g (e 1) = g (frame x) at h
  have hg : g (frame x) = f x := by simp [g]
  rw [← hg,← h]; ring

def exposedSector (S : Finset Plane) (frame : Plane ≃ₗ[ℝ] Plane) (i : Fin 8) : Finset Plane :=
  (hullVertices S).filter fun x => ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ ∀ y ∈ S, y ≠ x →
    r*(sectorRanks frame i y).1 - s*(sectorRanks frame i y).2 <
    r*(sectorRanks frame i x).1 - s*(sectorRanks frame i x).2

theorem hull_sector_cover (S : Finset Plane) (frame : Plane ≃ₗ[ℝ] Plane) :
    hullVertices S ⊆ univ.biUnion (exposedSector S frame) := by
  intro x hx
  obtain ⟨f,hf⟩ := exposing_form S hx
  obtain ⟨a,b,hab⟩ := form_coords frame f
  obtain ⟨i,r,s,hr,hs,ha,hb⟩ := octants a b
  refine mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hx,r,s,hr,hs,?_⟩⟩
  intro y hy hne
  have h := hf y hy hne
  rw [hab,hab,ha,hb] at h
  dsimp [sectorRanks,project]
  linarith only [h]

theorem exposed_sector_chain (S : Finset Plane) (frame : Plane ≃ₗ[ℝ] Plane) (i : Fin 8) :
    ∀ x ∈ exposedSector S frame i, ∀ y ∈ exposedSector S frame i, sectorComparable frame i x y := by
  intro x hx y hy
  obtain ⟨hxH,r,s,hr,hs,hx⟩ := mem_filter.mp hx
  obtain ⟨hyH,r',s',hr',hs',hy⟩ := mem_filter.mp hy
  by_cases hxy : x=y
  · simp [hxy,sectorComparable]
  have h₁ := hx y (mem_filter.mp hyH).1 (Ne.symm hxy)
  have h₂ := hy x (mem_filter.mp hxH).1 hxy
  change ((_ ≤ _) ∧ (_ ≤ _)) ∨ ((_ ≤ _) ∧ (_ ≤ _))
  by_contra! h
  rcases le_total (sectorRanks frame i x).1 (sectorRanks frame i y).1 with H | H
  · have H' := (h.1 H).le
    linarith [mul_le_mul_of_nonneg_left H hr,mul_le_mul_of_nonneg_left H' hs]
  · have H' := (h.2 H).le
    linarith [mul_le_mul_of_nonneg_left H hr',mul_le_mul_of_nonneg_left H' hs']

theorem hull_le_sum_sector (S : Finset Plane) (frame : Plane ≃ₗ[ℝ] Plane) :
    (hullVertices S).card ≤ ∑ i : Fin 8, (exposedSector S frame i).card :=
  (Finset.card_le_card (hull_sector_cover S frame)).trans card_biUnion_le

end
end HullSampling
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullChains.lean` -/

/-! Transfer the uniform convex-hull density to the longest comparable subsequence of
independently sampled site labels, with a single sector at unbounded sample sizes. -/

namespace ErdosPinnedDistances
namespace HullSampling
open _root_.Finset _root_.Filter
open scoped _root_.Topology
noncomputable section
open Classical

def longestSectorChain (frame : Plane ≃ₗ[ℝ] Plane) (i : Fin 8) {m : ℕ} (v : Fin m → Plane) : ℕ :=
  (univ.powerset.filter fun T : Finset (Fin m) =>
    ∀ j ∈ T, ∀ k ∈ T, sectorComparable frame i (v j) (v k)).sup card

theorem selected_sector_chain (frame : Plane ≃ₗ[ℝ] Plane) (i : Fin 8) {m : ℕ} (v : Fin m → Plane) :
    ∃ T : Finset (Fin m), T.card = longestSectorChain frame i v ∧
      ∀ j ∈ T, ∀ k ∈ T, sectorComparable frame i (v j) (v k) := by
  let C := univ.powerset.filter fun T : Finset (Fin m) =>
    ∀ j ∈ T, ∀ k ∈ T, sectorComparable frame i (v j) (v k)
  have h : C.Nonempty := ⟨∅,by simp [C]⟩
  obtain ⟨T,hT,he⟩ := exists_mem_eq_sup' h card
  exact ⟨T,he.symm.trans (sup'_eq_sup h _),(mem_filter.mp hT).2⟩

theorem exposed_le_longest (frame : Plane ≃ₗ[ℝ] Plane) (i : Fin 8) {m : ℕ} (v : Fin m → Plane) :
    (exposedSector (sampleSites v) frame i).card ≤ longestSectorChain frame i v := by
  let E := exposedSector (sampleSites v) frame i
  let T := univ.filter (v · ∈ E)
  have hsub : E ⊆ T.image v := by
    intro z hz
    have hs := (mem_filter.mp (mem_filter.mp hz).1).1
    obtain ⟨j,_,rfl⟩ := mem_image.mp hs
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hz⟩,rfl⟩
  have hcard : E.card ≤ T.card := (Finset.card_le_card hsub).trans card_image_le
  apply hcard.trans
  apply Finset.le_sup (f := card)
  apply mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),?_⟩
  intro j hj k hk
  exact exposed_sector_chain _ frame i _ (mem_filter.mp hj).2 _ (mem_filter.mp hk).2

theorem expected_sector_chain (P : Finset Plane) (frame : Plane ≃ₗ[ℝ] Plane) (m : ℕ)
    (hm : 0 < m) (hn : 2*m^2 ≤ P.card) :
    ∃ i : Fin 8, hullFraction P m / 16 ≤
      independentAverage P m (fun v => (longestSectorChain frame i v : ℝ)) / m := by
  let f (i : Fin 8) (S : Finset Plane) : ℝ := (exposedSector S frame i).card
  let h (S : Finset Plane) : ℝ := (hullVertices S).card
  let g (i : Fin 8) := independentAverage P m (fun v => (longestSectorChain frame i v : ℝ))
  have h₁ : sampleAverage P m h ≤ ∑ i, sampleAverage P m (f i) := by
    unfold sampleAverage
    rw [← sum_div,sum_comm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro S _
    dsimp [f,h]
    exact_mod_cast hull_le_sum_sector S frame
  have h₂ (i : Fin 8) : sampleAverage P m (f i)/2 ≤ g i := by
    apply (half_average_independent P m hm hn (f i) (fun _ => Nat.cast_nonneg _)).trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro v _
    dsimp only [f]
    exact_mod_cast exposed_le_longest frame i (fun j => ((v j : P) : Plane))
  obtain ⟨i,_,hi⟩ := univ.exists_max_image g univ_nonempty
  have h₃ : ∑ j, sampleAverage P m (f j)/2 ≤ 8*g i := by
    apply (sum_le_sum (fun j _ => (h₂ j).trans (hi j (mem_univ j)))).trans_eq
    simp
  rw [← sum_div] at h₃
  refine ⟨i,?_⟩
  change (sampleAverage P m h/m)/16 ≤ g i/m
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [div_right_comm,div_le_div_iff_of_pos_right hm']
  linarith

/-- One sector works along unbounded sample sizes and, for each of them, along
unbounded ambient configurations. The fraction and sector frame are uniform. -/
theorem frequently_expected_chain :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (P : ℕ → Finset Plane) (s : ℕ → ℕ),
      (∀ n, NoFourCocircular (P n)) →
      (∀ n, ∀ a ∈ P n, ∀ b ∈ P n, a ≠ b →
        ((P n).filter (fun c => Collinear ℝ ({a,b,c} : Set Plane))).card ≤ s n) →
      Tendsto (fun n => (P n).card) atTop atTop →
      Tendsto (fun n => exceptionalPairs (P n)/((P n).card:ℝ)^2) atTop (𝓝 0) →
      Tendsto (fun n => (s n:ℝ)/(P n).card) atTop (𝓝 0) →
      ∀ frame : Plane ≃ₗ[ℝ] Plane, ∃ i : Fin 8, ∃ᶠ m in atTop, ∃ᶠ n in atTop,
        δ ≤ independentAverage (P n) m (fun v => (longestSectorChain frame i v : ℝ)) / m := by
  obtain ⟨δ,hδ,H⟩ := eventual_hull_fraction
  refine ⟨δ/16,by positivity,?_⟩
  intro P s hP hs hn he hl frame
  apply Filter.frequently_exists.mp
  apply Filter.Eventually.frequently
  filter_upwards [eventually_ge_atTop 14] with m hm
  apply Filter.frequently_exists.mp
  apply Filter.Eventually.frequently
  filter_upwards [H P s hP hs hn he hl m hm,hn.eventually_ge_atTop (2*m^2)] with n hlow hsize
  obtain ⟨i,hi⟩ := expected_sector_chain (P n) frame m (by omega) hsize
  exact ⟨i,(div_le_div_of_nonneg_right hlow (by norm_num)).trans hi⟩

end
end HullSampling
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceWeakEmpirical.lean` -/

/-! Uniform sampling of a finite indexed family, allowing repeated values. -/

namespace ErdosPinnedDistances
open _root_.Finset _root_.MeasureTheory
open scoped _root_.ENNReal BoundedContinuousFunction
noncomputable section
open Classical

def empirical {I X : Type*} [MeasurableSpace X] (S : Finset I) (hS : S.Nonempty)
    (g : I → X) : ProbabilityMeasure X :=
  ⟨(S.card : ℝ≥0∞)⁻¹ • ∑ i ∈ S, Measure.dirac (g i), ⟨by
    rw [Measure.smul_apply,Measure.finsetSum_apply]
    simp [smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast card_ne_zero.mpr hS) (by simp)⟩⟩

theorem empirical_integral {I X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (S : Finset I) (hS : S.Nonempty) (g : I → X) (f : X → ℝ) :
    ∫ x, f x ∂(empirical S hS g : Measure X) = (∑ i ∈ S, f (g i)) / S.card := by
  change (∫ x, f x ∂((S.card : ℝ≥0∞)⁻¹ • ∑ i ∈ S, Measure.dirac (g i))) = _
  rw [integral_smul_measure,integral_finsetSum_measure (fun i _ => integrable_dirac (by simp))]
  simp [div_eq_mul_inv,mul_comm]

theorem empirical_prod_integral {I X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [TopologicalSpace X] [BorelSpace X] [SecondCountableTopology X]
    (S : Finset I) (hS : S.Nonempty) (g : I → X) (f : X × X →ᵇ ℝ) :
    ∫ z, f z ∂((empirical S hS g : Measure X).prod (empirical S hS g : Measure X)) =
      (∑ x ∈ S, ∑ y ∈ S, f (g x,g y)) / (S.card : ℝ)^2 := by
  rw [integral_prod (μ := (empirical S hS g : Measure X)) (ν := (empirical S hS g : Measure X)) f (f.integrable _)]
  rw [empirical_integral]
  simp_rw [empirical_integral S hS g (fun y => f (_,y))]
  rw [← sum_div]
  ring

theorem empirical_apply {I X : Type*} [MeasurableSpace X] (S : Finset I)
    (hS : S.Nonempty) (g : I → X) (B : Set X) (hB : MeasurableSet B) :
    (empirical S hS g : Measure X) B = ((S.filter (fun i => g i ∈ B)).card : ℝ≥0∞) / S.card := by
  change ((S.card : ℝ≥0∞)⁻¹ • ∑ i ∈ S, Measure.dirac (g i)) B = _
  rw [Measure.smul_apply,Measure.finsetSum_apply]
  simp only [Measure.dirac_apply' _ hB,Set.indicator_apply,Pi.one_apply,smul_eq_mul,
    sum_boole,div_eq_mul_inv]
  rw [mul_comm]

theorem empirical_ae {I X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (S : Finset I) (hS : S.Nonempty) (g : I → X) {p : X → Prop}
    (hp : ∀ i ∈ S, p (g i)) : ∀ᵐ x ∂(empirical S hS g : Measure X), p x := by
  change ∀ᵐ x ∂((S.card : ℝ≥0∞)⁻¹ • ∑ i ∈ S, Measure.dirac (g i)), p x
  apply Measure.ae_smul_measure
  rw [ae_finsetSum_measure_iff]
  exact fun i hi => by simpa using hp i hi

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullProduct.lean` -/

/-! Independent uniform sampling of site labels is integration against the product of
the empirical site laws, including when multiple labels are mapped to one value. -/

namespace ErdosPinnedDistances
namespace HullSampling
open _root_.Finset _root_.MeasureTheory
open scoped _root_.ENNReal
noncomputable section
open Classical

theorem empirical_product_law {A X : Type*} [Fintype A] [Nonempty A] [MeasurableSpace X]
    (m : ℕ) (g : A → X) :
    Measure.pi (fun _ : Fin m => (empirical univ univ_nonempty g : Measure X)) =
      (empirical (univ : Finset (Fin m → A)) univ_nonempty (fun v i => g (v i)) : Measure _) := by
  apply Measure.pi_eq
  intro s hs
  rw [empirical_apply _ _ _ _ (MeasurableSet.univ_pi hs)]
  have hR : ∀ i, (empirical univ univ_nonempty g : Measure X) (s i) =
      ((univ.filter (fun a : A => g a ∈ s i)).card : ℝ≥0∞)/Fintype.card A := by
    intro i
    simpa using empirical_apply univ univ_nonempty g (s i) (hs i)
  simp_rw [hR]
  have hset : univ.filter (fun v : Fin m → A => (fun i => g (v i)) ∈ Set.univ.pi s) =
      Fintype.piFinset (fun i => univ.filter (fun a : A => g a ∈ s i)) := by
    ext v; simp
  rw [hset,Fintype.card_piFinset,Nat.cast_prod]
  simp only [card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,div_eq_mul_inv,prod_mul_distrib,
    prod_const]
  congr 1
  simpa only [ENNReal.rpow_natCast] using (ENNReal.inv_rpow (Fintype.card A) (m:ℝ)).symm

theorem independentAverage_integral {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (P : Finset Plane) (hp : P.Nonempty) (m : ℕ) (g : Plane → X) (f : (Fin m → X) → ℝ) :
    independentAverage P m (fun v => f (fun i => g (v i))) =
      ∫ v, f v ∂(Measure.pi (fun _ : Fin m => (empirical P hp g : Measure X))) := by
  let : Nonempty P := hp.to_subtype
  have he : (empirical P hp g : Measure X) =
      (empirical (univ : Finset P) univ_nonempty (fun a => g (a : Plane)) : Measure X) := by
    apply Measure.ext
    intro B hB
    rw [empirical_apply _ _ _ _ hB,empirical_apply _ _ _ _ hB]
    simp only [card_univ,Fintype.card_coe]
    congr 2
    symm
    exact card_bij (fun a _ => (a : Plane)) (fun a ha => mem_filter.mpr ⟨a.2,(mem_filter.mp ha).2⟩)
      (fun _ _ _ _ h => Subtype.ext h) (fun b hb => ⟨⟨b,(mem_filter.mp hb).1⟩,
        mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2⟩,rfl⟩)
  simp_rw [he]
  rw [empirical_product_law,empirical_integral]
  simp [independentAverage]

end
end HullSampling
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullPortmanteau.lean` -/

/-! Upper semicontinuity of the expected largest chain in a fixed sample. -/

namespace ErdosPinnedDistances.HullSampling
open _root_.Finset _root_.MeasureTheory _root_.Filter
open scoped _root_.ENNReal _root_.Topology
noncomputable section
open Classical

def chainLength {X : Type*} (R : Set (X × X)) {m : ℕ} (v : Fin m → X) : ℕ :=
  (univ.powerset.filter fun T : Finset (Fin m) =>
    ∀ j ∈ T, ∀ k ∈ T, (v j,v k) ∈ R).sup card

theorem selected_chain {X : Type*} (R : Set (X × X)) {m : ℕ} (v : Fin m → X) :
    ∃ T : Finset (Fin m), T.card = chainLength R v ∧ ∀ j ∈ T, ∀ k ∈ T, (v j,v k) ∈ R := by
  let C := univ.powerset.filter fun T : Finset (Fin m) => ∀ j ∈ T, ∀ k ∈ T, (v j,v k) ∈ R
  have h : C.Nonempty := ⟨∅,by simp [C]⟩
  obtain ⟨T,hT,he⟩ := exists_mem_eq_sup' h card
  exact ⟨T,he.symm.trans (sup'_eq_sup h _),(mem_filter.mp hT).2⟩

theorem chainLength_le {X : Type*} (R : Set (X × X)) {m : ℕ} (v : Fin m → X) :
    chainLength R v ≤ m := by
  obtain ⟨T,hT,_⟩ := selected_chain R v
  rw [← hT]
  simpa using T.card_le_univ

theorem isClosed_chainLength_ge {X : Type*} [TopologicalSpace X] {R : Set (X × X)}
    (hR : IsClosed R) (m k : ℕ) : IsClosed {v : Fin m → X | k ≤ chainLength R v} := by
  let C := (univ : Finset (Finset (Fin m))).filter (k ≤ ·.card)
  have he : {v : Fin m → X | k ≤ chainLength R v} = ⋃ T ∈ C,
      ⋂ j ∈ T, ⋂ b ∈ T, (fun v : Fin m → X => (v j,v b)) ⁻¹' R := by
    ext v
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_iInter,Set.mem_preimage]
    constructor
    · intro h
      obtain ⟨T,hT,hchain⟩ := selected_chain R v
      exact ⟨T,mem_filter.mpr ⟨mem_univ _,hT ▸ h⟩,hchain⟩
    · rintro ⟨T,hT,hchain⟩
      apply (mem_filter.mp hT).2.trans
      exact Finset.le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hchain⟩)
  rw [he]
  exact isClosed_biUnion_finset fun T _ => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_iInter fun b => isClosed_iInter fun _ =>
      hR.preimage ((continuous_apply j).prodMk (continuous_apply b))

theorem chainLength_layer {X : Type*} (R : Set (X × X)) {m : ℕ} (v : Fin m → X) :
    (chainLength R v : ℝ) = ∑ k ∈ range m,
      ({w : Fin m → X | k+1 ≤ chainLength R w} : Set _).indicator 1 v := by
  let l := chainLength R v
  have hle : l ≤ m := chainLength_le R v
  have he : (range m).filter (fun k => k+1 ≤ l) = range l := by ext k; simp; omega
  simp only [Set.indicator_apply,Set.mem_ofPred_eq,Pi.one_apply]
  change (l : ℝ) = ∑ k ∈ range m, if k+1 ≤ l then 1 else 0
  rw [← sum_filter,he]
  simp

theorem integral_chainLength {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] {R : Set (X × X)} (hR : IsClosed R) (m : ℕ)
    (μ : Measure (Fin m → X)) [IsFiniteMeasure μ] :
    (∫ v, (chainLength R v : ℝ) ∂μ) = ∑ k ∈ range m, μ.real {v | k+1 ≤ chainLength R v} := by
  simp_rw [chainLength_layer R]
  rw [integral_finsetSum]
  · exact sum_congr rfl fun k _ => integral_indicator_one (isClosed_chainLength_ge hR m (k+1)).measurableSet
  · exact fun k _ => (integrable_const (1:ℝ)).indicator (isClosed_chainLength_ge hR m (k+1)).measurableSet

theorem closed_expected_chain_limit {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {R : Set (X × X)} (hR : IsClosed R) {m : ℕ}
    {μ : ProbabilityMeasure (Fin m → X)} {μs : ℕ → ProbabilityMeasure (Fin m → X)}
    (hw : Tendsto μs atTop (𝓝 μ)) {c : ℝ}
    (hc : ∃ᶠ n in atTop, c ≤ ∫ v, (chainLength R v : ℝ) ∂(μs n : Measure (Fin m → X))) :
    c ≤ ∫ v, (chainLength R v : ℝ) ∂(μ : Measure (Fin m → X)) := by
  simp_rw [integral_chainLength hR] at hc ⊢
  apply le_of_forall_pos_le_add
  intro ε hε
  let e := ε/(m+1)
  have he : 0 < e := by dsimp [e]; positivity
  have step (k : ℕ) : ∀ᶠ n in atTop,
      (μs n : Measure (Fin m → X)).real {v | k+1 ≤ chainLength R v} ≤
        (μ : Measure (Fin m → X)).real {v | k+1 ≤ chainLength R v} + e := by
    let B := {v : Fin m → X | k+1 ≤ chainLength R v}
    have Hu := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hw (isClosed_chainLength_ge hR m (k+1))
    have H := Hu.trans_lt (ENNReal.lt_add_right (measure_ne_top (μ : Measure (Fin m → X)) B) (ENNReal.ofReal_pos.mpr he).ne')
    filter_upwards [Filter.eventually_lt_of_limsup_lt H] with n hn
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,ENNReal.ofReal_ne_top⟩) hn.le
    rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal he.le] at h
  obtain ⟨n,hl,hu⟩ := (hc.and_eventually ((range m).eventually_all.mpr fun k _ => step k)).exists
  refine hl.trans ((sum_le_sum hu).trans ?_)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  apply add_le_add_right
  dsimp [e]
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ) < m+1)]
  nlinarith

end
end ErdosPinnedDistances.HullSampling

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullProductWeak.lean` -/

/-! A fixed number of independent copies varies continuously with its common law. -/

namespace ErdosPinnedDistances.HullSampling
open _root_.MeasureTheory _root_.Filter
noncomputable section

def sampleLaw {X : Type*} [MeasurableSpace X] (m : ℕ) (ρ : ProbabilityMeasure X) :
    ProbabilityMeasure (Fin m → X) := ⟨Measure.pi (fun _ : Fin m => (ρ : Measure X)),inferInstance⟩

theorem continuous_sampleLaw {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (m : ℕ) : Continuous (sampleLaw (X := X) m) := by
  induction m with
  | zero =>
    have h0 (ρ : ProbabilityMeasure X) : sampleLaw 0 ρ =
        (⟨Measure.dirac (Fin.elim0 : Fin 0 → X),inferInstance⟩ : ProbabilityMeasure _) := by
      apply Subtype.ext
      apply Measure.ext
      intro s _
      rcases Set.eq_empty_or_nonempty s with rfl | ⟨v,hv⟩
      · simp
      · have hs : s = Set.univ := Set.eq_univ_of_forall fun x => Subsingleton.elim v x ▸ hv
        simp [hs]
    rw [show sampleLaw (X := X) 0 = _ from funext h0]
    exact continuous_const
  | succ m ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => X) 0).symm
    have he : Continuous (e : (X × (Fin m → X)) → (Fin (m+1) → X)) := by
      apply continuous_pi
      apply (Fin.forall_iff_succAbove (P := fun i => Continuous (fun a => e a i)) 0).2
      constructor
      · simpa [e] using (continuous_fst : Continuous (Prod.fst : X × (Fin m → X) → X))
      · intro j
        simpa [e,Function.comp_def] using (continuous_apply j).comp (continuous_snd : Continuous (Prod.snd : X × (Fin m → X) → _))
    have hl (ρ : ProbabilityMeasure X) : sampleLaw (m+1) ρ = (ρ.prod (sampleLaw m ρ)).map e := by
      apply Subtype.ext
      exact ((measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => (ρ : Measure X)) 0).symm).map_eq.symm
    have hc := (ProbabilityMeasure.continuous_map he).comp
      (ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk ih))
    rw [show sampleLaw (X := X) (m+1) = _ from funext hl]
    exact hc

end
end ErdosPinnedDistances.HullSampling

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullRankBridge.lean` -/

/-! Positive expected chains in fixed independent samples from the limiting rank law. -/

namespace ErdosPinnedDistances.HullSampling
open _root_.Finset _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology
noncomputable section
open Classical

theorem empirical_sector_integral {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (P : Finset Plane) (hp : P.Nonempty) (frame : Plane ≃ₗ[ℝ] Plane) (i : Fin 8) (m : ℕ)
    (g : Plane → X) (R : Set (X × X))
    (h : ∀ a ∈ P, ∀ b ∈ P, sectorComparable frame i a b → (g a,g b) ∈ R) :
    independentAverage P m (fun v => (longestSectorChain frame i v : ℝ)) ≤
      ∫ v, (chainLength R v : ℝ) ∂(sampleLaw m (empirical P hp g) : Measure (Fin m → X)) := by
  change _ ≤ ∫ v, (chainLength R v : ℝ) ∂(Measure.pi (fun _ : Fin m => (empirical P hp g : Measure X)))
  rw [← independentAverage_integral]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro v _
  apply Nat.cast_le.mpr
  obtain ⟨T,he,hT⟩ := selected_sector_chain frame i (fun j => (v j : Plane))
  rw [← he]
  exact Finset.le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
    fun j hj k hk => h _ (v j).2 _ (v k).2 (hT j hj k hk)⟩)

/-- The constants and frequently used sector are independent of the fixed sample size.
Only the sector relations on the empirical sites and their closed extensions are needed. -/
theorem frequent_limit_rank_chain {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (P : ℕ → Finset Plane) (s : ℕ → ℕ) (hp : ∀ n, (P n).Nonempty),
      (∀ n, NoFourCocircular (P n)) →
      (∀ n, ∀ a ∈ P n, ∀ b ∈ P n, a ≠ b →
        ((P n).filter (fun c => Collinear ℝ ({a,b,c} : Set Plane))).card ≤ s n) →
      Tendsto (fun n => (P n).card) atTop atTop →
      Tendsto (fun n => exceptionalPairs (P n)/((P n).card:ℝ)^2) atTop (𝓝 0) →
      Tendsto (fun n => (s n:ℝ)/(P n).card) atTop (𝓝 0) →
      ∀ (frame : Plane ≃ₗ[ℝ] Plane) (R : Fin 8 → Set (X × X)) (g : ℕ → Fin 8 → Plane → X)
        (ρ : Fin 8 → ProbabilityMeasure X), (∀ i, IsClosed (R i)) →
      (∀ n i, ∀ a ∈ P n, ∀ b ∈ P n, sectorComparable frame i a b →
        (g n i a,g n i b) ∈ R i) →
      (∀ i, Tendsto (fun n => empirical (P n) (hp n) (g n i)) atTop (𝓝 (ρ i))) →
      ∃ i : Fin 8, ∃ᶠ m in atTop, δ * m ≤
        ∫ v, (chainLength (R i) v : ℝ) ∂(sampleLaw m (ρ i) : Measure (Fin m → X)) := by
  obtain ⟨δ,hδ,H⟩ := frequently_expected_chain
  refine ⟨δ,hδ,?_⟩
  intro P s hp hP hs hn he hl frame R g ρ hR hg hw
  obtain ⟨i,hi⟩ := H P s hP hs hn he hl frame
  refine ⟨i,(hi.and_eventually (eventually_ge_atTop 1)).mono ?_⟩
  rintro m ⟨hm,hmpos⟩
  apply closed_expected_chain_limit (hR i) ((continuous_sampleLaw m).continuousAt.tendsto.comp (hw i))
  apply hm.mono
  intro n h
  exact ((le_div_iff₀ (show (0:ℝ) < m by exact_mod_cast (show 0 < m by omega))).mp h).trans
    (empirical_sector_integral _ (hp n) frame i m (g n i) (R i) (hg n i))

end
end ErdosPinnedDistances.HullSampling

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullRankInterval.lean` -/

/-! A linearly ordered, uniform rank splits its interval at the masses of spatial fibers. -/

namespace ErdosPinnedDistances.HullSampling
open _root_.MeasureTheory _root_.Filter _root_.Set
noncomputable section

/-- Lebesgue probability on the interval beginning at `a` with positive length `p`. -/
def uniformRankInterval (a p : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1/p) • volume.restrict (Icc a (a+p))

private theorem rankInterval_cdf (a : ℝ) {p u : ℝ} (hp : 0 < p) (hu : u ∈ Icc a (a+p)) :
    (uniformRankInterval a p).real (Iic u) = (u-a)/p ∧
    (uniformRankInterval a p).real (Iio u) = (u-a)/p := by
  have hc : Iic u ∩ Icc a (a+p) = Icc a u := by ext x; simp; grind
  have ho : Iio u ∩ Icc a (a+p) = Ico a u := by ext x; simp; grind
  simp only [uniformRankInterval,measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/p),measureReal_restrict_apply measurableSet_Iic,
    measureReal_restrict_apply measurableSet_Iio,hc,ho,Real.volume_real_Icc_of_le hu.1]
  have H : volume.real (Ico a u) = u-a := by
    simp [measureReal_def,Real.volume_Ico,ENNReal.toReal_ofReal (sub_nonneg.mpr hu.1)]
  rw [H]
  constructor <;> ring

private theorem rankInterval_ae (a p : ℝ) : Icc a (a+p) ∈ ae (uniformRankInterval a p) := by
  rw [mem_ae_iff,uniformRankInterval]
  simp [Measure.restrict_apply measurableSet_Icc.compl]

theorem rankInterval_fiber {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {U V : Ω → ℝ} (hU : Measurable U) (hV : Measurable V) {a p : ℝ} (hp : 0 < p)
    (hu : μ.map U = uniformRankInterval a p)
    (hord : ∀ᵐ q ∂μ.prod μ, (V q.1 < V q.2 → U q.1 ≤ U q.2) ∧ (V q.2 < V q.1 → U q.2 ≤ U q.1))
    (t : ℝ) {E : Set Ω} (hE : E =ᵐ[μ] {x | V x = t}) :
    let b := a + p*μ.real {x | V x < t}
    let q := p*μ.real E
    Icc b (b+q) ⊆ Icc a (a+p) ∧
      (μ.restrict E).map U = ENNReal.ofReal (1/p) • volume.restrict (Icc b (b+q)) := by
  let L := {x | V x < t}
  let F := {x | V x = t}
  let K := {x | V x ≤ t}
  let b := a + p*μ.real L
  let q := p*μ.real E
  let J := Icc b (b+q)
  have hF : MeasurableSet F := measurableSet_eq_fun hV measurable_const
  have hmass : μ.real K = μ.real L + μ.real E := by
    have hk : K = L ∪ F := by ext x; simp [L,F,K,le_iff_lt_or_eq]
    have hd : Disjoint L F := Set.disjoint_left.mpr (fun x hx hy => (ne_of_lt hx) hy)
    rw [hk,measureReal_union hd hF,measureReal_congr hE]
  have hbound : μ.real K ≤ 1 := (measureReal_mono (Set.subset_univ K)).trans_eq (by simp)
  have hL : 0 ≤ μ.real L := measureReal_nonneg
  have hq : 0 ≤ q := mul_nonneg hp.le measureReal_nonneg
  have hsub : J ⊆ Icc a (a+p) := by
    apply Icc_subset_Icc
    · dsimp [b]; linarith [mul_nonneg hp.le hL]
    · dsimp [b,q]; nlinarith [mul_nonneg hp.le (sub_nonneg.mpr (hmass ▸ hbound))]
  have hsupport : ∀ᵐ x ∂μ, U x ∈ Icc a (a+p) := by
    apply (mem_ae_map_iff hU.aemeasurable measurableSet_Icc).mp
    rw [hu]
    exact rankInterval_ae _ _
  have hinc : E ≤ᵐ[μ] U ⁻¹' J := by
    filter_upwards [Measure.ae_ae_of_ae_prod hord,hsupport,hE] with x hx hxr hxE
    intro xE
    have hxt : V x = t := hxE ▸ xE
    have hlow : μ.real L ≤ μ.real (U ⁻¹' Iic (U x)) := by
      apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae _)
      filter_upwards [hx] with y hy hyl
      exact hy.2 (hxt ▸ hyl)
    have hhigh : μ.real (U ⁻¹' Iio (U x)) ≤ μ.real K := by
      apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae _)
      filter_upwards [hx] with y hy hyr
      change V y ≤ t
      by_contra! HH
      exact (not_lt_of_ge (hy.1 (hxt ▸ HH))) hyr
    rw [← map_measureReal_apply hU measurableSet_Iic,hu,(rankInterval_cdf a hp hxr).1] at hlow
    rw [← map_measureReal_apply hU measurableSet_Iio,hu,(rankInterval_cdf a hp hxr).2,hmass] at hhigh
    change b ≤ U x ∧ U x ≤ b+q
    dsimp [b,q]
    constructor
    · linarith [(le_div_iff₀ hp).mp hlow]
    · nlinarith [(div_le_iff₀ hp).mp hhigh]
  have hslice : (μ.map U).restrict J = ENNReal.ofReal (1/p) • volume.restrict J := by
    rw [hu,uniformRankInterval,Measure.restrict_smul,Measure.restrict_restrict measurableSet_Icc,
      Set.inter_eq_left.mpr hsub]
  have hmeq : μ (U ⁻¹' J) = μ E := by
    apply (measureReal_eq_measureReal_iff (μ := μ) (ν := μ)).mp
    rw [← map_measureReal_apply hU measurableSet_Icc]
    have H := congrArg (fun ν : Measure ℝ => ν.real Set.univ) hslice
    simp only [measureReal_restrict_apply_univ,measureReal_ennreal_smul_apply,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/p)] at H
    rw [H,Real.volume_real_Icc_of_le (by linarith : b ≤ b+q)]
    dsimp [q]
    field_simp
    ring
  have hrestrict : μ.restrict E = μ.restrict (U ⁻¹' J) := by
    apply Measure.eq_of_le_of_measure_univ_eq (Measure.restrict_mono_ae hinc)
    simpa using hmeq.symm
  refine ⟨hsub,?_⟩
  change (μ.restrict E).map U = ENNReal.ofReal (1/p) • volume.restrict J
  rw [hrestrict,← Measure.restrict_map hU measurableSet_Icc]
  exact hslice

/-- Under conditioning on a positive-mass fiber, the complete rank marginal is again
uniform. The child's interval length is its conditional mass times the parent length. -/
theorem uniform_rank_on_atom {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {U V : Ω → ℝ} (hU : Measurable U) (hV : Measurable V) {a p : ℝ} (hp : 0 < p)
    (hu : μ.map U = uniformRankInterval a p)
    (hord : ∀ᵐ q ∂μ.prod μ, (V q.1 < V q.2 → U q.1 ≤ U q.2) ∧ (V q.2 < V q.1 → U q.2 ≤ U q.1))
    (t : ℝ) {E : Set Ω} (hE : E =ᵐ[μ] {x | V x = t}) (hm : 0 < μ.real E) :
    let b := a + p*μ.real {x | V x < t}
    let q := p*μ.real E
    Icc b (b+q) ⊆ Icc a (a+p) ∧ (ProbabilityTheory.cond μ E).map U = uniformRankInterval b q := by
  obtain ⟨hsub,he⟩ := rankInterval_fiber μ hU hV hp hu hord t hE
  refine ⟨hsub,?_⟩
  have hi : (μ E)⁻¹ = ENNReal.ofReal (μ.real E)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hm,ofReal_measureReal]
  rw [ProbabilityTheory.cond,Measure.map_smul _ hU.aemeasurable,he,smul_smul,hi,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hm.le),uniformRankInterval]
  congr 2
  ring

/-- Both ranks at a child spatial atom inherit nested uniform intervals. The formula
applies whenever each parent's projected fiber has zero extra mass outside the atom. -/
theorem uniform_rank_box_on_atom {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U V : Fin 2 → Ω → ℝ) (hU : ∀ i, Measurable (U i)) (hV : ∀ i, Measurable (V i))
    (a : Fin 2 → ℝ) {p : ℝ} (hp : 0 < p) (hu : ∀ i, μ.map (U i) = uniformRankInterval (a i) p)
    (hord : ∀ i, ∀ᵐ q ∂μ.prod μ, (V i q.1 < V i q.2 → U i q.1 ≤ U i q.2) ∧
      (V i q.2 < V i q.1 → U i q.2 ≤ U i q.1))
    (t : Fin 2 → ℝ) {E : Set Ω} (hE : ∀ i, E =ᵐ[μ] {x | V i x = t i}) (hm : 0 < μ.real E) :
    ∃ b : Fin 2 → ℝ, ∀ i, Icc (b i) (b i+p*μ.real E) ⊆ Icc (a i) (a i+p) ∧
      (ProbabilityTheory.cond μ E).map (U i) = uniformRankInterval (b i) (p*μ.real E) :=
  ⟨fun i => a i + p*μ.real {x | V i x < t i},fun i =>
    uniform_rank_on_atom μ (hU i) (hV i) hp (hu i) (hord i) (t i) (hE i) hm⟩

end
end ErdosPinnedDistances.HullSampling

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullRankGrid.lean` -/

/-! Finite projection ranks, their equally spaced marginal law, and its weak limit. -/

namespace ErdosPinnedDistances.HullSampling
open _root_.MeasureTheory _root_.Filter _root_.Set _root_.Finset
open scoped _root_.ENNReal _root_.Topology BoundedContinuousFunction
noncomputable section
open Classical

def unitRankLaw : ProbabilityMeasure ℝ := ⟨uniformRankInterval 0 1, ⟨by
  simp [uniformRankInterval,Real.volume_Icc]⟩⟩

private theorem unitRank_coe : (unitRankLaw : Measure ℝ) = volume.restrict (Ico 0 1) := by
  simp [unitRankLaw,uniformRankInterval,restrict_Ico_eq_restrict_Icc]

private theorem index_law (n : ℕ) (hn : 0<n) :
    (unitRankLaw : Measure ℝ).map (fun x : ℝ => ⌊x*n⌋₊) =
      (empirical (range n) (by exact nonempty_range_iff.mpr hn.ne') id : Measure ℕ) := by
  apply Measure.ext_of_singleton
  intro k
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  have hm : Measurable (fun x : ℝ => ⌊x*n⌋₊) := (measurable_id.mul_const (n:ℝ)).nat_floor
  rw [unitRank_coe,Measure.map_apply hm (measurableSet_singleton k),
    Measure.restrict_apply (hm (measurableSet_singleton k))]
  rw [empirical_apply _ _ _ _ (measurableSet_singleton k)]
  by_cases hk : k<n
  · have hI : (fun x : ℝ => ⌊x*n⌋₊) ⁻¹' {k} ∩ Ico 0 1 = Ico ((k:ℝ)/n) ((k+1:ℝ)/n) := by
      ext x
      simp only [Set.mem_inter_iff,Set.mem_preimage,Set.mem_singleton_iff,Set.mem_Ico]
      constructor
      · rintro ⟨hx,hx0,_⟩
        have hf := (Nat.floor_eq_iff (mul_nonneg hx0 pos.le)).mp hx
        exact ⟨(div_le_iff₀ pos).mpr hf.1,(lt_div_iff₀ pos).mpr hf.2⟩
      · rintro ⟨hx,hy⟩
        have hx0 := (div_nonneg (Nat.cast_nonneg k) pos.le).trans hx
        have hk' : (k:ℝ)+1 ≤ n := by exact_mod_cast hk
        exact ⟨(Nat.floor_eq_iff (mul_nonneg hx0 pos.le)).mpr
          ⟨(div_le_iff₀ pos).mp hx,(lt_div_iff₀ pos).mp hy⟩,hx0,hy.trans_le ((div_le_one pos).mpr hk')⟩
    rw [hI,Real.volume_Ico]
    rw [show ((k:ℝ)+1)/n-k/n=1/n by ring,ENNReal.ofReal_div_of_pos pos]
    simp [hk]
  · have hI : (fun x : ℝ => ⌊x*n⌋₊) ⁻¹' {k} ∩ Ico 0 1 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx,hx0,hx1⟩
      have H : (k:ℝ) ≤ x*n := (Nat.floor_eq_iff (mul_nonneg hx0 pos.le)).mp hx |>.1
      have hk' : (n:ℝ) ≤ k := by exact_mod_cast Nat.le_of_not_gt hk
      nlinarith
    rw [hI]
    simp [hk]

theorem tendsto_rank_grid (N : ℕ → ℕ) (hN : ∀ n, 0<N n) (hlim : Tendsto N atTop atTop) :
    Tendsto (fun n => empirical (range (N n)) (nonempty_range_iff.mpr (hN n).ne')
      (fun k => (k:ℝ)/N n)) atTop (𝓝 unitRankLaw) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have he (n : ℕ) : (∫ x, f (⌊x*(N n)⌋₊/(N n):ℝ) ∂(unitRankLaw : Measure ℝ)) =
      ∫ x, f x ∂(empirical (range (N n)) (nonempty_range_iff.mpr (hN n).ne')
        (fun k => (k:ℝ)/N n) : Measure ℝ) := by
    rw [← integral_map (by fun_prop : AEMeasurable (fun x : ℝ => ⌊x*(N n)⌋₊) _) (f := fun k : ℕ => f ((k:ℝ)/N n)) (by fun_prop),
      index_law (N n) (hN n),empirical_integral,empirical_integral]
    rfl
  simp_rw [← he]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
  · intro n
    exact (f.continuous.measurable.comp (((measurable_of_countable (f := (Nat.cast : ℕ → ℝ))).comp
      (measurable_id.mul_const (N n : ℝ)).nat_floor).div_const _)).aestronglyMeasurable
  · exact integrable_const _
  · intro n; exact Eventually.of_forall fun x => f.norm_coe_le_norm _
  · rw [unitRank_coe]
    filter_upwards [ae_restrict_mem (measurableSet_Ico (a := (0:ℝ)) (b := 1))] with x hx
    exact f.continuous.continuousAt.tendsto.comp
      ((tendsto_nat_floor_mul_div_atTop hx.1).comp (tendsto_natCast_atTop_atTop.comp hlim))

end
end ErdosPinnedDistances.HullSampling

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullSiteRank.lean` -/

/-! Strict projection order gives an explicit equally spaced empirical rank. -/

namespace ErdosPinnedDistances.HullSampling
open _root_.Finset _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology
noncomputable section
open Classical

def imageEquiv {A : Type*} (P : Finset A) (V : A → ℝ) (hV : Set.InjOn V P) : P ≃ P.image V :=
  Equiv.ofBijective (fun x : P => (⟨V x,mem_image_of_mem V x.2⟩ : P.image V))
    ⟨fun x y h => Subtype.ext (hV x.2 y.2 (congrArg Subtype.val h)),by
      rintro ⟨y,hy⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact ⟨⟨x,hx⟩,rfl⟩⟩

def orderLabel {A : Type*} (P : Finset A) (V : A → ℝ) (hV : Set.InjOn V P) : P ≃ Fin P.card :=
  (imageEquiv P V hV).trans ((P.image V).orderIsoOfFin (Finset.card_image_of_injOn hV)).symm.toEquiv

def siteRank {A : Type*} (P : Finset A) (V : A → ℝ) (hV : Set.InjOn V P) (x : A) : ℝ :=
  if hx : x ∈ P then (orderLabel P V hV ⟨x,hx⟩ : ℕ)/ (P.card:ℝ) else 0

theorem siteRank_le_iff {A : Type*} (P : Finset A) (V : A → ℝ) (hV : Set.InjOn V P)
    {x y : A} (hx : x ∈ P) (hy : y ∈ P) : siteRank P V hV x ≤ siteRank P V hV y ↔ V x ≤ V y := by
  have hp : 0 < (P.card : ℝ) := by exact_mod_cast card_pos.mpr ⟨x,hx⟩
  simp only [siteRank,dite_eq_left hx,dite_eq_left hy,div_le_div_iff_of_pos_right hp,Nat.cast_le]
  change ((P.image V).orderIsoOfFin _).symm (imageEquiv P V hV ⟨x,hx⟩) ≤
    ((P.image V).orderIsoOfFin _).symm (imageEquiv P V hV ⟨y,hy⟩) ↔ _
  rw [OrderIso.le_iff_le]
  rfl

theorem siteRank_mem_unit {A : Type*} (P : Finset A) (V : A → ℝ) (hV : Set.InjOn V P)
    (x : A) : siteRank P V hV x ∈ Set.Icc 0 1 := by
  by_cases hx : x ∈ P
  · have hp : 0 < (P.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨x,hx⟩
    simp only [siteRank,dite_eq_left hx,Set.mem_Icc]
    refine ⟨by positivity,(div_le_one hp).mpr ?_⟩
    exact_mod_cast (orderLabel P V hV ⟨x,hx⟩).isLt.le
  · simp [siteRank,hx]

theorem siteRank_empirical {A : Type*} (P : Finset A) (hp : P.Nonempty) (V : A → ℝ)
    (hV : Set.InjOn V P) : empirical P hp (siteRank P V hV) =
      empirical (range P.card) (nonempty_range_iff.mpr (card_ne_zero.mpr hp)) (fun k => (k:ℝ)/P.card) := by
  apply Subtype.ext
  apply Measure.ext
  intro B hB
  change (empirical P hp (siteRank P V hV) : Measure ℝ) B = (empirical (range P.card) (nonempty_range_iff.mpr (card_ne_zero.mpr hp)) (fun k => (k:ℝ)/P.card) : Measure ℝ) B
  rw [empirical_apply _ _ _ _ hB,empirical_apply _ _ _ _ hB,card_range]
  congr 2
  let g := orderLabel P V hV
  apply card_bij (fun x h => (g ⟨x,(mem_filter.mp h).1⟩ : ℕ))
  · intro x h
    have hx := (mem_filter.mp h).1
    exact mem_filter.mpr ⟨mem_range.mpr (g ⟨x,hx⟩).isLt,by simpa [g,siteRank,hx] using (mem_filter.mp h).2⟩
  · intro x hx y hy h
    exact congrArg Subtype.val (g.injective (Fin.ext h))
  · intro k hk
    let l : Fin P.card := ⟨k,mem_range.mp (mem_filter.mp hk).1⟩
    let x := g.symm l
    have hx : x.val ∈ P.filter (fun z => siteRank P V hV z ∈ B) := mem_filter.mpr ⟨x.2,by
      simp only [siteRank,dite_eq_left x.2]
      change ((g (g.symm l):ℕ):ℝ)/P.card ∈ B
      simpa only [Equiv.apply_symm_apply] using (mem_filter.mp hk).2⟩
    exact ⟨x.val,hx,congrArg Fin.val (g.apply_symm_apply l)⟩

theorem tendsto_siteRank {A : Type*} (P : ℕ → Finset A) (hp : ∀ k, (P k).Nonempty)
    (V : ℕ → A → ℝ) (hV : ∀ k, Set.InjOn (V k) (P k)) (hl : Tendsto (fun k => (P k).card) atTop atTop) :
    Tendsto (fun k => empirical (P k) (hp k) (siteRank (P k) (V k) (hV k))) atTop (𝓝 unitRankLaw) := by
  simp_rw [siteRank_empirical]
  exact tendsto_rank_grid _ (fun k => card_pos.mpr (hp k)) hl

end
end ErdosPinnedDistances.HullSampling

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullDomination.lean` -/

/-! A fixed positive proportion of the root labels dominates the descendant direction law. -/

namespace ErdosPinnedDistances.HullSampling
open _root_.Finset _root_.Filter _root_.MeasureTheory _root_.Set
open scoped _root_.Topology _root_.ENNReal _root_.NNReal
noncomputable section
open Classical

theorem empirical_subset_scaled {A X : Type*} [MeasurableSpace X] {P Q : Finset A}
    (hp : P.Nonempty) (hq : Q.Nonempty) (hsub : Q ⊆ P) (g : A → X) :
    ((Q.card:ℝ≥0∞)/P.card) • (empirical Q hq g : Measure X) ≤ (empirical P hp g : Measure X) := by
  apply Measure.le_iff.mpr
  intro B hB
  rw [Measure.smul_apply,empirical_apply _ _ _ _ hB,empirical_apply _ _ _ _ hB]
  have hq0 : (Q.card:ℝ≥0∞) ≠ 0 := by exact_mod_cast card_ne_zero.mpr hq
  rw [smul_eq_mul,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
  calc
    _ = ((Q.card:ℝ≥0∞)*(Q.card:ℝ≥0∞)⁻¹) *
      (((Q.filter (fun x => g x ∈ B)).card:ℝ≥0∞)*(P.card:ℝ≥0∞)⁻¹) := by ac_rfl
    _ ≤ _ := by
      rw [ENNReal.mul_inv_cancel hq0 (by simp),one_mul]
      gcongr

theorem empirical_pair_subset_scaled {A X : Type*} [MeasurableSpace X] {P Q : Finset A}
    (hp : P.Nonempty) (hq : Q.Nonempty) (hsub : Q ⊆ P) (g : A × A → X) :
    ((Q.card:ℝ≥0∞)/P.card)^2 • (empirical (Q ×ˢ Q) (hq.product hq) g : Measure X) ≤
      (empirical (P ×ˢ P) (hp.product hp) g : Measure X) := by
  have H := empirical_subset_scaled (hp.product hp) (hq.product hq) (product_subset_product hsub hsub) g
  have h : ((P.card:ℝ≥0∞)^2)⁻¹ = ((P.card:ℝ≥0∞)⁻¹)^2 := by
    simpa only [ENNReal.rpow_natCast] using (ENNReal.inv_rpow (P.card:ℝ≥0∞) (2:ℕ)).symm
  rw [div_eq_mul_inv,mul_pow,← h]
  simpa [card_product,pow_two,div_eq_mul_inv] using H

/-- The cone of pairs of finite measures satisfying weighted domination is closed on
a compact base. In particular a positive-mass descendant cannot charge a null direction. -/
theorem weak_limit_scaled_le {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ ν : ProbabilityMeasure X} {μs νs : ℕ → ProbabilityMeasure X}
    {c : ℝ≥0} {cs : ℕ → ℝ≥0} (hc : Tendsto cs atTop (𝓝 c))
    (hμ : Tendsto μs atTop (𝓝 μ)) (hν : Tendsto νs atTop (𝓝 ν))
    (hd : ∀ n, (cs n) • (μs n : Measure X) ≤ (νs n : Measure X)) :
    c • (μ : Measure X) ≤ (ν : Measure X) := by
  let rem (n : ℕ) : FiniteMeasure X := ⟨(νs n : Measure X) - cs n • (μs n : Measure X),
    isFiniteMeasure_of_le _ Measure.sub_le⟩
  have he (n : ℕ) : rem n + cs n • (μs n).toFiniteMeasure = (νs n).toFiniteMeasure := by
    apply FiniteMeasure.toMeasure_injective
    exact Measure.sub_add_cancel_of_le (hd n)
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hK := isCompact_setOfPred_finiteMeasure_le_of_compactSpace X 1
  have hmem : {m : FiniteMeasure X | m.mass ≤ 1} ∈ (Ultrafilter.map rem u) := by
    change ∀ᶠ n in (u : Filter ℕ), (rem n).mass ≤ 1
    apply Filter.Eventually.of_forall
    intro n
    change (((νs n : Measure X) - cs n • (μs n : Measure X)) Set.univ).toNNReal ≤ 1
    simpa using ENNReal.toNNReal_mono (measure_ne_top (νs n : Measure X) Set.univ)
      (Measure.sub_le (μ := (νs n : Measure X)) (ν := cs n • (μs n : Measure X)) Set.univ)
  obtain ⟨r,_,hr⟩ := hK.ultrafilter_le_nhds' (Ultrafilter.map rem u) hmem
  have hrem : Tendsto rem (u : Filter ℕ) (𝓝 r) := hr
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hm := ((ProbabilityMeasure.toFiniteMeasure_isEmbedding X).continuous.continuousAt.tendsto.comp hμ).mono_left hu
  have hn := ((ProbabilityMeasure.toFiniteMeasure_isEmbedding X).continuous.continuousAt.tendsto.comp hν).mono_left hu
  have hl : r + c • μ.toFiniteMeasure = ν.toFiniteMeasure := tendsto_nhds_unique
    (hrem.add ((hc.mono_left hu).smul hm)) (hn.congr (fun n => (he n).symm))
  have HH := congrArg (fun m : FiniteMeasure X => (m : Measure X)) hl
  change (r : Measure X) + c • (μ : Measure X) = (ν : Measure X) at HH
  rw [← HH]
  exact Measure.le_add_left le_rfl

theorem weak_limit_absolutelyContinuous {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ ν : ProbabilityMeasure X} {μs νs : ℕ → ProbabilityMeasure X}
    {c : ℝ≥0} {cs : ℕ → ℝ≥0} (hc : Tendsto cs atTop (𝓝 c)) (hpos : c ≠ 0)
    (hμ : Tendsto μs atTop (𝓝 μ)) (hν : Tendsto νs atTop (𝓝 ν))
    (hd : ∀ n, (cs n) • (μs n : Measure X) ≤ (νs n : Measure X)) : (μ : Measure X) ≪ (ν : Measure X) := by
  intro B hB
  have H := weak_limit_scaled_le hc hμ hν hd B
  rw [hB,Measure.smul_apply,nonpos_iff_eq_zero] at H
  exact (mul_eq_zero.mp H).resolve_left (by exact_mod_cast hpos)

end
end ErdosPinnedDistances.HullSampling

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceDiameter.lean` -/

/-! Finite-support obstruction from the general-position proof. The proof uses the Gram
identity for three vectors in the plane to avoid choosing a cyclic order on a convex hull. -/

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceLimit.lean` -/

/-! Support obstructions for the equal-distance, pairwise independent limiting law. -/

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullDirections.lean` -/

/-! A single orthonormal frame avoids all finite ties and all limiting direction atoms. -/

namespace ErdosPinnedDistances.HullSampling
open _root_.MeasureTheory _root_.Set _root_.Filter
noncomputable section
open Classical

def axisKernel (frame : Plane ≃ₗ[ℝ] Plane) (n : ℝ × ℝ) : Set Plane :=
  {v | v ≠ 0 ∧ project n (frame v) = 0}

theorem measurableSet_axisKernel (e : Plane ≃ₗᵢ[ℝ] Plane) (n : ℝ × ℝ) :
    MeasurableSet (axisKernel e.toLinearEquiv n) := by
  apply MeasurableSet.inter (measurableSet_singleton (0:Plane)).compl
  apply measurableSet_eq_fun _ measurable_const
  exact ((measurable_const.mul ((PiLp.continuous_apply 2 _ 0).comp e.continuous).measurable).add
    (measurable_const.mul ((PiLp.continuous_apply 2 _ 1).comp e.continuous).measurable))

private theorem turn_axis_eq (v : Plane) (n : ℝ × ℝ) (t : ℝ) :
    project n (turn t v) = 0 ↔ (n.1*v 0+n.2*v 1) + t*(n.1*v 1-n.2*v 0) = 0 := by
  rw [project,turn_apply₀,turn_apply₁]
  have h : Real.sqrt (1+t^2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp
  constructor <;> intro H <;> linarith

private theorem turn_axis_disjoint (n : ℝ × ℝ) (hn : n ≠ 0) :
    Pairwise (fun t u : ℝ => Disjoint (axisKernel (turn t).toLinearEquiv n)
      (axisKernel (turn u).toLinearEquiv n)) := by
  intro t u htu
  apply Set.disjoint_left.mpr
  rintro v ⟨hv,ht⟩ ⟨_,hu⟩
  have ht' := (turn_axis_eq v n t).mp ht
  have hu' := (turn_axis_eq v n u).mp hu
  let A := n.1*v 0+n.2*v 1
  let B := n.1*v 1-n.2*v 0
  have q : (t-u)*B=0 := by dsimp [B]; linarith
  have hB := (mul_eq_zero.mp q).resolve_left (sub_ne_zero.mpr htu)
  have hA : A = 0 := by change A + t*B=0 at ht'; simpa [hB] using ht'
  have hsum : 0 < n.1^2+n.2^2 := by
    have h : n.1 ≠ 0 ∨ n.2 ≠ 0 := by contrapose! hn; exact Prod.ext hn.1 hn.2
    rcases h with h | h <;> nlinarith [sq_pos_of_ne_zero h,sq_nonneg n.1,sq_nonneg n.2]
  have id : (n.1^2+n.2^2)*((v 0)^2+(v 1)^2) = A^2+B^2 := by dsimp [A,B]; ring
  rw [hA,hB] at id
  have hz : (v 0)^2+(v 1)^2=0 := (mul_eq_zero.mp (by simpa using id)).resolve_left hsum.ne'
  apply hv
  have h₀ : v 0 = 0 := by nlinarith [sq_nonneg (v 1),sq_nonneg (v 0)]
  have h₁ : v 1 = 0 := by nlinarith [sq_nonneg (v 1),sq_nonneg (v 0)]
  ext i
  fin_cases i
  · exact h₀
  · exact h₁

/-- The same frame works for a countable family of nonzero site differences and an
arbitrary finite measure of pair directions. An atom at zero is harmless. -/
theorem common_rank_frame (P : ℕ → Finset Plane) (law : Measure Plane) [SFinite law] :
    ∃ e : Plane ≃ₗᵢ[ℝ] Plane, ∀ i : Fin 8, ∀ n ∈ ({(sectorNormals i).1,(sectorNormals i).2} : Finset _),
      law (axisKernel e.toLinearEquiv n) = 0 ∧ ∀ k, Set.InjOn (fun p => project n (e p)) (P k : Set Plane) := by
  let D := ⋃ k, (fun z : Plane × Plane => z.1-z.2) '' ((P k : Set Plane) ×ˢ (P k : Set Plane))
  have hD : D.Countable := countable_iUnion fun k => (((P k).finite_toSet.prod (P k).finite_toSet).image _).countable
  let B (n : ℝ × ℝ) := {t : ℝ | 0 < law (axisKernel (turn t).toLinearEquiv n)} ∪
    ⋃ d ∈ D, {t : ℝ | d ∈ axisKernel (turn t).toLinearEquiv n}
  have hB (n : ℝ × ℝ) (hn : n ≠ 0) : (B n).Countable := by
    apply Set.Countable.union
    · exact Measure.countable_meas_pos_of_disjoint_iUnion (fun t => measurableSet_axisKernel (turn t) n)
        (turn_axis_disjoint n hn)
    · apply hD.biUnion
      intro d _
      apply Set.Subsingleton.countable
      intro t ht u hu
      by_contra h
      exact Set.disjoint_left.mp (turn_axis_disjoint n hn h) ht hu
  have nonzero (i : Fin 8) : (sectorNormals i).1 ≠ 0 ∧ (sectorNormals i).2 ≠ 0 := by
    fin_cases i <;> norm_num [sectorNormals,Prod.ext_iff]
  let bad := ⋃ i : Fin 8, B (sectorNormals i).1 ∪ B (sectorNormals i).2
  have hb : bad.Countable := countable_iUnion fun i =>
    (hB _ (nonzero i).1).union (hB _ (nonzero i).2)
  obtain ⟨t,ht⟩ : ∃ t, t ∉ bad := by
    by_contra! H
    exact Set.not_countable_univ (Set.eq_univ_of_forall H ▸ hb)
  refine ⟨turn t,?_⟩
  intro i n hn
  have hgood : t ∉ B n := by
    intro H
    apply ht (mem_iUnion.mpr ⟨i,?_⟩)
    rcases Finset.mem_insert.mp hn with rfl | h
    · exact Or.inl H
    · exact Or.inr (Finset.mem_singleton.mp h ▸ H)
  refine ⟨nonpos_iff_eq_zero.mp (not_lt.mp fun h => hgood (Or.inl h)),?_⟩
  intro k x hx y hy hxy
  by_contra hne
  have hd : x-y ∈ D := mem_iUnion.mpr ⟨k,⟨(x,y),⟨hx,hy⟩,rfl⟩⟩
  apply hgood (Or.inr (mem_iUnion.mpr ⟨x-y,mem_iUnion.mpr ⟨hd,?_⟩⟩))
  refine ⟨sub_ne_zero.mpr hne,?_⟩
  change project n (turn t (x-y))=0
  rw [map_sub]
  simp only [project,PiLp.sub_apply] at hxy ⊢
  linarith

end
end ErdosPinnedDistances.HullSampling

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullFiber.lean` -/

/-! Pair directions at a node exclude spatial ties outside each positive-mass atom. -/

namespace ErdosPinnedDistances.HullSampling
open _root_.MeasureTheory _root_.Set _root_.Filter
open scoped _root_.Topology
noncomputable section

/-- The equality remains closed even when two normalized sites coalesce. -/
theorem fixed_direction_closed {T : Type*} [TopologicalSpace T] {X Y D : T → Plane}
    (hx : Continuous X) (hy : Continuous Y) (hd : Continuous D) :
    IsClosed {w | X w-Y w = dist (X w) (Y w) • D w} :=
  isClosed_eq (hx.sub hy) ((hx.dist hy).smul hd)

theorem fixed_direction_limit {T : Type*} [MetricSpace T] [MeasurableSpace T] [BorelSpace T]
    {X Y D : T → Plane} (hx : Continuous X) (hy : Continuous Y) (hd : Continuous D)
    {μ : ProbabilityMeasure T} {μs : ℕ → ProbabilityMeasure T} (hl : Tendsto μs atTop (𝓝 μ))
    (he : ∀ n, ∀ᵐ w ∂(μs n : Measure T), X w-Y w = dist (X w) (Y w) • D w) :
    ∀ᵐ w ∂(μ : Measure T), X w-Y w = dist (X w) (Y w) • D w := by
  let R := {w | X w-Y w = dist (X w) (Y w) • D w}
  have H := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hl (fixed_direction_closed hx hy hd).isOpen_compl
  have h0 (n : ℕ) : (μs n : Measure T) Rᶜ = 0 := he n
  change (μ : Measure T) Rᶜ ≤ atTop.liminf (fun n => (μs n : Measure T) Rᶜ) at H
  change (μ : Measure T) Rᶜ = 0
  simpa [h0] using H

theorem distinct_projected_pair {T : Type*} [MeasurableSpace T] (μ : Measure T)
    (X Y D : T → Plane) (hD : Measurable D) (law : Measure Plane) (habs : μ.map D ≪ law)
    (e : Plane ≃ₗᵢ[ℝ] Plane) (n : ℝ × ℝ) (hnull : law (axisKernel e.toLinearEquiv n) = 0)
    (he : ∀ᵐ w ∂μ, X w-Y w = dist (X w) (Y w) • D w) :
    ∀ᵐ w ∂μ, X w ≠ Y w → project n (e (X w)) ≠ project n (e (Y w)) := by
  have hs : ∀ᵐ w ∂μ, D w ∉ axisKernel e.toLinearEquiv n := by
    have H := habs hnull
    rw [Measure.map_apply hD (measurableSet_axisKernel e n)] at H
    apply ae_iff.mpr
    simp only [not_not]
    exact H
  filter_upwards [he,hs] with w hw hh hne hproj
  apply hh
  have hδ := (dist_pos.mpr hne).ne'
  refine ⟨fun h => hne (sub_eq_zero.mp (by simpa [h] using hw)),?_⟩
  have H := congrArg (fun v : Plane => project n (e v)) hw
  simp only [map_sub,map_smul,project,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul] at H
  change project n (e (D w)) = 0
  have hh : dist (X w) (Y w)*project n (e (D w))=0 := by
    simp only [project] at hproj ⊢
    linarith
  exact (mul_eq_zero.mp hh).resolve_left hδ

/-- If two independent samples almost surely have different projections whenever their
spatial positions differ, the projection fiber of an atom has no extra mass. -/
theorem projection_fiber_at_atom {T : Type*} [MeasurableSpace T] (μ : Measure T) [IsFiniteMeasure μ]
    {X : T → Plane} (hX : Measurable X) (V : Plane → ℝ)
    (hpair : ∀ᵐ q ∂μ.prod μ, X q.1 ≠ X q.2 → V (X q.1) ≠ V (X q.2)) {z : Plane}
    (hz : μ {w | X w = z} ≠ 0) : {w | X w = z} =ᵐ[μ] {w | V (X w) = V z} := by
  let E := {w | X w = z}
  have hE : MeasurableSet E := measurableSet_eq_fun hX measurable_const
  let : NeBot (ae (μ.restrict E)) := ae_restrict_neBot.mpr hz
  obtain ⟨w,hw,hp⟩ := ((ae_restrict_mem hE).and ((Measure.ae_ae_of_ae_prod hpair).filter_mono ae_restrict_le)).exists
  change X w = z at hw
  filter_upwards [hp] with v hv
  apply propext
  constructor
  · intro h; exact congrArg V h
  · intro h
    by_contra hne
    exact hv (hw ▸ Ne.symm hne) (hw ▸ Eq.symm h)

end
end ErdosPinnedDistances.HullSampling

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullDirectionLaw.lean` -/

/-! The global compact law of normalized independent pair directions controls every
positive-density sequence of node subsets. -/

namespace ErdosPinnedDistances.HullSampling
open _root_.MeasureTheory _root_.Filter _root_.Set _root_.Finset
open scoped _root_.Topology _root_.ENNReal _root_.NNReal
noncomputable section
abbrev DirectionDisk := ↥(Metric.closedBall (0 : Plane) 1)

def siteDirection (x y : Plane) : DirectionDisk := ⟨(dist x y)⁻¹ • (x-y),by
  rw [Metric.mem_closedBall,_root_.dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,
    abs_of_nonneg dist_nonneg,← dist_eq_norm]
  by_cases h : dist x y = 0
  · simp [h]
  · simp [h]⟩

theorem siteDirection_relation (x y : Plane) : x-y = dist x y • (siteDirection x y : Plane) := by
  change x-y=dist x y • ((dist x y)⁻¹ • (x-y))
  by_cases h : x=y
  · simp [h]
  · simp [smul_smul,(dist_pos.mpr h).ne']

theorem siteDirection_normalized (x y c : Plane) {r : ℝ} (hr : 0<r) :
    r • (x-c) - r • (y-c) = dist (r • (x-c)) (r • (y-c)) • (siteDirection x y : Plane) := by
  rw [← smul_sub,sub_sub_sub_cancel_right,dist_smul₀,Real.norm_eq_abs,abs_of_pos hr,
    dist_sub_right, mul_smul,← siteDirection_relation]

def directionLaw (P : Finset Plane) (hp : P.Nonempty) : ProbabilityMeasure DirectionDisk :=
  empirical (P ×ˢ P) (hp.product hp) (fun z => siteDirection z.1 z.2)

theorem directionLaw_subsequence (P : ℕ → Finset Plane) (hp : ∀ n, (P n).Nonempty) :
    ∃ (law : ProbabilityMeasure DirectionDisk) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k => directionLaw (P (φ k)) (hp (φ k))) atTop (𝓝 law) := by
  let : CompactSpace DirectionDisk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact CompactSpace.tendsto_subseq (fun n => directionLaw (P n) (hp n))

/-- A node containing asymptotic root-label proportion `w > 0` has a pair direction
law absolutely continuous with respect to the root pair direction law. -/
theorem node_direction_absolutelyContinuous (P Q : ℕ → Finset Plane) (hp : ∀ n, (P n).Nonempty)
    (hq : ∀ n, (Q n).Nonempty) (hs : ∀ n, Q n ⊆ P n) {w : ℝ≥0} (hw : 0<w)
    (hc : Tendsto (fun n => ((Q n).card:ℝ≥0)/(P n).card) atTop (𝓝 w))
    {μ ν : ProbabilityMeasure DirectionDisk}
    (hμ : Tendsto (fun n => directionLaw (Q n) (hq n)) atTop (𝓝 μ))
    (hν : Tendsto (fun n => directionLaw (P n) (hp n)) atTop (𝓝 ν)) : (μ : Measure DirectionDisk) ≪ (ν : Measure DirectionDisk) := by
  let : CompactSpace DirectionDisk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  apply weak_limit_absolutelyContinuous (hc.pow 2) (pow_ne_zero 2 hw.ne') hμ hν
  intro n
  have H := empirical_pair_subset_scaled (hp n) (hq n) (hs n) (fun z => siteDirection z.1 z.2)
  change (((((Q n).card:ℝ≥0)/(P n).card)^2 : ℝ≥0) : ℝ≥0∞) • (directionLaw (Q n) (hq n) : Measure DirectionDisk) ≤ _
  have hp0 : ((P n).card:ℝ≥0) ≠ 0 := by exact_mod_cast card_ne_zero.mpr (hp n)
  simpa [directionLaw,ENNReal.coe_div hp0] using H

end
end ErdosPinnedDistances.HullSampling

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullRootRanks.lean` -/

/-! Canonical coordinate ranks in one common sector at the root. -/

namespace ErdosPinnedDistances.HullSampling
open _root_.MeasureTheory _root_.Filter _root_.Set _root_.Finset
open scoped _root_.Topology
noncomputable section
open Classical

abbrev RankSquare := (↥(Set.Icc (0:ℝ) 1)) × (↥(Set.Icc (0:ℝ) 1))

def squareComparable : Set (RankSquare × RankSquare) := {z | z.1 ≤ z.2 ∨ z.2 ≤ z.1}

theorem isClosed_squareComparable : IsClosed squareComparable :=
  (isClosed_le continuous_fst continuous_snd).union (isClosed_le continuous_snd continuous_fst)

def GenericSectorRanks (P : Finset Plane) (frame : Plane ≃ₗ[ℝ] Plane) (i : Fin 8) :=
  Set.InjOn (fun x => (sectorRanks frame i x).1) P ∧ Set.InjOn (fun x => (sectorRanks frame i x).2) P

theorem genericSectorRanks_of_axes (P : Finset Plane) (frame : Plane ≃ₗ[ℝ] Plane) (i : Fin 8)
    (h : ∀ n ∈ ({(sectorNormals i).1,(sectorNormals i).2} : Finset _),
      Set.InjOn (fun x => project n (frame x)) P) : GenericSectorRanks P frame i := by
  refine ⟨h _ (by simp),?_⟩
  intro x hx y hy he
  apply h _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hx hy
  exact neg_injective he

def rankLabel (P : Finset Plane) (frame : Plane ≃ₗ[ℝ] Plane) (i : Fin 8)
    (h : GenericSectorRanks P frame i) (x : Plane) : RankSquare :=
  (⟨siteRank _ _ h.1 x,siteRank_mem_unit _ _ _ _⟩,⟨siteRank _ _ h.2 x,siteRank_mem_unit _ _ _ _⟩)

theorem rankLabel_comparable {P : Finset Plane} {frame : Plane ≃ₗ[ℝ] Plane} {i : Fin 8}
    (h : GenericSectorRanks P frame i) {x y : Plane} (hx : x ∈ P) (hy : y ∈ P) :
    (rankLabel P frame i h x,rankLabel P frame i h y) ∈ squareComparable ↔ sectorComparable frame i x y := by
  change (_ ∧ _) ∨ (_ ∧ _) ↔ (_ ∧ _) ∨ (_ ∧ _)
  exact or_congr (and_congr (siteRank_le_iff _ _ h.1 hx hy) (siteRank_le_iff _ _ h.2 hx hy))
    (and_congr (siteRank_le_iff _ _ h.1 hy hx) (siteRank_le_iff _ _ h.2 hy hx))

theorem empirical_map_eq {A X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Finset A) (hp : P.Nonempty) (g : A → X) {f : X → Y} (hf : Measurable f) :
    (empirical P hp g).map f = empirical P hp (fun a => f (g a)) := by
  apply Subtype.ext
  change Measure.map f (empirical P hp g : Measure X) = (empirical P hp (fun a => f (g a)) : Measure Y)
  apply Measure.ext
  intro B hB
  rw [Measure.map_apply hf hB,empirical_apply _ _ _ _ (hf hB),empirical_apply _ _ _ _ hB]
  rfl

theorem canonical_root_ranks (P : ℕ → Finset Plane) (s : ℕ → ℕ) (hp : ∀ n, (P n).Nonempty)
    (hP : ∀ n, NoFourCocircular (P n))
    (hs : ∀ n, ∀ a ∈ P n, ∀ b ∈ P n, a ≠ b →
      ((P n).filter (fun c => Collinear ℝ ({a,b,c} : Set Plane))).card ≤ s n)
    (hn : Tendsto (fun n => (P n).card) atTop atTop)
    (he : Tendsto (fun n => exceptionalPairs (P n)/((P n).card:ℝ)^2) atTop (𝓝 0))
    (hl : Tendsto (fun n => (s n:ℝ)/(P n).card) atTop (𝓝 0))
    (frame : Plane ≃ₗ[ℝ] Plane) (hframe : ∀ k i, GenericSectorRanks (P k) frame i) :
    ∃ (φ : ℕ → ℕ) (i : Fin 8) (ρ : ProbabilityMeasure RankSquare) (δ : ℝ),
      StrictMono φ ∧ 0<δ ∧
      Tendsto (fun k => empirical (P (φ k)) (hp (φ k)) (rankLabel _ frame i (hframe (φ k) i))) atTop (𝓝 ρ) ∧
      ρ.map (fun z => (z.1:ℝ)) = unitRankLaw ∧ ρ.map (fun z => (z.2:ℝ)) = unitRankLaw ∧
      ∃ᶠ m in atTop, δ*m ≤ ∫ v, (chainLength squareComparable v : ℝ) ∂(sampleLaw m ρ : Measure (Fin m → RankSquare)) := by
  let g k i := rankLabel (P k) frame i (hframe k i)
  let law k i := empirical (P k) (hp k) (g k i)
  obtain ⟨r,φ,hφ,H⟩ := CompactSpace.tendsto_subseq law
  have hw (i : Fin 8) : Tendsto (fun k => law (φ k) i) atTop (𝓝 (r i)) :=
    (continuous_apply i).continuousAt.tendsto.comp H
  obtain ⟨δ,hδ,h⟩ := frequent_limit_rank_chain (X := RankSquare)
  obtain ⟨i,hi⟩ := h (P ∘ φ) (s ∘ φ) (fun k => hp (φ k)) (fun k => hP (φ k)) (fun k => hs (φ k))
    (hn.comp hφ.tendsto_atTop) (he.comp hφ.tendsto_atTop) (hl.comp hφ.tendsto_atTop)
    frame (fun _ => squareComparable) (fun k => g (φ k)) r (fun _ => isClosed_squareComparable)
    (fun k i _ hx _ hy => (rankLabel_comparable (hframe (φ k) i) hx hy).mpr) hw
  refine ⟨φ,i,r i,δ,hφ,hδ,hw i,?_,?_,hi⟩
  · have hm : Continuous (fun z : RankSquare => (z.1:ℝ)) := continuous_subtype_val.comp continuous_fst
    have HA := (ProbabilityMeasure.continuous_map hm).continuousAt.tendsto.comp (hw i)
    have HB := (tendsto_siteRank P hp (fun _ x => (sectorRanks frame i x).1) (fun k => (hframe k i).1) hn).comp hφ.tendsto_atTop
    apply tendsto_nhds_unique HA
    exact HB.congr fun k => (empirical_map_eq (P (φ k)) _ _ hm.measurable).symm
  · have hm : Continuous (fun z : RankSquare => (z.2:ℝ)) := continuous_subtype_val.comp continuous_snd
    have HA := (ProbabilityMeasure.continuous_map hm).continuousAt.tendsto.comp (hw i)
    have HB := (tendsto_siteRank P hp (fun _ x => (sectorRanks frame i x).2) (fun k => (hframe k i).2) hn).comp hφ.tendsto_atTop
    apply tendsto_nhds_unique HA
    exact HB.congr fun k => (empirical_map_eq (P (φ k)) _ _ hm.measurable).symm

end
end ErdosPinnedDistances.HullSampling

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullNodeFiber.lean` -/

/-! A limiting coupling of spatial pairs and inherited directions has the exact
single-site projection fibers required by rank-interval conditioning. -/

namespace ErdosPinnedDistances.HullSampling
open _root_.MeasureTheory _root_.Filter _root_.Set
noncomputable section

/-- `Z` records the independent augmented labels. Their normalized
positions at this node are given by the measurable spatial map `X`. -/
theorem node_projection_fiber {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (μ : Measure Ω) [IsFiniteMeasure μ] (κ : Measure T) {Z : T → Ω × Ω}
    (hZ : MeasurePreserving Z κ (μ.prod μ)) {D : T → DirectionDisk} {η root : Measure DirectionDisk}
    (hD : MeasurePreserving D κ η) (habs : η ≪ root) {X : Ω → Plane} (hX : Measurable X)
    (e : Plane ≃ₗᵢ[ℝ] Plane) (n : ℝ × ℝ)
    (hnull : (root.map Subtype.val) (axisKernel e.toLinearEquiv n) = 0)
    (he : ∀ᵐ w ∂κ, X (Z w).1-X (Z w).2 = dist (X (Z w).1) (X (Z w).2) • (D w:Plane))
    {z : Plane} (hz : μ {w | X w = z} ≠ 0) :
    {w | X w = z} =ᵐ[μ] {w | project n (e (X w)) = project n (e z)} := by
  have hem : MeasurableEmbedding (Subtype.val : DirectionDisk → Plane) :=
    MeasurableEmbedding.subtype_coe Metric.isClosed_closedBall.measurableSet
  have hdir : κ.map (fun w => (D w : Plane)) ≪ root.map Subtype.val := by
    change κ.map (Subtype.val ∘ D) ≪ _
    rw [← Measure.map_map measurable_subtype_coe hD.measurable,hD.map_eq]
    exact hem.absolutelyContinuous_map habs
  have H := distinct_projected_pair κ (fun w => X (Z w).1) (fun w => X (Z w).2) _
    (measurable_subtype_coe.comp hD.measurable) _ hdir e n hnull he
  apply projection_fiber_at_atom μ hX (fun p => project n (e p)) _ hz
  rw [← hZ.map_eq]
  apply (ae_map_iff hZ.measurable.aemeasurable _).mpr H
  have hV : Measurable (fun p : Plane => project n (e p)) :=
    (measurable_const.mul ((PiLp.continuous_apply 2 _ 0).comp e.continuous).measurable).add
      (measurable_const.mul ((PiLp.continuous_apply 2 _ 1).comp e.continuous).measurable)
  have Hs : {q : Ω × Ω | X q.1 ≠ X q.2 → project n (e (X q.1)) ≠ project n (e (X q.2))} =
      {q | X q.1 = X q.2} ∪ {q | project n (e (X q.1)) = project n (e (X q.2))}ᶜ := by ext q; simp; tauto
  rw [Hs]
  exact (measurableSet_eq_fun (hX.comp measurable_fst) (hX.comp measurable_snd)).union
    (measurableSet_eq_fun ((hV.comp hX).comp measurable_fst) ((hV.comp hX).comp measurable_snd)).compl

end
end ErdosPinnedDistances.HullSampling

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullRoot.lean` -/

/-! The simultaneous root direction and rank limits, with one frame for every descendant. -/

namespace ErdosPinnedDistances.HullSampling
open _root_.MeasureTheory _root_.Filter _root_.Set _root_.Finset
open scoped _root_.Topology
noncomputable section
open Classical

/-- A near-extremal sequence with a vanishing collinear fraction yields the common
frame, direction law, and marginally uniform rank law used by the node argument. -/
theorem root_rank_direction_witness (P : ℕ → Finset Plane) (s : ℕ → ℕ) (hp : ∀ n, (P n).Nonempty)
    (hP : ∀ n, NoFourCocircular (P n))
    (hs : ∀ n, ∀ a ∈ P n, ∀ b ∈ P n, a ≠ b →
      ((P n).filter (fun c => Collinear ℝ ({a,b,c} : Set Plane))).card ≤ s n)
    (hn : Tendsto (fun n => (P n).card) atTop atTop)
    (he : Tendsto (fun n => exceptionalPairs (P n)/((P n).card:ℝ)^2) atTop (𝓝 0))
    (hl : Tendsto (fun n => (s n:ℝ)/(P n).card) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (e : Plane ≃ₗᵢ[ℝ] Plane) (i : Fin 8) (dir : ProbabilityMeasure DirectionDisk)
      (ρ : ProbabilityMeasure RankSquare) (δ : ℝ) (hg : ∀ k, GenericSectorRanks (P k) e.toLinearEquiv i),
      StrictMono φ ∧ 0<δ ∧
      Tendsto (fun k => directionLaw (P (φ k)) (hp (φ k))) atTop (𝓝 dir) ∧
      (∀ v ∈ ({(sectorNormals i).1,(sectorNormals i).2} : Finset _),
        ((dir : Measure DirectionDisk).map Subtype.val) (axisKernel e.toLinearEquiv v) = 0) ∧
      Tendsto (fun k => empirical (P (φ k)) (hp (φ k)) (rankLabel _ e.toLinearEquiv i (hg (φ k)))) atTop (𝓝 ρ) ∧
      ρ.map (fun z => (z.1:ℝ)) = unitRankLaw ∧ ρ.map (fun z => (z.2:ℝ)) = unitRankLaw ∧
      ∃ᶠ m in atTop, δ*m ≤ ∫ v, (chainLength squareComparable v : ℝ) ∂(sampleLaw m ρ : Measure (Fin m → RankSquare)) := by
  obtain ⟨dir,ψ,hψ,hd⟩ := directionLaw_subsequence P hp
  obtain ⟨e,hE⟩ := common_rank_frame P ((dir : Measure DirectionDisk).map Subtype.val)
  have hg (k : ℕ) (i : Fin 8) : GenericSectorRanks (P k) e.toLinearEquiv i :=
    genericSectorRanks_of_axes _ _ _ (fun v hv => (hE i v hv).2 k)
  obtain ⟨φ,i,ρ,δ,hφ,hδ,hr,hx,hy,hchain⟩ := canonical_root_ranks (P ∘ ψ) (s ∘ ψ)
    (fun k => hp (ψ k)) (fun k => hP (ψ k)) (fun k => hs (ψ k)) (hn.comp hψ.tendsto_atTop)
    (he.comp hψ.tendsto_atTop) (hl.comp hψ.tendsto_atTop) e.toLinearEquiv (fun k i => hg (ψ k) i)
  exact ⟨ψ ∘ φ,e,i,dir,ρ,δ,fun k => hg k i,hψ.comp hφ,hδ,hd.comp hφ.tendsto_atTop,
    fun v hv => (hE i v hv).1,hr,hx,hy,hchain⟩

end
end ErdosPinnedDistances.HullSampling

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceConcentration.lean` -/

/-! Finite pair-marginal discrepancies and the threefold disk enlargement used for tightness. -/

namespace ErdosPinnedDistances
open _root_.Finset
noncomputable section
def pinBaseWeight (P : Finset Plane) (q : Plane × Plane) : ℝ :=
  ∑ b ∈ P, (completions P q.1 q.2 b : ℝ)

private theorem pinBaseWeight_le (P : Finset Plane) (x a : Plane) : pinBaseWeight P (x,a) ≤ 2 := by
  unfold pinBaseWeight
  rw [← Nat.cast_sum, pin_base_multiplicity]
  split <;> norm_num

private theorem discrepancy {P : Finset Plane} {w : Plane × Plane → ℝ}
    (hle : ∀ q ∈ P ×ˢ P, w q ≤ 2) (ht : ∑ q ∈ P ×ˢ P, w q = quadrupleCount P)
    (S : Finset (Plane × Plane)) (hS : S ⊆ P ×ˢ P) :
    0 ≤ 2 * (S.card : ℝ) - ∑ q ∈ S, w q ∧
      2 * (S.card : ℝ) - ∑ q ∈ S, w q ≤ 2 * ((P.card : ℝ) + exceptionalPairs P) := by
  have diff (T : Finset (Plane × Plane)) :
      ∑ q ∈ T, (2-w q) = 2 * (T.card : ℝ) - ∑ q ∈ T, w q := by
    rw [sum_sub_distrib]; simp [mul_comm]
  rw [← diff]
  constructor
  · exact sum_nonneg fun q hq => sub_nonneg.mpr (hle q (hS hq))
  · calc
      _ ≤ ∑ q ∈ P ×ˢ P, (2 - w q) :=
        sum_le_sum_of_subset_of_nonneg hS fun q hq _ => sub_nonneg.mpr (hle q hq)
      _ = _ := by rw [diff, ht, quadrupleCount_eq]; simp [pairMass]; ring

/-- The unnormalized pair law is obtained from constant multiplicity two by deleting
at most twice the sum of the diagonal count and the exceptional-pair count. -/
theorem pinBase_discrepancy (P : Finset Plane) (S : Finset (Plane × Plane)) (hS : S ⊆ P ×ˢ P) :
    0 ≤ 2 * (S.card : ℝ) - ∑ q ∈ S, pinBaseWeight P q ∧
      2 * (S.card : ℝ) - ∑ q ∈ S, pinBaseWeight P q ≤
        2 * ((P.card : ℝ) + exceptionalPairs P) := by
  apply discrepancy (fun q _ => pinBaseWeight_le P q.1 q.2) _ S hS
  rw [sum_product]; rfl

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceWeakCounts.lean` -/

/-! Counts for ordered quadruples with three good bases, including all ordered projections. -/

namespace ErdosPinnedDistances
open _root_.Finset
noncomputable section
open Classical

abbrev SamplePoint := Plane × Plane × Plane × Plane

def sampleCoord (q : SamplePoint) : Fin 4 → Plane :=
  ![q.1,q.2.1,q.2.2.1,q.2.2.2]

def goodSamples (P : Finset Plane) : Finset SamplePoint :=
  (P ×ˢ P ×ˢ P ×ˢ P).filter fun q => GoodTriple P q.1 q.2.1 q.2.2.1 q.2.2.2

theorem goodSamples_card (P : Finset Plane) : ((goodSamples P).card : ℝ) = quadrupleCount P := by
  unfold goodSamples quadrupleCount completions
  rw [← Finset.sum_boole]
  simp only [sum_product, ← Finset.sum_boole]

theorem goodSamples_coord_mem {P : Finset Plane} {q : SamplePoint} (hq : q ∈ goodSamples P)
    (i : Fin 4) : sampleCoord q i ∈ P := by
  obtain ⟨x,a,b,c⟩ := q
  obtain ⟨hx,ha,hb,hc⟩ := (show x∈P ∧ a∈P ∧ b∈P ∧ c∈P by
    simpa only [mem_product] using (mem_filter.mp hq).1)
  fin_cases i <;> assumption

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceDisks.lean` -/

/-! Existence and nondegeneracy of the smallest disk covering a prescribed number of sites. -/

namespace ErdosPinnedDistances
open _root_.Finset _root_.Set
noncomputable section
def inDisk (P : Finset Plane) (o : Plane) (R : ℝ) := P.filter (fun p => dist p o ≤ R)

private theorem closed_disk_constraint (P : Finset Plane) (k : ℕ) :
    IsClosed {p : Plane × ℝ | k ≤ (inDisk P p.1 p.2).card} := by
  let admissible (S : Finset Plane) := {p : Plane × ℝ | ∀ x ∈ S, dist x p.1 ≤ p.2}
  have hf (S : Finset Plane) : IsClosed (admissible S) := by
    change IsClosed {p : Plane × ℝ | ∀ x ∈ S, dist x p.1 ≤ p.2}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_le (continuous_const.dist continuous_fst) continuous_snd
  have he : {p : Plane × ℝ | k ≤ (inDisk P p.1 p.2).card} =
      ⋃ S ∈ P.powersetCard k, admissible S := by
    ext p
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion]
    constructor
    · intro h
      obtain ⟨S,hS⟩ := powersetCard_nonempty.mpr h
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hS
      exact ⟨S,mem_powersetCard.mpr ⟨hs.trans (filter_subset ..),hc⟩,
        fun x hx => (mem_filter.mp (hs hx)).2⟩
    · rintro ⟨S,hS,hs⟩
      obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hS
      rw [← hc]
      exact card_le_card fun x hx => mem_filter.mpr ⟨hsub hx,hs x hx⟩
  rw [he]
  exact (P.powersetCard k).finite_toSet.isClosed_biUnion (fun S _ => hf S)

/-- There is a positive-radius disk containing at least k sites whose radius is minimal
over every center. This is valid for both small and large covering fractions. -/
theorem smallest_covering_disk (P : Finset Plane) (k : ℕ) (hk : 2 ≤ k) (hP : k ≤ P.card) :
    ∃ o : Plane, ∃ R : ℝ, 0 < R ∧ k ≤ (inDisk P o R).card ∧
      ∀ c r, k ≤ (inDisk P c r).card → R ≤ r := by
  have hne : P.Nonempty := card_pos.mp (by omega)
  obtain ⟨z,hz,hub⟩ := P.exists_max_image (fun x => dist x 0) hne
  let U := dist z 0
  have hu : 0 ≤ U := dist_nonneg
  let box := Metric.closedBall (0 : Plane) (2*U) ×ˢ Set.Icc 0 U
  let K := box ∩ {p : Plane × ℝ | k ≤ (inDisk P p.1 p.2).card}
  have initial : inDisk P 0 U = P := filter_eq_self.mpr hub
  have h₀ : ((0 : Plane),U) ∈ K :=
    ⟨⟨Metric.mem_closedBall.mpr (by simpa using (by linarith : 0 ≤ 2*U)), hu,le_rfl⟩,
      by change k ≤ (inDisk P 0 U).card; rwa [initial]⟩
  have hcompact : IsCompact K :=
    ((isCompact_closedBall _ _).prod isCompact_Icc).inter_right (closed_disk_constraint P k)
  obtain ⟨⟨o,R⟩,hmem,hmin⟩ := hcompact.exists_isMinOn ⟨_,h₀⟩ continuous_snd.continuousOn
  have hc : k ≤ (inDisk P o R).card := hmem.2
  have hR : 0 < R := by
    obtain ⟨a,ha,b,hb,hab⟩ := (one_lt_card (s := inDisk P o R)).mp (by omega)
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    have := dist_triangle_right a b o
    linarith [dist_pos.mpr hab]
  refine ⟨o,R,hR,hc,fun c r hcr => ?_⟩
  have hRU : R ≤ U := hmem.1.2.2
  by_cases hr : r ≤ U
  · obtain ⟨a,ha⟩ := (card_pos (s := inDisk P c r)).mp (by omega)
    obtain ⟨haP,har⟩ := mem_filter.mp ha
    have hbound : dist c 0 ≤ 2*U := by
      linarith [dist_triangle_left c 0 a,dist_comm a c,dist_comm a 0,hub a haP]
    have hr₀ : 0 ≤ r := le_trans dist_nonneg har
    exact hmin (show (c,r) ∈ K from ⟨⟨hbound,hr₀,hr⟩,hcr⟩)
  · linarith

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceWeakNormalize.lean` -/

/-! Crop after normalization at the smallest two-thirds disk. The discarded quadruples have
vanishing density; every disk of half the normalizing radius still contains at most three
quarters of the retained sites. -/

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceWeakLaws.lean` -/

/-! Push the retained sites and quadruples into the radius-three disk and compare their laws. -/

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceWeakCompact.lean` -/

/-! Weak extraction on the fixed compact disk after deleting escaping sites and quadruples. -/

namespace ErdosPinnedDistances
open _root_.MeasureTheory _root_.Filter _root_.Set
open scoped _root_.Topology _root_.ENNReal BoundedContinuousFunction
noncomputable section
private theorem eq_probability_of_test_le {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [HasOuterApproxClosed X] (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ∀ f : X →ᵇ ℝ, (∀ x, 0 ≤ f x) →
      (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν) : μ = ν := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  have leAll (f : X →ᵇ ℝ) : (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν := by
    have h' := h (f + BoundedContinuousFunction.const X ‖f‖) (fun x => by
      change 0 ≤ f x + ‖f‖
      linarith [(abs_le.mp (f.norm_coe_le_norm x)).1])
    change (∫ x, f x + ‖f‖ ∂μ) ≤ ∫ x, f x + ‖f‖ ∂ν at h'
    rw [integral_add (f.integrable μ) (integrable_const _),
      integral_add (f.integrable ν) (integrable_const _)] at h'
    simpa using h'
  intro f
  have hn := leAll (-f)
  change (∫ x, -(f x) ∂μ) ≤ ∫ x, -(f x) ∂ν at hn
  rw [integral_neg,integral_neg] at hn
  exact le_antisymm (leAll f) (neg_le_neg_iff.mp hn)

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceCritical.lean` -/

/-! Classification of the critical set after translation and orthogonal diagonalization of the
quartic in the paraboloid-lift proof. Coordinates are the two real entries after that change. -/

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceParaboloid.lean` -/

/-! Criticality in the original coordinates. Elimination also handles a nondiagonal quadratic
part, so diagonalizing the quadratic part is unnecessary in the algebraic proof. -/

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceSupport.lean` -/

/-! The critical point identity from the whitened paraboloid lift suffices for the
contradiction, including singularities of the quartic critical equations. -/

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceLiftSpan.lean` -/

/-! A nontrivial limiting law cannot have its paraboloid lift contained in an affine plane.
This removes the singular covariance case before whitening. -/

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceMoments.lean` -/

/-! The projection calculation for an isotropic continuous lift of the limiting site law. -/

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceCovariance.lean` -/

/-! Nondegeneracy and whitening of the actual centered paraboloid lift. -/

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceRigidity.lean` -/

/-! Impossibility of the nontrivial compact equal-distance limit with all six pair laws
equal to the product of the site law. This proves the continuous part of the first branch. -/

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceWeakConclusion.lean` -/

/-! The finite near-extremizers yield the impossible compact limiting law. -/

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceSequence.lean` -/

/-! Extracting a near-extremal sequence from failure of the exact headline statement. -/

/-! ### Upstream module `Conjectures/ErdosPinnedDistance.lean` -/

/-! Erdős's 1987 general-position assertions (3) and (5), with no restriction on circles. -/

namespace ErdosPinnedDistances

/-- The remaining disjunct allows arbitrary collinearities. -/
def NoFourMeanGap : Prop :=
  ∃ (η : ℝ) (N : ℕ), 0 < η ∧ ∀ P : Finset Plane, N ≤ P.card → NoFourCocircular P →
    (1/3 + η) * (P.card : ℝ)^2 < totalCount P

end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceIncidence.lean` -/

/-! Charging pin–base pairs on a line to exceptional pairs or mixed isosceles triples.
The rational parametrization at the end is for a horizontal carrier, as in Appendix A. -/

namespace ErdosPinnedDistances
open _root_.Finset EuclideanGeometry
noncomputable section
/-- Ordered triples with the pin and first base in the carrier subset, and the other base
outside that subset, at the same distance. -/
def mixedLineIncidences (P A : Finset Plane) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ A.erase x,
    (((P \ A).filter (fun z => dist x y = dist x z)).card : ℝ)

theorem collinear_circle_card_le_two {A : Finset Plane} (hA : Collinear ℝ (A : Set Plane))
    (x : Plane) (r : ℝ) : (A.filter (fun z => dist x z = r)).card ≤ 2 := by
  by_contra! hn
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp hn
  obtain ⟨ha',ha⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb',hb⟩ := Finset.mem_filter.mp hb
  obtain ⟨hc',hc⟩ := Finset.mem_filter.mp hc
  have hcol : Collinear ℝ ({a,b,c} : Set Plane) := hA.subset <| by
    intro z hz
    rcases hz with rfl | rfl | h
    · exact ha'
    · exact hb'
    · exact Set.mem_singleton_iff.mp h ▸ hc'
  have hcos : Cospherical ({a,b,c} : Set Plane) := by
    refine ⟨x,r,fun z hz => ?_⟩
    rcases hz with rfl | rfl | h
    · rwa [dist_comm]
    · rwa [dist_comm]
    · simpa [Set.mem_singleton_iff.mp h,dist_comm x c] using hc
  exact affineIndependent_iff_not_collinear_set.mp (hcos.affineIndependent_of_ne hab hac hbc) hcol

/-- Exact finite inequality used before the power-saving incidence estimate. -/
theorem carrier_pairs_le_exceptional_add_mixed {P A : Finset Plane} (hAP : A ⊆ P)
    (hA : Collinear ℝ (A : Set Plane)) :
    pairMass A ≤ exceptionalPairs P + mixedLineIncidences P A := by
  let bad (x y : Plane) : ℝ := if (fiber P x (dist x y)).card = 3 then 0 else 1
  let mixed (x y : Plane) : ℝ := (((P \ A).filter (fun z => dist x y = dist x z)).card : ℝ)
  have per (x y : Plane) : 1 ≤ bad x y + mixed x y := by
    by_cases h : (fiber P x (dist x y)).card = 3
    · have hex : ∃ z ∈ fiber P x (dist x y), z ∉ A := by
        by_contra! hn
        have hsub : fiber P x (dist x y) ⊆ A.filter (fun z => dist x z = dist x y) :=
          fun z hz => mem_filter.mpr ⟨hn z hz,(mem_filter.mp hz).2⟩
        have hle := (card_le_card hsub).trans (collinear_circle_card_le_two hA x (dist x y))
        omega
      obtain ⟨z,hz,hzA⟩ := hex
      have hpos : 0 < ((P \ A).filter (fun z => dist x y = dist x z)).card :=
        card_pos.mpr ⟨z,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_of_mem_erase (mem_filter.mp hz).1,hzA⟩,
          (mem_filter.mp hz).2.symm⟩⟩
      simp only [bad,h,ite_true,zero_add,mixed]
      exact_mod_cast hpos
    · simp [bad,h,mixed]
  have hbad : ∑ x ∈ A, ∑ y ∈ A.erase x, bad x y ≤ exceptionalPairs P := by
    calc
      _ ≤ ∑ x ∈ A, ∑ y ∈ P.erase x, bad x y := by
        apply sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg (erase_subset_erase _ hAP) ?_
        intro y _ _; unfold bad; split <;> norm_num
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg hAP
        intro x _ _
        apply sum_nonneg
        intro y _; unfold bad; split <;> norm_num
  have hsum : ∑ x ∈ A, ∑ _y ∈ A.erase x, (1 : ℝ) = pairMass A := by
    rw [← fiber_mass A]
    apply sum_congr rfl
    intro x _
    rw [sum_const, ← Nat.cast_sum, sum_fiber_card]
    simp
  calc
    pairMass A = _ := hsum.symm
    _ ≤ ∑ x ∈ A, ∑ y ∈ A.erase x, (bad x y + mixed x y) :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => per x y
    _ = (∑ x ∈ A, ∑ y ∈ A.erase x, bad x y) + mixedLineIncidences P A := by
      simp_rw [sum_add_distrib]; rfl
    _ ≤ _ := add_le_add_left hbad _

theorem carrier_slack_lower_bound {P A : Finset Plane} (hP : NoFourCocircular P)
    (hAP : A ⊆ P) (hA : Collinear ℝ (A : Set Plane)) :
    (pairMass A - mixedLineIncidences P A)/2 ≤ 3 * totalCount P - pairMass P := by
  linarith [carrier_pairs_le_exceptional_add_mixed hAP hA,exceptionalPairs_le_of_noFour hP]

/-- The scalar pin forced by a horizontal base and an off-axis site of height squared h. -/
def mixedPin (u h t : ℝ) : ℝ := (t+u)/2 - h/(2*(t-u))

theorem horizontal_incidence_iff (x y u v : ℝ) (hv : v ≠ 0) :
    (x-y)^2 = (x-u)^2 + v^2 ↔ y ≠ u ∧ x = mixedPin u (v^2) y := by
  constructor
  · intro he
    have h : y ≠ u := by rintro rfl; nlinarith [sq_pos_of_ne_zero hv]
    refine ⟨h,?_⟩
    unfold mixedPin
    field_simp [sub_ne_zero.mpr h]
    linarith only [he]
  · rintro ⟨hne,rfl⟩
    unfold mixedPin
    field_simp [sub_ne_zero.mpr hne]
    ring

/-- Two distinct coordinate values recover the original parameter rationally. -/
theorem mixedPin_inverse_identity (u h v j t : ℝ) (hu : t ≠ u) (hv : t ≠ v) :
    2*(mixedPin u h t-mixedPin v j t)*t =
      2*u*mixedPin u h t - 2*v*mixedPin v j t + v^2+j-u^2-h := by
  unfold mixedPin
  field_simp [sub_ne_zero.mpr hu,sub_ne_zero.mpr hv]
  ring

theorem mixedPin_strictMono_on_branch {u h s t : ℝ} (hh : 0 < h) (hlt : s < t)
    (hbranch : t < u ∨ u < s) : mixedPin u h s < mixedPin u h t := by
  have hprod : 0 < (s-u)*(t-u) := by
    rcases hbranch with h | h
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hlt.trans h)) (sub_neg.mpr h)
    · exact mul_pos (sub_pos.mpr h) (sub_pos.mpr (h.trans hlt))
  have hs : s ≠ u := by rcases hbranch with h | h <;> linarith
  have ht : t ≠ u := by rcases hbranch with h | h <;> linarith
  have he : mixedPin u h t - mixedPin u h s =
      (t-s)/2 * (1 + h/((s-u)*(t-u))) := by
    unfold mixedPin
    field_simp [sub_ne_zero.mpr hs,sub_ne_zero.mpr ht]
    ring
  apply sub_pos.mp
  rw [he]
  exact mul_pos (by linarith) (by positivity)

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceIncidenceCurves.lean` -/

/-! Algebraic rigidity of the two-coordinate curves in Appendix A. The discriminant of
the quadratic pin equation recovers the pole and positive residue. -/

namespace ErdosPinnedDistances
open _root_.Polynomial
noncomputable section

/-- The discriminant after pulling the pin equation back along one horizontal rational curve.
The coordinate is the displacement from its pole. -/
def pinDiscriminant (d h j : ℝ) : ℝ[X] :=
  (X^2 + C (2*d)*X - C h)^2 + C (4*j)*X^2

/-- A square polynomial discriminant forces the old and new poles and residues to agree. -/
theorem pinDiscriminant_square_rigid {d h j : ℝ} (hh : 0 < h) (hj : 0 < j)
    {p : ℝ[X]} (hp : p^2 = pinDiscriminant d h j) : d = 0 ∧ j = h := by
  have hdeg : (pinDiscriminant d h j).natDegree = 4 := by
    unfold pinDiscriminant
    compute_degree!
  have hdp : p.natDegree = 2 := by
    have he := congrArg natDegree hp
    rw [natDegree_pow, hdeg] at he
    omega
  let a := p.coeff 2
  let b := p.coeff 1
  let c := p.coeff 0
  have hp' : p = C c + C b*X + C a*X^2 := by
    simpa [Finset.sum_range_succ, a,b,c] using
      p.as_sum_range_C_mul_X_pow' (n := 3) (by omega)
  have he (x : ℝ) : (c+b*x+a*x^2)^2 - ((x^2+(2*d)*x-h)^2+(4*j)*x^2) = 0 := by
    have hd := congrArg (fun q : ℝ[X] => q.eval x) hp
    rw [hp'] at hd
    simpa [pinDiscriminant,sub_eq_zero] using hd
  have E₀ : c^2 = h^2 := by linear_combination he 0
  have E₄ : a^2 = 1 := by
    linear_combination (he (-2) - 4*he (-1) + 6*he 0 - 4*he 1 + he 2)/24
  have E₃ : 2*a*b = 4*d := by
    linear_combination (he 2 - he (-2) - 2*he 1 + 2*he (-1))/12
  have E₁ : 2*b*c = -4*d*h := by
    linear_combination (8*he 1 - 8*he (-1) - he 2 + he (-2))/12
  have E₂ : b^2+2*a*c = 4*d^2-2*h+4*j := by
    linear_combination (he (-1) + he 1 - 2*he 0)/2 - E₄
  have ha : a=1 ∨ a= -1 := by
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using E₄ : a^2 = (1:ℝ)^2))
  have hc := sq_eq_sq_iff_eq_or_eq_neg.mp E₀
  rcases ha with ha | ha <;> rcases hc with hc | hc <;> rw [ha] at E₃ E₂ <;> rw [hc] at E₁ E₂
  all_goals
    first
    | have hb : b = 2*d := by linarith only [E₃]
      rw [hb] at E₁ E₂
    | have hb : b = -(2*d) := by linarith only [E₃]
      rw [hb] at E₁ E₂
  all_goals
    first
    | exfalso; nlinarith only [E₂,hj]
    | have hz : d*h = 0 := by linarith only [E₁]
      exact ⟨(mul_eq_zero.mp hz).resolve_right (ne_of_gt hh),by nlinarith only [E₂]⟩

/-- Squares in the rational-function field which belong to the polynomial ring already
have a polynomial square root, by integral closedness. -/
theorem pinDiscriminant_fraction_square_rigid {d h j : ℝ} (hh : 0 < h) (hj : 0 < j)
    (p : RatFunc ℝ) (hp : p^2 = algebraMap ℝ[X] (RatFunc ℝ) (pinDiscriminant d h j)) :
    d = 0 ∧ j = h := by
  have hInt : IsIntegral ℝ[X] (p^2) := hp ▸ isIntegral_algebraMap
  obtain ⟨q,hq⟩ := (isIntegrallyClosed_iff (RatFunc ℝ)).mp
    (inferInstance : IsIntegrallyClosed ℝ[X]) (hInt.of_pow (by decide : 0 < 2))
  apply pinDiscriminant_square_rigid hh hj (p := q)
  apply (IsFractionRing.injective ℝ[X] (RatFunc ℝ))
  rw [map_pow,hq,hp]

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceIncidenceIntersections.lean` -/

/-! An elementary uniform bound for the intersections of the real parametrized curves
from Appendix A. The polynomial uses displacement from the first pole as coordinate. -/

namespace ErdosPinnedDistances
open _root_.Polynomial
noncomputable section

private def S (u h : ℝ) : ℝ[X] := X^2 + C (2*u)*X - C h
private def A (u h v : ℝ) : ℝ[X] := S u h * (X + C (u-v))
private def B (u v j : ℝ) : ℝ[X] := ((X + C (u+v))*(X+C (u-v)) - C j)*X
private def D_v1 (u v : ℝ) : ℝ[X] := 2*X*(X + C (u-v))
private def L (u h v j : ℝ) : ℝ[X] :=
  2*(C (u-v)*X^2 + C ((u-v)^2+j-h)*X - C (h*(u-v)))
private def M (u h v j p k q l : ℝ) : ℝ[X] :=
  C (2*p)*A u h v - C (2*q)*B u v j + C (q^2+l-p^2-k)*D_v1 u v
private def obstruction (u h v j p k q l : ℝ) : ℝ[X] :=
  (2*X*M u h v j p k q l - S u h*L u h v j)^2 -
    (L u h v j)^2*pinDiscriminant (u-p) h k

private theorem obstruction_natDegree (u h v j p k q l : ℝ) :
    (obstruction u h v j p k q l).natDegree ≤ 8 := by
  unfold obstruction S M A B D_v1 L pinDiscriminant S
  compute_degree!

private theorem L_ne_zero {u h v j : ℝ} (hh : 0 < h) (hne : (u,h) ≠ (v,j)) :
    L u h v j ≠ 0 := by
  intro hz
  have h₀ := congrArg (fun f : ℝ[X] => f.eval 0) hz
  simp [L] at h₀
  have huv : u = v := by rcases h₀ with h₀ | h₀ <;> linarith
  subst v
  have h₁ := congrArg (fun f : ℝ[X] => f.eval 1) hz
  simp [L] at h₁
  exact hne (Prod.ext rfl (by linarith))

private theorem obstruction_ne_zero {u h v j p k q l : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hne : (u,h) ≠ (v,j)) (hfirst : (u,h) ≠ (p,k)) : obstruction u h v j p k q l ≠ 0 := by
  intro hz
  let ι := algebraMap ℝ[X] (RatFunc ℝ)
  let N := 2*X*M u h v j p k q l - S u h*L u h v j
  have hL : ι (L u h v j) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective ℝ[X] (RatFunc ℝ))).mpr (L_ne_zero hh hne)
  have hEq : ι (N^2) = ι ((L u h v j)^2*pinDiscriminant (u-p) h k) :=
    congrArg ι (sub_eq_zero.mp hz)
  have hfrac : (ι N/ι (L u h v j))^2 = ι (pinDiscriminant (u-p) h k) := by
    rw [div_pow,div_eq_iff (pow_ne_zero _ hL)]
    simpa [map_pow,map_mul,mul_comm] using hEq
  obtain ⟨hup,hkh⟩ := pinDiscriminant_fraction_square_rigid hh hk _ hfrac
  exact hfirst (Prod.ext (sub_eq_zero.mp hup) hkh.symm)

private theorem obstruction_eval {u h v j p k q l t r : ℝ}
    (hu : t ≠ u) (hv : t ≠ v) (hp : r ≠ p) (hq : r ≠ q)
    (hX : mixedPin u h t = mixedPin p k r) (hY : mixedPin v j t = mixedPin q l r) :
    (obstruction u h v j p k q l).eval (t-u) = 0 := by
  let s := t-u
  let x := mixedPin u h t
  let y := mixedPin v j t
  have hS : (S u h).eval s = 2*s*x := by
    simp [S,s,x,mixedPin]
    field_simp [sub_ne_zero.mpr hu]
    ring
  have hA : (A u h v).eval s = (D_v1 u v).eval s*x := by
    simp only [A,eval_mul,hS,D_v1,eval_add,eval_X,eval_C,eval_ofNat]
    ring
  have hB : (B u v j).eval s = (D_v1 u v).eval s*y := by
    simp [B,D_v1,s,y,mixedPin]
    field_simp [sub_ne_zero.mpr hv]
    ring
  have hL : (L u h v j).eval s = 2*(D_v1 u v).eval s*(x-y) := by
    have hy : (L u h v j).eval s = 2*((A u h v).eval s-(B u v j).eval s) := by
      simp [L,A,B,S]; ring
    rw [hy,hA,hB]; ring
  have hR := mixedPin_inverse_identity p k q l r hp hq
  rw [← hX,← hY] at hR
  have hM : (M u h v j p k q l).eval s = (L u h v j).eval s*r := by
    simp only [M,eval_add,eval_sub,eval_mul,eval_C,hA,hB,hL]
    linear_combination -(D_v1 u v).eval s*hR
  have hsq : (r-x)^2=(x-p)^2+k := by
    change (r-mixedPin u h t)^2 = (mixedPin u h t-p)^2+k
    rw [hX]; unfold mixedPin
    field_simp [sub_ne_zero.mpr hp]; ring
  have hDis : (pinDiscriminant (u-p) h k).eval s = (2*s*(x-p))^2 + 4*k*s^2 := by
    have H : s^2 + 2*u*s - h = 2*s*x := by simpa [S] using hS
    simp only [pinDiscriminant,eval_add,eval_pow,eval_sub,eval_X,eval_mul,eval_C]
    have HH : s^2+2*(u-p)*s-h=2*s*(x-p) := by linarith only [H]
    rw [HH]
  change (obstruction u h v j p k q l).eval s = 0
  simp only [obstruction,eval_sub,eval_pow,eval_mul,eval_ofNat,eval_X,hM,hS,hDis]
  linear_combination 4*s^2*((L u h v j).eval s)^2*hsq

private theorem parameters_le_eight_of_first_ne {u h v j p k q l : ℝ} {T : Finset ℝ}
    (hh : 0 < h) (hk : 0 < k) (hne : (u,h) ≠ (v,j)) (hfirst : (u,h) ≠ (p,k))
    (hT : ∀ t ∈ T, t ≠ u ∧ t ≠ v ∧ ∃ r, r ≠ p ∧ r ≠ q ∧
      mixedPin u h t = mixedPin p k r ∧ mixedPin v j t = mixedPin q l r) :
    T.card ≤ 8 := by
  classical
  let f := obstruction u h v j p k q l
  let τ : ℝ ↪ ℝ := ⟨fun t => t-u,fun _ _ h => sub_left_inj.mp h⟩
  have hroots : (T.map τ).val ⊆ f.roots := by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hs
    obtain ⟨hu,hv,r,hp,hq,hx,hy⟩ := hT t ht
    exact (Polynomial.mem_roots (obstruction_ne_zero hh hk hne hfirst)).mpr
      (obstruction_eval hu hv hp hq hx hy)
  exact (Finset.card_map (f := τ)).symm ▸
    ((card_le_degree_of_subset_roots hroots).trans (obstruction_natDegree ..))

/-- Any two different ordered pairs of distinct poles/residues have at most eight
parameters on the first curve whose image lies on the second curve. -/
theorem mixedPin_common_parameters_le_eight {u h v j p k q l : ℝ} {T : Finset ℝ}
    (hh : 0 < h) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (hne : (u,h) ≠ (v,j)) (hdiff : ((u,h),(v,j)) ≠ ((p,k),(q,l)))
    (hT : ∀ t ∈ T, t ≠ u ∧ t ≠ v ∧ ∃ r, r ≠ p ∧ r ≠ q ∧
      mixedPin u h t = mixedPin p k r ∧ mixedPin v j t = mixedPin q l r) :
    T.card ≤ 8 := by
  by_cases hfirst : (u,h) = (p,k)
  · have hsecond : (v,j) ≠ (q,l) := fun he => hdiff (Prod.ext hfirst he)
    apply parameters_le_eight_of_first_ne hj hl (Ne.symm hne) hsecond
    intro t ht
    obtain ⟨hu,hv,r,hp,hq,hx,hy⟩ := hT t ht
    exact ⟨hv,hu,r,hq,hp,hy,hx⟩
  · exact parameters_le_eight_of_first_ne hh hk hne hfirst hT

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceIncidenceGrid.lean` -/

/-! Grid cells for the Cartesian incidence estimate in Appendix A. -/

namespace ErdosPinnedDistances
open _root_.Finset
noncomputable section

abbrev MixedCurve := (ℝ × ℝ) × (ℝ × ℝ)

def MixedCurve.Valid (c : MixedCurve) : Prop :=
  0 < c.1.2 ∧ 0 < c.2.2 ∧ c.1 ≠ c.2

def MixedCurve.atParameter (c : MixedCurve) (t : ℝ) : ℝ × ℝ :=
  (mixedPin c.1.1 c.1.2 t, mixedPin c.2.1 c.2.2 t)

def MixedCurve.Contains (c : MixedCurve) (z : ℝ × ℝ) : Prop :=
  ∃ t, t ≠ c.1.1 ∧ t ≠ c.2.1 ∧ c.atParameter t = z

/-- Any finite subset of the intersection of two distinct curves has at most eight points. -/
theorem MixedCurve.common_points_le_eight {c d : MixedCurve} (hc : c.Valid) (hd : d.Valid)
    (hne : c ≠ d) {Z : Finset (ℝ × ℝ)}
    (hZ : ∀ z ∈ Z, c.Contains z ∧ d.Contains z) : Z.card ≤ 8 := by
  classical
  let witness (z : ℝ × ℝ) := if hz : z ∈ Z then Classical.choose (hZ z hz).1 else 0
  have hw (z) (hz : z ∈ Z) : witness z ≠ c.1.1 ∧ witness z ≠ c.2.1 ∧ c.atParameter (witness z) = z := by
    simpa [witness,hz] using Classical.choose_spec (hZ z hz).1
  have hinj : Set.InjOn witness (Z : Set (ℝ × ℝ)) := by
    intro z hz w hW he
    exact ((hw z hz).2.2).symm.trans ((congrArg c.atParameter he).trans (hw w hW).2.2)
  rw [← card_image_iff.mpr hinj]
  apply mixedPin_common_parameters_le_eight hc.1 hc.2.1 hd.1 hd.2.1 hc.2.2 hne
  intro t ht
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
  obtain ⟨r,hr,hs,he⟩ := (hZ z hz).2
  have hh := (hw z hz).2.2.trans he.symm
  exact ⟨(hw z hz).1,(hw z hz).2.1,r,hr,hs,congrArg Prod.fst hh,congrArg Prod.snd hh⟩

/-- Count incidences in one grid cell. A curve through at least nine points owns a
nine-point subset which cannot occur on any other curve. -/
theorem mixedCurve_cell_bound (F : Finset MixedCurve) (hF : ∀ c ∈ F, c.Valid)
    (C : Finset (ℝ × ℝ)) [DecidableRel MixedCurve.Contains] :
    ∑ c ∈ F, (C.filter c.Contains).card ≤
      8 * (F.filter (fun c => (C.filter c.Contains).Nonempty)).card + C.card^10 := by
  classical
  let B (c : MixedCurve) := C.filter c.Contains
  let Rich := F.filter fun c => 9 ≤ (B c).card
  have hExists (c) (hc : c ∈ Rich) : ∃ T ⊆ B c, T.card = 9 :=
    exists_subset_card_eq (mem_filter.mp hc).2
  let chosen (c) := if hc : c ∈ Rich then Classical.choose (hExists c hc) else ∅
  have hch (c) (hc : c ∈ Rich) : chosen c ⊆ B c ∧ (chosen c).card = 9 := by
    simpa [chosen,hc] using Classical.choose_spec (hExists c hc)
  have hRich : Rich.card ≤ C.card^9 := by
    calc
      _ ≤ (C.powersetCard 9).card := by
        apply card_le_card_of_injOn chosen
        · intro c hc
          exact mem_powersetCard.mpr ⟨(hch c hc).1.trans (filter_subset ..),(hch c hc).2⟩
        · intro c hc d hd hcd
          by_contra hne
          have h8 := MixedCurve.common_points_le_eight (hF c (mem_filter.mp hc).1)
            (hF d (mem_filter.mp hd).1) hne (Z := chosen c) (by
              intro z hz
              exact ⟨(mem_filter.mp ((hch c hc).1 hz)).2,
                (mem_filter.mp ((hch d hd).1 (hcd ▸ hz))).2⟩)
          rw [(hch c hc).2] at h8
          omega
      _ ≤ _ := by rw [card_powersetCard]; exact Nat.choose_le_pow ..
  have per (c : MixedCurve) : (B c).card ≤
      (if (B c).Nonempty then 8 else 0) + (if 9 ≤ (B c).card then C.card else 0) := by
    have hb := card_le_card (filter_subset c.Contains C)
    by_cases hr : 9 ≤ (B c).card
    · simp only [hr,ite_true]; unfold B; omega
    · by_cases ha : (B c).Nonempty
      · simp [ha,hr]; omega
      · simp [not_nonempty_iff_eq_empty.mp ha]
  calc
    _ ≤ ∑ c ∈ F, ((if (B c).Nonempty then 8 else 0) + (if 9 ≤ (B c).card then C.card else 0)) :=
      sum_le_sum fun c _ => per c
    _ = 8*(F.filter (fun c => (B c).Nonempty)).card + C.card*Rich.card := by
      rw [sum_add_distrib]; simp [Rich,sum_ite,mul_comm]
    _ ≤ _ := by
      have := Nat.mul_le_mul_left C.card hRich
      rw [show C.card^10 = C.card*C.card^9 by ring]
      exact Nat.add_le_add_left this _

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceIncidenceBlocks.lean` -/

/-! A rank grid for Cartesian products. Each monotone branch of a pair of scalar pins
visits at most twice the number of coordinate blocks. -/

namespace ErdosPinnedDistances
open _root_.Finset
noncomputable section

private def axisRank (A : Finset ℝ) (x : ℝ) : ℕ := (A.filter (· < x)).card

private theorem rank_mono (A : Finset ℝ) : Monotone (axisRank A) := by
  intro x y hxy
  exact card_le_card (fun _ ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.trans_le hxy⟩)

private theorem rank_strict (A : Finset ℝ) : StrictMonoOn (axisRank A) (A : Set ℝ) := by
  intro x hx y _ hxy
  apply card_lt_card
  apply (ssubset_iff_of_subset (fun _ ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.trans hxy⟩)).mpr
  exact ⟨x,mem_filter.mpr ⟨hx,hxy⟩,by simp⟩

private def axisBlock (A : Finset ℝ) (b i : ℕ) := A.filter (fun x => axisRank A x / b = i)

private theorem block_card (A : Finset ℝ) {b : ℕ} (hb : 0 < b) (i : ℕ) :
    (axisBlock A b i).card ≤ b := by
  calc
   _ ≤ (range b).card := ?_
   _ = b := card_range b
  apply card_le_card_of_injOn (fun x => axisRank A x % b)
  · intro x _; exact mem_range.mpr (Nat.mod_lt _ hb)
  · intro x hx y hy he
    obtain ⟨hx',hbx⟩ := mem_filter.mp hx
    obtain ⟨hy',hby⟩ := mem_filter.mp hy
    apply (rank_strict A).injOn hx' hy'
    have eu := Nat.div_add_mod (axisRank A x) b
    have ev := Nat.div_add_mod (axisRank A y) b
    rw [hbx] at eu; rw [hby] at ev
    exact eu.symm.trans ((congrArg (b*i + ·) he).trans ev)

private def gridIndex (A : Finset ℝ) (b : ℕ) (z : ℝ × ℝ) : ℕ × ℕ :=
  (axisRank A z.1 / b, axisRank A z.2 / b)
private def gridCell (A : Finset ℝ) (b : ℕ) (i : ℕ × ℕ) :=
  axisBlock A b i.1 ×ˢ axisBlock A b i.2
private def grid (A : Finset ℝ) (b : ℕ) :=
  range (A.card/b+1) ×ˢ range (A.card/b+1)

private theorem cell_mem {A : Finset ℝ} {b : ℕ} {i : ℕ × ℕ} {z : ℝ × ℝ} :
    z ∈ gridCell A b i ↔ z ∈ A ×ˢ A ∧ gridIndex A b z = i := by
  simp [gridCell,axisBlock,gridIndex,Prod.ext_iff,and_assoc,and_left_comm]

private theorem index_mem (A : Finset ℝ) (b : ℕ) (z : ℝ × ℝ) : gridIndex A b z ∈ grid A b := by
  have h (x : ℝ) : axisRank A x / b < A.card/b+1 :=
    Nat.lt_succ_of_le (Nat.div_le_div_right (card_le_card (filter_subset (· < x) A)))
  exact mem_product.mpr ⟨mem_range.mpr (h z.1),mem_range.mpr (h z.2)⟩

/-- On each of the four possible pole-side combinations both coordinates increase. -/
private theorem branch_mono {c : MixedCurve} (hc : c.Valid) {r t : ℝ} (hrt : r ≤ t)
    (hr : r ≠ c.1.1 ∧ r ≠ c.2.1) (ht : t ≠ c.1.1 ∧ t ≠ c.2.1)
    (hs : (decide (r<c.1.1),decide (r<c.2.1)) = (decide (t<c.1.1),decide (t<c.2.1))) :
    (c.atParameter r).1 ≤ (c.atParameter t).1 ∧ (c.atParameter r).2 ≤ (c.atParameter t).2 := by
  rcases hrt.eq_or_lt with rfl | hlt
  · exact ⟨le_rfl,le_rfl⟩
  have step {u h : ℝ} (hh : 0 < h) (hr' : r ≠ u)
      (he : decide (r<u) = decide (t<u)) : mixedPin u h r ≤ mixedPin u h t := by
    apply le_of_lt (mixedPin_strictMono_on_branch hh hlt ?_)
    by_cases hu : r < u
    · left; simpa [hu] using he.symm
    · right; exact lt_of_le_of_ne (le_of_not_gt hu) hr'.symm
  exact ⟨step hc.1 hr.1 (congrArg Prod.fst hs),step hc.2.1 hr.2 (congrArg Prod.snd hs)⟩

private theorem visited_cells_bound (c : MixedCurve) (hc : c.Valid) (A : Finset ℝ) (b : ℕ)
    [DecidablePred c.Contains] :
    ((grid A b).filter fun i => ((gridCell A b i).filter c.Contains).Nonempty).card ≤
      4*(2*(A.card/b+1)) := by
  classical
  let U := (grid A b).filter fun i => ((gridCell A b i).filter c.Contains).Nonempty
  have H (i) (hi : i ∈ U) : ∃ t, (t ≠ c.1.1 ∧ t ≠ c.2.1) ∧ gridIndex A b (c.atParameter t) = i := by
    obtain ⟨z,hz⟩ := (mem_filter.mp hi).2
    obtain ⟨hz',r,hr,ht,rfl⟩ := mem_filter.mp hz
    exact ⟨r,⟨hr,ht⟩,(cell_mem.mp hz').2⟩
  let t (i) := if hi : i ∈ U then Classical.choose (H i hi) else 0
  have ht (i) (hi : i ∈ U) : (t i ≠ c.1.1 ∧ t i ≠ c.2.1) ∧ gridIndex A b (c.atParameter (t i)) = i := by
    simpa [t,hi] using Classical.choose_spec (H i hi)
  let side (i) := (decide (t i < c.1.1),decide (t i < c.2.1))
  let tag (i : ℕ × ℕ) := (side i, i.1+i.2)
  let Q := (univ : Finset (Bool × Bool)) ×ˢ range (2*(A.card/b+1))
  have hm {i j} (hi : i ∈ U) (hj : j ∈ U) (he : side i = side j) (hij : t i ≤ t j) :
      i.1 ≤ j.1 ∧ i.2 ≤ j.2 := by
    obtain ⟨hx,hy⟩ := branch_mono hc hij (ht i hi).1 (ht j hj).1 he
    rw [← (ht i hi).2,← (ht j hj).2]
    exact ⟨Nat.div_le_div_right (rank_mono A hx),Nat.div_le_div_right (rank_mono A hy)⟩
  have htag : Set.InjOn tag (U : Set (ℕ × ℕ)) := by
    intro i hi j hj he
    have he₁ : side i = side j := congrArg Prod.fst he
    have he₂ : i.1+i.2 = j.1+j.2 := congrArg Prod.snd he
    rcases le_total (t i) (t j) with hij | hji
    · obtain ⟨h₁,h₂⟩ := hm hi hj he₁ hij
      exact Prod.ext (by omega) (by omega)
    · obtain ⟨h₁,h₂⟩ := hm hj hi he₁.symm hji
      exact Prod.ext (by omega) (by omega)
  have hcard : U.card ≤ Q.card := by
    apply card_le_card_of_injOn tag _ htag
    intro i hi
    have ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hi).1
    apply mem_product.mpr; refine ⟨mem_univ _,mem_range.mpr ?_⟩
    have h₁' := mem_range.mp h₁
    have h₂' := mem_range.mp h₂
    change i.1+i.2 < 2*(A.card/b+1); omega
  simpa [Q] using hcard

/-- Finite Cartesian incidence estimate. The block width may be chosen independently
of the input size. Choosing it on the scale of the nineteenth root gives the power
saving needed for the mixed line count. -/
theorem mixedCurve_grid_bound (F : Finset MixedCurve) (hF : ∀ c ∈ F, c.Valid)
    (A : Finset ℝ) {b : ℕ} (hb : 0 < b) [DecidableRel MixedCurve.Contains] :
    ∑ c ∈ F, ((A ×ˢ A).filter c.Contains).card ≤
      64*F.card*(A.card/b+1) + (A.card/b+1)^2*b^20 := by
  classical
  let G := grid A b
  let hit (c : MixedCurve) (i : ℕ × ℕ) := ((gridCell A b i).filter c.Contains).Nonempty
  have split (c : MixedCurve) : ((A ×ˢ A).filter c.Contains).card =
      ∑ i ∈ G, ((gridCell A b i).filter c.Contains).card := by
    rw [card_eq_sum_card_fiberwise (f := gridIndex A b) (t := G) (fun z _ => index_mem A b z)]
    apply sum_congr rfl; intro i _; congr 1; ext z; simp only [mem_filter,cell_mem]; tauto
  have per (i : ℕ × ℕ) : ∑ c ∈ F, ((gridCell A b i).filter c.Contains).card ≤
      8*(F.filter (fun c => hit c i)).card + b^20 := by
    apply (mixedCurve_cell_bound F hF _).trans
    apply Nat.add_le_add_left
    have hC : (gridCell A b i).card ≤ b^2 := by
      rw [gridCell,card_product,pow_two]
      exact Nat.mul_le_mul (block_card A hb _) (block_card A hb _)
    exact (Nat.pow_le_pow_left hC 10).trans_eq (by ring)
  have hits : ∑ i ∈ G, (F.filter fun c => hit c i).card ≤
      F.card*(4*(2*(A.card/b+1))) := by
    calc
      _ = ∑ c ∈ F, (G.filter fun i => hit c i).card := by
        simp only [card_filter]; rw [sum_comm]
      _ ≤ ∑ _c ∈ F, 4*(2*(A.card/b+1)) :=
        sum_le_sum fun c hc => visited_cells_bound c (hF c hc) A b
      _ = _ := by simp
  calc
    _ = ∑ i ∈ G, ∑ c ∈ F, ((gridCell A b i).filter c.Contains).card := by
      simp_rw [split]; rw [sum_comm]
    _ ≤ ∑ i ∈ G, (8*(F.filter (fun c => hit c i)).card + b^20) :=
      sum_le_sum fun i _ => per i
    _ = 8*(∑ i ∈ G, (F.filter fun c => hit c i).card) + (A.card/b+1)^2*b^20 := by
      rw [sum_add_distrib,← mul_sum]; simp [G,grid,pow_two]
    _ ≤ _ := by
      apply Nat.add_le_add_right
      exact (Nat.mul_le_mul_left 8 hits).trans_eq (by ring)

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceIncidenceMoment.lean` -/

/-! The second moment converts the Cartesian curve estimate into an estimate for
mixed incidences on a line, in axis coordinates. -/

namespace ErdosPinnedDistances
open _root_.Finset
noncomputable section

/-- Functions in the family whose value is an axis site at the given parameter. -/
def activePins (A : Finset ℝ) (F : Finset (ℝ × ℝ)) (t : ℝ) :=
  F.filter fun u => t ≠ u.1 ∧ mixedPin u.1 u.2 t ∈ A

private def mixedParameters (A : Finset ℝ) (c : MixedCurve) :=
  A.filter fun t => t ≠ c.1.1 ∧ t ≠ c.2.1 ∧ c.atParameter t ∈ A ×ˢ A

private theorem parameter_card (c : MixedCurve) (hc : c.Valid) (A : Finset ℝ)
    [DecidablePred c.Contains] :
    (mixedParameters A c).card ≤ 2*((A ×ˢ A).filter c.Contains).card := by
  classical
  let Z := (A ×ˢ A).filter c.Contains
  let f (t : ℝ) := (decide (t < c.1.1), c.atParameter t)
  have hh : (mixedParameters A c).card ≤ ((univ : Finset Bool) ×ˢ Z).card := by
    apply card_le_card_of_injOn f
    · intro t ht
      obtain ⟨_,ht₁,ht₂,htA⟩ := mem_filter.mp ht
      exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨htA,t,ht₁,ht₂,rfl⟩⟩
    · intro r hr t ht he
      have hrt : decide (r<c.1.1) = decide (t<c.1.1) := congrArg Prod.fst he
      have hx : mixedPin c.1.1 c.1.2 r = mixedPin c.1.1 c.1.2 t :=
        congrArg (fun z : Bool × (ℝ × ℝ) => z.2.1) he
      have step {a b : ℝ} (hab : a < b) (ha : a ≠ c.1.1)
          (hs : decide (a<c.1.1) = decide (b<c.1.1)) :
          mixedPin c.1.1 c.1.2 a < mixedPin c.1.1 c.1.2 b := by
        apply mixedPin_strictMono_on_branch hc.1 hab
        by_cases hside : a<c.1.1
        · left; simpa [hside] using hs.symm
        · exact Or.inr (lt_of_le_of_ne (le_of_not_gt hside) ha.symm)
      rcases lt_trichotomy r t with h | h | h
      · exact False.elim ((step h (mem_filter.mp hr).2.1 hrt).ne hx)
      · exact h
      · exact False.elim ((step h (mem_filter.mp ht).2.1 hrt.symm).ne hx.symm)
  simpa [Z] using hh

/-- A finite form of Appendix A's mixed-incidence estimate. Here `A` contains axis
coordinates, and each member of `F` consists of a pole and a positive squared height. -/
theorem mixedPin_second_moment (A : Finset ℝ) (F : Finset (ℝ × ℝ))
    (hF : ∀ f ∈ F, 0 < f.2) {b : ℕ} (hb : 0 < b) :
    (∑ t ∈ A, (activePins A F t).card)^2 ≤
      A.card*(A.card*F.card + 2*(64*F.card^2*(A.card/b+1) + (A.card/b+1)^2*b^20)) := by
  classical
  let K : Finset MixedCurve := F.offDiag
  have valid (c) (hc : c ∈ K) : c.Valid :=
    ⟨hF _ (mem_offDiag.mp hc).1,hF _ (mem_offDiag.mp hc).2.1,(mem_offDiag.mp hc).2.2⟩
  have H (t : ℝ) : (activePins A F t).offDiag = K.filter (fun c => t ≠ c.1.1 ∧ t ≠ c.2.1 ∧ c.atParameter t ∈ A ×ˢ A) := by
    ext c; simp [activePins,K,mem_offDiag,MixedCurve.atParameter,and_assoc,and_left_comm,and_comm]
  have HD : ∑ t ∈ A, (activePins A F t).offDiag.card = ∑ c ∈ K, (mixedParameters A c).card := by
    simp_rw [H]; simp only [card_filter,mixedParameters]; rw [sum_comm]
  have hK : K.card ≤ F.card^2 := by simp [K,offDiag_card,pow_two]
  let bound := 64*F.card^2*(A.card/b+1) + (A.card/b+1)^2*b^20
  have hB : ∑ c ∈ K, ((A ×ˢ A).filter c.Contains).card ≤ bound := by
    exact (mixedCurve_grid_bound K valid A hb).trans (by change 64*K.card*(A.card/b+1) + _ ≤ 64*F.card^2*(A.card/b+1) + _; gcongr)
  have hSum : ∑ t ∈ A, (activePins A F t).card^2 ≤ A.card*F.card + 2*bound := by
    have h₁ (t : ℝ) : (activePins A F t).card^2 = (activePins A F t).card + (activePins A F t).offDiag.card := by
      rw [offDiag_card,pow_two]; have := Nat.le_mul_self (activePins A F t).card; omega
    simp_rw [h₁]; rw [sum_add_distrib,HD]
    apply Nat.add_le_add
    · calc
        _ ≤ ∑ _t ∈ A, F.card := sum_le_sum fun t _ => card_le_card (filter_subset ..)
        _ = _ := by simp
    · calc
        _ ≤ ∑ c ∈ K, 2*((A ×ˢ A).filter c.Contains).card := sum_le_sum fun c hc => parameter_card c (valid c hc) A
        _ = _ := (mul_sum ..).symm
        _ ≤ _ := Nat.mul_le_mul_left 2 hB
  exact (sq_sum_le_card_mul_sum_sq (s := A) (f := fun t => (activePins A F t).card)).trans
    (Nat.mul_le_mul_left A.card hSum)

/-- For any width `b` with `b^19 ≤ n`, the square of the incidence count gains a
factor `b` over the trivial fourth-power estimate. -/
theorem mixedPin_power_saving (A : Finset ℝ) (F : Finset (ℝ × ℝ))
    (hF : ∀ f ∈ F, 0 < f.2) {n b : ℕ} (hA : A.card ≤ n) (hFn : F.card ≤ n)
    (hb : 0 < b) (hn : b^19 ≤ n) :
    b*(∑ t ∈ A, (activePins A F t).card)^2 ≤ 265*n^4 := by
  let Q := A.card/b+1
  have hbn : b ≤ n := (Nat.le_self_pow (by decide : 19 ≠ 0) b).trans hn
  have hQ : Q*b ≤ 2*n := by
    have h := Nat.div_mul_le_self A.card b
    dsimp [Q]; rw [Nat.add_mul]; omega
  have hFirst : b*A.card^2*F.card ≤ n^4 := by calc
    _ ≤ n*n^2*n := by gcongr
    _ = _ := by ring
  have hSecond : 128*(Q*b)*A.card*F.card^2 ≤ 256*n^4 := by calc
    _ ≤ 128*(2*n)*n*n^2 := by gcongr
    _ = _ := by ring
  have hThird : 2*A.card*(Q*b)^2*b^19 ≤ 8*n^4 := by calc
    _ ≤ 2*n*(2*n)^2*n := by gcongr
    _ = _ := by ring
  calc
    _ ≤ b*(A.card*(A.card*F.card + 2*(64*F.card^2*Q + Q^2*b^20))) :=
      Nat.mul_le_mul_left b (mixedPin_second_moment A F hF hb)
    _ = b*A.card^2*F.card + 128*(Q*b)*A.card*F.card^2 + 2*A.card*(Q*b)^2*b^19 := by ring
    _ ≤ n^4 + 256*n^4 + 8*n^4 := Nat.add_le_add (Nat.add_le_add hFirst hSecond) hThird
    _ = _ := by ring

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceIncidencePlane.lean` -/

/-! Frame coordinates for mixed incidences on an arbitrary line of the Euclidean plane. -/

namespace ErdosPinnedDistances
open _root_.Finset
noncomputable section
/-- Coordinates in the direction `v` and its quarter turn, both scaled by `‖v‖`. -/
def lineFrame (o v z : Plane) : ℝ × ℝ :=
  ((z 0-o 0)*v 0 + (z 1-o 1)*v 1, (z 1-o 1)*v 0 - (z 0-o 0)*v 1)

/-- Sites on the line through `o` in the direction `v`. -/
def carrierSites (P : Finset Plane) (o v : Plane) := P.filter (fun z => (lineFrame o v z).2 = 0)

private theorem dir_pos {v : Plane} (hv : v ≠ 0) : 0 < v 0^2+v 1^2 := by
  by_contra! hn
  have ha : v 0 = 0 := by nlinarith [sq_nonneg (v 0),sq_nonneg (v 1)]
  have hb : v 1 = 0 := by nlinarith [sq_nonneg (v 0),sq_nonneg (v 1)]
  exact hv (PiLp.ext (by intro i; fin_cases i <;> assumption))

private theorem frame_inj (o : Plane) {v : Plane} (hv : v ≠ 0) : Function.Injective (lineFrame o v) := by
  intro z w he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  dsimp [lineFrame] at hx hy
  have h₀ : (z 0-w 0)*(v 0^2+v 1^2) = 0 := by linear_combination v 0*hx-v 1*hy
  have h₁ : (z 1-w 1)*(v 0^2+v 1^2) = 0 := by linear_combination v 1*hx+v 0*hy
  apply PiLp.ext; intro i; fin_cases i
  · exact sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_right (dir_pos hv).ne')
  · exact sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_right (dir_pos hv).ne')

private theorem frame_dist (o v x y : Plane) :
    ((lineFrame o v x).1 - (lineFrame o v y).1)^2 + ((lineFrame o v x).2 - (lineFrame o v y).2)^2 =
      (v 0^2+v 1^2)*dist x y^2 := by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]
  simp only [Real.dist_eq,sq_abs,lineFrame]; ring

private theorem frame_axis_incidence {o v x y z : Plane}
    (hx : (lineFrame o v x).2 = 0) (hy : (lineFrame o v y).2 = 0)
    (hz : (lineFrame o v z).2 ≠ 0) (hd : dist x y = dist x z) :
    (lineFrame o v y).1 ≠ (lineFrame o v z).1 ∧
    (lineFrame o v x).1 = mixedPin (lineFrame o v z).1 ((lineFrame o v z).2^2) (lineFrame o v y).1 := by
  apply (horizontal_incidence_iff _ _ _ _ hz).mp
  have h := (frame_dist o v x y).trans ((congrArg (fun d : ℝ => (v 0^2+v 1^2)*d^2) hd).trans
    (frame_dist o v x z).symm)
  simpa [hx,hy] using h

private def frameParameter (o v z : Plane) := ((lineFrame o v z).1,(lineFrame o v z).2^2)

/-- Frame coordinates count every off-axis function at most twice. -/
private theorem frame_count {o v : Plane} (hv : v ≠ 0) (P : Finset Plane) :
    let A := carrierSites P o v
    let X := A.image (fun z => (lineFrame o v z).1)
    let F := (P \ A).image (frameParameter o v)
    mixedLineIncidences P A ≤ 2*∑ t ∈ X, ((activePins X F t).card : ℝ) := by
  classical
  intro A X F
  let B := P \ A
  let x (z) := (lineFrame o v z).1
  let f := frameParameter o v
  have hA {z} (hz : z ∈ A) : (lineFrame o v z).2 = 0 := (mem_filter.mp hz).2
  have hB {z} (hz : z ∈ B) : (lineFrame o v z).2 ≠ 0 := fun h =>
    (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,h⟩)
  have hinj : Set.InjOn x (A : Set Plane) := fun z hz w hw he =>
    frame_inj o hv (Prod.ext he ((hA hz).trans (hA hw).symm))
  have pin (y z) (hy : y ∈ A) (hz : z ∈ B) :
      (A.filter (fun a => dist a y = dist a z)).card ≤
      (if f z ∈ activePins X F (x y) then 1 else 0) := by
    let W := A.filter (fun a => dist a y = dist a z)
    by_cases hW : W.Nonempty
    · obtain ⟨a,ha⟩ := hW
      obtain ⟨ha',he⟩ := mem_filter.mp ha
      obtain ⟨hneq,hpin⟩ := frame_axis_incidence (hA ha') (hA hy) (hB hz) he
      have hf : f z ∈ activePins X F (x y) :=
        mem_filter.mpr ⟨mem_image_of_mem _ hz,hneq,hpin ▸ mem_image_of_mem x ha'⟩
      simp only [hf,ite_true]; apply card_le_one.mpr
      intro r hr s hs
      obtain ⟨hr',he₁⟩ := mem_filter.mp hr
      obtain ⟨hs',he₂⟩ := mem_filter.mp hs
      exact hinj hr' hs' (((frame_axis_incidence (hA hr') (hA hy) (hB hz) he₁).2).trans
        (frame_axis_incidence (hA hs') (hA hy) (hB hz) he₂).2.symm)
    · have he : W.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hW)
      change W.card ≤ _
      rw [he]; exact Nat.zero_le _
  have two (t : ℝ) : (B.filter fun z => f z ∈ activePins X F t).card ≤ 2*(activePins X F t).card := by
    let tag (z : Plane) := (decide ((lineFrame o v z).2 < 0),f z)
    calc
      _ ≤ ((univ : Finset Bool) ×ˢ activePins X F t).card := by
        apply card_le_card_of_injOn tag
        · intro z hz; exact mem_product.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩
        · intro z _ w _ he
          have he₀ : (lineFrame o v z).1 = (lineFrame o v w).1 := congrArg (fun k : Bool × (ℝ × ℝ) => k.2.1) he
          have he₁ : (lineFrame o v z).2^2 = (lineFrame o v w).2^2 := congrArg (fun k : Bool × (ℝ × ℝ) => k.2.2) he
          have he₂ : decide ((lineFrame o v z).2<0) = decide ((lineFrame o v w).2<0) := congrArg Prod.fst he
          apply frame_inj o hv (Prod.ext he₀ ?_)
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp he₁ with h | h
          · exact h
          · by_cases hs : (lineFrame o v z).2 < 0
            · have hw : (lineFrame o v w).2 < 0 := by simpa [hs] using he₂.symm
              linarith
            · have hw : ¬ (lineFrame o v w).2 < 0 := by simpa [hs] using he₂.symm
              linarith
      _ = _ := by simp
  have H : (∑ a ∈ A, ∑ y ∈ A.erase a, (B.filter (fun z => dist a y = dist a z)).card) ≤
      2*∑ t ∈ X, (activePins X F t).card := by
    calc
      _ ≤ ∑ a ∈ A, ∑ y ∈ A, (B.filter (fun z => dist a y = dist a z)).card :=
        sum_le_sum fun a _ => sum_le_sum_of_subset (erase_subset a A)
      _ = ∑ y ∈ A, ∑ z ∈ B, (A.filter (fun a => dist a y = dist a z)).card := by
        simp only [card_filter]; rw [sum_comm]; apply sum_congr rfl; intro y _; rw [sum_comm]
      _ ≤ ∑ y ∈ A, ∑ z ∈ B, (if f z ∈ activePins X F (x y) then 1 else 0) :=
        sum_le_sum fun y hy => sum_le_sum fun z hz => pin y z hy hz
      _ ≤ ∑ y ∈ A, 2*(activePins X F (x y)).card := by
        apply sum_le_sum fun y _ => ?_; rw [← card_filter]; exact two _
      _ = _ := by rw [← mul_sum]; congr 1; exact (sum_image (f := fun t => (activePins X F t).card) hinj).symm
  dsimp [mixedLineIncidences]
  exact_mod_cast H

/-- Uniform mixed-incidence power saving for every planar carrier and every natural
width `b` with `b^19 ≤ |P|`. -/
theorem mixedLine_power_saving (P : Finset Plane) (o : Plane) {v : Plane} (hv : v ≠ 0)
    {b : ℕ} (hb : 0 < b) (hn : b^19 ≤ P.card) :
    (b : ℝ)*(mixedLineIncidences P (carrierSites P o v))^2 ≤ 1060*(P.card : ℝ)^4 := by
  let A := carrierSites P o v
  let X := A.image (fun z => (lineFrame o v z).1)
  let F := (P \ A).image (frameParameter o v)
  have hX : X.card ≤ P.card := card_image_le.trans (card_le_card (filter_subset ..))
  have hF : F.card ≤ P.card := card_image_le.trans (card_le_card sdiff_subset)
  have hpos (f) (hf : f ∈ F) : 0 < f.2 := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hf
    apply sq_pos_of_ne_zero
    exact fun h => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,h⟩)
  let S : ℝ := ∑ t ∈ X, ((activePins X F t).card : ℝ)
  have hh := mixedPin_power_saving X F hpos hX hF hb hn
  have HS : (b : ℝ)*S^2 ≤ 265*(P.card : ℝ)^4 := by
    change _ * (∑ t ∈ X, ((activePins X F t).card : ℝ))^2 ≤ _
    exact_mod_cast hh
  have hM : 0 ≤ mixedLineIncidences P A := sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h₂ : mixedLineIncidences P A ≤ 2*S := frame_count hv P
  have hbR : 0 ≤ (b : ℝ) := by positivity
  calc
    _ ≤ (b : ℝ)*(2*S)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM h₂ 2) hbR
    _ = 4*((b : ℝ)*S^2) := by ring
    _ ≤ 4*(265*(P.card : ℝ)^4) := by gcongr
    _ = _ := by ring

private theorem frame_on_smul (o v : Plane) (r : ℝ) :
    lineFrame o v (r • v +ᵥ o) = (r*(v 0^2+v 1^2),0) := by
  apply Prod.ext <;> simp [lineFrame,vadd_eq_add,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] <;> ring

theorem carrierSites_collinear (P : Finset Plane) (o : Plane) {v : Plane} (hv : v ≠ 0) :
    Collinear ℝ (carrierSites P o v : Set Plane) := by
  apply (collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) _).mpr
  refine ⟨o,v,?_⟩; intro z hz
  let r := (lineFrame o v z).1/(v 0^2+v 1^2)
  refine ⟨r,frame_inj o hv ?_⟩
  rw [frame_on_smul]
  exact Prod.ext (by dsimp [r]; field_simp [(dir_pos hv).ne']) (mem_filter.mp hz).2

private theorem exists_carrier_of_collinear {P T : Finset Plane} (hTP : T ⊆ P)
    (hT : Collinear ℝ (T : Set Plane)) : ∃ o v, v ≠ 0 ∧ T ⊆ carrierSites P o v := by
  obtain ⟨o,v,h⟩ := (collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) _).mp hT
  by_cases hv : v = 0
  · let e : Plane := WithLp.toLp 2 (fun _ => 1)
    have he : e ≠ 0 := by intro h; have := congrArg (fun a : Plane => a 0) h; norm_num [e] at this
    refine ⟨o,e,he,?_⟩; intro z hz
    obtain ⟨r,hr⟩ := h z hz
    have hzo : z = o := by simpa [hv] using hr
    exact mem_filter.mpr ⟨hTP hz,by simp [hzo,lineFrame]⟩
  · refine ⟨o,v,hv,?_⟩; intro z hz
    obtain ⟨r,hr⟩ := h z hz
    exact mem_filter.mpr ⟨hTP hz,by rw [hr,frame_on_smul]⟩

/-- Every collinear subset can be charged to the global slack, up to a nonnegative
mixed-incidence error satisfying the uniform power saving. -/
theorem collinear_slack_power_saving {P T : Finset Plane} (hP : NoFourCocircular P)
    (hTP : T ⊆ P) (hT : Collinear ℝ (T : Set Plane)) {b : ℕ} (hb : 0 < b) (hn : b^19 ≤ P.card) :
    ∃ E : ℝ, 0 ≤ E ∧ (b : ℝ)*E^2 ≤ 1060*(P.card : ℝ)^4 ∧
      pairMass T ≤ 2*(3*totalCount P - pairMass P) + E := by
  obtain ⟨o,v,hv,hs⟩ := exists_carrier_of_collinear hTP hT
  let A := carrierSites P o v
  refine ⟨mixedLineIncidences P A,sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _,mixedLine_power_saving P o hv hb hn,?_⟩
  have h₁ := carrier_slack_lower_bound hP (show A ⊆ P from filter_subset ..) (carrierSites_collinear P o hv)
  have hTA : (T.card : ℝ) ≤ A.card := by exact_mod_cast card_le_card hs
  have hmass : pairMass T ≤ pairMass A := by
    unfold pairMass
    rcases T.card.eq_zero_or_pos with ht | ht
    · rw [ht]; norm_num; rcases A.card.eq_zero_or_pos with ha | ha
      · simp [ha]
      · have : (1 : ℝ) ≤ A.card := by exact_mod_cast ha
        positivity
    · have : (1 : ℝ) ≤ T.card := by exact_mod_cast ht
      gcongr
  linarith

/-- Uniform form of the conclusion of Appendix A. On any near-extremal sequence with
no four cocircular sites, every collinear subset has vanishing relative size. -/
theorem collinear_sparsity_of_near_extremal {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ P : Finset Plane, N ≤ P.card → NoFourCocircular P →
      totalCount P ≤ (1/3+δ)*(P.card : ℝ)^2 →
      ∀ T ⊆ P, Collinear ℝ (T : Set Plane) → (T.card : ℝ) < ε*P.card := by
  let e := ε^2/4
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨b,hb⟩ := exists_nat_gt (1060/e^2)
  have hb' : 0 < b := by exact_mod_cast (show (0:ℝ) < b from lt_trans (by positivity) hb)
  have hbe : 1060 < (b:ℝ)*e^2 := (div_lt_iff₀ (sq_pos_of_pos he)).mp hb
  obtain ⟨m,hm⟩ := exists_nat_gt (12/ε^2)
  refine ⟨ε^2/24,by positivity,max (b^19) m,?_⟩
  intro P hN hP hD T hTP hT
  let n : ℝ := P.card
  let t : ℝ := T.card
  have hnB := le_trans (le_max_left ..) hN
  have hnM := le_trans (le_max_right ..) hN
  have hmR : (m:ℝ) ≤ n := by dsimp [n]; exact_mod_cast hnM
  have hnε : 12 < n*ε^2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp (hm.trans_le hmR)
  have hn : 0 < n := by dsimp [n]; exact_mod_cast (lt_of_lt_of_le (pow_pos hb' _) hnB)
  obtain ⟨E,hE,hpow,hslack⟩ := collinear_slack_power_saving hP hTP hT hb' hnB
  have hbound : E ≤ e*n^2 := by
    by_contra! h
    have h₁ : 1060*n^4 < (b:ℝ)*e^2*n^4 := mul_lt_mul_of_pos_right hbe (pow_pos hn _)
    have h₂ : (b:ℝ)*(e*n^2)^2 < (b:ℝ)*E^2 := by gcongr
    change (b : ℝ)*E^2 ≤ 1060*n^4 at hpow
    nlinarith only [h₁,h₂,hpow]
  change totalCount P ≤ (1/3+ε^2/24)*n^2 at hD
  change t*(t-1) ≤ 2*(3*totalCount P - n*(n-1)) + E at hslack
  have ht : t ≤ n := by dsimp [t,n]; exact_mod_cast card_le_card hTP
  have htn : t^2 < (ε*n)^2 := by
    have hh := mul_lt_mul_of_pos_right hnε hn
    dsimp [e] at hbound
    nlinarith only [hh,hD,hslack,hbound,ht]
  change t < ε*n
  nlinarith only [htn,mul_pos hε hn,sq_nonneg (ε*n-t)]

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceNoFourSequence.lean` -/

/-! Near-extremal sequences and uniform vanishing of the maximum line fraction. -/

namespace ErdosPinnedDistances
open _root_.Finset _root_.Filter
open scoped _root_.Topology
noncomputable section
open Classical

structure NearExtremal (P : ℕ → Finset Plane) : Prop where
  noFour : ∀ n, NoFourCocircular (P n)
  growth : Tendsto (fun n => (P n).card) atTop atTop
  exceptional : Tendsto (fun n => exceptionalPairs (P n)/((P n).card:ℝ)^2) atTop (𝓝 0)

theorem nearExtremal_of_noFour_failure (h : ¬NoFourMeanGap) :
    ∃ P : ℕ → Finset Plane, (∀ n, n+1 ≤ (P n).card) ∧ NearExtremal P := by
  unfold NoFourMeanGap at h
  push Not at h
  let t (k : ℕ) := 1/((k:ℝ)+1)
  have ht (k : ℕ) : 0 < t k := by dsimp [t]; positivity
  choose P hN hP hD using fun k => h (t k) (k+1) (ht k)
  refine ⟨P,hN,hP,tendsto_atTop_mono (fun k => (Nat.le_succ k).trans (hN k)) tendsto_id,?_⟩
  have tlim : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  apply squeeze_zero (g := fun k => 8*t k) _ _ (by simpa using tlim.const_mul 8)
  · intro k; apply div_nonneg _ (sq_nonneg _)
    unfold exceptionalPairs
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num
  · intro k
    let n : ℝ := (P k).card
    have hn : (k:ℝ)+1 ≤ n := by dsimp [n]; exact_mod_cast hN k
    have hp : 0 < n := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h1 : 1 ≤ t k*n := by
      dsimp [t]; rw [one_div_mul_eq_div]; exact (one_le_div (by positivity)).mpr hn
    have H := exceptionalPairs_le_of_noFour (hP k)
    change exceptionalPairs (P k) ≤ 2*(3*totalCount (P k)-n*(n-1)) at H
    apply (div_le_iff₀ (sq_pos_of_pos hp)).mpr
    have hD' : totalCount (P k) ≤ (1/3+t k)*n^2 := hD k
    nlinarith only [H,hD',mul_le_mul_of_nonneg_right h1 hp.le]

/-- A maximum over all collinear subsets, including empty and singleton sets. -/
def maxLineSites (P : Finset Plane) := (P.powerset.filter (fun T : Finset Plane => Collinear ℝ (T : Set Plane))).sup card

theorem NearExtremal.lineFraction {P : ℕ → Finset Plane} (h : NearExtremal P) :
    Tendsto (fun n => (maxLineSites (P n):ℝ)/(P n).card) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hδ,N,H⟩ := collinear_sparsity_of_near_extremal he
  have herr := h.exceptional.eventually_lt_const (by linarith : 0 < δ)
  filter_upwards [h.growth.eventually_ge_atTop (max 1 N),herr] with n hn he'
  let S := P n
  have hn' : 0 < (S.card:ℝ) := Nat.cast_pos.mpr ((le_max_left 1 N).trans hn)
  have bad : exceptionalPairs S < δ*(S.card:ℝ)^2 := (div_lt_iff₀ (sq_pos_of_pos hn')).mp he'
  have slack := slack_le_exceptionalPairs S
  unfold pairMass at slack
  have hd : totalCount S ≤ (1/3+δ)*(S.card:ℝ)^2 := by nlinarith [mul_pos hδ (sq_pos_of_pos hn')]
  let F := S.powerset.filter (fun T : Finset Plane => Collinear ℝ (T : Set Plane))
  have hF : F.Nonempty := ⟨∅,by simp [F,collinear_empty]⟩
  obtain ⟨T,hT,hm⟩ := exists_mem_eq_sup' hF card
  have hm' : T.card = maxLineSites S := hm.symm.trans (sup'_eq_sup hF card)
  have hlt := H S ((le_max_right 1 N).trans hn) (h.noFour n) hd T
    (mem_powerset.mp (mem_filter.mp hT).1) (mem_filter.mp hT).2
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ hn').mpr
  rwa [← hm']

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceRankEmpirical.lean` -/

/-! Weak convergence of empirical ranks and selection of long comparable samples. -/

namespace ErdosPinnedDistances
open _root_.Finset _root_.MeasureTheory _root_.Set _root_.Filter _root_.ProbabilityTheory TopologicalSpace
open scoped _root_.Topology BoundedContinuousFunction
noncomputable section
/-- The measures of the first n+1 observations of a sample. -/
def initialEmpirical {Ω X : Type*} [MeasurableSpace X] (Z : ℕ → Ω → X) (ω : Ω) (n : ℕ) :=
  empirical (range (n+1)) (by simp) (fun i => Z i ω)

private theorem dist_integrals {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : ProbabilityMeasure X) (f g : X →ᵇ ℝ) :
    dist (∫ x, f x ∂(μ : Measure X)) (∫ x, g x ∂(μ : Measure X)) ≤ dist f g := by
  rw [dist_eq_norm,dist_eq_norm,← integral_sub (f.integrable _) (g.integrable _)]
  exact (f-g).norm_integral_le_norm _

/-- Almost surely the empirical probability measures of pairwise independent observations
with a common law on a compact metric space converge weakly to that law. -/
theorem ae_initialEmpirical_tendsto {X Ω : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Ω] (μ : ProbabilityMeasure X)
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ → Ω → X)
    (hlaw : ∀ i, HasLaw (Z i) (μ : Measure X) P)
    (hindep : Pairwise (fun i j => IndepFun (Z i) (Z j) P)) :
    ∀ᵐ ω ∂P, Tendsto (initialEmpirical Z ω) atTop (𝓝 μ) := by
  let F (j : ℕ) : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact (denseSeq C(X,ℝ) j)
  have test (j : ℕ) : ∀ᵐ ω ∂P, Tendsto (fun n => ∫ x, F j x ∂(initialEmpirical Z ω n : Measure X))
      atTop (𝓝 (∫ x, F j x ∂(μ : Measure X))) := by
    let f := F j
    have hf := f.continuous.measurable
    have hi : Integrable (f ∘ Z 0) P := (hlaw 0).integrable_comp (f.integrable _)
    have law := strong_law_ae_real (fun i => f ∘ Z i) hi
      (fun i j hij => (hindep hij).comp hf hf)
      (fun i => ((hlaw i).identDistrib (hlaw 0)).comp hf)
    filter_upwards [law] with ω hω
    have hs := hω.comp (tendsto_add_atTop_nat 1)
    rw [(hlaw 0).integral_comp hf.aestronglyMeasurable] at hs
    simpa [initialEmpirical,empirical_integral,Function.comp_def,f] using hs
  filter_upwards [ae_all_iff.mpr test] with ω hω
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨j,hj⟩ := (Metric.denseRange_iff.mp (denseRange_denseSeq C(X,ℝ))) f.toContinuousMap (ε/4) (by positivity)
  have hf : dist f (F j) < ε/4 := by
    change dist f.toContinuousMap (denseSeq C(X,ℝ) j) < ε/4
    simpa [dist_comm] using hj
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (hω j) (ε/4) (by positivity)
  refine ⟨N,fun n hn => ?_⟩
  let I (p : ProbabilityMeasure X) (g : X →ᵇ ℝ) := ∫ x, g x ∂(p : Measure X)
  let p := initialEmpirical Z ω n
  have h₁ := dist_integrals p f (F j)
  have h₂ := dist_integrals μ (F j) f
  rw [dist_comm (F j) f] at h₂
  have h₃ := hN n hn
  change dist (I p (F j)) (I μ (F j)) < ε/4 at h₃
  calc
    _ ≤ dist (I p f) (I p (F j)) + dist (I p (F j)) (I μ (F j)) + dist (I μ (F j)) (I μ f) := by
      grw [dist_triangle (I p f) (I μ (F j)) (I μ f),dist_triangle (I p f) (I p (F j)) (I μ (F j))]
    _ < ε := by change dist (I p f) (I p (F j)) ≤ _ at h₁; change dist (I μ (F j)) (I μ f) ≤ _ at h₂; linarith

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceRankLimit.lean` -/

/-! Extracting a closed positive-mass chain from chains in empirical rank samples. -/

namespace ErdosPinnedDistances
open _root_.MeasureTheory _root_.Set _root_.Filter
open scoped _root_.Topology _root_.ENNReal _root_.NNReal
noncomputable section

/-- Split each empirical rank measure into its chosen chain and the unused observations.
A uniform lower bound on the chain fractions passes to a closed chain in the limiting law. -/
theorem exists_closed_chain_of_empirical {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (R : Set (X × X)) (hR : IsClosed R)
    (chain rest : ℕ → ProbabilityMeasure X) (ρ : FiniteMeasure X) (δ : ℝ≥0)
    (w : ℕ → Icc (0 : ℝ≥0) 1) (hm : ∀ n, δ ≤ (w n : ℝ≥0))
    (hρ : Tendsto (fun n => (w n : ℝ≥0) • (chain n).toFiniteMeasure +
      (1 - (w n : ℝ≥0)) • (rest n).toFiniteMeasure) atTop (𝓝 ρ))
    (hchain : ∀ n, ((chain n : Measure X).prod (chain n : Measure X)) Rᶜ = 0) :
    ∃ S : Set X, IsClosed S ∧ (δ : ℝ≥0∞) ≤ (ρ : Measure X) S ∧
      ∀ x ∈ S, ∀ y ∈ S, (x,y) ∈ R := by
  obtain ⟨⟨a,σ,τ⟩,φ,hφ,ht⟩ := CompactSpace.tendsto_subseq (fun n => (w n,chain n,rest n))
  have hw : Tendsto (fun n => (w (φ n) : ℝ≥0)) atTop (𝓝 (a : ℝ≥0)) :=
    (continuous_subtype_val.comp continuous_fst).continuousAt.tendsto.comp ht
  have hc : Tendsto (chain ∘ φ) atTop (𝓝 σ) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp ht
  have hr : Tendsto (rest ∘ φ) atTop (𝓝 τ) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp ht
  have hcf := (ProbabilityMeasure.toFiniteMeasure_isEmbedding X).continuous.continuousAt.tendsto.comp hc
  have hrf := (ProbabilityMeasure.toFiniteMeasure_isEmbedding X).continuous.continuousAt.tendsto.comp hr
  have heq : (a : ℝ≥0) • σ.toFiniteMeasure + (1-(a : ℝ≥0)) • τ.toFiniteMeasure = ρ :=
    tendsto_nhds_unique ((hw.smul hcf).add ((tendsto_const_nhds.sub hw).smul hrf))
      (hρ.comp hφ.tendsto_atTop)
  have hmass : δ ≤ (a : ℝ≥0) := ge_of_tendsto' hw (fun n => hm (φ n))
  have hp : Tendsto (fun n => (chain (φ n)).prod (chain (φ n))) atTop (𝓝 (σ.prod σ)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hc.prodMk_nhds hc)
  have hopen := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hp hR.isOpen_compl
  change (σ.prod σ : Measure (X × X)) Rᶜ ≤ atTop.liminf
    (fun n => ((chain (φ n) : Measure X).prod (chain (φ n) : Measure X)) Rᶜ) at hopen
  have hae : R ∈ ae ((σ : Measure X).prod (σ : Measure X)) := by
    change _ = 0
    simpa [hchain] using hopen
  have hs : (σ : Measure X) (σ : Measure X).support = 1 := by
    rw [← measure_univ (μ := (σ : Measure X))]
    exact measure_congr (eventuallyEqSet_univ.mpr (σ : Measure X).support_mem_ae)
  refine ⟨(σ : Measure X).support,Measure.isClosed_support,?_,?_⟩
  · rw [← heq, FiniteMeasure.toMeasure_add, Measure.add_apply]
    apply le_add_right
    change (δ : ℝ≥0∞) ≤ (a : ℝ≥0) • (σ : Measure X) (σ : Measure X).support
    simpa [hs] using hmass
  · intro x hx y hy
    apply ((σ : Measure X).prod (σ : Measure X)).support_subset_of_isClosed hR hae
    apply (Measure.mem_support_iff_forall _).mpr
    intro A hA
    obtain ⟨U,V,hU,hxU,hV,hyV,hsub⟩ := mem_nhds_prod_iff'.mp hA
    have u := (Measure.mem_support_iff_forall _).mp hx U (hU.mem_nhds hxU)
    have v := (Measure.mem_support_iff_forall _).mp hy V (hV.mem_nhds hyV)
    exact lt_of_lt_of_le (by rw [Measure.prod_prod]; exact pos_iff_ne_zero.mpr (mul_ne_zero u.ne' v.ne')) (measure_mono hsub)

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceRankSelection.lean` -/

/-! From large expected sample chains to a deterministic closed chain of positive mass. -/

namespace ErdosPinnedDistances
open _root_.Finset _root_.MeasureTheory _root_.Filter _root_.Set _root_.ProbabilityTheory
noncomputable section
open Classical

/-- Select a realization satisfying an almost-sure condition and retaining a positive
fraction along an unbounded sequence of sample sizes. -/
theorem exists_frequently_large_sample {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℝ} (hd : 0 < d) (f : ℕ → Ω → ℝ)
    (hf : ∀ n, Measurable (f n)) (hb : ∀ n ω, f n ω ∈ Set.Icc 0 1)
    (hmean : ∃ᶠ n in atTop, d ≤ ∫ ω, f n ω ∂P) {G : Ω → Prop}
    (hG : ∀ᵐ ω ∂P, G ω) :
    ∃ ω, G ω ∧ ∃ᶠ n in atTop, d/2 ≤ f n ω := by
  by_contra! H
  let g (n : ℕ) (ω : Ω) := max 0 (f n ω - d/2)
  have gm (n : ℕ) : Measurable (g n) := measurable_const.max ((hf n).sub_const _)
  have gb (n : ℕ) (ω : Ω) : ‖g n ω‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left ..)]
    exact max_le (by norm_num) (by linarith [(hb n ω).2])
  have hg := tendsto_integral_of_dominated_convergence (μ := P) (F := g) (f := fun _ => (0:ℝ))
    (fun _ => (1:ℝ)) (fun n => (gm n).aestronglyMeasurable) (integrable_const 1)
    (fun n => Eventually.of_forall (gb n)) (by
      filter_upwards [hG] with ω hω
      apply Tendsto.congr' _ (tendsto_const_nhds (x := (0:ℝ)))
      filter_upwards [H ω hω] with n hn
      exact (max_eq_left (by linarith : f n ω - d/2 ≤ 0)).symm)
  simp only [integral_zero] at hg
  obtain ⟨n,h₁,h₂⟩ := (hmean.and_eventually (hg.eventually_lt_const (by linarith : 0 < d/2))).exists
  have gi : Integrable (g n) P := (integrable_const (1:ℝ)).mono' (gm n).aestronglyMeasurable
    (Eventually.of_forall (gb n))
  have fi : Integrable (f n) P := (integrable_const (1:ℝ)).mono' (hf n).aestronglyMeasurable
    (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs,abs_of_nonneg (hb n ω).1] using (hb n ω).2)
  have h := integral_mono (μ := P) fi ((integrable_const (d/2)).add gi) (fun ω => by
    change f n ω ≤ d/2 + max 0 (f n ω - d/2)
    linarith [le_max_right 0 (f n ω-d/2)])
  change _ ≤ ∫ ω, d/2 + g n ω ∂P at h
  rw [integral_add (integrable_const _) gi] at h
  simp at h
  linarith

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceRankSplit.lean` -/

/-! Decomposing an actual finite sample into a longest chain and its complement. -/

namespace ErdosPinnedDistances
open _root_.Finset _root_.Set _root_.Filter _root_.MeasureTheory
open scoped _root_.NNReal _root_.ENNReal _root_.Topology BoundedContinuousFunction
noncomputable section
/-- Weighted empirical measures of a subset and its complement recover the full sample. -/
theorem split_empirical {I X : Type*} [DecidableEq I] [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]
    (A B : Finset I) (h : B ⊆ A) (hb : B.Nonempty) (g : I → X) :
    let C := A \ B
    let w : ℝ≥0 := B.card / (A.card : ℝ≥0)
    let selected := empirical B hb g
    let rest := if hc : C.Nonempty then empirical C hc g else selected
    w • selected.toFiniteMeasure + (1-w) • rest.toFiniteMeasure =
      (empirical A (hb.mono h) g).toFiniteMeasure := by
  dsimp only
  have ha := hb.mono h
  have a0 : (A.card:ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr ha
  have b0 : (B.card:ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr hb
  have hw : ((B.card:ℝ≥0)/(A.card:ℝ≥0)) ≤ 1 := (div_le_one (by exact_mod_cast card_pos.mpr ha)).mpr
    (by exact_mod_cast Finset.card_le_card h)
  apply FiniteMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [FiniteMeasure.toMeasure_add, integral_add_measure (f.integrable _) (f.integrable _),
    FiniteMeasure.toMeasure_smul,FiniteMeasure.toMeasure_smul,
    integral_smul_nnreal_measure,integral_smul_nnreal_measure]
  change _ = ∫ x, f x ∂(empirical A ha g : Measure X)
  rw [empirical_integral]
  by_cases hc : (A \ B).Nonempty
  · simp only [hc, ↓reduceDIte]
    change _ • (∫ x, f x ∂(empirical B hb g : Measure X)) +
      _ • (∫ x, f x ∂(empirical (A \ B) hc g : Measure X)) = _
    rw [empirical_integral,empirical_integral]
    simp only [NNReal.smul_def,smul_eq_mul,NNReal.coe_div,NNReal.coe_natCast,
      NNReal.coe_sub hw,NNReal.coe_one]
    have hsplit := sum_sdiff h (f := fun i => f (g i))
    have hsize : ((A \ B).card:ℝ) + B.card = A.card := by exact_mod_cast card_sdiff_add_card_eq_card h
    have c0 : ((A \ B).card:ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr hc
    field_simp [a0,b0,c0]
    linear_combination (∑ i ∈ A \ B, f (g i)) * (-hsize) + ((A \ B).card:ℝ) * hsplit
  · have he : A = B := subset_antisymm (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hc)) h
    subst B
    simp [show (A.card:ℝ≥0) ≠ 0 by exact_mod_cast card_ne_zero.mpr ha,empirical_integral]

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceLongChain.lean` -/

/-! A positive linear expected longest-chain length gives a positive-mass closed chain. -/

namespace ErdosPinnedDistances
open _root_.Finset _root_.Filter _root_.Set _root_.MeasureTheory _root_.ProbabilityTheory HullSampling
open scoped _root_.Topology _root_.ENNReal _root_.NNReal
noncomputable section
open Classical

private theorem first_sample_eq {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (ω : ℕ → X) (k : ℕ) : empirical (univ : Finset (Fin (k+1))) (by simp) (fun i => ω i) =
      initialEmpirical (fun i v => v i) ω k := by
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  simp only [initialEmpirical,empirical_integral,card_univ,Fintype.card_fin,card_range]
  rw [Fin.sum_univ_eq_sum_range (fun i => f (ω i))]

private theorem deterministic_chain_limit {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {R : Set (X × X)} (hR : IsClosed R)
    (ρ : ProbabilityMeasure X) (ω : ℕ → X) (d : ℝ) (hd : 0 < d)
    (hω : Tendsto (initialEmpirical (fun i v => v i) ω) atTop (𝓝 ρ))
    (hlong : ∃ᶠ k : ℕ in atTop, d ≤ (chainLength R (fun i : Fin (k+1) => ω i):ℝ)/((k:ℝ)+1)) :
    ∃ S : Set X, IsClosed S ∧ 0 < (ρ : Measure X) S ∧ ∀ x ∈ S, ∀ y ∈ S, (x,y) ∈ R := by
  obtain ⟨φ,hφ,hsel⟩ := exists_seq_forall_of_frequently hlong
  let m k := φ k + 1
  let v (k) (i : Fin (m k)) := ω i
  choose T hlen hT using fun k => selected_chain R (v k)
  have hfrac (k : ℕ) : d ≤ ((T k).card:ℝ)/(m k:ℝ) := by simpa [hlen,m,v] using hsel k
  have mpos (k : ℕ) : 0 < (m k:ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hne (k : ℕ) : (T k).Nonempty := by
    by_contra! he
    have hf := hfrac k
    rw [he] at hf
    simp at hf
    linarith
  let C k := (univ : Finset (Fin (m k))) \ T k
  let σ k := empirical (T k) (hne k) (v k)
  let τ k := if hc : (C k).Nonempty then empirical (C k) hc (v k) else σ k
  let w (k : ℕ) : Set.Icc (0:ℝ≥0) 1 := ⟨(T k).card/(m k:ℝ≥0),by
    refine ⟨by positivity,(div_le_one (by exact_mod_cast Nat.succ_pos (φ k))).mpr ?_⟩
    exact Nat.cast_le.mpr (by simpa using Finset.card_le_univ (T k))⟩
  have hw (k : ℕ) : (⟨d,hd.le⟩ : ℝ≥0) ≤ (w k : ℝ≥0) := by exact hfrac k
  have hmix (k : ℕ) : (w k : ℝ≥0) • (σ k).toFiniteMeasure + (1-(w k:ℝ≥0)) • (τ k).toFiniteMeasure =
      (initialEmpirical (fun i v => v i) ω (φ k)).toFiniteMeasure := by
    rw [← first_sample_eq]
    simpa [σ,τ,C,w,v,m] using (split_empirical (univ : Finset (Fin (m k))) (T k)
      (subset_univ _) (hne k) (v k))
  have hm : Tendsto (fun k => (w k : ℝ≥0) • (σ k).toFiniteMeasure + (1-(w k:ℝ≥0)) • (τ k).toFiniteMeasure)
      atTop (𝓝 ρ.toFiniteMeasure) := by
    simp_rw [hmix]
    exact (ProbabilityMeasure.toFiniteMeasure_isEmbedding X).continuous.continuousAt.tendsto.comp (hω.comp hφ)
  have hp (k : ℕ) : ((σ k : Measure X).prod (σ k : Measure X)) Rᶜ = 0 := by
    change ∀ᵐ z ∂((σ k : Measure X).prod (σ k : Measure X)), z ∈ R
    apply (Measure.ae_prod_iff_ae_ae (p := fun z : X × X => z ∈ R) hR.measurableSet).mpr
    apply empirical_ae
    intro i hi
    exact empirical_ae _ _ _ (fun j hj => hT k i hi j hj)
  obtain ⟨S,hS,hsize,hrel⟩ := exists_closed_chain_of_empirical R hR σ τ ρ.toFiniteMeasure
    ⟨d,hd.le⟩ w hw hm hp
  refine ⟨S,hS,lt_of_lt_of_le ?_ hsize,hrel⟩
  exact ENNReal.coe_pos.mpr (show (0:ℝ≥0) < ⟨d,hd.le⟩ from hd)

/-- A positive expected longest-chain proportion along unbounded iid sample sizes
forces a closed chain carrying positive mass of the population distribution. -/
theorem positive_chain_of_iid {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {R : Set (X × X)} (hR : IsClosed R)
    (ρ : ProbabilityMeasure X) {d : ℝ} (hd : 0 < d)
    (h : ∃ᶠ m : ℕ in atTop, d*m ≤ ∫ v, (chainLength R v:ℝ) ∂(sampleLaw m ρ : Measure (Fin m → X))) :
    ∃ S : Set X, IsClosed S ∧ 0 < (ρ : Measure X) S ∧ ∀ x ∈ S, ∀ y ∈ S, (x,y) ∈ R := by
  let P := Measure.infinitePi (fun _ : ℕ => (ρ : Measure X))
  let ev (i : ℕ) (ω : ℕ → X) := ω i
  have law (i : ℕ) : HasLaw (ev i) (ρ : Measure X) P := (measurePreserving_eval_infinitePi (fun _ : ℕ => (ρ : Measure X)) i).hasLaw
  have ind : iIndepFun ev P := iIndepFun_infinitePi (X := fun (_ : ℕ) (x : X) => x) (fun _ => measurable_id)
  have hw := ae_initialEmpirical_tendsto ρ P ev law (fun _ _ hne => ind.indepFun hne)
  let sample (m : ℕ) (ω : ℕ → X) (j : Fin m) := ev j ω
  have sm (m : ℕ) : Measurable (sample m) := Measurable.of_eval (fun j => measurable_pi_apply (j:ℕ))
  have joint (m : ℕ) : HasLaw (sample m) (sampleLaw m ρ : Measure (Fin m → X)) P := by
    constructor
    · exact (sm m).aemeasurable
    · have he := (ind.precomp (Fin.val_injective (n := m))).map_fun_eq_pi_map
          (fun j : Fin m => (law (j:ℕ)).aemeasurable)
      change P.map (sample m) = Measure.pi _
      exact he.trans (congrArg Measure.pi (funext fun j => (law (j:ℕ)).map_eq))
  have meas (m : ℕ) : Measurable (fun v : Fin m → X => (chainLength R v:ℝ)) := by
    simp_rw [chainLength_layer R]
    exact Finset.measurable_fun_sum _ fun k _ => measurable_const.indicator (isClosed_chainLength_ge hR _ _).measurableSet
  let f (n : ℕ) (ω : ℕ → X) := (chainLength R (sample (n+1) ω):ℝ)/((n:ℝ)+1)
  have hf (n : ℕ) : Measurable (f n) := ((meas _).comp (sm _)).div_const _
  have hb (n : ℕ) (ω : ℕ → X) : f n ω ∈ Set.Icc 0 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) (by positivity), (div_le_one (by positivity)).mpr ?_⟩
    exact_mod_cast chainLength_le R (sample (n+1) ω)
  have he (n : ℕ) : ∫ ω, f n ω ∂P =
      (∫ v, (chainLength R v:ℝ) ∂(sampleLaw (n+1) ρ : Measure (Fin (n+1) → X)))/((n:ℝ)+1) := by
    dsimp only [f]; rw [integral_div]; exact congrArg (fun a : ℝ => a/((n:ℝ)+1))
      ((joint (n+1)).integral_comp (meas _).aestronglyMeasurable)
  have hm : ∃ᶠ n in atTop, d ≤ ∫ ω, f n ω ∂P := by
    rw [frequently_atTop] at h ⊢
    intro k
    obtain ⟨m,hm,hm'⟩ := h (k+1)
    cases m with
    | zero => omega
    | succ n =>
      refine ⟨n,by omega,?_⟩
      rw [he,le_div_iff₀ (by positivity)]
      simpa using hm'
  obtain ⟨ω,hω,hlong⟩ := exists_frequently_large_sample P hd f hf hb hm hw
  exact deterministic_chain_limit hR ρ ω _ (half_pos hd) hω hlong

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullMarkedRoot.lean` -/

/-! A closed positive-mass rank chain for every near-extremal nonempty sequence. -/

namespace ErdosPinnedDistances.HullSampling
open _root_.Set _root_.Finset _root_.Filter _root_.MeasureTheory
open scoped _root_.Topology
noncomputable section
open Classical

private theorem line_fiber_le_max (P : Finset Plane) {a b : Plane} (hab : a ≠ b) :
    (P.filter (fun c => Collinear ℝ ({a,b,c} : Set Plane))).card ≤ maxLineSites P := by
  apply Finset.le_sup (f := card)
  refine mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),?_⟩
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a,b-ᵥa,?_⟩
  intro c hc
  have H : c ∈ line[ℝ,a,b] := (mem_filter.mp hc).2.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hab
  obtain ⟨r,hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp H
  exact ⟨r,hr.symm⟩

structure MarkedRoot (P : ℕ → Finset Plane) (hp : ∀ k, (P k).Nonempty) where
  subseq : ℕ → ℕ
  strictMono : StrictMono subseq
  frame : Plane ≃ₗᵢ[ℝ] Plane
  sector : Fin 8
  generic : ∀ k, GenericSectorRanks (P k) frame.toLinearEquiv sector
  directions : ProbabilityMeasure DirectionDisk
  rankLaw : ProbabilityMeasure RankSquare
  chain : Set RankSquare
  direction_limit : Tendsto (fun k => directionLaw (P (subseq k)) (hp (subseq k))) atTop (𝓝 directions)
  directions_null : ∀ v ∈ ({(sectorNormals sector).1,(sectorNormals sector).2} : Finset _),
    ((directions : Measure DirectionDisk).map Subtype.val) (axisKernel frame.toLinearEquiv v) = 0
  rank_limit : Tendsto (fun k => empirical (P (subseq k)) (hp (subseq k))
    (rankLabel _ frame.toLinearEquiv sector (generic (subseq k)))) atTop (𝓝 rankLaw)
  uniform_fst : rankLaw.map (fun z => (z.1 : ℝ)) = unitRankLaw
  uniform_snd : rankLaw.map (fun z => (z.2 : ℝ)) = unitRankLaw
  closed_chain : IsClosed chain
  mass_chain : 0 < (rankLaw : Measure RankSquare) chain
  comparable : ∀ x ∈ chain, ∀ y ∈ chain, (x,y) ∈ squareComparable

theorem exists_marked_root (P : ℕ → Finset Plane) (hp : ∀ n, (P n).Nonempty)
    (H : NearExtremal P) : Nonempty (MarkedRoot P hp) := by
  obtain ⟨φ,e,i,d,r,δ,hg,hφ,hδ,hd,hnull,hr,hx,hy,hchain⟩ := root_rank_direction_witness P
    (fun n => maxLineSites (P n)) hp H.noFour (fun n _ _ _ _ hab => line_fiber_le_max (P n) hab)
    H.growth H.exceptional H.lineFraction
  obtain ⟨S,hS,hm,hcomp⟩ := positive_chain_of_iid isClosed_squareComparable r hδ hchain
  exact ⟨⟨φ,hφ,e,i,hg,d,r,S,hd,hnull,hr,hx,hy,hS,hm,hcomp⟩⟩

end
end ErdosPinnedDistances.HullSampling

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceChainPayoff.lean` -/

/-! Single-atom descent for a positive-mass chain. The same neighborhood and the same
linear inequality are used at every depth. -/

namespace ErdosPinnedDistances
open HullSampling _root_.MeasureTheory _root_.Set _root_.Filter Metric
open scoped _root_.ENNReal _root_.Topology
noncomputable section
open Classical

def chainPayoff (μ : Measure RankSquare) (C U : Set RankSquare) : Prop :=
  20000 * μ (U \ C) < μ C

theorem chainPayoff_neighborhood (ρ : ProbabilityMeasure RankSquare) {C : Set RankSquare}
    (hc : IsClosed C) (hm : 0 < (ρ : Measure RankSquare) C) :
    ∃ U : Set RankSquare, ∃ r : ℝ, IsOpen U ∧ 0 < r ∧ thickening r C ⊆ U ∧ chainPayoff ρ C U := by
  let ν : Measure RankSquare := ρ
  have hpos : 0 < ν.real C := (ENNReal.toReal_pos hm.ne' (measure_ne_top _ _))
  let e := ν.real C / 40000
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨U,hCU,hU,hsmall⟩ := C.exists_isOpen_lt_add (μ := ν) (measure_ne_top _ _) (ENNReal.ofReal_pos.mpr he).ne'
  obtain ⟨r,hr,hrU⟩ := hc.isCompact.exists_cthickening_subset_open hU hCU
  refine ⟨U,r,hU,hr,(thickening_subset_cthickening _ _).trans hrU,?_⟩
  change 20000 * ν (U \ C) < ν C
  rw [← ENNReal.toReal_lt_toReal (by finiteness) (measure_ne_top _ _),ENNReal.toReal_mul]
  have hsr := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (by finiteness)).mpr hsmall
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal he.le] at hsr
  have hsub : ν (U \ C) = ν U - ν C := measure_sdiff hCU hc.measurableSet.nullMeasurableSet (measure_ne_top _ _)
  rw [hsub,ENNReal.toReal_sub_of_le (measure_mono hCU) (measure_ne_top _ _)]
  norm_num only [ENNReal.toReal_ofNat]
  change ν.real U < ν.real C + e at hsr
  change _ * (ν.real U - ν.real C) < ν.real C
  dsimp [e] at hsr
  linarith

/-- If the marked mass is carried by countably many spatial sites, at least one
of them retains the strict inequality against the penalty measure. -/
theorem positive_atom_of_payoff {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (m p : Measure X) {A : Set X} (hA : A.Countable) (hfull : m A = m univ)
    (h : 20000 * p univ < m univ) :
    ∃ z ∈ A, 20000 * p {z} < m {z} := by
  by_contra! hn
  have decomp (ν : Measure X) : ν A = ∑' z : A, ν {(z:X)} := by
    have eq : (⋃ z ∈ A, ({z} : Set X)) = A := by ext x; simp
    simpa only [eq] using (measure_biUnion (μ := ν) (f := fun z => ({z} : Set X)) hA
      (fun x _ y _ hxy => by simpa using hxy) (fun z _ => measurableSet_singleton z))
  have H : m A ≤ 20000 * p A := by
    rw [decomp m,decomp p,← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum (fun z => hn z z.2)
  exact h.not_ge ((hfull ▸ H).trans (mul_le_mul_right (measure_mono (subset_univ A)) _))

/-- A short rank box meeting the chain lies in its fixed neighborhood. -/
theorem short_rank_box {C U B : Set RankSquare} {r p : ℝ} (hs : thickening r C ⊆ U)
    (hp : p < r) (hB : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ p)
    (ρ : ProbabilityMeasure RankSquare) (hfull : B ∈ ae (ρ : Measure RankSquare))
    (hw : chainPayoff ρ C U) :
    (ρ : Measure RankSquare) Cᶜ ≤ (1/10000:ℝ≥0∞) := by
  have hm : 0 < (ρ : Measure RankSquare) C := lt_of_le_of_lt (by positivity) hw
  obtain ⟨z,hz,hzB⟩ := ((frequently_ae_mem_iff.mpr hm.ne').and_eventually hfull).exists
  have hBU : B ⊆ U := fun x hx => hs (mem_thickening_iff.mpr ⟨z,hz,(hB x hx z hzB).trans_lt hp⟩)
  have hU : U ∈ ae (ρ : Measure RankSquare) := Filter.mem_of_superset hfull hBU
  have he : (U \ C) =ᵐ[(ρ : Measure RankSquare)] Cᶜ := by
    filter_upwards [hU] with x hx; simp [hx]
  rw [chainPayoff, measure_congr he] at hw
  have lim : 20000 * (ρ : Measure RankSquare) Cᶜ ≤ 1 := hw.le.trans (prob_le_one)
  have hlim := ENNReal.toReal_mono (by simp) lim
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (by finiteness)]
  norm_num [ENNReal.toReal_mul,ENNReal.toReal_div] at hlim ⊢
  linarith

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceCarrierChains.lean` -/

/-! The double-sector obstruction in the arbitrary-collinearity proof. In coordinates
with the sector axis horizontal, the argument works up to Lipschitz constant one. -/

namespace ErdosPinnedDistances
noncomputable section
/-- All differences lie in the horizontal double sector of half-angle π/4. -/
def HorizontalChain (S : Set Plane) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, |a 1 - b 1| ≤ |a 0 - b 0|

private theorem chain_dist_sq (x y : Plane) :
    dist x y ^ 2 = (x 0 - y 0)^2 + (x 1 - y 1)^2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq]

theorem HorizontalChain.first_coord_injective {S : Set Plane} (h : HorizontalChain S) :
    S.InjOn (fun p : Plane => p 0) := by
  intro a ha b hb e
  have h₁ := h a ha b hb
  change a 0 = b 0 at e
  rw [e,sub_self,abs_zero,abs_nonpos_iff] at h₁
  ext i
  fin_cases i
  · exact e
  · exact sub_eq_zero.mp h₁

/-- Squared distance grows strictly along either side of the pin in the chain. -/
theorem HorizontalChain.radial_lt {S : Set Plane} (h : HorizontalChain S)
    {p a b : Plane} (hp : p ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b) (order : p 0 ≤ a 0 ∧ a 0 ≤ b 0 ∨ b 0 ≤ a 0 ∧ a 0 ≤ p 0) :
    dist p a < dist p b := by
  have hstrict : 0 < (b 0 - a 0)^2 := sq_pos_of_ne_zero
    (sub_ne_zero.mpr (fun eq => hab (h.first_coord_injective ha hb eq.symm)))
  have hh := mul_le_mul (h a ha p hp) (h b hb a ha) (abs_nonneg _) (abs_nonneg _)
  have hdot : 0 ≤ (a 0 - p 0)*(b 0 - a 0) + (a 1 - p 1)*(b 1 - a 1) := by
    rw [← abs_mul] at hh
    have hv := neg_le_abs ((a 1-p 1)*(b 1-a 1))
    rcases order with ho | ho
    · rw [abs_of_nonneg (sub_nonneg.mpr ho.1),abs_of_nonneg (sub_nonneg.mpr ho.2)] at hh
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr ho.2),abs_of_nonpos (sub_nonpos.mpr ho.1)] at hh
      nlinarith
  apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
  rw [chain_dist_sq,chain_dist_sq]
  nlinarith [sq_nonneg (b 1-a 1)]

private theorem HorizontalChain.equal_side_eq {S : Set Plane} (h : HorizontalChain S)
    {p a b : Plane} (hp : p ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (side : (p 0 ≤ a 0) ↔ (p 0 ≤ b 0)) (he : dist p a = dist p b) : a = b := by
  by_contra hn
  rcases le_total (a 0) (b 0) with hab | hba <;> by_cases hpa : p 0 ≤ a 0
  · exact (h.radial_lt hp ha hb hn (Or.inl ⟨hpa,hab⟩)).ne he
  · exact (h.radial_lt hp hb ha (Ne.symm hn) (Or.inr ⟨hab,le_of_not_ge (side.not.mp hpa)⟩)).ne he.symm
  · exact (h.radial_lt hp hb ha (Ne.symm hn) (Or.inl ⟨side.mp hpa,hba⟩)).ne he.symm
  · exact (h.radial_lt hp ha hb hn (Or.inr ⟨hba,le_of_not_ge hpa⟩)).ne he

/-- Three equidistant base labels on a chain containing the pin must have a coincidence.
This statement applies directly to limiting labels, even when the site law has atoms. -/
theorem HorizontalChain.equidistant_collision {S : Set Plane} (h : HorizontalChain S)
    {p a b c : Plane} (hp : p ∈ S) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : dist p a = dist p b) (hac : dist p a = dist p c) :
    a = b ∨ a = c ∨ b = c := by
  by_cases h₁ : p 0 ≤ a 0 <;> by_cases h₂ : p 0 ≤ b 0 <;> by_cases h₃ : p 0 ≤ c 0
  all_goals first
    | exact Or.inl (h.equal_side_eq hp ha hb (by tauto) hab)
    | exact Or.inr (Or.inl (h.equal_side_eq hp ha hc (by tauto) hac))
    | exact Or.inr (Or.inr (h.equal_side_eq hp hb hc (by tauto) (hab.symm.trans hac)))

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullSpatialGraph.lean` -/

/-! A sector-comparable spatial marginal lies on a graph of Lipschitz constant one half
in an explicit orthonormal coordinate system. -/

namespace ErdosPinnedDistances.HullSampling
open _root_.MeasureTheory _root_.Filter _root_.Set
noncomputable section
def centerSlope : Fin 8 → ℝ := ![-2,-1/2,1/2,2,-2,-1/2,1/2,2]

private theorem absBound {x y : ℝ} (h : (-y ≤ x ∧ x ≤ y) ∨ (y ≤ x ∧ x ≤ -y)) : |x| ≤ |y| := by
  rcases h with H | H
  · exact (abs_le.mpr H).trans (le_abs_self y)
  · exact (abs_le.mpr ⟨by linarith [H.1],H.2⟩).trans (neg_le_abs y)

private theorem sector_inequality (i : Fin 8) (p q : Plane) (h : sectorComparable (LinearEquiv.refl ℝ Plane) i p q) :
    2*|(p 1-q 1)-centerSlope i*(p 0-q 0)| ≤ |(p 0-q 0)+centerSlope i*(p 1-q 1)| := by
  have twice (x : ℝ) : 2*|x| = |2*x| := by rw [abs_mul]; norm_num
  rcases h with h | h
  all_goals
    rcases h with ⟨h₁,h₂⟩
    fin_cases i <;> norm_num [sectorRanks,centerSlope,project,sectorNormals] at h₁ h₂ ⊢ <;>
      rw [twice] <;>
      apply absBound <;> first | exact Or.inl ⟨by linarith,by linarith⟩ | exact Or.inr ⟨by linarith,by linarith⟩

def graphFrame (e : Plane ≃ₗᵢ[ℝ] Plane) (i : Fin 8) : Plane ≃ₗᵢ[ℝ] Plane := e.trans (turn (centerSlope i))

theorem sector_graph_slope (e : Plane ≃ₗᵢ[ℝ] Plane) (i : Fin 8) {p q : Plane}
    (h : sectorComparable e.toLinearEquiv i p q) :
    2*|graphFrame e i p 1-graphFrame e i q 1| ≤ |graphFrame e i p 0-graphFrame e i q 0| := by
  have H := sector_inequality i (e p) (e q) h
  let t := centerSlope i
  have ht : 0 < Real.sqrt (1+t^2) := Real.sqrt_pos.mpr (by positivity)
  change 2*|(turn t (e p)) 1-(turn t (e q)) 1| ≤ |(turn t (e p)) 0-(turn t (e q)) 0|
  simp only [turn_apply₀,turn_apply₁,← sub_div,abs_div,abs_of_pos ht,← mul_div_assoc,
    div_le_div_iff_of_pos_right ht]
  convert H using 2 <;> congr 1 <;> dsimp [t] <;> ring

theorem sectorComparable_closed (e : Plane ≃ₗᵢ[ℝ] Plane) (i : Fin 8) :
    IsClosed {q : Plane × Plane | sectorComparable e.toLinearEquiv i q.1 q.2} := by
  have pr (v : ℝ × ℝ) : Continuous (fun x : Plane => project v (e x)) :=
    (continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp e.continuous)).add
      (continuous_const.mul ((PiLp.continuous_apply 2 _ 1).comp e.continuous))
  have hr : Continuous (sectorRanks e.toLinearEquiv i) := (pr _).prodMk (pr _).neg
  exact (isClosed_le (hr.comp continuous_fst) (hr.comp continuous_snd)).union
    (isClosed_le (hr.comp continuous_snd) (hr.comp continuous_fst))

theorem support_sector_chain (μ : Measure Plane) [IsFiniteMeasure μ] (e : Plane ≃ₗᵢ[ℝ] Plane) (i : Fin 8)
    (h : ∀ᵐ q ∂μ.prod μ, sectorComparable e.toLinearEquiv i q.1 q.2) :
    ∀ x ∈ μ.support, ∀ y ∈ μ.support, sectorComparable e.toLinearEquiv i x y := by
  intro x hx y hy
  change (x,y) ∈ {q : Plane × Plane | sectorComparable e.toLinearEquiv i q.1 q.2}
  apply (μ.prod μ).support_subset_of_isClosed (sectorComparable_closed e i) h
  apply (Measure.mem_support_iff_forall _).mpr
  intro s hs
  obtain ⟨U,V,hU,hxU,hV,hyV,hsub⟩ := mem_nhds_prod_iff'.mp hs
  have a := (Measure.mem_support_iff_forall _).mp hx U (hU.mem_nhds hxU)
  have b := (Measure.mem_support_iff_forall _).mp hy V (hV.mem_nhds hyV)
  apply lt_of_lt_of_le _ (measure_mono hsub)
  rw [Measure.prod_prod]
  exact pos_iff_ne_zero.mpr (mul_ne_zero a.ne' b.ne')

theorem horizontal_graph_piece {μ : Measure Plane} [IsFiniteMeasure μ] (e : Plane ≃ₗᵢ[ℝ] Plane)
    (i : Fin 8) (h : ∀ᵐ q ∂μ.prod μ, sectorComparable e.toLinearEquiv i q.1 q.2) {H : Set Plane}
    (hH : H ⊆ μ.support) : HorizontalChain ((graphFrame e i).toIsometryEquiv '' H) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  have hs := sector_graph_slope e i (support_sector_chain μ e i h x (hH hx) y (hH hy))
  change |graphFrame e i x 1-graphFrame e i y 1| ≤ |graphFrame e i x 0-graphFrame e i y 0|
  linarith [abs_nonneg (graphFrame e i x 1-graphFrame e i y 1)]

/-- A positive diffuse part of a sector-comparable marked marginal gives a compact
graph piece with positive mass and no atoms of the ambient spatial law. -/
theorem positive_compact_graph {σ ν : Measure Plane} [IsFiniteMeasure σ] [IsFiniteMeasure ν]
    (hdom : σ ≤ ν) (e : Plane ≃ₗᵢ[ℝ] Plane) (i : Fin 8)
    (h : ∀ᵐ q ∂σ.prod σ, sectorComparable e.toLinearEquiv i q.1 q.2)
    (hd : 0 < σ {x | ν {x}=0}) : ∃ H : Set Plane, IsCompact H ∧ 0 < ν H ∧
      (∀ x ∈ H, ν {x}=0) ∧ HorizontalChain ((graphFrame e i).toIsometryEquiv '' H) := by
  let A := {x : Plane | ν {x}=0}
  have hA : MeasurableSet A := by
    have H := Measure.countable_meas_level_set_pos (μ := ν) (g := id) measurable_id
    have Eq : A = {x : Plane | 0 < ν {u | id u=x}}ᶜ := by ext x; simp [A]
    rw [Eq]
    exact H.measurableSet.compl
  have hmass : 0 < σ (σ.support ∩ A) := by
    exact hd.trans_eq (σ.measure_inter_eq_of_ae (t := σ.support) (s := A) σ.support_mem_ae).symm
  obtain ⟨H,hH,hK,hm⟩ := (Measure.isClosed_support.measurableSet.inter hA).exists_lt_isCompact hmass
  exact ⟨H,hK,hm.trans_le (hdom H),fun x hx => (hH hx).2,
    horizontal_graph_piece e i h (fun x hx => (hH hx).1)⟩

end
end ErdosPinnedDistances.HullSampling

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceEscape.lean` -/

/-! Tail control from the local three-base estimate. -/

namespace ErdosPinnedDistances
open _root_.Finset
noncomputable section
open Classical

/-- A pin within radius d with a base beyond R+2d has its whole radius class
outside radius R. Count these pin–base pairs using local ordered good quadruples. -/
theorem outside_pair_local_bound (P Y : Finset Plane) {o : Plane} {d R : ℝ} (hd : 0 ≤ d)
    (hY : Y ⊆ P) (hp : ∀ x ∈ Y, dist x o ≤ d) :
    let A := P.filter (fun a => R+2*d < dist a o)
    let S := P.filter (fun b => R < dist b o)
    2*(Y.card : ℝ)*A.card ≤ localThreeBaseCount P Y S + 2*(P.card + exceptionalPairs P) := by
  dsimp only
  let A := P.filter (fun a => R+2*d < dist a o)
  let S := P.filter (fun b => R < dist b o)
  have hAP : A ⊆ P := filter_subset ..
  have hSP : S ⊆ P := filter_subset ..
  have hAS : A ⊆ S := fun a ha => mem_filter.mpr ⟨hAP ha,by linarith [(mem_filter.mp ha).2]⟩
  have mate {x a b : Plane} (hx : x ∈ Y) (ha : a ∈ A) (hb : b ∈ P)
      (h : dist x a = dist x b) : b ∈ S := by
    refine mem_filter.mpr ⟨hb,?_⟩
    have t := dist_triangle a x o
    have u := dist_triangle x o b
    rw [dist_comm a x,h] at t
    rw [dist_comm o b] at u
    linarith [(mem_filter.mp ha).2, hp x hx]
  have localEq {x a : Plane} (hx : x ∈ Y) (ha : a ∈ A) :
      pinBaseWeight P (x,a) = ↑(∑ b ∈ S, (S.filter (GoodTriple P x a b)).card) := by
    unfold pinBaseWeight
    simp only [Nat.cast_sum]
    rw [← sum_subset hSP (f := fun b => (completions P x a b : ℝ)) (by
      intro b hb hbs
      have hem : P.filter (GoodTriple P x a b) = ∅ := filter_eq_empty_iff.mpr
        (fun c _ hg => hbs (mate hx ha hb hg.equal_distances.1))
      simp [completions,hem])]
    apply sum_congr rfl
    intro b _
    have he : S.filter (GoodTriple P x a b) = P.filter (GoodTriple P x a b) := by
      ext c
      simp only [mem_filter]
      exact ⟨fun h => ⟨hSP h.1,h.2⟩,fun h => ⟨mate hx ha h.1 h.2.equal_distances.2,h.2⟩⟩
    rw [he]; rfl
  have H := (pinBase_discrepancy P (Y ×ˢ A) (product_subset_product hY hAP)).2
  rw [sum_product, card_product, Nat.cast_mul] at H
  have cmp : (∑ x ∈ Y, ∑ a ∈ A, pinBaseWeight P (x,a)) ≤ (localThreeBaseCount P Y S : ℝ) := by
    unfold localThreeBaseCount
    push_cast
    apply sum_le_sum
    intro x hx
    calc
      _ = ∑ a ∈ A, ∑ b ∈ S, ((S.filter (GoodTriple P x a b)).card : ℝ) := by
        apply sum_congr rfl; intro a ha; simpa using localEq hx ha
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hAS (fun _ _ _ => sum_nonneg fun _ _ => by positivity)
  change 2*(Y.card : ℝ)*A.card ≤ (localThreeBaseCount P Y S : ℝ) + _
  linarith

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceTail.lean` -/

/-! Uniform tightness of near-extremizers after rescaling a disk containing a fixed large fraction.
The tail shrinks geometrically on successive enlargements, up to an error independent of the radius. -/

namespace ErdosPinnedDistances
open _root_.Finset _root_.Filter
noncomputable section
private theorem small_tail_term {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) (h : u ≤ t^3)
    (ht' : t ≤ 1) : u^(4/3:ℝ) + u^2 ≤ 2*t*u := by
  have h13 : u^(1/3:ℝ) ≤ t := calc
    _ ≤ (t^3)^(1/3:ℝ) := Real.rpow_le_rpow hu h (by norm_num)
    _ = t := by rw [← Real.rpow_natCast t 3, ← Real.rpow_mul ht]; norm_num
  have h3 : u ≤ t := h.trans (by nlinarith [mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) (by linarith : 0 ≤ t+1)])
  rw [show (4/3:ℝ) = 1+1/3 by norm_num, Real.rpow_add_of_nonneg hu (by norm_num) (by norm_num), Real.rpow_one]
  nlinarith [mul_le_mul_of_nonneg_left h13 hu,mul_le_mul_of_nonneg_left h3 hu]

/-- For a disk containing at least half the sites, the normalized next tail is at
most half the preceding tail plus a term tending to zero along a near-extremal sequence,
provided the initial omitted proportion is at most t cubed with 4Ct ≤ 1. -/
theorem outside_tail_step {P Y : Finset Plane} {o : Plane} {d R : ℝ}
    (hd : 0 ≤ d) (hY : Y ⊆ P) (hp : ∀ x ∈ Y, dist x o ≤ d) (hn : 0 < P.card)
    {t C : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hC : 0 ≤ C) (htC : 4*C*t ≤ 1)
    (hbound : ∀ S ⊆ P, (localThreeBaseCount P Y S : ℝ) ≤ C*((Y.card:ℝ)^(2/3:ℝ)*
      (S.card:ℝ)^(4/3:ℝ) + (S.card:ℝ)^2 + (P.card:ℝ)^(17/9:ℝ)))
    (hhalf : (P.card:ℝ) ≤ 2*Y.card)
    (hsmall : (((P.filter (fun x => R < dist x o)).card:ℝ)/P.card) ≤ t^3) :
    ((P.filter (fun x => R+2*d < dist x o)).card:ℝ)/P.card ≤
      (((P.filter (fun x => R < dist x o)).card:ℝ)/P.card)/2 +
      C*(P.card:ℝ)^(-(1/9):ℝ) + 2*((P.card:ℝ)+exceptionalPairs P)/(P.card:ℝ)^2 := by
  let n : ℝ := P.card
  let S := P.filter (fun x => R < dist x o)
  let A := P.filter (fun x => R+2*d < dist x o)
  let u := (S.card:ℝ)/n
  have npos : 0 < n := Nat.cast_pos.mpr hn
  have unon : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) npos.le
  have scu : (S.card:ℝ) = n*u := by dsimp [u]; field_simp
  have hsize : (Y.card:ℝ) ≤ n := Nat.cast_le.mpr (card_le_card hY)
  have hinc := hbound S (filter_subset ..)
  have homog : n^(2/3:ℝ)*(S.card:ℝ)^(4/3:ℝ) = n^2*u^(4/3:ℝ) := by
    rw [scu,Real.mul_rpow npos.le unon,← mul_assoc,← Real.rpow_add npos]
    norm_num
  have eh : n^(17/9:ℝ) = n^2 * n^(-(1/9):ℝ) := by
    rw [← Real.rpow_natCast n 2,← Real.rpow_add npos]; norm_num
  have mix := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _) hsize
    (by norm_num : 0 ≤ (2/3:ℝ))) (Real.rpow_nonneg (Nat.cast_nonneg S.card) (4/3:ℝ))
  rw [homog] at mix
  have mult : C*(u^(4/3:ℝ)+u^2) ≤ u/2 := by
    nlinarith [mul_le_mul_of_nonneg_left (small_tail_term unon ht hsmall ht') hC,
      mul_le_mul_of_nonneg_right htC unon]
  have H := outside_pair_local_bound P Y hd hY hp (R := R)
  change 2*(Y.card:ℝ)*A.card ≤ (localThreeBaseCount P Y S:ℝ) + 2*(n + exceptionalPairs P) at H
  change (A.card:ℝ)/n ≤ u/2+C*n^(-(1/9):ℝ)+2*(n+exceptionalPairs P)/n^2
  change (localThreeBaseCount P Y S : ℝ) ≤ C*((Y.card:ℝ)^(2/3:ℝ)*
    (S.card:ℝ)^(4/3:ℝ) + (S.card:ℝ)^2 + n^(17/9:ℝ)) at hinc
  rw [eh] at hinc
  have squares : (S.card:ℝ)^2 = n^2*u^2 := by rw [scu,mul_pow]
  rw [squares] at hinc
  have ha := mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg A.card)
  change n * A.card ≤ _ at ha
  field_simp [npos.ne']
  nlinarith only [ha,H,hinc,mul_le_mul_of_nonneg_left mix hC,
    mul_le_mul_of_nonneg_left mult (sq_nonneg n)]

/-- Uniform iteration of the disk-tail estimate. -/
theorem iterate_half_tail {a : ℕ → ℝ} {e : ℝ}
    (h : ∀ j, a (j+1) ≤ a j/2 + e) (h0 : a 0 ≤ 1) (he : 0 ≤ e) (j : ℕ) :
    a j ≤ (1/2:ℝ)^j + 2*e := by
  induction j with
  | zero => simpa using (show a 0 ≤ 1+2*e by linarith)
  | succ j ih => rw [pow_succ]; linarith [h j]

/-- Tail estimate for actual planar no-four-cocircular sets after choosing a disk
omitting at most a fixed small absolute proportion of the sites. -/
theorem normalized_disk_tail (P : Finset Plane) (hg : NoFourCocircular P) (o : Plane) {d : ℝ}
    (hd : 0 ≤ d) (hn : 0 < P.card) (hcore :
      ((P.filter (fun x => d < dist x o)).card:ℝ)/P.card ≤ (1/(10^16):ℝ)^3) (j : ℕ) :
    ((P.filter (fun x => (1+2*(j:ℝ))*d < dist x o)).card:ℝ)/P.card ≤
      (1/2:ℝ)^j + 2*(10^15*(P.card:ℝ)^(-(1/9):ℝ) +
        2*((P.card:ℝ)+exceptionalPairs P)/(P.card:ℝ)^2) := by
  let Y := P.filter (fun x => dist x o ≤ d)
  let T (R : ℝ) := P.filter (fun x => R < dist x o)
  let a (i : ℕ) := ((T ((1+2*(i:ℝ))*d)).card:ℝ)/P.card
  have npos : 0 < (P.card:ℝ) := Nat.cast_pos.mpr hn
  have hsum : Y.card + (T d).card = P.card := by
    simpa [Y,T,not_le] using P.card_filter_add_card_filter_not (fun x => dist x o ≤ d)
  have hc : ((T d).card:ℝ) ≤ ((1/(10^16):ℝ)^3)*(P.card:ℝ) := (div_le_iff₀ npos).mp hcore
  have hh : (P.card:ℝ) ≤ 2*Y.card := by exact_mod_cast hsum ▸ (show Y.card + (T d).card ≤ 2*Y.card by
    have he : (Y.card:ℝ)+(T d).card = P.card := by exact_mod_cast hsum
    have hh' : ((T d).card:ℝ) ≤ Y.card := by linarith
    exact_mod_cast (show (Y.card:ℝ)+(T d).card ≤ 2*Y.card by linarith))
  have ha (i : ℕ) : a i ≤ (1/(10^16):ℝ)^3 := by
    apply le_trans _ hcore
    apply div_le_div_of_nonneg_right _ npos.le
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    obtain ⟨hxP,hxR⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hxP,by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hd]⟩
  have hn0 : 0 ≤ exceptionalPairs P := by
    unfold exceptionalPairs
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num
  apply iterate_half_tail (a := a) _ (by linarith [ha 0]) (by positivity)
  intro i
  have step := outside_tail_step (P := P) (Y := Y) hd (filter_subset ..)
    (fun x hx => (mem_filter.mp hx).2) hn (t := 1/10^16) (C := 10^15)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun S hS => by simpa only [show (10:ℝ)^15 = 1000000000000000 by norm_num] using local_three_base_bound_explicit P Y S hg (filter_subset ..) hS)
    hh (ha i)
  simpa [a,T, add_assoc, show (1+2*((i:ℝ)+1))*d = (1+2*(i:ℝ))*d+2*d by ring] using step

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceNormalizeNode.lean` -/

/-! A tight normalization of arbitrary no-four-cocircular near-extremal nodes. -/

namespace ErdosPinnedDistances
open _root_.Finset _root_.Filter _root_.MeasureTheory _root_.Set
noncomputable section
def nodeDenom : ℕ := 10^48
def nodeCap : ℝ := 1 - (1/(10:ℝ)^16)^3

theorem nodeCap_mem : 0 < nodeCap ∧ nodeCap < 1 := by norm_num [nodeCap]

def normalizeSite (o : Plane) (d : ℝ) (x : Plane) := d⁻¹ • (x-o)

theorem normalizeSite_dist (o : Plane) {d : ℝ} (hd : 0 < d) (x y : Plane) :
    dist (normalizeSite o d x) (normalizeSite o d y) = dist x y/d := by
  simp [normalizeSite,dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,norm_smul,
    Real.norm_eq_abs,abs_of_pos hd,div_eq_inv_mul]

theorem dist_normalizeSite (o : Plane) {d : ℝ} (hd : 0 < d) (x y : Plane) :
    dist (normalizeSite o d x) y = dist x (d • y + o)/d := by
  have h : normalizeSite o d (d • y + o) = y := by simp [normalizeSite,smul_smul,hd.ne']
  simpa only [h] using normalizeSite_dist o hd x (d • y + o)

/-- Every set of at least two sites has a positive scale at which the unit disk
omits at most the fixed tail fraction and every radius-half disk has mass below the atom cap. -/
theorem choose_node_scale (P : Finset Plane) (hn : 2 ≤ P.card) :
    ∃ (o : Plane) (d : ℝ), 0 < d ∧
      ((P.filter (fun x => d < dist x o)).card:ℝ)/P.card ≤ (1/(10:ℝ)^16)^3 ∧
      ∀ z : Plane, ((P.filter (fun x => dist (normalizeSite o d x) z < 1/2)).card:ℝ)/P.card ≤ nodeCap := by
  let n := P.card
  let k := n - n/nodeDenom
  have hk0 : 2 ≤ k := by dsimp [k,n,nodeDenom]; omega
  have hkn : k ≤ P.card := Nat.sub_le ..
  obtain ⟨o,d,hd,hk,hmin⟩ := smallest_covering_disk P k hk0 hkn
  have hn0 : 0 < (P.card:ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv : n/nodeDenom * nodeDenom ≤ n := Nat.div_mul_le_self ..
  have hrem : n < (n/nodeDenom+1)*nodeDenom := by simpa only [Nat.mul_comm nodeDenom] using Nat.lt_mul_div_succ n (show 0 < nodeDenom by norm_num [nodeDenom])
  refine ⟨o,d,hd,?_,?_⟩
  · have hsum : (inDisk P o d).card + (P.filter (fun x => d < dist x o)).card = n := by
      simpa [inDisk,not_le,n] using P.card_filter_add_card_filter_not (fun x => dist x o ≤ d)
    have hb : (P.filter (fun x => d < dist x o)).card * nodeDenom ≤ P.card := by
      apply le_trans _ hdiv; apply Nat.mul_le_mul_right; dsimp [k] at hk; omega
    apply (div_le_iff₀ hn0).mpr
    have hreal : (((P.filter (fun x => d < dist x o)).card):ℝ)*(nodeDenom:ℝ) ≤ P.card := by exact_mod_cast hb
    norm_num [nodeDenom] at hreal ⊢
    linarith
  · intro z
    let Q := P.filter (fun x => dist (normalizeSite o d x) z < 1/2)
    have hs : Q ⊆ inDisk P (d • z + o) (d/2) := by
      intro x hx
      obtain ⟨hxP,hxD⟩ := mem_filter.mp hx
      rw [dist_normalizeSite o hd,div_lt_iff₀ hd] at hxD
      exact mem_filter.mpr ⟨hxP,by linarith⟩
    have hq : Q.card < k := by
      by_contra! hu
      linarith [hmin _ _ (hu.trans (Finset.card_le_card hs))]
    have hupper : Q.card * nodeDenom + n ≤ n * nodeDenom := by
      have h' : Q.card + (n/nodeDenom+1) ≤ n := by dsimp [k] at hq; omega
      have h'' := Nat.mul_le_mul_right nodeDenom h'
      rw [Nat.add_mul] at h''
      omega
    apply (div_le_iff₀ hn0).mpr
    have hreal : (Q.card:ℝ)*(nodeDenom:ℝ)+P.card ≤ (P.card:ℝ)*(nodeDenom:ℝ) := by exact_mod_cast hupper
    change (Q.card:ℝ) ≤ nodeCap * P.card
    norm_num [nodeDenom,nodeCap] at hreal ⊢
    linarith

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullOrder.lean` -/

/-! The original rank labels preserve both spatial orders under every node normalization. -/

namespace ErdosPinnedDistances.HullSampling
open _root_.MeasureTheory _root_.Filter _root_.Set _root_.Finset
open scoped _root_.Topology
noncomputable section
abbrev RankedSite := Plane × RankSquare

def rankCoord (j : Fin 2) (s : RankSquare) : ℝ := ![(s.1:ℝ),(s.2:ℝ)] j

def axisCoord (frame : Plane ≃ₗ[ℝ] Plane) (i : Fin 8) (j : Fin 2) (x : Plane) : ℝ :=
  ![(sectorRanks frame i x).1,(sectorRanks frame i x).2] j

theorem continuous_rankCoord (j : Fin 2) : Continuous (rankCoord j) := by
  fin_cases j
  · exact continuous_subtype_val.comp continuous_fst
  · exact continuous_subtype_val.comp continuous_snd

theorem continuous_axisCoord (e : Plane ≃ₗᵢ[ℝ] Plane) (i : Fin 8) (j : Fin 2) :
    Continuous (axisCoord e.toLinearEquiv i j) := by
  have proj (n : ℝ × ℝ) : Continuous (fun x : Plane => project n (e x)) :=
    (continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp e.continuous)).add
      (continuous_const.mul ((PiLp.continuous_apply 2 _ 1).comp e.continuous))
  fin_cases j
  · exact proj _
  · exact (proj _).neg

theorem axisCoord_normalize (frame : Plane ≃ₗ[ℝ] Plane) (i : Fin 8) (j : Fin 2) (o x : Plane) (d : ℝ) :
    axisCoord frame i j (normalizeSite o d x) = d⁻¹*(axisCoord frame i j x-axisCoord frame i j o) := by
  fin_cases j <;> simp [axisCoord,sectorRanks,project,normalizeSite] <;> ring

theorem rankCoord_label_le_iff {P : Finset Plane} {frame : Plane ≃ₗ[ℝ] Plane} {i : Fin 8}
    (hg : GenericSectorRanks P frame i) (j : Fin 2) {x y : Plane} (hx : x ∈ P) (hy : y ∈ P) :
    rankCoord j (rankLabel P frame i hg x) ≤ rankCoord j (rankLabel P frame i hg y) ↔
      axisCoord frame i j x ≤ axisCoord frame i j y := by
  fin_cases j
  · exact siteRank_le_iff _ _ hg.1 hx hy
  · exact siteRank_le_iff _ _ hg.2 hx hy

def rankAgreement (e : Plane ≃ₗᵢ[ℝ] Plane) (i : Fin 8) : Set (RankedSite × RankedSite) := {w | ∀ j : Fin 2,
  let v := axisCoord e.toLinearEquiv i j
  let u := rankCoord j
  (v w.1.1 ≤ v w.2.1 ∧ u w.1.2 ≤ u w.2.2) ∨ (v w.2.1 ≤ v w.1.1 ∧ u w.2.2 ≤ u w.1.2)}

theorem isClosed_rankAgreement (e : Plane ≃ₗᵢ[ℝ] Plane) (i : Fin 8) : IsClosed (rankAgreement e i) := by
  rw [show rankAgreement e i = ⋂ j : Fin 2, {w : RankedSite × RankedSite |
    (axisCoord e.toLinearEquiv i j w.1.1 ≤ axisCoord e.toLinearEquiv i j w.2.1 ∧ rankCoord j w.1.2 ≤ rankCoord j w.2.2) ∨
    (axisCoord e.toLinearEquiv i j w.2.1 ≤ axisCoord e.toLinearEquiv i j w.1.1 ∧ rankCoord j w.2.2 ≤ rankCoord j w.1.2)} by ext w; simp [rankAgreement]]
  apply isClosed_iInter
  intro j
  have v := continuous_axisCoord e i j
  have u := continuous_rankCoord j
  have vl : Continuous (fun w : RankedSite × RankedSite => axisCoord e.toLinearEquiv i j w.1.1) := v.comp (continuous_fst.comp continuous_fst)
  have vr : Continuous (fun w : RankedSite × RankedSite => axisCoord e.toLinearEquiv i j w.2.1) := v.comp (continuous_fst.comp continuous_snd)
  have ul : Continuous (fun w : RankedSite × RankedSite => rankCoord j w.1.2) := u.comp (continuous_snd.comp continuous_fst)
  have ur : Continuous (fun w : RankedSite × RankedSite => rankCoord j w.2.2) := u.comp (continuous_snd.comp continuous_snd)
  exact ((isClosed_le vl vr).inter (isClosed_le ul ur)).union ((isClosed_le vr vl).inter (isClosed_le ur ul))

def nodeAttributes (P : Finset Plane) (e : Plane ≃ₗᵢ[ℝ] Plane) (i : Fin 8)
    (hg : GenericSectorRanks P e.toLinearEquiv i) (o : Plane) (d : ℝ) (x : Plane) : RankedSite :=
  (normalizeSite o d x,rankLabel P e.toLinearEquiv i hg x)

theorem node_rank_agreement (P Q : ℕ → Finset Plane) (hq : ∀ n, (Q n).Nonempty) (hs : ∀ n, Q n ⊆ P n)
    (e : Plane ≃ₗᵢ[ℝ] Plane) (i : Fin 8) (hg : ∀ n, GenericSectorRanks (P n) e.toLinearEquiv i)
    (o : ℕ → Plane) (d : ℕ → ℝ) (hd : ∀ n, 0<d n) {μ : ProbabilityMeasure RankedSite}
    (hw : Tendsto (fun n => empirical (Q n) (hq n) (nodeAttributes (P n) e i (hg n) (o n) (d n))) atTop (𝓝 μ)) :
    rankAgreement e i ∈ ae ((μ : Measure RankedSite).prod (μ : Measure RankedSite)) := by
  let g n := nodeAttributes (P n) e i (hg n) (o n) (d n)
  let q n := empirical (Q n) (hq n) (g n)
  have hp : Tendsto (fun n => (q n).prod (q n)) atTop (𝓝 (μ.prod μ)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hw.prodMk_nhds hw)
  have h0 (n : ℕ) : ((q n).prod (q n) : Measure (RankedSite × RankedSite)) (rankAgreement e i)ᶜ = 0 := by
    change ∀ᵐ w ∂(q n : Measure RankedSite).prod (q n : Measure RankedSite), w ∈ rankAgreement e i
    apply (Measure.ae_prod_iff_ae_ae (isClosed_rankAgreement e i).measurableSet).mpr
    apply empirical_ae
    intro x hx
    apply empirical_ae
    intro y hy j
    let v := axisCoord e.toLinearEquiv i j
    have H (a b : Plane) (ha : a ∈ Q n) (hb : b ∈ Q n) (hv : v a ≤ v b) :
        v (g n a).1 ≤ v (g n b).1 ∧ rankCoord j (g n a).2 ≤ rankCoord j (g n b).2 := by
      refine ⟨?_,(rankCoord_label_le_iff (hg n) j (hs n ha) (hs n hb)).mpr hv⟩
      change axisCoord _ _ _ (normalizeSite _ _ a) ≤ axisCoord _ _ _ (normalizeSite _ _ b)
      rw [axisCoord_normalize,axisCoord_normalize]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hv _) (inv_nonneg.mpr (hd n).le)
    exact (le_total (v x) (v y)).imp (H x y hx hy) (H y x hy hx)
  have H := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hp (isClosed_rankAgreement e i).isOpen_compl
  change ((μ : Measure RankedSite).prod (μ : Measure RankedSite)) (rankAgreement e i)ᶜ ≤
    atTop.liminf (fun n => ((q n).prod (q n) : Measure (RankedSite × RankedSite)) (rankAgreement e i)ᶜ) at H
  change ((μ : Measure RankedSite).prod (μ : Measure RankedSite)) (rankAgreement e i)ᶜ = 0
  simp only [h0,liminf_const,nonpos_iff_eq_zero] at H
  exact H

end
end ErdosPinnedDistances.HullSampling

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceNodeCompact.lean` -/

/-! Tight rescaling of a near-extremal node with inherited compact ranks. -/

namespace ErdosPinnedDistances
open _root_.Finset _root_.Filter _root_.MeasureTheory Metric _root_.Set HullSampling
open scoped _root_.Topology _root_.ENNReal
noncomputable section
open Classical

private theorem node_tail_error {P : ℕ → Finset Plane} (h : NearExtremal P) :
    Tendsto (fun n => 2*(10^15*((P n).card:ℝ)^(-(1/9):ℝ) +
        2*(((P n).card:ℝ)+exceptionalPairs (P n))/((P n).card:ℝ)^2)) atTop (𝓝 0) := by
  have grow : Tendsto (fun n => ((P n).card:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp h.growth
  have power := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/9)).comp grow
  have inv := tendsto_inv_atTop_zero.comp grow
  have hsum := (((power.const_mul (10^15:ℝ)).add ((inv.add h.exceptional).const_mul (2:ℝ))).const_mul (2:ℝ))
  simp only [add_zero,mul_zero] at hsum
  apply hsum.congr'
  filter_upwards [h.growth.eventually_ge_atTop 1] with n hn
  have hp : ((P n).card:ℝ)≠0 := (Nat.cast_pos.mpr hn).ne'
  dsimp only [Function.comp_apply]
  field_simp

private theorem empirical_real_apply {I X : Type*} [MeasurableSpace X] (P : Finset I) (hne : P.Nonempty)
    (g : I → X) {B : Set X} (hm : MeasurableSet B) :
    (empirical P hne g : Measure X).real B = ((P.filter (fun x => g x ∈ B)).card:ℝ)/P.card := by
  rw [Measure.real,empirical_apply _ _ _ _ hm,ENNReal.toReal_div]
  simp

private theorem tight_empirical_of_eventual {I X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : ℕ → Finset I) (hne : ∀ n, (P n).Nonempty) (g : ℕ → I → X)
    (h : ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ᶠ n in atTop,
      (empirical (P n) (hne n) (g n) : Measure X).real Kᶜ ≤ ε) :
    IsTightMeasureSet {((m : ProbabilityMeasure X):Measure X) | m ∈ range (fun n => empirical (P n) (hne n) (g n))} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases ht : ε=⊤
  · exact ⟨∅,isCompact_empty,fun _ _ => ht ▸ le_top⟩
  have pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' ht
  obtain ⟨K,hK,hlim⟩ := h ε.toReal pos
  obtain ⟨N,hN⟩ := eventually_atTop.mp hlim
  let early := (Finset.range N).biUnion fun n => (P n).image (g n)
  let C := K ∪ (early:Set X)
  have cc : IsCompact C := hK.union early.finite_toSet.isCompact
  refine ⟨C,cc,?_⟩
  rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
  by_cases hn : N ≤ n
  · apply (measure_mono (compl_subset_compl.mpr (subset_union_left (t := (early:Set X))))).trans
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ht).mp (hN n hn)
  · have all : ∀ᵐ x ∂(empirical (P n) (hne n) (g n):Measure X), x ∈ C := by
      apply empirical_ae; intro x hx
      exact Or.inr (mem_biUnion.mpr ⟨n,mem_range.mpr (lt_of_not_ge hn),mem_image_of_mem _ hx⟩)
    exact (ae_iff.mp all).le.trans (bot_le)

private theorem augmented_node_tight {P : ℕ → Finset Plane} (near : NearExtremal P)
    (hne : ∀ n, (P n).Nonempty) (o : ℕ → Plane) (d : ℕ → ℝ) (hd : ∀ n, 0 < d n)
    (core : ∀ n, (((P n).filter (fun x => d n < dist x (o n))).card:ℝ)/(P n).card ≤ (1/(10:ℝ)^16)^3)
    (rank : ℕ → Plane → RankSquare) :
    IsTightMeasureSet {((m : ProbabilityMeasure (Plane × RankSquare)):Measure (Plane × RankSquare)) |
      m ∈ range (fun n => empirical (P n) (hne n) (fun x => (normalizeSite (o n) (d n) x,rank n x)))} := by
  let g n (x : Plane) := (normalizeSite (o n) (d n) x,rank n x)
  apply tight_empirical_of_eventual P hne g
  intro ε hε
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)<1)
  obtain ⟨j,hj⟩ := (hp.eventually_lt_const (show 0 < ε/2 by positivity)).exists
  let R : ℝ := 1+2*(j:ℝ)
  let K := closedBall (0:Plane) R ×ˢ (univ:Set RankSquare)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_univ
  refine ⟨K,hK,?_⟩
  filter_upwards [(node_tail_error near).eventually_lt_const (show 0 < ε/2 by positivity)] with n herr
  have H := normalized_disk_tail (P n) (near.noFour n) (o n) (hd n).le (hne n).card_pos (core n) j
  rw [empirical_real_apply (P n) (hne n) (g n) hK.isClosed.measurableSet.compl]
  have eq x : g n x ∈ Kᶜ ↔ R*d n < dist x (o n) := by
    change ¬(dist (normalizeSite (o n) (d n) x) 0 ≤ R ∧ rank n x ∈ (univ:Set RankSquare)) ↔ _
    simp only [Set.mem_univ,and_true,not_le,dist_normalizeSite _ (hd n),smul_zero,zero_add]
    exact lt_div_iff₀ (hd n)
  apply le_trans _ (H.trans (by linarith only [hj,herr]))
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter] at hx
  obtain ⟨hx,hmem⟩ := hx
  exact Finset.mem_filter.mpr ⟨hx,(eq x).mp hmem⟩

/-- Simultaneous spatial and rank compactness for each node. The planar marginal is
a probability measure and every singleton has mass bounded by the same constant. -/
theorem normalize_node_compact {P : ℕ → Finset Plane} (near : NearExtremal P)
    (hcard : ∀ n, 2 ≤ (P n).card) (hne : ∀ n, (P n).Nonempty)
    (rank : ℕ → Plane → RankSquare) (ρ : ProbabilityMeasure RankSquare)
    (hrank : Tendsto (fun n => empirical (P n) (hne n) (rank n)) atTop (𝓝 ρ)) :
    ∃ (o : ℕ → Plane) (d : ℕ → ℝ) (φ : ℕ → ℕ) (μ : ProbabilityMeasure (Plane × RankSquare)),
      (∀ n, 0 < d n) ∧ StrictMono φ ∧
      Tendsto (fun k => empirical (P (φ k)) (hne (φ k)) (fun x => (normalizeSite (o (φ k)) (d (φ k)) x,rank (φ k) x))) atTop (𝓝 μ) ∧
      μ.map Prod.snd = ρ ∧ ∀ z : Plane, (μ.map Prod.fst:Measure Plane).real {z} ≤ nodeCap := by
  choose o d hd core cap using fun n => choose_node_scale (P n) (hcard n)
  let A := Plane × RankSquare
  let g n (x : Plane) := (normalizeSite (o n) (d n) x,rank n x)
  let U n := empirical (P n) (hne n) (g n)
  have tight := augmented_node_tight near hne o d hd core rank
  have compact : IsCompact (closure (range U)) := isCompact_closure_of_isTightMeasureSet tight
  obtain ⟨μ,_,φ,hφ,hw⟩ := compact.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  have ranklim := (ProbabilityMeasure.continuous_map (continuous_snd (X := Plane) (Y := RankSquare))).continuousAt.tendsto.comp hw
  have ranklim' : Tendsto (fun k => empirical (P (φ k)) (hne (φ k)) (rank (φ k))) atTop (𝓝 (μ.map Prod.snd)) := by
    apply ranklim.congr
    intro k
    exact empirical_map_eq (P (φ k)) (hne (φ k)) (g (φ k)) measurable_snd
  refine ⟨o,d,φ,μ,hd,hφ,hw,tendsto_nhds_unique ranklim' (hrank.comp hφ.tendsto_atTop),?_⟩
  intro z
  let B : Set A := Prod.fst ⁻¹' ball z (1/2)
  have hB : IsOpen B := isOpen_ball.preimage continuous_fst
  have all (k) : ((U (φ k)):Measure A) B ≤ ENNReal.ofReal nodeCap := by
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal nodeCap_mem.1.le]
    change (U (φ k):Measure A).real B ≤ _
    rw [show U (φ k) = empirical (P (φ k)) (hne (φ k)) (g (φ k)) from rfl,empirical_real_apply _ _ _ hB.measurableSet]
    exact cap (φ k) z
  have lim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw hB
  have hle : (μ:Measure A) B ≤ ENNReal.ofReal nodeCap := by
    refine lim.trans (liminf_le_of_le (by isBoundedDefault) ?_)
    intro t ht; obtain ⟨n,hn⟩ := ht.exists; exact hn.trans (all n)
  have rect : (μ.map Prod.fst:Measure Plane) {z} ≤ (μ:Measure A) B := by
    change ((μ:Measure A).map Prod.fst) {z} ≤ _
    rw [Measure.map_apply measurable_fst (measurableSet_singleton z)]
    exact measure_mono (preimage_mono (singleton_subset_iff.mpr (mem_ball_self (by norm_num))))
  simpa only [Measure.real,ENNReal.toReal_ofReal nodeCap_mem.1.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (rect.trans hle)

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceCarrierMidpoints.lean` -/

/-! Finite popular-midpoint reduction for reflected source–target pairs. -/

namespace ErdosPinnedDistances
open _root_.Finset
open scoped Pointwise
noncomputable section
/-- Ordered first bases of distinct pairs reflected about a specified midpoint. -/
def reflectedBases (B : Finset ℝ) (u : ℝ) := B.filter (fun b => 2*u-b ∈ B ∧ 2*u-b ≠ b)

def popularMidpoints (B : Finset ℝ) (N k : ℝ) : Finset ℝ :=
  ((B+B).image (· / 2)).filter (fun u => N ≤ 2*k*(reflectedBases B u).card)

def popularAbscissae (A B : Finset ℝ) (a o N k : ℝ) : Finset ℝ :=
  A.filter (fun x => a ≠ 0 ∧ o+a*x ∈ popularMidpoints B N k)

/-- Total reflected representations on a family of midpoints are at most |B|². -/
theorem reflected_midpoint_sum_le (B M : Finset ℝ) :
    ∑ u ∈ M, (reflectedBases B u).card ≤ B.card^2 := by
  let f : (Σ _ : ℝ, ℝ) → ℝ × ℝ := fun q => (q.2,2*q.1-q.2)
  have map : Set.MapsTo f (M.sigma (reflectedBases B)) ((B ×ˢ B : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
    intro q hq
    obtain ⟨_,h⟩ := mem_sigma.mp hq
    obtain ⟨hb,hb',_⟩ := mem_filter.mp h
    exact mk_mem_product hb hb'
  have inj : Function.Injective f := by
    rintro ⟨u,b⟩ ⟨v,c⟩ h
    obtain ⟨rfl,h⟩ := Prod.mk.inj h
    have e : u=v := by linarith
    subst v; rfl
  simpa only [card_sigma,card_product,sq] using card_le_card_of_injOn f map inj.injOn

theorem popular_midpoints_card {N k : ℝ} (hN : 0 < N) (hk : 0 ≤ k) (B : Finset ℝ)
    (hs : (B.card : ℝ) ≤ N) : ((popularMidpoints B N k).card : ℝ) ≤ 2*k*N := by
  let M := popularMidpoints B N k
  have low (u) (hu : u ∈ M) : N ≤ 2*k*(reflectedBases B u).card := (mem_filter.mp hu).2
  have high : (∑ u ∈ M, ((reflectedBases B u).card : ℝ)) ≤ (B.card : ℝ)^2 := by
    exact_mod_cast reflected_midpoint_sum_le B M
  have h := sum_le_sum low
  rw [sum_const,nsmul_eq_mul,← mul_sum] at h
  apply (mul_le_mul_iff_left₀ hN).mp
  calc
    _ ≤ 2*k*∑ u ∈ M, ((reflectedBases B u).card : ℝ) := h
    _ ≤ 2*k*(B.card : ℝ)^2 := by gcongr
    _ ≤ 2*k*N^2 := by gcongr
    _ = 2*k*N*N := by ring

theorem mem_popular_of_rich {B : Finset ℝ} {u N k : ℝ} (hN : 0 < N)
    (h : N ≤ 2*k*(reflectedBases B u).card) : u ∈ popularMidpoints B N k := by
  have pos : 0 < (reflectedBases B u).card := by
    by_contra! hz
    have he : (reflectedBases B u).card = 0 := by omega
    simp [he] at h
    linarith
  obtain ⟨b,hb⟩ := card_pos.mp pos
  obtain ⟨hb,hb',_⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨mem_image.mpr ⟨_,add_mem_add hb hb',by ring⟩,h⟩

/-- Counts reflected partners on target lines not perpendicular to their source. -/
def nonperpPartnerCount {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (A : ι → Finset ℝ) (B : κ → Finset ℝ) (a o : ι → κ → ℝ) : ℝ :=
  ∑ i ∈ I, ∑ j ∈ J, ∑ x ∈ A i,
    if a i j ≠ 0 then ((reflectedBases (B j) (o i j+a i j*x)).card : ℝ) else 0

/-- A positive density of reflected pairs forces positive mean occupancy of the popular
targets. All cardinality upper bounds use the same scale N. -/
theorem popular_abscissae_density {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (A : ι → Finset ℝ) (B : κ → Finset ℝ) (a o : ι → κ → ℝ) {N k : ℝ}
    (hN : 0 < N) (hk : 0 < k) (hA : ∀ i ∈ I, ((A i).card : ℝ) ≤ N)
    (hB : ∀ j ∈ J, ((B j).card : ℝ) ≤ N)
    (hraw : N^2*I.card*J.card ≤ k*nonperpPartnerCount I J A B a o) :
    N*I.card*J.card ≤ 2*k*∑ i ∈ I, ∑ j ∈ J,
      ((popularAbscissae (A i) (B j) (a i j) (o i j) N k).card : ℝ) := by
  let E := fun i j => popularAbscissae (A i) (B j) (a i j) (o i j) N k
  let c := fun i j x => ((reflectedBases (B j) (o i j+a i j*x)).card : ℝ)
  let cnt := fun i j x => if a i j ≠ 0 then c i j x else 0
  have point (i) (_ : i ∈ I) (j) (hj : j ∈ J) (x) (hx : x ∈ A i) :
      2*k*cnt i j x ≤ N + (if x ∈ E i j then 2*k*N else 0) := by
    have cap : c i j x ≤ N := (Nat.cast_le.mpr (card_le_card (filter_subset ..))).trans (hB j hj)
    by_cases ha : a i j = 0
    · simp only [cnt,ha,ne_eq,not_true_eq_false,ite_false,mul_zero]
      split <;> positivity
    by_cases hr : N ≤ 2*k*c i j x
    · have he : x ∈ E i j := mem_filter.mpr ⟨hx,ha,mem_popular_of_rich hN hr⟩
      rw [show cnt i j x = c i j x from ite_eq_left ha,ite_eq_left he]
      linarith [mul_le_mul_of_nonneg_left cap (show 0 ≤ 2*k by positivity)]
    · have he : x ∉ E i j := fun h => hr (mem_filter.mp (mem_filter.mp h).2.2).2
      rw [show cnt i j x = c i j x from ite_eq_left ha,ite_eq_right he,add_zero]
      exact le_of_lt (lt_of_not_ge hr)
  have per (i) (hi : i ∈ I) (j) (hj : j ∈ J) :
      2*k*(∑ x ∈ A i, cnt i j x) ≤ N^2 + 2*k*N*(E i j).card := by
    have h := sum_le_sum (point i hi j hj)
    have hc : (A i).filter (fun x => x ∈ E i j) = E i j := by ext x; simp [E,popularAbscissae]
    rw [← mul_sum,sum_add_distrib] at h
    conv_rhs at h => rw [← sum_filter,hc]
    simp only [sum_const,nsmul_eq_mul] at h
    nlinarith only [h,mul_le_mul_of_nonneg_right (hA i hi) hN.le]
  have h := sum_le_sum (fun i hi => sum_le_sum (per i hi))
  simp only [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at h
  change N^2*I.card*J.card ≤ k*(∑ i ∈ I, ∑ j ∈ J, ∑ x ∈ A i, cnt i j x) at hraw
  apply (mul_le_mul_iff_left₀ hN).mp
  change (N*I.card*J.card)*N ≤ (2*k*∑ i ∈ I, ∑ j ∈ J, ((E i j).card : ℝ))*N
  nlinarith only [h,hraw]

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceCarrierRays.lean` -/

/-! The adjacent-ray bound in Appendix B. Each pair of positive rays in consecutive
directions supplies disjoint sums in the Cartesian product of the two sumsets. -/

namespace ErdosPinnedDistances
open _root_.Finset
open scoped Pointwise BigOperators
noncomputable section
private theorem ray_sum_wedge {a b x y : ℝ} (hab : a < b) (hx : 0 < x) (hy : 0 < y) :
    a*(x+y) < a*x+b*y ∧ a*x+b*y < b*(x+y) := by
  constructor
  · nlinarith [mul_pos (sub_pos.mpr hab) hy]
  · nlinarith [mul_pos (sub_pos.mpr hab) hx]

private theorem ray_sum_unique {a b x y u v : ℝ} (hab : a ≠ b)
    (h₀ : x+y = u+v) (h₁ : a*x+b*y = a*u+b*v) : x = u ∧ y = v := by
  have h : (a-b)*(x-u) = 0 := by
    linear_combination h₁ - b*h₀
  have e := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hab))
  exact ⟨e,by linarith⟩

/-- Counts sums from consecutive rays with increasing slopes. The sets on each ray
are represented by their positive first coordinates in a Cartesian product. -/
theorem adjacent_ray_sum_bound {k : ℕ} (slope : Fin (k+1) → ℝ) (hsl : StrictMono slope)
    (B : Fin (k+1) → Finset ℝ) (U V : Finset ℝ)
    (hB : ∀ i, ∀ x ∈ B i, 0 < x ∧ x ∈ U ∧ slope i*x ∈ V) :
    ∑ i : Fin k, (B i.castSucc).card * (B i.succ).card ≤ (U+U).card * (V+V).card := by
  let choices (i : Fin k) := B i.castSucc ×ˢ B i.succ
  let F (q : Σ _ : Fin k, ℝ × ℝ) : ℝ × ℝ :=
    (q.2.1 + q.2.2, slope q.1.castSucc*q.2.1 + slope q.1.succ*q.2.2)
  have wedges (q : Σ _ : Fin k, ℝ × ℝ) (hq : q ∈ univ.sigma choices) :
      0 < (F q).1 ∧ slope q.1.castSucc * (F q).1 < (F q).2 ∧
        (F q).2 < slope q.1.succ * (F q).1 := by
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_sigma.mp hq).2
    obtain ⟨hxp,_⟩ := hB _ _ hx
    obtain ⟨hyp,_⟩ := hB _ _ hy
    exact ⟨add_pos hxp hyp, ray_sum_wedge (hsl q.1.castSucc_lt_succ) hxp hyp⟩
  have sep (q r : Σ _ : Fin k, ℝ × ℝ) (hq : q ∈ univ.sigma choices) (hr : r ∈ univ.sigma choices)
      (hqr : q.1 < r.1) : F q ≠ F r := by
    intro e
    obtain ⟨hx,_,hy⟩ := wedges q hq
    have hle : q.1.succ ≤ r.1.castSucc := by exact hqr
    have hl := mul_le_mul_of_nonneg_right (hsl.monotone hle) hx.le
    rw [e] at hy hl
    exact (wedges r hr).2.1.not_ge (hy.trans_le hl).le
  have maps : Set.MapsTo F (univ.sigma choices) (((U+U) ×ˢ (V+V) : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
    intro q hq
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_sigma.mp hq).2
    obtain ⟨_,hxU,hxV⟩ := hB _ _ hx
    obtain ⟨_,hyU,hyV⟩ := hB _ _ hy
    exact mem_product.mpr ⟨add_mem_add hxU hyU,add_mem_add hxV hyV⟩
  have hinj : Set.InjOn F (univ.sigma choices) := by
    rintro ⟨i,x,y⟩ hq ⟨j,u,v⟩ hr h
    have hij : i = j := by
      rcases lt_trichotomy i j with hlt | he | hgt
      · exact False.elim (sep _ _ hq hr hlt h)
      · exact he
      · exact False.elim (sep _ _ hr hq hgt h.symm)
    subst j
    have h₀ := congrArg Prod.fst h
    have h₁ := congrArg Prod.snd h
    obtain ⟨rfl,rfl⟩ := ray_sum_unique (hsl i.castSucc_lt_succ).ne h₀ h₁
    rfl
  simpa only [card_sigma,choices,card_product] using card_le_card_of_injOn F maps hinj

/-- Consequently a Cartesian product with small coordinate sumsets contains only boundedly
many rich rays in any fixed quadrant. -/
theorem rich_ray_count_bound {k t : ℕ} (slope : Fin (k+1) → ℝ) (hsl : StrictMono slope)
    (B : Fin (k+1) → Finset ℝ) (U V : Finset ℝ)
    (hB : ∀ i, ∀ x ∈ B i, 0 < x ∧ x ∈ U ∧ slope i*x ∈ V)
    (ht : ∀ i, t ≤ (B i).card) :
    k * t^2 ≤ (U+U).card * (V+V).card := by
  calc
    _ = ∑ _i : Fin k, t*t := by simp [sq]
    _ ≤ ∑ i : Fin k, (B i.castSucc).card * (B i.succ).card :=
      sum_le_sum fun i _ => Nat.mul_le_mul (ht _) (ht _)
    _ ≤ _ := adjacent_ray_sum_bound slope hsl B U V hB

private theorem sorted_positive_rays (slopes U V : Finset ℝ) (t : ℕ) (rays : ℝ → Finset ℝ)
    (hr : ∀ s ∈ slopes, ∀ x ∈ rays s, 0 < x ∧ x ∈ U ∧ s*x ∈ V)
    (ht : ∀ s ∈ slopes, t ≤ (rays s).card) :
    slopes.card*t^2 ≤ t^2 + (U+U).card*(V+V).card := by
  cases h : slopes.card with
  | zero => simp
  | succ k =>
    let f := slopes.orderEmbOfFin h
    have H := rich_ray_count_bound f f.strictMono (fun i => rays (f i)) U V
      (fun i => hr _ (slopes.orderEmbOfFin_mem h i))
      (fun i => ht _ (slopes.orderEmbOfFin_mem h i))
    rw [Nat.succ_mul]
    omega

/-- For arbitrary lines in the whole Cartesian product, a line with at least 2t+1
sites has t sites with positive or with negative abscissa. Count both orientations.
Neither quadrant choices nor an angular ordering are hypotheses of this bound. -/
theorem cartesian_rich_lines_bound (slopes U V : Finset ℝ) (t : ℕ)
    (hrich : ∀ s ∈ slopes, 2*t+1 ≤ (U.filter (fun x => s*x ∈ V)).card) :
    slopes.card*t^2 ≤ 2*t^2 + 2*(U+U).card*(V+V).card := by
  let R := fun (s : ℝ) => U.filter (fun x => s*x ∈ V)
  let pos := fun s => (R s).filter (fun x => 0 < x)
  let neg := fun s => (R s).filter (fun x => x < 0)
  let S := slopes.filter (fun s => t ≤ (pos s).card)
  have pos_rows (s : ℝ) (_ : s ∈ S) (x : ℝ) (hx : x ∈ pos s) :
      0 < x ∧ x ∈ U ∧ s*x ∈ V := by
    simpa only [pos,R,mem_filter,and_assoc,and_left_comm,and_comm] using hx
  have hp := sorted_positive_rays S U V t pos pos_rows (fun _ hs => (mem_filter.mp hs).2)
  have neg_rich (s : ℝ) (hs : s ∈ slopes \ S) : t ≤ (neg s).card := by
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hs
    have small : (pos s).card < t := lt_of_not_ge (fun h => hn (mem_filter.mpr ⟨hs,h⟩))
    have cover : R s ⊆ (pos s ∪ neg s) ∪ {0} := by
      intro x hx
      rcases lt_trichotomy 0 x with hx' | h | hx'
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,hx'⟩))
      · exact mem_union_right _ (mem_singleton.mpr h.symm)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,hx'⟩))
    have hc := (card_le_card cover).trans (card_union_le _ _)
    rw [card_singleton] at hc
    have hpn := card_union_le (pos s) (neg s)
    have hfull : 2*t+1 ≤ (R s).card := hrich s hs
    omega
  let reflected := fun s => -(neg s)
  have hn := sorted_positive_rays (slopes \ S) (-U) (-V) t reflected (by
    intro s _ x hx
    have hx' : -x ∈ neg s := by simpa [reflected] using hx
    obtain ⟨⟨hU,hV⟩,hx₀⟩ := (show (-x ∈ U ∧ s*(-x) ∈ V) ∧ -x < 0 by
      simpa [neg,R] using hx')
    exact ⟨by linarith,by simpa using hU,by simpa using hV⟩) (by
      intro s hs
      simpa [reflected] using neg_rich s hs)
  have hsum (A : Finset ℝ) : -A + -A = -(A+A) := by rw [neg_add_rev]
  simp only [hsum,card_neg] at hn
  have hsplit : (slopes \ S).card + S.card = slopes.card := card_sdiff_add_card_eq_card (filter_subset ..)
  rw [← hsplit,add_mul,mul_assoc 2]
  omega

/-- For source coordinates measured from the lines' intersection, target projections
are affine with a common offset. An overlap on a target forces a rich line with slope
a/b, and the sumsets bound the total number of distinct such slopes. -/
theorem projected_slopes_bound {ι : Type*} (J : Finset ι) (U V : Finset ℝ)
    (a b o : ι → ℝ) (t : ℕ) (hb : ∀ j ∈ J, b j ≠ 0)
    (hits : ∀ j ∈ J, 2*t+1 ≤ ((U.image (fun x => o j+a j*x)) ∩
      (V.image (fun y => o j+b j*y))).card) :
    (J.image (fun j => a j/b j)).card*t^2 ≤ 2*t^2+2*(U+U).card*(V+V).card := by
  apply cartesian_rich_lines_bound
  intro s hs
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hs
  refine (hits j hj).trans ?_
  let T := U.filter (fun x => a j/b j*x ∈ V)
  have cover : (U.image (fun x => o j+a j*x)) ∩ (V.image (fun y => o j+b j*y)) ⊆
      T.image (fun x => o j+a j*x) := by
    intro z hz
    obtain ⟨hx,hy⟩ := mem_inter.mp hz
    obtain ⟨x,hx,e⟩ := mem_image.mp hx
    obtain ⟨y,hy,d⟩ := mem_image.mp hy
    have hxy : a j/b j*x = y := by
      field_simp [hb j hj]
      linarith
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hxy ▸ hy⟩,e⟩
  exact (card_le_card cover).trans card_image_le

/-- Nonparallel source directions make the ratio of scalar projections distinguish
target orientations. A direction is represented by either of its two nonzero vectors. -/
theorem projection_ratio_distinguishes {u v w x : ℝ × ℝ}
    (sources : u.1*v.2-u.2*v.1 ≠ 0)
    (wden : v.1*w.1 + v.2*w.2 ≠ 0) (xden : v.1*x.1 + v.2*x.2 ≠ 0)
    (hsame : (u.1*w.1+u.2*w.2)/(v.1*w.1+v.2*w.2) =
      (u.1*x.1+u.2*x.2)/(v.1*x.1+v.2*x.2)) :
    w.1*x.2-w.2*x.1 = 0 := by
  have e := (div_eq_div_iff wden xden).mp hsame
  have h : (u.1*v.2-u.2*v.1)*(w.1*x.2-w.2*x.1) = 0 := by
    linear_combination e
  exact (mul_eq_zero.mp h).resolve_left sources

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceCarrierFrames.lean` -/

/-! Actual Euclidean carrier lines supply the scalar projection assumptions. -/

namespace ErdosPinnedDistances
open _root_.Finset AffineSubspace
noncomputable section
structure CarrierFrame where
  origin : Plane
  axis : Plane
  unit : axis 0^2 + axis 1^2 = 1

namespace CarrierFrame
def site (L : CarrierFrame) (x : ℝ) := x • L.axis + L.origin
def line (L : CarrierFrame) : AffineSubspace ℝ Plane := mk' L.origin (ℝ ∙ L.axis)
def coeff (M L : CarrierFrame) := L.axis 0*M.axis 0+L.axis 1*M.axis 1
def projection (L : CarrierFrame) (x : Plane) :=
  L.axis 0*(x 0-L.origin 0)+L.axis 1*(x 1-L.origin 1)
def offset (M L : CarrierFrame) := L.projection M.origin
def parallel (M L : CarrierFrame) := M.axis 0*L.axis 1-M.axis 1*L.axis 0=0

private theorem axis_ne (L : CarrierFrame) : L.axis ≠ 0 := by
  intro e
  have h := L.unit
  simp [e] at h

theorem site_injective (L : CarrierFrame) : Function.Injective L.site := by
  intro s t e
  have eq : s • L.axis = t • L.axis := add_right_cancel e
  exact (smul_left_injective ℝ L.axis_ne) eq

theorem project_site (L M : CarrierFrame) (s : ℝ) :
    L.projection (M.site s) = M.offset L + M.coeff L*s := by
  simp [projection,offset,coeff,site,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

theorem reflected_equal_distances (L : CarrierFrame) (z : Plane) (s : ℝ) :
    dist z (L.site s) = dist z (L.site (2*L.projection z-s)) := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [EuclideanSpace.dist_sq_eq,EuclideanSpace.dist_sq_eq,Fin.sum_univ_two,Fin.sum_univ_two]
  simp only [Real.dist_eq,sq_abs,site,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  let t := 2*L.projection z-s
  change (z 0-(s*L.axis 0+L.origin 0))^2+(z 1-(s*L.axis 1+L.origin 1))^2 =
    (z 0-(t*L.axis 0+L.origin 0))^2+(z 1-(t*L.axis 1+L.origin 1))^2
  have h : t+s=2*L.projection z := by dsimp [t]; ring
  dsimp [projection] at h
  linear_combination (s^2-t^2)*L.unit + (s-t)*h

/-- Conversely, a distinct equidistant site on this carrier is the scalar reflection. -/
theorem other_coordinate_eq {L : CarrierFrame} {z : Plane} {s t : ℝ} (hne : s ≠ t)
    (he : dist z (L.site s) = dist z (L.site t)) : t = 2*L.projection z-s := by
  have eq := congrArg (fun r : ℝ => r^2) he
  simp only [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two,Real.dist_eq,sq_abs,site,PiLp.add_apply,
    PiLp.smul_apply,smul_eq_mul] at eq
  have h : (s-t)*(s+t-2*L.projection z) = 0 := by
    dsimp [projection]
    linear_combination eq-(s^2-t^2)*L.unit
  linarith only [(mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)]

theorem pair_line (L : CarrierFrame) {s t : ℝ} (hst : s ≠ t) :
    line[ℝ,L.site s,L.site t] = L.line := by
  have hm : L.site s ∈ L.line := vadd_mem_mk' L.origin
    (Submodule.smul_mem (ℝ ∙ L.axis) s (Submodule.mem_span_singleton_self _))
  apply (eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ (L.site s) (L.site t)) hm).mpr
  rw [direction_affineSpan,vectorSpan_pair_rev,line,direction_mk']
  have eq : L.site t -ᵥ L.site s = (t-s) • L.axis := by simp [site,vsub_eq_sub,sub_smul]
  rw [eq,Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hst.symm))]

theorem parallel_direction_eq {M L : CarrierFrame} (h : M.parallel L) :
    M.line.direction = L.line.direction := by
  change M.axis 0*L.axis 1-M.axis 1*L.axis 0=0 at h
  let c := M.coeff L
  have hmul : M.axis = c • L.axis := by
    ext i
    fin_cases i
    · simp only [PiLp.smul_apply,smul_eq_mul]
      dsimp [c,coeff]
      linear_combination -(M.axis 0)*L.unit + L.axis 1*h
    · simp only [PiLp.smul_apply,smul_eq_mul]
      dsimp [c,coeff]
      linear_combination -(M.axis 1)*L.unit - L.axis 0*h
  have hc : c ≠ 0 := by intro hz; exact M.axis_ne (by simpa [hz] using hmul)
  simp only [line,direction_mk']
  rw [hmul,Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc)]

theorem crossing {M L : CarrierFrame} (hn : ¬ M.parallel L) :
    ∃ v w : ℝ, M.site v = L.site w := by
  let d := M.axis 0*L.axis 1-M.axis 1*L.axis 0
  let x := L.origin 0-M.origin 0
  let y := L.origin 1-M.origin 1
  refine ⟨(x*L.axis 1-y*L.axis 0)/d,(x*M.axis 1-y*M.axis 0)/d,?_⟩
  have hd : d ≠ 0 := hn
  ext i
  fin_cases i <;> simp only [site,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] <;>
    field_simp [hd] <;> dsimp [d,x,y] <;> ring

theorem perpendicular_targets_parallel {M U V : CarrierFrame} (hu : M.coeff U = 0)
    (hv : M.coeff V = 0) : U.parallel V := by
  change U.axis 0*V.axis 1-U.axis 1*V.axis 0 = 0
  dsimp [coeff] at hu hv
  by_contra hn
  have h₀ : M.axis 0*(U.axis 0*V.axis 1-U.axis 1*V.axis 0) = 0 := by
    linear_combination V.axis 1*hu-U.axis 1*hv
  have h₁ : M.axis 1*(U.axis 0*V.axis 1-U.axis 1*V.axis 0) = 0 := by
    linear_combination U.axis 0*hv-V.axis 0*hu
  have e₀ := (mul_eq_zero.mp h₀).resolve_right hn
  have e₁ := (mul_eq_zero.mp h₁).resolve_right hn
  have h := M.unit
  rw [e₀,e₁] at h
  norm_num at h

theorem active_parallel_targets_eq {κ : Type*} {P : Finset Plane} (hP : NoFourCocircular P)
    (D : κ → CarrierFrame) (B : κ → Finset ℝ) (J : Finset κ)
    (targets : Set.InjOn (fun j => (D j).line) (J : Set κ))
    (sites : ∀ j ∈ J, ∀ b ∈ B j, (D j).site b ∈ P) {j h : κ} (hj : j ∈ J) (hh : h ∈ J)
    (dp : (D j).parallel (D h)) (z : Plane)
    (jr : (reflectedBases (B j) ((D j).projection z)).Nonempty)
    (hr : (reflectedBases (B h) ((D h).projection z)).Nonempty) : j=h := by
  have reps (i) (hi : i ∈ J) (hrich : (reflectedBases (B i) ((D i).projection z)).Nonempty) :
      ∃ b c, (D i).site b ∈ P ∧ (D i).site c ∈ P ∧ b ≠ c ∧ dist z ((D i).site b) = dist z ((D i).site c) := by
    obtain ⟨b,hb⟩ := hrich
    obtain ⟨hb,hc,he⟩ := mem_filter.mp hb
    exact ⟨b,_,sites i hi b hb,sites i hi _ hc,he.symm,(D i).reflected_equal_distances z b⟩
  obtain ⟨b,c,hb,hc,hbc,he⟩ := reps j hj jr
  obtain ⟨s,t,hs,ht,hst,hf⟩ := reps h hh hr
  have l₁ := (D j).pair_line hbc
  have l₂ := (D h).pair_line hst
  have dir := parallel_direction_eq dp
  rw [← l₁,← l₂] at dir
  apply targets hj hh
  change (D j).line = (D h).line
  rw [← l₁,← l₂]
  exact same_carrier_of_parallel_reflected hP hb hc hs ht ((D j).site_injective.ne hbc)
    ((D h).site_injective.ne hst) dir he hf

/-- No four cocircular sites force exclusivity for the nonsingular projection ratios
of two nonparallel source lines. Distinct targets are indexed by their carrier. -/
theorem exclusive_of_noFour {κ : Type*} {P : Finset Plane} (hP : NoFourCocircular P)
    {M L : CarrierFrame} (np : ¬ M.parallel L) (D : κ → CarrierFrame) (B : κ → Finset ℝ)
    (J : Finset κ) (targets : Set.InjOn (fun j => (D j).line) (J : Set κ))
    (sites : ∀ j ∈ J, ∀ b ∈ B j, (D j).site b ∈ P) {j h : κ} (hj : j ∈ J) (hh : h ∈ J)
    (jd : L.coeff (D j) ≠ 0) (hd : L.coeff (D h) ≠ 0)
    (eqr : M.coeff (D j)/L.coeff (D j) = M.coeff (D h)/L.coeff (D h)) (x : ℝ)
    (jr : (reflectedBases (B j) (M.offset (D j)+M.coeff (D j)*x)).Nonempty)
    (hr : (reflectedBases (B h) (M.offset (D h)+M.coeff (D h)*x)).Nonempty) : j=h := by
  let pair := fun (F : CarrierFrame) => (F.axis 0,F.axis 1)
  have dp : (D j).parallel (D h) := by
    apply projection_ratio_distinguishes (u := pair M) (v := pair L) (w := pair (D j)) (x := pair (D h)) np
    · simpa [pair,coeff,mul_comm] using jd
    · simpa [pair,coeff,mul_comm] using hd
    · simpa [pair,coeff,mul_comm] using eqr
  apply active_parallel_targets_eq hP D B J targets sites hj hh dp (M.site x)
  · rwa [project_site]
  · rwa [project_site]

end CarrierFrame
end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceIncidenceOverlap.lean` -/

/-! Sites on more than one large carrier, and the four possible marked labels. -/

namespace ErdosPinnedDistances
open _root_.Finset
noncomputable section
open Classical

/-- Lines determined by the sample and containing at least `r` sample points. -/
def largeCarriers (P : Finset Plane) (r : ℝ) :=
  (P.offDiag.image baseCarrier).filter fun l => r ≤ lineOccupancy P l

theorem proper_largeCarriers (P : Finset Plane) (r : ℝ) : ProperLineFamily (largeCarriers P r) :=
  fun l hl => proper_base_carriers (Subset.rfl : P.offDiag ⊆ P.offDiag) l (mem_filter.mp hl).1

/-- The size of a family of `c n^(2/3)`-rich lines is `O_c(n^(1/3))`. -/
theorem large_carrier_count (P : Finset Plane) {c : ℝ} (hc : 0 < c) (hn : 1 ≤ (P.card:ℝ))
    (hr : 80 ≤ c*(P.card:ℝ)^(2/3:ℝ)) :
    ((largeCarriers P (c*(P.card:ℝ)^(2/3:ℝ))).card:ℝ) ≤
      160^3*(1/c^3 + 1/c)*(P.card:ℝ)^(1/3:ℝ) := by
  let n : ℝ := P.card
  let r := c*n^(2/3:ℝ)
  let L := largeCarriers P r
  let k := ⌈r⌉₊
  have hrk : r ≤ k := Nat.le_ceil _
  have hk : 80 ≤ k := by exact_mod_cast (hr.trans hrk)
  have hL := rich_line_count_bound P L (proper_largeCarriers _ _) hk (by
    intro l hl; apply Nat.ceil_le.mpr; exact (mem_filter.mp hl).2)
  have hn' : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hr' : 0 < r := mul_pos hc (Real.rpow_pos_of_pos hn' _)
  have H : (L.card:ℝ) ≤ 160^3*(n^2/r^3 + n/r) := hL.trans (by gcongr)
  have h₁ : n^2/r^3 = 1/c^3 := by
    dsimp [r]; rw [mul_pow,← Real.rpow_mul_natCast hn'.le]; norm_num; field_simp
  have h₂ : n/r = (1/c)*n^(1/3:ℝ) := by
    dsimp [r]; rw [show n/(c*n^(2/3:ℝ)) = (1/c)*(n/n^(2/3:ℝ)) by ring]
    congr 1; nth_rw 1 [← Real.rpow_one n]; rw [← Real.rpow_sub hn']; norm_num
  rw [h₁,h₂] at H
  apply H.trans; have hh := Real.one_le_rpow hn (by norm_num : (0:ℝ) ≤ 1/3)
  nlinarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 1/c^3 by positivity)]

/-- For a fixed positive richness coefficient, the sites shared by large carriers
form a vanishing fraction of the entire sample. -/
theorem shared_large_carrier_sparsity {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ P : Finset Plane, N ≤ P.card →
      ((sharedCarrierSites P (largeCarriers P (c*(P.card:ℝ)^(2/3:ℝ)))).card:ℝ) ≤ ε*P.card := by
  let C := 160^3*(1/c^3+1/c)
  have hC : 0 < C := by dsimp [C]; positivity
  let B := max 1 (max (80/c) (C^2/ε))
  have hb₁ : 1 ≤ B := le_max_left ..
  have hb₂ : 80/c ≤ B := (le_max_left ..).trans (le_max_right ..)
  have hb₃ : C^2/ε ≤ B := (le_max_right ..).trans (le_max_right ..)
  obtain ⟨N,hN⟩ := exists_nat_gt (B^3)
  refine ⟨N,?_⟩; intro P hp
  let n : ℝ := P.card
  have hnN : (N:ℝ) ≤ n := by dsimp [n]; exact_mod_cast hp
  have hn : 1 ≤ n := by have := pow_le_pow_left₀ (by norm_num) hb₁ 3; norm_num at this; linarith
  have hn₀ := le_trans zero_le_one hn
  let r := n^(1/3:ℝ)
  have hr : 1 ≤ r := Real.one_le_rpow hn (by norm_num)
  have h₃ : r^3=n := by dsimp [r]; rw [← Real.rpow_mul_natCast hn₀]; norm_num
  have h₂ : r^2=n^(2/3:ℝ) := by dsimp [r]; rw [← Real.rpow_mul_natCast hn₀]; norm_num
  have hbr : B ≤ r := by
    by_contra! h; have h' := pow_lt_pow_left₀ h (zero_le_one.trans hr) (by decide : 3 ≠ 0)
    rw [h₃] at h'; linarith
  have h80 : 80 ≤ c*n^(2/3:ℝ) := by
    rw [← h₂]; have h := (div_le_iff₀ hc).mp (hb₂.trans hbr)
    nlinarith only [h,mul_le_mul_of_nonneg_left (le_self_pow₀ hr (by decide : 2 ≠ 0)) hc.le]
  let L := largeCarriers P (c*n^(2/3:ℝ))
  have hL : (L.card:ℝ) ≤ C*r := large_carrier_count P hc hn h80
  have hs : ((sharedCarrierSites P L).card:ℝ) ≤ (L.card:ℝ)^2 := by exact_mod_cast shared_carrier_sites_bound P L (proper_largeCarriers P _)
  have hεC := (div_le_iff₀ hε).mp (hb₃.trans hbr)
  change _ ≤ ε*n
  calc
    _ ≤ (C*r)^2 := hs.trans (pow_le_pow_left₀ (by positivity) hL 2)
    _ = C^2*r^2 := mul_pow ..
    _ ≤ (r*ε)*r^2 := mul_le_mul_of_nonneg_right hεC (sq_nonneg r)
    _ = _ := by rw [← h₃]; ring

/-- Number of ordered good quadruples having at least one label in `T`. -/
def quadruplesMeeting (P T : Finset Plane) : ℕ :=
  ∑ x ∈ P, ∑ a ∈ P, ∑ b ∈ P, (P.filter fun c => GoodTriple P x a b c ∧ (x ∈ T ∨ a ∈ T ∨ b ∈ T ∨ c ∈ T)).card

/-- Losing a set of `m` sites in any of the four labels costs at most `8nm`
ordered good quadruples, including the two orders of the remaining bases. -/
theorem quadruples_meeting_bound (P T : Finset Plane) : quadruplesMeeting P T ≤ 8*P.card*T.card := by
  let f (x a b c) : ℕ := if GoodTriple P x a b c then 1 else 0
  let g (z) (x a b c : Plane) := if z ∈ T then f x a b c else 0
  let mass (F : Plane → Plane → Plane → Plane → ℕ) := ∑ x ∈ P, ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, F x a b c
  have per (x a : Plane) : ∑ b ∈ P, ∑ c ∈ P, f x a b c ≤ 2 := by
    simp only [f,← card_filter]; change ∑ b ∈ P, completions P x a b ≤ 2
    rw [pin_base_multiplicity]; split <;> omega
  have count : ∑ z ∈ P, (if z ∈ T then 2 else 0 : ℕ) ≤ 2*T.card := by
    rw [← sum_filter]; simpa [mul_comm] using Nat.mul_le_mul_left 2 (card_le_card (show P.filter (· ∈ T) ⊆ T from fun _ h => (mem_filter.mp h).2))
  have base : mass (fun x a b c => g a x a b c) ≤ 2*P.card*T.card := by
    calc
      _ ≤ ∑ _x ∈ P, ∑ a ∈ P, (if a ∈ T then 2 else 0 : ℕ) := by
        apply sum_le_sum fun x _ => sum_le_sum fun a _ => ?_
        by_cases h : a∈T <;> simp [g,h,per]
      _ ≤ ∑ _x ∈ P, 2*T.card := sum_le_sum fun _ _ => count
      _ = _ := by simp; ring
  have pin : mass (fun x a b c => g x x a b c) ≤ 2*P.card*T.card := by
    calc
      _ ≤ ∑ x ∈ P, ∑ _a ∈ P, (if x ∈ T then 2 else 0 : ℕ) := by
        apply sum_le_sum fun x _ => sum_le_sum fun a _ => ?_
        by_cases h : x∈T <;> simp [g,h,per]
      _ = ∑ _a ∈ P, ∑ x ∈ P, (if x ∈ T then 2 else 0 : ℕ) := sum_comm
      _ ≤ ∑ _a ∈ P, 2*T.card := sum_le_sum fun _ _ => count
      _ = _ := by simp; ring
  have hswap₁ (z x a b c : Plane) : g z x a b c = g z x b a c := by
    have he : GoodTriple P x a b c ↔ GoodTriple P x b a c := ⟨fun h => h.swap_first,fun h => h.swap_first⟩
    simp [g,f,he]
  have hswap₂ (z x a b c : Plane) : g z x a b c = g z x a c b := by
    have he : GoodTriple P x a b c ↔ GoodTriple P x a c b := ⟨fun h => h.swap_last,fun h => h.swap_last⟩
    simp [g,f,he]
  have H₂ : mass (fun x a b c => g b x a b c) = mass (fun x a b c => g a x a b c) := by
    unfold mass; apply sum_congr rfl; intro x _; rw [sum_comm]; apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro b _; apply sum_congr rfl; intro c _; exact hswap₁ ..
  have H₃ : mass (fun x a b c => g c x a b c) = mass (fun x a b c => g b x a b c) := by
    unfold mass; apply sum_congr rfl; intro x _; apply sum_congr rfl; intro a _
    rw [sum_comm]; apply sum_congr rfl; intro b _; apply sum_congr rfl; intro c _; exact hswap₂ ..
  have step (x a b c : Plane) : (if GoodTriple P x a b c ∧ (x∈T ∨ a∈T ∨ b∈T ∨ c∈T) then 1 else 0 : ℕ) ≤
      g x x a b c + g a x a b c + g b x a b c + g c x a b c := by
    split
    · rename_i ht; obtain ⟨h,ht⟩ := ht; rcases ht with h' | h' | h' | h' <;> simp [g,f,h,h'] <;> omega
    · exact Nat.zero_le _
  calc
    _ ≤ mass (fun x a b c => g x x a b c + g a x a b c + g b x a b c + g c x a b c) := by
      simp only [quadruplesMeeting,card_filter]; exact sum_le_sum fun x _ => sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ => step x a b c
    _ = mass (fun x a b c => g x x a b c) + mass (fun x a b c => g a x a b c) + mass (fun x a b c => g b x a b c) + mass (fun x a b c => g c x a b c) := by simp [mass,sum_add_distrib]
    _ ≤ (2*P.card*T.card)+(2*P.card*T.card)+(2*P.card*T.card)+(2*P.card*T.card) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add pin base) (H₂.le.trans base)) ((H₃.trans H₂).le.trans base)
    _ = _ := by ring

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceCarrierAssignment.lean` -/

/-! Disjoint assigned site sets on the actual large carriers of Appendix C. -/

namespace ErdosPinnedDistances
open _root_.Finset AffineSubspace
noncomputable section
open Classical

namespace CarrierFrame
private theorem exists_frame_of_pair {p q : Plane} (hne : p≠q) :
    ∃ D : CarrierFrame, D.line = line[ℝ,p,q] := by
  let v := q-p
  let n := Real.sqrt (v 0^2+v 1^2)
  have hv : 0 < v 0^2 + v 1^2 := by
    by_contra! h
    have h₀ : v 0=0 := by nlinarith [sq_nonneg (v 0),sq_nonneg (v 1)]
    have h₁ : v 1=0 := by nlinarith [sq_nonneg (v 0),sq_nonneg (v 1)]
    exact hne (sub_eq_zero.mp (show v=0 by ext i; fin_cases i <;> assumption)).symm
  have hn : 0 < n := Real.sqrt_pos.mpr hv
  have hn2 : n^2 = v 0^2+v 1^2 := Real.sq_sqrt hv.le
  let D : CarrierFrame := ⟨p,n⁻¹ • v,by
    simp only [PiLp.smul_apply,smul_eq_mul]
    field_simp; linarith only [hn2]⟩
  have zero : D.site 0 = p := by simp [site,D]
  have step : D.site n = q := by simp [site,D,smul_smul,hn.ne',v]
  rw [← zero,← step]
  exact ⟨D,(D.pair_line hn.ne).symm⟩

def trivialFrame : CarrierFrame := ⟨0,WithLp.toLp 2 ![1,0],by norm_num⟩

def chart (l : AffineSubspace ℝ Plane) : CarrierFrame :=
  if h : ∃ D : CarrierFrame, D.line=l then Classical.choose h else trivialFrame

theorem chart_line {L : Finset (AffineSubspace ℝ Plane)} (hp : ProperLineFamily L)
    {l} (hl : l ∈ L) : (chart l).line = l := by
  obtain ⟨a,b,hab,eq⟩ := hp l hl
  have h : ∃ D : CarrierFrame, D.line=l := eq ▸ exists_frame_of_pair hab
  simpa [chart,h] using Classical.choose_spec h

theorem site_projection {D : CarrierFrame} {p : Plane} (hp : p ∈ D.line) :
    D.site (D.projection p) = p := by
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (mem_mk'.mp hp)
  have eq : D.site t=p := by
    change t • D.axis+D.origin=p
    rw [ht]; simp
  rw [←eq,project_site]
  have ho : D.offset D=0 := by simp [offset,projection]
  have hc : D.coeff D=1 := by simpa [coeff,sq] using D.unit
  rw [ho,hc,one_mul,zero_add]

end CarrierFrame

abbrev PlanarLine := AffineSubspace ℝ Plane

def exclusiveSites (P : Finset Plane) (L : Finset PlanarLine) (l : PlanarLine) :=
  (P.filter (fun x => x ∈ l)) \ sharedCarrierSites P L

def carrierAbscissae (P : Finset Plane) (L : Finset PlanarLine) (l : PlanarLine) :=
  (exclusiveSites P L l).image (CarrierFrame.chart l).projection

theorem exclusive_members_unique {P : Finset Plane} {L : Finset PlanarLine} {l m : PlanarLine}
    (hl : l ∈ L) (hm : m ∈ L) {x : Plane} (hx : x ∈ exclusiveSites P L l) (hy : x ∈ m) : l=m := by
  by_contra ne
  obtain ⟨hp,hs⟩ := mem_sdiff.mp hx
  obtain ⟨hP,hx⟩ := mem_filter.mp hp
  exact hs (mem_filter.mpr ⟨hP,(l,m),mem_offDiag.mpr ⟨hl,hm,ne⟩,hx,hy⟩)

theorem carrierAbscissae_card {P : Finset Plane} {L : Finset PlanarLine} (hp : ProperLineFamily L)
    {l : PlanarLine} (hl : l ∈ L) : (carrierAbscissae P L l).card = (exclusiveSites P L l).card := by
  apply card_image_of_injOn
  intro x hx y hy e
  have repr (z) (hz : z ∈ exclusiveSites P L l) : (CarrierFrame.chart l).site ((CarrierFrame.chart l).projection z) = z :=
    CarrierFrame.site_projection (by rw [CarrierFrame.chart_line hp hl]; exact (mem_filter.mp (mem_sdiff.mp hz).1).2)
  exact (repr x hx).symm.trans ((congrArg (CarrierFrame.chart l).site e).trans (repr y hy))

theorem carrierAbscissae_sites {P : Finset Plane} {L : Finset PlanarLine} (hp : ProperLineFamily L)
    {l : PlanarLine} (hl : l ∈ L) {b : ℝ} (hb : b ∈ carrierAbscissae P L l) :
    (CarrierFrame.chart l).site b ∈ P := by
  obtain ⟨p,hp',rfl⟩ := mem_image.mp hb
  have h := mem_filter.mp (mem_sdiff.mp hp').1
  rw [CarrierFrame.site_projection (by rw [CarrierFrame.chart_line hp hl]; exact h.2)]
  exact h.1

theorem exclusive_population_bound (P : Finset Plane) (L : Finset PlanarLine) {I : Finset PlanarLine}
    (hI : I ⊆ L) : ∑ l ∈ I, (exclusiveSites P L l).card ≤ P.card := by
  have dis : (I : Set PlanarLine).PairwiseDisjoint (exclusiveSites P L) := by
    intro i hi j hj hn
    exact disjoint_left.mpr fun x hx hy => hn (exclusive_members_unique (hI hi) (hI hj) hx
      (mem_filter.mp (mem_sdiff.mp hy).1).2)
  rw [← card_biUnion dis]
  exact card_le_card (fun x hx => by
    obtain ⟨_,_,hh⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp (mem_sdiff.mp hh).1).1)

def siteAssignment (P : Finset Plane) (L I : Finset PlanarLine) (x : Plane) : Option PlanarLine :=
  if h : ∃ l ∈ I, x ∈ exclusiveSites P L l then some h.choose else none

theorem assigned_iff {P : Finset Plane} {L I : Finset PlanarLine} (hI : I ⊆ L) (x : Plane) (l : PlanarLine) :
    siteAssignment P L I x = some l ↔ l ∈ I ∧ x ∈ exclusiveSites P L l := by
  unfold siteAssignment
  split
  · rename_i h
    obtain ⟨hi,hx⟩ := h.choose_spec
    simp only [Option.some.injEq]
    constructor
    · rintro rfl; exact ⟨hi,hx⟩
    · rintro ⟨hl,h'⟩
      exact exclusive_members_unique (hI hi) (hI hl) hx (mem_filter.mp (mem_sdiff.mp h').1).2
  · rename_i h
    constructor
    · intro e; cases e
    · intro hl; exact (h ⟨l,hl⟩).elim

theorem assignment_representation {P : Finset Plane} {L I : Finset PlanarLine} (hp : ProperLineFamily L)
    (hI : I ⊆ L) {x : Plane} {l : PlanarLine} (h : siteAssignment P L I x = some l) :
    l ∈ I ∧ ∃ b ∈ carrierAbscissae P L l, (CarrierFrame.chart l).site b = x := by
  obtain ⟨hl,hx⟩ := (assigned_iff hI x l).mp h
  exact ⟨hl,_,mem_image_of_mem _ hx,CarrierFrame.site_projection (by
    rw [CarrierFrame.chart_line hp (hI hl)]
    exact (mem_filter.mp (mem_sdiff.mp hx).1).2)⟩

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceCarrierRetention.lean` -/

/-! Removing shared sites and heavily populated directions from large carriers. -/

namespace ErdosPinnedDistances
open _root_.Finset AffineSubspace
noncomputable section
open Classical

theorem exclusive_population_loss {P : Finset Plane} {L : Finset PlanarLine}
    (hp : ProperLineFamily L) {l : PlanarLine} (hl : l ∈ L) :
    lineOccupancy P l ≤ (exclusiveSites P L l).card + L.card := by
  let U := P.filter fun x => x ∈ l
  let T := U ∩ sharedCarrierSites P L
  have competitor (x : Plane) (hx : x ∈ T) : ∃ m ∈ L, l≠m ∧ x ∈ m := by
    obtain ⟨_,h⟩ := mem_inter.mp hx
    obtain ⟨⟨i,j⟩,hj,hi',hj'⟩ := (mem_filter.mp h).2
    obtain ⟨hi,hj,ne⟩ := mem_offDiag.mp hj
    by_cases e : l=i
    · exact ⟨j,hj,e ▸ ne,hj'⟩
    · exact ⟨i,hi,e,hi'⟩
  let tag (x : Plane) := if hx : x ∈ T then (competitor x hx).choose else l
  have spec x (hx : x ∈ T) : tag x ∈ L ∧ l ≠ tag x ∧ x ∈ tag x := by
    simpa [tag,hx] using (competitor x hx).choose_spec
  have bound : T.card ≤ L.card := by
    apply card_le_card_of_injOn tag (fun x hx => (spec x hx).1)
    intro x hx y hy eq
    have hxl := (mem_filter.mp (mem_inter.mp hx).1).2
    have hyl := (mem_filter.mp (mem_inter.mp hy).1).2
    obtain ⟨hm,ne,hxm⟩ := spec x hx
    have hym := (spec y hy).2.2
    rw [← eq] at hym
    obtain ⟨_,_,_,el⟩ := hp l hl
    obtain ⟨_,_,_,em⟩ := hp _ hm
    rw [el] at hxl hyl; rw [em] at hxm hym
    by_contra hn
    exact ne (el.trans ((affineSpan_pair_eq_of_mem_of_mem_of_ne hxl hyl hn).symm.trans
      ((affineSpan_pair_eq_of_mem_of_mem_of_ne hxm hym hn).trans em.symm)))
  have hsum := card_sdiff_add_card_inter U (sharedCarrierSites P L)
  change (U ∩ sharedCarrierSites P L).card ≤ L.card at bound
  change U.card ≤ (U \ sharedCarrierSites P L).card + L.card
  omega

def orientationSites (P : Finset Plane) (L : Finset PlanarLine) (V : Submodule ℝ Plane) :=
  ∑ l ∈ L.filter (fun l => l.direction=V), (exclusiveSites P L l).card

def heavyDirections (P : Finset Plane) (L : Finset PlanarLine) (t : ℝ) :=
  (L.image (fun l => l.direction)).filter fun V => t < orientationSites P L V

def retainedCarriers (P : Finset Plane) (L : Finset PlanarLine) (t : ℝ) :=
  L.filter fun l => l.direction ∉ heavyDirections P L t

theorem heavy_direction_cost (P : Finset Plane) (L : Finset PlanarLine) (t : ℝ) :
    t*(heavyDirections P L t).card ≤ P.card := by
  let D := heavyDirections P L t
  have hsum : ∑ V ∈ L.image (fun l => l.direction), orientationSites P L V =
      ∑ l ∈ L, (exclusiveSites P L l).card := sum_fiberwise_of_maps_to (fun l hl => mem_image_of_mem _ hl) _
  have hle : ∑ V ∈ D, orientationSites P L V ≤ P.card :=
    (sum_le_sum_of_subset (filter_subset ..)).trans (hsum ▸ exclusive_population_bound P L Subset.rfl)
  calc
    _ = ∑ _V ∈ D, t := by simp [D,mul_comm]
    _ ≤ ∑ V ∈ D, (orientationSites P L V : ℝ) := sum_le_sum fun _ h => (mem_filter.mp h).2.le
    _ ≤ _ := by exact_mod_cast hle

theorem retained_orientation_bound {P : Finset Plane} {L : Finset PlanarLine}
    (hp : ProperLineFamily L) (t : ℝ) {i : PlanarLine} (hi : i ∈ retainedCarriers P L t) :
    (∑ j ∈ (retainedCarriers P L t).filter (fun j => (CarrierFrame.chart i).parallel (CarrierFrame.chart j)),
      ((carrierAbscissae P L j).card : ℝ)) ≤ t := by
  obtain ⟨hiL,hiV⟩ := mem_filter.mp hi
  have ht : (orientationSites P L i.direction : ℝ) ≤ t := by
    by_contra! h
    exact hiV (mem_filter.mpr ⟨mem_image_of_mem _ hiL,h⟩)
  let V := L.filter (fun l => l.direction = i.direction)
  let J := (retainedCarriers P L t).filter (fun j => (CarrierFrame.chart i).parallel (CarrierFrame.chart j))
  have incl : J ⊆ V := by
    intro j hj
    obtain ⟨hj',hp'⟩ := mem_filter.mp hj
    have hjL := (mem_filter.mp hj').1
    have eq := CarrierFrame.parallel_direction_eq hp'
    rw [CarrierFrame.chart_line hp hiL,CarrierFrame.chart_line hp hjL] at eq
    exact mem_filter.mpr ⟨hjL,eq.symm⟩
  have eq : ∑ j ∈ J, (carrierAbscissae P L j).card = ∑ j ∈ J, (exclusiveSites P L j).card :=
    sum_congr rfl fun j hj => carrierAbscissae_card hp (mem_filter.mp (incl hj)).1
  have hn : ∑ j ∈ J, (carrierAbscissae P L j).card ≤ orientationSites P L i.direction :=
    eq ▸ sum_le_sum_of_subset incl
  exact (by exact_mod_cast hn : (∑ j ∈ J, ((carrierAbscissae P L j).card : ℝ)) ≤ _).trans ht

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceCarrierWeights.lean` -/

/-! Finite weighted swapping in Appendix C of the arbitrary-collinearity proof. -/

namespace ErdosPinnedDistances
open _root_.Finset
noncomputable section
open Classical

/-- The weight used to localize a pin and a base near a point on a limiting chain. -/
def carrierWeight {E : Type*} [PseudoMetricSpace E] (a : E) (R τ : ℝ) (ψ : ℝ → ℝ)
    (x y : E) : ℝ :=
  Real.exp (-(dist x a / R)) * ψ (dist x y / (τ * R))

theorem carrierWeight_swap {E : Type*} [PseudoMetricSpace E] {a x y : E}
    {R τ : ℝ} (hR : 0 < R) (hτ : 0 < τ) {ψ : ℝ → ℝ} (hψ : ∀ t, 0 ≤ ψ t)
    (hsupp : ∀ t, 1 ≤ t → ψ t = 0) :
    carrierWeight a R τ ψ x y ≤ Real.exp τ * carrierWeight a R τ ψ y x := by
  unfold carrierWeight
  rw [dist_comm y x]
  by_cases hdist : dist x y < τ * R
  · have hsub : dist y a / R - dist x a / R ≤ τ := by
      rw [← sub_div,div_le_iff₀ hR]
      linarith [dist_triangle_left y a x]
    rw [← mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (hψ _)
  · rw [hsupp _ (by rw [le_div_iff₀ (mul_pos hτ hR)]; simpa using le_of_not_gt hdist)]
    simp

/-- A weight depending on a base only through its distance preserves label exchangeability. -/
theorem carrierWeight_radial {E : Type*} [PseudoMetricSpace E] {a x y z : E}
    {R τ : ℝ} {ψ : ℝ → ℝ} (h : dist x y = dist x z) :
    carrierWeight a R τ ψ x y = carrierWeight a R τ ψ x z := by simp [carrierWeight,h]

section
variable {ι : Type*} (P : Finset ι)

/-- Sum over the ordered site pairs, including pairs with identical coordinates. -/
def pairWeightSum (f : ι → ι → ℝ) : ℝ := ∑ x ∈ P, ∑ y ∈ P, f x y

/-- Restrict a finite pin–base weight to an event. -/
def onPairEvent (e : ι → ι → Prop) (f : ι → ι → ℝ) (x y : ι) : ℝ :=
  if e x y then f x y else 0

private theorem pair_mono {f g : ι → ι → ℝ} (h : ∀ x ∈ P, ∀ y ∈ P, f x y ≤ g x y) :
    pairWeightSum P f ≤ pairWeightSum P g :=
  sum_le_sum fun x hx => sum_le_sum fun y hy => h x hx y hy

private theorem pair_add (f g : ι → ι → ℝ) :
    pairWeightSum P (fun x y => f x y + g x y) = pairWeightSum P f + pairWeightSum P g := by
  simp [pairWeightSum,sum_add_distrib]

private theorem pair_mul (c : ℝ) (f : ι → ι → ℝ) :
    pairWeightSum P (fun x y => c * f x y) = c * pairWeightSum P f := by
  simp [pairWeightSum,mul_sum]

private theorem pair_swap (f : ι → ι → ℝ) :
    pairWeightSum P (fun x y => f y x) = pairWeightSum P f := sum_comm

private theorem event_swap {w : ι → ι → ℝ} {L : ℝ} (hw : ∀ x ∈ P, ∀ y ∈ P, w x y ≤ L*w y x)
    (e : ι → ι → Prop) :
    pairWeightSum P (onPairEvent e w) ≤ L*pairWeightSum P (onPairEvent (fun x y => e y x) w) := by
  rw [← pair_swap P (onPairEvent (fun x y => e y x) w), ← pair_mul]
  exact pair_mono P fun x hx y hy => by
    by_cases h : e x y <;> simp [onPairEvent,h,hw x hx y hy]

private theorem event_restore {w g : ι → ι → ℝ} (hgw : ∀ x ∈ P, ∀ y ∈ P, g x y ≤ w x y)
    (e : ι → ι → Prop) :
    pairWeightSum P (onPairEvent e w) ≤
      pairWeightSum P (onPairEvent e g) + pairWeightSum P (fun x y => w x y - g x y) := by
  rw [← pair_add]
  exact pair_mono P fun x hx y hy => by
    by_cases h : e x y <;> simp [onPairEvent,h,hgw x hx y hy]

/-- With a one-percent error in both the marked-label estimate and the independent-pair
approximation, at least one twentieth of the total weight has a marked target no larger
than A times its source. The two marking hypotheses are the exchangeability bounds for
three labels when at least two labels are marked off the exceptional event. -/
theorem comparable_marked_weight {w g m : ι → ι → ℝ} {e : ℝ} {J : Set ι}
    (size : ι → ℕ) (A : ℕ) (hA : 1 ≤ A)
    (hm : ∀ x ∈ P, ∀ y ∈ P, 0 ≤ m x y)
    (hmg : ∀ x ∈ P, ∀ y ∈ P, m x y ≤ g x y)
    (hgw : ∀ x ∈ P, ∀ y ∈ P, g x y ≤ w x y)
    (hsupp : ∀ x ∈ P, ∀ y ∈ P, y ∉ J → m x y = 0)
    (hswap : ∀ x ∈ P, ∀ y ∈ P, w x y ≤ (51/50 : ℝ)*w y x)
    (herr : 100*e ≤ pairWeightSum P g)
    (hmissing : 100*pairWeightSum P (fun x y => w x y - g x y) ≤ pairWeightSum P g)
    (hmark : 2*(pairWeightSum P g - e) ≤ 3*pairWeightSum P m)
    (hpinmark : 2*(pairWeightSum P (onPairEvent (fun x _ => x ∈ J) g) - e) ≤
      3*pairWeightSum P (onPairEvent (fun x _ => x ∈ J) m)) :
    pairWeightSum P g ≤ 20*pairWeightSum P
      (onPairEvent (fun x y => x ∈ J ∧ size y ≤ A*size x) m) := by
  let large := fun x y => x ∈ J ∧ y ∈ J ∧ A*size x < size y
  let rev := fun x y => large y x
  have hmw x hx y hy : m x y ≤ w x y := (hmg x hx y hy).trans (hgw x hx y hy)
  have hw x hx y hy : 0 ≤ w x y := (hm x hx y hy).trans (hmw x hx y hy)
  have hr := event_restore P hgw (fun x _ => x ∈ J)
  have htarget := event_swap P hswap (fun _ y => y ∈ J)
  have htm : pairWeightSum P m ≤ pairWeightSum P (onPairEvent (fun _ y => y ∈ J) w) := by
    apply pair_mono
    intro x hx y hy
    by_cases h : y ∈ J
    · simpa [onPairEvent,h] using hmw x hx y hy
    · simp [onPairEvent,h,hsupp x hx y hy h]
  have hrev : pairWeightSum P (onPairEvent large w) ≤ (51/50 : ℝ)*pairWeightSum P (onPairEvent rev w) :=
    event_swap P hswap large
  have hsplit : pairWeightSum P (onPairEvent large w) + pairWeightSum P (onPairEvent rev w) ≤
      pairWeightSum P (onPairEvent (fun x _ => x ∈ J) w) := by
    rw [← pair_add]
    apply pair_mono
    intro x hx y hy
    have hax : size x ≤ A * size x := Nat.le_mul_of_pos_left _ hA
    have hay : size y ≤ A * size y := Nat.le_mul_of_pos_left _ hA
    by_cases hl : large x y
    · have hjx : x ∈ J := hl.1
      have hxy := hl.2.2
      have hn : ¬rev x y := fun h => by
        have hyx := h.2.2
        omega
      simp [onPairEvent,hl,hn,hjx]
    · by_cases ht : rev x y
      · have hjx : x ∈ J := ht.2.1
        simp [onPairEvent,hl,ht,hjx]
      · by_cases hjx : x ∈ J <;> simp [onPairEvent,hl,ht,hjx,hw x hx y hy]
  have hsmall : pairWeightSum P (onPairEvent (fun x _ => x ∈ J) m) ≤
      pairWeightSum P (onPairEvent (fun x y => x ∈ J ∧ size y ≤ A*size x) m) +
      pairWeightSum P (onPairEvent large w) := by
    rw [← pair_add]
    apply pair_mono
    intro x hx y hy
    by_cases hjx : x ∈ J
    · by_cases hle : size y ≤ A*size x
      · simp [large,onPairEvent,hjx,hle,not_lt_of_ge hle]
      · by_cases hjy : y ∈ J
        · simpa [large,onPairEvent,hjx,hle,hjy,lt_of_not_ge hle] using hmw x hx y hy
        · simp [large,onPairEvent,hjx,hle,hjy,hsupp x hx y hy hjy]
    · simp [large,onPairEvent,hjx]
  have hg : 0 ≤ pairWeightSum P g :=
    sum_nonneg fun x hx => sum_nonneg fun y hy => (hm x hx y hy).trans (hmg x hx y hy)
  linarith only [hg,hr,htarget,htm,hrev,hsplit,hsmall,herr,hmissing,hmark,hpinmark]

end
end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceCarrierMarks.lean` -/

/-! Marked-base and clipping estimates for the actual radius fibres in Appendix C. -/

namespace ErdosPinnedDistances
open _root_.Finset
noncomputable section
open Classical

/-- A label is marked exactly when it shares an assigned carrier with another
distinct label of the same circle. Unassigned labels use none. -/
def markedBases {ι : Type*} (assign : Plane → Option ι) (F : Finset Plane) :=
  F.filter (fun y => ∃ j, assign y = some j ∧ ∃ z ∈ F, z ≠ y ∧ assign z = some j)

theorem two_marked_of_one {ι : Type*} (assign : Plane → Option ι) (F : Finset Plane)
    (h : (markedBases assign F).Nonempty) : 2 ≤ (markedBases assign F).card := by
  obtain ⟨y,hy⟩ := h
  obtain ⟨hyF,j,hj,z,hzF,hzy,hzj⟩ := mem_filter.mp hy
  apply Finset.one_lt_card.mpr
  exact ⟨y,hy,z,mem_filter.mpr ⟨hzF,j,hzj,y,hyF,hzy.symm,hj⟩,hzy.symm⟩

/-- Weight of the selected bases of good fibres. The choice depends on the complete
fibre, so all three bases on a given circle receive the same radial weight. -/
def selectedBaseWeight (P : Finset Plane) (v : Plane → ℝ → ℝ) (sel : Finset Plane → Finset Plane)
    (x y : Plane) : ℝ :=
  let F := fiber P x (dist x y)
  if F.card=3 ∧ y ∈ sel F then v x (dist x y) else 0

private theorem selected_sum (P : Finset Plane) (x : Plane) (v : Plane → ℝ → ℝ)
    (sel : Finset Plane → Finset Plane) (hsel : ∀ F, sel F ⊆ F) :
    ∑ y ∈ P, selectedBaseWeight P v sel x y = ∑ r ∈ radii P x,
      if (fiber P x r).card=3 then ((sel (fiber P x r)).card : ℝ)*v x r else 0 := by
  let f := selectedBaseWeight P v sel x
  have hz : f x = 0 := by
    have he : x ∉ sel (fiber P x (dist x x)) := fun h => notMem_erase _ _ (mem_filter.mp (hsel _ h)).1
    simp only [f,selectedBaseWeight,he,and_false,ite_false]
  change (∑ y ∈ P, f y) = _
  rw [← sum_erase P hz, ← sum_fiberwise_of_maps_to (g := dist x) (t := radii P x)
    (fun y (hy : y ∈ P.erase x) => mem_image_of_mem (dist x) hy) f]
  apply sum_congr rfl
  intro r _
  let F := fiber P x r
  change (∑ y ∈ F, f y) = if F.card=3 then ((sel F).card : ℝ)*v x r else 0
  have val y (hy : y ∈ F) : f y = if F.card=3 ∧ y ∈ sel F then v x r else 0 := by
    simp only [f,selectedBaseWeight,(mem_filter.mp hy).2,F]
  rw [sum_congr rfl val]
  by_cases good : F.card=3
  · have filt : F.filter (fun y => y ∈ sel F) = sel F := by
      ext
      exact mem_filter.trans (and_iff_right_of_imp (fun h => hsel F h))
    simp only [good,true_and,ite_true,← sum_filter,filt,sum_const,nsmul_eq_mul]
  · simp [good]

def unmarkedFiber {ι : Type*} (assign : Plane → Option ι) (F : Finset Plane) :=
  if (markedBases assign F).Nonempty then ∅ else F

/-- Per pin, weighted good base mass is dominated by 3/2 times the marked mass
plus the mass of good circles on which no base is marked. -/
theorem marked_pin_mass {ι : Type*} (P : Finset Plane) (v : Plane → ℝ → ℝ) (hv : ∀ x r, 0 ≤ v x r)
    (assign : Plane → Option ι) (x : Plane) :
    2*(∑ y ∈ P, selectedBaseWeight P v id x y) ≤
      3*(∑ y ∈ P, selectedBaseWeight P v (markedBases assign) x y) +
      2*(∑ y ∈ P, selectedBaseWeight P v (unmarkedFiber assign) x y) := by
  have hmark (F : Finset Plane) : markedBases assign F ⊆ F := filter_subset ..
  have hbad (F : Finset Plane) : unmarkedFiber assign F ⊆ F := by unfold unmarkedFiber; split <;> simp
  rw [selected_sum P x v id (fun _ => Subset.rfl),selected_sum P x v _ hmark,
    selected_sum P x v _ hbad,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro r _
  let F := fiber P x r
  by_cases hf : F.card=3
  · by_cases hm : (markedBases assign F).Nonempty
    · have h := two_marked_of_one assign F hm
      have h' : (2 : ℝ) ≤ (markedBases assign F).card := by exact_mod_cast h
      change 2*(if F.card=3 then ((id F).card : ℝ)*v x r else 0) ≤ _
      change _ ≤ 3*(if F.card=3 then ((markedBases assign F).card : ℝ)*v x r else 0)+
        2*(if F.card=3 then ((unmarkedFiber assign F).card : ℝ)*v x r else 0)
      simp only [hf,unmarkedFiber,hm,ite_true,id_eq,card_empty,Nat.cast_zero,Nat.cast_ofNat,zero_mul,mul_zero,add_zero]
      nlinarith only [mul_le_mul_of_nonneg_right h' (hv x r)]
    · have he := not_nonempty_iff_eq_empty.mp hm
      change 2*(if F.card=3 then ((id F).card : ℝ)*v x r else 0) ≤
        3*(if F.card=3 then ((markedBases assign F).card : ℝ)*v x r else 0)+
        2*(if F.card=3 then ((unmarkedFiber assign F).card : ℝ)*v x r else 0)
      simp [hf,unmarkedFiber,he]
  · change 2*(if F.card=3 then ((id F).card : ℝ)*v x r else 0) ≤
      3*(if F.card=3 then ((markedBases assign F).card : ℝ)*v x r else 0)+
      2*(if F.card=3 then ((unmarkedFiber assign F).card : ℝ)*v x r else 0)
    simp [hf]

/-- The mass removed by restricting an independent pin–base pair to a good circle
is bounded by the exceptional ordered pairs plus the diagonal. -/
theorem clipped_good_weight_error (P : Finset Plane) (v : Plane → ℝ → ℝ)
    (hv : ∀ x r, v x r ≤ 1) :
    pairWeightSum P (fun x y => v x (dist x y)-selectedBaseWeight P v id x y) ≤
      P.card + exceptionalPairs P := by
  let w := fun x y => v x (dist x y)-selectedBaseWeight P v id x y
  have row (x) (hx : x ∈ P) : ∑ y ∈ P, w x y ≤
      (∑ y ∈ P.erase x, if (fiber P x (dist x y)).card=3 then (0:ℝ) else 1)+1 := by
    rw [← sum_erase_add P (w x) hx]
    apply add_le_add
    · apply sum_le_sum
      intro y hy
      have hm : y ∈ fiber P x (dist x y) := mem_filter.mpr ⟨hy,rfl⟩
      by_cases h : (fiber P x (dist x y)).card=3 <;> simp [w,selectedBaseWeight,h,hm,hv]
    · have hm : x ∉ fiber P x (dist x x) := fun h => notMem_erase _ _ (mem_filter.mp h).1
      simp only [w,selectedBaseWeight,id_eq,hm,and_false,ite_false,sub_zero]
      exact hv _ _
  have h := sum_le_sum row
  simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,pairWeightSum,w,exceptionalPairs,add_comm] using h

/-- The weighted marked-carrier conclusion on the actual good triples. The two
errors are the weight of circles without a marked side, and the exceptional-pair
count (including the diagonal). No exchangeability inequalities are hypotheses. -/
theorem comparable_good_marked_mass {ι : Type*} (P : Finset Plane) (assign : Plane → Option ι)
    (size : Plane → ℕ) (A : ℕ) (hA : 1 ≤ A) (v : Plane → ℝ → ℝ)
    (hv : ∀ x r, 0 ≤ v x r) (hcap : ∀ x r, v x r ≤ 1)
    (hswap : ∀ x ∈ P, ∀ y ∈ P, v x (dist x y) ≤ (51/50 : ℝ)*v y (dist y x))
    (hbad : 100*pairWeightSum P (selectedBaseWeight P v (unmarkedFiber assign)) ≤
      pairWeightSum P (selectedBaseWeight P v id))
    (hclip : 100*(P.card+exceptionalPairs P) ≤ pairWeightSum P (selectedBaseWeight P v id)) :
    pairWeightSum P (selectedBaseWeight P v id) ≤ 20*pairWeightSum P
      (onPairEvent (fun x y => (∃ j, assign x = some j) ∧ size y ≤ A*size x)
        (selectedBaseWeight P v (markedBases assign))) := by
  let J := {x | ∃ j, assign x = some j}
  let g := selectedBaseWeight P v id
  let m := selectedBaseWeight P v (markedBases assign)
  let b := selectedBaseWeight P v (unmarkedFiber assign)
  let w := fun x y => v x (dist x y)
  have nonneg (sel) (x y) : 0 ≤ selectedBaseWeight P v sel x y := by
    dsimp only [selectedBaseWeight]; split <;> simp [hv]
  have mg x y : m x y ≤ g x y := by
    dsimp only [m,g,selectedBaseWeight,id_eq]
    split
    · rename_i h
      simp [h.1,(mem_filter.mp h.2).1]
    · split <;> simp [hv]
  have mjs x y (h : y ∉ J) : m x y = 0 := by
    dsimp only [m,selectedBaseWeight]
    split
    · rename_i h'
      obtain ⟨_,j,hj,_⟩ := mem_filter.mp h'.2
      exact False.elim (h ⟨j,hj⟩)
    · rfl
  have per := marked_pin_mass P v hv assign
  have all : 2*(pairWeightSum P g - pairWeightSum P b) ≤ 3*pairWeightSum P m := by
    have h := sum_le_sum (fun x (_ : x ∈ P) => per x)
    simp only [sum_add_distrib,← mul_sum] at h
    change 2*((∑ x ∈ P, ∑ y ∈ P, g x y) - ∑ x ∈ P, ∑ y ∈ P, b x y) ≤ 3*∑ x ∈ P, ∑ y ∈ P, m x y
    linarith only [h]
  have masked (x) : 2*(∑ y ∈ P, onPairEvent (fun x _ => x ∈ J) g x y) ≤
      3*(∑ y ∈ P, onPairEvent (fun x _ => x ∈ J) m x y)+2*∑ y ∈ P, b x y := by
    by_cases hx : x ∈ J
    · simpa only [onPairEvent,hx,ite_true] using per x
    · have hb : 0 ≤ ∑ y ∈ P, b x y := sum_nonneg fun y _ => nonneg _ x y
      simp [onPairEvent,hx,hb]
  have gw x y : g x y ≤ w x y := by
    dsimp only [g,selectedBaseWeight,w]; split <;> simp [hv]
  have e := clipped_good_weight_error P v hcap
  apply comparable_marked_weight P (w := w) (g := g) (m := m) (e := pairWeightSum P b)
    (J := J) size A hA (fun x _ y _ => nonneg _ x y) (fun x _ y _ => mg x y)
    (fun x _ y _ => gw x y) (fun x _ y _ => mjs x y) hswap hbad
    ((mul_le_mul_of_nonneg_left e (by norm_num)).trans hclip) all
  have h := sum_le_sum (fun x (_ : x ∈ P) => masked x)
  simp only [sum_add_distrib,← mul_sum] at h
  unfold pairWeightSum
  linarith only [h]

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceCarrierFlags.lean` -/

/-! The clopen mark flag survives weak limits and transfers the weighted limiting
event back to the finite mass of entirely unmarked good fibres. -/

namespace ErdosPinnedDistances
open _root_.MeasureTheory _root_.Filter _root_.Finset _root_.Set
noncomputable section
open Classical

private theorem first_base_sum (P : Finset Plane) (f : Plane → Plane → ℝ) :
    ∑ q ∈ goodSamples P, f q.1 q.2.1 = 2*∑ x ∈ P, ∑ a ∈ P,
      (if a ∈ P.erase x ∧ (fiber P x (dist x a)).card=3 then f x a else 0) := by
  unfold goodSamples
  rw [sum_filter]
  simp only [sum_product,mul_sum]
  apply sum_congr rfl fun x _ => sum_congr rfl fun a _ => ?_
  have inner b : (∑ c ∈ P, if GoodTriple P x a b c then f x a else 0) =
      (completions P x a b : ℝ)*f x a := by rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl
  simp_rw [inner]
  rw [← sum_mul,← Nat.cast_sum,pin_base_multiplicity]
  split <;> simp_all

theorem weighted_good_samples_eq (P : Finset Plane) (v : Plane → ℝ → ℝ) :
    ∑ q ∈ goodSamples P, v q.1 (dist q.1 q.2.1) =
      2*pairWeightSum P (selectedBaseWeight P v id) := by
  rw [first_base_sum P (fun x y => v x (dist x y))]
  congr 1
  apply sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp [selectedBaseWeight,fiber,and_comm]

theorem weighted_unmarked_samples_eq {ι : Type*} (P : Finset Plane) (v : Plane → ℝ → ℝ)
    (assign : Plane → Option ι) :
    ∑ q ∈ goodSamples P, (if ¬(markedBases assign (fiber P q.1 (dist q.1 q.2.1))).Nonempty
      then v q.1 (dist q.1 q.2.1) else 0) =
      2*pairWeightSum P (selectedBaseWeight P v (unmarkedFiber assign)) := by
  rw [first_base_sum P (fun x y => if ¬(markedBases assign (fiber P x (dist x y))).Nonempty
    then v x (dist x y) else 0)]
  congr 1
  apply sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hm : (markedBases assign (fiber P x (dist x y))).Nonempty
  · simp [selectedBaseWeight,unmarkedFiber,hm]
  · simp only [selectedBaseWeight,unmarkedFiber,hm,ite_false,not_false_eq_true,ite_true]
    simp [fiber,and_comm]

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceIncidenceCoincidences.lean` -/

/-! Finite small- and intermediate-carrier estimates for the coincident-base argument
in Appendix C. -/

namespace ErdosPinnedDistances
open _root_.Finset
noncomputable section
open Classical

def intermediatePairs (P : Finset Plane) (k t : ℕ) := P.offDiag.filter fun ab =>
  k ≤ lineOccupancy P (baseCarrier ab) ∧ lineOccupancy P (baseCarrier ab) < t

def collisionPairs (P : Finset Plane) (K : ℕ) (R : ℝ) := P.offDiag.filter fun ab =>
  K ≤ lineOccupancy P (baseAxis ab) ∧ (lineOccupancy P (baseCarrier ab):ℝ) < R

private theorem sideCount_mono {P Y : Finset Plane} {D U : Finset (Plane × Plane)} (h : D ⊆ U) :
    sideCount P Y D ≤ sideCount P Y U := sum_le_sum_of_subset_of_nonneg h (by intros; positivity)

/-- Endpoint form for the interval of bands. The inverse cube root of its lower
cutoff and the upper cutoff give the two terms of the estimate. -/
theorem intermediate_carrier_bound {P S : Finset Plane} (hP : NoFourCocircular P) (hSP : S ⊆ P)
    (Y : Finset Plane) (u : ℕ) (hu : 8 ≤ u) (d : ℕ) :
    sideCount P Y (intermediatePairs S (u^3) ((u*2^d)^3)) ≤ 40000000000*
      (bandLowTerm Y.card S.card/u + bandHighTerm Y.card S.card*((u*2^d:ℕ):ℝ)^3) := by
  let A := bandLowTerm Y.card S.card
  let B := bandHighTerm Y.card S.card
  have hA : 0 ≤ A := by dsimp [A,bandLowTerm]; positivity
  have hB : 0 ≤ B := by dsimp [B,bandHighTerm]; positivity
  have aux (i : ℕ) : sideCount P Y (intermediatePairs S (u^3) ((u*2^i)^3)) ≤
      40000000000*(A*(1/(u:ℝ)-1/((u*2^i:ℕ):ℝ))+B*((u*2^i:ℕ):ℝ)^3) := by
    induction i with
    | zero =>
      have he : intermediatePairs S (u^3) (u^3) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr; intro ab h; exact (mem_filter.mp h).2.2.not_ge (mem_filter.mp h).2.1
      simp only [pow_zero,mul_one,he,sideCount,sum_empty,sub_self,mul_zero,zero_add]; positivity
    | succ i ih =>
      let v := u*2^i
      have huv : u ≤ v := Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)
      have hv := hu.trans huv
      have h₁ : u^3 ≤ v^3 := Nat.pow_le_pow_left huv _
      have e : u*2^(i+1) = 2*v := by dsimp [v]; rw [pow_succ]; ring
      have he : intermediatePairs S (u^3) ((u*2^(i+1))^3) = intermediatePairs S (u^3) (v^3) ∪ carrierBand S (v^3) := by
        rw [e,show (2*v)^3 = 8*v^3 by ring]; ext ab; simp only [intermediatePairs,carrierBand,mem_union,mem_filter]
        by_cases h : ab ∈ S.offDiag <;> simp [h]; omega
      have hd : Disjoint (intermediatePairs S (u^3) (v^3)) (carrierBand S (v^3)) := by
        apply disjoint_left.mpr; intro ab ha hb; exact (mem_filter.mp ha).2.2.not_ge (mem_filter.mp hb).2.1
      have hb := carrier_band_decay_bound hP hSP Y hv
      change sideCount P Y (carrierBand S (v^3)) ≤ 20000000000*(A/v+B*(v:ℝ)^3) at hb
      change sideCount P Y (intermediatePairs S (u^3) (v^3)) ≤ 40000000000*(A*(1/(u:ℝ)-1/(v:ℝ))+B*(v:ℝ)^3) at ih
      rw [he,e]; push_cast; unfold sideCount at ih hb ⊢; rw [sum_union hd]
      rw [show 1/(2*(v:ℝ)) = (1/(v:ℝ))/2 by ring]
      simp only [div_eq_mul_inv] at ih hb ⊢
      nlinarith only [ih,hb,mul_nonneg hB (pow_nonneg (Nat.cast_nonneg v) 3)]
  have h := aux d
  have ha : A*(1/(u:ℝ)-1/((u*2^d:ℕ):ℝ)) ≤ A/u := by
    rw [mul_sub]; calc
      _ ≤ A*(1/(u:ℝ)) := sub_le_self _ (by positivity)
      _ = _ := by ring
  linarith only [h,ha]

/-- The finite collision bound, including the axes of low carrier occupancy, before
choosing the three cutoffs in their prescribed order. -/
theorem collision_carrier_bound (P : Finset Plane) (hP : NoFourCocircular P) {K u : ℕ}
    (hK : 80 ≤ K) (hu : 8 ≤ u) (d : ℕ) {R : ℝ} (hR : R ≤ ((u*2^d:ℕ):ℝ)^3) :
    sideCount P P (collisionPairs P K R) ≤ (u:ℝ)^3*(160^3*((P.card:ℝ)^2/(K:ℝ)^2 + P.card)) +
      40000000000*(bandLowTerm P.card P.card/u + bandHighTerm P.card P.card*((u*2^d:ℕ):ℝ)^3) := by
  let D := collisionPairs P K R
  let D₁ := D.filter fun ab => lineOccupancy P (baseCarrier ab) < u^3
  let D₂ := D.filter fun ab => ¬ lineOccupancy P (baseCarrier ab) < u^3
  have Dsub : D ⊆ P.offDiag := filter_subset ..
  have D₁sub : D₁ ⊆ P.offDiag := (filter_subset ..).trans Dsub
  have HD₁ := small_carrier_incidence_bound hP (Subset.rfl : P ⊆ P) P D₁sub (t := u^3)
    (fun ab h => (mem_filter.mp h).2.le)
  let L := D₁.image baseAxis
  have HR := rich_line_incidence_bound P L (proper_base_axes D₁sub) hK (by
    intro l hl; obtain ⟨ab,ha,rfl⟩ := mem_image.mp hl; exact (mem_filter.mp (mem_filter.mp ha).1).2.1)
  have H₁ : sideCount P P D₁ ≤ (u:ℝ)^3*∑ l ∈ L, (lineOccupancy P l:ℝ) := by unfold sideCount; exact_mod_cast HD₁
  have hs : D₂ ⊆ intermediatePairs P (u^3) ((u*2^d)^3) := by
    intro ab ha; obtain ⟨hD,hn⟩ := mem_filter.mp ha
    have h := (mem_filter.mp hD).2.2.trans_le hR
    exact mem_filter.mpr ⟨Dsub hD,le_of_not_gt hn,by exact_mod_cast h⟩
  have H₂ := (sideCount_mono (P := P) (Y := P) hs).trans (intermediate_carrier_bound hP (Subset.rfl : P ⊆ P) P u hu d)
  have split : sideCount P P D₁ + sideCount P P D₂ = sideCount P P D := sum_filter_add_sum_filter_not _ _ _
  exact split ▸ add_le_add (H₁.trans (mul_le_mul_of_nonneg_left HR (by positivity))) H₂

private theorem upper_cutoff {u : ℕ} (hu : 0 < u) {R : ℝ} (hR : (u:ℝ)^3 ≤ R) :
    ∃ d : ℕ, R ≤ ((u*2^d:ℕ):ℝ)^3 ∧ ((u*2^d:ℕ):ℝ)^3 ≤ 8*R := by
  have hu' : 0 < (u:ℝ)^3 := by positivity
  obtain ⟨i,hi,hi'⟩ := exists_nat_pow_near ((one_le_div hu').mpr hR) (by norm_num : (1:ℝ)<8)
  have h₁ := (le_div_iff₀ hu').mp hi
  have h₂ := (div_lt_iff₀ hu').mp hi'
  refine ⟨i+1,?_⟩
  have hpow : ((u*2^(i+1):ℕ):ℝ)^3 = (8:ℝ)^(i+1)*(u:ℝ)^3 := by
    push_cast; rw [mul_pow,← pow_mul,Nat.mul_comm (i+1) 3,pow_mul]; norm_num; ring
  rw [hpow]; refine ⟨h₂.le,?_⟩; rw [pow_succ]; linarith only [h₁]

/-- The carrier bound with an arbitrary real upper cutoff. It specializes to
`O(n²(B/K²+B^(-1/3)+c)+nB)` with `B=u³` and `R=c n^(2/3)`. -/
theorem collision_real_cutoff_bound (P : Finset Plane) (hP : NoFourCocircular P) {K u : ℕ}
    (hK : 80 ≤ K) (hu : 8 ≤ u) {R : ℝ} (hR : 0 ≤ R) :
    sideCount P P (collisionPairs P K R) ≤ (u:ℝ)^3*(160^3*((P.card:ℝ)^2/(K:ℝ)^2 + P.card)) +
      40000000000*(bandLowTerm P.card P.card/u + bandHighTerm P.card P.card*(8*R)) := by
  have hB : 0 ≤ bandHighTerm P.card P.card := by unfold bandHighTerm; positivity
  rcases le_total ((u:ℝ)^3) R with hl | hh
  · obtain ⟨d,hlo,hhi⟩ := upper_cutoff (show 0 < u by omega) hl
    apply (collision_carrier_bound P hP hK hu d hlo).trans; gcongr
  · let D := collisionPairs P K R
    have hD : D ⊆ P.offDiag := filter_subset ..
    have hT (ab) (ha : ab ∈ D) : lineOccupancy P (baseCarrier ab) ≤ u^3 := by
      exact_mod_cast ((mem_filter.mp ha).2.2.le.trans hh)
    have h₁ := small_carrier_incidence_bound hP (Subset.rfl : P ⊆ P) P hD hT
    have h₂ := rich_line_incidence_bound P (D.image baseAxis) (proper_base_axes hD) hK
      (by intro l hl; obtain ⟨ab,ha,rfl⟩ := mem_image.mp hl; exact (mem_filter.mp ha).2.1)
    have hh₁ : sideCount P P D ≤ (u:ℝ)^3*∑ l ∈ D.image baseAxis, (lineOccupancy P l:ℝ) := by unfold sideCount; exact_mod_cast h₁
    apply (hh₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))).trans
    exact le_add_of_nonneg_right (by unfold bandLowTerm; positivity)

/-- For any specified error, all sufficiently rich axes on carriers smaller than
`c n^(2/3)` together support at most that fraction of the ordered base-pair mass.
The choices of `K`, `c`, and `N` are independent of the planar point set. -/
theorem small_carrier_rich_axis_sparsity {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, 80 ≤ K ∧ ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ P : Finset Plane, N ≤ P.card → NoFourCocircular P →
      sideCount P P (collisionPairs P K (c*(P.card:ℝ)^(2/3:ℝ))) ≤ ε*(P.card:ℝ)^2 := by
  let M : ℝ := 40000000000
  let θ := ε/4
  have hM : 0 < M := by norm_num [M]
  have hθ : 0 < θ := by dsimp [θ]; positivity
  obtain ⟨u₀,hu₀⟩ := exists_nat_gt (2*M/θ)
  let u := max 8 u₀
  have hu : 8 ≤ u := le_max_left ..
  have hu₁ : (u₀:ℝ) ≤ u := by exact_mod_cast (le_max_right 8 u₀)
  have hu' : 0 < (u:ℝ) := by exact_mod_cast (show 0 < u by omega)
  have hcoef : 2*M/(u:ℝ) ≤ θ := (div_le_iff₀ hu').mpr <| by
    have h := (div_lt_iff₀ hθ).mp (hu₀.trans_le hu₁); linarith
  let H := 160^3*(u:ℝ)^3
  obtain ⟨k₀,hk₀⟩ := exists_nat_gt (H/θ)
  let K := max 80 k₀
  have hK : 80 ≤ K := le_max_left ..
  have hk' : (k₀:ℝ) ≤ K := by exact_mod_cast (le_max_right 80 k₀)
  have hk₁ : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hkpos : (0:ℝ) < K := lt_of_lt_of_le zero_lt_one hk₁
  have hH : H ≤ θ*K := by
    have hh := (div_lt_iff₀ hθ).mp (hk₀.trans_le hk'); linarith
  let c := θ/(24*M)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨K,hK,c,hc,K,?_⟩
  intro P hN hP
  let n : ℝ := P.card
  have hnK : (K:ℝ) ≤ n := by dsimp [n]; exact_mod_cast hN
  have hn₁ : 1 ≤ n := hk₁.trans hnK
  have hn : 0 ≤ n := zero_le_one.trans hn₁
  have hn₂ : n^(2:ℝ) = n^2 := by norm_num
  have hA : bandLowTerm n n = 2*n^2 := by
    unfold bandLowTerm; rw [← Real.rpow_add_of_nonneg hn (by norm_num) (by norm_num)]; norm_num; ring
  have hB : bandHighTerm n n ≤ 3*n^(4/3:ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num : (1:ℝ) ≤ 4/3)
    rw [Real.rpow_one] at h
    unfold bandHighTerm; rw [← Real.rpow_add_of_nonneg hn (by norm_num) (by norm_num)]
    norm_num; linarith
  have h₁ : (u:ℝ)^3*(160^3*(n^2/(K:ℝ)^2+n)) ≤ 2*θ*n^2 := by
    have Hk : H ≤ θ*(K:ℝ)^2 := hH.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hk₁ (by decide)) hθ.le)
    have Hn : H ≤ θ*n := hH.trans (mul_le_mul_of_nonneg_left hnK hθ.le)
    calc
      _ = H*n^2/(K:ℝ)^2+H*n := by dsimp [H]; ring
      _ ≤ (θ*(K:ℝ)^2)*n^2/(K:ℝ)^2+(θ*n)*n := by gcongr
      _ = _ := by field_simp; ring
  have h₂ : M*(bandLowTerm n n/u) ≤ θ*n^2 := by
    rw [hA,show M*(2*n^2/u)=(2*M/u)*n^2 by ring]
    exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg n)
  have h₃ : M*(bandHighTerm n n*(8*(c*n^(2/3:ℝ)))) ≤ θ*n^2 := by
    calc
      _ ≤ M*((3*n^(4/3:ℝ))*(8*(c*n^(2/3:ℝ)))) := by gcongr
      _ = (24*M*c)*(n^(4/3:ℝ)*n^(2/3:ℝ)) := by ring
      _ = _ := by
        have hcoef : 24*M*c = θ := by dsimp [c]; field_simp
        rw [hcoef,← Real.rpow_add_of_nonneg hn (by norm_num) (by norm_num),show (4/3:ℝ)+2/3=2 by norm_num,hn₂]
  have hh := collision_real_cutoff_bound P hP hK hu (R := c*n^(2/3:ℝ)) (by positivity)
  change sideCount P P (collisionPairs P K (c*n^(2/3:ℝ))) ≤ (u:ℝ)^3*(160^3*(n^2/(K:ℝ)^2+n)) + M*(bandLowTerm n n/u + bandHighTerm n n*(8*(c*n^(2/3:ℝ)))) at hh
  change _ ≤ ε*n^2
  have he : ε = 4*θ := by dsimp [θ]; ring
  rw [he]; linarith

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceCarrierExceptions.lean` -/

/-! Concrete counting bound for wholly unmarked good circles with a specified rich side. -/

namespace ErdosPinnedDistances
open _root_.Finset AffineSubspace
noncomputable section
open Classical

def unmarkedSample {ι : Type*} (P : Finset Plane) (assign : Plane → Option ι) (q : SamplePoint) :=
  ¬(markedBases assign (fiber P q.1 (dist q.1 q.2.1))).Nonempty

def richUnmarked (P : Finset Plane) (R t : ℝ) (K : ℕ) :=
  let L := largeCarriers P R
  let assign := siteAssignment P L (retainedCarriers P L t)
  (goodSamples P).filter fun q => unmarkedSample P assign q ∧ K < lineOccupancy P (baseAxis (q.2.1,q.2.2.1))

private theorem count_side (P : Finset Plane) (D : Plane → Finset (Plane × Plane))
    (hD : ∀ x, D x ⊆ P ×ˢ P) :
    ((goodSamples P).filter fun q => (q.2.1,q.2.2.1) ∈ D q.1).card =
      ∑ x ∈ P, ∑ ab ∈ D x, completions P x ab.1 ab.2 := by
  unfold goodSamples
  rw [filter_filter,card_filter]
  simp only [sum_product]
  apply sum_congr rfl; intro x _
  have eq : (P ×ˢ P).filter (fun ab => ab ∈ D x) = D x := by
    ext ab; exact mem_filter.trans (and_iff_right_of_imp (fun h => hD x h))
  conv_rhs => rw [← eq]
  rw [sum_filter,sum_product]
  apply sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases h : (a,b) ∈ D x
  · simp only [h,and_true,ite_true,completions,card_filter]
  · simp [h]

private theorem count_shared (P T : Finset Plane) :
    ((goodSamples P).filter fun q => q.1 ∈ T ∨ q.2.1 ∈ T ∨ q.2.2.1 ∈ T ∨ q.2.2.2 ∈ T).card =
      quadruplesMeeting P T := by
  unfold goodSamples quadruplesMeeting
  rw [filter_filter,card_filter]
  simp only [sum_product,card_filter]

private theorem side_marked {P : Finset Plane} {R t : ℝ} {q : SamplePoint}
    (hq : q ∈ goodSamples P) (hl : baseCarrier (q.2.1,q.2.2.1) ∈ retainedCarriers P (largeCarriers P R) t)
    (ha : q.2.1 ∉ sharedCarrierSites P (largeCarriers P R))
    (hb : q.2.2.1 ∉ sharedCarrierSites P (largeCarriers P R)) :
    ¬unmarkedSample P (siteAssignment P (largeCarriers P R) (retainedCarriers P (largeCarriers P R) t)) q := by
  let l := baseCarrier (q.2.1,q.2.2.1)
  have h := (mem_filter.mp hq).2
  have a := goodSamples_coord_mem hq 1
  have b := goodSamples_coord_mem hq 2
  have m₁ : q.2.1 ∈ exclusiveSites P (largeCarriers P R) l :=
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨a,left_mem_affineSpan_pair ..⟩,ha⟩
  have m₂ : q.2.2.1 ∈ exclusiveSites P (largeCarriers P R) l :=
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨b,right_mem_affineSpan_pair ..⟩,hb⟩
  let I := retainedCarriers P (largeCarriers P R) t
  have sub : I ⊆ largeCarriers P R := filter_subset ..
  have aa := (assigned_iff sub q.2.1 l).mpr ⟨hl,m₁⟩
  have ab := (assigned_iff sub q.2.2.1 l).mpr ⟨hl,m₂⟩
  intro hu; apply hu
  refine ⟨q.2.1,mem_filter.mpr ⟨h.2.2.2 ▸ by simp,l,aa,q.2.2.1,h.2.2.2 ▸ by simp,h.1.symm,ab⟩⟩

theorem rich_unmarked_bound {P : Finset Plane} (hP : NoFourCocircular P)
    (R t : ℝ) (K s : ℕ) (hmax : ∀ a b : Plane, a≠b → (P.filter fun z => z ∈ line[ℝ,a,b]).card ≤ s) :
    ((richUnmarked P R t K).card : ℝ) ≤ sideCount P P (collisionPairs P K R) +
      8*P.card*(sharedCarrierSites P (largeCarriers P R)).card +
      P.card*((heavyDirections P (largeCarriers P R) t).card:ℝ)*s := by
  let L := largeCarriers P R
  let T := sharedCarrierSites P L
  let V := heavyDirections P L t
  let G := goodSamples P
  let A := G.filter fun q => (q.2.1,q.2.2.1) ∈ collisionPairs P K R
  let B := G.filter fun q => q.1 ∈ T ∨ q.2.1 ∈ T ∨ q.2.2.1 ∈ T ∨ q.2.2.2 ∈ T
  let C := G.filter fun q => (q.2.1,q.2.2.1) ∈ reflectedInDirections P q.1 V
  have cover : richUnmarked P R t K ⊆ A ∪ B ∪ C := by
    intro q hq
    obtain ⟨hg,hu,hrich⟩ := mem_filter.mp hq
    have h := (mem_filter.mp hg).2
    have hab : (q.2.1,q.2.2.1) ∈ P.offDiag :=
      mem_offDiag.mpr ⟨goodSamples_coord_mem hg 1,goodSamples_coord_mem hg 2,h.1⟩
    let l := baseCarrier (q.2.1,q.2.2.1)
    simp only [mem_union]
    by_cases small : (lineOccupancy P l : ℝ) < R
    · exact Or.inl (Or.inl (mem_filter.mpr ⟨hg,mem_filter.mpr ⟨hab,hrich.le,small⟩⟩))
    have hl : l ∈ L := mem_filter.mpr ⟨mem_image_of_mem _ hab,le_of_not_gt small⟩
    by_cases ha : q.2.1 ∈ T
    · exact Or.inl (Or.inr (mem_filter.mpr ⟨hg,Or.inr (Or.inl ha)⟩))
    by_cases hb : q.2.2.1 ∈ T
    · exact Or.inl (Or.inr (mem_filter.mpr ⟨hg,Or.inr (Or.inr (Or.inl hb))⟩))
    by_cases hd : l.direction ∈ V
    · exact Or.inr (mem_filter.mpr ⟨hg,mem_filter.mpr ⟨hab,h.equal_distances.1,hd⟩⟩)
    exact (side_marked hg (mem_filter.mpr ⟨hl,hd⟩) ha hb hu).elim
  have counts := (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  have off (ab : Plane × Plane) (h : ab ∈ P.offDiag) : ab ∈ P ×ˢ P :=
    mem_product.mpr ⟨(mem_offDiag.mp h).1,(mem_offDiag.mp h).2.1⟩
  have aeq : (A.card : ℝ) = sideCount P P (collisionPairs P K R) := by
    change (((G.filter _).card : ℕ) : ℝ) = _
    rw [count_side P (fun _ => collisionPairs P K R) (fun _ _ h => off _ (mem_filter.mp h).1),sum_comm]
    simp [sideCount]
  have bbound : B.card ≤ 8*P.card*T.card := (count_shared P T).trans_le (quadruples_meeting_bound P T)
  have cbound : C.card ≤ P.card*(V.card*s) := by
    rw [show C.card = _ from count_side P (fun x => reflectedInDirections P x V)
      (fun _ _ h => off _ (mem_filter.mp h).1)]
    apply le_trans _ (removed_orientation_incidences hP (Subset.rfl : P ⊆ P) P V hmax)
    apply sum_le_sum; intro x _
    rw [card_eq_sum_ones]
    apply sum_le_sum; intro ab _
    rw [completions_eq]; split <;> omega
  have bound : (A.card:ℝ) + B.card + C.card ≤ (A.card:ℝ) + 8*P.card*T.card + P.card*(V.card*s) := by exact_mod_cast Nat.add_le_add (Nat.add_le_add_left bbound A.card) cbound
  change _ ≤ sideCount P P (collisionPairs P K R) + 8*P.card*T.card + P.card*(V.card:ℝ)*s
  rw [← aeq]
  exact (by exact_mod_cast counts : ((richUnmarked P R t K).card:ℝ) ≤ _).trans (bound.trans_eq (by ring))

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceCarrierSideTests.lean` -/

/-! Weighted tests of the three base sides among the wholly unmarked good samples. -/

namespace ErdosPinnedDistances
open _root_.Finset
noncomputable section
open Classical

def unmarkedSamples {ι : Type*} (P : Finset Plane) (g : Plane → Option ι) :=
  (goodSamples P).filter (unmarkedSample P g)

def baseSideSum (f : Plane → Plane → ℝ) (q : SamplePoint) :=
  f q.2.1 q.2.2.1 + f q.2.1 q.2.2.2 + f q.2.2.1 q.2.2.2

private theorem unmarked_swap_sum {ι : Type*} (P : Finset Plane) (g : Plane → Option ι)
    (F : SamplePoint → ℝ) :
    let U := unmarkedSamples P g
    (∑ q ∈ U, F q) = ∑ q ∈ U, F (q.1,q.2.2.1,q.2.1,q.2.2.2) ∧
    (∑ q ∈ U, F q) = ∑ q ∈ U, F (q.1,q.2.1,q.2.2.2,q.2.2.1) := by
  let s (q : SamplePoint) : SamplePoint := (q.1,q.2.2.1,q.2.1,q.2.2.2)
  let t (q : SamplePoint) : SamplePoint := (q.1,q.2.1,q.2.2.2,q.2.2.1)
  have mems (q) (hq : q ∈ unmarkedSamples P g) : s q ∈ unmarkedSamples P g := by
    obtain ⟨hg,hu⟩ := mem_filter.mp hq
    obtain ⟨labels,h⟩ := mem_filter.mp hg
    obtain ⟨hx,ha,hb,hc⟩ := (by simpa only [mem_product] using labels :
      q.1 ∈ P ∧ q.2.1 ∈ P ∧ q.2.2.1 ∈ P ∧ q.2.2.2 ∈ P)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,h.swap_first⟩,?_⟩
    · simpa only [s,mem_product] using And.intro hx ⟨hb,ha,hc⟩
    · simpa only [s,unmarkedSample,← h.equal_distances.1] using hu
  have memt (q) (hq : q ∈ unmarkedSamples P g) : t q ∈ unmarkedSamples P g := by
    obtain ⟨hg,hu⟩ := mem_filter.mp hq
    obtain ⟨labels,h⟩ := mem_filter.mp hg
    obtain ⟨hx,ha,hb,hc⟩ := (by simpa only [mem_product] using labels :
      q.1 ∈ P ∧ q.2.1 ∈ P ∧ q.2.2.1 ∈ P ∧ q.2.2.2 ∈ P)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,h.swap_last⟩,hu⟩
    simpa only [t,mem_product] using And.intro hx ⟨ha,hc,hb⟩
  exact ⟨sum_nbij' s s mems mems (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl),
    sum_nbij' t t memt memt (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)⟩

theorem unmarked_side_test (P : Finset Plane) (R t : ℝ) (K : ℕ)
    (f : Plane → Plane → ℝ) (hf : ∀ a b, 0 ≤ f a b) (hf' : ∀ a b, f a b ≤ 1) :
    let L := largeCarriers P R
    let g := siteAssignment P L (retainedCarriers P L t)
    (∑ q ∈ unmarkedSamples P g, baseSideSum f q) ≤
      3*(K*(∑ a ∈ P, ∑ b ∈ P, f a b) + (richUnmarked P R t K).card) := by
  let L := largeCarriers P R
  let g := siteAssignment P L (retainedCarriers P L t)
  let U := unmarkedSamples P g
  let G := goodSamples P
  let low (a b : Plane) := lineOccupancy P (baseAxis (a,b)) ≤ K
  let w (q : SamplePoint) := f q.2.1 q.2.2.1
  let f₀ (q : SamplePoint) := if low q.2.1 q.2.2.1 then w q else 0
  have hsum : ∑ q ∈ G, f₀ q ≤ K*(∑ a ∈ P, ∑ b ∈ P, f a b) := by
    unfold G goodSamples
    rw [sum_filter]
    simp only [sum_product]
    have row (x a b) : (∑ c ∈ P, if GoodTriple P x a b c then f₀ (x,a,b,c) else 0) =
        (completions P x a b:ℝ)*(if low a b then f a b else 0) := by
      rw [← sum_filter]; by_cases h : low a b <;> simp [f₀,w,h,completions]
    simp_rw [row]
    rw [sum_comm]
    conv_lhs => enter [2,a]; rw [sum_comm]
    simp_rw [← sum_mul,← Nat.cast_sum,mul_sum]
    apply sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    by_cases hl : low a b
    · simp only [hl,ite_true]; apply mul_le_mul_of_nonneg_right _ (hf ..)
      exact_mod_cast (base_pair_completions_le_axis P P a b).trans hl
    · simp [hl,mul_nonneg (Nat.cast_nonneg K) (hf a b)]
  have hr : (∑ q ∈ U, if low q.2.1 q.2.2.1 then (0:ℝ) else 1) = (richUnmarked P R t K).card := by
    have flip (q : SamplePoint) : (if low q.2.1 q.2.2.1 then (0:ℝ) else 1) =
        (if ¬ low q.2.1 q.2.2.1 then 1 else 0) := by split <;> simp_all
    have sets : U.filter (fun q => ¬ low q.2.1 q.2.2.1) = richUnmarked P R t K := by
      ext q; simp [U,unmarkedSamples,richUnmarked,L,g,low,and_assoc]
    rw [← sets,← Finset.sum_boole]
    exact sum_congr rfl fun q _ => flip q
  have bound : ∑ q ∈ U, w q ≤ K*(∑ a ∈ P, ∑ b ∈ P, f a b) + (richUnmarked P R t K).card := by
    calc
      _ ≤ ∑ q ∈ U, (f₀ q + if low q.2.1 q.2.2.1 then 0 else 1) := by
        apply sum_le_sum; intro q _
        by_cases hl : low q.2.1 q.2.2.1 <;> simp [f₀,hl,w,hf']
      _ = (∑ q ∈ U, f₀ q) + (richUnmarked P R t K).card := by rw [sum_add_distrib,hr]
      _ ≤ _ := by
        apply add_le_add_left
        exact (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intro q _ _; dsimp [f₀,w]; split <;> simp [hf])).trans hsum
  have eq₁ := (unmarked_swap_sum P g (fun q => f q.2.1 q.2.2.2)).2
  have eq₂ := (unmarked_swap_sum P g (fun q => f q.2.2.1 q.2.2.2)).1
  change (∑ q ∈ U, baseSideSum f q) ≤ _
  simp only [baseSideSum,sum_add_distrib]
  dsimp only at eq₁ eq₂
  change (∑ q ∈ U, f q.2.1 q.2.2.1) ≤ _ at bound
  linarith only [bound,eq₁,eq₂]

/-- Each pin–base marginal has unnormalized multiplicity at most two, including
configurations with three or more collinear sites. -/
theorem pin_base_test_le (P : Finset Plane) (i : Fin 3) (f : Plane → Plane → ℝ) (hf : ∀ x a, 0 ≤ f x a) :
    (∑ q ∈ goodSamples P, f q.1 (sampleCoord q i.succ)) ≤ 2*∑ x ∈ P, ∑ a ∈ P, f x a := by
  let G := goodSamples P
  have all : unmarkedSamples P (fun _ => (none : Option Unit)) = G := by
    ext q; simp [unmarkedSamples,unmarkedSample,markedBases,G]
  have f₁ : (∑ q ∈ G, f q.1 q.2.1) ≤ 2*∑ x ∈ P, ∑ a ∈ P, f x a := by
    unfold G goodSamples; rw [sum_filter]; simp only [sum_product,mul_sum]
    apply sum_le_sum fun x _ => sum_le_sum fun a _ => ?_
    have row (b) : (∑ c ∈ P, if GoodTriple P x a b c then f x a else 0) = (completions P x a b:ℝ)*f x a := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl
    simp_rw [row,← sum_mul,← Nat.cast_sum,pin_base_multiplicity]
    split <;> simp [hf]
  have h₂ := (unmarked_swap_sum P (fun _ => (none:Option Unit)) (fun q => f q.1 q.2.2.1)).1
  have h₃ := (unmarked_swap_sum P (fun _ => (none:Option Unit)) (fun q => f q.1 q.2.2.2)).2
  dsimp only at h₂ h₃; rw [all] at h₂ h₃
  fin_cases i
  · exact f₁
  · exact h₂.trans_le f₁
  · exact (h₃.trans h₂).trans_le f₁

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceIncidenceLowLimit.lean` -/

/-! Low-richness base sides cannot converge to coincident nonatomic labels. The finite
marked measure counts ordered good quadruples with a specified base pair, divided by
`|P|²`, and allows arbitrary position maps into the limit space. -/

namespace ErdosPinnedDistances
open _root_.Finset _root_.MeasureTheory _root_.Filter
noncomputable section
open Classical

/-- The product site law gives zero mass to the diagonal over a closed set which
contains none of its point masses. -/
theorem nonatomic_diagonal_null {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [SecondCountableTopology X] [T2Space X] (μ : ProbabilityMeasure X)
    {H : Set X} (hH : IsClosed H) (hAtom : ∀ x ∈ H, (μ:Measure X) {x} = 0) :
    ((μ:Measure X).prod (μ:Measure X)) {z : X × X | z.1 ∈ H ∧ z.1=z.2} = 0 := by
  have hF : IsClosed {z : X × X | z.1 ∈ H ∧ z.1=z.2} := (hH.preimage continuous_fst).inter (isClosed_eq continuous_fst continuous_snd)
  rw [Measure.prod_apply hF.measurableSet]; apply lintegral_eq_zero_of_ae_eq_zero
  apply ae_of_all; intro x
  change (μ:Measure X) (Prod.mk x ⁻¹' {z : X × X | z.1 ∈ H ∧ z.1=z.2}) = 0
  by_cases hx : x ∈ H
  · have hset : Prod.mk x ⁻¹' {z : X × X | z.1 ∈ H ∧ z.1=z.2} = {x} := by ext y; simp [hx,eq_comm]
    rw [hset]; exact hAtom x hx
  · have hset : Prod.mk x ⁻¹' {z : X × X | z.1 ∈ H ∧ z.1=z.2} = ∅ := by ext y; simp [hx]
    simp [hset]

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceCarrierPinLimit.lean` -/

/-! Pin–base independence for arbitrary attached coordinates in near-extremal sequences. -/

namespace ErdosPinnedDistances
open _root_.Finset _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology BoundedContinuousFunction
noncomputable section
theorem NearExtremal.subsequence {P : ℕ → Finset Plane} (h : NearExtremal P) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : NearExtremal (P ∘ φ) :=
  ⟨fun n => h.noFour (φ n),h.growth.comp hφ,h.exceptional.comp hφ⟩

theorem NearExtremal.good_sample_fraction {P : ℕ → Finset Plane} (h : NearExtremal P) :
    Tendsto (fun n => ((goodSamples (P n)).card:ℝ)/(2*((P n).card:ℝ)^2)) atTop (𝓝 1) := by
  have grow : Tendsto (fun n => ((P n).card:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp h.growth
  have lim := ((tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_inv_atTop_zero.comp grow)).sub h.exceptional
  simp only [sub_zero] at lim
  apply lim.congr'
  filter_upwards [h.growth.eventually_ge_atTop 1] with n hn
  have hp : ((P n).card:ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [goodSamples_card,quadrupleCount_eq,pairMass]
  dsimp only [Function.comp_apply]
  field_simp

private theorem probability_eq_of_nonnegative_tests {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ f : X →ᵇ ℝ, (∀ x, 0 ≤ f x) → (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν) : μ = ν := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  have all (f : X →ᵇ ℝ) : (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν := by
    have le := h (f+BoundedContinuousFunction.const X ‖f‖) (fun x => by
      change 0 ≤ f x + ‖f‖; linarith only [(abs_le.mp (f.norm_coe_le_norm x)).1])
    change (∫ x, f x + ‖f‖ ∂μ) ≤ ∫ x, f x + ‖f‖ ∂ν at le
    rw [integral_add (f.integrable μ) (integrable_const _),integral_add (f.integrable ν) (integrable_const _)] at le
    simpa using le
  intro f
  have neg := all (-f)
  change (∫ x, -(f x) ∂μ) ≤ ∫ x, -(f x) ∂ν at neg
  rw [integral_neg,integral_neg] at neg
  exact le_antisymm (all f) (neg_le_neg_iff.mp neg)

theorem weak_pin_base_independence {X Ω : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] [TopologicalSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] [MeasurableSingletonClass Ω]
    {P : ℕ → Finset Plane} (near : NearExtremal P) (hne : ∀ n, (P n).Nonempty)
    (hgn : ∀ n, (goodSamples (P n)).Nonempty) (g : ℕ → Plane → X) (attr : ℕ → SamplePoint → Ω)
    (coord : Fin 4 → C(Ω,X))
    (coords : ∀ n q, q ∈ goodSamples (P n) → ∀ i, coord i (attr n q) = g n (sampleCoord q i))
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Ω)
    (site : Tendsto (fun n => empirical (P n) (hne n) (g n)) atTop (𝓝 μ))
    (sample : Tendsto (fun n => empirical (goodSamples (P n)) (hgn n) (attr n)) atTop (𝓝 ν))
    (i : Fin 3) : MeasurePreserving (fun z => (coord 0 z,coord i.succ z)) (ν:Measure Ω) ((μ:Measure X).prod μ) := by
  let pair := (coord 0).prodMk (coord i.succ)
  have hc := pair.continuous
  refine ⟨hc.measurable,?_⟩
  change Measure.map pair (ν:Measure Ω) = _
  have prob : IsProbabilityMeasure (Measure.map pair (ν:Measure Ω)) := (Measure.isProbabilityMeasure_map_iff hc.measurable.aemeasurable).mpr inferInstance
  apply probability_eq_of_nonnegative_tests
  intro f hf
  rw [integral_map hc.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  let Q n := empirical (goodSamples (P n)) (hgn n) (attr n)
  let m n : ℝ := (P n).card
  let r n := ((goodSamples (P n)).card:ℝ)/(2*(m n)^2)
  let S n := empirical (P n) (hne n) (g n)
  have limQ := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp sample (f.compContinuous pair)
  have prod := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (site.prodMk_nhds site)
  have limP := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp prod f
  have H (n : ℕ) : r n * (∫ z, (f.compContinuous pair) z ∂(Q n:Measure Ω)) ≤
      ∫ z, f z ∂((S n:Measure X).prod (S n:Measure X)) := by
    dsimp only [S,Q]
    rw [empirical_integral,empirical_prod_integral]
    have hq : ((goodSamples (P n)).card:ℝ) ≠ 0 := (Nat.cast_pos.mpr (hgn n).card_pos).ne'
    have hm : 0 < m n := Nat.cast_pos.mpr (hne n).card_pos
    have eq : ∑ q ∈ goodSamples (P n), (f.compContinuous pair) (attr n q) =
        ∑ q ∈ goodSamples (P n), f (g n q.1,g n (sampleCoord q i.succ)) := by
      apply sum_congr rfl; intro q hq
      change f (coord 0 (attr n q),coord i.succ (attr n q)) = _
      rw [coords n q hq 0,coords n q hq i.succ]; rfl
    rw [eq]
    have le := pin_base_test_le (P n) i (fun x a => f (g n x,g n a)) (fun x a => hf _)
    dsimp only [r]
    change _ ≤ _/(m n)^2
    field_simp
    nlinarith only [le,mul_le_mul_of_nonneg_right le (sq_nonneg (m n))]
  have hl := le_of_tendsto_of_tendsto' (near.good_sample_fraction.mul limQ) limP H
  simpa [pair] using hl

/-- Extract a good-quadruple law from any already convergent compact attached-site
law, preserving the pin–base product marginal for each of the three base indices. -/
theorem extract_good_attached_law {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] [CompactSpace X]
    {P : ℕ → Finset Plane} (near : NearExtremal P) (hne : ∀ n, (P n).Nonempty)
    (hgn : ∀ n, (goodSamples (P n)).Nonempty) (g : ℕ → Plane → X) (μ : ProbabilityMeasure X)
    (site : Tendsto (fun n => empirical (P n) (hne n) (g n)) atTop (𝓝 μ)) :
    ∃ (φ : ℕ → ℕ) (ν : ProbabilityMeasure (Fin 4 → X)), StrictMono φ ∧
      Tendsto (fun n => empirical (goodSamples (P (φ n))) (hgn (φ n))
        (fun q i => g (φ n) (sampleCoord q i))) atTop (𝓝 ν) ∧
      ∀ i : Fin 3, MeasurePreserving (fun z : Fin 4 → X => (z 0,z i.succ)) (ν:Measure (Fin 4 → X)) ((μ:Measure X).prod μ) := by
  let attr n (q : SamplePoint) (i : Fin 4) := g n (sampleCoord q i)
  obtain ⟨ν,φ,hφ,hw⟩ := CompactSpace.tendsto_subseq (fun n => empirical (goodSamples (P n)) (hgn n) (attr n))
  refine ⟨φ,ν,hφ,hw,?_⟩
  exact weak_pin_base_independence (near.subsequence hφ.tendsto_atTop) (fun n => hne (φ n))
    (fun n => hgn (φ n)) (fun n => g (φ n)) (fun n => attr (φ n))
    (fun i => ⟨fun z => z i,continuous_apply _⟩) (fun _ _ _ _ => rfl) μ ν
    (site.comp hφ.tendsto_atTop) hw

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceDescentNode.lean` -/

/-! A positive-density subsequence of the original sites with inherited rank coordinates.
The interval width equals its density in the original sets. -/

namespace ErdosPinnedDistances
open HullSampling _root_.Finset _root_.Set _root_.Filter _root_.MeasureTheory
open scoped _root_.Topology _root_.ENNReal
noncomputable section
variable {G : ℕ → Finset Plane} {hne : ∀ k, (G k).Nonempty}

def HullSampling.MarkedRoot.sites (root : MarkedRoot G hne) (j : ℕ) := G (root.subseq j)

def HullSampling.MarkedRoot.labels (root : MarkedRoot G hne) (j : ℕ) : Plane → RankSquare :=
  rankLabel _ root.frame.toLinearEquiv root.sector (root.generic (root.subseq j))

/-- All sets here are subsets of the original physical configurations. Each child may
pass to a subsequence while its sites retain their original two ranks. -/
structure ChainNode (root : MarkedRoot G hne) (U : Set RankSquare) where
  index : ℕ → ℕ
  increasing : StrictMono index
  sites : ℕ → Finset Plane
  subset : ∀ n, sites n ⊆ root.sites (index n)
  two : ∀ n, 2 ≤ (sites n).card
  near : NearExtremal sites
  width : ℝ
  pos : 0 < width
  density : Tendsto (fun n => ((sites n).card:ℝ)/(root.sites (index n)).card) atTop (𝓝 width)
  ranks : ProbabilityMeasure RankSquare
  rankLimit : Tendsto (fun n => empirical (sites n) (Finset.card_pos.mp (by have := two n; omega))
    (root.labels (index n))) atTop (𝓝 ranks)
  start : Fin 2 → ℝ
  uniform : ∀ i, (ranks : Measure RankSquare).map (rankCoord i) = uniformRankInterval (start i) width
  payoff : chainPayoff ranks root.chain U

theorem root_chain_node (root : MarkedRoot G hne) (hsize : ∀ n, 2 ≤ (G n).card)
    (near : NearExtremal G) {U : Set RankSquare} (hw : chainPayoff root.rankLaw root.chain U) :
    ∃ s : ChainNode root U, s.width = 1 := by
  let r : ChainNode root U := {
    index := id
    increasing := strictMono_id
    sites := root.sites
    subset := fun _ => le_rfl
    two := fun n => hsize (root.subseq n)
    near := near.subsequence root.strictMono.tendsto_atTop
    width := 1
    pos := zero_lt_one
    density := by
      convert (tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ))) using 1
      funext n
      exact div_self (by exact_mod_cast card_ne_zero.mpr (hne (root.subseq n)))
    ranks := root.rankLaw
    rankLimit := root.rank_limit
    start := fun _ => 0
    uniform := by
      intro i
      fin_cases i
      · exact congrArg (fun μ : ProbabilityMeasure ℝ => (μ : Measure ℝ)) root.uniform_fst
      · exact congrArg (fun μ : ProbabilityMeasure ℝ => (μ : Measure ℝ)) root.uniform_snd
    payoff := hw }
  exact ⟨r,rfl⟩

/-- The final contradiction only needs one good child at a time, for a finite number
of levels fixed by the initial rank law, the neighborhood and the uniform atom cap. -/
theorem no_infinite_width_descent (root : MarkedRoot G hne) {U : Set RankSquare} {r : ℝ}
    (hr : 0 < r) (init : ∃ s : ChainNode root U, s.width = 1)
    (step : ∀ s : ChainNode root U, ∃ t : ChainNode root U, t.width ≤ nodeCap*s.width)
    (stop : ∀ s : ChainNode root U, r ≤ s.width) : False := by
  have iter (k : ℕ) : ∃ s : ChainNode root U, s.width ≤ nodeCap^k := by
    induction k with
    | zero => obtain ⟨s,hs⟩ := init; exact ⟨s,by simp [hs]⟩
    | succ k ih =>
      obtain ⟨s,hs⟩ := ih
      obtain ⟨t,ht⟩ := step s
      exact ⟨t,ht.trans (by rw [pow_succ']; exact mul_le_mul_of_nonneg_left hs nodeCap_mem.1.le)⟩
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one nodeCap_mem.1.le nodeCap_mem.2).eventually_lt_const hr).exists
  obtain ⟨s,hs⟩ := iter k
  exact hk.not_ge ((stop s).trans hs)

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullCoupling.lean` -/

/-! Weakly convergent site attributes give a limiting joint law of independent site
pairs and their common, unaltered direction label. -/

namespace ErdosPinnedDistances.HullSampling
open _root_.MeasureTheory _root_.Filter _root_.Set _root_.Finset
open scoped _root_.Topology _root_.ENNReal
noncomputable section
private theorem empirical_prod_pair {A X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (P : Finset A) (hp : P.Nonempty) (g : A → X) :
    (empirical P hp g).prod (empirical P hp g) =
    empirical (P ×ˢ P) (hp.product hp) (fun z => (g z.1,g z.2)) := by
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  change (∫ z, f z ∂(empirical P hp g : Measure X).prod (empirical P hp g : Measure X)) = _
  rw [empirical_prod_integral,empirical_integral,sum_product,card_product,Nat.cast_mul,pow_two]

private theorem tight_range {X : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {p : ℕ → ProbabilityMeasure X} {q : ProbabilityMeasure X}
    (h : Tendsto p atTop (𝓝 q)) : IsTightMeasureSet (Set.range fun n => (p n : Measure X)) := by
  have H := isTightMeasureSet_of_isCompact_closure (S := insert q (Set.range p))
    (by rw [h.isCompact_insert_range.isClosed.closure_eq]; exact h.isCompact_insert_range)
  apply H.subset
  rintro _ ⟨n,rfl⟩
  exact ⟨p n,Or.inr ⟨n,rfl⟩,rfl⟩

def pairAttributeLaw {X : Type*} [MeasurableSpace X] (Q : Finset Plane) (hq : Q.Nonempty) (g : Plane → X) :
    ProbabilityMeasure ((X × X) × DirectionDisk) :=
  empirical (Q ×ˢ Q) (hq.product hq) (fun z => ((g z.1,g z.2),siteDirection z.1 z.2))

theorem pairAttributeLaw_fst {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (Q : Finset Plane) (hq : Q.Nonempty) (g : Plane → X) :
    (pairAttributeLaw Q hq g).map Prod.fst = (empirical Q hq g).prod (empirical Q hq g) :=
  (empirical_map_eq _ _ _ measurable_fst).trans (empirical_prod_pair Q hq g).symm

theorem pairAttributeLaw_snd {X : Type*} [MeasurableSpace X] (Q : Finset Plane) (hq : Q.Nonempty) (g : Plane → X) :
    (pairAttributeLaw Q hq g).map Prod.snd = directionLaw Q hq := empirical_map_eq _ _ _ measurable_snd

theorem exists_pair_attribute_coupling {X : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (Q : ℕ → Finset Plane) (hq : ∀ n, (Q n).Nonempty) (g : ℕ → Plane → X)
    {μ : ProbabilityMeasure X} (hw : Tendsto (fun n => empirical (Q n) (hq n) (g n)) atTop (𝓝 μ)) :
    ∃ (κ : ProbabilityMeasure ((X × X) × DirectionDisk)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => pairAttributeLaw (Q (φ n)) (hq (φ n)) (g (φ n))) atTop (𝓝 κ) ∧
      κ.map Prod.fst = μ.prod μ := by
  let c n := pairAttributeLaw (Q n) (hq n) (g n)
  have hf : Tendsto (fun n => (c n).map Prod.fst) atTop (𝓝 (μ.prod μ)) := by
    simp only [c,pairAttributeLaw_fst]
    exact ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hw.prodMk_nhds hw)
  have h1 := tight_range hf
  let : CompactSpace DirectionDisk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hS : IsTightMeasureSet {((p : ProbabilityMeasure ((X × X) × DirectionDisk)) : Measure ((X × X) × DirectionDisk)) | p ∈ Set.range c} := by
    apply IsTightMeasureSet.prodMk
    · apply h1.subset
      rintro _ ⟨_,⟨_,⟨n,rfl⟩,rfl⟩,rfl⟩
      exact ⟨n,rfl⟩
    · apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
      intro ε _
      exact ⟨univ,isCompact_univ,fun p _ => by simp⟩
  obtain ⟨κ,_,φ,hφ,H⟩ := (isCompact_closure_of_isTightMeasureSet hS).tendsto_subseq
    (fun n => subset_closure (Set.mem_range_self n))
  refine ⟨κ,φ,hφ,H,?_⟩
  exact tendsto_nhds_unique ((ProbabilityMeasure.continuous_map continuous_fst).continuousAt.tendsto.comp H)
    (hf.comp hφ.tendsto_atTop)

end
end ErdosPinnedDistances.HullSampling

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullNodeOrders.lean` -/

/-! Raw positive-density subsets inherit the null boundary directions of the root. -/

namespace ErdosPinnedDistances.HullSampling
open _root_.MeasureTheory _root_.Filter _root_.Set _root_.Finset
open scoped _root_.ENNReal _root_.NNReal _root_.Topology
noncomputable section
private theorem empirical_mem_ae {Y A : Type*} [MeasurableSpace Y] (S : Finset A) (hs : S.Nonempty)
    (g : A → Y) {q : Y → Prop} (hq : MeasurableSet {v | q v}) (h : ∀ a ∈ S, q (g a)) :
    ∀ᵐ v ∂(empirical S hs g : Measure Y), q v := by
  change ∀ᵐ v ∂((S.card : ℝ≥0∞)⁻¹ • ∑ a ∈ S, Measure.dirac (g a)), q v
  apply Measure.ae_smul_measure
  rw [ae_finsetSum_measure_iff]
  exact fun a ha => (ae_dirac_iff hq).mpr (h a ha)

theorem node_axis_fibers (P Q : ℕ → Finset Plane) (hp : ∀ n, (P n).Nonempty)
    (hq : ∀ n, (Q n).Nonempty) (hs : ∀ n, Q n ⊆ P n) {w : ℝ≥0} (hw : 0<w)
    (hc : Tendsto (fun n => ((Q n).card:ℝ≥0)/(P n).card) atTop (𝓝 w))
    (e : Plane ≃ₗᵢ[ℝ] Plane) (i : Fin 8) (hg : ∀ n, GenericSectorRanks (P n) e.toLinearEquiv i)
    (dir : ProbabilityMeasure DirectionDisk) (hdir : Tendsto (fun n => directionLaw (P n) (hp n)) atTop (𝓝 dir))
    (hnull : ∀ v ∈ ({(sectorNormals i).1,(sectorNormals i).2} : Finset _),
      ((dir : Measure DirectionDisk).map Subtype.val) (axisKernel e.toLinearEquiv v) = 0)
    (o : ℕ → Plane) (d : ℕ → ℝ) (hd : ∀ n, 0<d n) {μ : ProbabilityMeasure RankedSite}
    (hμ : Tendsto (fun n => empirical (Q n) (hq n) (nodeAttributes (P n) e i (hg n) (o n) (d n))) atTop (𝓝 μ)) :
    ∀ z : Plane, (μ : Measure RankedSite) {x | x.1=z} ≠ 0 → ∀ j : Fin 2,
      {x : RankedSite | x.1=z} =ᵐ[(μ : Measure RankedSite)] {x | axisCoord e.toLinearEquiv i j x.1 = axisCoord e.toLinearEquiv i j z} := by
  let g n := nodeAttributes (P n) e i (hg n) (o n) (d n)
  obtain ⟨κ,φ,hφ,H,Hfst⟩ := exists_pair_attribute_coupling Q hq g hμ
  let η := κ.map Prod.snd
  have hη : Tendsto (fun n => directionLaw (Q (φ n)) (hq (φ n))) atTop (𝓝 η) := by
    have H' := (ProbabilityMeasure.continuous_map (continuous_snd (X := RankedSite × RankedSite) (Y := DirectionDisk))).continuousAt.tendsto.comp H
    exact H'.congr fun n => pairAttributeLaw_snd _ _ _
  have ha := node_direction_absolutelyContinuous (P ∘ φ) (Q ∘ φ) (fun n => hp (φ n)) (fun n => hq (φ n))
    (fun n => hs (φ n)) hw (hc.comp hφ.tendsto_atTop) hη (hdir.comp hφ.tendsto_atTop)
  have hZ : MeasurePreserving Prod.fst (κ : Measure ((RankedSite × RankedSite) × DirectionDisk)) ((μ : Measure RankedSite).prod (μ : Measure RankedSite)) :=
    ⟨measurable_fst,congrArg (fun ν : ProbabilityMeasure (RankedSite × RankedSite) => (ν : Measure (RankedSite × RankedSite))) Hfst⟩
  have hD : MeasurePreserving Prod.snd (κ : Measure ((RankedSite × RankedSite) × DirectionDisk)) (η : Measure DirectionDisk) := ⟨measurable_snd,rfl⟩
  have rel : ∀ᵐ k ∂(κ : Measure ((RankedSite × RankedSite) × DirectionDisk)), k.1.1.1-k.1.2.1 = dist k.1.1.1 k.1.2.1 • (k.2 : Plane) := by
    apply fixed_direction_limit (X := fun k : (RankedSite × RankedSite) × DirectionDisk => k.1.1.1) (Y := fun k : (RankedSite × RankedSite) × DirectionDisk => k.1.2.1)
      (D := fun k : (RankedSite × RankedSite) × DirectionDisk => (k.2:Plane)) (by fun_prop) (by fun_prop) (by fun_prop) H
    intro n
    apply empirical_mem_ae ((Q (φ n)) ×ˢ (Q (φ n))) ((hq (φ n)).product (hq (φ n)))
      (fun p => ((g (φ n) p.1,g (φ n) p.2),siteDirection p.1 p.2))
    · exact (fixed_direction_closed (X := fun k : (RankedSite × RankedSite) × DirectionDisk => k.1.1.1)
        (Y := fun k => k.1.2.1) (D := fun k => (k.2:Plane)) (by fun_prop) (by fun_prop) (by fun_prop)).measurableSet
    intro p _
    exact siteDirection_normalized p.1 p.2 (o (φ n)) (inv_pos.mpr (hd (φ n)))
  intro z hz j
  have act (v : ℝ × ℝ) (hv : v ∈ ({(sectorNormals i).1,(sectorNormals i).2} : Finset _)) :=
    node_projection_fiber (μ : Measure RankedSite) (κ : Measure ((RankedSite × RankedSite) × DirectionDisk)) hZ hD ha (X := Prod.fst) measurable_fst
      e v (hnull v hv) rel hz
  fin_cases j
  · exact act _ (by simp)
  · simpa [axisCoord,sectorRanks] using act (sectorNormals i).2 (by simp)

end
end ErdosPinnedDistances.HullSampling

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceDescentIntervals.lean` -/

/-! Exact uniform intervals of the inherited rank law after zooming into a spatial atom. -/

namespace ErdosPinnedDistances
open HullSampling _root_.Finset _root_.Set _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory
open scoped _root_.Topology _root_.ENNReal _root_.NNReal
noncomputable section
/-- A node's conditional rank law on a spatial atom has two uniform interval
marginals. Their common width equals the parent width times the relative atom mass. -/
theorem ChainNode.child_intervals {G : ℕ → Finset Plane} {hne : ∀ n, (G n).Nonempty}
    (root : MarkedRoot G hne) {U : Set RankSquare} (s : ChainNode root U)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (o : ℕ → Plane) (d : ℕ → ℝ) (hd : ∀ k, 0<d k)
    (μ : ProbabilityMeasure RankedSite) (hQ : ∀ k, (s.sites (φ k)).Nonempty)
    (weak : Tendsto (fun k => empirical (s.sites (φ k)) (hQ k)
      (fun x => (normalizeSite (o k) (d k) x,root.labels (s.index (φ k)) x))) atTop (𝓝 μ))
    (rank : μ.map Prod.snd = s.ranks) (z : Plane) (atom : 0 < (μ:Measure RankedSite).real {p | p.1=z})
    (η : ProbabilityMeasure RankSquare)
    (conditional : (η:Measure RankSquare) = (cond (μ:Measure RankedSite) {p | p.1=z}).map Prod.snd) :
    ∃ b : Fin 2 → ℝ, ∀ j, (η:Measure RankSquare).map (rankCoord j) =
      uniformRankInterval (b j) (s.width * (μ:Measure RankedSite).real {p | p.1=z}) := by
  let J k := s.index (φ k)
  let P k := root.sites (J k)
  let Q k := s.sites (φ k)
  let e := root.frame
  let i := root.sector
  let hg (k : ℕ) := root.generic (root.subseq (J k))
  let w : ℝ≥0 := ⟨s.width,s.pos.le⟩
  have hp (k : ℕ) : (P k).Nonempty := hne _
  have hs (k : ℕ) : Q k ⊆ P k := s.subset (φ k)
  have hw : Tendsto (fun k => ((Q k).card:ℝ≥0)/(P k).card) atTop (𝓝 w) := by
    apply NNReal.tendsto_coe.mp
    simp only [NNReal.coe_div,NNReal.coe_natCast]
    exact s.density.comp hφ.tendsto_atTop
  have wt : Tendsto J atTop atTop := s.increasing.tendsto_atTop.comp hφ.tendsto_atTop
  have he : (μ:Measure RankedSite) {p | p.1=z} ≠ 0 := by
    intro h; change 0 < ((μ:Measure RankedSite) {p | p.1=z}).toReal at atom; simp [h] at atom
  have fib := node_axis_fibers P Q hp hQ hs (w := w) (by exact s.pos) hw e i hg root.directions
    (root.direction_limit.comp wt) root.directions_null o d hd weak z he
  have order := node_rank_agreement P Q hQ hs e i hg o d hd weak
  let F (j : Fin 2) (x : RankedSite) := rankCoord j x.2
  let V (j : Fin 2) (x : RankedSite) := axisCoord e.toLinearEquiv i j x.1
  have u (j : Fin 2) : (μ:Measure RankedSite).map (F j) = uniformRankInterval (s.start j) s.width := by
    have eq : ((μ:Measure RankedSite).map Prod.snd).map (rankCoord j) =
        (μ:Measure RankedSite).map (F j) := Measure.map_map (continuous_rankCoord j).measurable measurable_snd
    rw [← eq]
    change (μ.map Prod.snd:Measure RankSquare).map (rankCoord j) = _
    rw [rank]; exact s.uniform j
  have ordering (j : Fin 2) : ∀ᵐ q ∂(μ:Measure RankedSite).prod μ,
      (V j q.1 < V j q.2 → F j q.1 ≤ F j q.2) ∧ (V j q.2 < V j q.1 → F j q.2 ≤ F j q.1) := by
    filter_upwards [order] with q hq
    rcases hq j with h|h
    · exact ⟨fun _ => h.2,fun hv => (not_lt_of_ge h.1 hv).elim⟩
    · exact ⟨fun hv => (not_lt_of_ge h.1 hv).elim,fun _ => h.2⟩
  obtain ⟨b,hb⟩ := uniform_rank_box_on_atom (μ:Measure RankedSite) F V
    (fun j => (continuous_rankCoord j).measurable.comp measurable_snd)
    (fun j => (continuous_axisCoord e i j).measurable.comp measurable_fst) s.start s.pos u ordering
    (fun j => axisCoord e.toLinearEquiv i j z) fib atom
  refine ⟨b,?_⟩; intro j
  rw [conditional,Measure.map_map (continuous_rankCoord j).measurable measurable_snd]
  exact (hb j).2

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceAtomChildren.lean` -/

/-! An explicit boundary-error estimate for conditioning inside a child disk. -/

namespace ErdosPinnedDistances
open _root_.Finset
noncomputable section
private def badAt (P : Finset Plane) (x a : Plane) : ℝ :=
  if (fiber P x (dist x a)).card = 3 then 0 else 1

/-- A child radius class can lose its third member only across the specified boundary.
For each pin a boundary site affects at most three bases, by the circle cap. -/
theorem child_exceptionalPairs_le {P Q H : Finset Plane} (hg : NoFourCocircular P)
    (hQ : Q ⊆ P) (hH : ∀ x ∈ Q, ∀ a ∈ Q.erase x, fiber P x (dist x a) ⊆ Q ∪ H) :
    exceptionalPairs Q ≤ exceptionalPairs P + 3 * Q.card * H.card := by
  have point {x a : Plane} (hx : x ∈ Q) (ha : a ∈ Q.erase x) :
      badAt Q x a ≤ badAt P x a + ∑ y ∈ H, (if dist x a = dist x y then (1:ℝ) else 0) := by
    have hn : 0 ≤ ∑ y ∈ H, (if dist x a = dist x y then (1:ℝ) else 0) :=
      sum_nonneg fun _ _ => by positivity
    by_cases hP3 : (fiber P x (dist x a)).card = 3
    · by_cases hmeet : ∃ y ∈ H, dist x a = dist x y
      · obtain ⟨y,hy,he⟩ := hmeet
        have h1 := single_le_sum (s := H)
          (f := fun z => if dist x a = dist x z then (1:ℝ) else 0)
          (fun z _ => by positivity) hy
        have hi : (if dist x a = dist x y then (1:ℝ) else 0) = 1 := by simp [he]
        rw [hi] at h1
        unfold badAt
        split_ifs <;> linarith
      · have hF : fiber Q x (dist x a) = fiber P x (dist x a) := by
          ext y
          simp only [fiber,mem_filter,mem_erase]
          constructor
          · rintro ⟨⟨hne,hm⟩,hd⟩; exact ⟨⟨hne,hQ hm⟩,hd⟩
          · rintro ⟨⟨hne,hm⟩,hd⟩
            have ht := hH x hx a ha (show y ∈ fiber P x (dist x a) from
              mem_filter.mpr ⟨mem_erase.mpr ⟨hne,hm⟩,hd⟩)
            exact ⟨⟨hne,(mem_union.mp ht).resolve_right (fun hy => hmeet ⟨y,hy,hd.symm⟩)⟩,hd⟩
        simp [badAt,hF,hP3]
    · unfold badAt; split_ifs <;> linarith
  have cost {x : Plane} (y : Plane) :
      (∑ a ∈ Q.erase x, if dist x a = dist x y then (1:ℝ) else 0) ≤ 3 := by
    rw [← sum_filter]
    simp only [sum_const, nsmul_one]
    exact_mod_cast (card_le_card (show (Q.erase x).filter (fun a => dist x a = dist x y) ⊆
      fiber P x (dist x y) from filter_subset_filter _ (erase_subset_erase x hQ))).trans
      (fiber_card_le_three hg x (dist x y))
  have row (x : Plane) (hx : x ∈ Q) :
      ∑ a ∈ Q.erase x, badAt Q x a ≤ ∑ a ∈ P.erase x, badAt P x a + 3 * H.card := by
    calc
      _ ≤ ∑ a ∈ Q.erase x, (badAt P x a + ∑ y ∈ H, if dist x a = dist x y then (1:ℝ) else 0) :=
        sum_le_sum fun a ha => point hx ha
      _ = (∑ a ∈ Q.erase x, badAt P x a) + ∑ y ∈ H, ∑ a ∈ Q.erase x, if dist x a = dist x y then (1:ℝ) else 0 := by
        rw [sum_add_distrib, sum_comm (s := Q.erase x) (t := H)]
      _ ≤ _ := by
        apply add_le_add
        · exact sum_le_sum_of_subset_of_nonneg (erase_subset_erase x hQ) (fun a _ _ => by unfold badAt; positivity)
        · exact (sum_le_sum fun y (_ : y ∈ H) => cost y).trans (by simp; ring_nf; rfl)
  change (∑ x ∈ Q, ∑ a ∈ Q.erase x, badAt Q x a) ≤ (∑ x ∈ P, ∑ a ∈ P.erase x, badAt P x a) + _
  calc
    _ ≤ ∑ x ∈ Q, ((∑ a ∈ P.erase x, badAt P x a) + 3 * H.card) := sum_le_sum row
    _ = (∑ x ∈ Q, ∑ a ∈ P.erase x, badAt P x a) + 3 * Q.card * H.card := by
      rw [sum_add_distrib]; simp; ring
    _ ≤ _ := by
      apply add_le_add_left
      apply sum_le_sum_of_subset_of_nonneg hQ
      exact fun x _ _ => sum_nonneg fun a _ => by unfold badAt; positivity

/-- In a disk of radius r every mate of a pin and base in that disk lies within 3r.
Only sites in the intervening annulus can spoil a radius class of the child. -/
theorem disk_child_exceptionalPairs (P : Finset Plane) (hg : NoFourCocircular P)
    (z : Plane) (r : ℝ) :
    let Q := P.filter (fun x => dist x z ≤ r)
    let H := P.filter (fun x => r < dist x z ∧ dist x z ≤ 3*r)
    exceptionalPairs Q ≤ exceptionalPairs P + 3 * Q.card * H.card := by
  dsimp only
  apply child_exceptionalPairs_le hg (filter_subset _ _)
  intro x hx a ha y hy
  obtain ⟨_,hxz⟩ := mem_filter.mp hx
  obtain ⟨_,haz⟩ := mem_filter.mp (mem_of_mem_erase ha)
  obtain ⟨hyP,hd⟩ := mem_filter.mp hy
  have hyd : dist y z ≤ 3*r := by
    have h := dist_triangle y x z
    have h' := dist_triangle x z a
    rw [dist_comm y x, hd] at h
    rw [dist_comm z a] at h'
    linarith
  by_cases he : dist y z ≤ r
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_of_mem_erase hyP,he⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_of_mem_erase hyP,lt_of_not_ge he,hyd⟩)

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceAtomMass.lean` -/

/-! Simultaneous control of a shrinking child disk and its threefold enlargement. -/

namespace ErdosPinnedDistances
open _root_.MeasureTheory _root_.Filter _root_.Set Metric
open scoped _root_.Topology _root_.ENNReal
noncomputable section
private theorem atom_window {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : ProbabilityMeasure X} {s : ℕ → ProbabilityMeasure X}
    (h : Tendsto s atTop (𝓝 μ)) (z : X) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ ∀ᶠ n in atTop,
      (μ : Measure X).real {z} - ε ≤ (s n : Measure X).real (closedBall z r) ∧
      (s n : Measure X).real (closedBall z (3*r)) ≤ (μ : Measure X).real {z} + ε := by
  let m := (μ : Measure X).real {z}
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hm' : ENNReal.ofReal m = (μ : Measure X) {z} :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hu : (μ : Measure X) {z} < ENNReal.ofReal (m+ε) := by
    rw [← hm']; exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg hm |>.mpr (by linarith)
  obtain ⟨U,hz,hU,hμU⟩ := ({z} : Set X).exists_isOpen_lt_of_lt _ hu
  obtain ⟨t,ht,hsub⟩ := Metric.isOpen_iff.mp hU z (hz (mem_singleton z))
  let r := min (ε/2) (t/4)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hr' : r < ε := lt_of_le_of_lt (min_le_left ..) (by linarith)
  have h3 : 3*r < t := by dsimp [r]; linarith [min_le_right (ε/2) (t/4)]
  have hclosed : closedBall z (3*r) ⊆ U := fun _ hy => hsub (mem_ball.mpr ((mem_closedBall.mp hy).trans_lt h3))
  have upper := eventually_lt_of_limsup_lt ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h
    (isClosed_closedBall (x := z) (ε := 3*r))).trans_lt ((measure_mono hclosed).trans_lt hμU))
  have lower : ∀ᶠ n in atTop, m-ε ≤ (s n : Measure X).real (closedBall z r) := by
    by_cases hmε : 0 < m-ε
    · have hlow : ENNReal.ofReal (m-ε) < (μ : Measure X) {z} := by
        rw [← hm']; exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg hmε.le |>.mpr (by linarith)
      have hl := eventually_lt_of_lt_liminf (hlow.trans_le ((measure_mono
        (singleton_subset_iff.mpr (mem_ball_self hr))).trans
        (ProbabilityMeasure.le_liminf_measure_open_of_tendsto h (isOpen_ball (x := z) (ε := r)))))
      filter_upwards [hl] with n hn
      have h' := ENNReal.toReal_mono (measure_ne_top _ _) (hn.le.trans (measure_mono ball_subset_closedBall))
      rw [ENNReal.toReal_ofReal hmε.le] at h'
      exact h'
    · exact Eventually.of_forall fun _ => (le_of_not_gt hmε).trans ENNReal.toReal_nonneg
  refine ⟨r,hr,hr',?_⟩
  filter_upwards [lower,upper] with n hn hn'
  have hu' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn'.le
  rw [ENNReal.toReal_ofReal (add_nonneg hm he.le)] at hu'
  exact ⟨hn,hu'⟩

/-- Every weak limit admits a subsequence and shrinking closed disks around z
whose inner and outer masses both converge to the mass of z. This also applies to atoms. -/
theorem shrinking_disk_atom_mass {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : ProbabilityMeasure X} {s : ℕ → ProbabilityMeasure X}
    (h : Tendsto s atTop (𝓝 μ)) (z : X) :
    ∃ (φ : ℕ → ℕ) (r : ℕ → ℝ), StrictMono φ ∧ (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
      Tendsto (fun n => (s (φ n) : Measure X).real (closedBall z (r n))) atTop (𝓝 ((μ : Measure X).real {z})) ∧
      Tendsto (fun n => (s (φ n) : Measure X).real (closedBall z (3*r n))) atTop (𝓝 ((μ : Measure X).real {z})) := by
  let ε (k : ℕ) := 1/((k:ℝ)+1)
  have he (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  choose r hr hs H using fun k => atom_window h z (he k)
  choose N hN using fun k => eventually_atTop.mp (H k)
  let φ : ℕ → ℕ := fun n => n + ∑ i ∈ Finset.range (n+1), N i
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun n => by
    dsimp [φ]; rw [Finset.sum_range_succ (n := n+1)]; omega
  have hn (k : ℕ) : N k ≤ φ k := by
    dsimp [φ]; rw [Finset.sum_range_succ]; omega
  have e0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have lo : Tendsto (fun k => (μ : Measure X).real {z} - ε k) atTop (𝓝 ((μ : Measure X).real {z})) := by
    simpa using (tendsto_const_nhds (x := (μ : Measure X).real {z})).sub e0
  have hi : Tendsto (fun k => (μ : Measure X).real {z} + ε k) atTop (𝓝 ((μ : Measure X).real {z})) := by
    simpa using (tendsto_const_nhds (x := (μ : Measure X).real {z})).add e0
  have nest (k : ℕ) : (s (φ k) : Measure X).real (closedBall z (r k)) ≤
      (s (φ k) : Measure X).real (closedBall z (3*r k)) :=
    measureReal_mono (closedBall_subset_closedBall (by linarith [hr k]))
  refine ⟨φ,r,hφ,hr,squeeze_zero (fun k => (hr k).le) (fun k => (hs k).le) e0,?_,?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi (fun k => (hN k _ (hn k)).1)
      (fun k => (nest k).trans (hN k _ (hn k)).2)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi
      (fun k => (hN k _ (hn k)).1.trans (nest k)) (fun k => (hN k _ (hn k)).2)

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceZoomDisks.lean` -/

/-! Shrinking children of an atom inherit the no-four near-extremal estimates. -/

namespace ErdosPinnedDistances
open _root_.Finset _root_.Filter _root_.Set _root_.MeasureTheory Metric
open scoped _root_.Topology _root_.ENNReal
noncomputable section
open Classical

/-- The child consists of raw sites whose normalized position lies in the chosen closed disk. -/
def zoomSites (P : Finset Plane) (o : Plane) (d : ℝ) (z : Plane) (r : ℝ) :=
  P.filter (fun x => dist (normalizeSite o d x) z ≤ r)

theorem zoomSites_raw (P : Finset Plane) (o : Plane) {d : ℝ} (hd : 0 < d) (z : Plane) (r : ℝ) :
    zoomSites P o d z r = P.filter (fun x => dist x (d • z + o) ≤ r*d) := by
  ext x
  simp only [zoomSites,mem_filter,dist_normalizeSite o hd,div_le_iff₀ hd]

/-- At fixed scale the only loss of internal good pairs comes from the threefold shell. -/
theorem zoomSites_exceptional (P : Finset Plane) (hP : NoFourCocircular P) (o : Plane)
    {d : ℝ} (hd : 0 < d) (z : Plane) {r : ℝ} (hr : 0 ≤ r) :
    let Q := zoomSites P o d z r
    let B := zoomSites P o d z (3*r)
    exceptionalPairs Q ≤ exceptionalPairs P + 3*Q.card*((B.card:ℝ)-Q.card) := by
  dsimp only
  rw [zoomSites_raw P o hd z r,zoomSites_raw P o hd z (3*r)]
  let c := d • z + o
  let t := r*d
  let Q := P.filter (fun x => dist x c ≤ t)
  let B := P.filter (fun x => dist x c ≤ 3*t)
  let H := P.filter (fun x => t < dist x c ∧ dist x c ≤ 3*t)
  have sub : Q ⊆ B := by
    intro x hx
    obtain ⟨hP,hx⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hP,hx.trans (by dsimp [t]; linarith [mul_nonneg hr hd.le])⟩
  have eq : H = B \ Q := by
    ext x
    simp only [H,B,Q,mem_filter,Finset.mem_sdiff]
    grind
  have card : (H.card:ℝ) = B.card - Q.card := by
    have h : (H.card : ℝ) + Q.card = B.card := by rw [eq]; exact_mod_cast card_sdiff_add_card_eq_card sub
    linarith
  have cost : exceptionalPairs Q ≤ exceptionalPairs P+3*Q.card*H.card := disk_child_exceptionalPairs P hP c t
  rw [card] at cost
  simpa only [Q,B,c,t,mul_assoc] using cost

/-- Positive relative child mass and a vanishing relative shell suffice to retain
near-extremality, with cardinality and exceptional pairs normalized by the child. -/
theorem nearExtremal_zoomSites {P : ℕ → Finset Plane} (near : NearExtremal P)
    (hp : ∀ n, (P n).Nonempty) (o : ℕ → Plane) (d r : ℕ → ℝ) (hd : ∀ n, 0 < d n)
    (hr : ∀ n, 0 < r n) (z : Plane) {m : ℝ} (hm : 0 < m)
    (inside : Tendsto (fun n => ((zoomSites (P n) (o n) (d n) z (r n)).card:ℝ)/(P n).card) atTop (𝓝 m))
    (outer : Tendsto (fun n => ((zoomSites (P n) (o n) (d n) z (3*r n)).card:ℝ)/(P n).card) atTop (𝓝 m)) :
    NearExtremal (fun n => zoomSites (P n) (o n) (d n) z (r n)) := by
  let Q n := zoomSites (P n) (o n) (d n) z (r n)
  let B n := zoomSites (P n) (o n) (d n) z (3*r n)
  let p n : ℝ := (P n).card
  let q n : ℝ := (Q n).card
  let b n : ℝ := (B n).card
  have pp n : 0 < p n := Nat.cast_pos.mpr (hp n).card_pos
  have iq : Tendsto (fun n => q n/p n) atTop (𝓝 m) := inside
  have ib : Tendsto (fun n => b n/p n) atTop (𝓝 m) := outer
  have pg : Tendsto p atTop atTop := tendsto_natCast_atTop_atTop.comp near.growth
  have qg : Tendsto q atTop atTop := (iq.pos_mul_atTop hm pg).congr fun n => div_mul_cancel₀ _ (pp n).ne'
  have zero : Tendsto (fun n => (exceptionalPairs (P n)/(p n)^2 +
        3*(q n/p n)*(b n/p n-q n/p n))/(q n/p n)^2) atTop (𝓝 0) := by
    have H := (near.exceptional.add ((iq.const_mul 3).mul (ib.sub iq))).div (iq.pow 2) (pow_ne_zero _ hm.ne')
    rw [sub_self,mul_zero,add_zero,zero_div] at H
    exact H.congr fun _ => rfl
  refine ⟨fun n x t => (Finset.card_le_card (filter_subset_filter _ (filter_subset ..))).trans (near.noFour n x t),
    (tendsto_natCast_atTop_iff (R := ℝ)).mp qg,?_⟩
  apply squeeze_zero' _ _ zero
  · exact Eventually.of_forall fun n => by
      apply div_nonneg _ (sq_nonneg _)
      unfold exceptionalPairs
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num
  · filter_upwards [iq.eventually_const_lt hm] with n positive
    have hq : 0 < q n := (div_pos_iff_of_pos_right (pp n)).mp positive
    have cost := zoomSites_exceptional (P n) (near.noFour n) (o n) (hd n) z (hr n).le
    change exceptionalPairs (Q n) ≤ exceptionalPairs (P n)+3*q n*(b n-q n) at cost
    calc
      _ ≤ (exceptionalPairs (P n)+3*q n*(b n-q n))/(q n)^2 :=
        div_le_div_of_nonneg_right cost (sq_nonneg _)
      _ = _ := by field_simp [(pp n).ne',hq.ne']

theorem zoomSites_fraction (P : Finset Plane) (hp : P.Nonempty) (o : Plane) (d : ℝ) (z : Plane) (r : ℝ) :
    (empirical P hp (normalizeSite o d) : Measure Plane).real (closedBall z r) =
      ((zoomSites P o d z r).card:ℝ)/P.card := by
  rw [Measure.real,empirical_apply _ _ _ _ isClosed_closedBall.measurableSet,ENNReal.toReal_div]
  rfl

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceCarrierRecords.lean` -/

/-! Density points and dyadic record scales for the localization in Appendix C. -/

namespace ErdosPinnedDistances
open Metric _root_.MeasureTheory _root_.Set _root_.Filter _root_.Finset
open scoped _root_.Topology _root_.ENNReal
noncomputable section
/-- Differentiating planar Lebesgue measure with respect to the site law gives a
quadratic lower bound at almost every site. This yields cubic record scores diverging
at least geometrically on dyadic scales. -/
theorem ae_ball_quadratic_lower (μ : Measure Plane) [IsFiniteMeasure μ] :
    ∀ᵐ a ∂μ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
      c*r^2 ≤ μ.real (closedBall a r) := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv volume μ, Measure.rnDeriv_lt_top volume μ,
    μ.support_mem_ae] with a hder hfin ha
  let K := (volume.rnDeriv μ a).toReal + 1
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨Real.pi/K,div_pos Real.pi_pos hK,?_⟩
  have conv := (ENNReal.continuousAt_toReal hfin.ne).tendsto.comp hder
  have above := conv.eventually_le_const (show (volume.rnDeriv μ a).toReal < K by dsimp [K]; linarith)
  filter_upwards [above,self_mem_nhdsWithin] with r hh hr
  have hr' : 0 < r := hr
  have hpos : 0 < μ.real (closedBall a r) := ENNReal.toReal_pos
    ((μ.mem_support_iff_forall a).mp ha _ (closedBall_mem_nhds _ hr')).ne' (measure_ne_top _ _)
  change (volume (closedBall a r) / μ (closedBall a r)).toReal ≤ K at hh
  rw [EuclideanSpace.volume_closedBall_fin_two,ENNReal.toReal_div,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal hr'.le,ENNReal.toReal_ofReal Real.pi_pos.le] at hh
  have div := (div_le_iff₀ hpos).mp hh
  apply (mul_le_mul_iff_left₀ hK).mp
  calc
    _ = r^2*Real.pi := by field_simp
    _ ≤ _ := by simpa only [mul_comm K] using div

def recordScale (μ : Measure Plane) (a : Plane) (R : ℝ) : Prop :=
  0 < R ∧ ∀ j : ℕ, μ.real (closedBall a ((2:ℝ)^j*R)) ≤
    ((2:ℝ)^j)^3*μ.real (closedBall a R)

/-- Arbitrarily small record radii simultaneously control every larger dyadic ball.
Only finitely many radii enter the choice of any particular record. -/
theorem small_dyadic_record (μ : Measure Plane) [IsFiniteMeasure μ] (a : Plane) {c : ℝ} (hc : 0 < c)
    (lower : ∀ᶠ r in 𝓝[>] (0:ℝ), c*r^2 ≤ μ.real (closedBall a r))
    {ε : ℝ} (hε : 0 < ε) : ∃ R, R < ε ∧ recordScale μ a R := by
  let P := fun n : ℕ => (2:ℝ)^n
  let R := fun n => (P n)⁻¹
  let b := fun n => μ.real (closedBall a (R n))
  let f := fun n => b n*(P n)^3
  have ppos (n) : 0 < P n := by dsimp [P]; positivity
  have rpos (n) : 0 < R n := inv_pos.mpr (ppos n)
  have top : Tendsto P atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have rlim : Tendsto R atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_inv_atTop_zero.comp top,Eventually.of_forall rpos⟩
  have flow : ∀ M : ℝ, ∃ n, M < f n := by
    intro M
    obtain ⟨n,h₁,h₂⟩ := ((rlim.eventually lower).and (top.eventually (eventually_gt_atTop (M/c)))).exists
    change c*(P n)⁻¹^2 ≤ b n at h₁
    have hx := mul_le_mul_of_nonneg_right h₁ (pow_nonneg (ppos n).le 3)
    have hs : c*(P n)⁻¹^2*(P n)^3=c*P n := by field_simp
    rw [hs] at hx
    exact ⟨n,((div_lt_iff₀ hc).mp h₂).trans_le (by simpa only [mul_comm c] using hx)⟩
  obtain ⟨n₀,hn₀⟩ := (rlim.mono_right nhdsWithin_le_nhds).eventually_lt_const hε |>.exists
  let M := μ.real Set.univ
  have bm (n) : b n ≤ M := measureReal_mono (subset_univ _)
  obtain ⟨n,hn⟩ := flow (M*(P n₀)^3)
  obtain ⟨k,hk,best⟩ := exists_max_image (range (n+1)) f (by simp)
  have hmax : M*(P n₀)^3 < f k := hn.trans_le (best n (by simp))
  have kbig : n₀ < k := by
    by_contra! h
    have hp : P k ≤ P n₀ := pow_le_pow_right₀ (by norm_num) h
    exact hmax.not_ge (mul_le_mul (bm k) (pow_le_pow_left₀ (ppos k).le hp 3)
      (pow_nonneg (ppos k).le 3) ENNReal.toReal_nonneg)
  have score : M ≤ f k := by
    have hp : 1 ≤ (P n₀)^3 := one_le_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    exact (le_mul_of_one_le_right ENNReal.toReal_nonneg hp).trans hmax.le
  have small : R k ≤ R n₀ := (inv_le_inv₀ (ppos k) (ppos n₀)).mpr (pow_le_pow_right₀ (by norm_num) kbig.le)
  refine ⟨R k,small.trans_lt hn₀,rpos k,?_⟩
  intro j
  by_cases hj : j ≤ k
  · let l := k-j
    have he : l+j=k := Nat.sub_add_cancel hj
    have ph : P k = P l*P j := by change (2:ℝ)^k = 2^l*2^j; rw [← pow_add,he]
    have rad : (2:ℝ)^j*R k = R l := by
      change P j*(P k)⁻¹=(P l)⁻¹; rw [ph]; field_simp [(ppos l).ne',(ppos j).ne']
    have compare := best l (mem_range.mpr (by dsimp [l]; have := mem_range.mp hk; omega))
    rw [rad]
    change b l ≤ (P j)^3*b k
    apply (mul_le_mul_iff_left₀ (pow_pos (ppos l) 3)).mp
    change b l*(P l)^3 ≤ b k*(P k)^3 at compare
    rw [ph] at compare
    nlinarith only [compare]
  · have hp : P k ≤ P j := pow_le_pow_right₀ (by norm_num) (le_of_lt (lt_of_not_ge hj))
    exact (measureReal_mono (subset_univ _) : μ.real _ ≤ M).trans (score.trans (by
      change b k*(P k)^3 ≤ (P j)^3*b k
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ppos k).le hp 3) ENNReal.toReal_nonneg))

/-- Every positive-mass measurable graph piece has a point at which cubic record
scales coexist with arbitrarily good relative density in any fixed larger ball. -/
theorem dense_record_point (μ : Measure Plane) [IsFiniteMeasure μ]
    {H : Set Plane} (hH : MeasurableSet H) (positive : μ H ≠ 0) :
    ∃ a ∈ H, ∀ M ε : ℝ, 0 < M → 0 < ε → ∃ R, recordScale μ a R ∧
      0 < μ.real (closedBall a R) ∧
      μ.real (closedBall a (M*R) \ H) ≤ ε*μ.real (closedBall a (M*R)) := by
  have ae := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet μ hH.compl
  have suppAE : ∀ᵐ x ∂μ, x ∈ μ.support := μ.support_mem_ae
  have many := ((ae_ball_quadratic_lower μ).and (suppAE.and ae)).filter_mono
    (ae_mono (μ.restrict_le_self (s := H)))
  obtain ⟨a,ha,⟨c,hc,hquad⟩,supp,den⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae positive many
  simp [ha] at den
  have ballpos (r) (hr : 0 < r) : 0 < μ.real (closedBall a r) := ENNReal.toReal_pos
    ((μ.mem_support_iff_forall a).mp supp _ (closedBall_mem_nhds _ hr)).ne' (measure_ne_top _ _)
  refine ⟨a,ha,?_⟩
  intro M ε hM hε
  have conv := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp den
  have close := conv.eventually_le_const (by simpa only [ENNReal.toReal_zero] using hε)
  obtain ⟨b,hb,inside⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp close
  obtain ⟨R,hR,rec⟩ := small_dyadic_record μ a hc hquad (div_pos hb hM)
  refine ⟨R,rec,ballpos _ rec.1,?_⟩
  have hr : 0 < M*R := mul_pos hM rec.1
  have hi := inside (show M*R ∈ Ioo 0 b from ⟨hr,by linarith only [(lt_div_iff₀ hM).mp hR]⟩)
  change (μ (Hᶜ ∩ closedBall a (M*R)) / μ (closedBall a (M*R))).toReal ≤ ε at hi
  rw [ENNReal.toReal_div] at hi
  have hs : Hᶜ ∩ closedBall a (M*R) = closedBall a (M*R) \ H := by ext; simp [and_comm]
  rw [hs] at hi
  exact (div_le_iff₀ (ballpos _ hr)).mp hi

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceIncidenceLocalization.lean` -/

/-! The normalization of the weighted four-site law in Appendix C. -/

namespace ErdosPinnedDistances
open Metric _root_.MeasureTheory _root_.Set _root_.Finset
noncomputable section
open Classical

/-- The limiting law of a finite pin together with its three finite bases. Its site
measure may be a subprobability when some mass escapes in the normalization. -/
structure CarrierPinLaw {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (μ : Measure Plane) where
  pin : Ω → Plane
  base : Fin 3 → Ω → Plane
  pin_meas : Measurable pin
  base_meas : ∀ i, Measurable (base i)
  rectangle : ∀ (i : Fin 3) (s t : Set Plane), MeasurableSet s → MeasurableSet t →
    ν.real {ω | pin ω ∈ s ∧ base i ω ∈ t} = μ.real s * μ.real t
  radial : ∀ᵐ ω ∂ν, ∀ i, dist (pin ω) (base 0 ω) = dist (pin ω) (base i ω)

/-- A fixed continuous cutoff with the plateau and support in the written proof. -/
def carrierCut (t : ℝ) : ℝ := min 1 (max 0 (2-2*t))

theorem carrierCut_continuous : Continuous carrierCut := by unfold carrierCut; fun_prop

theorem carrierCut_nonneg (t : ℝ) : 0 ≤ carrierCut t :=
  le_min zero_le_one (le_max_left ..)

theorem carrierCut_le_one (t : ℝ) : carrierCut t ≤ 1 := min_le_left ..

theorem carrierCut_plateau {t : ℝ} (h : t ≤ 1/2) : carrierCut t = 1 := by
  unfold carrierCut
  exact min_eq_left ((show (1:ℝ) ≤ 2-2*t by linarith).trans (le_max_right ..))

theorem carrierCut_zero {t : ℝ} (h : 1 ≤ t) : carrierCut t = 0 := by
  unfold carrierCut
  rw [max_eq_left (by linarith),min_eq_right zero_le_one]

/-- At the fixed radius ratio 1/100, one piece of fixed relative mass in a ball
has sufficiently small diameter for the weight to be constant in its cutoff factor. -/
theorem positive_cell_in_ball :
    ∃ d : ℝ, 0 < d ∧ ∀ (μ : Measure Plane) [IsFiniteMeasure μ] (a : Plane) (R : ℝ),
      0 < R → ∃ S : Set Plane, MeasurableSet S ∧ S ⊆ closedBall a R ∧
        (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ R/200) ∧
        d*μ.real (closedBall a R) ≤ μ.real S := by
  obtain ⟨T,_,hT,cover⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0:Plane) 1) (show (0:ℝ) < 1/500 by norm_num)
  let F := hT.toFinset
  have hF : F.Nonempty := by
    obtain ⟨x,hx,_⟩ := mem_iUnion₂.mp (cover (mem_closedBall_self (by norm_num)))
    exact ⟨x,hT.mem_toFinset.mpr hx⟩
  have hcard : (0:ℝ) < F.card := by exact_mod_cast hF.card_pos
  refine ⟨(F.card:ℝ)⁻¹,inv_pos.mpr hcard,?_⟩
  intro μ _ a R hR
  let B := closedBall a R
  let f := fun x : Plane => R⁻¹ • (x-a)
  let S := fun z : Plane => B ∩ f ⁻¹' ball z (1/500)
  have distf (x y : Plane) : dist (f x) (f y) = R⁻¹ * dist x y := by
    dsimp only [f]
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),dist_eq_norm,dist_eq_norm x y]
    congr 2
    abel
  have cov : B ⊆ ⋃ z ∈ F, S z := by
    intro x hx
    have h : f x ∈ closedBall (0:Plane) 1 := by
      have hfa : f a = 0 := by simp [f]
      rw [mem_closedBall,← hfa,distf,← div_eq_inv_mul,div_le_iff₀ hR,one_mul]
      exact hx
    obtain ⟨z,hz,hz'⟩ := mem_iUnion₂.mp (cover h)
    exact mem_iUnion₂.mpr ⟨z,hT.mem_toFinset.mpr hz,hx,hz'⟩
  have sm : ∑ _z ∈ F, (F.card : ℝ)⁻¹*μ.real B ≤ ∑ z ∈ F, μ.real (S z) := by
    simp only [sum_const,nsmul_eq_mul,← mul_assoc,mul_inv_cancel₀ hcard.ne',one_mul]
    exact (measureReal_mono cov (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le F S)
  obtain ⟨z,_,hz⟩ := exists_le_of_sum_le hF sm
  refine ⟨S z,isClosed_closedBall.measurableSet.inter ((isOpen_ball.measurableSet).preimage
    (show Continuous f by dsimp [f]; fun_prop).measurable),inter_subset_left,?_,hz⟩
  intro x hx y hy
  have dx : dist (f x) z < 1/500 := hx.2
  have dy : dist (f y) z < 1/500 := hy.2
  have dd := dist_triangle_right (f x) (f y) z
  rw [distf,← div_eq_inv_mul] at dd
  have h : dist x y / R ≤ 1/200 := by linarith
  have := (div_le_iff₀ hR).mp h
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Plane} {ν : Measure Ω}

/-- The scalar weight of a radial four-site sample. -/
def CarrierPinLaw.weight (L : CarrierPinLaw ν μ) (a : Plane) (R : ℝ) (ω : Ω) : ℝ :=
  carrierWeight a R (1/100) carrierCut (L.pin ω) (L.base 0 ω)

theorem CarrierPinLaw.weight_le_exp (L : CarrierPinLaw ν μ) (a : Plane) (R : ℝ) (ω : Ω) :
    L.weight a R ω ≤ Real.exp (-(dist (L.pin ω) a/R)) := by
  simpa [CarrierPinLaw.weight,carrierWeight] using
    mul_le_mul_of_nonneg_left (carrierCut_le_one (dist (L.pin ω) (L.base 0 ω)/((1/100)*R)))
      (Real.exp_pos (-(dist (L.pin ω) a/R))).le

theorem CarrierPinLaw.weight_le_one (L : CarrierPinLaw ν μ) (a : Plane) {R : ℝ} (hR : 0 < R)
    (ω : Ω) : L.weight a R ω ≤ 1 := (L.weight_le_exp a R ω).trans <|
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg dist_nonneg hR.le))

theorem CarrierPinLaw.radius_of_positive (L : CarrierPinLaw ν μ) (a : Plane) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ ω ∂ν, 0 < L.weight a R ω → ∀ i, dist (L.pin ω) (L.base i ω) ≤ R := by
  filter_upwards [L.radial] with ω hω
  intro hpos i
  rw [← hω i]
  by_contra! h
  have large : 1 ≤ dist (L.pin ω) (L.base 0 ω)/((1/100)*R) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [CarrierPinLaw.weight,carrierWeight,carrierCut_zero large,mul_zero] at hpos
  exact (lt_irrefl 0) hpos

/-- The unnormalized weighted four-site law. -/
def CarrierPinLaw.weighted (L : CarrierPinLaw ν μ) (a : Plane) (R : ℝ) : Measure Ω :=
  ν.withDensity (fun ω => ENNReal.ofReal (L.weight a R ω))

theorem CarrierPinLaw.weighted_le (L : CarrierPinLaw ν μ) (a : Plane) {R : ℝ} (hR : 0 < R) :
    L.weighted a R ≤ ν := by
  calc
    _ ≤ ν.withDensity (fun _ => 1) := withDensity_mono <| ae_of_all _ fun ω =>
      (ENNReal.ofReal_le_ofReal (L.weight_le_one a hR ω)).trans_eq (by simp)
    _ = _ := by simp

/-- Quantitative normalization uniform in the site law and in the center and radius. -/
theorem carrier_normalization_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Plane) [IsFiniteMeasure μ]
      (ν : Measure Ω) [IsFiniteMeasure ν] (L : CarrierPinLaw ν μ) (a : Plane) (R : ℝ),
      0 < R → c*(μ.real (closedBall a R))^2 ≤ (L.weighted a R).real univ := by
  obtain ⟨d,hd,hcell⟩ := positive_cell_in_ball
  refine ⟨Real.exp (-1)*d^2,by positivity,?_⟩
  intro Ω _ μ _ ν _ L a R hR
  obtain ⟨S,hS,hsub,diam,cell⟩ := hcell μ a R hR
  let E : Set Ω := {ω | L.pin ω ∈ S ∧ L.base 0 ω ∈ S}
  have hE : MeasurableSet E := (hS.preimage L.pin_meas).inter (hS.preimage (L.base_meas 0))
  have bound : ENNReal.ofReal (Real.exp (-1)) * ν E ≤ L.weighted a R univ := by
    rw [CarrierPinLaw.weighted,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← setLIntegral_const,← lintegral_indicator hE]
    apply lintegral_mono
    intro ω
    by_cases hx : ω ∈ E
    · rw [indicator_of_mem hx]
      apply ENNReal.ofReal_le_ofReal
      have dp := diam _ hx.1 _ hx.2
      have dt : dist (L.pin ω) (L.base 0 ω)/((1/100)*R) ≤ 1/2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      rw [CarrierPinLaw.weight,carrierWeight,carrierCut_plateau dt,mul_one]
      apply Real.exp_le_exp.mpr
      have := (div_le_one hR).mpr (mem_closedBall.mp (hsub hx.1))
      linarith
    · simp [indicator_of_notMem hx]
  have := isFiniteMeasure_of_le ν (L.weighted_le a hR)
  have realbound := ENNReal.toReal_mono (measure_ne_top _ _) bound
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le] at realbound
  change Real.exp (-1) * ν.real E ≤ (L.weighted a R).real univ at realbound
  rw [show ν.real E = _ from L.rectangle 0 S S hS hS] at realbound
  have sq := pow_le_pow_left₀ (mul_nonneg hd.le measureReal_nonneg) cell 2
  calc
    _ = Real.exp (-1)*(d*μ.real (closedBall a R))^2 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left sq (Real.exp_pos _).le).trans (by simpa [pow_two] using realbound)

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceIncidenceLocalizationTail.lean` -/

/-! Dyadic shell estimates for the localized pin law. -/

namespace ErdosPinnedDistances
open Metric _root_.MeasureTheory _root_.Set _root_.Filter
noncomputable section
open Classical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Plane} {ν : Measure Ω}
variable [IsFiniteMeasure ν]

/-- A bounded positive weight supported inside a cylinder transfers its unweighted
rectangle bound to the original event. -/
theorem CarrierPinLaw.weighted_bound (L : CarrierPinLaw ν μ) (a : Plane) (R : ℝ)
    {A E : Set Ω} (hA : MeasurableSet A) (hE : MeasurableSet E) {c : ℝ} (hc : 0 ≤ c)
    (bound : ∀ᵐ ω ∂ν, ω ∈ A → 0 < L.weight a R ω → ω ∈ E ∧ L.weight a R ω ≤ c) :
    (L.weighted a R).real A ≤ c*ν.real E := by
  have h : L.weighted a R A ≤ ENNReal.ofReal c * ν E := by
    rw [CarrierPinLaw.weighted,withDensity_apply _ hA,← setLIntegral_const,
      ← lintegral_indicator hE,← lintegral_indicator hA]
    apply lintegral_mono_ae
    filter_upwards [bound] with ω hω
    by_cases h1 : ω ∈ A
    · rw [indicator_of_mem h1]
      by_cases hw : 0 < L.weight a R ω
      · obtain ⟨h2,h3⟩ := hω h1 hw
        rw [indicator_of_mem h2]
        exact ENNReal.ofReal_le_ofReal h3
      · rw [ENNReal.ofReal_of_nonpos (le_of_not_gt hw)]
        exact zero_le
    · rw [indicator_of_notMem h1]
      exact zero_le
  have u := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h
  simpa [Measure.real,ENNReal.toReal_ofReal hc] using u

private theorem exp_shell (j : ℕ) (m : ℝ) :
    Real.exp (-((2:ℝ)^j))*(((2:ℝ)^(j+2))^3*m)^2 ≤
      20643840*(1/2:ℝ)^j*m^2 := by
  let t := (2:ℝ)^j
  have ht : 0 < t := by dsimp [t]; positivity
  have h := Real.pow_div_factorial_le_exp t ht.le 7
  norm_num at h
  have epos := Real.exp_pos t
  have hh : Real.exp (-t) ≤ 5040/t^7 := by
    rw [Real.exp_neg,← one_div,div_le_div_iff₀ epos (pow_pos ht 7)]
    linarith
  calc
    _ ≤ (5040/t^7)*(((2:ℝ)^(j+2))^3*m)^2 := mul_le_mul_of_nonneg_right hh (sq_nonneg _)
    _ = _ := by
      rw [pow_add,one_div,inv_pow]
      change 5040 / t^7 * ((t*2^2)^3*m)^2 = 20643840*t⁻¹*m^2
      field_simp
      ring

/-- Product independence on a single pin–base marginal bounds one dyadic shell.
The cubic record estimate is applied separately to its two coordinates. -/
theorem CarrierPinLaw.dyadic_shell (L : CarrierPinLaw ν μ) (a : Plane) {R : ℝ}
    (record : recordScale μ a R) (j : ℕ) :
    (L.weighted a R).real {ω | (2:ℝ)^j*R ≤ dist (L.pin ω) a ∧
      dist (L.pin ω) a ≤ (2:ℝ)^(j+1)*R} ≤
      20643840*(1/2:ℝ)^j*(μ.real (closedBall a R))^2 := by
  let B := closedBall a ((2:ℝ)^(j+2)*R)
  let A := {ω | (2:ℝ)^j*R ≤ dist (L.pin ω) a ∧ dist (L.pin ω) a ≤ (2:ℝ)^(j+1)*R}
  let E := {ω | L.pin ω ∈ B ∧ L.base 0 ω ∈ B}
  have hA : MeasurableSet A := (measurableSet_le measurable_const (L.pin_meas.dist measurable_const)).inter
    (measurableSet_le (L.pin_meas.dist measurable_const) measurable_const)
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hE : MeasurableSet E := (hB.preimage L.pin_meas).inter (hB.preimage (L.base_meas 0))
  have b := L.weighted_bound a R hA hE (Real.exp_pos (-((2:ℝ)^j))).le (by
    filter_upwards [L.radius_of_positive a record.1] with ω hrad
    intro hω hw
    obtain ⟨hlo,hhi⟩ := hω
    have pg : R ≤ (2:ℝ)^(j+1)*R := le_mul_of_one_le_left record.1.le (one_le_pow₀ (by norm_num))
    have hit : dist (L.pin ω) a + R ≤ (2:ℝ)^(j+2)*R := by
      rw [show j+2=j+1+1 by omega,pow_succ]
      linarith
    refine ⟨⟨?_,?_⟩,(L.weight_le_exp a R ω).trans (Real.exp_le_exp.mpr ?_)⟩
    · exact mem_closedBall.mpr (by linarith [record.1])
    · have tri := dist_triangle (L.base 0 ω) (L.pin ω) a
      rw [dist_comm (L.base 0 ω) (L.pin ω)] at tri
      exact mem_closedBall.mpr (by linarith [hrad hw 0])
    · have := (le_div_iff₀ record.1).mpr hlo
      linarith)
  rw [show ν.real E = _ from L.rectangle 0 B B hB hB] at b
  have growth : μ.real B ≤ ((2:ℝ)^(j+2))^3*μ.real (closedBall a R) := record.2 (j+2)
  calc
    _ ≤ _ := b
    _ ≤ Real.exp (-((2:ℝ)^j))*(((2:ℝ)^(j+2))^3*μ.real (closedBall a R))^2 := by
      rw [← sq]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ measureReal_nonneg growth 2) (Real.exp_pos _).le
    _ ≤ _ := exp_shell j _

/-- The exponential radial factor makes the total mass beyond the kth record shell
uniformly negligible compared to the square of the original ball mass. -/
theorem CarrierPinLaw.dyadic_tail (L : CarrierPinLaw ν μ) (a : Plane) {R : ℝ}
    (record : recordScale μ a R) (k : ℕ) :
    (L.weighted a R).real {ω | (2:ℝ)^k*R < dist (L.pin ω) a} ≤
      41287680*(1/2:ℝ)^k*(μ.real (closedBall a R))^2 := by
  let W := L.weighted a R
  have : IsFiniteMeasure W := isFiniteMeasure_of_le ν (L.weighted_le a record.1)
  let T := fun j : ℕ => {ω | (2:ℝ)^(k+j)*R ≤ dist (L.pin ω) a ∧
    dist (L.pin ω) a ≤ (2:ℝ)^((k+j)+1)*R}
  let C := 20643840*(1/2:ℝ)^k*(μ.real (closedBall a R))^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have cov : {ω | (2:ℝ)^k*R < dist (L.pin ω) a} ⊆ ⋃ j, T j := by
    intro ω hω
    have pos : 0 < (2:ℝ)^k*R := mul_pos (by positivity) record.1
    obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near (show 1 ≤ dist (L.pin ω) a/((2:ℝ)^k*R) by
      rw [le_div_iff₀ pos,one_mul]
      exact le_of_lt hω) (show (1:ℝ)<2 by norm_num)
    refine mem_iUnion.mpr ⟨j,?_,?_⟩
    · calc
        (2:ℝ)^(k+j)*R = 2^j*(2^k*R) := by rw [pow_add]; ring
        _ ≤ _ := (le_div_iff₀ pos).mp hj
    · calc
        _ ≤ (2:ℝ)^(j+1)*(2^k*R) := ((div_lt_iff₀ pos).mp hj').le
        _ = _ := by simp only [pow_add]; ring
  have mass (j : ℕ) : W (T j) ≤ ENNReal.ofReal (C*(1/2:ℝ)^j) := by
    rw [← ofReal_measureReal (μ := W) (s := T j) (measure_ne_top _ _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      W.real (T j) ≤ _ := L.dyadic_shell a record (k+j)
      _ = _ := by dsimp [C]; rw [pow_add]; ring
  have series := (summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (1/2:ℝ)<1 by norm_num)).mul_left C
  have main : W {ω | (2:ℝ)^k*R < dist (L.pin ω) a} ≤ ENNReal.ofReal (C*2) := calc
    _ ≤ W (⋃ j, T j) := measure_mono cov
    _ ≤ _ := measure_iUnion_le T
    _ ≤ ∑' j, ENNReal.ofReal (C*(1/2:ℝ)^j) := ENNReal.tsum_le_tsum mass
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg hC (by positivity)) series,
        tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
  have realbound := ENNReal.toReal_mono ENNReal.ofReal_ne_top main
  rw [ENNReal.toReal_ofReal (mul_nonneg hC (by norm_num))] at realbound
  exact realbound.trans_eq (by dsimp [C]; ring)

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceIncidenceLocalizationDensity.lean` -/

/-! Simultaneous concentration of all four weighted coordinates on a dense graph piece. -/

namespace ErdosPinnedDistances
open Metric _root_.MeasureTheory _root_.Set _root_.Filter _root_.Finset
noncomputable section
open Classical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Plane} {ν : Measure Ω}
variable [IsFiniteMeasure ν]

/-- A limiting circle misses the chosen graph piece in at least one of its four labels. -/
def CarrierPinLaw.outside (L : CarrierPinLaw ν μ) (H : Set Plane) : Set Ω :=
  {ω | L.pin ω ∉ H ∨ ∃ i, L.base i ω ∉ H}

theorem CarrierPinLaw.central_error (L : CarrierPinLaw ν μ) (a : Plane) {R : ℝ}
    (record : recordScale μ a R) (k : ℕ) {H : Set Plane} (hH : MeasurableSet H) :
    (L.weighted a R).real (L.outside H) ≤
      41287680*(1/2:ℝ)^k*(μ.real (closedBall a R))^2 +
      4*μ.real (closedBall a ((2:ℝ)^(k+1)*R))*μ.real (closedBall a ((2:ℝ)^(k+1)*R) \ H) := by
  let W := L.weighted a R
  have : IsFiniteMeasure W := isFiniteMeasure_of_le ν (L.weighted_le a record.1)
  let B := closedBall a ((2:ℝ)^(k+1)*R)
  let N := L.pin ⁻¹' closedBall a ((2:ℝ)^k*R)
  let P := N ∩ L.pin ⁻¹' Hᶜ
  let Q := fun i => N ∩ L.base i ⁻¹' Hᶜ
  let T := {ω | (2:ℝ)^k*R < dist (L.pin ω) a}
  have hN : MeasurableSet N := isClosed_closedBall.measurableSet.preimage L.pin_meas
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have loc : ∀ᵐ ω ∂ν, ω ∈ N → 0 < L.weight a R ω → L.pin ω ∈ B ∧ ∀ i, L.base i ω ∈ B := by
    filter_upwards [L.radius_of_positive a record.1] with ω hr
    intro hn hw
    have hn' := mem_closedBall.mp hn
    have rlo : R ≤ (2:ℝ)^k*R := le_mul_of_one_le_left record.1.le (one_le_pow₀ (by norm_num))
    have sz : dist (L.pin ω) a + R ≤ (2:ℝ)^(k+1)*R := by rw [pow_succ]; linarith
    refine ⟨mem_closedBall.mpr (by linarith [record.1]),?_⟩
    intro i
    have tri := dist_triangle (L.base i ω) (L.pin ω) a
    rw [dist_comm (L.base i ω) (L.pin ω)] at tri
    exact mem_closedBall.mpr (by linarith [hr hw i])
  have pinErr : W.real P ≤ μ.real B * μ.real (B \ H) := by
    have b := L.weighted_bound a R (hN.inter (hH.compl.preimage L.pin_meas))
      (((hB.diff hH).preimage L.pin_meas).inter (hB.preimage (L.base_meas 0))) zero_le_one (by
        filter_upwards [loc] with ω hω
        rintro ⟨hn,hout⟩ hw
        obtain ⟨hp,hb⟩ := hω hn hw
        exact ⟨⟨⟨hp,hout⟩,hb 0⟩,L.weight_le_one a record.1 ω⟩)
    rw [show ν.real ((L.pin ⁻¹' (B \ H)) ∩ (L.base 0 ⁻¹' B)) = _ from L.rectangle 0 _ _ (hB.diff hH) hB,
      one_mul,mul_comm] at b
    exact b
  have baseErr (i : Fin 3) : W.real (Q i) ≤ μ.real B * μ.real (B \ H) := by
    have b := L.weighted_bound a R (hN.inter (hH.compl.preimage (L.base_meas i)))
      ((hB.preimage L.pin_meas).inter ((hB.diff hH).preimage (L.base_meas i))) zero_le_one (by
        filter_upwards [loc] with ω hω
        rintro ⟨hn,hout⟩ hw
        obtain ⟨hp,hb⟩ := hω hn hw
        exact ⟨⟨hp,⟨hb i,hout⟩⟩,L.weight_le_one a record.1 ω⟩)
    rw [show ν.real ((L.pin ⁻¹' B) ∩ (L.base i ⁻¹' (B \ H))) = _ from L.rectangle i _ _ hB (hB.diff hH),
      one_mul] at b
    exact b
  have cov : L.outside H ⊆ T ∪ (P ∪ ⋃ i, Q i) := by
    intro ω hω
    by_cases hn : ω ∈ N
    · right
      obtain hp | ⟨i,hi⟩ := hω
      · exact Or.inl ⟨hn,hp⟩
      · exact Or.inr (mem_iUnion.mpr ⟨i,hn,hi⟩)
    · left
      change (2:ℝ)^k*R < dist (L.pin ω) a
      change ¬ dist (L.pin ω) a ≤ (2:ℝ)^k*R at hn
      exact lt_of_not_ge hn
  have baseSum : W.real (⋃ i, Q i) ≤ 3*(μ.real B * μ.real (B \ H)) := calc
    _ ≤ ∑ i, W.real (Q i) := measureReal_iUnion_fintype_le Q
    _ ≤ ∑ _i : Fin 3, μ.real B * μ.real (B \ H) := sum_le_sum fun i _ => baseErr i
    _ = _ := by simp
  have a1 := (measureReal_mono (μ := W) cov (measure_ne_top _ _)).trans (measureReal_union_le T _)
  have a2 := measureReal_union_le (μ := W) P (⋃ i, Q i)
  have a3 : W.real T ≤ _ := L.dyadic_tail a record k
  change W.real (L.outside H) ≤ _ + 4*μ.real B*μ.real (B \ H)
  linarith

variable [IsFiniteMeasure μ]

/-- A positive-mass measurable graph piece captures an arbitrarily large proportion
of the weighted law simultaneously in the pin and all three bases. -/
theorem CarrierPinLaw.localize_on (L : CarrierPinLaw ν μ) {H : Set Plane} (hH : MeasurableSet H)
    (hpos : μ H ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ H, ∃ R, recordScale μ a R ∧ 0 < (L.weighted a R).real univ ∧
      (L.weighted a R).real (L.outside H) ≤ ε*(L.weighted a R).real univ := by
  obtain ⟨c,hc,lower⟩ := carrier_normalization_lower
  obtain ⟨a,ha,dense⟩ := dense_record_point μ hH hpos
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (1/2:ℝ) < 1 by norm_num)).const_mul (41287680:ℝ)
  rw [mul_zero] at hlim
  obtain ⟨k,hk⟩ := (hlim.eventually_le_const (show 0 < ε*c/2 by positivity)).exists
  let M := (2:ℝ)^(k+1)
  have hM : 0 < M := by dsimp [M]; positivity
  let δ := ε*c/(8*M^6)
  have hδ : 0 < δ := div_pos (mul_pos hε hc) (by positivity)
  obtain ⟨R,record,hm,den⟩ := dense M δ hM hδ
  let B := closedBall a (M*R)
  let m := μ.real (closedBall a R)
  have hmass : μ.real B ≤ M^3*m := record.2 (k+1)
  have norm : c*m^2 ≤ (L.weighted a R).real univ := lower μ ν L a R record.1
  refine ⟨a,ha,R,record,lt_of_lt_of_le (mul_pos hc (sq_pos_of_pos hm)) norm,?_⟩
  have central : 4*μ.real B*μ.real (B \ H) ≤ (ε*c/2)*m^2 := calc
    _ ≤ 4*μ.real B*(δ*μ.real B) := mul_le_mul_of_nonneg_left den (by positivity)
    _ = 4*δ*(μ.real B)^2 := by ring
    _ ≤ 4*δ*(M^3*m)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ measureReal_nonneg hmass 2) (by positivity)
    _ = _ := by dsimp [δ]; field_simp; ring
  have e := L.central_error a record k hH
  change (L.weighted a R).real (L.outside H) ≤ 41287680*(1/2:ℝ)^k*m^2+4*μ.real B*μ.real (B \ H) at e
  calc
    _ ≤ _ := e
    _ ≤ ε*c/2*m^2 + ε*c/2*m^2 := add_le_add (mul_le_mul_of_nonneg_right hk (sq_nonneg _)) central
    _ = ε*(c*m^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left norm hε.le

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceIncidenceWeightExtension.lean` -/

/-! The Appendix C weight extends continuously to both compactified coordinates. -/

namespace ErdosPinnedDistances
open _root_.Filter _root_.Topology
noncomputable section

private def compactEnvelope (a : Plane) (R : ℝ) : OnePoint Plane → ℝ
  | OnePoint.infty => 0
  | OnePoint.some x => Real.exp (-(dist x a/R))

private theorem envelope_continuous (a : Plane) {R : ℝ} (hR : 0 < R) :
    Continuous (compactEnvelope a R) := by
  rw [OnePoint.continuous_iff,coclosedCompact_eq_cocompact]
  exact ⟨Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_dist_right_cocompact_atTop a).atTop_div_const hR),by
      change Continuous (fun x : Plane => Real.exp (-(dist x a/R)))
      fun_prop⟩

/-- Extend the localization weight by zero whenever a pin or a base escapes. -/
def compactCarrierWeight (a : Plane) (R τ : ℝ) (ψ : ℝ → ℝ) :
    OnePoint Plane × OnePoint Plane → ℝ
  | (OnePoint.some x,OnePoint.some y) => carrierWeight a R τ ψ x y
  | _ => 0

theorem continuous_compactCarrierWeight (a : Plane) {R τ : ℝ} (hR : 0 < R) (hτ : 0 < τ)
    {ψ : ℝ → ℝ} (hc : Continuous ψ) (lo : ∀ t, 0 ≤ ψ t) (hi : ∀ t, ψ t ≤ 1)
    (hs : ∀ t, 1 ≤ t → ψ t = 0) :
    Continuous (compactCarrierWeight a R τ ψ) := by
  let W := compactCarrierWeight a R τ ψ
  have hn (s : OnePoint Plane × OnePoint Plane) : 0 ≤ W s := by
    obtain ⟨x,y⟩ := s
    cases x <;> cases y
    all_goals first | exact le_rfl | exact mul_nonneg (Real.exp_pos _).le (lo _)
  have pin (s : OnePoint Plane × OnePoint Plane) : W s ≤ compactEnvelope a R s.1 := by
    obtain ⟨x,y⟩ := s
    cases x <;> cases y
    all_goals first | exact le_rfl | exact (Real.exp_pos _).le |
      exact (mul_le_mul_of_nonneg_left (hi _) (Real.exp_pos _).le).trans_eq (mul_one _)
  have base (s : OnePoint Plane × OnePoint Plane) : W s ≤ Real.exp τ * compactEnvelope a R s.2 := by
    obtain ⟨x,y⟩ := s
    cases x <;> cases y
    all_goals try first | exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le |
      exact mul_nonneg (Real.exp_pos _).le le_rfl
    rename_i x y
    exact (carrierWeight_swap hR hτ lo hs).trans
      (mul_le_mul_of_nonneg_left (pin (OnePoint.some y,OnePoint.some x)) (Real.exp_pos _).le)
  have env := envelope_continuous a hR
  rw [continuous_iff_continuousAt]
  rintro ⟨x,y⟩
  cases x with
  | infty =>
    exact squeeze_zero hn pin ((env.comp continuous_fst).continuousAt (x := (OnePoint.infty,y)))
  | coe x =>
    cases y with
    | infty =>
      have he : Tendsto (fun p : OnePoint Plane × OnePoint Plane => compactEnvelope a R p.2)
          (𝓝 (OnePoint.some x,OnePoint.infty)) (𝓝 0) := (env.comp continuous_snd).continuousAt
      have hb := he.const_mul (Real.exp τ)
      rw [mul_zero] at hb
      exact squeeze_zero hn base hb
    | coe y =>
      apply ((OnePoint.isOpenEmbedding_coe.prodMap OnePoint.isOpenEmbedding_coe).continuousAt_iff
        (x := (x,y))).mp
      change ContinuousAt (fun p : Plane × Plane => Real.exp (-(dist p.1 a/R))*
        ψ (dist p.1 p.2/(τ*R))) (x,y)
      fun_prop

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceIncidenceCompactCircles.lean` -/

/-! Finite pin and base coordinates force all four limiting coordinates to be finite. -/

namespace ErdosPinnedDistances
open _root_.Set _root_.MeasureTheory _root_.Topology _root_.Filter
noncomputable section
/-- Embed the four labeled sites coordinatewise in the one-point compactification. -/
def compactCircleSites (p : Fin 4 → Plane) (i : Fin 4) : OnePoint Plane := p i

theorem compactCircleSites_openEmbedding : Topology.IsOpenEmbedding compactCircleSites :=
  .piMap (fun _ : Fin 4 => OnePoint.isOpenEmbedding_coe)

/-- The common-radius relation allows coincidences in a limiting quadruple. -/
def radialSiteSet : Set (Fin 4 → Plane) :=
  {p | ∀ i : Fin 3, dist (p 0) (p (0:Fin 3).succ) = dist (p 0) (p i.succ)}

theorem radialSiteSet_closed : IsClosed radialSiteSet := by
  rw [radialSiteSet,ofPred_forall]
  apply isClosed_iInter
  intro i
  apply isClosed_eq <;> fun_prop

/-- Testing with the continuous compactified localization weights preserves equality
across the three base labels, even at a point of the closure. -/
theorem compact_weight_radial {q : Fin 4 → OnePoint Plane}
    (hq : q ∈ closure (compactCircleSites '' radialSiteSet)) (a : Plane) {R τ : ℝ}
    (hR : 0 < R) (hτ : 0 < τ) (i j : Fin 3) :
    compactCarrierWeight a R τ carrierCut (q 0,q i.succ) =
      compactCarrierWeight a R τ carrierCut (q 0,q j.succ) := by
  let W := compactCarrierWeight a R τ carrierCut
  have hW : Continuous W := continuous_compactCarrierWeight a hR hτ carrierCut_continuous
    carrierCut_nonneg carrierCut_le_one fun _ h => carrierCut_zero h
  have he (k : Fin 3) : Continuous (fun z : Fin 4 → OnePoint Plane => W (z 0,z k.succ)) :=
    hW.comp ((continuous_apply _).prodMk (continuous_apply _))
  apply closure_minimal (t := {z : Fin 4 → OnePoint Plane | W (z 0,z i.succ) = W (z 0,z j.succ)})
    ?_ (isClosed_eq (he i) (he j)) hq
  rintro z ⟨p,hp,rfl⟩
  exact carrierWeight_radial ((hp i).symm.trans (hp j))

/-- On the common-radius closure, a finite pin and one finite base belong to a
fully finite limiting quadruple which still satisfies the three radius equations. -/
theorem all_finite_of_finite_pin_base {q : Fin 4 → OnePoint Plane}
    (hq : q ∈ closure (compactCircleSites '' radialSiteSet)) {i : Fin 3} {x y : Plane}
    (hp : q 0 = OnePoint.some x) (hb : q i.succ = OnePoint.some y) :
    ∃ p ∈ radialSiteSet, compactCircleSites p = q := by
  let R := dist x y + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have norm : compactCarrierWeight x R 4 carrierCut (q 0,q i.succ) = 1 := by
    rw [hp,hb]
    change Real.exp (-(dist x x / R))*carrierCut (dist x y/(4*R)) = 1
    rw [_root_.dist_self,zero_div,neg_zero,Real.exp_zero,one_mul,carrierCut_plateau]
    rw [div_le_iff₀ (by positivity)]
    dsimp [R]
    linarith [dist_nonneg (x := x) (y := y)]
  have bases (j : Fin 3) : ∃ z : Plane, q j.succ = OnePoint.some z := by
    have eq := compact_weight_radial hq x hR (show (0:ℝ) < 4 by norm_num) i j
    cases hj : q j.succ with
    | coe z => exact ⟨z,rfl⟩
    | infty =>
      rw [norm,hp,hj] at eq
      exact False.elim (one_ne_zero eq)
  have coords (j : Fin 4) : ∃ z : Plane, q j = OnePoint.some z :=
    Fin.cases ⟨x,hp⟩ bases j
  choose p hp' using coords
  have e : compactCircleSites p = q := funext fun j => (hp' j).symm
  refine ⟨p,?_,e⟩
  have mem : p ∈ compactCircleSites ⁻¹' closure (compactCircleSites '' radialSiteSet) := by
    change compactCircleSites p ∈ closure (compactCircleSites '' radialSiteSet)
    rwa [e]
  rwa [← compactCircleSites_openEmbedding.isEmbedding.closure_eq_preimage_closure_image,
    radialSiteSet_closed.closure_eq] at mem

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceIncidenceCompactLaw.lean` -/

/-! The finite part of a compactified limiting law has the exact rectangle identities
needed by the localization theorem, even when the site law loses mass at infinity. -/

namespace ErdosPinnedDistances
open _root_.Set _root_.MeasureTheory _root_.Topology _root_.Filter
noncomputable section
def compactPlaneSphere : OnePoint Plane ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  onePointEquivSphereOfFinrankEq (by simp [Plane,finrank_euclideanSpace])

/-- A compatible spherical metric for weak compactness on the one-point plane. -/
scoped instance compactPlaneMetric : MetricSpace (OnePoint Plane) :=
  Topology.IsEmbedding.comapMetricSpace compactPlaneSphere compactPlaneSphere.isEmbedding

scoped instance compactPlaneMeasurable : MeasurableSpace (OnePoint Plane) := borel _
scoped instance compactPlaneBorel : BorelSpace (OnePoint Plane) := ⟨rfl⟩
scoped instance compactPlaneSecondCountable : SecondCountableTopology (OnePoint Plane) :=
  compactPlaneSphere.isEmbedding.secondCountableTopology

theorem radial_of_finite_quad {p : Fin 4 → Plane}
    (hp : compactCircleSites p ∈ closure (compactCircleSites '' radialSiteSet)) : p ∈ radialSiteSet := by
  have h : p ∈ compactCircleSites ⁻¹' closure (compactCircleSites '' radialSiteSet) := hp
  rwa [← compactCircleSites_openEmbedding.isEmbedding.closure_eq_preimage_closure_image,
    radialSiteSet_closed.closure_eq] at h

/-- Pull the limiting site law and radial four-site law back to finite plane coordinates. -/
def finiteCarrierPinLaw (μ : Measure (OnePoint Plane)) (ν : Measure (Fin 4 → OnePoint Plane))
    (circ : ∀ᵐ q ∂ν, q ∈ closure (compactCircleSites '' radialSiteSet))
    (ind : ∀ (i : Fin 3) (s t : Set (OnePoint Plane)), MeasurableSet s → MeasurableSet t →
      ν.real {q | q 0 ∈ s ∧ q i.succ ∈ t} = μ.real s * μ.real t) :
    CarrierPinLaw (ν.comap compactCircleSites) (μ.comap OnePoint.some) where
  pin p := p 0
  base i p := p i.succ
  pin_meas := measurable_pi_apply _
  base_meas _ := measurable_pi_apply _
  rectangle i s t hs ht := by
    let e := (OnePoint.isOpenEmbedding_coe (X := Plane)).measurableEmbedding
    let f := compactCircleSites_openEmbedding.measurableEmbedding
    let S := OnePoint.some '' s
    let T := OnePoint.some '' t
    let A := {p : Fin 4 → Plane | p 0 ∈ s ∧ p i.succ ∈ t}
    let B := {q : Fin 4 → OnePoint Plane | q 0 ∈ S ∧ q i.succ ∈ T}
    have hAB : compactCircleSites '' A =ᵐ[ν] B := by
      filter_upwards [circ] with q hq
      apply propext
      constructor
      · rintro ⟨p,hp,rfl⟩
        exact ⟨⟨p 0,hp.1,rfl⟩,⟨p i.succ,hp.2,rfl⟩⟩
      · rintro ⟨⟨x,hx,hpin⟩,⟨y,hy,hbase⟩⟩
        obtain ⟨p,_,rfl⟩ := all_finite_of_finite_pin_base hq hpin.symm hbase.symm
        exact ⟨p,⟨OnePoint.coe_injective hpin ▸ hx,OnePoint.coe_injective hbase ▸ hy⟩,rfl⟩
    calc
      _ = ν.real (compactCircleSites '' A) := congrArg ENNReal.toReal (f.comap_apply ν A)
      _ = ν.real B := congrArg ENNReal.toReal (measure_congr hAB)
      _ = μ.real S * μ.real T := ind i S T (e.measurableSet_image' hs) (e.measurableSet_image' ht)
      _ = _ := by simp only [Measure.real,e.comap_apply,S,T]
  radial := by
    rw [ae_iff,compactCircleSites_openEmbedding.measurableEmbedding.comap_apply]
    apply measure_mono_null _ (ae_iff.mp circ)
    rintro q ⟨p,hp,rfl⟩ hq
    exact hp (radial_of_finite_quad hq)

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceZoomAttributes.lean` -/

/-! Weak conditioning on a spatial atom preserves the original attached attributes. -/

namespace ErdosPinnedDistances
open _root_.Finset _root_.Set _root_.Filter _root_.MeasureTheory Metric HullSampling
open scoped _root_.Topology _root_.NNReal _root_.ENNReal
noncomputable section
variable {A : Type*} [MetricSpace A]

/-- Regard only the spatial coordinate of a marked site as compactified. -/
def zoomMark (q : Plane × A) : OnePoint Plane × A := (OnePoint.some q.1,q.2)

theorem continuous_zoomMark : Continuous (zoomMark (A := A)) :=
  (OnePoint.continuous_coe.comp continuous_fst).prodMk continuous_snd

variable [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]

/-- Any weak limit of children supported in disks shrinking to z is carried by its spatial fiber. -/
private theorem child_limit_fiber {I : Type*} (Q : ℕ → Finset I) (hne : ∀ n, (Q n).Nonempty)
    (g : ℕ → I → Plane × A) (z : Plane) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (small : ∀ n, ∀ x ∈ Q n, dist (g n x).1 z ≤ r n)
    (η : ProbabilityMeasure (OnePoint Plane × A))
    (weak : Tendsto (fun n => empirical (Q n) (hne n) (fun x => zoomMark (g n x))) atTop (𝓝 η)) :
    ∀ᵐ q ∂(η : Measure (OnePoint Plane × A)), q.1 = OnePoint.some z := by
  let t (k : ℕ) : ℝ := 1/((k:ℝ)+1)
  have pos (k) : 0 < t k := by dsimp [t]; positivity
  let B (k : ℕ) : Set (OnePoint Plane × A) := Prod.fst ⁻¹' (OnePoint.some '' closedBall z (t k))
  have closed (k) : IsClosed (B k) := ((isCompact_closedBall z (t k)).image
    OnePoint.continuous_coe).isClosed.preimage continuous_fst
  have member (k) : ∀ᵐ q ∂(η : Measure (OnePoint Plane × A)), q ∈ B k := by
    let qs n := empirical (Q n) (hne n) (fun x => zoomMark (g n x))
    have zero : ∀ᶠ n in atTop, (qs n : Measure (OnePoint Plane × A)) (B k)ᶜ = 0 := by
      filter_upwards [hr.eventually_le_const (pos k)] with n hn
      apply (ae_iff (p := fun y => y ∈ B k)).mp
      apply empirical_ae
      intro x hx
      exact ⟨(g n x).1,(small n x hx).trans hn,rfl⟩
    have lim : Tendsto (fun n => (qs n : Measure (OnePoint Plane × A)) (B k)ᶜ) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (zero.mono fun _ h => h.symm)
    have port := ProbabilityMeasure.le_liminf_measure_open_of_tendsto weak (closed k).isOpen_compl
    change _ ≤ atTop.liminf (fun n => (qs n : Measure (OnePoint Plane × A)) (B k)ᶜ) at port
    rw [lim.liminf_eq] at port
    exact ae_iff.mpr (le_antisymm port zero_le)
  filter_upwards [ae_all_iff.mpr member] with q hq
  obtain ⟨x,_,hx⟩ := hq 0
  have le (k) : dist x z ≤ t k := by
    obtain ⟨y,hy,hy'⟩ := hq k
    have eq : y = x := OnePoint.coe_injective (hy'.trans hx.symm)
    exact eq ▸ hy
  have eq : x = z := dist_le_zero.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat le)
  exact hx.symm.trans (congrArg OnePoint.some eq)

variable [CompactSpace A]

/-- A convergent marked parent and a shrinking positive fraction of its sites determine
the child attribute law exactly. It is the normalized parent restriction to the atom. -/
theorem extract_zoom_attribute_law {I : Type*} (P Q : ℕ → Finset I)
    (hp : ∀ n, (P n).Nonempty) (hq : ∀ n, (Q n).Nonempty) (sub : ∀ n, Q n ⊆ P n)
    (g : ℕ → I → Plane × A) (z : Plane) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (small : ∀ n, ∀ x ∈ Q n, dist (g n x).1 z ≤ r n)
    (μ : ProbabilityMeasure (Plane × A))
    (weak : Tendsto (fun n => empirical (P n) (hp n) (g n)) atTop (𝓝 μ))
    (mass : Tendsto (fun n => ((Q n).card:ℝ)/(P n).card) atTop
      (𝓝 ((μ : Measure (Plane × A)).real {p | p.1=z}))) :
    ∃ (φ : ℕ → ℕ) (η : ProbabilityMeasure A), StrictMono φ ∧
      Tendsto (fun n => empirical (Q (φ n)) (hq (φ n)) (fun x => (g (φ n) x).2)) atTop (𝓝 η) ∧
      ((μ : Measure (Plane × A)) {p | p.1=z}) • (η : Measure A) =
        Measure.map Prod.snd ((μ : Measure (Plane × A)).restrict {p | p.1=z}) := by
  let F : Set (Plane × A) := {p | p.1=z}
  let E : Set (OnePoint Plane × A) := {p | p.1=OnePoint.some z}
  have hE : MeasurableSet E := (isClosed_eq continuous_fst continuous_const).measurableSet
  have pre : zoomMark ⁻¹' E = F := by ext p; exact OnePoint.some_eq_iff _ _
  let m := (μ : Measure (Plane × A)).real F
  let c : ℝ≥0 := ⟨m,measureReal_nonneg⟩
  let cs (n : ℕ) : ℝ≥0 := (Q n).card / ((P n).card : ℝ≥0)
  have coeff : Tendsto cs atTop (𝓝 c) := NNReal.tendsto_coe.mp (by
    change Tendsto (fun n => ((cs n : ℝ≥0):ℝ)) atTop (𝓝 m)
    simpa only [cs,NNReal.coe_div,NNReal.coe_natCast] using mass)
  let κ := μ.map zoomMark
  let qn n := empirical (Q n) (hq n) (fun x => zoomMark (g n x))
  let pn n := empirical (P n) (hp n) (fun x => zoomMark (g n x))
  have full : Tendsto pn atTop (𝓝 κ) :=
    ((ProbabilityMeasure.continuous_map continuous_zoomMark).continuousAt.tendsto.comp weak).congr
      (fun n => empirical_map_eq (P n) (hp n) (g n) continuous_zoomMark.measurable)
  obtain ⟨θ,φ,hφ,lim⟩ := CompactSpace.tendsto_subseq qn
  have domination : c • (θ : Measure (OnePoint Plane × A)) ≤ (κ : Measure (OnePoint Plane × A)) := by
    apply weak_limit_scaled_le (coeff.comp hφ.tendsto_atTop) lim (full.comp hφ.tendsto_atTop)
    intro n
    have b := empirical_subset_scaled (hp (φ n)) (hq (φ n)) (sub (φ n)) (fun x => zoomMark (g (φ n) x))
    change cs (φ n) • (qn (φ n) : Measure (OnePoint Plane × A)) ≤ (pn (φ n) : Measure (OnePoint Plane × A))
    rw [← Measure.coe_nnreal_smul]
    have nozero : ((P (φ n)).card : ℝ≥0) ≠ 0 := by exact_mod_cast card_ne_zero.mpr (hp (φ n))
    simpa only [cs,ENNReal.coe_div nozero,ENNReal.coe_natCast,qn,pn] using b
  have supp : ∀ᵐ x ∂(θ : Measure (OnePoint Plane × A)), x ∈ E := child_limit_fiber (Q ∘ φ)
    (fun n => hq (φ n)) (fun n => g (φ n)) z (r ∘ φ) (hr.comp hφ.tendsto_atTop) (fun n => small (φ n)) θ lim
  have massE : (κ : Measure (OnePoint Plane × A)) E = (μ : Measure (Plane × A)) F := by
    change (μ : Measure (Plane × A)).map zoomMark E = _
    rw [Measure.map_apply continuous_zoomMark.measurable hE,pre]
  have cm : (c : ℝ≥0∞) = (μ : Measure (Plane × A)) F := by
    rw [← ofReal_measureReal (μ := (μ : Measure (Plane × A))) (s := F) (measure_ne_top _ _),
      ENNReal.ofReal_eq_coe_nnreal measureReal_nonneg]
    rfl
  have cond : c • (θ : Measure (OnePoint Plane × A)) = (κ : Measure (OnePoint Plane × A)).restrict E := by
    apply Measure.eq_of_le_of_measure_univ_eq
    · calc
        _ = (c • (θ : Measure (OnePoint Plane × A))).restrict E :=
          (Measure.restrict_eq_self_of_ae_mem (Measure.ae_smul_measure supp c)).symm
        _ ≤ _ := Measure.restrict_mono_measure domination E
    · simpa [Measure.smul_apply,ENNReal.smul_def,cm] using massE.symm
  refine ⟨φ,θ.map Prod.snd,hφ,?_,?_⟩
  · have cv : Tendsto (fun n => (qn (φ n)).map Prod.snd) atTop (𝓝 (θ.map Prod.snd)) :=
      (ProbabilityMeasure.continuous_map (continuous_snd (X := OnePoint Plane) (Y := A))).continuousAt.tendsto.comp lim
    apply cv.congr
    intro n
    exact empirical_map_eq (Q (φ n)) (hq (φ n)) (fun x => zoomMark (g (φ n) x)) measurable_snd
  · have eq := congrArg (Measure.map (Prod.snd : OnePoint Plane × A → A)) cond
    rw [Measure.map_smul _ measurable_snd.aemeasurable] at eq
    change _ = Measure.map Prod.snd (((μ : Measure (Plane × A)).map zoomMark).restrict E) at eq
    rw [Measure.restrict_map continuous_zoomMark.measurable hE,pre,Measure.map_map measurable_snd continuous_zoomMark.measurable] at eq
    rw [← cm]
    exact eq

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceZoom.lean` -/

/-! A single atom-child zoom including the conditional law of inherited attributes. -/

namespace ErdosPinnedDistances
open _root_.Finset _root_.Set _root_.Filter _root_.MeasureTheory Metric HullSampling
open scoped _root_.Topology _root_.ENNReal
noncomputable section
/-- Choose one atom of a tight marked limit. The actual child disks carry its fraction of
the parent sites, remain near extremal and preserve exactly its conditional attribute law. -/
theorem zoom_positive_atom {A : Type*} [MetricSpace A] [MeasurableSpace A] [BorelSpace A]
    [CompactSpace A] [SecondCountableTopology A] {P : ℕ → Finset Plane} (near : NearExtremal P)
    (hp : ∀ n, (P n).Nonempty) (o : ℕ → Plane) (d : ℕ → ℝ) (hd : ∀ n, 0 < d n)
    (attr : ℕ → Plane → A) (μ : ProbabilityMeasure (Plane × A))
    (weak : Tendsto (fun n => empirical (P n) (hp n) (fun x => (normalizeSite (o n) (d n) x,attr n x))) atTop (𝓝 μ))
    (z : Plane) (atom : 0 < (μ : Measure (Plane × A)).real {p | p.1=z}) :
    ∃ (φ : ℕ → ℕ) (r : ℕ → ℝ) (η : ProbabilityMeasure A), StrictMono φ ∧
      (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
      let Q n := zoomSites (P (φ n)) (o (φ n)) (d (φ n)) z (r n)
      (∀ n, Q n ⊆ P (φ n)) ∧ (∀ n, 2 ≤ (Q n).card) ∧ NearExtremal Q ∧
      Tendsto (fun n => ((Q n).card:ℝ)/(P (φ n)).card) atTop (𝓝 ((μ : Measure (Plane × A)).real {p | p.1=z})) ∧
      ∃ hq : ∀ n, (Q n).Nonempty,
        Tendsto (fun n => empirical (Q n) (hq n) (attr (φ n))) atTop (𝓝 η) ∧
        ((μ : Measure (Plane × A)) {p | p.1=z}) • (η : Measure A) =
          ((μ : Measure (Plane × A)).restrict {p | p.1=z}).map Prod.snd := by
  let g n (x : Plane) := (normalizeSite (o n) (d n) x,attr n x)
  let site n := empirical (P n) (hp n) (normalizeSite (o n) (d n))
  have pr : Tendsto (fun n => (empirical (P n) (hp n) (g n)).map (Prod.fst : Plane × A → Plane))
      atTop (𝓝 (μ.map Prod.fst)) :=
    (ProbabilityMeasure.continuous_map (continuous_fst (X := Plane) (Y := A))).continuousAt.tendsto.comp weak
  have xy : Tendsto site atTop (𝓝 (μ.map Prod.fst)) := by
    apply pr.congr
    intro n
    exact empirical_map_eq (P n) (hp n) (g n) measurable_fst
  obtain ⟨ψ,r,hψ,hr,rzero,inner,outer⟩ := shrinking_disk_atom_mass xy z
  let F : Set (Plane × A) := {p | p.1=z}
  let m := (μ : Measure (Plane × A)).real F
  have mz : (μ.map Prod.fst : Measure Plane).real {z} = m := by
    change (((μ : Measure (Plane × A)).map Prod.fst) {z}).toReal = _
    rw [Measure.map_apply measurable_fst (measurableSet_singleton z)]
    rfl
  rw [mz] at inner outer
  let Q' k := zoomSites (P (ψ k)) (o (ψ k)) (d (ψ k)) z (r k)
  have iq : Tendsto (fun k => ((Q' k).card:ℝ)/(P (ψ k)).card) atTop (𝓝 m) :=
    inner.congr fun k => zoomSites_fraction (P (ψ k)) (hp _) _ _ _ _
  have ib : Tendsto (fun k => ((zoomSites (P (ψ k)) (o (ψ k)) (d (ψ k)) z (3*r k)).card:ℝ)/(P (ψ k)).card)
      atTop (𝓝 m) := outer.congr fun k => zoomSites_fraction (P (ψ k)) (hp _) _ _ _ _
  have nQ : NearExtremal Q' := nearExtremal_zoomSites (near.subsequence hψ.tendsto_atTop)
    (fun n => hp (ψ n)) (o ∘ ψ) (d ∘ ψ) r (fun n => hd (ψ n)) hr z atom iq ib
  obtain ⟨N,hN⟩ := eventually_atTop.mp (nQ.growth.eventually_ge_atTop 2)
  let t (k : ℕ) := k+N
  have ht : StrictMono t := fun _ _ h => Nat.add_lt_add_right h N
  let σ := ψ ∘ t
  have hσ : StrictMono σ := hψ.comp ht
  let rad := r ∘ t
  let Q n := zoomSites (P (σ n)) (o (σ n)) (d (σ n)) z (rad n)
  have size n : 2 ≤ (Q n).card := hN (t n) (Nat.le_add_left N n)
  have nonempty n : (Q n).Nonempty := Finset.card_pos.mp (by have := size n; omega)
  have sub n : Q n ⊆ P (σ n) := filter_subset ..
  have geom : NearExtremal Q := nQ.subsequence ht.tendsto_atTop
  obtain ⟨τ,η,hτ,law,cond⟩ := extract_zoom_attribute_law (P ∘ σ) Q (fun n => hp (σ n))
    nonempty sub (fun n => g (σ n)) z rad (rzero.comp ht.tendsto_atTop)
    (fun _ _ hx => (mem_filter.mp hx).2) μ (weak.comp hσ.tendsto_atTop) (iq.comp ht.tendsto_atTop)
  exact ⟨σ ∘ τ,rad ∘ τ,η,hσ.comp hτ,fun n => hr (t (τ n)),(rzero.comp ht.tendsto_atTop).comp hτ.tendsto_atTop,
    fun n => sub (τ n),fun n => size (τ n),geom.subsequence hτ.tendsto_atTop,(iq.comp ht.tendsto_atTop).comp hτ.tendsto_atTop,
    fun n => nonempty (τ n),law,cond⟩

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullMarkedGraph.lean` -/

/-! Diffuse marks in a limiting rank chain force a compact spatial graph piece. -/

namespace ErdosPinnedDistances.HullSampling
open _root_.MeasureTheory _root_.Filter _root_.Set
noncomputable section
private theorem strict_rank_on_pairs {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {U : Ω → ℝ} (hm : Measurable U) {a p : ℝ} (h : μ.map U = uniformRankInterval a p) :
    ∀ᵐ q ∂μ.prod μ, U q.1 ≠ U q.2 := by
  apply (Measure.ae_prod_iff_ae_ae ((measurableSet_eq_fun (hm.comp measurable_fst) (hm.comp measurable_snd)).compl)).mpr
  exact ae_of_all _ fun x => by
    apply ae_iff.mpr
    have ht : μ (U ⁻¹' {U x}) = 0 := by
      rw [← Measure.map_apply hm (measurableSet_singleton _),h,uniformRankInterval,Measure.smul_apply]
      simp
    convert ht using 2
    ext y
    simp [eq_comm]

private theorem comparable_spatial {e : Plane ≃ₗᵢ[ℝ] Plane} {i : Fin 8} {q : RankedSite × RankedSite}
    (H : q ∈ rankAgreement e i) (h : (q.1.2,q.2.2) ∈ squareComparable)
    (hne : ∀ j, rankCoord j q.1.2 ≠ rankCoord j q.2.2) : sectorComparable e.toLinearEquiv i q.1.1 q.2.1 := by
  have step (j : Fin 2) :
      (rankCoord j q.1.2 ≤ rankCoord j q.2.2 → axisCoord e.toLinearEquiv i j q.1.1 ≤ axisCoord e.toLinearEquiv i j q.2.1) ∧
      (rankCoord j q.2.2 ≤ rankCoord j q.1.2 → axisCoord e.toLinearEquiv i j q.2.1 ≤ axisCoord e.toLinearEquiv i j q.1.1) := by
    rcases H j with h | h
    · exact ⟨fun _ => h.1,fun t => ((hne j) (le_antisymm h.2 t)).elim⟩
    · exact ⟨fun t => ((hne j) (le_antisymm t h.2)).elim,fun _ => h.1⟩
  rcases h with h | h
  · exact Or.inl ⟨(step 0).1 h.1,(step 1).1 h.2⟩
  · exact Or.inr ⟨(step 0).2 h.1,(step 1).2 h.2⟩

def markedSpatial (μ : Measure RankedSite) (C : Set RankSquare) : Measure Plane :=
  (μ.restrict (Prod.snd ⁻¹' C)).map Prod.fst

theorem positive_marked_graph (μ : Measure RankedSite) [IsFiniteMeasure μ] (C : Set RankSquare)
    (hC : MeasurableSet C) (hchain : ∀ x ∈ C, ∀ y ∈ C, (x,y) ∈ squareComparable)
    (e : Plane ≃ₗᵢ[ℝ] Plane) (i : Fin 8) (hord : rankAgreement e i ∈ ae (μ.prod μ))
    {a : Fin 2 → ℝ} {p : ℝ} (hunif : ∀ j, μ.map (fun z => rankCoord j z.2) = uniformRankInterval (a j) p)
    (hd : 0 < markedSpatial μ C {x | (μ.map Prod.fst) {x}=0}) :
    ∃ H : Set Plane, IsCompact H ∧ 0 < (μ.map Prod.fst) H ∧ (∀ x ∈ H, (μ.map Prod.fst) {x}=0) ∧
      HorizontalChain ((graphFrame e i).toIsometryEquiv '' H) := by
  let E : Set RankedSite := Prod.snd ⁻¹' C
  have hE : MeasurableSet E := measurable_snd hC
  have hS : ∀ᵐ q ∂μ.prod μ, ∀ j, rankCoord j q.1.2 ≠ rankCoord j q.2.2 :=
    Filter.eventually_all.mpr fun j => strict_rank_on_pairs μ ((continuous_rankCoord j).measurable.comp measurable_snd) (hunif j)
  let : IsFiniteMeasure (markedSpatial μ C) := by
    unfold markedSpatial
    infer_instance
  apply positive_compact_graph (σ := markedSpatial μ C) (ν := μ.map Prod.fst)
    (Measure.map_mono Measure.restrict_le_self measurable_fst) e i _ hd
  unfold markedSpatial
  rw [Measure.map_prod_map _ _ measurable_fst measurable_fst,Measure.prod_restrict]
  apply (ae_map_iff (measurable_fst.prodMap measurable_fst).aemeasurable (sectorComparable_closed e i).measurableSet).mpr
  have hh : ∀ᵐ q ∂μ.prod μ, q ∈ rankAgreement e i := hord
  filter_upwards [ae_restrict_mem (hE.prod hE),hh.filter_mono ae_restrict_le,hS.filter_mono ae_restrict_le] with q hq hrel hneq
  exact comparable_spatial hrel (hchain _ hq.1 _ hq.2) hneq

end
end ErdosPinnedDistances.HullSampling

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceZoomPayoff.lean` -/

/-! A positive chain payoff selects one spatial atom and passes to its child rank law. -/

namespace ErdosPinnedDistances
open HullSampling _root_.Set _root_.Filter _root_.MeasureTheory
noncomputable section
open Classical

private theorem markedSpatial_univ (μ : Measure RankedSite) {C : Set RankSquare} (hC : MeasurableSet C) :
    markedSpatial μ C univ = μ.map Prod.snd C := by
  rw [markedSpatial,Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply_univ,Measure.map_apply measurable_snd hC]

/-- With the diffuse marked mass excluded, one atom retains a strict payoff and has
positive mass in the actual parent joint spatial fiber. -/
theorem exists_payoff_spatial_atom (μ : Measure RankedSite) [IsFiniteMeasure μ]
    {C U : Set RankSquare} (hC : IsClosed C) (hU : IsOpen U)
    (pay : chainPayoff (μ.map Prod.snd) C U)
    (diffuse : markedSpatial μ C {x | (μ.map Prod.fst) {x}=0} = 0) :
    ∃ z : Plane, 0 < μ.real {p | p.1=z} ∧
      20000 * markedSpatial μ (U \ C) {z} < markedSpatial μ C {z} := by
  let κ := μ.map Prod.fst
  let A := {z : Plane | 0 < κ {z}}
  have count : A.Countable := by
    simpa only [A,id_eq,ofPred_eq_eq_singleton] using
      (Measure.countable_meas_level_set_pos (μ := κ) (g := id) measurable_id)
  have ae : ∀ᵐ x ∂markedSpatial μ C, x ∈ A := by
    rw [ae_iff]
    simpa only [A,mem_ofPred_eq,not_lt,nonpos_iff_eq_zero,κ] using diffuse
  have full : markedSpatial μ C A = markedSpatial μ C univ := by
    apply measure_congr
    filter_upwards [ae] with x hx
    simp [hx]
  have h : 20000*markedSpatial μ (U \ C) univ < markedSpatial μ C univ := by
    rw [markedSpatial_univ μ (hU.measurableSet.diff hC.measurableSet),markedSpatial_univ μ hC.measurableSet]
    exact pay
  obtain ⟨z,hz,keep⟩ := positive_atom_of_payoff _ _ count full h
  change 0 < μ.map Prod.fst {z} at hz
  rw [Measure.map_apply measurable_fst (measurableSet_singleton z)] at hz
  exact ⟨z,ENNReal.toReal_pos hz.ne' (measure_ne_top _ _),keep⟩

/-- For a positive atom the normalized empirical attribute limit equals the
second-coordinate pushforward of the conditional parent measure. -/
theorem zoom_attribute_eq_cond {A : Type*} [MeasurableSpace A] (μ : Measure (Plane × A))
    [IsFiniteMeasure μ] (η : Measure A) (z : Plane) (atom : μ {p | p.1=z} ≠ 0)
    (weighted : (μ {p | p.1=z}) • η = (μ.restrict {p | p.1=z}).map Prod.snd) :
    η = (ProbabilityTheory.cond μ {p | p.1=z}).map Prod.snd := by
  rw [ProbabilityTheory.cond,Measure.map_smul _ measurable_snd.aemeasurable,← weighted,smul_smul,
    ENNReal.inv_mul_cancel atom (measure_ne_top _ _),one_smul]

private theorem markedSpatial_singleton (μ : Measure RankedSite) (z : Plane) {D : Set RankSquare} (hD : MeasurableSet D) :
    markedSpatial μ D {z} = (μ.restrict {p | p.1=z}).map Prod.snd D := by
  rw [markedSpatial,Measure.map_apply measurable_fst (measurableSet_singleton z),
    Measure.restrict_apply (measurable_fst (measurableSet_singleton z)),Measure.map_apply measurable_snd hD,
    Measure.restrict_apply (measurable_snd hD),inter_comm]
  rfl

/-- The same fixed neighborhood and penalty apply to the selected child's rank law. -/
theorem zoom_chainPayoff (μ : Measure RankedSite) (η : Measure RankSquare) (z : Plane)
    {C U : Set RankSquare} (hC : IsClosed C) (hU : IsOpen U)
    (keep : 20000 * markedSpatial μ (U \ C) {z} < markedSpatial μ C {z})
    (weighted : (μ {p | p.1=z}) • η = (μ.restrict {p | p.1=z}).map Prod.snd) :
    chainPayoff η C U := by
  rw [markedSpatial_singleton μ z (hU.measurableSet.diff hC.measurableSet),
    markedSpatial_singleton μ z hC.measurableSet,← weighted,Measure.smul_apply,Measure.smul_apply] at keep
  change 20000*(μ {p | p.1=z}*η (U \ C)) < μ {p | p.1=z}*η C at keep
  by_contra h
  have weak : η C ≤ 20000*η (U \ C) := le_of_not_gt h
  exact keep.not_ge ((mul_le_mul_right weak _).trans_eq (by ac_rfl))

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceCarrierAssigned.lean` -/

/-! Map actual marked pin–base pairs to reflected partners on their assigned carriers. -/

namespace ErdosPinnedDistances
open _root_.Finset
noncomputable section
open Classical

/-- The raw number of reflected partners over source and target lines selected by rel. -/
def assignedPartnerCount {ι : Type*} (I : Finset ι) (D : ι → CarrierFrame) (A : ι → Finset ℝ)
    (rel : ι → ι → Prop) :=
  ∑ u ∈ (I ×ˢ I).filter (fun u => rel u.1 u.2), ∑ t ∈ A u.1,
    (reflectedBases (A u.2) ((D u.2).projection ((D u.1).site t))).card

/-- The weight of marked pairs in any relation of assigned carrier labels is bounded
by the actual source–target reflected-partner count. -/
theorem assigned_marked_weight_le {ι : Type*} (P : Finset Plane)
    (I : Finset ι) (D : ι → CarrierFrame) (A : ι → Finset ℝ) (assign : Plane → Option ι)
    (repr : ∀ x ∈ P, ∀ i, assign x = some i → i ∈ I ∧ ∃ t ∈ A i, (D i).site t = x)
    (v : Plane → ℝ → ℝ) (hv : ∀ x r, v x r ≤ 1) (rel : ι → ι → Prop) :
    pairWeightSum P (onPairEvent (fun x y => ∃ i j,
      assign x = some i ∧ assign y = some j ∧ rel i j) (selectedBaseWeight P v (markedBases assign))) ≤
        (assignedPartnerCount I D A rel : ℝ) := by
  let R := (I ×ˢ I).filter (fun u => rel u.1 u.2)
  let B := fun (u : ι × ι) t => reflectedBases (A u.2) ((D u.2).projection ((D u.1).site t))
  let pairs := R.sigma (fun u => (A u.1).sigma (B u))
  let f : (Σ _ : ι × ι, Σ _ : ℝ, ℝ) → Plane × Plane :=
    fun q => ((D q.1.1).site q.2.1,(D q.1.2).site q.2.2)
  let E := fun x y => ∃ i j, assign x = some i ∧ assign y = some j ∧ rel i j
  let Q := (P ×ˢ P).filter (fun q => E q.1 q.2 ∧ q.2 ∈ markedBases assign (fiber P q.1 (dist q.1 q.2)))
  have bound : pairWeightSum P (onPairEvent E (selectedBaseWeight P v (markedBases assign))) ≤ (Q.card : ℝ) := by
    unfold pairWeightSum
    rw [← sum_product']
    rw [show (Q.card : ℝ) = ∑ q ∈ P ×ˢ P, if E q.1 q.2 ∧ q.2 ∈ markedBases assign (fiber P q.1 (dist q.1 q.2)) then (1 : ℝ) else 0 from (sum_boole ..).symm]
    apply sum_le_sum
    intro q _
    dsimp only [onPairEvent,selectedBaseWeight]
    by_cases he : E q.1 q.2 <;> by_cases hm : q.2 ∈ markedBases assign (fiber P q.1 (dist q.1 q.2))
    all_goals by_cases hf : (fiber P q.1 (dist q.1 q.2)).card = 3
    all_goals simp [he,hm,hf,hv]
  have cover : Q ⊆ pairs.image f := by
    intro q hq
    obtain ⟨⟨hp,hy⟩,⟨i,j,hi,hj,hrel⟩,hmark⟩ := (show (q.1 ∈ P ∧ q.2 ∈ P) ∧ E q.1 q.2 ∧
        q.2 ∈ markedBases assign (fiber P q.1 (dist q.1 q.2)) by simpa only [Q,mem_filter,mem_product] using hq)
    obtain ⟨hiI,t,ht,eqp⟩ := repr _ hp i hi
    obtain ⟨hjI,s,hs,eqy⟩ := repr _ hy j hj
    obtain ⟨_,l,hyl,z,hz,hne,hzl⟩ := mem_filter.mp hmark
    obtain rfl : j = l := Option.some.inj (hj.symm.trans hyl)
    obtain ⟨_,u,hu,equ⟩ := repr z (mem_of_mem_erase (mem_filter.mp hz).1) j hzl
    have hd : dist ((D i).site t) ((D j).site s) = dist ((D i).site t) ((D j).site u) := by
      rw [eqp,eqy,equ]
      exact (mem_filter.mp hz).2.symm
    have hsu : s ≠ u := fun h => hne (equ.symm.trans ((congrArg (D j).site h.symm).trans eqy))
    have hu' := CarrierFrame.other_coordinate_eq hsu hd
    refine mem_image.mpr ⟨⟨(i,j),t,s⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨mk_mem_product hiI hjI,hrel⟩,
      mem_sigma.mpr ⟨ht,?_⟩⟩,Prod.ext eqp eqy⟩
    exact mem_filter.mpr ⟨hs,hu' ▸ hu,hu' ▸ hsu.symm⟩
  exact bound.trans (by exact_mod_cast (show Q.card ≤ assignedPartnerCount I D A rel by
    simpa only [pairs,card_sigma,R,B,assignedPartnerCount] using (card_le_card cover).trans card_image_le))

/-- Combining fibre exchangeability with the geometric map gives an actual count of
reflected carrier partners, with the target at most L times the source population. -/
theorem marked_mass_forces_carrier_partners {ι : Type*} (P : Finset Plane)
    (I : Finset ι) (D : ι → CarrierFrame) (A : ι → Finset ℝ) (assign : Plane → Option ι)
    (repr : ∀ x ∈ P, ∀ i, assign x = some i → i ∈ I ∧ ∃ t ∈ A i, (D i).site t = x)
    (L : ℕ) (hL : 1 ≤ L) (v : Plane → ℝ → ℝ) (hv : ∀ x r, 0 ≤ v x r) (hcap : ∀ x r, v x r ≤ 1)
    (hswap : ∀ x ∈ P, ∀ y ∈ P, v x (dist x y) ≤ (51/50 : ℝ)*v y (dist y x))
    (hbad : 100*pairWeightSum P (selectedBaseWeight P v (unmarkedFiber assign)) ≤
      pairWeightSum P (selectedBaseWeight P v id))
    (hclip : 100*(P.card+exceptionalPairs P) ≤ pairWeightSum P (selectedBaseWeight P v id)) :
    pairWeightSum P (selectedBaseWeight P v id) ≤
      20*(assignedPartnerCount I D A (fun i j => (A j).card ≤ L*(A i).card) : ℝ) := by
  let size := fun x => ((assign x).map (fun i => (A i).card)).getD 0
  have h := comparable_good_marked_mass P assign size L hL v hv hcap hswap hbad hclip
  have count := assigned_marked_weight_le P I D A assign repr v hcap (fun i j => (A j).card ≤ L*(A i).card)
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans _ count
  apply sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases hx : ∃ i, assign x = some i
  · obtain ⟨i,hi⟩ := hx
    by_cases hy : ∃ j, assign y = some j
    · obtain ⟨j,hj⟩ := hy
      simp [onPairEvent,hi,hj,size]
    · have hm : selectedBaseWeight P v (markedBases assign) x y = 0 := by
        dsimp only [selectedBaseWeight]
        split
        · rename_i h
          obtain ⟨_,j,hj,_⟩ := mem_filter.mp h.2
          exact False.elim (hy ⟨j,hj⟩)
        · rfl
      simp [onPairEvent,hm]
  · have H : ¬∃ i j, assign x = some i ∧ assign y = some j ∧ (A j).card ≤ L*(A i).card :=
      fun ⟨i,_,hi,_⟩ => hx ⟨i,hi⟩
    simp only [onPairEvent,hx,false_and,H,ite_false,le_refl]

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceCarrierBalance.lean` -/

/-! Bound the matched pairs lost by requiring comparable carrier populations. -/

namespace ErdosPinnedDistances
open _root_.Finset
noncomputable section
/-- On a nonperpendicular source, every distinct target pair fixes at most one pin. -/
theorem nonperp_partner_sum_le (A B : Finset ℝ) {a : ℝ} (ha : a ≠ 0) (o : ℝ) :
    ∑ x ∈ A, (reflectedBases B (o+a*x)).card ≤ B.card^2 := by
  let f := fun x => o+a*x
  have inj : Function.Injective f := fun _ _ h => (mul_right_inj' ha).mp (add_left_cancel h)
  have hs := reflected_midpoint_sum_le B (A.image f)
  rw [sum_image inj.injOn] at hs
  exact hs

/-- A source larger by a factor L than its target contributes at most |A||B|/L on
nonperpendicular line pairs. The sum is controlled by the two total populations. -/
theorem large_source_nonperp_bound {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (A : ι → Finset ℝ) (B : κ → Finset ℝ) (a o : ι → κ → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    L*(∑ i ∈ I, ∑ j ∈ J, if a i j ≠ 0 ∧ L*(B j).card < (A i).card
      then ∑ x ∈ A i, ((reflectedBases (B j) (o i j+a i j*x)).card : ℝ) else 0) ≤
      (∑ i ∈ I, ((A i).card : ℝ))*(∑ j ∈ J, ((B j).card : ℝ)) := by
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro i _
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro j _
  split
  · rename_i h
    have hs : (∑ x ∈ A i, ((reflectedBases (B j) (o i j+a i j*x)).card : ℝ)) ≤ ((B j).card : ℝ)^2 := by
      exact_mod_cast nonperp_partner_sum_le (A i) (B j) h.1 (o i j)
    nlinarith only [mul_le_mul_of_nonneg_left hs hL,
      mul_le_mul_of_nonneg_right h.2.le (Nat.cast_nonneg (B j).card)]
  · simp only [mul_zero]; positivity

/-- At any pin, all targets perpendicular to a fixed source have the same orientation.
A no-four-cocircular set therefore admits reflected partners on at most one of them. -/
theorem perpendicular_partner_at_pin {κ : Type*} {P : Finset Plane} (hP : NoFourCocircular P)
    (J : Finset κ) (M : CarrierFrame) (D : κ → CarrierFrame) (B : κ → Finset ℝ) (z : Plane)
    {N : ℝ} (hN : 0 ≤ N) (hB : ∀ j ∈ J, ((B j).card : ℝ) ≤ N)
    (targets : Set.InjOn (fun j => (D j).line) (J : Set κ))
    (sites : ∀ j ∈ J, ∀ b ∈ B j, (D j).site b ∈ P) :
    (∑ j ∈ J, if M.coeff (D j)=0 then ((reflectedBases (B j) ((D j).projection z)).card : ℝ) else 0) ≤ N := by
  by_cases h : ∃ j ∈ J, M.coeff (D j)=0 ∧ (reflectedBases (B j) ((D j).projection z)).Nonempty
  · obtain ⟨j,hj,hz,hj'⟩ := h
    rw [sum_eq_single j _ (fun hn => (hn hj).elim),ite_eq_left hz]
    · exact (Nat.cast_le.mpr (card_le_card (filter_subset ..))).trans (hB j hj)
    intro m hm hmj
    by_cases hb : M.coeff (D m)=0
    · have empty : reflectedBases (B m) ((D m).projection z) = ∅ := by
        apply not_nonempty_iff_eq_empty.mp
        intro hn
        exact hmj (CarrierFrame.active_parallel_targets_eq hP D B J targets sites hm hj
          (CarrierFrame.perpendicular_targets_parallel hb hz) z hn hj')
      simp [hb,empty]
    · simp [hb]
  · have hz (j) (hj : j ∈ J) : (if M.coeff (D j)=0 then
        ((reflectedBases (B j) ((D j).projection z)).card : ℝ) else 0) = 0 := by
      by_cases hb : M.coeff (D j)=0
      · have hem : reflectedBases (B j) ((D j).projection z) = ∅ :=
          not_nonempty_iff_eq_empty.mp (fun hne => h ⟨j,hj,hb,hne⟩)
        simp [hb,hem]
      · simp [hb]
    rwa [sum_eq_zero hz]

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceCarrierComparable.lean` -/

/-! Appendix C's loss estimate between unequal source and target populations. -/

namespace ErdosPinnedDistances
open _root_.Finset
noncomputable section
open Classical

theorem assignedPartnerCount_sum {ι : Type*} (I : Finset ι) (D : ι → CarrierFrame) (A : ι → Finset ℝ)
    (rel : ι → ι → Prop) [DecidableRel rel] : (assignedPartnerCount I D A rel : ℝ) =
    ∑ i ∈ I, ∑ j ∈ I, if rel i j then ∑ t ∈ A i,
      ((reflectedBases (A j) ((D j).projection ((D i).site t))).card : ℝ) else 0 := by
  simp only [assignedPartnerCount,Nat.cast_sum,sum_filter,sum_product]
  apply sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : rel i j <;> simp [h]

/-- Population imbalance costs at most M²/L+Ms reflected pairs, where M is the
total assigned population and s is its maximum per carrier. -/
theorem imbalance_loss_bound {ι : Type*} {P : Finset Plane} (hP : NoFourCocircular P)
    (I : Finset ι) (D : ι → CarrierFrame) (A : ι → Finset ℝ)
    (targets : Set.InjOn (fun i => (D i).line) (I : Set ι))
    (sites : ∀ i ∈ I, ∀ b ∈ A i, (D i).site b ∈ P) (L : ℕ) {s : ℝ} (hs : 0 ≤ s)
    (bound : ∀ i ∈ I, ((A i).card : ℝ) ≤ s) :
    (L : ℝ)*assignedPartnerCount I D A (fun i j => (A j).card ≤ L*(A i).card) ≤
      L*assignedPartnerCount I D A (fun i j => (A j).card ≤ L*(A i).card ∧ (A i).card ≤ L*(A j).card) +
      (∑ i ∈ I, ((A i).card : ℝ))^2 + L*(∑ i ∈ I, ((A i).card : ℝ))*s := by
  let n := fun i => (A i).card
  let C := fun i j => ∑ t ∈ A i, ((reflectedBases (A j) ((D j).projection ((D i).site t))).card : ℝ)
  let r := fun i j => n j ≤ L*n i
  let cmp := fun i j => r i j ∧ r j i
  let perp := fun i j => (D i).coeff (D j)=0
  let far := fun i j => ¬perp i j ∧ ¬ r j i
  have hpos (i j) : 0 ≤ C i j := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have pt (i j) : (if r i j then C i j else 0) ≤ (if cmp i j then C i j else 0) +
      (if far i j then C i j else 0) + (if perp i j then C i j else 0) := by
    by_cases h : r i j <;> by_cases h' : r j i <;> by_cases p : perp i j
    all_goals simp [cmp,far,h,h',p,hpos i j]
  let M := ∑ i ∈ I, (n i : ℝ)
  have perpAll : (∑ i ∈ I, ∑ j ∈ I, if perp i j then C i j else 0) ≤ M*s := by
    rw [show M*s = ∑ i ∈ I, (n i : ℝ)*s by simp [M,sum_mul]]
    apply sum_le_sum
    intro i _
    have val (j) : (if perp i j then C i j else 0) =
        ∑ t ∈ A i, (if perp i j then ((reflectedBases (A j) ((D j).projection ((D i).site t))).card : ℝ) else 0) := by
      by_cases h : perp i j <;> simp [C,h]
    simp_rw [val]
    rw [sum_comm]
    simpa [n] using sum_le_sum (fun t (_ : t ∈ A i) =>
      perpendicular_partner_at_pin hP I (D i) D A ((D i).site t) hs bound targets sites)
  have farAll : (L : ℝ)*(∑ i ∈ I, ∑ j ∈ I, if far i j then C i j else 0) ≤ M^2 := by
    have h := large_source_nonperp_bound I I A A (fun i j => (D i).coeff (D j)) (fun i j => (D i).offset (D j))
      (L := (L : ℝ)) (Nat.cast_nonneg L)
    have eq i j : far i j ↔ (D i).coeff (D j) ≠ 0 ∧ (L : ℝ)*(A j).card < (A i).card := by
      simp only [far,perp,r,n,not_le,← Nat.cast_mul,Nat.cast_lt]
    simpa only [C,CarrierFrame.project_site,eq,M,n,sq] using h
  have h := sum_le_sum fun i (_ : i ∈ I) => sum_le_sum fun j (_ : j ∈ I) => pt i j
  simp only [sum_add_distrib] at h
  rw [assignedPartnerCount_sum,assignedPartnerCount_sum]
  change (L : ℝ)*(∑ i ∈ I, ∑ j ∈ I, if r i j then C i j else 0) ≤
    L*(∑ i ∈ I, ∑ j ∈ I, if cmp i j then C i j else 0) + M^2 + L*M*s
  nlinarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg L),farAll,
    mul_le_mul_of_nonneg_left perpAll (Nat.cast_nonneg L)]

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceCarrierGroups.lean` -/

/-! The finite mass extraction from comparable dyadic carrier groups in Appendix C. -/

namespace ErdosPinnedDistances
open _root_.Finset
noncomputable section
open Classical

private theorem sum_over_neighbors {α β : Type*} (I : Finset α) (J : Finset β)
    (near : α → β → Prop) {L : ℕ} (deg : ∀ i ∈ I, (J.filter (near i)).card ≤ L)
    (a : α → ℝ) (mass : ∑ i ∈ I, a i ≤ 1) (hn : ∀ i ∈ I, 0 ≤ a i) {u : ℝ} (hu : 0 ≤ u) :
    (∑ i ∈ I, ∑ j ∈ J, if near i j then u*a i else 0) ≤ L*u := by
  have row (i) (hi : i ∈ I) : (∑ j ∈ J, if near i j then u*a i else 0) ≤ (L*u)*a i := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (deg i hi)) (mul_nonneg hu (hn i hi))
  have h := sum_le_sum row
  rw [← mul_sum] at h
  exact h.trans ((mul_le_mul_of_nonneg_left mass (mul_nonneg (Nat.cast_nonneg _) hu)).trans_eq (mul_one _))

private theorem heavy_count {α : Type*} (I : Finset α) (a : α → ℝ) (mass : ∑ i ∈ I, a i ≤ 1)
    (hn : ∀ i ∈ I, 0 ≤ a i) (u : ℝ) :
    ((I.filter (fun i => u ≤ a i)).card : ℝ)*u ≤ 1 := by
  let H := I.filter (fun i => u ≤ a i)
  have h := sum_le_sum (s := H) (fun i hi => (mem_filter.mp hi).2)
  rw [sum_const,nsmul_eq_mul] at h
  exact h.trans ((sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun i hi _ => hn i hi)).trans mass)

/-- A dense collection of comparable pin–base pairs has a dense source and target
group. Only the number L of groups comparable to any one group enters the bound. -/
theorem heavy_neighboring_carrier_groups {α β : Type*} (I : Finset α) (J : Finset β)
    (near : α → β → Prop) {L : ℕ} (rowDeg : ∀ i ∈ I, (J.filter (near i)).card ≤ L)
    (colDeg : ∀ j ∈ J, (I.filter (fun i => near i j)).card ≤ L)
    (a : α → ℝ) (b : β → ℝ) (c : α → β → ℝ) {δ u : ℝ} (hδ : 0 < δ) (hu : 0 < u)
    (cutoff : 8*(L : ℝ)*u ≤ δ)
    (ha : ∀ i ∈ I, 0 ≤ a i) (hb : ∀ j ∈ J, 0 ≤ b j)
    (massA : ∑ i ∈ I, a i ≤ 1) (massB : ∑ j ∈ J, b j ≤ 1)
    (dom : ∀ i ∈ I, ∀ j ∈ J, c i j ≤ a i*b j)
    (support : ∀ i ∈ I, ∀ j ∈ J, ¬ near i j → c i j = 0)
    (dense : δ ≤ ∑ i ∈ I, ∑ j ∈ J, c i j) :
    ∃ i ∈ I, ∃ j ∈ J, near i j ∧ u ≤ a i ∧ u ≤ b j ∧ δ*u^2/2 ≤ c i j := by
  let A := I.filter (fun i => u ≤ a i)
  let B := J.filter (fun j => u ≤ b j)
  let v := δ*u^2/2
  have hA : (A.card : ℝ)*u ≤ 1 := heavy_count I a massA ha u
  have hB : (B.card : ℝ)*u ≤ 1 := heavy_count J b massB hb u
  have hv : 0 < v := by dsimp [v]; positivity
  by_contra! no
  have pt (i) (hi : i ∈ I) (j) (hj : j ∈ J) : c i j ≤
      ((if near i j then u*a i else 0) + (if near i j then u*b j else 0)) +
      (if i ∈ A ∧ j ∈ B then v else 0) := by
    have hz : 0 ≤ (if i ∈ A ∧ j ∈ B then v else 0) := by split <;> simp [hv.le]
    by_cases he : near i j
    · simp only [he,ite_true]
      by_cases hia : i ∈ A
      · by_cases hjb : j ∈ B
        · have hl := no i hi j hj he (mem_filter.mp hia).2 (mem_filter.mp hjb).2
          change c i j < v at hl
          simp only [hia,hjb,and_self,ite_true]
          linarith [mul_nonneg hu.le (ha i hi),mul_nonneg hu.le (hb j hj)]
        · have small : b j < u := lt_of_not_ge (fun h => hjb (mem_filter.mpr ⟨hj,h⟩))
          nlinarith only [hz,dom i hi j hj,mul_le_mul_of_nonneg_left small.le (ha i hi),mul_nonneg hu.le (hb j hj)]
      · have small : a i < u := lt_of_not_ge (fun h => hia (mem_filter.mpr ⟨hi,h⟩))
        nlinarith only [hz,dom i hi j hj,mul_le_mul_of_nonneg_right small.le (hb j hj),mul_nonneg hu.le (ha i hi)]
    · simp only [he,ite_false,add_zero,zero_add,support i hi j hj he]
      exact hz
  have h := sum_le_sum fun i hi => sum_le_sum (pt i hi)
  simp only [sum_add_distrib] at h
  have ha' := sum_over_neighbors I J near rowDeg a massA ha hu.le
  have hb' : (∑ i ∈ I, ∑ j ∈ J, if near i j then u*b j else 0) ≤ L*u := by
    rw [sum_comm]
    exact sum_over_neighbors J I (fun j i => near i j) colDeg b massB hb hu.le
  have idRow (i) : (∑ j ∈ J, if i ∈ A ∧ j ∈ B then v else 0) = if i ∈ A then (B.card : ℝ)*v else 0 := by
    by_cases hi : i ∈ A
    · have he : J.filter (fun j => j ∈ B) = B := by ext; simp [B]
      simp only [hi,true_and,ite_true,← sum_filter,he,sum_const,nsmul_eq_mul]
    · simp [hi]
  have hheavy : (∑ i ∈ I, ∑ j ∈ J, if i ∈ A ∧ j ∈ B then v else 0) ≤ δ/2 := by
    simp_rw [idRow]
    have eq : I.filter (fun i => i ∈ A) = A := by ext; simp [A]
    rw [← sum_filter,eq,sum_const,nsmul_eq_mul]
    have ab := mul_le_mul hA hB (mul_nonneg (Nat.cast_nonneg _) hu.le) zero_le_one
    dsimp [v]
    nlinarith only [mul_le_mul_of_nonneg_left ab hδ.le]
  linarith only [h,ha',hb',hheavy,dense,cutoff,hδ]

/-- Dyadic groups whose indices differ by at most d give at most 2d+1 neighbors. -/
theorem neighboring_dyadic_count (S : Finset ℕ) (i d : ℕ) :
    (S.filter (fun j => i ≤ j+d ∧ j ≤ i+d)).card ≤ 2*d+1 := by
  have hs : S.filter (fun j => i ≤ j+d ∧ j ≤ i+d) ⊆ Icc (i-d) (i+d) := by
    intro j hj
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hj
    exact mem_Icc.mpr ⟨by omega,h₂⟩
  apply (card_le_card hs).trans
  rw [Nat.card_Icc]
  omega

/-- Multiplicatively comparable positive populations give neighboring dyadic groups. -/
theorem comparable_dyadic_indices {m n A d : ℕ} (hA : A ≤ 2^d)
    (h : m ≤ A*n) : Nat.log 2 m ≤ Nat.log 2 n + d := by
  have hpow : n < 2^(Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two n
  have hm : m < 2^((Nat.log 2 n + d)+1) := by
    calc
      _ ≤ A*n := h
      _ ≤ 2^d*n := Nat.mul_le_mul_right _ hA
      _ < 2^d*2^(Nat.log 2 n+1) := Nat.mul_lt_mul_of_pos_left hpow (by positivity)
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hlog := (Nat.log_lt_of_lt_pow' (b := 2) (by omega : Nat.log 2 n + d + 1 ≠ 0) hm)
  omega

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceCarrierBlocks.lean` -/

/-! Dyadic blocks of actual positive-density comparable carrier pairs. -/

namespace ErdosPinnedDistances
open _root_.Finset
noncomputable section
open Classical

def carrierGroup {ι : Type*} (I : Finset ι) (size : ι → ℕ) (g : ℕ) :=
  I.filter (fun i => Nat.log 2 (size i)=g)

set_option maxHeartbeats 600000 in
/-- Dense comparable carrier pairs supply two nearby dyadic groups, each containing
a fixed fraction of the entire assigned site mass, with a fixed fraction of all pairs
between them. Weights may already discard unmatched incidents. -/
theorem dense_comparable_block {ι : Type*} (I : Finset ι) (size : ι → ℕ) (w : ι → ι → ℝ)
    {N δ u : ℝ} (hN : 0 < N) (hδ : 0 < δ) (hu : 0 < u) {A d : ℕ} (hA : A ≤ 2^d)
    (cutoff : 8*(2*(d : ℝ)+1)*u ≤ δ) (mass : ∑ i ∈ I, (size i : ℝ) ≤ N)
    (bound : ∀ i ∈ I, ∀ j ∈ I, w i j ≤ (size i : ℝ)*size j)
    (support : ∀ i ∈ I, ∀ j ∈ I, ¬(size i ≤ A*size j ∧ size j ≤ A*size i) → w i j=0)
    (dense : δ*N^2 ≤ ∑ i ∈ I, ∑ j ∈ I, w i j) :
    ∃ g h : ℕ, g ≤ h+d ∧ h ≤ g+d ∧
      u*N ≤ ∑ i ∈ carrierGroup I size g, (size i : ℝ) ∧
      u*N ≤ ∑ j ∈ carrierGroup I size h, (size j : ℝ) ∧
      δ*u^2/2*N^2 ≤ ∑ i ∈ carrierGroup I size g, ∑ j ∈ carrierGroup I size h, w i j := by
  let bin := fun i => Nat.log 2 (size i)
  let K := I.image bin
  let G := carrierGroup I size
  let m := fun g => ∑ i ∈ G g, (size i : ℝ)
  let H := fun g h => ∑ i ∈ G g, ∑ j ∈ G h, w i j
  let near := fun g h => g ≤ h+d ∧ h ≤ g+d
  have groupSum (f : ι → ℝ) : ∑ g ∈ K, ∑ i ∈ G g, f i = ∑ i ∈ I, f i :=
    sum_fiberwise_of_maps_to (g := bin) (t := K) (fun i hi => mem_image_of_mem bin hi) f
  have total : (∑ g ∈ K, ∑ h ∈ K, H g h) = ∑ i ∈ I, ∑ j ∈ I, w i j := by
    have row g : (∑ h ∈ K, H g h) = ∑ i ∈ G g, ∑ j ∈ I, w i j := by
      dsimp only [H]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => groupSum (w i)
    simp_rw [row]
    exact groupSum _
  have hm : (∑ g ∈ K, m g / N) ≤ 1 := by
    rw [← sum_div,div_le_one hN]
    exact (groupSum _).trans_le mass
  have hmpos (g) (_ : g ∈ K) : 0 ≤ m g / N := div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) hN.le
  have hbound (g) (_ : g ∈ K) (h) (_ : h ∈ K) : H g h / N^2 ≤ m g/N*(m h/N) := by
    have hab : H g h ≤ m g*m h := by
      dsimp only [H,m]
      rw [sum_mul]
      apply sum_le_sum
      intro i hi
      rw [mul_sum]
      exact sum_le_sum fun j hj => bound i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
    rw [div_mul_div_comm,← sq]
    exact div_le_div_of_nonneg_right hab (sq_nonneg N)
  have hsupp (g) (_ : g ∈ K) (h) (_ : h ∈ K) (nf : ¬near g h) : H g h/N^2=0 := by
    apply div_eq_zero_iff.mpr (Or.inl ?_)
    apply sum_eq_zero
    intro i hi
    apply sum_eq_zero
    intro j hj
    obtain ⟨hi,eg⟩ := mem_filter.mp hi
    obtain ⟨hj,eh⟩ := mem_filter.mp hj
    apply support _ hi _ hj
    rintro ⟨h₁,h₂⟩
    apply nf
    rw [← eg,← eh]
    exact ⟨comparable_dyadic_indices hA h₁,comparable_dyadic_indices hA h₂⟩
  have hdense : δ ≤ ∑ g ∈ K, ∑ h ∈ K, H g h/N^2 := by
    simp only [← sum_div,total]
    exact (le_div_iff₀ (sq_pos_of_pos hN)).mpr dense
  have rows (g) (_ : g ∈ K) : (K.filter (near g)).card ≤ 2*d+1 := neighboring_dyadic_count K g d
  have cols (h) (_ : h ∈ K) : (K.filter (fun g => near g h)).card ≤ 2*d+1 := by
    simpa only [near,and_comm] using neighboring_dyadic_count K h d
  obtain ⟨g,_,h,_,ne,mg,mh,gh⟩ := heavy_neighboring_carrier_groups K K near
    (fun g hg => by convert rows g hg using 1; congr 1; ext; simp)
    (fun h hh => by convert cols h hh using 1; congr 1; ext; simp)
    (fun g => m g/N) (fun g => m g/N) (fun g h => H g h/N^2) hδ hu (by exact_mod_cast cutoff)
    hmpos hmpos hm hm hbound hsupp hdense
  exact ⟨g,h,ne.1,ne.2,(le_div_iff₀ hN).mp mg,(le_div_iff₀ hN).mp mh,
    (le_div_iff₀ (sq_pos_of_pos hN)).mp gh⟩

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceCarrierDoubling.lean` -/

/-! A dense bipartite reflection graph contains a large piece with small doubling.
This is the extraction step used for the popular midpoints in Appendix B. -/

namespace ErdosPinnedDistances
open _root_.Finset
open scoped Pointwise
noncomputable section
open Classical

private def commonTargets {α β : Type*} (B : Finset β) (r : α → β → Prop) (x z : α) :=
  B.filter (fun y => r x y ∧ r z y)

/-- Given a bipartite graph of density at least 1/k, find a large neighborhood S and
a subset W retaining half of it. Every pair in W has many two-step paths through S
whose two links each have many common targets. -/
private theorem rich_bridge_set {α β : Type*} {A : Finset α} {B : Finset β}
    (ha : A.Nonempty) (hb : B.Nonempty) (r : α → β → Prop) {k : ℝ} (hk : 1 ≤ k)
    (dense : (A.card : ℝ)*B.card ≤ k * ∑ y ∈ B, ((A.filter (fun x => r x y)).card : ℝ)) :
    ∃ S ⊆ A, ∃ W ⊆ S,
      (A.card : ℝ) ≤ 2*k*S.card ∧ (S.card : ℝ) ≤ 2*W.card ∧
      ∀ x ∈ W, ∀ y ∈ W,
        (S.card : ℝ) ≤ 2*((S.filter (fun z =>
          (B.card : ℝ) ≤ 64*k^2*(commonTargets B r x z).card ∧
          (B.card : ℝ) ≤ 64*k^2*(commonTargets B r y z).card)).card : ℝ) := by
  let K := 64*k^2
  let bad := fun x z => K*(commonTargets B r x z).card < B.card
  let D := (A ×ˢ A).filter (fun q => bad q.1 q.2)
  let has := fun (q : α × α) y => r q.1 y ∧ r q.2 y
  let N := fun y => A.filter (fun x => r x y)
  let d := fun y => (D.filter (fun q => has q y)).card
  have hK : 0 < K := by dsimp [K]; positivity
  have hAp : (0:ℝ) < A.card := by exact_mod_cast ha.card_pos
  have hD : (D.card : ℝ) ≤ (A.card : ℝ)^2 := by
    have h := card_le_card (filter_subset (fun q : α × α => bad q.1 q.2) (A ×ˢ A))
    rw [card_product,← sq] at h
    exact_mod_cast h
  have counts : (∑ y ∈ B, (d y : ℝ)) = ∑ q ∈ D, ((commonTargets B r q.1 q.2).card : ℝ) := by
    exact_mod_cast (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := D) (t := B) has).symm
  have sparse : K * ∑ y ∈ B, (d y : ℝ) ≤ B.card*(A.card : ℝ)^2 := by
    rw [counts,mul_sum]
    calc
      _ ≤ ∑ _q ∈ D, (B.card : ℝ) := sum_le_sum fun q hq => ((mem_filter.mp hq).2 : bad q.1 q.2).le
      _ ≤ _ := by simpa [mul_comm] using mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg B.card)
  have total : (∑ y ∈ B, ((A.card : ℝ)^2 + K*d y)) ≤
      ∑ y ∈ B, 2*k*A.card*(N y).card := by
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    simp only [sum_const,nsmul_eq_mul]
    have h := mul_le_mul_of_nonneg_left dense (le_of_lt hAp)
    dsimp [N]
    nlinarith only [sparse,h]
  obtain ⟨v,_,hv⟩ := exists_le_of_sum_le hb total
  let S := N v
  have hS : S ⊆ A := filter_subset ..
  have hSv : (A.card : ℝ) ≤ 2*k*S.card := by
    change _ ≤ 2*k*(N v).card
    nlinarith only [hv,hAp,mul_nonneg hK.le (Nat.cast_nonneg (d v))]
  have hSv' : 0 < (S.card : ℝ) := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*k by linarith) h]
  have hbad : 16*(d v : ℝ) ≤ (S.card : ℝ)^2 := by
    change (A.card : ℝ)^2 + 64*k^2*d v ≤ 2*k*A.card*S.card at hv
    have h1 := mul_le_mul_of_nonneg_right hSv (show 0 ≤ 2*k*S.card by positivity)
    have hk' : 0 < k^2 := by positivity
    by_contra! hn
    nlinarith only [hv,h1,mul_lt_mul_of_pos_left hn hk',sq_nonneg (A.card : ℝ)]
  let degree := fun x => (S.filter (bad x)).card
  have size_bad : ∑ x ∈ S, degree x = d v := by
    have heq : (S ×ˢ S).filter (fun q => bad q.1 q.2) = D.filter (fun q => has q v) := by
      ext q
      simp only [S,N,D,has,mem_filter,mem_product]
      tauto
    conv_rhs =>
      rw [← show ((S ×ˢ S).filter (fun q => bad q.1 q.2)).card = d v from congrArg card heq,
        card_eq_sum_ones,sum_filter,sum_product]
    apply sum_congr rfl
    intro x _
    rw [show degree x = (S.filter (bad x)).card from rfl,card_eq_sum_ones,sum_filter]
  let W := S.filter (fun x => 4*(degree x : ℝ) ≤ S.card)
  have hW : W ⊆ S := filter_subset ..
  have rem : ((S \ W).card : ℝ) = (S.card : ℝ) - W.card := by
    rw [card_sdiff_of_subset hW,Nat.cast_sub (card_le_card hW)]
  have hWsize : (S.card : ℝ) ≤ 2*W.card := by
    have h1 : ((S \ W).card : ℝ) * S.card ≤ 4*∑ x ∈ S \ W, (degree x : ℝ) := by
      rw [mul_sum, ← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun x hx => le_of_lt (lt_of_not_ge (fun h =>
        (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)))
    have h2 : (∑ x ∈ S \ W, (degree x : ℝ)) ≤ d v := by
      rw [← size_bad,Nat.cast_sum]
      exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => by positivity)
    rw [rem] at h1
    by_contra! hn
    nlinarith only [h1,h2,hbad,mul_lt_mul_of_pos_right hn hSv',sq_nonneg (S.card : ℝ)]
  refine ⟨S,hS,W,hW,hSv,hWsize,?_⟩
  intro x hx y hy
  let T := S.filter (fun z => ¬bad x z ∧ ¬bad y z)
  have hT : T ⊆ S := filter_subset ..
  have hcov : S \ T ⊆ S.filter (bad x) ∪ S.filter (bad y) := by
    intro z hz
    obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
    simp only [T,mem_filter,hz,true_and,not_and,not_not] at hn
    by_cases h : bad x z
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hz,hn h⟩)
  have hc := (card_le_card hcov).trans (card_union_le _ _)
  have hs : (S.card : ℝ) - T.card ≤ degree x + degree y := by
    rw [card_sdiff_of_subset hT] at hc
    rw [← Nat.cast_sub (card_le_card hT)]
    exact_mod_cast (show S.card - T.card ≤ degree x + degree y from hc)
  have hx' := (mem_filter.mp hx).2
  have hy' := (mem_filter.mp hy).2
  change 4*(degree x : ℝ) ≤ S.card at hx'
  change 4*(degree y : ℝ) ≤ S.card at hy'
  have hfinal : (S.card : ℝ) ≤ 2*T.card := by linarith
  simpa [T,bad,K] using hfinal

private def fourDiff (q : (ℝ × ℝ) × ℝ × ℝ) := (q.1.1-q.1.2+q.2.1-q.2.2)/2

private theorem reflected_path_count (B T : Finset ℝ) (x y : ℝ) (d : ℝ) (hd : x-y=d) :
    (∑ z ∈ T, (commonTargets B (fun a b => 2*a-b ∈ B) x z).card *
      (commonTargets B (fun a b => 2*a-b ∈ B) y z).card) ≤
      (((B ×ˢ B) ×ˢ (B ×ˢ B)).filter (fun q => fourDiff q = d)).card := by
  let choices z := (commonTargets B (fun a b => 2*a-b ∈ B) x z) ×ˢ
    (commonTargets B (fun a b => 2*a-b ∈ B) y z)
  let f : (Σ _ : ℝ, ℝ × ℝ) → (ℝ × ℝ) × ℝ × ℝ := fun ⟨z,a,b⟩ =>
    ((2*x-a,2*z-a),2*z-b,2*y-b)
  have maps : Set.MapsTo f (T.sigma choices) (((B ×ˢ B) ×ˢ (B ×ˢ B)).filter (fun q => fourDiff q = d)) := by
    rintro ⟨z,a,b⟩ h
    obtain ⟨_,ha,hb⟩ := (show z ∈ T ∧ a ∈ commonTargets B _ x z ∧ b ∈ commonTargets B _ y z by
      simpa only [mem_coe,mem_sigma,choices,mem_product] using h)
    simp only [commonTargets,mem_filter] at ha hb
    obtain ⟨_,hxa,hza⟩ := ha
    obtain ⟨_,hyb,hzb⟩ := hb
    exact mem_filter.mpr ⟨mk_mem_product (mk_mem_product hxa hza) (mk_mem_product hzb hyb),by
      dsimp [fourDiff,f]; linarith⟩
  have hinj : Function.Injective f := by
    rintro ⟨z,a,b⟩ ⟨Z,A,C⟩ h
    simp only [f,Prod.mk.injEq] at h
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := h
    have e₁ : a = A := by linarith
    have e₂ : z = Z := by linarith
    have e₃ : b = C := by linarith
    subst A; subst Z; subst C
    rfl
  simpa only [card_sigma,choices,card_product] using card_le_card_of_injOn f maps hinj.injOn

/-- Quantitative small-difference subset from the popular-midpoint condition.
The edge from u to b means that b has reflected partner 2u-b in B. -/
theorem reflected_difference_piece {A B : Finset ℝ} (ha : A.Nonempty) (hb : B.Nonempty)
    {k : ℝ} (hk : 1 ≤ k) (dense : (A.card : ℝ)*B.card ≤
      k * ∑ b ∈ B, ((A.filter (fun x => 2*x-b ∈ B)).card : ℝ)) :
    ∃ W ⊆ A, (A.card : ℝ) ≤ 4*k*W.card ∧
      (A.card : ℝ)*(W-W).card ≤ 4*k*(64*k^2)^2 * (B.card : ℝ)^2 := by
  let r := fun (x b : ℝ) => 2*x-b ∈ B
  let K := 64*k^2
  let F := fun d => (((B ×ˢ B) ×ˢ (B ×ˢ B)).filter (fun q => fourDiff q = d)).card
  obtain ⟨S,hS,W,hW,hAS,hSW,bridges⟩ := rich_bridge_set ha hb r hk (by
    convert dense using 1
    congr 1
    apply sum_congr rfl
    intro y _
    congr 2
    ext x
    simp [r])
  refine ⟨W,hW.trans hS,?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hSW (show 0 ≤ 2*k by linarith)]
  have hK : 0 < K := by dsimp [K]; positivity
  have hks : 0 ≤ k := by linarith
  have rich (d : ℝ) (hd : d ∈ W-W) :
      (S.card : ℝ)*(B.card : ℝ)^2 ≤ 2*K^2*(F d : ℝ) := by
    obtain ⟨x,hx,y,hy,hxy⟩ := mem_sub.mp hd
    let T := S.filter (fun z => (B.card : ℝ) ≤ K*(commonTargets B r x z).card ∧
      (B.card : ℝ) ≤ K*(commonTargets B r y z).card)
    have hT : (S.card : ℝ) ≤ 2*T.card := bridges x hx y hy
    let cnt := fun z => (commonTargets B r x z).card * (commonTargets B r y z).card
    have product (z : ℝ) (hz : z ∈ T) : (B.card : ℝ)^2 ≤ K^2 * (cnt z : ℝ) := by
      obtain ⟨_,hxz,hyz⟩ := mem_filter.mp hz
      have h := mul_le_mul hxz hyz (Nat.cast_nonneg _) (hxz.trans' (Nat.cast_nonneg _))
      dsimp [cnt]
      push_cast
      nlinarith only [h]
    have hsum := sum_le_sum product
    rw [sum_const,nsmul_eq_mul,← mul_sum] at hsum
    have hcount : (∑ z ∈ T, (cnt z : ℝ)) ≤ F d := by
      exact_mod_cast reflected_path_count B T x y d hxy
    nlinarith only [mul_le_mul_of_nonneg_right hT (sq_nonneg (B.card : ℝ)),
      hsum,mul_le_mul_of_nonneg_left hcount (sq_nonneg K)]
  have htotal : ∑ d ∈ W-W, (F d : ℝ) ≤ (B.card : ℝ)^4 := by
    have h := card_le_card (filter_subset (fun q => fourDiff q ∈ W-W) ((B ×ˢ B) ×ˢ (B ×ˢ B)))
    rw [← sum_card_fiberwise_eq_card_filter _ _ fourDiff,card_product,card_product] at h
    norm_cast
    convert h using 1; ring
  have h := sum_le_sum rich
  rw [sum_const,nsmul_eq_mul,← mul_sum] at h
  have hBp : 0 < (B.card : ℝ)^2 := by exact sq_pos_of_pos (by exact_mod_cast hb.card_pos)
  apply (mul_le_mul_iff_left₀ hBp).mp
  change _ ≤ (4*k*K^2*(B.card : ℝ)^2)*_
  have hmid := h.trans (mul_le_mul_of_nonneg_left htotal (show 0 ≤ 2*K^2 by positivity))
  have hleft := mul_le_mul_of_nonneg_right hAS
    (show 0 ≤ ((W-W).card : ℝ)*(B.card : ℝ)^2 by positivity)
  nlinarith only [hleft,mul_le_mul_of_nonneg_left hmid (show 0 ≤ 2*k by positivity)]

/-- A dense reflected-partner relation between comparably sized coordinate sets supplies
the small-doubling piece needed for the projections onto common coordinates. -/
theorem reflected_small_doubling_piece {A B : Finset ℝ} (ha : A.Nonempty) (hb : B.Nonempty)
    {k l : ℝ} (hk : 1 ≤ k) (hsize : (B.card : ℝ) ≤ l*A.card)
    (dense : (A.card : ℝ)*B.card ≤ k * ∑ b ∈ B, ((A.filter (fun x => 2*x-b ∈ B)).card : ℝ)) :
    ∃ W ⊆ A, (A.card : ℝ) ≤ 4*k*W.card ∧
      ((W+W).card : ℝ) ≤ (16*k^2*(64*k^2)^2*l^2)^2 * W.card := by
  obtain ⟨W,hWA,hlarge,hdiff⟩ := reflected_difference_piece ha hb hk dense
  refine ⟨W,hWA,hlarge,?_⟩
  have ha' : (0 : ℝ) < A.card := by exact_mod_cast ha.card_pos
  have hw' : (0 : ℝ) < W.card := by
    by_contra! h
    have hz : (W.card : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [hz,mul_zero] at hlarge
    linarith
  let c := 4*k*(64*k^2)^2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hd : ((W-W).card : ℝ) ≤ 16*k^2*(64*k^2)^2*l^2*W.card := by
    apply (mul_le_mul_iff_right₀ ha').mp
    calc
      _ ≤ c*(B.card : ℝ)^2 := hdiff
      _ ≤ c*(l*A.card)^2 := by gcongr
      _ = A.card * ((c*l^2)*A.card) := by ring
      _ ≤ A.card * ((c*l^2)*(4*k*W.card)) := by gcongr
      _ = _ := by dsimp [c]; ring
  have hr : ((W+W).card : ℝ)*W.card ≤ ((W-W).card : ℝ)^2 := by
    rw [sq]
    exact_mod_cast ruzsa_triangle_inequality_add_sub_sub W W W
  apply (mul_le_mul_iff_left₀ hw').mp
  calc
    _ ≤ ((W-W).card : ℝ)^2 := hr
    _ ≤ (16*k^2*(64*k^2)^2*l^2*W.card)^2 := by gcongr
    _ = _ := by ring

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceCarrierPieces.lean` -/

/-! Selecting one small-doubling piece on each source line. -/

namespace ErdosPinnedDistances
open _root_.Finset
open scoped Pointwise
noncomputable section
open Classical

private theorem maximal_piece_score {α : Type*} (A : Finset α)
    (good : Finset α → Prop) (empty : good ∅) (score : Finset α → ℝ)
    (hscore : ∀ R, 0 ≤ score R)
    (addScore : ∀ R ⊆ A, ∀ W ⊆ R, score R = score (R \ W) + score W)
    {d e : ℝ} (hd : 0 < d)
    (extract : ∀ R ⊆ A, e < score R → ∃ W ⊆ R, good W ∧ d ≤ W.card) :
    ∃ W ⊆ A, good W ∧ d*score A ≤ d*e + A.card*score W := by
  let pieces := A.powerset.filter good
  have hne : pieces.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),empty⟩⟩
  obtain ⟨W,hW,hmax⟩ := exists_max_image pieces score hne
  refine ⟨W,mem_powerset.mp (mem_filter.mp hW).1,(mem_filter.mp hW).2,?_⟩
  have bound (n : ℕ) (R : Finset α) (hR : R ⊆ A) (hn : R.card = n) :
      d*score R ≤ d*e + R.card*score W := by
    induction n using Nat.strong_induction_on generalizing R with
    | h n ih =>
      by_cases hs : score R ≤ e
      · linarith [mul_le_mul_of_nonneg_left hs hd.le,mul_nonneg (Nat.cast_nonneg R.card) (hscore W)]
      obtain ⟨U,hU,hg,hu⟩ := extract R hR (lt_of_not_ge hs)
      have huc : 0 < U.card := by exact_mod_cast (hd.trans_le hu)
      have hcount := card_sdiff_add_card_eq_card hU
      have hprev := ih (R \ U).card (by omega) (R \ U) (sdiff_subset.trans hR) rfl
      have hM : score U ≤ score W := hmax U (mem_filter.mpr ⟨mem_powerset.mpr (hU.trans hR),hg⟩)
      have hcd : ((R \ U).card : ℝ) + U.card = R.card := by exact_mod_cast hcount
      rw [addScore R hR U hU]
      nlinarith only [hprev,mul_le_mul_of_nonneg_left hM hd.le,
        mul_le_mul_of_nonneg_right hu (hscore W),
        congrArg (fun x : ℝ => x*score W) hcd]
  exact bound A.card A Subset.rfl rfl

theorem carrier_affine_sumset_card (A : Finset ℝ) {a : ℝ} (h : a ≠ 0) (o : ℝ) :
    ((A.image (fun x => o+a*x)) + (A.image (fun x => o+a*x))).card = (A+A).card := by
  have he : A.image (fun x => o+a*x) + A.image (fun x => o+a*x) =
      (A+A).image (fun u => 2*o+a*u) := by
    ext z
    constructor
    · intro hz
      obtain ⟨p,hp,q,hq,rfl⟩ := mem_add.mp hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
      exact mem_image.mpr ⟨x+y,add_mem_add hx hy,by ring⟩
    · intro hz
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hp
      refine mem_add.mpr ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,?_⟩
      ring
  rw [he,card_image_of_injective]
  exact fun _ _ eq => (mul_right_inj' h).mp (add_left_cancel eq)

private theorem affine_inj {a : ℝ} (ha : a ≠ 0) (o : ℝ) :
    Function.Injective (fun x => o+a*x) :=
  fun _ _ e => (mul_right_inj' ha).mp (add_left_cancel e)

/-- Extract a source-coordinate piece when the images of its points in one target
form a dense reflected-partner graph. -/
theorem affine_reflected_piece (R B : Finset ℝ) (hR : R.Nonempty) (hB : B.Nonempty)
    {a : ℝ} (ha : a ≠ 0) (o : ℝ) {k l : ℝ} (hk : 1 ≤ k) (hs : (B.card : ℝ) ≤ l*R.card)
    (dense : (R.card : ℝ)*B.card ≤ k * ∑ b ∈ B,
      (((R.image (fun x => o+a*x)).filter (fun u => 2*u-b ∈ B)).card : ℝ)) :
    ∃ W ⊆ R, (R.card : ℝ) ≤ 4*k*W.card ∧ ((W+W).card : ℝ) ≤
      (16*k^2*(64*k^2)^2*l^2)^2*W.card := by
  let f := fun x => o+a*x
  have hinj := affine_inj ha o
  have H := card_image_of_injective R hinj
  obtain ⟨U,hU,hc,hu⟩ := reflected_small_doubling_piece (hR.image f) hB hk
    (by rwa [show (R.image f).card = R.card from H]) (by rwa [show (R.image f).card = R.card from H])
  let W := R.filter (fun x => f x ∈ U)
  have im : W.image f = U := by
    ext u
    constructor
    · rintro h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hv).2
    · intro h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp (hU h)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hv,h⟩)
  have Wc : U.card = W.card := im ▸ card_image_of_injective W hinj
  refine ⟨W,filter_subset ..,?_,?_⟩
  · rwa [← Wc,← H]
  · rwa [← carrier_affine_sumset_card W ha o, ← Wc, show W.image (fun x => o+a*x) = U from im]

private theorem midpoint_density (U B : Finset ℝ) (k : ℝ)
    (rich : ∀ u ∈ U, (B.card : ℝ) ≤ k*((B.filter (fun b => 2*u-b ∈ B)).card : ℝ)) :
    (U.card : ℝ)*B.card ≤ k*∑ b ∈ B, ((U.filter (fun u => 2*u-b ∈ B)).card : ℝ) := by
  have count : (∑ u ∈ U, (B.filter (fun b => 2*u-b ∈ B)).card) =
      ∑ b ∈ B, (U.filter (fun u => 2*u-b ∈ B)).card := by
    convert sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := U) (t := B) (fun u b => 2*u-b ∈ B) using 1
    all_goals apply sum_congr rfl; intro _ _; congr 1
  have h := sum_le_sum rich
  rw [sum_const,nsmul_eq_mul,← mul_sum,← Nat.cast_sum,count,Nat.cast_sum] at h
  exact h

set_option maxHeartbeats 700000 in
/-- One small-doubling source piece captures a definite proportion of the popular
coordinates whenever their mean per target exceeds t. A perpendicular target may
be given the empty E. Here E j contains the source abscissae of the popular projections. -/
theorem select_reflected_source_piece {ι : Type*} (A : Finset ℝ) (J : Finset ι)
    (E B : ι → Finset ℝ) (a o : ι → ℝ) {t k l : ℝ} (ht : 0 < t) (hk : 1 ≤ k)
    (hl : 0 ≤ l) (ha : ∀ j ∈ J, (E j).Nonempty → a j ≠ 0)
    (hb : ∀ j ∈ J, (B j).Nonempty) (hs : ∀ j ∈ J, ((B j).card : ℝ) ≤ l*t)
    (hpop : ∀ j ∈ J, ∀ x ∈ E j, ((B j).card : ℝ) ≤ k *
      (((B j).filter (fun b => 2*(o j+a j*x)-b ∈ B j)).card : ℝ)) :
    ∃ W ⊆ A, ((W+W).card : ℝ) ≤ (16*k^2*(64*k^2)^2*l^2)^2*W.card ∧
      t*(∑ j ∈ J, ((A ∩ E j).card : ℝ)) ≤ t*(J.card*t) +
        4*k*A.card*(∑ j ∈ J, ((W ∩ E j).card : ℝ)) := by
  let C := (16*k^2*(64*k^2)^2*l^2)^2
  let score := fun (R : Finset ℝ) => ∑ j ∈ J, ((R ∩ E j).card : ℝ)
  let good := fun (W : Finset ℝ) => ((W+W).card : ℝ) ≤ C*W.card
  have hpos : 0 < 4*k := by linarith
  have add (R : Finset ℝ) (_ : R ⊆ A) (W : Finset ℝ) (hW : W ⊆ R) :
      score R = score (R \ W) + score W := by
    simp only [score,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    have he : (R ∩ E j) \ (W ∩ E j) = (R \ W) ∩ E j := by ext; simp; tauto
    have hs' : W ∩ E j ⊆ R ∩ E j := inter_subset_inter_right hW
    have h := card_sdiff_add_card_eq_card hs'
    rw [he] at h
    exact_mod_cast h.symm
  have extract (R : Finset ℝ) (_ : R ⊆ A) (he : J.card*t < score R) :
      ∃ W ⊆ R, good W ∧ t/(4*k) ≤ W.card := by
    have hx : ∃ j ∈ J, t < ((R ∩ E j).card : ℝ) := by
      by_contra! hn
      exact he.not_ge (by simpa [score] using sum_le_sum hn)
    obtain ⟨j,hj,hbig⟩ := hx
    let D := R ∩ E j
    have hD : D.Nonempty := card_pos.mp (by exact_mod_cast ht.trans hbig)
    have ha' := ha j hj (hD.mono inter_subset_right)
    have hl' : ((B j).card : ℝ) ≤ l*D.card := (hs j hj).trans (mul_le_mul_of_nonneg_left hbig.le hl)
    let f := fun x => o j+a j*x
    have edge (u) (hu : u ∈ D.image f) : ((B j).card : ℝ) ≤
        k*(((B j).filter (fun b => 2*u-b ∈ B j)).card : ℝ) := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      exact hpop j hj x (mem_inter.mp hx).2
    have hden := midpoint_density (D.image f) (B j) k edge
    rw [card_image_of_injective D (affine_inj ha' (o j))] at hden
    obtain ⟨W,hW,hsize,hd⟩ := affine_reflected_piece D (B j) hD (hb j hj) ha' (o j) hk hl' hden
    exact ⟨W,hW.trans inter_subset_left,hd,(div_le_iff₀ hpos).mpr (by dsimp [D] at hsize; linarith only [hbig,hsize])⟩
  have hempty : good ∅ := by change (((∅ : Finset ℝ)+∅).card : ℝ) ≤ C*(∅ : Finset ℝ).card; simp
  obtain ⟨W,hW,hg,hscore⟩ := maximal_piece_score A good hempty score
    (fun _ => sum_nonneg fun _ _ => Nat.cast_nonneg _) add (div_pos ht hpos) extract
  refine ⟨W,hW,hg,?_⟩
  change t*score A ≤ t*(J.card*t) + 4*k*A.card*score W
  have hc := mul_le_mul_of_nonneg_left hscore hpos.le
  field_simp [hpos.ne'] at hc
  nlinarith only [hc]

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceCarrierProjections.lean` -/

/-! Common projection coordinates of two source lines in Appendix B. -/

namespace ErdosPinnedDistances
open _root_.Finset
noncomputable section
open Classical

/-- Cauchy–Schwarz on a finite ambient set bounds the overlaps of its source subsets. -/
private theorem overlap_sq_bound {ι α : Type*} (I : Finset ι) (C : Finset α) (N : ι → Finset α)
    (hN : ∀ i ∈ I, N i ⊆ C) :
    (∑ i ∈ I, (N i).card)^2 ≤ C.card * ∑ p ∈ I ×ˢ I, ((N p.1) ∩ (N p.2)).card := by
  let n := fun z => (I.filter (fun i => z ∈ N i)).card
  have rows (i : ι) (hi : i ∈ I) : C.bipartiteAbove (fun j z => z ∈ N j) i = N i := by
    ext z
    rw [mem_bipartiteAbove]
    exact and_iff_right_of_imp (fun h => hN i hi h)
  have rowSum : ∑ i ∈ I, (N i).card = ∑ z ∈ C, n z := by
    calc
      _ = ∑ i ∈ I, (C.bipartiteAbove (fun j z => z ∈ N j) i).card := sum_congr rfl fun i hi => congrArg card (rows i hi).symm
      _ = _ := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun j z => z ∈ N j)
  let both := fun (p : ι × ι) z => z ∈ N p.1 ∧ z ∈ N p.2
  have rowPair (p) (hp : p ∈ I ×ˢ I) : C.bipartiteAbove both p = N p.1 ∩ N p.2 := by
    ext z
    simp only [mem_bipartiteAbove,both,mem_inter]
    exact and_iff_right_of_imp (fun h => hN _ (mem_product.mp hp).1 h.1)
  have colPair z : (I ×ˢ I).bipartiteBelow both z =
      (I.filter (fun i => z ∈ N i)) ×ˢ (I.filter (fun i => z ∈ N i)) := by
    ext p
    simp only [mem_bipartiteBelow,both,mem_filter,mem_product]
    tauto
  have pairSum : (∑ p ∈ I ×ˢ I, ((N p.1) ∩ (N p.2)).card) = ∑ z ∈ C, (n z)^2 := by
    calc
      _ = ∑ p ∈ I ×ˢ I, (C.bipartiteAbove both p).card := sum_congr rfl fun p hp => congrArg card (rowPair p hp).symm
      _ = ∑ z ∈ C, ((I ×ˢ I).bipartiteBelow both z).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow both
      _ = _ := sum_congr rfl fun z _ => by rw [colPair,card_product,sq]
  rw [rowSum,pairSum]
  simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) C 1 n

/-- The sum of the squares bound on the common coordinates on all targets j. -/
theorem projection_overlap_bound {ι κ α : Type*} (I : Finset ι) (J : Finset κ) (S : κ → Finset α)
    (X : ι → κ → Finset α) (hX : ∀ i ∈ I, ∀ j ∈ J, X i j ⊆ S j) :
    (∑ i ∈ I, ∑ j ∈ J, (X i j).card)^2 ≤
      (∑ j ∈ J, (S j).card) * ∑ p ∈ I ×ˢ I, ∑ j ∈ J, ((X p.1 j) ∩ (X p.2 j)).card := by
  let _ : DecidableEq (Σ _ : κ, α) := Classical.decEq _
  let C := J.sigma S
  let N := fun i => J.sigma (X i)
  have inc (i) (hi : i ∈ I) : N i ⊆ C := fun z hz => by
    obtain ⟨hj,hz⟩ := mem_sigma.mp hz
    exact mem_sigma.mpr ⟨hj,hX i hi z.1 hj hz⟩
  have h := overlap_sq_bound I C N inc
  have inter (i k : ι) : N i ∩ N k = J.sigma (fun j => X i j ∩ X k j) := by
    ext z
    simp [N,and_assoc,and_left_comm]
  have he : (∑ p ∈ I ×ˢ I, (N p.1 ∩ N p.2).card) = ∑ p ∈ I ×ˢ I, ∑ j ∈ J, (X p.1 j ∩ X p.2 j).card := by
    apply sum_congr rfl
    intro p _
    rw [inter,card_sigma]
  calc
    _ ≤ C.card * ∑ p ∈ I ×ˢ I, (N p.1 ∩ N p.2).card := by simpa only [card_sigma,N] using h
    _ = _ := by rw [he]; simp [C,card_sigma]

/-- Quantitative projection pigeonhole. A set of at most a 1/(4k²) fraction of
forbidden ordered pairs can exclude all parallel sources. Among the remaining pairs,
one has at least |J|/(4k²) targets with at least T/(4k²) shared coordinates. -/
theorem exists_common_projection_targets {ι κ α : Type*} {I : Finset ι} {J : Finset κ}
    (hi : I.Nonempty) (hj : J.Nonempty) (S : κ → Finset α) (X : ι → κ → Finset α)
    (hX : ∀ i ∈ I, ∀ j ∈ J, X i j ⊆ S j) {T k : ℝ} (hT : 0 < T) (hk : 1 ≤ k)
    (hcap : ∀ j ∈ J, ((S j).card : ℝ) ≤ T)
    (dense : T*I.card*J.card ≤ k * ∑ i ∈ I, ∑ j ∈ J, ((X i j).card : ℝ))
    (F : Finset (ι × ι)) (few : 4*k^2*F.card ≤ (I.card : ℝ)^2) :
    ∃ u ∈ I ×ˢ I, u ∉ F ∧ (J.card : ℝ) ≤ 4*k^2*((J.filter (fun j =>
      T ≤ 4*k^2 * ((X u.1 j ∩ X u.2 j).card : ℝ))).card : ℝ) := by
  let c := 4*k^2
  let pairs := I ×ˢ I
  let n := fun (u : ι × ι) j => ((X u.1 j ∩ X u.2 j).card : ℝ)
  let m := ∑ i ∈ I, ∑ j ∈ J, ((X i j).card : ℝ)
  let g := fun u => J.filter (fun j => T ≤ c*n u j)
  let v := fun u => ∑ j ∈ J, n u j
  let V := ∑ u ∈ pairs, v u
  have hp : 0 < (I.card : ℝ) := by exact_mod_cast hi.card_pos
  have hq : 0 < (J.card : ℝ) := by exact_mod_cast hj.card_pos
  have hc : 0 < c := by dsimp [c]; positivity
  have hV : 0 ≤ V := by dsimp [V,v,n]; positivity
  have htotal : (∑ j ∈ J, ((S j).card : ℝ)) ≤ (J.card : ℝ)*T := by
    simpa using sum_le_sum hcap
  have hcs : m^2 ≤ (∑ j ∈ J, ((S j).card : ℝ))*V := by
    dsimp [m,V,v,pairs,n]
    exact_mod_cast projection_overlap_bound I J S X hX
  have hlower : T*(I.card : ℝ)^2*J.card ≤ k^2*V := by
    apply (mul_le_mul_iff_left₀ (mul_pos hT hq)).mp
    change T*I.card*J.card ≤ k*m at dense
    have hs := pow_le_pow_left₀ (show (0:ℝ) ≤ T*I.card*J.card by positivity) dense 2
    have hh := hcs.trans (mul_le_mul_of_nonneg_right htotal hV)
    nlinarith only [hs,mul_le_mul_of_nonneg_left hh (sq_nonneg k)]
  have hmax (u : ι × ι) (hu : u ∈ pairs) (j) (h : j ∈ J) : n u j ≤ T := by
    have hinc := (inter_subset_left : X u.1 j ∩ X u.2 j ⊆ X u.1 j).trans (hX _ (mem_product.mp hu).1 _ h)
    exact (Nat.cast_le.mpr (card_le_card hinc)).trans (hcap j h)
  by_contra! none
  have row (u) (hu : u ∈ pairs) (hF : u ∉ F) : c*v u ≤ 2*J.card*T := by
    have pt (j) (hj' : j ∈ J) : c*n u j ≤ T + (if j ∈ g u then c*T else 0) := by
      by_cases hg : j ∈ g u
      · rw [ite_eq_left hg]
        linarith [mul_le_mul_of_nonneg_left (hmax u hu j hj') hc.le]
      · rw [ite_eq_right hg,add_zero]
        exact le_of_lt (lt_of_not_ge (fun ht => hg (mem_filter.mpr ⟨hj',ht⟩)))
    have h := sum_le_sum pt
    have hg : J.filter (fun j => j ∈ g u) = g u := by ext j; simp [g]
    rw [← mul_sum,sum_add_distrib,← sum_filter,hg] at h
    have hn : c*((g u).card : ℝ) < J.card := none u hu hF
    dsimp [v]
    simp only [sum_const,nsmul_eq_mul] at h
    nlinarith only [h,mul_le_mul_of_nonneg_right hn.le hT.le]
  have per (u) (hu : u ∈ pairs) :
      c*v u ≤ 2*J.card*T + (if u ∈ F then c*J.card*T else 0) := by
    by_cases hf : u ∈ F
    · rw [ite_eq_left hf]
      have h : v u ≤ J.card*T := by simpa [v] using sum_le_sum (hmax u hu)
      nlinarith only [mul_le_mul_of_nonneg_left h hc.le,mul_nonneg hq.le hT.le]
    · simpa [hf] using row u hu hf
  have h := sum_le_sum per
  rw [← mul_sum,sum_add_distrib] at h
  have cardPairs : (pairs.card : ℝ) = (I.card : ℝ)^2 := by simp [pairs,sq]
  have FF : pairs.filter (fun u => u ∈ F) ⊆ F := fun u hu => (mem_filter.mp hu).2
  have hF : ((pairs.filter (fun u => u ∈ F)).card : ℝ) ≤ (F.card : ℝ) := by
    exact_mod_cast card_le_card FF
  rw [← sum_filter] at h
  simp only [sum_const,nsmul_eq_mul,cardPairs] at h
  change c*V ≤ _ at h
  change c*F.card ≤ (I.card : ℝ)^2 at few
  have pos : 0 < T*(I.card : ℝ)^2*J.card := by positivity
  have hfk := mul_le_mul_of_nonneg_right hF (show 0 ≤ c*J.card*T by positivity)
  have hadd := mul_le_mul_of_nonneg_right few (show 0 ≤ (J.card : ℝ)*T by positivity)
  dsimp [c] at h hfk hadd
  nlinarith only [h,hfk,hadd,hlower,pos]

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceCarrierAssembly.lean` -/

/-! Finite assembly of the common-projection and adjacent-ray bounds. -/

namespace ErdosPinnedDistances
open _root_.Finset
open scoped Pointwise
noncomputable section
open Classical

/-- Once two sources have been selected, their many targets are bounded by their
sumsets. Source coordinates are centered at the intersection of their lines. The
exclusivity condition is the one-active-carrier-per-orientation condition for a pin. -/
theorem shared_targets_bound {ι : Type*} (J : Finset ι) (U V : Finset ℝ)
    (E H : ι → Finset ℝ) (a b o : ι → ℝ) (t : ℕ)
    (hE : ∀ j ∈ J, E j ⊆ U) (hH : ∀ j ∈ J, H j ⊆ V) (hb : ∀ j ∈ J, b j ≠ 0)
    (hits : ∀ j ∈ J, 2*t+1 ≤ (((E j).image (fun x => o j+a j*x)) ∩
      ((H j).image (fun x => o j+b j*x))).card)
    (exclusive : ∀ j ∈ J, ∀ k ∈ J, a j/b j = a k/b k → ∀ x ∈ E j, x ∈ E k → j=k) :
    J.card*(2*t+1)*t^2 ≤ U.card*(2*t^2+2*(U+U).card*(V+V).card) := by
  let dir := fun j => a j/b j
  let D := J.image dir
  have packed := projected_slopes_bound J U V a b o t hb (fun j hj =>
    (hits j hj).trans (card_le_card (inter_subset_inter (image_subset_image (hE j hj))
      (image_subset_image (hH j hj)))))
  change D.card*t^2 ≤ _ at packed
  have rich (j) (hj : j ∈ J) : 2*t+1 ≤ (E j).card := (hits j hj).trans
    ((card_le_card inter_subset_left).trans card_image_le)
  let f : (Σ _ : ι, ℝ) → ℝ × ℝ := fun q => (dir q.1,q.2)
  have map : Set.MapsTo f (J.sigma E) ((D ×ˢ U : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
    intro q hq
    obtain ⟨hj,hx⟩ := mem_sigma.mp hq
    change (dir q.1, q.2) ∈ D ×ˢ U
    exact mem_product.mpr ⟨mem_image_of_mem _ hj,hE q.1 hj hx⟩
  have inj : Set.InjOn f (J.sigma E) := by
    rintro ⟨j,x⟩ hx ⟨k,y⟩ hy eq
    obtain ⟨hj,hx⟩ := mem_sigma.mp hx
    obtain ⟨hk,hy⟩ := mem_sigma.mp hy
    obtain ⟨hd,rfl⟩ := Prod.mk.inj eq
    obtain rfl := exclusive j hj k hk hd x hx hy
    rfl
  have count := card_le_card_of_injOn f map inj
  rw [card_product,card_sigma] at count
  have low : J.card*(2*t+1) ≤ ∑ j ∈ J, (E j).card := by simpa using sum_le_sum rich
  calc
    _ ≤ D.card*U.card*t^2 := Nat.mul_le_mul_right _ (low.trans count)
    _ = U.card*(D.card*t^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ packed

private def translateSites (A : Finset ℝ) (v : ℝ) := A.image (fun x => -v+1*x)

private theorem translate_project (E : Finset ℝ) (v a o : ℝ) :
    (translateSites E v).image (fun x => (o+a*v)+a*x) = E.image (fun x => o+a*x) := by
  rw [translateSites,image_image]
  apply image_congr
  intro x _
  dsimp
  ring

set_option maxHeartbeats 800000 in
/-- Explicit target-family bound after selecting one small-doubling set per source.
For a permitted source pair, the two scalars supplied by crossing are coordinates
of their common point on their respective source lines. -/
theorem selected_carrier_targets_bound {ι κ : Type*} {I : Finset ι} {J : Finset κ}
    (hi : I.Nonempty) (hj : J.Nonempty) (W : ι → Finset ℝ) (E : ι → κ → Finset ℝ)
    (S : κ → Finset ℝ) (a o : ι → κ → ℝ) (F : Finset (ι × ι)) {T k : ℝ}
    (hT : 0 < T) (hk : 1 ≤ k) (hS : ∀ j ∈ J, ((S j).card : ℝ) ≤ T)
    (sub : ∀ i ∈ I, ∀ j ∈ J, E i j ⊆ W i)
    (popular : ∀ i ∈ I, ∀ j ∈ J, ∀ x ∈ E i j, o i j+a i j*x ∈ S j)
    (nonperp : ∀ i ∈ I, ∀ j ∈ J, (E i j).Nonempty → a i j ≠ 0)
    (dense : T*I.card*J.card ≤ k*∑ i ∈ I, ∑ j ∈ J, ((E i j).card : ℝ))
    (few : 4*k^2*F.card ≤ (I.card : ℝ)^2)
    (crossing : ∀ u ∈ I ×ˢ I, u ∉ F → ∃ v w : ℝ, ∀ j ∈ J,
      o u.1 j+a u.1 j*v = o u.2 j+a u.2 j*w)
    (exclusive : ∀ u ∈ I ×ˢ I, u ∉ F → ∀ j ∈ J, ∀ h ∈ J,
      a u.2 j ≠ 0 → a u.2 h ≠ 0 → a u.1 j/a u.2 j = a u.1 h/a u.2 h → ∀ x ∈ E u.1 j, x ∈ E u.1 h → j=h)
    {A D : ℝ} {t : ℕ} (hW : ∀ i ∈ I, ((W i).card : ℝ) ≤ A)
    (hD : ∀ i ∈ I, ((W i+W i).card : ℝ) ≤ D)
    (ht : 4*k^2*(2*t+1) ≤ T) :
    (J.card : ℝ)*(2*t+1)*(t : ℝ)^2 ≤ 4*k^2*A*(2*(t : ℝ)^2+2*(D : ℝ)^2) := by
  let X := fun i j => (E i j).image (fun x => o i j+a i j*x)
  have hx (i) (h : i ∈ I) (j) (h' : j ∈ J) : (X i j).card = (E i j).card := by
    rcases (E i j).eq_empty_or_nonempty with he | he
    · simp [X,he]
    · exact card_image_of_injective _ (fun _ _ eq => (mul_right_inj' (nonperp i h j h' he)).mp (add_left_cancel eq))
  have hd : T*I.card*J.card ≤ k*∑ i ∈ I, ∑ j ∈ J, ((X i j).card : ℝ) := by
    convert dense using 1
    congr 1
    exact sum_congr rfl fun i h => sum_congr rfl fun j hj' => congrArg Nat.cast (hx i h j hj')
  have hX (i) (h : i ∈ I) (j) (h' : j ∈ J) : X i j ⊆ S j := by
    rintro b hb
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hb
    exact popular i h j h' x hx'
  obtain ⟨u,hu,hF,hmany⟩ := exists_common_projection_targets hi hj S X hX hT hk hS hd F few
  let G := J.filter (fun j => T ≤ 4*k^2*((X u.1 j ∩ X u.2 j).card : ℝ))
  have hG : (J.card : ℝ) ≤ 4*k^2*G.card := hmany
  have hh (j) (h : j ∈ G) : 2*t+1 ≤ (X u.1 j ∩ X u.2 j).card := by
    have hpos : 0 < 4*k^2 := by positivity
    exact_mod_cast (mul_le_mul_iff_right₀ hpos).mp (ht.trans (mem_filter.mp h).2)
  obtain ⟨v,w,hvw⟩ := crossing u hu hF
  obtain ⟨hu₁,hu₂⟩ := mem_product.mp hu
  let O := fun j => o u.1 j + a u.1 j*v
  let U := translateSites (W u.1) v
  let V := translateSites (W u.2) w
  let E₁ := fun j => translateSites (E u.1 j) v
  let E₂ := fun j => translateSites (E u.2 j) w
  have h₁ (j) (h : j ∈ G) : E₁ j ⊆ U := image_subset_image (sub _ hu₁ _ (mem_filter.mp h).1)
  have h₂ (j) (h : j ∈ G) : E₂ j ⊆ V := image_subset_image (sub _ hu₂ _ (mem_filter.mp h).1)
  have hden (j) (h : j ∈ G) : a u.2 j ≠ 0 := by
    apply nonperp _ hu₂ _ (mem_filter.mp h).1
    have hp : (X u.1 j ∩ X u.2 j).Nonempty := card_pos.mp (by have := hh j h; omega)
    exact image_nonempty.mp (hp.mono inter_subset_right : (X u.2 j).Nonempty)
  have hf (j) (h : j ∈ G) :
      2*t+1 ≤ ((E₁ j).image (fun x => O j+a u.1 j*x) ∩
                (E₂ j).image (fun y => O j+a u.2 j*y)).card := by
    change 2*t+1 ≤ ((translateSites _ v).image (fun x => (o u.1 j+a u.1 j*v)+a u.1 j*x) ∩ _).card
    rw [translate_project]
    change 2*t+1 ≤ (X u.1 j ∩ (translateSites _ w).image (fun y => (o u.1 j+a u.1 j*v)+a u.2 j*y)).card
    rw [hvw j (mem_filter.mp h).1,translate_project]
    exact hh j h
  have hex (j) (hj' : j ∈ G) (h) (h' : h ∈ G) (e : a u.1 j/a u.2 j = a u.1 h/a u.2 h)
      (x) (hxj : x ∈ E₁ j) (hxh : x ∈ E₁ h) : j = h := by
    obtain ⟨z,hz,ez⟩ := mem_image.mp hxj
    obtain ⟨y,hy,ey⟩ := mem_image.mp hxh
    have eq : z = y := by linarith only [ez,ey]
    subst y
    exact exclusive u hu hF j (mem_filter.mp hj').1 h (mem_filter.mp h').1 (hden j hj') (hden h h') e z hz hy
  have count := shared_targets_bound G U V E₁ E₂ (a u.1) (a u.2) O t h₁ h₂ hden hf hex
  have hUU : (U+U).card = (W u.1+W u.1).card := carrier_affine_sumset_card (W u.1) one_ne_zero (-v)
  have hVV : (V+V).card = (W u.2+W u.2).card := carrier_affine_sumset_card (W u.2) one_ne_zero (-w)
  rw [hUU,hVV] at count
  have hU : (U.card : ℝ) ≤ A := (Nat.cast_le.mpr (card_image_le : U.card ≤ (W u.1).card)).trans (hW _ hu₁)
  have cnt : (G.card : ℝ)*(2*t+1)*(t : ℝ)^2 ≤ U.card*(2*(t : ℝ)^2+2*(W u.1+W u.1).card*(W u.2+W u.2).card) := by exact_mod_cast count
  have hn' : (G.card : ℝ)*(2*t+1)*(t : ℝ)^2 ≤ A*(2*(t : ℝ)^2+2*D^2) := by
    apply cnt.trans
    have h₁ := hD _ hu₁
    have h₂ := hD _ hu₂
    have prod := mul_le_mul h₁ h₂ (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h₁)
    rw [sq D,mul_assoc 2]
    exact mul_le_mul hU (add_le_add_right (mul_le_mul_of_nonneg_left prod zero_le_two) _)
      (by positivity) ((Nat.cast_nonneg _).trans hU)
  have hq := mul_le_mul_of_nonneg_right hG (show (0:ℝ) ≤ (2*t+1)*(t : ℝ)^2 by positivity)
  nlinarith only [hq,mul_le_mul_of_nonneg_left hn' (show 0 ≤ 4*k^2 by positivity)]

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceCarrierEstimate.lean` -/

/-! The finite two-family reflected-partner estimate of Appendix B in scalar line
coordinates. The constants are explicit and independent of the line populations. -/

namespace ErdosPinnedDistances
open _root_.Finset
open scoped Pointwise
noncomputable section
/-- Constants for the projected-overlap and the small-doubling bounds at density 1/k. -/
def overlapFactor (k : ℝ) := 256*k^4
def reflectedDoublingFactor (k : ℝ) := (16*(2*k)^2*(64*(2*k)^2)^2*(4*k)^2)^2

private theorem retained_mass {N k p q H Z : ℝ} (hN : 0 < N) (hk : 0 < k)
    (hf : N*p*q ≤ 2*k*H)
    (hs : N/(4*k)*H ≤ p*(N/(4*k)*(q*(N/(4*k)))) + 8*k*N*Z) :
    2*k*N*p*q ≤ 256*k^4*Z := by
  have nn : (4*k)^2 * (N/(4*k)*H) ≤ (4*k)^2*(p*(N/(4*k)*(q*(N/(4*k))))+8*k*N*Z) :=
    mul_le_mul_of_nonneg_left hs (sq_nonneg _)
  have hh : 4*k*N*H ≤ p*q*N^2+128*k^3*N*Z := by
    convert nn using 1 <;> field_simp; ring
  apply (mul_le_mul_iff_left₀ hN).mp
  nlinarith only [mul_le_mul_of_nonneg_left hf (show 0 ≤ 4*k*N by positivity),
    mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*k by positivity)]

set_option maxHeartbeats 1200000 in
/-- If nonperpendicular reflected pairs have positive density and parallel source pairs are
rare, the target population is bounded. The hypotheses crossing and exclusive describe
the source intersections and the restriction on parallel targets in line coordinates. -/
theorem reflected_carrier_family_bound {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (hi : I.Nonempty) (hj : J.Nonempty) (A : ι → Finset ℝ) (B : κ → Finset ℝ)
    (a o : ι → κ → ℝ) (F : Finset (ι × ι)) {N k : ℝ}
    (hN : 0 < N) (hk : 1 ≤ k) (hA : ∀ i ∈ I, ((A i).card : ℝ) ≤ N)
    (hB : ∀ j ∈ J, ((B j).card : ℝ) ≤ N) (hne : ∀ j ∈ J, (B j).Nonempty)
    (dense : N^2*I.card*J.card ≤ k*nonperpPartnerCount I J A B a o)
    (few : 4*(overlapFactor k)^2*F.card ≤ (I.card : ℝ)^2)
    (crossing : ∀ u ∈ I ×ˢ I, u ∉ F → ∃ v w : ℝ, ∀ j ∈ J,
      o u.1 j+a u.1 j*v = o u.2 j+a u.2 j*w)
    (exclusive : ∀ u ∈ I ×ˢ I, u ∉ F → ∀ j ∈ J, ∀ h ∈ J,
      a u.2 j ≠ 0 → a u.2 h ≠ 0 → a u.1 j/a u.2 j = a u.1 h/a u.2 h →
      ∀ x ∈ A u.1, (reflectedBases (B j) (o u.1 j+a u.1 j*x)).Nonempty →
        (reflectedBases (B h) (o u.1 h+a u.1 h*x)).Nonempty → j=h)
    {t : ℕ} (ht : 4*(overlapFactor k)^2*(2*t+1) ≤ 2*k*N) :
    (J.card : ℝ)*(2*t+1)*(t : ℝ)^2 ≤
      4*(overlapFactor k)^2*N*(2*(t : ℝ)^2+2*(reflectedDoublingFactor k*N)^2) := by
  let S := fun j => popularMidpoints (B j) N k
  let E := fun i j => popularAbscissae (A i) (B j) (a i j) (o i j) N k
  let score := fun i (R : Finset ℝ) => ∑ j ∈ J, ((R ∩ E i j).card : ℝ)
  let d := N/(4*k)
  have hp : 0 < k := by linarith
  have hd : 0 < d := div_pos hN (by positivity)
  have hdk : 4*k*d = N := by dsimp [d]; field_simp
  have hfull : N*I.card*J.card ≤ 2*k*∑ i ∈ I, score i (A i) := by
    have h := popular_abscissae_density I J A B a o hN hp hA hB dense
    have he i j : A i ∩ E i j = E i j := inter_eq_right.mpr (filter_subset ..)
    simpa only [score,he,E] using h
  have pick (i : ι) : ∃ W ⊆ A i, ((W+W).card : ℝ) ≤ reflectedDoublingFactor k*W.card ∧
      d*score i (A i) ≤ d*(J.card*d) + 8*k*(A i).card*score i W := by
    apply (select_reflected_source_piece (A i) J (E i) B (a i) (o i) hd (show 1 ≤ 2*k by linarith)
      (show 0 ≤ 4*k by linarith) (fun j _ h => ?_) hne (fun j hj' => ?_)
      (fun j _ x hx => ?_)).imp
    · rintro W ⟨hs,hg,he⟩
      exact ⟨hs,hg,by dsimp [score]; linarith only [he]⟩
    · obtain ⟨x,hx⟩ := h
      exact (mem_filter.mp hx).2.1
    · simpa only [hdk] using hB j hj'
    · have hrich := (mem_filter.mp (mem_filter.mp hx).2.2).2
      have hsub : reflectedBases (B j) (o i j+a i j*x) ⊆
          (B j).filter (fun b => 2*(o i j+a i j*x)-b ∈ B j) :=
        fun b hb => mem_filter.mpr ⟨(mem_filter.mp hb).1,(mem_filter.mp hb).2.1⟩
      exact (hB j ‹j ∈ J›).trans (hrich.trans (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (card_le_card hsub)) (by positivity)))
  choose W hW hD hscore using pick
  let Z := fun i j => W i ∩ E i j
  have hsum : d*∑ i ∈ I, score i (A i) ≤ I.card*(d*(J.card*d)) + (8*k*N)*∑ i ∈ I, score i (W i) := by
    have row i (h : i ∈ I) : d*score i (A i) ≤ d*(J.card*d) + (8*k*N)*score i (W i) := by
      apply (hscore i).trans
      have hs : 0 ≤ score i (W i) := sum_nonneg fun _ _ => Nat.cast_nonneg _
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hA i h) (by positivity)) hs) _
    have h := sum_le_sum row
    rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at h
    exact h
  have retained : 2*k*N*I.card*J.card ≤ overlapFactor k*∑ i ∈ I, ∑ j ∈ J, ((Z i j).card : ℝ) := by
    change 2*k*N*I.card*J.card ≤ 256*k^4*∑ i ∈ I, score i (W i)
    exact retained_mass hN hp hfull hsum
  have proj (i) (_ : i ∈ I) (j) (_ : j ∈ J) (x) (hx : x ∈ Z i j) :
      o i j+a i j*x ∈ S j := (mem_filter.mp (mem_inter.mp hx).2).2.2
  have nz (i) (_ : i ∈ I) (j) (_ : j ∈ J) (h : (Z i j).Nonempty) : a i j ≠ 0 := by
    obtain ⟨x,hx⟩ := h
    exact (mem_filter.mp (mem_inter.mp hx).2).2.1
  have bases (i j x) (hx : x ∈ E i j) : (reflectedBases (B j) (o i j+a i j*x)).Nonempty := by
    have h := (mem_filter.mp (mem_filter.mp hx).2.2).2
    apply card_pos.mp
    by_contra! hn
    have he := Nat.eq_zero_of_le_zero hn
    rw [he,Nat.cast_zero,mul_zero] at h
    linarith
  exact selected_carrier_targets_bound hi hj W Z S a o F (by positivity)
    (show 1 ≤ overlapFactor k by dsimp [overlapFactor]; nlinarith [one_le_pow₀ hk (n := 4)])
    (fun j hj' => popular_midpoints_card hN hp.le (B j) (hB j hj'))
    (fun _ _ _ _ => inter_subset_left) proj nz retained few crossing
    (fun u hu hf j hj' h hh hjnz hhnz eq x hx hy => exclusive u hu hf j hj' h hh
      hjnz hhnz eq x (hW _ (mem_inter.mp hx).1)
        (bases _ _ _ (mem_inter.mp hx).2) (bases _ _ _ (mem_inter.mp hy).2))
    (fun i h => (Nat.cast_le.mpr (card_le_card (hW i))).trans (hA i h))
    (fun i h => (hD i).trans (mul_le_mul_of_nonneg_left
      ((Nat.cast_le.mpr (card_le_card (hW i))).trans (hA i h)) (by dsimp [reflectedDoublingFactor]; positivity)))
    ht

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceCarrierScale.lean` -/

/-! Eliminate the auxiliary ray richness via a floor at a fixed fraction of the
coordinate population scale in Appendix B. -/

namespace ErdosPinnedDistances
noncomputable section

theorem bounded_target_count_from_scales {q k K C N : ℝ} (hq : 0 ≤ q)
    (hk : 1 ≤ k) (hK : 1 ≤ K) (hs : 16*K^2 ≤ N)
    (all : ∀ t : ℕ, 4*K^2*(2*t+1) ≤ 2*k*N →
      q*(2*t+1)*(t : ℝ)^2 ≤ 4*K^2*N*(2*(t : ℝ)^2+2*(C*N)^2)) :
    q ≤ 8*K^2*(1+C^2)*(16*K^2)^3 := by
  have hK2 : 1 ≤ K^2 := one_le_pow₀ hK
  have hN : 0 < N := by linarith
  have hd : 0 < 8*K^2 := by positivity
  let t := ⌊N/(8*K^2)⌋₊
  have floor_le : (t : ℝ) ≤ N/(8*K^2) := Nat.floor_le (by positivity)
  have lt_add : N/(8*K^2) < (t : ℝ)+1 := Nat.lt_floor_add_one _
  have hlow0 := (div_lt_iff₀ hd).mp lt_add
  have hfloor := (le_div_iff₀ hd).mp floor_le
  have hmin : N ≤ 16*K^2*(t : ℝ) := by nlinarith only [hs,hlow0]
  have hr : 4*K^2*(2*(t : ℝ)+1) ≤ 2*k*N := by
    nlinarith only [hfloor,hs,mul_le_mul_of_nonneg_right hk hN.le]
  have ht : (t : ℝ) ≤ N := by nlinarith only [hfloor,mul_le_mul_of_nonneg_right hK2 (Nat.cast_nonneg t)]
  have hpos : 0 < (t : ℝ) := by
    by_contra! hz
    nlinarith only [hmin,hN,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 16*K^2 by positivity) hz]
  have h := all t hr
  have hcube := pow_le_pow_left₀ hN.le hmin 3
  have hts := pow_le_pow_left₀ (Nat.cast_nonneg t) ht 2
  apply (mul_le_mul_iff_left₀ (pow_pos hpos 3)).mp
  calc
    q*(t : ℝ)^3 ≤ q*(2*t+1)*(t : ℝ)^2 := by nlinarith only [mul_nonneg hq (sq_nonneg (t : ℝ)),mul_nonneg hq (pow_nonneg hpos.le 3)]
    _ ≤ 4*K^2*N*(2*(t : ℝ)^2+2*(C*N)^2) := h
    _ ≤ 4*K^2*N*(2*N^2+2*(C*N)^2) := by gcongr
    _ = 8*K^2*(1+C^2)*N^3 := by ring
    _ ≤ 8*K^2*(1+C^2)*(16*K^2*(t : ℝ))^3 := by gcongr
    _ = (8*K^2*(1+C^2)*(16*K^2)^3)*(t : ℝ)^3 := by ring

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceCarrierFamily.lean` -/

/-! Appendix B for actual Euclidean lines in a no-four-cocircular point set. -/

namespace ErdosPinnedDistances
open _root_.Finset
noncomputable section
open Classical

/-- The number of ordered source–target site pairs with a distinct reflected partner on
their target line, including perpendicular source and target lines. -/
def reflectedPartnerCount {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (M : ι → CarrierFrame) (D : κ → CarrierFrame) (A : ι → Finset ℝ) (B : κ → Finset ℝ) : ℝ :=
  ∑ i ∈ I, ∑ x ∈ A i, ∑ j ∈ J, ((reflectedBases (B j) ((D j).projection ((M i).site x))).card : ℝ)

def parallelSourcePairs {ι : Type*} (I : Finset ι) (M : ι → CarrierFrame) :=
  (I ×ˢ I).filter (fun p => (M p.1).parallel (M p.2))

theorem perpendicular_partner_loss {ι κ : Type*} {P : Finset Plane} (hP : NoFourCocircular P)
    (I : Finset ι) (J : Finset κ) (M : ι → CarrierFrame) (D : κ → CarrierFrame)
    (A : ι → Finset ℝ) (B : κ → Finset ℝ) {N : ℝ} (hN : 0 ≤ N)
    (hA : ∀ i ∈ I, ((A i).card : ℝ) ≤ N) (hB : ∀ j ∈ J, ((B j).card : ℝ) ≤ N)
    (targets : Set.InjOn (fun j => (D j).line) (J : Set κ))
    (sites : ∀ j ∈ J, ∀ b ∈ B j, (D j).site b ∈ P) :
    reflectedPartnerCount I J M D A B ≤
      nonperpPartnerCount I J A B (fun i j => (M i).coeff (D j)) (fun i j => (M i).offset (D j)) +
        I.card*N^2 := by
  let cnt := fun (i : ι) x (j : κ) => ((reflectedBases (B j) ((D j).projection ((M i).site x))).card : ℝ)
  let bad := fun (i : ι) (j : κ) => (M i).coeff (D j)=0
  have one (i x) : (∑ j ∈ J, if bad i j then cnt i x j else 0) ≤ N := by
    exact perpendicular_partner_at_pin hP J (M i) D B ((M i).site x) hN hB targets sites
  let reg := fun i x j => if ¬bad i j then cnt i x j else 0
  have per (i) (x) : ∑ j ∈ J, cnt i x j ≤ (∑ j ∈ J, reg i x j) + N := by
    have spl (j) : cnt i x j = reg i x j + (if bad i j then cnt i x j else 0) := by
      by_cases he : bad i j <;> simp [reg,he]
    calc
      _ = (∑ j ∈ J, reg i x j) + ∑ j ∈ J, if bad i j then cnt i x j else 0 := by
        rw [← sum_add_distrib]; exact sum_congr rfl (fun j _ => spl j)
      _ ≤ _ := by linarith only [one i x]
  have sumReg (i) : (∑ x ∈ A i, ∑ j ∈ J, reg i x j) = ∑ j ∈ J, ∑ x ∈ A i,
      (if (M i).coeff (D j) ≠ 0 then ((reflectedBases (B j) ((M i).offset (D j)+(M i).coeff (D j)*x)).card : ℝ) else 0) := by
    rw [sum_comm]
    simp only [reg,bad,cnt,CarrierFrame.project_site,ne_eq]
  have row (i) (hi : i ∈ I) : (∑ x ∈ A i, ∑ j ∈ J, cnt i x j) ≤
      (∑ x ∈ A i, ∑ j ∈ J, reg i x j) + N^2 := by
    have h := sum_le_sum (fun x (_ : x ∈ A i) => per i x)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul] at h
    nlinarith only [h,mul_le_mul_of_nonneg_right (hA i hi) hN]
  change (∑ i ∈ I, ∑ x ∈ A i, ∑ j ∈ J, cnt i x j) ≤ _
  apply (sum_le_sum row).trans_eq
  simp only [sum_add_distrib,sumReg,sum_const,nsmul_eq_mul,nonperpPartnerCount]

/-- Explicit finite form of Appendix B. Once source and target site sizes are at most
N, a fixed positive density of reflected partners bounds the number of target lines
by a constant depending only on k, provided the source orientations are diffuse. -/
theorem euclidean_carrier_family_bound {ι κ : Type*} {P : Finset Plane} (hP : NoFourCocircular P)
    (I : Finset ι) (J : Finset κ) (hi : I.Nonempty) (hj : J.Nonempty)
    (M : ι → CarrierFrame) (D : κ → CarrierFrame) (A : ι → Finset ℝ) (B : κ → Finset ℝ)
    (targets : Set.InjOn (fun j => (D j).line) (J : Set κ))
    (sites : ∀ j ∈ J, ∀ b ∈ B j, (D j).site b ∈ P) {N k : ℝ} (hk : 1 ≤ k)
    (hs : 16*(overlapFactor (2*k))^2 ≤ N) (hq : 2*k ≤ J.card)
    (hA : ∀ i ∈ I, ((A i).card : ℝ) ≤ N) (hB : ∀ j ∈ J, ((B j).card : ℝ) ≤ N)
    (hne : ∀ j ∈ J, (B j).Nonempty)
    (few : 4*(overlapFactor (2*k))^2*(parallelSourcePairs I M).card ≤ (I.card : ℝ)^2)
    (dense : N^2*I.card*J.card ≤ k*reflectedPartnerCount I J M D A B) :
    (J.card : ℝ) ≤ 8*(overlapFactor (2*k))^2*(1+(reflectedDoublingFactor (2*k))^2)*
      (16*(overlapFactor (2*k))^2)^3 := by
  have hk' : 1 ≤ 2*k := by linarith
  have hK : 1 ≤ overlapFactor (2*k) := by
    dsimp [overlapFactor]
    linarith only [one_le_pow₀ hk' (n := 4)]
  have hN : 0 < N := by nlinarith only [hs,one_le_pow₀ hK (n := 2)]
  have hnp := perpendicular_partner_loss hP I J M D A B hN.le hA hB targets sites
  let a := fun i j => (M i).coeff (D j)
  let o := fun i j => (M i).offset (D j)
  have raw : N^2*I.card*J.card ≤ 2*k*nonperpPartnerCount I J A B a o := by
    have hlow := mul_le_mul_of_nonneg_left hq (show 0 ≤ N^2*(I.card : ℝ) by positivity)
    have hup := mul_le_mul_of_nonneg_left hnp (show 0 ≤ k by linarith)
    dsimp [a,o]
    nlinarith only [hlow,hup,dense]
  apply bounded_target_count_from_scales (Nat.cast_nonneg _) hk' hK hs
  intro t ht
  apply reflected_carrier_family_bound I J hi hj A B a o (parallelSourcePairs I M) hN hk' hA hB hne raw few _ _ ht
  · intro u hu hf
    have hn : ¬ (M u.1).parallel (M u.2) := fun h => hf (mem_filter.mpr ⟨hu,h⟩)
    obtain ⟨v,w,hw⟩ := CarrierFrame.crossing hn
    refine ⟨v,w,fun j _ => ?_⟩
    simpa only [CarrierFrame.project_site,o,a] using congrArg (D j).projection hw
  · intro u hu hf j hj' h hh jd hd eq x _ jr hr
    have hn : ¬ (M u.1).parallel (M u.2) := fun h => hf (mem_filter.mpr ⟨hu,h⟩)
    exact CarrierFrame.exclusive_of_noFour hP hn D B J targets sites hj' hh jd hd eq x jr hr

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceCarrierGroupGeometry.lean` -/

/-! Orientation and population estimates for dyadic families of Euclidean carriers. -/

namespace ErdosPinnedDistances
open _root_.Finset
noncomputable section
open Classical

theorem dyadic_group_range {ι : Type*} {I : Finset ι} {size : ι → ℕ} {i : ι} {g : ℕ}
    (hi : i ∈ carrierGroup I size g) (hpos : 0 < size i) :
    2^g ≤ size i ∧ size i < 2^(g+1) := by
  have eq := (mem_filter.mp hi).2
  rw [← eq]
  exact ⟨Nat.pow_log_le_self _ hpos.ne',Nat.lt_pow_succ_log_self Nat.one_lt_two _⟩

private theorem group_upper {ι : Type*} (I : Finset ι) (size : ι → ℕ) (g : ℕ) :
    (∑ i ∈ carrierGroup I size g, (size i : ℝ)) ≤ (carrierGroup I size g).card*(2:ℝ)^(g+1) := by
  have h (i) (hi : i ∈ carrierGroup I size g) : (size i : ℝ) ≤ (2:ℝ)^(g+1) := by
    rw [← (mem_filter.mp hi).2]
    exact_mod_cast (Nat.lt_pow_succ_log_self Nat.one_lt_two (size i)).le
  simpa using sum_le_sum h

/-- An orientation carrying little total site mass yields few ordered parallel source
pairs inside every dyadic group with appreciable site mass. -/
theorem few_parallel_in_heavy_group {ι : Type*} (I : Finset ι) (M : ι → CarrierFrame)
    (size : ι → ℕ) (g : ℕ) {N u e K : ℝ} (hK : 0 < K) (small : 8*K^2*e ≤ u)
    (hn : 0 ≤ N) (hpos : ∀ i ∈ I, 0 < size i)
    (hor : ∀ i ∈ I, (∑ j ∈ I.filter (fun j => (M i).parallel (M j)), (size j : ℝ)) ≤ e*N)
    (heavy : u*N ≤ ∑ i ∈ carrierGroup I size g, (size i : ℝ)) :
    4*K^2*(parallelSourcePairs (carrierGroup I size g) M).card ≤
      ((carrierGroup I size g).card : ℝ)^2 := by
  let G := carrierGroup I size g
  let row := fun i => G.filter (fun j => (M i).parallel (M j))
  have pop := group_upper I size g
  change _ ≤ (G.card : ℝ)*(2:ℝ)^(g+1) at pop
  rw [pow_succ] at pop
  have per (i) (hi : i ∈ G) : 4*K^2*((row i).card : ℝ) ≤ G.card := by
    have hrow j (hj : j ∈ row i) : (2:ℝ)^g ≤ size j := by
      have hG := (mem_filter.mp hj).1
      exact_mod_cast (dyadic_group_range hG (hpos j (mem_filter.mp hG).1)).1
    have hsub : row i ⊆ I.filter (fun j => (M i).parallel (M j)) :=
      fun j hj => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hj).1).1,(mem_filter.mp hj).2⟩
    have hsum := (sum_le_sum hrow).trans ((sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ => Nat.cast_nonneg (size j))).trans (hor i (mem_filter.mp hi).1))
    rw [sum_const,nsmul_eq_mul] at hsum
    apply (mul_le_mul_iff_left₀ (show (0:ℝ) < 2^g by positivity)).mp
    nlinarith only [mul_le_mul_of_nonneg_left hsum (show 0 ≤ 8*K^2 by positivity),
      mul_le_mul_of_nonneg_right small hn,heavy,pop]
  have eq : (parallelSourcePairs G M).card = ∑ i ∈ G, (row i).card := by
    rw [parallelSourcePairs,card_eq_sum_ones,sum_filter,sum_product]
    apply sum_congr rfl
    intro i _
    conv_rhs => rw [show row i = G.filter (fun j => (M i).parallel (M j)) from rfl,card_eq_sum_ones,sum_filter]
  rw [eq,Nat.cast_sum,mul_sum]
  simpa [sq] using sum_le_sum per

/-- The minimum site population in a group controls the number of carriers in that
group, even when the upper population scale is chosen from its neighboring group. -/
theorem comparable_group_population {ι : Type*} (I : Finset ι) (size : ι → ℕ) {g h d : ℕ}
    (hh : h ≤ g+d) {N : ℝ} (mass : ∑ i ∈ I, (size i : ℝ) ≤ N)
    (hpos : ∀ i ∈ I, 0 < size i) :
    ((carrierGroup I size g).card : ℝ)*(2:ℝ)^(max g h+1) ≤ (2:ℝ)^(d+1)*N := by
  let G := carrierGroup I size g
  have upper : (2:ℝ)^(max g h+1) ≤ (2:ℝ)^(d+1)*2^g := by
    rw [← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    omega
  have per (i) (hi : i ∈ G) : (2:ℝ)^g ≤ size i := by
    exact_mod_cast (dyadic_group_range hi (hpos i (mem_filter.mp hi).1)).1
  have hsum := (sum_le_sum per).trans ((sum_le_sum_of_subset_of_nonneg (filter_subset ..)
    (fun i _ _ => Nat.cast_nonneg (size i))).trans mass)
  rw [sum_const,nsmul_eq_mul] at hsum
  nlinarith only [mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg G.card),
    mul_le_mul_of_nonneg_left hsum (show (0:ℝ) ≤ 2^(d+1) by positivity)]

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceCarrierObstruction.lean` -/

/-! The finite marked-carrier contradiction underlying Appendix C. -/

namespace ErdosPinnedDistances
open _root_.Finset
noncomputable section
open Classical

def targetFamilyCap (k : ℝ) :=
  8*(overlapFactor (2*k))^2*(1+(reflectedDoublingFactor (2*k))^2)*(16*(overlapFactor (2*k))^2)^3

/-- Dense comparable reflected carrier pairs contradict sparse source orientations.
The population cap, minimum carrier size, and orientation cutoff are precisely the
conditions that become eventual at the end of Appendix C. -/
theorem no_dense_comparable_partners {ι : Type*} {P : Finset Plane} (hP : NoFourCocircular P)
    (I : Finset ι) (D : ι → CarrierFrame) (A : ι → Finset ℝ)
    (targets : Set.InjOn (fun i => (D i).line) (I : Set ι))
    (sites : ∀ i ∈ I, ∀ b ∈ A i, (D i).site b ∈ P)
    {N δ u e s k : ℝ} (hN : 0 < N) (hδ : 0 < δ) (hu : 0 < u) (hs : 0 ≤ s) (hk : 1 ≤ k)
    {L d : ℕ} (hL : L ≤ 2^d) (cutoff : 8*(2*(d : ℝ)+1)*u ≤ δ)
    (densityFactor : ((2:ℝ)^(d+1))^2 ≤ k*(δ*u^2/2))
    (mass : ∑ i ∈ I, ((A i).card : ℝ) ≤ N) (maximum : ∀ i ∈ I, ((A i).card : ℝ) ≤ s)
    (minimum : ∀ i ∈ I, 16*(overlapFactor (2*k))^2 ≤ ((A i).card : ℝ))
    (small : 8*(overlapFactor (2*k))^2*e ≤ u)
    (orient : ∀ i ∈ I, (∑ j ∈ I.filter (fun j => (D i).parallel (D j)), ((A j).card : ℝ)) ≤ e*N)
    (escape : (targetFamilyCap k + 2*k)*s < u*N) :
    (assignedPartnerCount I D A (fun i j => (A j).card ≤ L*(A i).card ∧ (A i).card ≤ L*(A j).card) : ℝ)
      < δ*N^2 := by
  let size := fun i => (A i).card
  let rel := fun i j => size j ≤ L*size i ∧ size i ≤ L*size j
  let C := fun i j => ∑ t ∈ A i, ((reflectedBases (A j) ((D j).projection ((D i).site t))).card : ℝ)
  let w := fun i j => if rel i j then C i j else 0
  have hK : 0 < overlapFactor (2*k) := by dsimp [overlapFactor]; positivity
  have hpos (i) (hi : i ∈ I) : 0 < size i := by
    have h := minimum i hi
    exact_mod_cast (show (0:ℝ) < (A i).card from (show 0 < 16*(overlapFactor (2*k))^2 by positivity).trans_le h)
  have Cpos i j : 0 ≤ C i j := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have Ccap i j : C i j ≤ (size i : ℝ)*size j := by
    have pt (t) (_ : t ∈ A i) : ((reflectedBases (A j) ((D j).projection ((D i).site t))).card : ℝ) ≤ (A j).card :=
      Nat.cast_le.mpr (card_le_card (filter_subset ..))
    simpa only [C,size,sum_const,nsmul_eq_mul] using sum_le_sum pt
  have cap i (_ : i ∈ I) j (_ : j ∈ I) : w i j ≤ (size i : ℝ)*size j := by
    dsimp only [w]
    split
    · exact Ccap i j
    · positivity
  have supp i (_ : i ∈ I) j (_ : j ∈ I) (hn : ¬(size i ≤ L*size j ∧ size j ≤ L*size i)) : w i j=0 := by
    have hr : ¬rel i j := fun h => hn ⟨h.2,h.1⟩
    simp only [w,hr,ite_false]
  by_contra! dense
  have raw : δ*N^2 ≤ ∑ i ∈ I, ∑ j ∈ I, w i j := by
    apply dense.trans_eq
    rw [assignedPartnerCount_sum]
  obtain ⟨g,h,gh,hg,mg,mh,weight⟩ := dense_comparable_block I size w hN hδ hu hL cutoff mass cap supp raw
  let G := carrierGroup I size g
  let H := carrierGroup I size h
  let T := (2:ℝ)^(max g h+1)
  have hGN : G.Nonempty := by
    by_contra! empty
    change u*N ≤ ∑ i ∈ G, (size i : ℝ) at mg
    rw [empty,sum_empty] at mg
    exact (mul_pos hu hN).not_ge mg
  have hHN : H.Nonempty := by
    by_contra! empty
    change u*N ≤ ∑ i ∈ H, (size i : ℝ) at mh
    rw [empty,sum_empty] at mh
    exact (mul_pos hu hN).not_ge mh
  have gSize (i) (hi : i ∈ G) : ((A i).card : ℝ) ≤ T := by
    have hh := (dyadic_group_range hi (hpos _ (mem_filter.mp hi).1)).2.le
    exact (show ((A i).card : ℝ) ≤ (2:ℝ)^(g+1) by exact_mod_cast hh).trans
      (pow_le_pow_right₀ (by norm_num) (by omega : g+1 ≤ max g h+1))
  have hSize (i) (hi : i ∈ H) : ((A i).card : ℝ) ≤ T := by
    have hh := (dyadic_group_range hi (hpos _ (mem_filter.mp hi).1)).2.le
    exact (show ((A i).card : ℝ) ≤ (2:ℝ)^(h+1) by exact_mod_cast hh).trans
      (pow_le_pow_right₀ (by norm_num) (by omega : h+1 ≤ max g h+1))
  have hT : 16*(overlapFactor (2*k))^2 ≤ T := by
    obtain ⟨i,hi⟩ := hGN
    exact (minimum i (mem_filter.mp hi).1).trans (gSize _ hi)
  have countCap : u*N ≤ (H.card : ℝ)*s := by
    apply mh.trans
    simpa using sum_le_sum (s := H) (fun i hi => maximum i (mem_filter.mp hi).1)
  have capPos : 0 ≤ targetFamilyCap k := by
    dsimp only [targetFamilyCap]
    positivity
  have big : targetFamilyCap k < H.card ∧ 2*k ≤ H.card := by
    constructor
    · by_contra! hn
      nlinarith only [countCap,escape,mul_le_mul_of_nonneg_right hn hs,
        mul_nonneg (show 0 ≤ 2*k by linarith) hs]
    · by_contra! hn
      nlinarith only [countCap,escape,mul_le_mul_of_nonneg_right hn.le hs,mul_nonneg capPos hs]
  have popG : (G.card : ℝ)*T ≤ (2:ℝ)^(d+1)*N := comparable_group_population I size hg mass hpos
  have popH : (H.card : ℝ)*T ≤ (2:ℝ)^(d+1)*N := by
    simpa only [T,max_comm h g] using comparable_group_population I size gh mass hpos
  have sum_le : (∑ i ∈ G, ∑ j ∈ H, w i j) ≤ reflectedPartnerCount G H D D A A := by
    apply sum_le_sum
    intro i _
    conv_rhs => rw [sum_comm]
    apply sum_le_sum
    intro j _
    dsimp only [w]
    split <;> first | exact le_rfl | exact Cpos i j
  have groupDense : T^2*G.card*H.card ≤ k*reflectedPartnerCount G H D D A A := by
    have hab := mul_le_mul popG popH (mul_nonneg (Nat.cast_nonneg _) (by dsimp [T]; positivity))
      (show 0 ≤ (2:ℝ)^(d+1)*N by positivity)
    nlinarith only [hab,mul_le_mul_of_nonneg_right densityFactor (sq_nonneg N),
      mul_le_mul_of_nonneg_left (weight.trans sum_le) (show 0 ≤ k by linarith)]
  have f := few_parallel_in_heavy_group I D size g hK small hN.le hpos orient mg
  exact big.1.not_ge (euclidean_carrier_family_bound hP G H hGN hHN D D A A
    (targets.mono (filter_subset ..)) (fun i hi => sites i (mem_filter.mp hi).1)
    hk hT big.2 gSize hSize (fun i hi => card_pos.mp (hpos i (mem_filter.mp hi).1)) f groupDense)

private theorem balance_contradiction {N s M z L G one cmp : ℝ}
    (hN : 0 < N) (hM : 0 ≤ M) (hm : M ≤ N) (hs : 0 ≤ s) (hL : 0 < L)
    (hz : z*N^2 ≤ G) (h80 : 80 ≤ z*L) (h80s : 80*s ≤ z*N)
    (hmark : G ≤ 20*one) (hloss : L*one ≤ L*cmp + M^2 + L*M*s)
    (hd : cmp < z/40*N^2) : False := by
  have hh := mul_le_mul_of_nonneg_left (hz.trans hmark) hL.le
  have hM2 := pow_le_pow_left₀ hM hm 2
  have hMs := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm hs) hL.le
  have h₁ := mul_le_mul_of_nonneg_right h80 (sq_nonneg N)
  have h₂ := mul_le_mul_of_nonneg_right h80s (mul_nonneg hL.le hN.le)
  have h₃ := mul_lt_mul_of_pos_left hd hL
  nlinarith only [hh,hM2,hMs,h₁,h₂,h₃,hloss]

/-- Finite analytic input to Appendix C. If a good circle has a marked side except
for one percent of its localized mass, the represented carriers cannot simultaneously
satisfy the large-size, small maximum population, and diffuse-orientation bounds. -/
theorem marked_carrier_obstruction {ι : Type*} {P : Finset Plane} (hP : NoFourCocircular P)
    (I : Finset ι) (D : ι → CarrierFrame) (A : ι → Finset ℝ) (assign : Plane → Option ι)
    (targets : Set.InjOn (fun i => (D i).line) (I : Set ι))
    (sites : ∀ i ∈ I, ∀ b ∈ A i, (D i).site b ∈ P)
    (repr : ∀ x ∈ P, ∀ i, assign x = some i → i ∈ I ∧ ∃ t ∈ A i, (D i).site t = x)
    (v : Plane → ℝ → ℝ) (hv : ∀ x r, 0 ≤ v x r) (hcap : ∀ x r, v x r ≤ 1)
    (hswap : ∀ x ∈ P, ∀ y ∈ P, v x (dist x y) ≤ (51/50 : ℝ)*v y (dist y x))
    (hbad : 100*pairWeightSum P (selectedBaseWeight P v (unmarkedFiber assign)) ≤
      pairWeightSum P (selectedBaseWeight P v id))
    (hclip : 100*(P.card+exceptionalPairs P) ≤ pairWeightSum P (selectedBaseWeight P v id))
    {z u e s k : ℝ} (hN : 0 < P.card) (hz : 0 < z) (hu : 0 < u) (hs : 0 ≤ s) (hk : 1 ≤ k)
    (hgood : z*(P.card : ℝ)^2 ≤ pairWeightSum P (selectedBaseWeight P v id))
    {L d : ℕ} (hL : 1 ≤ L) (hLd : L ≤ 2^d) (h80 : 80 ≤ z*L) (h80s : 80*s ≤ z*P.card)
    (cutoff : 8*(2*(d : ℝ)+1)*u ≤ z/40) (factor : ((2:ℝ)^(d+1))^2 ≤ k*(z/40*u^2/2))
    (mass : ∑ i ∈ I, ((A i).card : ℝ) ≤ P.card) (maximum : ∀ i ∈ I, ((A i).card : ℝ) ≤ s)
    (minimum : ∀ i ∈ I, 16*(overlapFactor (2*k))^2 ≤ ((A i).card : ℝ))
    (small : 8*(overlapFactor (2*k))^2*e ≤ u)
    (orient : ∀ i ∈ I, (∑ j ∈ I.filter (fun j => (D i).parallel (D j)), ((A j).card : ℝ)) ≤ e*P.card)
    (escape : (targetFamilyCap k + 2*k)*s < u*P.card) : False := by
  have marked := marked_mass_forces_carrier_partners P I D A assign repr L hL v hv hcap hswap hbad hclip
  have loss := imbalance_loss_bound hP I D A targets sites L hs maximum
  have noDense := no_dense_comparable_partners hP I D A targets sites (by exact_mod_cast hN)
    (show 0 < z/40 by positivity) hu hs hk hLd cutoff factor mass maximum minimum small orient escape
  exact balance_contradiction (by exact_mod_cast hN)
    (sum_nonneg fun i (_ : i ∈ I) => Nat.cast_nonneg (A i).card) mass hs
    (by exact_mod_cast (show 0 < L by omega)) hgood h80 h80s marked loss noDense

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceCarrierTerminalScale.lean` -/

/-! Choice of all finite carrier cutoffs on a concrete near-extremal sequence. -/

namespace ErdosPinnedDistances
open _root_.Finset _root_.Filter AffineSubspace
noncomputable section
open Classical

theorem lineOccupancy_le_max (P : Finset Plane) (a b : Plane) :
    lineOccupancy P line[ℝ,a,b] ≤ maxLineSites P := by
  let S := P.filter (fun z => z ∈ line[ℝ,a,b])
  have hs : Collinear ℝ (S : Set Plane) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨a,b -ᵥ a,?_⟩
    intro p hp
    obtain ⟨r,hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (mem_filter.mp hp).2
    exact ⟨r,hr.symm⟩
  exact le_sup (s := P.powerset.filter (fun T : Finset Plane => Collinear ℝ (T : Set Plane)))
    (f := card) (mem_filter.mpr ⟨mem_powerset.mpr (filter_subset ..),hs⟩)

theorem NearExtremal.rich_unmarked_sparse {P : ℕ → Finset Plane} (h : NearExtremal P)
    {δ e : ℝ} (hδ : 0 < δ) (he : 0 < e) :
    ∃ K : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      ((richUnmarked (P n) (c*((P n).card:ℝ)^(2/3:ℝ)) (e*(P n).card) K).card:ℝ) ≤ δ*((P n).card:ℝ)^2 := by
  obtain ⟨K,_,c,hc,N,hN⟩ := small_carrier_rich_axis_sparsity (show 0 < δ/3 by positivity)
  obtain ⟨M,hM⟩ := shared_large_carrier_sparsity hc (show 0 < δ/24 by positivity)
  refine ⟨K,c,hc,?_⟩
  filter_upwards [h.growth.eventually_ge_atTop N,h.growth.eventually_ge_atTop M,
    h.growth.eventually_ge_atTop 1,h.lineFraction.eventually_lt_const (show 0 < e*δ/3 by positivity)] with n hn hm hn' hs
  let S := P n
  let m : ℝ := S.card
  let R := c*m^(2/3:ℝ)
  let L := largeCarriers S R
  let V := heavyDirections S L (e*m)
  have hm' : 0 < m := Nat.cast_pos.mpr hn'
  have s : (maxLineSites S:ℝ) ≤ e*δ/3*m := ((div_lt_iff₀ hm').mp hs).le
  have cost : e*(V.card:ℝ) ≤ 1 := by
    have hh := heavy_direction_cost S L (e*m)
    change (e*m)*V.card ≤ m at hh
    apply (mul_le_mul_iff_left₀ hm').mp
    nlinarith only [hh]
  have small : sideCount S S (collisionPairs S K R) ≤ δ/3*m^2 := hN S hn (h.noFour n)
  have shared : ((sharedCarrierSites S L).card:ℝ) ≤ δ/24*m := hM S hm
  have bound := rich_unmarked_bound (h.noFour n) R (e*m) K (maxLineSites S) (fun a b _ => lineOccupancy_le_max S a b)
  have orient : (V.card:ℝ)*maxLineSites S ≤ δ/3*m := by
    calc
      _ ≤ V.card*(e*δ/3*m) := mul_le_mul_of_nonneg_left s (by positivity)
      _ = (e*V.card)*(δ/3*m) := by ring
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right cost (show 0 ≤ δ/3*m by positivity)
  change _ ≤ sideCount S S (collisionPairs S K R) + 8*m*(sharedCarrierSites S L).card + m*V.card*maxLineSites S at bound
  change ((richUnmarked S R (e*m) K).card:ℝ) ≤ δ*m^2
  nlinarith only [bound,small,mul_le_mul_of_nonneg_left shared hm'.le,mul_le_mul_of_nonneg_left orient hm'.le]

private theorem NearExtremal.eventual_minimum {P : ℕ → Finset Plane} (h : NearExtremal P)
    {c : ℝ} (hc : 0 < c) (b : ℝ) :
    ∀ᶠ n in atTop, ∀ l ∈ largeCarriers (P n) (c*((P n).card:ℝ)^(2/3:ℝ)),
      b ≤ (exclusiveSites (P n) (largeCarriers (P n) (c*((P n).card:ℝ)^(2/3:ℝ))) l).card := by
  let C := 160^3*(1/c^3+1/c)
  have hC : 0 < C := by dsimp [C]; positivity
  let r (n : ℕ) := ((P n).card:ℝ)^(1/3:ℝ)
  have grow : Tendsto r atTop atTop := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp
    (tendsto_natCast_atTop_atTop.comp h.growth)
  filter_upwards [grow.eventually_ge_atTop 1,grow.eventually_ge_atTop (80/c),
    grow.eventually_ge_atTop ((C+|b|)/c),h.growth.eventually_ge_atTop 1] with n h₁ h₂ h₃ hn l hl
  let m : ℝ := (P n).card
  let L := largeCarriers (P n) (c*m^(2/3:ℝ))
  have hn' : 1 ≤ m := by dsimp [m]; exact_mod_cast hn
  have eq : (r n)^2 = m^(2/3:ℝ) := by
    dsimp [r,m]; rw [← Real.rpow_mul_natCast (by positivity)]; norm_num
  have hc₂ := (div_le_iff₀ hc).mp h₂
  have hc₃ := (div_le_iff₀ hc).mp h₃
  have h80 : 80 ≤ c*m^(2/3:ℝ) := by
    rw [← eq]; nlinarith only [hc₂,mul_le_mul_of_nonneg_left (le_self_pow₀ h₁ (by decide : 2≠0)) hc.le]
  have HL : (L.card:ℝ) ≤ C*r n := large_carrier_count (P n) hc hn' h80
  have loss := exclusive_population_loss (P := P n) (proper_largeCarriers (P n) _) hl
  have rich := (mem_filter.mp hl).2
  change c*m^(2/3:ℝ) ≤ (lineOccupancy (P n) l:ℝ) at rich
  have loss' : (lineOccupancy (P n) l:ℝ) ≤ (exclusiveSites (P n) L l).card + (L.card:ℝ) := by exact_mod_cast loss
  rw [← eq] at rich
  change b ≤ ((exclusiveSites (P n) L l).card:ℝ)
  nlinarith only [rich,loss',HL,mul_le_mul_of_nonneg_right hc₃ (zero_le_one.trans h₁),
    mul_le_mul_of_nonneg_left h₁ (abs_nonneg b),le_abs_self b]

private theorem choose_terminal_cutoffs {z : ℝ} (hz : 0 < z) :
    ∃ (L d : ℕ) (u k e α : ℝ), 1 ≤ L ∧ L ≤ 2^d ∧ 80 ≤ z*L ∧ 0<u ∧ 1≤k ∧ 0<e ∧ 0<α ∧
      8*(2*(d:ℝ)+1)*u ≤ z/40 ∧ ((2:ℝ)^(d+1))^2 ≤ k*(z/40*u^2/2) ∧
      8*(overlapFactor (2*k))^2*e ≤ u ∧ 80*α ≤ z ∧ (targetFamilyCap k+2*k)*α ≤ u := by
  obtain ⟨L,hL⟩ := exists_nat_gt (80/z)
  have lpos : 0 < L := by exact_mod_cast (show 0 < (L:ℝ) from (show 0 < 80/z by positivity).trans hL)
  let u := (z/40)/(8*(2*(L:ℝ)+1))
  have hu : 0 < u := by dsimp [u]; positivity
  let k := max 1 (((2:ℝ)^(L+1))^2 / (z/40*u^2/2))
  have hk : 1 ≤ k := le_max_left ..
  have hk' : 0 < k := zero_lt_one.trans_le hk
  let D := 8*(overlapFactor (2*k))^2
  have hD : 0 < D := by dsimp [D,overlapFactor]; positivity
  let A := targetFamilyCap k+2*k
  have hA : 0 < A := by dsimp [A,targetFamilyCap,overlapFactor]; positivity
  let α := min (z/80) (u/A)
  have hal : 0 < α := lt_min (by positivity) (by positivity)
  have pow (n : ℕ) : n ≤ 2^n := by induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; have := pow_pos (by decide : 0 < (2:ℕ)) n; omega
  refine ⟨L,L,u,k,u/D,α,lpos,pow L,?_,hu,hk,by positivity,hal,?_,?_,?_,?_,?_⟩
  · have hh := (div_lt_iff₀ hz).mp hL; linarith only [hh]
  · dsimp [u]; rw [mul_div_cancel₀ _ (by positivity : (8*(2*(L:ℝ)+1))≠0)]
  · exact (div_le_iff₀ (by positivity)).mp (le_max_right ..)
  · change D*(u/D) ≤ u; rw [mul_div_cancel₀ _ hD.ne']
  · have hh : α ≤ z/80 := min_le_left ..; linarith
  · have hh := (le_div_iff₀ hA).mp (show α ≤ u/A from min_le_right ..); linarith only [hh]

/-- A near-extremal sequence with a fixed positive good weight eventually violates
the one-percent unmarked inequality for the concrete retained carriers. -/
theorem NearExtremal.retained_obstruction {P : ℕ → Finset Plane} (h : NearExtremal P)
    {z : ℝ} (hz : 0 < z) : ∃ e : ℝ, 0 < e ∧ ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop,
    let S := P n
    let m : ℝ := S.card
    let lines := largeCarriers S (c*m^(2/3:ℝ))
    let assign := siteAssignment S lines (retainedCarriers S lines (e*m))
    ∀ (v : Plane → ℝ → ℝ), (∀ x r, 0 ≤ v x r) → (∀ x r, v x r ≤ 1) →
      (∀ x ∈ S, ∀ y ∈ S, v x (dist x y) ≤ (51/50:ℝ)*v y (dist y x)) →
      z*m^2 ≤ pairWeightSum S (selectedBaseWeight S v id) →
      pairWeightSum S (selectedBaseWeight S v id) <
        100*pairWeightSum S (selectedBaseWeight S v (unmarkedFiber assign)) := by
  obtain ⟨L,d,u,k,e,α,hL,hLd,h80,hu,hk,he,hα,hcut,hfac,hsmall,hα₁,hα₂⟩ := choose_terminal_cutoffs hz
  refine ⟨e,he,?_⟩; intro c hc
  have grow : Tendsto (fun n => ((P n).card:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp h.growth
  filter_upwards [h.eventual_minimum hc (16*(overlapFactor (2*k))^2),
    h.lineFraction.eventually_lt_const hα,h.exceptional.eventually_lt_const (show 0 < z/200 by positivity),
    grow.eventually_ge_atTop (200/z),h.growth.eventually_ge_atTop 1] with n hmin hfrac hex hg hpos
  dsimp only
  let S := P n
  let m : ℝ := S.card
  let lines := largeCarriers S (c*m^(2/3:ℝ))
  let I := retainedCarriers S lines (e*m)
  let A := carrierAbscissae S lines
  let s : ℝ := maxLineSites S
  have mpos : 0 < m := Nat.cast_pos.mpr hpos
  have hs : 0 ≤ s := Nat.cast_nonneg _
  have ssmall : s < α*m := (div_lt_iff₀ mpos).mp hfrac
  have mlarge : 200 ≤ m*z := (div_le_iff₀ hz).mp hg
  have herr : exceptionalPairs S < z/200*m^2 := (div_lt_iff₀ (sq_pos_of_pos mpos)).mp hex
  have proper := proper_largeCarriers S (c*m^(2/3:ℝ))
  have sub : I ⊆ lines := filter_subset ..
  have targets : Set.InjOn (fun i => (CarrierFrame.chart i).line) (I : Set PlanarLine) := by
    intro i hi j hj eq
    dsimp only at eq
    rwa [CarrierFrame.chart_line proper (sub hi),CarrierFrame.chart_line proper (sub hj)] at eq
  have eqCard (i) (hi : i ∈ I) : (A i).card = (exclusiveSites S lines i).card := carrierAbscissae_card proper (sub hi)
  have mass : ∑ i ∈ I, ((A i).card:ℝ) ≤ m := by
    have hm := exclusive_population_bound S lines sub
    have e' : ∑ i ∈ I, (A i).card = ∑ i ∈ I, (exclusiveSites S lines i).card := sum_congr rfl eqCard
    dsimp only [m]
    exact_mod_cast e' ▸ hm
  have maximum (i) (hi : i ∈ I) : ((A i).card:ℝ) ≤ s := by
    obtain ⟨a,b,_,eq⟩ := proper i (sub hi)
    rw [eqCard i hi]
    have hle : (exclusiveSites S lines i).card ≤ lineOccupancy S i := card_le_card sdiff_subset
    dsimp only [s]
    exact_mod_cast hle.trans (eq ▸ lineOccupancy_le_max S a b)
  have minimum (i) (hi : i ∈ I) : 16*(overlapFactor (2*k))^2 ≤ ((A i).card:ℝ) := by rw [eqCard i hi]; exact hmin i (sub hi)
  have hscale : 0 < targetFamilyCap k + 2*k := by
    have hk' : 0 < k := zero_lt_one.trans_le hk
    dsimp [targetFamilyCap,overlapFactor]; positivity
  have escape : (targetFamilyCap k+2*k)*s < u*m :=
    (mul_lt_mul_of_pos_left ssmall hscale).trans_le (by nlinarith only [mul_le_mul_of_nonneg_right hα₂ mpos.le])
  intro v hv hcap hswap hgood
  by_contra! hbad
  have hclip : 100*(m+exceptionalPairs S) ≤ pairWeightSum S (selectedBaseWeight S v id) := by
    apply le_trans _ hgood
    nlinarith only [herr,mul_le_mul_of_nonneg_right mlarge mpos.le]
  exact marked_carrier_obstruction (h.noFour n) I CarrierFrame.chart A _ targets
    (fun i hi _ hb => carrierAbscissae_sites proper (sub hi) hb)
    (fun _ _ _ ha => assignment_representation proper sub ha)
    v hv hcap hswap hbad hclip hpos hz hu hs hk hgood hL hLd h80
    (by nlinarith only [ssmall,mul_le_mul_of_nonneg_right hα₁ mpos.le])
    hcut hfac mass maximum minimum hsmall (fun _ hi => retained_orientation_bound proper (e*m) hi) escape

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceCarrierCollisionLimit.lean` -/

/-! A positive limiting weight cannot concentrate on a closed independent-null
base-pair event. This transfers both graph collisions and either rank-coordinate tie. -/

namespace ErdosPinnedDistances
open _root_.Finset _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology _root_.NNReal BoundedContinuousFunction
noncomputable section
open Classical

def someBaseSide {X : Type*} (E : Set (X × X)) (q : Fin 4 → X) :=
  (q 1,q 2) ∈ E ∨ (q 1,q 3) ∈ E ∨ (q 2,q 3) ∈ E

private theorem pair_event_test {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {E : Set X}
    (hE : IsClosed E) (null : μ E=0) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : X →ᵇ ℝ, (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ 1) ∧ (∀ x ∈ E, f x = 1) ∧ ∫ x, f x ∂μ < ε := by
  let d (n : ℕ) : ℝ := 1/(n+1)
  have pos n : 0 < d n := by dsimp [d]; positivity
  have lim := tendsto_integral_thickenedIndicator_of_isClosed μ hE pos tendsto_one_div_add_atTop_nhds_zero_nat
  have zero : μ.real E = 0 := by simp [Measure.real_def,null]
  obtain ⟨n,hn⟩ := (lim.eventually_lt_const (zero ▸ hε)).exists
  let f := thickenedIndicator (pos n) E
  have le (x : X) : ((f x:ℝ≥0):ℝ) ≤ 1 := by exact_mod_cast thickenedIndicator_le_one (pos n) E x
  exact ⟨BoundedContinuousFunction.mkOfBound ⟨fun x => (f x:ℝ),NNReal.continuous_coe.comp f.continuous⟩
    1 (fun x y => by change dist (f x:ℝ) (f y:ℝ) ≤ 1; rw [Real.dist_eq,abs_le]; constructor <;> linarith [le x,le y,NNReal.coe_nonneg (f x),NNReal.coe_nonneg (f y)]),
    fun x => NNReal.coe_nonneg _,le,fun x hx => by change ((f x:ℝ≥0):ℝ)=1; simp [f,thickenedIndicator_one (pos n) E hx],hn⟩

private theorem good_card_bounds {P : ℕ → Finset Plane} (h : NearExtremal P) :
    ∀ᶠ n in atTop, ((P n).card:ℝ)^2 ≤ (goodSamples (P n)).card ∧
      ((goodSamples (P n)).card:ℝ) ≤ 2*((P n).card:ℝ)^2 := by
  filter_upwards [h.growth.eventually_ge_atTop 4,h.exceptional.eventually_lt_const (by norm_num : (0:ℝ)<1/4)] with n hn he
  let S := P n
  let m : ℝ := S.card
  have H : 4 ≤ m := by dsimp [m,S]; exact_mod_cast hn
  have hp : 0 < m := by linarith only [H]
  have en : 0 ≤ exceptionalPairs S := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num
  have herr : exceptionalPairs S < 1/4*m^2 := (div_lt_iff₀ (sq_pos_of_pos hp)).mp he
  have hc : ((goodSamples S).card:ℝ) = 2*(m*(m-1)-exceptionalPairs S) := (goodSamples_card S).trans (quadrupleCount_eq S)
  change m^2 ≤ (goodSamples S).card ∧ ((goodSamples S).card:ℝ) ≤ 2*m^2
  constructor <;> nlinarith only [hc,en,herr,hp,mul_le_mul_of_nonneg_right H hp.le]

/-- Applies to arbitrary attached site coordinates and to a separate limiting law of
the ordered good quadruples. Exactly three continuous side tests are required. -/
theorem terminal_collision_obstruction {X Ω : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] [TopologicalSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] [MeasurableSingletonClass Ω]
    {P : ℕ → Finset Plane} (near : NearExtremal P) (hne : ∀ n, (P n).Nonempty)
    (hgn : ∀ n, (goodSamples (P n)).Nonempty) (g : ℕ → Plane → X) (attr : ℕ → SamplePoint → Ω)
    (coord : Fin 4 → C(Ω,X))
    (coords : ∀ n q, q ∈ goodSamples (P n) → ∀ i, coord i (attr n q) = g n (sampleCoord q i))
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Ω)
    (site : Tendsto (fun n => empirical (P n) (hne n) (g n)) atTop (𝓝 μ))
    (sample : Tendsto (fun n => empirical (goodSamples (P n)) (hgn n) (attr n)) atTop (𝓝 ν))
    (E : Set (X × X)) (closed : IsClosed E) (null : ((μ:Measure X).prod μ) E=0)
    (W : Ω →ᵇ ℝ) (wpos : ∀ z, 0 ≤ W z) (wcap : ∀ z, W z ≤ 1)
    (v : ℕ → Plane → ℝ → ℝ) (vpos : ∀ n x r, 0 ≤ v n x r) (vcap : ∀ n x r, v n x r ≤ 1)
    (swap : ∀ n, ∀ x ∈ P n, ∀ y ∈ P n, v n x (dist x y) ≤ (51/50:ℝ)*v n y (dist y x))
    (weight : ∀ n q, q ∈ goodSamples (P n) → W (attr n q)=v n q.1 (dist q.1 q.2.1))
    (positive : 0 < ∫ z, W z ∂(ν:Measure Ω))
    (concentration : ∫ z, (if someBaseSide E (fun i => coord i z) then 0 else W z) ∂(ν:Measure Ω) <
      (∫ z, W z ∂(ν:Measure Ω))/1000) : False := by
  let Z := ∫ z, W z ∂(ν:Measure Ω)
  let z := Z/4
  let δ := Z/10000
  have hz : 0 < z := by dsimp [z,Z]; positivity
  have hδ : 0 < δ := by dsimp [δ,Z]; positivity
  obtain ⟨e,he,hmark⟩ := near.retained_obstruction hz
  obtain ⟨K,c,hc,herr⟩ := near.rich_unmarked_sparse hδ he
  obtain ⟨f,hf0,hf1,hfE,hfμ⟩ := pair_event_test ((μ:Measure X).prod μ) closed null
    (show 0 < δ/((K:ℝ)+1) by positivity)
  let side (i j : Fin 4) := f.compContinuous ((coord i).prodMk (coord j))
  let tests := side 1 2 + side 1 3 + side 2 3
  let residual := (0:Ω →ᵇ ℝ) ⊔ (W-tests)
  have tests_nonneg (y : Ω) : 0 ≤ tests y := by
    change 0 ≤ f (_,_) + f (_,_) + f (_,_); exact add_nonneg (add_nonneg (hf0 _) (hf0 _)) (hf0 _)
  have eqone y (h : someBaseSide E (fun i => coord i y)) : 1 ≤ tests y := by
    change 1 ≤ f (_,_) + f (_,_) + f (_,_)
    rcases h with h|h|h <;> linarith only [hfE _ h,hf0 (coord 1 y,coord 2 y),hf0 (coord 1 y,coord 3 y),hf0 (coord 2 y,coord 3 y)]
  let hit := {y | someBaseSide E (fun i => coord i y)}
  have mhit : MeasurableSet hit := by
    exact ((closed.preimage ((coord 1).continuous.prodMk (coord 2).continuous)).union
      ((closed.preimage ((coord 1).continuous.prodMk (coord 3).continuous)).union
      (closed.preimage ((coord 2).continuous.prodMk (coord 3).continuous)))).measurableSet
  have rbound : ∫ y, residual y ∂(ν:Measure Ω) < Z/1000 := by
    apply lt_of_le_of_lt _ concentration
    have hInt : Integrable (fun y => if y ∈ hit then 0 else W y) (ν:Measure Ω) :=
      Integrable.piecewise mhit.nullMeasurableSet (integrableOn_zero) (W.integrable _).integrableOn
    apply integral_mono (residual.integrable _) hInt
    intro y
    change max 0 (W y-tests y) ≤ if y ∈ hit then 0 else W y
    split
    · rename_i hh; exact max_le le_rfl (sub_nonpos.mpr ((wcap y).trans (eqone y hh)))
    · exact max_le (wpos y) (sub_le_self _ (tests_nonneg y))
  have prod := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (site.prodMk_nhds site)
  have prodTest := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp prod f
  have qTest := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp sample
  have wlim : Z/2 < Z := by dsimp [Z]; linarith only [positive]
  have rlim := (qTest residual).eventually_lt_const rbound
  suffices go : ∀ᶠ _n : ℕ in atTop, False by exact go.exists.choose_spec
  filter_upwards [hmark c hc,herr,good_card_bounds near,prodTest.eventually_lt_const hfμ,
    (qTest W).eventually_const_lt wlim,rlim] with n obstruction rich card product full res
  let S := P n
  let G := goodSamples S
  let m : ℝ := S.card
  let Q : ℝ := G.card
  let F (a b : Plane) := f (g n a,g n b)
  let R := c*m^(2/3:ℝ)
  let L := largeCarriers S R
  let assign := siteAssignment S L (retainedCarriers S L (e*m))
  let U := unmarkedSamples S assign
  let good := pairWeightSum S (selectedBaseWeight S (v n) id)
  let bad := pairWeightSum S (selectedBaseWeight S (v n) (unmarkedFiber assign))
  have mpos : 0 < m := Nat.cast_pos.mpr (hne n).card_pos
  have qpos : 0 < Q := Nat.cast_pos.mpr (hgn n).card_pos
  have fsum : ∑ q ∈ G, W (attr n q) = 2*good :=
    (sum_congr rfl fun q hq => weight n q hq).trans (weighted_good_samples_eq S (v n))
  have bsum : ∑ q ∈ U, W (attr n q) = 2*bad := by
    rw [← weighted_unmarked_samples_eq]
    unfold U unmarkedSamples; rw [sum_filter]
    apply sum_congr rfl; intro q hq; rw [weight n q hq]
    by_cases hh : (markedBases assign (fiber S q.1 (dist q.1 q.2.1))).Nonempty <;> simp [unmarkedSample,hh]
  have Hgood : z*m^2 ≤ good := by
    rw [empirical_integral] at full
    have h' := (lt_div_iff₀ qpos).mp full
    change Z/2*Q < _ at h'
    rw [fsum] at h'
    change m^2 ≤ Q ∧ Q ≤ 2*m^2 at card
    dsimp only [z]; nlinarith only [h',mul_le_mul_of_nonneg_left card.1 (show 0 ≤ Z by positivity)]
  have neg : good < 100*bad := obstruction (v n) (vpos n) (vcap n) (swap n) Hgood
  have rt : (∑ q ∈ G, residual (attr n q)) < Z/1000*Q := by
    rw [empirical_integral] at res; exact (div_lt_iff₀ qpos).mp res
  have fp : (K:ℝ)*(∑ a ∈ S, ∑ b ∈ S, F a b) ≤ δ*m^2 := by
    change (∫ z, f z ∂((empirical S (hne n) (g n):Measure X).prod (empirical S (hne n) (g n):Measure X))) < _ at product
    rw [empirical_prod_integral] at product
    have pp : (∑ a ∈ S, ∑ b ∈ S, F a b)/m^2 < δ/((K:ℝ)+1) := product
    have h' := (div_lt_div_iff₀ (sq_pos_of_pos mpos) (by positivity : 0<(K:ℝ)+1)).mp pp
    have pos : 0 ≤ ∑ a ∈ S, ∑ b ∈ S, F a b := sum_nonneg fun _ _ => sum_nonneg fun _ _ => hf0 _
    nlinarith only [h',pos]
  have hu := unmarked_side_test S R (e*m) K F (fun _ _ => hf0 _) (fun _ _ => hf1 _)
  change (∑ q ∈ U, baseSideSum F q) ≤ 3*(_+_) at hu
  have tb : (∑ q ∈ U, W (attr n q)) ≤ (∑ q ∈ G, residual (attr n q)) + ∑ q ∈ U, baseSideSum F q := by
    have sub : U ⊆ G := filter_subset ..
    have monot : (∑ q ∈ U, residual (attr n q)) ≤ ∑ q ∈ G, residual (attr n q) :=
      sum_le_sum_of_subset_of_nonneg sub (fun q _ _ => show 0 ≤ residual (attr n q) from le_max_left ..)
    apply le_trans _ (add_le_add_left monot _)
    rw [← sum_add_distrib]; apply sum_le_sum; intro q hq
    have cq := coords n q (mem_filter.mp hq).1
    have val : tests (attr n q) = baseSideSum F q := by
      change f (_,_) + f (_,_) + f (_,_) = _
      simp only [cq]; rfl
    change W _ ≤ max 0 (W _ - tests _) + _
    rw [← val]; linarith only [le_max_right 0 (W (attr n q)-tests (attr n q))]
  rw [bsum] at tb
  change ((richUnmarked S R (e*m) K).card:ℝ) ≤ δ*m^2 at rich
  change m^2 ≤ Q ∧ Q ≤ 2*m^2 at card
  dsimp only [δ,z] at rich fp Hgood
  nlinarith only [neg,Hgood,rt,tb,hu,fp,rich,mul_le_mul_of_nonneg_left card.2 (show 0 ≤ Z by positivity)]

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceCarrierRankFlags.lean` -/

/-! The limiting rank tie on a nearly full closed chain in the arbitrary-collinearity proof. -/

namespace ErdosPinnedDistances
open _root_.Finset _root_.Set _root_.Filter _root_.MeasureTheory
open scoped _root_.Topology
noncomputable section
open Classical

def strictRankOrder (p q : ℝ × ℝ) :=
  (p.1 < q.1 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ q.2 < p.2)

def allRanksStrict (r : Fin 4 → ℝ × ℝ) :=
  ∀ i j, i≠j → strictRankOrder (r i) (r j)

private theorem strictRankOrder.comparable {p q : ℝ × ℝ} (h : strictRankOrder p q) :
    p ≤ q ∨ q ≤ p := h.imp (fun h => ⟨h.1.le,h.2.le⟩) (fun h => ⟨h.1.le,h.2.le⟩)

/-- All six finite rank comparisons on a good quadruple cannot be strict orders in
one double sector. The rank coordinates may have been computed outside this node. -/
theorem good_sample_has_nonstrict_comparison {P : Finset Plane} {q : SamplePoint}
    (hq : q ∈ goodSamples P) (r : Plane → ℝ × ℝ) (E : Plane ≃ᵢ Plane)
    (sector : ∀ x ∈ P, ∀ y ∈ P, (r x ≤ r y ∨ r y ≤ r x) →
      |(E x) 1-(E y) 1| ≤ |(E x) 0-(E y) 0|) :
    ¬allRanksStrict (fun i => r (sampleCoord q i)) := by
  intro h
  let z := fun i => E (sampleCoord q i)
  have chain : HorizontalChain (Set.range z) := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    apply sector _ (goodSamples_coord_mem hq i) _ (goodSamples_coord_mem hq j)
    by_cases eq : i=j
    · subst j; exact Or.inl le_rfl
    · exact (h i j eq).comparable
  have hg := (mem_filter.mp hq).2
  have h1 : dist (z 0) (z 1) = dist (z 0) (z 2) := by
    simpa [z,sampleCoord,E.dist_eq] using hg.equal_distances.1
  have h2 : dist (z 0) (z 1) = dist (z 0) (z 3) := by
    simpa [z,sampleCoord,E.dist_eq] using hg.equal_distances.2
  have coll := chain.equidistant_collision (Set.mem_range_self 0) (Set.mem_range_self 1)
    (Set.mem_range_self 2) (Set.mem_range_self 3) h1 h2
  rcases coll with h | h | h
  · exact hg.1 (E.injective h)
  · exact hg.2.1 (E.injective h)
  · exact hg.2.2.1 (E.injective h)

theorem isOpen_all_ranks_strict {X : Type*} [TopologicalSpace X] (r : X → Fin 4 → ℝ × ℝ)
    (hc : ∀ i, Continuous (fun x => r x i)) : IsOpen {x | allRanksStrict (r x)} := by
  have pairOp (i j : Fin 4) : IsOpen {x | strictRankOrder (r x i) (r x j)} :=
    ((isOpen_lt (hc i).fst (hc j).fst).inter (isOpen_lt (hc i).snd (hc j).snd)).union
    ((isOpen_lt (hc j).fst (hc i).fst).inter (isOpen_lt (hc j).snd (hc i).snd))
  simp only [allRanksStrict,ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => pairOp i j

/-- A limiting sample sitting on one coordinatewise chain has a side tie in at least
one rank whenever pin–base ranks are almost surely untied. -/
theorem weak_rank_chain_side_tie {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [HasOuterApproxClosed X] (r : X → Fin 4 → ℝ × ℝ) (hc : ∀ i, Continuous (fun z => r z i))
    (μ : ProbabilityMeasure X) (μn : ℕ → ProbabilityMeasure X) (weak : Tendsto μn atTop (𝓝 μ))
    (finite : ∀ n, ∀ᵐ z ∂(μn n : Measure X), ¬allRanksStrict (r z))
    (pin : ∀ᵐ z ∂(μ : Measure X), ∀ i : Fin 3, (r z 0).1 ≠ (r z i.succ).1 ∧
      (r z 0).2 ≠ (r z i.succ).2)
    (S : Set (ℝ × ℝ)) (hS : ∀ p ∈ S, ∀ q ∈ S, p ≤ q ∨ q ≤ p) :
    ∀ᵐ z ∂(μ : Measure X), (∀ i, r z i ∈ S) → ∃ i j : Fin 3, i ≠ j ∧
      ((r z i.succ).1 = (r z j.succ).1 ∨ (r z i.succ).2 = (r z j.succ).2) := by
  have zero (n : ℕ) : (μn n : Measure X) {z | allRanksStrict (r z)} = 0 := by simpa only [ae_iff,not_not] using finite n
  have lim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto weak (isOpen_all_ranks_strict r hc)
  have none : ∀ᵐ z ∂(μ : Measure X), ¬allRanksStrict (r z) := by
    simp only [ae_iff,not_not]
    change _ ≤ atTop.liminf (fun n => (μn n : Measure X) {z | allRanksStrict (r z)}) at lim
    simpa [zero] using lim
  filter_upwards [none,pin] with z hn hp
  intro hchain
  by_contra! untied
  apply hn
  intro i j hij
  have ne : (r z i).1 ≠ (r z j).1 ∧ (r z i).2 ≠ (r z j).2 := by
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (hij rfl).elim
      | succ j => exact hp j
    | succ i =>
      cases j using Fin.cases with
      | zero => exact ⟨(hp i).1.symm,(hp i).2.symm⟩
      | succ j => exact untied i j (fun e => hij (congrArg Fin.succ e))
  rcases hS _ (hchain i) _ (hchain j) with h | h
  · exact Or.inl ⟨lt_of_le_of_ne h.1 ne.1,lt_of_le_of_ne h.2 ne.2⟩
  · exact Or.inr ⟨lt_of_le_of_ne h.1 ne.1.symm,lt_of_le_of_ne h.2 ne.2.symm⟩

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceCarrierRankTerminal.lean` -/

/-! The high-mass rank-chain obstruction for inherited sector ranks. -/

namespace ErdosPinnedDistances
open _root_.Finset _root_.MeasureTheory _root_.Filter HullSampling
open scoped _root_.Topology BoundedContinuousFunction
noncomputable section
open Classical

def realRank (x : RankSquare) : ℝ × ℝ := (x.1,x.2)

private theorem realRank_continuous : Continuous realRank :=
  (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)

private def rankTie : Set (RankSquare × RankSquare) := {z | z.1.1=z.2.1 ∨ z.1.2=z.2.2}

private theorem rankTie_closed : IsClosed rankTie :=
  (isClosed_eq (continuous_fst.comp continuous_fst) (continuous_fst.comp continuous_snd)).union
    (isClosed_eq (continuous_snd.comp continuous_fst) (continuous_snd.comp continuous_snd))

private theorem rankTie_null (μ : ProbabilityMeasure RankSquare)
    (h₁ : ∀ t : ↥(Set.Icc (0:ℝ) 1), (μ:Measure RankSquare) {x | x.1=t}=0)
    (h₂ : ∀ t : ↥(Set.Icc (0:ℝ) 1), (μ:Measure RankSquare) {x | x.2=t}=0) :
    ((μ:Measure RankSquare).prod μ) rankTie = 0 := by
  rw [Measure.prod_apply rankTie_closed.measurableSet]
  apply lintegral_eq_zero_of_ae_eq_zero; apply ae_of_all; intro x
  have eq : Prod.mk x ⁻¹' rankTie = {y : RankSquare | y.1=x.1} ∪ {y | y.2=x.2} := by
    ext y; simp [rankTie,eq_comm]
  change (μ:Measure RankSquare) (Prod.mk x ⁻¹' rankTie)=0
  rw [eq]; exact measure_union_null (h₁ _) (h₂ _)

/-- No near-extremal sequence can have an inherited rank law with continuous
marginals and more than 99.99% of its mass on one coordinatewise chain. -/
theorem no_dense_rank_chain {P : ℕ → Finset Plane} (near : NearExtremal P)
    (hne : ∀ n, (P n).Nonempty) (hgn : ∀ n, (goodSamples (P n)).Nonempty)
    (g : ℕ → Plane → RankSquare) (μ : ProbabilityMeasure RankSquare)
    (weak : Tendsto (fun n => empirical (P n) (hne n) (g n)) atTop (𝓝 μ))
    (h₁ : ∀ t : ↥(Set.Icc (0:ℝ) 1), (μ:Measure RankSquare) {x | x.1=t}=0)
    (h₂ : ∀ t : ↥(Set.Icc (0:ℝ) 1), (μ:Measure RankSquare) {x | x.2=t}=0)
    (frame : ℕ → Plane ≃ᵢ Plane)
    (sector : ∀ n, ∀ x ∈ P n, ∀ y ∈ P n, (g n x ≤ g n y ∨ g n y ≤ g n x) →
      |(frame n x) 1-(frame n y) 1| ≤ |(frame n x) 0-(frame n y) 0|)
    {H : Set RankSquare} (hH : MeasurableSet H)
    (chain : ∀ x ∈ H, ∀ y ∈ H, x ≤ y ∨ y ≤ x)
    (density : (μ:Measure RankSquare).real Hᶜ ≤ 1/10000) : False := by
  obtain ⟨φ,ν,hφ,hw,ind⟩ := extract_good_attached_law near hne hgn g μ weak
  let Q := Fin 4 → RankSquare
  let qn n := empirical (goodSamples (P (φ n))) (hgn (φ n)) (fun q i => g (φ n) (sampleCoord q i))
  let r (q : Q) (i : Fin 4) := realRank (q i)
  have hc i : Continuous (fun q : Q => r q i) := realRank_continuous.comp (continuous_apply i)
  have rad n : ∀ᵐ q ∂(qn n:Measure Q), ¬allRanksStrict (r q) := by
    apply empirical_ae; intro q hq
    exact good_sample_has_nonstrict_comparison hq (fun x => realRank (g (φ n) x)) (frame (φ n)) (sector (φ n))
  have null := rankTie_null μ h₁ h₂
  have none : ∀ᵐ z ∂((μ:Measure RankSquare).prod μ), z ∉ rankTie := by
    rw [ae_iff]; simpa only [not_not,Set.ofPred_mem_eq] using null
  have pin : ∀ᵐ q ∂(ν:Measure Q), ∀ i : Fin 3, (r q 0).1 ≠ (r q i.succ).1 ∧ (r q 0).2 ≠ (r q i.succ).2 := by
    rw [ae_all_iff]; intro i
    filter_upwards [(ind i).quasiMeasurePreserving.ae none] with q hq
    exact ⟨fun e => hq (Or.inl (Subtype.ext e)),fun e => hq (Or.inr (Subtype.ext e))⟩
  have hc' : ∀ p ∈ realRank '' H, ∀ q ∈ realRank '' H, p ≤ q ∨ q ≤ p := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩; exact chain p hp q hq
  have tied := weak_rank_chain_side_tie r hc ν qn hw rad pin _ hc'
  have all : ∀ᵐ q ∂(ν:Measure Q), (∀ i, q i ∈ H) → someBaseSide rankTie q := by
    filter_upwards [tied] with q hq; intro h
    obtain ⟨i,j,hne',he⟩ := hq (fun i => Set.mem_image_of_mem _ (h i))
    have symm {a b : RankSquare} (hb : (a,b) ∈ rankTie) : (b,a) ∈ rankTie := hb.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)
    have mem : (q i.succ,q j.succ) ∈ rankTie := he.elim (fun e => Or.inl (Subtype.ext e)) (fun e => Or.inr (Subtype.ext e))
    fin_cases i <;> fin_cases j <;> first
      | exact (hne' rfl).elim | exact Or.inl mem | exact Or.inr (Or.inl mem) | exact Or.inr (Or.inr mem)
      | exact Or.inl (symm mem) | exact Or.inr (Or.inl (symm mem)) | exact Or.inr (Or.inr (symm mem))
  have marg (i : Fin 4) : MeasurePreserving (fun q : Q => q i) (ν:Measure Q) (μ:Measure RankSquare) := by
    cases i using Fin.cases with
    | zero => exact measurePreserving_fst.comp (ind 0)
    | succ j => exact measurePreserving_snd.comp (ind j)
  let bad (i : Fin 4) := {q : Q | q i ∉ H}
  have mBad i : MeasurableSet (bad i) := (hH.compl.preimage (measurable_pi_apply i))
  have bound : (ν:Measure Q).real {q | ¬ someBaseSide rankTie q} ≤ 4*(μ:Measure RankSquare).real Hᶜ := by
    have incl : {q : Q | ¬ someBaseSide rankTie q} ≤ᵐ[(ν:Measure Q)] ⋃ i, bad i := by
      filter_upwards [all] with q hq hmiss
      by_contra hnone
      exact hmiss (hq (fun i => by by_contra hi; exact hnone (Set.mem_iUnion.mpr ⟨i,hi⟩)))
    have rhs (i) : (ν:Measure Q).real (bad i) = (μ:Measure RankSquare).real Hᶜ := by
      exact congrArg ENNReal.toReal ((marg i).measure_preimage hH.compl.nullMeasurableSet)
    calc
      _ ≤ (ν:Measure Q).real (⋃ i, bad i) := ENNReal.toReal_mono (by finiteness) (measure_mono_ae incl)
      _ ≤ ∑ i, (ν:Measure Q).real (bad i) := measureReal_iUnion_fintype_le _
      _ = _ := by simp [rhs]
  let coord (i : Fin 4) : C(Q,RankSquare) := ⟨fun q => q i,continuous_apply i⟩
  apply terminal_collision_obstruction (near.subsequence hφ.tendsto_atTop) (fun n => hne (φ n)) (fun n => hgn (φ n))
    (fun n => g (φ n)) (fun n q i => g (φ n) (sampleCoord q i)) coord (fun _ _ _ _ => rfl) μ ν
    (weak.comp hφ.tendsto_atTop) hw rankTie rankTie_closed null (BoundedContinuousFunction.const Q 1) (fun _ => zero_le_one) (fun _ => le_rfl)
    (fun _ _ _ => 1) (fun _ _ _ => zero_le_one) (fun _ _ _ => le_rfl) (by intros; norm_num) (fun _ _ _ => rfl)
  · change 0 < ∫ _q, (1:ℝ) ∂(ν:Measure Q); simp
  · have eq : (fun q : Q => if someBaseSide rankTie (fun i => coord i q) then (0:ℝ) else 1) =
        Set.indicator {q | ¬ someBaseSide rankTie q} (fun _ => (1:ℝ)) := by
      funext q; by_cases h : someBaseSide rankTie q <;> simp [coord,h]
    have meas : MeasurableSet {q : Q | ¬ someBaseSide rankTie q} := by
      apply MeasurableSet.compl (s := {q : Q | someBaseSide rankTie q})
      have pairClosed (i j : Fin 4) : IsClosed {q : Q | (q i,q j) ∈ rankTie} :=
        rankTie_closed.preimage ((continuous_apply i).prodMk (continuous_apply j))
      exact ((pairClosed 1 2).union ((pairClosed 1 3).union (pairClosed 2 3))).measurableSet
    change (∫ q, (if someBaseSide rankTie (fun i => coord i q) then (0:ℝ) else 1) ∂(ν:Measure Q)) < (∫ _q, (1:ℝ) ∂(ν:Measure Q))/1000
    rw [eq,integral_indicator meas]
    simp [Measure.real_def,integral_const]
    rw [← one_div]
    change (ν:Measure Q).real {q | ¬ someBaseSide rankTie q} < 1/1000
    linarith only [bound,density]

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceIncidenceCompactWeight.lean` -/

/-! Localization and its normalization on the original compactified weak limit. -/

namespace ErdosPinnedDistances
open _root_.Set _root_.MeasureTheory _root_.Topology _root_.Filter
noncomputable section
/-- Weight on the original compactified four-site law. -/
def compactQuadWeight (a : Plane) (R : ℝ) (q : Fin 4 → OnePoint Plane) :=
  compactCarrierWeight a R (1/100) carrierCut (q 0,q (0:Fin 3).succ)

theorem compactQuadWeight_continuous (a : Plane) {R : ℝ} (hR : 0 < R) :
    Continuous (compactQuadWeight a R) :=
  (continuous_compactCarrierWeight a hR (by norm_num : (0:ℝ) < 1/100) carrierCut_continuous
    carrierCut_nonneg carrierCut_le_one (fun _ h => carrierCut_zero h)).comp
    ((continuous_apply _).prodMk (continuous_apply _))

theorem compactQuadWeight_nonneg (a : Plane) (R : ℝ) (q : Fin 4 → OnePoint Plane) :
    0 ≤ compactQuadWeight a R q := by
  unfold compactQuadWeight
  cases q 0 <;> cases q (0:Fin 3).succ
  all_goals first | exact le_rfl | exact mul_nonneg (Real.exp_pos _).le (carrierCut_nonneg _)

def compactWeighted (ν : Measure (Fin 4 → OnePoint Plane)) (a : Plane) (R : ℝ) :=
  ν.withDensity (fun q => ENNReal.ofReal (compactQuadWeight a R q))

variable (μ : Measure (OnePoint Plane)) (ν : Measure (Fin 4 → OnePoint Plane))
variable (circ : ∀ᵐ q ∂ν, q ∈ closure (compactCircleSites '' radialSiteSet))
variable (ind : ∀ (i : Fin 3) (s t : Set (OnePoint Plane)), MeasurableSet s → MeasurableSet t →
      ν.real {q | q 0 ∈ s ∧ q i.succ ∈ t} = μ.real s * μ.real t)

theorem map_finite_weighted (a : Plane) {R : ℝ} (hR : 0 < R) :
    ((finiteCarrierPinLaw μ ν circ ind).weighted a R).map compactCircleSites = compactWeighted ν a R := by
  let L := finiteCarrierPinLaw μ ν circ ind
  let f := compactCircleSites_openEmbedding.measurableEmbedding
  let F := fun q => ENNReal.ofReal (compactQuadWeight a R q)
  have hF : Measurable F := (compactQuadWeight_continuous a hR).measurable.ennreal_ofReal
  have support : ∀ᵐ q ∂ν.withDensity F, q ∈ range compactCircleSites := by
    rw [ae_withDensity_iff hF]
    filter_upwards [circ] with q hq
    intro hw
    cases h0 : q 0 with
    | infty =>
      simp [F,compactQuadWeight,h0,compactCarrierWeight] at hw
    | coe x =>
      cases h1 : q (0:Fin 3).succ with
      | infty =>
        change q 1 = OnePoint.infty at h1
        simp [F,compactQuadWeight,h0,h1,compactCarrierWeight] at hw
      | coe y =>
        obtain ⟨p,_,hp⟩ := all_finite_of_finite_pin_base hq h0 h1
        exact ⟨p,hp⟩
  have map : (L.weighted a R).map compactCircleSites = ((ν.comap compactCircleSites).map compactCircleSites).withDensity F := by
    ext s hs
    rw [f.map_apply,CarrierPinLaw.weighted,withDensity_apply _ (f.measurable hs),
      withDensity_apply _ hs,setLIntegral_map hs hF f.measurable]
    rfl
  rw [f.map_comap,← restrict_withDensity f.measurableSet_range,Measure.restrict_eq_self_of_ae_mem support] at map
  exact map

include circ ind

/-- Four-coordinate localization on the compactified law as it occurs in weak convergence.
A coordinate at infinity belongs to the exceptional event automatically. -/
theorem compact_weighted_localization [IsFiniteMeasure μ] [IsFiniteMeasure ν] {H : Set Plane}
    (hH : MeasurableSet H) (hmass : μ (OnePoint.some '' H) ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ H, ∃ R, recordScale (μ.comap OnePoint.some) a R ∧
      0 < (compactWeighted ν a R).real univ ∧
      (compactWeighted ν a R).real {q | ∃ i, q i ∉ OnePoint.some '' H} ≤
        ε*(compactWeighted ν a R).real univ := by
  let L := finiteCarrierPinLaw μ ν circ ind
  let f := compactCircleSites_openEmbedding.measurableEmbedding
  have mh : (μ.comap OnePoint.some) H ≠ 0 := by
    rwa [OnePoint.isOpenEmbedding_coe.measurableEmbedding.comap_apply]
  obtain ⟨a,ha,R,record,pos,miss⟩ := L.localize_on hH mh hε
  have map := map_finite_weighted μ ν circ ind a record.1
  have univMass : (compactWeighted ν a R).real univ = (L.weighted a R).real univ := by
    rw [← map,Measure.real,f.map_apply,preimage_univ]
    rfl
  refine ⟨a,ha,R,record,univMass.symm ▸ pos,?_⟩
  rw [univMass,← map,Measure.real,f.map_apply]
  have eq : compactCircleSites ⁻¹' {q : Fin 4 → OnePoint Plane | ∃ i, q i ∉ OnePoint.some '' H} = L.outside H := by
    ext p
    change (∃ i, OnePoint.some (p i) ∉ OnePoint.some '' H) ↔ (p 0 ∉ H ∨ ∃ i : Fin 3, p i.succ ∉ H)
    simp only [OnePoint.coe_injective.mem_set_image]
    exact Fin.exists_fin_succ
  rw [eq]
  exact miss

omit circ ind

theorem compactWeighted_mass_integral (ν : Measure (Fin 4 → OnePoint Plane)) (a : Plane) {R : ℝ}
    (hR : 0 < R) :
    (compactWeighted ν a R).real univ = ∫ q, compactQuadWeight a R q ∂ν := by
  rw [compactWeighted,withDensity_real_apply _ MeasurableSet.univ,Measure.restrict_univ,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (compactQuadWeight_nonneg a R))
      (compactQuadWeight_continuous a hR).measurable.aestronglyMeasurable]

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceIncidenceEmpiricalLocalization.lean` -/

/-! Localization in an attached empirical limit, allowing extra variables such as ranks. -/

namespace ErdosPinnedDistances
open _root_.Set _root_.Finset _root_.MeasureTheory _root_.Filter _root_.Topology
noncomputable section
open Classical

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

/-- Points in a sample remain equidistant after every plane similarity. -/
theorem normalized_sample_radial {P : Finset Plane} {q : SamplePoint} (hq : q ∈ goodSamples P)
    (g : Plane → Plane) (scale : ℝ) (hd : ∀ x y, dist (g x) (g y) = scale*dist x y) :
    (fun i => g (sampleCoord q i)) ∈ radialSiteSet := by
  obtain ⟨h1,h2⟩ := (show GoodTriple P q.1 q.2.1 q.2.2.1 q.2.2.2 from (mem_filter.mp hq).2).equal_distances
  intro i
  rw [hd,hd]
  apply congrArg (scale*·)
  fin_cases i
  · rfl
  · exact h1
  · exact h2

/-- Portmanteau transfers support in the common-radius closure from a weakly
convergent sequence of attached uniform good-quadruple laws. -/
theorem attached_limit_circle_support [HasOuterApproxClosed Ω] [MeasurableSingletonClass Ω] {P : ℕ → Finset Plane}
    (hgn : ∀ n, (goodSamples (P n)).Nonempty) (attr : ℕ → SamplePoint → Ω)
    (spatial : C(Ω, Fin 4 → OnePoint Plane)) (g : ℕ → Plane → Plane) (scale : ℕ → ℝ)
    (hd : ∀ n x y, dist (g n x) (g n y) = scale n*dist x y)
    (coords : ∀ n q, q ∈ goodSamples (P n) → ∀ i, spatial (attr n q) i = OnePoint.some (g n (sampleCoord q i)))
    (ν : ProbabilityMeasure Ω)
    (sample : Tendsto (fun n => empirical (goodSamples (P n)) (hgn n) (attr n)) atTop (𝓝 ν)) :
    ∀ᵐ q ∂(ν : Measure Ω).map spatial, q ∈ closure (compactCircleSites '' radialSiteSet) := by
  let E := closure (compactCircleSites '' radialSiteSet)
  let B := spatial ⁻¹' E
  have closed : IsClosed B := isClosed_closure.preimage spatial.continuous
  have all (n) : ∀ᵐ ω ∂(empirical (goodSamples (P n)) (hgn n) (attr n) : Measure Ω), ω ∈ B := by
    apply empirical_ae
    intro q hq
    apply subset_closure
    exact ⟨fun i => g n (sampleCoord q i),normalized_sample_radial hq (g n) (scale n) (hd n),
      funext fun i => (coords n q hq i).symm⟩
  have hz (n) : (empirical (goodSamples (P n)) (hgn n) (attr n) : Measure Ω) Bᶜ = 0 := ae_iff.mp (all n)
  have hp := ProbabilityMeasure.le_liminf_measure_open_of_tendsto sample closed.isOpen_compl
  change _ ≤ atTop.liminf (fun n => (empirical (goodSamples (P n)) (hgn n) (attr n) : Measure Ω) Bᶜ) at hp
  have hz' : (ν : Measure Ω) Bᶜ = 0 := by simpa [hz] using hp
  rw [ae_iff]
  change (ν : Measure Ω).map spatial Eᶜ = 0
  rw [Measure.map_apply spatial.continuous.measurable (show MeasurableSet Eᶜ from isClosed_closure.measurableSet.compl)]
  exact hz'

private theorem compact_mass_indicator (ν : Measure (Fin 4 → OnePoint Plane)) (a : Plane) {R : ℝ}
    (hR : 0 < R) {S : Set (Fin 4 → OnePoint Plane)} (hS : MeasurableSet S) :
    (compactWeighted ν a R).real S = ∫ q, S.indicator (compactQuadWeight a R) q ∂ν := by
  rw [integral_indicator hS,compactWeighted,withDensity_real_apply _ hS,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (compactQuadWeight_nonneg a R))
      (compactQuadWeight_continuous a hR).measurable.aestronglyMeasurable]

/-- In an attached limit, the spatial pin–base product marginals give a positive
normalizer and simultaneous four-site concentration as bounds on actual integrals. -/
theorem localize_attached_weights (spatial : C(Ω, Fin 4 → OnePoint Plane))
    (μ : ProbabilityMeasure (OnePoint Plane)) (ν : ProbabilityMeasure Ω)
    (circ : ∀ᵐ q ∂(ν : Measure Ω).map spatial, q ∈ closure (compactCircleSites '' radialSiteSet))
    (pairs : ∀ i : Fin 3, MeasurePreserving (fun z => (spatial z 0,spatial z i.succ))
      (ν : Measure Ω) ((μ : Measure (OnePoint Plane)).prod μ))
    {H : Set Plane} (hH : MeasurableSet H) (hmass : (μ : Measure (OnePoint Plane)) (OnePoint.some '' H) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ H, ∃ R, recordScale ((μ : Measure (OnePoint Plane)).comap OnePoint.some) a R ∧
      0 < ∫ z, compactQuadWeight a R (spatial z) ∂(ν : Measure Ω) ∧
      (∫ z, (if ∃ i, spatial z i ∉ OnePoint.some '' H then compactQuadWeight a R (spatial z) else 0) ∂(ν : Measure Ω)) ≤
        ε*∫ z, compactQuadWeight a R (spatial z) ∂(ν : Measure Ω) := by
  let η := (ν : Measure Ω).map spatial
  have ind (i : Fin 3) (s t : Set (OnePoint Plane)) (hs : MeasurableSet s) (ht : MeasurableSet t) :
      η.real {q | q 0 ∈ s ∧ q i.succ ∈ t} = (μ : Measure (OnePoint Plane)).real s * (μ : Measure (OnePoint Plane)).real t := by
    have pres := (pairs i).measure_preimage (hs.prod ht).nullMeasurableSet
    rw [← measureReal_prod_prod]
    change ((ν : Measure Ω).map spatial _).toReal = _
    have meas : MeasurableSet {q : Fin 4 → OnePoint Plane | q 0 ∈ s ∧ q i.succ ∈ t} :=
      (hs.preimage (measurable_pi_apply 0)).inter (ht.preimage (measurable_pi_apply i.succ))
    rw [Measure.map_apply spatial.continuous.measurable meas]
    exact congrArg ENNReal.toReal pres
  obtain ⟨a,ha,R,record,pos,small⟩ := compact_weighted_localization (μ : Measure (OnePoint Plane)) η circ ind hH hmass hε
  let S : Set (Fin 4 → OnePoint Plane) := {q | ∃ i, q i ∉ OnePoint.some '' H}
  have hS : MeasurableSet S := by
    dsimp only [S]
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun i => (OnePoint.isOpenEmbedding_coe.measurableEmbedding.measurableSet_image' hH).compl.preimage (measurable_pi_apply i)
  have norm : (compactWeighted η a R).real univ = ∫ z, compactQuadWeight a R (spatial z) ∂(ν:Measure Ω) := by
    dsimp only [η]
    rw [compactWeighted_mass_integral _ _ record.1,integral_map spatial.continuous.measurable.aemeasurable
      (compactQuadWeight_continuous a record.1).measurable.aestronglyMeasurable]
  refine ⟨a,ha,R,record,norm ▸ pos,?_⟩
  change (compactWeighted η a R).real S ≤ _ at small
  rw [norm,compact_mass_indicator _ _ record.1 hS] at small
  dsimp only [η] at small
  rw [integral_map spatial.continuous.measurable.aemeasurable
    (((compactQuadWeight_continuous a record.1).measurable.indicator hS).aestronglyMeasurable)] at small
  simpa only [S,Set.indicator_apply,Set.mem_ofPred_eq] using small

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceIncidenceRadialWeights.lean` -/

/-! The compact weak-limit weight and finite-radius weight in the collision obstruction. -/

namespace ErdosPinnedDistances
noncomputable section

/-- The finite weight expressed in the original pin and distance before normalization. -/
def normalizedRadialWeight (a : Plane) (R : ℝ) (g : Plane → Plane) (scale : ℝ)
    (x : Plane) (r : ℝ) :=
  Real.exp (-(dist (g x) a/R))*carrierCut (scale*r/((1/100)*R))

theorem normalizedRadialWeight_nonneg (a : Plane) (R : ℝ) (g : Plane → Plane) (s : ℝ)
    (x : Plane) (r : ℝ) : 0 ≤ normalizedRadialWeight a R g s x r :=
  mul_nonneg (Real.exp_pos _).le (carrierCut_nonneg _)

theorem normalizedRadialWeight_le_one (a : Plane) {R : ℝ} (hR : 0 < R) (g : Plane → Plane) (s : ℝ)
    (x : Plane) (r : ℝ) : normalizedRadialWeight a R g s x r ≤ 1 := calc
  _ ≤ Real.exp (-(dist (g x) a/R))*1 := mul_le_mul_of_nonneg_left (carrierCut_le_one _) (Real.exp_pos _).le
  _ ≤ _ := by rw [mul_one,Real.exp_le_one_iff]; exact neg_nonpos.mpr (div_nonneg dist_nonneg hR.le)

theorem normalizedRadialWeight_swap (a : Plane) {R : ℝ} (hR : 0 < R) (g : Plane → Plane) (s : ℝ)
    (hd : ∀ x y, dist (g x) (g y) = s*dist x y) (x y : Plane) :
    normalizedRadialWeight a R g s x (dist x y) ≤ (51/50:ℝ)*normalizedRadialWeight a R g s y (dist y x) := by
  have numeric : Real.exp (1/100:ℝ) ≤ 51/50 := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(1/100:ℝ))) (Real.exp_pos (1/100:ℝ)).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
    linarith
  have swap := carrierWeight_swap (a := a) (x := g x) (y := g y) hR (show (0:ℝ) < 1/100 by norm_num)
    carrierCut_nonneg (fun _ h => carrierCut_zero h)
  simp only [carrierWeight,hd] at swap
  exact swap.trans (mul_le_mul_of_nonneg_right numeric (normalizedRadialWeight_nonneg a R g s y _))

theorem compactQuadWeight_of_similarity (a : Plane) (R : ℝ) (g : Plane → Plane) (s : ℝ)
    (hd : ∀ x y, dist (g x) (g y) = s*dist x y) (q : SamplePoint) :
    compactQuadWeight a R (fun i => OnePoint.some (g (sampleCoord q i))) =
      normalizedRadialWeight a R g s q.1 (dist q.1 q.2.1) := by
  change Real.exp (-(dist (g q.1) a/R))*carrierCut (dist (g q.1) (g q.2.1)/_) = _
  rw [hd]
  rfl

theorem compactQuadWeight_le_one (a : Plane) {R : ℝ} (hR : 0 < R) (q : Fin 4 → OnePoint Plane) :
    compactQuadWeight a R q ≤ 1 := by
  unfold compactQuadWeight
  cases q 0 <;> cases q (0:Fin 3).succ
  all_goals try exact zero_le_one
  rename_i x y
  change Real.exp (-(dist x a/R))*carrierCut (dist x y/_) ≤ _
  exact (mul_le_mul_of_nonneg_left (carrierCut_le_one _) (Real.exp_pos _).le).trans
    (by rw [mul_one,Real.exp_le_one_iff]; exact neg_nonpos.mpr (div_nonneg dist_nonneg hR.le))

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceCarrierSpatialTerminal.lean` -/

/-! No nonatomic Lipschitz graph can carry positive mass in a spatial weak limit,
including limits which have mass at infinity. -/

namespace ErdosPinnedDistances
open _root_.Set _root_.Finset _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology BoundedContinuousFunction
noncomputable section
open Classical

private theorem graph_side_collision {H : Set Plane} (E : Plane ≃ᵢ Plane) (chain : HorizontalChain (E '' H))
    {q : Fin 4 → OnePoint Plane} (hq : q ∈ closure (compactCircleSites '' radialSiteSet))
    (all : ∀ i, q i ∈ OnePoint.some '' H) :
    someBaseSide {p : OnePoint Plane × OnePoint Plane | p.1 ∈ OnePoint.some '' H ∧ p.1=p.2} q := by
  have allH := all
  choose p hp eq using all
  have eq' : compactCircleSites p = q := funext eq
  have radial := radial_of_finite_quad (eq' ▸ hq)
  have h₁ : dist (p 0) (p 1) = dist (p 0) (p 2) := radial 1
  have h₂ : dist (p 0) (p 1) = dist (p 0) (p 3) := radial 2
  have tie := chain.equidistant_collision (mem_image_of_mem E (hp 0)) (mem_image_of_mem E (hp 1))
    (mem_image_of_mem E (hp 2)) (mem_image_of_mem E (hp 3))
    (by simpa only [E.dist_eq] using h₁) (by simpa only [E.dist_eq] using h₂)
  have same (i j : Fin 4) (e : E (p i)=E (p j)) : q i=q j := (eq i).symm.trans ((congrArg OnePoint.some (E.injective e)).trans (eq j))
  rcases tie with h|h|h
  · exact Or.inl ⟨allH 1,same 1 2 h⟩
  · exact Or.inr (Or.inl ⟨allH 1,same 1 3 h⟩)
  · exact Or.inr (Or.inr ⟨allH 2,same 2 3 h⟩)

/-- The arbitrary-collinearity positive-graph obstruction, on a spatial limiting
law of any positive similarity normalizations of the original finite configurations. -/
theorem no_nonatomic_spatial_chain {P : ℕ → Finset Plane} (near : NearExtremal P)
    (hne : ∀ n, (P n).Nonempty) (hgn : ∀ n, (goodSamples (P n)).Nonempty)
    (g : ℕ → Plane → Plane) (scale : ℕ → ℝ)
    (hd : ∀ n x y, dist (g n x) (g n y)=scale n*dist x y)
    (μ : ProbabilityMeasure (OnePoint Plane))
    (weak : Tendsto (fun n => empirical (P n) (hne n) (fun x => OnePoint.some (g n x))) atTop (𝓝 μ))
    {H : Set Plane} (hH : IsCompact H) (positive : (μ:Measure (OnePoint Plane)) (OnePoint.some '' H) ≠ 0)
    (nonatomic : ∀ x ∈ H, (μ:Measure (OnePoint Plane)) {OnePoint.some x}=0)
    (E : Plane ≃ᵢ Plane) (chain : HorizontalChain (E '' H)) : False := by
  let S := OnePoint.some '' H
  let Q := Fin 4 → OnePoint Plane
  let D := {p : OnePoint Plane × OnePoint Plane | p.1 ∈ S ∧ p.1=p.2}
  have clS : IsClosed S := (hH.image OnePoint.continuous_coe).isClosed
  have clD : IsClosed D := (clS.preimage continuous_fst).inter (isClosed_eq continuous_fst continuous_snd)
  have null : ((μ:Measure (OnePoint Plane)).prod μ) D = 0 := by
    apply nonatomic_diagonal_null μ clS
    rintro _ ⟨x,hx,rfl⟩; exact nonatomic _ hx
  let labels n (x : Plane) := OnePoint.some (g n x)
  obtain ⟨φ,ν,hφ,hw,ind⟩ := extract_good_attached_law near hne hgn labels μ weak
  let attr n (q : SamplePoint) (i : Fin 4) := labels (φ n) (sampleCoord q i)
  let idQ : C(Q,Q) := ContinuousMap.id _
  have circ := attached_limit_circle_support (fun n => hgn (φ n)) attr idQ (fun n => g (φ n))
    (fun n => scale (φ n)) (fun n => hd (φ n)) (fun _ _ _ _ => rfl) ν hw
  have circ' : ∀ᵐ q ∂(ν:Measure Q), q ∈ closure (compactCircleSites '' radialSiteSet) := by
    change _ ∈ ae (Measure.map id (ν:Measure Q)) at circ
    rwa [Measure.map_id] at circ
  obtain ⟨a,_,R,record,pos,outside⟩ := localize_attached_weights idQ μ ν circ ind hH.isClosed.measurableSet positive
    (by norm_num : (0:ℝ)<1/2000)
  let W : Q →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨compactQuadWeight a R,compactQuadWeight_continuous a record.1⟩
  have nonnegative (q : Q) : 0 ≤ W q := compactQuadWeight_nonneg a R q
  have cap (q : Q) : W q ≤ 1 := compactQuadWeight_le_one a record.1 q
  let coord (i : Fin 4) : C(Q,OnePoint Plane) := ⟨fun q => q i,continuous_apply i⟩
  apply terminal_collision_obstruction (near.subsequence hφ.tendsto_atTop) (fun n => hne (φ n))
    (fun n => hgn (φ n)) (fun n => labels (φ n)) attr coord (fun _ _ _ _ => rfl) μ ν
    (weak.comp hφ.tendsto_atTop) hw D clD null W nonnegative cap
    (fun n => normalizedRadialWeight a R (g (φ n)) (scale (φ n)))
    (fun n => normalizedRadialWeight_nonneg a R (g (φ n)) (scale (φ n)))
    (fun n => normalizedRadialWeight_le_one a record.1 (g (φ n)) (scale (φ n)))
    (fun n x _ y _ => normalizedRadialWeight_swap a record.1 _ _ (hd (φ n)) x y)
    (fun n q _ => compactQuadWeight_of_similarity a R _ _ (hd (φ n)) q) pos
  have incl : ∀ᵐ q ∂(ν:Measure Q), (∀ i, q i ∈ S) → someBaseSide D q := by
    filter_upwards [circ'] with q hq
    exact graph_side_collision E chain hq
  have measurableMiss : MeasurableSet {q : Q | ∃ i, q i ∉ S} := by
    rw [ofPred_exists]; exact MeasurableSet.iUnion fun i => clS.measurableSet.compl.preimage (measurable_pi_apply i)
  have pairCl (i j : Fin 4) : IsClosed {q : Q | (q i,q j) ∈ D} := clD.preimage ((continuous_apply i).prodMk (continuous_apply j))
  have measurableHit : MeasurableSet {q : Q | someBaseSide D q} :=
    ((pairCl 1 2).union ((pairCl 1 3).union (pairCl 2 3))).measurableSet
  have hI₁ : Integrable (fun q : Q => if someBaseSide D q then 0 else W q) (ν:Measure Q) :=
    Integrable.piecewise measurableHit.nullMeasurableSet integrableOn_zero (W.integrable _).integrableOn
  have hI₂ : Integrable (fun q : Q => if ∃ i, q i ∉ S then W q else 0) (ν:Measure Q) :=
    Integrable.piecewise measurableMiss.nullMeasurableSet (W.integrable _).integrableOn integrableOn_zero
  have le : (∫ q, (if someBaseSide D q then 0 else W q) ∂(ν:Measure Q)) ≤
      ∫ q, (if ∃ i, q i ∉ S then W q else 0) ∂(ν:Measure Q) := by
    apply integral_mono_ae hI₁ hI₂
    filter_upwards [incl] with q hq
    by_cases miss : ∃ i, q i ∉ S
    · by_cases hit : someBaseSide D q <;> simp [hit,miss,nonnegative]
    · have hit := hq (fun i => by by_contra hi; exact miss ⟨i,hi⟩)
      simp [miss,hit]
  change 0 < ∫ q, W q ∂(ν:Measure Q) at pos
  change (∫ q, (if ∃ i, q i ∉ S then W q else 0) ∂(ν:Measure Q)) ≤ (1/2000:ℝ)*∫ q, W q ∂(ν:Measure Q) at outside
  change (∫ q, (if someBaseSide D q then 0 else W q) ∂(ν:Measure Q)) < (∫ q, W q ∂(ν:Measure Q))/1000
  linarith only [le,outside,pos]

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceCarrierTerminals.lean` -/

/-! Both terminal obstructions with no requirement of a good circle at early indices. -/

namespace ErdosPinnedDistances
open _root_.Finset _root_.Filter _root_.MeasureTheory HullSampling
open scoped _root_.Topology
noncomputable section
theorem NearExtremal.good_tail {P : ℕ → Finset Plane} (near : NearExtremal P) :
    ∃ N : ℕ, ∀ k, (goodSamples (P (k+N))).Nonempty := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (near.good_sample_fraction.eventually_const_lt (by norm_num : (0:ℝ)<1))
  refine ⟨N,?_⟩; intro k
  have pos := hN (k+N) (Nat.le_add_left N k)
  by_contra no
  have zero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp no)
  simp [zero] at pos

theorem NearExtremal.spatial_chain_zero {P : ℕ → Finset Plane} (near : NearExtremal P) (hne : ∀ n, (P n).Nonempty)
    (g : ℕ → Plane → Plane) (scale : ℕ → ℝ) (hd : ∀ n x y, dist (g n x) (g n y)=scale n*dist x y)
    (μ : ProbabilityMeasure (OnePoint Plane))
    (weak : Tendsto (fun n => empirical (P n) (hne n) (fun x => OnePoint.some (g n x))) atTop (𝓝 μ))
    {H : Set Plane} (hH : IsCompact H) (nonatomic : ∀ x ∈ H, (μ:Measure (OnePoint Plane)) {OnePoint.some x}=0)
    (E : Plane ≃ᵢ Plane) (chain : HorizontalChain (E '' H)) :
    (μ:Measure (OnePoint Plane)) (OnePoint.some '' H) = 0 := by
  by_contra positive
  obtain ⟨N,good⟩ := near.good_tail
  have hφ : Tendsto (fun k : ℕ => k+N) atTop atTop := tendsto_add_atTop_nat N
  exact no_nonatomic_spatial_chain (near.subsequence hφ) (fun k => hne (k+N)) good (fun k => g (k+N))
    (fun k => scale (k+N)) (fun k => hd (k+N)) μ (weak.comp hφ) hH positive nonatomic E chain

theorem NearExtremal.rank_chain_complement {P : ℕ → Finset Plane} (near : NearExtremal P)
    (hne : ∀ n, (P n).Nonempty) (g : ℕ → Plane → RankSquare) (μ : ProbabilityMeasure RankSquare)
    (weak : Tendsto (fun n => empirical (P n) (hne n) (g n)) atTop (𝓝 μ))
    (h₁ : ∀ t : ↥(Set.Icc (0:ℝ) 1), (μ:Measure RankSquare) {x | x.1=t}=0)
    (h₂ : ∀ t : ↥(Set.Icc (0:ℝ) 1), (μ:Measure RankSquare) {x | x.2=t}=0)
    (frame : ℕ → Plane ≃ᵢ Plane)
    (sector : ∀ n, ∀ x ∈ P n, ∀ y ∈ P n, (g n x ≤ g n y ∨ g n y ≤ g n x) →
      |(frame n x) 1-(frame n y) 1| ≤ |(frame n x) 0-(frame n y) 0|)
    {H : Set RankSquare} (hH : MeasurableSet H) (chain : ∀ x ∈ H, ∀ y ∈ H, x ≤ y ∨ y ≤ x) :
    1/10000 < (μ:Measure RankSquare).real Hᶜ := by
  by_contra! density
  obtain ⟨N,good⟩ := near.good_tail
  have hφ : Tendsto (fun k : ℕ => k+N) atTop atTop := tendsto_add_atTop_nat N
  exact no_dense_rank_chain (near.subsequence hφ) (fun k => hne (k+N)) good (fun k => g (k+N)) μ
    (weak.comp hφ) h₁ h₂ (fun k => frame (k+N)) (fun k => sector (k+N)) hH chain density

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceHullAtomicMarks.lean` -/

/-! For a near-extremal node, all marks are concentrated over spatial atoms. -/

namespace ErdosPinnedDistances.HullSampling
open _root_.MeasureTheory _root_.Set _root_.Finset _root_.Filter
open scoped _root_.ENNReal _root_.Topology
noncomputable section
private theorem empirical_projection_limit {A X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] (Q : ℕ → Finset A) (hq : ∀ n, (Q n).Nonempty)
    (g : ℕ → A → X) (μ : ProbabilityMeasure X) (f : X → Y) (hf : Continuous f)
    (h : Tendsto (fun n => empirical (Q n) (hq n) (g n)) atTop (𝓝 μ)) :
    Tendsto (fun n => empirical (Q n) (hq n) (fun x => f (g n x))) atTop (𝓝 (μ.map f)) := by
  have H : Tendsto (fun n => (empirical (Q n) (hq n) (g n)).map f) atTop (𝓝 (μ.map f)) :=
    (ProbabilityMeasure.continuous_map hf).continuousAt.tendsto.comp h
  exact H.congr fun n => empirical_map_eq (Q n) (hq n) (g n) hf.measurable

private theorem compactify_graph {Q : ℕ → Finset Plane} (hq : ∀ n, (Q n).Nonempty)
    (near : NearExtremal Q) (g : ℕ → Plane → Plane) (l : ℕ → ℝ)
    (hg : ∀ n x y, dist (g n x) (g n y) = l n * dist x y) (ν : ProbabilityMeasure Plane)
    (hs' : Tendsto (fun n => empirical (Q n) (hq n) (g n)) atTop (𝓝 ν))
    {H : Set Plane} (hH : IsCompact H) (hn : ∀ x ∈ H, (ν : Measure Plane) {x}=0)
    (E : Plane ≃ᵢ Plane) (hgraph : HorizontalChain (E '' H)) : (ν : Measure Plane) H = 0 := by
  let θ := ν.map (OnePoint.some : Plane → OnePoint Plane)
  have hemb := (OnePoint.isOpenEmbedding_coe (X := Plane)).measurableEmbedding
  have ht : Tendsto (fun n => empirical (Q n) (hq n) (fun x => OnePoint.some (g n x))) atTop (𝓝 θ) :=
    ((ProbabilityMeasure.continuous_map OnePoint.continuous_coe).continuousAt.tendsto.comp hs').congr
      (fun n => empirical_map_eq (Q n) (hq n) (g n) hemb.measurable)
  have happ (B : Set Plane) : (θ : Measure (OnePoint Plane)) (OnePoint.some '' B) = (ν : Measure Plane) B := by
    change ((ν : Measure Plane).map OnePoint.some) (OnePoint.some '' B) = _
    rw [hemb.map_apply,Set.preimage_image_eq _ hemb.injective]
  have hv (x : Plane) (hx : x ∈ H) : (θ : Measure (OnePoint Plane)) {OnePoint.some x} = 0 := by
    simpa only [Set.image_singleton] using (happ {x}).trans (hn x hx)
  exact (happ H).symm.trans (near.spatial_chain_zero hq g l hg θ ht hH hv E hgraph)

theorem node_marks_are_atomic (P Q : ℕ → Finset Plane) (hq : ∀ n, (Q n).Nonempty) (hs : ∀ n, Q n ⊆ P n)
    (near : NearExtremal Q) (e : Plane ≃ₗᵢ[ℝ] Plane) (i : Fin 8) (hg : ∀ n, GenericSectorRanks (P n) e.toLinearEquiv i)
    (o : ℕ → Plane) (d : ℕ → ℝ) (hd : ∀ n, 0<d n) (μ : ProbabilityMeasure RankedSite)
    (hw : Tendsto (fun n => empirical (Q n) (hq n) (nodeAttributes (P n) e i (hg n) (o n) (d n))) atTop (𝓝 μ))
    (C : Set RankSquare) (hC : MeasurableSet C) (hchain : ∀ x ∈ C, ∀ y ∈ C, (x,y) ∈ squareComparable)
    {a : Fin 2 → ℝ} {p : ℝ} (hunif : ∀ j, (μ : Measure RankedSite).map (fun z => rankCoord j z.2) = uniformRankInterval (a j) p) :
    markedSpatial (μ : Measure RankedSite) C {x | ((μ : Measure RankedSite).map Prod.fst) {x} = 0} = 0 := by
  by_contra hpos
  obtain ⟨H,hH,hm,hn,hgraph⟩ := positive_marked_graph (μ : Measure RankedSite) C hC hchain e i
    (node_rank_agreement P Q hq hs e i hg o d hd hw) hunif (pos_iff_ne_zero.mpr hpos)
  let ν := μ.map Prod.fst
  let g n := normalizeSite (o n) (d n)
  have hs' : Tendsto (fun n => empirical (Q n) (hq n) (g n)) atTop (𝓝 ν) := empirical_projection_limit
    Q hq (fun n => nodeAttributes (P n) e i (hg n) (o n) (d n)) μ (Prod.fst : RankedSite → Plane)
    continuous_fst hw
  have hscl (n : ℕ) (x y : Plane) : dist (g n x) (g n y) = (d n)⁻¹ * dist x y :=
    (normalizeSite_dist _ (hd n) x y).trans (by ring)
  exact hm.ne' (compactify_graph hq near g _ hscl ν hs' hH hn (graphFrame e i).toIsometryEquiv hgraph)

end
end ErdosPinnedDistances.HullSampling

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceDescentStep.lean` -/

/-! Choose a spatial atom preserving the strict payoff and construct the next raw-site node. -/

namespace ErdosPinnedDistances
open HullSampling _root_.Finset _root_.Set _root_.Filter _root_.MeasureTheory
open scoped _root_.Topology _root_.ENNReal
noncomputable section
theorem ChainNode.smaller {G : ℕ → Finset Plane} {hne : ∀ n, (G n).Nonempty}
    (root : MarkedRoot G hne) {U : Set RankSquare} (hU : IsOpen U) (s : ChainNode root U) :
    ∃ t : ChainNode root U, t.width ≤ nodeCap*s.width := by
  have hq (n : ℕ) : (s.sites n).Nonempty := Finset.card_pos.mp (by have := s.two n; omega)
  let A n := root.labels (s.index n)
  obtain ⟨o,d,φ,μ,hd,hφ,weak,rank,cap⟩ := normalize_node_compact s.near s.two hq A s.ranks s.rankLimit
  let P k := root.sites (s.index (φ k))
  let Q k := s.sites (φ k)
  let O k := o (φ k)
  let D k := d (φ k)
  let g k := root.labels (s.index (φ k))
  have hQ (k : ℕ) : (Q k).Nonempty := hq (φ k)
  have near : NearExtremal Q := s.near.subsequence hφ.tendsto_atTop
  have hmap : (μ : Measure RankedSite).map Prod.snd = (s.ranks : Measure RankSquare) :=
    congrArg (fun p : ProbabilityMeasure RankSquare => (p : Measure RankSquare)) rank
  have hunif (j : Fin 2) : (μ : Measure RankedSite).map (fun z => rankCoord j z.2) =
      uniformRankInterval (s.start j) s.width := by
    rw [← s.uniform j,← hmap,Measure.map_map (continuous_rankCoord j).measurable measurable_snd]
    rfl
  have diffuse := node_marks_are_atomic P Q hQ (fun k => s.subset (φ k)) near root.frame root.sector
    (fun k => root.generic (root.subseq (s.index (φ k)))) O D (fun k => hd (φ k)) μ weak
    root.chain root.closed_chain.measurableSet root.comparable hunif
  have pay : chainPayoff ((μ : Measure RankedSite).map Prod.snd) root.chain U := hmap ▸ s.payoff
  obtain ⟨z,atom,keep⟩ := exists_payoff_spatial_atom (μ : Measure RankedSite) root.closed_chain hU pay diffuse
  let m := (μ : Measure RankedSite).real {p | p.1=z}
  have hm : 0 < m := atom
  have hmcap : m ≤ nodeCap := by
    have ht := cap z
    change ((((μ : Measure RankedSite).map Prod.fst) {z}).toReal) ≤ _ at ht
    rw [Measure.map_apply measurable_fst (measurableSet_singleton z)] at ht
    exact ht
  obtain ⟨ψ,r,η,hψ,_,_,sub,two,nearChild,ratio,childne,childweak,weighted⟩ :=
    zoom_positive_atom near hQ O D (fun k => hd (φ k)) g μ weak z atom
  let T k := zoomSites (Q (ψ k)) (O (ψ k)) (D (ψ k)) z (r k)
  have atom0 : (μ : Measure RankedSite) {p | p.1=z} ≠ 0 := by
    intro he
    exact hm.ne' (by simp [m,measureReal_def,he])
  obtain ⟨b,uniform⟩ := s.child_intervals root φ hφ O D (fun k => hd (φ k)) μ hQ weak rank z atom η
    (zoom_attribute_eq_cond _ _ z atom0 weighted)
  have dens := ratio.mul (s.density.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop))
  have density : Tendsto (fun k => ((T k).card:ℝ)/(root.sites (s.index (φ (ψ k)))).card)
      atTop (𝓝 (s.width*m)) := by
    rw [mul_comm]
    apply dens.congr
    intro k
    change ((T k).card:ℝ)/(Q (ψ k)).card * (((Q (ψ k)).card:ℝ)/(root.sites (s.index (φ (ψ k)))).card) = _
    have hn : ((Q (ψ k)).card:ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr (hQ (ψ k))
    exact div_mul_div_cancel₀ hn
  let t : ChainNode root U := {
    index := fun k => s.index (φ (ψ k))
    increasing := s.increasing.comp (hφ.comp hψ)
    sites := T
    subset := fun k => (sub k).trans (s.subset _)
    two := two
    near := nearChild
    width := s.width*m
    pos := mul_pos s.pos hm
    density := density
    ranks := η
    rankLimit := childweak
    start := b
    uniform := uniform
    payoff := zoom_chainPayoff _ _ z root.closed_chain hU keep weighted }
  exact ⟨t,by change s.width*m ≤ _; nlinarith [mul_le_mul_of_nonneg_left hmcap s.pos.le]⟩

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceDescentEnd.lean` -/

/-! The final contradiction when a descending node has a sufficiently short rank box. -/

namespace ErdosPinnedDistances
open HullSampling _root_.Finset _root_.MeasureTheory _root_.Filter Metric _root_.Set
open scoped _root_.Topology _root_.ENNReal
noncomputable section
private theorem interval_rank_null (ρ : ProbabilityMeasure RankSquare) (j : Fin 2)
    {a p : ℝ} (h : (ρ:Measure RankSquare).map (rankCoord j) = uniformRankInterval a p) (t : ℝ) :
    (ρ : Measure RankSquare) {x | rankCoord j x = t} = 0 := by
  have eq := congrArg (fun m : Measure ℝ => m {t}) h
  rw [Measure.map_apply (continuous_rankCoord j).measurable (measurableSet_singleton _)] at eq
  change (ρ:Measure RankSquare) ((rankCoord j) ⁻¹' {t}) = 0
  exact eq.trans (by simp [uniformRankInterval])

private theorem interval_rank_support (ρ : ProbabilityMeasure RankSquare) (j : Fin 2)
    {a p : ℝ} (h : (ρ:Measure RankSquare).map (rankCoord j) = uniformRankInterval a p) :
    ∀ᵐ x ∂(ρ:Measure RankSquare), rankCoord j x ∈ Icc a (a+p) := by
  have hm : MeasurePreserving (rankCoord j) (ρ:Measure RankSquare) (uniformRankInterval a p) :=
    ⟨(continuous_rankCoord j).measurable,h⟩
  apply hm.quasiMeasurePreserving.ae
  change Icc a (a+p) ∈ ae (uniformRankInterval a p)
  rw [mem_ae_iff,uniformRankInterval]
  simp [Measure.restrict_apply measurableSet_Icc.compl]

/-- Once the common width of a node's two uniform rank intervals falls below the
fixed separating radius, positive chain payoff contradicts the carrier obstruction. -/
theorem impossible_short_node {P G : ℕ → Finset Plane} (near : NearExtremal P)
    (hne : ∀ n, (P n).Nonempty) (sub : ∀ n, P n ⊆ G n)
    (e : Plane ≃ₗᵢ[ℝ] Plane) (i : Fin 8) (gen : ∀ n, GenericSectorRanks (G n) e.toLinearEquiv i)
    (ρ : ProbabilityMeasure RankSquare)
    (weak : Tendsto (fun n => empirical (P n) (hne n) (rankLabel (G n) e.toLinearEquiv i (gen n))) atTop (𝓝 ρ))
    (a : Fin 2 → ℝ) {p r : ℝ} (intervals : ∀ j, (ρ:Measure RankSquare).map (rankCoord j) = uniformRankInterval (a j) p)
    {C U : Set RankSquare} (hC : IsClosed C) (chain : ∀ x ∈ C, ∀ y ∈ C, (x,y) ∈ squareComparable)
    (hU : thickening r C ⊆ U) (payoff : chainPayoff ρ C U) (short : p < r) : False := by
  let B := {x : RankSquare | ∀ j, rankCoord j x ∈ Icc (a j) (a j+p)}
  have full : B ∈ ae (ρ:Measure RankSquare) := ae_all_iff.mpr fun j => interval_rank_support ρ j (intervals j)
  have diam (x : RankSquare) (hx : x ∈ B) (y : RankSquare) (hy : y ∈ B) : dist x y ≤ p := by
    have each j : |rankCoord j x-rankCoord j y| ≤ p := by
      have X := hx j
      have Y := hy j
      exact abs_le.mpr ⟨by linarith only [X.1,X.2,Y.1,Y.2],by linarith only [X.1,X.2,Y.1,Y.2]⟩
    rw [Prod.dist_eq,max_le_iff]
    exact ⟨each 0,each 1⟩
  have small := short_rank_box hU short diam ρ full payoff
  have hreal : (ρ:Measure RankSquare).real Cᶜ ≤ 1/10000 := by
    have val := ENNReal.toReal_mono (by finiteness) small
    simpa only [Measure.real,ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat] using val
  have coordzero₁ (t : ↥(Icc (0:ℝ) 1)) : (ρ:Measure RankSquare) {x | x.1=t}=0 := by
    have nul := interval_rank_null ρ 0 (intervals 0) t
    convert nul using 2
    ext x; exact Subtype.ext_iff
  have coordzero₂ (t : ↥(Icc (0:ℝ) 1)) : (ρ:Measure RankSquare) {x | x.2=t}=0 := by
    have nul := interval_rank_null ρ 1 (intervals 1) t
    convert nul using 2
    ext x; exact Subtype.ext_iff
  apply (near.rank_chain_complement hne _ ρ weak coordzero₁ coordzero₂
    (fun _ => (graphFrame e i).toIsometryEquiv) _ hC.measurableSet chain).not_ge hreal
  intro n x hx y hy eq
  have slope := sector_graph_slope e i ((rankLabel_comparable (gen n) (sub n hx) (sub n hy)).mp eq)
  change |graphFrame e i x 1-graphFrame e i y 1| ≤ |graphFrame e i x 0-graphFrame e i y 0|
  linarith only [slope,abs_nonneg (graphFrame e i x 1-graphFrame e i y 1)]

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceDescentStop.lean` -/

/-! A descending node with a positive chain payoff has width at least the
separating radius of the fixed neighborhood. -/

namespace ErdosPinnedDistances
open HullSampling _root_.Finset _root_.Set _root_.Filter _root_.MeasureTheory Metric
noncomputable section

theorem ChainNode.width_lower {G : ℕ → Finset Plane} {hne : ∀ n, (G n).Nonempty} (root : MarkedRoot G hne)
    {U : Set RankSquare} {r : ℝ} (hU : thickening r root.chain ⊆ U) (s : ChainNode root U) : r ≤ s.width := by
  by_contra! short
  exact impossible_short_node s.near (fun n => Finset.card_pos.mp (by have := s.two n; omega)) s.subset
    root.frame root.sector (fun n => root.generic (root.subseq (s.index n))) s.ranks s.rankLimit s.start s.uniform
    root.closed_chain root.comparable hU s.payoff short

end
end ErdosPinnedDistances

/-! ### Upstream module `Conjectures/ErdosPinnedDistanceTheorem.lean` -/

/-! Erdős Problem 654, the positive one-third improvement, including arbitrary collinearities. -/

namespace ErdosPinnedDistances
open _root_.Finset HullSampling _root_.MeasureTheory Metric

/-- The mean positive pinned-distance count beats one third by an absolute proportion
even when arbitrarily many sites are collinear. -/
theorem noFour_meanGap : NoFourMeanGap := by
  by_contra h
  obtain ⟨P,hsize,near⟩ := nearExtremal_of_noFour_failure h
  let G n := P (n+1)
  have two (n : ℕ) : 2 ≤ (G n).card := by have := hsize (n+1); dsimp [G]; omega
  have hp (n : ℕ) : (G n).Nonempty := card_pos.mp (by have := two n; omega)
  have nearG : NearExtremal G := near.subsequence (Filter.tendsto_add_atTop_nat 1)
  obtain ⟨root⟩ := exists_marked_root G hp nearG
  obtain ⟨U,r,hU,hr,hs,hw⟩ := chainPayoff_neighborhood root.rankLaw root.closed_chain root.mass_chain
  exact no_infinite_width_descent root hr (root_chain_node root two nearG hw)
    (ChainNode.smaller root hU) (ChainNode.width_lower root hs)

/-- Erdős Problem 654's one-third question, with the stronger average bound and a
common absolute constant for the average and the pin. -/
theorem erdos_654_one_third :
    ∃ (η : ℝ) (N : ℕ), 0 < η ∧ ∀ P : Finset Plane, N ≤ P.card → NoFourCocircular P →
      (1/3 + η) * (P.card : ℝ)^2 < ∑ x ∈ P, (pinnedCount P x : ℝ) ∧
      ∃ x ∈ P, (1/3 + η) * P.card < pinnedCount P x := by
  obtain ⟨η,N,hη,h⟩ := noFour_meanGap
  exact ⟨η,N,hη,fun P hN hp => ⟨h P hN hp,large_pin_of_mean (h P hN hp)⟩⟩

end ErdosPinnedDistances

/-! ### Upstream module `Solution.lean` -/

section

/- Both questions of Erdős 654. The external positive-gap theorem is due to
   the Solved Conjectures project, pinned in prepare.py.
   The geometric predicates below follow Formal Conjectures, Erdős problem 654. -/
open _root_.Filter _root_.Finset EuclideanGeometry ErdosPinnedDistances
noncomputable section
namespace JSP530

def Admissible (P : Finset Plane) : Prop :=
  ∀ T : Set Plane, T ⊆ (P : Set Plane) → T.ncard = 4 → ¬Cospherical T

def D (P : Finset Plane) (x : Plane) := ((P.erase x).image fun y => dist y x).card

lemma eqD (P : Finset Plane) (x : Plane) : D P x = pinnedCount P x := by
  unfold D pinnedCount radii
  simp_rw [dist_comm _ x]

lemma cap_iff (P : Finset Plane) : Admissible P ↔ NoFourCocircular P := by
  constructor
  · intro h c r
    by_contra! hbad
    obtain ⟨S,hS,hs⟩ := exists_subset_card_eq (s := P.filter (fun x => dist c x = r))
      (n := 4) (by omega)
    have sub : (S : Set Plane) ⊆ P := fun _ hx => (mem_filter.mp (hS hx)).1
    exact h S sub (by simpa using hs)
      ⟨c,r,fun x hx => (dist_comm _ _).trans (mem_filter.mp (hS hx)).2⟩
  · rintro h T sub size ⟨c,r,ht⟩
    have small : T ⊆ (↑(P.filter (fun x => dist c x = r)) : Set Plane) := by
      intro y hy
      exact mem_filter.mpr ⟨sub hy,(dist_comm _ _).trans (ht y hy)⟩
    have bd := Set.ncard_le_ncard small (finite_toSet _)
    rw [size, Set.ncard_coe_finset] at bd
    exact (by decide : ¬4 ≤ 3) (bd.trans (h c r))

theorem every_size (n : ℕ) : ∃ P : Finset Plane, P.card = n ∧ Admissible P ∧
    ∀ x ∈ P, (D P x : ℝ) < (3/4:ℝ)*n := by
  obtain ⟨P,hp,hc,hs⟩ := upper n
  refine ⟨P,hp,(cap_iff P).mpr hc,fun x hx => ?_⟩
  rw [eqD]
  have h : 4 * (pinnedCount P x : ℝ) < 3*n := by exact_mod_cast hs x hx
  linarith

theorem negative :
    ¬ ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ P : Finset Plane, P.card = n → Admissible P →
      ∃ x ∈ P, (1 - ε) * (n : ℝ) < (D P x : ℝ) := by
  intro h
  obtain ⟨n,hn⟩ := (h (1/4) (by norm_num)).exists
  obtain ⟨P,hp,hc,hs⟩ := every_size n
  obtain ⟨x,hx,hb⟩ := hn P hp hc
  linarith [hs x hx]

/-- The global defect is quadratic, and a positive fraction of pins
beat one third by a uniform positive proportion. -/
theorem density :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ P : Finset Plane, P.card = n → Admissible P →
      c * (n : ℝ)^2 < classCount P 1 + classCount P 2 ∧
      c * n < ((P.filter fun x => (1/3+c) * (n:ℝ) < D P x).card : ℝ) := by
  obtain ⟨η,N,hη,h⟩ := erdos_654_one_third
  refine ⟨η/2,by positivity,eventually_atTop.mpr ⟨N,?_⟩⟩
  rintro _ hn P rfl hP
  have capP := (cap_iff P).mp hP
  have big := (h P hn capP).1
  have nn : 0 ≤ (P.card : ℝ) := by positivity
  constructor
  · have slack := noFour_slack_identity capP
    unfold totalCount pairMass at slack
    have h₂ : 0 ≤ classCount P 2 := by unfold classCount; positivity
    have h₃ : 0 ≤ η * (P.card : ℝ)^2 := by positivity
    linarith
  let t := (1/3+η/2) * (P.card:ℝ)
  let G := P.filter fun x => t < D P x
  have ub : (∑ x ∈ P, (pinnedCount P x : ℝ)) ≤
      ∑ x ∈ P, (t + if t < D P x then (P.card : ℝ) else 0) := by
    apply sum_le_sum
    intro x _
    split
    · have bd : pinnedCount P x ≤ P.card :=
        card_image_le.trans (card_le_card (erase_subset x P))
      exact le_add_of_nonneg_of_le (by unfold t; positivity) (by exact_mod_cast bd)
    · rw [← eqD, add_zero]
      exact le_of_not_gt (by assumption)
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at ub
  change _ ≤ (P.card : ℝ) * t + (G.card : ℝ) * P.card at ub
  change η/2 * (P.card:ℝ) < G.card
  by_contra! bad
  have mul := mul_le_mul_of_nonneg_right bad nn
  unfold t at ub
  linarith

theorem erdos654 :
    (¬ ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ P : Finset Plane, P.card = n → Admissible P →
      ∃ x ∈ P, (1 - ε) * (n : ℝ) < (D P x : ℝ)) ∧
    (∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ P : Finset Plane, P.card = n → Admissible P →
      ∃ x ∈ P, (1/3+c) * (n : ℝ) < (D P x : ℝ)) := by
  refine ⟨negative,?_⟩
  obtain ⟨c,hc,hd⟩ := density
  refine ⟨c,hc,?_⟩
  filter_upwards [hd] with n hn
  intro P size good
  have hp := (hn P size good).2
  have pos := lt_of_le_of_lt (show (0:ℝ) ≤ c*n by positivity) hp
  obtain ⟨x,hx⟩ := card_pos.mp (by exact_mod_cast pos :
    0 < (P.filter fun x => (1/3+c)*(n : ℝ) < D P x).card)
  exact ⟨x,mem_filter.mp hx⟩

end JSP530

/-- Erdős 654, both parts. For finite sets in the Euclidean plane with no
four points on a circle, a pin seeing almost all distances need not exist.
A pin beating one third by a fixed positive proportion always exists
for sufficiently large sets. Collinear points are allowed. -/
theorem erdos_654 :
    (¬ ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = n →
      (∀ T : Set (EuclideanSpace ℝ (Fin 2)), T ⊆ (P : Set _) → T.ncard = 4 → ¬Cospherical T) →
      ∃ x ∈ P, (1 - ε) * (n : ℝ) < (((P.erase x).image fun y => dist y x).card : ℝ)) ∧
    (∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = n →
      (∀ T : Set (EuclideanSpace ℝ (Fin 2)), T ⊆ (P : Set _) → T.ncard = 4 → ¬Cospherical T) →
      ∃ x ∈ P, (1 / 3 + c) * (n : ℝ) < (((P.erase x).image fun y => dist y x).card : ℝ)) := JSP530.erdos654

end
end

#print axioms erdos_654
-- 'Erdos654.erdos_654' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos654
