import Mathlib

namespace Erdos872

/-
# Erdős Problem 872

Consider the two-player game in which players alternately choose integers from $\{2,3,\ldots,n\}$ to
be included in some set $A$ such that no $a\mid b$ for $a\neq b\in A$. The game ends when no legal
move is possible. One player wants the game to last as long as possible, the other wants the game to
end quickly. How long can the game be guaranteed to last for? At least $\epsilon n$?
$(1-\epsilon)\frac{n}{2}$?

Let $L(n)$ be the length with best play when the player who wants a long game moves first. The
answer to both questions is **no**. `erdos_872` proves it.

Formalised by Om Buddhdev in `xa8zz/erdos-872-order-lean` (`Solution.lean`); the 18 modules forming
its import closure are flattened here in dependency order, with the `module` and `public` keywords
removed. The final theorem `erdos_872` combines upstream's `not_eventually_linear` and
`not_eventually_half`. Some Mathlib definitions, such as the real operations and integrals, which
the module system hides upstream, are made irreducible at the top. No mathematical content is
changed.

Declarations that `erdos_872` does not depend on have been removed.
-/
-- Lean's module system hides Mathlib's private definitions of the operations on `ℝ` from upstream's
-- files. This file is not a module, so they are made irreducible instead.
open private Real.zero Real.one Real.add Real.neg Real.mul Real.inv'
  Real.lt Real.le Real.sup Real.inf from Mathlib.Basic.Real.Basic
attribute [local irreducible] Real.zero Real.one Real.add Real.neg Real.mul Real.inv'
  Real.lt Real.le Real.sup Real.inf
-- The same holds for these, which Mathlib declared irreducible before it used the module system.
attribute [local irreducible] nhds tprod finsum finprod tangentConeAt fderiv fderivWithin
  Asymptotics.IsBigO Asymptotics.IsBigOWith Asymptotics.IsLittleO Complex.exp NormedSpace.exp
  Polynomial.eval₂ LinearMap.det Module.rank Module.Basis.addHaar stdOrthonormalBasis
  Metric.hausdorffEDist StieltjesFunction.measure MeasureTheory.integral MeasureTheory.L1.integral
  MeasureTheory.lintegral MeasureTheory.toMeasurable MeasureTheory.condExp MeasureTheory.condLExp
  MeasureTheory.Measure.map MeasureTheory.Measure.pi MeasureTheory.Measure.prod
  MeasureTheory.Measure.rnDeriv MeasureTheory.Measure.singularPart
  ProbabilityTheory.Kernel.compProd ProbabilityTheory.Kernel.parallelComp

/-! ### Upstream module `Erdos872/Game.lean` -/

/-! The game of Erdős Problem 872. The definitions through `L` are those of Formal Conjectures. -/

noncomputable section

/-- A primitive subset of $\{2, \dots, n\}$ is a set in which no element divides another.
The quantified divisibility condition is one-sided because the variables range over all ordered
pairs of distinct elements. -/
def IsPrimitive (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 2 n ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ a ∣ b

/- The two-player primitive-set saturation game on `{2, ..., n}`.

A position records the already claimed set and the unclaimed pool. A legal move chooses `x` from
the pool such that adding `x` keeps the claimed set primitive. The next position inserts `x` into
the claimed set and erases `x` from the pool. Elements that have become illegal are left in the
pool, but `legalMoves` filters them out at the next turn. Thus the game ends exactly when no
unclaimed element can be legally added, and the pool cardinality strictly decreases after every
played move.
-/

/-- A game position consists of the already claimed set and the still unclaimed pool. -/
structure GamePos (n : ℕ) where
  claimed : Finset ℕ
  pool : Finset ℕ

/-- The legal moves from a position: unclaimed elements whose insertion preserves primitiveness. -/
def legalMoves {n : ℕ} (p : GamePos n) : Finset ℕ :=
  open scoped Classical in
  p.pool.filter fun x => IsPrimitive n (insert x p.claimed)

/-- Apply a move by claiming `x` and removing it from the unclaimed pool.

This function is intentionally total: if `x` is not legal, it still returns the formal position
obtained by inserting and erasing `x`. The minimax recursion below only calls it for
`x ∈ legalMoves p`. -/
def applyMove {n : ℕ} (p : GamePos n) (x : ℕ) : GamePos n where
  claimed := insert x p.claimed
  pool := p.pool.erase x

/-- The empty starting position on $\{2, \dots, n\}$. -/
def startPos (n : ℕ) : GamePos n where
  claimed := ∅
  pool := Finset.Icc 2 n

/-- Auxiliary finite minimax recursion with an explicit fuel bound.

At a Prolonger turn (`turn = true`) the recursion takes the maximum over legal moves; at a
Shortener turn (`turn = false`) it takes the minimum. If there are no legal moves, or the fuel is
exhausted, it returns the current final size `p.claimed.card`. Starting with fuel `p.pool.card` is
sufficient because every played move erases the chosen pool element. -/
def gameValueAux {n : ℕ} : ℕ → Bool → GamePos n → ℕ
  | 0, _turn, p => p.claimed.card
  | fuel + 1, turn, p =>
      let moves := legalMoves p
      let f := fun x => gameValueAux fuel (!turn) (applyMove p x)
      let vals := moves.image f
      if h : moves.Nonempty then
        let hvals : vals.Nonempty := h.image f
        if turn then vals.max' hvals else vals.min' hvals
      else
        p.claimed.card

/-- The minimax value of the primitive-set saturation game from `p`, with Prolonger to move.

This is a genuine game-value definition rather than an uninterpreted placeholder. It unfolds the
finite game tree up to `p.pool.card` moves; at each node Prolonger maximizes and Shortener
minimizes the eventual terminal cardinality. -/
def gameLength {n : ℕ} : GamePos n → ℕ := fun p =>
  gameValueAux p.pool.card true p

/-- The Erdős primitive-set game length on $\{2, \dots, n\}$. -/
def L (n : ℕ) : ℕ := gameLength (startPos n)

end

namespace OrderAudit
open Erdos872

/-- The same game with Shortener choosing the first move. -/
noncomputable def shortFirst (n : ℕ) :=
  gameValueAux (startPos n).pool.card false (startPos n)

end OrderAudit

/-- Membership in `legalMoves`: a legal move is a pool element whose insertion preserves
primitiveness. -/
lemma mem_legalMoves {n : ℕ} {p : GamePos n} {x : ℕ} :
    x ∈ legalMoves p ↔ x ∈ p.pool ∧ IsPrimitive n (insert x p.claimed) := by
  classical
  simp [legalMoves]

namespace OrderAudit
theorem legal_start (n : ℕ) : legalMoves (startPos n) = Finset.Icc 2 n := by
  ext t
  simp [mem_legalMoves, IsPrimitive, startPos]

end OrderAudit

/-! ### Upstream module `Erdos872/Cones.lean` -/

/-! Divisibility-minimal roots, legal subsets and quotient boards, adapted from Mira Leung. -/

noncomputable section
namespace PartsIDisproof
open _root_.Filter _root_.Finset

/-- Lemma 3.1: Two self-rough tags with a common multiple `≤ N` are comparable under
divisibility. -/
lemma selfRough_comparable_of_lcm_le {N s t : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hrough_s : ∀ p : ℕ, p.Prime → p ∣ s → N / s < p)
    (hrough_t : ∀ p : ℕ, p.Prime → p ∣ t → N / t < p)
    (hlcm : Nat.lcm s t ≤ N) :
    s ∣ t ∨ t ∣ s := by
  suffices h : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → b ≤ a →
      (∀ p : ℕ, p.Prime → p ∣ b → N / b < p) →
      Nat.lcm a b ≤ N → b ∣ a by
    rcases le_total t s with hts | hst
    · exact Or.inr (h s t hs ht hts hrough_t hlcm)
    · exact Or.inl (h t s ht hs hst hrough_s (by rwa [Nat.lcm_comm]))
  intro a b ha hb hba hrough_b hlab
  by_contra hndvd
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hnotle : ¬ b.factorization ≤ a.factorization := by
    intro hle
    exact hndvd ((Nat.factorization_le_iff_dvd hb0 ha0).mp hle)
  rw [Finsupp.le_def] at hnotle
  push Not at hnotle
  obtain ⟨p, hp_lt⟩ := hnotle
  have hp_pos : 0 < b.factorization p := lt_of_le_of_lt (Nat.zero_le _) hp_lt
  have hp_mem : p ∈ b.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hp_pos)),
      Nat.dvd_of_factorization_pos (Nat.ne_of_gt hp_pos), hb0⟩
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_dvd_b : p ∣ b := Nat.dvd_of_mem_primeFactors hp_mem
  have hlt_p : N / b < p := hrough_b p hp_prime hp_dvd_b
  have hdiv_le : N / a ≤ N / b := Nat.div_le_div_left hba hb
  have hNa_lt_p : N / a < p := lt_of_le_of_lt hdiv_le hlt_p
  have hN_lt_ap : N < a * p := by
    have h1 : N < a * (N / a + 1) := by
      have hmod : N % a < a := Nat.mod_lt N ha
      have hdm := Nat.div_add_mod N a
      nlinarith
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left a hNa_lt_p)
  have hap_dvd : a * p ∣ Nat.lcm a b := by
    have hap0 : a * p ≠ 0 := Nat.mul_ne_zero ha0 hp_prime.ne_zero
    have hlcm0 : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha0 hb0
    rw [← Nat.factorization_le_iff_dvd hap0 hlcm0, Finsupp.le_def]
    intro q
    rw [Nat.factorization_mul ha0 hp_prime.ne_zero, add_apply,
      Nat.factorization_lcm ha0 hb0, Finsupp.sup_apply]
    by_cases hqp : q = p
    · subst hqp
      rw [hp_prime.factorization_self]
      exact le_trans (Nat.succ_le_of_lt hp_lt) (le_max_right _ _)
    · rw [hp_prime.factorization, Finsupp.single_eq_of_ne hqp, add_zero]
      exact le_max_left _ _
  have hap_le : a * p ≤ Nat.lcm a b :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.lcm_ne_zero ha0 hb0)) hap_dvd
  omega

/-- The divisibility-minimal elements of a finite set of positive integers. -/
def minimalRoots (T : Finset ℕ) : Finset ℕ :=
  T.filter (fun t => ∀ s ∈ T, s ∣ t → s = t)

lemma minimalRoots_subset (T : Finset ℕ) : minimalRoots T ⊆ T :=
  Finset.filter_subset _ _

/-- Every element of a set of positive integers is divisible by some minimal element. -/
lemma exists_minimalRoot_dvd {T : Finset ℕ} (hpos : ∀ t ∈ T, 1 ≤ t) {t : ℕ} (ht : t ∈ T) :
    ∃ r ∈ minimalRoots T, r ∣ t := by
  induction t using Nat.strongRecOn with
  | ind n ih =>
    by_cases hmin : ∀ s ∈ T, s ∣ n → s = n
    · exact ⟨n, Finset.mem_filter.mpr ⟨ht, hmin⟩, dvd_refl n⟩
    · push Not at hmin
      obtain ⟨s, hsT, hsn, hsne⟩ := hmin
      have hnpos : 0 < n := hpos n ht
      have hslt : s < n := lt_of_le_of_ne (Nat.le_of_dvd hnpos hsn) hsne
      obtain ⟨r, hr, hrs⟩ := ih s hslt hsT
      exact ⟨r, hr, dvd_trans hrs hsn⟩

/-- Distinct minimal self-rough tags have `lcm > N`. -/
lemma minimalRoots_lcm_gt {N : ℕ} {T : Finset ℕ}
    (hT : ∀ t ∈ T, 1 ≤ t ∧ ∀ p : ℕ, p.Prime → p ∣ t → N / t < p)
    {r₁ r₂ : ℕ} (hr₁ : r₁ ∈ minimalRoots T) (hr₂ : r₂ ∈ minimalRoots T) (hne : r₁ ≠ r₂) :
    N < Nat.lcm r₁ r₂ := by
  by_contra hle
  push Not at hle
  have hr₁T := minimalRoots_subset T hr₁
  have hr₂T := minimalRoots_subset T hr₂
  rcases selfRough_comparable_of_lcm_le (hT r₁ hr₁T).1 (hT r₂ hr₂T).1
      (hT r₁ hr₁T).2 (hT r₂ hr₂T).2 hle with h12 | h21
  · exact hne ((Finset.mem_filter.mp hr₂).2 r₁ hr₁T h12)
  · exact hne ((Finset.mem_filter.mp hr₁).2 r₂ hr₂T h21).symm

/-- Elements of distinct minimal root cones in `{1, ..., N}` are incomparable under
divisibility (and in particular disjoint). -/
lemma minimalRoots_cone_incomparable {N : ℕ} {R : Finset ℕ}
    (hlcm : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → N < Nat.lcm r₁ r₂)
    {r₁ r₂ x y : ℕ} (hr₁ : r₁ ∈ R) (hr₂ : r₂ ∈ R) (hne : r₁ ≠ r₂)
    (hx : r₁ ∣ x) (hy : r₂ ∣ y) (hyN : y ≤ N) (hy0 : 0 < y) :
    ¬ x ∣ y := by
  intro hxy
  have hdvd : Nat.lcm r₁ r₂ ∣ y := Nat.lcm_dvd (dvd_trans hx hxy) hy
  have hle : Nat.lcm r₁ r₂ ≤ y := Nat.le_of_dvd hy0 hdvd
  have hgt := hlcm r₁ hr₁ r₂ hr₂ hne
  omega

/-- The quotient cone `C_r = {x ∈ Icc 1 N | r ∣ x}` has cardinality `N / r`. -/
lemma card_cone_eq_div {N r : ℕ} (hr : 1 ≤ r) :
    ((Finset.Icc 1 N).filter (r ∣ ·)).card = N / r := by
  have heq : (Finset.Icc 1 N).filter (r ∣ ·) = (Finset.Icc 1 (N / r)).image (r * ·) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hx1, hxN⟩, ⟨m, rfl⟩⟩
      refine ⟨m, ⟨?_, ?_⟩, rfl⟩
      · by_contra hm
        have hm0 : m = 0 := by omega
        subst hm0
        omega
      · exact (Nat.le_div_iff_mul_le hr).mpr (by linarith)
    · rintro ⟨m, ⟨hm1, hmN⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, dvd_mul_right r m⟩
      · nlinarith
      · exact (Nat.le_div_iff_mul_le hr).mp hmN |> fun h => by linarith
  rw [heq, Finset.card_image_of_injective _ (fun a b hab => Nat.eq_of_mul_eq_mul_left hr hab)]
  simp

/-! ## Sub-downsets, moves, and quotient cone projections -/

/-- `L'` is obtained from `L` by erasing a divisibility-upset of `L`. -/
def IsSubDownset (L' L : Finset ℕ) : Prop :=
  L' ⊆ L ∧ ∀ y ∈ L', ∀ x ∈ L, x ∣ y → x ∈ L'

lemma isSubDownset_refl (L : Finset ℕ) : IsSubDownset L L :=
  ⟨Subset.refl L, fun _ _ _ hx _ => hx⟩

lemma isSubDownset_trans {L₁ L₂ L₃ : Finset ℕ}
    (h12 : IsSubDownset L₁ L₂) (h23 : IsSubDownset L₂ L₃) :
    IsSubDownset L₁ L₃ :=
  ⟨Subset.trans h12.1 h23.1, fun y hy x hx hxy => h12.2 y hy x (h23.2 y (h12.1 hy) x hx hxy) hxy⟩

/-- Selecting `x` removes all elements comparable with `x` under divisibility. -/
def afterMove (L : Finset ℕ) (x : ℕ) : Finset ℕ :=
  L.filter (fun y => ¬ y ∣ x ∧ ¬ x ∣ y)

lemma afterMove_subset (L : Finset ℕ) (x : ℕ) : afterMove L x ⊆ L :=
  Finset.filter_subset _ _

lemma notMem_afterMove_self (L : Finset ℕ) (x : ℕ) : x ∉ afterMove L x := by
  simp [afterMove]

lemma card_afterMove_lt {L : Finset ℕ} {x : ℕ} (hx : x ∈ L) :
    (afterMove L x).card < L.card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  exact ⟨afterMove_subset L x, fun heq => notMem_afterMove_self L x (heq.symm ▸ hx)⟩

/-- Quotient projection of `L` onto the cone of `r`: `m ∈ proj r L ↔ r * m ∈ L` (for `r ≥ 1`). -/
def proj (r : ℕ) (L : Finset ℕ) : Finset ℕ :=
  (L.filter (r ∣ ·)).image (· / r)

lemma mem_proj_iff {r : ℕ} (hr : 1 ≤ r) {L : Finset ℕ} {m : ℕ} :
    m ∈ proj r L ↔ r * m ∈ L := by
  simp only [proj, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨x, ⟨hxL, ⟨k, rfl⟩⟩, rfl⟩
    rwa [Nat.mul_div_cancel_left k hr]
  · intro hrm
    exact ⟨r * m, ⟨hrm, dvd_mul_right r m⟩, Nat.mul_div_cancel_left m hr⟩

lemma proj_mono {r : ℕ} {L₁ L₂ : Finset ℕ} (h : L₁ ⊆ L₂) : proj r L₁ ⊆ proj r L₂ := by
  intro m hm
  rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
  rw [Finset.mem_filter] at hx
  exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨h hx.1, hx.2⟩, rfl⟩

lemma proj_isSubDownset {r : ℕ} (hr : 1 ≤ r) {L' L : Finset ℕ} (h : IsSubDownset L' L) :
    IsSubDownset (proj r L') (proj r L) := by
  refine ⟨proj_mono h.1, ?_⟩
  intro m₂ hm₂ m₁ hm₁ hm12
  rw [mem_proj_iff hr] at hm₁ hm₂ ⊢
  exact h.2 (r * m₂) hm₂ (r * m₁) hm₁ (mul_dvd_mul_left r hm12)

/-- An external selection `x` (not divisible by `r`) acts on `proj r L` as an upset erasure! -/
lemma proj_afterMove_external {r : ℕ} (hr : 1 ≤ r) {L : Finset ℕ} {x : ℕ} (hndvd : ¬ r ∣ x) :
    IsSubDownset (proj r (afterMove L x)) (proj r L) := by
  refine ⟨proj_mono (afterMove_subset L x), ?_⟩
  intro m₂ hm₂ m₁ hm₁ hm12
  rw [mem_proj_iff hr] at hm₁ hm₂ ⊢
  rw [afterMove, Finset.mem_filter] at hm₂ ⊢
  refine ⟨hm₁, ?_, ?_⟩
  · intro h
    exact hndvd (dvd_trans (dvd_mul_right r m₁) h)
  · intro h
    exact hm₂.2.2 (dvd_trans h (mul_dvd_mul_left r hm12))

/-- An internal selection `r * m` acts on `proj r L` exactly as `afterMove (proj r L) m`. -/
lemma proj_afterMove_internal {r : ℕ} (hr : 1 ≤ r) (L : Finset ℕ) (m : ℕ) :
    proj r (afterMove L (r * m)) = afterMove (proj r L) m := by
  ext k
  simp only [mem_proj_iff hr, afterMove, Finset.mem_filter]
  have h1 : r * k ∣ r * m ↔ k ∣ m := mul_dvd_mul_iff_left (by omega)
  have h2 : r * m ∣ r * k ↔ m ∣ k := mul_dvd_mul_iff_left (by omega)
  rw [h1, h2]

/-- Selecting the root tag `r` clears its entire cone. -/
lemma proj_afterMove_root {r : ℕ} (hr : 1 ≤ r) (L : Finset ℕ) :
    proj r (afterMove L r) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro m hm
  rw [mem_proj_iff hr, afterMove, Finset.mem_filter] at hm
  exact hm.2.2 (dvd_mul_right r m)

/-- Unprocessed cone invariant: if `r ∉ L → proj r L = ∅`, this is preserved by upset
erasures and by external selections `x` with `¬ r ∣ x`. -/
lemma root_dead_of_isSubDownset {r : ℕ} (hr : 1 ≤ r) {L' L : Finset ℕ}
    (hsub : IsSubDownset L' L) (hinv : r ∉ L → proj r L = ∅) (hr' : r ∉ L') :
    proj r L' = ∅ := by
  by_cases hrL : r ∈ L
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro m hm
    rw [mem_proj_iff hr] at hm
    exact hr' (hsub.2 (r * m) hm r hrL (dvd_mul_right r m))
  · have h := hinv hrL
    exact Finset.subset_empty.mp (h ▸ proj_mono hsub.1)

lemma root_dead_of_external {r : ℕ} (hr : 1 ≤ r) {L : Finset ℕ} {x : ℕ}
    (hndvd : ¬ r ∣ x) (hinv : r ∉ L → proj r L = ∅) (hr' : r ∉ afterMove L x) :
    proj r (afterMove L x) = ∅ := by
  by_cases hrL : r ∈ L
  · rw [afterMove, Finset.mem_filter] at hr'
    have hxr : x ∣ r := by
      by_contra hnx
      exact hr' ⟨hrL, hndvd, hnx⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro m hm
    rw [mem_proj_iff hr, afterMove, Finset.mem_filter] at hm
    exact hm.2.2 (dvd_trans hxr (dvd_mul_right r m))
  · have h := hinv hrL
    exact Finset.subset_empty.mp (h ▸ proj_mono (afterMove_subset L x))

lemma proj_isSubDownset_Icc {N r : ℕ} (hr : 1 ≤ r) {D : Finset ℕ}
    (hD : IsSubDownset D (Finset.Icc 1 N)) :
    IsSubDownset (proj r D) (Finset.Icc 1 (N / r)) := by
  refine ⟨?_, ?_⟩
  · intro m hm
    rw [mem_proj_iff hr] at hm
    have hrm := Finset.mem_Icc.mp (hD.1 hm)
    rw [Finset.mem_Icc]
    refine ⟨?_, (Nat.le_div_iff_mul_le hr).mpr (by linarith)⟩
    by_contra hm0
    have : m = 0 := by omega
    subst this
    omega
  · intro m₂ hm₂ m₁ hm₁ hm12
    rw [mem_proj_iff hr] at hm₂ ⊢
    rw [Finset.mem_Icc] at hm₁
    have hrm₁ : r * m₁ ∈ Finset.Icc 1 N := by
      rw [Finset.mem_Icc]
      refine ⟨by nlinarith, ?_⟩
      have := (Nat.le_div_iff_mul_le hr).mp hm₁.2
      linarith
    exact hD.2 (r * m₂) hm₂ (r * m₁) hrm₁ (mul_dvd_mul_left r hm12)

end PartsIDisproof
end

/-! ### Upstream module `Erdos872/Robust.lean` -/

/-! Mira Leung’s robust minimax bound for Prolonger openings and adaptive erasures. -/

noncomputable section
namespace PartsIDisproof
open _root_.Filter _root_.Finset

/-- Phases of the robust game: Prolonger opening with `b` moves left, Shortener turn, or
regular Prolonger turn (with pass option). -/
inductive Phase where
  | openP (b : ℕ)
  | shortener
  | prolonger

/-- Phase tie-breaker for well-founded recursion: `0` for Shortener, `1` for Prolonger/opening. -/
def Phase.nonShort : Phase → ℕ
  | .shortener => 0
  | .prolonger => 1
  | .openP _ => 1

/-- `SWin L p k` holds when Shortener can guarantee at most `k` total selections from live
set `L` in phase `p`, against all adaptive upset erasures and Prolonger choices. -/
def SWin (L : Finset ℕ) (p : Phase) (k : ℕ) : Prop :=
  if L = ∅ then True
  else match p with
  | .openP 0 =>
      ∀ L', IsSubDownset L' L → SWin L' .shortener k
  | .openP (b + 1) =>
      ∀ L', IsSubDownset L' L →
        SWin L' .shortener k ∧
        ∀ x ∈ L', ∃ k', k' + 1 ≤ k ∧ SWin (afterMove L' x) (.openP b) k'
  | .prolonger =>
      ∀ L', IsSubDownset L' L →
        SWin L' .shortener k ∧
        ∀ x ∈ L', ∃ k', k' + 1 ≤ k ∧ SWin (afterMove L' x) .shortener k'
  | .shortener =>
      ∀ L', IsSubDownset L' L →
        L' = ∅ ∨ ∃ x : {y // y ∈ L'}, ∃ k', k' + 1 ≤ k ∧ SWin (afterMove L' x.1) .prolonger k'
termination_by 2 * L.card + p.nonShort
decreasing_by
  · have h1 := Finset.card_le_card ‹IsSubDownset _ L›.1
    simp only [Phase.nonShort]
    omega
  · have h1 := Finset.card_le_card ‹IsSubDownset _ L›.1
    simp only [Phase.nonShort]
    omega
  · have h1 := Finset.card_le_card ‹IsSubDownset _ L›.1
    have h2 := card_afterMove_lt ‹_ ∈ _›
    simp only [Phase.nonShort]
    omega
  · have h1 := Finset.card_le_card ‹IsSubDownset _ L›.1
    simp only [Phase.nonShort]
    omega
  · have h1 := Finset.card_le_card ‹IsSubDownset _ L›.1
    have h2 := card_afterMove_lt ‹_ ∈ _›
    simp only [Phase.nonShort]
    omega
  · have h1 := Finset.card_le_card ‹IsSubDownset _ L›.1
    have h2 := card_afterMove_lt x.2
    simp only [Phase.nonShort]
    omega

lemma SWin.empty (p : Phase) (k : ℕ) : SWin ∅ p k := by
  rw [SWin.eq_def]
  simp

lemma SWin.openP_zero {L : Finset ℕ} {k : ℕ}
    (h : ∀ L', IsSubDownset L' L → SWin L' .shortener k) :
    SWin L (.openP 0) k := by
  rw [SWin.eq_def]
  by_cases hL : L = ∅
  · simp [hL]
  · simp only [hL, ↓reduceIte]
    exact h

lemma SWin.openP_succ {L : Finset ℕ} {b k : ℕ}
    (h : ∀ L', IsSubDownset L' L →
      SWin L' .shortener k ∧
      ∀ x ∈ L', ∃ k', k' + 1 ≤ k ∧ SWin (afterMove L' x) (.openP b) k') :
    SWin L (.openP (b + 1)) k := by
  rw [SWin.eq_def]
  by_cases hL : L = ∅
  · simp [hL]
  · simp only [hL, ↓reduceIte]
    exact h

lemma SWin.prolonger {L : Finset ℕ} {k : ℕ}
    (h : ∀ L', IsSubDownset L' L →
      SWin L' .shortener k ∧
      ∀ x ∈ L', ∃ k', k' + 1 ≤ k ∧ SWin (afterMove L' x) .shortener k') :
    SWin L .prolonger k := by
  rw [SWin.eq_def]
  by_cases hL : L = ∅
  · simp [hL]
  · simp only [hL, ↓reduceIte]
    exact h

lemma SWin.shortener {L : Finset ℕ} {k : ℕ}
    (h : ∀ L', IsSubDownset L' L →
      L' = ∅ ∨ ∃ x ∈ L', ∃ k', k' + 1 ≤ k ∧ SWin (afterMove L' x) .prolonger k') :
    SWin L .shortener k := by
  rw [SWin.eq_def]
  by_cases hL : L = ∅
  · simp [hL]
  · simp only [hL, ↓reduceIte]
    intro L' hL'
    rcases h L' hL' with rfl | ⟨x, hx, k', hk', hsw⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨x, hx⟩, k', hk', hsw⟩

private lemma SWin.mono_k_shortener {L : Finset ℕ} {k₁ k₂ : ℕ}
    (h : SWin L .shortener k₁) (hle : k₁ ≤ k₂) :
    SWin L .shortener k₂ := by
  by_cases hL : L = ∅
  · subst hL; exact SWin.empty .shortener k₂
  · rw [SWin.eq_def] at h ⊢
    simp only [hL, ↓reduceIte] at h ⊢
    intro L' hL'
    rcases h L' hL' with rfl | ⟨x, k', hk', hsw⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨x, k', le_trans hk' hle, hsw⟩

lemma SWin.mono_k {L : Finset ℕ} {p : Phase} {k₁ k₂ : ℕ} (h : SWin L p k₁) (hle : k₁ ≤ k₂) :
    SWin L p k₂ := by
  by_cases hL : L = ∅
  · subst hL; exact SWin.empty p k₂
  · cases p with
    | shortener => exact h.mono_k_shortener hle
    | prolonger =>
      rw [SWin.eq_def] at h ⊢
      simp only [hL, ↓reduceIte] at h ⊢
      intro L' hL'
      refine ⟨(h L' hL').1.mono_k_shortener hle, fun x hx => ?_⟩
      obtain ⟨k', hk', hsw⟩ := (h L' hL').2 x hx
      exact ⟨k', le_trans hk' hle, hsw⟩
    | openP b =>
      cases b with
      | zero =>
        rw [SWin.eq_def] at h ⊢
        simp only [hL, ↓reduceIte] at h ⊢
        exact fun L' hL' => (h L' hL').mono_k_shortener hle
      | succ b =>
        rw [SWin.eq_def] at h ⊢
        simp only [hL, ↓reduceIte] at h ⊢
        intro L' hL'
        refine ⟨(h L' hL').1.mono_k_shortener hle, fun x hx => ?_⟩
        obtain ⟨k', hk', hsw⟩ := (h L' hL').2 x hx
        exact ⟨k', le_trans hk' hle, hsw⟩

lemma SWin.of_isSubDownset {L' L : Finset ℕ} {p : Phase} {k : ℕ}
    (h : SWin L p k) (hsub : IsSubDownset L' L) :
    SWin L' p k := by
  by_cases hL' : L' = ∅
  · subst hL'; exact SWin.empty p k
  · have hL : L ≠ ∅ := fun hemp => hL' (Finset.subset_empty.mp (hemp ▸ hsub.1))
    rw [SWin.eq_def] at h ⊢
    simp only [hL, hL', ↓reduceIte] at h ⊢
    cases p with
    | shortener => exact fun L'' h'' => h L'' (isSubDownset_trans h'' hsub)
    | prolonger => exact fun L'' h'' => h L'' (isSubDownset_trans h'' hsub)
    | openP b =>
      cases b with
      | zero => exact fun L'' h'' => h L'' (isSubDownset_trans h'' hsub)
      | succ b => exact fun L'' h'' => h L'' (isSubDownset_trans h'' hsub)

lemma SWin.to_shortener_of_openP_zero {L : Finset ℕ} {k : ℕ} (h : SWin L (.openP 0) k) :
    SWin L .shortener k := by
  by_cases hL : L = ∅
  · subst hL; exact SWin.empty .shortener k
  · rw [SWin.eq_def] at h
    simp only [hL, ↓reduceIte] at h
    exact h L (isSubDownset_refl L)

lemma SWin.to_shortener_of_prolonger {L : Finset ℕ} {k : ℕ} (h : SWin L .prolonger k) :
    SWin L .shortener k := by
  by_cases hL : L = ∅
  · subst hL; exact SWin.empty .shortener k
  · rw [SWin.eq_def] at h
    simp only [hL, ↓reduceIte] at h
    exact (h L (isSubDownset_refl L)).1

lemma SWin.to_prolonger_of_openP_one {L : Finset ℕ} {k : ℕ} (h : SWin L (.openP 1) k) :
    SWin L .prolonger k := by
  by_cases hL : L = ∅
  · subst hL; exact SWin.empty .prolonger k
  · rw [SWin.eq_def] at h
    simp only [hL, ↓reduceIte] at h
    refine SWin.prolonger (fun L' hL' => ⟨(h L' hL').1, fun x hx => ?_⟩)
    obtain ⟨k', hk', h0⟩ := (h L' hL').2 x hx
    exact ⟨k', hk', h0.to_shortener_of_openP_zero⟩

lemma SWin.openP_pred {L : Finset ℕ} {b k : ℕ} (h : SWin L (.openP (b + 1)) k) :
    SWin L (.openP b) k := by
  induction b generalizing L k with
  | zero =>
    by_cases hL : L = ∅
    · subst hL; exact SWin.empty (.openP 0) k
    · rw [SWin.eq_def] at h
      simp only [hL, ↓reduceIte] at h
      exact SWin.openP_zero (fun L' hL' => (h L' hL').1)
  | succ b ih =>
    by_cases hL : L = ∅
    · subst hL; exact SWin.empty (.openP (b + 1)) k
    · rw [SWin.eq_def] at h
      simp only [hL, ↓reduceIte] at h
      refine SWin.openP_succ (fun L' hL' => ⟨(h L' hL').1, fun x hx => ?_⟩)
      obtain ⟨k', hk', hnext⟩ := (h L' hL').2 x hx
      exact ⟨k', hk', ih hnext⟩

lemma SWin.openP_of_le {L : Finset ℕ} {b₁ b₂ k : ℕ} (hle : b₁ ≤ b₂)
    (h : SWin L (.openP b₂) k) : SWin L (.openP b₁) k := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ih h.openP_pred

lemma SWin.elim_prolonger {L : Finset ℕ} {k : ℕ} (h : SWin L .prolonger k)
    {x : ℕ} (hx : x ∈ L) :
    ∃ k', k' + 1 ≤ k ∧ SWin (afterMove L x) .shortener k' := by
  have hL : L ≠ ∅ := Finset.ne_empty_of_mem hx
  rw [SWin.eq_def] at h
  simp only [hL, ↓reduceIte] at h
  exact (h L (isSubDownset_refl L)).2 x hx

lemma SWin.elim_openP_succ {L : Finset ℕ} {b k : ℕ} (h : SWin L (.openP (b + 1)) k)
    {x : ℕ} (hx : x ∈ L) :
    ∃ k', k' + 1 ≤ k ∧ SWin (afterMove L x) (.openP b) k' := by
  have hL : L ≠ ∅ := Finset.ne_empty_of_mem hx
  rw [SWin.eq_def] at h
  simp only [hL, ↓reduceIte] at h
  exact (h L (isSubDownset_refl L)).2 x hx

lemma SWin.elim_shortener {L : Finset ℕ} {k : ℕ} (h : SWin L .shortener k)
    (hne : L.Nonempty) :
    ∃ x ∈ L, ∃ k', k' + 1 ≤ k ∧ SWin (afterMove L x) .prolonger k' := by
  have hL : L ≠ ∅ := hne.ne_empty
  rw [SWin.eq_def] at h
  simp only [hL, ↓reduceIte] at h
  rcases h L (isSubDownset_refl L) with hemp | ⟨⟨x, hx⟩, k', hk', hsw⟩
  · exact absurd hemp hL
  · exact ⟨x, hx, k', hk', hsw⟩

/-- Trivial upper bound: Shortener always guarantees at most `L.card` selections. -/
lemma SWin_card (L : Finset ℕ) (p : Phase) : SWin L p L.card := by
  suffices h : ∀ n : ℕ, ∀ L : Finset ℕ, L.card ≤ n →
      SWin L .shortener L.card ∧ SWin L .prolonger L.card ∧ ∀ b, SWin L (.openP b) L.card by
    have := h L.card L (le_refl _)
    cases p with
    | shortener => exact this.1
    | prolonger => exact this.2.1
    | openP b => exact this.2.2 b
  intro n
  induction n with
  | zero =>
    intro L hL
    have hemp : L = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hL)
    subst hemp
    exact ⟨SWin.empty _ _, SWin.empty _ _, fun b => SWin.empty _ _⟩
  | succ n ih =>
    intro L hL
    have hshort : SWin L .shortener L.card := by
      refine SWin.shortener (fun L' hL' => ?_)
      by_cases hne : L'.Nonempty
      · obtain ⟨x, hx⟩ := hne
        have hlt : (afterMove L' x).card < L'.card := card_afterMove_lt hx
        have hle' : L'.card ≤ L.card := Finset.card_le_card hL'.1
        have hsmall : (afterMove L' x).card ≤ n := by omega
        exact Or.inr ⟨x, hx, (afterMove L' x).card, by omega, (ih _ hsmall).2.1⟩
      · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hne)
    have hshort_sub : ∀ L', IsSubDownset L' L → SWin L' .shortener L.card :=
      fun L' hL' => hshort.of_isSubDownset hL'
    have hprol : SWin L .prolonger L.card := by
      refine SWin.prolonger (fun L' hL' => ⟨hshort_sub L' hL', fun x hx => ?_⟩)
      have hlt : (afterMove L' x).card < L'.card := card_afterMove_lt hx
      have hle' : L'.card ≤ L.card := Finset.card_le_card hL'.1
      have hsmall : (afterMove L' x).card ≤ n := by omega
      exact ⟨(afterMove L' x).card, by omega, (ih _ hsmall).1⟩
    have hopen : ∀ b, SWin L (.openP b) L.card := by
      intro b
      induction b with
      | zero => exact SWin.openP_zero hshort_sub
      | succ b _ =>
        refine SWin.openP_succ (fun L' hL' => ⟨hshort_sub L' hL', fun x hx => ?_⟩)
        have hlt : (afterMove L' x).card < L'.card := card_afterMove_lt hx
        have hle' : L'.card ≤ L.card := Finset.card_le_card hL'.1
        have hsmall : (afterMove L' x).card ≤ n := by omega
        exact ⟨(afterMove L' x).card, by omega, (ih _ hsmall).2.2 b⟩
    exact ⟨hshort, hprol, hopen⟩

/-- Exact minimax value of the robust game from `(L, p)`. -/
noncomputable def robustVal (L : Finset ℕ) (p : Phase) : ℕ :=
  sInf {k : ℕ | SWin L p k}

lemma SWin_robustVal (L : Finset ℕ) (p : Phase) : SWin L p (robustVal L p) :=
  Nat.sInf_mem (s := {k : ℕ | SWin L p k}) ⟨L.card, SWin_card L p⟩

lemma robustVal_le_of_SWin {L : Finset ℕ} {p : Phase} {k : ℕ} (h : SWin L p k) :
    robustVal L p ≤ k :=
  Nat.sInf_le h

lemma robustVal_le_card (L : Finset ℕ) (p : Phase) : robustVal L p ≤ L.card :=
  robustVal_le_of_SWin (SWin_card L p)

/-- `V b N` is the maximum robust game value over all divisibility downsets `D ⊆ {1, ..., N}`
with at most `b` opening Prolonger moves. -/
noncomputable def V (b N : ℕ) : ℕ :=
  open scoped Classical in
  ((Finset.Icc 1 N).powerset.filter (fun D => IsSubDownset D (Finset.Icc 1 N))).sup
    (fun D => robustVal D (.openP b))

lemma robustVal_le_V {b N : ℕ} {D : Finset ℕ} (hD : IsSubDownset D (Finset.Icc 1 N)) :
    robustVal D (.openP b) ≤ V b N := by
  classical
  unfold V
  exact Finset.le_sup (f := fun D => robustVal D (.openP b))
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hD.1, hD⟩)

lemma SWin_V {b N : ℕ} {D : Finset ℕ} (hD : IsSubDownset D (Finset.Icc 1 N)) :
    SWin D (.openP b) (V b N) :=
  (SWin_robustVal D (.openP b)).mono_k (robustVal_le_V hD)

lemma V_le_N (b N : ℕ) : V b N ≤ N := by
  classical
  unfold V
  apply Finset.sup_le
  intro D hD
  have hsub : D ⊆ Finset.Icc 1 N := Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1
  calc
    robustVal D (.openP b) ≤ D.card := robustVal_le_card D (.openP b)
    _ ≤ (Finset.Icc 1 N).card := Finset.card_le_card hsub
    _ = N := by simp

end PartsIDisproof
end

/-! ### Upstream module `Erdos872/Comparison.lean` -/

/-! The robust game bounds both ordinary move orders. -/

noncomputable section
namespace PartsIDisproof
lemma legalMoves_applyMove_eq_afterMove {n : ℕ} {p : Erdos872.GamePos n} {x : ℕ}
    (hx : x ∈ Erdos872.legalMoves p) :
    Erdos872.legalMoves (Erdos872.applyMove p x) = afterMove (Erdos872.legalMoves p) x := by
  ext y
  rw [Erdos872.mem_legalMoves, afterMove, Finset.mem_filter, Erdos872.mem_legalMoves]
  simp only [Erdos872.applyMove, Finset.mem_erase, Erdos872.IsPrimitive]
  have hx' := Erdos872.mem_legalMoves.mp hx
  have hxprim := hx'.2
  constructor
  · rintro ⟨⟨hyx, hypool⟩, hsub, hantichain⟩
    refine ⟨⟨hypool, ?_, ?_⟩, ?_, ?_⟩
    · intro a ha
      exact hsub (by
        rcases Finset.mem_insert.mp ha with rfl | hac
        · exact Finset.mem_insert_self a _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hac))
    · intro a ha b hb hab
      have ha' : a ∈ insert y (insert x p.claimed) := by
        rcases Finset.mem_insert.mp ha with rfl | hac
        · exact Finset.mem_insert_self a _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hac)
      have hb' : b ∈ insert y (insert x p.claimed) := by
        rcases Finset.mem_insert.mp hb with rfl | hbc
        · exact Finset.mem_insert_self b _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hbc)
      exact hantichain a ha' b hb' hab
    · exact hantichain y (Finset.mem_insert_self y _) x
        (Finset.mem_insert_of_mem (Finset.mem_insert_self x _)) hyx
    · exact hantichain x (Finset.mem_insert_of_mem (Finset.mem_insert_self x _)) y
        (Finset.mem_insert_self y _) (Ne.symm hyx)
  · rintro ⟨⟨hypool, hysub, hyanti⟩, hnyx, hnxy⟩
    have hyx : y ≠ x := fun h => hnyx (h ▸ dvd_refl x)
    refine ⟨⟨hyx, hypool⟩, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · exact hysub (Finset.mem_insert_self a _)
      · exact hxprim.1 ha'
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact absurd rfl hab
        · rcases Finset.mem_insert.mp hb' with rfl | hbc
          · exact hnyx
          · exact hyanti a (Finset.mem_insert_self a _) b (Finset.mem_insert_of_mem hbc) hab
      · rcases Finset.mem_insert.mp hb with rfl | hb'
        · rcases Finset.mem_insert.mp ha' with rfl | hac
          · exact hnxy
          · exact hyanti a (Finset.mem_insert_of_mem hac) b (Finset.mem_insert_self b _) hab
        · exact hxprim.2 a ha' b hb' hab

lemma gameValueAux_le_of_SWin {n : ℕ} (fuel : ℕ) (turn : Bool) (p : Erdos872.GamePos n) (k : ℕ)
    (hdisj : Disjoint p.claimed p.pool)
    (hwin : SWin (Erdos872.legalMoves p) (if turn then .prolonger else .shortener) k) :
    Erdos872.gameValueAux fuel turn p ≤ p.claimed.card + k := by
  induction fuel generalizing turn p k with
  | zero =>
    simp only [Erdos872.gameValueAux]
    omega
  | succ fuel ih =>
    simp only [Erdos872.gameValueAux]
    split_ifs with hne hturn
    · subst hturn
      simp only [↓reduceIte] at hwin
      apply Finset.max'_le
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
      obtain ⟨k', hk', hnext⟩ := hwin.elim_prolonger hx
      have hxpool : x ∈ p.pool := (Erdos872.mem_legalMoves.mp hx).1
      have hxnotc : x ∉ p.claimed := Finset.disjoint_right.mp hdisj hxpool
      have hdisj' : Disjoint (Erdos872.applyMove p x).claimed (Erdos872.applyMove p x).pool := by
        simp only [Erdos872.applyMove, Finset.disjoint_left, Finset.mem_insert, Finset.mem_erase]
        rintro a (rfl | ha) ⟨hne', hap⟩
        · exact hne' rfl
        · exact Finset.disjoint_left.mp hdisj ha hap
      have hrec := ih false (Erdos872.applyMove p x) k' hdisj'
        (by simpa [legalMoves_applyMove_eq_afterMove hx] using hnext)
      have hcard : (Erdos872.applyMove p x).claimed.card = p.claimed.card + 1 := by
        simp [Erdos872.applyMove, Finset.card_insert_of_notMem hxnotc]
      simp only [Bool.not_true]
      omega
    · have hfalse : turn = false := Bool.eq_false_iff.mpr hturn
      subst hfalse
      simp only [Bool.false_eq_true, ↓reduceIte] at hwin
      obtain ⟨x, hx, k', hk', hnext⟩ := hwin.elim_shortener hne
      have hmem : Erdos872.gameValueAux fuel true (Erdos872.applyMove p x) ∈
          (Erdos872.legalMoves p).image
            (fun y => Erdos872.gameValueAux fuel (!false) (Erdos872.applyMove p y)) :=
        Finset.mem_image.mpr ⟨x, hx, rfl⟩
      have hmin := Finset.min'_le _ _ hmem
      have hxpool : x ∈ p.pool := (Erdos872.mem_legalMoves.mp hx).1
      have hxnotc : x ∉ p.claimed := Finset.disjoint_right.mp hdisj hxpool
      have hdisj' : Disjoint (Erdos872.applyMove p x).claimed (Erdos872.applyMove p x).pool := by
        simp only [Erdos872.applyMove, Finset.disjoint_left, Finset.mem_insert, Finset.mem_erase]
        rintro a (rfl | ha) ⟨hne', hap⟩
        · exact hne' rfl
        · exact Finset.disjoint_left.mp hdisj ha hap
      have hrec := ih true (Erdos872.applyMove p x) k' hdisj'
        (by simpa [legalMoves_applyMove_eq_afterMove hx] using hnext)
      have hcard : (Erdos872.applyMove p x).claimed.card = p.claimed.card + 1 := by
        simp [Erdos872.applyMove, Finset.card_insert_of_notMem hxnotc]
      omega
    · omega

/-- The original Erdős 872 game value `Erdos872.L n` is dominated by `V 1 n`. -/
lemma erdos872_L_le_V_one (n : ℕ) : Erdos872.L n ≤ V 1 n := by
  have hwin : SWin (Finset.Icc 1 n) (.openP 1) (V 1 n) := SWin_V (isSubDownset_refl _)
  by_cases hn : n < 2
  · have hemp : (Erdos872.startPos n).pool = ∅ := by
      simp [Erdos872.startPos]
      omega
    have hL0 : Erdos872.L n = 0 := by
      unfold Erdos872.L Erdos872.gameLength
      rw [hemp, Finset.card_empty]
      simp [Erdos872.gameValueAux, Erdos872.startPos]
    omega
  · push Not at hn
    have hcard_pos : 0 < (Erdos872.startPos n).pool.card := by
      simp only [Erdos872.startPos, Nat.card_Icc]
      omega
    obtain ⟨fuel, hfuel⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hcard_pos)
    unfold Erdos872.L Erdos872.gameLength
    rw [hfuel]
    simp only [Erdos872.gameValueAux]
    split_ifs with hne
    · apply Finset.max'_le
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
      have hxpool : x ∈ Finset.Icc 2 n := (Erdos872.mem_legalMoves.mp hx).1
      have hxIcc : x ∈ Finset.Icc 1 n := by
        rw [Finset.mem_Icc] at hxpool ⊢
        omega
      obtain ⟨k', hk', hnext0⟩ := hwin.elim_openP_succ hxIcc
      have hnext : SWin (afterMove (Finset.Icc 1 n) x) .shortener k' :=
        hnext0.to_shortener_of_openP_zero
      have hlm_eq : Erdos872.legalMoves (Erdos872.applyMove (Erdos872.startPos n) x) =
          afterMove (Finset.Icc 1 n) x := by
        ext y
        rw [Erdos872.mem_legalMoves, afterMove, Finset.mem_filter]
        simp only [Erdos872.applyMove, Erdos872.startPos, Finset.mem_erase, Finset.mem_Icc,
          Erdos872.IsPrimitive]
        have hx2 : 2 ≤ x ∧ x ≤ n := Finset.mem_Icc.mp hxpool
        constructor
        · rintro ⟨⟨hyx, hy2, hyn⟩, _, hanti⟩
          refine ⟨⟨by omega, hyn⟩, ?_, ?_⟩
          · exact hanti y (Finset.mem_insert_self y _) x
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self x)) hyx
          · exact hanti x (Finset.mem_insert_of_mem (Finset.mem_singleton_self x)) y
              (Finset.mem_insert_self y _) (Ne.symm hyx)
        · rintro ⟨⟨hy1, hyn⟩, hnyx, hnxy⟩
          have hy2 : 2 ≤ y := by
            by_contra hy1'
            have : y = 1 := by omega
            subst this
            exact hnyx (one_dvd x)
          have hyx : y ≠ x := fun h => hnyx (h ▸ dvd_refl x)
          refine ⟨⟨hyx, hy2, hyn⟩, ?_, ?_⟩
          · intro a ha
            rcases Finset.mem_insert.mp ha with rfl | hax
            · exact Finset.mem_Icc.mpr ⟨hy2, hyn⟩
            · rw [Finset.mem_singleton.mp hax]
              exact Finset.mem_Icc.mpr hx2
          · intro a ha b hb hab
            rcases Finset.mem_insert.mp ha with rfl | hax
            · rcases Finset.mem_insert.mp hb with rfl | hbx
              · exact absurd rfl hab
              · rw [Finset.mem_singleton.mp hbx]
                exact hnyx
            · have hax' := Finset.mem_singleton.mp hax
              subst hax'
              rcases Finset.mem_insert.mp hb with rfl | hbx
              · exact hnxy
              · have hbx' := Finset.mem_singleton.mp hbx
                subst hbx'
                exact absurd rfl hab
      have hdisj : Disjoint (Erdos872.applyMove (Erdos872.startPos n) x).claimed
          (Erdos872.applyMove (Erdos872.startPos n) x).pool := by
        simp [Erdos872.applyMove, Erdos872.startPos]
      have hrec := gameValueAux_le_of_SWin fuel false
        (Erdos872.applyMove (Erdos872.startPos n) x) k' hdisj
        (by simpa [hlm_eq] using hnext)
      have hcard1 : (Erdos872.applyMove (Erdos872.startPos n) x).claimed.card = 1 := by
        simp [Erdos872.applyMove, Erdos872.startPos]
      simp only [Bool.not_true]
      omega
    · simp [Erdos872.startPos]

end PartsIDisproof
end

namespace OrderAudit
open Erdos872 Erdos872.PartsIDisproof

/-- A first Shortener choice plus the following ordinary Prolonger choice
fit in two hypothetical opening selections of the robust Prolonger. -/
theorem shortFirst_le_V_two (n : ℕ) : shortFirst n ≤ V 2 n := by
  classical
  let p := startPos n
  suffices fuel_bound : ∀ fuel : ℕ, gameValueAux fuel false p ≤ V 2 n by
    exact fuel_bound _
  intro fuel
  cases fuel with
  | zero => simp [gameValueAux, p, startPos]
  | succ f =>
    by_cases hl : (legalMoves p).Nonempty
    · obtain ⟨x, hx⟩ := hl
      have hx2 := Finset.mem_Icc.mp (legal_start n ▸ hx)
      have hwin := SWin_V (b := 2) (isSubDownset_refl (Finset.Icc 1 n))
      obtain ⟨k, hk, hnext⟩ := hwin.elim_openP_succ
        (x := x) (Finset.mem_Icc.mpr ⟨by omega, hx2.2⟩)
      have he : legalMoves (applyMove p x) = afterMove (Finset.Icc 1 n) x := by
        rw [legalMoves_applyMove_eq_afterMove hx, show legalMoves p = Finset.Icc 2 n from legal_start n]
        ext y
        simp only [afterMove, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hy, hy'⟩, ha, hb⟩
          exact ⟨⟨by omega, hy'⟩, ha, hb⟩
        · rintro ⟨⟨hy, hy'⟩, ha, hb⟩
          have hn : y ≠ 1 := by rintro rfl; exact ha (one_dvd _)
          exact ⟨⟨by omega, hy'⟩, ha, hb⟩
      have hd : Disjoint (applyMove p x).claimed (applyMove p x).pool := by simp [p, applyMove, startPos]
      have hrec := gameValueAux_le_of_SWin f true (applyMove p x) k hd
        (by simpa [he] using hnext.to_prolonger_of_openP_one)
      have hc : (applyMove p x).claimed.card = 1 := by simp [p, applyMove, startPos]
      have hv : gameValueAux f true (applyMove p x) ≤ V 2 n := by omega
      let fallback := fun y => gameValueAux f true (applyMove p y)
      have hmin := Finset.min'_le ((legalMoves p).image fallback) (fallback x) (Finset.mem_image_of_mem _ hx)
      simpa [gameValueAux, show (legalMoves p).Nonempty from ⟨x,hx⟩, fallback] using (hmin.trans hv)
    · simp only [gameValueAux, dite_eq_right hl]
      exact Nat.zero_le _

end OrderAudit

/-! ### Upstream module `Erdos872/Targets.lean` -/

/-! Strategy certificates for the imported official minimax definitions. -/

/-! The nested selector on the actual `Erdos872.gameValueAux` game tree. -/

/-! ### Upstream module `Erdos872/Divisors.lean` -/

/-! A closed-form sum over the actual divisors of upper-half targets. -/

/-! Starting the target strategy after an arbitrary first attack.
Remove an opening prime from each smaller target and refill it with a
prime or twice a prime, counting the multiplicity of the refilled target. -/

/-! ### Upstream module `Erdos872/Primes.lean` -/

/-! Finite Euler product and a reciprocal-prime estimate, adapted from Mira Leung. -/

/-! ### Upstream module `Erdos872/Lower.lean` -/

/-! The Prolonger-first minimax value dominates the upper-half divisor sum.
Both starters beat every fixed multiple of `n (log log n)^k / log n`.
The prime incidence argument uses Chebyshev's bounds, not an assumed PNT. -/

/-! ### Upstream module `Erdos872/PrimeMoment.lean` -/

/-! The exact divisibility moment of the count of distinct primes in a finite band. -/

noncomputable section
namespace OrderAudit.Elementary
open _root_.Finset _root_.Real

def scale (n : ℕ) : ℝ := 1 + log n

lemma scale_one (n : ℕ) : 1 ≤ scale n := by
  cases n with
  | zero => simp [scale]
  | succ n =>
    exact le_add_of_nonneg_right (log_nonneg (by exact_mod_cast Nat.succ_pos n))

lemma scale_pos (n : ℕ) : 0 < scale n := zero_lt_one.trans_le (scale_one n)

lemma scale_mono {m n : ℕ} (hm : 1 ≤ m) (h : m ≤ n) : scale m ≤ scale n :=
  add_le_add_right (log_le_log (by positivity) (by exact_mod_cast h)) _

def band (X A : ℕ) := (Ioc A X).filter Nat.Prime

def factors (P : Finset ℕ) (n : ℕ) := P.filter (· ∣ n)

def rank (P : Finset ℕ) (n : ℕ) : ℝ := (13/10 : ℝ) ^ (factors P n).card

lemma rank_nonneg (P : Finset ℕ) (n : ℕ) : 0 ≤ rank P n := by
  unfold rank
  positivity

private lemma rank_multiples {p : ℕ} (hp : p.Prime) (P : Finset ℕ) (hout : p ∉ P)
    (hP : ∀ q ∈ P, q.Prime) (X : ℕ) :
    ∑ n ∈ Icc 1 X with p ∣ n, rank P n = ∑ n ∈ Icc 1 (X/p), rank P n := by
  refine sum_bij' (fun n _ => n / p) (fun m _ => p * m) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn, hd⟩ := mem_filter.mp hn
    obtain ⟨hn1, hnX⟩ := mem_Icc.mp hn
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hd) hp.pos, Nat.div_le_div_right hnX⟩
  · intro m hm
    obtain ⟨hm1, hmX⟩ := mem_Icc.mp hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp.pos hm1,
      by simpa only [mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hmX⟩, dvd_mul_right p m⟩
  · intro n hn
    exact Nat.mul_div_cancel' (mem_filter.mp hn).2
  · intro m _
    simp [Nat.mul_div_cancel_left _ hp.pos]
  · intro n hn
    have hd := Nat.mul_div_cancel' (mem_filter.mp hn).2
    have he : factors P n = factors P (n/p) := by
      apply filter_congr
      intro q hq
      have hc := (Nat.coprime_primes (hP q hq) hp).2 (ne_of_mem_of_not_mem hq hout)
      simpa only [hd] using (hc.dvd_mul_left (n := n / p))
    rw [rank, rank, he]

lemma rank_moment (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (X : ℕ) :
    ∑ n ∈ Icc 1 X, rank P n ≤ X * exp ((3/10 : ℝ) * ∑ p ∈ P, (1:ℝ)/p) := by
  induction P using Finset.induction_on generalizing X with
  | empty => simp [rank, factors]
  | @insert p P hp ih =>
    have hp' := hP p (mem_insert_self _ _)
    have hP' : ∀ q ∈ P, q.Prime := fun q hq => hP q (mem_insert_of_mem hq)
    let B := exp ((3/10 : ℝ) * ∑ q ∈ P, (1:ℝ)/q)
    have hB : 0 ≤ B := (exp_pos _).le
    have he (n : ℕ) : rank (insert p P) n = rank P n +
        (3/10 : ℝ) * (if p ∣ n then rank P n else 0) := by
      by_cases hd : p ∣ n
      · simp only [rank, factors, filter_insert, hd, ↓reduceIte,
          card_insert_of_notMem (show p ∉ P.filter (· ∣ n) by simp [hp]), pow_succ]
        ring
      · simp [rank, factors, filter_insert, hd]
    simp_rw [he]
    rw [sum_add_distrib, ← mul_sum, ← sum_filter, rank_multiples hp' P hp hP',
      sum_insert hp, mul_add, exp_add]
    calc
      _ ≤ (X : ℝ) * B + 3/10 * ((X : ℝ) / p * B) :=
        add_le_add (ih hP' X) (mul_le_mul_of_nonneg_left
          ((ih hP' (X / p)).trans (mul_le_mul_of_nonneg_right Nat.cast_div_le hB)) (by norm_num))
      _ = (X : ℝ) * ((3/10 * (1/p : ℝ) + 1) * B) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (add_one_le_exp _) hB) (by positivity)

def delta : ℝ := 3/125

lemma delta_pos : 0 < delta := by norm_num [delta]

lemma rank_or_loss {R u : ℝ} (hR : 1 ≤ R) (hu : 0 ≤ u) (k : ℕ)
    (h : R ≤ u * 2 ^ k) :
    R ^ delta ≤ u + (13 / 10 : ℝ) ^ k / R ^ (3 / 10 : ℝ) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  by_cases hl : R ^ delta ≤ u
  · exact hl.trans (le_add_of_nonneg_right (by positivity))
  apply le_add_of_nonneg_of_le hu
  apply (le_div_iff₀ (by positivity : 0 < R ^ (3/10 : ℝ))).mpr
  apply le_of_not_gt
  intro hlt
  have hp : 2 ^ k ≤ ((13 / 10 : ℝ) ^ k) ^ 3 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hq := hp.trans (pow_le_pow_left₀ (by positivity) hlt.le 3)
  have hs : u * 2 ^ k < R ^ delta * (R ^ delta * R ^ (3 / 10 : ℝ)) ^ 3 :=
    mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (not_le.mp hl) hq (by positivity) (by positivity)
  rw [← rpow_add hR0, ← rpow_mul_natCast hR0.le, ← rpow_add hR0] at hs
  have hr := rpow_le_rpow_of_exponent_le hR
    (show delta + (delta + 3/10) * (↑(3:ℕ) : ℝ) ≤ 1 by norm_num [delta])
  rw [rpow_one] at hr
  exact (h.trans_lt hs).not_ge hr

end OrderAudit.Elementary
end

/-! From a uniform tail to a `6/5` moment by dyadic summation and Bernoulli's inequality. -/

noncomputable section

namespace OrderAudit.Elementary

open _root_.Finset _root_.Real

private lemma dyadic_layer (y : ℝ) (K : ℕ) :
    min y ((2 : ℝ) ^ K) ≤
      1 + ∑ j ∈ range K, if (2 : ℝ) ^ j ≤ y then (2 : ℝ) ^ j else 0 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ← add_assoc]
    by_cases h : (2 : ℝ) ^ K ≤ y
    · rw [ite_eq_left h]
      rw [min_eq_right h] at ih
      have ht := min_le_right y ((2 : ℝ) ^ (K + 1))
      rw [pow_succ]
      rw [pow_succ] at ht
      linarith
    · rw [ite_eq_right h, add_zero]
      rw [min_eq_left (le_of_not_ge h)] at ih
      exact (min_le_left _ _).trans ih

private lemma half_moment {δ C : ℝ} (hd : 0 < δ) (hC : 0 ≤ C)
    (s : Finset ℕ) (w x : ℕ → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 1 ≤ x i)
    (hmass : (∑ i ∈ s, w i) ≤ M)
    (htail : ∀ t : ℝ, 1 ≤ t →
      (∑ i ∈ s with t ≤ x i, w i) * t ^ δ ≤ C * M) :
    (∑ i ∈ s, w i * x i ^ (δ / 2)) ≤ (1 + 2 * C) * M := by
  let b := δ / 2
  let y := fun i => x i ^ b
  have hb : 0 < b := by dsimp [b]; positivity
  have hy (i : ℕ) (hi : i ∈ s) : 0 ≤ y i :=
    rpow_nonneg (zero_le_one.trans (hx i hi)) _
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (∑ i ∈ s, y i) (by norm_num : (1 : ℝ) < 2)
  have hbound (i : ℕ) (hi : i ∈ s) : y i ≤ (2 : ℝ) ^ K :=
    (single_le_sum (f := y) (fun j hj => hy j hj) hi).trans hK.le
  have hdy (j : ℕ) :
      (∑ i ∈ s, w i * (if (2 : ℝ) ^ j ≤ y i then (2 : ℝ) ^ j else 0)) ≤
        C * M * (1 / (2 : ℝ)) ^ j := by
    let t := ((2 : ℝ) ^ j) ^ b⁻¹
    have ht : 1 ≤ t := one_le_rpow (one_le_pow₀ (by norm_num)) (inv_nonneg.mpr hb.le)
    have ht0 := zero_le_one.trans ht
    have htb : t ^ b = (2 : ℝ) ^ j := by
      dsimp [t]
      rw [← rpow_mul (by positivity), inv_mul_cancel₀ hb.ne', rpow_one]
    have htd : t ^ δ = ((2 : ℝ) ^ j) ^ 2 := by
      rw [← htb, ← rpow_mul_natCast ht0]
      congr 1
      dsimp [b]
      ring
    have hf : s.filter (fun i => (2 : ℝ) ^ j ≤ y i) =
        s.filter (fun i => t ≤ x i) := by
      ext i
      simp only [mem_filter]
      apply and_congr_right
      intro hi
      rw [← htb]
      exact rpow_le_rpow_iff ht0 (zero_le_one.trans (hx i hi)) hb
    calc
      _ = (∑ i ∈ s with (2 : ℝ) ^ j ≤ y i, w i) * (2 : ℝ) ^ j := by
        rw [sum_filter, sum_mul]
        apply sum_congr rfl
        intro i hi
        split_ifs <;> simp
      _ = (∑ i ∈ s with t ≤ x i, w i) * (2 : ℝ) ^ j := by rw [hf]
      _ ≤ _ := by
        rw [div_pow, one_pow, one_div, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_assoc, ← pow_two,
          ← htd]
        exact htail t ht
  calc
    (∑ i ∈ s, w i * x i ^ (δ / 2)) ≤
        ∑ i ∈ s, w i * (1 + ∑ j ∈ range K, if (2 : ℝ) ^ j ≤ y i then (2 : ℝ) ^ j else 0) := by
      apply sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (hw i hi)
      simpa only [min_eq_left (hbound i hi)] using dyadic_layer (y i) K
    _ = (∑ i ∈ s, w i) +
        ∑ j ∈ range K, ∑ i ∈ s, w i * (if (2 : ℝ) ^ j ≤ y i then (2 : ℝ) ^ j else 0) := by
      simp only [mul_add, mul_one, mul_sum, sum_add_distrib]
      rw [sum_comm]
    _ ≤ M + ∑ j ∈ range K, C * M * (1 / (2 : ℝ)) ^ j :=
      add_le_add hmass (sum_le_sum fun j _ => hdy j)
    _ ≤ _ := by
      rw [← mul_sum]
      linarith [mul_le_mul_of_nonneg_left (sum_geometric_two_le K) (mul_nonneg hC hM)]

theorem small_moment {c : ℝ} (hc : c ≤ 1 / 2500)
    (s : Finset ℕ) (w x : ℕ → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 1 ≤ x i)
    (hmass : (∑ i ∈ s, w i) ≤ M)
    (htail : ∀ t : ℝ, 1 ≤ t → (∑ i ∈ s with t ≤ x i, w i) * t ^ delta ≤ 94 * M) :
    (∑ i ∈ s, w i * x i ^ c) ≤ (6 / 5 : ℝ) * M := by
  have hbnd := half_moment delta_pos (by norm_num : (0 : ℝ) ≤ 94) s w x M hM hw hx hmass htail
  have hpoint (i : ℕ) (hi : i ∈ s) :
      x i ^ c ≤ 29/25 + x i ^ (delta/2) / 5000 := by
    have hi0 := zero_le_one.trans (hx i hi)
    have hz : (0:ℝ) ≤ x i ^ c := rpow_nonneg hi0 _
    have hbern := one_add_mul_sub_le_pow (by linarith : (-1 : ℝ) ≤ x i ^ c / (6/5)) 30
    rw [div_pow, ← rpow_mul_natCast hi0] at hbern
    have hp := rpow_le_rpow_of_exponent_le (hx i hi)
      (show c * ((30:ℕ):ℝ) ≤ delta/2 by norm_num [delta]; linarith)
    norm_num at hbern hp
    linarith [rpow_nonneg hi0 (delta/2)]
  calc
    _ ≤ ∑ i ∈ s, w i * (29/25 + x i ^ (delta/2) / 5000) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hpoint i hi) (hw i hi)
    _ = (∑ i ∈ s, w i) * (29/25) + (∑ i ∈ s, w i * x i ^ (delta/2)) / 5000 := by
      simp only [mul_add, mul_div_assoc, sum_add_distrib, sum_div, sum_mul]
    _ ≤ _ := by linarith

end OrderAudit.Elementary
end

/-! ### Upstream module `Erdos872/Potential.lean` -/

/-! A weighted version of the root sweep of Formal Conjectures PR 8872. -/

noncomputable section
namespace PartsIDisproof
open _root_.Filter _root_.Finset

/-- Sum over `Act` after updating the budget of a single active cone `r₀ ∈ Act`. -/
lemma sum_update_of_mem {Act : Finset ℕ} {lbud : ℕ → ℕ} {r₀ k' : ℕ} (hr₀ : r₀ ∈ Act) :
    ∑ r ∈ Act, Function.update lbud r₀ k' r + lbud r₀ = ∑ r ∈ Act, lbud r + k' := by
  have h1 := Finset.add_sum_erase Act (Function.update lbud r₀ k') hr₀
  have h2 := Finset.add_sum_erase Act lbud hr₀
  have heq : ∑ r ∈ Act.erase r₀, Function.update lbud r₀ k' r = ∑ r ∈ Act.erase r₀, lbud r :=
    Finset.sum_congr rfl (fun r hr => Function.update_of_ne (Finset.ne_of_mem_erase hr) k' lbud)
  rw [Function.update_self] at h1
  omega

/-- Sum over `insert r₀ Act` after adding a newly activated cone `r₀ ∉ Act`. -/
lemma sum_insert_update_of_notMem {Act : Finset ℕ} {lbud : ℕ → ℕ} {r₀ k' : ℕ} (hr₀ : r₀ ∉ Act) :
    ∑ r ∈ insert r₀ Act, Function.update lbud r₀ k' r = k' + ∑ r ∈ Act, lbud r := by
  rw [Finset.sum_insert hr₀, Function.update_self]
  congr 1
  exact Finset.sum_congr rfl (fun r hr => Function.update_of_ne (by rintro rfl; exact hr₀ hr) k' lbud)

/-- Helper: `Nat.floor` monotonicity with exact `+ 1` step. -/
lemma floor_add_one_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x + 1 ≤ y) :
    Nat.floor x + 1 ≤ Nat.floor y := by
  rw [← Nat.floor_add_one hx]
  exact Nat.floor_mono hxy

/-- Post-opening invariant linking `L`, active cones `Act`, and unprocessed cones `U`. -/
structure PostInv (N b : ℕ) (R : Finset ℕ) (L Act U : Finset ℕ) (lbud : ℕ → ℕ) : Prop where
  hL_sub : L ⊆ Finset.Icc 1 N
  hAct_sub : Act ⊆ R
  hU_sub : U ⊆ R
  hdisj : Disjoint Act U
  hact : ∀ r ∈ Act, SWin (proj r L) .prolonger (lbud r)
  hU_down : ∀ r ∈ U, IsSubDownset (proj r L) (Finset.Icc 1 (N / r))
  hU_dead : ∀ r ∈ U, r ∉ L → proj r L = ∅
  hcleared : ∀ r ∈ R, r ∉ Act → r ∉ U → proj r L = ∅

/-- Opening-phase invariant with `rem` opening selections remaining (`rem ≤ b`). -/
structure OpenInv (N b rem : ℕ) (R : Finset ℕ) (L Act U : Finset ℕ) (lbud : ℕ → ℕ) : Prop where
  hL_sub : L ⊆ Finset.Icc 1 N
  hAct_sub : Act ⊆ R
  hU_sub : U ⊆ R
  hdisj : Disjoint Act U
  hact : ∀ r ∈ Act, SWin (proj r L) (.openP (rem + 1)) (lbud r)
  hU_down : ∀ r ∈ U, IsSubDownset (proj r L) (Finset.Icc 1 (N / r))
  hU_dead : ∀ r ∈ U, r ∉ L → proj r L = ∅
  hcleared : ∀ r ∈ R, r ∉ Act → r ∉ U → proj r L = ∅

lemma OpenInv.toPostInv {N b rem : ℕ} {R L Act U : Finset ℕ} {lbud : ℕ → ℕ}
    (inv : OpenInv N b rem R L Act U lbud) :
    PostInv N b R L Act U lbud where
  hL_sub := inv.hL_sub
  hAct_sub := inv.hAct_sub
  hU_sub := inv.hU_sub
  hdisj := inv.hdisj
  hact := fun r hr => ((inv.hact r hr).openP_of_le (by omega)).to_prolonger_of_openP_one
  hU_down := inv.hU_down
  hU_dead := inv.hU_dead
  hcleared := inv.hcleared

lemma OpenInv.of_isSubDownset {N b rem : ℕ} {R : Finset ℕ}
    (hRpos : ∀ r ∈ R, 1 ≤ r) {L' L Act U : Finset ℕ} {lbud : ℕ → ℕ}
    (inv : OpenInv N b rem R L Act U lbud) (hsub : IsSubDownset L' L) :
    OpenInv N b rem R L' Act U lbud where
  hL_sub := Subset.trans hsub.1 inv.hL_sub
  hAct_sub := inv.hAct_sub
  hU_sub := inv.hU_sub
  hdisj := inv.hdisj
  hact := fun r hr => (inv.hact r hr).of_isSubDownset
    (proj_isSubDownset (hRpos r (inv.hAct_sub hr)) hsub)
  hU_down := fun r hr => isSubDownset_trans
    (proj_isSubDownset (hRpos r (inv.hU_sub hr)) hsub) (inv.hU_down r hr)
  hU_dead := fun r hr => root_dead_of_isSubDownset (hRpos r (inv.hU_sub hr)) hsub (inv.hU_dead r hr)
  hcleared := fun r hr hna hnu =>
    Finset.subset_empty.mp ((inv.hcleared r hr hna hnu) ▸ proj_mono hsub.1)

end PartsIDisproof
end

noncomputable section
namespace OrderAudit.Weighted
variable {N : ℕ} {M : ℝ} {W : ℕ → ℕ} {G : ℕ → Finset ℕ} {J : ℕ → ℕ}

/-- Maximum cone weight `W r` over `U`. -/
def maxW (W : ℕ → ℕ) (U : Finset ℕ) : ℕ :=
  U.sup (fun r => W r)

lemma div_le_maxW {U : Finset ℕ} {r : ℕ} (hr : r ∈ U) : W r ≤ maxW W U :=
  Finset.le_sup (f := fun r => W r) hr

/-- Potential at a free Shortener turn (no pending active-cone immediate response). -/
noncomputable def potShort (W : ℕ → ℕ) (E : Finset ℕ) (M : ℝ)
    (L Act U : Finset ℕ) (lbud : ℕ → ℕ) : ℝ :=
  ((L ∩ E).card : ℝ) + (U.card : ℝ) + ((∑ r ∈ Act, lbud r : ℕ) : ℝ) +
    (M / 2) * ((∑ r ∈ U, W r : ℕ) : ℝ)

/-- Potential at a regular Prolonger turn. -/
noncomputable def potProl (W : ℕ → ℕ) (E : Finset ℕ) (M : ℝ)
    (L Act U : Finset ℕ) (lbud : ℕ → ℕ) : ℝ :=
  ((L ∩ E).card : ℝ) + (U.card : ℝ) + ((∑ r ∈ Act, lbud r : ℕ) : ℝ) +
    (M / 2) * (((∑ r ∈ U, W r : ℕ) : ℝ) + (maxW W U : ℝ))

/-- Potential during Prolonger's opening phase with `rem` opening selections left. -/
noncomputable def potOpen (W : ℕ → ℕ) (R E : Finset ℕ) (M : ℝ)
    (L Act U : Finset ℕ) (lbud : ℕ → ℕ) (rem : ℕ) : ℝ :=
  ((L ∩ E).card : ℝ) + (U.card : ℝ) + ((∑ r ∈ Act, lbud r : ℕ) : ℝ) +
    (M / 2) * (((∑ r ∈ U, W r : ℕ) : ℝ) + (rem : ℝ) * (maxW W R : ℝ))

lemma potShort_nonneg (hM : 0 ≤ M) (E L Act U : Finset ℕ) (lbud : ℕ → ℕ) :
    0 ≤ potShort W E M L Act U lbud := by
  unfold potShort
  positivity

lemma potProl_nonneg (hM : 0 ≤ M) (E L Act U : Finset ℕ) (lbud : ℕ → ℕ) :
    0 ≤ potProl W E M L Act U lbud := by
  unfold potProl
  positivity

lemma potOpen_nonneg (hM : 0 ≤ M) (R E L Act U : Finset ℕ) (lbud : ℕ → ℕ) (rem : ℕ) :
    0 ≤ potOpen W R E M L Act U lbud rem := by
  unfold potOpen
  positivity

lemma potShort_le_potProl (hM : 0 ≤ M) (E L Act U : Finset ℕ) (lbud : ℕ → ℕ) :
    potShort W E M L Act U lbud ≤ potProl W E M L Act U lbud := by
  unfold potShort potProl
  have h : 0 ≤ (M / 2) * (maxW W U : ℝ) := by positivity
  linarith

lemma potProl_mono_L (_ : 0 ≤ M) {E L' L Act U : Finset ℕ} {lbud : ℕ → ℕ} (hsub : L' ⊆ L) :
    potProl W E M L' Act U lbud ≤ potProl W E M L Act U lbud := by
  unfold potProl
  have hc : (L' ∩ E).card ≤ (L ∩ E).card :=
    Finset.card_le_card (Finset.inter_subset_inter_right hsub)
  have hcR : ((L' ∩ E).card : ℝ) ≤ ((L ∩ E).card : ℝ) := Nat.cast_le.mpr hc
  linarith

end OrderAudit.Weighted
end

/-! ### Upstream module `Erdos872/Local.lean` -/

/-! The local response after the opening: simultaneous induction over the live set. -/

noncomputable section
namespace OrderAudit.Weighted
open Erdos872 Erdos872.PartsIDisproof _root_.Filter _root_.Finset
variable {N : ℕ} {M : ℝ} {W : ℕ → ℕ} {G : ℕ → Finset ℕ} {J : ℕ → ℕ}

/-- Post-opening invariant linking `L`, active cones `Act`, and unprocessed cones `U`. -/
structure LocalInv (G : ℕ → Finset ℕ) (N b : ℕ) (R : Finset ℕ) (L Act U : Finset ℕ) (lbud : ℕ → ℕ) : Prop where
  hL_sub : L ⊆ Finset.Icc 1 N
  hAct_sub : Act ⊆ R
  hU_sub : U ⊆ R
  hdisj : Disjoint Act U
  hact : ∀ r ∈ Act, SWin (proj r L) .prolonger (lbud r)
  hU_down : ∀ r ∈ U, IsSubDownset (proj r L) (G r)
  hU_dead : ∀ r ∈ U, r ∉ L → proj r L = ∅
  hcleared : ∀ r ∈ R, r ∉ Act → r ∉ U → proj r L = ∅

lemma LocalInv.of_isSubDownset {N b : ℕ} {R : Finset ℕ}
    (hRpos : ∀ r ∈ R, 1 ≤ r) {L' L Act U : Finset ℕ} {lbud : ℕ → ℕ}
    (inv : LocalInv G N b R L Act U lbud) (hsub : IsSubDownset L' L) :
    LocalInv G N b R L' Act U lbud where
  hL_sub := Subset.trans hsub.1 inv.hL_sub
  hAct_sub := inv.hAct_sub
  hU_sub := inv.hU_sub
  hdisj := inv.hdisj
  hact := fun r hr => (inv.hact r hr).of_isSubDownset
    (proj_isSubDownset (hRpos r (inv.hAct_sub hr)) hsub)
  hU_down := fun r hr => isSubDownset_trans
    (proj_isSubDownset (hRpos r (inv.hU_sub hr)) hsub) (inv.hU_down r hr)
  hU_dead := fun r hr => root_dead_of_isSubDownset (hRpos r (inv.hU_sub hr)) hsub (inv.hU_dead r hr)
  hcleared := fun r hr hna hnu =>
    Finset.subset_empty.mp ((inv.hcleared r hr hna hnu) ▸ proj_mono hsub.1)

/-- Core simultaneous strong induction on `L.card` proving both `FreeShortener` and
`Prolonger` bounds with zero trace machinery. -/
lemma sweep_from_sources {N b : ℕ} {R : Finset ℕ}
    (hRpos : ∀ r ∈ R, 1 ≤ r)
    (hRlcm : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → N < Nat.lcm r₁ r₂)
    {M : ℝ} (hM : 0 ≤ M)
    (cert : ∀ r ∈ R, SWin (G r) (.openP 2) (J r))
    (hM_bound : ∀ r ∈ R, (J r : ℝ) ≤ M * ((W r : ℕ) : ℝ)) :
    let E := (Finset.Icc 1 N).filter (fun x => ∀ r ∈ R, ¬ r ∣ x)
    ∀ n : ℕ, ∀ L Act U : Finset ℕ, ∀ lbud : ℕ → ℕ,
      L.card ≤ n → LocalInv G N b R L Act U lbud →
      SWin L .shortener (Nat.floor (potShort W E M L Act U lbud)) ∧
      SWin L .prolonger (Nat.floor (potProl W E M L Act U lbud)) := by
  intro E n
  induction n with
  | zero =>
    intro L Act U lbud hcard _
    have hemp : L = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hemp
    exact ⟨SWin.empty _ _, SWin.empty _ _⟩
  | succ n ih =>
    -- Helper: for any `x ∈ L'` with `r₀ ∈ R` and `r₀ ∣ x`, no other `r ∈ R` divides `x`.
    have unique_root : ∀ {L' : Finset ℕ}, L' ⊆ Finset.Icc 1 N →
        ∀ {x r₁ r₂ : ℕ}, x ∈ L' → r₁ ∈ R → r₂ ∈ R → r₁ ∣ x → r₂ ∣ x → r₁ = r₂ := by
      intro L' hL' x r₁ r₂ hx hr₁ hr₂ h1 h2
      by_contra hne
      have hxIcc := Finset.mem_Icc.mp (hL' hx)
      exact minimalRoots_cone_incomparable hRlcm hr₁ hr₂ hne h1 h2 hxIcc.2 hxIcc.1 (dvd_refl x)
    -- Step 1: prove `FreeShortener` for any `L` with `L.card ≤ n + 1`.
    have hShort : ∀ L Act U : Finset ℕ, ∀ lbud : ℕ → ℕ,
        L.card ≤ n + 1 → LocalInv G N b R L Act U lbud →
        SWin L .shortener (Nat.floor (potShort W E M L Act U lbud)) := by
      intro L Act U lbud hcard inv
      refine SWin.shortener (fun L' hL' => ?_)
      by_cases hne : L'.Nonempty
      · have inv' := inv.of_isSubDownset hRpos hL'
        have hcard' : L'.card ≤ n + 1 := le_trans (Finset.card_le_card hL'.1) hcard
        let Ulive := U.filter (· ∈ L')
        by_cases hUlive : Ulive.Nonempty
        · -- Clause 2: Root sweep! Pick `r* ∈ Ulive` maximizing `W r`.
          obtain ⟨rstar, hrstar_mem, hrstar_max⟩ :=
            Finset.exists_max_image Ulive (fun r => W r) hUlive
          have hrstarU : rstar ∈ U := (Finset.mem_filter.mp hrstar_mem).1
          have hrstarL' : rstar ∈ L' := (Finset.mem_filter.mp hrstar_mem).2
          have hrstarR : rstar ∈ R := inv'.hU_sub hrstarU
          have hrstar_pos : 1 ≤ rstar := hRpos rstar hrstarR
          let Lnext := afterMove L' rstar
          let Unext := Ulive.erase rstar
          have hUnext_sub : Unext ⊆ U :=
            Subset.trans (Finset.erase_subset _ _) (Finset.filter_subset _ _)
          have inv_next : LocalInv G N b R Lnext Act Unext lbud := by
            refine ⟨Subset.trans (afterMove_subset _ _) inv'.hL_sub,
              inv'.hAct_sub, Subset.trans hUnext_sub inv'.hU_sub,
              Disjoint.mono_right hUnext_sub inv'.hdisj, ?_, ?_, ?_, ?_⟩
            · intro r hr
              have hne_r : r ≠ rstar := fun h =>
                Finset.disjoint_left.mp inv'.hdisj hr (h ▸ hrstarU)
              have hndvd : ¬ r ∣ rstar := fun h =>
                minimalRoots_cone_incomparable hRlcm (inv'.hAct_sub hr) hrstarR hne_r
                  h (dvd_refl _) (Finset.mem_Icc.mp (inv'.hL_sub hrstarL')).2
                  (Finset.mem_Icc.mp (inv'.hL_sub hrstarL')).1 (dvd_refl _)
              exact (inv'.hact r hr).of_isSubDownset
                (proj_afterMove_external (hRpos r (inv'.hAct_sub hr)) hndvd)
            · intro r hr
              have hne_r : r ≠ rstar := Finset.ne_of_mem_erase hr
              have hrU : r ∈ U := hUnext_sub hr
              have hndvd : ¬ r ∣ rstar := fun h =>
                minimalRoots_cone_incomparable hRlcm (inv'.hU_sub hrU) hrstarR hne_r
                  h (dvd_refl _) (Finset.mem_Icc.mp (inv'.hL_sub hrstarL')).2
                  (Finset.mem_Icc.mp (inv'.hL_sub hrstarL')).1 (dvd_refl _)
              exact isSubDownset_trans
                (proj_afterMove_external (hRpos r (inv'.hU_sub hrU)) hndvd)
                (inv'.hU_down r hrU)
            · intro r hr
              have hne_r : r ≠ rstar := Finset.ne_of_mem_erase hr
              have hrU : r ∈ U := hUnext_sub hr
              have hndvd : ¬ r ∣ rstar := fun h =>
                minimalRoots_cone_incomparable hRlcm (inv'.hU_sub hrU) hrstarR hne_r
                  h (dvd_refl _) (Finset.mem_Icc.mp (inv'.hL_sub hrstarL')).2
                  (Finset.mem_Icc.mp (inv'.hL_sub hrstarL')).1 (dvd_refl _)
              exact root_dead_of_external (hRpos r (inv'.hU_sub hrU)) hndvd (inv'.hU_dead r hrU)
            · intro r hr hna hnu
              by_cases hrU : r ∈ U
              · by_cases hreq : r = rstar
                · subst hreq
                  exact proj_afterMove_root hrstar_pos L'
                · have hnotlive : r ∉ Ulive := fun hl =>
                    hnu (Finset.mem_erase.mpr ⟨hreq, hl⟩)
                  have hrnotL' : r ∉ L' := fun h =>
                    hnotlive (Finset.mem_filter.mpr ⟨hrU, h⟩)
                  have hemp := inv'.hU_dead r hrU hrnotL'
                  exact Finset.subset_empty.mp (hemp ▸ proj_mono (afterMove_subset L' rstar))
              · exact Finset.subset_empty.mp
                  ((inv'.hcleared r hr hna hrU) ▸ proj_mono (afterMove_subset L' rstar))
          have hlt : Lnext.card ≤ n := by
            have := card_afterMove_lt hrstarL'
            dsimp only [Lnext]
            omega
          have hprol_next := (ih Lnext Act Unext lbud hlt inv_next).2
          -- Potential inequality: `potProl(Lnext, Act, Unext) + 1 ≤ potShort(L, Act, U)`
          have hpot : potProl W E M Lnext Act Unext lbud + 1 ≤ potShort W E M L Act U lbud := by
            unfold potProl potShort
            have hE_le : ((Lnext ∩ E).card : ℝ) ≤ ((L ∩ E).card : ℝ) :=
              Nat.cast_le.mpr (Finset.card_le_card
                (Finset.inter_subset_inter_right (Subset.trans (afterMove_subset _ _) hL'.1)))
            have hUcard : Unext.card + 1 ≤ U.card := by
              have h1 : Unext.card + 1 = Ulive.card := by
                have := Finset.card_erase_add_one hrstar_mem
                omega
              have h2 : Ulive.card ≤ U.card := Finset.card_le_card (Finset.filter_subset _ _)
              omega
            have hUcardR : (Unext.card : ℝ) + 1 ≤ (U.card : ℝ) := by exact_mod_cast hUcard
            have hmax_le : maxW W Unext ≤ W rstar := by
              unfold maxW
              apply Finset.sup_le
              intro r hr
              exact hrstar_max r (Finset.erase_subset _ _ hr)
            have hsum_le : ∑ r ∈ Unext, W r + maxW W Unext ≤ ∑ r ∈ U, W r := by
              have h1 : ∑ r ∈ Unext, W r + W rstar = ∑ r ∈ Ulive, W r :=
                Finset.sum_erase_add Ulive (fun r => W r) hrstar_mem
              have h2 : ∑ r ∈ Ulive, W r ≤ ∑ r ∈ U, W r :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
              omega
            have hsum_leR : ((∑ r ∈ Unext, W r : ℕ) : ℝ) + (maxW W Unext : ℝ) ≤
                ((∑ r ∈ U, W r : ℕ) : ℝ) := by exact_mod_cast hsum_le
            have hM2 : 0 ≤ M / 2 := by positivity
            nlinarith
          exact Or.inr ⟨rstar, hrstarL', Nat.floor (potProl W E M Lnext Act Unext lbud),
            floor_add_one_le (potProl_nonneg hM _ _ _ _ _) hpot, hprol_next⟩
        · -- `Ulive = ∅`: every unprocessed cone is dead! Drop `U := ∅`.
          have hUdead_all : ∀ r ∈ U, proj r L' = ∅ := by
            intro r hrU
            have hrnotL' : r ∉ L' := fun h =>
              hUlive ⟨r, Finset.mem_filter.mpr ⟨hrU, h⟩⟩
            exact inv'.hU_dead r hrU hrnotL'
          by_cases hAct_live : ∃ r ∈ Act, (proj r L').Nonempty
          · -- Clause 3: Advance an active cone!
            obtain ⟨r₀, hr₀Act, hr₀ne⟩ := hAct_live
            have hr₀R : r₀ ∈ R := inv'.hAct_sub hr₀Act
            have hr₀pos : 1 ≤ r₀ := hRpos r₀ hr₀R
            have hsw_short : SWin (proj r₀ L') .shortener (lbud r₀) :=
              (inv'.hact r₀ hr₀Act).to_shortener_of_prolonger
            obtain ⟨m₀, hm₀, k', hk', hnext_r₀⟩ := hsw_short.elim_shortener hr₀ne
            have hxL' : r₀ * m₀ ∈ L' := (mem_proj_iff hr₀pos).mp hm₀
            let Lnext := afterMove L' (r₀ * m₀)
            let lbud' := Function.update lbud r₀ k'
            have inv_next : LocalInv G N b R Lnext Act ∅ lbud' := by
              refine ⟨Subset.trans (afterMove_subset _ _) inv'.hL_sub,
                inv'.hAct_sub, Finset.empty_subset R, Finset.disjoint_empty_right Act,
                ?_, fun _ h => absurd h (Finset.notMem_empty _),
                fun _ h => absurd h (Finset.notMem_empty _), ?_⟩
              · intro r hr
                by_cases hreq : r = r₀
                · subst hreq
                  simp only [lbud', Function.update_self]
                  rwa [proj_afterMove_internal hr₀pos L' m₀]
                · simp only [lbud', Function.update_of_ne hreq]
                  have hndvd : ¬ r ∣ r₀ * m₀ := fun h =>
                    hreq (unique_root inv'.hL_sub hxL' (inv'.hAct_sub hr) hr₀R h
                      (dvd_mul_right r₀ m₀))
                  exact (inv'.hact r hr).of_isSubDownset
                    (proj_afterMove_external (hRpos r (inv'.hAct_sub hr)) hndvd)
              · intro r hr hna _
                by_cases hrU : r ∈ U
                · exact Finset.subset_empty.mp
                    ((hUdead_all r hrU) ▸ proj_mono (afterMove_subset L' (r₀ * m₀)))
                · exact Finset.subset_empty.mp
                    ((inv'.hcleared r hr hna hrU) ▸ proj_mono (afterMove_subset L' (r₀ * m₀)))
            have hlt : Lnext.card ≤ n := by
              have := card_afterMove_lt hxL'
              dsimp only [Lnext]
              omega
            have hprol_next := (ih Lnext Act ∅ lbud' hlt inv_next).2
            have hpot : potProl W E M Lnext Act ∅ lbud' + 1 ≤ potShort W E M L Act U lbud := by
              unfold potProl potShort
              simp only [maxW, Finset.sup_empty, Nat.bot_eq_zero, Finset.card_empty,
                Finset.sum_empty, Nat.cast_zero, add_zero, mul_zero]
              have hE_le : ((Lnext ∩ E).card : ℝ) ≤ ((L ∩ E).card : ℝ) :=
                Nat.cast_le.mpr (Finset.card_le_card
                  (Finset.inter_subset_inter_right (Subset.trans (afterMove_subset _ _) hL'.1)))
              have hsum_step : ∑ r ∈ Act, lbud' r + 1 ≤ ∑ r ∈ Act, lbud r := by
                have := sum_update_of_mem (lbud := lbud) (k' := k') hr₀Act
                dsimp only [lbud']
                omega
              have hsum_stepR : ((∑ r ∈ Act, lbud' r : ℕ) : ℝ) + 1 ≤
                  ((∑ r ∈ Act, lbud r : ℕ) : ℝ) := by exact_mod_cast hsum_step
              have hU0 : (0 : ℝ) ≤ (U.card : ℝ) := by positivity
              have hMU0 : (0 : ℝ) ≤ (M / 2) * ((∑ r ∈ U, W r : ℕ) : ℝ) := by positivity
              linarith
            exact Or.inr ⟨r₀ * m₀, hxL', Nat.floor (potProl W E M Lnext Act ∅ lbud'),
              floor_add_one_le (potProl_nonneg hM _ _ _ _ _) hpot, hprol_next⟩
          · -- Clause 4: Every cone in `R` is empty; pick any `y ∈ L'` (must lie in `E`).
            push Not at hAct_live
            obtain ⟨y, hyL'⟩ := hne
            have hy_ndvd : ∀ r ∈ R, ¬ r ∣ y := by
              intro r hrR hry
              obtain ⟨m, rfl⟩ := hry
              have hm : m ∈ proj r L' := (mem_proj_iff (hRpos r hrR)).mpr hyL'
              by_cases hrAct : r ∈ Act
              · exact Finset.notMem_empty m (hAct_live r hrAct ▸ hm)
              · by_cases hrU : r ∈ U
                · exact Finset.notMem_empty m (hUdead_all r hrU ▸ hm)
                · exact Finset.notMem_empty m (inv'.hcleared r hrR hrAct hrU ▸ hm)
            have hyE : y ∈ L' ∩ E :=
              Finset.mem_inter.mpr ⟨hyL', Finset.mem_filter.mpr ⟨inv'.hL_sub hyL', hy_ndvd⟩⟩
            let Lnext := afterMove L' y
            have inv_next : LocalInv G N b R Lnext Act ∅ lbud := by
              refine ⟨Subset.trans (afterMove_subset _ _) inv'.hL_sub,
                inv'.hAct_sub, Finset.empty_subset R, Finset.disjoint_empty_right Act,
                ?_, fun _ h => absurd h (Finset.notMem_empty _),
                fun _ h => absurd h (Finset.notMem_empty _), ?_⟩
              · intro r hr
                exact (inv'.hact r hr).of_isSubDownset
                  (proj_afterMove_external (hRpos r (inv'.hAct_sub hr)) (hy_ndvd r (inv'.hAct_sub hr)))
              · intro r hr hna _
                by_cases hrU : r ∈ U
                · exact Finset.subset_empty.mp
                    ((hUdead_all r hrU) ▸ proj_mono (afterMove_subset L' y))
                · exact Finset.subset_empty.mp
                    ((inv'.hcleared r hr hna hrU) ▸ proj_mono (afterMove_subset L' y))
            have hlt : Lnext.card ≤ n := by
              have := card_afterMove_lt hyL'
              dsimp only [Lnext]
              omega
            have hprol_next := (ih Lnext Act ∅ lbud hlt inv_next).2
            have hpot : potProl W E M Lnext Act ∅ lbud + 1 ≤ potShort W E M L Act U lbud := by
              unfold potProl potShort
              simp only [maxW, Finset.sup_empty, Nat.bot_eq_zero, Finset.card_empty,
                Finset.sum_empty, Nat.cast_zero, add_zero, mul_zero]
              have hE_lt : (Lnext ∩ E).card < (L' ∩ E).card := by
                apply Finset.card_lt_card
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨Finset.inter_subset_inter_right (afterMove_subset _ _), fun heq => ?_⟩
                have := heq.symm ▸ hyE
                exact notMem_afterMove_self L' y (Finset.mem_inter.mp this).1
              have hE_le' : (L' ∩ E).card ≤ (L ∩ E).card :=
                Finset.card_le_card (Finset.inter_subset_inter_right hL'.1)
              have hE_step : ((Lnext ∩ E).card : ℝ) + 1 ≤ ((L ∩ E).card : ℝ) := by
                exact_mod_cast (show (Lnext ∩ E).card + 1 ≤ (L ∩ E).card by omega)
              have hU0 : (0 : ℝ) ≤ (U.card : ℝ) := by positivity
              have hMU0 : (0 : ℝ) ≤ (M / 2) * ((∑ r ∈ U, W r : ℕ) : ℝ) := by positivity
              linarith
            exact Or.inr ⟨y, hyL', Nat.floor (potProl W E M Lnext Act ∅ lbud),
              floor_add_one_le (potProl_nonneg hM _ _ _ _ _) hpot, hprol_next⟩
      · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hne)
    -- Step 2: prove `Prolonger` for any `L` with `L.card ≤ n + 1`.
    intro L Act U lbud hcard inv
    refine ⟨hShort L Act U lbud hcard inv, ?_⟩
    refine SWin.prolonger (fun L' hL' => ?_)
    have inv' := inv.of_isSubDownset hRpos hL'
    have hcard' : L'.card ≤ n + 1 := le_trans (Finset.card_le_card hL'.1) hcard
    refine ⟨?_, ?_⟩
    · -- Prolonger passes: enters `FreeShortener` on `L'`.
      exact (hShort L' Act U lbud hcard' inv').mono_k
        (Nat.floor_mono (le_trans (potShort_le_potProl hM _ _ _ _ _)
          (potProl_mono_L hM hL'.1)))
    · -- Prolonger selects `x ∈ L'`.
      intro x hxL'
      by_cases hexR : ∃ r ∈ R, r ∣ x
      · obtain ⟨r₀, hr₀R, hr₀x⟩ := hexR
        have hr₀pos : 1 ≤ r₀ := hRpos r₀ hr₀R
        obtain ⟨m₀, rfl⟩ := hr₀x
        have hm₀ : m₀ ∈ proj r₀ L' := (mem_proj_iff hr₀pos).mpr hxL'
        by_cases hr₀Act : r₀ ∈ Act
        · -- Case 1: `r₀` is ALREADY active -> Clause 1 immediate local response!
          obtain ⟨k', hk', hloc_short⟩ := (inv'.hact r₀ hr₀Act).elim_prolonger hm₀
          let L₁ := afterMove L' (r₀ * m₀)
          let lbud₁ := Function.update lbud r₀ k'
          have hL₁_card : L₁.card ≤ n := by
            have := card_afterMove_lt hxL'
            dsimp only [L₁]
            omega
          have hsw_L₁ : SWin L₁ .shortener (Nat.floor (potProl W E M L₁ Act U lbud₁)) := by
            refine SWin.shortener (fun L₂ hL₂ => ?_)
            have hL₂_sub : L₂ ⊆ Finset.Icc 1 N :=
              Subset.trans hL₂.1 (Subset.trans (afterMove_subset _ _) inv'.hL_sub)
            have hL₂_card : L₂.card ≤ n := le_trans (Finset.card_le_card hL₂.1) hL₁_card
            have hloc₂ : SWin (proj r₀ L₂) .shortener k' := by
              have hsub2 : IsSubDownset (proj r₀ L₂) (afterMove (proj r₀ L') m₀) := by
                have h1 := proj_isSubDownset hr₀pos hL₂
                rwa [proj_afterMove_internal hr₀pos L' m₀] at h1
              exact hloc_short.of_isSubDownset hsub2
            by_cases hcone_ne : (proj r₀ L₂).Nonempty
            · -- Subcase 1b: local cone `r₀` is still nonempty -> Shortener responds inside `r₀`!
              obtain ⟨m₂, hm₂, k'', hk'', hloc_prol⟩ := hloc₂.elim_shortener hcone_ne
              have hyL₂ : r₀ * m₂ ∈ L₂ := (mem_proj_iff hr₀pos).mp hm₂
              let L₃ := afterMove L₂ (r₀ * m₂)
              let lbud₂ := Function.update lbud r₀ k''
              have hL₃_card : L₃.card ≤ n := by
                have := card_afterMove_lt hyL₂
                dsimp only [L₃]
                omega
              have inv₃ : LocalInv G N b R L₃ Act U lbud₂ := by
                refine ⟨Subset.trans (afterMove_subset _ _) hL₂_sub,
                  inv'.hAct_sub, inv'.hU_sub, inv'.hdisj, ?_, ?_, ?_, ?_⟩
                · intro r hr
                  by_cases hreq : r = r₀
                  · subst hreq
                    simp only [lbud₂, Function.update_self]
                    rwa [proj_afterMove_internal hr₀pos L₂ m₂]
                  · simp only [lbud₂, Function.update_of_ne hreq]
                    have hndvd₁ : ¬ r ∣ r₀ * m₀ := fun h =>
                      hreq (unique_root inv'.hL_sub hxL' (inv'.hAct_sub hr) hr₀R h
                        (dvd_mul_right r₀ m₀))
                    have hndvd₂ : ¬ r ∣ r₀ * m₂ := fun h =>
                      hreq (unique_root hL₂_sub hyL₂ (inv'.hAct_sub hr) hr₀R h
                        (dvd_mul_right r₀ m₂))
                    have h1 := (inv'.hact r hr).of_isSubDownset
                      (proj_afterMove_external (hRpos r (inv'.hAct_sub hr)) hndvd₁)
                    have h2 := h1.of_isSubDownset (proj_isSubDownset (hRpos r (inv'.hAct_sub hr)) hL₂)
                    exact h2.of_isSubDownset
                      (proj_afterMove_external (hRpos r (inv'.hAct_sub hr)) hndvd₂)
                · intro r hr
                  have hreq : r ≠ r₀ := fun h =>
                    Finset.disjoint_right.mp inv'.hdisj hr (h ▸ hr₀Act)
                  have hndvd₁ : ¬ r ∣ r₀ * m₀ := fun h =>
                    hreq (unique_root inv'.hL_sub hxL' (inv'.hU_sub hr) hr₀R h
                      (dvd_mul_right r₀ m₀))
                  have hndvd₂ : ¬ r ∣ r₀ * m₂ := fun h =>
                    hreq (unique_root hL₂_sub hyL₂ (inv'.hU_sub hr) hr₀R h
                      (dvd_mul_right r₀ m₂))
                  have hrp := hRpos r (inv'.hU_sub hr)
                  exact isSubDownset_trans (proj_afterMove_external hrp hndvd₂)
                    (isSubDownset_trans (proj_isSubDownset hrp hL₂)
                      (isSubDownset_trans (proj_afterMove_external hrp hndvd₁) (inv'.hU_down r hr)))
                · intro r hr
                  have hreq : r ≠ r₀ := fun h =>
                    Finset.disjoint_right.mp inv'.hdisj hr (h ▸ hr₀Act)
                  have hndvd₁ : ¬ r ∣ r₀ * m₀ := fun h =>
                    hreq (unique_root inv'.hL_sub hxL' (inv'.hU_sub hr) hr₀R h
                      (dvd_mul_right r₀ m₀))
                  have hndvd₂ : ¬ r ∣ r₀ * m₂ := fun h =>
                    hreq (unique_root hL₂_sub hyL₂ (inv'.hU_sub hr) hr₀R h
                      (dvd_mul_right r₀ m₂))
                  have hrp := hRpos r (inv'.hU_sub hr)
                  have hd₁ := root_dead_of_external hrp hndvd₁ (inv'.hU_dead r hr)
                  have hd₂ := root_dead_of_isSubDownset hrp hL₂ hd₁
                  exact root_dead_of_external hrp hndvd₂ hd₂
                · intro r hr hna hnu
                  have hemp := inv'.hcleared r hr hna hnu
                  have hsub3 : L₃ ⊆ L' :=
                    Subset.trans (afterMove_subset _ _)
                      (Subset.trans hL₂.1 (afterMove_subset _ _))
                  exact Finset.subset_empty.mp (hemp ▸ proj_mono hsub3)
              have hprol₃ := (ih L₃ Act U lbud₂ hL₃_card inv₃).2
              have hpot₃ : potProl W E M L₃ Act U lbud₂ + 1 ≤
                  potProl W E M L₁ Act U lbud₁ := by
                unfold potProl
                have hE_le : ((L₃ ∩ E).card : ℝ) ≤ ((L₁ ∩ E).card : ℝ) :=
                  Nat.cast_le.mpr (Finset.card_le_card
                    (Finset.inter_subset_inter_right
                      (Subset.trans (afterMove_subset _ _) hL₂.1)))
                have hsum_step : ∑ r ∈ Act, lbud₂ r + 1 ≤ ∑ r ∈ Act, lbud₁ r := by
                  have h1 := sum_update_of_mem (lbud := lbud) (k' := k') hr₀Act
                  have h2 := sum_update_of_mem (lbud := lbud) (k' := k'') hr₀Act
                  dsimp only [lbud₁, lbud₂]
                  omega
                have hsum_stepR : ((∑ r ∈ Act, lbud₂ r : ℕ) : ℝ) + 1 ≤
                    ((∑ r ∈ Act, lbud₁ r : ℕ) : ℝ) := by exact_mod_cast hsum_step
                linarith
              exact Or.inr ⟨r₀ * m₂, hyL₂, Nat.floor (potProl W E M L₃ Act U lbud₂),
                floor_add_one_le (potProl_nonneg hM _ _ _ _ _) hpot₃, hprol₃⟩
            · -- Subcase 1a: local cone `r₀` became empty! Fall through to `FreeShortener` on `L₂`!
              have hcone_emp : proj r₀ L₂ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hcone_ne
              have inv₂ : LocalInv G N b R L₂ Act U lbud₁ := by
                refine ⟨hL₂_sub, inv'.hAct_sub, inv'.hU_sub, inv'.hdisj, ?_, ?_, ?_, ?_⟩
                · intro r hr
                  by_cases hreq : r = r₀
                  · subst hreq
                    rw [hcone_emp]
                    exact SWin.empty _ _
                  · simp only [lbud₁, Function.update_of_ne hreq]
                    have hndvd₁ : ¬ r ∣ r₀ * m₀ := fun h =>
                      hreq (unique_root inv'.hL_sub hxL' (inv'.hAct_sub hr) hr₀R h
                        (dvd_mul_right r₀ m₀))
                    have hrp := hRpos r (inv'.hAct_sub hr)
                    exact ((inv'.hact r hr).of_isSubDownset
                      (proj_afterMove_external hrp hndvd₁)).of_isSubDownset
                        (proj_isSubDownset hrp hL₂)
                · intro r hr
                  have hreq : r ≠ r₀ := fun h =>
                    Finset.disjoint_right.mp inv'.hdisj hr (h ▸ hr₀Act)
                  have hndvd₁ : ¬ r ∣ r₀ * m₀ := fun h =>
                    hreq (unique_root inv'.hL_sub hxL' (inv'.hU_sub hr) hr₀R h
                      (dvd_mul_right r₀ m₀))
                  have hrp := hRpos r (inv'.hU_sub hr)
                  exact isSubDownset_trans (proj_isSubDownset hrp hL₂)
                    (isSubDownset_trans (proj_afterMove_external hrp hndvd₁) (inv'.hU_down r hr))
                · intro r hr
                  have hreq : r ≠ r₀ := fun h =>
                    Finset.disjoint_right.mp inv'.hdisj hr (h ▸ hr₀Act)
                  have hndvd₁ : ¬ r ∣ r₀ * m₀ := fun h =>
                    hreq (unique_root inv'.hL_sub hxL' (inv'.hU_sub hr) hr₀R h
                      (dvd_mul_right r₀ m₀))
                  have hrp := hRpos r (inv'.hU_sub hr)
                  exact root_dead_of_isSubDownset hrp hL₂
                    (root_dead_of_external hrp hndvd₁ (inv'.hU_dead r hr))
                · intro r hr hna hnu
                  have hemp := inv'.hcleared r hr hna hnu
                  exact Finset.subset_empty.mp
                    (hemp ▸ proj_mono (Subset.trans hL₂.1 (afterMove_subset _ _)))
              have hshort₂ := (ih L₂ Act U lbud₁ hL₂_card inv₂).1
              have hle_floor : Nat.floor (potShort W E M L₂ Act U lbud₁) ≤
                  Nat.floor (potProl W E M L₁ Act U lbud₁) :=
                Nat.floor_mono (le_trans (potShort_le_potProl hM _ _ _ _ _)
                  (potProl_mono_L hM hL₂.1))
              have hshort₂' := hshort₂.mono_k hle_floor
              by_cases hL₂ne : L₂.Nonempty
              · exact Or.inr (hshort₂'.elim_shortener hL₂ne)
              · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hL₂ne)
          -- Step potential from `L` to `L₁`
          have hpot₁ : potProl W E M L₁ Act U lbud₁ + 1 ≤ potProl W E M L Act U lbud := by
            unfold potProl
            have hE_le : ((L₁ ∩ E).card : ℝ) ≤ ((L ∩ E).card : ℝ) :=
              Nat.cast_le.mpr (Finset.card_le_card
                (Finset.inter_subset_inter_right (Subset.trans (afterMove_subset _ _) hL'.1)))
            have hsum_step : ∑ r ∈ Act, lbud₁ r + 1 ≤ ∑ r ∈ Act, lbud r := by
              have := sum_update_of_mem (lbud := lbud) (k' := k') hr₀Act
              dsimp only [lbud₁]
              omega
            have hsum_stepR : ((∑ r ∈ Act, lbud₁ r : ℕ) : ℝ) + 1 ≤
                ((∑ r ∈ Act, lbud r : ℕ) : ℝ) := by exact_mod_cast hsum_step
            linarith
          exact ⟨Nat.floor (potProl W E M L₁ Act U lbud₁),
            floor_add_one_le (potProl_nonneg hM _ _ _ _ _) hpot₁, hsw_L₁⟩
        · -- `r₀ ∉ Act`: must be in `U` (since `m₀ ∈ proj r₀ L'` is nonempty!).
          have hr₀U : r₀ ∈ U := by
            by_contra hnotU
            exact Finset.notMem_empty m₀ (inv'.hcleared r₀ hr₀R hr₀Act hnotU ▸ hm₀)
          -- Activate `r₀`! `J r₀` gives `SWin (proj r₀ L') (.openP 2) (V (b+1) (N/r₀))`.
          have hsw_open2 : SWin (proj r₀ L') (.openP 2) (J r₀) :=
            (cert r₀ hr₀R).of_isSubDownset (inv'.hU_down r₀ hr₀U)
          obtain ⟨k', hk', hnext_open1⟩ := hsw_open2.elim_openP_succ hm₀
          have hnext_prol : SWin (afterMove (proj r₀ L') m₀) .prolonger k' :=
            hnext_open1.to_prolonger_of_openP_one
          let Lnext := afterMove L' (r₀ * m₀)
          let Act' := insert r₀ Act
          let U' := U.erase r₀
          let lbud' := Function.update lbud r₀ k'
          have hLnext_card : Lnext.card ≤ n := by
            have := card_afterMove_lt hxL'
            dsimp only [Lnext]
            omega
          have inv_next : LocalInv G N b R Lnext Act' U' lbud' := by
            refine ⟨Subset.trans (afterMove_subset _ _) inv'.hL_sub,
              Finset.insert_subset hr₀R inv'.hAct_sub,
              Subset.trans (Finset.erase_subset _ _) inv'.hU_sub,
              ?_, ?_, ?_, ?_, ?_⟩
            · rw [Finset.disjoint_insert_left]
              exact ⟨Finset.notMem_erase r₀ U,
                Disjoint.mono_right (Finset.erase_subset _ _) inv'.hdisj⟩
            · intro r hr
              rcases Finset.mem_insert.mp hr with rfl | hrAct
              · simp only [lbud', Function.update_self]
                rwa [proj_afterMove_internal hr₀pos L' m₀]
              · have hne_r : r ≠ r₀ := fun h => hr₀Act (h ▸ hrAct)
                simp only [lbud', Function.update_of_ne hne_r]
                have hndvd : ¬ r ∣ r₀ * m₀ := fun h =>
                  hne_r (unique_root inv'.hL_sub hxL' (inv'.hAct_sub hrAct) hr₀R h
                    (dvd_mul_right r₀ m₀))
                exact (inv'.hact r hrAct).of_isSubDownset
                  (proj_afterMove_external (hRpos r (inv'.hAct_sub hrAct)) hndvd)
            · intro r hr
              have hne_r : r ≠ r₀ := Finset.ne_of_mem_erase hr
              have hrU : r ∈ U := Finset.erase_subset _ _ hr
              have hndvd : ¬ r ∣ r₀ * m₀ := fun h =>
                hne_r (unique_root inv'.hL_sub hxL' (inv'.hU_sub hrU) hr₀R h
                  (dvd_mul_right r₀ m₀))
              exact isSubDownset_trans
                (proj_afterMove_external (hRpos r (inv'.hU_sub hrU)) hndvd)
                (inv'.hU_down r hrU)
            · intro r hr
              have hne_r : r ≠ r₀ := Finset.ne_of_mem_erase hr
              have hrU : r ∈ U := Finset.erase_subset _ _ hr
              have hndvd : ¬ r ∣ r₀ * m₀ := fun h =>
                hne_r (unique_root inv'.hL_sub hxL' (inv'.hU_sub hrU) hr₀R h
                  (dvd_mul_right r₀ m₀))
              exact root_dead_of_external (hRpos r (inv'.hU_sub hrU)) hndvd (inv'.hU_dead r hrU)
            · intro r hr hna hnu
              have hne_r : r ≠ r₀ := fun h => hna (h ▸ Finset.mem_insert_self r₀ Act)
              have hna' : r ∉ Act := fun h => hna (Finset.mem_insert_of_mem h)
              have hnu' : r ∉ U := fun h => hnu (Finset.mem_erase.mpr ⟨hne_r, h⟩)
              exact Finset.subset_empty.mp
                ((inv'.hcleared r hr hna' hnu') ▸ proj_mono (afterMove_subset L' (r₀ * m₀)))
          have hshort_next := (ih Lnext Act' U' lbud' hLnext_card inv_next).1
          -- Potential inequality: `potShort(Lnext, Act', U', lbud') + 1 ≤ potProl(L, Act, U, lbud)`
          have hpot : potShort W E M Lnext Act' U' lbud' + 1 ≤ potProl W E M L Act U lbud := by
            unfold potShort potProl
            have hE_le : ((Lnext ∩ E).card : ℝ) ≤ ((L ∩ E).card : ℝ) :=
              Nat.cast_le.mpr (Finset.card_le_card
                (Finset.inter_subset_inter_right (Subset.trans (afterMove_subset _ _) hL'.1)))
            have hUcard : (U'.card : ℝ) ≤ (U.card : ℝ) :=
              Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset _ _))
            have hsum_act : ∑ r ∈ Act', lbud' r = k' + ∑ r ∈ Act, lbud r :=
              sum_insert_update_of_notMem hr₀Act
            have hk'_bound : (k' : ℝ) + 1 ≤ M * ((W r₀ : ℕ) : ℝ) := by
              have h1 : (k' : ℝ) + 1 ≤ (J r₀ : ℝ) := by exact_mod_cast hk'
              exact le_trans h1 (hM_bound r₀ hr₀R)
            have hsum_U : ∑ r ∈ U', W r + W r₀ = ∑ r ∈ U, W r :=
              Finset.sum_erase_add U (fun r => W r) hr₀U
            have hsum_UR : ((∑ r ∈ U', W r : ℕ) : ℝ) + ((W r₀ : ℕ) : ℝ) =
                ((∑ r ∈ U, W r : ℕ) : ℝ) := by exact_mod_cast hsum_U
            have hq_le : ((W r₀ : ℕ) : ℝ) ≤ (maxW W U : ℝ) := Nat.cast_le.mpr (div_le_maxW hr₀U)
            have hM2 : 0 ≤ M / 2 := by positivity
            rw [hsum_act, Nat.cast_add]
            nlinarith
          exact ⟨Nat.floor (potShort W E M Lnext Act' U' lbud'),
            floor_add_one_le (potShort_nonneg hM _ _ _ _ _) hpot, hshort_next⟩
      · -- Case 3: `x ∈ E` (outside all root cones).
        push Not at hexR
        have hxE : x ∈ L' ∩ E :=
          Finset.mem_inter.mpr ⟨hxL', Finset.mem_filter.mpr ⟨inv'.hL_sub hxL', hexR⟩⟩
        let Lnext := afterMove L' x
        have hLnext_card : Lnext.card ≤ n := by
          have := card_afterMove_lt hxL'
          dsimp only [Lnext]
          omega
        have inv_next : LocalInv G N b R Lnext Act U lbud := by
          refine ⟨Subset.trans (afterMove_subset _ _) inv'.hL_sub,
            inv'.hAct_sub, inv'.hU_sub, inv'.hdisj, ?_, ?_, ?_, ?_⟩
          · intro r hr
            exact (inv'.hact r hr).of_isSubDownset
              (proj_afterMove_external (hRpos r (inv'.hAct_sub hr)) (hexR r (inv'.hAct_sub hr)))
          · intro r hr
            exact isSubDownset_trans
              (proj_afterMove_external (hRpos r (inv'.hU_sub hr)) (hexR r (inv'.hU_sub hr)))
              (inv'.hU_down r hr)
          · intro r hr
            exact root_dead_of_external (hRpos r (inv'.hU_sub hr)) (hexR r (inv'.hU_sub hr))
              (inv'.hU_dead r hr)
          · intro r hr hna hnu
            exact Finset.subset_empty.mp
              ((inv'.hcleared r hr hna hnu) ▸ proj_mono (afterMove_subset L' x))
        have hshort_next := (ih Lnext Act U lbud hLnext_card inv_next).1
        have hpot : potShort W E M Lnext Act U lbud + 1 ≤ potProl W E M L Act U lbud := by
          unfold potShort potProl
          have hE_lt : (Lnext ∩ E).card < (L' ∩ E).card := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.inter_subset_inter_right (afterMove_subset _ _), fun heq => ?_⟩
            exact notMem_afterMove_self L' x (Finset.mem_inter.mp (heq.symm ▸ hxE)).1
          have hE_le' : (L' ∩ E).card ≤ (L ∩ E).card :=
            Finset.card_le_card (Finset.inter_subset_inter_right hL'.1)
          have hE_step : ((Lnext ∩ E).card : ℝ) + 1 ≤ ((L ∩ E).card : ℝ) := by
            exact_mod_cast (show (Lnext ∩ E).card + 1 ≤ (L ∩ E).card by omega)
          have hmax0 : 0 ≤ (M / 2) * (maxW W U : ℝ) := by positivity
          linarith
        exact ⟨Nat.floor (potShort W E M Lnext Act U lbud),
          floor_add_one_le (potShort_nonneg hM _ _ _ _ _) hpot, hshort_next⟩

end OrderAudit.Weighted
end

/-! ### Upstream module `Erdos872/Sweep.lean` -/

/-! Specialization to full quotient boards, then the induction over opening selections. -/

noncomputable section
namespace OrderAudit.Weighted
open Erdos872 Erdos872.PartsIDisproof

theorem sweep_post_opening {N b : ℕ} (hb : 1 ≤ b) {R : Finset ℕ}
    (hRpos : ∀ r ∈ R, 1 ≤ r)
    (hRlcm : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → N < Nat.lcm r₁ r₂)
    {W : ℕ → ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hM_bound : ∀ r ∈ R, (V (b+1) (N/r) : ℝ) ≤ M * (W r : ℝ)) :
    let E := (Finset.Icc 1 N).filter (fun x => ∀ r ∈ R, ¬ r ∣ x)
    ∀ n : ℕ, ∀ L Act U : Finset ℕ, ∀ lbud : ℕ → ℕ,
      L.card ≤ n → PostInv N b R L Act U lbud →
      SWin L .shortener (Nat.floor (potShort W E M L Act U lbud)) ∧
      SWin L .prolonger (Nat.floor (potProl W E M L Act U lbud)) := by
  intro E n L Act U lbud hn inv
  let G := fun r => Finset.Icc 1 (N/r)
  have lift : LocalInv G N b R L Act U lbud :=
    ⟨inv.hL_sub, inv.hAct_sub, inv.hU_sub, inv.hdisj, inv.hact, inv.hU_down, inv.hU_dead, inv.hcleared⟩
  apply sweep_from_sources hRpos hRlcm hM (J := fun r => V (b+1) (N/r)) _ hM_bound _ _ _ _ _ hn lift
  intro r _
  exact (SWin_V (isSubDownset_refl (G r))).openP_of_le (by omega)

end OrderAudit.Weighted
end

noncomputable section
namespace OrderAudit.Weighted
open Erdos872 Erdos872.PartsIDisproof _root_.Filter _root_.Finset
variable {N : ℕ} {M : ℝ} {W : ℕ → ℕ} {G : ℕ → Finset ℕ} {J : ℕ → ℕ}

/-- Induction on `rem ≤ b` handling Prolonger's opening phase. -/
lemma sweep_opening {N b : ℕ} (hb : 1 ≤ b) {R : Finset ℕ}
    (hRpos : ∀ r ∈ R, 1 ≤ r)
    (hRlcm : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → N < Nat.lcm r₁ r₂)
    {M : ℝ} (hM : 0 ≤ M)
    (hM_bound : ∀ r ∈ R, (V (b + 1) (N / r) : ℝ) ≤ M * ((W r : ℕ) : ℝ)) :
    let E := (Finset.Icc 1 N).filter (fun x => ∀ r ∈ R, ¬ r ∣ x)
    ∀ rem : ℕ, rem ≤ b → ∀ L Act U : Finset ℕ, ∀ lbud : ℕ → ℕ,
      OpenInv N b rem R L Act U lbud →
      SWin L (.openP rem) (Nat.floor (potOpen W R E M L Act U lbud rem)) := by
  intro E rem
  have unique_root : ∀ {L' : Finset ℕ}, L' ⊆ Finset.Icc 1 N →
      ∀ {x r₁ r₂ : ℕ}, x ∈ L' → r₁ ∈ R → r₂ ∈ R → r₁ ∣ x → r₂ ∣ x → r₁ = r₂ := by
    intro L' hL' x r₁ r₂ hx hr₁ hr₂ h1 h2
    by_contra hne
    have hxIcc := Finset.mem_Icc.mp (hL' hx)
    exact minimalRoots_cone_incomparable hRlcm hr₁ hr₂ hne h1 h2 hxIcc.2 hxIcc.1 (dvd_refl x)
  induction rem with
  | zero =>
    intro _ L Act U lbud inv
    refine SWin.openP_zero (fun L' hL' => ?_)
    have inv' := inv.of_isSubDownset hRpos hL'
    have hshort := (sweep_post_opening hb hRpos hRlcm hM hM_bound
      L'.card L' Act U lbud (le_refl _) inv'.toPostInv).1
    refine hshort.mono_k (Nat.floor_mono ?_)
    unfold potShort potOpen
    have hE_le : ((L' ∩ E).card : ℝ) ≤ ((L ∩ E).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter_right hL'.1))
    simp only [Nat.cast_zero, zero_mul, add_zero]
    linarith
  | succ rem ih =>
    intro hremb L Act U lbud inv
    refine SWin.openP_succ (fun L' hL' => ?_)
    have inv' := inv.of_isSubDownset hRpos hL'
    refine ⟨?_, ?_⟩
    · -- Prolonger ends opening early -> enters `FreeShortener`.
      have hshort := (sweep_post_opening hb hRpos hRlcm hM hM_bound
        L'.card L' Act U lbud (le_refl _) inv'.toPostInv).1
      refine hshort.mono_k (Nat.floor_mono ?_)
      unfold potShort potOpen
      have hE_le : ((L' ∩ E).card : ℝ) ≤ ((L ∩ E).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter_right hL'.1))
      have hrem0 : 0 ≤ (M / 2) * (((rem + 1 : ℕ) : ℝ) * (maxW W R : ℝ)) := by positivity
      linarith
    · -- Prolonger makes an opening selection `x ∈ L'`.
      intro x hxL'
      by_cases hexR : ∃ r ∈ R, r ∣ x
      · obtain ⟨r₀, hr₀R, hr₀x⟩ := hexR
        have hr₀pos : 1 ≤ r₀ := hRpos r₀ hr₀R
        obtain ⟨m₀, rfl⟩ := hr₀x
        have hm₀ : m₀ ∈ proj r₀ L' := (mem_proj_iff hr₀pos).mpr hxL'
        by_cases hr₀Act : r₀ ∈ Act
        · -- Selection inside already-active cone `r₀`.
          obtain ⟨k', hk', hnext_r₀⟩ := (inv'.hact r₀ hr₀Act).elim_openP_succ hm₀
          let Lnext := afterMove L' (r₀ * m₀)
          let lbud' := Function.update lbud r₀ k'
          have inv_next : OpenInv N b rem R Lnext Act U lbud' := by
            refine ⟨Subset.trans (afterMove_subset _ _) inv'.hL_sub,
              inv'.hAct_sub, inv'.hU_sub, inv'.hdisj, ?_, ?_, ?_, ?_⟩
            · intro r hr
              by_cases hreq : r = r₀
              · subst hreq
                simp only [lbud', Function.update_self]
                rwa [proj_afterMove_internal hr₀pos L' m₀]
              · simp only [lbud', Function.update_of_ne hreq]
                have hndvd : ¬ r ∣ r₀ * m₀ := fun h =>
                  hreq (unique_root inv'.hL_sub hxL' (inv'.hAct_sub hr) hr₀R h
                    (dvd_mul_right r₀ m₀))
                exact ((inv'.hact r hr).of_isSubDownset
                  (proj_afterMove_external (hRpos r (inv'.hAct_sub hr)) hndvd)).openP_pred
            · intro r hr
              have hne_r : r ≠ r₀ := fun h =>
                Finset.disjoint_right.mp inv'.hdisj hr (h ▸ hr₀Act)
              have hndvd : ¬ r ∣ r₀ * m₀ := fun h =>
                hne_r (unique_root inv'.hL_sub hxL' (inv'.hU_sub hr) hr₀R h
                  (dvd_mul_right r₀ m₀))
              exact isSubDownset_trans
                (proj_afterMove_external (hRpos r (inv'.hU_sub hr)) hndvd)
                (inv'.hU_down r hr)
            · intro r hr
              have hne_r : r ≠ r₀ := fun h =>
                Finset.disjoint_right.mp inv'.hdisj hr (h ▸ hr₀Act)
              have hndvd : ¬ r ∣ r₀ * m₀ := fun h =>
                hne_r (unique_root inv'.hL_sub hxL' (inv'.hU_sub hr) hr₀R h
                  (dvd_mul_right r₀ m₀))
              exact root_dead_of_external (hRpos r (inv'.hU_sub hr)) hndvd (inv'.hU_dead r hr)
            · intro r hr hna hnu
              exact Finset.subset_empty.mp
                ((inv'.hcleared r hr hna hnu) ▸ proj_mono (afterMove_subset L' (r₀ * m₀)))
          have hnext := ih (by omega) Lnext Act U lbud' inv_next
          have hpot : potOpen W R E M Lnext Act U lbud' rem + 1 ≤
              potOpen W R E M L Act U lbud (rem + 1) := by
            unfold potOpen
            have hE_le : ((Lnext ∩ E).card : ℝ) ≤ ((L ∩ E).card : ℝ) :=
              Nat.cast_le.mpr (Finset.card_le_card
                (Finset.inter_subset_inter_right (Subset.trans (afterMove_subset _ _) hL'.1)))
            have hsum_step : ∑ r ∈ Act, lbud' r + 1 ≤ ∑ r ∈ Act, lbud r := by
              have := sum_update_of_mem (lbud := lbud) (k' := k') hr₀Act
              dsimp only [lbud']
              omega
            have hsum_stepR : ((∑ r ∈ Act, lbud' r : ℕ) : ℝ) + 1 ≤
                ((∑ r ∈ Act, lbud r : ℕ) : ℝ) := by exact_mod_cast hsum_step
            have hmax0 : 0 ≤ (M / 2) * (maxW W R : ℝ) := by positivity
            push_cast at hsum_stepR ⊢
            linarith
          exact ⟨Nat.floor (potOpen W R E M Lnext Act U lbud' rem),
            floor_add_one_le (potOpen_nonneg hM _ _ _ _ _ _ _) hpot, hnext⟩
        · -- Selection activates an unprocessed cone `r₀ ∈ U`.
          have hr₀U : r₀ ∈ U := by
            by_contra hnotU
            exact Finset.notMem_empty m₀ (inv'.hcleared r₀ hr₀R hr₀Act hnotU ▸ hm₀)
          have hsw_open : SWin (proj r₀ L') (.openP (rem + 2)) (V (b + 1) (N / r₀)) :=
            (SWin_V (inv'.hU_down r₀ hr₀U)).openP_of_le (by omega)
          obtain ⟨k', hk', hnext_r₀⟩ := hsw_open.elim_openP_succ hm₀
          let Lnext := afterMove L' (r₀ * m₀)
          let Act' := insert r₀ Act
          let U' := U.erase r₀
          let lbud' := Function.update lbud r₀ k'
          have inv_next : OpenInv N b rem R Lnext Act' U' lbud' := by
            refine ⟨Subset.trans (afterMove_subset _ _) inv'.hL_sub,
              Finset.insert_subset hr₀R inv'.hAct_sub,
              Subset.trans (Finset.erase_subset _ _) inv'.hU_sub,
              ?_, ?_, ?_, ?_, ?_⟩
            · rw [Finset.disjoint_insert_left]
              exact ⟨Finset.notMem_erase r₀ U,
                Disjoint.mono_right (Finset.erase_subset _ _) inv'.hdisj⟩
            · intro r hr
              rcases Finset.mem_insert.mp hr with rfl | hrAct
              · simp only [lbud', Function.update_self]
                rwa [proj_afterMove_internal hr₀pos L' m₀]
              · have hne_r : r ≠ r₀ := fun h => hr₀Act (h ▸ hrAct)
                simp only [lbud', Function.update_of_ne hne_r]
                have hndvd : ¬ r ∣ r₀ * m₀ := fun h =>
                  hne_r (unique_root inv'.hL_sub hxL' (inv'.hAct_sub hrAct) hr₀R h
                    (dvd_mul_right r₀ m₀))
                exact ((inv'.hact r hrAct).of_isSubDownset
                  (proj_afterMove_external (hRpos r (inv'.hAct_sub hrAct)) hndvd)).openP_pred
            · intro r hr
              have hne_r : r ≠ r₀ := Finset.ne_of_mem_erase hr
              have hrU : r ∈ U := Finset.erase_subset _ _ hr
              have hndvd : ¬ r ∣ r₀ * m₀ := fun h =>
                hne_r (unique_root inv'.hL_sub hxL' (inv'.hU_sub hrU) hr₀R h
                  (dvd_mul_right r₀ m₀))
              exact isSubDownset_trans
                (proj_afterMove_external (hRpos r (inv'.hU_sub hrU)) hndvd)
                (inv'.hU_down r hrU)
            · intro r hr
              have hne_r : r ≠ r₀ := Finset.ne_of_mem_erase hr
              have hrU : r ∈ U := Finset.erase_subset _ _ hr
              have hndvd : ¬ r ∣ r₀ * m₀ := fun h =>
                hne_r (unique_root inv'.hL_sub hxL' (inv'.hU_sub hrU) hr₀R h
                  (dvd_mul_right r₀ m₀))
              exact root_dead_of_external (hRpos r (inv'.hU_sub hrU)) hndvd (inv'.hU_dead r hrU)
            · intro r hr hna hnu
              have hne_r : r ≠ r₀ := fun h => hna (h ▸ Finset.mem_insert_self r₀ Act)
              have hna' : r ∉ Act := fun h => hna (Finset.mem_insert_of_mem h)
              have hnu' : r ∉ U := fun h => hnu (Finset.mem_erase.mpr ⟨hne_r, h⟩)
              exact Finset.subset_empty.mp
                ((inv'.hcleared r hr hna' hnu') ▸ proj_mono (afterMove_subset L' (r₀ * m₀)))
          have hnext := ih (by omega) Lnext Act' U' lbud' inv_next
          have hpot : potOpen W R E M Lnext Act' U' lbud' rem + 1 ≤
              potOpen W R E M L Act U lbud (rem + 1) := by
            unfold potOpen
            have hE_le : ((Lnext ∩ E).card : ℝ) ≤ ((L ∩ E).card : ℝ) :=
              Nat.cast_le.mpr (Finset.card_le_card
                (Finset.inter_subset_inter_right (Subset.trans (afterMove_subset _ _) hL'.1)))
            have hUcard : (U'.card : ℝ) ≤ (U.card : ℝ) :=
              Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset _ _))
            have hsum_act : ∑ r ∈ Act', lbud' r = k' + ∑ r ∈ Act, lbud r :=
              sum_insert_update_of_notMem hr₀Act
            have hk'_bound : (k' : ℝ) + 1 ≤ M * ((W r₀ : ℕ) : ℝ) := by
              have h1 : (k' : ℝ) + 1 ≤ (V (b + 1) (N / r₀) : ℝ) := by exact_mod_cast hk'
              exact le_trans h1 (hM_bound r₀ hr₀R)
            have hsum_U : ∑ r ∈ U', W r + W r₀ = ∑ r ∈ U, W r :=
              Finset.sum_erase_add U (fun r => W r) hr₀U
            have hsum_UR : ((∑ r ∈ U', W r : ℕ) : ℝ) + ((W r₀ : ℕ) : ℝ) =
                ((∑ r ∈ U, W r : ℕ) : ℝ) := by exact_mod_cast hsum_U
            have hq_le : ((W r₀ : ℕ) : ℝ) ≤ (maxW W R : ℝ) := Nat.cast_le.mpr (div_le_maxW hr₀R)
            have hM2 : 0 ≤ M / 2 := by positivity
            rw [hsum_act, Nat.cast_add]
            push_cast at hsum_UR ⊢
            nlinarith
          exact ⟨Nat.floor (potOpen W R E M Lnext Act' U' lbud' rem),
            floor_add_one_le (potOpen_nonneg hM _ _ _ _ _ _ _) hpot, hnext⟩
      · -- Selection outside all root cones (`x ∈ E`).
        push Not at hexR
        have hxE : x ∈ L' ∩ E :=
          Finset.mem_inter.mpr ⟨hxL', Finset.mem_filter.mpr ⟨inv'.hL_sub hxL', hexR⟩⟩
        let Lnext := afterMove L' x
        have inv_next : OpenInv N b rem R Lnext Act U lbud := by
          refine ⟨Subset.trans (afterMove_subset _ _) inv'.hL_sub,
            inv'.hAct_sub, inv'.hU_sub, inv'.hdisj, ?_, ?_, ?_, ?_⟩
          · intro r hr
            exact ((inv'.hact r hr).of_isSubDownset
              (proj_afterMove_external (hRpos r (inv'.hAct_sub hr))
                (hexR r (inv'.hAct_sub hr)))).openP_pred
          · intro r hr
            exact isSubDownset_trans
              (proj_afterMove_external (hRpos r (inv'.hU_sub hr)) (hexR r (inv'.hU_sub hr)))
              (inv'.hU_down r hr)
          · intro r hr
            exact root_dead_of_external (hRpos r (inv'.hU_sub hr)) (hexR r (inv'.hU_sub hr))
              (inv'.hU_dead r hr)
          · intro r hr hna hnu
            exact Finset.subset_empty.mp
              ((inv'.hcleared r hr hna hnu) ▸ proj_mono (afterMove_subset L' x))
        have hnext := ih (by omega) Lnext Act U lbud inv_next
        have hpot : potOpen W R E M Lnext Act U lbud rem + 1 ≤
            potOpen W R E M L Act U lbud (rem + 1) := by
          unfold potOpen
          have hE_lt : (Lnext ∩ E).card < (L' ∩ E).card := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.inter_subset_inter_right (afterMove_subset _ _), fun heq => ?_⟩
            exact notMem_afterMove_self L' x (Finset.mem_inter.mp (heq.symm ▸ hxE)).1
          have hE_le' : (L' ∩ E).card ≤ (L ∩ E).card :=
            Finset.card_le_card (Finset.inter_subset_inter_right hL'.1)
          have hE_step : ((Lnext ∩ E).card : ℝ) + 1 ≤ ((L ∩ E).card : ℝ) := by
            exact_mod_cast (show (Lnext ∩ E).card + 1 ≤ (L ∩ E).card by omega)
          have hmax0 : 0 ≤ (M / 2) * (maxW W R : ℝ) := by positivity
          push_cast
          linarith
        exact ⟨Nat.floor (potOpen W R E M Lnext Act U lbud rem),
          floor_add_one_le (potOpen_nonneg hM _ _ _ _ _ _ _) hpot, hnext⟩

end OrderAudit.Weighted
end

/-! Finite robust-envelope bound for arbitrary noninteracting root cones. -/

noncomputable section
namespace OrderAudit.Weighted
open Erdos872 Erdos872.PartsIDisproof

/-- Choose `W r = V (b+1) (N/r)` for an integer-valued exact sweep, then
dominate its sum and maximum by any real-valued analytic majorant. -/
theorem envelope {N b : ℕ} (hb : 1 ≤ b) (R : Finset ℕ) (W : ℕ → ℕ)
    (hRN : R ⊆ Finset.Icc 1 N)
    (hlcm : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → N < Nat.lcm r s)
    (hW : ∀ r ∈ R, V (b+1) (N/r) ≤ W r) :
    (V b N : ℝ) ≤ ((Finset.Icc 1 N).filter (fun x => ∀ r ∈ R, ¬r ∣ x)).card + (R.card : ℝ) +
      (1/2 : ℝ) * ((∑ r ∈ R, W r : ℕ) + (b : ℝ) * maxW W R) := by
  classical
  let E := (Finset.Icc 1 N).filter (fun x => ∀ r ∈ R, ¬ r ∣ x)
  have hpos : ∀ r ∈ R, 1 ≤ r := fun _ hr => (Finset.mem_Icc.mp (hRN hr)).1
  unfold V
  obtain ⟨D, hD, hmax⟩ := Finset.exists_mem_eq_sup
    ((Finset.Icc 1 N).powerset.filter (fun D => IsSubDownset D (Finset.Icc 1 N)))
    (show _ by exact ⟨Finset.Icc 1 N, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset_self _, isSubDownset_refl _⟩⟩) (fun D => robustVal D (.openP b))
  rw [hmax]
  have hdown := (Finset.mem_filter.mp hD).2
  have inv : OpenInv N b b R D ∅ R (fun _ => 0) := by
    refine ⟨hdown.1, Finset.empty_subset R, fun _ hx => hx, Finset.disjoint_empty_left R,
      fun _ h => absurd h (Finset.notMem_empty _),
      fun r hr => proj_isSubDownset_Icc (hpos r hr) hdown, ?_, fun r hr _ hnu => absurd hr hnu⟩
    intro r hr hrD
    rw [Finset.eq_empty_iff_forall_notMem]
    intro m hm
    rw [mem_proj_iff (hpos r hr)] at hm
    exact hrD (hdown.2 (r*m) hm r (hRN hr) (dvd_mul_right r m))
  have hsw := sweep_opening (W := W) hb hpos hlcm (M := 1) (by norm_num)
    (fun r hr => by simpa using (Nat.cast_le (α := ℝ)).mpr (hW r hr))
    b le_rfl D ∅ R (fun _ => 0) inv
  have hreal : (robustVal D (.openP b) : ℝ) ≤ potOpen W R E 1 D ∅ R (fun _ => 0) b :=
    (Nat.cast_le.mpr (robustVal_le_of_SWin hsw)).trans (Nat.floor_le (potOpen_nonneg (by norm_num) ..))
  have he : ((D ∩ E).card : ℝ) ≤ (E.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
  change (robustVal D (.openP b) : ℝ) ≤ (E.card : ℝ) + (R.card : ℝ) + _
  simp only [potOpen, Finset.sum_empty, Nat.cast_zero, add_zero] at hreal
  linarith

end OrderAudit.Weighted
end

/-! ### Upstream module `Erdos872/Roots.lean` -/

/-! Simultaneous induction in the board size for genuinely nonlinear rates. -/

noncomputable section
namespace OrderAudit.Weighted
open Erdos872 Erdos872.PartsIDisproof

def outside (N : ℕ) (R : Finset ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun x => ∀ r ∈ R, ¬ r ∣ x)).card

/-- Purely arithmetic input: no game value or strategy occurs here. A board
is trivial, or it has a smaller-quotient cover paying this exact recurrence. -/
def Budget (rate : ℕ → ℕ → ℝ) : Prop :=
  ∀ N b : ℕ, 1 ≤ b → (N : ℝ) ≤ rate b N ∨ ∃ (R : Finset ℕ) (m : ℝ),
    R ⊆ Finset.Icc 1 N ∧ (∀ r ∈ R, ∀ s ∈ R, r ≠ s → N < Nat.lcm r s) ∧
    (∀ r ∈ R, N/r < N ∧ rate (b+1) (N/r) ≤ m) ∧ 0 ≤ m ∧
    (outside N R : ℝ) + R.card +
      (1/2 : ℝ) * ((∑ r ∈ R, rate (b+1) (N/r)) + b*m) ≤ rate b N

theorem V_le_of_budget {rate : ℕ → ℕ → ℝ} (budget : Budget rate)
    (N b : ℕ) (hb : 1 ≤ b) : (V b N : ℝ) ≤ rate b N := by
  classical
  induction N using Nat.strong_induction_on generalizing b with
  | ind N ih =>
    rcases budget N b hb with trivial | ⟨R, m, hRN, hsep, hsmall, hm, pay⟩
    · exact (Nat.cast_le.mpr (V_le_N b N)).trans trivial
    · let W := fun r => V (b+1) (N/r)
      have localBound (r : ℕ) (hr : r ∈ R) : (W r : ℝ) ≤ rate (b+1) (N/r) :=
        ih _ (hsmall r hr).1 _ (by omega)
      have hsum : ((∑ r ∈ R, W r : ℕ) : ℝ) ≤ ∑ r ∈ R, rate (b+1) (N/r) := by
        push_cast
        exact Finset.sum_le_sum localBound
      have hmax : (maxW W R : ℝ) ≤ m := by
        by_cases hn : R.Nonempty
        · obtain ⟨r, hr, he⟩ := Finset.exists_mem_eq_sup R hn W
          change ((R.sup W : ℕ) : ℝ) ≤ m
          rw [he]
          exact (localBound r hr).trans (hsmall r hr).2
        · simp [maxW, Finset.not_nonempty_iff_eq_empty.mp hn, hm]
      have hbmax := mul_le_mul_of_nonneg_left hmax (show (0 : ℝ) ≤ b by positivity)
      have henv := envelope hb R W hRN hsep (fun _ _ => le_rfl)
      change (V b N : ℝ) ≤ (outside N R : ℝ) + (R.card : ℝ) +
        (1/2 : ℝ) * (((∑ r ∈ R, W r : ℕ) : ℝ) + b*maxW W R) at henv
      linarith

theorem L_le_of_budget {rate : ℕ → ℕ → ℝ} (budget : Budget rate) (N : ℕ) :
    (L N : ℝ) ≤ rate 1 N :=
  (Nat.cast_le.mpr (erdos872_L_le_V_one N)).trans (V_le_of_budget budget N 1 le_rfl)

end OrderAudit.Weighted
end

namespace OrderAudit

/-- The exact floor inequality in the Schinzel--Szekeres cutoff dilation. -/
theorem dilation {N A X H : ℕ} (R : Finset ℕ) (hr : ∀ r ∈ R, 0 < r)
    (hx : A*X ≤ N) (partition : H + ∑ r ∈ R, X/r = X) :
    N - ∑ r ∈ R, N/r ≤ N-A*X + A*H := by
  have h : A * (∑ r ∈ R, X/r) ≤ ∑ r ∈ R, N/r := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r hR
    apply (Nat.le_div_iff_mul_le (hr r hR)).mpr
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left A (Nat.div_mul_le_self X r)).trans hx
  have hp := congrArg (A * ·) partition
  simp only [Nat.mul_add] at hp
  omega

end OrderAudit

/-! The actual minimal self-rough roots, disjoint quotient cones, and exact
finite dilation, with no prime-distribution hypothesis. -/

noncomputable section
namespace OrderAudit.Roots
open Erdos872.PartsIDisproof

def tags (N : ℕ) : Finset ℕ :=
  (Finset.Icc 2 N).filter (fun r => ∀ p ∈ r.primeFactors, N/r < p)

def roots (N : ℕ) : Finset ℕ := minimalRoots (tags N)

theorem tag_facts {N r : ℕ} (hr : r ∈ tags N) :
    2 ≤ r ∧ r ≤ N ∧ ∀ p : ℕ, p.Prime → p ∣ r → N/r < p := by
  obtain ⟨h, ht⟩ := Finset.mem_filter.mp hr
  obtain ⟨h2, hn⟩ := Finset.mem_Icc.mp h
  exact ⟨h2, hn, fun p hp hd => ht p (Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩)⟩

theorem separated (N : ℕ) : ∀ r ∈ roots N, ∀ s ∈ roots N, r ≠ s → N < Nat.lcm r s :=
  fun _ hr _ hs hne => minimalRoots_lcm_gt
    (fun t ht => ⟨by have := (tag_facts ht).1; omega, (tag_facts ht).2.2⟩) hr hs hne

theorem geometry (N : ℕ) : roots N ⊆ Finset.Icc 1 N ∧
    (∀ r ∈ roots N, ∀ s ∈ roots N, r ≠ s → N < Nat.lcm r s) ∧
    (∀ r ∈ roots N, N/r < N) := by
  refine ⟨fun r hr => ?_, separated N, fun r hr => ?_⟩
  · obtain ⟨h2, hn, _⟩ := tag_facts (minimalRoots_subset _ hr)
    exact Finset.mem_Icc.mpr ⟨by omega, hn⟩
  · obtain ⟨h2, hn, _⟩ := tag_facts (minimalRoots_subset _ hr)
    exact Nat.div_lt_self (by omega) (by omega)

theorem quotient_le_sqrt {N r : ℕ} (hr : r ∈ roots N) : N/r ≤ Nat.sqrt N := by
  obtain ⟨h2, hn, ht⟩ := tag_facts (minimalRoots_subset _ hr)
  obtain ⟨p, hp, hpr⟩ := Nat.exists_prime_and_dvd (show r ≠ 1 by omega)
  have hq := (ht p hp hpr).le.trans (Nat.le_of_dvd (by omega) hpr)
  exact Nat.le_sqrt.mpr ((Nat.mul_le_mul_left (N/r) hq).trans (Nat.div_mul_le_self N r))

theorem partition {N : ℕ} (R : Finset ℕ) (hpos : ∀ r ∈ R, 1 ≤ r)
    (sep : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → N < Nat.lcm r s) :
    Weighted.outside N R + ∑ r ∈ R, N/r = N := by
  let I := Finset.Icc 1 N
  let cones := fun r => I.filter (r ∣ ·)
  have hd : Set.PairwiseDisjoint (R : Set ℕ) cones := by
    intro r hr s hs hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨hxI, hx'⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx1, hxN⟩ := Finset.mem_Icc.mp hxI
    exact minimalRoots_cone_incomparable sep hr hs hne hx' (Finset.mem_filter.mp hy).2
      hxN hx1 (dvd_refl x)
  have hcard : (R.biUnion cones).card = ∑ r ∈ R, N/r := by
    rw [Finset.card_biUnion hd]
    exact Finset.sum_congr rfl fun r hr => card_cone_eq_div (hpos r hr)
  have hs : R.biUnion cones ⊆ I := by
    intro x hx
    obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp h).1
  have hcomp : I.filter (fun x => ∀ r ∈ R, ¬r ∣ x) = I \ R.biUnion cones := by
    ext x
    simp [cones]
    tauto
  change (I.filter (fun x => ∀ r ∈ R, ¬r ∣ x)).card + _ = N
  rw [hcomp, ← hcard, Finset.card_sdiff_add_card_eq_card hs]
  simp [I]

/-- Exact finite version of the CDF dilation,
stated for the actual roots and counting all small-quotient points. -/
theorem cutoff (N A : ℕ) :
    ((Finset.Icc 1 N).filter (fun x => ∀ r ∈ roots N, r ∣ x → N/r < A)).card
      ≤ N-A*(N/A) + A*Weighted.outside (N/A) (roots N) := by
  let X := N/A
  let R := (roots N).filter (· ≤ X)
  have hXR : X ≤ N := Nat.div_le_self _ _
  have hAX : A*X ≤ N := by simpa [X, Nat.mul_comm] using Nat.div_mul_le_self N A
  have sub : R ⊆ roots N := Finset.filter_subset _ _
  have hpos : ∀ r ∈ R, 1 ≤ r := fun r hr =>
    (Finset.mem_Icc.mp ((geometry N).1 (sub hr))).1
  have sep : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → N < Nat.lcm r s :=
    fun _ hr _ hs => separated N _ (sub hr) _ (sub hs)
  have pN := partition R hpos sep
  have pX := partition R hpos (fun r hr s hs hne => hXR.trans_lt (sep r hr s hs hne))
  have hsame : Weighted.outside X R = Weighted.outside X (roots N) := by
    unfold Weighted.outside
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨hx, fun r hr hd => h r (Finset.mem_filter.mpr
        ⟨hr, (Nat.le_of_dvd hx.1 hd).trans hx.2⟩) hd⟩
    · rintro ⟨hx, h⟩
      exact ⟨hx, fun r hr => h r (sub hr)⟩
  have hlow : (Finset.Icc 1 N).filter (fun x => ∀ r ∈ roots N, r ∣ x → N/r < A)
      ⊆ (Finset.Icc 1 N).filter (fun x => ∀ r ∈ R, ¬ r ∣ x) := by
    intro x hx
    obtain ⟨hxN, hh⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hxN, fun r hr hd => ?_⟩
    have hqr := hh r (sub hr) hd
    have hrX := (Finset.mem_filter.mp hr).2
    have hbig := (Nat.le_div_iff_mul_le (hpos r hr)).mpr ((Nat.mul_le_mul_left A hrX).trans hAX)
    omega
  have h1 := Finset.card_le_card hlow
  change _ ≤ Weighted.outside N R at h1
  have h2 := OrderAudit.dilation R hpos hAX pX
  rw [hsame] at h2
  change _ ≤ N-A*X + A*Weighted.outside X (roots N)
  omega

end OrderAudit.Roots
end

/-! ### Upstream module `Erdos872/Cover.lean` -/

/-! A pointwise obstruction to missing every minimal self-rough root. -/

noncomputable section
namespace OrderAudit.Elementary
open _root_.Finset _root_.Real Roots Erdos872.PartsIDisproof

def missing (N X : ℕ) :=
  (Icc 1 X).filter (fun n => ∀ r ∈ roots N, ¬ r ∣ n)

def loss (N : ℕ) (P : Finset ℕ) (n : ℕ) : ℝ :=
  scale N - ∑ p ∈ factors P n, log p

lemma subprod_dvd {P : Finset ℕ} {n : ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ∣ n) :
    ∏ p ∈ P, p ∣ n :=
  prod_primes_dvd _ (fun p hp => (hP p hp).1.prime) (fun p hp => (hP p hp).2)

lemma log_subprod {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    log ((∏ p ∈ P, p : ℕ) : ℝ) = ∑ p ∈ P, log p := by
  rw [Nat.cast_prod, log_prod (fun p hp => by exact_mod_cast (hP p hp).ne_zero)]

lemma loss_nonneg {N n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ N) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) : 0 ≤ loss N P n := by
  have hS (p) (hp : p ∈ factors P n) : p.Prime ∧ p ∣ n :=
    ⟨hP p (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
  have hd := (Nat.le_of_dvd h1 (subprod_dvd hS)).trans hn
  have hpos : 0 < ∏ p ∈ factors P n, p := prod_pos (fun p hp => (hS p hp).1.pos)
  have he := log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hd : (↑_ : ℝ) ≤ ↑N)
  rw [log_subprod (fun p hp => (hS p hp).1)] at he
  unfold loss scale
  linarith

private lemma least_prime_bound {N X n : ℕ} (hX : X ≤ N) (hn : n ∈ missing N X)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ∣ n) (hne : P.Nonempty) :
    log (P.min' hne) + ∑ p ∈ P, log p ≤ log N := by
  let p := P.min' hne
  let d := ∏ q ∈ P, q
  have hp := hP p (min'_mem _ _)
  obtain ⟨hnI, hmiss⟩ := mem_filter.mp hn
  obtain ⟨hn1, hnX⟩ := mem_Icc.mp hnI
  have hd : d ∣ n := subprod_dvd hP
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hn1
  have hdN := (Nat.le_of_dvd hn1 hd).trans (hnX.trans hX)
  have hd2 : 2 ≤ d := hp.1.two_le.trans (Nat.le_of_dvd hdpos
    (dvd_prod_of_mem id (min'_mem P hne)))
  have hle : p * d ≤ N := by
    by_contra! h
    have ht : d ∈ tags N := by
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hd2, hdN⟩, ?_⟩
      intro q hq
      obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
      obtain ⟨a, ha, hqa⟩ := (hqp.prime.dvd_finsetProd_iff id).mp hqd
      have he : q = a := (Nat.prime_dvd_prime_iff_eq hqp (hP a ha).1).mp hqa
      subst q
      exact ((Nat.div_lt_iff_lt_mul hdpos).mpr h).trans_le (min'_le _ _ ha)
    obtain ⟨r, hr, hrd⟩ := exists_minimalRoot_dvd
      (fun t ht => le_trans (by decide : 1 ≤ 2) (tag_facts ht).1) ht
    exact hmiss r hr (hrd.trans hd)
  have he := log_le_log (Nat.cast_pos.mpr (Nat.mul_pos hp.1.pos hdpos))
    (Nat.cast_le.mpr hle : (↑_ : ℝ) ≤ ↑N)
  rw [Nat.cast_mul, log_mul (by exact_mod_cast hp.1.ne_zero) (by positivity),
    log_subprod (fun q hq => (hP q hq).1)] at he
  exact he

theorem doubling {N X n : ℕ} (hX : X ≤ N) (hn : n ∈ missing N X)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ∣ n) :
    scale N ≤ (scale N - ∑ p ∈ P, log p) * 2 ^ P.card := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases hne : P.Nonempty
    · let p := P.min' hne
      have hp : p ∈ P := min'_mem _ _
      have h := ih (P.erase p) (erase_ssubset hp)
        (fun q hq => hP q (mem_of_mem_erase hq))
      have hl : log p + ∑ q ∈ P, log q ≤ log N := least_prime_bound hX hn hP hne
      have hs := add_sum_erase P (fun q : ℕ => log q) hp
      refine h.trans ?_
      conv_rhs =>
        rw [← card_erase_add_one hp, pow_succ, ← mul_assoc, mul_right_comm]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      unfold scale
      linarith
    · simp [not_nonempty_iff_eq_empty.mp hne]

end OrderAudit.Elementary
end

/-! An elementary, uniform power saving for the uncovered set on the dilated board. -/

noncomputable section
namespace OrderAudit.Elementary
open _root_.Finset _root_.Real Roots

def ReciprocalEstimate (C : ℝ) : Prop :=
  ∀ X A : ℕ, 1 ≤ A → A ≤ X →
    (∑ p ∈ band X A, (1:ℝ)/p) ≤ log (scale X / scale A) + C

def LossEstimate (C : ℝ) : Prop :=
  ∀ X A : ℕ, 1 ≤ A → A ≤ X →
    (∑ n ∈ Icc 1 X, (log X - ∑ p ∈ factors (band X A) n, log p)) ≤ C * X * scale A

def CoverEstimate (C : ℝ) : Prop :=
  ∀ N A : ℕ, 1 ≤ A → A ≤ N/A →
    ((missing N (N/A)).card : ℝ) * (scale N / scale A) ^ delta ≤ C * (N/A : ℕ)

lemma scale_compare {N A : ℕ} (hA : 1 ≤ A) (h : A ≤ N/A) :
    scale N ≤ log (N/A : ℕ) + 2 * scale A := by
  let X := N / A
  have hX : 1 ≤ X := hA.trans h
  have hXN : X ≤ N := Nat.div_le_self _ _
  have hN : 1 ≤ N := hX.trans hXN
  have hineq : N ≤ 2 * X * A :=
    (Nat.lt_mul_div_succ N hA).le.trans (by
      rw [mul_comm A]
      exact Nat.mul_le_mul_right A (by dsimp [X]; omega))
  have hl := log_le_log (Nat.cast_pos.mpr hN)
    (Nat.cast_le.mpr hineq : (N : ℝ) ≤ ↑(2 * X * A))
  push_cast at hl
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at hl
  have ha' := log_nonneg (show (1:ℝ) ≤ A by exact_mod_cast hA)
  have ht := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  change scale N ≤ log (X : ℝ) + 2 * scale A
  unfold scale
  linarith

theorem cover {C D : ℝ} (hC : ReciprocalEstimate C) (hD : LossEstimate D) :
    CoverEstimate (D + 2 + exp (3/10 * C)) := by
  intro N A hA h
  let X := N/A
  let R := scale N / scale A
  let P := band X A
  have hX : 1 ≤ X := hA.trans h
  have hXN : X ≤ N := Nat.div_le_self _ _
  have hP : ∀ p ∈ P, p.Prime := fun _ hp => (mem_filter.mp hp).2
  have ha := scale_pos A
  have hR : 1 ≤ R := (one_le_div ha).mpr (scale_mono hA (h.trans hXN))
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hl (n : ℕ) (hn : n ∈ Icc 1 X) : 0 ≤ loss N P n :=
    loss_nonneg (mem_Icc.mp hn).1 ((mem_Icc.mp hn).2.trans hXN) hP
  have hsum :
      (∑ n ∈ Icc 1 X, loss N P n / scale A) ≤ (D + 2) * X := by
    rw [← sum_div, div_le_iff₀ ha]
    have step (n : ℕ) (_ : n ∈ Icc 1 X) :
        loss N P n ≤ (log X - ∑ p ∈ factors P n, log p) + 2 * scale A := by
      unfold loss
      linarith [show scale N ≤ log X + 2 * scale A from scale_compare hA h]
    refine (sum_le_sum step).trans ?_
    rw [sum_add_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul]
    simp only [Nat.add_sub_cancel]
    have he : (∑ n ∈ Icc 1 X, (log X - ∑ p ∈ factors P n, log p)) ≤ D * X * scale A :=
      hD X A hA h
    linarith
  have hm :
      (∑ n ∈ Icc 1 X, rank P n / R ^ (3/10 : ℝ)) ≤ exp (3/10 * C) * X := by
    rw [← sum_div, div_le_iff₀ (by positivity : 0 < R ^ (3/10 : ℝ))]
    have he : (∑ p ∈ P, (1:ℝ)/p) ≤ log R + C := by
      refine (hC X A hA h).trans (add_le_add_left ?_ _)
      exact log_le_log (div_pos (scale_pos X) ha)
        (div_le_div_of_nonneg_right (scale_mono hX hXN) ha.le)
    refine (rank_moment P hP X).trans ?_
    rw [rpow_def_of_pos hR0, mul_right_comm, ← exp_add, mul_comm _ (X : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact exp_le_exp.mpr (by linarith)
  have hstep (n : ℕ) (hn : n ∈ missing N X) :
      R ^ delta ≤ loss N P n / scale A + rank P n / R ^ (3/10 : ℝ) := by
    have hx := (mem_filter.mp hn).1
    apply rank_or_loss hR (div_nonneg (hl n hx) ha.le)
    have he := doubling hXN hn (factors P n) (fun _ hp =>
      ⟨hP _ (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right he ha.le
  calc
    _ = ∑ _n ∈ missing N X, R ^ delta := by simp [R, X]
    _ ≤ ∑ n ∈ Icc 1 X, (loss N P n / scale A + rank P n / R ^ (3/10 : ℝ)) :=
      (sum_le_sum hstep).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun n hn _ => add_nonneg (div_nonneg (hl n hn) ha.le)
          (div_nonneg (rank_nonneg P n) (by positivity))))
    _ ≤ _ := by
      rw [sum_add_distrib, add_mul]
      exact add_le_add hsum hm

end OrderAudit.Elementary
end

/-! Dilation gives a power-law tail for the root-cone measure, hence a small moment. -/

noncomputable section
namespace OrderAudit.Elementary
open _root_.Finset _root_.Real Roots

def low (N A : ℕ) := (Icc 1 N).filter (fun n => ∀ r ∈ roots N, r ∣ n → N / r < A)

lemma scale_le {n : ℕ} (hn : 1 ≤ n) : scale n ≤ n := by
  unfold scale
  linarith [log_le_sub_one_of_pos (Nat.cast_pos.mpr hn : 0 < (n:ℝ))]

lemma weak_power {t : ℝ} (ht : 1 ≤ t) : t ^ delta ≤ t := by
  simpa using rpow_le_rpow_of_exponent_le ht (show delta ≤ 1 by norm_num [delta])

lemma low_bound {C : ℝ} (hC : 1 ≤ C) (hh : CoverEstimate C) {N A : ℕ}
    (hA : 1 ≤ A) (hn : A ≤ N) :
    ((low N A).card : ℝ) * (scale N / scale A) ^ delta ≤ (C + 3) * N := by
  have ha := scale_pos A
  have hR : 1 ≤ scale N / scale A := (one_le_div ha).mpr (scale_mono hA hn)
  have hR0 := zero_lt_one.trans_le hR
  let X := N / A
  by_cases h : A ≤ X
  · have hX : 1 ≤ X := hA.trans h
    have hrem : (low N A).card ≤ A + A * (missing N X).card := by
      refine (cutoff N A).trans (Nat.add_le_add_right ?_ _)
      have hr := Nat.mod_lt N hA
      have hx := Nat.mod_add_div N A
      omega
    have hAX : (A : ℝ) * X ≤ N := by
      exact_mod_cast (show A * X ≤ N by rw [mul_comm]; exact Nat.div_mul_le_self _ _)
    have hs : (scale N / scale A) ^ delta ≤ 3 * X := by
      refine (weak_power hR).trans ((div_le_self (scale_pos N).le (scale_one A)).trans ?_)
      have hl : scale N ≤ log X + 2 * scale A := scale_compare hA h
      have hg := (scale_le hA).trans (Nat.cast_le.mpr h : (A:ℝ) ≤ X)
      have hx := scale_le hX
      unfold scale at *
      linarith
    have hl := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hrem : ((low N A).card : ℝ) ≤ ↑(A + A * (missing N X).card))
      (rpow_nonneg hR0.le delta)
    push_cast at hl
    have hu : ((missing N X).card : ℝ) * (scale N / scale A) ^ delta ≤ C * X := hh N A hA h
    linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) A),
      mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) A),
      mul_le_mul_of_nonneg_left hAX (show 0 ≤ C by linarith)]
  · have hAA : N < A * A := (Nat.div_lt_iff_lt_mul hA).mp (lt_of_not_ge h)
    have hscale : scale N / scale A ≤ 2 := by
      have hs := scale_mono (hA.trans hn) hAA.le
      unfold scale at hs
      rw [Nat.cast_mul, log_mul (by positivity) (by positivity)] at hs
      apply (div_le_iff₀ ha).mpr
      unfold scale
      linarith
    have hsize : ((low N A).card : ℝ) ≤ N := by
      exact_mod_cast (show (low N A).card ≤ N from
        (card_le_card (filter_subset _ _)).trans (by simp))
    calc
      _ ≤ (N : ℝ) * 2 := mul_le_mul hsize ((weak_power hR).trans hscale)
        (by positivity) (by positivity)
      _ ≤ _ := by nlinarith [Nat.cast_nonneg (α := ℝ) N]

lemma number_partition (N : ℕ) :
    (Weighted.outside N (roots N) : ℝ) + ∑ r ∈ roots N, ((N/r : ℕ) : ℝ) = N := by
  exact_mod_cast (partition (roots N)
    (fun r hr => (mem_Icc.mp ((geometry N).1 hr)).1) (separated N))

lemma low_partition (N A : ℕ) :
    (Weighted.outside N (roots N) : ℝ) +
      ∑ r ∈ roots N with N / r < A, ((N/r : ℕ) : ℝ) = (low N A).card := by
  let R := (roots N).filter (fun r => ¬ N/r < A)
  have hsub : R ⊆ roots N := filter_subset _ _
  have hlow : (low N A).card = Weighted.outside N R := by
    unfold low Weighted.outside
    congr 1
    ext n
    simp only [R, mem_filter]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · exact fun h r hr hd => hr.2 (h r hr.1 hd)
    · intro h r hr hd
      exact of_not_not fun hq => h r ⟨hr, hq⟩ hd
  have hp := partition (N := N) R (fun r hr => (mem_Icc.mp ((geometry N).1 (hsub hr))).1)
    (fun r hr s hs => separated N _ (hsub hr) _ (hsub hs))
  have hp' := partition (N := N) (roots N)
    (fun r hr => (mem_Icc.mp ((geometry N).1 hr)).1) (separated N)
  have hs := sum_filter_add_sum_filter_not (roots N) (fun r => N/r < A) (fun r => N/r)
  have he : Weighted.outside N (roots N) + ∑ r ∈ roots N with N/r < A, N/r =
      (low N A).card := by
    dsimp [R] at hp hlow
    omega
  exact_mod_cast he

lemma outside_bound {C : ℝ} (hC : 1 ≤ C) (hh : CoverEstimate C) {N : ℕ}
    (hN : 1 ≤ N) :
    (Weighted.outside N (roots N) : ℝ) * (scale N) ^ delta ≤ (C + 3) * N := by
  have hb := low_bound hC hh (show 1 ≤ (1:ℕ) by decide) hN
  rw [show scale 1 = 1 by simp [scale], div_one, ← low_partition] at hb
  exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
    (sum_nonneg (fun _ _ => Nat.cast_nonneg _))) (rpow_nonneg (scale_pos N).le _)) hb

lemma quotient_one {N r : ℕ} (hr : r ∈ roots N) : 1 ≤ N/r := by
  obtain ⟨h1, h2⟩ := mem_Icc.mp ((geometry N).1 hr)
  exact Nat.div_pos h2 h1

lemma root_tail {C : ℝ} (hC : 1 ≤ C) (hh : CoverEstimate C) (N : ℕ)
    (t : ℝ) (ht : 1 ≤ t) :
    (∑ r ∈ roots N with t ≤ scale N / scale (N/r), ((N/r : ℕ) : ℝ)) * t ^ delta ≤
      (2 * (C + 3)) * N := by
  let S := (roots N).filter (fun r => t ≤ scale N / scale (N/r))
  by_cases hS : S.Nonempty
  · obtain ⟨p, hp, hm⟩ := exists_max_image S (fun r => N/r) hS
    obtain ⟨hp', htp⟩ := mem_filter.mp hp
    let q := N / p
    have hq : 1 ≤ q := quotient_one hp'
    have hqn : q+1 ≤ N := (geometry N).2.2 p hp'
    have hsub : S ⊆ (roots N).filter (fun r => N/r < q + 1) :=
      fun r hr => mem_filter.mpr ⟨(mem_filter.mp hr).1, Nat.lt_succ_of_le (hm r hr)⟩
    have hcard : (∑ r ∈ S, ((N/r : ℕ) : ℝ)) ≤ (low N (q+1)).card := by
      rw [← low_partition]
      exact le_add_of_nonneg_of_le (Nat.cast_nonneg _) (sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => Nat.cast_nonneg _))
    have hscale : scale (q+1) ≤ 2 * scale q := by
      have hs := scale_mono (Nat.succ_pos q) (show q+1 ≤ 2*q by omega)
      unfold scale at *
      rw [Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num) (by positivity)] at hs
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
        log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast hq)]
    have ht' : t ≤ 2 * (scale N / scale (q+1)) := by
      have hq0 := scale_pos q
      have hq1 := scale_pos (q+1)
      have hn := scale_pos N
      have htq : t ≤ scale N / scale q := htp
      refine htq.trans ?_
      rw [← mul_div_assoc, div_le_div_iff₀ hq0 hq1]
      nlinarith
    have hpw : t ^ delta ≤ 2 * (scale N / scale (q+1)) ^ delta := by
      refine (rpow_le_rpow (zero_le_one.trans ht) ht' delta_pos.le).trans ?_
      have hpos := div_pos (scale_pos N) (scale_pos (q+1))
      rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) hpos.le]
      exact mul_le_mul_of_nonneg_right (weak_power (by norm_num)) (by positivity)
    have hlo := low_bound hC hh (Nat.succ_pos q) hqn
    exact (mul_le_mul hcard hpw (by positivity) (by positivity)).trans (by linarith)
  · rw [show (roots N).filter (fun r => t ≤ scale N / scale (N/r)) = ∅
      from not_nonempty_iff_eq_empty.mp hS, sum_empty, zero_mul]
    positivity

def weight (c : ℝ) (N : ℕ) := (N : ℝ) / (scale N) ^ c

theorem moments (hh : CoverEstimate 44) {c : ℝ} (hc : c ≤ 1/2500)
    (N : ℕ) : (∑ r ∈ roots N, weight c (N/r)) ≤ (6/5 : ℝ) * weight c N := by
  have ht := root_tail (by norm_num : (1:ℝ) ≤ 44) hh N
  rw [show (2:ℝ) * (44 + 3) = 94 by norm_num] at ht
  have hi := small_moment hc (roots N) (fun r => ((N/r : ℕ) : ℝ)) (fun r => scale N / scale (N/r))
    N (by positivity) (fun r _ => by positivity)
    (fun r hr => (one_le_div (scale_pos _)).mpr (scale_mono (quotient_one hr)
      (Nat.div_le_self _ _)))
    (le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _)) (number_partition N).le)
    ht
  unfold weight
  rw [← mul_div_assoc, le_div_iff₀ (rpow_pos_of_pos (scale_pos _) _), sum_mul]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) hi
  intro r _
  rw [div_rpow (scale_pos _).le (scale_pos _).le]
  ring

end OrderAudit.Elementary
end

/-! ### Upstream module `Erdos872/LogLoss.lean` -/

/-! Average log loss from discarding small primes and extra powers. -/

namespace OrderAudit.Elementary

noncomputable section

open _root_.Finset _root_.Real

private theorem factorialLog_eq (X : ℕ) :
    log (X.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE X, (X.factorial.factorization p : ℝ) * log p := by
  have h : X.factorial.primeFactors = Nat.primesLE X := by
    ext p
    constructor
    · intro hp
      obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
      exact Nat.mem_primesLE.mpr ⟨(Nat.Prime.dvd_factorial hprime).mp hdvd, hprime⟩
    · intro hp
      obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp
      exact Nat.mem_primeFactors.mpr
        ⟨hprime, (Nat.Prime.dvd_factorial hprime).mpr hle, Nat.factorial_ne_zero _⟩
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization, h]

private theorem factorialMultiplicity_bounds (X : ℕ) {p : ℕ} (hp : p.Prime) :
    X / p ≤ X.factorial.factorization p ∧
      X.factorial.factorization p ≤ X / p + (X / p) / (p - 1) := by
  let b := Nat.log p X + 1
  have hb : Nat.log p X < b + 1 := by dsimp [b]; omega
  have hb' : 1 < b + 1 := by dsimp [b]; omega
  rw [Nat.factorization_factorial hp hb, Finset.sum_eq_sum_Ico_succ_bot hb', pow_one]
  refine ⟨Nat.le_add_right _ _, Nat.add_le_add_left ?_ _⟩
  rw [← Finset.sum_Ico_add' (fun i : ℕ => X / p ^ i) 1 b 1]
  simp_rw [pow_succ', ← Nat.div_div_eq_div_mul]
  exact Nat.geom_sum_Ico_le hp.two_le _ _

private theorem sumMultiples (X p : ℕ) (a : ℝ) :
    (∑ n ∈ Finset.Icc 1 X, if p ∣ n then a else 0) = ((X / p : ℕ) : ℝ) * a := by
  induction X with
  | zero => simp
  | succ X ih =>
    rw [sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le X)), ih,
      Nat.succ_div, Nat.cast_add, add_mul]
    by_cases hd : p ∣ X + 1 <;> simp [hd]

private theorem largePrimeLog_eq (X K : ℕ) :
    (∑ n ∈ Finset.Icc 1 X,
      ∑ p ∈ ((Finset.Ioc K X).filter Nat.Prime).filter (· ∣ n), log p) =
      ∑ p ∈ (Finset.Ioc K X).filter Nat.Prime, ((X / p : ℕ) : ℝ) * log p := by
  calc
    _ = ∑ n ∈ Finset.Icc 1 X,
        ∑ p ∈ (Finset.Ioc K X).filter Nat.Prime, if p ∣ n then log p else 0 := by
      exact Finset.sum_congr rfl fun n _ => Finset.sum_filter ..
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => sumMultiples X p (log p)

private theorem primeFirst_split (X K : ℕ) (hKX : K ≤ X) (f : ℕ → ℝ) :
    ∑ p ∈ Nat.primesLE X, f p =
      (∑ p ∈ Nat.primesLE K, f p) + ∑ p ∈ (Ioc K X).filter Nat.Prime, f p := by
  have hlo : (Nat.primesLE X).filter (· ≤ K) = Nat.primesLE K := by
    ext p
    simp only [mem_filter, Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hKX, h.2⟩, h.1⟩⟩
  have hhi : (Nat.primesLE X).filter (fun p => ¬ p ≤ K) = (Ioc K X).filter Nat.Prime := by
    ext p
    simp only [mem_filter, Nat.mem_primesLE, mem_Ioc, not_le]
    exact ⟨fun h => ⟨⟨h.2, h.1.1⟩, h.1.2⟩, fun h => ⟨⟨h.1.2, h.2⟩, h.1.1⟩⟩
  rw [← hlo, ← hhi, Finset.sum_filter_add_sum_filter_not]

theorem primeLogRatio_bound (K : ℕ) (hK : 1 ≤ K) :
    (∑ p ∈ Nat.primesLE K, log p / (p : ℝ)) ≤ 2 * log K := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hterm (p : ℕ) (hp : p ∈ Nat.primesLE K) :
      (K : ℝ) * (log p / (p : ℝ)) ≤ 2 * ((K.factorial.factorization p : ℝ) * log p) := by
    obtain ⟨hpK, hp'⟩ := Nat.mem_primesLE.mp hp
    have hq : 1 ≤ K / p := Nat.div_pos hpK hp'.pos
    have hk : K ≤ (2 * K.factorial.factorization p) * p := calc
      K ≤ p * (K / p + 1) := (Nat.lt_mul_div_succ K hp'.pos).le
      _ ≤ p * (2 * K.factorial.factorization p) := by
        apply Nat.mul_le_mul_left
        have hf := (factorialMultiplicity_bounds K hp').1
        omega
      _ = _ := Nat.mul_comm _ _
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp'.pos
    have hn : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp'.one_le)
    have hk' : (K : ℝ) / p ≤ 2 * (K.factorial.factorization p : ℝ) := by
      apply (div_le_iff₀ hpR).mpr
      exact_mod_cast hk
    calc
      _ = ((K : ℝ) / p) * log p := by ring
      _ ≤ (2 * (K.factorial.factorization p : ℝ)) * log p :=
        mul_le_mul_of_nonneg_right hk' hn
      _ = _ := by ring
  have hfac : log (K.factorial : ℝ) ≤ (K : ℝ) * log K := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow K)
  apply (mul_le_mul_iff_of_pos_left hK').mp
  calc
    (K : ℝ) * (∑ p ∈ Nat.primesLE K, log p / (p : ℝ))
        ≤ ∑ p ∈ Nat.primesLE K, 2 * ((K.factorial.factorization p : ℝ) * log p) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum hterm
    _ = 2 * log (K.factorial : ℝ) := by rw [factorialLog_eq, Finset.mul_sum]
    _ ≤ (K : ℝ) * (2 * log K) := by linarith

private theorem smallPrimeLog_bound (X K : ℕ) (hK : 1 ≤ K) :
    (∑ p ∈ Nat.primesLE K, ((X / p : ℕ) : ℝ) * log p) ≤ X * (2 * log K) := by
  calc
    _ ≤ ∑ p ∈ Nat.primesLE K, (X : ℝ) * (log p / (p : ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp' := (Nat.mem_primesLE.mp hp).2
      have hn : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp'.one_le)
      calc
        ((X / p : ℕ) : ℝ) * log p ≤ ((X : ℝ) / p) * log p :=
          mul_le_mul_of_nonneg_right Nat.cast_div_le hn
        _ = _ := by ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (primeLogRatio_bound K hK) (by positivity)

private theorem primePowerWeight_bound {p : ℕ} (hp : p.Prime) :
    log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 4 * (p : ℝ) ^ (-(3 / 2) : ℝ) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hden : (p : ℝ) ^ 2 ≤ 2 * ((p : ℝ) * ((p : ℝ) - 1)) := by
    nlinarith [mul_nonneg hp0.le (sub_nonneg.mpr hp2)]
  calc
    _ ≤ ((p : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((p : ℝ) * ((p : ℝ) - 1)) :=
      div_le_div_of_nonneg_right (Real.log_le_rpow_div hp0.le (by norm_num)) (by positivity)
    _ = 4 * ((p : ℝ) ^ (1 / 2 : ℝ) / (2 * ((p : ℝ) * ((p : ℝ) - 1)))) := by
      field_simp [hp0.ne', hp1.ne']
      ring
    _ ≤ 4 * ((p : ℝ) ^ (1 / 2 : ℝ) / (p : ℝ) ^ 2) := by gcongr
    _ = _ := by
      rw [← Real.rpow_two, ← Real.rpow_sub hp0]
      norm_num

private theorem factorialPrimeWeight_bound (X : ℕ) {p : ℕ} (hp : p.Prime) :
    (X.factorial.factorization p : ℝ) * log p ≤
      ((X / p : ℕ) : ℝ) * log p + X * (4 * (p : ℝ) ^ (-(3 / 2) : ℝ)) := by
  have hl : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hfac : (X.factorial.factorization p : ℝ) ≤
      ((X / p : ℕ) : ℝ) + (((X / p) / (p - 1) : ℕ) : ℝ) := by
    exact_mod_cast (factorialMultiplicity_bounds X hp).2
  have htail : (((X / p) / (p - 1) : ℕ) : ℝ) ≤
      (X : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := calc
    _ ≤ ((X / p : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    _ ≤ ((X : ℝ) / p) / ((p - 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right Nat.cast_div_le (by positivity)
    _ = _ := by rw [Nat.cast_sub hp.one_le, Nat.cast_one, div_div]
  calc
    _ ≤ (((X / p : ℕ) : ℝ) + (X : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * log p :=
      mul_le_mul_of_nonneg_right (hfac.trans (add_le_add le_rfl htail)) hl
    _ = ((X / p : ℕ) : ℝ) * log p + X * (log p / ((p : ℝ) * ((p : ℝ) - 1))) := by ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (primePowerWeight_bound hp)
      (Nat.cast_nonneg X))

theorem log_loss (X K : ℕ) (hK : 1 ≤ K) (hKX : K ≤ X) :
    (∑ n ∈ Finset.Icc 1 X,
      (Real.log X - ∑ p ∈ ((Finset.Ioc K X).filter Nat.Prime).filter (· ∣ n), Real.log p)) ≤
      (3 + 4 * (∑' p : ℕ, (p : ℝ) ^ (-(3 / 2) : ℝ))) * X * (1 + Real.log K) := by
  let w : ℕ → ℝ := fun p => (p : ℝ) ^ (-(3 / 2) : ℝ)
  let D : ℝ := ∑' p, w p
  have hw (p : ℕ) : 0 ≤ w p := by dsimp [w]; positivity
  have hsum : Summable w := Real.summable_nat_rpow.mpr (by norm_num)
  have hD : 0 ≤ D := tsum_nonneg hw
  have hX : 1 ≤ X := hK.trans hKX
  have hlogK : 0 ≤ log (K : ℝ) := log_nonneg (by exact_mod_cast hK)
  have hlogX : 0 ≤ log (X : ℝ) := log_nonneg (by exact_mod_cast hX)
  have hπ : 0 ≤ log (2 * π) := log_nonneg (by linarith [Real.pi_gt_three])
  have hlower : (X : ℝ) * log X - X ≤ log (X.factorial : ℝ) := by
    have hs := Stirling.le_log_factorial_stirling (n := X) (by omega)
    linarith
  let f : ℕ → ℝ := fun p => ((X / p : ℕ) : ℝ) * log p
  have hupper : log (X.factorial : ℝ) ≤
      (∑ p ∈ Nat.primesLE X, f p) + X * (4 * D) := calc
    _ = ∑ p ∈ Nat.primesLE X, (X.factorial.factorization p : ℝ) * log p :=
      factorialLog_eq X
    _ ≤ ∑ p ∈ Nat.primesLE X, (f p + X * (4 * w p)) := by
      exact sum_le_sum fun p hp => factorialPrimeWeight_bound X (Nat.mem_primesLE.mp hp).2
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hsum.sum_le_tsum (Nat.primesLE X) (fun p _ => hw p))
          (by norm_num : (0 : ℝ) ≤ 4))
        (Nat.cast_nonneg X))
  have hsplit := primeFirst_split X K hKX f
  have hsmall : (∑ p ∈ Nat.primesLE K, f p) ≤ X * (2 * log K) :=
    smallPrimeLog_bound X K hK
  rw [sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    largePrimeLog_eq]
  change (X : ℝ) * log X - (∑ p ∈ (Ioc K X).filter Nat.Prime, f p) ≤
    (3 + 4 * D) * X * (1 + log K)
  calc
    _ ≤ (X : ℝ) * (1 + 2 * log K + 4 * D) := by linarith
    _ ≤ (X : ℝ) * ((3 + 4 * D) * (1 + log K)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [mul_nonneg hD hlogK]
    _ = _ := by ring

end

end OrderAudit.Elementary

/-! ### Upstream module `Erdos872/Mertens.lean` -/

/-! A reciprocal-prime bound uniform over all bands `(A,X]`. -/

namespace OrderAudit.Elementary

noncomputable section

open _root_.Finset _root_.Real

private def mertensPrimes (X : ℕ) : Finset ℕ := (X + 1).primesBelow

private lemma mem_mertensPrimes {p X : ℕ} :
    p ∈ mertensPrimes X ↔ p.Prime ∧ p ≤ X := by
  simp [mertensPrimes, Nat.primesBelow, and_comm]

lemma mertensPSeries {s : ℝ} (hs : s < -1) :
    (∑' n : ℕ, (n : ℝ) ^ s) ≤ 1 + 1 / (-s - 1) := by
  have hsum := Real.summable_nat_rpow.mpr hs
  have hsum' := (summable_nat_add_iff 1).mpr hsum
  rw [hsum.tsum_eq_zero_add, hsum'.tsum_eq_zero_add]
  have hint :=
    AntitoneOn.tsum_comp_add_le_integral 1
      (fun x hx y _ hxy => Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (by simpa using hx))
        hxy (by linarith))
      (integrableOn_Ioi_rpow_of_lt hs (by simp))
      (fun x hx => Real.rpow_nonneg (zero_le_one.trans (by simpa using (Set.mem_Ioi.mp hx).le)) _)
  rw [Nat.cast_one, integral_Ioi_rpow_of_lt hs zero_lt_one] at hint
  simp only [Nat.cast_zero, Real.zero_rpow (by linarith : s ≠ 0), zero_add,
    Nat.cast_one, zero_add, Real.one_rpow] at *
  rw [show -s - 1 = -(s + 1) by ring, div_neg, ← neg_div]
  exact add_le_add (le_refl 1) hint

private def mertensProduct (X : ℕ) (s : ℝ) : ℝ :=
  ∏ p ∈ mertensPrimes X, (1 - (p : ℝ) ^ s)⁻¹

private lemma mertensProduct_eq (X : ℕ) {s : ℝ} (hs : s < -1) :
    mertensProduct X s = ∑' m : (X + 1).smoothNumbers, (m.val : ℝ) ^ s := by
  have hsum : Summable (fun n : ℕ => ‖(n : ℝ) ^ s‖) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      using Real.summable_nat_rpow.mpr hs
  rw [← EulerProduct.prod_primesBelow_tsum_eq_tsum_smoothNumbers
    (f := fun n : ℕ => (n : ℝ) ^ s) (by simp)
    (fun {_ _} _ => by push_cast; apply Real.mul_rpow <;> positivity) hsum]
  apply prod_congr rfl
  intro p hp
  have he (n : ℕ) : ((p ^ n : ℕ) : ℝ) ^ s = ((p : ℝ) ^ s) ^ n := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm,
      Real.rpow_mul_natCast (Nat.cast_nonneg p)]
  simp_rw [he]
  exact (tsum_geometric_of_lt_one (Real.rpow_nonneg (Nat.cast_nonneg p) s)
    (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (mem_mertensPrimes.mp hp).1.one_lt)
      (by linarith))).symm

private lemma mertensProduct_le (X : ℕ) {s : ℝ} (hs : s < -1) :
    mertensProduct X s ≤ 1 + 1 / (-s - 1) := by
  rw [mertensProduct_eq X hs]
  have hsum := Real.summable_nat_rpow.mpr hs
  exact (Summable.tsum_subtype_le _ _ (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _) hsum).trans
    (mertensPSeries hs)

private lemma mertensProduct_ge (X : ℕ) {s : ℝ} (hs : s < -1) :
    (∑ n ∈ Icc 1 X, (n : ℝ) ^ s) ≤ mertensProduct X s := by
  rw [mertensProduct_eq X hs]
  let f : (Icc 1 X : Finset ℕ) → (X + 1).smoothNumbers := fun n =>
    ⟨n.val, Nat.mem_smoothNumbers_of_lt (mem_Icc.mp n.property).1
      (Nat.lt_succ_of_le (mem_Icc.mp n.property).2)⟩
  have hf : Function.Injective f := fun a b h =>
    Subtype.ext (congrArg (fun m : (X + 1).smoothNumbers => m.val) h)
  rw [← Finset.sum_attach]
  calc
    _ = ∑ n ∈ (Icc 1 X).attach.map ⟨f, hf⟩, (n.val : ℝ) ^ s := by rw [sum_map]; rfl
    _ ≤ _ := (Real.summable_nat_rpow.mpr hs |>.comp_injective Subtype.val_injective).sum_le_tsum _
      (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n.val) s)

private lemma rpow_neg_one_sub {x d : ℝ} (hx : 0 < x) :
    x ^ (-1 - d) = x⁻¹ * exp (-(d * log x)) := by
  rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_neg_one, Real.rpow_def_of_pos hx]
  ring_nf

private lemma mertensHarmonic_ge {X : ℕ} (hX : 1 ≤ X) :
    (1 + log X) / 2 ≤ ∑ n ∈ Icc 1 X, (n : ℝ)⁻¹ := by
  have h₁ : 1 ≤ ∑ n ∈ Icc 1 X, (n : ℝ)⁻¹ := by
    simpa using single_le_sum (s := Icc 1 X) (f := fun n : ℕ => (n : ℝ)⁻¹)
      (fun n _ => by positivity) (left_mem_Icc.mpr hX)
  have h₂ := log_le_harmonic_floor (X : ℝ) (Nat.cast_nonneg X)
  simp only [Nat.floor_natCast, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
    Rat.cast_natCast] at h₂
  linarith

private lemma mertensSqSum_le (P : Finset ℕ) :
    (∑ p ∈ P, ((p : ℝ)⁻¹) ^ 2) ≤ 2 := by
  have he (n : ℕ) : ((n : ℝ)⁻¹) ^ 2 = (n : ℝ) ^ (-2 : ℝ) := by
    rw [inv_pow, Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_two]
  simp_rw [he]
  refine ((Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).sum_le_tsum P
    (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans ?_
  have h := mertensPSeries (by norm_num : (-2 : ℝ) < -1)
  norm_num at h
  simpa using h

private lemma mertensPartial {X : ℕ} (hX : 1 ≤ X) :
    log (1 + log X) - 6 ≤ (∑ p ∈ mertensPrimes X, (1 : ℝ) / p) ∧
    (∑ p ∈ mertensPrimes X, (1 : ℝ) / p) ≤ log (1 + log X) + 3 := by
  let A : ℝ := 1 + log X
  let d : ℝ := A⁻¹
  let s : ℝ := -1 - d
  let P := mertensPrimes X
  let Z := mertensProduct X s
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hxlog := Real.log_nonneg hx
  have hA : 0 < A := by dsimp [A]; linarith
  have hd : 0 < d := inv_pos.mpr hA
  have hs : s < -1 := by dsimp [s]; linarith
  have hda : d * A = 1 := inv_mul_cancel₀ hA.ne'
  have hdl : d * log X ≤ 1 := by
    calc
      _ ≤ d * A := mul_le_mul_of_nonneg_left (by dsimp [A]; linarith) hd.le
      _ = _ := hda
  have hpow (n : ℕ) (hn : 1 ≤ n) (hnX : n ≤ X) :
      (0 : ℝ) ≤ d * log n ∧ d * log n ≤ 1 := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnX' : (n : ℝ) ≤ X := by exact_mod_cast hnX
    exact ⟨mul_nonneg hd.le (Real.log_nonneg hn'),
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hnX') hd.le).trans hdl⟩
  have hZlo : exp (-1) * (A / 2) ≤ Z := by
    calc
      _ ≤ exp (-1) * ∑ n ∈ Icc 1 X, (n : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left (mertensHarmonic_ge hX) (Real.exp_nonneg _)
      _ ≤ ∑ n ∈ Icc 1 X, (n : ℝ) ^ s := by
        rw [mul_sum]
        refine sum_le_sum fun n hn => ?_
        obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
        rw [rpow_neg_one_sub (Nat.cast_pos.mpr hn₁), mul_comm (exp (-1))]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (neg_le_neg (hpow n hn₁ hn₂).2)) (by positivity)
      _ ≤ _ := mertensProduct_ge X hs
  have hZhi : Z ≤ 2 * A := by
    have h := mertensProduct_le X hs
    have he : -s - 1 = d := by dsimp [s]; ring
    rw [he, one_div, inv_inv] at h
    have hA1 : 1 ≤ A := by dsimp [A]; linarith
    linarith
  have hZ : 0 < Z := lt_of_lt_of_le (by positivity) hZlo
  have hp (p : ℕ) (hp : p ∈ P) :
      0 ≤ (p : ℝ) ^ s ∧ (p : ℝ) ^ s ≤ (p : ℝ)⁻¹ ∧ (p : ℝ)⁻¹ ≤ 1 / 2 := by
    obtain ⟨hprime, hpX⟩ := mem_mertensPrimes.mp hp
    have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
    refine ⟨by positivity, ?_, by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) hp₂⟩
    rw [rpow_neg_one_sub (by positivity)]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (hpow p hprime.one_lt.le hpX).1)) (show 0 ≤ (p : ℝ)⁻¹ by positivity)
  have hlogZ : log Z = ∑ p ∈ P, -log (1 - (p : ℝ) ^ s) := by
    unfold Z mertensProduct
    rw [Real.log_prod (fun p hp' => by
      have h := (hp p hp').2.1.trans (hp p hp').2.2
      exact inv_ne_zero (by linarith))]
    simp only [Real.log_inv, P]
  have hloglo : log A - 2 ≤ log Z := by
    have h := Real.log_le_log (by positivity) hZlo
    rw [Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp,
      Real.log_div hA.ne' (by norm_num)] at h
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hloghi : log Z ≤ log A + 1 := by
    have h := Real.log_le_log hZ hZhi
    rw [Real.log_mul (by norm_num) hA.ne'] at h
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hc : log Z ≤ (∑ p ∈ P, (p : ℝ)⁻¹) + 4 := by
    rw [hlogZ]
    calc
      _ ≤ ∑ p ∈ P, ((p : ℝ)⁻¹ + 2 * ((p : ℝ)⁻¹) ^ 2) := by
        refine sum_le_sum fun p hp' => ?_
        let z := (p : ℝ) ^ s
        let u := (p : ℝ)⁻¹
        obtain ⟨hz, hzu, hu⟩ := hp p hp'
        have ht : 0 < 1 - z := by dsimp [z]; linarith
        have he : (1 - z)⁻¹ ≤ 1 + z + 2 * z ^ 2 := by
          rw [← one_div, div_le_iff₀ ht]
          nlinarith [mul_nonneg (sq_nonneg z) (show 0 ≤ 1 - 2 * z by dsimp [z]; linarith)]
        change -log (1 - z) ≤ u + 2 * u ^ 2
        exact (show -log (1 - z) ≤ z + 2 * z ^ 2 by
          linarith [Real.one_sub_inv_le_log_of_pos ht]).trans (by
          have hzu' : z ≤ u := hzu
          have hz' : 0 ≤ z := hz
          gcongr)
      _ ≤ _ := by rw [sum_add_distrib, ← mul_sum]; linarith [mertensSqSum_le P]
  have he : (∑ p ∈ P, (p : ℝ)⁻¹) ≤ log Z + 2 := by
    rw [hlogZ]
    calc
      _ ≤ ∑ p ∈ P, (-log (1 - (p : ℝ) ^ s) + d * (log p / p)) := by
        refine sum_le_sum fun p hp' => ?_
        obtain ⟨hprime, _⟩ := mem_mertensPrimes.mp hp'
        have hzp : (p : ℝ) ^ s ≤ -log (1 - (p : ℝ) ^ s) := by
          have ht : 0 < 1 - (p : ℝ) ^ s := by linarith [(hp p hp').2.1, (hp p hp').2.2]
          linarith [Real.log_le_sub_one_of_pos ht]
        have hsup : (p : ℝ)⁻¹ ≤ (p : ℝ) ^ s + d * (log p / p) := by
          rw [rpow_neg_one_sub (by exact_mod_cast hprime.pos), div_eq_mul_inv]
          nlinarith [mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg (d * log p))
            (show 0 ≤ (p : ℝ)⁻¹ by positivity)]
        linarith
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum]
        have h := mul_le_mul_of_nonneg_left (primeLogRatio_bound X hX) hd.le
        change d * (∑ p ∈ P, log p / p) ≤ _ at h
        nlinarith
  simp only [one_div]
  exact ⟨by linarith, by linarith⟩

theorem band_reciprocal : ∀ X K : ℕ, 1 ≤ K → K ≤ X →
    (∑ p ∈ (Finset.Ioc K X).filter Nat.Prime, (1 : ℝ) / p) ≤
      Real.log ((1 + Real.log X) / (1 + Real.log K)) + 9 := by
  intro X K hK hKX
  have hX := hK.trans hKX
  have hs : mertensPrimes K ⊆ mertensPrimes X := fun p hp =>
    mem_mertensPrimes.mpr ⟨(mem_mertensPrimes.mp hp).1, (mem_mertensPrimes.mp hp).2.trans hKX⟩
  have hd : (Ioc K X).filter Nat.Prime = mertensPrimes X \ mertensPrimes K := by
    ext p
    simp only [mem_filter, mem_Ioc, mem_sdiff, mem_mertensPrimes]
    by_cases hp : p.Prime <;> simp [hp, and_comm]
  have hsum := sum_sdiff hs (f := fun p : ℕ => (1 : ℝ) / p)
  rw [hd, Real.log_div (by
    have := Real.log_nonneg (show (1 : ℝ) ≤ X by exact_mod_cast hX)
    positivity) (by
    have := Real.log_nonneg (show (1 : ℝ) ≤ K by exact_mod_cast hK)
    positivity)]
  linarith [(mertensPartial hX).2, (mertensPartial hK).1]

end

end OrderAudit.Elementary

/-! ### Upstream module `Erdos872/Upper.lean` -/

/-! Simultaneous bounds for all opening allowances, then both minimax games. -/

noncomputable section
namespace OrderAudit.Elementary
open _root_.Finset _root_.Real Roots _root_.Filter Weighted Erdos872

lemma weight_nonneg (c : ℝ) (n : ℕ) : 0 ≤ weight c n :=
  div_nonneg (Nat.cast_nonneg _) (rpow_nonneg (scale_pos _).le _)

lemma weight_antitone {a c : ℝ} (h : a ≤ c) (n : ℕ) : weight c n ≤ weight a n :=
  div_le_div_of_nonneg_left (Nat.cast_nonneg _) (rpow_pos_of_pos (scale_pos _) _)
    (rpow_le_rpow_of_exponent_le (scale_one _) h)

lemma weight_max {c : ℝ} (hc : 0 ≤ c) {N r : ℕ} (hr : r ∈ roots N) :
    weight c (N/r) ≤ √(N : ℝ) := by
  exact (div_le_self (Nat.cast_nonneg _) (one_le_rpow (scale_one _) hc)).trans
    ((Nat.cast_le.mpr (quotient_le_sqrt hr)).trans nat_sqrt_le_real_sqrt)

lemma scale_large : Tendsto scale atTop atTop :=
  tendsto_atTop_add_const_left _ _ (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

lemma scale_small : ∀ᶠ n : ℕ in atTop, 10 * scale n ≤ √(n : ℝ) := by
  have hl := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).def
    (show (0:ℝ) < 1/20 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hl, scale_large.eventually_ge_atTop 2]
    with n hn hs
  unfold scale at *
  rw [Real.norm_of_nonneg (by linarith : 0 ≤ log (n:ℝ)), ← Real.sqrt_eq_rpow,
    Real.norm_of_nonneg (sqrt_nonneg _)] at hn
  linarith

lemma absorb_constant (K : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, K * weight (a+a) n ≤ weight a n := by
  filter_upwards [((tendsto_rpow_atTop ha).comp scale_large).eventually_ge_atTop K]
    with n hn
  have h : K ≤ scale n ^ a := hn
  calc
    _ ≤ scale n ^ a * weight (a+a) n :=
      mul_le_mul_of_nonneg_right h (weight_nonneg _ _)
    _ = _ := by
      unfold weight
      rw [rpow_add (scale_pos _)]
      have hpos := rpow_pos_of_pos (scale_pos n) a
      field_simp

lemma overhead {C c : ℝ} (hC : 1 ≤ C) (hh : CoverEstimate C)
    (hc : 0 < c) (hd : c ≤ delta) (hc1 : c ≤ 1)
    (hm : ∀ n : ℕ, ∑ r ∈ roots n, weight c (n/r) ≤ 6/5 * weight c n) :
    ∀ᶠ n : ℕ in atTop, (outside n (roots n) : ℝ) + (roots n).card ≤
      (1/10 : ℝ) * weight (c/2) n := by
  have hh' := absorb_constant (10 * (C+3+6/5)) (half_pos hc)
  filter_upwards [hh', eventually_ge_atTop 1] with n hn hn1
  rw [add_halves] at hn
  have ho : (outside n (roots n) : ℝ) ≤ (C+3) * weight c n := by
    have ho' : (outside n (roots n) : ℝ) ≤ (C+3) * weight delta n := by
      rw [weight, ← mul_div_assoc, le_div_iff₀ (rpow_pos_of_pos (scale_pos _) _)]
      exact outside_bound hC hh hn1
    exact ho'.trans (mul_le_mul_of_nonneg_left (weight_antitone hd _) (by positivity))
  have hr : ((roots n).card : ℝ) ≤ 6/5 * weight c n := by
    calc
      _ = ∑ _r ∈ roots n, (1:ℝ) := by simp
      _ ≤ _ := by
        refine (sum_le_sum ?_).trans (hm n)
        intro r hr
        rw [weight, one_le_div (rpow_pos_of_pos (scale_pos _) _)]
        have ht := rpow_le_rpow_of_exponent_le (scale_one (n/r)) hc1
        rw [rpow_one] at ht
        exact ht.trans (scale_le (quotient_one hr))
  linarith

lemma opening {N b : ℕ} {a K : ℝ} (ha1 : a+a ≤ 1)
    (hb : (b:ℝ) ≤ K) (h : K * weight a N < N)
    (hs : 10 * scale N ≤ √(N:ℝ)) :
    (b:ℝ) * √(N:ℝ) ≤ 1/10 * weight a N := by
  have hp := rpow_pos_of_pos (scale_pos N) a
  have hN : 0 < (N:ℝ) := (mul_nonneg ((Nat.cast_nonneg _).trans hb)
    (weight_nonneg _ _)).trans_lt h
  rw [weight, ← mul_div_assoc, div_lt_iff₀ hp] at h
  have hkb : (b:ℝ) ≤ scale N ^ a :=
    hb.trans (le_of_lt (lt_of_mul_lt_mul_right (by rwa [mul_comm (scale N ^ a)]
      : K * (N:ℝ) < scale N ^ a * N) hN.le))
  have hsc : (b:ℝ) * scale N ^ a ≤ scale N := by
    refine (mul_le_mul_of_nonneg_right hkb hp.le).trans ?_
    rw [← rpow_add (scale_pos _)]
    simpa using rpow_le_rpow_of_exponent_le (scale_one N) ha1
  have hm := mul_le_mul_of_nonneg_right (show 10 * ((b:ℝ) * scale N ^ a) ≤ √(N:ℝ)
    by linarith) (sqrt_nonneg (N:ℝ))
  rw [mul_self_sqrt hN.le] at hm
  rw [weight, ← mul_div_assoc, le_div_iff₀ hp]
  linarith

theorem game_rate (hh : CoverEstimate 44) :
    ∃ K : ℝ, ∀ n : ℕ,
      max (L n : ℝ) (shortFirst n : ℝ) ≤ K * weight (1/5000) n := by
  let c : ℝ := 1/2500
  let a := c/2
  have hc : 0 < c := by norm_num [c]
  have ha : 0 < a := half_pos hc
  have ha1 : a+a ≤ 1 := by norm_num [a, c]
  have hcost := overhead (by norm_num) hh hc (by norm_num [c, delta]) (by norm_num [c])
    (moments hh le_rfl)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hcost.and scale_small)
  let B := scale N₀ ^ a
  have hB : 1 ≤ B := one_le_rpow (scale_one N₀) ha.le
  have hB0 := zero_lt_one.trans_le hB
  let rate := fun b n : ℕ => B * (b + 5 : ℝ) * weight a n
  have hbgt : Budget rate := by
    intro n b _
    let K := B * (b + 5 : ℝ)
    let T := B * (b + 6 : ℝ)
    have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le hB (by linarith [Nat.cast_nonneg (α:=ℝ) b])
    have hBK : B ≤ K := by dsimp [K]; nlinarith [Nat.cast_nonneg (α:=ℝ) b]
    have hkb : (b:ℝ) ≤ K := by dsimp [K]; nlinarith [Nat.cast_nonneg (α:=ℝ) b]
    have ht : 0 ≤ T := by unfold T; positivity
    have hTK : T ≤ 6/5 * K := by
      unfold T K
      nlinarith [Nat.cast_nonneg (α:=ℝ) b]
    by_cases htriv : (n:ℝ) ≤ rate b n
    · exact Or.inl htriv
    right
    have h : K * weight a n < n := lt_of_not_ge htriv
    have hN : 0 < (n:ℝ) := (mul_nonneg (zero_le_one.trans hK) (weight_nonneg _ _)).trans_lt h
    have hn0 : 1 ≤ n := by exact_mod_cast hN
    have hn : N₀ ≤ n := by
      by_contra! hl
      have hp : scale n ^ a ≤ K :=
        (rpow_le_rpow (scale_pos _).le (scale_mono hn0 hl.le) ha.le).trans hBK
      rw [weight, ← mul_div_assoc, div_lt_iff₀ (rpow_pos_of_pos (scale_pos _) _)] at h
      nlinarith
    obtain ⟨ho, hs⟩ := hN₀ n hn
    have hoop := opening ha1 hkb h hs
    have hw := weight_nonneg a n
    have hrate (q : ℕ) : rate (b+1) q = T * weight a q := by
      unfold rate T
      push_cast
      ring
    obtain ⟨hset, hsep, hlt⟩ := geometry n
    refine ⟨roots n, T * √(n:ℝ), hset, hsep, ?_, by positivity, ?_⟩
    · intro r hr
      refine ⟨hlt r hr, ?_⟩
      rw [hrate]
      exact mul_le_mul_of_nonneg_left (weight_max ha.le hr) ht
    · have hma := moments hh (show a ≤ 1/2500 by norm_num [a, c]) n
      simp_rw [hrate]
      rw [← mul_sum]
      have hp := mul_le_mul_of_nonneg_left (add_le_add hma hoop) ht
      have hfix := mul_le_mul_of_nonneg_right hK hw
      have hinc := mul_le_mul_of_nonneg_right hTK hw
      have hpaid := mul_nonneg (zero_le_one.trans hK) hw
      change (outside n (roots n) : ℝ) + (roots n).card ≤ 1/10 * weight a n at ho
      change _ ≤ K * weight a n
      linear_combination ho + 1/10 * hfix + 1/2 * hp + 13/20 * hinc + 3/25 * hpaid
  rw [show (1/5000:ℝ) = a by norm_num [a, c]]
  refine ⟨B * 7, fun n => max_le ?_ ?_⟩
  · refine (L_le_of_budget hbgt n).trans ?_
    unfold rate
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by norm_num) hB0.le)
      (weight_nonneg _ _)
  · refine (Nat.cast_le.mpr (shortFirst_le_V_two n)).trans
      ((V_le_of_budget hbgt n 2 (by decide)).trans ?_)
    norm_num [rate]

theorem power_of_cover (hh : CoverEstimate 44) :
    ∀ᶠ n : ℕ in atTop, max (L n : ℝ) (shortFirst n : ℝ) ≤ (n : ℝ) /
      log n ^ (1/10000 : ℝ) := by
  obtain ⟨K, hk⟩ := game_rate hh
  have hc : (0:ℝ) < 1/10000 := by norm_num
  filter_upwards [absorb_constant K hc, eventually_ge_atTop 2] with n h hn
  rw [show (1/10000:ℝ) + 1/10000 = 1/5000 by norm_num] at h
  refine ((hk n).trans h).trans ?_
  have hl := log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)
  apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (rpow_pos_of_pos hl _)
  exact rpow_le_rpow hl.le (le_add_of_nonneg_left zero_le_one) hc.le

end OrderAudit.Elementary
end

/-! A power-log bound for both starts of the primitive-set game on `[2,n]`. -/

noncomputable section
open _root_.Real _root_.Filter OrderAudit

namespace OrderAudit.Elementary

lemma loss_fifteen : LossEstimate 15 := by
  intro X A hA h
  have hsum := mertensPSeries (by norm_num : (-(3 / 2) : ℝ) < -1)
  apply (log_loss X A hA h).trans
  apply mul_le_mul_of_nonneg_right _ (scale_pos A).le
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith

lemma elementary_cover : CoverEstimate 44 := by
  have hm : ReciprocalEstimate 9 := band_reciprocal
  have he : exp (3/10 * 9) ≤ 27 := by
    calc
      _ ≤ exp ((3:ℕ) * 1) := exp_le_exp.mpr (by norm_num)
      _ = (exp 1) ^ 3 := exp_natCast_mul _ _
      _ ≤ (3:ℝ) ^ 3 := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _
      _ = _ := by norm_num
  intro N A hA h
  exact (cover hm loss_fifteen N A hA h).trans
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

end OrderAudit.Elementary

theorem both_log_power :
    ∀ᶠ n : ℕ in atTop, max (L n : ℝ) (OrderAudit.shortFirst n : ℝ) ≤
      (n : ℝ) / (Real.log n) ^ (1/10000 : ℝ) :=
  Elementary.power_of_cover Elementary.elementary_cover

theorem L_log_power :
    ∀ᶠ n : ℕ in atTop, (L n : ℝ) ≤ (n : ℝ) / (Real.log n) ^ (1/10000 : ℝ) :=
  both_log_power.mono fun _ h => (le_max_left _ _).trans h

end

/-! ### Upstream module `Solution.lean` -/

section

/-! The quantitative results are in `Erdos872.Upper`, `Erdos872.Divisors` and
`Erdos872.Lower`. Here we deduce the negative answers for the Prolonger-first game. -/

open _root_.Filter _root_.Real

/-- No positive multiple of the board parameter is an eventual lower bound. -/
theorem not_eventually_linear :
    ¬ ∃ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (L n : ℝ) ≥ ε * n := by
  rintro ⟨ε, hε, h⟩
  have hpow : Tendsto (fun n : ℕ => log n ^ (1 / 10000 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10000)).comp
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨n, hn, hu, hl, hp⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (L_log_power.and (h.and (hpow.eventually (eventually_gt_atTop (1 / ε)))))).exists
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd := (by positivity : 0 < 1 / ε).trans hp
  have hx := mul_lt_mul_of_pos_right ((div_lt_iff₀ hε).mp hp) hn'
  have hy := (le_div_iff₀ hd).mp (hl.trans hu)
  linarith

/-- In particular the proposed eventual lower bounds approaching half of `n` fail. -/
theorem not_eventually_half :
    ¬ ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (L n : ℝ) ≥ (1 - ε) * n / 2 := by
  intro h
  apply not_eventually_linear
  refine ⟨1 / 4, by norm_num, ?_⟩
  filter_upwards [h (1 / 2) (by norm_num)] with n hn
  linarith

end
/-- Erdős Problem 872: with best play, and the player who wants a long game moving first, the length
`L n` is not at least `ε n` for all large `n`, for any `ε > 0`; nor is it at least `(1 - ε) n / 2` for
all large `n`, for every `ε > 0`. -/
theorem erdos_872 :
    (¬ ∃ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, (L n : ℝ) ≥ ε * n) ∧
      ¬ ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, (L n : ℝ) ≥ (1 - ε) * n / 2 :=
  ⟨not_eventually_linear, not_eventually_half⟩

#print axioms erdos_872
-- 'Erdos872.erdos_872' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos872
