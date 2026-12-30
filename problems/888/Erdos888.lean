import Mathlib

set_option linter.flexible false
set_option linter.style.emptyLine false
set_option linter.style.longLine false
set_option linter.style.setOption false

namespace Erdos888

/-
# Problem Description

Erdős Problem 888. What is the size of the largest `A ⊆ {1, …, n}` such that whenever
`a ≤ b ≤ c ≤ d` lie in `A` and `abcd` is a square, `ad = bc`? `erdos_888` answers this: the
extremal size is `Θ(n · log log n / log n)`.

A question of Erdős, Sárközy and Sós [Er98, p.178]. Erdős reports that Sárközy proved
`|A| = o(n)`, and the primes give a lower bound. Below, `RequiredCondition A n` is the stated
property for `A ⊆ {1, …, n}`, `p n k` says an admissible `A` of cardinality `k` exists, and
`Nat.findGreatest (p n) n` is therefore the largest admissible size — the statement is that of
the Formal Conjectures entry verbatim. The lower bound uses primes and squarefree semiprimes;
the upper bound uses square-part fibres, a two-largest-prime encoding, a coloured rectangle
estimate and dyadic analytic bounds.

The formalisation is by plby (github.com/plby/lean-proofs),
`src/latest/ErdosProblems/Erdos888.lean` together with the modules of
`src/latest/ErdosProblems/Erdos888/`. Those files are concatenated here in dependency order,
with their project-internal imports removed so that `Mathlib` is the only import, each
module's contents kept in a `section` carrying its own `open` lines, and the whole wrapped
once in `namespace Erdos888` with the upstream trust-base print line removed. No mathematical
content is changed.

Declarations that `erdos_888` does not depend on have been removed.
-/

attribute [local fun_prop] Real.continuous_fourierChar
/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/Foundations.lean` -/

section
/-!
# Erdős Problem 888: foundational definitions

This file contains the statement layer for Erdős Problem 888 and the
elementary finite-maximum facts needed to use its extremal function.

The definitions `RequiredCondition` and `p` agree with the statement in the
Formal Conjectures repository.  We name the `Nat.findGreatest` expression
`extremalSize` so that later files can work with its specification rather
than unfolding a bounded search.
-/

open Filter

/-- A set admissible for Erdős Problem 888 at parameter `n`.

Thus `A ⊆ {1, …, n}`, and every ordered quadruple from `A` whose product is
a square satisfies the required multiplicative equality. -/
def RequiredCondition (A : Finset ℕ) (n : ℕ) : Prop :=
  A ⊆ Finset.Ioc 0 n ∧ ∀ᵉ (a ∈ A) (b ∈ A) (c ∈ A) (d ∈ A),
    a ≤ b → b ≤ c → c ≤ d → IsSquare (a * b * c * d) → a * d = b * c

/-- There is an admissible set of cardinality `k` at parameter `n`. -/
def p (n : ℕ) (k : ℕ) : Prop :=
  ∃ A : Finset ℕ, RequiredCondition A n ∧ A.card = k

/-- The largest cardinality of an admissible set in `{1, …, n}`. -/
noncomputable def extremalSize (n : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (p n) n

/-- The empty set is admissible for every parameter. -/
theorem requiredCondition_empty (n : ℕ) :
    RequiredCondition (∅ : Finset ℕ) n := by
  simp [RequiredCondition]

/-- Cardinality zero is always attained.  This supplies the base witness for
`Nat.findGreatest_spec`. -/
theorem p_zero (n : ℕ) : p n 0 :=
  ⟨∅, requiredCondition_empty n, by simp⟩

/-- Every admissible set has at most `n` elements. -/
theorem requiredCondition_card_le {A : Finset ℕ} {n : ℕ}
    (hA : RequiredCondition A n) : A.card ≤ n := by
  have hcard := Finset.card_le_card hA.1
  simpa using hcard

/-- Every cardinality represented by `p n` lies in the search interval
`[0, n]`. -/
theorem p_le {n k : ℕ} (hk : p n k) : k ≤ n := by
  obtain ⟨A, hA, rfl⟩ := hk
  exact requiredCondition_card_le hA

/-- The maximum cardinality is attained. -/
theorem p_extremalSize (n : ℕ) : p n (extremalSize n) := by
  classical
  unfold extremalSize
  exact Nat.findGreatest_spec (P := p n) (m := 0)
    (Nat.zero_le n) (p_zero n)

/-- Any attainable cardinality is at most the extremal size. -/
theorem le_extremalSize_of_p {n k : ℕ} (hk : p n k) :
    k ≤ extremalSize n := by
  classical
  unfold extremalSize
  exact Nat.le_findGreatest (P := p n) (p_le hk) hk

/-- An admissible extremizer exists for every `n`. -/
theorem exists_extremizer (n : ℕ) :
    ∃ A : Finset ℕ, RequiredCondition A n ∧ A.card = extremalSize n :=
  p_extremalSize n

/-- The scale appearing in the resolved asymptotic form of Erdős Problem
888. -/
noncomputable def scale (n : ℕ) : ℝ :=
  (n : ℝ) * Real.log (Real.log n) / Real.log n

/-- Eventually the Erdős 888 comparison scale is strictly positive. -/
theorem eventually_scale_pos : ∀ᶠ n : ℕ in atTop, 0 < scale n := by
  filter_upwards
    [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_gt_atTop (0 : ℝ)),
      (Real.tendsto_log_atTop.comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
        (eventually_gt_atTop (0 : ℝ))]
    with n hn hlog hloglog
  exact div_pos (mul_pos hn hloglog) hlog

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/LowerRigidity.lean` -/

/-!
# Erdős 888: the prime and squarefree-semiprime construction

This file supplies the elementary rigidity input for the lower bound.  The
construction consists of all primes and all products of two *distinct*
primes up to `n`.  Equivalently, these are the squarefree positive integers
having one or two prime factors.

The main point is a small incidence lemma.  Regard the prime factors of a
squarefree integer as a set of size one or two.  If the product of four such
integers is a square, every prime has even total incidence.  Four nonempty
sets of size at most two with this property have one of the three pairings
whose multisets of incidences agree.  Unique factorization gives equality of
the corresponding pair-products.  Finally, monotonicity of the sorted four
integers forces the pairing to be the outside-versus-inside pairing.
-/

/-- A squarefree integer with exactly one or two distinct prime factors.
These are precisely primes and squarefree semiprimes. -/
def IsPrimeOrSquarefreeSemiprime (m : ℕ) : Prop :=
  Squarefree m ∧ (m.primeFactors.card = 1 ∨ m.primeFactors.card = 2)

/-- The prime-plus-squarefree-semiprime construction, truncated at `n`. -/
noncomputable def lowerBoundSet (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc 0 n).filter IsPrimeOrSquarefreeSemiprime

@[simp] theorem mem_lowerBoundSet {n m : ℕ} :
    m ∈ lowerBoundSet n ↔
      0 < m ∧ m ≤ n ∧ IsPrimeOrSquarefreeSemiprime m := by
  classical
  simp [lowerBoundSet, and_assoc]

private theorem support_nonempty_of_card_pos {f : α →₀ ℕ}
    (h : 0 < f.support.card) : ∃ x, 0 < f x := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp h
  exact ⟨x, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)⟩

private theorem no_three_of_support_card_le_two {f : α →₀ ℕ}
    (hcard : f.support.card ≤ 2) {x y z : α}
    (hx : 0 < f x) (hy : 0 < f y) (hz : 0 < f z) :
    x = y ∨ x = z ∨ y = z := by
  classical
  by_contra h
  push Not at h
  have hmemx : x ∈ f.support := Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hx)
  have hmemy : y ∈ f.support := Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hy)
  have hmemz : z ∈ f.support := Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hz)
  have hsub : ({x, y, z} : Finset α) ⊆ f.support := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact hmemx
    · exact hmemy
    · exact hmemz
  have hthree : ({x, y, z} : Finset α).card = 3 := by
    simp [h.1, h.2.1, h.2.2]
  have := Finset.card_le_card hsub
  omega

/-- The combinatorial core of the construction.  A binary vector of support
size one or two is an edge (a singleton is allowed).  If four such edges
have even total degree at every vertex, then one of the three pairings has
the same integer incidence vector on both sides. -/
private theorem four_small_binary_vectors_pair
    {f₁ f₂ f₃ f₄ : α →₀ ℕ}
    (hbin₁ : ∀ x, f₁ x ≤ 1) (hbin₂ : ∀ x, f₂ x ≤ 1)
    (hbin₃ : ∀ x, f₃ x ≤ 1) (hbin₄ : ∀ x, f₄ x ≤ 1)
    (hnon₁ : ∃ x, 0 < f₁ x) (hnon₂ : ∃ x, 0 < f₂ x)
    (hnon₃ : ∃ x, 0 < f₃ x) (hnon₄ : ∃ x, 0 < f₄ x)
    (hsmall₁ : ∀ {x y z}, 0 < f₁ x → 0 < f₁ y → 0 < f₁ z →
      x = y ∨ x = z ∨ y = z)
    (hsmall₂ : ∀ {x y z}, 0 < f₂ x → 0 < f₂ y → 0 < f₂ z →
      x = y ∨ x = z ∨ y = z)
    (hsmall₃ : ∀ {x y z}, 0 < f₃ x → 0 < f₃ y → 0 < f₃ z →
      x = y ∨ x = z ∨ y = z)
    (hsmall₄ : ∀ {x y z}, 0 < f₄ x → 0 < f₄ y → 0 < f₄ z →
      x = y ∨ x = z ∨ y = z)
    (heven : ∀ x, Even (f₁ x + f₂ x + f₃ x + f₄ x)) :
    (∀ x, f₁ x + f₂ x = f₃ x + f₄ x) ∨
      (∀ x, f₁ x + f₃ x = f₂ x + f₄ x) ∨
      (∀ x, f₁ x + f₄ x = f₂ x + f₃ x) := by
  by_contra hpair
  push Not at hpair
  obtain ⟨x, hx⟩ := hpair.1
  obtain ⟨y, hy⟩ := hpair.2.1
  obtain ⟨z, hz⟩ := hpair.2.2
  have pattern_x :
      (f₁ x = 1 ∧ f₂ x = 1 ∧ f₃ x = 0 ∧ f₄ x = 0) ∨
      (f₁ x = 0 ∧ f₂ x = 0 ∧ f₃ x = 1 ∧ f₄ x = 1) := by
    obtain ⟨k, hk⟩ := heven x
    have h₁ := hbin₁ x
    have h₂ := hbin₂ x
    have h₃ := hbin₃ x
    have h₄ := hbin₄ x
    omega
  have pattern_y :
      (f₁ y = 1 ∧ f₃ y = 1 ∧ f₂ y = 0 ∧ f₄ y = 0) ∨
      (f₁ y = 0 ∧ f₃ y = 0 ∧ f₂ y = 1 ∧ f₄ y = 1) := by
    obtain ⟨k, hk⟩ := heven y
    have h₁ := hbin₁ y
    have h₂ := hbin₂ y
    have h₃ := hbin₃ y
    have h₄ := hbin₄ y
    omega
  have pattern_z :
      (f₁ z = 1 ∧ f₄ z = 1 ∧ f₂ z = 0 ∧ f₃ z = 0) ∨
      (f₁ z = 0 ∧ f₄ z = 0 ∧ f₂ z = 1 ∧ f₃ z = 1) := by
    obtain ⟨k, hk⟩ := heven z
    have h₁ := hbin₁ z
    have h₂ := hbin₂ z
    have h₃ := hbin₃ z
    have h₄ := hbin₄ z
    omega
  /- A star among the three selected matching edges puts three distinct
  vertices in one support.  A triangle fills three supports with two
  vertices each; nonemptiness of the fourth support then overfills one of
  the first three.  The eight branches below are exactly these cases. -/
  rcases pattern_x with hxP | hxP <;>
    rcases pattern_y with hyP | hyP <;>
      rcases pattern_z with hzP | hzP
  · -- star at `f₁`
    have hxy : x ≠ y := by intro h; subst y; omega
    have hxz : x ≠ z := by intro h; subst z; omega
    have hyz : y ≠ z := by intro h; subst z; omega
    rcases hsmall₁ (x := x) (y := y) (z := z) (by omega) (by omega) (by omega) with h | h | h
    all_goals contradiction
  · -- triangle on `f₁,f₂,f₃`; `f₄` is the missing support
    obtain ⟨w, hw⟩ := hnon₄
    have hw₄ : f₄ w = 1 := by have := hbin₄ w; omega
    obtain hw₁ | hw₂ | hw₃ : 0 < f₁ w ∨ 0 < f₂ w ∨ 0 < f₃ w := by
      obtain ⟨k, hk⟩ := heven w
      have h₁ := hbin₁ w
      have h₂ := hbin₂ w
      have h₃ := hbin₃ w
      omega
    · have hxy : x ≠ y := by intro h; subst y; omega
      have hxw : x ≠ w := by intro h; subst w; omega
      have hyw : y ≠ w := by intro h; subst w; omega
      rcases hsmall₁ (x := x) (y := y) (z := w) (by omega) (by omega) hw₁ with h | h | h
      all_goals contradiction
    · have hxz : x ≠ z := by intro h; subst z; omega
      have hxw : x ≠ w := by intro h; subst w; omega
      have hzw : z ≠ w := by intro h; subst w; omega
      rcases hsmall₂ (x := x) (y := z) (z := w) (by omega) (by omega) hw₂ with h | h | h
      all_goals contradiction
    · have hyz : y ≠ z := by intro h; subst z; omega
      have hyw : y ≠ w := by intro h; subst w; omega
      have hzw : z ≠ w := by intro h; subst w; omega
      rcases hsmall₃ (x := y) (y := z) (z := w) (by omega) (by omega) hw₃ with h | h | h
      all_goals contradiction
  · -- triangle on `f₁,f₂,f₄`; `f₃` is missing
    obtain ⟨w, hw⟩ := hnon₃
    have hw₃ : f₃ w = 1 := by have := hbin₃ w; omega
    obtain hw₁ | hw₂ | hw₄ : 0 < f₁ w ∨ 0 < f₂ w ∨ 0 < f₄ w := by
      obtain ⟨k, hk⟩ := heven w
      have h₁ := hbin₁ w
      have h₂ := hbin₂ w
      have h₄ := hbin₄ w
      omega
    · have hxz : x ≠ z := by intro h; subst z; omega
      have hxw : x ≠ w := by intro h; subst w; omega
      have hzw : z ≠ w := by intro h; subst w; omega
      rcases hsmall₁ (x := x) (y := z) (z := w) (by omega) (by omega) hw₁ with h | h | h
      all_goals contradiction
    · have hxy : x ≠ y := by intro h; subst y; omega
      have hxw : x ≠ w := by intro h; subst w; omega
      have hyw : y ≠ w := by intro h; subst w; omega
      rcases hsmall₂ (x := x) (y := y) (z := w) (by omega) (by omega) hw₂ with h | h | h
      all_goals contradiction
    · have hyz : y ≠ z := by intro h; subst z; omega
      have hyw : y ≠ w := by intro h; subst w; omega
      have hzw : z ≠ w := by intro h; subst w; omega
      rcases hsmall₄ (x := y) (y := z) (z := w) (by omega) (by omega) hw₄ with h | h | h
      all_goals contradiction
  · -- star at `f₂`
    have hxy : x ≠ y := by intro h; subst y; omega
    have hxz : x ≠ z := by intro h; subst z; omega
    have hyz : y ≠ z := by intro h; subst z; omega
    rcases hsmall₂ (x := x) (y := y) (z := z) (by omega) (by omega) (by omega) with h | h | h
    all_goals contradiction
  · -- triangle on `f₁,f₃,f₄`; `f₂` is missing
    obtain ⟨w, hw⟩ := hnon₂
    have hw₂ : f₂ w = 1 := by have := hbin₂ w; omega
    obtain hw₁ | hw₃ | hw₄ : 0 < f₁ w ∨ 0 < f₃ w ∨ 0 < f₄ w := by
      obtain ⟨k, hk⟩ := heven w
      have h₁ := hbin₁ w
      have h₃ := hbin₃ w
      have h₄ := hbin₄ w
      omega
    · have hyz : y ≠ z := by intro h; subst z; omega
      have hyw : y ≠ w := by intro h; subst w; omega
      have hzw : z ≠ w := by intro h; subst w; omega
      rcases hsmall₁ (x := y) (y := z) (z := w) (by omega) (by omega) hw₁ with h | h | h
      all_goals contradiction
    · have hxy : x ≠ y := by intro h; subst y; omega
      have hxw : x ≠ w := by intro h; subst w; omega
      have hyw : y ≠ w := by intro h; subst w; omega
      rcases hsmall₃ (x := x) (y := y) (z := w) (by omega) (by omega) hw₃ with h | h | h
      all_goals contradiction
    · have hxz : x ≠ z := by intro h; subst z; omega
      have hxw : x ≠ w := by intro h; subst w; omega
      have hzw : z ≠ w := by intro h; subst w; omega
      rcases hsmall₄ (x := x) (y := z) (z := w) (by omega) (by omega) hw₄ with h | h | h
      all_goals contradiction
  · -- star at `f₃`
    have hxy : x ≠ y := by intro h; subst y; omega
    have hxz : x ≠ z := by intro h; subst z; omega
    have hyz : y ≠ z := by intro h; subst z; omega
    rcases hsmall₃ (x := x) (y := y) (z := z) (by omega) (by omega) (by omega) with h | h | h
    all_goals contradiction
  · -- star at `f₄`
    have hxy : x ≠ y := by intro h; subst y; omega
    have hxz : x ≠ z := by intro h; subst z; omega
    have hyz : y ≠ z := by intro h; subst z; omega
    rcases hsmall₄ (x := x) (y := y) (z := z) (by omega) (by omega) (by omega) with h | h | h
    all_goals contradiction
  · -- triangle on `f₂,f₃,f₄`; `f₁` is missing
    obtain ⟨w, hw⟩ := hnon₁
    have hw₁ : f₁ w = 1 := by have := hbin₁ w; omega
    obtain hw₂ | hw₃ | hw₄ : 0 < f₂ w ∨ 0 < f₃ w ∨ 0 < f₄ w := by
      obtain ⟨k, hk⟩ := heven w
      have h₂ := hbin₂ w
      have h₃ := hbin₃ w
      have h₄ := hbin₄ w
      omega
    · have hyz : y ≠ z := by intro h; subst z; omega
      have hyw : y ≠ w := by intro h; subst w; omega
      have hzw : z ≠ w := by intro h; subst w; omega
      rcases hsmall₂ (x := y) (y := z) (z := w) (by omega) (by omega) hw₂ with h | h | h
      all_goals contradiction
    · have hxz : x ≠ z := by intro h; subst z; omega
      have hxw : x ≠ w := by intro h; subst w; omega
      have hzw : z ≠ w := by intro h; subst w; omega
      rcases hsmall₃ (x := x) (y := z) (z := w) (by omega) (by omega) hw₃ with h | h | h
      all_goals contradiction
    · have hxy : x ≠ y := by intro h; subst y; omega
      have hxw : x ≠ w := by intro h; subst w; omega
      have hyw : y ≠ w := by intro h; subst w; omega
      rcases hsmall₄ (x := x) (y := y) (z := w) (by omega) (by omega) hw₄ with h | h | h
      all_goals contradiction

/-- Four positive squarefree integers with at most two (and at least one)
prime factors each have equal pair-products in one of the three possible
pairings whenever their total product is a square. -/
theorem small_squarefree_pairing {a b c d : ℕ}
    (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c) (hd0 : 0 < d)
    (ha : IsPrimeOrSquarefreeSemiprime a)
    (hb : IsPrimeOrSquarefreeSemiprime b)
    (hc : IsPrimeOrSquarefreeSemiprime c)
    (hd : IsPrimeOrSquarefreeSemiprime d)
    (hsquare : IsSquare (a * b * c * d)) :
    a * b = c * d ∨ a * c = b * d ∨ a * d = b * c := by
  have ha_ne : a ≠ 0 := Nat.ne_of_gt ha0
  have hb_ne : b ≠ 0 := Nat.ne_of_gt hb0
  have hc_ne : c ≠ 0 := Nat.ne_of_gt hc0
  have hd_ne : d ≠ 0 := Nat.ne_of_gt hd0
  have hab_ne : a * b ≠ 0 := Nat.mul_ne_zero ha_ne hb_ne
  have habc_ne : a * b * c ≠ 0 := Nat.mul_ne_zero hab_ne hc_ne
  have hfac : (a * b * c * d).factorization =
      a.factorization + b.factorization + c.factorization + d.factorization := by
    rw [Nat.factorization_mul habc_ne hd_ne,
      Nat.factorization_mul hab_ne hc_ne, Nat.factorization_mul ha_ne hb_ne]
  obtain ⟨r, hr⟩ := hsquare.exists_sq
  have heven : ∀ p, Even
      (a.factorization p + b.factorization p +
        c.factorization p + d.factorization p) := by
    intro p
    refine ⟨r.factorization p, ?_⟩
    have hp := congrArg (fun f : ℕ →₀ ℕ => f p)
      (hfac.symm.trans (hr ▸ Nat.factorization_pow r 2))
    simpa [add_assoc, two_mul] using hp
  have hcarda_pos : 0 < a.factorization.support.card := by
    rw [Nat.support_factorization]
    rcases ha.2 with h | h <;> omega
  have hcardb_pos : 0 < b.factorization.support.card := by
    rw [Nat.support_factorization]
    rcases hb.2 with h | h <;> omega
  have hcardc_pos : 0 < c.factorization.support.card := by
    rw [Nat.support_factorization]
    rcases hc.2 with h | h <;> omega
  have hcardd_pos : 0 < d.factorization.support.card := by
    rw [Nat.support_factorization]
    rcases hd.2 with h | h <;> omega
  have hcarda_le : a.factorization.support.card ≤ 2 := by
    rw [Nat.support_factorization]
    rcases ha.2 with h | h <;> omega
  have hcardb_le : b.factorization.support.card ≤ 2 := by
    rw [Nat.support_factorization]
    rcases hb.2 with h | h <;> omega
  have hcardc_le : c.factorization.support.card ≤ 2 := by
    rw [Nat.support_factorization]
    rcases hc.2 with h | h <;> omega
  have hcardd_le : d.factorization.support.card ≤ 2 := by
    rw [Nat.support_factorization]
    rcases hd.2 with h | h <;> omega
  have hpairs := four_small_binary_vectors_pair
    (f₁ := a.factorization) (f₂ := b.factorization)
    (f₃ := c.factorization) (f₄ := d.factorization)
    ha.1.natFactorization_le_one hb.1.natFactorization_le_one
    hc.1.natFactorization_le_one hd.1.natFactorization_le_one
    (support_nonempty_of_card_pos hcarda_pos)
    (support_nonempty_of_card_pos hcardb_pos)
    (support_nonempty_of_card_pos hcardc_pos)
    (support_nonempty_of_card_pos hcardd_pos)
    (fun hx hy hz => no_three_of_support_card_le_two hcarda_le hx hy hz)
    (fun hx hy hz => no_three_of_support_card_le_two hcardb_le hx hy hz)
    (fun hx hy hz => no_three_of_support_card_le_two hcardc_le hx hy hz)
    (fun hx hy hz => no_three_of_support_card_le_two hcardd_le hx hy hz)
    heven
  rcases hpairs with hpair | hpair | hpair
  · left
    apply Nat.eq_of_factorization_eq hab_ne (Nat.mul_ne_zero hc_ne hd_ne)
    intro p
    rw [Nat.factorization_mul ha_ne hb_ne, Nat.factorization_mul hc_ne hd_ne]
    exact hpair p
  · right; left
    apply Nat.eq_of_factorization_eq (Nat.mul_ne_zero ha_ne hc_ne)
      (Nat.mul_ne_zero hb_ne hd_ne)
    intro p
    rw [Nat.factorization_mul ha_ne hc_ne, Nat.factorization_mul hb_ne hd_ne]
    exact hpair p
  · right; right
    apply Nat.eq_of_factorization_eq (Nat.mul_ne_zero ha_ne hd_ne)
      (Nat.mul_ne_zero hb_ne hc_ne)
    intro p
    rw [Nat.factorization_mul ha_ne hd_ne, Nat.factorization_mul hb_ne hc_ne]
    exact hpair p

/-- Among a sorted positive quadruple, either of the two non-required
pairings can only be equal when cancellation collapses it to the required
outside-versus-inside pairing. -/
private theorem sorted_pairing_forces_outside {a b c d : ℕ}
    (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c) (hd0 : 0 < d)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hpair : a * b = c * d ∨ a * c = b * d ∨ a * d = b * c) :
    a * d = b * c := by
  rcases hpair with hpair | hpair | hpair
  · have hac : a = c := by
      apply le_antisymm (hab.trans hbc)
      by_contra hnot
      have haclt : a < c := Nat.lt_of_not_ge hnot
      have hlt : a * b < c * d :=
        (Nat.mul_lt_mul_of_pos_right haclt hb0).trans_le
          (Nat.mul_le_mul_left c (hbc.trans hcd))
      omega
    subst c
    have hbd : b = d := Nat.eq_of_mul_eq_mul_left ha0 hpair
    subst d
    simp [Nat.mul_comm]
  · have hab_eq : a = b := by
      apply le_antisymm hab
      by_contra hnot
      have hablt : a < b := Nat.lt_of_not_ge hnot
      have hlt : a * c < b * d :=
        (Nat.mul_lt_mul_of_pos_right hablt hc0).trans_le
          (Nat.mul_le_mul_left b hcd)
      omega
    subst b
    have hcd_eq : c = d := Nat.eq_of_mul_eq_mul_left ha0 hpair
    subst d
    rfl
  · exact hpair

/-- The prime-plus-squarefree-semiprime construction satisfies the Erdős
888 rigidity condition. -/
theorem lowerBoundSet_requiredCondition (n : ℕ) :
    RequiredCondition (lowerBoundSet n) n := by
  refine ⟨?_, ?_⟩
  · intro m hm
    exact Finset.mem_Ioc.mpr ⟨(mem_lowerBoundSet.mp hm).1,
      (mem_lowerBoundSet.mp hm).2.1⟩
  · intro a ha_mem b hb_mem c hc_mem d hd_mem hab hbc hcd hsquare
    have ha_data := mem_lowerBoundSet.mp ha_mem
    have hb_data := mem_lowerBoundSet.mp hb_mem
    have hc_data := mem_lowerBoundSet.mp hc_mem
    have hd_data := mem_lowerBoundSet.mp hd_mem
    apply sorted_pairing_forces_outside
      ha_data.1 hb_data.1 hc_data.1 hd_data.1 hab hbc hcd
    exact small_squarefree_pairing
      ha_data.1 hb_data.1 hc_data.1 hd_data.1
      ha_data.2.2 hb_data.2.2 hc_data.2.2 hd_data.2.2 hsquare

/-- Consequently, the cardinality of `lowerBoundSet n` is attained by the
extremal predicate `p n`. -/
theorem p_lowerBoundSet (n : ℕ) : p n (lowerBoundSet n).card :=
  ⟨lowerBoundSet n, lowerBoundSet_requiredCondition n, rfl⟩

/-- The construction gives a direct finite lower bound for the extremal
cardinality. -/
theorem card_lowerBoundSet_le_extremalSize (n : ℕ) :
    (lowerBoundSet n).card ≤ extremalSize n :=
  le_extremalSize_of_p (p_lowerBoundSet n)

/-! ### Upstream module `/tmp/plby-fresh/src/latest/Util/Density.lean` -/

/-!
# Density Utilities

Original license: Apache 2.0. This file has been modified.

Definitions and elementary facts for upper, lower, and natural density relative to
locally finite ordered intervals.
-/

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos469.lean` -/

namespace Erdos469

noncomputable section

/-- The finite set of primes at or below the natural-number frontier `x`. -/
def primesThrough (x : Nat) : Finset Nat :=
  (Finset.range (x + 1)).filter Nat.Prime

/-- Membership in `primesThrough` is primality together with the frontier
bound. -/
@[simp] theorem mem_primesThrough {p x : Nat} :
    p ∈ primesThrough x ↔ Nat.Prime p ∧ p ≤ x := by
  simp [primesThrough, and_comm]

end

noncomputable section

/-- The natural frontier selected by a real number. Negative inputs map to
zero through the natural-floor convention. -/
def naturalPrimeFrontier (x : ℝ) : ℕ :=
  ⌊x⌋₊

/-- Natural floor returns a natural number at its real cast. -/
@[simp]
theorem naturalPrimeFrontier_natCast (x : ℕ) :
    naturalPrimeFrontier (x : ℝ) = x := by
  simp [naturalPrimeFrontier]

end

noncomputable section

attribute [local instance] Classical.propDecidable

end

noncomputable section

attribute [local instance] Classical.propDecidable

end

noncomputable section

attribute [local instance] Classical.propDecidable

end

noncomputable section

attribute [local instance] Classical.propDecidable

end

noncomputable section

attribute [local instance] Classical.propDecidable

end

noncomputable section

attribute [local instance] Classical.propDecidable

end

noncomputable section

attribute [local instance] Classical.propDecidable

end

noncomputable section

attribute [local instance] Classical.propDecidable

end

noncomputable section

attribute [local instance] Classical.propDecidable

end

noncomputable section

/-- The classical logarithmic prime summand occurring in Mertens' theorem. -/
def classicalPrimeLogTerm (p : Nat) : Real :=
  Real.log (p : Real) / (p : Real)

end

noncomputable section

open ArithmeticFunction
/-- The harmonic von Mangoldt sum through a natural frontier. -/
def vonMangoldtHarmonic (n : Nat) : Real :=
  ∑ d ∈ Finset.Icc 1 n, vonMangoldt d / d

/-- The part of `Lambda(n) / n` supported on nonprimes. -/
def nonPrimeVonMangoldtTerm (n : Nat) : Real :=
  (if n.Prime then 0 else vonMangoldt n) / n

/-- The finite nonprime prime-power contribution through `n`. -/
def finiteNonPrimeVonMangoldt (n : Nat) : Real :=
  ∑ d ∈ Finset.Icc 1 n, nonPrimeVonMangoldtTerm d

/-- In `ZMod 1`, the zero residue class contains every natural number. -/
theorem residueClass_zero_zmod_one (n : Nat) :
    ArithmeticFunction.vonMangoldt.residueClass (0 : ZMod 1) n =
      vonMangoldt n := by
  have hz : (n : ZMod 1) = 0 := Subsingleton.elim _ _
  simp [ArithmeticFunction.vonMangoldt.residueClass, hz]

/-- The nonprime prime-power contribution is summable unconditionally. -/
theorem summable_nonPrimeVonMangoldtTerm :
    Summable nonPrimeVonMangoldtTerm := by
  change Summable (fun n : Nat => (if n.Prime then 0 else vonMangoldt n) / n)
  have h := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div
    (a := (0 : ZMod 1))
  simpa only [residueClass_zero_zmod_one] using h

/-- A fixed finite constant controlling all nonprime prime-power partial
sums. -/
def nonPrimeVonMangoldtBound : Real :=
  ∑' n : Nat, nonPrimeVonMangoldtTerm n

/-- Every nonprime von Mangoldt term is nonnegative. -/
theorem nonPrimeVonMangoldtTerm_nonneg (n : Nat) :
    0 <= nonPrimeVonMangoldtTerm n := by
  by_cases hn : n.Prime
  · simp [nonPrimeVonMangoldtTerm, hn]
  · simp only [nonPrimeVonMangoldtTerm, hn, if_false]
    exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)

/-- Every finite prime-power correction is bounded by the same constant. -/
theorem finiteNonPrimeVonMangoldt_le_bound (n : Nat) :
    finiteNonPrimeVonMangoldt n <= nonPrimeVonMangoldtBound := by
  exact summable_nonPrimeVonMangoldtTerm.sum_le_tsum (Finset.Icc 1 n)
    (fun d _ => nonPrimeVonMangoldtTerm_nonneg d)

/-- Primes through `n` are the prime members of `[1,n]`. -/
theorem primesThrough_eq_filter_Icc (n : Nat) :
    primesThrough n = (Finset.Icc 1 n).filter Nat.Prime := by
  ext p
  simp only [mem_primesThrough, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hp, hpn⟩
    exact ⟨⟨hp.one_le, hpn⟩, hp⟩
  · rintro ⟨⟨_, hpn⟩, hp⟩
    exact ⟨hp, hpn⟩

/-- The harmonic von Mangoldt sum is the classical prime sum plus the
nonprime prime-power correction. -/
theorem vonMangoldtHarmonic_eq_classical_add_nonPrime (n : Nat) :
    vonMangoldtHarmonic n =
      (primesThrough n).sum classicalPrimeLogTerm +
        finiteNonPrimeVonMangoldt n := by
  have hsplit (d : Nat) :
      vonMangoldt d / d =
        (if d.Prime then vonMangoldt d / d else 0) +
          nonPrimeVonMangoldtTerm d := by
    by_cases hd : d.Prime <;> simp [nonPrimeVonMangoldtTerm, hd]
  rw [vonMangoldtHarmonic, finiteNonPrimeVonMangoldt]
  calc
    (∑ d ∈ Finset.Icc 1 n, vonMangoldt d / d) =
        (∑ d ∈ Finset.Icc 1 n,
          ((if d.Prime then vonMangoldt d / d else 0) +
            nonPrimeVonMangoldtTerm d)) := by
      apply Finset.sum_congr rfl
      intro d _
      exact hsplit d
    _ = (∑ d ∈ Finset.Icc 1 n,
          (if d.Prime then vonMangoldt d / d else 0)) +
        ∑ d ∈ Finset.Icc 1 n, nonPrimeVonMangoldtTerm d := by
      rw [Finset.sum_add_distrib]
    _ = (primesThrough n).sum classicalPrimeLogTerm +
        ∑ d ∈ Finset.Icc 1 n, nonPrimeVonMangoldtTerm d := by
      congr 1
      rw [<- Finset.sum_filter]
      rw [<- primesThrough_eq_filter_Icc]
      apply Finset.sum_congr rfl
      intro p hp
      rw [ArithmeticFunction.vonMangoldt_apply_prime
        (mem_primesThrough.mp hp).1]
      rfl

/-- The floor-weighted von Mangoldt convolution whose exact value is
`log(n!)`. -/
def vonMangoldtFloorConvolution (n : Nat) : Real :=
  ∑ d ∈ Finset.Icc 1 n, vonMangoldt d * (n / d : Nat)

/-- The divisors of `n+1` split into the proper divisors at most `n` and
the divisor `n+1` itself. -/
theorem divisors_succ_eq_insert_filter_Icc (n : Nat) :
    (n + 1).divisors =
      insert (n + 1) ((Finset.Icc 1 n).filter (· ∣ n + 1)) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_insert,
    Finset.mem_filter, Finset.mem_Icc]
  constructor
  · intro hd
    rcases hd with ⟨hd, _⟩
    by_cases heq : d = n + 1
    · exact Or.inl heq
    · right
      have hdne : d ≠ 0 := by
        intro hd0
        subst d
        simp at hd
      have hdle : d <= n + 1 := Nat.le_of_dvd (by omega) hd
      exact ⟨⟨Nat.one_le_iff_ne_zero.mpr hdne, by omega⟩, hd⟩
  · rintro (rfl | ⟨_, hd⟩)
    · exact ⟨dvd_rfl, by omega⟩
    · exact ⟨hd, by omega⟩

/-- Exact factorial convolution for the von Mangoldt function. -/
theorem vonMangoldtFloorConvolution_eq_log_factorial (n : Nat) :
    vonMangoldtFloorConvolution n = Real.log (n.factorial : Real) := by
  induction n with
  | zero => simp [vonMangoldtFloorConvolution]
  | succ n ih =>
      have hnot : n + 1 ∉ (Finset.Icc 1 n).filter (· ∣ n + 1) := by
        simp
      have hcorrection :
          (∑ d ∈ Finset.Icc 1 n,
              (if d ∣ n + 1 then vonMangoldt d else 0)) +
              vonMangoldt (n + 1) = Real.log (n + 1) := by
        rw [<- Finset.sum_filter, add_comm]
        rw [<- Finset.sum_insert hnot]
        rw [<- divisors_succ_eq_insert_filter_Icc]
        simpa only [Nat.cast_add, Nat.cast_one] using
          (ArithmeticFunction.vonMangoldt_sum (n := n + 1))
      calc
        vonMangoldtFloorConvolution (n + 1) =
            (∑ d ∈ Finset.Icc 1 n,
              vonMangoldt d * ((n / d : Nat) +
                if d ∣ n + 1 then 1 else 0)) + vonMangoldt (n + 1) := by
          rw [vonMangoldtFloorConvolution,
            Finset.sum_Icc_succ_top (show 1 <= n + 1 by omega)]
          simp only [Nat.succ_div, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
            Nat.cast_zero]
          congr 1
          · simp [Nat.div_eq_of_lt (Nat.lt_succ_self n)]
        _ = vonMangoldtFloorConvolution n +
            ((∑ d ∈ Finset.Icc 1 n,
              (if d ∣ n + 1 then vonMangoldt d else 0)) +
                vonMangoldt (n + 1)) := by
          rw [vonMangoldtFloorConvolution]
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib]
          simp only [mul_ite, mul_one, mul_zero]
          ring_nf
        _ = Real.log (n.factorial : Real) + Real.log (n + 1) := by
          rw [ih, hcorrection]
        _ = Real.log ((n + 1).factorial : Real) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul]
          · simp only [Nat.cast_add, Nat.cast_one]
            ring
          · positivity
          · positivity

/-- The finite sum of von Mangoldt values is Chebyshev's `psi`. -/
theorem sum_vonMangoldt_Icc_eq_psi (n : Nat) :
    (∑ d ∈ Finset.Icc 1 n, vonMangoldt d) = Chebyshev.psi n := by
  symm
  simp [Chebyshev.psi, <- Finset.Icc_add_one_left_eq_Ioc]

/-- Replacing every natural quotient by the corresponding real quotient can
only increase the factorial convolution. -/
theorem vonMangoldtFloorConvolution_le_mul_harmonic (n : Nat) :
    vonMangoldtFloorConvolution n <= (n : Real) * vonMangoldtHarmonic n := by
  rw [vonMangoldtFloorConvolution, vonMangoldtHarmonic, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
  have hdiv : ((n / d : Nat) : Real) <= (n : Real) / d :=
    Nat.cast_div_le
  calc
    vonMangoldt d * ((n / d : Nat) : Real) <=
        vonMangoldt d * ((n : Real) / d) :=
      mul_le_mul_of_nonneg_left hdiv ArithmeticFunction.vonMangoldt_nonneg
    _ = (n : Real) * (vonMangoldt d / d) := by ring

/-- A real quotient is less than one more than its natural quotient. -/
theorem real_div_lt_natDiv_add_one (n : Nat) {d : Nat} (hd : 0 < d) :
    (n : Real) / d < (n / d : Nat) + 1 := by
  rw [div_lt_iff₀ (by exact_mod_cast hd)]
  exact_mod_cast (by simpa [mul_comm] using Nat.lt_mul_div_succ n hd)

/-- The reverse floor comparison costs at most one copy of `psi(n)`. -/
theorem mul_harmonic_le_floorConvolution_add_psi (n : Nat) :
    (n : Real) * vonMangoldtHarmonic n <=
      vonMangoldtFloorConvolution n + Chebyshev.psi n := by
  rw [vonMangoldtHarmonic, vonMangoldtFloorConvolution, Finset.mul_sum,
    <- sum_vonMangoldt_Icc_eq_psi]
  rw [<- Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d hd
  have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
  have hdiv := (real_div_lt_natDiv_add_one n hdpos).le
  calc
    (n : Real) * (vonMangoldt d / d) =
        vonMangoldt d * ((n : Real) / d) := by ring
    _ <= vonMangoldt d * (((n / d : Nat) : Real) + 1) :=
      mul_le_mul_of_nonneg_left hdiv ArithmeticFunction.vonMangoldt_nonneg
    _ = vonMangoldt d * ((n / d : Nat) : Real) + vonMangoldt d := by ring

/-- The harmonic von Mangoldt sum is sandwiched between factorial and
Chebyshev expressions. -/
theorem log_factorial_div_le_harmonic_le {n : Nat} (hn : 0 < n) :
    Real.log (n.factorial : Real) / n <= vonMangoldtHarmonic n ∧
      vonMangoldtHarmonic n <=
        (Real.log (n.factorial : Real) + Chebyshev.psi n) / n := by
  have hnR : (0 : Real) < n := by exact_mod_cast hn
  constructor
  · apply (div_le_iff₀ hnR).2
    rw [<- vonMangoldtFloorConvolution_eq_log_factorial]
    simpa [mul_comm] using vonMangoldtFloorConvolution_le_mul_harmonic n
  · apply (le_div_iff₀ hnR).2
    rw [<- vonMangoldtFloorConvolution_eq_log_factorial]
    simpa [mul_comm] using mul_harmonic_le_floorConvolution_add_psi n

/-- Stirling gives the lower factorial estimate needed here. -/
theorem mul_log_sub_self_le_log_factorial {n : Nat} (hn : 0 < n) :
    (n : Real) * Real.log n - n <= Real.log (n.factorial : Real) := by
  have hstirling := Stirling.le_log_factorial_stirling (Nat.ne_of_gt hn)
  have hlogn : 0 <= Real.log (n : Real) :=
    Real.log_nonneg (by exact_mod_cast hn)
  have hlogTwoPi : 0 <= Real.log (2 * Real.pi) := by
    exact Real.log_nonneg (by nlinarith [Real.two_le_pi])
  linarith

/-- The elementary upper factorial estimate. -/
theorem log_factorial_le_mul_log (n : Nat) :
    Real.log (n.factorial : Real) <= (n : Real) * Real.log n := by
  calc
    Real.log (n.factorial : Real) <= Real.log ((n ^ n : Nat) : Real) := by
      exact Real.log_le_log (by positivity) (by exact_mod_cast n.factorial_le_pow)
    _ = (n : Real) * Real.log n := by
      rw [Nat.cast_pow, Real.log_pow]

/-- A convenient explicit error constant for the harmonic von Mangoldt sum. -/
def vonMangoldtHarmonicErrorConstant : Real := Real.log 4 + 4

/-- Uniform natural-frontier estimate for the harmonic von Mangoldt sum. -/
theorem abs_log_sub_vonMangoldtHarmonic_le {n : Nat} (hn : 0 < n) :
    abs (Real.log n - vonMangoldtHarmonic n) <=
      vonMangoldtHarmonicErrorConstant := by
  have hnR : (0 : Real) < n := by exact_mod_cast hn
  rcases log_factorial_div_le_harmonic_le hn with ⟨hlower, hupper⟩
  have hfactorialLower : Real.log (n : Real) - 1 <=
      Real.log (n.factorial : Real) / n := by
    apply (le_div_iff₀ hnR).2
    nlinarith [mul_log_sub_self_le_log_factorial hn]
  have hfactorialUpper : Real.log (n.factorial : Real) / n <= Real.log (n : Real) := by
    apply (div_le_iff₀ hnR).2
    simpa [mul_comm] using log_factorial_le_mul_log n
  have hpsi : Chebyshev.psi n / n <= Real.log 4 + 4 := by
    apply (div_le_iff₀ hnR).2
    simpa [mul_comm, add_mul] using
      (Chebyshev.psi_le_const_mul_self (x := (n : Real)) hnR.le)
  rw [abs_le]
  constructor
  · dsimp [vonMangoldtHarmonicErrorConstant]
    have : vonMangoldtHarmonic n <=
        Real.log (n : Real) + (Real.log 4 + 4) := by
      calc
        vonMangoldtHarmonic n <=
            (Real.log (n.factorial : Real) + Chebyshev.psi n) / n := hupper
        _ = Real.log (n.factorial : Real) / n + Chebyshev.psi n / n := by ring
        _ <= Real.log (n : Real) + (Real.log 4 + 4) :=
          add_le_add hfactorialUpper hpsi
    linarith
  · dsimp [vonMangoldtHarmonicErrorConstant]
    have : Real.log (n : Real) - 1 <= vonMangoldtHarmonic n :=
      hfactorialLower.trans hlower
    have hconstant : 1 <= Real.log 4 + 4 := by
      have := Real.log_nonneg (show (1 : Real) <= 4 by norm_num)
      linarith
    linarith

/-- The finite nonprime correction is nonnegative. -/
theorem finiteNonPrimeVonMangoldt_nonneg (n : Nat) :
    0 <= finiteNonPrimeVonMangoldt n := by
  exact Finset.sum_nonneg fun d _ => nonPrimeVonMangoldtTerm_nonneg d

/-- Uniform natural-frontier estimate for the classical logarithmic prime
sum. -/
theorem abs_log_sub_classicalPrimeLogSum_le {n : Nat} (hn : 0 < n) :
    abs (Real.log n - (primesThrough n).sum classicalPrimeLogTerm) <=
      vonMangoldtHarmonicErrorConstant + nonPrimeVonMangoldtBound := by
  have hdecomp := vonMangoldtHarmonic_eq_classical_add_nonPrime n
  calc
    abs (Real.log n - (primesThrough n).sum classicalPrimeLogTerm) =
        abs ((Real.log n - vonMangoldtHarmonic n) +
          finiteNonPrimeVonMangoldt n) := by
      congr 1
      linarith
    _ <= abs (Real.log n - vonMangoldtHarmonic n) +
        abs (finiteNonPrimeVonMangoldt n) := abs_add_le _ _
    _ = abs (Real.log n - vonMangoldtHarmonic n) +
        finiteNonPrimeVonMangoldt n := by
      rw [abs_of_nonneg (finiteNonPrimeVonMangoldt_nonneg n)]
    _ <= vonMangoldtHarmonicErrorConstant + nonPrimeVonMangoldtBound :=
      add_le_add (abs_log_sub_vonMangoldtHarmonic_le hn)
        (finiteNonPrimeVonMangoldt_le_bound n)

/-- At every real frontier at least `3/2`, the natural floor is positive. -/
theorem naturalPrimeFrontier_pos {x : Real} (hx : 3 / 2 <= x) :
    0 < naturalPrimeFrontier x := by
  rw [naturalPrimeFrontier]
  exact (Nat.le_floor_iff' one_ne_zero).2 (by norm_num at hx ⊢; linarith)

/-- Passing from a real frontier to its natural floor changes the logarithm
by at most one. -/
theorem abs_log_sub_log_naturalPrimeFrontier_le_one {x : Real}
    (hx : 3 / 2 <= x) :
    abs (Real.log x - Real.log (naturalPrimeFrontier x)) <= 1 := by
  let N : Nat := naturalPrimeFrontier x
  have hNnat : 0 < N := naturalPrimeFrontier_pos hx
  have hNR : (0 : Real) < N := by exact_mod_cast hNnat
  have hxpos : 0 < x := by linarith
  have hfloor : (N : Real) <= x := by
    exact Nat.floor_le hxpos.le
  have hxlt : x < (N : Real) + 1 := by
    exact Nat.lt_floor_add_one x
  have hxtwo : x <= 2 * (N : Real) := by
    have hNone : (1 : Real) <= N := by exact_mod_cast hNnat
    linarith
  have hlogLower : Real.log (N : Real) <= Real.log x :=
    Real.log_le_log hNR hfloor
  have hlogUpper : Real.log x <= Real.log 2 + Real.log (N : Real) := by
    calc
      Real.log x <= Real.log (2 * (N : Real)) :=
        Real.log_le_log hxpos hxtwo
      _ = Real.log 2 + Real.log (N : Real) := by
        rw [Real.log_mul (by norm_num) hNR.ne']
  have hlogTwo : Real.log 2 <= 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : Real) < 2 by norm_num)
    norm_num at h ⊢
    exact h
  rw [abs_of_nonneg (sub_nonneg.mpr hlogLower)]
  linarith

/-- A closed error constant for the classical logarithmic-prime Mertens
estimate on real floor frontiers. -/
def classicalPrimeLogMertensConstant : Real :=
  1 + vonMangoldtHarmonicErrorConstant + nonPrimeVonMangoldtBound

/-- Unconditional real-frontier logarithmic-prime Mertens estimate. -/
theorem realFrontier_classicalPrimeLog_error (x : Real)
    (hx : 3 / 2 <= x) :
    abs (Real.log x -
      (primesThrough (naturalPrimeFrontier x)).sum classicalPrimeLogTerm) <=
        classicalPrimeLogMertensConstant := by
  let N : Nat := naturalPrimeFrontier x
  have hN : 0 < N := naturalPrimeFrontier_pos hx
  calc
    abs (Real.log x - (primesThrough N).sum classicalPrimeLogTerm) =
        abs ((Real.log x - Real.log N) +
          (Real.log N - (primesThrough N).sum classicalPrimeLogTerm)) := by
      congr 1
      ring
    _ <= abs (Real.log x - Real.log N) +
        abs (Real.log N - (primesThrough N).sum classicalPrimeLogTerm) :=
      abs_add_le _ _
    _ <= 1 +
        (vonMangoldtHarmonicErrorConstant + nonPrimeVonMangoldtBound) :=
      add_le_add (abs_log_sub_log_naturalPrimeFrontier_le_one hx)
        (abs_log_sub_classicalPrimeLogSum_le hN)
    _ = classicalPrimeLogMertensConstant := by
      rw [classicalPrimeLogMertensConstant]
      ring

end

noncomputable section

/-- The reciprocal-prime sum through a natural frontier. -/
def primeReciprocalSum (n : Nat) : Real :=
  (primesThrough n).sum fun p => (p : Real)⁻¹

/-- The prime-supported logarithmic summand, written on all natural numbers. -/
def classicalPrimeLogIndicator (n : Nat) : Real :=
  if n.Prime then classicalPrimeLogTerm n else 0

/-- The reciprocal logarithmic weight used in Abel summation. -/
def reciprocalLogWeight (n : Nat) : Real :=
  (Real.log (n : Real))⁻¹

/-- The nonnegative first difference of the reciprocal logarithmic weight. -/
def reciprocalLogDifference (n : Nat) : Real :=
  reciprocalLogWeight n - reciprocalLogWeight (n + 1)

/-- The prime-supported logarithmic indicator sums to the existing finite
prime sum. -/
theorem sum_range_classicalPrimeLogIndicator (n : Nat) :
    (∑ k ∈ Finset.range (n + 1), classicalPrimeLogIndicator k) =
      (primesThrough n).sum classicalPrimeLogTerm := by
  rw [primesThrough, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  simp [classicalPrimeLogIndicator]

/-- On integers at least two, multiplying the logarithmic prime summand by
the reciprocal logarithm leaves the reciprocal-prime summand. -/
theorem reciprocalLogWeight_mul_indicator {n : Nat} (hn : 2 <= n) :
    reciprocalLogWeight n * classicalPrimeLogIndicator n =
      if n.Prime then (n : Real)⁻¹ else 0 := by
  by_cases hp : n.Prime
  · have hnR : (1 : Real) < n := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
    have hlog : Real.log (n : Real) ≠ 0 := ne_of_gt (Real.log_pos hnR)
    have hn0 : (n : Real) ≠ 0 := by positivity
    simp only [classicalPrimeLogIndicator, hp, if_pos, reciprocalLogWeight,
      classicalPrimeLogTerm]
    field_simp
  · simp [classicalPrimeLogIndicator, hp]

/-- The weighted indicator sum on `[2,n]` is exactly the reciprocal-prime
sum. -/
theorem sum_Ico_weighted_indicator_eq_primeReciprocalSum {n : Nat}
    (_hn : 2 <= n) :
    (∑ k ∈ Finset.Ico 2 (n + 1),
      reciprocalLogWeight k * classicalPrimeLogIndicator k) =
        primeReciprocalSum n := by
  rw [primeReciprocalSum]
  calc
    (∑ k ∈ Finset.Ico 2 (n + 1),
        reciprocalLogWeight k * classicalPrimeLogIndicator k) =
        ∑ k ∈ Finset.Ico 2 (n + 1),
          if k.Prime then (k : Real)⁻¹ else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      exact reciprocalLogWeight_mul_indicator (Finset.mem_Ico.mp hk).1
    _ = ∑ k ∈ (Finset.Ico 2 (n + 1)).filter Nat.Prime,
          (k : Real)⁻¹ := by
      rw [Finset.sum_filter]
    _ = ∑ k ∈ primesThrough n,
          (k : Real)⁻¹ := by
      apply Finset.sum_congr
      · ext k
        simp only [Finset.mem_filter, Finset.mem_Ico, mem_primesThrough]
        constructor
        · rintro ⟨⟨_, hkn⟩, hp⟩
          exact ⟨hp, by omega⟩
        · rintro ⟨hp, hkn⟩
          exact ⟨⟨hp.two_le, by omega⟩, hp⟩
      · intro k _
        rfl

/-- Reciprocal logarithms decrease on the integers at least two. -/
theorem reciprocalLogDifference_nonneg {n : Nat} (hn : 2 <= n) :
    0 <= reciprocalLogDifference n := by
  have hnR : (1 : Real) < n := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
  have hlogn : 0 < Real.log (n : Real) := Real.log_pos hnR
  have hlogs : Real.log (n : Real) <= Real.log ((n + 1 : Nat) : Real) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (Nat.le_succ n))
  exact sub_nonneg.mpr (inv_anti₀ hlogn hlogs)

/-- Abel summation expresses the reciprocal-prime sum in terms of partial
logarithmic-prime sums. -/
theorem primeReciprocalSum_eq_abel {n : Nat} (hn : 2 <= n) :
    primeReciprocalSum n =
      reciprocalLogWeight n *
          (primesThrough n).sum classicalPrimeLogTerm +
        ∑ k ∈ Finset.Ico 2 n,
          reciprocalLogDifference k *
            (primesThrough k).sum classicalPrimeLogTerm := by
  have hparts := Finset.sum_Ico_by_parts reciprocalLogWeight
    classicalPrimeLogIndicator (show 2 < n + 1 by omega)
  simp only [smul_eq_mul] at hparts
  rw [sum_Ico_weighted_indicator_eq_primeReciprocalSum hn] at hparts
  have htwo :
      (∑ k ∈ Finset.range 2, classicalPrimeLogIndicator k) = 0 := by
    rw [sum_range_classicalPrimeLogIndicator]
    have hempty : primesThrough 1 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hptwo := (mem_primesThrough.mp hp).1.two_le
      have hple := (mem_primesThrough.mp hp).2
      omega
    rw [hempty]
    simp
  rw [htwo, mul_zero, sub_zero] at hparts
  rw [sum_range_classicalPrimeLogIndicator] at hparts
  simp only [Nat.add_sub_cancel] at hparts
  rw [hparts]
  rw [sub_eq_add_neg]
  congr 1
  rw [<- Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [sum_range_classicalPrimeLogIndicator]
  simp only [reciprocalLogDifference]
  ring_nf

/-- The elementary main term produced by Abel summation. -/
def reciprocalPrimeMain (n : Nat) : Real :=
  1 + ∑ k ∈ Finset.Ico 2 n,
    (Real.log ((k + 1 : Nat) : Real) - Real.log (k : Real)) /
      Real.log ((k + 1 : Nat) : Real)

/-- A generic telescoping identity on a natural interval. -/
theorem sum_Ico_succ_sub (f : Nat -> Real) {m n : Nat} (hmn : m <= n) :
    (∑ k ∈ Finset.Ico m n, (f (k + 1) - f k)) = f n - f m := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
      rw [Finset.sum_Ico_succ_top hmn, ih]
      ring_nf

/-- The reciprocal-logarithm differences telescope. -/
theorem sum_reciprocalLogDifference {n : Nat} (hn : 2 <= n) :
    (∑ k ∈ Finset.Ico 2 n, reciprocalLogDifference k) =
      reciprocalLogWeight 2 - reciprocalLogWeight n := by
  calc
    (∑ k ∈ Finset.Ico 2 n, reciprocalLogDifference k) =
        -(∑ k ∈ Finset.Ico 2 n,
          (reciprocalLogWeight (k + 1) - reciprocalLogWeight k)) := by
      rw [<- Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      simp only [reciprocalLogDifference]
      ring_nf
    _ = -(reciprocalLogWeight n - reciprocalLogWeight 2) := by
      rw [sum_Ico_succ_sub reciprocalLogWeight hn]
    _ = reciprocalLogWeight 2 - reciprocalLogWeight n := by ring_nf

/-- The main summand is the logarithm times the reciprocal-logarithm
difference. -/
theorem log_mul_reciprocalLogDifference {n : Nat} (hn : 2 <= n) :
    Real.log (n : Real) * reciprocalLogDifference n =
      (Real.log ((n + 1 : Nat) : Real) - Real.log (n : Real)) /
        Real.log ((n + 1 : Nat) : Real) := by
  have hnR : (1 : Real) < n := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
  have hlogn : Real.log (n : Real) ≠ 0 := ne_of_gt (Real.log_pos hnR)
  have hlogsucc : Real.log ((n + 1 : Nat) : Real) ≠ 0 := by
    apply ne_of_gt
    apply Real.log_pos
    exact_mod_cast (show 1 < n + 1 by omega)
  simp only [reciprocalLogDifference, reciprocalLogWeight]
  field_simp

/-- Abel summation with the exact logarithm in place of its prime partial
sum gives `reciprocalPrimeMain`. -/
theorem reciprocalPrimeMain_eq_abelLog {n : Nat} (hn : 2 <= n) :
    reciprocalPrimeMain n =
      reciprocalLogWeight n * Real.log (n : Real) +
        ∑ k ∈ Finset.Ico 2 n,
          reciprocalLogDifference k * Real.log (k : Real) := by
  have hlogn : Real.log (n : Real) ≠ 0 := by
    apply ne_of_gt
    apply Real.log_pos
    exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
  rw [reciprocalPrimeMain]
  have hone : reciprocalLogWeight n * Real.log (n : Real) = 1 := by
    simp [reciprocalLogWeight, hlogn]
  rw [hone]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [mul_comm, log_mul_reciprocalLogDifference (Finset.mem_Ico.mp hk).1]

/-- The Abel transformation inherits only a fixed multiple of the
logarithmic-prime Mertens error. -/
theorem abs_primeReciprocalSum_sub_main_le {n : Nat} (hn : 2 <= n) :
    abs (primeReciprocalSum n - reciprocalPrimeMain n) <=
      classicalPrimeLogMertensConstant / Real.log 2 := by
  have hlog2 : 0 < Real.log (2 : Real) := Real.log_pos (by norm_num)
  have hlogn : 0 < Real.log (n : Real) := by
    apply Real.log_pos
    exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
  have hweightn : 0 <= reciprocalLogWeight n := (inv_pos.mpr hlogn).le
  have herror (k : Nat) (hk : 2 <= k) :
      abs (Real.log (k : Real) -
        (primesThrough k).sum classicalPrimeLogTerm) <=
          classicalPrimeLogMertensConstant := by
    simpa using
      realFrontier_classicalPrimeLog_error (k : Real)
        ((show (3 / 2 : Real) <= 2 by norm_num).trans (by exact_mod_cast hk))
  rw [primeReciprocalSum_eq_abel hn, reciprocalPrimeMain_eq_abelLog hn]
  have hrewrite :
      reciprocalLogWeight n * (primesThrough n).sum classicalPrimeLogTerm +
          ∑ k ∈ Finset.Ico 2 n,
            reciprocalLogDifference k *
              (primesThrough k).sum classicalPrimeLogTerm -
        (reciprocalLogWeight n * Real.log n +
          ∑ k ∈ Finset.Ico 2 n,
            reciprocalLogDifference k * Real.log k) =
      -(reciprocalLogWeight n *
          (Real.log n - (primesThrough n).sum classicalPrimeLogTerm) +
        ∑ k ∈ Finset.Ico 2 n,
          reciprocalLogDifference k *
            (Real.log k - (primesThrough k).sum classicalPrimeLogTerm)) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    ring_nf
  rw [hrewrite, abs_neg]
  calc
    abs (reciprocalLogWeight n *
          (Real.log n - (primesThrough n).sum classicalPrimeLogTerm) +
        ∑ k ∈ Finset.Ico 2 n,
          reciprocalLogDifference k *
            (Real.log k - (primesThrough k).sum classicalPrimeLogTerm)) <=
        abs (reciprocalLogWeight n *
          (Real.log n - (primesThrough n).sum classicalPrimeLogTerm)) +
        abs (∑ k ∈ Finset.Ico 2 n,
          reciprocalLogDifference k *
            (Real.log k - (primesThrough k).sum classicalPrimeLogTerm)) :=
      abs_add_le _ _
    _ <= reciprocalLogWeight n * classicalPrimeLogMertensConstant +
        ∑ k ∈ Finset.Ico 2 n,
          reciprocalLogDifference k * classicalPrimeLogMertensConstant := by
      gcongr
      · rw [abs_mul, abs_of_nonneg hweightn]
        exact mul_le_mul_of_nonneg_left (herror n hn) hweightn
      · apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro k hk
        have hk2 := (Finset.mem_Ico.mp hk).1
        have hdiff := reciprocalLogDifference_nonneg hk2
        rw [abs_mul, abs_of_nonneg hdiff]
        exact mul_le_mul_of_nonneg_left (herror k hk2) hdiff
    _ = classicalPrimeLogMertensConstant / Real.log 2 := by
      rw [<- Finset.sum_mul, sum_reciprocalLogDifference hn]
      simp only [reciprocalLogWeight]
      field_simp
      ring_nf

/-- The convergent square-series constant used for all discretization and
Euler-product corrections. -/
def naturalSquareSeries : Real :=
  ∑' n : Nat, 1 / (n : Real) ^ 2

theorem summable_naturalSquareSeries :
    Summable (fun n : Nat => 1 / (n : Real) ^ 2) :=
  (Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)

/-- A logarithmic increment is at most the corresponding reciprocal
integer. -/
theorem log_succ_sub_log_le_inv {n : Nat} (hn : 2 <= n) :
    Real.log ((n + 1 : Nat) : Real) - Real.log (n : Real) <=
      1 / (n : Real) := by
  have hn0 : (n : Real) ≠ 0 := by positivity
  have hs0 : ((n + 1 : Nat) : Real) ≠ 0 := by positivity
  have hratio : 0 < ((n + 1 : Nat) : Real) / n := by positivity
  calc
    Real.log ((n + 1 : Nat) : Real) - Real.log (n : Real) =
        Real.log (((n + 1 : Nat) : Real) / n) := by
      rw [Real.log_div hs0 hn0]
    _ <= (((n + 1 : Nat) : Real) / n) - 1 :=
      Real.log_le_sub_one_of_pos hratio
    _ = 1 / (n : Real) := by
      push_cast
      field_simp
      ring

/-- The lower Riemann increment for `1/u` is below the exact logarithmic
increment. -/
theorem mainStep_le_logLogStep {n : Nat} (hn : 2 <= n) :
    (Real.log ((n + 1 : Nat) : Real) - Real.log (n : Real)) /
        Real.log ((n + 1 : Nat) : Real) <=
      Real.log (Real.log ((n + 1 : Nat) : Real)) -
        Real.log (Real.log (n : Real)) := by
  have hlogn : 0 < Real.log (n : Real) := by
    apply Real.log_pos
    exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
  have hlogs : 0 < Real.log ((n + 1 : Nat) : Real) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < n + 1 by omega)
  have hratio : 0 < Real.log ((n + 1 : Nat) : Real) /
      Real.log (n : Real) := div_pos hlogs hlogn
  calc
    (Real.log ((n + 1 : Nat) : Real) - Real.log (n : Real)) /
        Real.log ((n + 1 : Nat) : Real) =
      1 - (Real.log ((n + 1 : Nat) : Real) /
        Real.log (n : Real))⁻¹ := by
      field_simp
    _ <= Real.log (Real.log ((n + 1 : Nat) : Real) /
        Real.log (n : Real)) := Real.one_sub_inv_le_log_of_pos hratio
    _ = Real.log (Real.log ((n + 1 : Nat) : Real)) -
        Real.log (Real.log (n : Real)) := by
      rw [Real.log_div hlogs.ne' hlogn.ne']

/-- The exact logarithmic increment is below the upper Riemann increment. -/
theorem logLogStep_le_upperStep {n : Nat} (hn : 2 <= n) :
    Real.log (Real.log ((n + 1 : Nat) : Real)) -
        Real.log (Real.log (n : Real)) <=
      (Real.log ((n + 1 : Nat) : Real) - Real.log (n : Real)) /
        Real.log (n : Real) := by
  have hlogn : 0 < Real.log (n : Real) := by
    apply Real.log_pos
    exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
  have hlogs : 0 < Real.log ((n + 1 : Nat) : Real) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < n + 1 by omega)
  have hratio : 0 < Real.log ((n + 1 : Nat) : Real) /
      Real.log (n : Real) := div_pos hlogs hlogn
  calc
    Real.log (Real.log ((n + 1 : Nat) : Real)) -
        Real.log (Real.log (n : Real)) =
      Real.log (Real.log ((n + 1 : Nat) : Real) /
        Real.log (n : Real)) := by
      rw [Real.log_div hlogs.ne' hlogn.ne']
    _ <= Real.log ((n + 1 : Nat) : Real) /
        Real.log (n : Real) - 1 :=
      Real.log_le_sub_one_of_pos hratio
    _ = (Real.log ((n + 1 : Nat) : Real) - Real.log (n : Real)) /
        Real.log (n : Real) := by
      field_simp

/-- The error between the exact and lower Riemann increments is bounded by
a square-series term. -/
theorem logLogStep_sub_mainStep_le_square {n : Nat} (hn : 2 <= n) :
    (Real.log (Real.log ((n + 1 : Nat) : Real)) -
        Real.log (Real.log (n : Real))) -
      (Real.log ((n + 1 : Nat) : Real) - Real.log (n : Real)) /
        Real.log ((n + 1 : Nat) : Real) <=
      (Real.log (2 : Real))⁻¹ ^ 2 * (1 / (n : Real) ^ 2) := by
  have hlog2 : 0 < Real.log (2 : Real) := Real.log_pos (by norm_num)
  have hlogn : Real.log (2 : Real) <= Real.log (n : Real) := by
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlogs : Real.log (2 : Real) <=
      Real.log ((n + 1 : Nat) : Real) := by
    exact Real.log_le_log (by norm_num) (by exact_mod_cast (hn.trans (Nat.le_succ n)))
  have hdelta_nonneg : 0 <=
      Real.log ((n + 1 : Nat) : Real) - Real.log (n : Real) := by
    exact sub_nonneg.mpr (Real.log_le_log (by positivity)
      (by exact_mod_cast (Nat.le_succ n)))
  have hdelta := log_succ_sub_log_le_inv hn
  have hupper := logLogStep_le_upperStep hn
  have hlogs_pos : 0 < Real.log ((n + 1 : Nat) : Real) := hlog2.trans_le hlogs
  have hlogn_pos : 0 < Real.log (n : Real) := hlog2.trans_le hlogn
  calc
    (Real.log (Real.log ((n + 1 : Nat) : Real)) -
          Real.log (Real.log (n : Real))) -
        (Real.log ((n + 1 : Nat) : Real) - Real.log (n : Real)) /
          Real.log ((n + 1 : Nat) : Real) <=
      (Real.log ((n + 1 : Nat) : Real) - Real.log (n : Real)) /
          Real.log (n : Real) -
        (Real.log ((n + 1 : Nat) : Real) - Real.log (n : Real)) /
          Real.log ((n + 1 : Nat) : Real) := sub_le_sub_right hupper _
    _ = (Real.log ((n + 1 : Nat) : Real) - Real.log (n : Real)) ^ 2 /
        (Real.log (n : Real) * Real.log ((n + 1 : Nat) : Real)) := by
      field_simp
    _ <= (1 / (n : Real)) ^ 2 /
        (Real.log (n : Real) * Real.log ((n + 1 : Nat) : Real)) := by
      apply div_le_div_of_nonneg_right
        ((sq_le_sq₀ hdelta_nonneg (by positivity)).2 hdelta)
        (mul_nonneg hlogn_pos.le hlogs_pos.le)
    _ <= (1 / (n : Real)) ^ 2 /
        (Real.log (2 : Real) * Real.log (2 : Real)) := by
      apply div_le_div_of_nonneg_left (sq_nonneg _)
        (mul_pos hlog2 hlog2)
      exact mul_le_mul hlogn hlogs hlog2.le hlogn_pos.le
    _ = (Real.log (2 : Real))⁻¹ ^ 2 * (1 / (n : Real) ^ 2) := by
      field_simp

/-- The entire Abel main term differs from `log (log n)` by a fixed
constant. -/
theorem abs_reciprocalPrimeMain_sub_logLog_le {n : Nat} (hn : 2 <= n) :
    abs (reciprocalPrimeMain n - Real.log (Real.log (n : Real))) <=
      abs (1 - Real.log (Real.log (2 : Real))) +
        (Real.log (2 : Real))⁻¹ ^ 2 * naturalSquareSeries := by
  let step : Nat -> Real := fun k =>
    (Real.log ((k + 1 : Nat) : Real) - Real.log (k : Real)) /
      Real.log ((k + 1 : Nat) : Real)
  let exactStep : Nat -> Real := fun k =>
    Real.log (Real.log ((k + 1 : Nat) : Real)) -
      Real.log (Real.log (k : Real))
  have htel : (∑ k ∈ Finset.Ico 2 n, exactStep k) =
      Real.log (Real.log (n : Real)) -
        Real.log (Real.log (2 : Real)) := by
    simpa [exactStep] using
      sum_Ico_succ_sub (fun k => Real.log (Real.log (k : Real))) hn
  have hstep (k : Nat) (hk : k ∈ Finset.Ico 2 n) :
      0 <= exactStep k - step k := by
    exact sub_nonneg.mpr (mainStep_le_logLogStep (Finset.mem_Ico.mp hk).1)
  have hsquare (k : Nat) (hk : k ∈ Finset.Ico 2 n) :
      exactStep k - step k <=
        (Real.log (2 : Real))⁻¹ ^ 2 * (1 / (k : Real) ^ 2) :=
    logLogStep_sub_mainStep_le_square (Finset.mem_Ico.mp hk).1
  have hsummable : Summable (fun k : Nat =>
      (Real.log (2 : Real))⁻¹ ^ 2 * (1 / (k : Real) ^ 2)) :=
    summable_naturalSquareSeries.mul_left _
  have hfinite :
      (∑ k ∈ Finset.Ico 2 n, (exactStep k - step k)) <=
        (Real.log (2 : Real))⁻¹ ^ 2 * naturalSquareSeries := by
    calc
      (∑ k ∈ Finset.Ico 2 n, (exactStep k - step k)) <=
          ∑ k ∈ Finset.Ico 2 n,
            (Real.log (2 : Real))⁻¹ ^ 2 * (1 / (k : Real) ^ 2) := by
        exact Finset.sum_le_sum fun k hk => hsquare k hk
      _ <= ∑' k : Nat,
          (Real.log (2 : Real))⁻¹ ^ 2 * (1 / (k : Real) ^ 2) := by
        apply hsummable.sum_le_tsum
        intro k _
        positivity
      _ = (Real.log (2 : Real))⁻¹ ^ 2 * naturalSquareSeries := by
        rw [naturalSquareSeries]
        rw [tsum_mul_left]
  have hfinite_nonneg : 0 <=
      ∑ k ∈ Finset.Ico 2 n, (exactStep k - step k) :=
    Finset.sum_nonneg fun k hk => hstep k hk
  have hid : reciprocalPrimeMain n - Real.log (Real.log (n : Real)) =
      (1 - Real.log (Real.log (2 : Real))) -
        ∑ k ∈ Finset.Ico 2 n, (exactStep k - step k) := by
    rw [reciprocalPrimeMain]
    change 1 + (∑ k ∈ Finset.Ico 2 n, step k) -
        Real.log (Real.log (n : Real)) =
      (1 - Real.log (Real.log (2 : Real))) -
        ∑ k ∈ Finset.Ico 2 n, (exactStep k - step k)
    rw [Finset.sum_sub_distrib]
    rw [htel]
    ring_nf
  rw [hid]
  calc
    abs ((1 - Real.log (Real.log (2 : Real))) -
        ∑ k ∈ Finset.Ico 2 n, (exactStep k - step k)) <=
      abs (1 - Real.log (Real.log (2 : Real))) +
        abs (∑ k ∈ Finset.Ico 2 n, (exactStep k - step k)) :=
      abs_sub _ _
    _ = abs (1 - Real.log (Real.log (2 : Real))) +
        ∑ k ∈ Finset.Ico 2 n, (exactStep k - step k) := by
      rw [abs_of_nonneg hfinite_nonneg]
    _ <= abs (1 - Real.log (Real.log (2 : Real))) +
        (Real.log (2 : Real))⁻¹ ^ 2 * naturalSquareSeries :=
      add_le_add (le_refl _) hfinite

/-- A closed reciprocal-prime Mertens error constant. -/
def reciprocalPrimeMertensConstant : Real :=
  classicalPrimeLogMertensConstant / Real.log 2 +
    abs (1 - Real.log (Real.log (2 : Real))) +
    (Real.log (2 : Real))⁻¹ ^ 2 * naturalSquareSeries

/-- Uniform natural-frontier reciprocal-prime Mertens estimate. -/
theorem abs_primeReciprocalSum_sub_logLog_le {n : Nat} (hn : 2 <= n) :
    abs (primeReciprocalSum n - Real.log (Real.log (n : Real))) <=
      reciprocalPrimeMertensConstant := by
  calc
    abs (primeReciprocalSum n - Real.log (Real.log (n : Real))) =
        abs ((primeReciprocalSum n - reciprocalPrimeMain n) +
          (reciprocalPrimeMain n - Real.log (Real.log (n : Real)))) := by
      congr 1
      ring_nf
    _ <= abs (primeReciprocalSum n - reciprocalPrimeMain n) +
        abs (reciprocalPrimeMain n - Real.log (Real.log (n : Real))) :=
      abs_add_le _ _
    _ <= reciprocalPrimeMertensConstant := by
      have habel := abs_primeReciprocalSum_sub_main_le hn
      have hmain := abs_reciprocalPrimeMain_sub_logLog_le hn
      dsimp [reciprocalPrimeMertensConstant]
      linarith

end

noncomputable section

/-- A prime `p` is a largest prime factor of `n`. -/
def IsLargestPrimeFactor (n p : Nat) : Prop :=
  p.Prime /\ p ∣ n /\ forall r, r.Prime -> r ∣ n -> r <= p

/-- A total canonical choice of largest prime factor. The default branch is
used only for `0` and `1`. -/
noncomputable def largestPrimeFactor (n : Nat) : Nat :=
  if h : n.primeFactors.Nonempty then n.primeFactors.max' h else 1

theorem primeFactors_nonempty_of_one_lt {n : Nat} (hn : 1 < n) :
    n.primeFactors.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hempty
  have hzeroOrOne := Nat.primeFactors_eq_empty.mp hempty
  omega

/-- The canonical choice is a largest prime factor for every `n > 1`. -/
theorem largestPrimeFactor_spec {n : Nat} (hn : 1 < n) :
    IsLargestPrimeFactor n (largestPrimeFactor n) := by
  classical
  have hnonempty := primeFactors_nonempty_of_one_lt hn
  have hmem : largestPrimeFactor n ∈ n.primeFactors := by
    simpa [largestPrimeFactor, hnonempty] using
      Finset.max'_mem n.primeFactors hnonempty
  refine ⟨Nat.prime_of_mem_primeFactors hmem,
    Nat.dvd_of_mem_primeFactors hmem, ?_⟩
  intro r hr hrdvd
  have hrmem : r ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hr, hrdvd, (by omega : n ≠ 0)⟩
  simpa [largestPrimeFactor, hnonempty] using
    Finset.le_max' n.primeFactors r hrmem

theorem IsLargestPrimeFactor.prime {n p : Nat} (h : IsLargestPrimeFactor n p) :
    p.Prime := h.1

theorem IsLargestPrimeFactor.dvd {n p : Nat} (h : IsLargestPrimeFactor n p) :
    p ∣ n := h.2.1

end

/-!
## Natural density of pseudoperfect numbers

The convergence theorem above implies that the pseudoperfect numbers have a
natural density. The following argument also proves that this density lies
strictly between zero and one.
-/

end Erdos469

/-! ### Upstream module `/tmp/plby-fresh/src/latest/PrimeNumberTheoremAnd/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean` -/

section

open Filter Real

/-- log^b x / x^a goes to zero at infinity if a is positive. -/
private theorem _root_.Real.tendsto_pow_log_div_pow_atTop (a : ℝ) (b : ℝ) (ha : 0 < a) :
    Filter.Tendsto (fun x ↦ log x ^ b / x^a) Filter.atTop (nhds 0) := by
  apply Asymptotics.isLittleO_iff_tendsto' _|>.mp <| isLittleO_log_rpow_rpow_atTop _ ha
  filter_upwards [eventually_gt_atTop 0] with x hx
  intro h
  rw [rpow_eq_zero hx.le ha.ne.symm] at h
  exfalso
  linarith

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/PrimeNumberTheoremAnd/Sobolev.lean` -/

section

open Real Complex MeasureTheory Filter Topology BoundedContinuousFunction SchwartzMap  BigOperators
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

@[ext] structure CS (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  h1 : ContDiff ℝ n toFun
  h2 : HasCompactSupport toFun

structure trunc extends (CS 2 ℝ) where
  h3 : (Set.Icc (-1) (1)).indicator 1 ≤ toFun
  h4 : toFun ≤ Set.indicator (Set.Ioo (-2) (2)) 1

structure W1 (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  smooth : ContDiff ℝ n toFun
  integrable : ∀ ⦃k⦄, k ≤ n → Integrable (iteratedDeriv k toFun)

abbrev W21 := W1 2 ℂ

noncomputable def funscale {E : Type*} (g : ℝ → E) (R x : ℝ) : E := g (R⁻¹ • x)

lemma contDiff_ofReal : ContDiff ℝ ∞ ofReal := by
  have key x : HasDerivAt ofReal 1 x := hasDerivAt_id x |>.ofReal_comp
  have key' : deriv ofReal = fun _ => 1 := by ext x ; exact (key x).deriv
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (key x).differentiableAt, ?_⟩
  simpa [key'] using contDiff_const

omit [NormedSpace ℝ E] in
lemma tendsto_funscale {f : ℝ → E} (hf : ContinuousAt f 0) (x : ℝ) :
    Tendsto (fun R => funscale f R x) atTop (𝓝 (f 0)) :=
  hf.tendsto.comp (by simpa using tendsto_inv_atTop_zero.mul_const x)

namespace CS

variable {f : CS n E} {R x v : ℝ}

instance : CoeFun (CS n E) (fun _ => ℝ → E) where coe := CS.toFun

instance : Coe (CS n ℝ) (CS n ℂ) where coe f := ⟨fun x => f x,
  contDiff_ofReal.of_le (mod_cast le_top) |>.comp f.h1, f.h2.comp_left (g := ofReal) rfl⟩

def neg (f : CS n E) : CS n E where
  toFun := -f
  h1 := f.h1.neg
  h2 := by simpa [HasCompactSupport, tsupport] using f.h2

instance : Neg (CS n E) where neg := neg

@[simp] lemma neg_apply {x : ℝ} : (-f) x = - (f x) := rfl

def smul (R : ℝ) (f : CS n E) : CS n E := ⟨R • f, f.h1.const_smul R, f.h2.smul_left⟩

instance : HSMul ℝ (CS n E) (CS n E) where hSMul := smul

@[simp] lemma smul_apply : (R • f) x = R • f x := rfl

lemma continuous (f : CS n E) : Continuous f := f.h1.continuous

noncomputable def deriv (f : CS (n + 1) E) : CS n E where
  toFun := _root_.deriv f
  h1 := (contDiff_succ_iff_deriv.mp f.h1).2.2
  h2 := f.h2.deriv

lemma hasDerivAt (f : CS (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  (f.h1.differentiable (by simp)).differentiableAt.hasDerivAt

lemma deriv_smul {f : CS (n + 1) E} : (R • f).deriv = R • f.deriv := by
  ext x ; exact (f.hasDerivAt x |>.const_smul R).deriv

noncomputable def scale (g : CS n E) (R : ℝ) : CS n E := by
  by_cases h : R = 0
  · exact ⟨0, contDiff_const, by simp [HasCompactSupport, tsupport]⟩
  · refine ⟨fun x => funscale g R x, ?_, ?_⟩
    · exact g.h1.comp (contDiff_const_smul R⁻¹)
    · exact g.h2.comp_smul (inv_ne_zero h)

lemma deriv_scale {f : CS (n + 1) E} : (f.scale R).deriv = R⁻¹ • f.deriv.scale R := by
  ext v ; by_cases hR : R = 0
  · simp [hR, scale, deriv]
  · simp only [scale, hR, ↓reduceDIte, smul_apply]
    exact ((f.hasDerivAt (R⁻¹ • v)).scomp v
      (by simpa using! (hasDerivAt_id v).const_smul R⁻¹)).deriv

lemma deriv_scale' {f : CS (n + 1) E} :
    (f.scale R).deriv v = R⁻¹ • f.deriv (R⁻¹ • v) := by
  rw [deriv_scale, smul_apply]
  by_cases hR : R = 0 <;> simp [hR, scale, funscale]

lemma hasDerivAt_scale (f : CS (n + 1) E) (R x : ℝ) :
    HasDerivAt (f.scale R) (R⁻¹ • f.deriv (R⁻¹ • x)) x := by
  simpa [deriv_scale'] using hasDerivAt (f.scale R) x

lemma tendsto_scale (f : CS n E) (x : ℝ) : Tendsto (fun R => f.scale R x) atTop (𝓝 (f 0)) := by
  apply (tendsto_funscale f.continuous.continuousAt x).congr'
  filter_upwards [eventually_ne_atTop 0] with R hR ; simp [scale, hR]

lemma bounded : ∃ C, ∀ v, ‖f v‖ ≤ C := by
  obtain ⟨x, hx⟩ :=
    (continuous_norm.comp f.continuous).exists_forall_ge_of_hasCompactSupport f.h2.norm
  exact ⟨_, hx⟩

end CS

namespace trunc

instance : CoeFun trunc (fun _ => ℝ → ℝ) where coe f := f.toFun

instance : Coe trunc (CS 2 ℝ) where coe := trunc.toCS

lemma nonneg (g : trunc) (x : ℝ) : 0 ≤ g x := (Set.indicator_nonneg (by simp) x).trans (g.h3 x)

lemma le_one (g : trunc) (x : ℝ) : g x ≤ 1 :=
  (g.h4 x).trans <| Set.indicator_le_self' (by simp) x

lemma zero (g : trunc) : g =ᶠ[𝓝 0] 1 := by
  have : Set.Icc (-1) 1 ∈ 𝓝 (0 : ℝ) := by apply Icc_mem_nhds <;> linarith
  exact eventually_of_mem this (fun x hx => le_antisymm (g.le_one x) (by simpa [hx] using g.h3 x))

@[simp] lemma zero_at {g : trunc} : g 0 = 1 := g.zero.eq_of_nhds

end trunc

namespace W1

instance : CoeFun (W1 n E) (fun _ => ℝ → E) where coe := W1.toFun

lemma continuous (f : W1 n E) : Continuous f := f.smooth.continuous

lemma differentiable (f : W1 (n + 1) E) : Differentiable ℝ f :=
  f.smooth.differentiable (by simp)

lemma iteratedDeriv_sub {f g : ℝ → E} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    iteratedDeriv n (f - g) = iteratedDeriv n f - iteratedDeriv n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have hf' : ContDiff ℝ n (deriv f) := hf.iterate_deriv' n 1
    have hg' : ContDiff ℝ n (deriv g) := hg.iterate_deriv' n 1
    have hfg : deriv (f - g) = deriv f - deriv g := by
      ext x ; apply deriv_sub
      · exact (hf.differentiable (by simp)).differentiableAt
      · exact (hg.differentiable (by simp)).differentiableAt
    simp_rw [iteratedDeriv_succ', ← ih hf' hg', hfg]

noncomputable def deriv (f : W1 (n + 1) E) : W1 n E where
  toFun := _root_.deriv f
  smooth := contDiff_succ_iff_deriv.mp f.smooth |>.2.2
  integrable k hk := by
    simpa [iteratedDeriv_succ'] using f.integrable (Nat.succ_le_succ hk)

lemma hasDerivAt (f : W1 (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  f.differentiable.differentiableAt.hasDerivAt

def sub (f g : W1 n E) : W1 n E where
  toFun := f - g
  smooth := f.smooth.sub g.smooth
  integrable k hk := by
    have hf : ContDiff ℝ k f := f.smooth.of_le (by simp [hk])
    have hg : ContDiff ℝ k g := g.smooth.of_le (by simp [hk])
    simpa [iteratedDeriv_sub hf hg] using (f.integrable hk).sub (g.integrable hk)

instance : Sub (W1 n E) where sub := sub

lemma integrable_iteratedDeriv_Schwarz {f : 𝓢(ℝ, ℂ)} : Integrable (iteratedDeriv n f) := by
  induction n generalizing f with
  | zero => exact f.integrable
  | succ n ih =>
      have hderiv : ⇑(SchwartzMap.derivCLM ℝ ℂ f) = _root_.deriv (f : ℝ → ℂ) := by
        funext x
        exact SchwartzMap.derivCLM_apply (𝕜 := ℝ) (F := ℂ) f x
      simpa [iteratedDeriv_succ', hderiv] using
        ih (f := SchwartzMap.derivCLM ℝ ℂ f)

noncomputable def of_Schwartz (f : 𝓢(ℝ, ℂ)) : W1 n ℂ where
  toFun := f
  smooth := f.smooth n
  integrable _ _ := integrable_iteratedDeriv_Schwarz

end W1

namespace W21

variable {f : W21}

noncomputable def norm (f : ℝ → ℂ) : ℝ :=
    (∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * (∫ v, ‖deriv (deriv f) v‖)

lemma norm_nonneg {f : ℝ → ℂ} : 0 ≤ norm f :=
  add_nonneg (integral_nonneg (fun t => by simp))
    (mul_nonneg (by positivity) (integral_nonneg (fun t => by simp)))

noncomputable instance : Norm W21 where norm := norm ∘ W1.toFun

noncomputable instance : Coe 𝓢(ℝ, ℂ) W21 where coe := W1.of_Schwartz

def ofCS2 (f : CS 2 ℂ) : W21 := by
  refine ⟨f, f.h1, fun k hk => ?_⟩ ; match k with
  | 0 => exact f.h1.continuous.integrable_of_hasCompactSupport f.h2
  | 1 => simpa using (f.h1.continuous_deriv one_le_two).integrable_of_hasCompactSupport f.h2.deriv
  | 2 => simpa [iteratedDeriv_succ] using
    (f.h1.iterate_deriv' 0 2).continuous.integrable_of_hasCompactSupport f.h2.deriv.deriv

instance : Coe (CS 2 ℂ) W21 where coe := ofCS2

instance : HMul (CS 2 ℂ) W21 (CS 2 ℂ) where
  hMul g f := ⟨g * f, g.h1.mul f.smooth, g.h2.mul_right⟩

instance : HMul (CS 2 ℝ) W21 (CS 2 ℂ) where hMul g f := (g : CS 2 ℂ) * f

lemma hf (f : W21) : Integrable f := f.integrable zero_le_two

lemma hf' (f : W21) : Integrable (deriv f) := by
  simpa [iteratedDeriv_succ] using f.integrable one_le_two

lemma hf'' (f : W21) : Integrable (deriv (deriv f))  := by
  simpa [iteratedDeriv_succ] using f.integrable le_rfl

end W21

set_option maxHeartbeats 800000 in
-- The dominated-convergence proof below needs more heartbeats in Lean 4.32.
theorem W21_approximation (f : W21) (g : trunc) :
    Tendsto (fun R => ‖f - (g.scale R * f : W21)‖) atTop (𝓝 0) := by

  -- Definitions
  let f' := f.deriv
  let f'' := f'.deriv
  let g' := (g : CS 2 ℝ).deriv
  let g'' := g'.deriv
  let h R v := 1 - g.scale R v
  let h' R := - (g.scale R).deriv
  let h'' R := - (g.scale R).deriv.deriv

  -- Properties of h
  have ch {R} : Continuous (fun v => (h R v : ℂ)) :=
    continuous_ofReal.comp <| continuous_const.sub (CS.continuous _)
  have ch' {R} : Continuous (fun v => (h' R v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have ch'' {R} : Continuous (fun v => (h'' R v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have dh R v : HasDerivAt (h R) (h' R v) v := by
    simpa [h, h', CS.deriv_scale'] using
      (CS.hasDerivAt_scale (g : CS 2 ℝ) R v).const_sub 1
  have dh' R v : HasDerivAt (h' R) (h'' R v) v := ((g.scale R).deriv.hasDerivAt v).neg
  have hh1 R v : |h R v| ≤ 1 := by
    by_cases hR : R = 0 <;>
      simp only [CS.scale, funscale, smul_eq_mul, hR, ↓reduceDIte, Pi.zero_apply, sub_zero,
        abs_one, le_refl, h]
    rw [abs_le] ; constructor <;>
    linarith [g.le_one (R⁻¹ * v), g.nonneg (R⁻¹ * v)]
  have vR v : Tendsto (fun R : ℝ => v * R⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul v

  -- Proof
  convert_to Tendsto (fun R => W21.norm (fun v => h R v * f v)) atTop (𝓝 0)
  · ext R ; change W21.norm _ = _ ; congr ; ext v ; simp [h, sub_mul] ; rfl
  rw [show (0 : ℝ) = 0 + ((4 * π ^ 2)⁻¹ : ℝ) * 0 by simp]
  refine Tendsto.add ?_ (Tendsto.const_mul _ ?_)

  · let F R v := ‖h R v * f v‖
    have eh v : ∀ᶠ R in atTop, h R v = 0 := by
      filter_upwards [(vR v).eventually g.zero, eventually_ne_atTop 0] with R hR hR'
      simp [h, hR, CS.scale, hR', funscale, mul_comm R⁻¹]
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R
      exact (ch.mul f.continuous).norm.aestronglyMeasurable
    have e2 : ∀ᶠ (n : ℝ) in atTop, ∀ᵐ (a : ℝ), ‖F n a‖ ≤ ‖f a‖ := by
      apply Eventually.of_forall ; intro R
      apply Eventually.of_forall ; intro v
      simpa [F] using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      apply tendsto_nhds_of_eventually_eq ; filter_upwards [eh v] with R hR ; simp [F, hR]
    simpa [F] using tendsto_integral_filter_of_dominated_convergence _ e1 e2 f.hf.norm e4

  · let F R v := ‖h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v‖
    convert_to Tendsto (fun R ↦ ∫ (v : ℝ), F R v) atTop (𝓝 0)
    · have this R v :
        deriv (deriv (fun v => h R v * f v)) v =
          h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v := by
        have df v : HasDerivAt f (f' v) v := f.hasDerivAt v
        have df' v : HasDerivAt f' (f'' v) v := f'.hasDerivAt v
        have l3 v : HasDerivAt (fun v => h R v * f v) (h' R v * f v + h R v * f' v) v :=
          (dh R v).ofReal_comp.mul (df v)
        have l5 : HasDerivAt (fun v => h' R v * f v) (h'' R v * f v + h' R v * f' v) v :=
          (dh' R v).ofReal_comp.mul (df v)
        have l7 : HasDerivAt (fun v => h R v * f' v) (h' R v * f' v + h R v * f'' v) v :=
          (dh R v).ofReal_comp.mul (df' v)
        have d1 : deriv (fun v => h R v * f v) = fun v => h' R v * f v + h R v * f' v :=
          funext (fun v => (l3 v).deriv)
        rw [d1]
        convert (l5.add l7).deriv using 1
        · congr 1
        · ring
      simp_rw [this, F]

    obtain ⟨c1, mg'⟩ := g'.bounded
    obtain ⟨c2, mg''⟩ := g''.bounded
    let bound v := c2 * ‖f v‖ + 2 * c1 * ‖f' v‖ + ‖f'' v‖
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R ; apply (Continuous.norm ?_).aestronglyMeasurable
      exact ((ch''.mul f.continuous).add ((continuous_const.mul ch').mul f.deriv.continuous)).add
        (ch.mul f.deriv.deriv.continuous)
    have e2 : ∀ᶠ R in atTop, ∀ᵐ (a : ℝ), ‖F R a‖ ≤ bound a := by
      have hc1 : ∀ᶠ R in atTop, ∀ v, |h' R v| ≤ c1 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have hR' : R ≠ 0 := by linarith
        have : 0 ≤ R := by linarith
        simp only [CS.deriv_scale, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg, abs_mul,
          abs_inv, abs_eq_self.mpr this, ge_iff_le, h']
        simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul]
        convert_to _ ≤ c1 * 1
        · simp
        · rw [mul_comm]
          apply mul_le_mul (mg' _)
            (inv_le_of_inv_le₀ (by linarith) (by simpa using hR)) (by positivity)
          exact (abs_nonneg _).trans (mg' 0)
      have hc2 : ∀ᶠ R in atTop, ∀ v, |h'' R v| ≤ c2 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have e1 : 0 ≤ R := by linarith
        have e2 : R⁻¹ ≤ 1 := inv_le_of_inv_le₀ (by linarith) (by simpa using hR)
        have e3 : R ≠ 0 := by linarith
        simp only [CS.deriv_scale, CS.deriv_smul, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg,
          abs_mul, abs_inv, abs_eq_self.mpr e1, ge_iff_le, h'']
        convert_to _ ≤ 1 * (1 * c2)
        · simp
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        simp only [CS.scale, e3, ↓reduceDIte, funscale, smul_eq_mul] ; apply mg''
      filter_upwards [hc1, hc2] with R hc1 hc2
      apply Eventually.of_forall ; intro v ; specialize hc1 v ; specialize hc2 v
      simp only [F, bound, norm_norm]
      refine (norm_add_le _ _).trans ?_ ; apply add_le_add
      · refine (norm_add_le _ _).trans ?_ ; apply add_le_add <;> simp only [Complex.norm_mul,
        Complex.norm_ofNat, norm_real, norm_eq_abs] <;> gcongr
      · simpa using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e3 : Integrable bound volume :=
      (((f.hf.norm).const_mul _).add ((f.hf'.norm).const_mul _)).add f.hf''.norm
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      have evg' : g' =ᶠ[𝓝 0] 0 := by
        change _root_.deriv g.toFun =ᶠ[𝓝 0] 0
        refine g.zero.deriv.trans ?_
        simp
      have evg'' : g'' =ᶠ[𝓝 0] 0 := by
        change _root_.deriv g'.toFun =ᶠ[𝓝 0] 0
        refine evg'.deriv.trans ?_
        simp
      refine tendsto_norm_zero.comp <| (ZeroAtFilter.add ?_ ?_).add ?_
      · have eh'' v : ∀ᶠ R in atTop, h'' R v = 0 := by
          filter_upwards [(vR v).eventually evg'', eventually_ne_atTop 0] with R hR hR'
          simp only [CS.deriv_scale, CS.deriv_smul, CS.neg_apply, CS.smul_apply, smul_eq_mul,
            neg_eq_zero, mul_eq_zero, inv_eq_zero, hR', false_or, h'']
          simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul, mul_comm R⁻¹]
          exact hR
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh'' v] with R hR ; simp [hR]
      · have eh' v : ∀ᶠ R in atTop, h' R v = 0 := by
          filter_upwards [(vR v).eventually evg'] with R hR
          simp [g'] at hR
          simp [h', CS.deriv_scale', mul_comm R⁻¹, hR]
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh' v] with R hR ; simp [hR]
      · rw [Filter.ZeroAtFilter]
        simpa [h] using ((g.tendsto_scale v).const_sub 1).ofReal.mul tendsto_const_nhds
    simpa [F] using tendsto_integral_filter_of_dominated_convergence bound e1 e2 e3 e4

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/PrimeNumberTheoremAnd/Fourier.lean` -/

section

open FourierTransform Real Complex MeasureTheory Filter Topology BoundedContinuousFunction
  SchwartzMap VectorFourier BigOperators

@[simp]
theorem nnnorm_eq_of_mem_circle (z : Circle) : ‖z.val‖₊ = 1 :=
  NNReal.coe_eq_one.mp z.norm_coe

@[simp]
theorem nnnorm_circle_smul (z : Circle) (s : ℂ) : ‖z • s‖₊ = ‖s‖₊ := by
  simp [show z • s = z.val * s from rfl]

@[simp] lemma F_neg {f : ℝ → ℂ} {u : ℝ} : 𝓕 (fun x => -f x) u = - 𝓕 f u := by
  simp [fourier_eq, integral_neg]

@[simp] lemma F_add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun x => f x + g x) x = 𝓕 f x + 𝓕 g x := by
  have : Continuous fun p : ℝ × ℝ ↦ ((innerₗ ℝ) p.1) p.2 := continuous_inner
  have := fourierIntegral_add continuous_fourierChar this hf hg
  exact congr_fun this x

@[simp] lemma F_sub {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun x => f x - g x) x = 𝓕 f x - 𝓕 g x := by
  simpa [sub_eq_add_neg, Pi.neg_def] using F_add hf hg.neg x

set_option backward.isDefEq.respectTransparency false in
@[simp] lemma F_mul {f : ℝ → ℂ} {c : ℂ} {u : ℝ} :
    𝓕 (fun x => c * f x) u = c * 𝓕 f u := by
  simp [fourier_real_eq, ← integral_const_mul, Real.fourierChar, Circle.exp,
    ← smul_mul_assoc, mul_smul_comm]

theorem fourierIntegral_self_add_deriv_deriv (f : W21) (u : ℝ) :
    (1 + u ^ 2) * 𝓕 (f : ℝ → ℂ) u =
      𝓕 (fun u : ℝ => (f u - (1 / (4 * π ^ 2)) * deriv^[2] f u : ℂ)) u := by
  have l1 : Integrable (fun x => (((π : ℂ) ^ 2)⁻¹ * 4⁻¹) * deriv (deriv f) x) := by
    apply Integrable.const_mul ; simpa [iteratedDeriv_succ] using f.integrable le_rfl
  have l4 : Differentiable ℝ f := f.differentiable
  have l5 : Differentiable ℝ (deriv f) := f.deriv.differentiable
  simp [f.hf, l1, add_mul, Real.fourier_deriv f.hf' l5 f.hf'', Real.fourier_deriv f.hf l4 f.hf']
  field_simp [pi_ne_zero] ; ring_nf ; simp

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/PrimeNumberTheoremAnd/Defs.lean` -/

section

open scoped ArithmeticFunction.Omega Chebyshev

noncomputable abbrev Psi (x : ℝ) : ℝ := ψ x

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/PrimeNumberTheoremAnd/Mathlib/Analysis/Asymptotics/Asymptotics.lean` -/

section

open Filter Topology

section
open Asymptotics

variable {α : Type*} {β : Type*} {E : Type*} {F : Type*} {G : Type*} {E' : Type*}
  {F' : Type*} {G' : Type*} {E'' : Type*} {F'' : Type*} {G'' : Type*} {R : Type*}
  {R' : Type*} {𝕜 : Type*} {𝕜' : Type*}

variable [Norm E] [Norm F] [Norm G]

private theorem _root_.Asymptotics.IsBigO.natCast {f g : ℝ → E} (h : f =O[atTop] g) :
    (fun n : ℕ => f n) =O[atTop] fun n : ℕ => g n :=
  h.comp_tendsto tendsto_natCast_atTop_atTop

end

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/PrimeNumberTheoremAnd/Mathlib/Algebra/Notation/Support.lean` -/

/-! ### Upstream module `/tmp/plby-fresh/src/latest/PrimeNumberTheoremAnd/SmoothExistence.lean` -/

section
set_option lang.lemmaCmd true

open MeasureTheory Set Real
open scoped ContDiff

lemma smooth_urysohn_support_Ioo {a b c d : ℝ} (h1 : a < b) (h3 : c < d) :
    ∃ Ψ : ℝ → ℝ, (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
    Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 ∧
    (Function.support Ψ = Set.Ioo a d) := by
  have := exists_contMDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    (modelWithCornersSelf ℝ ℝ) (s := Set.Iic a ∪ Set.Ici d) (t := Set.Icc b c)
    (IsClosed.union isClosed_Iic isClosed_Ici) isClosed_Icc
    (by
      simp_rw [Set.disjoint_union_left, Set.disjoint_iff, Set.subset_def,
        Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
        and_imp, imp_false, not_le, Set.mem_Ici]
      constructor <;> intros <;> linarith)
  obtain ⟨Ψ, hΨSmooth, hΨrange, hΨ0, hΨ1⟩ := this
  simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_Icc] at *
  use Ψ
  simp only [range_subset_iff, mem_Icc] at hΨrange
  refine ⟨ContMDiff.contDiff hΨSmooth, ?_, ?_, ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc a d) isCompact_Icc
    simp only [Function.support_subset_iff, ne_eq, mem_Icc, ← hΨ0, not_or]
    bound
  · apply Set.indicator_le'
    · intro x hx
      rw [hΨ1 x |>.mp, Pi.one_apply]
      simpa using hx
    · exact fun x _ ↦ (hΨrange x).1
  · intro x
    apply Set.le_indicator_apply
    · exact fun _ ↦ (hΨrange x).2
    · intro hx
      rw [← hΨ0 x |>.mp]
      simpa [-not_and, mem_Ioo, not_and_or, not_lt] using hx
  · ext x
    simp only [Function.mem_support, ne_eq, mem_Ioo, ← hΨ0, not_or, not_le]

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/PrimeNumberTheoremAnd/Wiener.lean` -/

section
set_option lang.lemmaCmd true
set_option backward.isDefEq.respectTransparency false

-- note: the opening of ArithmeticFunction introduces a notation σ that seems
-- impossible to hide, and hence parameters that are traditionally called σ will
-- have to be called σ' instead in this file.

open Real BigOperators ArithmeticFunction MeasureTheory Filter Set FourierTransform LSeries
  Asymptotics SchwartzMap
open Complex hiding log
open scoped Topology
open scoped ContDiff
variable {n : ℕ} {A a b c d u x y t σ' : ℝ} {ψ Ψ : ℝ → ℂ} {F G : ℂ → ℂ} {f : ℕ → ℂ} {𝕜 : Type}
  [RCLike 𝕜]

@[simp] lemma W21.ofCS2_toFun (ψ : CS 2 ℂ) : (W21.ofCS2 ψ).toFun = ψ.toFun := rfl

@[simp] lemma W21.sub_toFun (f g : W21) : (f - g).toFun = f.toFun - g.toFun := rfl

noncomputable
def nterm (f : ℕ → ℂ) (σ' : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else ‖f n‖ / n ^ σ'

lemma nterm_eq_norm_term {f : ℕ → ℂ} : nterm f σ' n = ‖term f σ' n‖ := by
  by_cases h : n = 0 <;> simp [nterm, term, h]

theorem norm_term_eq_nterm_re (s : ℂ) :
    ‖term f s n‖ = nterm f (s.re) n := by
  simp only [nterm, term, apply_ite (‖·‖), norm_zero, norm_div]
  apply ite_congr rfl (fun _ ↦ rfl)
  intro h
  congr
  refine norm_natCast_cpow_of_pos (by omega) s

lemma hf_coe1 (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hσ : 1 < σ') :
    ∑' i, (‖term f σ' i‖₊ : ENNReal) ≠ ⊤ := by
  simp_rw [ENNReal.tsum_coe_ne_top_iff_summable_coe, ← norm_toNNReal]
  norm_cast
  apply Summable.toNNReal
  convert hf σ' hσ with i
  simp [nterm_eq_norm_term]

instance instMeasurableSpace : MeasurableSpace Circle :=
  inferInstanceAs <| MeasurableSpace <| Subtype _
instance instBorelSpace : BorelSpace Circle :=
  inferInstanceAs <| BorelSpace <| Subtype (· ∈ Metric.sphere (0 : ℂ) 1)

-- TODO - add to mathlib

lemma first_fourier_aux1 (hψ : AEMeasurable ψ) {x : ℝ} (n : ℕ) : AEMeasurable fun (u : ℝ) ↦
    (‖fourierChar (-(u * ((1 : ℝ) / ((2 : ℝ) * π) * (n / x).log))) • ψ u‖ₑ : ENNReal) := by
  fun_prop

lemma first_fourier_aux2a :
    (2 : ℂ) * π * -(y * (1 / (2 * π) * Real.log ((n) / x))) = -(y * ((n) / x).log) := by
  calc
    _ = -(y * (((2 : ℂ) * π) / (2 * π) * Real.log ((n) / x))) := by ring
    _ = _ := by rw [div_self (by norm_num), one_mul]

lemma first_fourier_aux2 (hx : 0 < x) (n : ℕ) :
    term f σ' n * 𝐞 (-(y * (1 / (2 * π) * Real.log (n / x)))) • ψ y =
    term f (σ' + y * I) n • (ψ y * x ^ (y * I)) := by
  by_cases hn : n = 0
  · simp [term, hn]
  simp only [term, hn, ↓reduceIte]
  calc
    _ = (f n * (cexp ((2 * π * -(y * (1 / (2 * π) * Real.log (n / x)))) * I) /
        ↑((n : ℝ) ^ σ'))) • ψ y := by
      rw [Circle.smul_def, fourierChar_apply, ofReal_cpow (by norm_num)]
      simp only [one_div, mul_inv_rev, mul_neg, ofReal_neg, ofReal_mul, ofReal_ofNat, ofReal_inv,
        neg_mul, smul_eq_mul, ofReal_natCast]
      ring
    _ = (f n * (x ^ (y * I) / n ^ (σ' + y * I))) • ψ y := by
      congr 2
      have l1 : 0 < (n : ℝ) := by simpa using Nat.pos_iff_ne_zero.mpr hn
      have l2 : (x : ℂ) ≠ 0 := by simp [hx.ne.symm]
      have l3 : (n : ℂ) ≠ 0 := by simp [hn]
      rw [Real.rpow_def_of_pos l1, Complex.cpow_def_of_ne_zero l2, Complex.cpow_def_of_ne_zero l3]
      push_cast
      simp_rw [← Complex.exp_sub]
      congr 1
      rw [first_fourier_aux2a, Real.log_div l1.ne.symm hx.ne.symm]
      push_cast
      rw [Complex.ofReal_log hx.le]
      ring
    _ = _ := by simp ; group

set_option backward.isDefEq.respectTransparency false in
lemma first_fourier (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hsupp : Integrable ψ) (hx : 0 < x) (hσ : 1 < σ') :
    ∑' n : ℕ, term f σ' n * (𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))) =
    ∫ t : ℝ, LSeries f (σ' + t * I) * ψ t * x ^ (t * I) := by

  calc
    _ = ∑' n, term f σ' n * ∫ (v : ℝ), 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      simp only [Real.fourier_eq]
      simp only [one_div, mul_inv_rev, RCLike.inner_apply', conj_trivial]
    _ = ∑' n, ∫ (v : ℝ), term f σ' n * 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      simp [integral_const_mul]
    _ = ∫ (v : ℝ), ∑' n, term f σ' n * 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      refine (integral_tsum ?_ ?_).symm
      · refine fun _ ↦ AEMeasurable.aestronglyMeasurable ?_
        have := hsupp.aemeasurable
        fun_prop
      · simp only [enorm_mul]
        simp_rw [lintegral_const_mul'' _ (first_fourier_aux1 hsupp.aemeasurable _)]
        calc
          _ = (∑' (i : ℕ), ‖term f σ' i‖ₑ) * ∫⁻ (a : ℝ), ‖ψ a‖ₑ ∂volume := by
            simp [ENNReal.tsum_mul_right, enorm_eq_nnnorm]
          _ ≠ ⊤ := ENNReal.mul_ne_top (hf_coe1 hf hσ)
            (ne_top_of_lt hsupp.2)
    _ = _ := by
      congr 1; ext y
      simp_rw [mul_assoc (LSeries _ _), ← smul_eq_mul (a := (LSeries _ _)), LSeries]
      rw [← Summable.tsum_smul_const]
      · simp_rw [first_fourier_aux2 hx]
      · apply Summable.of_norm
        convert hf σ' hσ with n
        rw [norm_term_eq_nterm_re]
        simp

@[continuity]
lemma continuous_multiplicative_ofAdd : Continuous (⇑Multiplicative.ofAdd : ℝ → ℝ) := ⟨fun _ ↦ id⟩


lemma second_fourier_integrable_aux1a (hσ : 1 < σ') :
    IntegrableOn (fun (x : ℝ) ↦ cexp (-((x : ℂ) * ((σ' : ℂ) - 1)))) (Ici (-Real.log x)) := by
  norm_cast
  suffices IntegrableOn (fun (x : ℝ) ↦ (rexp (-(x * (σ' - 1))))) (Ici (-x.log)) _ from this.ofReal
  simp_rw [fun (a x : ℝ) ↦ (by ring : -(x * a) = -a * x)]
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  apply exp_neg_integrableOn_Ioi
  linarith

lemma second_fourier_integrable_aux1 (hcont : Measurable ψ) (hsupp : Integrable ψ) (hσ : 1 < σ') :
    let ν : Measure (ℝ × ℝ) := (volume.restrict (Ici (-Real.log x))).prod volume
    Integrable (Function.uncurry fun (u : ℝ) (a : ℝ) ↦ ((rexp (-u * (σ' - 1))) : ℂ) •
    (𝐞 (Multiplicative.ofAdd (-(a * (u / (2 * π))))) : ℂ) • ψ a) ν := by
  intro ν
  constructor
  · apply Measurable.aestronglyMeasurable
    -- TODO: find out why fun_prop does not play well with Multiplicative.ofAdd
    simp only [neg_mul, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_sub, ofReal_one,
      Multiplicative.ofAdd, Equiv.coe_fn_mk, smul_eq_mul]
    fun_prop
  · let f1 : ℝ → ENNReal := fun a1 ↦ ‖cexp (-(↑a1 * (↑σ' - 1)))‖ₑ
    let f2 : ℝ → ENNReal := fun a2 ↦ ‖ψ a2‖ₑ
    suffices ∫⁻ (a : ℝ × ℝ), f1 a.1 * f2 a.2 ∂ν < ⊤ by
      simpa [hasFiniteIntegral_iff_enorm, enorm_eq_nnnorm, Function.uncurry]
    refine (lintegral_prod_mul ?_ ?_).trans_lt ?_ <;> try fun_prop
    exact ENNReal.mul_lt_top (second_fourier_integrable_aux1a hσ).2 hsupp.2

lemma second_fourier_integrable_aux2 (hσ : 1 < σ') :
    IntegrableOn (fun (u : ℝ) ↦ cexp ((1 - ↑σ' - ↑t * I) * ↑u)) (Ioi (-Real.log x)) := by
  refine (integrable_norm_iff (Measurable.aestronglyMeasurable <| by fun_prop)).mp ?_
  suffices IntegrableOn (fun a ↦ rexp (-(σ' - 1) * a)) (Ioi (-x.log)) _ by simpa [Complex.norm_exp]
  apply exp_neg_integrableOn_Ioi
  linarith

lemma second_fourier_aux (hx : 0 < x) :
    -(cexp (-((1 - ↑σ' - ↑t * I) * ↑(Real.log x))) / (1 - ↑σ' - ↑t * I)) =
    ↑(x ^ (σ' - 1)) * (↑σ' + ↑t * I - 1)⁻¹ * ↑x ^ (↑t * I) := by
  calc
    _ = cexp (↑(Real.log x) * ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [← div_neg]; ring_nf
    _ = (x ^ ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (ne_of_gt hx)), Complex.ofReal_log hx.le]
    _ = (x ^ ((σ' : ℂ) - 1)) * (x ^ (↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [Complex.cpow_add _ _ (ofReal_ne_zero.mpr (ne_of_gt hx))]
    _ = _ := by rw [ofReal_cpow hx.le]; push_cast; ring

set_option backward.isDefEq.respectTransparency false in
lemma second_fourier (hcont : Measurable ψ) (hsupp : Integrable ψ)
    {x σ' : ℝ} (hx : 0 < x) (hσ : 1 < σ') :
    ∫ u in Ici (-log x), Real.exp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
    (x^(σ' - 1) : ℝ) * ∫ t, (1 / (σ' + t * I - 1)) * ψ t * x^(t * I) ∂ volume := by

  conv in ↑(rexp _) * _ => { rw [Real.fourier_real_eq, ← smul_eq_mul, ← integral_smul] }
  rw [MeasureTheory.integral_integral_swap]
  swap
  · exact second_fourier_integrable_aux1 hcont hsupp hσ
  rw [← integral_const_mul]
  congr 1; ext t
  dsimp [Real.fourierChar, Circle.exp]

  simp_rw [mul_smul_comm, ← smul_mul_assoc, integral_mul_const]
  rw [fun (a b d : ℂ) ↦ show a * (b * (ψ t) * d) = (a * b * d) * ψ t by ring]
  congr 1
  conv =>
    lhs
    enter [2]
    ext a
    rw [AddChar.coe_mk, Submonoid.mk_smul, smul_eq_mul]
  push_cast
  simp_rw [← Complex.exp_add]
  have (u : ℝ) :
      2 * ↑π * -(↑t * (↑u / (2 * ↑π))) * I + -↑u * (↑σ' - 1) = (1 - σ' - t * I) * u := calc
    _ = -↑u * (↑σ' - 1) + (2 * ↑π) / (2 * ↑π) * -(↑t * ↑u) * I := by ring
    _ = -↑u * (↑σ' - 1) + 1 * -(↑t * ↑u) * I := by rw [div_self (by norm_num)]
    _ = _ := by ring
  simp_rw [this]
  let c : ℂ := (1 - ↑σ' - ↑t * I)
  have : c ≠ 0 := by simp [Complex.ext_iff, c, sub_ne_zero.mpr hσ.ne]
  let f' (u : ℝ) := cexp (c * u)
  let f := fun (u : ℝ) ↦ (f' u) / c
  have hderiv : ∀ u ∈ Ici (-Real.log x), HasDerivAt f (f' u) u := by
    intro u _
    rw [show f' u = cexp (c * u) * (c * 1) / c by simp only [f']; field_simp]
    exact (hasDerivAt_id' u).ofReal_comp.const_mul c |>.cexp.div_const c
  have hf : Tendsto f atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    suffices Tendsto (fun (x : ℝ) ↦ ‖cexp (c * ↑x)‖ / ‖c‖) atTop (𝓝 (0 / ‖c‖)) by
      simpa [f, f'] using this
    apply Filter.Tendsto.div_const
    suffices Tendsto (· * (1 - σ')) atTop atBot by simpa [Complex.norm_exp, mul_comm (1 - σ'), c]
    exact Tendsto.atTop_mul_const_of_neg (by linarith) fun ⦃s⦄ h ↦ h
  rw [integral_Ici_eq_integral_Ioi,
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (second_fourier_integrable_aux2 hσ) hf]
  simpa [f, f'] using second_fourier_aux hx

lemma one_add_sq_pos (u : ℝ) : 0 < 1 + u ^ 2 := zero_lt_one.trans_le (by simpa using sq_nonneg u)

lemma decay_bounds_key (f : W21) (u : ℝ) : ‖𝓕 (f : ℝ → ℂ) u‖ ≤ ‖f‖ * (1 + u ^ 2)⁻¹ := by
  have l1 : 0 < 1 + u ^ 2 := one_add_sq_pos _
  have l2 : 1 + u ^ 2 = ‖(1 : ℂ) + u ^ 2‖ := by
    norm_cast ; simp only [Real.norm_eq_abs, abs_eq_self.2 l1.le]
  have l3 : ‖1 / ((4 : ℂ) * ↑π ^ 2)‖ ≤ (4 * π ^ 2)⁻¹ := by simp
  have key := fourierIntegral_self_add_deriv_deriv f u
  simp only [Function.iterate_succ _ 1, Function.iterate_one, Function.comp_apply] at key
  rw [F_sub f.hf (f.hf''.const_mul (1 / (4 * ↑π ^ 2)))] at key
  rw [← div_eq_mul_inv, le_div_iff₀ l1, mul_comm, l2, ← norm_mul, key, sub_eq_add_neg]
  apply norm_add_le _ _ |>.trans
  change _ ≤ W21.norm _
  rw [norm_neg, F_mul, norm_mul, W21.norm]
  gcongr <;> apply VectorFourier.norm_fourierIntegral_le_integral_norm

lemma decay_bounds_cor (ψ : W21) :
    ∃ C : ℝ, ∀ u, ‖𝓕 (ψ : ℝ → ℂ) u‖ ≤ C / (1 + u ^ 2) := by
  simpa only [div_eq_mul_inv] using ⟨_, decay_bounds_key ψ⟩

set_option backward.isDefEq.respectTransparency false in
@[continuity, fun_prop] lemma continuous_FourierIntegral (ψ : W21) : Continuous (𝓕 (ψ : ℝ → ℂ)) :=
  VectorFourier.fourierIntegral_continuous continuous_fourierChar
    (by simp only [innerₗ_apply_apply, RCLike.inner_apply', conj_trivial, continuous_mul])
    ψ.hf

lemma W21.integrable_fourier (ψ : W21) (hc : c ≠ 0) :
    Integrable fun u ↦ 𝓕 (ψ : ℝ → ℂ) (u / c) := by
  have l1 (C) : Integrable (fun u ↦ C / (1 + (u / c) ^ 2)) volume := by
    simpa [div_eq_mul_inv] using (integrable_inv_one_add_sq.comp_div hc).const_mul C
  have l2 : AEStronglyMeasurable (fun u ↦ 𝓕 (ψ : ℝ → ℂ) (u / c)) volume := by
    apply Continuous.aestronglyMeasurable ; fun_prop
  obtain ⟨C, h⟩ := decay_bounds_cor ψ
  apply @Integrable.mono' ℝ ℂ _ volume _ _ (fun u => C / (1 + (u / c) ^ 2)) (l1 C) l2 ?_
  apply Eventually.of_forall (fun x => h _)

lemma continuous_LSeries_aux (hf : Summable (nterm f σ')) :
    Continuous fun x : ℝ => LSeries f (σ' + x * I) := by

  have l1 i : Continuous fun x : ℝ ↦ term f (σ' + x * I) i := by
    by_cases h : i = 0
    · simpa [h] using continuous_const
    · simp only [LSeries.term, h, ↓reduceIte]
      exact continuous_const.div₀
        (continuous_const.cpow (by fun_prop) (fun x => by simp [h]))
        (fun x => by simp [h])
  have l2 n (x : ℝ) : ‖term f (σ' + x * I) n‖ = nterm f σ' n := by
    by_cases h : n = 0
    · simp [h, nterm]
    · simp [h, nterm, cpow_add _ _ (Nat.cast_ne_zero.mpr h),
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h)]
  exact continuous_tsum l1 hf (fun n x => le_of_eq (l2 n x))

-- Here compact support is used but perhaps it is not necessary
set_option backward.isDefEq.respectTransparency false in
lemma limiting_fourier_aux (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (ψ : CS 2 ℂ) (hx : 1 ≤ x) (σ' : ℝ)
    (hσ' : 1 < σ') :
    ∑' n, term f σ' n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
    A * (x ^ (1 - σ') : ℝ) * ∫ u in Ici (- log x), rexp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ)
      (u / (2 * π)) = ∫ t : ℝ, G (σ' + t * I) * ψ t * x ^ (t * I) := by
  have hint : Integrable ψ := ψ.h1.continuous.integrable_of_hasCompactSupport ψ.h2
  have l3 : 0 < x := zero_lt_one.trans_le hx
  have l1 (σ') (hσ' : 1 < σ') := first_fourier hf hint l3 hσ'
  have l2 (σ') (hσ' : 1 < σ') := second_fourier ψ.h1.continuous.measurable hint l3 hσ'
  have l8 : Continuous fun t : ℝ ↦ (x : ℂ) ^ (t * I) :=
    continuous_const.cpow (continuous_ofReal.mul continuous_const) (by simp [l3])
  have l6 : Continuous fun t : ℝ ↦ LSeries f (↑σ' + ↑t * I) * ψ t * ↑x ^ (↑t * I) := by
    apply ((continuous_LSeries_aux (hf _ hσ')).mul ψ.h1.continuous).mul l8
  have l4 : Integrable fun t : ℝ ↦ LSeries f (↑σ' + ↑t * I) * ψ t * ↑x ^ (↑t * I) := by
    exact l6.integrable_of_hasCompactSupport ψ.h2.mul_left.mul_right
  have e2 (u : ℝ) : σ' + u * I - 1 ≠ 0 := by
    intro h ; have := congr_arg Complex.re h ; simp at this ; linarith
  have l7 : Continuous fun a ↦ A * ↑(x ^ (1 - σ')) * (↑(x ^ (σ' - 1)) *
      (1 / (σ' + a * I - 1) * ψ a * x ^ (a * I))) := by
    simp only [one_div, ← mul_assoc]
    refine ((continuous_const.mul <| Continuous.inv₀ ?_ e2).mul ψ.h1.continuous).mul l8
    fun_prop
  have l5 : Integrable fun a ↦ A * ↑(x ^ (1 - σ')) * (↑(x ^ (σ' - 1)) *
      (1 / (σ' + a * I - 1) * ψ a * x ^ (a * I))) := by
    apply l7.integrable_of_hasCompactSupport
    exact ψ.h2.mul_left.mul_right.mul_left.mul_left

  simp_rw [l1 σ' hσ', l2 σ' hσ', ← integral_const_mul, ← integral_sub l4 l5]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  have e1 : 1 < ((σ' : ℂ) + (u : ℂ) * I).re := by simp [hσ']
  simp_rw [hG' e1, sub_mul, ← mul_assoc]
  simp only [one_div, sub_right_inj, mul_eq_mul_right_iff, cpow_eq_zero_iff, ofReal_eq_zero, ne_eq,
    mul_eq_zero, I_ne_zero, or_false]
  left ; left
  field_simp [e2]
  norm_cast
  simp [mul_assoc, ← rpow_add l3]

section nabla

variable {α E : Type*} [OfNat α 1] [Add α] [Sub α] {u : α → ℂ}

def cumsum [AddCommMonoid E] (u : ℕ → E) (n : ℕ) : E := ∑ i ∈ Finset.range n, u i

def nabla [Sub E] (u : α → E) (n : α) : E := u (n + 1) - u n

/- TODO nnabla is redundant -/
def nnabla [Sub E] (u : α → E) (n : α) : E := u n - u (n + 1)

def shift (u : α → E) (n : α) : E := u (n + 1)

@[simp] lemma cumsum_zero [AddCommMonoid E] {u : ℕ → E} : cumsum u 0 = 0 := by simp [cumsum]

lemma cumsum_succ [AddCommMonoid E] {u : ℕ → E} (n : ℕ) :
    cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, Finset.sum_range_succ]

@[simp] lemma nabla_cumsum [AddCommGroup E] {u : ℕ → E} : nabla (cumsum u) = u := by
  ext n ; simp [nabla, cumsum, Finset.range_add_one]

lemma neg_cumsum [AddCommGroup E] {u : ℕ → E} : -(cumsum u) = cumsum (-u) :=
  funext (fun n => by simp [cumsum])

lemma cumsum_nonneg {u : ℕ → ℝ} (hu : 0 ≤ u) : 0 ≤ cumsum u :=
  fun _ => Finset.sum_nonneg (fun i _ => hu i)

omit [Sub α] in
lemma neg_nabla [Ring E] {u : α → E} : -(nabla u) = nnabla u := by ext n ; simp [nabla, nnabla]

omit [Sub α] in
@[simp] lemma nnabla_mul [Ring E] {u : α → E} {c : E} :
    nnabla (fun n => c * u n) = c • nnabla u := by
  ext n ; simp [nnabla, mul_sub]

end nabla

private lemma _root_.Finset.sum_shift_front {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = u 0 + cumsum (shift u) n := by
  simp_rw [add_comm n, cumsum, Finset.sum_range_add, Finset.sum_range_one, add_comm 1] ; rfl

private lemma _root_.Finset.sum_shift_back {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, Finset.range_add_one, add_comm]

lemma summation_by_parts {E : Type*} [Ring E] {a A b : ℕ → E} (ha : a = nabla A) {n : ℕ} :
    cumsum (a * b) (n + 1) = A (n + 1) * b n - A 0 * b 0 -
    cumsum (shift A * fun i => (b (i + 1) - b i)) n := by
  have l1 : ∑ x ∈ Finset.range (n + 1), A (x + 1) * b x = ∑ x ∈ Finset.range n,
      A (x + 1) * b x + A (n + 1) * b n :=
    Finset.sum_shift_back
  have l2 : ∑ x ∈ Finset.range (n + 1), A x * b x = A 0 * b 0 + ∑ x ∈ Finset.range n,
      A (x + 1) * b (x + 1) :=
    Finset.sum_shift_front
  simp only [cumsum, ha, Pi.mul_apply, nabla, sub_mul, Finset.sum_sub_distrib, l1, l2, shift,
    mul_sub]
  abel

lemma summation_by_parts' {E : Type*} [Ring E] {a b : ℕ → E} {n : ℕ} :
    cumsum (a * b) (n + 1) = cumsum a (n + 1) * b n - cumsum (shift (cumsum a) * nabla b) n := by
  change cumsum (a * b) (n + 1) =
    cumsum a (n + 1) * b n - cumsum (shift (cumsum a) * (fun i => b (i + 1) - b i)) n
  simpa using summation_by_parts (a := a) (b := b) (A := cumsum a) (by simp)

lemma summation_by_parts'' {E : Type*} [Ring E] {a b : ℕ → E} :
    shift (cumsum (a * b)) = shift (cumsum a) * b - cumsum (shift (cumsum a) * nabla b) := by
  ext n ; apply summation_by_parts'

lemma summable_iff_bounded {u : ℕ → ℝ} (hu : 0 ≤ u) :
    Summable u ↔ BoundedAtFilter atTop (cumsum u) := by
  have l1 : (cumsum u =O[atTop] 1) ↔ _ := isBigO_one_nat_atTop_iff
  have l2 n : ‖cumsum u n‖ = cumsum u n := by simpa using cumsum_nonneg hu n
  simp only [BoundedAtFilter, l1, l2]
  constructor <;> intro ⟨C, h1⟩
  · exact ⟨C, fun n => sum_le_hasSum _ (fun i _ => hu i) h1⟩
  · exact summable_of_sum_range_le hu h1

private lemma _root_.Filter.EventuallyEq.summable {u v : ℕ → ℝ} (h : u =ᶠ[atTop] v) (hu : Summable v) :
    Summable u :=
  summable_of_isBigO_nat hu h.isBigO

lemma summable_congr_ae {u v : ℕ → ℝ} (huv : u =ᶠ[atTop] v) : Summable u ↔ Summable v := by
  constructor <;> intro h <;> simp [huv.summable, huv.symm.summable, h]

lemma BoundedAtFilter.add_const {u : ℕ → ℝ} {c : ℝ} :
    BoundedAtFilter atTop (fun n => u n + c) ↔ BoundedAtFilter atTop u := by
  have : u = fun n => (u n + c) + (-c) := by ext n ; ring
  simp only [BoundedAtFilter]
  constructor <;> intro h
  on_goal 1 => rw [this]
  all_goals { exact h.add (const_boundedAtFilter _ _) }

lemma BoundedAtFilter.comp_add {u : ℕ → ℝ} {N : ℕ} :
    BoundedAtFilter atTop (fun n => u (n + N)) ↔ BoundedAtFilter atTop u := by
  simp only [BoundedAtFilter, isBigO_iff, norm_eq_abs, Pi.one_apply, one_mem,
    CStarRing.norm_of_mem_unitary, mul_one, eventually_atTop]
  constructor <;> intro ⟨C, n₀, h⟩ <;> use C
  · refine ⟨n₀ + N, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (m := N) (n := n) (by grind)
    exact h _ <| Nat.add_le_add_iff_right.mp hn
  · exact ⟨n₀, fun n hn => h _ (by grind)⟩

lemma summable_iff_bounded' {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, 0 ≤ u n) :
    Summable u ↔ BoundedAtFilter atTop (cumsum u) := by
  obtain ⟨N, hu⟩ := eventually_atTop.mp hu
  have e2 : cumsum (fun i ↦ u (i + N)) = fun n => cumsum u (n + N) - cumsum u N := by
    ext n ; simp_rw [cumsum, add_comm _ N, Finset.sum_range_add] ; ring
  rw [← summable_nat_add_iff N, summable_iff_bounded (fun n => hu _ <| Nat.le_add_left N n), e2]
  simp_rw [sub_eq_add_neg, BoundedAtFilter.add_const, BoundedAtFilter.comp_add]

lemma bounded_of_shift {u : ℕ → ℝ} (h : BoundedAtFilter atTop (shift u)) :
    BoundedAtFilter atTop u := by
  simp only [BoundedAtFilter, isBigO_iff, eventually_atTop] at h ⊢
  obtain ⟨C, N, hC⟩ := h
  refine ⟨C, N + 1, fun n hn => ?_⟩
  simp only [shift] at hC
  have r1 : n - 1 ≥ N := Nat.le_sub_one_of_lt hn
  have r2 : n - 1 + 1 = n := by omega
  simpa [r2] using hC (n - 1) r1

lemma dirichlet_test' {a b : ℕ → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hAb : BoundedAtFilter atTop (shift (cumsum a) * b)) (hbb : ∀ᶠ n in atTop, b (n + 1) ≤ b n)
    (h : Summable (shift (cumsum a) * nnabla b)) : Summable (a * b) := by
  have l1 : ∀ᶠ n in atTop, 0 ≤ (shift (cumsum a) * nnabla b) n := by
    filter_upwards [hbb] with n hb
    exact mul_nonneg (by simpa [shift, cumsum] using Finset.sum_nonneg' ha) (sub_nonneg.mpr hb)
  rw [summable_iff_bounded (mul_nonneg ha hb)]
  rw [summable_iff_bounded' l1] at h
  apply bounded_of_shift
  simpa only [summation_by_parts'', sub_eq_add_neg, neg_cumsum, ← mul_neg, neg_nabla]
    using hAb.add h

lemma exists_antitone_of_eventually {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, u (n + 1) ≤ u n) :
    ∃ v : ℕ → ℝ, range v ⊆ range u ∧ Antitone v ∧ v =ᶠ[atTop] u := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hu
  let v (n : ℕ) := u (if n < N then N else n)
  refine ⟨v, ?_, ?_, ?_⟩
  · exact fun x ⟨n, hn⟩ => ⟨if n < N then N else n, hn⟩
  · refine antitone_nat_of_succ_le (fun n => ?_)
    by_cases h : n < N
    · by_cases h' : n + 1 < N <;> simp [v, h, h']
      have : n + 1 = N := by linarith
      simp [this]
    · have : ¬(n + 1 < N) := by linarith
      simp only [this, ↓reduceIte, h, ge_iff_le, v] ; apply hN ; linarith
  · have : ∀ᶠ n in atTop, ¬(n < N) := by simpa using ⟨N, fun b hb => by linarith⟩
    filter_upwards [this] with n hn ; simp [v, hn]

lemma summable_inv_mul_log_sq : Summable (fun n : ℕ => (n * (Real.log n) ^ 2)⁻¹) := by
  let u (n : ℕ) := (n * (Real.log n) ^ 2)⁻¹
  have l7 : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    tendsto_atTop.mp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) 1
  have l8 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  have l9 : ∀ᶠ n in atTop, u (n + 1) ≤ u n := by
    filter_upwards [l7, l8] with n l2 l8; dsimp [u]; gcongr <;> simp
  obtain ⟨v, l1, l2, l3⟩ := exists_antitone_of_eventually l9
  rw [summable_congr_ae l3.symm]
  have l4 (n : ℕ) : 0 ≤ v n := by obtain ⟨k, hk⟩ := l1 ⟨n, rfl⟩ ; rw [← hk] ; positivity
  apply (summable_condensed_iff_of_nonneg l4 (fun _ _ _ a ↦ l2 a)).mp
  suffices this : ∀ᶠ k : ℕ in atTop, 2 ^ k * v (2 ^ k) = ((k : ℝ) ^ 2)⁻¹ * ((Real.log 2) ^ 2)⁻¹ by
    exact (summable_congr_ae this).mpr <| (Real.summable_nat_pow_inv.mpr one_lt_two).mul_right _
  have l5 : ∀ᶠ k in atTop, v (2 ^ k) = u (2 ^ k) :=
    l3.comp_tendsto <| tendsto_pow_atTop_atTop_of_one_lt Nat.le.refl
  filter_upwards [l5, l8] with k l5 l8
  simp only [l5, mul_inv_rev, Nat.cast_pow, Nat.cast_ofNat, log_pow, u]
  field_simp

lemma tendsto_mul_add_atTop {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun x => a * x + b) atTop atTop :=
  tendsto_atTop_add_const_right _ b (tendsto_id.const_mul_atTop ha)

lemma isLittleO_const_of_tendsto_atTop {α : Type*} [Preorder α] (a : ℝ) {f : α → ℝ}
    (hf : Tendsto f atTop atTop) : (fun _ => a) =o[atTop] f := by
  simp [tendsto_norm_atTop_atTop.comp hf]

lemma isLittleO_mul_add_sq (a b : ℝ) : (fun x => a * x + b) =o[atTop] (fun x => x ^ 2) := by
  apply IsLittleO.add
  · apply IsLittleO.const_mul_left ; simpa using isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) one_lt_two
  · apply isLittleO_const_of_tendsto_atTop _ <| tendsto_pow_atTop (by linarith)

lemma log_mul_add_isBigO_log {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (fun x => Real.log (a * x + b)) =O[atTop] Real.log := by
  apply IsBigO.of_bound (2 : ℕ)
  have l2 : ∀ᶠ x : ℝ in atTop, 0 ≤ log x := tendsto_atTop.mp tendsto_log_atTop 0
  have l3 : ∀ᶠ x : ℝ in atTop, 0 ≤ log (a * x + b) :=
    tendsto_atTop.mp (tendsto_log_atTop.comp (tendsto_mul_add_atTop ha b)) 0
  have l5 : ∀ᶠ x : ℝ in atTop, 1 ≤ a * x + b := tendsto_atTop.mp (tendsto_mul_add_atTop ha b) 1
  have l1 : ∀ᶠ x : ℝ in atTop, a * x + b ≤ x ^ 2 := by
    filter_upwards [(isLittleO_mul_add_sq a b).eventuallyLE, l5] with x r2 l5
    simpa [abs_eq_self.mpr (zero_le_one.trans l5)] using r2
  filter_upwards [l1, l2, l3, l5] with x l1 l2 l3 l5
  simpa [abs_eq_self.mpr l2, abs_eq_self.mpr l3, Real.log_pow] using
    Real.log_le_log (by linarith) l1

lemma isBigO_log_mul_add {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Real.log =O[atTop] (fun x => Real.log (a * x + b)) := by
  convert (log_mul_add_isBigO_log (b := -b / a) (inv_pos.mpr ha)).comp_tendsto
    (tendsto_mul_add_atTop (b := b) ha) using 1
  · ext x
    simp only [Function.comp_apply]
    congr
    field_simp
    simp
  · rfl

lemma log_isbigo_log_div {d : ℝ} (hb : 0 < d) :
    (fun n ↦ Real.log n) =O[atTop] (fun n ↦ Real.log (n / d)) := by
  convert isBigO_log_mul_add (inv_pos.mpr hb) 0 using 1; simp only [add_zero]; field_simp

private lemma _root_.Asymptotics.IsBigO.add_isLittleO_right {f g : ℝ → ℝ} (h : g =o[atTop] f) :
    f =O[atTop] (f + g) := by
  rw [isLittleO_iff] at h ; specialize h (c := 2⁻¹) (by norm_num)
  rw [isBigO_iff'']
  refine ⟨2⁻¹, by norm_num, ?_⟩
  filter_upwards [h] with x h
  simp only [norm_eq_abs, Pi.add_apply] at h ⊢
  calc _ = |f x| - 2⁻¹ * |f x| := by ring
       _ ≤ |f x| - |g x| := by linarith
       _ ≤ |(|f x| - |g x|)| := le_abs_self _
       _ ≤ _ := by rw [← sub_neg_eq_add, ← abs_neg (g x)] ; exact abs_abs_sub_abs_le (f x) (-g x)

private lemma _root_.Asymptotics.IsBigO.sq {α : Type*} [Preorder α] {f g : α → ℝ} (h : f =O[atTop] g) :
    (fun n ↦ f n ^ 2) =O[atTop] (fun n => g n ^ 2) := by
  simpa [pow_two] using h.mul h

lemma log_sq_isbigo_mul {a b : ℝ} (hb : 0 < b) :
    (fun x ↦ Real.log x ^ 2) =O[atTop] (fun x ↦ a + Real.log (x / b) ^ 2) := by
  apply (log_isbigo_log_div hb).sq.trans ; simp_rw [add_comm a]
  refine IsBigO.add_isLittleO_right <| isLittleO_const_of_tendsto_atTop _ ?_
  exact (tendsto_pow_atTop two_ne_zero).comp <|
    tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb

theorem log_add_div_isBigO_log (a : ℝ) {b : ℝ} (hb : 0 < b) :
    (fun x ↦ Real.log ((x + a) / b)) =O[atTop] fun x ↦ Real.log x := by
  convert log_mul_add_isBigO_log (inv_pos.mpr hb) (a / b) using 3 ; ring

lemma log_add_one_sub_log_le {x : ℝ} (hx : 0 < x) : nabla Real.log x ≤ x⁻¹ := by
  have l1 : ContinuousOn Real.log (Icc x (x + 1)) := by
    apply continuousOn_log.mono ; intro t ⟨h1, _⟩ ; simp ; linarith
  have l2 t (ht : t ∈ Ioo x (x + 1)) : HasDerivAt Real.log t⁻¹ t :=
    Real.hasDerivAt_log (by linarith [ht.1])
  obtain ⟨t, ⟨ht1, _⟩, htx⟩ := exists_hasDerivAt_eq_slope Real.log (·⁻¹) (by linarith) l1 l2
  simp only [add_sub_cancel_left, div_one] at htx
  rw [nabla, ← htx, inv_le_inv₀ (by linarith) hx]
  exact ht1.le

lemma nabla_log_main : nabla Real.log =O[atTop] fun x ↦ 1 / x := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_gt_atTop 0] with x l1
  have l2 : log x ≤ log (x + 1) := log_le_log l1 (by linarith)
  simpa [nabla, abs_eq_self.mpr l1.le, abs_eq_self.mpr (sub_nonneg.mpr l2)] using
    log_add_one_sub_log_le l1

lemma nabla_log {b : ℝ} (hb : 0 < b) :
    nabla (fun x => Real.log (x / b)) =O[atTop] (fun x => 1 / x) := by
  refine EventuallyEq.trans_isBigO ?_ nabla_log_main
  filter_upwards [eventually_gt_atTop 0] with x l2
  rw [nabla, log_div (by linarith) (by linarith), log_div l2.ne.symm (by linarith), nabla] ; ring

lemma nnabla_mul_log_sq (a : ℝ) {b : ℝ} (hb : 0 < b) :
    nabla (fun x => x * (a + Real.log (x / b) ^ 2)) =O[atTop] (fun x => Real.log x ^ 2) := by

  have l1 : nabla (fun n => n * (a + Real.log (n / b) ^ 2)) = fun n =>
      a + Real.log ((n + 1) / b) ^ 2 +
        (n * (Real.log ((n + 1) / b) ^ 2 - Real.log (n / b) ^ 2)) := by
    ext n ; simp [nabla] ; ring
  have l2 := (isLittleO_const_of_tendsto_atTop a
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_log_atTop)).isBigO
  have l3 := (log_add_div_isBigO_log 1 hb).sq
  have l4 : (fun x => Real.log ((x + 1) / b) + Real.log (x / b)) =O[atTop] Real.log := by
    simpa using (log_add_div_isBigO_log _ hb).add (log_add_div_isBigO_log 0 hb)
  have e2 : (fun x : ℝ => x * (Real.log x * (1 / x))) =ᶠ[atTop] Real.log := by
    filter_upwards [eventually_ge_atTop 1] with x hx using by field_simp
  have l5 : (fun n ↦ n * (Real.log n * (1 / n))) =O[atTop] (fun n ↦ (Real.log n) ^ 2) :=
    e2.trans_isBigO
      (by
        simpa [Function.comp_def] using
          (isLittleO_mul_add_sq 1 0).isBigO.comp_tendsto Real.tendsto_log_atTop)

  simp_rw [l1, _root_.sq_sub_sq]
  exact ((l2.add l3).add (isBigO_refl (·) atTop |>.mul (l4.mul (nabla_log hb)) |>.trans l5))

lemma nnabla_bound_aux1 (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x => x * (a + Real.log (x / b) ^ 2)) atTop atTop :=
  tendsto_id.atTop_mul_atTop₀ <| tendsto_atTop_add_const_left _ _ <|
    (tendsto_pow_atTop two_ne_zero).comp <| tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb

lemma nnabla_bound_aux2 (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x in atTop, 0 < x * (a + Real.log (x / b) ^ 2) :=
  (nnabla_bound_aux1 a hb).eventually (eventually_gt_atTop 0)

private lemma _root_.Real.log_eventually_gt_atTop (a : ℝ) :
    ∀ᶠ x in atTop, a < Real.log x :=
  Real.tendsto_log_atTop.eventually (eventually_gt_atTop a)

/-- Should this be a gcongr lemma? -/
@[local gcongr]
theorem norm_lt_norm_of_nonneg (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    ‖x‖ ≤ ‖y‖ := by
  simp_rw [Real.norm_eq_abs]
  apply abs_le_abs hxy
  linarith

lemma nnabla_bound_aux {x : ℝ} (hx : 0 < x) :
    nnabla (fun n ↦ 1 / (n * ((2 * π) ^ 2 + Real.log (n / x) ^ 2))) =O[atTop]
    (fun n ↦ 1 / (Real.log n ^ 2 * n ^ 2)) := by

  let d n : ℝ := n * ((2 * π) ^ 2 + Real.log (n / x) ^ 2)
  change (fun x_1 ↦ nnabla (fun n ↦ 1 / d n) x_1) =O[atTop] _

  have l2 : ∀ᶠ n in atTop, 0 < d n := (nnabla_bound_aux2 ((2 * π) ^ 2) hx)
  have l3 : ∀ᶠ n in atTop, 0 < d (n + 1) :=
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id).eventually l2
  have l1 : ∀ᶠ n : ℝ in atTop,
      nnabla (fun n ↦ 1 / d n) n = (d (n + 1) - d n) * (d n)⁻¹ * (d (n + 1))⁻¹ := by
    filter_upwards [l2, l3] with n l2 l3
    rw [nnabla, one_div, one_div, inv_sub_inv l2.ne.symm l3.ne.symm, div_eq_mul_inv, mul_inv,
      mul_assoc]

  have l4 : (fun n => (d n)⁻¹) =O[atTop] (fun n => (n * (Real.log n) ^ 2)⁻¹) := by
    apply IsBigO.inv_rev
    · refine (isBigO_refl _ _).mul <| (log_sq_isbigo_mul hx)
    · filter_upwards [Real.log_eventually_gt_atTop 0, eventually_gt_atTop 0] with x hx hx'
      rw [← not_imp_not]
      intro _
      positivity
  have l5 : (fun n => (d (n + 1))⁻¹) =O[atTop] (fun n => (n * (Real.log n) ^ 2)⁻¹) := by
    refine IsBigO.trans ?_ l4
    rw [isBigO_iff]; use 1
    have e3 : ∀ᶠ n in atTop, d n ≤ d (n + 1) := by
      filter_upwards [eventually_ge_atTop x] with n hn
      have e2 : 1 ≤ n / x := (one_le_div hx).mpr hn
      have : 0 ≤ n := hx.le.trans hn
      simp only [d]
      gcongr <;> simp [Real.log_nonneg, *]
    filter_upwards [l2, l3, e3] with n e1 e2 e3
    simp_rw [one_mul]
    gcongr

  have l6 : (fun n => d (n + 1) - d n) =O[atTop] (fun n => (Real.log n) ^ 2) := by
    change nabla d =O[atTop] (fun n => (Real.log n) ^ 2)
    simpa [d] using (nnabla_mul_log_sq ((2 * π) ^ 2) hx)

  apply EventuallyEq.trans_isBigO l1

  apply ((l6.mul l4).mul l5).trans_eventuallyEq
  filter_upwards [eventually_ge_atTop 2, Real.log_eventually_gt_atTop 0] with n hn hn'
  field_simp

lemma nnabla_bound (C : ℝ) {x : ℝ} (hx : 0 < x) :
    nnabla (fun n => C / (1 + (Real.log (n / x) / (2 * π)) ^ 2) / n) =O[atTop]
    (fun n => (n ^ 2 * (Real.log n) ^ 2)⁻¹) := by
  field_simp
  simp only [div_eq_mul_inv, mul_inv, nnabla_mul, one_mul]
  apply IsBigO.const_mul_left
  simpa [div_eq_mul_inv, mul_pow, mul_comm] using nnabla_bound_aux hx

def chebyWith (C : ℝ) (f : ℕ → ℂ) : Prop := ∀ n, cumsum (‖f ·‖) n ≤ C * n

def cheby (f : ℕ → ℂ) : Prop := ∃ C, chebyWith C f

lemma cheby.bigO (h : cheby f) : cumsum (‖f ·‖) =O[atTop] ((↑) : ℕ → ℝ) := by
  have l1 : 0 ≤ cumsum (‖f ·‖) := cumsum_nonneg (fun _ => norm_nonneg _)
  obtain ⟨C, hC⟩ := h
  apply isBigO_of_le' (c := C) atTop
  intro n
  rw [Real.norm_eq_abs, abs_eq_self.mpr (l1 n)]
  simpa using hC n

lemma limiting_fourier_lim1_aux (hcheby : cheby f) (hx : 0 < x) (C : ℝ) (hC : 0 ≤ C) :
    Summable fun n ↦ ‖f n‖ / ↑n * (C / (1 + (1 / (2 * π) * Real.log (↑n / x)) ^ 2)) := by

  let a (n : ℕ) := (C / (1 + (Real.log (↑n / x) / (2 * π)) ^ 2) / ↑n)
  replace hcheby := hcheby.bigO

  have l1 : shift (cumsum (‖f ·‖)) =O[atTop] (fun n : ℕ => (↑(n + 1) : ℝ)) :=
    hcheby.comp_tendsto <| tendsto_add_atTop_nat 1
  have l2 : shift (cumsum (‖f ·‖)) =O[atTop] (fun n => (n : ℝ)) :=
    l1.trans
      (by simpa using (isBigO_refl _ _).add <| isBigO_iff.mpr ⟨1, by simpa using ⟨1, by tauto⟩⟩)
  have l5 : BoundedAtFilter atTop (fun n : ℕ => C / (1 + (Real.log (↑n / x) / (2 * π)) ^ 2)) := by
    simp only [BoundedAtFilter]
    field_simp
    apply isBigO_of_le' (c := C) ; intro n
    have : 0 ≤ 2 ^ 2 * π ^ 2 + Real.log (n / x) ^ 2 := by positivity
    simp only [norm_div, norm_mul, norm_eq_abs, abs_eq_self.mpr hC, norm_pow,
      abs_eq_self.mpr pi_nonneg, abs_eq_self.mpr this, Pi.one_apply, one_mem,
      CStarRing.norm_of_mem_unitary, mul_one, ge_iff_le, Nat.abs_ofNat]
    apply div_le_of_le_mul₀ this hC
    rw [mul_add, ← mul_assoc]
    apply le_add_of_le_of_nonneg le_rfl
    positivity
  have l3 : a =O[atTop] (fun n => 1 / (n : ℝ)) := by
    simpa [a, div_eq_mul_inv] using IsBigO.mul l5 (isBigO_refl (fun n : ℕ => 1 / (n : ℝ)) _)
  have l4 : nnabla a =O[atTop] (fun n : ℕ => (n ^ 2 * (Real.log n) ^ 2)⁻¹) := by
    convert (nnabla_bound C hx).natCast ; simp [nnabla, a]

  simp_rw [div_mul_eq_mul_div, mul_div_assoc, one_mul]
  apply dirichlet_test'
  · intro n ; exact norm_nonneg _
  · intro n ; positivity
  · apply (l2.mul l3).trans_eventuallyEq
    apply eventually_of_mem (Ici_mem_atTop 1)
    intro x (hx : 1 ≤ x)
    have : x ≠ 0 := Nat.one_le_iff_ne_zero.mp hx
    simp [this]
  · have : ∀ᶠ n : ℕ in atTop, x ≤ n := by simpa using eventually_ge_atTop ⌈x⌉₊
    filter_upwards [this] with n hn
    have e1 : 0 < (n : ℝ) := by linarith
    have e2 : 1 ≤ n / x := (one_le_div hx).mpr hn
    have e3 := Nat.le_succ n
    gcongr
    refine div_nonneg (Real.log_nonneg e2) (by norm_num [pi_nonneg])
  · apply summable_of_isBigO_nat summable_inv_mul_log_sq
    apply (l2.mul l4).trans_eventuallyEq
    apply eventually_of_mem (Ici_mem_atTop 2)
    intro x (hx : 2 ≤ x)
    have : (x : ℝ) ≠ 0 := by simp ; linarith
    have : Real.log x ≠ 0 := by
      have ll : 2 ≤ (x : ℝ) := by simp [hx]
      simp
      grind
    field_simp

theorem limiting_fourier_lim1 (hcheby : cheby f) (ψ : W21) (hx : 0 < x) :
    Tendsto (fun σ' : ℝ ↦
        ∑' n, term f σ' n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (n / x))) (𝓝[>] 1)
      (𝓝 (∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (n / x)))) := by

  obtain ⟨C, hC⟩ := decay_bounds_cor ψ
  have : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  refine tendsto_tsum_of_dominated_convergence
    (limiting_fourier_lim1_aux hcheby hx C this) (fun n => ?_) ?_
  · apply Tendsto.mul_const
    by_cases h : n = 0 <;> simp only [term, h, ↓reduceIte, CharP.cast_eq_zero, div_zero,
      tendsto_const_nhds_iff]
    refine tendsto_const_nhds.div ?_ (by simp [h])
    simpa using ((continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).const_cpow
  · rw [eventually_nhdsWithin_iff]
    apply Eventually.of_forall
    intro σ' (hσ' : 1 < σ') n
    rw [norm_mul, ← nterm_eq_norm_term]
    refine mul_le_mul ?_ (hC _) (norm_nonneg _) (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
    by_cases h : n = 0 <;> simp only [nterm, h, ↓reduceIte, CharP.cast_eq_zero, div_zero, le_refl]
    have : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.pos_iff_ne_zero.mpr h
    refine div_le_div₀ (norm_nonneg _) le_rfl (by simpa [Nat.pos_iff_ne_zero]) ?_
    simpa using Real.rpow_le_rpow_of_exponent_le this hσ'.le

theorem limiting_fourier_lim2_aux (x : ℝ) (C : ℝ) :
    Integrable (fun t ↦ max |x| 1 * (C / (1 + (t / (2 * π)) ^ 2)))
      (Measure.restrict volume (Ici (-Real.log x))) := by
  simp_rw [div_eq_mul_inv C]
  exact (((integrable_inv_one_add_sq.comp_div
    (by simp [pi_ne_zero])).const_mul _).const_mul _).restrict

theorem limiting_fourier_lim2 (A : ℝ) (ψ : W21) (hx : 1 ≤ x) :
    Tendsto (fun σ' ↦ A * ↑(x ^ (1 - σ')) *
        ∫ u in Ici (-Real.log x), rexp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)))
      (𝓝[>] 1) (𝓝 (A * ∫ u in Ici (-Real.log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)))) := by

  obtain ⟨C, hC⟩ := decay_bounds_cor ψ
  apply Tendsto.mul
  · suffices h : Tendsto (fun σ' : ℝ ↦ ofReal (x ^ (1 - σ'))) (𝓝[>] 1) (𝓝 1) by
      simpa using h.const_mul ↑A
    suffices h : Tendsto (fun σ' : ℝ ↦ x ^ (1 - σ')) (𝓝[>] 1) (𝓝 1) from
      (continuous_ofReal.tendsto 1).comp h
    have : Tendsto (fun σ' : ℝ ↦ σ') (𝓝 1) (𝓝 1) := fun _ a ↦ a
    have : Tendsto (fun σ' : ℝ ↦ 1 - σ') (𝓝[>] 1) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by simpa using this.const_sub 1)
    simpa using tendsto_const_nhds.rpow this (Or.inl (zero_lt_one.trans_le hx).ne.symm)
  · refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      (limiting_fourier_lim2_aux x C) ?_
    · apply Eventually.of_forall ; intro σ'
      apply Continuous.aestronglyMeasurable
      have := continuous_FourierIntegral ψ
      continuity
    · apply eventually_of_mem (U := Ioo 1 2)
      · apply Ioo_mem_nhdsGT_of_mem ; simp
      · intro σ' ⟨h1, h2⟩
        rw [ae_restrict_iff' measurableSet_Ici]
        apply Eventually.of_forall
        intro t (ht : - Real.log x ≤ t)
        rw [norm_mul]
        have hdom_nonneg : 0 ≤ max |x| 1 := by
          exact (abs_nonneg x).trans (le_max_left _ _)
        refine mul_le_mul ?_ (hC _) (norm_nonneg _) hdom_nonneg
        simp only [neg_mul, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_sub, ofReal_one, norm_exp,
          neg_re, mul_re, ofReal_re, sub_re, one_re, ofReal_im, sub_im, one_im, sub_self, mul_zero,
          sub_zero]
        have : -Real.log x * (σ' - 1) ≤ t * (σ' - 1) := mul_le_mul_of_nonneg_right ht (by linarith)
        have : -(t * (σ' - 1)) ≤ Real.log x * (σ' - 1) := by simpa using neg_le_neg this
        have := Real.exp_monotone this
        apply this.trans
        have l1 : σ' - 1 ≤ 1 := by linarith
        have : 0 ≤ Real.log x := Real.log_nonneg hx
        have := mul_le_mul_of_nonneg_left l1 this
        refine (Real.exp_monotone this).trans ?_
        have hxabs : |x| = x := abs_of_nonneg (zero_le_one.trans hx)
        calc
          Real.exp (Real.log x * 1) = |x| := by
            simpa [mul_one, hxabs] using (Real.exp_log (zero_lt_one.trans_le hx))
          _ ≤ max |x| 1 := le_max_left _ _
    · apply Eventually.of_forall
      intro x
      suffices h : Tendsto (fun n ↦ ((rexp (-x * (n - 1))) : ℂ)) (𝓝[>] 1) (𝓝 1) by
        simpa using h.mul_const _
      apply Tendsto.mono_left ?_ nhdsWithin_le_nhds
      suffices h : Continuous (fun n ↦ ((rexp (-x * (n - 1))) : ℂ)) by simpa using h.tendsto 1
      continuity

theorem limiting_fourier_lim3 (hG : ContinuousOn G {s | 1 ≤ s.re}) (ψ : CS 2 ℂ) (hx : 1 ≤ x) :
    Tendsto (fun σ' : ℝ ↦ ∫ t : ℝ, G (σ' + t * I) * ψ t * x ^ (t * I)) (𝓝[>] 1)
      (𝓝 (∫ t : ℝ, G (1 + t * I) * ψ t * x ^ (t * I))) := by

  by_cases hh : tsupport ψ = ∅
  · simp [tsupport_eq_empty_iff.mp hh]
  obtain ⟨a₀, ha₀⟩ := Set.nonempty_iff_ne_empty.mpr hh

  let S : Set ℂ := reProdIm (Icc 1 2) (tsupport ψ)
  have l1 : IsCompact S := by
    refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
    · exact isClosed_Icc.reProdIm (isClosed_tsupport ψ)
    · exact (Metric.isBounded_Icc 1 2).reProdIm ψ.h2.isBounded
  have l2 : S ⊆ {s : ℂ | 1 ≤ s.re} := fun z hz => (mem_reProdIm.mp hz).1.1
  have l3 : ContinuousOn (‖G ·‖) S := (hG.mono l2).norm
  have l4 : S.Nonempty := ⟨1 + a₀ * I, by simp [S, mem_reProdIm, ha₀]⟩
  obtain ⟨z, -, hmax⟩ := l1.exists_isMaxOn l4 l3
  let MG := ‖G z‖
  let bound (a : ℝ) : ℝ := MG * ‖ψ a‖

  apply tendsto_integral_filter_of_dominated_convergence (bound := bound)
  · apply eventually_of_mem (U := Icc 1 2) (Icc_mem_nhdsGT_of_mem (by simp)) ; intro u hu
    apply Continuous.aestronglyMeasurable
    apply Continuous.mul
    · exact (hG.comp_continuous (by fun_prop) (by simp [hu.1])).mul ψ.h1.continuous
    · apply Continuous.const_cpow (by fun_prop) ; simp ; linarith
  · apply eventually_of_mem (U := Icc 1 2) (Icc_mem_nhdsGT_of_mem (by simp))
    intro u hu
    apply Eventually.of_forall ; intro v
    by_cases h : v ∈ tsupport ψ
    · have r1 : u + v * I ∈ S := by simp [S, mem_reProdIm, hu.1, hu.2, h]
      have r2 := isMaxOn_iff.mp hmax _ r1
      have r4 : (x : ℂ) ≠ 0 := by simp ; linarith
      have r5 : arg x = 0 := by simp [arg_eq_zero_iff] ; linarith
      have r3 : ‖(x : ℂ) ^ (v * I)‖ = 1 := by simp [norm_cpow_of_ne_zero r4, r5]
      simp_rw [norm_mul, r3, mul_one]
      exact mul_le_mul_of_nonneg_right r2 (norm_nonneg _)
    · have : v ∉ Function.support ψ := fun a ↦ h (subset_tsupport ψ a)
      simp at this ; simp [this, bound]

  · suffices h : Continuous bound by exact h.integrable_of_hasCompactSupport ψ.h2.norm.mul_left
    have := ψ.h1.continuous ; fun_prop
  · apply Eventually.of_forall ; intro t
    apply Tendsto.mul_const
    apply Tendsto.mul_const
    refine (hG (1 + t * I) (by simp)).tendsto.comp <| tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_ofReal.tendsto _).add tendsto_const_nhds).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall (fun x (hx : 1 < x) => by simp [hx.le])

lemma limiting_fourier (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (ψ : CS 2 ℂ) (hx : 1 ≤ x) :
    ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
      ∫ (t : ℝ), (G (1 + t * I)) * (ψ t) * x ^ (t * I) := by

  have l1 := limiting_fourier_lim1 hcheby ψ (by linarith)
  have l2 := limiting_fourier_lim2 A ψ hx
  have l3 := limiting_fourier_lim3 hG ψ hx
  apply tendsto_nhds_unique_of_eventuallyEq (l1.sub l2) l3
  simpa [eventuallyEq_nhdsWithin_iff] using Eventually.of_forall (limiting_fourier_aux hG' hf ψ hx)

set_option backward.isDefEq.respectTransparency false in
lemma limiting_cor_aux {f : ℝ → ℂ} : Tendsto (fun x : ℝ ↦ ∫ t, f t * x ^ (t * I)) atTop (𝓝 0) := by

  have l1 : ∀ᶠ x : ℝ in atTop, ∀ t : ℝ, x ^ (t * I) = exp (log x * t * I) := by
    filter_upwards [eventually_ne_atTop 0, eventually_ge_atTop 0] with x hx hx' t
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx), ofReal_log hx'] ; ring_nf

  have l2 : ∀ᶠ x : ℝ in atTop, ∫ t, f t * x ^ (t * I) = ∫ t, f t * exp (log x * t * I) := by
    filter_upwards [l1] with x hx
    refine integral_congr_ae (Eventually.of_forall (fun x => by simp [hx]))

  simp_rw [tendsto_congr' l2]
  convert_to Tendsto (fun x => 𝓕 f (-Real.log x / (2 * π))) atTop (𝓝 0)
  · ext ; congr ; ext
    simp only [← ofReal_mul, mul_comm (f _), fourierChar, Circle.exp, ContinuousMap.coe_mk,
      innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, AddChar.coe_mk, mul_neg, ofReal_neg,
      neg_mul]
    congr
    rw [← neg_mul] ; congr ; norm_cast ; field_simp
  refine (Real.zero_at_infty_fourier f).comp <| Tendsto.mono_right ?_ _root_.atBot_le_cocompact
  exact (tendsto_neg_atBot_iff.mpr tendsto_log_atTop).atBot_mul_const (inv_pos.mpr two_pi_pos)

lemma limiting_cor (ψ : CS 2 ℂ) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) := by

  apply limiting_cor_aux.congr'
  filter_upwards [eventually_ge_atTop 1] with x hx using
    limiting_fourier hcheby hG hG' hf ψ hx |>.symm

lemma smooth_urysohn (a b c d : ℝ) (h1 : a < b) (h3 : c < d) : ∃ Ψ : ℝ → ℝ,
    (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
      Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 := by

  obtain ⟨ψ, l1, l2, l3, l4, -⟩ := smooth_urysohn_support_Ioo h1 h3
  refine ⟨ψ, l1, l2, l3, l4⟩

noncomputable def exists_trunc : trunc := by
  choose ψ h1 h2 h3 h4 using smooth_urysohn (-2) (-1) (1) (2) (by linarith) (by linarith)
  exact ⟨⟨ψ, h1.of_le (by norm_cast), h2⟩, h3, h4⟩

noncomputable def pp (a x : ℝ) : ℝ := a ^ 2 * (x + 1) ^ 2 + (1 - a) * (1 + a)

lemma pp_pos {a : ℝ} (ha : a ∈ Ioo (-1) 1) (x : ℝ) : 0 < pp a x := by
  simp only [pp]
  have : 0 < 1 - a := by linarith [ha.2]
  have : 0 < 1 + a := by linarith [ha.1]
  positivity

noncomputable def hh (a t : ℝ) : ℝ := (t * (1 + (a * log t) ^ 2))⁻¹

noncomputable def hh' (a t : ℝ) : ℝ := - pp a (log t) * hh a t ^ 2

lemma hh_nonneg (a : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ hh a t := by dsimp only [hh] ; positivity

lemma hh_deriv (a : ℝ) {t : ℝ} (ht : t ≠ 0) : HasDerivAt (hh a) (hh' a t) t := by
  have e1 : t * (1 + (a * log t) ^ 2) ≠ 0 := mul_ne_zero ht (_root_.ne_of_lt (by positivity)).symm
  have l5 : HasDerivAt (fun t : ℝ => log t) t⁻¹ t := Real.hasDerivAt_log ht
  have l4 : HasDerivAt (fun t : ℝ => a * log t) (a * t⁻¹) t := l5.const_mul _
  have l3 : HasDerivAt (fun t : ℝ => (a * log t) ^ 2) (2 * a ^ 2 * t⁻¹ * log t) t := by
    have hpow := l4.pow 2
    have hpow' : HasDerivAt ((fun t : ℝ => a * log t) ^ 2)
        (2 * a ^ 2 * t⁻¹ * log t) t := hpow.congr_deriv (by ring)
    exact hpow'.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [Pi.pow_apply])
  have l2 : HasDerivAt (fun t : ℝ => 1 + (a * log t) ^ 2) (2 * a ^ 2 * t⁻¹ * log t) t :=
    l3.const_add _
  have l1 : HasDerivAt (fun t : ℝ => t * (1 + (a * log t) ^ 2))
      (1 + 2 * a ^ 2 * log t + a ^ 2 * log t ^ 2) t := by
    have hprod := (hasDerivAt_id' t).mul l2
    have hprod' : HasDerivAt (((fun x : ℝ => x) * fun t => 1 + (a * Real.log t) ^ 2))
        (pp a (log t)) t := by
      apply hprod.congr_deriv
      rw [show t * (2 * a ^ 2 * t⁻¹ * log t) = 2 * a ^ 2 * log t by
        rw [show t * (2 * a ^ 2 * t⁻¹ * log t) = (t * t⁻¹) * (2 * a ^ 2 * log t) by ring]
        rw [mul_inv_cancel₀ ht, one_mul]]
      simp only [pp]
      ring
    have hprod'' : HasDerivAt (fun t : ℝ => t * (1 + (a * Real.log t) ^ 2))
        (pp a (log t)) t :=
      hprod'.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [Pi.mul_apply])
    exact hprod''.congr_deriv (by
      simp only [pp]
      ring)
  change HasDerivAt (fun t : ℝ => (t * (1 + (a * log t) ^ 2))⁻¹) (hh' a t) t
  apply (l1.inv e1).congr_deriv
  simp only [hh', pp, hh]
  field_simp [inv_eq_one_div, e1, ht]
  ring

lemma hh_continuous (a : ℝ) : ContinuousOn (hh a) (Ioi 0) :=
  fun t (ht : 0 < t) => (hh_deriv a ht.ne.symm).continuousAt.continuousWithinAt

lemma hh'_nonpos {a x : ℝ} (ha : a ∈ Ioo (-1) 1) : hh' a x ≤ 0 := by
  have := pp_pos ha (log x)
  simp only [hh', neg_mul, Left.neg_nonpos_iff, ge_iff_le]
  positivity

lemma hh_antitone {a : ℝ} (ha : a ∈ Ioo (-1) 1) : AntitoneOn (hh a) (Ioi 0) := by
  have l1 x (hx : x ∈ interior (Ioi 0)) :
      HasDerivWithinAt (hh a) (hh' a x) (interior (Ioi 0)) x := by
    have : x ≠ 0 := by contrapose! hx ; simp [hx]
    exact (hh_deriv a this).hasDerivWithinAt
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _) (hh_continuous _) l1
    (fun x _ => hh'_nonpos ha)

noncomputable def gg (x i : ℝ) : ℝ := 1 / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹

lemma gg_of_hh {x : ℝ} (hx : x ≠ 0) (i : ℝ) : gg x i = x⁻¹ * hh (1 / (2 * π)) (i / x) := by
  simp only [gg, hh]
  field_simp

lemma gg_le_one (i : ℕ) : gg x i ≤ 1 := by
  by_cases hi : i = 0 <;> simp only [gg, hi, CharP.cast_eq_zero, div_zero, one_div, mul_inv_rev,
    zero_div, Real.log_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, inv_one, mul_one, zero_le_one]
  have l1 : 1 ≤ (i : ℝ) := by simp ; omega
  have l2 : 1 ≤ 1 + (π⁻¹ * 2⁻¹ * Real.log (↑i / x)) ^ 2 := by
    simp only [le_add_iff_nonneg_right] ; positivity
  rw [← mul_inv] ; apply inv_le_one_of_one_le₀ ; simpa using mul_le_mul l1 l2 zero_le_one (by simp)

lemma one_div_two_pi_mem_Ioo : 1 / (2 * π) ∈ Ioo (-1) 1 := by
  constructor
  · have : 0 < 1 / (2 * π) := by positivity
    linarith
  · rw [div_lt_iff₀ (by positivity : 0 < 2 * π)]
    have hπ : (2 : ℝ) ≤ π := two_le_pi
    nlinarith

lemma cancel_aux {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i * g i ≤ g (n - 1) * (C * n) + (C * (↑(n - 1 - 1) + 1) * g 0
      - C * (↑(n - 1 - 1) + 1) * g (n - 1) -
    ((n - 1 - 1) • (C * g 0) - ∑ x ∈ Finset.range (n - 1 - 1), C * g (x + 1))) := by

  have l1 (n : ℕ) :
      (g n - g (n + 1)) * ∑ i ∈ Finset.range (n + 1), f i ≤ (g n - g (n + 1)) * (C * (n + 1)) := by
    apply mul_le_mul le_rfl (by simpa [cumsum] using hf' (n + 1)) (Finset.sum_nonneg' hf) ?_
    simp only [sub_nonneg] ; apply hg' ; simp
  have l2 (x : ℕ) : C * (↑(x + 1) + 1) - C * (↑x + 1) = C := by simp ; ring
  have l3 (n : ℕ) : 0 ≤ cumsum f n := Finset.sum_nonneg' hf

  convert_to ∑ i ∈ Finset.range n, (g i) • (f i) ≤ _
  · simp [mul_comm]
  rw [Finset.sum_range_by_parts, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp_rw [← neg_smul, neg_sub, smul_eq_mul]
  apply _root_.add_le_add
  · exact mul_le_mul le_rfl (hf' n) (l3 n) (hg _)
  · apply Finset.sum_le_sum (fun n _ => l1 n) |>.trans
    have hcomm :
        (∑ i ∈ Finset.range (n - 1), (g i - g (i + 1)) * (C * (↑i + 1))) =
          ∑ i ∈ Finset.range (n - 1), (C * (↑i + 1)) • (g i - g (i + 1)) := by
      simp [smul_eq_mul, mul_comm, mul_left_comm]
    rw [hcomm]
    refine le_of_eq ?_
    rw [Finset.sum_range_by_parts]
    simp_rw [Finset.sum_range_sub', l2, smul_sub, smul_eq_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range]

lemma sum_range_succ (a : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, a (i + 1) = (∑ i ∈ Finset.range (n + 1), a i) - a 0 := by
  have := Finset.sum_range_sub a n
  rw [Finset.sum_sub_distrib, sub_eq_iff_eq_add] at this
  rw [Finset.sum_range_succ, this] ; ring

lemma cancel_aux' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i * g i ≤
        C * n * g (n - 1)
      + C * cumsum g (n - 1 - 1 + 1)
      - C * (↑(n - 1 - 1) + 1) * g (n - 1)
      := by
  have := cancel_aux hf hg hf' hg' n
  simp only [nsmul_eq_mul, ← Finset.mul_sum, sum_range_succ] at this
  convert this using 1 ; unfold cumsum ; ring

lemma cancel_main' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hf0 : f 0 = 0) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    cumsum (f * g) n ≤ C * cumsum g n := by
  match n with
  | 0 => simp [cumsum]
  | 1 => specialize hg 0 ; specialize hf' 1 ; simp only [cumsum, Finset.range_one,
    Finset.sum_singleton, hf0, Nat.cast_one, mul_one, Pi.zero_apply, Pi.mul_apply, zero_mul,
    ge_iff_le] at hf' hg ⊢ ; positivity
  | n + 2 =>
      convert cancel_aux' hf hg hf' hg' (n + 2) using 1
      · simp [cumsum, Finset.sum_range_succ, add_comm, add_left_comm]
      · simp [cumsum_succ, Nat.cast_add, Nat.cast_ofNat, add_assoc, add_comm]
        ring

theorem sum_le_integral {x₀ : ℝ} {f : ℝ → ℝ} {n : ℕ} (hf : AntitoneOn f (Ioc x₀ (x₀ + n)))
    (hfi : IntegrableOn f (Icc x₀ (x₀ + n))) :
    (∑ i ∈ Finset.range n, f (x₀ + ↑(i + 1))) ≤ ∫ x in x₀..x₀ + n, f x := by

  cases n with simp only [Nat.cast_add, Nat.cast_one, CharP.cast_eq_zero, add_zero,
      lt_self_iff_false, not_false_eq_true,
    Ioc_eq_empty, Finset.range_zero, Nat.cast_add, Nat.cast_one, Finset.sum_empty,
    intervalIntegral.integral_same, le_refl] at hf ⊢
  | succ n =>
  have : Finset.range (n + 1) = {0} ∪ Finset.Ico 1 (n + 1) := by
    ext i ; by_cases hi : i = 0 <;> simp [hi] ; omega
  simp only [this, Finset.singleton_union, Finset.mem_Ico, nonpos_iff_eq_zero, one_ne_zero,
    lt_add_iff_pos_left, add_pos_iff, zero_lt_one, or_true, and_true, not_false_eq_true,
    Finset.sum_insert, CharP.cast_eq_zero, zero_add, ge_iff_le]

  have l4 : IntervalIntegrable f volume x₀ (x₀ + 1) := by
    apply IntegrableOn.intervalIntegrable
    simp only [le_add_iff_nonneg_right, zero_le_one, uIcc_of_le]
    apply hfi.mono_set
    apply Icc_subset_Icc le_rfl
    simp
  have l5 x (hx : x ∈ Ioc x₀ (x₀ + 1)) : (fun x ↦ f (x₀ + 1)) x ≤ f x := by
    rcases hx with ⟨hx1, hx2⟩
    refine hf ⟨hx1, by linarith⟩ ⟨by linarith, by linarith⟩ hx2
  have l6 : ∫ x in x₀..x₀ + 1, f (x₀ + 1) = f (x₀ + 1) := by simp

  have l1 : f (x₀ + 1) ≤ ∫ x in x₀..x₀ + 1, f x := by
    rw [← l6] ; apply intervalIntegral.integral_mono_ae_restrict (by linarith) (by simp) l4
    apply eventually_of_mem _ l5
    have : (Ioc x₀ (x₀ + 1))ᶜ ∩ Icc x₀ (x₀ + 1) = {x₀} := by
      simp [← sdiff_eq_compl_inter]
    rw [mem_ae_iff, Measure.restrict_apply measurableSet_Ioc.compl, this]
    simp

  have l2 : AntitoneOn (fun x ↦ f (x₀ + x)) (Icc 1 ↑(n + 1)) := by
    intro u ⟨hu1, _⟩ v ⟨_, hv2⟩ huv ; push_cast at hv2
    refine hf ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ <;> linarith

  have l3 := @AntitoneOn.sum_le_integral_Ico 1 (n + 1) (fun x => f (x₀ + x)) (by simp)
    (by simpa using l2)

  simp only [Nat.cast_add, Nat.cast_one, intervalIntegral.integral_comp_add_left] at l3
  rw [← intervalIntegral.integral_add_adjacent_intervals]
  · exact _root_.add_le_add l1 l3
  · exact l4
  · apply IntegrableOn.intervalIntegrable
    simp only [add_le_add_iff_left, le_add_iff_nonneg_left, Nat.cast_nonneg, uIcc_of_le]
    apply hfi.mono_set
    apply Icc_subset_Icc
    · linarith
    · simp

lemma hh_integrable_aux (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (IntegrableOn (fun t ↦ a * hh b (t / c)) (Ici 0)) ∧
    (∫ (t : ℝ) in Ioi 0, a * hh b (t / c) = a * c / b * π) := by

  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  simp only [hh]

  let g (x : ℝ) := (a * c / b) * Real.arctan (b * log (x / c))
  let g₀ (x : ℝ) := if x = 0 then ((a * c / b) * (- (π / 2))) else g x
  let g' (x : ℝ) := a * (x / c * (1 + (b * Real.log (x / c)) ^ 2))⁻¹

  have l3 (x) (hx : 0 < x) : HasDerivAt Real.log x⁻¹ x := by apply Real.hasDerivAt_log (by linarith)
  have l4 (x) : HasDerivAt (fun t => t / c) (1 / c) x := (hasDerivAt_id x).div_const c
  have l2 (x) (hx : 0 < x) : HasDerivAt (fun t => log (t / c)) x⁻¹ x := by
    have hder :
        HasDerivAt (fun t => log (t / c)) ((x / c)⁻¹ * (1 / c)) x :=
      @HasDerivAt.comp _ _ _ _ _ _ (fun t => t / c) _ _ _
        (l3 (x / c) (by positivity)) (l4 x)
    have heq : c / x * c⁻¹ = x⁻¹ := by
      field_simp [hc.ne', hx.ne']
    simpa [heq] using hder
  have l5 (x) (hx : 0 < x) := (l2 x hx).const_mul b
  have l1 (x) (hx : 0 < x) := (l5 x hx).arctan
  have l6 (x) (hx : 0 < x) : HasDerivAt g (g' x) x := by
    have hder := (l1 x hx).const_mul (a * c / b)
    have heq :
        (a * c / b) * ((1 + (b * log (x / c)) ^ 2)⁻¹ * (b * x⁻¹)) = g' x := by
      simp only [g']
      field_simp [inv_eq_one_div, hb.ne', hc.ne', hx.ne']
    simpa [g, heq] using hder
  have key (x) (hx : 0 < x) : HasDerivAt g₀ (g' x) x := by
    apply (l6 x hx).congr_of_eventuallyEq
    apply eventually_of_mem <| Ioi_mem_nhds hx
    intro y (hy : 0 < y)
    simp [g₀, hy.ne.symm]

  have k1 : Tendsto g₀ atTop (𝓝 ((a * c / b) * (π / 2))) := by
    have : g =ᶠ[atTop] g₀ := by
      apply eventually_of_mem (Ioi_mem_atTop 0)
      intro y (hy : 0 < y)
      simp [g₀, hy.ne.symm]
    apply Tendsto.congr' this
    apply Tendsto.const_mul
    apply (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    apply Tendsto.const_mul_atTop hb
    apply tendsto_log_atTop.comp
    apply Tendsto.atTop_div_const hc
    apply tendsto_id

  have k2 : Tendsto g₀ (𝓝[>] 0) (𝓝 (g₀ 0)) := by
    have : g =ᶠ[𝓝[>] 0] g₀ := by
      apply eventually_of_mem self_mem_nhdsWithin
      intro x (hx : 0 < x) ; simp [g₀, hx.ne.symm]
    simp only [g₀]
    apply Tendsto.congr' this
    apply Tendsto.const_mul
    apply (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
    apply Tendsto.const_mul_atBot hb
    apply tendsto_log_nhdsGT_zero.comp
    rw [Metric.tendsto_nhdsWithin_nhdsWithin]
    intro ε hε
    refine ⟨c * ε, by positivity, fun x hx1 hx2 => ⟨?_, ?_⟩⟩
    · simp only [mem_Ioi] at hx1 ⊢ ; positivity
    · simp only [_root_.dist_zero_right, norm_eq_abs, norm_div, abs_eq_self.mpr hc.le] at hx2 ⊢
      rwa [div_lt_iff₀ hc, mul_comm]

  have k3 : ContinuousWithinAt g₀ (Ici 0) 0 := by
    rw [Metric.continuousWithinAt_iff]
    rw [Metric.tendsto_nhdsWithin_nhds] at k2
    peel k2 with ε hε δ hδ x h
    intro (hx : 0 ≤ x)
    have := le_iff_lt_or_eq.mp hx
    cases this with
    | inl hx => exact h hx
    | inr hx => simp [g₀, hx.symm, hε]

  have k4 : ∀ x ∈ Ioi 0, 0 ≤ g' x := by
    intro x (hx : 0 < x) ; simp only [mul_inv_rev, inv_div, g'] ; positivity

  constructor
  · convert_to IntegrableOn g' _
    exact integrableOn_Ioi_deriv_of_nonneg k3 key k4 k1
  · have := integral_Ioi_of_hasDerivAt_of_nonneg k3 key k4 k1
    simp only [mul_inv_rev, inv_div, mul_neg, ↓reduceIte, sub_neg_eq_add, g', g₀] at this ⊢
    convert this using 1 ; field_simp ; ring

lemma hh_integrable (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IntegrableOn (fun t ↦ a * hh b (t / c)) (Ici 0) :=
  hh_integrable_aux ha hb hc |>.1

lemma hh_integral (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∫ (t : ℝ) in Ioi 0, a * hh b (t / c) = a * c / b * π :=
  hh_integrable_aux ha hb hc |>.2

lemma hh_integral' : ∫ t in Ioi 0, hh (1 / (2 * π)) t = 2 * π ^ 2 := by
  have := hh_integral (a := 1) (b := 1 / (2 * π)) (c := 1)
    (by positivity) (by positivity) (by positivity)
  convert this using 1 <;> simp ; ring

lemma bound_sum_log {C : ℝ} (hf0 : f 0 = 0) (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤
      C * (1 + ∫ t in Ioi 0, hh (1 / (2 * π)) t) := by

  let ggg (i : ℕ) : ℝ := if i = 0 then 1 else gg x i

  have l0 : x ≠ 0 := by linarith
  have l1 i : 0 ≤ ggg i := by by_cases hi : i = 0 <;> simp only [gg, one_div, mul_inv_rev, hi,
    ↓reduceIte, zero_le_one, ggg] ; positivity
  have l2 : Antitone ggg := by
    intro i j hij ; by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [hj, ↓reduceIte, hi,
      le_refl, ggg]
    · exact gg_le_one _
    · omega
    · simp only [gg_of_hh l0]
      gcongr
      apply hh_antitone one_div_two_pi_mem_Ioo
      · simp only [mem_Ioi] ; positivity
      · simp only [mem_Ioi] ; positivity
      · gcongr
  have l3 : 0 ≤ C := by simpa [cumsum, hf0] using hf 1

  have l4 : 0 ≤ ∫ (t : ℝ) in Ioi 0, hh (π⁻¹ * 2⁻¹) t :=
    setIntegral_nonneg measurableSet_Ioi (fun x hx => hh_nonneg _ (LT.lt.le hx))

  have l5 {n : ℕ} : AntitoneOn (fun t ↦ x⁻¹ * hh (1 / (2 * π)) (t / x)) (Ioc 0 n) := by
    intro u ⟨hu1, _⟩ v ⟨hv1, _⟩ huv
    simp only
    apply mul_le_mul le_rfl ?_ (hh_nonneg _ (by positivity)) (by positivity)
    apply hh_antitone one_div_two_pi_mem_Ioo (by simp only [mem_Ioi] ; positivity)
      (by simp only [mem_Ioi] ; positivity)
    apply (div_le_div_iff_of_pos_right (by positivity)).mpr huv

  have l6 {n : ℕ} : IntegrableOn (fun t ↦ x⁻¹ * hh (π⁻¹ * 2⁻¹) (t / x)) (Icc 0 n) volume := by
    apply IntegrableOn.mono_set
      (hh_integrable (by positivity) (by positivity) (by positivity)) Icc_subset_Ici_self

  apply Real.tsum_le_of_sum_range_le (fun n => by positivity) ; intro n
  convert_to ∑ i ∈ Finset.range n, ‖f i‖ * ggg i ≤ _
  · congr ; ext i
    by_cases hi : i = 0
    · simp [hi, hf0]
    · simp only [gg, hi, ↓reduceIte, ggg]
      field_simp

  refine (cancel_main' (fun _ => norm_nonneg _) (by simp [hf0]) l1 hf l2 n).trans ?_
  apply mul_le_mul_of_nonneg_left ?_ l3
  simp only [cumsum, gg_of_hh l0, one_div, mul_inv_rev, ggg]

  by_cases hn : n = 0
  · simp only [hn, Finset.range_zero, Finset.sum_empty] ; positivity
  replace hn : 0 < n := by omega
  have : Finset.range n = {0} ∪ Finset.Ico 1 n := by
    ext i ; simp ; by_cases hi : i = 0 <;> simp [hi, hn] ; omega
  simp only [this, Finset.singleton_union, Finset.mem_Ico, nonpos_iff_eq_zero, one_ne_zero,
    false_and, not_false_eq_true, Finset.sum_insert, ↓reduceIte, add_le_add_iff_left, ge_iff_le]
  have hsum_ico :
      (∑ x_1 ∈ Finset.Ico 1 n,
          if x_1 = 0 then 1 else x⁻¹ * hh (π⁻¹ * 2⁻¹) (↑x_1 / x)) =
        ∑ x_1 ∈ Finset.Ico 1 n, x⁻¹ * hh (π⁻¹ * 2⁻¹) (↑x_1 / x) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_Ico] at hi
    have : i ≠ 0 := by omega
    simp [this]
  rw [hsum_ico]
  simp_rw [Finset.sum_Ico_eq_sum_range, add_comm 1]
  have := @sum_le_integral 0 (fun t => x⁻¹ * hh (π⁻¹ * 2⁻¹) (t / x)) (n - 1)
    (by simpa using l5) (by simpa using l6)
  simp only [zero_add] at this
  apply this.trans
  rw [@intervalIntegral.integral_comp_div ℝ _ _ 0 ↑(n - 1) x (fun t => x⁻¹ * hh (π⁻¹ * 2⁻¹) (t)) l0]
  simp only [zero_div, intervalIntegral.integral_const_mul, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ l0, one_mul]
  have : (0 : ℝ) ≤ ↑(n - 1) / x := by positivity
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  simp only [this, ↓reduceIte, uIoc_of_le, smul_eq_mul, one_mul, ge_iff_le]
  apply integral_mono_measure
  · apply Measure.restrict_mono Ioc_subset_Ioi_self le_rfl
  · apply eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi)
    intro x (hx : 0 < x)
    apply hh_nonneg _ hx.le
  · have := (@hh_integrable 1 (1 / (2 * π)) 1 (by positivity) (by positivity) (by positivity))
    simpa [one_div, mul_inv_rev] using (this.mono_set Ioi_subset_Ici_self).integrable

lemma bound_sum_log0 {C : ℝ} (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤
      C * (1 + ∫ t in Ioi 0, hh (1 / (2 * π)) t) := by

  let f0 i := if i = 0 then 0 else f i
  have l1 : chebyWith C f0 := by
    intro n ; refine Finset.sum_le_sum (fun i _ => ?_) |>.trans (hf n)
    by_cases hi : i = 0 <;> simp [hi, f0]
  have l2 i : ‖f i‖ / i = ‖f0 i‖ / i := by by_cases hi : i = 0 <;> simp [hi, f0]
  simp_rw [l2] ; apply bound_sum_log rfl l1 hx

lemma bound_sum_log' {C : ℝ} (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤ C * (1 + 2 * π ^ 2) := by
  simpa only [hh_integral'] using bound_sum_log0 hf hx

variable (f x) in
lemma summable_fourier_aux (ψ : W21) (i : ℕ) :
    ‖f i / i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (i / x))‖ ≤
      W21.norm ψ * (‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹) := by
  calc
    ‖f i / i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (i / x))‖
        = ‖f i / i‖ * ‖𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (i / x))‖ := by
          rw [norm_mul]
    _ ≤ ‖f i / i‖ * (W21.norm ψ * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left (decay_bounds_key ψ (1 / (2 * π) * log (i / x)))
            (norm_nonneg (f i / i))
    _ = W21.norm ψ * (‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹) := by
          simp only [Complex.norm_div, RCLike.norm_natCast]
          ring

lemma summable_fourier (x : ℝ) (hx : 0 < x) (ψ : W21) (hcheby : cheby f) :
    Summable fun i ↦ ‖f i / ↑i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑i / x))‖ := by
  have l5 : Summable fun i ↦ ‖f i‖ / ↑i * ((1 + (1 / (2 * ↑π) * ↑(Real.log (↑i / x))) ^ 2)⁻¹) := by
    simpa using limiting_fourier_lim1_aux hcheby hx 1 (zero_le_one' ℝ)
  have l6 := summable_fourier_aux x f ψ
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) l6
    (by simpa using l5.const_smul (W21.norm ψ))

lemma bound_I1 (x : ℝ) (hx : 0 < x) (ψ : W21) (hcheby : cheby f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))‖ ≤
    W21.norm ψ • ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ := by

  have l5 : Summable fun i ↦ ‖f i‖ / ↑i * ((1 + (1 / (2 * ↑π) * ↑(Real.log (↑i / x))) ^ 2)⁻¹) := by
    simpa using limiting_fourier_lim1_aux hcheby hx 1 (zero_le_one' ℝ)
  have l6 := summable_fourier_aux x f ψ
  have l1 : Summable fun i ↦ ‖f i / ↑i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑i / x))‖ := by
    exact summable_fourier x hx ψ hcheby
  apply (norm_tsum_le_tsum_norm l1).trans
  calc
    (∑' (i : ℕ), ‖f i / ↑i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑i / x))‖)
        ≤ ∑' (i : ℕ),
            W21.norm ψ * (‖f i‖ / ↑i * (1 + (1 / (2 * π) * Real.log (↑i / x)) ^ 2)⁻¹) :=
          Summable.tsum_mono l1 (by simpa [smul_eq_mul] using l5.const_smul (W21.norm ψ)) l6
    _ = W21.norm ψ *
          ∑' (i : ℕ), ‖f i‖ / ↑i * (1 + (1 / (2 * π) * Real.log (↑i / x)) ^ 2)⁻¹ := by
          simpa [smul_eq_mul] using Summable.tsum_const_smul (W21.norm ψ) l5

lemma bound_I1' {C : ℝ} (x : ℝ) (hx : 1 ≤ x) (ψ : W21) (hcheby : chebyWith C f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))‖ ≤
      W21.norm ψ * C * (1 + 2 * π ^ 2) := by

  apply bound_I1 x (by linarith) ψ ⟨_, hcheby⟩ |>.trans
  rw [smul_eq_mul, mul_assoc]
  apply mul_le_mul le_rfl (bound_sum_log' hcheby hx) ?_ W21.norm_nonneg
  apply tsum_nonneg (fun i => by positivity)

lemma bound_I2 (x : ℝ) (ψ : W21) :
    ‖∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))‖ ≤ W21.norm ψ * (2 * π ^ 2) := by

  have key a : ‖𝓕 (ψ : ℝ → ℂ) (a / (2 * π))‖ ≤ W21.norm ψ * (1 + (a / (2 * π)) ^ 2)⁻¹ :=
    decay_bounds_key ψ _
  have twopi : 0 ≤ 2 * π := by simp [pi_nonneg]
  have l3 : Integrable (fun a ↦ (1 + (a / (2 * π)) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_div (by norm_num [pi_ne_zero])
  have l2 : IntegrableOn (fun i ↦ W21.norm ψ * (1 + (i / (2 * π)) ^ 2)⁻¹) (Ici (-Real.log x)) := by
    exact (l3.const_mul _).integrableOn
  have l1 : IntegrableOn (fun i ↦ ‖𝓕 (ψ : ℝ → ℂ) (i / (2 * π))‖) (Ici (-Real.log x)) := by
    refine ((l3.const_mul (W21.norm ψ)).mono' ?_ ?_).integrableOn
    · apply Continuous.aestronglyMeasurable ; fun_prop
    · simp only [norm_norm, key] ; simp
  have l5 : 0 ≤ᵐ[volume] fun a ↦ (1 + (a / (2 * π)) ^ 2)⁻¹ := by
    apply Eventually.of_forall ; intro x ; positivity
  refine (norm_integral_le_integral_norm _).trans <| (setIntegral_mono l1 l2 key).trans ?_
  rw [integral_const_mul] ; gcongr
  · apply W21.norm_nonneg
  refine (setIntegral_le_integral l3 l5).trans ?_
  rw [Measure.integral_comp_div (fun x => (1 + x ^ 2)⁻¹) (2 * π)]
  simp [abs_eq_self.mpr twopi] ; ring_nf ; rfl

lemma bound_main {C : ℝ} (A : ℂ) (x : ℝ) (hx : 1 ≤ x) (ψ : W21)
    (hcheby : chebyWith C f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))‖ ≤
      W21.norm ψ * (C * (1 + 2 * π ^ 2) + ‖A‖ * (2 * π ^ 2)) := by

  have l1 := bound_I1' x hx ψ hcheby
  have l2 := mul_le_mul (le_refl ‖A‖) (bound_I2 x ψ) (by positivity) (by positivity)
  apply norm_sub_le _ _ |>.trans ; rw [norm_mul]
  convert _root_.add_le_add l1 l2 using 1 ; ring

set_option backward.isDefEq.respectTransparency false in
lemma limiting_cor_W21 (ψ : W21) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) := by

  -- Shorter notation for clarity
  let S1 x (ψ : ℝ → ℂ) := ∑' (n : ℕ), f n / ↑n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑n / x))
  let S2 x (ψ : ℝ → ℂ) := ↑A * ∫ (u : ℝ) in Ici (-Real.log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))
  let S x ψ := S1 x ψ - S2 x ψ ; change Tendsto (fun x ↦ S x ψ) atTop (𝓝 0)

  -- Build the truncation
  obtain g := exists_trunc
  let Ψ R := g.scale R * ψ
  have key R : Tendsto (fun x ↦ S x (Ψ R)) atTop (𝓝 0) := limiting_cor (Ψ R) hf hcheby hG hG'

  -- Choose the truncation radius
  obtain ⟨C, hcheby⟩ := hcheby
  have hC : 0 ≤ C := by
    have : ‖f 0‖ ≤ C := by simpa [cumsum] using hcheby 1
    have : 0 ≤ ‖f 0‖ := by positivity
    linarith
  have key2 : Tendsto (fun R ↦ W21.norm (ψ - Ψ R)) atTop (𝓝 0) := W21_approximation ψ g
  simp_rw [Metric.tendsto_nhds] at key key2 ⊢ ; intro ε hε
  let M := C * (1 + 2 * π ^ 2) + ‖(A : ℂ)‖ * (2 * π ^ 2)
  obtain ⟨R, hRψ⟩ := (key2 ((ε / 2) / (1 + M)) (by positivity)).exists
  simp only [_root_.dist_zero_right, Real.norm_eq_abs, abs_eq_self.mpr W21.norm_nonneg] at hRψ key

  -- Apply the compact support case
  filter_upwards [eventually_ge_atTop 1, key R (ε / 2) (by positivity)] with x hx key

  -- Control the tail term
  have key3 : ‖S x (ψ - Ψ R)‖ < ε / 2 := by
    change ‖S x (ψ - W21.ofCS2 (Ψ R)).toFun‖ < ε / 2
    have : 0 < 1 + M := by positivity
    have hbound :
        ‖S x (ψ - W21.ofCS2 (Ψ R)).toFun‖ ≤
          W21.norm (ψ - W21.ofCS2 (Ψ R)).toFun * M := by
      simpa [S, S1, S2, M] using @bound_main f C A x hx (ψ - Ψ R) hcheby
    apply hbound.trans_lt
    have hnorm :
        W21.norm (ψ - W21.ofCS2 (Ψ R)).toFun = W21.norm (ψ.toFun - (Ψ R).toFun) := by
      simp [W21.ofCS2]
    rw [hnorm]
    have hMle : M ≤ 1 + M := by linarith
    apply (mul_le_mul_of_nonneg_left hMle W21.norm_nonneg).trans_lt
    calc
      W21.norm (ψ.toFun - (Ψ R).toFun) * (1 + M)
          < (ε / 2 / (1 + M)) * (1 + M) := mul_lt_mul_of_pos_right hRψ this
      _ = ε / 2 := by field_simp [this.ne']

  -- Conclude the proof
  have S1_sub_1 x : 𝓕 (⇑ψ - ⇑(Ψ R)) x = 𝓕 (ψ : ℝ → ℂ) x - 𝓕 ⇑(Ψ R) x := by
    have l1 : AEStronglyMeasurable (fun x_1 : ℝ ↦ cexp (-(2 * ↑π * (↑x_1 * ↑x) * I))) volume := by
      refine (Continuous.mul ?_ continuous_const).neg.cexp.aestronglyMeasurable
      apply continuous_const.mul <| contDiff_ofReal.continuous.mul continuous_const
    simp only [Real.fourier_eq', neg_mul, RCLike.inner_apply', conj_trivial, ofReal_neg,
      ofReal_mul, ofReal_ofNat, Pi.sub_apply, smul_eq_mul, mul_sub]
    apply integral_sub
    · apply ψ.hf.bdd_mul (c := 1) l1 ; simp [Complex.norm_exp]
    · apply (Ψ R : W21) |>.hf |>.bdd_mul (c := 1) l1
      simp [Complex.norm_exp]

  have S1_sub : S1 x (ψ - Ψ R) = S1 x ψ - S1 x (Ψ R) := by
    simp only [one_div, mul_inv_rev, S1_sub_1, mul_sub, S1] ; apply Summable.tsum_sub
    · have := summable_fourier x (by positivity) ψ ⟨_, hcheby⟩
      rw [summable_norm_iff] at this
      simpa using this
    · have := summable_fourier x (by positivity) (Ψ R) ⟨_, hcheby⟩
      rw [summable_norm_iff] at this
      simpa using this

  have S2_sub : S2 x (ψ - Ψ R) = S2 x ψ - S2 x (Ψ R) := by
    simp only [S1_sub_1, S2] ; rw [integral_sub]
    · ring
    · exact ψ.integrable_fourier (by positivity) |>.restrict
    · exact (Ψ R : W21).integrable_fourier (by positivity) |>.restrict

  have S_sub : S x (ψ - Ψ R) = S x ψ - S x (Ψ R) := by simp [S, S1_sub, S2_sub] ; ring
  simpa [S_sub, Ψ] using norm_add_le _ _ |>.trans_lt (_root_.add_lt_add key3 key)

lemma limiting_cor_schwartz (ψ : 𝓢(ℝ, ℂ)) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) :=
  limiting_cor_W21 ψ hf hcheby hG hG'

-- just the surjectivity is stated here, as this is all that is needed for the current
-- application, but perhaps one should state and prove bijectivity instead

lemma fourier_surjection_on_schwartz (f : 𝓢(ℝ, ℂ)) : ∃ g : 𝓢(ℝ, ℂ), 𝓕 g = f := by
  refine ⟨𝓕⁻ f, ?_⟩
  exact FourierTransform.fourier_fourierInv_eq f

noncomputable def toSchwartz (f : ℝ → ℂ) (h1 : ContDiff ℝ ∞ f)
    (h2 : HasCompactSupport f) : 𝓢(ℝ, ℂ) where
  toFun := f
  smooth' := h1
  decay' k n := by
    have l1 : Continuous (fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) := by
      have : ContDiff ℝ ∞ (iteratedFDeriv ℝ n f) := h1.iteratedFDeriv_right (mod_cast le_top)
      exact Continuous.mul (by continuity) this.continuous.norm
    have l2 : HasCompactSupport (fun x ↦ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) :=
      (h2.iteratedFDeriv _).norm.mul_left
    simpa using l1.bounded_above_of_compact_support l2

@[simp] lemma toSchwartz_apply (f : ℝ → ℂ) {h1 h2 x} : SchwartzMap.mk f h1 h2 x = f x := rfl

lemma comp_exp_support0 {Ψ : ℝ → ℂ} (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    ∀ᶠ x in 𝓝 0, Ψ x = 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (fun h => lt_irrefl 0 <| mem_Ioi.mp (hplus h))

lemma comp_exp_support1 {Ψ : ℝ → ℂ} (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    ∀ᶠ x in atBot, Ψ (exp x) = 0 :=
  Real.tendsto_exp_atBot <| comp_exp_support0 hplus

lemma comp_exp_support2 {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ) :
    ∀ᶠ (x : ℝ) in atTop, (Ψ ∘ rexp) x = 0 := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop] at hsupp
  exact Real.tendsto_exp_atTop hsupp.2

theorem comp_exp_support {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) : HasCompactSupport (Ψ ∘ rexp) := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop]
  exact ⟨comp_exp_support1 hplus, comp_exp_support2 hsupp⟩

set_option backward.isDefEq.respectTransparency false in
lemma wiener_ikehara_smooth_aux (l0 : Continuous Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) (x : ℝ) (hx : 0 < x) :
    ∫ (u : ℝ) in Ioi (-Real.log x), ↑(rexp u) * Ψ (rexp u) = ∫ (y : ℝ) in Ioi (1 / x), Ψ y := by

  have l1 : ContinuousOn rexp (Ici (-Real.log x)) := by fun_prop
  have l2 : Tendsto rexp atTop atTop := Real.tendsto_exp_atTop
  have l3 t (_ : t ∈ Ioi (-log x)) : HasDerivWithinAt rexp (rexp t) (Ioi t) t :=
    (Real.hasDerivAt_exp t).hasDerivWithinAt
  have l4 : ContinuousOn Ψ (rexp '' Ioi (-Real.log x)) := by fun_prop
  have l5 : IntegrableOn Ψ (rexp '' Ici (-Real.log x)) volume :=
    (l0.integrable_of_hasCompactSupport hsupp).integrableOn
  have l6 : IntegrableOn (fun x ↦ rexp x • (Ψ ∘ rexp) x) (Ici (-Real.log x)) volume := by
    refine (Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_).integrableOn
    change HasCompactSupport (rexp • (Ψ ∘ rexp))
    exact (comp_exp_support hsupp hplus).smul_left
  have := MeasureTheory.integral_deriv_smul_comp_Ioi l1 l2 l3 l4 l5 l6
  simpa [Real.exp_neg, Real.exp_log hx] using this

theorem wiener_ikehara_smooth_sub (h1 : Integrable Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    Tendsto (fun x ↦ (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
      atTop (𝓝 0) := by

  obtain ⟨ε, hε, hh⟩ := Metric.eventually_nhds_iff.mp <| comp_exp_support0 hplus
  apply tendsto_nhds_of_eventually_eq ; filter_upwards [eventually_gt_atTop ε⁻¹] with x hxε

  have l1 : Integrable (indicator (Ioi x⁻¹) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi
  have l2 : Integrable (indicator (Ioi 0) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi

  simp_rw [← MeasureTheory.integral_indicator measurableSet_Ioi, ← mul_sub, ← integral_sub l1 l2]
  simp only [mul_eq_zero, ofReal_eq_zero]
  right
  apply MeasureTheory.integral_eq_zero_of_ae
  apply Eventually.of_forall
  intro t
  simp only [Pi.zero_apply]

  have hε' : 0 < ε⁻¹ := by positivity
  have hx : 0 < x := by linarith
  have hx' : 0 < x⁻¹ := by positivity
  have hεx : x⁻¹ < ε := (inv_lt_comm₀ hε hx).mp hxε

  have l3 : Ioi 0 = Ioc 0 x⁻¹ ∪ Ioi x⁻¹ := by
    ext t ; simp only [mem_Ioi, mem_union, mem_Ioc] ; constructor <;> intro h
    · simp [h, le_or_gt]
    · cases h with
      | inl h => exact h.1
      | inr h => exact hx'.trans h
  have l4 : Disjoint (Ioc 0 x⁻¹) (Ioi x⁻¹) := by simp
  have l5 := Set.indicator_union_of_disjoint l4 Ψ
  rw [l3, l5]
  simp only
  rw [add_comm, sub_add_cancel_left]
  by_cases ht : t ∈ Ioc 0 x⁻¹
  · simp only [ht, indicator_of_mem, neg_eq_zero]
    apply hh ; simp only [mem_Ioc, _root_.dist_zero_right, norm_eq_abs] at ht ⊢
    apply hεx.trans_le'
    rw [abs_le] ; constructor <;> linarith
  simp [ht]

lemma wiener_ikehara_smooth (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x - A * ∫ y in Set.Ioi 0, Ψ y)
      atTop (𝓝 0) := by

  let h (x : ℝ) : ℂ := rexp (2 * π * x) * Ψ (exp (2 * π * x))
  have h1 : ContDiff ℝ ∞ h := by
    have : ContDiff ℝ ∞ (fun x : ℝ => (rexp (2 * π * x))) := (contDiff_const.mul contDiff_id).exp
    exact (contDiff_ofReal.comp this).mul (hsmooth.comp this)
  have h2 : HasCompactSupport h := by
    have : 2 * π ≠ 0 := by simp [pi_ne_zero]
    have hprod : HasCompactSupport
        (((fun x : ℝ => cexp (2 * ↑π * ↑x)) * fun x => Ψ (rexp (2 * π * x)))) :=
      (comp_exp_support hsupp hplus).comp_smul this |>.mul_left
    rw [hasCompactSupport_iff_eventuallyEq] at hprod ⊢
    exact hprod.mono fun x hx => by
      simpa [h, Pi.mul_apply] using hx
  obtain ⟨g, hg⟩ := fourier_surjection_on_schwartz (toSchwartz h h1 h2)

  have l1 {y} (hy : 0 < y) : y * Ψ y = 𝓕 g (1 / (2 * π) * Real.log y) := by
    simp only [one_div, mul_inv_rev, hg, toSchwartz, ofReal_exp, ofReal_mul, ofReal_ofNat,
      toSchwartz_apply, ofReal_inv, h]
    field_simp
    norm_cast
    rw [Real.exp_log hy]

  have key := limiting_cor_schwartz g hf hcheby hG hG'

  have l2 : ∀ᶠ x in atTop, ∑' (n : ℕ), f n / ↑n * 𝓕 g (1 / (2 * π) * Real.log (↑n / x)) =
      ∑' (n : ℕ), f n * Ψ (↑n / x) / x := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    congr ; ext n
    by_cases hn : n = 0
    · simp [hn, (comp_exp_support0 hplus).self_of_nhds]
    rw [← l1 (by positivity)]
    have : (n : ℂ) ≠ 0 := by simpa using hn
    have : (x : ℂ) ≠ 0 := by simpa using hx.ne.symm
    simp only [ofReal_div, ofReal_natCast]
    field_simp

  have l3 : ∀ᶠ x in atTop, ↑A * ∫ (u : ℝ) in Ici (-Real.log x), 𝓕 g (u / (2 * π)) =
      ↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    congr 1
    simp only [hg, toSchwartz, ofReal_exp, ofReal_mul, ofReal_ofNat, toSchwartz_apply,
      ofReal_div, h]
    norm_cast ; field_simp; norm_cast
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    exact wiener_ikehara_smooth_aux hsmooth.continuous hsupp hplus x hx

  have l4 : Tendsto (fun x => (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
      atTop (𝓝 0) := by
    exact wiener_ikehara_smooth_sub (hsmooth.continuous.integrable_of_hasCompactSupport hsupp) hplus

  simpa [tsum_div_const] using (key.congr' <| EventuallyEq.sub l2 l3) |>.add l4

lemma wiener_ikehara_smooth' (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) :=
  tendsto_sub_nhds_zero_iff.mp <| wiener_ikehara_smooth hf hcheby hG hG' hsmooth hsupp hplus

local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩

lemma wiener_ikehara_smooth_real {f : ℕ → ℝ} {Ψ : ℝ → ℝ}
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) := by

  let Ψ' := ofReal ∘ Ψ
  have l1 : ContDiff ℝ ∞ Ψ' := contDiff_ofReal.comp hsmooth
  have l2 : HasCompactSupport Ψ' := hsupp.comp_left rfl
  have l3 : closure (Function.support Ψ') ⊆ Ioi 0 := by rwa [Function.support_comp_eq] ; simp
  have key := (continuous_re.tendsto _).comp
    (@wiener_ikehara_smooth' A Ψ G f hf hcheby hG hG' l1 l2 l3)
  simp at key ; norm_cast at key

lemma interval_approx_inf (ha : 0 < a) (hab : a < b) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      closure (Function.support ψ) ⊆ Set.Ioi 0 ∧
        ψ ≤ indicator (Ico a b) 1 ∧ b - a - ε ≤ ∫ y in Ioi 0, ψ y := by

  have l1 : Iio ((b - a) / 3) ∈ 𝓝[>] 0 := nhdsWithin_le_nhds <| Iio_mem_nhds <| by
    rw [← sub_pos] at hab
    positivity
  filter_upwards [self_mem_nhdsWithin, l1] with ε (hε : 0 < ε) (hε' : ε < (b - a) / 3)
  have l2 : a < a + ε / 2 := by simp [hε]
  have l3 : b - ε / 2 < b := by simp [hε]
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := smooth_urysohn_support_Ioo l2 l3
  refine ⟨ψ, h1, h2, ?_, ?_, ?_⟩
  · simp [h5, hab.ne, Icc_subset_Ioi_iff hab.le, ha]
  · exact h4.trans <| indicator_le_indicator_of_subset Ioo_subset_Ico_self (by simp)
  · have l4 : 0 ≤ b - a - ε := by linarith
    have l5 : Icc (a + ε / 2) (b - ε / 2) ⊆ Ioi 0 := by
      intro t ht
      simp only [mem_Icc, mem_Ioi] at ht ⊢
      exact ha.trans <| l2.trans_le <| ht.1
    have l6 : Icc (a + ε / 2) (b - ε / 2) ∩ Ioi 0 = Icc (a + ε / 2) (b - ε / 2) :=
      inter_eq_left.mpr l5
    have l7 : ∫ y in Ioi 0, indicator (Icc (a + ε / 2) (b - ε / 2)) 1 y = b - a - ε := by
      simp only [measurableSet_Icc, integral_indicator_one, measureReal_restrict_apply, l6,
        volume_real_Icc]
      convert max_eq_left l4 using 1 ; ring_nf
    have l8 : IntegrableOn ψ (Ioi 0) volume :=
      (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    rw [← l7] ; apply setIntegral_mono ?_ l8 h3
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Icc]
    apply IntegrableOn.mono ?_ subset_rfl Measure.restrict_le_self
    apply integrableOn_const <;>
    simp

lemma interval_approx_sup (ha : 0 < a) (hab : a < b) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      closure (Function.support ψ) ⊆ Set.Ioi 0 ∧
        indicator (Ico a b) 1 ≤ ψ ∧ ∫ y in Ioi 0, ψ y ≤ b - a + ε := by

  have l1 : Iio (a / 2) ∈ 𝓝[>] 0 := nhdsWithin_le_nhds <| Iio_mem_nhds (by linarith)
  filter_upwards [self_mem_nhdsWithin, l1] with ε (hε : 0 < ε) (hε' : ε < a / 2)
  have l2 : a - ε / 2 < a := by linarith
  have l3 : b < b + ε / 2 := by linarith
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := smooth_urysohn_support_Ioo l2 l3
  refine ⟨ψ, h1, h2, ?_, ?_, ?_⟩
  · have l4 : a - ε / 2 < b + ε / 2 := by linarith
    have l5 : ε / 2 < a := by linarith
    simp [h5, l4.ne, Icc_subset_Ioi_iff l4.le, l5]
  · apply le_trans ?_ h3
    apply indicator_le_indicator_of_subset Ico_subset_Icc_self (by simp)
  · have l4 : 0 ≤ b - a + ε := by linarith
    have l5 : Ioo (a - ε / 2) (b + ε / 2) ⊆ Ioi 0 := by intro t ht ; simp at ht ⊢ ; linarith
    have l6 : Ioo (a - ε / 2) (b + ε / 2) ∩ Ioi 0 = Ioo (a - ε / 2) (b + ε / 2) := inter_eq_left.mpr l5
    have l7 : ∫ y in Ioi 0, indicator (Ioo (a - ε / 2) (b + ε / 2)) 1 y = b - a + ε := by
      simp only [measurableSet_Ioo, integral_indicator_one, measureReal_restrict_apply, l6,
        volume_real_Ioo]
      convert max_eq_left l4 using 1 ; ring_nf
    have l8 : IntegrableOn ψ (Ioi 0) volume := (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    rw [← l7]
    refine setIntegral_mono l8 ?_ h4
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo]
    apply IntegrableOn.mono ?_ subset_rfl Measure.restrict_le_self
    apply integrableOn_const <;>
    simp

lemma WI_summable {f : ℕ → ℝ} {g : ℝ → ℝ} (hg : HasCompactSupport g) (hx : 0 < x) :
    Summable (fun n => f n * g (n / x)) := by
  obtain ⟨M, hM⟩ := hg.bddAbove.mono subset_closure
  apply summable_of_hasFiniteSupport
  unfold Function.HasFiniteSupport
  simp only [Function.support_mul] ; apply Finite.inter_of_right ; rw [finite_iff_bddAbove]
  exact ⟨Nat.ceil (M * x), fun i hi => by simpa using Nat.ceil_mono ((div_le_iff₀ hx).mp (hM hi))⟩

lemma WI_sum_le {f : ℕ → ℝ} {g₁ g₂ : ℝ → ℝ} (hf : 0 ≤ f) (hg : g₁ ≤ g₂) (hx : 0 < x)
    (hg₁ : HasCompactSupport g₁) (hg₂ : HasCompactSupport g₂) :
    (∑' n, f n * g₁ (n / x)) / x ≤ (∑' n, f n * g₂ (n / x)) / x := by
  apply div_le_div_of_nonneg_right ?_ hx.le
  exact Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (hg _) (hf _))
    (WI_summable hg₁ hx) (WI_summable hg₂ hx)

lemma WI_sum_Iab_le {f : ℕ → ℝ} (hpos : 0 ≤ f) {C : ℝ} (hcheby : chebyWith C f) (hb : 0 < b) (hxb : 2 / b < x) :
    (∑' n, f n * indicator (Ico a b) 1 (n / x)) / x ≤ C * 2 * b := by
  have hb' : 0 < 2 / b := by positivity
  have hx : 0 < x := by linarith
  have hxb' : 2 < x * b := (div_lt_iff₀ hb).mp hxb
  have l1 (i : ℕ) (hi : i ∉ Finset.range ⌈b * x⌉₊) : f i * indicator (Ico a b) 1 (i / x) = 0 := by
    simp_all [le_div_iff₀ hx]
  have l2 (i : ℕ) (_ : i ∈ Finset.range ⌈b * x⌉₊) : f i * indicator (Ico a b) 1 (i / x) ≤ |f i| := by
    rw [abs_eq_self.mpr (hpos _)]
    convert_to _ ≤ f i * 1
    · ring
    apply mul_le_mul_of_nonneg_left ?_ (hpos _)
    by_cases hi : (i / x) ∈ (Ico a b) <;> simp [hi]
  rw [tsum_eq_sum l1, div_le_iff₀ hx, mul_assoc, mul_assoc]
  apply Finset.sum_le_sum l2 |>.trans
  have := hcheby ⌈b * x⌉₊ ; simp only [norm_real, norm_eq_abs] at this ; apply this.trans
  have : 0 ≤ C := by have := hcheby 1 ; simp only [cumsum, Finset.range_one, norm_real,
    Finset.sum_singleton, Nat.cast_one, mul_one] at this ; exact (abs_nonneg _).trans this
  refine mul_le_mul_of_nonneg_left ?_ this
  apply (Nat.ceil_lt_add_one (by positivity)).le.trans
  linarith

lemma WI_sum_Iab_le' {f : ℕ → ℝ} (hpos : 0 ≤ f) {C : ℝ} (hcheby : chebyWith C f) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, (∑' n, f n * indicator (Ico a b) 1 (n / x)) / x ≤ C * 2 * b := by
  filter_upwards [eventually_gt_atTop (2 / b)] with x hx using WI_sum_Iab_le hpos hcheby hb hx

lemma le_of_eventually_nhdsWithin {a b : ℝ} (h : ∀ᶠ c in 𝓝[>] b, a ≤ c) : a ≤ b := by
  apply le_of_forall_gt ; intro d hd
  have key : ∀ᶠ c in 𝓝[>] b, c < d := by
    apply eventually_of_mem (U := Iio d) ?_ (fun x hx => hx)
    rw [mem_nhdsWithin]
    refine ⟨Iio d, isOpen_Iio, hd, inter_subset_left⟩
  obtain ⟨x, h1, h2⟩ := (h.and key).exists
  linarith

lemma ge_of_eventually_nhdsWithin {a b : ℝ} (h : ∀ᶠ c in 𝓝[<] b, c ≤ a) : b ≤ a := by
  apply le_of_forall_lt ; intro d hd
  have key : ∀ᶠ c in 𝓝[<] b, c > d := by
    apply eventually_of_mem (U := Ioi d) ?_ (fun x hx => hx)
    rw [mem_nhdsWithin]
    refine ⟨Ioi d, isOpen_Ioi, hd, inter_subset_left⟩
  obtain ⟨x, h1, h2⟩ := (h.and key).exists
  linarith

lemma WI_tendsto_aux (a b : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun c => c / A - (b - a)) (𝓝[>] (A * (b - a))) (𝓝[>] 0) := by
  rw [Metric.tendsto_nhdsWithin_nhdsWithin]
  intro ε hε
  refine ⟨A * ε, by positivity, ?_⟩
  intro x hx1 hx2
  constructor
  · simpa [lt_div_iff₀' hA]
  · simp only [Real.dist_eq, _root_.dist_zero_right, Real.norm_eq_abs] at hx2 ⊢
    have : |x / A - (b - a)| = |x - A * (b - a)| / A := by
      rw [← abs_eq_self.mpr hA.le, ← abs_div, abs_eq_self.mpr hA.le] ; congr ; field_simp
    rwa [this, div_lt_iff₀' hA]

lemma WI_tendsto_aux' (a b : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun c => (b - a) - c / A) (𝓝[<] (A * (b - a))) (𝓝[>] 0) := by
  rw [Metric.tendsto_nhdsWithin_nhdsWithin]
  intro ε hε
  refine ⟨A * ε, by positivity, ?_⟩
  intro x hx1 hx2
  constructor
  · simpa [div_lt_iff₀' hA]
  · simp only [Real.dist_eq, _root_.dist_zero_right, norm_eq_abs] at hx2 ⊢
    have : |(b - a) - x / A| = |A * (b - a) - x| / A := by
      rw [← abs_eq_self.mpr hA.le, ← abs_div, abs_eq_self.mpr hA.le] ; congr ; field_simp
    rwa [this, div_lt_iff₀' hA, ← neg_sub, abs_neg]

theorem residue_nonneg {f : ℕ → ℝ} (hpos : 0 ≤ f)
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm (fun n ↦ ↑(f n)) σ')) (hcheby : cheby fun n ↦ ↑(f n))
    (hG : ContinuousOn G {s | 1 ≤ s.re}) (hG' : EqOn G (fun s ↦ LSeries (fun n ↦ ↑(f n)) s - ↑A / (s - 1)) {s | 1 < s.re}) : 0 ≤ A := by
  let S (g : ℝ → ℝ) (x : ℝ) := (∑' n, f n * g (n / x)) / x
  have hSnonneg {g : ℝ → ℝ} (hg : 0 ≤ g) : ∀ᶠ x : ℝ in atTop, 0 ≤ S g x := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact div_nonneg (tsum_nonneg (fun i => mul_nonneg (hpos _) (hg _))) hx
  obtain ⟨ε, ψ, h1, h2, h3, h4, -⟩ := (interval_approx_sup zero_lt_one one_lt_two).exists
  have key := @wiener_ikehara_smooth_real A G f ψ hf hcheby hG hG' h1 h2 h3
  have l2 : 0 ≤ ψ := by apply le_trans _ h4 ; apply indicator_nonneg ; simp
  have l1 : ∀ᶠ x in atTop, 0 ≤ S ψ x := hSnonneg l2
  have l3 : 0 ≤ A * ∫ (y : ℝ) in Ioi 0, ψ y := ge_of_tendsto key l1
  have l4 : 0 < ∫ (y : ℝ) in Ioi 0, ψ y := by
    have r1 : 0 ≤ᵐ[Measure.restrict volume (Ioi 0)] ψ := Eventually.of_forall l2
    have r2 : IntegrableOn (fun y ↦ ψ y) (Ioi 0) volume :=
      (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    have r3 : Ico 1 2 ⊆ Function.support ψ := by intro x hx ; have := h4 x ; simp [hx] at this ⊢ ; linarith
    have r4 : Ico 1 2 ⊆ Function.support ψ ∩ Ioi 0 := by
      simp only [subset_inter_iff, r3, true_and] ; apply Ico_subset_Icc_self.trans ; rw [Icc_subset_Ioi_iff] <;> linarith
    have r5 : 1 ≤ volume (Function.support ψ ∩ Ioi 0) := by
      calc
        (1 : ENNReal) = volume (Ico (1 : ℝ) 2) := by
          simp [Real.volume_Ico]
          norm_num
        _ ≤ volume (Function.support ψ ∩ Ioi 0) := volume.mono r4
    simpa [setIntegral_pos_iff_support_of_nonneg_ae r1 r2] using zero_lt_one.trans_le r5
  have := div_nonneg l3 l4.le ; field_simp at this ; exact this

lemma WienerIkeharaInterval {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * (indicator (Ico a b) 1 (n / x))) / x) atTop (nhds (A * (b - a))) := by

  -- Take care of the trivial case `a = b`
  by_cases hab : a = b
  · simp [hab]
  replace hb : a < b := lt_of_le_of_ne hb hab ; clear hab

  -- Notation to make the proof more readable
  let S (g : ℝ → ℝ) (x : ℝ) :=  (∑' n, f n * g (n / x)) / x
  have hSnonneg {g : ℝ → ℝ} (hg : 0 ≤ g) : ∀ᶠ x : ℝ in atTop, 0 ≤ S g x := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    refine div_nonneg ?_ hx
    refine tsum_nonneg (fun i => mul_nonneg (hpos _) (hg _))
  have hA : 0 ≤ A := residue_nonneg hpos hf hcheby hG hG'

  -- A few facts about the indicator function of `Icc a b`
  let Iab : ℝ → ℝ := indicator (Ico a b) 1
  change Tendsto (S Iab) atTop (𝓝 (A * (b - a)))
  have hIab : HasCompactSupport Iab := by simpa [Iab, HasCompactSupport, tsupport, hb.ne] using isCompact_Icc
  have Iab_nonneg : ∀ᶠ x : ℝ in atTop, 0 ≤ S Iab x := hSnonneg (indicator_nonneg (by simp))
  have Iab2 : IsBoundedUnder (· ≤ ·) atTop (S Iab) := by
    obtain ⟨C, hC⟩ := hcheby ; exact ⟨C * 2 * b, WI_sum_Iab_le' hpos hC (by linarith)⟩
  have Iab3 : IsBoundedUnder (· ≥ ·) atTop (S Iab) := ⟨0, Iab_nonneg⟩
  have Iab0 : IsCoboundedUnder (· ≥ ·) atTop (S Iab) := Iab2.isCoboundedUnder_ge
  have Iab1 : IsCoboundedUnder (· ≤ ·) atTop (S Iab) := Iab3.isCoboundedUnder_le

  -- Bound from above by a smooth function
  have sup_le : limsup (S Iab) atTop ≤ A * (b - a) := by
    have l_sup : ∀ᶠ ε in 𝓝[>] 0, limsup (S Iab) atTop ≤ A * (b - a + ε) := by
      filter_upwards [interval_approx_sup ha hb] with ε ⟨ψ, h1, h2, h3, h4, h6⟩
      have l1 : Tendsto (S ψ) atTop _ := wiener_ikehara_smooth_real hf hcheby hG hG' h1 h2 h3
      have l6 : S Iab ≤ᶠ[atTop] S ψ := by
        filter_upwards [eventually_gt_atTop 0] with x hx using WI_sum_le hpos h4 hx hIab h2
      have l5 : IsBoundedUnder (· ≤ ·) atTop (S ψ) := l1.isBoundedUnder_le
      have l3 : limsup (S Iab) atTop ≤ limsup (S ψ) atTop := limsup_le_limsup l6 Iab1 l5
      apply l3.trans ; rw [l1.limsup_eq] ; gcongr
    obtain rfl | h := eq_or_ne A 0
    · simpa using l_sup
    apply le_of_eventually_nhdsWithin
    have key : 0 < A := lt_of_le_of_ne hA h.symm
    filter_upwards [WI_tendsto_aux a b key l_sup] with x hx
    simpa [mul_div_cancel₀ _ h] using hx

  -- Bound from below by a smooth function
  have le_inf : A * (b - a) ≤ liminf (S Iab) atTop := by
    have l_inf : ∀ᶠ ε in 𝓝[>] 0, A * (b - a - ε) ≤ liminf (S Iab) atTop := by
      filter_upwards [interval_approx_inf ha hb] with ε ⟨ψ, h1, h2, h3, h5, h6⟩
      have l1 : Tendsto (S ψ) atTop _ := wiener_ikehara_smooth_real hf hcheby hG hG' h1 h2 h3
      have l2 : S ψ ≤ᶠ[atTop] S Iab := by
        filter_upwards [eventually_gt_atTop 0] with x hx using WI_sum_le hpos h5 hx h2 hIab
      have l4 : IsBoundedUnder (· ≥ ·) atTop (S ψ) := l1.isBoundedUnder_ge
      have l3 : liminf (S ψ) atTop ≤ liminf (S Iab) atTop := liminf_le_liminf l2 l4 Iab0
      apply le_trans ?_ l3 ; rw [l1.liminf_eq] ; gcongr
    obtain rfl | h := eq_or_ne A 0
    · simpa using l_inf
    apply ge_of_eventually_nhdsWithin
    have key : 0 < A := lt_of_le_of_ne hA h.symm
    filter_upwards [WI_tendsto_aux' a b key l_inf] with x hx
    simpa [mul_div_cancel₀ _ h] using hx

  -- Combine the two bounds
  have : liminf (S Iab) atTop ≤ limsup (S Iab) atTop := liminf_le_limsup Iab2 Iab3
  refine tendsto_of_liminf_eq_limsup ?_ ?_ Iab2 Iab3 <;> linarith

lemma lt_ceil_mul_iff (hx : 0 < x) : n < ⌈b * x⌉₊ ↔ n / x < b := by
  rw [div_lt_iff₀ hx, Nat.lt_ceil]

lemma ceil_mul_le_iff (hx : 0 < x) : ⌈a * x⌉₊ ≤ n ↔ a ≤ n / x := by
  rw [le_div_iff₀ hx, Nat.ceil_le]

lemma mem_Ico_iff_div (hx : 0 < x) : n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊ ↔ n / x ∈ Ico a b := by
  rw [Finset.mem_Ico, mem_Ico, ceil_mul_le_iff hx, lt_ceil_mul_iff hx]

lemma tsum_indicator {f : ℕ → ℝ} (hx : 0 < x) :
    ∑' n, f n * (indicator (Ico a b) 1 (n / x)) = ∑ n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n := by
  have l1 : ∀ n ∉ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n * indicator (Ico a b) 1 (↑n / x) = 0 := by
    simp [mem_Ico_iff_div hx] ; tauto
  rw [tsum_eq_sum l1] ; apply Finset.sum_congr rfl ; simp only [mem_Ico_iff_div hx] ; intro n hn ; simp [hn]

lemma WienerIkeharaInterval_discrete {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n) / x) atTop (nhds (A * (b - a))) := by
  apply (WienerIkeharaInterval hpos hf hcheby hG hG' ha hb).congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [tsum_indicator hx]

lemma WienerIkeharaInterval_discrete' {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Ico ⌈a * N⌉₊ ⌈b * N⌉₊, f n) / N) atTop (nhds (A * (b - a))) :=
  WienerIkeharaInterval_discrete hpos hf hcheby hG hG' ha hb |>.comp tendsto_natCast_atTop_atTop

-- TODO with `Ico`

/-- A version of the *Wiener-Ikehara Tauberian Theorem*: If `f` is a nonnegative arithmetic
function whose L-series has a simple pole at `s = 1` with residue `A` and otherwise extends
continuously to the closed half-plane `re s ≥ 1`, then `∑ n < N, f n` is asymptotic to `A*N`. -/

lemma tendsto_mul_ceil_div :
    Tendsto (fun (p : ℝ × ℕ) => ⌈p.1 * p.2⌉₊ / (p.2 : ℝ)) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
  rw [Metric.tendsto_nhds] ; intro δ hδ
  have l1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 (δ / 2) := inter_mem_nhdsWithin _ (Iio_mem_nhds (by positivity))
  have l2 : ∀ᶠ N : ℕ in atTop, 1 ≤ δ / 2 * N := by
    apply Tendsto.eventually_ge_atTop
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [l1.prod_mk l2] with (ε, N) ⟨⟨hε, h1⟩, h2⟩ ; dsimp only at *
  have l3 : 0 < (N : ℝ) := by
    simp only [Nat.cast_pos, Nat.pos_iff_ne_zero] ; rintro rfl ; simp [zero_lt_one.not_ge] at h2
  have l5 : 0 ≤ ε * ↑N := by positivity
  have l6 : ε * N ≤ δ / 2 * N := mul_le_mul h1.le le_rfl (by positivity) (by positivity)
  simp only [_root_.dist_zero_right, norm_div, RCLike.norm_natCast, div_lt_iff₀ l3, gt_iff_lt]
  convert (Nat.ceil_lt_add_one l5).trans_le (add_le_add l6 h2) using 1 ; ring

noncomputable def S (f : ℕ → 𝕜) (ε : ℝ) (N : ℕ) : 𝕜 := (∑ n ∈ Finset.Ico ⌈ε * N⌉₊ N, f n) / N

lemma S_sub_S {f : ℕ → 𝕜} {ε : ℝ} {N : ℕ} (hε : ε ≤ 1) : S f 0 N - S f ε N = cumsum f ⌈ε * N⌉₊ / N := by
  have r1 : Finset.range N = Finset.range ⌈ε * N⌉₊ ∪ Finset.Ico ⌈ε * N⌉₊ N := by
    rw [Finset.range_eq_Ico] ; symm ; rw [Finset.range_eq_Ico]
    exact Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _)
      (Nat.ceil_le.mpr (mul_le_of_le_one_left N.cast_nonneg hε))
  have r2 : Disjoint (Finset.range ⌈ε * N⌉₊) (Finset.Ico ⌈ε * N⌉₊ N) := by
    rw [Finset.range_eq_Ico] ; apply Finset.Ico_disjoint_Ico_consecutive
  simp [S, r1, Finset.sum_union r2, cumsum, add_div]

lemma tendsto_S_S_zero {f : ℕ → ℝ} (hpos : 0 ≤ f) (hcheby : cheby f) :
    TendstoUniformlyOnFilter (S f) (S f 0) (𝓝[>] 0) atTop := by
  rw [Metric.tendstoUniformlyOnFilter_iff] ; intro δ hδ
  obtain ⟨C, hC⟩ := hcheby
  have l1 : ∀ᶠ (p : ℝ × ℕ) in 𝓝[>] 0 ×ˢ atTop, C * ⌈p.1 * p.2⌉₊ / p.2 < δ := by
    have r1 := tendsto_mul_ceil_div.const_mul C
    simp only [mul_div_assoc', mul_zero] at r1 ; exact r1 (Iio_mem_nhds hδ)
  have : Ioc 0 1 ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
  filter_upwards [l1, Eventually.prod_inl this _] with (ε, N) h1 h2
  have l2 : ‖cumsum f ⌈ε * ↑N⌉₊ / ↑N‖ ≤ C * ⌈ε * N⌉₊ / N := by
    have r1 := hC ⌈ε * N⌉₊
    have r2 : 0 ≤ cumsum f ⌈ε * N⌉₊ := by apply cumsum_nonneg hpos
    simp only [norm_real, norm_of_nonneg (hpos _), norm_div,
      norm_of_nonneg r2, Real.norm_natCast] at r1 ⊢
    apply div_le_div_of_nonneg_right r1 (by positivity)
  simpa [Real.dist_eq, ← S_sub_S h2.2] using l2.trans_lt h1

set_option maxHeartbeats 1000000 in
-- The Wiener-Ikehara argument below combines several long asymptotic estimates,
-- and the final proof search exceeds Lean's default heartbeat limit.
theorem WienerIkeharaTheorem' {f : ℕ → ℝ} (hpos : 0 ≤ f)
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun N => cumsum f N / N) atTop (𝓝 A) := by

  have h_event : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Tendsto (S f ε) atTop (𝓝 (A * (1 - ε))) := by
    have L0 : Ioc 0 1 ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
    apply eventually_of_mem L0
    intro ε hε
    have hdisc := WienerIkeharaInterval_discrete' hpos hf hcheby hG hG' hε.1 hε.2
    exact hdisc.congr' (Eventually.of_forall fun N => by simp [S])
  have hlim : Tendsto (fun ε : ℝ => A * (1 - ε)) (𝓝[>] 0) (𝓝 A) := by
    have hε : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (hε.const_sub 1).const_mul A
  have hmain : Tendsto (S f 0) atTop (𝓝 A) :=
    (tendsto_S_S_zero hpos hcheby).tendsto_of_eventually_tendsto h_event hlim
  exact hmain.congr' (Eventually.of_forall fun N => by simp [S, cumsum])

theorem vonMangoldt_cheby : cheby Λ := by
  use Real.log 4 + 4
  intro N
  by_cases! h : N = 0
  · simp [h, cumsum]
  simp only [cumsum, norm_real, norm_eq_abs]
  rw [Nat.range_eq_Icc_zero_sub_one _ h, (by simp : N - 1 = ⌊(N : ℝ) - 1⌋₊)]
  simp_rw [abs_of_nonneg vonMangoldt_nonneg]
  rw [← Chebyshev.psi_eq_sum_Icc]
  grw [Chebyshev.psi_le_const_mul_self <| sub_nonneg_of_le <| Nat.one_le_cast_iff_ne_zero.mpr h]
  gcongr
  linarith

-- Proof extracted from the `EulerProducts` project so we can adapt it to the
-- version of the Wiener-Ikehara theorem proved above (with the `cheby`
-- hypothesis)

theorem WeakPNT : Tendsto (fun N ↦ cumsum Λ N / N) atTop (𝓝 1) := by
  let F := vonMangoldt.LFunctionResidueClassAux (q := 1) 1
  have hnv := riemannZeta_ne_zero_of_one_le_re
  have l1 (n : ℕ) : 0 ≤ Λ n := vonMangoldt_nonneg
  have l2 s (hs : 1 < s.re) : F s = LSeries Λ s - 1 / (s - 1) := by
    have := vonMangoldt.eqOn_LFunctionResidueClassAux (q := 1) isUnit_one hs
    simp only [F, this, vonMangoldt.residueClass, Nat.totient_one, Nat.cast_one, inv_one, one_div, sub_left_inj]
    apply LSeries_congr
    intro n _
    simp only [ofReal_inj, indicator_apply_eq_self, mem_ofPred_eq]
    exact fun hn ↦ absurd (Subsingleton.eq_one _) hn
  have l3 : ContinuousOn F {s | 1 ≤ s.re} := vonMangoldt.continuousOn_LFunctionResidueClassAux 1
  have l4 : cheby Λ := vonMangoldt_cheby
  have l5 (σ' : ℝ) (hσ' : 1 < σ') : Summable (nterm Λ σ') := by
    simpa only [← nterm_eq_norm_term] using (@ArithmeticFunction.LSeriesSummable_vonMangoldt σ' hσ').norm
  apply WienerIkeharaTheorem' l1 l5 l4 l3 l2

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/PrimeNumberTheoremAnd/Consequences.lean` -/

section
set_option lang.lemmaCmd true

open ArithmeticFunction hiding log
open Nat hiding log
open Finset
open BigOperators Filter Real Asymptotics MeasureTheory intervalIntegral
open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega Chebyshev

lemma th43_b (x : ℝ) (hx : 2 ≤ x) :
    Nat.primeCounting ⌊x⌋₊ =
      θ x / log x + ∫ t in Set.Icc 2 x, θ t / (t * (Real.log t) ^ 2) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx]
  exact Chebyshev.primeCounting_eq_theta_div_log_add_integral hx

/-- If u ~ v and u-w = o(v) then w ~ v. -/
private theorem _root_.Asymptotics.IsEquivalent.add_isLittleO'' {α : Type*} {β : Type*} [NormedAddCommGroup β]
    {u : α → β} {v : α → β} {w : α → β} {l : Filter α}
    (huv : Asymptotics.IsEquivalent l u v) (hwu : (u - w) =o[l] v) :
    Asymptotics.IsEquivalent l w v := by
  rw [← sub_sub_self u w]
  exact Asymptotics.IsEquivalent.sub_isLittleO huv hwu

theorem WeakPNT' : Tendsto (fun N ↦ (∑ n ∈ Iic N, Λ n) / N) atTop (nhds 1) := by
  have : (fun N ↦ (∑ n ∈ Iic N, Λ n) / N) =
      (fun N ↦ (∑ n ∈ range N, Λ n)/N + Λ N / N) := by
    ext N
    have : N ∈ Iic N := mem_Iic.mpr (le_refl _)
    rw [← Finset.sum_erase_add _ _ this, ← Nat.Iio_eq_range, Iic_erase]
    exact add_div _ _ _

  rw [this, ← add_zero 1]
  apply Tendsto.add WeakPNT
  convert squeeze_zero (f := fun N ↦ Λ N / N) (g := fun N ↦ log N / N) (t₀ := atTop) ?_ ?_ ?_
  · intro N
    exact div_nonneg vonMangoldt_nonneg (cast_nonneg N)
  · intro N
    exact div_le_div_of_nonneg_right vonMangoldt_le_log (cast_nonneg N)
  have := Real.tendsto_pow_log_div_pow_atTop 1 1 Real.zero_lt_one
  simp only [rpow_one] at this
  exact Tendsto.comp this tendsto_natCast_atTop_atTop

/-- An alternate form of the Weak PNT. -/
theorem WeakPNT'' : ψ ~[atTop] (fun x ↦ x) := by
    rw [(by rfl : ψ = (fun x ↦ ψ x))]
    simp_rw [Chebyshev.psi_eq_sum_Icc]
    apply IsEquivalent.trans (v := fun x ↦ (⌊x⌋₊:ℝ))
    · rw [isEquivalent_iff_tendsto_one]
      · change Tendsto (fun x : ℝ => (∑ n ∈ Icc 0 ⌊x⌋₊, Λ n) / (⌊x⌋₊ : ℝ))
          atTop (nhds 1)
        simpa [Function.comp_def, Finset.Iic_eq_Icc] using
          Tendsto.comp WeakPNT' tendsto_nat_floor_atTop
      rw [eventually_iff]
      simp only [ne_eq, cast_eq_zero, floor_eq_zero, not_lt, mem_atTop_sets,
        Set.mem_ofPred_eq]
      use 1
      simp only [imp_self, implies_true]
    apply IsLittleO.isEquivalent
    rw [← isLittleO_neg_left]
    apply IsLittleO.of_bound
    intro ε hε
    simp only [Pi.sub_apply, neg_sub, norm_eq_abs, eventually_atTop]
    use ε⁻¹
    intro b hb
    have hb' : 0 ≤ b := le_of_lt (lt_of_lt_of_le (inv_pos_of_pos hε) hb)
    rw [abs_of_nonneg, abs_of_nonneg hb']
    · apply LE.le.trans _ ((inv_le_iff_one_le_mul₀' hε).mp hb)
      linarith [Nat.lt_floor_add_one b]
    rw [sub_nonneg]
    exact floor_le hb'

/-- `√x · log x = o(x)` as `x → ∞`. -/
lemma isLittleO_sqrt_mul_log : (fun x : ℝ ↦ x.sqrt * x.log) =o[atTop] _root_.id := by
  have : (fun x : ℝ ↦ x.sqrt * x.log) =o[atTop] fun x ↦ x := by
    refine (isLittleO_mul_iff_isLittleO_div ?_).mpr ?_
    · filter_upwards [eventually_gt_atTop 0] with x hx; exact (sqrt_ne_zero hx.le).mpr hx.ne'
    · convert isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) using 2
      · rfl
      · rfl
      · rw [← sqrt_eq_rpow, div_sqrt, sqrt_eq_rpow]
  exact this

theorem chebyshev_asymptotic : θ ~[atTop] id := by
  refine WeakPNT''.add_isLittleO'' (IsBigO.trans_isLittleO (g := fun x ↦ 2 * x.sqrt * x.log) ?_ ?_)
  · rw [isBigO_iff']; refine ⟨1, one_pos, ?_⟩
    simp only [one_mul, eventually_atTop]
    exact ⟨2, fun x hx ↦ by
      rw [Pi.sub_apply, norm_eq_abs, norm_eq_abs, abs_of_nonneg (by bound : 0 ≤ 2 * √x * log x)]
      exact (abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x))).symm ▸
        Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith : 1 ≤ x)⟩
  · convert isLittleO_sqrt_mul_log.const_mul_left 2 using 1
    · rfl
    · rfl
    · ext x
      ring
    · ext x
      rfl

theorem chebyshev_asymptotic' :
    ∃ (f : ℝ → ℝ),
      (∀ ε > (0 : ℝ), (f =o[atTop] fun t ↦ ε * t)) ∧
      (∀ (x : ℝ), 2 ≤ x → IntegrableOn f (Set.Icc 2 x)) ∧
      ∀ (x : ℝ), θ x = x + f x := by
  have H := chebyshev_asymptotic
  rw [IsEquivalent, isLittleO_iff] at H
  let f := (fun x ↦ θ x - x)
  have integrable (x : ℝ) (hx : 2 ≤ x) : IntegrableOn f (Set.Icc 2 x) := by
    rw [IntegrableOn]
    refine Integrable.sub ?_ (ContinuousOn.integrableOn_Icc (continuousOn_id' _))
    refine Chebyshev.integrableOn_theta_div_id_mul_log_sq x |>.mul_continuousOn (g' := fun t => t * log t ^ 2)
      (ContinuousOn.mul (continuousOn_id' _) (ContinuousOn.pow (continuousOn_log |>.mono <| by
        rintro t ⟨ht1, _⟩
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        linarith) 2)) isCompact_Icc |>.congr_fun_ae ?_
    simp only [measurableSet_Icc, ae_restrict_eq, EventuallyEq, eventually_inf_principal]
    refine .of_forall fun t ⟨ht1, _⟩ => ?_
    rw [div_mul_cancel₀]
    simpa only [ne_eq, _root_.mul_eq_zero, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff,
      log_eq_zero, _root_.or_self_left, not_or] using ⟨by linarith, by linarith, by linarith⟩
  refine ⟨f, fun ε hε ↦ ?_, integrable, ?_⟩
  · rw [isLittleO_iff]
    intro c hc
    specialize @H (c * ε) (mul_pos hc hε)
    simp only [Pi.sub_apply, norm_eq_abs, mul_assoc, eventually_atTop, norm_mul,
      abs_of_pos hε, f] at H ⊢
    exact H
  refine fun r => by simp [f]

theorem chebyshev_asymptotic'' :
    ∃ (f : ℝ → ℝ),
      (∀ ε > (0 : ℝ), (f =o[atTop] fun _ ↦ ε)) ∧
      (∀ (x : ℝ), 2 ≤ x → IntegrableOn f (Set.Icc 2 x)) ∧
      ∀ x > (0 : ℝ), θ x = x + x * (f x) := by
  obtain ⟨f, hf1, inte, hf2⟩ := chebyshev_asymptotic'
  refine ⟨fun t => f t / t, fun ε hε ↦ ?_, ?_, ?_⟩
  · simp only [isLittleO_iff, norm_eq_abs, norm_mul, eventually_atTop,
      norm_div] at hf1 ⊢
    intro r hr
    replace hf1 := hf1 ε hε
    obtain ⟨N, hN⟩ := hf1 hr
    use |N| + 1
    intro x hx
    have hx' : |N| + 1 ≤ |x| := by rwa [abs_of_nonneg (a := x) (le_trans (by positivity) hx)]
    rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hx'), mul_assoc]
    exact hN x (le_trans (le_trans (le_abs_self N) (by linarith)) hx)

  · intro x hx
    refine inte x hx |>.mul_continuousOn (g' := fun t : ℝ => t⁻¹)
      (continuousOn_inv₀ |>.mono <| by
        rintro t ⟨ht1, _⟩
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        linarith) isCompact_Icc |>.congr_fun_ae <| .of_forall <| by simp [div_eq_mul_inv]
  intro x hx
  rw [hf2, mul_div_cancel₀]
  linarith

-- one could also consider adding a version with p < x instead of p \leq x

lemma continuousOn_log0 :
    ContinuousOn (fun x ↦ -1 / (x * log x ^ 2)) {0, 1, -1}ᶜ := by
  refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  fun_prop (disch := simp_all)

lemma continuousOn_log1 : ContinuousOn (fun x ↦ (log x ^ 2)⁻¹ * x⁻¹) {0, 1, -1}ᶜ := by
  refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  fun_prop (disch := simp_all)

lemma integral_log_inv (a b : ℝ) (ha : 2 ≤ a) (hb : a ≤ b) :
    ∫ t in a..b, (log t)⁻¹ =
    ((log b)⁻¹ * b) - ((log a)⁻¹ * a) +
      ∫ t in a..b, ((log t)^2)⁻¹ := by
  rw [le_iff_lt_or_eq] at hb
  rcases hb with hb | rfl; swap
  · simp only [intervalIntegral.integral_same, sub_self, add_zero]
  · have := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun x => (log x)⁻¹)
      (u' := fun x => -1 / (x * (log x)^2))
      (v := fun x => x)
      (v' := fun _ => 1) (a := a) (b := b)
      (fun x hx => by
        rw [Set.uIcc_eq_union, Set.Icc_eq_empty (lt_iff_not_ge |>.1 hb), Set.union_empty] at hx
        obtain ⟨hx1, _⟩ := hx
        rw [show (-1 / (x * log x ^ 2)) = (-1 / log x ^ 2) * (x⁻¹) by
          rw [mul_comm x]; field_simp]
        apply HasDerivAt.comp
          (h := fun t => log t) (h₂ := (fun t : ℝ => t)⁻¹) (x := x)
        · exact HasDerivAt.inv (c := fun t : ℝ => t) (c' := 1) (x := log x)
            (hasDerivAt_id' (log x))
            (by simp only [ne_eq, log_eq_zero, not_or]; refine ⟨?_, ?_, ?_⟩ <;> linarith)
        · apply hasDerivAt_log; linarith)
      (fun x _ => hasDerivAt_id' x)
      (by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le (le_of_lt hb)]
        apply ContinuousOn.integrableOn_Icc
        refine continuousOn_log0.mono fun x hx ↦ ?_
        simp only [Set.mem_Icc, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
          not_or] at hx ⊢
        refine ⟨?_, ?_, ?_⟩ <;> linarith)
      (by
        constructor <;>
        apply MeasureTheory.integrable_const)
    simp only [mul_one] at this
    rw [this]
    simp_rw [neg_div, neg_mul]
    rw [sub_eq_add_neg]
    congr 1
    rw [intervalIntegral.integral_of_le (le_of_lt hb),
      intervalIntegral.integral_of_le (le_of_lt hb),
      ← MeasureTheory.integral_neg]
    simp_rw [neg_neg]
    refine integral_congr_ae ?_
    · rw [ae_restrict_eq, eventuallyEq_inf_principal_iff]
      · refine .of_forall fun x hx => ?_
        simp only [Set.mem_Ioc, one_div, mul_inv_rev, mul_assoc] at hx ⊢
        rw [inv_mul_cancel₀, mul_one]
        linarith
      exact measurableSet_Ioc

lemma integral_log_inv' (a b : ℝ) (ha : 2 ≤ a) (hb : a ≤ b) :
    ∫ t in Set.Icc a b, (log t)⁻¹ =
    ((log b)⁻¹ * b) - ((log a)⁻¹ * a) +
      ∫ t in Set.Icc a b, ((log t)^2)⁻¹ := by
  have := integral_log_inv a b ha hb
  simp only [intervalIntegral.intervalIntegral_eq_integral_uIoc, if_pos hb, Set.uIoc_of_le hb,
    smul_eq_mul, one_mul] at this
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]
  rw [this]

lemma integral_log_inv'' (a b : ℝ) (ha : 2 ≤ a) (hb : a ≤ b) :
    (log a)⁻¹ * a + ∫ t in Set.Icc a b, (log t)⁻¹ =
    ((log b)⁻¹ * b) + ∫ t in Set.Icc a b, ((log t)^2)⁻¹ := by
  rw [integral_log_inv' a b ha hb]
  group

lemma integral_log_inv_pos (x : ℝ) (hx : 2 < x) :
    0 < ∫ t in Set.Icc 2 x, (log t)⁻¹ := by
  classical
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae]
  · simp only [Function.support_inv, measurableSet_Icc, Measure.restrict_apply']
    rw [show Function.support log ∩ Set.Icc 2 x = Set.Icc 2 x by
      rw [Set.inter_eq_right]
      intro t ht
      simp only [Set.mem_Icc, Function.mem_support, ne_eq, log_eq_zero, not_or] at ht ⊢
      exact ⟨by linarith, by linarith, by linarith⟩]
    simpa
  · simp only [measurableSet_Icc, ae_restrict_eq, EventuallyLE, eventually_inf_principal]
    refine .of_forall fun t (ht : _ ∧ _) => ?_
    simpa only [Pi.zero_apply, inv_nonneg] using log_nonneg (by linarith)
  · apply ContinuousOn.integrableOn_Icc
    apply ContinuousOn.inv₀
    · exact (continuousOn_log).mono <| by aesop

    · rintro t ⟨ht, -⟩
      simp only [ne_eq, log_eq_zero, not_or]
      exact ⟨by linarith, by linarith, by linarith⟩

lemma integral_log_inv_ne_zero (x : ℝ) (hx : 2 < x) :
    ∫ t in Set.Icc 2 x, (log t)⁻¹ ≠ 0 := by
  have := integral_log_inv_pos x hx
  linarith

lemma pi_asymp_aux (x : ℝ) (hx : 2 ≤ x) : Nat.primeCounting ⌊x⌋₊ =
    (log x)⁻¹ * θ x + ∫ t in Set.Icc 2 x, θ t * (t * log t ^ 2)⁻¹ := by
  rw [th43_b _ hx]
  simp_rw [div_eq_mul_inv, Chebyshev.theta_eq_sum_Icc]
  ring_nf!

theorem pi_asymp'' :
    (fun x => ((Nat.primeCounting ⌊x⌋₊ : ℝ) / ∫ t in Set.Icc 2 x, 1 / log t) - (1 : ℝ)) =o[atTop]
      fun _ => (1 : ℝ) := by
  obtain ⟨f, hf, f_int, hf'⟩ := chebyshev_asymptotic''
  have eq1 : ∀ᶠ (x : ℝ) in atTop,
      ⌊x⌋₊.primeCounting =
      (log x)⁻¹ * (x + x * f x) +
      (∫ t in Set.Icc 2 x,
        (t + t * f t) * (t * log t ^ 2)⁻¹) := by
    filter_upwards [eventually_ge_atTop 2] with x hx
    rw [pi_asymp_aux x hx, hf' x (by linarith)]
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    rw [hf' t (by grind)]

  replace eq1 :
    ∀ᶠ (x : ℝ) in atTop,
      ⌊x⌋₊.primeCounting =
      (log x)⁻¹ * (x + x * f x) +
      ((∫ t in Set.Icc 2 x, (log t ^ 2)⁻¹) +
        (∫ t in Set.Icc 2 x, (f t) * (log t ^ 2)⁻¹)) := by
    filter_upwards [eq1, eventually_ge_atTop 2] with x eq1 hx
    rw [eq1]
    congr
    simp_rw [mul_inv_rev, add_mul]
    rw [MeasureTheory.integral_add]
    · congr 1
      all_goals
        apply setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
        field [show t ≠ 0 by grind]
    · apply IntegrableOn.mul_continuousOn
        (hg := ContinuousOn.integrableOn_Icc <| continuousOn_id' _)
        (hK := isCompact_Icc)
      apply continuousOn_log1.mono ?_
      intro y h
      simp only [Set.mem_Icc, Set.mem_compl_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] at h ⊢
      exact ⟨by linarith, by linarith, by linarith⟩
    · rw [show (fun t ↦ t * f t * ((log t ^ 2)⁻¹ * t⁻¹)) =
        fun t ↦ f t * (t * (log t ^ 2)⁻¹ * t⁻¹) by ext; ring]
      apply IntegrableOn.mul_continuousOn (hK := isCompact_Icc)
      · apply f_int x (by linarith)
      · simp_rw [mul_assoc]
        refine ContinuousOn.mul (continuousOn_id' (Set.Icc 2 x)) ?_
        apply continuousOn_log1.mono ?_
        intro y h
        simp only [Set.mem_Icc, Set.mem_compl_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff, not_or] at h ⊢
        exact ⟨by linarith, by linarith, by linarith⟩

  simp_rw [mul_add] at eq1
  simp_rw [show ∀ (x : ℝ),
    (log x)⁻¹ * x + (log x)⁻¹ * (x * f x) +
    ((∫ (t : ℝ) in Set.Icc 2 x, (log t ^ 2)⁻¹) +
      ∫ (t : ℝ) in Set.Icc 2 x, f t * (log t ^ 2)⁻¹) =
    ((log x)⁻¹ * x + (∫ (t : ℝ) in Set.Icc 2 x, (log t ^ 2)⁻¹)) +
    ((log x)⁻¹ * (x * f x) +
      ∫ (t : ℝ) in Set.Icc 2 x, f t * (log t ^ 2)⁻¹)
    by intros; ring] at eq1

  replace eq1 :
    ∃ (C : ℝ), ∀ᶠ (x : ℝ) in atTop,
      ⌊x⌋₊.primeCounting =
      (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) +
      ((log x)⁻¹ * (x * f x) +
        ∫ (t : ℝ) in Set.Icc 2 x, f t * (log t ^ 2)⁻¹) +
      C := by
    use ((log 2)⁻¹ * 2)
    filter_upwards [eq1, eventually_ge_atTop 2] with x eq1 hx
    rw [eq1, ← integral_log_inv'' _ _ (by rfl) hx]
    ring
  replace eq1 :
    ∃ (C : ℝ), ∀ᶠ (x : ℝ) in atTop,
      (⌊x⌋₊.primeCounting / ∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) - 1 =
      ((log x)⁻¹ * (x * f x) / (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) +
        (∫ (t : ℝ) in Set.Icc 2 x, f t * (log t ^ 2)⁻¹) /
          (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹)) +
      C / (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) := by
    obtain ⟨C, hC⟩ := eq1
    use C
    filter_upwards [hC, eventually_gt_atTop 2] with x hC hx
    rw [hC]
    field [integral_log_inv_ne_zero]
  simp_rw [isLittleO_iff] at hf
  choose C hC using eq1
  simp_rw [← one_div] at hC
  apply isLittleO_congr hC (by rfl) |>.mpr
  have ineq1 (ε : ℝ) (hε : 0 < ε) (c : ℝ) (hc : 0 < c) : ∀ᶠ(x : ℝ) in atTop,
    (log x)⁻¹ * x * |f x| ≤ c * ε * ((log x)⁻¹ * x) := by
    filter_upwards [eventually_ge_atTop 2, hf ε hε hc] with x hx hM
    simp only [norm_eq_abs] at hM
    rw [abs_of_pos hε] at hM
    rw [mul_comm (c * ε)]
    gcongr
    bound
  have int_flog {a b : ℝ} (ha: 2 ≤ a) (hb : 2 ≤ b) :
      IntegrableOn (fun t ↦ |f t| * (log t ^ 2)⁻¹) (Set.Icc a b) volume := by
    apply IntegrableOn.mul_continuousOn
    · apply Integrable.abs <| f_int b hb |>.mono (Set.Icc_subset_Icc_left ha) (by rfl)
    · refine ContinuousOn.inv₀ (ContinuousOn.pow (continuousOn_log |>.mono ?_) 2) ?_
      · simp
        grind
      · intro t ht
        simp only [Set.mem_Icc, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          pow_eq_zero_iff, log_eq_zero, not_or] at ht ⊢
        exact ⟨by linarith, by linarith, by linarith⟩
    · exact isCompact_Icc
  have int_inv_log_sq {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
      IntegrableOn (fun t ↦ (log t ^ 2)⁻¹) (Set.Icc a b) volume := by
    refine ContinuousOn.integrableOn_Icc <|
      ContinuousOn.inv₀ (ContinuousOn.pow (continuousOn_log |>.mono ?_) 2) ?_
    · grind
    · intro t ht
      simp only [Set.mem_Icc, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        pow_eq_zero_iff, log_eq_zero, not_or] at ht ⊢
      exact ⟨by linarith, by linarith, by linarith⟩
  simp_rw [eventually_atTop] at hf
  choose M hM using hf
  have ineq2 (ε : ℝ) (hε : 0 < ε) (c : ℝ) (hc : 0 < c)  :
    ∃ (D : ℝ),
      ∀ᶠ (x : ℝ) in atTop,
      |∫ (t : ℝ) in Set.Icc 2 x, f t * (log t ^ 2)⁻¹| ≤
      c * ε * ((∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) - (log x)⁻¹ * x) + D := by
    use (((∫ (t : ℝ) in Set.Icc 2 (max 2 (M ε hε hc)), |f t| * (log t ^ 2)⁻¹) -
              c * ε * ∫ (t : ℝ) in Set.Icc 2 (max 2 (M ε hε hc)), (log t ^ 2)⁻¹) +
            c * ε * ((log 2)⁻¹ * 2))
    filter_upwards [eventually_gt_atTop (max 2 (M ε hε hc))] with x hx
    calc _
      _ ≤ ∫ (t : ℝ) in Set.Icc 2 x, |f t * (log t ^ 2)⁻¹| :=
        norm_integral_le_integral_norm fun a ↦ f a * (log a ^ 2)⁻¹
      _ = ∫ (t : ℝ) in Set.Icc 2 x, |f t| * (log t ^ 2)⁻¹ := by
        apply setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
        rw [abs_mul, abs_of_nonneg (a := (log t ^ 2)⁻¹)]
        norm_num
        apply pow_nonneg
        exact log_nonneg <| by grind
      _ = (∫ (t : ℝ) in Set.Icc 2 (max 2 (M ε hε hc)),
          |f t| * (log t ^ 2)⁻¹) +
          (∫ (t : ℝ) in Set.Icc (max 2 (M ε hε hc)) x,
          |f t| * (log t ^ 2)⁻¹) := by
        rw [← setIntegral_union₀, Set.Icc_union_Icc_eq_Icc (le_max_left ..) hx.le]
        · rw [AEDisjoint, Set.Icc_inter_Icc_eq_singleton (le_max_left ..) hx.le, volume_singleton]
        · simp only [measurableSet_Icc, MeasurableSet.nullMeasurableSet]
        · apply int_flog (by rfl) (le_max_left ..)
        · apply int_flog (le_max_left ..) (le_trans (le_max_left ..) hx.le)
      _ ≤ (∫ (t : ℝ) in Set.Icc 2 (max 2 (M ε hε hc)),
          |f t| * (log t ^ 2)⁻¹) +
          (∫ (t : ℝ) in Set.Icc (max 2 (M ε hε hc)) x,
          (c * ε) * (log t ^ 2)⁻¹) := by
          gcongr 1
          apply setIntegral_mono_on
          · apply int_flog (le_max_left ..) (le_trans (le_max_left ..) hx.le)
          · rw [IntegrableOn, integrable_const_mul_iff]
            · apply int_inv_log_sq (le_max_left ..) (le_trans (le_max_left ..) hx.le)
            · simp only [isUnit_iff_ne_zero, ne_eq, _root_.mul_eq_zero, not_or]
              exact ⟨by linarith, by linarith⟩
          · exact measurableSet_Icc
          · intro t ht
            simp only [Set.mem_Icc, sup_le_iff] at ht
            apply mul_le_mul_of_nonneg_right
            · refine hM ε hε hc t ht.1.2 |>.trans ?_
              simp only [norm_eq_abs, abs_of_pos hε, le_refl]
            · norm_num
              refine pow_nonneg (log_nonneg <| by linarith) 2
      _ = (∫ (t : ℝ) in Set.Icc 2 (max 2 (M ε hε hc)),
          |f t| * (log t ^ 2)⁻¹) +
          ((c * ε) * ∫ (t : ℝ) in Set.Icc (max 2 (M ε hε hc)) x, (log t ^ 2)⁻¹) := by
          congr 1
          exact integral_const_mul (c * ε) _
      _ = (∫ (t : ℝ) in Set.Icc 2 (max 2 (M ε hε hc)),
          |f t| * (log t ^ 2)⁻¹) +
          ((c * ε) *
            ((∫ (t : ℝ) in Set.Icc (max 2 (M ε hε hc)) x, (log t ^ 2)⁻¹) +
            ((∫ (t : ℝ) in Set.Icc 2 (max 2 (M ε hε hc)), (log t ^ 2)⁻¹)) -
            ((∫ (t : ℝ) in Set.Icc 2 (max 2 (M ε hε hc)), (log t ^ 2)⁻¹)))) := by
        ring
      _ = (∫ (t : ℝ) in Set.Icc 2 (max 2 (M ε hε hc)),
          |f t| * (log t ^ 2)⁻¹) +
          ((c * ε) *
            ((∫ (t : ℝ) in Set.Icc 2 x, (log t ^ 2)⁻¹) -
              ((∫ (t : ℝ) in Set.Icc 2 (max 2 (M ε hε hc)), (log t ^ 2)⁻¹)))) := by
          congr 3
          rw [add_comm, ← setIntegral_union₀, Set.Icc_union_Icc_eq_Icc (le_max_left ..) hx.le]
          · rw [AEDisjoint, Set.Icc_inter_Icc_eq_singleton (le_max_left ..) hx.le,
              volume_singleton]
          · simp only [measurableSet_Icc, MeasurableSet.nullMeasurableSet]
          · apply int_inv_log_sq (by rfl) (le_max_left ..)
          · apply int_inv_log_sq (le_max_left ..) (le_trans (le_max_left ..) hx.le)
      _ = ((c * ε) * (∫ (t : ℝ) in Set.Icc 2 x, (log t ^ 2)⁻¹)) +
        ((∫ (t : ℝ) in Set.Icc 2 (max 2 (M ε hε hc)),
        |f t| * (log t ^ 2)⁻¹) -
        (c * ε) * (∫ (t : ℝ) in Set.Icc 2 (max 2 (M ε hε hc)), (log t ^ 2)⁻¹)) := by
        ring
      _ = ((c * ε) * ((∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) +
            ((log 2)⁻¹ * 2) - ((log x)⁻¹ * x))) +
        ((∫ (t : ℝ) in Set.Icc 2 (max 2 (M ε hε hc)),
        |f t| * (log t ^ 2)⁻¹) -
        (c * ε) * (∫ (t : ℝ) in Set.Icc 2 (max 2 (M ε hε hc)), (log t ^ 2)⁻¹)) := by
        congr 2
        rw [integral_log_inv' _ _ (by rfl)]
        · ring
        · simp only [max_lt_iff] at hx
          linarith
      _ = _ := by ring
  choose D hD using ineq2

  have ineq4 (const : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x in atTop, |const / (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹)| ≤ 1/2 * ε := by
    obtain rfl|hconst := eq_or_ne const 0
    · filter_upwards with x
      simp[hε.le]
    have ineq (x : ℝ) (hx : 2 < x) :=
      calc (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹)
        _ ≥ (∫ (_ : ℝ) in Set.Icc 2 x, (log x)⁻¹) := by
          apply setIntegral_mono_on (integrable_const _)
          · refine ContinuousOn.integrableOn_Icc <|
              ContinuousOn.inv₀ (continuousOn_log |>.mono ?_) ?_
            · simp only [Set.subset_compl_singleton_iff, Set.mem_Icc, not_and, not_le,
              isEmpty_Prop, ofNat_pos, IsEmpty.forall_iff]
            · intro t ht
              simp only [Set.mem_Icc, ne_eq, log_eq_zero, not_or] at ht ⊢
              exact ⟨by linarith, by linarith, by linarith⟩
          · exact measurableSet_Icc
          · intro t ⟨ht1, ht2⟩
            gcongr
            bound
        _ = (x - 2) * (log x)⁻¹ := by
          rw [MeasureTheory.integral_const]
          simp only [MeasurableSet.univ, Measure.restrict_apply, Set.univ_inter, volume_Icc,
            smul_eq_mul, mul_eq_mul_right_iff, ENNReal.toReal_ofReal_eq_iff, sub_nonneg,
            inv_eq_zero, log_eq_zero, Measure.real]
          refine Or.inl (le_of_lt hx)

    simp_rw [abs_div]
    have ineq (x : ℝ) (hx : 2 < x) :
        |const| / |∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹| ≤
        |const| / ((x - 2) * (log x)⁻¹) := by
      apply div_le_div₀ (abs_nonneg _) (by rfl)
      · apply mul_pos
        · linarith
        · norm_num
          rw [Real.log_pos_iff]
          · linarith
          · linarith
      · rw [abs_of_pos (integral_log_inv_pos _ hx)]
        exact ineq x hx
    have ineq (x : ℝ) (hx : 2 < x) :
        |const| / |∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹| ≤
        |const| * (log x / ((x - 2))) := by
      refine ineq x hx |>.trans <| le_of_eq ?_
      field_simp
    have lim := Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 1 (by norm_num)
    simp only [pow_one, one_mul, ← sub_eq_add_neg] at lim
    rw [tendsto_atTop_nhds] at lim
    specialize lim (Metric.ball 0 ((1/2) * ε / |const| : ℝ)) (by
      simp only [Metric.mem_ball, _root_.dist_self]
      apply _root_.div_pos
      · linarith
      · simpa only [abs_pos, ne_eq]) Metric.isOpen_ball
    obtain ⟨M, hM⟩ := lim
    rw [eventually_atTop]
    refine ⟨max 3 M, ?_⟩
    intro x hx
    simp only [Metric.mem_ball, _root_.dist_zero_right, max_le_iff, norm_eq_abs] at hM hx
    refine ineq x (by linarith) |>.trans ?_
    specialize hM x hx.2
    rw [abs_of_nonneg (by
      apply div_nonneg
      · refine log_nonneg (by linarith)
      · linarith)] at hM
    have ineq' : |const| * (log x / (x - 2)) < |const| * ((1/2) * ε / |const|) := by
      rw [mul_lt_mul_iff_right₀]
      · exact hM
      · simpa only [abs_pos, ne_eq]
    rw [mul_div_cancel₀] at ineq'
    · refine le_of_lt ineq'
    · simpa only [ne_eq, abs_eq_zero]
  rw [isLittleO_iff]
  intro ε hε
  specialize ineq4 (|D ε hε (1/2) (by linarith)| + |C|) ε hε
  simp only [one_div, norm_eq_abs, norm_one, mul_one]
  filter_upwards [eventually_gt_atTop 2, ineq4, ineq1 ε hε (1 / 2) (by norm_num),
      hD ε hε (1 / 2) (by norm_num)] with x hx hB ineq1 hD
  have := integral_log_inv_pos x (by linarith) |>.le
  calc _
    _ ≤ |((log x)⁻¹ * (x * f x) / ∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹)| +
        |(∫ (t : ℝ) in Set.Icc 2 x, f t * (log t ^ 2)⁻¹) /
          ∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹| +
        |C / ∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹| := by
      apply abs_add_three
    _ = |(log x)⁻¹ * (x * f x)| / |∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹| +
        |(∫ (t : ℝ) in Set.Icc 2 x, f t * (log t ^ 2)⁻¹)| /
          |∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹| +
        |C| / |∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹| := by
      rw [abs_div, abs_div, abs_div]
    _ = |(log x)⁻¹ * (x * f x)| / (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) +
        |(∫ (t : ℝ) in Set.Icc 2 x, f t * (log t ^ 2)⁻¹)| /
          (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) +
        |C| / (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) := by
        repeat rw [abs_of_pos <| integral_log_inv_pos _ (by linarith)]
    _ = ((log x)⁻¹ * x * |f x|) / (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) +
        |(∫ (t : ℝ) in Set.Icc 2 x, f t * (log t ^ 2)⁻¹)| /
          (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) +
        |C| / (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) := by
        congr
        rw [abs_mul, abs_mul, abs_of_nonneg (by bound), abs_of_nonneg (by linarith), mul_assoc]
    _ ≤ ((1/2) * ε * ((log x)⁻¹ * x)) / (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) +
        ((1/2) * ε * ((∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) - (log x)⁻¹ * x) +
          D ε hε (1/2) (by linarith)) / (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) +
        |C| / (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) := by
        gcongr
    _ = ((1/2) * ε * (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹)) /
          (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) +
        (D ε hε (1/2) (by linarith) + |C|) / (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) := by
      ring
    _ = (1/2) * ε + (D ε hε (1/2) (by linarith) + |C|) /
        (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) := by
      congr 1
      rw [mul_div_assoc, div_self, mul_one]
      apply integral_log_inv_ne_zero
      linarith
    _ ≤ (1/2) * ε + (|D ε hε (1/2) (by linarith)| + |C|) /
        (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) := by
      gcongr
      apply le_abs_self
    _ ≤ (1/2) * ε + (1/2) * ε := by
      rw [abs_div, abs_of_nonneg, abs_of_pos (a := ∫ _ in _, _)] at hB
      · gcongr
      · apply integral_log_inv_pos; linarith
      · positivity
    _ = ε := by
      field

theorem pi_asymp :
    ∃ c : ℝ → ℝ, c =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
      ∀ᶠ (x : ℝ) in atTop,
        Nat.primeCounting ⌊x⌋₊ = (1 + c x) * ∫ t in (2 : ℝ)..x, 1 / (log t) := by
  refine ⟨_, pi_asymp'', ?_⟩
  filter_upwards [eventually_ge_atTop 3] with x hx
  rw [intervalIntegral.integral_of_le (by linarith),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  field [(integral_log_inv_pos x (by linarith)).ne']

lemma inv_div_log_asy : ∃ c, ∀ᶠ (x : ℝ) in atTop,
    ∫ (t : ℝ) in Set.Icc 2 x, 1 / log t ^ 2 ≤ c * (x / log x ^ 2) := by
  have := Chebyshev.integral_one_div_log_sq_isBigO
  rw [isBigO_iff] at this
  obtain ⟨c, hc⟩ := this
  use c
  filter_upwards [hc, eventually_ge_atTop 2] with x hc hx
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx]
  apply le_trans (by apply le_norm_self)
  nth_rewrite 2 [norm_of_nonneg (by positivity)] at hc
  exact hc

lemma integral_log_inv_pialt (x : ℝ) (hx : 4 ≤ x) : ∫ (t : ℝ) in Set.Icc 2 x, 1 / log t =
    x / log x - 2 / log 2 + ∫ (t : ℝ) in Set.Icc 2 x, 1 / (log t) ^ 2 := by
  have := integral_log_inv 2 x (by norm_num) (by linarith)
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [hx]),
    MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [hx]),
    ← mul_one_div, one_div, ← mul_one_div, one_div]
  simp only [one_div, this, mul_comm]

lemma integral_div_log_asymptotic : ∃ c : ℝ → ℝ, c =o[atTop] (fun _ ↦ (1:ℝ)) ∧
    ∀ᶠ (x : ℝ) in atTop, ∫ t in Set.Icc 2 x, 1 / (log t) = (1 + c x) * x / (log x) := by
  obtain ⟨c, hc⟩ := inv_div_log_asy
  use fun x => ((∫ (t : ℝ) in Set.Icc 2 x, 1 / log t ^ 2) - 2 / log 2) * log x / x
  constructor
  · simp_rw [mul_div_assoc, mul_comm]
    apply isLittleO_mul_iff_isLittleO_div _|>.mpr
    · simp_rw [one_div_div]
      apply IsLittleO.sub
      · apply IsBigO.trans_isLittleO (g := (fun x ↦ x / log x ^ 2))
        · rw [isBigO_iff]
          use c
          filter_upwards [eventually_ge_atTop 2, hc] with x hx hc
          simp only [norm_eq_abs]
          rwa [abs_of_nonneg, abs_of_nonneg]
          · bound
          · apply setIntegral_nonneg measurableSet_Icc fun t ht ↦ (by bound)
        apply isLittleO_of_tendsto
        · simp
        apply tendsto_log_atTop.inv_tendsto_atTop.congr'
        filter_upwards [eventually_ne_atTop 0] with x hx
        simp only [Pi.inv_apply]
        field
      apply isLittleO_mul_iff_isLittleO_div _|>.mp
      · conv => arg 2; ext; rw [mul_comm]
        apply IsLittleO.const_mul_left isLittleO_log_id_atTop
      · filter_upwards [eventually_ge_atTop 2] with x hx
        simp; grind
    filter_upwards [eventually_ge_atTop 2] with x hx
    simp
    grind
  · filter_upwards [eventually_ge_atTop 4] with x hx
    rw [integral_log_inv_pialt x hx]
    field [show log x ≠ 0 by simp; grind]

theorem pi_alt : ∃ c : ℝ → ℝ, c =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
    ∀ x : ℝ, Nat.primeCounting ⌊x⌋₊ = (1 + c x) * x / log x := by
  obtain ⟨f, hf, h⟩ := pi_asymp
  obtain ⟨f', hf', h'⟩ := integral_div_log_asymptotic
  use (fun x => (log x / x) * ⌊x⌋₊.primeCounting - 1)
  constructor
  · apply IsLittleO.congr' (f₁ := (fun x ↦ f x + f x * f' x + f' x)) _ _ (by rfl)
    · apply IsLittleO.add _ hf'
      apply IsLittleO.add hf
      simpa [Pi.mul_apply, one_mul] using hf.mul hf'
    · filter_upwards [eventually_ge_atTop 2, h, h'] with x hx h h'
      rw [h, intervalIntegral.integral_of_le hx, ← integral_Icc_eq_integral_Ioc, h']
      have : log x ≠ 0 := by simp; grind
      field
  · intro x
    obtain rfl|hx := eq_or_ne x 0
    · simp
    obtain rfl|hx := eq_or_ne x 1
    · simp
    obtain rfl|hx := eq_or_ne x (-1 : ℝ)
    · simp
      norm_num
    have : log x ≠ 0 := by simp_all
    field

theorem pi_alt' :
    (fun (x : ℝ) ↦ (primeCounting ⌊x⌋₊ : ℝ)) ~[atTop] (fun x ↦ x / log x) := by
  obtain ⟨f, ⟨hf1, hf2⟩⟩ := pi_alt
  simp_rw [hf2, IsEquivalent]
  have : ((fun x ↦ (1 + f x) * x / log x) - fun x ↦ x / log x) =
      (fun x ↦ f x * x / log x) := by
    ext
    simp
    ring
  rw [this]
  simpa [Pi.mul_apply, one_mul, div_eq_mul_inv, mul_assoc] using
    hf1.mul_isBigO (f₂ := (fun x ↦ x / log x)) (g₂ := (fun x ↦ x /log x))
      (isBigO_refl ..)

noncomputable def R (x : ℝ) : ℝ := Psi x - x

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/LowerCount.lean` -/

section
/-!
# Erdős 888: cardinality of the lower-bound construction

We count a canonical subfamily of the squarefree semiprimes.  Put
`y = sqrt (sqrt n)`.  For every prime `p ≤ y`, use the primes
`y < q ≤ n / p`.  The products `p*q` are distinct and belong to
`lowerBoundSet n`.  The prime number theorem supplies uniformly

`#{q : y < q ≤ n/p} ≫ n / (p log n) - y`.

Summing over `p` and using the reciprocal-prime Mertens estimate already
proved in `ErdosProblems.Erdos469` gives the required
`n * log(log n) / log n` lower bound.  All constants below are deliberately
very conservative.
-/

open Filter Finset Asymptotics
/-- The prime-counting function is bounded by its endpoint. -/
lemma primeCounting_le_self (x : ℕ) : Nat.primeCounting x ≤ x := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  calc
    x.primesLE.card ≤ (Finset.Icc 1 x).card := by
      apply Finset.card_le_card
      intro p hp
      have hp' := Nat.mem_primesLE.mp hp
      exact Finset.mem_Icc.mpr ⟨hp'.2.one_le, hp'.1⟩
    _ = x := by simp

/-- The natural fourth-root cutoff used in the semiprime count. -/
def fourthRoot (n : ℕ) : ℕ := n.sqrt.sqrt

/-- Small prime factors in the counting subfamily. -/
def countSmallPrimes (n : ℕ) : Finset ℕ :=
  Erdos469.primesThrough (fourthRoot n)

/-- For a fixed small prime `p`, the permitted large prime factors. -/
def countPartnerPrimes (n p : ℕ) : Finset ℕ :=
  (Finset.Ioc (fourthRoot n) (n / p)).filter Nat.Prime

/-- Pairs whose products form the counted subfamily. -/
def countPairs (n : ℕ) : Finset ((p : ℕ) × ℕ) :=
  (countSmallPrimes n).sigma (countPartnerPrimes n)

@[simp] lemma mem_countSmallPrimes {n p : ℕ} :
    p ∈ countSmallPrimes n ↔ p.Prime ∧ p ≤ fourthRoot n := by
  simp [countSmallPrimes, Erdos469.mem_primesThrough]

@[simp] lemma mem_countPartnerPrimes {n p q : ℕ} :
    q ∈ countPartnerPrimes n p ↔
      fourthRoot n < q ∧ q ≤ n / p ∧ q.Prime := by
  simp [countPartnerPrimes, and_assoc]

/-- Ordered products of two distinct primes have unique coordinates. -/
lemma ordered_prime_product_unique {p q r s : ℕ}
    (hp : p.Prime) (_hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hrs : r < s) (hprod : p * q = r * s) :
    p = r ∧ q = s := by
  have hpdvd : p ∣ r * s := by
    rw [← hprod]
    exact dvd_mul_right p q
  rcases hp.dvd_mul.mp hpdvd with hpr | hps
  · have hpr' : p = r :=
      ((Nat.dvd_prime hr).mp hpr).resolve_left hp.ne_one
    subst r
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hp.pos hprod⟩
  · have hps' : p = s :=
      ((Nat.dvd_prime hs).mp hps).resolve_left hp.ne_one
    subst s
    have hqr : q = r := by
      apply Nat.eq_of_mul_eq_mul_right hp.pos
      simpa [mul_comm] using hprod
    subst r
    omega

/-- Multiplication is injective on the counted prime pairs. -/
lemma countPairs_product_injective (n : ℕ) :
    Set.InjOn (fun z : (p : ℕ) × ℕ => z.1 * z.2) (countPairs n : Set _) := by
  rintro ⟨p, q⟩ hpq ⟨r, s⟩ hrs heq
  simp only [countPairs, Finset.mem_coe, Finset.mem_sigma,
    mem_countSmallPrimes, mem_countPartnerPrimes] at hpq hrs
  obtain ⟨hpr, hqs⟩ := ordered_prime_product_unique
    hpq.1.1 hpq.2.2.2 hrs.1.1 hrs.2.2.2
    (hpq.1.2.trans_lt hpq.2.1) (hrs.1.2.trans_lt hrs.2.1) heq
  simp [hpr, hqs]

/-- Products in `countPairs` lie in the prime-plus-squarefree-semiprime
construction. -/
lemma countPairs_product_mem_lowerBoundSet {n : ℕ} {z : (p : ℕ) × ℕ}
    (hz : z ∈ countPairs n) : z.1 * z.2 ∈ lowerBoundSet n := by
  rcases z with ⟨p, q⟩
  simp only [countPairs, Finset.mem_sigma, mem_countSmallPrimes,
    mem_countPartnerPrimes] at hz
  have hpq : p < q := hz.1.2.trans_lt hz.2.1
  have hcop : p.Coprime q :=
    (Nat.coprime_primes hz.1.1 hz.2.2.2).mpr (ne_of_lt hpq)
  have hprod : p * q ≤ n := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hz.1.1.pos).mp hz.2.2.1
  have hsqfree : Squarefree (p * q) :=
    (Nat.squarefree_mul hcop).mpr ⟨hz.1.1.squarefree, hz.2.2.2.squarefree⟩
  have hcard : (p * q).primeFactors.card = 2 := by
    rw [hcop.primeFactors_mul, hz.1.1.primeFactors, hz.2.2.2.primeFactors]
    simp [ne_of_lt hpq]
  exact mem_lowerBoundSet.mpr
    ⟨Nat.mul_pos hz.1.1.pos hz.2.2.2.pos, hprod, hsqfree, Or.inr hcard⟩

/-- The pair count is a lower bound for the construction's cardinality. -/
lemma countPairs_card_le_lowerBoundSet_card (n : ℕ) :
    (countPairs n).card ≤ (lowerBoundSet n).card := by
  let f : (p : ℕ) × ℕ → ℕ := fun z => z.1 * z.2
  have himage : (countPairs n).image f ⊆ lowerBoundSet n := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨z, hz, rfl⟩
    exact countPairs_product_mem_lowerBoundSet hz
  calc
    (countPairs n).card = ((countPairs n).image f).card := by
      symm
      exact Finset.card_image_iff.mpr (countPairs_product_injective n)
    _ ≤ (lowerBoundSet n).card := Finset.card_le_card himage

/-- The number of primes in a natural interval is a difference of prime
counting functions. -/
lemma card_partnerPrimes (n p : ℕ)
    (hcut : fourthRoot n ≤ n / p) :
    (countPartnerPrimes n p).card =
      Nat.primeCounting (n / p) - Nat.primeCounting (fourthRoot n) := by
  let y := fourthRoot n
  let m := n / p
  have hset : countPartnerPrimes n p = m.primesLE \ y.primesLE := by
    ext q
    simp only [countPartnerPrimes, Finset.mem_filter, Finset.mem_Ioc,
      Finset.mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hyq, hqm⟩, hq⟩
      exact ⟨⟨hqm, hq⟩, fun hqy => (not_le_of_gt hyq) hqy.1⟩
    · rintro ⟨⟨hqm, hq⟩, hnot⟩
      exact ⟨⟨lt_of_not_ge fun hqy => hnot ⟨hqy, hq⟩, hqm⟩, hq⟩
  rw [hset, Finset.card_sdiff_of_subset (Nat.primesLE_mono hcut)]
  simp

/-- A floor-free lower estimate for natural-number division. -/
lemma half_real_div_le_nat_div {n p : ℕ} (hp : 0 < p) (h2p : 2 * p ≤ n) :
    (n : ℝ) / (2 * p) ≤ (n / p : ℕ) := by
  have htwo : 2 ≤ n / p := (Nat.le_div_iff_mul_le hp).mpr (by simpa using h2p)
  have hltNat : n < p * (n / p + 1) := by
    calc
      n = n % p + p * (n / p) := (Nat.mod_add_div n p).symm
      _ < p + p * (n / p) := Nat.add_lt_add_right (Nat.mod_lt n hp) _
      _ = p * (n / p + 1) := by ring
  have hlt : (n : ℝ) < (p : ℝ) * ((n / p : ℕ) + 1) := by
    exact_mod_cast hltNat
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have htwoR : (2 : ℝ) ≤ (n / p : ℕ) := by exact_mod_cast htwo
  rw [div_le_iff₀ (mul_pos (by norm_num) hpR)]
  nlinarith

/-- A convenient explicit lower half of the prime number theorem. -/
lemma eventually_primeCounting_lower :
    ∀ᶠ m : ℕ in atTop,
      (m : ℝ) / (2 * Real.log m) ≤ (Nat.primeCounting m : ℝ) := by
  obtain ⟨e, he, hpi⟩ := pi_alt
  have herr := tendsto_natCast_atTop_atTop.eventually
    (he.bound (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [herr, eventually_ge_atTop 3] with m hm hm3
  have hlog : 0 < Real.log (m : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have heLower : (1 / 2 : ℝ) ≤ 1 + e (m : ℝ) := by
    have habs : |e (m : ℝ)| ≤ (1 / 2 : ℝ) := by simpa using hm
    linarith [neg_le_abs (e (m : ℝ))]
  have hformula := hpi (m : ℝ)
  norm_num at hformula
  rw [hformula]
  rw [show (m : ℝ) / (2 * Real.log m) =
      ((1 / 2 : ℝ) * m) / Real.log m by ring]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right heLower (Nat.cast_nonneg m)) hlog.le

/-- The fourth-root cutoff tends to infinity. -/
lemma tendsto_fourthRoot_atTop : Tendsto fourthRoot atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨b ^ 4, fun n hn => ?_⟩
  have hb1 : b ^ 2 ≤ n.sqrt := by
    rw [Nat.le_sqrt]
    calc
      b ^ 2 * b ^ 2 = b ^ 4 := by ring
      _ ≤ n := hn
  exact Nat.le_sqrt.mpr (by simpa [pow_two] using hb1)

/-- The reciprocal mass of the small primes has the expected iterated-log
lower bound. -/
lemma eventually_smallPrimeMass_lower :
    ∀ᶠ n : ℕ in atTop,
      (1 / 8 : ℝ) * Real.log (Real.log (n : ℝ)) ≤
        ∑ p ∈ countSmallPrimes n, (p : ℝ)⁻¹ := by
  let C := Erdos469.reciprocalPrimeMertensConstant
  have hyTop : Tendsto fourthRoot atTop atTop := tendsto_fourthRoot_atTop
  have hsTop : Tendsto (fun n : ℕ => n.sqrt) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨b ^ 2, fun n hn => Nat.le_sqrt.mpr (by simpa [pow_two] using hn)⟩
  have hloglogTop : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hsloglogTop :
      Tendsto (fun n : ℕ => Real.log (Real.log (n.sqrt : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_iff.mpr hsTop))
  filter_upwards
      [eventually_ge_atTop 256,
       hloglogTop.eventually (eventually_ge_atTop (8 * C)),
       hloglogTop.eventually (eventually_ge_atTop (2 * Real.log 3)),
       hsloglogTop.eventually (eventually_ge_atTop (2 * Real.log 3)),
       hyTop.eventually (eventually_ge_atTop 2)]
      with n hn hC hlog3 hslog3 hy2
  let s := n.sqrt
  let y := fourthRoot n
  have hs16 : 16 ≤ s := Nat.le_sqrt.mpr (by simpa [s] using hn)
  have hy4 : 4 ≤ y := by
    exact Nat.le_sqrt.mpr (by simpa [s, y, fourthRoot] using hs16)
  have hlog_n_sqrt :
      Real.log (n : ℝ) ≤ 3 * Real.log (s : ℝ) := by
    have hspos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hsquare : n ≤ 4 * (s * s) := by
      have hlt : n < (s + 1) * (s + 1) := by
        simpa [s, pow_two] using Nat.lt_succ_sqrt n
      nlinarith
    calc
      Real.log (n : ℝ) ≤ Real.log (4 * ((s : ℝ) * s)) := by
        apply Real.log_le_log hnpos
        exact_mod_cast hsquare
      _ = Real.log 4 + 2 * Real.log (s : ℝ) := by
        rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0)
          (mul_ne_zero hspos.ne' hspos.ne'), Real.log_mul hspos.ne' hspos.ne']
        ring
      _ ≤ 3 * Real.log (s : ℝ) := by
        have : Real.log (4 : ℝ) ≤ Real.log (s : ℝ) :=
          Real.log_le_log (by norm_num) (by exact_mod_cast hs16.trans' (by omega))
        linarith
  have hhalf1 :
      (1 / 2 : ℝ) * Real.log (Real.log (n : ℝ)) ≤
        Real.log (Real.log (s : ℝ)) := by
    have hlogn : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hlogs : 0 < Real.log (s : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < s by omega))
    have h := Real.log_le_log hlogn hlog_n_sqrt
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hlogs.ne'] at h
    have hlog3' : 2 * Real.log 3 ≤ Real.log (Real.log (n : ℝ)) := by
      simpa using hlog3
    linarith
  have hlog_s_y :
      Real.log (s : ℝ) ≤ 3 * Real.log (y : ℝ) := by
    have hypos : (0 : ℝ) < y := by exact_mod_cast (show 0 < y by omega)
    have hspos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
    have hySquare : s ≤ 4 * (y * y) := by
      have hlt : s < (y + 1) * (y + 1) := by
        simpa [s, y, fourthRoot, pow_two] using Nat.lt_succ_sqrt s
      nlinarith
    calc
      Real.log (s : ℝ) ≤ Real.log (4 * ((y : ℝ) * y)) := by
        apply Real.log_le_log hspos
        exact_mod_cast hySquare
      _ = Real.log 4 + 2 * Real.log (y : ℝ) := by
        rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0)
          (mul_ne_zero hypos.ne' hypos.ne'), Real.log_mul hypos.ne' hypos.ne']
        ring
      _ ≤ 3 * Real.log (y : ℝ) := by
        have : Real.log (4 : ℝ) ≤ Real.log (y : ℝ) :=
          Real.log_le_log (by norm_num) (by exact_mod_cast hy4)
        linarith
  have hhalf2 :
      (1 / 2 : ℝ) * Real.log (Real.log (s : ℝ)) ≤
        Real.log (Real.log (y : ℝ)) := by
    have hlogs : 0 < Real.log (s : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < s by omega))
    have hlogy : 0 < Real.log (y : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < y by omega))
    have h := Real.log_le_log hlogs hlog_s_y
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hlogy.ne'] at h
    have hslog3' : 2 * Real.log 3 ≤ Real.log (Real.log (s : ℝ)) := by
      simpa [s] using hslog3
    linarith
  have hmertens := Erdos469.abs_primeReciprocalSum_sub_logLog_le hy2
  change (1 / 8 : ℝ) * Real.log (Real.log (n : ℝ)) ≤
    Erdos469.primeReciprocalSum y
  rw [abs_le] at hmertens
  have hquarter :
      (1 / 4 : ℝ) * Real.log (Real.log (n : ℝ)) ≤
        Real.log (Real.log (y : ℝ)) := by linarith
  dsimp [C] at hC
  linarith

/-- The fourth-root error is negligible compared with the target scale. -/
lemma eventually_fourthRoot_sq_le_scale :
    ∀ᶠ n : ℕ in atTop,
      ((fourthRoot n : ℝ) ^ 2) ≤ (1 / 64 : ℝ) * scale n := by
  have hsmall := (isLittleO_sqrt_mul_log.natCast_atTop).bound
    (by norm_num : (0 : ℝ) < 1 / 128)
  have hloglog := (Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
      (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hsmall, hloglog, eventually_ge_atTop 3] with n hn hll hn3
  have hlog : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hroot : ((fourthRoot n : ℝ) ^ 2) ≤ Real.sqrt (n : ℝ) := by
    have hnat : (fourthRoot n) ^ 2 ≤ n.sqrt := Nat.sqrt_le' n.sqrt
    have hcast : ((fourthRoot n : ℝ) ^ 2) ≤ (n.sqrt : ℝ) := by exact_mod_cast hnat
    exact hcast.trans Real.nat_sqrt_le_real_sqrt
  have hsqrtlog : Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤ (1 / 128 : ℝ) * n := by
    simpa [Real.norm_of_nonneg (by positivity : 0 ≤ Real.sqrt (n : ℝ) * Real.log (n : ℝ)),
      Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ))] using hn
  rw [scale]
  calc
    ((fourthRoot n : ℝ) ^ 2) ≤ Real.sqrt (n : ℝ) := hroot
    _ ≤ (1 / 128 : ℝ) * (n : ℝ) / Real.log (n : ℝ) := by
      rw [le_div_iff₀ hlog]
      exact hsqrtlog
    _ ≤ (1 / 64 : ℝ) * ((n : ℝ) * Real.log (Real.log n) / Real.log n) := by
      change 1 ≤ Real.log (Real.log (n : ℝ)) at hll
      have hcoef : (1 / 128 : ℝ) ≤
          (1 / 64 : ℝ) * Real.log (Real.log (n : ℝ)) := by
        nlinarith
      rw [div_eq_mul_inv, div_eq_mul_inv]
      have hh := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg n))
          (inv_nonneg.mpr hlog.le)
      calc
        1 / 128 * (n : ℝ) * (Real.log (n : ℝ))⁻¹ =
            (1 / 128 : ℝ) * n * (Real.log (n : ℝ))⁻¹ := by norm_num
        _ ≤ (1 / 64 : ℝ) * Real.log (Real.log (n : ℝ)) * n *
            (Real.log (n : ℝ))⁻¹ := hh
        _ = 1 / 64 * ((n : ℝ) * Real.log (Real.log (n : ℝ)) *
            (Real.log (n : ℝ))⁻¹) := by ring

/-- Quantitative cardinality lower bound for the construction. -/
theorem eventually_lowerBoundSet_card_lower :
    ∀ᶠ n : ℕ in atTop,
      (1 / 64 : ℝ) * scale n ≤ (lowerBoundSet n).card := by
  rcases eventually_atTop.1 eventually_primeCounting_lower with ⟨M, hM⟩
  have hcutTop := tendsto_fourthRoot_atTop.eventually (eventually_ge_atTop (max M 3))
  filter_upwards [hcutTop, eventually_smallPrimeMass_lower,
      eventually_fourthRoot_sq_le_scale, eventually_scale_pos,
      eventually_ge_atTop 256]
      with n hy hmass herr hscale hn
  let y := fourthRoot n
  have hyM : M ≤ y := (le_max_left M 3).trans hy
  have hy3 : 3 ≤ y := (le_max_right M 3).trans hy
  have hlogn : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hsqrty : y ^ 2 ≤ n.sqrt := Nat.sqrt_le' n.sqrt
  have hsqrtn : n.sqrt ^ 2 ≤ n := Nat.sqrt_le' n
  have hpTerm : ∀ p ∈ countSmallPrimes n,
      (n : ℝ) / (4 * (p : ℝ) * Real.log n) - (y : ℝ) ≤
        ((countPartnerPrimes n p).card : ℝ) := by
    intro p hp
    have hpdata := mem_countSmallPrimes.mp hp
    have hp0 : 0 < p := hpdata.1.pos
    have hp_le_sqrt : p ≤ n.sqrt :=
      hpdata.2.trans (Nat.sqrt_le_sqrt (Nat.sqrt_le_self n))
    have h2p : 2 * p ≤ n := by
      have hy_le_sqrt : y ≤ n.sqrt := by
        simpa [y, fourthRoot] using Nat.sqrt_le_self n.sqrt
      have h2y : 2 ≤ n.sqrt := (show 2 ≤ y by omega).trans hy_le_sqrt
      calc
        2 * p ≤ n.sqrt * n.sqrt := Nat.mul_le_mul h2y hp_le_sqrt
        _ ≤ n := Nat.sqrt_le n
    let m := n / p
    have hym : y ≤ m := by
      rw [Nat.le_div_iff_mul_le hp0]
      calc
        y * p ≤ y * y := Nat.mul_le_mul_left y hpdata.2
        _ ≤ n.sqrt := by simpa [pow_two] using hsqrty
        _ ≤ n := Nat.sqrt_le_self n
    have hmM : M ≤ m := hyM.trans hym
    have hm2 : 2 ≤ m := (show 2 ≤ y by omega).trans hym
    have hmle : m ≤ n := Nat.div_le_self n p
    have hlogm : 0 < Real.log (m : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < m by omega))
    have hlogmn : Real.log (m : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hmle)
    have hfloor := half_real_div_le_nat_div hp0 h2p
    have hratio :
        (n : ℝ) / (2 * (p : ℝ) * Real.log n) ≤
          (m : ℝ) / Real.log m := by
      calc
        (n : ℝ) / (2 * (p : ℝ) * Real.log n) =
            ((n : ℝ) / (2 * p)) / Real.log n := by ring
        _ ≤ (m : ℝ) / Real.log n :=
          div_le_div_of_nonneg_right hfloor hlogn.le
        _ ≤ (m : ℝ) / Real.log m :=
          div_le_div_of_nonneg_left (by positivity) hlogm hlogmn
    have hpnt := hM m hmM
    have hpiLower :
        (n : ℝ) / (4 * (p : ℝ) * Real.log n) ≤
          (Nat.primeCounting m : ℝ) := by
      calc
        (n : ℝ) / (4 * (p : ℝ) * Real.log n) =
            (1 / 2 : ℝ) * ((n : ℝ) / (2 * p * Real.log n)) := by ring
        _ ≤ (1 / 2 : ℝ) * ((m : ℝ) / Real.log m) := by gcongr
        _ = (m : ℝ) / (2 * Real.log m) := by ring
        _ ≤ (Nat.primeCounting m : ℝ) := hpnt
    have hpiy : (Nat.primeCounting y : ℝ) ≤ (y : ℝ) := by
      exact_mod_cast (primeCounting_le_self y)
    rw [card_partnerPrimes n p hym, Nat.cast_sub
      (Nat.monotone_primeCounting hym)]
    linarith
  have hpCard : (countSmallPrimes n).card ≤ y := by
    calc
      (countSmallPrimes n).card = Nat.primeCounting y := by
        simpa [countSmallPrimes, Erdos469.primesThrough, Nat.primesLE,
          Nat.primesBelow] using Nat.primesLE_card_eq_primeCounting y
      _ ≤ y := primeCounting_le_self y
  have hpairSum :
      (n : ℝ) / (4 * Real.log n) *
            (∑ p ∈ countSmallPrimes n, (p : ℝ)⁻¹) - (y : ℝ) ^ 2 ≤
        ((countPairs n).card : ℝ) := by
    rw [countPairs, Finset.card_sigma]
    push_cast
    calc
      (n : ℝ) / (4 * Real.log n) *
              (∑ p ∈ countSmallPrimes n, (p : ℝ)⁻¹) - (y : ℝ) ^ 2
          ≤ (n : ℝ) / (4 * Real.log n) *
              (∑ p ∈ countSmallPrimes n, (p : ℝ)⁻¹) -
                ((countSmallPrimes n).card : ℝ) * y := by
            have : (((countSmallPrimes n).card : ℝ) * y) ≤ (y : ℝ) ^ 2 := by
              rw [pow_two]
              exact_mod_cast Nat.mul_le_mul_right y hpCard
            linarith
      _ = ∑ p ∈ countSmallPrimes n,
            ((n : ℝ) / (4 * (p : ℝ) * Real.log n) - y) := by
          rw [Finset.sum_sub_distrib]
          simp_rw [Finset.sum_const, nsmul_eq_mul]
          rw [Finset.mul_sum]
          apply congrArg₂ (· - ·) ?_ rfl
          apply Finset.sum_congr rfl
          intro p hp
          have hp0 : (p : ℝ) ≠ 0 := by
            exact_mod_cast (mem_countSmallPrimes.mp hp).1.ne_zero
          field_simp
      _ ≤ ∑ p ∈ countSmallPrimes n, ((countPartnerPrimes n p).card : ℝ) :=
        Finset.sum_le_sum hpTerm
  have hmain :
      (1 / 32 : ℝ) * scale n - (y : ℝ) ^ 2 ≤
        ((countPairs n).card : ℝ) := by
    refine le_trans ?_ hpairSum
    apply sub_le_sub_right
    rw [scale]
    calc
      (1 / 32 : ℝ) * ((n : ℝ) * Real.log (Real.log n) / Real.log n) =
          (n : ℝ) / (4 * Real.log n) *
            ((1 / 8 : ℝ) * Real.log (Real.log n)) := by ring
      _ ≤ (n : ℝ) / (4 * Real.log n) *
          (∑ p ∈ countSmallPrimes n, (p : ℝ)⁻¹) := by
        gcongr
  have hcount : (1 / 64 : ℝ) * scale n ≤ (countPairs n).card := by
    have hhalf : (1 / 64 : ℝ) * scale n + (1 / 64 : ℝ) * scale n =
        (1 / 32 : ℝ) * scale n := by ring
    rw [← hhalf] at hmain
    linarith
  exact hcount.trans (by exact_mod_cast countPairs_card_le_lowerBoundSet_card n)

/-- The lower construction transfers the same `Ω` bound to the extremal
cardinality itself. -/
theorem extremalSize_isOmega_scale :
    Asymptotics.IsBigO atTop scale
      (fun n : ℕ => (extremalSize n : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound 64
  filter_upwards [eventually_lowerBoundSet_card_lower,
    eventually_scale_pos] with n hn hs
  have hcard : ((lowerBoundSet n).card : ℝ) ≤ extremalSize n := by
    exact_mod_cast card_lowerBoundSet_le_extremalSize n
  rw [Real.norm_of_nonneg hs.le, Real.norm_of_nonneg (by positivity)]
  linarith

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/LargestPrimes.lean` -/

/-!
# Erdős Problem 888: the two largest prime factors

This file isolates the elementary factorization used to assign a squarefree
integer with at least two prime factors to a block.  Such an integer has a
unique expression

`a = c * p * q`

in which `p < q` are prime and every prime factor of `c` is smaller than
`p`.  The existence proof explicitly removes the largest and second-largest
members of `a.primeFactors`; the uniqueness theorem is stated independently
of that construction so downstream files can use it directly.
-/

/-- `a = c * p * q`, with `p` and `q` the two largest prime factors of `a`.

The condition on `c.primeFactors` is phrased without a redundant primality
hypothesis: membership in `Nat.primeFactors` already implies primality. -/
def TwoLargestPrimeDecomposition (a c p q : ℕ) : Prop :=
  a = c * p * q ∧
    p.Prime ∧ q.Prime ∧ p < q ∧ Squarefree c ∧
      ∀ r ∈ c.primeFactors, r < p

/-- A squarefree positive integer with at least two distinct prime factors
has a two-largest-prime decomposition. -/
theorem exists_twoLargestPrimeDecomposition {a : ℕ}
    (_ha : 0 < a) (hsq : Squarefree a) (hcard : 2 ≤ a.primeFactors.card) :
    ∃ c p q, TwoLargestPrimeDecomposition a c p q := by
  classical
  let s := a.primeFactors
  have hs_nonempty : s.Nonempty := by
    rw [← Finset.card_pos]
    dsimp [s]
    omega
  let q := s.max' hs_nonempty
  have hq_mem : q ∈ s := by
    dsimp [q]
    exact s.max'_mem hs_nonempty
  have hs_erase_q_nonempty : (s.erase q).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hq_mem]
    change 0 < a.primeFactors.card - 1
    omega
  let p := (s.erase q).max' hs_erase_q_nonempty
  have hp_mem : p ∈ s.erase q := by
    dsimp [p]
    exact (s.erase q).max'_mem hs_erase_q_nonempty
  let t := (s.erase q).erase p
  let c := ∏ r ∈ t, r
  have hq_prime : q.Prime := by
    exact Nat.prime_of_mem_primeFactors (by simpa [s] using hq_mem)
  have hp_prime : p.Prime := by
    exact Nat.prime_of_mem_primeFactors (by
      simpa [s] using Finset.mem_of_mem_erase hp_mem)
  have hp_lt_q : p < q := by
    simpa [q] using s.lt_max'_of_mem_erase_max' hs_nonempty hp_mem
  have ht_subset : t ⊆ s := by
    intro r hr
    exact Finset.mem_of_mem_erase
      (Finset.mem_of_mem_erase (by simpa [t] using hr))
  have ht_prime : ∀ r ∈ t, r.Prime := by
    intro r hr
    exact Nat.prime_of_mem_primeFactors (by simpa [s] using ht_subset hr)
  have hprod_q : (∏ r ∈ s.erase q, r) * q = ∏ r ∈ s, r := by
    simpa using Finset.prod_erase_mul (s := s) (f := fun r : ℕ => r) hq_mem
  have hprod_p : (∏ r ∈ t, r) * p = ∏ r ∈ s.erase q, r := by
    simpa [t] using
      Finset.prod_erase_mul (s := s.erase q) (f := fun r : ℕ => r) hp_mem
  have ha_decomp : a = c * p * q := by
    calc
      a = ∏ r ∈ s, r := by
        simpa [s] using (Nat.prod_primeFactors_of_squarefree hsq).symm
      _ = (∏ r ∈ s.erase q, r) * q := hprod_q.symm
      _ = ((∏ r ∈ t, r) * p) * q := by rw [hprod_p]
      _ = c * p * q := by rfl
  have hc_dvd_a : c ∣ a := by
    refine ⟨p * q, ?_⟩
    simpa [mul_assoc] using ha_decomp
  have hc_squarefree : Squarefree c := hsq.squarefree_of_dvd hc_dvd_a
  have hc_primeFactors : c.primeFactors = t := by
    simpa [c] using Nat.primeFactors_prod ht_prime
  have hc_small : ∀ r ∈ c.primeFactors, r < p := by
    intro r hr
    have hr_t : r ∈ t := by simpa [hc_primeFactors] using hr
    have hr_erase_p : r ∈ (s.erase q).erase p := by simpa [t] using hr_t
    simpa [p] using
      (s.erase q).lt_max'_of_mem_erase_max' hs_erase_q_nonempty hr_erase_p
  exact ⟨c, p, q, ha_decomp, hp_prime, hq_prime, hp_lt_q,
    hc_squarefree, hc_small⟩

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/BlockEncoding.lean` -/

/-!
# Dyadic blocks and the core-coloured graph for Erdős problem 888

This file contains the finite, combinatorial part of the two-largest-prime
encoding.  The dyadic intervals use the convention `(2^i, 2^(i+1)]`; this is
the convention that makes adjacent blocks literally disjoint.  A generic
finite maximum-cut lemma supplies the bipartition needed when the two prime
scales agree.

The main arithmetic result is `coreGraph_no_double_rectangle`.  Its proof is
worth isolating: the four alternating edges of two alleged rectangles have a
square product.  Sorting them and applying `RequiredCondition` produces one
of the three possible pair-product equalities.  Cancellation then forces the
two cores, the two left endpoints, or the two right endpoints to coincide.
-/

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## Dyadic prime blocks -/

/-- The primes in the half-open dyadic interval `(2^i, 2^(i+1)]`. -/
def dyadicPrimeBlock (i : ℕ) : Finset ℕ :=
  (Finset.Ioc (2 ^ i) (2 ^ (i + 1))).filter Nat.Prime

@[simp] theorem mem_dyadicPrimeBlock {i p : ℕ} :
    p ∈ dyadicPrimeBlock i ↔ Nat.Prime p ∧ 2 ^ i < p ∧ p ≤ 2 ^ (i + 1) := by
  simp only [dyadicPrimeBlock, Finset.mem_filter, Finset.mem_Ioc]
  tauto

theorem prime_of_mem_dyadicPrimeBlock {i p : ℕ}
    (hp : p ∈ dyadicPrimeBlock i) : Nat.Prime p :=
  (mem_dyadicPrimeBlock.1 hp).1

theorem lower_lt_of_mem_dyadicPrimeBlock {i p : ℕ}
    (hp : p ∈ dyadicPrimeBlock i) : 2 ^ i < p :=
  (mem_dyadicPrimeBlock.1 hp).2.1

theorem le_upper_of_mem_dyadicPrimeBlock {i p : ℕ}
    (hp : p ∈ dyadicPrimeBlock i) : p ≤ 2 ^ (i + 1) :=
  (mem_dyadicPrimeBlock.1 hp).2.2

/-- With the `(2^i,2^(i+1)]` convention, the correct block index is the
floor binary logarithm of `p - 1`. -/
def dyadicIndex (p : ℕ) : ℕ := Nat.log 2 (p - 1)

theorem prime_mem_dyadicPrimeBlock {p : ℕ} (hp : Nat.Prime p) :
    p ∈ dyadicPrimeBlock (dyadicIndex p) := by
  rw [mem_dyadicPrimeBlock]
  have hp2 : 2 ≤ p := hp.two_le
  have hpred : p - 1 ≠ 0 := by omega
  have hlo : 2 ^ Nat.log 2 (p - 1) ≤ p - 1 :=
    Nat.pow_log_le_self 2 hpred
  have hhi : p - 1 < 2 ^ (Nat.log 2 (p - 1) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) (p - 1)
  change Nat.Prime p ∧ 2 ^ Nat.log 2 (p - 1) < p ∧
    p ≤ 2 ^ (Nat.log 2 (p - 1) + 1)
  exact ⟨hp, by omega, by omega⟩

theorem dyadicPrimeBlock_disjoint {i j : ℕ} (hij : i ≠ j) :
    Disjoint (dyadicPrimeBlock i) (dyadicPrimeBlock j) := by
  rw [Finset.disjoint_left]
  intro p hpi hpj
  have hi := (mem_dyadicPrimeBlock.1 hpi).2
  have hj := (mem_dyadicPrimeBlock.1 hpj).2
  rcases lt_or_gt_of_ne hij with hij | hji
  · have hpows : 2 ^ (i + 1) ≤ 2 ^ j :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · have hpows : 2 ^ (j + 1) ≤ 2 ^ i :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-! ## A finite maximum-cut lemma

The edge objects below may carry arbitrary extra data (in the application,
their core/colour).  Only the two endpoint maps are used by the cut.  Thus
parallel endpoint-pairs with different colours are counted separately.
-/

universe u v

variable {V : Type u} {E : Type v}

/-! ## Core-coloured graphs -/

/-- A prime lies strictly above every prime divisor of a core. -/
def PrimeAboveCore (c p : ℕ) : Prop :=
  Nat.Prime p ∧ ∀ q, Nat.Prime q → q ∣ c → q < p

theorem PrimeAboveCore.prime {c p : ℕ} (h : PrimeAboveCore c p) : Nat.Prime p :=
  h.1

/-- The edge of colour/core `c` between endpoint primes `u` and `v`.
The `PrimeAboveCore` clauses say precisely that the endpoints occur after
every prime already present in the core. -/
structure CoreGraph (A : Finset ℕ) (c u v : ℕ) : Prop where
  core_pos : 0 < c
  left_above : PrimeAboveCore c u
  right_above : PrimeAboveCore c v
  endpoint_ne : u ≠ v
  mem : c * u * v ∈ A

theorem CoreGraph.left_prime {A : Finset ℕ} {c u v : ℕ}
    (h : CoreGraph A c u v) : Nat.Prime u :=
  h.left_above.prime

theorem CoreGraph.right_prime {A : Finset ℕ} {c u v : ℕ}
    (h : CoreGraph A c u v) : Nat.Prime v :=
  h.right_above.prime

/-- A (labelled) complete `2 × 2` rectangle in a bipartite relation. -/
structure CompleteRectangle (G : ℕ → ℕ → Prop) (p q r s : ℕ) : Prop where
  left_ne : p ≠ q
  right_ne : r ≠ s
  nw : G p r
  ne : G p s
  sw : G q r
  se : G q s

/-- Two ordered pairs represent the same unordered pair. -/
private def SamePair {α : Type*} (a b c d : α) : Prop :=
  (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- The first two and last two entries give the same partition into two
unordered pairs as the four entries on the right. -/
private def SamePartition {α : Type*} (a b c d w x y z : α) : Prop :=
  (SamePair a b w x ∧ SamePair c d y z) ∨
  (SamePair a b y z ∧ SamePair c d w x)

private theorem finFour_pairing (a b c d : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    SamePartition a b c d 0 1 2 3 ∨
    SamePartition a b c d 0 2 1 3 ∨
    SamePartition a b c d 0 3 1 2 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp_all [SamePartition, SamePair]

private theorem pairing_of_perm (f : Fin 4 → ℕ) (σ : Equiv.Perm (Fin 4))
    (h : f (σ 0) * f (σ 3) = f (σ 1) * f (σ 2)) :
    f 0 * f 1 = f 2 * f 3 ∨
    f 0 * f 2 = f 1 * f 3 ∨
    f 0 * f 3 = f 1 * f 2 := by
  have hne {i j : Fin 4} (hij : i ≠ j) : σ i ≠ σ j :=
    fun hs ↦ hij (σ.injective hs)
  rcases finFour_pairing (σ 0) (σ 3) (σ 1) (σ 2)
      (hne (by decide)) (hne (by decide)) (hne (by decide))
      (hne (by decide)) (hne (by decide)) (hne (by decide)) with hp | hp | hp
  · left
    simp [SamePartition, SamePair] at hp
    rcases hp with hp | hp <;> rcases hp with ⟨hp, hq⟩ <;>
      rcases hp with hp | hp <;> rcases hq with hq | hq <;>
      rcases hp with ⟨hp₁, hp₂⟩ <;> rcases hq with ⟨hq₁, hq₂⟩ <;>
      simp_all [Nat.mul_comm]
  · right; left
    simp [SamePartition, SamePair] at hp
    rcases hp with hp | hp <;> rcases hp with ⟨hp, hq⟩ <;>
      rcases hp with hp | hp <;> rcases hq with hq | hq <;>
      rcases hp with ⟨hp₁, hp₂⟩ <;> rcases hq with ⟨hq₁, hq₂⟩ <;>
      simp_all [Nat.mul_comm]
  · right; right
    simp [SamePartition, SamePair] at hp
    rcases hp with hp | hp <;> rcases hp with ⟨hp, hq⟩ <;>
      rcases hp with hp | hp <;> rcases hq with hq | hq <;>
      rcases hp with ⟨hp₁, hp₂⟩ <;> rcases hq with ⟨hq₁, hq₂⟩ <;>
      simp_all [Nat.mul_comm]

/-- The sorted consequence of `RequiredCondition`, in a form independent of
which of the four inputs is smallest. -/
theorem requiredCondition_pairing {A : Finset ℕ} {n a b c d : ℕ}
    (hA : RequiredCondition A n)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hsq : IsSquare (a * b * c * d)) :
    a * b = c * d ∨ a * c = b * d ∨ a * d = b * c := by
  let f : Fin 4 → ℕ := ![a, b, c, d]
  let σ : Equiv.Perm (Fin 4) := Tuple.sort f
  have hmem (i : Fin 4) : f i ∈ A := by
    fin_cases i <;> simp [f, ha, hb, hc, hd]
  have hmono : Monotone (f ∘ σ) := Tuple.monotone_sort f
  have h01 : f (σ 0) ≤ f (σ 1) := hmono (by decide)
  have h12 : f (σ 1) ≤ f (σ 2) := hmono (by decide)
  have h23 : f (σ 2) ≤ f (σ 3) := hmono (by decide)
  have hprod : f (σ 0) * f (σ 1) * f (σ 2) * f (σ 3) = a * b * c * d := by
    have hp := Equiv.prod_comp σ f
    calc
      f (σ 0) * f (σ 1) * f (σ 2) * f (σ 3) = ∏ i, f (σ i) := by
        norm_num [Fin.prod_univ_succ]
        rw [show Fin.succ (2 : Fin 3) = (3 : Fin 4) by rfl]
        ring
      _ = ∏ i, f i := hp
      _ = a * b * c * d := by
        norm_num [f, Fin.prod_univ_succ]
        ring
  have hsq' : IsSquare (f (σ 0) * f (σ 1) * f (σ 2) * f (σ 3)) := by
    rw [hprod]
    exact hsq
  have heq := hA.2 (f (σ 0)) (hmem _) (f (σ 1)) (hmem _)
    (f (σ 2)) (hmem _) (f (σ 3)) (hmem _) h01 h12 h23 hsq'
  simpa [f] using pairing_of_perm f σ heq

/-- A rectangle cannot occur in two distinct core colours. -/
theorem coreGraph_no_double_rectangle {A : Finset ℕ} {n c d p q r s : ℕ}
    (hA : RequiredCondition A n)
    (hc : CompleteRectangle (CoreGraph A c) p q r s)
    (hd : CompleteRectangle (CoreGraph A d) p q r s) :
    c = d := by
  let x₁ := c * p * r
  let x₂ := c * q * s
  let x₃ := d * p * s
  let x₄ := d * q * r
  have hx₁ : x₁ ∈ A := hc.nw.mem
  have hx₂ : x₂ ∈ A := hc.se.mem
  have hx₃ : x₃ ∈ A := hd.ne.mem
  have hx₄ : x₄ ∈ A := hd.sw.mem
  have hsq : IsSquare (x₁ * x₂ * x₃ * x₄) := by
    refine ⟨c * d * p * q * r * s, ?_⟩
    dsimp [x₁, x₂, x₃, x₄]
    ring
  rcases requiredCondition_pairing hA hx₁ hx₂ hx₃ hx₄ hsq with h | h | h
  · have hnorm : c ^ 2 * (p * q * r * s) = d ^ 2 * (p * q * r * s) := by
      dsimp [x₁, x₂, x₃, x₄] at h
      calc
        c ^ 2 * (p * q * r * s) = (c * p * r) * (c * q * s) := by ring
        _ = (d * p * s) * (d * q * r) := h
        _ = d ^ 2 * (p * q * r * s) := by ring
    have hcommon : 0 < p * q * r * s := by
      exact mul_pos (mul_pos (mul_pos hc.nw.left_prime.pos hc.se.left_prime.pos)
        hc.nw.right_prime.pos) hc.se.right_prime.pos
    exact Nat.pow_left_injective (by decide) (Nat.mul_right_cancel hcommon hnorm)
  · have hnorm : p ^ 2 * (c * d * r * s) = q ^ 2 * (c * d * r * s) := by
      dsimp [x₁, x₂, x₃, x₄] at h
      calc
        p ^ 2 * (c * d * r * s) = (c * p * r) * (d * p * s) := by ring
        _ = (c * q * s) * (d * q * r) := h
        _ = q ^ 2 * (c * d * r * s) := by ring
    have hcommon : 0 < c * d * r * s := by
      exact mul_pos (mul_pos (mul_pos hc.nw.core_pos hd.nw.core_pos)
        hc.nw.right_prime.pos) hc.ne.right_prime.pos
    exact (hc.left_ne (Nat.pow_left_injective (by decide)
      (Nat.mul_right_cancel hcommon hnorm))).elim
  · have hnorm : r ^ 2 * (c * d * p * q) = s ^ 2 * (c * d * p * q) := by
      dsimp [x₁, x₂, x₃, x₄] at h
      calc
        r ^ 2 * (c * d * p * q) = (c * p * r) * (d * q * r) := by ring
        _ = (c * q * s) * (d * p * s) := h
        _ = s ^ 2 * (c * d * p * q) := by ring
    have hcommon : 0 < c * d * p * q := by
      exact mul_pos (mul_pos (mul_pos hc.nw.core_pos hd.nw.core_pos)
        hc.nw.left_prime.pos) hc.sw.left_prime.pos
    exact (hc.right_ne (Nat.pow_left_injective (by decide)
      (Nat.mul_right_cancel hcommon hnorm))).elim

/-! ## Canonical finite covering by dyadic core edges

The analytic argument needs a genuinely finite partition, not merely the
existence of a decomposition for each integer.  We choose the unique
two-largest-prime coordinates, store their dyadic indices in an edge object,
and partition those objects by the finite key `(i,j,c)`.
-/

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/PrimeEstimates.lean` -/

section
/-!
# Coarse prime estimates for Erdős Problem 888

This file packages the elementary analytic number theory used by the dyadic
argument.  The estimates deliberately use the regularized logarithm
`lambda x = log (e * x)`: on positive inputs this is `1 + log x`, so it stays
positive down to `x = 1` while remaining equivalent to `log x` at infinity.
-/

open Filter Finset Real Set MeasureTheory Asymptotics
noncomputable section

/-- The regularized logarithm used throughout the dyadic estimates. -/
def lambda (x : ℝ) : ℝ :=
  Real.log (Real.exp 1 * x)

lemma lambda_eq_one_add_log {x : ℝ} (hx : x ≠ 0) :
    lambda x = 1 + Real.log x := by
  rw [lambda, Real.log_mul (Real.exp_ne_zero 1) hx, Real.log_exp]

lemma lambda_pos {x : ℝ} (hx : 1 ≤ x) : 0 < lambda x := by
  rw [lambda_eq_one_add_log (by linarith)]
  have := Real.log_nonneg hx
  linarith

lemma lambda_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    lambda x ≤ lambda y := by
  rw [lambda_eq_one_add_log hx.ne']
  rw [lambda_eq_one_add_log (hx.trans_le hxy).ne']
  simpa [add_comm] using add_le_add_left (Real.log_le_log hx hxy) 1

/-- The finite set of primes at most `n`. -/
def primesUpTo (n : ℕ) : Finset ℕ :=
  Nat.primesLE n

@[simp] lemma mem_primesUpTo {p n : ℕ} :
    p ∈ primesUpTo n ↔ p.Prime ∧ p ≤ n := by
  rw [primesUpTo, Nat.mem_primesLE]
  tauto

@[simp] lemma card_primesUpTo (n : ℕ) :
    (primesUpTo n).card = Nat.primeCounting n := by
  exact Nat.primesLE_card_eq_primeCounting n

/-- Primes in the dyadic interval `(X, 2X]`. -/
def dyadicPrimes (X : ℕ) : Finset ℕ :=
  (primesUpTo (2 * X)).filter fun p ↦ X < p

@[simp] lemma mem_dyadicPrimes {p X : ℕ} :
    p ∈ dyadicPrimes X ↔ p.Prime ∧ X < p ∧ p ≤ 2 * X := by
  simp only [dyadicPrimes, mem_filter, mem_primesUpTo]
  tauto

/-- On natural inputs, replacing `log` by `lambda` changes the standard
prime-counting scale by at most an absolute constant. -/
lemma nat_div_log_isBigO_nat_div_lambda :
    (fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) / lambda (n : ℝ)) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by positivity
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlogOne : 1 ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hnpos]
    exact Real.exp_one_lt_three.le.trans hnR
  have hlambda : 0 < lambda (n : ℝ) := lambda_pos (by linarith)
  have hlambda_le : lambda (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    rw [lambda_eq_one_add_log hnpos.ne']
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity) hlog.le),
    abs_of_nonneg (div_nonneg (by positivity) hlambda.le)]
  have hinv : (1 : ℝ) / Real.log (n : ℝ) ≤ 2 / lambda (n : ℝ) := by
    rw [div_le_div_iff₀ hlog hlambda]
    simpa using hlambda_le
  calc
    (n : ℝ) / Real.log (n : ℝ) = (n : ℝ) * (1 / Real.log (n : ℝ)) := by
      ring
    _ ≤ (n : ℝ) * (2 / lambda (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = 2 * ((n : ℝ) / lambda (n : ℝ)) := by ring

/-- The prime-counting function has the uniform coarse scale needed in all
dyadic blocks. -/
theorem primeCounting_isBigO_scale :
    (fun n : ℕ ↦ (Nat.primeCounting n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) / lambda (n : ℝ)) := by
  have hpi := pi_alt'.isBigO.comp_tendsto tendsto_natCast_atTop_atTop
  have hpiNat :
      (fun n : ℕ ↦ (Nat.primeCounting n : ℝ)) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ)) := by
    simpa only [Function.comp_def, Nat.floor_natCast] using hpi
  exact hpiNat.trans nat_div_log_isBigO_nat_div_lambda

private lemma primeCounting_le_self_aux (n : ℕ) : Nat.primeCounting n ≤ n := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  calc
    n.primesLE.card ≤ (Finset.Icc 1 n).card := by
      apply Finset.card_le_card
      intro p hp
      have hp' := Nat.mem_primesLE.mp hp
      exact Finset.mem_Icc.mpr ⟨hp'.2.one_le, hp'.1⟩
    _ = n := by simp

/-- A single positive constant controls the prime-counting estimate at every
natural input, including the finite prefix hidden by `IsBigO`. -/
theorem exists_forall_primeCounting_le_scale :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (Nat.primeCounting n : ℝ) ≤ C * ((n : ℝ) / lambda (n : ℝ)) := by
  obtain ⟨C, hC⟩ := primeCounting_isBigO_scale.bound
  obtain ⟨N, hN⟩ := eventually_atTop.1 hC
  let N₀ : ℕ := max N 1
  let C₀ : ℝ := max 1 (max |C| (lambda (N₀ : ℝ)))
  refine ⟨C₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n ↦ ?_⟩
  obtain rfl | hnpos := n.eq_zero_or_pos
  · simp [lambda]
  have hnOne : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
  have hlamn : 0 < lambda (n : ℝ) := lambda_pos hnOne
  have hscale : 0 ≤ (n : ℝ) / lambda (n : ℝ) := by positivity
  by_cases hnN : N₀ ≤ n
  · have hb := hN n ((le_max_left N 1).trans hnN)
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (Nat.primeCounting n : ℝ)),
      Real.norm_of_nonneg hscale] at hb
    calc
      (Nat.primeCounting n : ℝ) ≤ C * ((n : ℝ) / lambda (n : ℝ)) := hb
      _ ≤ |C| * ((n : ℝ) / lambda (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) hscale
      _ ≤ C₀ * ((n : ℝ) / lambda (n : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ hscale
        exact (le_max_left |C| (lambda (N₀ : ℝ))).trans (le_max_right 1 _)
  · have hnN₀ : n ≤ N₀ := by omega
    have hN₀One : (1 : ℝ) ≤ N₀ := by
      exact_mod_cast (show 1 ≤ N₀ by simp [N₀])
    have hlamN₀ : lambda (n : ℝ) ≤ lambda (N₀ : ℝ) := by
      apply lambda_mono (by positivity)
      exact_mod_cast hnN₀
    have hpi : (Nat.primeCounting n : ℝ) ≤ n := by
      exact_mod_cast primeCounting_le_self_aux n
    calc
      (Nat.primeCounting n : ℝ) ≤ n := hpi
      _ = lambda (n : ℝ) * ((n : ℝ) / lambda (n : ℝ)) := by
        field_simp
      _ ≤ lambda (N₀ : ℝ) * ((n : ℝ) / lambda (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hlamN₀ hscale
      _ ≤ C₀ * ((n : ℝ) / lambda (n : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ hscale
        exact (le_max_right |C| (lambda (N₀ : ℝ))).trans (le_max_right 1 _)

/-- The dyadic prime-count estimate with one constant valid at every natural
scale (rather than only eventually). -/
theorem exists_forall_dyadicPrimeCount_le_scale :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ,
      ((dyadicPrimes X).card : ℝ) ≤ C * ((X : ℝ) / lambda (X : ℝ)) := by
  obtain ⟨C, hCpos, hC⟩ := exists_forall_primeCounting_le_scale
  refine ⟨2 * C, mul_pos (by norm_num) hCpos, fun X ↦ ?_⟩
  obtain rfl | hXpos := X.eq_zero_or_pos
  · simp [dyadicPrimes, primesUpTo, lambda]
  have hXOne : (1 : ℝ) ≤ X := by exact_mod_cast hXpos
  have hlamX : 0 < lambda (X : ℝ) := lambda_pos hXOne
  have hlam2X : 0 < lambda ((2 * X : ℕ) : ℝ) :=
    lambda_pos (by exact_mod_cast (show 1 ≤ 2 * X by omega))
  have hlamMono : lambda (X : ℝ) ≤ lambda ((2 * X : ℕ) : ℝ) := by
    apply lambda_mono (by positivity)
    exact_mod_cast (show X ≤ 2 * X by omega)
  have hcard : ((dyadicPrimes X).card : ℝ) ≤ Nat.primeCounting (2 * X) := by
    have hcardNat : (dyadicPrimes X).card ≤ (primesUpTo (2 * X)).card := by
      exact Finset.card_filter_le _ _
    rw [card_primesUpTo] at hcardNat
    exact_mod_cast hcardNat
  calc
    ((dyadicPrimes X).card : ℝ) ≤ Nat.primeCounting (2 * X) := hcard
    _ ≤ C * (((2 * X : ℕ) : ℝ) / lambda ((2 * X : ℕ) : ℝ)) := hC _
    _ ≤ C * (((2 * X : ℕ) : ℝ) / lambda (X : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hCpos.le
      exact div_le_div_of_nonneg_left (by positivity) hlamX hlamMono
    _ = (2 * C) * ((X : ℝ) / lambda (X : ℝ)) := by
      norm_num
      ring

/-- The real primorial through `n`. -/
def primePrimorial (n : ℕ) : ℝ :=
  ∏ p ∈ primesUpTo n, (p : ℝ)

lemma primePrimorial_eq_exp_theta (n : ℕ) :
    primePrimorial n = Real.exp (Chebyshev.theta (n : ℝ)) := by
  rw [primePrimorial, Chebyshev.theta_eq_sum_primesLE_log, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Real.exp_log]
  exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos

/-- The Euler product `∏_{p≤n}(1+1/p)`. -/
def primeEulerProduct (n : ℕ) : ℝ :=
  ∏ p ∈ primesUpTo n, (1 + (p : ℝ)⁻¹)

lemma primesUpTo_eq_primesThrough (n : ℕ) :
    primesUpTo n = Erdos469.primesThrough n := by
  ext p
  simp only [mem_primesUpTo, Erdos469.mem_primesThrough]

/-- The coarse Mertens upper estimate required by the divisor expansion. -/
theorem primeEulerProduct_le {n : ℕ} (hn : 2 ≤ n) :
    primeEulerProduct n ≤
      Real.exp Erdos469.reciprocalPrimeMertensConstant * Real.log (n : ℝ) := by
  have hmertens := Erdos469.abs_primeReciprocalSum_sub_logLog_le hn
  have hsum :
      (∑ p ∈ primesUpTo n, (p : ℝ)⁻¹) ≤
        Real.log (Real.log (n : ℝ)) + Erdos469.reciprocalPrimeMertensConstant := by
    rw [primesUpTo_eq_primesThrough]
    rw [← Erdos469.primeReciprocalSum]
    linarith [le_abs_self
      (Erdos469.primeReciprocalSum n - Real.log (Real.log (n : ℝ)))]
  have hlog : 0 < Real.log (n : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
  calc
    primeEulerProduct n ≤
        Real.exp (∑ p ∈ primesUpTo n, (p : ℝ)⁻¹) := by
      exact Real.prod_one_add_le_exp_sum _ fun p ↦ inv_nonneg.mpr (by positivity)
    _ ≤ Real.exp (Real.log (Real.log (n : ℝ)) +
        Erdos469.reciprocalPrimeMertensConstant) := Real.exp_le_exp.mpr hsum
    _ = Real.exp Erdos469.reciprocalPrimeMertensConstant * Real.log (n : ℝ) := by
      rw [Real.exp_add, Real.exp_log hlog]
      ring

/-- The weighted prime sum appearing in the Rankin bound. -/
def primeThreeQuarterSum (n : ℕ) : ℝ :=
  ∑ p ∈ primesUpTo n, (p : ℝ) ^ (-(3 / 4 : ℝ))

private noncomputable def primeLogThreeQuarterSum (n : ℕ) : ℝ :=
  ∑ p ∈ primesUpTo n,
    Real.log (p : ℝ) * (p : ℝ) ^ (-(3 / 4 : ℝ))

private lemma sum_range_succ_rpow_neg_le (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (N : ℕ) (hN : 1 ≤ N) :
    (∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ) ^ (-a)) ≤
      1 + ((N : ℝ) ^ (1 - a) - 1) / (1 - a) := by
  let f : ℝ → ℝ := fun x ↦ x ^ (-a)
  have hf : AntitoneOn f (Icc ((1 : ℕ) : ℝ) (N : ℝ)) := by
    exact (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (neg_nonpos.mpr ha0)).mono
      (by
        intro x hx
        norm_num at hx ⊢
        exact zero_lt_one.trans_le hx.1)
  have htail := AntitoneOn.sum_le_integral_Ico (f := f) hN hf
  have hsum :
      (∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ) ^ (-a)) =
        1 + ∑ j ∈ Finset.Ico 1 N, ((j + 1 : ℕ) : ℝ) ^ (-a) := by
    obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    rw [Finset.sum_range_succ', Finset.sum_Ico_eq_sum_range]
    rw [add_comm]
    norm_num
    congr 1
    funext j
    congr 1
    ring
  rw [hsum]
  gcongr
  calc
    (∑ j ∈ Finset.Ico 1 N, ((j + 1 : ℕ) : ℝ) ^ (-a))
        ≤ ∫ x in (1 : ℝ)..(N : ℝ), x ^ (-a) := by simpa [f] using htail
    _ = ((N : ℝ) ^ (1 - a) - 1) / (1 - a) := by
      rw [integral_rpow]
      · norm_num
        ring_nf
      · left
        linarith

private lemma sum_Icc_rpow_neg_three_quarters_le (N : ℕ) (hN : 1 ≤ N) :
    (∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ (-(3 / 4 : ℝ))) ≤
      4 * (N : ℝ) ^ (1 / 4 : ℝ) := by
  calc
    (∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ (-(3 / 4 : ℝ))) =
        ∑ j ∈ Finset.range N,
          ((j + 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) := by
      rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j hj
      congr 2
      ring
    _ ≤ 1 + ((N : ℝ) ^ (1 - (3 / 4 : ℝ)) - 1) /
          (1 - (3 / 4 : ℝ)) :=
      sum_range_succ_rpow_neg_le (3 / 4 : ℝ) (by norm_num)
        (by norm_num) N hN
    _ ≤ 4 * (N : ℝ) ^ (1 / 4 : ℝ) := by
      have hp : 0 ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_nonneg (by positivity) _
      norm_num at hp ⊢
      linarith

private noncomputable def primeLogIndicator (m : ℕ) : ℝ :=
  if m.Prime then Real.log (m : ℝ) else 0

private lemma sum_primeLogIndicator_eq_theta (x : ℝ) :
    (∑ m ∈ Finset.Icc 0 ⌊x⌋₊, primeLogIndicator m) = Chebyshev.theta x := by
  rw [Chebyshev.theta_eq_sum_Icc]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m _
  simp [primeLogIndicator]

private lemma primeLogThreeQuarterSum_eq (n : ℕ) :
    primeLogThreeQuarterSum n =
      (n : ℝ) ^ (-(3 / 4 : ℝ)) * Chebyshev.theta n +
        (3 / 4 : ℝ) *
          ∫ t in Set.Ioc 2 (n : ℝ),
            t ^ (-(7 / 4 : ℝ)) * Chebyshev.theta t := by
  let f : ℝ → ℝ := fun x ↦ x ^ (-(3 / 4 : ℝ))
  have hf_diff : ∀ t ∈ Set.Icc (2 : ℝ) n, DifferentiableAt ℝ f t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact (Real.hasDerivAt_rpow_const (Or.inl ht0)).differentiableAt
  have hderiv : ∀ t ∈ Set.Icc (2 : ℝ) n,
      deriv f t = -(3 / 4 : ℝ) * t ^ (-(7 / 4 : ℝ)) := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    rw [(Real.hasDerivAt_rpow_const (x := t) (p := -(3 / 4 : ℝ))
      (Or.inl ht0)).deriv]
    norm_num [f]
  have hcont : ContinuousOn (fun t : ℝ ↦
      -(3 / 4 : ℝ) * t ^ (-(7 / 4 : ℝ))) (Set.Icc 2 n) := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact continuousWithinAt_const.mul
      (Real.continuousAt_rpow_const t (-(7 / 4 : ℝ))
        (Or.inl ht0)).continuousWithinAt
  have hf_int : IntegrableOn (deriv f) (Set.Icc (2 : ℝ) n) := by
    refine (hcont.integrableOn_Icc).congr_fun ?_ measurableSet_Icc
    intro t ht
    exact (hderiv t ht).symm
  have hab := sum_mul_eq_sub_integral_mul₁ primeLogIndicator (by simp [primeLogIndicator])
    (by simp [primeLogIndicator]) (n : ℝ) hf_diff hf_int
  rw [Nat.floor_natCast] at hab
  have hprimeSet : primesUpTo n = (Finset.Icc 0 n).filter Nat.Prime := by
    ext p
    simp only [mem_primesUpTo, Finset.mem_filter, Finset.mem_Icc,
      Nat.zero_le, true_and]
    tauto
  rw [show primeLogThreeQuarterSum n =
      ∑ k ∈ Finset.Icc 0 n, f k * primeLogIndicator k by
    unfold primeLogThreeQuarterSum
    rw [hprimeSet, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hp : k.Prime <;> simp [primeLogIndicator, f, hp, mul_comm]]
  rw [hab]
  have hsum_n : (∑ k ∈ Finset.Icc 0 n, primeLogIndicator k) =
      Chebyshev.theta n := by
    simpa using sum_primeLogIndicator_eq_theta (n : ℝ)
  rw [hsum_n]
  have hint :
      (∫ t in Set.Ioc 2 (n : ℝ),
          deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, primeLogIndicator k) =
        ∫ t in Set.Ioc 2 (n : ℝ),
          (-(3 / 4 : ℝ) * t ^ (-(7 / 4 : ℝ))) * Chebyshev.theta t := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    change deriv f t * (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, primeLogIndicator k) =
      (-(3 / 4 : ℝ) * t ^ (-(7 / 4 : ℝ))) * Chebyshev.theta t
    rw [sum_primeLogIndicator_eq_theta, hderiv t]
    exact ⟨ht.1.le, ht.2⟩
  rw [hint]
  have hfun : (fun t : ℝ ↦
      (-(3 / 4 : ℝ) * t ^ (-(7 / 4 : ℝ))) * Chebyshev.theta t) =
      fun t ↦ -(3 / 4 : ℝ) *
        (t ^ (-(7 / 4 : ℝ)) * Chebyshev.theta t) := by
    funext t
    ring
  rw [hfun, MeasureTheory.integral_const_mul]
  dsimp [f]
  ring

private lemma primeLogThreeQuarterSum_le (n : ℕ) (hn : 2 ≤ n) :
    primeLogThreeQuarterSum n ≤
      4 * Real.log 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by positivity
  have hpow : (n : ℝ) ^ (-(3 / 4 : ℝ)) * (n : ℝ) =
      (n : ℝ) ^ (1 / 4 : ℝ) := by
    calc
      (n : ℝ) ^ (-(3 / 4 : ℝ)) * (n : ℝ) =
          (n : ℝ) ^ (-(3 / 4 : ℝ)) * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ (-(3 / 4 : ℝ) + 1) :=
        (Real.rpow_add hnpos _ _).symm
      _ = (n : ℝ) ^ (1 / 4 : ℝ) := by norm_num
  have hfirst :
      (n : ℝ) ^ (-(3 / 4 : ℝ)) * Chebyshev.theta n ≤
        Real.log 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    calc
      (n : ℝ) ^ (-(3 / 4 : ℝ)) * Chebyshev.theta n ≤
          (n : ℝ) ^ (-(3 / 4 : ℝ)) * (Real.log 4 * (n : ℝ)) := by
        exact mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x hnpos.le)
          (Real.rpow_nonneg hnpos.le _)
      _ = Real.log 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by rw [← hpow]; ring
  have hg_int : IntegrableOn (fun t : ℝ ↦ t ^ (-(7 / 4 : ℝ)))
      (Set.Icc 2 (n : ℝ)) := by
    apply ContinuousOn.integrableOn_Icc
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact (Real.continuousAt_rpow_const t (-(7 / 4 : ℝ))
      (Or.inl ht0)).continuousWithinAt
  have hleft_int : IntegrableOn (fun t : ℝ ↦
      t ^ (-(7 / 4 : ℝ)) * Chebyshev.theta t) (Set.Ioc 2 (n : ℝ)) := by
    have hraw := integrableOn_mul_sum_Icc (m := 0) primeLogIndicator zero_le_two hg_int
    have hcongr : IntegrableOn (fun t : ℝ ↦
        t ^ (-(7 / 4 : ℝ)) * Chebyshev.theta t) (Set.Icc 2 (n : ℝ)) := by
      refine hraw.congr_fun ?_ measurableSet_Icc
      intro t ht
      change t ^ (-(7 / 4 : ℝ)) *
        (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, primeLogIndicator k) =
          t ^ (-(7 / 4 : ℝ)) * Chebyshev.theta t
      rw [sum_primeLogIndicator_eq_theta]
    exact hcongr.mono_set Set.Ioc_subset_Icc_self
  have hright_int : IntegrableOn (fun t : ℝ ↦
      Real.log 4 * t ^ (-(3 / 4 : ℝ))) (Set.Ioc 2 (n : ℝ)) := by
    have hc : ContinuousOn (fun t : ℝ ↦
        Real.log 4 * t ^ (-(3 / 4 : ℝ))) (Set.Icc 2 (n : ℝ)) := by
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      exact continuousWithinAt_const.mul
        (Real.continuousAt_rpow_const t (-(3 / 4 : ℝ))
          (Or.inl ht0)).continuousWithinAt
    exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hintegral :
      (∫ t in Set.Ioc 2 (n : ℝ),
          t ^ (-(7 / 4 : ℝ)) * Chebyshev.theta t) ≤
        ∫ t in Set.Ioc 2 (n : ℝ),
          Real.log 4 * t ^ (-(3 / 4 : ℝ)) := by
    apply MeasureTheory.setIntegral_mono_on hleft_int hright_int measurableSet_Ioc
    intro t ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    calc
      t ^ (-(7 / 4 : ℝ)) * Chebyshev.theta t ≤
          t ^ (-(7 / 4 : ℝ)) * (Real.log 4 * t) := by
        exact mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x ht0)
          (Real.rpow_nonneg ht0 _)
      _ = Real.log 4 * t ^ (-(3 / 4 : ℝ)) := by
        have htpos : 0 < t := by linarith [ht.1]
        have hp : t ^ (-(7 / 4 : ℝ)) * t = t ^ (-(3 / 4 : ℝ)) := by
          calc
            t ^ (-(7 / 4 : ℝ)) * t = t ^ (-(7 / 4 : ℝ)) * t ^ (1 : ℝ) := by
              rw [Real.rpow_one]
            _ = t ^ (-(7 / 4 : ℝ) + 1) := (Real.rpow_add htpos _ _).symm
            _ = t ^ (-(3 / 4 : ℝ)) := by norm_num
        rw [← hp]
        ring
  have hrhs :
      (∫ t in Set.Ioc 2 (n : ℝ),
          Real.log 4 * t ^ (-(3 / 4 : ℝ))) =
        Real.log 4 *
          (((n : ℝ) ^ (1 / 4 : ℝ) - (2 : ℝ) ^ (1 / 4 : ℝ)) /
            (1 / 4 : ℝ)) := by
    rw [← intervalIntegral.integral_of_le hnR,
      intervalIntegral.integral_const_mul, integral_rpow]
    · norm_num
    · exact Or.inl (by norm_num)
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have htwo : 0 ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by norm_num) _
  rw [primeLogThreeQuarterSum_eq]
  calc
    (n : ℝ) ^ (-(3 / 4 : ℝ)) * Chebyshev.theta ↑n +
          3 / 4 * ∫ t in Set.Ioc 2 ↑n, t ^ (-(7 / 4 : ℝ)) * Chebyshev.theta t ≤
        Real.log 4 * (n : ℝ) ^ (1 / 4 : ℝ) +
          3 / 4 * ∫ t in Set.Ioc 2 ↑n,
            Real.log 4 * t ^ (-(3 / 4 : ℝ)) := by
      gcongr
    _ = Real.log 4 * (n : ℝ) ^ (1 / 4 : ℝ) +
          3 / 4 * (Real.log 4 *
            (((n : ℝ) ^ (1 / 4 : ℝ) - (2 : ℝ) ^ (1 / 4 : ℝ)) /
              (1 / 4 : ℝ))) := by rw [hrhs]
    _ ≤ 4 * Real.log 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      nlinarith [mul_nonneg hlog4 htwo]

private lemma primeThreeQuarterSum_le_aux (n : ℕ) (hn : 4 ≤ n) :
    primeThreeQuarterSum n ≤
      4 * (n : ℝ) ^ (1 / 8 : ℝ) +
        8 * Real.log 4 * (n : ℝ) ^ (1 / 4 : ℝ) / Real.log n := by
  let s := primesUpTo n
  let w : ℕ → ℝ := fun p ↦ (p : ℝ) ^ (-(3 / 4 : ℝ))
  let low : Finset ℕ := s.filter (fun p : ℕ ↦ (p : ℝ) ≤ Real.sqrt n)
  let high : Finset ℕ := s.filter (fun p : ℕ ↦ ¬(p : ℝ) ≤ Real.sqrt n)
  have hnpos : (0 : ℝ) < n := by positivity
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 4) hn))
  have hsqrt : (1 : ℝ) ≤ Real.sqrt n :=
    (Real.one_le_sqrt).2 (by exact_mod_cast (show 1 ≤ n by omega))
  have hfloor : 1 ≤ ⌊Real.sqrt n⌋₊ := Nat.le_floor (by simpa using hsqrt)
  have hlow : (∑ p ∈ low, w p) ≤ 4 * (n : ℝ) ^ (1 / 8 : ℝ) := by
    have hsub : low ⊆ Finset.Icc 1 ⌊Real.sqrt n⌋₊ := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hpr : p.Prime := Nat.prime_of_mem_primesLE hp'.1
      exact Finset.mem_Icc.mpr ⟨hpr.one_le, Nat.le_floor hp'.2⟩
    calc
      (∑ p ∈ low, w p) ≤
          ∑ p ∈ Finset.Icc 1 ⌊Real.sqrt n⌋₊,
            (p : ℝ) ^ (-(3 / 4 : ℝ)) := by
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun p _ _ ↦ Real.rpow_nonneg (by positivity) _)
      _ ≤ 4 * (⌊Real.sqrt n⌋₊ : ℝ) ^ (1 / 4 : ℝ) :=
        sum_Icc_rpow_neg_three_quarters_le _ hfloor
      _ ≤ 4 * (Real.sqrt n) ^ (1 / 4 : ℝ) := by
        gcongr
        exact Nat.floor_le (Real.sqrt_nonneg n)
      _ = 4 * (n : ℝ) ^ (1 / 8 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hnpos)]
        norm_num
  have hhigh_point (p : ℕ) (hp : p ∈ high) :
      w p ≤ (2 / Real.log n) * (Real.log p * w p) := by
    have hp' := Finset.mem_filter.mp hp
    have hpr : p.Prime := Nat.prime_of_mem_primesLE hp'.1
    have hpsqrt : Real.sqrt n < (p : ℝ) := lt_of_not_ge hp'.2
    have hsqrtpos : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
    have hlogp : Real.log (Real.sqrt n) ≤ Real.log p :=
      Real.log_le_log hsqrtpos hpsqrt.le
    have hhalf : Real.log (n : ℝ) / 2 ≤ Real.log p := by
      simpa [Real.log_sqrt hnpos.le] using hlogp
    have hw : 0 ≤ w p := Real.rpow_nonneg (by positivity) _
    have hfac : 1 ≤ (2 / Real.log n) * Real.log p := by
      rw [show (2 / Real.log n) * Real.log p =
        (2 * Real.log p) / Real.log n by ring, le_div_iff₀ hlogn]
      linarith
    calc
      w p = 1 * w p := by ring
      _ ≤ ((2 / Real.log n) * Real.log p) * w p :=
        mul_le_mul_of_nonneg_right hfac hw
      _ = (2 / Real.log n) * (Real.log p * w p) := by ring
  have hhigh : (∑ p ∈ high, w p) ≤
      8 * Real.log 4 * (n : ℝ) ^ (1 / 4 : ℝ) / Real.log n := by
    calc
      (∑ p ∈ high, w p) ≤
          ∑ p ∈ high, (2 / Real.log n) * (Real.log p * w p) := by
        exact Finset.sum_le_sum fun p hp ↦ hhigh_point p hp
      _ = (2 / Real.log n) *
          ∑ p ∈ high, (Real.log p * w p) := by rw [Finset.mul_sum]
      _ ≤ (2 / Real.log n) * primeLogThreeQuarterSum n := by
        apply mul_le_mul_of_nonneg_left
        · apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact Finset.filter_subset _ _
          · intro p hp _
            exact mul_nonneg (Real.log_natCast_nonneg p)
              (Real.rpow_nonneg (by positivity) _)
        · exact div_nonneg (by norm_num) hlogn.le
      _ ≤ (2 / Real.log n) *
          (4 * Real.log 4 * (n : ℝ) ^ (1 / 4 : ℝ)) := by
        gcongr
        exact primeLogThreeQuarterSum_le n (by omega)
      _ = 8 * Real.log 4 * (n : ℝ) ^ (1 / 4 : ℝ) / Real.log n := by
        field_simp
        ring
  have hsplit : primeThreeQuarterSum n =
      (∑ p ∈ low, w p) + ∑ p ∈ high, w p := by
    unfold primeThreeQuarterSum low high s
    exact (Finset.sum_filter_add_sum_filter_not (primesUpTo n)
      (fun p ↦ (p : ℝ) ≤ Real.sqrt n)
      (fun p ↦ (p : ℝ) ^ (-(3 / 4 : ℝ)))).symm
  rw [hsplit]
  exact add_le_add hlow hhigh

private lemma primeThreeQuarterSum_nonneg (n : ℕ) :
    0 ≤ primeThreeQuarterSum n := by
  unfold primeThreeQuarterSum
  exact Finset.sum_nonneg fun p _ ↦ Real.rpow_nonneg (by positivity) _

theorem primeThreeQuarterSum_isBigO_scale :
    primeThreeQuarterSum =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (1 / 4 : ℝ) / lambda n) := by
  let C : ℝ := 36 + 16 * Real.log 4
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hnpos : (0 : ℝ) < n := by positivity
  have hnone : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by
    exact_mod_cast (show 1 < n by omega))
  have hlogone : 1 ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hnpos]
    have hfour : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hexp : Real.exp 1 < 3 := Real.exp_one_lt_three
    linarith
  have hlam : lambda (n : ℝ) = 1 + Real.log (n : ℝ) := by
    unfold lambda
    rw [Real.log_mul (Real.exp_ne_zero 1) hnpos.ne', Real.log_exp]
  have hlampos : 0 < lambda (n : ℝ) := by rw [hlam]; linarith
  have hp8pos : 0 < (n : ℝ) ^ (1 / 8 : ℝ) :=
    Real.rpow_pos_of_pos hnpos _
  have hp4pos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_pos_of_pos hnpos _
  have hp8one : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
    have := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hnone
      (by norm_num : (0 : ℝ) ≤ 1 / 8)
    simpa using this
  have hlogpow : Real.log (n : ℝ) ≤
      8 * (n : ℝ) ^ (1 / 8 : ℝ) := by
    have h := Real.log_natCast_le_rpow_div n
      (by norm_num : (0 : ℝ) < 1 / 8)
    norm_num at h ⊢
    linarith
  have hlampow : lambda (n : ℝ) ≤
      9 * (n : ℝ) ^ (1 / 8 : ℝ) := by
    rw [hlam]
    linarith
  have hlamlog : lambda (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    rw [hlam]
    linarith
  have hp88 : (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) =
      (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hnpos]
    norm_num
  have hlow : 4 * (n : ℝ) ^ (1 / 8 : ℝ) ≤
      36 * ((n : ℝ) ^ (1 / 4 : ℝ) / lambda n) := by
    rw [show 36 * ((n : ℝ) ^ (1 / 4 : ℝ) / lambda n) =
      (36 * (n : ℝ) ^ (1 / 4 : ℝ)) / lambda n by ring]
    rw [le_div_iff₀ hlampos]
    calc
      4 * (n : ℝ) ^ (1 / 8 : ℝ) * lambda n ≤
          4 * (n : ℝ) ^ (1 / 8 : ℝ) *
            (9 * (n : ℝ) ^ (1 / 8 : ℝ)) := by
        gcongr
      _ = 36 * (n : ℝ) ^ (1 / 4 : ℝ) := by rw [← hp88]; ring
  have hinv : (1 : ℝ) / Real.log n ≤ 2 / lambda n := by
    rw [div_le_div_iff₀ hlogn hlampos]
    simpa using hlamlog
  have hhigh : 8 * Real.log 4 * (n : ℝ) ^ (1 / 4 : ℝ) / Real.log n ≤
      (16 * Real.log 4) * ((n : ℝ) ^ (1 / 4 : ℝ) / lambda n) := by
    have hcoef : 0 ≤ 8 * Real.log 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
    calc
      8 * Real.log 4 * (n : ℝ) ^ (1 / 4 : ℝ) / Real.log n =
          (8 * Real.log 4 * (n : ℝ) ^ (1 / 4 : ℝ)) *
            (1 / Real.log n) := by ring
      _ ≤ (8 * Real.log 4 * (n : ℝ) ^ (1 / 4 : ℝ)) *
            (2 / lambda n) := mul_le_mul_of_nonneg_left hinv hcoef
      _ = (16 * Real.log 4) *
            ((n : ℝ) ^ (1 / 4 : ℝ) / lambda n) := by ring
  have hscale : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ) / lambda n :=
    (div_pos hp4pos hlampos).le
  rw [Real.norm_of_nonneg (primeThreeQuarterSum_nonneg n),
    Real.norm_of_nonneg hscale]
  calc
    primeThreeQuarterSum n ≤
        4 * (n : ℝ) ^ (1 / 8 : ℝ) +
          8 * Real.log 4 * (n : ℝ) ^ (1 / 4 : ℝ) / Real.log n :=
      primeThreeQuarterSum_le_aux n hn
    _ ≤ 36 * ((n : ℝ) ^ (1 / 4 : ℝ) / lambda n) +
        (16 * Real.log 4) * ((n : ℝ) ^ (1 / 4 : ℝ) / lambda n) :=
      add_le_add hlow hhigh
    _ = C * ((n : ℝ) ^ (1 / 4 : ℝ) / lambda n) := by
      unfold C
      ring

end

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/BlockMajorant.lean` -/

/-!
# Set-independent dyadic block majorants for Erdős problem 888

This module contains the finite arithmetic functions shared by the block
encoding and the three analytic bridge modules.  Keeping them below the
assembly module avoids import cycles.
-/

/-- The set of all arithmetically possible cores at an ordered pair of
endpoint scales. -/
noncomputable def blockCoreCandidates (n i j : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun c ↦
    i ≤ j ∧ Squarefree c ∧ c * 2 ^ i * 2 ^ j ≤ n ∧
      ∀ r ∈ c.primeFactors, r < 2 ^ (i + 1)

@[simp] theorem mem_blockCoreCandidates {n i j c : ℕ} :
    c ∈ blockCoreCandidates n i j ↔
      1 ≤ c ∧ c ≤ n ∧ i ≤ j ∧ Squarefree c ∧
        c * 2 ^ i * 2 ^ j ≤ n ∧
          ∀ r ∈ c.primeFactors, r < 2 ^ (i + 1) := by
  simp [blockCoreCandidates, and_assoc]

theorem blockCoreCandidates_mono {n m i j : ℕ} (hnm : n ≤ m) :
    blockCoreCandidates n i j ⊆ blockCoreCandidates m i j := by
  intro c hc
  obtain ⟨hc1, hcn, hij, hsf, hsize, hsmooth⟩ :=
    mem_blockCoreCandidates.mp hc
  exact mem_blockCoreCandidates.mpr
    ⟨hc1, hcn.trans hnm, hij, hsf, hsize.trans hnm, hsmooth⟩

/-- The radical form of `x^(3/4)` used in the coloured KST estimate. -/
noncomputable def threeQuarterRoot (x : ℝ) : ℝ :=
  Real.sqrt (x * Real.sqrt x)

theorem threeQuarterRoot_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    threeQuarterRoot x ≤ threeQuarterRoot y := by
  unfold threeQuarterRoot
  apply Real.sqrt_le_sqrt
  exact mul_le_mul hxy (Real.sqrt_le_sqrt hxy) (Real.sqrt_nonneg _)
    (hx.trans hxy)

/-- Set-independent KST majorant for one ordered block. -/
noncomputable def universalBlockKSTBound (n i j : ℕ) : ℝ :=
  let T := ((blockCoreCandidates n i j).card : ℝ)
  let M := ((dyadicPrimeBlock i).card : ℝ)
  let N := ((dyadicPrimeBlock j).card : ℝ)
  2 * T * N + 2 * T * M * Real.sqrt N + 2 * threeQuarterRoot T * M * N

/-- The logarithmically bounded triangle containing every canonical block. -/
def triangularBlockIndices (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (Nat.log 2 n + 1)).product
    (Finset.range (Nat.log 2 n + 1))).filter fun ij ↦ ij.1 ≤ ij.2

@[simp] theorem mem_triangularBlockIndices {n i j : ℕ} :
    (i, j) ∈ triangularBlockIndices n ↔
      i < Nat.log 2 n + 1 ∧ j < Nat.log 2 n + 1 ∧ i ≤ j := by
  simp [triangularBlockIndices, and_assoc]

theorem triangularBlockIndices_mono {n m : ℕ} (hnm : n ≤ m) :
    triangularBlockIndices n ⊆ triangularBlockIndices m := by
  intro ij hij
  have h := mem_triangularBlockIndices.mp hij
  have hlog : Nat.log 2 n ≤ Nat.log 2 m := Nat.log_mono_right hnm
  exact mem_triangularBlockIndices.mpr ⟨by omega, by omega, h.2.2⟩

/-- The linear-in-`T` contribution `2 T N`. -/
noncomputable def universalCoreTerm (n : ℕ) : ℝ :=
  ∑ ij ∈ triangularBlockIndices n,
    2 * ((blockCoreCandidates n ij.1 ij.2).card : ℝ) *
      (dyadicPrimeBlock ij.2).card

/-- The mixed contribution `2 T M sqrt N`. -/
noncomputable def universalSmoothCoreTerm (n : ℕ) : ℝ :=
  ∑ ij ∈ triangularBlockIndices n,
    2 * ((blockCoreCandidates n ij.1 ij.2).card : ℝ) *
      (dyadicPrimeBlock ij.1).card *
        Real.sqrt ((dyadicPrimeBlock ij.2).card : ℝ)

/-- The three-quarter-root contribution `2 T^(3/4) M N`. -/
noncomputable def universalRectangleTerm (n : ℕ) : ℝ :=
  ∑ ij ∈ triangularBlockIndices n,
    2 * threeQuarterRoot ((blockCoreCandidates n ij.1 ij.2).card : ℝ) *
      (dyadicPrimeBlock ij.1).card * (dyadicPrimeBlock ij.2).card

noncomputable def universalNonexceptionalTerm (n : ℕ) : ℝ :=
  universalCoreTerm n + universalSmoothCoreTerm n + universalRectangleTerm n

theorem sum_universalBlockKSTBound_eq (n : ℕ) :
    (∑ ij ∈ triangularBlockIndices n,
      universalBlockKSTBound n ij.1 ij.2) = universalNonexceptionalTerm n := by
  simp only [universalBlockKSTBound, universalNonexceptionalTerm,
    universalCoreTerm, universalSmoothCoreTerm, universalRectangleTerm]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

theorem universalBlockKSTBound_nonneg (n i j : ℕ) :
    0 ≤ universalBlockKSTBound n i j := by
  unfold universalBlockKSTBound
  dsimp
  have hroot : 0 ≤ threeQuarterRoot
      ((blockCoreCandidates n i j).card : ℝ) := Real.sqrt_nonneg _
  positivity

theorem universalCoreTerm_nonneg (n : ℕ) : 0 ≤ universalCoreTerm n := by
  exact Finset.sum_nonneg fun ij hij ↦
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem universalSmoothCoreTerm_nonneg (n : ℕ) :
    0 ≤ universalSmoothCoreTerm n := by
  exact Finset.sum_nonneg fun ij hij ↦
    mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _))
      (Real.sqrt_nonneg _)

theorem universalRectangleTerm_nonneg (n : ℕ) :
    0 ≤ universalRectangleTerm n := by
  exact Finset.sum_nonneg fun ij hij ↦
    mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)

theorem monotone_universalRectangleTerm : Monotone universalRectangleTerm := by
  intro n m hnm
  unfold universalRectangleTerm
  calc
    (∑ ij ∈ triangularBlockIndices n,
        2 * threeQuarterRoot
            ((blockCoreCandidates n ij.1 ij.2).card : ℝ) *
          (dyadicPrimeBlock ij.1).card * (dyadicPrimeBlock ij.2).card) ≤
        ∑ ij ∈ triangularBlockIndices n,
          2 * threeQuarterRoot
              ((blockCoreCandidates m ij.1 ij.2).card : ℝ) *
            (dyadicPrimeBlock ij.1).card * (dyadicPrimeBlock ij.2).card := by
      apply Finset.sum_le_sum
      intro ij hij
      have hcard := Finset.card_le_card
        (blockCoreCandidates_mono (i := ij.1) (j := ij.2) hnm)
      have hcardR : ((blockCoreCandidates n ij.1 ij.2).card : ℝ) ≤
          (blockCoreCandidates m ij.1 ij.2).card := by exact_mod_cast hcard
      have hroot := threeQuarterRoot_mono (Nat.cast_nonneg _) hcardR
      gcongr
    _ ≤ ∑ ij ∈ triangularBlockIndices m,
          2 * threeQuarterRoot
              ((blockCoreCandidates m ij.1 ij.2).card : ℝ) *
            (dyadicPrimeBlock ij.1).card * (dyadicPrimeBlock ij.2).card := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (triangularBlockIndices_mono hnm)
      intro ij hij hnot
      exact mul_nonneg
        (mul_nonneg
          (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
          (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/ColoredGraph.lean` -/

/-!
# Coloured finite bipartite graphs

This file supplies the finite graph estimate used in the proof of Erdős
problem 888.  A graph is represented by a relation between two finite types.
All counting functions take values in `ℝ`; their summands are zero-one
indicators, so they are definitionally the usual edge, two-path, and ordered
rectangle counts (the ordered rectangle count is four times the unlabelled
one).
-/

namespace ColoredGraph

noncomputable section

attribute [local instance] Classical.propDecidable

universe u v w

/-- A finite bipartite graph, presented as its adjacency relation. -/
abbrev BipartiteGraph (L : Type u) (R : Type v) := L → R → Prop

variable {L : Type u} {R : Type v} [Fintype L] [Fintype R]

/-- The zero-one real indicator of an edge. -/
def edgeIndicator (G : BipartiteGraph L R) (x : L) (y : R) : ℝ :=
  if G x y then 1 else 0

/-- Number of edges, viewed as a real number. -/
def edgeCount (G : BipartiteGraph L R) : ℝ :=
  ∑ y : R, ∑ x : L, edgeIndicator G x y

/-- Degree of a right vertex. -/
def rightDegree (G : BipartiteGraph L R) (y : R) : ℝ :=
  ∑ x : L, edgeIndicator G x y

/-- Common right degree of two left vertices. -/
def codegree (G : BipartiteGraph L R) (x x' : L) : ℝ :=
  ∑ y : R, edgeIndicator G x y * edgeIndicator G x' y

/-- Ordered length-two paths with distinct left endpoints. -/
def twoPathCount (G : BipartiteGraph L R) : ℝ :=
  ∑ x : L, ∑ x' : L, if x = x' then 0 else codegree G x x'

/-- Ordered `2 × 2` rectangles.  Each unlabelled rectangle is counted four times. -/
def rectangleCount (G : BipartiteGraph L R) : ℝ :=
  ∑ x : L, ∑ x' : L, if x = x' then 0 else
    ∑ y : R, ∑ y' : R, if y = y' then 0 else
      edgeIndicator G x y * edgeIndicator G x' y *
        edgeIndicator G x y' * edgeIndicator G x' y'

@[simp] lemma edgeIndicator_nonneg (G : BipartiteGraph L R) (x : L) (y : R) :
    0 ≤ edgeIndicator G x y := by
  by_cases h : G x y <;> simp [edgeIndicator, h]

@[simp] lemma edgeIndicator_sq (G : BipartiteGraph L R) (x : L) (y : R) :
    edgeIndicator G x y * edgeIndicator G x y = edgeIndicator G x y := by
  simp [edgeIndicator]

lemma rightDegree_nonneg (G : BipartiteGraph L R) (y : R) :
    0 ≤ rightDegree G y := by
  exact Finset.sum_nonneg fun _ _ ↦ edgeIndicator_nonneg G _ _

lemma codegree_nonneg (G : BipartiteGraph L R) (x x' : L) :
    0 ≤ codegree G x x' := by
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (edgeIndicator_nonneg G _ _)
    (edgeIndicator_nonneg G _ _)

lemma edgeCount_nonneg (G : BipartiteGraph L R) : 0 ≤ edgeCount G := by
  exact Finset.sum_nonneg fun _ _ ↦ rightDegree_nonneg G _

lemma twoPathCount_nonneg (G : BipartiteGraph L R) : 0 ≤ twoPathCount G := by
  apply Finset.sum_nonneg
  intro x hx
  apply Finset.sum_nonneg
  intro x' hx'
  split_ifs
  · exact le_rfl
  · exact codegree_nonneg G x x'

lemma rectangleCount_nonneg (G : BipartiteGraph L R) : 0 ≤ rectangleCount G := by
  apply Finset.sum_nonneg
  intro x hx
  apply Finset.sum_nonneg
  intro x' hx'
  split_ifs
  · exact le_rfl
  · apply Finset.sum_nonneg
    intro y hy
    apply Finset.sum_nonneg
    intro y' hy'
    split_ifs
    · exact le_rfl
    · exact mul_nonneg
        (mul_nonneg
          (mul_nonneg (edgeIndicator_nonneg G _ _) (edgeIndicator_nonneg G _ _))
          (edgeIndicator_nonneg G _ _))
        (edgeIndicator_nonneg G _ _)

lemma edgeCount_eq_sum_rightDegree (G : BipartiteGraph L R) :
    edgeCount G = ∑ y : R, rightDegree G y := by
  rfl

/-! The next two identities are the exact double-counting core of KST. -/

private lemma rightDegree_sq (G : BipartiteGraph L R) (y : R) :
    (rightDegree G y) ^ 2 = rightDegree G y +
      ∑ x : L, ∑ x' : L, if x = x' then 0 else
        edgeIndicator G x y * edgeIndicator G x' y := by
  classical
  simp only [rightDegree, pow_two]
  rw [Finset.sum_mul_sum]
  calc
    (∑ x : L, ∑ x' : L, edgeIndicator G x y * edgeIndicator G x' y) =
        ∑ x : L, ∑ x' : L,
          ((if x = x' then edgeIndicator G x y else 0) +
            (if x = x' then 0 else edgeIndicator G x y * edgeIndicator G x' y)) := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro x' hx'
      by_cases h : x = x'
      · subst x'
        simp [edgeIndicator_sq]
      · simp [h]
    _ = ∑ x : L, (edgeIndicator G x y +
          ∑ x' : L, if x = x' then 0 else
            edgeIndicator G x y * edgeIndicator G x' y) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_add_distrib]
      simp
    _ = _ := by rw [Finset.sum_add_distrib]

lemma sum_rightDegree_sq (G : BipartiteGraph L R) :
    (∑ y : R, (rightDegree G y) ^ 2) = edgeCount G + twoPathCount G := by
  classical
  simp_rw [rightDegree_sq]
  rw [Finset.sum_add_distrib]
  congr 1
  simp only [twoPathCount, codegree]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x' hx'
  by_cases h : x = x' <;> simp [h]

private lemma codegree_sq (G : BipartiteGraph L R) (x x' : L) :
    (codegree G x x') ^ 2 = codegree G x x' +
      ∑ y : R, ∑ y' : R, if y = y' then 0 else
        edgeIndicator G x y * edgeIndicator G x' y *
          edgeIndicator G x y' * edgeIndicator G x' y' := by
  classical
  simp only [codegree, pow_two]
  rw [Finset.sum_mul_sum]
  calc
    (∑ y : R, ∑ y' : R,
        (edgeIndicator G x y * edgeIndicator G x' y) *
          (edgeIndicator G x y' * edgeIndicator G x' y')) =
      ∑ y : R, ∑ y' : R,
        ((if y = y' then edgeIndicator G x y * edgeIndicator G x' y else 0) +
         (if y = y' then 0 else edgeIndicator G x y * edgeIndicator G x' y *
          edgeIndicator G x y' * edgeIndicator G x' y')) := by
      apply Finset.sum_congr rfl
      intro y hy
      apply Finset.sum_congr rfl
      intro y' hy'
      by_cases h : y = y'
      · subst y'
        by_cases hxy : G x y <;> by_cases hx'y : G x' y <;>
          simp [edgeIndicator, hxy, hx'y]
      · simp [h]
        ring
    _ = ∑ y : R, (edgeIndicator G x y * edgeIndicator G x' y +
        ∑ y' : R, if y = y' then 0 else edgeIndicator G x y * edgeIndicator G x' y *
          edgeIndicator G x y' * edgeIndicator G x' y') := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.sum_add_distrib]
      simp
    _ = _ := by rw [Finset.sum_add_distrib]

lemma sum_codegree_sq_offDiagonal (G : BipartiteGraph L R) :
    (∑ x : L, ∑ x' : L, if x = x' then 0 else (codegree G x x') ^ 2) =
      twoPathCount G + rectangleCount G := by
  classical
  simp only [twoPathCount, rectangleCount]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x' hx'
  by_cases hxx : x = x'
  · simp [hxx]
  · simp only [hxx, ↓reduceIte, codegree_sq]

/-- First Cauchy--Schwarz step: edges are controlled by right degrees and
ordered two-paths. -/
lemma edgeCount_sq_le (G : BipartiteGraph L R) :
    (edgeCount G) ^ 2 ≤ (Fintype.card R : ℝ) *
      (edgeCount G + twoPathCount G) := by
  rw [edgeCount_eq_sum_rightDegree]
  calc
    (∑ y : R, rightDegree G y) ^ 2 ≤ (Fintype.card R : ℝ) *
        ∑ y : R, (rightDegree G y) ^ 2 := by
      simpa using
        (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset R))
          (f := rightDegree G))
    _ = _ := by rw [sum_rightDegree_sq, edgeCount_eq_sum_rightDegree]

/-- Second Cauchy--Schwarz step: two-paths are controlled by rectangles. -/
lemma twoPathCount_sq_le (G : BipartiteGraph L R) :
    (twoPathCount G) ^ 2 ≤ (Fintype.card L : ℝ) ^ 2 *
      (twoPathCount G + rectangleCount G) := by
  let f : L × L → ℝ := fun z ↦
    if z.1 = z.2 then 0 else codegree G z.1 z.2
  have hcs := sq_sum_le_card_mul_sum_sq
    (s := (Finset.univ : Finset (L × L))) (f := f)
  have hsum : (∑ z : L × L, f z) = twoPathCount G := by
    simp only [f, twoPathCount, Fintype.sum_prod_type]
  have hsumsq : (∑ z : L × L, (f z) ^ 2) =
      twoPathCount G + rectangleCount G := by
    simp only [f, Fintype.sum_prod_type]
    simpa only [ite_pow, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
      sum_codegree_sq_offDiagonal G
  rw [hsum, hsumsq] at hcs
  simpa [Fintype.card_prod, Nat.cast_mul, pow_two] using hcs

/-! ### The analytic extraction of fourth roots -/

/-- A convenient explicit extraction of the two quadratic estimates in the
Kővári--Sós--Turán argument.  Keeping it separate from the counting makes
the constants and all degenerate terms completely transparent. -/
lemma kst_numeric {E S Q M N : ℝ}
    (hE : 0 ≤ E) (hS : 0 ≤ S) (hQ : 0 ≤ Q) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hES : E ^ 2 ≤ N * (E + S))
    (hSQ : S ^ 2 ≤ M ^ 2 * (S + Q)) :
    E ≤ 2 * N + 2 * M * Real.sqrt N +
      2 * Real.sqrt (M * N) * Real.sqrt (Real.sqrt Q) := by
  have hsN : 0 ≤ Real.sqrt N := Real.sqrt_nonneg N
  have hsMN : 0 ≤ Real.sqrt (M * N) := Real.sqrt_nonneg (M * N)
  have hsQ : 0 ≤ Real.sqrt Q := Real.sqrt_nonneg Q
  have hssQ : 0 ≤ Real.sqrt (Real.sqrt Q) := Real.sqrt_nonneg (Real.sqrt Q)
  have hsN_sq : (Real.sqrt N) ^ 2 = N := Real.sq_sqrt hN
  have hsMN_sq : (Real.sqrt (M * N)) ^ 2 = M * N :=
    Real.sq_sqrt (mul_nonneg hM hN)
  have hsQ_sq : (Real.sqrt Q) ^ 2 = Q := Real.sq_sqrt hQ
  have hssQ_sq : (Real.sqrt (Real.sqrt Q)) ^ 2 = Real.sqrt Q :=
    Real.sq_sqrt hsQ
  by_cases hsmallE : E ≤ 2 * N
  · nlinarith
  have hE_two : 2 * N < E := lt_of_not_ge hsmallE
  have hES' : E ^ 2 ≤ 2 * N * S := by
    nlinarith [mul_nonneg hN hE]
  by_cases hsmallS : S ≤ 2 * M ^ 2
  · have hEroot : E ≤ 2 * M * Real.sqrt N := by
      have hNS := mul_le_mul_of_nonneg_left hsmallS hN
      have hsq : E ^ 2 ≤ (2 * M * Real.sqrt N) ^ 2 := by
        nlinarith [hES', hNS]
      exact (sq_le_sq₀ hE (mul_nonneg (mul_nonneg (by positivity) hM) hsN)).mp hsq
    nlinarith [mul_nonneg hsMN hssQ]
  · have hS_two : 2 * M ^ 2 < S := lt_of_not_ge hsmallS
    have hSQ' : S ^ 2 ≤ 2 * M ^ 2 * Q := by
      nlinarith [mul_nonneg (sq_nonneg M) hS]
    have hSroot : S ≤ 2 * M * Real.sqrt Q := by
      have hsq : S ^ 2 ≤ (2 * M * Real.sqrt Q) ^ 2 := by
        nlinarith [mul_nonneg (sq_nonneg M) hQ]
      exact (sq_le_sq₀ hS (mul_nonneg (mul_nonneg (by positivity) hM) hsQ)).mp hsq
    have hEroot : E ≤ 2 * Real.sqrt (M * N) * Real.sqrt (Real.sqrt Q) := by
      have hNS := mul_le_mul_of_nonneg_left hSroot hN
      have hsq : E ^ 2 ≤
          (2 * Real.sqrt (M * N) * Real.sqrt (Real.sqrt Q)) ^ 2 := by
        nlinarith [hES', hNS]
      exact (sq_le_sq₀ hE
        (mul_nonneg (mul_nonneg (by positivity) hsMN) hssQ)).mp hsq
    nlinarith [mul_nonneg hM hsN]

/-- Rectangle supersaturation / KST with explicit constant `2`, for the
ordered rectangle convention of this file. -/
theorem edgeCount_le (G : BipartiteGraph L R) :
    edgeCount G ≤ 2 * (Fintype.card R : ℝ) +
      2 * (Fintype.card L : ℝ) * Real.sqrt (Fintype.card R : ℝ) +
      2 * Real.sqrt ((Fintype.card L : ℝ) * Fintype.card R) *
        Real.sqrt (Real.sqrt (rectangleCount G)) := by
  apply kst_numeric (hE := edgeCount_nonneg G) (hS := twoPathCount_nonneg G)
    (hQ := rectangleCount_nonneg G) (hM := Nat.cast_nonneg _) (hN := Nat.cast_nonneg _)
    (edgeCount_sq_le G)
  exact twoPathCount_sq_le G

/-! ### Coloured rectangles -/

/-- A specified ordered quadruple is a genuine rectangle in `G`. -/
def ContainsRectangle (G : BipartiteGraph L R) (x x' : L) (y y' : R) : Prop :=
  x ≠ x' ∧ y ≠ y' ∧ G x y ∧ G x' y ∧ G x y' ∧ G x' y'

/-- Indicator of a specified ordered rectangle. -/
def rectangleIndicator (G : BipartiteGraph L R) (x x' : L) (y y' : R) : ℝ :=
  if ContainsRectangle G x x' y y' then 1 else 0

lemma rectangleCount_eq_sum_indicator (G : BipartiteGraph L R) :
    rectangleCount G =
      ∑ x : L, ∑ x' : L, ∑ y : R, ∑ y' : R,
        rectangleIndicator G x x' y y' := by
  classical
  simp only [rectangleCount]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro x' hx'
  by_cases hxx : x = x'
  · simp [hxx, rectangleIndicator, ContainsRectangle]
  simp only [hxx, ↓reduceIte]
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro y' hy'
  simp only [rectangleIndicator, ContainsRectangle]
  by_cases hyy : y = y'
  · simp [hyy]
  by_cases h1 : G x y <;> by_cases h2 : G x' y <;>
    by_cases h3 : G x y' <;> by_cases h4 : G x' y' <;>
    simp [hxx, hyy, h1, h2, h3, h4, edgeIndicator]

/-- Distinct colors never contain the same ordered rectangle. -/
def NoRepeatedRectangle {Γ : Type w} [Fintype Γ]
    (G : Γ → BipartiteGraph L R) : Prop :=
  ∀ γ δ, γ ≠ δ → ∀ x x' y y',
    ContainsRectangle (G γ) x x' y y' → ¬ ContainsRectangle (G δ) x x' y y'

variable {Γ : Type w} [Fintype Γ]

private lemma sum_rectangleIndicator_le_one (G : Γ → BipartiteGraph L R)
    (hG : NoRepeatedRectangle G) (x x' : L) (y y' : R) :
    (∑ γ : Γ, rectangleIndicator (G γ) x x' y y') ≤ 1 := by
  classical
  let s : Finset Γ := Finset.univ.filter fun γ ↦ ContainsRectangle (G γ) x x' y y'
  have hs : s.card ≤ 1 := Finset.card_le_one.mpr (by
    intro γ hγ δ hδ
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hγ hδ
    by_contra hne
    exact (hG γ δ hne x x' y y' hγ) hδ)
  have hsum : (∑ γ : Γ, rectangleIndicator (G γ) x x' y y') = (s.card : ℝ) := by
    simp [rectangleIndicator, s]
  rw [hsum]
  exact_mod_cast hs

/-- Under the no-repetition hypothesis, the total ordered rectangle count is
at most the number of ordered quadruples. -/
theorem sum_rectangleCount_le (G : Γ → BipartiteGraph L R)
    (hG : NoRepeatedRectangle G) :
    (∑ γ : Γ, rectangleCount (G γ)) ≤
      (Fintype.card L : ℝ) ^ 2 * (Fintype.card R : ℝ) ^ 2 := by
  simp_rw [rectangleCount_eq_sum_indicator]
  calc
    (∑ γ : Γ, ∑ x : L, ∑ x' : L, ∑ y : R, ∑ y' : R,
        rectangleIndicator (G γ) x x' y y') =
      ∑ x : L, ∑ x' : L, ∑ y : R, ∑ y' : R, ∑ γ : Γ,
        rectangleIndicator (G γ) x x' y y' := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x' hx'
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.sum_comm]
    _ ≤ ∑ _x : L, ∑ _x' : L, ∑ _y : R, ∑ _y' : R, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro x hx
      apply Finset.sum_le_sum
      intro x' hx'
      apply Finset.sum_le_sum
      intro y hy
      apply Finset.sum_le_sum
      intro y' hy'
      exact sum_rectangleIndicator_le_one G hG x x' y y'
    _ = _ := by
      simp [pow_two]
      ring

/-- Finite Hölder at exponent four, in the nested-square-root form used by
the colored KST estimate. -/
lemma sum_sqrt_sqrt_le (f : Γ → ℝ) (hf : ∀ γ, 0 ≤ f γ) :
    (∑ γ : Γ, Real.sqrt (Real.sqrt (f γ))) ≤
      Real.sqrt ((Fintype.card Γ : ℝ) *
        Real.sqrt ((Fintype.card Γ : ℝ) * ∑ γ : Γ, f γ)) := by
  let a : Γ → ℝ := fun γ ↦ Real.sqrt (Real.sqrt (f γ))
  let A : ℝ := ∑ γ : Γ, a γ
  let T : ℝ := Fintype.card Γ
  let Q : ℝ := ∑ γ : Γ, f γ
  let B : ℝ := Real.sqrt (T * Real.sqrt (T * Q))
  have ha : ∀ γ, 0 ≤ a γ := fun γ ↦ Real.sqrt_nonneg _
  have hA : 0 ≤ A := Finset.sum_nonneg fun γ _ ↦ ha γ
  have hT : 0 ≤ T := by simp [T]
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun γ _ ↦ hf γ
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have ha4 : ∀ γ, (a γ) ^ 4 = f γ := by
    intro γ
    have h1 : (Real.sqrt (f γ)) ^ 2 = f γ := Real.sq_sqrt (hf γ)
    have h2 : (Real.sqrt (Real.sqrt (f γ))) ^ 2 = Real.sqrt (f γ) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    simp only [a]
    calc
      (Real.sqrt (Real.sqrt (f γ))) ^ 4 =
          ((Real.sqrt (Real.sqrt (f γ))) ^ 2) ^ 2 := by ring
      _ = _ := by rw [h2, h1]
  have hp := pow_sum_le_card_mul_sum_pow
    (s := (Finset.univ : Finset Γ)) (f := a) (fun γ _ ↦ ha γ) 3
  have hp' : A ^ 4 ≤ T ^ 3 * Q := by
    simpa only [A, T, Q, Nat.reduceAdd, Finset.card_univ, ha4] using hp
  have hTQ : 0 ≤ T * Q := mul_nonneg hT hQ
  have hTsqrt : 0 ≤ T * Real.sqrt (T * Q) :=
    mul_nonneg hT (Real.sqrt_nonneg _)
  have hinner : (Real.sqrt (T * Q)) ^ 2 = T * Q := Real.sq_sqrt hTQ
  have houter : B ^ 2 = T * Real.sqrt (T * Q) := by
    simp only [B]
    exact Real.sq_sqrt hTsqrt
  have hB4 : B ^ 4 = T ^ 3 * Q := by
    calc
      B ^ 4 = (B ^ 2) ^ 2 := by ring
      _ = (T * Real.sqrt (T * Q)) ^ 2 := by rw [houter]
      _ = T ^ 3 * Q := by rw [mul_pow, hinner]; ring
  have hfour : A ^ 4 ≤ B ^ 4 := by rwa [hB4]
  have hsq : A ^ 2 ≤ B ^ 2 := by
    apply (sq_le_sq₀ (sq_nonneg A) (sq_nonneg B)).mp
    calc
      (A ^ 2) ^ 2 = A ^ 4 := by ring
      _ ≤ B ^ 4 := hfour
      _ = (B ^ 2) ^ 2 := by ring
  have hAB : A ≤ B := (sq_le_sq₀ hA hB).mp hsq
  simpa only [A, B, T, Q, a] using hAB

/-- Colored KST / rectangle supersaturation.  The first two terms are the
degenerate contribution.  The final nested square root is exactly
`T^(3/4) M N`, written without real powers; thus this is the explicit-constant
version of Lemma 6.2 in the mathematical write-up. -/
theorem sum_edgeCount_le (G : Γ → BipartiteGraph L R)
    (hG : NoRepeatedRectangle G) :
    (∑ γ : Γ, edgeCount (G γ)) ≤
      2 * (Fintype.card Γ : ℝ) * Fintype.card R +
      2 * (Fintype.card Γ : ℝ) * Fintype.card L *
        Real.sqrt (Fintype.card R : ℝ) +
      2 * Real.sqrt ((Fintype.card L : ℝ) * Fintype.card R) *
        Real.sqrt ((Fintype.card Γ : ℝ) *
          Real.sqrt ((Fintype.card Γ : ℝ) *
            (Fintype.card L : ℝ) ^ 2 * (Fintype.card R : ℝ) ^ 2)) := by
  let T : ℝ := Fintype.card Γ
  let M : ℝ := Fintype.card L
  let N : ℝ := Fintype.card R
  let C : ℝ := 2 * Real.sqrt (M * N)
  let D : ℝ := 2 * N + 2 * M * Real.sqrt N
  let Q : Γ → ℝ := fun γ ↦ rectangleCount (G γ)
  have hT : 0 ≤ T := by simp [T]
  have hC : 0 ≤ C := by positivity
  have hsum : (∑ γ : Γ, edgeCount (G γ)) ≤
      T * D + C * ∑ γ : Γ, Real.sqrt (Real.sqrt (Q γ)) := by
    calc
      (∑ γ : Γ, edgeCount (G γ)) ≤
          ∑ γ : Γ, (D + C * Real.sqrt (Real.sqrt (Q γ))) := by
        apply Finset.sum_le_sum
        intro γ hγ
        simpa only [D, C, M, N, Q, add_assoc] using edgeCount_le (G γ)
      _ = T * D + C * ∑ γ : Γ, Real.sqrt (Real.sqrt (Q γ)) := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum, Finset.card_univ]
        simp only [T]
  have hholder : (∑ γ : Γ, Real.sqrt (Real.sqrt (Q γ))) ≤
      Real.sqrt (T * Real.sqrt (T * ∑ γ : Γ, Q γ)) := by
    simpa only [T, Q] using
      sum_sqrt_sqrt_le Q (fun γ ↦ rectangleCount_nonneg (G γ))
  have hrect : (∑ γ : Γ, Q γ) ≤ M ^ 2 * N ^ 2 := by
    simpa only [Q, M, N] using sum_rectangleCount_le G hG
  have hinner : T * (∑ γ : Γ, Q γ) ≤ T * (M ^ 2 * N ^ 2) :=
    mul_le_mul_of_nonneg_left hrect hT
  have hsqrtInner : Real.sqrt (T * ∑ γ : Γ, Q γ) ≤
      Real.sqrt (T * (M ^ 2 * N ^ 2)) := Real.sqrt_le_sqrt hinner
  have houter : T * Real.sqrt (T * ∑ γ : Γ, Q γ) ≤
      T * Real.sqrt (T * (M ^ 2 * N ^ 2)) :=
    mul_le_mul_of_nonneg_left hsqrtInner hT
  have hnested : Real.sqrt (T * Real.sqrt (T * ∑ γ : Γ, Q γ)) ≤
      Real.sqrt (T * Real.sqrt (T * (M ^ 2 * N ^ 2))) := Real.sqrt_le_sqrt houter
  calc
    (∑ γ : Γ, edgeCount (G γ)) ≤
        T * D + C * ∑ γ : Γ, Real.sqrt (Real.sqrt (Q γ)) := hsum
    _ ≤ T * D + C * Real.sqrt (T * Real.sqrt (T * ∑ γ : Γ, Q γ)) := by
      gcongr
    _ ≤ T * D + C * Real.sqrt (T * Real.sqrt (T * (M ^ 2 * N ^ 2))) := by
      gcongr
    _ = _ := by
      simp only [T, M, N, C, D]
      ring

end
end ColoredGraph

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/Asymptotic.lean` -/

section
/-!
# Asymptotic bookkeeping for Erdős Problem 888

This file contains the elementary analytic interface used to assemble the
upper and lower estimates.  In particular, it turns eventual inequalities
between nonnegative real-valued functions into Mathlib's `IsBigO` and
`IsTheta` relations, proves that the comparison scale tends to infinity,
and records that taking a natural floor does not change this scale up to a
constant factor.
-/

open Filter
open scoped Topology

/-! ## Assembling Landau estimates from inequalities -/

/-- An eventual pointwise upper bound between nonnegative real-valued
functions gives the corresponding big-O estimate. -/
theorem isBigO_of_eventually_nonneg_le {α : Type*} {l : Filter α}
    {f g : α → ℝ} {C : ℝ} (_hC : 0 < C)
    (hf : ∀ᶠ x in l, 0 ≤ f x) (hg : ∀ᶠ x in l, 0 ≤ g x)
    (hfg : ∀ᶠ x in l, f x ≤ C * g x) :
    f =O[l] g := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [hf, hg, hfg] with x hfx hgx hfgx
  rw [Real.norm_of_nonneg hfx, Real.norm_of_nonneg hgx]
  exact hfgx

/-! ## Growth and elementary comparisons for `scale` -/

/-- The quotient `n / log n` tends to infinity along the natural numbers. -/
private theorem natCast_div_log_tendsto_atTop :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log n) atTop atTop := by
  have hzero :
      Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < Real.log (n : ℝ) / (n : ℝ) := by
    filter_upwards
      [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_gt_atTop (0 : ℝ)),
       tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (0 : ℝ))]
      with n hlog hn
    exact div_pos hlog hn
  have hwithin :
      Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hzero, hpos⟩
  have hinv := hwithin.inv_tendsto_nhdsGT_zero
  change Tendsto
    (fun n : ℕ ↦ (Real.log (n : ℝ) / (n : ℝ))⁻¹) atTop atTop at hinv
  simpa only [inv_div] using hinv

/-- The comparison scale `n log log n / log n` tends to infinity. -/
theorem scale_tendsto_atTop : Tendsto scale atTop atTop := by
  have hloglog : Tendsto (fun n : ℕ ↦ Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hprod := natCast_div_log_tendsto_atTop.atTop_mul_atTop₀ hloglog
  change Tendsto
    (fun n : ℕ ↦ (n : ℝ) * Real.log (Real.log n) / Real.log n) atTop atTop
  convert hprod using 1
  funext n
  ring

/-! ## Harmonic sums and logarithmic growth -/

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/SmoothCore.lean` -/

/-!
# Smooth squarefree cores for Erdős Problem 888

This module isolates the Rankin-trick estimate used for the `S₃` term.  The
set `smoothCoreSet n X` consists of the squarefree positive integers `c`
which satisfy `c X² ≤ n` and whose prime factors are all below `2X`.

The main algebraic result is `T0_rankin`: with exponent `3/4`, the cardinality
of this set is bounded by the Rankin scale times the finite Euler product over
primes below `2X`.  Everything in this file is finite; in particular no
convergence or infinite Euler-product statement is hidden in the definition.
-/

/-- The smooth squarefree cores occurring after the `Y`-sum in the `S₃`
estimate.  Writing the size condition as `c * X ^ 2 ≤ n` avoids all floor
rounding. -/
def smoothCoreSet (n X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun c ↦
    Squarefree c ∧ c * X ^ 2 ≤ n ∧ ∀ p ∈ c.primeFactors, p < 2 * X

/-- The counting function denoted `T₀(X)` in the paper (with the ambient
parameter `n` made explicit). -/
def T0 (n X : ℕ) : ℕ :=
  (smoothCoreSet n X).card

theorem mem_smoothCoreSet {n X c : ℕ} :
    c ∈ smoothCoreSet n X ↔
      1 ≤ c ∧ c ≤ n ∧ Squarefree c ∧ c * X ^ 2 ≤ n ∧
        ∀ p ∈ c.primeFactors, p < 2 * X := by
  simp [smoothCoreSet, and_assoc]

theorem smoothCoreSet_pos {n X c : ℕ} (hc : c ∈ smoothCoreSet n X) :
    0 < c := by
  exact (mem_smoothCoreSet.mp hc).1

theorem smoothCoreSet_squarefree {n X c : ℕ}
    (hc : c ∈ smoothCoreSet n X) : Squarefree c :=
  (mem_smoothCoreSet.mp hc).2.2.1

theorem smoothCoreSet_size {n X c : ℕ} (hc : c ∈ smoothCoreSet n X) :
    c * X ^ 2 ≤ n :=
  (mem_smoothCoreSet.mp hc).2.2.2.1

theorem smoothCoreSet_primeFactor_lt {n X c p : ℕ}
    (hc : c ∈ smoothCoreSet n X) (hp : p ∈ c.primeFactors) :
    p < 2 * X :=
  (mem_smoothCoreSet.mp hc).2.2.2.2 p hp

/-- The finite Euler product which occurs in Rankin's trick. -/
noncomputable def rankinMoment (X : ℕ) : ℝ :=
  ∏ p ∈ (2 * X).primesBelow, (1 + (p : ℝ) ^ (-(3 / 4 : ℝ)))

/-- The Rankin scale `(n / X²)^(3/4)`. -/
noncomputable def rankinScale (n X : ℕ) : ℝ :=
  ((n : ℝ) / (X : ℝ) ^ 2) ^ (3 / 4 : ℝ)

/-- Logarithm of the Rankin Euler-product majorant. -/
noncomputable def rankinPrimeSum (X : ℕ) : ℝ :=
  ∑ p ∈ (2 * X).primesBelow, (p : ℝ) ^ (-(3 / 4 : ℝ))

/-- The finite Euler product is bounded by the exponential of its linear
prime sum, using `1 + u ≤ exp u` term by term. -/
theorem rankinMoment_le_exp_primeSum (X : ℕ) :
    rankinMoment X ≤ Real.exp (rankinPrimeSum X) := by
  classical
  rw [rankinMoment, rankinPrimeSum, Real.exp_sum]
  apply Finset.prod_le_prod
  · intro p hp
    positivity
  · intro p hp
    simpa [add_comm] using
      Real.add_one_le_exp ((p : ℝ) ^ (-(3 / 4 : ℝ)))

/-- Comparison with the inclusive prime sum from `PrimeEstimates`. -/
theorem rankinPrimeSum_le_primeThreeQuarterSum (X : ℕ) :
    rankinPrimeSum X ≤ primeThreeQuarterSum (2 * X) := by
  classical
  unfold rankinPrimeSum primeThreeQuarterSum
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    rw [Nat.mem_primesBelow] at hp
    rw [mem_primesUpTo]
    exact ⟨hp.2, hp.1.le⟩
  · intro p hp hnot
    positivity

theorem primeThreeQuarterSum_mono {m n : ℕ} (hmn : m ≤ n) :
    primeThreeQuarterSum m ≤ primeThreeQuarterSum n := by
  classical
  unfold primeThreeQuarterSum
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    rw [mem_primesUpTo] at hp ⊢
    exact ⟨hp.1, hp.2.trans hmn⟩
  · intro p hp hnot
    positivity

/-- Natural cutoff corresponding to `(log n)^4`. -/
noncomputable def logFourthThreshold (n : ℕ) : ℕ :=
  ⌊(Real.log (n : ℝ)) ^ 4⌋₊

theorem logFourthThreshold_tendsto_atTop :
    Filter.Tendsto logFourthThreshold Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  have hlog := (Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (max 1 (B : ℝ))
  filter_upwards [hlog] with n hn
  apply Nat.le_floor
  have hB : (B : ℝ) ≤ Real.log (n : ℝ) :=
    (le_max_right (1 : ℝ) B).trans hn
  have hlogOne : 1 ≤ Real.log (n : ℝ) :=
    (le_max_left (1 : ℝ) B).trans hn
  calc
    (B : ℝ) ≤ Real.log (n : ℝ) := hB
    _ ≤ (Real.log (n : ℝ)) ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ Real.log (n : ℝ) by linarith)
        (sub_nonneg.mpr hlogOne)]
    _ ≤ (Real.log (n : ℝ)) ^ 4 := by
      have hsqOne : 1 ≤ (Real.log (n : ℝ)) ^ 2 := one_le_pow₀ hlogOne
      nlinarith [mul_nonneg (sq_nonneg (Real.log (n : ℝ)))
        (sub_nonneg.mpr hsqOne)]

theorem lambda_logFourthThreshold_tendsto_atTop :
    Filter.Tendsto (fun n : ℕ ↦ lambda (logFourthThreshold n : ℝ))
      Filter.atTop Filter.atTop := by
  have hcast : Filter.Tendsto (fun n : ℕ ↦ (logFourthThreshold n : ℝ))
      Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp logFourthThreshold_tendsto_atTop
  have hmul : Filter.Tendsto
      (fun n : ℕ ↦ Real.exp 1 * (logFourthThreshold n : ℝ))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (Real.exp_pos 1) hcast
  exact Real.tendsto_log_atTop.comp hmul

/-- Uniform `n^(1/16)` bound for the Rankin Euler product throughout the
small range `X ≤ (log n)^4`. -/
theorem eventually_rankinMoment_le_sixteenth :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ X : ℕ,
      0 < X → X ≤ logFourthThreshold n →
        rankinMoment X ≤ (n : ℝ) ^ (1 / 16 : ℝ) := by
  obtain ⟨C, hC⟩ := primeThreeQuarterSum_isBigO_scale.bound
  let D : ℝ := max 1 C
  have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left 1 C)
  have hdouble : Filter.Tendsto (fun n : ℕ ↦ 2 * logFourthThreshold n)
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.2 fun B ↦ ?_
    filter_upwards [logFourthThreshold_tendsto_atTop.eventually_ge_atTop B]
      with n hn
    omega
  have hbound := hdouble.eventually hC
  have hlamLarge := lambda_logFourthThreshold_tendsto_atTop.eventually_ge_atTop (32 * D)
  have hthresholdPos := logFourthThreshold_tendsto_atTop.eventually_gt_atTop 0
  have hlogPos := (Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_gt_atTop 0
  filter_upwards [hbound, hlamLarge, hthresholdPos, hlogPos,
    Filter.eventually_ge_atTop 1] with n hbound hlamLarge hLpos hlogPos hn X hX hXL
  let L := logFourthThreshold n
  have hXL' : X ≤ L := by simpa [L] using hXL
  have hL : 0 < L := hLpos
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have h2L : 0 < 2 * L := by positivity
  have hlamL : 0 < lambda (L : ℝ) := lambda_pos (by exact_mod_cast hL)
  have hlam2L : 0 < lambda ((2 * L : ℕ) : ℝ) :=
    lambda_pos (by exact_mod_cast h2L)
  have hsumNonneg : 0 ≤ primeThreeQuarterSum (2 * L) := by
    unfold primeThreeQuarterSum
    positivity
  have hscaleNonneg :
      0 ≤ ((2 * L : ℕ) : ℝ) ^ (1 / 4 : ℝ) /
        lambda ((2 * L : ℕ) : ℝ) := by positivity
  have hQbound :
      primeThreeQuarterSum (2 * L) ≤
        D * (((2 * L : ℕ) : ℝ) ^ (1 / 4 : ℝ) /
          lambda ((2 * L : ℕ) : ℝ)) := by
    have hb : ‖primeThreeQuarterSum (2 * L)‖ ≤
        C * ‖((2 * L : ℕ) : ℝ) ^ (1 / 4 : ℝ) /
          lambda ((2 * L : ℕ) : ℝ)‖ := by
      simpa [L] using hbound
    rw [Real.norm_of_nonneg hsumNonneg, Real.norm_of_nonneg hscaleNonneg] at hb
    exact hb.trans <| mul_le_mul_of_nonneg_right (le_max_right 1 C) hscaleNonneg
  have hlamMono : lambda (L : ℝ) ≤ lambda ((2 * L : ℕ) : ℝ) := by
    apply lambda_mono hLr
    exact_mod_cast (show L ≤ 2 * L by omega)
  have hroot : ((2 * L : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤
      2 * Real.log (n : ℝ) := by
    have hfloor : (L : ℝ) ≤ (Real.log (n : ℝ)) ^ 4 := by
      exact Nat.floor_le (pow_nonneg hlogPos.le 4)
    have hbase : ((2 * L : ℕ) : ℝ) ≤
        (2 * Real.log (n : ℝ)) ^ 4 := by
      norm_num at ⊢
      nlinarith [sq_nonneg (Real.log (n : ℝ)),
        mul_nonneg (sq_nonneg (Real.log (n : ℝ)))
          (sq_nonneg (Real.log (n : ℝ)))]
    calc
      ((2 * L : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤
          ((2 * Real.log (n : ℝ)) ^ 4) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hbase (by norm_num)
      _ = 2 * Real.log (n : ℝ) := by
        have hnonneg : 0 ≤ 2 * Real.log (n : ℝ) := by positivity
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
        norm_num
  have hscale :
      ((2 * L : ℕ) : ℝ) ^ (1 / 4 : ℝ) /
          lambda ((2 * L : ℕ) : ℝ) ≤
        (2 * Real.log (n : ℝ)) / lambda (L : ℝ) := by
    exact div_le_div₀ (by positivity) hroot hlamL hlamMono
  have hcoef : 2 * D / lambda (L : ℝ) ≤ 1 / 16 := by
    rw [div_le_iff₀ hlamL]
    linarith
  have hQlog : primeThreeQuarterSum (2 * L) ≤
      Real.log (n : ℝ) / 16 := by
    calc
      primeThreeQuarterSum (2 * L) ≤
          D * (((2 * L : ℕ) : ℝ) ^ (1 / 4 : ℝ) /
            lambda ((2 * L : ℕ) : ℝ)) := hQbound
      _ ≤ D * ((2 * Real.log (n : ℝ)) / lambda (L : ℝ)) :=
        mul_le_mul_of_nonneg_left hscale hDpos.le
      _ = (2 * D / lambda (L : ℝ)) * Real.log (n : ℝ) := by ring
      _ ≤ (1 / 16 : ℝ) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right hcoef hlogPos.le
      _ = Real.log (n : ℝ) / 16 := by ring
  have hSlog : rankinPrimeSum X ≤ Real.log (n : ℝ) / 16 :=
    (rankinPrimeSum_le_primeThreeQuarterSum X).trans <|
      (primeThreeQuarterSum_mono (Nat.mul_le_mul_left 2 hXL')).trans hQlog
  calc
    rankinMoment X ≤ Real.exp (rankinPrimeSum X) := rankinMoment_le_exp_primeSum X
    _ ≤ Real.exp (Real.log (n : ℝ) / 16) := Real.exp_monotone hSlog
    _ = (n : ℝ) ^ (1 / 16 : ℝ) := by
      rw [Real.rpow_def_of_pos (by exact_mod_cast (show 0 < n by omega))]
      congr 1 <;> ring

private theorem cast_prod_rpow (s : Finset ℕ) (a : ℝ) :
    ((∏ p ∈ s, p : ℕ) : ℝ) ^ a = ∏ p ∈ s, (p : ℝ) ^ a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
      calc
        ((∏ q ∈ insert p s, q : ℕ) : ℝ) ^ a =
            ((p : ℝ) * ((∏ q ∈ s, q : ℕ) : ℝ)) ^ a := by
              rw [Finset.prod_insert hp, Nat.cast_mul]
        _ = (p : ℝ) ^ a * ((∏ q ∈ s, q : ℕ) : ℝ) ^ a :=
          Real.mul_rpow (by positivity) (by positivity)
        _ = (p : ℝ) ^ a * ∏ q ∈ s, (q : ℝ) ^ a := by rw [ih]
        _ = ∏ q ∈ insert p s, (q : ℝ) ^ a := by
          rw [Finset.prod_insert hp]

private theorem primeFactors_injective_on_smoothCoreSet (n X : ℕ) :
    Set.InjOn Nat.primeFactors (smoothCoreSet n X : Set ℕ) := by
  intro c hc d hd hcd
  rw [← Nat.prod_primeFactors_of_squarefree (smoothCoreSet_squarefree hc),
    ← Nat.prod_primeFactors_of_squarefree (smoothCoreSet_squarefree hd), hcd]

/-- The weighted sum over smooth squarefree cores is at most the complete
Euler product over the allowed primes. -/
theorem weighted_smoothCoreSum_le_rankinMoment (n X : ℕ) :
    (∑ c ∈ smoothCoreSet n X, (c : ℝ) ^ (-(3 / 4 : ℝ))) ≤
      rankinMoment X := by
  classical
  let P : Finset ℕ := (2 * X).primesBelow
  have hinj : Set.InjOn Nat.primeFactors (smoothCoreSet n X : Set ℕ) :=
    primeFactors_injective_on_smoothCoreSet n X
  have hsub : (smoothCoreSet n X).image Nat.primeFactors ⊆ P.powerset := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨c, hc, rfl⟩
    rw [Finset.mem_powerset]
    intro p hp
    rw [Nat.mem_primesBelow]
    exact ⟨smoothCoreSet_primeFactor_lt hc hp,
      Nat.prime_of_mem_primeFactors hp⟩
  calc
    (∑ c ∈ smoothCoreSet n X, (c : ℝ) ^ (-(3 / 4 : ℝ))) =
        ∑ c ∈ smoothCoreSet n X,
          ∏ p ∈ c.primeFactors, (p : ℝ) ^ (-(3 / 4 : ℝ)) := by
            apply Finset.sum_congr rfl
            intro c hc
            rw [← cast_prod_rpow]
            congr 1
            exact_mod_cast (Nat.prod_primeFactors_of_squarefree
              (smoothCoreSet_squarefree hc)).symm
    _ = ∑ s ∈ (smoothCoreSet n X).image Nat.primeFactors,
          ∏ p ∈ s, (p : ℝ) ^ (-(3 / 4 : ℝ)) := by
            symm
            exact Finset.sum_image hinj
    _ ≤ ∑ s ∈ P.powerset,
          ∏ p ∈ s, (p : ℝ) ^ (-(3 / 4 : ℝ)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsub
            intro s hs hnot
            positivity
    _ = rankinMoment X := by
      rw [← Finset.prod_one_add]
      rfl

private theorem one_le_rankin_term {n X c : ℕ} (hX : 0 < X)
    (hc : c ∈ smoothCoreSet n X) :
    1 ≤ rankinScale n X * (c : ℝ) ^ (-(3 / 4 : ℝ)) := by
  have hcpos : (0 : ℝ) < c := by exact_mod_cast smoothCoreSet_pos hc
  have hXpos : (0 : ℝ) < X := by exact_mod_cast hX
  have hsize : (c : ℝ) * (X : ℝ) ^ 2 ≤ n := by
    exact_mod_cast smoothCoreSet_size hc
  have hbase : 1 ≤ (n : ℝ) / ((X : ℝ) ^ 2 * c) := by
    rw [one_le_div₀]
    · nlinarith
    · positivity
  have hrpow :
      1 ≤ ((n : ℝ) / ((X : ℝ) ^ 2 * c)) ^ (3 / 4 : ℝ) :=
    Real.one_le_rpow hbase (by norm_num)
  calc
    1 ≤ ((n : ℝ) / ((X : ℝ) ^ 2 * c)) ^ (3 / 4 : ℝ) := hrpow
    _ = rankinScale n X * (c : ℝ) ^ (-(3 / 4 : ℝ)) := by
      rw [rankinScale, Real.div_rpow (by positivity) (by positivity),
        Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow (show 0 ≤ (X : ℝ) ^ 2 by positivity)
          (show 0 ≤ (c : ℝ) by positivity),
        Real.rpow_neg (le_of_lt hcpos)]
      ring

/-- Rankin's trick with exponent `3/4`, in the exact finite form used in the
smooth-core estimate. -/
theorem T0_rankin {n X : ℕ} (hX : 0 < X) :
    (T0 n X : ℝ) ≤ rankinScale n X * rankinMoment X := by
  classical
  calc
    (T0 n X : ℝ) = ∑ c ∈ smoothCoreSet n X, (1 : ℝ) := by
      simp [T0]
    _ ≤ ∑ c ∈ smoothCoreSet n X,
        rankinScale n X * (c : ℝ) ^ (-(3 / 4 : ℝ)) := by
      exact Finset.sum_le_sum fun c hc ↦ one_le_rankin_term hX hc
    _ = rankinScale n X *
        ∑ c ∈ smoothCoreSet n X, (c : ℝ) ^ (-(3 / 4 : ℝ)) := by
      rw [Finset.mul_sum]
    _ ≤ rankinScale n X * rankinMoment X := by
      have hscale : 0 ≤ rankinScale n X := by
        apply Real.rpow_nonneg
        positivity
      exact mul_le_mul_of_nonneg_left
        (weighted_smoothCoreSum_le_rankinMoment n X)
        hscale

/-- The concrete `13/16` consequence used in the small-scale range: a
`n^(1/16)` bound for the Euler product combines with Rankin's exponent
`3/4` to give `n^(13/16) X^(-3/2)`. -/
theorem T0_le_thirteenSixteenths {n X : ℕ} (hX : 0 < X)
    (hmoment : rankinMoment X ≤ (n : ℝ) ^ (1 / 16 : ℝ)) :
    (T0 n X : ℝ) ≤
      (n : ℝ) ^ (13 / 16 : ℝ) * (X : ℝ) ^ (-(3 / 2 : ℝ)) := by
  by_cases hn0 : n = 0
  · subst n
    have hempty : smoothCoreSet 0 X = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro c hc
      have hcpos := smoothCoreSet_pos hc
      have hsize := smoothCoreSet_size hc
      nlinarith [pow_pos hX 2]
    simp [T0, hempty]
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  have hnonneg : 0 ≤ rankinScale n X := by
    apply Real.rpow_nonneg
    positivity
  refine (T0_rankin hX).trans <| (mul_le_mul_of_nonneg_left hmoment hnonneg).trans ?_
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  rw [rankinScale, Real.div_rpow (by positivity) (by positivity),
    show (13 / 16 : ℝ) = 3 / 4 + 1 / 16 by norm_num,
    Real.rpow_add (show (0 : ℝ) < n by exact_mod_cast hn) (3 / 4) (1 / 16)]
  have hpow : ((X : ℝ) ^ 2) ^ (3 / 4 : ℝ) =
      (X : ℝ) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hXr)]
    norm_num
  rw [hpow, Real.rpow_neg (le_of_lt hXr)]
  simp only [div_eq_mul_inv]
  ring_nf
  exact le_rfl

/-- The trivial counting bound, useful in the large-`X` range. -/
theorem T0_le_div (n X : ℕ) (hX : 0 < X) : T0 n X ≤ n / X ^ 2 := by
  classical
  rw [T0]
  calc
    (smoothCoreSet n X).card ≤ (Finset.Icc 1 (n / X ^ 2)).card := by
      apply Finset.card_le_card
      intro c hc
      rw [Finset.mem_Icc]
      refine ⟨(mem_smoothCoreSet.mp hc).1, ?_⟩
      exact Nat.le_div_iff_mul_le (pow_pos hX 2) |>.2 <| by
        simpa [mul_comm] using smoothCoreSet_size hc
    _ ≤ n / X ^ 2 := by simp

/-! ## Bounds for the reduced `S₃` summand -/

/-- The contribution remaining after summing the `Y` variable, before the
outer sum over dyadic `X`. -/
noncomputable def smoothCoreTerm (n X : ℕ) : ℝ :=
  Real.sqrt (n : ℝ) *
    (Real.sqrt ((X : ℝ) * (T0 n X : ℝ)) / lambda (X : ℝ))

/-- Trivial large-scale estimate for one dyadic summand. -/
theorem smoothCoreTerm_le_large {n X : ℕ} (hX : 0 < X) :
    smoothCoreTerm n X ≤ (n : ℝ) / Real.sqrt (X : ℝ) := by
  have hTnat := T0_le_div n X hX
  have hTcast : (T0 n X : ℝ) ≤ (n : ℝ) / (X : ℝ) ^ 2 := by
    calc
      (T0 n X : ℝ) ≤ ((n / X ^ 2 : ℕ) : ℝ) := by exact_mod_cast hTnat
      _ ≤ (n : ℝ) / ((X ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
      _ = (n : ℝ) / (X : ℝ) ^ 2 := by norm_num
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have hlam : 1 ≤ lambda (X : ℝ) := by
    rw [lambda_eq_one_add_log hXr.ne']
    have : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
    linarith
  have hsqrt :
      Real.sqrt ((X : ℝ) * (T0 n X : ℝ)) ≤
        Real.sqrt ((n : ℝ) / (X : ℝ)) := by
    apply Real.sqrt_le_sqrt
    calc
      (X : ℝ) * (T0 n X : ℝ) ≤
          (X : ℝ) * ((n : ℝ) / (X : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hTcast hXr.le
      _ = (n : ℝ) / (X : ℝ) := by field_simp
  unfold smoothCoreTerm
  calc
    Real.sqrt (n : ℝ) *
        (Real.sqrt ((X : ℝ) * (T0 n X : ℝ)) / lambda (X : ℝ)) ≤
      Real.sqrt (n : ℝ) * Real.sqrt ((X : ℝ) * (T0 n X : ℝ)) := by
        gcongr
        exact (div_le_iff₀ (lambda_pos (by exact_mod_cast hX))).2 <| by
          nlinarith [Real.sqrt_nonneg ((X : ℝ) * (T0 n X : ℝ))]
    _ ≤ Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) / (X : ℝ)) := by
      gcongr
    _ = (n : ℝ) / Real.sqrt (X : ℝ) := by
      rw [Real.sqrt_div (by positivity)]
      calc
        Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) / Real.sqrt (X : ℝ)) =
            (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) /
              Real.sqrt (X : ℝ) := by ring
        _ = (n : ℝ) / Real.sqrt (X : ℝ) := by
          rw [Real.mul_self_sqrt (by positivity)]

/-- Small-scale estimate for one dyadic summand, conditional only on the
uniform Euler-product bound supplied by the Rankin argument. -/
theorem smoothCoreTerm_le_small {n X : ℕ} (hn : 0 < n) (hX : 0 < X)
    (hmoment : rankinMoment X ≤ (n : ℝ) ^ (1 / 16 : ℝ)) :
    smoothCoreTerm n X ≤ (n : ℝ) ^ (29 / 32 : ℝ) := by
  have hT := T0_le_thirteenSixteenths hX hmoment
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have hlam : 1 ≤ lambda (X : ℝ) := by
    rw [lambda_eq_one_add_log hXr.ne']
    have : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
    linarith
  have hinside :
      (X : ℝ) * (T0 n X : ℝ) ≤
        (n : ℝ) ^ (13 / 16 : ℝ) * (X : ℝ) ^ (-(1 / 2 : ℝ)) := by
    calc
      (X : ℝ) * (T0 n X : ℝ) ≤
          (X : ℝ) * ((n : ℝ) ^ (13 / 16 : ℝ) *
            (X : ℝ) ^ (-(3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hT hXr.le
      _ = (n : ℝ) ^ (13 / 16 : ℝ) * (X : ℝ) ^ (-(1 / 2 : ℝ)) := by
        calc
          (X : ℝ) * ((n : ℝ) ^ (13 / 16 : ℝ) *
              (X : ℝ) ^ (-(3 / 2 : ℝ))) =
              (n : ℝ) ^ (13 / 16 : ℝ) *
                ((X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (-(3 / 2 : ℝ))) := by
            norm_num [Real.rpow_one]
            ring
          _ = (n : ℝ) ^ (13 / 16 : ℝ) *
              (X : ℝ) ^ (1 + (-(3 / 2 : ℝ))) := by
            rw [Real.rpow_add hXr]
          _ = _ := by norm_num
  unfold smoothCoreTerm
  calc
    Real.sqrt (n : ℝ) *
        (Real.sqrt ((X : ℝ) * (T0 n X : ℝ)) / lambda (X : ℝ)) ≤
      Real.sqrt (n : ℝ) * Real.sqrt ((X : ℝ) * (T0 n X : ℝ)) := by
        gcongr
        exact (div_le_iff₀ (lambda_pos (by exact_mod_cast hX))).2 <| by
          nlinarith [Real.sqrt_nonneg ((X : ℝ) * (T0 n X : ℝ))]
    _ ≤ Real.sqrt (n : ℝ) *
        Real.sqrt ((n : ℝ) ^ (13 / 16 : ℝ) *
          (X : ℝ) ^ (-(1 / 2 : ℝ))) := by
      gcongr
    _ = (n : ℝ) ^ (29 / 32 : ℝ) * (X : ℝ) ^ (-(1 / 4 : ℝ)) := by
      simp only [Real.sqrt_eq_rpow]
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (le_of_lt hXr),
        ← Real.rpow_mul (le_of_lt hnr)]
      norm_num
      calc
        (n : ℝ) ^ (1 / 2 : ℝ) *
            ((n : ℝ) ^ (13 / 32 : ℝ) * (X : ℝ) ^ (-(1 / 4 : ℝ))) =
            ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (13 / 32 : ℝ)) *
              (X : ℝ) ^ (-(1 / 4 : ℝ)) := by ring
        _ = (n : ℝ) ^ ((1 / 2 : ℝ) + 13 / 32) *
              (X : ℝ) ^ (-(1 / 4 : ℝ)) := by rw [Real.rpow_add hnr]
        _ = _ := by norm_num
    _ ≤ (n : ℝ) ^ (29 / 32 : ℝ) := by
      have hXinvrpow : (X : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 := by
        simpa only [Real.rpow_zero] using
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) (by norm_num : (-(1 / 4 : ℝ)) ≤ 0)
      exact mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _) hXinvrpow

theorem smoothCoreTerm_nonneg (n X : ℕ) : 0 ≤ smoothCoreTerm n X := by
  by_cases hX : X = 0
  · subst X
    simp [smoothCoreTerm, lambda]
  · unfold smoothCoreTerm
    exact mul_nonneg (Real.sqrt_nonneg _) <|
      div_nonneg (Real.sqrt_nonneg _) (lambda_pos (by exact_mod_cast (Nat.pos_of_ne_zero hX))).le

private theorem index_le_two_pow (i : ℕ) : i ≤ 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
      cases i with
      | zero => norm_num
      | succ i =>
          rw [pow_succ]
          omega

private theorem sqrt_two_pow (i : ℕ) :
    Real.sqrt ((2 : ℝ) ^ i) = (Real.sqrt 2) ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
      rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

/-- A finite tail of inverse square roots of dyadic powers is controlled by
its first term.  The deliberately round constant `4` avoids carrying the
exact factor `(1 - 2⁻¹ᐟ²)⁻¹`. -/
private theorem invSqrtDyadicTail_le (k m : ℕ) :
    (∑ j ∈ Finset.range m,
      1 / Real.sqrt ((2 : ℝ) ^ (k + j))) ≤
      4 / Real.sqrt ((2 : ℝ) ^ k) := by
  let q : ℝ := (Real.sqrt 2)⁻¹
  have hsqrtPos : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hsqrtOne : 1 < Real.sqrt (2 : ℝ) := by
    have hsquare := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have hq0 : 0 ≤ q := inv_nonneg.mpr hsqrtPos.le
  have hq1 : q < 1 := by
    dsimp [q]
    exact inv_lt_one_of_one_lt₀ hsqrtOne
  have hgeom : (∑ j ∈ Finset.range m, q ^ j) ≤ 4 := by
    have hlt := geom_sum_Ico_le_of_lt_one (m := 0) (n := m) hq0 hq1
    have hdenom : (1 - q)⁻¹ ≤ 4 := by
      rw [inv_le_iff_one_le_mul₀' (sub_pos.mpr hq1)]
      dsimp [q]
      have hsqrtLower : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
        have hsquare := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
        nlinarith [Real.sqrt_nonneg (2 : ℝ)]
      have hinv : (Real.sqrt 2)⁻¹ ≤ 3 / 4 := by
        rw [inv_le_iff_one_le_mul₀' hsqrtPos]
        nlinarith
      linarith
    have hdenom' : q ^ 0 / (1 - q) ≤ 4 := by
      simpa [div_eq_mul_inv] using hdenom
    simpa using hlt.trans hdenom'
  calc
    (∑ j ∈ Finset.range m,
        1 / Real.sqrt ((2 : ℝ) ^ (k + j))) =
        q ^ k * ∑ j ∈ Finset.range m, q ^ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [sqrt_two_pow, pow_add]
      dsimp [q]
      rw [inv_pow, inv_pow]
      field_simp
    _ ≤ q ^ k * 4 :=
      mul_le_mul_of_nonneg_left hgeom (pow_nonneg hq0 k)
    _ = 4 / Real.sqrt ((2 : ℝ) ^ k) := by
      rw [sqrt_two_pow]
      dsimp [q]
      rw [inv_pow]
      field_simp

/-- The reduced `S₃` contribution at the canonical base-two scales. -/
noncomputable def smoothCoreS3 (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (Nat.log 2 n + 1), smoothCoreTerm n (2 ^ i)

private theorem smoothCoreS3_small_le {n L : ℕ} (hn : 0 < n)
    (hmoment : ∀ X : ℕ, 0 < X → X ≤ L →
      rankinMoment X ≤ (n : ℝ) ^ (1 / 16 : ℝ)) :
    (∑ i ∈ (Finset.range (Nat.log 2 n + 1)).filter (fun i ↦ 2 ^ i ≤ L),
        smoothCoreTerm n (2 ^ i)) ≤
      (L + 1 : ℕ) * (n : ℝ) ^ (29 / 32 : ℝ) := by
  classical
  let s := (Finset.range (Nat.log 2 n + 1)).filter (fun i ↦ 2 ^ i ≤ L)
  have hsCard : s.card ≤ L + 1 := by
    have hsub : s ⊆ Finset.range (L + 1) := by
      intro i hi
      rw [Finset.mem_range]
      have hiL : 2 ^ i ≤ L := (Finset.mem_filter.mp hi).2
      exact (index_le_two_pow i).trans hiL |>.trans_lt (Nat.lt_succ_self L)
    simpa using Finset.card_le_card hsub
  have hterm : ∀ i ∈ s,
      smoothCoreTerm n (2 ^ i) ≤ (n : ℝ) ^ (29 / 32 : ℝ) := by
    intro i hi
    apply smoothCoreTerm_le_small hn (pow_pos (by norm_num) i)
    apply hmoment (2 ^ i) (pow_pos (by norm_num) i)
    exact (Finset.mem_filter.mp hi).2
  have hsum := Finset.sum_le_card_nsmul s
    (fun i ↦ smoothCoreTerm n (2 ^ i))
    ((n : ℝ) ^ (29 / 32 : ℝ)) hterm
  change (∑ i ∈ s, smoothCoreTerm n (2 ^ i)) ≤ _
  calc
    (∑ i ∈ s, smoothCoreTerm n (2 ^ i)) ≤
        (s.card : ℝ) * (n : ℝ) ^ (29 / 32 : ℝ) := by
      simpa [nsmul_eq_mul] using hsum
    _ ≤ (L + 1 : ℕ) * (n : ℝ) ^ (29 / 32 : ℝ) := by
      gcongr

private theorem smoothCoreS3_large_le {n L : ℕ} (hL : 0 < L) :
    (∑ i ∈ (Finset.range (Nat.log 2 n + 1)).filter (fun i ↦ ¬ 2 ^ i ≤ L),
        smoothCoreTerm n (2 ^ i)) ≤
      4 * (n : ℝ) / Real.sqrt (L : ℝ) := by
  classical
  let R := Nat.log 2 n + 1
  let k := Nat.log 2 L + 1
  let s := (Finset.range R).filter (fun i ↦ ¬ 2 ^ i ≤ L)
  have hsIco : s ⊆ Finset.Ico k R := by
    intro i hi
    have hiR : i < R := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hLi : L < 2 ^ i := Nat.lt_of_not_ge (Finset.mem_filter.mp hi).2
    have hi0 : i ≠ 0 := by
      intro hiZero
      subst i
      norm_num at hLi
      omega
    have hlogi : Nat.log 2 L < i := Nat.log_lt_of_lt_pow' hi0 hLi
    exact Finset.mem_Ico.mpr ⟨by simpa [k] using hlogi, hiR⟩
  have hlargeTerm : ∀ i ∈ s,
      smoothCoreTerm n (2 ^ i) ≤
        (n : ℝ) / Real.sqrt ((2 : ℕ) ^ i : ℝ) := by
    intro i hi
    simpa using smoothCoreTerm_le_large (n := n)
      (X := 2 ^ i) (pow_pos (by norm_num) i)
  have hnonneg : ∀ i ∈ Finset.Ico k R,
      i ∉ s → 0 ≤ (n : ℝ) / Real.sqrt ((2 : ℕ) ^ i : ℝ) := by
    intro i hi hnot
    positivity
  calc
    (∑ i ∈ (Finset.range (Nat.log 2 n + 1)).filter
        (fun i ↦ ¬ 2 ^ i ≤ L), smoothCoreTerm n (2 ^ i)) =
        ∑ i ∈ s, smoothCoreTerm n (2 ^ i) := by rfl
    _ ≤ ∑ i ∈ s, (n : ℝ) / Real.sqrt ((2 : ℕ) ^ i : ℝ) := by
      exact Finset.sum_le_sum hlargeTerm
    _ ≤ ∑ i ∈ Finset.Ico k R,
        (n : ℝ) / Real.sqrt ((2 : ℕ) ^ i : ℝ) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsIco hnonneg
    _ = (n : ℝ) * ∑ j ∈ Finset.range (R - k),
        1 / Real.sqrt ((2 : ℝ) ^ (k + j)) := by
      rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      norm_num [div_eq_mul_inv]
    _ ≤ (n : ℝ) * (4 / Real.sqrt ((2 : ℝ) ^ k)) := by
      exact mul_le_mul_of_nonneg_left (invSqrtDyadicTail_le k (R - k)) (by positivity)
    _ ≤ 4 * (n : ℝ) / Real.sqrt (L : ℝ) := by
      have hLpow : L < 2 ^ k := by
        simpa [k] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) L
      have hsqrt : Real.sqrt (L : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ k) := by
        apply Real.sqrt_le_sqrt
        exact_mod_cast hLpow.le
      have hsqrtL : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hL)
      have hsqrtPow : 0 < Real.sqrt ((2 : ℝ) ^ k) := by positivity
      have hinv : 1 / Real.sqrt ((2 : ℝ) ^ k) ≤
          1 / Real.sqrt (L : ℝ) := by
        exact one_div_le_one_div_of_le hsqrtL hsqrt
      calc
        (n : ℝ) * (4 / Real.sqrt ((2 : ℝ) ^ k)) =
            (4 * (n : ℝ)) * (1 / Real.sqrt ((2 : ℝ) ^ k)) := by ring
        _ ≤ (4 * (n : ℝ)) * (1 / Real.sqrt (L : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = 4 * (n : ℝ) / Real.sqrt (L : ℝ) := by ring

theorem smoothCoreS3_nonneg (n : ℕ) : 0 ≤ smoothCoreS3 n := by
  unfold smoothCoreS3
  exact Finset.sum_nonneg fun i hi ↦ smoothCoreTerm_nonneg n (2 ^ i)

/-- The exact finite cutoff estimate behind the asymptotic `S₃` bound. -/
theorem smoothCoreS3_le_cutoff {n L : ℕ} (hn : 0 < n) (hL : 0 < L)
    (hmoment : ∀ X : ℕ, 0 < X → X ≤ L →
      rankinMoment X ≤ (n : ℝ) ^ (1 / 16 : ℝ)) :
    smoothCoreS3 n ≤
      (L + 1 : ℕ) * (n : ℝ) ^ (29 / 32 : ℝ) +
        4 * (n : ℝ) / Real.sqrt (L : ℝ) := by
  classical
  rw [smoothCoreS3, ← Finset.sum_filter_add_sum_filter_not
    (Finset.range (Nat.log 2 n + 1)) (fun i ↦ 2 ^ i ≤ L)
    (fun i ↦ smoothCoreTerm n (2 ^ i))]
  exact add_le_add (smoothCoreS3_small_le hn hmoment)
    (smoothCoreS3_large_le hL)

private theorem eventually_log_fifth_le_threeThirtySeconds :
    ∀ᶠ n : ℕ in Filter.atTop,
      (Real.log (n : ℝ)) ^ (5 : ℝ) ≤
        (n : ℝ) ^ (3 / 32 : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (5 : ℝ)
    (by norm_num : (0 : ℝ) < 3 / 32)).comp_tendsto
      (tendsto_natCast_atTop_atTop :
        Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)) Filter.atTop Filter.atTop)
  filter_upwards [h.eventuallyLE, Filter.eventually_ge_atTop 1] with n hn hn1
  have hlog : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hn1)
  change ‖Real.log (n : ℝ) ^ (5 : ℝ)‖ ≤
    ‖(n : ℝ) ^ (3 / 32 : ℝ)‖ at hn
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hn
  exact hn

/-- Explicit eventual form of the reduced smooth-core estimate. -/
theorem eventually_smoothCoreS3_le :
    ∀ᶠ n : ℕ in Filter.atTop,
      smoothCoreS3 n ≤ 6 * ((n : ℝ) / Real.log (n : ℝ)) := by
  have hlogLarge := (Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  have hLpos := logFourthThreshold_tendsto_atTop.eventually_gt_atTop 0
  filter_upwards [eventually_rankinMoment_le_sixteenth,
    eventually_log_fifth_le_threeThirtySeconds, hlogLarge, hLpos,
    Filter.eventually_ge_atTop 1] with n hmoment hlogFifth hlogLarge hLpos hn1
  let t : ℝ := Real.log (n : ℝ)
  let L : ℕ := logFourthThreshold n
  have hn : 0 < n := by omega
  have ht : 0 < t := lt_of_lt_of_le (by norm_num) hlogLarge
  have htTwo : 2 ≤ t := by simpa [t] using hlogLarge
  have hL : 0 < L := by simpa [L] using hLpos
  have hLupper : (L : ℝ) ≤ t ^ 4 := by
    simpa [L, t, logFourthThreshold] using
      (Nat.floor_le (show 0 ≤ (Real.log (n : ℝ)) ^ 4 by positivity))
  have hLplus : (L + 1 : ℕ) ≤ (2 : ℝ) * t ^ 4 := by
    norm_num at ⊢
    have ht4one : 1 ≤ t ^ 4 := one_le_pow₀ (by linarith [htTwo])
    linarith
  have hfloorLow : t ^ 4 - 1 < (L : ℝ) := by
    simpa [L, t, logFourthThreshold] using
      (Nat.sub_one_lt_floor ((Real.log (n : ℝ)) ^ 4))
  have ht2Lower : t ^ 2 ≤ (L : ℝ) := by
    have hgap : 1 ≤ t ^ 4 - t ^ 2 := by
      nlinarith [sq_nonneg (t ^ 2 - 1), sq_nonneg (t - 2)]
    linarith
  have hsqrtLower : t ≤ Real.sqrt (L : ℝ) := by
    calc
      t = Real.sqrt (t ^ 2) := by
        rw [Real.sqrt_sq_eq_abs, abs_of_pos ht]
      _ ≤ Real.sqrt (L : ℝ) := Real.sqrt_le_sqrt ht2Lower
  have hlogPow : t ^ (5 : ℕ) ≤ (n : ℝ) ^ (3 / 32 : ℝ) := by
    simpa [t, Real.rpow_natCast] using hlogFifth
  have hsmall :
      (L + 1 : ℕ) * (n : ℝ) ^ (29 / 32 : ℝ) ≤
        2 * ((n : ℝ) / t) := by
    rw [show 2 * ((n : ℝ) / t) = (2 * (n : ℝ)) / t by ring,
      le_div_iff₀ ht]
    calc
      ((L + 1 : ℕ) : ℝ) * (n : ℝ) ^ (29 / 32 : ℝ) * t ≤
          (2 * t ^ 4) * (n : ℝ) ^ (29 / 32 : ℝ) * t := by
        gcongr
      _ = 2 * t ^ 5 * (n : ℝ) ^ (29 / 32 : ℝ) := by ring
      _ ≤ 2 * (n : ℝ) ^ (3 / 32 : ℝ) *
          (n : ℝ) ^ (29 / 32 : ℝ) := by
        gcongr
      _ = 2 * (n : ℝ) := by
        calc
          2 * (n : ℝ) ^ (3 / 32 : ℝ) * (n : ℝ) ^ (29 / 32 : ℝ) =
              2 * ((n : ℝ) ^ (3 / 32 : ℝ) *
                (n : ℝ) ^ (29 / 32 : ℝ)) := by ring
          _ = 2 * (n : ℝ) ^ ((3 / 32 : ℝ) + 29 / 32) := by
            rw [Real.rpow_add (by exact_mod_cast hn)]
          _ = 2 * (n : ℝ) := by norm_num [Real.rpow_one]
  have hlarge : 4 * (n : ℝ) / Real.sqrt (L : ℝ) ≤
      4 * ((n : ℝ) / t) := by
    have hinv : 1 / Real.sqrt (L : ℝ) ≤ 1 / t :=
      one_div_le_one_div_of_le ht hsqrtLower
    calc
      4 * (n : ℝ) / Real.sqrt (L : ℝ) =
          (4 * (n : ℝ)) * (1 / Real.sqrt (L : ℝ)) := by ring
      _ ≤ (4 * (n : ℝ)) * (1 / t) := by
        exact mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 4 * ((n : ℝ) / t) := by ring
  calc
    smoothCoreS3 n ≤
        (L + 1 : ℕ) * (n : ℝ) ^ (29 / 32 : ℝ) +
          4 * (n : ℝ) / Real.sqrt (L : ℝ) :=
      smoothCoreS3_le_cutoff hn hL (by
        intro X hX hXL
        exact hmoment X hX (by simpa [L] using hXL))
    _ ≤ 2 * ((n : ℝ) / t) + 4 * ((n : ℝ) / t) := add_le_add hsmall hlarge
    _ = 6 * ((n : ℝ) / Real.log (n : ℝ)) := by simp [t]; ring

/-- The complete reduced `S₃` estimate in the asymptotic form consumed by
the upper-bound assembly. -/
theorem smoothCoreS3_isBigO :
    smoothCoreS3 =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound 6
  have hlogPos := (Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_gt_atTop 0
  filter_upwards [eventually_smoothCoreS3_le, hlogPos] with n hn hlog
  rw [Real.norm_of_nonneg (smoothCoreS3_nonneg n)]
  have hscale : 0 ≤ (n : ℝ) / Real.log (n : ℝ) :=
    div_nonneg (by positivity) (by simpa using hlog.le)
  rw [Real.norm_of_nonneg hscale]
  exact hn

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/SquarefreeBlocks.lean` -/

/-!
# The squarefree dyadic-block cover for Erdős problem 888

This file turns the arithmetic two-largest-prime decomposition into the
finite coloured graphs to which `ColoredGraph.sum_edgeCount_le` applies.
All choices below are canonical only in the harmless `Classical.choose`
sense; `TwoLargestPrimeDecomposition.unique` proves that the coordinates do
not depend on the witness chosen.
-/

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The hypotheses under which an integer has two distinguished largest
prime factors. -/
def HasTwoPrimeFactors (a : ℕ) : Prop :=
  0 < a ∧ Squarefree a ∧ 2 ≤ a.primeFactors.card

/-- The core and the two endpoint primes attached to a nonexceptional
squarefree integer. -/
@[ext] structure BlockCoordinates where
  core : ℕ
  left : ℕ
  right : ℕ
deriving DecidableEq

private theorem exists_blockCoordinates {a : ℕ} (ha : HasTwoPrimeFactors a) :
    ∃ z : BlockCoordinates,
      TwoLargestPrimeDecomposition a z.core z.left z.right := by
  obtain ⟨c, p, q, h⟩ :=
    exists_twoLargestPrimeDecomposition ha.1 ha.2.1 ha.2.2
  exact ⟨⟨c, p, q⟩, h⟩

/-- Chosen two-largest-prime coordinates.  The default branch is never used
for a member of the rich part of a squarefree admissible set. -/
noncomputable def blockCoordinates (a : ℕ) : BlockCoordinates :=
  if ha : HasTwoPrimeFactors a then Classical.choose (exists_blockCoordinates ha)
  else ⟨1, 2, 3⟩

theorem blockCoordinates_spec {a : ℕ} (ha : HasTwoPrimeFactors a) :
    TwoLargestPrimeDecomposition a (blockCoordinates a).core
      (blockCoordinates a).left (blockCoordinates a).right := by
  rw [blockCoordinates, dif_pos ha]
  exact Classical.choose_spec (exists_blockCoordinates ha)

theorem blockCoordinates_value {a : ℕ} (ha : HasTwoPrimeFactors a) :
    a = (blockCoordinates a).core * (blockCoordinates a).left *
      (blockCoordinates a).right :=
  (blockCoordinates_spec ha).1

theorem blockCoordinates_injective {a b : ℕ}
    (ha : HasTwoPrimeFactors a) (hb : HasTwoPrimeFactors b)
    (h : blockCoordinates a = blockCoordinates b) : a = b := by
  rw [blockCoordinates_value ha, blockCoordinates_value hb, h]

/-- Elements with at most one prime factor (within a positive squarefree
set these are exactly `1` and the primes). -/
def exceptionalPart (A : Finset ℕ) : Finset ℕ :=
  A.filter fun a ↦ a.primeFactors.card < 2

/-- The part represented by a core and two largest primes. -/
def richPart (A : Finset ℕ) : Finset ℕ :=
  A.filter HasTwoPrimeFactors

@[simp] theorem mem_exceptionalPart {A : Finset ℕ} {a : ℕ} :
    a ∈ exceptionalPart A ↔ a ∈ A ∧ a.primeFactors.card < 2 := by
  simp [exceptionalPart]

@[simp] theorem mem_richPart {A : Finset ℕ} {a : ℕ} :
    a ∈ richPart A ↔ a ∈ A ∧ HasTwoPrimeFactors a := by
  simp [richPart]

/-- In a positive squarefree set the exceptional and rich parts partition
the set exactly. -/
theorem card_exceptionalPart_add_card_richPart {A : Finset ℕ}
    (hpos : ∀ a ∈ A, 0 < a) (hsf : ∀ a ∈ A, Squarefree a) :
    (exceptionalPart A).card + (richPart A).card = A.card := by
  classical
  let E := exceptionalPart A
  let R := richPart A
  have hdisj : Disjoint E R := by
    rw [Finset.disjoint_left]
    intro a haE haR
    have he := (mem_exceptionalPart.1 (by simpa [E] using haE)).2
    have hr := (mem_richPart.1 (by simpa [R] using haR)).2.2.2
    omega
  have hunion : E ∪ R = A := by
    ext a
    constructor
    · intro ha
      rcases Finset.mem_union.1 ha with haE | haR
      · exact (mem_exceptionalPart.1 (by simpa [E] using haE)).1
      · exact (mem_richPart.1 (by simpa [R] using haR)).1
    · intro ha
      by_cases hc : a.primeFactors.card < 2
      · exact Finset.mem_union_left R
          (by simpa [E] using (mem_exceptionalPart.2 ⟨ha, hc⟩))
      · have hc' : 2 ≤ a.primeFactors.card := by omega
        exact Finset.mem_union_right E (by
          simpa [R] using (mem_richPart.2
            ⟨ha, hpos a ha, hsf a ha, hc'⟩))
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- The two dyadic indices of a represented element. -/
def blockIndex (a : ℕ) : ℕ × ℕ :=
  (dyadicIndex (blockCoordinates a).left,
    dyadicIndex (blockCoordinates a).right)

/-- The nonexceptional elements in one dyadic block. -/
def squarefreeBlock (A : Finset ℕ) (i j : ℕ) : Finset ℕ :=
  (richPart A).filter fun a ↦ blockIndex a = (i, j)

/-- The finite set of cores actually occurring in a block. -/
def squarefreeBlockCoreSet (A : Finset ℕ) (i j : ℕ) : Finset ℕ :=
  (squarefreeBlock A i j).image fun a ↦ (blockCoordinates a).core

@[simp] theorem mem_squarefreeBlock {A : Finset ℕ} {i j a : ℕ} :
    a ∈ squarefreeBlock A i j ↔
      a ∈ A ∧ HasTwoPrimeFactors a ∧ blockIndex a = (i, j) := by
  simp [squarefreeBlock, and_assoc]

theorem blockCoordinates_left_mem {a : ℕ} (ha : HasTwoPrimeFactors a) :
    (blockCoordinates a).left ∈
      dyadicPrimeBlock (dyadicIndex (blockCoordinates a).left) :=
  prime_mem_dyadicPrimeBlock (blockCoordinates_spec ha).2.1

theorem blockCoordinates_right_mem {a : ℕ} (ha : HasTwoPrimeFactors a) :
    (blockCoordinates a).right ∈
      dyadicPrimeBlock (dyadicIndex (blockCoordinates a).right) :=
  prime_mem_dyadicPrimeBlock (blockCoordinates_spec ha).2.2.1

/-- The left block index never exceeds the right block index. -/
theorem blockIndex_fst_le_snd {a : ℕ} (ha : HasTwoPrimeFactors a) :
    (blockIndex a).1 ≤ (blockIndex a).2 := by
  have hp := blockCoordinates_left_mem ha
  have hq := blockCoordinates_right_mem ha
  by_contra h
  have hpow : 2 ^ ((blockIndex a).2 + 1) ≤ 2 ^ (blockIndex a).1 :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpq := (blockCoordinates_spec ha).2.2.2.1
  have hp_low := lower_lt_of_mem_dyadicPrimeBlock hp
  have hq_up := le_upper_of_mem_dyadicPrimeBlock hq
  simp only [blockIndex] at hpow hp_low hq_up
  omega

/-- The chosen coordinates really form an arithmetic core edge. -/
theorem blockCoordinates_coreGraph {A : Finset ℕ} {a : ℕ}
    (haA : a ∈ A) (ha : HasTwoPrimeFactors a) :
    CoreGraph A (blockCoordinates a).core (blockCoordinates a).left
      (blockCoordinates a).right := by
  let z := blockCoordinates a
  have hz := blockCoordinates_spec ha
  have hcore_ne : z.core ≠ 0 := by
    intro hc
    change (blockCoordinates a).core = 0 at hc
    have haz : a = 0 := by simpa [hc] using hz.1
    exact (Nat.ne_of_gt ha.1) haz
  have hleft : PrimeAboveCore z.core z.left := by
    refine ⟨hz.2.1, ?_⟩
    intro r hrp hrd
    apply hz.2.2.2.2.2 r
    exact Nat.mem_primeFactors.mpr ⟨hrp, hrd, hcore_ne⟩
  have hright : PrimeAboveCore z.core z.right := by
    refine ⟨hz.2.2.1, ?_⟩
    intro r hrp hrd
    exact (hleft.2 r hrp hrd).trans hz.2.2.2.1
  exact {
    core_pos := Nat.pos_of_ne_zero hcore_ne
    left_above := hleft
    right_above := hright
    endpoint_ne := ne_of_lt hz.2.2.2.1
    mem := by rw [← hz.1]; exact haA }

/-- The graph on two dyadic prime blocks, with the core as colour. -/
noncomputable def blockCoreGraph (A : Finset ℕ) (i j : ℕ) :
    squarefreeBlockCoreSet A i j → dyadicPrimeBlock i → dyadicPrimeBlock j → Prop :=
  fun c p q ↦ CoreGraph A c.1 p.1 q.1

/-- Admissibility prevents a rectangle from appearing in two distinct
core colours. -/
theorem blockCoreGraph_noRepeatedRectangle {A : Finset ℕ} {n i j : ℕ}
    (hA : RequiredCondition A n) :
    ColoredGraph.NoRepeatedRectangle (blockCoreGraph A i j) := by
  intro c d hcd p q r s hc hd
  apply hcd
  apply Subtype.ext
  apply coreGraph_no_double_rectangle hA
  · exact {
      left_ne := fun hpq ↦ hc.1 (Subtype.ext hpq)
      right_ne := fun hrs ↦ hc.2.1 (Subtype.ext hrs)
      nw := hc.2.2.1
      ne := hc.2.2.2.2.1
      sw := hc.2.2.2.1
      se := hc.2.2.2.2.2 }
  · exact {
      left_ne := fun hpq ↦ hd.1 (Subtype.ext hpq)
      right_ne := fun hrs ↦ hd.2.1 (Subtype.ext hrs)
      nw := hd.2.2.1
      ne := hd.2.2.2.2.1
      sw := hd.2.2.2.1
      se := hd.2.2.2.2.2 }

/-- Edges of a finite bipartite graph, with the right coordinate placed
first to match the summation order in `ColoredGraph.edgeCount`. -/
def FiniteGraphEdge {L R : Type*} (G : L → R → Prop) :=
  {e : R × L // G e.2 e.1}

noncomputable instance {L R : Type*} [Fintype L] [Fintype R]
    (G : L → R → Prop) : Fintype (FiniteGraphEdge G) := by
  classical
  exact Subtype.fintype _

theorem edgeCount_eq_card_finiteGraphEdge {L R : Type*}
    [Fintype L] [Fintype R] (G : L → R → Prop) :
    ColoredGraph.edgeCount G = (Fintype.card (FiniteGraphEdge G) : ℝ) := by
  classical
  let s : Finset (R × L) :=
    ((Finset.univ : Finset R).product Finset.univ).filter
      (fun e ↦ G e.2 e.1)
  let e : FiniteGraphEdge G ≃ s := {
    toFun := fun z ↦ ⟨z.1, by simp [s, z.2]⟩
    invFun := fun z ↦ ⟨z.1, by simpa [s] using z.2⟩
    left_inv := fun z ↦ by cases z; rfl
    right_inv := fun z ↦ by cases z; rfl }
  have hcard : Fintype.card (FiniteGraphEdge G) = s.card := by
    simpa using Fintype.card_congr e
  rw [hcard]
  calc
    ColoredGraph.edgeCount G =
        ∑ z ∈ (Finset.univ : Finset R).product (Finset.univ : Finset L),
          if G z.2 z.1 then (1 : ℝ) else 0 := by
      simpa [ColoredGraph.edgeCount, ColoredGraph.edgeIndicator] using
        (Finset.sum_product (Finset.univ : Finset R) (Finset.univ : Finset L)
          (fun z : R × L ↦ if G z.2 z.1 then (1 : ℝ) else 0)).symm
    _ = (s.card : ℝ) := by simpa [s] using
      (Finset.sum_boole (R := ℝ) (fun z : R × L ↦ G z.2 z.1)
        ((Finset.univ : Finset R).product (Finset.univ : Finset L)))

/-- The finite type of all edges in the core-coloured graph of a block. -/
def BlockGraphEdge (A : Finset ℕ) (i j : ℕ) :=
  {e : squarefreeBlockCoreSet A i j ×
      (dyadicPrimeBlock i × dyadicPrimeBlock j) //
    blockCoreGraph A i j e.1 e.2.1 e.2.2}

noncomputable instance (A : Finset ℕ) (i j : ℕ) :
    Fintype (BlockGraphEdge A i j) := by
  classical
  exact Subtype.fintype _

/-- Splitting a coloured edge into its colour and its underlying graph
edge. -/
noncomputable def blockGraphEdgeEquivSigma (A : Finset ℕ) (i j : ℕ) :
    BlockGraphEdge A i j ≃
      Σ c : squarefreeBlockCoreSet A i j, FiniteGraphEdge (blockCoreGraph A i j c) where
  toFun e := ⟨e.1.1, ⟨(e.1.2.2, e.1.2.1), e.2⟩⟩
  invFun e := ⟨(e.1, (e.2.1.2, e.2.1.1)), e.2.2⟩
  left_inv e := by cases e with | mk e he => cases e; rfl
  right_inv e := by cases e with | mk c e => cases e with | mk e he => cases e; rfl

/-- A member of a block, sent to its core-coloured graph edge. -/
noncomputable def blockToGraphEdge (A : Finset ℕ) (i j : ℕ)
    (a : squarefreeBlock A i j) : BlockGraphEdge A i j := by
  have ha := (mem_squarefreeBlock.1 a.property).2.1
  have hidx := (mem_squarefreeBlock.1 a.property).2.2
  let z := blockCoordinates a.1
  have hc : z.core ∈ squarefreeBlockCoreSet A i j := by
    refine Finset.mem_image.2 ⟨a.1, a.property, ?_⟩
    rfl
  have hpidx : dyadicIndex z.left = i := by
    simpa [blockIndex, z] using congrArg Prod.fst hidx
  have hqidx : dyadicIndex z.right = j := by
    simpa [blockIndex, z] using congrArg Prod.snd hidx
  have hp : z.left ∈ dyadicPrimeBlock i := by
    rw [← hpidx]
    exact blockCoordinates_left_mem ha
  have hq : z.right ∈ dyadicPrimeBlock j := by
    rw [← hqidx]
    exact blockCoordinates_right_mem ha
  exact ⟨⟨⟨z.core, hc⟩, ⟨⟨z.left, hp⟩, ⟨z.right, hq⟩⟩⟩,
    blockCoordinates_coreGraph (mem_squarefreeBlock.1 a.property).1 ha⟩

/-- The block-to-edge map is injective; uniqueness of the two-largest-prime
decomposition is the key point. -/
theorem blockToGraphEdge_injective (A : Finset ℕ) (i j : ℕ) :
    Function.Injective (blockToGraphEdge A i j) := by
  intro a b hab
  apply Subtype.ext
  have ha := (mem_squarefreeBlock.1 a.property).2.1
  have hb := (mem_squarefreeBlock.1 b.property).2.1
  apply blockCoordinates_injective ha hb
  apply BlockCoordinates.ext
  · exact congrArg (fun e : BlockGraphEdge A i j ↦ e.1.1.1) hab
  · exact congrArg (fun e : BlockGraphEdge A i j ↦ e.1.2.1.1) hab
  · exact congrArg (fun e : BlockGraphEdge A i j ↦ e.1.2.2.1) hab

/-- The cardinality of the edge subtype is the analytic `edgeCount`, summed
over all cores. -/
theorem card_blockGraphEdge_eq_sum_edgeCount (A : Finset ℕ) (i j : ℕ) :
    (Fintype.card (BlockGraphEdge A i j) : ℝ) =
      ∑ c : squarefreeBlockCoreSet A i j,
        ColoredGraph.edgeCount (blockCoreGraph A i j c) := by
  classical
  rw [Fintype.card_congr (blockGraphEdgeEquivSigma A i j),
    Fintype.card_sigma]
  push_cast
  apply Finset.sum_congr rfl
  intro c hc
  rw [edgeCount_eq_card_finiteGraphEdge]

/-- Every represented element supplies a distinct edge.  We deliberately
allow the graph to contain additional arithmetic edges; monotonicity is all
that the upper bound needs. -/
theorem card_squarefreeBlock_le_sum_edgeCount (A : Finset ℕ) (i j : ℕ) :
    ((squarefreeBlock A i j).card : ℝ) ≤
      ∑ c : squarefreeBlockCoreSet A i j,
        ColoredGraph.edgeCount (blockCoreGraph A i j c) := by
  rw [← card_blockGraphEdge_eq_sum_edgeCount]
  have h := Fintype.card_le_of_injective
    (f := blockToGraphEdge A i j) (blockToGraphEdge_injective A i j)
  have h' : (squarefreeBlock A i j).card ≤
      Fintype.card (BlockGraphEdge A i j) := by simpa using h
  exact_mod_cast h'

/-- The radical form of `T^(3/4)`, kept separate from the upper-bound
assembly to avoid real powers in finite estimates. -/
noncomputable def blockThreeQuarterRoot (x : ℝ) : ℝ :=
  Real.sqrt (x * Real.sqrt x)

private theorem coloredKST_block_radical_eq {T M N : ℝ}
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    Real.sqrt (M * N) * Real.sqrt (T * Real.sqrt (T * M ^ 2 * N ^ 2)) =
      blockThreeQuarterRoot T * (M * N) := by
  have hMN : 0 ≤ M * N := mul_nonneg hM hN
  have hinner : Real.sqrt (T * M ^ 2 * N ^ 2) =
      Real.sqrt T * (M * N) := by
    rw [show T * M ^ 2 * N ^ 2 = T * (M * N) ^ 2 by ring]
    rw [Real.sqrt_mul hT, Real.sqrt_sq hMN]
  have hleft : 0 ≤ Real.sqrt (M * N) *
      Real.sqrt (T * Real.sqrt (T * M ^ 2 * N ^ 2)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hright : 0 ≤ blockThreeQuarterRoot T * (M * N) :=
    mul_nonneg (Real.sqrt_nonneg _) hMN
  apply (sq_eq_sq₀ hleft hright).mp
  rw [mul_pow, Real.sq_sqrt hMN]
  rw [Real.sq_sqrt (mul_nonneg hT (Real.sqrt_nonneg _))]
  rw [blockThreeQuarterRoot, mul_pow,
    Real.sq_sqrt (mul_nonneg hT (Real.sqrt_nonneg T)), hinner]
  ring

/-- The explicit three terms furnished by coloured KST for one block. -/
noncomputable def squarefreeBlockBound (A : Finset ℕ) (i j : ℕ) : ℝ :=
  let T := (squarefreeBlockCoreSet A i j).card
  let M := (dyadicPrimeBlock i).card
  let N := (dyadicPrimeBlock j).card
  2 * (T : ℝ) * N +
    2 * (T : ℝ) * M * Real.sqrt (N : ℝ) +
    2 * blockThreeQuarterRoot (T : ℝ) * M * N

/-- Coloured KST, specialized to a single arithmetic block and written as
`T N + T M sqrt N + T^(3/4) M N` with explicit constant two. -/
theorem sum_blockCoreGraph_edgeCount_le {A : Finset ℕ} {n i j : ℕ}
    (hA : RequiredCondition A n) :
    (∑ c : squarefreeBlockCoreSet A i j,
        ColoredGraph.edgeCount (blockCoreGraph A i j c)) ≤
      squarefreeBlockBound A i j := by
  calc
    (∑ c : squarefreeBlockCoreSet A i j,
        ColoredGraph.edgeCount (blockCoreGraph A i j c)) ≤
        2 * ((squarefreeBlockCoreSet A i j).card : ℝ) * (dyadicPrimeBlock j).card +
          2 * ((squarefreeBlockCoreSet A i j).card : ℝ) *
            (dyadicPrimeBlock i).card *
              Real.sqrt ((dyadicPrimeBlock j).card : ℝ) +
          2 * Real.sqrt (((dyadicPrimeBlock i).card : ℝ) *
              (dyadicPrimeBlock j).card) *
            Real.sqrt (((squarefreeBlockCoreSet A i j).card : ℝ) *
              Real.sqrt (((squarefreeBlockCoreSet A i j).card : ℝ) *
                ((dyadicPrimeBlock i).card : ℝ) ^ 2 *
                ((dyadicPrimeBlock j).card : ℝ) ^ 2)) :=
      by simpa only [Fintype.card_coe] using
        (ColoredGraph.sum_edgeCount_le (blockCoreGraph A i j)
          (blockCoreGraph_noRepeatedRectangle hA))
    _ = squarefreeBlockBound A i j := by
      have hrad := coloredKST_block_radical_eq
        (Nat.cast_nonneg (squarefreeBlockCoreSet A i j).card)
        (Nat.cast_nonneg (dyadicPrimeBlock i).card)
        (Nat.cast_nonneg (dyadicPrimeBlock j).card)
      rw [show 2 * Real.sqrt (((dyadicPrimeBlock i).card : ℝ) *
              (dyadicPrimeBlock j).card) *
            Real.sqrt (((squarefreeBlockCoreSet A i j).card : ℝ) *
              Real.sqrt (((squarefreeBlockCoreSet A i j).card : ℝ) *
                ((dyadicPrimeBlock i).card : ℝ) ^ 2 *
                ((dyadicPrimeBlock j).card : ℝ) ^ 2)) =
          2 * (Real.sqrt (((dyadicPrimeBlock i).card : ℝ) *
              (dyadicPrimeBlock j).card) *
            Real.sqrt (((squarefreeBlockCoreSet A i j).card : ℝ) *
              Real.sqrt (((squarefreeBlockCoreSet A i j).card : ℝ) *
                ((dyadicPrimeBlock i).card : ℝ) ^ 2 *
                ((dyadicPrimeBlock j).card : ℝ) ^ 2))) by ring,
        hrad]
      simp only [squarefreeBlockBound]
      ring

/-- The resulting blockwise cardinality estimate. -/
theorem card_squarefreeBlock_le_bound {A : Finset ℕ} {n i j : ℕ}
    (hA : RequiredCondition A n) :
    ((squarefreeBlock A i j).card : ℝ) ≤ squarefreeBlockBound A i j :=
  (card_squarefreeBlock_le_sum_edgeCount A i j).trans
    (sum_blockCoreGraph_edgeCount_le hA)

/-- The finite set of dyadic index pairs actually occupied by represented
elements. -/
def occupiedBlockIndices (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  (richPart A).image blockIndex

@[simp] theorem mem_occupiedBlockIndices {A : Finset ℕ} {ij : ℕ × ℕ} :
    ij ∈ occupiedBlockIndices A ↔ ∃ a ∈ richPart A, blockIndex a = ij := by
  simp [occupiedBlockIndices]

/-- Exact partition of the rich part into its occupied dyadic blocks. -/
theorem sum_card_squarefreeBlock (A : Finset ℕ) :
    ∑ ij ∈ occupiedBlockIndices A,
      (squarefreeBlock A ij.1 ij.2).card = (richPart A).card := by
  classical
  have hmap : ∀ a ∈ richPart A, blockIndex a ∈ occupiedBlockIndices A := by
    intro a ha
    exact Finset.mem_image.2 ⟨a, ha, rfl⟩
  simpa [squarefreeBlock] using
    (Finset.sum_fiberwise_of_maps_to hmap (fun _a ↦ (1 : ℕ)))

/-- Every occupied block has ordered indices. -/
theorem occupiedBlockIndices_fst_le_snd {A : Finset ℕ} {ij : ℕ × ℕ}
    (hij : ij ∈ occupiedBlockIndices A) : ij.1 ≤ ij.2 := by
  obtain ⟨a, ha, rfl⟩ := mem_occupiedBlockIndices.1 hij
  exact blockIndex_fst_le_snd (mem_richPart.1 ha).2

theorem mem_squarefreeBlockCoreSet {A : Finset ℕ} {i j c : ℕ} :
    c ∈ squarefreeBlockCoreSet A i j ↔
      ∃ a ∈ squarefreeBlock A i j, (blockCoordinates a).core = c := by
  simp [squarefreeBlockCoreSet]

/-- Arithmetic data carried by every core which occurs in a block. -/
theorem squarefreeBlockCoreSet_spec {A : Finset ℕ} {n i j c : ℕ}
    (hA : RequiredCondition A n) (hc : c ∈ squarefreeBlockCoreSet A i j) :
    0 < c ∧ Squarefree c ∧ c * 2 ^ i * 2 ^ j ≤ n ∧
      ∀ r ∈ c.primeFactors, r < 2 ^ (i + 1) := by
  obtain ⟨a, haBlock, hca⟩ := mem_squarefreeBlockCoreSet.1 hc
  have haData := (mem_squarefreeBlock.1 haBlock).2.1
  have hidx := (mem_squarefreeBlock.1 haBlock).2.2
  have hz := blockCoordinates_spec haData
  have hgraph := blockCoordinates_coreGraph
    (mem_squarefreeBlock.1 haBlock).1 haData
  have hpidx : dyadicIndex (blockCoordinates a).left = i := by
    simpa [blockIndex] using congrArg Prod.fst hidx
  have hqidx : dyadicIndex (blockCoordinates a).right = j := by
    simpa [blockIndex] using congrArg Prod.snd hidx
  have hp := blockCoordinates_left_mem haData
  have hq := blockCoordinates_right_mem haData
  rw [hpidx] at hp
  rw [hqidx] at hq
  have ha_le : a ≤ n := (Finset.mem_Ioc.1
    (hA.1 (mem_squarefreeBlock.1 haBlock).1)).2
  subst c
  refine ⟨hgraph.core_pos, hz.2.2.2.2.1, ?_, ?_⟩
  · calc
      (blockCoordinates a).core * 2 ^ i * 2 ^ j ≤
          (blockCoordinates a).core * (blockCoordinates a).left *
            (blockCoordinates a).right := by
        gcongr
        · exact (lower_lt_of_mem_dyadicPrimeBlock hp).le
        · exact (lower_lt_of_mem_dyadicPrimeBlock hq).le
      _ = a := hz.1.symm
      _ ≤ n := ha_le
  · intro r hr
    exact (hz.2.2.2.2.2 r hr).trans_le
      (le_upper_of_mem_dyadicPrimeBlock hp)

/-- The unconditional finite squarefree cover over the actually occupied
dyadic blocks.  Its summand is exactly the three-term coloured-KST bound. -/
theorem card_le_exceptional_add_sum_squarefreeBlockBound
    {A : Finset ℕ} {n : ℕ} (hA : RequiredCondition A n)
    (hsf : ∀ a ∈ A, Squarefree a) :
    (A.card : ℝ) ≤ (exceptionalPart A).card +
      ∑ ij ∈ occupiedBlockIndices A,
        squarefreeBlockBound A ij.1 ij.2 := by
  have hpos : ∀ a ∈ A, 0 < a := by
    intro a ha
    exact (Finset.mem_Ioc.1 (hA.1 ha)).1
  have hpart := card_exceptionalPart_add_card_richPart hpos hsf
  have hfiber := sum_card_squarefreeBlock A
  calc
    (A.card : ℝ) =
        (exceptionalPart A).card + (richPart A).card := by
      exact_mod_cast hpart.symm
    _ = (exceptionalPart A).card +
        ∑ ij ∈ occupiedBlockIndices A,
          ((squarefreeBlock A ij.1 ij.2).card : ℝ) := by
      rw [← Nat.cast_sum, hfiber]
    _ ≤ (exceptionalPart A).card +
        ∑ ij ∈ occupiedBlockIndices A,
          squarefreeBlockBound A ij.1 ij.2 := by
      gcongr with ij hij
      exact card_squarefreeBlock_le_bound hA

/-- A positive squarefree integer with fewer than two prime factors is
either `1` or prime. -/
theorem eq_one_or_prime_of_squarefree_card_primeFactors_lt_two {a : ℕ}
    (ha : 0 < a) (hsf : Squarefree a) (hcard : a.primeFactors.card < 2) :
    a = 1 ∨ a.Prime := by
  have hc : a.primeFactors.card = 0 ∨ a.primeFactors.card = 1 := by omega
  rcases hc with hc | hc
  · left
    have hempty : a.primeFactors = ∅ := Finset.card_eq_zero.mp hc
    have hp := Nat.prod_primeFactors_of_squarefree hsf
    simpa [hempty] using hp.symm
  · right
    exact Nat.squarefree_and_prime_pow_iff_prime.mp
      ⟨hsf, isPrimePow_iff_card_primeFactors_eq_one.mpr hc⟩

/-- The exceptional set consists of `1` and primes, and hence costs at most
`1+π(n)`. -/
theorem exceptionalPart_card_le_one_add_primeCounting
    {A : Finset ℕ} {n : ℕ} (hA : RequiredCondition A n)
    (hsf : ∀ a ∈ A, Squarefree a) :
    (exceptionalPart A).card ≤ 1 + Nat.primeCounting n := by
  have hsub : exceptionalPart A ⊆ insert 1 n.primesLE := by
    intro a ha
    have hm := mem_exceptionalPart.1 ha
    have hIoc := Finset.mem_Ioc.1 (hA.1 hm.1)
    rcases eq_one_or_prime_of_squarefree_card_primeFactors_lt_two
        hIoc.1 (hsf a hm.1) hm.2 with rfl | hp
    · simp
    · simp [Nat.mem_primesLE, hp, hIoc.2]
  calc
    (exceptionalPart A).card ≤ (insert 1 n.primesLE).card :=
      Finset.card_le_card hsub
    _ ≤ 1 + n.primesLE.card := by
      simpa [Nat.add_comm] using Finset.card_insert_le 1 n.primesLE
    _ = 1 + Nat.primeCounting n := by rw [Nat.primesLE_card_eq_primeCounting]

/-- The right endpoint of every occupied block is at most `n`, hence its
dyadic index is at most `log₂ n`. -/
theorem occupiedBlockIndices_snd_le_log {A : Finset ℕ} {n : ℕ}
    (hA : RequiredCondition A n) {ij : ℕ × ℕ}
    (hij : ij ∈ occupiedBlockIndices A) : ij.2 ≤ Nat.log 2 n := by
  obtain ⟨a, haRich, hindex⟩ := mem_occupiedBlockIndices.1 hij
  have haA := (mem_richPart.1 haRich).1
  have haData := (mem_richPart.1 haRich).2
  let q := (blockCoordinates a).right
  have hqmem := blockCoordinates_right_mem haData
  have hqidx : dyadicIndex q = ij.2 := by
    simpa [blockIndex, q] using congrArg Prod.snd hindex
  rw [hqidx] at hqmem
  have hq_dvd : q ∣ a := by
    refine ⟨(blockCoordinates a).core * (blockCoordinates a).left, ?_⟩
    calc
      a = (blockCoordinates a).core * (blockCoordinates a).left * q :=
        blockCoordinates_value haData
      _ = q * ((blockCoordinates a).core * (blockCoordinates a).left) := by
        ring
  have hq_le_a : q ≤ a := Nat.le_of_dvd haData.1 hq_dvd
  have ha_le_n : a ≤ n := (Finset.mem_Ioc.1 (hA.1 haA)).2
  have hn : n ≠ 0 := by
    have hqpos := (prime_of_mem_dyadicPrimeBlock hqmem).pos
    omega
  apply (Nat.le_log_iff_pow_le (by norm_num) hn).2
  exact (lower_lt_of_mem_dyadicPrimeBlock hqmem).le.trans
    (hq_le_a.trans ha_le_n)

/-- Both indices of an occupied pair lie in the explicit logarithmic range. -/
theorem occupiedBlockIndices_lt_log_add_one {A : Finset ℕ} {n : ℕ}
    (hA : RequiredCondition A n) {ij : ℕ × ℕ}
    (hij : ij ∈ occupiedBlockIndices A) :
    ij.1 < Nat.log 2 n + 1 ∧ ij.2 < Nat.log 2 n + 1 := by
  have hord := occupiedBlockIndices_fst_le_snd hij
  have hj := occupiedBlockIndices_snd_le_log hA hij
  omega

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/CoreEstimate.lean` -/

section
/-!
# Erdős Problem 888: the one-dimensional and squarefree-core sums

This file isolates the analytic assembly in Lemmas 7.1 and 7.2 of the
mathematical proof.  The one-dimensional dyadic estimate is completely
explicit.  For the core estimate we define the exact `(largest prime, old
core)` double sum and prove the small/large-prime splitting lemma.  Its four
hypotheses are the interfaces supplied by the Euler-product and primorial
estimates: a small-prime fiber estimate, a large-prime fiber estimate, a
bounded initial series, and a reciprocal-square tail estimate.

Keeping those inputs as hypotheses makes this module independent of the
particular explicit constants chosen in `PrimeEstimates`.
-/

open Filter
namespace CoreEstimate

noncomputable section

/-- The regularized logarithmic weight used in the dyadic proof. -/
abbrev logWeight (x : ℝ) : ℝ := lambda x

lemma logWeight_pos_of_one_le {x : ℝ} (hx : 1 ≤ x) : 0 < logWeight x := by
  exact lambda_pos hx

/-- The finite one-dimensional sum after writing a dyadic variable as
`X = 2^j · ρ`. -/
def dyadicXSum (A ρ : ℝ) (J : ℕ) : ℝ :=
  ∑ j ∈ Finset.range J,
    1 / (((2 : ℝ) ^ j * ρ) * logWeight (A / (2 : ℝ) ^ j))

/-- A general half-logarithm comparison.  If `q² ≤ A`, division by `q`
loses at most a factor two in the regularized logarithmic weight.  This is
also the denominator comparison used in both ranges of the core sum. -/
lemma logWeight_le_two_mul_div {A q : ℝ} (hq : 1 ≤ q) (hqA : q ^ 2 ≤ A) :
    logWeight A ≤ 2 * logWeight (A / q) := by
  have hqpos : 0 < q := zero_lt_one.trans_le hq
  have hApos : 0 < A := (sq_pos_of_pos hqpos).trans_le hqA
  have hratio : 1 ≤ A / q ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hqpos)]
    simpa using hqA
  have hlogratio : 0 ≤ Real.log (A / q ^ 2) := Real.log_nonneg hratio
  rw [Real.log_div hApos.ne' (sq_pos_of_pos hqpos).ne', Real.log_pow] at hlogratio
  norm_num at hlogratio
  change lambda A ≤ 2 * lambda (A / q)
  rw [lambda_eq_one_add_log hApos.ne',
    lambda_eq_one_add_log (div_pos hApos hqpos).ne',
    Real.log_div hApos.ne' hqpos.ne']
  linarith

/-- The large-prime denominator comparison in Lemma 7.2.  The size condition
`d r³ ≤ K n` gives `r/K ≤ n/(d r²)`, while `K² ≤ r` loses at most a
factor two in `lambda`. -/
lemma logWeight_nat_le_two_core_denominator
    {K r n d : ℕ} (hK : 1 ≤ K) (hr : K ^ 2 ≤ r) (hd : 1 ≤ d)
    (hsize : d * r ^ 3 ≤ K * n) :
    logWeight r ≤
      2 * logWeight ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2)) := by
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : 0 < K := by omega
  have hrposNat : 0 < r := (pow_pos hKpos 2).trans_le hr
  have hrR : (0 : ℝ) < r := by
    exact_mod_cast hrposNat
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hquot : (r : ℝ) / K ≤
      (n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < K)
      (mul_pos hdR (sq_pos_of_pos hrR))]
    have hsizeR : (d : ℝ) * (r : ℝ) ^ 3 ≤ (K : ℝ) * n := by
      exact_mod_cast hsize
    nlinarith
  calc
    logWeight r ≤ 2 * logWeight ((r : ℝ) / K) := by
      apply logWeight_le_two_mul_div hKR
      exact_mod_cast hr
    _ ≤ 2 * logWeight ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2)) := by
      gcongr
      exact lambda_mono (div_pos hrR (by positivity)) hquot

/-- Nonemptiness of a block gives enough room to compare the logarithmic
weight at `A / 2^j` with the one at `A`.

The hypothesis is the normalized form of `X ≤ n/(cX)`, namely
`(2^j)^2 ρ ≤ A`, where `A = n/(cρ)`. -/
lemma logWeight_le_two_mul_dyadic
    {A ρ : ℝ} {j : ℕ} (hρ : 1 ≤ ρ)
    (hroom : ((2 : ℝ) ^ j) ^ 2 * ρ ≤ A) :
    logWeight A ≤ 2 * logWeight (A / (2 : ℝ) ^ j) := by
  have hq1 : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  apply logWeight_le_two_mul_div hq1
  exact (le_mul_of_one_le_right (sq_nonneg _) hρ).trans hroom

/-- **Lemma 7.1 (one-dimensional `X`-sum), explicit form.**

The constant `4` is absolute.  The finite range can be any initial range of
dyadic exponents; `hroom` is precisely the normalized nonempty-block
condition. -/
theorem dyadicXSum_le
    {A ρ : ℝ} {J : ℕ} (hA : 1 ≤ A) (hρ : 1 ≤ ρ)
    (hroom : ∀ j < J, ((2 : ℝ) ^ j) ^ 2 * ρ ≤ A) :
    dyadicXSum A ρ J ≤ 4 / (ρ * logWeight A) := by
  have hρpos : 0 < ρ := zero_lt_one.trans_le hρ
  have hLApos : 0 < logWeight A := logWeight_pos_of_one_le hA
  unfold dyadicXSum
  calc
    (∑ j ∈ Finset.range J,
        1 / (((2 : ℝ) ^ j * ρ) * logWeight (A / (2 : ℝ) ^ j)))
        ≤ ∑ j ∈ Finset.range J,
          (2 / (ρ * logWeight A)) * (1 / 2 : ℝ) ^ j := by
      apply Finset.sum_le_sum
      intro j hj
      have hjJ : j < J := Finset.mem_range.mp hj
      have hq : 0 < (2 : ℝ) ^ j := pow_pos (by norm_num) _
      have hlogCompare := logWeight_le_two_mul_dyadic hρ (hroom j hjJ)
      have hAq1 : 1 ≤ A / (2 : ℝ) ^ j := by
        have hroomj := hroom j hjJ
        rw [le_div_iff₀ hq]
        have hq1 : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        simpa using (show (2 : ℝ) ^ j ≤ A from calc
          (2 : ℝ) ^ j ≤ ((2 : ℝ) ^ j) ^ 2 * ρ := by
            calc
              (2 : ℝ) ^ j ≤ ((2 : ℝ) ^ j) ^ 2 := by
                simpa [pow_two] using
                  (le_mul_of_one_le_right (le_of_lt hq) hq1)
              _ ≤ ((2 : ℝ) ^ j) ^ 2 * ρ := by
                exact le_mul_of_one_le_right (sq_nonneg _) hρ
          _ ≤ A := hroomj)
      have hLAqpos : 0 < logWeight (A / (2 : ℝ) ^ j) :=
        logWeight_pos_of_one_le hAq1
      have hinvLog : 1 / logWeight (A / (2 : ℝ) ^ j) ≤
          2 / logWeight A := by
        rw [div_le_div_iff₀ hLAqpos hLApos]
        simpa using hlogCompare
      have hinvLog' : (logWeight (A / (2 : ℝ) ^ j))⁻¹ ≤
          2 * (logWeight A)⁻¹ := by
        simpa only [one_div, div_eq_mul_inv, one_mul] using hinvLog
      have hpowInv : (((2 : ℝ) ^ j) * ρ)⁻¹ =
          ρ⁻¹ * (1 / 2 : ℝ) ^ j := by
        rw [mul_inv_rev, one_div, inv_pow]
      calc
        1 / (((2 : ℝ) ^ j * ρ) * logWeight (A / (2 : ℝ) ^ j)) =
            (ρ⁻¹ * (1 / 2 : ℝ) ^ j) *
              (logWeight (A / (2 : ℝ) ^ j))⁻¹ := by
              rw [one_div, mul_inv_rev, hpowInv]
              ring
        _
            ≤ ρ⁻¹ * (1 / 2 : ℝ) ^ j *
                (2 * (logWeight A)⁻¹) := by
              simpa [one_div] using
                (mul_le_mul_of_nonneg_left hinvLog' (by positivity :
                  0 ≤ ρ⁻¹ * (1 / 2 : ℝ) ^ j))
        _ = (2 * (ρ * logWeight A)⁻¹) * (1 / 2 : ℝ) ^ j := by
              rw [mul_inv_rev]
              ring
    _ ≤ (2 / (ρ * logWeight A)) * 2 := by
      rw [← Finset.mul_sum]
      gcongr
      have hg := geom_sum_Ico_le_of_lt_one (K := ℝ) (m := 0) (n := J)
        (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      norm_num at hg ⊢
      simpa [one_div, inv_pow] using hg
    _ = 4 / (ρ * logWeight A) := by ring

/-! ## The squarefree-core pair sum -/

/-- The reciprocal mass of squarefree `r`-smooth old cores in the exact
range arising after extracting the largest prime `r`.

The upper endpoint `K*n/r^3` is the integer form of `d r^3 ≤ K n`.
The denominator is the one in equation (7.7) of the mathematical proof. -/
def smoothCoreFiber (K n r : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 (K * n / r ^ 3),
    if Squarefree d ∧ ∀ p ∈ d.primeFactors, p < r then
      1 / ((d : ℝ) * logWeight ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2)))
    else 0

/-- The nontrivial (`c > 1`) part of the squarefree-core majorant, reindexed
as `c = d*r`, where `r` is the largest prime factor. -/
def squarefreeCorePairSum (K n : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 2 (K * n),
    if r.Prime then (1 / (r : ℝ) ^ 2) * smoothCoreFiber K n r else 0

/-- A convenient abbreviation for the positive series occurring in the
small-prime range. -/
def coreSeriesTerm (r : ℕ) : ℝ :=
  logWeight r / (r : ℝ) ^ 2

lemma coreSeriesTerm_nonneg (r : ℕ) : 0 ≤ coreSeriesTerm r := by
  by_cases hr : r = 0
  · simp [hr, coreSeriesTerm, lambda]
  · exact div_nonneg (lambda_pos (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr)).le
      (sq_nonneg _)

/-- The logarithmically weighted reciprocal-square series converges.  This
is the series budget used in the small-largest-prime range of Lemma 7.2. -/
theorem summable_coreSeriesTerm : Summable coreSeriesTerm := by
  have hcomp : ∀ r : ℕ, ‖coreSeriesTerm r‖ ≤
      1 / (r : ℝ) ^ 2 + 2 * (r : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro r
    by_cases hr0 : r = 0
    · subst r
      norm_num [coreSeriesTerm, lambda]
    · have hr : 0 < r := Nat.pos_of_ne_zero hr0
      have hrR : (0 : ℝ) < r := by exact_mod_cast hr
      have hlog := Real.log_natCast_le_rpow_div r
        (show (0 : ℝ) < 1 / 2 by norm_num)
      have hlam : logWeight r ≤ 1 + 2 * (r : ℝ) ^ (1 / 2 : ℝ) := by
        change lambda (r : ℝ) ≤ _
        rw [lambda_eq_one_add_log (by positivity)]
        norm_num at hlog ⊢
        linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (coreSeriesTerm_nonneg r)]
      calc
        coreSeriesTerm r ≤
            (1 + 2 * (r : ℝ) ^ (1 / 2 : ℝ)) / (r : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hlam (sq_nonneg _)
        _ = 1 / (r : ℝ) ^ 2 + 2 * (r : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [add_div, mul_div_assoc]
          congr 1
          rw [← Real.rpow_natCast]
          rw [← Real.rpow_sub hrR]
          norm_num
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun r ↦ norm_nonneg _) hcomp ?_
  exact (Real.summable_one_div_nat_pow.2 (by norm_num)).add
    ((Real.summable_nat_rpow.2 (by norm_num)).mul_left 2)

/-- A fixed uniform budget for every finite initial segment of the series in
the small-prime range. -/
theorem exists_uniform_coreSeries_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℕ,
      (∑ r ∈ Finset.Ico 2 R, coreSeriesTerm r) ≤ B := by
  refine ⟨∑' r : ℕ, coreSeriesTerm r,
    tsum_nonneg fun r ↦ coreSeriesTerm_nonneg r, ?_⟩
  intro R
  exact summable_coreSeriesTerm.sum_le_tsum (Finset.Ico 2 R)
    (fun r hr ↦ coreSeriesTerm_nonneg r)

/-- A single reciprocal square is bounded by the telescoping majorant
`1/(r-1) - 1/r`. -/
lemma reciprocalSquare_le_telescope {r : ℕ} (hr : 2 ≤ r) :
    1 / (r : ℝ) ^ 2 ≤ 1 / ((r - 1 : ℕ) : ℝ) - 1 / (r : ℝ) := by
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hrm : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  rw [hrm]
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have hrm0 : (r : ℝ) - 1 ≠ 0 := by linarith
  have heq : 1 / ((r : ℝ) - 1) - 1 / (r : ℝ) =
      1 / (((r : ℝ) - 1) * r) := by
    field_simp [hr0, hrm0]
    ring
  rw [heq]
  apply one_div_le_one_div_of_le
    (mul_pos (by linarith : (0 : ℝ) < r - 1) (by positivity : (0 : ℝ) < r))
  nlinarith

/-- The finite reciprocal-square tail has the explicit `2/R` bound. -/
theorem reciprocalSquare_Icc_le (R N : ℕ) (hR : 2 ≤ R) :
    (∑ r ∈ Finset.Icc R N, 1 / (r : ℝ) ^ 2) ≤ 2 / (R : ℝ) := by
  by_cases hRN : R ≤ N
  · have htel : (∑ r ∈ Finset.Icc R N,
        (1 / ((r - 1 : ℕ) : ℝ) - 1 / (r : ℝ))) =
        1 / ((R - 1 : ℕ) : ℝ) - 1 / (N : ℝ) := by
      induction N, hRN using Nat.le_induction with
      | base => simp
      | succ N hRN ih =>
          rw [Finset.sum_Icc_succ_top (by omega), ih]
          simp only [Nat.add_sub_cancel]
          ring
    calc
      (∑ r ∈ Finset.Icc R N, 1 / (r : ℝ) ^ 2) ≤
          ∑ r ∈ Finset.Icc R N,
            (1 / ((r - 1 : ℕ) : ℝ) - 1 / (r : ℝ)) := by
              apply Finset.sum_le_sum
              intro r hr
              exact reciprocalSquare_le_telescope
                (hR.trans (Finset.mem_Icc.mp hr).1)
      _ = 1 / ((R - 1 : ℕ) : ℝ) - 1 / (N : ℝ) := htel
      _ ≤ 1 / ((R - 1 : ℕ) : ℝ) := by
        have : 0 ≤ 1 / (N : ℝ) := by positivity
        linarith
      _ ≤ 2 / (R : ℝ) := by
        have hRR : (2 : ℝ) ≤ R := by exact_mod_cast hR
        have hRm : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ R), Nat.cast_one]
        rw [hRm]
        rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < R - 1)
          (by positivity : (0 : ℝ) < R)]
        nlinarith
  · have hempty : Finset.Icc R N = ∅ := Finset.Icc_eq_empty (by omega)
    simp [hempty, div_nonneg]

/-- **Lemma 7.2 (core sum), explicit split form.**

`R` is the cutoff (eventually a small constant times `log n`).  The two fiber
bounds are exactly what the primorial/Euler-product argument supplies.  The
last two hypotheses record, in finite explicit form, convergence of
`∑ logWeight(r)/r²` and the `O(1/R)` reciprocal-square tail. -/
theorem squarefreeCorePairSum_le
    {K n R : ℕ} {a b B D E : ℝ}
    (hR : 2 ≤ R)
    (hRN : R ≤ K * n)
    (hlog : logWeight n ≤ E * R)
    (hlogpos : 0 < logWeight n)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsmall : ∀ r ∈ Finset.Ico 2 R, r.Prime →
      (1 / (r : ℝ) ^ 2) * smoothCoreFiber K n r ≤
        a * coreSeriesTerm r / logWeight n)
    (hlarge : ∀ r ∈ Finset.Icc R (K * n), r.Prime →
      (1 / (r : ℝ) ^ 2) * smoothCoreFiber K n r ≤
        b / (r : ℝ) ^ 2)
    (hseries : (∑ r ∈ Finset.Ico 2 R, coreSeriesTerm r) ≤ B)
    (htail : (∑ r ∈ Finset.Icc R (K * n), 1 / (r : ℝ) ^ 2) ≤ D / R) :
    squarefreeCorePairSum K n ≤ (a * B + b * D * E) / logWeight n := by
  classical
  have hsplit : Finset.Icc 2 (K * n) =
      Finset.Ico 2 R ∪ Finset.Icc R (K * n) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
    omega
  rw [squarefreeCorePairSum, hsplit, Finset.sum_union]
  · calc
      (∑ r ∈ Finset.Ico 2 R,
          if r.Prime then (1 / (r : ℝ) ^ 2) * smoothCoreFiber K n r else 0) +
          (∑ r ∈ Finset.Icc R (K * n),
            if r.Prime then (1 / (r : ℝ) ^ 2) * smoothCoreFiber K n r else 0)
          ≤ (∑ r ∈ Finset.Ico 2 R,
              a * coreSeriesTerm r / logWeight n) +
            (∑ r ∈ Finset.Icc R (K * n), b / (r : ℝ) ^ 2) := by
        apply add_le_add
        · apply Finset.sum_le_sum
          intro r hr
          split_ifs with hp
          · exact hsmall r hr hp
          · have hr1 : (1 : ℝ) ≤ r := by
              exact_mod_cast (by
                have := (Finset.mem_Ico.mp hr).1
                omega : 1 ≤ r)
            have hlr : 0 < logWeight r := logWeight_pos_of_one_le hr1
            exact div_nonneg (mul_nonneg ha (by
              rw [coreSeriesTerm]
              exact div_nonneg hlr.le (sq_nonneg _))) hlogpos.le
        · apply Finset.sum_le_sum
          intro r hr
          split_ifs with hp
          · exact hlarge r hr hp
          · positivity
      _ = a * (∑ r ∈ Finset.Ico 2 R, coreSeriesTerm r) / logWeight n +
            b * (∑ r ∈ Finset.Icc R (K * n), 1 / (r : ℝ) ^ 2) := by
          simp only [div_eq_mul_inv]
          rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
          simp only [one_mul]
      _ ≤ a * B / logWeight n + b * (D / R) := by
          gcongr
      _ ≤ (a * B + b * D * E) / logWeight n := by
          have hRpos : (0 : ℝ) < R := by positivity
          have htailNonneg : 0 ≤ D / (R : ℝ) := by
            refine (Finset.sum_nonneg (fun r hr ↦ ?_)).trans htail
            positivity
          have hD : 0 ≤ D := by
            rcases div_nonneg_iff.mp htailNonneg with h | h
            · exact h.1
            · exfalso
              linarith [h.2]
          have hcut : D / (R : ℝ) ≤ D * E / logWeight n := by
            rw [div_le_div_iff₀ hRpos hlogpos]
            simpa [mul_assoc] using mul_le_mul_of_nonneg_left hlog hD
          rw [add_div]
          apply add_le_add le_rfl
          calc
            b * (D / (R : ℝ)) ≤ b * (D * E / logWeight n) :=
              mul_le_mul_of_nonneg_left hcut hb
            _ = b * D * E / logWeight n := by ring
  · exact Finset.disjoint_left.mpr fun r hrSmall hrLarge ↦ by
      have := (Finset.mem_Ico.mp hrSmall).2
      have := (Finset.mem_Icc.mp hrLarge).1
      omega

/-- Eventual wrapper for `squarefreeCorePairSum_le`.  This is the form used
when a fixed collection of constants has been obtained from prime estimates
and the cutoff `R n` has been chosen proportional to `log n`. -/
theorem eventually_squarefreeCorePairSum_le
    {K : ℕ} {R : ℕ → ℕ} {a b B D E : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hR : ∀ᶠ n : ℕ in atTop, 2 ≤ R n)
    (hRN : ∀ᶠ n : ℕ in atTop, R n ≤ K * n)
    (hlogpos : ∀ᶠ n : ℕ in atTop, 0 < logWeight n)
    (hlog : ∀ᶠ n : ℕ in atTop, logWeight n ≤ E * R n)
    (hsmall : ∀ᶠ n : ℕ in atTop, ∀ r ∈ Finset.Ico 2 (R n), r.Prime →
      (1 / (r : ℝ) ^ 2) * smoothCoreFiber K n r ≤
        a * coreSeriesTerm r / logWeight n)
    (hlarge : ∀ᶠ n : ℕ in atTop, ∀ r ∈ Finset.Icc (R n) (K * n), r.Prime →
      (1 / (r : ℝ) ^ 2) * smoothCoreFiber K n r ≤ b / (r : ℝ) ^ 2)
    (hseries : ∀ᶠ n : ℕ in atTop,
      (∑ r ∈ Finset.Ico 2 (R n), coreSeriesTerm r) ≤ B)
    (htail : ∀ᶠ n : ℕ in atTop,
      (∑ r ∈ Finset.Icc (R n) (K * n), 1 / (r : ℝ) ^ 2) ≤ D / R n) :
    ∀ᶠ n : ℕ in atTop,
      squarefreeCorePairSum K n ≤ (a * B + b * D * E) / logWeight n := by
  filter_upwards [hR, hRN, hlogpos, hlog, hsmall, hlarge, hseries, htail]
    with n hnR hnRN hnlogpos hnlog hnsmall hnlarge hnseries hntail
  exact squarefreeCorePairSum_le hnR hnRN hnlog hnlogpos ha hb
    hnsmall hnlarge hnseries hntail

end
end CoreEstimate

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/CoreFibers.lean` -/

section
/-!
# Arithmetic estimates for the squarefree-core fibers

This file supplies the two genuinely arithmetic hypotheses of
`CoreEstimate.eventually_squarefreeCorePairSum_le`.  The cutoff is a small
constant multiple of `log n`.  Below it, the product of the eligible primes
forces every squarefree smooth core to be at most `n^(1/2)` on the logarithmic
scale.  Above it, the constraint `d * r^3 ≤ K * n` gives the required
denominator comparison.  In both ranges, a finite Euler-product expansion
bounds the reciprocal mass of the old cores.
-/

open Filter Finset Real
namespace CoreFibers

noncomputable section

/-- The positive rate which absorbs both the primorial and the factor `r²`. -/
def cutoffRate : ℝ := Real.log 4 + 2

lemma cutoffRate_pos : 0 < cutoffRate := by
  unfold cutoffRate
  have : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  linarith

/-- A sufficiently small constant multiple of `log n`. -/
def coreCutoff (n : ℕ) : ℕ :=
  ⌊Real.log (n : ℝ) / (2 * cutoffRate)⌋₊

/-- The set of old cores occurring in `smoothCoreFiber`. -/
def eligibleCores (K n r : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (K * n / r ^ 3)).filter fun d ↦
    Squarefree d ∧ ∀ p ∈ d.primeFactors, p < r

lemma smoothCoreFiber_eq_sum_eligible (K n r : ℕ) :
    CoreEstimate.smoothCoreFiber K n r =
      ∑ d ∈ eligibleCores K n r,
        1 / ((d : ℝ) * CoreEstimate.logWeight
          ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2))) := by
  classical
  rw [CoreEstimate.smoothCoreFiber, eligibleCores]
  simp only [Finset.sum_filter]

lemma eligibleCores_pos {K n r d : ℕ} (hd : d ∈ eligibleCores K n r) : 0 < d := by
  exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1

lemma eligibleCores_squarefree {K n r d : ℕ} (hd : d ∈ eligibleCores K n r) :
    Squarefree d :=
  (Finset.mem_filter.mp hd).2.1

lemma eligibleCores_primeFactors_lt {K n r d p : ℕ}
    (hd : d ∈ eligibleCores K n r) (hp : p ∈ d.primeFactors) : p < r :=
  (Finset.mem_filter.mp hd).2.2 p hp

lemma eligibleCores_primeFactors_subset {K n r d : ℕ}
    (hd : d ∈ eligibleCores K n r) :
    d.primeFactors ⊆ primesUpTo r := by
  intro p hp
  rw [mem_primesUpTo]
  exact ⟨Nat.prime_of_mem_primeFactors hp,
    (eligibleCores_primeFactors_lt hd hp).le⟩

private lemma primeFactors_injective_on_eligible (K n r : ℕ) :
    Set.InjOn Nat.primeFactors (eligibleCores K n r : Set ℕ) := by
  intro d hd e he hde
  have hdsf := eligibleCores_squarefree hd
  have hesf := eligibleCores_squarefree he
  calc
    d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hdsf).symm
    _ = ∏ p ∈ e.primeFactors, p := by rw [hde]
    _ = e := Nat.prod_primeFactors_of_squarefree hesf

private lemma reciprocal_eq_primeFactors_product {d : ℕ} (hd : Squarefree d) :
    (1 / (d : ℝ)) = ∏ p ∈ d.primeFactors, (1 / (p : ℝ)) := by
  have hcast : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast (Nat.prod_primeFactors_of_squarefree hd).symm
  rw [hcast]
  rw [one_div, ← Finset.prod_inv_distrib]
  simp only [one_div]

/-- The reciprocal mass of any finite collection of positive squarefree
`r`-smooth integers is bounded by the corresponding Euler product. -/
theorem sum_reciprocal_eligible_le_euler (K n r : ℕ) :
    (∑ d ∈ eligibleCores K n r, 1 / (d : ℝ)) ≤ primeEulerProduct r := by
  classical
  let F : Finset (Finset ℕ) :=
    (eligibleCores K n r).image Nat.primeFactors
  have hF : F ⊆ (primesUpTo r).powerset := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨d, hd, rfl⟩
    exact Finset.mem_powerset.mpr (eligibleCores_primeFactors_subset hd)
  calc
    (∑ d ∈ eligibleCores K n r, 1 / (d : ℝ)) =
        ∑ s ∈ F, ∏ p ∈ s, (1 / (p : ℝ)) := by
      rw [Finset.sum_image (primeFactors_injective_on_eligible K n r)]
      apply Finset.sum_congr rfl
      intro d hd
      exact reciprocal_eq_primeFactors_product (eligibleCores_squarefree hd)
    _ ≤ ∑ s ∈ (primesUpTo r).powerset,
        ∏ p ∈ s, (1 / (p : ℝ)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hF
      intro s hs hsn
      positivity
    _ = primeEulerProduct r := by
      rw [← Finset.prod_one_add]
      unfold primeEulerProduct
      simp only [one_div]

/-- The real primorial has a global Chebyshev bound. -/
lemma primePrimorial_le_exp_log4_mul (r : ℕ) :
    primePrimorial r ≤ Real.exp (Real.log 4 * r) := by
  rw [primePrimorial_eq_exp_theta]
  exact Real.exp_le_exp.mpr (Chebyshev.theta_le_log4_mul_x (by positivity))

/-- Every eligible core divides the primorial and is consequently bounded by
it. -/
lemma eligibleCore_le_primePrimorial {K n r d : ℕ}
    (hd : d ∈ eligibleCores K n r) :
    (d : ℝ) ≤ primePrimorial r := by
  have hsf := eligibleCores_squarefree hd
  have hsubset := eligibleCores_primeFactors_subset hd
  have hnat : d ≤ ∏ p ∈ primesUpTo r, p := by
    rw [← Nat.prod_primeFactors_of_squarefree hsf]
    exact Finset.prod_le_prod_of_subset_of_one_le' hsubset (fun p hp hpn ↦
      (Nat.prime_of_mem_primesLE hp).one_le)
  unfold primePrimorial
  rw [← Nat.cast_prod]
  exact_mod_cast hnat

lemma log_le_self_nat {r : ℕ} (hr : 1 ≤ r) : Real.log (r : ℝ) ≤ r := by
  have hrpos : (0 : ℝ) < r := by positivity
  exact (Real.log_le_sub_one_of_pos hrpos).trans (by linarith)

/-- Uniform Euler-product bound with the regularized logarithmic weight. -/
lemma primeEulerProduct_le_logWeight {r : ℕ} (hr : 2 ≤ r) :
    primeEulerProduct r ≤
      Real.exp Erdos469.reciprocalPrimeMertensConstant *
        CoreEstimate.logWeight r := by
  have h := primeEulerProduct_le hr
  have hlog : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ r by omega))
  have hconst : 0 ≤ Real.exp Erdos469.reciprocalPrimeMertensConstant := by positivity
  calc
    primeEulerProduct r ≤
        Real.exp Erdos469.reciprocalPrimeMertensConstant * Real.log (r : ℝ) := h
    _ ≤ Real.exp Erdos469.reciprocalPrimeMertensConstant *
        CoreEstimate.logWeight r := by
      apply mul_le_mul_of_nonneg_left _ hconst
      change Real.log (r : ℝ) ≤ lambda (r : ℝ)
      rw [lambda_eq_one_add_log (by positivity)]
      linarith

lemma coreCutoff_tendsto_atTop : Tendsto coreCutoff atTop atTop := by
  unfold coreCutoff
  apply tendsto_nat_floor_atTop.comp
  apply Filter.Tendsto.atTop_div_const
  · exact mul_pos (by norm_num) cutoffRate_pos
  · exact Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem eventually_two_le_coreCutoff :
    ∀ᶠ n : ℕ in atTop, 2 ≤ coreCutoff n :=
  coreCutoff_tendsto_atTop.eventually (eventually_ge_atTop 2)

theorem eventually_sq_K_le_coreCutoff (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, K ^ 2 ≤ coreCutoff n :=
  coreCutoff_tendsto_atTop.eventually (eventually_ge_atTop (K ^ 2))

theorem eventually_coreCutoff_le_K_mul (K : ℕ) (hK : 1 ≤ K) :
    ∀ᶠ n : ℕ in atTop, coreCutoff n ≤ K * n := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
  have hfloor : (coreCutoff n : ℝ) ≤
      Real.log (n : ℝ) / (2 * cutoffRate) := by
    exact Nat.floor_le (div_nonneg hlog0 (mul_nonneg (by norm_num) cutoffRate_pos.le))
  have hden : 1 ≤ 2 * cutoffRate := by
    unfold cutoffRate
    have hlog4 : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
    linarith
  have hquot : Real.log (n : ℝ) / (2 * cutoffRate) ≤ Real.log (n : ℝ) := by
    exact div_le_self hlog0 hden
  have hlogn : Real.log (n : ℝ) ≤ n := log_le_self_nat hn
  have hcast : (coreCutoff n : ℝ) ≤ (K * n : ℕ) := by
    calc
      (coreCutoff n : ℝ) ≤ Real.log (n : ℝ) / (2 * cutoffRate) := hfloor
      _ ≤ Real.log (n : ℝ) := hquot
      _ ≤ (n : ℝ) := hlogn
      _ ≤ (K * n : ℕ) := by exact_mod_cast (Nat.le_mul_of_pos_left n (by omega : 0 < K))
  exact_mod_cast hcast

/-- The logarithmic weight of `n` is controlled by the cutoff itself. -/
theorem eventually_logWeight_le_cutoff :
    ∀ᶠ n : ℕ in atTop,
      CoreEstimate.logWeight n ≤ (4 * cutoffRate + 1) * coreCutoff n := by
  filter_upwards [eventually_two_le_coreCutoff, eventually_ge_atTop 1]
    with n hR hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
  have hfloor : Real.log (n : ℝ) / (2 * cutoffRate) <
      (coreCutoff n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hRone : (1 : ℝ) ≤ coreCutoff n := by exact_mod_cast (show 1 ≤ coreCutoff n by omega)
  have hlog : Real.log (n : ℝ) ≤ 4 * cutoffRate * coreCutoff n := by
    have htmp : Real.log (n : ℝ) <
        (2 * cutoffRate) * ((coreCutoff n : ℝ) + 1) := by
      calc
        Real.log (n : ℝ) = (2 * cutoffRate) *
            (Real.log (n : ℝ) / (2 * cutoffRate)) := by
              field_simp [cutoffRate_pos.ne']
        _ < (2 * cutoffRate) * ((coreCutoff n : ℝ) + 1) := by
              exact mul_lt_mul_of_pos_left hfloor
                (mul_pos (by norm_num) cutoffRate_pos)
    calc
      Real.log (n : ℝ) ≤ (2 * cutoffRate) * ((coreCutoff n : ℝ) + 1) := htmp.le
      _ ≤ 4 * cutoffRate * coreCutoff n := by
        have hrate := cutoffRate_pos.le
        nlinarith
  change lambda (n : ℝ) ≤ _
  rw [lambda_eq_one_add_log (by positivity)]
  calc
    1 + Real.log (n : ℝ) ≤ 1 + 4 * cutoffRate * coreCutoff n := by linarith
    _ ≤ (4 * cutoffRate + 1) * coreCutoff n := by
      nlinarith

/-- In the small-prime range, an eligible squarefree core times `r²` has
logarithm at most half the logarithm of `n`. -/
lemma eligibleCore_mul_sq_log_le_half {K n r d : ℕ}
    (hn : 1 ≤ n) (hr : r < coreCutoff n) (hd : d ∈ eligibleCores K n r) :
    Real.log ((d : ℝ) * (r : ℝ) ^ 2) ≤ Real.log (n : ℝ) / 2 := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
  have hcut : (coreCutoff n : ℝ) ≤
      Real.log (n : ℝ) / (2 * cutoffRate) := by
    exact Nat.floor_le (div_nonneg hlog0 (mul_nonneg (by norm_num) cutoffRate_pos.le))
  have hrr : (r : ℝ) ≤ Real.log (n : ℝ) / (2 * cutoffRate) := by
    exact (by exact_mod_cast (Nat.le_of_lt hr) : (r : ℝ) ≤ coreCutoff n) |>.trans hcut
  have hrate : cutoffRate * (r : ℝ) ≤ Real.log (n : ℝ) / 2 := by
    calc
      cutoffRate * (r : ℝ) ≤ cutoffRate *
          (Real.log (n : ℝ) / (2 * cutoffRate)) :=
        mul_le_mul_of_nonneg_left hrr cutoffRate_pos.le
      _ = Real.log (n : ℝ) / 2 := by field_simp [cutoffRate_pos.ne']
  have hdr : (d : ℝ) ≤ Real.exp (Real.log 4 * r) :=
    (eligibleCore_le_primePrimorial hd).trans (primePrimorial_le_exp_log4_mul r)
  have hr_nonneg : (0 : ℝ) ≤ r := by positivity
  have hr_exp : (r : ℝ) ≤ Real.exp (r : ℝ) := by
    calc
      (r : ℝ) ≤ (r : ℝ) + 1 := by linarith
      _ ≤ Real.exp (r : ℝ) := Real.add_one_le_exp _
  have hrsq : (r : ℝ) ^ 2 ≤ Real.exp (2 * r) := by
    calc
      (r : ℝ) ^ 2 ≤ (Real.exp (r : ℝ)) ^ 2 := by gcongr
      _ = Real.exp (2 * r) := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
  have hz : (d : ℝ) * (r : ℝ) ^ 2 ≤ Real.exp (Real.log (n : ℝ) / 2) := by
    calc
      (d : ℝ) * (r : ℝ) ^ 2 ≤
          Real.exp (Real.log 4 * r) * Real.exp (2 * r) :=
        mul_le_mul hdr hrsq (by positivity) (by positivity)
      _ = Real.exp (cutoffRate * r) := by
        rw [← Real.exp_add]
        congr 1
        unfold cutoffRate
        ring
      _ ≤ Real.exp (Real.log (n : ℝ) / 2) := Real.exp_le_exp.mpr hrate
  have hzpos : 0 < (d : ℝ) * (r : ℝ) ^ 2 := by
    have hdpos := eligibleCores_pos hd
    have hrpos : 0 < r := by
      by_contra h
      have : r = 0 := Nat.eq_zero_of_not_pos h
      subst r
      simp [eligibleCores] at hd
    positivity
  exact (Real.log_le_iff_le_exp hzpos).mpr hz

/-- A logarithmic half-bound on the extracted factor gives the denominator
comparison used in the small-prime range. -/
lemma logWeight_le_two_div_of_log_le_half {x z : ℝ}
    (hx : 1 ≤ x) (hz : 0 < z)
    (hlog : Real.log z ≤ Real.log x / 2) :
    lambda x ≤ 2 * lambda (x / z) := by
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hxzpos : 0 < x / z := div_pos hxpos hz
  rw [lambda_eq_one_add_log hxpos.ne', lambda_eq_one_add_log hxzpos.ne',
    Real.log_div hxpos.ne' hz.ne']
  linarith

private lemma eligible_term_le_small {K n r d : ℕ}
    (hn : 1 ≤ n) (hr : r < coreCutoff n)
    (hd : d ∈ eligibleCores K n r) :
    1 / ((d : ℝ) * CoreEstimate.logWeight
        ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2))) ≤
      (2 / CoreEstimate.logWeight n) * (1 / (d : ℝ)) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hzpos : 0 < (d : ℝ) * (r : ℝ) ^ 2 := by
    have hdpos := eligibleCores_pos hd
    have hrpos : 0 < r := by
      by_contra h
      have : r = 0 := Nat.eq_zero_of_not_pos h
      subst r
      simp [eligibleCores] at hd
    positivity
  have hcompare : CoreEstimate.logWeight n ≤
      2 * CoreEstimate.logWeight
        ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2)) := by
    change lambda (n : ℝ) ≤ _
    exact logWeight_le_two_div_of_log_le_half hnR hzpos
      (eligibleCore_mul_sq_log_le_half hn hr hd)
  have hLn : 0 < CoreEstimate.logWeight n :=
    CoreEstimate.logWeight_pos_of_one_le hnR
  have hLx : 0 < CoreEstimate.logWeight
      ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2)) := by
    linarith
  have hinv : 1 / CoreEstimate.logWeight
      ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2)) ≤
      2 / CoreEstimate.logWeight n := by
    rw [div_le_div_iff₀ hLx hLn]
    simpa using hcompare
  calc
    1 / ((d : ℝ) * CoreEstimate.logWeight
        ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2))) =
        (1 / (d : ℝ)) *
          (1 / CoreEstimate.logWeight
            ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2))) := by ring
    _ ≤ (1 / (d : ℝ)) * (2 / CoreEstimate.logWeight n) := by
      gcongr
    _ = (2 / CoreEstimate.logWeight n) * (1 / (d : ℝ)) := by ring

/-- The complete small-range fiber estimate in the exact form consumed by
`CoreEstimate.eventually_squarefreeCorePairSum_le`. -/
theorem smallCoreFiber_le {K n r : ℕ} (hn : 1 ≤ n)
    (hr2 : 2 ≤ r) (hr : r < coreCutoff n) :
    (1 / (r : ℝ) ^ 2) * CoreEstimate.smoothCoreFiber K n r ≤
      (2 * Real.exp Erdos469.reciprocalPrimeMertensConstant) *
        CoreEstimate.coreSeriesTerm r / CoreEstimate.logWeight n := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hLn : 0 < CoreEstimate.logWeight n :=
    CoreEstimate.logWeight_pos_of_one_le hnR
  have hsum : CoreEstimate.smoothCoreFiber K n r ≤
      (2 / CoreEstimate.logWeight n) * primeEulerProduct r := by
    rw [smoothCoreFiber_eq_sum_eligible]
    calc
      (∑ d ∈ eligibleCores K n r,
          1 / ((d : ℝ) * CoreEstimate.logWeight
            ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2)))) ≤
          ∑ d ∈ eligibleCores K n r,
            (2 / CoreEstimate.logWeight n) * (1 / (d : ℝ)) := by
        apply Finset.sum_le_sum
        intro d hd
        exact eligible_term_le_small hn hr hd
      _ = (2 / CoreEstimate.logWeight n) *
          (∑ d ∈ eligibleCores K n r, 1 / (d : ℝ)) := by
        rw [Finset.mul_sum]
      _ ≤ (2 / CoreEstimate.logWeight n) * primeEulerProduct r := by
        exact mul_le_mul_of_nonneg_left (sum_reciprocal_eligible_le_euler K n r)
          (by positivity)
  have heuler := primeEulerProduct_le_logWeight hr2
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hLr : 0 < CoreEstimate.logWeight r :=
    CoreEstimate.logWeight_pos_of_one_le hrR
  calc
    (1 / (r : ℝ) ^ 2) * CoreEstimate.smoothCoreFiber K n r ≤
        (1 / (r : ℝ) ^ 2) *
          ((2 / CoreEstimate.logWeight n) * primeEulerProduct r) := by
      gcongr
    _ ≤ (1 / (r : ℝ) ^ 2) *
        ((2 / CoreEstimate.logWeight n) *
          (Real.exp Erdos469.reciprocalPrimeMertensConstant *
            CoreEstimate.logWeight r)) := by
      gcongr
    _ = (2 * Real.exp Erdos469.reciprocalPrimeMertensConstant) *
        CoreEstimate.coreSeriesTerm r / CoreEstimate.logWeight n := by
      rw [CoreEstimate.coreSeriesTerm]
      field_simp [hLn.ne', hLr.ne']

theorem eventually_smallCoreFiber (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r ∈ Finset.Ico 2 (coreCutoff n), r.Prime →
      (1 / (r : ℝ) ^ 2) * CoreEstimate.smoothCoreFiber K n r ≤
        (2 * Real.exp Erdos469.reciprocalPrimeMertensConstant) *
          CoreEstimate.coreSeriesTerm r / CoreEstimate.logWeight n := by
  filter_upwards [eventually_ge_atTop 1] with n hn r hr hprime
  exact smallCoreFiber_le hn (Finset.mem_Ico.mp hr).1 (Finset.mem_Ico.mp hr).2

private lemma eligibleCore_size {K n r d : ℕ}
    (hr : 0 < r) (hd : d ∈ eligibleCores K n r) :
    d * r ^ 3 ≤ K * n := by
  have hdle : d ≤ K * n / r ^ 3 :=
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
  exact (Nat.le_div_iff_mul_le (pow_pos hr 3)).mp hdle

private lemma eligible_term_le_large {K n r d : ℕ}
    (hK : 1 ≤ K) (hrK : K ^ 2 ≤ r) (hr2 : 2 ≤ r)
    (hd : d ∈ eligibleCores K n r) :
    1 / ((d : ℝ) * CoreEstimate.logWeight
        ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2))) ≤
      (2 / CoreEstimate.logWeight r) * (1 / (d : ℝ)) := by
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hLr : 0 < CoreEstimate.logWeight r :=
    CoreEstimate.logWeight_pos_of_one_le hrR
  have hcompare : CoreEstimate.logWeight r ≤
      2 * CoreEstimate.logWeight
        ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2)) := by
    exact CoreEstimate.logWeight_nat_le_two_core_denominator hK hrK
      (eligibleCores_pos hd) (eligibleCore_size (by omega) hd)
  have hLx : 0 < CoreEstimate.logWeight
      ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2)) := by
    linarith
  have hinv : 1 / CoreEstimate.logWeight
      ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2)) ≤
      2 / CoreEstimate.logWeight r := by
    rw [div_le_div_iff₀ hLx hLr]
    simpa using hcompare
  calc
    1 / ((d : ℝ) * CoreEstimate.logWeight
        ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2))) =
        (1 / (d : ℝ)) *
          (1 / CoreEstimate.logWeight
            ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2))) := by ring
    _ ≤ (1 / (d : ℝ)) * (2 / CoreEstimate.logWeight r) := by
      gcongr
    _ = (2 / CoreEstimate.logWeight r) * (1 / (d : ℝ)) := by ring

/-- The complete large-range fiber estimate. -/
theorem largeCoreFiber_le {K n r : ℕ} (hK : 1 ≤ K)
    (hrK : K ^ 2 ≤ r) (hr2 : 2 ≤ r) :
    (1 / (r : ℝ) ^ 2) * CoreEstimate.smoothCoreFiber K n r ≤
      (2 * Real.exp Erdos469.reciprocalPrimeMertensConstant) /
        (r : ℝ) ^ 2 := by
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hLr : 0 < CoreEstimate.logWeight r :=
    CoreEstimate.logWeight_pos_of_one_le hrR
  have hsum : CoreEstimate.smoothCoreFiber K n r ≤
      2 * Real.exp Erdos469.reciprocalPrimeMertensConstant := by
    rw [smoothCoreFiber_eq_sum_eligible]
    calc
      (∑ d ∈ eligibleCores K n r,
          1 / ((d : ℝ) * CoreEstimate.logWeight
            ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2)))) ≤
          ∑ d ∈ eligibleCores K n r,
            (2 / CoreEstimate.logWeight r) * (1 / (d : ℝ)) := by
        apply Finset.sum_le_sum
        intro d hd
        exact eligible_term_le_large hK hrK hr2 hd
      _ = (2 / CoreEstimate.logWeight r) *
          (∑ d ∈ eligibleCores K n r, 1 / (d : ℝ)) := by
        rw [Finset.mul_sum]
      _ ≤ (2 / CoreEstimate.logWeight r) * primeEulerProduct r := by
        exact mul_le_mul_of_nonneg_left (sum_reciprocal_eligible_le_euler K n r)
          (by positivity)
      _ ≤ (2 / CoreEstimate.logWeight r) *
          (Real.exp Erdos469.reciprocalPrimeMertensConstant *
            CoreEstimate.logWeight r) := by
        gcongr
        exact primeEulerProduct_le_logWeight hr2
      _ = 2 * Real.exp Erdos469.reciprocalPrimeMertensConstant := by
        field_simp [hLr.ne']
  calc
    (1 / (r : ℝ) ^ 2) * CoreEstimate.smoothCoreFiber K n r ≤
        (1 / (r : ℝ) ^ 2) *
          (2 * Real.exp Erdos469.reciprocalPrimeMertensConstant) := by
      gcongr
    _ = (2 * Real.exp Erdos469.reciprocalPrimeMertensConstant) /
        (r : ℝ) ^ 2 := by ring

lemma smoothCoreFiber_nonneg_small {K n r : ℕ} (hn : 1 ≤ n)
    (hr : r < coreCutoff n) :
    0 ≤ CoreEstimate.smoothCoreFiber K n r := by
  rw [smoothCoreFiber_eq_sum_eligible]
  apply Finset.sum_nonneg
  intro d hd
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hLn : 0 < CoreEstimate.logWeight n :=
    CoreEstimate.logWeight_pos_of_one_le hnR
  have hzpos : 0 < (d : ℝ) * (r : ℝ) ^ 2 := by
    have hdpos := eligibleCores_pos hd
    have hrpos : 0 < r := by
      by_contra h
      have : r = 0 := Nat.eq_zero_of_not_pos h
      subst r
      simp [eligibleCores] at hd
    positivity
  have hcompare : CoreEstimate.logWeight n ≤
      2 * CoreEstimate.logWeight
        ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2)) := by
    change lambda (n : ℝ) ≤ _
    exact logWeight_le_two_div_of_log_le_half hnR hzpos
      (eligibleCore_mul_sq_log_le_half hn hr hd)
  have hLx : 0 < CoreEstimate.logWeight
      ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2)) := by linarith
  positivity

lemma smoothCoreFiber_nonneg_large {K n r : ℕ} (hK : 1 ≤ K)
    (hrK : K ^ 2 ≤ r) (hr2 : 2 ≤ r) :
    0 ≤ CoreEstimate.smoothCoreFiber K n r := by
  rw [smoothCoreFiber_eq_sum_eligible]
  apply Finset.sum_nonneg
  intro d hd
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hLr : 0 < CoreEstimate.logWeight r :=
    CoreEstimate.logWeight_pos_of_one_le hrR
  have hcompare : CoreEstimate.logWeight r ≤
      2 * CoreEstimate.logWeight
        ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2)) :=
    CoreEstimate.logWeight_nat_le_two_core_denominator hK hrK
      (eligibleCores_pos hd) (eligibleCore_size (by omega) hd)
  have hLx : 0 < CoreEstimate.logWeight
      ((n : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2)) := by linarith
  positivity

theorem eventually_largeCoreFiber (K : ℕ) (hK : 1 ≤ K) :
    ∀ᶠ n : ℕ in atTop,
      ∀ r ∈ Finset.Icc (coreCutoff n) (K * n), r.Prime →
        (1 / (r : ℝ) ^ 2) * CoreEstimate.smoothCoreFiber K n r ≤
          (2 * Real.exp Erdos469.reciprocalPrimeMertensConstant) /
            (r : ℝ) ^ 2 := by
  filter_upwards [eventually_sq_K_le_coreCutoff K, eventually_two_le_coreCutoff]
    with n hKcut h2cut r hr hprime
  have hcutr := (Finset.mem_Icc.mp hr).1
  exact largeCoreFiber_le hK (hKcut.trans hcutr) (h2cut.trans hcutr)

/-- Unconditional `O_K(1 / log n)` form of the complete pair sum.  The
constant is existential because the convergent initial series is packaged
that way in `CoreEstimate`. -/
theorem exists_eventually_squarefreeCorePairSum_le (K : ℕ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      CoreEstimate.squarefreeCorePairSum K n ≤
        C / CoreEstimate.logWeight n := by
  obtain ⟨B, hB0, hB⟩ := CoreEstimate.exists_uniform_coreSeries_bound
  let a : ℝ := 2 * Real.exp Erdos469.reciprocalPrimeMertensConstant
  let E : ℝ := 4 * cutoffRate + 1
  let C : ℝ := a * B + a * 2 * E + 1
  have ha : 0 ≤ a := by
    dsimp [a]
    positivity
  have hE : 0 ≤ E := by
    dsimp [E]
    have := cutoffRate_pos.le
    linarith
  have hraw : 0 ≤ a * B + a * 2 * E := by positivity
  have hC : 0 < C := by
    dsimp [C]
    linarith
  refine ⟨C, hC, ?_⟩
  have hlogpos : ∀ᶠ n : ℕ in atTop,
      0 < CoreEstimate.logWeight n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact CoreEstimate.logWeight_pos_of_one_le (by exact_mod_cast hn)
  have hseries : ∀ᶠ n : ℕ in atTop,
      (∑ r ∈ Finset.Ico 2 (coreCutoff n),
        CoreEstimate.coreSeriesTerm r) ≤ B :=
    Filter.Eventually.of_forall fun n ↦ hB (coreCutoff n)
  have htail : ∀ᶠ n : ℕ in atTop,
      (∑ r ∈ Finset.Icc (coreCutoff n) (K * n),
        1 / (r : ℝ) ^ 2) ≤ (2 : ℝ) / coreCutoff n := by
    filter_upwards [eventually_two_le_coreCutoff] with n hn
    exact CoreEstimate.reciprocalSquare_Icc_le (coreCutoff n) (K * n) hn
  have hmain : ∀ᶠ n : ℕ in atTop,
      CoreEstimate.squarefreeCorePairSum K n ≤
        (a * B + a * 2 * E) / CoreEstimate.logWeight n := by
    apply CoreEstimate.eventually_squarefreeCorePairSum_le
        (K := K) (R := coreCutoff) (a := a) (b := a)
        (B := B) (D := 2) (E := E)
    · exact ha
    · exact ha
    · exact eventually_two_le_coreCutoff
    · exact eventually_coreCutoff_le_K_mul K hK
    · exact hlogpos
    · simpa [E] using eventually_logWeight_le_cutoff
    · simpa [a] using eventually_smallCoreFiber K
    · simpa [a] using eventually_largeCoreFiber K hK
    · exact hseries
    · exact htail
  filter_upwards [hmain, hlogpos] with n hn hnlog
  calc
    CoreEstimate.squarefreeCorePairSum K n ≤
        (a * B + a * 2 * E) / CoreEstimate.logWeight n := hn
    _ ≤ C / CoreEstimate.logWeight n := by
      apply div_le_div_of_nonneg_right _ hnlog.le
      dsimp [C]
      linarith

theorem eventually_squarefreeCorePairSum_nonneg (K : ℕ) (hK : 1 ≤ K) :
    ∀ᶠ n : ℕ in atTop,
      0 ≤ CoreEstimate.squarefreeCorePairSum K n := by
  filter_upwards [eventually_ge_atTop 1, eventually_two_le_coreCutoff,
    eventually_sq_K_le_coreCutoff K] with n hn hcut2 hcutK
  unfold CoreEstimate.squarefreeCorePairSum
  apply Finset.sum_nonneg
  intro r hr
  split_ifs with hprime
  · have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
    have houter : 0 ≤ 1 / (r : ℝ) ^ 2 := by positivity
    apply mul_nonneg houter
    by_cases hsmall : r < coreCutoff n
    · exact smoothCoreFiber_nonneg_small hn hsmall
    · exact smoothCoreFiber_nonneg_large hK
        (hcutK.trans (le_of_not_gt hsmall)) hr2
  · exact le_rfl

/-- Big-O packaging of the unconditional core-pair estimate. -/
theorem squarefreeCorePairSum_isBigO (K : ℕ) (hK : 1 ≤ K) :
    (fun n : ℕ ↦ CoreEstimate.squarefreeCorePairSum K n) =O[atTop]
      (fun n : ℕ ↦ 1 / CoreEstimate.logWeight n) := by
  obtain ⟨C, hC, hbound⟩ := exists_eventually_squarefreeCorePairSum_le K hK
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hbound, eventually_squarefreeCorePairSum_nonneg K hK,
    eventually_ge_atTop 1] with n hn hnonneg hn1
  have hlog : 0 < CoreEstimate.logWeight n :=
    CoreEstimate.logWeight_pos_of_one_le (by exact_mod_cast hn1)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnonneg,
    abs_of_nonneg (by positivity : 0 ≤ 1 / CoreEstimate.logWeight n)]
  simpa [div_eq_mul_inv] using hn

end
end CoreFibers

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/DyadicSums.lean` -/

/-!
# Finite dyadic summations for Erdős Problem 888

This file isolates the three elementary summations used when the upper-bound
argument is organized into exponent-indexed blocks.

* `geometric_sum_le_terminal` says that a finite geometric sum of ratio at
  least two is controlled by the first omitted term.
* `dyadicMinSqrtSum_le` is the square-root crossover estimate
  `sum min(Q, B / Z) * sqrt Z \ll sqrt (B * Q)`.  We use powers of four for
  `B`, `Q`, and `Z`, so every square root is the integral power `2 ^ z`.
  Powers of four are still dyadic blocks, and this formulation avoids all
  rounding issues at the crossover.
* `harmonicConvolution_eq` evaluates the finite convolution which gives the
  `log log / log` loss.  `harmonicConvolution_le_log` then invokes Mathlib's
  standard upper bound for harmonic numbers.

All sums here are finite.  In particular, none of these statements uses an
asymptotic or convergence placeholder.
-/

namespace DyadicSums

/-- The finite harmonic convolution associated with a pair of complementary
dyadic exponents. -/
noncomputable def harmonicConvolution (J : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (J + 1),
    ((j + 1 : ℕ) : ℝ)⁻¹ * ((J - j + 1 : ℕ) : ℝ)⁻¹

private theorem harmonic_forward_sum (J : ℕ) :
    (∑ j ∈ Finset.range (J + 1), ((j + 1 : ℕ) : ℝ)⁻¹) =
      (harmonic (J + 1) : ℝ) := by
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

private theorem harmonic_reverse_sum (J : ℕ) :
    (∑ j ∈ Finset.range (J + 1), ((J - j + 1 : ℕ) : ℝ)⁻¹) =
      (harmonic (J + 1) : ℝ) := by
  have h := Finset.sum_range_reflect
    (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ)⁻¹) (J + 1)
  rw [← harmonic_forward_sum J]
  simpa using h

/-- Exact evaluation of the complementary-index harmonic convolution. -/
theorem harmonicConvolution_eq (J : ℕ) :
    harmonicConvolution J =
      2 * (harmonic (J + 1) : ℝ) / (J + 2 : ℕ) := by
  have hterm (j : ℕ) (hj : j < J + 1) :
      ((j + 1 : ℕ) : ℝ)⁻¹ * ((J - j + 1 : ℕ) : ℝ)⁻¹ =
        (((j + 1 : ℕ) : ℝ)⁻¹ + ((J - j + 1 : ℕ) : ℝ)⁻¹) /
          (J + 2 : ℕ) := by
    have hjJ : j ≤ J := by omega
    have hjpos : (0 : ℝ) < (j + 1 : ℕ) := by positivity
    have hrevpos : (0 : ℝ) < (J - j + 1 : ℕ) := by positivity
    have htotpos : (0 : ℝ) < (J + 2 : ℕ) := by positivity
    field_simp
    norm_cast
    omega
  unfold harmonicConvolution
  calc
    (∑ j ∈ Finset.range (J + 1),
        ((j + 1 : ℕ) : ℝ)⁻¹ * ((J - j + 1 : ℕ) : ℝ)⁻¹) =
        ∑ j ∈ Finset.range (J + 1),
          (((j + 1 : ℕ) : ℝ)⁻¹ + ((J - j + 1 : ℕ) : ℝ)⁻¹) /
            (J + 2 : ℕ) := by
              apply Finset.sum_congr rfl
              intro j hj
              exact hterm j (Finset.mem_range.mp hj)
    _ = ((∑ j ∈ Finset.range (J + 1), ((j + 1 : ℕ) : ℝ)⁻¹) +
          ∑ j ∈ Finset.range (J + 1), ((J - j + 1 : ℕ) : ℝ)⁻¹) /
          (J + 2 : ℕ) := by
            rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ = 2 * (harmonic (J + 1) : ℝ) / (J + 2 : ℕ) := by
          rw [harmonic_forward_sum, harmonic_reverse_sum]
          ring

/-- Explicit logarithmic upper bound for the harmonic convolution.  With
`J` proportional to `log n`, this is the finite `log log n / log n` factor. -/
theorem harmonicConvolution_le_log (J : ℕ) :
    harmonicConvolution J ≤
      2 * (1 + Real.log (J + 1 : ℕ)) / (J + 2 : ℕ) := by
  rw [harmonicConvolution_eq]
  have hh : (harmonic (J + 1) : ℝ) ≤
      1 + Real.log (J + 1 : ℕ) := harmonic_le_one_add_log (J + 1)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (by norm_num)) (by positivity)

end DyadicSums

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/CoreBridgeBlocks.lean` -/

/-!
# Regrouping the linear core term

This file performs the finite, purely combinatorial rearrangement of the
linear term `2 T(i,j) N(j)` in the coloured KST estimate.  The source sum is
over the blocks actually occupied by the admissible set.  The target sum is
independent of that set: it is grouped by the left dyadic index, then by a
squarefree smooth core, and finally by every compatible right dyadic index.
-/

namespace CoreBridgeBlocks

noncomputable section

/-- Dyadic indices which can occur below `n`. -/
def coreScaleIndexSet (n : ℕ) : Finset ℕ :=
  Finset.range (Nat.log 2 n + 1)

/-- Possible cores at a fixed left dyadic scale.  The condition
`c * 2^(2i) ≤ n` follows from the ordering `i ≤ j`. -/
def coreScaleCoreSet (n i : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun c ↦
    Squarefree c ∧ c * 2 ^ (2 * i) ≤ n ∧
      ∀ r ∈ c.primeFactors, r < 2 ^ (i + 1)

/-- Right dyadic indices compatible with a fixed left scale and core. -/
def rightIndexSet (n i c : ℕ) : Finset ℕ :=
  (coreScaleIndexSet n).filter fun j ↦
    i ≤ j ∧ c * 2 ^ i * 2 ^ j ≤ n

@[simp] theorem mem_coreScaleIndexSet {n i : ℕ} :
    i ∈ coreScaleIndexSet n ↔ i < Nat.log 2 n + 1 := by
  simp [coreScaleIndexSet]

@[simp] theorem mem_coreScaleCoreSet {n i c : ℕ} :
    c ∈ coreScaleCoreSet n i ↔
      1 ≤ c ∧ c ≤ n ∧ Squarefree c ∧ c * 2 ^ (2 * i) ≤ n ∧
        ∀ r ∈ c.primeFactors, r < 2 ^ (i + 1) := by
  simp [coreScaleCoreSet, and_assoc]

@[simp] theorem mem_rightIndexSet {n i c j : ℕ} :
    j ∈ rightIndexSet n i c ↔
      j < Nat.log 2 n + 1 ∧ i ≤ j ∧ c * 2 ^ i * 2 ^ j ≤ n := by
  simp [rightIndexSet]

/-- Before commuting the last two finite sums, the set-independent
majorant is naturally ordered by `(i,j,c)`. -/
def scalePairCoreSum (n : ℕ) : ℝ :=
  ∑ ij ∈ (coreScaleIndexSet n).product (coreScaleIndexSet n),
    ∑ _c ∈ (coreScaleCoreSet n ij.1).filter
        (fun c ↦ ij.2 ∈ rightIndexSet n ij.1 c),
      2 * ((dyadicPrimeBlock ij.2).card : ℝ)

/-- The regrouped, set-independent form of the linear core majorant. -/
def regroupedCoreSum (n : ℕ) : ℝ :=
  ∑ i ∈ coreScaleIndexSet n,
    ∑ c ∈ coreScaleCoreSet n i,
      2 * ∑ j ∈ rightIndexSet n i c,
        ((dyadicPrimeBlock j).card : ℝ)

theorem scalePairCoreSum_eq_regroupedCoreSum (n : ℕ) :
    scalePairCoreSum n = regroupedCoreSum n := by
  classical
  unfold scalePairCoreSum regroupedCoreSum
  rw [show
      (∑ ij ∈ (coreScaleIndexSet n).product (coreScaleIndexSet n),
        ∑ _c ∈ (coreScaleCoreSet n ij.1).filter
            (fun c ↦ ij.2 ∈ rightIndexSet n ij.1 c),
          2 * ((dyadicPrimeBlock ij.2).card : ℝ)) =
        ∑ i ∈ coreScaleIndexSet n, ∑ j ∈ coreScaleIndexSet n,
          ∑ _c ∈ (coreScaleCoreSet n i).filter
              (fun c ↦ j ∈ rightIndexSet n i c),
            2 * ((dyadicPrimeBlock j).card : ℝ) by
      convert
        (Finset.sum_product (coreScaleIndexSet n) (coreScaleIndexSet n)
          (fun ij : ℕ × ℕ ↦
            ∑ _c ∈ (coreScaleCoreSet n ij.1).filter
                (fun c ↦ ij.2 ∈ rightIndexSet n ij.1 c),
              2 * ((dyadicPrimeBlock ij.2).card : ℝ))) using 1 <;> simp]
  apply Finset.sum_congr rfl
  intro i hi
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c hc
  have hfilter : (coreScaleIndexSet n).filter
      (fun j ↦ j ∈ rightIndexSet n i c) = rightIndexSet n i c := by
    ext j
    simp [rightIndexSet]
  rw [← Finset.sum_filter, hfilter, Finset.mul_sum]

end
end CoreBridgeBlocks

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/CoreBridgePrime.lean` -/

namespace CoreBridgePrime

noncomputable section

/-- Distinct exponent-indexed dyadic prime blocks are pairwise disjoint. -/
theorem pairwiseDisjoint_dyadicPrimeBlock (S : Finset ℕ) :
    (↑S : Set ℕ).PairwiseDisjoint dyadicPrimeBlock := by
  intro i hi j hj hij
  exact dyadicPrimeBlock_disjoint hij

/-- If every exponent in `S` satisfies the room condition
`c X 2^j ≤ n`, all primes in all those blocks lie below `2n/(cX)`.

The proof deliberately goes through the disjoint union of the blocks.  Thus
the left side counts every prime exactly once, rather than losing a factor
`S.card` by bounding the blocks one at a time. -/
theorem sum_card_dyadicPrimeBlock_le_primeCounting
    {S : Finset ℕ} {c X n : ℕ} (hc : 0 < c) (hX : 0 < X)
    (hroom : ∀ j ∈ S, c * X * 2 ^ j ≤ n) :
    ∑ j ∈ S, (dyadicPrimeBlock j).card ≤
      Nat.primeCounting (2 * n / (c * X)) := by
  let U : Finset ℕ := S.biUnion dyadicPrimeBlock
  have hUsub : U ⊆ primesUpTo (2 * n / (c * X)) := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨j, hjS, hpj⟩
    have hpPrime : p.Prime := prime_of_mem_dyadicPrimeBlock hpj
    have hpUpper : p ≤ 2 * 2 ^ j := by
      simpa [pow_succ, Nat.mul_comm] using le_upper_of_mem_dyadicPrimeBlock hpj
    have hprod : p * (c * X) ≤ 2 * n := by
      calc
        p * (c * X) ≤ (2 * 2 ^ j) * (c * X) :=
          Nat.mul_le_mul_right (c * X) hpUpper
        _ = 2 * (c * X * 2 ^ j) := by ring
        _ ≤ 2 * n := Nat.mul_le_mul_left 2 (hroom j hjS)
    have hpBound : p ≤ 2 * n / (c * X) :=
      (Nat.le_div_iff_mul_le (Nat.mul_pos hc hX)).2 hprod
    exact mem_primesUpTo.mpr ⟨hpPrime, hpBound⟩
  calc
    ∑ j ∈ S, (dyadicPrimeBlock j).card = U.card := by
      symm
      exact Finset.card_biUnion (pairwiseDisjoint_dyadicPrimeBlock S)
    _ ≤ (primesUpTo (2 * n / (c * X))).card := Finset.card_le_card hUsub
    _ = Nat.primeCounting (2 * n / (c * X)) := card_primesUpTo _

/-- A single absolute constant controls the prime-counting term produced by
the disjoint-union lemma, expressed at the natural quotient `m = n / d`.

The harmless factor `4` absorbs the possible remainder in natural-number
division: if `m ≥ 1`, then `(2n)/d ≤ 4m`. -/
theorem exists_forall_primeCounting_two_mul_div_le_scale :
    ∃ C : ℝ, 0 < C ∧ ∀ n d : ℕ, 0 < d → 1 ≤ n / d →
      (Nat.primeCounting (2 * n / d) : ℝ) ≤
        C * (((n / d : ℕ) : ℝ) / lambda ((n / d : ℕ) : ℝ)) := by
  obtain ⟨C, hCpos, hC⟩ := exists_forall_primeCounting_le_scale
  refine ⟨4 * C, mul_pos (by norm_num) hCpos, ?_⟩
  intro n d hd hm
  let m : ℕ := n / d
  let B : ℕ := 2 * n / d
  have hmOne : 1 ≤ m := by simpa [m] using hm
  have hmposR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hBm : m ≤ B := by
    dsimp [m, B]
    exact Nat.div_le_div_right (by omega : n ≤ 2 * n)
  have hBfour : B ≤ 4 * m := by
    have hmod : n % d < d := Nat.mod_lt n hd
    have hdecomp : n % d + d * m = n := by
      simpa only [m] using Nat.mod_add_div n d
    have hdle : d ≤ d * m := by
      simpa only [mul_one] using Nat.mul_le_mul_left d hmOne
    apply (Nat.div_le_iff_le_mul hd).2
    have hmain : 2 * n ≤ 4 * m * d := by nlinarith
    omega
  have hlamM : 0 < lambda (m : ℝ) := lambda_pos (by exact_mod_cast hmOne)
  have hlamMono : lambda (m : ℝ) ≤ lambda (B : ℝ) := by
    apply lambda_mono hmposR
    exact_mod_cast hBm
  have hscale : (B : ℝ) / lambda (B : ℝ) ≤
      4 * ((m : ℝ) / lambda (m : ℝ)) := by
    calc
      (B : ℝ) / lambda (B : ℝ) ≤ (B : ℝ) / lambda (m : ℝ) := by
        exact div_le_div_of_nonneg_left (by positivity) hlamM hlamMono
      _ ≤ ((4 * m : ℕ) : ℝ) / lambda (m : ℝ) := by
        exact div_le_div_of_nonneg_right (by exact_mod_cast hBfour) hlamM.le
      _ = 4 * ((m : ℝ) / lambda (m : ℝ)) := by
        norm_num
        ring
  calc
    (Nat.primeCounting (2 * n / d) : ℝ) =
        (Nat.primeCounting B : ℝ) := by rfl
    _ ≤ C * ((B : ℝ) / lambda (B : ℝ)) := hC B
    _ ≤ C * (4 * ((m : ℝ) / lambda (m : ℝ))) :=
      mul_le_mul_of_nonneg_left hscale hCpos.le
    _ = (4 * C) * (((n / d : ℕ) : ℝ) / lambda ((n / d : ℕ) : ℝ)) := by
      simp only [m]
      ring

/-- Uniform analytic form of `sum_card_dyadicPrimeBlock_le_primeCounting`.
It is valid for every finite exponent set and every positive pair `c,X`, as
soon as the natural quotient `n/(cX)` is nonzero. -/
theorem exists_forall_sum_card_dyadicPrimeBlock_le_scale :
    ∃ C : ℝ, 0 < C ∧
      ∀ (S : Finset ℕ) (c X n : ℕ), 0 < c → 0 < X → 1 ≤ n / (c * X) →
        (∀ j ∈ S, c * X * 2 ^ j ≤ n) →
        (∑ j ∈ S, ((dyadicPrimeBlock j).card : ℝ)) ≤
          C * (((n / (c * X) : ℕ) : ℝ) /
            lambda ((n / (c * X) : ℕ) : ℝ)) := by
  obtain ⟨C, hCpos, hC⟩ := exists_forall_primeCounting_two_mul_div_le_scale
  refine ⟨C, hCpos, ?_⟩
  intro S c X n hc hX hquot hroom
  have hfinite := sum_card_dyadicPrimeBlock_le_primeCounting hc hX hroom
  have hfiniteR :
      (∑ j ∈ S, ((dyadicPrimeBlock j).card : ℝ)) ≤
        (Nat.primeCounting (2 * n / (c * X)) : ℝ) := by
    exact_mod_cast hfinite
  exact hfiniteR.trans (hC n (c * X) (Nat.mul_pos hc hX) hquot)

/-- Passing from the natural quotient `m = n/d` to the exact real quotient
costs at most a factor two on the regularized prime-counting scale.

The proof uses only `m ≤ n/d < m+1 ≤ 2m` and
`lambda (2m) ≤ 2 lambda m`; the latter follows from `log 2 ≤ 1` and
`log m ≥ 0`. -/
theorem natQuotient_div_lambda_le_two_realQuotient_div_lambda
    {n d : ℕ} (hd : 0 < d) (hm : 1 ≤ n / d) :
    (((n / d : ℕ) : ℝ) / lambda ((n / d : ℕ) : ℝ)) ≤
      2 * (((n : ℝ) / (d : ℝ)) / lambda ((n : ℝ) / (d : ℝ))) := by
  let m : ℕ := n / d
  let x : ℝ := (n : ℝ) / (d : ℝ)
  have hmOneNat : 1 ≤ m := by simpa [m] using hm
  have hmOne : (1 : ℝ) ≤ m := by exact_mod_cast hmOneNat
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hmx : (m : ℝ) ≤ x := by
    dsimp [m, x]
    exact Nat.cast_div_le
  have hxpos : 0 < x := lt_of_lt_of_le (by positivity : (0 : ℝ) < m) hmx
  have hnlt : n < (m + 1) * d := by
    apply (Nat.div_lt_iff_lt_mul hd).1
    simp [m]
  have hxlt : x < (m : ℝ) + 1 := by
    apply (div_lt_iff₀ hdR).2
    exact_mod_cast (by simpa [Nat.add_mul] using hnlt)
  have hmSuccLe : (m : ℝ) + 1 ≤ 2 * m := by
    exact_mod_cast (show m + 1 ≤ 2 * m by omega)
  have hxTwoM : x ≤ 2 * (m : ℝ) := hxlt.le.trans hmSuccLe
  have hlamM : 0 < lambda (m : ℝ) := lambda_pos hmOne
  have hxOne : (1 : ℝ) ≤ x := hmOne.trans hmx
  have hlamX : 0 < lambda x := lambda_pos hxOne
  have hlamXTwoM : lambda x ≤ lambda (2 * (m : ℝ)) := by
    exact lambda_mono hxpos hxTwoM
  have hlamTwoM : lambda (2 * (m : ℝ)) ≤ 2 * lambda (m : ℝ) := by
    rw [lambda_eq_one_add_log (by positivity),
      lambda_eq_one_add_log (by positivity), Real.log_mul (by norm_num) (by positivity)]
    have hlogTwo : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos zero_lt_two
      norm_num at h
      exact h
    have hlogM : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hmOne
    linarith
  have hlamCompare : lambda x ≤ 2 * lambda (m : ℝ) :=
    hlamXTwoM.trans hlamTwoM
  change (m : ℝ) / lambda (m : ℝ) ≤ 2 * (x / lambda x)
  calc
    (m : ℝ) / lambda (m : ℝ) ≤ x / lambda (m : ℝ) :=
      div_le_div_of_nonneg_right hmx hlamM.le
    _ ≤ 2 * (x / lambda x) := by
      rw [show 2 * (x / lambda x) = (2 * x) / lambda x by ring]
      apply (div_le_div_iff₀ hlamM hlamX).2
      have hmul := mul_le_mul_of_nonneg_left hlamCompare hxpos.le
      nlinarith

/-- Exact-real-quotient version of the uniform block-sum estimate.  This is
the form used after a core `c` and a dyadic scale `X` have been fixed in the
upper-bound argument. -/
theorem exists_forall_sum_card_dyadicPrimeBlock_le_real_scale :
    ∃ C : ℝ, 0 < C ∧
      ∀ (S : Finset ℕ) (c X n : ℕ), 0 < c → 0 < X → 1 ≤ n / (c * X) →
        (∀ j ∈ S, c * X * 2 ^ j ≤ n) →
        (∑ j ∈ S, ((dyadicPrimeBlock j).card : ℝ)) ≤
          C * (((n : ℝ) / ((c : ℝ) * (X : ℝ))) /
            lambda ((n : ℝ) / ((c : ℝ) * (X : ℝ)))) := by
  obtain ⟨C, hCpos, hC⟩ :=
    exists_forall_sum_card_dyadicPrimeBlock_le_scale
  refine ⟨2 * C, mul_pos (by norm_num) hCpos, ?_⟩
  intro S c X n hc hX hquot hroom
  have hnat := hC S c X n hc hX hquot hroom
  have hcompare := natQuotient_div_lambda_le_two_realQuotient_div_lambda
    (Nat.mul_pos hc hX) hquot
  calc
    (∑ j ∈ S, ((dyadicPrimeBlock j).card : ℝ)) ≤
        C * (((n / (c * X) : ℕ) : ℝ) /
          lambda ((n / (c * X) : ℕ) : ℝ)) := hnat
    _ ≤ C * (2 * (((n : ℝ) / ((c * X : ℕ) : ℝ)) /
          lambda ((n : ℝ) / ((c * X : ℕ) : ℝ)))) :=
      mul_le_mul_of_nonneg_left hcompare hCpos.le
    _ = (2 * C) * (((n : ℝ) / ((c : ℝ) * (X : ℝ))) /
          lambda ((n : ℝ) / ((c : ℝ) * (X : ℝ)))) := by
      norm_num
      ring

end
end CoreBridgePrime

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/CoreBridgeDyadic.lean` -/

/-!
# Filtered dyadic `X`-sums for Erdős problem 888

This file connects an ambient finite range of dyadic exponents with the
initial-range estimate in `CoreEstimate`.  The admissibility condition is
downward closed, so the nonzero terms form an initial segment even when the
ambient range is larger than the range allowed by the size condition.
-/

namespace CoreBridgeDyadic

noncomputable section

/-- The dyadic `X`-sum over an ambient range, with terms outside the size
condition discarded. -/
def admissibleDyadicXSum (A ρ : ℝ) (L : ℕ) : ℝ :=
  ∑ j ∈ Finset.range L,
    if ((2 : ℝ) ^ j) ^ 2 * ρ ≤ A then
      1 / (((2 : ℝ) ^ j * ρ) * lambda (A / (2 : ℝ) ^ j))
    else 0

/-- The filtered ambient sum is bounded by the same absolute constant as an
admissible initial dyadic range. -/
theorem admissibleDyadicXSum_le
    {A ρ : ℝ} {L : ℕ} (hA : 1 ≤ A) (hρ : 1 ≤ ρ) :
    admissibleDyadicXSum A ρ L ≤ 4 / (ρ * lambda A) := by
  classical
  let p : ℕ → Prop := fun j ↦ ((2 : ℝ) ^ j) ^ 2 * ρ ≤ A
  have hex : ∃ j : ℕ, j = L ∨ ¬ p j := ⟨L, Or.inl rfl⟩
  let J : ℕ := Nat.find hex
  have hJstop : J = L ∨ ¬ p J := by
    simpa [J] using Nat.find_spec hex
  have hJL : J ≤ L := by
    simpa [J] using Nat.find_min' hex (Or.inl rfl)
  have hp_anti : ∀ {j k : ℕ}, j ≤ k → p k → p j := by
    intro j k hjk hk
    have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num) hjk
    have hsq : ((2 : ℝ) ^ j) ^ 2 ≤ ((2 : ℝ) ^ k) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hpow 2
    exact (mul_le_mul_of_nonneg_right hsq (by linarith)).trans hk
  have hcut (j : ℕ) (hjL : j < L) : p j ↔ j < J := by
    constructor
    · intro hpj
      by_contra hjJ
      have hJj : J ≤ j := Nat.le_of_not_gt hjJ
      have hpJ : p J := hp_anti hJj hpj
      rcases hJstop with hJeq | hnpJ
      · omega
      · exact hnpJ hpJ
    · intro hjJ
      by_contra hnpj
      exact (Nat.find_min hex (by simpa [J] using hjJ)) (Or.inr hnpj)
  have hsum :
      admissibleDyadicXSum A ρ L = CoreEstimate.dyadicXSum A ρ J := by
    unfold admissibleDyadicXSum CoreEstimate.dyadicXSum
    have hrewrite :
        (∑ j ∈ Finset.range L,
            if p j then
              1 / (((2 : ℝ) ^ j * ρ) * lambda (A / (2 : ℝ) ^ j))
            else 0) =
          ∑ j ∈ Finset.range L,
            if j < J then
              1 / (((2 : ℝ) ^ j * ρ) * lambda (A / (2 : ℝ) ^ j))
            else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [hcut j (Finset.mem_range.mp hj)]
    change
      (∑ j ∈ Finset.range L,
          if p j then
            1 / (((2 : ℝ) ^ j * ρ) * lambda (A / (2 : ℝ) ^ j))
          else 0) = _
    rw [hrewrite, ← Finset.sum_filter]
    have hfilter :
        (Finset.range L).filter (fun j ↦ j < J) = Finset.range J := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilter]
  rw [hsum]
  exact CoreEstimate.dyadicXSum_le hA hρ fun j hj ↦ by
    exact (hcut j (hj.trans_le hJL)).mpr hj

end

end CoreBridgeDyadic

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/CoreBridgeDecomp.lean` -/

/-!
# Extracting the largest prime from a squarefree core

This file is the arithmetic bridge between the dyadic core expression and
`CoreEstimate.squarefreeCorePairSum`.  A nontrivial squarefree core is written
canonically as `c = d * r`, where `r` is its largest prime factor.  The
dyadic representative `rho` of `r` then differs from `r` by a factor at most
two.  The last lemma records the corresponding comparison of the exact real
weights used by the two sums.
-/

namespace CoreBridgeDecomp

noncomputable section

/-- The largest prime factor of a nontrivial core. -/
abbrev largestPrime (c : ℕ) : ℕ := Erdos469.largestPrimeFactor c

/-- The old core remaining after its largest prime factor is removed. -/
def oldCore (c : ℕ) : ℕ := c / largestPrime c

/-- The lower endpoint of the canonical dyadic block containing the largest
prime factor of `c`. -/
def dyadicRepresentative (c : ℕ) : ℕ :=
  2 ^ dyadicIndex (largestPrime c)

lemma largestPrime_spec {c : ℕ} (hc : 1 < c) :
    Erdos469.IsLargestPrimeFactor c (largestPrime c) :=
  Erdos469.largestPrimeFactor_spec hc

lemma largestPrime_prime {c : ℕ} (hc : 1 < c) :
    Nat.Prime (largestPrime c) :=
  (largestPrime_spec hc).prime

lemma largestPrime_dvd {c : ℕ} (hc : 1 < c) : largestPrime c ∣ c :=
  (largestPrime_spec hc).dvd

lemma oldCore_mul_largestPrime {c : ℕ} (hc : 1 < c) :
    oldCore c * largestPrime c = c := by
  exact Nat.div_mul_cancel (largestPrime_dvd hc)

lemma oldCore_pos {c : ℕ} (hc : 1 < c) : 0 < oldCore c := by
  unfold oldCore
  exact Nat.div_pos (Nat.le_of_dvd (by omega) (largestPrime_dvd hc))
    (largestPrime_prime hc).pos

lemma one_le_oldCore {c : ℕ} (hc : 1 < c) : 1 ≤ oldCore c :=
  oldCore_pos hc

lemma oldCore_dvd {c : ℕ} (hc : 1 < c) : oldCore c ∣ c := by
  exact ⟨largestPrime c, oldCore_mul_largestPrime hc |>.symm⟩

lemma oldCore_squarefree {c : ℕ} (hc : 1 < c) (hsf : Squarefree c) :
    Squarefree (oldCore c) :=
  hsf.squarefree_of_dvd (oldCore_dvd hc)

lemma largestPrime_not_dvd_oldCore {c : ℕ} (hc : 1 < c)
    (hsf : Squarefree c) : ¬ largestPrime c ∣ oldCore c := by
  intro hdiv
  have hsquare : largestPrime c ^ 2 ∣ c := by
    obtain ⟨k, hk⟩ := hdiv
    refine ⟨k, ?_⟩
    calc
      c = oldCore c * largestPrime c := (oldCore_mul_largestPrime hc).symm
      _ = (largestPrime c * k) * largestPrime c := by rw [hk]
      _ = largestPrime c ^ 2 * k := by ring
  exact (Nat.squarefree_iff_prime_squarefree.mp hsf _
    (largestPrime_prime hc)) (by simpa [pow_two] using hsquare)

/-- Every prime in the old core is strictly smaller than the extracted
largest prime. -/
lemma primeFactor_oldCore_lt_largestPrime {c p : ℕ} (hc : 1 < c)
    (hsf : Squarefree c) (hp : p ∈ (oldCore c).primeFactors) :
    p < largestPrime c := by
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpd : p ∣ c :=
    (Nat.dvd_of_mem_primeFactors hp).trans (oldCore_dvd hc)
  have hple : p ≤ largestPrime c := (largestPrime_spec hc).2.2 p hpprime hpd
  exact lt_of_le_of_ne hple fun hpr ↦ by
    subst p
    exact largestPrime_not_dvd_oldCore hc hsf
      (Nat.dvd_of_mem_primeFactors hp)

lemma dyadicRepresentative_lt_largestPrime {c : ℕ} (hc : 1 < c) :
    dyadicRepresentative c < largestPrime c := by
  have hm := prime_mem_dyadicPrimeBlock (largestPrime_prime hc)
  exact lower_lt_of_mem_dyadicPrimeBlock hm

lemma dyadicRepresentative_le_largestPrime {c : ℕ} (hc : 1 < c) :
    dyadicRepresentative c ≤ largestPrime c :=
  (dyadicRepresentative_lt_largestPrime hc).le

lemma largestPrime_le_two_mul_dyadicRepresentative {c : ℕ} (hc : 1 < c) :
    largestPrime c ≤ 2 * dyadicRepresentative c := by
  have hm := prime_mem_dyadicPrimeBlock (largestPrime_prime hc)
  have hu := le_upper_of_mem_dyadicPrimeBlock hm
  simpa [dyadicRepresentative, pow_succ, Nat.mul_comm] using hu

/-- Replacing the dyadic representative by the actual largest prime costs
at most the factor four in the cubic size condition. -/
lemma oldCore_mul_largestPrime_pow_three_le_four_mul {c n : ℕ}
    (hc : 1 < c)
    (hsize : c * dyadicRepresentative c ^ 2 ≤ n) :
    oldCore c * largestPrime c ^ 3 ≤ 4 * n := by
  have hrho := largestPrime_le_two_mul_dyadicRepresentative hc
  have hrsq : largestPrime c ^ 2 ≤ 4 * dyadicRepresentative c ^ 2 := by
    nlinarith
  calc
    oldCore c * largestPrime c ^ 3 =
        c * largestPrime c ^ 2 := by
      rw [show largestPrime c ^ 3 = largestPrime c * largestPrime c ^ 2 by ring,
        ← Nat.mul_assoc, oldCore_mul_largestPrime hc]
    _ ≤ c * (4 * dyadicRepresentative c ^ 2) :=
      Nat.mul_le_mul_left c hrsq
    _ = 4 * (c * dyadicRepresentative c ^ 2) := by ring
    _ ≤ 4 * n := Nat.mul_le_mul_left 4 hsize

end

end CoreBridgeDecomp

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/CoreBridgeReindex.lean` -/

/-!
# Reindexing the dyadic core weight by its largest prime

This file turns the one-variable squarefree-core sum into the pair sum from
`CoreEstimate`.  For a nontrivial squarefree integer `c`, put
`r = largestPrime c` and `d = oldCore c`.  Then `c = d*r`, all prime factors
of `d` are smaller than `r`, and the dyadic size condition implies
`d*r^3 ≤ 4*n`.
-/

namespace CoreBridgeReindex

noncomputable section

open CoreBridgeDecomp

/-- We regularize the first dyadic scale to `2`.  This is harmless in the
block argument (the core is already smooth below the next endpoint), and it
removes the exceptional identity `largestPrime 2 = 2 > 1^2`. -/
def coreRepresentative (c : ℕ) : ℕ :=
  max 2 (dyadicRepresentative c)

/-- Cores which occur in the one-variable dyadic majorant. -/
def reindexableCores (n : ℕ) : Finset ℕ :=
  (Finset.Icc 2 n).filter fun c ↦
    Squarefree c ∧ c * coreRepresentative c ^ 2 ≤ n

/-- The dyadic weight attached to a squarefree core. -/
def dyadicCoreWeight (n c : ℕ) : ℝ :=
  1 / ((c : ℝ) * coreRepresentative c *
    lambda ((n : ℝ) / ((c : ℝ) * coreRepresentative c)))

/-- The complete finite one-variable core sum. -/
def dyadicCoreSum (n : ℕ) : ℝ :=
  ∑ c ∈ reindexableCores n, dyadicCoreWeight n c

/-- The weight of a pair `(r,d)`, with the largest prime written first. -/
def corePairWeight (n : ℕ) (z : ℕ × ℕ) : ℝ :=
  (1 / (z.1 : ℝ) ^ 2) *
    (1 / ((z.2 : ℝ) *
      lambda ((n : ℝ) / ((z.2 : ℝ) * (z.1 : ℝ) ^ 2))))

/-- The canonical equivalence from a constant sigma type to a product. -/
def sigmaNatToProd : (Σ _ : ℕ, ℕ) ↪ ℕ × ℕ where
  toFun z := (z.1, z.2)
  inj' := by
    intro z w h
    cases z
    cases w
    simp only at h
    simp_all

@[simp] lemma sigmaNatToProd_apply (r d : ℕ) :
    sigmaNatToProd ⟨r, d⟩ = (r, d) := rfl

/-- All prime/core pairs occurring in `squarefreeCorePairSum 4 n`. -/
def eligibleCorePairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (((Finset.Icc 2 (4 * n)).filter Nat.Prime).sigma fun r ↦
    CoreFibers.eligibleCores 4 n r).map sigmaNatToProd

lemma oldCore_mul_largestPrime_all (c : ℕ) :
    oldCore c * largestPrime c = c := by
  by_cases hc : 1 < c
  · exact oldCore_mul_largestPrime hc
  · interval_cases c <;>
      simp [oldCore, largestPrime, Erdos469.largestPrimeFactor]

/-- Pair key used after extracting the largest prime factor. -/
def corePairEmbedding : ℕ ↪ ℕ × ℕ where
  toFun c := (largestPrime c, oldCore c)
  inj' := by
    intro c e h
    have hp := congrArg (fun z : ℕ × ℕ ↦ z.2 * z.1) h
    simpa [oldCore_mul_largestPrime_all] using hp

@[simp] lemma corePairEmbedding_apply (c : ℕ) :
    corePairEmbedding c = (largestPrime c, oldCore c) := rfl

@[simp] lemma mem_reindexableCores {n c : ℕ} :
    c ∈ reindexableCores n ↔
      2 ≤ c ∧ c ≤ n ∧ Squarefree c ∧
        c * coreRepresentative c ^ 2 ≤ n := by
  simp [reindexableCores, and_assoc]

@[simp] lemma mem_eligibleCorePairs {n r d : ℕ} :
    (r, d) ∈ eligibleCorePairs n ↔
      2 ≤ r ∧ r ≤ 4 * n ∧ r.Prime ∧ 1 ≤ d ∧
        d ≤ 4 * n / r ^ 3 ∧ Squarefree d ∧
          ∀ p ∈ d.primeFactors, p < r := by
  simp [eligibleCorePairs, CoreFibers.eligibleCores, and_assoc]

/-- The sigma-form pair sum is definitionally the analytic core pair sum. -/
theorem sum_eligibleCorePairs_eq (n : ℕ) :
    (∑ z ∈ eligibleCorePairs n, corePairWeight n z) =
      CoreEstimate.squarefreeCorePairSum 4 n := by
  classical
  rw [eligibleCorePairs, Finset.sum_map, Finset.sum_sigma]
  unfold CoreEstimate.squarefreeCorePairSum
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases hp : r.Prime
  · simp only [hp, if_true]
    rw [CoreFibers.smoothCoreFiber_eq_sum_eligible, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    simp only [sigmaNatToProd_apply]
    unfold corePairWeight CoreEstimate.logWeight
    ring
  · simp [hp]

/-- Extracting the largest prime sends every source core into the `K=4`
pair range. -/
lemma map_reindexableCores_subset (n : ℕ) :
    (reindexableCores n).map corePairEmbedding ⊆ eligibleCorePairs n := by
  intro z hz
  rcases Finset.mem_map.mp hz with ⟨c, hc, rfl⟩
  change (largestPrime c, oldCore c) ∈ eligibleCorePairs n
  have hcm := mem_reindexableCores.mp hc
  have hc1 : 1 < c := by omega
  have hrp := largestPrime_prime hc1
  have hrdvd := largestPrime_dvd hc1
  rw [mem_eligibleCorePairs]
  refine ⟨hrp.two_le, ?_, hrp, one_le_oldCore hc1, ?_,
    oldCore_squarefree hc1 hcm.2.2.1, ?_⟩
  · have hrc : largestPrime c ≤ c := Nat.le_of_dvd (by omega) hrdvd
    omega
  · apply (Nat.le_div_iff_mul_le (pow_pos hrp.pos 3)).2
    apply oldCore_mul_largestPrime_pow_three_le_four_mul hc1
    calc
      c * dyadicRepresentative c ^ 2 ≤ c * coreRepresentative c ^ 2 := by
        apply Nat.mul_le_mul_left
        exact Nat.pow_le_pow_left (Nat.le_max_right 2 (dyadicRepresentative c)) 2
      _ ≤ n := hcm.2.2.2
  · intro p hp
    exact primeFactor_oldCore_lt_largestPrime hc1 hcm.2.2.1 hp

lemma coreRepresentative_two_le (c : ℕ) : 2 ≤ coreRepresentative c := by
  exact Nat.le_max_left _ _

lemma coreRepresentative_pos (c : ℕ) : 0 < coreRepresentative c := by
  exact zero_lt_two.trans_le (coreRepresentative_two_le c)

lemma coreRepresentative_le_largestPrime {c : ℕ} (hc : 1 < c) :
    coreRepresentative c ≤ largestPrime c := by
  rw [coreRepresentative, max_le_iff]
  exact ⟨(largestPrime_prime hc).two_le,
    dyadicRepresentative_le_largestPrime hc⟩

lemma largestPrime_le_two_mul_coreRepresentative {c : ℕ} (hc : 1 < c) :
    largestPrime c ≤ 2 * coreRepresentative c := by
  exact (largestPrime_le_two_mul_dyadicRepresentative hc).trans
    (Nat.mul_le_mul_left 2 (Nat.le_max_right 2 (dyadicRepresentative c)))

lemma largestPrime_le_coreRepresentative_sq {c : ℕ} (hc : 1 < c) :
    largestPrime c ≤ coreRepresentative c ^ 2 := by
  have htwo := coreRepresentative_two_le c
  have h := largestPrime_le_two_mul_coreRepresentative hc
  nlinarith

lemma oldCore_mul_largestPrime_sq_le {c n : ℕ} (hc : 1 < c)
    (hsize : c * coreRepresentative c ^ 2 ≤ n) :
    oldCore c * largestPrime c ^ 2 ≤ n := by
  calc
    oldCore c * largestPrime c ^ 2 = c * largestPrime c := by
      rw [pow_two, ← Nat.mul_assoc, oldCore_mul_largestPrime hc]
    _ ≤ c * coreRepresentative c ^ 2 :=
      Nat.mul_le_mul_left c (largestPrime_le_coreRepresentative_sq hc)
    _ ≤ n := hsize

/-- Pointwise comparison between the regularized dyadic weight and the
largest-prime/old-core weight. -/
theorem dyadicCoreWeight_le_pairWeight {c n : ℕ} (hc : 1 < c)
    (hsize : c * coreRepresentative c ^ 2 ≤ n) :
    dyadicCoreWeight n c ≤
      2 * corePairWeight n (largestPrime c, oldCore c) := by
  have hdposNat := oldCore_pos hc
  have hrposNat := (largestPrime_prime hc).pos
  have hρposNat := coreRepresentative_pos c
  have hdpos : (0 : ℝ) < oldCore c := by exact_mod_cast hdposNat
  have hrpos : (0 : ℝ) < largestPrime c := by exact_mod_cast hrposNat
  have hρpos : (0 : ℝ) < coreRepresentative c := by exact_mod_cast hρposNat
  have htargetNat := oldCore_mul_largestPrime_sq_le hc hsize
  have hleftNat : c * coreRepresentative c ≤ n := by
    calc
      c * coreRepresentative c ≤ c * coreRepresentative c ^ 2 := by
        apply Nat.mul_le_mul_left
        have := coreRepresentative_two_le c
        nlinarith
      _ ≤ n := hsize
  have hleftArg : (1 : ℝ) ≤ (n : ℝ) /
      ((c : ℝ) * coreRepresentative c) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) <
      (c : ℝ) * coreRepresentative c)]
    norm_num
    exact_mod_cast hleftNat
  have hrightArg : (1 : ℝ) ≤ (n : ℝ) /
      ((oldCore c : ℝ) * (largestPrime c : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) <
      (oldCore c : ℝ) * (largestPrime c : ℝ) ^ 2)]
    norm_num
    exact_mod_cast htargetNat
  have hLleft : 0 < lambda ((n : ℝ) /
      ((c : ℝ) * coreRepresentative c)) := lambda_pos hleftArg
  have hLright : 0 < lambda ((n : ℝ) /
      ((oldCore c : ℝ) * (largestPrime c : ℝ) ^ 2)) := lambda_pos hrightArg
  have hdenomNat : c * coreRepresentative c ≤
      oldCore c * largestPrime c ^ 2 := by
    calc
      c * coreRepresentative c =
          oldCore c * largestPrime c * coreRepresentative c := by
        rw [oldCore_mul_largestPrime hc]
      _ ≤ oldCore c * largestPrime c * largestPrime c :=
        Nat.mul_le_mul_left (oldCore c * largestPrime c)
          (coreRepresentative_le_largestPrime hc)
      _ = oldCore c * largestPrime c ^ 2 := by ring
  have hargmono :
      (n : ℝ) / ((oldCore c : ℝ) * (largestPrime c : ℝ) ^ 2) ≤
        (n : ℝ) / ((c : ℝ) * coreRepresentative c) := by
    apply div_le_div_of_nonneg_left (by positivity)
    · positivity
    · exact_mod_cast hdenomNat
  have hLmono : lambda ((n : ℝ) /
      ((oldCore c : ℝ) * (largestPrime c : ℝ) ^ 2)) ≤
      lambda ((n : ℝ) / ((c : ℝ) * coreRepresentative c)) :=
    lambda_mono (by positivity) hargmono
  have hrhoR : (largestPrime c : ℝ) ≤
      2 * coreRepresentative c := by
    exact_mod_cast largestPrime_le_two_mul_coreRepresentative hc
  have hcR : (c : ℝ) = (oldCore c : ℝ) * largestPrime c := by
    exact_mod_cast (oldCore_mul_largestPrime hc).symm
  rw [hcR] at hLleft hLmono
  rw [dyadicCoreWeight, corePairWeight, hcR]
  let L₁ : ℝ := lambda ((n : ℝ) /
    (((oldCore c : ℝ) * largestPrime c) * coreRepresentative c))
  let L₂ : ℝ := lambda ((n : ℝ) /
    ((oldCore c : ℝ) * (largestPrime c : ℝ) ^ 2))
  have hL₁ : 0 < L₁ := by simpa [L₁, mul_assoc] using hLleft
  have hL₂ : 0 < L₂ := by simpa [L₂] using hLright
  have hL₂L₁ : L₂ ≤ L₁ := by simpa [L₁, L₂, hcR] using hLmono
  have hdenomCompare :
      (oldCore c : ℝ) * (largestPrime c : ℝ) ^ 2 * L₂ ≤
        2 * ((oldCore c : ℝ) * largestPrime c *
          coreRepresentative c * L₁) := by
    calc
      (oldCore c : ℝ) * (largestPrime c : ℝ) ^ 2 * L₂ ≤
          (oldCore c : ℝ) * (largestPrime c : ℝ) ^ 2 * L₁ :=
        mul_le_mul_of_nonneg_left hL₂L₁ (by positivity)
      _ = ((oldCore c : ℝ) * largestPrime c * L₁) * largestPrime c := by ring
      _ ≤ ((oldCore c : ℝ) * largestPrime c * L₁) *
          (2 * coreRepresentative c) :=
        mul_le_mul_of_nonneg_left hrhoR (by positivity)
      _ = 2 * ((oldCore c : ℝ) * largestPrime c *
          coreRepresentative c * L₁) := by ring
  have hleftDen : 0 < (oldCore c : ℝ) * largestPrime c *
      coreRepresentative c * L₁ := by positivity
  have hrightDen : 0 < (oldCore c : ℝ) *
      (largestPrime c : ℝ) ^ 2 * L₂ := by positivity
  have hfrac :
      1 / ((oldCore c : ℝ) * largestPrime c *
        coreRepresentative c * L₁) ≤
      2 / ((oldCore c : ℝ) * (largestPrime c : ℝ) ^ 2 * L₂) := by
    rw [div_le_div_iff₀ hleftDen hrightDen]
    simpa using hdenomCompare
  calc
    1 / ((oldCore c : ℝ) * largestPrime c *
        coreRepresentative c * L₁) ≤
      2 / ((oldCore c : ℝ) * (largestPrime c : ℝ) ^ 2 * L₂) := hfrac
    _ = 2 * ((1 / (largestPrime c : ℝ) ^ 2) *
        (1 / ((oldCore c : ℝ) * L₂))) := by
      field_simp

lemma lambda_pos_of_half_le {x : ℝ} (hx : (1 / 2 : ℝ) ≤ x) :
    0 < lambda x := by
  unfold lambda
  apply Real.log_pos
  have he : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  have hmul := mul_le_mul_of_nonneg_left hx hexp.le
  norm_num at hmul ⊢
  nlinarith

lemma corePairWeight_nonneg_of_mem {n : ℕ} {z : ℕ × ℕ}
    (hz : z ∈ eligibleCorePairs n) : 0 ≤ corePairWeight n z := by
  rcases z with ⟨r, d⟩
  rw [mem_eligibleCorePairs] at hz
  have hrpos : 0 < r := by omega
  have hdpos : 0 < d := by omega
  have hsize : d * r ^ 3 ≤ 4 * n :=
    (Nat.le_div_iff_mul_le (pow_pos hrpos 3)).mp hz.2.2.2.2.1
  have htwice : 2 * (d * r ^ 2) ≤ 4 * n := by
    calc
      2 * (d * r ^ 2) = (d * r ^ 2) * 2 := by ring
      _ ≤ (d * r ^ 2) * r := Nat.mul_le_mul_left _ hz.1
      _ = d * r ^ 3 := by ring
      _ ≤ 4 * n := hsize
  have hhalfNat : d * r ^ 2 ≤ 2 * n := by omega
  have hhalf : (1 / 2 : ℝ) ≤ (n : ℝ) /
      ((d : ℝ) * (r : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) * (r : ℝ) ^ 2)]
    have hhalfR : (d : ℝ) * (r : ℝ) ^ 2 ≤ 2 * n := by
      exact_mod_cast hhalfNat
    nlinarith
  have hlog : 0 < lambda ((n : ℝ) /
      ((d : ℝ) * (r : ℝ) ^ 2)) := lambda_pos_of_half_le hhalf
  unfold corePairWeight
  positivity

/-- The one-variable dyadic core sum is absorbed, with the precise
factor-two loss, by the unconditional squarefree core-pair sum. -/
theorem dyadicCoreSum_le (n : ℕ) :
    dyadicCoreSum n ≤ 2 * CoreEstimate.squarefreeCorePairSum 4 n := by
  classical
  calc
    dyadicCoreSum n = ∑ c ∈ reindexableCores n, dyadicCoreWeight n c := rfl
    _ ≤ ∑ c ∈ reindexableCores n,
        2 * corePairWeight n (corePairEmbedding c) := by
      apply Finset.sum_le_sum
      intro c hc
      have hcm := mem_reindexableCores.mp hc
      simpa only [corePairEmbedding_apply] using
        dyadicCoreWeight_le_pairWeight (by omega : 1 < c) hcm.2.2.2
    _ = ∑ z ∈ (reindexableCores n).map corePairEmbedding,
        2 * corePairWeight n z := by
      rw [Finset.sum_map]
    _ ≤ ∑ z ∈ eligibleCorePairs n, 2 * corePairWeight n z := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (map_reindexableCores_subset n)
      intro z hz hnot
      exact mul_nonneg (by norm_num) (corePairWeight_nonneg_of_mem hz)
    _ = 2 * CoreEstimate.squarefreeCorePairSum 4 n := by
      rw [← sum_eligibleCorePairs_eq, Finset.mul_sum]

end
end CoreBridgeReindex

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/CoreBridgeScale.lean` -/

/-!
# Summing the core weights over the left dyadic scale

The block majorant leaves a finite sum over a squarefree core `c` and a
dyadic exponent `i`.  For `c > 1`, smoothness forces `i` to start at the
dyadic block of the largest prime factor.  The only endpoint exception is
the prime `2`: with the convention `(2^i,2^(i+1)]`, it is not strictly below
the upper endpoint at `i = 0`.  We therefore use the safe starting exponent
`max 1 (dyadicIndex (largestPrime c))`.

After shifting by this exponent, the remaining sum is exactly of the shape
bounded in `CoreBridgeDyadic`.  The resulting safe representative agrees
with `CoreBridgeReindex.coreRepresentative`, so the answer is expressed in
terms of the one-variable sum consumed by the largest-prime reindexing.
-/

namespace CoreBridgeScale

noncomputable section

open CoreBridgeDecomp

/-- The first dyadic exponent at which every prime in a nontrivial core can
be strictly below the upper endpoint.  The `max 1` handles the endpoint
prime `2`. -/
def safeBaseExponent (c : ℕ) : ℕ :=
  max 1 (dyadicIndex (largestPrime c))

/-- The dyadic representative associated to `safeBaseExponent`. -/
def safeRho (c : ℕ) : ℕ := 2 ^ safeBaseExponent c

/-- The weight at a fixed core and left dyadic scale. -/
def scaleWeight (n c i : ℕ) : ℝ :=
  if Squarefree c ∧ c * 2 ^ (2 * i) ≤ n ∧
      ∀ p ∈ c.primeFactors, p < 2 ^ (i + 1) then
    (n : ℝ) /
      ((c : ℝ) * 2 ^ i * lambda ((n : ℝ) / ((c : ℝ) * 2 ^ i)))
  else 0

/-- The finite universal sum of scale weights coming from the block
majorant. -/
def scaleWeightSum (n : ℕ) : ℝ :=
  ∑ c ∈ Finset.Icc 1 n,
    ∑ i ∈ Finset.range (Nat.log 2 n + 1), scaleWeight n c i

lemma safeRho_pos (c : ℕ) : 0 < safeRho c := by
  simp [safeRho]

lemma one_le_safeRho (c : ℕ) : 1 ≤ safeRho c :=
  safeRho_pos c

/-- The safe representative is exactly the regularized representative used
by the largest-prime reindexing. -/
lemma safeRho_eq_coreRepresentative (c : ℕ) :
    safeRho c = CoreBridgeReindex.coreRepresentative c := by
  by_cases hk : dyadicIndex (largestPrime c) = 0
  · simp [safeRho, safeBaseExponent, CoreBridgeReindex.coreRepresentative,
      dyadicRepresentative, hk]
  · have hk1 : 1 ≤ dyadicIndex (largestPrime c) :=
      Nat.one_le_iff_ne_zero.mpr hk
    have hpow : 2 ≤ 2 ^ dyadicIndex (largestPrime c) := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < 2) hk1
    simp [safeRho, safeBaseExponent, CoreBridgeReindex.coreRepresentative,
      dyadicRepresentative, max_eq_right hk1, max_eq_right hpow]

/-- Strict smoothness at scale `i` forces the safe base exponent to be at
most `i`.  In particular, the scale `i = 0` cannot contain the prime `2`,
which is the endpoint issue responsible for `max 1`. -/
lemma safeBaseExponent_le_of_primeFactors_lt {c i : ℕ} (hc : 1 < c)
    (hsmooth : ∀ p ∈ c.primeFactors, p < 2 ^ (i + 1)) :
    safeBaseExponent c ≤ i := by
  have hrmem : largestPrime c ∈ c.primeFactors := by
    exact Nat.mem_primeFactors.mpr
      ⟨largestPrime_prime hc, largestPrime_dvd hc, by omega⟩
  have hrlt := hsmooth (largestPrime c) hrmem
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    subst i
    norm_num at hrlt
    have hrtwo := (largestPrime_prime hc).two_le
    omega
  have hki : dyadicIndex (largestPrime c) ≤ i := by
    by_contra hki
    have hpow : 2 ^ (i + 1) ≤ 2 ^ dyadicIndex (largestPrime c) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hlower := dyadicRepresentative_lt_largestPrime hc
    unfold dyadicRepresentative at hlower
    omega
  exact max_le hi1 hki

lemma scaleWeight_nonneg {n c i : ℕ} : 0 ≤ scaleWeight n c i := by
  unfold scaleWeight
  split_ifs with h
  · have hcpos : 0 < c := by
      by_contra hc
      have : c = 0 := Nat.eq_zero_of_not_pos hc
      subst c
      simp at h
    have hpowpos : 0 < 2 ^ i := by positivity
    have hdenNat : c * 2 ^ i ≤ n := by
      calc
        c * 2 ^ i ≤ c * 2 ^ (2 * i) := by
          apply Nat.mul_le_mul_left
          exact Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ n := h.2.1
    have harg : (1 : ℝ) ≤ (n : ℝ) / ((c : ℝ) * 2 ^ i) := by
      rw [le_div_iff₀]
      · norm_num
        exact_mod_cast hdenNat
      · positivity
    have hlam : 0 < lambda ((n : ℝ) / ((c : ℝ) * 2 ^ i)) :=
      lambda_pos harg
    positivity
  · exact le_rfl

/-- The contribution of the trivial core is precisely the dyadic `X`-sum
with `rho = 1`. -/
lemma scaleWeight_one_eq (n : ℕ) :
    (∑ i ∈ Finset.range (Nat.log 2 n + 1), scaleWeight n 1 i) =
      (n : ℝ) * CoreBridgeDyadic.admissibleDyadicXSum
        (n : ℝ) 1 (Nat.log 2 n + 1) := by
  unfold CoreBridgeDyadic.admissibleDyadicXSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_range] at hi
  have hpow : (2 : ℝ) ^ (2 * i) = ((2 : ℝ) ^ i) ^ 2 := by ring
  by_cases hsize : 2 ^ (2 * i) ≤ n
  · have hsizeR : ((2 : ℝ) ^ i) ^ 2 * 1 ≤ (n : ℝ) := by
      norm_num [← hpow]
      exact_mod_cast hsize
    rw [scaleWeight, if_pos (by simpa using hsize), if_pos hsizeR]
    norm_num
    ring
  · have hsizeR : ¬((2 : ℝ) ^ i) ^ 2 * 1 ≤ (n : ℝ) := by
      norm_num [← hpow]
      have hlt : n < 2 ^ (2 * i) := by omega
      exact_mod_cast hlt
    rw [scaleWeight, if_neg (by simpa using hsize), if_neg hsizeR]
    ring

/-- The trivial-core contribution has the expected `4 n / lambda n`
bound. -/
lemma scaleWeight_one_le {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ Finset.range (Nat.log 2 n + 1), scaleWeight n 1 i) ≤
      4 * (n : ℝ) / lambda (n : ℝ) := by
  rw [scaleWeight_one_eq]
  calc
    (n : ℝ) * CoreBridgeDyadic.admissibleDyadicXSum
        (n : ℝ) 1 (Nat.log 2 n + 1) ≤
        (n : ℝ) * (4 / (1 * lambda (n : ℝ))) := by
      exact mul_le_mul_of_nonneg_left
        (CoreBridgeDyadic.admissibleDyadicXSum_le
          (by exact_mod_cast hn) (by norm_num)) (by positivity)
    _ = 4 * (n : ℝ) / lambda (n : ℝ) := by ring

/-- A scale admitted for a nontrivial core forces that core into the safe
finite set used by `dyadicCoreSum`. -/
lemma mem_reindexableCores_of_scaleWeight_ne_zero {n c i : ℕ}
    (hc2 : 2 ≤ c) (hcn : c ≤ n) (hi : scaleWeight n c i ≠ 0) :
    c ∈ CoreBridgeReindex.reindexableCores n := by
  unfold scaleWeight at hi
  split_ifs at hi with h
  · rw [CoreBridgeReindex.mem_reindexableCores]
    refine ⟨hc2, hcn, h.1, ?_⟩
    have hb := safeBaseExponent_le_of_primeFactors_lt (by omega) h.2.2
    have hpow : safeRho c ≤ 2 ^ i := by
      unfold safeRho
      exact Nat.pow_le_pow_right (by omega) hb
    rw [← safeRho_eq_coreRepresentative]
    calc
      c * safeRho c ^ 2 ≤ c * (2 ^ i) ^ 2 := by gcongr
      _ = c * 2 ^ (2 * i) := by
        rw [show 2 * i = i * 2 by omega, pow_mul]
      _ ≤ n := h.2.1
  · exact (hi rfl).elim

/-- For a fixed nontrivial core, shifting by `safeBaseExponent` turns the
remaining finite sum into a filtered dyadic `X`-sum. -/
lemma scaleWeight_core_le_admissible {n c : ℕ}
    (hc : c ∈ CoreBridgeReindex.reindexableCores n) :
    (∑ i ∈ Finset.range (Nat.log 2 n + 1), scaleWeight n c i) ≤
      ((n : ℝ) / c) *
        CoreBridgeDyadic.admissibleDyadicXSum
          ((n : ℝ) / ((c : ℝ) * safeRho c)) (safeRho c : ℝ)
          (Nat.log 2 n + 1 - safeBaseExponent c) := by
  classical
  let L := Nat.log 2 n + 1
  let b := safeBaseExponent c
  let ρ := safeRho c
  have hcm := CoreBridgeReindex.mem_reindexableCores.mp hc
  have hc1 : 1 < c := by omega
  have hρpos : 0 < ρ := by simpa [ρ] using safeRho_pos c
  have hρRpos : (0 : ℝ) < ρ := by exact_mod_cast hρpos
  have hcRpos : (0 : ℝ) < c := by positivity
  have hremove :
      (∑ i ∈ Finset.range L, scaleWeight n c i) =
        ∑ i ∈ Finset.Ico b L, scaleWeight n c i := by
    symm
    apply Finset.sum_subset
    · intro i hi
      simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢
      exact hi.2
    · intro i hiRange hiNot
      simp only [Finset.mem_range] at hiRange
      have hib : i < b := by
        simp only [Finset.mem_Ico, not_and] at hiNot
        by_contra h
        have hbi : b ≤ i := Nat.le_of_not_gt h
        exact hiNot hbi hiRange
      unfold scaleWeight
      split_ifs with h
      · exact (not_le_of_gt hib
          (safeBaseExponent_le_of_primeFactors_lt hc1 h.2.2)).elim
      · rfl
  rw [hremove, Finset.sum_Ico_eq_sum_range]
  unfold CoreBridgeDyadic.admissibleDyadicXSum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  simp only [Finset.mem_range] at hj
  have hρeq : ρ = 2 ^ b := by simp [ρ, b, safeRho]
  have hpowNat : 2 ^ (b + j) = ρ * 2 ^ j := by
    rw [hρeq, pow_add]
  have hpowR : (2 : ℝ) ^ (b + j) = (ρ : ℝ) * (2 : ℝ) ^ j := by
    exact_mod_cast hpowNat
  by_cases hmain : Squarefree c ∧ c * 2 ^ (2 * (b + j)) ≤ n ∧
      ∀ p ∈ c.primeFactors, p < 2 ^ (b + j + 1)
  · have hfilter : ((2 : ℝ) ^ j) ^ 2 * (ρ : ℝ) ≤
        (n : ℝ) / ((c : ℝ) * ρ) := by
      rw [le_div_iff₀ (mul_pos hcRpos hρRpos)]
      have hcast :
          ((c * 2 ^ (2 * (b + j)) : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hmain.2.1
      norm_num at hcast ⊢
      rw [show (2 : ℝ) ^ (2 * (b + j)) =
          (((2 : ℝ) ^ b) * (2 : ℝ) ^ j) ^ 2 by
        rw [show 2 * (b + j) = (b + j) * 2 by omega, pow_mul, pow_add]] at hcast
      have hρcast : (ρ : ℝ) = (2 : ℝ) ^ b := by exact_mod_cast hρeq
      rw [← hρcast] at hcast
      nlinarith
    rw [scaleWeight, if_pos hmain, if_pos hfilter]
    have harg :
        (n : ℝ) / ((c : ℝ) * (2 : ℝ) ^ (b + j)) =
          ((n : ℝ) / ((c : ℝ) * ρ)) / (2 : ℝ) ^ j := by
      rw [hpowR]
      field_simp
    rw [harg, hpowR]
    dsimp [ρ]
    have hAone : (1 : ℝ) ≤
        ((n : ℝ) / ((c : ℝ) * safeRho c)) / (2 : ℝ) ^ j := by
      rw [le_div_iff₀ (by positivity)]
      calc
        (1 : ℝ) * (2 : ℝ) ^ j = (2 : ℝ) ^ j * 1 := by ring
        _ ≤ ((2 : ℝ) ^ j) ^ 2 * (safeRho c : ℝ) := by
          have hjone : (1 : ℝ) ≤ (2 : ℝ) ^ j :=
            one_le_pow₀ (by norm_num)
          have hρone : (1 : ℝ) ≤ safeRho c := by
            exact_mod_cast one_le_safeRho c
          nlinarith
        _ ≤ (n : ℝ) / ((c : ℝ) * safeRho c) := by
          simpa [ρ] using hfilter
    have hlam : lambda (((n : ℝ) / ((c : ℝ) * safeRho c)) /
        (2 : ℝ) ^ j) ≠ 0 := (lambda_pos hAone).ne'
    field_simp [hlam]
    apply le_refl
  · rw [scaleWeight, if_neg hmain]
    split_ifs with hfilter
    · have hAone : (1 : ℝ) ≤
          ((n : ℝ) / ((c : ℝ) * ρ)) / (2 : ℝ) ^ j := by
        rw [le_div_iff₀ (by positivity)]
        calc
          (1 : ℝ) * (2 : ℝ) ^ j = (2 : ℝ) ^ j * 1 := by ring
          _ ≤ ((2 : ℝ) ^ j) ^ 2 * (ρ : ℝ) := by
            have hjone : (1 : ℝ) ≤ (2 : ℝ) ^ j :=
              one_le_pow₀ (by norm_num)
            have hρone : (1 : ℝ) ≤ ρ := by exact_mod_cast one_le_safeRho c
            nlinarith
          _ ≤ (n : ℝ) / ((c : ℝ) * ρ) := hfilter
      have hlam := lambda_pos hAone
      dsimp [ρ] at hfilter hAone hlam ⊢
      positivity
    · simp

/-- The contribution of a fixed nontrivial core is bounded by four times
its term in `dyadicCoreSum`. -/
lemma scaleWeight_core_le {n c : ℕ}
    (hc : c ∈ CoreBridgeReindex.reindexableCores n) :
    (∑ i ∈ Finset.range (Nat.log 2 n + 1), scaleWeight n c i) ≤
      4 * (n : ℝ) * CoreBridgeReindex.dyadicCoreWeight n c := by
  have hcm := CoreBridgeReindex.mem_reindexableCores.mp hc
  have hρpos : (0 : ℝ) < safeRho c := by
    exact_mod_cast safeRho_pos c
  have hcpos : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hsize : c * safeRho c ^ 2 ≤ n := by
    rw [safeRho_eq_coreRepresentative]
    exact hcm.2.2.2
  have hcρ : c * safeRho c ≤ n := by
    calc
      c * safeRho c ≤ c * safeRho c ^ 2 := by
        gcongr
        rw [pow_two]
        exact Nat.le_mul_of_pos_left _ (safeRho_pos c)
      _ ≤ n := hsize
  have hA : (1 : ℝ) ≤ (n : ℝ) / ((c : ℝ) * safeRho c) := by
    rw [le_div_iff₀ (mul_pos hcpos hρpos)]
    norm_num
    exact_mod_cast hcρ
  calc
    (∑ i ∈ Finset.range (Nat.log 2 n + 1), scaleWeight n c i) ≤
        ((n : ℝ) / c) *
          CoreBridgeDyadic.admissibleDyadicXSum
            ((n : ℝ) / ((c : ℝ) * safeRho c)) (safeRho c : ℝ)
            (Nat.log 2 n + 1 - safeBaseExponent c) :=
      scaleWeight_core_le_admissible hc
    _ ≤ ((n : ℝ) / c) *
        (4 / ((safeRho c : ℝ) *
          lambda ((n : ℝ) / ((c : ℝ) * safeRho c)))) := by
      exact mul_le_mul_of_nonneg_left
        (CoreBridgeDyadic.admissibleDyadicXSum_le hA
          (by exact_mod_cast one_le_safeRho c)) (by positivity)
    _ = 4 * (n : ℝ) * CoreBridgeReindex.dyadicCoreWeight n c := by
      unfold CoreBridgeReindex.dyadicCoreWeight
      rw [← safeRho_eq_coreRepresentative]
      ring

/-- Strong finite scale-sum estimate.  The constant `4` in front of the
nontrivial-core sum is stronger than the factor `8` needed downstream. -/
theorem scaleWeightSum_le {n : ℕ} (hn : 1 ≤ n) :
    scaleWeightSum n ≤
      4 * (n : ℝ) / lambda (n : ℝ) +
        4 * (n : ℝ) * CoreBridgeReindex.dyadicCoreSum n := by
  classical
  have hIcc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext c
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  unfold scaleWeightSum
  rw [hIcc, Finset.sum_insert (by simp)]
  calc
    (∑ i ∈ Finset.range (Nat.log 2 n + 1), scaleWeight n 1 i) +
        ∑ c ∈ Finset.Icc 2 n,
          ∑ i ∈ Finset.range (Nat.log 2 n + 1), scaleWeight n c i ≤
        4 * (n : ℝ) / lambda (n : ℝ) +
          ∑ c ∈ Finset.Icc 2 n,
            if c ∈ CoreBridgeReindex.reindexableCores n then
              4 * (n : ℝ) * CoreBridgeReindex.dyadicCoreWeight n c
            else 0 := by
      apply add_le_add (scaleWeight_one_le hn)
      apply Finset.sum_le_sum
      intro c hc
      by_cases hm : c ∈ CoreBridgeReindex.reindexableCores n
      · simp only [hm, if_true]
        exact scaleWeight_core_le hm
      · simp only [hm, if_false]
        apply Finset.sum_nonpos
        intro i hi
        have hz : scaleWeight n c i = 0 := by
          by_contra hne
          exact hm (mem_reindexableCores_of_scaleWeight_ne_zero
            (Finset.mem_Icc.mp hc).1 (Finset.mem_Icc.mp hc).2 hne)
        rw [hz]
    _ = 4 * (n : ℝ) / lambda (n : ℝ) +
        4 * (n : ℝ) * CoreBridgeReindex.dyadicCoreSum n := by
      congr 1
      rw [CoreBridgeReindex.dyadicCoreSum, Finset.mul_sum]
      rw [← Finset.sum_filter]
      apply Finset.sum_congr
      · ext c
        simp [CoreBridgeReindex.reindexableCores]
      · intro c hc
        rfl

end

end CoreBridgeScale

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/CoreBridge.lean` -/

section
/-!
# The linear core term in the squarefree block estimate

This file bridges the exact, set-dependent dyadic block cover to the
unconditional squarefree-core sum.  The summand is the linear term
`2 T(i,j) N(j)` in the coloured Kővári--Sós--Turán estimate.  Only the
canonical occupied blocks are summed; in particular every index pair
satisfies `i ≤ j`.
-/

open Filter Asymptotics
namespace CoreBridge

noncomputable section

/-- The disjoint-union prime estimate collapses the right-block sum.  The
constant is uniform in the ambient parameter, the core, and both dyadic
indices. -/
theorem exists_forall_regroupedCoreSum_le_scaleWeightSum :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      CoreBridgeBlocks.regroupedCoreSum n ≤
        C * CoreBridgeScale.scaleWeightSum n := by
  obtain ⟨C, hCpos, hC⟩ :=
    CoreBridgePrime.exists_forall_sum_card_dyadicPrimeBlock_le_real_scale
  refine ⟨2 * C, mul_pos (by norm_num) hCpos, fun n ↦ ?_⟩
  unfold CoreBridgeBlocks.regroupedCoreSum
  calc
    (∑ i ∈ CoreBridgeBlocks.coreScaleIndexSet n,
        ∑ c ∈ CoreBridgeBlocks.coreScaleCoreSet n i,
          2 * ∑ j ∈ CoreBridgeBlocks.rightIndexSet n i c,
            ((dyadicPrimeBlock j).card : ℝ)) ≤
        ∑ i ∈ CoreBridgeBlocks.coreScaleIndexSet n,
          ∑ c ∈ CoreBridgeBlocks.coreScaleCoreSet n i,
            (2 * C) * CoreBridgeScale.scaleWeight n c i := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro c hc
      have hcData := CoreBridgeBlocks.mem_coreScaleCoreSet.mp hc
      have hcpos : 0 < c := by omega
      have hXpos : 0 < 2 ^ i := by positivity
      have hden : c * 2 ^ i ≤ n := by
        calc
          c * 2 ^ i ≤ c * 2 ^ (2 * i) := by
            apply Nat.mul_le_mul_left
            exact Nat.pow_le_pow_right (by omega) (by omega)
          _ ≤ n := hcData.2.2.2.1
      have hquot : 1 ≤ n / (c * 2 ^ i) := by
        exact (Nat.le_div_iff_mul_le (Nat.mul_pos hcpos hXpos)).2
          (by simpa using hden)
      have hroom : ∀ j ∈ CoreBridgeBlocks.rightIndexSet n i c,
          c * 2 ^ i * 2 ^ j ≤ n := by
        intro j hj
        exact (CoreBridgeBlocks.mem_rightIndexSet.mp hj).2.2
      have hp := hC (CoreBridgeBlocks.rightIndexSet n i c) c (2 ^ i) n
        hcpos hXpos hquot hroom
      calc
        2 * ∑ j ∈ CoreBridgeBlocks.rightIndexSet n i c,
            ((dyadicPrimeBlock j).card : ℝ) ≤
            2 * (C * (((n : ℝ) / ((c : ℝ) * (2 ^ i : ℕ))) /
              lambda ((n : ℝ) / ((c : ℝ) * (2 ^ i : ℕ))))) := by
          gcongr
        _ = (2 * C) * CoreBridgeScale.scaleWeight n c i := by
          rw [CoreBridgeScale.scaleWeight, if_pos]
          · norm_num
            ring
          · exact ⟨hcData.2.2.1, hcData.2.2.2.1, hcData.2.2.2.2⟩
    _ = (2 * C) * CoreBridgeScale.scaleWeightSum n := by
      simp_rw [← Finset.mul_sum]
      congr 1
      rw [CoreBridgeScale.scaleWeightSum, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      unfold CoreBridgeBlocks.coreScaleCoreSet
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro c hc
      unfold CoreBridgeScale.scaleWeight
      split_ifs <;> rfl

/-- The set-independent triangular `2 T N` sum used by the final assembly is
exactly the same finite triple sum as `regroupedCoreSum`. -/
theorem universalCoreTerm_eq_regroupedCoreSum (n : ℕ) :
    universalCoreTerm n = CoreBridgeBlocks.regroupedCoreSum n := by
  rw [← CoreBridgeBlocks.scalePairCoreSum_eq_regroupedCoreSum]
  unfold universalCoreTerm triangularBlockIndices
  rw [Finset.sum_filter]
  unfold CoreBridgeBlocks.scalePairCoreSum
  apply Finset.sum_congr rfl
  intro ij hij
  have hi := (Finset.mem_product.mp hij).1
  have hj := (Finset.mem_product.mp hij).2
  change (if ij.1 ≤ ij.2 then
      2 * ((blockCoreCandidates n ij.1 ij.2).card : ℝ) *
        ((dyadicPrimeBlock ij.2).card : ℝ)
    else 0) =
      ∑ _c ∈ (CoreBridgeBlocks.coreScaleCoreSet n ij.1).filter
          (fun c ↦ ij.2 ∈ CoreBridgeBlocks.rightIndexSet n ij.1 c),
        2 * ((dyadicPrimeBlock ij.2).card : ℝ)
  by_cases hord : ij.1 ≤ ij.2
  · rw [if_pos hord]
    have hsets : blockCoreCandidates n ij.1 ij.2 =
        (CoreBridgeBlocks.coreScaleCoreSet n ij.1).filter
          (fun c ↦ ij.2 ∈ CoreBridgeBlocks.rightIndexSet n ij.1 c) := by
      ext c
      rw [mem_blockCoreCandidates, Finset.mem_filter,
        CoreBridgeBlocks.mem_coreScaleCoreSet,
        CoreBridgeBlocks.mem_rightIndexSet]
      have hi' : ij.1 < Nat.log 2 n + 1 := by
        simpa [CoreBridgeBlocks.coreScaleIndexSet] using hi
      have hj' : ij.2 < Nat.log 2 n + 1 := by
        simpa [CoreBridgeBlocks.coreScaleIndexSet] using hj
      constructor
      · rintro ⟨hc1, hcn, _hord, hsf, hsize, hsmooth⟩
        refine ⟨⟨hc1, hcn, hsf, ?_, hsmooth⟩, hj', hord, hsize⟩
        have hpow : 2 ^ ij.1 ≤ 2 ^ ij.2 :=
          Nat.pow_le_pow_right (by norm_num) hord
        calc
          c * 2 ^ (2 * ij.1) = c * 2 ^ ij.1 * 2 ^ ij.1 := by
            rw [show 2 * ij.1 = ij.1 + ij.1 by omega, pow_add, mul_assoc]
          _ ≤ c * 2 ^ ij.1 * 2 ^ ij.2 :=
            Nat.mul_le_mul_left (c * 2 ^ ij.1) hpow
          _ ≤ n := hsize
      · rintro ⟨⟨hc1, hcn, hsf, _hsquare, hsmooth⟩,
          _hj, _hord, hsize⟩
        exact ⟨hc1, hcn, hord, hsf, hsize, hsmooth⟩
    rw [← hsets]
    simp
    ring
  · rw [if_neg hord]
    have hempty : (CoreBridgeBlocks.coreScaleCoreSet n ij.1).filter
        (fun c ↦ ij.2 ∈ CoreBridgeBlocks.rightIndexSet n ij.1 c) = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨c, hc⟩
      exact hord (CoreBridgeBlocks.mem_rightIndexSet.mp
        (Finset.mem_filter.mp hc).2).2.1
    rw [hempty]
    simp

/-- The scale of the unconditional core-pair estimate, before the harmless
extra `log log n` factor in the final comparison function. -/
def coreScale (n : ℕ) : ℝ := (n : ℝ) / lambda (n : ℝ)

/-- `n / lambda(n)` is smaller than the target comparison scale once
`log log n ≥ 1`. -/
theorem coreScale_isBigO_scale : coreScale =O[atTop] scale := by
  refine IsBigO.of_bound 2 ?_
  have hlog := (Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hloglog := (Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop 1
  filter_upwards [hlog, hloglog, eventually_ge_atTop 1] with n hnlog hnloglog hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlam : 0 < lambda (n : ℝ) := lambda_pos (by exact_mod_cast hn)
  have hrealLog : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hnlog
  have hlam_ge : Real.log (n : ℝ) ≤ lambda (n : ℝ) := by
    rw [lambda_eq_one_add_log hnpos.ne']
    linarith
  have hcore : 0 ≤ coreScale n := div_nonneg hnpos.le hlam.le
  have hscale : 0 ≤ scale n := by
    rw [scale]
    positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hcore,
    abs_of_nonneg hscale]
  calc
    coreScale n = (n : ℝ) / lambda (n : ℝ) := rfl
    _ ≤ (n : ℝ) / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_left hnpos.le hrealLog hlam_ge
    _ ≤ scale n := by
      rw [scale]
      have hnloglog0 : 0 ≤ Real.log (Real.log (n : ℝ)) :=
        zero_le_one.trans hnloglog
      calc
        (n : ℝ) / Real.log (n : ℝ) =
            ((n : ℝ) / Real.log (n : ℝ)) * 1 := by ring
        _ ≤ ((n : ℝ) / Real.log (n : ℝ)) *
            Real.log (Real.log (n : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hnloglog
            (div_nonneg hnpos.le hrealLog.le)
        _ = (n : ℝ) * Real.log (Real.log (n : ℝ)) /
            Real.log (n : ℝ) := by ring
    _ ≤ 2 * scale n := by linarith

/-- The analytic majorant after separating the core `c = 1` and writing
every nontrivial squarefree core as `c = d r`, with `r` its largest prime
factor.  The fixed constant `4` accommodates the factor-two dyadic endpoint
loss in `r < 2X`. -/
def corePairMajorant (n : ℕ) : ℝ :=
  coreScale n + (n : ℝ) * CoreEstimate.squarefreeCorePairSum 4 n

theorem corePairMajorant_isBigO_coreScale :
    corePairMajorant =O[atTop] coreScale := by
  have hpair := CoreFibers.squarefreeCorePairSum_isBigO 4 (by omega)
  have hmul' :
      (fun n : ℕ ↦ (n : ℝ) * CoreEstimate.squarefreeCorePairSum 4 n)
        =O[atTop] coreScale := by
    obtain ⟨C, hC⟩ := hpair.bound
    refine IsBigO.of_bound C ?_
    filter_upwards [hC] with n hn
    calc
      ‖(n : ℝ) * CoreEstimate.squarefreeCorePairSum 4 n‖ =
          ‖(n : ℝ)‖ * ‖CoreEstimate.squarefreeCorePairSum 4 n‖ :=
        norm_mul _ _
      _ ≤ ‖(n : ℝ)‖ *
          (C * ‖1 / CoreEstimate.logWeight (n : ℝ)‖) :=
        mul_le_mul_of_nonneg_left hn (norm_nonneg _)
      _ = C * ‖coreScale n‖ := by
        simp only [coreScale, CoreEstimate.logWeight,
          div_eq_mul_inv, norm_mul, one_mul]
        ring
  exact (isBigO_refl coreScale atTop).add hmul'

theorem corePairMajorant_isBigO_scale :
    corePairMajorant =O[atTop] scale :=
  corePairMajorant_isBigO_coreScale.trans coreScale_isBigO_scale

theorem squarefreeCorePairSum_four_nonneg (n : ℕ) :
    0 ≤ CoreEstimate.squarefreeCorePairSum 4 n := by
  rw [← CoreBridgeReindex.sum_eligibleCorePairs_eq]
  exact Finset.sum_nonneg fun z hz ↦
    CoreBridgeReindex.corePairWeight_nonneg_of_mem hz

theorem coreScale_nonneg (n : ℕ) : 0 ≤ coreScale n := by
  obtain rfl | hn := n.eq_zero_or_pos
  · simp [coreScale, lambda]
  · exact div_nonneg (by positivity)
      (lambda_pos (by exact_mod_cast hn)).le

theorem corePairMajorant_nonneg (n : ℕ) : 0 ≤ corePairMajorant n := by
  exact add_nonneg (coreScale_nonneg n)
    (mul_nonneg (by positivity) (squarefreeCorePairSum_four_nonneg n))

theorem scaleWeightSum_nonneg (n : ℕ) :
    0 ≤ CoreBridgeScale.scaleWeightSum n := by
  unfold CoreBridgeScale.scaleWeightSum
  exact Finset.sum_nonneg fun c hc ↦
    Finset.sum_nonneg fun i hi ↦ CoreBridgeScale.scaleWeight_nonneg

/-- The right-prime disjoint-union estimate, packaged as a Big-O relation. -/
theorem regroupedCoreSum_isBigO_scaleWeightSum :
    CoreBridgeBlocks.regroupedCoreSum =O[atTop]
      CoreBridgeScale.scaleWeightSum := by
  obtain ⟨C, hCpos, hC⟩ :=
    exists_forall_regroupedCoreSum_le_scaleWeightSum
  refine IsBigO.of_bound C (Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_of_nonneg (by
      unfold CoreBridgeBlocks.regroupedCoreSum
      positivity),
    Real.norm_of_nonneg (scaleWeightSum_nonneg n)]
  exact hC n

/-- The dyadic `X`-sum and largest-prime reindexing absorb the complete
scale-weight sum into the unconditional core-pair majorant. -/
theorem scaleWeightSum_isBigO_corePairMajorant :
    CoreBridgeScale.scaleWeightSum =O[atTop] corePairMajorant := by
  refine IsBigO.of_bound 8 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hscale := CoreBridgeScale.scaleWeightSum_le hn
  have hreindex := CoreBridgeReindex.dyadicCoreSum_le n
  have hmul :
      4 * (n : ℝ) * CoreBridgeReindex.dyadicCoreSum n ≤
        8 * (n : ℝ) * CoreEstimate.squarefreeCorePairSum 4 n := by
    calc
      4 * (n : ℝ) * CoreBridgeReindex.dyadicCoreSum n ≤
          4 * (n : ℝ) *
            (2 * CoreEstimate.squarefreeCorePairSum 4 n) :=
        mul_le_mul_of_nonneg_left hreindex (by positivity)
      _ = 8 * (n : ℝ) * CoreEstimate.squarefreeCorePairSum 4 n := by ring
  have hpoint : CoreBridgeScale.scaleWeightSum n ≤
      8 * corePairMajorant n := by
    calc
      CoreBridgeScale.scaleWeightSum n ≤
          4 * coreScale n +
            4 * (n : ℝ) * CoreBridgeReindex.dyadicCoreSum n := by
        rw [coreScale]
        convert hscale using 1
        ring
      _ ≤ 4 * coreScale n +
          8 * (n : ℝ) * CoreEstimate.squarefreeCorePairSum 4 n :=
        add_le_add le_rfl hmul
      _ ≤ 8 * corePairMajorant n := by
        unfold corePairMajorant
        have hc := coreScale_nonneg n
        have hp : 0 ≤ (n : ℝ) * CoreEstimate.squarefreeCorePairSum 4 n :=
          mul_nonneg (Nat.cast_nonneg _)
          (squarefreeCorePairSum_four_nonneg n)
        nlinarith
  rw [Real.norm_of_nonneg (scaleWeightSum_nonneg n),
    Real.norm_of_nonneg (corePairMajorant_nonneg n)]
  exact hpoint

theorem regroupedCoreSum_isBigO_scale :
    CoreBridgeBlocks.regroupedCoreSum =O[atTop] scale :=
  regroupedCoreSum_isBigO_scaleWeightSum.trans
    (scaleWeightSum_isBigO_corePairMajorant.trans
      corePairMajorant_isBigO_scale)

/-- Unconditional analytic estimate for the exact universal `S₂` term
consumed by the upper-bound assembly. -/
theorem universalCoreTerm_isBigO_scale :
    universalCoreTerm =O[atTop] scale := by
  rw [show universalCoreTerm = CoreBridgeBlocks.regroupedCoreSum from
    funext universalCoreTerm_eq_regroupedCoreSum]
  exact regroupedCoreSum_isBigO_scale

end
end CoreBridge

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/RectangleTerm.lean` -/

section
/-!
# Erdős Problem 888: the dyadic rectangle term

The rectangle term in the coloured-graph estimate is first bounded blockwise
using `T(X,Y) ≤ n/(XY)`.  After summing the inner dyadic variable by a
geometric-series estimate, what remains at the scale `n = 2 ^ J` is

`2 ^ J * ∑ i ≤ J, 1 / ((i+1) * (J-i+1))`.

This file packages that exponent-indexed finite sum as `rectangleTerm`.  The
exact convolution identity from `DyadicSums` proves an explicit
`2 ^ J * log J / J` bound.  We then compare this expression, with all
constants and small-value issues accounted for, to the original Erdős 888
scale evaluated at `2 ^ J`.  Thus `rectangleTerm_isBigO_dyadicScale` is the
finite-sum form of the estimate `S₁ ≪ n log log n / log n`.
-/

open Filter
namespace RectangleTerm

/-- The finite exponent-indexed majorant for the rectangle contribution at
the ambient dyadic scale `2 ^ J`. -/
noncomputable def rectangleTerm (J : ℕ) : ℝ :=
  (2 : ℝ) ^ J * DyadicSums.harmonicConvolution J

/-- The elementary dyadic `n log log n / log n` benchmark.  Under
`n = 2 ^ J`, this is, up to fixed constants, precisely
`n * log (log n) / log n`. -/
noncomputable def dyadicRectangleBenchmark (J : ℕ) : ℝ :=
  (2 : ℝ) ^ J * (1 + Real.log (J + 1)) / (J + 2)

/-- The exponent-indexed rectangle contribution is at most twice the
standard dyadic benchmark. -/
theorem rectangleTerm_le_benchmark (J : ℕ) :
    rectangleTerm J ≤ 2 * dyadicRectangleBenchmark J := by
  unfold rectangleTerm dyadicRectangleBenchmark
  have hpow : 0 ≤ (2 : ℝ) ^ J := by positivity
  calc
    (2 : ℝ) ^ J * DyadicSums.harmonicConvolution J ≤
        (2 : ℝ) ^ J *
          (2 * (1 + Real.log (J + 1 : ℕ)) / (J + 2 : ℕ)) :=
      mul_le_mul_of_nonneg_left (DyadicSums.harmonicConvolution_le_log J) hpow
    _ = 2 * ((2 : ℝ) ^ J * (1 + Real.log (J + 1 : ℕ)) /
          (J + 2 : ℕ)) := by
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      ring
    _ = 2 * dyadicRectangleBenchmark J := by
      simp only [dyadicRectangleBenchmark, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]

/-- On dyadic arguments, the elementary benchmark is eventually bounded by
four times the exact comparison scale in the statement of Problem 888. -/
theorem eventually_dyadicRectangleBenchmark_le_scale :
    ∀ᶠ J : ℕ in atTop,
      dyadicRectangleBenchmark J ≤ 4 * scale (2 ^ J) := by
  have hlog2pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog2le : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  have hlogJ : Tendsto (fun J : ℕ ↦ Real.log (J : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards
      [hlogJ.eventually (eventually_ge_atTop
        (max 2 (-2 * Real.log (Real.log (2 : ℝ)))))]
      with J hJ
  have hJlog2 : 2 ≤ Real.log (J : ℝ) := le_trans (le_max_left _ _) hJ
  have hJlogc : -2 * Real.log (Real.log (2 : ℝ)) ≤
      Real.log (J : ℝ) := le_trans (le_max_right _ _) hJ
  have hJnat : 1 ≤ J := by
    by_contra h
    have hJ0 : J = 0 := by omega
    subst J
    norm_num at hJlog2
  have hJone : (1 : ℝ) ≤ J := by exact_mod_cast hJnat
  have hJpos : (0 : ℝ) < J := lt_of_lt_of_le zero_lt_one hJone
  have hJ1pos : (0 : ℝ) < J + 1 := by positivity
  have htwoJpos : (0 : ℝ) < 2 * J := mul_pos (by norm_num) hJpos
  have hJ1le : (J : ℝ) + 1 ≤ 2 * J := by linarith
  have hlogJ1 : Real.log ((J : ℝ) + 1) ≤ Real.log (2 * J) :=
    Real.strictMonoOn_log.monotoneOn hJ1pos htwoJpos hJ1le
  have hlogJ1' : 1 + Real.log ((J : ℝ) + 1) ≤
      2 * Real.log (J : ℝ) := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hJpos.ne'] at hlogJ1
    linarith
  have hden : (J : ℝ) * Real.log 2 ≤ J := by nlinarith
  have hdenpos : 0 < (J : ℝ) * Real.log 2 := mul_pos hJpos hlog2pos
  have hnumpos : 0 ≤ (1 / 2 : ℝ) * Real.log (J : ℝ) := by
    positivity
  have hbench :
      dyadicRectangleBenchmark J ≤
        (2 : ℝ) ^ J * (2 * Real.log (J : ℝ)) / J := by
    unfold dyadicRectangleBenchmark
    apply div_le_div₀
    · positivity
    · exact mul_le_mul_of_nonneg_left hlogJ1' (by positivity)
    · positivity
    · norm_num
  have hscale :
      (2 : ℝ) ^ J * ((1 / 2 : ℝ) * Real.log (J : ℝ)) / J ≤
        scale (2 ^ J) := by
    unfold scale
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hpow : 0 ≤ (2 : ℝ) ^ J := by positivity
    have hnum :
        (1 / 2 : ℝ) * Real.log (J : ℝ) ≤
          Real.log ((J : ℝ) * Real.log 2) := by
      rw [Real.log_mul hJpos.ne' hlog2pos.ne']
      linarith
    have hfrac1 :
        ((1 / 2 : ℝ) * Real.log (J : ℝ)) / J ≤
          ((1 / 2 : ℝ) * Real.log (J : ℝ)) /
            ((J : ℝ) * Real.log 2) := by
      exact div_le_div_of_nonneg_left hnumpos hdenpos hden
    have hfrac2 :
        ((1 / 2 : ℝ) * Real.log (J : ℝ)) /
            ((J : ℝ) * Real.log 2) ≤
          Real.log ((J : ℝ) * Real.log 2) /
            ((J : ℝ) * Real.log 2) := by
      exact div_le_div_of_nonneg_right hnum hdenpos.le
    calc
      (2 : ℝ) ^ J * ((1 / 2 : ℝ) * Real.log (J : ℝ)) / J =
          (2 : ℝ) ^ J *
            (((1 / 2 : ℝ) * Real.log (J : ℝ)) / J) := by ring
      _ ≤ (2 : ℝ) ^ J *
            (Real.log ((J : ℝ) * Real.log 2) /
              ((J : ℝ) * Real.log 2)) :=
        mul_le_mul_of_nonneg_left (hfrac1.trans hfrac2) hpow
      _ = (2 : ℝ) ^ J * Real.log ((J : ℝ) * Real.log 2) /
              ((J : ℝ) * Real.log 2) := by ring
  calc
    dyadicRectangleBenchmark J ≤
        (2 : ℝ) ^ J * (2 * Real.log (J : ℝ)) / J := hbench
    _ = 4 * ((2 : ℝ) ^ J *
        ((1 / 2 : ℝ) * Real.log (J : ℝ)) / J) := by ring
    _ ≤ 4 * scale (2 ^ J) := by gcongr

/-- Explicit eventual `S₁` estimate at dyadic arguments. -/
theorem eventually_rectangleTerm_le_scale :
    ∀ᶠ J : ℕ in atTop, rectangleTerm J ≤ 8 * scale (2 ^ J) := by
  filter_upwards [eventually_dyadicRectangleBenchmark_le_scale] with J hJ
  calc
    rectangleTerm J ≤ 2 * dyadicRectangleBenchmark J :=
      rectangleTerm_le_benchmark J
    _ ≤ 2 * (4 * scale (2 ^ J)) := by gcongr
    _ = 8 * scale (2 ^ J) := by ring

end RectangleTerm

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/DyadicTransport.lean` -/

section
/-!
# Dyadic transport for Erdős Problem 888

This file packages the elementary rounding step which lets later estimates be
proved only when the ambient parameter is a power of two.  We deliberately
round *up*: `dyadicCeil n` is `2 ^ (Nat.log 2 n + 1)`.  At powers of two this
is the following power rather than the same power, but in exchange its two
basic inequalities have particularly short proofs and it always lies in
`[n, 2n]` when `n` is positive.
-/

open Filter
/-- An exponent whose corresponding power of two is strictly above `n`. -/
def dyadicCeilExponent (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- A power of two in `(n, 2n]` for positive `n`. -/
def dyadicCeil (n : ℕ) : ℕ := 2 ^ dyadicCeilExponent n

/-- Our chosen dyadic ceiling lies (strictly) above its input. -/
theorem lt_dyadicCeil (n : ℕ) : n < dyadicCeil n := by
  simpa [dyadicCeil, dyadicCeilExponent, Nat.succ_eq_add_one] using
    (Nat.lt_pow_succ_log_self (by norm_num : 1 < (2 : ℕ)) n)

/-- Weak form of `lt_dyadicCeil`, convenient for monotonicity arguments. -/
theorem le_dyadicCeil (n : ℕ) : n ≤ dyadicCeil n :=
  (lt_dyadicCeil n).le

/-- For positive input the chosen power of two is at most twice the input. -/
theorem dyadicCeil_le_two_mul {n : ℕ} (hn : n ≠ 0) :
    dyadicCeil n ≤ 2 * n := by
  calc
    dyadicCeil n = 2 ^ Nat.log 2 n * 2 := by
      simp [dyadicCeil, dyadicCeilExponent, pow_succ]
    _ ≤ n * 2 := Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 hn)
    _ = 2 * n := Nat.mul_comm _ _

/-- The dyadic ceiling exponent tends to infinity. -/
theorem dyadicCeilExponent_tendsto_atTop :
    Tendsto dyadicCeilExponent atTop atTop := by
  refine tendsto_atTop.2 fun j ↦ ?_
  filter_upwards [eventually_ge_atTop (2 ^ j)] with n hn
  exact (Nat.le_log_of_pow_le (by norm_num : 1 < (2 : ℕ)) hn).trans
    (Nat.le_add_right _ _)

/-! ## Stability of the comparison scale on a factor-two interval -/

/-- A pointwise analytic comparison used in the eventual dyadic estimate.

The last hypothesis is automatic for all sufficiently large `n`; keeping it
explicit makes the algebraic content of the lemma reusable. -/
theorem scale_le_four_mul_scale_of_mem_doubling_interval {n m : ℕ}
    (hn : 2 ≤ n) (hnm : n ≤ m) (hmn : m ≤ 2 * n)
    (hloglog : Real.log 2 ≤ Real.log (Real.log n)) :
    scale m ≤ 4 * scale n := by
  have hnRpos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hn)
  have hmRpos : (0 : ℝ) < m := hnRpos.trans_le (by exact_mod_cast hnm)
  have hnlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hnloglog : 0 < Real.log (Real.log n) := hlog2.trans_le hloglog
  have hlogn_le_logm : Real.log (n : ℝ) ≤ Real.log (m : ℝ) :=
    Real.log_le_log hnRpos (by exact_mod_cast hnm)
  have hlogm_pos : 0 < Real.log (m : ℝ) := hnlog.trans_le hlogn_le_logm
  have hm_le_n_sq : m ≤ n ^ 2 := by
    calc
      m ≤ 2 * n := hmn
      _ = n * 2 := Nat.mul_comm _ _
      _ ≤ n * n := Nat.mul_le_mul_left n hn
      _ = n ^ 2 := by ring
  have hlogm_le_two_log_n : Real.log (m : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    calc
      Real.log (m : ℝ) ≤ Real.log ((n : ℝ) ^ 2) :=
        Real.log_le_log hmRpos (by exact_mod_cast hm_le_n_sq)
      _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
  have hloglogm_le_two_loglogn :
      Real.log (Real.log m) ≤ 2 * Real.log (Real.log n) := by
    calc
      Real.log (Real.log m) ≤ Real.log (2 * Real.log n) :=
        Real.log_le_log hlogm_pos hlogm_le_two_log_n
      _ = Real.log 2 + Real.log (Real.log n) := by
        rw [Real.log_mul (by norm_num) hnlog.ne']
      _ ≤ 2 * Real.log (Real.log n) := by linarith
  have hloglogm_nonneg : 0 ≤ Real.log (Real.log m) := by
    have hllmono : Real.log (Real.log n) ≤ Real.log (Real.log m) :=
      Real.log_le_log hnlog hlogn_le_logm
    exact hnloglog.le.trans hllmono
  have hnum_nonneg : 0 ≤ (m : ℝ) * Real.log (Real.log m) :=
    mul_nonneg (Nat.cast_nonneg _) hloglogm_nonneg
  have hfirst :
      (m : ℝ) * Real.log (Real.log m) / Real.log m ≤
        (m : ℝ) * Real.log (Real.log m) / Real.log n :=
    div_le_div_of_nonneg_left hnum_nonneg hnlog hlogn_le_logm
  have hcast_m : (m : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hmn
  have hnum_le :
      (m : ℝ) * Real.log (Real.log m) ≤
        (2 * (n : ℝ)) * (2 * Real.log (Real.log n)) :=
    mul_le_mul hcast_m hloglogm_le_two_loglogn hloglogm_nonneg
      (by positivity)
  calc
    scale m ≤ (m : ℝ) * Real.log (Real.log m) / Real.log n := hfirst
    _ ≤ (2 * (n : ℝ)) * (2 * Real.log (Real.log n)) / Real.log n :=
      div_le_div_of_nonneg_right hnum_le hnlog.le
    _ = 4 * scale n := by
      unfold scale
      ring

/-- Uniformly for `n ≤ m ≤ 2n`, the scale at `m` is eventually at most
four times the scale at `n`. -/
theorem eventually_scale_le_four_mul_scale_on_doubling_interval :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → m ≤ 2 * n →
      scale m ≤ 4 * scale n := by
  have hloglog : ∀ᶠ n : ℕ in atTop,
      Real.log (2 : ℝ) ≤ Real.log (Real.log n) :=
    (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop (2 : ℕ), hloglog] with n hn hll
  intro m hnm hmn
  exact scale_le_four_mul_scale_of_mem_doubling_interval hn hnm hmn hll

/-- The scale evaluated at the next dyadic point is eventually within a
factor four of the original scale. -/
theorem eventually_scale_dyadicCeil_le :
    ∀ᶠ n : ℕ in atTop, scale (dyadicCeil n) ≤ 4 * scale n := by
  filter_upwards [eventually_scale_le_four_mul_scale_on_doubling_interval,
    eventually_ge_atTop (1 : ℕ)] with n hscale hn
  exact hscale _ (le_dyadicCeil n) (dyadicCeil_le_two_mul (by omega))

/-! ## Transporting bounds from powers of two -/

/-- A monotone real-valued counting function which satisfies an eventual
dyadic upper bound satisfies the corresponding bound at every sufficiently
large integer. -/
theorem eventually_le_of_monotone_dyadic_bound {f : ℕ → ℝ} {C : ℝ}
    (hf : Monotone f) (hC : 0 ≤ C)
    (hdyadic : ∀ᶠ j : ℕ in atTop, f (2 ^ j) ≤ C * scale (2 ^ j)) :
    ∀ᶠ n : ℕ in atTop, f n ≤ (4 * C) * scale n := by
  have hpulled : ∀ᶠ n : ℕ in atTop,
      f (2 ^ dyadicCeilExponent n) ≤
        C * scale (2 ^ dyadicCeilExponent n) :=
    dyadicCeilExponent_tendsto_atTop.eventually hdyadic
  filter_upwards [hpulled, eventually_scale_dyadicCeil_le] with n hbound hscale
  calc
    f n ≤ f (dyadicCeil n) := hf (le_dyadicCeil n)
    _ ≤ C * scale (dyadicCeil n) := by simpa [dyadicCeil] using hbound
    _ ≤ C * (4 * scale n) := mul_le_mul_of_nonneg_left hscale hC
    _ = (4 * C) * scale n := by ring

/-- Big-O form of `eventually_le_of_monotone_dyadic_bound`. -/
theorem isBigO_of_monotone_dyadic_bound {f : ℕ → ℝ} {C : ℝ}
    (hf : Monotone f) (hC : 0 < C)
    (hf_nonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ f n)
    (hdyadic : ∀ᶠ j : ℕ in atTop, f (2 ^ j) ≤ C * scale (2 ^ j)) :
    f =O[atTop] scale := by
  apply isBigO_of_eventually_nonneg_le (C := 4 * C) (mul_pos (by norm_num) hC)
    hf_nonneg (eventually_scale_pos.mono fun _ h ↦ h.le)
  exact eventually_le_of_monotone_dyadic_bound hf hC.le hdyadic

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/RectangleBridge.lean` -/

section
/-!
# The dyadic rectangle-sum bridge for Erdős problem 888

This file connects the `T^(3/4) M N` term supplied by coloured Kővári--
Sós--Turán to the harmonic convolution estimated in `RectangleTerm`.

At ambient scale `n = 2^J`, write `i ≤ j` for the endpoint-prime scales
and put `k = J - i - j`.  The trivial core bound and the two prime-counting
bounds leave the weight

`2^J q^k / ((i+1)(j+1))`,  where `q = 2^(-1/4)`.

The definition `dyadicRectangleMajorant` below uses `(i,k)` as its finite
coordinates; its associated right index is `j = J-i-k`.  Thus the range
`k < J-2i+1` says exactly `i ≤ j` and `i+j ≤ J`.  This slack-coordinate
form makes the final summation transparent: the elementary inequality

`(J-i+1)/(J-i-k+1) ≤ k+1`

reduces the inner sum to a fixed convergent weighted geometric series.
-/

open Filter Asymptotics
namespace RectangleBridge

noncomputable section

/-- The geometric loss for one unit of unused dyadic exponent.  Algebraically
this is `2^(-1/4)`, expressed through the radical already used by the KST
bound. -/
def quarterDecay : ℝ := threeQuarterRoot 2 / 2

lemma threeQuarterRoot_nonneg (x : ℝ) : 0 ≤ threeQuarterRoot x := by
  exact Real.sqrt_nonneg _

lemma threeQuarterRoot_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    threeQuarterRoot x ≤ threeQuarterRoot y := by
  unfold threeQuarterRoot
  apply Real.sqrt_le_sqrt
  exact mul_le_mul hxy (Real.sqrt_le_sqrt hxy) (Real.sqrt_nonneg x)
    (hx.trans hxy)

lemma threeQuarterRoot_mul {x y : ℝ} (hx : 0 ≤ x) (_hy : 0 ≤ y) :
    threeQuarterRoot (x * y) = threeQuarterRoot x * threeQuarterRoot y := by
  unfold threeQuarterRoot
  rw [Real.sqrt_mul hx, show x * y * (Real.sqrt x * Real.sqrt y) =
      (x * Real.sqrt x) * (y * Real.sqrt y) by ring]
  rw [Real.sqrt_mul (mul_nonneg hx (Real.sqrt_nonneg x))]

lemma threeQuarterRoot_pow (x : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    threeQuarterRoot (x ^ m) = threeQuarterRoot x ^ m := by
  induction m with
  | zero => simp [threeQuarterRoot]
  | succ m ih =>
      rw [pow_succ, pow_succ, threeQuarterRoot_mul (pow_nonneg hx m) hx, ih]

lemma quarterDecay_nonneg : 0 ≤ quarterDecay := by
  exact div_nonneg (threeQuarterRoot_nonneg 2) (by norm_num)

/-- A deliberately rational numerical upper bound on `2^(-1/4)`. -/
lemma quarterDecay_le_six_sevenths : quarterDecay ≤ (6 / 7 : ℝ) := by
  unfold quarterDecay threeQuarterRoot
  have hs2 : Real.sqrt (2 : ℝ) ≤ 10 / 7 := by
    apply (Real.sqrt_le_iff).2
    constructor <;> norm_num
  have hprod : (2 : ℝ) * Real.sqrt 2 ≤ 20 / 7 := by linarith
  have hs6 : Real.sqrt ((2 : ℝ) * Real.sqrt 2) ≤ 12 / 7 := by
    apply (Real.sqrt_le_iff).2
    constructor
    · norm_num
    · nlinarith
  linarith

/-- A finite weighted geometric sum, with a constant independent of the
truncation point. -/
lemma sum_range_succ_mul_quarterDecay_le (m : ℕ) :
    (∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) * quarterDecay ^ k) ≤ 49 := by
  let q : ℝ := (6 / 7 : ℝ)
  have hq0 : 0 ≤ q := by norm_num [q]
  have hq1 : ‖q‖ < 1 := by norm_num [q, abs_of_nonneg hq0]
  calc
    (∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) * quarterDecay ^ k) ≤
        ∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) * q ^ k := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ quarterDecay_nonneg quarterDecay_le_six_sevenths k)
        (by positivity)
    _ ≤ ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * q ^ k := by
      apply Summable.sum_le_tsum (s := Finset.range m)
      · intro k hk
        positivity
      · simpa only [Nat.cast_add, Nat.cast_one, Nat.choose_one_right] using
          (summable_choose_mul_geometric_of_norm_lt_one (R := ℝ) 1 hq1)
    _ = 49 := by
      rw [show (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * q ^ k) =
          (fun k : ℕ ↦ (((k + 1).choose 1 : ℕ) : ℝ) * q ^ k) by
        funext k
        simp]
      rw [tsum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 hq1]
      norm_num [q]

/-- The right-hand dyadic index represented by a slack coordinate. -/
def rightIndex (J i k : ℕ) : ℕ := J - i - k

lemma rightIndex_constraints {J i k : ℕ} (hk : k < J + 1 - 2 * i) :
    i ≤ rightIndex J i k ∧ i + rightIndex J i k ≤ J := by
  unfold rightIndex
  constructor <;> omega

/-- The explicit finite `S₁` majorant at ambient size `2^J`.

The inner coordinate `k` is the slack `J-i-j`; consequently its range is
equivalent to `i ≤ j` and `i+j ≤ J`. -/
def dyadicRectangleMajorant (J : ℕ) : ℝ :=
  (2 : ℝ) ^ J *
    ∑ i ∈ Finset.range (J + 1),
      ∑ k ∈ Finset.range (J + 1 - 2 * i),
        quarterDecay ^ k * ((i + 1 : ℕ) : ℝ)⁻¹ *
          ((rightIndex J i k + 1 : ℕ) : ℝ)⁻¹

private lemma slack_denominator_le {J i k : ℕ}
    (hk : k < J + 1 - 2 * i) :
    (((rightIndex J i k + 1 : ℕ) : ℝ)⁻¹) ≤
      ((k + 1 : ℕ) : ℝ) * (((J - i + 1 : ℕ) : ℝ)⁻¹) := by
  have hjpos : (0 : ℝ) < (rightIndex J i k + 1 : ℕ) := by positivity
  have hKpos : (0 : ℝ) < (J - i + 1 : ℕ) := by positivity
  rw [← one_div, ← div_eq_mul_inv]
  apply (le_div_iff₀ hKpos).2
  rw [one_div]
  rw [inv_mul_eq_div]
  apply (div_le_iff₀ hjpos).2
  unfold rightIndex
  have heq : J - i + 1 = (J - i - k + 1) + k := by omega
  rw [heq]
  push_cast
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hr1 : (1 : ℝ) ≤ ((J - i - k + 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.succ_le_succ (Nat.zero_le (J - i - k)))
  nlinarith

/-- Pointwise comparison of the complete finite dyadic rectangle sum with
the harmonic convolution.  The constant `49` is the value of
`∑ (k+1)(6/7)^k`. -/
theorem dyadicRectangleMajorant_le_rectangleTerm (J : ℕ) :
    dyadicRectangleMajorant J ≤
      49 * RectangleTerm.rectangleTerm J := by
  unfold dyadicRectangleMajorant RectangleTerm.rectangleTerm
  have hpow : 0 ≤ (2 : ℝ) ^ J := by positivity
  have hsum :
      (∑ i ∈ Finset.range (J + 1),
          ∑ k ∈ Finset.range (J + 1 - 2 * i),
            quarterDecay ^ k * ((i + 1 : ℕ) : ℝ)⁻¹ *
              ((rightIndex J i k + 1 : ℕ) : ℝ)⁻¹) ≤
        49 * DyadicSums.harmonicConvolution J := by
    calc
      (∑ i ∈ Finset.range (J + 1),
          ∑ k ∈ Finset.range (J + 1 - 2 * i),
            quarterDecay ^ k * ((i + 1 : ℕ) : ℝ)⁻¹ *
              ((rightIndex J i k + 1 : ℕ) : ℝ)⁻¹) ≤
        ∑ i ∈ Finset.range (J + 1),
          49 * (((i + 1 : ℕ) : ℝ)⁻¹ *
            ((J - i + 1 : ℕ) : ℝ)⁻¹) := by
        apply Finset.sum_le_sum
        intro i hi
        calc
          (∑ k ∈ Finset.range (J + 1 - 2 * i),
              quarterDecay ^ k * ((i + 1 : ℕ) : ℝ)⁻¹ *
                ((rightIndex J i k + 1 : ℕ) : ℝ)⁻¹) ≤
              ∑ k ∈ Finset.range (J + 1 - 2 * i),
                (((k + 1 : ℕ) : ℝ) * quarterDecay ^ k) *
                  (((i + 1 : ℕ) : ℝ)⁻¹ *
                    ((J - i + 1 : ℕ) : ℝ)⁻¹) := by
            apply Finset.sum_le_sum
            intro k hk
            have hden := slack_denominator_le
              (J := J) (i := i) (k := k) (Finset.mem_range.1 hk)
            have hq : 0 ≤ quarterDecay ^ k := pow_nonneg quarterDecay_nonneg k
            have hi0 : 0 ≤ (((i + 1 : ℕ) : ℝ)⁻¹) := by positivity
            calc
              quarterDecay ^ k * ((i + 1 : ℕ) : ℝ)⁻¹ *
                    ((rightIndex J i k + 1 : ℕ) : ℝ)⁻¹ ≤
                  quarterDecay ^ k * ((i + 1 : ℕ) : ℝ)⁻¹ *
                    (((k + 1 : ℕ) : ℝ) *
                      ((J - i + 1 : ℕ) : ℝ)⁻¹) :=
                mul_le_mul_of_nonneg_left hden (mul_nonneg hq hi0)
              _ = (((k + 1 : ℕ) : ℝ) * quarterDecay ^ k) *
                    (((i + 1 : ℕ) : ℝ)⁻¹ *
                      ((J - i + 1 : ℕ) : ℝ)⁻¹) := by ring
          _ = (∑ k ∈ Finset.range (J + 1 - 2 * i),
                ((k + 1 : ℕ) : ℝ) * quarterDecay ^ k) *
                (((i + 1 : ℕ) : ℝ)⁻¹ *
                  ((J - i + 1 : ℕ) : ℝ)⁻¹) := by rw [Finset.sum_mul]
          _ ≤ 49 * (((i + 1 : ℕ) : ℝ)⁻¹ *
                ((J - i + 1 : ℕ) : ℝ)⁻¹) := by
            apply mul_le_mul_of_nonneg_right
              (sum_range_succ_mul_quarterDecay_le _) (by positivity)
      _ = 49 * DyadicSums.harmonicConvolution J := by
        unfold DyadicSums.harmonicConvolution
        rw [Finset.mul_sum]
  calc
    (2 : ℝ) ^ J *
        (∑ i ∈ Finset.range (J + 1),
          ∑ k ∈ Finset.range (J + 1 - 2 * i),
            quarterDecay ^ k * ((i + 1 : ℕ) : ℝ)⁻¹ *
              ((rightIndex J i k + 1 : ℕ) : ℝ)⁻¹) ≤
        (2 : ℝ) ^ J * (49 * DyadicSums.harmonicConvolution J) :=
      mul_le_mul_of_nonneg_left hsum hpow
    _ = 49 * ((2 : ℝ) ^ J * DyadicSums.harmonicConvolution J) := by ring

/-! ## Arithmetic input for the finite majorant -/

lemma dyadicPrimeBlock_eq_dyadicPrimes (i : ℕ) :
    dyadicPrimeBlock i = dyadicPrimes (2 ^ i) := by
  ext p
  simp only [mem_dyadicPrimeBlock, mem_dyadicPrimes]
  rw [pow_succ]
  simp only [Nat.mul_comm]

/-- The regularized logarithm on `2^i` is bounded below by a fixed multiple
of `i+1`, uniformly down to `i=0`. -/
lemma half_nat_succ_le_lambda_two_pow (i : ℕ) :
    (((i + 1 : ℕ) : ℝ) / 2) ≤ lambda ((2 ^ i : ℕ) : ℝ) := by
  rw [lambda_eq_one_add_log (by positivity : (((2 ^ i : ℕ) : ℝ) ≠ 0)),
    Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    nlinarith [Real.log_two_gt_d9]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg i)]

/-- A single positive constant controls every exponent-indexed prime block
in the form used by the dyadic summation. -/
theorem exists_forall_dyadicPrimeBlock_card_le :
    ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ,
      ((dyadicPrimeBlock i).card : ℝ) ≤
        2 * C * (2 : ℝ) ^ i * (((i + 1 : ℕ) : ℝ)⁻¹) := by
  obtain ⟨C, hC, hprime⟩ := exists_forall_dyadicPrimeCount_le_scale
  refine ⟨C, hC, fun i ↦ ?_⟩
  have hlam : 0 < lambda (((2 : ℕ) ^ i : ℕ) : ℝ) :=
    lambda_pos (by
      exact_mod_cast (one_le_pow₀ (by norm_num : 1 ≤ (2 : ℕ))))
  have hhalf := half_nat_succ_le_lambda_two_pow i
  have hraw : ((dyadicPrimeBlock i).card : ℝ) ≤
      C * ((((2 : ℕ) ^ i : ℕ) : ℝ) /
        lambda (((2 : ℕ) ^ i : ℕ) : ℝ)) := by
    rw [dyadicPrimeBlock_eq_dyadicPrimes]
    exact hprime (2 ^ i)
  calc
    ((dyadicPrimeBlock i).card : ℝ) ≤
        C * ((((2 : ℕ) ^ i : ℕ) : ℝ) /
          lambda (((2 : ℕ) ^ i : ℕ) : ℝ)) := hraw
    _ ≤ C * ((((2 : ℕ) ^ i : ℕ) : ℝ) /
          (((i + 1 : ℕ) : ℝ) / 2)) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hhalf
    _ = 2 * C * (2 : ℝ) ^ i * (((i + 1 : ℕ) : ℝ)⁻¹) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      field_simp

/-- The trivial core-count estimate `T ≤ n/(2^i 2^j)`, including the
integer rounding in the definition of `blockCoreCandidates`. -/
theorem blockCoreCandidates_card_le_div (n i j : ℕ) :
    (blockCoreCandidates n i j).card ≤ n / (2 ^ i * 2 ^ j) := by
  have hsubset : blockCoreCandidates n i j ⊆
      Finset.Icc 1 (n / (2 ^ i * 2 ^ j)) := by
    intro c hc
    have hc' := mem_blockCoreCandidates.mp hc
    apply Finset.mem_Icc.mpr
    refine ⟨hc'.1, (Nat.le_div_iff_mul_le (by positivity)).2 ?_⟩
    simpa [Nat.mul_assoc] using hc'.2.2.2.2.1
  calc
    (blockCoreCandidates n i j).card ≤
        (Finset.Icc 1 (n / (2 ^ i * 2 ^ j))).card :=
      Finset.card_le_card hsubset
    _ ≤ n / (2 ^ i * 2 ^ j) := by simp

private lemma cast_two_pow_div_eq (J i j : ℕ) (hij : i + j ≤ J) :
    (((2 : ℕ) ^ J : ℕ) : ℝ) /
        ((((2 : ℕ) ^ i : ℕ) : ℝ) * (((2 : ℕ) ^ j : ℕ) : ℝ)) =
      (2 : ℝ) ^ (J - i - j) := by
  push_cast
  have he : J = i + j + (J - i - j) := by omega
  have hpow : (2 : ℝ) ^ J =
      ((2 : ℝ) ^ i * (2 : ℝ) ^ j) * (2 : ℝ) ^ (J - i - j) := by
    calc
      (2 : ℝ) ^ J = (2 : ℝ) ^ (i + j + (J - i - j)) :=
        congrArg (fun m : ℕ ↦ (2 : ℝ) ^ m) he
      _ = ((2 : ℝ) ^ i * (2 : ℝ) ^ j) *
          (2 : ℝ) ^ (J - i - j) := by rw [pow_add, pow_add]
  field_simp
  exact hpow

private lemma threeQuarterRoot_two_pow_mul (J i j : ℕ)
    (hij : i + j ≤ J) :
    threeQuarterRoot ((2 : ℝ) ^ (J - i - j)) * (2 : ℝ) ^ i * (2 : ℝ) ^ j =
      (2 : ℝ) ^ J * quarterDecay ^ (J - i - j) := by
  let s := J - i - j
  have hs : i + j + s = J := by dsimp [s]; omega
  have hq : quarterDecay * 2 = threeQuarterRoot 2 := by
    unfold quarterDecay
    ring
  calc
    threeQuarterRoot ((2 : ℝ) ^ s) * (2 : ℝ) ^ i * (2 : ℝ) ^ j =
        threeQuarterRoot 2 ^ s * (2 : ℝ) ^ i * (2 : ℝ) ^ j := by
      rw [threeQuarterRoot_pow 2 (by norm_num) s]
    _ = (quarterDecay ^ s * (2 : ℝ) ^ s) *
          (2 : ℝ) ^ i * (2 : ℝ) ^ j := by rw [← mul_pow, hq]
    _ = (2 : ℝ) ^ (i + j + s) * quarterDecay ^ s := by
      rw [pow_add, pow_add]
      ring
    _ = (2 : ℝ) ^ J * quarterDecay ^ (J - i - j) := by rw [hs]

/-- One coloured-KST rectangle block is controlled by the corresponding
summand of the explicit dyadic majorant. -/
theorem rectangleBlock_le_majorant {C T M N : ℝ} {J i j : ℕ}
    (hC : 0 ≤ C) (hij : i + j ≤ J)
    (hT : T ≤ (((2 : ℕ) ^ J : ℕ) : ℝ) /
      ((((2 : ℕ) ^ i : ℕ) : ℝ) * (((2 : ℕ) ^ j : ℕ) : ℝ)))
    (hT0 : 0 ≤ T)
    (hM : M ≤ 2 * C * (2 : ℝ) ^ i * (((i + 1 : ℕ) : ℝ)⁻¹))
    (hM0 : 0 ≤ M)
    (hN : N ≤ 2 * C * (2 : ℝ) ^ j * (((j + 1 : ℕ) : ℝ)⁻¹))
    (hN0 : 0 ≤ N) :
    2 * threeQuarterRoot T * M * N ≤
      8 * C ^ 2 * (2 : ℝ) ^ J * quarterDecay ^ (J - i - j) *
        (((i + 1 : ℕ) : ℝ)⁻¹) * (((j + 1 : ℕ) : ℝ)⁻¹) := by
  have hratio0 : 0 ≤ (((2 : ℕ) ^ J : ℕ) : ℝ) /
      ((((2 : ℕ) ^ i : ℕ) : ℝ) * (((2 : ℕ) ^ j : ℕ) : ℝ)) := by positivity
  have htq : threeQuarterRoot T ≤
      threeQuarterRoot ((2 : ℝ) ^ (J - i - j)) := by
    rw [← cast_two_pow_div_eq J i j hij]
    exact threeQuarterRoot_mono hT0 hT
  have hMi0 : 0 ≤ 2 * C * (2 : ℝ) ^ i * (((i + 1 : ℕ) : ℝ)⁻¹) := by
    positivity
  have hNj0 : 0 ≤ 2 * C * (2 : ℝ) ^ j * (((j + 1 : ℕ) : ℝ)⁻¹) := by
    positivity
  calc
    2 * threeQuarterRoot T * M * N ≤
        2 * threeQuarterRoot ((2 : ℝ) ^ (J - i - j)) * M * N := by
      apply mul_le_mul_of_nonneg_right _ hN0
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left htq (by norm_num)) hM0
    _ ≤ 2 * threeQuarterRoot ((2 : ℝ) ^ (J - i - j)) *
          (2 * C * (2 : ℝ) ^ i * (((i + 1 : ℕ) : ℝ)⁻¹)) * N := by
      apply mul_le_mul_of_nonneg_right _ hN0
      apply mul_le_mul_of_nonneg_left hM
      exact mul_nonneg (by norm_num) (threeQuarterRoot_nonneg _)
    _ ≤
        2 * threeQuarterRoot ((2 : ℝ) ^ (J - i - j)) *
          (2 * C * (2 : ℝ) ^ i * (((i + 1 : ℕ) : ℝ)⁻¹)) *
          (2 * C * (2 : ℝ) ^ j * (((j + 1 : ℕ) : ℝ)⁻¹)) := by
      apply mul_le_mul_of_nonneg_left hN
      exact mul_nonneg
        (mul_nonneg (by norm_num) (threeQuarterRoot_nonneg _)) hMi0
    _ = 8 * C ^ 2 *
          (threeQuarterRoot ((2 : ℝ) ^ (J - i - j)) *
            (2 : ℝ) ^ i * (2 : ℝ) ^ j) *
          (((i + 1 : ℕ) : ℝ)⁻¹) * (((j + 1 : ℕ) : ℝ)⁻¹) := by ring
    _ = 8 * C ^ 2 * (2 : ℝ) ^ J * quarterDecay ^ (J - i - j) *
          (((i + 1 : ℕ) : ℝ)⁻¹) * (((j + 1 : ℕ) : ℝ)⁻¹) := by
      rw [threeQuarterRoot_two_pow_mul J i j hij]
      ring

/-- The actual candidate-core rectangle contribution, written in the same
slack coordinates as `dyadicRectangleMajorant`. -/
def dyadicCandidateRectangleSum (J : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (J + 1),
    ∑ k ∈ Finset.range (J + 1 - 2 * i),
      2 * threeQuarterRoot
          ((blockCoreCandidates (2 ^ J) i (rightIndex J i k)).card : ℝ) *
        ((dyadicPrimeBlock i).card : ℝ) *
          ((dyadicPrimeBlock (rightIndex J i k)).card : ℝ)

/-- Unconditional pointwise estimate for the actual arithmetic block sum.
All analytic constants have been discharged using the global prime-block
bound; the result has no local estimation hypotheses. -/
theorem exists_forall_dyadicCandidateRectangleSum_le_rectangleTerm :
    ∃ K : ℝ, 0 < K ∧ ∀ J : ℕ,
      dyadicCandidateRectangleSum J ≤ K * RectangleTerm.rectangleTerm J := by
  obtain ⟨C, hC, hprime⟩ := exists_forall_dyadicPrimeBlock_card_le
  refine ⟨8 * C ^ 2 * 49, by positivity, fun J ↦ ?_⟩
  have hsum : dyadicCandidateRectangleSum J ≤
      8 * C ^ 2 * dyadicRectangleMajorant J := by
    unfold dyadicCandidateRectangleSum dyadicRectangleMajorant
    have hpoint :
        (∑ i ∈ Finset.range (J + 1),
          ∑ k ∈ Finset.range (J + 1 - 2 * i),
            2 * threeQuarterRoot
                ((blockCoreCandidates (2 ^ J) i (rightIndex J i k)).card : ℝ) *
              ((dyadicPrimeBlock i).card : ℝ) *
                ((dyadicPrimeBlock (rightIndex J i k)).card : ℝ)) ≤
          ∑ i ∈ Finset.range (J + 1),
            ∑ k ∈ Finset.range (J + 1 - 2 * i),
              8 * C ^ 2 * (2 : ℝ) ^ J * quarterDecay ^ k *
                (((i + 1 : ℕ) : ℝ)⁻¹) *
                  (((rightIndex J i k + 1 : ℕ) : ℝ)⁻¹) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have hidx := rightIndex_constraints (J := J) (i := i) (k := k) hk'
      have hcardNat := blockCoreCandidates_card_le_div
        (2 ^ J) i (rightIndex J i k)
      have hT : ((blockCoreCandidates (2 ^ J) i
          (rightIndex J i k)).card : ℝ) ≤
          (((2 : ℕ) ^ J : ℕ) : ℝ) /
            ((((2 : ℕ) ^ i : ℕ) : ℝ) *
              (((2 : ℕ) ^ (rightIndex J i k) : ℕ) : ℝ)) := by
        calc
          ((blockCoreCandidates (2 ^ J) i
              (rightIndex J i k)).card : ℝ) ≤
              ((2 ^ J / (2 ^ i * 2 ^ rightIndex J i k) : ℕ) : ℝ) := by
            exact_mod_cast hcardNat
          _ ≤ (((2 : ℕ) ^ J : ℕ) : ℝ) /
              ((2 ^ i * 2 ^ rightIndex J i k : ℕ) : ℝ) := Nat.cast_div_le
          _ = (((2 : ℕ) ^ J : ℕ) : ℝ) /
              ((((2 : ℕ) ^ i : ℕ) : ℝ) *
                (((2 : ℕ) ^ (rightIndex J i k) : ℕ) : ℝ)) := by push_cast; rfl
      have hb := rectangleBlock_le_majorant (C := C)
        (T := ((blockCoreCandidates (2 ^ J) i
          (rightIndex J i k)).card : ℝ))
        (M := ((dyadicPrimeBlock i).card : ℝ))
        (N := ((dyadicPrimeBlock (rightIndex J i k)).card : ℝ))
        hC.le hidx.2 hT (Nat.cast_nonneg _) (hprime i) (Nat.cast_nonneg _)
        (hprime (rightIndex J i k)) (Nat.cast_nonneg _)
      have hslack : J - i - rightIndex J i k = k := by
        unfold rightIndex
        omega
      simpa [hslack] using hb
    calc
      (∑ i ∈ Finset.range (J + 1),
          ∑ k ∈ Finset.range (J + 1 - 2 * i),
            2 * threeQuarterRoot
                ((blockCoreCandidates (2 ^ J) i (rightIndex J i k)).card : ℝ) *
              ((dyadicPrimeBlock i).card : ℝ) *
                ((dyadicPrimeBlock (rightIndex J i k)).card : ℝ)) ≤
          ∑ i ∈ Finset.range (J + 1),
            ∑ k ∈ Finset.range (J + 1 - 2 * i),
              8 * C ^ 2 * (2 : ℝ) ^ J * quarterDecay ^ k *
                (((i + 1 : ℕ) : ℝ)⁻¹) *
                  (((rightIndex J i k + 1 : ℕ) : ℝ)⁻¹) := hpoint
      _ = 8 * C ^ 2 * ((2 : ℝ) ^ J *
          ∑ i ∈ Finset.range (J + 1),
            ∑ k ∈ Finset.range (J + 1 - 2 * i),
              quarterDecay ^ k * (((i + 1 : ℕ) : ℝ)⁻¹) *
                (((rightIndex J i k + 1 : ℕ) : ℝ)⁻¹)) := by
        calc
          (∑ i ∈ Finset.range (J + 1),
              ∑ k ∈ Finset.range (J + 1 - 2 * i),
                8 * C ^ 2 * (2 : ℝ) ^ J * quarterDecay ^ k *
                  (((i + 1 : ℕ) : ℝ)⁻¹) *
                    (((rightIndex J i k + 1 : ℕ) : ℝ)⁻¹)) =
              ∑ i ∈ Finset.range (J + 1),
                ∑ k ∈ Finset.range (J + 1 - 2 * i),
                  (8 * C ^ 2 * (2 : ℝ) ^ J) *
                    (quarterDecay ^ k * (((i + 1 : ℕ) : ℝ)⁻¹) *
                      (((rightIndex J i k + 1 : ℕ) : ℝ)⁻¹)) := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro k hk
            ring
          _ = (8 * C ^ 2 * (2 : ℝ) ^ J) *
              (∑ i ∈ Finset.range (J + 1),
                ∑ k ∈ Finset.range (J + 1 - 2 * i),
                  quarterDecay ^ k * (((i + 1 : ℕ) : ℝ)⁻¹) *
                    (((rightIndex J i k + 1 : ℕ) : ℝ)⁻¹)) := by
            simp_rw [Finset.mul_sum]
          _ = _ := by ring
  calc
    dyadicCandidateRectangleSum J ≤
        8 * C ^ 2 * dyadicRectangleMajorant J := hsum
    _ ≤ 8 * C ^ 2 * (49 * RectangleTerm.rectangleTerm J) := by
      exact mul_le_mul_of_nonneg_left
        (dyadicRectangleMajorant_le_rectangleTerm J) (by positivity)
    _ = (8 * C ^ 2 * 49) * RectangleTerm.rectangleTerm J := by ring

/-! ## Identification with the universal block term -/

/-- Canonical triangular pairs whose product scale does not exceed `2^J`. -/
def activeTriangularIndices (J : ℕ) : Finset (ℕ × ℕ) :=
  (triangularBlockIndices (2 ^ J)).filter fun ij ↦ ij.1 + ij.2 ≤ J

/-- The same finite index set in `(left index, slack)` coordinates. -/
def rectangleSlackIndices (J : ℕ) : Finset (Σ _i : ℕ, ℕ) :=
  (Finset.range (J + 1)).sigma fun i ↦ Finset.range (J + 1 - 2 * i)

private lemma candidate_indices_sum_le {J i j : ℕ}
    (hne : (blockCoreCandidates (2 ^ J) i j).Nonempty) : i + j ≤ J := by
  obtain ⟨c, hc⟩ := hne
  have hs := mem_blockCoreCandidates.mp hc
  have hpow : 2 ^ (i + j) ≤ 2 ^ J := by
    rw [pow_add]
    calc
      2 ^ i * 2 ^ j = 1 * (2 ^ i * 2 ^ j) := by simp
      _ ≤ c * (2 ^ i * 2 ^ j) := Nat.mul_le_mul_right _ hs.1
      _ = c * 2 ^ i * 2 ^ j := by ring
      _ ≤ 2 ^ J := hs.2.2.2.2.1
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < (2 : ℕ))).mp hpow

private lemma candidate_eq_empty_of_sum_gt {J i j : ℕ} (hij : J < i + j) :
    blockCoreCandidates (2 ^ J) i j = ∅ := by
  apply Finset.not_nonempty_iff_eq_empty.mp
  intro hne
  exact (not_le_of_gt hij) (candidate_indices_sum_le hne)

private lemma sum_triangle_eq_sum_active (J : ℕ) :
    (∑ ij ∈ triangularBlockIndices (2 ^ J),
      2 * threeQuarterRoot
          ((blockCoreCandidates (2 ^ J) ij.1 ij.2).card : ℝ) *
        ((dyadicPrimeBlock ij.1).card : ℝ) *
          ((dyadicPrimeBlock ij.2).card : ℝ)) =
      ∑ ij ∈ activeTriangularIndices J,
        2 * threeQuarterRoot
            ((blockCoreCandidates (2 ^ J) ij.1 ij.2).card : ℝ) *
          ((dyadicPrimeBlock ij.1).card : ℝ) *
            ((dyadicPrimeBlock ij.2).card : ℝ) := by
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro ij hij hnot
  have hsum : J < ij.1 + ij.2 := by
    by_contra h
    apply hnot
    exact Finset.mem_filter.mpr ⟨hij, by omega⟩
  rw [candidate_eq_empty_of_sum_gt hsum]
  simp [threeQuarterRoot]

/-- The finite reindexing `(i,j) ↔ (i,J-i-j)` between the active triangle
and the slack-coordinate sum. -/
private lemma sum_active_eq_sum_slack (J : ℕ) :
    (∑ ij ∈ activeTriangularIndices J,
      2 * threeQuarterRoot
          ((blockCoreCandidates (2 ^ J) ij.1 ij.2).card : ℝ) *
        ((dyadicPrimeBlock ij.1).card : ℝ) *
          ((dyadicPrimeBlock ij.2).card : ℝ)) =
      ∑ z ∈ rectangleSlackIndices J,
        2 * threeQuarterRoot
            ((blockCoreCandidates (2 ^ J) z.1
              (rightIndex J z.1 z.2)).card : ℝ) *
          ((dyadicPrimeBlock z.1).card : ℝ) *
            ((dyadicPrimeBlock (rightIndex J z.1 z.2)).card : ℝ) := by
  classical
  apply Finset.sum_bij'
      (fun ij _ ↦ (⟨ij.1, J - ij.1 - ij.2⟩ : Σ _i : ℕ, ℕ))
      (fun z _ ↦ (z.1, rightIndex J z.1 z.2))
  · intro ij hij
    have ha := Finset.mem_filter.mp hij
    have ht := mem_triangularBlockIndices.mp ha.1
    simp only [rectangleSlackIndices, Finset.mem_sigma, Finset.mem_range]
    exact ⟨by simpa [Nat.log_pow (by norm_num : 1 < (2 : ℕ))] using ht.1,
      by omega⟩
  · intro z hz
    have hz' := Finset.mem_sigma.mp hz
    have hk := Finset.mem_range.mp hz'.2
    have hc := rightIndex_constraints (J := J) (i := z.1) (k := z.2) hk
    apply Finset.mem_filter.mpr
    constructor
    · apply mem_triangularBlockIndices.mpr
      rw [Nat.log_pow (by norm_num : 1 < (2 : ℕ))]
      exact ⟨Finset.mem_range.mp hz'.1, by omega, hc.1⟩
    · exact hc.2
  · intro ij hij
    have ha := Finset.mem_filter.mp hij
    have hsum := ha.2
    apply Prod.ext
    · rfl
    · simp [rightIndex]
      omega
  · intro z hz
    have hz' := Finset.mem_sigma.mp hz
    have hk := Finset.mem_range.mp hz'.2
    rcases z with ⟨i, k⟩
    change k < J + 1 - 2 * i at hk
    apply Sigma.ext (by rfl)
    have hkJi : k ≤ J - i := by omega
    apply heq_of_eq
    unfold rightIndex
    exact tsub_tsub_cancel_of_le hkJi
  · intro ij hij
    have ha := Finset.mem_filter.mp hij
    have hrecover : rightIndex J ij.1 (J - ij.1 - ij.2) = ij.2 := by
      unfold rightIndex
      omega
    simp only [hrecover]

/-- At powers of two, the universal rectangle term is exactly the explicit
candidate-core sum estimated above. -/
theorem universalRectangleTerm_two_pow_eq (J : ℕ) :
    universalRectangleTerm (2 ^ J) = dyadicCandidateRectangleSum J := by
  rw [universalRectangleTerm, sum_triangle_eq_sum_active,
    sum_active_eq_sum_slack]
  unfold dyadicCandidateRectangleSum rectangleSlackIndices
  rw [Finset.sum_sigma]

/-- An unconditional pointwise dyadic bound in the exact form consumed by
the upper-bound assembly. -/
theorem exists_forall_universalRectangleTerm_two_pow_le_rectangleTerm :
    ∃ K : ℝ, 0 < K ∧ ∀ J : ℕ,
      universalRectangleTerm (2 ^ J) ≤
        K * RectangleTerm.rectangleTerm J := by
  obtain ⟨K, hK, h⟩ :=
    exists_forall_dyadicCandidateRectangleSum_le_rectangleTerm
  exact ⟨K, hK, fun J ↦ by rw [universalRectangleTerm_two_pow_eq]; exact h J⟩

/-- The actual universal `S₁` contribution has the required order at all
natural arguments. -/
theorem universalRectangleTerm_isBigO_scale :
    universalRectangleTerm =O[atTop] scale := by
  obtain ⟨K, hK, hdyadicPoint⟩ :=
    exists_forall_universalRectangleTerm_two_pow_le_rectangleTerm
  apply isBigO_of_monotone_dyadic_bound (C := 8 * K)
    monotone_universalRectangleTerm (mul_pos (by norm_num) hK)
    (Eventually.of_forall universalRectangleTerm_nonneg)
  filter_upwards [RectangleTerm.eventually_rectangleTerm_le_scale] with J hrect
  calc
    universalRectangleTerm (2 ^ J) ≤
        K * RectangleTerm.rectangleTerm J := hdyadicPoint J
    _ ≤ K * (8 * scale (2 ^ J)) :=
      mul_le_mul_of_nonneg_left hrect hK.le
    _ = (8 * K) * scale (2 ^ J) := by ring

end

end RectangleBridge

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/SmoothCoreBridge.lean` -/

/-!
# The dyadic bridge for the smooth-core term

This module connects the mixed coloured-KST contribution
`2 T M sqrt N` to the one-dimensional Rankin sum `smoothCoreS3`.
-/

noncomputable section

private theorem sqrt_two_pow_bridge (i : ℕ) :
    Real.sqrt ((2 : ℝ) ^ i) = (Real.sqrt 2) ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
      rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

private theorem sqrtDyadicHead_le (Q : ℕ) (hQ : 0 < Q) :
    (∑ j ∈ Finset.range (Nat.log 2 Q + 1),
      Real.sqrt ((2 : ℝ) ^ (j + 1))) ≤ 8 * Real.sqrt (Q : ℝ) := by
  let r : ℝ := Real.sqrt 2
  have hrpos : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hrone : 1 < r := by
    have hsquare := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    dsimp [r]
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have hrlower : (4 / 3 : ℝ) ≤ r := by
    have hsquare := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    dsimp [r]
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  let m := Nat.log 2 Q + 1
  have hgeom : (∑ j ∈ Finset.range m, r ^ j) ≤ 4 * r ^ m := by
    rw [geom_sum_eq (ne_of_gt hrone)]
    apply (div_le_iff₀ (sub_pos.mpr hrone)).2
    have hrpow : 1 ≤ r ^ m := one_le_pow₀ hrone.le
    nlinarith [mul_nonneg (show 0 ≤ r ^ m by positivity)
      (show 0 ≤ 4 * (r - 1) - 1 by nlinarith)]
  have hpowlog : (2 : ℝ) ^ Nat.log 2 Q ≤ (Q : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hQ)
  have hsqrtlog : r ^ Nat.log 2 Q ≤ Real.sqrt (Q : ℝ) := by
    rw [← sqrt_two_pow_bridge]
    exact Real.sqrt_le_sqrt hpowlog
  calc
    (∑ j ∈ Finset.range (Nat.log 2 Q + 1),
        Real.sqrt ((2 : ℝ) ^ (j + 1))) =
        r * ∑ j ∈ Finset.range m, r ^ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [sqrt_two_pow_bridge, pow_succ]
      dsimp [r]
      ring
    _ ≤ r * (4 * r ^ m) := mul_le_mul_of_nonneg_left hgeom hrpos.le
    _ = 8 * r ^ Nat.log 2 Q := by
      dsimp [m, r]
      have hsquare := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      ring_nf at ⊢
      rw [hsquare]
      ring
    _ ≤ 8 * Real.sqrt (Q : ℝ) := mul_le_mul_of_nonneg_left hsqrtlog (by norm_num)

private theorem invSqrtDyadicTail_bridge_le (k m : ℕ) :
    (∑ j ∈ Finset.range m,
      1 / Real.sqrt ((2 : ℝ) ^ (k + j))) ≤
      4 / Real.sqrt ((2 : ℝ) ^ k) := by
  let q : ℝ := (Real.sqrt 2)⁻¹
  have hsqrtPos : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hsqrtOne : 1 < Real.sqrt (2 : ℝ) := by
    have hsquare := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have hq0 : 0 ≤ q := inv_nonneg.mpr hsqrtPos.le
  have hq1 : q < 1 := by
    dsimp [q]
    exact inv_lt_one_of_one_lt₀ hsqrtOne
  have hgeom : (∑ j ∈ Finset.range m, q ^ j) ≤ 4 := by
    have hlt := geom_sum_Ico_le_of_lt_one (m := 0) (n := m) hq0 hq1
    have hdenom : (1 - q)⁻¹ ≤ 4 := by
      rw [inv_le_iff_one_le_mul₀' (sub_pos.mpr hq1)]
      dsimp [q]
      have hsqrtLower : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
        have hsquare := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
        nlinarith [Real.sqrt_nonneg (2 : ℝ)]
      have hinv : (Real.sqrt 2)⁻¹ ≤ 3 / 4 := by
        rw [inv_le_iff_one_le_mul₀' hsqrtPos]
        nlinarith
      linarith
    have hdenom' : q ^ 0 / (1 - q) ≤ 4 := by
      simpa [div_eq_mul_inv] using hdenom
    simpa using hlt.trans hdenom'
  calc
    (∑ j ∈ Finset.range m,
        1 / Real.sqrt ((2 : ℝ) ^ (k + j))) =
        q ^ k * ∑ j ∈ Finset.range m, q ^ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [sqrt_two_pow_bridge, pow_add]
      dsimp [q]
      rw [inv_pow, inv_pow]
      field_simp
    _ ≤ q ^ k * 4 := mul_le_mul_of_nonneg_left hgeom (pow_nonneg hq0 k)
    _ = 4 / Real.sqrt ((2 : ℝ) ^ k) := by
      rw [sqrt_two_pow_bridge]
      dsimp [q]
      rw [inv_pow]
      field_simp

/-- A purely finite dyadic crossover.  The hypotheses say that `Q` is
within a factor two of the real crossover `B/T`. -/
theorem dyadicMinSqrtCrossover_le {T B : ℝ} {Q i R : ℕ}
    (hT : 0 < T) (hB : 0 ≤ B) (hQ : 0 < Q)
    (hlow : T * Q ≤ B) (hhigh : B ≤ 2 * T * Q) :
    (∑ j ∈ Finset.Ico i R,
      min T (B / (2 : ℝ) ^ j) *
        Real.sqrt ((2 : ℝ) ^ (j + 1))) ≤
      80 * Real.sqrt (B * T) := by
  classical
  let k := Nat.log 2 Q + 1
  let s := Finset.Ico i R
  let slo := s.filter fun j ↦ 2 ^ j ≤ Q
  let shi := s.filter fun j ↦ ¬ 2 ^ j ≤ Q
  have hloSub : slo ⊆ Finset.range k := by
    intro j hj
    have hjQ := (Finset.mem_filter.mp hj).2
    rw [Finset.mem_range]
    exact (Nat.le_log_of_pow_le (by norm_num) hjQ).trans_lt (Nat.lt_succ_self _)
  have hhiSub : shi ⊆ Finset.Ico k R := by
    intro j hj
    have hjs := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
    have hQj : Q < 2 ^ j := Nat.lt_of_not_ge (Finset.mem_filter.mp hj).2
    have hj0 : j ≠ 0 := by
      intro hjz
      subst j
      norm_num at hQj
      omega
    have hlogj := Nat.log_lt_of_lt_pow' hj0 hQj
    exact Finset.mem_Ico.mpr ⟨by simpa [k] using hlogj, hjs.2⟩
  have hsqrtBT : 0 ≤ Real.sqrt (B * T) := Real.sqrt_nonneg _
  have hlowRoot : T * Real.sqrt (Q : ℝ) ≤ Real.sqrt (B * T) := by
    have hQreal : (0 : ℝ) ≤ Q := by positivity
    have hBT : 0 ≤ B * T := mul_nonneg hB hT.le
    have hsquareQ := Real.sq_sqrt hQreal
    have hsquareBT := Real.sq_sqrt hBT
    have hlow' : T * (Q : ℝ) ≤ B := by exact_mod_cast hlow
    have hnonneg : 0 ≤ T * Real.sqrt (Q : ℝ) := mul_nonneg hT.le (Real.sqrt_nonneg _)
    apply (sq_le_sq₀ hnonneg hsqrtBT).mp
    rw [mul_pow, hsquareQ, hsquareBT]
    nlinarith
  have hhighRoot : B / Real.sqrt (Q : ℝ) ≤
      2 * Real.sqrt (B * T) := by
    have hsqrtQ : 0 < Real.sqrt (Q : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hQ)
    have hhigh' : B ≤ 2 * T * (Q : ℝ) := by exact_mod_cast hhigh
    rw [div_le_iff₀ hsqrtQ]
    have hsquareQ := Real.sq_sqrt (show (0 : ℝ) ≤ Q by positivity)
    have hsquareBT := Real.sq_sqrt (mul_nonneg hB hT.le)
    have hright : 0 ≤ 2 * Real.sqrt (B * T) * Real.sqrt (Q : ℝ) := by positivity
    by_cases hB0 : B = 0
    · simp [hB0]
    have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    apply (sq_le_sq₀ hB hright).mp
    rw [mul_pow, mul_pow, hsquareBT, hsquareQ]
    nlinarith
  have hlo : (∑ j ∈ slo,
      min T (B / (2 : ℝ) ^ j) * Real.sqrt ((2 : ℝ) ^ (j + 1))) ≤
      8 * Real.sqrt (B * T) := by
    calc
      _ ≤ T * ∑ j ∈ slo, Real.sqrt ((2 : ℝ) ^ (j + 1)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)
      _ ≤ T * ∑ j ∈ Finset.range k, Real.sqrt ((2 : ℝ) ^ (j + 1)) := by
        gcongr
      _ ≤ T * (8 * Real.sqrt (Q : ℝ)) := by
        gcongr
        simpa [k] using sqrtDyadicHead_le Q hQ
      _ ≤ 8 * Real.sqrt (B * T) := by nlinarith
  have hhi : (∑ j ∈ shi,
      min T (B / (2 : ℝ) ^ j) * Real.sqrt ((2 : ℝ) ^ (j + 1))) ≤
      72 * Real.sqrt (B * T) := by
    have hsqrt2 : Real.sqrt (2 : ℝ) ≤ 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
        Real.sqrt_nonneg (2 : ℝ)]
    calc
      _ ≤ ∑ j ∈ shi,
          B / (2 : ℝ) ^ j * Real.sqrt ((2 : ℝ) ^ (j + 1)) := by
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)
      _ ≤ ∑ j ∈ Finset.Ico k R,
          B / (2 : ℝ) ^ j * Real.sqrt ((2 : ℝ) ^ (j + 1)) := by
        exact Finset.sum_le_sum_of_subset_of_nonneg hhiSub
          (fun _ _ _ ↦ by positivity)
      _ = B * Real.sqrt 2 * ∑ z ∈ Finset.range (R - k),
          1 / Real.sqrt ((2 : ℝ) ^ (k + z)) := by
        rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z hz
        have hpowpos : 0 < (2 : ℝ) ^ (k + z) := by positivity
        rw [pow_succ, Real.sqrt_mul (by positivity)]
        field_simp
        rw [Real.sq_sqrt hpowpos.le]
      _ ≤ B * Real.sqrt 2 *
          (4 / Real.sqrt ((2 : ℝ) ^ k)) := by
        gcongr
        exact invSqrtDyadicTail_bridge_le k (R - k)
      _ ≤ 8 * (B / Real.sqrt (Q : ℝ)) := by
        have hQpow : Q < 2 ^ k := by
          simpa [k] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) Q
        have hsqrtQpow : Real.sqrt (Q : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ k) := by
          apply Real.sqrt_le_sqrt
          exact_mod_cast hQpow.le
        have hinv : 1 / Real.sqrt ((2 : ℝ) ^ k) ≤
            1 / Real.sqrt (Q : ℝ) :=
          one_div_le_one_div_of_le (Real.sqrt_pos.2 (by exact_mod_cast hQ)) hsqrtQpow
        calc
          B * Real.sqrt 2 * (4 / Real.sqrt ((2 : ℝ) ^ k)) =
              (4 * B * Real.sqrt 2) *
                (1 / Real.sqrt ((2 : ℝ) ^ k)) := by ring
          _ ≤ (4 * B * Real.sqrt 2) * (1 / Real.sqrt (Q : ℝ)) := by
            gcongr
          _ ≤ (8 * B) * (1 / Real.sqrt (Q : ℝ)) := by
            have hc : 4 * B * Real.sqrt 2 ≤ 8 * B := by
              calc
                4 * B * Real.sqrt 2 ≤ 4 * B * 2 := by
                  exact mul_le_mul_of_nonneg_left hsqrt2 (by positivity)
                _ = 8 * B := by ring
            exact mul_le_mul_of_nonneg_right hc (by positivity)
          _ = 8 * (B / Real.sqrt (Q : ℝ)) := by ring
      _ ≤ 16 * Real.sqrt (B * T) := by nlinarith
      _ ≤ 72 * Real.sqrt (B * T) := by nlinarith [hsqrtBT]
  rw [← Finset.sum_filter_add_sum_filter_not s (fun j ↦ 2 ^ j ≤ Q)]
  change (∑ j ∈ slo,
      min T (B / (2 : ℝ) ^ j) * Real.sqrt ((2 : ℝ) ^ (j + 1))) +
    (∑ j ∈ shi,
      min T (B / (2 : ℝ) ^ j) * Real.sqrt ((2 : ℝ) ^ (j + 1))) ≤
      80 * Real.sqrt (B * T)
  calc
    _ ≤ 8 * Real.sqrt (B * T) + 72 * Real.sqrt (B * T) := add_le_add hlo hhi
    _ = 80 * Real.sqrt (B * T) := by ring

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/SmoothMajorant.lean` -/

section
/-!
# The global smooth-core majorant

This file applies the finite min/square-root crossover to the mixed
`2 T M sqrt N` term in the canonical triangular block sum.
-/

open Filter Asymptotics
noncomputable section

private lemma dyadicPrimeBlock_eq_dyadicPrimes_majorant (i : ℕ) :
    dyadicPrimeBlock i = dyadicPrimes (2 ^ i) := by
  ext p
  simp only [mem_dyadicPrimeBlock, mem_dyadicPrimes]
  rw [pow_succ]
  simp only [Nat.mul_comm]

private theorem dyadicPrimeBlock_card_le_pow (j : ℕ) :
    (dyadicPrimeBlock j).card ≤ 2 ^ j := by
  calc
    (dyadicPrimeBlock j).card ≤ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).card :=
      Finset.card_filter_le _ _
    _ = 2 ^ j := by simp [pow_succ]; omega

theorem blockCoreCandidates_subset_smoothCoreSet
    {n i j : ℕ} (hij : i ≤ j) :
    blockCoreCandidates n i j ⊆ smoothCoreSet n (2 ^ i) := by
  intro c hc
  have h := mem_blockCoreCandidates.mp hc
  rw [mem_smoothCoreSet]
  refine ⟨h.1, h.2.1, h.2.2.2.1, ?_, ?_⟩
  · calc
      c * (2 ^ i) ^ 2 = c * 2 ^ i * 2 ^ i := by ring
      _ ≤ c * 2 ^ i * 2 ^ j := by
        exact Nat.mul_le_mul_left (c * 2 ^ i) (Nat.pow_le_pow_right (by norm_num) hij)
      _ ≤ n := h.2.2.2.2.1
  · intro p hp
    have hprime := h.2.2.2.2.2 p hp
    simpa [pow_succ, Nat.mul_comm] using hprime

theorem blockCoreCandidates_card_le_T0 {n i j : ℕ} (hij : i ≤ j) :
    (blockCoreCandidates n i j).card ≤ T0 n (2 ^ i) := by
  exact Finset.card_le_card (blockCoreCandidates_subset_smoothCoreSet hij)

theorem blockCoreCandidates_card_le_div_majorant (n i j : ℕ) :
    (blockCoreCandidates n i j).card ≤ n / (2 ^ i * 2 ^ j) := by
  have hsubset : blockCoreCandidates n i j ⊆
      Finset.Icc 1 (n / (2 ^ i * 2 ^ j)) := by
    intro c hc
    have h := mem_blockCoreCandidates.mp hc
    exact Finset.mem_Icc.mpr ⟨h.1,
      (Nat.le_div_iff_mul_le (by positivity)).2 (by
        simpa [Nat.mul_assoc] using h.2.2.2.2.1)⟩
  calc
    (blockCoreCandidates n i j).card ≤
        (Finset.Icc 1 (n / (2 ^ i * 2 ^ j))).card :=
      Finset.card_le_card hsubset
    _ ≤ n / (2 ^ i * 2 ^ j) := by simp

private theorem triangular_sum_eq_iterated (n : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ ij ∈ triangularBlockIndices n, f ij.1 ij.2) =
      ∑ i ∈ Finset.range (Nat.log 2 n + 1),
        ∑ j ∈ Finset.Ico i (Nat.log 2 n + 1), f i j := by
  unfold triangularBlockIndices
  rw [Finset.sum_filter]
  change (∑ a ∈ (Finset.range (Nat.log 2 n + 1)) ×ˢ
      (Finset.range (Nat.log 2 n + 1)),
      (fun x : ℕ × ℕ ↦ if x.1 ≤ x.2 then f x.1 x.2 else 0) a) = _
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    tauto
  · intro j hj
    rfl

private theorem smoothCore_scale_identity {n X : ℕ} (hX : 0 < X) :
    ((X : ℝ) / lambda (X : ℝ)) *
        Real.sqrt (((n : ℝ) / (X : ℝ)) * (T0 n X : ℝ)) =
      smoothCoreTerm n X := by
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have hlam : 0 < lambda (X : ℝ) := lambda_pos (by exact_mod_cast hX)
  unfold smoothCoreTerm
  rw [Real.sqrt_mul (div_nonneg (by positivity) hXr.le),
    Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
  have hsqrtX : Real.sqrt (X : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hXr)
  field_simp
  rw [Real.sq_sqrt hXr.le]
  ring

private theorem inner_smoothCore_le {C : ℝ} (hC : 0 < C)
    (hprime : ∀ i : ℕ, ((dyadicPrimeBlock i).card : ℝ) ≤
      C * (((2 ^ i : ℕ) : ℝ) / lambda ((2 ^ i : ℕ) : ℝ)))
    {n i : ℕ} (hn : 0 < n) :
    (∑ j ∈ Finset.Ico i (Nat.log 2 n + 1),
      2 * ((blockCoreCandidates n i j).card : ℝ) *
        ((dyadicPrimeBlock i).card : ℝ) *
          Real.sqrt ((dyadicPrimeBlock j).card : ℝ)) ≤
      (160 * C) * smoothCoreTerm n (2 ^ i) := by
  let X : ℕ := 2 ^ i
  let T : ℕ := T0 n X
  have hX : 0 < X := by simp [X]
  by_cases hTzero : T = 0
  · have hczero : ∀ j ∈ Finset.Ico i (Nat.log 2 n + 1),
        (blockCoreCandidates n i j).card = 0 := by
      intro j hj
      have hcard := blockCoreCandidates_card_le_T0
        (n := n) (i := i) (j := j) (Finset.mem_Ico.mp hj).1
      simpa [T, X, hTzero] using hcard
    have hsumzero : (∑ j ∈ Finset.Ico i (Nat.log 2 n + 1),
        2 * ((blockCoreCandidates n i j).card : ℝ) *
          ((dyadicPrimeBlock i).card : ℝ) *
            Real.sqrt ((dyadicPrimeBlock j).card : ℝ)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [hczero j hj]
      simp
    rw [hsumzero]
    exact mul_nonneg (by positivity) (smoothCoreTerm_nonneg n (2 ^ i))
  have hT : 0 < T := Nat.pos_of_ne_zero hTzero
  let Q : ℕ := n / (X * T)
  let B : ℝ := (n : ℝ) / (X : ℝ)
  have hTdiv : T ≤ n / X ^ 2 := by
    simpa [T] using T0_le_div n X hX
  have hXsqT : X ^ 2 * T ≤ n := by
    simpa [mul_comm] using (Nat.le_div_iff_mul_le (pow_pos hX 2)).1 hTdiv
  have hXT : X * T ≤ n := by
    calc
      X * T ≤ X ^ 2 * T := Nat.mul_le_mul_right T (Nat.le_pow (by norm_num : 0 < 2))
      _ ≤ n := hXsqT
  have hQ : 0 < Q := by
    dsimp [Q]
    exact Nat.div_pos hXT (Nat.mul_pos hX hT)
  have hlow : (T : ℝ) * (Q : ℝ) ≤ B := by
    have hnat : X * (T * Q) ≤ n := by
      simpa [Q, Nat.mul_assoc] using Nat.mul_div_le n (X * T)
    dsimp [B]
    rw [le_div_iff₀ (by exact_mod_cast hX)]
    exact_mod_cast (show T * Q * X ≤ n by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hnat)
  have hhigh : B ≤ 2 * (T : ℝ) * (Q : ℝ) := by
    have hden : 0 < X * T := Nat.mul_pos hX hT
    have hnlt : n < (Q + 1) * (X * T) := by
      apply Nat.lt_mul_of_div_lt (c := X * T)
      · simp [Q]
      · exact hden
    have hQone : 1 ≤ Q := hQ
    have hfactor : ((Q + 1 : ℕ) : ℝ) * (T : ℝ) ≤
        2 * (T : ℝ) * (Q : ℝ) := by
      exact_mod_cast (show (Q + 1) * T ≤ 2 * T * Q by
        calc
          (Q + 1) * T ≤ (2 * Q) * T :=
            Nat.mul_le_mul_right T (by omega)
          _ = 2 * T * Q := by ring)
    dsimp [B]
    rw [div_le_iff₀ (by exact_mod_cast hX)]
    calc
      (n : ℝ) ≤ ((Q + 1 : ℕ) : ℝ) * (X : ℝ) * (T : ℝ) := by
        exact_mod_cast (show n ≤ (Q + 1) * X * T by
          simpa [Nat.mul_assoc] using hnlt.le)
      _ = (X : ℝ) * (((Q + 1 : ℕ) : ℝ) * (T : ℝ)) := by ring
      _ ≤ (X : ℝ) * (2 * (T : ℝ) * (Q : ℝ)) := by gcongr
      _ = 2 * (T : ℝ) * (Q : ℝ) * (X : ℝ) := by ring
  have hcross := dyadicMinSqrtCrossover_le
    (T := (T : ℝ)) (B := B) (Q := Q) (i := i)
    (R := Nat.log 2 n + 1) (by exact_mod_cast hT) (by positivity) hQ hlow hhigh
  have hterm : ∀ j ∈ Finset.Ico i (Nat.log 2 n + 1),
      2 * ((blockCoreCandidates n i j).card : ℝ) *
          ((dyadicPrimeBlock i).card : ℝ) *
            Real.sqrt ((dyadicPrimeBlock j).card : ℝ) ≤
        (2 * ((dyadicPrimeBlock i).card : ℝ)) *
          (min (T : ℝ) (B / (2 : ℝ) ^ j) *
            Real.sqrt ((2 : ℝ) ^ (j + 1))) := by
    intro j hj
    have hij := (Finset.mem_Ico.mp hj).1
    have hcoreT : ((blockCoreCandidates n i j).card : ℝ) ≤ T := by
      exact_mod_cast blockCoreCandidates_card_le_T0 hij
    have hcoreDivNat := blockCoreCandidates_card_le_div_majorant n i j
    have hcoreDiv : ((blockCoreCandidates n i j).card : ℝ) ≤
        B / (2 : ℝ) ^ j := by
      calc
        ((blockCoreCandidates n i j).card : ℝ) ≤
            ((n / (2 ^ i * 2 ^ j) : ℕ) : ℝ) := by exact_mod_cast hcoreDivNat
        _ ≤ (n : ℝ) / ((2 ^ i * 2 ^ j : ℕ) : ℝ) := Nat.cast_div_le
        _ = B / (2 : ℝ) ^ j := by
          simp [B, X]
          ring
    have hcore : ((blockCoreCandidates n i j).card : ℝ) ≤
        min (T : ℝ) (B / (2 : ℝ) ^ j) := le_min hcoreT hcoreDiv
    have hblock : ((dyadicPrimeBlock j).card : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
      calc
        ((dyadicPrimeBlock j).card : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by
          exact_mod_cast dyadicPrimeBlock_card_le_pow j
        _ ≤ (2 : ℝ) ^ (j + 1) := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ))
            (Nat.le_succ j)
    have hsqrt := Real.sqrt_le_sqrt hblock
    have hmin : 0 ≤ min (T : ℝ) (B / (2 : ℝ) ^ j) := by
      exact le_min (by positivity) (by positivity)
    calc
      2 * ((blockCoreCandidates n i j).card : ℝ) *
          ((dyadicPrimeBlock i).card : ℝ) *
            Real.sqrt ((dyadicPrimeBlock j).card : ℝ) ≤
          2 * min (T : ℝ) (B / (2 : ℝ) ^ j) *
            ((dyadicPrimeBlock i).card : ℝ) *
              Real.sqrt ((dyadicPrimeBlock j).card : ℝ) := by gcongr
      _ ≤ 2 * min (T : ℝ) (B / (2 : ℝ) ^ j) *
            ((dyadicPrimeBlock i).card : ℝ) *
              Real.sqrt ((2 : ℝ) ^ (j + 1)) := by gcongr
      _ = (2 * ((dyadicPrimeBlock i).card : ℝ)) *
          (min (T : ℝ) (B / (2 : ℝ) ^ j) *
            Real.sqrt ((2 : ℝ) ^ (j + 1))) := by ring
  calc
    (∑ j ∈ Finset.Ico i (Nat.log 2 n + 1),
      2 * ((blockCoreCandidates n i j).card : ℝ) *
        ((dyadicPrimeBlock i).card : ℝ) *
          Real.sqrt ((dyadicPrimeBlock j).card : ℝ)) ≤
        ∑ j ∈ Finset.Ico i (Nat.log 2 n + 1),
          (2 * ((dyadicPrimeBlock i).card : ℝ)) *
            (min (T : ℝ) (B / (2 : ℝ) ^ j) *
              Real.sqrt ((2 : ℝ) ^ (j + 1))) := Finset.sum_le_sum hterm
    _ = (2 * ((dyadicPrimeBlock i).card : ℝ)) *
        ∑ j ∈ Finset.Ico i (Nat.log 2 n + 1),
          min (T : ℝ) (B / (2 : ℝ) ^ j) *
            Real.sqrt ((2 : ℝ) ^ (j + 1)) := by rw [Finset.mul_sum]
    _ ≤ (2 * ((dyadicPrimeBlock i).card : ℝ)) *
        (80 * Real.sqrt (B * T)) := by gcongr
    _ ≤ (2 * (C * ((X : ℝ) / lambda (X : ℝ)))) *
        (80 * Real.sqrt (B * T)) := by
      gcongr
      simpa [X] using hprime i
    _ = (160 * C) * smoothCoreTerm n X := by
      rw [← smoothCore_scale_identity hX]
      ring
    _ = (160 * C) * smoothCoreTerm n (2 ^ i) := by rfl

theorem universalSmoothCoreTerm_le_smoothCoreS3 :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      universalSmoothCoreTerm n ≤ C * smoothCoreS3 n := by
  obtain ⟨C, hC, hprime⟩ := exists_forall_dyadicPrimeCount_le_scale
  refine ⟨160 * C, mul_pos (by norm_num) hC, fun n hn ↦ ?_⟩
  have hblock : ∀ i : ℕ, ((dyadicPrimeBlock i).card : ℝ) ≤
      C * (((2 ^ i : ℕ) : ℝ) / lambda ((2 ^ i : ℕ) : ℝ)) := by
    intro i
    rw [dyadicPrimeBlock_eq_dyadicPrimes_majorant]
    exact hprime (2 ^ i)
  rw [universalSmoothCoreTerm,
    triangular_sum_eq_iterated n (fun i j ↦
      2 * ((blockCoreCandidates n i j).card : ℝ) *
        ((dyadicPrimeBlock i).card : ℝ) *
          Real.sqrt ((dyadicPrimeBlock j).card : ℝ))]
  calc
    (∑ i ∈ Finset.range (Nat.log 2 n + 1),
      ∑ j ∈ Finset.Ico i (Nat.log 2 n + 1),
        2 * ((blockCoreCandidates n i j).card : ℝ) *
          ((dyadicPrimeBlock i).card : ℝ) *
            Real.sqrt ((dyadicPrimeBlock j).card : ℝ)) ≤
        ∑ i ∈ Finset.range (Nat.log 2 n + 1),
          (160 * C) * smoothCoreTerm n (2 ^ i) := by
      apply Finset.sum_le_sum
      intro i hi
      exact inner_smoothCore_le hC hblock hn
    _ = (160 * C) * smoothCoreS3 n := by
      rw [smoothCoreS3, Finset.mul_sum]

private theorem nat_div_log_isBigO_scale_majorant :
    (fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ)) =O[atTop] scale := by
  apply Asymptotics.IsBigO.of_bound 1
  have hloglog : ∀ᶠ n : ℕ in atTop,
      1 ≤ Real.log (Real.log (n : ℝ)) :=
    (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop 1
  have hlogpos := (Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_gt_atTop 0
  filter_upwards [hloglog, hlogpos] with n hll hlog
  have hleft : 0 ≤ (n : ℝ) / Real.log (n : ℝ) := by positivity
  have hscale : 0 ≤ scale n := by
    unfold scale
    positivity
  rw [Real.norm_of_nonneg hleft, Real.norm_of_nonneg hscale, one_mul]
  unfold scale
  calc
    (n : ℝ) / Real.log (n : ℝ) ≤
        (n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) := by
      apply div_le_div_of_nonneg_right _ hlog.le
      simpa using mul_le_mul_of_nonneg_left hll (Nat.cast_nonneg n)
    _ = _ := rfl

theorem universalSmoothCoreTerm_isBigO_scale :
    universalSmoothCoreTerm =O[atTop] scale := by
  obtain ⟨C, hC, hpoint⟩ := universalSmoothCoreTerm_le_smoothCoreS3
  have hbridge : universalSmoothCoreTerm =O[atTop] smoothCoreS3 := by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with n hn
    rw [Real.norm_of_nonneg (universalSmoothCoreTerm_nonneg n),
      Real.norm_of_nonneg (smoothCoreS3_nonneg n)]
    exact hpoint n hn
  exact hbridge.trans <| smoothCoreS3_isBigO.trans nat_div_log_isBigO_scale_majorant

end

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/SquarePart.lean` -/

/-!
# Erdős Problem 888: canonical squarefree parts

Every natural number is a square times a squarefree number.  This module
chooses such a decomposition and proves that, for a positive integer, both
factors are forced.  Thus the apparently choice-based definitions below are
canonical on the positive naturals.

The final section records finite-fiber facts in a form convenient for the
counting arguments used in the proof of Erdős Problem 888.
-/

/-- A chosen square-times-squarefree decomposition, stored as
`(square root, squarefree cofactor)`. -/
private theorem exists_squareDecomposition (n : ℕ) :
    ∃ p : ℕ × ℕ, p.1 ^ 2 * p.2 = n ∧ Squarefree p.2 := by
  obtain ⟨s, k, hk, hs⟩ := Nat.sq_mul_squarefree n
  exact ⟨(k, s), ⟨hk, hs⟩⟩

noncomputable def squareDecomposition (n : ℕ) : ℕ × ℕ :=
  Classical.choose (exists_squareDecomposition n)

/-- The root of the largest square factor in the canonical decomposition. -/
noncomputable def squarePartRoot (n : ℕ) : ℕ :=
  (squareDecomposition n).1

/-- The canonical squarefree cofactor. -/
noncomputable def squarefreePart (n : ℕ) : ℕ :=
  (squareDecomposition n).2

private theorem squareDecomposition_spec (n : ℕ) :
    (squareDecomposition n).1 ^ 2 * (squareDecomposition n).2 = n ∧
      Squarefree (squareDecomposition n).2 := by
  exact Classical.choose_spec (exists_squareDecomposition n)

/-- The canonical factors reconstruct the original natural number. -/
theorem squarePart_decomposition (n : ℕ) :
    squarePartRoot n ^ 2 * squarefreePart n = n := by
  simpa [squarePartRoot, squarefreePart] using (squareDecomposition_spec n).1

/-- The chosen cofactor is squarefree, including at zero. -/
theorem squarefreePart_squarefree (n : ℕ) :
    Squarefree (squarefreePart n) := by
  simpa [squarefreePart] using (squareDecomposition_spec n).2

/-- The canonical square root is positive when the integer is positive. -/
theorem squarePartRoot_pos {n : ℕ} (hn : 0 < n) :
    0 < squarePartRoot n := by
  by_contra h
  have hz : squarePartRoot n = 0 := Nat.eq_zero_of_not_pos h
  have hdecomp := squarePart_decomposition n
  rw [hz] at hdecomp
  simp at hdecomp
  omega

/-- The canonical squarefree cofactor is positive when the integer is positive. -/
theorem squarefreePart_pos {n : ℕ} (hn : 0 < n) :
    0 < squarefreePart n := by
  by_contra h
  have hz : squarefreePart n = 0 := Nat.eq_zero_of_not_pos h
  have hdecomp := squarePart_decomposition n
  rw [hz, Nat.mul_zero] at hdecomp
  omega

/-! ## Uniqueness -/

/-! ## Elementary bounds -/

/-- The canonical square factor is no larger than the integer. -/
theorem squarePart_sq_le {n : ℕ} (hn : 0 < n) :
    squarePartRoot n ^ 2 ≤ n := by
  calc
    squarePartRoot n ^ 2 ≤ squarePartRoot n ^ 2 * squarefreePart n :=
      Nat.le_mul_of_pos_right _ (squarefreePart_pos hn)
    _ = n := squarePart_decomposition n

/-- Equality of both canonical coordinates recovers the original integer. -/
theorem eq_of_squarePartRoot_eq_of_squarefreePart_eq {a b : ℕ}
    (hroot : squarePartRoot a = squarePartRoot b)
    (hfree : squarefreePart a = squarefreePart b) :
    a = b := by
  rw [← squarePart_decomposition a, ← squarePart_decomposition b,
    hroot, hfree]

/-! ## Finite fibers -/

/-- The elements of `A` having a prescribed canonical square root. -/
noncomputable def squarePartFiber (A : Finset ℕ) (q : ℕ) : Finset ℕ := by
  classical
  exact A.filter fun n ↦ squarePartRoot n = q

theorem mem_squarePartFiber {A : Finset ℕ} {q n : ℕ} :
    n ∈ squarePartFiber A q ↔ n ∈ A ∧ squarePartRoot n = q := by
  classical
  simp [squarePartFiber]

/-- Exact cardinality partition of a finite set by its canonical square root. -/
theorem card_eq_sum_card_squarePartFiber (A : Finset ℕ) :
    A.card = ∑ q ∈ A.image squarePartRoot, (squarePartFiber A q).card := by
  classical
  simpa [squarePartFiber] using
    (Finset.card_eq_sum_card_fiberwise
      (s := A) (t := A.image squarePartRoot) (f := squarePartRoot)
      (fun n hn ↦ Finset.mem_image_of_mem squarePartRoot hn))

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/SquarefreeReduction.lean` -/

section
/-!
# Erdős Problem 888: reduction to squarefree integers

This file partitions an admissible set according to the root of the exact
square dividing each of its elements.  On a fixed fiber, division by that
square is injective and produces an admissible set of squarefree integers.
Consequently the unrestricted extremal function is bounded by a sum of the
squarefree extremal function at the rescaled parameters.
-/

open Filter

/-- All members of a finite set are squarefree. -/
def IsSquarefreeSet (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, Squarefree a

/-- There is a squarefree admissible set of cardinality `k`. -/
def squarefreeP (n k : ℕ) : Prop :=
  ∃ A : Finset ℕ, RequiredCondition A n ∧ IsSquarefreeSet A ∧ A.card = k

/-- The largest cardinality of a squarefree admissible subset of
`{1, ..., n}`. -/
noncomputable def squarefreeExtremalSize (n : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (squarefreeP n) n

theorem squarefreeP_zero (n : ℕ) : squarefreeP n 0 := by
  exact ⟨∅, requiredCondition_empty n, by simp [IsSquarefreeSet]⟩

theorem squarefreeP_squarefreeExtremalSize (n : ℕ) :
    squarefreeP n (squarefreeExtremalSize n) := by
  classical
  unfold squarefreeExtremalSize
  exact Nat.findGreatest_spec (P := squarefreeP n) (m := 0)
    (Nat.zero_le n) (squarefreeP_zero n)

theorem squarefreeExtremalSize_le (n : ℕ) :
    squarefreeExtremalSize n ≤ n := by
  classical
  unfold squarefreeExtremalSize
  exact Nat.findGreatest_le n

theorem card_le_squarefreeExtremalSize {A : Finset ℕ} {n : ℕ}
    (hA : RequiredCondition A n) (hsf : IsSquarefreeSet A) :
    A.card ≤ squarefreeExtremalSize n := by
  classical
  unfold squarefreeExtremalSize
  exact Nat.le_findGreatest (P := squarefreeP n)
    (requiredCondition_card_le hA) ⟨A, hA, hsf, rfl⟩

/-- The squarefree cofactors occurring in the fiber with exact square-part
root `q`. -/
noncomputable def squarefreeImageFiber (A : Finset ℕ) (q : ℕ) : Finset ℕ := by
  classical
  exact (squarePartFiber A q).image squarefreePart

theorem mem_squarefreeImageFiber {A : Finset ℕ} {q s : ℕ} :
    s ∈ squarefreeImageFiber A q ↔
      ∃ a ∈ A, squarePartRoot a = q ∧ squarefreePart a = s := by
  classical
  simp only [squarefreeImageFiber, Finset.mem_image, mem_squarePartFiber]
  aesop

/-- On one exact-square-part fiber, the squarefree-cofactor map is
injective. -/
theorem injOn_squarefreePart_squarePartFiber (A : Finset ℕ) (q : ℕ) :
    Set.InjOn squarefreePart (squarePartFiber A q) := by
  intro a ha b hb hab
  exact eq_of_squarePartRoot_eq_of_squarefreePart_eq
    ((mem_squarePartFiber.mp ha).2.trans (mem_squarePartFiber.mp hb).2.symm) hab

/-- Passing to squarefree cofactors does not change the size of a fixed
exact-square-part fiber. -/
theorem card_squarefreeImageFiber (A : Finset ℕ) (q : ℕ) :
    (squarefreeImageFiber A q).card = (squarePartFiber A q).card := by
  classical
  exact Finset.card_image_iff.mpr (injOn_squarefreePart_squarePartFiber A q)

/-- Every cofactor in a positive exact-square-part fiber is positive and
squarefree. -/
theorem squarefreeImageFiber_isSquarefreeSet (A : Finset ℕ) (q : ℕ) :
    IsSquarefreeSet (squarefreeImageFiber A q) := by
  intro s hs
  obtain ⟨a, -, -, rfl⟩ := mem_squarefreeImageFiber.mp hs
  exact squarefreePart_squarefree a

/-- A cofactor in the `q`-fiber of a set contained in `{1, ..., n}` is at
most `n / q^2`. -/
theorem squarefreeImageFiber_subset_Ioc {A : Finset ℕ} {n q : ℕ}
    (hA : A ⊆ Finset.Ioc 0 n) (hq : 0 < q) :
    squarefreeImageFiber A q ⊆ Finset.Ioc 0 (n / q ^ 2) := by
  intro s hs
  obtain ⟨a, ha, hroot, hfree⟩ := mem_squarefreeImageFiber.mp hs
  have haIoc := Finset.mem_Ioc.mp (hA ha)
  have hspos : 0 < s := by
    rw [← hfree]
    exact squarefreePart_pos haIoc.1
  have hadecomp : q ^ 2 * s = a := by
    simpa [hroot, hfree] using squarePart_decomposition a
  have hmul : q ^ 2 * s ≤ n := by
    exact hadecomp.trans_le haIoc.2
  exact Finset.mem_Ioc.mpr
    ⟨hspos, (Nat.le_div_iff_mul_le (pow_pos hq 2)).2 (by simpa [Nat.mul_comm] using hmul)⟩

/-- Multiplying a square product by the four common square factors again
gives a square. -/
private theorem isSquare_common_square_factor {q a b c d : ℕ}
    (h : IsSquare (a * b * c * d)) :
    IsSquare ((q ^ 2 * a) * (q ^ 2 * b) * (q ^ 2 * c) * (q ^ 2 * d)) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨q ^ 4 * t, ?_⟩
  calc
    (q ^ 2 * a) * (q ^ 2 * b) * (q ^ 2 * c) * (q ^ 2 * d) =
        q ^ 8 * (a * b * c * d) := by ring
    _ = q ^ 8 * (t * t) := by rw [ht]
    _ = (q ^ 4 * t) * (q ^ 4 * t) := by ring

/-- The squarefree-cofactor image of a positive fixed-root fiber of an
admissible set is itself admissible at the rescaled parameter. -/
theorem requiredCondition_squarefreeImageFiber {A : Finset ℕ} {n q : ℕ}
    (hA : RequiredCondition A n) (hq : 0 < q) :
    RequiredCondition (squarefreeImageFiber A q) (n / q ^ 2) := by
  refine ⟨squarefreeImageFiber_subset_Ioc hA.1 hq, ?_⟩
  intro a ha b hb c hc d hd hab hbc hcd hsquare
  obtain ⟨a', ha'A, ha'root, ha'free⟩ := mem_squarefreeImageFiber.mp ha
  obtain ⟨b', hb'A, hb'root, hb'free⟩ := mem_squarefreeImageFiber.mp hb
  obtain ⟨c', hc'A, hc'root, hc'free⟩ := mem_squarefreeImageFiber.mp hc
  obtain ⟨d', hd'A, hd'root, hd'free⟩ := mem_squarefreeImageFiber.mp hd
  have ha'decomp : q ^ 2 * a = a' := by
    rw [← ha'root, ← ha'free]
    exact squarePart_decomposition a'
  have hb'decomp : q ^ 2 * b = b' := by
    rw [← hb'root, ← hb'free]
    exact squarePart_decomposition b'
  have hc'decomp : q ^ 2 * c = c' := by
    rw [← hc'root, ← hc'free]
    exact squarePart_decomposition c'
  have hd'decomp : q ^ 2 * d = d' := by
    rw [← hd'root, ← hd'free]
    exact squarePart_decomposition d'
  have hq2 : 0 < q ^ 2 := pow_pos hq 2
  have ha'b' : a' ≤ b' := by
    rw [← ha'decomp, ← hb'decomp]
    exact Nat.mul_le_mul_left _ hab
  have hb'c' : b' ≤ c' := by
    rw [← hb'decomp, ← hc'decomp]
    exact Nat.mul_le_mul_left _ hbc
  have hc'd' : c' ≤ d' := by
    rw [← hc'decomp, ← hd'decomp]
    exact Nat.mul_le_mul_left _ hcd
  have hadbc := hA.2 a' ha'A b' hb'A c' hc'A d' hd'A ha'b' hb'c' hc'd'
    (by rw [← ha'decomp, ← hb'decomp, ← hc'decomp, ← hd'decomp]
        exact isSquare_common_square_factor hsquare)
  rw [← ha'decomp, ← hb'decomp, ← hc'decomp, ← hd'decomp] at hadbc
  have hcancel : q ^ 4 * (a * d) = q ^ 4 * (b * c) := by
    calc
      q ^ 4 * (a * d) = (q ^ 2 * a) * (q ^ 2 * d) := by ring
      _ = (q ^ 2 * b) * (q ^ 2 * c) := hadbc
      _ = q ^ 4 * (b * c) := by ring
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hq 4) hcancel

/-- Every positive exact-square-part fiber is bounded by the squarefree
extremal function at the naturally rescaled parameter. -/
theorem card_squarePartFiber_le_squarefreeExtremalSize {A : Finset ℕ} {n q : ℕ}
    (hA : RequiredCondition A n) (hq : 0 < q) :
    (squarePartFiber A q).card ≤ squarefreeExtremalSize (n / q ^ 2) := by
  rw [← card_squarefreeImageFiber]
  exact card_le_squarefreeExtremalSize
    (requiredCondition_squarefreeImageFiber hA hq)
    (squarefreeImageFiber_isSquarefreeSet A q)

/-- The square-part roots which occur in a set contained in `{1, ..., n}`
also lie in `{1, ..., n}`. -/
theorem image_squarePartRoot_subset_Ioc {A : Finset ℕ} {n : ℕ}
    (hA : A ⊆ Finset.Ioc 0 n) :
    A.image squarePartRoot ⊆ Finset.Ioc 0 n := by
  intro q hq
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq
  have haIoc := Finset.mem_Ioc.mp (hA ha)
  have hrootpos := squarePartRoot_pos haIoc.1
  have hrootle : squarePartRoot a ≤ a := by
    calc
      squarePartRoot a ≤ squarePartRoot a ^ 2 := by nlinarith
      _ ≤ a := squarePart_sq_le haIoc.1
  exact Finset.mem_Ioc.mpr ⟨hrootpos, hrootle.trans haIoc.2⟩

/-- The exact square-part partition gives the basic global reduction to the
squarefree extremal problem. -/
theorem card_le_sum_squarefreeExtremalSize {A : Finset ℕ} {n : ℕ}
    (hA : RequiredCondition A n) :
    A.card ≤ ∑ q ∈ Finset.Ioc 0 n,
      squarefreeExtremalSize (n / q ^ 2) := by
  rw [card_eq_sum_card_squarePartFiber A]
  calc
    ∑ q ∈ A.image squarePartRoot, (squarePartFiber A q).card
        ≤ ∑ q ∈ A.image squarePartRoot,
            squarefreeExtremalSize (n / q ^ 2) := by
          exact Finset.sum_le_sum fun q hq ↦
            card_squarePartFiber_le_squarefreeExtremalSize hA
              (Finset.mem_Ioc.mp (image_squarePartRoot_subset_Ioc hA.1 hq)).1
    _ ≤ ∑ q ∈ Finset.Ioc 0 n,
          squarefreeExtremalSize (n / q ^ 2) := by
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (image_squarePartRoot_subset_Ioc hA.1) (fun _ _ _ ↦ Nat.zero_le _)

/-- In particular, the unrestricted extremal function is bounded by the
same square-part sum. -/
theorem extremalSize_le_sum_squarefreeExtremalSize (n : ℕ) :
    extremalSize n ≤ ∑ q ∈ Finset.Ioc 0 n,
      squarefreeExtremalSize (n / q ^ 2) := by
  obtain ⟨A, hA, hcard⟩ := exists_extremizer n
  rw [← hcard]
  exact card_le_sum_squarefreeExtremalSize hA

/-! ## The analytic cost of the square-part decomposition -/

/-- In the range `q^4 ≤ n`, the comparison scale at `n / q^2` is at
most a constant multiple of `scale n / q^2`.  Positivity is stated as a
hypothesis because that is exactly the eventual form used below. -/
theorem scale_div_square_le {n q : ℕ}
    (hn : 0 < n) (hq : 0 < q) (hq4 : q ^ 4 ≤ n)
    (hm4 : 4 ≤ n / q ^ 2)
    (hscale_m : 0 < scale (n / q ^ 2)) :
    scale (n / q ^ 2) ≤ 3 * scale n / (q : ℝ) ^ 2 := by
  let m := n / q ^ 2
  have hmpos : 0 < m := lt_of_lt_of_le (by omega : 0 < 4) hm4
  have hmle : m ≤ n := Nat.div_le_self n (q ^ 2)
  have hlogmpos : 0 < Real.log (m : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hlognpos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by
      exact lt_of_lt_of_le (by omega : 1 < 4) (hm4.trans hmle)))
  have hlogmle : Real.log (m : ℝ) ≤ Real.log (n : ℝ) :=
    Real.strictMonoOn_log.monotoneOn
      (by exact_mod_cast hmpos : 0 < (m : ℝ))
      (by exact_mod_cast hn : 0 < (n : ℝ))
      (by exact_mod_cast hmle)
  have hloglogle :
      Real.log (Real.log (m : ℝ)) ≤ Real.log (Real.log (n : ℝ)) :=
    Real.strictMonoOn_log.monotoneOn hlogmpos hlognpos hlogmle
  have hloglogmpos : 0 < Real.log (Real.log (m : ℝ)) := by
    rw [scale] at hscale_m
    rcases (div_pos_iff.mp hscale_m) with h | h
    · rcases mul_pos_iff.mp h.1 with hpos | hneg
      · exact hpos.2
      · exact (not_lt_of_ge (by positivity : (0 : ℝ) ≤ m) hneg.1).elim
    · exact (not_lt_of_ge hlogmpos.le h.2).elim
  have hloglognpos : 0 < Real.log (Real.log (n : ℝ)) :=
    hloglogmpos.trans_le hloglogle
  have hq2_le_m : q ^ 2 ≤ m := by
    apply (Nat.le_div_iff_mul_le (pow_pos hq 2)).2
    simpa [pow_succ, mul_assoc] using hq4
  have hn_lt : n < 2 * m ^ 2 := by
    have hdiv := Nat.lt_mul_div_succ n (pow_pos hq 2)
    have hstep : q ^ 2 * (m + 1) ≤ m * (m + 1) :=
      Nat.mul_le_mul_right (m + 1) hq2_le_m
    have hlast : m * (m + 1) ≤ 2 * m ^ 2 := by
      nlinarith
    exact hdiv.trans_le (hstep.trans hlast)
  have hlogn_le : Real.log (n : ℝ) ≤ 3 * Real.log (m : ℝ) := by
    calc
      Real.log (n : ℝ) ≤ Real.log (2 * (m : ℝ) ^ 2) :=
        Real.strictMonoOn_log.monotoneOn
          (by exact_mod_cast hn : 0 < (n : ℝ))
          (by positivity : 0 < (2 : ℝ) * (m : ℝ) ^ 2)
          (by exact_mod_cast hn_lt.le)
      _ = Real.log 2 + 2 * Real.log (m : ℝ) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        norm_num
      _ ≤ Real.log (m : ℝ) + 2 * Real.log (m : ℝ) := by
        gcongr
        exact_mod_cast (show 2 ≤ m by omega)
      _ = 3 * Real.log (m : ℝ) := by ring
  have hm_div : (m : ℝ) ≤ (n : ℝ) / (q : ℝ) ^ 2 := by
    simpa [m, Nat.cast_pow] using (Nat.cast_div_le :
      ((n / q ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) / ((q ^ 2 : ℕ) : ℝ))
  have hmq : (m : ℝ) * (q : ℝ) ^ 2 ≤ (n : ℝ) :=
    (le_div_iff₀ (by positivity : 0 < (q : ℝ) ^ 2)).mp hm_div
  change scale m ≤ 3 * scale n / (q : ℝ) ^ 2
  rw [scale, scale]
  rw [show 3 * ((n : ℝ) * Real.log (Real.log (n : ℝ)) /
        Real.log (n : ℝ)) / (q : ℝ) ^ 2 =
      (3 * ((n : ℝ) * Real.log (Real.log (n : ℝ)))) /
        (Real.log (n : ℝ) * (q : ℝ) ^ 2) by ring]
  apply (div_le_div_iff₀ hlogmpos
    (mul_pos hlognpos (by positivity : 0 < (q : ℝ) ^ 2))).2
  calc
    ((m : ℝ) * Real.log (Real.log (m : ℝ))) *
          (Real.log (n : ℝ) * (q : ℝ) ^ 2) =
        ((m : ℝ) * (q : ℝ) ^ 2) *
          Real.log (Real.log (m : ℝ)) * Real.log (n : ℝ) := by ring
    _ ≤ (n : ℝ) * Real.log (Real.log (n : ℝ)) * Real.log (n : ℝ) := by
      gcongr
    _ ≤ (n : ℝ) * Real.log (Real.log (n : ℝ)) *
          (3 * Real.log (m : ℝ)) := by
      exact mul_le_mul_of_nonneg_left hlogn_le
        (mul_nonneg (Nat.cast_nonneg n) hloglognpos.le)
    _ = 3 * ((n : ℝ) * Real.log (Real.log (n : ℝ))) *
          Real.log (m : ℝ) := by ring

/-- The fibers with `q^4 > n` contribute only a lower-order tail.  This
version records the uniform estimate needed for the eventual argument. -/
theorem large_squarePart_tail_le (n : ℕ) (hn : 1 < n)
    (hloglog : 1 ≤ Real.log (Real.log (n : ℝ))) :
    (∑ q ∈ (Finset.Ioc 0 n).filter (fun q ↦ n < q ^ 4),
        (squarefreeExtremalSize (n / q ^ 2) : ℝ)) ≤ 8 * scale n := by
  let k := Nat.sqrt (Nat.sqrt n)
  have hkpos : 0 < (k + 1 : ℕ) := by omega
  have hkcastpos : 0 < (k + 1 : ℝ) := by positivity
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlognpos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast hn)
  have hn_lt_k : n < (k + 1) ^ 4 := by
    have hn_sqrt := Nat.lt_succ_sqrt n
    have hs_k := Nat.lt_succ_sqrt (Nat.sqrt n)
    have hs_le : Nat.sqrt n + 1 ≤ (k + 1) ^ 2 := by
      simpa [k, pow_two] using Nat.succ_le_of_lt hs_k
    calc
      n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := hn_sqrt
      _ ≤ ((k + 1) ^ 2) * ((k + 1) ^ 2) :=
        Nat.mul_le_mul hs_le hs_le
      _ = (k + 1) ^ 4 := by ring
  have hlogn_le_k : Real.log (n : ℝ) ≤ 4 * (k + 1 : ℝ) := by
    calc
      Real.log (n : ℝ) ≤ Real.log ((k + 1 : ℝ) ^ 4) :=
        Real.strictMonoOn_log.monotoneOn hnpos
          (pow_pos hkcastpos 4)
          (by exact_mod_cast hn_lt_k.le)
      _ = 4 * Real.log (k + 1 : ℝ) := by rw [Real.log_pow]; norm_num
      _ ≤ 4 * ((k + 1 : ℝ) - 1) := by
        gcongr
        exact Real.log_le_sub_one_of_pos hkcastpos
      _ ≤ 4 * (k + 1 : ℝ) := by linarith
  have htail_subset :
      (Finset.Ioc 0 n).filter (fun q ↦ n < q ^ 4) ⊆
        Finset.Ioo k (n + 1) := by
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    have hqIoc := Finset.mem_Ioc.mp hq'.1
    apply Finset.mem_Ioo.mpr
    refine ⟨?_, by omega⟩
    by_contra hnot
    have hqk : q ≤ k := by omega
    have hk_sq : k ^ 2 ≤ Nat.sqrt n := by
      change (Nat.sqrt (Nat.sqrt n)) ^ 2 ≤ Nat.sqrt n
      simpa [pow_two] using Nat.sqrt_le (Nat.sqrt n)
    have hs_sq : (Nat.sqrt n) ^ 2 ≤ n := by
      simpa [pow_two] using Nat.sqrt_le n
    have hq4 : q ^ 4 ≤ n := by
      calc
        q ^ 4 ≤ k ^ 4 := Nat.pow_le_pow_left hqk 4
        _ = (k ^ 2) ^ 2 := by ring
        _ ≤ (Nat.sqrt n) ^ 2 := Nat.pow_le_pow_left hk_sq 2
        _ ≤ n := hs_sq
    exact (not_lt_of_ge hq4) hq'.2
  calc
    (∑ q ∈ (Finset.Ioc 0 n).filter (fun q ↦ n < q ^ 4),
        (squarefreeExtremalSize (n / q ^ 2) : ℝ))
        ≤ ∑ q ∈ (Finset.Ioc 0 n).filter (fun q ↦ n < q ^ 4),
            (n : ℝ) / (q : ℝ) ^ 2 := by
          gcongr with q hq
          exact (Nat.cast_le.mpr (squarefreeExtremalSize_le (n / q ^ 2))).trans
            (by simpa [Nat.cast_pow] using
              (Nat.cast_div_le : ((n / q ^ 2 : ℕ) : ℝ) ≤
                (n : ℝ) / ((q ^ 2 : ℕ) : ℝ)))
    _ ≤ ∑ q ∈ Finset.Ioo k (n + 1), (n : ℝ) / (q : ℝ) ^ 2 := by
      exact Finset.sum_le_sum_of_subset_of_nonneg htail_subset
        (fun _ _ _ ↦ by positivity)
    _ = (n : ℝ) * ∑ q ∈ Finset.Ioo k (n + 1),
          ((q : ℝ) ^ 2)⁻¹ := by
      simp_rw [div_eq_mul_inv, Finset.mul_sum]
    _ ≤ (n : ℝ) * (2 / (k + 1 : ℝ)) := by
      gcongr
      exact (sum_Ioo_inv_sq_le k (n + 1) :
        (∑ q ∈ Finset.Ioo k (n + 1), ((q : ℝ) ^ 2)⁻¹) ≤
          2 / (k + 1 : ℝ))
    _ ≤ 8 * scale n := by
      have hfrac : 2 / (k + 1 : ℝ) ≤
          8 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) := by
        apply (div_le_div_iff₀ hkcastpos hlognpos).2
        calc
          2 * Real.log (n : ℝ) ≤ 2 * (4 * (k + 1 : ℝ)) := by gcongr
          _ ≤ (8 * Real.log (Real.log (n : ℝ))) * (k + 1 : ℝ) := by
            nlinarith
      rw [scale]
      calc
        (n : ℝ) * (2 / (k + 1 : ℝ)) ≤
            (n : ℝ) * (8 * Real.log (Real.log (n : ℝ)) /
              Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg n)
        _ = 8 * ((n : ℝ) * Real.log (Real.log (n : ℝ)) /
              Real.log (n : ℝ)) := by ring

/-- The square-part reduction preserves an `O(n log log n / log n)` upper
bound.  This is the bridge from the squarefree core of the argument to the
original extremal problem. -/
theorem extremalSize_isBigO_of_squarefreeExtremalSize_isBigO
    (h : (fun n : ℕ ↦ (squarefreeExtremalSize n : ℝ)) =O[atTop] scale) :
    (fun n : ℕ ↦ (extremalSize n : ℝ)) =O[atTop] scale := by
  rw [Asymptotics.isBigO_iff] at h ⊢
  obtain ⟨C, hC⟩ := h
  have hloglog_one : ∀ᶠ n : ℕ in atTop,
      1 ≤ Real.log (Real.log (n : ℝ)) :=
    (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
        (eventually_ge_atTop 1)
  have hdata : ∀ᶠ m : ℕ in atTop,
      (squarefreeExtremalSize m : ℝ) ≤ |C| * scale m ∧
        0 < scale m ∧ 1 ≤ Real.log (Real.log (m : ℝ)) := by
    filter_upwards [hC, eventually_scale_pos, hloglog_one] with m hm hs hl
    refine ⟨?_, hs, hl⟩
    calc
      (squarefreeExtremalSize m : ℝ) =
          ‖(squarefreeExtremalSize m : ℝ)‖ := by simp
      _ ≤ C * ‖scale m‖ := hm
      _ = C * scale m := by rw [Real.norm_eq_abs, abs_of_pos hs]
      _ ≤ |C| * scale m := by gcongr; exact le_abs_self C
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hdata
  refine ⟨6 * |C| + 8, Filter.eventually_atTop.mpr ⟨
    max (N * (N + 1)) 20, ?_⟩⟩
  intro n hnlarge
  have hnN : N * (N + 1) ≤ n :=
    (le_max_left _ _).trans hnlarge
  have hn20 : 20 ≤ n :=
    (le_max_right (N * (N + 1)) 20).trans hnlarge
  have hn : 0 < n := by omega
  have hn1 : 1 < n := by omega
  have hNn : N ≤ n :=
    (Nat.le_mul_of_pos_right N (by omega : 0 < N + 1)).trans hnN
  have hnData := hN n hNn
  have hscaleN : 0 < scale n := hnData.2.1
  have hllN : 1 ≤ Real.log (Real.log (n : ℝ)) := hnData.2.2
  have hmain :
      (∑ q ∈ (Finset.Ioc 0 n).filter (fun q ↦ q ^ 4 ≤ n),
          (squarefreeExtremalSize (n / q ^ 2) : ℝ)) ≤
        6 * |C| * scale n := by
    calc
      (∑ q ∈ (Finset.Ioc 0 n).filter (fun q ↦ q ^ 4 ≤ n),
          (squarefreeExtremalSize (n / q ^ 2) : ℝ))
          ≤ ∑ q ∈ (Finset.Ioc 0 n).filter (fun q ↦ q ^ 4 ≤ n),
              (3 * |C| * scale n) * ((q : ℝ) ^ 2)⁻¹ := by
        gcongr with q hq
        have hqmem := Finset.mem_filter.mp hq
        have hqpos := (Finset.mem_Ioc.mp hqmem.1).1
        have hq4 := hqmem.2
        let m := n / q ^ 2
        have hq2_le_m : q ^ 2 ≤ m := by
          apply (Nat.le_div_iff_mul_le (pow_pos hqpos 2)).2
          simpa [pow_succ, mul_assoc] using hq4
        have hn_lt : n < m * (m + 1) := by
          have hdiv := Nat.lt_mul_div_succ n (pow_pos hqpos 2)
          exact hdiv.trans_le (Nat.mul_le_mul_right (m + 1) hq2_le_m)
        have hNm : N ≤ m := by
          by_contra hnot
          have hmN : m < N := by omega
          have : n < N * (N + 1) := hn_lt.trans_le <|
            Nat.mul_le_mul (Nat.le_of_lt hmN) (by omega)
          omega
        have hm4 : 4 ≤ m := by
          by_contra hmnot
          have hmle3 : m ≤ 3 := by omega
          have : n < 3 * 4 := hn_lt.trans_le
            (Nat.mul_le_mul hmle3 (by omega))
          omega
        have hmData := hN m hNm
        calc
          (squarefreeExtremalSize m : ℝ) ≤ |C| * scale m := hmData.1
          _ ≤ |C| * (3 * scale n / (q : ℝ) ^ 2) := by
            gcongr
            exact scale_div_square_le hn hqpos hq4 hm4 hmData.2.1
          _ = (3 * |C| * scale n) * ((q : ℝ) ^ 2)⁻¹ := by ring
      _ ≤ ∑ q ∈ Finset.Ioo 0 (n + 1),
            (3 * |C| * scale n) * ((q : ℝ) ^ 2)⁻¹ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro q hq
          have hq' := Finset.mem_filter.mp hq
          exact Finset.mem_Ioo.mpr ⟨(Finset.mem_Ioc.mp hq'.1).1, by
            have := (Finset.mem_Ioc.mp hq'.1).2
            omega⟩
        · intro q _ _
          positivity
      _ = (3 * |C| * scale n) *
            ∑ q ∈ Finset.Ioo 0 (n + 1), ((q : ℝ) ^ 2)⁻¹ := by
        simp_rw [Finset.mul_sum]
      _ ≤ (3 * |C| * scale n) * 2 := by
        gcongr
        have hseries :
            (∑ q ∈ Finset.Ioo 0 (n + 1), ((q : ℝ) ^ 2)⁻¹) ≤
              2 / (((0 : ℕ) : ℝ) + 1) :=
          sum_Ioo_inv_sq_le 0 (n + 1)
        norm_num at hseries
        exact hseries
      _ = 6 * |C| * scale n := by ring
  have htail := large_squarePart_tail_le n hn1 hllN
  have hsum :
      (∑ q ∈ Finset.Ioc 0 n,
          (squarefreeExtremalSize (n / q ^ 2) : ℝ)) ≤
        (6 * |C| + 8) * scale n := by
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.Ioc 0 n) (fun q ↦ q ^ 4 ≤ n)]
    have htail' :
        (∑ q ∈ (Finset.Ioc 0 n).filter (fun q ↦ ¬q ^ 4 ≤ n),
            (squarefreeExtremalSize (n / q ^ 2) : ℝ)) ≤ 8 * scale n := by
      simpa only [Nat.not_le] using htail
    linarith
  have hext : (extremalSize n : ℝ) ≤
      ∑ q ∈ Finset.Ioc 0 n,
        (squarefreeExtremalSize (n / q ^ 2) : ℝ) := by
    exact_mod_cast extremalSize_le_sum_squarefreeExtremalSize n
  rw [Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ extremalSize n),
    Real.norm_eq_abs, abs_of_pos hscaleN]
  exact hext.trans hsum

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888/UpperBound.lean` -/

section
/-!
# Erdős Problem 888: upper-bound assembly

This file is the interface between the block estimates and the extremal
functions.  The four terms in `SquarefreeBlockEstimate` correspond to the
exceptional (one or fewer prime factors), rectangle (`S₁`), core (`S₂`),
and smooth-core (`S₃`) contributions in the mathematical proof.

There are no number-theoretic assumptions hidden in this interface: a block
estimate has to bound every squarefree admissible set, and each of its four
explicit terms has to satisfy the asserted asymptotic estimate.  The theorem
below merely performs the finite-maximum and Big-O assembly.  The separate
square-part reduction then turns the squarefree estimate into the unrestricted
one.
-/

open Filter Asymptotics

/-! ## The arithmetic core graphs satisfy the generic coloured-KST API -/

/-- Canonical cores occurring in an occupied block lie in the corresponding
set-independent arithmetic candidate set. -/
theorem squarefreeBlockCoreSet_subset_blockCoreCandidates
    {A : Finset ℕ} {n i j : ℕ} (hA : RequiredCondition A n)
    (hij : i ≤ j) :
    squarefreeBlockCoreSet A i j ⊆ blockCoreCandidates n i j := by
  intro c hc
  have hs := squarefreeBlockCoreSet_spec hA hc
  have hcn : c ≤ n := by
    calc
      c = c * 1 * 1 := by simp
      _ ≤ c * 2 ^ i * 2 ^ j :=
        Nat.mul_le_mul (Nat.mul_le_mul_left c Nat.one_le_two_pow)
          Nat.one_le_two_pow
      _ ≤ n := hs.2.2.1
  exact mem_blockCoreCandidates.mpr
    ⟨hs.1, hcn, hij, hs.2.1, hs.2.2.1, hs.2.2.2⟩

/-- The actual KST bound of a canonical occupied block is bounded by the
set-independent candidate-core expression. -/
theorem squarefreeBlockBound_le_universalBlockKSTBound
    {A : Finset ℕ} {n i j : ℕ} (hA : RequiredCondition A n)
    (hij : i ≤ j) :
    squarefreeBlockBound A i j ≤ universalBlockKSTBound n i j := by
  have hcard := Finset.card_le_card
    (squarefreeBlockCoreSet_subset_blockCoreCandidates hA hij)
  have hT : ((squarefreeBlockCoreSet A i j).card : ℝ) ≤
      (blockCoreCandidates n i j).card := by exact_mod_cast hcard
  have htq := threeQuarterRoot_mono (Nat.cast_nonneg _) hT
  unfold squarefreeBlockBound universalBlockKSTBound
  dsimp
  simpa [blockThreeQuarterRoot, threeQuarterRoot] using (show
    2 * ((squarefreeBlockCoreSet A i j).card : ℝ) *
          ((dyadicPrimeBlock j).card : ℝ) +
        2 * ((squarefreeBlockCoreSet A i j).card : ℝ) *
          ((dyadicPrimeBlock i).card : ℝ) *
            Real.sqrt ((dyadicPrimeBlock j).card : ℝ) +
        2 * threeQuarterRoot
          ((squarefreeBlockCoreSet A i j).card : ℝ) *
            ((dyadicPrimeBlock i).card : ℝ) *
              ((dyadicPrimeBlock j).card : ℝ) ≤
      2 * ((blockCoreCandidates n i j).card : ℝ) *
          ((dyadicPrimeBlock j).card : ℝ) +
        2 * ((blockCoreCandidates n i j).card : ℝ) *
          ((dyadicPrimeBlock i).card : ℝ) *
            Real.sqrt ((dyadicPrimeBlock j).card : ℝ) +
        2 * threeQuarterRoot ((blockCoreCandidates n i j).card : ℝ) *
          ((dyadicPrimeBlock i).card : ℝ) *
            ((dyadicPrimeBlock j).card : ℝ) by gcongr)

theorem occupiedBlockIndices_subset_triangularBlockIndices
    {A : Finset ℕ} {n : ℕ} (hA : RequiredCondition A n) :
    occupiedBlockIndices A ⊆ triangularBlockIndices n := by
  intro ij hij
  have hlog := occupiedBlockIndices_lt_log_add_one hA hij
  have hord := occupiedBlockIndices_fst_le_snd hij
  exact mem_triangularBlockIndices.mpr ⟨hlog.1, hlog.2, hord⟩

/-- The sum of the actual canonical block bounds is controlled by the
universal triangular majorant. -/
theorem sum_squarefreeBlockBound_le_universalNonexceptionalTerm
    {A : Finset ℕ} {n : ℕ} (hA : RequiredCondition A n) :
    (∑ ij ∈ occupiedBlockIndices A,
      squarefreeBlockBound A ij.1 ij.2) ≤ universalNonexceptionalTerm n := by
  rw [← sum_universalBlockKSTBound_eq n]
  calc
    (∑ ij ∈ occupiedBlockIndices A,
        squarefreeBlockBound A ij.1 ij.2) ≤
        ∑ ij ∈ occupiedBlockIndices A,
          universalBlockKSTBound n ij.1 ij.2 := by
      apply Finset.sum_le_sum
      intro ij hij
      exact squarefreeBlockBound_le_universalBlockKSTBound hA
        (occupiedBlockIndices_fst_le_snd hij)
    _ ≤ ∑ ij ∈ triangularBlockIndices n,
        universalBlockKSTBound n ij.1 ij.2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (occupiedBlockIndices_subset_triangularBlockIndices hA)
      intro ij hij hnot
      exact universalBlockKSTBound_nonneg n ij.1 ij.2

/-! ## Exceptional elements and the unconditional finite block estimate -/

/-- Set-independent finite majorant for the whole squarefree admissible set. -/
noncomputable def universalExceptionalTerm (n : ℕ) : ℝ :=
  1 + Nat.primeCounting n

noncomputable def universalSquarefreeBlockBound (n : ℕ) : ℝ :=
  universalExceptionalTerm n + universalNonexceptionalTerm n

theorem card_cast_le_universalSquarefreeBlockBound
    {A : Finset ℕ} {n : ℕ} (hA : RequiredCondition A n)
    (hsf : IsSquarefreeSet A) :
    (A.card : ℝ) ≤ universalSquarefreeBlockBound n := by
  calc
    (A.card : ℝ) ≤ (exceptionalPart A).card +
        ∑ ij ∈ occupiedBlockIndices A,
          squarefreeBlockBound A ij.1 ij.2 :=
      card_le_exceptional_add_sum_squarefreeBlockBound hA hsf
    _ ≤ (1 + Nat.primeCounting n : ℕ) +
        universalNonexceptionalTerm n := by
      gcongr
      · exact_mod_cast exceptionalPart_card_le_one_add_primeCounting hA hsf
      · exact sum_squarefreeBlockBound_le_universalNonexceptionalTerm hA
    _ = universalSquarefreeBlockBound n := by
      simp [universalSquarefreeBlockBound, universalExceptionalTerm]

theorem natDivLambda_isBigO_scale :
    (fun n : ℕ ↦ (n : ℝ) / lambda (n : ℝ)) =O[atTop] scale := by
  refine IsBigO.of_bound 2 ?_
  have hlog := (Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hloglog := (Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop 1
  filter_upwards [hlog, hloglog, eventually_ge_atTop 1] with n hnlog hnloglog hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlam : 0 < lambda (n : ℝ) := lambda_pos (by exact_mod_cast hn)
  have hrealLog : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hnlog
  have hlam_ge : Real.log (n : ℝ) ≤ lambda (n : ℝ) := by
    rw [lambda_eq_one_add_log hnpos.ne']
    linarith
  have hleft : 0 ≤ (n : ℝ) / lambda (n : ℝ) :=
    div_nonneg hnpos.le hlam.le
  have hright : 0 ≤ scale n := by
    rw [scale]
    positivity
  rw [Real.norm_of_nonneg hleft, Real.norm_of_nonneg hright]
  calc
    (n : ℝ) / lambda (n : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_left hnpos.le hrealLog hlam_ge
    _ ≤ scale n := by
      rw [scale]
      calc
        (n : ℝ) / Real.log (n : ℝ) =
            ((n : ℝ) / Real.log (n : ℝ)) * 1 := by ring
        _ ≤ ((n : ℝ) / Real.log (n : ℝ)) *
            Real.log (Real.log (n : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hnloglog
            (div_nonneg hnpos.le hrealLog.le)
        _ = (n : ℝ) * Real.log (Real.log (n : ℝ)) /
            Real.log (n : ℝ) := by ring
    _ ≤ 2 * scale n := by linarith

theorem universalExceptionalTerm_isBigO_scale :
    universalExceptionalTerm =O[atTop] scale := by
  have hone : (fun _n : ℕ ↦ (1 : ℝ)) =O[atTop] scale := by
    apply IsBigO.of_bound 1
    filter_upwards [scale_tendsto_atTop.eventually_ge_atTop 1] with n hn
    rw [norm_one, Real.norm_of_nonneg (zero_le_one.trans hn)]
    simpa using hn
  have hpi : (fun n : ℕ ↦ (Nat.primeCounting n : ℝ)) =O[atTop] scale :=
    primeCounting_isBigO_scale.trans natDivLambda_isBigO_scale
  change (fun n : ℕ ↦ (1 : ℝ) + (Nat.primeCounting n : ℝ)) =O[atTop] scale
  exact hone.add hpi

theorem universalSquarefreeBlockBound_nonneg (n : ℕ) :
    0 ≤ universalSquarefreeBlockBound n := by
  unfold universalSquarefreeBlockBound universalNonexceptionalTerm
  have hc := universalCoreTerm_nonneg n
  have hs := universalSmoothCoreTerm_nonneg n
  have hr := universalRectangleTerm_nonneg n
  have he : 0 ≤ universalExceptionalTerm n := by
    unfold universalExceptionalTerm
    positivity
  positivity

/-- Final assembly once the two remaining analytic bridge theorems are
available.  The rectangle bridge is already unconditional. -/
theorem universalSquarefreeBlockBound_isBigO_scale_of_core_smooth
    (hcore : universalCoreTerm =O[atTop] scale)
    (hsmooth : universalSmoothCoreTerm =O[atTop] scale) :
    universalSquarefreeBlockBound =O[atTop] scale := by
  have hnonexceptional : universalNonexceptionalTerm =O[atTop] scale := by
    change (fun n ↦ universalCoreTerm n + universalSmoothCoreTerm n +
      universalRectangleTerm n) =O[atTop] scale
    exact (hcore.add hsmooth).add
      RectangleBridge.universalRectangleTerm_isBigO_scale
  change (fun n ↦ universalExceptionalTerm n + universalNonexceptionalTerm n)
    =O[atTop] scale
  exact universalExceptionalTerm_isBigO_scale.add hnonexceptional

theorem squarefreeExtremalSize_isBigO_scale_of_core_smooth
    (hcore : universalCoreTerm =O[atTop] scale)
    (hsmooth : universalSmoothCoreTerm =O[atTop] scale) :
    (fun n : ℕ ↦ (squarefreeExtremalSize n : ℝ)) =O[atTop] scale := by
  have hdom : (fun n : ℕ ↦ (squarefreeExtremalSize n : ℝ))
      =O[atTop] universalSquarefreeBlockBound := by
    apply IsBigO.of_bound 1
    filter_upwards with n
    obtain ⟨A, hA, hsf, hcard⟩ := squarefreeP_squarefreeExtremalSize n
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (universalSquarefreeBlockBound_nonneg n), one_mul]
    simpa [hcard] using card_cast_le_universalSquarefreeBlockBound hA hsf
  exact hdom.trans
    (universalSquarefreeBlockBound_isBigO_scale_of_core_smooth hcore hsmooth)

/-- Unconditional squarefree upper bound. -/
theorem squarefreeExtremalSize_isBigO_scale :
    (fun n : ℕ ↦ (squarefreeExtremalSize n : ℝ)) =O[atTop] scale :=
  squarefreeExtremalSize_isBigO_scale_of_core_smooth
    CoreBridge.universalCoreTerm_isBigO_scale
    universalSmoothCoreTerm_isBigO_scale

/-- The full upper bound after summing over exact square-part fibres. -/
theorem extremalSize_isBigO_scale :
    (fun n : ℕ ↦ (extremalSize n : ℝ)) =O[atTop] scale :=
  extremalSize_isBigO_of_squarefreeExtremalSize_isBigO
    squarefreeExtremalSize_isBigO_scale

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos888.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/- Original license: Apache 2.0. Note: This file has been modified. -/
/-
This is a Lean formalization of a solution to Erdős Problem 888.
https://www.erdosproblems.com/forum/thread/888

Informal authors:
- Przemek Chojecki
- GPT-5.5 Pro

Statement authors:
- Formal Conjectures authors

Formal authors:
- Codex
- GPT-5.6 Sol

URLs:
- https://github.com/plby/lean-proofs/blob/main/ErdosProblems/Erdos888.md
- https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/888.lean
-/
/-
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

/-!
# Erdős Problem 888

The largest admissible subset of `{1, ..., n}` has order
`n * log (log n) / log n`.  The lower bound uses primes and squarefree
semiprimes.  The upper bound uses exact square-part fibres, a two-largest-prime
encoding, a coloured rectangle estimate, and dyadic analytic bounds.

The detailed mathematical proof and Leanization map are in `tex/888.tex`.
-/

open Filter

open scoped Classical in
/-- Resolution of Erdős Problem 888. -/
theorem erdos_888 :
    (fun n : ℕ ↦ (Nat.findGreatest (p n) n : ℝ)) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) * Real.log (Real.log n) / Real.log n) := by
  change (fun n : ℕ ↦ (extremalSize n : ℝ)) =Θ[atTop] scale
  exact ⟨extremalSize_isBigO_scale, extremalSize_isOmega_scale⟩

end

#print axioms erdos_888
-- 'Erdos888.erdos_888' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos888
